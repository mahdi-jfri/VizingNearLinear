module

public import Vizing.Sec7Prog.ConstructHelpers
public import Vizing.Sec7Prog.PruneProg
public import Vizing.Sec7Prog.ReduceProg
public import Vizing.ConstructUFans.Main

/-!
# Algorithm 4 (`Construct-U-Fans`, Lemma 6.2) on Word-RAM (`Vizing/Sec7Prog/ConstructProg.lean`)

Composes `initUEdgesProg` (Lemma 7.14), `pruneVizingFansProg` (Lemmas 7.1–7.4),
`reduceUEdgesProg` (Lemmas 7.7–7.13), and `uStripUEdgesProg` into the full linear-space,
deterministic Word-RAM implementation of Algorithm 4 (`Construct-U-Fans`, Section 7 / Lemma 6.2)
under `rdictOracle w dp isPriv`:

* `fanPoolDS_congr_pref`: congruence of `fanPoolDS` under `pref` functions agreeing on `ℱ`.
* `constructUFansColorProg` (`OMeets`): one iteration `α` of Algorithm 4's color loop
  (`fanPoolInitScratchProg`, `pruneVizingFansProg`, `reduceUEdgesProg`), returning all scratch
  buffers zeroed.
* `constructUFansProg` & `constructUFansProg_omeets` (`lemma_6_2_prog`, `OMeets`):
  full Algorithm 4 taking `(cH, uH, n, m, kappa, scratchBase)` and one contiguous zeroed scratch
  region `Assn.free scratchBase (constructScratchSize n m κ)` (`33 * m + 2 * n + 4 * κ + 30` words,
  `O(n + m)` linear space), returning `U_fans` (a separable collection of u-fans) and all scratch
  memory zeroed, satisfying Claim 7.15, Claim 7.17, Lemma 7.16, and Lemma 6.2 in
  `430000 * (cCfg.m + degBound * (G.uncolored χ).card + 1)` (`O(m' + Δ · λ + 1)`) oracle steps.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### `pref`-congruence for `FanPoolInv` and `fanPoolDS` -/

private theorem fanPoolInv_congr_pref {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref pref' : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (heq : ∀ F ∈ ℱ, pref' F = pref F) :
    FanPoolInv cfg G ℱ fanMap pref' S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes :=
  { edges_eq := hI.edges_eq
    fans_valid := hI.fans_valid
    fans_disj := hI.fans_disj
    fanFresh_le := hI.fanFresh_le
    fanFreeTop_le := hI.fanFreeTop_le
    fan_ge_fresh := hI.fan_ge_fresh
    fan_mem_F := hI.fan_mem_F
    F_mem_fan := hI.F_mem_fan
    fan_inj := hI.fan_inj
    fanFreeL_len := hI.fanFreeL_len
    fanFree_nodup := hI.fanFree_nodup
    fanFree_mem_iff := hI.fanFree_mem_iff
    fanFree_zero := hI.fanFree_zero
    leafFresh_le := hI.leafFresh_le
    leafFreeTop_le := hI.leafFreeTop_le
    leafFreeL_len := hI.leafFreeL_len
    leafFree_nodup := hI.leafFree_nodup
    leafFree_zero := hI.leafFree_zero
    nodes_none := hI.nodes_none
    nodes_len := hI.nodes_len
    nodes_lt := hI.nodes_lt
    nodes_nodup := hI.nodes_nodup
    nodes_disj := hI.nodes_disj
    leafFree_mem_iff := hI.leafFree_mem_iff
    leafPoolL_len := hI.leafPoolL_len
    leafPool_live := hI.leafPool_live
    leafPool_zero := hI.leafPool_zero
    fanRecL_len := hI.fanRecL_len
    fanRecL_eq := fun fid hfid j hj => by
      have h := hI.fanRecL_eq fid hfid j hj
      cases hmap : fanMap fid with
      | none => simpa [hmap] using h
      | some F =>
        have hF := hI.fan_mem_F fid F hmap
        simpa [hmap, heq F hF] using h
    vFanIdL_len := hI.vFanIdL_len
    vFanPosL_len := hI.vFanPosL_len
    vFan_center := hI.vFan_center
    vFan_leaf := hI.vFan_leaf
    vFan_zero := hI.vFan_zero
    S_eq := by
      rw [hI.S_eq]; exact Finset.biUnion_congr rfl fun F hF => by rw [heq F hF]
    pref_edges := fun F hF => by rw [heq F hF]; exact hI.pref_edges F hF
    pref_nodup := fun F hF => by rw [heq F hF]; exact hI.pref_nodup F hF
    pref_walk := fun F hF => by rw [heq F hF]; exact hI.pref_walk F hF
    pref_disj := fun F₁ h1 F₂ h2 hne => by
      rw [heq F₁ h1, heq F₂ h2]; exact hI.pref_disj F₁ h1 F₂ h2 hne
    edgeFanL_len := hI.edgeFanL_len
    edgeFromVL_len := hI.edgeFromVL_len
    edgePrevEL_len := hI.edgePrevEL_len
    edgeNextEL_len := hI.edgeNextEL_len
    edge_live := fun fid hfid F hmap k hk => by
      have hF := hI.fan_mem_F fid F hmap
      have hk' : k < (pref F).length := by rwa [← heq F hF]
      have h := hI.edge_live fid hfid F hmap k hk'
      simpa [heq F hF] using h
    edge_zero := hI.edge_zero }

theorem fanPoolDS_congr_pref {w fpH : ℕ} {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref pref' : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ} {fb lb : ℕ}
    (heq : ∀ F ∈ ℱ, pref' F = pref F) :
    fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb =
      fanPoolDS w fpH cfg G ℱ fanMap pref' S fb lb := by
  unfold fanPoolDS
  refine iSup_congr fun raw => ?_
  have hiff : ∀ P Q R : Prop, (P ↔ Q) → (P ∧ R ↔ Q ∧ R) := fun _ _ _ h =>
    ⟨fun ⟨a, b⟩ => ⟨h.mp a, b⟩, fun ⟨a, b⟩ => ⟨h.mpr a, b⟩⟩
  congr 13
  exact propext (hiff _ _ _ ⟨fun h => fanPoolInv_congr_pref h heq,
    fun h => fanPoolInv_congr_pref h fun F hF => (heq F hF).symm⟩)

private theorem fanPoolWordOk_ofScratch_of_base {w base₁ base₂ n m : ℕ}
    (hW : FanPoolWordOk w (FanPoolCfg.ofScratch base₁ n m)) :
    FanPoolWordOk w (FanPoolCfg.ofScratch base₂ n m) :=
  ⟨hW.m_pos, hW.rec_lt, hW.n_lt, hW.hdr_lt⟩

/-! ### `constructUFansColorProg`: one color iteration `α` of Algorithm 4 -/

/-- One color iteration `α` of Algorithm 4 (`Construct-U-Fans`): initialize `FanPool`, run
`Prune-Vizing-Fans`, and run `Reduce-U-Edges` (which tears down `FanPool` back to free memory). -/
wram_def constructUFansColorProg (fFPInitScratch fPrune fReduce : ℕ)
    (cH, uH, fpH, n, m, alpha, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf) {
  d0 := fFPInitScratch(fpH, n, m)
  d1 := fPrune(cH, uH, fpH, alpha, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor)
  d2 := fReduce(cH, uH, fpH, snapBuf, vBuf, eBuf, cBuf, outBuf)
  return 0
}

structure ConstructColorCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  cap : ℕ

structure ConstructColorPre (w : ℕ) (x : ConstructColorCtx) : Prop where
  fpW : FanPoolWordOk w (FanPoolCfg.ofScratch 0 x.cCfg.n x.cCfg.m)
  simp : x.G.IsSimple
  sep : x.G.IsSeparable x.cCfg.κ x.χ x.U
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  cap_ge : x.degBound ≤ x.cap
  α_le : x.α ≤ x.uCfg.κ

structure ConstructColorPost (x : ConstructColorCtx)
    (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  uEdges_sub : EdgeGraph.uEdges U' ⊆ EdgeGraph.uEdges x.U
  halved : 2 * (EdgeGraph.uEdgesOfColor U' x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  pot_le : 3 * (EdgeGraph.uFans x.U).card + (EdgeGraph.uEdges x.U).card ≤
    3 * ((EdgeGraph.uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (EdgeGraph.uEdges U').card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)

def constructUFansColorSpec (w : ℕ) : OSpec DictState ConstructColorCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.cCfg.n, x.cCfg.m, x.α, snapBuf, compBuf,
          ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        ConstructColorPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.free fpH (29 * x.cCfg.m + 2 * x.cCfg.n + 19) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.cCfg.n, x.cCfg.m, x.α, snapBuf, compBuf,
          ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        r = 0 ∧ ConstructColorPost x χ' U'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      Assn.free fpH (29 * x.cCfg.m + 2 * x.cCfg.n + 19) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2

theorem constructUFansColorProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFPInitScratch fPrune fReduce : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (constructUFansColorProg fFPInitScratch fPrune fReduce))
    (isPriv : ℕ → Bool)
    (hFPInit : OMeets (rdictOracle w dp isPriv) w p fFPInitScratch
      (((fanPoolInitScratchSpec w).withCost fun _ _ => 300).toOSpec DictState))
    (hPrune : OMeets (rdictOracle w dp isPriv) w p fPrune
      ((pruneVizingFansSpec w).withCost fun x _ =>
        (5950 * x.degBound + 12800) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 500))
    (hReduce : OMeets (rdictOracle w dp isPriv) w p fReduce
      ((reduceUEdgesSpec w).withCost fun x _ =>
        72000 * x.G.colorCount x.χ x.α +
        (16500 * x.degBound + 118000) * x.ℱ.card +
        150 * x.lb + 720 * x.fb + 1500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((constructUFansColorSpec w).withCost fun x _ =>
        72000 * (x.G.colorCount x.χ x.α + (x.G.uncolored x.χ).card) +
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 2400) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  set fpCfg := FanPoolCfg.ofScratch fpH x.cCfg.n x.cCfg.m
  have hfpW : FanPoolWordOk w fpCfg := fanPoolWordOk_ofScratch_of_base hPre.fpW
  sep_step from (x.cCfg.n, x.cCfg.m, x.G)
  let prCtx : PruneVizingFansCtx :=
    ⟨x.cCfg, x.uCfg, fpCfg, x.G, x.degBound, x.α, x.χ, x.U, x.idMap, x.cap⟩
  have hprPre : PruneVizingFansPre w prCtx :=
    ⟨rfl, rfl, hfpW, hPre.simp, hPre.sep, hPre.ends_lt, hPre.deg_le, hPre.deg_ok,
     hPre.cap_ge, hPre.α_le⟩
  sep_step from prCtx with hprPost
  dsimp only [prCtx] at *
  set lam_α := (EdgeGraph.uEdgesOfColor x.U x.α).card
  sep_apply fanPoolDS_congr_pref (pref' := fun _ => []) (fun F hF => (hprPost.pref_empty F hF).symm)
  let rdCtx : ReduceUEdgesCtx :=
    ⟨x.cCfg, x.uCfg, fpCfg, x.G, x.degBound, x.α, χ', U', idMap', ℱ, fanMap,
     lam_α, x.degBound * lam_α, x.cap⟩
  have hrdPre : ReduceUEdgesPre rdCtx :=
    ⟨rfl, rfl, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.cap_ge,
     ⟨hprPost.isPartial, hprPost.sep, hprPost.good⟩⟩
  sep_step from rdCtx with hrdPost
  dsimp only [rdCtx] at *
  sep_apply (fanPoolFree_ofScratch_eq fpH x.cCfg.n x.cCfg.m).symm
  have hℱ_le : ℱ.card ≤ lam_α := by
    have h1 : ℱ.card = (EdgeGraph.uEdgesOfColor U' x.α).card :=
      hprPost.good.matchesUEdges.card_eq hprPost.good.vertexDisjoint
    have h2 : (EdgeGraph.uEdgesOfColor U' x.α).card ≤ lam_α :=
      Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hprPost.uEdges_sub)
    omega
  have hcc_pr : x.G.colorCount χ' x.α ≤ x.G.colorCount x.χ x.α + (x.G.uncolored x.χ).card := by
    have h1 : x.G.colorCount χ' x.α ≤
        x.G.colorCount x.χ x.α + ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card) :=
      hprPost.colorCount_le x.α
    omega
  have hhalved : 2 * (EdgeGraph.uEdgesOfColor U'_1 x.α).card ≤ lam_α := by
    have h1 : 2 * (EdgeGraph.uEdgesOfColor U'_1 x.α).card ≤ (EdgeGraph.uEdgesOfColor U' x.α).card :=
      hrdPost.halved
    have h2 : (EdgeGraph.uEdgesOfColor U' x.α).card ≤ lam_α :=
      Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hprPost.uEdges_sub)
    omega
  have hpot : 3 * (EdgeGraph.uFans x.U).card + (EdgeGraph.uEdges x.U).card ≤
      3 * ((EdgeGraph.uFans U'_1).card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ'_1).card)) +
        (EdgeGraph.uEdges U'_1).card := by
    have h1 : 3 * (EdgeGraph.uFans x.U).card + (EdgeGraph.uEdges x.U).card ≤
        3 * ((EdgeGraph.uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
          (EdgeGraph.uEdges U').card := hprPost.pot_le
    have h2 : 3 * (EdgeGraph.uFans U').card + (EdgeGraph.uEdges U').card ≤
        3 * ((EdgeGraph.uFans U'_1).card + 2 * ((x.G.uncolored χ').card - (x.G.uncolored χ'_1).card)) +
          (EdgeGraph.uEdges U'_1).card := hrdPost.pot_le
    have hu1 : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card := hprPost.uncol_le
    have hu2 : (x.G.uncolored χ'_1).card ≤ (x.G.uncolored χ').card := hrdPost.uncol_le
    omega
  have hcc : ∀ γ, x.G.colorCount χ'_1 γ ≤
      x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ'_1).card) := by
    intro γ
    have h1 : x.G.colorCount χ' γ ≤
        x.G.colorCount x.χ γ + ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card) :=
      hprPost.colorCount_le γ
    have h2 : x.G.colorCount χ'_1 γ ≤
        x.G.colorCount χ' γ + 2 * ((x.G.uncolored χ').card - (x.G.uncolored χ'_1).card) :=
      hrdPost.colorCount_le γ
    have hu1 : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card := hprPost.uncol_le
    have hu2 : (x.G.uncolored χ'_1).card ≤ (x.G.uncolored χ').card := hrdPost.uncol_le
    omega
  have hpost : ConstructColorPost x χ'_1 U'_1 :=
    ⟨hrdPost.isPartial, hrdPost.sep, Finset.Subset.trans hrdPost.uEdges_sub hprPost.uEdges_sub,
     hhalved, le_trans hrdPost.uncol_le hprPost.uncol_le, hpot, hcc⟩
  have hmul_F : (16500 * x.degBound + 118000) * ℱ.card ≤ (16500 * x.degBound + 118000) * lam_α :=
    Nat.mul_le_mul_left _ hℱ_le
  have hmul_sum : (5950 * x.degBound + 12800) * lam_α + (16500 * x.degBound + 118000) * lam_α +
      150 * (x.degBound * lam_α) + 720 * lam_α =
      (22600 * x.degBound + 131520) * lam_α := by ring
  sep_step

/-! ### `constructUFansProg`: full Algorithm 4 (`Construct-U-Fans`, Lemma 6.2) -/

/-- **Algorithm 4 (`Construct-U-Fans`, Section 7, Lemma 6.2)** on `(ColoringDS, UCompDS)` using one
contiguous linear-space scratch region of `constructScratchSize n m kappa` words (returned zeroed). -/
wram_def constructUFansProg (fInitUEdges fColorStep fStripUEdges : ℕ)
    (cH, uH, n, m, kappa, scratchBase) {
  -- Compute scratch sub-buffer addresses using additions only
  m2 := m + m
  m4 := m2 + m2
  m8 := m4 + m4
  m16 := m8 + m8
  m24 := m16 + m8
  m28 := m24 + m4
  m29 := m28 + m
  n2 := n + n
  snapBuf := scratchBase + m29
  snapBuf := snapBuf + n2
  snapBuf := snapBuf + 19
  compBuf := snapBuf + m
  ueU := compBuf + 8
  ueV := ueU + m
  ueE := ueV + m
  vBuf := ueE + m
  eBuf := vBuf + kappa
  cBuf := eBuf + kappa
  seenColor := cBuf + kappa
  outBuf := seenColor + kappa
  outBuf := outBuf + 1
  -- Step 1 (Lemma 7.14): build initial separable u-edge collection
  d0 := fInitUEdges(cH, uH, m)
  -- Step 2 (Sections 7.1–7.2): prune and reduce for each color `α = 1 .. κ`
  kp1 := kappa + 1
  for alpha in 1 .. kp1 {
    d1 := fColorStep(cH, uH, scratchBase, n, m, alpha, snapBuf, compBuf,
      ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf)
    d1 := 0
  }
  -- Step 3 (Lemma 6.2): strip remaining u-edges so `U` contains only u-fans (`uFanCollection`)
  d2 := fStripUEdges(cH, uH, kappa, snapBuf)
  return 0
}

structure ConstructUFansCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  χ : ℕ → Option ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)

structure ConstructUFansPre (w : ℕ) (x : ConstructUFansCtx) : Prop where
  fpW : FanPoolWordOk w (FanPoolCfg.ofScratch 0 x.cCfg.n x.cCfg.m)
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  κ_le : x.cCfg.κ ≤ x.degBound + 1
  degBound_le_m : x.degBound ≤ x.cCfg.m
  degBound_le_κ : x.degBound ≤ x.cCfg.κ

/-- Full postcondition bundle of **Lemma 6.2** (including Claim 7.15 and Lemma 7.16). -/
structure ConstructUFansPost (x : ConstructUFansCtx)
    (χ' : ℕ → Option ℕ) (U_fans : Finset (UComponent ℕ ℕ)) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U_fans
  all_fans : ∀ g ∈ U_fans, ∃ f, g = .fan f
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  lemma_7_16 :
    (x.G.uncolored x.χ).card ≤ 18 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card) ∨
    (x.G.uncolored x.χ).card ≤ 18 * U_fans.card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + 2 * (x.G.uncolored x.χ).card

def constructUFansSpec (w : ℕ) : OSpec DictState ConstructUFansCtx where
  pre := fun x args ds => ⨆ (cH : ℕ) (uH : ℕ) (scratchBase : ℕ),
    ⌜args = [cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, scratchBase] ∧
      ConstructUFansPre w x⌝ *
    coloringDS w cH x.cCfg x.G x.χ ds *
    uCompDS w uH x.cCfg x.uCfg x.G x.χ ∅ x.idMap ds *
    Assn.free scratchBase (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ)
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratchBase : ℕ)
      (χ' : ℕ → Option ℕ) (U_fans : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, scratchBase] ∧ r = 0 ∧
        ConstructUFansPost x χ' U_fans⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U_fans idMap' ds' *
      Assn.free scratchBase (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ)

private structure ConstructLoopInv (x : ConstructUFansCtx) (U₀ : Finset (UComponent ℕ ℕ))
    (alpha : ℕ) (χC : ℕ → Option ℕ) (UC : Finset (UComponent ℕ ℕ)) : Prop where
  lo : 1 ≤ alpha
  hi : alpha ≤ x.cCfg.κ + 1
  isPartial : x.G.IsPartialColoring x.cCfg.κ χC
  sep : x.G.IsSeparable x.cCfg.κ χC UC
  uEdges_sub : EdgeGraph.uEdges UC ⊆ EdgeGraph.uEdges U₀
  halved : ∀ β ∈ Finset.Ico 1 alpha,
    2 * (EdgeGraph.uEdgesOfColor UC β).card ≤ (EdgeGraph.uEdgesOfColor U₀ β).card
  uncol_le : (x.G.uncolored χC).card ≤ (x.G.uncolored x.χ).card
  pot_le : (x.G.uncolored x.χ).card ≤
    3 * ((EdgeGraph.uFans UC).card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card)) +
      (EdgeGraph.uEdges UC).card
  colorCount_le : ∀ γ, x.G.colorCount χC γ ≤
    x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card)

/-- **Lemma 6.2 (`Construct-U-Fans`, Section 7)**: deterministic, linear-space Word-RAM program
under `rdictOracle w dp isPriv`, running in `O(m' + Δ · λ + 1)` oracle steps and returning all
scratch memory zeroed (`Assn.free`). -/
theorem constructUFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fInitUEdges fColorStep fStripUEdges : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (constructUFansProg fInitUEdges fColorStep fStripUEdges))
    (isPriv : ℕ → Bool)
    (hInit : OMeets (rdictOracle w dp isPriv) w p fInitUEdges
      ((initUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40))
    (hColorStep : OMeets (rdictOracle w dp isPriv) w p fColorStep
      ((constructUFansColorSpec w).withCost fun x _ =>
        72000 * (x.G.colorCount x.χ x.α + (x.G.uncolored x.χ).card) +
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 2400))
    (hStrip : OMeets (rdictOracle w dp isPriv) w p fStripUEdges
      ((uStripUEdgesSpec w).withCost fun (cCfg, _, _, _, U, _) _ =>
        1460 * (EdgeGraph.uEdges U).card + 220 * cCfg.κ + 80)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((constructUFansSpec w).withCost fun x _ =>
        430000 * (x.cCfg.m + x.degBound * (x.G.uncolored x.χ).card + 1)) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_apply (show Assn.free scratchBase (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) =
    Assn.list scratchBase (List.replicate (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) 0) from rfl)
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hχ₀ : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hcW : ColoringWordOk w x.cCfg := by assumption
  have hκ_eq : x.uCfg.κ = x.cCfg.κ := by assumption
  have hκ_pos : 1 ≤ x.cCfg.κ := by assumption
  have hm_pos : 1 ≤ x.cCfg.m := by assumption
  have hκ1_lt : x.cCfg.κ + 1 < 2 ^ w := hcW.κ_lt
  have hsc_le : scratchBase + constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ ≤ 2 ^ w := by
    have hmem : List.replicate (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) 0 ≠ [] →
        scratchBase + (List.replicate (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) 0).length ≤ 2 ^ w := by
      assumption
    have hne : List.replicate (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) 0 ≠ [] := by
      unfold constructScratchSize; simp
    have h := hmem hne; simp at h; exact h
  have hsc_expand : scratchBase + (33 * x.cCfg.m + 2 * x.cCfg.n + 4 * x.cCfg.κ + 30) ≤ 2 ^ w := hsc_le
  sep_apply (show Assn.list scratchBase (List.replicate (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) 0) =
    Assn.free scratchBase (constructScratchSize x.cCfg.n x.cCfg.m x.cCfg.κ) from rfl)
  sep_apply constructScratch_eq scratchBase x.cCfg.n x.cCfg.m x.cCfg.κ
  -- Compute all 10 scratch pointers
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  -- Step 1: `initUEdgesProg`
  have hdeg_ok := hPre.deg_ok
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.idMap) with hU₀_sep hU₀_fans _ hU₀_card hU₀_cols _
  sep_step; subst hkp1
  set lam := (x.G.uncolored x.χ).card with hlam_def
  let colorBud : ℕ → ℕ := fun β =>
    72000 * x.G.colorCount x.χ β + 216000 * lam +
    (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor U' β).card + 2500
  have hlam_le_m : lam ≤ x.cCfg.m := by
    have hsub : x.G.uncolored x.χ ⊆ x.G.edges := Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub; rw [hE, Finset.card_range] at hc; exact hc
  have hIco_eq_Icc : Finset.Ico 1 (x.cCfg.κ + 1) = Finset.Icc 1 x.cCfg.κ := by
    ext β; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have hsum_lam : ∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), (EdgeGraph.uEdgesOfColor U' β).card = lam := by
    rw [hIco_eq_Icc, EdgeGraph.sum_card_uEdgesOfColor hU₀_cols, hU₀_card]
  have hsum_cc : ∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), x.G.colorCount x.χ β ≤ x.cCfg.m := by
    rw [hIco_eq_Icc]
    have h1 := EdgeGraph.sum_colorCount_le_card_edges (G := x.G) (κ := x.cCfg.κ) (χ := x.χ)
    rw [hE, Finset.card_range] at h1; exact h1
  have hcard_Ico : (Finset.Ico 1 (x.cCfg.κ + 1)).card = x.cCfg.κ := by simp
  have hκ_le_m1 : x.cCfg.κ ≤ x.cCfg.m + 1 := by
    have := hPre.κ_le; have := hPre.degBound_le_m; omega
  have hsum_bud : ∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), colorBud β ≤
      422500 * x.cCfg.m + 238600 * (x.degBound * lam) + 2500 := by
    have hsplit : ∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), colorBud β =
        72000 * (∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), x.G.colorCount x.χ β) +
        x.cCfg.κ * (216000 * lam) +
        (22600 * x.degBound + 131520) * (∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), (EdgeGraph.uEdgesOfColor U' β).card) +
        x.cCfg.κ * 2500 := by
      dsimp only [colorBud]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.sum_const,
        smul_eq_mul, smul_eq_mul, hcard_Ico]
      ring
    rw [hsplit, hsum_lam]
    have hκ_lam : x.cCfg.κ * (216000 * lam) ≤ 216000 * (x.degBound * lam) + 216000 * x.cCfg.m := by
      have h1 : x.cCfg.κ * (216000 * lam) ≤ (x.degBound + 1) * (216000 * lam) :=
        Nat.mul_le_mul_right _ hPre.κ_le
      have h2 : (x.degBound + 1) * (216000 * lam) = 216000 * (x.degBound * lam) + 216000 * lam := by ring
      omega
    have h22600 : (22600 * x.degBound + 131520) * lam =
        22600 * (x.degBound * lam) + 131520 * lam := by ring
    omega
  have hinit_inv : ConstructLoopInv x U' 1 x.χ U' :=
    ⟨le_rfl, by omega, hχ₀, hU₀_sep, Finset.Subset.refl _,
     fun β hβ => by simp at hβ, le_rfl, by simp [hU₀_card, hlam_def], fun _ => by simp⟩
  set s0 := scratchBase + 29 * x.cCfg.m + 2 * x.cCfg.n + 19
  -- Step 2: `for alpha in 1 .. κ + 1`
  sep_for (fun alpha (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × DictState) =>
    ⟨[cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, scratchBase,
        x.cCfg.m + x.cCfg.m, 4 * x.cCfg.m, 8 * x.cCfg.m, 16 * x.cCfg.m, 24 * x.cCfg.m,
        28 * x.cCfg.m, 29 * x.cCfg.m, x.cCfg.n + x.cCfg.n,
        s0, s0 + x.cCfg.m, s0 + x.cCfg.m + 8, s0 + 2 * x.cCfg.m + 8, s0 + 3 * x.cCfg.m + 8,
        s0 + 4 * x.cCfg.m + 8, s0 + 4 * x.cCfg.m + 8 + x.cCfg.κ,
        s0 + 4 * x.cCfg.m + 8 + 2 * x.cCfg.κ, s0 + 4 * x.cCfg.m + 8 + 3 * x.cCfg.κ,
        s0 + 4 * x.cCfg.m + 9 + 4 * x.cCfg.κ, 0, x.cCfg.κ + 1, alpha, 0, 0],
      st.2.2.2,
      ConstructLoopInv x U' alpha st.1 st.2.1,
      ((∑ β ∈ Finset.Ico alpha (x.cCfg.κ + 1), colorBud β : ℕ) : ℤ) +
        1460 * lam + 220 * x.cCfg.κ + 140,
      [coloringDS w cH x.cCfg x.G st.1 st.2.2.2,
       uCompDS w uH x.cCfg x.uCfg x.G st.1 st.2.1 st.2.2.1 st.2.2.2,
       Assn.free scratchBase (29 * x.cCfg.m + 2 * x.cCfg.n + 19),
       Assn.free s0 x.cCfg.m,
       Assn.free (s0 + x.cCfg.m) 8,
       Assn.free (s0 + x.cCfg.m + 8) x.cCfg.m,
       Assn.free (s0 + 2 * x.cCfg.m + 8) x.cCfg.m,
       Assn.free (s0 + 3 * x.cCfg.m + 8) x.cCfg.m,
       Assn.free (s0 + 4 * x.cCfg.m + 8) x.cCfg.κ,
       Assn.free (s0 + 4 * x.cCfg.m + 8 + x.cCfg.κ) x.cCfg.κ,
       Assn.free (s0 + 4 * x.cCfg.m + 8 + 2 * x.cCfg.κ) x.cCfg.κ,
       Assn.free (s0 + 4 * x.cCfg.m + 8 + 3 * x.cCfg.κ) (x.cCfg.κ + 1),
       Assn.free (s0 + 4 * x.cCfg.m + 9 + 4 * x.cCfg.κ) 2]⟩)
    with ⟨χC, UC, idMapC, dsC⟩
  · -- Loop body: `1 ≤ alpha < x.cCfg.κ + 1`
    have hinvC : ConstructLoopInv x U' alpha χC UC := by assumption
    let cCtx : ConstructColorCtx :=
      ⟨x.cCfg, x.uCfg, x.G, x.degBound, alpha, χC, UC, idMapC, x.cCfg.κ⟩
    have hcPre : ConstructColorPre w cCtx :=
      ⟨hPre.fpW, hPre.simp, hinvC.sep, hPre.ends_lt, hPre.deg_le, hPre.deg_ok,
       hPre.degBound_le_κ, by dsimp only [cCtx]; rw [hκ_eq]; omega⟩
    have hsum_step : ∑ β ∈ Finset.Ico alpha (x.cCfg.κ + 1), colorBud β =
        colorBud alpha + ∑ β ∈ Finset.Ico (alpha + 1) (x.cCfg.κ + 1), colorBud β :=
      Finset.sum_eq_sum_Ico_succ_bot hhi colorBud
    have hcc_bound : x.G.colorCount χC alpha + (x.G.uncolored χC).card ≤
        x.G.colorCount x.χ alpha + 3 * lam := by
      have h1 := hinvC.colorCount_le alpha; have h2 := hinvC.uncol_le; omega
    have hlam_α_le : (EdgeGraph.uEdgesOfColor UC alpha).card ≤ (EdgeGraph.uEdgesOfColor U' alpha).card :=
      Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hinvC.uEdges_sub)
    have hmul_α : (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor UC alpha).card ≤
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor U' alpha).card :=
      Nat.mul_le_mul_left _ hlam_α_le
    sep_step from cCtx with hcPost
    dsimp only [cCtx] at *
    have hnext_inv : ConstructLoopInv x U' (alpha + 1) χ' U'_1 := by
      refine ⟨by omega, by omega, hcPost.isPartial, hcPost.sep,
        Finset.Subset.trans hcPost.uEdges_sub hinvC.uEdges_sub, ?_,
        le_trans hcPost.uncol_le hinvC.uncol_le, ?_, ?_⟩
      · intro β hβ
        rw [Finset.mem_Ico] at hβ
        by_cases hβα : β = alpha
        · subst hβα
          have h1 : 2 * (EdgeGraph.uEdgesOfColor U'_1 β).card ≤ (EdgeGraph.uEdgesOfColor UC β).card :=
            hcPost.halved
          omega
        · have hprev := hinvC.halved β (Finset.mem_Ico.mpr ⟨hβ.1, by omega⟩)
          have hmono : (EdgeGraph.uEdgesOfColor U'_1 β).card ≤ (EdgeGraph.uEdgesOfColor UC β).card :=
            Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hcPost.uEdges_sub)
          omega
      · have h1 := hinvC.pot_le
        have h2 : 3 * (EdgeGraph.uFans UC).card + (EdgeGraph.uEdges UC).card ≤
            3 * ((EdgeGraph.uFans U'_1).card + 2 * ((x.G.uncolored χC).card - (x.G.uncolored χ').card)) +
              (EdgeGraph.uEdges U'_1).card := hcPost.pot_le
        have hu1 := hinvC.uncol_le
        have hu2 : (x.G.uncolored χ').card ≤ (x.G.uncolored χC).card := hcPost.uncol_le
        omega
      · intro γ
        have h1 := hinvC.colorCount_le γ
        have h2 : x.G.colorCount χ' γ ≤
            x.G.colorCount χC γ + 2 * ((x.G.uncolored χC).card - (x.G.uncolored χ').card) :=
          hcPost.colorCount_le γ
        have hu1 := hinvC.uncol_le
        have hu2 : (x.G.uncolored χ').card ≤ (x.G.uncolored χC).card := hcPost.uncol_le
        omega
    have hcred_step :
        72000 * (x.G.colorCount χC alpha + (x.G.uncolored χC).card) +
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor UC alpha).card + 2400 + 60 ≤
        colorBud alpha := by
      dsimp only [colorBud]; omega
    sep_step
  · -- After color loop: `alpha = x.cCfg.κ + 1`, strip remaining u-edges via `fStripUEdges`
    have hinvEnd : ConstructLoopInv x U' (x.cCfg.κ + 1) χC UC := by assumption
    have hcolsEnd : ∀ e ∈ EdgeGraph.uEdges UC, e.color ∈ Finset.Icc 1 x.cCfg.κ := fun e he =>
      hU₀_cols e (hinvEnd.uEdges_sub he)
    have huE_le_lam : (EdgeGraph.uEdges UC).card ≤ lam := by
      have := Finset.card_le_card hinvEnd.uEdges_sub; rw [hU₀_card] at this; exact this
    have hhalved_sum : 2 * (EdgeGraph.uEdges UC).card ≤ lam := by
      calc 2 * (EdgeGraph.uEdges UC).card
          = 2 * ∑ β ∈ Finset.Icc 1 x.cCfg.κ, (EdgeGraph.uEdgesOfColor UC β).card := by
            rw [EdgeGraph.sum_card_uEdgesOfColor hcolsEnd]
        _ = ∑ β ∈ Finset.Icc 1 x.cCfg.κ, 2 * (EdgeGraph.uEdgesOfColor UC β).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ β ∈ Finset.Icc 1 x.cCfg.κ, (EdgeGraph.uEdgesOfColor U' β).card := by
            refine Finset.sum_le_sum fun β hβ => hinvEnd.halved β (hIco_eq_Icc.symm ▸ hβ)
        _ = lam := by rw [← hIco_eq_Icc]; exact hsum_lam
    have h716 : lam ≤ 18 * (lam - (x.G.uncolored χC).card) ∨
        lam ≤ 18 * (EdgeGraph.uFanCollection UC).card := by
      rw [EdgeGraph.card_uFanCollection]
      have hpot := hinvEnd.pot_le
      omega
    have hpost : ConstructUFansPost x χC (EdgeGraph.uFanCollection UC) :=
      ⟨hinvEnd.isPartial, hinvEnd.sep.subset (EdgeGraph.uFanCollection_subset UC),
       fun g hg => (EdgeGraph.mem_uFanCollection.mp hg).2, hinvEnd.uncol_le, h716,
       fun γ => by have := hinvEnd.colorCount_le γ; omega⟩
    sep_step from (x.cCfg, x.uCfg, x.G, χC, UC, idMapC)
    sep_apply (constructScratch_eq scratchBase x.cCfg.n x.cCfg.m x.cCfg.κ).symm
    sep_step

/-- Alias naming `constructUFansProg_omeets` after **Lemma 6.2** (`lem:build u-fans`). -/
abbrev lemma_6_2_prog := @constructUFansProg_omeets

/-- Non-vacuity witness for `ConstructUFansPre`: on `K₂` (`n = 2`, `m = 1`, `Δ = 1`, `κ = 2`,
word size `w = 10`), all fields of `ConstructUFansPre` hold simultaneously. -/
theorem constructUFansPre_nonvacuous_K2 :
    ∃ x : ConstructUFansCtx, ConstructUFansPre 10 x := by
  let G : EdgeGraph ℕ ℕ :=
    { edges := {0}, ends := fun _ => s(0, 1),
      loopless := fun e _ => by simp [Sym2.IsDiag] }
  let cCfg : ColoringCfg :=
    ⟨2, 1, 2, .simple, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16⟩
  let uCfg : UCompCfg := ⟨1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16⟩
  refine ⟨⟨cCfg, uCfg, G, 1, fun _ => none, fun _ => none⟩,
    ⟨⟨by dsimp [cCfg, FanPoolCfg.ofScratch]; omega,
      by dsimp [cCfg, FanPoolCfg.ofScratch]; omega,
      by dsimp [cCfg, FanPoolCfg.ofScratch]; omega,
      by omega⟩, ?_, ?_, ?_, ?_, by dsimp [cCfg]; omega, by dsimp [cCfg]; omega,
      by dsimp [cCfg]; omega⟩⟩
  · intro e₁ he₁ e₂ he₂ _
    simp only [G, Finset.mem_singleton] at he₁ he₂; omega
  · intro e he v hv
    simp only [G, Finset.mem_singleton] at he; subst he
    simp only [G, Sym2.mem_iff] at hv
    dsimp [cCfg]; rcases hv with rfl | rfl <;> omega
  · intro v _
    change (G.incident v).card ≤ 1
    calc (G.incident v).card ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = 1 := by simp [G]
  · intro v _
    change (G.incident v).card + 1 ≤ 2
    have h1 : (G.incident v).card ≤ 1 := by
      calc (G.incident v).card ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = 1 := by simp [G]
    omega

end Vizing.Sec7Prog
