module

public import Vizing.MultiConstructProg.PruneProg
public import Vizing.MultiConstructProg.ReduceProg
public import Vizing.MultiConstructProg.ExtractProg

/-!
# Multigraph `Construct-U-Fans` (`Vizing/MultiConstructProg/MainProg.lean`)

Implements and verifies multigraph Algorithm 4 (`Construct-U-Fans`, Appendix A.3 / Lemma A.7)
as a deterministic, linear-space Word-RAM program under `rdictOracle w dp isPriv`:

* `multiFanPoolDS_pref_congr`: congruence of `multiFanPoolDS` when `pref₁` and `pref₂` agree on `ℱ`.
* `multiConstructUFansStepProg`: one outer-loop iteration for color `α` (`fanPoolInitProg` +
  `multiPruneVizingFansProg` + `multiReduceUEdgesProg`), returning `multiFanPoolFree` and
  `ParDictClean` in `51000 * (colorCount G χ α + (G.uncolored χ).card) +
  (42020 * degBound + 126430) * (uEdgesOfColor U α).card + 5400` oracle steps.
* `multiConstructUFansProg` (**Lemma A.7 / `lemma_A_7_prog`**): initializes u-edges
  (`multiInitUEdgesProg`, Lemma 7.14), loops `α = 1 .. κ` calling `multiConstructUFansStepProg`,
  and extracts pure u-fans (`extractUFansProg`), returning a separable collection `U'` of u-fans
  satisfying `lam ≤ 18 * (|uncolored χ₀| - |uncolored χ'|) ∨ lam ≤ 18 * U'.card`, with
  `ParDictClean`, `multiFanPoolFree`, all scratch arrays zeroed (`Assn.free`), and total oracle
  step count `65000 * cCfg.m + 480000 * degBound * (G.uncolored χ₀).card` (`O(m + Δ · λ)`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### Helper lemmas -/

private theorem deg_le_all_of_ends_lt {G : EdgeGraph ℕ ℕ} {n degBound : ℕ}
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    (hdeg : ∀ v < n, G.deg v ≤ degBound) (v : ℕ) :
    G.deg v ≤ degBound := by
  by_cases hv : v < n
  · exact hdeg v hv
  · have hemp : G.incident v = ∅ := by
      ext e; simp only [EdgeGraph.mem_incident, Finset.notMem_empty, iff_false, not_and]
      intro he hve; exact hv (hends e he v hve)
    simp [EdgeGraph.deg, hemp]

private theorem degBound_pos_of_m_pos {G : EdgeGraph ℕ ℕ} {m degBound : ℕ}
    (hE : G.edges = Finset.range m) (hm : 1 ≤ m) (hdeg : ∀ v, G.deg v ≤ degBound) :
    1 ≤ degBound := by
  have h0 : (0 : ℕ) ∈ G.edges := by rw [hE, Finset.mem_range]; omega
  cases h0e : G.ends 0 using Sym2.ind with
  | _ u v =>
    have hu : u ∈ G.ends 0 := by rw [h0e]; exact Sym2.mem_mk_left _ _
    have hpos : 1 ≤ G.deg u := Finset.card_pos.mpr ⟨0, EdgeGraph.mem_incident.mpr ⟨h0, hu⟩⟩
    exact le_trans hpos (hdeg u)

/-! ### `multiConstructUFansStepProg`: one iteration of Algorithm 4 for color `α` -/

/-- One outer-loop iteration of multigraph Algorithm 4 (`Construct-U-Fans`) for color `alpha`:
initializes `FanPool` from `multiFanPoolFree`, runs `multiPruneVizingFansProg`, and runs
`multiReduceUEdgesProg` (which tears `multiFanPoolDS` back down to `multiFanPoolFree`). -/
wram_def multiConstructUFansStepProg (fPoolInit fPrune fReduce : ℕ)
    (cH, uH, D, fpH, metaBuf, n, m,
      fanRec, fanFree, leafPool, leafFree,
      activeFans, vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE,
      alpha, mu, vCap, cCap, snapBuf, compBuf, ueU, ueV, ueE,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf) {
  d0 := fPoolInit(fpH, n, m, fanRec, fanFree, leafPool, leafFree,
    activeFans, vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE)
  cnt := fPrune(cH, uH, D, fpH, metaBuf, alpha, mu, vCap, cCap,
    snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
    seenVertex, seenColor, qCol, qPar, outBuf)
  d1 := fReduce(cH, uH, fpH, metaBuf, D, snapBuf, vBuf, eBuf, pBuf, outBuf)
  return 0
}

structure MultiConstructStepCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  μ : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)

structure MultiConstructStepPre (w : ℕ) (x : MultiConstructStepCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  fpW : FanPoolWordOk w x.fpCfg
  mode_multi : x.cCfg.mode = .multi
  mult_le : ∀ u v : ℕ, x.G.mult u v ≤ x.μ
  mu_le_deg : x.μ ≤ x.degBound
  sep : x.G.IsSeparable x.cCfg.κ x.χ x.U
  deg_le : ∀ v < x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_mu_le : ∀ v < x.cCfg.n, x.G.deg v + x.μ ≤ x.cCfg.κ
  α_le : x.α ≤ x.uCfg.κ

structure MultiConstructStepPost (x : MultiConstructStepCtx)
    (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  uEdges_sub : EdgeGraph.uEdges U' ⊆ EdgeGraph.uEdges x.U
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  halved : 2 * (EdgeGraph.uEdgesOfColor U' x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)
  pot_le : 3 * (EdgeGraph.uFans x.U).card + (EdgeGraph.uEdges x.U).card ≤
    3 * ((EdgeGraph.uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (EdgeGraph.uEdges U').card

def multiConstructStepSpec (w : ℕ) : OSpec DictState MultiConstructStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.fpCfg.n, x.fpCfg.m,
          x.fpCfg.fanRec, x.fpCfg.fanFree, x.fpCfg.leafPool, x.fpCfg.leafFree,
          x.fpCfg.activeFans, x.fpCfg.vFanId, x.fpCfg.vFanPos, x.fpCfg.edgeFan,
          x.fpCfg.edgeFromV, x.fpCfg.edgePrevE, x.fpCfg.edgeNextE,
          x.α, x.μ, x.degBound, x.degBound + x.μ,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        ParDictClean ds ∧
        MultiConstructStepPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.degBound * Assn.free eBuf x.degBound * Assn.free pBuf x.degBound *
      Assn.free cBuf (x.degBound + x.μ) *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.degBound * Assn.free qPar x.degBound * Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.fpCfg.n, x.fpCfg.m,
          x.fpCfg.fanRec, x.fpCfg.fanFree, x.fpCfg.leafPool, x.fpCfg.leafFree,
          x.fpCfg.activeFans, x.fpCfg.vFanId, x.fpCfg.vFanPos, x.fpCfg.edgeFan,
          x.fpCfg.edgeFromV, x.fpCfg.edgePrevE, x.fpCfg.edgeNextE,
          x.α, x.μ, x.degBound, x.degBound + x.μ,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧ MultiConstructStepPost x χ' U'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.degBound * Assn.free eBuf x.degBound * Assn.free pBuf x.degBound *
      Assn.free cBuf (x.degBound + x.μ) *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.degBound * Assn.free qPar x.degBound * Assn.free outBuf 2

theorem multiConstructUFansStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPoolInit fPrune fReduce : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiConstructUFansStepProg fPoolInit fPrune fReduce))
    (isPriv : ℕ → Bool)
    (hPoolInit : OMeets (rdictOracle w dp isPriv) w p fPoolInit
      (((fanPoolInitSpec w).withCost fun _ _ => 170).toOSpec DictState))
    (hPrune : OMeets (rdictOracle w dp isPriv) w p fPrune
      ((multiPruneVizingFansSpec w).withCost fun x _ =>
        (5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 14450) *
          (uEdgesOfColor x.U x.α).card + 600))
    (hReduce : OMeets (rdictOracle w dp isPriv) w p fReduce
      ((multiReduceUEdgesSpec w).withCost fun x _ =>
        51000 * EdgeGraph.colorCount x.G x.χ x.α +
          (24200 * x.degBound + 10400 * x.μ + 111000) * x.ℱ₀.card +
          150 * x.lb + 980 * x.fb + 4500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiConstructStepSpec w).withCost fun x _ =>
        51000 * (EdgeGraph.colorCount x.G x.χ x.α + (x.G.uncolored x.χ).card) +
          (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 5400) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hClean hPre
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hE_fp : x.G.edges = Finset.range x.fpCfg.m := hPre.m_eq ▸ hE_eq
  have hfpW := hPre.fpW
  -- Step 1: `fanPoolInitProg` + wrap into empty `multiFanPoolDS`
  sep_apply (show multiFanPoolFree fpH metaBuf x.fpCfg =
      fanPoolFree fpH x.fpCfg * Assn.free metaBuf (3 * x.fpCfg.m) from rfl)
  sep_step from (x.fpCfg, x.G)
  have hmeta_free : Assn.free metaBuf (3 * x.fpCfg.m) = Assn.list metaBuf (List.replicate (3 * x.fpCfg.m) 0) := rfl
  sep_apply hmeta_free
  have hps_empty : poolSet (∅ : Finset (MultiVizingFan ℕ ℕ)) = ∅ := by simp [poolSet]
  have hpm_empty : poolMap (fun _ : ℕ => (none : Option (MultiVizingFan ℕ ℕ))) = fun _ => none := rfl
  have hM0 : MultiMetaInv x.fpCfg ∅ (fun _ => none) (fun _ => (0, 0, 0)) (fun _ => []) (fun _ => [])
      (List.replicate (3 * x.fpCfg.m) 0) := MultiMetaInv.empty x.fpCfg (fun _ => (0, 0, 0))
  have hfp_empty_eq : fanPoolDS w fpH x.fpCfg x.G ∅ (fun _ => none) (fun _ => []) ∅ 0 0 =
      fanPoolDS w fpH x.fpCfg x.G (poolSet ∅) (poolMap (fun _ => none)) (fun _ => []) ∅ 0 0 := by
    rw [hps_empty, hpm_empty]
  sep_apply hfp_empty_eq
  sep_apply multiFanPoolDS_intro hM0
  -- Step 2: `multiPruneVizingFansProg`
  let pCtx : MultiPruneVizingFansCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.μ, x.α, x.χ, x.U, x.idMap,
     x.degBound, x.degBound + x.μ, x.degBound⟩
  have hpPre : MultiPruneVizingFansPre w pCtx :=
    ⟨hPre.n_eq, hPre.m_eq, hPre.fpW, hPre.mode_multi, hPre.mult_le, hPre.sep, hends_lt,
     fun v hv => hPre.deg_le v (mem_activeVerts.mp hv).1, hPre.deg_mu_le,
     fun v hv => active_deg_succ_le_kappa hPre.mult_le hPre.deg_mu_le hv,
     le_rfl, le_rfl, le_rfl, hPre.α_le⟩
  sep_step from pCtx with _ hClean1 hpPost
  dsimp only [pCtx] at hpPost ⊢
  -- Step 3: `multiReduceUEdgesProg`
  sep_apply multiFanPoolDS_pref_congr hpPost.pref_empty
  have hsnap_eq : Assn.free snapBuf x.cCfg.m = Assn.free snapBuf x.fpCfg.m := by rw [hPre.m_eq]
  sep_apply hsnap_eq
  have hinp1 : MultiReduceInput x.G x.cCfg.κ x.μ χ' x.α U' ℱ :=
    ⟨hpPost.isPartial, hpPost.sep, hpPost.good⟩
  let rCtx : MultiReduceUEdgesCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, χ', U', idMap', ℱ, fanMap, fMeta,
     (uEdgesOfColor x.U x.α).card, x.degBound * (uEdgesOfColor x.U x.α).card, x.degBound⟩
  have hrPre : MultiReduceUEdgesPre rCtx :=
    ⟨hPre.mode_multi, hPre.m_eq, hPre.n_eq, deg_le_all_of_ends_lt hends_lt hPre.deg_le, le_rfl, hinp1, hpPost.meta_ok⟩
  sep_step from rCtx with hpart2 hsep2 hhalf2 hdelta2 hClean2
  dsimp only [rCtx] at hpart2 hsep2 hhalf2 hdelta2 hClean2 ⊢
  sep_apply hsnap_eq.symm
  -- Combine postconditions and bound total step cost
  have hlam1_le : (EdgeGraph.uEdgesOfColor U' x.α).card ≤ (EdgeGraph.uEdgesOfColor x.U x.α).card :=
    Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hpPost.uEdges_sub)
  have hℱ_card : ℱ.card = (EdgeGraph.uEdgesOfColor U' x.α).card :=
    hpPost.good.matchesUEdges.card_eq hpPost.good.vertexDisjoint
  have hpost_fin : MultiConstructStepPost x st'.χ st'.U := by
    refine ⟨hpart2, hsep2, Finset.Subset.trans hdelta2.uEdges_sub hpPost.uEdges_sub,
      le_trans hdelta2.uncolored_le hpPost.uncol_le, ?_, ?_, ?_⟩
    · omega
    · intro γ
      have h1 := hpPost.colorCount_le γ
      have h2 := hdelta2.colorCount_le γ
      have hu1 := hpPost.uncol_le; have hu2 := hdelta2.uncolored_le
      dsimp only [pCtx, initMultiReduceState] at h1 h2 hu1 hu2
      omega
    · have h1 := hpPost.pot_le
      have h2 := hdelta2.potential_le
      have hu1 := hpPost.uncol_le; have hu2 := hdelta2.uncolored_le
      dsimp only [pCtx, initMultiReduceState] at h1 h2 hu1 hu2
      omega
  have hcost_bound :
      ((5500 * x.degBound + 620 * x.μ + 1100 * x.degBound + 25 * (x.degBound + x.μ) + 14450) *
          (uEdgesOfColor x.U x.α).card + 600) +
      (51000 * EdgeGraph.colorCount x.G χ' x.α +
          (24200 * x.degBound + 10400 * x.μ + 111000) * ℱ.card +
          150 * (x.degBound * (uEdgesOfColor x.U x.α).card) +
          980 * (uEdgesOfColor x.U x.α).card + 4500) + 270 ≤
      51000 * (EdgeGraph.colorCount x.G x.χ x.α + (x.G.uncolored x.χ).card) +
        (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 5400 := by
    set la := (EdgeGraph.uEdgesOfColor x.U x.α).card
    have hμ_le := hPre.mu_le_deg
    have hcc1 : EdgeGraph.colorCount x.G χ' x.α ≤
        EdgeGraph.colorCount x.G x.χ x.α + (x.G.uncolored x.χ).card := by
      have h1 := hpPost.colorCount_le x.α; dsimp only [pCtx] at h1; omega
    have hℱ_le : ℱ.card ≤ la := by rw [hℱ_card]; exact hlam1_le
    have h1 : (5500 * x.degBound + 620 * x.μ + 1100 * x.degBound + 25 * (x.degBound + x.μ) + 14450) * la ≤
        (7270 * x.degBound + 14450) * la :=
      Nat.mul_le_mul_right la (by omega)
    have h2 : (24200 * x.degBound + 10400 * x.μ + 111000) * ℱ.card ≤
        (34600 * x.degBound + 111000) * la :=
      le_trans (Nat.mul_le_mul_left _ hℱ_le) (Nat.mul_le_mul_right la (by omega))
    have h3 : (7270 * x.degBound + 14450) * la + (34600 * x.degBound + 111000) * la +
        150 * (x.degBound * la) + 980 * la = (42020 * x.degBound + 126430) * la := by ring
    omega
  sep_step

/-! ### `multiConstructUFansProg` and `lemma_A_7_prog` -/

/-- **Multigraph Algorithm 4 (`Construct-U-Fans`, Appendix A.3 / Lemma A.7):**
1. Initializes the separable u-edge collection `U₀` (`multiInitUEdgesProg`, Lemma 7.14).
2. For each color `α = 1 .. κ`, runs `multiConstructUFansStepProg` (`fanPoolInit` +
   `multiPruneVizingFansProg` + `multiReduceUEdgesProg`).
3. Extracts the pure u-fan collection `uFanCollection U` (`extractUFansProg`). -/
wram_def multiConstructUFansProg (fInitUEdges fStep fExtractUFans : ℕ)
    (cH, uH, D, fpH, metaBuf, n, m, kappa,
      fanRec, fanFree, leafPool, leafFree,
      activeFans, vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE,
      mu, vCap, cCap, snapBuf, compBuf, ueU, ueV, ueE,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf) {
  d0 := fInitUEdges(cH, uH, m)
  for i in 0 .. kappa {
    alpha := i + 1
    d1 := fStep(cH, uH, D, fpH, metaBuf, n, m,
      fanRec, fanFree, leafPool, leafFree,
      activeFans, vFanId, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE,
      alpha, mu, vCap, cCap, snapBuf, compBuf, ueU, ueV, ueE,
      vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf)
  }
  d2 := fExtractUFans(cH, uH, kappa, snapBuf)
  return 0
}

structure MultiConstructUFansCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)

structure MultiConstructUFansPre (w : ℕ) (x : MultiConstructUFansCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  fpW : FanPoolWordOk w x.fpCfg
  mode_multi : x.cCfg.mode = .multi
  mult_le : ∀ u v : ℕ, x.G.mult u v ≤ x.μ
  mu_le_deg : x.μ ≤ x.degBound
  deg_le_m : x.degBound ≤ x.cCfg.m
  κ_le_2deg : x.cCfg.κ ≤ 2 * x.degBound
  deg_le : ∀ v < x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_mu_le : ∀ v < x.cCfg.n, x.G.deg v + x.μ ≤ x.cCfg.κ

/-- Specification of **multigraph Lemma A.7 (`Construct-U-Fans`)** as a deterministic Word-RAM
program under `rdictOracle w dp isPriv`, with linear scratch space and all buffers returned zeroed. -/
def multiConstructUFansSpec (w : ℕ) : OSpec DictState MultiConstructUFansCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.fpCfg.n, x.fpCfg.m, x.cCfg.κ,
          x.fpCfg.fanRec, x.fpCfg.fanFree, x.fpCfg.leafPool, x.fpCfg.leafFree,
          x.fpCfg.activeFans, x.fpCfg.vFanId, x.fpCfg.vFanPos, x.fpCfg.edgeFan,
          x.fpCfg.edgeFromV, x.fpCfg.edgePrevE, x.fpCfg.edgeNextE,
          x.μ, x.degBound, x.degBound + x.μ,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        ParDictClean ds ∧
        MultiConstructUFansPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ ∅ x.idMap ds *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.degBound * Assn.free eBuf x.degBound * Assn.free pBuf x.degBound *
      Assn.free cBuf (x.degBound + x.μ) *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.degBound * Assn.free qPar x.degBound * Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U_fans : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let lam := (x.G.uncolored x.χ).card
      ⌜args = [cH, uH, x.cCfg.dictH, fpH, metaBuf, x.fpCfg.n, x.fpCfg.m, x.cCfg.κ,
          x.fpCfg.fanRec, x.fpCfg.fanFree, x.fpCfg.leafPool, x.fpCfg.leafFree,
          x.fpCfg.activeFans, x.fpCfg.vFanId, x.fpCfg.vFanPos, x.fpCfg.edgeFan,
          x.fpCfg.edgeFromV, x.fpCfg.edgePrevE, x.fpCfg.edgeNextE,
          x.μ, x.degBound, x.degBound + x.μ,
          snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        r = 0 ∧
        x.G.IsPartialColoring x.cCfg.κ χ' ∧
        x.G.IsSeparable x.cCfg.κ χ' U_fans ∧
        (∀ g ∈ U_fans, ∃ f, g = .fan f) ∧
        (x.G.uncolored χ').card ≤ lam ∧
        (lam ≤ 18 * (lam - (x.G.uncolored χ').card) ∨ lam ≤ 18 * U_fans.card) ∧
        ParDictClean ds'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U_fans idMap' ds' *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.degBound * Assn.free eBuf x.degBound * Assn.free pBuf x.degBound *
      Assn.free cBuf (x.degBound + x.μ) *
      Assn.free seenVertex x.cCfg.n * Assn.free seenColor (x.cCfg.κ + 1) *
      Assn.free qCol x.degBound * Assn.free qPar x.degBound * Assn.free outBuf 2

private structure OuterConstructInv (x : MultiConstructUFansCtx) (U₀ : Finset (UComponent ℕ ℕ))
    (i : ℕ) (χC : ℕ → Option ℕ) (UC : Finset (UComponent ℕ ℕ)) (dsC : DictState) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χC
  sep : x.G.IsSeparable x.cCfg.κ χC UC
  uEdges_sub : EdgeGraph.uEdges UC ⊆ EdgeGraph.uEdges U₀
  halved : ∀ α, 1 ≤ α → α ≤ i →
    2 * (EdgeGraph.uEdgesOfColor UC α).card ≤ (EdgeGraph.uEdgesOfColor U₀ α).card
  uncol_le : (x.G.uncolored χC).card ≤ (x.G.uncolored x.χ).card
  pot_le : (x.G.uncolored x.χ).card ≤
    3 * ((EdgeGraph.uFans UC).card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card)) +
      (EdgeGraph.uEdges UC).card
  colorCount_le : ∀ γ, x.G.colorCount χC γ ≤
    x.G.colorCount x.χ γ + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χC).card)
  clean : ParDictClean dsC

/-- **Lemma A.7 (WordRAM form, `lemma_A_7_prog`):** deterministic multigraph `Construct-U-Fans`
under `rdictOracle w dp isPriv`, running in `65000 * m + 480000 * degBound * λ` (`O(m + Δ · λ)`)
oracle steps, returning a separable collection of pure u-fans with either `≥ λ / 18` newly colored
edges or `≥ λ / 18` u-fans, `ParDictClean`, `multiFanPoolFree`, and all scratch arrays zeroed. -/
theorem lemma_A_7_prog {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fInitUEdges fStep fExtractUFans : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiConstructUFansProg fInitUEdges fStep fExtractUFans))
    (isPriv : ℕ → Bool)
    (hInitUEdges : OMeets (rdictOracle w dp isPriv) w p fInitUEdges
      ((multiInitUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40))
    (hStep : OMeets (rdictOracle w dp isPriv) w p fStep
      ((multiConstructStepSpec w).withCost fun x _ =>
        51000 * (EdgeGraph.colorCount x.G x.χ x.α + (x.G.uncolored x.χ).card) +
          (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 5400))
    (hExtractUFans : OMeets (rdictOracle w dp isPriv) w p fExtractUFans
      ((extractUFansSpec w).withCost fun (cCfg, _, _, _, U, _) _ =>
        1450 * (EdgeGraph.uEdges U).card + 190 * cCfg.κ + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiConstructUFansSpec w).withCost fun x _ =>
        65000 * x.cCfg.m + 480000 * x.degBound * (x.G.uncolored x.χ).card) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hClean hPre
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hm_pos : 1 ≤ x.cCfg.m := by assumption
  have hu_κ : x.uCfg.κ = x.cCfg.κ := by assumption
  have hWc : ColoringWordOk w x.cCfg := by assumption
  have hpart0 : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hdeg_pos : 1 ≤ x.degBound :=
    degBound_pos_of_m_pos hE_eq hm_pos (deg_le_all_of_ends_lt hends_lt hPre.deg_le)
  -- Step 1: `multiInitUEdgesProg` (Lemma 7.14)
  have hmode0 := hPre.mode_multi; have hmult0 := hPre.mult_le; have hdmu0 := hPre.deg_mu_le
  have hm_eq := hPre.m_eq
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.idMap, x.μ) with _ hsep0 hfans0 _ hcard0 hcols0 _ hClean0
  -- Potential sums for outer loop `i = 0 .. κ - 1`
  set U0 := U'
  set lam := (x.G.uncolored x.χ).card
  let remColor : ℕ → ℕ := fun i => ∑ α ∈ Finset.Icc (i + 1) x.cCfg.κ, x.G.colorCount x.χ α
  let remUE : ℕ → ℕ := fun i => ∑ α ∈ Finset.Icc (i + 1) x.cCfg.κ, (EdgeGraph.uEdgesOfColor U0 α).card
  have hremColor0 : remColor 0 ≤ x.cCfg.m := by
    dsimp only [remColor]
    have h1 := EdgeGraph.sum_colorCount_le_card_edges (G := x.G) (κ := x.cCfg.κ) (χ := x.χ)
    rw [hE_eq, Finset.card_range] at h1; exact h1
  have hremUE0 : remUE 0 = lam := by
    dsimp only [remUE]
    rw [EdgeGraph.sum_card_uEdgesOfColor hcols0, hcard0]
  have hremColorκ : remColor x.cCfg.κ = 0 := by
    dsimp only [remColor]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hremUEκ : remUE x.cCfg.κ = 0 := by
    dsimp only [remUE]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  have hremColor_step : ∀ i < x.cCfg.κ, remColor i = x.G.colorCount x.χ (i + 1) + remColor (i + 1) := by
    intro i hi; dsimp only [remColor]
    have hs : Finset.Icc (i + 1) x.cCfg.κ = insert (i + 1) (Finset.Icc (i + 2) x.cCfg.κ) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
  have hremUE_step : ∀ i < x.cCfg.κ, remUE i = (EdgeGraph.uEdgesOfColor U0 (i + 1)).card + remUE (i + 1) := by
    intro i hi; dsimp only [remUE]
    have hs : Finset.Icc (i + 1) x.cCfg.κ = insert (i + 1) (Finset.Icc (i + 2) x.cCfg.κ) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp)]
  have hinit_outer : OuterConstructInv x U0 0 x.χ U0 ds_1 :=
    ⟨hpart0, hsep0, Finset.Subset.refl _, fun _ h1 h2 => by omega, le_rfl,
     by simp [hfans0, hcard0, lam], fun _ => by simp, hClean0⟩
  have hentry_cost :
      (1100 * x.cCfg.m + 40) + (9 * x.cCfg.κ + 8) +
      (51000 * remColor 0 + (42020 * x.degBound + 126430) * remUE 0 +
        (153000 * lam + 5500) * (x.cCfg.κ - 0) + (1450 * lam + 190 * x.cCfg.κ + 120)) + 100 ≤
      65000 * x.cCfg.m + 480000 * x.degBound * lam := by
    have hκ_2deg := hPre.κ_le_2deg; have hdeg_m := hPre.deg_le_m
    have h1 : (42020 * x.degBound + 126430) * remUE 0 ≤ 168450 * (x.degBound * lam) := by
      rw [hremUE0]
      calc (42020 * x.degBound + 126430) * lam
          ≤ (42020 * x.degBound + 126430 * x.degBound) * lam :=
            Nat.mul_le_mul_right lam (by omega)
        _ = 168450 * (x.degBound * lam) := by ring
    have h2 : 153000 * lam * x.cCfg.κ ≤ 306000 * (x.degBound * lam) := by
      calc 153000 * lam * x.cCfg.κ
          ≤ 153000 * lam * (2 * x.degBound) := Nat.mul_le_mul_left _ hκ_2deg
        _ = 306000 * (x.degBound * lam) := by ring
    have h3 : 1450 * lam ≤ 1450 * (x.degBound * lam) := by
      calc 1450 * lam = 1450 * (1 * lam) := by ring
        _ ≤ 1450 * (x.degBound * lam) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right lam hdeg_pos)
    have h4 : (153000 * lam + 5500) * (x.cCfg.κ - 0) = 153000 * lam * x.cCfg.κ + 5500 * x.cCfg.κ := by
      simp [Nat.add_mul]
    have h5 : 480000 * x.degBound * lam = 480000 * (x.degBound * lam) := by ring
    omega
  -- Step 2: loop `i = 0 .. κ - 1`, calling `multiConstructUFansStepProg` for `alpha = i + 1`
  sep_for (fun i (s : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × ℕ) =>
    let χC := s.1; let UC := s.2.1; let idMapC := s.2.2.1; let dsC := s.2.2.2.1
    let aT := s.2.2.2.2.1; let d1T := s.2.2.2.2.2
    ⟨[cH, uH, x.cCfg.dictH, fpH, metaBuf, x.fpCfg.n, x.fpCfg.m, x.cCfg.κ,
        x.fpCfg.fanRec, x.fpCfg.fanFree, x.fpCfg.leafPool, x.fpCfg.leafFree,
        x.fpCfg.activeFans, x.fpCfg.vFanId, x.fpCfg.vFanPos, x.fpCfg.edgeFan,
        x.fpCfg.edgeFromV, x.fpCfg.edgePrevE, x.fpCfg.edgeNextE,
        x.μ, x.degBound, x.degBound + x.μ,
        snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, pBuf, cBuf,
        seenVertex, seenColor, qCol, qPar, outBuf, 0, i, aT, d1T, 0],
      dsC,
      OuterConstructInv x U0 i χC UC dsC,
      ((51000 * remColor i + (42020 * x.degBound + 126430) * remUE i +
        (153000 * lam + 5500) * (x.cCfg.κ - i) + (1450 * lam + 190 * x.cCfg.κ + 120) : ℕ) : ℤ),
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idMapC dsC,
       multiFanPoolFree fpH metaBuf x.fpCfg,
       Assn.free snapBuf x.cCfg.m, Assn.free compBuf 8,
       Assn.free ueU x.cCfg.m, Assn.free ueV x.cCfg.m, Assn.free ueE x.cCfg.m,
       Assn.free vBuf x.degBound, Assn.free eBuf x.degBound, Assn.free pBuf x.degBound,
       Assn.free cBuf (x.degBound + x.μ),
       Assn.free seenVertex x.cCfg.n, Assn.free seenColor (x.cCfg.κ + 1),
       Assn.free qCol x.degBound, Assn.free qPar x.degBound, Assn.free outBuf 2]⟩)
    with ⟨χC, UC, idMapC, dsC, aT, d1T⟩
  · -- Loop body: color `alpha = i + 1`
    have hOInv : OuterConstructInv x U0 i χC UC dsC := by assumption
    have hi_lt : i < x.cCfg.κ := by assumption
    have hκ_lt : x.cCfg.κ + 1 < 2 ^ w := hWc.κ_lt
    sep_step
    let sCtx : MultiConstructStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.μ, i + 1, χC, UC, idMapC⟩
    have hsPre : MultiConstructStepPre w sCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.fpW, hPre.mode_multi, hPre.mult_le, hPre.mu_le_deg,
       hOInv.sep, hPre.deg_le, hPre.deg_mu_le, by dsimp only [sCtx]; omega⟩
    have hCleanC := hOInv.clean
    sep_step from sCtx
    · -- Cost step
      dsimp only [sCtx]
      have hrc := hremColor_step i hi_lt
      have hru := hremUE_step i hi_lt
      have hcc_i : x.G.colorCount χC (i + 1) + (x.G.uncolored χC).card ≤
          x.G.colorCount x.χ (i + 1) + 3 * lam := by
        have h1 := hOInv.colorCount_le (i + 1); have h2 := hOInv.uncol_le; omega
      have hue_le : (EdgeGraph.uEdgesOfColor UC (i + 1)).card ≤ (EdgeGraph.uEdgesOfColor U0 (i + 1)).card :=
        Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hOInv.uEdges_sub)
      have hmul_ue : (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor UC (i + 1)).card ≤
          (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor U0 (i + 1)).card :=
        Nat.mul_le_mul_left _ hue_le
      have hmul_ru : (42020 * x.degBound + 126430) * remUE i =
          (42020 * x.degBound + 126430) * (EdgeGraph.uEdgesOfColor U0 (i + 1)).card +
          (42020 * x.degBound + 126430) * remUE (i + 1) := by rw [hru, Nat.mul_add]
      have hsub_κ : x.cCfg.κ - i = (x.cCfg.κ - (i + 1)) + 1 := by omega
      have hmul_κ : (153000 * lam + 5500) * (x.cCfg.κ - i) =
          (153000 * lam + 5500) * (x.cCfg.κ - (i + 1)) + (153000 * lam + 5500) := by
        rw [hsub_κ, Nat.mul_add, Nat.mul_one]
      omega
    · -- Invariant preservation for `i + 1`
      have hCleanN : ParDictClean ds_2 := by assumption
      have hsPost : MultiConstructStepPost sCtx χ' U' := by assumption
      refine ⟨hsPost.isPartial, hsPost.sep, Finset.Subset.trans hsPost.uEdges_sub hOInv.uEdges_sub,
        ?_, le_trans hsPost.uncol_le hOInv.uncol_le, ?_, ?_, hCleanN⟩
      · intro α hα1 hα2
        by_cases hαeq : α = i + 1
        · subst hαeq
          have h1 := hsPost.halved
          have h2 : (EdgeGraph.uEdgesOfColor UC (i + 1)).card ≤ (EdgeGraph.uEdgesOfColor U0 (i + 1)).card :=
            Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hOInv.uEdges_sub)
          dsimp only [sCtx] at h1; omega
        · have h1 := hOInv.halved α hα1 (by omega)
          have h2 : (EdgeGraph.uEdgesOfColor U' α).card ≤ (EdgeGraph.uEdgesOfColor UC α).card :=
            Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hsPost.uEdges_sub)
          omega
      · have h1 := hOInv.pot_le; have h2 := hsPost.pot_le
        have hu1 := hOInv.uncol_le; have hu2 := hsPost.uncol_le
        dsimp only [sCtx] at h2 hu2; omega
      · intro γ
        have h1 := hOInv.colorCount_le γ; have h2 := hsPost.colorCount_le γ
        have hu1 := hOInv.uncol_le; have hu2 := hsPost.uncol_le
        dsimp only [sCtx] at h2 hu2; omega
  · -- Loop exit (`i = x.cCfg.κ`): run `extractUFansProg` and conclude Lemma 7.16 / Lemma A.7
    have hOInv : OuterConstructInv x U0 x.cCfg.κ χC UC dsC := by assumption
    have hcolsC : ∀ e ∈ EdgeGraph.uEdges UC, e.color ∈ Finset.Icc 1 x.cCfg.κ :=
      fun e he => hcols0 e (hOInv.uEdges_sub he)
    have hCleanC := hOInv.clean
    sep_step from (x.cCfg, x.uCfg, x.G, χC, UC, idMapC) with hClean_fin
    -- Lemma 7.16 dichotomy (`lam ≤ 18 * Ψ_c ∨ lam ≤ 18 * U_fans.card`)
    have hhalved_sum : 2 * (EdgeGraph.uEdges UC).card ≤ lam := by
      calc 2 * (EdgeGraph.uEdges UC).card
          = 2 * ∑ α ∈ Finset.Icc 1 x.cCfg.κ, (EdgeGraph.uEdgesOfColor UC α).card := by
            rw [EdgeGraph.sum_card_uEdgesOfColor hcolsC]
        _ = ∑ α ∈ Finset.Icc 1 x.cCfg.κ, 2 * (EdgeGraph.uEdgesOfColor UC α).card := by
            rw [Finset.mul_sum]
        _ ≤ ∑ α ∈ Finset.Icc 1 x.cCfg.κ, (EdgeGraph.uEdgesOfColor U0 α).card :=
            Finset.sum_le_sum fun α hα =>
              hOInv.halved α (Finset.mem_Icc.mp hα).1 (Finset.mem_Icc.mp hα).2
        _ = (EdgeGraph.uEdges U0).card := EdgeGraph.sum_card_uEdgesOfColor hcols0
        _ = lam := hcard0
    have huEdges_le_lam : (EdgeGraph.uEdges UC).card ≤ lam := by omega
    have hsep_fans : x.G.IsSeparable x.cCfg.κ χC (EdgeGraph.uFanCollection UC) :=
      hOInv.sep.subset (EdgeGraph.uFanCollection_subset UC)
    have hall_fans : ∀ g ∈ EdgeGraph.uFanCollection UC, ∃ f, g = .fan f :=
      fun g hg => (EdgeGraph.mem_uFanCollection.mp hg).2
    have hdich : lam ≤ 18 * (lam - (x.G.uncolored χC).card) ∨
        lam ≤ 18 * (EdgeGraph.uFanCollection UC).card := by
      rw [EdgeGraph.card_uFanCollection]
      have hpot := hOInv.pot_le
      omega
    have hpart_fin := hOInv.isPartial
    have huncol_fin := hOInv.uncol_le
    rw [hremColorκ, hremUEκ]
    sep_step

end Vizing.MultiConstructProg
