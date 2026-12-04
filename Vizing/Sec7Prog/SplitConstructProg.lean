module

public import Vizing.Sec7Prog.ConstructProg
public import Vizing.ExtendProg.CalleeSpecs

/-!
# Split-scratch `Construct-U-Fans` and `Extend-To` callee entry point (`Vizing/Sec7Prog/SplitConstructProg.lean`)

Provides the split-scratch layout `(vScrP, eScrP)` and 5-argument calling convention
`[cH, uH, Δ, vScrP, eScrP]` required by `Extend-To` (`Vizing/ExtendProg/CalleeSpecs.lean`,
`ConstructUFansProgCfg`, `constructUFansProgOSpec`, `ConstructUFansProgMeets`):

* `FanPoolCfg.ofSplit`: places the two reusable vertex-indexed arrays (`vFanId`, `vFanPos`,
  `2 * n` words) in `vScrP` and the remaining `29 * m + 19` words of `FanPool` in `eScrP`,
  allowing `Euler-Color` to allocate `O(n)` vertex scratch once at top level and carve only
  `O(m')` per-subproblem scratch from `eScrP`.
* `constructEdgeScratchSize m κ := 33 * m + 4 * κ + 30` (bounded by `37 * m + 34` when
  `κ = Δ + 1 ≤ m + 1`).
* `fanPoolInitSplitProg` (`MeetsPriv`, `300` steps): initializes `FanPoolCfg.ofSplit`.
* `constructUFansSplitColorProg` (`OMeets`): one color iteration `α` of Algorithm 4 using
  split scratch `(vScrP, eScrP)`.
* `constructUFansSplitProg` (`OMeets`): full Algorithm 4 (Lemma 6.2) on `(vScrP, eScrP)`.
* `constructUFansExtendProg` (`OMeets`): 5-argument entry point `[cH, uH, Δ, vScrP, eScrP]`
  reading `(n, m, κ)` from the `ColoringDS` header at `cH`, running `constructUFansSplitProg`,
  and directly discharging `Vizing.ExtendProg.ConstructUFansProgMeets` for the explicit
  configuration `sec7ConstructUFansProgCfg`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.ExtendProg
open scoped WordRAM.Sep

/-! ### Split-scratch layout `(vScrP, eScrP)` -/

/-- Split `FanPool` layout placing `vFanId` and `vFanPos` (`2 * n` words) in `vBase` and the
header plus all edge/slot/leaf arrays (`29 * m + 19` words) in `eBase`. -/
def FanPoolCfg.ofSplit (vBase eBase n m : ℕ) : FanPoolCfg where
  n := n
  m := m
  fanRec := eBase + 17
  fanFree := eBase + 17 + 12 * m
  leafPool := eBase + 17 + 13 * m
  leafFree := eBase + 17 + 21 * m
  activeFans := eBase + 17 + 23 * m
  vFanId := vBase
  vFanPos := vBase + n
  edgeFan := eBase + 19 + 25 * m
  edgeFromV := eBase + 19 + 26 * m
  edgePrevE := eBase + 19 + 27 * m
  edgeNextE := eBase + 19 + 28 * m

/-- Exact edge-indexed scratch size in words for `constructUFansSplitProg`:
`33 * m + 4 * κ + 30` (`≤ 37 * m + 34` whenever `κ ≤ m + 1`). -/
def constructEdgeScratchSize (m κ : ℕ) : ℕ :=
  33 * m + 4 * κ + 30

private theorem free_split_eq' {a s₁ s₂ s a' : ℕ} (hs : s = s₁ + s₂) (ha : a' = a + s₁) :
    Assn.free a s = Assn.free a s₁ * Assn.free a' s₂ := by
  rw [hs, ha, Assn.free_add']

/-- Split `Assn.free vBase (2 * n) * Assn.free eBase (29 * m + 19)` into
`fanPoolFree eBase (FanPoolCfg.ofSplit vBase eBase n m)`. -/
theorem fanPoolFree_ofSplit_eq (vBase eBase n m : ℕ) :
    Assn.free vBase (2 * n) * Assn.free eBase (29 * m + 19) =
      fanPoolFree eBase (FanPoolCfg.ofSplit vBase eBase n m) := by
  unfold fanPoolFree FanPoolCfg.ofSplit; dsimp only
  rw [free_split_eq' (a := vBase) (s₁ := n) (s₂ := n) (a' := vBase + n) (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 28 * m + 19) (s₂ := m) (a' := eBase + 19 + 28 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 27 * m + 19) (s₂ := m) (a' := eBase + 19 + 27 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 26 * m + 19) (s₂ := m) (a' := eBase + 19 + 26 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 25 * m + 19) (s₂ := m) (a' := eBase + 19 + 25 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 23 * m + 17) (s₂ := 2 * m + 2) (a' := eBase + 17 + 23 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 21 * m + 17) (s₂ := 2 * m) (a' := eBase + 17 + 21 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 13 * m + 17) (s₂ := 8 * m) (a' := eBase + 17 + 13 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 12 * m + 17) (s₂ := m) (a' := eBase + 17 + 12 * m)
        (by omega) (by omega),
      free_split_eq' (a := eBase) (s₁ := 17) (s₂ := 12 * m) (a' := eBase + 17)
        (by omega) (by omega)]
  ac_rfl

/-- Split `Assn.free eBase (constructEdgeScratchSize m κ)` into `FanPool`'s edge block
(`29 * m + 19` words) plus all ten auxiliary scratch buffers. -/
theorem constructSplitScratch_eq (eBase m κ : ℕ) :
    let s0 := eBase + 29 * m + 19
    Assn.free eBase (constructEdgeScratchSize m κ) =
      Assn.free eBase (29 * m + 19) *
      Assn.free s0 m *
      Assn.free (s0 + m) 8 *
      Assn.free (s0 + m + 8) m *
      Assn.free (s0 + 2 * m + 8) m *
      Assn.free (s0 + 3 * m + 8) m *
      Assn.free (s0 + 4 * m + 8) κ *
      Assn.free (s0 + 4 * m + 8 + κ) κ *
      Assn.free (s0 + 4 * m + 8 + 2 * κ) κ *
      Assn.free (s0 + 4 * m + 8 + 3 * κ) (κ + 1) *
      Assn.free (s0 + 4 * m + 9 + 4 * κ) 2 := by
  dsimp only; unfold constructEdgeScratchSize
  rw [free_split_eq' (s₁ := 33 * m + 4 * κ + 28) (s₂ := 2)
        (a' := eBase + 29 * m + 19 + 4 * m + 9 + 4 * κ) (by omega) (by omega),
      free_split_eq' (s₁ := 33 * m + 3 * κ + 27) (s₂ := κ + 1)
        (a' := eBase + 29 * m + 19 + 4 * m + 8 + 3 * κ) (by omega) (by omega),
      free_split_eq' (s₁ := 33 * m + 2 * κ + 27) (s₂ := κ)
        (a' := eBase + 29 * m + 19 + 4 * m + 8 + 2 * κ) (by omega) (by omega),
      free_split_eq' (s₁ := 33 * m + κ + 27) (s₂ := κ)
        (a' := eBase + 29 * m + 19 + 4 * m + 8 + κ) (by omega) (by omega),
      free_split_eq' (s₁ := 33 * m + 27) (s₂ := κ)
        (a' := eBase + 29 * m + 19 + 4 * m + 8) (by omega) (by omega),
      free_split_eq' (s₁ := 32 * m + 27) (s₂ := m)
        (a' := eBase + 29 * m + 19 + 3 * m + 8) (by omega) (by omega),
      free_split_eq' (s₁ := 31 * m + 27) (s₂ := m)
        (a' := eBase + 29 * m + 19 + 2 * m + 8) (by omega) (by omega),
      free_split_eq' (s₁ := 30 * m + 27) (s₂ := m)
        (a' := eBase + 29 * m + 19 + m + 8) (by omega) (by omega),
      free_split_eq' (s₁ := 30 * m + 19) (s₂ := 8)
        (a' := eBase + 29 * m + 19 + m) (by omega) (by omega),
      free_split_eq' (s₁ := 29 * m + 19) (s₂ := m)
        (a' := eBase + 29 * m + 19) (by omega) (by omega)]

/-- Carve `constructEdgeScratchSize m κ` words from `Assn.free eBase (37 * m + 34)` when
`κ ≤ m + 1`, leaving the unused tail framed out. -/
theorem constructEdgeScratch_split_tail (eBase m κ : ℕ) (hκ : κ ≤ m + 1) :
    Assn.free eBase (37 * m + 34) =
      Assn.free eBase (constructEdgeScratchSize m κ) *
      Assn.free (eBase + constructEdgeScratchSize m κ) (4 * (m + 1 - κ)) :=
  free_split_eq' (by unfold constructEdgeScratchSize; omega) rfl

private theorem fanPoolWordOk_ofSplit_of_ofScratch {w vBase eBase base n m : ℕ}
    (hW : FanPoolWordOk w (FanPoolCfg.ofScratch base n m)) :
    FanPoolWordOk w (FanPoolCfg.ofSplit vBase eBase n m) :=
  ⟨hW.m_pos, hW.rec_lt, hW.n_lt, hW.hdr_lt⟩

/-! ### `fanPoolInitSplitProg`: split-scratch initializer for `FanPool` -/

/-- Initialize `FanPoolCfg.ofSplit vBase eBase n m` from
`Assn.free vBase (2 * n) * Assn.free eBase (29 * m + 19)` using only additions and one call to
`fanPoolInitProg`. -/
wram_def fanPoolInitSplitProg (fFPInit : ℕ) (vBase, eBase, n, m) {
  fanRec := eBase + 17
  m2 := m + m
  m4 := m2 + m2
  m8 := m4 + m4
  m12 := m8 + m4
  fanFree := fanRec + m12
  leafPool := fanFree + m
  leafFree := leafPool + m8
  activeFans := leafFree + m2
  edgeFan := activeFans + m2
  edgeFan := edgeFan + 2
  edgeFromV := edgeFan + m
  edgePrevE := edgeFromV + m
  edgeNextE := edgePrevE + m
  vFanPos := vBase + n
  d := fFPInit(eBase, n, m, fanRec, fanFree, leafPool, leafFree, activeFans,
    vBase, vFanPos, edgeFan, edgeFromV, edgePrevE, edgeNextE)
  return 0
}

def fanPoolInitSplitSpec (w : ℕ) : Spec (ℕ × ℕ × EdgeGraph ℕ ℕ) where
  pre := fun (n, m, G) args => ⨆ (vBase : ℕ) (eBase : ℕ),
    let cfg := FanPoolCfg.ofSplit vBase eBase n m
    ⌜args = [vBase, eBase, n, m] ∧ FanPoolWordOk w cfg ∧ G.edges = Finset.range m⌝ *
    Assn.free vBase (2 * n) *
    Assn.free eBase (29 * m + 19)
  post := fun (n, m, G) args r => ⨆ (vBase : ℕ) (eBase : ℕ),
    let cfg := FanPoolCfg.ofSplit vBase eBase n m
    ⌜args = [vBase, eBase, n, m] ∧ r = 0⌝ *
    fanPoolDS w eBase cfg G ∅ (fun _ => none) (fun _ => []) ∅ 0 0

theorem fanPoolInitSplitProg_meetsPriv {w : ℕ} {p : Program} {f fFPInit : ℕ}
    (hp : p.procs[f]? = some (fanPoolInitSplitProg fFPInit))
    (hFPInit : MeetsPriv w p fFPInit ((fanPoolInitSpec w).withCost fun _ _ => 170)) :
    MeetsPriv w p f ((fanPoolInitSplitSpec w).withCost fun _ _ => 300) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hFPInit' := hFPInit isPriv
  sep_enter ⟨n, m, G⟩ with hW hE
  sep_apply (show Assn.free vBase (2 * n) = Assn.list vBase (List.replicate (2 * n) 0) from rfl)
  sep_apply (show Assn.free eBase (29 * m + 19) =
    Assn.list eBase (List.replicate (29 * m + 19) 0) from rfl)
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hrec_lt : 12 * m + 2 < 2 ^ w := hW.rec_lt
  have hm_pos : 1 ≤ m := hW.m_pos
  have hvpos_lt : vBase + n < 2 ^ w := by
    by_cases hn : n = 0
    · subst hn; omega
    · have hmem : List.replicate (2 * n) 0 ≠ [] →
          vBase + (List.replicate (2 * n) 0).length ≤ 2 ^ w := by assumption
      have hne : List.replicate (2 * n) 0 ≠ [] := by simp; omega
      have hle := hmem hne; simp at hle; omega
  have hend_le : eBase + (29 * m + 19) ≤ 2 ^ w := by
    have hmem : List.replicate (29 * m + 19) 0 ≠ [] →
        eBase + (List.replicate (29 * m + 19) 0).length ≤ 2 ^ w := by assumption
    have hne : List.replicate (29 * m + 19) 0 ≠ [] := by simp
    have hle := hmem hne; simp at hle; exact hle
  sep_apply (show Assn.list vBase (List.replicate (2 * n) 0) = Assn.free vBase (2 * n) from rfl)
  sep_apply (show Assn.list eBase (List.replicate (29 * m + 19) 0) =
    Assn.free eBase (29 * m + 19) from rfl)
  sep_apply fanPoolFree_ofSplit_eq vBase eBase n m
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from (FanPoolCfg.ofSplit vBase eBase n m, G)
  · sep_step
  all_goals (dsimp only [FanPoolCfg.ofSplit]; omega)

/-! ### `constructUFansSplitColorProg`: one color iteration `α` using split scratch -/

/-- One color iteration `α` of Algorithm 4 (`Construct-U-Fans`) using split scratch
`(vBase, eBase)`: initialize `FanPoolCfg.ofSplit`, run `Prune-Vizing-Fans`, and run
`Reduce-U-Edges` (returning both scratch blocks zeroed). -/
wram_def constructUFansSplitColorProg (fFPInitSplit fPrune fReduce : ℕ)
    (cH, uH, vBase, eBase, n, m, alpha, snapBuf, compBuf, ueU, ueV, ueE,
      vBuf, eBuf, cBuf, seenColor, outBuf) {
  d0 := fFPInitSplit(vBase, eBase, n, m)
  d1 := fPrune(cH, uH, eBase, alpha, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor)
  d2 := fReduce(cH, uH, eBase, snapBuf, vBuf, eBuf, cBuf, outBuf)
  return 0
}

def constructUFansSplitColorSpec (w : ℕ) : OSpec DictState ConstructColorCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBase : ℕ) (eBase : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, vBase, eBase, x.cCfg.n, x.cCfg.m, x.α, snapBuf, compBuf,
          ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        ConstructColorPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.free vBase (2 * x.cCfg.n) *
      Assn.free eBase (29 * x.cCfg.m + 19) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBase : ℕ) (eBase : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, vBase, eBase, x.cCfg.n, x.cCfg.m, x.α, snapBuf, compBuf,
          ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        r = 0 ∧ ConstructColorPost x χ' U'⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      Assn.free vBase (2 * x.cCfg.n) *
      Assn.free eBase (29 * x.cCfg.m + 19) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1) * Assn.free outBuf 2

theorem constructUFansSplitColorProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFPInitSplit fPrune fReduce : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (constructUFansSplitColorProg fFPInitSplit fPrune fReduce))
    (isPriv : ℕ → Bool)
    (hFPInit : OMeets (rdictOracle w dp isPriv) w p fFPInitSplit
      (((fanPoolInitSplitSpec w).withCost fun _ _ => 300).toOSpec DictState))
    (hPrune : OMeets (rdictOracle w dp isPriv) w p fPrune
      ((pruneVizingFansSpec w).withCost fun x _ =>
        (5950 * x.degBound + 12800) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 500))
    (hReduce : OMeets (rdictOracle w dp isPriv) w p fReduce
      ((reduceUEdgesSpec w).withCost fun x _ =>
        72000 * x.G.colorCount x.χ x.α +
        (16500 * x.degBound + 118000) * x.ℱ.card +
        150 * x.lb + 720 * x.fb + 1500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((constructUFansSplitColorSpec w).withCost fun x _ =>
        72000 * (x.G.colorCount x.χ x.α + (x.G.uncolored x.χ).card) +
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 2400) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  set fpCfg := FanPoolCfg.ofSplit vBase eBase x.cCfg.n x.cCfg.m
  have hfpW : FanPoolWordOk w fpCfg := fanPoolWordOk_ofSplit_of_ofScratch hPre.fpW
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
  sep_apply (fanPoolFree_ofSplit_eq vBase eBase x.cCfg.n x.cCfg.m).symm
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

/-! ### `constructUFansSplitProg`: full Algorithm 4 with split scratch `(vScrP, eScrP)` -/

/-- **Algorithm 4 (`Construct-U-Fans`, Section 7, Lemma 6.2)** on `(ColoringDS, UCompDS)` using
split zeroed scratch: `vScrP` (`2 * n` words) for reusable vertex arrays and `eScrP`
(`33 * m + 4 * κ + 30` words) for all edge/slot/leaf/fan scratch. -/
wram_def constructUFansSplitProg (fInitUEdges fColorStepSplit fStripUEdges : ℕ)
    (cH, uH, n, m, kappa, vScrP, eScrP) {
  m2 := m + m
  m4 := m2 + m2
  m8 := m4 + m4
  m16 := m8 + m8
  m24 := m16 + m8
  m28 := m24 + m4
  m29 := m28 + m
  snapBuf := eScrP + m29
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
  d0 := fInitUEdges(cH, uH, m)
  kp1 := kappa + 1
  for alpha in 1 .. kp1 {
    d1 := fColorStepSplit(cH, uH, vScrP, eScrP, n, m, alpha, snapBuf, compBuf,
      ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor, outBuf)
    d1 := 0
  }
  d2 := fStripUEdges(cH, uH, kappa, snapBuf)
  return 0
}

def constructUFansSplitSpec (w : ℕ) : OSpec DictState ConstructUFansCtx where
  pre := fun x args ds => ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ),
    ⌜args = [cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, vScrP, eScrP] ∧
      ConstructUFansPre w x⌝ *
    coloringDS w cH x.cCfg x.G x.χ ds *
    uCompDS w uH x.cCfg x.uCfg x.G x.χ ∅ x.idMap ds *
    Assn.free vScrP (2 * x.cCfg.n) *
    Assn.free eScrP (constructEdgeScratchSize x.cCfg.m x.cCfg.κ)
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrP : ℕ) (eScrP : ℕ)
      (χ' : ℕ → Option ℕ) (U_fans : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, vScrP, eScrP] ∧ r = 0 ∧
        ConstructUFansPost x χ' U_fans⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U_fans idMap' ds' *
      Assn.free vScrP (2 * x.cCfg.n) *
      Assn.free eScrP (constructEdgeScratchSize x.cCfg.m x.cCfg.κ)

private structure SplitLoopInv (x : ConstructUFansCtx) (U₀ : Finset (UComponent ℕ ℕ))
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

theorem constructUFansSplitProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fInitUEdges fColorStepSplit fStripUEdges : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (constructUFansSplitProg fInitUEdges fColorStepSplit fStripUEdges))
    (isPriv : ℕ → Bool)
    (hInit : OMeets (rdictOracle w dp isPriv) w p fInitUEdges
      ((initUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40))
    (hColorStep : OMeets (rdictOracle w dp isPriv) w p fColorStepSplit
      ((constructUFansSplitColorSpec w).withCost fun x _ =>
        72000 * (x.G.colorCount x.χ x.α + (x.G.uncolored x.χ).card) +
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 2400))
    (hStrip : OMeets (rdictOracle w dp isPriv) w p fStripUEdges
      ((uStripUEdgesSpec w).withCost fun (cCfg, _, _, _, U, _) _ =>
        1460 * (EdgeGraph.uEdges U).card + 220 * cCfg.κ + 80)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((constructUFansSplitSpec w).withCost fun x _ =>
        430000 * (x.cCfg.m + x.degBound * (x.G.uncolored x.χ).card + 1)) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_apply (show Assn.free eScrP (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) =
    Assn.list eScrP (List.replicate (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) 0) from rfl)
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hχ₀ : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hcW : ColoringWordOk w x.cCfg := by assumption
  have hκ_eq : x.uCfg.κ = x.cCfg.κ := by assumption
  have hκ_pos : 1 ≤ x.cCfg.κ := by assumption
  have hm_pos : 1 ≤ x.cCfg.m := by assumption
  have hκ1_lt : x.cCfg.κ + 1 < 2 ^ w := hcW.κ_lt
  have hsc_le : eScrP + constructEdgeScratchSize x.cCfg.m x.cCfg.κ ≤ 2 ^ w := by
    have hmem : List.replicate (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) 0 ≠ [] →
        eScrP + (List.replicate (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) 0).length ≤ 2 ^ w := by
      assumption
    have hne : List.replicate (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) 0 ≠ [] := by
      unfold constructEdgeScratchSize; simp
    have h := hmem hne; simp at h; exact h
  have hsc_expand : eScrP + (33 * x.cCfg.m + 4 * x.cCfg.κ + 30) ≤ 2 ^ w := hsc_le
  sep_apply (show Assn.list eScrP (List.replicate (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) 0) =
    Assn.free eScrP (constructEdgeScratchSize x.cCfg.m x.cCfg.κ) from rfl)
  sep_apply constructSplitScratch_eq eScrP x.cCfg.m x.cCfg.κ
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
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
        (22600 * x.degBound + 131520) *
          (∑ β ∈ Finset.Ico 1 (x.cCfg.κ + 1), (EdgeGraph.uEdgesOfColor U' β).card) +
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
      have h2 : (x.degBound + 1) * (216000 * lam) =
          216000 * (x.degBound * lam) + 216000 * lam := by ring
      omega
    have h22600 : (22600 * x.degBound + 131520) * lam =
        22600 * (x.degBound * lam) + 131520 * lam := by ring
    omega
  have hinit_inv : SplitLoopInv x U' 1 x.χ U' :=
    ⟨le_rfl, by omega, hχ₀, hU₀_sep, Finset.Subset.refl _,
     fun β hβ => by simp at hβ, le_rfl, by simp [hU₀_card, hlam_def], fun _ => by simp⟩
  set s0 := eScrP + 29 * x.cCfg.m + 19
  sep_for (fun alpha (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × DictState) =>
    ⟨[cH, uH, x.cCfg.n, x.cCfg.m, x.cCfg.κ, vScrP, eScrP,
        x.cCfg.m + x.cCfg.m, 4 * x.cCfg.m, 8 * x.cCfg.m, 16 * x.cCfg.m, 24 * x.cCfg.m,
        28 * x.cCfg.m, 29 * x.cCfg.m,
        s0, s0 + x.cCfg.m, s0 + x.cCfg.m + 8, s0 + 2 * x.cCfg.m + 8, s0 + 3 * x.cCfg.m + 8,
        s0 + 4 * x.cCfg.m + 8, s0 + 4 * x.cCfg.m + 8 + x.cCfg.κ,
        s0 + 4 * x.cCfg.m + 8 + 2 * x.cCfg.κ, s0 + 4 * x.cCfg.m + 8 + 3 * x.cCfg.κ,
        s0 + 4 * x.cCfg.m + 9 + 4 * x.cCfg.κ, 0, x.cCfg.κ + 1, alpha, 0, 0],
      st.2.2.2,
      SplitLoopInv x U' alpha st.1 st.2.1,
      ((∑ β ∈ Finset.Ico alpha (x.cCfg.κ + 1), colorBud β : ℕ) : ℤ) +
        1460 * lam + 220 * x.cCfg.κ + 140,
      [coloringDS w cH x.cCfg x.G st.1 st.2.2.2,
       uCompDS w uH x.cCfg x.uCfg x.G st.1 st.2.1 st.2.2.1 st.2.2.2,
       Assn.free vScrP (2 * x.cCfg.n),
       Assn.free eScrP (29 * x.cCfg.m + 19),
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
  · have hinvC : SplitLoopInv x U' alpha χC UC := by assumption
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
    have hlam_α_le : (EdgeGraph.uEdgesOfColor UC alpha).card ≤
        (EdgeGraph.uEdgesOfColor U' alpha).card :=
      Finset.card_le_card (EdgeGraph.uEdgesOfColor_mono hinvC.uEdges_sub)
    have hmul_α : (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor UC alpha).card ≤
        (22600 * x.degBound + 131520) * (EdgeGraph.uEdgesOfColor U' alpha).card :=
      Nat.mul_le_mul_left _ hlam_α_le
    sep_step from cCtx with hcPost
    dsimp only [cCtx] at *
    have hnext_inv : SplitLoopInv x U' (alpha + 1) χ' U'_1 := by
      refine ⟨by omega, by omega, hcPost.isPartial, hcPost.sep,
        Finset.Subset.trans hcPost.uEdges_sub hinvC.uEdges_sub, ?_,
        le_trans hcPost.uncol_le hinvC.uncol_le, ?_, ?_⟩
      · intro β hβ
        rw [Finset.mem_Ico] at hβ
        by_cases hβα : β = alpha
        · subst hβα
          have h1 : 2 * (EdgeGraph.uEdgesOfColor U'_1 β).card ≤
              (EdgeGraph.uEdgesOfColor UC β).card := hcPost.halved
          omega
        · have hprev := hinvC.halved β (Finset.mem_Ico.mpr ⟨hβ.1, by omega⟩)
          have hmono : (EdgeGraph.uEdgesOfColor U'_1 β).card ≤
              (EdgeGraph.uEdgesOfColor UC β).card :=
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
  · have hinvEnd : SplitLoopInv x U' (x.cCfg.κ + 1) χC UC := by assumption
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
    sep_apply (constructSplitScratch_eq eScrP x.cCfg.m x.cCfg.κ).symm
    sep_step

/-! ### `constructUFansExtendProg`: 5-argument `Extend-To` callee entry point -/

/-- Explicit `ConstructUFansProgCfg` (`Vizing/ExtendProg/CalleeSpecs.lean`) realized by
`constructUFansExtendProg`: `2 * n` reusable vertex scratch words (`vFanId`, `vFanPos`),
`37 * m' + 34` edge scratch words, cost `430100 * (m' + Δ * λ + 1)`, and word-size headroom
`n + 12 * m' + 20 < 2 ^ w`. -/
def sec7ConstructUFansProgCfg : ConstructUFansProgCfg where
  scratchSlope := 37
  scratchConst := 34
  vertArrays := 2
  constCuf := 430100
  hConstCuf := by omega
  wordN := 1
  wordM := 12
  wordConst := 20

/-- 5-argument `Extend-To` entry point for `Construct-U-Fans` (Lemma 6.2): reads `(n, m, κ)` from
the `ColoringDS` header at `cH` and invokes `constructUFansSplitProg`. -/
wram_def constructUFansExtendProg (fConstructSplit : ℕ) (cH, uH, delta, vScrP, eScrP) {
  n := mem[cH]
  m := mem[cH + 1]
  kappa := mem[cH + 2]
  d := fConstructSplit(cH, uH, n, m, kappa, vScrP, eScrP)
  return 0
}

private theorem ceilDiv_le_of_le_mul_18 {a c : ℕ} (hle : a ≤ 18 * c) : ceilDiv a 18 ≤ c := by
  unfold ceilDiv
  have hlt : a + 18 - 1 < 18 * (c + 1) := by omega
  have hdiv : (a + 18 - 1) / 18 < c + 1 :=
    (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm]; exact hlt)
  omega

/-- **Lemma 6.2 in the exact `Extend-To` callee form (`ConstructUFansProgMeets`)**:
given `constructUFansSplitProg` at `fConstructSplit`, `constructUFansExtendProg` meets
`ConstructUFansProgMeets sec7ConstructUFansProgCfg dp isPriv w p f` for every word size `w` and
every private-address predicate `isPriv`. -/
theorem constructUFansExtendProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fConstructSplit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (constructUFansExtendProg fConstructSplit))
    (isPriv : ℕ → Bool)
    (hSplit : OMeets (rdictOracle w dp isPriv) w p fConstructSplit
      ((constructUFansSplitSpec w).withCost fun x _ =>
        430000 * (x.cCfg.m + x.degBound * (x.G.uncolored x.χ).card + 1))) :
    ConstructUFansProgMeets sec7ConstructUFansProgCfg dp isPriv w p f := by
  unfold ConstructUFansProgMeets
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, idMap, Δ⟩ with hsimp hmode hκ hΔ3 hΔm hdeg hwb
  dsimp only [sec7ConstructUFansProgCfg, ConstructUFansProgCfg.wordBound,
    ConstructUFansProgCfg.vertScratchSize, ConstructUFansProgCfg.edgeScratchSize] at hwb ⊢
  sep_words
  sep_apply coloringDS_eq w cH cCfg G χ ds
  have hG_card : G.edges.card = cCfg.m := by rw [h.edges_eq, Finset.card_range]
  have hends_lt : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < cCfg.n := by
    intro e he v hv
    rw [h.edges_eq, Finset.mem_range] at he
    obtain ⟨hu, hv', hend⟩ := h.ends_eq e he
    rw [hend, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> assumption
  have h2_lt : 2 < 2 ^ w := by omega
  sep_step; dsimp [ColoringCfg.header] at hn; subst hn
  sep_step; dsimp [ColoringCfg.header] at hm; subst hm
  sep_step; dsimp [ColoringCfg.header] at hkappa; subst hkappa
  sep_apply coloringDS_intro h h_1 h_2
  sep_apply constructEdgeScratch_split_tail eScrP cCfg.m cCfg.κ (by omega)
  let ctx : ConstructUFansCtx := ⟨cCfg, uCfg, G, Δ, χ, idMap⟩
  have hPre : ConstructUFansPre w ctx := by
    refine ⟨⟨h.m_pos, by dsimp only [ctx, FanPoolCfg.ofScratch]; omega,
        by dsimp only [ctx, FanPoolCfg.ofScratch]; omega, by omega⟩,
      hsimp, hends_lt, ?_, ?_, by dsimp only [ctx]; omega, hΔm, by dsimp only [ctx]; omega⟩
    · intro v hv
      exact hdeg v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
    · intro v hv
      have := hdeg v (Finset.mem_range.mp (Finset.mem_filter.mp hv).1)
      dsimp only [ctx]; omega
  sep_step from ctx with hPost
  dsimp only [ctx] at *
  sep_apply (constructEdgeScratch_split_tail eScrP cCfg.m cCfg.κ (by omega)).symm
  have h716 : ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ').card ∨
      ceilDiv (G.uncolored χ).card 18 ≤ U_fans.card :=
    hPost.lemma_7_16.imp ceilDiv_le_of_le_mul_18 ceilDiv_le_of_le_mul_18
  have hpart : G.IsPartialColoring cCfg.κ χ' := hPost.isPartial
  have huncol : (G.uncolored χ').card ≤ (G.uncolored χ).card := hPost.uncol_le
  have hsep : G.IsSeparable cCfg.κ χ' U_fans := hPost.sep
  have hfans : IsUFanOnly U_fans := hPost.all_fans
  have hcost_eq : 430100 * (G.edges.card + Δ * (G.uncolored χ).card + 1) =
      430100 * (cCfg.m + Δ * (G.uncolored χ).card + 1) := by rw [hG_card]
  dsimp only [ConstructUFansProgCfg.vertScratchSize, ConstructUFansProgCfg.edgeScratchSize]
  sep_step

end Vizing.Sec7Prog
