module

public import Vizing.BatchProg.SimpleBundle
public import Vizing.BatchProg.MultiBundle
public import Vizing.Sec10Prog.WrapUpSpec
public import Vizing.AppCProg.Specs
public import Vizing.FanProg.Module

/-!
# Caller bridges for `Wrap-Up` (Lemma 10.5) and Corollary C.1 (Lemma C.4 Case 1)

Connects the placed simple-graph and multigraph batch Vizing-chain theorems
(`vizingBatchMod_omeets`, `multiVizingBatchMod_omeets`) directly to the shared-dictionary caller
interfaces:

1. **`Wrap-Up` Phase 2 (`Vizing/Sec10Prog/WrapUpSpec.lean`, Theorem 1.1):**
   * `vizingBatchWrapUpCfg : VizingColorRemainingCfg`: concrete constant configuration
     (`scratchSlope = 34`, `scratchConst = 35`, `vertArrays = 2`, `dictCapConst = 0`,
     `Cinit = 3100`, `C42 = 4230`, `wordN = 5`, `wordM = 36`, `wordConst = 64`).
   * **`vizingBatchMod_meets_wrapUp`**: discharges `VizingColorRemainingMeets vizingBatchWrapUpCfg K`
     directly from `VizingBatchPlaced p idx` for every `w`, `K`, and `isPriv`.
2. **Lemma C.4 Case 1 and the multigraph `n ≤ Δ` bypass (`Vizing/AppCProg/Specs.lean`):**
   * `vizingBatchAppCCfg`, `multiVizingBatchAppCCfg : Vizing.AppCProg.VizingBatchExtendCfg`.
   * **`vizingBatchMod_meets_appC`**: discharges `Vizing.AppCProg.VizingBatchExtendMeets` directly
     from `VizingBatchPlaced p idx`.
   * **`multiVizingBatchMod_meets_appC`**: discharges `Vizing.AppCProg.MultiVizingBatchExtendMeets`
     directly from `MultiVizingBatchPlaced p idx`.
   * `vizingBatchMod_omeets_rem` and `multiVizingBatchMod_omeets_rem`: standalone `rem`-bounded
     forms (`C_init * (m + 1) + rem * (C_edge * (Δ + n + 1))`).
3. **Combined module linkability (`batchProgAllMods`):**
   * `batchProgAllMods := [vizingBatchMod, multiVizingBatchMod, batchSharedMod]` with
     `batchProgAllMods_nodup`, `batchProgAllMods_noRand`, and
     `batchProgAllMods_fanProg_ds9Mods_nodup` against `fanProgAllMods ++ ds9Mods`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.FanProg

namespace Vizing.BatchProg

/-! ### 1. Direct bridge to `Vizing.VizingColorRemainingMeets` (`Wrap-Up`, Lemma 10.5) -/

/-- Concrete `VizingColorRemainingCfg` for `vizingBatchMod` (`Vizing/Sec10Prog/WrapUpSpec.lean`). -/
def vizingBatchWrapUpCfg : VizingColorRemainingCfg where
  scratchSlope := simpleBatchEdgeSlope
  scratchConst := simpleBatchEdgeConst
  vertArrays := simpleBatchVertArrays
  dictCapConst := simpleBatchDictCapConst
  Cinit := simpleBatchCInit
  hCinit := by unfold simpleBatchCInit; omega
  C42 := simpleBatchCEdge
  hC42 := by unfold simpleBatchCEdge; omega
  wordN := 5
  wordM := 36
  wordConst := 64

/-- **Bridge to `Wrap-Up` (`Vizing/Sec10Prog/WrapUpSpec.lean`):**
discharges `VizingColorRemainingMeets vizingBatchWrapUpCfg K` directly from
`VizingBatchPlaced p idx`, for every `w`, `K`, and `isPriv`. -/
theorem vizingBatchMod_meets_wrapUp {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : VizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    VizingColorRemainingMeets vizingBatchWrapUpCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch") := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := vizingBatchMod_omeets (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "vizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "vizingBatch" (by decide))
  unfold VizingColorRemainingMeets OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchInput := ⟨x.n, x.es, x.hloop, x.col⟩
  refine ((htri bx args ds).mono_pre ?_).mono_post ?_
  · intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr⟩
    simp only [vizingColorRemainingOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [vizingBatchOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hsimp, hcol, hpart, hwb⟩, hmem⟩ := Assn.pure_mul_apply.mp hbody'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, ?_, hsimp, hcol, hpart, hwb⟩, hmem⟩
    dsimp only [vizingBatchWrapUpCfg, simpleBatchDictCapConst] at hK; omega
  · intro o ρ ds' h c hq
    simp only [OSpec.withCost, vizingBatchOSpec, Assn.iSup_apply] at hq
    obtain ⟨eP, cP, vScrP, eScrP, dictH, col', hq'⟩ := hq
    simp only [OSpec.withCost, vizingColorRemainingOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, col', ?_⟩
    simp only [mul_assoc] at hq' ⊢
    obtain ⟨⟨hargs, _, hclean, hcol', hfull⟩, hmem⟩ := Assn.pure_mul_apply.mp hq'
    exact Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, hcol', hfull⟩, hmem⟩

/-! ### 2. `rem`-bounded `Δ + n + 1` corollaries matching `Vizing/AppCProg/Specs.lean` -/

/-- Logical input bundle with an upper bound `rem` on the number of uncolored edges, matching
`Vizing.AppCProg.VizingBatchExtendInput`. -/
structure BatchRemInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ
  rem : ℕ

/-- Simple-graph `rem`-bounded `OSpec` matching `Vizing.AppCProg.vizingBatchExtendOSpec`
(preserving `dictCleanInv dictH K`, with `16 * m ≤ K` and return value `r = 0`). -/
def vizingBatchRemOSpec (K w : ℕ) : OSpec DictState BatchRemInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length ≤ K ∧
        G.IsSimple ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + 1) (colOfList x.es.length x.col) ∧
        (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem ∧
        simpleBatchWordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (simpleBatchEdgeScratch x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (simpleBatchEdgeScratch x.es.length) 0)

/-- Multigraph `rem`-bounded `OSpec` matching `Vizing.AppCProg.multiVizingBatchExtendOSpec`
(preserving `dictCleanInv dictH K`, with `16 * m ≤ K` and return value `r = 0`). -/
def multiVizingBatchRemOSpec (K w : ℕ) : OSpec DictState BatchRemInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length ≤ K ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length x.col) ∧
        (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem ∧
        multiBatchWordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (multiBatchEdgeScratch x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + μ) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (multiBatchEdgeScratch x.es.length) 0)

/-- Simple-graph batch theorem in the `rem`-bounded `Δ + n + 1` cost form of
`Vizing.AppCProg.VizingBatchExtendMeets`:
`3100 * (m + 1) + rem * (4230 * (Δ + n + 1))`. -/
theorem vizingBatchMod_omeets_rem {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : VizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch")
      ((vizingBatchRemOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        simpleBatchCInit * (x.es.length + 1) +
          x.rem * (simpleBatchCEdge * (G.maxDeg + x.n + 1))) := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := vizingBatchMod_omeets (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "vizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "vizingBatch" (by decide))
  unfold OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchInput := ⟨x.n, x.es, x.hloop, x.col⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  by_cases hrem : (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem
  · let cBase : ℕ := simpleBatchCost x.n x.es.length G.maxDeg
      (G.uncolored (colOfList x.es.length x.col)).card
    let cRem : ℕ := simpleBatchCInit * (x.es.length + 1) +
      x.rem * (simpleBatchCEdge * (G.maxDeg + x.n + 1))
    have hcost_le : cBase ≤ cRem := by
      dsimp only [cBase, cRem, simpleBatchCost]
      refine Nat.add_le_add_left ?_ _
      calc (G.uncolored (colOfList x.es.length x.col)).card *
              (simpleBatchCEdge * (G.maxDeg + min x.es.length x.n + 1))
          ≤ x.rem * (simpleBatchCEdge * (G.maxDeg + min x.es.length x.n + 1)) :=
            Nat.mul_le_mul_right _ hrem
        _ ≤ x.rem * (simpleBatchCEdge * (G.maxDeg + x.n + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    let slack : ℤ := (cRem : ℤ) - (cBase : ℤ)
    have hdiff : 0 ≤ slack := by dsimp only [slack]; omega
    refine (htri bx args ds).conseq ?_ (fun _ _ _ => Assn.le_mul_gc _)
    intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rcases hcr with ⟨rfl, rfl⟩
    refine ⟨h1, Heap.empty, c1 + (cBase : ℤ), slack,
      Heap.disjoint_empty_right _, by simp [Heap.union_empty],
      by change c1 + (cRem : ℤ) = c1 + (cBase : ℤ) + slack; dsimp only [slack]; omega, ?_, hdiff⟩
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, Heap.empty, c1, (cBase : ℤ),
      Heap.disjoint_empty_right _, by simp [Heap.union_empty], rfl, ?_, rfl, rfl⟩
    simp only [vizingBatchRemOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [vizingBatchOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hsimp, hcol, hpart, _, hwb⟩, hmem⟩ := Assn.pure_mul_apply.mp hbody'
    exact Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, hK, hsimp, hcol, hpart, hwb⟩, hmem⟩
  · -- When `¬ (card ≤ rem)`, the precondition is vacuous.
    intro st ds0 ω h hf c hpre
    obtain ⟨_, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h1, _, c1, _, _, _, _, hbody, _⟩ := hpre'
    simp only [vizingBatchRemOSpec, Assn.iSup_apply] at hbody
    obtain ⟨_, _, _, _, _, hbody'⟩ := hbody
    simp only [mul_assoc] at hbody'
    obtain ⟨⟨_, _, _, _, _, _, hle, _⟩, _⟩ := Assn.pure_mul_apply.mp hbody'
    exact absurd hle hrem

/-- Multigraph batch theorem in the `rem`-bounded `Δ + n + 1` cost form of
`Vizing.AppCProg.MultiVizingBatchExtendMeets`:
`3400 * (m + 1) + rem * (4200 * (Δ + n + 1))`. -/
theorem multiVizingBatchMod_omeets_rem {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiVizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingBatch")
      ((multiVizingBatchRemOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        multiBatchCInit * (x.es.length + 1) +
          x.rem * (multiBatchCEdge * (G.maxDeg + x.n + 1))) := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := multiVizingBatchMod_omeets (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "multiVizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "multiVizingBatch" (by decide))
  unfold OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchInput := ⟨x.n, x.es, x.hloop, x.col⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  by_cases hrem : (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem
  · let cBase : ℕ := multiBatchCost x.n x.es.length G.maxDeg
      (G.uncolored (colOfList x.es.length x.col)).card
    let cRem : ℕ := multiBatchCInit * (x.es.length + 1) +
      x.rem * (multiBatchCEdge * (G.maxDeg + x.n + 1))
    have hcost_le : cBase ≤ cRem := by
      dsimp only [cBase, cRem, multiBatchCost]
      refine Nat.add_le_add_left ?_ _
      calc (G.uncolored (colOfList x.es.length x.col)).card *
              (multiBatchCEdge * (G.maxDeg + min x.es.length x.n + 1))
          ≤ x.rem * (multiBatchCEdge * (G.maxDeg + min x.es.length x.n + 1)) :=
            Nat.mul_le_mul_right _ hrem
        _ ≤ x.rem * (multiBatchCEdge * (G.maxDeg + x.n + 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    let slack : ℤ := (cRem : ℤ) - (cBase : ℤ)
    have hdiff : 0 ≤ slack := by dsimp only [slack]; omega
    refine (htri bx args ds).conseq ?_ (fun _ _ _ => Assn.le_mul_gc _)
    intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rcases hcr with ⟨rfl, rfl⟩
    refine ⟨h1, Heap.empty, c1 + (cBase : ℤ), slack,
      Heap.disjoint_empty_right _, by simp [Heap.union_empty],
      by change c1 + (cRem : ℤ) = c1 + (cBase : ℤ) + slack; dsimp only [slack]; omega, ?_, hdiff⟩
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, Heap.empty, c1, (cBase : ℤ),
      Heap.disjoint_empty_right _, by simp [Heap.union_empty], rfl, ?_, rfl, rfl⟩
    simp only [multiVizingBatchRemOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [multiVizingBatchOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hcol, hpart, _, hwb⟩, hmem⟩ := Assn.pure_mul_apply.mp hbody'
    exact Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, hK, hcol, hpart, hwb⟩, hmem⟩
  · -- When `¬ (card ≤ rem)`, the precondition is vacuous.
    intro st ds0 ω h hf c hpre
    obtain ⟨_, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h1, _, c1, _, _, _, _, hbody, _⟩ := hpre'
    simp only [multiVizingBatchRemOSpec, Assn.iSup_apply] at hbody
    obtain ⟨_, _, _, _, _, hbody'⟩ := hbody
    simp only [mul_assoc] at hbody'
    obtain ⟨⟨_, _, _, _, _, hle, _⟩, _⟩ := Assn.pure_mul_apply.mp hbody'
    exact absurd hle hrem

/-! ### 3. Direct bridges to `Vizing.AppCProg.VizingBatchExtendMeets` and `MultiVizingBatchExtendMeets` -/

/-- Concrete `Vizing.AppCProg.VizingBatchExtendCfg` for `vizingBatchMod` (simple graphs, Lemma C.4
Case 1). -/
def vizingBatchAppCCfg : Vizing.AppCProg.VizingBatchExtendCfg where
  scratchSlope := simpleBatchEdgeSlope
  scratchConst := simpleBatchEdgeConst
  vertArrays := simpleBatchVertArrays
  dictCapConst := simpleBatchDictCapConst
  C_init := simpleBatchCInit
  hC_init := by unfold simpleBatchCInit; omega
  C_edge := simpleBatchCEdge
  hC_edge := by unfold simpleBatchCEdge; omega
  wordN := 5
  wordM := 36
  wordConst := 64

/-- Concrete `Vizing.AppCProg.VizingBatchExtendCfg` for `multiVizingBatchMod` (loopless
multigraphs, Lemma C.4 Case 1 and the `n ≤ Δ` bypass). -/
def multiVizingBatchAppCCfg : Vizing.AppCProg.VizingBatchExtendCfg where
  scratchSlope := multiBatchEdgeSlope
  scratchConst := multiBatchEdgeConst
  vertArrays := multiBatchVertArrays
  dictCapConst := multiBatchDictCapConst
  C_init := multiBatchCInit
  hC_init := by unfold multiBatchCInit; omega
  C_edge := multiBatchCEdge
  hC_edge := by unfold multiBatchCEdge; omega
  wordN := 5
  wordM := 46
  wordConst := 64

/-- **Bridge to Corollary C.1 (`Vizing/AppCProg/Specs.lean`, simple graphs):**
discharges `Vizing.AppCProg.VizingBatchExtendMeets vizingBatchAppCCfg K` directly from
`VizingBatchPlaced p idx`, for every `w`, `K`, and `isPriv`. -/
theorem vizingBatchMod_meets_appC {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : VizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    Vizing.AppCProg.VizingBatchExtendMeets vizingBatchAppCCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch") := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := vizingBatchMod_omeets_rem (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "vizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "vizingBatch" (by decide))
  unfold Vizing.AppCProg.VizingBatchExtendMeets OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchRemInput := ⟨x.n, x.es, x.hloop, x.col, x.rem⟩
  refine ((htri bx args ds).mono_pre ?_).mono_post ?_
  · intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr⟩
    simp only [Vizing.AppCProg.vizingBatchExtendOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [vizingBatchRemOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hsimp, hcol, hpart, hrem, hwb⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp hbody'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, ?_, hsimp, hcol, hpart, hrem, hwb⟩, hmem⟩
    dsimp only [vizingBatchAppCCfg, simpleBatchDictCapConst] at hK; omega
  · intro o ρ ds' h c hq
    exact hq

/-- **Bridge to Corollary C.1 (`Vizing/AppCProg/Specs.lean`, multigraphs):**
discharges `Vizing.AppCProg.MultiVizingBatchExtendMeets multiVizingBatchAppCCfg K` directly from
`MultiVizingBatchPlaced p idx`, for every `w`, `K`, and `isPriv`. -/
theorem multiVizingBatchMod_meets_appC {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiVizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    Vizing.AppCProg.MultiVizingBatchExtendMeets multiVizingBatchAppCCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingBatch") := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := multiVizingBatchMod_omeets_rem (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "multiVizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "multiVizingBatch" (by decide))
  unfold Vizing.AppCProg.MultiVizingBatchExtendMeets OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchRemInput := ⟨x.n, x.es, x.hloop, x.col, x.rem⟩
  refine ((htri bx args ds).mono_pre ?_).mono_post ?_
  · intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr⟩
    simp only [Vizing.AppCProg.multiVizingBatchExtendOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [multiVizingBatchRemOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hcol, hpart, hrem, hwb⟩, hmem⟩ := Assn.pure_mul_apply.mp hbody'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, ?_, hcol, hpart, hrem, hwb⟩, hmem⟩
    dsimp only [multiVizingBatchAppCCfg, multiBatchDictCapConst] at hK; omega
  · intro o ρ ds' h c hq
    exact hq

/-! ### 4. Combined `BatchProg` module bundle linkability -/

/-- All three `Vizing/BatchProg/` modules in caller-before-callee order (`vizingBatchMod`,
`multiVizingBatchMod`, `batchSharedMod`), ready to link ahead of `fanProgAllMods ++ ds9Mods`. -/
def batchProgAllMods : List (Module String) :=
  [vizingBatchMod, multiVizingBatchMod, batchSharedMod]

theorem batchProgAllMods_nodup : (linkNames batchProgAllMods).Nodup :=
  nodup_of_check (by decide)

theorem batchProgAllMods_noRand : ∀ m ∈ batchProgAllMods, m.NoRand := by
  intro m hm
  simp only [batchProgAllMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl
  · exact vizingBatchMod_noRand
  · exact multiVizingBatchMod_noRand
  · exact batchSharedMod_noRand

private lemma b_linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

theorem batchProgAllMods_fanProg_ds9Mods_nodup :
    (linkNames (batchProgAllMods ++ fanProgAllMods ++ ds9Mods)).Nodup := by
  rw [List.append_assoc, b_linkNames_append, List.nodup_append]
  refine ⟨batchProgAllMods_nodup, fanProgAllMods_ds9Mods_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  rw [b_linkNames_append, List.mem_append] at hy
  rcases hy with hy1 | hy2
  · have hall : (linkNames batchProgAllMods).all
        (fun s => decide (s ∉ linkNames fanProgAllMods)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy1
  · have hall : (linkNames batchProgAllMods).all
        (fun s => decide (s ∉ linkNames ds9Mods)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy2

end Vizing.BatchProg
