module

public import Vizing.BatchProg.CallerBridges
public import Vizing.AppCProg.Specs

/-!
# Batch Vizing-Chain Bridges for Corollary C.1 (`VizingBatchExtendMeets`, `MultiVizingBatchExtendMeets`)

Discharges both batch Vizing-chain callee interfaces of `Vizing/AppCProg/Specs.lean` directly from
`Vizing.BatchProg.vizingBatchMod_omeets_rem` and `Vizing.BatchProg.multiVizingBatchMod_omeets_rem`
(`Vizing/BatchProg/CallerBridges.lean`) for any program placing `vizingBatchMod` /
`multiVizingBatchMod`, `batchSharedMod`, `fanProgMod` / `MultiFanProcsPlaced`, and `DS9Placed`:

* `simpleBatchAppCCfg : VizingBatchExtendCfg` and **`vizingBatchMod_meets_appC`**
  (`VizingBatchExtendMeets` for Corollary C.1 part 1, Lemma C.4 Case 1).
* `multiBatchAppCCfg : VizingBatchExtendCfg` and **`multiVizingBatchMod_meets_appC`**
  (`MultiVizingBatchExtendMeets` for Corollary C.1 part 2, Lemma C.4 Case 1 and the `n ≤ Δ` bypass).

## Bridge details
`Vizing.BatchProg.vizingBatchRemOSpec` / `multiVizingBatchRemOSpec` and
`Vizing.AppCProg.vizingBatchExtendOSpec` / `multiVizingBatchExtendOSpec` have identical pre-, post-,
and cost expressions (up to the two identical 5-field input records `BatchRemInput` vs
`VizingBatchExtendInput` and `16 * m + 0 ≤ K` vs `16 * m ≤ K`). Both theorems accept arbitrary
dictionary parameters `memSize` and `kMin` (in particular `DictWrap.rdictMemSize` and
`DictWrap.rdictKMin`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.BatchProg Vizing.AppCProg

namespace Vizing.FinalC1

/-! ### 1. Simple-graph batch Lemma 4.2 (`VizingBatchExtendMeets`) -/

/-- Concrete `VizingBatchExtendCfg` matching `Vizing.BatchProg.vizingBatchMod_omeets_rem`:
`2 * n` vertex scratch, `34 * m + 35` edge scratch, `16 * m ≤ K`, `C_init = 3100`, `C_edge = 4230`,
and word bound `5 * n + 36 * m + 64 < 2 ^ w`. -/
def simpleBatchAppCCfg : VizingBatchExtendCfg where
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

/-- **Discharge `Vizing.AppCProg.VizingBatchExtendMeets`** from `VizingBatchPlaced p idx`
(`Vizing/BatchProg/SimpleBundle.lean`), for every word size `w`, dictionary capacity `K`, private
region `isPriv`, and dictionary parameters `memSize`, `kMin`. -/
theorem vizingBatchMod_meets_appC {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : VizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    VizingBatchExtendMeets simpleBatchAppCCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch") := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := vizingBatchMod_omeets_rem (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "vizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "vizingBatch" (by decide))
  unfold VizingBatchExtendMeets OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchRemInput := ⟨x.n, x.es, x.hloop, x.col, x.rem⟩
  refine ((htri bx args ds).mono_pre ?_).mono_post ?_
  · intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr⟩
    simp only [vizingBatchExtendOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [vizingBatchRemOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hsimp, hcol, hpart, hrem, hwb⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp hbody'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, ?_, hsimp, hcol, hpart, hrem, hwb⟩, hmem⟩
    dsimp only [simpleBatchAppCCfg, simpleBatchDictCapConst] at hK; omega
  · intro o ρ ds' h c hq
    exact hq

/-! ### 2. Multigraph batch Vizing extension (`MultiVizingBatchExtendMeets`) -/

/-- Concrete `VizingBatchExtendCfg` matching `Vizing.BatchProg.multiVizingBatchMod_omeets_rem`:
`3 * n` vertex scratch, `44 * m + 29` edge scratch, `16 * m ≤ K`, `C_init = 3400`, `C_edge = 4200`,
and word bound `5 * n + 46 * m + 64 < 2 ^ w`. -/
def multiBatchAppCCfg : VizingBatchExtendCfg where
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

/-- **Discharge `Vizing.AppCProg.MultiVizingBatchExtendMeets`** from `MultiVizingBatchPlaced p idx`
(`Vizing/BatchProg/MultiBundle.lean`), for every word size `w`, dictionary capacity `K`, private
region `isPriv`, and dictionary parameters `memSize`, `kMin`. -/
theorem multiVizingBatchMod_meets_appC {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiVizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    MultiVizingBatchExtendMeets multiBatchAppCCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingBatch") := by
  let O := rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv
  have hBase := multiVizingBatchMod_omeets_rem (w := w) (K := K) hP isPriv memSize kMin
  have hO : O.call (idx "multiVizingBatch") = none :=
    rdictOracle_call_of_not_isHash (hP.notHashBatch "multiVizingBatch" (by decide))
  unfold MultiVizingBatchExtendMeets OMeets at hBase ⊢
  rw [hO] at hBase ⊢
  obtain ⟨body, hp, htri⟩ := hBase
  refine ⟨body, hp, fun x args ds => ?_⟩
  let bx : BatchRemInput := ⟨x.n, x.es, x.hloop, x.col, x.rem⟩
  refine ((htri bx args ds).mono_pre ?_).mono_post ?_
  · intro ρ ds0 h c hpre
    obtain ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, hbody, hcr⟩ := Assn.pure_mul_apply.mp hpre
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hρ, hds⟩, h1, h2, c1, c2, hd12, rfl, rfl, ?_, hcr⟩
    simp only [multiVizingBatchExtendOSpec, Assn.iSup_apply] at hbody
    obtain ⟨eP, cP, vScrP, eScrP, dictH, hbody'⟩ := hbody
    simp only [multiVizingBatchRemOSpec, Assn.iSup_apply]
    refine ⟨eP, cP, vScrP, eScrP, dictH, ?_⟩
    simp only [mul_assoc] at hbody' ⊢
    obtain ⟨⟨hargs, hclean, hK, hcol, hpart, hrem, hwb⟩, hmem⟩ :=
      Assn.pure_mul_apply.mp hbody'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, hclean, ?_, hcol, hpart, hrem, hwb⟩, hmem⟩
    dsimp only [multiBatchAppCCfg, multiBatchDictCapConst] at hK; omega
  · intro o ρ ds' h c hq
    exact hq

end Vizing.FinalC1
