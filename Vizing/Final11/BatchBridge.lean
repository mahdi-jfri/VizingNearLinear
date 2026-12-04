module

public import Vizing.BatchProg.CallerBridges

/-!
# Batch Lemma 4.2 wrapper for `Wrap-Up` (`Vizing/Final11/BatchBridge.lean`)

Thin wrapper re-exporting the simple-graph batch Lemma 4.2 configuration (`vizingBatchWrapUpCfg`),
placement predicate (`VizingBatchPlaced`), and `VizingColorRemainingMeets` bridge
(`vizingBatchMod_meets_wrapUp`, built on `vizingBatchMod_omeets`) from
`Vizing/BatchProg/SimpleBundle.lean` and `Vizing/BatchProg/CallerBridges.lean`.
-/

@[expose] public section

open WordRAM Vizing.DS9 Vizing.BatchProg

namespace Vizing.Final11

/-- Concrete `VizingColorRemainingCfg` for simple-graph batch Lemma 4.2 (`vizingBatchMod` and
`batchSharedMod`, `Vizing/BatchProg/CallerBridges.lean`). -/
abbrev vizingBatchCfg : VizingColorRemainingCfg := vizingBatchWrapUpCfg

/-- Placement contract for simple-graph batch Lemma 4.2 (`vizingBatchMod`, `batchSharedMod`,
`fanProgMod`, and `DS9Placed`, `Vizing/BatchProg/SimpleBundle.lean`). -/
abbrev BatchSimplePlaced (p : Program) (idx : String → ℕ) : Prop := VizingBatchPlaced p idx

/-- **Discharge `VizingColorRemainingMeets` (`hVizingRem`)** for any program `p` satisfying
`BatchSimplePlaced p idx`, delegating directly to `Vizing.BatchProg.vizingBatchMod_meets_wrapUp`
(`Vizing/BatchProg/CallerBridges.lean`). -/
theorem batchSimple_placed_vizingColorRemainingMeets {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : BatchSimplePlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    VizingColorRemainingMeets vizingBatchCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch") :=
  vizingBatchMod_meets_wrapUp hP isPriv memSize kMin

end Vizing.Final11
