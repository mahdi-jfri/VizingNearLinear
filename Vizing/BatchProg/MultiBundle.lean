module

public import Vizing.BatchProg.MultiBatchProg
public import Vizing.BatchProg.SimpleBundle
public import Vizing.FanProg.MultiVizingUProg
public import WordRAM.Module

/-!
# Bundled module and placed specification for multigraph batch Vizing extension (`multiVizingBatchMod`)

Packages `multiVizingBatchMod` as a non-recursive deterministic `Module String` reusing
`batchSharedMod` (`Vizing/BatchProg/SimpleBundle.lean`), instantiates `multiFanProgMod`, and proves
`multiVizingBatchMod_omeets` for any program `p` placing `multiVizingBatchMod`, `batchSharedMod`,
`multiFanProgMod`, and `DS9Placed`:

* `multiVizingBatchMod` (2 procedures, caller-before-callee): `multiVizingBatch`,
  `multiVizingBatchLoop`.
* `multiFanProgMod_multiVizingExtendEdge_omeets`: discharges `multiVizingExtendEdge` from
  `DS9Placed` and `multiFanProgMod.Placed`.
* `MultiVizingBatchPlaced` and **`multiVizingBatchMod_omeets`**: proves `multiVizingBatchOSpec K w`
  with cost `multiBatchCost n m Δ λ = 3400 * (m + 1) + λ * (4200 * (Δ + min m n + 1))` for all
  `w`, `K`, and `isPriv` (without requiring an external `16 < 2 ^ w` hypothesis).
* Non-vacuity check: `multiVizingBatchStandaloneProg` satisfies `MultiVizingBatchPlaced`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.FanProg

namespace Vizing.BatchProg

/-! ### 1. Multigraph batch Vizing-chain module (`multiVizingBatchMod`) -/

/-- Non-recursive `Module String` for multigraph batch Vizing extension (`multiVizingBatch`,
`multiVizingBatchLoop`), reusing `batchSharedMod`, `multiFanProgMod`, and `DS9` by name. -/
def multiVizingBatchMod : Module String :=
  ⟨[("multiVizingBatch", fun idx =>
      multiVizingBatchProg (idx "batchSetup") (idx "multiVizingBatchLoop") (idx "batchTeardown")),
    ("multiVizingBatchLoop", fun idx =>
      multiVizingBatchLoop (idx "colGet") (idx "multiVizingExtendEdge"))]⟩

theorem multiVizingBatchMod_noRand : multiVizingBatchMod.NoRand := by
  unfold multiVizingBatchMod multiVizingBatchProg multiVizingBatchLoop
  wram_no_rand

/-! ### 2. `NoOracle` helpers for `DS9` and `multiFanProgMod` leaf procedures -/

private theorem noOracle_colDeg {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colDeg") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colDeg") = false :=
    hP.notHash "colDeg" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "colDeg" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colDeg, Stmt.DirectCalls] at hd)

private theorem noOracle_colDictH {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colDictH") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colDictH") = false :=
    hP.notHash "colDictH" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "colDictH" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colDictH, Stmt.DirectCalls] at hd)

private theorem noOracle_vsetsCopyFirst {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "vsetsCopyFirst") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "vsetsCopyFirst") = false :=
    hP.notHash "vsetsCopyFirst" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "vsetsCopyFirst" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [vsetsCopyFirst, forRange, forUp, Stmt.DirectCalls] at hd)

/-! ### 3. Placement and verification of multigraph `FanProg` procedures -/

/-- Placement of the 19 procedures needed by `multiVizingExtendEdgeProg` (independent of how
`multiFanProgMod` and shared helper modules are partitioned across `Module String`s). -/
structure MultiFanProcsPlaced (p : Program) (idx : String → ℕ) : Prop where
  multiVizingExtendEdge : p.procs[idx "multiVizingExtendEdge"]? = some
    (multiVizingExtendEdgeProg (idx "colFirstEnd") (idx "colOtherEnd") (idx "colMissing")
      (idx "multiVizingFan") (idx "multiVizing") (idx "clearMultiFanBufs"))
  clearMultiFanBufs : p.procs[idx "clearMultiFanBufs"]? = some clearMultiFanBufsProg
  multiVizing : p.procs[idx "multiVizing"]? = some
    (multiVizingProg (idx "multiFindTrivialColor") (idx "multiFindRepeat")
      (idx "altPathFlip") (idx "rotateMultiChain"))
  rotateMultiChain : p.procs[idx "rotateMultiChain"]? = some
    (rotateMultiChainProg (idx "colSet"))
  multiFindRepeat : p.procs[idx "multiFindRepeat"]? = some
    (multiFindRepeatProg (idx "multiMarkInitColors") (idx "multiScanRepeat")
      (idx "clearSeenColors"))
  clearSeenColors : p.procs[idx "clearSeenColors"]? = some clearSeenColorsProg
  multiScanRepeat : p.procs[idx "multiScanRepeat"]? = some multiScanRepeatProg
  multiMarkInitColors : p.procs[idx "multiMarkInitColors"]? = some multiMarkInitColorsProg
  multiFindTrivialColor : p.procs[idx "multiFindTrivialColor"]? = some
    (multiFindTrivialColorProg (idx "colEdgeOfColor"))
  multiVizingFan : p.procs[idx "multiVizingFan"]? = some
    (multiVizingFanProg (idx "multiFanAddLeaf") (idx "multiVizingFanLoop")
      (idx "multiFanCleanup"))
  multiVizingFanLoop : p.procs[idx "multiVizingFanLoop"]? = some
    (multiVizingFanLoopProg (idx "multiFanStep"))
  multiFanStep : p.procs[idx "multiFanStep"]? = some
    (multiFanStepProg (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "multiFanAddLeaf"))
  multiFanCleanup : p.procs[idx "multiFanCleanup"]? = some multiFanCleanupProg
  multiFanAddLeaf : p.procs[idx "multiFanAddLeaf"]? = some
    (multiFanAddLeafProg (idx "colMultiMissingColors") (idx "multiCheckLeafColors")
      (idx "multiEnqueueColors"))
  multiEnqueueColors : p.procs[idx "multiEnqueueColors"]? = some multiEnqueueColorsProg
  multiCheckLeafColors : p.procs[idx "multiCheckLeafColors"]? = some
    (multiCheckLeafColorsProg (idx "colEdgeOfColor"))
  colMultiMissingColors : p.procs[idx "colMultiMissingColors"]? = some
    (colMultiMissingColors (idx "colDeg") (idx "colDictH")
      (idx "colCopyFirstMiss") (idx "colMultiScanLow"))
  colMultiScanLow : p.procs[idx "colMultiScanLow"]? = some
    (colMultiScanLow (idx "rdictLookup"))
  colCopyFirstMiss : p.procs[idx "colCopyFirstMiss"]? = some
    (colCopyFirstMiss (idx "vsetsCopyFirst"))
  notHash : ∀ name ∈ ["multiVizingExtendEdge", "clearMultiFanBufs", "multiVizing",
      "rotateMultiChain", "multiFindRepeat", "clearSeenColors", "multiScanRepeat",
      "multiMarkInitColors", "multiFindTrivialColor", "multiVizingFan", "multiVizingFanLoop",
      "multiFanStep", "multiFanCleanup", "multiFanAddLeaf", "multiEnqueueColors",
      "multiCheckLeafColors", "colMultiMissingColors", "colMultiScanLow", "colCopyFirstMiss"],
    (rdictProcsOfIdx idx).isHash (idx name) = false

/-- Build `MultiFanProcsPlaced` from `multiFanProgMod.Placed`, `multiFanCommonMod.Placed`, and
`fanCommonMod.Placed` (the disjoint module split in `Vizing/FanProg/Module.lean`). -/
theorem MultiFanProcsPlaced.of_multiFanProgMod {p : Program} {idx : String → ℕ}
    (hFan : multiFanProgMod.Placed p idx)
    (hMultiCommon : multiFanCommonMod.Placed p idx)
    (hFanCommon : fanCommonMod.Placed p idx)
    (hNotHashFan : ∀ name ∈ multiFanProgMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false)
    (hNotHashMultiCommon : ∀ name ∈ multiFanCommonMod.names,
      (rdictProcsOfIdx idx).isHash (idx name) = false)
    (hNotHashFanCommon : ∀ name ∈ fanCommonMod.names,
      (rdictProcsOfIdx idx).isHash (idx name) = false) :
    MultiFanProcsPlaced p idx where
  multiVizingExtendEdge := hFan "multiVizingExtendEdge" _ (by simp [multiFanProgMod]; rfl)
  clearMultiFanBufs := hFan "clearMultiFanBufs" _ (by simp [multiFanProgMod]; rfl)
  multiVizing := hFan "multiVizing" _ (by simp [multiFanProgMod]; rfl)
  rotateMultiChain := hFan "rotateMultiChain" _ (by simp [multiFanProgMod]; rfl)
  multiFindRepeat := hMultiCommon "multiFindRepeat" _ (by simp [multiFanCommonMod]; rfl)
  clearSeenColors := hFanCommon "clearSeenColors" _ (by simp [fanCommonMod]; rfl)
  multiScanRepeat := hMultiCommon "multiScanRepeat" _ (by simp [multiFanCommonMod]; rfl)
  multiMarkInitColors := hMultiCommon "multiMarkInitColors" _ (by simp [multiFanCommonMod]; rfl)
  multiFindTrivialColor := hMultiCommon "multiFindTrivialColor" _ (by simp [multiFanCommonMod]; rfl)
  multiVizingFan := hFan "multiVizingFan" _ (by simp [multiFanProgMod]; rfl)
  multiVizingFanLoop := hFan "multiVizingFanLoop" _ (by simp [multiFanProgMod]; rfl)
  multiFanStep := hFan "multiFanStep" _ (by simp [multiFanProgMod]; rfl)
  multiFanCleanup := hMultiCommon "multiFanCleanup" _ (by simp [multiFanCommonMod]; rfl)
  multiFanAddLeaf := hFan "multiFanAddLeaf" _ (by simp [multiFanProgMod]; rfl)
  multiEnqueueColors := hMultiCommon "multiEnqueueColors" _ (by simp [multiFanCommonMod]; rfl)
  multiCheckLeafColors := hMultiCommon "multiCheckLeafColors" _ (by simp [multiFanCommonMod]; rfl)
  colMultiMissingColors := hFan "colMultiMissingColors" _ (by simp [multiFanProgMod]; rfl)
  colMultiScanLow := hFan "colMultiScanLow" _ (by simp [multiFanProgMod]; rfl)
  colCopyFirstMiss := hFan "colCopyFirstMiss" _ (by simp [multiFanProgMod]; rfl)
  notHash := fun nm hnm => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashFanCommon _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashMultiCommon _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)
    · exact hNotHashFan _ (by decide)

private theorem multiFanProgMod_multiVizingFan_omeets {w : ℕ} {p : Program} {idx : String → ℕ}
    {memSize : ℕ → ℕ} {kMin : ℕ}
    (hw : 16 < 2 ^ w) (hDS9 : DS9Placed p idx) (hFan : MultiFanProcsPlaced p idx)
    (isPriv : ℕ → Bool) (hS : DS9Specs w p idx isPriv memSize kMin) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingFan")
      ((multiVizingFanSpec w).withCost fun (_, G, _, u, _, _, _, mu, _, _, _) _ =>
        990 * G.deg u + 350 * mu + 960) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have hnh := hFan.notHash
  have hVCopy_mp := vsetsCopyFirst_meetsPriv (w := w)
    (hDS9.det "vsetsCopyFirst" _ (by simp [ds9DetMod]; rfl))
  have hCopyMiss_mp := colCopyFirstMiss_meetsPriv (w := w) (by omega)
    hFan.colCopyFirstMiss hVCopy_mp
  have hCopyMiss_no : p.NoOracle (rdictOracle w dp isPriv) (idx "colCopyFirstMiss") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hnh "colCopyFirstMiss" (by decide)))
      hFan.colCopyFirstMiss
      (fun h hd => by
        simp [colCopyFirstMiss, Stmt.DirectCalls] at hd
        subst hd; exact noOracle_vsetsCopyFirst (w := w) hDS9 isPriv memSize kMin)
  have hScanLow := colMultiScanLow_omeets (w := w) (dp := dp) hDS9.rdictDistinct (by omega)
    (hnh "colMultiScanLow" (by decide)) hFan.colMultiScanLow isPriv
  have hMultiMiss := colMultiMissingColors_omeets (w := w) (dp := dp)
    (hnh "colMultiMissingColors" (by decide)) hFan.colMultiMissingColors isPriv
    (hS.colDeg.toOracle (noOracle_colDeg (w := w) hDS9 isPriv memSize kMin))
    (hS.colDictH.toOracle (noOracle_colDictH (w := w) hDS9 isPriv memSize kMin))
    (hCopyMiss_mp.toOracle hCopyMiss_no) hScanLow
  have hCheckLeaf := multiCheckLeafColorsProg_omeets (w := w) (dp := dp)
    (hnh "multiCheckLeafColors" (by decide)) hFan.multiCheckLeafColors isPriv hS.colEdgeOfColor
  have hEnq_mp := multiEnqueueColorsProg_meetsPriv (w := w) (by omega) hFan.multiEnqueueColors
  have hEnq_no : p.NoOracle (rdictOracle w dp isPriv) (idx "multiEnqueueColors") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "multiEnqueueColors" (by decide)))
      hFan.multiEnqueueColors
      (fun h hd => by simp [multiEnqueueColorsProg, forRange, forUp, Stmt.DirectCalls] at hd)
  have hAddLeaf := multiFanAddLeafProg_omeets (w := w) (dp := dp)
    (hnh "multiFanAddLeaf" (by decide)) hFan.multiFanAddLeaf isPriv
    hMultiMiss hCheckLeaf (hEnq_mp.toOracle hEnq_no)
  have hStep := multiFanStepProg_omeets (w := w) (dp := dp)
    (hnh "multiFanStep" (by decide)) hFan.multiFanStep isPriv
    hS.colEdgeOfColor (hS.colOtherEnd.toOracle (noOracle_colOtherEnd (w := w) hDS9 isPriv memSize kMin))
    hAddLeaf
  have hLoop := multiVizingFanLoopProg_omeets (w := w) (dp := dp)
    (hnh "multiVizingFanLoop" (by decide)) hFan.multiVizingFanLoop isPriv hStep
  have hClean_mp := multiFanCleanupProg_meetsPriv (w := w) (by omega) hFan.multiFanCleanup
  have hClean_no : p.NoOracle (rdictOracle w dp isPriv) (idx "multiFanCleanup") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "multiFanCleanup" (by decide)))
      hFan.multiFanCleanup
      (fun h hd => by simp [multiFanCleanupProg, forRange, forUp, Stmt.DirectCalls] at hd)
  exact multiVizingFanProg_omeets (w := w) (dp := dp)
    (hnh "multiVizingFan" (by decide)) hFan.multiVizingFan isPriv
    hAddLeaf hLoop (hClean_mp.toOracle hClean_no)

/-- Instantiates `multiVizingExtendEdgeProg_omeets` from `DS9Placed` and `MultiFanProcsPlaced`. -/
theorem multiFanProgMod_multiVizingExtendEdge_omeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hDS9 : DS9Placed p idx) (hFan : MultiFanProcsPlaced p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingExtendEdge")
      ((multiVizingExtendEdgeSpec w).withCost fun (cCfg, _, _, _, _, vCap, cCap, _) _ =>
        3000 * vCap + 600 * cCap + 3500 * min cCfg.m cCfg.n + 3500) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have hS := ds9_placed_specs hw hDS9 isPriv memSize kMin
  have hnh := hFan.notHash
  have hMultiFan := multiFanProgMod_multiVizingFan_omeets hw hDS9 hFan isPriv hS
  have hTriv := multiFindTrivialColorProg_omeets (w := w) (dp := dp)
    (hnh "multiFindTrivialColor" (by decide)) hFan.multiFindTrivialColor isPriv hS.colEdgeOfColor
  have hMark_mp := multiMarkInitColorsProg_meetsPriv (w := w) (by omega) hFan.multiMarkInitColors
  have hScan_mp := multiScanRepeatProg_meetsPriv (w := w) (by omega) hFan.multiScanRepeat
  have hClearSeen_mp := clearSeenColorsProg_meetsPriv (w := w) (by omega) hFan.clearSeenColors
  have hRep_mp := multiFindRepeatProg_meetsPriv (w := w)
    hFan.multiFindRepeat hMark_mp hScan_mp hClearSeen_mp
  have hMark_no : p.NoOracle (rdictOracle w dp isPriv) (idx "multiMarkInitColors") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "multiMarkInitColors" (by decide)))
      hFan.multiMarkInitColors
      (fun h hd => by simp [multiMarkInitColorsProg, Stmt.DirectCalls] at hd)
  have hScan_no : p.NoOracle (rdictOracle w dp isPriv) (idx "multiScanRepeat") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "multiScanRepeat" (by decide)))
      hFan.multiScanRepeat
      (fun h hd => by simp [multiScanRepeatProg, forRange, forUp, Stmt.DirectCalls] at hd)
  have hClearSeen_no : p.NoOracle (rdictOracle w dp isPriv) (idx "clearSeenColors") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "clearSeenColors" (by decide)))
      hFan.clearSeenColors
      (fun h hd => by simp [clearSeenColorsProg, forRange, forUp, Stmt.DirectCalls] at hd)
  have hRep_no : p.NoOracle (rdictOracle w dp isPriv) (idx "multiFindRepeat") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hnh "multiFindRepeat" (by decide)))
      hFan.multiFindRepeat
      (fun h hd => by
        simp [multiFindRepeatProg, Stmt.DirectCalls] at hd
        rcases hd with rfl | rfl | rfl
        · exact hMark_no
        · exact hScan_no
        · exact hClearSeen_no)
  have hRot := rotateMultiChainProg_omeets (w := w) (dp := dp)
    (hnh "rotateMultiChain" (by decide)) hFan.rotateMultiChain isPriv hS.colSet
  have hMultiViz := multiVizingProg_omeets (w := w) (dp := dp)
    (hnh "multiVizing" (by decide)) hFan.multiVizing isPriv
    hTriv (hRep_mp.toOracle hRep_no) hS.altPathFlip hRot
  have hClearBufs_mp := clearMultiFanBufsProg_meetsPriv (w := w) (by omega) hFan.clearMultiFanBufs
  have hClearBufs_no : p.NoOracle (rdictOracle w dp isPriv) (idx "clearMultiFanBufs") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "clearMultiFanBufs" (by decide)))
      hFan.clearMultiFanBufs
      (fun h hd => by simp [clearMultiFanBufsProg, forRange, forUp, Stmt.DirectCalls] at hd)
  exact multiVizingExtendEdgeProg_omeets (w := w) (dp := dp)
    (hnh "multiVizingExtendEdge" (by decide)) hFan.multiVizingExtendEdge isPriv
    (hS.colFirstEnd.toOracle (noOracle_colFirstEnd (w := w) hDS9 isPriv memSize kMin))
    (hS.colOtherEnd.toOracle (noOracle_colOtherEnd (w := w) hDS9 isPriv memSize kMin))
    (hS.colMissing.toOracle (noOracle_colMissing (w := w) hDS9 isPriv memSize kMin))
    hMultiFan hMultiViz (hClearBufs_mp.toOracle hClearBufs_no)

/-! ### 4. Placement and verification of `multiVizingBatchMod` -/

/-- Full placement bundle for multigraph batch Vizing extension (`multiVizingBatchMod`,
`batchSharedMod`, `MultiFanProcsPlaced`, and `DS9Placed`). -/
structure MultiVizingBatchPlaced (p : Program) (idx : String → ℕ) : Prop where
  batch : multiVizingBatchMod.Placed p idx
  fan : MultiFanProcsPlaced p idx
  shared : BatchSharedPlaced p idx
  notHashBatch : ∀ name ∈ multiVizingBatchMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false

/-- **Placed multigraph batch Vizing-chain theorem (`multiVizingBatchMod_omeets`)**:
for any program `p` placing `multiVizingBatchMod`, `batchSharedMod`, `MultiFanProcsPlaced`, and
`DS9Placed`, any word size `w`, dictionary capacity `K`, and private region `isPriv`,
`idx "multiVizingBatch"` meets `multiVizingBatchOSpec K w` with cost
`multiBatchCost n m Δ λ = 3400 * (m + 1) + λ * (4200 * (Δ + min m n + 1))`. -/
theorem multiVizingBatchMod_omeets {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiVizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiVizingBatch")
      ((multiVizingBatchOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        multiBatchCost x.n x.es.length G.maxDeg
          (G.uncolored (colOfList x.es.length x.col)).card) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  by_cases hw : 16 < 2 ^ w
  · have hShared := batchShared_placed_specs hw hP.shared isPriv memSize kMin
    have hS := ds9_placed_specs hw hP.shared.ds9 isPriv memSize kMin
    have hExt := multiFanProgMod_multiVizingExtendEdge_omeets hw hP.shared.ds9 hP.fan
      isPriv memSize kMin
    have hLoop := multiVizingBatchLoop_omeets (dp := dp)
      (hP.notHashBatch "multiVizingBatchLoop" (by decide))
      (hP.batch "multiVizingBatchLoop" _ (by simp [multiVizingBatchMod]; rfl)) isPriv
      (hS.colGet.toOracle (noOracle_colGet (w := w) hP.shared.ds9 isPriv memSize kMin))
      hExt
    exact multiVizingBatchProg_omeets (dp := dp)
      (hP.notHashBatch "multiVizingBatch" (by decide))
      (hP.batch "multiVizingBatch" _ (by simp [multiVizingBatchMod]; rfl)) isPriv
      hShared.setup hLoop hShared.teardown
  · -- When `2 ^ w ≤ 16`, `multiBatchWordBound ≥ 64 < 2 ^ w` is vacuous.
    have hO : (rdictOracle w dp isPriv).call (idx "multiVizingBatch") = none :=
      rdictOracle_call_of_not_isHash (hP.notHashBatch "multiVizingBatch" (by decide))
    unfold OMeets
    rw [hO]
    refine ⟨_, hP.batch "multiVizingBatch" _ (by simp [multiVizingBatchMod]; rfl), fun x args ds => ?_⟩
    intro st ds0 ω h hf c hpre
    obtain ⟨_, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h1, _, c1, _, _, _, _, hbody, _⟩ := hpre'
    simp only [multiVizingBatchOSpec, Assn.iSup_apply] at hbody
    obtain ⟨_, _, _, _, _, hbody'⟩ := hbody
    simp only [mul_assoc] at hbody'
    obtain ⟨⟨_, _, _, _, _, hwb⟩, _⟩ := Assn.pure_mul_apply.mp hbody'
    unfold multiBatchWordBound at hwb
    omega

/-! ### 5. Standalone linked program: non-vacuity check -/

/-- Standalone list of modules for multigraph batch Vizing extension. -/
def multiVizingBatchStandaloneMods : List (Module String) :=
  [multiVizingBatchMod, batchSharedMod, multiFanProgMod, multiFanCommonMod, fanCommonMod] ++ ds9Mods

/-- Standalone linked program placing `multiVizingBatchMod`, `batchSharedMod`, `multiFanProgMod`,
`multiFanCommonMod`, `fanCommonMod`, and `ds9Mods`. -/
def multiVizingBatchStandaloneProg : Program := link multiVizingBatchStandaloneMods

/-- Index map of `multiVizingBatchStandaloneProg`. -/
def multiVizingBatchStandaloneIdx : String → ℕ := linkIndex multiVizingBatchStandaloneMods

private lemma m_linkNames_append {ι : Type} (ms₁ ms₂ : List (Module ι)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  induction ms₁ with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.cons_append, linkNames, linkProcs_cons, List.map_append] at ih ⊢
    rw [List.append_assoc]
    exact congrArg (m.names ++ ·) ih

theorem multiVizingBatchStandaloneMods_nodup : (linkNames multiVizingBatchStandaloneMods).Nodup := by
  rw [multiVizingBatchStandaloneMods, m_linkNames_append, List.nodup_append]
  refine ⟨nodup_of_check (by decide), ds9Mods_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hall : (linkNames [multiVizingBatchMod, batchSharedMod, multiFanProgMod,
      multiFanCommonMod, fanCommonMod]).all (fun s => decide (s ∉ linkNames ds9Mods)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy

private lemma m_linkIndex_ne_of_ne {ι : Type} [DecidableEq ι] {ms : List (Module ι)}
    {a b : ι} (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  dsimp only [linkIndex] at heq
  apply hne
  have h1 : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = a :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have h2 : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = b :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  rw [← h1, ← h2]
  simp only [heq]

theorem multiVizingBatchStandalone_placed :
    MultiVizingBatchPlaced multiVizingBatchStandaloneProg multiVizingBatchStandaloneIdx := by
  have hnd := multiVizingBatchStandaloneMods_nodup
  have hrew : multiVizingBatchStandaloneMods =
      ([multiVizingBatchMod, batchSharedMod, multiFanProgMod, multiFanCommonMod, fanCommonMod] ++
        ds9CoreMods) ++ [rdictStubMod] := by
    simp [multiVizingBatchStandaloneMods, ds9Mods]
  have hnd_split : (linkNames ([multiVizingBatchMod, batchSharedMod, multiFanProgMod,
      multiFanCommonMod, fanCommonMod] ++ ds9CoreMods) ++
      linkNames [rdictStubMod]).Nodup := by
    rwa [hrew, m_linkNames_append] at hnd
  have hdisj := (List.nodup_append.mp hnd_split).2.2
  have hmem_of_core : ∀ nm ∈ linkNames ([multiVizingBatchMod, batchSharedMod, multiFanProgMod,
      multiFanCommonMod, fanCommonMod] ++ ds9CoreMods),
      nm ∈ linkNames multiVizingBatchStandaloneMods := by
    intro nm hnm
    rw [hrew, m_linkNames_append, List.mem_append]; exact Or.inl hnm
  have hr_mem : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      r ∈ linkNames multiVizingBatchStandaloneMods := by
    intro r hr
    rw [hrew, m_linkNames_append, List.mem_append]
    right; simpa [linkNames, linkProcs, rdictStubMod] using hr
  have hnotHash_core : ∀ nm ∈ linkNames ([multiVizingBatchMod, batchSharedMod, multiFanProgMod,
      multiFanCommonMod, fanCommonMod] ++ ds9CoreMods),
      (rdictProcsOfIdx multiVizingBatchStandaloneIdx).isHash (multiVizingBatchStandaloneIdx nm) = false := by
    intro nm hnm
    have hne : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        multiVizingBatchStandaloneIdx nm ≠ multiVizingBatchStandaloneIdx r := by
      intro r hr
      refine m_linkIndex_ne_of_ne (ms := multiVizingBatchStandaloneMods)
        (hmem_of_core nm hnm) (hr_mem r hr) ?_
      intro heq; subst heq
      exact hdisj nm hnm nm (by simpa [linkNames, linkProcs, rdictStubMod] using hr) rfl
    simp only [RDictProcs.isHash, rdictProcsOfIdx, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hne "rdictInit" (by simp), hne "rdictLookup" (by simp)⟩,
      hne "rdictInsert" (by simp)⟩, hne "rdictDelete" (by simp)⟩, hne "rdictClear" (by simp)⟩
  have hDS9 : DS9Placed multiVizingBatchStandaloneProg multiVizingBatchStandaloneIdx := by
    refine ⟨
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [multiVizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      ?_, ?_⟩
    · have hne : ∀ a b, a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
          b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] → a ≠ b →
          multiVizingBatchStandaloneIdx a ≠ multiVizingBatchStandaloneIdx b :=
        fun a b ha hb hab => m_linkIndex_ne_of_ne (ms := multiVizingBatchStandaloneMods)
          (hr_mem a ha) (hr_mem b hb) hab
      dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
      exact ⟨hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide)⟩
    · intro nm hnm
      exact hnotHash_core nm (by rw [m_linkNames_append, List.mem_append]; exact Or.inr hnm)
  have hmem_head : ∀ {m : Module String} {ms : List (Module String)} {nm : String},
      nm ∈ m.names → nm ∈ linkNames (m :: ms) := fun h => by
    rw [linkNames, linkProcs_cons, List.map_append, List.mem_append]; exact Or.inl h
  have hmem_tail : ∀ {m : Module String} {ms : List (Module String)} {nm : String},
      nm ∈ linkNames ms → nm ∈ linkNames (m :: ms) := fun h => by
    rw [linkNames, linkProcs_cons, List.map_append, List.mem_append]; exact Or.inr h
  refine ⟨
    link_placed hnd (by simp [multiVizingBatchStandaloneMods]),
    MultiFanProcsPlaced.of_multiFanProgMod
      (link_placed hnd (by simp [multiVizingBatchStandaloneMods]))
      (link_placed hnd (by simp [multiVizingBatchStandaloneMods]))
      (link_placed hnd (by simp [multiVizingBatchStandaloneMods]))
      (fun nm hnm => hnotHash_core nm (hmem_tail (hmem_tail (hmem_head hnm))))
      (fun nm hnm => hnotHash_core nm (hmem_tail (hmem_tail (hmem_tail (hmem_head hnm)))))
      (fun nm hnm => hnotHash_core nm
        (hmem_tail (hmem_tail (hmem_tail (hmem_tail (hmem_head hnm)))))),
    ⟨link_placed hnd (by simp [multiVizingBatchStandaloneMods]), hDS9, fun nm hnm =>
      hnotHash_core nm (hmem_tail (hmem_head hnm))⟩,
    fun nm hnm => hnotHash_core nm (hmem_head hnm)⟩

end Vizing.BatchProg
