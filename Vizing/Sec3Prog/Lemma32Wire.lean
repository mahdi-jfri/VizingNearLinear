module

public import Vizing.Sec3Prog.Lemma32Batch
public import Vizing.Sec3Prog.Bundle

/-!
# Uniform-constant module wiring for Lemma 3.2 (`Lemma32Wire`)

Bundles all non-data-structure procedures of the Section 3 Lemma 3.2 implementation (interleaved
parallel copies of Algorithm 1, random-tape drawing, `for`-on-`bipView` setup/step/writeback/clear,
`while`-step on `bipView`, path traversal/flip, and copy-block management) into `lemma32CoreMod`,
ordered strictly top-down so every procedure call targets a strictly higher index.

Proves uniform explicit-constant `Meets` / `MeetsP` bounds (with concrete `ℕ` constants
`L32_KPrep`, `L32_stepCred`, `L32_KSetup`, `L32_KStep`, `L32_KClean` independent of word size `w`)
for `idx "lemma32Batch"` from `Placed` assumptions of `lemma32CoreMod` and `sec3DSMods`
(`bipColorMod`, `pathUFForMod`, `pathUFCoreMod`, `vsetsMod`, `idxSetMod`, `colorCountMod`),
assuming only `256 < 2 ^ w`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing

namespace Sec3

open Bipartite EdgeGraph

/-! ### 1. Top-down module bundle (`lemma32CoreMod`) and uniform constants -/

/-- All non-DS procedures of Lemma 3.2 (everything below `lemma32Prog`), ordered strictly top-down
so every internal call targets a strictly higher index and every external call targets
`sec3DSMods` (`bipColorMod`, `pathUFForMod`, `pathUFCoreMod`, `vsetsMod`, `idxSetMod`,
`colorCountMod`). -/
def lemma32CoreMod : Module String :=
  ⟨[ ("lemma32Batch", fun idx =>
        lemma32Batch (idx "lemma32ParPrep") (idx "lemma32BatchTail"))
   , ("lemma32BatchTail", fun idx =>
        lemma32BatchTail (idx "fillRandTape") (idx "lemma32RunInterleaved") (idx "lemma32ParCleanup"))
   , ("lemma32ParPrep", fun idx =>
        lemma32ParPrep (idx "lemma32ParPrepAB") (idx "lemma32ParWriteHdr")
          (idx "bipViewsInitAll") (idx "lemma32ParInitSlots"))
   , ("lemma32ParPrepAB", fun idx =>
        lemma32ParPrepAB (idx "bipBaseTwoLeastCommon") (idx "bipBaseColorClassCopy"))
   , ("lemma32ParWriteHdr", fun idx =>
        lemma32ParWriteHdr (idx "parLog2Max2Plus1") (idx "parCeilPow2Mask"))
   , ("lemma32ParInitSlots", fun idx =>
        lemma32ParInitSlots (idx "alg1InitCopyHdr"))
   , ("parLog2Max2Plus1", fun _ => parLog2Max2Plus1)
   , ("parCeilPow2Mask", fun _ => parCeilPow2Mask)
   , ("lemma32RunInterleaved", fun idx =>
        lemma32RunInterleaved (idx "lemma32AdvanceCopy"))
   , ("lemma32AdvanceCopy", fun idx =>
        lemma32AdvanceCopy (idx "lemma32StepWhile") (idx "lemma32StepForSetup") (idx "lemma32StepFor"))
   , ("lemma32StepWhile", fun idx =>
        lemma32StepWhile (idx "lemma32DrawEdge") (idx "alg1WhileStep") (idx "lemma32WhileFinish"))
   , ("lemma32WhileFinish", fun _ => lemma32WhileFinish)
   , ("lemma32DrawEdge", fun idx =>
        lemma32DrawEdge (idx "tapeDrawNext"))
   , ("lemma32StepForSetup", fun idx =>
        lemma32StepForSetup (idx "alg1ForViewSetup"))
   , ("lemma32StepFor", fun idx =>
        lemma32StepFor (idx "alg1ForViewStep"))
   , ("lemma32ParCleanup", fun idx =>
        lemma32ParCleanup (idx "lemma32ParWriteWinner") (idx "lemma32ParFreeCopies")
          (idx "lemma32ParTeardown"))
   , ("lemma32ParWriteWinner", fun idx =>
        lemma32ParWriteWinner (idx "alg1ForViewWriteBack"))
   , ("lemma32ParFreeCopies", fun idx =>
        lemma32ParFreeCopies (idx "alg1ForViewClear") (idx "alg1ClearCopyState")
          (idx "alg1FreeCopyHdr") (idx "alg1ZeroPrefix"))
   , ("lemma32ParTeardown", fun idx =>
        lemma32ParTeardown (idx "bipViewsCommitWinner") (idx "bipViewsDiscardRange")
          (idx "alg1ZeroPrefix"))
   -- Random tape
   , ("fillRandTape", fun _ => fillRandTape)
   , ("tapeDrawNext", fun _ => tapeDrawNext)
   -- Algorithm 1 `for` loop on `bipView`
   , ("alg1ForViewSetup", fun idx =>
        alg1ForViewSetup (idx "alg1ForViewPrep") (idx "alg1ForViewInitUF"))
   , ("alg1ForViewPrep", fun idx =>
        alg1ForViewPrep (idx "alg1ForViewExtractAB") (idx "alg1ForCopyPhi")
          (idx "alg1ForFillEnds") (idx "pathUFMapVerts"))
   , ("alg1ForViewInitUF", fun idx =>
        alg1ForViewInitUF (idx "pathUFInitActInc") (idx "pathUFInitAB"))
   , ("alg1ForViewStep", fun idx =>
        alg1ForViewStep (idx "pathUFForStep"))
   , ("alg1ForViewWriteBack", fun idx =>
        alg1ForViewWriteBack (idx "pathUFReadout") (idx "bipViewSetColor"))
   , ("alg1ForViewClear", fun idx =>
        alg1ForViewClear (idx "pathUFForClear") (idx "pathUFUnmapVerts") (idx "alg1ForClearAux"))
   , ("alg1ForViewExtractAB", fun _ => alg1ForViewExtractAB)
   , ("alg1ForCopyPhi", fun _ => alg1ForCopyPhi)
   , ("alg1ForFillEnds", fun _ => alg1ForFillEnds)
   , ("alg1ForClearAux", fun _ => alg1ForClearAux)
   -- Algorithm 1 `while` step (ordered strictly top-down)
   , ("alg1WhileStep", fun idx =>
        alg1WhileStep (idx "bipBaseGetEnds") (idx "bipViewMissingColor")
          (idx "alg1WhileCaseDirect") (idx "alg1WhileCasePaths"))
   , ("alg1WhileCasePaths", fun idx =>
        alg1WhileCasePaths (idx "bipViewTraversePath") (idx "alg1WhileCasePathV")
          (idx "alg1ZeroPrefix"))
   , ("alg1WhileCasePathV", fun idx =>
        alg1WhileCasePathV (idx "bipViewTraversePath") (idx "alg1WhileFinishPaths")
          (idx "alg1ZeroBothBufs"))
   , ("alg1WhileFinishPaths", fun idx =>
        alg1WhileFinishPaths (idx "alg1WhileCheckHit") (idx "alg1ZeroBothBufs"))
   , ("alg1ZeroBothBufs", fun idx =>
        alg1ZeroBothBufs (idx "alg1ZeroPrefix"))
   , ("alg1WhileCheckHit", fun idx =>
        alg1WhileCheckHit (idx "alg1CommitFlip"))
   , ("alg1CommitFlip", fun idx =>
        alg1CommitFlip (idx "bipViewFlipBuf"))
   , ("alg1WhileCaseDirect", fun idx =>
        alg1WhileCaseDirect (idx "bipViewSetColor"))
   -- Algorithm 1 path traversal / flip
   , ("bipViewTraversePath", fun idx =>
        bipViewTraversePath (idx "bipViewEdgeOfColor") (idx "bipBaseGetEnds"))
   , ("bipViewFlipBuf", fun idx =>
        bipViewFlipBuf (idx "bipViewSetColor"))
   -- Algorithm 1 copy-state management
   , ("alg1ZeroPrefix", fun _ => alg1ZeroPrefix)
   , ("alg1InitCopyHdr", fun _ => alg1InitCopyHdr)
   , ("alg1ResetCopyHdr", fun _ => alg1ResetCopyHdr)
   , ("alg1FreeCopyHdr", fun _ => alg1FreeCopyHdr)
   , ("alg1ClearCopyState", fun idx =>
        alg1ClearCopyState (idx "bipBaseGetEnds"))
   ]⟩

/-- Uniform explicit step-cost constants for `lemma32Batch` (independent of word size `w`). -/
def L32_KPrep : ℕ := 610
def L32_stepCred : ℕ := 18000
def L32_KSetup : ℕ := 3200
def L32_KStep : ℕ := 1200
def L32_KClean : ℕ := 235211

/-! ### 2. Explicit-constant wiring of `bipColorMod` + `dsMods` -/

/-- Bundled explicit-constant `Meets` certificates for all `bipColorMod` operations used by
Lemma 3.2 (uniform across all `w` with `256 < 2 ^ w`). -/
structure BipColorWired (w : ℕ) (p : Program) (idx : String → ℕ) where
  hGetEnds : Meets w p (idx "bipBaseGetEnds") (bipBaseGetEndsPairSpec.withCost fun _ _ => 40)
  hTwoLeast : Meets w p (idx "bipBaseTwoLeastCommon") (bipBaseTwoLeastCommonSpec.withCost fun _ _ => 145)
  hCCCopy : Meets w p (idx "bipBaseColorClassCopy")
    (bipBaseColorClassCopySpec.withCost fun x _ => 50 * (x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1))
  hViewsInit : Meets w p (idx "bipViewsInitAll")
    (bipViewsInitAllSpec.withCost fun x _ => 200 * (x.2.2.2.2.2 + 1))
  hViewEOC : Meets w p (idx "bipViewEdgeOfColor") (bipViewEdgeOfColorSpec.withCost fun _ _ => 85)
  hViewSet : Meets w p (idx "bipViewSetColor") (bipViewSetColorSpec.withCost fun _ _ => 2890)
  hViewMiss : Meets w p (idx "bipViewMissingColor") (bipViewMissingColorSpec.withCost fun _ _ => 780)
  hViewsDis : Meets w p (idx "bipViewsDiscardRange")
    (bipViewsDiscardRangeSpec.withCost fun x _ =>
      860 * (x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1))
  hViewsCom : Meets w p (idx "bipViewsCommitWinner")
    (bipViewsCommitWinnerSpec.withCost fun x _ =>
      4660 * (x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1 + 1))

private theorem wire_bipColor {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpB : bipColorMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    BipColorWired w p idx := by
  have hw1 : 1 < 2 ^ w := by omega
  have hCCLeast := colorCountLeast_meets (w := w)
    (hpCC.get (n := "colorCountLeast") (b := fun _ => colorCountLeast) (by simp [colorCountMod]))
  have hCCInc := colorCountInc_meets (w := w)
    (hpCC.get (n := "colorCountInc") (b := fun _ => colorCountInc) (by simp [colorCountMod]))
  have hCCDec := colorCountDec_meets (w := w)
    (hpCC.get (n := "colorCountDec") (b := fun _ => colorCountDec) (by simp [colorCountMod]))
  have hISCap := idxSetCap_meets (w := w)
    (hpIS.get (n := "idxSetCap") (b := fun _ => idxSetCap) (by simp [idxSetMod]))
  have hISIns := idxSetInsert_meets (w := w)
    (hpIS.get (n := "idxSetInsert") (b := fun _ => idxSetInsert) (by simp [idxSetMod]))
  have hISDel := idxSetDelete_meets (w := w)
    (hpIS.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [idxSetMod]))
  have hVSIns := vsetsInsert_meets
    (hpVS.get (n := "vsetsInsert")
      (b := fun idx => vsetsInsert (idx "idxSetCap") (idx "idxSetInsert")) (by simp [vsetsMod]))
    hISCap hISIns
  have hVSDel := vsetsDelete_meets
    (hpVS.get (n := "vsetsDelete")
      (b := fun idx => vsetsDelete (idx "idxSetDelete")) (by simp [vsetsMod]))
    hISDel
  have hGetEnds := bipBaseGetEnds_meets (w := w)
    (hpB.get (n := "bipBaseGetEnds") (b := fun _ => bipBaseGetEnds) (by simp [bipColorMod]))
  have hBaseGetF := bipBaseGetColor_frozen_meets (w := w)
    (hpB.get (n := "bipBaseGetColor") (b := fun _ => bipBaseGetColor) (by simp [bipColorMod]))
  have hBaseEOCF := bipBaseEdgeOfColor_frozen_meets (w := w)
    (hpB.get (n := "bipBaseEdgeOfColor") (b := fun _ => bipBaseEdgeOfColor) (by simp [bipColorMod]))
  have hMissLen := bipBaseFrozenMissLen_meets (w := w)
    (hpB.get (n := "bipBaseFrozenMissLen") (b := fun _ => bipBaseFrozenMissLen) (by simp [bipColorMod]))
  have hMissAt := bipBaseFrozenMissAt_meets (w := w)
    (hpB.get (n := "bipBaseFrozenMissAt") (b := fun _ => bipBaseFrozenMissAt) (by simp [bipColorMod]))
  have hTwoLeast : Meets w p (idx "bipBaseTwoLeastCommon")
      (bipBaseTwoLeastCommonSpec.withCost fun _ _ => 145) :=
    (bipBaseTwoLeastCommon_meets (FLeast := fun k => 30 * k + 30)
      (hpB.get (n := "bipBaseTwoLeastCommon")
        (b := fun idx => bipBaseTwoLeastCommon (idx "colorCountLeast")) (by simp [bipColorMod]))
      hCCLeast).withCost_mono fun _ _ => by omega
  have hCCCopy : Meets w p (idx "bipBaseColorClassCopy")
      (bipBaseColorClassCopySpec.withCost fun x _ => 50 * (x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1)) :=
    (bipBaseColorClassCopy_meets (w := w)
      (hpB.get (n := "bipBaseColorClassCopy") (b := fun _ => bipBaseColorClassCopy)
        (by simp [bipColorMod]))).withCost_mono fun _ _ => by omega
  have hDLLIns := dllInsert_meets (w := w)
    (hpB.get (n := "dllInsert") (b := fun _ => dllInsert) (by simp [bipColorMod]))
  have hDLLRem := dllRemove_meets (w := w)
    (hpB.get (n := "dllRemove") (b := fun _ => dllRemove) (by simp [bipColorMod]))
  have hBaseUn := bipBaseUncolor_meets
    (hpB.get (n := "bipBaseUncolor")
      (b := fun idx => bipBaseUncolor (idx "dllRemove") (idx "colorCountDec") (idx "vsetsInsert"))
      (by simp [bipColorMod]))
    hDLLRem hCCDec hVSIns
  have hBaseCol := bipBaseColor_meets
    (hpB.get (n := "bipBaseColor")
      (b := fun idx => bipBaseColor (idx "dllInsert") (idx "colorCountInc") (idx "vsetsDelete"))
      (by simp [bipColorMod]))
    hDLLIns hCCInc hVSDel
  have hBaseSet := bipBaseSetColor_meets
    (hpB.get (n := "bipBaseSetColor")
      (b := fun idx => bipBaseSetColor (idx "bipBaseUncolor") (idx "bipBaseColor"))
      (by simp [bipColorMod]))
    hBaseUn hBaseCol
  have hViewInit := bipViewInit_meets (w := w)
    (hpB.get (n := "bipViewInit") (b := fun _ => bipViewInit) (by simp [bipColorMod]))
  have hViewsInit : Meets w p (idx "bipViewsInitAll")
      (bipViewsInitAllSpec.withCost fun x _ => 200 * (x.2.2.2.2.2 + 1)) :=
    (bipViewsInitAll_meets
      (hpB.get (n := "bipViewsInitAll")
        (b := fun idx => bipViewsInitAll (idx "bipViewInit")) (by simp [bipColorMod]))
      hViewInit).withCost_mono fun _ _ => by omega
  have hWriteSlot := bipViewWriteSlot_meets (w := w)
    (hpB.get (n := "bipViewWriteSlot") (b := fun _ => bipViewWriteSlot) (by simp [bipColorMod]))
  have hPushFr := bipViewPushFreed_meets (w := w)
    (hpB.get (n := "bipViewPushFreed") (b := fun _ => bipViewPushFreed) (by simp [bipColorMod]))
  have hViewGet := bipViewGetColor_meets
    (hpB.get (n := "bipViewGetColor")
      (b := fun idx => bipViewGetColor (idx "bipBaseGetColor")) (by simp [bipColorMod]))
    hBaseGetF
  have hViewEOC : Meets w p (idx "bipViewEdgeOfColor")
      (bipViewEdgeOfColorSpec.withCost fun _ _ => 85) :=
    bipViewEdgeOfColor_meets
      (hpB.get (n := "bipViewEdgeOfColor")
        (b := fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")) (by simp [bipColorMod]))
      hBaseEOCF
  have hViewEOCW : Meets w p (idx "bipViewEdgeOfColor")
      (bipViewEdgeOfColorWithSpec.withCost fun _ _ => 85) :=
    bipViewEdgeOfColor_with_meets
      (hpB.get (n := "bipViewEdgeOfColor")
        (b := fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")) (by simp [bipColorMod]))
      hBaseEOCF
  have hViewUn := bipViewUncolor_meets
    (hpB.get (n := "bipViewUncolor")
      (b := fun idx => bipViewUncolor (idx "bipViewWriteSlot") (idx "bipViewPushFreed"))
      (by simp [bipColorMod]))
    hWriteSlot hPushFr
  have hViewCol := bipViewColor_meets
    (hpB.get (n := "bipViewColor")
      (b := fun idx => bipViewColor (idx "bipViewWriteSlot")) (by simp [bipColorMod]))
    hWriteSlot
  have hViewSet : Meets w p (idx "bipViewSetColor")
      (bipViewSetColorSpec.withCost fun _ _ => 2890) :=
    (bipViewSetColor_meets
      (hpB.get (n := "bipViewSetColor")
        (b := fun idx => bipViewSetColor (idx "bipBaseGetEnds") (idx "bipViewGetColor")
          (idx "bipViewUncolor") (idx "bipViewColor")) (by simp [bipColorMod]))
      hGetEnds hViewGet hViewUn hViewCol).withCost_mono fun _ _ => by
        simp [bipViewFreeCred, bipViewCurCred]
  have hPeekF := bipViewPeekFreed_meets (w := w)
    (hpB.get (n := "bipViewPeekFreed") (b := fun _ => bipViewPeekFreed) (by simp [bipColorMod]))
  have hPopF := bipViewPopFreed_meets (w := w)
    (hpB.get (n := "bipViewPopFreed") (b := fun _ => bipViewPopFreed) (by simp [bipColorMod]))
  have hScanF := bipViewScanFreed_meets
    (hpB.get (n := "bipViewScanFreed")
      (b := fun idx => bipViewScanFreed (idx "bipViewPeekFreed") (idx "bipViewPopFreed")
        (idx "bipViewEdgeOfColor")) (by simp [bipColorMod]))
    hPeekF hPopF hViewEOCW
  have hPeekC := bipViewPeekCur_meets (w := w)
    (hpB.get (n := "bipViewPeekCur") (b := fun _ => bipViewPeekCur) (by simp [bipColorMod]))
  have hAdvC := bipViewAdvCur_meets
    (hpB.get (n := "bipViewAdvCur")
      (b := fun idx => bipViewAdvCur (idx "bipViewWriteSlot")) (by simp [bipColorMod]))
    hWriteSlot
  have hScanC := bipViewScanCur_meets
    (hpB.get (n := "bipViewScanCur")
      (b := fun idx => bipViewScanCur (idx "bipViewPeekCur") (idx "bipViewAdvCur")
        (idx "bipBaseFrozenMissLen") (idx "bipBaseFrozenMissAt") (idx "bipViewEdgeOfColor"))
      (by simp [bipColorMod]))
    hPeekC hAdvC hMissLen hMissAt hViewEOCW
  have hViewMiss : Meets w p (idx "bipViewMissingColor")
      (bipViewMissingColorSpec.withCost fun _ _ => 780) :=
    bipViewMissingColor_meets
      (hpB.get (n := "bipViewMissingColor")
        (b := fun idx => bipViewMissingColor (idx "bipViewScanFreed") (idx "bipViewScanCur"))
        (by simp [bipColorMod]))
      hScanF hScanC
  have hZLog : Meets w p (idx "bipViewZeroLogged")
      (bipViewZeroLoggedSpec.withCost fun x _ => 40 * (x.2.2.1 + 1)) :=
    (bipViewZeroLogged_meets hw1
      (hpB.get (n := "bipViewZeroLogged") (b := fun _ => bipViewZeroLogged) (by simp [bipColorMod]))).withCost_mono
      fun _ _ => by omega
  have hZFr : Meets w p (idx "bipViewZeroFreed")
      (bipViewZeroFreedSpec.withCost fun x _ => 55 * (x.2.2.1 + 1)) :=
    (bipViewZeroFreed_meets hw1
      (hpB.get (n := "bipViewZeroFreed") (b := fun _ => bipViewZeroFreed) (by simp [bipColorMod]))).withCost_mono
      fun _ _ => by omega
  have hZHdr := bipViewZeroHeader_meets (w := w)
    (hpB.get (n := "bipViewZeroHeader") (b := fun _ => bipViewZeroHeader) (by simp [bipColorMod]))
  have hDis : Meets w p (idx "bipViewDiscard")
      (bipViewDiscardSpec.withCost fun x _ => 815 * (x.2.2.2.2.2 + 1)) :=
    (bipViewDiscard_meets
      (hpB.get (n := "bipViewDiscard")
        (b := fun idx => bipViewDiscard (idx "bipViewZeroLogged") (idx "bipViewZeroFreed")
          (idx "bipViewZeroHeader")) (by simp [bipColorMod]))
      hZLog hZFr hZHdr).withCost_mono fun _ _ => by omega
  have hViewsDis : Meets w p (idx "bipViewsDiscardRange")
      (bipViewsDiscardRangeSpec.withCost fun x _ =>
        860 * (x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1)) :=
    (bipViewsDiscardRange_meets
      (hpB.get (n := "bipViewsDiscardRange")
        (b := fun idx => bipViewsDiscardRange (idx "bipViewDiscard")) (by simp [bipColorMod]))
      hDis).withCost_mono fun _ _ => by omega
  have hPass1 : Meets w p (idx "bipViewCommitPass1")
      (bipViewCommitPass1Spec.withCost fun x _ => 675 * (x.2.2.2.2 + 1)) :=
    (bipViewCommitPass1_meets
      (hpB.get (n := "bipViewCommitPass1")
        (b := fun idx => bipViewCommitPass1 (idx "bipBaseUncolor")) (by simp [bipColorMod]))
      hBaseUn).withCost_mono fun _ _ => by omega
  have hPass2 : Meets w p (idx "bipViewCommitPass2")
      (bipViewCommitPass2Spec.withCost fun x _ => 1380 * (x.2.2.2.2.1 + 1)) :=
    (bipViewCommitPass2_meets
      (hpB.get (n := "bipViewCommitPass2")
        (b := fun idx => bipViewCommitPass2 (idx "bipBaseSetColor")) (by simp [bipColorMod]))
      hBaseSet).withCost_mono fun _ _ => by omega
  have hCom : Meets w p (idx "bipViewCommit")
      (bipViewCommitSpec.withCost fun x _ => 2850 * (x.2.2.2.2.2.2 + 1)) :=
    (bipViewCommit_meets
      (hpB.get (n := "bipViewCommit")
        (b := fun idx => bipViewCommit (idx "bipViewZeroLogged") (idx "bipViewZeroFreed")
          (idx "bipViewZeroHeader") (idx "bipViewCommitPass1") (idx "bipViewCommitPass2"))
        (by simp [bipColorMod]))
      hZLog hZFr hZHdr hPass1 hPass2).withCost_mono fun _ _ => by omega
  have hViewsCom : Meets w p (idx "bipViewsCommitWinner")
      (bipViewsCommitWinnerSpec.withCost fun x _ =>
        4660 * (x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1 + 1)) :=
    (bipViewsCommitWinner_meets
      (hpB.get (n := "bipViewsCommitWinner")
        (b := fun idx => bipViewsCommitWinner (idx "bipViewsDiscardRange") (idx "bipViewCommit"))
        (by simp [bipColorMod]))
      hViewsDis hCom).withCost_mono fun _ _ => by omega
  exact ⟨hGetEnds, hTwoLeast, hCCCopy, hViewsInit, hViewEOC, hViewSet, hViewMiss, hViewsDis, hViewsCom⟩

/-! ### 3. Explicit-constant wiring of `pathUFForMod` + `pathUFCoreMod` -/

/-- Bundled explicit-constant `Meets` certificates for all `PathUF` operations used by Lemma 3.2. -/
structure PathUFWired (w : ℕ) (p : Program) (idx : String → ℕ) where
  hMapVerts : Meets w p (idx "pathUFMapVerts")
    (pathUFMapVertsSpec.withCost fun x _ => 140 * (x.2.1 + 1))
  hUnmapVerts : Meets w p (idx "pathUFUnmapVerts")
    (pathUFUnmapVertsSpec.withCost fun x _ => 60 * (x.2.1 + x.2.2.1 + 1))
  hInitActInc : ∀ n m, Meets w p (idx "pathUFInitActInc")
    (pathUFInitActIncSpec (n := n) (m := m) |>.withCost fun x _ => 55 * (x.2.2.2.2 + 1))
  hInitAB : ∀ n m, Meets w p (idx "pathUFInitAB")
    (pathUFInitABSpec (n := n) (m := m) |>.withCost fun x _ =>
      570 * (x.M.V + (x.kAB + 1) * (Nat.log 2 x.M.V + 1)))
  hForStep : ∀ n m, Meets w p (idx "pathUFForStep")
    (pathUFForStepSpec (n := n) (m := m) |>.withCost fun x _ =>
      L32_KStep * (Nat.log 2 x.1.M.V + 1))
  hReadout : ∀ n m, Meets w p (idx "pathUFReadout")
    (pathUFReadoutSpec (n := n) (m := m) |>.withCost fun x _ =>
      100 * ((x.1.K + 1) * (Nat.log 2 x.1.V + 1)))
  hForClear : Meets w p (idx "pathUFForClear")
    (pathUFForClearSpec.withCost fun x _ => 165 * (x.1 + x.2.1 + x.2.2.1 + 1))

private theorem wire_pathUF {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpF : pathUFForMod.Placed p idx) (hpC : pathUFCoreMod.Placed p idx) :
    PathUFWired w p idx := by
  have hw2 : 2 < 2 ^ w := by omega
  have hw4 : 4 < 2 ^ w := by omega
  have hw6 : 6 < 2 ^ w := by omega
  have hInit := pathUFInit_meets hw4
    (hpC.get (n := "pathUFInit") (b := fun _ => pathUFInit) (by simp [pathUFCoreMod]))
  have hClear := pathUFClear_meets hw6
    (hpC.get (n := "pathUFClear") (b := fun _ => pathUFClear) (by simp [pathUFCoreMod]))
  have hRoot := pathUFFindRoot_meets (w := w)
    (hpC.get (n := "pathUFFindRoot") (b := fun _ => pathUFFindRoot) (by simp [pathUFCoreMod]))
  have hPar := pathUFFindParity_meets hw2
    (hpC.get (n := "pathUFFindParity") (b := fun _ => pathUFFindParity) (by simp [pathUFCoreMod]))
  have hFlipR := pathUFFlipRoot_meets hw6
    (hpC.get (n := "pathUFFlipRoot") (b := fun _ => pathUFFlipRoot) (by simp [pathUFCoreMod]))
  have hFlip := pathUFFlip_meets
    (hpC.get (n := "pathUFFlip")
      (b := fun idx => pathUFFlip (idx "pathUFFindRoot") (idx "pathUFFlipRoot"))
      (by simp [pathUFCoreMod]))
    hRoot hFlipR
  have hOther := pathUFOtherEnd_meets hw4
    (hpC.get (n := "pathUFOtherEnd")
      (b := fun idx => pathUFOtherEnd (idx "pathUFFindRoot")) (by simp [pathUFCoreMod]))
    hRoot
  have hIsMiss := pathUFIsMiss_meets hw6
    (hpC.get (n := "pathUFIsMiss")
      (b := fun idx => pathUFIsMiss (idx "pathUFFindRoot")) (by simp [pathUFCoreMod]))
    hRoot
  have hSurvE := pathUFSurvEnd_meets hw4
    (hpC.get (n := "pathUFSurvEnd") (b := fun _ => pathUFSurvEnd) (by simp [pathUFCoreMod]))
  have hSurvM := pathUFSurvMiss_meets hw6
    (hpC.get (n := "pathUFSurvMiss") (b := fun _ => pathUFSurvMiss) (by simp [pathUFCoreMod]))
  have hLink := pathUFLink_meets hw6
    (hpC.get (n := "pathUFLink") (b := fun _ => pathUFLink) (by simp [pathUFCoreMod]))
  have hMerge := pathUFMerge_meets
    (hpC.get (n := "pathUFMerge")
      (b := fun idx => pathUFMerge (idx "pathUFFindRoot") (idx "pathUFSurvEnd")
        (idx "pathUFSurvMiss") (idx "pathUFLink")) (by simp [pathUFCoreMod]))
    hRoot hSurvE hSurvM hLink
  have hAdd := pathUFAddTrackedEdge_meets (F₁ := pathUFFindParityCost)
    (F₂ := fun V => 2 * pathUFFindRootCost V + 420) hw2
    (hpF.get (n := "pathUFAddTrackedEdge")
      (b := fun idx => pathUFAddTrackedEdge (idx "pathUFFindParity") (idx "pathUFMerge"))
      (by simp [pathUFForMod]))
    hPar hMerge
  have hMapOne := pathUFMapOneVert_meets (w := w)
    (hpF.get (n := "pathUFMapOneVert") (b := fun _ => pathUFMapOneVert) (by simp [pathUFForMod]))
  have hMapVerts : Meets w p (idx "pathUFMapVerts")
      (pathUFMapVertsSpec.withCost fun x _ => 140 * (x.2.1 + 1)) :=
    (pathUFMapVerts_meets hw2
      (hpF.get (n := "pathUFMapVerts")
        (b := fun idx => pathUFMapVerts (idx "pathUFMapOneVert")) (by simp [pathUFForMod]))
      hMapOne).withCost_mono fun _ _ => by omega
  have hUnmapVerts : Meets w p (idx "pathUFUnmapVerts")
      (pathUFUnmapVertsSpec.withCost fun x _ => 60 * (x.2.1 + x.2.2.1 + 1)) :=
    (pathUFUnmapVerts_meets hw2
      (hpF.get (n := "pathUFUnmapVerts") (b := fun _ => pathUFUnmapVerts)
        (by simp [pathUFForMod]))).withCost_mono fun _ _ => by omega
  have hInitActInc : ∀ n m, Meets w p (idx "pathUFInitActInc")
      (pathUFInitActIncSpec (n := n) (m := m) |>.withCost fun x _ => 55 * (x.2.2.2.2 + 1)) :=
    fun n m => (pathUFInitActInc_meets (n := n) (m := m) hw2
      (hpF.get (n := "pathUFInitActInc") (b := fun _ => pathUFInitActInc)
        (by simp [pathUFForMod]))).withCost_mono fun _ _ => by omega
  have hInitAB : ∀ n m, Meets w p (idx "pathUFInitAB")
      (pathUFInitABSpec (n := n) (m := m) |>.withCost fun x _ =>
        570 * (x.M.V + (x.kAB + 1) * (Nat.log 2 x.M.V + 1))) := fun n m =>
    (pathUFInitAB_meets (n := n) (m := m) (FInit := fun V => 55 * V + 25)
      (FAdd := fun V => pathUFFindParityCost V + (2 * pathUFFindRootCost V + 420) + 40) hw2
      (hpF.get (n := "pathUFInitAB")
        (b := fun idx => pathUFInitAB (idx "pathUFInit") (idx "pathUFAddTrackedEdge"))
        (by simp [pathUFForMod]))
      hInit hAdd).withCost_mono fun x _ => by
        simp only [pathUFFindRootCost, pathUFFindParityCost]
        have h1 : x.kAB * (30 * Nat.log 2 x.M.V + 30 + (2 * (15 * Nat.log 2 x.M.V + 12) + 420) + 40 + 50) ≤
            570 * (x.kAB * (Nat.log 2 x.M.V + 1)) := by
          have : 30 * Nat.log 2 x.M.V + 30 + (2 * (15 * Nat.log 2 x.M.V + 12) + 420) + 40 + 50 ≤
              570 * (Nat.log 2 x.M.V + 1) := by omega
          calc x.kAB * (30 * Nat.log 2 x.M.V + 30 + (2 * (15 * Nat.log 2 x.M.V + 12) + 420) + 40 + 50)
              ≤ x.kAB * (570 * (Nat.log 2 x.M.V + 1)) := Nat.mul_le_mul_left _ this
            _ = 570 * (x.kAB * (Nat.log 2 x.M.V + 1)) := by ring
        have h2 : 570 * (x.M.V + (x.kAB + 1) * (Nat.log 2 x.M.V + 1)) =
            570 * x.M.V + 570 * (x.kAB * (Nat.log 2 x.M.V + 1)) + 570 * (Nat.log 2 x.M.V + 1) := by ring
        omega
  have hForStep : ∀ n m, Meets w p (idx "pathUFForStep")
      (pathUFForStepSpec (n := n) (m := m) |>.withCost fun x _ =>
        L32_KStep * (Nat.log 2 x.1.M.V + 1)) := fun n m =>
    (pathUFForStep_meets (n := n) (m := m)
      (FMiss := fun V => pathUFFindRootCost V + 70)
      (FOther := fun V => pathUFFindRootCost V + 50)
      (FFlip := fun V => pathUFFindRootCost V + 96)
      (FAdd := fun V => pathUFFindParityCost V + (2 * pathUFFindRootCost V + 420) + 40) hw2
      (hpF.get (n := "pathUFForStep")
        (b := fun idx => pathUFForStep (idx "pathUFIsMiss") (idx "pathUFOtherEnd")
          (idx "pathUFFlip") (idx "pathUFAddTrackedEdge")) (by simp [pathUFForMod]))
      hIsMiss hOther hFlip hAdd).withCost_mono fun x _ => by
        simp only [pathUFFindRootCost, pathUFFindParityCost, L32_KStep]; omega
  have hReadout : ∀ n m, Meets w p (idx "pathUFReadout")
      (pathUFReadoutSpec (n := n) (m := m) |>.withCost fun x _ =>
        100 * ((x.1.K + 1) * (Nat.log 2 x.1.V + 1))) := fun n m =>
    (pathUFReadout_meets (n := n) (m := m) hw2
      (hpF.get (n := "pathUFReadout")
        (b := fun idx => pathUFReadout (idx "pathUFFindParity")) (by simp [pathUFForMod]))
      hPar).withCost_mono fun x _ => by
        simp only [pathUFFindParityCost]
        have h1 : x.1.K * (30 * Nat.log 2 x.1.V + 30 + 65) ≤ 100 * (x.1.K * (Nat.log 2 x.1.V + 1)) := by
          have : 30 * Nat.log 2 x.1.V + 30 + 65 ≤ 100 * (Nat.log 2 x.1.V + 1) := by omega
          calc x.1.K * (30 * Nat.log 2 x.1.V + 30 + 65)
              ≤ x.1.K * (100 * (Nat.log 2 x.1.V + 1)) := Nat.mul_le_mul_left _ this
            _ = 100 * (x.1.K * (Nat.log 2 x.1.V + 1)) := by ring
        have h2 : 100 * ((x.1.K + 1) * (Nat.log 2 x.1.V + 1)) =
            100 * (x.1.K * (Nat.log 2 x.1.V + 1)) + 100 * (Nat.log 2 x.1.V + 1) := by ring
        omega
  have hForClear : Meets w p (idx "pathUFForClear")
      (pathUFForClearSpec.withCost fun x _ => 165 * (x.1 + x.2.1 + x.2.2.1 + 1)) :=
    (pathUFForClear_meets (FClear := fun V => 95 * V + 25) hw2
      (hpF.get (n := "pathUFForClear")
        (b := fun idx => pathUFForClear (idx "pathUFClear")) (by simp [pathUFForMod]))
      hClear).withCost_mono fun _ _ => by omega
  exact ⟨hMapVerts, hUnmapVerts, hInitActInc, hInitAB, hForStep, hReadout, hForClear⟩

/-! ### 4. Explicit-constant wiring of `Alg1` (`while` step & `for`-on-view) -/

/-- Build `Alg1StepProcs p` from `lemma32CoreMod.Placed` and `bipColorMod.Placed`. -/
def mkAlg1StepProcs {p : Program} {idx : String → ℕ}
    (hpL : lemma32CoreMod.Placed p idx) (hpB : bipColorMod.Placed p idx) : Alg1StepProcs p where
  fBaseGet := idx "bipBaseGetColor"
  fBaseEOC := idx "bipBaseEdgeOfColor"
  fGetEnds := idx "bipBaseGetEnds"
  fMissLen := idx "bipBaseFrozenMissLen"
  fMissAt := idx "bipBaseFrozenMissAt"
  fWriteSlot := idx "bipViewWriteSlot"
  fViewGet := idx "bipViewGetColor"
  fViewEOC := idx "bipViewEdgeOfColor"
  fPushFreed := idx "bipViewPushFreed"
  fViewUncolor := idx "bipViewUncolor"
  fViewColor := idx "bipViewColor"
  fViewSet := idx "bipViewSetColor"
  fPeekF := idx "bipViewPeekFreed"
  fPopF := idx "bipViewPopFreed"
  fScanFreed := idx "bipViewScanFreed"
  fPeekC := idx "bipViewPeekCur"
  fAdvC := idx "bipViewAdvCur"
  fScanCur := idx "bipViewScanCur"
  fMiss := idx "bipViewMissingColor"
  fTraverse := idx "bipViewTraversePath"
  fFlip := idx "bipViewFlipBuf"
  fZero := idx "alg1ZeroPrefix"
  fZeroBoth := idx "alg1ZeroBothBufs"
  fDirect := idx "alg1WhileCaseDirect"
  fCommitFlip := idx "alg1CommitFlip"
  fCheckHit := idx "alg1WhileCheckHit"
  fFinish := idx "alg1WhileFinishPaths"
  fPathV := idx "alg1WhileCasePathV"
  fPaths := idx "alg1WhileCasePaths"
  fWhileStep := idx "alg1WhileStep"
  hp_baseGet := hpB.get (n := "bipBaseGetColor") (b := fun _ => bipBaseGetColor) (by simp [bipColorMod])
  hp_baseEOC := hpB.get (n := "bipBaseEdgeOfColor") (b := fun _ => bipBaseEdgeOfColor) (by simp [bipColorMod])
  hp_getEnds := hpB.get (n := "bipBaseGetEnds") (b := fun _ => bipBaseGetEnds) (by simp [bipColorMod])
  hp_missLen := hpB.get (n := "bipBaseFrozenMissLen") (b := fun _ => bipBaseFrozenMissLen) (by simp [bipColorMod])
  hp_missAt := hpB.get (n := "bipBaseFrozenMissAt") (b := fun _ => bipBaseFrozenMissAt) (by simp [bipColorMod])
  hp_writeSlot := hpB.get (n := "bipViewWriteSlot") (b := fun _ => bipViewWriteSlot) (by simp [bipColorMod])
  hp_viewGet := hpB.get (n := "bipViewGetColor")
    (b := fun idx => bipViewGetColor (idx "bipBaseGetColor")) (by simp [bipColorMod])
  hp_viewEOC := hpB.get (n := "bipViewEdgeOfColor")
    (b := fun idx => bipViewEdgeOfColor (idx "bipBaseEdgeOfColor")) (by simp [bipColorMod])
  hp_pushFreed := hpB.get (n := "bipViewPushFreed") (b := fun _ => bipViewPushFreed) (by simp [bipColorMod])
  hp_viewUncolor := hpB.get (n := "bipViewUncolor")
    (b := fun idx => bipViewUncolor (idx "bipViewWriteSlot") (idx "bipViewPushFreed")) (by simp [bipColorMod])
  hp_viewColor := hpB.get (n := "bipViewColor")
    (b := fun idx => bipViewColor (idx "bipViewWriteSlot")) (by simp [bipColorMod])
  hp_viewSet := hpB.get (n := "bipViewSetColor")
    (b := fun idx => bipViewSetColor (idx "bipBaseGetEnds") (idx "bipViewGetColor")
      (idx "bipViewUncolor") (idx "bipViewColor")) (by simp [bipColorMod])
  hp_peekF := hpB.get (n := "bipViewPeekFreed") (b := fun _ => bipViewPeekFreed) (by simp [bipColorMod])
  hp_popF := hpB.get (n := "bipViewPopFreed") (b := fun _ => bipViewPopFreed) (by simp [bipColorMod])
  hp_scanFreed := hpB.get (n := "bipViewScanFreed")
    (b := fun idx => bipViewScanFreed (idx "bipViewPeekFreed") (idx "bipViewPopFreed")
      (idx "bipViewEdgeOfColor")) (by simp [bipColorMod])
  hp_peekC := hpB.get (n := "bipViewPeekCur") (b := fun _ => bipViewPeekCur) (by simp [bipColorMod])
  hp_advC := hpB.get (n := "bipViewAdvCur")
    (b := fun idx => bipViewAdvCur (idx "bipViewWriteSlot")) (by simp [bipColorMod])
  hp_scanCur := hpB.get (n := "bipViewScanCur")
    (b := fun idx => bipViewScanCur (idx "bipViewPeekCur") (idx "bipViewAdvCur")
      (idx "bipBaseFrozenMissLen") (idx "bipBaseFrozenMissAt") (idx "bipViewEdgeOfColor"))
    (by simp [bipColorMod])
  hp_miss := hpB.get (n := "bipViewMissingColor")
    (b := fun idx => bipViewMissingColor (idx "bipViewScanFreed") (idx "bipViewScanCur"))
    (by simp [bipColorMod])
  hp_traverse := hpL.get (n := "bipViewTraversePath")
    (b := fun idx => bipViewTraversePath (idx "bipViewEdgeOfColor") (idx "bipBaseGetEnds"))
    (by simp [lemma32CoreMod])
  hp_flip := hpL.get (n := "bipViewFlipBuf")
    (b := fun idx => bipViewFlipBuf (idx "bipViewSetColor")) (by simp [lemma32CoreMod])
  hp_zero := hpL.get (n := "alg1ZeroPrefix") (b := fun _ => alg1ZeroPrefix) (by simp [lemma32CoreMod])
  hp_zeroBoth := hpL.get (n := "alg1ZeroBothBufs")
    (b := fun idx => alg1ZeroBothBufs (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod])
  hp_direct := hpL.get (n := "alg1WhileCaseDirect")
    (b := fun idx => alg1WhileCaseDirect (idx "bipViewSetColor")) (by simp [lemma32CoreMod])
  hp_commitFlip := hpL.get (n := "alg1CommitFlip")
    (b := fun idx => alg1CommitFlip (idx "bipViewFlipBuf")) (by simp [lemma32CoreMod])
  hp_checkHit := hpL.get (n := "alg1WhileCheckHit")
    (b := fun idx => alg1WhileCheckHit (idx "alg1CommitFlip")) (by simp [lemma32CoreMod])
  hp_finish := hpL.get (n := "alg1WhileFinishPaths")
    (b := fun idx => alg1WhileFinishPaths (idx "alg1WhileCheckHit") (idx "alg1ZeroBothBufs"))
    (by simp [lemma32CoreMod])
  hp_pathV := hpL.get (n := "alg1WhileCasePathV")
    (b := fun idx => alg1WhileCasePathV (idx "bipViewTraversePath") (idx "alg1WhileFinishPaths")
      (idx "alg1ZeroBothBufs")) (by simp [lemma32CoreMod])
  hp_paths := hpL.get (n := "alg1WhileCasePaths")
    (b := fun idx => alg1WhileCasePaths (idx "bipViewTraversePath") (idx "alg1WhileCasePathV")
      (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod])
  hp_whileStep := hpL.get (n := "alg1WhileStep")
    (b := fun idx => alg1WhileStep (idx "bipBaseGetEnds") (idx "bipViewMissingColor")
      (idx "alg1WhileCaseDirect") (idx "alg1WhileCasePaths")) (by simp [lemma32CoreMod])

private theorem wire_alg1WhileStep {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpL : lemma32CoreMod.Placed p idx) (BW : BipColorWired w p idx) :
    Meets w p (idx "alg1WhileStep") ((alg1WhileStepSpec L32_stepCred).withCost fun _ _ => 0) := by
  have hZero : Meets w p (idx "alg1ZeroPrefix")
      (alg1ZeroPrefixSpec.withCost fun x _ => 25 * (x.1.length + 1)) :=
    (alg1ZeroPrefix_meets (by omega)
      (hpL.get (n := "alg1ZeroPrefix") (b := fun _ => alg1ZeroPrefix)
        (by simp [lemma32CoreMod]))).withCost_mono fun _ _ => by omega
  have hTrav : Meets w p (idx "bipViewTraversePath")
      (bipViewTraversePathSpec.withCost fun D _ => 345 * (traverseLen D + 1)) :=
    (bipViewTraversePath_meets
      (hpL.get (n := "bipViewTraversePath")
        (b := fun idx => bipViewTraversePath (idx "bipViewEdgeOfColor") (idx "bipBaseGetEnds"))
        (by simp [lemma32CoreMod]))
      BW.hViewEOC BW.hGetEnds).withCost_mono fun _ _ => by omega
  have hFlip : Meets w p (idx "bipViewFlipBuf")
      (bipViewFlipBufSpec.withCost fun D _ => 5905 * (flipPathLen D + 1)) :=
    (bipViewFlipBuf_meets (by omega)
      (hpL.get (n := "bipViewFlipBuf")
        (b := fun idx => bipViewFlipBuf (idx "bipViewSetColor")) (by simp [lemma32CoreMod]))
      BW.hViewSet).withCost_mono fun _ _ => by omega
  have hDir := alg1WhileCaseDirect_meets
    (hpL.get (n := "alg1WhileCaseDirect")
      (b := fun idx => alg1WhileCaseDirect (idx "bipViewSetColor")) (by simp [lemma32CoreMod]))
    BW.hViewSet
  have hCF : Meets w p (idx "alg1CommitFlip")
      (alg1CommitFlipSpec.withCost fun D _ => 12000 * (commitFlipLen D + 1)) :=
    (alg1CommitFlip_meets
      (hpL.get (n := "alg1CommitFlip")
        (b := fun idx => alg1CommitFlip (idx "bipViewFlipBuf")) (by simp [lemma32CoreMod]))
      hFlip).withCost_mono fun _ _ => by omega
  have hCheck : Meets w p (idx "alg1WhileCheckHit")
      (alg1WhileCheckHitSpec.withCost fun D _ => 12040 * (commitFlipLen D + 1)) :=
    (alg1WhileCheckHit_meets
      (hpL.get (n := "alg1WhileCheckHit")
        (b := fun idx => alg1WhileCheckHit (idx "alg1CommitFlip")) (by simp [lemma32CoreMod]))
      hCF).withCost_mono fun _ _ => by omega
  have hZB := alg1ZeroBothBufs_meets
    (hpL.get (n := "alg1ZeroBothBufs")
      (b := fun idx => alg1ZeroBothBufs (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod]))
    hZero
  have hFin := alg1WhileFinishPaths_meets
    (hpL.get (n := "alg1WhileFinishPaths")
      (b := fun idx => alg1WhileFinishPaths (idx "alg1WhileCheckHit") (idx "alg1ZeroBothBufs"))
      (by simp [lemma32CoreMod]))
    hCheck hZB
  have hPathV := alg1WhileCasePathV_meets (stepCred := 12635) (by omega)
    (hpL.get (n := "alg1WhileCasePathV")
      (b := fun idx => alg1WhileCasePathV (idx "bipViewTraversePath") (idx "alg1WhileFinishPaths")
        (idx "alg1ZeroBothBufs")) (by simp [lemma32CoreMod]))
    hTrav hFin hZB
  have hPaths := alg1WhileCasePaths_meets (stepCred := 13125) (by omega)
    (hpL.get (n := "alg1WhileCasePaths")
      (b := fun idx => alg1WhileCasePaths (idx "bipViewTraversePath") (idx "alg1WhileCasePathV")
        (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod]))
    hTrav hPathV hZero
  exact alg1WhileStep_meets (stepCred := L32_stepCred) (by unfold L32_stepCred; omega)
    (hpL.get (n := "alg1WhileStep")
      (b := fun idx => alg1WhileStep (idx "bipBaseGetEnds") (idx "bipViewMissingColor")
        (idx "alg1WhileCaseDirect") (idx "alg1WhileCasePaths")) (by simp [lemma32CoreMod]))
    BW.hGetEnds BW.hViewMiss hDir hPaths

private theorem wire_forViewSetup_plain_and_pin {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 256 < 2 ^ w) (hpL : lemma32CoreMod.Placed p idx) (PW : PathUFWired w p idx) :
    Meets w p (idx "alg1ForViewSetup") (alg1ForViewSetupSpec.withCost fun D _ =>
      545 * (D.baseABL.length + D.numSets +
        D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
      1945 * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
        D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80) ∧
    (∀ h_base : Heap, Meets w p (idx "alg1ForViewSetup")
      ((alg1ForViewSetupPinSpec h_base).withCost fun D _ =>
        545 * (D.baseABL.length + D.numSets +
          D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β + D.phiL.length + 1) +
        1945 * ((D.G.colorCount D.stMid.χ D.stMid.α + D.G.colorCount D.stMid.χ D.stMid.β +
          D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 80)) := by
  have hExtAB : Meets w p (idx "alg1ForViewExtractAB")
      (alg1ForViewExtractABSpec.withCost fun D _ => 100 * (D.baseABL.length + D.numSets + 1)) :=
    (alg1ForViewExtractAB_meets (by omega)
      (hpL.get (n := "alg1ForViewExtractAB") (b := fun _ => alg1ForViewExtractAB)
        (by simp [lemma32CoreMod]))).withCost_mono fun _ _ => by omega
  have hCopyPhi : Meets w p (idx "alg1ForCopyPhi")
      (alg1ForCopyPhiSpec.withCost fun x _ => 30 * (x.1.length + 1)) :=
    (alg1ForCopyPhi_meets (by omega)
      (hpL.get (n := "alg1ForCopyPhi") (b := fun _ => alg1ForCopyPhi)
        (by simp [lemma32CoreMod]))).withCost_mono fun _ _ => by omega
  have hFE_raw := alg1ForFillEndsFrozen_meets (w := w) (by omega)
    (hpL.get (n := "alg1ForFillEnds") (b := fun _ => alg1ForFillEnds) (by simp [lemma32CoreMod]))
  have hFE55 : Meets w p (idx "alg1ForFillEnds")
      (alg1ForFillEndsFrozenSpec.withCost fun x _ => 55 * (x.2.2.2.2.length + 1)) :=
    hFE_raw.withCost_mono fun _ _ => by omega
  have hPrep_plain : Meets w p (idx "alg1ForViewPrep")
      (alg1ForViewPrepSpec.withCost fun D _ =>
        545 * (D.baseABL.length + D.numSets +
          D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1)) :=
    (alg1ForViewPrep_meets
      (hpL.get (n := "alg1ForViewPrep")
        (b := fun idx => alg1ForViewPrep (idx "alg1ForViewExtractAB") (idx "alg1ForCopyPhi")
          (idx "alg1ForFillEnds") (idx "pathUFMapVerts")) (by simp [lemma32CoreMod]))
      hExtAB hCopyPhi hFE55 PW.hMapVerts).withCost_mono fun _ _ => by omega
  have hInitUF : Meets w p (idx "alg1ForViewInitUF")
      (alg1ForViewInitUFSpec.withCost fun D _ =>
        1945 * ((D.kAB + D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) :=
    (alg1ForViewInitUF_meets (by omega)
      (hpL.get (n := "alg1ForViewInitUF")
        (b := fun idx => alg1ForViewInitUF (idx "pathUFInitActInc") (idx "pathUFInitAB"))
        (by simp [lemma32CoreMod]))
      PW.hInitActInc PW.hInitAB).withCost_mono fun D _ => by
        have hpos : 1 ≤ (D.kAB + D.phiL.length + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) :=
          Nat.mul_pos (by omega) (by omega)
        omega
  have hpSetup := hpL.get (n := "alg1ForViewSetup")
    (b := fun idx => alg1ForViewSetup (idx "alg1ForViewPrep") (idx "alg1ForViewInitUF"))
    (by simp [lemma32CoreMod])
  refine ⟨alg1ForViewSetup_meets hpSetup hPrep_plain hInitUF, fun h_base => ?_⟩
  have hFE_pin : Meets w p (idx "alg1ForFillEnds")
      ((alg1ForFillEndsFrozenPinSpec h_base).withCost fun x _ => 55 * (x.2.2.2.2.length + 1)) :=
    alg1ForFillEndsFrozen_pin_meets (F := fun k => 55 * (k + 1))
      (hpL.get (n := "alg1ForFillEnds") (b := fun _ => alg1ForFillEnds) (by simp [lemma32CoreMod]))
      hFE55
  have hPrep_pin : Meets w p (idx "alg1ForViewPrep")
      ((alg1ForViewPrepPinSpec h_base).withCost fun D _ =>
        545 * (D.baseABL.length + D.numSets +
          D.G.colorCount D.χ_view D.α + D.G.colorCount D.χ_view D.β + D.phiL.length + 1)) :=
    (alg1ForViewPrep_pin_meets
      (hpL.get (n := "alg1ForViewPrep")
        (b := fun idx => alg1ForViewPrep (idx "alg1ForViewExtractAB") (idx "alg1ForCopyPhi")
          (idx "alg1ForFillEnds") (idx "pathUFMapVerts")) (by simp [lemma32CoreMod]))
      hExtAB hCopyPhi hFE_pin PW.hMapVerts).withCost_mono fun _ _ => by omega
  exact alg1ForViewSetup_pin_meets hpSetup hPrep_pin hInitUF

/-! ### 5. Explicit-constant wiring of Prep, Cleanup, AdvanceCopy, and Batch -/

private theorem wire_parPrep {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpL : lemma32CoreMod.Placed p idx) (BW : BipColorWired w p idx) :
    Meets w p (idx "lemma32ParPrep") ((lemma32ParPrepSpec w).withCost fun D _ =>
      L32_KPrep * (parCopies D.cfg.n + D.cfg.m / D.cfg.Δ + ceilLog2 D.lenU + 2) + 400) := by
  have hLog := parLog2Max2Plus1_meets (w := w)
    (hpL.get (n := "parLog2Max2Plus1") (b := fun _ => parLog2Max2Plus1) (by simp [lemma32CoreMod]))
  have hMask := parCeilPow2Mask_meets (w := w)
    (hpL.get (n := "parCeilPow2Mask") (b := fun _ => parCeilPow2Mask) (by simp [lemma32CoreMod]))
  have hWH := lemma32ParWriteHdr_meets
    (hpL.get (n := "lemma32ParWriteHdr")
      (b := fun idx => lemma32ParWriteHdr (idx "parLog2Max2Plus1") (idx "parCeilPow2Mask"))
      (by simp [lemma32CoreMod]))
    hLog hMask
  have hAB : Meets w p (idx "lemma32ParPrepAB")
      ((lemma32ParPrepABSpec w).withCost fun D _ => 465 * (D.cfg.m / D.cfg.Δ + 1)) :=
    (lemma32ParPrepAB_meets
      (hpL.get (n := "lemma32ParPrepAB")
        (b := fun idx => lemma32ParPrepAB (idx "bipBaseTwoLeastCommon") (idx "bipBaseColorClassCopy"))
        (by simp [lemma32CoreMod]))
      BW.hTwoLeast BW.hCCCopy).withCost_mono fun D _ => by
        generalize D.cfg.m / D.cfg.Δ = q; omega
  have hInitHdr := alg1InitCopyHdr_meets (w := w) (by omega)
    (hpL.get (n := "alg1InitCopyHdr") (b := fun _ => alg1InitCopyHdr) (by simp [lemma32CoreMod]))
  have hIS : Meets w p (idx "lemma32ParInitSlots")
      (lemma32ParInitSlotsSpec.withCost fun D _ => 400 * (parCopies D.n + 1)) :=
    (lemma32ParInitSlots_meets (by omega)
      (hpL.get (n := "lemma32ParInitSlots")
        (b := fun idx => lemma32ParInitSlots (idx "alg1InitCopyHdr")) (by simp [lemma32CoreMod]))
      hInitHdr).withCost_mono fun _ _ => by omega
  exact (lemma32ParPrep_meets
    (hpL.get (n := "lemma32ParPrep")
      (b := fun idx => lemma32ParPrep (idx "lemma32ParPrepAB") (idx "lemma32ParWriteHdr")
        (idx "bipViewsInitAll") (idx "lemma32ParInitSlots")) (by simp [lemma32CoreMod]))
    hAB hWH BW.hViewsInit hIS).withCost_mono fun D _ => by
      generalize D.cfg.m / D.cfg.Δ = q; unfold L32_KPrep; omega

private theorem wire_parCleanup {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpL : lemma32CoreMod.Placed p idx) (BW : BipColorWired w p idx) (PW : PathUFWired w p idx) :
    Meets w p (idx "lemma32ParCleanup") ((lemma32ParCleanupSpec w).withCost fun D _ =>
      L32_KClean * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) + 80) := by
  have hWB : Meets w p (idx "alg1ForViewWriteBack")
      (alg1ForViewWriteBackSpec.withCost fun D _ =>
        6300 * ((D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) :=
    (alg1ForViewWriteBack_meets (by omega)
      (hpL.get (n := "alg1ForViewWriteBack")
        (b := fun idx => alg1ForViewWriteBack (idx "pathUFReadout") (idx "bipViewSetColor"))
        (by simp [lemma32CoreMod]))
      PW.hReadout BW.hViewSet).withCost_mono fun D _ => by
        have h1 : 1 ≤ Nat.log 2 (max D.cfg.n 2) + 1 := by omega
        have h2 : (D.L.M.K + 1) ≤ (D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) :=
          Nat.le_mul_of_pos_right _ h1
        have h3 : 1 ≤ (D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) :=
          Nat.mul_pos (by omega) h1
        omega
  have hWW : Meets w p (idx "lemma32ParWriteWinner")
      ((lemma32ParWriteWinnerSpec w).withCost fun D _ =>
        38000 * ((parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))) :=
    (lemma32ParWriteWinner_meets (by omega)
      (hpL.get (n := "lemma32ParWriteWinner")
        (b := fun idx => lemma32ParWriteWinner (idx "alg1ForViewWriteBack"))
        (by simp [lemma32CoreMod]))
      hWB).withCost_mono fun D _ => by
        have h1 : 6 * parBudget D.cfg.m D.cfg.Δ + 1 ≤ 6 * (parBudget D.cfg.m D.cfg.Δ + 1) := by omega
        have h2 : (6 * parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) ≤
            6 * ((parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) := by
          calc (6 * parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)
              ≤ 6 * (parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) :=
                Nat.mul_le_mul_right _ h1
            _ = 6 * ((parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) := by ring
        have h3 : 1 ≤ (parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1) :=
          Nat.mul_pos (by omega) (by omega)
        omega
  have hClrAux : Meets w p (idx "alg1ForClearAux")
      (alg1ForClearAuxSpec.withCost fun x _ => 70 * (x.1.length + x.2.2.2.2.length + 1)) :=
    (alg1ForClearAux_meets (by omega)
      (hpL.get (n := "alg1ForClearAux") (b := fun _ => alg1ForClearAux)
        (by simp [lemma32CoreMod]))).withCost_mono fun _ _ => by omega
  have hForClear : Meets w p (idx "alg1ForViewClear")
      (alg1ForViewClearSpec.withCost fun D _ => 1190 * (D.L.M.K + 1)) :=
    (alg1ForViewClear_meets (by omega)
      (hpL.get (n := "alg1ForViewClear")
        (b := fun idx => alg1ForViewClear (idx "pathUFForClear") (idx "pathUFUnmapVerts")
          (idx "alg1ForClearAux")) (by simp [lemma32CoreMod]))
      PW.hForClear PW.hUnmapVerts hClrAux).withCost_mono fun _ _ => by omega
  have hClearCopy : Meets w p (idx "alg1ClearCopyState")
      (alg1ClearCopyStateSpec.withCost fun D _ => 170 * (D.phiL.length + D.cL.length + 1)) :=
    (alg1ClearCopyState_meets
      (hpL.get (n := "alg1ClearCopyState")
        (b := fun idx => alg1ClearCopyState (idx "bipBaseGetEnds")) (by simp [lemma32CoreMod]))
      BW.hGetEnds).withCost_mono fun _ _ => by omega
  have hFreeHdr := alg1FreeCopyHdr_meets (w := w) (by omega)
    (hpL.get (n := "alg1FreeCopyHdr") (b := fun _ => alg1FreeCopyHdr) (by simp [lemma32CoreMod]))
  have hZero : Meets w p (idx "alg1ZeroPrefix")
      (alg1ZeroPrefixSpec.withCost fun x _ => 25 * (x.1.length + 1)) :=
    (alg1ZeroPrefix_meets (by omega)
      (hpL.get (n := "alg1ZeroPrefix") (b := fun _ => alg1ZeroPrefix)
        (by simp [lemma32CoreMod]))).withCost_mono fun _ _ => by omega
  have hFC : Meets w p (idx "lemma32ParFreeCopies")
      ((lemma32ParFreeCopiesSpec w).withCost fun D _ =>
        8315 * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1))) :=
    (lemma32ParFreeCopies_meets (by omega)
      (hpL.get (n := "lemma32ParFreeCopies")
        (b := fun idx => lemma32ParFreeCopies (idx "alg1ForViewClear") (idx "alg1ClearCopyState")
          (idx "alg1FreeCopyHdr") (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod]))
      hForClear hClearCopy hFreeHdr hZero).withCost_mono fun D _ => by
        have hr : 1 ≤ parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1) :=
          Nat.mul_pos (by have := parCopies_ge_six D.cfg.n; omega) (by omega)
        omega
  have hTD : Meets w p (idx "lemma32ParTeardown")
      ((lemma32ParTeardownSpec w).withCost fun D _ =>
        188895 * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1))) :=
    (lemma32ParTeardown_meets (by omega)
      (hpL.get (n := "lemma32ParTeardown")
        (b := fun idx => lemma32ParTeardown (idx "bipViewsCommitWinner")
          (idx "bipViewsDiscardRange") (idx "alg1ZeroPrefix")) (by simp [lemma32CoreMod]))
      BW.hViewsCom BW.hViewsDis hZero).withCost_mono fun D _ => by
        have hr : 1 ≤ parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1) :=
          Nat.mul_pos (by have := parCopies_ge_six D.cfg.n; omega) (by omega)
        omega
  exact (lemma32ParCleanup_meets
    (hpL.get (n := "lemma32ParCleanup")
      (b := fun idx => lemma32ParCleanup (idx "lemma32ParWriteWinner") (idx "lemma32ParFreeCopies")
        (idx "lemma32ParTeardown")) (by simp [lemma32CoreMod]))
    hWW hFC hTD).withCost_mono fun _ _ => by unfold L32_KClean; omega

private noncomputable def wire_advTrack {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 256 < 2 ^ w) (hpL : lemma32CoreMod.Placed p idx) (hpB : bipColorMod.Placed p idx)
    (BW : BipColorWired w p idx) (PW : PathUFWired w p idx) (h_base : Heap) :
    AdvTrackProcs w p L32_stepCred L32_KSetup L32_KStep h_base := by
  have hWS := wire_alg1WhileStep hw hpL BW
  have hTD := tapeDrawNext_meets (w := w)
    (hpL.get (n := "tapeDrawNext") (b := fun _ => tapeDrawNext) (by simp [lemma32CoreMod]))
  have hDE := lemma32DrawEdge_meets
    (hpL.get (n := "lemma32DrawEdge")
      (b := fun idx => lemma32DrawEdge (idx "tapeDrawNext")) (by simp [lemma32CoreMod]))
    hTD
  have hpWF := hpL.get (n := "lemma32WhileFinish") (b := fun _ => lemma32WhileFinish)
    (by simp [lemma32CoreMod])
  have hWF := lemma32WhileFinish_meets (w := w) hpWF
  have hpSW := hpL.get (n := "lemma32StepWhile")
    (b := fun idx => lemma32StepWhile (idx "lemma32DrawEdge") (idx "alg1WhileStep")
      (idx "lemma32WhileFinish")) (by simp [lemma32CoreMod])
  have hSW_plain := lemma32StepWhile_meets (KSetup := L32_KSetup) (KStep := L32_KStep)
    hpSW hDE hWS hWF
  have hSW_pin := lemma32StepWhile_pin_meets (h_base := h_base) (mkAlg1StepProcs hpL hpB)
    hpSW hDE hWS hWF hSW_plain
  have ⟨hFVS_plain, hFVS_pin_all⟩ := wire_forViewSetup_plain_and_pin hw hpL PW
  have hpFS := hpL.get (n := "lemma32StepForSetup")
    (b := fun idx => lemma32StepForSetup (idx "alg1ForViewSetup")) (by simp [lemma32CoreMod])
  have hFS_plain := lemma32StepForSetup_meets (stepCred := L32_stepCred)
    (KSetup := L32_KSetup) (KStep := L32_KStep)
    (by unfold L32_KSetup; omega) hpFS hFVS_plain
  have hFS_pin := lemma32StepForSetup_pin_meets (h_base := h_base) hpFS (hFVS_pin_all h_base) hFS_plain
  have hFStep := alg1ForViewStep_meets (by omega)
    (hpL.get (n := "alg1ForViewStep")
      (b := fun idx => alg1ForViewStep (idx "pathUFForStep")) (by simp [lemma32CoreMod]))
    PW.hForStep
  have hSF := lemma32StepFor_meets (stepCred := L32_stepCred) (KSetup := L32_KSetup)
    (hpL.get (n := "lemma32StepFor")
      (b := fun idx => lemma32StepFor (idx "alg1ForViewStep")) (by simp [lemma32CoreMod]))
    hFStep
  have hpAdv := hpL.get (n := "lemma32AdvanceCopy")
    (b := fun idx => lemma32AdvanceCopy (idx "lemma32StepWhile") (idx "lemma32StepForSetup")
      (idx "lemma32StepFor")) (by simp [lemma32CoreMod])
  have hAdv := lemma32AdvanceCopy_pin_meets hpAdv hSW_pin hFS_pin hSF
  exact ⟨idx "lemma32DrawEdge", idx "lemma32WhileFinish", idx "lemma32StepWhile",
    idx "lemma32StepForSetup", idx "lemma32StepFor", idx "lemma32AdvanceCopy",
    hDE, hpWF, hFS_pin, hSF, hpAdv, hAdv⟩

/-- **Wired all-`ω` deterministic `Meets`** for `idx "lemma32Batch"` with uniform explicit constants
(independent of `w`, requiring only `256 < 2 ^ w`). -/
theorem lemma32Batch_wired_meets {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpL : lemma32CoreMod.Placed p idx)
    (hpB : bipColorMod.Placed p idx) (hpF : pathUFForMod.Placed p idx)
    (hpC : pathUFCoreMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    Meets w p (idx "lemma32Batch") ((lemma32BatchSpec w True).withCost fun x _ =>
      lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
        x.cfg.n x.cfg.m x.cfg.Δ) := by
  have BW := wire_bipColor hw hpB hpVS hpIS hpCC
  have PW := wire_pathUF hw hpF hpC
  have hPrep := wire_parPrep hw hpL BW
  have hClean := wire_parCleanup hw hpL BW PW
  have hAdv : ∀ h_base, Meets w p (idx "lemma32AdvanceCopy")
      ((lemma32AdvanceCopyPinSpec w L32_stepCred L32_KSetup L32_KStep h_base).withCost fun _ _ => 140) :=
    fun h_base => (wire_advTrack hw hpL hpB BW PW h_base).hAdv
  have hTail := lemma32BatchTail_meets
    (hpL.get (n := "lemma32BatchTail")
      (b := fun idx => lemma32BatchTail (idx "fillRandTape") (idx "lemma32RunInterleaved")
        (idx "lemma32ParCleanup")) (by simp [lemma32CoreMod]))
    (hpL.get (n := "fillRandTape") (b := fun _ => fillRandTape) (by simp [lemma32CoreMod]))
    (hpL.get (n := "lemma32RunInterleaved")
      (b := fun idx => lemma32RunInterleaved (idx "lemma32AdvanceCopy")) (by simp [lemma32CoreMod]))
    hAdv hClean
  exact lemma32Batch_meets
    (hpL.get (n := "lemma32Batch")
      (b := fun idx => lemma32Batch (idx "lemma32ParPrep") (idx "lemma32BatchTail"))
      (by simp [lemma32CoreMod]))
    hPrep hTail

/-- **Wired high-probability `MeetsP`** for `idx "lemma32Batch"` with uniform explicit constants
(independent of `w`, requiring only `256 < 2 ^ w`), achieving failure probability at most
`(max n 2)⁻¹`. -/
theorem lemma32Batch_wired_meetsP {w : ℕ} {p : Program} {idx : String → ℕ} (hw : 256 < 2 ^ w)
    (hpL : lemma32CoreMod.Placed p idx)
    (hpB : bipColorMod.Placed p idx) (hpF : pathUFForMod.Placed p idx)
    (hpC : pathUFCoreMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    MeetsP w p (idx "lemma32Batch")
      ((lemma32BatchSpec w False).withCost fun x _ =>
        lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
          x.cfg.n x.cfg.m x.cfg.Δ)
      (fun x _ => ((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) := by
  have BW := wire_bipColor hw hpB hpVS hpIS hpCC
  have PW := wire_pathUF hw hpF hpC
  have hPrep := wire_parPrep hw hpL BW
  have hClean := wire_parCleanup hw hpL BW PW
  have hWS := wire_alg1WhileStep hw hpL BW
  have hTail := lemma32BatchTail_meetsP (mkAlg1StepProcs hpL hpB) hWS
    (fun h_base => wire_advTrack hw hpL hpB BW PW h_base)
    (hpL.get (n := "lemma32BatchTail")
      (b := fun idx => lemma32BatchTail (idx "fillRandTape") (idx "lemma32RunInterleaved")
        (idx "lemma32ParCleanup")) (by simp [lemma32CoreMod]))
    (hpL.get (n := "fillRandTape") (b := fun _ => fillRandTape) (by simp [lemma32CoreMod]))
    (fun _ => hpL.get (n := "lemma32RunInterleaved")
      (b := fun idx => lemma32RunInterleaved (idx "lemma32AdvanceCopy")) (by simp [lemma32CoreMod]))
    (fun _ => hpL.get (n := "lemma32StepWhile")
      (b := fun idx => lemma32StepWhile (idx "lemma32DrawEdge") (idx "alg1WhileStep")
        (idx "lemma32WhileFinish")) (by simp [lemma32CoreMod]))
    hClean
  exact lemma32Batch_meetsP
    (hpL.get (n := "lemma32Batch")
      (b := fun idx => lemma32Batch (idx "lemma32ParPrep") (idx "lemma32BatchTail"))
      (by simp [lemma32CoreMod]))
    hPrep hTail

end Sec3

end Vizing
