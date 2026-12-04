module

public import Vizing.MultiConstructProg.SplitConstructProg
public import Vizing.FanProg.Module
public import Vizing.DS9.Bundle

/-!
# Non-recursive `Module String`, linkability, and linear space (`Vizing/MultiConstructProg/Module.lean`)

Bundles all 50 deterministic Word-RAM procedures of `Vizing/MultiConstructProg/` (multigraph
`Construct-U-Fans`, Appendix A.3 Lemma A.7) in strict topological (caller-before-callee,
non-recursive) order into `multiConstructProgMod : Module String`, calling the reused Section 7
(`multiConstructSec7DepsMod` / `sec7ProgMod`), Appendix A.1 (`multiFanProgUMod`,
`multiFanCommonMod`, `fanCommonMod`), Section 9 (`ds9CoreMods`), and indexed-set (`idxSetMod`)
procedures by their canonical names:

* `multiConstructProgMod`: all 50 multigraph `Construct-U-Fans` procedures, led by the 5-argument
  `Extend-To` entry point `"multiConstructUFans"` (`multiConstructUFansExtendProg`, matching
  `Vizing.ExtendProg.MultiConstructUFansProgMeets`), followed by `"multiConstructUFansRaw"`
  (`multiConstructUFansProg`), `"multiConstructUFansStep"`, `"multiExtractUFans"`,
  `"multiPruneVizingFans"`, `"multiReduceUEdges"`, `"multiUpdatePath"`, multigraph Vizing
  activation, and `MultiFanPool` wrappers. Every name starts with `"multi"` and is disjoint from
  `sec7ProgMod`, `fanProgAllMods`, `ds9CoreMods`, and `rdictStubMod`.
* `multiConstructSec7DepsMod`: the 28 reused `Vizing/Sec7Prog/` procedures (`initUEdges`,
  `copyUEdgesOfColor`, `pruneFindHit`, `FanPool*`, `zeroBuf1`, `zeroBuf3`) under their canonical
  `sec7ProgMod` names, for standalone linking (and for `Vizing/FinalC1/MultiProgram.lean`, which
  does not link `sec7ProgMod`).
* `multiConstructAllMods := [multiConstructProgMod, multiConstructSec7DepsMod]` (78 procedures):
  complete multigraph `Construct-U-Fans` module pair linked in `corC1MultiBatchFanMods`.
* `multiConstructCoreMods := multiConstructAllMods ++ [multiFanProgUMod, multiFanCommonMod, fanCommonMod] ++ ds9CoreMods`
  and `multiConstructMods := multiConstructCoreMods ++ [rdictStubMod]` (`multiConstructProg`,
  `multiConstructIdx`).
* Distinct names: `multiConstructProgMod_names_nodup`, `multiConstructAllMods_nodup`,
  `multiConstructCoreMods_nodup`, `multiConstructMods_nodup`,
  `multiConstructAllMods_fanProgAllMods_ds9CoreMods_nodup`,
  `multiConstructAllMods_fanProgAllMods_ds9Mods_nodup`.
* Determinism: `multiConstructProgMod_noRand`, `multiConstructSec7DepsMod_noRand`,
  `multiConstructAllMods_noRand`.
* Native non-recursion and full call-target validation (every call resolves to an existing
  procedure at a strictly higher index): `multiConstructProgMod_nonRecursive`,
  `multiConstructProg_callsValid`, `multiConstructProg_isNonRecursive`.
* Linear scratch space: `multiConstructScratchWords` and `multiConstructScratchWords_linear`
  (`≤ 8 * n + 40 * m + 31`), plus split-scratch bounds in `SplitConstructProg.lean` (`3 * n`
  vertex words + `≤ 45 * m + 30` edge words, all returned zeroed).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.Sec7Prog

/-- Non-recursive `Module String` bundling all 50 multigraph `Construct-U-Fans` procedures
(`Vizing/MultiConstructProg/`) in strict caller-before-callee order. Procedure 0 is the 5-argument
`Extend-To` entry point `"multiConstructUFans"` (`multiConstructUFansExtendProg`), calling
`"multiConstructUFansRaw"` (`multiConstructUFansProg`). External callees in
`multiConstructSec7DepsMod` / `sec7ProgMod`, `multiFanProgUMod`, `multiFanCommonMod`, `ds9DetMod`,
and `idxSetMod` are referenced by their canonical module names. -/
def multiConstructProgMod : WordRAM.Module String :=
  ⟨[("multiConstructUFans", fun idx =>
      multiConstructUFansExtendProg (idx "multiConstructUFansRaw")),
    ("multiConstructUFansRaw", fun idx =>
      multiConstructUFansProg (idx "initUEdges") (idx "multiConstructUFansStep")
        (idx "multiExtractUFans")),
    ("multiConstructUFansStep", fun idx =>
      multiConstructUFansStepProg (idx "fanPoolInit") (idx "multiPruneVizingFans")
        (idx "multiReduceUEdges")),
    ("multiExtractUFans", fun idx =>
      extractUFansProg (idx "multiDeleteUEdgesOfColor")),
    ("multiDeleteUEdgesOfColor", fun idx =>
      deleteUEdgesOfColorProg (idx "uEdgesOfColorCopy") (idx "uDeleteById") (idx "zeroBuf1")),
    ("multiPruneVizingFans", fun idx =>
      multiPruneVizingFansProg (idx "multiPrunePre") (idx "multiPruneStep") (idx "zeroBuf3")),
    ("multiPrunePre", fun idx =>
      multiPrunePreProg (idx "copyUEdgesOfColor") (idx "multiPrunePreScan")
        (idx "multiPrunePreCompact")),
    ("multiPrunePreScan", fun idx =>
      multiPrunePreScanProg (idx "parLookup") (idx "parInsert") (idx "multiPrunePrePair")),
    ("multiPrunePrePair", fun idx =>
      multiPrunePrePairProg (idx "parDelete") (idx "uDeleteEdge") (idx "uColSet")),
    ("multiPrunePreCompact", fun idx =>
      multiPrunePreCompactProg (idx "parDelete")),
    ("multiPruneStep", fun idx =>
      multiPruneStepProg (idx "fanPoolLookupVert") (idx "fanPoolLookupPos")
        (idx "multiPruneCase1") (idx "uAvoidingMultiVizingFan") (idx "pruneFindHit")
        (idx "multiPruneInsertDisjoint") (idx "multiPruneHitDispatch")),
    ("multiPruneInsertDisjoint", fun idx =>
      multiPruneInsertDisjointProg (idx "multiComputeMeta") (idx "multiFanPoolInsert")
        (idx "zeroBuf3") (idx "zeroBuf1")),
    ("multiComputeMeta", fun idx =>
      multiComputeMetaProg (idx "multiFindTrivialColor") (idx "multiFindRepeat")),
    ("multiPruneHitDispatch", fun idx =>
      multiPruneHitDispatchProg (idx "zeroBuf1") (idx "fanPoolLookupVert")
        (idx "fanPoolLookupPos") (idx "multiPruneCase2") (idx "multiPruneCase3")),
    ("multiPruneCase1", fun idx =>
      multiPruneCase1Prog (idx "fanPoolCopyOut") (idx "rotateMultiChainU") (idx "uColSet")
        (idx "fanPoolReadField") (idx "uDeleteEdge") (idx "multiFanPoolDelete") (idx "zeroBuf3")),
    ("multiPruneCase2", fun idx =>
      multiPruneCase2Prog (idx "rotateMultiChainU") (idx "uColSet") (idx "fanPoolReadField")
        (idx "uDeleteEdge") (idx "multiFanPoolDelete") (idx "zeroBuf3")),
    ("multiPruneCase3", fun idx =>
      multiPruneCase3Prog (idx "rotateMultiChainU") (idx "zeroBuf3") (idx "multiPruneCase3RotJ")),
    ("multiPruneCase3RotJ", fun idx =>
      multiPruneCase3RotJProg (idx "fanPoolCopyOut") (idx "rotateMultiChainU")
        (idx "fanPoolReadField") (idx "multiPruneCase3DelBoth") (idx "multiFanPoolDelete")
        (idx "zeroBuf3")),
    ("multiPruneCase3DelBoth", fun idx =>
      multiPruneCase3DelBothProg (idx "uDeleteEdge") (idx "multiPruneCase3Finish")),
    ("multiPruneCase3Finish", fun idx =>
      multiPruneCase3FinishProg (idx "uMissingColor") (idx "uInsertFan") (idx "uColSet")),
    ("multiReduceUEdges", fun idx =>
      multiReduceUEdgesProg (idx "fanPoolSize") (idx "multiActivateTrivialFans")
        (idx "multiReduceRound") (idx "multiFanPoolClearAll")),
    ("multiActivateTrivialFans", fun idx =>
      activateTrivialMultiFansProg (idx "fanPoolCopyIds") (idx "multiFanReadMeta")
        (idx "multiActivateTrivialOne") (idx "zeroBuf1")),
    ("multiActivateTrivialOne", fun idx =>
      activateTrivialOneProg (idx "multiDeleteFanUEdge") (idx "multiVizingTrivFan")
        (idx "multiMaybeDelById") (idx "multiFanPoolDelete")),
    ("multiReduceRound", fun idx =>
      multiReduceRoundProg (idx "fanPoolCopyIds") (idx "fanPoolIsLive")
        (idx "multiUpdatePath") (idx "zeroBuf1")),
    ("multiUpdatePath", fun idx =>
      multiUpdatePathProg (idx "fanPoolReadField") (idx "multiFanReadMeta")
        (idx "multiUpdatePathStep")),
    ("multiUpdatePathStep", fun idx =>
      multiUpdatePathStepProg (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "parLookup")
        (idx "multiUpdatePathCase3") (idx "multiUpdatePathExtend") (idx "multiUpdatePathHit")),
    ("multiUpdatePathHit", fun idx =>
      multiUpdatePathHitProg (idx "fanEdgeFan") (idx "fanEdgeFromV")
        (idx "multiUpdatePathCase1") (idx "multiUpdatePathCase2")
        (idx "multiUpdatePathCase2Prime")),
    ("multiUpdatePathExtend", fun idx =>
      multiUpdatePathExtendProg (idx "multiPathExtendFull") (idx "colEdgeOfColor")
        (idx "multiUpdatePathCase3")),
    ("multiUpdatePathCase1", fun idx =>
      multiUpdatePathCase1Prog (idx "fanPoolReadField") (idx "fanEdgePrevE")
        (idx "colOtherEnd") (idx "colGet") (idx "uColSet")
        (idx "multiTwoFanActivateAndRemove") (idx "uInsertFan")),
    ("multiUpdatePathCase2", fun idx =>
      multiUpdatePathCase2Prog (idx "uColSet") (idx "multiTwoFanActivateAndRemove")),
    ("multiUpdatePathCase2Prime", fun idx =>
      multiUpdatePathCase2PrimeProg (idx "fanPoolReadField") (idx "uColSet")
        (idx "multiTwoFanActivateAndRemove")),
    ("multiTwoFanActivateAndRemove", fun idx =>
      twoMultiFanActivateAndRemoveProg (idx "multiVizingAtFan") (idx "multiRemoveFanFull")),
    ("multiUpdatePathCase3", fun idx =>
      multiUpdatePathCase3Prog (idx "multiDeleteFanUEdge") (idx "multiVizingAtFan")
        (idx "multiMaybeDelById") (idx "multiPathClearFull") (idx "multiFanPoolDelete")
        (idx "multiMaybeRemoveAtY")),
    ("multiMaybeRemoveAtY", fun idx =>
      maybeRemoveAtYProg (idx "fanPoolLookupVert") (idx "multiRemoveFanFull")),
    ("multiRemoveFanFull", fun idx =>
      removeMultiFanFullProg (idx "multiDeleteFanUEdge") (idx "multiPathClearFull")
        (idx "multiFanPoolDelete")),
    ("multiMaybeDelById", fun idx =>
      maybeDelByIdProg (idx "uDeleteById")),
    ("multiVizingTrivFan", fun idx =>
      multiVizingTrivFanProg (idx "fanPoolReadField") (idx "multiFanReadMeta")
        (idx "fanPoolCopyOut") (idx "multiVizingTriv") (idx "zeroBuf3")),
    ("multiVizingAtFan", fun idx =>
      multiVizingAtFanProg (idx "fanPoolReadField") (idx "multiFanReadMeta")
        (idx "fanPoolCopyOut") (idx "multiVizingNonTriv") (idx "zeroBuf3")),
    ("multiDeleteFanUEdge", fun idx =>
      deleteMultiFanUEdgeProg (idx "fanPoolReadField") (idx "uDeleteEdge")),
    ("multiVizingTriv", fun idx =>
      multiVizingTrivProg (idx "rotateMultiChainU") (idx "uFindComponent")),
    ("multiVizingNonTriv", fun idx =>
      multiVizingNonTrivProg (idx "colEdgeOfColor") (idx "rotateMultiChainU")
        (idx "altPathFlipU") (idx "multiVizingRotTarget") (idx "uFindComponent")),
    ("multiVizingRotTarget", fun idx =>
      multiVizingRotTargetProg (idx "rotateMultiChainU")),
    ("multiFanPoolClearAll", fun idx =>
      multiFanPoolClearAllProg (idx "fanPoolCopyIds") (idx "multiPathClearPar")
        (idx "zeroBuf1") (idx "fanPoolClearAll")),
    ("multiPathClearFull", fun idx =>
      multiPathClearFullProg (idx "multiPathClearPar") (idx "fanPathClear")),
    ("multiPathClearPar", fun idx =>
      multiPathClearParProg (idx "fanPoolReadField") (idx "colFirstEnd") (idx "colOtherEnd")
        (idx "parDelete") (idx "multiFanEdgeNextE")),
    ("multiPathExtendFull", fun idx =>
      multiPathExtendFullProg (idx "fanPathExtend") (idx "parInsert")),
    ("multiFanPoolInsert", fun idx =>
      multiFanPoolInsertProg (idx "fanPoolInsert")),
    ("multiFanPoolDelete", fun idx =>
      multiFanPoolDeleteProg (idx "fanPoolDelete")),
    ("multiFanReadMeta", fun _ =>
      multiFanReadMetaProg),
    ("multiFanEdgeNextE", fun _ =>
      fanEdgeNextEProg)]⟩

/-- The 28 reused `Vizing/Sec7Prog/` procedures (`initUEdges`, `copyUEdgesOfColor`, `pruneFindHit`,
`FanPool*`, `zeroBuf1`, `zeroBuf3`) under their canonical `sec7ProgMod` names, in strict
caller-before-callee order for standalone linking (and for `Vizing/FinalC1/MultiProgram.lean`,
which links multigraph procedures without `sec7ProgMod`). Programs that already link
`sec7ProgMod` link `multiConstructProgMod` directly in front of `sec7ProgMod` without this
module. -/
def multiConstructSec7DepsMod : WordRAM.Module String :=
  ⟨[("initUEdges", fun idx =>
      initUEdgesProg (idx "colGet") (idx "colFirstEnd") (idx "colOtherEnd")
        (idx "uMissingColor") (idx "uInsertEdge")),
    ("copyUEdgesOfColor", fun idx =>
      copyUEdgesOfColorProg (idx "uEdgesOfColorCopy") (idx "uReadComp") (idx "zeroBuf1")),
    ("pruneFindHit", fun idx =>
      pruneFindHitProg (idx "fanPoolLookupVert")),
    ("fanPoolClearAll", fun idx =>
      fanPoolClearAllProg (idx "fanPoolCopyIds") (idx "fanPathClear")
        (idx "fanPoolDelete") (idx "fanPoolClearEmpty") (idx "zeroBuf1")),
    ("fanPoolClearEmpty", fun idx =>
      fanPoolClearEmptyProg (idx "idxSetClear") (idx "zeroBuf1")),
    ("fanPoolDelete", fun idx =>
      fanPoolDeleteProg (idx "fpFreeLeaves") (idx "fpClearRec") (idx "idxSetDelete")),
    ("fanPoolInsert", fun idx =>
      fanPoolInsertProg (idx "fpAllocSlot") (idx "fpInsertLeaves")
        (idx "fpWriteRec") (idx "idxSetInsert")),
    ("fpInsertLeaves", fun idx =>
      fpInsertLeavesProg (idx "fpAllocLeaf")),
    ("fanPoolInit", fun idx =>
      fanPoolInitProg (idx "idxSetInit")),
    ("fanPoolSize", fun idx =>
      fanPoolSize (idx "idxSetSize")),
    ("fanPoolIsLive", fun idx =>
      fanPoolIsLive (idx "idxSetMem")),
    ("fanPoolCopyIds", fun idx =>
      fanPoolCopyIds (idx "idxSetCopy")),
    ("fanPoolLookupVert", fun _ => fanPoolLookupVert),
    ("fanPoolLookupPos", fun _ => fanPoolLookupPos),
    ("fanPoolReadField", fun _ => fanPoolReadField),
    ("fanPoolCopyOut", fun _ => fanPoolCopyOutProg),
    ("fpAllocSlot", fun _ => fpAllocSlotProg),
    ("fpAllocLeaf", fun _ => fpAllocLeafProg),
    ("fpWriteRec", fun _ => fpWriteRecProg),
    ("fpClearRec", fun _ => fpClearRecProg),
    ("fpFreeLeaves", fun _ => fpFreeLeavesProg),
    ("fanEdgeFan", fun _ => fanEdgeFan),
    ("fanEdgeFromV", fun _ => fanEdgeFromV),
    ("fanEdgePrevE", fun _ => fanEdgePrevE),
    ("fanPathExtend", fun _ => fanPathExtendProg),
    ("fanPathClear", fun _ => fanPathClearProg),
    ("zeroBuf1", fun _ => zeroBuf1Prog),
    ("zeroBuf3", fun _ => zeroBuf3Prog)]⟩

/-- Complete self-contained multigraph `Construct-U-Fans` module pair (78 procedures), linked in
`Vizing/FinalC1/MultiProgram.lean` ahead of
`[multiFanProgUMod, multiFanCommonMod, fanCommonMod] ++ ds9CoreMods`. -/
def multiConstructAllMods : List (Module String) :=
  [multiConstructProgMod, multiConstructSec7DepsMod]

/-- Core standalone module list for multigraph `Construct-U-Fans` (without the 5 dictionary slots,
so callers can append `rdictStubMod` or the restarting dictionary module). -/
def multiConstructCoreMods : List (Module String) :=
  multiConstructAllMods ++ [multiFanProgUMod, multiFanCommonMod, fanCommonMod] ++ ds9CoreMods

/-- Complete standalone module list for multigraph `Construct-U-Fans` with oracle-intercepted
dictionary slots at the end. -/
def multiConstructMods : List (Module String) :=
  multiConstructCoreMods ++ [rdictStubMod]

/-- Standalone linked Word-RAM program for multigraph `Construct-U-Fans`. -/
def multiConstructProg : Program := link multiConstructMods

/-- Procedure-name index table for `multiConstructProg`. -/
def multiConstructIdx : String → ℕ := linkIndex multiConstructMods

/-! ### Distinct procedure names and determinism (`Module.NoRand`) -/

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

private theorem nodup_append_of_all_not_mem {l₁ l₂ : List String}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hdisj : l₁.all (fun s => decide (s ∉ l₂)) = true) : (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact of_decide_eq_true (List.all_eq_true.mp hdisj x hx) hy

/-- All 50 procedure names in `multiConstructProgMod` are distinct. -/
theorem multiConstructProgMod_names_nodup : multiConstructProgMod.names.Nodup :=
  nodup_of_check (by decide)

/-- `multiConstructAllMods` (`multiConstructProgMod` + `multiConstructSec7DepsMod`) have pairwise
distinct procedure names. -/
theorem multiConstructAllMods_nodup : (linkNames multiConstructAllMods).Nodup :=
  nodup_of_check (by decide)

/-- `multiConstructCoreMods` have pairwise distinct procedure names. -/
theorem multiConstructCoreMods_nodup : (linkNames multiConstructCoreMods).Nodup := by
  rw [multiConstructCoreMods, linkNames_append]
  exact nodup_append_of_all_not_mem
    (nodup_of_check (by decide)) ds9CoreMods_nodup (by decide)

/-- `multiConstructMods` have pairwise distinct procedure names. -/
theorem multiConstructMods_nodup : (linkNames multiConstructMods).Nodup := by
  rw [multiConstructMods, linkNames_append]
  exact nodup_append_of_all_not_mem
    multiConstructCoreMods_nodup (nodup_of_check (by decide)) (by decide)

/-- `multiConstructAllMods`, `fanProgAllMods`, and `ds9CoreMods` have pairwise distinct procedure
names (for direct linking in `Vizing/FinalC1/MultiProgram.lean`). -/
theorem multiConstructAllMods_fanProgAllMods_ds9CoreMods_nodup :
    (linkNames (multiConstructAllMods ++ fanProgAllMods ++ ds9CoreMods)).Nodup := by
  rw [List.append_assoc, linkNames_append]
  exact nodup_append_of_all_not_mem
    multiConstructAllMods_nodup fanProgAllMods_ds9CoreMods_nodup (by decide)

/-- `multiConstructAllMods`, `fanProgAllMods`, and `ds9Mods` have pairwise distinct procedure
names. -/
theorem multiConstructAllMods_fanProgAllMods_ds9Mods_nodup :
    (linkNames (multiConstructAllMods ++ fanProgAllMods ++ ds9Mods)).Nodup := by
  rw [List.append_assoc, linkNames_append]
  exact nodup_append_of_all_not_mem
    multiConstructAllMods_nodup fanProgAllMods_ds9Mods_nodup (by decide)

private theorem multiConstructProgMod_noRand_part1 :
    ∀ p ∈ multiConstructProgMod.procs.take 20, ∀ idx, (p.2 idx).NoRand := by
  change (⟨multiConstructProgMod.procs.take 20⟩ : WordRAM.Module String).NoRand
  unfold multiConstructProgMod
    multiConstructUFansExtendProg multiConstructUFansProg multiConstructUFansStepProg
    extractUFansProg deleteUEdgesOfColorProg multiPruneVizingFansProg multiPrunePreProg
    multiPrunePreScanProg multiPrunePrePairProg multiPrunePreCompactProg
    multiPruneStepProg multiPruneInsertDisjointProg multiComputeMetaProg
    multiPruneHitDispatchProg multiPruneCase1Prog multiPruneCase2Prog
    multiPruneCase3Prog multiPruneCase3RotJProg multiPruneCase3DelBothProg
    multiPruneCase3FinishProg
  wram_no_rand

private theorem multiConstructProgMod_noRand_part2 :
    ∀ p ∈ (multiConstructProgMod.procs.drop 20).take 16, ∀ idx, (p.2 idx).NoRand := by
  change (⟨(multiConstructProgMod.procs.drop 20).take 16⟩ : WordRAM.Module String).NoRand
  unfold multiConstructProgMod
    multiReduceUEdgesProg activateTrivialMultiFansProg activateTrivialOneProg
    multiReduceRoundProg multiUpdatePathProg multiUpdatePathStepProg
    multiUpdatePathHitProg multiUpdatePathExtendProg multiUpdatePathCase1Prog
    multiUpdatePathCase2Prog multiUpdatePathCase2PrimeProg
    twoMultiFanActivateAndRemoveProg multiUpdatePathCase3Prog
    maybeRemoveAtYProg removeMultiFanFullProg maybeDelByIdProg
  wram_no_rand

private theorem multiConstructProgMod_noRand_part3 :
    ∀ p ∈ multiConstructProgMod.procs.drop 36, ∀ idx, (p.2 idx).NoRand := by
  change (⟨multiConstructProgMod.procs.drop 36⟩ : WordRAM.Module String).NoRand
  unfold multiConstructProgMod
    multiVizingTrivFanProg multiVizingAtFanProg deleteMultiFanUEdgeProg
    multiVizingTrivProg multiVizingNonTrivProg multiVizingRotTargetProg
    multiFanPoolClearAllProg multiPathClearFullProg multiPathClearParProg
    multiPathExtendFullProg multiFanPoolInsertProg multiFanPoolDeleteProg
    multiFanReadMetaProg fanEdgeNextEProg
  wram_no_rand

/-- Every procedure in `multiConstructProgMod` is deterministic (uses no `rand`). -/
theorem multiConstructProgMod_noRand : multiConstructProgMod.NoRand := by
  intro p hmem idx
  have hsplit : multiConstructProgMod.procs =
      multiConstructProgMod.procs.take 20 ++
      ((multiConstructProgMod.procs.drop 20).take 16 ++ multiConstructProgMod.procs.drop 36) := by
    have hA := List.take_append_drop 16 (multiConstructProgMod.procs.drop 20)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 20 multiConstructProgMod.procs
    rw [← hA] at hB
    exact hB.symm
  rw [hsplit, List.mem_append, List.mem_append] at hmem
  rcases hmem with h1 | h2 | h3
  · exact multiConstructProgMod_noRand_part1 p h1 idx
  · exact multiConstructProgMod_noRand_part2 p h2 idx
  · exact multiConstructProgMod_noRand_part3 p h3 idx

/-- Every procedure in `multiConstructSec7DepsMod` is deterministic (uses no `rand`). -/
theorem multiConstructSec7DepsMod_noRand : multiConstructSec7DepsMod.NoRand := by
  unfold multiConstructSec7DepsMod
    initUEdgesProg copyUEdgesOfColorProg pruneFindHitProg
    fanPoolClearAllProg fanPoolClearEmptyProg fanPoolDeleteProg fanPoolInsertProg
    fpInsertLeavesProg fanPoolInitProg fanPoolSize fanPoolIsLive fanPoolCopyIds
    fanPoolLookupVert fanPoolLookupPos fanPoolReadField fanPoolCopyOutProg
    fpAllocSlotProg fpAllocLeafProg fpWriteRecProg fpClearRecProg fpFreeLeavesProg
    fanEdgeFan fanEdgeFromV fanEdgePrevE fanPathExtendProg fanPathClearProg
    zeroBuf1Prog zeroBuf3Prog
  wram_no_rand

/-- Every module in `multiConstructAllMods` is deterministic (`Module.NoRand`). -/
theorem multiConstructAllMods_noRand : ∀ m ∈ multiConstructAllMods, m.NoRand := by
  intro m hm
  simp only [multiConstructAllMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact multiConstructProgMod_noRand
  · exact multiConstructSec7DepsMod_noRand

/-! ### Native non-recursion and call-target resolution (`lo < j < hi`) -/

private def stmtCallsInRange (lo hi : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (lo < f ∧ f < hi)
  | .seq s₁ s₂ => stmtCallsInRange lo hi s₁ && stmtCallsInRange lo hi s₂
  | .cond _ s₁ s₂ => stmtCallsInRange lo hi s₁ && stmtCallsInRange lo hi s₂
  | .loop _ s => stmtCallsInRange lo hi s

private theorem stmtCallsInRange_sound {lo hi : ℕ} {s : Stmt}
    (h : stmtCallsInRange lo hi s = true) :
    ∀ j, s.Calls j → lo < j ∧ j < hi := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsInRange] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsInRange, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private def checkProcsInRange (idx : String → ℕ) (hi : ℕ) :
    ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest => stmtCallsInRange i hi (b idx) && checkProcsInRange idx hi (i + 1) rest

private theorem checkProcsInRange_sound {idx : String → ℕ} {hi : ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsInRange idx hi off ps = true →
      ∀ k (hk : k < ps.length) j, (ps[k].2 idx).Calls j → off + k < j ∧ j < hi
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, b) :: rest, h, 0, _, j, hj => by
    simp only [checkProcsInRange, Bool.and_eq_true] at h
    simpa using stmtCallsInRange_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsInRange, Bool.and_eq_true] at h
    have ih := checkProcsInRange_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsInRange_append {idx : String → ℕ} {hi off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h1 : checkProcsInRange idx hi off ps₁ = true)
    (h2 : checkProcsInRange idx hi (off + ps₁.length) ps₂ = true) :
    checkProcsInRange idx hi off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h2
  | cons q rest ih =>
    rcases q with ⟨nm, b⟩
    simp only [List.cons_append, checkProcsInRange, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)⟩

private theorem list_idxOf_append_eq {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (x : α) :
    (l₁ ++ l₂).idxOf x = if l₁.idxOf x < l₁.length then l₁.idxOf x else l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    by_cases h : x = a
    · subst h; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ (Ne.symm h), List.length_cons, ih]
      split_ifs <;> omega

/-- `link [multiConstructProgMod]` is strictly non-recursive (`Program.IsNonRecursive`). -/
theorem multiConstructProgMod_nonRecursive : (link [multiConstructProgMod]).IsNonRecursive := by
  let idx := linkIndex [multiConstructProgMod]
  have h1 : checkProcsInRange idx 100 0 (multiConstructProgMod.procs.take 25) = true := by decide
  have h2 : checkProcsInRange idx 100 25 (multiConstructProgMod.procs.drop 25) = true := by decide
  have hall : checkProcsInRange idx 100 0 multiConstructProgMod.procs = true := by
    have htd : multiConstructProgMod.procs.take 25 ++ multiConstructProgMod.procs.drop 25 =
        multiConstructProgMod.procs := List.take_append_drop 25 _
    have hlen : (multiConstructProgMod.procs.take 25).length = 25 := rfl
    rw [← htd]
    exact checkProcsInRange_append h1 (by simpa [hlen] using h2)
  intro i s hs j hj
  have hi : i < multiConstructProgMod.procs.length := by
    by_contra hge
    have : (link [multiConstructProgMod]).procs[i]? = none := by
      rw [List.getElem?_eq_none]; simp [link, linkProcs]; omega
    rw [this] at hs; cases hs
  have hget : (link [multiConstructProgMod]).procs[i]? =
      some (multiConstructProgMod.procs[i].2 idx) := by
    simp [link, linkProcs, idx, hi]
  rw [hget, Option.some.injEq] at hs; subst hs
  simpa using (checkProcsInRange_sound hall i hi j hj).1

/-! #### Chunked lookup and full call-target validation for `multiConstructProg` -/

private def mcChunk0 : List String := (multiConstructProgMod.procs.map Prod.fst).take 25
private def mcChunk1 : List String := (multiConstructProgMod.procs.map Prod.fst).drop 25
private def mcChunk2 : List String := multiConstructSec7DepsMod.procs.map Prod.fst
private def mcChunk3 : List String :=
  linkNames [multiFanProgUMod, multiFanCommonMod, fanCommonMod]
private def mcChunk4 : List String := (ds9DetMod.procs.map Prod.fst).take 31
private def mcChunk5 : List String := (ds9DetMod.procs.map Prod.fst).drop 31
private def mcChunk6 : List String := linkNames [ds9SampleMod, dllMod, vsetsMod, idxSetMod]
private def mcChunk7 : List String := linkNames [colorCountMod, ds9RandLeafMod, rdictStubMod]

private def fastMCIdx (s : String) : ℕ :=
  let i0 := mcChunk0.idxOf s
  if i0 < 25 then i0
  else
    let i1 := mcChunk1.idxOf s
    if i1 < 25 then 25 + i1
    else
      let i2 := mcChunk2.idxOf s
      if i2 < 28 then 50 + i2
      else
        let i3 := mcChunk3.idxOf s
        if i3 < 15 then 78 + i3
        else
          let i4 := mcChunk4.idxOf s
          if i4 < 31 then 93 + i4
          else
            let i5 := mcChunk5.idxOf s
            if i5 < 30 then 124 + i5
            else
              let i6 := mcChunk6.idxOf s
              if i6 < 25 then 154 + i6
              else 179 + mcChunk7.idxOf s

private theorem mcNames_eq_chunks :
    linkNames multiConstructMods =
      mcChunk0 ++ (mcChunk1 ++ (mcChunk2 ++ (mcChunk3 ++
        (mcChunk4 ++ (mcChunk5 ++ (mcChunk6 ++ mcChunk7)))))) := by
  have h01 : mcChunk0 ++ mcChunk1 = multiConstructProgMod.procs.map Prod.fst :=
    List.take_append_drop 25 _
  have h45 : mcChunk4 ++ mcChunk5 = ds9DetMod.procs.map Prod.fst :=
    List.take_append_drop 31 _
  rw [← List.append_assoc mcChunk0, h01, ← List.append_assoc mcChunk4, h45]
  simp [mcChunk2, mcChunk3, mcChunk6, mcChunk7, multiConstructMods, multiConstructCoreMods,
    multiConstructAllMods, ds9CoreMods, linkNames, linkProcs, List.map_append, List.append_assoc]

private theorem mcIdx_eq_fast : multiConstructIdx = fastMCIdx := by
  funext s
  change (linkNames multiConstructMods).idxOf s = fastMCIdx s
  rw [mcNames_eq_chunks]
  simp only [list_idxOf_append_eq, fastMCIdx]
  have h0 : mcChunk0.length = 25 := rfl
  have h1 : mcChunk1.length = 25 := rfl
  have h2 : mcChunk2.length = 28 := rfl
  have h3 : mcChunk3.length = 15 := rfl
  have h4 : mcChunk4.length = 31 := rfl
  have h5 : mcChunk5.length = 30 := rfl
  have h6 : mcChunk6.length = 25 := rfl
  simp only [h0, h1, h2, h3, h4, h5, h6]
  split_ifs <;> omega

private theorem checkProcsInRange_mcTop :
    checkProcsInRange multiConstructIdx (linkProcs multiConstructMods).length 0
      (linkProcs (multiConstructAllMods ++
        [multiFanProgUMod, multiFanCommonMod, fanCommonMod])) = true := by
  have hlen : (linkProcs multiConstructMods).length = 197 := rfl
  rw [hlen, mcIdx_eq_fast]
  have h0 : checkProcsInRange fastMCIdx 197 0 (multiConstructProgMod.procs.take 17) = true := by decide
  have h1 : checkProcsInRange fastMCIdx 197 17 ((multiConstructProgMod.procs.drop 17).take 16) = true := by decide
  have h2 : checkProcsInRange fastMCIdx 197 33 (multiConstructProgMod.procs.drop 33) = true := by decide
  have h3 : checkProcsInRange fastMCIdx 197 50 (multiConstructSec7DepsMod.procs.take 14) = true := by decide
  have h4 : checkProcsInRange fastMCIdx 197 64 (multiConstructSec7DepsMod.procs.drop 14) = true := by decide
  have h5 : checkProcsInRange fastMCIdx 197 78
      (linkProcs [multiFanProgUMod, multiFanCommonMod, fanCommonMod]) = true := by decide
  have hsplitMC : multiConstructProgMod.procs =
      multiConstructProgMod.procs.take 17 ++
      ((multiConstructProgMod.procs.drop 17).take 16 ++ multiConstructProgMod.procs.drop 33) := by
    have hA := List.take_append_drop 16 (multiConstructProgMod.procs.drop 17)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 17 multiConstructProgMod.procs
    rw [← hA] at hB; exact hB.symm
  have hsplitS7 : multiConstructSec7DepsMod.procs =
      multiConstructSec7DepsMod.procs.take 14 ++ multiConstructSec7DepsMod.procs.drop 14 :=
    (List.take_append_drop 14 _).symm
  have hmc : checkProcsInRange fastMCIdx 197 0 multiConstructProgMod.procs = true := by
    rw [hsplitMC]
    have hl0 : (multiConstructProgMod.procs.take 17).length = 17 := rfl
    have hl1 : ((multiConstructProgMod.procs.drop 17).take 16).length = 16 := rfl
    exact checkProcsInRange_append h0
      (by rw [Nat.zero_add, hl0]; exact checkProcsInRange_append h1 (by rw [hl1]; exact h2))
  have hs7 : checkProcsInRange fastMCIdx 197 50 multiConstructSec7DepsMod.procs = true := by
    rw [hsplitS7]
    have hl3 : (multiConstructSec7DepsMod.procs.take 14).length = 14 := rfl
    exact checkProcsInRange_append h3 (by rw [hl3]; exact h4)
  have hlMC : multiConstructProgMod.procs.length = 50 := rfl
  have hlS7 : multiConstructSec7DepsMod.procs.length = 28 := rfl
  simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons, linkProcs_nil,
    List.append_nil, List.append_assoc]
  have h5' : checkProcsInRange fastMCIdx 197 78
      (multiFanProgUMod.procs ++ (multiFanCommonMod.procs ++ fanCommonMod.procs)) = true := by
    simpa [linkProcs_cons, linkProcs_nil, List.append_nil, List.append_assoc] using h5
  exact checkProcsInRange_append hmc (by
    rw [Nat.zero_add, hlMC]
    exact checkProcsInRange_append hs7 (by rw [hlS7]; exact h5'))

private theorem checkProcsInRange_mcDS9 :
    checkProcsInRange multiConstructIdx 197 93 (linkProcs ds9Mods) = true := by
  rw [mcIdx_eq_fast]
  have h0 : checkProcsInRange fastMCIdx 197 93 (ds9DetMod.procs.take 20) = true := by decide
  have h1 : checkProcsInRange fastMCIdx 197 113 ((ds9DetMod.procs.drop 20).take 20) = true := by decide
  have h2 : checkProcsInRange fastMCIdx 197 133 (ds9DetMod.procs.drop 40) = true := by decide
  have h3 : checkProcsInRange fastMCIdx 197 154
      (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod]) = true := by decide
  have h4 : checkProcsInRange fastMCIdx 197 179
      (linkProcs [colorCountMod, ds9RandLeafMod, rdictStubMod]) = true := by decide
  have hdet_split : ds9DetMod.procs =
      ds9DetMod.procs.take 20 ++ ((ds9DetMod.procs.drop 20).take 20 ++ ds9DetMod.procs.drop 40) := by
    have hA := List.take_append_drop 20 (ds9DetMod.procs.drop 20)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 20 ds9DetMod.procs
    rw [← hA] at hB; exact hB.symm
  have hdet : checkProcsInRange fastMCIdx 197 93 ds9DetMod.procs = true := by
    rw [hdet_split]
    have hl0 : (ds9DetMod.procs.take 20).length = 20 := rfl
    have hl1 : ((ds9DetMod.procs.drop 20).take 20).length = 20 := rfl
    exact checkProcsInRange_append h0
      (by rw [hl0]; exact checkProcsInRange_append h1 (by rw [hl1]; exact h2))
  have hds9_split : linkProcs ds9Mods =
      ds9DetMod.procs ++
      (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod] ++
       linkProcs [colorCountMod, ds9RandLeafMod, rdictStubMod]) := by
    simp [ds9Mods, ds9CoreMods, linkProcs_cons, List.append_assoc]
  rw [hds9_split]
  have hlDet : ds9DetMod.procs.length = 61 := rfl
  have hlMid : (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod]).length = 25 := rfl
  exact checkProcsInRange_append hdet
    (by rw [hlDet]; exact checkProcsInRange_append h3 (by rw [hlMid]; exact h4))

/-- Every call inside `multiConstructProg` resolves to a valid procedure index `j` strictly above
the caller's index `i` and strictly below `multiConstructProg.procs.length`. -/
theorem multiConstructProg_callsValid :
    ∀ i s, multiConstructProg.procs[i]? = some s →
      ∀ j, s.Calls j → i < j ∧ j < multiConstructProg.procs.length := by
  have hlen : (linkProcs multiConstructMods).length = 197 := rfl
  have hsplit : linkProcs multiConstructMods =
      linkProcs (multiConstructAllMods ++
        [multiFanProgUMod, multiFanCommonMod, fanCommonMod]) ++
      linkProcs ds9Mods := by
    simp [multiConstructMods, multiConstructCoreMods, ds9Mods, linkProcs_append, List.append_assoc]
  have hlTop : (linkProcs (multiConstructAllMods ++
      [multiFanProgUMod, multiFanCommonMod, fanCommonMod])).length = 93 := rfl
  have hall : checkProcsInRange multiConstructIdx 197 0 (linkProcs multiConstructMods) = true := by
    rw [hsplit]
    exact checkProcsInRange_append (by simpa [hlen] using checkProcsInRange_mcTop)
      (by rw [Nat.zero_add, hlTop]; exact checkProcsInRange_mcDS9)
  intro i s hs j hj
  have hi : i < (linkProcs multiConstructMods).length := by
    by_contra hge
    have : multiConstructProg.procs[i]? = none := by
      rw [List.getElem?_eq_none]; simp [multiConstructProg, link]; omega
    rw [this] at hs; cases hs
  have hget : multiConstructProg.procs[i]? =
      some ((linkProcs multiConstructMods)[i].2 multiConstructIdx) := by
    simp [multiConstructProg, link, multiConstructIdx, hi]
  rw [hget, Option.some.injEq] at hs; subst hs
  simpa [multiConstructProg, link, hlen] using checkProcsInRange_sound hall i hi j hj

/-- The full standalone linked multigraph `Construct-U-Fans` program `multiConstructProg` is
natively non-recursive (`Program.IsNonRecursive`, without `derec`). -/
theorem multiConstructProg_isNonRecursive : multiConstructProg.IsNonRecursive :=
  fun i s hs j hj => (multiConstructProg_callsValid i s hs j hj).1

/-! ### Linear scratch space bound (`O(n + m)`) -/

/-- Total scratch words required by `multiConstructUFansSpec` (the `MultiFanPool` buffers plus
`snapBuf`, `compBuf`, `ueU`, `ueV`, `ueE`, `vBuf`, `eBuf`, `pBuf`, `cBuf`, `seenVertex`,
`seenColor`, `qCol`, `qPar`, and `outBuf`). Every single word is returned zeroed (`Assn.free`). -/
def multiConstructScratchWords (n m degBound μ κ : ℕ) : ℕ :=
  -- `multiFanPoolFree`: header (17) + metaBuf (3m) + fanRec (12m) + fanFree (m)
  -- + leafPool (8m) + leafFree (2m) + activeFans (2+2m)
  -- + vFanId (n) + vFanPos (n) + edgeFan (m) + edgeFromV (m) + edgePrevE (m) + edgeNextE (m)
  (17 + 3 * m + 12 * m + m + 8 * m + 2 * m + (2 + 2 * m) + n + n + m + m + m + m) +
  -- scratch buffers of `multiConstructUFansSpec`
  (m + 8 + m + m + m + degBound + degBound + degBound + (degBound + μ) +
    n + (κ + 1) + degBound + degBound + 2)

/-- Under the hypotheses of `MultiConstructUFansPre` (`μ ≤ degBound ≤ m` and `κ ≤ 2 * degBound`),
the total scratch space of `multiConstructUFansProg` is `O(n + m)`: at most `3 * n + 45 * m + 30`
words, all returned zeroed. -/
theorem multiConstructScratchWords_linear {n m degBound μ κ : ℕ}
    (hμ : μ ≤ degBound) (hdeg : degBound ≤ m) (hκ : κ ≤ 2 * degBound) :
    multiConstructScratchWords n m degBound μ κ ≤ 3 * n + 45 * m + 30 := by
  unfold multiConstructScratchWords
  omega

end Vizing.MultiConstructProg
