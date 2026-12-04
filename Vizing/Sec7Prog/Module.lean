module

public import Vizing.Sec7Prog.SplitConstructProg
public import Vizing.FanProg.Module
public import Vizing.DS9.Bundle
public import WordRAM.Space

/-!
# Non-recursive `Module String` and full linkability for Section 7 (`Vizing/Sec7Prog/Module.lean`)

Bundles all 62 deterministic Word-RAM procedures of `Vizing/Sec7Prog/` in strict topological
(caller-before-callee, non-recursive) order into `sec7ProgMod : Module String`, calling the
Section 5.3 (`fanProgUMod`, `fanCommonMod`), Section 9 (`ds9CoreMods`), and indexed-set
(`idxSetMod`) procedures by name:

* `sec7ProgMod`: full `Module String` for Section 7 (`constructUFansExtend`,
  `constructUFansSplit`, `constructUFans`, `initUEdges`, `pruneVizingFans`, `updatePath`,
  `reduceUEdges`, `FanPool`, and helpers; fixing `"uReadCompRec"` to `"uReadComp"`).
* `sec7CoreMods := [sec7ProgMod, fanProgUMod, fanCommonMod] ++ ds9CoreMods` and standalone
  `sec7Mods := sec7CoreMods ++ [rdictStubMod]` (`sec7Prog := link sec7Mods`, `sec7Idx`).
* Distinct names: `sec7ProgMod_names_nodup`, `sec7CoreMods_nodup`, `sec7Mods_nodup`,
  `sec7ProgMod_fanProgAllMods_ds9CoreMods_nodup`, `sec7ProgMod_fanProgAllMods_ds9Mods_nodup`.
* Determinism: `sec7ProgMod_noRand`.
* Native non-recursion and full call-target validation (every call resolves to an existing
  procedure at a strictly higher index): `sec7ProgMod_nonRecursive`, `sec7Prog_callsValid`,
  `sec7Prog_isNonRecursive`, and `sec7ProgMod_fanProgAllMods_ds9Mods_callsValid`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing.DS9 Vizing.FanProg

/-- Non-recursive `Module String` bundling all 62 Section 7 (`Construct-U-Fans`) procedures in
strict topological order (every caller precedes all of its callees). External callees in
`fanProgUMod`, `fanCommonMod`, `ds9DetMod`, and `idxSetMod` are referenced by their canonical
module names. -/
def sec7ProgMod : WordRAM.Module String :=
  ⟨[("constructUFansExtend", fun idx =>
      constructUFansExtendProg (idx "constructUFansSplit")),
    ("constructUFansSplit", fun idx =>
      constructUFansSplitProg (idx "initUEdges") (idx "constructUFansSplitColor")
        (idx "uStripUEdges")),
    ("constructUFans", fun idx =>
      constructUFansProg (idx "initUEdges") (idx "constructUFansColor") (idx "uStripUEdges")),
    ("initUEdges", fun idx =>
      initUEdgesProg (idx "colGet") (idx "colFirstEnd") (idx "colOtherEnd")
        (idx "uMissingColor") (idx "uInsertEdge")),
    ("uStripUEdges", fun idx =>
      uStripUEdgesProg (idx "uStripUEdgesColor")),
    ("uStripUEdgesColor", fun idx =>
      uStripUEdgesColorProg (idx "uEdgesOfColorCopy") (idx "uDeleteById") (idx "zeroBuf1")),
    ("constructUFansSplitColor", fun idx =>
      constructUFansSplitColorProg (idx "fanPoolInitSplit") (idx "pruneVizingFans")
        (idx "reduceUEdges")),
    ("fanPoolInitSplit", fun idx =>
      fanPoolInitSplitProg (idx "fanPoolInit")),
    ("constructUFansColor", fun idx =>
      constructUFansColorProg (idx "fanPoolInitScratch") (idx "pruneVizingFans")
        (idx "reduceUEdges")),
    ("fanPoolInitScratch", fun idx =>
      fanPoolInitScratchProg (idx "fanPoolInit")),
    ("pruneVizingFans", fun idx =>
      pruneVizingFansProg (idx "copyUEdgesOfColor") (idx "pruneStep") (idx "zeroBuf3")),
    ("copyUEdgesOfColor", fun idx =>
      copyUEdgesOfColorProg (idx "uEdgesOfColorCopy") (idx "uReadComp") (idx "zeroBuf1")),
    ("pruneStep", fun idx =>
      pruneStepProg (idx "fanPoolLookupVert") (idx "fanPoolLookupPos") (idx "pruneCase1")
        (idx "uAvoidingVizingFan") (idx "pruneFindHit") (idx "fanPoolInsert")
        (idx "zeroBuf3") (idx "pruneCase2") (idx "pruneCase3")),
    ("pruneCase3", fun idx =>
      pruneCase3Prog (idx "rotateFanU") (idx "zeroBuf3") (idx "pruneCase3RotJ")),
    ("pruneCase3RotJ", fun idx =>
      pruneCase3RotJProg (idx "fanPoolCopyOut") (idx "rotateFanU") (idx "fanPoolReadField")
        (idx "pruneCase3DelBoth") (idx "fanPoolDelete") (idx "zeroBuf3")),
    ("pruneCase3DelBoth", fun idx =>
      pruneCase3DelBothProg (idx "uDeleteEdge") (idx "pruneCase3Finish")),
    ("pruneCase3Finish", fun idx =>
      pruneCase3FinishProg (idx "uMissingColor") (idx "uInsertFan") (idx "uColSet")),
    ("pruneCase2", fun idx =>
      pruneCase2Prog (idx "rotateFanU") (idx "uColSet") (idx "fanPoolReadField")
        (idx "uDeleteEdge") (idx "fanPoolDelete") (idx "zeroBuf3")),
    ("pruneCase1", fun idx =>
      pruneCase1Prog (idx "fanPoolCopyOut") (idx "rotateFanU") (idx "uColSet")
        (idx "fanPoolReadField") (idx "uDeleteEdge") (idx "fanPoolDelete") (idx "zeroBuf3")),
    ("pruneFindHit", fun idx =>
      pruneFindHitProg (idx "fanPoolLookupVert")),
    ("reduceUEdges", fun idx =>
      reduceUEdgesProg (idx "activateTrivialFans") (idx "fanPoolSize")
        (idx "reduceRound") (idx "fanPoolClearAll")),
    ("activateTrivialFans", fun idx =>
      activateTrivialFansProg (idx "fanPoolCopyIds") (idx "activateTrivialFanStep")
        (idx "zeroBuf1")),
    ("activateTrivialFanStep", fun idx =>
      activateTrivialFanStepProg (idx "fanPoolReadField") (idx "colEdgeOfColor")
        (idx "activateFanAndDelDam") (idx "fanPoolDelete")),
    ("reduceRound", fun idx =>
      reduceRoundProg (idx "fanPoolCopyIds") (idx "reduceRoundStep") (idx "zeroBuf1")),
    ("reduceRoundStep", fun idx =>
      reduceRoundStepProg (idx "fanPoolIsLive") (idx "updatePath")),
    ("updatePath", fun idx =>
      updatePathProg (idx "fanPoolReadField") (idx "updatePathNextEdge")
        (idx "fanEdgeFan") (idx "fanEdgeFromV") (idx "updatePathCase1")
        (idx "updatePathCase2") (idx "colOtherEnd") (idx "fanPathExtend")
        (idx "updatePathCase3")),
    ("updatePathNextEdge", fun idx =>
      updatePathNextEdgeProg (idx "colEdgeOfColor")),
    ("updatePathCase1", fun idx =>
      updatePathCase1Prog (idx "fanPoolReadField") (idx "fanEdgePrevE") (idx "colOtherEnd")
        (idx "uColSet") (idx "updatePathBothFinish") (idx "uInsertFan")),
    ("updatePathCase2", fun idx =>
      updatePathCase2Prog (idx "uColSet") (idx "updatePathBothFinish")),
    ("updatePathBothFinish", fun idx =>
      updatePathBothFinishProg (idx "vizingAtFan") (idx "deleteFanUEdge")
        (idx "clearAndDeleteFan")),
    ("updatePathCase3", fun idx =>
      updatePathCase3Prog (idx "fanPoolReadField") (idx "activateFanAndDelDam")
        (idx "clearAndDeleteFan") (idx "fanPoolLookupVert") (idx "deleteFanUEdge")),
    ("activateFanAndDelDam", fun idx =>
      activateFanAndDelDamProg (idx "deleteFanUEdge") (idx "vizingAtFan")
        (idx "uDeleteById")),
    ("clearAndDeleteFan", fun idx =>
      clearAndDeleteFanProg (idx "fanPathClear") (idx "fanPoolDelete")),
    ("deleteFanUEdge", fun idx =>
      deleteFanUEdgeProg (idx "fanPoolReadField") (idx "uDeleteEdge")),
    ("vizingAtFan", fun idx =>
      vizingAtFanProg (idx "fanPoolReadField") (idx "fanPoolCopyOut")
        (idx "vizingAt") (idx "zeroBuf3")),
    ("vizingAt", fun idx =>
      vizingAtProg (idx "vizingRepeatIdx") (idx "colGet") (idx "vizingDamagedQuery")),
    ("vizingRepeatIdx", fun _ =>
      vizingRepeatIdxProg),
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
    ("fanPoolLookupVert", fun _ =>
      fanPoolLookupVert),
    ("fanPoolLookupPos", fun _ =>
      fanPoolLookupPos),
    ("fanPoolReadField", fun _ =>
      fanPoolReadField),
    ("fanPoolCopyOut", fun _ =>
      fanPoolCopyOutProg),
    ("fpAllocSlot", fun _ =>
      fpAllocSlotProg),
    ("fpAllocLeaf", fun _ =>
      fpAllocLeafProg),
    ("fpWriteRec", fun _ =>
      fpWriteRecProg),
    ("fpClearRec", fun _ =>
      fpClearRecProg),
    ("fpFreeLeaves", fun _ =>
      fpFreeLeavesProg),
    ("fanEdgeFan", fun _ =>
      fanEdgeFan),
    ("fanEdgeFromV", fun _ =>
      fanEdgeFromV),
    ("fanEdgePrevE", fun _ =>
      fanEdgePrevE),
    ("fanPathExtend", fun _ =>
      fanPathExtendProg),
    ("fanPathClear", fun _ =>
      fanPathClearProg),
    ("zeroBuf1", fun _ =>
      zeroBuf1Prog),
    ("zeroBuf3", fun _ =>
      zeroBuf3Prog)]⟩

/-- Core Section 7 module list (`sec7ProgMod` + `fanProgUMod` + `fanCommonMod` + `ds9CoreMods`,
without the 5 dictionary slots so callers can append `rdictStubMod` or the real restarting
dictionary). -/
def sec7CoreMods : List (Module String) :=
  [sec7ProgMod, fanProgUMod, fanCommonMod] ++ ds9CoreMods

/-- Standalone Section 7 module list with oracle-intercepted dictionary slots at the end. -/
def sec7Mods : List (Module String) :=
  sec7CoreMods ++ [rdictStubMod]

/-- Standalone linked Section 7 program. -/
def sec7Prog : Program := link sec7Mods

/-- Procedure-name index table for `sec7Prog`. -/
def sec7Idx : String → ℕ := linkIndex sec7Mods

/-! ### Distinct procedure names and determinism -/

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

/-- All 62 procedure names in `sec7ProgMod` are distinct. -/
theorem sec7ProgMod_names_nodup : sec7ProgMod.names.Nodup :=
  nodup_of_check (by decide)

/-- Combined names of `[sec7ProgMod, fanProgUMod, fanCommonMod, idxSetMod]` are distinct. -/
theorem sec7ProgMod_fanProgU_idxSet_nodup :
    (linkNames [sec7ProgMod, fanProgUMod, fanCommonMod, idxSetMod]).Nodup :=
  nodup_of_check (by decide)

private theorem nodup_append_of_all_not_mem {l₁ l₂ : List String}
    (h1 : l₁.Nodup) (h2 : l₂.Nodup)
    (hdisj : l₁.all (fun s => decide (s ∉ l₂)) = true) : (l₁ ++ l₂).Nodup := by
  rw [List.nodup_append]
  refine ⟨h1, h2, fun x hx y hy hxy => ?_⟩
  subst hxy
  exact of_decide_eq_true (List.all_eq_true.mp hdisj x hx) hy

/-- `sec7CoreMods` (`sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, and `ds9CoreMods`) have
pairwise distinct procedure names. -/
theorem sec7CoreMods_nodup : (linkNames sec7CoreMods).Nodup := by
  rw [sec7CoreMods, linkNames_append]
  exact nodup_append_of_all_not_mem
    (nodup_of_check (by decide)) ds9CoreMods_nodup (by decide)

/-- `sec7Mods` (`sec7CoreMods` + `rdictStubMod`) have pairwise distinct procedure names. -/
theorem sec7Mods_nodup : (linkNames sec7Mods).Nodup := by
  rw [sec7Mods, linkNames_append]
  exact nodup_append_of_all_not_mem sec7CoreMods_nodup (nodup_of_check (by decide)) (by decide)

/-- `sec7ProgMod`, `fanProgAllMods`, and `ds9CoreMods` have pairwise distinct procedure names. -/
theorem sec7ProgMod_fanProgAllMods_ds9CoreMods_nodup :
    (linkNames ([sec7ProgMod] ++ fanProgAllMods ++ ds9CoreMods)).Nodup := by
  rw [List.append_assoc, linkNames_append]
  exact nodup_append_of_all_not_mem
    (by simpa [linkNames, linkProcs, Module.names] using sec7ProgMod_names_nodup)
    fanProgAllMods_ds9CoreMods_nodup (by decide)

/-- `sec7ProgMod`, `fanProgAllMods`, and `ds9Mods` have pairwise distinct procedure names. -/
theorem sec7ProgMod_fanProgAllMods_ds9Mods_nodup :
    (linkNames ([sec7ProgMod] ++ fanProgAllMods ++ ds9Mods)).Nodup := by
  rw [List.append_assoc, linkNames_append]
  exact nodup_append_of_all_not_mem
    (by simpa [linkNames, linkProcs, Module.names] using sec7ProgMod_names_nodup)
    fanProgAllMods_ds9Mods_nodup (by decide)

/-- Every procedure in `sec7ProgMod` is deterministic (uses no `rand`). -/
theorem sec7ProgMod_noRand : sec7ProgMod.NoRand := by
  unfold sec7ProgMod
    constructUFansExtendProg constructUFansSplitProg constructUFansProg initUEdgesProg
    uStripUEdgesProg uStripUEdgesColorProg constructUFansSplitColorProg fanPoolInitSplitProg
    constructUFansColorProg fanPoolInitScratchProg pruneVizingFansProg copyUEdgesOfColorProg
    pruneStepProg pruneCase3Prog pruneCase3RotJProg pruneCase3DelBothProg pruneCase3FinishProg
    pruneCase2Prog pruneCase1Prog pruneFindHitProg reduceUEdgesProg activateTrivialFansProg
    activateTrivialFanStepProg reduceRoundProg reduceRoundStepProg updatePathProg
    updatePathNextEdgeProg updatePathCase1Prog updatePathCase2Prog updatePathBothFinishProg
    updatePathCase3Prog activateFanAndDelDamProg clearAndDeleteFanProg deleteFanUEdgeProg
    vizingAtFanProg vizingAtProg vizingRepeatIdxProg fanPoolClearAllProg fanPoolClearEmptyProg
    fanPoolDeleteProg fanPoolInsertProg fpInsertLeavesProg fanPoolInitProg fanPoolSize
    fanPoolIsLive fanPoolCopyIds fanPoolLookupVert fanPoolLookupPos fanPoolReadField
    fanPoolCopyOutProg fpAllocSlotProg fpAllocLeafProg fpWriteRecProg fpClearRecProg
    fpFreeLeavesProg fanEdgeFan fanEdgeFromV fanEdgePrevE fanPathExtendProg fanPathClearProg
    zeroBuf1Prog zeroBuf3Prog
  wram_no_rand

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

/-- `link [sec7ProgMod]` is strictly non-recursive (`Program.IsNonRecursive`). -/
theorem sec7ProgMod_nonRecursive : (link [sec7ProgMod]).IsNonRecursive := by
  let idx := linkIndex [sec7ProgMod]
  have h1 : checkProcsInRange idx 100 0 (sec7ProgMod.procs.take 31) = true := by decide
  have h2 : checkProcsInRange idx 100 31 (sec7ProgMod.procs.drop 31) = true := by decide
  have hall : checkProcsInRange idx 100 0 sec7ProgMod.procs = true := by
    have htd : sec7ProgMod.procs.take 31 ++ sec7ProgMod.procs.drop 31 = sec7ProgMod.procs :=
      List.take_append_drop 31 _
    have hlen : (sec7ProgMod.procs.take 31).length = 31 := rfl
    rw [← htd]
    exact checkProcsInRange_append h1 (by simpa [hlen] using h2)
  intro i s hs j hj
  have hi : i < sec7ProgMod.procs.length := by
    by_contra hge
    have : (link [sec7ProgMod]).procs[i]? = none := by
      rw [List.getElem?_eq_none]; simp [link, linkProcs]; omega
    rw [this] at hs; cases hs
  have hget : (link [sec7ProgMod]).procs[i]? = some (sec7ProgMod.procs[i].2 idx) := by
    simp [link, linkProcs, idx, hi]
  rw [hget, Option.some.injEq] at hs; subst hs
  simpa using (checkProcsInRange_sound hall i hi j hj).1

/-! #### Chunked lookup and call validation for `sec7Prog` (`sec7Mods`) -/

private def s7Chunk0 : List String := (sec7ProgMod.procs.map Prod.fst).take 31
private def s7Chunk1 : List String := (sec7ProgMod.procs.map Prod.fst).drop 31
private def s7Chunk2 : List String := linkNames [fanProgUMod, fanCommonMod]
private def s7Chunk3 : List String := (ds9DetMod.procs.map Prod.fst).take 31
private def s7Chunk4 : List String := (ds9DetMod.procs.map Prod.fst).drop 31
private def s7Chunk5 : List String := linkNames [ds9SampleMod, dllMod, vsetsMod, idxSetMod]
private def s7Chunk6 : List String := linkNames [colorCountMod, ds9RandLeafMod, rdictStubMod]

private def fastSec7Idx (s : String) : ℕ :=
  let i0 := s7Chunk0.idxOf s
  if i0 < 31 then i0
  else
    let i1 := s7Chunk1.idxOf s
    if i1 < 31 then 31 + i1
    else
      let i2 := s7Chunk2.idxOf s
      if i2 < 6 then 62 + i2
      else
        let i3 := s7Chunk3.idxOf s
        if i3 < 31 then 68 + i3
        else
          let i4 := s7Chunk4.idxOf s
          if i4 < 30 then 99 + i4
          else
            let i5 := s7Chunk5.idxOf s
            if i5 < 25 then 129 + i5
            else 154 + s7Chunk6.idxOf s

private theorem sec7Names_eq_chunks :
    linkNames sec7Mods =
      s7Chunk0 ++ (s7Chunk1 ++ (s7Chunk2 ++ (s7Chunk3 ++ (s7Chunk4 ++ (s7Chunk5 ++ s7Chunk6))))) := by
  have h01 : s7Chunk0 ++ s7Chunk1 = sec7ProgMod.procs.map Prod.fst := List.take_append_drop 31 _
  have h34 : s7Chunk3 ++ s7Chunk4 = ds9DetMod.procs.map Prod.fst := List.take_append_drop 31 _
  rw [← List.append_assoc s7Chunk0, h01, ← List.append_assoc s7Chunk3, h34]
  simp [s7Chunk2, s7Chunk5, s7Chunk6, sec7Mods, sec7CoreMods, ds9CoreMods,
    linkNames, linkProcs, List.map_append, List.append_assoc]

private theorem sec7Idx_eq_fast : sec7Idx = fastSec7Idx := by
  funext s
  change (linkNames sec7Mods).idxOf s = fastSec7Idx s
  rw [sec7Names_eq_chunks]
  simp only [list_idxOf_append_eq, fastSec7Idx]
  have h0 : s7Chunk0.length = 31 := rfl
  have h1 : s7Chunk1.length = 31 := rfl
  have h2 : s7Chunk2.length = 6 := rfl
  have h3 : s7Chunk3.length = 31 := rfl
  have h4 : s7Chunk4.length = 30 := rfl
  have h5 : s7Chunk5.length = 25 := rfl
  simp only [h0, h1, h2, h3, h4, h5]
  split_ifs <;> omega

private theorem checkProcsInRange_sec7Top :
    checkProcsInRange sec7Idx (linkProcs sec7Mods).length 0
      (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod]) = true := by
  have hlen : (linkProcs sec7Mods).length = 172 := rfl
  rw [hlen, sec7Idx_eq_fast]
  have h0 : checkProcsInRange fastSec7Idx 172 0 (sec7ProgMod.procs.take 21) = true := by decide
  have h1 : checkProcsInRange fastSec7Idx 172 21 ((sec7ProgMod.procs.drop 21).take 21) = true := by decide
  have h2 : checkProcsInRange fastSec7Idx 172 42 (sec7ProgMod.procs.drop 42) = true := by decide
  have h3 : checkProcsInRange fastSec7Idx 172 62 fanProgUMod.procs = true := by decide
  have h4 : checkProcsInRange fastSec7Idx 172 66 fanCommonMod.procs = true := by decide
  have hsplit : sec7ProgMod.procs =
      sec7ProgMod.procs.take 21 ++ ((sec7ProgMod.procs.drop 21).take 21 ++ sec7ProgMod.procs.drop 42) := by
    have hA := List.take_append_drop 21 (sec7ProgMod.procs.drop 21)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 21 sec7ProgMod.procs
    rw [← hA] at hB; exact hB.symm
  have hlen0 : (sec7ProgMod.procs.take 21).length = 21 := rfl
  have hlen1 : ((sec7ProgMod.procs.drop 21).take 21).length = 21 := rfl
  have hlenS7 : sec7ProgMod.procs.length = 62 := rfl
  have hlenFU : fanProgUMod.procs.length = 4 := rfl
  have hs7 : checkProcsInRange fastSec7Idx 172 0 sec7ProgMod.procs = true := by
    rw [hsplit]
    exact checkProcsInRange_append h0
      (by rw [Nat.zero_add, hlen0]; exact checkProcsInRange_append h1 (by rw [hlen1]; exact h2))
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsInRange_append hs7
    (by rw [Nat.zero_add, hlenS7]; exact checkProcsInRange_append h3 (by rw [hlenFU]; exact h4))

private theorem checkProcsInRange_sec7DS9 :
    checkProcsInRange sec7Idx 172 68 (linkProcs ds9Mods) = true := by
  rw [sec7Idx_eq_fast]
  have h0 : checkProcsInRange fastSec7Idx 172 68 (ds9DetMod.procs.take 20) = true := by decide
  have h1 : checkProcsInRange fastSec7Idx 172 88 ((ds9DetMod.procs.drop 20).take 20) = true := by decide
  have h2 : checkProcsInRange fastSec7Idx 172 108 (ds9DetMod.procs.drop 40) = true := by decide
  have h3 : checkProcsInRange fastSec7Idx 172 129
      (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod]) = true := by decide
  have h4 : checkProcsInRange fastSec7Idx 172 154
      (linkProcs [colorCountMod, ds9RandLeafMod, rdictStubMod]) = true := by decide
  have hdet_split : ds9DetMod.procs =
      ds9DetMod.procs.take 20 ++ ((ds9DetMod.procs.drop 20).take 20 ++ ds9DetMod.procs.drop 40) := by
    have hA := List.take_append_drop 20 (ds9DetMod.procs.drop 20)
    rw [List.drop_drop] at hA
    have hB := List.take_append_drop 20 ds9DetMod.procs
    rw [← hA] at hB; exact hB.symm
  have hd0 : (ds9DetMod.procs.take 20).length = 20 := rfl
  have hd1 : ((ds9DetMod.procs.drop 20).take 20).length = 20 := rfl
  have hdAll : ds9DetMod.procs.length = 61 := rfl
  have hdMid : (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod]).length = 25 := rfl
  have hdet : checkProcsInRange fastSec7Idx 172 68 ds9DetMod.procs = true := by
    rw [hdet_split]
    exact checkProcsInRange_append h0
      (by rw [hd0]; exact checkProcsInRange_append h1 (by rw [hd1]; exact h2))
  have hds9_eq : linkProcs ds9Mods =
      ds9DetMod.procs ++ (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod] ++
        linkProcs [colorCountMod, ds9RandLeafMod, rdictStubMod]) := by
    simp [ds9Mods, ds9CoreMods, linkProcs, List.append_assoc]
  rw [hds9_eq]
  exact checkProcsInRange_append hdet
    (by rw [hdAll]; exact checkProcsInRange_append h3 (by rw [hdMid]; exact h4))

/-- Every procedure in `sec7Prog` (`link sec7Mods`) calls only valid indices `j` strictly above
its own index `i` and within `sec7Prog.procs.length`, confirming that every external callee name
in `sec7ProgMod` resolves to an existing procedure in `[fanProgUMod, fanCommonMod] ++ ds9Mods`. -/
theorem sec7Prog_callsValid :
    ∀ i s, sec7Prog.procs[i]? = some s → ∀ j, s.Calls j → i < j ∧ j < sec7Prog.procs.length := by
  have hall : checkProcsInRange sec7Idx (linkProcs sec7Mods).length 0 (linkProcs sec7Mods) = true := by
    have hsplit : linkProcs sec7Mods =
        linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod] ++ linkProcs ds9Mods := by
      simp [sec7Mods, sec7CoreMods, ds9Mods, linkProcs_append]
    have hlen : (linkProcs sec7Mods).length = 172 := rfl
    have htop : (linkProcs [sec7ProgMod, fanProgUMod, fanCommonMod]).length = 68 := rfl
    rw [hlen, hsplit]
    refine checkProcsInRange_append (by rw [← hlen]; exact checkProcsInRange_sec7Top) ?_
    rw [Nat.zero_add, htop]
    exact checkProcsInRange_sec7DS9
  intro i s hs j hj
  have hi : i < (linkProcs sec7Mods).length := by
    by_contra hge
    have : sec7Prog.procs[i]? = none := by
      rw [List.getElem?_eq_none]; simp [sec7Prog, link]; omega
    rw [this] at hs; cases hs
  have hget : sec7Prog.procs[i]? = some ((linkProcs sec7Mods)[i].2 sec7Idx) := by
    simp [sec7Prog, link, sec7Idx, hi]
  rw [hget, Option.some.injEq] at hs; subst hs
  simpa [sec7Prog, link] using checkProcsInRange_sound hall i hi j hj

/-- The full standalone linked Section 7 program `sec7Prog` is natively non-recursive
(`Program.IsNonRecursive`). -/
theorem sec7Prog_isNonRecursive : sec7Prog.IsNonRecursive :=
  fun i s hs j hj => (sec7Prog_callsValid i s hs j hj).1

/-! #### Call-target validation when linked with all six fan modules (`fanProgAllMods ++ ds9Mods`) -/

private def s7AllChunk2 : List String := linkNames fanProgAllMods

private def fastSec7AllIdx (s : String) : ℕ :=
  let i0 := s7Chunk0.idxOf s
  if i0 < 31 then i0
  else
    let i1 := s7Chunk1.idxOf s
    if i1 < 31 then 31 + i1
    else
      let i2 := s7AllChunk2.idxOf s
      if i2 < 34 then 62 + i2
      else
        let i3 := s7Chunk3.idxOf s
        if i3 < 31 then 96 + i3
        else
          let i4 := s7Chunk4.idxOf s
          if i4 < 30 then 127 + i4
          else
            let i5 := s7Chunk5.idxOf s
            if i5 < 25 then 157 + i5
            else 182 + s7Chunk6.idxOf s

private theorem sec7AllNames_eq_chunks :
    linkNames ([sec7ProgMod] ++ fanProgAllMods ++ ds9Mods) =
      s7Chunk0 ++ (s7Chunk1 ++ (s7AllChunk2 ++ (s7Chunk3 ++ (s7Chunk4 ++ (s7Chunk5 ++ s7Chunk6))))) := by
  have h01 : s7Chunk0 ++ s7Chunk1 = sec7ProgMod.procs.map Prod.fst := List.take_append_drop 31 _
  have h34 : s7Chunk3 ++ s7Chunk4 = ds9DetMod.procs.map Prod.fst := List.take_append_drop 31 _
  rw [← List.append_assoc s7Chunk0, h01, ← List.append_assoc s7Chunk3, h34]
  simp [s7AllChunk2, s7Chunk5, s7Chunk6, ds9Mods, ds9CoreMods, linkNames, linkProcs,
    List.map_append, List.append_assoc]

private theorem sec7AllIdx_eq_fast :
    linkIndex ([sec7ProgMod] ++ fanProgAllMods ++ ds9Mods) = fastSec7AllIdx := by
  funext s
  change (linkNames ([sec7ProgMod] ++ fanProgAllMods ++ ds9Mods)).idxOf s = fastSec7AllIdx s
  rw [sec7AllNames_eq_chunks]
  simp only [list_idxOf_append_eq, fastSec7AllIdx]
  have h0 : s7Chunk0.length = 31 := rfl
  have h1 : s7Chunk1.length = 31 := rfl
  have h2 : s7AllChunk2.length = 34 := rfl
  have h3 : s7Chunk3.length = 31 := rfl
  have h4 : s7Chunk4.length = 30 := rfl
  have h5 : s7Chunk5.length = 25 := rfl
  simp only [h0, h1, h2, h3, h4, h5]
  split_ifs <;> omega

/-- When `sec7ProgMod` is linked in front of `fanProgAllMods ++ ds9Mods`, every procedure `i` in
`sec7ProgMod` calls only valid indices `j` strictly above `i` and within the linked program. -/
theorem sec7ProgMod_fanProgAllMods_ds9Mods_callsValid :
    let ms := [sec7ProgMod] ++ fanProgAllMods ++ ds9Mods
    let p := link ms
    ∀ i s, i < sec7ProgMod.procs.length →
      p.procs[i]? = some s → ∀ j, s.Calls j → i < j ∧ j < p.procs.length := by
  intro ms p i s hi hs j hj
  have hlen : (linkProcs ms).length = 200 := rfl
  have hcheck : checkProcsInRange (linkIndex ms) 200 0 sec7ProgMod.procs = true := by
    change checkProcsInRange (linkIndex ([sec7ProgMod] ++ fanProgAllMods ++ ds9Mods)) 200 0
      sec7ProgMod.procs = true
    rw [sec7AllIdx_eq_fast]
    have h0 : checkProcsInRange fastSec7AllIdx 200 0 (sec7ProgMod.procs.take 21) = true := by decide
    have h1 : checkProcsInRange fastSec7AllIdx 200 21 ((sec7ProgMod.procs.drop 21).take 21) = true := by decide
    have h2 : checkProcsInRange fastSec7AllIdx 200 42 (sec7ProgMod.procs.drop 42) = true := by decide
    have hsplit : sec7ProgMod.procs =
        sec7ProgMod.procs.take 21 ++ ((sec7ProgMod.procs.drop 21).take 21 ++ sec7ProgMod.procs.drop 42) := by
      have hA := List.take_append_drop 21 (sec7ProgMod.procs.drop 21)
      rw [List.drop_drop] at hA
      have hB := List.take_append_drop 21 sec7ProgMod.procs
      rw [← hA] at hB; exact hB.symm
    have hlen0 : (sec7ProgMod.procs.take 21).length = 21 := rfl
    have hlen1 : ((sec7ProgMod.procs.drop 21).take 21).length = 21 := rfl
    rw [hsplit]
    exact checkProcsInRange_append h0
      (by rw [Nat.zero_add, hlen0]; exact checkProcsInRange_append h1 (by rw [hlen1]; exact h2))
  have hi_all : i < (linkProcs ms).length := by
    have h62 : sec7ProgMod.procs.length = 62 := rfl
    omega
  have hget : p.procs[i]? = some (sec7ProgMod.procs[i].2 (linkIndex ms)) := by
    simp only [p, link, List.getElem?_map, List.getElem?_eq_getElem hi_all,
      Option.map_some, Option.some.injEq]
    have hms : linkProcs ms = sec7ProgMod.procs ++ linkProcs (fanProgAllMods ++ ds9Mods) := by
      simp [ms, linkProcs_append, linkProcs_cons]
    simp [hms, List.getElem_append_left hi]
  rw [hget, Option.some.injEq] at hs; subst hs
  have hres := checkProcsInRange_sound hcheck i hi j hj
  simpa [p, link, hlen] using hres

end Vizing.Sec7Prog
