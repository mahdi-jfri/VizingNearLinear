module

public import WordRAM.Module
public import Vizing.ColorUFans.PrimeStep
public import Vizing.DS9.Bundle
public import Vizing.Sec8Prog.PrimeUFansProg
public import Vizing.Sec8Prog.ColorUFansProg
public import Vizing.Sec8Prog.ExtendAdapter

/-!
# Section 8 (`Color-U-Fans`): bundled non-recursive module and Lemma 10.1 placement theorems

Bundles all 28 Section 8 WordRAM procedures (`Vizing/Sec8Prog/`) in strict caller-before-callee
non-recursive order on top of `Vizing.DS9.ds9CoreMods` and `nextPow2Mask`:

* `sec8Mod : Module String` — all 28 procedures of `Color-U-Fans` (Algorithm 6), `Prime-U-Fans`
  (Algorithm 7), `Activate-U-Fans` (Algorithm 8), `colorUFansExtendAdapter`, scratch init/clear,
  and `Φ` helpers.
* `sec8Pow2LeafMod : Module String` — pure leaf module for `nextPow2Mask`.
* `sec8CoreMods` (for callers linking `sec8Mod` alongside `ds9CoreMods` and `Vizing/DictWrap/`)
  and `sec8Mods` / `sec8Prog` (standalone linked program with `rdictStubMod` for the 5 oracle slots).
* `sec8Mods_nodup`, `sec8CoreMods_nodup`, and `sec8Prog_isNonRecursive` — distinct procedure names
  and native non-recursion (`Program.IsNonRecursive`, proved directly without `derec`).
* `Sec8Placed`, `sec8Prog_placed`, `Sec8Specs`, `sec8_placed_primeUFans_omeetsBinom`,
  `sec8_placed_activateUFans_omeets`, `sec8_placed_colorUFans_lemma_10_1_tail`,
  `sec8_placed_specs`, and `sec8Prog_specs`: discharges every callee from `DS9Placed` +
  `sec8Mod.Placed` with concrete deletion cost `cDel = 1350` (`Vizing.DS9.uDeleteById_omeets`) and
  exposes **Lemma 10.1 (`logn.tex:29-55`)** as `OMeetsTail` under
  `rdictOracle w (rdictProcsOfIdx idx) isPriv` for every `isPriv : ℕ → Bool`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.EdgeGraph Vizing.DS9

namespace Vizing.Sec8Prog

/-! ### 1. Module definitions (strict caller-before-callee order) -/

/-- All 28 Section 8 WordRAM procedures in strict caller-before-callee order. Every procedure name
is unique and disjoint from `ds9CoreMods`, `sec8Pow2LeafMod`, and `rdictStubMod`. -/
def sec8Mod : Module String := ⟨[
  ("colorUFansExtend", fun idx =>
    colorUFansExtendAdapter (idx "colorUFans")),
  ("colorUFans", fun idx =>
    colorUFansProg (idx "sec8ScratchInit") (idx "sec8ScratchClear") (idx "uFanCount")
      (idx "nextPow2Mask") (idx "colLeast") (idx "primeUFans") (idx "activateUFans")),
  ("activateUFans", fun idx =>
    activateUFansProg (idx "phiSize") (idx "phiGetFirst") (idx "activateStep")),
  ("activateStep", fun idx =>
    activateStepProg (idx "uReadComp") (idx "phiRemove") (idx "uDeleteById") (idx "altPathEnd")
      (idx "altPathFlipU") (idx "uColSet") (idx "activateDeleteDamaged") (idx "activateRemoveZ")),
  ("activateDeleteDamaged", fun idx =>
    activateDeleteDamaged (idx "uFindComponent") (idx "phiLookupVert") (idx "uReadComp")
      (idx "phiRemove") (idx "uDeleteById")),
  ("activateRemoveZ", fun idx =>
    activateRemoveZ (idx "phiLookupVert") (idx "uReadComp") (idx "phiRemove")),
  ("primeUFans", fun idx =>
    primeUFansProg (idx "uFanCount") (idx "randBelowMask") (idx "primeIterStep")),
  ("primeIterStep", fun idx =>
    primeIterStep (idx "uFanGet") (idx "primeStep")),
  ("primeStep", fun idx =>
    primeStepProg (idx "uReadComp") (idx "primeStepCore")),
  ("primeStepCore", fun idx =>
    primeStepCore (idx "primeTraversePaths") (idx "phiCheckTouched")
      (idx "primeFlipPaths") (idx "primeCleanAndInsert")),
  ("primeCleanAndInsert", fun idx =>
    primeCleanAndInsert (idx "uDeleteById") (idx "primeDeleteQuery") (idx "primeDeleteEnd")
      (idx "uInsertFanCommit") (idx "phiInsert")),
  ("primeDeleteEnd", fun idx =>
    primeDeleteEnd (idx "primeDeleteQuery")),
  ("primeDeleteQuery", fun idx =>
    primeDeleteQuery (idx "uFindComponent") (idx "uDeleteById")),
  ("primeFlipPaths", fun idx =>
    primeFlipPaths (idx "primeFlipOne")),
  ("primeFlipOne", fun idx =>
    primeFlipOne (idx "altPathFlipBufU")),
  ("primeTraversePaths", fun idx =>
    primeTraversePaths (idx "primeTraverseOne")),
  ("primeTraverseOne", fun idx =>
    primeTraverseOne (idx "altPathTraverse")),
  ("altPathEnd", fun idx =>
    altPathEnd (idx "colEdgeOfColor") (idx "colOtherEnd")),
  ("sec8ScratchInit", fun idx =>
    sec8ScratchInit (idx "idxSetInit")),
  ("sec8ScratchClear", fun idx =>
    sec8ScratchClear (idx "idxSetClear") (idx "sec8ZeroArray")),
  ("sec8ZeroArray", fun _ => zeroArray),
  ("uFanGet", fun idx => uFanGet (idx "idxSetGet")),
  ("phiSize", fun idx => phiSize (idx "idxSetSize")),
  ("phiGetFirst", fun idx => phiGetFirst (idx "idxSetGet")),
  ("phiInsert", fun idx => phiInsert (idx "idxSetInsert")),
  ("phiRemove", fun idx => phiRemove (idx "idxSetDelete")),
  ("phiCheckTouched", fun _ => phiCheckTouched),
  ("phiLookupVert", fun _ => phiLookupVert)
]⟩

/-- Pure leaf module providing `nextPow2Mask` for `colorUFans`. -/
def sec8Pow2LeafMod : Module String := ⟨[
  ("nextPow2Mask", fun _ => nextPow2Mask)
]⟩

/-- Core Section 8 module list (`sec8Mod` + `ds9CoreMods` + `sec8Pow2LeafMod`, without the 5
dictionary slots so callers can append either `rdictStubMod` or the real dictionary module). -/
def sec8CoreMods : List (Module String) :=
  [sec8Mod] ++ ds9CoreMods ++ [sec8Pow2LeafMod]

/-- Complete standalone Section 8 module list with oracle-intercepted dictionary slots at the end. -/
def sec8Mods : List (Module String) :=
  sec8CoreMods ++ [rdictStubMod]

/-- Standalone linked Section 8 program. -/
def sec8Prog : Program := link sec8Mods

/-- Procedure-name index table for `sec8Prog`. -/
def sec8Idx : String → ℕ := linkIndex sec8Mods

/-! ### 2. Distinct names and native non-recursion (`Program.IsNonRecursive`) -/

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

theorem sec8Mod_names_nodup : sec8Mod.names.Nodup :=
  nodup_of_check (by decide)

theorem sec8CoreMods_nodup : (linkNames sec8CoreMods).Nodup :=
  nodup_of_check (by decide)

theorem sec8Mods_nodup : (linkNames sec8Mods).Nodup := by
  rw [sec8Mods, linkNames_append, List.nodup_append]
  refine ⟨sec8CoreMods_nodup, nodup_of_check (by decide), ?_⟩
  intro x hx y hy hxy
  subst hxy
  have h1 : ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"].all
      (fun s => decide (s ∉ linkNames sec8CoreMods)) = true := by decide
  have hy' : x ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] := by
    simpa [linkNames, linkProcs, rdictStubMod] using hy
  exact of_decide_eq_true (List.all_eq_true.mp h1 x hy') hx

private def stmtCallsAbove (i : ℕ) : Stmt → Bool
  | .nop | .assign _ _ | .store _ _ | .rand _ | .ret _ => true
  | .call _ f _ => decide (i < f)
  | .seq s₁ s₂ => stmtCallsAbove i s₁ && stmtCallsAbove i s₂
  | .cond _ s₁ s₂ => stmtCallsAbove i s₁ && stmtCallsAbove i s₂
  | .loop _ s => stmtCallsAbove i s

private theorem stmtCallsAbove_sound {i : ℕ} {s : Stmt} (h : stmtCallsAbove i s = true) :
    ∀ j, s.Calls j → i < j := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => intro j hj; cases hj
  | call _ f _ =>
    intro j hj
    simp only [Stmt.Calls] at hj; subst hj
    simpa [stmtCallsAbove] using h
  | seq s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAbove, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp only [stmtCallsAbove, Bool.and_eq_true] at h
    intro j hj; rcases hj with h1 | h2
    · exact ih₁ h.1 j h1
    · exact ih₂ h.2 j h2
  | loop _ s ih =>
    intro j hj; exact ih h j hj

private theorem stmtCallsAbove_of_noCalls {i : ℕ} {s : Stmt} (h : ∀ j, ¬ s.Calls j) :
    stmtCallsAbove i s = true := by
  induction s with
  | nop | assign _ _ | store _ _ | rand _ | ret _ => rfl
  | call _ f _ => exact absurd rfl (h f)
  | seq s₁ s₂ ih₁ ih₂ =>
    simp [stmtCallsAbove, ih₁ (fun j hj => h j (Or.inl hj)), ih₂ (fun j hj => h j (Or.inr hj))]
  | cond _ s₁ s₂ ih₁ ih₂ =>
    simp [stmtCallsAbove, ih₁ (fun j hj => h j (Or.inl hj)), ih₂ (fun j hj => h j (Or.inr hj))]
  | loop _ s ih => exact ih (fun j hj => h j hj)

private def checkProcsAbove (idx : String → ℕ) : ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest => stmtCallsAbove i (b idx) && checkProcsAbove idx (i + 1) rest

private theorem checkProcsAbove_sound {idx : String → ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsAbove idx off ps = true →
      ∀ k (hk : k < ps.length) j, (ps[k].2 idx).Calls j → off + k < j
  | _, [], _, k, hk, _, _ => absurd hk (Nat.not_lt_zero k)
  | off, (_, b) :: rest, h, 0, _, j, hj => by
    simp only [checkProcsAbove, Bool.and_eq_true] at h
    simpa using stmtCallsAbove_sound h.1 j hj
  | off, (_, _) :: rest, h, k + 1, hk, j, hj => by
    simp only [checkProcsAbove, Bool.and_eq_true] at h
    have ih := checkProcsAbove_sound h.2 k (by simpa using hk) j (by simpa using hj)
    omega

private theorem checkProcsAbove_append {idx : String → ℕ} {off : ℕ}
    {ps₁ ps₂ : List (String × Body String)}
    (h1 : checkProcsAbove idx off ps₁ = true)
    (h2 : checkProcsAbove idx (off + ps₁.length) ps₂ = true) :
    checkProcsAbove idx off (ps₁ ++ ps₂) = true := by
  induction ps₁ generalizing off with
  | nil => simpa using h2
  | cons q rest ih =>
    rcases q with ⟨nm, b⟩
    simp only [List.cons_append, checkProcsAbove, Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ih h1.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using h2)⟩

private theorem linkIndex_ne_of_ne {ms : List (Module String)}
    {a b : String} (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  have ha' : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
    List.getElem_idxOf _
  have hb' : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_of_mem hb) = b :=
    List.getElem_idxOf _
  have heq' : (linkNames ms).idxOf a = (linkNames ms).idxOf b := heq
  exact hne (ha'.symm.trans (by simp only [heq']; exact hb'))

private def sec8Names0 : List String :=
  ["colorUFansExtend",
   "colorUFans", "activateUFans", "activateStep", "activateDeleteDamaged", "activateRemoveZ",
   "primeUFans", "primeIterStep", "primeStep", "primeStepCore", "primeCleanAndInsert",
   "primeDeleteEnd", "primeDeleteQuery", "primeFlipPaths", "primeFlipOne",
   "primeTraversePaths", "primeTraverseOne", "altPathEnd", "sec8ScratchInit",
   "sec8ScratchClear", "sec8ZeroArray", "uFanGet", "phiSize", "phiGetFirst",
   "phiInsert", "phiRemove", "phiCheckTouched", "phiLookupVert",
   "ds9Init", "ds9Clear", "altPathFlipU", "altPathFlipBufU", "altPathFlipBufULoops",
   "uInsertEdge"]

private def sec8Names1 : List String :=
  ["uInsertFan", "uDeleteEdge", "uDeleteFan", "uMultiMissingColors",
   "uColSet", "uSyncCbar", "uSyncCbarOne", "uInsertEdgeCommit", "uInsertFanCommit",
   "uDeleteById", "uRestoreCbarOne", "colMissMem", "uCopyFirstCbar", "uMultiScanLow",
   "uInit", "uClear", "uFindComponent", "uMissingColor", "uFanCount", "uEdgesOfColorCopy",
   "altPathFlip", "altPathFlipBuf", "altPathTraverse",
   "colInit", "colClear", "colSet", "colInitEdges", "colInitColors", "colInitDict",
   "colInitVSet", "colUncolorEdge", "colColorEdge", "colEdgeOfColor"]

private def sec8Names2 : List String :=
  ["colMissing", "colLeast", "colClassCopy",
   "parLookup", "parInsert", "parDelete",
   "colGet", "colOtherEnd", "colFirstEnd", "colDeg", "colDictH", "colCheckEnds",
   "colAddVert", "colClearDeg", "uReadComp", "uReadOwner", "uSlotMatchEdge",
   "uSlotMatchFan", "uWriteCompRec", "uAllocIdRaw", "uPushFreeId", "vsetsCopyFirst",
   "uSampleFan",
   "ds9ArrZero", "ds9DllPrepend", "ds9DllUnlink", "ds9DllCopy",
   "vsetsInit", "vsetsTouch", "vsetsInsert", "vsetsDelete", "vsetsMem", "vsetsSize"]

private def sec8Names3 : List String :=
  ["vsetsAny", "vsetsFillAll", "vsetsClear",
   "idxSetInit", "idxSetNew", "idxSetSize", "idxSetCap", "idxSetGet", "idxSetMem",
   "idxSetInsert", "idxSetDelete", "idxSetCopy", "idxSetFillAll", "idxSetClear",
   "colorCountGet", "colorCountMin", "colorCountLeast", "colorCountInc", "colorCountDec",
   "colorCountInitZero", "colorCountClear", "colorCountInit",
   "ccInitFreq", "ccInitSuffix", "ccInitPlace", "ccInitShift",
   "randBelowMask", "nextPow2Mask",
   "rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"]

/-- Shallow (depth ≤ 34) lookup equivalent to `sec8Idx`, avoiding kernel `maxRecDepth` during
`decide` checks of `sec8Prog_isNonRecursive`. -/
private def fastSec8Idx (s : String) : ℕ :=
  let i0 := sec8Names0.idxOf s
  if i0 < 34 then i0
  else
    let i1 := sec8Names1.idxOf s
    if i1 < 33 then 34 + i1
    else
      let i2 := sec8Names2.idxOf s
      if i2 < 33 then 67 + i2
      else 100 + sec8Names3.idxOf s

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

private theorem sec8Names_eq_chunks :
    linkNames sec8Mods = sec8Names0 ++ (sec8Names1 ++ (sec8Names2 ++ sec8Names3)) := by decide

private theorem sec8Idx_eq_fast : sec8Idx = fastSec8Idx := by
  funext s
  change (linkNames sec8Mods).idxOf s = fastSec8Idx s
  rw [sec8Names_eq_chunks]
  simp only [list_idxOf_append_eq, fastSec8Idx]
  have h0 : sec8Names0.length = 34 := rfl
  have h1 : sec8Names1.length = 33 := rfl
  have h2 : sec8Names2.length = 33 := rfl
  simp only [h0, h1, h2]
  split_ifs <;> omega

private theorem checkProcsAbove_sec8Mod :
    checkProcsAbove sec8Idx 0 sec8Mod.procs = true := by
  rw [sec8Idx_eq_fast]
  have h1 : checkProcsAbove fastSec8Idx 0 (sec8Mod.procs.take 9) = true := by decide
  have h2 : checkProcsAbove fastSec8Idx 9 ((sec8Mod.procs.drop 9).take 9) = true := by decide
  have h3 : checkProcsAbove fastSec8Idx 18 (sec8Mod.procs.drop 18) = true := by decide
  have h23 : checkProcsAbove fastSec8Idx 9 (sec8Mod.procs.drop 9) = true := by
    rw [← List.take_append_drop 9 (sec8Mod.procs.drop 9)]
    refine checkProcsAbove_append h2 ?_
    simpa [List.drop_drop, sec8Mod] using h3
  rw [← List.take_append_drop 9 sec8Mod.procs]
  refine checkProcsAbove_append h1 ?_
  simpa [sec8Mod] using h23

private theorem checkProcsAbove_sec8Ds9Det :
    checkProcsAbove sec8Idx 28 ds9DetMod.procs = true := by
  rw [sec8Idx_eq_fast]
  have h1 : checkProcsAbove fastSec8Idx 28 (ds9DetMod.procs.take 15) = true := by decide
  have h2 : checkProcsAbove fastSec8Idx 43 ((ds9DetMod.procs.drop 15).take 15) = true := by decide
  have h3 : checkProcsAbove fastSec8Idx 58 ((ds9DetMod.procs.drop 30).take 15) = true := by decide
  have h4 : checkProcsAbove fastSec8Idx 73 (ds9DetMod.procs.drop 45) = true := by decide
  have h34 : checkProcsAbove fastSec8Idx 58 (ds9DetMod.procs.drop 30) = true := by
    rw [← List.take_append_drop 15 (ds9DetMod.procs.drop 30)]
    refine checkProcsAbove_append h3 ?_
    simpa [List.drop_drop, ds9DetMod] using h4
  have h234 : checkProcsAbove fastSec8Idx 43 (ds9DetMod.procs.drop 15) = true := by
    rw [← List.take_append_drop 15 (ds9DetMod.procs.drop 15)]
    refine checkProcsAbove_append h2 ?_
    simpa [List.drop_drop, ds9DetMod] using h34
  rw [← List.take_append_drop 15 ds9DetMod.procs]
  refine checkProcsAbove_append h1 ?_
  simpa [ds9DetMod] using h234

private theorem checkProcsAbove_sec8Rest :
    checkProcsAbove sec8Idx 89
      (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod,
        ds9RandLeafMod, sec8Pow2LeafMod, rdictStubMod]) = true := by
  rw [sec8Idx_eq_fast]
  have h1 : checkProcsAbove fastSec8Idx 89 ds9SampleMod.procs = true := by decide
  have h2 : checkProcsAbove fastSec8Idx 90 dllMod.procs = true := by decide
  have h3 : checkProcsAbove fastSec8Idx 94 vsetsMod.procs = true := by decide
  have h4 : checkProcsAbove fastSec8Idx 103 idxSetMod.procs = true := by
    simp only [idxSetMod, checkProcsAbove, Bool.and_eq_true, and_true]
    exact ⟨stmtCallsAbove_of_noCalls (by simp [idxSetInit, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetNew, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetSize, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetCap, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetGet, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetMem, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetInsert, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetDelete, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetCopy, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetFillAll, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [idxSetClear, forRange, forUp, Stmt.Calls])⟩
  have h5 : checkProcsAbove fastSec8Idx 114 colorCountMod.procs = true := by
    simp only [colorCountMod, checkProcsAbove, Bool.and_eq_true, and_true]
    exact ⟨stmtCallsAbove_of_noCalls (by simp [colorCountGet, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountMin, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountLeast, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountInc, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountDec, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountInitZero, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountClear, forRange, forUp, Stmt.Calls]),
      (by decide),
      stmtCallsAbove_of_noCalls (by simp [ccInitFreq, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitSuffix, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitPlace, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitShift, Stmt.Calls])⟩
  have h6 : checkProcsAbove fastSec8Idx 126 ds9RandLeafMod.procs = true := by decide
  have h7 : checkProcsAbove fastSec8Idx 127 sec8Pow2LeafMod.procs = true := by decide
  have h8 : checkProcsAbove fastSec8Idx 128 rdictStubMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsAbove_append h1 (checkProcsAbove_append h2 (checkProcsAbove_append h3
    (checkProcsAbove_append h4 (checkProcsAbove_append h5
      (checkProcsAbove_append h6 (checkProcsAbove_append h7 h8))))))

/-- `sec8Prog` is natively non-recursive (`Program.IsNonRecursive`, without `derec`): every
procedure at index `i` only calls procedures at strictly higher indices `j > i`. -/
theorem sec8Prog_isNonRecursive : sec8Prog.IsNonRecursive := by
  have hall : checkProcsAbove sec8Idx 0 (linkProcs sec8Mods) = true := by
    have hcons : linkProcs sec8Mods = sec8Mod.procs ++ (ds9DetMod.procs ++
        linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod,
          ds9RandLeafMod, sec8Pow2LeafMod, rdictStubMod]) := by
      simp [sec8Mods, sec8CoreMods, ds9CoreMods, linkProcs_cons]
    rw [hcons]
    refine checkProcsAbove_append checkProcsAbove_sec8Mod ?_
    have hlen1 : sec8Mod.procs.length = 28 := rfl
    have hlen2 : ds9DetMod.procs.length = 61 := rfl
    rw [zero_add, hlen1]
    refine checkProcsAbove_append checkProcsAbove_sec8Ds9Det ?_
    rw [hlen2]
    exact checkProcsAbove_sec8Rest
  intro i s hs j hj
  have hi : i < (linkProcs sec8Mods).length := by
    by_contra hge
    have : sec8Prog.procs[i]? = none := List.getElem?_eq_none (by simp [sec8Prog]; omega)
    rw [this] at hs; cases hs
  have hs_eq : ((linkProcs sec8Mods)[i].2 sec8Idx) = s := by
    have : sec8Prog.procs[i]? = some ((linkProcs sec8Mods)[i].2 sec8Idx) := by
      simp [sec8Prog, link, sec8Idx, hi]
    rw [this] at hs
    exact Option.some.inj hs
  rw [← hs_eq] at hj
  simpa using checkProcsAbove_sound hall i hi j hj

/-! ### 3. Placement structure and concrete non-vacuity (`sec8Prog_placed`) -/

/-- Placement contract for any program `p` linking `sec8Mod`, `ds9CoreMods`, and `nextPow2Mask`
with the 5 dictionary oracle slots distinct from all Section 8 / DS9 / `nextPow2Mask` names. -/
structure Sec8Placed (p : Program) (idx : String → ℕ) : Prop where
  sec8 : sec8Mod.Placed p idx
  ds9 : DS9Placed p idx
  pow2 : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask
  notHashSec8 : ∀ name ∈ sec8Mod.names, (rdictProcsOfIdx idx).isHash (idx name) = false
  notHashPow2 : (rdictProcsOfIdx idx).isHash (idx "nextPow2Mask") = false

theorem sec8Prog_placed : Sec8Placed sec8Prog sec8Idx := by
  have hnotHash_core : ∀ name ∈ linkNames sec8CoreMods,
      (rdictProcsOfIdx sec8Idx).isHash (sec8Idx name) = false := by
    intro name hcore
    have hmem_core : name ∈ linkNames sec8Mods := by
      rw [sec8Mods, linkNames_append, List.mem_append]; exact Or.inl hcore
    have hnot_rdict : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        name ≠ r := by
      intro r hr heq; subst heq
      have hnd := sec8Mods_nodup
      rw [sec8Mods, linkNames_append, List.nodup_append] at hnd
      exact hnd.2.2 name hcore name (by simpa [linkNames, linkProcs, rdictStubMod] using hr) rfl
    have hr_mem : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        s ∈ linkNames sec8Mods := by
      intro s hs
      rw [sec8Mods, linkNames_append, List.mem_append]; right
      simpa [linkNames, linkProcs, rdictStubMod] using hs
    have hne : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        sec8Idx name ≠ sec8Idx r :=
      fun r hr => linkIndex_ne_of_ne (ms := sec8Mods) hmem_core (hr_mem r hr) (hnot_rdict r hr)
    rw [RDictProcs.isHash_eq_false_iff]
    dsimp only [rdictProcsOfIdx]
    exact ⟨hne "rdictInit" (by simp), hne "rdictLookup" (by simp),
      hne "rdictInsert" (by simp), hne "rdictDelete" (by simp), hne "rdictClear" (by simp)⟩
  have hmem_rdict : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      s ∈ linkNames sec8Mods := by
    intro s hs
    rw [sec8Mods, linkNames_append, List.mem_append]; right
    simpa [linkNames, linkProcs, rdictStubMod] using hs
  have hne_rdict : ∀ a b, a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      a ≠ b → sec8Idx a ≠ sec8Idx b :=
    fun a b ha hb hab => linkIndex_ne_of_ne (ms := sec8Mods) (hmem_rdict a ha) (hmem_rdict b hb) hab
  have hpow2_placed : sec8Pow2LeafMod.Placed sec8Prog sec8Idx :=
    link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods])
  exact {
    sec8 := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods])
    ds9 := {
      det := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      sample := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      dll := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      vsets := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      idxSet := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      cc := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      randLeaf := link_placed sec8Mods_nodup (by simp [sec8Mods, sec8CoreMods, ds9CoreMods])
      rdictDistinct := by
        dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
        exact ⟨hne_rdict "rdictInit" "rdictLookup" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictInsert" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictInsert" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictInsert" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictInsert" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictDelete" "rdictClear" (by simp) (by simp) (by decide)⟩
      notHash := fun name hmem => hnotHash_core name (by
        rw [sec8CoreMods, linkNames_append, linkNames_append]
        exact List.mem_append_left _ (List.mem_append_right _ hmem))
    }
    pow2 := hpow2_placed "nextPow2Mask" _ (by simp [sec8Pow2LeafMod]; rfl)
    notHashSec8 := fun name hmem => hnotHash_core name (by
      rw [sec8CoreMods, linkNames_append, linkNames_append]
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simpa [linkNames, linkProcs, Module.names] using hmem)
    notHashPow2 := hnotHash_core "nextPow2Mask" (by
      rw [sec8CoreMods, linkNames_append]
      exact List.mem_append_right _ (by simp [linkNames, linkProcs, sec8Pow2LeafMod]))
  }

/-! ### 4. Helper `NoOracle` and leaf/sub-procedure placed specs -/

private theorem Sec8Placed.sec8_both {p : Program} {idx : String → ℕ} (hP : Sec8Placed p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ sec8Mod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨hP.notHashSec8 nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩), hP.sec8 nm b hmem⟩

private theorem Sec8Placed.notHash_ds9Core {p : Program} {idx : String → ℕ} (hP : Sec8Placed p idx)
    (nm : String) (hmem : nm ∈ linkNames ds9CoreMods)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false :=
  hP.ds9.notHash nm hmem

/-- Helper: `NoOracle` for a leaf procedure (`∀ g, ¬ body.DirectCalls g`). -/
private theorem noOracle_leaf {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hno : ∀ g, ¬ body.DirectCalls g) : p.NoOracle O f :=
  noOracle_of_directCalls hO hproc fun g hg => absurd hg (hno g)

/-- Bundle of placed Section 8 leaf/helper specifications (scratch, `Φ` operations, `uFanGet`,
`altPathEnd`, `nextPow2Mask`, `uInsertFanCommit`, and DS9 `NoOracle` lifts). -/
private structure Sec8HelperSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Prop where
  ds9 : DS9Specs w p idx isPriv memSize kMin colorBound keyBound
  uInsertFanCommit : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uInsertFanCommit")
    ((uInsertFanCommitSpec w).withCost fun _ _ => 880)
  colOtherEndO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colOtherEnd")
    (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)
  colLeastO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colLeast")
    (((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75).toOSpec DictState)
  uReadCompO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uReadComp")
    (((uReadCompSpec w).withCost fun _ _ => 95).toOSpec DictState)
  uFanCountO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uFanCount")
    (((uFanCountSpec w).withCost fun _ _ => 30).toOSpec DictState)
  nextPow2MaskO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "nextPow2Mask")
    (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec DictState)
  uFanGetListO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uFanGet")
    (((uFanGetListSpec w).withCost fun _ _ => 35).toOSpec DictState)
  phiSizeO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiSize")
    (((phiSizeSpec w).withCost fun _ _ => 25).toOSpec DictState)
  phiGetFirstO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiGetFirst")
    (((phiGetFirstSpec w).withCost fun _ _ => 30).toOSpec DictState)
  phiInsertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiInsert")
    (((phiInsertSpec w).withCost fun _ _ => 110).toOSpec DictState)
  phiRemoveO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiRemove")
    (((phiRemoveSpec w).withCost fun _ _ => 150).toOSpec DictState)
  phiCheckTouchedO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiCheckTouched")
    (((phiCheckTouchedSpec w).withCost fun _ _ => 80).toOSpec DictState)
  phiLookupVertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "phiLookupVert")
    (((phiLookupVertSpec w).withCost fun _ _ => 20).toOSpec DictState)
  phiRemovePriv : MeetsPriv w p (idx "phiRemove")
    ((phiRemoveSpec w).withCost fun _ _ => 150)
  phiLookupVertPriv : MeetsPriv w p (idx "phiLookupVert")
    ((phiLookupVertSpec w).withCost fun _ _ => 20)
  sec8ScratchInitO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "sec8ScratchInit")
    (((sec8ScratchInitSpec w).withCost fun _ _ => 160).toOSpec DictState)
  sec8ScratchClearO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "sec8ScratchClear")
    (((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650).toOSpec DictState)
  altPathEndO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathEnd")
    ((altPathEndSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b) := x
      135 * (G.maxAltPath cfg.κ χ a b x0).length + 140)
  activateRemoveZO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "activateRemoveZ")
    (((activateRemoveZSpec w).withCost fun _ _ => 360).toOSpec DictState)

private theorem sec8_placed_helpers {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8HelperSpecs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  let O := rdictOracle w dp isPriv
  have hD := ds9_placed_specs hw hP.ds9 isPriv memSize kMin colorBound keyBound
  have hcall_ds9 : ∀ nm, nm ∈ linkNames ds9CoreMods → O.call (idx nm) = none :=
    fun nm hnm => rdictOracle_call_of_not_isHash (hP.notHash_ds9Core nm hnm memSize kMin colorBound keyBound)
  have hcall_s8 : ∀ nm, nm ∈ sec8Mod.names → O.call (idx nm) = none :=
    fun nm hnm => rdictOracle_call_of_not_isHash (hP.notHashSec8 nm hnm)
  -- Leaf `NoOracle` facts for `idxSet*`, `colOtherEnd`, `uReadComp`, `uAllocIdRaw`, `uWriteCompRec`,
  -- `colorCountLeast`, `nextPow2Mask`
  have hno_idxInit : p.NoOracle O (idx "idxSetInit") :=
    noOracle_leaf (hcall_ds9 "idxSetInit" (by decide))
      (hP.ds9.idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetInit, Stmt.DirectCalls] at hg)
  have hno_idxSize : p.NoOracle O (idx "idxSetSize") :=
    noOracle_leaf (hcall_ds9 "idxSetSize" (by decide))
      (hP.ds9.idxSet "idxSetSize" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetSize, Stmt.DirectCalls] at hg)
  have hno_idxGet : p.NoOracle O (idx "idxSetGet") :=
    noOracle_leaf (hcall_ds9 "idxSetGet" (by decide))
      (hP.ds9.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetGet, Stmt.DirectCalls] at hg)
  have hno_idxIns : p.NoOracle O (idx "idxSetInsert") :=
    noOracle_leaf (hcall_ds9 "idxSetInsert" (by decide))
      (hP.ds9.idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetInsert, Stmt.DirectCalls] at hg)
  have hno_idxDel : p.NoOracle O (idx "idxSetDelete") :=
    noOracle_leaf (hcall_ds9 "idxSetDelete" (by decide))
      (hP.ds9.idxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetDelete, Stmt.DirectCalls] at hg)
  have hno_idxClear : p.NoOracle O (idx "idxSetClear") :=
    noOracle_leaf (hcall_ds9 "idxSetClear" (by decide))
      (hP.ds9.idxSet "idxSetClear" _ (by simp [idxSetMod]; rfl))
      (fun g hg => by simp [idxSetClear, forRange, forUp, Stmt.DirectCalls] at hg)
  have hno_vDel : p.NoOracle O (idx "vsetsDelete") :=
    noOracle_of_directCalls (hcall_ds9 "vsetsDelete" (by decide))
      (hP.ds9.vsets "vsetsDelete" _ (by simp [vsetsMod]; rfl))
      (fun g hg => by simp only [vsetsDelete, Stmt.DirectCalls, or_false, false_or] at hg; subst hg; exact hno_idxDel)
  have hno_colOther : p.NoOracle O (idx "colOtherEnd") :=
    noOracle_leaf (hcall_ds9 "colOtherEnd" (by decide))
      (hP.ds9.det "colOtherEnd" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by simp [colOtherEnd, Stmt.DirectCalls] at hg)
  have hno_ccLeast : p.NoOracle O (idx "colorCountLeast") :=
    noOracle_leaf (hcall_ds9 "colorCountLeast" (by decide))
      (hP.ds9.cc "colorCountLeast" _ (by simp [colorCountMod]; rfl))
      (fun g hg => by simp [colorCountLeast, forRange, forUp, Stmt.DirectCalls] at hg)
  have hno_colLeast : p.NoOracle O (idx "colLeast") :=
    noOracle_of_directCalls (hcall_ds9 "colLeast" (by decide))
      (hP.ds9.det "colLeast" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by
        simp only [colLeast, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hg
        subst hg; exact hno_ccLeast)
  have hno_uRead : p.NoOracle O (idx "uReadComp") :=
    noOracle_leaf (hcall_ds9 "uReadComp" (by decide))
      (hP.ds9.det "uReadComp" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by simp [uReadComp, Stmt.DirectCalls] at hg)
  have hno_uFanCnt : p.NoOracle O (idx "uFanCount") :=
    noOracle_of_directCalls (hcall_ds9 "uFanCount" (by decide))
      (hP.ds9.det "uFanCount" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by simp only [uFanCount, Stmt.DirectCalls, or_false, false_or] at hg; subst hg; exact hno_idxSize)
  have hno_uAlloc : p.NoOracle O (idx "uAllocIdRaw") :=
    noOracle_leaf (hcall_ds9 "uAllocIdRaw" (by decide))
      (hP.ds9.det "uAllocIdRaw" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by simp [uAllocIdRaw, Stmt.DirectCalls] at hg)
  have hno_uWrite : p.NoOracle O (idx "uWriteCompRec") :=
    noOracle_leaf (hcall_ds9 "uWriteCompRec" (by decide))
      (hP.ds9.det "uWriteCompRec" _ (by simp [ds9DetMod]; rfl))
      (fun g hg => by simp [uWriteCompRec, Stmt.DirectCalls] at hg)
  have hno_pow2 : p.NoOracle O (idx "nextPow2Mask") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hP.notHashPow2) hP.pow2
      (fun g hg => by simp [nextPow2Mask, Stmt.DirectCalls] at hg)
  -- `uInsertFanCommit`
  have hIdxInit := idxSetInit_meetsPriv (w := w) (hP.ds9.idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl))
  have hIdxSize := idxSetSize_meetsPriv (w := w) (hP.ds9.idxSet "idxSetSize" _ (by simp [idxSetMod]; rfl))
  have hIdxGet := idxSetGet_meetsPriv (w := w) (hP.ds9.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
  have hIdxIns := idxSetInsert_meetsPriv (w := w) (hP.ds9.idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl))
  have hIdxDel := idxSetDelete_meetsPriv (w := w) (hP.ds9.idxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl))
  have hIdxClear := idxSetClear_meetsPriv (w := w) (hP.ds9.idxSet "idxSetClear" _ (by simp [idxSetMod]; rfl))
  have hVDel := vsetsDelete_meetsPriv (hP.ds9.vsets "vsetsDelete" _ (by simp [vsetsMod]; rfl)) hIdxDel
  have hUAlloc := uAllocIdRaw_meetsPriv (w := w) (by omega) (hP.ds9.det "uAllocIdRaw" _ (by simp [ds9DetMod]; rfl))
  have hUWrite := uWriteCompRec_meetsPriv (w := w) (by omega) (hP.ds9.det "uWriteCompRec" _ (by simp [ds9DetMod]; rfl))
  have hUInsCommit := uInsertFanCommit_omeets (w := w) (dp := dp) hP.ds9.rdictDistinct (by omega)
    (hP.notHash_ds9Core "uInsertFanCommit" (by decide) memSize kMin colorBound keyBound)
    (hP.ds9.det "uInsertFanCommit" _ (by simp [ds9DetMod]; rfl)) isPriv
    (hUAlloc.toOracle hno_uAlloc) (hUWrite.toOracle hno_uWrite)
    (hIdxIns.toOracle hno_idxIns) (hVDel.toOracle hno_vDel)
  -- Section 8 pure helpers (`MeetsPriv` + `NoOracle` → `OMeets`)
  have hZero := zeroArray_meetsPriv (w := w) (by omega)
    (hP.sec8 "sec8ZeroArray" _ (by simp [sec8Mod]; rfl))
  have hno_zero : p.NoOracle O (idx "sec8ZeroArray") :=
    noOracle_leaf (hcall_s8 "sec8ZeroArray" (by decide))
      (hP.sec8 "sec8ZeroArray" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp [zeroArray, forRange, forUp, Stmt.DirectCalls] at hg)
  have hIdxGetList := idxSetGet_meetsListPriv (w := w) (hP.ds9.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
  have hUFanGet := uFanGet_meetsListPriv (hP.sec8 "uFanGet" _ (by simp [sec8Mod]; rfl)) hIdxGetList
  have hno_uFanGet : p.NoOracle O (idx "uFanGet") :=
    noOracle_of_directCalls (hcall_s8 "uFanGet" (by decide))
      (hP.sec8 "uFanGet" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [uFanGet, Stmt.DirectCalls, or_false, false_or] at hg; subst hg; exact hno_idxGet)
  have hPhiSize := phiSize_meetsPriv (hP.sec8 "phiSize" _ (by simp [sec8Mod]; rfl)) hIdxSize
  have hno_phiSize : p.NoOracle O (idx "phiSize") :=
    noOracle_of_directCalls (hcall_s8 "phiSize" (by decide))
      (hP.sec8 "phiSize" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [phiSize, Stmt.DirectCalls, or_false] at hg; subst hg; exact hno_idxSize)
  have hPhiFirst := phiGetFirst_meetsPriv (hP.sec8 "phiGetFirst" _ (by simp [sec8Mod]; rfl)) hIdxGet
  have hno_phiFirst : p.NoOracle O (idx "phiGetFirst") :=
    noOracle_of_directCalls (hcall_s8 "phiGetFirst" (by decide))
      (hP.sec8 "phiGetFirst" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [phiGetFirst, Stmt.DirectCalls, or_false] at hg; subst hg; exact hno_idxGet)
  have hPhiIns := phiInsert_meetsPriv (hP.sec8 "phiInsert" _ (by simp [sec8Mod]; rfl)) hIdxIns
  have hno_phiIns : p.NoOracle O (idx "phiInsert") :=
    noOracle_of_directCalls (hcall_s8 "phiInsert" (by decide))
      (hP.sec8 "phiInsert" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [phiInsert, Stmt.DirectCalls, or_false] at hg; subst hg; exact hno_idxIns)
  have hPhiRem := phiRemove_meetsPriv (hP.sec8 "phiRemove" _ (by simp [sec8Mod]; rfl)) hIdxDel
  have hno_phiRem : p.NoOracle O (idx "phiRemove") :=
    noOracle_of_directCalls (hcall_s8 "phiRemove" (by decide))
      (hP.sec8 "phiRemove" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [phiRemove, Stmt.DirectCalls, or_false] at hg; subst hg; exact hno_idxDel)
  have hPhiChk := phiCheckTouched_meetsPriv (w := w) (hP.sec8 "phiCheckTouched" _ (by simp [sec8Mod]; rfl))
  have hno_phiChk : p.NoOracle O (idx "phiCheckTouched") :=
    noOracle_leaf (hcall_s8 "phiCheckTouched" (by decide))
      (hP.sec8 "phiCheckTouched" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp [phiCheckTouched, Stmt.DirectCalls] at hg)
  have hPhiLk := phiLookupVert_meetsPriv (w := w) (hP.sec8 "phiLookupVert" _ (by simp [sec8Mod]; rfl))
  have hno_phiLk : p.NoOracle O (idx "phiLookupVert") :=
    noOracle_leaf (hcall_s8 "phiLookupVert" (by decide))
      (hP.sec8 "phiLookupVert" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp [phiLookupVert, Stmt.DirectCalls] at hg)
  have hScrInit := sec8ScratchInit_meetsPriv (hP.sec8 "sec8ScratchInit" _ (by simp [sec8Mod]; rfl)) hIdxInit
  have hno_scrInit : p.NoOracle O (idx "sec8ScratchInit") :=
    noOracle_of_directCalls (hcall_s8 "sec8ScratchInit" (by decide))
      (hP.sec8 "sec8ScratchInit" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by simp only [sec8ScratchInit, Stmt.DirectCalls, or_false, false_or] at hg; subst hg; exact hno_idxInit)
  have hScrClear := sec8ScratchClear_meetsPriv (hP.sec8 "sec8ScratchClear" _ (by simp [sec8Mod]; rfl)) hIdxClear hZero
  have hno_scrClear : p.NoOracle O (idx "sec8ScratchClear") :=
    noOracle_of_directCalls (hcall_s8 "sec8ScratchClear" (by decide))
      (hP.sec8 "sec8ScratchClear" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by
        simp only [sec8ScratchClear, Stmt.DirectCalls, or_false, false_or] at hg
        rcases hg with rfl | rfl | rfl
        · exact hno_idxClear
        · exact hno_zero
        · exact hno_zero)
  have hAltEndB := hP.sec8_both "altPathEnd" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hAltEnd := altPathEnd_omeets (w := w) (dp := dp) hAltEndB.1 hAltEndB.2 isPriv
    hD.colEdgeOfColor (hD.colOtherEnd.toOracle hno_colOther)
  have hRemZ := activateRemoveZ_meetsPriv
    (hP.sec8 "activateRemoveZ" _ (by simp [sec8Mod]; rfl)) hPhiLk hD.uReadComp hPhiRem
  have hno_remZ : p.NoOracle O (idx "activateRemoveZ") :=
    noOracle_of_directCalls (hcall_s8 "activateRemoveZ" (by decide))
      (hP.sec8 "activateRemoveZ" _ (by simp [sec8Mod]; rfl))
      (fun g hg => by
        simp only [activateRemoveZ, Stmt.DirectCalls, or_false, false_or] at hg
        rcases hg with rfl | rfl | rfl
        · exact hno_phiLk
        · exact hno_uRead
        · exact hno_phiRem)
  exact {
    ds9 := hD
    uInsertFanCommit := hUInsCommit
    colOtherEndO := hD.colOtherEnd.toOracle hno_colOther
    colLeastO := hD.colLeast.toOracle hno_colLeast
    uReadCompO := hD.uReadComp.toOracle hno_uRead
    uFanCountO := hD.uFanCount.toOracle hno_uFanCnt
    nextPow2MaskO := (nextPow2Mask_meetsPriv (w := w) hP.pow2).toOracle hno_pow2
    uFanGetListO := hUFanGet.toOracle hno_uFanGet
    phiSizeO := hPhiSize.toOracle hno_phiSize
    phiGetFirstO := hPhiFirst.toOracle hno_phiFirst
    phiInsertO := hPhiIns.toOracle hno_phiIns
    phiRemoveO := hPhiRem.toOracle hno_phiRem
    phiCheckTouchedO := hPhiChk.toOracle hno_phiChk
    phiLookupVertO := hPhiLk.toOracle hno_phiLk
    phiRemovePriv := hPhiRem
    phiLookupVertPriv := hPhiLk
    sec8ScratchInitO := hScrInit.toOracle hno_scrInit
    sec8ScratchClearO := hScrClear.toOracle hno_scrClear
    altPathEndO := hAltEnd
    activateRemoveZO := hRemZ.toOracle hno_remZ
  }

/-! ### 5. Placed specifications: `Prime-U-Fans`, `Activate-U-Fans`, and **Lemma 10.1 (`Color-U-Fans`)** -/

/-- Placed `OMeetsBinom` specification for `primeUFans` (Algorithm 7, Section 8) with concrete
`cDel = 1350`, for every `capMax : ℕ`, every `isPriv : ℕ → Bool`, and any dictionary parameters
`memSize`, `kMin`. -/
theorem sec8_placed_primeUFans_omeetsBinom {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool) (capMax : ℕ)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeetsBinom (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "primeUFans")
      (5360 * capMax + 7 * 1350 + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have H := sec8_placed_helpers hw hP isPriv memSize kMin colorBound keyBound
  have hTO := hP.sec8_both "primeTraverseOne" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hTravOne := primeTraverseOne_omeets (dp := dp) hTO.1 hTO.2 isPriv H.ds9.altPathTraverse
  have hTP := hP.sec8_both "primeTraversePaths" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hTravPaths := primeTraversePaths_omeets (dp := dp) hTP.1 hTP.2 isPriv hTravOne
  have hFO := hP.sec8_both "primeFlipOne" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hFlipOne := primeFlipOne_omeets (dp := dp) hFO.1 hFO.2 isPriv H.ds9.altPathFlipBufU
  have hFP := hP.sec8_both "primeFlipPaths" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hFlipPaths := primeFlipPaths_omeets (dp := dp) hFP.1 hFP.2 isPriv hFlipOne
  have hDQ := hP.sec8_both "primeDeleteQuery" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hDelQ := primeDeleteQuery_omeets (dp := dp) (cDel := 1350) hDQ.1 hDQ.2 isPriv
    H.ds9.uFindComponent H.ds9.uDeleteById
  have hDE := hP.sec8_both "primeDeleteEnd" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hDelEnd := primeDeleteEnd_omeets (dp := dp) (cDel := 1350) hDE.1 hDE.2 isPriv hDelQ
  have hCI := hP.sec8_both "primeCleanAndInsert" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hCleanIns := primeCleanAndInsert_omeets (dp := dp) (cDel := 1350) hCI.1 hCI.2 isPriv
    H.ds9.uDeleteById hDelQ hDelEnd H.uInsertFanCommit H.phiInsertO
  have hSC := hP.sec8_both "primeStepCore" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hCore := primeStepCore_omeets (dp := dp) (cDel := 1350) hSC.1 hSC.2 isPriv
    hTravPaths H.phiCheckTouchedO hFlipPaths hCleanIns
  have hSP := hP.sec8_both "primeStep" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hStep := primeStepProg_omeets (dp := dp) (cDel := 1350) hSP.1 hSP.2 isPriv
    H.uReadCompO hCore
  have hIS := hP.sec8_both "primeIterStep" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hIter := primeIterStep_omeets (dp := dp) (cDel := 1350) hIS.1 hIS.2 isPriv
    H.uFanGetListO hStep
  have hPF := hP.sec8_both "primeUFans" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  exact primeUFansProg_omeetsBinom (dp := dp) (cDel := 1350) (capMax := capMax)
    hPF.1 (hP.notHash_ds9Core "randBelowMask" (by decide) memSize kMin colorBound keyBound)
    hPF.2 (hP.ds9.randLeaf "randBelowMask" _ (by simp [ds9RandLeafMod]; rfl))
    isPriv H.uFanCountO hIter

/-- Placed `OMeets` specification for `activateUFans` (Algorithm 8, Section 8) with concrete
`cDel = 1350`, for every `isPriv : ℕ → Bool` and any dictionary parameters `memSize`, `kMin`. -/
theorem sec8_placed_activateUFans_omeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "activateUFans")
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + 1350) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have H := sec8_placed_helpers hw hP isPriv memSize kMin colorBound keyBound
  have hDD := hP.sec8_both "activateDeleteDamaged" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hDelDmg := activateDeleteDamaged_omeets (dp := dp) (cDel := 1350) hDD.1 hDD.2 isPriv
    H.ds9.uFindComponent H.phiLookupVertO H.uReadCompO H.phiRemoveO H.ds9.uDeleteById
  have hAS := hP.sec8_both "activateStep" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  have hActStep := activateStepProg_omeets (dp := dp) (cDel := 1350) hAS.1 hAS.2 isPriv
    H.uReadCompO H.phiRemoveO H.ds9.uDeleteById H.altPathEndO H.ds9.altPathFlipU
    H.ds9.uColSet hDelDmg H.activateRemoveZO
  have hAU := hP.sec8_both "activateUFans" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  exact activateUFansProg_omeets (dp := dp) (cDel := 1350) hAU.1 hAU.2 isPriv
    H.phiSizeO H.phiGetFirstO hActStep

/-- **Master placed theorem — Lemma 10.1 (`logn.tex:29-55`) for `colorUFans` (Algorithm 6,
Section 8)**: whenever `Sec8Placed p idx` holds and `16 < 2 ^ w`, `idx "colorUFans"` satisfies
`OMeetsTail` under `rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv` for every
`isPriv : ℕ → Bool` and any dictionary parameters `memSize`, `kMin`, with linear time bound
`T₀ = colorUFansTimeConst 1350 * m = O(m)`, exponential tail
`Pr[T ≥ (1 + δ) · T₀] ≤ exp(-δ · |U₀| / 100)`, `|U₀| ≤ 864 · |C|` newly colored edges, and both
scratch regions (`5 * m + 26` words and `n` words) restored to `Assn.free`.

Departure from the paper: Inherits the repaired `colorUFansProg` (the `2 * curLam < lam0` guard in
Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in Algorithm 7, and the merge-blocking
repair in Algorithm 8 with `⌈μ / 3⌉` in Lemma 8.9). The `O(m)` threshold and `exp(-δ · |U₀| / 100)`
tail of Lemma 10.1 stand unchanged. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8",
"`Prime-U-Fans`", and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem sec8_placed_colorUFans_lemma_10_1_tail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFans")
      (colorUFansSpec w)
      (fun d _ _ => ((colorUFansTimeConst 1350 * d.cCfg.m : ℕ) : ℝ))
      (fun d _ _ => (d.U₀.card : ℝ) / 100) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have H := sec8_placed_helpers hw hP isPriv memSize kMin colorBound keyBound
  have hCU := hP.sec8_both "colorUFans" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  exact colorUFansProg_lemma_10_1_tail (dp := dp) (cDel := 1350) isPriv hCU.1 hCU.2
    H.sec8ScratchInitO H.sec8ScratchClearO H.uFanCountO H.nextPow2MaskO H.colLeastO
    (fun capMax => sec8_placed_primeUFans_omeetsBinom hw hP isPriv capMax memSize kMin colorBound keyBound)
    (sec8_placed_activateUFans_omeets hw hP isPriv memSize kMin colorBound keyBound)

/-- Placed unified `OMeetsTail` for `idx "colorUFansExtend"` (the `Extend-To` calling-convention
adapter of `colorUFans`), covering both simple (`PaletteMode.simple`, `κ = Δ + 1`) and multigraph
(`PaletteMode.multi`, `κ = Δ + μ`) palettes for every `isPriv : ℕ → Bool` and any dictionary
parameters `memSize`, `kMin`. -/
theorem sec8_placed_colorUFansExtend_tail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFansExtend")
      (colorUFansExtendOSpec w)
      (fun (_, _, G, _, _, _, _) _ _ =>
        2 * ((colorUFansExtendConstUf 1350 : ℝ) * (G.edges.card : ℝ)))
      (fun (_, _, _, _, U, _, _) _ _ => (U.card : ℝ) / 100) := by
  have hCE := hP.sec8_both "colorUFansExtend" _ (by simp [sec8Mod]; rfl) memSize kMin colorBound keyBound
  exact colorUFansExtendAdapter_omeetsTail (dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound) (cDel := 1350)
    isPriv hCE.1 hCE.2 (sec8_placed_colorUFans_lemma_10_1_tail hw hP isPriv memSize kMin colorBound keyBound)

/-- Complete bundle of placed Section 8 specifications (`Prime-U-Fans`, `Activate-U-Fans`,
Lemma 10.1 for `Color-U-Fans`, and the unified `Extend-To` adapter `colorUFansExtend`) under
`rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv` with concrete deletion cost `cDel = 1350`. -/
structure Sec8Specs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  primeUFans : ∀ capMax : ℕ,
    OMeetsBinom (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "primeUFans")
      (5360 * capMax + 7 * 1350 + 4760) primePEff
      (primeUFansPre w capMax) (primeUFansPost w)
      (fun d _ _ => primeTarget d.Δ d.U₀.card) (fun _ _ _ => 160)
  activateUFans :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "activateUFans")
      ((activateUFansSpec w).withCost fun x _ =>
        let (_, _, _, G, st₀, _, α, β) := x
        (2600 + 1350) *
          (2 * (G.colorCount st₀.coloring α + G.colorCount st₀.coloring β) +
            15 * st₀.primed.card) + 120)
  colorUFans_lemma_10_1 :
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFans")
      (colorUFansSpec w)
      (fun d _ _ => ((colorUFansTimeConst 1350 * d.cCfg.m : ℕ) : ℝ))
      (fun d _ _ => (d.U₀.card : ℝ) / 100)
  colorUFansExtend :
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFansExtend")
      (colorUFansExtendOSpec w)
      (fun (_, _, G, _, _, _, _) _ _ =>
        2 * ((colorUFansExtendConstUf 1350 : ℝ) * (G.edges.card : ℝ)))
      (fun (_, _, _, _, U, _, _) _ _ => (U.card : ℝ) / 100)

/-- Master placed specification bundle for Section 8. -/
theorem sec8_placed_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8Specs w p idx isPriv memSize kMin colorBound keyBound :=
  ⟨fun capMax => sec8_placed_primeUFans_omeetsBinom hw hP isPriv capMax memSize kMin colorBound keyBound,
   sec8_placed_activateUFans_omeets hw hP isPriv memSize kMin colorBound keyBound,
   sec8_placed_colorUFans_lemma_10_1_tail hw hP isPriv memSize kMin colorBound keyBound,
   sec8_placed_colorUFansExtend_tail hw hP isPriv memSize kMin colorBound keyBound⟩

/-- Non-vacuous concrete instantiation of Section 8 (including Lemma 10.1) on the standalone
natively non-recursive linked program `sec8Prog`. -/
theorem sec8Prog_specs {w : ℕ} (hw : 16 < 2 ^ w) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8Specs w sec8Prog sec8Idx isPriv memSize kMin colorBound keyBound :=
  sec8_placed_specs hw sec8Prog_placed isPriv memSize kMin colorBound keyBound

end Vizing.Sec8Prog
