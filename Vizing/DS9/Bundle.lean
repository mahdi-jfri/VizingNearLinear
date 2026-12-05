module

public import Vizing.DS9.AltPathFlip
public import Vizing.DS9.AltPathFlipU
public import Vizing.DS9.UCompDelete
public import Vizing.DS9.UCompMulti
public import Vizing.DS9.UCompInit
public import Vizing.DS9.UCompSample
public import Vizing.DS.Bundle

/-!
# Section 9 data structures: bundled non-recursive module and combined specifications

Bundles all Section 9 WordRAM procedures (`Vizing/DS9/`) together with `dllMod`, `Vizing/DS/`
(`vsetsMod`, `idxSetMod`, `colorCountMod`), and `randBelowMask` in strict caller-before-callee
non-recursive order (`ds.tex`, Section 9):

* `rdictProcsOfIdx`: binds the 5 dictionary entry-point names (`"rdictInit"`, `"rdictLookup"`,
  `"rdictInsert"`, `"rdictDelete"`, `"rdictClear"`) through a module index table `idx`.
* `ds9DetMod`: all 61 deterministic Section 9 procedures (`ds9DetMod_noRand`).
* `ds9SampleMod` and `ds9RandLeafMod`: `uSampleFan` and its leaf callee `randBelowMask`.
* `ds9CoreMods` (for programs linking their own callers together with `Vizing/DictWrap/`) and
  `ds9Mods` / `ds9Prog` (standalone linked program with `rdictStubMod` for the 5 oracle slots).
* `ds9Mods_nodup` and `ds9Prog_isNonRecursive`: distinct names and native non-recursion
  (`Program.IsNonRecursive`, without `derec`).
* `DS9Placed`, `DS9Specs`, `ds9_placed_specs`, and `ds9Prog_specs`: automatically discharges all
  `Vizing/DS/` (`idxSetMod`, `vsetsMod`, `colorCountMod`) and `dllMod` callees via `MeetsPriv` and
  `noOracle_of_closed`, exposing every Section 9 specification under `rdictOracle w dp isPriv`
  for arbitrary `isPriv : ℕ → Bool`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing.DS9

/-! ### Dictionary entry-point index binding -/

/-- Bind the 5 dictionary entry-point indices from a linked `Module String` index table `idx`,
with optional dictionary workspace size `memSize` and minimum capacity `kMin` (defaulting to
`703 * k + 716` and `2`, matching `Vizing/Dict/RDict.lean`). -/
def rdictProcsOfIdx (idx : String → ℕ)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : RDictProcs where
  fInit := idx "rdictInit"
  fLookup := idx "rdictLookup"
  fInsert := idx "rdictInsert"
  fDelete := idx "rdictDelete"
  fClear := idx "rdictClear"
  memSize := memSize
  kMin := kMin
  colorBound := colorBound
  keyBound := keyBound

/-! ### Module definitions (strict caller-before-callee order) -/

/-- All 61 deterministic Section 9 data-structure procedures in strict caller-before-callee order.
All procedure names are unique and disjoint from `dllMod`, `vsetsMod`, `idxSetMod`,
`colorCountMod`, `ds9SampleMod`, `ds9RandLeafMod`, and `rdictStubMod`. -/
def ds9DetMod : Module String := ⟨[
  -- Tier 1: top-level composite procedures
  ("ds9Init", fun idx => ds9Init (idx "colInit") (idx "uInit")),
  ("ds9Clear", fun idx => ds9Clear (idx "uClear") (idx "colClear")),
  ("altPathFlipU", fun idx =>
    altPathFlipU (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "uColSet")),
  ("altPathFlipBufU", fun idx =>
    altPathFlipBufU (idx "colGet") (idx "altPathFlipBufULoops")),
  ("altPathFlipBufULoops", fun idx => altPathFlipBufULoops (idx "uColSet")),
  ("uInsertEdge", fun idx =>
    uInsertEdge (idx "colCheckEnds") (idx "colGet") (idx "colEdgeOfColor")
      (idx "uReadOwner") (idx "uSlotMatchEdge") (idx "rdictLookup") (idx "uInsertEdgeCommit")),
  ("uInsertFan", fun idx =>
    uInsertFan (idx "colCheckEnds") (idx "colGet") (idx "colEdgeOfColor")
      (idx "uReadOwner") (idx "uSlotMatchFan") (idx "rdictLookup") (idx "uInsertFanCommit")),
  ("uDeleteEdge", fun idx =>
    uDeleteEdge (idx "uReadOwner") (idx "uSlotMatchEdge") (idx "uDeleteById")),
  ("uDeleteFan", fun idx =>
    uDeleteFan (idx "uReadOwner") (idx "uSlotMatchFan") (idx "uDeleteById")),
  ("uMultiMissingColors", fun idx =>
    uMultiMissingColors (idx "colDeg") (idx "colDictH") (idx "uCopyFirstCbar") (idx "uMultiScanLow")),
  -- Tier 2: mid-level UComp and AltPath procedures
  ("uColSet", fun idx =>
    uColSet (idx "colFirstEnd") (idx "colOtherEnd") (idx "colSet") (idx "uSyncCbar")),
  ("uSyncCbar", fun idx => uSyncCbar (idx "uSyncCbarOne") (idx "vsetsDelete")),
  ("uSyncCbarOne", fun idx => uSyncCbarOne (idx "rdictLookup") (idx "vsetsInsert")),
  ("uInsertEdgeCommit", fun idx =>
    uInsertEdgeCommit (idx "uAllocIdRaw") (idx "uWriteCompRec")
      (idx "ds9DllPrepend") (idx "rdictInsert") (idx "vsetsDelete")),
  ("uInsertFanCommit", fun idx =>
    uInsertFanCommit (idx "uAllocIdRaw") (idx "uWriteCompRec")
      (idx "idxSetInsert") (idx "rdictInsert") (idx "vsetsDelete")),
  ("uDeleteById", fun idx =>
    uDeleteById (idx "uWriteCompRec") (idx "uPushFreeId")
      (idx "ds9DllUnlink") (idx "idxSetDelete") (idx "rdictDelete") (idx "uRestoreCbarOne")),
  ("uRestoreCbarOne", fun idx => uRestoreCbarOne (idx "colMissMem") (idx "vsetsInsert")),
  ("colMissMem", fun idx => colMissMem (idx "vsetsMem")),
  ("uCopyFirstCbar", fun idx => uCopyFirstCbar (idx "vsetsCopyFirst")),
  ("uMultiScanLow", fun idx => uMultiScanLow (idx "rdictLookup")),
  ("uInit", fun idx => uInit (idx "idxSetInit") (idx "colInitVSet")),
  ("uClear", fun idx =>
    uClear (idx "rdictDelete") (idx "vsetsClear") (idx "idxSetClear") (idx "ds9ArrZero")),
  ("uFindComponent", fun idx => uFindComponent (idx "rdictLookup")),
  ("uMissingColor", fun idx => uMissingColor (idx "vsetsAny")),
  ("uFanCount", fun idx => uFanCount (idx "idxSetSize")),
  ("uEdgesOfColorCopy", fun idx => uEdgesOfColorCopy (idx "ds9DllCopy")),
  ("altPathFlip", fun idx =>
    altPathFlip (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "colSet")),
  ("altPathFlipBuf", fun idx => altPathFlipBuf (idx "colGet") (idx "colSet")),
  ("altPathTraverse", fun idx => altPathTraverse (idx "colEdgeOfColor") (idx "colOtherEnd")),
  -- Tier 3: ColoringDS composite procedures
  ("colInit", fun idx =>
    colInit (idx "colInitEdges") (idx "colInitColors") (idx "colInitDict") (idx "colInitVSet")),
  ("colClear", fun idx =>
    colClear (idx "vsetsClear") (idx "rdictDelete") (idx "colorCountClear")
      (idx "ds9ArrZero") (idx "colClearDeg")),
  ("colSet", fun idx => colSet (idx "colGet") (idx "colUncolorEdge") (idx "colColorEdge")),
  ("colInitEdges", fun idx => colInitEdges (idx "colAddVert")),
  ("colInitColors", fun idx =>
    colInitColors (idx "ds9DllPrepend") (idx "colorCountInit") (idx "ds9ArrZero")),
  ("colInitDict", fun idx => colInitDict (idx "rdictInsert")),
  ("colInitVSet", fun idx =>
    colInitVSet (idx "vsetsTouch") (idx "vsetsFillAll") (idx "vsetsDelete")),
  ("colUncolorEdge", fun idx =>
    colUncolorEdge (idx "ds9DllUnlink") (idx "ds9DllPrepend")
      (idx "colorCountDec") (idx "rdictDelete") (idx "vsetsInsert")),
  ("colColorEdge", fun idx =>
    colColorEdge (idx "ds9DllUnlink") (idx "ds9DllPrepend")
      (idx "colorCountInc") (idx "rdictInsert") (idx "vsetsDelete")),
  ("colEdgeOfColor", fun idx => colEdgeOfColor (idx "rdictLookup")),
  ("colMissing", fun idx => colMissing (idx "vsetsAny")),
  ("colLeast", fun idx => colLeast (idx "colorCountLeast")),
  ("colClassCopy", fun idx => colClassCopy (idx "ds9DllCopy")),
  -- Tier 4: parallel-edge dictionary wrappers & leaf DS9 procedures
  ("parLookup", fun idx => parLookup (idx "rdictLookup")),
  ("parInsert", fun idx => parInsert (idx "rdictInsert")),
  ("parDelete", fun idx => parDelete (idx "rdictDelete")),
  ("colGet", fun _ => colGet),
  ("colOtherEnd", fun _ => colOtherEnd),
  ("colFirstEnd", fun _ => colFirstEnd),
  ("colDeg", fun _ => colDeg),
  ("colDictH", fun _ => colDictH),
  ("colCheckEnds", fun _ => colCheckEnds),
  ("colAddVert", fun _ => colAddVert),
  ("colClearDeg", fun _ => colClearDeg),
  ("uReadComp", fun _ => uReadComp),
  ("uReadOwner", fun _ => uReadOwner),
  ("uSlotMatchEdge", fun _ => uSlotMatchEdge),
  ("uSlotMatchFan", fun _ => uSlotMatchFan),
  ("uWriteCompRec", fun _ => uWriteCompRec),
  ("uAllocIdRaw", fun _ => uAllocIdRaw),
  ("uPushFreeId", fun _ => uPushFreeId),
  ("vsetsCopyFirst", fun _ => vsetsCopyFirst)
]⟩

/-- Randomized u-fan sampling procedure (`uSampleFan`). -/
def ds9SampleMod : Module String := ⟨[
  ("uSampleFan", fun idx => uSampleFan (idx "randBelowMask"))
]⟩

/-- Pure leaf module providing `randBelowMask` for `uSampleFan` without breaking non-recursive
call ordering. -/
def ds9RandLeafMod : Module String := ⟨[
  ("randBelowMask", fun _ => randBelowMask)
]⟩

/-- No-op module reserving the 5 oracle-intercepted dictionary slots at the end of `ds9Mods`.
Programs linked with `Vizing/DictWrap/` supply the real restarting hashmap implementation instead. -/
def rdictStubMod : Module String := ⟨[
  ("rdictInit", fun _ => .ret (.const 0)),
  ("rdictLookup", fun _ => .ret (.const 0)),
  ("rdictInsert", fun _ => .ret (.const 0)),
  ("rdictDelete", fun _ => .ret (.const 0)),
  ("rdictClear", fun _ => .ret (.const 0))
]⟩

/-- Core Section 9 module list (all DS9 procedures + `dllMod` + `Vizing/DS/` + `randBelowMask`,
without the 5 dictionary slots so callers can append either `rdictStubMod` or the real
dictionary module at the end). -/
def ds9CoreMods : List (Module String) :=
  [ds9DetMod, ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod, ds9RandLeafMod]

/-- Complete standalone Section 9 module list with oracle-intercepted dictionary slots at the end. -/
def ds9Mods : List (Module String) :=
  ds9CoreMods ++ [rdictStubMod]

/-- Standalone linked Section 9 program. -/
def ds9Prog : Program := link ds9Mods

/-- Procedure-name index table for `ds9Prog`. -/
def ds9Idx : String → ℕ := linkIndex ds9Mods

/-! ### Distinct names, determinism of `ds9DetMod`, and native non-recursion -/

theorem ds9Mods_nodup : (linkNames ds9Mods).Nodup :=
  nodup_of_check (by decide)

theorem ds9CoreMods_nodup : (linkNames ds9CoreMods).Nodup :=
  nodup_of_check (by decide)

theorem ds9DetMod_noRand : ds9DetMod.NoRand := by
  unfold ds9DetMod
  wram_no_rand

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

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

private theorem checkProcsAbove_ds9DetMod :
    checkProcsAbove ds9Idx 0 ds9DetMod.procs = true := by
  have h1 : checkProcsAbove ds9Idx 0 (ds9DetMod.procs.take 15) = true := by decide
  have h2 : checkProcsAbove ds9Idx 15 ((ds9DetMod.procs.drop 15).take 15) = true := by decide
  have h3 : checkProcsAbove ds9Idx 30 ((ds9DetMod.procs.drop 30).take 15) = true := by decide
  have h4 : checkProcsAbove ds9Idx 45 (ds9DetMod.procs.drop 45) = true := by decide
  have h34 : checkProcsAbove ds9Idx 30 (ds9DetMod.procs.drop 30) = true := by
    rw [← List.take_append_drop 15 (ds9DetMod.procs.drop 30)]
    refine checkProcsAbove_append h3 ?_
    simpa [List.drop_drop, ds9DetMod] using h4
  have h234 : checkProcsAbove ds9Idx 15 (ds9DetMod.procs.drop 15) = true := by
    rw [← List.take_append_drop 15 (ds9DetMod.procs.drop 15)]
    refine checkProcsAbove_append h2 ?_
    simpa [List.drop_drop, ds9DetMod] using h34
  rw [← List.take_append_drop 15 ds9DetMod.procs]
  refine checkProcsAbove_append h1 ?_
  simpa [ds9DetMod] using h234

private theorem checkProcsAbove_ds9Rest :
    checkProcsAbove ds9Idx ds9DetMod.procs.length
      (linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod, ds9RandLeafMod, rdictStubMod]) = true := by
  have hlen : ds9DetMod.procs.length = 61 := rfl
  rw [hlen]
  have hrbm : ds9Idx "randBelowMask" = 98 := by
    have h := linkIndex_eq
      (pre := [ds9DetMod, ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod])
      (post := [rdictStubMod]) (m := ds9RandLeafMod)
      (by simpa [ds9Mods, ds9CoreMods] using ds9Mods_nodup) 0 (by decide)
    have hpre : (linkProcs [ds9DetMod, ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod]).length = 98 := rfl
    rw [hpre] at h
    simpa [ds9Idx, ds9Mods, ds9CoreMods, ds9RandLeafMod] using h
  have hcc : ds9Idx "ccInitFreq" = 94 ∧ ds9Idx "ccInitSuffix" = 95 ∧
      ds9Idx "ccInitPlace" = 96 ∧ ds9Idx "ccInitShift" = 97 := by
    have hpre : (linkProcs [ds9DetMod, ds9SampleMod, dllMod, vsetsMod, idxSetMod]).length = 86 := rfl
    have hnd : (linkNames ([ds9DetMod, ds9SampleMod, dllMod, vsetsMod, idxSetMod] ++
        colorCountMod :: [ds9RandLeafMod, rdictStubMod])).Nodup := by
      simpa [ds9Mods, ds9CoreMods] using ds9Mods_nodup
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := linkIndex_eq hnd 8 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, colorCountMod] using h
    · have h := linkIndex_eq hnd 9 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, colorCountMod] using h
    · have h := linkIndex_eq hnd 10 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, colorCountMod] using h
    · have h := linkIndex_eq hnd 11 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, colorCountMod] using h
  have hidx : ds9Idx "idxSetInit" = 75 ∧ ds9Idx "idxSetSize" = 77 ∧ ds9Idx "idxSetCap" = 78 ∧
      ds9Idx "idxSetGet" = 79 ∧ ds9Idx "idxSetMem" = 80 ∧ ds9Idx "idxSetInsert" = 81 ∧
      ds9Idx "idxSetDelete" = 82 ∧ ds9Idx "idxSetFillAll" = 84 ∧ ds9Idx "idxSetClear" = 85 := by
    have hpre : (linkProcs [ds9DetMod, ds9SampleMod, dllMod, vsetsMod]).length = 75 := rfl
    have hnd : (linkNames ([ds9DetMod, ds9SampleMod, dllMod, vsetsMod] ++
        idxSetMod :: [colorCountMod, ds9RandLeafMod, rdictStubMod])).Nodup := by
      simpa [ds9Mods, ds9CoreMods] using ds9Mods_nodup
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h := linkIndex_eq hnd 0 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 2 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 3 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 4 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 5 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 6 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 7 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 9 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
    · have h := linkIndex_eq hnd 10 (by decide); rw [hpre] at h
      simpa [ds9Idx, ds9Mods, ds9CoreMods, idxSetMod] using h
  have h1 : checkProcsAbove ds9Idx 61 ds9SampleMod.procs = true := by
    simp only [ds9SampleMod, checkProcsAbove, hrbm, Bool.and_true]
    decide
  have h2 : checkProcsAbove ds9Idx 62 dllMod.procs = true := by decide
  have h3 : checkProcsAbove ds9Idx 66 vsetsMod.procs = true := by
    simp only [vsetsMod, checkProcsAbove, hidx.1, hidx.2.1, hidx.2.2.1, hidx.2.2.2.1,
      hidx.2.2.2.2.1, hidx.2.2.2.2.2.1, hidx.2.2.2.2.2.2.1, hidx.2.2.2.2.2.2.2.1,
      hidx.2.2.2.2.2.2.2.2, Bool.and_eq_true, and_true]
    decide
  have h4 : checkProcsAbove ds9Idx 75 idxSetMod.procs = true := by decide
  have h5 : checkProcsAbove ds9Idx 86 colorCountMod.procs = true := by
    simp only [colorCountMod, checkProcsAbove, Bool.and_eq_true, and_true]
    refine ⟨stmtCallsAbove_of_noCalls (by simp [colorCountGet, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountMin, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountLeast, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountInc, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountDec, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountInitZero, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [colorCountClear, forRange, forUp, Stmt.Calls]),
      (by rw [hcc.1, hcc.2.1, hcc.2.2.1, hcc.2.2.2]; decide),
      stmtCallsAbove_of_noCalls (by simp [ccInitFreq, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitSuffix, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitPlace, forRange, forUp, Stmt.Calls]),
      stmtCallsAbove_of_noCalls (by simp [ccInitShift, Stmt.Calls])⟩
  have h6 : checkProcsAbove ds9Idx 98 ds9RandLeafMod.procs = true := by decide
  have h7 : checkProcsAbove ds9Idx 99 rdictStubMod.procs = true := by decide
  simp only [linkProcs_cons, linkProcs_nil, List.append_nil]
  exact checkProcsAbove_append h1 (checkProcsAbove_append h2 (checkProcsAbove_append h3
    (checkProcsAbove_append h4 (checkProcsAbove_append h5 (checkProcsAbove_append h6 h7)))))

/-- `ds9Prog = link ds9Mods` is natively non-recursive (`Program.IsNonRecursive`): every procedure
at index `i` only calls procedures at strictly higher indices `j > i`. -/
theorem ds9Prog_isNonRecursive : ds9Prog.IsNonRecursive := by
  have hall : checkProcsAbove ds9Idx 0 (linkProcs ds9Mods) = true := by
    have hcons : linkProcs ds9Mods = ds9DetMod.procs ++
        linkProcs [ds9SampleMod, dllMod, vsetsMod, idxSetMod, colorCountMod, ds9RandLeafMod, rdictStubMod] := by
      simp [ds9Mods, ds9CoreMods, linkProcs_cons]
    rw [hcons]
    exact checkProcsAbove_append checkProcsAbove_ds9DetMod (by simpa using checkProcsAbove_ds9Rest)
  intro i s hs j hj
  have hi : i < (linkProcs ds9Mods).length := by
    by_contra hge
    have : ds9Prog.procs[i]? = none := List.getElem?_eq_none (by simp [ds9Prog]; omega)
    rw [this] at hs; cases hs
  have hs_eq : ((linkProcs ds9Mods)[i].2 ds9Idx) = s := by
    have : ds9Prog.procs[i]? = some ((linkProcs ds9Mods)[i].2 ds9Idx) := by
      simp [ds9Prog, link, ds9Idx, hi]
    rw [this] at hs
    exact Option.some.inj hs
  rw [← hs_eq] at hj
  simpa using checkProcsAbove_sound hall i hi j hj

/-! ### Helper for lifting `rdictLookup_omeets` to explicit cost `10` -/

private theorem rdictLookup_omeets_cost10 {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fLookup
      ((rdictLookupSpec w).withCost fun _ _ => 10) := by
  refine (rdictLookup_omeets (w := w) hdp (p := p) isPriv).conseq (fun x args ds => ?_)
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  simp only [OSpec.withCost]
  exact Assn.mul_le_mul_of_le le_rfl (fun _ _ h => by
    obtain ⟨rfl, rfl⟩ := h; simp [Assn.gc_apply])

/-! ### Non-oracle call-graph closure for `MeetsPriv` callees -/

private def ds9NoDictDetNames : List String :=
  ["uRestoreCbarOne", "colMissMem", "uCopyFirstCbar", "uInit",
   "uMissingColor", "uFanCount", "uEdgesOfColorCopy",
   "colInitEdges", "colInitColors", "colInitVSet", "colMissing", "colLeast", "colClassCopy",
   "colGet", "colOtherEnd", "colFirstEnd", "colDeg", "colDictH", "colCheckEnds",
   "colAddVert", "colClearDeg", "uReadComp", "uReadOwner", "uSlotMatchEdge", "uSlotMatchFan",
   "uWriteCompRec", "uAllocIdRaw", "uPushFreeId", "vsetsCopyFirst"]

private def ds9NoDictLibNames : List String :=
  ["ds9ArrZero", "ds9DllPrepend", "ds9DllUnlink", "ds9DllCopy",
   "vsetsInit", "vsetsTouch", "vsetsInsert", "vsetsDelete", "vsetsMem", "vsetsSize", "vsetsAny",
   "vsetsFillAll", "vsetsClear",
   "idxSetInit", "idxSetNew", "idxSetSize", "idxSetCap", "idxSetGet", "idxSetMem",
   "idxSetInsert", "idxSetDelete", "idxSetCopy", "idxSetFillAll", "idxSetClear",
   "colorCountGet", "colorCountMin", "colorCountLeast", "colorCountInc", "colorCountDec",
   "colorCountInitZero", "colorCountClear", "colorCountInit",
   "ccInitFreq", "ccInitSuffix", "ccInitPlace", "ccInitShift"]

/-- The finite list of procedure names in `ds9CoreMods` that never call the dictionary. -/
private def ds9NoDictNames : List String :=
  ds9NoDictDetNames ++ ds9NoDictLibNames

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

/-! ### Placement bundle (`DS9Placed`) and specification bundle (`DS9Specs`) -/

/-- Placement contract for linking Section 9 data structures into any host program `p` with index
table `idx` (e.g. `ds9Prog`, or a downstream program linking `callerMod :: ds9CoreMods ++ [dictMod]`). -/
structure DS9Placed (p : Program) (idx : String → ℕ) : Prop where
  det : ds9DetMod.Placed p idx
  sample : ds9SampleMod.Placed p idx
  dll : dllMod.Placed p idx
  vsets : vsetsMod.Placed p idx
  idxSet : idxSetMod.Placed p idx
  cc : colorCountMod.Placed p idx
  randLeaf : ds9RandLeafMod.Placed p idx
  rdictDistinct : (rdictProcsOfIdx idx).Distinct
  notHash : ∀ name ∈ linkNames ds9CoreMods, (rdictProcsOfIdx idx).isHash (idx name) = false

theorem ds9Prog_placed : DS9Placed ds9Prog ds9Idx where
  det := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  sample := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  dll := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  vsets := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  idxSet := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  cc := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  randLeaf := link_placed ds9Mods_nodup (by simp [ds9Mods, ds9CoreMods])
  rdictDistinct := by
    have hmem : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        s ∈ linkNames ds9Mods := by
      intro s hs
      rw [ds9Mods, linkNames_append, List.mem_append]
      right
      simpa [linkNames, linkProcs, rdictStubMod] using hs
    have hne : ∀ a b, a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
        b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
        a ≠ b → ds9Idx a ≠ ds9Idx b :=
      fun a b ha hb hab => linkIndex_ne_of_ne (ms := ds9Mods) (hmem a ha) (hmem b hb) hab
    dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
    exact ⟨hne "rdictInit" "rdictLookup" (by simp) (by simp) (by decide),
      hne "rdictInit" "rdictInsert" (by simp) (by simp) (by decide),
      hne "rdictInit" "rdictDelete" (by simp) (by simp) (by decide),
      hne "rdictInit" "rdictClear" (by simp) (by simp) (by decide),
      hne "rdictLookup" "rdictInsert" (by simp) (by simp) (by decide),
      hne "rdictLookup" "rdictDelete" (by simp) (by simp) (by decide),
      hne "rdictLookup" "rdictClear" (by simp) (by simp) (by decide),
      hne "rdictInsert" "rdictDelete" (by simp) (by simp) (by decide),
      hne "rdictInsert" "rdictClear" (by simp) (by simp) (by decide),
      hne "rdictDelete" "rdictClear" (by simp) (by simp) (by decide)⟩
  notHash := by
    intro name hcore
    have hmem_core : name ∈ linkNames ds9Mods := by
      rw [ds9Mods, linkNames_append, List.mem_append]
      exact Or.inl hcore
    have hnot_rdict : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        name ≠ r := by
      intro r hr heq; subst heq
      have hnd := ds9Mods_nodup
      rw [ds9Mods, linkNames_append, List.nodup_append] at hnd
      have hr_in : name ∈ linkNames [rdictStubMod] := by
        simpa [linkNames, linkProcs, rdictStubMod] using hr
      exact hnd.2.2 name hcore name hr_in rfl
    have hr_mem : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        s ∈ linkNames ds9Mods := by
      intro s hs
      rw [ds9Mods, linkNames_append, List.mem_append]
      right
      simpa [linkNames, linkProcs, rdictStubMod] using hs
    have hne : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        ds9Idx name ≠ ds9Idx r :=
      fun r hr => linkIndex_ne_of_ne (ms := ds9Mods) hmem_core (hr_mem r hr) (hnot_rdict r hr)
    rw [RDictProcs.isHash_eq_false_iff]
    dsimp only [rdictProcsOfIdx]
    exact ⟨hne "rdictInit" (by simp), hne "rdictLookup" (by simp),
      hne "rdictInsert" (by simp), hne "rdictDelete" (by simp), hne "rdictClear" (by simp)⟩

private theorem DS9Placed.noDict_closed_det {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ ds9NoDictDetNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    ∃ nm' ∈ ds9NoDictNames, h = idx nm' := by
  have hproc_eq : ∀ {b : Body String}, (nm, b) ∈ ds9DetMod.procs → (b idx).DirectCalls h :=
    fun hmemM => by have hget := hP.det.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [ds9NoDictDetNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uRestoreCbarOne, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact ⟨"colMissMem", by decide, rfl⟩
    · exact ⟨"vsetsInsert", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colMissMem, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"vsetsMem", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uCopyFirstCbar, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"vsetsCopyFirst", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uInit, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact ⟨"idxSetInit", by decide, rfl⟩
    · exact ⟨"colInitVSet", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uMissingColor, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"vsetsAny", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uFanCount, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetSize", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [uEdgesOfColorCopy, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"ds9DllCopy", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colInitEdges, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact ⟨"colAddVert", by decide, rfl⟩
    · exact ⟨"colAddVert", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colInitColors, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl | rfl
    · exact ⟨"ds9DllPrepend", by decide, rfl⟩
    · exact ⟨"colorCountInit", by decide, rfl⟩
    · exact ⟨"ds9ArrZero", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colInitVSet, forRange, forUp, Stmt.DirectCalls, or_false, false_or, or_assoc] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨"vsetsTouch", by decide, rfl⟩
    · exact ⟨"vsetsFillAll", by decide, rfl⟩
    · exact ⟨"vsetsDelete", by decide, rfl⟩
    · exact ⟨"vsetsDelete", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colMissing, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"vsetsAny", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colLeast, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"colorCountLeast", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl)
    simp only [colClassCopy, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"ds9DllCopy", by decide, rfl⟩
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colGet, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colOtherEnd, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colFirstEnd, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colDeg, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colDictH, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colCheckEnds, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colAddVert, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [colClearDeg, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uReadComp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uReadOwner, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uSlotMatchEdge, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uSlotMatchFan, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uWriteCompRec, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uAllocIdRaw, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [uPushFreeId, Stmt.DirectCalls] at hd
  · have hd := hproc_eq (by simp [ds9DetMod]; rfl); simp [vsetsCopyFirst, forRange, forUp, Stmt.DirectCalls] at hd

private theorem DS9Placed.noDict_closed_lib {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) {nm : String} {body : Stmt} {h : ℕ}
    (hnm : nm ∈ ds9NoDictLibNames) (hbody : p.procs[idx nm]? = some body)
    (hdir : body.DirectCalls h) :
    ∃ nm' ∈ ds9NoDictNames, h = idx nm' := by
  have hproc_eq : ∀ {M : Module String} {b : Body String},
      M.Placed p idx → (nm, b) ∈ M.procs → (b idx).DirectCalls h := fun hM hmemM => by
    have hget := hM.get hmemM; rw [hget, Option.some.injEq] at hbody; rwa [hbody]
  simp only [ds9NoDictLibNames, List.mem_cons, List.not_mem_nil, or_false] at hnm
  rcases hnm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := hproc_eq hP.dll (by simp [dllMod]; rfl); simp [arrZero, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.dll (by simp [dllMod]; rfl); simp [dllPrepend, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.dll (by simp [dllMod]; rfl); simp [dllUnlink, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.dll (by simp [dllMod]; rfl); simp [dllCopy, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl); simp [vsetsInit, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsTouch, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetInit", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsInsert, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl
    · exact ⟨"idxSetCap", by decide, rfl⟩
    · exact ⟨"idxSetInsert", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsDelete, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetDelete", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsMem, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetMem", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsSize, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetSize", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsAny, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetGet", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsFillAll, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetFillAll", by decide, rfl⟩
  · have hd := hproc_eq hP.vsets (by simp [vsetsMod]; rfl)
    simp only [vsetsClear, Stmt.DirectCalls, or_false, false_or] at hd
    subst hd; exact ⟨"idxSetClear", by decide, rfl⟩
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetInit, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetNew, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetSize, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetCap, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetGet, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetMem, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetInsert, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetDelete, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetCopy, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetFillAll, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.idxSet (by simp [idxSetMod]; rfl); simp [idxSetClear, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountGet, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountMin, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountLeast, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountInc, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountDec, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountInitZero, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [colorCountClear, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl)
    simp only [colorCountInit, Stmt.DirectCalls, or_false, false_or] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨"ccInitFreq", by decide, rfl⟩
    · exact ⟨"ccInitSuffix", by decide, rfl⟩
    · exact ⟨"ccInitPlace", by decide, rfl⟩
    · exact ⟨"ccInitShift", by decide, rfl⟩
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [ccInitFreq, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [ccInitSuffix, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [ccInitPlace, forRange, forUp, Stmt.DirectCalls] at hd
  · have hd := hproc_eq hP.cc (by simp [colorCountMod]; rfl); simp [ccInitShift, Stmt.DirectCalls] at hd

private theorem DS9Placed.noOracle_of_noDict {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    {name : String} (hmem : name ∈ ds9NoDictNames) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx name) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  let S : ℕ → Prop := fun f => ∃ nm ∈ ds9NoDictNames, f = idx nm
  have hS_none : ∀ g, S g → (rdictOracle w dp isPriv).call g = none := by
    rintro g ⟨nm, hnm, rfl⟩
    have hcore : nm ∈ linkNames ds9CoreMods := by
      have hall : ds9NoDictNames.all (fun s => decide (s ∈ linkNames ds9CoreMods)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hall nm hnm)
    exact rdictOracle_call_of_not_isHash (hP.notHash nm hcore)
  have hS_closed : ∀ g body h, S g → p.procs[g]? = some body → body.DirectCalls h → S h := by
    rintro g body h ⟨nm, hnm, rfl⟩ hbody hdir
    rw [ds9NoDictNames, List.mem_append] at hnm
    rcases hnm with hdet | hlib
    · exact hP.noDict_closed_det hdet hbody hdir
    · exact hP.noDict_closed_lib hlib hbody hdir
  exact noOracle_of_closed S hS_none hS_closed ⟨name, hmem, rfl⟩

/-- Complete bundle of all Section 9 data-structure specifications under
`rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv`, with every `Vizing/DS/` and `dllMod`
dependency already discharged. -/
structure DS9Specs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  -- ColoringDS operations (`O(1)` / `O(j)` / `O(|class|)` / `O(m' + κ)`)
  colGet : MeetsPriv w p (idx "colGet") ((colGetSpec w).withCost fun _ _ => 30)
  colOtherEnd : MeetsPriv w p (idx "colOtherEnd") ((colOtherEndSpec w).withCost fun _ _ => 55)
  colFirstEnd : MeetsPriv w p (idx "colFirstEnd") ((colFirstEndSpec w).withCost fun _ _ => 25)
  colDeg : MeetsPriv w p (idx "colDeg") ((colDegSpec w).withCost fun _ _ => 25)
  colDictH : MeetsPriv w p (idx "colDictH") ((colDictHSpec w).withCost fun _ _ => 20)
  colEdgeOfColor : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colEdgeOfColor")
    ((colEdgeOfColorSpec w).withCost fun _ _ => 45)
  colMissing : MeetsPriv w p (idx "colMissing") ((colMissingSpec w).withCost fun _ _ => 80)
  colLeast : MeetsPriv w p (idx "colLeast") ((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75)
  colClassCopy : MeetsPriv w p (idx "colClassCopy")
    ((colClassCopySpec w).withCost fun x _ =>
      30 * (if x.2.2.2.2.1 = 0 then (x.2.1.uncolored x.2.2.1).card
            else x.2.1.colorCount x.2.2.1 x.2.2.2.2.1) + 65)
  colSet : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colSet")
    ((colSetSpec w).withCost fun _ _ => 1650)
  colInit : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colInit")
    ((colInitSpec w).withCost fun x _ => 1600 * x.1.m + 190 * x.1.κ + 660)
  colClear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colClear")
    ((colClearSpec w).withCost fun x _ => 865 * x.1.m + 100 * x.1.κ + 870)
  -- Alternating paths (unsynchronized on `coloringDS`, `O(|P| + 1)`)
  altPathTraverse : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathTraverse")
    ((altPathTraverseSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, cap, _, _) := x
      160 * min (G.maxAltPath cfg.κ χ a b x0).length cap + 200)
  altPathFlipBuf : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipBuf")
    ((altPathFlipBufSpec w).withCost fun x _ => 3500 * x.2.2.2.2.1.length + 180)
  altPathFlip : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlip")
    ((altPathFlipSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, _, _) := x
      3500 * (G.maxAltPath cfg.κ χ a b x0).length + 1900)
  -- UCompDS operations (`O(1)` / `O(|bucket|)` / `O(|P|)` / `O(μ)` / `O(m' + κ)`)
  uColSet : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uColSet")
    ((uColSetSpec w).withCost fun _ _ => 2500)
  uFindComponent : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uFindComponent")
    ((uFindComponentSpec w).withCost fun _ _ => 55)
  uMissingColor : MeetsPriv w p (idx "uMissingColor") ((uMissingColorSpec w).withCost fun _ _ => 75)
  uReadComp : MeetsPriv w p (idx "uReadComp") ((uReadCompSpec w).withCost fun _ _ => 95)
  uFanCount : MeetsPriv w p (idx "uFanCount") ((uFanCountSpec w).withCost fun _ _ => 30)
  uEdgesOfColorCopy : MeetsPriv w p (idx "uEdgesOfColorCopy")
    ((uEdgesOfColorCopySpec w).withCost fun x _ =>
      30 * (bucketSet x.2.1.m (ueBucket x.2.1.m x.2.2.2.2.2.1) x.2.2.2.2.2.2.2.1).card + 55)
  altPathFlipBufU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipBufU")
    ((altPathFlipBufUSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 180)
  altPathFlipU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipU")
    ((altPathFlipUSpec w).withCost fun x _ =>
      let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
      5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750)
  uInsertEdge : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uInsertEdge")
    ((uInsertEdgeSpec w).withCost fun _ _ => 860)
  uInsertFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uInsertFan")
    ((uInsertFanSpec w).withCost fun _ _ => 1650)
  uDeleteById : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteById")
    ((uDeleteByIdSpec w).withCost fun _ _ => 1350)
  uDeleteEdge : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteEdge")
    ((uDeleteEdgeSpec w).withCost fun _ _ => 1520)
  uDeleteFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteFan")
    ((uDeleteFanSpec w).withCost fun _ _ => 1570)
  uInit : MeetsPriv w p (idx "uInit") ((uInitSpec w).withCost fun x _ => 1150 * x.1.m + 200)
  uClear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uClear")
    ((uClearSpec w).withCost fun x _ => 990 * x.2.1.m + 30 * x.2.1.κ + 710)
  ds9Init : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "ds9Init")
    ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900)
  ds9Clear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "ds9Clear")
    ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630)
  -- Multigraph `O(μ)` avoiding missing colors & `tag = 2` parallel-edge dictionary wrappers
  uMultiMissingColors : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uMultiMissingColors")
    ((uMultiMissingColorsSpec w).withCost fun x _ => 210 * x.2.2.2.2.2.2.2.1 + 180)
  parLookup : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "parLookup")
    ((parLookupSpec w).withCost fun _ _ => 35)
  parInsert : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "parInsert")
    ((parInsertSpec w).withCost fun _ _ => 35)
  parDelete : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "parDelete")
    ((parDeleteSpec w).withCost fun _ _ => 35)
  -- Uniform random u-fan sampling (`OMeetsE`, `OMeetsP`, `OMeetsTail`)
  uSampleFanE : OMeetsE (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uSampleFan")
    ((uSampleFanSpec w).toOSpec DictState)
    (fun x _ _ => (39 : ENNReal) + 10 * ((2 ^ x.2.2.2.2.2.2.2 : ENNReal) /
      ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ENNReal)))
  uSampleFanP : ∀ R : ℕ, OMeetsP (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uSampleFan")
    (((uSampleFanSpec w).withCost fun _ _ => 39 + R * 10).toOSpec DictState)
    (fun x _ _ => (((2 ^ x.2.2.2.2.2.2.2 - (fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℕ) : ENNReal) /
      (2 ^ x.2.2.2.2.2.2.2 : ENNReal)) ^ R)
  uSampleFanTail : OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uSampleFan")
    ((uSampleFanSpec w).toOSpec DictState)
    (fun x _ _ => 49 * ((2 ^ x.2.2.2.2.2.2.2 : ℝ) / ((fanIdSet x.2.1.m x.2.2.2.2.2.1).card : ℝ)))
    (fun _ _ _ => 1)

private theorem DS9Placed.notHash_det {p : Program} {idx : String → ℕ} (hP : DS9Placed p idx)
    (nm : String) {b : Body String} (hmem : (nm, b) ∈ ds9DetMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false :=
  hP.notHash nm (by
    rw [ds9CoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append]
    exact Or.inl (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩))

private theorem DS9Placed.det_both {p : Program} {idx : String → ℕ} (hP : DS9Placed p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ ds9DetMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨hP.notHash_det nm hmem memSize kMin colorBound keyBound, hP.det nm b hmem⟩

private structure DS9BaseSpecs (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  idxInit : MeetsPriv w p (idx "idxSetInit") (idxSetInitSpec.withCost fun _ _ => 12)
  idxSize : MeetsPriv w p (idx "idxSetSize") (idxSetSizeSpec.withCost fun _ _ => 10)
  idxIns : MeetsPriv w p (idx "idxSetInsert") (idxSetInsertSpec.withCost fun _ _ => 55)
  idxDel : MeetsPriv w p (idx "idxSetDelete") (idxSetDeleteSpec.withCost fun _ _ => 100)
  idxClear : MeetsPriv w p (idx "idxSetClear") (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45)
  vIns : MeetsPriv w p (idx "vsetsInsert") (vsetsInsertSpec.withCost fun _ _ => 130)
  vDel : MeetsPriv w p (idx "vsetsDelete") (vsetsDeleteSpec.withCost fun _ _ => 160)
  vClear : MeetsPriv w p (idx "vsetsClear")
    (vsetsClearSpec.withCost fun x _ => 55 * x.2.totalCard + 115 * x.2.T.card + 100)
  ccInc : MeetsPriv w p (idx "colorCountInc") (colorCountIncSpec.withCost fun _ _ => 140)
  ccDec : MeetsPriv w p (idx "colorCountDec") (colorCountDecSpec.withCost fun _ _ => 140)
  ccClear : MeetsPriv w p (idx "colorCountClear")
    (colorCountClearSpec.withCost fun x _ => 60 * x.1 + 30 * maxCount x.1 x.2.2 + 115)
  zero : MeetsPriv w p (idx "ds9ArrZero") (arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14)
  prep : MeetsPriv w p (idx "ds9DllPrepend") ((dllPrependSpec w).withCost fun _ _ => 65)
  unlink : MeetsPriv w p (idx "ds9DllUnlink") (dllUnlinkSpec.withCost fun _ _ => 95)
  colGet : MeetsPriv w p (idx "colGet") ((colGetSpec w).withCost fun _ _ => 30)
  colOtherEnd : MeetsPriv w p (idx "colOtherEnd") ((colOtherEndSpec w).withCost fun _ _ => 55)
  colFirstEnd : MeetsPriv w p (idx "colFirstEnd") ((colFirstEndSpec w).withCost fun _ _ => 25)
  colDeg : MeetsPriv w p (idx "colDeg") ((colDegSpec w).withCost fun _ _ => 25)
  colDictH : MeetsPriv w p (idx "colDictH") ((colDictHSpec w).withCost fun _ _ => 20)
  colCheckEnds : MeetsPriv w p (idx "colCheckEnds") ((colCheckEndsSpec w).withCost fun _ _ => 50)
  colClearDeg : MeetsPriv w p (idx "colClearDeg") (colClearDegSpec.withCost fun x _ => 65 * x.1.m + 40)
  colMissing : MeetsPriv w p (idx "colMissing") ((colMissingSpec w).withCost fun _ _ => 80)
  colLeast : MeetsPriv w p (idx "colLeast") ((colLeastSpec w).withCost fun x _ => 55 * x.2.2.2.2.length + 75)
  colClassCopy : MeetsPriv w p (idx "colClassCopy")
    ((colClassCopySpec w).withCost fun x _ =>
      30 * (if x.2.2.2.2.1 = 0 then (x.2.1.uncolored x.2.2.1).card
            else x.2.1.colorCount x.2.2.1 x.2.2.2.2.1) + 65)
  colInitEdges : MeetsPriv w p (idx "colInitEdges") ((colInitEdgesSpec w).withCost fun x _ => 170 * x.1.m + 60)
  colInitColors : MeetsPriv w p (idx "colInitColors")
    ((colInitColorsSpec w).withCost fun x _ => 210 * x.1.m + 185 * x.1.κ + 350)
  colInitVSet : MeetsPriv w p (idx "colInitVSet") ((colInitVSetSpec w).withCost fun x _ => 1150 * x.1.m + 140)
  uRestoreOne : MeetsPriv w p (idx "uRestoreCbarOne") ((uRestoreCbarOneSpec w).withCost fun _ _ => 270)
  uReadComp : MeetsPriv w p (idx "uReadComp") ((uReadCompSpec w).withCost fun _ _ => 95)
  uReadOwner : MeetsPriv w p (idx "uReadOwner") ((uReadOwnerSpec w).withCost fun _ _ => 30)
  uSlotEdge : MeetsPriv w p (idx "uSlotMatchEdge") ((uSlotMatchEdgeSpec w).withCost fun _ _ => 85)
  uSlotFan : MeetsPriv w p (idx "uSlotMatchFan") ((uSlotMatchFanSpec w).withCost fun _ _ => 130)
  uWriteRec : MeetsPriv w p (idx "uWriteCompRec") (uWriteCompRecSpec.withCost fun _ _ => 70)
  uAllocId : MeetsPriv w p (idx "uAllocIdRaw") ((uAllocIdRawSpec w).withCost fun _ _ => 75)
  uPushFree : MeetsPriv w p (idx "uPushFreeId") ((uPushFreeIdSpec w).withCost fun _ _ => 55)
  uMissing : MeetsPriv w p (idx "uMissingColor") ((uMissingColorSpec w).withCost fun _ _ => 75)
  uFanCount : MeetsPriv w p (idx "uFanCount") ((uFanCountSpec w).withCost fun _ _ => 30)
  uEdgesCopy : MeetsPriv w p (idx "uEdgesOfColorCopy")
    ((uEdgesOfColorCopySpec w).withCost fun x _ =>
      30 * (bucketSet x.2.1.m (ueBucket x.2.1.m x.2.2.2.2.2.1) x.2.2.2.2.2.2.2.1).card + 55)
  uCopyCbar : MeetsPriv w p (idx "uCopyFirstCbar")
    ((uCopyFirstCbarSpec w).withCost fun x _ => 40 * x.2.2.2.2.2.2.2.2.1 + 90)
  uInit : MeetsPriv w p (idx "uInit") ((uInitSpec w).withCost fun x _ => 1150 * x.1.m + 200)

private theorem ds9_placed_base {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : DS9Placed p idx) :
    DS9BaseSpecs w p idx := by
  have hIdxInit := idxSetInit_meetsPriv (w := w) (hP.idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl))
  have hIdxSize := idxSetSize_meetsPriv (w := w) (hP.idxSet "idxSetSize" _ (by simp [idxSetMod]; rfl))
  have hIdxCap := idxSetCap_meetsPriv (w := w) (hP.idxSet "idxSetCap" _ (by simp [idxSetMod]; rfl))
  have hIdxGet := idxSetGet_meetsPriv (w := w) (hP.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
  have hIdxMem := idxSetMem_meetsPriv (w := w) (hP.idxSet "idxSetMem" _ (by simp [idxSetMod]; rfl))
  have hIdxIns := idxSetInsert_meetsPriv (w := w) (hP.idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl))
  have hIdxDel := idxSetDelete_meetsPriv (w := w) (hP.idxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl))
  have hIdxFill := idxSetFillAll_meetsPriv (w := w) (hP.idxSet "idxSetFillAll" _ (by simp [idxSetMod]; rfl))
  have hIdxClear := idxSetClear_meetsPriv (w := w) (hP.idxSet "idxSetClear" _ (by simp [idxSetMod]; rfl))
  have hVTouch := vsetsTouch_meetsPriv (hP.vsets "vsetsTouch" _ (by simp [vsetsMod]; rfl)) hIdxInit
  have hVIns := vsetsInsert_meetsPriv (hP.vsets "vsetsInsert" _ (by simp [vsetsMod]; rfl)) hIdxCap hIdxIns
  have hVDel := vsetsDelete_meetsPriv (hP.vsets "vsetsDelete" _ (by simp [vsetsMod]; rfl)) hIdxDel
  have hVMem := vsetsMem_meetsPriv (hP.vsets "vsetsMem" _ (by simp [vsetsMod]; rfl)) hIdxMem
  have hVAny := vsetsAny_meetsPriv (hP.vsets "vsetsAny" _ (by simp [vsetsMod]; rfl)) hIdxGet
  have hVFill := vsetsFillAll_meetsPriv (hP.vsets "vsetsFillAll" _ (by simp [vsetsMod]; rfl)) hIdxFill
  have hVClear := vsetsClear_meetsPriv (hP.vsets "vsetsClear" _ (by simp [vsetsMod]; rfl)) hIdxClear
  have hCCLeast := colorCountLeast_meetsPriv (w := w) (hP.cc "colorCountLeast" _ (by simp [colorCountMod]; rfl))
  have hCCInc := colorCountInc_meetsPriv (w := w) (hP.cc "colorCountInc" _ (by simp [colorCountMod]; rfl))
  have hCCDec := colorCountDec_meetsPriv (w := w) (hP.cc "colorCountDec" _ (by simp [colorCountMod]; rfl))
  have hCCClear := colorCountClear_meetsPriv (w := w) (hP.cc "colorCountClear" _ (by simp [colorCountMod]; rfl))
  have hCCFreq := ccInitFreq_meetsPriv (w := w) (hP.cc "ccInitFreq" _ (by simp [colorCountMod]; rfl))
  have hCCSuf := ccInitSuffix_meetsPriv (w := w) (hP.cc "ccInitSuffix" _ (by simp [colorCountMod]; rfl))
  have hCCPlc := ccInitPlace_meetsPriv (w := w) (hP.cc "ccInitPlace" _ (by simp [colorCountMod]; rfl))
  have hCCShf := ccInitShift_meetsPriv (w := w) (hP.cc "ccInitShift" _ (by simp [colorCountMod]; rfl))
  have hCCInit := colorCountInit_meetsPriv (hP.cc "colorCountInit" _ (by simp [colorCountMod]; rfl))
    hCCFreq hCCSuf hCCPlc hCCShf
  have hZero := arrZero_meetsPriv (w := w) (by omega) (hP.dll "ds9ArrZero" _ (by simp [dllMod]; rfl))
  have hPrep := dllPrepend_meetsPriv (w := w) (hP.dll "ds9DllPrepend" _ (by simp [dllMod]; rfl))
  have hUnlink := dllUnlink_meetsPriv (w := w) (by omega) (hP.dll "ds9DllUnlink" _ (by simp [dllMod]; rfl))
  have hDllCopy := dllCopy_meetsPriv (w := w) (by omega) (hP.dll "ds9DllCopy" _ (by simp [dllMod]; rfl))
  have hColAddVert := colAddVert_meetsPriv (w := w) (by omega) (hP.det "colAddVert" _ (by simp [ds9DetMod]; rfl))
  have hColInitVSet := colInitVSet_meetsPriv (w := w) (by omega) (hP.det "colInitVSet" _ (by simp [ds9DetMod]; rfl))
    hVTouch hVFill hVDel
  have hColMissMem := colMissMem_meetsPriv (w := w) (by omega) (hP.det "colMissMem" _ (by simp [ds9DetMod]; rfl)) hVMem
  have hVCopyFirst := vsetsCopyFirst_meetsPriv (w := w) (hP.det "vsetsCopyFirst" _ (by simp [ds9DetMod]; rfl))
  exact {
    idxInit := hIdxInit, idxSize := hIdxSize, idxIns := hIdxIns, idxDel := hIdxDel, idxClear := hIdxClear
    vIns := hVIns, vDel := hVDel, vClear := hVClear
    ccInc := hCCInc, ccDec := hCCDec, ccClear := hCCClear
    zero := hZero, prep := hPrep, unlink := hUnlink
    colGet := colGet_meetsPriv (w := w) (by omega) (hP.det "colGet" _ (by simp [ds9DetMod]; rfl))
    colOtherEnd := colOtherEnd_meetsPriv (w := w) (by omega) (hP.det "colOtherEnd" _ (by simp [ds9DetMod]; rfl))
    colFirstEnd := colFirstEnd_meetsPriv (w := w) (hP.det "colFirstEnd" _ (by simp [ds9DetMod]; rfl))
    colDeg := colDeg_meetsPriv (w := w) (by omega) (hP.det "colDeg" _ (by simp [ds9DetMod]; rfl))
    colDictH := colDictH_meetsPriv (w := w) (by omega) (hP.det "colDictH" _ (by simp [ds9DetMod]; rfl))
    colCheckEnds := colCheckEnds_meetsPriv (w := w) (by omega) (hP.det "colCheckEnds" _ (by simp [ds9DetMod]; rfl))
    colClearDeg := colClearDeg_meetsPriv (w := w) (by omega) (hP.det "colClearDeg" _ (by simp [ds9DetMod]; rfl))
    colMissing := colMissing_meetsPriv (w := w) (by omega) (hP.det "colMissing" _ (by simp [ds9DetMod]; rfl)) hVAny
    colLeast := colLeast_meetsPriv (w := w) (by omega) (hP.det "colLeast" _ (by simp [ds9DetMod]; rfl)) hCCLeast
    colClassCopy := colClassCopy_meetsPriv (w := w) (by omega) (hP.det "colClassCopy" _ (by simp [ds9DetMod]; rfl)) hDllCopy
    colInitEdges := colInitEdges_meetsPriv (w := w) (by omega) (hP.det "colInitEdges" _ (by simp [ds9DetMod]; rfl)) hColAddVert
    colInitColors := colInitColors_meetsPriv (w := w) (by omega) (hP.det "colInitColors" _ (by simp [ds9DetMod]; rfl)) hPrep hCCInit hZero
    colInitVSet := hColInitVSet
    uRestoreOne := uRestoreCbarOne_meetsPriv (hP.det "uRestoreCbarOne" _ (by simp [ds9DetMod]; rfl)) hColMissMem hVIns
    uReadComp := uReadComp_meetsPriv (w := w) (hP.det "uReadComp" _ (by simp [ds9DetMod]; rfl))
    uReadOwner := uReadOwner_meetsPriv (w := w) (hP.det "uReadOwner" _ (by simp [ds9DetMod]; rfl))
    uSlotEdge := uSlotMatchEdge_meetsPriv (w := w) (by omega) (hP.det "uSlotMatchEdge" _ (by simp [ds9DetMod]; rfl))
    uSlotFan := uSlotMatchFan_meetsPriv (w := w) (by omega) (hP.det "uSlotMatchFan" _ (by simp [ds9DetMod]; rfl))
    uWriteRec := uWriteCompRec_meetsPriv (w := w) (by omega) (hP.det "uWriteCompRec" _ (by simp [ds9DetMod]; rfl))
    uAllocId := uAllocIdRaw_meetsPriv (w := w) (by omega) (hP.det "uAllocIdRaw" _ (by simp [ds9DetMod]; rfl))
    uPushFree := uPushFreeId_meetsPriv (w := w) (by omega) (hP.det "uPushFreeId" _ (by simp [ds9DetMod]; rfl))
    uMissing := uMissingColor_meetsPriv (hP.det "uMissingColor" _ (by simp [ds9DetMod]; rfl)) hVAny
    uFanCount := uFanCount_meetsPriv (hP.det "uFanCount" _ (by simp [ds9DetMod]; rfl)) hIdxSize
    uEdgesCopy := uEdgesOfColorCopy_meetsPriv (hP.det "uEdgesOfColorCopy" _ (by simp [ds9DetMod]; rfl)) hDllCopy
    uCopyCbar := uCopyFirstCbar_meetsPriv (w := w) (by omega) (hP.det "uCopyFirstCbar" _ (by simp [ds9DetMod]; rfl)) hVCopyFirst
    uInit := uInit_meetsPriv (w := w) (by omega) (hP.det "uInit" _ (by simp [ds9DetMod]; rfl)) hIdxInit hColInitVSet
  }

private structure DS9ColoringSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  colEdgeOfColor : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colEdgeOfColor")
    ((colEdgeOfColorSpec w).withCost fun _ _ => 45)
  colSet : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colSet")
    ((colSetSpec w).withCost fun _ _ => 1650)
  colInit : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colInit")
    ((colInitSpec w).withCost fun x _ => 1600 * x.1.m + 190 * x.1.κ + 660)
  colClear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colClear")
    ((colClearSpec w).withCost fun x _ => 865 * x.1.m + 100 * x.1.κ + 870)
  altPathTraverse : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathTraverse")
    ((altPathTraverseSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, cap, _, _) := x
      160 * min (G.maxAltPath cfg.κ χ a b x0).length cap + 200)
  altPathFlipBuf : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipBuf")
    ((altPathFlipBufSpec w).withCost fun x _ => 3500 * x.2.2.2.2.1.length + 180)
  altPathFlip : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlip")
    ((altPathFlipSpec w).withCost fun x _ =>
      let (cfg, G, χ, x0, a, b, _, _) := x
      3500 * (G.maxAltPath cfg.κ χ a b x0).length + 1900)

private theorem ds9_placed_coloring {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (B : DS9BaseSpecs w p idx)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    DS9ColoringSpecs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have hdp : dp.Distinct := hP.rdictDistinct
  have hnoO : ∀ nm ∈ ds9NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv memSize kMin colorBound keyBound hnm
  have hEdge := hP.det_both "colEdgeOfColor" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColEdgeOfColor := colEdgeOfColor_omeets (w := w) hdp (by omega) hEdge.1 hEdge.2 isPriv
  have hUnc := hP.det_both "colUncolorEdge" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColUncolor := colUncolorEdge_omeets (w := w) hdp (by omega) hUnc.1 hUnc.2 isPriv
    (B.unlink.toOracle (hnoO "ds9DllUnlink" (by decide)))
    (B.prep.toOracle (hnoO "ds9DllPrepend" (by decide)))
    (B.ccDec.toOracle (hnoO "colorCountDec" (by decide)))
    (B.vIns.toOracle (hnoO "vsetsInsert" (by decide)))
  have hCol := hP.det_both "colColorEdge" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColColor := colColorEdge_omeets (w := w) hdp (by omega) hCol.1 hCol.2 isPriv
    (B.unlink.toOracle (hnoO "ds9DllUnlink" (by decide)))
    (B.prep.toOracle (hnoO "ds9DllPrepend" (by decide)))
    (B.ccInc.toOracle (hnoO "colorCountInc" (by decide)))
    (B.vDel.toOracle (hnoO "vsetsDelete" (by decide)))
  have hSet := hP.det_both "colSet" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColSet := colSet_omeets (w := w) (dp := dp) (by omega) hSet.1 hSet.2 isPriv
    (B.colGet.toOracle (hnoO "colGet" (by decide))) hColUncolor hColColor
  have hInitD := hP.det_both "colInitDict" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColInitDict := colInitDict_omeets (w := w) hdp (by omega) hInitD.1 hInitD.2 isPriv
  have hInit := hP.det_both "colInit" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColInit := colInit_omeets (w := w) (dp := dp) (by omega) hInit.1 hInit.2 isPriv
    (B.colInitEdges.toOracle (hnoO "colInitEdges" (by decide)))
    (B.colInitColors.toOracle (hnoO "colInitColors" (by decide)))
    hColInitDict
    (B.colInitVSet.toOracle (hnoO "colInitVSet" (by decide)))
  have hClear := hP.det_both "colClear" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hColClear := colClear_omeets (w := w) hdp (by omega) hClear.1 hClear.2 isPriv
    (B.vClear.toOracle (hnoO "vsetsClear" (by decide)))
    (B.ccClear.toOracle (hnoO "colorCountClear" (by decide)))
    (B.zero.toOracle (hnoO "ds9ArrZero" (by decide)))
    (B.colClearDeg.toOracle (hnoO "colClearDeg" (by decide)))
  have hTrav := hP.det_both "altPathTraverse" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltTrav := altPathTraverse_omeets (w := w) (dp := dp) (by omega) hTrav.1 hTrav.2 isPriv
    hColEdgeOfColor (B.colOtherEnd.toOracle (hnoO "colOtherEnd" (by decide)))
  have hBuf := hP.det_both "altPathFlipBuf" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltFlipBuf := altPathFlipBuf_omeets (w := w) (dp := dp) (by omega) hBuf.1 hBuf.2 isPriv
    (B.colGet.toOracle (hnoO "colGet" (by decide))) hColSet
  have hFlip := hP.det_both "altPathFlip" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltFlip := altPathFlip_omeets (w := w) (dp := dp) (by omega) hFlip.1 hFlip.2 isPriv
    hColEdgeOfColor (B.colOtherEnd.toOracle (hnoO "colOtherEnd" (by decide))) hColSet
  exact {
    colEdgeOfColor := hColEdgeOfColor
    colSet := hColSet
    colInit := hColInit
    colClear := hColClear
    altPathTraverse := hAltTrav
    altPathFlipBuf := hAltFlipBuf
    altPathFlip := hAltFlip
  }

private structure DS9UCompSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  uColSet : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uColSet")
    ((uColSetSpec w).withCost fun _ _ => 2500)
  uFindComponent : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uFindComponent")
    ((uFindComponentSpec w).withCost fun _ _ => 55)
  altPathFlipBufU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipBufU")
    ((altPathFlipBufUSpec w).withCost fun x _ => 5200 * x.2.2.2.2.2.2.2.1.length + 180)
  altPathFlipU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "altPathFlipU")
    ((altPathFlipUSpec w).withCost fun x _ =>
      let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
      5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750)
  uInsertEdge : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uInsertEdge")
    ((uInsertEdgeSpec w).withCost fun _ _ => 860)
  uInsertFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uInsertFan")
    ((uInsertFanSpec w).withCost fun _ _ => 1650)
  uDeleteById : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteById")
    ((uDeleteByIdSpec w).withCost fun _ _ => 1350)
  uDeleteEdge : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteEdge")
    ((uDeleteEdgeSpec w).withCost fun _ _ => 1520)
  uDeleteFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uDeleteFan")
    ((uDeleteFanSpec w).withCost fun _ _ => 1570)
  uClear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "uClear")
    ((uClearSpec w).withCost fun x _ => 990 * x.2.1.m + 30 * x.2.1.κ + 710)
  ds9Init : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "ds9Init")
    ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900)
  ds9Clear : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "ds9Clear")
    ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630)

private theorem ds9_placed_ucomp {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (B : DS9BaseSpecs w p idx)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    (C : DS9ColoringSpecs w p idx isPriv memSize kMin colorBound keyBound) :
    DS9UCompSpecs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have hdp : dp.Distinct := hP.rdictDistinct
  have hnoO : ∀ nm ∈ ds9NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv memSize kMin colorBound keyBound hnm
  have hLookup10 := rdictLookup_omeets_cost10 (w := w) hdp (p := p) isPriv
  have hSyncOne := hP.det_both "uSyncCbarOne" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUSyncOne := uSyncCbarOne_omeets (w := w) (dp := dp) hSyncOne.1 hSyncOne.2 isPriv
    hLookup10 (B.vIns.toOracle (hnoO "vsetsInsert" (by decide)))
  have hSync := hP.det_both "uSyncCbar" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUSync := uSyncCbar_omeets (w := w) (dp := dp) hSync.1 hSync.2 isPriv
    hUSyncOne (B.vDel.toOracle (hnoO "vsetsDelete" (by decide)))
  have hUCS := hP.det_both "uColSet" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUColSet := uColSet_omeets (w := w) (dp := dp) hUCS.1 hUCS.2 isPriv
    (B.colFirstEnd.toOracle (hnoO "colFirstEnd" (by decide)))
    (B.colOtherEnd.toOracle (hnoO "colOtherEnd" (by decide)))
    C.colSet hUSync
  have hUF := hP.det_both "uFindComponent" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUFind := uFindComponent_omeets (w := w) (dp := dp) hUF.1 hUF.2 isPriv hLookup10
  have hLoops := hP.det_both "altPathFlipBufULoops" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltFlipBufULoops := altPathFlipBufULoops_omeets (w := w) (dp := dp) (by omega)
    hLoops.1 hLoops.2 isPriv hUColSet
  have hBufU := hP.det_both "altPathFlipBufU" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltFlipBufU := altPathFlipBufU_omeets (w := w) (dp := dp) hBufU.1 hBufU.2 isPriv
    (B.colGet.toOracle (hnoO "colGet" (by decide))) hAltFlipBufULoops
  have hFlipU := hP.det_both "altPathFlipU" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hAltFlipU := altPathFlipU_omeets (w := w) (dp := dp) (by omega) hFlipU.1 hFlipU.2 isPriv
    C.colEdgeOfColor (B.colOtherEnd.toOracle (hnoO "colOtherEnd" (by decide))) hUColSet
  have hIEC := hP.det_both "uInsertEdgeCommit" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUInsEdgeCommit := uInsertEdgeCommit_omeets (w := w) hdp (by omega) hIEC.1 hIEC.2 isPriv
    (B.uAllocId.toOracle (hnoO "uAllocIdRaw" (by decide)))
    (B.uWriteRec.toOracle (hnoO "uWriteCompRec" (by decide)))
    (B.prep.toOracle (hnoO "ds9DllPrepend" (by decide)))
    (B.vDel.toOracle (hnoO "vsetsDelete" (by decide)))
  have hIE := hP.det_both "uInsertEdge" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUInsEdge := uInsertEdge_omeets (w := w) hdp hIE.1 hIE.2 isPriv
    (B.colCheckEnds.toOracle (hnoO "colCheckEnds" (by decide)))
    (B.colGet.toOracle (hnoO "colGet" (by decide)))
    C.colEdgeOfColor
    (B.uReadOwner.toOracle (hnoO "uReadOwner" (by decide)))
    (B.uSlotEdge.toOracle (hnoO "uSlotMatchEdge" (by decide)))
    hUInsEdgeCommit
  have hIFC := hP.det_both "uInsertFanCommit" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUInsFanCommit := uInsertFanCommit_omeets (w := w) hdp (by omega) hIFC.1 hIFC.2 isPriv
    (B.uAllocId.toOracle (hnoO "uAllocIdRaw" (by decide)))
    (B.uWriteRec.toOracle (hnoO "uWriteCompRec" (by decide)))
    (B.idxIns.toOracle (hnoO "idxSetInsert" (by decide)))
    (B.vDel.toOracle (hnoO "vsetsDelete" (by decide)))
  have hIF := hP.det_both "uInsertFan" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUInsFan := uInsertFan_omeets (w := w) hdp hIF.1 hIF.2 isPriv
    (B.colCheckEnds.toOracle (hnoO "colCheckEnds" (by decide)))
    (B.colGet.toOracle (hnoO "colGet" (by decide)))
    C.colEdgeOfColor
    (B.uReadOwner.toOracle (hnoO "uReadOwner" (by decide)))
    (B.uSlotFan.toOracle (hnoO "uSlotMatchFan" (by decide)))
    hUInsFanCommit
  have hDelId := hP.det_both "uDeleteById" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUDelById := uDeleteById_omeets (w := w) hdp (by omega) hDelId.1 hDelId.2 isPriv
    (B.uWriteRec.toOracle (hnoO "uWriteCompRec" (by decide)))
    (B.uPushFree.toOracle (hnoO "uPushFreeId" (by decide)))
    (B.unlink.toOracle (hnoO "ds9DllUnlink" (by decide)))
    (B.idxDel.toOracle (hnoO "idxSetDelete" (by decide)))
    (B.uRestoreOne.toOracle (hnoO "uRestoreCbarOne" (by decide)))
  have hDelE := hP.det_both "uDeleteEdge" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUDelEdge := uDeleteEdge_omeets (w := w) (dp := dp) hDelE.1 hDelE.2 isPriv
    (B.uReadOwner.toOracle (hnoO "uReadOwner" (by decide)))
    (B.uSlotEdge.toOracle (hnoO "uSlotMatchEdge" (by decide)))
    hUDelById
  have hDelF := hP.det_both "uDeleteFan" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUDelFan := uDeleteFan_omeets (w := w) (dp := dp) hDelF.1 hDelF.2 isPriv
    (B.uReadOwner.toOracle (hnoO "uReadOwner" (by decide)))
    (B.uSlotFan.toOracle (hnoO "uSlotMatchFan" (by decide)))
    hUDelById
  have hUClr := hP.det_both "uClear" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hUClear := uClear_omeets (w := w) hdp (by omega) hUClr.1 hUClr.2 isPriv
    (B.vClear.toOracle (hnoO "vsetsClear" (by decide)))
    (B.idxClear.toOracle (hnoO "idxSetClear" (by decide)))
    (B.zero.toOracle (hnoO "ds9ArrZero" (by decide)))
  have hDInit := hP.det_both "ds9Init" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hDS9Init := ds9Init_omeets (w := w) (dp := dp) hDInit.1 hDInit.2 isPriv
    C.colInit (B.uInit.toOracle (hnoO "uInit" (by decide)))
  have hDClear := hP.det_both "ds9Clear" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hDS9Clear := ds9Clear_omeets (w := w) (dp := dp) hDClear.1 hDClear.2 isPriv
    hUClear C.colClear
  exact {
    uColSet := hUColSet
    uFindComponent := hUFind
    altPathFlipBufU := hAltFlipBufU
    altPathFlipU := hAltFlipU
    uInsertEdge := hUInsEdge
    uInsertFan := hUInsFan
    uDeleteById := hUDelById
    uDeleteEdge := hUDelEdge
    uDeleteFan := hUDelFan
    uClear := hUClear
    ds9Init := hDS9Init
    ds9Clear := hDS9Clear
  }

/-- Master specification theorem: whenever `ds9CoreMods` is placed into `p` with distinct
dictionary entry points disjoint from `ds9CoreMods`, every Section 9 procedure satisfies its
exact specification under `rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv` for every
`isPriv`, `memSize`, and `kMin`. -/
theorem ds9_placed_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    DS9Specs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have hdp : dp.Distinct := hP.rdictDistinct
  have hnoO : ∀ nm ∈ ds9NoDictNames, p.NoOracle (rdictOracle w dp isPriv) (idx nm) :=
    fun nm hnm => hP.noOracle_of_noDict isPriv memSize kMin colorBound keyBound hnm
  have B := ds9_placed_base hw hP
  have C := ds9_placed_coloring hw hP isPriv B memSize kMin colorBound keyBound
  have U := ds9_placed_ucomp hw hP isPriv B memSize kMin colorBound keyBound C
  have hScan := hP.det_both "uMultiScanLow" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hScanLow := uMultiScanLow_omeets (w := w) hdp (by omega) hScan.1 hScan.2 isPriv
  have hMulti := hP.det_both "uMultiMissingColors" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hMultiMiss := uMultiMissingColors_omeets (w := w) (dp := dp) hMulti.1 hMulti.2 isPriv
    (B.colDeg.toOracle (hnoO "colDeg" (by decide)))
    (B.colDictH.toOracle (hnoO "colDictH" (by decide)))
    (B.uCopyCbar.toOracle (hnoO "uCopyFirstCbar" (by decide)))
    hScanLow
  have hParL := hP.det_both "parLookup" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hParLookup := parLookup_omeets (w := w) hdp (by omega) hParL.1 hParL.2 isPriv
  have hParI := hP.det_both "parInsert" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hParInsert := parInsert_omeets (w := w) hdp (by omega) hParI.1 hParI.2 isPriv
  have hParD := hP.det_both "parDelete" _ (by simp [ds9DetMod]; rfl) memSize kMin colorBound keyBound
  have hParDelete := parDelete_omeets (w := w) hdp (by omega) hParD.1 hParD.2 isPriv
  have hOfSample : (rdictOracle w dp isPriv).call (idx "uSampleFan") = none :=
    rdictOracle_call_of_not_isHash (hP.notHash "uSampleFan" (by
      simp only [ds9CoreMods, linkNames, linkProcs_cons, List.map_append, List.mem_append,
        ds9SampleMod, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inl (Or.inl trivial))))
  have hOfRbm : (rdictOracle w dp isPriv).call (idx "randBelowMask") = none :=
    rdictOracle_call_of_not_isHash (hP.notHash "randBelowMask" (by
      simp only [ds9CoreMods, linkNames, linkProcs_cons, linkProcs_nil, List.map_append,
        List.mem_append, ds9RandLeafMod, List.map_cons, List.mem_cons]
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inl trivial)))))))))
  have hpSample := hP.sample "uSampleFan" _ (by simp [ds9SampleMod]; rfl)
  have hpRbm := hP.randLeaf "randBelowMask" _ (by simp [ds9RandLeafMod]; rfl)
  exact {
    colGet := B.colGet
    colOtherEnd := B.colOtherEnd
    colFirstEnd := B.colFirstEnd
    colDeg := B.colDeg
    colDictH := B.colDictH
    colEdgeOfColor := C.colEdgeOfColor
    colMissing := B.colMissing
    colLeast := B.colLeast
    colClassCopy := B.colClassCopy
    colSet := C.colSet
    colInit := C.colInit
    colClear := C.colClear
    altPathTraverse := C.altPathTraverse
    altPathFlipBuf := C.altPathFlipBuf
    altPathFlip := C.altPathFlip
    uColSet := U.uColSet
    uFindComponent := U.uFindComponent
    uMissingColor := B.uMissing
    uReadComp := B.uReadComp
    uFanCount := B.uFanCount
    uEdgesOfColorCopy := B.uEdgesCopy
    altPathFlipBufU := U.altPathFlipBufU
    altPathFlipU := U.altPathFlipU
    uInsertEdge := U.uInsertEdge
    uInsertFan := U.uInsertFan
    uDeleteById := U.uDeleteById
    uDeleteEdge := U.uDeleteEdge
    uDeleteFan := U.uDeleteFan
    uInit := B.uInit
    uClear := U.uClear
    ds9Init := U.ds9Init
    ds9Clear := U.ds9Clear
    uMultiMissingColors := hMultiMiss
    parLookup := hParLookup
    parInsert := hParInsert
    parDelete := hParDelete
    uSampleFanE := uSampleFan_omeetsE hOfSample hOfRbm hpSample hpRbm
    uSampleFanP := fun R => uSampleFan_omeetsP hOfSample hOfRbm hpSample hpRbm R
    uSampleFanTail := uSampleFan_omeetsTail hOfSample hOfRbm hpSample hpRbm
  }

/-- Non-vacuous concrete instantiation: the standalone linked program `ds9Prog` satisfies
`DS9Specs w ds9Prog ds9Idx isPriv memSize kMin colorBound keyBound` for every word size `w` with `16 < 2 ^ w`,
every private region `isPriv : ℕ → Bool`, and any dictionary parameters `memSize`, `kMin`. -/
theorem ds9Prog_specs {w : ℕ} (hw : 16 < 2 ^ w) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    DS9Specs w ds9Prog ds9Idx isPriv memSize kMin colorBound keyBound :=
  ds9_placed_specs hw ds9Prog_placed isPriv memSize kMin colorBound keyBound

end Vizing.DS9
