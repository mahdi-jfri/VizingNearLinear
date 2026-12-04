module

public import Vizing.DictWrap.CoreProgs
import Mathlib.Tactic

/-!
# Restarting dictionary entry points, module, and unconditional partial correctness (`EntryProgs`)

Defines the five `rdict*` entry points (`rdictInit`, `rdictLookup`, `rdictInsert`, `rdictDelete`,
`rdictClear`), the rebuild routines (`rdictEnsureFast`, `rdictRebuild`), the non-recursive linked
module `rdictMod` / `rdictProgram`, and proves:

1. **Non-recursiveness (`rdictProgram_isNonRecursive`)**: kernel-checked `Program.IsNonRecursive`.
2. **Unconditional partial correctness and private-region isolation**: on every random
   tape `ω` on which a call to any of the five entry points halts (under plain `Runs`), the exact
   same execution runs under `RunsO (Oracle.priv fun a => !isPriv a)` (so it reads and writes only
   inside `isPriv` and satisfies `runsO_priv_complement_frame`), returns the exact answer of
   `rdictModel` (`Vizing/DS9/DictOracle.lean`), updates the wrapper state `RDictHoldsIn` to the
   model's updated `DictState`, and leaves every cell outside `[D, D + rdictMemSize k)` unchanged.
3. **Deterministic fast-path steps**: when `opCount < k / 2 ∧ HDR_FALLBACK = 0`, `rdictLookup`,
   `rdictDelete`, and `rdictInsert` bypass `rdictRebuild` and execute in `O(1)` steps (`≤ B.opConst
   + 200`) under `RunsO (Oracle.priv fun a => !isPriv a)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. Top-level wrapper procedures and non-recursive module -/

/-- Rebuild the dictionary at `D`: enumerate live entries, retry `rdictTryRebuild` until
`HDR_FALLBACK = 0`, and reset `opCount := 0`. -/
wram_def rdictRebuild (fEnumStep fTryReb fResetOp : ℕ) (D) {
  cnt := fEnumStep(D)
  ok := 0
  while ok == 0 {
    ok := fTryReb(D, cnt)
  }
  u := fResetOp(D)
  return 0
}

/-- Ensure the dictionary at `D` is in fast mode with `opCount < k / 2`, rebuilding if not. -/
wram_def rdictEnsureFast (fNeed fReb : ℕ) (D) {
  need := fNeed(D)
  if need {
    u := fReb(D)
  }
  return 0
}

/-- Entry point 1: initialize restarting dictionary at `D` with capacity `k` and width `bWord`. -/
wram_def rdictInit (fSetup fTryCr : ℕ) (D, k, bWord) {
  u := fSetup(D, k, bWord)
  pBuf := D + 16
  ok := 0
  while ok == 0 {
    ok := fTryCr(pBuf, k, bWord)
  }
  return 0
}

/-- Entry point 2: look up `(k1, k2)` in `D`, returning `0` if absent or `v + 1` if present. -/
wram_def rdictLookup (fEns fLkCore : ℕ) (D, k1, k2) {
  u := fEns(D)
  r := fLkCore(D, k1, k2)
  return r
}

/-- Entry point 3: insert `(k1, k2) ↦ val` into `D` and return `0`. -/
wram_def rdictInsert (fEns fInsCore : ℕ) (D, k1, k2, val) {
  u := fEns(D)
  u := fInsCore(D, k1, k2, val)
  return 0
}

/-- Entry point 4: delete `(k1, k2)` from `D` and return `0`. -/
wram_def rdictDelete (fEns fDelCore : ℕ) (D, k1, k2) {
  u := fEns(D)
  u := fDelCore(D, k1, k2)
  return 0
}

/-- Complete restarting dictionary wrapper module (strictly topological: callers before callees). -/
def rdictMod : Module String :=
  ⟨[("rdictInit", fun idx => rdictInit (idx "rdictInitSetup") (idx "rdictTryCreate")),
    ("rdictLookup", fun idx => rdictLookup (idx "rdictEnsureFast") (idx "rdictLookupCore")),
    ("rdictInsert", fun idx => rdictInsert (idx "rdictEnsureFast") (idx "rdictInsertCore")),
    ("rdictDelete", fun idx => rdictDelete (idx "rdictEnsureFast") (idx "rdictDeleteCore")),
    ("rdictClear", fun _ => rdictClear),
    ("rdictEnsureFast", fun idx => rdictEnsureFast (idx "rdictNeedRebuild") (idx "rdictRebuild")),
    ("rdictRebuild", fun idx => rdictRebuild (idx "rdictEnumStep") (idx "rdictTryRebuild")
      (idx "rdictResetOpCount")),
    ("rdictInitSetup", fun _ => rdictInitSetup),
    ("rdictNeedRebuild", fun _ => rdictNeedRebuild),
    ("rdictEnumStep", fun idx => rdictEnumStep (idx "dictEnum")),
    ("rdictResetOpCount", fun _ => rdictResetOpCount),
    ("rdictLookupCore", fun idx => rdictLookupCore (idx "dictLookup")),
    ("rdictDeleteCore", fun idx => rdictDeleteCore (idx "dictDelete")),
    ("rdictInsertCore", fun idx => rdictInsertCore (idx "dictInsert")),
    ("rdictTryCreate", fun idx => rdictTryCreate (idx "dictCreate") (idx "dictClear")),
    ("rdictTryRebuild", fun idx => rdictTryRebuild (idx "dictClear") (idx "dictCreate")
      (idx "dictInsert"))]⟩

/-- Complete module list combining `rdictMod` with `dictModules` (topological order). -/
def rdictModules : List (Module String) := rdictMod :: dictModules

/-- Index map of procedure names in `rdictProgram`. -/
def rdictIdx : String → ℕ := linkIndex rdictModules

/-- Standalone linked WordRAM program containing the restarting dictionary and its backend. -/
def rdictProgram : Program := link rdictModules

/-- `rdictProgram` has no recursion: every procedure calls only strictly higher indices. -/
theorem rdictProgram_isNonRecursive : rdictProgram.IsNonRecursive :=
  progIsNonRecursive_of_bool (by decide)

theorem rdictModules_nodup : (linkNames rdictModules).Nodup := by
  decide

/-- Extract the `RDictProcs` record from any linker index map `idx` with `memSize = rdictMemSize`
and a caller-supplied minimum capacity `kMin` (satisfying `8 * C_fail ≤ kMin ^ 7`). -/
def rdictProcsOfWith (idx : String → ℕ) (kMin : ℕ) : RDictProcs where
  fInit := idx "rdictInit"
  fLookup := idx "rdictLookup"
  fInsert := idx "rdictInsert"
  fDelete := idx "rdictDelete"
  fClear := idx "rdictClear"
  memSize := rdictMemSize
  kMin := kMin

/-- Extract the canonical `RDictProcs` record from any linker index map `idx`, instantiating
`memSize := rdictMemSize` and `kMin := rdictKMin` (`2 ^ 69`, with `8 * C_dictFail ≤ rdictKMin ^ 7`). -/
def rdictProcsOf (idx : String → ℕ) : RDictProcs :=
  rdictProcsOfWith idx rdictKMin

theorem rdictProcs_distinct : (rdictProcsOf rdictIdx).Distinct := by
  unfold RDictProcs.Distinct rdictProcsOf rdictProcsOfWith rdictIdx
  decide

/-! ### 2. Placed wrapper bundle and memory-state predicates -/

/-- Bundle placing all 16 procedures of `rdictMod` in an arbitrary program `p` together with a
verified `DictBackendPriv` for the six `Vizing/Dict` procedures. -/
structure RDictPlaced (w : ℕ) (p : Program) (dp : RDictProcs) where
  fEnsureFast : ℕ
  fRebuild : ℕ
  fInitSetup : ℕ
  fNeedRebuild : ℕ
  fEnumStep : ℕ
  fResetOp : ℕ
  fLookupCore : ℕ
  fDeleteCore : ℕ
  fInsertCore : ℕ
  fTryCreate : ℕ
  fTryRebuild : ℕ
  fCreate : ℕ
  fClear : ℕ
  fLookup : ℕ
  fDelete : ℕ
  fInsert : ℕ
  fEnum : ℕ
  hDistinct : dp.Distinct
  hInit : p.procs[dp.fInit]? = some (rdictInit fInitSetup fTryCreate)
  hLookup : p.procs[dp.fLookup]? = some (rdictLookup fEnsureFast fLookupCore)
  hInsert : p.procs[dp.fInsert]? = some (rdictInsert fEnsureFast fInsertCore)
  hDelete : p.procs[dp.fDelete]? = some (rdictDelete fEnsureFast fDeleteCore)
  hClear : p.procs[dp.fClear]? = some rdictClear
  hEnsureFast : p.procs[fEnsureFast]? = some (rdictEnsureFast fNeedRebuild fRebuild)
  hRebuild : p.procs[fRebuild]? = some (rdictRebuild fEnumStep fTryRebuild fResetOp)
  hInitSetup : p.procs[fInitSetup]? = some rdictInitSetup
  hNeedRebuild : p.procs[fNeedRebuild]? = some rdictNeedRebuild
  hEnumStep : p.procs[fEnumStep]? = some (rdictEnumStep fEnum)
  hResetOp : p.procs[fResetOp]? = some rdictResetOpCount
  hLookupCore : p.procs[fLookupCore]? = some (rdictLookupCore fLookup)
  hDeleteCore : p.procs[fDeleteCore]? = some (rdictDeleteCore fDelete)
  hInsertCore : p.procs[fInsertCore]? = some (rdictInsertCore fInsert)
  hTryCreate : p.procs[fTryCreate]? = some (rdictTryCreate fCreate fClear)
  hTryRebuild : p.procs[fTryRebuild]? = some (rdictTryRebuild fClear fCreate fInsert)
  B : DictBackendPriv w p fCreate fClear fLookup fDelete fInsert fEnum

/-- Memory state predicate: `[D, D + rdictMemSize k)` lies inside `{a < 2 ^ w | isPriv a = true}`
and holds the exact words of `rs.toList D`, with `RDictInv w k bWord rs ds` and `mem` word-valid. -/
structure RDictHoldsIn (w D k bWord : ℕ) (isPriv : ℕ → Bool)
    (rs : RDictState) (ds : Vizing.Dict.DictState) (mem : ℕ → ℕ) : Prop where
  hInv : RDictInv w k bWord rs ds
  hBound : D + rdictMemSize k ≤ 2 ^ w
  hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true
  hList : ListAt mem D (rs.toList D)
  hMem : ∀ a, mem a < 2 ^ w

/-- Memory state predicate for a zeroed `rdictMemSize k`-word private block at `D`. -/
structure RDictZeroIn (w D k : ℕ) (isPriv : ℕ → Bool) (mem : ℕ → ℕ) : Prop where
  hBound : D + rdictMemSize k ≤ 2 ^ w
  hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true
  hZero : ∀ a, D ≤ a → a < D + rdictMemSize k → mem a = 0
  hMem : ∀ a, mem a < 2 ^ w

/-! ### 3. Operational extraction from `MeetsPriv` -/

/-- Extract a single concrete `RunsO (Oracle.priv fun a => !isPriv a)` execution from a
`MeetsPriv` judgment, preserving every cell outside the owned heap `h`. -/
theorem meetsPriv_exec {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {isPriv : ℕ → Bool} (hS : MeetsPriv w p f S) {x : α} {vs : List ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    {h : Heap} {c : ℤ}
    (hpre : S.pre x vs h c) (hin : h.In mem) (hok : h.AddrOkO (fun a => !isPriv a) w)
    (hvs : ∀ v ∈ vs, v < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w) (ω : ℕ → Bool) :
    ∃ body o st' k h' c',
      p.procs[f]? = some body ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω body (startState vs mem pos) () o st' () k ∧
      (S.post x vs o.value * Assn.gc) h' c' ∧
      h'.In st'.mem ∧ h'.AddrOkO (fun a => !isPriv a) w ∧
      (k : ℤ) + c' ≤ c ∧
      (∀ a, h a = none → st'.mem a = mem a) ∧
      (∀ a, st'.mem a < 2 ^ w) := by
  have hO := hS (fun a => !isPriv a)
  unfold OMeets at hO
  simp only [Oracle.priv] at hO
  obtain ⟨body, hproc, ht⟩ := hO
  let hf : Heap := Heap.restrict {a | h a = none} mem
  have hd : h.Disjoint hf := by
    intro a
    by_cases ha : h a = none
    · exact Or.inl ha
    · right; unfold hf Heap.restrict; simp [ha]
  have hun : (h.union hf).In mem := by
    rw [Heap.in_union hd]
    exact ⟨hin, Heap.in_restrict.mpr fun _ _ => rfl⟩
  have hw : WordsOk w (startState vs mem pos) := by
    refine ⟨fun i => ?_, hmem⟩
    simp only [startState]
    by_cases hi : i < vs.length
    · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.two_pow_pos w
  obtain ⟨o, st', ⟨⟩, k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht x vs () (startState vs mem pos) () ω h hf c
      (Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial⟩, hpre⟩) hd hun hok hw
  have hmem' : ∀ a, st'.mem a < 2 ^ w := (RunsO.wordsOk hrun hw).1.2
  have hpres : ∀ a, h a = none → st'.mem a = mem a := fun a ha => by
    have hf_in : hf.In st'.mem := ((Heap.in_union hd').mp hin').2
    exact hf_in a (mem a) (Heap.restrict_apply_of_mem ha)
  have hq' : (S.post x vs o.value * Assn.gc) h' c' := by
    dsimp only [Spec.toOSpec] at hq
    rw [mul_assoc] at hq
    exact (Assn.pure_mul_apply.mp hq).2
  exact ⟨body, o, st', k, h', c', hproc, hrun, hq', ((Heap.in_union hd').mp hin').1, hok', hk,
    hpres, hmem'⟩

/-- Build the owned heap of a contiguous list `xs` at `[base, base + xs.length)` inside `isPriv`. -/
theorem exists_list_heap_priv {w base : ℕ} {isPriv : ℕ → Bool} {xs : List ℕ} {mem : ℕ → ℕ}
    (hat : ListAt mem base xs) (hbd : base + xs.length ≤ 2 ^ w)
    (hpriv : ∀ a, base ≤ a → a < base + xs.length → isPriv a = true) :
    ∃ h : Heap, Assn.list base xs h 0 ∧ h.In mem ∧ h.AddrOkO (fun a => !isPriv a) w ∧
      ∀ a, (a < base ∨ base + xs.length ≤ a) → h a = none := by
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hat hbd
  refine ⟨h, hl, hin, fun a v ha => ⟨hok a v ha, ?_⟩, fun a hout => ?_⟩
  · have hmem := Assn.list_dom hl (b := a) (by simp [ha])
    simp [hpriv a hmem.1 hmem.2]
  · by_contra hne
    have hmem := Assn.list_dom hl (b := a) hne
    omega

/-- Extract `ListAt` from `(Assn.list base xs * Assn.gc) h' c'` and `h'.In mem`. -/
theorem listAt_of_list_mul_gc {base : ℕ} {xs : List ℕ} {h' : Heap} {c' : ℤ} {mem : ℕ → ℕ}
    (h : (Assn.list base xs * Assn.gc) h' c') (hin : h'.In mem) : ListAt mem base xs := by
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, _, hl, _⟩ := h
  exact Assn.listAt_of_list hl ((Heap.in_union hd).mp hin).1

/-- Extract `0 ≤ c'` from `(Assn.list base xs * Assn.gc) h' c'`. -/
theorem nonneg_of_list_mul_gc {base : ℕ} {xs : List ℕ} {h' : Heap} {c' : ℤ}
    (h : (Assn.list base xs * Assn.gc) h' c') : 0 ≤ c' := by
  obtain ⟨_, _, c₁, c₂, _, _, rfl, hl, hgc⟩ := h
  have hc₁ : 0 ≤ c₁ := Assn.noDebt_list base xs _ _ hl
  have hc₂ : 0 ≤ c₂ := hgc
  omega

/-- Extract `ListAt` and `0 ≤ c'` from `(rs.toAssn D * Assn.gc) h' c'`. -/
theorem listAt_of_rdict_mul_gc {D : ℕ} {rs : RDictState} (hwf : rs.WF) {h' : Heap} {c' : ℤ}
    {mem : ℕ → ℕ} (h : (rs.toAssn D * Assn.gc) h' c') (hin : h'.In mem) :
    ListAt mem D (rs.toList D) ∧ 0 ≤ c' := by
  rw [rs.toAssn_eq_list hwf D] at h
  exact ⟨listAt_of_list_mul_gc h hin, nonneg_of_list_mul_gc h⟩

/-- Helper: if a plain `Runs` execution agrees with a `RunsO (Oracle.priv forbid)` execution
on the same statement and starting state, their outcomes, final states, and costs coincide. -/
theorem runs_eq_of_runsO_priv {forbid : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {o₁ o₂ : Outcome} {st₁ st₂ : State} {c₁ c₂ : ℕ}
    (h1 : Runs w p ω s st o₁ st₁ c₁)
    (h2 : RunsO (Oracle.priv forbid) w p ω s st () o₂ st₂ () c₂) :
    o₁ = o₂ ∧ st₁ = st₂ ∧ c₁ = c₂ := by
  obtain ⟨fuel, hf⟩ := h2
  exact h1.det ⟨fuel, execO_priv_to_exec hf⟩

/-! ### 4. Step-level `RunsO` lemmas for deterministic wrappers (`rdictClear`, cores) -/

/-- Helper predicate: a statement ends in a top-level `ret` (so it can never complete with
outcome `.normal`). -/
private def stmtEndsRet : Stmt → Prop
  | .ret _ => True
  | .seq _ t => stmtEndsRet t
  | _ => False

private theorem runsO_ne_normal_of_endsRet {forbid : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} (hs : stmtEndsRet s) {st₀ st₁ : State} {o₁ : Outcome} {c₁ : ℕ}
    (hr : RunsO (Oracle.priv forbid) w p ω s st₀ () o₁ st₁ () c₁) : o₁ ≠ .normal := by
  induction s generalizing st₀ o₁ c₁ with
  | ret e =>
    intro ho; subst ho
    obtain ⟨_, _, hne, _, _, _⟩ := runsO_ret_iff.mp hr; cases hne
  | seq s t _ iht =>
    intro ho; subst ho
    rcases runsO_seq_iff.mp hr with ⟨_, _, _, hne, _⟩ | ⟨_, _, _, _, _, hr2, _⟩
    · cases hne
    · exact iht hs hr2 rfl
  | _ => exact False.elim hs

/-- `rdictClear` zeroes `[D, D + rdictMemSize k)` in `≤ 16 * rdictMemSize k + 40` steps under
`RunsO (Oracle.priv fun a => !isPriv a)`. -/
theorem rdictClear_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState} {mem : ℕ → ℕ}
    (hH : RDictHoldsIn w D k bWord isPriv rs ds mem) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ st' c,
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictClear (startState [D] mem pos) ()
        (.returned 0) st' () c ∧
      c ≤ 16 * rdictMemSize k + 40 ∧
      RDictZeroIn w D k isPriv st'.mem ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) := by
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  subst hk_eq
  have hlen : (rs.toList D).length = rdictMemSize rs.k := rs.toList_length hInv.hWF D
  obtain ⟨h, hl, hin, hok, hdom⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hget0 : (rs.toList D).getD 0 0 = rs.k := rfl
  have hpre : ((rdictClearSpec w).withCost fun x _ => 16 * rdictMemSize x.1 + 40).pre
      (rs.k, rs.toList D) [D] h (16 * rdictMemSize rs.k + 40) := by
    refine ⟨h, Heap.empty, 0, _, Heap.disjoint_empty_right h, (Heap.union_empty h).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hlen, hget0,
      hInv.hParams.2.2.1, hInv.hParams.2.1⟩, hl⟩⟩
  obtain ⟨body, o, st', c, h', c', hproc, hrun, hq, hin', _, hc, hpres, hmem'⟩ :=
    meetsPriv_exec (rdictClear_meetsPriv R.hClear) hpre hin hok (by simp [hD_lt]) hH.hMem ω
  rw [R.hClear] at hproc; injection hproc with hbody; subst hbody
  obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hpost, hgc⟩ := hq
  obtain ⟨D', hpost'⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hDeq, hv0⟩, hl'⟩ := Assn.pure_mul_apply.mp hpost'
  injection hDeq with hD_eq; subst hD_eq
  have hc1 : 0 ≤ c1 := Assn.noDebt_list D _ _ _ hl'
  have hc2 : 0 ≤ c2 := hgc
  have hat' : ListAt st'.mem D (List.replicate (rdictMemSize rs.k) 0) :=
    Assn.listAt_of_list hl' ((Heap.in_union hd).mp hin').1
  have ho_eq : o = .returned 0 := by
    cases o with
    | returned v => dsimp only [Outcome.value] at hv0; subst hv0; rfl
    | normal =>
      exact False.elim (runsO_ne_normal_of_endsRet (by unfold rdictClear stmtEndsRet; trivial) hrun rfl)
  subst ho_eq
  refine ⟨st', c, hrun, by omega, ⟨hH.hBound, hH.hPriv, fun a ha1 ha2 => ?_, hmem'⟩,
    fun a hout => hpres a (hdom a (by omega))⟩
  have h1 := hat' (a - D) (by simp; omega)
  simp only [List.getElem_replicate, show D + (a - D) = a by omega] at h1
  exact h1

/-! ### 5. Unconditional partial correctness on every halting tape -/

/-- Helper for the `while ok == 0 { ok := fTryCr(pBuf, k, bWord) }` loop inside `rdictInit`:
for ANY halting `Runs` execution starting from a zeroed `dictMemSize k`-word buffer at `D + 16`,
it runs identically under `RunsO (Oracle.priv fun a => !isPriv a)`, exits with `ok = 1`, and leaves
a fast `DictFullInv` empty dictionary at `D + 16` without touching cells outside `[D + 16, D + 16 +
dictMemSize k)`. -/
private theorem rdictInit_loop_partial {w D k bWord fTryCr : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {K_tc : ℕ}
    (hTryCr : MeetsPriv w p fTryCr ((rdictTryCreateSpec w).withCost fun x _ => K_tc * (x.1 + 1)))
    (hParams : RDictParamsOk w k bWord) (hD_bd : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (ω : ℕ → Bool) :
    ∀ (c : ℕ) (st : State) (o : Outcome) (st' : State),
      st.regs 1 = k → st.regs 2 = bWord → st.regs 4 = D + roffBuf → st.regs 5 = 0 →
      (∀ r, st.regs r < 2 ^ w) → (∀ a, st.mem a < 2 ^ w) →
      ListAt st.mem (D + roffBuf) (List.replicate (dictMemSize k) 0) →
      Runs w p ω (.loop (.bin .eq (.reg 5) (.const 0))
        (.call 5 fTryCr [.reg 4, .reg 1, .reg 2])) st o st' c →
      o = .normal ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.loop (.bin .eq (.reg 5) (.const 0))
          (.call 5 fTryCr [.reg 4, .reg 1, .reg 2])) st () o st' () c ∧
      (∀ a, (a < D + roffBuf ∨ D + roffBuf + dictMemSize k ≤ a) → st'.mem a = st.mem a) ∧
      (∀ a, st'.mem a < 2 ^ w) ∧
      ∃ ms : DictMemState,
        DictFullInv w k ms Vizing.Dict.DictState.empty ∧
        ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        ms.hdr.getD HDR_POOLLEN 0 = 0 ∧
        ListAt st'.mem (D + roffBuf) ms.toList := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro st o st' hr1 hr2 hr4 hr5 hregs hmem hzero hrun
  have h1w : 1 < 2 ^ w := by have := hParams.2.1; omega
  have hcond_eval : Expr.eval w st (.bin .eq (.reg 5) (.const 0)) = some 1 := by
    simp [Expr.eval, hr5, BinOp.eval, h1w]
  have hcond_evalO : Expr.evalOut w (fun a => !isPriv a) st (.bin .eq (.reg 5) (.const 0)) = some 1 := by
    simp [Expr.evalOut, hr5, BinOp.eval, h1w]
  -- Extract the first iteration from `runs_loop_iff`
  rcases runs_loop_iff.mp hrun with ⟨he0, _, _, _⟩ | ⟨v, u, c1, he, _, hbody, _, _⟩ |
      ⟨v, st1, c1, c2, he, hvne, hbody, htail, hc_eq⟩
  · rw [hcond_eval] at he0; cases he0
  · -- Body is `.call`, which never returns `.returned`
    obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hbody
    cases hret
  · rw [hcond_eval] at he; injection he with hv1; subst hv1
    -- Execute `fTryCr(D + 16, k, bWord)` via `MeetsPriv`!
    have hbd_buf : D + roffBuf + (List.replicate (dictMemSize k) 0).length ≤ 2 ^ w := by
      simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at hD_bd ⊢; omega
    obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv hzero hbd_buf
      (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
        (by simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at ha2 ⊢; omega))
    have hpre : ((rdictTryCreateSpec w).withCost fun x _ => K_tc * (x.1 + 1)).pre
        (k, bWord) [D + roffBuf, k, bWord] h0 (K_tc * (k + 1)) := by
      refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      exact (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hParams⟩, hl0⟩⟩
    obtain ⟨body, o1, st1', c1', h1', c1_rem, hproc, hrunO_call, hq1, hin1', _, _, hpres1, hmem1'⟩ :=
      meetsPriv_exec hTryCr hpre hin0 hok0
        (by simp [← hr4, ← hr1, ← hr2, hregs]) hmem ω
    have hcallO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 5 fTryCr [.reg 4, .reg 1, .reg 2]) st () .normal
        { st1' with regs := Function.update st.regs 5 o1.value } () (argsSize [.reg 4, .reg 1, .reg 2] + c1' + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D + roffBuf, k, bWord], body, o1, st1', c1',
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hr4, hr1, hr2], hproc, hrunO_call, rfl, rfl, rfl⟩
    obtain ⟨_, hst1_eq, hc1_eq⟩ := runs_eq_of_runsO_priv hbody hcallO
    subst hst1_eq hc1_eq
    have hval1_lt : o1.value < 2 ^ w := (RunsO.wordsOk hrunO_call
      ⟨fun i => by simp only [startState]; rcases i with _ | _ | _ | _ <;> simp [← hr4, ← hr1, ← hr2, hregs],
       hmem⟩).2
    -- Unpack `rdictTryCreateSpec.post`
    obtain ⟨h1a, h1b, c1a, c1b, hd1, rfl, _, hpost1, _⟩ := hq1
    obtain ⟨pBuf', hpost1'⟩ := (Assn.iSup_apply _ _ _).mp hpost1
    obtain ⟨⟨hargs1, hv01⟩, hbranch⟩ := Assn.pure_mul_apply.mp hpost1'
    injection hargs1 with hpBuf_eq; subst hpBuf_eq
    rcases hv01 with hv0 | hv1
    · -- `o1.value = 0`: buffer is zeroed again, loop continues by IH!
      rw [hv0] at hbranch htail hcallO
      simp only [zero_ne_one, ↓reduceIte] at hbranch
      have hzero1 : ListAt st1'.mem (D + roffBuf) (List.replicate (dictMemSize k) 0) :=
        Assn.listAt_of_list hbranch ((Heap.in_union hd1).mp hin1').1
      have hregs1 : ∀ r, (Function.update st.regs 5 0) r < 2 ^ w := fun r => by
        by_cases hr : r = 5
        · subst hr; simp
        · simpa [Function.update_of_ne hr] using hregs r
      have hc2_lt : c2 < c := by omega
      obtain ⟨ho, htailO, hpres2, hmem2, ms, hFull, hfb0, hpl0, hlist⟩ :=
        ih c2 hc2_lt { st1' with regs := Function.update st.regs 5 0 } o st'
          (by simp [hr1]) (by simp [hr2]) (by simp [hr4]) (by simp)
          hregs1 hmem1' hzero1 htail
      refine ⟨ho, ?_, fun a ha => (hpres2 a ha).trans (hpres1 a (hdom0 a (by simpa using ha))),
        hmem2, ms, hFull, hfb0, hpl0, hlist⟩
      exact runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, _, (), _, _, hcond_evalO, by omega,
        hcallO, htailO, hc_eq⟩))
    · -- `o1.value = 1`: loop terminates immediately on next check!
      rw [hv1] at hbranch htail hcallO
      simp only [↓reduceIte] at hbranch
      obtain ⟨ms, hms_post⟩ := (Assn.iSup_apply _ _ _).mp hbranch
      obtain ⟨⟨hFull, hfb0, hpl0⟩, hms_assn⟩ := Assn.pure_mul_apply.mp hms_post
      rw [DictMemState.toAssn_eq_list hFull.1.hwf (D + roffBuf)] at hms_assn
      have hlist1 : ListAt st1'.mem (D + roffBuf) ms.toList :=
        Assn.listAt_of_list hms_assn ((Heap.in_union hd1).mp hin1').1
      have hcond0 : Expr.eval w { st1' with regs := Function.update st.regs 5 1 }
          (.bin .eq (.reg 5) (.const 0)) = some 0 := by
        simp [Expr.eval, BinOp.eval]
      have hcond0O : Expr.evalOut w (fun a => !isPriv a)
          { st1' with regs := Function.update st.regs 5 1 }
          (.bin .eq (.reg 5) (.const 0)) = some 0 := by
        simp [Expr.evalOut, BinOp.eval]
      rcases runs_loop_iff.mp htail with ⟨_, rfl, rfl, hc2_eq⟩ | ⟨v', _, _, he', hv', _, _, _⟩ |
          ⟨v', _, _, _, he', hv', _, _, _⟩
      · have htailO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
            (.loop (.bin .eq (.reg 5) (.const 0)) (.call 5 fTryCr [.reg 4, .reg 1, .reg 2]))
            { st1' with regs := Function.update st.regs 5 1 } () .normal
            { st1' with regs := Function.update st.regs 5 1 } () c2 :=
          runsO_loop_iff.mpr (Or.inl ⟨hcond0O, rfl, rfl, rfl, hc2_eq⟩)
        exact ⟨rfl, runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, _, (), _, _, hcond_evalO, by omega,
          hcallO, htailO, hc_eq⟩)),
          fun a ha => hpres1 a (hdom0 a (by simpa using ha)), hmem1', ms, hFull, hfb0, hpl0, hlist1⟩
      · rw [hcond0] at he'; injection he' with hv0'; exact absurd hv0'.symm hv'
      · rw [hcond0] at he'; injection he' with hv0'; exact absurd hv0'.symm hv'

/-- **Unconditional partial correctness (`rdictInit`)**: on every random tape `ω` on which `rdictInit(D, k, bWord)` halts
under plain `Runs`, it runs identically under `RunsO (Oracle.priv fun a => !isPriv a)` (reading
and writing only inside `isPriv`), returns `0`, establishes `RDictHoldsIn` for `DictState.empty`
with `opCount = 0` and `HDR_FALLBACK = 0`, and leaves every cell outside `[D, D + rdictMemSize k)`
unchanged. -/
theorem rdictInit_partial_correct {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {mem : ℕ → ℕ}
    (hParams : RDictParamsOk w k bWord) (hb_lt : bWord < 2 ^ w)
    (hZ : RDictZeroIn w D k isPriv mem) {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictInit R.fInitSetup R.fTryCreate)
      (startState [D, k, bWord] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictInit R.fInitSetup R.fTryCreate)
      (startState [D, k, bWord] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState,
      RDictHoldsIn w D k bWord isPriv rs' Vizing.Dict.DictState.empty st'.mem ∧
      rs'.opCount = 0 ∧ rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 := by
  have hD_lt : D < 2 ^ w := by have := hZ.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hk_lt : k < 2 ^ w := hParams.k_lt
  have h16_lt : 16 < 2 ^ w := by have := hParams.2.1; omega
  have hD16_lt : D + 16 < 2 ^ w := by
    have := hZ.hBound; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at this; omega
  -- Step 1: `u := fSetup(D, k, bWord)`
  have hzero_list : ListAt mem D (List.replicate (rdictMemSize k) 0) := fun i hi => by
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    exact hZ.hZero (D + i) (by omega) (by omega)
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hzero_list
    (by simpa using hZ.hBound) (fun a ha1 ha2 => hZ.hPriv a ha1 (by simpa using ha2))
  have hpre_s : ((rdictInitSetupSpec w).withCost fun _ _ => 120).pre
      (k, bWord) [D, k, bWord] h0 120 := by
    refine ⟨h0, Heap.empty, 0, 120, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by omega, ?_, rfl, rfl⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hParams⟩, hl0⟩⟩
  obtain ⟨bodyS, oS, stS, cS, hS', _, hprocS, hrunOS, hqS, hinS, _, _, hpresS, hmemS⟩ :=
    meetsPriv_exec (rdictInitSetup_meetsPriv R.hInitSetup) hpre_s hin0 hok0
      (by simp [hD_lt, hk_lt, hb_lt]) hZ.hMem ω
  -- Unpack `rdictInit` body using `runs_seq_iff`
  unfold rdictInit at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallS, _, _⟩ | ⟨st1, c1, c_rest1, hcallS, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallS; cases hret
  have hcallOS : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fInitSetup [.reg 0, .reg 1, .reg 2])
      (startState [D, k, bWord] mem pos) () .normal
      { stS with regs := Function.update (startState [D, k, bWord] mem pos).regs 3 oS.value } ()
      (argsSize [.reg 0, .reg 1, .reg 2] + cS + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D, k, bWord], bodyS, oS, stS, cS,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], hprocS, hrunOS, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallS hcallOS
  -- Extract postcondition of `rdictInitSetup`: header + zeroed buf + zeroed o1, o2, ov
  obtain ⟨hSa, hSb, cSa, cSb, hdS, rfl, _, hpostS, _⟩ := hqS
  obtain ⟨D', hpostS'⟩ := (Assn.iSup_apply _ _ _).mp hpostS
  simp only [mul_assoc] at hpostS'
  obtain ⟨⟨hargsS, hoS0⟩, hmem_atoms⟩ := Assn.pure_mul_apply.mp hpostS'
  injection hargsS with hDeq; subst hDeq
  have hinSa : hSa.In stS.mem := ((Heap.in_union hdS).mp hinS).1
  obtain ⟨hShdr, hS1234, _, _, hdShdr, hEq1, _, hShdr_a, hS1234_a⟩ := hmem_atoms
  obtain ⟨hSbuf, hS123, _, _, hdSbuf, hEq2, _, hSbuf_a, hS123_a⟩ := hS1234_a
  obtain ⟨hSk1, hS12, _, _, hdSk1, hEq3, _, hSk1_a, hS12_a⟩ := hS123_a
  obtain ⟨hSk2, hSv, _, _, hdSk2, hEq4, _, hSk2_a, hSv_a⟩ := hS12_a
  rw [hEq1] at hinSa
  have hinHdr : hShdr.In stS.mem := ((Heap.in_union hdShdr).mp hinSa).1
  have hin1234 : hS1234.In stS.mem := ((Heap.in_union hdShdr).mp hinSa).2
  rw [hEq2] at hin1234
  have hinBuf : hSbuf.In stS.mem := ((Heap.in_union hdSbuf).mp hin1234).1
  have hin123 : hS123.In stS.mem := ((Heap.in_union hdSbuf).mp hin1234).2
  rw [hEq3] at hin123
  have hinK1 : hSk1.In stS.mem := ((Heap.in_union hdSk1).mp hin123).1
  have hin12 : hS12.In stS.mem := ((Heap.in_union hdSk1).mp hin123).2
  rw [hEq4] at hin12
  have hinK2 : hSk2.In stS.mem := ((Heap.in_union hdSk2).mp hin12).1
  have hinV : hSv.In stS.mem := ((Heap.in_union hdSk2).mp hin12).2
  have hatHdr : ListAt stS.mem D [k, bWord, 0, 0, D + roffBuf, D + roffK1 k, D + roffK2 k,
      D + roffV k, 0, 0, 0, 0, 0, 0, 0, 0] := Assn.listAt_of_list hShdr_a hinHdr
  have hatBuf : ListAt stS.mem (D + roffBuf) (List.replicate (dictMemSize k) 0) :=
    Assn.listAt_of_list hSbuf_a hinBuf
  have hatK1 : ListAt stS.mem (D + roffK1 k) (List.replicate k 0) := Assn.listAt_of_list hSk1_a hinK1
  have hatK2 : ListAt stS.mem (D + roffK2 k) (List.replicate k 0) := Assn.listAt_of_list hSk2_a hinK2
  have hatV : ListAt stS.mem (D + roffV k) (List.replicate k 0) := Assn.listAt_of_list hSv_a hinV
  -- Step 2: `pBuf := D + 16; ok := 0`
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, ha1, _, _⟩ | ⟨st2, ca1, c_rest2, ha1, hrest2, hc2⟩
  · obtain ⟨_, _, hret, _, _⟩ := runs_assign_iff.mp ha1; cases hret
  obtain ⟨v1, he1, _, rfl, rfl⟩ := runs_assign_iff.mp ha1
  have he1_val : v1 = D + 16 := by
    simp [Expr.eval, startState, BinOp.eval, h16_lt, hD16_lt] at he1; exact he1.symm
  subst he1_val
  let st1S : State :=
    { stS with regs := Function.update (startState [D, k, bWord] mem pos).regs 3 oS.value }
  let st2S : State := { st1S with regs := Function.update st1S.regs 4 (D + 16) }
  let st3S : State := { st2S with regs := Function.update st2S.regs 5 0 }
  have ha1O : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 4 (.bin .add (.reg 0) (.const 16))) st1S () .normal st2S ()
      ((.bin .add (.reg 0) (.const 16) : Expr).size + 1) :=
    runsO_assign_iff.mpr ⟨D + 16, by simp [Expr.evalOut, st1S, startState, BinOp.eval, h16_lt, hD16_lt],
      rfl, rfl, rfl, rfl⟩
  rcases runs_seq_iff.mp hrest2 with ⟨_, _, ha2, _, _⟩ | ⟨st3, ca2, c_rest3, ha2, hrest3, hc3⟩
  · obtain ⟨_, _, hret, _, _⟩ := runs_assign_iff.mp ha2; cases hret
  obtain ⟨v2, he2, _, rfl, rfl⟩ := runs_assign_iff.mp ha2
  have he2_val : v2 = 0 := by simp [Expr.eval] at he2; exact he2.symm
  subst he2_val
  have ha2O : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 5 (.const 0)) st2S () .normal st3S () ((Expr.const 0).size + 1) :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  -- Step 3: `while ok == 0 { ok := fTryCr(pBuf, k, bWord) }; return 0`
  have hregs3 : ∀ r, st3S.regs r < 2 ^ w := fun r => by
    rcases r with _ | _ | _ | _ | _ | _ | r <;>
      simp [st3S, st2S, st1S, startState, hD_lt, hk_lt, hb_lt, hoS0, hD16_lt]
  rcases runs_seq_iff.mp hrest3 with ⟨_, _, hlp, _, _⟩ | ⟨st4, clp, cret, hlp, hret, hc4⟩
  · have ⟨hnorm, _⟩ := rdictInit_loop_partial (rdictTryCreate_meetsPriv R.hTryCreate R.B)
      hParams hZ.hBound hZ.hPriv ω _ st3S _ _ (by simp [st3S, st2S, st1S, startState])
      (by simp [st3S, st2S, st1S, startState])
      (by simp [st3S, st2S, roffBuf, RDICT_HDR_SIZE]) (by simp [st3S]) hregs3 hmemS hatBuf hlp
    cases hnorm
  obtain ⟨_, hlpO, hpresL, hmemL, ms, hFull, hfb0, hpl0, hlistMs⟩ :=
    rdictInit_loop_partial (rdictTryCreate_meetsPriv R.hTryCreate R.B)
      hParams hZ.hBound hZ.hPriv ω clp st3S .normal st4
      (by simp [st3S, st2S, st1S, startState]) (by simp [st3S, st2S, st1S, startState])
      (by simp [st3S, st2S, roffBuf, RDICT_HDR_SIZE]) (by simp [st3S]) hregs3 hmemS hatBuf hlp
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval] at her; exact her.symm
  subst hvr0
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) st' ()
      (.returned 0) st' () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  -- Assemble `RunsO` for all of `rdictInit`
  have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictInit R.fInitSetup R.fTryCreate) (startState [D, k, bWord] mem pos) ()
      (.returned 0) st' () c := by
    unfold rdictInit
    rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOS, ?_, rfl⟩)
    rw [hc2]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, ha1O, ?_, rfl⟩)
    rw [hc3]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, ha2O, ?_, rfl⟩)
    rw [hc4]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hlpO, hretO, rfl⟩)
  -- Assemble `RDictState` and `RDictHoldsIn`
  let rs' : RDictState :=
    { k := k, bWord := bWord, opCount := 0, outVal := 0, ms := ms,
      o1 := List.replicate k 0, o2 := List.replicate k 0, ov := List.replicate k 0 }
  have hWF' : rs'.WF := ⟨hFull.1.hwf, by simp [rs'], by simp [rs'], by simp [rs']⟩
  have hInv' : RDictInv w k bWord rs' Vizing.Dict.DictState.empty :=
    ⟨rfl, rfl, hb_lt, hParams, hWF', hFull, Nat.zero_le _,
      by change ms.hdr.getD HDR_POOLLEN 0 ≤ k / 2 + 0; omega,
      ⟨[], List.nodup_nil, Nat.zero_le _, fun _ h => absurd rfl h⟩⟩
  have hlist' : ListAt st'.mem D (rs'.toList D) := by
    have listAt_append : ∀ {m : ℕ → ℕ} {b : ℕ} {xs ys : List ℕ},
        ListAt m b xs → ListAt m (b + xs.length) ys → ListAt m b (xs ++ ys) := by
      intro m b xs ys hx hy i hi
      by_cases h : i < xs.length
      · rw [List.getElem_append_left h]; exact hx i h
      · rw [List.getElem_append_right (by omega)]
        have h' := hy (i - xs.length) (by simp at hi; omega)
        rwa [show b + xs.length + (i - xs.length) = b + i by omega] at h'
    have hatHdr' : ListAt st'.mem D (rs'.hdrList D) := fun i hi => by
      have hi16 : i < RDICT_HDR_SIZE := by simpa [RDictState.hdrList_length] using hi
      rw [hpresL (D + i) (Or.inl (by unfold roffBuf; omega))]
      exact hatHdr i hi16
    have hatK1' : ListAt st'.mem (D + roffK1 k) (List.replicate k 0) := fun i hi => by
      rw [hpresL (D + roffK1 k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
      exact hatK1 i hi
    have hatK2' : ListAt st'.mem (D + roffK2 k) (List.replicate k 0) := fun i hi => by
      rw [hpresL (D + roffK2 k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
      exact hatK2 i hi
    have hatV' : ListAt st'.mem (D + roffV k) (List.replicate k 0) := fun i hi => by
      rw [hpresL (D + roffV k + i) (Or.inr (by unfold roffBuf roffV; omega))]
      exact hatV i hi
    have hms_len : ms.toList.length = dictMemSize k := DictMemState.toList_length hFull.1.hwf
    have h12 : ListAt st'.mem D (rs'.hdrList D ++ ms.toList) :=
      listAt_append hatHdr' (by simpa [RDictState.hdrList_length, roffBuf] using hlistMs)
    have h123 : ListAt st'.mem D (rs'.hdrList D ++ ms.toList ++ rs'.o1) :=
      listAt_append h12 (by
        simpa [List.length_append, RDictState.hdrList_length, hms_len, roffK1, add_assoc] using hatK1')
    have h1234 : ListAt st'.mem D (rs'.hdrList D ++ ms.toList ++ rs'.o1 ++ rs'.o2) :=
      listAt_append h123 (by
        have he : D + (rs'.hdrList D ++ ms.toList ++ rs'.o1).length = D + roffK2 k := by
          simp only [List.length_append, RDictState.hdrList_length, hms_len, rs',
            List.length_replicate, roffK2]
        rw [he]; exact hatK2')
    exact listAt_append h1234 (by
      have he : D + (rs'.hdrList D ++ ms.toList ++ rs'.o1 ++ rs'.o2).length = D + roffV k := by
        simp only [List.length_append, RDictState.hdrList_length, hms_len, rs',
          List.length_replicate, roffV]; omega
      rw [he]; exact hatV')
  refine ⟨rfl, hrunO_all, fun a ha => ?_, rs', ⟨hInv', hZ.hBound, hZ.hPriv, hlist', hmemL⟩, rfl, hfb0⟩
  have h1 := hpresL a (by
    rcases ha with hlt | hge
    · left; unfold roffBuf; omega
    · right; unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hge; omega)
  exact h1.trans (hpresS a (hdom0 a (by simpa using ha)))

/-- Helper for the `while ok == 0 { ok := fTryReb(D, cnt) }` loop inside `rdictRebuild`:
for ANY halting `Runs` execution, it runs identically under `RunsO (Oracle.priv fun a => !isPriv a)`
and exits with `DictFullInv w k ms' ds`, `HDR_FALLBACK = 0`, and `plen ≤ cnt ≤ k / 2`. -/
private theorem rdictRebuild_loop_partial {w D k bWord fTryReb : ℕ} {p : Program}
    {isPriv : ℕ → Bool} {K_tr : ℕ}
    (hTryReb : MeetsPriv w p fTryReb ((rdictTryRebuildSpec w).withCost fun x _ => K_tr * (x.1.k + 1)))
    {es : List (ℕ × ℕ × ℕ)} {ds : Vizing.Dict.DictState}
    (hParams : RDictParamsOk w k bWord) (_hb_lt : bWord < 2 ^ w)
    (hD_bd : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hes_le : es.length ≤ k / 2)
    (hes_ds : insertEntries Vizing.Dict.DictState.empty es = ds)
    (_hLive : LiveCardLe ds (k / 2))
    (ω : ℕ → Bool) :
    ∀ (c : ℕ) (st : State) (rs : RDictState) (o : Outcome) (st' : State),
      rs.k = k → rs.bWord = bWord → rs.WF →
      rs.o1.take es.length = es.map (·.1) →
      rs.o2.take es.length = es.map (·.2.1) →
      rs.ov.take es.length = es.map (·.2.2) →
      st.regs 0 = D → st.regs 1 = es.length → st.regs 2 = 0 →
      (∀ r, st.regs r < 2 ^ w) → (∀ a, st.mem a < 2 ^ w) →
      ListAt st.mem D (rs.toList D) →
      Runs w p ω (.loop (.bin .eq (.reg 2) (.const 0))
        (.call 2 fTryReb [.reg 0, .reg 1])) st o st' c →
      o = .normal ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.loop (.bin .eq (.reg 2) (.const 0))
          (.call 2 fTryReb [.reg 0, .reg 1])) st () o st' () c ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = st.mem a) ∧
      (∀ a, st'.mem a < 2 ^ w) ∧
      ∃ ms' : DictMemState,
        let rs' : RDictState := { rs with ms := ms' }
        rs'.WF ∧ DictFullInv w k ms' ds ∧
        ms'.hdr.getD HDR_FALLBACK 0 = 0 ∧
        ms'.hdr.getD HDR_POOLLEN 0 ≤ es.length ∧
        ListAt st'.mem D (rs'.toList D) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro st rs o st' hk_eq hbw_eq hWF ho1 ho2 hov hr0 hr1 hr2 hregs hmem hlist hrun
  have h1w : 1 < 2 ^ w := by have := hParams.2.1; omega
  have hcond_eval : Expr.eval w st (.bin .eq (.reg 2) (.const 0)) = some 1 := by
    simp [Expr.eval, hr2, BinOp.eval, h1w]
  have hcond_evalO : Expr.evalOut w (fun a => !isPriv a) st (.bin .eq (.reg 2) (.const 0)) = some 1 := by
    simp [Expr.evalOut, hr2, BinOp.eval, h1w]
  rcases runs_loop_iff.mp hrun with ⟨he0, _, _, _⟩ | ⟨_, _, _, _, _, hbody, _, _⟩ |
      ⟨v, st1, c1, c2, he, _, hbody, htail, hc_eq⟩
  · rw [hcond_eval] at he0; cases he0
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hbody; cases hret
  · rw [hcond_eval] at he; injection he with hv1; subst hv1
    have hlen_l : (rs.toList D).length = rdictMemSize k := by
      rw [rs.toList_length hWF D, hk_eq]
    obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hlist (by omega)
      (fun a ha1 ha2 => hPriv a ha1 (by omega))
    have hpre : ((rdictTryRebuildSpec w).withCost fun x _ => K_tr * (x.1.k + 1)).pre
        (rs, es) [D, es.length] h0 (K_tr * (rs.k + 1)) := by
      refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, hk_eq ▸ hbw_eq ▸ hParams, hWF, hk_eq ▸ hes_le, ho1, ho2, hov⟩, ?_⟩⟩
      rwa [rs.toAssn_eq_list hWF D]
    obtain ⟨body, o1, st1', c1', h1', _, hproc, hrunO_call, hq1, hin1', _, _, hpres1, hmem1'⟩ :=
      meetsPriv_exec hTryReb hpre hin0 hok0
        (by simp [← hr0, ← hr1, hregs]) hmem ω
    have hcallO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 2 fTryReb [.reg 0, .reg 1]) st () .normal
        { st1' with regs := Function.update st.regs 2 o1.value } ()
        (argsSize [.reg 0, .reg 1] + c1' + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D, es.length], body, o1, st1', c1',
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hr0, hr1], hproc, hrunO_call, rfl, rfl, rfl⟩
    obtain ⟨_, hst1_eq, hc1_eq⟩ := runs_eq_of_runsO_priv hbody hcallO
    subst hst1_eq hc1_eq
    obtain ⟨h1a, h1b, c1a, c1b, hd1, rfl, _, hpost1, _⟩ := hq1
    obtain ⟨D', hpost1'⟩ := (Assn.iSup_apply _ _ _).mp hpost1
    obtain ⟨ms1, hpost1''⟩ := (Assn.iSup_apply _ _ _).mp hpost1'
    obtain ⟨⟨hargs1, hv01, hms1_wf, hok_imp⟩, hrs1_assn⟩ := Assn.pure_mul_apply.mp hpost1''
    injection hargs1 with hDeq; subst hDeq
    let rs1 : RDictState := { rs with ms := ms1 }
    have hWF1 : rs1.WF := ⟨hms1_wf, hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩
    have hlist1 : ListAt st1'.mem D (rs1.toList D) := by
      rw [rs1.toAssn_eq_list hWF1 D] at hrs1_assn
      exact Assn.listAt_of_list hrs1_assn ((Heap.in_union hd1).mp hin1').1
    rcases hv01 with hv0 | hv1
    · rw [hv0] at htail hcallO
      have hregs1 : ∀ r, (Function.update st.regs 2 0) r < 2 ^ w := fun r => by
        by_cases hr : r = 2
        · subst hr; simp
        · simpa [Function.update_of_ne hr] using hregs r
      obtain ⟨ho, htailO, hpres2, hmem2, ms', hWF', hFull', hfb0', hpl', hlist'⟩ :=
        ih c2 (by omega) { st1' with regs := Function.update st.regs 2 0 } rs1 o st'
          hk_eq hbw_eq hWF1 ho1 ho2 hov (by simp [hr0]) (by simp [hr1]) (by simp)
          hregs1 hmem1' hlist1 htail
      exact ⟨ho, runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, _, (), _, _, hcond_evalO, by omega,
        hcallO, htailO, hc_eq⟩)),
        fun a ha => (hpres2 a ha).trans (hpres1 a (hdom0 a (by omega))),
        hmem2, ms', hWF', hFull', hfb0', hpl', hlist'⟩
    · rw [hv1] at htail hcallO
      obtain ⟨hFull1, hfb01, hpl1⟩ := hok_imp hv1
      rw [hk_eq, hes_ds] at hFull1
      have hcond0 : Expr.eval w { st1' with regs := Function.update st.regs 2 1 }
          (.bin .eq (.reg 2) (.const 0)) = some 0 := by
        simp [Expr.eval, BinOp.eval]
      have hcond0O : Expr.evalOut w (fun a => !isPriv a)
          { st1' with regs := Function.update st.regs 2 1 }
          (.bin .eq (.reg 2) (.const 0)) = some 0 := by
        simp [Expr.evalOut, BinOp.eval]
      rcases runs_loop_iff.mp htail with ⟨_, rfl, rfl, hc2_eq⟩ | ⟨_, _, _, he', hv', _, _, _⟩ |
          ⟨_, _, _, _, he', hv', _, _, _⟩
      · have htailO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
            (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 fTryReb [.reg 0, .reg 1]))
            { st1' with regs := Function.update st.regs 2 1 } () .normal
            { st1' with regs := Function.update st.regs 2 1 } () c2 :=
          runsO_loop_iff.mpr (Or.inl ⟨hcond0O, rfl, rfl, rfl, hc2_eq⟩)
        exact ⟨rfl, runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, _, (), _, _, hcond_evalO, by omega,
          hcallO, htailO, hc_eq⟩)),
          fun a ha => hpres1 a (hdom0 a (by omega)), hmem1', ms1, hWF1, hFull1, hfb01, hpl1, hlist1⟩
      · rw [hcond0] at he'; injection he' with hv0'; exact absurd hv0'.symm hv'
      · rw [hcond0] at he'; injection he' with hv0'; exact absurd hv0'.symm hv'

/-- Unconditional partial correctness of `rdictRebuild(D)` on every halting tape `ω`. -/
theorem rdictRebuild_partial_correct {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictRebuild R.fEnumStep R.fTryRebuild R.fResetOp)
      (startState [D] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictRebuild R.fEnumStep R.fTryRebuild R.fResetOp) (startState [D] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState,
      RDictHoldsIn w D k bWord isPriv rs' ds st'.mem ∧
      rs'.opCount = 0 ∧ rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 := by
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  have hbw_eq := hInv.hbWord_eq
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  -- Step 1: `cnt := fEnumStep(D)`
  have hlen0 : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hInv.hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hpre_e : ((rdictEnumStepSpec w).withCost fun x _ => 90 * (x.1.k + 1) + 50).pre
      (rs, ds) [D] h0 (90 * (rs.k + 1) + 50) := by
    refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hInv.hWF D]
  obtain ⟨bodyE, oE, stE, cE, hE', _, hprocE, hrunOE, hqE, hinE, _, _, hpresE, hmemE⟩ :=
    meetsPriv_exec (rdictEnumStep_meetsPriv R.hEnumStep R.B) hpre_e hin0 hok0
      (by simp [hD_lt]) hH.hMem ω
  unfold rdictRebuild at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallE, _, _⟩ | ⟨st1, c1, cr1, hcallE, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallE; cases hret
  have hcallOE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 1 R.fEnumStep [.reg 0]) (startState [D] mem pos) () .normal
      { stE with regs := Function.update (startState [D] mem pos).regs 1 oE.value } ()
      (argsSize [.reg 0] + cE + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], bodyE, oE, stE, cE,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], hprocE, hrunOE, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallE hcallOE
  -- Unpack `rdictEnumStepSpec.post`
  obtain ⟨hEa, _, _, _, hdE, rfl, _, hpostE, _⟩ := hqE
  obtain ⟨D', hpostE'⟩ := (Assn.iSup_apply _ _ _).mp hpostE
  obtain ⟨o1', hpostE''⟩ := (Assn.iSup_apply _ _ _).mp hpostE'
  obtain ⟨o2', hpostE'''⟩ := (Assn.iSup_apply _ _ _).mp hpostE''
  obtain ⟨ov', hpostE4⟩ := (Assn.iSup_apply _ _ _).mp hpostE'''
  obtain ⟨⟨hargsE, hcnt_eq, ho1l, ho2l, hovl, ht1, ht2, htv⟩, hrsE_assn⟩ :=
    Assn.pure_mul_apply.mp hpostE4
  injection hargsE with hDeq; subst hDeq
  set es := poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0)
  let rsE : RDictState := { rs with o1 := o1', o2 := o2', ov := ov' }
  have hWFE : rsE.WF := ⟨hInv.hWF.1, ho1l, ho2l, hovl⟩
  have hlistE : ListAt stE.mem D (rsE.toList D) := by
    rw [rsE.toAssn_eq_list hWFE D] at hrsE_assn
    exact Assn.listAt_of_list hrsE_assn ((Heap.in_union hdE).mp hinE).1
  have hes_le : es.length ≤ k / 2 := hInv.enum_length_le
  have hes_ds : insertEntries Vizing.Dict.DictState.empty es = ds := by
    obtain ⟨hnd, hiff⟩ := hInv.hFull.1.enum_correct
    exact insertEntries_empty_eq_of_enum hnd hiff
  have hcnt_lt : es.length < 2 ^ w := by have := hInv.hParams.k_lt; omega
  -- Step 2: `ok := 0`
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, ha0, _, _⟩ | ⟨st2, ca0, cr2, ha0, hrest2, hc2⟩
  · obtain ⟨_, _, hret, _, _⟩ := runs_assign_iff.mp ha0; cases hret
  obtain ⟨v0, he0, _, rfl, rfl⟩ := runs_assign_iff.mp ha0
  have hv0 : v0 = 0 := by simp [Expr.eval] at he0; exact he0.symm
  subst hv0
  let st1E : State := { stE with regs := Function.update (startState [D] mem pos).regs 1 oE.value }
  let st2E : State := { st1E with regs := Function.update st1E.regs 2 0 }
  have ha0O : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 2 (.const 0)) st1E () .normal st2E () ((Expr.const 0).size + 1) :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  -- Step 3: `while ok == 0 { ok := fTryReb(D, cnt) }`
  have hregs2 : ∀ r, st2E.regs r < 2 ^ w :=
    fun r => by rcases r with _ | _ | _ | r <;> simp [st2E, st1E, startState, hD_lt, hcnt_eq, hcnt_lt]
  rcases runs_seq_iff.mp hrest2 with ⟨_, _, hlp, _, _⟩ | ⟨st3, clp, cr3, hlp, hrest3, hc3⟩
  · have ⟨hnorm, _⟩ := rdictRebuild_loop_partial (rdictTryRebuild_meetsPriv R.hTryRebuild R.B)
      hInv.hParams hInv.hbWord_lt hH.hBound hH.hPriv hes_le hes_ds hInv.hLive ω
      _ st2E rsE _ _ hk_eq hbw_eq hWFE ht1 ht2 htv (by simp [st2E, st1E, startState])
      (by simp [st2E, st1E, hcnt_eq]) (by simp [st2E])
      hregs2 hmemE hlistE hlp
    cases hnorm
  obtain ⟨_, hlpO, hpresL, hmemL, ms', hWF3, hFull3, hfb03, hpl3, hlist3⟩ :=
    rdictRebuild_loop_partial (rdictTryRebuild_meetsPriv R.hTryRebuild R.B)
      hInv.hParams hInv.hbWord_lt hH.hBound hH.hPriv hes_le hes_ds hInv.hLive ω
      clp st2E rsE .normal st3 hk_eq hbw_eq hWFE ht1 ht2 htv (by simp [st2E, st1E, startState])
      (by simp [st2E, st1E, hcnt_eq])
      (by simp [st2E]) hregs2 hmemE hlistE hlp
  let rs3 : RDictState := { rsE with ms := ms' }
  change ListAt st3.mem D (rs3.toList D) at hlist3
  -- Step 4: `u := fResetOp(D); return 0`
  have hlen3 : (rs3.toList D).length = rdictMemSize k := by rw [rs3.toList_length hWF3 D, hk_eq]
  obtain ⟨h3, hl3, hin3, hok3, hdom3⟩ := exists_list_heap_priv (w := w) hlist3
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have h4w : 4 < 2 ^ w := by have := hInv.hParams.2.1; omega
  have hpre_r : ((rdictResetOpCountSpec w).withCost fun _ _ => 20).pre rs3 [D] h3 20 := by
    refine ⟨h3, Heap.empty, 0, 20, Heap.disjoint_empty_right h3, (Heap.union_empty h3).symm,
      by omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, h4w⟩, ?_⟩⟩
    rwa [rs3.toAssn_eq_list hWF3 D]
  obtain ⟨bodyR, oR, stR, cR, hR', _, hprocR, hrunOR, hqR, hinR, _, _, hpresR, hmemR⟩ :=
    meetsPriv_exec (rdictResetOpCount_meetsPriv R.hResetOp) hpre_r hin3 hok3
      (by simp [hD_lt]) hmemL ω
  have hst3_r0 : st3.regs 0 = D := by
    let O := Oracle.priv fun a => !isPriv a
    have hloop_r0 : ∀ {s : Stmt} {f : ℕ} {a b : State} {o0 c0},
        execO O w p ω f s a () = some (o0, b, (), c0) →
        s = .loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]) →
        b.regs 0 = a.regs 0 := by
      intro s f
      induction f generalizing s with
      | zero => intro _ _ _ _ h; simp [execO] at h
      | succ f ih =>
        intro a b o0 c0 h hs; subst hs
        simp only [execO] at h
        cases he : Expr.evalOut w O.isPriv a (.bin .eq (.reg 2) (.const 0)) with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -, -⟩ := h; rfl
          · simp only [hv, ↓reduceIte] at h
            cases hc : execO O w p ω f (.call 2 R.fTryRebuild [.reg 0, .reg 1]) a () with
            | none => simp [hc] at h
            | some res1 =>
              rcases res1 with ⟨o1, st1, ⟨⟩, c1⟩
              have hr0_1 : st1.regs 0 = a.regs 0 := by
                obtain ⟨_, _, _, _, _, _, _, _, _, hst1, _⟩ :=
                  (runsO_call_proc_iff (O := O) rfl).mp ⟨f, hc⟩
                subst hst1; simp [Function.update_of_ne]
              cases o1 with
              | returned _ =>
                simp only [hc, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -, -⟩ := h; exact hr0_1
              | normal =>
                simp only [hc] at h
                cases ht : execO O w p ω f
                    (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
                    st1 () with
                | none => simp [ht] at h
                | some res2 =>
                  rcases res2 with ⟨o2, st2, ⟨⟩, c2⟩
                  simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨-, rfl, -, -⟩ := h
                  exact (ih ht rfl).trans hr0_1
    obtain ⟨f, hf⟩ := hlpO
    have := hloop_r0 hf rfl
    simpa [st2E, st1E, startState] using this
  rcases runs_seq_iff.mp hrest3 with ⟨_, _, hcallR, _, _⟩ | ⟨st4, c4, cr4, hcallR, hret, hc4⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallR; cases hret
  have hcallOR : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fResetOp [.reg 0]) st3 () .normal
      { stR with regs := Function.update st3.regs 3 oR.value } () (argsSize [.reg 0] + cR + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], bodyR, oR, stR, cR,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, hst3_r0], hprocR, hrunOR, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallR hcallOR
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval] at her; exact her.symm
  subst hvr0
  let stR2 : State := { stR with regs := Function.update st3.regs 3 oR.value }
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stR2 ()
      (.returned 0) stR2 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictRebuild R.fEnumStep R.fTryRebuild R.fResetOp) (startState [D] mem pos) ()
      (.returned 0) stR2 () c := by
    unfold rdictRebuild
    rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOE, ?_, rfl⟩)
    rw [hc2]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, ha0O, ?_, rfl⟩)
    rw [hc3]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hlpO, ?_, rfl⟩)
    rw [hc4]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOR, hretO, rfl⟩)
  obtain ⟨hRa, _, _, _, hdR, rfl, _, hpostR, _⟩ := hqR
  obtain ⟨D'', hpostR'⟩ := (Assn.iSup_apply _ _ _).mp hpostR
  obtain ⟨⟨hargsR, _⟩, hrsR_assn⟩ := Assn.pure_mul_apply.mp hpostR'
  injection hargsR with hDeqR; subst hDeqR
  let rs' : RDictState := { rs3 with opCount := 0 }
  have hWF' : rs'.WF := hWF3
  have hlist' : ListAt stR.mem D (rs'.toList D) := by
    rw [rs'.toAssn_eq_list hWF' D] at hrsR_assn
    exact Assn.listAt_of_list hrsR_assn ((Heap.in_union hdR).mp hinR).1
  have hInv' : RDictInv w k bWord rs' ds :=
    ⟨hk_eq, hbw_eq, hInv.hbWord_lt, hInv.hParams, hWF', hFull3, Nat.zero_le _,
      by change ms'.hdr.getD HDR_POOLLEN 0 ≤ k / 2 + 0; omega, hInv.hLive⟩
  refine ⟨rfl, hrunO_all, fun a ha => ?_, rs', ⟨hInv', hH.hBound, hH.hPriv, hlist', hmemR⟩, rfl, hfb03⟩
  exact (hpresR a (hdom3 a (by omega))).trans ((hpresL a ha).trans (hpresE a (hdom0 a (by omega))))

/-- Unconditional partial correctness of `rdictEnsureFast(D)` on every halting tape `ω`. -/
theorem rdictEnsureFast_partial_correct {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictEnsureFast R.fNeedRebuild R.fRebuild)
      (startState [D] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictEnsureFast R.fNeedRebuild R.fRebuild) (startState [D] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState,
      RDictHoldsIn w D k bWord isPriv rs' ds st'.mem ∧
      rs'.opCount < k / 2 ∧ rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 := by
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  have hbw_eq := hInv.hbWord_eq
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hlen0 : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hInv.hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hpre_n : ((rdictNeedRebuildSpec w).withCost fun _ _ => 60).pre rs [D] h0 60 := by
    refine ⟨h0, Heap.empty, 0, 60, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq ▸ hbw_eq ▸ hInv.hParams, hInv.hWF⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hInv.hWF D]
  obtain ⟨bodyN, oN, stN, cN, hN', _, hprocN, hrunON, hqN, hinN, _, _, hpresN, hmemN⟩ :=
    meetsPriv_exec (rdictNeedRebuild_meetsPriv R.hNeedRebuild) hpre_n hin0 hok0
      (by simp [hD_lt]) hH.hMem ω
  unfold rdictEnsureFast at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallN, _, _⟩ | ⟨st1, c1, cr1, hcallN, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallN; cases hret
  have hcallON : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 1 R.fNeedRebuild [.reg 0]) (startState [D] mem pos) () .normal
      { stN with regs := Function.update (startState [D] mem pos).regs 1 oN.value } ()
      (argsSize [.reg 0] + cN + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], bodyN, oN, stN, cN,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], hprocN, hrunON, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallN hcallON
  obtain ⟨hNa, _, _, _, hdN, rfl, _, hpostN, _⟩ := hqN
  obtain ⟨D', hpostN'⟩ := (Assn.iSup_apply _ _ _).mp hpostN
  obtain ⟨⟨hargsN, hneed_eq⟩, hrsN_assn⟩ := Assn.pure_mul_apply.mp hpostN'
  injection hargsN with hDeq; subst hDeq
  have hlistN : ListAt stN.mem D (rs.toList D) := by
    rw [rs.toAssn_eq_list hInv.hWF D] at hrsN_assn
    exact Assn.listAt_of_list hrsN_assn ((Heap.in_union hdN).mp hinN).1
  have hHN : RDictHoldsIn w D k bWord isPriv rs ds stN.mem :=
    ⟨hInv, hH.hBound, hH.hPriv, hlistN, hmemN⟩
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, hcond_run, _, _⟩ | ⟨st2, c2, cr2, hcond_run, hret, hc2⟩
  · -- Branch never returns
    obtain ⟨vn, _, hen, hbr, _⟩ := runs_cond_iff.mp hcond_run
    have hvn : vn = oN.value := by simp [Expr.eval] at hen; exact hen.symm
    subst hvn
    by_cases h0 : oN.value = 0
    · simp only [h0, ↓reduceIte] at hbr
      obtain ⟨hnorm, _, _⟩ := runs_nop_iff.mp hbr; cases hnorm
    · simp only [h0, ↓reduceIte] at hbr
      obtain ⟨_, _, _, _, _, _, _, _, hnorm, _, _⟩ := runs_call_iff.mp hbr; cases hnorm
  obtain ⟨vn, cbr, hen, hbr, hc2_eq⟩ := runs_cond_iff.mp hcond_run
  have hvn : vn = oN.value := by simp [Expr.eval] at hen; exact hen.symm
  subst hvn
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval] at her; exact her.symm
  subst hvr0
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) st' ()
      (.returned 0) st' () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  by_cases hfast : rs.opCount < k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0
  · have hneed0 : oN.value = 0 := by
      rw [hneed_eq, hk_eq]; split_ifs; rfl
    have hbr' : Runs w p ω .nop
        { stN with regs := Function.update (startState [D] mem pos).regs 1 oN.value }
        .normal st' cbr := by
      have hite : (if oN.value = 0 then Stmt.nop else Stmt.call 2 R.fRebuild [.reg 0]) = .nop := by
        rw [hneed0]; rfl
      rwa [hite] at hbr
    obtain ⟨_, rfl, rfl⟩ := runs_nop_iff.mp hbr'
    let stN1 : State :=
      { stN with regs := Function.update (startState [D] mem pos).regs 1 oN.value }
    have hcondO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.cond (.reg 1) (.call 2 R.fRebuild [.reg 0]) .nop) stN1 () .normal stN1 () c2 := by
      rw [hc2_eq]
      exact runsO_cond_iff.mpr ⟨0, 1, by simp [Expr.evalOut, stN1, hneed0],
        by simp [runsO_nop_iff], rfl⟩
    have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictEnsureFast R.fNeedRebuild R.fRebuild) (startState [D] mem pos) ()
        (.returned 0) stN1 () c := by
      unfold rdictEnsureFast
      rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallON, ?_, rfl⟩)
      rw [hc2]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcondO, hretO, rfl⟩)
    exact ⟨rfl, hrunO_all, fun a ha => hpresN a (hdom0 a (by omega)), rs, hHN, hfast.1, hfast.2⟩
  · have hneed1 : oN.value = 1 := by
      rw [hneed_eq, hk_eq]; split_ifs; rfl
    have hbr' : Runs w p ω (.call 2 R.fRebuild [.reg 0])
        { stN with regs := Function.update (startState [D] mem pos).regs 1 oN.value }
        .normal st' cbr := by
      have hite : (if oN.value = 0 then Stmt.nop else Stmt.call 2 R.fRebuild [.reg 0]) =
          .call 2 R.fRebuild [.reg 0] := by rw [hneed1]; rfl
      rwa [hite] at hbr
    obtain ⟨vsR, bodyRb, oRb, stRb, cRb, hargsRb, hprocRb, hrunRb, _, rfl, rfl⟩ :=
      runs_call_iff.mp hbr'
    rw [R.hRebuild] at hprocRb; injection hprocRb with hbodyRb; subst hbodyRb
    have hvsR : vsR = [D] := by simp [evalArgs, Expr.eval, startState] at hargsRb; exact hargsRb.symm
    subst hvsR
    obtain ⟨hoRb, hrunORb, hpresRb, rs', hH', hop0', hfb0'⟩ :=
      rdictRebuild_partial_correct R hHN hrunRb
    let regs1 := Function.update (startState [D] mem pos).regs 1 oN.value
    have hcallORb : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 2 R.fRebuild [.reg 0])
        { stN with regs := regs1 } () .normal
        { stRb with regs := Function.update regs1 2 oRb.value } ()
        (argsSize [.reg 0] + cRb + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D], _, oRb, stRb, cRb,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, regs1, startState], R.hRebuild, hrunORb, rfl, rfl, rfl⟩
    let stRb2 : State := { stRb with regs := Function.update regs1 2 oRb.value }
    have hcondO : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.cond (.reg 1) (.call 2 R.fRebuild [.reg 0]) .nop)
        { stN with regs := regs1 } () .normal stRb2 () c2 := by
      rw [hc2_eq]
      exact runsO_cond_iff.mpr ⟨1, _, by simp [Expr.evalOut, regs1, hneed1],
        by simpa [stRb2] using hcallORb, rfl⟩
    have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictEnsureFast R.fNeedRebuild R.fRebuild) (startState [D] mem pos) ()
        (.returned 0) stRb2 () c := by
      unfold rdictEnsureFast
      rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallON, ?_, rfl⟩)
      rw [hc2]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcondO, hretO, rfl⟩)
    have hhalf_pos : 0 < k / 2 := by have := hInv.hParams.1; omega
    exact ⟨rfl, hrunO_all,
      fun a ha => (hpresRb a ha).trans (hpresN a (hdom0 a (by omega))),
      rs', hH', by omega, hfb0'⟩

/-- **Unconditional partial correctness (`rdictLookup`)**: on every halting tape `ω`, `rdictLookup(D, k1, k2)` executes under
`RunsO (Oracle.priv fun a => !isPriv a)`, returns `0` if absent or `v + 1` if present (matching
`rdictModel`), preserves `RDictHoldsIn` with unchanged `ds`, and leaves memory outside
`[D, D + rdictMemSize k)` unchanged. -/
theorem rdictLookup_partial_correct {w D k bWord k1 k2 : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    (hk1 : k1 < 2 ^ w) (hk2 : k2 < 2 ^ w) (hv_lt : ∀ v, ds (k1, k2) = some v → v + 1 < 2 ^ w)
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictLookup R.fEnsureFast R.fLookupCore)
      (startState [D, k1, k2] mem pos) o st' c) :
    let ans := match ds (k1, k2) with | none => 0 | some v => v + 1
    o = .returned ans ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictLookup R.fEnsureFast R.fLookupCore) (startState [D, k1, k2] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState, RDictHoldsIn w D k bWord isPriv rs' ds st'.mem := by
  intro ans
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  unfold rdictLookup at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallE, _, _⟩ | ⟨st1, c1, cr1, hcallE, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallE; cases hret
  obtain ⟨vsE, bodyE, oE, stE, cE, hargsE, hprocE, hrunE, _, rfl, rfl⟩ := runs_call_iff.mp hcallE
  rw [R.hEnsureFast] at hprocE; injection hprocE with hbodyE; subst hbodyE
  have hvsE : vsE = [D] := by simp [evalArgs, Expr.eval, startState] at hargsE; exact hargsE.symm
  subst hvsE
  obtain ⟨hoE, hrunOE, hpresE, rs1, hH1, hop1, hfb1⟩ := rdictEnsureFast_partial_correct R hH hrunE
  have hcallOE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fEnsureFast [.reg 0]) (startState [D, k1, k2] mem pos) () .normal
      { stE with regs := Function.update (startState [D, k1, k2] mem pos).regs 3 oE.value } ()
      (argsSize [.reg 0] + cE + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], _, oE, stE, cE,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunOE, rfl, rfl, rfl⟩
  -- Step 2: `r := fLookupCore(D, k1, k2)`
  have hInv1 := hH1.hInv
  have hk_eq := hInv1.hk_eq
  have hbw_eq := hInv1.hbWord_eq
  have hlen1 : (rs1.toList D).length = rdictMemSize k := by rw [rs1.toList_length hInv1.hWF D, hk_eq]
  obtain ⟨h1, hl1, hin1, hok1, hdom1⟩ := exists_list_heap_priv (w := w) hH1.hList
    (by have := hH1.hBound; omega) (fun a ha1 ha2 => hH1.hPriv a ha1 (by omega))
  have hpre_l : ((rdictLookupCoreSpec w).withCost fun _ _ => R.B.opConst + 80).pre
      (rs1, ds, k1, k2) [D, k1, k2] h1 (R.B.opConst + 80) := by
    refine ⟨h1, Heap.empty, 0, _, Heap.disjoint_empty_right h1, (Heap.union_empty h1).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv1, hk_eq ▸ hop1, hfb1, hv_lt⟩, ?_⟩⟩
    rwa [rs1.toAssn_eq_list hInv1.hWF D]
  obtain ⟨bodyL, oL, stL, cL, hL', _, hprocL, hrunOL, hqL, hinL, _, _, hpresL, hmemL⟩ :=
    meetsPriv_exec (rdictLookupCore_meetsPriv R.hLookupCore R.B) hpre_l hin1 hok1
      (by simp [hD_lt, hk1, hk2]) hH1.hMem ω
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, hcallL, _, _⟩ | ⟨st2, c2, cr2, hcallL, hret, hc2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallL; cases hret
  let regsL := Function.update (startState [D, k1, k2] mem pos).regs 3 oE.value
  have hcallOL : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 4 R.fLookupCore [.reg 0, .reg 1, .reg 2])
      { stE with regs := regsL } () .normal
      { stL with regs := Function.update regsL 4 oL.value } ()
      (argsSize [.reg 0, .reg 1, .reg 2] + cL + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2], bodyL, oL, stL, cL,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, regsL, startState], hprocL, hrunOL, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallL hcallOL
  obtain ⟨hLa, _, _, _, hdL, rfl, _, hpostL, _⟩ := hqL
  obtain ⟨D', hpostL'⟩ := (Assn.iSup_apply _ _ _).mp hpostL
  obtain ⟨rs', hpostL''⟩ := (Assn.iSup_apply _ _ _).mp hpostL'
  obtain ⟨⟨hargsL, hans_eq, hInv', _⟩, hrs'_assn⟩ := Assn.pure_mul_apply.mp hpostL''
  injection hargsL with hDeq; subst hDeq
  rw [hk_eq, hbw_eq] at hInv'
  have hlist' : ListAt stL.mem D (rs'.toList D) := by
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_assn
    exact Assn.listAt_of_list hrs'_assn ((Heap.in_union hdL).mp hinL).1
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr : vr = ans := by simp [Expr.eval, hans_eq] at her; exact her.symm
  subst hvr
  let stL2 : State := { stL with regs := Function.update regsL 4 oL.value }
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.reg 4)) stL2 ()
      (.returned ans) stL2 () ((Expr.reg 4).size + 1) :=
    runsO_ret_iff.mpr ⟨ans, by simp only [Expr.evalOut, stL2, Function.update_self]; rw [hans_eq]; rfl,
      rfl, rfl, rfl, rfl⟩
  have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictLookup R.fEnsureFast R.fLookupCore) (startState [D, k1, k2] mem pos) ()
      (.returned ans) stL2 () c := by
    unfold rdictLookup
    rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOE, ?_, rfl⟩)
    rw [hc2]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOL, hretO, rfl⟩)
  exact ⟨rfl, hrunO_all, fun a ha => (hpresL a (hdom1 a (by omega))).trans (hpresE a ha),
    rs', ⟨hInv', hH.hBound, hH.hPriv, hlist', hmemL⟩⟩

/-- **Unconditional partial correctness (`rdictDelete`)**: on every halting tape `ω`, `rdictDelete(D, k1, k2)` executes under
`RunsO (Oracle.priv fun a => !isPriv a)`, returns `0`, updates `RDictHoldsIn` to
`Function.update ds (k1, k2) none`, and leaves memory outside `[D, D + rdictMemSize k)` unchanged. -/
theorem rdictDelete_partial_correct {w D k bWord k1 k2 : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    (hk1 : k1 < 2 ^ w) (hk2 : k2 < 2 ^ w)
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictDelete R.fEnsureFast R.fDeleteCore)
      (startState [D, k1, k2] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictDelete R.fEnsureFast R.fDeleteCore) (startState [D, k1, k2] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState,
      RDictHoldsIn w D k bWord isPriv rs' (Function.update ds (k1, k2) none) st'.mem := by
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  unfold rdictDelete at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallE, _, _⟩ | ⟨st1, c1, cr1, hcallE, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallE; cases hret
  obtain ⟨vsE, bodyE, oE, stE, cE, hargsE, hprocE, hrunE, _, rfl, rfl⟩ := runs_call_iff.mp hcallE
  rw [R.hEnsureFast] at hprocE; injection hprocE with hbodyE; subst hbodyE
  have hvsE : vsE = [D] := by simp [evalArgs, Expr.eval, startState] at hargsE; exact hargsE.symm
  subst hvsE
  obtain ⟨hoE, hrunOE, hpresE, rs1, hH1, hop1, hfb1⟩ := rdictEnsureFast_partial_correct R hH hrunE
  have hcallOE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fEnsureFast [.reg 0]) (startState [D, k1, k2] mem pos) () .normal
      { stE with regs := Function.update (startState [D, k1, k2] mem pos).regs 3 oE.value } ()
      (argsSize [.reg 0] + cE + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], _, oE, stE, cE,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunOE, rfl, rfl, rfl⟩
  have hInv1 := hH1.hInv
  have hk_eq := hInv1.hk_eq
  have hbw_eq := hInv1.hbWord_eq
  have hlen1 : (rs1.toList D).length = rdictMemSize k := by rw [rs1.toList_length hInv1.hWF D, hk_eq]
  obtain ⟨h1, hl1, hin1, hok1, hdom1⟩ := exists_list_heap_priv (w := w) hH1.hList
    (by have := hH1.hBound; omega) (fun a ha1 ha2 => hH1.hPriv a ha1 (by omega))
  have hpre_d : ((rdictDeleteCoreSpec w).withCost fun _ _ => R.B.opConst + 60).pre
      (rs1, ds, k1, k2) [D, k1, k2] h1 (R.B.opConst + 60) := by
    refine ⟨h1, Heap.empty, 0, _, Heap.disjoint_empty_right h1, (Heap.union_empty h1).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv1, hk_eq ▸ hop1, hfb1⟩, ?_⟩⟩
    rwa [rs1.toAssn_eq_list hInv1.hWF D]
  obtain ⟨bodyD, oD, stD, cD, hD', _, hprocD, hrunOD, hqD, hinD, _, _, hpresD, hmemD⟩ :=
    meetsPriv_exec (rdictDeleteCore_meetsPriv R.hDeleteCore R.B) hpre_d hin1 hok1
      (by simp [hD_lt, hk1, hk2]) hH1.hMem ω
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, hcallD, _, _⟩ | ⟨st2, c2, cr2, hcallD, hret, hc2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallD; cases hret
  let regsD := Function.update (startState [D, k1, k2] mem pos).regs 3 oE.value
  have hcallOD : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fDeleteCore [.reg 0, .reg 1, .reg 2])
      { stE with regs := regsD } () .normal
      { stD with regs := Function.update regsD 3 oD.value } ()
      (argsSize [.reg 0, .reg 1, .reg 2] + cD + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2], bodyD, oD, stD, cD,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, regsD, startState], hprocD, hrunOD, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallD hcallOD
  obtain ⟨hDa, _, _, _, hdD, rfl, _, hpostD, _⟩ := hqD
  obtain ⟨D', hpostD'⟩ := (Assn.iSup_apply _ _ _).mp hpostD
  obtain ⟨rs', hpostD''⟩ := (Assn.iSup_apply _ _ _).mp hpostD'
  obtain ⟨⟨hargsD, _, hInv', _⟩, hrs'_assn⟩ := Assn.pure_mul_apply.mp hpostD''
  injection hargsD with hDeq; subst hDeq
  rw [hk_eq, hbw_eq] at hInv'
  have hlist' : ListAt stD.mem D (rs'.toList D) := by
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_assn
    exact Assn.listAt_of_list hrs'_assn ((Heap.in_union hdD).mp hinD).1
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval] at her; exact her.symm
  subst hvr0
  let stD2 : State := { stD with regs := Function.update regsD 3 oD.value }
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stD2 ()
      (.returned 0) stD2 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictDelete R.fEnsureFast R.fDeleteCore) (startState [D, k1, k2] mem pos) ()
      (.returned 0) stD2 () c := by
    unfold rdictDelete
    rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOE, ?_, rfl⟩)
    rw [hc2]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOD, hretO, rfl⟩)
  exact ⟨rfl, hrunO_all, fun a ha => (hpresD a (hdom1 a (by omega))).trans (hpresE a ha),
    rs', ⟨hInv', hH.hBound, hH.hPriv, hlist', hmemD⟩⟩

/-- **Unconditional partial correctness (`rdictInsert`)**: on every halting tape `ω`, `rdictInsert(D, k1, k2, val)` executes
under `RunsO (Oracle.priv fun a => !isPriv a)`, returns `0`, updates `RDictHoldsIn` to
`Function.update ds (k1, k2) (some val)`, and leaves memory outside `[D, D + rdictMemSize k)`
unchanged. -/
theorem rdictInsert_partial_correct {w D k bWord k1 k2 val : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    (hk1 : k1 < 2 ^ w) (hk2 : k2 < 2 ^ w) (hval : val < 2 ^ w)
    (hlive' : LiveCardLe (Function.update ds (k1, k2) (some val)) (k / 2))
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω (rdictInsert R.fEnsureFast R.fInsertCore)
      (startState [D, k1, k2, val] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictInsert R.fEnsureFast R.fInsertCore) (startState [D, k1, k2, val] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    ∃ rs' : RDictState,
      RDictHoldsIn w D k bWord isPriv rs' (Function.update ds (k1, k2) (some val)) st'.mem := by
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  unfold rdictInsert at hrun ⊢
  rcases runs_seq_iff.mp hrun with ⟨_, _, hcallE, _, _⟩ | ⟨st1, c1, cr1, hcallE, hrest1, hc1⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallE; cases hret
  obtain ⟨vsE, bodyE, oE, stE, cE, hargsE, hprocE, hrunE, _, rfl, rfl⟩ := runs_call_iff.mp hcallE
  rw [R.hEnsureFast] at hprocE; injection hprocE with hbodyE; subst hbodyE
  have hvsE : vsE = [D] := by simp [evalArgs, Expr.eval, startState] at hargsE; exact hargsE.symm
  subst hvsE
  obtain ⟨hoE, hrunOE, hpresE, rs1, hH1, hop1, hfb1⟩ := rdictEnsureFast_partial_correct R hH hrunE
  have hcallOE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 4 R.fEnsureFast [.reg 0]) (startState [D, k1, k2, val] mem pos) () .normal
      { stE with regs := Function.update (startState [D, k1, k2, val] mem pos).regs 4 oE.value } ()
      (argsSize [.reg 0] + cE + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], _, oE, stE, cE,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunOE, rfl, rfl, rfl⟩
  have hInv1 := hH1.hInv
  have hk_eq := hInv1.hk_eq
  have hbw_eq := hInv1.hbWord_eq
  have hlen1 : (rs1.toList D).length = rdictMemSize k := by rw [rs1.toList_length hInv1.hWF D, hk_eq]
  obtain ⟨h1, hl1, hin1, hok1, hdom1⟩ := exists_list_heap_priv (w := w) hH1.hList
    (by have := hH1.hBound; omega) (fun a ha1 ha2 => hH1.hPriv a ha1 (by omega))
  have hpre_i : ((rdictInsertCoreSpec w).withCost fun _ _ => R.B.opConst + 60).pre
      (rs1, ds, k1, k2, val) [D, k1, k2, val] h1 (R.B.opConst + 60) := by
    refine ⟨h1, Heap.empty, 0, _, Heap.disjoint_empty_right h1, (Heap.union_empty h1).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv1, hk_eq ▸ hop1, hfb1, hk_eq ▸ hlive'⟩, ?_⟩⟩
    rwa [rs1.toAssn_eq_list hInv1.hWF D]
  obtain ⟨bodyI, oI, stI, cI, hI', _, hprocI, hrunOI, hqI, hinI, _, _, hpresI, hmemI⟩ :=
    meetsPriv_exec (rdictInsertCore_meetsPriv R.hInsertCore R.B) hpre_i hin1 hok1
      (by simp [hD_lt, hk1, hk2, hval]) hH1.hMem ω
  rcases runs_seq_iff.mp hrest1 with ⟨_, _, hcallI, _, _⟩ | ⟨st2, c2, cr2, hcallI, hret, hc2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := runs_call_iff.mp hcallI; cases hret
  let regsI := Function.update (startState [D, k1, k2, val] mem pos).regs 4 oE.value
  have hcallOI : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 4 R.fInsertCore [.reg 0, .reg 1, .reg 2, .reg 3])
      { stE with regs := regsI } () .normal
      { stI with regs := Function.update regsI 4 oI.value } ()
      (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + cI + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2, val], bodyI, oI, stI, cI,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, regsI, startState], hprocI, hrunOI, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, rfl⟩ := runs_eq_of_runsO_priv hcallI hcallOI
  obtain ⟨hIa, _, _, _, hdI, rfl, _, hpostI, _⟩ := hqI
  obtain ⟨D', hpostI'⟩ := (Assn.iSup_apply _ _ _).mp hpostI
  obtain ⟨rs', hpostI''⟩ := (Assn.iSup_apply _ _ _).mp hpostI'
  obtain ⟨⟨hargsI, _, hInv', _⟩, hrs'_assn⟩ := Assn.pure_mul_apply.mp hpostI''
  injection hargsI with hDeq; subst hDeq
  rw [hk_eq, hbw_eq] at hInv'
  have hlist' : ListAt stI.mem D (rs'.toList D) := by
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_assn
    exact Assn.listAt_of_list hrs'_assn ((Heap.in_union hdI).mp hinI).1
  obtain ⟨vr, her, rfl, rfl, rfl⟩ := runs_ret_iff.mp hret
  have hvr0 : vr = 0 := by simp [Expr.eval] at her; exact her.symm
  subst hvr0
  let stI2 : State := { stI with regs := Function.update regsI 4 oI.value }
  have hretO : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stI2 ()
      (.returned 0) stI2 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  have hrunO_all : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictInsert R.fEnsureFast R.fInsertCore) (startState [D, k1, k2, val] mem pos) ()
      (.returned 0) stI2 () c := by
    unfold rdictInsert
    rw [hc1]; refine runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOE, ?_, rfl⟩)
    rw [hc2]; exact runsO_seq_iff.mpr (Or.inr ⟨_, (), _, _, hcallOI, hretO, rfl⟩)
  exact ⟨rfl, hrunO_all, fun a ha => (hpresI a (hdom1 a (by omega))).trans (hpresE a ha),
    rs', ⟨hInv', hH.hBound, hH.hPriv, hlist', hmemI⟩⟩

/-- **Unconditional partial correctness (`rdictClear`)**: `rdictClear(D)` always halts under `RunsO (Oracle.priv fun a =>
!isPriv a)`, returns `0` (matching `rdictModel`), zeroes `[D, D + rdictMemSize k)` back to
`RDictZeroIn`, and leaves every cell outside `[D, D + rdictMemSize k)` unchanged. -/
theorem rdictClear_partial_correct {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    {pos c : ℕ} {o : Outcome} {st' : State} {ω : ℕ → Bool}
    (hrun : Runs w p ω rdictClear (startState [D] mem pos) o st' c) :
    o = .returned 0 ∧
    RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictClear (startState [D] mem pos) () o st' () c ∧
    (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
    RDictZeroIn w D k isPriv st'.mem := by
  obtain ⟨st1, c1, hrunO, _, hZ1, hpres1⟩ := rdictClear_runsO R hH pos ω
  obtain ⟨rfl, rfl, rfl⟩ := runs_eq_of_runsO_priv hrun hrunO
  exact ⟨rfl, hrunO, hpres1, hZ1⟩

end Vizing.DictWrap
