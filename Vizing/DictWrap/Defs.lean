module

public import Vizing.DS9.DictOracle
public import Vizing.Dict.DictSim
public import Vizing.Dict.ProbModel
public import Vizing.Prob.DictFrame
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic
import Mathlib.Tactic

/-!
# Restarting dictionary wrapper definitions and backend interfaces (`Vizing/DictWrap/Defs`)

Defines the shared layout, state invariant, and interfaces for the restarting dynamic dictionary
`rdict` (wrapping Proposition 5.6, [DietzfelbingerH90], with periodic and overflow-triggered
rebuilds to amplify success probability to `1 - n^{-d}`):

1. **State joining**: `Vizing.DS9.DictState` and `Vizing.Dict.DictState` are definitionally equal
   (`(ℕ × ℕ) → Option ℕ`), as are `DictState.empty` and the insert/delete updates.
2. **Private memory layout**: `rdictMemSize k = dictMemSize k + 3 * k + 16 = 703 * k + 716` words
   at base address `D`:
   * `D + 0 .. D + 15`: 16-word wrapper header `[k, bWord, opCount, outCell, pBuf, pK1, pK2, pV,
     0, ..., 0]`
   * `D + 16 .. D + 16 + dictMemSize k - 1`: underlying `Vizing/Dict/` buffer
   * `D + 16 + dictMemSize k .. D + 16 + dictMemSize k + 3 * k - 1`: `dictEnum` scratch arrays
     `outK1`, `outK2`, `outV` (each of length `k`).
3. **Wrapper representation invariant (`RDictInv`)**: combines `DictFullInv` (`Vizing/Dict/DictSim`)
   with the phase operation counter (`opCount ≤ k / 2`), the pool-length bound
   (`plen ≤ k / 2 + opCount`), and the live-entry bound (`(poolLiveEntries ...).length ≤ k / 2`).
4. **Backend and Proposition 5.6 interfaces**:
   * `DictBackendPriv`: the `MeetsPriv` specifications of the six `Vizing/Dict/` procedures
     (`dictCreate`, `dictClear`, `dictLookup`, `dictDelete`, `dictInsert`, `dictEnum`).
   * `DictProp56Hyp`: the `dictGood_prob` hypothesis for Proposition 5.6 ([DietzfelbingerH90]),
     instantiated by `Vizing/Dict/Prop56.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. Joining `Vizing.DS9.DictState` and `Vizing.Dict.DictState` -/

/-- `Vizing.DS9.DictState` and `Vizing.Dict.DictState` are the exact same type. -/
theorem dictState_type_eq : Vizing.DS9.DictState = Vizing.Dict.DictState := rfl

/-- The two empty dictionary states coincide definitionally. -/
theorem dictState_empty_eq : Vizing.DS9.DictState.empty = Vizing.Dict.DictState.empty := rfl

/-- `DictOp.insert` updates the map identically to `Function.update` in `DictOracle.lean`. -/
theorem dictOp_insert_eval_eq (ds : Vizing.Dict.DictState) (k1 k2 val : ℕ) :
    (DictOp.insert k1 k2 val).eval ds = (Function.update ds (k1, k2) (some val), none) := by
  ext k <;> simp [DictOp.eval, Function.update]

/-- `DictOp.delete` updates the map identically to `Function.update` in `DictOracle.lean`. -/
theorem dictOp_delete_eval_eq (ds : Vizing.Dict.DictState) (k1 k2 : ℕ) :
    (DictOp.delete k1 k2).eval ds = (Function.update ds (k1, k2) none, none) := by
  ext k <;> simp [DictOp.eval, Function.update]

/-- `DictOp.lookup` leaves the map unchanged and returns `ds (k1, k2)`. -/
theorem dictOp_lookup_eval_eq (ds : Vizing.Dict.DictState) (k1 k2 : ℕ) :
    (DictOp.lookup k1 k2).eval ds = (ds, ds (k1, k2)) := rfl

/-- Re-inserting a list of `(k1, k2, val)` triples with distinct keys into an empty dictionary
reconstructs the map assigning each `(k1, k2)` to `some val`. -/
def stateOfEntries : List (ℕ × ℕ × ℕ) → Vizing.Dict.DictState
  | [] => Vizing.Dict.DictState.empty
  | (k1, k2, v) :: rest =>
    Function.update (stateOfEntries rest) (k1, k2) (some v)

theorem stateOfEntries_apply {es : List (ℕ × ℕ × ℕ)}
    (hnodup : (es.map fun t => (t.1, t.2.1)).Nodup) (k1 k2 : ℕ) :
    (∀ v, stateOfEntries es (k1, k2) = some v ↔ (k1, k2, v) ∈ es) ∧
    (stateOfEntries es (k1, k2) = none ↔ ∀ v, (k1, k2, v) ∉ es) := by
  induction es with
  | nil =>
    simp [stateOfEntries, Vizing.Dict.DictState.empty]
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnot, hnodup'⟩ := hnodup
    obtain ⟨hsome, hnone⟩ := ih hnodup'
    simp only [stateOfEntries]
    by_cases heq : (k1, k2) = (a, b)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      simp only [Function.update_self, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and,
        reduceCtorEq, false_iff, not_forall, not_not]
      refine ⟨fun v => ⟨fun h => Or.inl h.symm, fun h => ?_⟩, ⟨c, Or.inl rfl⟩⟩
      rcases h with rfl | hmem
      · rfl
      · exfalso; exact hnot ⟨(k1, k2, v), hmem, rfl⟩
    · simp only [Function.update_of_ne heq, List.mem_cons, Prod.mk.injEq]
      constructor
      · intro v
        rw [hsome v]
        constructor
        · intro h; exact Or.inr h
        · rintro (⟨rfl, rfl, rfl⟩ | h)
          · exact absurd rfl heq
          · exact h
      · rw [hnone]
        constructor
        · intro h v hv
          rcases hv with ⟨rfl, rfl, rfl⟩ | hmem
          · exact heq rfl
          · exact h v hmem
        · intro h v hmem; exact h v (Or.inr hmem)

/-- Sequentially inserting `es` (in order) into `ds` gives the same state as folding `DictOp.insert`. -/
def insertEntries (ds : Vizing.Dict.DictState) : List (ℕ × ℕ × ℕ) → Vizing.Dict.DictState
  | [] => ds
  | (k1, k2, v) :: rest => insertEntries (Function.update ds (k1, k2) (some v)) rest

theorem insertEntries_append (ds : Vizing.Dict.DictState) (es₁ es₂ : List (ℕ × ℕ × ℕ)) :
    insertEntries ds (es₁ ++ es₂) = insertEntries (insertEntries ds es₁) es₂ := by
  induction es₁ generalizing ds with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨k1, k2, v⟩
    exact ih (Function.update ds (k1, k2) (some v))

theorem insertEntries_empty_eq_of_enum {es : List (ℕ × ℕ × ℕ)} {ds : Vizing.Dict.DictState}
    (hnodup : (es.map fun t => (t.1, t.2.1)).Nodup)
    (hiff : ∀ k1 k2 v, (k1, k2, v) ∈ es ↔ ds (k1, k2) = some v) :
    insertEntries Vizing.Dict.DictState.empty es = ds := by
  suffices hgen : ∀ (ds₀ : Vizing.Dict.DictState) (l : List (ℕ × ℕ × ℕ)),
      (l.map fun t => (t.1, t.2.1)).Nodup →
      ∀ k1 k2, insertEntries ds₀ l (k1, k2) =
        match stateOfEntries l (k1, k2) with
        | some v => some v
        | none => ds₀ (k1, k2) by
    funext ⟨k1, k2⟩
    rw [hgen Vizing.Dict.DictState.empty es hnodup k1 k2]
    obtain ⟨hsome, hnone⟩ := stateOfEntries_apply hnodup k1 k2
    cases hst : stateOfEntries es (k1, k2) with
    | some v => exact ((hiff k1 k2 v).mp ((hsome v).mp hst)).symm
    | none =>
      cases hds : ds (k1, k2) with
      | none => rfl
      | some v => exfalso; exact (hnone.mp hst) v ((hiff k1 k2 v).mpr hds)
  intro ds₀ l
  induction l generalizing ds₀ with
  | nil => intro _ k1 k2; rfl
  | cons hd rest ih =>
    rcases hd with ⟨a, b, c⟩
    intro hnd k1 k2
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    simp only [insertEntries, stateOfEntries]
    rw [ih (Function.update ds₀ (a, b) (some c)) hnd' k1 k2]
    by_cases heq : (k1, k2) = (a, b)
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      have hnone_r : stateOfEntries rest (k1, k2) = none := by
        rw [(stateOfEntries_apply hnd' k1 k2).2]
        intro v hv; exact hnot ⟨(k1, k2, v), hv, rfl⟩
      simp [hnone_r]
    · simp [Function.update_of_ne heq]

/-- Number of live entries in a `DictState` bounded by `m`: there exists a duplicate-free list
of all live `(k1, k2)` pairs of length at most `m`. -/
def LiveCardLe (ds : Vizing.Dict.DictState) (m : ℕ) : Prop :=
  ∃ keys : List (ℕ × ℕ), keys.Nodup ∧ keys.length ≤ m ∧
    ∀ k, ds k ≠ none → k ∈ keys

theorem liveCardLe_of_poolInv {w k : ℕ} {ms : DictMemState} {ds : Vizing.Dict.DictState}
    (hp : PoolInv w k ms ds) {m : ℕ}
    (hlen : (poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)).length ≤ m) :
    LiveCardLe ds m := by
  obtain ⟨hnodup, hiff⟩ := hp.enum_correct
  refine ⟨(poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)).map fun t => (t.1, t.2.1),
    hnodup, by simpa using hlen, fun ⟨k1, k2⟩ hne => ?_⟩
  cases hds : ds (k1, k2) with
  | none => exact absurd hds hne
  | some v =>
    exact List.mem_map.mpr ⟨(k1, k2, v), (hiff k1 k2 v).mpr hds, rfl⟩

theorem poolLiveEntries_length_le_of_liveCardLe {w k : ℕ} {ms : DictMemState}
    {ds : Vizing.Dict.DictState} (hp : PoolInv w k ms ds) {m : ℕ} (hlive : LiveCardLe ds m) :
    (poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)).length ≤ m := by
  obtain ⟨keys, hkeys_nd, hkeys_len, hkeys_mem⟩ := hlive
  obtain ⟨henum_nd, henum_iff⟩ := hp.enum_correct
  let l1 := (poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)).map fun t => (t.1, t.2.1)
  have hsub : l1.toFinset ⊆ keys.toFinset := by
    intro ⟨k1, k2⟩ hk
    rw [List.mem_toFinset] at hk ⊢
    obtain ⟨⟨a, b, v⟩, hmem, heq⟩ := List.mem_map.mp hk
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    apply hkeys_mem (a, b)
    rw [(henum_iff a b v).mp hmem]
    simp
  have hcard : l1.length ≤ keys.length := by
    rw [← List.toFinset_card_of_nodup henum_nd, ← List.toFinset_card_of_nodup hkeys_nd]
    exact Finset.card_le_card hsub
  simpa [l1] using le_trans hcard hkeys_len

/-! ### 2. Private memory layout of `rdict` -/

/-- Wrapper header size in words (`16` words). -/
def RDICT_HDR_SIZE : ℕ := 16

/-- Wrapper header field offsets inside `[D, D + 15]`. -/
def RHDR_K       : ℕ := 0
def RHDR_BWORD   : ℕ := 1
def RHDR_OPCOUNT : ℕ := 2
def RHDR_OUT     : ℕ := 3
def RHDR_BUF     : ℕ := 4
def RHDR_K1      : ℕ := 5
def RHDR_K2      : ℕ := 6
def RHDR_V       : ℕ := 7

/-- Total private memory footprint in words for a restarting dictionary of capacity `k`:
`dictMemSize k + 3 * k + 16 = 703 * k + 716`. -/
def rdictMemSize (k : ℕ) : ℕ := dictMemSize k + 3 * k + RDICT_HDR_SIZE

theorem rdictMemSize_eq (k : ℕ) : rdictMemSize k = 703 * k + 716 := by
  unfold rdictMemSize dictMemSize RDICT_HDR_SIZE; omega

/-- Minimum dictionary capacity `k_min = 2 ^ 69` ensuring `8 * C_dictFail ≤ k_min ^ 7`
(and `K0 ≤ k_min`), so every single attempt fails with probability at most `1/8`. -/
def rdictKMin : ℕ := 2 ^ 69

theorem rdictKMin_ge_two : 2 ≤ rdictKMin := by
  unfold rdictKMin
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 1 ≤ 69 by omega))

theorem rdictKMin_ge_K0 : K0 ≤ rdictKMin := by
  unfold K0 rdictKMin
  exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 12 ≤ 69 by omega))

theorem eight_mul_C_dictFail_le_rdictKMin_pow : 8 * C_dictFail ≤ rdictKMin ^ 7 := by
  have hSpace : C_badSpace = 2 ^ 176 := by
    unfold C_badSpace
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, show (64 : ℕ) = 2 ^ 6 by norm_num,
      ← pow_mul, ← pow_mul, ← pow_add]
  have hQueue : C_badQueue ≤ 2 ^ 280 := by
    unfold C_badQueue
    have hfac : Nat.factorial 40 ≤ 40 ^ 40 := Nat.factorial_le_pow 40
    have h40 : 40 ^ 40 ≤ 64 ^ 40 := Nat.pow_le_pow_left (by norm_num) 40
    have h64 : 64 ^ 40 * 16 ^ 10 = 2 ^ 280 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, show (16 : ℕ) = 2 ^ 4 by norm_num,
        ← pow_mul, ← pow_mul, ← pow_add]
    calc Nat.factorial 40 * 16 ^ 10
        ≤ 40 ^ 40 * 16 ^ 10 := Nat.mul_le_mul_right _ hfac
      _ ≤ 64 ^ 40 * 16 ^ 10 := Nat.mul_le_mul_right _ h40
      _ = 2 ^ 280 := h64
  have hBlocks : C_badBlocks ≤ 2 ^ 479 := by
    unfold C_badBlocks
    have h9 : 9 * 9 ^ 8 ≤ 2 ^ 29 := by norm_num
    have h34_17 : 34 ^ 17 ≤ 2 ^ 87 := by norm_num
    have h34 : 34 ^ 68 ≤ 2 ^ 348 := by
      calc 34 ^ 68 = (34 ^ 17) ^ 4 := by rw [← pow_mul]
        _ ≤ (2 ^ 87) ^ 4 := Nat.pow_le_pow_left h34_17 4
        _ = 2 ^ 348 := by rw [← pow_mul]
    have h64 : 64 ^ 17 = 2 ^ 102 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
    calc 9 * 9 ^ 8 * 34 ^ 68 * 64 ^ 17
        ≤ 2 ^ 29 * 2 ^ 348 * 2 ^ 102 := by
          rw [h64]
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h9 h34)
      _ = 2 ^ 479 := by rw [← pow_add, ← pow_add]
  have h176 : 2 ^ 176 ≤ 2 ^ 477 :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide)
  have h280 : 2 ^ 280 ≤ 2 ^ 477 :=
    pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide)
  have h496 : 1 + 401 + 88 + 2 + 4 ≤ 2 ^ 477 :=
    le_trans (by decide : 1 + 401 + 88 + 2 + 4 ≤ 2 ^ 9)
      (pow_le_pow_right₀ (by decide : (1 : ℕ) ≤ 2) (by decide))
  have hFail : C_dictFail ≤ 2 ^ 480 := by
    unfold C_dictFail
    set p : ℕ := 2 ^ 477
    have h479 : 2 ^ 479 = 4 * p := by
      dsimp only [p]
      rw [show (479 : ℕ) = 477 + 2 by decide, pow_add, mul_comm, show (2 ^ 2 : ℕ) = 4 by decide]
    have h480 : 2 ^ 480 = 8 * p := by
      dsimp only [p]
      rw [show (480 : ℕ) = 477 + 3 by decide, pow_add, mul_comm, show (2 ^ 3 : ℕ) = 8 by decide]
    rw [hSpace, h480]
    have hB' : C_badBlocks ≤ 4 * p := h479 ▸ hBlocks
    have h1' : 2 ^ 176 ≤ p := h176
    have hQ' : C_badQueue ≤ p := hQueue.trans h280
    have h4' : 1 + 401 + 88 + 2 + 4 ≤ p := h496
    omega
  have hrhs : rdictKMin ^ 7 = 8 * 2 ^ 480 := by
    unfold rdictKMin
    rw [← pow_mul, show (69 * 7 : ℕ) = 3 + 480 by decide, pow_add, show (2 ^ 3 : ℕ) = 8 by decide]
  rw [hrhs]
  exact Nat.mul_le_mul_left 8 hFail

/-- Unchecked plain dictionary model on caller keys (tracking only the underlying map, without
tag-3 bookkeeping). Used internally to stitch operational restarting runs into `ExecDictSeq`
before transferring to any call-checking `DictModel` (such as `Vizing.DS9.rdictModel`). -/
def rdictPlainModel (w : ℕ) (dp : RDictProcs) : DictModel Vizing.Dict.DictState :=
  fun ds f args =>
    if f = dp.fInit then
      match args with
      | [_, _, _] => some (0, Vizing.Dict.DictState.empty)
      | _ => none
    else if f = dp.fLookup then
      match args with
      | [_, k1, k2] =>
        match ds (k1, k2) with
        | none => some (0, ds)
        | some v => if v + 1 < 2 ^ w then some (v + 1, ds) else none
      | _ => none
    else if f = dp.fInsert then
      match args with
      | [_, k1, k2, v] => some (0, Function.update ds (k1, k2) (some v))
      | _ => none
    else if f = dp.fDelete then
      match args with
      | [_, k1, k2] => some (0, Function.update ds (k1, k2) none)
      | _ => none
    else if f = dp.fClear then
      match args with
      | [_] => some (0, Vizing.Dict.DictState.empty)
      | _ => none
    else
      none

/-- Offset of the underlying `Vizing/Dict` buffer from `D`. -/
def roffBuf : ℕ := RDICT_HDR_SIZE

/-- Offset of the `outK1` enum buffer from `D`. -/
def roffK1 (k : ℕ) : ℕ := RDICT_HDR_SIZE + dictMemSize k

/-- Offset of the `outK2` enum buffer from `D`. -/
def roffK2 (k : ℕ) : ℕ := RDICT_HDR_SIZE + dictMemSize k + k

/-- Offset of the `outV` enum buffer from `D`. -/
def roffV (k : ℕ) : ℕ := RDICT_HDR_SIZE + dictMemSize k + 2 * k

/-- Parameter validity for a restarting dictionary session `(k, bWord)` at word size `w`. -/
def RDictParamsOk (w k bWord : ℕ) : Prop :=
  2 ≤ k ∧ 4096 < 2 ^ w ∧ rdictMemSize k < 2 ^ w ∧
  (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w)

theorem RDictParamsOk.dictMemSize_lt {w k bWord : ℕ} (h : RDictParamsOk w k bWord) :
    dictMemSize k < 2 ^ w := by
  have := h.2.2.1; unfold rdictMemSize RDICT_HDR_SIZE at this; omega

theorem RDictParamsOk.k_lt {w k bWord : ℕ} (h : RDictParamsOk w k bWord) : k < 2 ^ w := by
  have := h.dictMemSize_lt; unfold dictMemSize at this; omega

theorem RDictParamsOk.four_k_lt {w k bWord : ℕ} (h : RDictParamsOk w k bWord) : 4 * k < 2 ^ w := by
  have := h.dictMemSize_lt; unfold dictMemSize at this; omega

theorem RDictParamsOk.bWord_lt {w k bWord : ℕ} (_h : RDictParamsOk w k bWord)
    (hb : bWord < 2 ^ w) : bWord < 2 ^ w := hb

/-- At any word size `w` with `4096 < 2 ^ w`, taking `bWord = w / 2` satisfies all `bWord`
constraints of `RDictParamsOk` whenever `2 ≤ k` and `rdictMemSize k < 2 ^ w`. -/
theorem rdictParamsOk_halfWord {w k : ℕ} (hk : 2 ≤ k) (h4096 : 4096 < 2 ^ w)
    (hmem : rdictMemSize k < 2 ^ w) : RDictParamsOk w k (w / 2) := by
  have hw13 : 13 ≤ w := by
    by_contra hlt
    have hle : w ≤ 12 := by omega
    have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hle
    norm_num at hpow; omega
  refine ⟨hk, h4096, hmem, fun _ => ⟨by omega, by omega, by omega, ?_, ?_⟩⟩
  · unfold dictBk dictLogK
    have hk_lt : k < 2 ^ w := by unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hmem; omega
    have hlog_lt : Nat.log 2 k < w := Nat.log_lt_of_lt_pow (by omega) hk_lt
    omega
  · have h3w : 6 * (w / 2) ≤ 3 * w := by omega
    have h2w : 3 * w < 2 ^ w := by
      clear hk h4096 hmem h3w
      induction w, hw13 using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        rw [pow_succ']
        have : 3 ≤ 2 ^ n := by
          have : 2 ^ 13 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
          norm_num at this; omega
        omega
    omega

/-! ### 3. Wrapper memory state and representation invariant -/

/-- Concrete memory state of the restarting dictionary wrapper at base address `D`. -/
structure RDictState where
  k : ℕ
  bWord : ℕ
  opCount : ℕ
  outVal : ℕ
  ms : DictMemState
  o1 : List ℕ
  o2 : List ℕ
  ov : List ℕ

/-- 16-word wrapper header list for state `rs` at base address `D`. -/
def RDictState.hdrList (rs : RDictState) (D : ℕ) : List ℕ :=
  [rs.k, rs.bWord, rs.opCount, rs.outVal,
   D + roffBuf, D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k,
   0, 0, 0, 0, 0, 0, 0, 0]

@[simp, sep_len] theorem RDictState.hdrList_length (rs : RDictState) (D : ℕ) :
    (rs.hdrList D).length = RDICT_HDR_SIZE := rfl

/-- Well-formedness of the enum buffer lengths and underlying `DictMemState`. -/
def RDictState.WF (rs : RDictState) : Prop :=
  rs.ms.WF rs.k ∧ rs.o1.length = rs.k ∧ rs.o2.length = rs.k ∧ rs.ov.length = rs.k

/-- Separation-logic assertion owning the entire `rdictMemSize rs.k`-word private block at `D`. -/
def RDictState.toAssn (rs : RDictState) (D : ℕ) : Assn :=
  Assn.list D (rs.hdrList D) *
  rs.ms.toAssn (D + roffBuf) rs.k *
  Assn.list (D + roffK1 rs.k) rs.o1 *
  Assn.list (D + roffK2 rs.k) rs.o2 *
  Assn.list (D + roffV rs.k) rs.ov

/-- Flat list of all `rdictMemSize rs.k` words owned by `rs.toAssn D`. -/
def RDictState.toList (rs : RDictState) (D : ℕ) : List ℕ :=
  rs.hdrList D ++ rs.ms.toList ++ rs.o1 ++ rs.o2 ++ rs.ov

theorem RDictState.toList_length {rs : RDictState} (hwf : rs.WF) (D : ℕ) :
    (rs.toList D).length = rdictMemSize rs.k := by
  rcases hwf with ⟨hm, h1, h2, h3⟩
  simp only [toList, List.length_append, hdrList_length, DictMemState.toList_length hm, h1, h2, h3,
    rdictMemSize, RDICT_HDR_SIZE]
  omega

theorem RDictState.toAssn_eq_list {rs : RDictState} (hwf : rs.WF) (D : ℕ) :
    rs.toAssn D = Assn.list D (rs.toList D) := by
  rcases hwf with ⟨hm, h1, h2, h3⟩
  have hm_len := DictMemState.toList_length hm
  simp only [toAssn, toList, DictMemState.toAssn_eq_list hm, Assn.list_append, List.length_append,
    hdrList_length, hm_len, h1, h2, roffBuf, roffK1, roffK2, roffV]
  have e : rs.k + rs.k = 2 * rs.k := by omega
  simp only [add_assoc, e]

/-- Split `Assn.list D (List.replicate (rdictMemSize k) 0)` into header, dictionary buffer,
and the three `k`-word enum buffers. -/
theorem replicate_rdictMemSize_split (D k : ℕ) :
    Assn.list D (List.replicate (rdictMemSize k) 0) =
      Assn.list D (List.replicate RDICT_HDR_SIZE 0) *
      Assn.list (D + roffBuf) (List.replicate (dictMemSize k) 0) *
      Assn.list (D + roffK1 k) (List.replicate k 0) *
      Assn.list (D + roffK2 k) (List.replicate k 0) *
      Assn.list (D + roffV k) (List.replicate k 0) := by
  have h1 : rdictMemSize k = RDICT_HDR_SIZE + dictMemSize k + k + k + k := by
    unfold rdictMemSize RDICT_HDR_SIZE; omega
  rw [h1]
  simp only [List.replicate_add, Assn.list_append, List.length_append, List.length_replicate,
    roffBuf, roffK1, roffK2, roffV]
  have e : k + k = 2 * k := by omega
  simp only [add_assoc, e]

/-- Full representation invariant of the restarting dictionary wrapper between `rdict*` calls:
* `rs.k = k`, `rs.bWord = bWord`, `RDictParamsOk w k bWord`, `bWord < 2 ^ w`,
* `rs.WF` and `DictFullInv w k rs.ms ds`,
* `rs.opCount ≤ k / 2`,
* `rs.ms.hdr.getD HDR_POOLLEN 0 ≤ k / 2 + rs.opCount` (so before any op with `opCount < k / 2`,
  `plen < k` holds automatically!),
* `LiveCardLe ds (k / 2)` (so any `dictEnum` produces at most `k / 2` live entries). -/
structure RDictInv (w k bWord : ℕ) (rs : RDictState) (ds : Vizing.Dict.DictState) : Prop where
  hk_eq : rs.k = k
  hbWord_eq : rs.bWord = bWord
  hbWord_lt : bWord < 2 ^ w
  hParams : RDictParamsOk w k bWord
  hWF : rs.WF
  hFull : DictFullInv w k rs.ms ds
  hOpCount : rs.opCount ≤ k / 2
  hPlen_le : rs.ms.hdr.getD HDR_POOLLEN 0 ≤ k / 2 + rs.opCount
  hLive : LiveCardLe ds (k / 2)

theorem RDictInv.plen_lt_of_opCount_lt {w k bWord : ℕ} {rs : RDictState}
    {ds : Vizing.Dict.DictState} (h : RDictInv w k bWord rs ds)
    (hlt : rs.opCount < k / 2) : rs.ms.hdr.getD HDR_POOLLEN 0 < k := by
  have := h.hPlen_le
  omega

theorem RDictInv.enum_length_le {w k bWord : ℕ} {rs : RDictState}
    {ds : Vizing.Dict.DictState} (h : RDictInv w k bWord rs ds) :
    (poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0)).length ≤ k / 2 :=
  poolLiveEntries_length_le_of_liveCardLe h.hFull.1 h.hLive

/-! ### 4. Backend `MeetsPriv` interface and Proposition 5.6 (`dictGood_prob`) hypothesis -/

/-- The six underlying `Vizing/Dict/` procedures proved under `MeetsPriv` (uniformly over every
private memory region `isPriv`), so they can be called inside any private memory region and
framed against wrapper cells. -/
structure DictBackendPriv (w : ℕ) (p : Program)
    (fCreate fClear fLookup fDelete fInsert fEnum : ℕ) where
  K_cr : ℕ
  K_clr : ℕ
  K_ps : ℕ
  K_ff : ℕ
  K_inf : ℕ
  hCreate : MeetsPriv w p fCreate ((dictCreateSpec w).withCost fun x _ => K_cr * (x.1 + 1))
  hClear : MeetsPriv w p fClear ((dictClearSpec w).withCost fun x _ => K_clr * (x.1 + 1))
  hLookup : MeetsPriv w p fLookup ((dictLookupSpec w).withCost fun x _ =>
    (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100)
  hDelete : MeetsPriv w p fDelete ((dictDeleteSpec w).withCost fun x _ =>
    (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90)
  hInsert : MeetsPriv w p fInsert ((dictInsertSpec w).withCost fun x _ =>
    (if x.2.1.isFast then K_ff + K_inf else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160)
  hEnum : MeetsPriv w p fEnum ((dictEnumSpec w).withCost fun x _ =>
    90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))

/-- Uniform `O(1)` operation-cost constant when `fallback = 0` (covering both small mode `k < K0`
and big fast mode `k ≥ K0 ∧ fallback = 0`). -/
def DictBackendPriv.opConst {w : ℕ} {p : Program}
    {fCr fClr fLk fDel fIns fEn : ℕ} (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) : ℕ :=
  max (B.K_ff + B.K_inf) (B.K_ps * K0) + 160

theorem DictBackendPriv.lookup_cost_le {w k : ℕ} {p : Program}
    {fCr fClr fLk fDel fIns fEn : ℕ} (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn)
    {ms : DictMemState} {ds : Vizing.Dict.DictState}
    (hFull : DictFullInv w k ms ds) (hfb : ms.hdr.getD HDR_FALLBACK 0 = 0) :
    (if ms.isFast then B.K_ff else B.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 100 ≤ B.opConst := by
  unfold opConst
  cases ms with
  | small st =>
    have hk : k < K0 := hFull.1.hShape
    have hpl : st.hdr.getD HDR_POOLLEN 0 ≤ k := hFull.1.hPlen
    have h1 : st.hdr.getD HDR_POOLLEN 0 + 1 ≤ K0 := by omega
    have hmul : B.K_ps * (st.hdr.getD HDR_POOLLEN 0 + 1) ≤ B.K_ps * K0 :=
      Nat.mul_le_mul_left _ h1
    simp only [DictMemState.isFast, DictMemState.hdr, Bool.false_eq_true, ↓reduceIte]
    have := le_max_right (B.K_ff + B.K_inf) (B.K_ps * K0)
    omega
  | big st =>
    dsimp only [DictMemState.hdr] at hfb
    have hf : (DictMemState.big st).isFast = true := by
      unfold DictMemState.isFast; exact decide_eq_true hfb
    simp only [hf, ↓reduceIte]
    have := le_max_left (B.K_ff + B.K_inf) (B.K_ps * K0)
    omega

theorem DictBackendPriv.delete_cost_le {w k : ℕ} {p : Program}
    {fCr fClr fLk fDel fIns fEn : ℕ} (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn)
    {ms : DictMemState} {ds : Vizing.Dict.DictState}
    (hFull : DictFullInv w k ms ds) (hfb : ms.hdr.getD HDR_FALLBACK 0 = 0) :
    (if ms.isFast then B.K_ff else B.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 90 ≤ B.opConst := by
  have := B.lookup_cost_le hFull hfb
  omega

theorem DictBackendPriv.insert_cost_le {w k : ℕ} {p : Program}
    {fCr fClr fLk fDel fIns fEn : ℕ} (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn)
    {ms : DictMemState} {ds : Vizing.Dict.DictState}
    (hFull : DictFullInv w k ms ds) (hfb : ms.hdr.getD HDR_FALLBACK 0 = 0) :
    (if ms.isFast then B.K_ff + B.K_inf else B.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 160 ≤
      B.opConst := by
  unfold opConst
  cases ms with
  | small st =>
    have hk : k < K0 := hFull.1.hShape
    have hpl : st.hdr.getD HDR_POOLLEN 0 ≤ k := hFull.1.hPlen
    have h1 : st.hdr.getD HDR_POOLLEN 0 + 1 ≤ K0 := by omega
    have hmul : B.K_ps * (st.hdr.getD HDR_POOLLEN 0 + 1) ≤ B.K_ps * K0 :=
      Nat.mul_le_mul_left _ h1
    simp only [DictMemState.isFast, DictMemState.hdr, Bool.false_eq_true, ↓reduceIte]
    have := le_max_right (B.K_ff + B.K_inf) (B.K_ps * K0)
    omega
  | big st =>
    dsimp only [DictMemState.hdr] at hfb
    have hf : (DictMemState.big st).isFast = true := by
      unfold DictMemState.isFast; exact decide_eq_true hfb
    simp only [hf, ↓reduceIte]
    have := le_max_left (B.K_ff + B.K_inf) (B.K_ps * K0)
    omega

/-- All key/value arguments of a `DictOp` fit in `w`-bit words. -/
def DictOpWordsOk (w : ℕ) : DictOp → Prop
  | .lookup k1 k2 => k1 < 2 ^ w ∧ k2 < 2 ^ w
  | .delete k1 k2 => k1 < 2 ^ w ∧ k2 < 2 ^ w
  | .insert k1 k2 val => k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ val < 2 ^ w

/-- Region indicator for the underlying dictionary buffer `[pBuf, pBuf + dictMemSize k)` together
with the 1-word lookup output cell `outPtr`. -/
def dictBufPriv (pBuf k outPtr : ℕ) (a : ℕ) : Bool :=
  decide (pBuf ≤ a ∧ a < pBuf + dictMemSize k) || decide (a = outPtr)

/-- Sequential execution of `ops : List DictOp` on the backend procedures `(fLk, fDel, fIns)`
confined to `[pBuf, pBuf + dictMemSize k) ∪ {outPtr}` keeps `mem (pBuf + 3) = 0` (`HDR_FALLBACK = 0`)
at every step. -/
inductive DictOpsStayFast (w : ℕ) (p : Program) (fLk fDel fIns : ℕ) (ω : ℕ → Bool)
    (k pBuf outPtr : ℕ) : List DictOp → (ℕ → ℕ) → ℕ → Prop
  | nil (mem : ℕ → ℕ) (pos : ℕ) :
      mem (pBuf + HDR_FALLBACK) = 0 →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr [] mem pos
  | cons_lookup {k1 k2 : ℕ} {rest : List DictOp} {mem : ℕ → ℕ} {pos c : ℕ}
      {body : Stmt} {o : Outcome} {st' : State} :
      mem (pBuf + HDR_FALLBACK) = 0 →
      p.procs[fLk]? = some body →
      RunsO (Oracle.priv fun a => !dictBufPriv pBuf k outPtr a) w p ω body
        (startState [pBuf, k1, k2, outPtr] mem pos) () o st' () c →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr rest st'.mem st'.pos →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr (.lookup k1 k2 :: rest) mem pos
  | cons_delete {k1 k2 : ℕ} {rest : List DictOp} {mem : ℕ → ℕ} {pos c : ℕ}
      {body : Stmt} {o : Outcome} {st' : State} :
      mem (pBuf + HDR_FALLBACK) = 0 →
      p.procs[fDel]? = some body →
      RunsO (Oracle.priv fun a => !dictBufPriv pBuf k outPtr a) w p ω body
        (startState [pBuf, k1, k2] mem pos) () o st' () c →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr rest st'.mem st'.pos →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr (.delete k1 k2 :: rest) mem pos
  | cons_insert {k1 k2 val : ℕ} {rest : List DictOp} {mem : ℕ → ℕ} {pos c : ℕ}
      {body : Stmt} {o : Outcome} {st' : State} :
      mem (pBuf + HDR_FALLBACK) = 0 →
      p.procs[fIns]? = some body →
      RunsO (Oracle.priv fun a => !dictBufPriv pBuf k outPtr a) w p ω body
        (startState [pBuf, k1, k2, val] mem pos) () o st' () c →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr rest st'.mem st'.pos →
      DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr (.insert k1 k2 val :: rest) mem pos

/-- A single dictionary attempt (`dictCreate` followed by `ops`) stays in fast mode
(`mem (pBuf + 3) = 0` throughout) on random tape `ω` starting at `pos`. -/
def DictAttemptStaysFast (w : ℕ) (p : Program) (fCr fLk fDel fIns : ℕ)
    (k bWord pBuf outPtr : ℕ) (ops : List DictOp) (mem : ℕ → ℕ) (pos : ℕ) (ω : ℕ → Bool) : Prop :=
  ∃ body o st₀ c₀,
    p.procs[fCr]? = some body ∧
    RunsO (Oracle.priv fun a => !dictBufPriv pBuf k outPtr a) w p ω body
      (startState [pBuf, k, bWord] mem pos) () o st₀ () c₀ ∧
    DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr ops st₀.mem st₀.pos

/-- Hypothesis packaging Proposition 5.6 ([DietzfelbingerH90], `dictGood_prob`) for
an underlying dictionary backend `(fCr, fLk, fDel, fIns)`:
1. `dictGood_prob`: for every `k ≥ 1`, valid `bWord`, and fixed `ops` of length `≤ k`,
   `coins {ω | ¬ DictGood k bWord ops ω} ≤ C_fail / k ^ 7`.
2. `dictGood_staysFast`: whenever `DictGood k bWord ops (fun i => ω (pos + i))` holds, running
   `dictCreate` followed by `ops` from a zeroed `dictMemSize k`-word buffer never sets
   `HDR_FALLBACK ≠ 0`. -/
structure DictProp56Hyp (w : ℕ) (p : Program) (fCr fLk fDel fIns : ℕ) where
  C_fail : ℕ
  DictGood : ℕ → ℕ → List DictOp → (ℕ → Bool) → Prop
  dictGood_prob :
    ∀ (k bWord : ℕ) (ops : List DictOp),
      1 ≤ k → 4096 < 2 ^ w → dictMemSize k < 2 ^ w →
      (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) →
      ops.length ≤ k → (∀ op ∈ ops, DictOpWordsOk w op) →
      WordRAM.coins {ω | ¬ DictGood k bWord ops ω} ≤
        (C_fail : ENNReal) / (k : ENNReal) ^ 7
  dictGood_staysFast :
    ∀ (k bWord pBuf outPtr : ℕ) (ops : List DictOp) (mem : ℕ → ℕ) (pos : ℕ) (ω : ℕ → Bool),
      1 ≤ k → 4096 < 2 ^ w → dictMemSize k < 2 ^ w →
      pBuf + dictMemSize k ≤ 2 ^ w → outPtr < 2 ^ w →
      (outPtr < pBuf ∨ pBuf + dictMemSize k ≤ outPtr) →
      (K0 ≤ k → 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ dictBk k ≤ bWord ∧ 6 * bWord < 2 ^ w) →
      bWord < 2 ^ w →
      ops.length ≤ k → (∀ op ∈ ops, DictOpWordsOk w op) →
      (∀ a, pBuf ≤ a → a < pBuf + dictMemSize k → mem a = 0) →
      (∀ a, mem a < 2 ^ w) →
      DictGood k bWord ops (fun i => ω (pos + i)) →
      DictAttemptStaysFast w p fCr fLk fDel fIns k bWord pBuf outPtr ops mem pos ω

/-- Non-vacuity check: `Vizing.Dict.dictProgram_specs` already provides the `isPriv = fun _ => true`
specialization (`Oracle.none`) of all six backend specifications for `dictProgram`. -/
theorem dictProgram_backend_oracle_none {w : ℕ} (hw : 2 < 2 ^ w) :
    ∃ (K_cr K_clr K_ps K_ff K_inf : ℕ),
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictCreate")
        (((dictCreateSpec w).withCost fun x _ => K_cr * (x.1 + 1)).toOSpec Unit) ∧
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictClear")
        (((dictClearSpec w).withCost fun x _ => K_clr * (x.1 + 1)).toOSpec Unit) ∧
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictLookup")
        (((dictLookupSpec w).withCost fun x _ =>
          (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100).toOSpec Unit) ∧
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictDelete")
        (((dictDeleteSpec w).withCost fun x _ =>
          (if x.2.1.isFast then K_ff else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90).toOSpec Unit) ∧
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictInsert")
        (((dictInsertSpec w).withCost fun x _ =>
          (if x.2.1.isFast then K_ff + K_inf else K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).toOSpec Unit) ∧
      OMeets (Oracle.priv fun _ => false) w dictProgram (dictIdx "dictEnum")
        (((dictEnumSpec w).withCost fun x _ =>
          90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)).toOSpec Unit) := by
  obtain ⟨S⟩ := dictProgram_specs hw
  exact ⟨S.K_cr, S.K_clr, S.K_ps, S.K_ff, S.K_inf,
    meets_iff_omeets_none.mp S.hCreate,
    meets_iff_omeets_none.mp S.hClear,
    meets_iff_omeets_none.mp S.hLookup,
    meets_iff_omeets_none.mp S.hDelete,
    meets_iff_omeets_none.mp S.hInsert,
    meets_iff_omeets_none.mp S.hEnum⟩

end Vizing.DictWrap
