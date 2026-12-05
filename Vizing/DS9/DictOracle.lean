module

public import Vizing.Prob.HashCond
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.OracleSpec
public import WordRAM.Sep.Tactic
import Mathlib.Tactic

/-!
# Section 9 dictionary oracle (`DictState`, `rdict*`, call-checking model, key tagging)

This file defines the call-checking oracle interface for the single restarting dynamic dictionary
of Proposition 5.6 (`ds.tex`, Section 5.2):

* `DictState := (ℕ × ℕ) → Option ℕ` — the abstract finite map matching `Vizing/Dict/Model.lean`.
* Tag-`3` bookkeeping keys (`k1 % 4 = 3`) stored inside `DictState` while the dictionary is open:
  `(3, 0) ↦ some D` (handle), `(3, 1) ↦ some K` (capacity), `(3, 2) ↦ some bWord` (limb width),
  optionally `(3, 4) ↦ some κ` (`keyDictColors`, upper bound on the second key part `k2` of
  inserted caller keys), and optionally `(3, 5) ↦ some B` (`keyDictKeys`, strict upper bound on
  the first key part `k1` of inserted caller keys). Closed states have `ds (3, 0) = none`. Caller
  keys use tags `0` (`φ'`), `1` (`ψ`), and `2` (multigraph parallel-edge lookup); tag `3` is never
  passed by a caller.
* `dictSeed b ds` — seeds `keyDictColors` with `b : Option ℕ` (`none` leaves `ds` unchanged by
  `rfl`, `some κ` sets `(3, 4) ↦ some κ`).
* `dictSeedKeys b ds` — seeds `keyDictKeys` with `b : Option ℕ` (`none` leaves `ds` unchanged by
  `rfl`, `some B` sets `(3, 5) ↦ some B`).
* `ColorInRange ds k2` — `∀ κ, ds keyDictColors = some κ → k2 ≤ κ`.
* `KeyInRange ds k1` — `∀ B, ds keyDictKeys = some B → k1 < B`.
* `dictCleanState D K ds` — static shared-dictionary invariant (open at `(D, K)`, no live keys
  of tags `0`–`2`, `ds keyDictColors = none`, and `ds keyDictKeys = none`, unfolding identically
  to `Vizing.dictCleanInv`).
* `LiveTagCardLe ds tag M` — at most `M` live keys of tag `tag`; bounding each of tags `0`, `1`,
  `2` by `K / 8` gives at most `3 * (K / 8) ≤ K / 2` live caller keys (`liveCallerCardLe_of_tags`).
* `RDictProcs` — the five dictionary procedure indices (`rdictInit`, `rdictLookup`, `rdictInsert`,
  `rdictDelete`, `rdictClear`) together with `memSize : ℕ → ℕ` (`rdictMemSize`), `kMin : ℕ`
  (`k_min` with `8 * C_dictFail ≤ k_min ^ 7`), `colorBound : Option ℕ := none`, and
  `keyBound : Option ℕ := none` (both defaulting to no bound, as in the hash-table implementation
  of `DictWrap`), plus `RDictProcs.KeyBoundFits dp K` (`∀ B, dp.keyBound = some B → B ≤ K`).
* `RDictInitOk` and `rdictModel w dp isPriv` (`DictModel DictState`):
  - `rdictInit(D, K, bWord)` is accepted only when closed (`ds (3, 0) = none`), `RDictInitOk`
    holds (`2 ≤ K`, `dp.kMin ≤ K`, `4096 < 2 ^ w`, `1 ≤ bWord`, `2 * bWord ≤ w ≤ 3 * bWord`,
    `Nat.log 2 K / 2 ≤ bWord`, `[D, D + dp.memSize K)` inside `isPriv` and below `2 ^ w`), and
    `dp.KeyBoundFits K`, opening the dictionary to
    `dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))`.
  - `rdictLookup(D, k1, k2)` and `rdictDelete(D, k1, k2)` are accepted only with the open handle
    `ds (3, 0) = some D` and caller tags `k1 % 4 < 3` (with `v + 1 < 2 ^ w` for lookups).
  - `rdictInsert(D, k1, k2, v)` is accepted only with the open handle `ds (3, 0) = some D`,
    capacity `ds (3, 1) = some K`, caller tag `k1 % 4 < 3`, `ColorInRange ds k2`,
    `KeyInRange ds k1`, and
    `LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8)`.
  - `rdictClear(D)` is accepted only with the open handle `ds (3, 0) = some D`, closing the
    dictionary back to `DictState.empty`.
* `rdictOracle w dp isPriv` (`Oracle.ofModel dp.isHash isPriv (rdictModel w dp isPriv)`) and the
  five pure oracle specifications `rdict{Init,Lookup,Insert,Delete,Clear}Spec` + `*_omeets`.
* Disjoint key-tagging constructors `keyPhi` (`tag = 0`), `keyPsi` (`tag = 1`), `keyPar` (`tag = 2`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Abstract dictionary state, tag-3 bookkeeping, and per-tag live-key bounds -/

/-- Abstract state of the dynamic dictionary: a finite partial map from `(k1, k2) : ℕ × ℕ` to
values in `ℕ` (matching `Vizing/Dict/Model.lean`). -/
abbrev DictState := (ℕ × ℕ) → Option ℕ

/-- The empty (closed) dictionary state. -/
def DictState.empty : DictState := fun _ => none

/-- Model-internal bookkeeping keys (`tag = 3`, never passed by callers). -/
def keyDictHandle : ℕ × ℕ := (3, 0)
def keyDictCap    : ℕ × ℕ := (3, 1)
def keyDictBWord  : ℕ × ℕ := (3, 2)
def keyDictColors : ℕ × ℕ := (3, 4)
def keyDictKeys   : ℕ × ℕ := (3, 5)

/-- Seed a dictionary state with an optional upper bound on the second part of inserted keys.
With `none` (the default hash-table mode), the state is unchanged by `rfl`. -/
def dictSeed : Option ℕ → DictState → DictState
  | none, ds => ds
  | some κ, ds => Function.update ds keyDictColors (some κ)

/-- Seed a dictionary state with an optional strict upper bound on the first part of inserted keys.
With `none` (the default hash-table mode), the state is unchanged by `rfl`. -/
def dictSeedKeys : Option ℕ → DictState → DictState
  | none, ds => ds
  | some B, ds => Function.update ds keyDictKeys (some B)

@[simp] theorem dictSeedKeys_none (ds : DictState) : dictSeedKeys none ds = ds := rfl

/-- Upper-bound check on the second key part `k2` of an inserted caller key: whenever a bound `κ`
is recorded at `keyDictColors`, `k2 ≤ κ`. -/
def ColorInRange (ds : DictState) (k2 : ℕ) : Prop :=
  ∀ κ, ds keyDictColors = some κ → k2 ≤ κ

/-- Strict upper-bound check on the first key part `k1` of an inserted caller key: whenever a bound
`B` is recorded at `keyDictKeys`, `k1 < B`. -/
def KeyInRange (ds : DictState) (k1 : ℕ) : Prop :=
  ∀ B, ds keyDictKeys = some B → k1 < B

/-- Open dictionary state immediately after `rdictInit(D, K, bWord)`: all caller keys (`tag < 3`)
are `none`, and the tag-`3` bookkeeping keys hold `D`, `K`, and `bWord`. -/
def dictOpenState (D K bWord : ℕ) : DictState :=
  Function.update
    (Function.update
      (Function.update DictState.empty keyDictHandle (some D))
      keyDictCap (some K))
    keyDictBWord (some bWord)

@[simp] theorem dictOpenState_handle (D K bWord : ℕ) :
    dictOpenState D K bWord (3, 0) = some D := by
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord]

@[simp] theorem dictOpenState_cap (D K bWord : ℕ) :
    dictOpenState D K bWord (3, 1) = some K := by
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord]

@[simp] theorem dictOpenState_bWord (D K bWord : ℕ) :
    dictOpenState D K bWord (3, 2) = some bWord := by
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord]

@[simp] theorem dictOpenState_colors (D K bWord : ℕ) :
    dictOpenState D K bWord keyDictColors = none := by
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord, keyDictColors, DictState.empty]

@[simp] theorem dictOpenState_keys (D K bWord : ℕ) :
    dictOpenState D K bWord keyDictKeys = none := by
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord, keyDictKeys, DictState.empty]

theorem dictOpenState_of_tag_lt_three (D K bWord : ℕ) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) :
    dictOpenState D K bWord k = none := by
  have h0 : k ≠ (3, 0) := fun h => by subst h; omega
  have h1 : k ≠ (3, 1) := fun h => by subst h; omega
  have h2 : k ≠ (3, 2) := fun h => by subst h; omega
  simp [dictOpenState, keyDictHandle, keyDictCap, keyDictBWord, DictState.empty, h0, h1, h2]

/-- Static shared-dictionary invariant: the single dictionary for the run is open at handle `D`
with capacity `K`, no caller key of tag `0`, `1`, or `2` is live, and neither a color bound nor a
key bound is active (`ds keyDictColors = none` and `ds keyDictKeys = none`). Unfolds identically
to `Vizing.dictCleanInv` of `Vizing/Sec10Prog/ExtendToSpec.lean`. -/
def dictCleanState (D K : ℕ) (ds : DictState) : Prop :=
  ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none) ∧
  ds keyDictColors = none ∧
  ds keyDictKeys = none

theorem dictCleanState_of_dictOpenState (D K bWord : ℕ) :
    dictCleanState D K (dictOpenState D K bWord) :=
  ⟨dictOpenState_handle D K bWord, dictOpenState_cap D K bWord,
   fun _ hk => dictOpenState_of_tag_lt_three D K bWord hk,
   dictOpenState_colors D K bWord, dictOpenState_keys D K bWord⟩

theorem dictCleanState.open_eq {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ds (3, 0) = some D := h.1

theorem dictCleanState.cap_eq {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ds (3, 1) = some K := h.2.1

theorem dictCleanState.caller_empty {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none := h.2.2.1

theorem dictCleanState.colors_none {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ds keyDictColors = none := h.2.2.2.1

theorem dictCleanState.keys_none {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ds keyDictKeys = none := h.2.2.2.2

theorem dictCleanState.tag0_empty {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

theorem dictCleanState.tag1_empty {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

theorem dictCleanState.tag2_empty {D K : ℕ} {ds : DictState} (h : dictCleanState D K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none :=
  fun k hk => h.caller_empty k (by omega)

theorem dictCleanState_of_tags {D K : ℕ} {ds : DictState}
    (hopen : ds (3, 0) = some D) (hcap : ds (3, 1) = some K)
    (h0 : ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds k = none)
    (h1 : ∀ k : ℕ × ℕ, k.1 % 4 = 1 → ds k = none)
    (h2 : ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none)
    (hcol : ds keyDictColors = none)
    (hkeys : ds keyDictKeys = none) :
    dictCleanState D K ds := by
  refine ⟨hopen, hcap, fun k hk => ?_, hcol, hkeys⟩
  interval_cases hm : k.1 % 4
  · exact h0 k hm
  · exact h1 k hm
  · exact h2 k hm

/-- Restriction of a `DictState` to caller keys (`k1 % 4 < 3`), matching the contents of the real
dictionary implementation. -/
def dictCallerState (ds : DictState) : DictState :=
  fun k => if k.1 % 4 < 3 then ds k else none

theorem dictCallerState_empty : dictCallerState DictState.empty = DictState.empty := by
  funext k; simp [dictCallerState, DictState.empty]

theorem dictCallerState_open (D K bWord : ℕ) :
    dictCallerState (dictOpenState D K bWord) = DictState.empty := by
  funext k
  unfold dictCallerState
  split_ifs with hk
  · exact dictOpenState_of_tag_lt_three D K bWord hk
  · rfl

theorem dictCallerState_apply_of_lt {ds : DictState} {k : ℕ × ℕ} (hk : k.1 % 4 < 3) :
    dictCallerState ds k = ds k := by
  simp [dictCallerState, hk]

theorem dictCallerState_update_of_lt {ds : DictState} {k : ℕ × ℕ} (hk : k.1 % 4 < 3)
    (v : Option ℕ) :
    dictCallerState (Function.update ds k v) = Function.update (dictCallerState ds) k v := by
  funext p
  by_cases hp : p = k
  · subst hp; simp [dictCallerState, hk]
  · simp [dictCallerState, Function.update_of_ne hp]

/-- The live entries of `ds` with key tag `k.1 % 4 = tag` number at most `M`: there is a
duplicate-free list of length `≤ M` containing every live key of tag `tag`. -/
def LiveTagCardLe (ds : DictState) (tag M : ℕ) : Prop :=
  ∃ keys : List (ℕ × ℕ), keys.Nodup ∧ keys.length ≤ M ∧
    ∀ k, k.1 % 4 = tag → ds k ≠ none → k ∈ keys

theorem liveTagCardLe_mono {ds : DictState} {tag M M' : ℕ} (hMM' : M ≤ M')
    (h : LiveTagCardLe ds tag M) : LiveTagCardLe ds tag M' := by
  obtain ⟨keys, hnd, hlen, hmem⟩ := h
  exact ⟨keys, hnd, le_trans hlen hMM', hmem⟩

theorem liveTagCardLe_of_empty {ds : DictState} {tag M : ℕ}
    (hempty : ∀ k, k.1 % 4 = tag → ds k = none) : LiveTagCardLe ds tag M :=
  ⟨[], List.nodup_nil, Nat.zero_le M, fun k hk hne => absurd (hempty k hk) hne⟩

theorem liveTagCardLe_of_finset {ds : DictState} {tag M : ℕ} (S : Finset (ℕ × ℕ))
    (hcard : S.card ≤ M) (hmem : ∀ k, k.1 % 4 = tag → ds k ≠ none → k ∈ S) :
    LiveTagCardLe ds tag M :=
  ⟨S.toList, S.nodup_toList, by simpa using hcard,
    fun k hk hne => Finset.mem_toList.mpr (hmem k hk hne)⟩

theorem liveTagCardLe_update_other_tag {ds : DictState} {tag M : ℕ} {p : ℕ × ℕ}
    (hp : p.1 % 4 ≠ tag) (v : Option ℕ) (h : LiveTagCardLe ds tag M) :
    LiveTagCardLe (Function.update ds p v) tag M := by
  obtain ⟨keys, hnd, hlen, hmem⟩ := h
  refine ⟨keys, hnd, hlen, fun k hk hne => hmem k hk ?_⟩
  have hpk : k ≠ p := fun heq => hp (heq ▸ hk)
  rwa [Function.update_of_ne hpk] at hne

theorem liveTagCardLe_update_none {ds : DictState} {tag M : ℕ} (p : ℕ × ℕ)
    (h : LiveTagCardLe ds tag M) :
    LiveTagCardLe (Function.update ds p none) tag M := by
  obtain ⟨keys, hnd, hlen, hmem⟩ := h
  refine ⟨keys, hnd, hlen, fun k hk hne => hmem k hk ?_⟩
  by_cases hpk : k = p
  · subst hpk; simp at hne
  · rwa [Function.update_of_ne hpk] at hne

/-- If each of the three caller tags `0`, `1`, `2` has at most `K / 8` live keys, then the
caller-restricted dictionary `dictCallerState ds` has at most `K / 2` live keys in total. -/
theorem liveCallerCardLe_of_tags {ds : DictState} {K : ℕ}
    (h0 : LiveTagCardLe ds 0 (K / 8))
    (h1 : LiveTagCardLe ds 1 (K / 8))
    (h2 : LiveTagCardLe ds 2 (K / 8)) :
    ∃ keys : List (ℕ × ℕ), keys.Nodup ∧ keys.length ≤ K / 2 ∧
      ∀ k, dictCallerState ds k ≠ none → k ∈ keys := by
  obtain ⟨l0, hnd0, hlen0, hmem0⟩ := h0
  obtain ⟨l1, hnd1, hlen1, hmem1⟩ := h1
  obtain ⟨l2, hnd2, hlen2, hmem2⟩ := h2
  let s0 := l0.filter (fun k => k.1 % 4 == 0)
  let s1 := l1.filter (fun k => k.1 % 4 == 1)
  let s2 := l2.filter (fun k => k.1 % 4 == 2)
  have hnd_s0 : s0.Nodup := hnd0.filter _
  have hnd_s1 : s1.Nodup := hnd1.filter _
  have hnd_s2 : s2.Nodup := hnd2.filter _
  have hdisj01 : ∀ a ∈ s0, ∀ b ∈ s1, a ≠ b := fun a ha b hb heq => by
    subst heq
    have h0' : a.1 % 4 = 0 := by simpa [s0] using (List.mem_filter.mp ha).2
    have h1' : a.1 % 4 = 1 := by simpa [s1] using (List.mem_filter.mp hb).2
    omega
  have hdisj012 : ∀ a ∈ s0 ++ s1, ∀ b ∈ s2, a ≠ b := fun a ha b hb heq => by
    subst heq
    have h2' : a.1 % 4 = 2 := by simpa [s2] using (List.mem_filter.mp hb).2
    rcases List.mem_append.mp ha with ha0 | ha1
    · have h0' : a.1 % 4 = 0 := by simpa [s0] using (List.mem_filter.mp ha0).2
      omega
    · have h1' : a.1 % 4 = 1 := by simpa [s1] using (List.mem_filter.mp ha1).2
      omega
  have hnd_all : ((s0 ++ s1) ++ s2).Nodup :=
    List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_s0, hnd_s1, hdisj01⟩, hnd_s2, hdisj012⟩
  have hlen_all : ((s0 ++ s1) ++ s2).length ≤ K / 2 := by
    have hs0 : s0.length ≤ l0.length := List.length_filter_le _ _
    have hs1 : s1.length ≤ l1.length := List.length_filter_le _ _
    have hs2 : s2.length ≤ l2.length := List.length_filter_le _ _
    simp only [List.length_append]
    omega
  refine ⟨(s0 ++ s1) ++ s2, hnd_all, hlen_all, fun k hne => ?_⟩
  have hk_lt : k.1 % 4 < 3 := by
    by_contra hge
    simp [dictCallerState, hge] at hne
  have hds_ne : ds k ≠ none := by simpa [dictCallerState, hk_lt] using hne
  simp only [List.mem_append]
  interval_cases hm : k.1 % 4
  · exact Or.inl (Or.inl (List.mem_filter.mpr ⟨hmem0 k hm hds_ne, by simp [hm]⟩))
  · exact Or.inl (Or.inr (List.mem_filter.mpr ⟨hmem1 k hm hds_ne, by simp [hm]⟩))
  · exact Or.inr (List.mem_filter.mpr ⟨hmem2 k hm hds_ne, by simp [hm]⟩)

/-! ### Dictionary procedure indices and model parameters -/

/-- The five procedure indices of the restarting dictionary wrapper `rdict*`, bundled with its
private-memory footprint function `memSize` (`rdictMemSize`) and minimum capacity threshold `kMin`
(`k_min` satisfying `8 * C_dictFail ≤ k_min ^ 7`). -/
structure RDictProcs where
  fInit : ℕ
  fLookup : ℕ
  fInsert : ℕ
  fDelete : ℕ
  fClear : ℕ
  memSize : ℕ → ℕ := fun k => 703 * k + 716
  kMin : ℕ := 2
  colorBound : Option ℕ := none
  keyBound : Option ℕ := none

namespace RDictProcs

/-- Compatibility of the optional key bound `dp.keyBound` with the capacity `K` passed to
`rdictInit`: whenever `dp.keyBound = some B`, `B ≤ K`. -/
def KeyBoundFits (dp : RDictProcs) (K : ℕ) : Prop :=
  ∀ B, dp.keyBound = some B → B ≤ K

/-- All five `rdict*` procedure indices are pairwise distinct. -/
def Distinct (dp : RDictProcs) : Prop :=
  dp.fInit ≠ dp.fLookup ∧ dp.fInit ≠ dp.fInsert ∧ dp.fInit ≠ dp.fDelete ∧ dp.fInit ≠ dp.fClear ∧
  dp.fLookup ≠ dp.fInsert ∧ dp.fLookup ≠ dp.fDelete ∧ dp.fLookup ≠ dp.fClear ∧
  dp.fInsert ≠ dp.fDelete ∧ dp.fInsert ≠ dp.fClear ∧
  dp.fDelete ≠ dp.fClear

/-- Hash-procedure indicator predicate for `Oracle.ofModel` and `HashCond.combine`. -/
def isHash (dp : RDictProcs) (f : ℕ) : Bool :=
  f == dp.fInit || f == dp.fLookup || f == dp.fInsert || f == dp.fDelete || f == dp.fClear

theorem isHash_eq_true_iff (dp : RDictProcs) (f : ℕ) :
    dp.isHash f = true ↔
      f = dp.fInit ∨ f = dp.fLookup ∨ f = dp.fInsert ∨ f = dp.fDelete ∨ f = dp.fClear := by
  simp [isHash, Bool.or_eq_true, beq_iff_eq, or_assoc]

theorem isHash_eq_false_iff (dp : RDictProcs) (f : ℕ) :
    dp.isHash f = false ↔
      f ≠ dp.fInit ∧ f ≠ dp.fLookup ∧ f ≠ dp.fInsert ∧ f ≠ dp.fDelete ∧ f ≠ dp.fClear := by
  rw [Bool.eq_false_iff, ne_eq, isHash_eq_true_iff]
  push Not
  rfl

@[simp] theorem isHash_fInit (dp : RDictProcs) : dp.isHash dp.fInit = true := by
  simp [isHash]

@[simp] theorem isHash_fLookup (dp : RDictProcs) : dp.isHash dp.fLookup = true := by
  simp [isHash]

@[simp] theorem isHash_fInsert (dp : RDictProcs) : dp.isHash dp.fInsert = true := by
  simp [isHash]

@[simp] theorem isHash_fDelete (dp : RDictProcs) : dp.isHash dp.fDelete = true := by
  simp [isHash]

@[simp] theorem isHash_fClear (dp : RDictProcs) : dp.isHash dp.fClear = true := by
  simp [isHash]

end RDictProcs

theorem keyBoundFits_of_none {dp : RDictProcs} {K : ℕ} (h : dp.keyBound = none) :
    dp.KeyBoundFits K := fun _ hsome => by
  rw [h] at hsome; cases hsome

/-! ### Call-checking model and oracle -/

/-- Parameter and private-region validity checked by `rdictModel` on `rdictInit(D, K, bWord)`.
Guarantees all parameter and containment hypotheses required by `RDictSession.Valid` and
`SessionsValid`. -/
def RDictInitOk (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) (D K bWord : ℕ) : Prop :=
  2 ≤ K ∧ dp.kMin ≤ K ∧ 4096 < 2 ^ w ∧
  1 ≤ bWord ∧ 2 * bWord ≤ w ∧ w ≤ 3 * bWord ∧ Nat.log 2 K / 2 ≤ bWord ∧
  D < 2 ^ w ∧ K < 2 ^ w ∧ bWord < 2 ^ w ∧
  dp.memSize K < 2 ^ w ∧ D + dp.memSize K ≤ 2 ^ w ∧
  ∀ a, D ≤ a → a < D + dp.memSize K → isPriv a = true

theorem RDictInitOk.w_ge_13 {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool} {D K bWord : ℕ}
    (h : RDictInitOk w dp isPriv D K bWord) : 13 ≤ w := by
  have h4096 := h.2.2.1
  by_contra hlt
  have hle : w ≤ 12 := by omega
  have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hle
  norm_num at hpow
  omega

theorem RDictInitOk.six_mul_bWord_lt {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool} {D K bWord : ℕ}
    (h : RDictInitOk w dp isPriv D K bWord) : 6 * bWord < 2 ^ w := by
  have hw13 : 13 ≤ w := h.w_ge_13
  have hb2 : 2 * bWord ≤ w := h.2.2.2.2.1
  have h3w : 3 * w < 2 ^ w := by
    clear h hb2
    induction w, hw13 using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ']
      have : 2 ^ 13 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
      norm_num at this
      omega
  omega

/-- Taking `bWord = w / 2` satisfies `RDictInitOk` whenever `2 ≤ K`, `dp.kMin ≤ K`, `4096 < 2 ^ w`,
`D`, `K`, `dp.memSize K` fit below `2 ^ w`, and `[D, D + dp.memSize K)` is contained in `isPriv`. -/
theorem rdictInitOk_halfWord {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool} {D K : ℕ}
    (hK2 : 2 ≤ K) (hKmin : dp.kMin ≤ K) (h4096 : 4096 < 2 ^ w)
    (hD : D < 2 ^ w) (hK : K < 2 ^ w)
    (hmem : dp.memSize K < 2 ^ w) (hbound : D + dp.memSize K ≤ 2 ^ w)
    (hpriv : ∀ a, D ≤ a → a < D + dp.memSize K → isPriv a = true) :
    RDictInitOk w dp isPriv D K (w / 2) := by
  have hw13 : 13 ≤ w := by
    by_contra hlt
    have hle : w ≤ 12 := by omega
    have hpow : 2 ^ w ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hle
    norm_num at hpow; omega
  have hlog : Nat.log 2 K < w := Nat.log_lt_of_lt_pow (by omega) hK
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  exact ⟨hK2, hKmin, h4096, by omega, by omega, by omega, by omega,
    hD, hK, by omega, hmem, hbound, hpriv⟩

/-- Call-checking deterministic model of the five `rdict*` entry points:
* `rdictInit(D, K, bWord)` is accepted only when closed (`ds (3, 0) = none`), `RDictInitOk`
  holds, and `dp.KeyBoundFits K`; it opens the dictionary at
  `dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))` and returns `0`.
* `rdictLookup(D, k1, k2)` is accepted only when `ds (3, 0) = some D`, `k1 % 4 < 3`,
  `k1 < 2 ^ w`, `k2 < 2 ^ w`, and (if present) `v + 1 < 2 ^ w`.
* `rdictInsert(D, k1, k2, v)` is accepted only when `ds (3, 0) = some D`, `ds (3, 1) = some K`,
  `k1 % 4 < 3`, `k1 < 2 ^ w`, `k2 < 2 ^ w`, `v < 2 ^ w`, `ColorInRange ds k2`,
  `KeyInRange ds k1`, and afterwards
  `LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8)`.
* `rdictDelete(D, k1, k2)` is accepted only when `ds (3, 0) = some D`, `k1 % 4 < 3`,
  `k1 < 2 ^ w`, `k2 < 2 ^ w`.
* `rdictClear(D)` is accepted only when `ds (3, 0) = some D`; it resets the state to
  `DictState.empty` (closed) and returns `0`. -/
noncomputable def rdictModel (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    DictModel DictState :=
  open Classical in
  fun ds f args =>
    if f = dp.fInit then
      match args with
      | [D, K, bWord] =>
        if ds (3, 0) = none ∧ RDictInitOk w dp isPriv D K bWord ∧ dp.KeyBoundFits K then
          some (0, dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord)))
        else none
      | _ => none
    else if f = dp.fLookup then
      match args with
      | [D, k1, k2] =>
        if ds (3, 0) = some D ∧ k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w then
          match ds (k1, k2) with
          | none => some (0, ds)
          | some v => if v + 1 < 2 ^ w then some (v + 1, ds) else none
        else none
      | _ => none
    else if f = dp.fInsert then
      match args with
      | [D, k1, k2, v] =>
        match ds (3, 0), ds (3, 1) with
        | some D', some K =>
          if D = D' ∧ k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ v < 2 ^ w ∧
              ColorInRange ds k2 ∧ KeyInRange ds k1 ∧
              LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8) then
            some (0, Function.update ds (k1, k2) (some v))
          else none
        | _, _ => none
      | _ => none
    else if f = dp.fDelete then
      match args with
      | [D, k1, k2] =>
        if ds (3, 0) = some D ∧ k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w then
          some (0, Function.update ds (k1, k2) none)
        else none
      | _ => none
    else if f = dp.fClear then
      match args with
      | [D] =>
        if ds (3, 0) = some D then
          some (0, DictState.empty)
        else none
      | _ => none
    else
      none

/-- The Section 9 call-checking dictionary oracle for word size `w`, dictionary descriptor `dp`,
and private dictionary memory predicate `isPriv`. -/
noncomputable def rdictOracle (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) : Oracle DictState :=
  Oracle.ofModel dp.isHash isPriv (rdictModel w dp isPriv)

@[simp] theorem rdictOracle_isPriv (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    (rdictOracle w dp isPriv).isPriv = isPriv := rfl

theorem rdictOracle_call_of_not_isHash {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool} {f : ℕ}
    (hf : dp.isHash f = false) :
    (rdictOracle w dp isPriv).call f = none := by
  simp [rdictOracle, Oracle.ofModel, hf]

/-! ### Inversion lemmas for `rdictModel` (for log validation in `DictWrap`) -/

theorem rdictModel_fInit_some_iff {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds : DictState} {args : List ℕ} {u : ℕ} {ds' : DictState} :
    rdictModel w dp isPriv ds dp.fInit args = some (u, ds') ↔
      ∃ D K bWord, args = [D, K, bWord] ∧ ds (3, 0) = none ∧
        RDictInitOk w dp isPriv D K bWord ∧ dp.KeyBoundFits K ∧ u = 0 ∧
        ds' = dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord)) := by
  unfold rdictModel
  simp only [↓reduceIte]
  cases args with
  | nil => simp
  | cons D r1 =>
    cases r1 with
    | nil => simp
    | cons K r2 =>
      cases r2 with
      | nil => simp
      | cons bWord r3 =>
        cases r3 with
        | nil =>
          dsimp only
          split_ifs with h
          · constructor
            · intro heq
              rcases Option.some.inj heq with ⟨rfl, rfl⟩
              exact ⟨D, K, bWord, rfl, h.1, h.2.1, h.2.2, rfl, rfl⟩
            · rintro ⟨D', K', bWord', hargs, _, _, _, rfl, rfl⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              rfl
          · constructor
            · intro h'; cases h'
            · rintro ⟨D', K', bWord', hargs, hclosed, hok, hfits, _, _⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              exact absurd ⟨hclosed, hok, hfits⟩ h
        | cons _ _ => simp

theorem rdictModel_fLookup_some_iff {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds : DictState} {args : List ℕ} {u : ℕ} {ds' : DictState} :
    rdictModel w dp isPriv ds dp.fLookup args = some (u, ds') ↔
      ∃ D k1 k2, args = [D, k1, k2] ∧ ds (3, 0) = some D ∧
        k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ ds' = ds ∧
        match ds (k1, k2) with
        | none => u = 0
        | some v => v + 1 < 2 ^ w ∧ u = v + 1 := by
  unfold rdictModel
  have hne : dp.fLookup ≠ dp.fInit := hdp.1.symm
  simp only [hne, ↓reduceIte]
  cases args with
  | nil => simp
  | cons D r1 =>
    cases r1 with
    | nil => simp
    | cons k1 r2 =>
      cases r2 with
      | nil => simp
      | cons k2 r3 =>
        cases r3 with
        | nil =>
          dsimp only
          split_ifs with h
          · cases hval : ds (k1, k2) with
            | none =>
              dsimp only
              simp only [Option.some.injEq, Prod.mk.injEq]
              constructor
              · rintro ⟨rfl, rfl⟩
                exact ⟨D, k1, k2, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl, by simp [hval]⟩
              · rintro ⟨D', k1', k2', hargs, _, _, _, _, rfl, hu⟩
                rcases List.cons.inj hargs with ⟨rfl, h1⟩
                rcases List.cons.inj h1 with ⟨rfl, h2⟩
                rcases List.cons.inj h2 with ⟨rfl, _⟩
                rw [hval] at hu; exact ⟨hu.symm, rfl⟩
            | some v =>
              dsimp only
              split_ifs with hv
              · simp only [Option.some.injEq, Prod.mk.injEq]
                constructor
                · rintro ⟨rfl, rfl⟩
                  exact ⟨D, k1, k2, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl, by simp [hval, hv]⟩
                · rintro ⟨D', k1', k2', hargs, _, _, _, _, rfl, hu⟩
                  rcases List.cons.inj hargs with ⟨rfl, h1⟩
                  rcases List.cons.inj h1 with ⟨rfl, h2⟩
                  rcases List.cons.inj h2 with ⟨rfl, _⟩
                  rw [hval] at hu; exact ⟨hu.2.symm, rfl⟩
              · constructor
                · intro h'; cases h'
                · rintro ⟨D', k1', k2', hargs, _, _, _, _, _, hu⟩
                  rcases List.cons.inj hargs with ⟨rfl, h1⟩
                  rcases List.cons.inj h1 with ⟨rfl, h2⟩
                  rcases List.cons.inj h2 with ⟨rfl, _⟩
                  rw [hval] at hu; exact absurd hu.1 hv
          · constructor
            · intro h'; cases h'
            · rintro ⟨D', k1', k2', hargs, hopen, htag, hk1, hk2, _, _⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              exact absurd ⟨hopen, htag, hk1, hk2⟩ h
        | cons _ _ => simp

theorem rdictModel_fInsert_some_iff {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds : DictState} {args : List ℕ} {u : ℕ} {ds' : DictState} :
    rdictModel w dp isPriv ds dp.fInsert args = some (u, ds') ↔
      ∃ D K k1 k2 v, args = [D, k1, k2, v] ∧ ds (3, 0) = some D ∧ ds (3, 1) = some K ∧
        k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ v < 2 ^ w ∧
        ColorInRange ds k2 ∧ KeyInRange ds k1 ∧
        LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8) ∧
        u = 0 ∧ ds' = Function.update ds (k1, k2) (some v) := by
  unfold rdictModel
  have hne1 : dp.fInsert ≠ dp.fInit := hdp.2.1.symm
  have hne2 : dp.fInsert ≠ dp.fLookup := hdp.2.2.2.2.1.symm
  simp only [hne1, hne2, ↓reduceIte]
  cases args with
  | nil => simp
  | cons D r1 =>
    cases r1 with
    | nil => simp
    | cons k1 r2 =>
      cases r2 with
      | nil => simp
      | cons k2 r3 =>
        cases r3 with
        | nil => simp
        | cons v r4 =>
          cases r4 with
          | nil =>
            dsimp only
            cases hD : ds (3, 0) with
            | none =>
              dsimp only
              constructor
              · intro h'; cases h'
              · rintro ⟨_, _, _, _, _, _, hopen, _⟩; cases hopen
            | some D' =>
              cases hK : ds (3, 1) with
              | none =>
                dsimp only
                constructor
                · intro h'; cases h'
                · rintro ⟨_, _, _, _, _, _, _, hcap, _⟩; cases hcap
              | some K =>
                dsimp only
                split_ifs with h
                · constructor
                  · intro heq
                    rcases Option.some.inj heq with ⟨rfl, rfl⟩
                    rcases h with ⟨rfl, htag, hk1, hk2, hv, hcr, hkr, hlive⟩
                    exact ⟨D, K, k1, k2, v, rfl, rfl, rfl, htag, hk1, hk2, hv, hcr, hkr, hlive, rfl, rfl⟩
                  · rintro ⟨D1, K1, k1', k2', v', hargs, _, _, _, _, _, _, _, _, _, rfl, rfl⟩
                    rcases List.cons.inj hargs with ⟨rfl, h1⟩
                    rcases List.cons.inj h1 with ⟨rfl, h2⟩
                    rcases List.cons.inj h2 with ⟨rfl, h3⟩
                    rcases List.cons.inj h3 with ⟨rfl, _⟩
                    rfl
                · constructor
                  · intro h'; cases h'
                  · rintro ⟨D1, K1, k1', k2', v', hargs, hopen, hcap, htag, hk1, hk2, hv, hcr, hkr, hlive, _, _⟩
                    rcases List.cons.inj hargs with ⟨rfl, h1⟩
                    rcases List.cons.inj h1 with ⟨rfl, h2⟩
                    rcases List.cons.inj h2 with ⟨rfl, h3⟩
                    rcases List.cons.inj h3 with ⟨rfl, _⟩
                    rcases Option.some.inj hopen with rfl
                    rcases Option.some.inj hcap with rfl
                    exact absurd ⟨rfl, htag, hk1, hk2, hv, hcr, hkr, hlive⟩ h
          | cons _ _ => simp

theorem rdictModel_fDelete_some_iff {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds : DictState} {args : List ℕ} {u : ℕ} {ds' : DictState} :
    rdictModel w dp isPriv ds dp.fDelete args = some (u, ds') ↔
      ∃ D k1 k2, args = [D, k1, k2] ∧ ds (3, 0) = some D ∧
        k1 % 4 < 3 ∧ k1 < 2 ^ w ∧ k2 < 2 ^ w ∧
        u = 0 ∧ ds' = Function.update ds (k1, k2) none := by
  unfold rdictModel
  have hne1 : dp.fDelete ≠ dp.fInit := hdp.2.2.1.symm
  have hne2 : dp.fDelete ≠ dp.fLookup := hdp.2.2.2.2.2.1.symm
  have hne3 : dp.fDelete ≠ dp.fInsert := hdp.2.2.2.2.2.2.2.1.symm
  simp only [hne1, hne2, hne3, ↓reduceIte]
  cases args with
  | nil => simp
  | cons D r1 =>
    cases r1 with
    | nil => simp
    | cons k1 r2 =>
      cases r2 with
      | nil => simp
      | cons k2 r3 =>
        cases r3 with
        | nil =>
          dsimp only
          split_ifs with h
          · constructor
            · intro heq
              rcases Option.some.inj heq with ⟨rfl, rfl⟩
              exact ⟨D, k1, k2, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2, rfl, rfl⟩
            · rintro ⟨D', k1', k2', hargs, _, _, _, _, rfl, rfl⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              rfl
          · constructor
            · intro h'; cases h'
            · rintro ⟨D', k1', k2', hargs, hopen, htag, hk1, hk2, _, _⟩
              rcases List.cons.inj hargs with ⟨rfl, h1⟩
              rcases List.cons.inj h1 with ⟨rfl, h2⟩
              rcases List.cons.inj h2 with ⟨rfl, _⟩
              exact absurd ⟨hopen, htag, hk1, hk2⟩ h
        | cons _ _ => simp

theorem rdictModel_fClear_some_iff {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds : DictState} {args : List ℕ} {u : ℕ} {ds' : DictState} :
    rdictModel w dp isPriv ds dp.fClear args = some (u, ds') ↔
      ∃ D, args = [D] ∧ ds (3, 0) = some D ∧ u = 0 ∧ ds' = DictState.empty := by
  unfold rdictModel
  have hne1 : dp.fClear ≠ dp.fInit := hdp.2.2.2.1.symm
  have hne2 : dp.fClear ≠ dp.fLookup := hdp.2.2.2.2.2.2.1.symm
  have hne3 : dp.fClear ≠ dp.fInsert := hdp.2.2.2.2.2.2.2.2.1.symm
  have hne4 : dp.fClear ≠ dp.fDelete := hdp.2.2.2.2.2.2.2.2.2.symm
  simp only [hne1, hne2, hne3, hne4, ↓reduceIte]
  cases args with
  | nil => simp
  | cons D r1 =>
    cases r1 with
    | nil =>
      dsimp only
      split_ifs with h
      · constructor
        · intro heq
          rcases Option.some.inj heq with ⟨rfl, rfl⟩
          exact ⟨D, rfl, h, rfl, rfl⟩
        · rintro ⟨D', hargs, _, rfl, rfl⟩
          rcases List.cons.inj hargs with ⟨rfl, _⟩
          rfl
      · constructor
        · intro h'; cases h'
        · rintro ⟨D', hargs, hopen, _, _⟩
          rcases List.cons.inj hargs with ⟨rfl, _⟩
          exact absurd hopen h
    | cons _ _ => simp

/-! ### Pure oracle specifications for `rdict*` -/

/-- Specification of `rdictInit(D, K, bWord)`: opens the closed dictionary under `RDictInitOk` and
`dp.KeyBoundFits K`, returning `0` and transitioning to
`dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))`. -/
def rdictInitSpec (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    OSpec DictState (ℕ × ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (D, K, bWord) args ds =>
      args = [D, K, bWord] ∧ ds (3, 0) = none ∧ RDictInitOk w dp isPriv D K bWord ∧
      dp.KeyBoundFits K)
    (fun (D, K, bWord) _ _ r ds' =>
      r = 0 ∧ ds' = dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord)))

/-- Specification of `rdictLookup(D, k1, k2)`: requires open handle `D` and caller tag `k1 % 4 < 3`;
returns `0` if absent or `v + 1` if `ds (k1, k2) = some v` (requiring `v + 1 < 2 ^ w`), leaving
`ds` unchanged. -/
def rdictLookupSpec (w : ℕ) : OSpec DictState (ℕ × ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (D, k1, k2) args ds =>
      args = [D, k1, k2] ∧ ds (3, 0) = some D ∧ k1 % 4 < 3 ∧
      ∀ v, ds (k1, k2) = some v → v + 1 < 2 ^ w)
    (fun (_, k1, k2) _ ds r ds' =>
      ds' = ds ∧
      (r = 0 ↔ ds (k1, k2) = none) ∧
      (∀ v, r = v + 1 ↔ ds (k1, k2) = some v))

/-- Specification of `rdictInsert(D, k1, k2, v)`: requires open handle `D`, capacity `K`, caller
tag `k1 % 4 < 3`, `ColorInRange ds k2`, `KeyInRange ds k1`, and at most `K / 8` live keys of tag
`k1 % 4` after the update; maps `(k1, k2) ↦ some v` and returns `0`. -/
def rdictInsertSpec : OSpec DictState (ℕ × ℕ × ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (D, k1, k2, v) args ds =>
      args = [D, k1, k2, v] ∧ ds (3, 0) = some D ∧ k1 % 4 < 3 ∧
      ColorInRange ds k2 ∧ KeyInRange ds k1 ∧
      ∃ K, ds (3, 1) = some K ∧
        LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8))
    (fun (_, k1, k2, v) _ ds r ds' => r = 0 ∧ ds' = Function.update ds (k1, k2) (some v))

/-- Specification of `rdictDelete(D, k1, k2)`: requires open handle `D` and caller tag `k1 % 4 < 3`;
deletes `(k1, k2)` and returns `0`. -/
def rdictDeleteSpec : OSpec DictState (ℕ × ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (D, k1, k2) args ds =>
      args = [D, k1, k2] ∧ ds (3, 0) = some D ∧ k1 % 4 < 3)
    (fun (_, k1, k2) _ ds r ds' => r = 0 ∧ ds' = Function.update ds (k1, k2) none)

/-- Specification of `rdictClear(D)`: requires open handle `D`; closes the dictionary back to
`DictState.empty` and returns `0`. -/
def rdictClearSpec : OSpec DictState ℕ :=
  OSpec.ofOraclePure
    (fun D args ds => args = [D] ∧ ds (3, 0) = some D)
    (fun _ _ _ r ds' => r = 0 ∧ ds' = DictState.empty)

theorem rdictInit_omeets {w : ℕ} {dp : RDictProcs} {p : Program} (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fInit (rdictInitSpec w dp isPriv) := by
  have hO : (rdictOracle w dp isPriv).call dp.fInit =
      some (fun ds args => rdictModel w dp isPriv ds dp.fInit args) := by
    simp [rdictOracle, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, K, bWord⟩ args ds _ ⟨hargs, hclosed, hok, hfits⟩ => ?_
  subst hargs
  exact ⟨0, dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord)),
    rdictModel_fInit_some_iff.mpr ⟨D, K, bWord, rfl, hclosed, hok, hfits, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictLookup_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fLookup (rdictLookupSpec w) := by
  have hO : (rdictOracle w dp isPriv).call dp.fLookup =
      some (fun ds args => rdictModel w dp isPriv ds dp.fLookup args) := by
    simp [rdictOracle, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2⟩ args ds hwords ⟨hargs, hopen, htag, hlt⟩ => ?_
  subst hargs
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  cases hval : ds (k1, k2) with
  | none =>
    refine ⟨0, ds,
      (rdictModel_fLookup_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, by simp [hval]⟩,
      Nat.two_pow_pos w, rfl, by simp [hval], fun v => by simp [hval]⟩
  | some v =>
    have hv : v + 1 < 2 ^ w := hlt v hval
    refine ⟨v + 1, ds,
      (rdictModel_fLookup_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, by simp [hval, hv]⟩,
      hv, rfl, by simp [hval], fun v' => by simp [hval]⟩

theorem rdictInsert_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fInsert rdictInsertSpec := by
  have hO : (rdictOracle w dp isPriv).call dp.fInsert =
      some (fun ds args => rdictModel w dp isPriv ds dp.fInsert args) := by
    simp [rdictOracle, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2, v⟩ args ds hwords ⟨hargs, hopen, htag, hcr, hkr, K, hK, hlive⟩ => ?_
  subst hargs
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  have hv : v < 2 ^ w := hwords v (by simp)
  exact ⟨0, Function.update ds (k1, k2) (some v),
    (rdictModel_fInsert_some_iff hdp).mpr ⟨D, K, k1, k2, v, rfl, hopen, hK, htag, hk1, hk2, hv, hcr, hkr, hlive, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictDelete_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fDelete rdictDeleteSpec := by
  have hO : (rdictOracle w dp isPriv).call dp.fDelete =
      some (fun ds args => rdictModel w dp isPriv ds dp.fDelete args) := by
    simp [rdictOracle, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2⟩ args ds hwords ⟨hargs, hopen, htag⟩ => ?_
  subst hargs
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  exact ⟨0, Function.update ds (k1, k2) none,
    (rdictModel_fDelete_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictClear_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracle w dp isPriv) w p dp.fClear rdictClearSpec := by
  have hO : (rdictOracle w dp isPriv).call dp.fClear =
      some (fun ds args => rdictModel w dp isPriv ds dp.fClear args) := by
    simp [rdictOracle, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun D args ds _ ⟨hargs, hopen⟩ => ?_
  subst hargs
  exact ⟨0, DictState.empty,
    (rdictModel_fClear_some_iff hdp).mpr ⟨D, rfl, hopen, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

/-! ### Disjoint key tagging for `φ'`, `ψ`, and the multigraph parallel-edge map -/

/-- Tagged dictionary key for `φ'_u(c)` (`tag = 0`). -/
def keyPhi (u c : ℕ) : ℕ × ℕ := (4 * u, c)

/-- Tagged dictionary key for `ψ_u(c)` (`tag = 1`). -/
def keyPsi (u c : ℕ) : ℕ × ℕ := (4 * u + 1, c)

/-- Tagged dictionary key for the multigraph parallel-edge map (`tag = 2`). -/
def keyPar (u v : ℕ) : ℕ × ℕ := (4 * min u v + 2, max u v)

@[simp] theorem keyPhi_fst_mod (u c : ℕ) : (keyPhi u c).1 % 4 = 0 := by simp [keyPhi]
@[simp] theorem keyPsi_fst_mod (u c : ℕ) : (keyPsi u c).1 % 4 = 1 := by simp [keyPsi]
@[simp] theorem keyPar_fst_mod (u v : ℕ) : (keyPar u v).1 % 4 = 2 := by simp [keyPar]

theorem keyPhi_ne_keyPsi (u₁ c₁ u₂ c₂ : ℕ) : keyPhi u₁ c₁ ≠ keyPsi u₂ c₂ := by
  intro h; have := congrArg Prod.fst h; simp only [keyPhi, keyPsi] at this; omega

theorem keyPhi_ne_keyPar (u₁ c₁ u₂ v₂ : ℕ) : keyPhi u₁ c₁ ≠ keyPar u₂ v₂ := by
  intro h; have := congrArg Prod.fst h; simp only [keyPhi, keyPar] at this; omega

theorem keyPsi_ne_keyPar (u₁ c₁ u₂ v₂ : ℕ) : keyPsi u₁ c₁ ≠ keyPar u₂ v₂ := by
  intro h; have := congrArg Prod.fst h; simp only [keyPsi, keyPar] at this; omega

theorem keyPhi_inj {u₁ c₁ u₂ c₂ : ℕ} (h : keyPhi u₁ c₁ = keyPhi u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [keyPhi] at h1 h2; exact ⟨by omega, h2⟩

theorem keyPsi_inj {u₁ c₁ u₂ c₂ : ℕ} (h : keyPsi u₁ c₁ = keyPsi u₂ c₂) : u₁ = u₂ ∧ c₁ = c₂ := by
  have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h
  simp only [keyPsi] at h1 h2; exact ⟨by omega, h2⟩

theorem keyPar_symm (u v : ℕ) : keyPar u v = keyPar v u := by
  simp only [keyPar, min_comm, max_comm]

theorem keyPar_eq_iff (u₁ v₁ u₂ v₂ : ℕ) :
    keyPar u₁ v₁ = keyPar u₂ v₂ ↔ s(u₁, v₁) = s(u₂, v₂) := by
  simp only [keyPar, Prod.mk.injEq, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
  constructor
  · rintro ⟨h1, h2⟩
    have hmin : min u₁ v₁ = min u₂ v₂ := by omega
    rcases le_total u₁ v₁ with hle1 | hle1 <;> rcases le_total u₂ v₂ with hle2 | hle2
    · rw [min_eq_left hle1, min_eq_left hle2] at hmin
      rw [max_eq_right hle1, max_eq_right hle2] at h2
      exact Or.inl ⟨hmin, h2⟩
    · rw [min_eq_left hle1, min_eq_right hle2] at hmin
      rw [max_eq_right hle1, max_eq_left hle2] at h2
      exact Or.inr ⟨hmin, h2⟩
    · rw [min_eq_right hle1, min_eq_left hle2] at hmin
      rw [max_eq_left hle1, max_eq_right hle2] at h2
      exact Or.inr ⟨h2, hmin⟩
    · rw [min_eq_right hle1, min_eq_right hle2] at hmin
      rw [max_eq_left hle1, max_eq_left hle2] at h2
      exact Or.inl ⟨h2, hmin⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · simp [min_comm, max_comm]

end Vizing.DS9
