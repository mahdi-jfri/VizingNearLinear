module

public import Vizing.Sec3Prog.PathUFDef
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Core `PathUF` operations: init, clear, find, parity, flip, endpoint and missing-color queries

Implements and verifies the foundational WordRAM operations on `pathUF a V st`
(`Vizing/Sec3Prog/PathUFDef.lean`):

* `pathUFInit (a, V)`: initializes `V` singleton components from `Assn.free a (7 * V)` in `O(V + 1)`
  steps.
* `pathUFClear (a, V)`: zeroes all `7 * V` cells back to `Assn.free a (7 * V)` in `O(V + 1)` steps.
* `pathUFFindRoot (a, x)`: returns the component representative `st.S x` in `O(log V + 1)` steps.
* `pathUFFindParity (a, V, x)`: returns the cumulative flip parity `st.par x ∈ {0, 1}` in
  `O(log V + 1)` steps.
* `pathUFFlipRoot (a, V, r)` and `pathUFFlip (fRoot, fFlipR) (a, V, x)`: flips the entire component
  in `O(1)` (given root) or `O(log V + 1)` (given vertex).
* `pathUFOtherEnd (fRoot) (a, V, x)`: returns the other endpoint of `x`'s path component in
  `O(log V + 1)` steps.
* `pathUFIsMiss (fRoot) (a, V, x, cBit)`: tests whether color bit `cBit ∈ {0, 1}` is missing at
  vertex `x` in `O(log V + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3

/-! ### Pure helper definitions for queries and list prefixes -/

/-- The other endpoint of the path component containing `x` (equal to `x` if singleton). -/
def pufOtherEnd (V : ℕ) (st : PathUFState) (x : ℕ) : ℕ :=
  let r := st.S x
  if pufClassSize V st.S r = 1 then x
  else if (st.ep r).1 = x then (st.ep r).2
  else (st.ep r).1

/-- Whether color bit `cBit ∈ {0, 1}` is missing at vertex `x` according to `PathUFState`. -/
def pufIsMiss (V : ℕ) (st : PathUFState) (x cBit : ℕ) : Prop :=
  let r := st.S x
  pufClassSize V st.S r = 1 ∨
    ((st.ep r).1 = x ∧ (st.ms r).1 = cBit) ∨
    ((st.ep r).1 ≠ x ∧ (st.ep r).2 = x ∧ (st.ms r).2 = cBit)

instance decPufIsMiss (V : ℕ) (st : PathUFState) (x cBit : ℕ) :
    Decidable (pufIsMiss V st x cBit) := by
  unfold pufIsMiss
  infer_instance

/-- Prefix of `List.range V` of length `i` followed by zeros to length `V`. -/
def rangeZeroTail (V i : ℕ) : List ℕ :=
  List.range i ++ List.replicate (V - i) 0

/-- Prefix of `i` ones followed by zeros to length `V`. -/
def oneZeroTail (V i : ℕ) : List ℕ :=
  List.replicate i 1 ++ List.replicate (V - i) 0

/-- Prefix of `i` zeros followed by the tail `l.drop i`. -/
def zeroPrefix (i : ℕ) (l : List ℕ) : List ℕ :=
  List.replicate i 0 ++ l.drop i

@[simp, sep_len] theorem length_rangeZeroTail {V i : ℕ} (hi : i ≤ V) :
    (rangeZeroTail V i).length = V := by
  simp [rangeZeroTail]; wr_omega

@[simp, sep_len] theorem length_oneZeroTail {V i : ℕ} (hi : i ≤ V) :
    (oneZeroTail V i).length = V := by
  simp [oneZeroTail]; wr_omega

@[simp, sep_len] theorem length_zeroPrefix {i : ℕ} {l : List ℕ} (hi : i ≤ l.length) :
    (zeroPrefix i l).length = l.length := by
  simp [zeroPrefix]; wr_omega

theorem rangeZeroTail_zero (V : ℕ) : rangeZeroTail V 0 = List.replicate V 0 := by
  simp [rangeZeroTail]

theorem oneZeroTail_zero (V : ℕ) : oneZeroTail V 0 = List.replicate V 0 := by
  simp [oneZeroTail]

theorem rangeZeroTail_self (V : ℕ) : rangeZeroTail V V = List.range V := by
  simp [rangeZeroTail]

theorem oneZeroTail_self (V : ℕ) : oneZeroTail V V = List.replicate V 1 := by
  simp [oneZeroTail]

theorem rangeZeroTail_set {V i : ℕ} (hi : i < V) :
    (rangeZeroTail V i).set i i = rangeZeroTail V (i + 1) := by
  refine List.ext_getElem (by simp [rangeZeroTail]; wr_omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_set]
  by_cases hj : j = i
  · subst hj
    simp only [rangeZeroTail, ↓reduceIte]
    rw [List.getElem_append_left (by simp : j < (List.range (j + 1)).length), List.getElem_range]
  · simp only [Ne.symm hj, ↓reduceIte, rangeZeroTail]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp

theorem oneZeroTail_set {V i : ℕ} (hi : i < V) :
    (oneZeroTail V i).set i 1 = oneZeroTail V (i + 1) := by
  refine List.ext_getElem (by simp [oneZeroTail]; wr_omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_set]
  by_cases hj : j = i
  · subst hj
    simp only [oneZeroTail, ↓reduceIte]
    rw [List.getElem_append_left (by simp : j < (List.replicate (j + 1) 1).length),
      List.getElem_replicate]
  · simp only [Ne.symm hj, ↓reduceIte, oneZeroTail]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp

theorem zeroPrefix_zero (l : List ℕ) : zeroPrefix 0 l = l := by
  simp [zeroPrefix]

theorem zeroPrefix_self {l : List ℕ} : zeroPrefix l.length l = List.replicate l.length 0 := by
  simp [zeroPrefix]

theorem zeroPrefix_set {i : ℕ} {l : List ℕ} (hi : i < l.length) :
    (zeroPrefix i l).set i 0 = zeroPrefix (i + 1) l := by
  refine List.ext_getElem (by simp [zeroPrefix]; wr_omega) fun j h₁ h₂ => ?_
  simp only [List.getElem_set]
  by_cases hj : j = i
  · subst hj
    simp only [zeroPrefix, ↓reduceIte]
    rw [List.getElem_append_left (by simp : j < (List.replicate (j + 1) 0).length),
      List.getElem_replicate]
  · simp only [Ne.symm hj, ↓reduceIte, zeroPrefix]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega)]
      simp
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega)]
      simp only [List.length_replicate, List.getElem_drop]
      congr 1; wr_omega

/-! ### Initialization (`pathUFInit`) -/

wram_def pathUFInit (a, V) {
  for i in 0 .. V {
    mem[a + i] := i
    mem[a + V + i] := 1
    mem[a + 3 * V + i] := i
    mem[a + 4 * V + i] := i
  }
  return 0
}

/-- Initialize a `PathUF` on `V` singleton vertices in `Assn.free a (7 * V)` in `O(V + 1)` time. -/
def pathUFInitSpec : Spec ℕ where
  pre := fun V args => ⨆ (a : ℕ), ⌜args = [a, V]⌝ * Assn.free a (7 * V)
  post := fun V args v => ⨆ (a : ℕ), ⌜args = [a, V] ∧ v = 0⌝ * pathUF a V pathUFInitState

theorem pathUFInit_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFInit) :
    Meets w p f (pathUFInitSpec.withCost fun V _ => 55 * V + 25) := by
  sep_enter V
  sep_words
  have hsplit : Assn.free a (7 * V) =
      Assn.list a (rangeZeroTail V 0) *
      Assn.list (a + V) (oneZeroTail V 0) *
      Assn.list (a + 2 * V) (List.replicate V 0) *
      Assn.list (a + 3 * V) (rangeZeroTail V 0) *
      Assn.list (a + 4 * V) (rangeZeroTail V 0) *
      Assn.list (a + 5 * V) (List.replicate V 0) *
      Assn.list (a + 6 * V) (List.replicate V 0) := by
    rw [free_split_pathUF, rangeZeroTail_zero, oneZeroTail_zero]
  sep_apply hsplit
  sep_for fun i => ⟨[a, V, i], i ≤ V, 40 * (V - i) + 5,
    [Assn.list a (rangeZeroTail V i),
     Assn.list (a + V) (oneZeroTail V i),
     Assn.list (a + 2 * V) (List.replicate V 0),
     Assn.list (a + 3 * V) (rangeZeroTail V i),
     Assn.list (a + 4 * V) (rangeZeroTail V i),
     Assn.list (a + 5 * V) (List.replicate V 0),
     Assn.list (a + 6 * V) (List.replicate V 0)]⟩
  · have hlenR : (rangeZeroTail V i).length = V := length_rangeZeroTail (by wr_omega)
    have hlenO : (oneZeroTail V i).length = V := length_oneZeroTail (by wr_omega)
    sep_run
    · exact rangeZeroTail_set hhi
    · exact oneZeroTail_set hhi
    · exact rangeZeroTail_set hhi
    · exact rangeZeroTail_set hhi
  · rw [rangeZeroTail_self, oneZeroTail_self]
    sep_run
    sep_apply pathUF_intro (pathUFInv_init V)
    sep_entail

theorem pathUFInit_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFInit) :
    MeetsO w p f pathUFInitSpec fun V _ => V + 1 :=
  MeetsO.of_meets (pathUFInit_meets hw hp) ⟨55, fun _ => by dsimp only; wr_omega⟩

/-! ### Teardown (`pathUFClear`) -/

wram_def pathUFClear (a, V) {
  for i in 0 .. V {
    mem[a + i] := 0
    mem[a + V + i] := 0
    mem[a + 2 * V + i] := 0
    mem[a + 3 * V + i] := 0
    mem[a + 4 * V + i] := 0
    mem[a + 5 * V + i] := 0
    mem[a + 6 * V + i] := 0
  }
  return 0
}

/-- Zero all `7 * V` cells of a `PathUF` back to `Assn.free a (7 * V)` in `O(V + 1)` time. -/
def pathUFClearSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ), ⌜args = [a, V]⌝ * pathUF a V st
  post := fun (V, _) args v => ⨆ (a : ℕ), ⌜args = [a, V] ∧ v = 0⌝ * Assn.free a (7 * V)

theorem pathUFClear_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFClear) :
    Meets w p f (pathUFClearSpec.withCost fun x _ => 95 * x.1 + 25) := by
  sep_enter ⟨V, st⟩
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hpl := h.parent_len
  have hsl := h.size_len
  have hrl := h.relFlip_len
  have he1l := h.end1_len
  have he2l := h.end2_len
  have hm1l := h.miss1_len
  have hm2l := h.miss2_len
  rw [← zeroPrefix_zero arr.parent, ← zeroPrefix_zero arr.size, ← zeroPrefix_zero arr.relFlip,
    ← zeroPrefix_zero arr.end1, ← zeroPrefix_zero arr.end2, ← zeroPrefix_zero arr.miss1,
    ← zeroPrefix_zero arr.miss2]
  sep_for fun i => ⟨[a, V, i], i ≤ V, 80 * (V - i) + 5,
    [Assn.list a (zeroPrefix i arr.parent),
     Assn.list (a + V) (zeroPrefix i arr.size),
     Assn.list (a + 2 * V) (zeroPrefix i arr.relFlip),
     Assn.list (a + 3 * V) (zeroPrefix i arr.end1),
     Assn.list (a + 4 * V) (zeroPrefix i arr.end2),
     Assn.list (a + 5 * V) (zeroPrefix i arr.miss1),
     Assn.list (a + 6 * V) (zeroPrefix i arr.miss2)]⟩
  · have h1 : (zeroPrefix i arr.parent).length = V := by rw [length_zeroPrefix (by wr_omega), hpl]
    have h2 : (zeroPrefix i arr.size).length = V := by rw [length_zeroPrefix (by wr_omega), hsl]
    have h3 : (zeroPrefix i arr.relFlip).length = V := by rw [length_zeroPrefix (by wr_omega), hrl]
    have h4 : (zeroPrefix i arr.end1).length = V := by rw [length_zeroPrefix (by wr_omega), he1l]
    have h5 : (zeroPrefix i arr.end2).length = V := by rw [length_zeroPrefix (by wr_omega), he2l]
    have h6 : (zeroPrefix i arr.miss1).length = V := by rw [length_zeroPrefix (by wr_omega), hm1l]
    have h7 : (zeroPrefix i arr.miss2).length = V := by rw [length_zeroPrefix (by wr_omega), hm2l]
    sep_run
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
    · exact zeroPrefix_set (by wr_omega)
  · have h1 : zeroPrefix V arr.parent = List.replicate V 0 := by
      rw [← hpl]; exact zeroPrefix_self
    have h2 : zeroPrefix V arr.size = List.replicate V 0 := by
      rw [← hsl]; exact zeroPrefix_self
    have h3 : zeroPrefix V arr.relFlip = List.replicate V 0 := by
      rw [← hrl]; exact zeroPrefix_self
    have h4 : zeroPrefix V arr.end1 = List.replicate V 0 := by
      rw [← he1l]; exact zeroPrefix_self
    have h5 : zeroPrefix V arr.end2 = List.replicate V 0 := by
      rw [← he2l]; exact zeroPrefix_self
    have h6 : zeroPrefix V arr.miss1 = List.replicate V 0 := by
      rw [← hm1l]; exact zeroPrefix_self
    have h7 : zeroPrefix V arr.miss2 = List.replicate V 0 := by
      rw [← hm2l]; exact zeroPrefix_self
    rw [h1, h2, h3, h4, h5, h6, h7]
    sep_run
    sep_apply free_join_pathUF a V
    sep_entail

theorem pathUFClear_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFClear) :
    MeetsO w p f pathUFClearSpec fun x _ => x.1 + 1 :=
  MeetsO.of_meets (pathUFClear_meets hw hp) ⟨95, fun _ => by dsimp only; wr_omega⟩

/-! ### Find root (`pathUFFindRoot`) -/

wram_def pathUFFindRoot (a, x) {
  while (mem[a + x] == x) == 0 {
    x := mem[a + x]
  }
  return x
}

/-- Return the root representative `st.S x` in `O(log V + 1)` steps. -/
def pathUFFindRootSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ x < V⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ v = st.S x⌝ * pathUF a V st

/-- Exact cost of `pathUFFindRoot`. -/
def pathUFFindRootCost (V : ℕ) : ℕ := 15 * Nat.log 2 V + 12

theorem pathUFFindRoot_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pathUFFindRoot) :
    Meets w p f (pathUFFindRootSpec.withCost fun x _ => pathUFFindRootCost x.1) := by
  sep_enter ⟨V, st⟩ with hx
  sep_words
  have h1w : 1 < 2 ^ w := by have := hwords (by wr_omega); wr_omega
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hpl := h.parent_len
  sep_while (fun c => (⟨[a, c], c < V ∧ st.S c = st.S x, 15 * d c + 11,
    [Assn.list a arr.parent, Assn.list (a + V) arr.size, Assn.list (a + 2 * V) arr.relFlip,
     Assn.list (a + 3 * V) arr.end1, Assn.list (a + 4 * V) arr.end2,
     Assn.list (a + 5 * V) arr.miss1, Assn.list (a + 6 * V) arr.miss2]⟩ : SInv))
    (fun c => d c) from x with c
  · have hne : arr.parent[c] ≠ c := by simpa using hcond
    have hS : st.S c ≠ c := fun hr => hne (by
      have := (h.root c hinv hr).1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
    obtain ⟨-, hpl', hpS, hpd, -⟩ := h.step c hinv hS
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hpl' hpS hpd
    sep_run
  · have hroot : st.S c = c := by
      by_contra hS
      have := (h.step c hinv hS).1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      simp [this] at hcond
    sep_run
    sep_apply pathUF_intro h
    sep_entail
  · have := h.depth_le_log hx
    simp only [pathUFFindRootCost]; push_cast; wr_omega

theorem pathUFFindRoot_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pathUFFindRoot) :
    MeetsO w p f pathUFFindRootSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (pathUFFindRoot_meets hp) ⟨15, fun _ => by simp only [pathUFFindRootCost]; wr_omega⟩

/-! ### Find cumulative flip parity (`pathUFFindParity`) -/

wram_def pathUFFindParity (a, V, x) {
  acc := 0
  while (mem[a + x] == x) == 0 {
    acc := (acc + mem[a + 2 * V + x]) % 2
    x := mem[a + x]
  }
  acc := (acc + mem[a + 2 * V + x]) % 2
  return acc
}

/-- Return the cumulative flip parity `st.par x ∈ {0, 1}` in `O(log V + 1)` steps. -/
def pathUFFindParitySpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, V, x] ∧ x < V⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, V, x] ∧ v = st.par x⌝ *
    pathUF a V st

/-- Exact cost of `pathUFFindParity`. -/
def pathUFFindParityCost (V : ℕ) : ℕ := 30 * Nat.log 2 V + 30

theorem pathUFFindParity_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFFindParity) :
    Meets w p f (pathUFFindParitySpec.withCost fun x _ => pathUFFindParityCost x.1) := by
  sep_enter ⟨V, st⟩ with hx
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hpl := h.parent_len
  have hrl := h.relFlip_len
  sep_step
  sep_while (fun (s : ℕ × ℕ) => (⟨[a, V, s.1, s.2],
      s.1 < V ∧ s.2 < 2 ∧ xorBit s.2 (st.par s.1) = st.par x,
      30 * d s.1 + 26,
      [Assn.list a arr.parent, Assn.list (a + V) arr.size, Assn.list (a + 2 * V) arr.relFlip,
       Assn.list (a + 3 * V) arr.end1, Assn.list (a + 4 * V) arr.end2,
       Assn.list (a + 5 * V) arr.miss1, Assn.list (a + 6 * V) arr.miss2]⟩ : SInv))
    (fun s => d s.1) from (x, 0) with ⟨c, acc⟩
  · have hne : arr.parent[c] ≠ c := by simpa using hcond
    have hS : st.S c ≠ c := fun hr => hne (by
      have := (h.root c hinv hr).1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this)
    obtain ⟨-, hpl', -, hpd, hpp⟩ := h.step c hinv hS
    have hrf_lt : arr.relFlip[c]'(by wr_omega) < 2 := by
      have := h.relFlip_lt c hinv; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hpl' hpd
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega)] at hpp
    sep_run
    rw [← hinv_2, hpp]; unfold xorBit; wr_omega
  · have hroot : st.S c = c := by
      by_contra hS
      have := (h.step c hinv hS).1
      rw [List.getD_eq_getElem _ _ (by wr_omega)] at this
      simp [this] at hcond
    have hrf_eq : arr.relFlip[c]'(by wr_omega) = st.par c := by
      have := (h.root c hinv hroot).2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hpc_lt : st.par c < 2 := h.par_lt c hinv
    sep_run
    · sep_apply pathUF_intro h
      sep_entail
    · rw [hacc_1, hrf_eq, ← hinv_2]; rfl
  · have := h.depth_le_log hx
    simp only [pathUFFindParityCost]; push_cast; wr_omega
  · exact xorBit_zero_left (h.par_lt x hx)

theorem pathUFFindParity_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFFindParity) :
    MeetsO w p f pathUFFindParitySpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_meets (pathUFFindParity_meets hw hp)
    ⟨30, fun _ => by simp only [pathUFFindParityCost]; wr_omega⟩

/-! ### Flip root and flip component (`pathUFFlipRoot`, `pathUFFlip`) -/

wram_def pathUFFlipRoot (a, V, r) {
  mem[a + 2 * V + r] := 1 - mem[a + 2 * V + r]
  if 1 < mem[a + V + r] {
    mem[a + 5 * V + r] := 1 - mem[a + 5 * V + r]
    mem[a + 6 * V + r] := 1 - mem[a + 6 * V + r]
  }
  return 0
}

/-- Flip component at root `r` in `O(1)` time. -/
def pathUFFlipRootSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (r : ℕ),
    ⌜args = [a, V, r] ∧ r < V ∧ st.S r = r⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (r : ℕ),
    ⌜args = [a, V, r] ∧ v = 0⌝ * pathUF a V (pathUFFlipState V st r)

theorem pathUFFlipRoot_meets {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFFlipRoot) :
    Meets w p f (pathUFFlipRootSpec.withCost fun _ _ => 80) := by
  sep_enter ⟨V, st⟩ with hr hSr
  sep_words
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hsl := h.size_len
  have hrl := h.relFlip_len
  have hm1l := h.miss1_len
  have hm2l := h.miss2_len
  have hrf_lt : arr.relFlip[r]'(by wr_omega) < 2 := by
    have := h.relFlip_lt r hr; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hsz_eq : arr.size[r]'(by wr_omega) = pufClassSize V st.S r := by
    have := (h.root r hr hSr).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hm1_lt : arr.miss1[r]'(by wr_omega) < 2 := by
    have := (h.ms_lt r hr hSr).1
    have h1 := (h.root r hr hSr).2.2.2.2.2.2.1
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h1; wr_omega
  have hm2_lt : arr.miss2[r]'(by wr_omega) < 2 := by
    have := (h.ms_lt r hr hSr).2
    have h2 := (h.root r hr hSr).2.2.2.2.2.2.2
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at h2; wr_omega
  have hflip := h.flip hr hSr
  dsimp only at hflip
  sep_step
  sep_step
  · have hgt : 1 < pufClassSize V st.S r := by wr_omega
    simp only [hgt, ↓reduceIte] at hflip
    rw [List.getD_eq_getElem _ _ (by wr_omega), List.getD_eq_getElem _ _ (by wr_omega),
      List.getD_eq_getElem _ _ (by wr_omega)] at hflip
    sep_run
    dsimp only [flipBit] at hflip
    sep_apply pathUF_intro hflip
    sep_entail
  · have hle : ¬ (1 < pufClassSize V st.S r) := by wr_omega
    simp only [hle, ↓reduceIte] at hflip
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hflip
    sep_run
    dsimp only [flipBit] at hflip
    sep_apply pathUF_intro hflip
    sep_entail

theorem pathUFFlipRoot_meetsO {w : ℕ} {p : Program} {f : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some pathUFFlipRoot) :
    MeetsO w p f pathUFFlipRootSpec fun _ _ => 1 :=
  MeetsO.of_meets (pathUFFlipRoot_meets hw hp) ⟨80, fun _ => by dsimp only; wr_omega⟩

wram_def pathUFFlip (fRoot fFlipR : ℕ) (a, V, x) {
  r := fRoot(a, x)
  z := fFlipR(a, V, r)
  return r
}

/-- Flip the component of vertex `x` in `O(log V + 1)` time, returning its root `st.S x`. -/
def pathUFFlipSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, V, x] ∧ x < V⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, V, x] ∧ v = st.S x⌝ * pathUF a V (pathUFFlipState V st (st.S x))

theorem pathUFFlip_meets {w : ℕ} {p : Program} {f fRoot fFlipR : ℕ} {F : ℕ → ℕ}
    (hp : p.procs[f]? = some (pathUFFlip fRoot fFlipR))
    (hRoot : Meets w p fRoot (pathUFFindRootSpec.withCost fun x _ => F x.1))
    (hFlipR : Meets w p fFlipR (pathUFFlipRootSpec.withCost fun _ _ => 80)) :
    Meets w p f (pathUFFlipSpec.withCost fun x _ => F x.1 + 96) := by
  sep_enter ⟨V, st⟩ with hx
  sep_words
  have hrl : st.S x < V := hwords_1 x hx
  have hSr : st.S (st.S x) = st.S x := hwords_2 x hx
  sep_run

theorem pathUFFlip_meetsO {w : ℕ} {p : Program} {f fRoot fFlipR : ℕ}
    (hp : p.procs[f]? = some (pathUFFlip fRoot fFlipR))
    (hRoot : MeetsO w p fRoot pathUFFindRootSpec fun x _ => Nat.log 2 x.1 + 1)
    (hFlipR : Meets w p fFlipR (pathUFFlipRootSpec.withCost fun _ _ => 80)) :
    MeetsO w p f pathUFFlipSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_callee hRoot fun K hK =>
    ⟨_, pathUFFlip_meets (F := fun V => K * (Nat.log 2 V + 1)) hp hK hFlipR,
      ⟨K + 96, fun _ => by dsimp only; wr_nlinarith⟩⟩

/-! ### Query other endpoint and missing color (`pathUFOtherEnd`, `pathUFIsMiss`) -/

wram_def pathUFOtherEnd (fRoot : ℕ) (a, V, x) {
  r := fRoot(a, x)
  if mem[a + V + r] == 1 {
    return x
  }
  if mem[a + 3 * V + r] == x {
    return mem[a + 4 * V + r]
  }
  return mem[a + 3 * V + r]
}

/-- Return `pufOtherEnd V st x` (the other endpoint of `x`'s path component) in `O(log V + 1)` time. -/
def pathUFOtherEndSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, V, x] ∧ x < V⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, V, x] ∧ v = pufOtherEnd V st x⌝ * pathUF a V st

theorem pathUFOtherEnd_meets {w : ℕ} {p : Program} {f fRoot : ℕ} {F : ℕ → ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFOtherEnd fRoot))
    (hRoot : Meets w p fRoot (pathUFFindRootSpec.withCost fun x _ => F x.1)) :
    Meets w p f (pathUFOtherEndSpec.withCost fun x _ => F x.1 + 50) := by
  sep_enter ⟨V, st⟩ with hx
  sep_words
  sep_step
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hr := h.rep_lt x hx
  have hSr := h.rep_rep x hx
  have hsl := h.size_len
  have he1l := h.end1_len
  have he2l := h.end2_len
  have hsz_eq : arr.size[st.S x]'(by wr_omega) = pufClassSize V st.S (st.S x) := by
    have := (h.root _ hr hSr).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he1_eq : arr.end1[st.S x]'(by wr_omega) = (st.ep (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he2_eq : arr.end2[st.S x]'(by wr_omega) = (st.ep (st.S x)).2 := by
    have := (h.root _ hr hSr).2.2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  sep_run
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufOtherEnd; dsimp only; rw [← hsz_eq]; simp [hcond]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufOtherEnd; dsimp only
    rw [← hsz_eq, ← he1_eq, ← he2_eq]; simp [hcond, hcond_1]
  · sep_apply pathUF_intro h; sep_entail
  · unfold pufOtherEnd; dsimp only
    rw [← hsz_eq, ← he1_eq]; simp [hcond, hcond_1]

theorem pathUFOtherEnd_meetsO {w : ℕ} {p : Program} {f fRoot : ℕ} (hw : 4 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFOtherEnd fRoot))
    (hRoot : MeetsO w p fRoot pathUFFindRootSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f pathUFOtherEndSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_callee hRoot fun K hK =>
    ⟨_, pathUFOtherEnd_meets (F := fun V => K * (Nat.log 2 V + 1)) hw hp hK,
      ⟨K + 50, fun _ => by dsimp only; wr_nlinarith⟩⟩

wram_def pathUFIsMiss (fRoot : ℕ) (a, V, x, cBit) {
  r := fRoot(a, x)
  if mem[a + V + r] == 1 {
    return 1
  }
  if mem[a + 3 * V + r] == x {
    return mem[a + 5 * V + r] == cBit
  }
  if mem[a + 4 * V + r] == x {
    return mem[a + 6 * V + r] == cBit
  }
  return 0
}

/-- Test whether color bit `cBit ∈ {0, 1}` is missing at vertex `x` in `O(log V + 1)` time. -/
def pathUFIsMissSpec : Spec (ℕ × PathUFState) where
  pre := fun (V, st) args => ⨆ (a : ℕ) (x : ℕ) (cBit : ℕ),
    ⌜args = [a, V, x, cBit] ∧ x < V ∧ cBit < 2⌝ * pathUF a V st
  post := fun (V, st) args v => ⨆ (a : ℕ) (x : ℕ) (cBit : ℕ),
    ⌜args = [a, V, x, cBit] ∧ v = if pufIsMiss V st x cBit then 1 else 0⌝ * pathUF a V st

theorem pathUFIsMiss_meets {w : ℕ} {p : Program} {f fRoot : ℕ} {F : ℕ → ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFIsMiss fRoot))
    (hRoot : Meets w p fRoot (pathUFFindRootSpec.withCost fun x _ => F x.1)) :
    Meets w p f (pathUFIsMissSpec.withCost fun x _ => F x.1 + 70) := by
  sep_enter ⟨V, st⟩ with hx hcBit
  sep_words
  sep_step
  sep_apply pathUF_eq a V st
  dsimp only [pathUFArraysAssn]
  have hr := h.rep_lt x hx
  have hSr := h.rep_rep x hx
  have hsl := h.size_len
  have he1l := h.end1_len
  have he2l := h.end2_len
  have hm1l := h.miss1_len
  have hm2l := h.miss2_len
  have hsz_eq : arr.size[st.S x]'(by wr_omega) = pufClassSize V st.S (st.S x) := by
    have := (h.root _ hr hSr).2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he1_eq : arr.end1[st.S x]'(by wr_omega) = (st.ep (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have he2_eq : arr.end2[st.S x]'(by wr_omega) = (st.ep (st.S x)).2 := by
    have := (h.root _ hr hSr).2.2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hm1_eq : arr.miss1[st.S x]'(by wr_omega) = (st.ms (st.S x)).1 := by
    have := (h.root _ hr hSr).2.2.2.2.2.2.1; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hm2_eq : arr.miss2[st.S x]'(by wr_omega) = (st.ms (st.S x)).2 := by
    have := (h.root _ hr hSr).2.2.2.2.2.2.2; rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
  have hintro : Assn.list a arr.parent * Assn.list (a + V) arr.size *
      Assn.list (a + 2 * V) arr.relFlip * Assn.list (a + 3 * V) arr.end1 *
      Assn.list (a + 4 * V) arr.end2 * Assn.list (a + 5 * V) arr.miss1 *
      Assn.list (a + 6 * V) arr.miss2 ≤ pathUF a V st * Assn.gc := pathUF_intro h
  sep_run
  · sep_apply hintro; sep_entail
  · symm; rw [ite_eq_left_iff]; intro hp; exfalso; apply hp
    unfold pufIsMiss; exact Or.inl (hsz_eq.symm.trans hcond)
  · sep_apply hintro; sep_entail
  · by_cases hm : arr.miss1[st.S x] = cBit
    · simp only [hm, ↓reduceIte]
      symm; rw [ite_eq_left_iff]; intro hp; exfalso; apply hp
      unfold pufIsMiss; exact Or.inr (Or.inl ⟨he1_eq.symm.trans hcond_1, hm1_eq.symm.trans hm⟩)
    · simp only [hm, ↓reduceIte]
      symm; rw [ite_eq_right_iff]; intro hp; exfalso
      unfold pufIsMiss at hp; dsimp only at hp
      rcases hp with h1 | ⟨-, h2⟩ | ⟨hne, -, -⟩
      · exact hcond (hsz_eq.trans h1)
      · exact hm (hm1_eq.trans h2)
      · exact hne (he1_eq.symm.trans hcond_1)
  · sep_apply hintro; sep_entail
  · by_cases hm : arr.miss2[st.S x] = cBit
    · simp only [hm, ↓reduceIte]
      symm; rw [ite_eq_left_iff]; intro hp; exfalso; apply hp
      unfold pufIsMiss
      exact Or.inr (Or.inr ⟨fun h1 => hcond_1 (he1_eq.trans h1), he2_eq.symm.trans hcond_2,
        hm2_eq.symm.trans hm⟩)
    · simp only [hm, ↓reduceIte]
      symm; rw [ite_eq_right_iff]; intro hp; exfalso
      unfold pufIsMiss at hp; dsimp only at hp
      rcases hp with h1 | ⟨he1, -⟩ | ⟨-, -, h2⟩
      · exact hcond (hsz_eq.trans h1)
      · exact hcond_1 (he1_eq.trans he1)
      · exact hm (hm2_eq.trans h2)
  · sep_apply hintro; sep_entail
  · symm; rw [ite_eq_right_iff]; intro hp; exfalso
    unfold pufIsMiss at hp; dsimp only at hp
    rcases hp with h1 | ⟨he1, -⟩ | ⟨-, he2, -⟩
    · exact hcond (hsz_eq.trans h1)
    · exact hcond_1 (he1_eq.trans he1)
    · exact hcond_2 (he2_eq.trans he2)

theorem pathUFIsMiss_meetsO {w : ℕ} {p : Program} {f fRoot : ℕ} (hw : 6 < 2 ^ w)
    (hp : p.procs[f]? = some (pathUFIsMiss fRoot))
    (hRoot : MeetsO w p fRoot pathUFFindRootSpec fun x _ => Nat.log 2 x.1 + 1) :
    MeetsO w p f pathUFIsMissSpec fun x _ => Nat.log 2 x.1 + 1 :=
  MeetsO.of_callee hRoot fun K hK =>
    ⟨_, pathUFIsMiss_meets (F := fun V => K * (Nat.log 2 V + 1)) hw hp hK,
      ⟨K + 70, fun _ => by dsimp only; wr_nlinarith⟩⟩

end Sec3

end Vizing
