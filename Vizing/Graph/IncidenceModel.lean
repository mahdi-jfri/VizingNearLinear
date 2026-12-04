module

public import Vizing.Graph.ParallelPairBucket

/-!
# Forward-star incidence lists and dummy-vertex augmentation (mathematical model)

This file defines the mathematical model of:
1. `incBuildRun`: building forward-star singly-linked incidence lists (`head`, `next`, `deg`,
   `active`, `maxDeg`) for a subgraph `sub` of `m'` edge indices in a loopless edge list
   `es : List (Fin n × Fin n)`. Each edge position `k < m'` has two half-edges: `2k` at
   `es[sub[k]].1` (stored 1-based as `2k + 1`) and `2k + 1` at `es[sub[k]].2` (stored 1-based
   as `2k + 2`). This matches the `O(m')` WordRAM procedure `incBuild`.
2. `addDummiesRun`: augmenting the incidence lists with a dummy vertex `n` connected by one dummy
   edge `(n, u)` to every active vertex `u < n` of odd degree, producing an even-degree graph on
   vertices `0 .. n` with `m' + d ≤ 3m'` edges. This matches `eulerAddDummies`.
-/

@[expose] public section

namespace Vizing

/-! ### Endpoints of half-edges -/

/-- The vertex endpoint of half-edge `h` (0-based, `0 ≤ h < 2 * sub.length`) of subgraph `sub`:
`2k` belongs to `es[sub[k]].1` and `2k + 1` belongs to `es[sub[k]].2`. -/
def halfEnd {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (h : ℕ) : ℕ :=
  match sub[h / 2]? with
  | some idx => match es[idx]? with
    | some e => if h % 2 = 0 then e.1.val else e.2.val
    | none => 0
  | none => 0

theorem halfEnd_even {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {k : ℕ}
    (hk : k < sub.length) (he : sub[k] < es.length) :
    halfEnd es sub (2 * k) = (es[sub[k]]).1.val := by
  simp [halfEnd, hk, he]

theorem halfEnd_odd {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {k : ℕ}
    (hk : k < sub.length) (he : sub[k] < es.length) :
    halfEnd es sub (2 * k + 1) = (es[sub[k]]).2.val := by
  have hdiv : (2 * k + 1) / 2 = k := by omega
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  simp [halfEnd, hdiv, hmod, hk, he]

theorem halfEnd_lt {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {h : ℕ} (hh : h < 2 * sub.length) :
    halfEnd es sub h < n := by
  have hk : h / 2 < sub.length := by omega
  have he : sub[h / 2] < es.length := hsub _ (List.getElem_mem hk)
  simp only [halfEnd, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem he]
  split_ifs
  · exact (es[sub[h / 2]]).1.isLt
  · exact (es[sub[h / 2]]).2.isLt

/-! ### Forward-star incidence builder model -/

/-- State of building forward-star incidence lists for a subgraph. -/
structure IncState where
  head : List ℕ
  deg : List ℕ
  next : List ℕ
  active : List ℕ
  maxDeg : ℕ

/-- Insert 0-based half-edge `h` at vertex `u` into `IncState`. -/
def incAddHalf (st : IncState) (h u : ℕ) : IncState :=
  let hu := st.head.getD u 0
  let du := st.deg.getD u 0 + 1
  { head := st.head.set u (h + 1)
    deg := st.deg.set u du
    next := st.next.set h hu
    active := if hu = 0 then st.active ++ [u] else st.active
    maxDeg := max st.maxDeg du }

/-- Insert edge position `k` (both half-edges `2k` and `2k + 1`). -/
def incBuildStep {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (st : IncState)
    (k : ℕ) : IncState :=
  let st1 := incAddHalf st (2 * k) (halfEnd es sub (2 * k))
  incAddHalf st1 (2 * k + 1) (halfEnd es sub (2 * k + 1))

/-- Initial empty incidence state for `n` vertices and `nextLen` half-edge slots. -/
def incInit (n nextLen : ℕ) : IncState :=
  ⟨List.replicate n 0, List.replicate n 0, List.replicate nextLen 0, [], 0⟩

/-- Run `incBuildStep` over the first `i` edges of `sub` (using `nextLen ≥ 2 * sub.length`). -/
def incBuildRun {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen i : ℕ) : IncState :=
  (List.range i).foldl (incBuildStep es sub) (incInit n nextLen)

theorem incBuildRun_zero {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen : ℕ) :
    incBuildRun es sub nextLen 0 = incInit n nextLen := rfl

theorem incBuildRun_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen i : ℕ) :
    incBuildRun es sub nextLen (i + 1) =
      incBuildStep es sub (incBuildRun es sub nextLen i) i := by
  simp [incBuildRun, List.range_succ]

/-- The 0-based half-edges among `0 .. m - 1` incident to vertex `u`, in reverse order. -/
def halfBucket {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (m u : ℕ) : List ℕ :=
  ((List.range m).filter fun h => halfEnd es sub h = u).reverse

theorem halfBucket_zero {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (u : ℕ) :
    halfBucket es sub 0 u = [] := rfl

theorem halfBucket_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (m u : ℕ) :
    halfBucket es sub (m + 1) u =
      if halfEnd es sub m = u then m :: halfBucket es sub m u else halfBucket es sub m u := by
  simp only [halfBucket, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

/-- Invariant after inserting the first `m` half-edges `0 .. m - 1` (each at `halfEnd es sub h`). -/
structure IncHalfInv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen m : ℕ)
    (st : IncState) : Prop where
  head_len : st.head.length = n
  deg_len : st.deg.length = n
  next_len : st.next.length = nextLen
  head_le : ∀ u < n, st.head.getD u 0 ≤ m
  next_dec : ∀ j < m, st.next.getD j 0 ≤ j
  next_zero_ge : ∀ j, m ≤ j → j < nextLen → st.next.getD j 0 = 0
  chain_eq : ∀ u < n, ppChain st.next m (st.head.getD u 0) = halfBucket es sub m u
  deg_eq : ∀ u < n, st.deg.getD u 0 = (halfBucket es sub m u).length
  active_nodup : st.active.Nodup
  active_lt : ∀ u ∈ st.active, u < n
  active_mem_iff : ∀ u < n, u ∈ st.active ↔ st.head.getD u 0 ≠ 0
  active_len_le : st.active.length ≤ m
  maxDeg_eq : st.maxDeg = ((List.range n).map fun u => st.deg.getD u 0).foldr max 0

theorem incInit_inv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen : ℕ) :
    IncHalfInv es sub nextLen 0 (incInit n nextLen) := by
  refine ⟨by simp [incInit], by simp [incInit], by simp [incInit], ?_, ?_, ?_, ?_, ?_,
    by simp [incInit], by simp [incInit], ?_, by simp [incInit], ?_⟩
  · intro u _; simp [incInit]
  · intro j hj; omega
  · intro j _ _; simp [incInit]
  · intro u _; simp [ppChain, halfBucket]
  · intro u _; simp [incInit, halfBucket]
  · intro u _; simp [incInit]
  · simp only [incInit]
    symm
    rw [← Nat.le_zero, foldr_max_le_iff]
    intro x hx
    obtain ⟨u, _, rfl⟩ := List.mem_map.1 hx
    simp

theorem incAddHalf_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen m : ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hm_next : m < nextLen) (hm_sub : m < 2 * sub.length)
    {st : IncState} (hinv : IncHalfInv es sub nextLen m st) :
    IncHalfInv es sub nextLen (m + 1) (incAddHalf st m (halfEnd es sub m)) := by
  set u₀ := halfEnd es sub m
  have hu₀ : u₀ < n := halfEnd_lt hsub hm_sub
  have hu₀_head : u₀ < st.head.length := by rw [hinv.head_len]; exact hu₀
  have hu₀_deg : u₀ < st.deg.length := by rw [hinv.deg_len]; exact hu₀
  have hm_len : m < st.next.length := by rw [hinv.next_len]; exact hm_next
  have hh₀ : st.head.getD u₀ 0 ≤ m := hinv.head_le u₀ hu₀
  refine ⟨by simp [incAddHalf, hinv.head_len], by simp [incAddHalf, hinv.deg_len],
    by simp [incAddHalf, hinv.next_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu
    simp only [incAddHalf]
    by_cases heq : u₀ = u
    · subst heq; rw [getD_set_self' hu₀_head]
    · rw [getD_set_ne' heq]; exact Nat.le_succ_of_le (hinv.head_le u hu)
  · intro j hj
    simp only [incAddHalf]
    by_cases hjm : m = j
    · subst hjm; rw [getD_set_self' hm_len]; exact hh₀
    · rw [getD_set_ne' hjm]; exact hinv.next_dec j (by omega)
  · intro j hj1 hj2
    simp only [incAddHalf]
    rw [getD_set_ne' (by omega : m ≠ j)]
    exact hinv.next_zero_ge j (by omega) hj2
  · intro u hu
    rw [halfBucket_succ]
    simp only [incAddHalf]
    by_cases heq : u₀ = u
    · subst heq
      rw [getD_set_self' hu₀_head]
      have hu₀_eq : halfEnd es sub m = u₀ := rfl
      rw [hu₀_eq]
      simp only [↓reduceIte, ppChain]
      congr 1
      rw [getD_set_self' hm_len, ppChain_set_ge hh₀ hinv.next_dec]
      exact hinv.chain_eq u₀ hu
    · have hne : halfEnd es sub m ≠ u := heq
      simp only [hne, ↓reduceIte]
      rw [getD_set_ne' heq, ppChain_set_ge (hinv.head_le u hu) hinv.next_dec,
        ppChain_fuel_ge (Nat.le_succ_of_le (hinv.head_le u hu)) (hinv.head_le u hu)
          (fun j hj => hinv.next_dec j (Nat.lt_of_lt_of_le hj (hinv.head_le u hu)))]
      exact hinv.chain_eq u hu
  · intro u hu
    rw [halfBucket_succ]
    simp only [incAddHalf]
    by_cases heq : u₀ = u
    · subst heq
      rw [getD_set_self' hu₀_deg]
      have hu₀_eq : halfEnd es sub m = u₀ := rfl
      rw [hu₀_eq]
      simp only [↓reduceIte, List.length_cons, hinv.deg_eq u₀ hu]
    · have hne : halfEnd es sub m ≠ u := heq
      simp only [hne, ↓reduceIte]
      rw [getD_set_ne' heq, hinv.deg_eq u hu]
  · simp only [incAddHalf]
    split_ifs with h0
    · have hnot : u₀ ∉ st.active := fun hmem => (hinv.active_mem_iff u₀ hu₀).1 hmem h0
      refine List.nodup_append.2 ⟨hinv.active_nodup, List.nodup_singleton u₀, ?_⟩
      intro a ha b hb hab
      simp only [List.mem_singleton] at hb
      subst hb; subst hab
      exact hnot ha
    · exact hinv.active_nodup
  · intro u hu
    simp only [incAddHalf] at hu
    split_ifs at hu with h0
    · rcases List.mem_append.1 hu with hu | hu
      · exact hinv.active_lt u hu
      · simp only [List.mem_singleton] at hu; subst hu; exact hu₀
    · exact hinv.active_lt u hu
  · intro u hu
    simp only [incAddHalf]
    by_cases heq : u₀ = u
    · subst heq
      rw [getD_set_self' hu₀_head]
      split_ifs with h0
      · simp [u₀]
      · simp [(hinv.active_mem_iff u₀ hu).2 h0]
    · rw [getD_set_ne' heq]
      split_ifs with h0
      · have hne : u ≠ u₀ := fun h => heq h.symm
        simp only [List.mem_append, List.mem_singleton, hne, or_false]
        exact hinv.active_mem_iff u hu
      · exact hinv.active_mem_iff u hu
  · simp only [incAddHalf]
    split_ifs
    · simp; have := hinv.active_len_le; omega
    · have := hinv.active_len_le; omega
  · simp only [incAddHalf]
    rw [hinv.maxDeg_eq]
    apply Nat.le_antisymm
    · refine max_le ?_ ?_
      · rw [foldr_max_le_iff]
        intro x hx
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
        have hu' : u < n := List.mem_range.1 hu
        have hle : st.deg.getD u 0 ≤ (st.deg.set u₀ (st.deg.getD u₀ 0 + 1)).getD u 0 := by
          by_cases heq : u₀ = u
          · subst heq; rw [getD_set_self' hu₀_deg]; omega
          · rw [getD_set_ne' heq]
        exact hle.trans (le_foldr_max_of_mem (List.mem_map.2 ⟨u, hu, rfl⟩))
      · have hmem : st.deg.getD u₀ 0 + 1 ∈
            (List.range n).map fun u => (st.deg.set u₀ (st.deg.getD u₀ 0 + 1)).getD u 0 := by
          refine List.mem_map.2 ⟨u₀, List.mem_range.2 hu₀, ?_⟩
          exact getD_set_self' hu₀_deg
        exact le_foldr_max_of_mem hmem
    · rw [foldr_max_le_iff]
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      by_cases heq : u₀ = u
      · subst heq; rw [getD_set_self' hu₀_deg]; exact le_max_right _ _
      · rw [getD_set_ne' heq]
        exact (le_foldr_max_of_mem (l := (List.range n).map fun u => st.deg.getD u 0)
          (List.mem_map.2 ⟨u, hu, rfl⟩)).trans (le_max_left _ _)

theorem incBuildRun_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen : ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hnext : 2 * sub.length ≤ nextLen) :
    ∀ i ≤ sub.length, IncHalfInv es sub nextLen (2 * i) (incBuildRun es sub nextLen i) := by
  intro i hi
  induction i with
  | zero => exact incInit_inv es sub nextLen
  | succ i ih =>
    have hinv := ih (by omega)
    rw [incBuildRun_succ, incBuildStep]
    have h1 := incAddHalf_inv hsub (by omega) (by omega) hinv
    have h2 := incAddHalf_inv hsub (by omega) (by omega) h1
    simpa [Nat.mul_succ, Nat.add_assoc] using h2

/-! ### Relating `halfBucket` to `multiDegree` and `multiMaxDegree` -/

theorem halfBucket_length_eq_multiDegree {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) (v : Fin n) :
    ∀ i ≤ sub.length,
      (halfBucket es sub (2 * i) v.val).length = multiDegree (subgraphEdges es (sub.take i)) v := by
  intro i hi
  induction i with
  | zero => simp [halfBucket, multiDegree]
  | succ i ih =>
    have hlt : i < sub.length := by omega
    have he : sub[i] < es.length := hsub _ (List.getElem_mem hlt)
    have hlo : (es[sub[i]]).1 ≠ (es[sub[i]]).2 := hl _ (List.getElem_mem he)
    have htake : sub.take (i + 1) = sub.take i ++ [sub[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt]; rfl
    rw [htake, subgraphEdges_append, multiDegree_append, subgraphEdges_cons_of_lt he,
      subgraphEdges_nil, multiDegree_cons, multiDegree_nil, Nat.add_zero]
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by omega, halfBucket_succ, halfBucket_succ]
    rw [halfEnd_odd hlt he, halfEnd_even hlt he]
    have hne : (es[sub[i]]).1.val ≠ (es[sub[i]]).2.val := fun h => hlo (Fin.ext h)
    have hprev := ih (by omega)
    by_cases h2 : (es[sub[i]]).2.val = v.val
    · have h1 : (es[sub[i]]).1.val ≠ v.val := by omega
      have h2' : (es[sub[i]]).2 = v := Fin.ext h2
      simp only [h1, h2', or_true, ↓reduceIte, List.length_cons, hprev]
    · by_cases h1 : (es[sub[i]]).1.val = v.val
      · have h1' : (es[sub[i]]).1 = v := Fin.ext h1
        simp only [h2, h1', true_or, ↓reduceIte, List.length_cons, hprev]
      · have hnot : ¬ ((es[sub[i]]).1 = v ∨ (es[sub[i]]).2 = v) := by
          intro hor
          rcases hor with heq1 | heq2
          · exact h1 (congrArg Fin.val heq1)
          · exact h2 (congrArg Fin.val heq2)
        simp only [h2, h1, hnot, ↓reduceIte, hprev, Nat.add_zero]

theorem incBuildRun_deg_eq {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen : ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) (hnext : 2 * sub.length ≤ nextLen)
    (v : Fin n) :
    (incBuildRun es sub nextLen sub.length).deg.getD v.val 0 =
      multiDegree (subgraphEdges es sub) v := by
  have hinv := incBuildRun_inv hsub hnext sub.length le_rfl
  rw [hinv.deg_eq v.val v.isLt, halfBucket_length_eq_multiDegree hl hsub v sub.length le_rfl,
    List.take_length]

theorem incBuildRun_maxDeg_eq {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen : ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) (hnext : 2 * sub.length ≤ nextLen) :
    (incBuildRun es sub nextLen sub.length).maxDeg = multiMaxDegree (subgraphEdges es sub) := by
  have hinv := incBuildRun_inv hsub hnext sub.length le_rfl
  rw [hinv.maxDeg_eq]
  apply Nat.le_antisymm
  · rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    have hu' : u < n := List.mem_range.1 hu
    have hdeg := incBuildRun_deg_eq hl hsub hnext ⟨u, hu'⟩
    rw [hdeg]
    exact multiDegree_le_multiMaxDegree _ ⟨u, hu'⟩
  · rw [multiMaxDegree_le_iff]
    intro v
    rw [← incBuildRun_deg_eq hl hsub hnext v]
    exact le_foldr_max_of_mem (List.mem_map.2 ⟨v.val, List.mem_range.2 v.isLt, rfl⟩)

/-! ### Augmenting with dummy vertex `n` for odd-degree vertices -/

/-- State when adding dummy edges `(n, u)` for odd-degree vertices `u ∈ active`.
`head` has length `n + 1` (slot `n` is the dummy vertex). -/
structure DummyAugState where
  head : List ℕ
  next : List ℕ
  dummyEnd : List ℕ

/-- Add one dummy edge `(n, u)` at edge index `r + st.dummyEnd.length` if `deg[u]` is odd. -/
def addDummyStep (n r : ℕ) (deg : List ℕ) (st : DummyAugState) (u : ℕ) : DummyAugState :=
  if deg.getD u 0 % 2 = 1 then
    let eIdx := r + st.dummyEnd.length
    let h1 := 2 * eIdx
    let h2 := 2 * eIdx + 1
    let hn := st.head.getD n 0
    let hu := st.head.getD u 0
    { head := (st.head.set n (h1 + 1)).set u (h2 + 1)
      next := (st.next.set h1 hn).set h2 hu
      dummyEnd := st.dummyEnd ++ [u] }
  else st

/-- Run `addDummyStep` over `active`. -/
def addDummiesRun (n r : ℕ) (head₀ deg next₀ active : List ℕ) : DummyAugState :=
  active.foldl (addDummyStep n r deg) ⟨head₀ ++ [0], next₀, []⟩

/-- The augmented edge list on vertices `0 .. n` (`r` real edges followed by `d` dummy edges
`(n, dummyEnd[j])`). -/
def augEdges {n : ℕ} (es : List (Fin n × Fin n)) (sub dummyEnd : List ℕ) : List (ℕ × ℕ) :=
  (subgraphEdges es sub).map (fun e => (e.1.val, e.2.val)) ++ dummyEnd.map fun u => (n, u)

/-- Endpoint of 0-based half-edge `h` in the augmented edge list `augEdges`. -/
def augHalfEnd (E : List (ℕ × ℕ)) (h : ℕ) : ℕ :=
  match E[h / 2]? with
  | some e => if h % 2 = 0 then e.1 else e.2
  | none => 0

/-- Half-edges of `E` incident to vertex `u` in reverse order. -/
def augHalfBucket (E : List (ℕ × ℕ)) (u : ℕ) : List ℕ :=
  ((List.range (2 * E.length)).filter fun h => augHalfEnd E h = u).reverse

/-- Degree of vertex `u` in a `List (ℕ × ℕ)` of loopless edges (`e.1 ≠ e.2`). -/
def natDegree (E : List (ℕ × ℕ)) (u : ℕ) : ℕ :=
  E.countP fun e => e.1 = u ∨ e.2 = u

theorem augHalfBucket_nil (u : ℕ) : augHalfBucket [] u = [] := rfl

theorem augHalfBucket_append_singleton (E : List (ℕ × ℕ)) (e : ℕ × ℕ) (u : ℕ) :
    augHalfBucket (E ++ [e]) u =
      (if e.2 = u then [2 * E.length + 1] else []) ++
      (if e.1 = u then [2 * E.length] else []) ++
      augHalfBucket E u := by
  have hlen : 2 * (E ++ [e]).length = (2 * E.length + 1) + 1 := by simp; omega
  have he1 : augHalfEnd (E ++ [e]) (2 * E.length) = e.1 := by
    have hdiv : (2 * E.length) / 2 = E.length := by omega
    simp [augHalfEnd, hdiv]
  have he2 : augHalfEnd (E ++ [e]) (2 * E.length + 1) = e.2 := by
    have hdiv : (2 * E.length + 1) / 2 = E.length := by omega
    have hmod : (2 * E.length + 1) % 2 = 1 := by omega
    simp [augHalfEnd, hdiv, hmod]
  have hfilt : (List.range (2 * E.length)).filter (fun h => decide (augHalfEnd (E ++ [e]) h = u)) =
      (List.range (2 * E.length)).filter (fun h => decide (augHalfEnd E h = u)) := by
    refine List.filter_congr fun h hh => ?_
    have hlt : h / 2 < E.length := by have := List.mem_range.1 hh; omega
    simp only [augHalfEnd, List.getElem?_append_left hlt]
    rfl
  unfold augHalfBucket
  rw [hlen, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
    List.filter_cons, List.filter_cons, he1, he2, hfilt]
  simp only [List.filter_nil, decide_eq_true_eq]
  split_ifs <;> simp

theorem augHalfBucket_of_real {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (u : ℕ) :
    augHalfBucket ((subgraphEdges es sub).map fun e => (e.1.val, e.2.val)) u =
      halfBucket es sub (2 * sub.length) u := by
  have hlen : ((subgraphEdges es sub).map fun e => (e.1.val, e.2.val)).length = sub.length := by
    rw [List.length_map, subgraphEdges_length hsub]
  unfold augHalfBucket halfBucket
  rw [hlen]
  congr 1
  refine List.filter_congr fun h hh => ?_
  have hlt : h / 2 < sub.length := by have := List.mem_range.1 hh; omega
  have he : sub[h / 2] < es.length := hsub _ (List.getElem_mem hlt)
  have hget := subgraphEdges_getElem hsub hlt
  simp only [augHalfEnd, halfEnd, List.getElem?_eq_getElem (by rw [hlen]; exact hlt),
    List.getElem_map, hget, List.getElem?_eq_getElem hlt, List.getElem?_eq_getElem he]

/-- Invariant for `addDummiesRun`: after processing prefix `pref` of `active`, `head` and `next`
encode the exact incidence lists of `augEdges es sub st.dummyEnd`, and `st.dummyEnd` holds the
odd-degree vertices in `pref`. -/
structure DummyAugInv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (nextLen : ℕ)
    (deg pref : List ℕ) (st : DummyAugState) : Prop where
  head_len : st.head.length = n + 1
  next_len : st.next.length = nextLen
  dummy_eq : st.dummyEnd = pref.filter fun u => deg.getD u 0 % 2 = 1
  head_le : ∀ u ≤ n, st.head.getD u 0 ≤ 2 * (sub.length + st.dummyEnd.length)
  next_dec : ∀ j < 2 * (sub.length + st.dummyEnd.length), st.next.getD j 0 ≤ j
  next_zero_ge : ∀ j, 2 * (sub.length + st.dummyEnd.length) ≤ j → j < nextLen → st.next.getD j 0 = 0
  chain_eq : ∀ u ≤ n,
    ppChain st.next (2 * (sub.length + st.dummyEnd.length)) (st.head.getD u 0) =
      augHalfBucket (augEdges es sub st.dummyEnd) u

theorem addDummyStep_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen : ℕ}
    {deg pref : List ℕ} {st : DummyAugState}
    (hsub : ∀ x ∈ sub, x < es.length)
    (hnext : 2 * (sub.length + st.dummyEnd.length + 1) ≤ nextLen)
    (hinv : DummyAugInv es sub nextLen deg pref st) {u : ℕ} (hu : u < n) :
    DummyAugInv es sub nextLen deg (pref ++ [u]) (addDummyStep n sub.length deg st u) := by
  simp only [addDummyStep]
  split_ifs with hodd
  · set eIdx := sub.length + st.dummyEnd.length
    have hElen : (augEdges es sub st.dummyEnd).length = eIdx := by
      simp [augEdges, subgraphEdges_length hsub, eIdx]
    have haug_append : augEdges es sub (st.dummyEnd ++ [u]) =
        augEdges es sub st.dummyEnd ++ [(n, u)] := by
      simp [augEdges, List.append_assoc]
    have hn_len : n < st.head.length := by rw [hinv.head_len]; omega
    have hu_len : u < (st.head.set n (2 * eIdx + 1)).length := by simp [hinv.head_len]; omega
    have h1_len : 2 * eIdx < st.next.length := by rw [hinv.next_len]; omega
    have h2_len : 2 * eIdx + 1 < (st.next.set (2 * eIdx) (st.head.getD n 0)).length := by
      simp [hinv.next_len]; omega
    have hhn : st.head.getD n 0 ≤ 2 * eIdx := hinv.head_le n le_rfl
    have hhu : st.head.getD u 0 ≤ 2 * eIdx := hinv.head_le u (by omega)
    have hne_nu : n ≠ u := by omega
    have hlen' : 2 * (sub.length + (st.dummyEnd ++ [u]).length) = 2 * eIdx + 2 := by
      simp [eIdx]; omega
    refine ⟨by simp [hinv.head_len], by simp [hinv.next_len], ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem?_getD] at hodd
      simp [hinv.dummy_eq, hodd]
    · intro v hv
      rw [hlen']
      by_cases hvu : u = v
      · subst hvu; rw [getD_set_self' hu_len]
      · rw [getD_set_ne' hvu]
        by_cases hvn : n = v
        · subst hvn; rw [getD_set_self' hn_len]; omega
        · rw [getD_set_ne' hvn]; have := hinv.head_le v hv; omega
    · intro j hj
      rw [hlen'] at hj
      by_cases hj2 : 2 * eIdx + 1 = j
      · subst hj2; rw [getD_set_self' h2_len]; omega
      · rw [getD_set_ne' hj2]
        by_cases hj1 : 2 * eIdx = j
        · subst hj1; rw [getD_set_self' h1_len]; exact hhn
        · rw [getD_set_ne' hj1]; exact hinv.next_dec j (by omega)
    · intro j hj1 hj2
      rw [hlen'] at hj1
      rw [getD_set_ne' (by omega : 2 * eIdx + 1 ≠ j), getD_set_ne' (by omega : 2 * eIdx ≠ j)]
      exact hinv.next_zero_ge j (by omega) hj2
    · intro v hv
      rw [hlen', haug_append, augHalfBucket_append_singleton, hElen]
      have hnext_dec1 : ∀ j < 2 * eIdx + 1,
          (st.next.set (2 * eIdx) (st.head.getD n 0)).getD j 0 ≤ j := by
        intro j hj
        by_cases hj1 : 2 * eIdx = j
        · subst hj1; rw [getD_set_self' h1_len]; exact hhn
        · rw [getD_set_ne' hj1]; exact hinv.next_dec j (by omega)
      by_cases hvu : u = v
      · subst hvu
        rw [getD_set_self' hu_len]
        have hne' : n ≠ u := hne_nu
        simp only [↓reduceIte, hne', List.append_nil, List.singleton_append, ppChain]
        congr 1
        rw [getD_set_self' h2_len, ppChain_set_ge (by omega : st.head.getD u 0 ≤ 2 * eIdx + 1) hnext_dec1,
          ppChain_set_ge hhu hinv.next_dec,
          ppChain_fuel_ge (by omega : st.head.getD u 0 ≤ 2 * eIdx + 1) hhu
            (fun j hj => hinv.next_dec j (Nat.lt_of_lt_of_le hj hhu))]
        exact hinv.chain_eq u hv
      · rw [getD_set_ne' hvu]
        by_cases hvn : n = v
        · subst hvn
          rw [getD_set_self' hn_len]
          simp only [hvu, ↓reduceIte, List.nil_append, List.singleton_append, ppChain]
          congr 1
          rw [getD_set_ne' (by omega : 2 * eIdx + 1 ≠ 2 * eIdx), getD_set_self' h1_len,
            ppChain_set_ge (by omega : st.head.getD n 0 ≤ 2 * eIdx + 1) hnext_dec1,
            ppChain_set_ge hhn hinv.next_dec,
            ppChain_fuel_ge (by omega : st.head.getD n 0 ≤ 2 * eIdx + 1) hhn
              (fun j hj => hinv.next_dec j (Nat.lt_of_lt_of_le hj hhn))]
          exact hinv.chain_eq n le_rfl
        · rw [getD_set_ne' hvn]
          simp only [hvu, hvn, ↓reduceIte, List.nil_append]
          have hhv : st.head.getD v 0 ≤ 2 * eIdx := hinv.head_le v hv
          rw [ppChain_set_ge (by omega : st.head.getD v 0 ≤ 2 * eIdx + 1) hnext_dec1,
            ppChain_set_ge hhv hinv.next_dec,
            ppChain_fuel_ge (by omega : st.head.getD v 0 ≤ 2 * eIdx + 2) hhv
              (fun j hj => hinv.next_dec j (Nat.lt_of_lt_of_le hj hhv))]
          exact hinv.chain_eq v hv
  · refine ⟨hinv.head_len, hinv.next_len, ?_, hinv.head_le, hinv.next_dec, hinv.next_zero_ge,
      hinv.chain_eq⟩
    rw [List.getD_eq_getElem?_getD] at hodd
    simp [hinv.dummy_eq, hodd]

theorem addDummiesRun_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} {nextLen : ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length)
    (hnext : 6 * sub.length ≤ nextLen) :
    let ist := incBuildRun es sub nextLen sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    DummyAugInv es sub nextLen ist.deg ist.active dst ∧
    dst.dummyEnd.Nodup ∧
    (∀ u ∈ dst.dummyEnd, u < n) ∧
    (∀ v : Fin n, v.val ∈ dst.dummyEnd ↔ Odd (multiDegree (subgraphEdges es sub) v)) ∧
    dst.dummyEnd.length ≤ 2 * sub.length ∧
    Even dst.dummyEnd.length := by
  have hinc := incBuildRun_inv hsub (by omega : 2 * sub.length ≤ nextLen) sub.length le_rfl
  set ist := incBuildRun es sub nextLen sub.length
  have hmain : ∀ pref rest : List ℕ,
      (∀ u ∈ rest, u < n) →
      ∀ st, DummyAugInv es sub nextLen ist.deg pref st →
        st.dummyEnd.length + rest.length ≤ 2 * sub.length →
        DummyAugInv es sub nextLen ist.deg (pref ++ rest)
          (rest.foldl (addDummyStep n sub.length ist.deg) st) := by
    intro pref rest
    induction rest generalizing pref with
    | nil =>
      intro _ st hst _
      simpa only [List.foldl_nil, List.append_nil] using hst
    | cons u rest ih =>
      intro hlt st hst hbound
      have hu : u < n := hlt u (List.mem_cons_self ..)
      have hstep := addDummyStep_inv hsub (by simp at hbound; omega) hst hu
      have hbound' : (addDummyStep n sub.length ist.deg st u).dummyEnd.length + rest.length ≤
          2 * sub.length := by
        simp only [addDummyStep]
        split_ifs <;> simp at hbound ⊢ <;> omega
      have hlt' : ∀ w ∈ rest, w < n := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
      have := ih (pref ++ [u]) hlt' _ hstep hbound'
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using this
  have hinit : DummyAugInv es sub nextLen ist.deg [] ⟨ist.head ++ [0], ist.next, []⟩ := by
    refine ⟨by simp [hinc.head_len], hinc.next_len, rfl, ?_, ?_, ?_, ?_⟩
    · intro u hu
      by_cases hlt : u < n
      · rw [List.getD_append _ _ _ _ (by rw [hinc.head_len]; exact hlt)]
        simpa using hinc.head_le u hlt
      · have heq : u = n := by omega
        subst heq
        rw [List.getD_append_right _ _ _ _ (by rw [hinc.head_len])]
        simp [hinc.head_len]
    · simpa using hinc.next_dec
    · simpa using hinc.next_zero_ge
    · intro u hu
      have haug0 : augEdges es sub [] = (subgraphEdges es sub).map fun e => (e.1.val, e.2.val) := by
        simp [augEdges]
      rw [haug0, augHalfBucket_of_real hsub]
      simp only [List.length_nil, Nat.add_zero]
      by_cases hlt : u < n
      · rw [List.getD_append _ _ _ _ (by rw [hinc.head_len]; exact hlt)]
        exact hinc.chain_eq u hlt
      · have heq : u = n := by omega
        subst heq
        rw [List.getD_append_right _ _ _ _ (by rw [hinc.head_len]), hinc.head_len, Nat.sub_self]
        simp only [List.getD_cons_zero]
        have hch0 : ppChain ist.next (2 * sub.length) 0 = [] := by
          cases 2 * sub.length <;> rfl
        rw [hch0]
        symm
        unfold halfBucket
        rw [List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
        intro h hh
        have hlt' : h < 2 * sub.length := List.mem_range.1 hh
        have := halfEnd_lt hsub hlt'
        simp; omega
  have hfin := hmain [] ist.active hinc.active_lt _ hinit (by simpa using hinc.active_len_le)
  rw [List.nil_append] at hfin
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  change DummyAugInv es sub nextLen ist.deg ist.active dst at hfin
  have hnodup : dst.dummyEnd.Nodup := by
    rw [hfin.dummy_eq]; exact hinc.active_nodup.filter _
  have hlt : ∀ u ∈ dst.dummyEnd, u < n := by
    intro u hu
    rw [hfin.dummy_eq, List.mem_filter] at hu
    exact hinc.active_lt u hu.1
  have hmem : ∀ v : Fin n, v.val ∈ dst.dummyEnd ↔ Odd (multiDegree (subgraphEdges es sub) v) := by
    intro v
    rw [hfin.dummy_eq, List.mem_filter, decide_eq_true_eq, incBuildRun_deg_eq hl hsub (by omega) v]
    constructor
    · rintro ⟨_, hmod⟩
      exact Nat.odd_iff.2 hmod
    · intro hodd
      have hmod : multiDegree (subgraphEdges es sub) v % 2 = 1 := Nat.odd_iff.1 hodd
      refine ⟨?_, hmod⟩
      rw [hinc.active_mem_iff v.val v.isLt]
      intro hz
      have hch := hinc.chain_eq v.val v.isLt
      rw [hz] at hch
      have hnil : ppChain ist.next (2 * sub.length) 0 = [] := by cases 2 * sub.length <;> rfl
      rw [hnil] at hch
      have hdeg := hinc.deg_eq v.val v.isLt
      rw [← hch, List.length_nil, incBuildRun_deg_eq hl hsub (by omega) v] at hdeg
      omega
  have hlen_le : dst.dummyEnd.length ≤ 2 * sub.length := by
    rw [hfin.dummy_eq]
    exact (List.length_filter_le _ _).trans hinc.active_len_le
  have heven : Even dst.dummyEnd.length := by
    have hhs := sum_multiDegree (isLoopless_subgraphEdges hl sub)
    have hmod_sum : ∀ l : List (Fin n),
        (l.map (multiDegree (subgraphEdges es sub))).sum % 2 =
          (l.countP fun v => decide (Odd (multiDegree (subgraphEdges es sub) v))) % 2 := by
      intro l
      induction l with
      | nil => simp
      | cons v vs ih =>
        simp only [List.map_cons, List.sum_cons, List.countP_cons]
        by_cases h : Odd (multiDegree (subgraphEdges es sub) v)
        · have hm := Nat.odd_iff.1 h
          simp [h]; omega
        · have hm : multiDegree (subgraphEdges es sub) v % 2 = 0 := by
            have := Nat.not_odd_iff_even.1 h; exact Nat.even_iff.1 this
          simp [h]; omega
    have hsum0 : ((List.finRange n).map (multiDegree (subgraphEdges es sub))).sum % 2 = 0 := by
      rw [hhs]; omega
    have hcnt_eq : (List.finRange n).countP
        (fun v => decide (Odd (multiDegree (subgraphEdges es sub) v))) = dst.dummyEnd.length := by
      rw [List.countP_eq_length_filter]
      have hperm : (((List.finRange n).filter
          fun v => decide (Odd (multiDegree (subgraphEdges es sub) v))).map Fin.val).Perm
          dst.dummyEnd := by
        refine (List.perm_ext_iff_of_nodup ?_ hnodup).2 fun u => ?_
        · exact ((List.nodup_finRange n).filter _).map Fin.val_injective
        · simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · rintro ⟨v, hv, rfl⟩; exact (hmem v).2 hv
          · intro hu; exact ⟨⟨u, hlt u hu⟩, (hmem ⟨u, hlt u hu⟩).1 hu, rfl⟩
      rw [← hperm.length_eq, List.length_map]
    have hm := hmod_sum (List.finRange n)
    rw [hsum0, hcnt_eq] at hm
    exact Nat.even_iff.2 hm.symm
  exact ⟨hfin, hnodup, hlt, hmem, hlen_le, heven⟩

end Vizing
