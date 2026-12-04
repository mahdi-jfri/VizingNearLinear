module

public import Vizing.Graph.Subgraph

/-!
# Canonical endpoints, parallel matching, and `lo`-endpoint bucketing

This file defines the first stage of parallel-edge pairing:
- canonical endpoints `loEnd`, `hiEnd`, `subLo`, `subHi`,
- `ParallelMatched es P₁ P₂` (entry-by-entry parallel pairs of edge lists),
- the linked-list bucketing model `ppBucketRun` (matching the `O(m')` WordRAM procedure `ppBucket`),
- the invariant `ppBucketRun_inv` and the permutation theorem `loBucket_flatMap_perm`.
-/

@[expose] public section

namespace Vizing

/-! ### Small `List.getD` helpers -/

theorem getD_set_self' {l : List ℕ} {i v : ℕ} (hi : i < l.length) :
    (l.set i v).getD i 0 = v := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_set_ne' {l : List ℕ} {i j v : ℕ} (h : i ≠ j) :
    (l.set i v).getD j 0 = l.getD j 0 := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_replicate_zero (n i : ℕ) : (List.replicate n 0).getD i 0 = 0 := by
  by_cases hi : i < n <;> simp [List.getD_eq_getElem?_getD, hi]

/-! ### Canonical endpoints of an edge -/

/-- The smaller endpoint of an edge. -/
def loEnd {n : ℕ} (e : Fin n × Fin n) : ℕ := min e.1.val e.2.val

/-- The larger endpoint of an edge. -/
def hiEnd {n : ℕ} (e : Fin n × Fin n) : ℕ := max e.1.val e.2.val

theorem loEnd_lt {n : ℕ} (e : Fin n × Fin n) : loEnd e < n :=
  lt_of_le_of_lt (Nat.min_le_left _ _) e.1.isLt

theorem hiEnd_lt {n : ℕ} (e : Fin n × Fin n) : hiEnd e < n :=
  max_lt e.1.isLt e.2.isLt

theorem loEnd_lt_hiEnd {n : ℕ} {e : Fin n × Fin n} (h : e.1 ≠ e.2) : loEnd e < hiEnd e := by
  have hne : e.1.val ≠ e.2.val := fun heq => h (Fin.ext heq)
  simp only [loEnd, hiEnd]
  omega

theorem sym2_eq_iff_loEnd_hiEnd {n : ℕ} (e₁ e₂ : Fin n × Fin n) :
    s(e₁.1, e₁.2) = s(e₂.1, e₂.2) ↔ loEnd e₁ = loEnd e₂ ∧ hiEnd e₁ = hiEnd e₂ := by
  rw [Sym2.eq_iff]
  simp only [loEnd, hiEnd, Fin.ext_iff]
  omega

theorem sym2_eq_imp_mem_iff {n : ℕ} {a b c d v : Fin n} (h : s(a, b) = s(c, d)) :
    (a = v ∨ b = v) ↔ (c = v ∨ d = v) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Iff.rfl
  · exact or_comm

/-- The `lo` endpoint of subgraph position `k` (or `0` if out of bounds). -/
def subLo {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (k : ℕ) : ℕ :=
  match sub[k]? with
  | some idx => match es[idx]? with
    | some e => loEnd e
    | none => 0
  | none => 0

/-- The `hi` endpoint of subgraph position `k` (or `0` if out of bounds). -/
def subHi {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (k : ℕ) : ℕ :=
  match sub[k]? with
  | some idx => match es[idx]? with
    | some e => hiEnd e
    | none => 0
  | none => 0

theorem subLo_eq {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {k : ℕ} (hk : k < sub.length) (he : sub[k] < es.length) :
    subLo es sub k = loEnd es[sub[k]] := by
  simp [subLo, hk, he]

theorem subHi_eq {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {k : ℕ} (hk : k < sub.length) (he : sub[k] < es.length) :
    subHi es sub k = hiEnd es[sub[k]] := by
  simp [subHi, hk, he]

theorem subLo_eq_getD {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {k : ℕ} (hk : k < sub.length) (he : sub.getD k 0 < es.length) :
    subLo es sub k = loEnd es[sub.getD k 0] := by
  have hk' : sub.getD k 0 = sub[k] := List.getD_eq_getElem _ _ hk
  generalize hq : sub.getD k 0 = q at he hk' ⊢
  subst hk'
  exact subLo_eq hk he

theorem subHi_eq_getD {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {k : ℕ} (hk : k < sub.length) (he : sub.getD k 0 < es.length) :
    subHi es sub k = hiEnd es[sub.getD k 0] := by
  have hk' : sub.getD k 0 = sub[k] := List.getD_eq_getElem _ _ hk
  generalize hq : sub.getD k 0 = q at he hk' ⊢
  subst hk'
  exact subHi_eq hk he

theorem subLo_lt {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ i ∈ sub, i < es.length) {k : ℕ} (hk : k < sub.length) :
    subLo es sub k < n := by
  rw [subLo_eq hk (hsub _ (List.getElem_mem hk))]
  exact loEnd_lt _

theorem subHi_lt {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ i ∈ sub, i < es.length) {k : ℕ} (hk : k < sub.length) :
    subHi es sub k < n := by
  rw [subHi_eq hk (hsub _ (List.getElem_mem hk))]
  exact hiEnd_lt _

/-! ### Parallel-matched edge lists -/

/-- Two lists of edge indices `P₁, P₂` into `es` are parallel-matched if they have the same length
and their corresponding edges share the same unordered pair of endpoints. -/
def ParallelMatched {n : ℕ} (es : List (Fin n × Fin n)) (P₁ P₂ : List ℕ) : Prop :=
  P₁.length = P₂.length ∧
    ∀ j (h₁ : j < P₁.length) (h₂ : j < P₂.length),
      match es[P₁[j]]?, es[P₂[j]]? with
      | some e₁, some e₂ => s(e₁.1, e₁.2) = s(e₂.1, e₂.2)
      | _, _ => False

theorem ParallelMatched.nil {n : ℕ} (es : List (Fin n × Fin n)) : ParallelMatched es [] [] :=
  ⟨rfl, fun _ h => by simp at h⟩

theorem ParallelMatched.append {n : ℕ} {es : List (Fin n × Fin n)} {A₁ A₂ B₁ B₂ : List ℕ}
    (hA : ParallelMatched es A₁ A₂) (hB : ParallelMatched es B₁ B₂) :
    ParallelMatched es (A₁ ++ B₁) (A₂ ++ B₂) := by
  have hlenA := hA.1
  have hlenB := hB.1
  refine ⟨by simp [hlenA, hlenB], fun j h₁ h₂ => ?_⟩
  rw [List.length_append] at h₁ h₂
  by_cases hj : j < A₁.length
  · have hj₂ : j < A₂.length := by omega
    rw [List.getElem_append_left hj, List.getElem_append_left hj₂]
    exact hA.2 j hj hj₂
  · have hge₁ : A₁.length ≤ j := by omega
    have hge₂ : A₂.length ≤ j := by omega
    rw [List.getElem_append_right hge₁, List.getElem_append_right hge₂]
    have h1' : j - A₁.length < B₁.length := by omega
    have h2' : j - A₂.length < B₂.length := by omega
    have hsub_eq : j - A₂.length = j - A₁.length := by omega
    have hb := hB.2 (j - A₁.length) h1' (by omega)
    simpa only [hsub_eq] using hb

theorem ParallelMatched.singleton {n : ℕ} {es : List (Fin n × Fin n)} {i₁ i₂ : ℕ}
    (h₁ : i₁ < es.length) (h₂ : i₂ < es.length)
    (heq : s((es[i₁]).1, (es[i₁]).2) = s((es[i₂]).1, (es[i₂]).2)) :
    ParallelMatched es [i₁] [i₂] := by
  refine ⟨rfl, fun j hj₁ _ => ?_⟩
  have hj0 : j = 0 := by simp at hj₁; omega
  subst hj0
  simp [h₁, h₂, heq]

theorem ParallelMatched.tail {n : ℕ} {es : List (Fin n × Fin n)} {a b : ℕ} {P₁ P₂ : List ℕ}
    (hm : ParallelMatched es (a :: P₁) (b :: P₂)) : ParallelMatched es P₁ P₂ := by
  refine ⟨by have := hm.1; simp at this; exact this, fun j h₁ h₂ => ?_⟩
  have h := hm.2 (j + 1) (Nat.succ_lt_succ h₁) (Nat.succ_lt_succ h₂)
  simpa using h

theorem ParallelMatched.multiDegree_eq {n : ℕ} {es : List (Fin n × Fin n)} {P₁ P₂ : List ℕ}
    (hm : ParallelMatched es P₁ P₂) (v : Fin n) :
    multiDegree (subgraphEdges es P₁) v = multiDegree (subgraphEdges es P₂) v := by
  induction P₁ generalizing P₂ with
  | nil =>
    cases P₂ with
    | nil => rfl
    | cons _ _ => exact absurd hm.1 (by simp)
  | cons a P₁ ih =>
    cases P₂ with
    | nil => exact absurd hm.1 (by simp)
    | cons b P₂ =>
      have h0 := hm.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      cases ha : es[a]? with
      | none => rw [ha] at h0; exact False.elim h0
      | some e₁ =>
        cases hb : es[b]? with
        | none => rw [ha, hb] at h0; exact False.elim h0
        | some e₂ =>
          rw [ha, hb] at h0
          have hsub₁ : subgraphEdges es (a :: P₁) = e₁ :: subgraphEdges es P₁ := by
            simp [subgraphEdges, ha]
          have hsub₂ : subgraphEdges es (b :: P₂) = e₂ :: subgraphEdges es P₂ := by
            simp [subgraphEdges, hb]
          rw [hsub₁, hsub₂, multiDegree_cons, multiDegree_cons, ih hm.tail]
          have hiff := sym2_eq_imp_mem_iff (v := v) h0
          by_cases hv : e₁.1 = v ∨ e₁.2 = v
          · simp [hv, hiff.1 hv]
          · simp [hv, mt hiff.2 hv]

theorem ParallelMatched.edgeMultiplicity_eq {n : ℕ} {es : List (Fin n × Fin n)} {P₁ P₂ : List ℕ}
    (hm : ParallelMatched es P₁ P₂) (u v : Fin n) :
    edgeMultiplicity (subgraphEdges es P₁) u v = edgeMultiplicity (subgraphEdges es P₂) u v := by
  induction P₁ generalizing P₂ with
  | nil =>
    cases P₂ with
    | nil => rfl
    | cons _ _ => exact absurd hm.1 (by simp)
  | cons a P₁ ih =>
    cases P₂ with
    | nil => exact absurd hm.1 (by simp)
    | cons b P₂ =>
      have h0 := hm.2 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at h0
      cases ha : es[a]? with
      | none => rw [ha] at h0; exact False.elim h0
      | some e₁ =>
        cases hb : es[b]? with
        | none => rw [ha, hb] at h0; exact False.elim h0
        | some e₂ =>
          rw [ha, hb] at h0
          have hsub₁ : subgraphEdges es (a :: P₁) = e₁ :: subgraphEdges es P₁ := by
            simp [subgraphEdges, ha]
          have hsub₂ : subgraphEdges es (b :: P₂) = e₂ :: subgraphEdges es P₂ := by
            simp [subgraphEdges, hb]
          rw [hsub₁, hsub₂, edgeMultiplicity_cons, edgeMultiplicity_cons, h0, ih hm.tail]

/-! ### Step A1: Bucketing by `loEnd` -/

/-- State of bucketing edges `0 .. i - 1` by their `loEnd`. -/
structure PPBucketState where
  head : List ℕ
  next : List ℕ
  active : List ℕ

/-- Insert edge position `k` into bucket `lo = subLo es sub k`. -/
def ppBucketStep {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (st : PPBucketState)
    (k : ℕ) : PPBucketState :=
  let u := subLo es sub k
  let h := st.head.getD u 0
  { head := st.head.set u (k + 1)
    next := st.next.set k h
    active := if h = 0 then st.active ++ [u] else st.active }

/-- Bucket the first `i` edge positions `0 .. i - 1`. -/
def ppBucketRun {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i : ℕ) : PPBucketState :=
  (List.range i).foldl (ppBucketStep es sub)
    ⟨List.replicate n 0, List.replicate sub.length 0, []⟩

/-- Follow a 1-based linked list `next` from 1-based pointer `p` with fuel `fuel`. -/
def ppChain (next : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | _ + 1, 0 => []
  | fuel + 1, p + 1 => p :: ppChain next fuel (next.getD p 0)

theorem ppBucketRun_zero {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    ppBucketRun es sub 0 = ⟨List.replicate n 0, List.replicate sub.length 0, []⟩ := rfl

theorem ppBucketRun_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i : ℕ) :
    ppBucketRun es sub (i + 1) = ppBucketStep es sub (ppBucketRun es sub i) i := by
  simp [ppBucketRun, List.range_succ]

/-- The positions among `0 .. i - 1` with `subLo = u`, in reverse order (matching the linked list). -/
def loBucket {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i u : ℕ) : List ℕ :=
  ((List.range i).filter fun k => subLo es sub k = u).reverse

theorem loBucket_zero {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (u : ℕ) :
    loBucket es sub 0 u = [] := rfl

theorem loBucket_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i u : ℕ) :
    loBucket es sub (i + 1) u =
      if subLo es sub i = u then i :: loBucket es sub i u else loBucket es sub i u := by
  simp only [loBucket, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
    decide_eq_true_eq]
  split_ifs <;> simp

theorem ppChain_set_ge {next : List ℕ} {k v fuel p : ℕ} (hp : p ≤ k)
    (hdec : ∀ j < k, next.getD j 0 ≤ j) :
    ppChain (next.set k v) fuel p = ppChain next fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ fuel ih =>
    cases p with
    | zero => rfl
    | succ q =>
      have hqk : q < k := by omega
      simp only [ppChain]
      congr 1
      rw [getD_set_ne' (Nat.ne_of_gt hqk)]
      exact ih (Nat.le_trans (hdec q hqk) (Nat.le_of_lt hqk))

theorem ppChain_fuel_ge {next : List ℕ} {fuel₁ fuel₂ p : ℕ} (h1 : p ≤ fuel₁) (h2 : p ≤ fuel₂)
    (hdec : ∀ j < p, next.getD j 0 ≤ j) :
    ppChain next fuel₁ p = ppChain next fuel₂ p := by
  induction p using Nat.strong_induction_on generalizing fuel₁ fuel₂ with
  | _ p ih =>
    cases p with
    | zero =>
      cases fuel₁ <;> cases fuel₂ <;> rfl
    | succ q =>
      obtain ⟨f₁, rfl⟩ : ∃ f₁, fuel₁ = f₁ + 1 := ⟨fuel₁ - 1, by omega⟩
      obtain ⟨f₂, rfl⟩ : ∃ f₂, fuel₂ = f₂ + 1 := ⟨fuel₂ - 1, by omega⟩
      simp only [ppChain]
      congr 1
      have hnq : next.getD q 0 ≤ q := hdec q (Nat.lt_succ_self q)
      exact ih (next.getD q 0) (Nat.lt_succ_of_le hnq) (by omega) (by omega)
        (fun j hj => hdec j (by omega))

/-- Invariant maintained by `ppBucketRun es sub i` for `i ≤ sub.length`. -/
structure PPBucketInv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (i : ℕ)
    (st : PPBucketState) : Prop where
  head_len : st.head.length = n
  next_len : st.next.length = sub.length
  head_le : ∀ u < n, st.head.getD u 0 ≤ i
  next_dec : ∀ j < i, st.next.getD j 0 ≤ j
  next_zero_ge : ∀ j, i ≤ j → j < sub.length → st.next.getD j 0 = 0
  chain_eq : ∀ u < n, ppChain st.next i (st.head.getD u 0) = loBucket es sub i u
  active_nodup : st.active.Nodup
  active_lt : ∀ u ∈ st.active, u < n
  active_mem_iff : ∀ u < n, u ∈ st.active ↔ st.head.getD u 0 ≠ 0
  active_len_le : st.active.length ≤ i

theorem ppBucketRun_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    ∀ i ≤ sub.length, PPBucketInv es sub i (ppBucketRun es sub i) := by
  intro i hi
  induction i with
  | zero =>
    refine ⟨by simp [ppBucketRun], by simp [ppBucketRun], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u _; simp [ppBucketRun]
    · intro j hj; omega
    · intro j _ _; simp [ppBucketRun]
    · intro u _; simp [ppChain, loBucket]
    · simp [ppBucketRun]
    · intro u hu; simp [ppBucketRun] at hu
    · intro u _; simp [ppBucketRun]
    · simp [ppBucketRun]
  | succ i ih =>
    have hinv := ih (by omega)
    have hlt : i < sub.length := by omega
    rw [ppBucketRun_succ]
    set st := ppBucketRun es sub i
    set u₀ := subLo es sub i
    have hu₀ : u₀ < n := subLo_lt hsub hlt
    have hh₀ : st.head.getD u₀ 0 ≤ i := hinv.head_le u₀ hu₀
    have hu₀_len : u₀ < st.head.length := by rw [hinv.head_len]; exact hu₀
    have hi_len : i < st.next.length := by rw [hinv.next_len]; exact hlt
    refine ⟨by simp [ppBucketStep, hinv.head_len], by simp [ppBucketStep, hinv.next_len],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      simp only [ppBucketStep]
      by_cases heq : u₀ = u
      · subst heq; rw [getD_set_self' hu₀_len]
      · rw [getD_set_ne' heq]; exact Nat.le_succ_of_le (hinv.head_le u hu)
    · intro j hj
      simp only [ppBucketStep]
      by_cases hji : i = j
      · subst hji; rw [getD_set_self' hi_len]; exact hh₀
      · rw [getD_set_ne' hji]; exact hinv.next_dec j (by omega)
    · intro j hj1 hj2
      simp only [ppBucketStep]
      rw [getD_set_ne' (by omega : i ≠ j)]
      exact hinv.next_zero_ge j (by omega) hj2
    · intro u hu
      rw [loBucket_succ]
      simp only [ppBucketStep]
      by_cases heq : u₀ = u
      · subst heq
        rw [getD_set_self' hu₀_len]
        have hu₀_eq : subLo es sub i = u₀ := rfl
        rw [hu₀_eq]
        simp only [↓reduceIte, ppChain]
        congr 1
        rw [getD_set_self' hi_len, ppChain_set_ge hh₀ hinv.next_dec]
        exact hinv.chain_eq u₀ hu
      · have hne : subLo es sub i ≠ u := heq
        simp only [hne, ↓reduceIte]
        rw [getD_set_ne' heq, ppChain_set_ge (hinv.head_le u hu) hinv.next_dec,
          ppChain_fuel_ge (Nat.le_succ_of_le (hinv.head_le u hu)) (hinv.head_le u hu)
            (fun j hj => hinv.next_dec j (Nat.lt_of_lt_of_le hj (hinv.head_le u hu)))]
        exact hinv.chain_eq u hu
    · simp only [ppBucketStep]
      split_ifs with h0
      · have hnot : u₀ ∉ st.active := fun hmem => (hinv.active_mem_iff u₀ hu₀).1 hmem h0
        refine List.nodup_append.2 ⟨hinv.active_nodup, List.nodup_singleton u₀, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hnot ha
      · exact hinv.active_nodup
    · intro u hu
      simp only [ppBucketStep] at hu
      split_ifs at hu with h0
      · rcases List.mem_append.1 hu with hu | hu
        · exact hinv.active_lt u hu
        · simp only [List.mem_singleton] at hu; subst hu; exact hu₀
      · exact hinv.active_lt u hu
    · intro u hu
      simp only [ppBucketStep]
      by_cases heq : u₀ = u
      · subst heq
        rw [getD_set_self' hu₀_len]
        split_ifs with h0
        · simp [u₀]
        · simp [(hinv.active_mem_iff u₀ hu).2 h0]
      · rw [getD_set_ne' heq]
        split_ifs with h0
        · have hne : u ≠ subLo es sub i := fun h => heq h.symm
          simp [List.mem_append, hne, hinv.active_mem_iff u hu]
        · exact hinv.active_mem_iff u hu
    · simp only [ppBucketStep]
      split_ifs
      · simp; have := hinv.active_len_le; omega
      · have := hinv.active_len_le; omega

theorem loBucket_flatMap_perm {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    ((ppBucketRun es sub sub.length).active.flatMap (loBucket es sub sub.length)).Perm
      (List.range sub.length) := by
  have hinv := ppBucketRun_inv hsub sub.length le_rfl
  have hnodup_left : ((ppBucketRun es sub sub.length).active.flatMap
      (loBucket es sub sub.length)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun u _ => ?_, ?_⟩
    · simp only [loBucket, List.nodup_reverse]
      exact (List.nodup_range).filter _
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab k hka hkb
      have h1 : subLo es sub k = (ppBucketRun es sub sub.length).active[a] := by
        simp only [loBucket, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hka
        exact hka.2
      have h2 : subLo es sub k = (ppBucketRun es sub sub.length).active[b] := by
        simp only [loBucket, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hkb
        exact hkb.2
      have hne : (ppBucketRun es sub sub.length).active[a] ≠
          (ppBucketRun es sub sub.length).active[b] :=
        (List.pairwise_iff_getElem.1 hinv.active_nodup) a b ha hb hab
      exact hne (h1.symm.trans h2)
  refine (List.perm_ext_iff_of_nodup hnodup_left List.nodup_range).2 fun k => ?_
  simp only [List.mem_flatMap, loBucket, List.mem_reverse, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, _, hk, _⟩; exact hk
  · intro hk
    refine ⟨subLo es sub k, ?_, hk, rfl⟩
    have hu : subLo es sub k < n := subLo_lt hsub hk
    rw [hinv.active_mem_iff _ hu]
    intro hzero
    have hch := hinv.chain_eq (subLo es sub k) hu
    rw [hzero] at hch
    have hnil : ppChain (ppBucketRun es sub sub.length).next sub.length 0 = [] := by
      cases sub.length <;> rfl
    rw [hnil] at hch
    have hmem : k ∈ loBucket es sub sub.length (subLo es sub k) := by
      simp [loBucket, List.mem_range, hk]
    rw [← hch] at hmem
    simp at hmem

end Vizing
