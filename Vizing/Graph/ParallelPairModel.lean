module

public import Vizing.Graph.ParallelPairBucket

/-!
# Mathematical model of parallel-edge pairing for multigraphs

This file completes the functional model of `parallelPair` (Stage A of multigraph Euler
partitioning) built on top of `Vizing/Graph/ParallelPairBucket.lean`.

For each active vertex `u`, `ppScanVertexModel` scans its bucket `loBucket es sub sub.length u`
twice using a zeroed array `seen : List ℕ` of length `n`:
- Pass 1 (`ppPass1Run`) pairs parallel edges `(u, v)` into `(p1, p2)` whenever `seen[v] ≠ 0`, and
  otherwise records `k + 1` in `seen[v]`.
- Pass 2 (`ppPass2Run`) emits each remaining nonzero `seen[v] - 1` into `rem` and resets `seen[v]`
  to `0`, leaving `seen` all zero again.

The main theorem `parallelPairModel_spec` proves:
1. `(p1 ++ p2 ++ rem).Perm sub`,
2. `ParallelMatched es p1 p2`,
3. `edgeMultiplicity (subgraphEdges es rem) u v ≤ 1`,
4. `edgeMultiplicity (subgraphEdges es pᵢ) u v = edgeMultiplicity (subgraphEdges es sub) u v / 2`
   and `edgeMultiplicity (subgraphEdges es rem) u v = edgeMultiplicity (subgraphEdges es sub) u v % 2`.
-/

@[expose] public section

namespace Vizing

/-! ### Step A2: Scanning one bucket (Pass 1 and Pass 2) -/

/-- State during Pass 1 over a bucket of positions `k` with `subLo es sub k = u`. -/
structure PPPass1State where
  seen : List ℕ
  p1 : List ℕ
  p2 : List ℕ

/-- Process one edge position `k` during Pass 1. -/
def ppPass1Step {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (st : PPPass1State)
    (k : ℕ) : PPPass1State :=
  let v := subHi es sub k
  let s := st.seen.getD v 0
  if s = 0 then
    { seen := st.seen.set v (k + 1), p1 := st.p1, p2 := st.p2 }
  else
    { seen := st.seen.set v 0
      p1 := st.p1 ++ [sub.getD (s - 1) 0]
      p2 := st.p2 ++ [sub.getD k 0] }

/-- Run Pass 1 over a list of edge positions `bucket`. -/
def ppPass1Run {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : PPPass1State) (bucket : List ℕ) : PPPass1State :=
  bucket.foldl (ppPass1Step es sub) st

/-- State during Pass 2 over a bucket of positions `k`. -/
structure PPPass2State where
  seen : List ℕ
  rem : List ℕ

/-- Process one edge position `k` during Pass 2: if `seen[hi(k)]` is nonzero, emit its edge to
`rem` and clear `seen[hi(k)]` to `0`. -/
def ppPass2Step {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (st : PPPass2State)
    (k : ℕ) : PPPass2State :=
  let v := subHi es sub k
  let s := st.seen.getD v 0
  if s = 0 then st
  else { seen := st.seen.set v 0, rem := st.rem ++ [sub.getD (s - 1) 0] }

/-- Run Pass 2 over a list of edge positions `bucket`. -/
def ppPass2Run {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : PPPass2State) (bucket : List ℕ) : PPPass2State :=
  bucket.foldl (ppPass2Step es sub) st

/-- Collect the edge indices currently stored (as `q + 1`) in `seen`. -/
def seenEdges (sub seen : List ℕ) : List ℕ :=
  seen.filterMap fun s => if s = 0 then none else some (sub.getD (s - 1) 0)

theorem seenEdges_replicate_zero (sub : List ℕ) (n : ℕ) :
    seenEdges sub (List.replicate n 0) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seenEdges, List.replicate_succ, List.filterMap_cons, ↓reduceIte] at ih ⊢
    exact ih

theorem seenEdges_set_of_zero {sub seen : List ℕ} {v val : ℕ} (hv : v < seen.length)
    (h0 : seen.getD v 0 = 0) (hne : val ≠ 0) :
    (seenEdges sub (seen.set v val)).Perm (sub.getD (val - 1) 0 :: seenEdges sub seen) := by
  induction seen generalizing v with
  | nil => simp at hv
  | cons a rest ih =>
    cases v with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at h0
      subst h0
      simp [seenEdges, hne]
    | succ v =>
      have hv' : v < rest.length := by simp at hv; omega
      have h0' : rest.getD v 0 = 0 := by
        simpa [List.getD_eq_getElem?_getD] using h0
      have hih := ih hv' h0'
      simp only [List.set_cons_succ, seenEdges, List.filterMap_cons] at hih ⊢
      split_ifs
      · exact hih
      · exact (hih.cons _).trans (List.Perm.swap _ _ _)

theorem seenEdges_set_zero_of_ne {sub seen : List ℕ} {v : ℕ} (hv : v < seen.length)
    (hne : seen.getD v 0 ≠ 0) :
    (seenEdges sub seen).Perm (sub.getD (seen.getD v 0 - 1) 0 :: seenEdges sub (seen.set v 0)) := by
  induction seen generalizing v with
  | nil => simp at hv
  | cons a rest ih =>
    cases v with
    | zero =>
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some] at hne ⊢
      simp [seenEdges, hne]
    | succ v =>
      have hv' : v < rest.length := by simp at hv; omega
      have hne' : rest.getD v 0 ≠ 0 := by
        simpa [List.getD_eq_getElem?_getD] using hne
      have hih := ih hv' hne'
      simp only [List.set_cons_succ, seenEdges, List.filterMap_cons] at hih ⊢
      split_ifs
      · exact hih
      · exact (hih.cons _).trans (List.Perm.swap _ _ _)

/-- Invariant for Pass 1 on a bucket of positions `k` with `subLo es sub k = u`. -/
structure PPPass1Inv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (u : ℕ)
    (p1₀ p2₀ seen0_edges pref : List ℕ) (st : PPPass1State) : Prop where
  seen_len : st.seen.length = n
  seen_valid : ∀ v < n, st.seen.getD v 0 ≠ 0 →
    let q := st.seen.getD v 0 - 1
    q < sub.length ∧ subLo es sub q = u ∧ subHi es sub q = v ∧ q ∈ pref
  matched : ParallelMatched es st.p1 st.p2
  perm : (st.p1 ++ st.p2 ++ seenEdges sub st.seen).Perm
    (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun k => sub.getD k 0)

theorem ppPass1Step_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {u : ℕ} {p1₀ p2₀ seen0_edges pref : List ℕ}
    {st : PPPass1State} (hinv : PPPass1Inv es sub u p1₀ p2₀ seen0_edges pref st)
    {k : ℕ} (hk : k < sub.length) (hlo : subLo es sub k = u) :
    PPPass1Inv es sub u p1₀ p2₀ seen0_edges (pref ++ [k]) (ppPass1Step es sub st k) := by
  set v := subHi es sub k
  have hv : v < n := subHi_lt hsub hk
  have hv_len : v < st.seen.length := by rw [hinv.seen_len]; exact hv
  simp only [ppPass1Step]
  split_ifs with h0
  · refine ⟨by simp [hinv.seen_len], ?_, hinv.matched, ?_⟩
    · intro w hw hne
      by_cases hvw : v = w
      · subst hvw
        have hget : (st.seen.set v (k + 1)).getD v 0 = k + 1 := getD_set_self' hv_len
        dsimp only
        rw [hget, Nat.add_sub_cancel]
        exact ⟨hk, hlo, rfl, by simp⟩
      · have hget : (st.seen.set v (k + 1)).getD w 0 = st.seen.getD w 0 := getD_set_ne' hvw
        dsimp only
        rw [hget] at hne ⊢
        obtain ⟨hq1, hq2, hq3, hq4⟩ := hinv.seen_valid w hw hne
        exact ⟨hq1, hq2, hq3, List.mem_append_left _ hq4⟩
    · have hse := seenEdges_set_of_zero (sub := sub) hv_len h0 (Nat.add_one_ne_zero k)
      simp only [Nat.add_sub_cancel] at hse
      have h1 : (st.p1 ++ st.p2 ++ seenEdges sub (st.seen.set v (k + 1))).Perm
          (st.p1 ++ st.p2 ++ (sub.getD k 0 :: seenEdges sub st.seen)) :=
        List.Perm.append_left _ hse
      have h2 : (st.p1 ++ st.p2 ++ (sub.getD k 0 :: seenEdges sub st.seen)).Perm
          (sub.getD k 0 :: (st.p1 ++ st.p2 ++ seenEdges sub st.seen)) :=
        List.perm_middle
      have h3 : (sub.getD k 0 :: (st.p1 ++ st.p2 ++ seenEdges sub st.seen)).Perm
          (sub.getD k 0 :: (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0)) :=
        hinv.perm.cons _
      have h4 : (sub.getD k 0 :: (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0)).Perm
          ((p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0) ++ [sub.getD k 0]) :=
        (List.perm_append_singleton _ _).symm
      have h5 : (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0) ++ [sub.getD k 0] =
          p1₀ ++ p2₀ ++ seen0_edges ++ (pref ++ [k]).map fun j => sub.getD j 0 := by
        simp [List.append_assoc]
      exact h5 ▸ h1.trans (h2.trans (h3.trans h4))
  · obtain ⟨hq_lt, hq_lo, hq_hi, _⟩ := hinv.seen_valid v hv h0
    set q := st.seen.getD v 0 - 1
    have hsub_q : sub.getD q 0 < es.length := by
      rw [List.getD_eq_getElem _ _ hq_lt]; exact hsub _ (List.getElem_mem hq_lt)
    have hsub_k : sub.getD k 0 < es.length := by
      rw [List.getD_eq_getElem _ _ hk]; exact hsub _ (List.getElem_mem hk)
    have hpar : s((es[sub.getD q 0]).1, (es[sub.getD q 0]).2) =
        s((es[sub.getD k 0]).1, (es[sub.getD k 0]).2) := by
      rw [sym2_eq_iff_loEnd_hiEnd]
      have hlo_q : loEnd es[sub.getD q 0] = u := (subLo_eq_getD hq_lt hsub_q).symm.trans hq_lo
      have hlo_k : loEnd es[sub.getD k 0] = u := (subLo_eq_getD hk hsub_k).symm.trans hlo
      have hhi_q : hiEnd es[sub.getD q 0] = v := (subHi_eq_getD hq_lt hsub_q).symm.trans hq_hi
      have hhi_k : hiEnd es[sub.getD k 0] = v := (subHi_eq_getD hk hsub_k).symm
      exact ⟨hlo_q.trans hlo_k.symm, hhi_q.trans hhi_k.symm⟩
    refine ⟨by simp [hinv.seen_len], ?_,
      hinv.matched.append (ParallelMatched.singleton hsub_q hsub_k hpar), ?_⟩
    · intro w hw hne
      by_cases hvw : v = w
      · subst hvw
        exact absurd (getD_set_self' hv_len) hne
      · have hget : (st.seen.set v 0).getD w 0 = st.seen.getD w 0 := getD_set_ne' hvw
        dsimp only
        rw [hget] at hne ⊢
        obtain ⟨h1, h2, h3, h4⟩ := hinv.seen_valid w hw hne
        exact ⟨h1, h2, h3, List.mem_append_left _ h4⟩
    · have hse := seenEdges_set_zero_of_ne (sub := sub) hv_len h0
      have hp1 : (st.p1 ++ [sub.getD q 0] ++ (st.p2 ++ [sub.getD k 0]) ++
          seenEdges sub (st.seen.set v 0)).Perm
          (sub.getD q 0 :: sub.getD k 0 :: (st.p1 ++ st.p2 ++ seenEdges sub (st.seen.set v 0))) := by
        simp only [List.append_assoc]
        have ha : (st.p1 ++ (sub.getD q 0 :: (st.p2 ++ (sub.getD k 0 ::
            seenEdges sub (st.seen.set v 0))))).Perm
            (sub.getD q 0 :: (st.p1 ++ (st.p2 ++ (sub.getD k 0 ::
            seenEdges sub (st.seen.set v 0))))) := List.perm_middle
        refine ha.trans (List.Perm.cons _ ?_)
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_middle
      have hp2 : (st.p1 ++ st.p2 ++ (sub.getD q 0 :: seenEdges sub (st.seen.set v 0))).Perm
          (sub.getD q 0 :: (st.p1 ++ st.p2 ++ seenEdges sub (st.seen.set v 0))) :=
        List.perm_middle
      have h1 : (st.p1 ++ [sub.getD q 0] ++ (st.p2 ++ [sub.getD k 0]) ++
          seenEdges sub (st.seen.set v 0)).Perm
          (sub.getD k 0 :: (st.p1 ++ st.p2 ++ (sub.getD q 0 :: seenEdges sub (st.seen.set v 0)))) :=
        hp1.trans ((List.Perm.swap _ _ _).trans (hp2.symm.cons _))
      have h2 : (sub.getD k 0 :: (st.p1 ++ st.p2 ++ (sub.getD q 0 ::
          seenEdges sub (st.seen.set v 0)))).Perm
          (sub.getD k 0 :: (st.p1 ++ st.p2 ++ seenEdges sub st.seen)) :=
        (List.Perm.append_left _ hse.symm).cons _
      have h3 : (sub.getD k 0 :: (st.p1 ++ st.p2 ++ seenEdges sub st.seen)).Perm
          (sub.getD k 0 :: (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0)) :=
        hinv.perm.cons _
      have h4 : (sub.getD k 0 :: (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0)).Perm
          ((p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0) ++ [sub.getD k 0]) :=
        (List.perm_append_singleton _ _).symm
      have h5 : (p1₀ ++ p2₀ ++ seen0_edges ++ pref.map fun j => sub.getD j 0) ++ [sub.getD k 0] =
          p1₀ ++ p2₀ ++ seen0_edges ++ (pref ++ [k]).map fun j => sub.getD j 0 := by
        simp [List.append_assoc]
      exact h5 ▸ h1.trans (h2.trans (h3.trans h4))

theorem ppPass1Run_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {u : ℕ} {p1₀ p2₀ : List ℕ}
    (hm₀ : ParallelMatched es p1₀ p2₀) {bucket : List ℕ}
    (hbucket : ∀ k ∈ bucket, k < sub.length ∧ subLo es sub k = u) :
    PPPass1Inv es sub u p1₀ p2₀ [] bucket
      (ppPass1Run es sub ⟨List.replicate n 0, p1₀, p2₀⟩ bucket) := by
  suffices h : ∀ pref rest,
      (∀ k ∈ rest, k < sub.length ∧ subLo es sub k = u) →
      ∀ st, PPPass1Inv es sub u p1₀ p2₀ [] pref st →
        PPPass1Inv es sub u p1₀ p2₀ [] (pref ++ rest) (ppPass1Run es sub st rest) by
    have hinit : PPPass1Inv es sub u p1₀ p2₀ [] [] ⟨List.replicate n 0, p1₀, p2₀⟩ := by
      refine ⟨by simp, ?_, hm₀, ?_⟩
      · intro v _ hne; simp at hne
      · simp [seenEdges_replicate_zero]
    simpa using h [] bucket hbucket ⟨List.replicate n 0, p1₀, p2₀⟩ hinit
  intro pref rest hrest
  induction rest generalizing pref with
  | nil => intro st hst; simpa [ppPass1Run] using hst
  | cons k rest ih =>
    intro st hst
    obtain ⟨hk, hlo⟩ := hrest k (List.mem_cons_self ..)
    have hstep := ppPass1Step_inv hsub hst hk hlo
    have hrest' : ∀ j ∈ rest, j < sub.length ∧ subLo es sub j = u :=
      fun j hj => hrest j (List.mem_cons_of_mem _ hj)
    have := ih (pref ++ [k]) hrest' (ppPass1Step es sub st k) hstep
    simpa [ppPass1Run, List.append_assoc] using this

/-- Pass 2 invariant parameterized by `u : Fin n`. -/
structure PPPass2Inv {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (u : Fin n)
    (seen₀ rem₀ pref : List ℕ) (st : PPPass2State) : Prop where
  seen_len : st.seen.length = n
  seen_valid : ∀ v < n, st.seen.getD v 0 ≠ 0 →
    let q := st.seen.getD v 0 - 1
    q < sub.length ∧ subLo es sub q = u.val ∧ subHi es sub q = v
  seen_zero_of_zero : ∀ v < n, seen₀.getD v 0 = 0 → st.seen.getD v 0 = 0
  cleared : ∀ k ∈ pref, st.seen.getD (subHi es sub k) 0 = 0
  perm : (st.rem ++ seenEdges sub st.seen).Perm (rem₀ ++ seenEdges sub seen₀)
  emult : ∀ x y : Fin n,
    edgeMultiplicity (subgraphEdges es st.rem) x y =
      edgeMultiplicity (subgraphEdges es rem₀) x y +
        if (loEnd (x, y) = u.val ∧ seen₀.getD (hiEnd (x, y)) 0 ≠ 0 ∧
            st.seen.getD (hiEnd (x, y)) 0 = 0) then 1 else 0

theorem ppPass2Step_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length)
    {u : Fin n} {seen₀ rem₀ pref : List ℕ} {st : PPPass2State}
    (hinv : PPPass2Inv es sub u seen₀ rem₀ pref st)
    {k : ℕ} (hk : k < sub.length) :
    PPPass2Inv es sub u seen₀ rem₀ (pref ++ [k]) (ppPass2Step es sub st k) := by
  set v := subHi es sub k
  have hv : v < n := subHi_lt hsub hk
  have hv_len : v < st.seen.length := by rw [hinv.seen_len]; exact hv
  simp only [ppPass2Step]
  split_ifs with h0
  · refine ⟨hinv.seen_len, hinv.seen_valid, hinv.seen_zero_of_zero, ?_, hinv.perm, hinv.emult⟩
    intro j hj
    rcases List.mem_append.1 hj with hj | hj
    · exact hinv.cleared j hj
    · simp only [List.mem_singleton] at hj; subst hj; exact h0
  · obtain ⟨hq_lt, hq_lo, hq_hi⟩ := hinv.seen_valid v hv h0
    set q := st.seen.getD v 0 - 1
    have hsub_q : sub.getD q 0 < es.length := by
      rw [List.getD_eq_getElem _ _ hq_lt]; exact hsub _ (List.getElem_mem hq_lt)
    have hseen0_ne : seen₀.getD v 0 ≠ 0 := fun hz => h0 (hinv.seen_zero_of_zero v hv hz)
    refine ⟨by simp [hinv.seen_len], ?_, ?_, ?_, ?_, ?_⟩
    · intro w hw hne
      by_cases hvw : v = w
      · subst hvw; exact absurd (getD_set_self' hv_len) hne
      · have hget : (st.seen.set v 0).getD w 0 = st.seen.getD w 0 := getD_set_ne' hvw
        dsimp only
        rw [hget] at hne ⊢
        exact hinv.seen_valid w hw hne
    · intro w hw hz
      by_cases hvw : v = w
      · subst hvw; exact getD_set_self' hv_len
      · rw [getD_set_ne' hvw]; exact hinv.seen_zero_of_zero w hw hz
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · by_cases hvw : v = subHi es sub j
        · rw [← hvw]; exact getD_set_self' hv_len
        · rw [getD_set_ne' hvw]; exact hinv.cleared j hj
      · simp only [List.mem_singleton] at hj; subst hj
        exact getD_set_self' hv_len
    · have hse := seenEdges_set_zero_of_ne (sub := sub) hv_len h0
      have h1 : st.rem ++ [sub.getD q 0] ++ seenEdges sub (st.seen.set v 0) =
          st.rem ++ (sub.getD q 0 :: seenEdges sub (st.seen.set v 0)) := by
        simp [List.append_assoc]
      rw [h1]
      exact (List.Perm.append_left _ hse.symm).trans hinv.perm
    · intro x y
      rw [subgraphEdges_append, edgeMultiplicity_append, hinv.emult x y]
      have hsingle : edgeMultiplicity (subgraphEdges es [sub.getD q 0]) x y =
          if loEnd (x, y) = u.val ∧ hiEnd (x, y) = v then 1 else 0 := by
        rw [subgraphEdges_cons_of_lt hsub_q, subgraphEdges_nil, edgeMultiplicity_cons,
          edgeMultiplicity_nil, Nat.add_zero]
        have hlo_q : loEnd es[sub.getD q 0] = u.val := (subLo_eq_getD hq_lt hsub_q).symm.trans hq_lo
        have hhi_q : hiEnd es[sub.getD q 0] = v := (subHi_eq_getD hq_lt hsub_q).symm.trans hq_hi
        have hiff : s(es[sub.getD q 0].1, es[sub.getD q 0].2) = s(x, y) ↔
            loEnd (x, y) = u.val ∧ hiEnd (x, y) = v := by
          have := sym2_eq_iff_loEnd_hiEnd es[sub.getD q 0] (x, y)
          rw [hlo_q, hhi_q] at this
          exact this.trans ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
        by_cases hc : loEnd (x, y) = u.val ∧ hiEnd (x, y) = v
        · have hc' := hiff.2 hc
          simp only [hc', hc.1, hc.2, and_self, ↓reduceIte]
        · have hc' := mt hiff.1 hc
          rw [ite_eq_right fun h => absurd h hc', ite_eq_right fun h => absurd h hc]
      rw [hsingle]
      by_cases hxy : v = hiEnd (x, y)
      · rw [← hxy, getD_set_self' hv_len]
        have h0' : st.seen.getD v 0 ≠ 0 := h0
        by_cases hlo : loEnd (x, y) = u.val
        · have ha : (if loEnd (x, y) = u.val ∧ seen₀.getD v 0 ≠ 0 ∧ st.seen.getD v 0 = 0 then 1 else 0) = 0 :=
            ite_eq_right fun h => absurd h.2.2 h0'
          have hb : (if loEnd (x, y) = u.val ∧ v = v then 1 else 0) = 1 := by simp [hlo]
          have hc : (if loEnd (x, y) = u.val ∧ seen₀.getD v 0 ≠ 0 ∧ (0 : ℕ) = 0 then 1 else 0) = 1 :=
            ite_eq_left_iff.2 fun h => absurd ⟨hlo, hseen0_ne, rfl⟩ h
          rw [ha, hb, hc, Nat.add_zero]
        · simp only [hlo, false_and, ↓reduceIte, Nat.add_zero]
      · rw [getD_set_ne' hxy]
        have hxy' : hiEnd (x, y) ≠ v := Ne.symm hxy
        simp [hxy']

theorem ppPass2Run_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length)
    {u : Fin n} {seen₀ rem₀ bucket : List ℕ}
    (hseen_len : seen₀.length = n)
    (hseen_valid : ∀ v < n, seen₀.getD v 0 ≠ 0 →
      let q := seen₀.getD v 0 - 1
      q < sub.length ∧ subLo es sub q = u.val ∧ subHi es sub q = v ∧ q ∈ bucket)
    (hbucket : ∀ k ∈ bucket, k < sub.length) :
    let st := ppPass2Run es sub ⟨seen₀, rem₀⟩ bucket
    st.seen = List.replicate n 0 ∧
    st.rem.Perm (rem₀ ++ seenEdges sub seen₀) ∧
    ∀ x y : Fin n,
      edgeMultiplicity (subgraphEdges es st.rem) x y =
        edgeMultiplicity (subgraphEdges es rem₀) x y +
          if loEnd (x, y) = u.val ∧ seen₀.getD (hiEnd (x, y)) 0 ≠ 0 then 1 else 0 := by
  have hmain : ∀ pref rest,
      (∀ k ∈ rest, k < sub.length) →
      ∀ st, PPPass2Inv es sub u seen₀ rem₀ pref st →
        PPPass2Inv es sub u seen₀ rem₀ (pref ++ rest) (ppPass2Run es sub st rest) := by
    intro pref rest hrest
    induction rest generalizing pref with
    | nil => intro st hst; simpa [ppPass2Run] using hst
    | cons k rest ih =>
      intro st hst
      have hk : k < sub.length := hrest k (List.mem_cons_self ..)
      have hstep := ppPass2Step_inv hsub hst hk
      have hrest' : ∀ j ∈ rest, j < sub.length := fun j hj => hrest j (List.mem_cons_of_mem _ hj)
      have := ih (pref ++ [k]) hrest' (ppPass2Step es sub st k) hstep
      simpa [ppPass2Run, List.append_assoc] using this
  have hinit : PPPass2Inv es sub u seen₀ rem₀ [] ⟨seen₀, rem₀⟩ := by
    refine ⟨hseen_len, fun v hv hne => ?_, fun _ _ h => h, by simp, List.Perm.refl _, ?_⟩
    · obtain ⟨h1, h2, h3, _⟩ := hseen_valid v hv hne
      exact ⟨h1, h2, h3⟩
    · intro x y; simp
  have hfin := hmain [] bucket hbucket ⟨seen₀, rem₀⟩ hinit
  simp only [List.nil_append] at hfin
  set st := ppPass2Run es sub ⟨seen₀, rem₀⟩ bucket
  have hall_zero : ∀ v < n, st.seen.getD v 0 = 0 := by
    intro v hv
    by_contra hne
    have h0ne : seen₀.getD v 0 ≠ 0 := fun hz => hne (hfin.seen_zero_of_zero v hv hz)
    obtain ⟨_, _, hq_hi, hq_mem⟩ := hseen_valid v hv h0ne
    have hcl := hfin.cleared (seen₀.getD v 0 - 1) hq_mem
    rw [hq_hi] at hcl
    exact hne hcl
  have hrep : st.seen = List.replicate n 0 := by
    refine List.ext_getElem (by simp [hfin.seen_len]) fun v hv _ => ?_
    rw [List.getElem_replicate]
    have hv' : v < n := by rw [hfin.seen_len] at hv; exact hv
    have := hall_zero v hv'
    rwa [List.getD_eq_getElem _ _ hv] at this
  refine ⟨hrep, ?_, ?_⟩
  · have hperm := hfin.perm
    rw [hrep, seenEdges_replicate_zero, List.append_nil] at hperm
    exact hperm
  · intro x y
    have hem := hfin.emult x y
    have hz : st.seen.getD (hiEnd (x, y)) 0 = 0 := hall_zero (hiEnd (x, y)) (hiEnd_lt (x, y))
    rw [hz] at hem
    simpa only [and_true] using hem

/-! ### Complete Stage A model (`parallelPairModel`) -/

/-- Output of parallel-edge pairing: matched halves `p1, p2` and simple remainder `rem`. -/
structure PPResult where
  p1 : List ℕ
  p2 : List ℕ
  rem : List ℕ

/-- Process one active vertex `u` with its bucket `loBucket es sub sub.length u`. -/
def ppScanVertexModel {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (res : PPResult)
    (u : ℕ) : PPResult :=
  let bucket := loBucket es sub sub.length u
  let st1 := ppPass1Run es sub ⟨List.replicate n 0, res.p1, res.p2⟩ bucket
  let st2 := ppPass2Run es sub ⟨st1.seen, res.rem⟩ bucket
  { p1 := st1.p1, p2 := st1.p2, rem := st2.rem }

/-- Full parallel-edge pairing model on `(es, sub)`. -/
def parallelPairModel {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : PPResult :=
  let bst := ppBucketRun es sub sub.length
  bst.active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩

/-- Specification of `parallelPairModel`:
1. `p1 ++ p2 ++ rem` is a permutation of `sub`.
2. `p1` and `p2` are parallel-matched (hence `p1.length = p2.length` and equal degrees).
3. Every pair `(u, v)` has multiplicity at most `1` in `rem`.
4. Exact halving of multiplicities: `μ_{p1}(u, v) = μ_{p2}(u, v) = μ(u, v) / 2` and
   `μ_{rem}(u, v) = μ(u, v) % 2`.

Departure from the paper: Appendix A claims that an Euler partition halves the maximum multiplicity
of a multigraph to `⌈μ/2⌉`, which fails for a plain Euler tour (for example on a doubled 4-cycle).
This pre-pass splits parallel edges evenly before Stage B runs the Euler partition on the remaining
simple graph, restoring `μ(Gᵢ) ≤ ⌈μ/2⌉`. See `corrections/paper.md`, "The Euler partition of a
multigraph". -/
theorem parallelPairModel_spec {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    let res := parallelPairModel es sub
    (res.p1 ++ res.p2 ++ res.rem).Perm sub ∧
    ParallelMatched es res.p1 res.p2 ∧
    (∀ u v : Fin n, edgeMultiplicity (subgraphEdges es res.rem) u v ≤ 1) ∧
    (∀ u v : Fin n,
      edgeMultiplicity (subgraphEdges es res.p1) u v =
        edgeMultiplicity (subgraphEdges es sub) u v / 2 ∧
      edgeMultiplicity (subgraphEdges es res.p2) u v =
        edgeMultiplicity (subgraphEdges es sub) u v / 2 ∧
      edgeMultiplicity (subgraphEdges es res.rem) u v =
        edgeMultiplicity (subgraphEdges es sub) u v % 2) := by
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  set active := (ppBucketRun es sub sub.length).active
  have hloop : ∀ pref rest : List ℕ,
      pref.Nodup → rest.Nodup → (∀ u ∈ pref, u ∉ rest) →
      (∀ u ∈ rest, u < n) →
      ∀ res : PPResult,
        ParallelMatched es res.p1 res.p2 →
        (res.p1 ++ res.p2 ++ res.rem).Perm
          ((pref.flatMap (loBucket es sub sub.length)).map fun k => sub.getD k 0) →
        (∀ x y : Fin n, edgeMultiplicity (subgraphEdges es res.rem) x y ≤
          if loEnd (x, y) ∈ pref then 1 else 0) →
        let res' := rest.foldl (ppScanVertexModel es sub) res
        ParallelMatched es res'.p1 res'.p2 ∧
        (res'.p1 ++ res'.p2 ++ res'.rem).Perm
          (((pref ++ rest).flatMap (loBucket es sub sub.length)).map fun k => sub.getD k 0) ∧
        (∀ x y : Fin n, edgeMultiplicity (subgraphEdges es res'.rem) x y ≤
          if loEnd (x, y) ∈ pref ++ rest then 1 else 0) := by
    intro pref rest
    induction rest generalizing pref with
    | nil =>
      intro _ _ _ _ res hm hp he
      refine ⟨hm, ?_, ?_⟩
      · simpa only [List.foldl_nil, List.append_nil] using hp
      · simpa only [List.foldl_nil, List.append_nil] using he
    | cons u rest ih =>
      intro hpn hrn hdisj hlt res hm hp he
      have hu : u < n := hlt u (List.mem_cons_self ..)
      have hunot : u ∉ pref := fun h => hdisj u h (List.mem_cons_self ..)
      have hbucket : ∀ k ∈ loBucket es sub sub.length u, k < sub.length ∧ subLo es sub k = u := by
        intro k hk
        simp only [loBucket, List.mem_reverse, List.mem_filter, List.mem_range,
          decide_eq_true_eq] at hk
        exact hk
      have hp1 := ppPass1Run_inv hsub hm hbucket
      set st1 := ppPass1Run es sub ⟨List.replicate n 0, res.p1, res.p2⟩ (loBucket es sub sub.length u)
      have hp2 := ppPass2Run_inv (u := ⟨u, hu⟩) (rem₀ := res.rem) hsub hp1.seen_len
        hp1.seen_valid (fun k hk => (hbucket k hk).1)
      set st2 := ppPass2Run es sub ⟨st1.seen, res.rem⟩ (loBucket es sub sub.length u)
      have hperm' : (st1.p1 ++ st1.p2 ++ st2.rem).Perm
          (((pref ++ [u]).flatMap (loBucket es sub sub.length)).map fun k => sub.getD k 0) := by
        have h1 : (st1.p1 ++ st1.p2 ++ st2.rem).Perm
            (st1.p1 ++ st1.p2 ++ (res.rem ++ seenEdges sub st1.seen)) :=
          List.Perm.append_left _ hp2.2.1
        have h2 : (st1.p1 ++ st1.p2 ++ (res.rem ++ seenEdges sub st1.seen)).Perm
            (res.rem ++ (st1.p1 ++ st1.p2 ++ seenEdges sub st1.seen)) := by
          have ha : (st1.p1 ++ st1.p2 ++ (res.rem ++ seenEdges sub st1.seen)) =
              (st1.p1 ++ st1.p2 ++ res.rem) ++ seenEdges sub st1.seen := by
            simp [List.append_assoc]
          have hb : (st1.p1 ++ st1.p2 ++ res.rem).Perm (res.rem ++ (st1.p1 ++ st1.p2)) :=
            List.perm_append_comm
          have hc : (res.rem ++ (st1.p1 ++ st1.p2)) ++ seenEdges sub st1.seen =
              res.rem ++ (st1.p1 ++ st1.p2 ++ seenEdges sub st1.seen) := by
            simp [List.append_assoc]
          rw [ha, ← hc]
          exact hb.append_right _
        have h3 : (res.rem ++ (st1.p1 ++ st1.p2 ++ seenEdges sub st1.seen)).Perm
            (res.rem ++ (res.p1 ++ res.p2 ++ [] ++
              (loBucket es sub sub.length u).map fun k => sub.getD k 0)) :=
          List.Perm.append_left _ hp1.perm
        have h4 : (res.rem ++ (res.p1 ++ res.p2 ++ [] ++
            (loBucket es sub sub.length u).map fun k => sub.getD k 0)).Perm
            ((res.p1 ++ res.p2 ++ res.rem) ++
              (loBucket es sub sub.length u).map fun k => sub.getD k 0) := by
          simp only [List.append_nil]
          have : (res.rem ++ (res.p1 ++ res.p2)).Perm (res.p1 ++ res.p2 ++ res.rem) :=
            List.perm_append_comm
          have h := this.append_right ((loBucket es sub sub.length u).map fun k => sub.getD k 0)
          simpa [List.append_assoc] using h
        have h5 : ((res.p1 ++ res.p2 ++ res.rem) ++
            (loBucket es sub sub.length u).map fun k => sub.getD k 0).Perm
            (((pref ++ [u]).flatMap (loBucket es sub sub.length)).map fun k => sub.getD k 0) := by
          simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
            List.map_append]
          exact hp.append_right _
        exact h1.trans (h2.trans (h3.trans (h4.trans h5)))
      have hem' : ∀ x y : Fin n,
          edgeMultiplicity (subgraphEdges es st2.rem) x y ≤
            if loEnd (x, y) ∈ pref ++ [u] then 1 else 0 := by
        intro x y
        rw [hp2.2.2 x y]
        have hprev := he x y
        by_cases hlo : loEnd (x, y) = u
        · have hnotp : loEnd (x, y) ∉ pref := hlo ▸ hunot
          simp only [hnotp, ↓reduceIte, Nat.le_zero] at hprev
          rw [hprev, Nat.zero_add]
          simp only [hlo, List.mem_append, List.mem_singleton, or_true, ↓reduceIte]
          split_ifs <;> omega
        · simp only [hlo, false_and, ↓reduceIte, Nat.add_zero, List.mem_append,
            List.mem_singleton, or_false]
          exact hprev
      have hrn' := List.nodup_cons.1 hrn
      have hpn' : (pref ++ [u]).Nodup := by
        refine List.nodup_append.2 ⟨hpn, List.nodup_singleton u, ?_⟩
        intro a ha b hb hab
        simp only [List.mem_singleton] at hb
        subst hb; subst hab
        exact hunot ha
      have hdisj' : ∀ w ∈ pref ++ [u], w ∉ rest := by
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact fun hmem => hdisj w hw (List.mem_cons_of_mem _ hmem)
        · simp only [List.mem_singleton] at hw; subst hw; exact hrn'.1
      have hlt' : ∀ w ∈ rest, w < n := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
      have := ih (pref ++ [u]) hpn' hrn'.2 hdisj' hlt' ⟨st1.p1, st1.p2, st2.rem⟩ hp1.matched hperm' hem'
      simpa only [List.foldl_cons, ppScanVertexModel, List.append_assoc, List.singleton_append] using this
  have hmain := hloop [] active List.nodup_nil hbinv.active_nodup (by simp) hbinv.active_lt
    ⟨[], [], []⟩ (ParallelMatched.nil es) (by simp) (by intro x y; simp [edgeMultiplicity])
  obtain ⟨hmatch, hperm_flat, hrem_le⟩ := hmain
  have hmap_range : ((List.range sub.length).map fun k => sub.getD k 0) = sub := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ hk
  have hdef : parallelPairModel es sub =
      active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩ := rfl
  rw [hdef]
  have hperm : ((active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).p1 ++
      (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).p2 ++
      (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).rem).Perm sub := by
    rw [List.nil_append] at hperm_flat
    have h1 := hperm_flat.trans ((loBucket_flatMap_perm hsub).map fun k => sub.getD k 0)
    rwa [hmap_range] at h1
  have hrem1 : ∀ u v : Fin n,
      edgeMultiplicity (subgraphEdges es (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).rem) u v ≤ 1 := by
    intro u v
    have := hrem_le u v
    split_ifs at this <;> omega
  refine ⟨hperm, hmatch, hrem1, fun u v => ?_⟩
  have heq12 := hmatch.edgeMultiplicity_eq u v
  have htot : edgeMultiplicity (subgraphEdges es (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).p1) u v +
      edgeMultiplicity (subgraphEdges es (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).p2) u v +
      edgeMultiplicity (subgraphEdges es (active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩).rem) u v =
      edgeMultiplicity (subgraphEdges es sub) u v := by
    rw [← edgeMultiplicity_append, ← edgeMultiplicity_append,
      ← subgraphEdges_append, ← subgraphEdges_append,
      edgeMultiplicity_perm (subgraphEdges_perm es hperm)]
  have hr1 := hrem1 u v
  omega

end Vizing
