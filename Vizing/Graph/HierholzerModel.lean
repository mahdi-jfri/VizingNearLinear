module

public import Vizing.Graph.WalkSplitModel

/-!
# Iterative Hierholzer algorithm (mathematical model)

This file formalizes the iterative Hierholzer algorithm on an even-degree loopless graph
`E : List (ℕ × ℕ)` on vertices `0 .. N - 1` represented in forward-star arrays `(head, next)`:
- `HierState`, `hierStep`, `hierRun`, matching the WordRAM procedure `hierholzerTour`.
- `hierMeasure` and `hierStep_measure`: termination in at most `1 + 2 * remChainSum` steps.
- `BetweenToursInv` and `HierInv`: the 3-line Hierholzer invariant (stack walk, output walk,
  even-degree parity forcing `top = outEnd` on pop, and `out_done` ensuring all vertices of
  completed tours have `head[v] = 0`).
- `hierRun_tour_spec`: proves each tour produces a closed walk `EdgeWalk E s₀ s₀ out`, leaves
  `head[s₀] = 0`, is vertex-disjoint from all earlier tours, and preserves `BetweenToursInv`.
-/

@[expose] public section

namespace Vizing

/-! ### Iterative Hierholzer state and transition -/

/-- State of iterative Hierholzer on an even-degree graph `E` on vertices `0 .. N - 1`.
- `head`: length `N`, advancing 1-based cursor into `next` for each vertex
- `used`: length `E.length`, `0` if edge unused, `1` if used
- `stack`: list of `(v, inEdge)` pairs (head is top of stack; `inEdge = 0` at bottom, `e + 1` above)
- `out`: list of edge indices emitted so far (in emission order). -/
structure HierState where
  head : List ℕ
  used : List ℕ
  stack : List (ℕ × ℕ)
  out : List ℕ

/-- One step of iterative Hierholzer (matching the body of the `while` loop in `hierholzerTour`). -/
def hierStep (E : List (ℕ × ℕ)) (next : List ℕ) (st : HierState) : HierState :=
  match st.stack with
  | [] => st
  | (u, inE) :: rest =>
    let p := st.head.getD u 0
    if p = 0 then
      { head := st.head
        used := st.used
        stack := rest
        out := if inE = 0 then st.out else st.out ++ [inE - 1] }
    else
      let h := p - 1
      let nxt := next.getD h 0
      let head' := st.head.set u nxt
      let e := h / 2
      if st.used.getD e 0 ≠ 0 then
        { head := head', used := st.used, stack := (u, inE) :: rest, out := st.out }
      else
        let ep := E.getD e (0, 0)
        let w := if h % 2 = 0 then ep.2 else ep.1
        { head := head'
          used := st.used.set e 1
          stack := (w, e + 1) :: (u, inE) :: rest
          out := st.out }

/-- Run `hierStep` with fuel `fuel` until `stack` is empty. -/
def hierRun (E : List (ℕ × ℕ)) (next : List ℕ) : ℕ → HierState → HierState
  | 0, st => st
  | fuel + 1, st =>
    if st.stack.isEmpty then st
    else hierRun E next fuel (hierStep E next st)

/-- Total remaining linked-list length across all vertices `0 .. N - 1`. -/
def remChainSum (N M : ℕ) (head next : List ℕ) : ℕ :=
  ((List.range N).map fun v => (ppChain next (2 * M) (head.getD v 0)).length).sum

/-- Termination measure for `hierStep`: `stack.length + 2 * remChainSum`. -/
def hierMeasure (N M : ℕ) (next : List ℕ) (st : HierState) : ℕ :=
  st.stack.length + 2 * remChainSum N M st.head next

theorem remChainSum_set {N M : ℕ} {head next : List ℕ} {u val : ℕ}
    (hu : u < N) (hlen : head.length = N) :
    remChainSum N M (head.set u val) next + (ppChain next (2 * M) (head.getD u 0)).length =
      remChainSum N M head next + (ppChain next (2 * M) val).length := by
  have hsum : ∀ l : List ℕ, l.Nodup → u ∈ l →
      (l.map fun v => (ppChain next (2 * M) ((head.set u val).getD v 0)).length).sum +
        (ppChain next (2 * M) (head.getD u 0)).length =
      (l.map fun v => (ppChain next (2 * M) (head.getD v 0)).length).sum +
        (ppChain next (2 * M) val).length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro hnd hmem
      obtain ⟨hanot, hlnd⟩ := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 hmem with h | hmem'
      · subst h
        have hrest : l.map (fun v => (ppChain next (2 * M) ((head.set u val).getD v 0)).length) =
            l.map (fun v => (ppChain next (2 * M) (head.getD v 0)).length) := by
          refine List.map_congr_left fun v hv => ?_
          have hne : u ≠ v := fun h => hanot (h ▸ hv)
          rw [getD_set_ne' hne]
        rw [hrest, getD_set_self' (by omega)]
        omega
      · have hne : u ≠ a := fun h => hanot (h ▸ hmem')
        rw [getD_set_ne' hne]
        have := ih hlnd hmem'
        omega
  exact hsum (List.range N) List.nodup_range (List.mem_range.2 hu)

theorem ppChain_succ_eq {next : List ℕ} {M h : ℕ} (hM : h + 1 ≤ 2 * M)
    (hdec : ∀ j < 2 * M, next.getD j 0 ≤ j) :
    ppChain next (2 * M) (h + 1) = h :: ppChain next (2 * M) (next.getD h 0) := by
  obtain ⟨f, hf⟩ : ∃ f, 2 * M = f + 1 := ⟨2 * M - 1, by omega⟩
  rw [hf]
  simp only [ppChain]
  congr 1
  have hnh : next.getD h 0 ≤ h := hdec h (by omega)
  exact ppChain_fuel_ge (by omega) (by omega) (fun j hj => hdec j (by omega))

/-! ### Graph structure and Hierholzer invariant -/

/-- Valid even-degree graph encoded in forward-star arrays `(head₀, next)`. -/
structure EvenGraph (N : ℕ) (E : List (ℕ × ℕ)) (next : List ℕ) : Prop where
  loopless : ∀ p ∈ E, p.1 ≠ p.2
  ends_lt : ∀ p ∈ E, p.1 < N ∧ p.2 < N
  even_deg : ∀ v < N, Even (natDegree E v)
  next_dec : ∀ j < 2 * E.length, next.getD j 0 ≤ j

/-- Extract the edge indices currently on the stack (bottom-to-top order). -/
def stackEdges (stack : List (ℕ × ℕ)) : List ℕ :=
  (stack.filterMap fun p => if p.2 = 0 then none else some (p.2 - 1)).reverse

/-- Stack validity: `stack` is a non-empty list `[(v_k, e_k+1), ..., (v_1, e_1+1), (s₀, 0)]`
whose edges form `EdgeWalk E s₀ v_k (stackEdges stack)` with all vertices `< N`. -/
def StackValid (N : ℕ) (E : List (ℕ × ℕ)) (s₀ : ℕ) : List (ℕ × ℕ) → Prop
  | [] => False
  | [(u, inE)] => u = s₀ ∧ inE = 0 ∧ s₀ < N
  | (u, inE) :: (w, inW) :: rest =>
    u < N ∧ inE ≠ 0 ∧
      (∃ hlt : inE - 1 < E.length,
        (E[inE - 1].1 = w ∧ E[inE - 1].2 = u) ∨ (E[inE - 1].1 = u ∧ E[inE - 1].2 = w)) ∧
      StackValid N E s₀ ((w, inW) :: rest)

theorem StackValid.top_lt {N : ℕ} {E : List (ℕ × ℕ)} {s₀ u inE : ℕ} {rest : List (ℕ × ℕ)}
    (hs : StackValid N E s₀ ((u, inE) :: rest)) : u < N := by
  cases rest with
  | nil => exact hs.1 ▸ hs.2.2
  | cons _ _ => exact hs.1

theorem StackValid.walk {N : ℕ} {E : List (ℕ × ℕ)} {s₀ u inE : ℕ} {rest : List (ℕ × ℕ)}
    (hs : StackValid N E s₀ ((u, inE) :: rest)) :
    EdgeWalk E s₀ u (stackEdges ((u, inE) :: rest)) := by
  induction rest generalizing u inE with
  | nil =>
    obtain ⟨rfl, rfl, _⟩ := hs
    simpa [stackEdges] using EdgeWalk.nil u
  | cons p rest ih =>
    rcases p with ⟨w, inW⟩
    obtain ⟨_, hne, ⟨hlt, hend⟩, hs'⟩ := hs
    have hwalk := ih hs'
    have hse : stackEdges ((u, inE) :: (w, inW) :: rest) =
        stackEdges ((w, inW) :: rest) ++ [inE - 1] := by
      simp [stackEdges, hne]
    rw [hse]
    exact hwalk.snoc hlt hend

/-- Global invariant between tours (when `stack = []`): `prevUsed` is the list of all edges used
in completed tours so far. Every vertex has even degree in `prevUsed`, and `head` holds a suffix
of each vertex's incidence list such that every popped half-edge is already in `prevUsed`. -/
structure BetweenToursInv (N : ℕ) (E : List (ℕ × ℕ)) (next head used prevUsed : List ℕ) : Prop where
  head_len : head.length = N
  used_len : used.length = E.length
  head_le : ∀ v < N, head.getD v 0 ≤ 2 * E.length
  prev_nodup : prevUsed.Nodup
  prev_lt : ∀ e ∈ prevUsed, e < E.length
  prev_even : ∀ v < N, Even (walkDeg E prevUsed v)
  used_iff : ∀ e < E.length, used.getD e 0 ≠ 0 ↔ e ∈ prevUsed
  head_sub : ∀ v < N, ∀ h ∈ ppChain next (2 * E.length) (head.getD v 0), h ∈ augHalfBucket E v
  popped_used : ∀ v < N, ∀ h ∈ augHalfBucket E v,
    h ∉ ppChain next (2 * E.length) (head.getD v 0) → used.getD (h / 2) 0 ≠ 0
  prev_head_zero : ∀ e ∈ prevUsed, ∀ he : e < E.length,
    head.getD E[e].1 0 = 0 ∧ head.getD E[e].2 0 = 0

/-- Helper: `walkDeg E (List.range E.length) v = natDegree E v`. -/
theorem walkDeg_range_eq_natDegree (E : List (ℕ × ℕ)) (v : ℕ) :
    walkDeg E (List.range E.length) v = natDegree E v := by
  have h : ∀ k ≤ E.length, walkDeg E (List.range k) v = natDegree (E.take k) v := by
    intro k hk
    induction k with
    | zero => simp [walkDeg, natDegree]
    | succ k ih =>
      have hlt : k < E.length := by omega
      rw [List.range_succ, walkDeg_append, ih (by omega), walkDeg_cons hlt, walkDeg_nil,
        Nat.add_zero]
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some]
      simp only [natDegree, List.countP_append, List.countP_cons, List.countP_nil,
        decide_eq_true_eq]
      split_ifs <;> omega
  simpa using h E.length le_rfl

/-- Helper: for a subset `S` of `List.range E.length` (`S.Nodup`), if every edge incident to `v`
is in `S`, then `walkDeg E S v = natDegree E v`. -/
theorem walkDeg_eq_natDegree_of_all_inc {E : List (ℕ × ℕ)} {S : List ℕ}
    (hnd : S.Nodup) (hlt : ∀ e ∈ S, e < E.length) {v : ℕ}
    (hall : ∀ e (he : e < E.length), E[e].1 = v ∨ E[e].2 = v → e ∈ S) :
    walkDeg E S v = natDegree E v := by
  rw [← walkDeg_range_eq_natDegree]
  let P : ℕ → Bool := fun e =>
    match E[e]? with
    | some p => decide (p.1 = v ∨ p.2 = v)
    | none => false
  change S.countP P = (List.range E.length).countP P
  rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
  have hperm : (S.filter P).Perm ((List.range E.length).filter P) := by
    refine (List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_range.filter _)).2 fun e => ?_
    simp only [List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨heS, hinc⟩
      exact ⟨hlt e heS, hinc⟩
    · rintro ⟨helt, hinc⟩
      have hinc' : E[e].1 = v ∨ E[e].2 = v := by
        simpa [P, List.getElem?_eq_getElem helt] using hinc
      exact ⟨hall e helt hinc', hinc⟩
  exact hperm.length_eq

/-- Invariant during one tour starting at `s₀ < N`. -/
structure HierInv (N : ℕ) (E : List (ℕ × ℕ)) (next prevUsed : List ℕ) (s₀ : ℕ)
    (st : HierState) : Prop where
  head_len : st.head.length = N
  used_len : st.used.length = E.length
  head_le : ∀ v < N, st.head.getD v 0 ≤ 2 * E.length
  stack_valid : st.stack = [] ∨ StackValid N E s₀ st.stack
  out_end : ∃ a < N, EdgeWalk E s₀ a st.out ∧ (st.stack = [] → a = s₀)
  all_nodup : (stackEdges st.stack ++ st.out ++ prevUsed).Nodup
  all_lt : ∀ e ∈ stackEdges st.stack ++ st.out ++ prevUsed, e < E.length
  used_iff : ∀ e < E.length,
    st.used.getD e 0 ≠ 0 ↔ e ∈ stackEdges st.stack ++ st.out ++ prevUsed
  head_sub : ∀ v < N, ∀ h ∈ ppChain next (2 * E.length) (st.head.getD v 0), h ∈ augHalfBucket E v
  popped_used : ∀ v < N, ∀ h ∈ augHalfBucket E v,
    h ∉ ppChain next (2 * E.length) (st.head.getD v 0) → st.used.getD (h / 2) 0 ≠ 0
  done_head_zero : ∀ e ∈ prevUsed, ∀ he : e < E.length,
    st.head.getD E[e].1 0 = 0 ∧ st.head.getD E[e].2 0 = 0
  out_done : ∀ e ∈ st.out, ∀ he : e < E.length,
    (st.head.getD E[e].1 0 = 0 ∨ E[e].1 ∈ st.stack.map Prod.fst) ∧
    (st.head.getD E[e].2 0 = 0 ∨ E[e].2 ∈ st.stack.map Prod.fst)
  s0_zero : st.stack = [] → st.head.getD s₀ 0 = 0

theorem hierStep_measure {N : ℕ} {E : List (ℕ × ℕ)} {next : List ℕ}
    (hG : EvenGraph N E next) {prevUsed : List ℕ} {s₀ : ℕ} {st : HierState}
    (hinv : HierInv N E next prevUsed s₀ st) (hne : st.stack ≠ []) :
    hierMeasure N E.length next (hierStep E next st) < hierMeasure N E.length next st := by
  rcases hinv.stack_valid with h | hs
  · exact absurd h hne
  · match hst : st.stack with
    | [] => exact absurd hst hne
    | (u, inE) :: rest =>
      rw [hst] at hs
      have hu : u < N := hs.top_lt
      simp only [hierMeasure, hierStep, hst]
      by_cases hp : st.head.getD u 0 = 0
      · simp only [hp, ↓reduceIte, List.length_cons]
        omega
      · simp only [hp, ↓reduceIte]
        have hle : st.head.getD u 0 ≤ 2 * E.length := hinv.head_le u hu
        obtain ⟨h, hh⟩ : ∃ h, st.head.getD u 0 = h + 1 := ⟨st.head.getD u 0 - 1, by omega⟩
        have hch := ppChain_succ_eq (hM := by omega) hG.next_dec (h := h)
        have hsum := remChainSum_set (M := E.length) (next := next)
          (val := next.getD (st.head.getD u 0 - 1) 0) hu hinv.head_len
        rw [hh, Nat.add_sub_cancel, hch, List.length_cons] at hsum
        by_cases hu_used : st.used.getD ((st.head.getD u 0 - 1) / 2) 0 ≠ 0
        · rw [ite_eq_left_iff.2 fun h => absurd hu_used h]
          simp only [List.length_cons]
          rw [hh, Nat.add_sub_cancel]
          omega
        · rw [ite_eq_right_iff.2 fun h => absurd h hu_used]
          simp only [List.length_cons]
          rw [hh, Nat.add_sub_cancel]
          omega

/-- Key parity step: if `head[u] = 0` at top of stack `(u, inE) :: rest`, then `u = a` (the current
endpoint of `out`). -/
theorem hier_top_eq_out_end {N : ℕ} {E : List (ℕ × ℕ)} {next prevUsed : List ℕ} {s₀ u inE a : ℕ}
    {rest : List (ℕ × ℕ)} {st : HierState}
    (hG : EvenGraph N E next) (hprev_even : ∀ v < N, Even (walkDeg E prevUsed v))
    (hinv : HierInv N E next prevUsed s₀ st)
    (hstk : st.stack = (u, inE) :: rest) (hhead : st.head.getD u 0 = 0)
    (hout : EdgeWalk E s₀ a st.out) : u = a := by
  have hs : StackValid N E s₀ ((u, inE) :: rest) := by
    rcases hinv.stack_valid with h | h
    · rw [hstk] at h; simp at h
    · rw [hstk] at h; exact h
  have hu : u < N := hs.top_lt
  have hwalk_stk : EdgeWalk E s₀ u (stackEdges st.stack) := by rw [hstk]; exact hs.walk
  have hall_u : ∀ e (he : e < E.length), E[e].1 = u ∨ E[e].2 = u →
      e ∈ stackEdges st.stack ++ st.out ++ prevUsed := by
    intro e he hinc
    rw [← hinv.used_iff e he]
    have hmem_b : (if E[e].1 = u then 2 * e else 2 * e + 1) ∈ augHalfBucket E u := by
      simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
        decide_eq_true_eq]
      by_cases h1 : E[e].1 = u
      · have hdiv : (2 * e) / 2 = e := by omega
        have hlt2 : 2 * e < 2 * E.length := by omega
        simp [h1, augHalfEnd, hdiv, he, hlt2]
      · have h2 : E[e].2 = u := hinc.resolve_left h1
        have hdiv : (2 * e + 1) / 2 = e := by omega
        have hmod : (2 * e + 1) % 2 = 1 := by omega
        have hlt2 : 2 * e + 1 < 2 * E.length := by omega
        simp [h1, h2, augHalfEnd, hdiv, hmod, he, hlt2]
    have hnot_ch : (if E[e].1 = u then 2 * e else 2 * e + 1) ∉
        ppChain next (2 * E.length) (st.head.getD u 0) := by
      rw [hhead]
      cases 2 * E.length <;> simp [ppChain]
    have hused := hinv.popped_used u hu _ hmem_b hnot_ch
    have hdiv : (if E[e].1 = u then 2 * e else 2 * e + 1) / 2 = e := by split_ifs <;> omega
    rwa [hdiv] at hused
  have hdeg_eq := walkDeg_eq_natDegree_of_all_inc hinv.all_nodup hinv.all_lt hall_u
  rw [walkDeg_append, walkDeg_append, hstk] at hdeg_eq
  rw [hstk] at hwalk_stk
  have hev_E : natDegree E u % 2 = 0 := Nat.even_iff.1 (hG.even_deg u hu)
  have hev_prev : walkDeg E prevUsed u % 2 = 0 := Nat.even_iff.1 (hprev_even u hu)
  have hp_stk := walkDeg_parity hG.loopless hwalk_stk u
  have hp_out := walkDeg_parity hG.loopless hout u
  have hsum_mod : (walkDeg E (stackEdges ((u, inE) :: rest)) u + walkDeg E st.out u +
      walkDeg E prevUsed u) % 2 = 0 := by rw [hdeg_eq]; exact hev_E
  by_contra hne
  by_cases hsu : s₀ = u
  · subst hsu
    simp only [↓reduceIte] at hp_stk
    have hneq : s₀ ≠ a := hne
    simp only [hneq, true_or, ↓reduceIte] at hp_out
    omega
  · simp only [hsu, or_true, ↓reduceIte] at hp_stk
    by_cases hsa : s₀ = a
    · subst hsa
      simp only [↓reduceIte] at hp_out
      omega
    · have hu_ne : ¬ (u = s₀ ∨ u = a) := fun h => by rcases h with rfl | rfl <;> contradiction
      simp only [hsa, hu_ne, ↓reduceIte] at hp_out
      omega

theorem hierStep_inv {N : ℕ} {E : List (ℕ × ℕ)} {next prevUsed : List ℕ} {s₀ : ℕ} {st : HierState}
    (hG : EvenGraph N E next) (hprev_even : ∀ v < N, Even (walkDeg E prevUsed v))
    (hinv : HierInv N E next prevUsed s₀ st) (hne : st.stack ≠ []) :
    HierInv N E next prevUsed s₀ (hierStep E next st) := by
  rcases hinv.stack_valid with h | hs
  · exact absurd h hne
  · match hst : st.stack with
    | [] => exact absurd hst hne
    | (u, inE) :: rest =>
      rw [hst] at hs
      have hu : u < N := hs.top_lt
      obtain ⟨a, ha_lt, hout_walk, _⟩ := hinv.out_end
      simp only [hierStep, hst]
      by_cases hp : st.head.getD u 0 = 0
      · -- Case 1: pop `(u, inE)` (since `head[u] = 0`)
        simp only [hp, ↓reduceIte]
        have hua : u = a := hier_top_eq_out_end hG hprev_even hinv hst hp hout_walk
        cases rest with
        | nil =>
          obtain ⟨rfl, rfl, _⟩ := hs
          simp only [↓reduceIte]
          refine ⟨hinv.head_len, hinv.used_len, hinv.head_le, Or.inl rfl,
            ⟨a, ha_lt, hout_walk, fun _ => hua.symm⟩, ?_, ?_, ?_, hinv.head_sub, hinv.popped_used,
            hinv.done_head_zero, ?_, fun _ => hp⟩
          · simpa [hst, stackEdges] using hinv.all_nodup
          · simpa [hst, stackEdges] using hinv.all_lt
          · intro e he; simpa [hst, stackEdges] using hinv.used_iff e he
          · intro e he hlt
            obtain ⟨h1, h2⟩ := hinv.out_done e he hlt
            rw [hst] at h1 h2
            constructor
            · rcases h1 with h1 | h1
              · exact Or.inl h1
              · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h1
                exact Or.inl (h1 ▸ hp)
            · rcases h2 with h2 | h2
              · exact Or.inl h2
              · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
                exact Or.inl (h2 ▸ hp)
        | cons p rest' =>
          rcases p with ⟨w, inW⟩
          obtain ⟨_, hinE_ne, ⟨hinE_lt, hend⟩, hs'⟩ := hs
          have hse : stackEdges ((u, inE) :: (w, inW) :: rest') =
              stackEdges ((w, inW) :: rest') ++ [inE - 1] := by
            simp [stackEdges, hinE_ne]
          simp only [hinE_ne, ↓reduceIte]
          have hout' : EdgeWalk E s₀ w (st.out ++ [inE - 1]) := by
            rw [← hua] at hout_walk
            refine hout_walk.snoc hinE_lt ?_
            rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact Or.inr ⟨h1, h2⟩
            · exact Or.inl ⟨h1, h2⟩
          have hperm_all : (stackEdges ((w, inW) :: rest') ++ (st.out ++ [inE - 1]) ++ prevUsed).Perm
              (stackEdges st.stack ++ st.out ++ prevUsed) := by
            rw [hst, hse]
            have h1 : (st.out ++ [inE - 1]).Perm ((inE - 1) :: st.out) := List.perm_append_singleton _ _
            have h2 : (stackEdges ((w, inW) :: rest') ++ (st.out ++ [inE - 1])).Perm
                (stackEdges ((w, inW) :: rest') ++ ((inE - 1) :: st.out)) :=
              List.Perm.append_left _ h1
            have h3 : stackEdges ((w, inW) :: rest') ++ [inE - 1] ++ st.out =
                stackEdges ((w, inW) :: rest') ++ ((inE - 1) :: st.out) := by
              simp [List.append_assoc]
            rw [h3]
            exact h2.append_right prevUsed
          refine ⟨hinv.head_len, hinv.used_len, hinv.head_le, Or.inr hs',
            ⟨w, hs'.top_lt, hout', fun h => by simp at h⟩,
            hperm_all.nodup_iff.2 hinv.all_nodup,
            fun e he => hinv.all_lt e (hperm_all.subset he),
            fun e he => (hinv.used_iff e he).trans hperm_all.mem_iff.symm,
            hinv.head_sub, hinv.popped_used, hinv.done_head_zero, ?_, fun h => by simp at h⟩
          · intro e he hlt
            rcases List.mem_append.1 he with he_old | he_new
            · obtain ⟨h1, h2⟩ := hinv.out_done e he_old hlt
              rw [hst] at h1 h2
              constructor
              · rcases h1 with h1 | h1
                · exact Or.inl h1
                · rcases List.mem_cons.1 h1 with h1 | h1
                  · exact Or.inl (h1 ▸ hp)
                  · exact Or.inr h1
              · rcases h2 with h2 | h2
                · exact Or.inl h2
                · rcases List.mem_cons.1 h2 with h2 | h2
                  · exact Or.inl (h2 ▸ hp)
                  · exact Or.inr h2
            · simp only [List.mem_singleton] at he_new
              subst he_new
              rcases hend with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact ⟨Or.inr (h1.symm ▸ List.mem_cons_self ..), Or.inl (h2.symm ▸ hp)⟩
              · exact ⟨Or.inl (h1.symm ▸ hp), Or.inr (h2.symm ▸ List.mem_cons_self ..)⟩
      · -- `head[u] ≠ 0`: advance `head[u]`
        simp only [hp, ↓reduceIte]
        have hle : st.head.getD u 0 ≤ 2 * E.length := hinv.head_le u hu
        obtain ⟨h, hh⟩ : ∃ h, st.head.getD u 0 = h + 1 := ⟨st.head.getD u 0 - 1, by omega⟩
        have hch := ppChain_succ_eq (hM := by omega) hG.next_dec (h := h)
        have hnh : next.getD h 0 ≤ h := hG.next_dec h (by omega)
        have hu_len : u < st.head.length := by rw [hinv.head_len]; exact hu
        by_cases hu_used : st.used.getD ((st.head.getD u 0 - 1) / 2) 0 ≠ 0
        · -- Case 2: skip already-used half-edge
          rw [ite_eq_left_iff.2 fun h => absurd hu_used h]
          refine ⟨by simp [hinv.head_len], hinv.used_len, ?_, Or.inr hs,
            ⟨a, ha_lt, hout_walk, by simp⟩,
            by simpa [hst] using hinv.all_nodup,
            by simpa [hst] using hinv.all_lt,
            fun e he => by simpa [hst] using hinv.used_iff e he,
            ?_, ?_, ?_, ?_, fun h => by simp at h⟩
          · intro v hv
            by_cases huv : u = v
            · subst huv; rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel]; omega
            · rw [getD_set_ne' huv]; exact hinv.head_le v hv
          · intro v hv h' hh'
            by_cases huv : u = v
            · subst huv
              rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel] at hh'
              apply hinv.head_sub u hu
              rw [hh, hch]
              exact List.mem_cons_of_mem _ hh'
            · rw [getD_set_ne' huv] at hh'
              exact hinv.head_sub v hv h' hh'
          · intro v hv h' hb hnot
            by_cases huv : u = v
            · subst huv
              rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel] at hnot
              by_cases hhh : h' = h
              · subst hhh; rw [hh, Nat.add_sub_cancel] at hu_used; exact hu_used
              · apply hinv.popped_used u hu h' hb
                rw [hh, hch, List.mem_cons]
                rintro (rfl | hmem)
                · exact hhh rfl
                · exact hnot hmem
            · rw [getD_set_ne' huv] at hnot
              exact hinv.popped_used v hv h' hb hnot
          · intro e he hlt
            obtain ⟨h1, h2⟩ := hinv.done_head_zero e he hlt
            constructor
            · by_cases hne1 : u = E[e].1
              · rw [← hne1] at h1; exact absurd h1 hp
              · rw [getD_set_ne' hne1]; exact h1
            · by_cases hne2 : u = E[e].2
              · rw [← hne2] at h2; exact absurd h2 hp
              · rw [getD_set_ne' hne2]; exact h2
          · intro e he hlt
            obtain ⟨h1, h2⟩ := hinv.out_done e he hlt
            rw [hst] at h1 h2
            constructor
            · rcases h1 with h1 | h1
              · by_cases hne1 : u = E[e].1
                · exact Or.inr (hne1 ▸ List.mem_cons_self ..)
                · exact Or.inl (by rw [getD_set_ne' hne1]; exact h1)
              · exact Or.inr h1
            · rcases h2 with h2 | h2
              · by_cases hne2 : u = E[e].2
                · exact Or.inr (hne2 ▸ List.mem_cons_self ..)
                · exact Or.inl (by rw [getD_set_ne' hne2]; exact h2)
              · exact Or.inr h2
        · -- Case 3: push unused edge `e = h / 2` to neighbor `w`
          simp only [hu_used, ↓reduceIte]
          have hh_bucket : h ∈ augHalfBucket E u := by
            apply hinv.head_sub u hu
            rw [hh, hch]
            exact List.mem_cons_self ..
          have hh_lt : h < 2 * E.length := by
            simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range] at hh_bucket
            exact hh_bucket.1
          have he_lt : h / 2 < E.length := by omega
          have hh_end : augHalfEnd E h = u := by
            simp only [augHalfBucket, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at hh_bucket
            exact hh_bucket.2
          have hep_getD : E.getD (h / 2) (0, 0) = E[h / 2] := List.getD_eq_getElem _ _ he_lt
          have hend : (E[h / 2].1 = u ∧ E[h / 2].2 = (if h % 2 = 0 then E[h / 2].2 else E[h / 2].1)) ∨
              (E[h / 2].1 = (if h % 2 = 0 then E[h / 2].2 else E[h / 2].1) ∧ E[h / 2].2 = u) := by
            simp only [augHalfEnd, List.getElem?_eq_getElem he_lt] at hh_end
            split_ifs at hh_end ⊢
            · exact Or.inl ⟨hh_end, rfl⟩
            · exact Or.inr ⟨rfl, hh_end⟩
          have hw_lt : (if h % 2 = 0 then E[h / 2].2 else E[h / 2].1) < N := by
            have ⟨h1, h2⟩ := hG.ends_lt _ (List.getElem_mem he_lt)
            split_ifs <;> assumption
          have he_used_zero : st.used.getD (h / 2) 0 = 0 := by
            simp only [hh, Nat.add_sub_cancel, not_not] at hu_used
            exact hu_used
          have he_not_mem : h / 2 ∉ stackEdges st.stack ++ st.out ++ prevUsed := by
            intro hmem
            exact (hinv.used_iff (h / 2) he_lt).2 hmem he_used_zero
          have he_len : h / 2 < st.used.length := by rw [hinv.used_len]; exact he_lt
          have hstk_val' : StackValid N E s₀
              ((if (st.head.getD u 0 - 1) % 2 = 0 then (E.getD ((st.head.getD u 0 - 1) / 2) (0, 0)).2
                else (E.getD ((st.head.getD u 0 - 1) / 2) (0, 0)).1,
                (st.head.getD u 0 - 1) / 2 + 1) :: (u, inE) :: rest) := by
            simp only [hh, Nat.add_sub_cancel, hep_getD, StackValid, Nat.add_one_ne_zero,
              ne_eq, not_false_eq_true, true_and]
            exact ⟨hw_lt, ⟨he_lt, hend⟩, hs⟩
          have hse' : stackEdges ((if (st.head.getD u 0 - 1) % 2 = 0 then (E.getD ((st.head.getD u 0 - 1) / 2) (0, 0)).2
                else (E.getD ((st.head.getD u 0 - 1) / 2) (0, 0)).1,
                (st.head.getD u 0 - 1) / 2 + 1) :: (u, inE) :: rest) =
              stackEdges st.stack ++ [h / 2] := by
            simp only [hst, stackEdges, List.filterMap_cons, Nat.add_one_ne_zero, ↓reduceIte,
              Nat.add_sub_cancel, List.reverse_cons]
            rw [hh, Nat.add_sub_cancel]
          have hperm_push : (stackEdges st.stack ++ [h / 2] ++ st.out ++ prevUsed).Perm
              (h / 2 :: (stackEdges st.stack ++ st.out ++ prevUsed)) := by
            have ha : stackEdges st.stack ++ [h / 2] ++ st.out ++ prevUsed =
                stackEdges st.stack ++ (h / 2 :: (st.out ++ prevUsed)) := by
              simp [List.append_assoc]
            rw [ha]
            have := List.perm_middle (a := h / 2) (l₁ := stackEdges st.stack) (l₂ := st.out ++ prevUsed)
            simp only [List.append_assoc] at this ⊢
            exact this
          refine ⟨by simp [hinv.head_len], by simp [hinv.used_len], ?_, Or.inr hstk_val',
            ⟨a, ha_lt, hout_walk, by simp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => by simp at h⟩
          · intro v hv
            by_cases huv : u = v
            · subst huv; rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel]; omega
            · rw [getD_set_ne' huv]; exact hinv.head_le v hv
          · rw [hse']
            exact hperm_push.nodup_iff.2 (List.nodup_cons.2 ⟨he_not_mem, hinv.all_nodup⟩)
          · intro e he
            rw [hse'] at he
            rcases List.mem_cons.1 (hperm_push.subset he) with rfl | he'
            · exact he_lt
            · exact hinv.all_lt e he'
          · intro e he
            rw [hse', hh, Nat.add_sub_cancel]
            by_cases heq : h / 2 = e
            · subst heq
              rw [getD_set_self' he_len, hperm_push.mem_iff]
              simp
            · rw [getD_set_ne' heq, hinv.used_iff e he, hperm_push.mem_iff, List.mem_cons]
              simp [Ne.symm heq]
          · intro v hv h' hh'
            by_cases huv : u = v
            · subst huv
              rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel] at hh'
              apply hinv.head_sub u hu
              rw [hh, hch]
              exact List.mem_cons_of_mem _ hh'
            · rw [getD_set_ne' huv] at hh'
              exact hinv.head_sub v hv h' hh'
          · intro v hv h' hb hnot
            rw [hh, Nat.add_sub_cancel]
            by_cases huv : u = v
            · subst huv
              rw [getD_set_self' hu_len, hh, Nat.add_sub_cancel] at hnot
              by_cases hhh : h' = h
              · subst hhh; rw [getD_set_self' he_len]; exact Nat.one_ne_zero
              · have hnot' : h' ∉ ppChain next (2 * E.length) (st.head.getD u 0) := by
                  rw [hh, hch, List.mem_cons]
                  rintro (rfl | hmem)
                  · exact hhh rfl
                  · exact hnot hmem
                have hprev := hinv.popped_used u hu h' hb hnot'
                by_cases heq : h / 2 = h' / 2
                · rw [← heq, getD_set_self' he_len]; exact Nat.one_ne_zero
                · rw [getD_set_ne' heq]; exact hprev
            · rw [getD_set_ne' huv] at hnot
              have hprev := hinv.popped_used v hv h' hb hnot
              by_cases heq : h / 2 = h' / 2
              · rw [← heq, getD_set_self' he_len]; exact Nat.one_ne_zero
              · rw [getD_set_ne' heq]; exact hprev
          · intro e he hlt
            obtain ⟨h1, h2⟩ := hinv.done_head_zero e he hlt
            constructor
            · by_cases hne1 : u = E[e].1
              · rw [← hne1] at h1; exact absurd h1 hp
              · rw [getD_set_ne' hne1]; exact h1
            · by_cases hne2 : u = E[e].2
              · rw [← hne2] at h2; exact absurd h2 hp
              · rw [getD_set_ne' hne2]; exact h2
          · intro e he hlt
            obtain ⟨h1, h2⟩ := hinv.out_done e he hlt
            rw [hst] at h1 h2
            constructor
            · rcases h1 with h1 | h1
              · by_cases hne1 : u = E[e].1
                · exact Or.inr (List.mem_cons_of_mem _ (hne1 ▸ List.mem_cons_self ..))
                · exact Or.inl (by rw [getD_set_ne' hne1]; exact h1)
              · exact Or.inr (List.mem_cons_of_mem _ h1)
            · rcases h2 with h2 | h2
              · by_cases hne2 : u = E[e].2
                · exact Or.inr (List.mem_cons_of_mem _ (hne2 ▸ List.mem_cons_self ..))
                · exact Or.inl (by rw [getD_set_ne' hne2]; exact h2)
              · exact Or.inr (List.mem_cons_of_mem _ h2)

/-- Running `hierRun` with fuel at least `hierMeasure` terminates with empty stack and preserves
`HierInv`. -/
theorem hierRun_inv {N : ℕ} {E : List (ℕ × ℕ)} {next prevUsed : List ℕ} {s₀ : ℕ}
    (hG : EvenGraph N E next) (hprev_even : ∀ v < N, Even (walkDeg E prevUsed v)) :
    ∀ fuel st, HierInv N E next prevUsed s₀ st →
      hierMeasure N E.length next st ≤ fuel →
      let st' := hierRun E next fuel st
      st'.stack = [] ∧ HierInv N E next prevUsed s₀ st' := by
  intro fuel
  induction fuel with
  | zero =>
    intro st hinv hle
    have hstk : st.stack = [] := by
      have : st.stack.length = 0 := by unfold hierMeasure at hle; omega
      exact List.eq_nil_of_length_eq_zero this
    exact ⟨hstk, hinv⟩
  | succ fuel ih =>
    intro st hinv hle
    simp only [hierRun]
    cases hstk : st.stack with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      exact ⟨hstk, hinv⟩
    | cons _ _ =>
      have hne : st.stack ≠ [] := by rw [hstk]; simp
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      have hinv' := hierStep_inv hG hprev_even hinv hne
      have hmeas := hierStep_measure hG hinv hne
      exact ih (hierStep E next st) hinv' (by omega)

/-- Starting one tour from `s₀ < N` given `BetweenToursInv` produces a closed walk `st'.out`
from `s₀` to `s₀`, transitions to `BetweenToursInv` with `st'.out ++ prevUsed`, leaves
`head[s₀] = 0`, and covers every edge in `s₀`'s connected component. -/
theorem hierRun_tour_spec {N : ℕ} {E : List (ℕ × ℕ)} {next head used prevUsed : List ℕ} {s₀ : ℕ}
    (hG : EvenGraph N E next) (hbt : BetweenToursInv N E next head used prevUsed)
    (hs₀ : s₀ < N) {fuel : ℕ} (hfuel : 1 + 2 * remChainSum N E.length head next ≤ fuel) :
    let st' := hierRun E next fuel ⟨head, used, [(s₀, 0)], []⟩
    st'.stack = [] ∧
    EdgeWalk E s₀ s₀ st'.out ∧
    st'.out.Nodup ∧
    st'.head.getD s₀ 0 = 0 ∧
    (∀ e ∈ st'.out, e ∉ prevUsed) ∧
    (∀ e₁ ∈ st'.out, ∀ he₁ : e₁ < E.length, ∀ e₂ ∈ prevUsed, ∀ he₂ : e₂ < E.length,
      E[e₁].1 ≠ E[e₂].1 ∧ E[e₁].1 ≠ E[e₂].2 ∧ E[e₁].2 ≠ E[e₂].1 ∧ E[e₁].2 ≠ E[e₂].2) ∧
    BetweenToursInv N E next st'.head st'.used (st'.out ++ prevUsed) := by
  have hinit : HierInv N E next prevUsed s₀ ⟨head, used, [(s₀, 0)], []⟩ := by
    refine ⟨hbt.head_len, hbt.used_len, hbt.head_le, Or.inr ⟨rfl, rfl, hs₀⟩,
      ⟨s₀, hs₀, .nil s₀, fun h => by simp at h⟩,
      by simpa [stackEdges] using hbt.prev_nodup,
      by simpa [stackEdges] using hbt.prev_lt,
      fun e he => by simpa [stackEdges] using hbt.used_iff e he,
      hbt.head_sub, hbt.popped_used, hbt.prev_head_zero,
      fun _ h => by simp at h, fun h => by simp at h⟩
  have hrun := hierRun_inv hG hbt.prev_even fuel _ hinit (by simpa [hierMeasure] using hfuel)
  set st' := hierRun E next fuel ⟨head, used, [(s₀, 0)], []⟩
  obtain ⟨hstk, hinv'⟩ := hrun
  obtain ⟨a, _, hout_walk, ha_eq⟩ := hinv'.out_end
  have ha : a = s₀ := ha_eq hstk
  have hout_closed : EdgeWalk E s₀ s₀ st'.out := ha ▸ hout_walk
  have hall_nodup : (st'.out ++ prevUsed).Nodup := by
    simpa [hstk, stackEdges] using hinv'.all_nodup
  have hnodup_split := List.nodup_append.1 hall_nodup
  have hdisj_e : ∀ e ∈ st'.out, e ∉ prevUsed :=
    fun e he hmem => hnodup_split.2.2 e he e hmem rfl
  have hall_lt : ∀ e ∈ st'.out ++ prevUsed, e < E.length := by
    simpa [hstk, stackEdges] using hinv'.all_lt
  have hused_iff : ∀ e < E.length, st'.used.getD e 0 ≠ 0 ↔ e ∈ st'.out ++ prevUsed := by
    intro e he; simpa [hstk, stackEdges] using hinv'.used_iff e he
  have hout_head0 : ∀ e ∈ st'.out, ∀ he : e < E.length,
      st'.head.getD E[e].1 0 = 0 ∧ st'.head.getD E[e].2 0 = 0 := by
    intro e he hlt
    obtain ⟨h1, h2⟩ := hinv'.out_done e he hlt
    rw [hstk] at h1 h2
    exact ⟨h1.resolve_right (by simp), h2.resolve_right (by simp)⟩
  have hbt' : BetweenToursInv N E next st'.head st'.used (st'.out ++ prevUsed) := by
    refine ⟨hinv'.head_len, hinv'.used_len, hinv'.head_le, hall_nodup, hall_lt, ?_, hused_iff,
      hinv'.head_sub, hinv'.popped_used, ?_⟩
    · intro v hv
      rw [walkDeg_append]
      have hp1 : walkDeg E st'.out v % 2 = 0 := by
        simpa using walkDeg_parity hG.loopless hout_closed v
      exact (Nat.even_iff.2 hp1).add (hbt.prev_even v hv)
    · intro e he hlt
      rcases List.mem_append.1 he with he | he
      · exact hout_head0 e he hlt
      · exact hinv'.done_head_zero e he hlt
  have hs0_zero : st'.head.getD s₀ 0 = 0 := hinv'.s0_zero hstk
  have hdisj_verts : ∀ e₁ ∈ st'.out, ∀ he₁ : e₁ < E.length, ∀ e₂ ∈ prevUsed, ∀ he₂ : e₂ < E.length,
      E[e₁].1 ≠ E[e₂].1 ∧ E[e₁].1 ≠ E[e₂].2 ∧ E[e₁].2 ≠ E[e₂].1 ∧ E[e₁].2 ≠ E[e₂].2 := by
    intro e₁ he₁ hlt₁ e₂ he₂ hlt₂
    obtain ⟨hprev1, hprev2⟩ := hbt.prev_head_zero e₂ he₂ hlt₂
    have hnot_v : ∀ v, v < N → head.getD v 0 = 0 → E[e₁].1 ≠ v ∧ E[e₁].2 ≠ v := by
      intro v hv hhz
      have hne_prev : e₁ ∉ prevUsed := hdisj_e e₁ he₁
      constructor <;> intro hveq
      · have hmem_b : 2 * e₁ ∈ augHalfBucket E v := by
          simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          have hdiv : (2 * e₁) / 2 = e₁ := by omega
          simp [augHalfEnd, hdiv, hlt₁, hveq]
        have hnot_ch : 2 * e₁ ∉ ppChain next (2 * E.length) (head.getD v 0) := by
          rw [hhz]; cases 2 * E.length <;> simp [ppChain]
        have hused := hbt.popped_used v hv _ hmem_b hnot_ch
        have hdiv : (2 * e₁) / 2 = e₁ := by omega
        rw [hdiv, hbt.used_iff e₁ hlt₁] at hused
        exact hne_prev hused
      · have hmem_b : 2 * e₁ + 1 ∈ augHalfBucket E v := by
          simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
            decide_eq_true_eq]
          refine ⟨by omega, ?_⟩
          have hdiv : (2 * e₁ + 1) / 2 = e₁ := by omega
          have hmod : (2 * e₁ + 1) % 2 = 1 := by omega
          simp [augHalfEnd, hdiv, hmod, hlt₁, hveq]
        have hnot_ch : 2 * e₁ + 1 ∉ ppChain next (2 * E.length) (head.getD v 0) := by
          rw [hhz]; cases 2 * E.length <;> simp [ppChain]
        have hused := hbt.popped_used v hv _ hmem_b hnot_ch
        have hdiv : (2 * e₁ + 1) / 2 = e₁ := by omega
        rw [hdiv, hbt.used_iff e₁ hlt₁] at hused
        exact hne_prev hused
    obtain ⟨he₂_1, he₂_2⟩ := hG.ends_lt _ (List.getElem_mem hlt₂)
    obtain ⟨a1, a2⟩ := hnot_v E[e₂].1 he₂_1 hprev1
    obtain ⟨b1, b2⟩ := hnot_v E[e₂].2 he₂_2 hprev2
    exact ⟨a1, b1, a2, b2⟩
  exact ⟨hstk, hout_closed, hnodup_split.1, hs0_zero, hdisj_e, hdisj_verts, hbt'⟩

end Vizing
