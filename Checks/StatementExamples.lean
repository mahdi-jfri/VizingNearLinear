module

public import Vizing.Statement.Main
import WordRAM.Derec.Main

/-!
# Checks of the statement on small examples

These examples test the definitions of `Vizing/Statement/`. Items 1 to 3 use the triangle, the
complete graph on three vertices, whose edges are listed as `(0, 1), (1, 2), (0, 2)`:

1. The list is an edge list of the triangle (`IsEdgeList`), and the same list with an edge
   repeated in the other orientation is not.
2. The input of the program is the number of vertices, the number of edges, and the ends of the
   edges (`encodeGraph`).
3. The maximum degree is `2`, the three edges get three colors in a `3`-edge coloring
   (`IsEdgeColoring`), and no map with two colors is an edge coloring: any two edges of the
   triangle are adjacent.
4. The square (the cycle on four vertices) is bipartite, has maximum degree `2`, and has a
   `2`-edge coloring, as in Theorem 3.1.
5. Multigraphs: the triangle has `Δ = 2` and `μ = 1`; three parallel edges have `Δ = μ = 3` and
   need three colors; a loop is not allowed; Shannon's triangle (each edge of the triangle
   doubled) has `Δ = 4` and `μ = 2` and needs `Δ + μ = 6` colors.
6. The events of the theorems (`ColorsWithin`, `MultiColorsWithin`) are measurable, so `coins`
   gives their probability and not only an outer measure. A run that halts reads finitely many
   random bits.
7. Space: at the word size `linearWordSize c` of the encoded graph, a run reaches at most
   `2 ^ (c + 1) * (n + 3 m + 4)` memory cells, so the statements bound the memory by `O(n + m)`.
-/

namespace Vizing

/-- The edges of the triangle on `Fin 3`. -/
def triangleEdges : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (0, 2)]

example : IsEdgeList (⊤ : SimpleGraph (Fin 3)) triangleEdges := by
  refine ⟨by decide, fun x => ?_⟩
  induction x using Sym2.ind with
  | _ a b => revert a b; decide

example : ¬ IsEdgeList (⊤ : SimpleGraph (Fin 3)) (triangleEdges ++ [(1, 0)]) := by
  rintro ⟨hnd, -⟩
  revert hnd; decide

example : encodeGraph 3 triangleEdges = [3, 3, 0, 1, 1, 2, 0, 2] := by decide

example : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by
  rw [SimpleGraph.maxDegree_top]; rfl

/-- A coloring of the triangle with the colors `1, 2, 3`. -/
def triangleColoring (e : Sym2 (Fin 3)) : ℕ :=
  if e = s(0, 1) then 1 else if e = s(1, 2) then 2 else 3

example : IsEdgeColoring (⊤ : SimpleGraph (Fin 3)) 3 triangleColoring := by
  unfold IsEdgeColoring triangleColoring; decide

example : triangleEdges.map (fun e => triangleColoring s(e.1, e.2)) = [1, 2, 3] := by decide

example (χ : Sym2 (Fin 3) → ℕ) : ¬ IsEdgeColoring (⊤ : SimpleGraph (Fin 3)) 2 χ := by
  rintro ⟨hrange, hprop⟩
  have h01 := hrange s(0, 1) (by decide)
  have h12 := hrange s(1, 2) (by decide)
  have h02 := hrange s(0, 2) (by decide)
  have a := hprop s(0, 1) (by decide) s(1, 2) (by decide) (by decide) ⟨1, by simp, by simp⟩
  have b := hprop s(0, 1) (by decide) s(0, 2) (by decide) (by decide) ⟨0, by simp, by simp⟩
  have c := hprop s(1, 2) (by decide) s(0, 2) (by decide) (by decide) ⟨2, by simp, by simp⟩
  omega

/-! ### Bipartite graphs (Theorem 3.1) -/

/-- The cycle `0 - 1 - 2 - 3 - 0`: two vertices are adjacent when their difference is odd. -/
def square : SimpleGraph (Fin 4) where
  Adj u v := u.val % 2 ≠ v.val % 2
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel square.Adj := fun u v => inferInstanceAs (Decidable (u.val % 2 ≠ v.val % 2))

/-- The edges of the square. -/
def squareEdges : List (Fin 4 × Fin 4) := [(0, 1), (1, 2), (2, 3), (3, 0)]

example : IsEdgeList square squareEdges := by
  refine ⟨by decide, fun x => ?_⟩
  induction x using Sym2.ind with
  | _ a b => revert a b; decide

example : square.IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨v.val % 2, Nat.mod_lt _ (by norm_num)⟩)
    fun h heq => h (congrArg Fin.val heq)⟩

example : square.maxDegree = 2 := by
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_) ?_
  · revert v; decide
  · exact (show square.degree 0 = 2 by decide) ▸ square.degree_le_maxDegree 0

/-- A coloring of the square with the two colors of Theorem 3.1: opposite edges share a color. -/
def squareColoring (e : Sym2 (Fin 4)) : ℕ :=
  if e = s(0, 1) ∨ e = s(2, 3) then 1 else 2

example : IsEdgeColoring square 2 squareColoring := by
  unfold IsEdgeColoring squareColoring; decide

/-! ### Multigraphs (Corollary C.1, part 2) -/

/-- The triangle, read as a multigraph: its degree and multiplicity are those of the simple
graph, so `Δ + μ = Δ + 1`. -/
example : multiMaxDegree triangleEdges = 2 ∧ maxEdgeMultiplicity triangleEdges = 1 := by decide

/-- Three parallel edges between two vertices, listed in both orientations. -/
def bundle : List (Fin 2 × Fin 2) := [(0, 1), (1, 0), (0, 1)]

example : IsLoopless bundle := by unfold IsLoopless; decide

example : multiMaxDegree bundle = 3 ∧ maxEdgeMultiplicity bundle = 3 ∧
    ∀ v, 0 < multiDegree bundle v := by decide

/-- Parallel edges are adjacent: the three edges of `bundle` get the colors `1, 2, 3`, and the
first and the last cannot share a color. -/
example : IsMultiEdgeColoring bundle 3 fun i => i.val + 1 := by
  unfold IsMultiEdgeColoring; decide

example : ¬ IsMultiEdgeColoring bundle 3 fun i => if i.val = 2 then 1 else i.val + 1 := by
  unfold IsMultiEdgeColoring; decide

/-- A loop is not allowed. -/
example : ¬ IsLoopless [((0 : Fin 2), (0 : Fin 2))] := by unfold IsLoopless; decide

/-- Shannon's triangle: the triangle with every edge doubled. Here `Δ = 4` and `μ = 2`. -/
def shannonTriangle : List (Fin 3 × Fin 3) := [(0, 1), (0, 1), (1, 2), (1, 2), (0, 2), (0, 2)]

example : multiMaxDegree shannonTriangle = 4 ∧ maxEdgeMultiplicity shannonTriangle = 2 := by
  decide

example : IsMultiEdgeColoring shannonTriangle 6 fun i => i.val + 1 := by
  unfold IsMultiEdgeColoring; decide

/-- Shannon's triangle needs `Δ + μ = 6` colors: any two of its edges meet. -/
example (χ : Fin shannonTriangle.length → ℕ) : ¬ IsMultiEdgeColoring shannonTriangle 5 χ := by
  rintro ⟨hrange, hprop⟩
  have hmeet : ∀ i j : Fin shannonTriangle.length, ∃ v,
      v ∈ s((shannonTriangle.get i).1, (shannonTriangle.get i).2) ∧
        v ∈ s((shannonTriangle.get j).1, (shannonTriangle.get j).2) := by decide
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (⟨χ i - 1, by have := hrange i; omega⟩ : Fin 5)) (by simp [shannonTriangle])
  have := hrange i
  have := hrange j
  exact hprop i j hij (hmeet i j) (by simp [Fin.ext_iff] at heq; omega)

/-! ### The events of the theorems are measurable -/

open WordRAM in
example (c : ℕ) (P : Program) {n : ℕ} (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n))
    (κ T : ℕ) : MeasurableSet (ColorsWithin c P G es κ T) :=
  measurableSet_runsTo _ P _ fun out cost =>
    (∃ χ : Sym2 (Fin n) → ℕ, IsEdgeColoring G κ χ ∧ out = es.map fun e => χ s(e.1, e.2)) ∧
      cost ≤ T

open WordRAM in
example (c : ℕ) (P : Program) {n : ℕ} (es : List (Fin n × Fin n)) (κ T : ℕ) :
    MeasurableSet (MultiColorsWithin c P es κ T) :=
  measurableSet_runsTo _ P _ fun out cost =>
    (∃ χ : Fin es.length → ℕ, IsMultiEdgeColoring es κ χ ∧ out = List.ofFn χ) ∧ cost ≤ T

/-! ### The memory of a run is `O(n + m)` -/

/-- A list of numbers at most `B` has its maximum at most `B`. -/
theorem foldr_max_le {l : List ℕ} {B : ℕ} (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldr_cons, List.mem_cons, forall_eq_or_imp] at h ⊢
    exact max_le h.1 (ih h.2)

theorem length_flatMap_pair {n : ℕ} (es : List (Fin n × Fin n)) :
    (es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).length = 2 * es.length := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil] at ih ⊢
    omega

theorem length_encodeGraph (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length = 2 * es.length + 2 := by
  simp only [encodeGraph, List.length_cons, length_flatMap_pair]

theorem le_of_mem_encodeGraph {n : ℕ} {es : List (Fin n × Fin n)} {x : ℕ}
    (hx : x ∈ encodeGraph n es) : x ≤ n + es.length := by
  simp only [encodeGraph, List.mem_cons, List.mem_flatMap] at hx
  rcases hx with rfl | rfl | ⟨e, -, he⟩
  · omega
  · omega
  · simp only [List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> omega

open WordRAM in
/-- **Linear memory.** At the word size `linearWordSize c` of the encoded graph, every address is
less than `2 ^ (c + 1) * (n + 3 m + 4)`, so a run reaches only that many memory cells. -/
theorem two_pow_linearWordSize_encodeGraph_le (c n : ℕ) (es : List (Fin n × Fin n)) :
    2 ^ linearWordSize c (encodeGraph n es) ≤ 2 ^ (c + 1) * (n + 3 * es.length + 4) := by
  refine le_trans (two_pow_linearWordSize_le c _) (Nat.mul_le_mul_left _ ?_)
  have := foldr_max_le fun x hx => le_of_mem_encodeGraph (es := es) hx
  have := length_encodeGraph n es
  omega

end Vizing
