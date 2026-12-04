module

public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Sym.Sym2

/-!
# Multigraphs and their edge colorings

This file defines the multigraph notions in the statement of Corollary C.1 (part 2) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in
Near-Linear Time* (arXiv:2410.05240v3), Appendix C:

> Corollary C.1. There are randomized algorithms that, given any undirected multigraph `G` on `n`
> vertices and `m` edges with maximum degree `Δ` and maximum edge multiplicity `μ`, in
> `O(m log Δ)` time, with high probability, output: […] 2. a `(Δ + μ)`-edge coloring of any
> multigraph `G` (Vizing's theorem for multigraphs); […]

and Appendix A ("Notation for Multigraphs"):

> We refer to edges in `G` with the same endpoints as *parallel*. Whenever we refer to an edge `e`
> of the multigraph `G`, we are referring to a specific edge and say that this edge is distinct
> from its parallel edges.

How the definitions read the paper:

* A multigraph on `n` vertices is the list `es` of its edges: entry `i` of `es` is edge `i`, with
  ends `(es.get i).1` and `(es.get i).2`, vertices of `Fin n`. Parallel edges are distinct entries with the
  same ends. The program reads this list as it reads the edge list of a simple graph
  (`encodeGraph`), so the order of the edges is the order of the input.
* The multigraphs are loopless (`IsLoopless`): Section 1 states Vizing's theorem for
  "(loop-less) multigraphs", and a loop would meet itself at both ends.
* The degree of a vertex `v` is the number of edges with end `v` (`multiDegree`), and `Δ` is the
  largest degree (`multiMaxDegree`). The multiplicity of two vertices `u` and `v` is the number of
  edges with ends `u` and `v` (`edgeMultiplicity`), and `μ` is the largest multiplicity
  (`maxEdgeMultiplicity`).
* A `κ`-edge coloring of the multigraph is a map `χ` from the edges, that is, from the positions
  of `es`, to `{1, …, κ}` that gives distinct colors to any two distinct edges with a common end
  (`IsMultiEdgeColoring`). Parallel edges have common ends, so they get distinct colors.
-/

@[expose] public section

namespace Vizing

variable {n : ℕ}

/-- No edge of the list `es` is a loop: the two ends of each edge are distinct. -/
def IsLoopless (es : List (Fin n × Fin n)) : Prop :=
  ∀ e ∈ es, e.1 ≠ e.2

/-- The degree of the vertex `v` in the multigraph with edge list `es`: the number of edges with
end `v`. -/
def multiDegree (es : List (Fin n × Fin n)) (v : Fin n) : ℕ :=
  es.countP fun e => e.1 = v ∨ e.2 = v

/-- The maximum degree `Δ` of the multigraph with edge list `es`: the largest degree of a vertex
(`0` if there is no vertex). -/
def multiMaxDegree (es : List (Fin n × Fin n)) : ℕ :=
  ((List.finRange n).map (multiDegree es)).foldr max 0

/-- The multiplicity of the vertices `u` and `v` in the multigraph with edge list `es`: the
number of edges whose ends are `u` and `v`. -/
def edgeMultiplicity (es : List (Fin n × Fin n)) (u v : Fin n) : ℕ :=
  es.countP fun e => s(e.1, e.2) = s(u, v)

/-- The maximum multiplicity `μ` of the multigraph with edge list `es`: the largest multiplicity
of the two ends of an edge (`0` if there is no edge). Two vertices that no edge joins have
multiplicity `0`, so this is the largest multiplicity of any two vertices. -/
def maxEdgeMultiplicity (es : List (Fin n × Fin n)) : ℕ :=
  (es.map fun e => edgeMultiplicity es e.1 e.2).foldr max 0

/-- **`κ`-edge coloring of a multigraph.** The map `χ` assigns to each edge `i` of the multigraph
with edge list `es` (the entry at position `i`) a color `χ i ∈ {1, …, κ}`, and any two distinct
edges with a common end receive distinct colors. -/
def IsMultiEdgeColoring (es : List (Fin n × Fin n)) (κ : ℕ) (χ : Fin es.length → ℕ) : Prop :=
  (∀ i, 1 ≤ χ i ∧ χ i ≤ κ) ∧
    ∀ i j, i ≠ j → (∃ v, v ∈ s((es.get i).1, (es.get i).2) ∧ v ∈ s((es.get j).1, (es.get j).2)) →
      χ i ≠ χ j

end Vizing
