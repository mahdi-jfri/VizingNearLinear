module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Sym2

/-!
# Graphs, their encoding, and edge colorings

This file defines the graph notions in the statement of Theorem 1.1 of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time*
(arXiv:2410.05240v3), Section 1 ("Introduction"):

> Given a simple undirected graph `G = (V, E)` on `n` vertices and `m` edges, as well as an
> integer `κ ∈ ℕ⁺`, a `κ`-edge coloring `χ : E → {1, 2, …, κ}` of `G` assigns a color `χ(e)` to
> each edge `e ∈ E` so that any two adjacent edges receive distinct colors.

How the definitions read the paper:

* A simple undirected graph on `n` vertices is a `SimpleGraph (Fin n)` of Mathlib: its vertices
  are `0, …, n - 1`, and its edges are unordered pairs of distinct vertices (`G.edgeSet`).
  Isolated vertices are allowed: the paper says "any simple undirected graph".
* The algorithm reads the graph as a list of its edges (`IsEdgeList`): each edge appears once, as
  an ordered pair of its two ends in either order. The input of the program is
  `encodeGraph n es = n :: m :: u₁ :: v₁ :: ⋯ :: u_m :: v_m` for the list `es` of the edges
  `(u₁, v₁), …, (u_m, v_m)`. Every vertex and edge identifier is one word.
* Two edges are adjacent when they are distinct and share an end. A `κ`-edge coloring is a map
  `χ` from the edges to `{1, …, κ}` that gives adjacent edges distinct colors
  (`IsEdgeColoring`). It is a function on all of `Sym2 V`; only its values on edges matter.
-/

@[expose] public section

namespace Vizing

/-- The list `es` of ordered pairs lists the edges of `G`: each edge `{u, v}` of `G` is
`s(e.1, e.2)` for exactly one entry `e` of `es`, and every entry is an edge of `G`. -/
def IsEdgeList {n : ℕ} (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n)) : Prop :=
  (es.map fun e => s(e.1, e.2)).Nodup ∧
    ∀ x : Sym2 (Fin n), x ∈ G.edgeSet ↔ x ∈ es.map fun e => s(e.1, e.2)

/-- The input of the algorithm for a graph on `n` vertices with edge list `es`: the number of
vertices, the number of edges, then the two ends of each edge, in the order of `es`. -/
def encodeGraph (n : ℕ) (es : List (Fin n × Fin n)) : List ℕ :=
  n :: es.length :: es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]

/-- **`κ`-edge coloring** (Section 1). The map `χ` assigns to each edge `e` of `G` a color
`χ e ∈ {1, …, κ}`, and any two adjacent edges (distinct edges with a common end) receive distinct
colors. -/
def IsEdgeColoring {V : Type*} (G : SimpleGraph V) (κ : ℕ) (χ : Sym2 V → ℕ) : Prop :=
  (∀ e ∈ G.edgeSet, 1 ≤ χ e ∧ χ e ≤ κ) ∧
    ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → χ e ≠ χ f

end Vizing
