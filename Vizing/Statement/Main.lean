module

public import WordRAM.Model
public import WordRAM.Space
public import Vizing.Statement.Graph
public import Vizing.Statement.Multigraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Nat.Log

/-!
# The theorems: statements

This file states, over the machine of `WordRAM/Model.lean`, three results of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in
Near-Linear Time* (arXiv:2410.05240v3):

> **Theorem 1.1.** There is a randomized algorithm that, given any simple undirected graph
> `G = (V, E)` on `n` vertices and `m` edges with maximum degree `Δ`, finds a `(Δ + 1)`-edge
> coloring of `G` in `O(m log n)` time with high probability.

> **Theorem 3.1.** There is a randomized algorithm that, given a bipartite graph `G = (V, E)`
> with maximum degree `Δ`, returns a `Δ`-edge coloring of `G` in `Õ(m)` time with high
> probability.

> **Corollary C.1.** There are randomized algorithms that, given any undirected multigraph `G` on
> `n` vertices and `m` edges with maximum degree `Δ` and maximum edge multiplicity `μ`, in
> `O(m log Δ)` time, with high probability, output:
> 1. a `(Δ + 1)`-edge coloring of any simple graph `G` (Vizing's theorem for simple graphs);
> 2. a `(Δ + μ)`-edge coloring of any multigraph `G` (Vizing's theorem for multigraphs);
> 3. a `⌊3Δ/2⌋`-edge coloring of any multigraph `G` (Shannon's theorem for multigraphs).

Parts 1 and 2 of Corollary C.1 are stated here. Part 3 and Theorem B.1 (Shannon's theorem) are
not. Theorem A.1 (a `(Δ + μ)`-edge coloring of a multigraph in `O(m log n)` time) is not stated
either. Its proof combines Lemma A.10, in `O(m log Δ)` time, with Lemma A.11, and in a multigraph
`Δ` can be much larger than any power of `n`, so the proof gives `O(m (log Δ + log n))`, not
`O(m log n)` (see `corrections/paper.md`, "Theorem A.1, the time bound"). Part 2 of Corollary
C.1 is the paper's bound for multigraphs that its proof does give. The two bounds do not imply
each other: with `n = 2` and `2^k` parallel edges, `O(m log Δ)` is `O(m k)` and `O(m log n)` is
`O(m)`.

How the statements read the words of the paper:

* "A randomized algorithm": one program `P` of the word RAM. It may use `rand`, and a run reads
  the random bits `ω`, drawn from `coins` (independent fair bits). For Theorem 1.1 and
  Corollary C.1, `P` has no recursion (`Program.IsNonRecursive`; see the space below).
* The machine is the word RAM of `WordRAM/Model.lean`, at a word size of `Θ(log N)` bits for one
  fixed constant `c`, where `N = len + max + 2` (the length of the input, plus its largest number,
  plus two). For Theorem 1.1 and Corollary C.1 it is `linearWordSize c input`
  (`WordRAM/Space.lean`): the number of bits of `N`, plus `c`. For Theorem 3.1 it is
  `wordSize c input`: `c` times the number of bits of `N`. Vertex and edge identifiers are words,
  as in the standard word RAM, and each operation on words costs one step.
* "Given any simple undirected graph `G` on `n` vertices": `G : SimpleGraph (Fin n)`, read by the
  program as `encodeGraph n es` for a list `es` of its edges in any order (`IsEdgeList`). `m` is
  the number of edges, `G.edgeFinset.card`, and `Δ` is `G.maxDegree`. "Bipartite" is Mathlib's
  `G.IsBipartite` (`G` has a proper vertex coloring with two colors); the program is not given
  the two sides.
* "Given an undirected multigraph": the list `es` of its edges, loopless (`IsLoopless`), read by
  the program as `encodeGraph n es`. `m` is the length of `es`, `Δ` is `multiMaxDegree es` and `μ`
  is `maxEdgeMultiplicity es` (`Vizing/Statement/Multigraph.lean`).
* "Finds a `κ`-edge coloring of `G`": the run halts, and its output is the list of the colors of
  the edges of `es`, in the order of `es`, under a `κ`-edge coloring of `G` (`IsEdgeColoring`,
  `IsMultiEdgeColoring`).
* "In `O(f)` time": within `K · (f + 1)` steps for a constant `K`. The `+ 1` is the constant work
  that every run does, also for a graph with no edges. Logarithms are `Nat.log 2`, the floor of
  `log₂`; the base and the rounding change only `K`. `Õ(m)` is `O(m · (log n)^k)` for a constant
  `k`, as in the paper ("we use `Õ(f) := O(f polylog(n))`", footnote 1); the exponent `k` is fixed
  with the program. `O(m log Δ)` is `O(m · (log Δ + 1))`: for `Δ ≥ 2` the two are the same, and
  for `Δ ≤ 1` the program still reads its input.
* "With high probability": with probability at least `1 - n^{-d}`, for every constant `d`. The
  program does not depend on `d`; the constant `K` of the time bound may. The statements write
  `max n 2` for `n`: for `n ≤ 1` the bound `1 - n^{-d}` is `0` in `ℝ≥0∞` (`0⁻¹ = ⊤`, `1⁻¹ = 1`),
  and would ask nothing of a graph with at most one vertex; with `max n 2` the program must
  succeed there with probability at least `1 - 2^{-d}` for every `d`. The paper chooses its
  constants this way in the proof of Lemma 10.4: "we can make the constant in `Θ(1)` arbitrarily
  large without changing the asymptotic runtime of the algorithm".
* The event of high probability is that the run halts with a correct coloring within the time
  bound (`ColorsWithin`, `MultiColorsWithin`). The statements say nothing about the other runs.

**Space.** The theorems of the paper bound the time only. The paper bounds the space of its data
structures, in the text: it implements them with hashmaps "in order to get good space complexity
and running time simultaneously" (Section 5, "A Remark on Randomization"), and each of them "can be
implemented with `O(m)` space" (Section 9). The statements of Theorem 1.1 and Corollary C.1 add
this to the time bound, for the whole run: the program runs in space `O(n + m)`, which is `O(m)`
for Corollary C.1, whose graphs have no isolated vertex, so that `n ≤ 2m`. This is stronger
than what the paper writes, which is about the data structures only. `README.md`, "Space", says
why the rest of the algorithm fits. It is stated with the two definitions of
`WordRAM/Space.lean`:
* every address is a word, so a run at the word size `linearWordSize c input` reaches at most
  `2 ^ (c + 1) * N` memory cells, and `N ≤ n + 3m + 4` for the input `encodeGraph n es`;
* the program has no recursion, so its call stack, which the model keeps outside memory, holds at
  most one frame of each procedure, and a frame has a number of registers fixed by the program.

The bound of Theorem 1.1 has `n` because its graph may have isolated vertices: the sets
`miss(u) ∩ [deg(u) + 1]` of Section 9 have between `n` and `2m + n` elements in all, which is
`O(m)` only when `n = O(m)`.
Theorem 3.1 has no space bound. The paper does not discuss the space of Section 3, and its proof of
Lemma 3.2 runs `Θ(log n)` copies of Algorithm 1 in parallel, each of which needs its own view of
the coloring.

Corollary C.1 has one assumption that its words do not have, because the paper's proof does not
give the words (see `corrections/paper.md`, "Corollary C.1, isolated vertices"): **the graph has
no isolated vertex.** The time bound `O(m log Δ)` does not grow with `n`, but the failure
probability `n^{-d}` must shrink with `n`, and isolated vertices make `n` as large as one likes
for the same `m` and `Δ`. The proof
bounds the failure probability in terms of `m`, so it needs `n` bounded by `m`: it uses `m ≥ n`
(Lemma C.4: "as `λ = m/Δ^{2c}` and `m ≥ n`"), and its bound `exp(-Θ(m log n / n))` in Lemma C.2
is `1/poly(n)` only when `m = Ω(n)`. The weaker assumption that every vertex has an edge (so
`n ≤ 2m`) is enough for the proof, with other constants, and keeps forests and matchings, which
`m ≥ n` would exclude. Theorems 1.1 and 3.1 need no such assumption: their time bounds have a
factor `log n`.
-/

@[expose] public section

namespace Vizing

open WordRAM
open scoped ENNReal

/-- The random bits `ω` for which program `P`, at word size `w`, halts on the edge list `es` of
the simple graph `G` within `T` steps, with the colors of the edges of `es`, in the order of `es`,
under a `κ`-edge coloring of `G`. -/
def ColorsWithin (w : ℕ) (P : Program) {n : ℕ} (G : SimpleGraph (Fin n))
    (es : List (Fin n × Fin n)) (κ T : ℕ) : Set (ℕ → Bool) :=
  {ω | ∃ out cost, RunsTo w P (encodeGraph n es) ω out cost ∧
    (∃ χ : Sym2 (Fin n) → ℕ, IsEdgeColoring G κ χ ∧ out = es.map fun e => χ s(e.1, e.2)) ∧
    cost ≤ T}

/-- The random bits `ω` for which program `P`, at word size `w`, halts on the multigraph with
edge list `es` within `T` steps, with the colors of the edges of `es`, in the order of `es`, under
a `κ`-edge coloring of the multigraph. -/
def MultiColorsWithin (w : ℕ) (P : Program) {n : ℕ} (es : List (Fin n × Fin n)) (κ T : ℕ) :
    Set (ℕ → Bool) :=
  {ω | ∃ out cost, RunsTo w P (encodeGraph n es) ω out cost ∧
    (∃ χ : Fin es.length → ℕ, IsMultiEdgeColoring es κ χ ∧ out = List.ofFn χ) ∧ cost ≤ T}

/-- **Theorem 1.1** (Section 1), in space `O(n + m)` (see the module docstring). There are a word
size constant `c` and one program `P` without recursion such that for every constant `d` there is a
constant `K` with the following property. For every simple graph `G` on `n` vertices and every list
`es` of its edges, with probability at least `1 - n^{-d}` over the random bits (`n` read as
`max n 2`), `P` halts on `encodeGraph n es`, at word size `linearWordSize c`, with a
`(Δ + 1)`-edge coloring of `G` within `K · (m · log₂ n + 1)` steps. -/
def EdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, P.IsNonRecursive ∧ ∀ d : ℕ, ∃ K : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
      IsEdgeList G es →
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
          coins (ColorsWithin (linearWordSize c (encodeGraph n es)) P G es (G.maxDegree + 1)
            (K * (G.edgeFinset.card * Nat.log 2 n + 1)))

/-- **Theorem 3.1** (Section 3). There are a word size constant `c`, one program `P` and an exponent
`k` such that for every constant `d` there is a constant `K` with the following property. For every
bipartite graph `G` on `n` vertices and every list `es` of its edges, with probability at least
`1 - n^{-d}` over the random bits (`n` read as `max n 2`), `P` halts on `encodeGraph n es`, at word
size `wordSize c`, with a `Δ`-edge coloring of `G` within `K · (m · (log₂ n)^k + 1)` steps. -/
def BipartiteEdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, ∃ k : ℕ, ∀ d : ℕ, ∃ K : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
      G.IsBipartite → IsEdgeList G es →
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
          coins (ColorsWithin (wordSize c (encodeGraph n es)) P G es G.maxDegree
            (K * (G.edgeFinset.card * Nat.log 2 n ^ k + 1)))

/-- **Corollary C.1, part 1** (Appendix C), for graphs without isolated vertices, in space `O(m)`
(see the module docstring). There are a word size constant `c` and one program `P` without recursion
such that for every constant `d` there is a constant `K` with the following property. For every
simple graph `G` on `n` vertices in which every vertex has a neighbor, and every list `es` of its
edges, with probability at least `1 - n^{-d}` over the random bits (`n` read as `max n 2`), `P`
halts on `encodeGraph n es`, at word size `linearWordSize c`, with a `(Δ + 1)`-edge coloring of `G`
within `K · (m · (log₂ Δ + 1) + 1)` steps. -/
def SmallDegreeEdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, P.IsNonRecursive ∧ ∀ d : ℕ, ∃ K : ℕ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
      (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
          coins (ColorsWithin (linearWordSize c (encodeGraph n es)) P G es (G.maxDegree + 1)
            (K * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1)))

/-- **Corollary C.1, part 2** (Appendix C), for multigraphs without isolated vertices, in space
`O(m)` (see the module docstring). There are a word size constant `c` and one program `P` without
recursion such that for every constant `d` there is a constant `K` with the following property. For
every loopless multigraph on `n` vertices with edge list `es` in which every vertex has an edge,
with probability at least `1 - n^{-d}` over the random bits (`n` read as `max n 2`), `P` halts on
`encodeGraph n es`, at word size `linearWordSize c`, with a `(Δ + μ)`-edge coloring of the
multigraph within `K · (m · (log₂ Δ + 1) + 1)` steps. -/
def SmallDegreeMultigraphEdgeColoringStatement : Prop :=
  ∃ c : ℕ, ∃ P : Program, P.IsNonRecursive ∧ ∀ d : ℕ, ∃ K : ℕ,
    ∀ (n : ℕ) (es : List (Fin n × Fin n)), IsLoopless es → (∀ v, 0 < multiDegree es v) →
      1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        coins (MultiColorsWithin (linearWordSize c (encodeGraph n es)) P es
          (multiMaxDegree es + maxEdgeMultiplicity es)
          (K * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1)))

end Vizing
