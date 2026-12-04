# Corrections to *Vizing's Theorem in Near-Linear Time*

S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in
Near-Linear Time*, [arXiv:2410.05240v3](https://arxiv.org/abs/2410.05240v3).

The corrected copy of the paper is `paper/vizing-near-linear-corrected.pdf` in this repository.
Each correction there has a note marked F1, F2, …, in the order of the text, and the entries below
are in the same order.

## 1. Lemma 3.8, the while loop when `λ < 10Δ`

**Kind.** Proof gap.

**Where.** Section 3, proof of Lemma 3.8, analysis of the `while` loop of Algorithm 1
(`BipartiteExtension`, line 3).

**What is wrong.** The proof lets `T(k)` be the expected running time of the `while` loop starting
from `|Φ| + |C| = k`, sets `T(λ / (10Δ)) = O(1)`, derives `T(k) ≤ T(k + 1) + Õ(m / λ)` from
Lemmas 3.5 and 3.6, and concludes `T(0) ≤ (λ / (10Δ)) · Õ(m / λ) = Õ(m / Δ)`. That step drops the
ceiling on the required number of successful iterations `⌈λ / (10Δ)⌉`. When `1 ≤ λ < 10Δ`, the loop
guard `|Φ| + |C| < λ / (10Δ)` still holds at `k = 0`, so the loop must complete one successful
iteration. In this regime Lemma 3.6's bound `Õ(m / λ)` alone gives only `T(0) = Õ(m / λ)`, which
exceeds `Õ(m / Δ)` when `λ` is small, for example when `λ = 1` and `Δ = √n`.

**Fix.** Strengthen Lemma 3.6 so that each iteration of the `while` loop has expected cost
`O(min(m / λ, m / Δ))` (with `Õ(1)` time per edge in the data structures). In every iteration,
each characteristic path `P_u` or `P_v` starts at a vertex missing `c_u` or `c_v` and alternates
with `α` or `β`, so at least half of its edges (rounded up) have color `α` or `β`. By Claim 3.3,
at most `O(m / Δ)` edges have color `α` or `β` throughout the `while` loop. Thus
`|P_u| + |P_v| ≤ 2(N(α) + N(β)) = O(m / Δ)` deterministically for every sampled edge, where `N(c)`
is the number of edges of color `c`. Combining this deterministic
bound with the `17m / λ` average bound gives an expected cost of at most `17 · min(m / λ, m / Δ)`
per iteration. Since each iteration succeeds with probability at least `1/2` by Lemma 3.5, the
expected `while`-loop cost is at most `2 · ⌈λ / (10Δ)⌉ · 17 · min(m / λ, m / Δ)`. For `λ ≥ 10Δ`
we have `⌈λ / (10Δ)⌉ ≤ λ / (5Δ)`, so the `m / λ` branch gives `(34 / 5) · m / Δ`. For
`1 ≤ λ < 10Δ` we have `⌈λ / (10Δ)⌉ = 1`, so the `m / Δ` branch gives `34m / Δ`. Lemma 3.8 and all
later results in Section 3 are unchanged.

**Lean.** `Vizing.Bipartite.lemma_3_6` in `Vizing/Bipartite/WhileCost.lean`, and
`Vizing.Bipartite.lemma_3_8_whileExpCost` and `Vizing.Bipartite.lemma_3_8` in
`Vizing/Bipartite/ForAndTotal.lean`.

## 2. Lemma 3.8, the for loop

**Kind.** Proof gap.

**Where.** Section 3, proof of Lemma 3.8, analysis of the `for` loop of Algorithm 1
(`BipartiteExtension`, lines 22–32).

**What is wrong.** The proof says that because at most `O(m / Δ)` edges have color `α` or `β`
before line 22 (Claim 3.3), the `for` loop can be implemented in `Õ(m / Δ)` time deterministically
"in a straightforward manner". Walking each maximal `{α, β}`-alternating path `P*_u` edge by edge
does not meet this bound. When line 30 flips `P*_u` and sets `χ(u, v) ← β`, vertex `v` is not
missing `α` (otherwise line 25 would have colored `(u, v)` directly), so `v` starts some other
maximal `{α, β}`-path `Q_v`. Coloring `(u, v)` with `β` merges `P*_u`, `(u, v)`, and `Q_v` into one
path. Lines 31–32 remove an edge of `Φ'` only at the far end of `P*_u`, not at the far end of `Q_v`.
Because line 13 may orient edges of `Φ` in either direction across the bipartition, the far end of
`Q_v` can be the endpoint `u'` (missing `α`) of a later edge `(u', v') ∈ Φ'`. For a concrete
example, build a bipartite graph with bipartition `(L, R)` on `3k + 1` vertices: uncolored edges
`e_i = (u_i, v_i) ∈ Φ` for `1 ≤ i ≤ k`, with `u_i, a_i ∈ L` and `v_i ∈ R` for odd `i`, and
`u_i, a_i ∈ R` and `v_i ∈ L` for even `i`, joined by `2`-edge paths `v_i -α- a_i -β- u_{i+1}` for
`1 ≤ i < k`, plus a `β`-edge `(u_1, b_0)` and an `α`-edge `(v_k, b_k)` crossing `(L, R)`. Every
`e_i` has `α ∈ miss_χ(u_i)` and `β ∈ miss_χ(v_i)` with neither color missing at both ends. If the
`for` loop processes `e_1, …, e_k` in order, then in iteration `i` the path `P*_{u_i}` has length
`3i - 2` and ends at `b_0` (which is not incident to `Φ'`), so no edge is removed from `Φ'`. Across
`k = Θ(m / Δ)` iterations with `2k = O(m / Δ)` edges of colors `α` and `β`, naive path traversal
takes `∑_{i=1}^k (3i - 2) = Θ((m / Δ)²)` steps.

**Fix.** Keep the `{α, β}`-alternating paths in a data structure that flips a whole path and merges
two paths at their ends in `O(log n)` time. Specifically, extract the `O(m / Δ)` edges colored `α`
or `β` together with `Φ` onto their active vertices, and store each `{α, β}`-path as a union-find
component (union by size) whose root stores the two endpoints of the path and a lazy flip bit, with
relative parity bits on tree edges. Each iteration of the `for` loop finds the far end of `P*_u`,
toggles the flip bit of its component, and merges the components of `u` and `v` across `(u, v)` in
`O(log n)` time. After the loop, one pass over the extracted edges reads off their final colors in
`O((m / Δ) log n)` time. The total running time of the `for` loop is
`O((|Φ| + N(α) + N(β)) log n) = Õ(m / Δ)`. Lemma 3.8 and all later results in Section 3 are
unchanged.

**Lean.** `Vizing.Bipartite.lemma_3_8` in `Vizing/Bipartite/ForAndTotal.lean` (model), and
`Vizing.Sec3.pathUFRunForLoop` and `Vizing.Sec3.pathUFRunForLoop_meetsO` in
`Vizing/Sec3Prog/PathUFForLoop.lean`, wired into `Vizing.Sec3.alg1ForLoop` and
`Vizing.Sec3.alg1ForLoop_meetsO` in `Vizing/Sec3Prog/Alg1ForLoop.lean`.

## 3. Lemma 3.2, copies in parallel

**Kind.** Missing proof.

**Where.** Section 3, end of the proof of Lemma 3.2 (immediately after the proof of Lemma 3.8).

**What is wrong.** To turn the expected `Õ(m / Δ)` bound of Lemma 3.8 into a high-probability
bound, the paper says to run Algorithm 1 "in parallel `Θ(log n)` times and use the coloring of
whichever one finishes first (and terminate the rest at that point)". Two steps are left out.
First, each copy mutates the coloring `χ` and the auxiliary color counts, so parallel copies cannot
share one mutable state without interfering with one another. Second, a single batch of
`Θ(log n)` copies with a fixed constant achieves failure probability `n^{-c}` for one fixed `c`,
whereas high probability (`1 - n^{-d}` for every `d` with one program independent of `d`, see
`README.md`, "With high probability") requires retrying batches when a batch exceeds its cutoff.

**Fix.** Give each copy an isolated overlay view of `χ` and the color counts that records only the
`O(m / Δ)` changes made by that copy, leaving the shared base coloring untouched until a copy wins.
Run a batch of `r = 3(⌊log₂(max(n, 2))⌋ + 1)` independent copies in lockstep up to a per-copy step
cutoff just above twice the expected cost of Lemma 3.8. By Markov's inequality, each copy finishes
within the cutoff with probability at least `1/2`, so the whole batch fails with probability at
most `2^{-r} ≤ (max(n, 2))^{-3}` and runs in `O(r · (m / Δ) · polylog(n)) = Õ(m / Δ)` time. When a
copy finishes, copy its overlay onto `χ`, clear the scratch arrays, and return. If no copy finishes
within the cutoff, clear the scratch arrays and repeat with a fresh batch. Within `d` batches, the
failure probability is at most `(max(n, 2))^{-3d} ≤ (max(n, 2))^{-d}` and the total time is
`O(d · (m / Δ) · polylog(n)) = Õ(m / Δ)`, using one program independent of `d`. Lemma 3.2 and
Theorem 3.1 are unchanged.

**Lean.** `Vizing.Bipartite.lemma_3_2_singleRun`, `Vizing.Bipartite.lemma_3_2_copies`, and
`Vizing.Bipartite.lemma_3_2` in `Vizing/Bipartite/Lemma32.lean` (model); `Vizing.Sec3.lemma32Batch`
in `Vizing/Sec3Prog/Lemma32Batch.lean`, and `Vizing.Sec3.lemma32Prog`,
`Vizing.Sec3.lemma32Prog_meetsP`, and `Vizing.Sec3.lemma32Prog_Lemma32MeetsP` in
`Vizing/Sec3Prog/Lemma32Prog.lean`.

## 4. Proposition 5.6, with high probability

**Kind.** Proof gap.

**Where.** Section 5.2, "A Remark on Randomization", immediately after Proposition 5.6.

**What is wrong.** Proposition 5.6 cites [DietzfelbingerH90] for a dynamic dictionary that, given a
parameter `k`, handles `k` operations in `O(k)` space and `O(1)` worst-case time per operation with
probability at least `1 - O(1 / k^7)`. The remark immediately after it claims that this gives
`O(1)` time per query across the entire algorithm "with high probability". Three gaps appear when
`k = Θ(m)`. First, the exponent `7` in `O(1 / k^7)` is fixed and does not give failure probability
`n^{-d}` for arbitrary constants `d`. Second, in Theorem 1.1 a graph can have isolated vertices and
`m` much smaller than `n`, so `O(1 / m^7)` is not even `1 / poly(n)`. Third, Proposition 5.6 bounds
`k` operations, whereas Theorem 1.1 makes `O(m log n)` operations over its whole run.

**Fix.** Keep a single restarting dictionary of capacity `k = max(16m + c, k_min)` for the entire
run, where `k_min` is a fixed constant large enough that one attempt of Proposition 5.6 fails with
probability at most `1/8`. Partition the dictionary calls into phases of at most `k / 2`
operations. If any operation exceeds its constant step budget, discard the hash table and rebuild
it with fresh random bits from a dense list of its current entries. Also rebuild cleanly at the end
of each phase of `k / 2` operations. Because the algorithm's sequence of operations does not depend
on the dictionary's random bits, each attempt fails with conditional probability at most
`p = min(1/8, C / k^7)`. Over `R` attempts, incurring at least `F` failures has probability at most
`C(R, F) · p^F`. For Theorem 1.1 (`P = O(log n)` phases), allowing `R = 2P + 2d(⌊log₂ n⌋ + 1)`
attempts makes the probability of fewer than `P` successes at most
`(4p)^{d(⌊log₂ n⌋ + 1)} ≤ (1/2)^{d(⌊log₂ n⌋ + 1)} ≤ n^{-d}` at total cost `O(d m log n)`. For
Corollary C.1 (no isolated vertices, so `n ≤ 2m ≤ 2k`), allowing `R = 2P + R_extra(d)` attempts
(where `R_extra(d)` depends only on `d`) uses `p ≤ C / k^7 = O(n^{-7})` to get failure probability
at most `n^{-d}` at total cost `O((P + d) m) = O(d m log Δ)`. See `README.md`, "The dictionaries"
and "With high probability". No later statement changes.

**Lean.** `Vizing.proposition_5_6` in `Vizing/Dict/Prop56.lean`, `Vizing.Dict.restart_theorem_1_1`
and `Vizing.Dict.restart_corollary_C_1` in `Vizing/Dict/Restart.lean`, and
`Vizing.DictWrap.rdict_multi_theorem_1_1` and `Vizing.DictWrap.rdict_multi_corollary_C_1` in
`Vizing/DictWrap/OneSession.lean`.

## 5. The Euler partition, the degree bound

**Kind.** Algorithm mistake.

**Where.** Section 6, proof of Theorem 6.1; Section 10, proof of Lemma 10.4; Appendix A, proof of
Lemma A.10.

**What is wrong.** All three proofs claim that an Euler partition splits a general graph `G` of
maximum degree `Δ` into two edge-disjoint subgraphs `G_1` and `G_2` with `Δ(G_i) ≤ ⌈Δ / 2⌉`. This
is false for non-bipartite graphs. Take the triangle `G = K_3` (`Δ = 2`, `m = 3`): any partition of
its `3` edges into `G_1` and `G_2` puts at least `2` edges in one subgraph, and any `2` edges of
`K_3` share a vertex, so `max(Δ(G_1), Δ(G_2)) = 2 > 1 = ⌈2 / 2⌉`. More generally, no edge partition
of any `2k`-regular graph with an odd number of edges (such as `K_{2k+1}` for odd `k`) can satisfy
`Δ(G_i) ≤ k`: if both halves had maximum degree at most `k`, every vertex would have degree `k` in
each half, forcing `m = 2|E(G_1)|` to be even.

**Fix.** On a general loopless graph (or multigraph), an Euler partition guarantees
`deg_{G_i}(v) ≤ ⌈deg_G(v) / 2⌉` for every odd-degree vertex `v` and
`deg_{G_i}(v) ≤ ⌊deg_G(v) / 2⌋ + 1` for every vertex `v` with `deg_G(v) > 0`, giving
`Δ(G_i) ≤ ⌊Δ / 2⌋ + 1` whenever `Δ > 0`. On bipartite graphs every Eulerian tour has even length,
so `Δ(G_i) ≤ ⌈Δ / 2⌉` still holds and Theorem 3.1 is unaffected. Because `⌊Δ / 2⌋ + 1 = Δ` when
`Δ = 2`, stop the Euler-partition recursion at the base case `Δ(H) ≤ 2`, where `H` is a union of
paths and cycles and can be `(Δ(H) + 1)`-edge colored directly in `O(m(H) + 1)` time. For
`Δ(H) ≥ 3`, recurse on `G_1` and `G_2` with their own maximum degrees `Δ(G_i) ≤ ⌊Δ(H) / 2⌋ + 1`.
Combining the two colorings uses `Δ(G_1) + Δ(G_2) + 2 ≤ 2⌊Δ(H) / 2⌋ + 4 ≤ Δ(H) + 4` colors in
simple graphs (and at most `Δ(H) + μ(H) + 3` colors in multigraphs), so uncolor the `s ≤ 3`
smallest color classes instead of `2`. Because `Δ(G_1) + Δ(G_2) ≥ Δ(H)` and
`Δ(G_i) ≤ ⌊Δ(H) / 2⌋ + 1`, every non-base child satisfies `3Δ(H) ≤ 8Δ(G_i)`, so the uncolored edges
from the children and the `s ≤ 3` uncolored classes total at most `7⌈m(H) / Δ(H)⌉ = O(m(H) / Δ(H))`.
For the analysis, the degree upper bound `Δ̂_d = ⌊(Δ - 2) / 2^d⌋ + 2` at depth `d` reaches `2` in
`⌊log₂(Δ - 2)⌋ + 1 ≤ ⌈log₂ Δ⌉` levels, keeping the same recursion depth and asymptotic bounds in
Theorem 6.1, Lemma 10.4, and Lemma A.10.

**Lean.** Counterexamples: `Vizing.not_exists_ceil_half_partition_K3` and
`Vizing.not_exists_ceil_half_partition_of_even_regular_odd_edges` in `Vizing/Graph/Subgraph.lean`.
Partition bound: `Vizing.eulerPartitionModel_spec` in `Vizing/Graph/EulerModel.lean`. Recursion
bounds: `Vizing.deltaHat`, `Vizing.eulerExactDepth`, `Vizing.child_maxDeg_lower_bound`, and
`Vizing.euler_uncolored_bound` in `Vizing/Final/EulerColorArith.lean`, and `Vizing.eulerColor` and
`Vizing.lemma_10_4_model` in `Vizing/Final/EulerColor.lean`.

## 6. `Prune-Vizing-Fans`, Case 3

**Kind.** Algorithm mistake.

**Where.** Section 7.1, description of `Prune-Vizing-Fans`, third case (when the first intersecting
leaf `w` of `F_i` is also a leaf of some `F_j ∈ ℱ`).

**What is wrong.** After rotating `F_i` and `F_j` so that `(u_i, w)` and `(u_j, w)` are uncolored,
the algorithm creates the u-fan `f = (w, u_i, u_j, β, α)` for an arbitrary
`β ∈ miss_χ(w) \ C_U(w)`. Definition 5.1 requires a u-fan's two colors to be distinct (`β ≠ α`),
which this choice does not guarantee. For a minimal counterexample, take a `3`-vertex path
`u_1 - w - u_2` with both edges uncolored, `α`-primed u-edges `e_1 = (u_1, w, α)` and
`e_2 = (u_2, w, α)` in `U`, and `α ∈ miss_χ(w)`. Since `α ∉ C_U(w)`, picking `β = α` is allowed by
the text and produces `(w, u_1, u_2, α, α)`, violating Definition 5.1.

**Fix.** After rotating `F_i` and `F_j` and removing `e_i` and `e_j` from `U`, query
`Missing-Color_U(w)` for a color `β ∈ miss_χ(w) \ C_U(w)`. If `β ≠ α`, add the valid u-fan
`f = (w, u_i, u_j, β, α)` to `U` as written. If `β = α`, then `α` is missing at both `u_i` and `w`
and belongs to neither `C_U(u_i)` nor `C_U(w)` (because `e_i` and `e_j` have been deleted), so set
`χ(u_i, w) ← α` directly and remove `F_j` from `ℱ`. This extends `χ` to one more edge, preserves
separability of `U`, uses only the Section 5.2 `Missing-Color_U` interface, and satisfies the same
potential change as Cases 1 and 2 (removing two u-edges from `E_α(U)` and coloring one edge).
Lemmas 7.1, 7.2, 7.3, and 7.4 and Lemma 6.2 are unchanged.

**Lean.** `Vizing.EdgeGraph.pruneStep` and `Vizing.EdgeGraph.pruneVizingFans` in
`Vizing/ConstructUFans/PruneDefs.lean`, and `Vizing.EdgeGraph.lemma_7_1`,
`Vizing.EdgeGraph.lemma_7_2`, `Vizing.EdgeGraph.lemma_7_3`, and `Vizing.EdgeGraph.lemma_7_4` in
`Vizing/ConstructUFans/Prune.lean`.

## 7. `Update-Path`, a path that is already maximal

**Kind.** Algorithm mistake.

**Where.** Section 7.2, Algorithm 5 (`Update-Path`), lines 1–2.

**What is wrong.** At the start of round `L`, `Reduce-U-Edges` increments `L` and calls
`Update-Path(F)` for each `F ∈ ℱ`. Lines 1–2 set `P_F ← Vizing-Path(F)_{≤ |P_F| + 1}` and take
`(x, y)` to be the `L`-th edge of `P_F`. This assumes `Vizing-Path(F)` always has length at least
`L`, which can fail for `L ≥ 4` because an earlier call `Update-Path(F'')` in the same round can
shorten `Vizing-Path(F)` to length `L - 1` without removing `F` from `ℱ`. For a counterexample at
`L = 4`, suppose `P_F` is the `3`-edge path `u -c- v_2 -α- w_1 -c- x` (with `x ∉ F`) followed by an
`α`-edge `(x, y)`, and suppose another fan `F'' ∈ ℱ` has `3`-edge prefix
`u'' -c''- v''_2 -α- b -c''- y` (with `c'' ≠ c` and `c'' ∈ miss_χ(x)`) followed by the same
`α`-edge `(y, x)`. At the start of round `4`, `(x, y) ∉ S`. If `Update-Path(F'')` runs first, it
appends `(y, x)` to `P_{F''}` and reaches its end at `x`, triggering Case 3 (lines 21–29). Then
`Vizing(F'')` flips `(y, x)` from `α` to `c''`, placing `α ∈ miss_χ(x)`. Because `x ∉ F`, line 27
leaves `F ∈ ℱ`. When `Update-Path(F)` runs next, `Vizing-Path(F)` now ends at `x` with length
`3 = |P_F| < 4 = L` and has no `L`-th edge. (A Case 2 collision on `(x, y)` similarly uncolors
`(x, y)` without removing `F`.)

**Fix.** At the entry to `Update-Path(F)`, check whether `P_F` is already maximal (that is,
`|P_F| = |Vizing-Path(F)|`). If so, skip lines 1–20 and run Case 3 (lines 22–29) directly on `P_F`:
activate `Vizing(F)`, remove `F` from `ℱ` and `e_F` from `U`, remove `P_F` from `S`, and delete any
damaged u-component or fan containing the endpoint `y` of `P_F`. Otherwise `Vizing-Path(F)` has an
`L`-th edge `(x, y)` and the procedure continues at line 1 as written. Invariants 7.5 and 7.6,
Lemmas 7.7, 7.8, and 7.9, Claim 7.10, and Lemma 7.13 are unchanged.

**Lean.** `Vizing.updatePath` in `Vizing/ConstructUFans/UpdatePath.lean`, and
`Vizing.updatePath_spec` and `Vizing.lemma_7_7` in `Vizing/ConstructUFans/UpdatePathInv.lean`.

## 8. `Update-Path`, Case 1

**Kind.** Algorithm mistake.

**Where.** Section 7.2, Algorithm 5 (`Update-Path`), lines 5–12 (Case 1).

**What is wrong.** When the `L`-th edge `(x, y)` of `P_F` already lies in `P_{F'}` in the same
orientation, lines 6–10 let `(z, x)` and `(z', x)` be the edges preceding `(x, y)` in `P_F` and
`P_{F'}`, set `χ(z, x) ← ⊥` and `χ(z', x) ← ⊥`, and call `Vizing(F)` and `Vizing(F')`
(Algorithm 3). At `L ≥ 4`, `(x, y)` can be the second edge of `P_{F'}` (while it cannot be the
second edge of `P_F` at `L = 2`, because `F` and `F'` are vertex-disjoint). When `(x, y)` is the
second edge of `P_{F'}`, vertex `x` is the leaf `v'_{j'+1}` of `F'` (where `c'_{j'} = c'_{k'}` is
the repeated color) and `(z', x) = (u', v'_{j'+1})` is the first edge of `P_{F'}` and also an edge
of the fan `F'`. Uncoloring `(u', v'_{j'+1})` on line 8 violates condition 3 of Definition 4.1 for
`F'` and puts `c'_{k'} = c'_{j'}` into `miss_χ(u')`. Calling Algorithm 3 (`Vizing(F')`) literally
then enters the trivial-fan branch (lines 1–3 of Algorithm 3), which sets `χ(u', v'_i) ← c'_i` for
all `i ∈ [k']`. That recolors `(z', x) = (u', v'_{j'+1})` with `c'_{j'+1}`, destroying the u-fan
`(x, z, z', β, α)` that line 12 attempts to add.

**Fix.** Replace lines 9–10 with a helper that checks whether the uncolored edge `(z', x)` is the
first edge `(u', v'_{j'+1})` of `Vizing-Path(F')`. When it is, activate only the trivial prefix fan
`F'_{≤ j'} = (u', α), (v'_1, c'_1), …, (v'_{j'}, c'_{j'})` by rotating its edges and setting
`χ(u', v'_{j'}) ← c'_{j'}` (which is valid because `c'_{j'}` became missing at `u'` when
`(u', v'_{j'+1})` was uncolored). This extends `χ` to `(u', v'_1)` without touching `(z', x)`,
keeps `(z', x)` uncolored with `α ∈ miss_χ(u') = miss_χ(z')`, and leaves `(x, z, z', β, α)` a valid
u-fan. Otherwise call `Vizing(F')` as written (and similarly for `F`). Invariant 7.5, Lemmas 7.7
and 7.9, Claim 7.10, and Lemma 7.13 are unchanged.

**Lean.** `Vizing.vizingAt` in `Vizing/ConstructUFans/UpdatePath.lean`, and
`Vizing.vizingAt_case1_step` in `Vizing/ConstructUFans/UpdatePathStep.lean`.

## 9. Claim 7.11

**Kind.** Statement mistake.

**Where.** Section 7.2, Claim 7.11 and its proof.

**What is wrong.** Claim 7.11 states that the total time spent in calls to `Update-Path` during
`Reduce-U-Edges` is at most `O(Δ λ_α) + O(1) · ∑_{F ∈ ℱ*} L_F`, where `ℱ*` is the set of Vizing
fans removed from `ℱ` before `Reduce-U-Edges` terminates and `L_F` is the round when `F` is
removed. The proof sums only over `F ∈ ℱ*` and omits the `O(1)`-time calls made in every round on
each surviving fan `F ∈ ℱ_rem := ℱ_init \ ℱ*`. For a counterexample, take `Δ = 3` and `λ_α = 2k`
fans: suppose `k - 1` fans are removed in round `L = 1`, `1` fan is removed in round `L = M` (with
`M ≫ k`), and the remaining `k` fans survive through all `M` rounds (so `Reduce-U-Edges` stops
after round `M`, when `|ℱ| = k = λ_α / 2`). Then `∑_{F ∈ ℱ*} L_F = (k - 1) + M`, so the stated
bound is `O(k + M)`, whereas the `k` surviving fans incur `k M` calls to `Update-Path`, taking
`Ω(k M)` time.

**Fix.** Include the surviving fans in the bound. Letting `L_end` be the final round number and
`ℱ_rem` be the set of fans still in `ℱ` at termination, each `F ∈ ℱ*` costs at most `O(Δ + L_F)`
and each `F ∈ ℱ_rem` makes at most `L_end` non-removing calls of `O(1)` time each (Claim 7.10).
This gives total `Update-Path` time at most
`O(Δ |ℱ*|) + O(1) · ∑_{F ∈ ℱ*} L_F + O(1) · |ℱ_rem| · L_end` (explicitly
`(4Δ + 16)|ℱ*| + 8 ∑_{F ∈ ℱ*} L_F + 4|ℱ_rem| L_end ≤ (4Δ + 16)λ_α + 8λ_α L_end`). Because Claim
7.12 bounds `L_end` itself (not only `L_F` for `F ∈ ℱ*`), substituting Claim 7.12 still gives
`O(m_α + Δ λ_α)` in Lemma 7.13. Lemma 7.13 and all later results are unchanged.

**Lean.** `Vizing.claim_7_11` and `Vizing.lemma_7_13` in `Vizing/ConstructUFans/ReduceTime.lean`.

## 10. Claim 7.12

**Kind.** Degenerate case.

**Where.** Section 7.2, Claim 7.12 and its proof.

**What is wrong.** Claim 7.12 states that `L_F ≤ O(m_α / λ_α)` for every `F ∈ ℱ*`, and its proof
asserts `L_max ≤ 8(m_α + 4) / λ_α`, then derives `L_max ≤ 6 m_α / λ_α + 12`. Three small issues
occur. First, when `m_α = 0` (no edge initially has color `α`) and `λ_α ≥ 1`, any non-trivial fan
still runs at least round `L = 1`, so `L_F ≥ 1` while `m_α / λ_α = 0`, falsifying
`L_F ≤ O(m_α / λ_α)`. Second, the proof bounds the number of `α`-edges in a path of length `k` by
`⌊k / 2⌋ ≥ k / 3`, which fails at `k = 1` (`⌊1 / 2⌋ = 0 < 1 / 3`). Third, `L_max` is the value of
`L` at the start of the final round (before incrementing `L`), whereas `L_F` can equal
`L_end = L_max + 1`.

**Fix.** State and prove the bound with an additive constant: `λ_α · L_end ≤ 6 m_α + 7 λ_α`, so
`L_F ≤ L_end ≤ 6 m_α / λ_α + 7 = O(m_α / λ_α + 1)` whenever `λ_α > 0`. For `L_end ≤ 1` the bound
holds directly (`λ_α · L_end ≤ λ_α ≤ 7 λ_α`). For `L_end ≥ 2`, at the start of the final round we
have `L_max = L_end - 1 ≥ 1` and `|ℱ| > λ_α / 2`. If `L_max = 1` then `L_end = 2 ≤ 7`, and if
`L_max ≥ 2` then `⌊L_max / 2⌋ ≥ L_max / 3` holds, so the path-packing inequality gives
`(λ_α / 2) · L_max ≤ 3(m_α + 2λ_α)` (in fact `m'_α ≤ m_α + λ_α` since each fan removal adds at
most one `α`-edge), yielding `λ_α · L_end = λ_α(L_max + 1) ≤ 6 m_α + 7 λ_α`. In Lemma 7.13, when
`λ_α ≥ 1` we have `Δ ≥ 1`, so `λ_α · O(m_α / λ_α + 1) = O(m_α + λ_α) = O(m_α + Δ λ_α)`. Lemma
7.13 and all later results are unchanged.

**Lean.** `Vizing.claim_7_12` and `Vizing.lemma_7_13` in `Vizing/ConstructUFans/ReduceTime.lean`.

## 11. `Prime-U-Fans`

**Kind.** Algorithm mistake.

**Where.** Section 8.1, Algorithm 7 (`Prime-U-Fans`), lines 13–15.

**What is wrong.** Lines 13–15 flip the three alternating paths `P_u`, `P_v`, and `P_w`, remove `f`
and any damaged u-fans from `U`, and insert `f' = (u, v, w, α', β')` into `U` and `Φ`. Two bugs
occur. First, `P_v` and `P_w` are both maximal `{β', δ}`-alternating paths starting at vertices
missing `δ`, so `P_v` can end at `w`, in which case `P_v` and `P_w` are the same path in opposite
directions. Flipping `P_v` and then flipping `P_w` cancels the flip, leaving `β'` still incident
to `v` and `w` and violating Lemma 8.3 (that `f'` is `{α, β}`-primed). For a minimal example, let
`(v, w)` be an edge of color `β'` with `δ ∈ miss_χ(v) ∩ miss_χ(w)`: then `P_v = P_w = [(v, w)]`,
and flipping twice leaves `χ(v, w) = β'`. Second, suppose `|P_u| = 0` (meaning `α' ∈ miss_χ(u)`
already, and similarly `|P_v| = 0` or `|P_w| = 0`), and another u-fan `g ∈ U \ {f}` contains `u` with
`c_g(u) = α'`. Flipping the empty path `P_u` changes no edge and therefore does not damage `g`, so
line 14 leaves `g ∈ U`. Line 15 then inserts `f'` with `c_{f'}(u) = α'`, violating condition 2 of
separability (Definition 5.3).

**Fix.** Two changes to lines 13–15 repair both bugs. First, check whether `P_v` ends at `w`. If
so, flip `P_v` once and do not flip `P_w` again. Then `P_u`, `P_v`, and (when `P_v ≠ P_w`) `P_w`
are edge-disjoint (because `α' ≠ β'` and `{α', γ} ≠ {β', δ}`), so flipping them puts
`α' ∈ miss_χ(u)` and `β' ∈ miss_χ(v) ∩ miss_χ(w)`. Second, before inserting `f'`, query
`Find-Component_U` at `(u, α')`, `(v, β')`, and `(w, β')` and delete any existing u-fan
`g ∈ U \ {f}` found there (which cannot lie in `Φ` because line 12 checked that `u, v, w` are in no
u-fan of `Φ`). Each vertex `x ∈ {u, v, w}` either has `|P_x| ≥ 1` (damaging at most one u-fan at
the far endpoint of `P_x`) or `|P_x| = 0` (deleting at most one conflicting u-fan at `x`), so the
net decrease in `|U|` per successful iteration is still at most `3` (since `f` is replaced by `f'`),
and the extra work is `O(1)`. Lemma 8.3, Claim 8.2, and all later results in Section 8 hold.

**Lean.** `Vizing.EdgeGraph.primeUFansStepK` in `Vizing/ColorUFans/PrimeStep.lean`,
`Vizing.EdgeGraph.primeUFansStep` in `Vizing/ColorUFans/Prime.lean`, and
`Vizing.Sec8Prog.primeStepProg` and `Vizing.Sec8Prog.primeStepProg_omeets` in
`Vizing/Sec8Prog/PrimeStepProg.lean`.

## 12. Claim 8.2 and Lemma 8.8

**Kind.** Statement mistake.

**Where.** Section 8.1, Claim 8.2 and Lemma 8.8; Section 8, Algorithm 6 (`Color-U-Fans`, line 1)
and Algorithm 7 (`Prime-U-Fans`, line 2).

**What is wrong.** In Algorithm 7, line 2 loops `while |Φ| < λ / (48Δ)`. Claim 8.2 asserts that
`|U| ≥ (1 - 1 / (2Δ)) λ` throughout `Prime-U-Fans`, arguing that the loop makes at most
`λ / (48Δ)` successful iterations. When `1 ≤ λ < 48Δ` (which occurs in Lemma 10.5 when `λ` drops to
`O(log n)` while `Δ` is larger), the loop still runs until `|Φ| = 1`, which removes up to `3`
other u-fans from `U` at termination (or up to `6` under Lemma 5.4's looser bound). For a
counterexample, take `λ = 10` and `Δ = 100`: a single successful iteration that damages `1` other
u-fan reduces `|U|` to `9 < 9.95 = (1 - 1 / 200) · 10`, falsifying Claim 8.2. In Algorithm 6,
running `Δ / 2` unconditional iterations when `λ_0 < 96Δ` can shrink `|U|` to `o(λ_0)` or empty `U`
completely, causing `Prime-U-Fans` to sample from an empty set or spend `128m / |U| ≫ m / λ_0` per
iteration. Lemma 8.8's `O(m log n / Δ)` time bound also fails when `λ ≪ Δ / log n`, because even
one iteration of `Prime-U-Fans` takes `Θ(m / λ)` time.

**Fix.** Keep Algorithm 7 unchanged and make two small adjustments. First, add the hypothesis
`λ ≥ 48Δ` to Claim 8.2 so its bound holds through termination. Before termination, the loop guard
`|Φ| < ⌈λ / (48Δ)⌉` already implies `48Δ |Φ| < λ`, which gives `|U| ≥ (1 - 1 / (2Δ)) λ` for every
`λ ≥ 1`, so Lemma 8.5 still holds unconditionally for all `λ ≥ 1`. Second, add the single guard
`|U| ≥ λ_0 / 2` (where `λ_0 = |U_init|`) at the top of Algorithm 6's `Δ / 2`-iteration loop. When `λ_0 ≥ 96Δ`, Claims 8.2 and 8.11 and Bernoulli's inequality keep
`|U| ≥ λ_0 (1 - 1 / Δ)^r ≥ λ_0 / 2 ≥ 48Δ` throughout, so the guard never triggers. When
`λ_0 < 96Δ`, the guard keeps `|U| ≥ λ_0 / 2` before every executed round (so each iteration still
costs `O(m / λ_0)` and total successes across all rounds stay `O(λ_0)`), and if the guard stops
the loop early then at least `λ_0 / 2` u-fans left `U`, each lost in a priming or activation step,
which implies `Ω(λ_0)` edges were colored. Lemma 8.8 is not used in the proof of Theorem 1.1 (which
uses Lemma 10.1 instead) and is not formalized. Lemmas 6.3, 8.5, 8.7, and 10.1 stand unchanged.

**Lean.** `Vizing.EdgeGraph.claim_8_2`, `Vizing.EdgeGraph.claim_8_2_kappa`,
`Vizing.EdgeGraph.claim_8_2_while`, and `Vizing.EdgeGraph.claim_8_2_while_kappa` in
`Vizing/ColorUFans/PrimeAnalysis.lean`, and `Vizing.EdgeGraph.colorUFansRun`,
`Vizing.EdgeGraph.colorUFansRunK`, `Vizing.EdgeGraph.colorUFansRun_spec`, and
`Vizing.EdgeGraph.colorUFansRunK_spec` in `Vizing/ColorUFans/ColorUFans.lean`.

## 13. Claim 8.4

**Kind.** Statement mistake.

**Where.** Section 8.1, Claim 8.4 and its proof.

**What is wrong.** Claim 8.4 states that for any color `c ∈ [Δ + 1]`, the total length of all
maximal `{c, ·}`-alternating paths in `χ` is at most `4m`. Its proof claims that the total length
of all length-`1` paths in `P_c` is at most `m`. This fails when paths are indexed by the color
pair `{c, c'}` (which Claim 8.6 needs so that each u-fan's path appears in the sum at most twice).
A single edge of color `c` whose endpoints both miss `c'` is a maximal `{c, c'}`-alternating path
of length `1` for every such color `c' ≠ c`. For a counterexample, take the disjoint union of a
star `K_{1, Δ}` whose `Δ` edges have colors `2, …, Δ + 1` and `Δ` isolated edges all colored
`c = 1` (so `m = 2Δ`). Each isolated edge of color `1` is a length-`1` maximal `{1, c'}`-path for
all `Δ` colors `c' ∈ {2, …, Δ + 1}`, giving total length at least `Δ² = m² / 4`, which exceeds `4m`
for all `Δ > 8`. (If length-`1` paths were deduplicated by edge set instead of indexed by `{c, c'}`,
then Claim 8.6 would fail, because up to `2Δ` u-fans could map to the same length-`1` edge.)

**Fix.** Replace the bound `4m` in Claim 8.4 by `Δ · m_c + 3(m - m_c)` (or `(κ - 1) m_c + 3(m - m_c)`
for an arbitrary palette `[κ]`), where `m_c` is the number of edges of color `c`. For each fixed
`c' ∈ [κ] \ {c}`, every length-`1` maximal `{c, c'}`-path is a `c`-edge (at most `m_c` in total) or
a `c'`-edge (at most `m_{c'}`), and every maximal `{c, c'}`-path of length `L ≥ 2` contains at
least `L / 3` edges of color `c'`, so all maximal `{c, c'}`-paths have total length at most
`m_c + 3 m_{c'}`. Summing over the `κ - 1` colors `c' ≠ c` gives `(κ - 1) m_c + 3(m - m_c)`.
Lemma 8.5 applies Claim 8.4 only to the two least common colors `α, β ∈ [κ]`, which satisfy
`κ(m_α + m_β) ≤ 2m` (and remain bounded by `2m / κ` throughout `Prime-U-Fans`, because flipping
`P_u, P_v, P_w` does not increase `m_α + m_β`). Summing the corrected bound over `α` and `β` cancels `κ`:
`(κ - 1)(m_α + m_β) + 3(2m - m_α - m_β) ≤ 2m + 6m = 8m`. This recovers the exact `8m` combined
bound and exact `32m / λ` expectation in Lemma 8.5. Lemma 8.5 and all later results are unchanged.

**Lean.** `Vizing.EdgeGraph.claim_8_4`, `Vizing.EdgeGraph.claim_8_4_kappa`,
`Vizing.EdgeGraph.claim_8_4_two_colors`, and `Vizing.EdgeGraph.claim_8_4_two_colors_kappa` in
`Vizing/ColorUFans/AltPathCount.lean`.

## 14. `Activate-U-Fans`, Lemmas 8.9 and 8.10

**Kind.** Algorithm mistake.

**Where.** Section 8.2, Algorithm 8 (`Activate-U-Fans`, lines 1–5), Lemma 8.9, and Lemma 8.10.

**What is wrong.** The proof of Lemma 8.10 claims that `Activate-U-Fans` only flips `{α, β}`-paths,
so the structure of the initial maximal `{α, β}`-alternating paths `P` does not change and each
path in `P` is flipped at most once, giving `O(m / Δ)` time. That claim is false: activating a
u-fan `f = (u, v, w, α', β')` flips a path `P_v` (starting at `v`, ending at some `y ≠ u`) and then
sets `χ(u, v) ← α'`. That newly colored edge `(u, v)` merges `P_v` with the maximal
`{α, β}`-alternating path `P_u` starting at `u`, which can end at a leaf of another u-fan in `Φ`
that line 5 does not remove. For a counterexample, take `μ` vertex-disjoint `{α, β}`-primed u-fans
`f_i = (u_i, v_i, w_i, α, β)` (`1 ≤ i ≤ μ`). Attach an `α`-edge `(v_1, b_0)` at `v_1`, a `β`-edge
`(u_μ, b_μ)` at `u_μ`, an `α`-edge `(w_i, d_i)` at each `w_i`, and a `2`-edge path
`u_i -β- a_i -α- v_{i+1}` for each `1 ≤ i < μ` (all `a_i, b_0, b_μ, d_i` distinct and outside `Φ`).
There are `3μ` edges of colors `α` and `β`. If Algorithm 8 processes `f_1, …, f_μ` in order and
chooses `P_{v_i}` in iteration `i` (which does not end at `u_i`), then in iteration `i` the path
`P_{v_i}` has length `3i - 2` and ends at `b_0 ∉ Φ`, so no other u-fan is removed from `Φ`. Across
all `μ` iterations Algorithm 8 traverses `∑_{i=1}^μ (3i - 2) = Θ(μ²)` edges. When
`μ = Θ(m / Δ)`, this is `Θ((m / Δ)²)`, falsifying Lemma 8.10. (Even traversing `P_v` and `P_w` in
lockstep takes `Ω(μ log μ)` time on a binary tree of u-fans.)

**Fix.** Modify each iteration of Algorithm 8 for `f = (u, v, w, α', β') ∈ Φ` as follows. First
traverse the maximal `{α, β}`-alternating path `P_u` starting at `u` to its far endpoint `z`. Pick
a leaf `chosen ∈ {v, w} \ {z}`, which exists because `v ≠ w`. Since `P_u` does not end at `chosen`,
the maximal `{α, β}`-path `P_chosen` starting at `chosen` does not end at `u`. Traverse and flip
`P_chosen` (ending at `y`), and set `χ(u, chosen) ← α'`. Remove `f` and any damaged u-fan (at `y`,
or at `chosen` if `|P_chosen| = 0`) from both `U` and `Φ`, and remove any u-fan in `Φ` containing
`z` from `Φ` (leaving it in `U`). Because `P_u` and `P_chosen` are now joined into one path whose
endpoints `y` and `z` belong to no remaining u-fan in `Φ`, no future iteration ever traverses any
edge of `P_u`, `P_chosen`, or `(u, chosen)` again. Thus every edge of color `α` or `β` is traversed
at most once across the entire loop, restoring Lemma 8.10's `O(m / Δ)` running time (explicitly at
most `2(m_α + m_β) + 14|Φ| ≤ 20(m / Δ)` steps). Claim 8.11 (`|U|` drops by at most `2μ`) is
unchanged because the u-fan at `z` is removed only from `Φ`, not from `U`. Because up to `3` u-fans
leave `Φ` per iteration (`f`, the u-fan at `y`, and the u-fan at `z`), Lemma 8.9 weakens from `μ/2`
to `⌈μ / 3⌉` newly colored edges. All later results (Lemmas 6.3, 10.1, 10.2, 10.4, and A.8) use
only `Ω(μ)` here, so their statements are unchanged.

**Lean.** `Vizing.EdgeGraph.activateUFansStepK` and `Vizing.EdgeGraph.activateUFansStep` in
`Vizing/ColorUFans/ActivateDefs.lean`, `Vizing.EdgeGraph.lemma_8_9`,
`Vizing.EdgeGraph.lemma_8_9_kappa`, `Vizing.EdgeGraph.lemma_8_10`,
`Vizing.EdgeGraph.lemma_8_10_kappa`, `Vizing.EdgeGraph.lemma_8_10_exact`, and
`Vizing.EdgeGraph.lemma_8_10_exact_kappa` in `Vizing/ColorUFans/Activate.lean`, and
`Vizing.Sec8Prog.activateUFansProg` and `Vizing.Sec8Prog.activateUFansProg_omeets` in
`Vizing/Sec8Prog/ActivateProg.lean`.

## 15. Section 9, initialization and isolated vertices

**Kind.** Proof gap.

**Where.** Section 9, "Implementing an Edge Coloring", "Implementing a Separable Collection", and
Section 9.1 ("Implementing `Initialize(G, χ)`").

**What is wrong.** Section 9.1 initializes the sets `miss_χ(u) ∩ [deg_G(u) + 1]`, `C_U(u)`, and
`C̄_U(u)` by scanning through all vertices `u ∈ V`, and claims that this takes `O(m)` time and
`O(m)` space. Scanning all of `V` takes `Θ(n + m)` time, not `O(m)`. This matters in Lemma 10.4,
which invokes `Initialize` on up to `O(Δ)` edge-disjoint subgraphs "on the same vertex set `V`":
scanning `V` on each subgraph would cost `Θ(n Δ)` time instead of `O(m log Δ)`. It also fails for
Theorem 1.1 on graphs with many isolated vertices (`m ≪ n`).

**Fix.** Allocate the vertex-indexed pointer and degree arrays once in zeroed memory (`O(n)` space
for the whole run, see `README.md`, "Space"). On any subgraph `H` with `m'` edges, `Initialize`
never scans `V`. Instead it scans only the `m'` edges of `H`, touching only their active endpoints
(vertices with `deg_H(u) > 0`), and allocates each active vertex's `miss` and `C̄_U` blocks out of
an `O(m')`-word pool while recording a list of touched vertices. When the subproblem finishes, a
matching teardown clears only the touched vertices' entries back to zero in `O(m' + κ)` time, so
subsequent recursive calls reuse the same zeroed `O(n)` vertex arrays without re-scanning `V`.
Initialization and teardown each run in `O(m' + κ)` time (and `O(m')` when `κ = O(m')`) and use
`O(m' + κ)` scratch space beyond the shared `O(n)` arrays. All later results stand unchanged.

**Lean.** `Vizing.DS9.colInit` and `Vizing.DS9.colInit_omeets` in `Vizing/DS9/ColoringInit.lean`,
and `Vizing.DS9.uInit`, `Vizing.DS9.uInit_meetsPriv`, `Vizing.DS9.ds9Init`, and
`Vizing.DS9.ds9Init_omeets` in `Vizing/DS9/UCompInit.lean`.

## 16. Section 9, sampling from `U`

**Kind.** Proof gap.

**Where.** Section 9, "Implementing a Separable Collection" (footnote on sampling uniformly from
`U`).

**What is wrong.** To explain how to sample a u-fan uniformly at random from `U` in `O(1)` time,
the footnote suggests sampling `r ∈ [|U|]` uniformly and returning "the `r`-th element in the
hashmap that implements `ψ`". This fails for two reasons. First, a dynamic dictionary
(Proposition 5.6) supports lookup, insertion, and deletion by key, not indexing by rank `r`.
Second, each u-fan `f = (u, v, w, α, β)` is stored in `ψ` under three keys `(u, α)`, `(v, β)`, and
`(w, β)`, whereas a u-edge is stored under one key, so sampling uniformly from the entries of `ψ`
is neither a uniform sample from `U` nor supported in `O(1)` time by a hashmap.

**Fix.** Maintain a separate dense indexed set `activeFans` of the live u-fan IDs in `U` (an array
of the live IDs of length `|U_fan|`, paired with an ID-to-position array for `O(1)` swap-with-last
deletion, using `O(m')` space). Uniform sampling draws an index `r` uniformly in `{0, …, |U_fan| - 1}`
by rejection sampling with a bitmask `2^b - 1` (where `|U_fan| ≤ 2^b < 2|U_fan|`) and returns
`activeFans[r]`. Each rejection round succeeds with probability at least `1/2`, so the sample is
exact uniform over live u-fans in `O(1)` expected time with an exponential tail bound. No later
statement changes.

**Lean.** `Vizing.DS9.uSampleFan`, `Vizing.DS9.uSampleFan_uniform_id`, `Vizing.DS9.uSampleFan_omeetsE`,
and `Vizing.DS9.uSampleFan_omeetsTail` in `Vizing/DS9/UCompSample.lean`.

## 17. `Insert_U`, the check of separability

**Kind.** Algorithm mistake.

**Where.** Section 9.1, "Implementing `Insert_U(g)`".

**What is wrong.** The text claims that "by performing at most `3` queries to the map `ψ`, we can
check if `U ∪ {g}` is separable". This is false because `ψ` indexes only pairs `(x, c_g(x))` and
checks condition 2 of Definition 5.3 (that colors assigned to each vertex are distinct), not
condition 1 (that the u-components in `U` are edge-disjoint). For a minimal counterexample, suppose
the u-edge `e_1 = (u, v, α)` is already in `U` (stored in `ψ` only at key `(u, α)`). Calling
`Insert_U(e_2)` for `e_2 = (v, u, β)` (or `(u, v, β)` with `β ≠ α`) on the same uncolored edge
`(u, v)` queries `ψ` at `(v, β)` (or `(u, β)`), finds it empty, and inserts `e_2` into `U`,
violating edge-disjointness.

**Fix.** Maintain an edge-indexed array `edgeOwner[0 .. m' - 1]` of size `m'` (zero-initialized,
recording the ID of the unique u-component currently owning each edge, or `0` if none). In
`Insert_U(g)`, check `edgeOwner[e] = 0` for the one edge of a u-edge or the two edges of a u-fan,
in addition to the `ψ` queries, and update `edgeOwner` on insertion and deletion. This uses `O(m')`
space and `O(1)` time per operation and enforces both conditions of Definition 5.3. No later result
changes.

**Lean.** `Vizing.DS9.uInsertEdge`, `Vizing.DS9.uInsertEdge_omeets`, `Vizing.DS9.uInsertFan`, and
`Vizing.DS9.uInsertFan_omeets` in `Vizing/DS9/UCompInsert.lean`.

## 18. Lemma 10.1, the binomial bound

**Kind.** Misprint.

**Where.** Section 10.1, proof of Lemma 10.1, displayed binomial concentration inequality.

**What is wrong.** To bound `Pr[t ≥ (1 + δ) · 8γλ]` (where `t` is the iteration at which the
number of successes `S_t` reaches `γλ`, with `γ ≥ 1 / 100`, and `S_i` stochastically dominates
`Bin(i, 1/4)`), the proof writes the middle expression
`exp(-((2(1 + δ))² / (2 + 2(1 + δ))) · 4γλ)`. That formula has the form of an upper-tail Chernoff
bound with the wrong mean (`4γλ` instead of `(1 + δ) · 2γλ`) and wrong deviation (`2(1 + δ)`). The
preceding sentence also calls `γ` "some integer `γ ∈ (0, 1)`" instead of a real constant.

**Fix.** Let `N = ⌈(1 + δ) · 8γλ⌉`. The event `t ≥ N` implies `S_{N-1} < γλ`. Because `S_{N-1}`
stochastically dominates `Bin(N - 1, 1/4)`, the lower-tail Chernoff bound
`Pr[Bin(M, p) ≤ (1 - η) M p] ≤ exp(-η² M p / 2)` applies with `M = N - 1`, `p = 1/4`, and
`1 - η = γλ / (M / 4) ≤ 1 / (2(1 + δ))` (after handling the `-1` offset in `N - 1`), which gives
`η ≥ (1 + 2δ) / (2(1 + δ))` and exponent
`η² (M / 4) / 2 ≥ (1 + 2δ)² γλ / (4(1 + δ)) ≥ δγλ ≥ δλ / 100`. Thus the paper's final bound
`exp(-δλ / 100)` holds, and Lemma 10.1 and all later results are unchanged.

**Lean.** `Vizing.binomial_lower_tail`, `Vizing.binomial_domination_of_setIntegral`, and
`Vizing.lemma_10_1_tail` in `Vizing/Prob/Binomial.lean`.

## 19. Lemma 10.2, the union bound

**Kind.** Proof gap.

**Where.** Section 10.1, proof of Lemma 10.2.

**What is wrong.** Three gaps appear in the tail-bound calculation. First, the proof applies
Lemma 10.1 with `λ'` u-fans when `λ'` uncolored edges remain, omitting the factor `1 / 18` of
Lemma 6.2 (which produces at least `λ' / 18` u-fans, giving exponent `δλ' / 1800` instead of
`δλ' / 100`). Second, the left-hand side of the displayed union bound writes
`Pr[total runtime ≥ k · T_0]` instead of `(1 + δ) · 2 T_0`. Third, the union bound claims
`∑_{i=0}^∞ exp(-δ λ_0 γ^i / 100) ≤ exp(-δ λ_0 / 200)` for every `δ > 0`. This fails for small
`δ > 0`: as `δ → 0`, the right-hand side approaches `1`, while even the sum of the first two terms
on the left approaches `2 > 1`.

**Fix.** Increase the constant hidden in `T_0 = O(m log(λ / λ_0) + Δλ)` by a fixed factor `c`
depending only on the per-round decay factor `γ > 1` and Lemma 6.2's constant `18`: take
`T_0 = D + c · L · T'_0`, where `D` bounds the deterministic work of `Construct-U-Fans` and
`L = O(log(λ / λ_0))` is the maximum number of iterations. If the total runtime is at least
`(1 + δ) · 2 T_0`, then at least one iteration `j < L` has `Color-U-Fans` runtime at least
`(1 + δ') · 2 T'_0`, where `1 + δ' = c(1 + δ)`, so `δ' = (c - 1) + cδ`. Partition the active
iterations into geometric buckets `λ_j ∈ (λ_0 γ^i, λ_0 γ^{i+1}]` for `0 ≤ i < L`. Because `λ_j`
decreases by at least a factor `γ` in every active iteration, at most one iteration falls into each
bucket `i`, so a union bound over the buckets gives
`∑_{i=0}^{L-1} exp(-δ' λ_0 γ^i / 1800)`. Because `δ' ≥ c - 1` stays bounded away from `0` even as
`δ → 0`, choosing `c` large enough ensures the geometric sum is at most `exp(-δ λ_0 / 200)` for
every `δ > 0`. Lemma 10.2 and all later results are unchanged.

**Lean.** `Vizing.lemma_10_2_tail_gen` and `Vizing.lemma_10_2_tail` in
`Vizing/Final/ExtendToArith.lean`.

## 20. Lemma 10.4, small `m`

**Kind.** Proof gap.

**Where.** Section 10.2, statement and proof of Lemma 10.4.

**What is wrong.** Lemma 10.4 claims a running time of `O(m log Δ)` with high probability (failure
probability `1 / poly(n)`). At the end of the proof, the bound `exp(-Θ(1) · m log Δ / Δ)` is
claimed to be at most `1 / poly(n)` because either `Δ < √m` (giving `2^{-Θ(√m)}`) or `Δ ≥ √m`
(claimed to give `log Δ = Θ(log n)`). Both branches fail when `m` is small relative to `n`. Take
`m = ⌈√(log n)⌉` and `Δ = 4`: then `Δ < √m` for large `n`, yet
`exp(-Θ(m log Δ / Δ)) = exp(-Θ(√(log n)))`, which is much larger than `n^{-d}` for every `d > 0`.
Similarly, when `m = ⌈(log n)²⌉` and `Δ = ⌈(log n)^{3/2}⌉ > √m`, we have
`log Δ = Θ(log log n) ≪ log n`. Thus `O(m log Δ)` time with high probability in `n` is not proved
for general graphs with isolated vertices.

**Fix.** State Lemma 10.4 with its explicit exponential tail bound: for some `T_0 = O(m log Δ)` and
every `δ > 0`, `Pr[T ≥ (1 + δ) · 2 T_0] ≤ exp(-δ m log₂ Δ / (200 Δ))` (and `O(m)` deterministic
time when `Δ ≤ 2`). This single tail bound gives both high-probability consequences without
changing the algorithm. For Theorem 1.1 (any simple graph, isolated vertices allowed), choosing
`δ = Θ(d · max(1, Δ log n / (m log Δ)))` makes the tail at most `n^{-d}` and the budget
`(1 + δ) · 2 T_0 = O(d m log n)`. For Corollary C.1 (no isolated vertices, so `n ≤ 2m`), either
`Δ ≤ √m` (so `m / Δ ≥ √m ≥ √(n / 2) ≥ log n` for large `n`) or `Δ > √m ≥ √(n / 2)` (so
`log Δ = Ω(log n)` and `m / Δ ≥ 1`). In both cases `m log₂ Δ / Δ = Ω(log n)`, so taking `δ = Θ(d)`
gives failure probability at most `n^{-d}` in `O(d m log Δ)` time. Theorem 1.1 and Corollary C.1
(without isolated vertices) stand.

**Lean.** `Vizing.lemma_10_4_tail`, `Vizing.lemma_10_4_general_whp_arith`, and
`Vizing.lemma_10_4_no_isolated_whp_arith` in `Vizing/Final/EulerColorArith.lean`.

## 21. Lemma 10.4, independence

**Kind.** Proof gap.

**Where.** Section 10.2, proof of Lemma 10.4.

**What is wrong.** The proof defines `X_1, …, X_k` to be the running times of the `k = O(Δ)`
subproblems in the Euler-partition recursion and applies Proposition 10.3 to them directly.
Proposition 10.3 requires independent random variables, but `X_1, …, X_k` are not independent: each
parent subproblem runs Lemma 10.2 on the partial coloring obtained by combining the random
colorings returned by its two children, so `X_i` depends on the outcomes of its descendants. In
addition, the parameter `β_i = m / (200Δ)` can be smaller than `1` when `m < 200Δ`, violating
Proposition 10.3's stated hypothesis `β_i ≥ 1`.

**Fix.** Order the `k` subproblems in post-order (children before parents) and let `ℱ_i` be the
σ-algebra generated by the first `i` subproblems. Because Lemma 10.2's tail bound holds for every
input partial coloring, each `X_i` satisfies `Pr[X_i ≥ (1 + δ) α_i | ℱ_{i-1}] ≤ exp(-δ β_i)` for
every `δ > 0`. By the same stochastic domination argument used in the proof of Lemma C.4,
`∑_{i=1}^k X_i` is stochastically dominated by `∑_{i=1}^k Y_i` where `Y_1, …, Y_k` are independent
shifted exponential random variables with `Pr[Y_i ≥ (1 + δ) α_i] = exp(-δ β_i)`. Applying
Proposition 10.3 (whose proof holds for all `α_i, β_i > 0`, not only `≥ 1`) to `Y_1, …, Y_k` gives
the same tail bound for `∑_{i=1}^k X_i`. Lemma 10.4 (with the tail bound of Entry 20) and all later
results stand.

**Lean.** `Vizing.proposition_10_3_of_condTail` in `Vizing/Prob/Domination.lean`, and
`Vizing.lemma_10_4_tail` in `Vizing/Final/EulerColorArith.lean`.

## 22. Lemma 10.4, the number of uncolored edges

**Kind.** Misprint.

**Where.** Section 10.2, statement and proof of Lemma 10.4.

**What is wrong.** Lemma 10.4 states that the algorithm leaves "(exactly) `m / Δ`" uncolored edges.
The quotient `m / Δ` need not be an integer, and when `Δ ≤ 2` the base case colors every edge,
leaving `0` uncolored edges.

**Fix.** Replace "(exactly) `m / Δ`" by "at most `⌈m / Δ⌉`" uncolored edges (setting
`λ_0 = ⌈m / Δ⌉` at each recursive node). Every caller of Lemma 10.4 (Lemma 10.5 and Lemma C.2)
needs only an upper bound of `⌈m / Δ⌉` uncolored edges, so no later result changes.

**Lean.** `Vizing.euler_uncolored_bound` in `Vizing/Final/EulerColorArith.lean`, and
`Vizing.lemma_10_4_model` in `Vizing/Final/EulerColor.lean`.

## 23. Lemma 10.5, the last edges

**Kind.** Proof gap.

**Where.** Section 10.2, proof of Lemma 10.5.

**What is wrong.** After Lemma 10.2 reduces the number of uncolored edges to `O(log n)`, the proof
colors each remaining uncolored edge "in `O(n)` time using the original Vizing's Fans and Chains
approach of Lemma 4.2", and concludes a total time of `O(m log n)`. Charging `O(n)` per edge gives
`O(n log n)` total time, which exceeds `O(m log n)` whenever `m = o(n)` (graphs with many isolated
vertices).

**Fix.** Lemma 4.2 extends the coloring to one uncolored edge in `O(Δ + |P|)` time, where `P` is a
simple alternating path in `G`. Since `Δ ≤ m` and `|P| ≤ m`, each remaining edge is colored in
`O(m)` time instead of `O(n)`. Across the `O(log n)` remaining uncolored edges, the total time is
`O(m log n)`. Lemma 10.5 and Theorem 1.1 are unchanged.

**Lean.** `Vizing.vizingExtendEdge_spec` in `Vizing/Final/Interfaces.lean`, and
`Vizing.lemma_10_5_model` and `Vizing.lemma_10_5_whp_arith` in `Vizing/Final/WrapUp.lean`.

## 24. Lemmas 10.5 and C.2, the constant

**Kind.** Misprint.

**Where.** Section 10.2, proof of Lemma 10.5; Appendix C, proof of Lemma C.2.

**What is wrong.** Both proofs apply Lemma 10.2 (whose tail bound is
`Pr[T ≥ (1 + δ) · 2 T_0] ≤ exp(-δ λ_0 / 200)`) at threshold `2000 · T_0` and write
`Pr[runtime ≥ 2000 · T_0] ≤ exp(-10 λ_0)`. Because `2000 · T_0 = (1 + 999) · 2 T_0`, the parameter
is `δ = 999`, which yields `exp(-999 λ_0 / 200)` rather than `exp(-10 λ_0)` (off by a factor of
about `2` in the exponent). Moreover, a fixed constant `δ` gives failure probability `n^{-c}` for a
single constant `c`, not `n^{-d}` for every `d` (see `README.md`, "With high probability").

**Fix.** For any target exponent `d`, apply Lemma 10.2 to the same program with `δ = 2(d + 2)` in
Lemma 10.5 (using `λ_0 = ⌈100 log(max(n, 2))⌉`, giving `exp(-δ λ_0 / 200) ≤ (max(n, 2))^{-(d + 2)}`
in `O(d m log n)` time) and with `δ = 400 d` in Lemma C.2 (using `n ≤ 2m` and
`λ_0 ≥ m log n / n`, giving `exp(-δ λ_0 / 200) ≤ n^{-d}` in `O(d m log Δ)` time). The program is
independent of `d`, and the statements of Lemmas 10.5 and C.2 stand.

**Lean.** `Vizing.lemma_10_5_whp_arith` in `Vizing/Final/WrapUp.lean`, and
`Vizing.lemma_C_2_tail_ten`, `Vizing.lemma_C_2_tail`, and `Vizing.lemma_C_2_tail_ennreal` in
`Vizing/SmallDelta/Arith.lean`.

## 25. Section 9 for multigraphs

**Kind.** Missing proof.

**Where.** Appendix A.1, Definition A.2, Lemma A.3, and Lemma A.5; Section 9.

**What is wrong.** Appendix A uses `U`-avoiding multigraph Vizing fans in which each leaf `v_i`
requires a subset `C_i ⊆ miss_χ(v_i) \ C_U(v_i)` of size `μ` (Definitions A.2 and A.4), and states
that Lemma A.5 builds such a fan in `O(Δ)` time using the data structures of Section 9. However,
Section 9 only handles simple graphs and maintains the restricted palettes
`miss_χ(u) ∩ [deg_G(u) + 1]` and `C̄_U(u) = (miss_χ(u) ∩ [deg_G(u) + 1]) \ C_U(u)`. In a multigraph,
`miss_χ(u) ∩ [deg_G(u) + 1]` may contain fewer than `μ` colors (for instance, a vertex `u` with
`deg_G(u) = 1` and `μ = 10` has `[deg_G(u) + 1] = {1, 2}`, which has size `2 < 10`). Enlarging the
stored palettes to `[deg_G(u) + μ]` for every vertex would use `Θ(n μ)` space and initialization
time, which exceeds `O(m)` when `m ≪ n μ`. Moreover, the multigraph preprocessing in
`Prune-Vizing-Fans` and the parallel-edge collision check in `Update-Path` (Appendix A.3) require
`O(1)` lookup of parallel edges by endpoint pair `{u, v}`, which Section 9 does not describe.

**Fix.** Maintain the restricted palettes over `[min(2 deg_G(x), Δ + μ)]` for each active vertex
`x`. Since `∑_x min(2 deg_G(x), Δ + μ) ≤ ∑_x 2 deg_G(x) = 4m`, the space and initialization time
remain `O(m)`. Because `|used_χ(x)| + |C_U(x)| ≤ deg_G(x)` for a separable collection `U`, the
stored set `(miss_χ(x) ∩ [min(2 deg_G(x), Δ + μ)]) \ C_U(x)` has size at least `min(deg_G(x), μ)`.
To extract `μ` distinct colors from `miss_χ(x) \ C_U(x)` in `O(μ)` time, branch on `deg_G(x)`. If
`deg_G(x) ≥ μ`, read the first `μ` colors directly from `C̄_U(x)` in `O(μ)` time. If `deg_G(x) < μ`,
scan colors `1, …, deg_G(x) + μ` (fewer than `2μ` colors) using `O(1)` dictionary lookups in `φ'_x`
and `ψ_x`, which always finds at least `μ` colors in `miss_χ(x) \ C_U(x)` in `O(μ)` time. Finally,
store parallel-edge representatives under a dedicated key tag `(u, v)` (with `u ≤ v`) in the shared
dictionary of Section 9 to answer parallel-edge queries in `O(1)` time and `O(m)` space. Lemmas
A.3, A.5, A.6, and A.7 hold as stated.

**Lean.** `Vizing.EdgeGraph.multi_claim_5_5_inter_two_deg` and
`Vizing.EdgeGraph.multi_claim_5_5_inter_deg_add_mu` in `Vizing/Multi/MultiUAvoid.lean`, and
`Vizing.DS9.uMultiMissingColors`, `Vizing.DS9.uMultiMissingColors_omeets`, `Vizing.DS9.parLookup`,
and `Vizing.DS9.parLookup_omeets` in `Vizing/DS9/UCompMulti.lean`.

## 26. The Euler partition of a multigraph

**Kind.** Algorithm mistake.

**Where.** Appendix A.2, proof of Theorem A.1 (paragraph on Euler partitioning for multigraphs).

**What is wrong.** The proof states that "splitting an `m`-edge multigraph `G` via the Euler
partition leads to two multigraphs, each with `⌈m / 2⌉` edges, maximum degree `⌈Δ / 2⌉`, and
maximum multiplicity `⌈μ / 2⌉`". Besides the general-graph degree bound error `⌈Δ / 2⌉` (see
Entry 5), a plain Euler partition of a multigraph does not halve edge multiplicities to `⌈μ / 2⌉`.
For a counterexample, take the `4`-cycle `u - v - x - y - u` with every edge doubled (`m = 8`,
`Δ = 4`, `μ = 2`). The Eulerian tour `u, v, x, y, u, v, x, y, u` alternates its `8` edges into
`G_1 = {(u, v), (x, y), (u, v), (x, y)}` and `G_2 = {(v, x), (y, u), (v, x), (y, u)}`, placing both
parallel copies of every edge in the same half, so `μ(G_1) = μ(G_2) = 2 > 1 = ⌈2 / 2⌉`.

**Fix.** Split the multigraph in two `O(m)`-time stages. In Stage A, group parallel edges by their
unordered endpoint pair `{u, v}` (using linear-time bucket grouping) and assign pairs of parallel
edges evenly—one to `G_1` and one to `G_2`—leaving at most one unpaired edge per pair `{u, v}`. The
unpaired edges form a simple graph `H`. In Stage B, apply the standard Euler partition to `H` and
add its two halves to `G_1` and `G_2`. For every pair `{u, v}` of multiplicity `k`, Stage A puts
`⌊k / 2⌋` copies into each half and Stage B puts at most `1` copy into one half, so each half has
multiplicity at most `⌈k / 2⌉ ≤ ⌈μ / 2⌉`. Combined with Stage B's guarantees (Entry 5), this yields
`Δ(G_i) ≤ ⌊Δ / 2⌋ + 1` (for `Δ > 0`), `μ(G_i) ≤ ⌈μ / 2⌉`, `m(G_1) = ⌈m / 2⌉`, and
`m(G_2) = ⌊m / 2⌋` in `O(m)` time. Lemma A.10 (with the degree-bound repair of Entry 5) stands.

**Lean.** `Vizing.parallelPairModel_spec` in `Vizing/Graph/ParallelPairModel.lean`, and
`Vizing.eulerPartitionModel_spec` in `Vizing/Graph/EulerModel.lean`.

## 27. Theorem A.1, the time bound

**Kind.** Proof gap.

**Where.** Appendix A, Theorem A.1 and Appendix A.2 (end of the proof of Theorem A.1).

**What is wrong.** Theorem A.1 states that a `(Δ + μ)`-edge coloring of any undirected multigraph
can be found in `O(m log n)` time with high probability. The proof combines Lemma A.10 (`O(m log Δ)`
time) and Lemma A.11 (`O(m log n)` time) and concludes that Theorem A.1 "follows immediately". In a
multigraph, `Δ ≤ μ(n - 1)` can be much larger than any polynomial in `n`. For example, take `n = 2`
vertices joined by `m = Δ = μ = 2^k` parallel edges: then `O(m log Δ) = O(k m)` is not
`O(m log n) = O(m)` as `k → ∞`. Thus the proof gives `O(m(log Δ + log n))` time, not `O(m log n)`.
(This is a gap in the proof, not a lower bound: an `O(m log n)` algorithm may still exist.)

**Fix.** Theorem A.1 is not formalized in its `O(m log n)` form. The formalization instead proves
Corollary C.1, part 2, which establishes the `O(m log Δ)` time bound for `(Δ + μ)`-edge coloring of
multigraphs (without isolated vertices) that Lemma A.10 and Appendix C prove.

**Lean.** `Vizing.SmallDegreeMultigraphEdgeColoringStatement` in `Vizing/Statement/Main.lean` and
`Vizing.corollary_C_1_2` in `Vizing/FinalC1/CorollaryC1.lean`.

## 28. Corollary C.1, isolated vertices

**Kind.** Proof gap.

**Where.** Appendix C, statement of Corollary C.1, proof of Lemma C.2, and proof of Lemma C.4.

**What is wrong.** Corollary C.1 claims an `O(m log Δ)`-time algorithm with high probability
(failure probability `1 / poly(n)`) for any simple graph or multigraph on `n` vertices and `m`
edges, without excluding isolated vertices. Three steps in its proof fail when `m ≪ n`. First,
Lemma 10.4's tail bound `exp(-Θ(m log Δ / Δ))` is not `1 / poly(n)` when `m` is small compared to
`n` (Entry 20). Second, Lemma C.2 bounds its failure probability by `exp(-Θ(m log n / n))`, which
is not `1 / poly(n)` when `m = o(n)` (for example, `m = √n` and `Δ = 2` gives
`exp(-Θ(log n / √n)) → 1`). Third, the proof of Lemma C.4 explicitly uses `m ≥ n` ("as
`λ = m / Δ^{2c}` and `m ≥ n`").

**Fix.** Add the assumption that `G` has no isolated vertices (every vertex has degree at least `1`,
so `n ≤ 2m`). This is weaker than `m ≥ n` (it allows matchings and forests) and suffices for every
step after adjusting constants. Lemma 10.4's tail bound gives failure probability `n^{-d}` in
`O(d m log Δ)` time (Entry 20). In Lemma C.2, `n ≤ 2m` gives `λ_0 ≥ m log n / n ≥ (1/2) log n`, so
choosing `δ = 400 d` gives failure probability at most `n^{-d}` (Entry 24). In Lemma C.4,
`e n Δ^{2c} / m ≤ 2e Δ^{2c}` replaces `e n Δ^{2c} / m ≤ e Δ^{2c}`. Both parts 1 and 2 of
Corollary C.1 hold under this assumption.

**Lean.** `Vizing.SmallDegreeEdgeColoringStatement` and
`Vizing.SmallDegreeMultigraphEdgeColoringStatement` in `Vizing/Statement/Main.lean`,
`Vizing.lemma_10_4_no_isolated_whp_arith` in `Vizing/Final/EulerColorArith.lean`,
`Vizing.lemma_C_2_tail` in `Vizing/SmallDelta/Arith.lean`, and `Vizing.corollary_C_1_1` and
`Vizing.corollary_C_1_2` in `Vizing/FinalC1/CorollaryC1.lean`.

## 29. Lemma C.4, Case 1 in multigraphs

**Kind.** Proof gap.

**Where.** Appendix C.1, proof of Lemma C.4 (first case), and Appendix C.2 ("The rest of the proof
is verbatim as in simple graphs").

**What is wrong.** In Case 1 (`λ_0 = m log n / n`, so `Δ ≥ (n / log n)^{1 / (2c)}` and
`log Δ = Θ(log n)`), Lemma C.4 colors the remaining `λ = Θ(λ_0)` edges deterministically using
Vizing fans and chains, charging `O(n)` time per edge for `O(λ_0 · n) = O(m log n) = O(m log Δ)`
total time. In a multigraph, constructing a Vizing fan and flipping its alternating path
(Lemma A.3 and Appendix A.1) takes `O(Δ + n)` time per edge, not `O(n)`. When `Δ ≫ n`, this costs
`O(λ_0 · (Δ + n)) = O((m log n / n) · Δ)`, which exceeds `O(m log Δ)` whenever `Δ ≫ n`.

**Fix.** In the multigraph algorithm, check whether `Δ ≥ n` immediately after Lemma A.10. When
`Δ ≥ n`, bypass Lemma C.2 and Proposition C.5 and color the at most `⌈m / Δ⌉` uncolored edges left
by Lemma A.10 directly with multigraph Vizing fans and chains: since `Δ + n ≤ 2Δ`, each edge takes
`O(Δ)` time, giving `O((m / Δ) · Δ) = O(m)` deterministic time in total. When `Δ < n`, we have
`Δ + n < 2n`, so Case 1 of Lemma C.4 takes `O(λ_0 · (Δ + n)) = O(λ_0 · n) = O(m log Δ)` time just
as in simple graphs. Corollary C.1, part 2, stands (under the no-isolated-vertices assumption of
Entry 28).

**Lean.** `Vizing.lemma_C_4_case1_multigraph_le_n`, `Vizing.lemma_C_4_case1_multigraph_ge_n`, and
`Vizing.lemma_C_4_case1_multigraph_ge_n_ceil` in `Vizing/SmallDelta/Arith.lean`.

## 30. Lemma C.4, Case 2, the definition of `X_i`

**Kind.** Misprint.

**Where.** Appendix C.1, proof of Lemma C.4 (second case, definition of `X_i` and proof of the
concentration bound).

**What is wrong.** The proof defines `α_i := 4 log(n / i)` and `X_i := ℓ_i · α_i`, where `ℓ_i` is
the number of bounded-time attempts until one succeeds when `i` uncolored edges remain. It then
writes `Pr[X_i ≥ (1 + δ) α_i] = Pr[ℓ_i ≥ (1 + δ) 4] ≤ 2^{-(3 + 4δ)} ≤ exp(-δ)`. With
`X_i = ℓ_i · α_i`, the event `X_i ≥ (1 + δ) α_i` is `ℓ_i ≥ 1 + δ`, not `ℓ_i ≥ 4(1 + δ)`. For
`ℓ_i ~ Geom(1/2)` and `δ = 1`, we have `Pr[ℓ_i ≥ 2] = 1/2 > exp(-1)`, so the claimed tail bound is
false for the printed definition of `X_i`.

**Fix.** Set `X_i := ℓ_i · log(n / i)` while keeping `α_i := 4 log(n / i)`. Then
`X_i ≥ (1 + δ) α_i` is equivalent to `ℓ_i ≥ 4(1 + δ)`. Because each attempt fails with conditional
probability at most `1/2` by Markov's inequality, `Pr[ℓ_i ≥ 4(1 + δ)] ≤ 2^{-(3 + 4δ)} ≤ exp(-δ)`
holds for every `δ > 0`. Since each attempt takes `O(Δ^c log(n / i))` time, the total running time
is still `O(Δ^c · ∑_{i=1}^λ X_i)`. Lemma C.4 and Corollary C.1 are unchanged.

**Lean.** `Vizing.step_tail_of_geom_tail_setMeasure` and `Vizing.lemma_C_4_concentration` in
`Vizing/SmallDelta/Concentration.lean`.

## 31. Lemma C.4, Case 2, the constants

**Kind.** Misprint.

**Where.** Appendix C.1, proof of Lemma C.4 (second case, proofs of the expectation and
concentration bounds).

**What is wrong.** Three constant slips appear in the algebra. First, the proof of
`∑_{i=1}^λ α_i = o(m / Δ^c)` writes `4 log(n^λ / λ!) ≤ log((e n / λ)^λ)`, dropping the leading
factor `4` (which reappears on the next line). Second, the claim
`4(m / Δ^{2c}) log(e n Δ^{2c} / m) = o(m / Δ^c)` requires `Δ^c` to be sufficiently large and fails
for small constant `Δ` when `c` is small (for example `Δ = 2, c = 1`). Third, when applying
Proposition 10.3 with `α_i = 4 log(n / i)` and `β_i = 1`, the proof writes
`min_i β_i / (2 α_i) = 1 / (4 log n)` instead of `1 / (8 log n)` (since
`2 α_i = 8 log(n / i) ≤ 8 log n`). In addition, the fixed threshold `2m / Δ^c` gives one fixed
polynomial failure bound rather than `n^{-d}` for arbitrary `d`.

**Fix.** Keep the factor `4` in `4 log((e n / λ)^λ)` and choose `c ≥ 10` in
`λ_0 = max(m / Δ^{2c}, m log n / n)` (valid because any larger `c` still bounds the `poly(Δ)`
factor of Propositions C.3 and C.5). With `c ≥ 10` and `n ≤ 2m`, every `Δ ≥ 2` satisfies
`∑_{i=1}^λ α_i ≤ m / (4 Δ^c)`. Using the exact factor `min_i β_i / (2 α_i) ≥ 1 / (8 log n)`,
Proposition 10.3 gives `exp(-m / (16 Δ^c log n))` at threshold `2m / Δ^c`, and setting
`t = Θ(d · m / Δ^c)` yields failure probability at most `n^{-d}` for every `d` in `O(d m)` time.
Lemma C.4 and Corollary C.1 stand.

**Lean.** `Vizing.sum_alpha_le_quarter` and `Vizing.sum_alpha_le_quarter_of_c_ge_ten` in
`Vizing/SmallDelta/ExpectSum.lean`, and `Vizing.lemma_C_4_case2_paper_bound` and
`Vizing.lemma_C_4_case2_tail` in `Vizing/SmallDelta/Concentration.lean`.

## 32. Proposition 10.3, the bound on `E[e^{sY_i}]`

**Kind.** Proof gap.

**Where.** Appendix D, proof of Proposition 10.3.

**What is wrong.** To bound `E[e^{s Y_i}]` for `Y_i = max(X_i - α_i, 0)` and
`s = (1/2) min_j β_j / α_j`, the proof writes `E[e^{s Y_i}] = ∫_0^∞ Pr[Y_i = y α_i] exp(s y α_i) dy`,
substitutes `Pr[X_i = (1 + y) α_i]`, upper-bounds that density by the tail probability
`exp(-y β_i)`, and obtains `1 / (β_i (1 - s α_i / β_i))`. This confuses a density with a tail
probability, drops the change-of-variable factor `α_i`, and omits the point mass of `Y_i` at `0`
(where `e^{s Y_i} = 1`). The resulting intermediate bound `E[e^{s Y_i}] ≤ 1 / (β_i (1 - s α_i / β_i))`
is false: take `X_i ≡ 0`, `α_i = 1`, `β_i = 10`, and `s = 1/2`. Then `Y_i ≡ 0` and
`E[e^{s Y_i}] = 1`, whereas the claimed upper bound is `1 / (10 · (1 - 1/20)) = 2 / 19 < 1`.

**Fix.** Compute `E[e^{s Y_i}]` via the layer-cake identity for the non-negative random variable
`e^{s Y_i} ≥ 1`. Writing `e^{s Y_i} = 1 + ∫_0^∞ s e^{s y} · 1_{Y_i > y} dy` and applying Tonelli's
theorem gives `E[e^{s Y_i}] = 1 + ∫_0^∞ s e^{s y} Pr[Y_i > y] dy`. For every `y > 0`, the event
`Y_i > y` implies `X_i ≥ (1 + y / α_i) α_i`, so the tail bound yields
`Pr[Y_i > y] ≤ exp(-(β_i / α_i) y)`. Integrating (using `0 ≤ s ≤ β_i / (2 α_i)`, so
`β_i / α_i - s ≥ β_i / (2 α_i) > 0`) gives
`E[e^{s Y_i}] ≤ 1 + s / (β_i / α_i - s) = 1 + s α_i / (β_i - s α_i) ≤ 1 + 2 s α_i / β_i ≤ exp(2 s α_i / β_i)`.
This proves the same final per-variable bound `exp(2 s α_i / β_i)` for all `α_i, β_i > 0` (removing
the unneeded `β_i ≥ 1` hypothesis as well). The rest of Appendix D and Proposition 10.3 are
unchanged.

**Lean.** `Vizing.mgf_max_sub_le_of_tail`, `Vizing.proposition_10_3_finset`, and
`Vizing.proposition_10_3` in `Vizing/Prob/Concentration.lean`.
