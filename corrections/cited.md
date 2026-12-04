# Corrections to the cited works

The proofs of Corollary C.1 use two results that the paper cites: Proposition C.3 from
A. Bernshteyn and A. Dhawan, *Fast algorithms for Vizing's theorem on bounded degree graphs*
([arXiv:2303.05408v5](https://arxiv.org/abs/2303.05408v5), cited as [BernshteynD23]), and
Proposition C.5 from A. Dhawan, *Edge-coloring algorithms for bounded degree multigraphs*
([arXiv:2307.06579v3](https://arxiv.org/abs/2307.06579v3), cited as [Dhawan24]). The library
proves the parts of these papers that it uses. There is no corrected copy of the cited works in
this repository. Each entry below lists a place where a cited work had to be repaired or completed,
together with the Lean declarations that carry the fix.

## 1. [BernshteynD23], Lemma 5.3 and Algorithm 5.2

**Kind.** Statement mistake.

**Where.** [BernshteynD23], Section 5.2, Algorithm 5.2 (`NextChain`, input specification and line
9) and Lemma 5.3, together with the multigraph analogue in [Dhawan24], Appendix A.

**What is wrong.** Algorithm 5.2 and Lemma 5.3 require `α ∈ M(φ, x) \ M(φ, y)` and `β ∈ M(φ, y)`,
but omit the precondition `β ∉ M(φ, x)`. When `NextFan` returns a color `δ ∉ M(φ, x) ∪ {β}`, line 9
of `NextChain` sets `γ ← min(M(φ, x) \ {α})`. If `β ∈ M(φ, x)`, then `γ` can equal `β`, falsifying
Lemma 5.3's conclusion `{γ, δ} ∩ {α, β} = ∅`. For a counterexample, take `Δ = 3` (`κ = 4`) and an
uncolored edge `xy` with `M(φ, x) = {1, 2}`, `α = 2`, and `β = 1 ∈ M(φ, x) ∩ M(φ, y)`. If
`NextFan` returns a repeated color `δ = 3 ∉ M(φ, x) ∪ {β}`, then line 9 chooses `γ = 1 = β`, so
`{γ, δ} = {1, 3}` intersects `{α, β} = {2, 1}` in `1`.

**Fix.** Add the hypothesis `β ∉ M(φ, x)` to Algorithm 5.2 and Lemma 5.3. Then `M(φ, x) \ {α}`
contains neither `α` nor `β`, so `γ ∉ {α, β}`, while the earlier checks ensure `δ ∉ {α, β}`
(`δ ∉ M(φ, x)` excludes `α` and the second `if` excludes `β`), giving `{γ, δ} ∩ {α, β} = ∅`. At the
call site in Algorithm 5.3 (`MSVA`, line 16), `NextChain` is called on `uv = End(P_k)` after
shifting the truncated `αβ`-path `P_k` of length `ℓ' ≥ 3` whose last edge had color `β`. Shifting
`P_k` places color `β` on the edge incident to `u = Pivot(F̃)` immediately preceding `uv`, so
`β ∉ M(ψ, u)` always holds there (proved as part of Lemma 5.4). All later results in
[BernshteynD23] and [Dhawan24] are unchanged.

**Lean.** `Vizing.MSVA.lemma_5_3` in `Vizing/MSVA/ChainAlg.lean`, and `Vizing.MSVA.lemma_5_4` in
`Vizing/MSVA/MSVAInv.lean`.

## 2. [BernshteynD23], Lemma 5.7

**Kind.** Proof gap.

**Where.** [BernshteynD23], Section 5.2, proof of Lemma 5.7 (property `Chain1`), and [Dhawan24],
Appendix A.

**What is wrong.** To prove `deg(vEnd(F_j); φ, α_j β_j) = 1` for every `0 ≤ j ≤ k`, the proof
argues that `M(ψ_i, vEnd(F_j)) = M(ψ_{i+1}, vEnd(F_j))` for every `0 ≤ i < j`. In the case
`j = i + 1`, it claims `vEnd(F_j) ∉ Start(F_j)` "by construction", so `vEnd(F_j)` cannot be
`vEnd(P_i)` (whose missing set changes when `P_i` is shifted). That claim is false in two cases.
First, even in simple graphs, `NextChain` can return a length-`1` fan `F_j = (xy)` (when `NextFan`
returns `j = 1` and the `else` branch of Algorithm 5.2 chooses `F' = F|1 = (xy)`), in which case
`End(F_j) = Start(F_j)` and `vEnd(F_j) = vStart(F_j) ∈ Start(F_j)`. Second, in multigraphs
([Dhawan24]), `End(F_j)` can be an edge parallel to `Start(F_j)`, so again
`vEnd(F_j) = vStart(F_j) ∈ Start(F_j)`. In both cases `M(ψ_{j-1}, vEnd(F_j))` and
`M(ψ_j, vEnd(F_j))` differ because shifting `P_{j-1}` frees `β_{j-1}` at `vStart(F_j)`.

**Fix.** Prove `deg(vEnd(F_j); ψ_i, α_j β_j) = deg(vEnd(F_j); ψ_{i+1}, α_j β_j)` directly instead
of asserting equality of the full missing sets. When `i = j - 1` and `vEnd(F_j) = vStart(F_j)`,
`NextFan` excludes `β_{j-1}` from the colors available at `vStart(F_j)`, so `vEnd(F_j) = y` implies
`δ ≠ β_{j-1}` (Lemma A.2). Hence the `{γ, δ} = {α, β}` branch of Lemma 5.3 cannot occur, and
`{α_j, β_j} ∩ {α_{j-1}, β_{j-1}} = ∅`. Because `vStart(F_j) ∉ V(F_{j-1})` by the non-intersecting
property, shifting `F_{j-1} + P_{j-1}` alters only colors in `{α_{j-1}, β_{j-1}}` at `vStart(F_j)`,
leaving `deg(vEnd(F_j); ·, α_j β_j)` unchanged. For `i < j - 1` or `vEnd(F_j) ≠ vStart(F_j)`, the
original argument applies. Both `Chain1` and `Chain2` of Lemma 5.7 hold in full multigraph
generality, and no later result changes.

**Lean.** `Vizing.MSVA.lemma_A_2` in `Vizing/MSVA/FanSpec.lean`, `Vizing.MSVA.lemma_5_3` in
`Vizing/MSVA/ChainAlg.lean`, and `Vizing.MSVA.lemma_5_7` in `Vizing/MSVA/ChainProps.lean`.

## 3. [BernshteynD23], Definition 3.6, and [Dhawan24], Definition 2.6

**Kind.** Statement mistake.

**Where.** [BernshteynD23], Section 3.3, Definition 3.6 (used in Lemma 3.9); [Dhawan24], Section
2.2, Definition 2.6 (used in Appendix A, Lemma A.1).

**What is wrong.** Both definitions begin with "suppose that `F` is not `φ`-happy" before defining
`(φ, αβ)`-hopeful, successful, and disappointed fans. However, `FirstFan` (Algorithm 3.1 of
[BernshteynD23] and Algorithm A.1 of [Dhawan24]) terminates on a happy fan only when the chosen
minimum missing color `β(y_k)` belongs to `M(φ, x)`, not whenever `M(φ, x) ∩ M(φ, y_k) ≠ ∅`. As a
result, `FirstFan` can return `(F, β, j)` with `β ∉ M(φ, x)` where both `F` and `F|j` are already
`φ`-happy via other colors, falsifying Lemma 3.9 of [BernshteynD23] (and Lemma A.1 of [Dhawan24])
read literally. For a counterexample on a `7`-vertex simple graph with `Δ = 3` and `κ = 4`, let `x`
have neighbors `y_0, y_1, y_2` with `φ(xy_0) = ⊥`, `φ(xy_1) = 1`, `φ(xy_2) = 2`, and add colored
edges `y_0 a` (color `2`), `y_0 b` (color `4`), `y_1 c` (color `3`), and `y_2 a` (color `3`). Then
`M(φ, x) = {3, 4}`, `M(φ, y_0) = {1, 3}`, `M(φ, y_1) = {2, 4}`, and `M(φ, y_2) = {1, 4}`.
Algorithm `FirstFan` builds `F = (xy_0, xy_1, xy_2)` with minimum missing colors `1, 2, 1` and returns
`(F, β = 1, j = 1)` with `β = 1 ∉ M(φ, x)`. Yet `F` is `φ`-happy via color `4 ∈ M(φ, x) ∩ M(φ, y_2)`
and `F|1 = (xy_0)` is `φ`-happy via color `3 ∈ M(φ, x) ∩ M(φ, y_0)`. Under the literal wording of
Definition 3.6, neither `F` nor `F|1` can be `(φ, αβ)`-successful.

**Fix.** Remove the clause "suppose that `F` is not `φ`-happy" from Definition 3.6 of
[BernshteynD23] and Definition 2.6 of [Dhawan24], matching the definition of a hopeful edge (which
has no such restriction): a `φ`-shiftable fan `F` with pivot `x` and end vertex `y` is
`(φ, αβ)`-hopeful whenever `deg(x; φ, αβ) < 2` and `deg(y; φ, αβ) < 2`. Every proof using hopeful
or successful fans relies only on these degree bounds, and the loop invariant of Algorithm 5.3
already says "`F` is either `ψ`-happy or `(ψ, αβ)`-hopeful". Lemma 3.9, Lemma A.1, and all later
results hold unchanged.

**Lean.** `Vizing.MSVA.IsHopefulFan`, `Vizing.MSVA.IsSuccessfulFan`, and
`Vizing.MSVA.IsDisappointedFan` in `Vizing/MSVA/Fan.lean`.

## 4. [BernshteynD23], Algorithm 5.3 and Lemma 6.6

**Kind.** Proof gap.

**Where.** [BernshteynD23], Section 5.2, Algorithm 5.3 (`Multi-Step Vizing Algorithm`, line 1 and
the remark following it), and Section 6, proof of Lemma 6.6 (and [Dhawan24], Appendix A).

**What is wrong.** Two running-time claims in the proof of Lemma 6.6 do not match Algorithm 5.3 as
written. First, line 1 of Algorithm 5.3 resets `visited(e) ← 0` and `visited(v) ← 0` for every
`e ∈ E` and `v ∈ V`, which takes `Θ(n + m)` time per call. Lemma 6.6 ignores this initialization
cost when bounding `t` iterations by `O(ℓ t)`, whereas Propositions C.3 and C.5 require expected
time `poly(Δ) · log(n / λ)`, which can be much smaller than `n + m`. Second, the proof of Lemma 6.6
states that updating the missing-color sets `M(·)` takes `O(Δ)` time per change, yet bounds each
forward step and rollback in Cases 1 and 2 by `O(ℓ)` and `O((|d_i| + 1) ℓ)` instead of including
the `O(Δ)` factor for missing-color queries and fan construction.

**Fix.** Allocate the `visited` arrays once in zeroed memory and, when a call to Algorithm 5.3
finishes or aborts at its step cutoff, reset only the vertices and edges recorded on the active
chain stack. That eliminates the `Θ(n + m)` initialization cost. Compute `min M(φ, z)` by scanning
colors `1, …, deg_G(z) + μ` (at most `2Δ` colors) with `O(1)` color-incidence lookups, so each fan
construction and path shift takes `O(Δ(Δ + ℓ))` time (with `O(Δ + ℓ)` model steps per step). Over
`t` iterations, the total rollback length is at most `t` as in Lemma 6.6, giving total word-RAM
time `O(Δ²(Δ + ℓ) t)`. Absorbing the extra polynomial factor in `Δ` into the `poly(Δ)` bound leaves
Propositions C.3 and C.5 and Corollary C.1 unchanged.

**Lean.** `Vizing.MSVA.msvaInit_stepCount_le` and `Vizing.MSVA.msvaStep_stepCount_le` in
`Vizing/MSVA/Properties.lean` (model step counts), and `Vizing.MSVAProg.msvaAttemptProg`,
`Vizing.MSVAProg.msvaAttemptProg_proposition_C_3`, and
`Vizing.MSVAProg.msvaAttemptProg_proposition_C_5` in `Vizing/MSVAProg/MSVAProg.lean` (word-RAM
program).

## 5. [Dhawan24], Lemma A.2

**Kind.** Misprint.

**Where.** [Dhawan24], Appendix A, Lemma A.2 (third bullet).

**What is wrong.** The third bullet of Lemma A.2 states that when `δ ∉ M(φ, x) ∪ {β}`, "either `F`
or `F'` is `(φ, γδ)`-successful for *some* `γ ∈ M(φ, x) \ {α}`". However, Algorithm 5.2
(`NextChain`, line 9) does not search over `γ`. Instead it sets `γ ← min(M(φ, x) \ {α})`. Knowing only that
some `γ` works does not imply that this specific `γ` makes `F` or `F'` successful.

**Fix.** Replace "for some `γ ∈ M(φ, x) \ {α}`" by "for all `γ ∈ M(φ, x) \ {α}`", as in
[BernshteynD23, Lemma 3.10]. The proof of Lemma A.2 ("follows identically to that of Lemma A.1")
already proves this stronger universal statement: every `γ ∈ M(φ, x) \ {α}` is missing at `x` and
appears on no edge of `F`, so `F` and `F'` are both `(φ, γδ)`-hopeful and at least one of them is
`(φ, γδ)`-successful. No later result changes.

**Lean.** `Vizing.MSVA.lemma_A_2` in `Vizing/MSVA/FanSpec.lean`.

## 6. [Dhawan24], proof of Fact 2.7

**Kind.** Misprint.

**Where.** [Dhawan24], Section 2.2, proof of Fact 2.7.

**What is wrong.** Given a `φ`-shiftable fan `F = (e_0, …, e_{k-1})` with pivot `x`, end vertex
`y = vEnd(F)`, shifted coloring `ψ = Shift(φ, F)`, and `I = {0 ≤ i < k - 1 : e_i ∈ E_G(x, y)}`, the
proof writes `M(ψ, y) = M(φ, y) ∪ {φ(e_i) : i ∈ I} \ {φ(e_{i+1}) : i ∈ I}`. This omits the color
`φ(e_{k-1})` that vertex `y` gains when shifting `F` uncolors its last edge `e_{k-1}`. For a
minimal counterexample, take a simple-graph fan `F = (e_0, e_1)` of length `2` where `y = vEnd(F)`
is incident only to `e_1` and `φ(e_1) = c`: then `I = ∅` and `c ∈ M(ψ, y) \ M(φ, y)`, whereas the
printed formula claims `M(ψ, y) = M(φ, y)`.

**Fix.** Include `φ(e_{k-1})` among the colors gained by `y`: a color `c` lies in `M(ψ, y)` if and
only if `c ∈ M(φ, y) ∪ {φ(e_i) : i ∈ I} ∪ {φ(e_{k-1})}` and `c ∉ {φ(e_{i+1}) : i ∈ I}` (since
distinct colored edges at `x` have distinct colors, `φ(e_{k-1})` does not belong to
`{φ(e_{i+1}) : i ∈ I}`). Adding a color to `M(ψ, y)` can only decrease `deg(y; ψ, αβ)`, so the
proof's inequality `deg(y; ψ, αβ) ≤ deg(y; φ, αβ) < 2` still holds. Fact 2.7 and all later results
are unchanged.

**Lean.** `Vizing.MSVA.mem_miss_shift_fan_of_ne` and `Vizing.MSVA.fact_2_7` in
`Vizing/MSVA/Fan.lean`.

## 7. [Dhawan24], Appendix A, Lemma 6.3 for multigraphs

**Kind.** Missing proof.

**Where.** [Dhawan24], Appendix A, end of Appendix A ("The rest of the proof of Theorem 1.6 is
identical to that in [BernshteynD23], *mutatis mutandis*"), referring to [BernshteynD23], Section
6, Lemma 6.3 and its inner Claim.

**What is wrong.** In [BernshteynD23], the Claim inside the proof of Lemma 6.3 counts the possible
previous tuples `(u'v', u', ℓ_t)` given `vEnd(P_k) = vStart(F̃)` by choosing adjacent vertices: it
chooses `Pivot(F̃)` among the at most `Δ` neighbors of `vStart(F̃)` and concludes that `End(P_k)` is
the unique edge between them, and similarly chooses `v'` among neighbors of `vEnd(F)` and `u'`
among neighbors of `v'` to determine `u'v'`. In a multigraph, two vertices may have up to `μ`
parallel edges between them, so specifying endpoints does not determine the edges `End(P_k)`,
`End(F)`, or `Start(F) = u'v'`. In addition, the palette has size `κ = Δ + μ ≤ 2Δ` rather than
`Δ + 1`, allowing up to `κ` choices for the second color of `P_k`. [Dhawan24] leaves out the
multigraph version of this counting argument.

**Fix.** Choose incident edges directly instead of pairs of vertices. Given `vStart(F̃)`, pick the
edge `End(P_k)` among the at most `Δ` edges incident to `vStart(F̃)` (fixing both `End(P_k)` and
`Pivot(F̃)`), and pick the other color of `P_k` from `[κ]` (at most `κ ≤ 2Δ` choices). Following
the maximal `{α, β}`-path under `φ` from `End(P_k)` on the side of `Pivot(F̃)` uniquely determines
`vEnd(F)` by Lemma 5.7 (`Chain1` and `Chain2`). Next, pick the edge `End(F)` among the at most `Δ`
edges incident to `vEnd(F)` (fixing `v' = Pivot(F)`), and pick `Start(F)` among the at most `Δ`
edges incident to `v'` (fixing `u' = vStart(F)`). Together these determine `ℓ_t = length(P_k)` and
yield at most `Δ · κ · Δ · Δ = κ Δ³ ≤ 2 Δ⁴` candidates instead of `Δ⁴`. Applying the same
edge-picking adjustment in Cases 2 and 3 of Lemma 6.3 changes the constants by at most a constant
factor (using `κ ≤ 2Δ`), which stays inside the polynomial weight `wt(D)` and preserves the
entropy-compression bound of [BernshteynD23, Theorem 6.1] and Proposition C.5.

**Lean.** `Vizing.MSVA.claim_prev_mem_candidates` in `Vizing/MSVA/ClaimCount.lean`, and
`Vizing.MSVA.lemma_6_3` in `Vizing/MSVA/Counting.lean`.
