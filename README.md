# Vizing's theorem in near-linear time, in Lean

This repository contains a Lean 4 proof of Theorems 1.1 and 3.1 and Corollary C.1 (parts 1 and 2)
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem
in Near-Linear Time* ([arXiv:2410.05240v3](https://arxiv.org/abs/2410.05240v3)).

> **Theorem 1.1.** There is a randomized algorithm that, given any simple undirected graph
> `G = (V, E)` on `n` vertices and `m` edges with maximum degree `Δ`, finds a `(Δ + 1)`-edge
> coloring of `G` in `O(m log n)` time with high probability.

Each algorithm is one program for a randomized word RAM. The proof shows that on every input,
with high probability, the program outputs a correct coloring within the time bound.

```lean
theorem Vizing.theorem_1_1 : EdgeColoringStatement
theorem Vizing.theorem_3_1 : BipartiteEdgeColoringStatement
theorem Vizing.corollary_C_1_1 : SmallDegreeEdgeColoringStatement
theorem Vizing.corollary_C_1_2 : SmallDegreeMultigraphEdgeColoringStatement
```

[`Comparator/Challenge.lean`](Comparator/Challenge.lean) states the four theorems, and
[`Comparator/Solution.lean`](Comparator/Solution.lean) proves them. The challenge imports only
Mathlib: it repeats the five files of the statements word for word, so it can be checked without
the library.

The formalization found places where the paper is wrong or leaves a step out. The proofs here fix
them. [`corrections/paper.md`](corrections/paper.md) describes each one, and
[`paper/vizing-near-linear-corrected.pdf`](paper/vizing-near-linear-corrected.pdf) is a copy of the
paper with each one corrected in place. [`corrections/cited.md`](corrections/cited.md) does the
same for the two cited works whose results the proofs use.

- The theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.
- The library has about 500 files and 360,000 lines of Lean, excluding dependencies.

## The statements

| Theorem | Statement | Graph | Colors | Time | Space |
| --- | --- | --- | --- | --- | --- |
| `theorem_1_1` | `EdgeColoringStatement` | simple | `Δ + 1` | `O(m log n)` | `O(n + m)` |
| `theorem_3_1` | `BipartiteEdgeColoringStatement` | bipartite | `Δ` | `Õ(m)` | none |
| `corollary_C_1_1` | `SmallDegreeEdgeColoringStatement` | simple, no isolated vertex | `Δ + 1` | `O(m log Δ)` | `O(m)` |
| `corollary_C_1_2` | `SmallDegreeMultigraphEdgeColoringStatement` | loopless multigraph, no isolated vertex | `Δ + μ` | `O(m log Δ)` | `O(m)` |

The statements are in [`Vizing/Statement/Main.lean`](Vizing/Statement/Main.lean). Each says: there
are a word size constant `c` and one program `P` (and for Theorem 3.1 an exponent `k`) such that
for every constant `d` there is a constant `K` with the following property. For every graph of
the given kind on `n` vertices and every list of its edges, with probability at least `1 - n^{-d}`
over the random bits, `P` halts on the list, at the given word size, with a coloring that uses the
given number of colors, within `K · (f + 1)` steps, where `f` is the time bound of the table.

- The input is `n`, then `m`, then the two ends of each edge, in any order
  ([`Vizing/Statement/Graph.lean`](Vizing/Statement/Graph.lean)). Each edge of a simple graph
  appears once. A multigraph is the list of its edges, where parallel edges are separate entries,
  and has no loops ([`Vizing/Statement/Multigraph.lean`](Vizing/Statement/Multigraph.lean)).
- The output is the list of the colors of the edges, in the order of the input. Edges with a
  common end get distinct colors, and every color is in `{1, …, κ}` for the number `κ` of colors
  of the table.
- Corollary C.1 has an assumption that the paper does not have: no vertex is isolated. The
  paper's proof bounds the failure probability in terms of `m`, and with isolated vertices `n` can
  be as large as one likes for the same `m` and `Δ`. See `corrections/paper.md`, "Corollary C.1,
  isolated vertices".
- Theorem A.1 (Vizing's theorem for multigraphs in `O(m log n)` time) is not stated. In a
  multigraph `Δ` can be much larger than any power of `n`, and then the paper's proof gives
  `O(m (log Δ + log n))`, not `O(m log n)` (see `corrections/paper.md`, "Theorem A.1, the time
  bound"). Corollary C.1, part 2, states the bound that the proof does give. Shannon's theorem
  (Theorem B.1 and part 3 of Corollary C.1) is not stated.

[`Checks/StatementExamples.lean`](Checks/StatementExamples.lean) checks the definitions on small
graphs.

## Readings of the paper

The docstring of [`Vizing/Statement/Main.lean`](Vizing/Statement/Main.lean) explains how the
statements read the paper. In short:

- An algorithm is one program. Its random bits come from the instruction `rand`.
- Time `O(f)` means at most `K · (f + 1)` steps for a constant `K`, and logarithms are base 2.
  `Õ(m)` is `O(m (log n)^k)` for a constant `k`, and `O(m log Δ)` is `O(m (log Δ + 1))`.
- "With high probability" means with probability at least `1 - n^{-d}` for every constant `d`. The
  program does not depend on `d`, and `K` may. For `n ≤ 1` the statements use `2` in place of `n`.
- "Bipartite" is Mathlib's `SimpleGraph.IsBipartite`. The program is not given the two sides.

## The machine model

The machine is the word RAM of the package [WordRAM](https://github.com/mahdi-jfri/WordRam)
(`WordRAM/Model.lean`, pinned in [`lakefile.toml`](lakefile.toml)). A program is a list of
procedures. Every operation on words costs one step, whatever the values are, and a call costs as
much as a frame of constant size. The instruction `rand` gives a random word, uniform and
independent of the others. Vertex and edge names are words, as in the standard word RAM. The
package also provides the program logic, the proof tactics and the linking of programs that the
proofs use.

Words have `Θ(log N)` bits, where `N` is the length of the input plus its largest number plus two.
For Theorem 3.1 the word size is `wordSize c`, which is `c` times the number of bits of `N`. For
Theorem 1.1 and Corollary C.1 it is `linearWordSize c` (`WordRAM/Space.lean`), which is the number
of bits of `N` plus `c`. The second form bounds the memory of the run (see the next section).

## Space

The theorems of the paper bound only the time, but the paper says that its data structures use
`O(m)` space (Sections 5.2 and 9). The statements of Theorem 1.1 and Corollary C.1 bound the space
of the whole run, by `O(n + m)` and `O(m)`. Without such a bound, a program could replace the
hashmaps by tables indexed by a vertex and a color, since the memory of the model starts at zero.
Theorem 3.1 has no space bound, since the paper does not discuss the space of Section 3.

The bound uses the two definitions of `WordRAM/Space.lean`. At the word size `linearWordSize c`, a
run can address at most `2^{c+1} · N` cells. The program has no recursion
(`WordRAM.Program.IsNonRecursive`), so its call stack holds at most one frame of each procedure.
The programs of the proofs are written with recursion, and WordRAM compiles them into programs
without it (`WordRAM/Derec/`).

## The dictionaries

Section 9 keeps its maps and sets in the dictionaries of Proposition 5.6, which the paper cites
from [DietzfelbingerH90] (Dietzfelbinger and Meyer auf der Heide, ICALP 1990,
doi:10.1007/BFb0032018).
For `k` operations, each operation takes `O(1)` time, the space is `O(k)`, and the failure
probability is `O(1/k^7)`. The library proves Proposition 5.6 for a program
(`Vizing.proposition_5_6`). The program follows the dictionary of [DietzfelbingerH90]: two levels
of hash tables, with second-level tables of quadratic size, doubling of capacity, and a constant
amount of rebuilding work per insertion. It changes the construction in these ways:

- The hash functions are random polynomials over a prime field, in place of the hash class of
  [DietzfelbingerH90], Section 2. A fixed table of 20 entries replaces its extra queue dictionary
  (Section 5). This changes only the constants.
- Keys are pairs of words. The program first maps them, by multiply-shift hashing, to numbers of
  `O(log k)` bits, so that its arithmetic on them takes `O(1)` time.
- The program cannot store a table of primes, so it finds a random prime with the Miller–Rabin
  test when it builds the dictionary. It then reduces modulo this prime in `O(1)` time by Barrett
  reduction.
- Memory is never freed, so each second-level table alternates between two buffers. This keeps
  the total memory `O(k)`.
- A linear-scan fallback keeps every answer correct even when the hashing fails, and lets the
  program notice in `O(1)` time that it has failed, so that it can restart.

The module docstring of `Vizing/Dict/Prop56.lean` gives the details.

A failure probability of `O(1/k^7)` is not `n^{-d}` for every `d`. So when an operation runs over
its budget of steps, the program builds a new dictionary with fresh random bits
(`Vizing.Dict.restart_theorem_1_1` and `Vizing.Dict.restart_corollary_C_1`). The whole run uses
one dictionary, of capacity `Θ(m)`, for all the maps of Section 9.

## Cited results

The library proves every result of another work that the proofs use, or the case that they use:

- the Euler partition (`Vizing.eulerPartitionModel_spec`);
- the binomial tail bound of Lemma 10.1 (`Vizing.binomial_lower_tail`);
- Proposition 5.6, from [DietzfelbingerH90] (doi:10.1007/BFb0032018) (`Vizing.proposition_5_6`);
- Propositions C.3 and C.5, from [BernshteynD23] (arXiv:2303.05408v5) and [Dhawan24]
  (arXiv:2307.06579v3), for the Multi-Step Vizing Algorithm (`Vizing.MSVA.proposition_C_3_model`
  and `Vizing.MSVA.proposition_C_5_model`).

[`corrections/cited.md`](corrections/cited.md) lists the places where [BernshteynD23] and
[Dhawan24] had to be corrected.

## Where the proof departs from the paper

The statements are the paper's, read as above, with the changes to Corollary C.1 and Theorem A.1
of "The statements". The proofs follow the paper. Where a statement, an algorithm or a step of a
proof is wrong as written, the proofs make the smallest change that repairs it, and
[`corrections/paper.md`](corrections/paper.md) gives each one with the Lean names that prove it.
It has 32 entries:

- 3 results that are false as written: Claim 7.11, Claim 8.2 with Lemma 8.8, and Claim 8.4.
  Their corrected forms are enough for the proofs.
- 8 steps of algorithms that fail as written: the Euler partition, which cannot always give halves
  of maximum degree `⌈Δ/2⌉`, the Euler partition of a multigraph, Case 3 of `Prune-Vizing-Fans`,
  two steps of `Update-Path`, `Prime-U-Fans`, `Activate-U-Fans` and `Insert_U`.
- 13 steps of proofs that do not follow as written, 2 steps that the paper leaves out, 1 claim
  that fails in a trivial case, and 5 misprints.

Only the two changes of "The statements" reach the theorems.

Besides these corrections, the proofs make a few choices that the paper leaves open:

- **The dictionaries**, as described above.
- **The two least common colors in Section 3.** In the proof of Theorem 3.1 the paper keeps the
  number of edges of each color in a balanced search tree. The program keeps the list of colors
  sorted by these numbers instead, which the paper suggests in Section 9 (in a footnote on the
  color classes). An update then takes `O(1)` time, not `O(log Δ)`.
- **The copies of Lemma 3.2.** The `Θ(log n)` copies of Algorithm 1 run in turn, one step of each,
  on a common clock. Each copy keeps its own view of the coloring, and the first copy to finish
  wins (see `corrections/paper.md`, "Lemma 3.2, copies in parallel").

## Layout

| Path | Contents |
| --- | --- |
| `Vizing/Statement` | the statements of the four theorems |
| `Vizing/Graph`, `Coloring`, `Multi` | graphs, edge lists, partial colorings, alternating paths, the Euler partition, and their multigraph forms |
| `Vizing/Prob` | probability: the binomial tail, Proposition 10.3 (Appendix D), and stochastic domination |
| `Vizing/Dict`, `DictWrap` | Proposition 5.6, the restarts, and the one dictionary of the run |
| `Vizing/DS`, `DS9` | the data structures of Section 9 |
| `Vizing/Bipartite`, `Sec3Prog`, `Sec3Top`, `Final31` | Section 3 and Theorem 3.1 |
| `Vizing/ConstructUFans`, `Sec7Prog`, `FanProg` | Vizing fans and `Construct-U-Fans` (Sections 4 and 7) |
| `Vizing/ColorUFans`, `Sec8Prog` | `Color-U-Fans` (Section 8) |
| `Vizing/Final`, `ExtendProg`, `BatchProg`, `Sec10Prog`, `Pipeline`, `Final11` | Section 10 and Theorem 1.1 |
| `Vizing/MultiConstruct`, `MultiConstructProg` | the multigraph forms of Sections 4 to 8 (Appendix A) |
| `Vizing/MSVA`, `MSVAProg` | the Multi-Step Vizing Algorithm of [BernshteynD23] and [Dhawan24] (Propositions C.3 and C.5) |
| `Vizing/SmallDelta`, `AppCProg`, `FinalC1` | Appendix C and Corollary C.1 |
| `Checks` | the axiom check, and checks of the definitions on small examples |
| `Comparator/Challenge.lean` | the statements, for comparator, with only Mathlib imports |
| `Comparator/Solution.lean` | the theorems |
| `corrections` | the corrections to the paper and to the cited works |
| `paper` | the corrected copy of the paper, from its LaTeX source |

The docstrings cite the paper by section and result number. Some also give lines of a file of the
paper's LaTeX source, such as `build-ufans.tex:273`. These are lines of the source of version 3 on
arXiv. The corrected copy in `paper/` adds text to these files, so its line numbers differ.

## Build

The build uses Lean `v4.35.0` and Mathlib `56a0058`. To download Mathlib's prebuilt files and
build, run from the repository root:

```sh
lake exe cache get
lake build
```

The build prints two warnings from WordRAM and four expected `sorry` warnings, one for each
statement of `Comparator/Challenge.lean`.

The corrected copy of the paper is built by `paper/build.sh`, with `pdflatex` and `bibtex`.

## Checking

The build above also builds `Checks/Axioms.lean`, which fails unless every declaration of the
library uses only `propext`, `Classical.choice` and `Quot.sound`.

[`comparator.json`](comparator.json) sets up [comparator](https://github.com/leanprover/comparator)
for `Comparator/Challenge.lean` and `Comparator/Solution.lean`. Comparator checks that the four
theorems of the solution have the statements of the challenge, that every definition the
statements use is the same in both, and that the proofs use only the three axioms. It also checks
the proofs again with the independent kernel `nanoda`. Lean `v4.35.0` includes comparator as
`lake comparator`, which needs [bubblewrap](https://github.com/containers/bubblewrap) (`bwrap`).
`nanoda_bin` is in the `bin` directory of the Lean toolchain. After the build above, run:

```sh
PATH="$(dirname "$(elan which lean)"):$PATH" lake comparator
```

Comparator writes the export of the solution, about 2.3 GB, to the temporary directory. If `/tmp`
is small, point `TMPDIR` to a directory with enough space.
We have run comparator with this configuration and the default stack size, and it accepts the
solution.

The paper is licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/), and so is
the corrected copy in `paper/`. The rest of this repository is licensed under
[Apache-2.0](LICENSE).
