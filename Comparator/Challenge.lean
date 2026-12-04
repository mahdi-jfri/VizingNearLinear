module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.List.GetD
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure

/-!
# Vizing's theorem in near-linear time: the statements to be proved

This file states four results of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon
and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), with every definition
they use. It imports only Mathlib. In each, one randomized program of the word RAM reads a graph
on `n` vertices with `m` edges, maximum degree `Δ` (and maximum multiplicity `μ`), as the list of
its edges, and with probability at least `1 - n^{-d}` (for every constant `d`) halts with an edge
coloring within the time bound. In Theorem 1.1 the program also runs in space `O(n + m)`, and in
Corollary C.1 in space `O(m)` (no vertex is isolated, so `n ≤ 2m`): it has no recursion, and its
words have `⌊log₂ N⌋ + 1 + c` bits, where `N` is the length of the input plus its largest number
plus two (`WordRAM/Space.lean`).

* `Vizing.theorem_1_1`: Theorem 1.1. A simple graph, `Δ + 1` colors, `O(m log n)` steps,
  space `O(n + m)`.
* `Vizing.theorem_3_1`: Theorem 3.1. A bipartite graph, `Δ` colors, `O(m (log n)^k)` steps.
* `Vizing.corollary_C_1_1`: Corollary C.1, part 1. A simple graph without isolated vertices,
  `Δ + 1` colors, `O(m log Δ)` steps, space `O(m)`.
* `Vizing.corollary_C_1_2`: Corollary C.1, part 2. A loopless multigraph without isolated
  vertices, `Δ + μ` colors, `O(m log Δ)` steps, space `O(m)`.

(The paper's words for Corollary C.1 have no assumption on isolated vertices;
`Vizing/Statement/Main.lean` explains why the statement needs it.)

The definitions come from five files of the library, in this order: the machine of
`WordRAM/Model.lean` and the definitions of space of `WordRAM/Space.lean` (of the WordRAM
package), then `Vizing/Statement/Graph.lean`, `Vizing/Statement/Multigraph.lean` and
`Vizing/Statement/Main.lean`. Each part below is one of these files without its `module` line
and imports, byte for byte, followed by `end`, which closes the section that the part opens. The
file `Comparator/Solution.lean` proves the theorems about the library's definitions, which have
the same names, and comparator checks that the definitions of this file and of the library are
the same.
-/

-- The body of `WordRAM/Model.lean`.

/-!
# The machine model

A statement that an algorithm exists and runs within a time bound needs a model of computation.
This file is the model. It is the part of the library a reader must check to know what such a
statement says; everything else in the library is proved from it.

The model is a randomized word RAM. Programs are data, every step is counted, and every value is
a word.

* **Words.** A run has a word size `w`. Every value that the program computes or stores must be
  less than `2 ^ w`; an operation whose result does not fit stops the run with no answer. So
  memory addresses are also less than `2 ^ w`. The word size of a run on an input is
  `wordSize c input`, which is `c` times the number of bits needed to write the length of the
  input or any of its numbers. Each statement about running times picks its own constant `c`.
* **Unit cost.** Each operation on words costs one, whatever the values are, as in the standard
  word RAM of algorithm design. A log-cost RAM would charge `log n` for each operation instead.
* **Memory.** One global memory `ℕ → ℕ`, which starts with the input at addresses
  `0, …, len - 1` and zero elsewhere. A program writes its output at the start of memory.
* **Procedures.** A program is a list of procedures, and procedure 0 is the entry point. Each
  running procedure has its own registers, which start with the arguments of the call and zero
  elsewhere. A register is named by a constant in the program text, so each procedure uses a
  fixed number of registers, and a call costs as much as a constant-size stack frame.
* **Randomness.** A run reads an infinite sequence `ω : ℕ → Bool` of random bits. The statement
  `rand r` puts a random word into register `r`, made of the next `w` bits, at unit cost.
  Probabilities are taken for `ω` drawn from `coins`, under which the bits are independent and
  uniform, so each random word is uniform on `0, …, 2 ^ w - 1` and independent of the others.
  A program with no `rand` statement is deterministic (`Program.IsDeterministic`).

The semantics `exec` is a function with fuel. Fuel only bounds the depth of the evaluation, so
that the definition terminates; it does not limit the running time, which is the cost.
-/

@[expose] public section

namespace WordRAM

/-- Binary operations on words. Comparisons give 1 for true and 0 for false. Subtraction stops at
0, division by 0 gives 0, and the remainder of `a` by 0 is `a`, as for `ℕ` in Lean. The bitwise
operations and shifts are those of the standard word RAM. -/
inductive BinOp
  | add | sub | mul | div | mod | lt | eq | and | or | xor | shiftLeft | shiftRight
  deriving DecidableEq, Repr

/-- The value of a binary operation, before the check that it fits in a word. -/
def BinOp.eval : BinOp → ℕ → ℕ → ℕ
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .lt, a, b => if a < b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .and, a, b => a &&& b
  | .or, a, b => a ||| b
  | .xor, a, b => a ^^^ b
  | .shiftLeft, a, b => a <<< b
  | .shiftRight, a, b => a >>> b

/-- Expressions. `reg r` reads register `r` of the running procedure, and `load a` reads the
memory cell whose address is the value of `a`. -/
inductive Expr
  | const (k : ℕ)
  | reg (r : ℕ)
  | load (addr : Expr)
  | bin (op : BinOp) (a b : Expr)
  deriving Repr

/-- The number of operations in an expression. Evaluating it costs this much. -/
def Expr.size : Expr → ℕ
  | .const _ => 1
  | .reg _ => 1
  | .load a => a.size + 1
  | .bin _ a b => a.size + b.size + 1

/-- The memory and the registers of the running procedure, and the position of the next random
bit to be read. -/
structure State where
  mem : ℕ → ℕ
  regs : ℕ → ℕ
  pos : ℕ

/-- The value of an expression at word size `w`, or `none` if a constant or the result of an
operation is not less than `2 ^ w`. Registers and memory hold only words, since everything stored
there passed this check or came from the input. -/
def Expr.eval (w : ℕ) (st : State) : Expr → Option ℕ
  | .const k => if k < 2 ^ w then some k else none
  | .reg r => some (st.regs r)
  | .load a => (a.eval w st).map st.mem
  | .bin op a b =>
    match a.eval w st, b.eval w st with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- The values of a list of expressions, or `none` if one of them has no value. -/
def evalArgs (w : ℕ) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match e.eval w st, evalArgs w st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- The total size of a list of expressions. -/
def argsSize : List Expr → ℕ
  | [] => 0
  | e :: es => e.size + argsSize es

/-- Statements.
* `assign r e` puts the value of `e` in register `r`.
* `store a e` puts the value of `e` in the memory cell at the value of `a`.
* `rand r` puts the next random word in register `r` (see `readWord`).
* `cond e s t` runs `s` if `e` is nonzero and `t` otherwise.
* `loop e s` runs `s` while `e` is nonzero.
* `call r f args` runs procedure `f`. Its registers start with the values of `args` in
  registers `0, 1, …` and 0 everywhere else. Its return value goes to register `r`.
* `ret e` ends the running procedure with the value of `e`. A procedure that ends without
  `ret` returns 0. -/
inductive Stmt
  | nop
  | assign (r : ℕ) (e : Expr)
  | store (addr val : Expr)
  | rand (r : ℕ)
  | seq (s t : Stmt)
  | cond (e : Expr) (s t : Stmt)
  | loop (e : Expr) (body : Stmt)
  | call (r : ℕ) (f : ℕ) (args : List Expr)
  | ret (e : Expr)
  deriving Repr

/-- A program: the bodies of its procedures. Procedure 0 is the entry point. -/
structure Program where
  procs : List Stmt
  deriving Repr

/-- `s` contains no `rand` statement. -/
def Stmt.NoRand : Stmt → Prop
  | .rand _ => False
  | .seq s t => s.NoRand ∧ t.NoRand
  | .cond _ s t => s.NoRand ∧ t.NoRand
  | .loop _ body => body.NoRand
  | _ => True

/-- `p` is deterministic: none of its procedures contains a `rand` statement, so it never reads
the random bits. `Checks/StatementExamples.lean` proves that its runs are then the same for every
sequence of random bits (`runsTo_iff_of_isDeterministic`). -/
def Program.IsDeterministic (p : Program) : Prop :=
  ∀ s ∈ p.procs, s.NoRand

/-- The word whose binary digits are the `w` bits `ω pos, …, ω (pos + w - 1)`, lowest digit
first. It is less than `2 ^ w`. -/
def readWord (ω : ℕ → Bool) (pos : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => (if ω pos then 1 else 0) + 2 * readWord ω (pos + 1) w

/-- How a statement ended: normally, or by `ret` with a value. -/
inductive Outcome
  | normal
  | returned (v : ℕ)
  deriving DecidableEq, Repr

/-- Run statement `s` of program `p` from state `st`, at word size `w`, with random bits `ω`. The
result is how the statement ended, the new state, and the cost. Every statement costs one plus
the sizes of the expressions it evaluates, plus the costs of the statements it runs.

The result is `none` when a value does not fit in a word, when a call names a procedure that
does not exist, or when the run needs more than `fuel` levels of evaluation. Fuel bounds only the
depth of the evaluation, so that this function terminates: more fuel never changes a result
that is not `none`. -/
def exec (w : ℕ) (p : Program) (ω : ℕ → Bool) : ℕ → Stmt → State → Option (Outcome × State × ℕ)
  | 0, _, _ => none
  | fuel + 1, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st, e.eval w st with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ω st.pos w), pos := st.pos + w }, 1)
    | .seq s t =>
      match exec w p ω fuel s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec w p ω fuel t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st with
      | none => none
      | some v =>
        match exec w p ω fuel (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec w p ω fuel body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec w p ω fuel (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st args, p.procs[f]? with
      | some vs, some body =>
        match exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- The memory at the start of a run: the input at addresses `0, …, len - 1`, and zero
elsewhere. -/
def initMem (input : List ℕ) (a : ℕ) : ℕ :=
  input.getD a 0

/-- Run program `p` at word size `w` with random bits `ω` on `input`, by calling procedure 0 with
the length of the input as its argument. If procedure 0 returns `ℓ`, the output is the contents
of memory cells `0, …, ℓ - 1`. The result is the output and the total cost, or `none` as for
`exec`. -/
def run (w : ℕ) (p : Program) (ω : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match exec w p ω fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsTo w p input ω out cost`: at word size `w` and with random bits `ω`, program `p` halts
on `input` with output `out` after `cost` steps. -/
def RunsTo (w : ℕ) (p : Program) (input : List ℕ) (ω : ℕ → Bool) (out : List ℕ) (cost : ℕ) :
    Prop :=
  ∃ fuel, run w p ω input fuel = some (out, cost)

/-- The word size for `input` with constant `c`: `c` times the number of bits of
`len + max + 2`, where `len` is the length of the input and `max` is its largest number. Every
number of the input, and every address of the input, is less than `2 ^ wordSize c input` when
`c ≥ 1`. -/
def wordSize (c : ℕ) (input : List ℕ) : ℕ :=
  c * (Nat.log 2 (input.length + input.foldr max 0 + 2) + 1)

/-- The distribution of the random bits: independent bits, each 0 or 1 with probability `1/2`. -/
noncomputable def coins : MeasureTheory.Measure (ℕ → Bool) :=
  MeasureTheory.Measure.infinitePi fun _ =>
    MeasureTheory.Measure.uniformOfFinset (Finset.univ : Finset Bool)

end WordRAM

end

-- The body of `WordRAM/Space.lean`.

/-!
# Space: words of linear reach, and programs without recursion

A run of the model uses memory cells and a call stack, and the model counts neither. A statement
can still bound both, with the two definitions of this file, and without a change to the model.

* **Memory.** Every address is a word, so a run at word size `w` reaches only the `2 ^ w` cells
  `0, …, 2 ^ w - 1`. The word size `linearWordSize c input` is the number of bits of
  `N = len + max + 2` (the length of the input, plus its largest number, plus two), plus `c`. So a
  run at this word size reaches at most `2 ^ (c + 1) * N` cells, which is linear in the size of
  the input for a constant `c`. The words still have `Θ(log N)` bits, as in the standard word RAM:
  the constant `c` is added to the number of bits of `N`, where `wordSize c input` multiplies it.
* **Stack.** Each running procedure has its own registers, which the model keeps on a call stack
  outside memory. A procedure names its registers by constants of the program text, and a call
  fills only as many registers as it has arguments in the program text, so every frame holds a
  number of registers fixed by the program. A program without recursion
  (`Program.IsNonRecursive`: procedure `i` calls only procedures `j` with `i < j`) never has two
  frames of the same procedure on the stack, so the stack holds at most one frame per procedure,
  and its size is a constant of the program.

So a statement that a program `P` with `P.IsNonRecursive` halts at word size
`linearWordSize c input` says that `P` runs in space `O(N)`: memory and stack together. The
library `WordRAM/Derec/` turns a program written with recursion of logarithmic depth into such a
program.
-/

@[expose] public section

namespace WordRAM

/-- The word size for `input` with constant `c`, for runs in linear space: the number of bits of
`len + max + 2`, plus `c`, where `len` is the length of the input and `max` is its largest number.
A run at this word size reaches at most `2 ^ (c + 1) * (len + max + 2)` memory cells, since every
address is a word. -/
def linearWordSize (c : ℕ) (input : List ℕ) : ℕ :=
  Nat.log 2 (input.length + input.foldr max 0 + 2) + 1 + c

/-- The statement `s` contains a call of procedure `f`. -/
def Stmt.Calls (f : ℕ) : Stmt → Prop
  | .call _ g _ => g = f
  | .seq s t => s.Calls f ∨ t.Calls f
  | .cond _ s t => s.Calls f ∨ t.Calls f
  | .loop _ body => body.Calls f
  | _ => False

/-- The program `p` has no recursion: procedure `i` calls only procedures `j` with `i < j`. Along
the call stack the procedures then have increasing indices, so the stack holds at most one frame
of each procedure. -/
def Program.IsNonRecursive (p : Program) : Prop :=
  ∀ (i : ℕ) (s : Stmt), p.procs[i]? = some s → ∀ j, s.Calls j → i < j

end WordRAM

end

-- The body of `Vizing/Statement/Graph.lean`.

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

end

-- The body of `Vizing/Statement/Multigraph.lean`.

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

end

-- The body of `Vizing/Statement/Main.lean`.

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

end

public section

namespace Vizing

/-- **Theorem 1.1** (Vizing's theorem in near-linear time). -/
theorem theorem_1_1 : EdgeColoringStatement :=
  sorry

/-- **Theorem 3.1** (bipartite graphs). -/
theorem theorem_3_1 : BipartiteEdgeColoringStatement :=
  sorry

/-- **Corollary C.1, part 1** (`O(m log Δ)` time, simple graphs). -/
theorem corollary_C_1_1 : SmallDegreeEdgeColoringStatement :=
  sorry

/-- **Corollary C.1, part 2** (`O(m log Δ)` time, multigraphs). -/
theorem corollary_C_1_2 : SmallDegreeMultigraphEdgeColoringStatement :=
  sorry

end Vizing
