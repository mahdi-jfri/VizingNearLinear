module

public import Vizing.Prob.FreshIntegral
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Two-stream random bit equivalence for WordRAM programs

Implements the exact measure-theoretic foundation for hashmap / dictionary conditioning
(including mid-run dictionary restarts):

* `exec2` / `Runs2` / `RunsTo2`: runs a WordRAM program `p` using **two independent bit streams**
  `(ωA, ωH)`: every `rand` inside a procedure tagged by `isHash : ℕ → Bool` (or any procedure
  transitively called by one) reads from `ωH`, while all other `rand` instructions read from `ωA`.
* `execT`: finite-trace operational semantics consuming a list `τ : List (Bool × ℕ)` of
  `(inHash, word)` pairs.
* `cyl1` / `cyl2`: the 1-tape and 2-tape cylinder sets of a trace `τ`, proved to have identical
  measure `((2 ^ w : ENNReal)⁻¹) ^ τ.length` under `coins` and `coins.prod coins`.
* `coins_runsTo_eq_prod_runsTo2`: **exact equality**
  `coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ E out cost} = (coins.prod coins) {pω | ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ E out cost}`
  for every program `p`, tag `isHash`, input, and arbitrary predicate `E : List ℕ → ℕ → Prop`.
* `prod_compl_le_of_fiber`: Fubini conditioning lemma on `coins.prod coins`.
-/

@[expose] public section

namespace Vizing

open WordRAM MeasureTheory
open scoped ENNReal

/-! ### Two-stream execution (`exec2`, `Runs2`, `RunsTo2`) -/

/-- Machine state with two separate random-bit cursors: `posA` for the main algorithm stream `ωA`,
and `posH` for the dictionary/hash stream `ωH`. -/
structure State2 where
  mem : ℕ → ℕ
  regs : ℕ → ℕ
  posA : ℕ
  posH : ℕ

/-- Project `State2` to a `State` (used only for `Expr.eval` / `evalArgs`, which ignore `pos`). -/
def State2.toState (st : State2) : State := ⟨st.mem, st.regs, 0⟩

private theorem expr_eval_pos_irrel (w : ℕ) (e : Expr) (mem regs : ℕ → ℕ) (p₁ p₂ : ℕ) :
    e.eval w ⟨mem, regs, p₁⟩ = e.eval w ⟨mem, regs, p₂⟩ := by
  induction e with
  | const n => rfl
  | reg r => rfl
  | load a ih => simp [Expr.eval, ih]
  | bin op a b iha ihb => simp [Expr.eval, iha, ihb]

private theorem evalArgs_pos_irrel (w : ℕ) (args : List Expr) (mem regs : ℕ → ℕ) (p₁ p₂ : ℕ) :
    evalArgs w ⟨mem, regs, p₁⟩ args = evalArgs w ⟨mem, regs, p₂⟩ args := by
  induction args with
  | nil => rfl
  | cons e es ih => simp [evalArgs, expr_eval_pos_irrel w e mem regs p₁ p₂, ih]

/-- Two-stream WordRAM execution. When `inHash` is `false`, `rand` reads from `ωA` at `posA`;
when `inHash` is `true`, `rand` reads from `ωH` at `posH`. Calling procedure `f` sets
`inHash' := inHash || isHash f`. -/
def exec2 (w : ℕ) (p : Program) (isHash : ℕ → Bool) (ωA ωH : ℕ → Bool) :
    ℕ → Bool → Stmt → State2 → Option (Outcome × State2 × ℕ)
  | 0, _, _, _ => none
  | fuel + 1, inHash, s, st =>
    match s with
    | .nop => some (.normal, st, 1)
    | .assign r e =>
      match e.eval w st.toState with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, e.size + 1)
    | .store a e =>
      match a.eval w st.toState, e.eval w st.toState with
      | some x, some v =>
        some (.normal, { st with mem := Function.update st.mem x v }, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      if inHash then
        some (.normal,
          { st with regs := Function.update st.regs r (readWord ωH st.posH w), posH := st.posH + w }, 1)
      else
        some (.normal,
          { st with regs := Function.update st.regs r (readWord ωA st.posA w), posA := st.posA + w }, 1)
    | .seq s t =>
      match exec2 w p isHash ωA ωH fuel inHash s st with
      | none => none
      | some (.returned v, st', c) => some (.returned v, st', c + 1)
      | some (.normal, st', c) =>
        match exec2 w p isHash ωA ωH fuel inHash t st' with
        | none => none
        | some (o, st'', c') => some (o, st'', c + c' + 1)
    | .cond e s t =>
      match e.eval w st.toState with
      | none => none
      | some v =>
        match exec2 w p isHash ωA ωH fuel inHash (if v = 0 then t else s) st with
        | none => none
        | some (o, st', c) => some (o, st', e.size + c + 1)
    | .loop e body =>
      match e.eval w st.toState with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, e.size + 1) else
        match exec2 w p isHash ωA ωH fuel inHash body st with
        | none => none
        | some (.returned u, st', c) => some (.returned u, st', e.size + c + 1)
        | some (.normal, st', c) =>
          match exec2 w p isHash ωA ωH fuel inHash (.loop e body) st' with
          | none => none
          | some (o, st'', c') => some (o, st'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w st.toState args, p.procs[f]? with
      | some vs, some body =>
        match exec2 w p isHash ωA ωH fuel (inHash || isHash f) body
            { st with regs := fun i => vs.getD i 0 } with
        | none => none
        | some (o, st', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, { st' with regs := Function.update st.regs r u }, argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w st.toState with
      | none => none
      | some v => some (.returned v, st, e.size + 1)

/-- Two-stream run of `p` on `input`. -/
def run2 (w : ℕ) (p : Program) (isHash : ℕ → Bool) (ωA ωH : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ) :=
  match exec2 w p isHash ωA ωH fuel false (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, posA := 0, posH := 0 } with
  | none => none
  | some (_, st, c) => some ((List.range (st.regs 0)).map st.mem, c)

/-- `RunsTo2 w p isHash input ωA ωH out cost`: two-stream execution of `p` on `input` halts with
output `out` and total step count `cost`. -/
def RunsTo2 (w : ℕ) (p : Program) (isHash : ℕ → Bool) (input : List ℕ) (ωA ωH : ℕ → Bool)
    (out : List ℕ) (cost : ℕ) : Prop :=
  ∃ fuel, run2 w p isHash ωA ωH input fuel = some (out, cost)

/-! ### Finite-trace operational semantics (`execT`) -/

/-- Trace-driven WordRAM execution: consumes `(inHash, word)` pairs from the front of `τ`. -/
def execT (w : ℕ) (p : Program) (isHash : ℕ → Bool) :
    ℕ → Bool → Stmt → (ℕ → ℕ) → (ℕ → ℕ) → List (Bool × ℕ) →
    Option (Outcome × (ℕ → ℕ) × (ℕ → ℕ) × List (Bool × ℕ) × ℕ)
  | 0, _, _, _, _, _ => none
  | fuel + 1, inHash, s, mem, regs, τ =>
    match s with
    | .nop => some (.normal, mem, regs, τ, 1)
    | .assign r e =>
      match e.eval w ⟨mem, regs, 0⟩ with
      | none => none
      | some v => some (.normal, mem, Function.update regs r v, τ, e.size + 1)
    | .store a e =>
      match a.eval w ⟨mem, regs, 0⟩, e.eval w ⟨mem, regs, 0⟩ with
      | some x, some v =>
        some (.normal, Function.update mem x v, regs, τ, a.size + e.size + 1)
      | _, _ => none
    | .rand r =>
      match τ with
      | (b, v) :: rest =>
        if b = inHash ∧ v < 2 ^ w then
          some (.normal, mem, Function.update regs r v, rest, 1)
        else none
      | [] => none
    | .seq s t =>
      match execT w p isHash fuel inHash s mem regs τ with
      | none => none
      | some (.returned v, mem', regs', τ', c) => some (.returned v, mem', regs', τ', c + 1)
      | some (.normal, mem', regs', τ', c) =>
        match execT w p isHash fuel inHash t mem' regs' τ' with
        | none => none
        | some (o, mem'', regs'', τ'', c') => some (o, mem'', regs'', τ'', c + c' + 1)
    | .cond e s t =>
      match e.eval w ⟨mem, regs, 0⟩ with
      | none => none
      | some v =>
        match execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ with
        | none => none
        | some (o, mem', regs', τ', c) => some (o, mem', regs', τ', e.size + c + 1)
    | .loop e body =>
      match e.eval w ⟨mem, regs, 0⟩ with
      | none => none
      | some v =>
        if v = 0 then some (.normal, mem, regs, τ, e.size + 1) else
        match execT w p isHash fuel inHash body mem regs τ with
        | none => none
        | some (.returned u, mem', regs', τ', c) => some (.returned u, mem', regs', τ', e.size + c + 1)
        | some (.normal, mem', regs', τ', c) =>
          match execT w p isHash fuel inHash (.loop e body) mem' regs' τ' with
          | none => none
          | some (o, mem'', regs'', τ'', c') => some (o, mem'', regs'', τ'', e.size + c + c' + 1)
    | .call r f args =>
      match evalArgs w ⟨mem, regs, 0⟩ args, p.procs[f]? with
      | some vs, some body =>
        match execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ with
        | none => none
        | some (o, mem', _, τ', c) =>
          let u := match o with
            | .returned u => u
            | .normal => 0
          some (.normal, mem', Function.update regs r u, τ', argsSize args + c + 1)
      | _, _ => none
    | .ret e =>
      match e.eval w ⟨mem, regs, 0⟩ with
      | none => none
      | some v => some (.returned v, mem, regs, τ, e.size + 1)

/-- Trace-driven run of `p` on `input`: succeeds iff `τ` is the EXACT trace consumed. -/
def runT (w : ℕ) (p : Program) (isHash : ℕ → Bool) (input : List ℕ) (fuel : ℕ)
    (τ : List (Bool × ℕ)) : Option (List ℕ × ℕ) :=
  match execT w p isHash fuel false (.call 0 0 [.const input.length]) (initMem input) (fun _ => 0) τ with
  | some (_, mem, regs, [], c) => some ((List.range (regs 0)).map mem, c)
  | _ => none

/-- Suffix decomposition of `execT`: if `execT` succeeds on `τ`, it consumes a prefix `τc` of
valid `< 2 ^ w` words, leaving `τ'`, and behaves identically with any suffix `suf`. -/
theorem execT_suffix {w : ℕ} {p : Program} {isHash : ℕ → Bool} :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {τ : List (Bool × ℕ)}
      {o : Outcome} {mem' regs' : ℕ → ℕ} {τ' : List (Bool × ℕ)} {c : ℕ},
      execT w p isHash fuel inHash s mem regs τ = some (o, mem', regs', τ', c) →
      ∃ τc, τ = τc ++ τ' ∧ (∀ x ∈ τc, x.2 < 2 ^ w) ∧
        ∀ suf, execT w p isHash fuel inHash s mem regs (τc ++ suf) = some (o, mem', regs', suf, c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h; simp [execT] at h
  | succ fuel ih =>
    intro inHash s mem regs τ o mem' regs' τ' c h
    cases s with
    | nop =>
      simp only [execT, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, by simp, fun suf => rfl⟩
    | assign r e =>
      simp only [execT] at h
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨[], rfl, by simp, fun suf => by simp [execT, he]⟩
    | store a e =>
      simp only [execT] at h
      cases ha : a.eval w ⟨mem, regs, 0⟩ with
      | none => simp [ha] at h
      | some x =>
        cases he : e.eval w ⟨mem, regs, 0⟩ with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨[], rfl, by simp, fun suf => by simp [execT, ha, he]⟩
    | rand r =>
      simp only [execT] at h
      cases τ with
      | nil => simp at h
      | cons bv rest =>
        rcases bv with ⟨b, v⟩
        simp only at h
        split_ifs at h with hbv
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        refine ⟨[(b, v)], rfl, by simp [hbv.2], fun suf => ?_⟩
        simp [execT, hbv]
    | seq s t =>
      simp only [execT] at h
      cases hs : execT w p isHash fuel inHash s mem regs τ with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨τc, hτ, hlt, hsuf⟩ := ih hs
          exact ⟨τc, hτ, hlt, fun suf => by simp [execT, hsuf suf]⟩
        | normal =>
          simp only [hs] at h
          cases ht : execT w p isHash fuel inHash t m₁ r₁ τ₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨τc₁, hτ₁, hlt₁, hsuf₁⟩ := ih hs
            obtain ⟨τc₂, hτ₂, hlt₂, hsuf₂⟩ := ih ht
            refine ⟨τc₁ ++ τc₂, by rw [hτ₁, hτ₂, List.append_assoc],
              fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hlt₁ x h1; exact hlt₂ x h2,
              fun suf => ?_⟩
            rw [List.append_assoc, execT]
            simp only [hsuf₁ (τc₂ ++ suf), hsuf₂ suf]
    | cond e s t =>
      simp only [execT] at h
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          obtain ⟨τc, hτ, hlt, hsuf⟩ := ih hb
          exact ⟨τc, hτ, hlt, fun suf => by simp [execT, he, hsuf suf]⟩
    | loop e body =>
      simp only [execT] at h
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
          exact ⟨[], rfl, by simp, fun suf => by simp [execT, he, hv]⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execT w p isHash fuel inHash body mem regs τ with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
              obtain ⟨τc, hτ, hlt, hsuf⟩ := ih hb
              exact ⟨τc, hτ, hlt, fun suf => by simp [execT, he, hv, hsuf suf]⟩
            | normal =>
              simp only [hb] at h
              cases hlp : execT w p isHash fuel inHash (.loop e body) m₁ r₁ τ₁ with
              | none => simp [hlp] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
                simp only [hlp, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
                obtain ⟨τc₁, hτ₁, hlt₁, hsuf₁⟩ := ih hb
                obtain ⟨τc₂, hτ₂, hlt₂, hsuf₂⟩ := ih hlp
                refine ⟨τc₁ ++ τc₂, by rw [hτ₁, hτ₂, List.append_assoc],
                  fun x hx => by rcases List.mem_append.mp hx with h1 | h2; exact hlt₁ x h1; exact hlt₂ x h2,
                  fun suf => ?_⟩
                rw [List.append_assoc, execT]
                simp only [he, hv, ↓reduceIte, hsuf₁ (τc₂ ++ suf), hsuf₂ suf]
    | call r f args =>
      simp only [execT] at h
      cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
      | none => simp [hargs] at h
      | some vs =>
        cases hf : p.procs[f]? with
        | none => simp [hargs, hf] at h
        | some body =>
          simp only [hargs, hf] at h
          cases hbody : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ with
          | none => simp only [hbody] at h; cases h
          | some res =>
            rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
            simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
            obtain ⟨τc, hτ, hlt, hsuf⟩ := ih hbody
            exact ⟨τc, hτ, hlt, fun suf => by simp only [execT, hargs, hf, hsuf suf]⟩
    | ret e =>
      simp only [execT] at h
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        exact ⟨[], rfl, by simp, fun suf => by simp [execT, he]⟩

/-- Fuel monotonicity of `execT`. -/
theorem execT_mono {w : ℕ} {p : Program} {isHash : ℕ → Bool} :
    ∀ {fuel₁ fuel₂ : ℕ}, fuel₁ ≤ fuel₂ →
      ∀ {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {τ : List (Bool × ℕ)} {res},
        execT w p isHash fuel₁ inHash s mem regs τ = some res →
        execT w p isHash fuel₂ inHash s mem regs τ = some res := by
  intro fuel₁
  induction fuel₁ with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execT] at h
  | succ fuel₁ ih =>
    intro fuel₂ hle inHash s mem regs τ res h
    cases fuel₂ with
    | zero => omega
    | succ fuel₂ =>
      have hle' : fuel₁ ≤ fuel₂ := Nat.le_of_succ_le_succ hle
      cases s with
      | nop => exact h
      | assign r e => exact h
      | store a e => exact h
      | rand r => exact h
      | seq s t =>
        simp only [execT] at h ⊢
        cases hs : execT w p isHash fuel₁ inHash s mem regs τ with
        | none => simp [hs] at h
        | some res₁ =>
          rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
          rw [ih hle' hs]
          cases o₁ with
          | returned v => simpa [hs] using h
          | normal =>
            simp only [hs] at h
            cases ht : execT w p isHash fuel₁ inHash t m₁ r₁ τ₁ with
            | none => simp [ht] at h
            | some res₂ =>
              dsimp only; rw [ih hle' ht]; simpa [ht] using h
      | cond e s t =>
        simp only [execT] at h ⊢
        cases he : e.eval w ⟨mem, regs, 0⟩ with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h ⊢
          cases hb : execT w p isHash fuel₁ inHash (if v = 0 then t else s) mem regs τ with
          | none => simp [hb] at h
          | some res₁ => rw [ih hle' hb]; simpa [hb] using h
      | loop e body =>
        simp only [execT] at h ⊢
        cases he : e.eval w ⟨mem, regs, 0⟩ with
        | none => simp [he] at h
        | some v =>
          simp only [he] at h ⊢
          by_cases hv : v = 0
          · simpa [hv] using h
          · simp only [hv, ↓reduceIte] at h ⊢
            cases hb : execT w p isHash fuel₁ inHash body mem regs τ with
            | none => simp [hb] at h
            | some res₁ =>
              rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
              rw [ih hle' hb]
              cases o₁ with
              | returned u => simpa [hb] using h
              | normal =>
                simp only [hb] at h
                cases hlp : execT w p isHash fuel₁ inHash (.loop e body) m₁ r₁ τ₁ with
                | none => simp [hlp] at h
                | some res₂ => dsimp only; rw [ih hle' hlp]; simpa [hlp] using h
      | call r f args =>
        simp only [execT] at h ⊢
        cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
        | none => simp [hargs] at h
        | some vs =>
          cases hf : p.procs[f]? with
          | none => simp [hargs, hf] at h
          | some body =>
            simp only [hargs, hf] at h ⊢
            cases hbody : execT w p isHash fuel₁ (inHash || isHash f) body mem (fun i => vs.getD i 0) τ with
            | none => simp only [hbody] at h; cases h
            | some res₁ => rw [ih hle' hbody]; simpa only [hbody] using h
      | ret e => exact h

/-! ### 1-tape and 2-tape cylinders of a trace -/

/-- 1-tape cylinder of a trace `τ` starting at bit position `pos`. -/
def cyl1 (w pos : ℕ) : List (Bool × ℕ) → Set (ℕ → Bool)
  | [] => Set.univ
  | (_, v) :: rest => {ω | readWord ω pos w = v} ∩ cyl1 w (pos + w) rest

/-- 2-tape cylinder of a trace `τ` starting at bit positions `(posA, posH)`. -/
def cyl2 (w posA posH : ℕ) : List (Bool × ℕ) → Set ((ℕ → Bool) × (ℕ → Bool))
  | [] => Set.univ
  | (false, v) :: rest => {p | readWord p.1 posA w = v} ∩ cyl2 w (posA + w) posH rest
  | (true, v) :: rest => {p | readWord p.2 posH w = v} ∩ cyl2 w posA (posH + w) rest

theorem cyl1_append (w pos : ℕ) (τ₁ τ₂ : List (Bool × ℕ)) :
    cyl1 w pos (τ₁ ++ τ₂) = cyl1 w pos τ₁ ∩ cyl1 w (pos + τ₁.length * w) τ₂ := by
  induction τ₁ generalizing pos with
  | nil => simp [cyl1]
  | cons x xs ih =>
    simp only [List.cons_append, cyl1, List.length_cons, ih (pos + w)]
    rw [Set.inter_assoc, show pos + w + xs.length * w = pos + (xs.length + 1) * w by ring]

theorem cyl2_append (w posA posH : ℕ) (τ₁ τ₂ : List (Bool × ℕ)) :
    cyl2 w posA posH (τ₁ ++ τ₂) =
      cyl2 w posA posH τ₁ ∩
        cyl2 w (posA + (τ₁.filter (!·.1)).length * w) (posH + (τ₁.filter (·.1)).length * w) τ₂ := by
  induction τ₁ generalizing posA posH with
  | nil => simp [cyl2]
  | cons x xs ih =>
    rcases x with ⟨b, v⟩
    cases b with
    | false =>
      simp only [List.cons_append, cyl2, List.filter_cons, Bool.not_false, ↓reduceIte,
        Bool.false_eq_true, List.length_cons, ih (posA + w) posH]
      rw [Set.inter_assoc, show posA + w + (xs.filter (!·.1)).length * w =
        posA + ((xs.filter (!·.1)).length + 1) * w by ring]
    | true =>
      simp only [List.cons_append, cyl2, List.filter_cons, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte, List.length_cons, ih posA (posH + w)]
      rw [Set.inter_assoc, show posH + w + (xs.filter (·.1)).length * w =
        posH + ((xs.filter (·.1)).length + 1) * w by ring]

/-- `cyl2` factors as the Cartesian product of the `ωA`-cylinder and the `ωH`-cylinder. -/
theorem cyl2_eq_prod (w posA posH : ℕ) (τ : List (Bool × ℕ)) :
    cyl2 w posA posH τ =
      cyl1 w posA (τ.filter (!·.1)) ×ˢ cyl1 w posH (τ.filter (·.1)) := by
  induction τ generalizing posA posH with
  | nil => simp [cyl1, cyl2]
  | cons x xs ih =>
    rcases x with ⟨b, v⟩
    cases b with
    | false =>
      simp only [cyl2, List.filter_cons, Bool.not_false, ↓reduceIte, Bool.false_eq_true, cyl1,
        ih (posA + w) posH]
      ext ⟨ωA, ωH⟩
      simp [Set.mem_inter_iff, Set.mem_prod, and_assoc]
    | true =>
      simp only [cyl2, List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte, cyl1,
        ih posA (posH + w)]
      ext ⟨ωA, ωH⟩
      simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_ofPred_eq]
      tauto

theorem dependsOn_cyl1 (w pos : ℕ) (τ : List (Bool × ℕ)) :
    DependsOn (· ∈ cyl1 w pos τ) {i | pos ≤ i ∧ i < pos + τ.length * w} := by
  induction τ generalizing pos with
  | nil =>
    intro ω₁ ω₂ _; rfl
  | cons x xs ih =>
    rcases x with ⟨_, v⟩
    intro ω₁ ω₂ h
    have hhead : readWord ω₁ pos w = readWord ω₂ pos w :=
      readWord_congr fun i hi₁ hi₂ => h i ⟨hi₁, by simp only [List.length_cons]; nlinarith⟩
    have htail : (ω₁ ∈ cyl1 w (pos + w) xs) = (ω₂ ∈ cyl1 w (pos + w) xs) :=
      ih (pos + w) fun i ⟨hi₁, hi₂⟩ =>
        h i ⟨by omega, by simp only [List.length_cons] at hi₂ ⊢; nlinarith⟩
    show (readWord ω₁ pos w = v ∧ ω₁ ∈ cyl1 w (pos + w) xs) =
      (readWord ω₂ pos w = v ∧ ω₂ ∈ cyl1 w (pos + w) xs)
    rw [hhead, htail]

theorem measurableSet_cyl1 (w pos : ℕ) (τ : List (Bool × ℕ)) :
    MeasurableSet (cyl1 w pos τ) :=
  measurableSet_of_dependsOn_finite
    ((Set.finite_lt_nat (pos + τ.length * w)).subset fun _ hi => (Set.mem_ofPred_eq.mp hi).2)
    (dependsOn_cyl1 w pos τ)

theorem measurableSet_cyl2 (w posA posH : ℕ) (τ : List (Bool × ℕ)) :
    MeasurableSet (cyl2 w posA posH τ) := by
  rw [cyl2_eq_prod]
  exact (measurableSet_cyl1 w posA _).prod (measurableSet_cyl1 w posH _)

theorem coins_cyl1 {w pos : ℕ} {τ : List (Bool × ℕ)} (hlt : ∀ x ∈ τ, x.2 < 2 ^ w) :
    coins (cyl1 w pos τ) = ((2 ^ w : ENNReal)⁻¹) ^ τ.length := by
  induction τ generalizing pos with
  | nil => simp [cyl1]
  | cons x xs ih =>
    rcases x with ⟨b, v⟩
    have hv : v < 2 ^ w := hlt (b, v) (List.mem_cons_self ..)
    have hxs : ∀ y ∈ xs, y.2 < 2 ^ w := fun y hy => hlt y (List.mem_cons_of_mem _ hy)
    have hA : DependsOn (· ∈ {ω : ℕ → Bool | readWord ω pos w = v}) {i | i < pos + w} := by
      intro ω₁ ω₂ h
      have hw : readWord ω₁ pos w = readWord ω₂ pos w :=
        readWord_congr fun i hi₁ hi₂ => h i (show i < pos + w by omega)
      show (readWord ω₁ pos w = v) = (readWord ω₂ pos w = v)
      rw [hw]
    have hB : DependsOn (· ∈ cyl1 w (pos + w) xs) {i | pos + w ≤ i} :=
      (dependsOn_cyl1 w (pos + w) xs).mono fun _ hi => (Set.mem_ofPred_eq.mp hi).1
    rw [cyl1, coins_inter_eq_mul_lt_ge (pos + w) hA hB, coins_readWord_eq pos w v hv, ih hxs,
      List.length_cons, pow_succ']

theorem prod_coins_cyl2 {w posA posH : ℕ} {τ : List (Bool × ℕ)} (hlt : ∀ x ∈ τ, x.2 < 2 ^ w) :
    (coins.prod coins) (cyl2 w posA posH τ) = ((2 ^ w : ENNReal)⁻¹) ^ τ.length := by
  rw [cyl2_eq_prod, Measure.prod_prod]
  have hA : ∀ x ∈ τ.filter (!·.1), x.2 < 2 ^ w := fun x hx => hlt x (List.mem_of_mem_filter hx)
  have hH : ∀ x ∈ τ.filter (·.1), x.2 < 2 ^ w := fun x hx => hlt x (List.mem_of_mem_filter hx)
  rw [coins_cyl1 hA, coins_cyl1 hH, ← pow_add]
  congr 1
  clear hA hH hlt
  induction τ with
  | nil => simp
  | cons x xs ih =>
    rcases x with ⟨b, v⟩
    cases b with
    | false =>
      have h1 : ((false, v) :: xs).filter (!·.1) = (false, v) :: xs.filter (!·.1) := rfl
      have h2 : ((false, v) :: xs).filter (·.1) = xs.filter (·.1) := rfl
      rw [h1, h2, List.length_cons, List.length_cons]; omega
    | true =>
      have h1 : ((true, v) :: xs).filter (!·.1) = xs.filter (!·.1) := rfl
      have h2 : ((true, v) :: xs).filter (·.1) = (true, v) :: xs.filter (·.1) := rfl
      rw [h1, h2, List.length_cons, List.length_cons]; omega

/-! ### Exact correspondence between `exec`, `exec2`, and `execT` -/

theorem exec_iff_execT {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {pos : ℕ}
      {o : Outcome} {mem' regs' : ℕ → ℕ} {pos' c : ℕ},
      exec w p ω fuel s ⟨mem, regs, pos⟩ = some (o, ⟨mem', regs', pos'⟩, c) ↔
        ∃ τ, execT w p isHash fuel inHash s mem regs τ = some (o, mem', regs', [], c) ∧
          ω ∈ cyl1 w pos τ ∧ pos' = pos + τ.length * w := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _; simp [exec, execT]
  | succ fuel ih =>
    intro inHash s mem regs pos o mem' regs' pos' c
    cases s with
    | nop =>
      simp only [exec, execT, Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
        exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp⟩
      · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl⟩
        exact ⟨rfl, ⟨rfl, rfl, by simp⟩, rfl⟩
    | assign r e =>
      have heeq := expr_eval_pos_irrel w e mem regs pos 0
      simp only [exec, execT, heeq]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
          exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp⟩
        · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl⟩
          exact ⟨rfl, ⟨rfl, rfl, by simp⟩, rfl⟩
    | store a e =>
      have haeq := expr_eval_pos_irrel w a mem regs pos 0
      have heeq := expr_eval_pos_irrel w e mem regs pos 0
      simp only [exec, execT, haeq, heeq]
      cases ha : a.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some x =>
        cases he : e.eval w ⟨mem, regs, 0⟩ with
        | none => simp
        | some v =>
          simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
          constructor
          · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
            exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp⟩
          · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl⟩
            exact ⟨rfl, ⟨rfl, rfl, by simp⟩, rfl⟩
    | rand r =>
      simp only [exec, execT, Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
        refine ⟨[(inHash, readWord ω pos w)], ?_, ?_, by simp⟩
        · simp [readWord_lt ω pos w]
        · simp [cyl1]
      · rintro ⟨τ, hτ, hcyl, rfl⟩
        cases τ with
        | nil => simp at hτ
        | cons bv rest =>
          rcases bv with ⟨b, v⟩
          simp only at hτ
          split_ifs at hτ with hbv
          simp only [Option.some.injEq, Prod.mk.injEq] at hτ
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
          simp only [cyl1, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hcyl
          exact ⟨rfl, ⟨rfl, by rw [hcyl], by simp⟩, rfl⟩
    | seq s t =>
      simp only [exec, execT]
      constructor
      · intro h
        cases hs : exec w p ω fuel s ⟨mem, regs, pos⟩ with
        | none => simp [hs] at h
        | some res₁ =>
          rcases res₁ with ⟨o₁, ⟨m₁, r₁, p₁⟩, c₁⟩
          obtain ⟨τ₁, hτ₁, hcyl₁, hp₁⟩ := (ih (inHash := inHash)).mp hs
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
            exact ⟨τ₁, by simp [hτ₁], hcyl₁, hp₁⟩
          | normal =>
            simp only [hs] at h
            cases ht : exec w p ω fuel t ⟨m₁, r₁, p₁⟩ with
            | none => simp [ht] at h
            | some res₂ =>
              rcases res₂ with ⟨o₂, ⟨m₂, r₂, p₂⟩, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨τ₂, hτ₂, hcyl₂, hp₂⟩ := (ih (inHash := inHash)).mp ht
              obtain ⟨τ₁', hτ₁_eq, -, hsuf₁⟩ := execT_suffix hτ₁
              simp only [List.append_nil] at hτ₁_eq; subst τ₁
              refine ⟨τ₁' ++ τ₂, ?_, ?_, ?_⟩
              · rw [hsuf₁ τ₂]; simp [hτ₂]
              · rw [cyl1_append]; exact ⟨hcyl₁, by rwa [← hp₁]⟩
              · rw [hp₂, hp₁, List.length_append, Nat.add_mul, Nat.add_assoc]
      · rintro ⟨τ, hτ, hcyl, rfl⟩
        cases hs : execT w p isHash fuel inHash s mem regs τ with
        | none => simp [hs] at hτ
        | some res₁ =>
          rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
          obtain ⟨τc₁, hτ_eq, -, hsuf₁⟩ := execT_suffix hs
          subst hτ_eq
          rw [cyl1_append] at hcyl
          have hs_exec : exec w p ω fuel s ⟨mem, regs, pos⟩ =
              some (o₁, ⟨m₁, r₁, pos + τc₁.length * w⟩, c₁) :=
            (ih (inHash := inHash)).mpr ⟨τc₁, by simpa using hsuf₁ [], hcyl.1, rfl⟩
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            simp [hs_exec]
          | normal =>
            simp only [hs] at hτ
            cases ht : execT w p isHash fuel inHash t m₁ r₁ τ₁ with
            | none => simp [ht] at hτ
            | some res₂ =>
              rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at hτ
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
              have ht_exec : exec w p ω fuel t ⟨m₁, r₁, pos + τc₁.length * w⟩ =
                  some (o₂, ⟨m₂, r₂, pos + τc₁.length * w + τ₁.length * w⟩, c₂) :=
                (ih (inHash := inHash)).mpr ⟨τ₁, ht, hcyl.2, rfl⟩
              rw [hs_exec]; dsimp only; rw [ht_exec]
              simp only [List.length_append, Nat.add_mul, Nat.add_assoc]
    | cond e s t =>
      have heeq := expr_eval_pos_irrel w e mem regs pos 0
      simp only [exec, execT, heeq]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        constructor
        · intro h
          cases hb : exec w p ω fuel (if v = 0 then t else s) ⟨mem, regs, pos⟩ with
          | none => simp [hb] at h
          | some res =>
            rcases res with ⟨o₁, ⟨m₁, r₁, p₁⟩, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
            obtain ⟨τ, hτ, hcyl, hp₁⟩ := (ih (inHash := inHash)).mp hb
            exact ⟨τ, by simp [hτ], hcyl, hp₁⟩
        · rintro ⟨τ, hτ, hcyl, rfl⟩
          cases hb : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ with
          | none => simp [hb] at hτ
          | some res =>
            rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            have hb_exec := (ih (inHash := inHash)).mpr ⟨τ, hb, hcyl, rfl⟩
            simp [hb_exec]
    | loop e body =>
      have heeq := expr_eval_pos_irrel w e mem regs pos 0
      simp only [exec, execT, heeq]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
          constructor
          · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
            exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp⟩
          · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl⟩
            exact ⟨rfl, ⟨rfl, rfl, by simp⟩, rfl⟩
        · simp only [hv, ↓reduceIte]
          constructor
          · intro h
            cases hb : exec w p ω fuel body ⟨mem, regs, pos⟩ with
            | none => simp [hb] at h
            | some res₁ =>
              rcases res₁ with ⟨o₁, ⟨m₁, r₁, p₁⟩, c₁⟩
              obtain ⟨τ₁, hτ₁, hcyl₁, hp₁⟩ := (ih (inHash := inHash)).mp hb
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
                obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
                exact ⟨τ₁, by simp [hτ₁], hcyl₁, hp₁⟩
              | normal =>
                simp only [hb] at h
                cases hlp : exec w p ω fuel (.loop e body) ⟨m₁, r₁, p₁⟩ with
                | none => simp [hlp] at h
                | some res₂ =>
                  rcases res₂ with ⟨o₂, ⟨m₂, r₂, p₂⟩, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
                  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
                  obtain ⟨τ₂, hτ₂, hcyl₂, hp₂⟩ := (ih (inHash := inHash)).mp hlp
                  obtain ⟨τ₁', hτ₁_eq, -, hsuf₁⟩ := execT_suffix hτ₁
                  simp only [List.append_nil] at hτ₁_eq; subst τ₁
                  refine ⟨τ₁' ++ τ₂, ?_, ?_, ?_⟩
                  · rw [hsuf₁ τ₂]; simp [hτ₂]
                  · rw [cyl1_append]; exact ⟨hcyl₁, by rwa [← hp₁]⟩
                  · rw [hp₂, hp₁, List.length_append, Nat.add_mul, Nat.add_assoc]
          · rintro ⟨τ, hτ, hcyl, rfl⟩
            cases hb : execT w p isHash fuel inHash body mem regs τ with
            | none => simp [hb] at hτ
            | some res₁ =>
              rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
              obtain ⟨τc₁, hτ_eq, -, hsuf₁⟩ := execT_suffix hb
              subst hτ_eq
              rw [cyl1_append] at hcyl
              have hb_exec : exec w p ω fuel body ⟨mem, regs, pos⟩ =
                  some (o₁, ⟨m₁, r₁, pos + τc₁.length * w⟩, c₁) :=
                (ih (inHash := inHash)).mpr ⟨τc₁, by simpa using hsuf₁ [], hcyl.1, rfl⟩
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq] at hτ
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
                simp [hb_exec]
              | normal =>
                simp only [hb] at hτ
                cases hlp : execT w p isHash fuel inHash (.loop e body) m₁ r₁ τ₁ with
                | none => simp [hlp] at hτ
                | some res₂ =>
                  rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq] at hτ
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
                  have hlp_exec : exec w p ω fuel (.loop e body) ⟨m₁, r₁, pos + τc₁.length * w⟩ =
                      some (o₂, ⟨m₂, r₂, pos + τc₁.length * w + τ₁.length * w⟩, c₂) :=
                    (ih (inHash := inHash)).mpr ⟨τ₁, hlp, hcyl.2, rfl⟩
                  rw [hb_exec]; dsimp only; rw [hlp_exec]
                  simp only [List.length_append, Nat.add_mul, Nat.add_assoc]
    | call r f args =>
      have hargseq := evalArgs_pos_irrel w args mem regs pos 0
      simp only [exec, execT, hargseq]
      cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
      | none => simp
      | some vs =>
        cases hf : p.procs[f]? with
        | none => simp
        | some body =>
          constructor
          · intro h
            cases hbody : exec w p ω fuel body ⟨mem, fun i => vs.getD i 0, pos⟩ with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, ⟨m₁, r₁, p₁⟩, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨τ, hτ, hcyl, hp₁⟩ := (ih (inHash := inHash || isHash f)).mp hbody
              exact ⟨τ, by dsimp only; rw [hτ]; rfl, hcyl, hp₁⟩
          · rintro ⟨τ, hτ, hcyl, rfl⟩
            cases hbody : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ with
            | none => simp only [hbody] at hτ; cases hτ
            | some res =>
              rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hτ
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
              have hbody_exec := (ih (inHash := inHash || isHash f)).mpr ⟨τ, hbody, hcyl, rfl⟩
              dsimp only; rw [hbody_exec]; rfl
    | ret e =>
      have heeq := expr_eval_pos_irrel w e mem regs pos 0
      simp only [exec, execT, heeq]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩
          exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp⟩
        · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl⟩
          exact ⟨rfl, ⟨rfl, rfl, by simp⟩, rfl⟩

theorem exec2_iff_execT {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ωA ωH : ℕ → Bool} :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {posA posH : ℕ}
      {o : Outcome} {mem' regs' : ℕ → ℕ} {posA' posH' c : ℕ},
      exec2 w p isHash ωA ωH fuel inHash s ⟨mem, regs, posA, posH⟩ =
          some (o, ⟨mem', regs', posA', posH'⟩, c) ↔
        ∃ τ, execT w p isHash fuel inHash s mem regs τ = some (o, mem', regs', [], c) ∧
          (ωA, ωH) ∈ cyl2 w posA posH τ ∧
          posA' = posA + (τ.filter (!·.1)).length * w ∧
          posH' = posH + (τ.filter (·.1)).length * w := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _; simp [exec2, execT]
  | succ fuel ih =>
    intro inHash s mem regs posA posH o mem' regs' posA' posH' c
    cases s with
    | nop =>
      simp only [exec2, execT, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
      constructor
      · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
        exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp, by simp⟩
      · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl, rfl⟩
        exact ⟨rfl, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩
    | assign r e =>
      simp only [exec2, execT, State2.toState]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp, by simp⟩
        · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl, rfl⟩
          exact ⟨rfl, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩
    | store a e =>
      simp only [exec2, execT, State2.toState]
      cases ha : a.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some x =>
        cases he : e.eval w ⟨mem, regs, 0⟩ with
        | none => simp
        | some v =>
          simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
          constructor
          · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
            exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp, by simp⟩
          · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl, rfl⟩
            exact ⟨rfl, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩
    | rand r =>
      cases inHash with
      | false =>
        simp only [exec2, execT, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
          Prod.mk.injEq, State2.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨[(false, readWord ωA posA w)], ?_, ?_, by simp, by simp⟩
          · simp [readWord_lt ωA posA w]
          · simp [cyl2]
        · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
          cases τ with
          | nil => simp at hτ
          | cons bv rest =>
            rcases bv with ⟨b, v⟩
            simp only at hτ
            split_ifs at hτ with hbv
            simp only [Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            have hb : b = false := hbv.1
            subst hb
            simp only [cyl2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hcyl
            exact ⟨rfl, ⟨rfl, by rw [hcyl], by simp, by simp⟩, rfl⟩
      | true =>
        simp only [exec2, execT, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          refine ⟨[(true, readWord ωH posH w)], ?_, ?_, by simp, by simp⟩
          · simp [readWord_lt ωH posH w]
          · simp [cyl2]
        · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
          cases τ with
          | nil => simp at hτ
          | cons bv rest =>
            rcases bv with ⟨b, v⟩
            simp only at hτ
            split_ifs at hτ with hbv
            simp only [Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            have hb : b = true := hbv.1
            subst hb
            simp only [cyl2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_univ, and_true] at hcyl
            exact ⟨rfl, ⟨rfl, by rw [hcyl], by simp, by simp⟩, rfl⟩
    | seq s t =>
      simp only [exec2, execT]
      constructor
      · intro h
        cases hs : exec2 w p isHash ωA ωH fuel inHash s ⟨mem, regs, posA, posH⟩ with
        | none => simp [hs] at h
        | some res₁ =>
          rcases res₁ with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
          obtain ⟨τ₁, hτ₁, hcyl₁, hpA₁, hpH₁⟩ := ih.mp hs
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
            exact ⟨τ₁, by simp [hτ₁], hcyl₁, hpA₁, hpH₁⟩
          | normal =>
            simp only [hs] at h
            cases ht : exec2 w p isHash ωA ωH fuel inHash t ⟨m₁, r₁, pA₁, pH₁⟩ with
            | none => simp [ht] at h
            | some res₂ =>
              rcases res₂ with ⟨o₂, ⟨m₂, r₂, pA₂, pH₂⟩, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨τ₂, hτ₂, hcyl₂, hpA₂, hpH₂⟩ := ih.mp ht
              obtain ⟨τ₁', hτ₁_eq, -, hsuf₁⟩ := execT_suffix hτ₁
              simp only [List.append_nil] at hτ₁_eq; subst τ₁
              refine ⟨τ₁' ++ τ₂, ?_, ?_, ?_, ?_⟩
              · rw [hsuf₁ τ₂]; simp [hτ₂]
              · rw [cyl2_append]; exact ⟨hcyl₁, by rwa [← hpA₁, ← hpH₁]⟩
              · rw [hpA₂, hpA₁, List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
              · rw [hpH₂, hpH₁, List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
      · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
        cases hs : execT w p isHash fuel inHash s mem regs τ with
        | none => simp [hs] at hτ
        | some res₁ =>
          rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
          obtain ⟨τc₁, hτ_eq, -, hsuf₁⟩ := execT_suffix hs
          subst hτ_eq
          rw [cyl2_append] at hcyl
          have hs_exec := ih.mpr ⟨τc₁, by simpa using hsuf₁ [], hcyl.1, rfl, rfl⟩
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            simp [hs_exec]
          | normal =>
            simp only [hs] at hτ
            cases ht : execT w p isHash fuel inHash t m₁ r₁ τ₁ with
            | none => simp [ht] at hτ
            | some res₂ =>
              rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq] at hτ
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
              have ht_exec := ih.mpr ⟨τ₁, ht, hcyl.2, rfl, rfl⟩
              rw [hs_exec]; dsimp only; rw [ht_exec]
              simp only [List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
    | cond e s t =>
      simp only [exec2, execT, State2.toState]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        constructor
        · intro h
          cases hb : exec2 w p isHash ωA ωH fuel inHash (if v = 0 then t else s) ⟨mem, regs, posA, posH⟩ with
          | none => simp [hb] at h
          | some res =>
            rcases res with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
            obtain ⟨τ, hτ, hcyl, hpA₁, hpH₁⟩ := ih.mp hb
            exact ⟨τ, by simp [hτ], hcyl, hpA₁, hpH₁⟩
        · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
          cases hb : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ with
          | none => simp [hb] at hτ
          | some res =>
            rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq] at hτ
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
            have hb_exec := ih.mpr ⟨τ, hb, hcyl, rfl, rfl⟩
            simp [hb_exec]
    | loop e body =>
      simp only [exec2, execT, State2.toState]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
          constructor
          · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
            exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp, by simp⟩
          · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl, rfl⟩
            exact ⟨rfl, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩
        · simp only [hv, ↓reduceIte]
          constructor
          · intro h
            cases hb : exec2 w p isHash ωA ωH fuel inHash body ⟨mem, regs, posA, posH⟩ with
            | none => simp [hb] at h
            | some res₁ =>
              rcases res₁ with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
              obtain ⟨τ₁, hτ₁, hcyl₁, hpA₁, hpH₁⟩ := ih.mp hb
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
                obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
                exact ⟨τ₁, by simp [hτ₁], hcyl₁, hpA₁, hpH₁⟩
              | normal =>
                simp only [hb] at h
                cases hlp : exec2 w p isHash ωA ωH fuel inHash (.loop e body) ⟨m₁, r₁, pA₁, pH₁⟩ with
                | none => simp [hlp] at h
                | some res₂ =>
                  rcases res₂ with ⟨o₂, ⟨m₂, r₂, pA₂, pH₂⟩, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
                  obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
                  obtain ⟨τ₂, hτ₂, hcyl₂, hpA₂, hpH₂⟩ := ih.mp hlp
                  obtain ⟨τ₁', hτ₁_eq, -, hsuf₁⟩ := execT_suffix hτ₁
                  simp only [List.append_nil] at hτ₁_eq; subst τ₁
                  refine ⟨τ₁' ++ τ₂, ?_, ?_, ?_, ?_⟩
                  · rw [hsuf₁ τ₂]; simp [hτ₂]
                  · rw [cyl2_append]; exact ⟨hcyl₁, by rwa [← hpA₁, ← hpH₁]⟩
                  · rw [hpA₂, hpA₁, List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
                  · rw [hpH₂, hpH₁, List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
          · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
            cases hb : execT w p isHash fuel inHash body mem regs τ with
            | none => simp [hb] at hτ
            | some res₁ =>
              rcases res₁ with ⟨o₁, m₁, r₁, τ₁, c₁⟩
              obtain ⟨τc₁, hτ_eq, -, hsuf₁⟩ := execT_suffix hb
              subst hτ_eq
              rw [cyl2_append] at hcyl
              have hb_exec := ih.mpr ⟨τc₁, by simpa using hsuf₁ [], hcyl.1, rfl, rfl⟩
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq] at hτ
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
                simp [hb_exec]
              | normal =>
                simp only [hb] at hτ
                cases hlp : execT w p isHash fuel inHash (.loop e body) m₁ r₁ τ₁ with
                | none => simp [hlp] at hτ
                | some res₂ =>
                  rcases res₂ with ⟨o₂, m₂, r₂, τ₂, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq] at hτ
                  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
                  have hlp_exec := ih.mpr ⟨τ₁, hlp, hcyl.2, rfl, rfl⟩
                  rw [hb_exec]; dsimp only; rw [hlp_exec]
                  simp only [List.filter_append, List.length_append, Nat.add_mul, Nat.add_assoc]
    | call r f args =>
      simp only [exec2, execT, State2.toState]
      cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
      | none => simp
      | some vs =>
        cases hf : p.procs[f]? with
        | none => simp
        | some body =>
          constructor
          · intro h
            cases hbody : exec2 w p isHash ωA ωH fuel (inHash || isHash f) body
                ⟨mem, fun i => vs.getD i 0, posA, posH⟩ with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨τ, hτ, hcyl, hpA₁, hpH₁⟩ := ih.mp hbody
              exact ⟨τ, by simp only [hτ], hcyl, hpA₁, hpH₁⟩
          · rintro ⟨τ, hτ, hcyl, rfl, rfl⟩
            cases hbody : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ with
            | none => simp only [hbody] at hτ; cases hτ
            | some res =>
              rcases res with ⟨o₁, m₁, r₁, τ₁, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hτ
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hτ
              have hbody_exec := ih.mpr ⟨τ, hbody, hcyl, rfl, rfl⟩
              simp only [hbody_exec]
    | ret e =>
      simp only [exec2, execT, State2.toState]
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq]
        constructor
        · rintro ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
          exact ⟨[], ⟨rfl, rfl, rfl, rfl, rfl⟩, trivial, by simp, by simp⟩
        · rintro ⟨τ, ⟨rfl, rfl, rfl, rfl, rfl⟩, -, rfl, rfl⟩
          exact ⟨rfl, ⟨rfl, rfl, by simp, by simp⟩, rfl⟩

/-! ### Prefix-freeness (uniqueness of trace on any fixed tape) -/

private theorem execT_unique_cyl1 {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {pos : ℕ}
      {τ₁ τ₂ : List (Bool × ℕ)} {o₁ o₂ : Outcome} {m₁ m₂ r₁ r₂ : ℕ → ℕ} {c₁ c₂ : ℕ},
      execT w p isHash fuel inHash s mem regs τ₁ = some (o₁, m₁, r₁, [], c₁) →
      execT w p isHash fuel inHash s mem regs τ₂ = some (o₂, m₂, r₂, [], c₂) →
      ω ∈ cyl1 w pos τ₁ → ω ∈ cyl1 w pos τ₂ →
      τ₁ = τ₂ := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1; simp [execT] at h1
  | succ fuel ih =>
    intro inHash s mem regs pos τ₁ τ₂ o₁ o₂ m₁ m₂ r₁ r₂ c₁ c₂ h1 h2 hc1 hc2
    cases s with
    | nop =>
      simp only [execT, Option.some.injEq, Prod.mk.injEq] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | assign r e =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ <;> simp [he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | store a e =>
      simp only [execT] at h1 h2
      cases ha : a.eval w ⟨mem, regs, 0⟩ <;> cases he : e.eval w ⟨mem, regs, 0⟩ <;>
        simp [ha, he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | rand r =>
      simp only [execT] at h1 h2
      cases τ₁ with
      | nil => simp at h1
      | cons bv₁ rest₁ =>
        cases τ₂ with
        | nil => simp at h2
        | cons bv₂ rest₂ =>
          rcases bv₁ with ⟨b₁, v₁⟩; rcases bv₂ with ⟨b₂, v₂⟩
          simp only at h1 h2
          split_ifs at h1 with hb1; split_ifs at h2 with hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
          simp only [cyl1, Set.mem_inter_iff, Set.mem_ofPred_eq] at hc1 hc2
          have hb : b₁ = b₂ := hb1.1.trans hb2.1.symm
          have hv : v₁ = v₂ := hc1.1.symm.trans hc2.1
          have hr : rest₁ = rest₂ := h1.2.2.2.1.trans h2.2.2.2.1.symm
          rw [hb, hv, hr]
    | seq s t =>
      simp only [execT] at h1 h2
      cases hs1 : execT w p isHash fuel inHash s mem regs τ₁ with
      | none => simp [hs1] at h1
      | some res1 =>
        cases hs2 : execT w p isHash fuel inHash s mem regs τ₂ with
        | none => simp [hs2] at h2
        | some res2 =>
          rcases res1 with ⟨o₁', m₁', r₁', τ₁', c₁'⟩
          rcases res2 with ⟨o₂', m₂', r₂', τ₂', c₂'⟩
          obtain ⟨τc₁, hτ1, -, hsuf1⟩ := execT_suffix hs1
          obtain ⟨τc₂, hτ2, -, hsuf2⟩ := execT_suffix hs2
          subst hτ1; subst hτ2
          rw [cyl1_append] at hc1 hc2
          have hceq : τc₁ = τc₂ := ih (by simpa using hsuf1 []) (by simpa using hsuf2 []) hc1.1 hc2.1
          subst hceq
          have hsame := (hsuf1 []).symm.trans (hsuf2 [])
          simp only [Option.some.injEq, Prod.mk.injEq] at hsame
          obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hsame
          cases o₁' with
          | returned v =>
            simp only [hs1, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hs2, Option.some.injEq, Prod.mk.injEq] at h2
            rw [h1.2.2.2.1, h2.2.2.2.1]
          | normal =>
            simp only [hs1] at h1; simp only [hs2] at h2
            cases ht1 : execT w p isHash fuel inHash t m₁' r₁' τ₁' with
            | none => simp [ht1] at h1
            | some res1b =>
              cases ht2 : execT w p isHash fuel inHash t m₁' r₁' τ₂' with
              | none => simp [ht2] at h2
              | some res2b =>
                rcases res1b with ⟨_, _, _, τ1b, _⟩; rcases res2b with ⟨_, _, _, τ2b, _⟩
                simp only [ht1, Option.some.injEq, Prod.mk.injEq] at h1
                simp only [ht2, Option.some.injEq, Prod.mk.injEq] at h2
                obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
                exact congrArg (τc₁ ++ ·) (ih ht1 ht2 hc1.2 hc2.2)
    | cond e s t =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h1
      | some v =>
        simp only [he] at h1 h2
        cases hb1 : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ₁ with
        | none => simp [hb1] at h1
        | some res1 =>
          cases hb2 : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ₂ with
          | none => simp [hb2] at h2
          | some res2 =>
            rcases res1 with ⟨_, _, _, τ1', _⟩; rcases res2 with ⟨_, _, _, τ2', _⟩
            simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
            exact ih hb1 hb2 hc1 hc2
    | loop e body =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h1
      | some v =>
        simp only [he] at h1 h2
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 h2
          rw [h1.2.2.2.1, h2.2.2.2.1]
        · simp only [hv, ↓reduceIte] at h1 h2
          cases hb1 : execT w p isHash fuel inHash body mem regs τ₁ with
          | none => simp [hb1] at h1
          | some res1 =>
            cases hb2 : execT w p isHash fuel inHash body mem regs τ₂ with
            | none => simp [hb2] at h2
            | some res2 =>
              rcases res1 with ⟨o₁', m₁', r₁', τ₁', c₁'⟩
              rcases res2 with ⟨o₂', m₂', r₂', τ₂', c₂'⟩
              obtain ⟨τc₁, hτ1, -, hsuf1⟩ := execT_suffix hb1
              obtain ⟨τc₂, hτ2, -, hsuf2⟩ := execT_suffix hb2
              subst hτ1; subst hτ2
              rw [cyl1_append] at hc1 hc2
              have hceq : τc₁ = τc₂ := ih (by simpa using hsuf1 []) (by simpa using hsuf2 []) hc1.1 hc2.1
              subst hceq
              have hsame := (hsuf1 []).symm.trans (hsuf2 [])
              simp only [Option.some.injEq, Prod.mk.injEq] at hsame
              obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hsame
              cases o₁' with
              | returned u =>
                simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
                rw [h1.2.2.2.1, h2.2.2.2.1]
              | normal =>
                simp only [hb1] at h1; simp only [hb2] at h2
                cases hlp1 : execT w p isHash fuel inHash (.loop e body) m₁' r₁' τ₁' with
                | none => simp [hlp1] at h1
                | some res1b =>
                  cases hlp2 : execT w p isHash fuel inHash (.loop e body) m₁' r₁' τ₂' with
                  | none => simp [hlp2] at h2
                  | some res2b =>
                    rcases res1b with ⟨_, _, _, τ1b, _⟩; rcases res2b with ⟨_, _, _, τ2b, _⟩
                    simp only [hlp1, Option.some.injEq, Prod.mk.injEq] at h1
                    simp only [hlp2, Option.some.injEq, Prod.mk.injEq] at h2
                    obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
                    exact congrArg (τc₁ ++ ·) (ih hlp1 hlp2 hc1.2 hc2.2)
    | call r f args =>
      simp only [execT] at h1 h2
      cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
      | none => simp [hargs] at h1
      | some vs =>
        cases hf : p.procs[f]? with
        | none => simp [hargs, hf] at h1
        | some body =>
          simp only [hargs, hf] at h1 h2
          cases hb1 : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ₁ with
          | none => simp only [hb1] at h1; cases h1
          | some res1 =>
            cases hb2 : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ₂ with
            | none => simp only [hb2] at h2; cases h2
            | some res2 =>
              rcases res1 with ⟨_, _, _, τ1', _⟩; rcases res2 with ⟨_, _, _, τ2', _⟩
              simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
              simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
              obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
              exact ih hb1 hb2 hc1 hc2
    | ret e =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ <;> simp [he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]

private theorem execT_unique_cyl2 {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ωA ωH : ℕ → Bool} :
    ∀ {fuel : ℕ} {inHash : Bool} {s : Stmt} {mem regs : ℕ → ℕ} {posA posH : ℕ}
      {τ₁ τ₂ : List (Bool × ℕ)} {o₁ o₂ : Outcome} {m₁ m₂ r₁ r₂ : ℕ → ℕ} {c₁ c₂ : ℕ},
      execT w p isHash fuel inHash s mem regs τ₁ = some (o₁, m₁, r₁, [], c₁) →
      execT w p isHash fuel inHash s mem regs τ₂ = some (o₂, m₂, r₂, [], c₂) →
      (ωA, ωH) ∈ cyl2 w posA posH τ₁ → (ωA, ωH) ∈ cyl2 w posA posH τ₂ →
      τ₁ = τ₂ := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1; simp [execT] at h1
  | succ fuel ih =>
    intro inHash s mem regs posA posH τ₁ τ₂ o₁ o₂ m₁ m₂ r₁ r₂ c₁ c₂ h1 h2 hc1 hc2
    cases s with
    | nop =>
      simp only [execT, Option.some.injEq, Prod.mk.injEq] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | assign r e =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ <;> simp [he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | store a e =>
      simp only [execT] at h1 h2
      cases ha : a.eval w ⟨mem, regs, 0⟩ <;> cases he : e.eval w ⟨mem, regs, 0⟩ <;>
        simp [ha, he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]
    | rand r =>
      simp only [execT] at h1 h2
      cases τ₁ with
      | nil => simp at h1
      | cons bv₁ rest₁ =>
        cases τ₂ with
        | nil => simp at h2
        | cons bv₂ rest₂ =>
          rcases bv₁ with ⟨b₁, v₁⟩; rcases bv₂ with ⟨b₂, v₂⟩
          simp only at h1 h2
          split_ifs at h1 with hb1; split_ifs at h2 with hb2
          simp only [Option.some.injEq, Prod.mk.injEq] at h1 h2
          have hb : b₁ = b₂ := hb1.1.trans hb2.1.symm
          subst hb
          have hr : rest₁ = rest₂ := h1.2.2.2.1.trans h2.2.2.2.1.symm
          cases b₁ with
          | false =>
            simp only [cyl2, Set.mem_inter_iff, Set.mem_ofPred_eq] at hc1 hc2
            rw [hc1.1.symm.trans hc2.1, hr]
          | true =>
            simp only [cyl2, Set.mem_inter_iff, Set.mem_ofPred_eq] at hc1 hc2
            rw [hc1.1.symm.trans hc2.1, hr]
    | seq s t =>
      simp only [execT] at h1 h2
      cases hs1 : execT w p isHash fuel inHash s mem regs τ₁ with
      | none => simp [hs1] at h1
      | some res1 =>
        cases hs2 : execT w p isHash fuel inHash s mem regs τ₂ with
        | none => simp [hs2] at h2
        | some res2 =>
          rcases res1 with ⟨o₁', m₁', r₁', τ₁', c₁'⟩
          rcases res2 with ⟨o₂', m₂', r₂', τ₂', c₂'⟩
          obtain ⟨τc₁, hτ1, -, hsuf1⟩ := execT_suffix hs1
          obtain ⟨τc₂, hτ2, -, hsuf2⟩ := execT_suffix hs2
          subst hτ1; subst hτ2
          rw [cyl2_append] at hc1 hc2
          have hceq : τc₁ = τc₂ := ih (by simpa using hsuf1 []) (by simpa using hsuf2 []) hc1.1 hc2.1
          subst hceq
          have hsame := (hsuf1 []).symm.trans (hsuf2 [])
          simp only [Option.some.injEq, Prod.mk.injEq] at hsame
          obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hsame
          cases o₁' with
          | returned v =>
            simp only [hs1, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hs2, Option.some.injEq, Prod.mk.injEq] at h2
            rw [h1.2.2.2.1, h2.2.2.2.1]
          | normal =>
            simp only [hs1] at h1; simp only [hs2] at h2
            cases ht1 : execT w p isHash fuel inHash t m₁' r₁' τ₁' with
            | none => simp [ht1] at h1
            | some res1b =>
              cases ht2 : execT w p isHash fuel inHash t m₁' r₁' τ₂' with
              | none => simp [ht2] at h2
              | some res2b =>
                rcases res1b with ⟨_, _, _, τ1b, _⟩; rcases res2b with ⟨_, _, _, τ2b, _⟩
                simp only [ht1, Option.some.injEq, Prod.mk.injEq] at h1
                simp only [ht2, Option.some.injEq, Prod.mk.injEq] at h2
                obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
                exact congrArg (τc₁ ++ ·) (ih ht1 ht2 hc1.2 hc2.2)
    | cond e s t =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h1
      | some v =>
        simp only [he] at h1 h2
        cases hb1 : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ₁ with
        | none => simp [hb1] at h1
        | some res1 =>
          cases hb2 : execT w p isHash fuel inHash (if v = 0 then t else s) mem regs τ₂ with
          | none => simp [hb2] at h2
          | some res2 =>
            rcases res1 with ⟨_, _, _, τ1', _⟩; rcases res2 with ⟨_, _, _, τ2', _⟩
            simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
            simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
            obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
            exact ih hb1 hb2 hc1 hc2
    | loop e body =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ with
      | none => simp [he] at h1
      | some v =>
        simp only [he] at h1 h2
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h1 h2
          rw [h1.2.2.2.1, h2.2.2.2.1]
        · simp only [hv, ↓reduceIte] at h1 h2
          cases hb1 : execT w p isHash fuel inHash body mem regs τ₁ with
          | none => simp [hb1] at h1
          | some res1 =>
            cases hb2 : execT w p isHash fuel inHash body mem regs τ₂ with
            | none => simp [hb2] at h2
            | some res2 =>
              rcases res1 with ⟨o₁', m₁', r₁', τ₁', c₁'⟩
              rcases res2 with ⟨o₂', m₂', r₂', τ₂', c₂'⟩
              obtain ⟨τc₁, hτ1, -, hsuf1⟩ := execT_suffix hb1
              obtain ⟨τc₂, hτ2, -, hsuf2⟩ := execT_suffix hb2
              subst hτ1; subst hτ2
              rw [cyl2_append] at hc1 hc2
              have hceq : τc₁ = τc₂ := ih (by simpa using hsuf1 []) (by simpa using hsuf2 []) hc1.1 hc2.1
              subst hceq
              have hsame := (hsuf1 []).symm.trans (hsuf2 [])
              simp only [Option.some.injEq, Prod.mk.injEq] at hsame
              obtain ⟨rfl, rfl, rfl, -, rfl⟩ := hsame
              cases o₁' with
              | returned u =>
                simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
                simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
                rw [h1.2.2.2.1, h2.2.2.2.1]
              | normal =>
                simp only [hb1] at h1; simp only [hb2] at h2
                cases hlp1 : execT w p isHash fuel inHash (.loop e body) m₁' r₁' τ₁' with
                | none => simp [hlp1] at h1
                | some res1b =>
                  cases hlp2 : execT w p isHash fuel inHash (.loop e body) m₁' r₁' τ₂' with
                  | none => simp [hlp2] at h2
                  | some res2b =>
                    rcases res1b with ⟨_, _, _, τ1b, _⟩; rcases res2b with ⟨_, _, _, τ2b, _⟩
                    simp only [hlp1, Option.some.injEq, Prod.mk.injEq] at h1
                    simp only [hlp2, Option.some.injEq, Prod.mk.injEq] at h2
                    obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
                    exact congrArg (τc₁ ++ ·) (ih hlp1 hlp2 hc1.2 hc2.2)
    | call r f args =>
      simp only [execT] at h1 h2
      cases hargs : evalArgs w ⟨mem, regs, 0⟩ args with
      | none => simp [hargs] at h1
      | some vs =>
        cases hf : p.procs[f]? with
        | none => simp [hargs, hf] at h1
        | some body =>
          simp only [hargs, hf] at h1 h2
          cases hb1 : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ₁ with
          | none => simp only [hb1] at h1; cases h1
          | some res1 =>
            cases hb2 : execT w p isHash fuel (inHash || isHash f) body mem (fun i => vs.getD i 0) τ₂ with
            | none => simp only [hb2] at h2; cases h2
            | some res2 =>
              rcases res1 with ⟨_, _, _, τ1', _⟩; rcases res2 with ⟨_, _, _, τ2', _⟩
              simp only [hb1, Option.some.injEq, Prod.mk.injEq] at h1
              simp only [hb2, Option.some.injEq, Prod.mk.injEq] at h2
              obtain ⟨-, -, -, rfl, -⟩ := h1; obtain ⟨-, -, -, rfl, -⟩ := h2
              exact ih hb1 hb2 hc1 hc2
    | ret e =>
      simp only [execT] at h1 h2
      cases he : e.eval w ⟨mem, regs, 0⟩ <;> simp [he] at h1 h2
      rw [h1.2.2.2.1, h2.2.2.2.1]

/-! ### Exact measure equality `coins_runsTo_eq_prod_runsTo2` -/

/-- Measurability of any two-stream `RunsTo2` event. -/
theorem measurableSet_runsTo2 (w : ℕ) (p : Program) (isHash : ℕ → Bool) (input : List ℕ)
    (E : List ℕ → ℕ → Prop) :
    MeasurableSet {pω : (ℕ → Bool) × (ℕ → Bool) |
      ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ E out cost} := by
  let S : Set (List (Bool × ℕ)) :=
    {τ | ∃ fuel out cost, runT w p isHash input fuel τ = some (out, cost) ∧ E out cost}
  have hEq : {pω : (ℕ → Bool) × (ℕ → Bool) |
      ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ E out cost} =
      ⋃ τ ∈ S, cyl2 w 0 0 τ := by
    ext ⟨ωA, ωH⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · rintro ⟨out, cost, ⟨fuel, hrun⟩, hE⟩
      unfold run2 at hrun
      cases hex : exec2 w p isHash ωA ωH fuel false (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, posA := 0, posH := 0 } with
      | none => simp [hex] at hrun
      | some res =>
        rcases res with ⟨o, ⟨m', r', pA', pH'⟩, c'⟩
        simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨τ, hτ, hcyl, -, -⟩ := exec2_iff_execT.mp hex
        exact ⟨τ, ⟨fuel, _, _, by simp [runT, hτ], hE⟩, hcyl⟩
    · rintro ⟨τ, ⟨fuel, out, cost, hrunT, hE⟩, hcyl⟩
      unfold runT at hrunT
      cases hex : execT w p isHash fuel false (.call 0 0 [.const input.length])
          (initMem input) (fun _ => 0) τ with
      | none => simp [hex] at hrunT
      | some res =>
        rcases res with ⟨o, m', r', rem, c'⟩
        cases rem with
        | cons _ _ => simp [hex] at hrunT
        | nil =>
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrunT
          obtain ⟨rfl, rfl⟩ := hrunT
          have hex2 := exec2_iff_execT.mpr ⟨τ, hex, hcyl, rfl, rfl⟩
          exact ⟨_, _, ⟨fuel, by simp [run2, hex2]⟩, hE⟩
  rw [hEq]
  exact MeasurableSet.biUnion (Set.to_countable S) fun τ _ => measurableSet_cyl2 w 0 0 τ

/-- **Exact 1-tape / 2-tape equivalence**: splitting `rand` calls by `isHash : ℕ → Bool` onto two
independent `coins` streams preserves the exact probability of EVERY halting event `E out cost`. -/
theorem coins_runsTo_eq_prod_runsTo2 (w : ℕ) (p : Program) (isHash : ℕ → Bool) (input : List ℕ)
    (E : List ℕ → ℕ → Prop) :
    coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ E out cost} =
      (coins.prod coins) {pω | ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ E out cost} := by
  let S : Set (List (Bool × ℕ)) :=
    {τ | ∃ fuel out cost, runT w p isHash input fuel τ = some (out, cost) ∧ E out cost}
  have hS_lt : ∀ τ ∈ S, ∀ x ∈ τ, x.2 < 2 ^ w := by
    rintro τ ⟨fuel, out, cost, hrunT, -⟩
    unfold runT at hrunT
    cases hex : execT w p isHash fuel false (.call 0 0 [.const input.length])
        (initMem input) (fun _ => 0) τ with
    | none => simp [hex] at hrunT
    | some res =>
      rcases res with ⟨o, m', r', rem, c'⟩
      cases rem with
      | cons _ _ => simp [hex] at hrunT
      | nil =>
        obtain ⟨τc, hτ, hlt, -⟩ := execT_suffix hex
        simp only [List.append_nil] at hτ; subst hτ
        exact hlt
  have h1 : {ω | ∃ out cost, RunsTo w p input ω out cost ∧ E out cost} = ⋃ τ ∈ S, cyl1 w 0 τ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · rintro ⟨out, cost, ⟨fuel, hrun⟩, hE⟩
      unfold run at hrun
      cases hex : exec w p ω fuel (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, pos := 0 } with
      | none => simp [hex] at hrun
      | some res =>
        rcases res with ⟨o, ⟨m', r', p'⟩, c'⟩
        simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨τ, hτ, hcyl, -⟩ := (exec_iff_execT (isHash := isHash) (inHash := false)).mp hex
        exact ⟨τ, ⟨fuel, _, _, by simp [runT, hτ], hE⟩, hcyl⟩
    · rintro ⟨τ, ⟨fuel, out, cost, hrunT, hE⟩, hcyl⟩
      unfold runT at hrunT
      cases hex : execT w p isHash fuel false (.call 0 0 [.const input.length])
          (initMem input) (fun _ => 0) τ with
      | none => simp [hex] at hrunT
      | some res =>
        rcases res with ⟨o, m', r', rem, c'⟩
        cases rem with
        | cons _ _ => simp [hex] at hrunT
        | nil =>
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrunT
          obtain ⟨rfl, rfl⟩ := hrunT
          have hex1 := (exec_iff_execT (isHash := isHash) (inHash := false)).mpr ⟨τ, hex, hcyl, rfl⟩
          exact ⟨_, _, ⟨fuel, by simp [run, hex1]⟩, hE⟩
  have h2 : {pω : (ℕ → Bool) × (ℕ → Bool) |
      ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ E out cost} =
      ⋃ τ ∈ S, cyl2 w 0 0 τ := by
    ext ⟨ωA, ωH⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, S]
    constructor
    · rintro ⟨out, cost, ⟨fuel, hrun⟩, hE⟩
      unfold run2 at hrun
      cases hex : exec2 w p isHash ωA ωH fuel false (.call 0 0 [.const input.length])
          { mem := initMem input, regs := fun _ => 0, posA := 0, posH := 0 } with
      | none => simp [hex] at hrun
      | some res =>
        rcases res with ⟨o, ⟨m', r', pA', pH'⟩, c'⟩
        simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨τ, hτ, hcyl, -, -⟩ := exec2_iff_execT.mp hex
        exact ⟨τ, ⟨fuel, _, _, by simp [runT, hτ], hE⟩, hcyl⟩
    · rintro ⟨τ, ⟨fuel, out, cost, hrunT, hE⟩, hcyl⟩
      unfold runT at hrunT
      cases hex : execT w p isHash fuel false (.call 0 0 [.const input.length])
          (initMem input) (fun _ => 0) τ with
      | none => simp [hex] at hrunT
      | some res =>
        rcases res with ⟨o, m', r', rem, c'⟩
        cases rem with
        | cons _ _ => simp [hex] at hrunT
        | nil =>
          simp only [hex, Option.some.injEq, Prod.mk.injEq] at hrunT
          obtain ⟨rfl, rfl⟩ := hrunT
          have hex2 := exec2_iff_execT.mpr ⟨τ, hex, hcyl, rfl, rfl⟩
          exact ⟨_, _, ⟨fuel, by simp [run2, hex2]⟩, hE⟩
  have hdisj1 : S.PairwiseDisjoint (cyl1 w 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω hc1 hc2
    obtain ⟨f₁, _, _, hr₁, -⟩ := hτ₁
    obtain ⟨f₂, _, _, hr₂, -⟩ := hτ₂
    unfold runT at hr₁ hr₂
    cases hx1 : execT w p isHash f₁ false (.call 0 0 [.const input.length]) (initMem input) (fun _ => 0) τ₁ with
    | none => simp [hx1] at hr₁
    | some r1 =>
      cases hx2 : execT w p isHash f₂ false (.call 0 0 [.const input.length]) (initMem input) (fun _ => 0) τ₂ with
      | none => simp [hx2] at hr₂
      | some r2 =>
        rcases r1 with ⟨o₁, m₁, rg₁, rem₁, c₁⟩; rcases r2 with ⟨o₂, m₂, rg₂, rem₂, c₂⟩
        cases rem₁ with
        | cons _ _ => simp [hx1] at hr₁
        | nil =>
          cases rem₂ with
          | cons _ _ => simp [hx2] at hr₂
          | nil =>
            exact hne (execT_unique_cyl1 (execT_mono (le_max_left f₁ f₂) hx1)
              (execT_mono (le_max_right f₁ f₂) hx2) hc1 hc2)
  have hdisj2 : S.PairwiseDisjoint (cyl2 w 0 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ⟨ωA, ωH⟩ hc1 hc2
    obtain ⟨f₁, _, _, hr₁, -⟩ := hτ₁
    obtain ⟨f₂, _, _, hr₂, -⟩ := hτ₂
    unfold runT at hr₁ hr₂
    cases hx1 : execT w p isHash f₁ false (.call 0 0 [.const input.length]) (initMem input) (fun _ => 0) τ₁ with
    | none => simp [hx1] at hr₁
    | some r1 =>
      cases hx2 : execT w p isHash f₂ false (.call 0 0 [.const input.length]) (initMem input) (fun _ => 0) τ₂ with
      | none => simp [hx2] at hr₂
      | some r2 =>
        rcases r1 with ⟨o₁, m₁, rg₁, rem₁, c₁⟩; rcases r2 with ⟨o₂, m₂, rg₂, rem₂, c₂⟩
        cases rem₁ with
        | cons _ _ => simp [hx1] at hr₁
        | nil =>
          cases rem₂ with
          | cons _ _ => simp [hx2] at hr₂
          | nil =>
            exact hne (execT_unique_cyl2 (execT_mono (le_max_left f₁ f₂) hx1)
              (execT_mono (le_max_right f₁ f₂) hx2) hc1 hc2)
  rw [h1, h2, measure_biUnion (Set.to_countable S) hdisj1 (fun τ _ => measurableSet_cyl1 w 0 τ),
    measure_biUnion (Set.to_countable S) hdisj2 (fun τ _ => measurableSet_cyl2 w 0 0 τ)]
  refine tsum_congr fun τ => ?_
  rw [coins_cyl1 (hS_lt τ.1 τ.2), prod_coins_cyl2 (hS_lt τ.1 τ.2)]

/-! ### Fubini conditioning helper on `coins.prod coins` -/

/-- **Fubini conditioning on two independent `coins` streams**:
if `ωA ∈ A` holds except with probability `≤ δA`, and for every fixed `ωA ∈ A`, the event
`(ωA, ωH) ∈ B` holds except with probability `≤ δH` over `ωH ~ coins`, then `(ωA, ωH) ∈ B`
holds except with probability `≤ δA + δH` under `coins.prod coins`. -/
theorem prod_compl_le_of_fiber {A : Set (ℕ → Bool)} {B : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) {δA δH : ENNReal}
    (hA : coins Aᶜ ≤ δA)
    (hB : ∀ ωA ∈ A, coins {ωH | (ωA, ωH) ∉ B} ≤ δH) :
    (coins.prod coins) Bᶜ ≤ δA + δH := by
  rw [Measure.prod_apply hmB.compl]
  rw [← setLIntegral_univ, ← Set.union_compl_self A,
    lintegral_union hmA.compl disjoint_compl_right]
  have h1 : (∫⁻ ωA in A, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins) ≤ δH := by
    calc (∫⁻ ωA in A, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins)
        ≤ ∫⁻ _ in A, δH ∂coins := setLIntegral_mono_ae' hmA (Filter.Eventually.of_forall hB)
      _ = δH * coins A := setLIntegral_const A δH
      _ ≤ δH * 1 := mul_le_mul_right prob_le_one _
      _ = δH := mul_one _
  have h2 : (∫⁻ ωA in Aᶜ, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins) ≤ δA := by
    calc (∫⁻ ωA in Aᶜ, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins)
        ≤ ∫⁻ _ in Aᶜ, (1 : ENNReal) ∂coins :=
          setLIntegral_mono_ae' hmA.compl (Filter.Eventually.of_forall fun _ _ => prob_le_one)
      _ = 1 * coins Aᶜ := setLIntegral_const Aᶜ 1
      _ = coins Aᶜ := one_mul _
      _ ≤ δA := hA
  calc (∫⁻ ωA in A, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins) +
        (∫⁻ ωA in Aᶜ, coins (Prod.mk ωA ⁻¹' Bᶜ) ∂coins)
      ≤ δH + δA := add_le_add h1 h2
    _ = δA + δH := add_comm _ _

/-- Complement form of `prod_compl_le_of_fiber`: lower bound `1 - (δA + δH) ≤ (coins.prod coins) B`. -/
theorem one_sub_le_prod_of_fiber {A : Set (ℕ → Bool)} {B : Set ((ℕ → Bool) × (ℕ → Bool))}
    (hmA : MeasurableSet A) (hmB : MeasurableSet B) {δA δH : ENNReal}
    (hA : coins Aᶜ ≤ δA)
    (hB : ∀ ωA ∈ A, coins {ωH | (ωA, ωH) ∉ B} ≤ δH) :
    1 - (δA + δH) ≤ (coins.prod coins) B := by
  have hcompl := prod_compl_le_of_fiber hmA hmB hA hB
  have hprob : (coins.prod coins) B + (coins.prod coins) Bᶜ = 1 := by
    rw [measure_add_measure_compl hmB, measure_univ]
  have hsub : 1 - (coins.prod coins) Bᶜ = (coins.prod coins) B :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) (by rw [add_comm, hprob])
  rw [← hsub]
  exact tsub_le_tsub_left hcompl 1

end Vizing
