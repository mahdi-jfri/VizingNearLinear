module

public import Vizing.Prob.TwoStream
public import WordRAM.ProbRuns

/-!
# Hashmap conditioning and oracle-to-implementation bridge

Combines an algorithm analyzed against an abstract deterministic dictionary model `M` (spending
non-dictionary time `T_A` and issuing a valid operation sequence `ops` with probability
`≥ 1 - δ_alg`) with a randomized hash-backed dictionary implementation (answering any fixed valid
operation sequence `ops` identically to `M` in total dictionary time `≤ T_H` with probability
`≥ 1 - δ_dict`, including mid-run dictionary restarts), yielding an unconditional single-tape
`RunsTo` bound:

`1 - (δ_alg + δ_dict) ≤ coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good out ∧ cost ≤ T_A + T_H}`.

Also provides `HashCond.prefix_combine` for the special case where a fixed-length hash seed is
drawn once at the start of the run.
-/

@[expose] public section

namespace Vizing

open WordRAM MeasureTheory
open scoped ENNReal

/-! ### Abstract dictionary model and memory-separated oracle execution -/

/-- Abstract deterministic specification of a dictionary's procedures:
given abstract state `ds : σ`, procedure index `f : ℕ`, and argument list `vs : List ℕ`,
returns `some (returnVal, ds')` if the call is valid. -/
abbrev DictModel (σ : Type) := σ → ℕ → List ℕ → Option (ℕ × σ)

/-- Run a sequence of operations through the abstract dictionary model `M`. -/
def DictModel.runSeq {σ : Type} (M : DictModel σ) : σ → List (ℕ × List ℕ) → Option σ
  | ds, [] => some ds
  | ds, (f, vs) :: rest =>
    match M ds f vs with
    | none => none
    | some (_, ds') => M.runSeq ds' rest

theorem DictModel.runSeq_append {σ : Type} (M : DictModel σ) :
    ∀ (ds : σ) (ops₁ ops₂ : List (ℕ × List ℕ)),
      M.runSeq ds (ops₁ ++ ops₂) =
        match M.runSeq ds ops₁ with
        | none => none
        | some ds₁ => M.runSeq ds₁ ops₂ := by
  intro ds ops₁
  induction ops₁ generalizing ds with
  | nil => intro ops₂; rfl
  | cons op rest ih =>
    intro ops₂
    rcases op with ⟨f, vs⟩
    simp only [List.cons_append, DictModel.runSeq]
    cases M ds f vs with
    | none => rfl
    | some res => exact ih res.2 ops₂

/-- Expression evaluation restricted to non-private memory (`isPriv addr = false`). -/
def evalOut (w : ℕ) (isPriv : ℕ → Bool) (st : State) : Expr → Option ℕ
  | .const n => if n < 2 ^ w then some n else none
  | .reg r => some (st.regs r)
  | .load a =>
    match evalOut w isPriv st a with
    | none => none
    | some x => if isPriv x then none else some (st.mem x)
  | .bin op a b =>
    match evalOut w isPriv st a, evalOut w isPriv st b with
    | some x, some y => if op.eval x y < 2 ^ w then some (op.eval x y) else none
    | _, _ => none

/-- Argument-list evaluation restricted to non-private memory. -/
def evalArgsOut (w : ℕ) (isPriv : ℕ → Bool) (st : State) : List Expr → Option (List ℕ)
  | [] => some []
  | e :: es =>
    match evalOut w isPriv st e, evalArgsOut w isPriv st es with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem evalOut_eq_eval {w : ℕ} {isPriv : ℕ → Bool} {mem₁ mem₂ regs : ℕ → ℕ} {p₁ p₂ : ℕ}
    (hmem : ∀ a, isPriv a = false → mem₁ a = mem₂ a) :
    ∀ {e : Expr} {v : ℕ},
      evalOut w isPriv ⟨mem₁, regs, p₁⟩ e = some v →
      e.eval w ⟨mem₂, regs, p₂⟩ = some v := by
  intro e
  induction e with
  | const n => intro v h; simpa [evalOut, Expr.eval] using h
  | reg r => intro v h; simpa [evalOut, Expr.eval] using h
  | load a ih =>
    intro v h
    simp only [evalOut] at h
    cases ha : evalOut w isPriv ⟨mem₁, regs, p₁⟩ a with
    | none => simp [ha] at h
    | some x =>
      simp only [ha] at h
      cases hp : isPriv x with
      | true => simp [hp] at h
      | false =>
        simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
        rw [Expr.eval, ih ha]; dsimp only; rw [← h, hmem x hp]; rfl
  | bin op a b iha ihb =>
    intro v h
    simp only [evalOut] at h
    cases ha : evalOut w isPriv ⟨mem₁, regs, p₁⟩ a with
    | none => simp [ha] at h
    | some x =>
      cases hb : evalOut w isPriv ⟨mem₁, regs, p₁⟩ b with
      | none => simp [ha, hb] at h
      | some y =>
        simp only [ha, hb] at h
        rw [Expr.eval, iha ha, ihb hb]; exact h

theorem evalArgsOut_eq_evalArgs {w : ℕ} {isPriv : ℕ → Bool} {mem₁ mem₂ regs : ℕ → ℕ} {p₁ p₂ : ℕ}
    (hmem : ∀ a, isPriv a = false → mem₁ a = mem₂ a) :
    ∀ {args : List Expr} {vs : List ℕ},
      evalArgsOut w isPriv ⟨mem₁, regs, p₁⟩ args = some vs →
      evalArgs w ⟨mem₂, regs, p₂⟩ args = some vs := by
  intro args
  induction args with
  | nil => intro vs h; simpa [evalArgsOut, evalArgs] using h
  | cons e es ih =>
    intro vs h
    simp only [evalArgsOut] at h
    cases he : evalOut w isPriv ⟨mem₁, regs, p₁⟩ e with
    | none => simp [he] at h
    | some v =>
      cases hes : evalArgsOut w isPriv ⟨mem₁, regs, p₁⟩ es with
      | none => simp [he, hes] at h
      | some vs' =>
        simp only [he, hes, Option.some.injEq] at h
        rw [evalArgs, evalOut_eq_eval hmem he, ih hes]; dsimp only; rw [h]

/-- Oracle-model WordRAM execution on algorithm tape `ωA`:
* Every load/store outside `isHash` procedures must stay outside `isPriv`.
* Every call to `f` with `isHash f = true` is answered by `M ds f vs`, recorded in `ops`, and
  charged only `argsSize args + 1` (zero dictionary-body steps). -/
def execOracle {σ : Type} (w : ℕ) (p : Program) (isHash isPriv : ℕ → Bool) (M : DictModel σ)
    (ωA : ℕ → Bool) :
    ℕ → Stmt → State → σ →
    Option (Outcome × State × σ × ℕ × List (ℕ × List ℕ))
  | 0, _, _, _ => none
  | fuel + 1, s, st, ds =>
    match s with
    | .nop => some (.normal, st, ds, 1, [])
    | .assign r e =>
      match evalOut w isPriv st e with
      | none => none
      | some v => some (.normal, { st with regs := Function.update st.regs r v }, ds, e.size + 1, [])
    | .store a e =>
      match evalOut w isPriv st a, evalOut w isPriv st e with
      | some x, some v =>
        if isPriv x then none
        else some (.normal, { st with mem := Function.update st.mem x v }, ds, a.size + e.size + 1, [])
      | _, _ => none
    | .rand r =>
      some (.normal,
        { st with regs := Function.update st.regs r (readWord ωA st.pos w), pos := st.pos + w },
        ds, 1, [])
    | .seq s t =>
      match execOracle w p isHash isPriv M ωA fuel s st ds with
      | none => none
      | some (.returned v, st', ds', c, ops) => some (.returned v, st', ds', c + 1, ops)
      | some (.normal, st', ds', c, ops₁) =>
        match execOracle w p isHash isPriv M ωA fuel t st' ds' with
        | none => none
        | some (o, st'', ds'', c', ops₂) => some (o, st'', ds'', c + c' + 1, ops₁ ++ ops₂)
    | .cond e s t =>
      match evalOut w isPriv st e with
      | none => none
      | some v =>
        match execOracle w p isHash isPriv M ωA fuel (if v = 0 then t else s) st ds with
        | none => none
        | some (o, st', ds', c, ops) => some (o, st', ds', e.size + c + 1, ops)
    | .loop e body =>
      match evalOut w isPriv st e with
      | none => none
      | some v =>
        if v = 0 then some (.normal, st, ds, e.size + 1, []) else
        match execOracle w p isHash isPriv M ωA fuel body st ds with
        | none => none
        | some (.returned u, st', ds', c, ops) => some (.returned u, st', ds', e.size + c + 1, ops)
        | some (.normal, st', ds', c, ops₁) =>
          match execOracle w p isHash isPriv M ωA fuel (.loop e body) st' ds' with
          | none => none
          | some (o, st'', ds'', c', ops₂) =>
            some (o, st'', ds'', e.size + c + c' + 1, ops₁ ++ ops₂)
    | .call r f args =>
      match evalArgsOut w isPriv st args with
      | none => none
      | some vs =>
        if isHash f then
          match M ds f vs with
          | none => none
          | some (u, ds') =>
            some (.normal, { st with regs := Function.update st.regs r u }, ds',
              argsSize args + 1, [(f, vs)])
        else
          match p.procs[f]? with
          | none => none
          | some body =>
            match execOracle w p isHash isPriv M ωA fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => none
            | some (o, st', ds', c, ops) =>
              let u := match o with
                | .returned u => u
                | .normal => 0
              some (.normal, { st' with regs := Function.update st.regs r u }, ds',
                argsSize args + c + 1, ops)
    | .ret e =>
      match evalOut w isPriv st e with
      | none => none
      | some v => some (.returned v, st, ds, e.size + 1, [])

/-- Oracle-model run of `p` on `input`: returns `(out, costA, ops)`, requiring output cells
`0, …, out.length - 1` to lie outside `isPriv`. -/
def runOracle {σ : Type} (w : ℕ) (p : Program) (isHash isPriv : ℕ → Bool) (M : DictModel σ)
    (ds₀ : σ) (ωA : ℕ → Bool) (input : List ℕ) (fuel : ℕ) :
    Option (List ℕ × ℕ × List (ℕ × List ℕ)) :=
  match execOracle w p isHash isPriv M ωA fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => none
  | some (_, st, _, cA, ops) =>
    if (List.range (st.regs 0)).all (fun i => !isPriv i) then
      some ((List.range (st.regs 0)).map st.mem, cA, ops)
    else none

/-- `RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops`: under the abstract dictionary
oracle `M`, `p` halts on `input` with algorithm random bits `ωA`, producing output `out`,
non-dictionary cost `costA`, and dictionary operation sequence `ops`. -/
def RunsOracle {σ : Type} (w : ℕ) (p : Program) (isHash isPriv : ℕ → Bool) (M : DictModel σ)
    (ds₀ : σ) (input : List ℕ) (ωA : ℕ → Bool) (out : List ℕ) (costA : ℕ)
    (ops : List (ℕ × List ℕ)) : Prop :=
  ∃ fuel, runOracle w p isHash isPriv M ds₀ ωA input fuel = some (out, costA, ops)

/-! ### Finite-bit locality and measurability of `RunsOracle` -/

private theorem execOracle_pos_le {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ωA : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st st' : State} {ds ds' : σ} {o c ops},
      execOracle w p isHash isPriv M ωA fuel s st ds = some (o, st', ds', c, ops) →
      st.pos ≤ st'.pos ∧ st'.pos ≤ st.pos + 2 ^ fuel * w := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execOracle] at h
  | succ fuel ih =>
    intro s st st' ds ds' o c ops h
    have h2 : 2 ^ (fuel + 1) * w = 2 ^ fuel * w + 2 ^ fuel * w := by rw [pow_succ']; ring
    cases s with
    | nop =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h; omega
    | assign r e =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; simp
    | store a e =>
      simp only [execOracle] at h
      cases ha : evalOut w isPriv st a with
      | none => simp [ha] at h
      | some x =>
        cases he : evalOut w isPriv st e with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : isPriv x <;> simp [hp] at h
          obtain ⟨-, rfl, -⟩ := h; simp
    | rand r =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      have h1 : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
      exact ⟨Nat.le_add_right _ _, by nlinarith⟩
    | seq s t =>
      simp only [execOracle] at h
      cases hs : execOracle w p isHash isPriv M ωA fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
        have h1 := ih hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; omega
        | normal =>
          simp only [hs] at h
          cases ht : execOracle w p isHash isPriv M ωA fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h
            have h2' := ih ht; omega
    | cond e s t =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execOracle w p isHash isPriv M ωA fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h
          have h1 := ih hb; omega
    | loop e body =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, rfl, -⟩ := h; omega
        · simp only [hv, ↓reduceIte] at h
          cases hb : execOracle w p isHash isPriv M ωA fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
            have h1 := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h; omega
            | normal =>
              simp only [hb] at h
              cases hlp : execOracle w p isHash isPriv M ωA fuel (.loop e body) st₁ ds₁ with
              | none => simp [hlp] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
                simp only [hlp, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, rfl, -⟩ := h
                have h2' := ih hlp; omega
    | call r f args =>
      simp only [execOracle] at h
      cases hargs : evalArgsOut w isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          simp only [hh, ↓reduceIte] at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds'⟩
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl, -⟩ := h; simp
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
          cases hf : p.procs[f]? with
          | none => simp [hf] at h
          | some body =>
            simp only [hf] at h
            cases hbody : execOracle w p isHash isPriv M ωA fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, rfl, -⟩ := h
              have h1 := ih hbody; dsimp only at h1 ⊢; omega
    | ret e =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl, -⟩ := h; simp

private theorem execOracle_congr {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} :
    ∀ {fuel : ℕ} {ω₁ ω₂ : ℕ → Bool} {s : Stmt} {st : State} {ds : σ},
      (∀ i, st.pos ≤ i → i < st.pos + 2 ^ fuel * w → ω₁ i = ω₂ i) →
      execOracle w p isHash isPriv M ω₁ fuel s st ds =
        execOracle w p isHash isPriv M ω₂ fuel s st ds := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro ω₁ ω₂ s st ds heq
    have h2 : 2 ^ (fuel + 1) * w = 2 ^ fuel * w + 2 ^ fuel * w := by rw [pow_succ']; ring
    have heq_half : ∀ i, st.pos ≤ i → i < st.pos + 2 ^ fuel * w → ω₁ i = ω₂ i :=
      fun i h1 h2' => heq i h1 (by omega)
    cases s with
    | nop => rfl
    | assign r e => rfl
    | store a e => rfl
    | rand r =>
      have h1 : 1 ≤ 2 ^ (fuel + 1) := Nat.one_le_two_pow
      have hrw : readWord ω₁ st.pos w = readWord ω₂ st.pos w :=
        readWord_congr fun i hi1 hi2 => heq i hi1 (by nlinarith)
      simp only [execOracle, hrw]
    | seq s t =>
      simp only [execOracle, ih heq_half]
      cases hs : execOracle w p isHash isPriv M ω₂ fuel s st ds with
      | none => rfl
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
        cases o₁ with
        | returned v => rfl
        | normal =>
          have hpos := execOracle_pos_le hs
          have heq₂ : ∀ i, st₁.pos ≤ i → i < st₁.pos + 2 ^ fuel * w → ω₁ i = ω₂ i :=
            fun i h1 h2' => heq i (by omega) (by omega)
          simp only [ih heq₂]
    | cond e s t =>
      simp only [execOracle]
      cases evalOut w isPriv st e with
      | none => rfl
      | some v => simp only [ih heq_half]
    | loop e body =>
      simp only [execOracle]
      cases evalOut w isPriv st e with
      | none => rfl
      | some v =>
        by_cases hv : v = 0
        · simp [hv]
        · simp only [hv, ↓reduceIte, ih heq_half]
          cases hb : execOracle w p isHash isPriv M ω₂ fuel body st ds with
          | none => rfl
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
            cases o₁ with
            | returned u => rfl
            | normal =>
              have hpos := execOracle_pos_le hb
              have heq₂ : ∀ i, st₁.pos ≤ i → i < st₁.pos + 2 ^ fuel * w → ω₁ i = ω₂ i :=
                fun i h1 h2' => heq i (by omega) (by omega)
              simp only [ih heq₂]
    | call r f args =>
      simp only [execOracle]
      cases evalArgsOut w isPriv st args with
      | none => rfl
      | some vs =>
        cases isHash f with
        | true => rfl
        | false =>
          cases p.procs[f]? with
          | none => rfl
          | some body =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [ih (st := { st with regs := fun i => vs.getD i 0 }) heq_half]
    | ret e => rfl

/-- Any event defined over `RunsOracle` outputs, algorithm cost, and dictionary ops is measurable. -/
theorem measurableSet_runsOracle {σ : Type} (w : ℕ) (p : Program) (isHash isPriv : ℕ → Bool)
    (M : DictModel σ) (ds₀ : σ) (input : List ℕ)
    (P : List ℕ → ℕ → List (ℕ × List ℕ) → Prop) :
    MeasurableSet {ωA : ℕ → Bool | ∃ out costA ops,
      RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops ∧ P out costA ops} := by
  have hEq : {ωA : ℕ → Bool | ∃ out costA ops,
      RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops ∧ P out costA ops} =
      ⋃ fuel : ℕ, {ωA | ∃ out costA ops,
        runOracle w p isHash isPriv M ds₀ ωA input fuel = some (out, costA, ops) ∧ P out costA ops} := by
    ext ωA; simp only [RunsOracle, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact ⟨fun ⟨out, cA, ops, ⟨fuel, hr⟩, hP⟩ => ⟨fuel, out, cA, ops, hr, hP⟩,
           fun ⟨fuel, out, cA, ops, hr, hP⟩ => ⟨out, cA, ops, ⟨fuel, hr⟩, hP⟩⟩
  rw [hEq]
  refine MeasurableSet.iUnion fun fuel => measurableSet_of_dependsOn_finite
    (Set.finite_lt_nat (2 ^ fuel * w)) ?_
  intro ω₁ ω₂ heq
  have hrun : runOracle w p isHash isPriv M ds₀ ω₁ input fuel =
      runOracle w p isHash isPriv M ds₀ ω₂ input fuel := by
    unfold runOracle
    rw [execOracle_congr (fuel := fuel) (ω₁ := ω₁) (ω₂ := ω₂)
      (st := { mem := initMem input, regs := fun _ => 0, pos := 0 })
      (fun i _ hi => heq i (by simpa using hi))]
  show (∃ out costA ops, runOracle w p isHash isPriv M ds₀ ω₁ input fuel = some (out, costA, ops) ∧
      P out costA ops) =
    (∃ out costA ops, runOracle w p isHash isPriv M ds₀ ω₂ input fuel = some (out, costA, ops) ∧
      P out costA ops)
  rw [hrun]

/-! ### Sequential dictionary execution (`ExecDictSeq`) and simulation theorem -/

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

/-- When `inHash = true`, `exec2` ignores `ωA`/`posA` and agrees identically with single-tape
`exec` on `ωH`. -/
theorem exec2_true_iff_exec {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ωA ωH : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {mem regs : ℕ → ℕ} {posA posH : ℕ}
      {o : Outcome} {mem' regs' : ℕ → ℕ} {posA' posH' c : ℕ},
      exec2 w p isHash ωA ωH fuel true s ⟨mem, regs, posA, posH⟩ =
          some (o, ⟨mem', regs', posA', posH'⟩, c) ↔
        exec w p ωH fuel s ⟨mem, regs, posH⟩ = some (o, ⟨mem', regs', posH'⟩, c) ∧ posA' = posA := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _; simp [exec2, exec]
  | succ fuel ih =>
    intro s mem regs posA posH o mem' regs' posA' posH' c
    cases s with
    | nop =>
      simp only [exec2, exec, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq, State.mk.injEq]
      tauto
    | assign r e =>
      have heeq := expr_eval_pos_irrel w e mem regs 0 posH
      simp only [exec2, exec, State2.toState, heeq]
      cases e.eval w ⟨mem, regs, posH⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq, State.mk.injEq]
        tauto
    | store a e =>
      have haeq := expr_eval_pos_irrel w a mem regs 0 posH
      have heeq := expr_eval_pos_irrel w e mem regs 0 posH
      simp only [exec2, exec, State2.toState, haeq, heeq]
      cases a.eval w ⟨mem, regs, posH⟩ <;> cases e.eval w ⟨mem, regs, posH⟩ <;>
        simp [State2.mk.injEq, State.mk.injEq]
      tauto
    | rand r =>
      simp only [exec2, exec, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq,
        State.mk.injEq]
      tauto
    | seq s t =>
      simp only [exec2, exec]
      constructor
      · intro h
        cases hs : exec2 w p isHash ωA ωH fuel true s ⟨mem, regs, posA, posH⟩ with
        | none => simp [hs] at h
        | some res₁ =>
          rcases res₁ with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
          obtain ⟨hs1, rfl⟩ := ih.mp hs
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
            exact ⟨by simp [hs1], rfl⟩
          | normal =>
            simp only [hs] at h
            cases ht : exec2 w p isHash ωA ωH fuel true t ⟨m₁, r₁, pA₁, pH₁⟩ with
            | none => simp [ht] at h
            | some res₂ =>
              rcases res₂ with ⟨o₂, ⟨m₂, r₂, pA₂, pH₂⟩, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨ht1, rfl⟩ := ih.mp ht
              exact ⟨by rw [hs1]; dsimp only; rw [ht1], rfl⟩
      · rintro ⟨h, rfl⟩
        cases hs : exec w p ωH fuel s ⟨mem, regs, posH⟩ with
        | none => simp [hs] at h
        | some res₁ =>
          rcases res₁ with ⟨o₁, ⟨m₁, r₁, pH₁⟩, c₁⟩
          have hs2 := (ih (posA := posA')).mpr ⟨hs, rfl⟩
          cases o₁ with
          | returned v =>
            simp only [hs, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
            simp [hs2]
          | normal =>
            simp only [hs] at h
            cases ht : exec w p ωH fuel t ⟨m₁, r₁, pH₁⟩ with
            | none => simp [ht] at h
            | some res₂ =>
              rcases res₂ with ⟨o₂, ⟨m₂, r₂, pH₂⟩, c₂⟩
              simp only [ht, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
              have ht2 := (ih (posA := posA')).mpr ⟨ht, rfl⟩
              rw [hs2]; dsimp only; rw [ht2]
    | cond e s t =>
      have heeq := expr_eval_pos_irrel w e mem regs 0 posH
      simp only [exec2, exec, State2.toState, heeq]
      cases e.eval w ⟨mem, regs, posH⟩ with
      | none => simp
      | some v =>
        constructor
        · intro h
          cases hb : exec2 w p isHash ωA ωH fuel true (if v = 0 then t else s) ⟨mem, regs, posA, posH⟩ with
          | none => simp [hb] at h
          | some res =>
            rcases res with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
            obtain ⟨hb1, rfl⟩ := ih.mp hb
            exact ⟨by simp [hb1], rfl⟩
        · rintro ⟨h, rfl⟩
          cases hb : exec w p ωH fuel (if v = 0 then t else s) ⟨mem, regs, posH⟩ with
          | none => simp [hb] at h
          | some res =>
            rcases res with ⟨o₁, ⟨m₁, r₁, pH₁⟩, c₁⟩
            simp only [hb, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
            obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
            have hb2 := (ih (posA := posA')).mpr ⟨hb, rfl⟩
            simp [hb2]
    | loop e body =>
      have heeq := expr_eval_pos_irrel w e mem regs 0 posH
      simp only [exec2, exec, State2.toState, heeq]
      cases e.eval w ⟨mem, regs, posH⟩ with
      | none => simp
      | some v =>
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq,
            State.mk.injEq]
          tauto
        · simp only [hv, ↓reduceIte]
          constructor
          · intro h
            cases hb : exec2 w p isHash ωA ωH fuel true body ⟨mem, regs, posA, posH⟩ with
            | none => simp [hb] at h
            | some res₁ =>
              rcases res₁ with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
              obtain ⟨hb1, rfl⟩ := ih.mp hb
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
                obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
                exact ⟨by simp [hb1], rfl⟩
              | normal =>
                simp only [hb] at h
                cases hlp : exec2 w p isHash ωA ωH fuel true (.loop e body) ⟨m₁, r₁, pA₁, pH₁⟩ with
                | none => simp [hlp] at h
                | some res₂ =>
                  rcases res₂ with ⟨o₂, ⟨m₂, r₂, pA₂, pH₂⟩, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
                  obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
                  obtain ⟨hlp1, rfl⟩ := ih.mp hlp
                  exact ⟨by rw [hb1]; dsimp only; rw [hlp1], rfl⟩
          · rintro ⟨h, rfl⟩
            cases hb : exec w p ωH fuel body ⟨mem, regs, posH⟩ with
            | none => simp [hb] at h
            | some res₁ =>
              rcases res₁ with ⟨o₁, ⟨m₁, r₁, pH₁⟩, c₁⟩
              have hb2 := (ih (posA := posA')).mpr ⟨hb, rfl⟩
              cases o₁ with
              | returned u =>
                simp only [hb, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
                obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
                simp [hb2]
              | normal =>
                simp only [hb] at h
                cases hlp : exec w p ωH fuel (.loop e body) ⟨m₁, r₁, pH₁⟩ with
                | none => simp [hlp] at h
                | some res₂ =>
                  rcases res₂ with ⟨o₂, ⟨m₂, r₂, pH₂⟩, c₂⟩
                  simp only [hlp, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
                  obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
                  have hlp2 := (ih (posA := posA')).mpr ⟨hlp, rfl⟩
                  rw [hb2]; dsimp only; rw [hlp2]
    | call r f args =>
      have hargseq := evalArgs_pos_irrel w args mem regs 0 posH
      simp only [exec2, exec, State2.toState, Bool.true_or, hargseq]
      cases evalArgs w ⟨mem, regs, posH⟩ args with
      | none => simp
      | some vs =>
        cases p.procs[f]? with
        | none => simp
        | some body =>
          constructor
          · intro h
            cases hbody : exec2 w p isHash ωA ωH fuel true body ⟨mem, fun i => vs.getD i 0, posA, posH⟩ with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, ⟨m₁, r₁, pA₁, pH₁⟩, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq, State2.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
              obtain ⟨hb1, rfl⟩ := ih.mp hbody
              exact ⟨by dsimp only; rw [hb1]; rfl, rfl⟩
          · rintro ⟨h, rfl⟩
            cases hbody : exec w p ωH fuel body ⟨mem, fun i => vs.getD i 0, posH⟩ with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, ⟨m₁, r₁, pH₁⟩, c₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq, State.mk.injEq] at h
              obtain ⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩ := h
              have hb2 := (ih (posA := posA')).mpr ⟨hbody, rfl⟩
              dsimp only; rw [hb2]; rfl
    | ret e =>
      have heeq := expr_eval_pos_irrel w e mem regs 0 posH
      simp only [exec2, exec, State2.toState, heeq]
      cases e.eval w ⟨mem, regs, posH⟩ with
      | none => simp
      | some v =>
        simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq, State.mk.injEq]
        tauto

/-- Sequential execution of a fixed dictionary operation sequence `ops` on the real dictionary
procedures of `p` using hash stream `ωH`, verifying that every operation:
1. returns the exact answer specified by the abstract model `M`,
2. only reads and writes private dictionary memory (`isPriv a = true`), and
3. accumulates total dictionary step count `cH`.

Because this relation is stated purely in terms of standard single-tape `Runs w p ωH`, a
dictionary implementation can prove it directly without knowing anything about `exec2`. -/
inductive ExecDictSeq {σ : Type} (w : ℕ) (p : Program) (isPriv : ℕ → Bool)
    (M : DictModel σ) (ωH : ℕ → Bool) :
    σ → List (ℕ × List ℕ) → (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop
  | nil (ds : σ) (mem : ℕ → ℕ) (pos : ℕ) :
      ExecDictSeq w p isPriv M ωH ds [] mem pos mem pos 0
  | cons {ds ds' : σ} {u f : ℕ} {vs : List ℕ} {rest : List (ℕ × List ℕ)}
      {mem mem₂ : ℕ → ℕ} {pos pos₂ c₁ c₂ : ℕ}
      {body : Stmt} {o : Outcome} {st₁ : State} :
      M ds f vs = some (u, ds') →
      p.procs[f]? = some body →
      Runs w p ωH body (startState vs mem pos) o st₁ c₁ →
      o.value = u →
      (∀ a, isPriv a = false → st₁.mem a = mem a) →
      (∀ mem', (∀ a, isPriv a = true → mem' a = mem a) →
        ∃ st₁', Runs w p ωH body (startState vs mem' pos) o st₁' c₁ ∧
          (∀ a, isPriv a = true → st₁'.mem a = st₁.mem a) ∧
          (∀ a, isPriv a = false → st₁'.mem a = mem' a) ∧
          st₁'.pos = st₁.pos) →
      ExecDictSeq w p isPriv M ωH ds' rest st₁.mem st₁.pos mem₂ pos₂ c₂ →
      ExecDictSeq w p isPriv M ωH ds ((f, vs) :: rest) mem pos mem₂ pos₂ (c₁ + c₂)

theorem ExecDictSeq.runSeq {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {ωH : ℕ → Bool} {ds : σ} {ops : List (ℕ × List ℕ)}
    {mem mem₂ : ℕ → ℕ} {pos pos₂ c : ℕ}
    (h : ExecDictSeq w p isPriv M ωH ds ops mem pos mem₂ pos₂ c) :
    ∃ ds', M.runSeq ds ops = some ds' := by
  induction h with
  | nil ds => exact ⟨ds, rfl⟩
  | cons hM _ _ _ _ _ _ ih =>
    simp only [DictModel.runSeq, hM]
    exact ih

theorem ExecDictSeq.split_append {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {ωH : ℕ → Bool} :
    ∀ {ops₁ ops₂ : List (ℕ × List ℕ)} {ds : σ} {mem mem₂ : ℕ → ℕ} {pos pos₂ c : ℕ},
      ExecDictSeq w p isPriv M ωH ds (ops₁ ++ ops₂) mem pos mem₂ pos₂ c →
      ∃ ds₁ mem₁ pos₁ c₁ c₂,
        M.runSeq ds ops₁ = some ds₁ ∧
        ExecDictSeq w p isPriv M ωH ds ops₁ mem pos mem₁ pos₁ c₁ ∧
        ExecDictSeq w p isPriv M ωH ds₁ ops₂ mem₁ pos₁ mem₂ pos₂ c₂ ∧
        c = c₁ + c₂ := by
  intro ops₁
  induction ops₁ with
  | nil =>
    intro ops₂ ds mem mem₂ pos pos₂ c h
    exact ⟨ds, mem, pos, 0, c, rfl, .nil ds mem pos, h, (Nat.zero_add c).symm⟩
  | cons op rest ih =>
    intro ops₂ ds mem mem₂ pos pos₂ c h
    cases h with
    | cons hM hproc hrun hval hpres hframe hrest =>
      obtain ⟨ds₁, mem₁, pos₁, c₁', c₂', hseq, h1, h2, hc⟩ := ih hrest
      exact ⟨ds₁, mem₁, pos₁, _ + c₁', c₂', by simp [DictModel.runSeq, hM, hseq],
        .cons hM hproc hrun hval hpres hframe h1, h2, by omega⟩

private theorem execOracle_runSeq {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ωA : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st st' : State} {ds ds' : σ} {o c ops},
      execOracle w p isHash isPriv M ωA fuel s st ds = some (o, st', ds', c, ops) →
      M.runSeq ds ops = some ds' := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execOracle] at h
  | succ fuel ih =>
    intro s st st' ds ds' o c ops h
    cases s with
    | nop =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl
    | assign r e =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl
    | store a e =>
      simp only [execOracle] at h
      cases ha : evalOut w isPriv st a with
      | none => simp [ha] at h
      | some x =>
        cases he : evalOut w isPriv st e with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : isPriv x <;> simp [hp] at h
          obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl
    | rand r =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl
    | seq s t =>
      simp only [execOracle] at h
      cases hs : execOracle w p isHash isPriv M ωA fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ih hs
        | normal =>
          simp only [hs] at h
          cases ht : execOracle w p isHash isPriv M ωA fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl, -, rfl⟩ := h
            rw [DictModel.runSeq_append, ih hs]; exact ih ht
    | cond e s t =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execOracle w p isHash isPriv M ωA fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ih hb
    | loop e body =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl
        · simp only [hv, ↓reduceIte] at h
          cases hb : execOracle w p isHash isPriv M ωA fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ih hb
            | normal =>
              simp only [hb] at h
              cases hlp : execOracle w p isHash isPriv M ωA fuel (.loop e body) st₁ ds₁ with
              | none => simp [hlp] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
                simp only [hlp, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨-, -, rfl, -, rfl⟩ := h
                rw [DictModel.runSeq_append, ih hb]; exact ih hlp
    | call r f args =>
      simp only [execOracle] at h
      cases hargs : evalArgsOut w isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          simp only [hh, ↓reduceIte] at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, -, rfl, -, rfl⟩ := h
            simp [DictModel.runSeq, hm]
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at h
          cases hf : p.procs[f]? with
          | none => simp [hf] at h
          | some body =>
            simp only [hf] at h
            cases hbody : execOracle w p isHash isPriv M ωA fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hbody] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨-, -, rfl, -, rfl⟩ := h; exact ih hbody
    | ret e =>
      simp only [execOracle] at h
      cases he : evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, -, rfl, -, rfl⟩ := h; rfl

theorem exec2_mono {w : ℕ} {p : Program} {isHash : ℕ → Bool} {ωA ωH : ℕ → Bool}
    {fuel₁ fuel₂ : ℕ} (hle : fuel₁ ≤ fuel₂) {inHash : Bool} {s : Stmt}
    {st st' : State2} {o : Outcome} {c : ℕ}
    (h : exec2 w p isHash ωA ωH fuel₁ inHash s st = some (o, st', c)) :
    exec2 w p isHash ωA ωH fuel₂ inHash s st = some (o, st', c) := by
  rcases st with ⟨m, r, pA, pH⟩
  rcases st' with ⟨m', r', pA', pH'⟩
  obtain ⟨τ, hτ, hcyl, hpA, hpH⟩ := exec2_iff_execT.mp h
  exact exec2_iff_execT.mpr ⟨τ, execT_mono hle hτ, hcyl, hpA, hpH⟩

/-- **Oracle-to-two-stream simulation theorem**:
if `execOracle` produces `(o, stA', ds', cA, ops)` on `ωA`, and `ExecDictSeq` executes the exact
operation list `ops` on `ωH` with total dictionary cost `cH`, then `exec2` on `(ωA, ωH)`
produces the exact same outcome, registers, and non-private memory in total cost `cA + cH`. -/
theorem execOracle_sim_exec2 {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ωA ωH : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {stA stA' : State} {ds ds' : σ} {o : Outcome}
      {cA : ℕ} {ops : List (ℕ × List ℕ)} {mem memH memH' : ℕ → ℕ} {posH posH' cH : ℕ},
      execOracle w p isHash isPriv M ωA fuel s stA ds = some (o, stA', ds', cA, ops) →
      ExecDictSeq w p isPriv M ωH ds ops memH posH memH' posH' cH →
      (∀ a, isPriv a = false → mem a = stA.mem a) →
      (∀ a, isPriv a = true → mem a = memH a) →
      ∃ fuel₂ mem',
        exec2 w p isHash ωA ωH fuel₂ false s ⟨mem, stA.regs, stA.pos, posH⟩ =
          some (o, ⟨mem', stA'.regs, stA'.pos, posH'⟩, cA + cH) ∧
        (∀ a, isPriv a = false → mem' a = stA'.mem a) ∧
        (∀ a, isPriv a = true → mem' a = memH' a) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ h; simp [execOracle] at h
  | succ fuel ih =>
    intro s stA stA' ds ds' o cA ops mem memH memH' posH posH' cH hO hD hOut hIn
    cases s with
    | nop =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at hO
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
      cases hD
      exact ⟨1, mem, rfl, hOut, hIn⟩
    | assign r e =>
      simp only [execOracle] at hO
      cases he : evalOut w isPriv stA e with
      | none => simp [he] at hO
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hO
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
        cases hD
        have he' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) he
        exact ⟨1, mem, by simp [exec2, State2.toState, he'], hOut, hIn⟩
    | store a e =>
      simp only [execOracle] at hO
      cases ha : evalOut w isPriv stA a with
      | none => simp [ha] at hO
      | some x =>
        cases he : evalOut w isPriv stA e with
        | none => simp [ha, he] at hO
        | some v =>
          simp only [ha, he] at hO
          cases hpx : isPriv x with
          | true => simp [hpx] at hO
          | false =>
            simp only [hpx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hO
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
            cases hD
            have ha' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) ha
            have he' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) he
            refine ⟨1, Function.update mem x v, by simp [exec2, State2.toState, ha', he'], ?_, ?_⟩
            · intro addr haddr
              by_cases hax : addr = x
              · subst hax; simp
              · simp [hax, hOut addr haddr]
            · intro addr haddr
              have hne : addr ≠ x := by intro heq; subst heq; rw [hpx] at haddr; cases haddr
              simp [hne, hIn addr haddr]
    | rand r =>
      simp only [execOracle, Option.some.injEq, Prod.mk.injEq] at hO
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
      cases hD
      exact ⟨1, mem, by simp [exec2], hOut, hIn⟩
    | seq s t =>
      simp only [execOracle] at hO
      cases hs : execOracle w p isHash isPriv M ωA fuel s stA ds with
      | none => simp [hs] at hO
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at hO
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
          obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hs hD hOut hIn
          refine ⟨f₁ + 1, mem₁, ?_, hOut₁, hIn₁⟩
          simp only [exec2, hex₁, Option.some.injEq, Prod.mk.injEq, true_and]
          omega
        | normal =>
          simp only [hs] at hO
          cases ht : execOracle w p isHash isPriv M ωA fuel t st₁ ds₁ with
          | none => simp [ht] at hO
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at hO
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
            obtain ⟨dsD, memH₁, posH₁, cH₁, cH₂, hseqD, hD₁, hD₂, rfl⟩ := hD.split_append
            have hds_eq : dsD = ds₁ := Option.some.inj (hseqD.symm.trans (execOracle_runSeq hs))
            subst hds_eq
            obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hs hD₁ hOut hIn
            obtain ⟨f₂, mem₂, hex₂, hOut₂, hIn₂⟩ := ih ht hD₂ hOut₁ hIn₁
            let f := max f₁ f₂
            refine ⟨f + 1, mem₂, ?_, hOut₂, hIn₂⟩
            simp only [exec2]
            rw [exec2_mono (le_max_left f₁ f₂) hex₁]; dsimp only
            rw [exec2_mono (le_max_right f₁ f₂) hex₂]
            simp only [Option.some.injEq, Prod.mk.injEq, true_and]
            omega
    | cond e s t =>
      simp only [execOracle] at hO
      cases he : evalOut w isPriv stA e with
      | none => simp [he] at hO
      | some v =>
        simp only [he] at hO
        cases hb : execOracle w p isHash isPriv M ωA fuel (if v = 0 then t else s) stA ds with
        | none => simp [hb] at hO
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at hO
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
          have he' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) he
          obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hb hD hOut hIn
          refine ⟨f₁ + 1, mem₁, ?_, hOut₁, hIn₁⟩
          simp only [exec2, State2.toState, he', hex₁, Option.some.injEq, Prod.mk.injEq, true_and]
          omega
    | loop e body =>
      simp only [execOracle] at hO
      cases he : evalOut w isPriv stA e with
      | none => simp [he] at hO
      | some v =>
        simp only [he] at hO
        have he' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) he
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hO
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
          cases hD
          exact ⟨1, mem, by simp [exec2, State2.toState, he', hv], hOut, hIn⟩
        · simp only [hv, ↓reduceIte] at hO
          cases hb : execOracle w p isHash isPriv M ωA fuel body stA ds with
          | none => simp [hb] at hO
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at hO
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
              obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hb hD hOut hIn
              refine ⟨f₁ + 1, mem₁, ?_, hOut₁, hIn₁⟩
              simp only [exec2, State2.toState, he', hv, ↓reduceIte, hex₁, Option.some.injEq,
                Prod.mk.injEq, true_and]
              omega
            | normal =>
              simp only [hb] at hO
              cases hlp : execOracle w p isHash isPriv M ωA fuel (.loop e body) st₁ ds₁ with
              | none => simp [hlp] at hO
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂, ops₂⟩
                simp only [hlp, Option.some.injEq, Prod.mk.injEq] at hO
                obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
                obtain ⟨dsD, memH₁, posH₁, cH₁, cH₂, hseqD, hD₁, hD₂, rfl⟩ := hD.split_append
                have hds_eq : dsD = ds₁ := Option.some.inj (hseqD.symm.trans (execOracle_runSeq hb))
                subst hds_eq
                obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hb hD₁ hOut hIn
                obtain ⟨f₂, mem₂, hex₂, hOut₂, hIn₂⟩ := ih hlp hD₂ hOut₁ hIn₁
                let f := max f₁ f₂
                refine ⟨f + 1, mem₂, ?_, hOut₂, hIn₂⟩
                simp only [exec2, State2.toState, he', hv, ↓reduceIte]
                rw [exec2_mono (le_max_left f₁ f₂) hex₁]; dsimp only
                rw [exec2_mono (le_max_right f₁ f₂) hex₂]
                simp only [Option.some.injEq, Prod.mk.injEq, true_and]
                omega
    | call r f args =>
      simp only [execOracle] at hO
      cases hargs : evalArgsOut w isPriv stA args with
      | none => simp [hargs] at hO
      | some vs =>
        simp only [hargs] at hO
        have hargs' := evalArgsOut_eq_evalArgs (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) hargs
        cases hh : isHash f with
        | true =>
          simp only [hh, ↓reduceIte] at hO
          cases hm : M ds f vs with
          | none => simp [hm] at hO
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.some.injEq, Prod.mk.injEq] at hO
            obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
            cases hD with
            | cons hM hproc hrun hval hpres hframe hrest =>
              cases hrest
              rw [hm] at hM; injection hM with hM'
              obtain ⟨rfl, -⟩ := Prod.mk.inj hM'
              obtain ⟨st₁', hrun', hIn', hOut', hpos'⟩ := hframe mem hIn
              obtain ⟨fB, hfB⟩ := hrun'
              have hex2 := (exec2_true_iff_exec (isHash := isHash) (ωA := ωA) (posA := stA.pos)).mpr
                ⟨hfB, rfl⟩
              refine ⟨fB + 1, st₁'.mem, ?_, ?_, ?_⟩
              · simp only [exec2, State2.toState, hargs', hproc, Bool.false_or, hh]
                rw [hex2]
                simp only [Option.some.injEq, Prod.mk.injEq, State2.mk.injEq, hpos', true_and,
                  and_true]
                exact ⟨congrArg (Function.update stA.regs r) hval, by omega⟩
              · intro a ha; rw [hOut' a ha, hOut a ha]
              · intro a ha; rw [hIn' a ha]
        | false =>
          simp only [hh, Bool.false_eq_true, ↓reduceIte] at hO
          cases hf : p.procs[f]? with
          | none => simp [hf] at hO
          | some body =>
            simp only [hf] at hO
            cases hbody : execOracle w p isHash isPriv M ωA fuel body
                { stA with regs := fun i => vs.getD i 0 } ds with
            | none => simp only [hbody] at hO; cases hO
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁, ops₁⟩
              simp only [hbody, Option.some.injEq, Prod.mk.injEq] at hO
              obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
              obtain ⟨f₁, mem₁, hex₁, hOut₁, hIn₁⟩ := ih hbody hD hOut hIn
              refine ⟨f₁ + 1, mem₁, ?_, hOut₁, hIn₁⟩
              dsimp only at hex₁
              simp only [exec2, State2.toState, hargs', hf, Bool.false_or, hh]
              rw [hex₁]; dsimp only
              simp only [Option.some.injEq, Prod.mk.injEq, true_and]
              exact ⟨rfl, by omega⟩
    | ret e =>
      simp only [execOracle] at hO
      cases he : evalOut w isPriv stA e with
      | none => simp [he] at hO
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at hO
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hO
        cases hD
        have he' := evalOut_eq_eval (mem₂ := mem) (p₂ := 0) (fun a ha => (hOut a ha).symm) he
        exact ⟨1, mem, by simp [exec2, State2.toState, he'], hOut, hIn⟩

/-! ### Main conditioning theorem `HashCond.combine` -/

namespace HashCond

/-- **Main hashmap-conditioning theorem (supporting mid-run dictionary restarts)**:
combines an algorithm proof in the abstract dictionary oracle model (`RunsOracle`) with a
fixed-sequence probabilistic bound (`ExecDictSeq`) on the real dictionary implementation to obtain
a single-tape `RunsTo` probability bound on the real WordRAM machine. -/
theorem combine {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ds₀ : σ} {input : List ℕ}
    {Good : List ℕ → Prop} {ValidOps : List (ℕ × List ℕ) → Prop}
    {T_A T_H : ℕ} {δ_alg δ_dict : ENNReal}
    (hA : coins {ωA | ¬ ∃ out costA ops,
        RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops ∧
          Good out ∧ costA ≤ T_A ∧ ValidOps ops} ≤ δ_alg)
    (hDict : ∀ ops, ValidOps ops →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (δ_alg + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good out ∧ cost ≤ T_A + T_H} := by
  rw [coins_runsTo_eq_prod_runsTo2 w p isHash input (fun out cost => Good out ∧ cost ≤ T_A + T_H)]
  let A : Set (ℕ → Bool) :=
    {ωA | ∃ out costA ops, RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops ∧
      Good out ∧ costA ≤ T_A ∧ ValidOps ops}
  let B : Set ((ℕ → Bool) × (ℕ → Bool)) :=
    {pω | ∃ out cost, RunsTo2 w p isHash input pω.1 pω.2 out cost ∧ Good out ∧ cost ≤ T_A + T_H}
  have hmA : MeasurableSet A :=
    measurableSet_runsOracle w p isHash isPriv M ds₀ input
      (fun out costA ops => Good out ∧ costA ≤ T_A ∧ ValidOps ops)
  have hmB : MeasurableSet B :=
    measurableSet_runsTo2 w p isHash input (fun out cost => Good out ∧ cost ≤ T_A + T_H)
  refine one_sub_le_prod_of_fiber hmA hmB hA ?_
  intro ωA ⟨out, costA, ops, ⟨fuel, hrunO⟩, hGood, hcA, hValid⟩
  refine le_trans (measure_mono ?_) (hDict ops hValid)
  intro ωH hnotB ⟨memH', posH', cH, hD, hcH⟩
  apply hnotB
  unfold runOracle at hrunO
  cases hex : execOracle w p isHash isPriv M ωA fuel (.call 0 0 [.const input.length])
      { mem := initMem input, regs := fun _ => 0, pos := 0 } ds₀ with
  | none => simp [hex] at hrunO
  | some res =>
    rcases res with ⟨o, stA', ds', cA', ops'⟩
    simp only [hex] at hrunO
    split_ifs at hrunO with hall
    simp only [Option.some.injEq, Prod.mk.injEq] at hrunO
    obtain ⟨rfl, rfl, rfl⟩ := hrunO
    obtain ⟨f₂, mem', hex₂, hOut', -⟩ :=
      execOracle_sim_exec2 hex hD (fun _ _ => rfl) (fun _ _ => rfl)
    have hout_eq : (List.range (stA'.regs 0)).map mem' = (List.range (stA'.regs 0)).map stA'.mem := by
      refine List.map_congr_left fun i hi => hOut' i ?_
      have := (List.all_eq_true.mp hall) i hi
      simpa using this
    refine ⟨(List.range (stA'.regs 0)).map stA'.mem, cA' + cH, ⟨f₂, ?_⟩, hGood, by omega⟩
    unfold run2
    dsimp only at hex₂ ⊢
    rw [hex₂]
    dsimp only
    rw [hout_eq]

/-- **Prefix-seed conditioning** (lightweight special case of hashmap conditioning):
if a program first reads a `q`-bit hash seed `b : Fin q → Bool`, and for every seed `b ∈ GoodSeed`
(where `coins {ω | prefix q ω ∉ GoodSeed} ≤ δ_seed`) the remaining run on bits `≥ q` succeeds
except with probability `≤ δ_run`, then the full run succeeds except with probability
`≤ δ_seed + δ_run`. -/
theorem prefix_combine (q : ℕ) {GoodSeed : Set (Fin q → Bool)} {E : Set (ℕ → Bool)}
    (hmE : MeasurableSet E) {δ_seed δ_run : ENNReal}
    (hseed : coins {ω | (fun i : Fin q => ω i.1) ∉ GoodSeed} ≤ δ_seed)
    (hrun : ∀ b ∈ GoodSeed,
      coins {ω_tail | (fun i => if h : i < q then b ⟨i, h⟩ else ω_tail (i - q)) ∉ E} ≤ δ_run) :
    coins Eᶜ ≤ δ_seed + δ_run := by
  let P : (Fin q → Bool) → (ℕ → Bool) → Prop :=
    fun b ω_tail => (fun i => if h : i < q then b ⟨i, h⟩ else ω_tail (i - q)) ∈ Eᶜ
  have hmP : ∀ b, MeasurableSet {ω_tail | P b ω_tail} := fun b => by
    have hm_splice : Measurable (fun (ω_tail : ℕ → Bool) (i : ℕ) =>
        if h : i < q then b ⟨i, h⟩ else ω_tail (i - q)) := by
      rw [measurable_pi_iff]
      intro i
      by_cases hi : i < q
      · simp [hi]
      · simpa [hi] using measurable_pi_apply (i - q)
    exact hmE.compl.preimage hm_splice
  have hEc : Eᶜ = {ω | P (fun i : Fin q => ω i.1) (fun i => ω (q + i))} := by
    ext ω
    have hfun : (fun i => if h : i < q then ω i else ω (q + (i - q))) = ω := by
      funext i; by_cases hi : i < q
      · simp [hi]
      · simp [hi, Nat.add_sub_cancel' (not_lt.mp hi)]
    show ω ∈ Eᶜ ↔ (fun i => if h : i < q then ω i else ω (q + (i - q))) ∈ Eᶜ
    rw [hfun]
  rw [hEc, coins_split_prefix_sum q P hmP]
  classical
  let G : Finset (Fin q → Bool) := Finset.univ.filter (· ∈ GoodSeed)
  have hsplit : ∑ b : Fin q → Bool, (2⁻¹ : ENNReal) ^ q * coins {ω_tail | P b ω_tail} =
      (∑ b ∈ G, (2⁻¹ : ENNReal) ^ q * coins {ω_tail | P b ω_tail}) +
      (∑ b ∈ Gᶜ, (2⁻¹ : ENNReal) ^ q * coins {ω_tail | P b ω_tail}) :=
    (Finset.sum_add_sum_compl G _).symm
  rw [Finset.mul_sum, hsplit]
  have hG : (∑ b ∈ G, (2⁻¹ : ENNReal) ^ q * coins {ω_tail | P b ω_tail}) ≤ δ_run := by
    calc _ ≤ ∑ b ∈ G, (2⁻¹ : ENNReal) ^ q * δ_run :=
          Finset.sum_le_sum fun b hb =>
            mul_le_mul_right (hrun b (Finset.mem_filter.mp hb).2) _
      _ = (G.card : ENNReal) * ((2⁻¹ : ENNReal) ^ q * δ_run) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 ^ q : ENNReal) * ((2 ^ q : ENNReal)⁻¹ * δ_run) := by
          rw [ENNReal.inv_pow]
          gcongr
          have hle : G.card ≤ Fintype.card (Fin q → Bool) := Finset.card_le_univ G
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hle
          exact_mod_cast hle
      _ = δ_run := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  have hGc : (∑ b ∈ Gᶜ, (2⁻¹ : ENNReal) ^ q * coins {ω_tail | P b ω_tail}) ≤ δ_seed := by
    calc _ ≤ ∑ b ∈ Gᶜ, (2⁻¹ : ENNReal) ^ q * 1 :=
          Finset.sum_le_sum fun _ _ => mul_le_mul_right prob_le_one _
      _ = ∑ b ∈ Gᶜ, coins {ω | ∀ i : Fin q, ω i.1 = b i} := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_one]
          exact (coins_prefix_cylinder q b).symm
      _ = coins (⋃ b ∈ Gᶜ, {ω | ∀ i : Fin q, ω i.1 = b i}) := by
          rw [measure_biUnion_finset]
          · intro b₁ _ b₂ _ hne
            rw [Function.onFun, Set.disjoint_left]
            intro ω h1 h2; apply hne; funext i; exact (h1 i).symm.trans (h2 i)
          · intro b _
            refine measurableSet_of_dependsOn_finite (Set.finite_lt_nat q) fun ω₁ ω₂ h => ?_
            show (∀ i : Fin q, ω₁ i.1 = b i) = (∀ i : Fin q, ω₂ i.1 = b i)
            exact propext ⟨fun H i => (h i.1 i.2).symm.trans (H i),
              fun H i => (h i.1 i.2).trans (H i)⟩
      _ = coins {ω | (fun i : Fin q => ω i.1) ∉ GoodSeed} := by
          congr 1; ext ω
          simp only [Set.mem_iUnion, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, Set.mem_ofPred_eq, G]
          exact ⟨fun ⟨b, hb, heq⟩ => by
                   have hfun : (fun i : Fin q => ω i.1) = b := funext heq
                   rwa [hfun],
                 fun hnot => ⟨fun i => ω i.1, hnot, fun _ => rfl⟩⟩
      _ ≤ δ_seed := hseed
  calc _ ≤ δ_run + δ_seed := add_le_add hG hGc
    _ = δ_seed + δ_run := add_comm _ _

end HashCond

end Vizing
