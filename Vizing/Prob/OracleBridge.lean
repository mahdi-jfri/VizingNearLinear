module

public import Vizing.Prob.DictFrame
public import Vizing.Prob.HashCond
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.OracleProbSpec

/-!
# Bridge from WordRAM's `RunsToO` / `OMeetsP` to `HashCond.combine` and private-region helpers

This file connects WordRAM's oracle operational semantics (`WordRAM/Oracle.lean`,
`WordRAM/Sep/OracleProbSpec.lean`) to `Vizing/Prob/HashCond.lean`:

* `execO_ofModel_withLog_to_execOracle` / `runsToO_ofModel_withLog_to_runsOracle`:
  every terminating run under `(Oracle.ofModel isHash isPriv M).withLog` is a `RunsOracle` run
  with the same output, cost, and operation log `ops`.
* `HashCond.combine_runsToO`: `HashCond.combine` taking its algorithm hypothesis `hA` in `RunsToO`.
* `HashCond.combine_omeetsP_entry`: entry-level `HashCond.combine` taking an `OMeetsP` proof on
  procedure `0` under `(Oracle.ofModel isHash isPriv M).withLog` (using `runsToO_of_omeetsP_entry`).
* Private-region glue for procedures proved for every private region `Oracle.priv isPriv`
  (`OMeets.of_priv`, `OMeetsP.of_priv`, `OMeets.to_meets_of_priv`, `OMeetsP.to_meetsP_of_priv`),
  plus memory-free transfer (`Expr.NoMem`, `Stmt.NoMem`, `Program.NoMemReachable`,
  `runsO_iff_runs_of_noMem`, `Meets.toOracle_priv_of_noMem`, `MeetsP.toOracle_priv_of_noMem`)
  for pure register/random routines such as `nextPow2Mask` and `randBelowMask`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Bridge from `(Oracle.ofModel isHash isPriv M).withLog` to `RunsOracle` -/

private theorem evalOut_eq_vizing_evalOut (w : ℕ) (isPriv : ℕ → Bool) (st : State) (e : Expr) :
    e.evalOut w isPriv st = Vizing.evalOut w isPriv st e := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih => simp only [Expr.evalOut, Vizing.evalOut, ih]; rfl
  | bin op a b iha ihb => simp only [Expr.evalOut, Vizing.evalOut, iha, ihb]; rfl

private theorem evalArgsOut_eq_vizing_evalArgsOut (w : ℕ) (isPriv : ℕ → Bool) (st : State)
    (args : List Expr) :
    WordRAM.evalArgsOut w isPriv st args = Vizing.evalArgsOut w isPriv st args := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [WordRAM.evalArgsOut, Vizing.evalArgsOut, evalOut_eq_vizing_evalOut, ih]; rfl

/-- Any terminating `execO` run under `(Oracle.ofModel isHash isPriv M).withLog` induces a
terminating `execOracle` run with the exact same outcome, state, oracle state, cost, and appended
operation log `ops`. -/
theorem execO_ofModel_withLog_to_execOracle {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ωA : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {log₀ : List (ℕ × List ℕ)}
      {o : Outcome} {st' : State} {ds' : σ} {log' : List (ℕ × List ℕ)} {c : ℕ},
      execO (Oracle.ofModel isHash isPriv M).withLog w p ωA fuel s st (ds, log₀) =
        some (o, st', (ds', log'), c) →
      ∃ ops, log' = log₀ ++ ops ∧
        execOracle w p isHash isPriv M ωA fuel s st ds = some (o, st', ds', c, ops) := by
  let O := (Oracle.ofModel isHash isPriv M).withLog
  have hO_priv : O.isPriv = isPriv := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds log₀ o st' ds' log' c h
    change execO O w p ωA (fuel + 1) s st (ds, log₀) = some (o, st', (ds', log'), c) at h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨[], (List.append_nil _).symm, rfl⟩
    | assign r e =>
      simp only [execO, hO_priv, evalOut_eq_vizing_evalOut] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨[], (List.append_nil _).symm, by simp [execOracle, he]⟩
    | store a e =>
      simp only [execO, hO_priv, evalOut_eq_vizing_evalOut] at h
      cases ha : Vizing.evalOut w isPriv st a with
      | none => simp [ha] at h
      | some x =>
        cases he : Vizing.evalOut w isPriv st e with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨[], (List.append_nil _).symm, by simp [execOracle, ha, he, hp]⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨[], (List.append_nil _).symm, rfl⟩
    | seq s t =>
      simp only [execO] at h
      cases hs : execO O w p ωA fuel s st (ds, log₀) with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
        obtain ⟨ops₁, rfl, hs'⟩ := ih hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨ops₁, rfl, by simp [execOracle, hs']⟩
        | normal =>
          simp only [hs] at h
          cases ht : execO O w p ωA fuel t st₁ (ds₁, log₀ ++ ops₁) with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
            obtain ⟨ops₂, rfl, ht'⟩ := ih ht
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨ops₁ ++ ops₂, List.append_assoc _ _ _, by simp [execOracle, hs', ht']⟩
    | cond e s t =>
      simp only [execO, hO_priv, evalOut_eq_vizing_evalOut] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ωA fuel (if v = 0 then t else s) st (ds, log₀) with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
          obtain ⟨ops, rfl, hb'⟩ := ih hb
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨ops, rfl, by simp [execOracle, he, hb']⟩
    | loop e body =>
      simp only [execO, hO_priv, evalOut_eq_vizing_evalOut] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨[], (List.append_nil _).symm, by simp [execOracle, he, hv]⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ωA fuel body st (ds, log₀) with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
            obtain ⟨ops₁, rfl, hb'⟩ := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨ops₁, rfl, by simp [execOracle, he, hv, hb']⟩
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ωA fuel (.loop e body) st₁ (ds₁, log₀ ++ ops₁) with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
                obtain ⟨ops₂, rfl, hl'⟩ := ih hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
                exact ⟨ops₁ ++ ops₂, List.append_assoc _ _ _,
                  by simp [execOracle, he, hv, hb', hl']⟩
    | call r f args =>
      simp only [execO, hO_priv, evalArgsOut_eq_vizing_evalArgsOut] at h
      cases hargs : Vizing.evalArgsOut w isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          have hOc : O.call f = some fun (ds, log) vs =>
              (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
            simp [O, Oracle.withLog, Oracle.ofModel, hh]
          rw [hOc] at h; dsimp only at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.map_some] at h
            split_ifs at h with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨[(f, vs)], rfl, by simp [execOracle, hargs, hh, hm]⟩
        | false =>
          have hOc : O.call f = none := by simp [O, Oracle.withLog, Oracle.ofModel, hh]
          rw [hOc] at h; dsimp only at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO O w p ωA fuel body { st with regs := fun i => vs.getD i 0 } (ds, log₀) with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
              obtain ⟨ops, rfl, hb'⟩ := ih hb
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
              refine ⟨ops, rfl, ?_⟩
              simp only [execOracle, hargs, hh, Bool.false_eq_true, ↓reduceIte, hproc,
                hb', Option.some.injEq, Prod.mk.injEq, true_and, and_true]
              cases o₁ <;> rfl
    | ret e =>
      simp only [execO, hO_priv, evalOut_eq_vizing_evalOut] at h
      cases he : Vizing.evalOut w isPriv st e with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨[], (List.append_nil _).symm, by simp [execOracle, he]⟩

/-- Whole-program bridge: any `RunsToO` run under `(Oracle.ofModel isHash isPriv M).withLog`
starting with an empty log `[]` is a `RunsOracle` run with the exact same output, cost, and
logged operation sequence `ops`. -/
theorem runsToO_ofModel_withLog_to_runsOracle {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ds₀ : σ} {input : List ℕ}
    {ωA : ℕ → Bool} {out : List ℕ} {ds' : σ} {ops : List (ℕ × List ℕ)} {costA : ℕ}
    (h : RunsToO (Oracle.ofModel isHash isPriv M).withLog w p (ds₀, []) input ωA out (ds', ops) costA) :
    RunsOracle w p isHash isPriv M ds₀ input ωA out costA ops := by
  obtain ⟨fuel, hrun⟩ := h
  unfold runO at hrun
  cases hex : execO (Oracle.ofModel isHash isPriv M).withLog w p ωA fuel
      (.call 0 0 [.const input.length]) { mem := initMem input, regs := fun _ => 0, pos := 0 } (ds₀, []) with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, st, ⟨ds₁, log₁⟩, c⟩
    rw [hex] at hrun
    dsimp only [Oracle.withLog, Oracle.ofModel] at hrun
    cases hall : (List.range (st.regs 0)).all (fun i => !isPriv i) with
    | false => simp [hall] at hrun
    | true =>
      simp only [hall, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hrun
      obtain ⟨ops', hlog, hex'⟩ := execO_ofModel_withLog_to_execOracle hex
      rw [List.nil_append] at hlog
      subst hlog
      refine ⟨fuel, ?_⟩
      unfold runOracle
      rw [hex']
      dsimp only
      simp [hall]

/-- Every oracle call logged by `O.withLog` costs at least `1` step, so the number of appended
log entries is bounded by the execution step count `c`. -/
theorem execO_withLog_ops_length_le {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {log₀ : List (ℕ × List ℕ)}
      {o : Outcome} {st' : State} {ds' : σ} {log' : List (ℕ × List ℕ)} {c : ℕ},
      execO O.withLog w p ω fuel s st (ds, log₀) = some (o, st', (ds', log'), c) →
      log'.length ≤ log₀.length + c := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds log₀ o st' ds' log' c h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w O.withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w O.withLog.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w O.withLog.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          split_ifs at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | seq s₁ s₂ =>
      simp only [execO] at h
      cases h1 : execO O.withLog w p ω fuel s₁ st (ds, log₀) with
      | none => simp [h1] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
        have hl1 := ih h1
        cases o₁ with
        | returned u =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
        | normal =>
          simp only [h1] at h
          cases h2 : execO O.withLog w p ω fuel s₂ st₁ (ds₁, log₁) with
          | none => simp [h2] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
            have hl2 := ih h2
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | cond e s₁ s₂ =>
      simp only [execO] at h
      cases he : e.evalOut w O.withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O.withLog w p ω fuel (if v = 0 then s₂ else s₁) st (ds, log₀) with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
          have hl1 := ih hb
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        split_ifs at h with hv
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
        · cases hb : execO O.withLog w p ω fuel body st (ds, log₀) with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
            have hl1 := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
            | normal =>
              simp only [hb] at h
              cases hl : execO O.withLog w p ω fuel (.loop e body) st₁ (ds₁, log₁) with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
                have hl2 := ih hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | call r f args =>
      simp only [execO] at h
      cases hargs : WordRAM.evalArgsOut w O.withLog.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hOc : O.call f with
        | some fn =>
          have hlogc : O.withLog.call f = some fun (ds, log) vs =>
              (fn ds vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
            simp [Oracle.withLog, hOc]
          rw [hlogc] at h; dsimp only at h
          cases hfn : fn ds vs with
          | none => simp [hfn] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hfn, Option.map_some] at h
            split_ifs at h with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            simp only [List.length_append, List.length_singleton]; omega
        | none =>
          have hlogc : O.withLog.call f = none := by simp [Oracle.withLog, hOc]
          rw [hlogc] at h; dsimp only at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO O.withLog w p ω fuel body
                { st with regs := fun i => vs.getD i 0 } (ds, log₀) with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
              have hl1 := ih hb
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w O.withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h; omega

/-- Whole-program corollary: any `RunsToO` run under `O.withLog` issues at most `cost` oracle
calls (`ops.length ≤ cost`). -/
theorem runsToO_withLog_ops_length_le {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ds₀ : σ} {input : List ℕ} {ω : ℕ → Bool} {out : List ℕ} {ds' : σ}
    {ops : List (ℕ × List ℕ)} {cost : ℕ}
    (h : RunsToO O.withLog w p (ds₀, []) input ω out (ds', ops) cost) :
    ops.length ≤ cost := by
  obtain ⟨fuel, hrun⟩ := h
  unfold runO at hrun
  cases hex : execO O.withLog w p ω fuel
      (.call 0 0 [.const input.length]) { mem := initMem input, regs := fun _ => 0, pos := 0 } (ds₀, []) with
  | none => rw [hex] at hrun; cases hrun
  | some res =>
    rcases res with ⟨o, st, ⟨ds₁, log₁⟩, c⟩
    rw [hex] at hrun
    dsimp only at hrun
    split_ifs at hrun
    simp only [Option.some.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, ⟨rfl, rfl⟩, rfl⟩ := hrun
    have hle := execO_withLog_ops_length_le hex
    simpa using hle

namespace HashCond

/-- **`HashCond.combine` with `RunsToO` algorithm hypothesis**: combines a `RunsToO` probability
bound under `(Oracle.ofModel isHash isPriv M).withLog` with a fixed-sequence dictionary bound
(`ExecDictSeq`) to obtain a single-tape `RunsTo` bound on the real WordRAM machine. -/
theorem combine_runsToO {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ds₀ : σ} {input : List ℕ}
    {Good : List ℕ → Prop} {ValidOps : List (ℕ × List ℕ) → Prop}
    {T_A T_H : ℕ} {δ_alg δ_dict : ENNReal}
    (hA : coins {ωA | ¬ ∃ out ds' ops costA,
        RunsToO (Oracle.ofModel isHash isPriv M).withLog w p (ds₀, []) input ωA out (ds', ops) costA ∧
          Good out ∧ costA ≤ T_A ∧ ValidOps ops} ≤ δ_alg)
    (hDict : ∀ ops, ValidOps ops → ops.length ≤ T_A →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (δ_alg + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good out ∧ cost ≤ T_A + T_H} := by
  refine HashCond.combine (isHash := isHash) (isPriv := isPriv) (M := M)
    (ValidOps := fun ops => ValidOps ops ∧ ops.length ≤ T_A) ?_ (fun ops ⟨hv, hl⟩ => hDict ops hv hl)
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ds', ops, costA, hrunO, hGood, hcost, hValid⟩
  exact hnot ⟨out, costA, ops, runsToO_ofModel_withLog_to_runsOracle hrunO, hGood, hcost,
    hValid, le_trans (runsToO_withLog_ops_length_le hrunO) hcost⟩

/-- **Entry-level `HashCond.combine` from `OMeetsP`**: combines an `OMeetsP` proof on procedure
`0` (`entryOSpec`) under `(Oracle.ofModel isHash isPriv M).withLog` with a fixed-sequence
dictionary bound (`ExecDictSeq`) to obtain a single-tape `RunsTo` bound on the real program. -/
theorem combine_omeetsP_entry {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} (hhash0 : isHash 0 = false)
    {T_A : List ℕ → ℕ} {Good : List ℕ → Prop} {ValidOps : List (ℕ × List ℕ) → Prop}
    {δ_alg : List ℕ → List ℕ → (σ × List (ℕ × List ℕ)) → ENNReal}
    (hp : OMeetsP (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpec (Oracle.ofModel isHash isPriv M).withLog w T_A
        (fun _ (_, ops₀) out (_, ops) => Good out ∧ (ops₀ = [] → ValidOps ops)))
      δ_alg)
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false) (ds₀ : σ)
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps ops → ops.length ≤ T_A input + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (δ_alg input [input.length] (ds₀, []) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good out ∧
        cost ≤ (T_A input + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hA := runsToO_of_omeetsP_entry hO0 hp hlen hwords hpriv_in (ds₀, [])
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid rfl⟩

end HashCond

/-! ### Private-region glue and memory-free transfer -/

/-- An expression contains no `.load`, so `evalOut` is independent of `isPriv`. -/
def NoMemExpr : Expr → Prop
  | .const _ => True
  | .reg _ => True
  | .load _ => False
  | .bin _ a b => NoMemExpr a ∧ NoMemExpr b

/-- A statement contains no `.load` and no `.store`, so `execO` is independent of `isPriv`. -/
def NoMemStmt : Stmt → Prop
  | .nop => True
  | .assign _ e => NoMemExpr e
  | .store _ _ => False
  | .rand _ => True
  | .seq s t => NoMemStmt s ∧ NoMemStmt t
  | .cond e s t => NoMemExpr e ∧ NoMemStmt s ∧ NoMemStmt t
  | .loop e body => NoMemExpr e ∧ NoMemStmt body
  | .call _ _ args => ∀ e ∈ args, NoMemExpr e
  | .ret e => NoMemExpr e

/-- Every procedure reachable from `f` in `p` has a `NoMemStmt` body. -/
def NoMemReachable (p : Program) (f : ℕ) : Prop :=
  ∀ g, p.Reaches f g → ∀ body, p.procs[g]? = some body → NoMemStmt body

theorem evalOut_eq_eval_of_noMem {w : ℕ} {isPriv : ℕ → Bool} {st : State} {e : Expr}
    (h : NoMemExpr e) : e.evalOut w isPriv st = e.eval w st := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load _ => cases h
  | bin op a b iha ihb => simp only [Expr.evalOut, Expr.eval, iha h.1, ihb h.2]; rfl

theorem evalArgsOut_eq_evalArgs_of_noMem {w : ℕ} {isPriv : ℕ → Bool} {st : State} {args : List Expr}
    (h : ∀ e ∈ args, NoMemExpr e) : WordRAM.evalArgsOut w isPriv st args = evalArgs w st args := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [WordRAM.evalArgsOut, evalArgs, evalOut_eq_eval_of_noMem (h e (List.mem_cons_self ..)),
      ih (fun e' he' => h e' (List.mem_cons_of_mem _ he'))]
    rfl

/-- For a memory-free statement whose reachable calls avoid `O.call`, `execO O` agrees identically
with `exec` for ANY `O.isPriv`. -/
theorem execO_eq_exec_of_noMem {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ},
      NoMemStmt s →
      s.AllCalls p (fun g => O.call g = none) →
      (∀ g, s.DirectCalls g → NoMemReachable p g) →
      execO O w p ω fuel s st ds = (exec w p ω fuel s st).map fun (o, st', c) => (o, st', ds, c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _; rfl
  | succ fuel ih =>
    intro s st ds hnm hall hreach
    cases s with
    | nop => rfl
    | assign r e =>
      simp only [execO, exec, evalOut_eq_eval_of_noMem hnm]
      cases e.eval w st <;> rfl
    | store _ _ => cases hnm
    | rand r => rfl
    | seq s t =>
      have hs := ih hnm.1 (fun g hg => hall g (Or.inl hg)) (fun g hg => hreach g (Or.inl hg)) (st := st) (ds := ds)
      simp only [execO, exec]
      rw [hs]
      cases h1 : exec w p ω fuel s st with
      | none => rfl
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, c₁⟩
        cases o₁ with
        | returned v => rfl
        | normal =>
          have ht := ih hnm.2 (fun g hg => hall g (Or.inr hg)) (fun g hg => hreach g (Or.inr hg)) (st := st₁) (ds := ds)
          simp only [Option.map_some]; rw [ht]
          cases exec w p ω fuel t st₁ <;> rfl
    | cond e s t =>
      simp only [execO, exec, evalOut_eq_eval_of_noMem hnm.1]
      cases he : e.eval w st with
      | none => rfl
      | some v =>
        dsimp only
        by_cases hv : v = 0
        · have ht := ih hnm.2.2 (fun g hg => hall g (Or.inr hg)) (fun g hg => hreach g (Or.inr hg)) (st := st) (ds := ds)
          simp only [hv, ↓reduceIte]; rw [ht]
          cases exec w p ω fuel t st <;> rfl
        · have hs := ih hnm.2.1 (fun g hg => hall g (Or.inl hg)) (fun g hg => hreach g (Or.inl hg)) (st := st) (ds := ds)
          simp only [hv, ↓reduceIte]; rw [hs]
          cases exec w p ω fuel s st <;> rfl
    | loop e body =>
      simp only [execO, exec, evalOut_eq_eval_of_noMem hnm.1]
      cases he : e.eval w st with
      | none => rfl
      | some v =>
        dsimp only
        by_cases hv : v = 0
        · simp [hv]
        · have hb := ih hnm.2 hall hreach (st := st) (ds := ds)
          simp only [hv, ↓reduceIte]; rw [hb]
          cases h1 : exec w p ω fuel body st with
          | none => rfl
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, c₁⟩
            cases o₁ with
            | returned u => rfl
            | normal =>
              have hl := ih hnm hall hreach (st := st₁) (ds := ds)
              simp only [Option.map_some]; rw [hl]
              cases exec w p ω fuel (.loop e body) st₁ <;> rfl
    | call r f args =>
      have hOf : O.call f = none := hall f rfl f .refl
      simp only [execO, exec, evalArgsOut_eq_evalArgs_of_noMem hnm, hOf]
      cases evalArgs w st args with
      | none => rfl
      | some vs =>
        cases hproc : p.procs[f]? with
        | none => rfl
        | some body =>
          have hbnm : NoMemStmt body := hreach f rfl f .refl body hproc
          have hball : body.AllCalls p (fun g => O.call g = none) :=
            fun g hg k hgk => hall f rfl k ((Program.Reaches.step .refl hproc hg).trans hgk)
          have hbreach : ∀ g, body.DirectCalls g → NoMemReachable p g :=
            fun g hg k hgk => hreach f rfl k ((Program.Reaches.step .refl hproc hg).trans hgk)
          have hb := ih hbnm hball hbreach (st := { st with regs := fun i => vs.getD i 0 }) (ds := ds)
          dsimp only; rw [hb]
          cases exec w p ω fuel body { st with regs := fun i => vs.getD i 0 } with
          | none => rfl
          | some res => rcases res with ⟨o₁, st₁, c₁⟩; cases o₁ <;> rfl
    | ret e =>
      simp only [execO, exec, evalOut_eq_eval_of_noMem hnm]
      cases e.eval w st <;> rfl

/-- `RunsO` equivalence for memory-free statements under ANY oracle `O` (regardless of `O.isPriv`). -/
theorem runsO_iff_runs_of_noMem {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ}
    (hnm : NoMemStmt s) (hall : s.AllCalls p (fun g => O.call g = none))
    (hreach : ∀ g, s.DirectCalls g → NoMemReachable p g) :
    RunsO O w p ω s st ds o st' ds' c ↔ ds' = ds ∧ Runs w p ω s st o st' c := by
  simp only [RunsO, Runs, execO_eq_exec_of_noMem hnm hall hreach, Option.map_eq_some_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨fuel, ⟨o₁, st₁, c₁⟩, h, rfl, rfl, rfl, rfl⟩; exact ⟨rfl, fuel, h⟩
  · rintro ⟨rfl, fuel, h⟩; exact ⟨fuel, (o, st', c), h, rfl, rfl, rfl, rfl⟩

/-- Private-memory guard heap: restricts `mem` to private addresses outside `hf`. Framing a
non-oracle proof with `hf.union (privGuardHeap isPriv hf mem)` forces any post-heap `h'` disjoint
from that frame to satisfy `h'.AddrOkO isPriv w`. -/
noncomputable def privGuardHeap (isPriv : ℕ → Bool) (hf : Heap) (mem : ℕ → ℕ) : Heap :=
  Heap.restrict {a | isPriv a = true ∧ hf a = none} mem

theorem disjoint_privGuardHeap_of_addrOkO {isPriv : ℕ → Bool} {w : ℕ} {h hf : Heap}
    {mem : ℕ → ℕ} (hok : h.AddrOkO isPriv w) :
    h.Disjoint (privGuardHeap isPriv hf mem) := by
  intro a
  cases ha : h a with
  | none => left; rfl
  | some v =>
    right
    have hnp : isPriv a = false := (hok a v ha).2
    simp [privGuardHeap, Heap.restrict, hnp]

theorem hf_disjoint_privGuardHeap (isPriv : ℕ → Bool) (hf : Heap) (mem : ℕ → ℕ) :
    hf.Disjoint (privGuardHeap isPriv hf mem) := by
  intro a
  cases ha : hf a with
  | none => left; rfl
  | some v => right; simp [privGuardHeap, Heap.restrict, ha]

theorem privGuardHeap_in (isPriv : ℕ → Bool) (hf : Heap) (mem : ℕ → ℕ) :
    (privGuardHeap isPriv hf mem).In mem :=
  Heap.in_restrict.mpr fun _ _ => rfl

theorem addrOkO_of_disjoint_privGuardHeap {isPriv : ℕ → Bool} {w : ℕ} {h' hf : Heap}
    {mem : ℕ → ℕ} (hok : h'.AddrOk w)
    (hd : h'.Disjoint (hf.union (privGuardHeap isPriv hf mem))) :
    h'.AddrOkO isPriv w := by
  intro a v ha
  refine ⟨hok a v ha, ?_⟩
  rw [Heap.disjoint_union_right] at hd
  have hhf : hf a = none := by
    rcases hd.1 a with h1 | h2
    · rw [ha] at h1; cases h1
    · exact h2
  have hpg : privGuardHeap isPriv hf mem a = none := by
    rcases hd.2 a with h1 | h2
    · rw [ha] at h1; cases h1
    · exact h2
  cases hp : isPriv a with
  | false => rfl
  | true =>
    have : privGuardHeap isPriv hf mem a = some (mem a) := by
      simp [privGuardHeap, Heap.restrict, hp, hhf]
    rw [this] at hpg; cases hpg

/-- Lift any `Meets` proof of a memory-free procedure `f` to `∀ isPriv, OMeets (Oracle.priv isPriv)`. -/
theorem Meets.toOracle_priv_of_noMem {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (hS : Meets w p f S) (hnm : NoMemReachable p f) (isPriv : ℕ → Bool) :
    OMeets (Oracle.priv isPriv) w p f (S.toOSpec Unit) := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine OMeets.of_body rfl hproc fun x args _ => ?_
  intro st ds ω h hf c hpre hd hin hok hw
  obtain ⟨⟨hρ, _⟩, hP⟩ := Assn.pure_mul_apply.mp hpre
  let hpg := privGuardHeap isPriv hf st.mem
  have hd_big : h.Disjoint (hf.union hpg) :=
    Heap.disjoint_union_right.mpr ⟨hd, disjoint_privGuardHeap_of_addrOkO hok⟩
  have hin_big : (h.union (hf.union hpg)).In st.mem := by
    rw [← Heap.union_assoc]
    exact (Heap.in_union (Heap.disjoint_union_left.mpr
      ⟨disjoint_privGuardHeap_of_addrOkO hok, hf_disjoint_privGuardHeap isPriv hf st.mem⟩)).mpr
      ⟨hin, privGuardHeap_in isPriv hf st.mem⟩
  obtain ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    ht x args st ω h (hf.union hpg) c (Assn.pure_mul_apply.mpr ⟨hρ, hP⟩) hd_big hin_big hok.addrOk hw
  have hbnm : NoMemStmt body := hnm f .refl body hproc
  have hball : body.AllCalls p (fun g => (Oracle.priv isPriv).call g = none) := fun _ _ _ _ => rfl
  have hbreach : ∀ g, body.DirectCalls g → NoMemReachable p g :=
    fun g hg k hgk => hnm k ((Program.Reaches.step .refl hproc hg).trans hgk)
  have hrunO : RunsO (Oracle.priv isPriv) w p ω body st ds o st' ds k :=
    (runsO_iff_runs_of_noMem hbnm hball hbreach).mpr ⟨rfl, hrun⟩
  refine ⟨o, st', ds, k, h', c', hrunO, ?_, (Heap.disjoint_union_right.mp hd').1, ?_,
    addrOkO_of_disjoint_privGuardHeap hok' hd', hk⟩
  · refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq
  · rw [← Heap.union_assoc] at hin'; exact hin'.of_union_left

/-- Lift any `MeetsP` proof of a memory-free procedure `f` to `∀ isPriv, OMeetsP (Oracle.priv isPriv)`. -/
theorem MeetsP.toOracle_priv_of_noMem {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal} (hS : MeetsP w p f S δ) (hnm : NoMemReachable p f)
    (isPriv : ℕ → Bool) :
    OMeetsP (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => δ x args) := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine OMeetsP.of_body rfl hproc fun x args _ => ?_
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨⟨hρ, _⟩, hP⟩ := Assn.pure_mul_apply.mp hpre
  let hpg := privGuardHeap isPriv hf st.mem
  have hd_big : h.Disjoint (hf.union hpg) :=
    Heap.disjoint_union_right.mpr ⟨hd, disjoint_privGuardHeap_of_addrOkO hok⟩
  have hin_big : (h.union (hf.union hpg)).In st.mem := by
    rw [← Heap.union_assoc]
    exact (Heap.in_union (Heap.disjoint_union_left.mpr
      ⟨disjoint_privGuardHeap_of_addrOkO hok, hf_disjoint_privGuardHeap isPriv hf st.mem⟩)).mpr
      ⟨hin, privGuardHeap_in isPriv hf st.mem⟩
  have hbnm : NoMemStmt body := hnm f .refl body hproc
  have hball : body.AllCalls p (fun g => (Oracle.priv isPriv).call g = none) := fun _ _ _ _ => rfl
  have hbreach : ∀ g, body.DirectCalls g → NoMemReachable p g :=
    fun g hg k hgk => hnm k ((Program.Reaches.step .refl hproc hg).trans hgk)
  refine le_trans (measure_mono ?_)
    (ht x args st h (hf.union hpg) c (Assn.pure_mul_apply.mpr ⟨hρ, hP⟩) hd_big hin_big hok.addrOk hw)
  intro ω hnot ⟨o, st', k, h', c', hrun, hq, hd', hin', hok', hk⟩
  apply hnot
  have hrunO : RunsO (Oracle.priv isPriv) w p ω body st ds o st' ds k :=
    (runsO_iff_runs_of_noMem hbnm hball hbreach).mpr ⟨rfl, hrun⟩
  refine ⟨o, st', ds, k, h', c', hrunO, ?_, (Heap.disjoint_union_right.mp hd').1, ?_,
    addrOkO_of_disjoint_privGuardHeap hok' hd', hk⟩
  · refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq
  · rw [← Heap.union_assoc] at hin'; exact hin'.of_union_left

/-- Lift any `OMeets (Oracle.priv O.isPriv)` proof to any oracle `O` when `f` never reaches an
oracle index of `O`. -/
theorem OMeets.of_priv {σ : Type} {α : Type*} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} (hno : p.NoOracle O f)
    (hpriv : OMeets (Oracle.priv O.isPriv) w p f (S.toOSpec Unit)) :
    OMeets O w p f (S.toOSpec σ) :=
  omeets_priv_toOracle hpriv rfl hno

/-- Recover plain `Meets` from `OMeets (Oracle.priv fun _ => false)`. -/
theorem OMeets.to_meets_of_priv {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    (hpriv : OMeets (Oracle.priv fun _ => false) w p f (S.toOSpec Unit)) :
    Meets w p f S :=
  omeets_priv_to_meets hpriv

/-- Lift any `OMeetsP (Oracle.priv O.isPriv)` proof to any oracle `O` when `f` never reaches an
oracle index of `O`. -/
theorem OMeetsP.of_priv {σ : Type} {α : Type*} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {δ : α → List ℕ → ENNReal} (hno : p.NoOracle O f)
    (hpriv : OMeetsP (Oracle.priv O.isPriv) w p f (S.toOSpec Unit) (fun x args _ => δ x args)) :
    OMeetsP O w p f (S.toOSpec σ) (fun x args _ => δ x args) :=
  omeetsP_priv_toOracle hpriv rfl hno

/-- Recover plain `MeetsP` from `OMeetsP (Oracle.priv fun _ => false)`. -/
theorem OMeetsP.to_meetsP_of_priv {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal}
    (hpriv : OMeetsP (Oracle.priv fun _ => false) w p f (S.toOSpec Unit) (fun x args _ => δ x args)) :
    MeetsP w p f S δ :=
  omeetsP_priv_to_meetsP hpriv

end Vizing
