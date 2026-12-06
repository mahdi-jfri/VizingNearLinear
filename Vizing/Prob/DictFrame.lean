module

public import Vizing.Prob.HashCond
public import WordRAM.Sep.OracleProbSpec

/-!
# Private-region frame lemma and `ExecDictSeq.cons` bridge for dictionary procedures

For `HashCond.combine`, the dictionary hypothesis `hDict` asks for a trace `ExecDictSeq` whose
`cons` constructor (`Vizing/Prob/HashCond.lean`) requires each dictionary procedure call to:
1. execute under plain `Runs` and return the model value `u`,
2. preserve every non-private memory cell (`isPriv a = false`), and
3. produce the exact same outcome, tape position, cost, and updated private memory when non-private
   memory is replaced by *any* `mem'` agreeing with `mem` on `{a | isPriv a = true}`.

Standard `Meets` / `MeetsP` does not enforce (2)–(3) on unowned non-private cells, whereas a
dictionary procedure proved under `Oracle.priv (fun a => !isPriv a)` — forbidding every load and
store outside `isPriv` — satisfies (1)–(3) automatically.

This file provides:
* **Operational frame lemma** (`execO_priv_to_exec`, `execO_priv_frame`,
  `runsO_priv_complement_frame`): any terminating run under `Oracle.priv (fun a => !isPriv a)`
  is a plain `Runs` run preserving non-private memory and invariant under arbitrary changes to
  non-private memory.
* **`ExecDictSeq.cons` bridges**:
  - `ExecDictSeq.cons_of_runsO_priv`: discharges `ExecDictSeq.cons` directly from `RunsO` under
    `Oracle.priv (fun a => !isPriv a)`.
  - `ExecDictSeq.step_of_oEndsOk_priv`, `ExecDictSeq.step_of_omeets_priv`,
    `ExecDictSeq.step_of_omeetsP_priv`: discharge a single `ExecDictSeq.cons` step from `OEndsOk`,
    `OMeets`, or `OMeetsP` under `Oracle.priv (fun a => !isPriv a)`.
  - `ExecDictSeq.coins_not_of_omeetsP_priv`: composes per-operation `OMeetsP` proofs (under
    `Oracle.priv (fun a => !isPriv a)`) along an operation sequence `ops` via `coins_bind`,
    producing the exact `coins {ωH | ¬ ∃ memH' posH' cH, ExecDictSeq ... ∧ cH ≤ T_H} ≤ δ` bound
    consumed by `HashCond.combine`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Operational frame lemma under `Oracle.priv` -/

/-- Expression evaluation guarded by `forbid` is unchanged when memory is modified only at
addresses where `forbid a = true`. -/
theorem evalOut_congr_nonPriv {w : ℕ} {forbid : ℕ → Bool} {st : State} {mem' : ℕ → ℕ}
    (hmem : ∀ a, forbid a = false → mem' a = st.mem a) (e : Expr) :
    e.evalOut w forbid { st with mem := mem' } = e.evalOut w forbid st := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih =>
    simp only [Expr.evalOut, ih]
    cases a.evalOut w forbid st with
    | none => rfl
    | some x =>
      cases hf : forbid x with
      | true => simp [hf]
      | false => simp [hf, hmem x hf]
  | bin op a b iha ihb => simp only [Expr.evalOut, iha, ihb]

/-- Argument-list evaluation guarded by `forbid` is unchanged when memory is modified only at
addresses where `forbid a = true`. -/
theorem evalArgsOut_congr_nonPriv {w : ℕ} {forbid : ℕ → Bool} {st : State} {mem' : ℕ → ℕ}
    (hmem : ∀ a, forbid a = false → mem' a = st.mem a) (args : List Expr) :
    WordRAM.evalArgsOut w forbid { st with mem := mem' } args =
      WordRAM.evalArgsOut w forbid st args := by
  induction args with
  | nil => rfl
  | cons e es ih =>
    simp only [WordRAM.evalArgsOut, evalOut_congr_nonPriv hmem, ih]

/-- Every terminating execution under `Oracle.priv forbid` is a terminating plain `exec` run with
the same outcome, final state, and cost. -/
theorem execO_priv_to_exec {forbid : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st₁ : State} {c : ℕ},
      execO (Oracle.priv forbid) w p ω fuel s st () = some (o, st₁, (), c) →
      exec w p ω fuel s st = some (o, st₁, c) := by
  let O := Oracle.priv forbid
  have hOp : O.isPriv = forbid := rfl
  have hOc : ∀ f, O.call f = none := fun _ => rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st o st₁ c h
    change execO O w p ω (fuel + 1) s st () = some (o, st₁, (), c) at h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h; rfl
    | assign r e =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        simp [exec, Expr.evalOut_eq_eval he]
    | store a e =>
      simp only [execO, hOp] at h
      cases ha : a.evalOut w forbid st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w forbid st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hf : forbid x with
          | true => simp [hf] at h
          | false =>
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            simp [exec, Expr.evalOut_eq_eval ha, Expr.evalOut_eq_eval he]
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h; rfl
    | seq s t =>
      simp only [execO] at h
      cases h1 : execO O w p ω fuel s st () with
      | none => simp [h1] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st', ⟨⟩, c₁⟩
        have h1' := ih h1
        cases o₁ with
        | returned v =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          simp [exec, h1']
        | normal =>
          simp only [h1] at h
          cases h2 : execO O w p ω fuel t st' () with
          | none => simp [h2] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st'', ⟨⟩, c₂⟩
            have h2' := ih h2
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            simp [exec, h1', h2']
    | cond e s t =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ω fuel (if v = 0 then t else s) st () with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st', ⟨⟩, c₁⟩
          have hb' := ih hb
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          simp [exec, Expr.evalOut_eq_eval he, hb']
    | loop e body =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          simp [exec, Expr.evalOut_eq_eval he, hv]
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω fuel body st () with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st', ⟨⟩, c₁⟩
            have hb' := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, _, rfl⟩ := h
              simp [exec, Expr.evalOut_eq_eval he, hv, hb']
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st' () with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st'', ⟨⟩, c₂⟩
                have hl' := ih hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, _, rfl⟩ := h
                simp [exec, Expr.evalOut_eq_eval he, hv, hb', hl']
    | call r f args =>
      simp only [execO, hOp, hOc] at h
      cases hargs : WordRAM.evalArgsOut w forbid st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hproc : p.procs[f]? with
        | none => simp [hproc] at h
        | some body =>
          simp only [hproc] at h
          cases hb : execO O w p ω fuel body
              { st with regs := fun i => vs.getD i 0 } () with
          | none => rw [hb] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st', ⟨⟩, c₁⟩
            have hb' := ih hb
            rw [hb] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            simp only [exec, WordRAM.evalArgsOut_eq_evalArgs hargs, hproc, hb']
            cases o₁ <;> rfl
    | ret e =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        simp [exec, Expr.evalOut_eq_eval he]

/-- **Frame lemma for `execO (Oracle.priv forbid)`**: a terminating execution under
`Oracle.priv forbid` leaves every forbidden address unchanged, and replacing memory at forbidden
addresses by any `mem'` agreeing on `{a | forbid a = false}` produces the exact same outcome,
registers, tape position, cost, and updated allowed memory. -/
theorem execO_priv_frame {forbid : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st₁ : State} {c : ℕ},
      execO (Oracle.priv forbid) w p ω fuel s st () = some (o, st₁, (), c) →
      (∀ a, forbid a = true → st₁.mem a = st.mem a) ∧
      (∀ mem', (∀ a, forbid a = false → mem' a = st.mem a) →
        execO (Oracle.priv forbid) w p ω fuel s { st with mem := mem' } () =
          some (o, { st₁ with mem := fun a => if forbid a then mem' a else st₁.mem a }, (), c)) := by
  let O := Oracle.priv forbid
  have hOp : O.isPriv = forbid := rfl
  have hOc : ∀ f, O.call f = none := fun _ => rfl
  suffices ∀ {fuel : ℕ} {s : Stmt} {st : State} {o : Outcome} {st₁ : State} {c : ℕ},
      execO O w p ω fuel s st () = some (o, st₁, (), c) →
      (∀ a, forbid a = true → st₁.mem a = st.mem a) ∧
      (∀ mem', (∀ a, forbid a = false → mem' a = st.mem a) →
        execO O w p ω fuel s { st with mem := mem' } () =
          some (o, { st₁ with mem := fun a => if forbid a then mem' a else st₁.mem a }, (), c)) by
    exact @this
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st o st₁ c h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h
      refine ⟨fun _ _ => rfl, fun mem' hmem => ?_⟩
      simp only [execO, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      congr 1; funext a; cases hf : forbid a <;> simp [hf, hmem]
    | assign r e =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        refine ⟨fun _ _ => rfl, fun mem' hmem => ?_⟩
        simp only [execO, hOp, evalOut_congr_nonPriv hmem, he, Option.some.injEq,
          Prod.mk.injEq, true_and, and_true]
        congr 1; funext a; cases hf : forbid a <;> simp [hf, hmem]
    | store a e =>
      simp only [execO, hOp] at h
      cases ha : a.evalOut w forbid st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w forbid st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hfx : forbid x with
          | true => simp [hfx] at h
          | false =>
            simp only [hfx, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            refine ⟨fun y hfy => ?_, fun mem' hmem => ?_⟩
            · have hne : y ≠ x := fun hxy => by rw [hxy, hfx] at hfy; cases hfy
              simp [Function.update_of_ne hne]
            · simp only [execO, hOp, evalOut_congr_nonPriv hmem, ha, he, hfx,
                Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
              congr 1; funext y
              by_cases hyx : y = x
              · subst hyx; simp [hfx]
              · simp only [Function.update_of_ne hyx]
                cases hfy : forbid y <;> simp [hfy, hmem]
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, _, rfl⟩ := h
      refine ⟨fun _ _ => rfl, fun mem' hmem => ?_⟩
      simp only [execO, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
      congr 1; funext a; cases hf : forbid a <;> simp [hf, hmem]
    | seq s t =>
      simp only [execO] at h
      cases h1 : execO O w p ω fuel s st () with
      | none => simp [h1] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st', ⟨⟩, c₁⟩
        obtain ⟨hpres₁, hfr₁⟩ := ih h1
        cases o₁ with
        | returned v =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          refine ⟨hpres₁, fun mem' hmem => ?_⟩
          simp [execO, hfr₁ mem' hmem]
        | normal =>
          simp only [h1] at h
          cases h2 : execO O w p ω fuel t st' () with
          | none => simp [h2] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st'', ⟨⟩, c₂⟩
            obtain ⟨hpres₂, hfr₂⟩ := ih h2
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            refine ⟨fun a ha => (hpres₂ a ha).trans (hpres₁ a ha), fun mem' hmem => ?_⟩
            have hmid : ∀ a, forbid a = false →
                (if forbid a then mem' a else st'.mem a) = st'.mem a := fun a ha => by simp [ha]
            have hstep1 := hfr₁ mem' hmem
            have hstep2 := hfr₂ (fun a => if forbid a then mem' a else st'.mem a) hmid
            simp only [execO, hstep1, hstep2, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
            congr 1; funext a; cases forbid a <;> simp
    | cond e s t =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ω fuel (if v = 0 then t else s) st () with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st', ⟨⟩, c₁⟩
          obtain ⟨hpres, hfr⟩ := ih hb
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          refine ⟨hpres, fun mem' hmem => ?_⟩
          simp [execO, hOp, evalOut_congr_nonPriv hmem, he, hfr mem' hmem]
    | loop e body =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, _, rfl⟩ := h
          refine ⟨fun _ _ => rfl, fun mem' hmem => ?_⟩
          simp only [execO, hOp, evalOut_congr_nonPriv hmem, he, hv, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and, and_true]
          congr 1; funext a; cases hf : forbid a <;> simp [hf, hmem]
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω fuel body st () with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st', ⟨⟩, c₁⟩
            obtain ⟨hpres₁, hfr₁⟩ := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, _, rfl⟩ := h
              refine ⟨hpres₁, fun mem' hmem => ?_⟩
              simp [execO, hOp, evalOut_congr_nonPriv hmem, he, hv, hfr₁ mem' hmem]
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st' () with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st'', ⟨⟩, c₂⟩
                obtain ⟨hpres₂, hfr₂⟩ := ih hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, _, rfl⟩ := h
                refine ⟨fun a ha => (hpres₂ a ha).trans (hpres₁ a ha), fun mem' hmem => ?_⟩
                have hmid : ∀ a, forbid a = false →
                    (if forbid a then mem' a else st'.mem a) = st'.mem a := fun a ha => by simp [ha]
                have hstep1 := hfr₁ mem' hmem
                have hstep2 := hfr₂ (fun a => if forbid a then mem' a else st'.mem a) hmid
                simp only [execO, hOp, evalOut_congr_nonPriv hmem, he, hv, ↓reduceIte,
                  hstep1, hstep2, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
                congr 1; funext a; cases forbid a <;> simp
    | call r f args =>
      simp only [execO, hOp, hOc] at h
      cases hargs : WordRAM.evalArgsOut w forbid st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hproc : p.procs[f]? with
        | none => simp [hproc] at h
        | some body =>
          simp only [hproc] at h
          cases hb : execO O w p ω fuel body
              { st with regs := fun i => vs.getD i 0 } () with
          | none => rw [hb] at h; cases h
          | some res =>
            rcases res with ⟨o₁, st', ⟨⟩, c₁⟩
            obtain ⟨hpres, hfr⟩ := ih hb
            rw [hb] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, _, rfl⟩ := h
            refine ⟨hpres, fun mem' hmem => ?_⟩
            have hstep := hfr mem' hmem
            simp only [execO, hOp, hOc, evalArgsOut_congr_nonPriv hmem, hargs, hproc]
            rw [show ({ mem := mem', regs := fun i => vs.getD i 0, pos := st.pos } : State) =
                { ({ st with regs := fun i => vs.getD i 0 }) with mem := mem' } from rfl, hstep]
    | ret e =>
      simp only [execO, hOp] at h
      cases he : e.evalOut w forbid st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, rfl⟩ := h
        refine ⟨fun _ _ => rfl, fun mem' hmem => ?_⟩
        simp only [execO, hOp, evalOut_congr_nonPriv hmem, he, Option.some.injEq,
          Prod.mk.injEq, true_and, and_true]
        congr 1; funext a; cases hf : forbid a <;> simp [hf, hmem]

/-- **Dictionary private-region frame lemma**: any `RunsO` execution under
`Oracle.priv (fun a => !isPriv a)` (forbidding loads/stores outside `isPriv`) is a plain `Runs`
execution that leaves all non-private memory unchanged, and gives the exact same outcome,
registers, tape position, cost, and updated private memory when non-private memory is replaced by
any other `mem'`. -/
theorem runsO_priv_complement_frame {isPriv : ℕ → Bool} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st : State} {o : Outcome} {st₁ : State} {c : ℕ}
    (hrun : RunsO (Oracle.priv fun a => !isPriv a) w p ω s st () o st₁ () c) :
    Runs w p ω s st o st₁ c ∧
    (∀ a, isPriv a = false → st₁.mem a = st.mem a) ∧
    (∀ mem', (∀ a, isPriv a = true → mem' a = st.mem a) →
      ∃ st₁', Runs w p ω s { st with mem := mem' } o st₁' c ∧
        (∀ a, isPriv a = true → st₁'.mem a = st₁.mem a) ∧
        (∀ a, isPriv a = false → st₁'.mem a = mem' a) ∧
        st₁'.pos = st₁.pos ∧ st₁'.regs = st₁.regs) := by
  obtain ⟨fuel, hf⟩ := hrun
  obtain ⟨hpres, hfr⟩ := execO_priv_frame hf
  refine ⟨⟨fuel, execO_priv_to_exec hf⟩, fun a ha => hpres a (by simp [ha]), fun mem' hmem => ?_⟩
  have hmem' : ∀ a, (!isPriv a) = false → mem' a = st.mem a := fun a ha =>
    hmem a (by cases hp : isPriv a <;> simp [hp] at ha ⊢)
  have hf' := hfr mem' hmem'
  refine ⟨{ st₁ with mem := fun a => if !isPriv a then mem' a else st₁.mem a },
    ⟨fuel, execO_priv_to_exec hf'⟩, fun a ha => by simp [ha], fun a ha => by simp [ha], rfl, rfl⟩

/-! ### Bridges to `ExecDictSeq.cons` and whole-sequence `ExecDictSeq` -/

namespace ExecDictSeq

/-- Discharge `ExecDictSeq.cons` directly from a `RunsO` run under
`Oracle.priv (fun a => !isPriv a)`. -/
theorem cons_of_runsO_priv {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {ωH : ℕ → Bool} {ds ds' : σ} {u f : ℕ} {vs : List ℕ}
    {rest : List (ℕ × List ℕ)} {mem mem₂ : ℕ → ℕ} {pos pos₂ c₁ c₂ : ℕ}
    {body : Stmt} {o : Outcome} {st₁ : State}
    (hM : M ds f vs = some (u, ds'))
    (hproc : p.procs[f]? = some body)
    (hrun : RunsO (Oracle.priv fun a => !isPriv a) w p ωH body (startState vs mem pos) () o st₁ () c₁)
    (hval : o.value = u)
    (htail : ExecDictSeq w p isPriv M ωH ds' rest st₁.mem st₁.pos mem₂ pos₂ c₂) :
    ExecDictSeq w p isPriv M ωH ds ((f, vs) :: rest) mem pos mem₂ pos₂ (c₁ + c₂) := by
  obtain ⟨hrun_plain, hpres, hframe⟩ := runsO_priv_complement_frame hrun
  refine ExecDictSeq.cons hM hproc hrun_plain hval hpres (fun mem' hmem' => ?_) htail
  obtain ⟨st₁', h1, h2, h3, h4, _⟩ := hframe mem' hmem'
  exact ⟨st₁', h1, h2, h3, h4⟩

/-- Discharge one `ExecDictSeq.cons` step from `OEndsOk` under
`Oracle.priv (fun a => !isPriv a)`. -/
theorem step_of_oEndsOk_priv {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {ωH : ℕ → Bool} {ds ds' : σ} {u f : ℕ} {vs : List ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {body : Stmt} {Q' : ℕ → Assn} {hf : Heap} {c : ℤ}
    (hM : M ds f vs = some (u, ds'))
    (hproc : p.procs[f]? = some body)
    (hok : OEndsOk (Oracle.priv fun a => !isPriv a) w p ωH body
      (fun o _ _ => ⌜o.value = u⌝ * Q' o.value) (startState vs mem pos) () hf c) :
    ∃ (st₁ : State) (c₁ : ℕ) (h' : Heap) (c' : ℤ),
      (Q' u * Assn.gc) h' c' ∧ h'.Disjoint hf ∧ (h'.union hf).In st₁.mem ∧
      h'.AddrOkO (fun a => !isPriv a) w ∧ (c₁ : ℤ) + c' ≤ c ∧
      (∀ a, isPriv a = false → st₁.mem a = mem a) ∧
      (∀ rest mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv M ωH ds' rest st₁.mem st₁.pos mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv M ωH ds ((f, vs) :: rest) mem pos mem₂ pos₂ (c₁ + c₂)) := by
  obtain ⟨o, st₁, ⟨⟩, c₁, h', c', hrun, hq, hd', hin', hok', hk⟩ := hok
  rw [mul_assoc] at hq
  obtain ⟨hval, hq'⟩ := Assn.pure_mul_apply.mp hq
  have hpres := (runsO_priv_complement_frame hrun).2.1
  subst hval
  exact ⟨st₁, c₁, h', c', hq', hd', hin', hok', hk, hpres,
    fun _ _ _ _ htail => cons_of_runsO_priv hM hproc hrun rfl htail⟩

private theorem wordsOk_startState {w : ℕ} {vs : List ℕ} {mem : ℕ → ℕ} {pos : ℕ}
    (hvs : ∀ v ∈ vs, v < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w) :
    WordsOk w (startState vs mem pos) := by
  refine ⟨fun i => ?_, hmem⟩
  simp only [startState]
  by_cases hi : i < vs.length
  · rw [List.getD_eq_getElem _ _ hi]; exact hvs _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; exact Nat.two_pow_pos w

/-- Discharge one `ExecDictSeq.cons` step deterministically from an `OMeets` judgment under
`Oracle.priv (fun a => !isPriv a)`. -/
theorem step_of_omeets_priv {σ : Type} {α : Type*} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {S : OSpec Unit α} {ds ds' : σ} {u f : ℕ} {vs : List ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {x : α} {h hf : Heap} {c : ℤ} {Q' : Assn}
    (hM : M ds f vs = some (u, ds'))
    (hS : OMeets (Oracle.priv fun a => !isPriv a) w p f S)
    (hpre : S.pre x vs () h c) (hd : h.Disjoint hf) (hin : (h.union hf).In mem)
    (hok : h.AddrOkO (fun a => !isPriv a) w)
    (hvs : ∀ v ∈ vs, v < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w)
    (hpost : ∀ v, S.post x vs () v () ≤ ⌜v = u⌝ * Q' * Assn.gc)
    (ωH : ℕ → Bool) :
    ∃ (st₁ : State) (c₁ : ℕ) (h' : Heap) (c' : ℤ),
      (Q' * Assn.gc) h' c' ∧ h'.Disjoint hf ∧ (h'.union hf).In st₁.mem ∧
      h'.AddrOkO (fun a => !isPriv a) w ∧ (c₁ : ℤ) + c' ≤ c ∧
      (∀ a, st₁.mem a < 2 ^ w) ∧ (∀ a, isPriv a = false → st₁.mem a = mem a) ∧
      (∀ rest mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv M ωH ds' rest st₁.mem st₁.pos mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv M ωH ds ((f, vs) :: rest) mem pos mem₂ pos₂ (c₁ + c₂)) := by
  unfold OMeets at hS
  simp only [Oracle.priv] at hS
  obtain ⟨body, hproc, ht⟩ := hS
  have hw := wordsOk_startState (pos := pos) hvs hmem
  have hend : OEndsOk (Oracle.priv fun a => !isPriv a) w p ωH body
      (fun o _ _ => S.post x vs () o.value ()) (startState vs mem pos) () hf c :=
    ht x vs () (startState vs mem pos) () ωH h hf c
      (Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial⟩, hpre⟩) hd hin hok hw
  obtain ⟨o, st₁, ⟨⟩, c₁, h', c', hrun, hq, hd', hin', hok', hk⟩ := hend
  have hmem₁ : ∀ a, st₁.mem a < 2 ^ w := (RunsO.wordsOk hrun hw).1.2
  have hq₁ : ((⌜o.value = u⌝ * Q') * Assn.gc) h' c' := by
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hpost o.value) le_rfl _ _ hq
  rw [mul_assoc] at hq₁
  obtain ⟨hval, hq'⟩ := Assn.pure_mul_apply.mp hq₁
  have hpres := (runsO_priv_complement_frame hrun).2.1
  exact ⟨st₁, c₁, h', c', hq', hd', hin', hok', hk, hmem₁, hpres,
    fun _ _ _ _ htail => cons_of_runsO_priv hM hproc hrun hval htail⟩

/-- Discharge one `ExecDictSeq.cons` step probabilistically (with failure probability `≤ δ x vs ()`)
from an `OMeetsP` judgment under `Oracle.priv (fun a => !isPriv a)`. -/
theorem step_of_omeetsP_priv {σ : Type} {α : Type*} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {S : OSpec Unit α} {δ : α → List ℕ → Unit → ENNReal}
    {ds ds' : σ} {u f : ℕ} {vs : List ℕ}
    {mem : ℕ → ℕ} {pos : ℕ} {x : α} {h hf : Heap} {c : ℤ} {Q' : Assn}
    (hM : M ds f vs = some (u, ds'))
    (hS : OMeetsP (Oracle.priv fun a => !isPriv a) w p f S δ)
    (hpre : S.pre x vs () h c) (hd : h.Disjoint hf) (hin : (h.union hf).In mem)
    (hok : h.AddrOkO (fun a => !isPriv a) w)
    (hvs : ∀ v ∈ vs, v < 2 ^ w) (hmem : ∀ a, mem a < 2 ^ w)
    (hpost : ∀ v, S.post x vs () v () ≤ ⌜v = u⌝ * Q' * Assn.gc) :
    coins {ωH | ¬ ∃ (st₁ : State) (c₁ : ℕ) (h' : Heap) (c' : ℤ),
      (Q' * Assn.gc) h' c' ∧ h'.Disjoint hf ∧ (h'.union hf).In st₁.mem ∧
      h'.AddrOkO (fun a => !isPriv a) w ∧ (c₁ : ℤ) + c' ≤ c ∧
      (∀ a, st₁.mem a < 2 ^ w) ∧ (∀ a, isPriv a = false → st₁.mem a = mem a) ∧
      (∀ rest mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv M ωH ds' rest st₁.mem st₁.pos mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv M ωH ds ((f, vs) :: rest) mem pos mem₂ pos₂ (c₁ + c₂))} ≤
      δ x vs () := by
  unfold OMeetsP at hS
  simp only [Oracle.priv] at hS
  obtain ⟨body, hproc, ht⟩ := hS
  have hw := wordsOk_startState (pos := pos) hvs hmem
  refine le_trans (measure_mono ?_) (ht x vs () (startState vs mem pos) () h hf c
    (Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial⟩, hpre⟩) hd hin hok hw)
  intro ωH hnot ⟨o, st₁, ⟨⟩, c₁, h', c', hrun, hq, hd', hin', hok', hk⟩
  apply hnot
  have hmem₁ : ∀ a, st₁.mem a < 2 ^ w := (RunsO.wordsOk hrun hw).1.2
  have hq₁ : ((⌜o.value = u⌝ * Q') * Assn.gc) h' c' := by
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (hpost o.value) le_rfl _ _ hq
  rw [mul_assoc] at hq₁
  obtain ⟨hval, hq'⟩ := Assn.pure_mul_apply.mp hq₁
  have hpres := (runsO_priv_complement_frame hrun).2.1
  exact ⟨st₁, c₁, h', c', hq', hd', hin', hok', hk, hmem₁, hpres,
    fun _ _ _ _ htail => cons_of_runsO_priv hM hproc hrun hval htail⟩

/-- Private inductive witness that a sequence of dictionary operations `ops` is covered by
`OMeetsP (Oracle.priv fun a => !isPriv a)` judgments preserving an invariant `Inv : σ → Assn`,
accumulating step-budget `T` and failure probability `δ`. -/
inductive DictSeqSpec {σ : Type} (w : ℕ) (p : Program) (isPriv : ℕ → Bool)
    (M : DictModel σ) (Inv : σ → Assn) :
    σ → List (ℕ × List ℕ) → ℕ → ENNReal → Prop
  | nil {ds : σ} (hnd : (Inv ds).NoDebt) :
      DictSeqSpec w p isPriv M Inv ds [] 0 0
  | cons {α : Type*} {ds ds' : σ} {u f : ℕ} {vs : List ℕ} {rest : List (ℕ × List ℕ)}
      {S : OSpec Unit α} {δf : α → List ℕ → Unit → ENNReal} {x : α}
      {t₁ t₂ : ℕ} {δ₂ : ENNReal} :
      M ds f vs = some (u, ds') →
      (∀ v ∈ vs, v < 2 ^ w) →
      OMeetsP (Oracle.priv fun a => !isPriv a) w p f S δf →
      Inv ds * $ (t₁ : ℤ) ≤ S.pre x vs () * Assn.gc →
      (∀ v, S.post x vs () v () ≤ ⌜v = u⌝ * Inv ds' * Assn.gc) →
      DictSeqSpec w p isPriv M Inv ds' rest t₂ δ₂ →
      DictSeqSpec w p isPriv M Inv ds ((f, vs) :: rest) (t₁ + t₂) (δf x vs () + δ₂)

private theorem dependsOn_execDictSeq_cost {σ : Type} (w : ℕ) (p : Program) (isPriv : ℕ → Bool)
    (M : DictModel σ) (ds : σ) (ops : List (ℕ × List ℕ)) (mem : ℕ → ℕ) (pos : ℕ) (T : ℤ) :
    DependsOn (· ∈ {ωH | ¬ ∃ memH' posH' cH,
      ExecDictSeq w p isPriv M ωH ds ops mem pos memH' posH' cH ∧ (cH : ℤ) ≤ T}) (Set.Ici pos) := by
  intro ω₁ ω₂ hge
  have key : ∀ {ω₁ ω₂ : ℕ → Bool}, (∀ i, pos ≤ i → ω₁ i = ω₂ i) →
      ∀ {ds' ops' mem' pos' memH' posH' cH}, pos ≤ pos' →
        ExecDictSeq w p isPriv M ω₁ ds' ops' mem' pos' memH' posH' cH →
        ExecDictSeq w p isPriv M ω₂ ds' ops' mem' pos' memH' posH' cH := by
    intro ω₁ ω₂ hge' ds' ops' mem' pos' memH' posH' cH hpos' hex
    induction hex with
    | nil => exact .nil _ _ _
    | @cons ds₁ ds₂ u f vs rest mem₁ mem₂ pos₁ pos₂ c₁ c₂ body o st₁ hM hproc hrun hval hpres hfr htail ih =>
      have hrun₂ : Runs w p ω₂ body (startState vs mem₁ pos₁) o st₁ c₁ :=
        hrun.congr_bits fun i hi _ => (hge' i (le_trans hpos' hi)).symm
      have hpos₁_le : pos₁ ≤ st₁.pos := hrun.pos_le
      refine ExecDictSeq.cons hM hproc hrun₂ hval hpres (fun m' hm' => ?_)
        (ih (le_trans hpos' hpos₁_le))
      obtain ⟨st₁', hr', h1, h2, h3⟩ := hfr m' hm'
      exact ⟨st₁', hr'.congr_bits fun i hi _ => (hge' i (le_trans hpos' hi)).symm, h1, h2, h3⟩
  have hge' : ∀ i, pos ≤ i → ω₁ i = ω₂ i := fun i hi => hge i hi
  exact propext (not_congr ⟨fun ⟨m, q, c, hx, hc⟩ => ⟨m, q, c, key hge' le_rfl hx, hc⟩,
    fun ⟨m, q, c, hx, hc⟩ => ⟨m, q, c, key (fun i hi => (hge' i hi).symm) le_rfl hx, hc⟩⟩)

/-- **Whole-sequence `ExecDictSeq` bridge from per-operation `OMeetsP` proofs**: if every operation
in `ops` is verified under `Oracle.priv (fun a => !isPriv a)` (preserving an invariant `Inv ds`
whose final state has `NoDebt`), then starting from any valid private heap `h₀` satisfying
`(Inv ds₀ * Assn.gc) h₀ c₀`, the real machine runs `ExecDictSeq` within `c₀ + T` steps except with
probability at most `δ`. -/
theorem coins_not_of_dictSeqSpec {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {Inv : σ → Assn} {ds₀ : σ} {ops : List (ℕ × List ℕ)}
    {T : ℕ} {δ : ENNReal}
    (hspec : DictSeqSpec w p isPriv M Inv ds₀ ops T δ) :
    ∀ {mem : ℕ → ℕ} {pos : ℕ} {h₀ : Heap} {c₀ : ℤ},
      (Inv ds₀ * Assn.gc) h₀ c₀ → h₀.In mem → h₀.AddrOkO (fun a => !isPriv a) w →
      (∀ a, mem a < 2 ^ w) →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv M ωH ds₀ ops mem pos memH' posH' cH ∧
          (cH : ℤ) ≤ c₀ + (T : ℤ)} ≤ δ := by
  induction hspec with
  | nil hnd =>
    intro mem pos h₀ c₀ hinv _ _ _
    obtain ⟨h₁, h₂, c₁, c₂, _, _, rfl, hI, hgc⟩ := hinv
    have hc₁ : 0 ≤ c₁ := hnd h₁ c₁ hI
    have hc₂ : 0 ≤ c₂ := hgc
    refine (measure_mono_null (t := ∅) ?_ measure_empty).le.trans zero_le
    intro ωH hnot
    exact hnot ⟨mem, pos, 0, .nil _ _ _, by omega⟩
  | @cons α ds ds' u f vs rest S δf x t₁ t₂ δ₂ hM hvs hS hpre hpost hrest ih =>
    intro mem pos h₀ c₀ hinv hin hok hmem
    classical
    unfold OMeetsP at hS
    simp only [Oracle.priv] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    have hpre_full : (S.pre x vs () * Assn.gc) h₀ (c₀ + (t₁ : ℤ)) := by
      rw [← Assn.mul_gc_mul_gc]
      have h1 : ((Inv ds * $ (t₁ : ℤ)) * Assn.gc) h₀ (c₀ + (t₁ : ℤ)) := by
        obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hI, hgc⟩ := hinv
        refine ⟨h₁, h₂, c₁ + (t₁ : ℤ), c₂, hd₁₂, rfl, by omega, ?_, hgc⟩
        exact ⟨h₁, Heap.empty, c₁, (t₁ : ℤ), Heap.disjoint_empty_right h₁,
          (Heap.union_empty h₁).symm, rfl, hI, rfl, rfl⟩
      exact Assn.mul_le_mul_of_le hpre le_rfl _ _ h1
    obtain ⟨h_s, h_g, c_s, c_g, hd_sg, rfl, hc_sg, hS_pre, hgc_g⟩ := hpre_full
    have hok_s : h_s.AddrOkO (fun a => !isPriv a) w := (Heap.addrOkO_union.mp hok).1
    have hok_g : h_g.AddrOkO (fun a => !isPriv a) w := (Heap.addrOkO_union.mp hok).2
    have hw := wordsOk_startState (pos := pos) hvs hmem
    have hstep1 : coins {ωH | ¬ OEndsOk (Oracle.priv fun a => !isPriv a) w p ωH body
        (fun o _ _ => S.post x vs () o.value ()) (startState vs mem pos) () h_g c_s} ≤
        δf x vs () :=
      ht x vs () (startState vs mem pos) () h_s h_g c_s
        (Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial⟩, hS_pre⟩) hd_sg hin hok_s hw
    let Mid : State × ℕ → Heap × ℤ → Prop := fun z m =>
      (Inv ds' * Assn.gc) m.1 m.2 ∧ m.1.In z.1.mem ∧
        m.1.AddrOkO (fun a => !isPriv a) w ∧ (z.2 : ℤ) + m.2 ≤ c₀ + (t₁ : ℤ)
    have hmid_ex : ∀ z, ∃ m, (∃ m', Mid z m') → Mid z m := fun z => by
      by_cases hz : ∃ m', Mid z m'
      · obtain ⟨m, hm⟩ := hz; exact ⟨m, fun _ => hm⟩
      · exact ⟨(Heap.empty, 0), fun h => absurd h hz⟩
    choose mid hmid using hmid_ex
    let F : (ℕ → Bool) → State × ℕ → Prop := fun ωH z =>
      (∃ o, RunsO (Oracle.priv fun a => !isPriv a) w p ωH body (startState vs mem pos) () o z.1 () z.2 ∧
        o.value = u) ∧ ∃ m, Mid z m
    let G : State × ℕ → Set (ℕ → Bool) := fun z =>
      {ωH | ¬ ∃ memH' posH' c₂,
        ExecDictSeq w p isPriv M ωH ds' rest z.1.mem z.1.pos memH' posH' c₂ ∧
          (c₂ : ℤ) ≤ (mid z).2 + (t₂ : ℤ)}
    have hB₂ : coins {ωH | ∃ z, F ωH z ∧ ωH ∈ G z} ≤ δ₂ := by
      refine coins_bind (fun z => z.1.pos) F ?_ ?_ G ?_ ?_
      · rintro ωH z₁ z₂ ⟨⟨o₁, hr₁, _⟩, _⟩ ⟨⟨o₂, hr₂, _⟩, _⟩
        obtain ⟨_, h1, _, h2⟩ := hr₁.det hr₂
        exact Prod.ext h1 h2
      · rintro ω₁ ω₂ z ⟨⟨o, hr, hv⟩, hm⟩ heq
        exact ⟨⟨o, hr.congr_bits fun i _ hi => heq i hi, hv⟩, hm⟩
      · intro z
        exact dependsOn_execDictSeq_cost w p isPriv M ds' rest z.1.mem z.1.pos ((mid z).2 + (t₂ : ℤ))
      · rintro ωH z ⟨⟨o, hr, _⟩, hm⟩
        obtain ⟨hI', hin', hok', _⟩ := hmid z hm
        exact ih hI' hin' hok' (RunsO.wordsOk hr hw).1.2
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add hstep1 hB₂))
    intro ωH hnot
    by_cases hend : OEndsOk (Oracle.priv fun a => !isPriv a) w p ωH body
        (fun o _ _ => S.post x vs () o.value ()) (startState vs mem pos) () h_g c_s
    · right
      obtain ⟨o, st₁, ⟨⟩, c₁, h', c', hrun, hq, hd', hin', hok', hk⟩ := hend
      have hq₁ : ((⌜o.value = u⌝ * Inv ds') * Assn.gc) h' c' := by
        rw [← Assn.mul_gc_mul_gc]
        exact Assn.mul_le_mul_of_le (hpost o.value) le_rfl _ _ hq
      rw [mul_assoc] at hq₁
      obtain ⟨hval, hq'⟩ := Assn.pure_mul_apply.mp hq₁
      have hmid_val : Mid (st₁, c₁) (h'.union h_g, c' + c_g) :=
        ⟨Assn.mul_gc_union hq' hd' hgc_g, hin', Heap.addrOkO_union.mpr ⟨hok', hok_g⟩, by omega⟩
      have hmid_ex' : ∃ m, Mid (st₁, c₁) m := ⟨_, hmid_val⟩
      refine ⟨(st₁, c₁), ⟨⟨o, hrun, hval⟩, hmid_ex'⟩, fun ⟨memH', posH', c₂, htail, hc₂⟩ => ?_⟩
      have hbd := (hmid (st₁, c₁) hmid_ex').2.2.2
      exact hnot ⟨memH', posH', c₁ + c₂, cons_of_runsO_priv hM hproc hrun hval htail, by omega⟩
    · exact Or.inl hend

/-- Convenience wrapper for `coins_not_of_dictSeqSpec` at `c₀ = 0`, matching `HashCond.combine`'s
exact `hDict` target (`cH ≤ T`). -/
theorem coins_not_of_dictSeqSpec_zero {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {Inv : σ → Assn} {ds₀ : σ} {ops : List (ℕ × List ℕ)}
    {T : ℕ} {δ : ENNReal}
    (hspec : DictSeqSpec w p isPriv M Inv ds₀ ops T δ)
    {mem : ℕ → ℕ} {pos : ℕ} {h₀ : Heap}
    (hinv : Inv ds₀ h₀ 0) (hin : h₀.In mem) (hok : h₀.AddrOkO (fun a => !isPriv a) w)
    (hmem : ∀ a, mem a < 2 ^ w) :
    coins {ωH | ¬ ∃ memH' posH' cH,
      ExecDictSeq w p isPriv M ωH ds₀ ops mem pos memH' posH' cH ∧ cH ≤ T} ≤ δ := by
  have h0 : (Inv ds₀ * Assn.gc) h₀ 0 :=
    ⟨h₀, Heap.empty, 0, 0, Heap.disjoint_empty_right h₀, (Heap.union_empty h₀).symm,
      rfl, hinv, le_rfl⟩
  have h := coins_not_of_dictSeqSpec hspec (pos := pos) h0 hin hok hmem
  simpa only [zero_add, Nat.cast_le] using h

end ExecDictSeq

end Vizing
