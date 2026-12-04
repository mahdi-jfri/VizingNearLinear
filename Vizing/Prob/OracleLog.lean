module

public import Vizing.Prob.OracleBridge

/-!
# Accepted logs and operational lifts for `Oracle.ofModel`

When an abstract dictionary model `M : DictModel σ` validates each call directly (returning `none`
on invalid calls), every terminating run under `O = Oracle.ofModel isHash isPriv M` executes a
sequence `ops` of calls accepted by `M` from the initial oracle state. This file provides:

* **Accepted logs**: `ModelAccepts M ds ops ds'` (defined via `DictModel.runSeq` from
  `Vizing/Prob/HashCond.lean`), with basic lemmas (`iff_runSeq`, `nil`, `nil_iff`, `cons`,
  `cons_iff`, `singleton`, `append`, `append_iff`, `det`, `of_execDictSeq`).
* **Operational lifts**:
  - `execO_ofModel_withLog_accepts` / `runsO_ofModel_withLog_accepts` /
    `runsToO_ofModel_withLog_accepts`: every terminating run under `O.withLog` from `(ds, log₀)`
    ends in `(ds', log₀ ++ ops)` with `ModelAccepts M ds ops ds'` and projects to the same run
    under `O`.
  - `execO_ofModel_to_withLog` / `runsO_ofModel_to_withLog` / `runsToO_ofModel_to_withLog`: every
    terminating run under `O` lifts to a run under `O.withLog` from any initial log `log₀` with the
    same outcome, state, oracle state, and cost, appending a call sequence accepted by `M`.

Separation-logic judgment lifts (`OMeets`, `OMeetsP`, `OMeetsTail`) and `HashCond.combine` entry
bridges live in `Vizing/Prob/OracleLogLift.lean`.
-/

@[expose] public section

namespace Vizing

open WordRAM

/-! ### Accepted logs (`ModelAccepts`) -/

/-- `ModelAccepts M ds ops ds'` holds when running the calls `ops` in order through the abstract
dictionary model `M` from state `ds` succeeds at every call and ends in state `ds'`. -/
def ModelAccepts {σ : Type} (M : DictModel σ) (ds : σ) (ops : List (ℕ × List ℕ)) (ds' : σ) :
    Prop :=
  M.runSeq ds ops = some ds'

namespace ModelAccepts

variable {σ : Type} {M : DictModel σ}

theorem iff_runSeq {ds ds' : σ} {ops : List (ℕ × List ℕ)} :
    ModelAccepts M ds ops ds' ↔ M.runSeq ds ops = some ds' :=
  Iff.rfl

@[simp] theorem nil (ds : σ) : ModelAccepts M ds [] ds := rfl

theorem nil_iff {ds ds' : σ} : ModelAccepts M ds [] ds' ↔ ds = ds' := by
  simp [ModelAccepts, DictModel.runSeq]

theorem cons {ds ds₁ ds' : σ} {f u : ℕ} {vs : List ℕ} {rest : List (ℕ × List ℕ)}
    (hcall : M ds f vs = some (u, ds₁)) (hrest : ModelAccepts M ds₁ rest ds') :
    ModelAccepts M ds ((f, vs) :: rest) ds' := by
  simpa [ModelAccepts, DictModel.runSeq, hcall] using hrest

theorem cons_iff {ds ds' : σ} {f : ℕ} {vs : List ℕ} {rest : List (ℕ × List ℕ)} :
    ModelAccepts M ds ((f, vs) :: rest) ds' ↔
      ∃ u ds₁, M ds f vs = some (u, ds₁) ∧ ModelAccepts M ds₁ rest ds' := by
  simp only [ModelAccepts]
  rw [DictModel.runSeq]
  cases h : M ds f vs with
  | none => simp
  | some res =>
    rcases res with ⟨u, ds₁⟩
    simp

theorem singleton {ds ds' : σ} {f u : ℕ} {vs : List ℕ}
    (hcall : M ds f vs = some (u, ds')) :
    ModelAccepts M ds [(f, vs)] ds' :=
  cons hcall (nil ds')

theorem append {ds ds₁ ds₂ : σ} {ops₁ ops₂ : List (ℕ × List ℕ)}
    (h₁ : ModelAccepts M ds ops₁ ds₁) (h₂ : ModelAccepts M ds₁ ops₂ ds₂) :
    ModelAccepts M ds (ops₁ ++ ops₂) ds₂ := by
  unfold ModelAccepts at h₁ h₂ ⊢
  rw [DictModel.runSeq_append, h₁]
  exact h₂

theorem append_iff {ds ds' : σ} {ops₁ ops₂ : List (ℕ × List ℕ)} :
    ModelAccepts M ds (ops₁ ++ ops₂) ds' ↔
      ∃ ds₁, ModelAccepts M ds ops₁ ds₁ ∧ ModelAccepts M ds₁ ops₂ ds' := by
  unfold ModelAccepts
  rw [DictModel.runSeq_append]
  cases h : M.runSeq ds ops₁ with
  | none => simp
  | some ds₁ => simp

theorem det {ds ds₁ ds₂ : σ} {ops : List (ℕ × List ℕ)}
    (h₁ : ModelAccepts M ds ops ds₁) (h₂ : ModelAccepts M ds ops ds₂) :
    ds₁ = ds₂ := by
  unfold ModelAccepts at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

theorem of_execDictSeq {w : ℕ} {p : Program} {isPriv : ℕ → Bool} {ωH : ℕ → Bool}
    {ds : σ} {ops : List (ℕ × List ℕ)} {mem mem' : ℕ → ℕ} {pos pos' c : ℕ}
    (h : ExecDictSeq w p isPriv M ωH ds ops mem pos mem' pos' c) :
    ∃ ds', ModelAccepts M ds ops ds' :=
  h.runSeq

end ModelAccepts

/-! ### Operational lifts between `Oracle.ofModel` and `(Oracle.ofModel ...).withLog` -/

/-- Any terminating `execO` run under `(Oracle.ofModel isHash isPriv M).withLog` from `(ds, log₀)`
ends in `(ds', log₀ ++ ops)` with `ModelAccepts M ds ops ds'`, and agrees with `execO` under
`Oracle.ofModel isHash isPriv M` on outcome, state, oracle state, and cost. -/
theorem execO_ofModel_withLog_accepts {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {log₀ : List (ℕ × List ℕ)}
      {o : Outcome} {st' : State} {ds' : σ} {log' : List (ℕ × List ℕ)} {c : ℕ},
      execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel s st (ds, log₀) =
        some (o, st', (ds', log'), c) →
      ∃ ops, log' = log₀ ++ ops ∧ ModelAccepts M ds ops ds' ∧
        execO (Oracle.ofModel isHash isPriv M) w p ω fuel s st ds = some (o, st', ds', c) := by
  have hpriv : (Oracle.ofModel isHash isPriv M).withLog.isPriv =
      (Oracle.ofModel isHash isPriv M).isPriv := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds log₀ o st' ds' log' c h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _, rfl⟩
    | assign r e =>
      simp only [execO, hpriv] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _, by simp only [execO, he]⟩
    | store a e =>
      simp only [execO, hpriv] at h
      cases ha : a.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : (Oracle.ofModel isHash isPriv M).isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _,
              by simp only [execO, ha, he, hp, Bool.false_eq_true, ↓reduceIte]⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
      exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _, rfl⟩
    | seq s t =>
      simp only [execO] at h
      cases hs : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel s st (ds, log₀) with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
        obtain ⟨ops₁, rfl, hacc₁, hs'⟩ := ih hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨ops₁, rfl, hacc₁, by simp only [execO, hs']⟩
        | normal =>
          simp only [hs] at h
          cases ht : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel t st₁
              (ds₁, log₀ ++ ops₁) with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
            obtain ⟨ops₂, rfl, hacc₂, ht'⟩ := ih ht
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨ops₁ ++ ops₂, List.append_assoc _ _ _, hacc₁.append hacc₂,
              by simp only [execO, hs', ht']⟩
    | cond e s t =>
      simp only [execO, hpriv] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel
            (if v = 0 then t else s) st (ds, log₀) with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
          obtain ⟨ops, rfl, hacc, hb'⟩ := ih hb
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨ops, rfl, hacc, by simp only [execO, he, hb']⟩
    | loop e body =>
      simp only [execO, hpriv] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
          exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _,
            by simp only [execO, he, hv, ↓reduceIte]⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel body st
              (ds, log₀) with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
            obtain ⟨ops₁, rfl, hacc₁, hb'⟩ := ih hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨ops₁, rfl, hacc₁, by simp only [execO, he, hv, ↓reduceIte, hb']⟩
            | normal =>
              simp only [hb] at h
              cases hl : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel (.loop e body)
                  st₁ (ds₁, log₀ ++ ops₁) with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
                obtain ⟨ops₂, rfl, hacc₂, hl'⟩ := ih hl
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
                exact ⟨ops₁ ++ ops₂, List.append_assoc _ _ _, hacc₁.append hacc₂,
                  by simp only [execO, he, hv, ↓reduceIte, hb', hl']⟩
    | call r f args =>
      simp only [execO, hpriv] at h
      cases hargs : WordRAM.evalArgsOut w (Oracle.ofModel isHash isPriv M).isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          have hOc : (Oracle.ofModel isHash isPriv M).call f = some fun ds vs => M ds f vs := by
            simp [Oracle.ofModel, hh]
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f =
              some fun (ds, log) vs =>
                (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
            simp [Oracle.withLog, hOc]
          rw [hOlc] at h; dsimp only at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.map_some] at h
            split_ifs at h with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
            exact ⟨[(f, vs)], rfl, ModelAccepts.singleton hm,
              by simp only [execO, hargs, hOc, hm, hu, ↓reduceIte]⟩
        | false =>
          have hOc : (Oracle.ofModel isHash isPriv M).call f = none := by
            simp [Oracle.ofModel, hh]
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
            simp [Oracle.withLog, hOc]
          rw [hOlc] at h; dsimp only at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel body
                { st with regs := fun i => vs.getD i 0 } (ds, log₀) with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
              obtain ⟨ops, rfl, hacc, hb'⟩ := ih hb
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
              exact ⟨ops, rfl, hacc, by simp only [execO, hargs, hOc, hproc, hb']⟩
    | ret e =>
      simp only [execO, hpriv] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨[], (List.append_nil _).symm, ModelAccepts.nil _, by simp only [execO, he]⟩

/-- Any terminating `execO` run under `Oracle.ofModel isHash isPriv M` lifts to a run under
`(Oracle.ofModel isHash isPriv M).withLog` from any initial log `log₀`, with the same outcome,
state, oracle state, and cost, appending a call sequence `ops` accepted by `M`. -/
theorem execO_ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ}
      {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      execO (Oracle.ofModel isHash isPriv M) w p ω fuel s st ds = some (o, st', ds', c) →
      ∀ log₀ : List (ℕ × List ℕ),
      ∃ ops, ModelAccepts M ds ops ds' ∧
        execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel s st (ds, log₀) =
          some (o, st', (ds', log₀ ++ ops), c) := by
  have hpriv : (Oracle.ofModel isHash isPriv M).withLog.isPriv =
      (Oracle.ofModel isHash isPriv M).isPriv := rfl
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds o st' ds' c h log₀
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨[], ModelAccepts.nil _, by simp only [execO, List.append_nil]⟩
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨[], ModelAccepts.nil _, by simp only [execO, hpriv, he, List.append_nil]⟩
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : (Oracle.ofModel isHash isPriv M).isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨[], ModelAccepts.nil _,
              by simp only [execO, hpriv, ha, he, hp, Bool.false_eq_true, ↓reduceIte,
                List.append_nil]⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨[], ModelAccepts.nil _, by simp only [execO, List.append_nil]⟩
    | seq s t =>
      simp only [execO] at h
      cases hs : execO (Oracle.ofModel isHash isPriv M) w p ω fuel s st ds with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
        obtain ⟨ops₁, hacc₁, hs'⟩ := ih hs log₀
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨ops₁, hacc₁, by simp only [execO, hs']⟩
        | normal =>
          simp only [hs] at h
          cases ht : execO (Oracle.ofModel isHash isPriv M) w p ω fuel t st₁ ds₁ with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
            obtain ⟨ops₂, hacc₂, ht'⟩ := ih ht (log₀ ++ ops₁)
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨ops₁ ++ ops₂, hacc₁.append hacc₂,
              by simp only [execO, hs', ht', List.append_assoc]⟩
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO (Oracle.ofModel isHash isPriv M) w p ω fuel
            (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ds₁, c₁⟩
          obtain ⟨ops, hacc, hb'⟩ := ih hb log₀
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨ops, hacc, by simp only [execO, hpriv, he, hb']⟩
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          exact ⟨[], ModelAccepts.nil _,
            by simp only [execO, hpriv, he, hv, ↓reduceIte, List.append_nil]⟩
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO (Oracle.ofModel isHash isPriv M) w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ds₁, c₁⟩
            obtain ⟨ops₁, hacc₁, hb'⟩ := ih hb log₀
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact ⟨ops₁, hacc₁, by simp only [execO, hpriv, he, hv, ↓reduceIte, hb']⟩
            | normal =>
              simp only [hb] at h
              cases hl : execO (Oracle.ofModel isHash isPriv M) w p ω fuel (.loop e body)
                  st₁ ds₁ with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ds₂, c₂⟩
                obtain ⟨ops₂, hacc₂, hl'⟩ := ih hl (log₀ ++ ops₁)
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                exact ⟨ops₁ ++ ops₂, hacc₁.append hacc₂,
                  by simp only [execO, hpriv, he, hv, ↓reduceIte, hb', hl', List.append_assoc]⟩
    | call r f args =>
      simp only [execO] at h
      cases hargs : WordRAM.evalArgsOut w (Oracle.ofModel isHash isPriv M).isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          have hOc : (Oracle.ofModel isHash isPriv M).call f = some fun ds vs => M ds f vs := by
            simp [Oracle.ofModel, hh]
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f =
              some fun (ds, log) vs =>
                (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
            simp [Oracle.withLog, hOc]
          rw [hOc] at h; dsimp only at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm] at h
            split_ifs at h with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h
            exact ⟨[(f, vs)], ModelAccepts.singleton hm,
              by simp only [execO, hpriv, hargs, hOlc, hm, Option.map_some, hu, ↓reduceIte]⟩
        | false =>
          have hOc : (Oracle.ofModel isHash isPriv M).call f = none := by
            simp [Oracle.ofModel, hh]
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
            simp [Oracle.withLog, hOc]
          rw [hOc] at h; dsimp only at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO (Oracle.ofModel isHash isPriv M) w p ω fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ds₁, c₁⟩
              obtain ⟨ops, hacc, hb'⟩ := ih hb log₀
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              exact ⟨ops, hacc, by simp only [execO, hpriv, hargs, hOlc, hproc, hb']⟩
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h
        exact ⟨[], ModelAccepts.nil _, by simp only [execO, hpriv, he, List.append_nil]⟩

theorem runsO_ofModel_withLog_accepts {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ω : ℕ → Bool}
    {s : Stmt} {st st' : State} {ds ds' : σ} {log₀ log' : List (ℕ × List ℕ)}
    {o : Outcome} {c : ℕ}
    (h : RunsO (Oracle.ofModel isHash isPriv M).withLog w p ω s st (ds, log₀) o st' (ds', log') c) :
    ∃ ops, log' = log₀ ++ ops ∧ ModelAccepts M ds ops ds' ∧
      RunsO (Oracle.ofModel isHash isPriv M) w p ω s st ds o st' ds' c := by
  obtain ⟨fuel, hfuel⟩ := h
  obtain ⟨ops, hlog, hacc, hfuel'⟩ := execO_ofModel_withLog_accepts hfuel
  exact ⟨ops, hlog, hacc, fuel, hfuel'⟩

theorem runsO_ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ω : ℕ → Bool}
    {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}
    (h : RunsO (Oracle.ofModel isHash isPriv M) w p ω s st ds o st' ds' c)
    (log₀ : List (ℕ × List ℕ)) :
    ∃ ops, ModelAccepts M ds ops ds' ∧
      RunsO (Oracle.ofModel isHash isPriv M).withLog w p ω s st (ds, log₀)
        o st' (ds', log₀ ++ ops) c := by
  obtain ⟨fuel, hfuel⟩ := h
  obtain ⟨ops, hacc, hfuel'⟩ := execO_ofModel_to_withLog hfuel log₀
  exact ⟨ops, hacc, fuel, hfuel'⟩

theorem runsToO_ofModel_withLog_accepts {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ds₀ ds' : σ}
    {log₀ log' : List (ℕ × List ℕ)} {input out : List ℕ} {ω : ℕ → Bool} {cost : ℕ}
    (h : RunsToO (Oracle.ofModel isHash isPriv M).withLog w p (ds₀, log₀) input ω out (ds', log') cost) :
    ∃ ops, log' = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds' ∧
      RunsToO (Oracle.ofModel isHash isPriv M) w p ds₀ input ω out ds' cost := by
  obtain ⟨o, st', hrun, hpriv, hout⟩ := runsToO_iff_exists_runsO.mp h
  obtain ⟨ops, hlog, hacc, hrun'⟩ := runsO_ofModel_withLog_accepts hrun
  exact ⟨ops, hlog, hacc, runsToO_iff_exists_runsO.mpr ⟨o, st', hrun', hpriv, hout⟩⟩

theorem runsToO_ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ds₀ ds' : σ}
    {input out : List ℕ} {ω : ℕ → Bool} {cost : ℕ}
    (h : RunsToO (Oracle.ofModel isHash isPriv M) w p ds₀ input ω out ds' cost)
    (log₀ : List (ℕ × List ℕ)) :
    ∃ ops, ModelAccepts M ds₀ ops ds' ∧
      RunsToO (Oracle.ofModel isHash isPriv M).withLog w p (ds₀, log₀) input ω
        out (ds', log₀ ++ ops) cost := by
  obtain ⟨o, st', hrun, hpriv, hout⟩ := runsToO_iff_exists_runsO.mp h
  obtain ⟨ops, hacc, hrun'⟩ := runsO_ofModel_to_withLog hrun log₀
  exact ⟨ops, hacc, runsToO_iff_exists_runsO.mpr ⟨o, st', hrun', hpriv, hout⟩⟩

end Vizing
