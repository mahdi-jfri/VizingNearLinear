module

public import Vizing.Prob.OExpect

/-!
# Oracle-parametric bounded-iteration loop semantics and almost-sure termination

This file provides the oracle-parametric bounded-iteration semantics for WordRAM `while` loops
used by `Vizing/Prob/OLoopGeom.lean` (expected cost of geometric-progress loops) and specialized
to `Oracle.none` in `Vizing/Prob/LoopBase.lean`:

* `RunsLoopLeO`, `OEndsAtLoopLe`, `costLoopLeO`: runs of `.loop e body` under oracle `O`
  executing at most `N` turns of `body`, monotone in `N` with `⨆ N, costLoopLeO N = costOfO`
  on terminating runs.
* `ennreal_weighted_le`: elementary weighted-average inequality on `ENNReal`.
* `coins_not_oEndsAtLoopLe_geom` and `coins_not_oEndsAt_loop_geom`: any while loop under oracle
  `O` whose body succeeds with probability at least `p > 0` given the past terminates almost
  surely, with `Pr[> N iterations] ≤ (1 - p / 2) ^ N * 2 ^ k`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace OTriE

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-! ### Bounded-iteration oracle loop semantics -/

/-- `RunsLoopLeO O N w p ω e body st ds o st' ds' k`: under oracle `O`, `.loop e body`
terminates in at most `N` executions of `body` with outcome `o`, final state `(st', ds')`, and
step count `k`. -/
inductive RunsLoopLeO {σ : Type} (O : Oracle σ) :
    ℕ → ℕ → Program → (ℕ → Bool) → Expr → Stmt → State → σ → Outcome → State → σ → ℕ → Prop
  | exit (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt) (st : State) (ds : σ)
      (he : e.evalOut w O.isPriv st = some 0) :
      RunsLoopLeO O N w p ω e body st ds .normal st ds (e.size + 1)
  | ret (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt)
      (st st₁ : State) (ds ds₁ : σ) (v u c₁ : ℕ)
      (he : e.evalOut w O.isPriv st = some v) (hv : v ≠ 0)
      (hbody : RunsO O w p ω body st ds (.returned u) st₁ ds₁ c₁) :
      RunsLoopLeO O (N + 1) w p ω e body st ds (.returned u) st₁ ds₁ (e.size + c₁ + 1)
  | step (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt)
      (st st₁ st₂ : State) (ds ds₁ ds₂ : σ) (o : Outcome) (v c₁ c₂ : ℕ)
      (he : e.evalOut w O.isPriv st = some v) (hv : v ≠ 0)
      (hbody : RunsO O w p ω body st ds .normal st₁ ds₁ c₁)
      (hrest : RunsLoopLeO O N w p ω e body st₁ ds₁ o st₂ ds₂ c₂) :
      RunsLoopLeO O (N + 1) w p ω e body st ds o st₂ ds₂ (e.size + c₁ + c₂ + 1)

theorem RunsLoopLeO.to_runsO {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (h : RunsLoopLeO O N w p ω e body st ds o st' ds' k) :
    RunsO O w p ω (.loop e body) st ds o st' ds' k := by
  induction h with
  | exit _ _ _ _ _ _ _ _ he => exact runsO_loop_iff.mpr (Or.inl ⟨he, rfl, rfl, rfl, rfl⟩)
  | ret _ _ _ _ _ _ _ _ _ _ v u c₁ he hv hb =>
    exact runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, c₁, he, hv, hb, rfl, rfl⟩))
  | step _ _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb _ ih =>
    exact runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, c₁, c₂, he, hv, hb, ih, rfl⟩))

theorem RunsLoopLeO.mono {N₁ N₂ : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (h : RunsLoopLeO O N₁ w p ω e body st ds o st' ds' k) (hle : N₁ ≤ N₂) :
    RunsLoopLeO O N₂ w p ω e body st ds o st' ds' k := by
  induction h generalizing N₂ with
  | exit _ _ _ _ _ _ _ _ he => exact .exit N₂ _ _ _ _ _ _ _ he
  | ret _ _ _ _ _ _ _ _ _ _ v u c₁ he hv hb =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₂ ≠ 0)
    exact .ret M _ _ _ _ _ _ _ _ _ v u c₁ he hv hb
  | step _ _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb _ ih =>
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N₂ ≠ 0)
    exact .step M _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb (ih (by omega))

theorem RunsLoopLeO.of_runsO {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (h : RunsO O w p ω (.loop e body) st ds o st' ds' k) :
    ∃ N, RunsLoopLeO O N w p ω e body st ds o st' ds' k := by
  induction k using Nat.strong_induction_on generalizing st ds o st' ds' with
  | _ k ih =>
    rcases runsO_loop_iff.mp h with
        ⟨he, rfl, rfl, rfl, rfl⟩
      | ⟨v, u, c₁, he, hv, hb, rfl, rfl⟩
      | ⟨v, st₁, ds₁, c₁, c₂, he, hv, hb, hr, rfl⟩
    · exact ⟨0, .exit 0 _ _ _ _ _ _ _ he⟩
    · exact ⟨1, .ret 0 _ _ _ _ _ _ _ _ _ v u c₁ he hv hb⟩
    · obtain ⟨N, hN⟩ := ih c₂ (by omega) hr
      exact ⟨N + 1, .step N _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb hN⟩

theorem RunsLoopLeO.congr_bits_ge {N : ℕ} {e : Expr} {body : Stmt} {ω ω' : ℕ → Bool}
    {st st' : State} {ds ds' : σ} {o : Outcome} {k : ℕ}
    (h : RunsLoopLeO O N w p ω e body st ds o st' ds' k)
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) :
    RunsLoopLeO O N w p ω' e body st ds o st' ds' k := by
  induction h with
  | exit N _ _ _ _ _ _ _ he => exact .exit N _ _ _ _ _ _ _ he
  | ret N _ _ _ _ _ _ _ _ _ v u c₁ he hv hb =>
    exact .ret N _ _ _ _ _ _ _ _ _ v u c₁ he hv (hb.congr_bits_ge heq)
  | step N _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb _ ih =>
    exact .step N _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv (hb.congr_bits_ge heq)
      (ih fun i hi => heq i (le_trans hb.pos_le hi))

/-- Good termination of `.loop e body` under oracle `O` within at most `N` iterations. -/
def OEndsAtLoopLe {σ : Type} (O : Oracle σ) (N w : ℕ) (p : Program) (ω : ℕ → Bool)
    (e : Expr) (body : Stmt) (Q : Outcome → Regs → σ → Assn)
    (st : State) (ds : σ) (hf : Heap) (k : ℕ) : Prop :=
  ∃ o st' ds' h', RunsLoopLeO O N w p ω e body st ds o st' ds' k ∧
    (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
    h'.AddrOkO O.isPriv w

theorem OEndsAtLoopLe.to_oEndsAt {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {k : ℕ}
    (h : OEndsAtLoopLe O N w p ω e body Q st ds hf k) :
    OEndsAt O w p ω (.loop e body) Q st ds hf k := by
  obtain ⟨o, st', ds', h', hr, rest⟩ := h
  exact ⟨o, st', ds', h', hr.to_runsO, rest⟩

theorem OEndsAtLoopLe.mono {N₁ N₂ : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {k : ℕ}
    (h : OEndsAtLoopLe O N₁ w p ω e body Q st ds hf k) (hle : N₁ ≤ N₂) :
    OEndsAtLoopLe O N₂ w p ω e body Q st ds hf k := by
  obtain ⟨o, st', ds', h', hr, rest⟩ := h
  exact ⟨o, st', ds', h', hr.mono hle, rest⟩

theorem OEndsAtLoopLe.congr_bits_ge {N : ℕ} {e : Expr} {body : Stmt} {ω ω' : ℕ → Bool}
    {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap} {k : ℕ}
    (h : OEndsAtLoopLe O N w p ω e body Q st ds hf k) (heq : ∀ i, st.pos ≤ i → ω' i = ω i) :
    OEndsAtLoopLe O N w p ω' e body Q st ds hf k := by
  obtain ⟨o, st', ds', h', hr, rest⟩ := h
  exact ⟨o, st', ds', h', hr.congr_bits_ge heq, rest⟩

theorem measurableSet_oEndsAtLoopLe (O : Oracle σ) (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (k : ℕ) :
    MeasurableSet {ω | OEndsAtLoopLe O N w p ω e body Q st ds hf k} := by
  suffices ∀ (M : ℕ) (st₀ : State) (ds₀ : σ) (P : Outcome → State → σ → ℕ → Prop),
      MeasurableSet {ω | ∃ o st' ds' k',
        RunsLoopLeO O M w p ω e body st₀ ds₀ o st' ds' k' ∧ P o st' ds' k'} by
    have heq : {ω | OEndsAtLoopLe O N w p ω e body Q st ds hf k} =
        {ω | ∃ o st' ds' k', RunsLoopLeO O N w p ω e body st ds o st' ds' k' ∧ k' = k ∧
          ∃ h', (Q o st'.regs ds' * Assn.gc) h' 0 ∧ h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧
            h'.AddrOkO O.isPriv w} := by
      ext ω
      constructor
      · rintro ⟨o, st', ds', h', hr, rest⟩; exact ⟨o, st', ds', k, hr, rfl, h', rest⟩
      · rintro ⟨o, st', ds', _, hr, rfl, h', rest⟩; exact ⟨o, st', ds', h', hr, rest⟩
    rw [heq]; exact this N st ds _
  intro M
  induction M with
  | zero =>
    intro st₀ ds₀ P
    have heq : {ω | ∃ o st' ds' k',
          RunsLoopLeO O 0 w p ω e body st₀ ds₀ o st' ds' k' ∧ P o st' ds' k'} =
        {ω | e.evalOut w O.isPriv st₀ = some 0 ∧ P .normal st₀ ds₀ (e.size + 1)} := by
      ext ω
      constructor
      · rintro ⟨o, st', ds', k', hr, hp⟩
        cases hr with | exit _ _ _ _ _ _ _ _ he => exact ⟨he, hp⟩
      · rintro ⟨he, hp⟩
        exact ⟨.normal, st₀, ds₀, e.size + 1, .exit 0 _ _ _ _ _ _ _ he, hp⟩
    rw [heq]
    by_cases h : e.evalOut w O.isPriv st₀ = some 0 ∧ P .normal st₀ ds₀ (e.size + 1) <;> simp [h]
  | succ M ih =>
    intro st₀ ds₀ P
    cases he : e.evalOut w O.isPriv st₀ with
    | none =>
      have hempty : {ω | ∃ o st' ds' k',
          RunsLoopLeO O (M + 1) w p ω e body st₀ ds₀ o st' ds' k' ∧ P o st' ds' k'} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        intro o st' ds' k' hr _; cases hr <;> simp_all
      rw [hempty]; exact MeasurableSet.empty
    | some v =>
      by_cases hv : v = 0
      · subst hv
        have heq : {ω | ∃ o st' ds' k',
              RunsLoopLeO O (M + 1) w p ω e body st₀ ds₀ o st' ds' k' ∧ P o st' ds' k'} =
            {ω | P .normal st₀ ds₀ (e.size + 1)} := by
          ext ω
          constructor
          · rintro ⟨o, st', ds', k', hr, hp⟩
            cases hr with
            | exit _ _ _ _ _ _ _ _ _ => exact hp
            | ret _ _ _ _ _ _ _ _ _ _ v' _ _ he' hv' _ =>
              rw [he] at he'; cases he'; exact absurd rfl hv'
            | step _ _ _ _ _ _ _ _ _ _ _ _ _ v' _ _ he' hv' _ _ =>
              rw [he] at he'; cases he'; exact absurd rfl hv'
          · intro hp
            exact ⟨.normal, st₀, ds₀, e.size + 1, .exit (M + 1) _ _ _ _ _ _ _ he, hp⟩
        rw [heq]; by_cases hp : P .normal st₀ ds₀ (e.size + 1) <;> simp [hp]
      · have hunion : {ω | ∃ o st' ds' k',
              RunsLoopLeO O (M + 1) w p ω e body st₀ ds₀ o st' ds' k' ∧ P o st' ds' k'} =
            {ω | ∃ o st₁ ds₁ c₁, RunsO O w p ω body st₀ ds₀ o st₁ ds₁ c₁ ∧
              ∃ u, o = .returned u ∧ P (.returned u) st₁ ds₁ (e.size + c₁ + 1)} ∪
            {ω | ∃ st₁ ds₁ c₁, RunsO O w p ω body st₀ ds₀ .normal st₁ ds₁ c₁ ∧
              ∃ o st₂ ds₂ c₂, RunsLoopLeO O M w p ω e body st₁ ds₁ o st₂ ds₂ c₂ ∧
                P o st₂ ds₂ (e.size + c₁ + c₂ + 1)} := by
          ext ω
          constructor
          · rintro ⟨o, st', ds', k', hr, hp⟩
            cases hr with
            | exit _ _ _ _ _ _ _ _ he' => rw [he] at he'; cases he'; exact absurd rfl hv
            | ret _ _ _ _ _ _ _ _ _ _ _ u c₁ _ _ hb =>
              exact Or.inl ⟨.returned u, st', ds', c₁, hb, u, rfl, hp⟩
            | step _ _ _ _ _ _ _ st₁ _ _ ds₁ _ _ _ c₁ c₂ _ _ hb hrest =>
              exact Or.inr ⟨st₁, ds₁, c₁, hb, o, st', ds', c₂, hrest, hp⟩
          · rintro (⟨_, st₁, ds₁, c₁, hb, u, rfl, hp⟩ |
                ⟨st₁, ds₁, c₁, hb, o, st₂, ds₂, c₂, hrest, hp⟩)
            · exact ⟨.returned u, st₁, ds₁, e.size + c₁ + 1,
                .ret M _ _ _ _ _ _ _ _ _ v u c₁ he hv hb, hp⟩
            · exact ⟨o, st₂, ds₂, e.size + c₁ + c₂ + 1,
                .step M _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ he hv hb hrest, hp⟩
        rw [hunion]
        refine (measurableSet_exists_runsO O w p body st₀ ds₀ _).union ?_
        classical
        let τ : (ℕ → Bool) → Option (ℕ × (State × σ × ℕ)) := fun ω =>
          if h : ∃ x : State × σ × ℕ, RunsO O w p ω body st₀ ds₀ .normal x.1 x.2.1 x.2.2 then
            some (h.choose.1.pos, h.choose)
          else none
        have hτ : PrefixDetermined τ := by
          intro ω ω' q x hω heq
          dsimp only [τ] at hω ⊢
          split_ifs at hω with h
          simp only [Option.some.injEq, Prod.mk.injEq] at hω
          obtain ⟨rfl, rfl⟩ := hω
          have hrun' : RunsO O w p ω' body st₀ ds₀ .normal h.choose.1 h.choose.2.1 h.choose.2.2 :=
            h.choose_spec.congr_bits fun i _ hi => heq i hi
          have h' : ∃ x : State × σ × ℕ, RunsO O w p ω' body st₀ ds₀ .normal x.1 x.2.1 x.2.2 :=
            ⟨h.choose, hrun'⟩
          rw [dite_eq_left_of_eq_true (eq_true h')]
          have hdet := h'.choose_spec.det hrun'
          have hpeq : h'.choose = h.choose :=
            Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
          rw [hpeq]
        let I := Σ q : ℕ, (Fin q → Bool)
        let prefixExt (q : ℕ) (b : Fin q → Bool) : ℕ → Bool :=
          fun i => if h : i < q then b ⟨i, h⟩ else false
        let cyl (q : ℕ) (b : Fin q → Bool) : Set (ℕ → Bool) := {ω | ∀ i : Fin q, ω i.1 = b i}
        let good (idx : I) : Prop := ∃ x, τ (prefixExt idx.1 idx.2) = some (idx.1, x)
        choose val hval using fun idx : {idx : I // good idx} => idx.2
        have hτ_some : ∀ ω q x, τ ω = some (q, x) →
            q = x.1.pos ∧ RunsO O w p ω body st₀ ds₀ .normal x.1 x.2.1 x.2.2 := by
          intro ω q x hω
          dsimp only [τ] at hω; split_ifs at hω with h
          simp only [Option.some.injEq, Prod.mk.injEq] at hω
          obtain ⟨rfl, rfl⟩ := hω; exact ⟨rfl, h.choose_spec⟩
        have hEqU : {ω | ∃ st₁ ds₁ c₁, RunsO O w p ω body st₀ ds₀ .normal st₁ ds₁ c₁ ∧
              ∃ o st₂ ds₂ c₂, RunsLoopLeO O M w p ω e body st₁ ds₁ o st₂ ds₂ c₂ ∧
                P o st₂ ds₂ (e.size + c₁ + c₂ + 1)} =
            ⋃ idx : {idx : I // good idx},
              (cyl idx.1.1 idx.1.2 ∩
                {ω | ∃ o st₂ ds₂ c₂,
                  RunsLoopLeO O M w p ω e body (val idx).1 (val idx).2.1 o st₂ ds₂ c₂ ∧
                  P o st₂ ds₂ (e.size + (val idx).2.2 + c₂ + 1)}) := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
          constructor
          · rintro ⟨st₁, ds₁, c₁, hb, o, st₂, ds₂, c₂, hrest, hp⟩
            have hτw : τ ω = some (st₁.pos, (st₁, ds₁, c₁)) := by
              have h : ∃ x : State × σ × ℕ,
                  RunsO O w p ω body st₀ ds₀ .normal x.1 x.2.1 x.2.2 := ⟨(st₁, ds₁, c₁), hb⟩
              dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true h)]
              have hdet := h.choose_spec.det hb
              have hpeq : h.choose = (st₁, ds₁, c₁) :=
                Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
              rw [hpeq]
            let b : Fin st₁.pos → Bool := fun i => ω i.1
            have hgood : good ⟨st₁.pos, b⟩ :=
              ⟨(st₁, ds₁, c₁), hτ hτw fun i hi => by simp [prefixExt, hi, b]⟩
            let idx : {idx : I // good idx} := ⟨⟨st₁.pos, b⟩, hgood⟩
            have hveq : val idx = (st₁, ds₁, c₁) := by
              have h1 := (hval idx).symm.trans
                (hτ hτw fun i hi => by simp [idx, prefixExt, hi, b])
              injection h1 with hp'; exact congrArg Prod.snd hp'
            refine ⟨idx, fun _ => rfl, ?_⟩
            rw [hveq]; exact ⟨o, st₂, ds₂, c₂, hrest, hp⟩
          · rintro ⟨idx, hcyl, o, st₂, ds₂, c₂, hrest, hp⟩
            have hτw : τ ω = some (idx.1.1, val idx) :=
              hτ (hval idx) fun i hi => by simp [prefixExt, hi, hcyl ⟨i, hi⟩]
            obtain ⟨_, hb⟩ := hτ_some ω _ _ hτw
            exact ⟨(val idx).1, (val idx).2.1, (val idx).2.2, hb, o, st₂, ds₂, c₂, hrest, hp⟩
        rw [hEqU]
        refine MeasurableSet.iUnion fun idx => MeasurableSet.inter ?_ (ih _ _ _)
        refine measurableSet_of_dependsOn_finite (Set.finite_lt_nat idx.1.1) ?_
        intro ω₁ ω₂ heq
        apply propext
        exact ⟨fun h i => by rw [← heq i.1 i.isLt, h i], fun h i => by rw [heq i.1 i.isLt, h i]⟩

/-- Truncated running time of `.loop e body` under oracle `O` within at most `N` iterations
(`0` otherwise). -/
noncomputable def costLoopLeO {σ : Type} (O : Oracle σ) (N w : ℕ) (p : Program)
    (e : Expr) (body : Stmt) (Q : Outcome → Regs → σ → Assn)
    (st : State) (ds : σ) (hf : Heap) (ω : ℕ → Bool) : ENNReal := by
  classical
  exact if h : ∃ k : ℕ, OEndsAtLoopLe O N w p ω e body Q st ds hf k then (h.choose : ENNReal) else 0

theorem costLoopLeO_eq_nat {N : ℕ} {e : Expr} {body : Stmt} {Q : Outcome → Regs → σ → Assn}
    {st : State} {ds : σ} {hf : Heap} {ω : ℕ → Bool} {k : ℕ}
    (hk : OEndsAtLoopLe O N w p ω e body Q st ds hf k) :
    costLoopLeO O N w p e body Q st ds hf ω = (k : ENNReal) := by
  classical
  unfold costLoopLeO
  rw [dite_eq_left_of_eq_true (eq_true ⟨k, hk⟩)]
  exact congrArg Nat.cast
    (hk.to_oEndsAt.det
      (Exists.choose_spec (⟨k, hk⟩ : ∃ k, OEndsAtLoopLe O N w p ω e body Q st ds hf k)).to_oEndsAt).symm

theorem costLoopLeO_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) (ω : ℕ → Bool) :
    costLoopLeO O N₁ w p e body Q st ds hf ω ≤ costLoopLeO O N₂ w p e body Q st ds hf ω := by
  classical
  by_cases h1 : ∃ k, OEndsAtLoopLe O N₁ w p ω e body Q st ds hf k
  · obtain ⟨k, hk⟩ := h1
    rw [costLoopLeO_eq_nat hk, costLoopLeO_eq_nat (hk.mono hle)]
  · unfold costLoopLeO
    rw [dite_eq_right_of_eq_false (eq_false h1)]
    exact zero_le

theorem dependsOn_costLoopLeO (O : Oracle σ) (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) :
    DependsOn (costLoopLeO O N w p e body Q st ds hf) {i | st.pos ≤ i} := by
  classical
  intro ω₁ ω₂ heq
  by_cases h1 : ∃ k, OEndsAtLoopLe O N w p ω₁ e body Q st ds hf k
  · obtain ⟨k, hk⟩ := h1
    have hk2 := hk.congr_bits_ge fun i hi => (heq i hi).symm
    rw [costLoopLeO_eq_nat hk, costLoopLeO_eq_nat hk2]
  · have h2 : ¬ ∃ k, OEndsAtLoopLe O N w p ω₂ e body Q st ds hf k := fun ⟨k, hk2⟩ =>
      h1 ⟨k, hk2.congr_bits_ge fun i hi => heq i hi⟩
    unfold costLoopLeO
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2)]

@[fun_prop]
theorem measurable_costLoopLeO (O : Oracle σ) (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap) :
    Measurable (costLoopLeO O N w p e body Q st ds hf) := by
  classical
  have heq : costLoopLeO O N w p e body Q st ds hf =
      fun ω => ∑' k : ℕ,
        {ω' | OEndsAtLoopLe O N w p ω' e body Q st ds hf k}.indicator (fun _ => (k : ENNReal)) ω := by
    funext ω
    by_cases h : ∃ k, OEndsAtLoopLe O N w p ω e body Q st ds hf k
    · obtain ⟨k, hk⟩ := h
      rw [costLoopLeO_eq_nat hk, tsum_eq_single k]
      · simp [hk]
      · intro j hj
        have hnot : ¬ OEndsAtLoopLe O N w p ω e body Q st ds hf j := fun hj' =>
          hj (hj'.to_oEndsAt.det hk.to_oEndsAt)
        simp [hnot]
    · unfold costLoopLeO
      rw [dite_eq_right_of_eq_false (eq_false h)]
      symm
      refine ENNReal.tsum_eq_zero.mpr fun k => ?_
      have hnot : ¬ OEndsAtLoopLe O N w p ω e body Q st ds hf k := fun hk => h ⟨k, hk⟩
      simp [hnot]
  rw [heq]
  exact Measurable.tsum fun k =>
    measurable_const.indicator (measurableSet_oEndsAtLoopLe O N e body Q st ds hf k)

/-- Elementary ENNReal algebra for geometric-progress loops: if `q + r ≤ 1`, `p ≤ q`,
`B₁ ≤ B₂`, then `q * B₁ + r * B₂ ≤ p * B₁ + (1 - p) * B₂`. -/
theorem ennreal_weighted_le {p q r B₁ B₂ : ENNReal} (hp1 : p ≤ 1) (hpq : p ≤ q)
    (hqr : q + r ≤ 1) (hB : B₁ ≤ B₂) :
    q * B₁ + r * B₂ ≤ p * B₁ + (1 - p) * B₂ := by
  have hr : r ≤ 1 - q :=
    ENNReal.le_sub_of_add_le_left
      (ne_top_of_le_ne_top ENNReal.one_ne_top (le_trans le_self_add hqr)) hqr
  have h1 : q * B₁ + r * B₂ ≤ q * B₁ + (1 - q) * B₂ :=
    add_le_add_right (mul_le_mul_left hr B₂) _
  refine le_trans h1 ?_
  have hq_le1 : q ≤ 1 := le_trans le_self_add hqr
  have hq_eq : q = p + (q - p) := (add_tsub_cancel_of_le hpq).symm
  have h1p_eq : 1 - p = (q - p) + (1 - q) := by
    have hsum : (q - p + (1 - q)) + p = 1 := by
      rw [add_comm, ← add_assoc, add_tsub_cancel_of_le hpq, add_tsub_cancel_of_le hq_le1]
    exact (ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hp1) hsum).symm
  calc q * B₁ + (1 - q) * B₂
      = (p + (q - p)) * B₁ + (1 - q) * B₂ := by rw [← hq_eq]
    _ = p * B₁ + ((q - p) * B₁ + (1 - q) * B₂) := by rw [add_mul, add_assoc]
    _ ≤ p * B₁ + ((q - p) * B₂ + (1 - q) * B₂) := by gcongr
    _ = p * B₁ + (1 - p) * B₂ := by rw [← add_mul, ← h1p_eq]

/-- **Almost-sure termination of geometric-progress while loops under an oracle** (shared by
`OTriE.loop_geom` and `TriE.loop_geom`): if each iteration from `k > 0` succeeds (reduces `k` or
returns) with probability at least `pProb > 0` and stays at `≤ k` almost surely, then the
probability of not finishing in `≤ N` iterations is at most `(1 - pProb / 2) ^ N * 2 ^ k`. -/
theorem coins_not_oEndsAtLoopLe_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {pProb : ENNReal} (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ ds₀, ∃ v, EvalsToO O.isPriv w ρ (I k ρ ds₀) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ds₀ ≤ Q .normal ρ ds₀ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st ds h hf c, c ≤ 0 → (⌜st.regs = ρ ∧ ds = ds₀⌝ * I k st.regs ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁})) :
    ∀ N k st ds h hf c, c ≤ 0 → I k st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOkO O.isPriv w → WordsOk w st →
      coins {ω | ¬ ∃ c', OEndsAtLoopLe O N w p ω e body Q st ds hf c'} ≤
        (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k := by
  intro N
  induction N with
  | zero =>
    intro k st ds h hf c _ _ _ _ _ _
    calc coins {ω | ¬ ∃ c', OEndsAtLoopLe O 0 w p ω e body Q st ds hf c'}
        ≤ 1 := prob_le_one
      _ = (1 - pProb / 2) ^ 0 * 1 := by simp
      _ ≤ (1 - pProb / 2) ^ 0 * (2 : ENNReal) ^ k := by
          gcongr; exact one_le_pow₀ (by norm_num : (1 : ENNReal) ≤ 2)
  | succ N ih =>
    intro k st ds h hf c hc hIk hd hin hok hw
    obtain ⟨v, hev, hzero, hnz⟩ := hI k st.regs ds
    have hval := hev.eval rfl hIk hok hin.of_union_left
    by_cases hk : k = 0
    · subst hk
      obtain ⟨rfl, hpost⟩ := hzero rfl
      have hall : ∀ ω, ∃ c', OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf c' := fun ω =>
        ⟨e.size + 1, .normal, st, ds, h, .exit (N + 1) _ _ _ _ _ _ _ hval,
          Assn.mul_gc_zero_of_le_zero (hpost h c hIk) hc, hd, hin, hok⟩
      have hempty : {ω | ¬ ∃ c', OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf c'} = ∅ := by
        ext ω; simp [hall ω]
      rw [hempty, measure_empty]; exact zero_le
    · obtain ⟨hv, hstep⟩ := hnz hk
      obtain ⟨hfail0, hsucc_ge⟩ :=
        hstep st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hIk⟩) hd hin hok hw
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      classical
      let R_all := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k' + 1⌝ * I m ρ' ds')
        (fun u => Q (.returned u))
      let R_lt := outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k' + 1⌝ * I m ρ' ds')
        (fun u => Q (.returned u))
      let GoodLt (st₁ : State) (ds₁ : σ) : Prop :=
        ∃ h₁, ((⨆ m, ⌜m < k' + 1⌝ * I m st₁.regs ds₁) * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
          (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w
      let GoodAll (st₁ : State) (ds₁ : σ) : Prop :=
        ∃ h₁, ((⨆ m, ⌜m ≤ k' + 1⌝ * I m st₁.regs ds₁) * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
          (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w
      let τ_lt : (ℕ → Bool) → Option (ℕ × (State × σ)) := fun ω =>
        if h : ∃ x : State × σ, ∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁ ∧
            GoodLt x.1 x.2 then
          some (h.choose.1.pos, h.choose)
        else none
      let τ_eq : (ℕ → Bool) → Option (ℕ × (State × σ)) := fun ω =>
        if h : (∃ x : State × σ, ∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁ ∧
              GoodAll x.1 x.2) ∧
            ¬ (∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁) then
          some (h.1.choose.1.pos, h.1.choose)
        else none
      have hτ_lt_some : ∀ ω q x, τ_lt ω = some (q, x) →
          q = x.1.pos ∧ (∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁) ∧ GoodLt x.1 x.2 := by
        intro ω q x hω
        dsimp only [τ_lt] at hω; split_ifs at hω with h
        simp only [Option.some.injEq, Prod.mk.injEq] at hω
        obtain ⟨rfl, rfl⟩ := hω
        obtain ⟨c₁, hr, hg⟩ := h.choose_spec
        exact ⟨rfl, ⟨c₁, hr⟩, hg⟩
      have hτ_lt : PrefixDetermined τ_lt := by
        intro ω ω' q x hω heq
        obtain ⟨rfl, ⟨c₁, hr⟩, hg⟩ := hτ_lt_some ω q x hω
        have hr' : RunsO O w p ω' body st ds .normal x.1 x.2 c₁ :=
          hr.congr_bits fun i _ hi => heq i hi
        have h' : ∃ y : State × σ, ∃ c₂, RunsO O w p ω' body st ds .normal y.1 y.2 c₂ ∧
            GoodLt y.1 y.2 := ⟨x, c₁, hr', hg⟩
        dsimp only [τ_lt]; rw [dite_eq_left_of_eq_true (eq_true h')]
        obtain ⟨c₂, hr₂, _⟩ := h'.choose_spec
        have hdet := hr₂.det hr'
        have hpeq : h'.choose = x := Prod.ext hdet.2.1 hdet.2.2.1
        rw [hpeq]
      have hτ_eq_some : ∀ ω q x, τ_eq ω = some (q, x) →
          q = x.1.pos ∧ (∃ c₁, RunsO O w p ω body st ds .normal x.1 x.2 c₁) ∧ GoodAll x.1 x.2 ∧
            ¬ (∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁) := by
        intro ω q x hω
        dsimp only [τ_eq] at hω; split_ifs at hω with h
        simp only [Option.some.injEq, Prod.mk.injEq] at hω
        obtain ⟨rfl, rfl⟩ := hω
        obtain ⟨c₁, hr, hg⟩ := h.1.choose_spec
        exact ⟨rfl, ⟨c₁, hr⟩, hg, h.2⟩
      have hτ_eq : PrefixDetermined τ_eq := by
        intro ω ω' q x hω heq
        obtain ⟨rfl, ⟨c₁, hr⟩, hg, hnot⟩ := hτ_eq_some ω q x hω
        have hr' : RunsO O w p ω' body st ds .normal x.1 x.2 c₁ :=
          hr.congr_bits fun i _ hi => heq i hi
        have hnot' : ¬ ∃ c₂, OEndsAt O w p ω' body R_lt st ds hf c₂ := by
          rintro ⟨c₂, o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩
          obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'.det hr₂
          exact hnot ⟨c₁, .normal, x.1, x.2, h₂, hr, hq₂, hd₂, hin₂, hok₂⟩
        have h' : (∃ y : State × σ, ∃ c₂, RunsO O w p ω' body st ds .normal y.1 y.2 c₂ ∧
              GoodAll y.1 y.2) ∧
            ¬ (∃ c₂, OEndsAt O w p ω' body R_lt st ds hf c₂) := ⟨⟨x, c₁, hr', hg⟩, hnot'⟩
        dsimp only [τ_eq]; rw [dite_eq_left_of_eq_true (eq_true h')]
        obtain ⟨c₂, hr₂, _⟩ := h'.1.choose_spec
        have hdet := hr₂.det hr'
        have hpeq : h'.1.choose = x := Prod.ext hdet.2.1 hdet.2.2.1
        rw [hpeq]
      let E : ℕ → State × σ → Set (ℕ → Bool) := fun q x =>
        {ω | q ≤ x.1.pos ∧ ¬ ∃ c', OEndsAtLoopLe O N w p ω e body Q x.1 x.2 hf c'}
      have hE_dep : ∀ q x, DependsOn (E q x) {i | q ≤ i} := by
        intro q x ω₁ ω₂ heq
        apply propext
        constructor
        · rintro ⟨hq, hno⟩
          exact ⟨hq, fun ⟨c', hc'⟩ =>
            hno ⟨c', hc'.congr_bits_ge fun i hi => heq i (le_trans hq hi)⟩⟩
        · rintro ⟨hq, hno⟩
          exact ⟨hq, fun ⟨c', hc'⟩ =>
            hno ⟨c', hc'.congr_bits_ge fun i hi => (heq i (le_trans hq hi)).symm⟩⟩
      have hE_lt : ∀ ω q x, τ_lt ω = some (q, x) →
          coins (E q x) ≤ (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k' := by
        intro ω q x hω
        obtain ⟨_, ⟨c₁, hr⟩, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_lt_some ω q x hω
        obtain ⟨h_i, h_g, c_i, c_g, hd_ig, rfl, hcsum, hsup, hcg⟩ := hq₁
        obtain ⟨m, hm⟩ := (Assn.iSup_apply _ _ _).mp hsup
        obtain ⟨hmlt, hIm⟩ := Assn.pure_mul_apply.mp hm
        have hci : c_i ≤ 0 := by have : 0 ≤ c_g := hcg; omega
        rw [Heap.disjoint_union_left] at hd₁
        rw [Heap.union_assoc] at hin₁
        rw [Heap.addrOkO_union] at hok₁
        have hsub : E q x ⊆
            {ω' | ¬ ∃ c', OEndsAtLoopLe O N w p ω' e body Q x.1 x.2 (h_g.union hf) c'} := by
          intro ω' hω' ⟨c', hc'⟩
          obtain ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hc'
          rw [Heap.disjoint_union_right] at hd₂
          refine hω'.2 ⟨c', o₂, st₂, ds₂, h₂.union h_g, hr₂, ?_,
            Heap.disjoint_union_left.mpr ⟨hd₂.2, hd₁.2⟩, by rwa [Heap.union_assoc],
            Heap.addrOkO_union.mpr ⟨hok₂, hok₁.2⟩⟩
          rw [← Assn.mul_gc_mul_gc]
          exact Assn.mul_intro hd₂.1 hq₂ (show Assn.gc h_g 0 from le_rfl)
        refine le_trans (measure_mono hsub) (le_trans (ih m x.1 x.2 h_i (h_g.union hf) c_i hci hIm
          (Heap.disjoint_union_right.mpr ⟨hd_ig, hd₁.1⟩) hin₁ hok₁.1 (RunsO.wordsOk hr hw).1) ?_)
        gcongr
        · norm_num
        · omega
      have hE_eq : ∀ ω q x, τ_eq ω = some (q, x) →
          coins (E q x) ≤ (1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1) := by
        intro ω q x hω
        obtain ⟨_, ⟨c₁, hr⟩, ⟨h₁, hq₁, hd₁, hin₁, hok₁⟩, _⟩ := hτ_eq_some ω q x hω
        obtain ⟨h_i, h_g, c_i, c_g, hd_ig, rfl, hcsum, hsup, hcg⟩ := hq₁
        obtain ⟨m, hm⟩ := (Assn.iSup_apply _ _ _).mp hsup
        obtain ⟨hmle, hIm⟩ := Assn.pure_mul_apply.mp hm
        have hci : c_i ≤ 0 := by have : 0 ≤ c_g := hcg; omega
        rw [Heap.disjoint_union_left] at hd₁
        rw [Heap.union_assoc] at hin₁
        rw [Heap.addrOkO_union] at hok₁
        have hsub : E q x ⊆
            {ω' | ¬ ∃ c', OEndsAtLoopLe O N w p ω' e body Q x.1 x.2 (h_g.union hf) c'} := by
          intro ω' hω' ⟨c', hc'⟩
          obtain ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hc'
          rw [Heap.disjoint_union_right] at hd₂
          refine hω'.2 ⟨c', o₂, st₂, ds₂, h₂.union h_g, hr₂, ?_,
            Heap.disjoint_union_left.mpr ⟨hd₂.2, hd₁.2⟩, by rwa [Heap.union_assoc],
            Heap.addrOkO_union.mpr ⟨hok₂, hok₁.2⟩⟩
          rw [← Assn.mul_gc_mul_gc]
          exact Assn.mul_intro hd₂.1 hq₂ (show Assn.gc h_g 0 from le_rfl)
        refine le_trans (measure_mono hsub) (le_trans (ih m x.1 x.2 h_i (h_g.union hf) c_i hci hIm
          (Heap.disjoint_union_right.mpr ⟨hd_ig, hd₁.1⟩) hin₁ hok₁.1 (RunsO.wordsOk hr hw).1) ?_)
        gcongr
        · norm_num
      have hsub_fail : {ω | ¬ ∃ c', OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf c'} ⊆
          {ω | ¬ ∃ c₁, OEndsAt O w p ω body R_all st ds hf c₁} ∪
          ({ω | ∃ q x, τ_lt ω = some (q, x) ∧ ω ∈ E q x} ∪
           {ω | ∃ q x, τ_eq ω = some (q, x) ∧ ω ∈ E q x}) := by
        intro ω hω
        by_cases hall : ∃ c₁, OEndsAt O w p ω body R_all st ds hf c₁
        · right
          obtain ⟨c₁, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hall
          cases o₁ with
          | returned u =>
            exfalso
            exact hω ⟨e.size + c₁ + 1, .returned u, st₁, ds₁, h₁,
              .ret N _ _ _ _ _ _ _ _ _ v u c₁ hval hv hr₁, hq₁, hd₁, hin₁, hok₁⟩
          | normal =>
            have hnotN : ¬ ∃ c₂, OEndsAtLoopLe O N w p ω e body Q st₁ ds₁ hf c₂ := by
              rintro ⟨c₂, o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩
              exact hω ⟨e.size + c₁ + c₂ + 1, o₂, st₂, ds₂, h₂,
                .step N _ _ _ _ _ _ st₁ _ _ ds₁ _ _ v c₁ c₂ hval hv hr₁ hr₂,
                hq₂, hd₂, hin₂, hok₂⟩
            by_cases hlt : ∃ c₁', OEndsAt O w p ω body R_lt st ds hf c₁'
            · left
              obtain ⟨c₁', o₁', st₁', ds₁', h₁', hr₁', hq₁', hd₁', hin₁', hok₁'⟩ := hlt
              obtain ⟨rfl, rfl, rfl, rfl⟩ := hr₁.det hr₁'
              have hglt : GoodLt st₁ ds₁ := ⟨h₁', hq₁', hd₁', hin₁', hok₁'⟩
              have hτw : τ_lt ω = some (st₁.pos, (st₁, ds₁)) := by
                have hex : ∃ y : State × σ, ∃ c₂,
                    RunsO O w p ω body st ds .normal y.1 y.2 c₂ ∧ GoodLt y.1 y.2 :=
                  ⟨(st₁, ds₁), c₁, hr₁, hglt⟩
                dsimp only [τ_lt]; rw [dite_eq_left_of_eq_true (eq_true hex)]
                obtain ⟨c₂, hr₂, _⟩ := hex.choose_spec
                have hdet := hr₂.det hr₁
                have hpeq : hex.choose = (st₁, ds₁) := Prod.ext hdet.2.1 hdet.2.2.1
                rw [hpeq]
              exact ⟨st₁.pos, (st₁, ds₁), hτw, le_rfl, hnotN⟩
            · right
              have hgall : GoodAll st₁ ds₁ := ⟨h₁, hq₁, hd₁, hin₁, hok₁⟩
              have hτw : τ_eq ω = some (st₁.pos, (st₁, ds₁)) := by
                have hex : (∃ y : State × σ, ∃ c₂,
                      RunsO O w p ω body st ds .normal y.1 y.2 c₂ ∧ GoodAll y.1 y.2) ∧
                    ¬ ∃ c₁', OEndsAt O w p ω body R_lt st ds hf c₁' :=
                  ⟨⟨(st₁, ds₁), c₁, hr₁, hgall⟩, hlt⟩
                dsimp only [τ_eq]; rw [dite_eq_left_of_eq_true (eq_true hex)]
                obtain ⟨c₂, hr₂, _⟩ := hex.1.choose_spec
                have hdet := hr₂.det hr₁
                have hpeq : hex.1.choose = (st₁, ds₁) := Prod.ext hdet.2.1 hdet.2.2.1
                rw [hpeq]
              exact ⟨st₁.pos, (st₁, ds₁), hτw, le_rfl, hnotN⟩
        · exact Or.inl hall
      let S_lt := {ω | ∃ c₁, OEndsAt O w p ω body R_lt st ds hf c₁}
      have hS_lt_meas : MeasurableSet S_lt := by
        have : S_lt = ⋃ c₁ : ℕ, {ω | OEndsAt O w p ω body R_lt st ds hf c₁} := by
          ext ω; simp [S_lt]
        rw [this]; exact MeasurableSet.iUnion fun c₁ => measurableSet_oEndsAt O body R_lt st ds hf c₁
      have hsub_lt : {ω | (τ_lt ω).isSome} ⊆ S_lt := by
        intro ω hω
        rcases Option.isSome_iff_exists.mp hω with ⟨⟨q, x⟩, hq⟩
        obtain ⟨_, ⟨c₁, hr⟩, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_lt_some ω q x hq
        exact ⟨c₁, .normal, x.1, x.2, h₁, hr, hq₁, hd₁, hin₁, hok₁⟩
      have hsub_eq : {ω | (τ_eq ω).isSome} ⊆ S_ltᶜ := by
        intro ω hω
        rcases Option.isSome_iff_exists.mp hω with ⟨⟨q, x⟩, hq⟩
        exact (hτ_eq_some ω q x hq).2.2.2
      have hsum1 : coins S_lt + coins {ω | (τ_eq ω).isSome} ≤ 1 := by
        calc coins S_lt + coins {ω | (τ_eq ω).isSome}
            ≤ coins S_lt + coins S_ltᶜ := add_le_add_right (measure_mono hsub_eq) _
          _ = coins Set.univ := measure_add_measure_compl hS_lt_meas
          _ = 1 := measure_univ
      have hmul_lt := coins_fresh_bits_mul τ_lt hτ_lt E hE_dep hE_lt
      have hmul_eq := coins_fresh_bits_mul τ_eq hτ_eq E hE_dep hE_eq
      have hB_le : (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k' ≤
          (1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1) := by gcongr; norm_num; omega
      calc coins {ω | ¬ ∃ c', OEndsAtLoopLe O (N + 1) w p ω e body Q st ds hf c'}
          ≤ coins {ω | ¬ ∃ c₁, OEndsAt O w p ω body R_all st ds hf c₁} +
              (coins {ω | ∃ q x, τ_lt ω = some (q, x) ∧ ω ∈ E q x} +
               coins {ω | ∃ q x, τ_eq ω = some (q, x) ∧ ω ∈ E q x}) :=
            le_trans (measure_mono hsub_fail)
              (le_trans (measure_union_le _ _) (add_le_add_right (measure_union_le _ _) _))
        _ ≤ 0 + (coins {ω | (τ_lt ω).isSome} * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') +
              coins {ω | (τ_eq ω).isSome} * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1))) := by
            rw [hfail0]; exact add_le_add_right (add_le_add hmul_lt hmul_eq) 0
        _ ≤ coins S_lt * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') +
              coins {ω | (τ_eq ω).isSome} * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1)) := by
            rw [zero_add]; gcongr
        _ ≤ pProb * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') +
              (1 - pProb) * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1)) :=
            ennreal_weighted_le hp1 hsucc_ge hsum1 hB_le
        _ = (1 - pProb / 2) ^ (N + 1) * (2 : ENNReal) ^ (k' + 1) := by
            have hpow : (2 : ENNReal) ^ (k' + 1) = 2 * (2 : ENNReal) ^ k' := by
              rw [pow_succ, mul_comm]
            have h2ne0 : (2 : ENNReal) ≠ 0 := by norm_num
            have h2netop : (2 : ENNReal) ≠ ⊤ := by norm_num
            have hp_ne_top : pProb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hp1
            have hhalf_le : pProb / 2 ≤ 1 :=
              ENNReal.div_le_of_le_mul (le_trans hp1 (by norm_num : (1 : ENNReal) ≤ 1 * 2))
            have hcoeff : pProb + (1 - pProb) * 2 = (1 - pProb / 2) * 2 := by
              have h1 : pProb + (pProb + (1 - pProb) * 2) = 2 := by
                calc pProb + (pProb + (1 - pProb) * 2)
                    = pProb * 2 + (1 - pProb) * 2 := by rw [mul_two]; ring
                  _ = (pProb + (1 - pProb)) * 2 := (add_mul _ _ _).symm
                  _ = 1 * 2 := by rw [add_tsub_cancel_of_le hp1]
                  _ = 2 := one_mul 2
              have h2 : pProb + (1 - pProb / 2) * 2 = 2 := by
                calc pProb + (1 - pProb / 2) * 2
                    = (pProb / 2) * 2 + (1 - pProb / 2) * 2 := by
                        rw [ENNReal.div_mul_cancel h2ne0 h2netop]
                  _ = (pProb / 2 + (1 - pProb / 2)) * 2 := (add_mul _ _ _).symm
                  _ = 1 * 2 := by rw [add_tsub_cancel_of_le hhalf_le]
                  _ = 2 := one_mul 2
              exact (ENNReal.add_right_inj hp_ne_top).mp (h1.trans h2.symm)
            calc pProb * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') +
                  (1 - pProb) * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ (k' + 1))
                = (pProb + (1 - pProb) * 2) * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') := by
                  rw [hpow]; ring
              _ = ((1 - pProb / 2) * 2) * ((1 - pProb / 2) ^ N * (2 : ENNReal) ^ k') := by
                  rw [hcoeff]
              _ = (1 - pProb / 2) ^ (N + 1) * (2 : ENNReal) ^ (k' + 1) := by
                  rw [pow_succ, hpow]; ring

/-- Corollary: a geometric-progress while loop under oracle `O` with `pProb > 0` terminates
almost surely. -/
theorem coins_not_oEndsAt_loop_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {pProb : ENNReal} (hp0 : pProb ≠ 0) (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ ds₀, ∃ v, EvalsToO O.isPriv w ρ (I k ρ ds₀) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ds₀ ≤ Q .normal ρ ds₀ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st ds h hf c, c ≤ 0 → (⌜st.regs = ρ ∧ ds = ds₀⌝ * I k st.regs ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m ≤ k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ m, ⌜m < k⌝ * I m ρ' ds')
              fun u => Q (.returned u)) st ds hf c₁})) :
    ∀ k st ds h hf c, c ≤ 0 → I k st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOkO O.isPriv w → WordsOk w st →
      coins {ω | ¬ ∃ c', OEndsAt O w p ω (.loop e body) Q st ds hf c'} = 0 := by
  intro k st ds h hf c hc hIk hd hin hok hw
  refine le_antisymm ?_ zero_le
  have hleN : ∀ N : ℕ, coins {ω | ¬ ∃ c', OEndsAt O w p ω (.loop e body) Q st ds hf c'} ≤
      (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k := fun N => by
    have hsub : {ω | ¬ ∃ c', OEndsAt O w p ω (.loop e body) Q st ds hf c'} ⊆
        {ω | ¬ ∃ c', OEndsAtLoopLe O N w p ω e body Q st ds hf c'} := fun ω hω ⟨c', hc'⟩ =>
      hω ⟨c', hc'.to_oEndsAt⟩
    exact le_trans (measure_mono hsub)
      (coins_not_oEndsAtLoopLe_geom I hp1 hI N k st ds h hf c hc hIk hd hin hok hw)
  have hlt1 : 1 - pProb / 2 < 1 := by
    have hpos : 0 < pProb / 2 := ENNReal.div_pos hp0 (by norm_num)
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have htend : Filter.Tendsto (fun N => (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Or.inr (by simp : (2 : ENNReal) ^ k ≠ ⊤))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hleN)

end OTriE

end Vizing
