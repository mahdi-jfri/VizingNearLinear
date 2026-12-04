module

public import Vizing.Prob.Expect
public import Vizing.Prob.OLoopBase

/-!
# Bounded-iteration loop semantics and almost-sure termination

This file specializes the oracle-parametric bounded-iteration loop semantics of
`Vizing/Prob/OLoopBase.lean` to `Oracle.none`:

* `RunsLoopLe N`, `EndsAtLoopLe N`, `costLoopLe N`: runs of `.loop e body` executing at most
  `N` turns of `body`, equivalent to `RunsLoopLeO Oracle.none`, `OEndsAtLoopLe Oracle.none`,
  `costLoopLeO Oracle.none`.
* `ennreal_weighted_le`: elementary weighted-average inequality on `ENNReal`.
* `coins_not_endsAtLoopLe_geom` and `coins_not_endsAt_loop_geom`: derived from `OTriE`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace TriE

variable {w : ℕ} {p : Program}

/-! ### Bounded-iteration loop semantics -/

/-- `RunsLoopLe N w p ω e body st o st' k`: `.loop e body` terminates in at most `N` executions
of `body` with outcome `o`, final state `st'`, and step count `k`. -/
inductive RunsLoopLe : ℕ → ℕ → Program → (ℕ → Bool) → Expr → Stmt → State → Outcome → State → ℕ → Prop
  | exit (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt) (st : State)
      (he : e.eval w st = some 0) :
      RunsLoopLe N w p ω e body st .normal st (e.size + 1)
  | ret (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt) (st st₁ : State)
      (v u c₁ : ℕ) (he : e.eval w st = some v) (hv : v ≠ 0)
      (hbody : Runs w p ω body st (.returned u) st₁ c₁) :
      RunsLoopLe (N + 1) w p ω e body st (.returned u) st₁ (e.size + c₁ + 1)
  | step (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt) (st st₁ st₂ : State)
      (o : Outcome) (v c₁ c₂ : ℕ) (he : e.eval w st = some v) (hv : v ≠ 0)
      (hbody : Runs w p ω body st .normal st₁ c₁)
      (hrest : RunsLoopLe N w p ω e body st₁ o st₂ c₂) :
      RunsLoopLe (N + 1) w p ω e body st o st₂ (e.size + c₁ + c₂ + 1)

theorem runsLoopLeO_none_iff {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {o : Outcome} {k : ℕ} :
    OTriE.RunsLoopLeO Oracle.none N w p ω e body st () o st' () k ↔
      RunsLoopLe N w p ω e body st o st' k := by
  constructor
  · suffices ∀ {ds ds' : Unit}, OTriE.RunsLoopLeO Oracle.none N w p ω e body st ds o st' ds' k →
        RunsLoopLe N w p ω e body st o st' k from this
    intro ds ds' h'
    induction h' with
    | exit N _ _ _ _ _ _ _ he =>
      rw [Oracle.none_isPriv, Expr.evalOut_false] at he
      exact .exit N _ _ _ _ _ _ he
    | ret N _ _ _ _ _ _ _ _ _ v u c₁ he hv hb =>
      rw [Oracle.none_isPriv, Expr.evalOut_false] at he
      exact .ret N _ _ _ _ _ _ _ v u c₁ he hv (runsO_none_iff.mp hb)
    | step N _ _ _ _ _ _ st₁ _ _ _ _ _ v c₁ c₂ he hv hb _ ih =>
      rw [Oracle.none_isPriv, Expr.evalOut_false] at he
      exact .step N _ _ _ _ _ _ st₁ _ _ v c₁ c₂ he hv (runsO_none_iff.mp hb) ih
  · intro h
    induction h with
    | exit N _ _ _ _ _ _ he =>
      exact .exit N _ _ _ _ _ _ () (by rwa [Oracle.none_isPriv, Expr.evalOut_false])
    | ret N _ _ _ _ _ _ _ v u c₁ he hv hb =>
      exact .ret N _ _ _ _ _ _ _ () () v u c₁
        (by rwa [Oracle.none_isPriv, Expr.evalOut_false]) hv (runsO_none_iff.mpr hb)
    | step N _ _ _ _ _ _ st₁ _ _ v c₁ c₂ he hv hb _ ih =>
      exact .step N _ _ _ _ _ _ st₁ _ () () () _ v c₁ c₂
        (by rwa [Oracle.none_isPriv, Expr.evalOut_false]) hv (runsO_none_iff.mpr hb) ih

theorem RunsLoopLe.to_runs {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {o : Outcome} {k : ℕ}
    (h : RunsLoopLe N w p ω e body st o st' k) :
    Runs w p ω (.loop e body) st o st' k :=
  runsO_none_iff.mp (runsLoopLeO_none_iff.mpr h).to_runsO

theorem RunsLoopLe.mono {N₁ N₂ : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {o : Outcome} {k : ℕ}
    (h : RunsLoopLe N₁ w p ω e body st o st' k) (hle : N₁ ≤ N₂) :
    RunsLoopLe N₂ w p ω e body st o st' k :=
  runsLoopLeO_none_iff.mp ((runsLoopLeO_none_iff.mpr h).mono hle)

theorem RunsLoopLe.of_runs {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {st st' : State} {o : Outcome} {k : ℕ}
    (h : Runs w p ω (.loop e body) st o st' k) :
    ∃ N, RunsLoopLe N w p ω e body st o st' k := by
  obtain ⟨N, hN⟩ := OTriE.RunsLoopLeO.of_runsO (runsO_none_iff.mpr h)
  exact ⟨N, runsLoopLeO_none_iff.mp hN⟩

theorem RunsLoopLe.congr_bits_ge {N : ℕ} {e : Expr} {body : Stmt} {ω ω' : ℕ → Bool}
    {st st' : State} {o : Outcome} {k : ℕ}
    (h : RunsLoopLe N w p ω e body st o st' k)
    (heq : ∀ i, st.pos ≤ i → ω' i = ω i) :
    RunsLoopLe N w p ω' e body st o st' k :=
  runsLoopLeO_none_iff.mp ((runsLoopLeO_none_iff.mpr h).congr_bits_ge heq)

/-- Good termination of `.loop e body` within at most `N` iterations. -/
def EndsAtLoopLe (N w : ℕ) (p : Program) (ω : ℕ → Bool) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) (k : ℕ) : Prop :=
  ∃ o st' h', RunsLoopLe N w p ω e body st o st' k ∧ (Q o st'.regs * Assn.gc) h' 0 ∧
    h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w

theorem oEndsAtLoopLe_none_iff {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {Q : Outcome → Regs → Assn} {st : State} {hf : Heap} {k : ℕ} :
    OTriE.OEndsAtLoopLe Oracle.none N w p ω e body (fun o ρ _ => Q o ρ) st () hf k ↔
      EndsAtLoopLe N w p ω e body Q st hf k := by
  constructor
  · rintro ⟨o, st', ⟨⟩, h', hr, hq, hd, hin, hok⟩
    exact ⟨o, st', h', runsLoopLeO_none_iff.mp hr, hq, hd, hin, hok.addrOk⟩
  · rintro ⟨o, st', h', hr, hq, hd, hin, hok⟩
    exact ⟨o, st', (), h', runsLoopLeO_none_iff.mpr hr, hq, hd, hin,
      fun a v ha => ⟨hok a v ha, rfl⟩⟩

theorem EndsAtLoopLe.to_endsAt {N : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {Q : Outcome → Regs → Assn} {st : State} {hf : Heap} {k : ℕ}
    (h : EndsAtLoopLe N w p ω e body Q st hf k) :
    EndsAt w p ω (.loop e body) Q st hf k :=
  oEndsAt_none_iff.mp (oEndsAtLoopLe_none_iff.mpr h).to_oEndsAt

theorem EndsAtLoopLe.mono {N₁ N₂ : ℕ} {e : Expr} {body : Stmt} {ω : ℕ → Bool}
    {Q : Outcome → Regs → Assn} {st : State} {hf : Heap} {k : ℕ}
    (h : EndsAtLoopLe N₁ w p ω e body Q st hf k) (hle : N₁ ≤ N₂) :
    EndsAtLoopLe N₂ w p ω e body Q st hf k :=
  oEndsAtLoopLe_none_iff.mp ((oEndsAtLoopLe_none_iff.mpr h).mono hle)

theorem EndsAtLoopLe.congr_bits_ge {N : ℕ} {e : Expr} {body : Stmt} {ω ω' : ℕ → Bool}
    {Q : Outcome → Regs → Assn} {st : State} {hf : Heap} {k : ℕ}
    (h : EndsAtLoopLe N w p ω e body Q st hf k) (heq : ∀ i, st.pos ≤ i → ω' i = ω i) :
    EndsAtLoopLe N w p ω' e body Q st hf k :=
  oEndsAtLoopLe_none_iff.mp ((oEndsAtLoopLe_none_iff.mpr h).congr_bits_ge heq)

theorem measurableSet_endsAtLoopLe (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) (k : ℕ) :
    MeasurableSet {ω | EndsAtLoopLe N w p ω e body Q st hf k} := by
  have heq : {ω | EndsAtLoopLe N w p ω e body Q st hf k} =
      {ω | OTriE.OEndsAtLoopLe Oracle.none N w p ω e body (fun o ρ _ => Q o ρ) st () hf k} := by
    ext ω; exact oEndsAtLoopLe_none_iff.symm
  rw [heq]
  exact OTriE.measurableSet_oEndsAtLoopLe Oracle.none N e body (fun o ρ _ => Q o ρ) st () hf k

/-- Truncated running time of `.loop e body` within at most `N` iterations (`0` otherwise). -/
noncomputable def costLoopLe (N w : ℕ) (p : Program) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) (ω : ℕ → Bool) : ENNReal := by
  classical
  exact if h : ∃ k : ℕ, EndsAtLoopLe N w p ω e body Q st hf k then (h.choose : ENNReal) else 0

theorem costLoopLeO_none (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) (ω : ℕ → Bool) :
    OTriE.costLoopLeO Oracle.none N w p e body (fun o ρ _ => Q o ρ) st () hf ω =
      costLoopLe N w p e body Q st hf ω := by
  classical
  by_cases h : ∃ k, EndsAtLoopLe N w p ω e body Q st hf k
  · obtain ⟨k, hk⟩ := h
    rw [OTriE.costLoopLeO_eq_nat (oEndsAtLoopLe_none_iff.mpr hk)]
    unfold costLoopLe
    rw [dite_eq_left_of_eq_true (eq_true ⟨k, hk⟩)]
    exact congrArg Nat.cast
      (hk.to_endsAt.det
        (Exists.choose_spec (⟨k, hk⟩ : ∃ k, EndsAtLoopLe N w p ω e body Q st hf k)).to_endsAt)
  · have hO : ¬ ∃ k, OTriE.OEndsAtLoopLe Oracle.none N w p ω e body (fun o ρ _ => Q o ρ) st () hf k :=
      fun ⟨k, hk⟩ => h ⟨k, oEndsAtLoopLe_none_iff.mp hk⟩
    unfold OTriE.costLoopLeO costLoopLe
    rw [dite_eq_right_of_eq_false (eq_false hO), dite_eq_right_of_eq_false (eq_false h)]

theorem costLoopLe_eq_nat {N : ℕ} {e : Expr} {body : Stmt} {Q : Outcome → Regs → Assn}
    {st : State} {hf : Heap} {ω : ℕ → Bool} {k : ℕ}
    (hk : EndsAtLoopLe N w p ω e body Q st hf k) :
    costLoopLe N w p e body Q st hf ω = (k : ENNReal) := by
  rw [← costLoopLeO_none]
  exact OTriE.costLoopLeO_eq_nat (oEndsAtLoopLe_none_iff.mpr hk)

theorem costLoopLe_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) (ω : ℕ → Bool) :
    costLoopLe N₁ w p e body Q st hf ω ≤ costLoopLe N₂ w p e body Q st hf ω := by
  simp only [← costLoopLeO_none]
  exact OTriE.costLoopLeO_mono hle e body (fun o ρ _ => Q o ρ) st () hf ω

theorem dependsOn_costLoopLe (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) :
    DependsOn (costLoopLe N w p e body Q st hf) {i | st.pos ≤ i} := by
  have heq : costLoopLe N w p e body Q st hf =
      OTriE.costLoopLeO Oracle.none N w p e body (fun o ρ _ => Q o ρ) st () hf :=
    funext fun ω => (costLoopLeO_none N e body Q st hf ω).symm
  rw [heq]
  exact OTriE.dependsOn_costLoopLeO Oracle.none N e body (fun o ρ _ => Q o ρ) st () hf

@[fun_prop]
theorem measurable_costLoopLe (N : ℕ) (e : Expr) (body : Stmt)
    (Q : Outcome → Regs → Assn) (st : State) (hf : Heap) :
    Measurable (costLoopLe N w p e body Q st hf) := by
  have heq : costLoopLe N w p e body Q st hf =
      OTriE.costLoopLeO Oracle.none N w p e body (fun o ρ _ => Q o ρ) st () hf :=
    funext fun ω => (costLoopLeO_none N e body Q st hf ω).symm
  rw [heq]
  exact OTriE.measurable_costLoopLeO Oracle.none N e body (fun o ρ _ => Q o ρ) st () hf

/-- Elementary ENNReal algebra for geometric-progress loops: if `q + r ≤ 1`, `p ≤ q`,
`B₁ ≤ B₂`, then `q * B₁ + r * B₂ ≤ p * B₁ + (1 - p) * B₂`. -/
theorem ennreal_weighted_le {p q r B₁ B₂ : ENNReal} (hp1 : p ≤ 1) (hpq : p ≤ q)
    (hqr : q + r ≤ 1) (hB : B₁ ≤ B₂) :
    q * B₁ + r * B₂ ≤ p * B₁ + (1 - p) * B₂ :=
  OTriE.ennreal_weighted_le hp1 hpq hqr hB

/-- **Almost-sure termination of geometric-progress while loops** (shared by `TriE.loop_geom` and
`TriE.loop_geom`): if each iteration from `k > 0` succeeds (reduces `k` or returns) with
probability at least `pProb > 0` and stays at `≤ k` almost surely, then the probability of not
finishing in `≤ N` iterations is at most `(1 - pProb / 2) ^ N * 2 ^ k`, and hence the loop
terminates almost surely. -/
theorem coins_not_endsAtLoopLe_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {pProb : ENNReal} (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ, ∃ v, EvalsTo w ρ (I k ρ) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ≤ Q .normal ρ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I k st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ m, ⌜m ≤ k⌝ * I m ρ') fun u => Q (.returned u)) st hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ m, ⌜m < k⌝ * I m ρ') fun u => Q (.returned u)) st hf c₁})) :
    ∀ N k st h hf c, c ≤ 0 → I k st.regs h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOk w → WordsOk w st →
      coins {ω | ¬ ∃ c', EndsAtLoopLe N w p ω e body Q st hf c'} ≤
        (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k := by
  intro N k st h hf c hc hIk hd hin hok hw
  have hI' : ∀ k ρ (_ : Unit), ∃ v, EvalsToO Oracle.none.isPriv w ρ (I k ρ) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ≤ Q .normal ρ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st (_ : Unit) h hf c, c ≤ 0 → (⌜st.regs = ρ ∧ () = ()⌝ * I k st.regs) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO Oracle.none.isPriv w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, OEndsAt Oracle.none w p ω body
            (outcomePostO (fun ρ' _ => ⨆ m, ⌜m ≤ k⌝ * I m ρ')
              fun u ρ' _ => Q (.returned u) ρ') st () hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, OEndsAt Oracle.none w p ω body
            (outcomePostO (fun ρ' _ => ⨆ m, ⌜m < k⌝ * I m ρ')
              fun u ρ' _ => Q (.returned u) ρ') st () hf c₁}) := by
    intro k ρ ⟨⟩
    obtain ⟨v, hev, hz, hnz⟩ := hI k ρ
    refine ⟨v, fun st h c hρ hP _ hin => by
      rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hP hin, hz, fun hk => ?_⟩
    obtain ⟨hv, hstep⟩ := hnz hk
    refine ⟨hv, fun st ⟨⟩ h hf c hc hP hd hin hok hw => ?_⟩
    obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
    have ⟨h1, h2⟩ := hstep st h hf c hc (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd hin hok.addrOk hw
    have heq1 : ∀ (R : Regs → Assn),
        {ω | ∃ c₁, OEndsAt Oracle.none w p ω body
          (outcomePostO (fun ρ' _ => R ρ') fun u ρ' _ => Q (.returned u) ρ') st () hf c₁} =
        {ω | ∃ c₁, EndsAt w p ω body
          (outcomePost R fun u => Q (.returned u)) st hf c₁} := fun R => by
      ext ω
      refine exists_congr fun c₁ => ?_
      have hpost : outcomePostO (fun ρ' (_ : Unit) => R ρ') (fun u ρ' _ => Q (.returned u) ρ') =
          fun o ρ _ => outcomePost R (fun u => Q (.returned u)) o ρ := by
        funext o ρ _; cases o <;> rfl
      rw [hpost]; exact oEndsAt_none_iff
    have heq0 : {ω | ¬ ∃ c₁, OEndsAt Oracle.none w p ω body
          (outcomePostO (fun ρ' _ => ⨆ m, ⌜m ≤ k⌝ * I m ρ')
            fun u ρ' _ => Q (.returned u) ρ') st () hf c₁} =
        {ω | ¬ ∃ c₁, EndsAt w p ω body
          (outcomePost (fun ρ' => ⨆ m, ⌜m ≤ k⌝ * I m ρ')
            fun u => Q (.returned u)) st hf c₁} := by
      have := heq1 (fun ρ' => ⨆ m, ⌜m ≤ k⌝ * I m ρ')
      ext ω; exact not_congr (Set.ext_iff.mp this ω)
    rw [heq0, heq1]
    exact ⟨h1, h2⟩
  have hO := OTriE.coins_not_oEndsAtLoopLe_geom (O := Oracle.none) (fun k ρ _ => I k ρ)
    (Q := fun o ρ _ => Q o ρ) hp1 hI' N k st () h hf c hc hIk hd hin
    (fun a v ha => ⟨hok a v ha, rfl⟩) hw
  have heq : {ω | ¬ ∃ c', EndsAtLoopLe N w p ω e body Q st hf c'} =
      {ω | ¬ ∃ c', OTriE.OEndsAtLoopLe Oracle.none N w p ω e body
        (fun o ρ _ => Q o ρ) st () hf c'} := by
    ext ω; exact not_congr (exists_congr fun _ => oEndsAtLoopLe_none_iff.symm)
  rwa [heq]

/-- Corollary: a geometric-progress while loop with `pProb > 0` terminates almost surely. -/
theorem coins_not_endsAt_loop_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {pProb : ENNReal} (hp0 : pProb ≠ 0) (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ, ∃ v, EvalsTo w ρ (I k ρ) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ≤ Q .normal ρ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I k st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          coins {ω | ¬ ∃ c₁, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ m, ⌜m ≤ k⌝ * I m ρ') fun u => Q (.returned u)) st hf c₁} = 0 ∧
          pProb ≤ coins {ω | ∃ c₁, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ m, ⌜m < k⌝ * I m ρ') fun u => Q (.returned u)) st hf c₁})) :
    ∀ k st h hf c, c ≤ 0 → I k st.regs h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOk w → WordsOk w st →
      coins {ω | ¬ ∃ c', EndsAt w p ω (.loop e body) Q st hf c'} = 0 := by
  intro k st h hf c hc hIk hd hin hok hw
  refine le_antisymm ?_ zero_le
  have hleN : ∀ N : ℕ, coins {ω | ¬ ∃ c', EndsAt w p ω (.loop e body) Q st hf c'} ≤
      (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k := fun N => by
    have hsub : {ω | ¬ ∃ c', EndsAt w p ω (.loop e body) Q st hf c'} ⊆
        {ω | ¬ ∃ c', EndsAtLoopLe N w p ω e body Q st hf c'} := fun ω hω ⟨c', hc'⟩ =>
      hω ⟨c', hc'.to_endsAt⟩
    exact le_trans (measure_mono hsub)
      (coins_not_endsAtLoopLe_geom I hp1 hI N k st h hf c hc hIk hd hin hok hw)
  have hlt1 : 1 - pProb / 2 < 1 := by
    have hpos : 0 < pProb / 2 := ENNReal.div_pos hp0 (by norm_num)
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'
  have htend : Filter.Tendsto (fun N => (1 - pProb / 2) ^ N * (2 : ENNReal) ^ k)
      Filter.atTop (nhds 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt1) (Or.inr (by simp : (2 : ENNReal) ^ k ≠ ⊤))
  exact ge_of_tendsto htend (Filter.Eventually.of_forall hleN)

end TriE

end Vizing
