module

public import Vizing.Prob.OracleLog
public import Vizing.Prob.OFinal

/-!
# Separation-logic judgment lifts and `HashCond.combine` bridges from `Oracle.ofModel`

Using the operational lifts of `Vizing/Prob/OracleLog.lean`, this file lifts separation-logic
judgments proved under `O = Oracle.ofModel isHash isPriv M` to its logged oracle `O.withLog`, and
connects them directly to `HashCond.combine_omeetsP_entryFor` and
`HashCond.combine_omeetsTail_entryFor` (`Vizing/Prob/OFinal.lean`):

* **Specification & semantic lifts**: `OSpec.withLog`, `OEndsOk.ofModel_to_withLog`,
  `OEndsAt.ofModel_to_withLog`, `OEndsAt.ofModel_withLog_iff`, `costOfO_ofModel_withLog_eq`.
* **Triple & procedure judgment lifts**: `OTri.ofModel_to_withLog`, `OMeets.ofModel_to_withLog`,
  `OTriP.ofModel_to_withLog`, `OMeetsP.ofModel_to_withLog`, `OTriTail.ofModel_to_withLog`,
  `OMeetsTail.ofModel_to_withLog`.
* **Entry lifts & `HashCond.combine` bridges**: `omeetsP_entryFor_ofModel_to_withLog`,
  `HashCond.combine_omeetsP_of_accepts`, `omeetsTail_entryFor_ofModel_to_withLog`,
  `HashCond.combine_omeetsTail_of_accepts`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

universe u

/-! ### Lifted specification and semantic lifts (`OEndsOk`, `OEndsAt`, `costOfO`) -/

/-- Lift an oracle specification `S` under `Oracle.ofModel isHash isPriv M` to the logged oracle
`(Oracle.ofModel isHash isPriv M).withLog`: the precondition ignores the log, and the postcondition
adds that the appended call sequence `ops` is accepted by `M` from `ds.1` to `ds'.1`. -/
def OSpec.withLog {σ : Type} {α : Type u} (S : OSpec σ α) (M : DictModel σ) :
    OSpec (σ × List (ℕ × List ℕ)) α where
  pre x args ds := S.pre x args ds.1
  post x args ds v ds' :=
    ⌜∃ ops, ds'.2 = ds.2 ++ ops ∧ ModelAccepts M ds.1 ops ds'.1⌝ * S.post x args ds.1 v ds'.1

theorem OEndsOk.ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ω : ℕ → Bool} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {st : State} {ds₀ : σ} {hf : Heap} {c : ℤ}
    (he : OEndsOk (Oracle.ofModel isHash isPriv M) w p ω s Q st ds₀ hf c)
    (log₀ : List (ℕ × List ℕ)) :
    OEndsOk (Oracle.ofModel isHash isPriv M).withLog w p ω s
      (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
      st (ds₀, log₀) hf c := by
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ := he
  obtain ⟨ops, hacc, hrun'⟩ := runsO_ofModel_to_withLog hrun log₀
  refine ⟨o, st', (ds', log₀ ++ ops), k, h', c', hrun', ?_, hd', hin', hok', hk⟩
  exact Assn.mul_le_mul_of_le
    (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨ops, rfl, hacc⟩, H⟩) le_rfl h' c' hq

theorem OEndsAt.ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ω : ℕ → Bool} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {st : State} {ds₀ : σ} {hf : Heap} {k : ℕ}
    (he : OEndsAt (Oracle.ofModel isHash isPriv M) w p ω s Q st ds₀ hf k)
    (log₀ : List (ℕ × List ℕ)) :
    OEndsAt (Oracle.ofModel isHash isPriv M).withLog w p ω s
      (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
      st (ds₀, log₀) hf k := by
  obtain ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩ := he
  obtain ⟨ops, hacc, hrun'⟩ := runsO_ofModel_to_withLog hrun log₀
  refine ⟨o, st', (ds', log₀ ++ ops), h', hrun', ?_, hd', hin', hok'⟩
  exact Assn.mul_le_mul_of_le
    (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨ops, rfl, hacc⟩, H⟩) le_rfl h' 0 hq

theorem OEndsAt.ofModel_withLog_iff {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {ω : ℕ → Bool} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {st : State} {ds₀ : σ} {log₀ : List (ℕ × List ℕ)} {hf : Heap} {k : ℕ} :
    OEndsAt (Oracle.ofModel isHash isPriv M).withLog w p ω s
        (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
        st (ds₀, log₀) hf k ↔
      OEndsAt (Oracle.ofModel isHash isPriv M) w p ω s Q st ds₀ hf k := by
  constructor
  · rintro ⟨o, st', ⟨ds', log'⟩, h', hrun', hq', hd', hin', hok'⟩
    obtain ⟨_, _, _, hrun⟩ := runsO_ofModel_withLog_accepts hrun'
    refine ⟨o, st', ds', h', hrun, ?_, hd', hin', hok'⟩
    exact Assn.mul_le_mul_of_le
      (fun h₁ c₁ H => (Assn.pure_mul_apply.mp H).2) le_rfl h' 0 hq'
  · intro he
    exact OEndsAt.ofModel_to_withLog he log₀

theorem costOfO_ofModel_withLog_eq {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {st : State} {ds₀ : σ} {log₀ : List (ℕ × List ℕ)} {hf : Heap} {ω : ℕ → Bool} :
    costOfO (Oracle.ofModel isHash isPriv M).withLog w p s
        (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
        st (ds₀, log₀) hf ω =
      costOfO (Oracle.ofModel isHash isPriv M) w p s Q st ds₀ hf ω := by
  by_cases hfin : ∃ k, OEndsAt (Oracle.ofModel isHash isPriv M) w p ω s Q st ds₀ hf k
  · obtain ⟨k, hk⟩ := hfin
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr (OEndsAt.ofModel_to_withLog hk log₀)]
  · have hfin' : ¬ ∃ k, OEndsAt (Oracle.ofModel isHash isPriv M).withLog w p ω s
        (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
        st (ds₀, log₀) hf k := by
      rintro ⟨k, hk⟩
      exact hfin ⟨k, OEndsAt.ofModel_withLog_iff.mp hk⟩
    rw [costOfO_eq_top_iff.mpr hfin, costOfO_eq_top_iff.mpr hfin']

/-! ### Judgment lifts (`OTri`, `OMeets`, `OTriP`, `OMeetsP`, `OTriTail`, `OMeetsTail`) -/

theorem OTri.ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {P : Regs → σ → Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    (ds₀ : σ) (log₀ : List (ℕ × List ℕ))
    (ht : OTri (Oracle.ofModel isHash isPriv M) w p P s Q) :
    OTri (Oracle.ofModel isHash isPriv M).withLog w p
      (fun ρ ds => ⌜ds = (ds₀, log₀)⌝ * P ρ ds.1) s
      (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1) := by
  intro st ds ω h hf c hpre hd hin hok hw
  obtain ⟨rfl, hP⟩ := Assn.pure_mul_apply.mp hpre
  exact OEndsOk.ofModel_to_withLog (ht st ds₀ ω h hf c hP hd hin hok hw) log₀

/-- Lift an `OMeets` judgment under `Oracle.ofModel isHash isPriv M` to its logged oracle
`(Oracle.ofModel isHash isPriv M).withLog`. -/
theorem OMeets.ofModel_to_withLog {σ : Type} {α : Type u} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {f : ℕ} {S : OSpec σ α}
    (hS : OMeets (Oracle.ofModel isHash isPriv M) w p f S) :
    OMeets (Oracle.ofModel isHash isPriv M).withLog w p f (OSpec.withLog S M) := by
  unfold OMeets at hS ⊢
  cases hh : isHash f with
  | true =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = some fun ds vs => M ds f vs := by
      simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = some fun (ds, log) vs =>
        (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    intro x args ⟨ds, log₀⟩ h hf c hpre hd hok mem hin hmem hargs
    obtain ⟨u, ds', hM, hu, h', c', hpost, hd', hin', hok', hk⟩ :=
      hS x args ds h hf c hpre hd hok mem hin hmem hargs
    refine ⟨u, (ds', log₀ ++ [(f, args)]), by simp [hM], hu, h', c', ?_, hd', hin', hok', hk⟩
    exact Assn.mul_le_mul_of_le
      (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨[(f, args)], rfl, ModelAccepts.singleton hM⟩, H⟩)
      le_rfl h' c' hpost
  | false =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = none := by simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ⟨ds₀, log₀⟩ st ds ω h hf c hpre hd hin hok hw => ?_⟩
    obtain ⟨⟨hρ, rfl⟩, hP⟩ := Assn.pure_mul_apply.mp hpre
    have hpre₁ : (⌜st.regs = argRegs args ∧ ds₀ = ds₀⌝ * S.pre x args ds₀) h c :=
      Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hP⟩
    have he : OEndsOk (Oracle.ofModel isHash isPriv M) w p ω body
        (fun o _ ds' => S.post x args ds₀ o.value ds') st ds₀ hf c :=
      ht x args ds₀ st ds₀ ω h hf c hpre₁ hd hin hok hw
    exact OEndsOk.ofModel_to_withLog he log₀

theorem OTriP.ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {P : Regs → σ → Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {δ : ENNReal} (ds₀ : σ) (log₀ : List (ℕ × List ℕ))
    (ht : OTriP (Oracle.ofModel isHash isPriv M) w p P s Q δ) :
    OTriP (Oracle.ofModel isHash isPriv M).withLog w p
      (fun ρ ds => ⌜ds = (ds₀, log₀)⌝ * P ρ ds.1) s
      (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
      δ := by
  intro st ds h hf c hpre hd hin hok hw
  obtain ⟨rfl, hP⟩ := Assn.pure_mul_apply.mp hpre
  refine le_trans (measure_mono ?_) (ht st ds₀ h hf c hP hd hin hok hw)
  intro ω hnot he
  exact hnot (OEndsOk.ofModel_to_withLog he log₀)

/-- Lift an `OMeetsP` judgment under `Oracle.ofModel isHash isPriv M` to its logged oracle
`(Oracle.ofModel isHash isPriv M).withLog`. -/
theorem OMeetsP.ofModel_to_withLog {σ : Type} {α : Type u} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {f : ℕ} {S : OSpec σ α}
    {δ : α → List ℕ → σ → ENNReal}
    (hS : OMeetsP (Oracle.ofModel isHash isPriv M) w p f S δ) :
    OMeetsP (Oracle.ofModel isHash isPriv M).withLog w p f (OSpec.withLog S M)
      (fun x args ds => δ x args ds.1) := by
  unfold OMeetsP at hS ⊢
  cases hh : isHash f with
  | true =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = some fun ds vs => M ds f vs := by
      simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = some fun (ds, log) vs =>
        (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    intro x args ⟨ds, log₀⟩ h hf c hpre hd hok mem hin hmem hargs
    obtain ⟨u, ds', hM, hu, h', c', hpost, hd', hin', hok', hk⟩ :=
      hS x args ds h hf c hpre hd hok mem hin hmem hargs
    refine ⟨u, (ds', log₀ ++ [(f, args)]), by simp [hM], hu, h', c', ?_, hd', hin', hok', hk⟩
    exact Assn.mul_le_mul_of_le
      (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨[(f, args)], rfl, ModelAccepts.singleton hM⟩, H⟩)
      le_rfl h' c' hpost
  | false =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = none := by simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ⟨ds₀, log₀⟩ st ds h hf c hpre hd hin hok hw => ?_⟩
    obtain ⟨⟨hρ, rfl⟩, hP⟩ := Assn.pure_mul_apply.mp hpre
    have hpre₁ : (⌜st.regs = argRegs args ∧ ds₀ = ds₀⌝ * S.pre x args ds₀) h c :=
      Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hP⟩
    refine le_trans (measure_mono ?_) (ht x args ds₀ st ds₀ h hf c hpre₁ hd hin hok hw)
    intro ω hnot he
    exact hnot (OEndsOk.ofModel_to_withLog he log₀)

theorem OTriTail.ofModel_to_withLog {σ : Type} {w : ℕ} {p : Program} {isHash isPriv : ℕ → Bool}
    {M : DictModel σ} {P : Regs → σ → Assn} {s : Stmt} {Q : Outcome → Regs → σ → Assn}
    {α β : ℝ} (ds₀ : σ) (log₀ : List (ℕ × List ℕ))
    (ht : OTriTail (Oracle.ofModel isHash isPriv M) w p P s Q α β) :
    OTriTail (Oracle.ofModel isHash isPriv M).withLog w p
      (fun ρ ds => ⌜ds = (ds₀, log₀)⌝ * P ρ ds.1) s
      (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
      α β := by
  intro st ds h hf c hc hpre hd hin hok hw δ hδ
  obtain ⟨rfl, hP⟩ := Assn.pure_mul_apply.mp hpre
  have hset :
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO (Oracle.ofModel isHash isPriv M).withLog w p s
          (fun o ρ ds' => ⌜∃ ops, ds'.2 = log₀ ++ ops ∧ ModelAccepts M ds₀ ops ds'.1⌝ * Q o ρ ds'.1)
          st (ds₀, log₀) hf ω} =
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO (Oracle.ofModel isHash isPriv M) w p s Q st ds₀ hf ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, costOfO_ofModel_withLog_eq]
  rw [hset]
  exact ht st ds₀ h hf c hc hP hd hin hok hw δ hδ

/-- Lift an `OMeetsTail` judgment under `Oracle.ofModel isHash isPriv M` to its logged oracle
`(Oracle.ofModel isHash isPriv M).withLog`. -/
theorem OMeetsTail.ofModel_to_withLog {σ : Type} {α : Type u} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {f : ℕ} {S : OSpec σ α}
    {a b : α → List ℕ → σ → ℝ}
    (hS : OMeetsTail (Oracle.ofModel isHash isPriv M) w p f S a b) :
    OMeetsTail (Oracle.ofModel isHash isPriv M).withLog w p f (OSpec.withLog S M)
      (fun x args ds => a x args ds.1) (fun x args ds => b x args ds.1) := by
  unfold OMeetsTail at hS ⊢
  cases hh : isHash f with
  | true =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = some fun ds vs => M ds f vs := by
      simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = some fun (ds, log) vs =>
        (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    intro x args ⟨ds, log₀⟩ h hf c hc hpre hd hok mem hin hmem hargs
    obtain ⟨ha, u, ds', hM, hu, h', hpost, hd', hin', hok'⟩ :=
      hS x args ds h hf c hc hpre hd hok mem hin hmem hargs
    refine ⟨ha, u, (ds', log₀ ++ [(f, args)]), by simp [hM], hu, h', ?_, hd', hin', hok'⟩
    exact Assn.mul_le_mul_of_le
      (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨⟨[(f, args)], rfl, ModelAccepts.singleton hM⟩, H⟩)
      le_rfl h' 0 hpost
  | false =>
    have hOc : (Oracle.ofModel isHash isPriv M).call f = none := by simp [Oracle.ofModel, hh]
    have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
      simp [Oracle.withLog, hOc]
    rw [hOc] at hS; rw [hOlc]
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ⟨ds₀, log₀⟩ st ds h hf c hc hpre hd hin hok hw δ hδ => ?_⟩
    obtain ⟨⟨hρ, rfl⟩, hP⟩ := Assn.pure_mul_apply.mp hpre
    have hpre₁ : (⌜st.regs = argRegs args ∧ ds₀ = ds₀⌝ * S.pre x args ds₀) h c :=
      Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hP⟩
    have hset :
        {ω | ENNReal.ofReal ((1 + δ) * a x args ds₀) ≤
          costOfO (Oracle.ofModel isHash isPriv M).withLog w p body
            (fun o _ ds' => (OSpec.withLog S M).post x args (ds₀, log₀) o.value ds')
            st (ds₀, log₀) hf ω} =
        {ω | ENNReal.ofReal ((1 + δ) * a x args ds₀) ≤
          costOfO (Oracle.ofModel isHash isPriv M) w p body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds₀ hf ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, OSpec.withLog, costOfO_ofModel_withLog_eq]
    rw [hset]
    exact ht x args ds₀ st ds₀ h hf c hc hpre₁ hd hin hok hw δ hδ

/-! ### Entry lifts and `HashCond.combine_*_of_accepts` -/

/-- Lift an `OMeetsP` entry judgment under `O = Oracle.ofModel isHash isPriv M` to the logged
entry hypothesis `hp` of `HashCond.combine_omeetsP_entryFor`, using `hValidOps` to turn any
`ModelAccepts M ds₀ ops ds'` log into `ValidOps x ops`. -/
theorem omeetsP_entryFor_ofModel_to_withLog {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {T_A : α → ℕ}
    {GoodO : α → σ → List ℕ → σ → Prop} {Good : α → List ℕ → Prop}
    {ValidOps : α → List (ℕ × List ℕ) → Prop} {δ_alg : α → List ℕ → σ → ENNReal}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsP (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecFor (Oracle.ofModel isHash isPriv M) w enc Valid T_A GoodO) δ_alg)
    (hGood : ∀ x ds₀ out ds', Valid x ds₀ → GoodO x ds₀ out ds' → Good x out)
    (hValidOps : ∀ x ds₀ out ds' ops, Valid x ds₀ → GoodO x ds₀ out ds' →
      ModelAccepts M ds₀ ops ds' → ValidOps x ops) :
    OMeetsP (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = []) T_A
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops))
      (fun x args ds => δ_alg x args ds.1) := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hpLog := OMeetsP.ofModel_to_withLog hp
  unfold OMeetsP at hpLog
  rw [hO0] at hpLog
  obtain ⟨body, hproc, ht⟩ := hpLog
  refine OMeetsP.of_body hO0 hproc fun x args ⟨ds₀, log₀⟩ st ds h hf c hpre hd hin hok hw => ?_
  obtain ⟨⟨hρ, rfl⟩, hrest⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, hvalid, rfl⟩, hmem⟩ := Assn.pure_credits_apply.mp hrest
  let e : σ × List (ℕ × List ℕ) := (ds₀, [])
  have hpre₁ :
      (⌜st.regs = argRegs args ∧ e = e⌝ *
        (OSpec.withLog (entryOSpecFor (Oracle.ofModel isHash isPriv M) w enc Valid T_A GoodO) M).pre
          x args e) h c :=
    Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, Assn.pure_credits_apply.mpr ⟨⟨hargs, hvalid⟩, hmem⟩⟩
  refine le_trans (measure_mono ?_) (ht x args e st e h hf c hpre₁ hd hin hok hw)
  intro ω hnot he
  apply hnot
  refine he.mono_post fun o _ ⟨ds', log'⟩ h₁ c₁ H => ?_
  obtain ⟨⟨ops, hlog', hacc⟩, hout⟩ := Assn.pure_mul_apply.mp H
  change log' = [] ++ ops at hlog'
  rw [List.nil_append] at hlog'
  rw [hlog']
  obtain ⟨out, hpost⟩ := (Assn.iSup_apply _ _ _).mp hout
  obtain ⟨⟨hv, hgo⟩, hlist⟩ := Assn.pure_mul_apply.mp hpost
  refine Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩)
  exact Assn.pure_mul_apply.mpr
    ⟨⟨hv, hGood x ds₀ out ds' hvalid hgo, hValidOps x ds₀ out ds' ops hvalid hgo hacc⟩, hlist⟩

/-- Lift an `OMeetsTail` entry judgment under `O = Oracle.ofModel isHash isPriv M` to the logged
entry hypothesis `hp` of `HashCond.combine_omeetsTail_entryFor`, using `hValidOps` to turn any
`ModelAccepts M ds₀ ops ds'` log into `ValidOps x ops`. -/
theorem omeetsTail_entryFor_ofModel_to_withLog {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop}
    {GoodO : α → σ → List ℕ → σ → Prop} {Good : α → List ℕ → Prop}
    {ValidOps : α → List (ℕ × List ℕ) → Prop} {a b : α → List ℕ → σ → ℝ}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsTail (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M) w enc Valid GoodO) a b)
    (hGood : ∀ x ds₀ out ds', Valid x ds₀ → GoodO x ds₀ out ds' → Good x out)
    (hValidOps : ∀ x ds₀ out ds' ops, Valid x ds₀ → GoodO x ds₀ out ds' →
      ModelAccepts M ds₀ ops ds' → ValidOps x ops) :
    OMeetsTail (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = [])
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops))
      (fun x args ds => a x args ds.1) (fun x args ds => b x args ds.1) := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hpLog := OMeetsTail.ofModel_to_withLog hp
  unfold OMeetsTail at hpLog
  rw [hO0] at hpLog
  obtain ⟨body, hproc, ht⟩ := hpLog
  refine OMeetsTail.of_body hO0 hproc
    fun x args ⟨ds₀, log₀⟩ st ds h hf c hc hpre hd hin hok hw δ hδ => ?_
  obtain ⟨⟨hρ, rfl⟩, hrest⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, hvalid, rfl⟩, hmem⟩ := Assn.pure_mul_apply.mp hrest
  let e : σ × List (ℕ × List ℕ) := (ds₀, [])
  have hpre₁ :
      (⌜st.regs = argRegs args ∧ e = e⌝ *
        (OSpec.withLog
          (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M) w enc Valid GoodO) M).pre
          x args e) h c :=
    Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, Assn.pure_mul_apply.mpr ⟨⟨hargs, hvalid⟩, hmem⟩⟩
  refine le_trans (measure_mono ?_) (ht x args e st e h hf c hc hpre₁ hd hin hok hw δ hδ)
  intro ω hω
  refine le_trans hω (costOfO_mono_post fun o _ ⟨ds', log'⟩ h₁ c₁ H => ?_)
  obtain ⟨⟨ops, hlog', hacc⟩, hout⟩ := Assn.pure_mul_apply.mp H
  change log' = [] ++ ops at hlog'
  rw [List.nil_append] at hlog'
  rw [hlog']
  obtain ⟨out, hpost⟩ := (Assn.iSup_apply _ _ _).mp hout
  obtain ⟨⟨hv, hgo⟩, hlist⟩ := Assn.pure_mul_apply.mp hpost
  refine Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr ⟨out, ?_⟩)
  exact Assn.pure_mul_apply.mpr
    ⟨⟨hv, hGood x ds₀ out ds' hvalid hgo, hValidOps x ds₀ out ds' ops hvalid hgo hacc⟩, hlist⟩

namespace HashCond

/-- **End-to-end `HashCond.combine` from an unlogged `OMeetsP` judgment**: takes an `OMeetsP` proof
on procedure `0` under `O = Oracle.ofModel isHash isPriv M`, an implication showing every log
accepted by `M` from `ds₀` is `ValidOps`, and the fixed-sequence dictionary bound `hDict`, yielding
an unconditional single-tape `RunsTo` bound on the real WordRAM machine. -/
theorem combine_omeetsP_of_accepts {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {T_A : α → ℕ}
    {GoodO : α → σ → List ℕ → σ → Prop} {Good : α → List ℕ → Prop}
    {ValidOps : α → List (ℕ × List ℕ) → Prop} {δ_alg : α → List ℕ → σ → ENNReal}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsP (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecFor (Oracle.ofModel isHash isPriv M) w enc Valid T_A GoodO) δ_alg)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (hValidOps : ∀ out ds' ops, GoodO x ds₀ out ds' → ModelAccepts M ds₀ ops ds' → ValidOps x ops)
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A x + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (δ_alg x [(enc x).length] ds₀ + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + T_H} := by
  let Valid' : α → σ → Prop := fun y d => Valid y d ∧ y = x ∧ d = ds₀
  have hp' : OMeetsP (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecFor (Oracle.ofModel isHash isPriv M) w enc Valid' T_A GoodO) δ_alg :=
    hp.conseq (fun y args d h c H => by
      obtain ⟨⟨hargs, hval, _, _⟩, hmem⟩ := Assn.pure_credits_apply.mp H
      exact Assn.le_mul_gc _ h c (Assn.pure_credits_apply.mpr ⟨⟨hargs, hval⟩, hmem⟩))
      (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl)
  have hpLog := omeetsP_entryFor_ofModel_to_withLog (Good := Good) (ValidOps := ValidOps) hhash0 hp'
    (by rintro y d out ds' ⟨_, rfl, rfl⟩ hgo; exact hGood out ds' hgo)
    (by rintro y d out ds' ops ⟨_, rfl, rfl⟩ hgo hacc; exact hValidOps out ds' ops hgo hacc)
  exact combine_omeetsP_entryFor (Valid := Valid') (Good := Good) (ValidOps := ValidOps)
    hhash0 hpLog ds₀ ⟨hvalid, rfl, rfl⟩ hlen hwords hpriv_in hDict

/-- **End-to-end `HashCond.combine` from an unlogged `OMeetsTail` judgment**: takes an `OMeetsTail`
proof on procedure `0` under `O = Oracle.ofModel isHash isPriv M`, an implication showing every log
accepted by `M` from `ds₀` is `ValidOps`, and the fixed-sequence dictionary bound `hDict`, yielding
an unconditional single-tape `RunsTo` bound on the real WordRAM machine. -/
theorem combine_omeetsTail_of_accepts {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop}
    {GoodO : α → σ → List ℕ → σ → Prop} {Good : α → List ℕ → Prop}
    {ValidOps : α → List (ℕ × List ℕ) → Prop} {a b : α → List ℕ → σ → ℝ}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsTail (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M) w enc Valid GoodO) a b)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (hValidOps : ∀ out ds' ops, GoodO x ds₀ out ds' → ModelAccepts M ds₀ ops ds' → ValidOps x ops)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * a x [(enc x).length] ds₀ ≤ (T_A + 1 : ℕ))
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] ds₀)) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + T_H} := by
  let Valid' : α → σ → Prop := fun y d => Valid y d ∧ y = x ∧ d = ds₀
  have hp' : OMeetsTail (Oracle.ofModel isHash isPriv M) w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M) w enc Valid' GoodO) a b :=
    hp.conseq (fun y args d h c H => by
      obtain ⟨⟨hargs, hval, _, _⟩, hmem⟩ := Assn.pure_mul_apply.mp H
      exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨⟨hargs, hval⟩, hmem⟩))
      (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have hpLog := omeetsTail_entryFor_ofModel_to_withLog (Good := Good) (ValidOps := ValidOps) hhash0 hp'
    (by rintro y d out ds' ⟨_, rfl, rfl⟩ hgo; exact hGood out ds' hgo)
    (by rintro y d out ds' ops ⟨_, rfl, rfl⟩ hgo hacc; exact hValidOps out ds' ops hgo hacc)
  exact combine_omeetsTail_entryFor (Valid := Valid') (Good := Good) (ValidOps := ValidOps)
    hhash0 hpLog ds₀ ⟨hvalid, rfl, rfl⟩ hlen hwords hpriv_in hδ hT hDict

end HashCond

end Vizing
