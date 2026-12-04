module

public import Vizing.Prob.Stages
public import Vizing.Prob.OTailSeq

/-!
# Sequential, loop, and recursive Proposition 10.3 rules on WordRAM programs

Non-oracle specialization of `Vizing/Prob/OTailSeq.lean` at `Oracle.none`. Every theorem keeps its
exact signature and delegates directly to `OTriStages.seq`, `OTriStages.loop_nat`,
`omeetsStages_of_rec`, `OMeetsStages.prop_10_3`, and `OTriTail.*_prop_10_3`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

namespace TriStages

variable {w : ℕ} {p : Program} {s : Stmt}

/-- **Sequential composition of `TriStages`**: concatenates the `k₁` prefix-determined stages of
`s` with the `k₂` prefix-determined stages of `t` into a single `(k₁ + k₂)`-stage execution-order
filtration, even when `t`'s execution depends arbitrarily on `s`'s random outcome. -/
theorem seq {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn}
    {k₁ k₂ : ℕ} {α₁ β₁ : Fin k₁ → ℝ} {α₂ β₂ : Fin k₂ → ℝ} {D₁ D₂ : ℕ}
    (hα₂ : ∀ j, 0 < α₂ j)
    (hs : TriStages w p P s R k₁ α₁ β₁ D₁)
    (ht : TriStages w p (R .normal) t Q k₂ α₂ β₂ D₂)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    TriStages w p P (.seq s t) Q (k₁ + k₂) (Fin.append α₁ α₂) (Fin.append β₁ β₂) (D₁ + D₂ + 1) :=
  triStages_iff_otriStages_none.mpr
    (OTriStages.seq hα₂ (triStages_iff_otriStages_none.mp hs)
      (triStages_iff_otriStages_none.mp ht) (fun v ρ _ => hret v ρ))

/-- **Bounded loop rule for `TriStages`** (handles Lemma C.4's sequential loop of `n` dependent
steps): if a `while` loop with invariant `I : ℕ → Regs → Assn` runs at most `n` iterations,
strictly decreasing the index `m` on each iteration, and iteration `m ≥ 1` has `TriTail`
`(α m, β m)` (`α m, β m > 0`), then the loop decomposes into `n` execution-order stages with
parameters `i ↦ (α (n - i), β (n - i))` and deterministic overhead `(n + 1) * (e.size + 1)`. -/
theorem loop_nat {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {α β : ℕ → ℝ} (hα : ∀ m, 1 ≤ m → 0 < α m) (hβ : ∀ m, 1 ≤ m → 0 < β m)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ TriTail w p (fun ρ' => ⌜ρ' = ρ⌝ * I m ρ') body
        (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u))
        (α m) (β m))) :
    ∀ n, TriStages w p (I n) (.loop e body) Q n
      (fun i : Fin n => α (n - i.val)) (fun i : Fin n => β (n - i.val))
      ((n + 1) * (e.size + 1)) := by
  intro n
  refine triStages_iff_otriStages_none.mpr ?_
  refine OTriStages.loop_nat (O := Oracle.none) (fun m ρ _ => I m ρ)
    (Q := fun o ρ _ => Q o ρ) hα hβ (fun m ρ ⟨⟩ => ?_) n
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  obtain ⟨hm0, hb⟩ := hnz hv
  refine ⟨hm0, ((triTail_iff_otriTail_none.mp hb).mono_pre fun ρ' _ h' c' H => ?_).mono_post
    fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩
  obtain ⟨⟨hρ, _⟩, hI'⟩ := Assn.pure_mul_apply.mp H
  exact Assn.pure_mul_apply.mpr ⟨hρ, hI'⟩

end TriStages

/-- **Recursive procedures for `MeetsStages`** (directly supports Lemma 10.4's Euler-partition
recursion in execution order): given a termination measure `μ : α → List ℕ → ℕ` and fixed
stage counts `k x args`, per-stage tail parameters `a x args`, `b x args`, and deterministic
overhead `D x args`, strong induction on `μ x args` builds `MeetsStages`, which `MeetsStages.prop_10_3`
then feeds into `Vizing.proposition_10_3_of_condTail`. -/
theorem meetsStages_of_rec {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {k : α → List ℕ → ℕ}
    {a b : (x : α) → (args : List ℕ) → Fin (k x args) → ℝ}
    {D : α → List ℕ → ℕ}
    (μ : α → List ℕ → ℕ) {body : Stmt}
    (hproc : p.procs[f]? = some body)
    (hrec : ∀ n, MeetsStages w p f (S.below μ n) k a b D →
      ∀ x args, μ x args = n →
        TriStages w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
          (fun o _ => S.post x args o.value) (k x args) (a x args) (b x args) (D x args)) :
    MeetsStages w p f S k a b D := by
  refine meetsStages_iff_omeetsStages_none.mpr ?_
  refine omeetsStages_of_rec (O := Oracle.none) (S := S.toOSpec Unit) μ rfl hproc
    fun n hbelow x args ⟨⟩ hμ => ?_
  have hbelow' : MeetsStages w p f (S.below μ n) k a b D :=
    meetsStages_iff_omeetsStages_none.mpr (by simpa [Spec.toOSpec, Spec.below, OSpec.below] using hbelow)
  exact ((triStages_iff_otriStages_none.mp (hrec n hbelow' x args hμ)).mono_pre
    fun ρ ⟨⟩ h' c' H => by
      obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩).mono_post fun o _ ⟨⟩ h' c' H =>
        Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mpr ⟨rfl, H⟩)

/-- **Proposition 10.3 on `MeetsStages`**. -/
theorem MeetsStages.prop_10_3 {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {k : α → List ℕ → ℕ}
    {a b : (x : α) → (args : List ℕ) → Fin (k x args) → ℝ}
    {D : α → List ℕ → ℕ}
    (hS : MeetsStages w p f S k a b D) {x : α} {args : List ℕ} [NeZero (k x args)]
    (ha : ∀ i, 0 < a x args i) (hb : ∀ i, 0 < b x args i) :
    ∃ body, p.procs[f]? = some body ∧
      ∀ st h hf c, c ≤ 0 → (⌜st.regs = argRegs args⌝ * S.pre x args) h c →
        h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
        ∀ t : ℝ,
          coins {ω | ENNReal.ofReal ((∑ i, a x args i) + (D x args : ℝ) + t) ≤
            costOf w p body (fun o _ => S.post x args o.value) st hf ω} ≤
          ENNReal.ofReal (Real.exp
            (-(Finset.univ.inf' Finset.univ_nonempty fun i => b x args i / (2 * a x args i)) *
              (t - 2 * ∑ i, a x args i / b x args i))) := by
  obtain ⟨body, hproc, ht⟩ :=
    (meetsStages_iff_omeetsStages_none.mp hS).prop_10_3 (ds₀ := ()) rfl ha hb
  refine ⟨body, hproc, fun st h hf c hc hP hd hin hok hw t => ?_⟩
  have hle := ht st h hf c hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw t
  refine le_trans (measure_mono fun ω hω => ?_) hle
  rw [Set.mem_ofPred_eq, ← costOfO_none] at hω
  exact le_trans hω (costOfO_mono_post fun o _ ⟨⟩ h' c' H =>
    Assn.le_mul_gc _ h' c' (Assn.pure_mul_apply.mp H).2)

namespace TriTail

variable {w : ℕ} {p : Program} {s : Stmt}

/-- **Proposition 10.3 for two sequential statements**:
even when `t`'s execution depends arbitrarily on `s`'s random outcome, if `s` has tail `(α₁, β₁)`
and `t` has tail `(α₂, β₂)` (`αᵢ, βᵢ > 0`), then by prefix filtration + stochastic domination +
`Vizing.proposition_10_3_of_condTail`, for every `t_ex : ℝ`:
`Pr[cost(s; t) ≥ α₁ + α₂ + 1 + t_ex] ≤ exp(-min(β₁/(2α₁), β₂/(2α₂)) * (t_ex - 2*(α₁/β₁ + α₂/β₂)))`. -/
theorem seq_prop_10_3 {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn}
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hβ₁ : 0 < β₁) (hα₂ : 0 < α₂) (hβ₂ : 0 < β₂)
    (hs : TriTail w p P s R α₁ β₁) (ht : TriTail w p (R .normal) t Q α₂ β₂)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : P st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    (t_ex : ℝ) :
    coins {ω | ENNReal.ofReal (α₁ + α₂ + 1 + t_ex) ≤ costOf w p (.seq s t) Q st hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-min (β₁ / (2 * α₁)) (β₂ / (2 * α₂)) * (t_ex - 2 * (α₁ / β₁ + α₂ / β₂)))) := by
  simpa only [← costOfO_none] using
    OTriTail.seq_prop_10_3 hα₁ hβ₁ hα₂ hβ₂
      (triTail_iff_otriTail_none.mp hs) (triTail_iff_otriTail_none.mp ht)
      (fun v ρ _ => hret v ρ) hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw t_ex

/-- **Proposition 10.3 for a bounded `while` loop** (directly drives Lemma C.4):
if a loop runs at most `n` (`n ≥ 1`) dependent iterations where iteration `m ∈ {1, …, n}` has
`TriTail` `(α m, β m)`, then by `TriStages.loop_nat` and `Vizing.proposition_10_3_of_condTail`,
`Pr[cost ≥ ∑_{m=1}^n α m + (n + 1) * (e.size + 1) + t] ≤ exp(-(min_m β m / (2 α m)) * (t - 2 ∑_{m=1}^n α m / β m))`. -/
theorem loop_nat_prop_10_3 {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {α β : ℕ → ℝ}
    (hα : ∀ m, 1 ≤ m → 0 < α m) (hβ : ∀ m, 1 ≤ m → 0 < β m)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ TriTail w p (fun ρ' => ⌜ρ' = ρ⌝ * I m ρ') body
        (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u))
        (α m) (β m)))
    {n : ℕ} [NeZero n]
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : I n st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    (t : ℝ) :
    coins {ω | ENNReal.ofReal ((∑ i : Fin n, α (n - i.val)) + (((n + 1) * (e.size + 1) : ℕ) : ℝ) + t) ≤
        costOf w p (.loop e body) Q st hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty fun i : Fin n => β (n - i.val) / (2 * α (n - i.val))) *
          (t - 2 * ∑ i : Fin n, α (n - i.val) / β (n - i.val)))) :=
  (TriStages.loop_nat I hα hβ hI n).prop_10_3
    (fun i => hα (n - i.val) (by omega)) (fun i => hβ (n - i.val) (by omega))
    hc hP hd hin hok hw t

end TriTail

end Vizing
