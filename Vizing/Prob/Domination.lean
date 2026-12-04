module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Process.Filtration
public import Vizing.Prob.Concentration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Stochastic domination of adapted sums by independent random variables

This file formalizes stochastic domination for sums of adapted real random variables and combines
it with `Vizing.proposition_10_3` (Proposition 10.3 for independent variables), as used in
Lemma C.4 (`small-delta.tex:93-98`) and Lemma 10.4 (`logn.tex:125-145`) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3).

## Main results

* `Vizing.measure_le_lintegral_tail_of_condTail`: if `T` is `m`-measurable and the conditional
  upper tail of `X` given `m` is bounded by `ν [x, ∞)` for every fixed `x : ℝ`, then
  `μ {ω | T ω ≤ X ω} ≤ ∫⁻ ω, ν (Ici (T ω)) ∂μ` (proved by dyadic approximation of `T` from below
  and left-continuity of `x ↦ ν [x, ∞)`).
* `Vizing.sum_domination_of_condTail` and `Vizing.sum_domination_of_condTail_real`: for adapted
  real random variables `X_0, …, X_{k-1}` whose conditional upper tails given `ℱ_i` are bounded by
  probability measures `ν_i`, the sum `∑ X_i` is stochastically dominated by the sum of independent
  variables with laws `ν_i`:
  `μ {ω | t ≤ ∑ i, X i ω} ≤ (Measure.pi ν) {y | t ≤ ∑ i, y i}` for every `t : ℝ`.
* `Vizing.sum_domination_of_condExp`: corollary from conditional-expectation tail bounds.
* `Vizing.shiftedExpMeasure`: the law of `α · (1 + E / β)` with `E ~ Exp(1)`, whose upper tail at
  `(1 + δ) · α` is `exp (-δ · β)`.
* `Vizing.proposition_10_3_of_condTail` and `Vizing.proposition_10_3_of_condExp`: domination by
  independent shifted exponentials followed by `Vizing.proposition_10_3_finset`, giving the
  conclusion of Proposition 10.3 for adapted variables with conditional exponential tails.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace Vizing

section CondExpBridge

/-- Convert an a.e. upper bound on conditional expectation into a set-integral upper bound on every
`m`-measurable set. -/
theorem setIntegral_le_of_condExp_le_const
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hc : μ[f | m] ≤ᵐ[μ] fun _ => c) {A : Set Ω} (hA : MeasurableSet[m] A) :
    ∫ ω in A, f ω ∂μ ≤ μ.real A * c := by
  rw [← setIntegral_condExp hm hf hA]
  calc ∫ ω in A, μ[f | m] ω ∂μ
      ≤ ∫ ω in A, (fun _ => c) ω ∂μ :=
        setIntegral_mono_ae integrable_condExp.integrableOn (integrable_const c).integrableOn hc
    _ = μ.real A * c := by rw [setIntegral_const, smul_eq_mul]

/-- Convert an a.e. lower bound on conditional expectation into a set-integral lower bound on every
`m`-measurable set. -/
theorem le_setIntegral_of_const_le_condExp
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hc : (fun _ => c) ≤ᵐ[μ] μ[f | m]) {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ.real A * c ≤ ∫ ω in A, f ω ∂μ := by
  rw [← setIntegral_condExp hm hf hA]
  calc μ.real A * c
      = ∫ ω in A, (fun _ => c) ω ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ ω in A, μ[f | m] ω ∂μ :=
        setIntegral_mono_ae (integrable_const c).integrableOn integrable_condExp.integrableOn hc

/-- Convert a conditional probability bound `μ[1_E | m] ≤ c` a.e. into the `ℝ≥0∞` set-measure form
`μ (A ∩ E) ≤ ENNReal.ofReal c * μ A` for all `m`-measurable `A`. -/
theorem measure_inter_le_of_condExp_indicator_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet[m₀] E) {c : ℝ}
    (hc : μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => c)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ (A ∩ E) ≤ ENNReal.ofReal c * μ A := by
  have hint : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hset := setIntegral_le_of_condExp_le_const hm hint hc hA
  rw [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at hset
  rw [mul_comm, ← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ E)),
    ← ENNReal.ofReal_toReal (measure_ne_top μ A), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
  exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hset)

/-- Convert a conditional probability bound `μ[1_E | m] ≤ c` a.e. into the `ℝ` set-measure form
`μ.real (A ∩ E) ≤ μ.real A * c` for all `m`-measurable `A`. -/
theorem measureReal_inter_le_of_condExp_indicator_le
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] {E : Set Ω} (hE : MeasurableSet[m₀] E) {c : ℝ}
    (hc : μ[E.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => c)
    {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ.real (A ∩ E) ≤ μ.real A * c := by
  have hint : Integrable (E.indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hE
  have hset := setIntegral_le_of_condExp_le_const hm hint hc hA
  rwa [setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at hset

end CondExpBridge

section SumDomination

private noncomputable def dyadicFloor (n : ℕ) (x : ℝ) : ℝ :=
  (⌊x * (2 : ℝ) ^ n⌋ : ℝ) / (2 : ℝ) ^ n

private lemma dyadicFloor_le (n : ℕ) (x : ℝ) : dyadicFloor n x ≤ x := by
  unfold dyadicFloor
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hpos]
  exact Int.floor_le (x * (2 : ℝ) ^ n)

private lemma lt_dyadicFloor_add (n : ℕ) (x : ℝ) : x < dyadicFloor n x + ((2 : ℝ) ^ n)⁻¹ := by
  unfold dyadicFloor
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hlt : x * (2 : ℝ) ^ n < (⌊x * (2 : ℝ) ^ n⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  have hdiv : x < ((⌊x * (2 : ℝ) ^ n⌋ : ℝ) + 1) / (2 : ℝ) ^ n := by
    rw [lt_div_iff₀ hpos]; exact hlt
  rw [add_div, one_div] at hdiv
  exact hdiv

private lemma dyadicFloor_mono (x : ℝ) : Monotone (fun n => dyadicFloor n x) := by
  refine monotone_nat_of_le_succ fun n => ?_
  unfold dyadicFloor
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hpos' : (0 : ℝ) < (2 : ℝ) ^ (n + 1) := by positivity
  rw [div_le_div_iff₀ hpos hpos', pow_succ]
  have h2 : (2 : ℤ) * ⌊x * (2 : ℝ) ^ n⌋ ≤ ⌊x * ((2 : ℝ) ^ n * 2)⌋ := by
    rw [Int.le_floor]
    push_cast
    have hfl := Int.floor_le (x * (2 : ℝ) ^ n)
    linarith
  have h2R : (2 : ℝ) * (⌊x * (2 : ℝ) ^ n⌋ : ℝ) ≤ (⌊x * ((2 : ℝ) ^ n * 2)⌋ : ℝ) := by
    exact_mod_cast h2
  nlinarith

private lemma iInter_Ici_dyadicFloor (x : ℝ) :
    (⋂ n : ℕ, Ici (dyadicFloor n x)) = Ici x := by
  ext y
  simp only [mem_iInter, mem_Ici]
  constructor
  · intro hy
    by_contra hlt
    push Not at hlt
    have hpos : 0 < x - y := sub_pos.mpr hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (x - y)⁻¹
    have hpow : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self (n := n)
    have hinv : ((2 : ℝ) ^ n)⁻¹ < x - y := by
      have h1 : (x - y)⁻¹ < (2 : ℝ) ^ n := lt_trans hn hpow
      rw [inv_lt_comm₀ (by positivity) hpos]
      exact h1
    have hfl := lt_dyadicFloor_add n x
    have hyn := hy n
    linarith
  · intro hxy n
    exact le_trans (dyadicFloor_le n x) hxy

private lemma iInf_tail_dyadicFloor (ν : Measure ℝ) [IsFiniteMeasure ν] (x : ℝ) :
    (⨅ n : ℕ, ν (Ici (dyadicFloor n x))) = ν (Ici x) := by
  have hanti : Antitone (fun n : ℕ => Ici (dyadicFloor n x)) := fun a b hab =>
    Ici_subset_Ici.mpr (dyadicFloor_mono x hab)
  have hmeas : ∀ n : ℕ, NullMeasurableSet (Ici (dyadicFloor n x)) ν := fun n =>
    measurableSet_Ici.nullMeasurableSet
  have hfin : ∃ n : ℕ, ν (Ici (dyadicFloor n x)) ≠ ⊤ := ⟨0, measure_ne_top ν _⟩
  rw [← iInter_Ici_dyadicFloor x, hanti.measure_iInter hmeas hfin]

/-- **One-step conditional tail domination at a random `m`-measurable threshold.**

If `m ≤ m₀`, `T` is `m`-measurable, `X` is `m₀`-measurable, and every fixed `x : ℝ` and every
`m`-measurable set `A` satisfy `μ (A ∩ {ω | x ≤ X ω}) ≤ ν (Ici x) * μ A`, then
`μ {ω | T ω ≤ X ω} ≤ ∫⁻ ω, ν (Ici (T ω)) ∂μ`.

Proved by approximating `T` from below by its dyadic floors `⌊T · 2^n⌋ / 2^n`, partitioning `Ω`
into countably many `m`-measurable level sets, and taking `n → ∞` using left-continuity of
`x ↦ ν [x, ∞)` and monotone convergence (`lintegral_iInf`). -/
theorem measure_le_lintegral_tail_of_condTail
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} (hm : m ≤ m₀) {μ : Measure[m₀] Ω}
    [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {T X : Ω → ℝ} (hT : Measurable[m] T) (hX : Measurable[m₀] X)
    (hdom : ∀ x : ℝ, ∀ A, MeasurableSet[m] A → μ (A ∩ {ω | x ≤ X ω}) ≤ ν (Ici x) * μ A) :
    μ {ω | T ω ≤ X ω} ≤ ∫⁻ ω, ν (Ici (T ω)) ∂μ := by
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω => ν (Ici (dyadicFloor n (T ω)))
  have hlevel_meas : ∀ (n : ℕ) (k : ℤ),
      MeasurableSet[m] {ω | ⌊T ω * (2 : ℝ) ^ n⌋ = k} := fun n k => by
    have h1 : {ω | ⌊T ω * (2 : ℝ) ^ n⌋ = k} =
        {ω | (k : ℝ) ≤ T ω * (2 : ℝ) ^ n} ∩ {ω | T ω * (2 : ℝ) ^ n < (k : ℝ) + 1} := by
      ext ω
      simp only [mem_ofPred_eq, mem_inter_iff, Int.floor_eq_iff]
    rw [h1]
    have hTm : Measurable[m] (fun ω => T ω * (2 : ℝ) ^ n) := hT.mul measurable_const
    exact (measurableSet_le measurable_const hTm).inter (measurableSet_lt hTm measurable_const)
  -- For each `n`, partition `Ω` by the `ℤ`-valued dyadic floor of `T`.
  have hstep : ∀ n : ℕ, μ {ω | T ω ≤ X ω} ≤ ∫⁻ ω, f n ω ∂μ := fun n => by
    let A : ℤ → Set Ω := fun k => {ω | ⌊T ω * (2 : ℝ) ^ n⌋ = k}
    have hA_m : ∀ k, MeasurableSet[m] (A k) := hlevel_meas n
    have hA_m₀ : ∀ k, MeasurableSet[m₀] (A k) := fun k => hm _ (hA_m k)
    have hA_disj : Pairwise fun k₁ k₂ => Disjoint (A k₁) (A k₂) := fun k₁ k₂ hne =>
      Set.disjoint_left.mpr fun ω (h₁ : ⌊T ω * (2 : ℝ) ^ n⌋ = k₁) (h₂ : ⌊T ω * (2 : ℝ) ^ n⌋ = k₂) =>
        hne (h₁.symm.trans h₂)
    have hA_cover : (⋃ k : ℤ, A k) = Set.univ := by
      ext ω; simp [A]
    have hE_eq : {ω | T ω ≤ X ω} = ⋃ k : ℤ, (A k ∩ {ω | T ω ≤ X ω}) := by
      rw [← Set.iUnion_inter, hA_cover, Set.univ_inter]
    have hE_disj : Pairwise fun k₁ k₂ =>
        Disjoint (A k₁ ∩ {ω | T ω ≤ X ω}) (A k₂ ∩ {ω | T ω ≤ X ω}) :=
      fun k₁ k₂ hne => (hA_disj hne).mono Set.inter_subset_left Set.inter_subset_left
    have hE_meas : ∀ k, MeasurableSet[m₀] (A k ∩ {ω | T ω ≤ X ω}) := fun k =>
      (hA_m₀ k).inter (measurableSet_le (hT.mono hm le_rfl) hX)
    have hterm : ∀ k : ℤ,
        μ (A k ∩ {ω | T ω ≤ X ω}) ≤ ∫⁻ ω in A k, f n ω ∂μ := fun k => by
      have hsub : A k ∩ {ω | T ω ≤ X ω} ⊆ A k ∩ {ω | (k : ℝ) / (2 : ℝ) ^ n ≤ X ω} := by
        intro ω ⟨hωA, hTX⟩
        refine ⟨hωA, ?_⟩
        have hfl : (k : ℝ) / (2 : ℝ) ^ n = dyadicFloor n (T ω) := by
          simp only [dyadicFloor, A, mem_ofPred_eq] at hωA ⊢
          rw [hωA]
        exact le_trans (hfl ▸ dyadicFloor_le n (T ω)) hTX
      have hconst : ∀ ω ∈ A k, f n ω = ν (Ici ((k : ℝ) / (2 : ℝ) ^ n)) := fun ω hωA => by
        simp only [f, dyadicFloor, A, mem_ofPred_eq] at hωA ⊢
        rw [hωA]
      calc μ (A k ∩ {ω | T ω ≤ X ω})
          ≤ μ (A k ∩ {ω | (k : ℝ) / (2 : ℝ) ^ n ≤ X ω}) := measure_mono hsub
        _ ≤ ν (Ici ((k : ℝ) / (2 : ℝ) ^ n)) * μ (A k) := hdom _ (A k) (hA_m k)
        _ = ∫⁻ _ in A k, ν (Ici ((k : ℝ) / (2 : ℝ) ^ n)) ∂μ := by rw [setLIntegral_const]
        _ = ∫⁻ ω in A k, f n ω ∂μ := (setLIntegral_congr_fun (hA_m₀ k) hconst).symm
    calc μ {ω | T ω ≤ X ω}
        = μ (⋃ k : ℤ, (A k ∩ {ω | T ω ≤ X ω})) := congrArg μ hE_eq
      _ = ∑' k : ℤ, μ (A k ∩ {ω | T ω ≤ X ω}) := measure_iUnion hE_disj hE_meas
      _ ≤ ∑' k : ℤ, ∫⁻ ω in A k, f n ω ∂μ := ENNReal.tsum_le_tsum hterm
      _ = ∫⁻ ω in (⋃ k : ℤ, A k), f n ω ∂μ := (lintegral_iUnion hA_m₀ hA_disj (f n)).symm
      _ = ∫⁻ ω, f n ω ∂μ := by rw [hA_cover, Measure.restrict_univ]
  -- Each `f n` is measurable because it is constant on each countable `m₀`-measurable piece `A k`.
  have hf_meas : ∀ n : ℕ, Measurable[m₀] (f n) := fun n => by
    refine measurable_of_isOpen fun U _ => ?_
    have hpre : f n ⁻¹' U = ⋃ k : {k : ℤ // ν (Ici ((k : ℝ) / (2 : ℝ) ^ n)) ∈ U},
        {ω | ⌊T ω * (2 : ℝ) ^ n⌋ = k.val} := by
      ext ω
      simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, f, dyadicFloor]
      constructor
      · intro hU
        exact ⟨⟨⌊T ω * (2 : ℝ) ^ n⌋, hU⟩, rfl⟩
      · rintro ⟨⟨k, hkU⟩, hk⟩
        rwa [hk]
    rw [hpre]
    exact MeasurableSet.iUnion fun k => hm _ (hlevel_meas n k.val)
  have hf_anti : Antitone f := fun a b hab ω =>
    measure_mono (Ici_subset_Ici.mpr (dyadicFloor_mono (T ω) hab))
  have hf0_fin : ∫⁻ ω, f 0 ω ∂μ ≠ ⊤ := by
    have hle : ∫⁻ ω, f 0 ω ∂μ ≤ ∫⁻ _, ν Set.univ ∂μ :=
      lintegral_mono fun ω => measure_mono (Set.subset_univ _)
    rw [lintegral_const] at hle
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top μ _)) hle
  have hinf_eq : (fun ω => ⨅ n : ℕ, f n ω) = fun ω => ν (Ici (T ω)) := by
    ext ω; exact iInf_tail_dyadicFloor ν (T ω)
  calc μ {ω | T ω ≤ X ω}
      ≤ ⨅ n : ℕ, ∫⁻ ω, f n ω ∂μ := le_iInf hstep
    _ = ∫⁻ ω, ⨅ n : ℕ, f n ω ∂μ := (lintegral_iInf hf_meas hf_anti hf0_fin).symm
    _ = ∫⁻ ω, ν (Ici (T ω)) ∂μ := by rw [hinf_eq]

/-- **Stochastic domination of an adapted sum by a sum of independent variables (`ℝ≥0∞` form).**

Let `X_0, …, X_{k-1}` be real random variables adapted to a filtration `ℱ` (`X i` is
`ℱ (i + 1)`-measurable), and let `ν_0, …, ν_{k-1}` be probability measures on `ℝ` such that for
every `i`, every `x : ℝ`, and every `ℱ i`-measurable set `A`,
`μ (A ∩ {ω | x ≤ X i ω}) ≤ ν i (Ici x) * μ A`.
Then for every threshold `t : ℝ`,
`μ {ω | t ≤ ∑ i, X i ω} ≤ (Measure.pi ν) {y | t ≤ ∑ i, y i}`. -/
theorem sum_domination_of_condTail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) :
    ∀ (k : ℕ) {X : Fin k → Ω → ℝ} {ν : Fin k → Measure ℝ}
      [∀ i, IsProbabilityMeasure (ν i)]
      (_hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
      (_hdom : ∀ i : Fin k, ∀ x : ℝ, ∀ A, MeasurableSet[ℱ i.val] A →
        μ (A ∩ {ω | x ≤ X i ω}) ≤ ν i (Ici x) * μ A)
      (t : ℝ),
      μ {ω | t ≤ ∑ i : Fin k, X i ω} ≤ (Measure.pi ν) {y | t ≤ ∑ i : Fin k, y i}
  | 0, X, ν, _, _, _, t => by
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    by_cases ht : t ≤ 0
    · have h1 : {ω : Ω | t ≤ (0 : ℝ)} = Set.univ := by ext; simp [ht]
      have h2 : {y : Fin 0 → ℝ | t ≤ (0 : ℝ)} = Set.univ := by ext; simp [ht]
      rw [h1, h2, measure_univ, measure_univ]
    · have h1 : {ω : Ω | t ≤ (0 : ℝ)} = ∅ := by ext; simp [ht]
      have h2 : {y : Fin 0 → ℝ | t ≤ (0 : ℝ)} = ∅ := by ext; simp [ht]
      rw [h1, h2, measure_empty, measure_empty]
  | k + 1, X, ν, hν, hX_meas, hdom, t => by
    let S : Ω → ℝ := fun ω => ∑ i : Fin k, X i.castSucc ω
    let Xlast : Ω → ℝ := X (Fin.last k)
    let ν' : Fin k → Measure ℝ := fun i => ν i.castSucc
    let νlast : Measure ℝ := ν (Fin.last k)
    have hS_Fk : Measurable[ℱ k] S := by
      refine Finset.measurable_sum Finset.univ fun i _ => ?_
      exact (hX_meas i.castSucc).mono (ℱ.mono (Nat.succ_le_of_lt i.isLt)) le_rfl
    have hS_m₀ : Measurable[m₀] S := hS_Fk.mono (ℱ.le k) le_rfl
    have hXlast_m₀ : Measurable[m₀] Xlast := (hX_meas (Fin.last k)).mono (ℱ.le _) le_rfl
    -- Step 1: bound the last variable at the `ℱ k`-measurable threshold `t - S ω`.
    have hsum_eq : {ω | t ≤ ∑ i : Fin (k + 1), X i ω} = {ω | t - S ω ≤ Xlast ω} := by
      ext ω
      simp only [mem_ofPred_eq, Fin.sum_univ_castSucc, S, Xlast]
      exact sub_le_iff_le_add'.symm
    have hstep1 : μ {ω | t ≤ ∑ i : Fin (k + 1), X i ω} ≤
        ∫⁻ ω, νlast (Ici (t - S ω)) ∂μ := by
      rw [hsum_eq]
      exact measure_le_lintegral_tail_of_condTail (ℱ.le k) (measurable_const.sub hS_Fk)
        hXlast_m₀ (hdom (Fin.last k))
    -- Step 2: Tonelli swap to integrate `μ {ω | t - y ≤ S ω}` over `y` against `νlast`.
    let E₁ : Set (Ω × ℝ) := {p | t ≤ S p.1 + p.2}
    have hE₁_meas : MeasurableSet E₁ :=
      measurableSet_le measurable_const ((hS_m₀.comp measurable_fst).add measurable_snd)
    have hinner₁ : ∀ ω : Ω,
        νlast (Ici (t - S ω)) = ∫⁻ y, E₁.indicator (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂νlast := by
      intro ω
      have hslice : (fun y : ℝ => E₁.indicator (fun _ => (1 : ℝ≥0∞)) (ω, y)) =
          (Ici (t - S ω)).indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext y
        by_cases h : t ≤ S ω + y
        · simp [E₁, h, sub_le_iff_le_add'.mpr h]
        · have h' : ¬ t - S ω ≤ y := fun hc => h (sub_le_iff_le_add'.mp hc)
          simp [E₁, h, h']
      rw [hslice, lintegral_indicator measurableSet_Ici, setLIntegral_one]
    have hinner₂ : ∀ y : ℝ,
        ∫⁻ ω, E₁.indicator (fun _ => (1 : ℝ≥0∞)) (ω, y) ∂μ = μ {ω | t - y ≤ S ω} := by
      intro y
      have hslice : (fun ω : Ω => E₁.indicator (fun _ => (1 : ℝ≥0∞)) (ω, y)) =
          {ω | t - y ≤ S ω}.indicator (fun _ => (1 : ℝ≥0∞)) := by
        ext ω
        by_cases h : t ≤ S ω + y
        · simp [E₁, h]
        · simp [E₁, h]
      have hset_meas : MeasurableSet[m₀] {ω | t - y ≤ S ω} :=
        measurableSet_le measurable_const hS_m₀
      rw [hslice, lintegral_indicator hset_meas, setLIntegral_one]
    have hswap : ∫⁻ ω, νlast (Ici (t - S ω)) ∂μ = ∫⁻ y, μ {ω | t - y ≤ S ω} ∂νlast := by
      simp_rw [hinner₁]
      have hunc : AEMeasurable
          (Function.uncurry fun ω y => E₁.indicator (fun _ => (1 : ℝ≥0∞)) (ω, y))
          (μ.prod νlast) :=
        (measurable_const.indicator hE₁_meas).aemeasurable
      rw [lintegral_lintegral_swap hunc]
      simp_rw [hinner₂]
    -- Step 3: apply the induction hypothesis at every threshold `t - y`.
    have hih : ∀ y : ℝ, μ {ω | t - y ≤ S ω} ≤ (Measure.pi ν') {z | t - y ≤ ∑ i : Fin k, z i} :=
      fun y =>
        sum_domination_of_condTail ℱ k (X := fun i => X i.castSucc) (ν := ν')
          (fun i => hX_meas i.castSucc) (fun i => hdom i.castSucc) (t - y)
    -- Step 4: identify the product integral with `(Measure.pi ν) {z | t ≤ ∑ i, z i}`.
    let E₂ : Set (ℝ × (Fin k → ℝ)) := {p | t ≤ p.1 + ∑ i : Fin k, p.2 i}
    have hE₂_meas : MeasurableSet E₂ :=
      measurableSet_le measurable_const
        (measurable_fst.add (Finset.measurable_sum Finset.univ fun i _ =>
          (measurable_pi_apply i).comp measurable_snd))
    have hprod_eq :
        ∫⁻ y, (Measure.pi ν') {z | t - y ≤ ∑ i : Fin k, z i} ∂νlast =
          (Measure.pi ν) {z | t ≤ ∑ i : Fin (k + 1), z i} := by
      have hslice : ∀ y : ℝ,
          (Measure.pi ν') {z | t - y ≤ ∑ i : Fin k, z i} =
            ∫⁻ z, E₂.indicator (fun _ => (1 : ℝ≥0∞)) (y, z) ∂(Measure.pi ν') := fun y => by
        have hfun : (fun z : Fin k → ℝ => E₂.indicator (fun _ => (1 : ℝ≥0∞)) (y, z)) =
            {z | t - y ≤ ∑ i : Fin k, z i}.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext z
          by_cases h : t ≤ y + ∑ i : Fin k, z i
          · have h' : t - y ≤ ∑ i : Fin k, z i := sub_le_iff_le_add'.mpr h
            simp only [Set.indicator_of_mem (show (y, z) ∈ E₂ from h),
              Set.indicator_of_mem (show z ∈ {z | t - y ≤ ∑ i : Fin k, z i} from h')]
          · have h' : ¬ t - y ≤ ∑ i : Fin k, z i := fun hc => h (sub_le_iff_le_add'.mp hc)
            simp only [Set.indicator_of_notMem (show (y, z) ∉ E₂ from h),
              Set.indicator_of_notMem (show z ∉ {z | t - y ≤ ∑ i : Fin k, z i} from h')]
        have hmeas_z : MeasurableSet {z : Fin k → ℝ | t - y ≤ ∑ i : Fin k, z i} :=
          measurableSet_le measurable_const
            (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
        rw [hfun, lintegral_indicator hmeas_z, setLIntegral_one]
      simp_rw [hslice]
      rw [← lintegral_prod _ (measurable_const.indicator hE₂_meas).aemeasurable,
        lintegral_indicator hE₂_meas, setLIntegral_one]
      have hmp := measurePreserving_piFinSuccAbove ν (Fin.last k)
      have hν'_eq : (fun j : Fin k => ν ((Fin.last k).succAbove j)) = ν' := by
        ext j; simp [ν', Fin.succAbove_last]
      rw [hν'_eq] at hmp
      rw [← hmp.measure_preimage hE₂_meas.nullMeasurableSet]
      congr 1
      ext z
      simp only [mem_preimage, mem_ofPred_eq, E₂, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.insertNthEquiv_symm_apply, Fin.removeNth, Fin.sum_univ_castSucc, Fin.succAbove_last]
      constructor <;> intro h <;> linarith
    calc μ {ω | t ≤ ∑ i : Fin (k + 1), X i ω}
        ≤ ∫⁻ ω, νlast (Ici (t - S ω)) ∂μ := hstep1
      _ = ∫⁻ y, μ {ω | t - y ≤ S ω} ∂νlast := hswap
      _ ≤ ∫⁻ y, (Measure.pi ν') {z | t - y ≤ ∑ i : Fin k, z i} ∂νlast := lintegral_mono hih
      _ = (Measure.pi ν) {z | t ≤ ∑ i : Fin (k + 1), z i} := hprod_eq

/-- Real-valued (`μ.real`) form of `sum_domination_of_condTail`. -/
theorem sum_domination_of_condTail_real
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} {X : Fin k → Ω → ℝ} {ν : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)]
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hdom : ∀ i : Fin k, ∀ x : ℝ, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | x ≤ X i ω}) ≤ (ν i).real (Ici x) * μ.real A)
    (t : ℝ) :
    μ.real {ω | t ≤ ∑ i : Fin k, X i ω} ≤ (Measure.pi ν).real {y | t ≤ ∑ i : Fin k, y i} := by
  have hdom' : ∀ i : Fin k, ∀ x : ℝ, ∀ A, MeasurableSet[ℱ i.val] A →
      μ (A ∩ {ω | x ≤ X i ω}) ≤ ν i (Ici x) * μ A := fun i x A hA => by
    have h := hdom i x A hA
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (A ∩ {ω | x ≤ X i ω})),
      ← ENNReal.ofReal_toReal (measure_ne_top (ν i) (Ici x)),
      ← ENNReal.ofReal_toReal (measure_ne_top μ A),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using h)
  have hle := sum_domination_of_condTail ℱ k hX_meas hdom' t
  simpa [measureReal_def] using ENNReal.toReal_mono (measure_ne_top (Measure.pi ν) _) hle

/-- Conditional-expectation form of `sum_domination_of_condTail_real`. -/
theorem sum_domination_of_condExp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} {X : Fin k → Ω → ℝ} {ν : Fin k → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)]
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hdom : ∀ i : Fin k, ∀ x : ℝ,
      μ[{ω | x ≤ X i ω}.indicator (fun _ => (1 : ℝ)) | ℱ i.val] ≤ᵐ[μ]
        fun _ => (ν i).real (Ici x))
    (t : ℝ) :
    μ.real {ω | t ≤ ∑ i : Fin k, X i ω} ≤ (Measure.pi ν).real {y | t ≤ ∑ i : Fin k, y i} := by
  refine sum_domination_of_condTail_real ℱ hX_meas (fun i x A hA => ?_) t
  have hE : MeasurableSet[m₀] {ω | x ≤ X i ω} :=
    measurableSet_le measurable_const ((hX_meas i).mono (ℱ.le _) le_rfl)
  rw [mul_comm]
  exact measureReal_inter_le_of_condExp_indicator_le (ℱ.le i.val) hE (hdom i x) hA

end SumDomination

section ShiftedExpDomination

/-- The shifted exponential distribution: law of `α · (1 + E / β)` where `E` is exponential of
mean `1` (`expMeasure 1`). Its upper tail at `(1 + δ) · α` is `exp (-δ · β)` for every `δ > 0`. -/
noncomputable def shiftedExpMeasure (α β : ℝ) : Measure ℝ :=
  (expMeasure 1).map (fun e => α * (1 + e / β))

instance isProbabilityMeasure_shiftedExpMeasure (α β : ℝ) :
    IsProbabilityMeasure (shiftedExpMeasure α β) := by
  unfold shiftedExpMeasure
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (isProbabilityMeasure_expMeasure zero_lt_one)

private lemma expMeasure_one_apply_singleton (u : ℝ) : expMeasure 1 {u} = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ (measurableSet_singleton u)]
  simp [Measure.restrict_singleton]

/-- Upper tail of the standard exponential distribution `expMeasure 1`:
`(expMeasure 1) [u, ∞) = exp (-u)` for `u ≥ 0` and `1` for `u ≤ 0`. -/
theorem expMeasure_one_Ici (u : ℝ) :
    expMeasure 1 (Ici u) = if 0 ≤ u then ENNReal.ofReal (Real.exp (-u)) else 1 := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hcompl : Ici u = (Iio u)ᶜ := Set.compl_Iio.symm
  rw [hcompl, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ]
  have hIio : expMeasure 1 (Iio u) = expMeasure 1 (Iic u) := by
    have hunion : Iio u ∪ {u} = Iic u := Iio_union_right
    have hdisj : Disjoint (Iio u) {u} := Set.disjoint_singleton_right.mpr (lt_irrefl u)
    rw [← hunion, measure_union hdisj (measurableSet_singleton u),
      expMeasure_one_apply_singleton, add_zero]
  have hIic : expMeasure 1 (Iic u) = ENNReal.ofReal (if 0 ≤ u then 1 - Real.exp (-u) else 0) := by
    have h := lintegral_exponentialPDF_eq_antiDeriv zero_lt_one u
    simpa [expMeasure, gammaMeasure, gammaPDF, exponentialPDF, exponentialPDFReal, one_mul,
      withDensity_apply _ measurableSet_Iic] using h
  rw [hIio, hIic]
  split_ifs with hu
  · have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (sub_nonneg.mpr hle)]
    ring_nf
  · simp

/-- Upper tail of `shiftedExpMeasure α β` (`α > 0`, `β > 0`):
`1` for `x ≤ α`, and `exp (-((x - α) / α) * β)` for `α < x`. -/
theorem shiftedExpMeasure_Ici {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (x : ℝ) :
    shiftedExpMeasure α β (Ici x) =
      if x ≤ α then 1 else ENNReal.ofReal (Real.exp (-((x - α) / α) * β)) := by
  unfold shiftedExpMeasure
  rw [Measure.map_apply (by fun_prop) measurableSet_Ici]
  have hpre : (fun e : ℝ => α * (1 + e / β)) ⁻¹' Ici x = Ici ((x - α) / α * β) := by
    ext e
    simp only [mem_preimage, mem_Ici]
    constructor
    · intro h
      have h1 : x / α ≤ 1 + e / β := by
        rw [div_le_iff₀ hα]; linarith
      have h2 : (x - α) / α ≤ e / β := by
        rw [sub_div, div_self hα.ne']; linarith
      exact (le_div_iff₀ hβ).mp h2
    · intro h
      have h1 : (x - α) / α ≤ e / β := (le_div_iff₀ hβ).mpr h
      have h2 : x / α ≤ 1 + e / β := by
        rw [sub_div, div_self hα.ne'] at h1; linarith
      have h3 : x ≤ α * (1 + e / β) := by
        have := (div_le_iff₀ hα).mp h2; linarith
      exact h3
  rw [hpre, expMeasure_one_Ici]
  by_cases hx : x ≤ α
  · simp only [hx, ↓reduceIte]
    split_ifs with h1
    · have hxα : x = α := by
        have hdiv : 0 ≤ (x - α) / α := nonneg_of_mul_nonneg_left h1 hβ
        have hsub : 0 ≤ x - α := by
          have := mul_nonneg hdiv hα.le
          rwa [div_mul_cancel₀ _ hα.ne'] at this
        linarith
      simp [hxα]
    · rfl
  · simp only [hx, ↓reduceIte]
    push Not at hx
    have hpos : 0 ≤ (x - α) / α * β := (mul_pos (div_pos (sub_pos.mpr hx) hα) hβ).le
    simp only [hpos, ↓reduceIte]
    congr 2; ring

/-- For `α, β, δ > 0`, `shiftedExpMeasure α β` has exact tail `exp (-δ * β)` at `(1 + δ) * α`. -/
theorem shiftedExpMeasure_real_tail {α β δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hδ : 0 < δ) :
    (shiftedExpMeasure α β).real (Ici ((1 + δ) * α)) = Real.exp (-δ * β) := by
  have hgt : ¬ (1 + δ) * α ≤ α := by nlinarith
  rw [measureReal_def, shiftedExpMeasure_Ici hα hβ, ite_eq_right (fun h => (hgt h).elim),
    ENNReal.toReal_ofReal (Real.exp_pos _).le]
  congr 1
  field_simp [hα.ne']
  ring

/-- A conditional exponential upper tail `Pr[X ≥ (1 + δ) α | m] ≤ exp (-δ β)` for all `δ > 0`
implies conditional stochastic domination by `shiftedExpMeasure α β` at every threshold `x : ℝ`. -/
theorem condTail_le_shiftedExpMeasure
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    {X : Ω → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (htail : ∀ δ > 0, ∀ A, MeasurableSet[m] A →
      μ.real (A ∩ {ω | (1 + δ) * α ≤ X ω}) ≤ μ.real A * Real.exp (-δ * β))
    (x : ℝ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ.real (A ∩ {ω | x ≤ X ω}) ≤ (shiftedExpMeasure α β).real (Ici x) * μ.real A := by
  by_cases hx : x ≤ α
  · have h1 : (shiftedExpMeasure α β).real (Ici x) = 1 := by
      rw [measureReal_def, shiftedExpMeasure_Ici hα hβ, ite_eq_left hx, ENNReal.toReal_one]
    rw [h1, one_mul]
    exact measureReal_mono Set.inter_subset_left
  · push Not at hx
    set δ : ℝ := (x - α) / α
    have hδ : 0 < δ := div_pos (sub_pos.mpr hx) hα
    have hx_eq : x = (1 + δ) * α := by
      simp only [δ]; field_simp [hα.ne']; ring
    rw [hx_eq, shiftedExpMeasure_real_tail hα hβ hδ, mul_comm (Real.exp (-δ * β)) (μ.real A)]
    exact htail δ hδ A hA

/-- **Proposition 10.3 for adapted variables via stochastic domination (set-measure form).**

Let `X_0, …, X_{k-1}` (`k ≥ 1`) be real random variables adapted to a filtration `ℱ` (`X i` is
`ℱ (i + 1)`-measurable), with parameters `α_i, β_i > 0`. Suppose that for every `i`, every
`δ > 0`, and every `ℱ i`-measurable set `A`,
`μ.real (A ∩ {ω | (1 + δ) * α i ≤ X i ω}) ≤ μ.real A * exp (-δ * β i)`.
Then `∑ X_i` is stochastically dominated by the sum of independent shifted exponential variables
`Y_i = α_i (1 + E_i / β_i)` (`sum_domination_of_condTail_real`), and applying `proposition_10_3_finset`
to those independent variables yields, for every `t : ℝ`,
`μ.real {ω | ∑ i, α i + t ≤ ∑ i, X i ω} ≤ exp (-(min_i β_i / (2 α_i)) · (t - 2 ∑ α_i / β_i))`. -/
theorem proposition_10_3_of_condTail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (htail : ∀ i : Fin k, ∀ δ > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ) * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ * β i))
    (t : ℝ) :
    μ.real {ω | (∑ i, α i) + t ≤ ∑ i, X i ω} ≤
      Real.exp (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
        (t - 2 * ∑ i, α i / β i)) := by
  let ν : Fin k → Measure ℝ := fun i => shiftedExpMeasure (α i) (β i)
  have hdom : μ.real {ω | (∑ i, α i) + t ≤ ∑ i, X i ω} ≤
      (Measure.pi ν).real {y | (∑ i, α i) + t ≤ ∑ i, y i} :=
    sum_domination_of_condTail_real ℱ hX_meas
      (fun i x A hA => condTail_le_shiftedExpMeasure (hα i) (hβ i) (htail i) x hA)
      ((∑ i, α i) + t)
  have hY_meas : ∀ i : Fin k, Measurable (fun y : Fin k → ℝ => y i) :=
    fun i => measurable_pi_apply i
  have hY_indep : iIndepFun (fun (i : Fin k) (y : Fin k → ℝ) => y i) (Measure.pi ν) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hY_tail : ∀ i ∈ (Finset.univ : Finset (Fin k)), ∀ δ > 0,
      (Measure.pi ν).real {y | (1 + δ) * α i ≤ y i} ≤ Real.exp (-δ * β i) := by
    intro i _ δ hδ
    have hmp := MeasureTheory.measurePreserving_eval ν i
    have heq : (Measure.pi ν).real {y : Fin k → ℝ | (1 + δ) * α i ≤ y i} =
        (ν i).real (Ici ((1 + δ) * α i)) := by
      have hpre : (Function.eval i : (Fin k → ℝ) → ℝ) ⁻¹' Ici ((1 + δ) * α i) =
          {y : Fin k → ℝ | (1 + δ) * α i ≤ y i} := rfl
      rw [measureReal_def, measureReal_def, ← hpre, hmp.measure_preimage measurableSet_Ici.nullMeasurableSet]
    rw [heq, shiftedExpMeasure_real_tail (hα i) (hβ i) hδ]
  exact hdom.trans (proposition_10_3_finset Finset.univ_nonempty hY_meas hY_indep
    (fun i _ => hα i) (fun i _ => hβ i) hY_tail t)

/-- Conditional-expectation form of `proposition_10_3_of_condTail`. -/
theorem proposition_10_3_of_condExp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (htail : ∀ i : Fin k, ∀ δ > 0,
      μ[{ω | (1 + δ) * α i ≤ X i ω}.indicator (fun _ => (1 : ℝ)) | ℱ i.val] ≤ᵐ[μ]
        fun _ => Real.exp (-δ * β i))
    (t : ℝ) :
    μ.real {ω | (∑ i, α i) + t ≤ ∑ i, X i ω} ≤
      Real.exp (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
        (t - 2 * ∑ i, α i / β i)) := by
  refine proposition_10_3_of_condTail ℱ hX_meas hα hβ (fun i δ hδ A hA => ?_) t
  have hE : MeasurableSet[m₀] {ω | (1 + δ) * α i ≤ X i ω} :=
    measurableSet_le measurable_const ((hX_meas i).mono (ℱ.le _) le_rfl)
  exact measureReal_inter_le_of_condExp_indicator_le (ℱ.le i.val) hE (htail i δ hδ) hA

end ShiftedExpDomination

end Vizing
