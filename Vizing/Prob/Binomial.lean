module

public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Process.Filtration
public import Vizing.Prob.Domination
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Basic

/-!
# Binomial stochastic domination, lower tail, and Lemma 10.1

This file formalizes the binomial domination step, the lower-tail Chernoff bound for the binomial
distribution, and the tail inequality of Lemma 10.1 (`logn.tex:48-55`, Section 10) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3).

This proves the binomial tail bound cited in Lemma 10.1.

## Main results

* `Vizing.bernoulliPi`: the product measure of `N` independent `Bernoulli(p)` variables on
  `Fin N → ℝ` (whose coordinate sum has the `Bin(N, p)` distribution).
* `Vizing.binomial_domination_of_setIntegral` and `Vizing.binomial_domination_of_condExp`:
  for adapted `{0, 1}`-valued indicators `X_0, …, X_{N-1}` with conditional success probability at
  least `p` given `ℱ_i`, `∑_{i < N} X_i` stochastically dominates `Bin(N, p)`:
  `Pr[∑_{i < N} X_i ≤ r] ≤ Pr[Bin(N, p) ≤ r]`, proved from `Vizing.sum_domination_of_condTail_real`
  applied to `1 - X_i`.
* `Vizing.binomial_lower_tail` and `Vizing.binomial_lower_tail_le`: the lower-tail Chernoff bound
  `Pr[Bin(N, p) ≤ (1 - η) N p] ≤ exp (-η² N p / 2)` for independent Bernoulli variables.
* `Vizing.lemma_10_1_tail_prefix`, `Vizing.lemma_10_1_tail_of_setIntegral`, and
  `Vizing.lemma_10_1_tail`: Lemma 10.1's tail bound `Pr[t ≥ (1 + δ) · 8 s] ≤ exp (-δ λ / 100)`
  whenever `λ / 100 ≤ s`, proved as in `logn.tex:48-55` by reducing `t ≥ N` to `S_{N-1} < s`,
  dominating `S_{N-1}` by `Bin(N - 1, 1/4)`, and applying the binomial lower-tail bound.
  (The middle expression at `logn.tex:52` is wrong as written, but the binomial lower-tail bound
  still yields the paper's final bound `exp (-δ λ / 100)`.)
-/

public section

open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal BigOperators ProbabilityTheory

namespace Vizing

/-- Product of `N` independent `Bernoulli(p)` laws on `{0, 1} ⊆ ℝ`: the coordinate sum
`fun z => ∑ i : Fin N, z i` under `bernoulliPi N p` has the `Bin(N, p)` distribution. -/
noncomputable def bernoulliPi (N : ℕ) (p : I) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p)

instance isProbabilityMeasure_bernoulliPi (N : ℕ) (p : I) :
    IsProbabilityMeasure (bernoulliPi N p) := by
  unfold bernoulliPi
  infer_instance

section Elementary

/-- Elementary exponential upper bound `exp (-x) ≤ 1 - x + x² / 2` for `x ≥ 0`. -/
private lemma exp_neg_le_one_sub_add_sq_div_two {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
  let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt g (-1 + u + Real.exp (-u)) u := fun u _ => by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
      simpa [Pi.sub_def] using h
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
      have hp := (hasDerivAt_pow 2 u).div_const (2 : ℝ)
      convert hp using 1
      ring
    have h3 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-u)) u := by
      have hn : HasDerivAt (fun t : ℝ => -t) (-1) u := (hasDerivAt_id u).neg
      simpa using hn.exp
    have h4 := (h1.add h2).sub h3
    convert h4 using 1
    ring
  have hmono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
    · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [(hderiv u (interior_subset hu)).deriv]
      linarith [Real.add_one_le_exp (-u)]
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
    add_zero, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

/-- Monotonicity of the binomial lower-tail Chernoff exponent `(μ - r)² / (2 μ)` in `μ`
for `0 ≤ r ≤ μ₁ ≤ μ₂` and `0 < μ₁`. -/
private lemma chernoff_exponent_mono {r μ₁ μ₂ : ℝ} (hr : 0 ≤ r) (hμ₁ : 0 < μ₁)
    (h1 : r ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    (μ₁ - r) ^ 2 / (2 * μ₁) ≤ (μ₂ - r) ^ 2 / (2 * μ₂) := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (μ₂ - r) ^ 2 * (2 * μ₁) - (μ₁ - r) ^ 2 * (2 * μ₂) =
      2 * (μ₂ - μ₁) * (μ₁ * μ₂ - r ^ 2) := by ring
  have hprod : r ^ 2 ≤ μ₁ * μ₂ := by nlinarith
  have hnonneg : 0 ≤ 2 * (μ₂ - μ₁) * (μ₁ * μ₂ - r ^ 2) := by
    have : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr h12
    have : 0 ≤ μ₁ * μ₂ - r ^ 2 := sub_nonneg.mpr hprod
    positivity
  linarith

private lemma sum_binary_exists_nat {Ω : Type*} {X : ℕ → Ω → ℝ}
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1) (k : ℕ) (ω : Ω) :
    ∃ m : ℕ, ∑ i ∈ Finset.range k, X i ω = (m : ℝ) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    rw [Finset.sum_range_succ, hm]
    rcases hbin k ω with h0 | h1
    · exact ⟨m, by simp [h0]⟩
    · exact ⟨m + 1, by simp [h1]⟩

end Elementary

section BinomialDomination

private lemma map_one_sub_bernoulliMeasure (p : I) :
    Ber((1 : ℝ), (0 : ℝ), σ p).map (fun x : ℝ => 1 - x) = Ber((1 : ℝ), (0 : ℝ), p) := by
  rw [map_bernoulliMeasure]
  simp only [sub_self, sub_zero, bernoulliMeasure_def, symm_symm]
  exact add_comm _ _

/-- **Stochastic domination of adapted indicators by `Bin(N, p)` (set-integral form).**

Let `X_0, …, X_{N-1}` be `{0, 1}`-valued random variables adapted to a filtration `ℱ` (`X i` is
`ℱ (i + 1)`-measurable), such that for every `i < N` and every `ℱ i`-measurable set `A`,
`μ.real A * p ≤ ∫ ω in A, X i ω ∂μ`. Then for every `r : ℝ`,
`Pr[∑_{i < N} X_i ≤ r] ≤ Pr[Bin(N, p) ≤ r]`.

Proved from `Vizing.sum_domination_of_condTail_real` applied to the failure indicators `1 - X_i`,
dominated by independent `Bernoulli(1 - p)` variables. -/
theorem binomial_domination_of_setIntegral
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) (N : ℕ)
    {X : ℕ → Ω → ℝ} (p : I)
    (hX_meas : ∀ i < N, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i < N, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i < N, ∀ A, MeasurableSet[ℱ i] A → μ.real A * (p : ℝ) ≤ ∫ ω in A, X i ω ∂μ)
    (r : ℝ) :
    μ.real {ω | ∑ i ∈ Finset.range N, X i ω ≤ r} ≤
      (bernoulliPi N p).real {z | ∑ i : Fin N, z i ≤ r} := by
  let Z : Fin N → Ω → ℝ := fun i ω => 1 - X i.val ω
  let ν : Fin N → Measure ℝ := fun _ => Ber((1 : ℝ), (0 : ℝ), σ p)
  have hZ_meas : ∀ i : Fin N, Measurable[ℱ (i.val + 1)] (Z i) := fun i =>
    measurable_const.sub (hX_meas i.val i.isLt)
  -- Verify conditional upper-tail domination of `Z i = 1 - X i` by `Ber(1, 0, 1 - p)`.
  have hdom : ∀ i : Fin N, ∀ x : ℝ, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | x ≤ Z i ω}) ≤ (ν i).real (Ici x) * μ.real A := by
    intro i x A hA
    by_cases hx0 : x ≤ 0
    · have h1 : (ν i).real (Ici x) = 1 :=
        bernoulliMeasure_real_apply_of_mem_of_mem (σ p) measurableSet_Ici
          (show x ≤ (1 : ℝ) by linarith) hx0
      rw [h1, one_mul]
      exact measureReal_mono Set.inter_subset_left
    · push Not at hx0
      by_cases hx1 : x ≤ 1
      · have h1 : (ν i).real (Ici x) = 1 - (p : ℝ) := by
          have hmem : (1 : ℝ) ∈ Ici x := hx1
          have hnot : (0 : ℝ) ∉ Ici x := not_le.mpr hx0
          rw [bernoulliMeasure_real_apply_of_mem_of_notMem (σ p) measurableSet_Ici hmem hnot,
            coe_symm_eq]
        rw [h1]
        have hXi_m₀ : Measurable[m₀] (X i.val) :=
          (hX_meas i.val i.isLt).mono (ℱ.le _) le_rfl
        have hA₀ : MeasurableSet[m₀] A := ℱ.le i.val _ hA
        -- Identify `{x ≤ 1 - X i}` with `{X i = 0}` and express `∫ in A, X i` as `μ.real (A ∩ {X i = 1})`.
        have hE0 : {ω | x ≤ Z i ω} = {ω | X i.val ω = 0} := by
          ext ω
          simp only [mem_ofPred_eq, Z]
          rcases hX_bin i.val i.isLt ω with h | h <;> simp [h] <;> linarith
        have hX_ind : X i.val = {ω | X i.val ω = 1}.indicator (fun _ => (1 : ℝ)) := by
          ext ω
          rcases hX_bin i.val i.isLt ω with h | h <;> simp [h]
        have hE1_meas : MeasurableSet[m₀] {ω | X i.val ω = 1} :=
          measurableSet_eq_fun hXi_m₀ measurable_const
        have hE0_meas : MeasurableSet[m₀] {ω | X i.val ω = 0} :=
          measurableSet_eq_fun hXi_m₀ measurable_const
        have hint_eq : ∫ ω in A, X i.val ω ∂μ = μ.real (A ∩ {ω | X i.val ω = 1}) := by
          conv_lhs => rw [hX_ind]
          rw [setIntegral_indicator hE1_meas, setIntegral_const, smul_eq_mul, mul_one]
        have hunion : A = (A ∩ {ω | X i.val ω = 0}) ∪ (A ∩ {ω | X i.val ω = 1}) := by
          ext ω
          simp only [mem_union, mem_inter_iff, mem_ofPred_eq]
          constructor
          · intro hωA
            rcases hX_bin i.val i.isLt ω with h | h
            · exact Or.inl ⟨hωA, h⟩
            · exact Or.inr ⟨hωA, h⟩
          · rintro (⟨hωA, _⟩ | ⟨hωA, _⟩) <;> exact hωA
        have hdisj : Disjoint (A ∩ {ω | X i.val ω = 0}) (A ∩ {ω | X i.val ω = 1}) :=
          Set.disjoint_left.mpr fun ω ⟨_, h0⟩ ⟨_, h1'⟩ => by
            simp only [mem_ofPred_eq] at h0 h1'; linarith
        have hadd : μ.real A =
            μ.real (A ∩ {ω | X i.val ω = 0}) + μ.real (A ∩ {ω | X i.val ω = 1}) := by
          conv_lhs => rw [hunion]
          exact measureReal_union hdisj (hA₀.inter hE1_meas)
        have hge := hcond i.val i.isLt A hA
        rw [hint_eq] at hge
        rw [hE0]
        linarith
      · push Not at hx1
        have hempty : {ω | x ≤ Z i ω} = ∅ := by
          ext ω
          simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, Z]
          rcases hX_bin i.val i.isLt ω with h | h <;> linarith
        rw [hempty, Set.inter_empty, measureReal_empty]
        exact mul_nonneg measureReal_nonneg measureReal_nonneg
  -- Apply `sum_domination_of_condTail_real` to `Z` at threshold `N - r`.
  have hsum_eq : {ω | ∑ i ∈ Finset.range N, X i ω ≤ r} =
      {ω | (N : ℝ) - r ≤ ∑ i : Fin N, Z i ω} := by
    ext ω
    simp only [mem_ofPred_eq, Z, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Fin.sum_univ_eq_sum_range (fun i => X i ω)]
    constructor <;> intro h <;> linarith
  rw [hsum_eq]
  refine (sum_domination_of_condTail_real ℱ hZ_meas hdom ((N : ℝ) - r)).trans_eq ?_
  -- Transform `Ber(1, 0, 1 - p)^N` to `Ber(1, 0, p)^N` via `y ↦ (fun i => 1 - y i)`.
  let flip : (Fin N → ℝ) → (Fin N → ℝ) := fun y i => 1 - y i
  have hflip_meas : Measurable flip :=
    measurable_pi_iff.mpr fun i => measurable_const.sub (measurable_pi_apply i)
  have hmap : (Measure.pi ν).map flip = bernoulliPi N p := by
    have h1 := Measure.pi_map_pi (μ := ν) (f := fun (_ : Fin N) (x : ℝ) => 1 - x)
      (fun _ => (measurable_const.sub measurable_id).aemeasurable)
    have hfun : (fun _ : Fin N => (Ber((1 : ℝ), (0 : ℝ), σ p)).map fun x : ℝ => 1 - x) =
        fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p) :=
      funext fun _ => map_one_sub_bernoulliMeasure p
    change (Measure.pi ν).map (fun x i => 1 - x i) = Measure.pi fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p)
    rw [h1]
    exact congrArg Measure.pi hfun
  have hS_meas : MeasurableSet {z : Fin N → ℝ | ∑ i : Fin N, z i ≤ r} :=
    measurableSet_le (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i)
      measurable_const
  have hpre : flip ⁻¹' {z : Fin N → ℝ | ∑ i : Fin N, z i ≤ r} =
      {y : Fin N → ℝ | (N : ℝ) - r ≤ ∑ i : Fin N, y i} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, flip, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [← hmap, measureReal_def, measureReal_def, Measure.map_apply hflip_meas hS_meas, hpre]

/-- Conditional-expectation form of `binomial_domination_of_setIntegral`. -/
theorem binomial_domination_of_condExp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀) (N : ℕ)
    {X : ℕ → Ω → ℝ} (p : I)
    (hX_meas : ∀ i < N, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i < N, ∀ ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i < N, (fun _ => (p : ℝ)) ≤ᵐ[μ] μ[X i | ℱ i])
    (r : ℝ) :
    μ.real {ω | ∑ i ∈ Finset.range N, X i ω ≤ r} ≤
      (bernoulliPi N p).real {z | ∑ i : Fin N, z i ≤ r} := by
  refine binomial_domination_of_setIntegral ℱ N p hX_meas hX_bin (fun i hi A hA => ?_) r
  have hX_int : Integrable (X i) μ := by
    refine Integrable.of_bound ((hX_meas i hi).mono (ℱ.le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rcases hX_bin i hi ω with h | h <;> simp [h]
  exact le_setIntegral_of_const_le_condExp (ℱ.le i) hX_int (hcond i hi) hA

end BinomialDomination

section BinomialLowerTail

/-- **Lower-tail Chernoff bound for the binomial distribution `Bin(N, p)`.**

For independent `Bernoulli(p)` variables (`bernoulliPi N p`) and any `η ≥ 0`,
`Pr[Bin(N, p) ≤ (1 - η) N p] ≤ exp (-η² N p / 2)`. -/
theorem binomial_lower_tail (N : ℕ) (p : I) {η : ℝ} (hη : 0 ≤ η) :
    (bernoulliPi N p).real {z | ∑ i : Fin N, z i ≤ (1 - η) * ((N : ℝ) * (p : ℝ))} ≤
      Real.exp (-η ^ 2 * ((N : ℝ) * (p : ℝ)) / 2) := by
  let P : Measure (Fin N → ℝ) := bernoulliPi N p
  let B : Fin N → (Fin N → ℝ) → ℝ := fun i z => z i
  have hB_meas : ∀ i : Fin N, Measurable (B i) := fun i => measurable_pi_apply i
  have hB_indep : iIndepFun B P :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  -- Per-variable integrability and MGF bound at `-η`
  have hB_int : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun z => Real.exp (-η * B i z)) P := fun i _ => by
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p)) i
    have h1 : Integrable (fun x : ℝ => Real.exp (-η * x)) Ber((1 : ℝ), (0 : ℝ), p) :=
      integrable_bernoulliMeasure 1 0 p _
    exact hmp.integrable_comp_of_integrable h1
  have hsum_int : Integrable (fun z => Real.exp (-η * (∑ i : Fin N, B i) z)) P :=
    hB_indep.integrable_exp_mul_sum hB_meas hB_int
  have hB_mgf : ∀ i : Fin N, mgf (B i) P (-η) ≤ Real.exp (-(p : ℝ) * (1 - Real.exp (-η))) := by
    intro i
    have hmp := MeasureTheory.measurePreserving_eval (fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p)) i
    have hmgf_eq : mgf (B i) P (-η) = ∫ x : ℝ, Real.exp (-η * x) ∂Ber((1 : ℝ), (0 : ℝ), p) := by
      unfold mgf
      have hsm : AEStronglyMeasurable (fun x : ℝ => Real.exp (-η * x))
          (Measure.map (Function.eval i) (Measure.pi fun _ : Fin N => Ber((1 : ℝ), (0 : ℝ), p))) :=
        ((measurable_const.mul measurable_id).exp).aestronglyMeasurable
      rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hsm]
      rfl
    rw [hmgf_eq, integral_bernoulliMeasure]
    simp only [smul_eq_mul, mul_one, mul_zero, Real.exp_zero]
    have hrew : (p : ℝ) * Real.exp (-η) + (1 - (p : ℝ)) = 1 + (-(p : ℝ) * (1 - Real.exp (-η))) := by
      ring
    rw [hrew]
    linarith [Real.add_one_le_exp (-(p : ℝ) * (1 - Real.exp (-η)))]
  have hsum_mgf : mgf (∑ i : Fin N, B i) P (-η) ≤
      Real.exp (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η))) := by
    rw [hB_indep.mgf_sum hB_meas Finset.univ]
    calc ∏ i : Fin N, mgf (B i) P (-η)
        ≤ ∏ _i : Fin N, Real.exp (-(p : ℝ) * (1 - Real.exp (-η))) := by
          gcongr with i _
          · exact fun _ _ => mgf_nonneg
          · exact hB_mgf i
      _ = Real.exp (-(p : ℝ) * (1 - Real.exp (-η))) ^ N := by simp
      _ = Real.exp (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η))) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hmarkov := measure_le_le_exp_mul_mgf ((1 - η) * ((N : ℝ) * (p : ℝ)))
    (neg_nonpos.mpr hη) hsum_int
  have hexp_le : -(-η) * ((1 - η) * ((N : ℝ) * (p : ℝ))) +
      (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η))) ≤ -η ^ 2 * ((N : ℝ) * (p : ℝ)) / 2 := by
    have hstep := exp_neg_le_one_sub_add_sq_div_two hη
    have hNp : 0 ≤ (N : ℝ) * (p : ℝ) := mul_nonneg (Nat.cast_nonneg N) p.2.1
    have hdiff : -(-η) * ((1 - η) * ((N : ℝ) * (p : ℝ))) +
        (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η))) - (-η ^ 2 * ((N : ℝ) * (p : ℝ)) / 2) =
        ((N : ℝ) * (p : ℝ)) * (Real.exp (-η) - (1 - η + η ^ 2 / 2)) := by ring
    have hnonpos : ((N : ℝ) * (p : ℝ)) * (Real.exp (-η) - (1 - η + η ^ 2 / 2)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hNp (sub_nonpos.mpr hstep)
    linarith
  have hset : {z : Fin N → ℝ | ∑ i : Fin N, z i ≤ (1 - η) * ((N : ℝ) * (p : ℝ))} =
      {z : Fin N → ℝ | (∑ i : Fin N, B i) z ≤ (1 - η) * ((N : ℝ) * (p : ℝ))} := by
    ext z; simp [B]
  rw [hset]
  calc P.real {z | (∑ i : Fin N, B i) z ≤ (1 - η) * ((N : ℝ) * (p : ℝ))}
      ≤ Real.exp (-(-η) * ((1 - η) * ((N : ℝ) * (p : ℝ)))) * mgf (∑ i : Fin N, B i) P (-η) :=
        hmarkov
    _ ≤ Real.exp (-(-η) * ((1 - η) * ((N : ℝ) * (p : ℝ)))) *
          Real.exp (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η))) :=
        mul_le_mul_of_nonneg_left hsum_mgf (Real.exp_pos _).le
    _ = Real.exp (-(-η) * ((1 - η) * ((N : ℝ) * (p : ℝ))) +
          (-((N : ℝ) * (p : ℝ)) * (1 - Real.exp (-η)))) :=
        (Real.exp_add _ _).symm
    _ ≤ Real.exp (-η ^ 2 * ((N : ℝ) * (p : ℝ)) / 2) := Real.exp_le_exp.mpr hexp_le

/-- Absolute-threshold form of `binomial_lower_tail`: for `p > 0`, `N ≥ 1`, and `r ≤ N * p`,
`Pr[Bin(N, p) ≤ r] ≤ exp (-(N p - r)² / (2 N p))`. -/
theorem binomial_lower_tail_le (N : ℕ) (p : I) (hp : 0 < (p : ℝ)) (hN : 0 < N)
    {r : ℝ} (hr : r ≤ (N : ℝ) * (p : ℝ)) :
    (bernoulliPi N p).real {z | ∑ i : Fin N, z i ≤ r} ≤
      Real.exp (-(((N : ℝ) * (p : ℝ) - r) ^ 2 / (2 * ((N : ℝ) * (p : ℝ))))) := by
  have hNp : 0 < (N : ℝ) * (p : ℝ) := mul_pos (Nat.cast_pos.mpr hN) hp
  set η : ℝ := 1 - r / ((N : ℝ) * (p : ℝ))
  have hη : 0 ≤ η := by
    simp only [η, sub_nonneg, div_le_one hNp]
    exact hr
  have h1η : (1 - η) * ((N : ℝ) * (p : ℝ)) = r := by
    simp only [η, sub_sub_cancel]
    exact div_mul_cancel₀ r hNp.ne'
  have hexp : -η ^ 2 * ((N : ℝ) * (p : ℝ)) / 2 =
      -(((N : ℝ) * (p : ℝ) - r) ^ 2 / (2 * ((N : ℝ) * (p : ℝ)))) := by
    simp only [η]
    field_simp [hNp.ne']
  have h := binomial_lower_tail N p hη
  rwa [h1η, hexp] at h

end BinomialLowerTail

section Lemma10_1

/-- **The tail bound of Lemma 10.1 (prefix form, no total stopping time needed).**

If each step `i` succeeds (`X i = 1`) with conditional probability at least `1/4` given `ℱ i`
and `s ≥ 1` satisfies `λ / 100 ≤ s`, then for every `δ > 0`, the event that fewer than `s`
successes occur before step `(1 + δ) · 8 s` has probability at most `exp (-δ λ / 100)`.

Follows `logn.tex:48-55`: with `N = ⌈(1 + δ) · 8 s⌉`, fewer than `s` successes before `N` means
`S_{N-1} ≤ s - 1`, which is dominated by `Bin(N - 1, 1/4)` (`binomial_domination_of_setIntegral`)
and bounded by the binomial lower tail (`binomial_lower_tail_le`). (The middle expression at
`logn.tex:52` is wrong as written, but the binomial lower-tail bound still gives the paper's final
bound `exp (-δ λ / 100)`.) -/
theorem lemma_10_1_tail_prefix
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i, ∀ A, MeasurableSet[ℱ i] A → μ.real A * (1 / 4 : ℝ) ≤ ∫ ω in A, X i ω ∂μ)
    {s : ℕ} (hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ∀ k : ℕ, (k : ℝ) < (1 + δ) * (8 * (s : ℝ)) →
        ∑ i ∈ Finset.range k, X i ω < (s : ℝ)} ≤ Real.exp (-δ * lam / 100) := by
  let p : I := ⟨1 / 4, by norm_num, by norm_num⟩
  set N₀ : ℝ := (1 + δ) * (8 * (s : ℝ))
  have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hN₀_gt8 : (8 : ℝ) < N₀ := by
    simp only [N₀]; nlinarith
  set N : ℕ := ⌈N₀⌉₊
  have hN_gt8 : 8 < N := by
    have : (8 : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₀_gt8 (Nat.le_ceil N₀)
    exact_mod_cast this
  set M : ℕ := N - 1
  have hM_pos : 0 < M := by omega
  have hM_lt : (M : ℝ) < N₀ := by
    have hlt : (N : ℝ) < N₀ + 1 := Nat.ceil_lt_add_one (by linarith)
    simp only [M]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hM_ge : N₀ - 1 ≤ (M : ℝ) := by
    have hge : N₀ ≤ (N : ℝ) := Nat.le_ceil N₀
    simp only [M]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  -- Step 1: fewer than `s` successes before `N₀` implies `S_{N-1} ≤ s - 1`.
  have hsub : {ω | ∀ k : ℕ, (k : ℝ) < N₀ → ∑ i ∈ Finset.range k, X i ω < (s : ℝ)} ⊆
      {ω | ∑ i ∈ Finset.range M, X i ω ≤ (s : ℝ) - 1} := fun ω hω => by
    have hlt : ∑ i ∈ Finset.range M, X i ω < (s : ℝ) := hω M hM_lt
    obtain ⟨m, hm⟩ := sum_binary_exists_nat hX_bin M ω
    have hms : m < s := by
      rw [hm] at hlt
      exact Nat.cast_lt.mp hlt
    have hm1 : (m : ℝ) + 1 ≤ (s : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hms
    show ∑ i ∈ Finset.range M, X i ω ≤ (s : ℝ) - 1
    linarith
  -- Step 2: dominate `S_{N-1}` by `Bin(N - 1, 1/4)`.
  have hdom := binomial_domination_of_setIntegral ℱ M p
    (fun i _ => hX_meas i) (fun i _ => hX_bin i) (fun i _ => hcond i) ((s : ℝ) - 1)
  -- Step 3: apply the binomial lower-tail bound to `Bin(N - 1, 1/4)`.
  set r : ℝ := (s : ℝ) - 1
  set μ₁ : ℝ := (N₀ - 1) * (1 / 4 : ℝ)
  set μM : ℝ := (M : ℝ) * (p : ℝ)
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hs_ge1
  have hμ₁_eq : μ₁ = 2 * (1 + δ) * (s : ℝ) - 1 / 4 := by
    simp only [μ₁, N₀]; ring
  have hμ₁_pos : 0 < μ₁ := by rw [hμ₁_eq]; nlinarith
  have hr_le_μ₁ : r ≤ μ₁ := by rw [hμ₁_eq]; simp only [r]; nlinarith
  have hμ₁_le_μM : μ₁ ≤ μM := by
    change (N₀ - 1) * (1 / 4 : ℝ) ≤ (M : ℝ) * (1 / 4 : ℝ)
    linarith
  have htail := binomial_lower_tail_le M p (by norm_num [p] : (0 : ℝ) < (p : ℝ)) hM_pos
    (hr_le_μ₁.trans hμ₁_le_μM)
  -- Step 4: compare the Chernoff exponent with `δ · s ≥ δ · λ / 100`.
  have hexp_mono := chernoff_exponent_mono hr_nn hμ₁_pos hr_le_μ₁ hμ₁_le_μM
  have hexp_ge : δ * (s : ℝ) ≤ (μ₁ - r) ^ 2 / (2 * μ₁) := by
    rw [le_div_iff₀ (by positivity)]
    have hnum : μ₁ - r = (1 + 2 * δ) * (s : ℝ) + 3 / 4 := by
      rw [hμ₁_eq]; simp only [r]; ring
    rw [hnum, hμ₁_eq]
    nlinarith
  have hexp_lam : δ * lam / 100 ≤ δ * (s : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlam hδ.le
    linarith
  calc μ.real {ω | ∀ k : ℕ, (k : ℝ) < N₀ → ∑ i ∈ Finset.range k, X i ω < (s : ℝ)}
      ≤ μ.real {ω | ∑ i ∈ Finset.range M, X i ω ≤ r} := measureReal_mono hsub
    _ ≤ (bernoulliPi M p).real {z | ∑ i : Fin M, z i ≤ r} := hdom
    _ ≤ Real.exp (-((μM - r) ^ 2 / (2 * μM))) := htail
    _ ≤ Real.exp (-((μ₁ - r) ^ 2 / (2 * μ₁))) := Real.exp_le_exp.mpr (neg_le_neg hexp_mono)
    _ ≤ Real.exp (-(δ * (s : ℝ))) := Real.exp_le_exp.mpr (neg_le_neg hexp_ge)
    _ ≤ Real.exp (-δ * lam / 100) := Real.exp_le_exp.mpr (by linarith)

/-- **The tail bound of Lemma 10.1** (Section 10, `logn.tex:48-55`; set-integral form).

In the proof of Lemma 10.1, each iteration of `Prime-U-Fans` succeeds with probability at least
`1/4` given the past (`p = 1/4`), and `t` is the first iteration reaching `s = γ λ` successes
(with `γ = 1/96 ≥ 1/100`, so `λ / 100 ≤ s`). Then for every `δ > 0`,
`Pr[t ≥ (1 + δ) · 8 s] ≤ exp (-δ λ / 100)`.
(The middle expression at `logn.tex:52` is wrong as written, but dominating `S_{N-1}` by
`Bin(N - 1, 1/4)` and applying the binomial lower-tail bound still gives `exp (-δ λ / 100)`.) -/
theorem lemma_10_1_tail_of_setIntegral
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i, ∀ A, MeasurableSet[ℱ i] A → μ.real A * (1 / 4 : ℝ) ≤ ∫ ω in A, X i ω ∂μ)
    {s : ℕ} (hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ))
    {t : Ω → ℕ} (ht : ∀ ω (k : ℕ), k < t ω → ∑ i ∈ Finset.range k, X i ω < (s : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (8 * (s : ℝ)) ≤ (t ω : ℝ)} ≤ Real.exp (-δ * lam / 100) := by
  have hsub : {ω | (1 + δ) * (8 * (s : ℝ)) ≤ (t ω : ℝ)} ⊆
      {ω | ∀ k : ℕ, (k : ℝ) < (1 + δ) * (8 * (s : ℝ)) →
        ∑ i ∈ Finset.range k, X i ω < (s : ℝ)} := fun ω hω k hk =>
    ht ω k (Nat.cast_lt.mp (lt_of_lt_of_le hk hω))
  exact (measureReal_mono hsub).trans
    (lemma_10_1_tail_prefix ℱ hX_meas hX_bin hcond hs hlam hδ)

/-- **The tail bound of Lemma 10.1** (Section 10, `logn.tex:48-55`; conditional-expectation form).

For adapted `{0, 1}`-valued indicators `X_0, X_1, …` with conditional success probability at least
`1/4` given `ℱ_i`, target `s ≥ 1` with `λ / 100 ≤ s`, and stopping time `t` with
`k < t ω → ∑_{i < k} X_i ω < s`, for every `δ > 0`,
`Pr[t ≥ (1 + δ) · 8 s] ≤ exp (-δ λ / 100)`.
(The middle expression at `logn.tex:52` is wrong as written, but dominating `S_{N-1}` by
`Bin(N - 1, 1/4)` and applying the binomial lower-tail bound still gives `exp (-δ λ / 100)`.) -/
theorem lemma_10_1_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m₀)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i, (fun _ => (1 / 4 : ℝ)) ≤ᵐ[μ] μ[X i | ℱ i])
    {s : ℕ} (hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ))
    {t : Ω → ℕ} (ht : ∀ ω (k : ℕ), k < t ω → ∑ i ∈ Finset.range k, X i ω < (s : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (8 * (s : ℝ)) ≤ (t ω : ℝ)} ≤ Real.exp (-δ * lam / 100) := by
  refine lemma_10_1_tail_of_setIntegral ℱ hX_meas hX_bin (fun i A hA => ?_) hs hlam ht hδ
  have hX_int : Integrable (X i) μ := by
    refine Integrable.of_bound ((hX_meas i).mono (ℱ.le _) le_rfl).aestronglyMeasurable 1
      (ae_of_all _ fun ω => ?_)
    rcases hX_bin i ω with h | h <;> simp [h]
  exact le_setIntegral_of_const_le_condExp (ℱ.le i) hX_int (hcond i) hA

end Lemma10_1

end Vizing
