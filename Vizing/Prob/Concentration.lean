module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Concentration inequalities: per-variable MGF bound and Proposition 10.3

This file formalizes the moment-generating function bound and Proposition 10.3 (Appendix D,
Section 10) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3).

## Main results

* `Vizing.lintegral_exp_mul_max_sub_le_of_tail`: for any finite measure `μ` and random variable `X`
  satisfying `μ {ω | (1 + δ) * α ≤ X ω} ≤ μ univ * ofReal (exp (-δ * β))` for all `δ > 0`, the
  Lebesgue integral of `exp (s * max (X ω - α) 0)` is at most
  `μ univ * ofReal (exp (2 * s * α / β))` whenever `0 ≤ s ≤ β / (2 * α)`.
* `Vizing.integrable_exp_mul_max_sub_of_tail` and `Vizing.mgf_max_sub_le_of_tail`: for a
  probability measure `μ`, the per-variable MGF bound
  `𝔼[exp (s * max (X - α) 0)] ≤ exp (2 * s * α / β)` for `0 ≤ s ≤ β / (2 * α)`.
* `Vizing.proposition_10_3_finset` and `Vizing.proposition_10_3`: Proposition 10.3 (Section 10 and
  Appendix D), for independent non-negative random variables `X_i` with parameters `α_i, β_i ≥ 1`
  and exponential upper tails.

Departure from the paper: Appendix D (`app-concentration.tex:25-31`) writes `𝔼[e^{s Y_i}]` as an
integral over a density of `Y_i`, bounds that density by the tail bound of `X_i`, and drops the
atom of `Y_i` at `0`; its line 29 is false (for `X_i ≡ 0`, `α_i = 1`, `β_i = 10`, `s = 1/2` it gives
`𝔼[e^{s Y_i}] ≤ 2/19`). We prove the bound that the rest of Appendix D uses by the layer-cake
identity `𝔼[e^{s Y}] = 1 + ∫₀^∞ s e^{sy} Pr[Y > y] dy ≤ 1 + s α / (β - s α) ≤ 1 + 2 s α / β ≤
e^{2 s α / β}` for `0 ≤ s ≤ β / (2 α)` (`lintegral_exp_mul_max_sub_le_of_tail`,
`mgf_max_sub_le_of_tail`). See `corrections/paper.md`, "Proposition 10.3, the bound on
`E[e^{sY_i}]`".
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal BigOperators

namespace Vizing

section PerVariable

private lemma lintegral_Ioi_exp_neg_mul {c : ℝ} (hc : 0 < c) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(c * t))) = ENNReal.ofReal (c⁻¹) := by
  have hint : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Ioi 0) volume := by
    simpa [neg_mul] using exp_neg_integrableOn_Ioi (0 : ℝ) hc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun t : ℝ => Real.exp (-(c * t)) :=
    ae_of_all _ fun t => (Real.exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  congr 1
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ => Real.exp (-u)) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul, integral_exp_neg_Ioi_zero, mul_one] at hsub
  exact hsub

private lemma intervalIntegral_mul_exp (s y : ℝ) :
    ∫ t in (0 : ℝ)..y, s * Real.exp (s * t) = Real.exp (s * y) - 1 := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) y,
      HasDerivAt (fun u => Real.exp (s * u)) (s * Real.exp (s * t)) t := fun t _ => by
    have h1 : HasDerivAt (fun u : ℝ => s * u) s t := by
      simpa using (hasDerivAt_id t).const_mul s
    simpa [mul_comm] using h1.exp
  have hint : IntervalIntegrable (fun t => s * Real.exp (s * t)) volume 0 y :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, mul_zero, Real.exp_zero]

/-- **Per-variable MGF bound (finite-measure `lintegral` form).**

Let `μ` be a finite measure, `α > 0`, `β > 0`, and `X : Ω → ℝ` be `μ`-a.e. measurable such that
`μ {ω | (1 + δ) * α ≤ X ω} ≤ μ univ * ofReal (exp (-δ * β))` for every `δ > 0`. Then for every
`0 ≤ s ≤ β / (2 * α)`, letting `Y ω = max (X ω - α) 0`,
`∫⁻ ω, ofReal (exp (s * Y ω)) ∂μ ≤ μ univ * ofReal (exp (2 * s * α / β))`.

Departure from the paper: Appendix D (`app-concentration.tex:25-31`) bounds `𝔼[e^{s Y_i}]` by
treating a tail bound as a density and dropping the atom of `Y_i` at `0`, making its intermediate
bound false; we instead prove `𝔼[e^{s Y}] ≤ e^{2 s α / β}` directly via the layer-cake identity
`𝔼[e^{s Y}] = 1 + ∫₀^∞ s e^{s y} Pr[Y > y] dy`. See `corrections/paper.md`, "Proposition 10.3, the
bound on `E[e^{sY_i}]`". -/
theorem lintegral_exp_mul_max_sub_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ β / (2 * α))
    (htail : ∀ δ > 0, μ {ω | (1 + δ) * α ≤ X ω} ≤ μ Set.univ * ENNReal.ofReal (Real.exp (-δ * β))) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (s * max (X ω - α) 0)) ∂μ ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (2 * s * α / β)) := by
  set Y : Ω → ℝ := fun ω => max (X ω - α) 0
  rcases hs0.eq_or_lt with rfl | hs_pos
  · simp
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω)) ∂μ ≤ _
  have hY_nn : 0 ≤ᵐ[μ] Y := ae_of_all _ fun ω => le_max_right _ _
  have hY_meas : AEMeasurable Y μ := (hX.sub_const α).max aemeasurable_const
  -- Split `exp (s * Y ω) = 1 + (exp (s * Y ω) - 1)`
  have hsplit : ∀ ω, ENNReal.ofReal (Real.exp (s * Y ω)) =
      1 + ENNReal.ofReal (Real.exp (s * Y ω) - 1) := fun ω => by
    have h1 : (0 : ℝ) ≤ Real.exp (s * Y ω) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hs_pos.le (le_max_right _ _)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one h1, add_sub_cancel]
  simp_rw [hsplit]
  rw [lintegral_add_left measurable_const, lintegral_const, one_mul]
  -- Layer-cake identity on `exp (s * Y ω) - 1 = ∫ t in 0..Y ω, s * exp (s * t)`
  have hlayer : ∫⁻ ω, ENNReal.ofReal (Real.exp (s * Y ω) - 1) ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω} * ENNReal.ofReal (s * Real.exp (s * t)) := by
    have heq : (fun ω => ENNReal.ofReal (Real.exp (s * Y ω) - 1)) =
        fun ω => ENNReal.ofReal (∫ t in (0 : ℝ)..Y ω, s * Real.exp (s * t)) := by
      ext ω; rw [intervalIntegral_mul_exp]
    rw [heq]
    refine lintegral_comp_eq_lintegral_meas_lt_mul μ hY_nn hY_meas ?_ ?_
    · intro t _
      exact (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 t
    · exact ae_of_all _ fun t => mul_nonneg hs_pos.le (Real.exp_pos _).le
  rw [hlayer]
  -- Bound the tail `μ {ω | t < Y ω}` using `htail (t / α)`
  have hc_pos : 0 < β / α - s := by
    have h1 : β / (2 * α) < β / α := by
      rw [div_lt_div_iff₀ (by positivity) hα]
      nlinarith
    linarith
  have hbound : ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω} * ENNReal.ofReal (s * Real.exp (s * t)) ≤
      μ Set.univ * ENNReal.ofReal s *
        ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-((β / α - s) * t))) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top)]
    refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun t (ht : 0 < t) => ?_)
    have hδ : 0 < t / α := div_pos ht hα
    have hsub : {ω | t < Y ω} ⊆ {ω | (1 + t / α) * α ≤ X ω} := fun ω hω => by
      have hlt : t < max (X ω - α) 0 := hω
      have hpos : t < X ω - α := by
        rcases max_choice (X ω - α) 0 with hmax | hmax
        · linarith
        · linarith
      have : (1 + t / α) * α = α + t := by field_simp [hα.ne']
      show (1 + t / α) * α ≤ X ω
      linarith
    have hmeas_le : μ {ω | t < Y ω} ≤
        μ Set.univ * ENNReal.ofReal (Real.exp (-(t / α) * β)) :=
      (measure_mono hsub).trans (htail (t / α) hδ)
    calc μ {ω | t < Y ω} * ENNReal.ofReal (s * Real.exp (s * t))
        ≤ μ Set.univ * ENNReal.ofReal (Real.exp (-(t / α) * β)) *
            ENNReal.ofReal (s * Real.exp (s * t)) := by gcongr
      _ = μ Set.univ * ENNReal.ofReal s *
            ENNReal.ofReal (Real.exp (-((β / α - s) * t))) := by
          rw [ENNReal.ofReal_mul hs_pos.le]
          have hexp : ENNReal.ofReal (Real.exp (-(t / α) * β)) * ENNReal.ofReal (Real.exp (s * t)) =
              ENNReal.ofReal (Real.exp (-((β / α - s) * t))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 2; ring
          calc μ Set.univ * ENNReal.ofReal (Real.exp (-(t / α) * β)) *
                (ENNReal.ofReal s * ENNReal.ofReal (Real.exp (s * t)))
              = μ Set.univ * ENNReal.ofReal s *
                (ENNReal.ofReal (Real.exp (-(t / α) * β)) * ENNReal.ofReal (Real.exp (s * t))) := by
                ring
            _ = μ Set.univ * ENNReal.ofReal s *
                ENNReal.ofReal (Real.exp (-((β / α - s) * t))) := by rw [hexp]
  -- Evaluate the exponential integral and bound `1 + s / (β/α - s) ≤ 1 + 2sα/β ≤ exp (2sα/β)`
  rw [lintegral_Ioi_exp_neg_mul hc_pos] at hbound
  have hreal_bound : 1 + s * (β / α - s)⁻¹ ≤ Real.exp (2 * s * α / β) := by
    have hdenom_ge : β / (2 * α) ≤ β / α - s := by
      have : β / α - β / (2 * α) = β / (2 * α) := by field_simp [hα.ne']; ring
      linarith
    have h1 : s * (β / α - s)⁻¹ ≤ 2 * s * α / β := by
      rw [← div_eq_mul_inv, div_le_iff₀ hc_pos]
      have h2 : (2 * s * α / β) * (β / (2 * α)) = s := by
        field_simp [hα.ne', hβ.ne']
      have h3 : 0 ≤ 2 * s * α / β := by positivity
      calc s = (2 * s * α / β) * (β / (2 * α)) := h2.symm
        _ ≤ (2 * s * α / β) * (β / α - s) := mul_le_mul_of_nonneg_left hdenom_ge h3
    calc 1 + s * (β / α - s)⁻¹ ≤ 1 + 2 * s * α / β := by linarith
      _ = 2 * s * α / β + 1 := add_comm _ _
      _ ≤ Real.exp (2 * s * α / β) := Real.add_one_le_exp _
  calc μ Set.univ + ∫⁻ t in Ioi (0 : ℝ), μ {ω | t < Y ω} * ENNReal.ofReal (s * Real.exp (s * t))
      ≤ μ Set.univ + μ Set.univ * ENNReal.ofReal s * ENNReal.ofReal ((β / α - s)⁻¹) :=
        add_le_add le_rfl hbound
    _ = μ Set.univ * (1 + ENNReal.ofReal (s * (β / α - s)⁻¹)) := by
        rw [ENNReal.ofReal_mul hs_pos.le, mul_add, mul_one, mul_assoc]
    _ = μ Set.univ * ENNReal.ofReal (1 + s * (β / α - s)⁻¹) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    _ ≤ μ Set.univ * ENNReal.ofReal (Real.exp (2 * s * α / β)) := by
        gcongr

/-- **Integrability of the shifted exponential** under the exponential upper tail of Proposition 10.3
(finite-measure version). -/
theorem integrable_exp_mul_max_sub_of_tail_finite {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ β / (2 * α))
    (htail : ∀ δ > 0, μ {ω | (1 + δ) * α ≤ X ω} ≤ μ Set.univ * ENNReal.ofReal (Real.exp (-δ * β))) :
    Integrable (fun ω => Real.exp (s * max (X ω - α) 0)) μ := by
  have hmeas : AEStronglyMeasurable (fun ω => Real.exp (s * max (X ω - α) 0)) μ :=
    (((hX.sub_const α).max aemeasurable_const).const_mul s).exp.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)]
  exact (lintegral_exp_mul_max_sub_le_of_tail hX hα hβ hs0 hs htail).trans_lt
    (ENNReal.mul_lt_top (measure_lt_top μ _) ENNReal.ofReal_lt_top)

/-- **Per-variable MGF integrability** on a probability space. -/
theorem integrable_exp_mul_max_sub_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ β / (2 * α))
    (htail : ∀ δ > 0, μ.real {ω | (1 + δ) * α ≤ X ω} ≤ Real.exp (-δ * β)) :
    Integrable (fun ω => Real.exp (s * max (X ω - α) 0)) μ := by
  refine integrable_exp_mul_max_sub_of_tail_finite hX hα hβ hs0 hs fun δ hδ => ?_
  rw [measure_univ, one_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  exact ENNReal.ofReal_le_ofReal (htail δ hδ)

/-- **Per-variable MGF bound** (Appendix D).

If `X` is a random variable on a probability space with
`Pr[X ≥ (1 + δ) α] ≤ exp (-δ β)` for all `δ > 0` (with `α, β > 0`), then for every
`0 ≤ s ≤ β / (2 α)`, `𝔼[exp (s · max (X - α) 0)] ≤ exp (2 s α / β)`.

Departure from the paper: Appendix D (`app-concentration.tex:25-31`) bounds `𝔼[e^{s Y_i}]` using an
invalid density-integral step that drops the atom at `Y_i = 0`; we prove the same final bound
`exp (2 s α / β)` via the layer-cake identity `𝔼[e^{s Y}] = 1 + ∫₀^∞ s e^{s y} Pr[Y > y] dy`. See
`corrections/paper.md`, "Proposition 10.3, the bound on `E[e^{sY_i}]`". -/
theorem mgf_max_sub_le_of_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ) {α β s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs0 : 0 ≤ s) (hs : s ≤ β / (2 * α))
    (htail : ∀ δ > 0, μ.real {ω | (1 + δ) * α ≤ X ω} ≤ Real.exp (-δ * β)) :
    mgf (fun ω => max (X ω - α) 0) μ s ≤ Real.exp (2 * s * α / β) := by
  have hint := integrable_exp_mul_max_sub_of_tail hX hα hβ hs0 hs htail
  have htail' : ∀ δ > 0, μ {ω | (1 + δ) * α ≤ X ω} ≤
      μ Set.univ * ENNReal.ofReal (Real.exp (-δ * β)) := fun δ hδ => by
    rw [measure_univ, one_mul, ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_le_ofReal (htail δ hδ)
  have hlin := lintegral_exp_mul_max_sub_le_of_tail hX hα hβ hs0 hs htail'
  rw [measure_univ, one_mul,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω => (Real.exp_pos _).le)] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp hlin

end PerVariable

section Proposition10_3

/-- **Proposition 10.3** (Section 10, Appendix D; general `Finset` form with positive parameters).

For independent random variables `{X_i}_{i ∈ I}` on a probability space, indexed by a nonempty
finite set `I`, with `α_i, β_i > 0` and `Pr[X_i ≥ (1 + δ) α_i] ≤ exp (-δ β_i)` for every `δ > 0`,
we have for every `t : ℝ`:
`Pr[∑_{i ∈ I} X_i ≥ ∑_{i ∈ I} α_i + t] ≤ exp (-(min_{i ∈ I} β_i / (2 α_i)) · (t - 2 ∑_{i ∈ I} α_i / β_i))`.

Departure from the paper: Appendix D (`app-concentration.tex:25-31`) bounds each factor
`𝔼[e^{s Y_i}]` by conflating density with tail probability and dropping the atom at `0`; we prove
the same per-variable bound via the layer-cake identity (`mgf_max_sub_le_of_tail`) and keep the
rest of Appendix D unchanged. See `corrections/paper.md`, "Proposition 10.3, the bound on
`E[e^{sY_i}]`". -/
theorem proposition_10_3_finset {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {I : Finset ι} (hI : I.Nonempty)
    {X : ι → Ω → ℝ} {α β : ι → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (hα : ∀ i ∈ I, 0 < α i) (hβ : ∀ i ∈ I, 0 < β i)
    (htail : ∀ i ∈ I, ∀ δ > 0, μ.real {ω | (1 + δ) * α i ≤ X i ω} ≤ Real.exp (-δ * β i))
    (t : ℝ) :
    μ.real {ω | (∑ i ∈ I, α i) + t ≤ ∑ i ∈ I, X i ω} ≤
      Real.exp (-(I.inf' hI fun i => β i / (2 * α i)) * (t - 2 * ∑ i ∈ I, α i / β i)) := by
  set s : ℝ := I.inf' hI fun i => β i / (2 * α i)
  set Y : ι → Ω → ℝ := fun i ω => max (X i ω - α i) 0
  have hs_pos : 0 < s := by
    rw [Finset.lt_inf'_iff]
    intro i hi
    exact div_pos (hβ i hi) (mul_pos two_pos (hα i hi))
  have hs_le : ∀ i ∈ I, s ≤ β i / (2 * α i) := fun i hi => Finset.inf'_le _ hi
  have hY_meas : ∀ i, Measurable (Y i) := fun i => ((hX_meas i).sub_const _).max measurable_const
  have hY_indep : iIndepFun Y μ :=
    hX_indep.comp (fun i x => max (x - α i) 0)
      (fun i => (measurable_id.sub_const _).max measurable_const)
  -- Step 1: `∑ X_i ≥ ∑ α_i + t → ∑ Y_i ≥ t`
  have hsub : {ω | (∑ i ∈ I, α i) + t ≤ ∑ i ∈ I, X i ω} ⊆
      {ω | t ≤ (∑ i ∈ I, Y i) ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq, Finset.sum_apply] at hω ⊢
    have hle : ∑ i ∈ I, (X i ω - α i) ≤ ∑ i ∈ I, Y i ω :=
      Finset.sum_le_sum fun i _ => le_max_left _ _
    rw [Finset.sum_sub_distrib] at hle
    linarith
  have hmono : μ.real {ω | (∑ i ∈ I, α i) + t ≤ ∑ i ∈ I, X i ω} ≤
      μ.real {ω | t ≤ (∑ i ∈ I, Y i) ω} :=
    measureReal_mono hsub
  -- Step 2: per-variable integrability and MGF bound
  have hY_int : ∀ i ∈ I, Integrable (fun ω => Real.exp (s * Y i ω)) μ := fun i hi =>
    integrable_exp_mul_max_sub_of_tail (hX_meas i).aemeasurable (hα i hi) (hβ i hi)
      hs_pos.le (hs_le i hi) (htail i hi)
  have hsum_int : Integrable (fun ω => Real.exp (s * (∑ i ∈ I, Y i) ω)) μ :=
    hY_indep.integrable_exp_mul_sum hY_meas hY_int
  have hY_mgf : ∀ i ∈ I, mgf (Y i) μ s ≤ Real.exp (2 * s * α i / β i) := fun i hi =>
    mgf_max_sub_le_of_tail (hX_meas i).aemeasurable (hα i hi) (hβ i hi)
      hs_pos.le (hs_le i hi) (htail i hi)
  -- Step 3: Markov / Chernoff + independence `mgf_sum`
  calc μ.real {ω | (∑ i ∈ I, α i) + t ≤ ∑ i ∈ I, X i ω}
      ≤ μ.real {ω | t ≤ (∑ i ∈ I, Y i) ω} := hmono
    _ ≤ Real.exp (-s * t) * mgf (∑ i ∈ I, Y i) μ s :=
        measure_ge_le_exp_mul_mgf t hs_pos.le hsum_int
    _ = Real.exp (-s * t) * ∏ i ∈ I, mgf (Y i) μ s := by
        rw [hY_indep.mgf_sum hY_meas I]
    _ ≤ Real.exp (-s * t) * ∏ i ∈ I, Real.exp (2 * s * α i / β i) := by
        gcongr with i hi
        · exact fun i _ => mgf_nonneg
        · exact hY_mgf i hi
    _ = Real.exp (-s * t) * Real.exp (∑ i ∈ I, 2 * s * α i / β i) := by
        rw [Real.exp_sum]
    _ = Real.exp (-s * (t - 2 * ∑ i ∈ I, α i / β i)) := by
        rw [← Real.exp_add]
        congr 1
        have : ∑ i ∈ I, 2 * s * α i / β i = 2 * s * ∑ i ∈ I, α i / β i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        linarith

/-- **Proposition 10.3** (Section 10, Appendix D).

Let `{X_i}_{i=1}^n` be `n` independent non-negative random variables (`n ≥ 1`) with parameters
`α_i, β_i ≥ 1` such that for every `i` and every `δ > 0`,
`Pr[X_i ≥ (1 + δ) α_i] ≤ exp (-δ β_i)`.
Then for every `t ≥ 0`,
`Pr[∑ X_i ≥ ∑ α_i + t] ≤ exp (-(min_i β_i / (2 α_i)) · (t - 2 ∑ α_i / β_i))`.

Departure from the paper: Appendix D (`app-concentration.tex:25-31`) derives the per-variable MGF
bound `𝔼[e^{s Y_i}] ≤ e^{2 s α_i / β_i}` via an invalid density integral that drops the atom at
`Y_i = 0`; our proof replaces that step with the layer-cake identity (`mgf_max_sub_le_of_tail`) and
leaves the rest of Appendix D unchanged. See `corrections/paper.md`, "Proposition 10.3, the bound
on `E[e^{sY_i}]`". -/
theorem proposition_10_3 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} [NeZero n]
    {X : Fin n → Ω → ℝ} {α β : Fin n → ℝ}
    (hX_meas : ∀ i, Measurable (X i))
    (hX_indep : iIndepFun X μ)
    (_hX_nn : ∀ i ω, 0 ≤ X i ω)
    (hα : ∀ i, 1 ≤ α i) (hβ : ∀ i, 1 ≤ β i)
    (htail : ∀ i, ∀ δ > 0, μ.real {ω | (1 + δ) * α i ≤ X i ω} ≤ Real.exp (-δ * β i))
    {t : ℝ} (_ht : 0 ≤ t) :
    μ.real {ω | (∑ i, α i) + t ≤ ∑ i, X i ω} ≤
      Real.exp (-(Finset.univ.inf' Finset.univ_nonempty fun i => β i / (2 * α i)) *
        (t - 2 * ∑ i, α i / β i)) :=
  proposition_10_3_finset Finset.univ_nonempty hX_meas hX_indep
    (fun i _ => lt_of_lt_of_le zero_lt_one (hα i))
    (fun i _ => lt_of_lt_of_le zero_lt_one (hβ i))
    (fun i _ => htail i) t

end Proposition10_3

end Vizing
