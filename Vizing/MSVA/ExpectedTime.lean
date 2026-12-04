module

public import Vizing.MSVA.Counting
public import Vizing.MSVA.StepCost
public import Vizing.MSVA.ProbSpace
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# MSVA Lemma 7.1 and Propositions C.3 & C.5

This file proves **Lemma 7.1 of [BernshteynD23]** (`arxiv.tex:3270-3310`, multigraph form) and
**Propositions C.5 ([Dhawan24, Theorem 1.6, part 1]) and C.3 ([BernshteynD23])** on the MSVA
model of `Vizing/MSVA/`:
- `lemma_7_1_tail`: `Pr[T ≥ t | φ] ≤ (2 m / λ) * (8960 Δ¹⁵ / ℓ)^{t / 2}`.
- `lemma_7_1_tail_half`: for `ℓ ≥ 35840 Δ¹⁵`, `Pr[T ≥ t | φ] ≤ (2 m / λ) * (1 / 2)^t`.
- `lemma_7_1_expected_iters`: `E[T | φ] ≤ ⌈log₂(2 m / λ)⌉ + 1 ≤ ⌈log₂(2 m / λ)⌉ + 2`.
- `lemma_7_1_ae_finite`: `T < ⊤` almost surely.
- `proposition_C_5_model_of_param` & `proposition_C_5_markov_of_param` (and their `C = 1`,
  `ℓ = msvaParam Δ` specializations `proposition_C_5_model` & `proposition_C_5_markov`): for any
  loopless multigraph `G` with `∀ z, G.deg z ≤ Δ`, `∀ u v, G.mult u v ≤ μ`,
  `∀ z, G.deg z + μ ≤ κ`, `κ ≤ 2 * Δ`, `λ = (G.uncolored φ).card ≥ 1`, and any
  `ℓ ∈ [msvaParam Δ, C * msvaParam Δ]` (`1 ≤ C`), MSVA terminates almost surely with a happy chain
  extending `φ` to the sampled uncolored edge, has expected total elementary step count at most
  `C * 2150400 * Δ^16 * (logPos (n / λ) + 1)`, and by Markov's inequality succeeds within twice
  that step bound with probability at least `1 / 2`.
- `proposition_C_3_model_of_param`, `proposition_C_3_markov_of_param`, `proposition_C_3_model`,
  & `proposition_C_3_markov`: simple-graph specializations (`μ = 1`, `κ = Δ + 1`).
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Lemma 7.1 of [BernshteynD23] (multigraph form) -/

/-- **Lemma 7.1 of [BernshteynD23] (tail bound, multigraph form)**:
for `Δ ≥ 2`, `κ ≤ 2 Δ`, `ℓ ≥ 5 Δ³`, and `λ = (G.uncolored φ).card ≥ 1`:
`Pr[T ≥ t | φ] ≤ (2 m / λ) * (8960 Δ¹⁵ / ℓ)^{t / 2}`. -/
theorem lemma_7_1_tail [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ) (hℓΔ : 5 * Δ ^ 3 ≤ ℓ) (t : ℕ) :
    msvaMeasure G φ ℓ { ω | (t : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } ≤
      ENNReal.ofReal ((2 * (G.edges.card : ℝ) / ((G.uncolored φ).card : ℝ)) *
        (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2)) := by
  rw [msvaMeasure_iterCount_ge_eq hU (by omega) t]
  have h61 := theorem_6_1_count hφ hκ hμ hΔ hκ_le hΔ2 hℓΔ t
  have hlam_pos : (0 : ℝ) < ((G.uncolored φ).card : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ) := by
    push_cast; positivity
  have hreal : (((runningInputs G κ φ ℓ t).card : ℝ) /
      ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ)) ≤
      (2 * (G.edges.card : ℝ) / ((G.uncolored φ).card : ℝ)) *
        (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
    rw [div_le_iff₀ hden_pos]
    have hpow_ℓ : (ℓ : ℝ) ^ (t : ℕ) = (ℓ : ℝ) ^ ((t : ℝ) / 2) * (ℓ : ℝ) ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_add hℓ_pos, ← Real.rpow_natCast]
      congr 1; ring
    have hmul_eq : (2 * (G.edges.card : ℝ) / ((G.uncolored φ).card : ℝ)) *
        (8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ)) ^ ((t : ℝ) / 2) *
        ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ) =
        4 * (G.edges.card : ℝ) * (8960 * (Δ : ℝ) ^ 15 * (ℓ : ℝ)) ^ ((t : ℝ) / 2) := by
      push_cast
      rw [Real.div_rpow (by positivity) (le_of_lt hℓ_pos),
        Real.mul_rpow (by positivity) (le_of_lt hℓ_pos), hpow_ℓ]
      field_simp [ne_of_gt hlam_pos, ne_of_gt (Real.rpow_pos_of_pos hℓ_pos ((t : ℝ) / 2))]
      ring
    rw [hmul_eq]
    exact h61
  have hcast : ((runningInputs G κ φ ℓ t).card : ℝ≥0∞) /
      ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ≥0∞) =
      ENNReal.ofReal (((runningInputs G κ φ ℓ t).card : ℝ) /
        ((2 * (G.uncolored φ).card * ℓ ^ t : ℕ) : ℝ)) := by
    rw [ENNReal.ofReal_div_of_pos hden_pos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  rw [hcast]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Lemma 7.1 (geometric decay at `ℓ ≥ 35840 Δ¹⁵`)**:
`Pr[T ≥ t | φ] ≤ (2 m / λ) * (1 / 2)^t`. -/
theorem lemma_7_1_tail_half [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : 35840 * Δ ^ 15 ≤ ℓ) (t : ℕ) :
    msvaMeasure G φ ℓ { ω | (t : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } ≤
      ENNReal.ofReal ((2 * (G.edges.card : ℝ) / ((G.uncolored φ).card : ℝ)) *
        ((1 : ℝ) / 2) ^ t) := by
  have hℓ3 : 3 ≤ ℓ := by
    have : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega)
    omega
  have hℓΔ : 5 * Δ ^ 3 ≤ ℓ := by
    have hpow : Δ ^ 3 ≤ Δ ^ 15 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine (lemma_7_1_tail hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ3 hℓΔ t).trans ?_
  apply ENNReal.ofReal_le_ofReal
  gcongr
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hratio : 8960 * (Δ : ℝ) ^ 15 / (ℓ : ℝ) ≤ (1 : ℝ) / 4 := by
    rw [div_le_div_iff₀ hℓ_pos (by norm_num : (0 : ℝ) < 4)]
    have hcast : (35840 * Δ ^ 15 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    linarith
  have hhalf : ((1 : ℝ) / 4) ^ ((t : ℝ) / 2) = ((1 : ℝ) / 2) ^ t := by
    have hq : ((1 : ℝ) / 4) = ((1 : ℝ) / 2) ^ (2 : ℝ) := by norm_num
    rw [hq, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hexp : (2 : ℝ) * ((t : ℝ) / 2) = (t : ℝ) := by ring
    rw [hexp, Real.rpow_natCast]
  rw [← hhalf]
  exact Real.rpow_le_rpow (by positivity) hratio (by positivity)

/-- Pointwise Tonelli decomposition for an `ℕ∞`-valued measurable function:
`∫⁻ ω, (f ω).toENNReal ∂μ = ∑' k : ℕ, μ {ω | k + 1 ≤ f ω}`. -/
private theorem lintegral_enat_eq_tsum {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℕ∞} (hf : Measurable f) :
    ∫⁻ ω, (f ω).toENNReal ∂μ =
      ∑' k : ℕ, μ { ω | ((k + 1 : ℕ) : ℕ∞) ≤ f ω } := by
  have hpt : ∀ ω, (f ω).toENNReal =
      ∑' k : ℕ, Set.indicator { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' } (fun _ => (1 : ℝ≥0∞)) ω := by
    intro ω
    cases h : f ω with
    | top =>
      simp only [ENat.toENNReal_top, le_top, Set.indicator_of_mem, Set.mem_ofPred_eq, h]
      symm
      exact ENNReal.tsum_const_eq_top_of_ne_zero (by simp : (1 : ℝ≥0∞) ≠ 0)
    | coe n =>
      simp only [ENat.toENNReal_coe]
      rw [tsum_eq_sum (s := Finset.range n)]
      · have hsum : ∀ k ∈ Finset.range n,
            Set.indicator { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' } (fun _ => (1 : ℝ≥0∞)) ω = 1 := by
          intro k hk
          have hkn : k < n := Finset.mem_range.mp hk
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, Nat.cast_le]
          rw [ite_eq_left_iff.mpr (fun hc => absurd (by omega) hc)]
        rw [Finset.sum_congr rfl hsum]
        simp
      · intro k hk
        simp only [Finset.mem_range, not_lt] at hk
        simp only [Set.indicator_apply, Set.mem_ofPred_eq, h, Nat.cast_le]
        rw [ite_eq_right_iff.mpr (fun hc => by omega)]
  have hmeas_set : ∀ k : ℕ, MeasurableSet { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' } := fun k =>
    show MeasurableSet (f ⁻¹' Set.Ici ((k + 1 : ℕ) : ℕ∞)) from hf MeasurableSet.of_discrete
  have hmeas : ∀ k : ℕ, Measurable (Set.indicator { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' }
      (fun _ => (1 : ℝ≥0∞))) := fun k =>
    measurable_const.indicator (hmeas_set k)
  calc ∫⁻ ω, (f ω).toENNReal ∂μ
      = ∫⁻ ω, ∑' k : ℕ, Set.indicator { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' }
          (fun _ => (1 : ℝ≥0∞)) ω ∂μ := by congr 1; funext ω; exact hpt ω
    _ = ∑' k : ℕ, ∫⁻ ω, Set.indicator { ω' | ((k + 1 : ℕ) : ℕ∞) ≤ f ω' }
          (fun _ => (1 : ℝ≥0∞)) ω ∂μ := lintegral_tsum fun k => (hmeas k).aemeasurable
    _ = ∑' k : ℕ, μ { ω | ((k + 1 : ℕ) : ℕ∞) ≤ f ω } := by
        congr 1; funext k
        rw [lintegral_indicator (hmeas_set k)]
        simp

private theorem ennreal_sum_add_tsum_nat_add (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ Finset.range n, f k) + ∑' j : ℕ, f (j + n) = ∑' k : ℕ, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    rw [tsum_eq_zero_add' (f := fun j => f (j + n)) ENNReal.summable]
    simp only [Nat.zero_add]
    congr 1
    exact tsum_congr fun j => congrArg f (by omega)

/-- Abstract tail-sum bound: if `p k ≤ 1` for all `k` and `p k ≤ r * (1/2)^k` for all `k`
(with `r ≥ 2`), then `∑' k, p (k + 1) ≤ ⌈log₂ r⌉ + 1`. -/
private theorem tsum_prob_tail_bound {p : ℕ → ℝ≥0∞} {r : ℝ}
    (hr_ge : (2 : ℝ) ≤ r)
    (hp1 : ∀ k, p k ≤ 1)
    (htail_p : ∀ k, p k ≤ ENNReal.ofReal (r * ((1 : ℝ) / 2) ^ k)) :
    ∑' k : ℕ, p (k + 1) ≤ ENNReal.ofReal ((Nat.ceil (Real.log r / Real.log 2) : ℝ) + 1) := by
  set t₀ : ℕ := Nat.ceil (Real.log r / Real.log 2)
  have hr_pos : 0 < r := by linarith
  have h2t0 : r ≤ (2 : ℝ) ^ t₀ := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hceil : Real.log r / Real.log 2 ≤ (t₀ : ℝ) := Nat.le_ceil _
    have hmul : Real.log r ≤ (t₀ : ℝ) * Real.log 2 := (div_le_iff₀ hlog2_pos).mp hceil
    have hexp := Real.exp_le_exp.mpr hmul
    rw [Real.exp_log hr_pos] at hexp
    have h2 : Real.exp ((t₀ : ℝ) * Real.log 2) = (2 : ℝ) ^ t₀ := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rwa [h2] at hexp
  rw [← ennreal_sum_add_tsum_nat_add (fun k => p (k + 1)) t₀]
  have hhead : ∑ k ∈ Finset.range t₀, p (k + 1) ≤ (t₀ : ℝ≥0∞) := by
    calc _ ≤ ∑ _k ∈ Finset.range t₀, (1 : ℝ≥0∞) := Finset.sum_le_sum fun k _ => hp1 (k + 1)
      _ = (t₀ : ℝ≥0∞) := by simp
  have htail : ∑' j : ℕ, p (j + t₀ + 1) ≤ 1 := by
    have hterm : ∀ j : ℕ, p (j + t₀ + 1) ≤ ENNReal.ofReal (((1 : ℝ) / 2) ^ (j + 1)) := by
      intro j
      refine (htail_p (j + t₀ + 1)).trans ?_
      apply ENNReal.ofReal_le_ofReal
      have hpow : ((1 : ℝ) / 2) ^ (j + t₀ + 1) = ((1 : ℝ) / 2) ^ t₀ * ((1 : ℝ) / 2) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, ← mul_assoc]
      have hle1 : r * ((1 : ℝ) / 2) ^ t₀ ≤ 1 := by
        have h2pos : (0 : ℝ) < (2 : ℝ) ^ t₀ := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one h2pos]
        exact h2t0
      calc r * ((1 : ℝ) / 2) ^ t₀ * ((1 : ℝ) / 2) ^ (j + 1)
          ≤ 1 * ((1 : ℝ) / 2) ^ (j + 1) := mul_le_mul_of_nonneg_right hle1 (by positivity)
        _ = ((1 : ℝ) / 2) ^ (j + 1) := one_mul _
    calc ∑' j : ℕ, p (j + t₀ + 1)
        ≤ ∑' j : ℕ, ENNReal.ofReal (((1 : ℝ) / 2) ^ (j + 1)) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (∑' j : ℕ, ((1 : ℝ) / 2) ^ (j + 1)) := by
          have hsum_half : Summable (fun j : ℕ => ((1 : ℝ) / 2) ^ (j + 1)) := by
            simpa only [pow_succ'] using summable_geometric_two.mul_left ((1 : ℝ) / 2)
          rw [ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum_half]
      _ = ENNReal.ofReal 1 := by
          congr 1
          simp only [pow_succ', tsum_mul_left, tsum_geometric_two]
          norm_num
      _ = 1 := ENNReal.ofReal_one
  calc (∑ k ∈ Finset.range t₀, p (k + 1)) + ∑' j : ℕ, p (j + t₀ + 1)
      ≤ (t₀ : ℝ≥0∞) + 1 := add_le_add hhead htail
    _ = ENNReal.ofReal ((t₀ : ℝ) + 1) := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg t₀) zero_le_one,
          ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- **Lemma 7.1 of [BernshteynD23] (expected iteration count, `lintegral` form)**:
for `Δ ≥ 2`, `κ ≤ 2 Δ`, `ℓ ≥ 35840 Δ¹⁵`, and `λ = (G.uncolored φ).card ≥ 1`:
`E[T | φ] ≤ ⌈log₂(2 m / λ)⌉ + 1 ≤ ⌈log₂(2 m / λ)⌉ + 2`. -/
theorem lemma_7_1_expected_iters [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : 35840 * Δ ^ 15 ≤ ℓ) :
    ∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂(msvaMeasure G φ ℓ) ≤
      ENNReal.ofReal ((Nat.ceil (Real.log ((2 * (G.edges.card : ℝ)) /
        ((G.uncolored φ).card : ℝ)) / Real.log 2) : ℝ) + 1) := by
  have hℓ1 : 1 ≤ ℓ := by
    have : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega)
    omega
  have : IsProbabilityMeasure (msvaMeasure G φ ℓ) := isProbabilityMeasure_msvaMeasure hU hℓ1
  rw [lintegral_enat_eq_tsum (measurable_msvaIterCount G κ φ ℓ)]
  have hlam_le_m : (G.uncolored φ).card ≤ G.edges.card :=
    Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
  have hr_ge : (2 : ℝ) ≤ (2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ) := by
    have hlam_pos : (0 : ℝ) < ((G.uncolored φ).card : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [le_div_iff₀ hlam_pos]
    have hm : ((G.uncolored φ).card : ℝ) ≤ (G.edges.card : ℝ) := Nat.cast_le.mpr hlam_le_m
    linarith
  exact tsum_prob_tail_bound (p := fun k => msvaMeasure G φ ℓ { ω | (k : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω })
    hr_ge (fun _ => prob_le_one) (fun k => lemma_7_1_tail_half hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ k)

/-- **Lemma 7.1 of [BernshteynD23] (almost sure termination)**:
under `Δ ≥ 2`, `κ ≤ 2 Δ`, `ℓ ≥ 35840 Δ¹⁵`, `λ ≥ 1`, `msvaIterCount < ⊤` almost surely. -/
theorem lemma_7_1_ae_finite [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ) (hΔ2 : 2 ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : 35840 * Δ ^ 15 ≤ ℓ) :
    ∀ᵐ ω ∂(msvaMeasure G φ ℓ), msvaIterCount G κ φ ℓ ω ≠ ⊤ := by
  have hlt : ∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂(msvaMeasure G φ ℓ) < ⊤ :=
    lt_of_le_of_lt (lemma_7_1_expected_iters hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ)
      ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top
    ((Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_msvaIterCount G κ φ ℓ))
    hlt.ne] with ω hω
  exact fun htop => by simp [htop] at hω

/-! ### Propositions C.5 and C.3 on the MSVA model -/

/-- Explicit MSVA truncation parameter `ℓ(Δ) = max 3 (35840 * Δ^15)` achieving `(1/2)`-decay per
iteration in Lemma 7.1 for every `Δ ≥ 2` and covering `Δ = 1`. -/
def msvaParam (Δ : ℕ) : ℕ := max 3 (35840 * Δ ^ 15)

/-- Explicit universal constant `K = 2150400` in the expected step-count bound
`K * Δ^16 * (logPos (n / λ) + 1)` of Propositions C.3 and C.5. -/
def msvaExpConst : ℝ := 2150400

/-- Nonnegative logarithm `log₊(x) = max 0 (ln x)`. -/
noncomputable def logPos (x : ℝ) : ℝ := max 0 (Real.log x)

/-- Upper bound `msvaExpConst * Δ^16 * (logPos (n / λ) + 1)` on the expected step count of one
call to MSVA (Propositions C.3 and C.5). -/
noncomputable def msvaExpBound (Δ n lam : ℕ) : ℝ :=
  msvaExpConst * (Δ : ℝ) ^ 16 * (logPos ((n : ℝ) / (lam : ℝ)) + 1)

theorem msvaExpBound_pos {Δ n lam : ℕ} (hΔ : 1 ≤ Δ) : 0 < msvaExpBound Δ n lam := by
  unfold msvaExpBound msvaExpConst logPos
  have h1 : (0 : ℝ) < (Δ : ℝ) ^ 16 := by positivity
  have h2 : (0 : ℝ) < max 0 (Real.log ((n : ℝ) / (lam : ℝ))) + 1 := by
    have : (0 : ℝ) ≤ max 0 (Real.log ((n : ℝ) / (lam : ℝ))) := le_max_left _ _
    linarith
  positivity

private theorem one_le_maxDeg_of_uncolored_pos [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (hU : 1 ≤ (G.uncolored φ).card) : 1 ≤ Δ := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.uncolored φ).card)
  have he_mem : e ∈ G.edges := (EdgeGraph.mem_uncolored.mp he).1
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
  have hx : x ∈ G.ends e := by rw [← hxy]; exact Sym2.mem_mk_left x y
  have hdeg_pos : 1 ≤ G.deg x := Finset.card_pos.mpr ⟨e, EdgeGraph.mem_incident.mpr ⟨he_mem, hx⟩⟩
  exact le_trans hdeg_pos (hΔ x)

/-- A.e. termination and coloring-extension witness for a sample `ω` with finite `msvaIterCount`. -/
theorem msva_done_of_valid_and_finite [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    {ℓ : ℕ} (hℓ3 : 3 ≤ ℓ)
    {ω : MSVASample V E} (hω : ω ∈ validSampleSet G φ ℓ)
    {t : ℕ} (hT : msvaIterCount G κ φ ℓ ω = (t : ℕ∞)) :
    ∃ (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ) (totalSteps : ℕ),
      msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done C deltas totalSteps ∧
      msvaTotalSteps G κ φ ℓ ω = ((totalSteps + C.length + κ : ℕ) : ℕ∞) ∧
      totalSteps + C.length + κ ≤ (t + 1) * (6 * Δ + 14 * ℓ + 4) ∧
      ∃ hhappy : IsHappyChain G κ φ C,
        let φ' := aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)
        chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring κ φ' ∧
        G.ExtendsToEdge κ φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ C, φ' e' = φ e' := by
  have ⟨he, hnone, hx⟩ := mem_orientedUncolored.mp hω.1
  have hrun_t : msvaRunningAt G κ φ ℓ ω t := by
    rw [← msvaIterCount_ge_iff_of_mem hx t, hT]
  have hnot_succ : ¬ msvaRunningAt G κ φ ℓ ω (t + 1) := by
    rw [← msvaIterCount_ge_iff_of_mem hx (t + 1), hT]
    intro hle
    have : t + 1 ≤ t := Nat.cast_le.mp hle
    omega
  obtain ⟨_, st, ds, hprev⟩ := hrun_t
  have hls_t : ∀ a ∈ prefixLengths ω.2 t, ℓ ≤ a ∧ a < 2 * ℓ := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_prefixLengths_iff.mp ha
    exact Finset.mem_Ico.mp (hω.2 i)
  have hls_s : ∀ a ∈ prefixLengths ω.2 (t + 1), ℓ ≤ a ∧ a < 2 * ℓ := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_prefixLengths_iff.mp ha
    exact Finset.mem_Ico.mp (hω.2 i)
  have h56 := lemma_5_6_run hφ hκ hμ he hnone hx hℓ3 hls_s
  cases hres : msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) with
  | fail _ => rw [hres] at h56; exact h56.elim
  | running st' ds' => exact (hnot_succ ⟨hx, st', ds', hres⟩).elim
  | done C deltas totalSteps =>
    have hdone_app : msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ
        (prefixLengths ω.2 t ++ [ω.2 t]) = .done C deltas totalSteps := by
      rwa [← prefixLengths_succ]
    have h66 := (lemma_6_6_done hφ hκ hμ hΔ he hnone hx hℓ3 hls_t hprev hdone_app).2.2 hκ_le
    rw [prefixLengths_length] at h66
    have htot : msvaTotalSteps G κ φ ℓ ω = ((totalSteps + C.length + κ : ℕ) : ℕ∞) := by
      rw [msvaTotalSteps_of_coe hT]
      simp only [msvaRunAt, hx, ↓reduceDIte, hres]
    exact ⟨hx, C, deltas, totalSteps, hres, htot, h66,
      msva_extend_coloring hφ hκ hμ he hnone hx hℓ3 hls_s hres⟩

/-- **Proposition C.5 ([Dhawan24, Theorem 1.6, part 1]) for any parameter `ℓ` with
`msvaParam Δ ≤ ℓ ≤ C * msvaParam Δ`** (`1 ≤ C`, e.g., `C = 1` for `ℓ = msvaParam Δ` and `C = 2`
for `ℓ = msvaPow2Param Δ`). -/
theorem proposition_C_5_model_of_param [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ C : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hC : 1 ≤ C) (hℓ_lo : msvaParam Δ ≤ ℓ) (hℓ_hi : ℓ ≤ C * msvaParam Δ) :
    let P := msvaMeasure G φ ℓ
    (∀ᵐ ω ∂P, ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done ch deltas totalSteps ∧
      msvaTotalSteps G κ φ ℓ ω = ((totalSteps + ch.length + κ : ℕ) : ℕ∞) ∧
      ∃ hhappy : IsHappyChain G κ φ ch,
        let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G κ φ ch hhappy)
        chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring κ φ' ∧
        G.ExtendsToEdge κ φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ ch, φ' e' = φ e') ∧
    (∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P ≤
      ENNReal.ofReal ((C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)) ∧
    (∫ ω, ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) ∂P ≤
      (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card) := by
  intro P
  have hℓ3 : 3 ≤ ℓ := le_trans (le_max_left _ _) hℓ_lo
  have hℓ1 : 1 ≤ ℓ := by omega
  have : IsProbabilityMeasure P := isProbabilityMeasure_msvaMeasure hU hℓ1
  have hΔ1 : 1 ≤ Δ := one_le_maxDeg_of_uncolored_pos hΔ hU
  have hB_pos : 0 < msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card := msvaExpBound_pos hΔ1
  have hC_pos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices hcore :
      (∀ᵐ ω ∂P, msvaIterCount G κ φ ℓ ω ≠ ⊤) ∧
      (∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P ≤
        ENNReal.ofReal ((C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)) by
    obtain ⟨hae_fin, hlint⟩ := hcore
    have hae_ext : ∀ᵐ ω ∂P, ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E)
        (deltas : List ℤ) (totalSteps : ℕ),
        msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
          .done ch deltas totalSteps ∧
        msvaTotalSteps G κ φ ℓ ω = ((totalSteps + ch.length + κ : ℕ) : ℕ∞) ∧
        ∃ hhappy : IsHappyChain G κ φ ch,
          let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G κ φ ch hhappy)
          chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
          G.IsPartialColoring κ φ' ∧
          G.ExtendsToEdge κ φ φ' ω.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ ch, φ' e' = φ e' := by
      filter_upwards [ae_validSampleSet hU hℓ1, hae_fin] with ω hω hfin
      cases hT : msvaIterCount G κ φ ℓ ω with
      | top => exact absurd hT hfin
      | coe t =>
        obtain ⟨hx, ch, deltas, steps, hdone, htot, _, hext⟩ :=
          msva_done_of_valid_and_finite hφ hκ hμ hΔ hκ_le hℓ3 hω hT
        exact ⟨t, hx, ch, deltas, steps, hdone, htot, hext⟩
    have hboch : ∫ ω, ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) ∂P ≤
        (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card := by
      have hf_meas : Measurable (fun ω => ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ)) :=
        (Measurable.of_discrete (f := fun n : ℕ∞ => (n.toNat : ℝ))).comp
          (measurable_msvaTotalSteps G κ φ ℓ)
      have hf_nonneg : 0 ≤ᵐ[P] fun ω => ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) :=
        Filter.Eventually.of_forall fun _ => Nat.cast_nonneg _
      rw [integral_eq_lintegral_of_nonneg_ae hf_nonneg hf_meas.aestronglyMeasurable]
      have hle_toENNReal : ∫⁻ ω, ENNReal.ofReal ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) ∂P ≤
          ∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P := by
        refine lintegral_mono fun ω => ?_
        cases msvaTotalSteps G κ φ ℓ ω <;> simp
      have hle_B := hle_toENNReal.trans hlint
      calc (∫⁻ ω, ENNReal.ofReal ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) ∂P).toReal
          ≤ (ENNReal.ofReal ((C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)).toReal :=
            ENNReal.toReal_mono ENNReal.ofReal_ne_top hle_B
        _ = (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card :=
            ENNReal.toReal_ofReal (by positivity)
    exact ⟨hae_ext, hlint, hboch⟩
  have hℓ_le_nat : ℓ ≤ C * (35840 * Δ ^ 15) := by
    have h1 : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ hΔ1
    have hp : msvaParam Δ = 35840 * Δ ^ 15 := max_eq_right (by omega)
    rwa [hp] at hℓ_hi
  have hper_iter_nat : 6 * Δ + 14 * ℓ + 4 ≤ C * (537600 * Δ ^ 15) := by
    have h1 : Δ ≤ Δ ^ 15 := Nat.le_self_pow (by omega) Δ
    have h2 : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ hΔ1
    have h64 : 6 * Δ + 4 ≤ C * (35840 * Δ ^ 15) := by nlinarith
    have h14 : 14 * ℓ ≤ C * (501760 * Δ ^ 15) := by nlinarith
    nlinarith
  have hlint_of_ae : (∀ᵐ ω ∂P, msvaIterCount G κ φ ℓ ω ≠ ⊤) →
      ∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P ≤
        ((∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂P) + 1) *
          ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := by
    intro hae_fin
    have hae_step : ∀ᵐ ω ∂P,
        (msvaTotalSteps G κ φ ℓ ω).toENNReal ≤
          ((msvaIterCount G κ φ ℓ ω).toENNReal + 1) * ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := by
      filter_upwards [ae_validSampleSet hU hℓ1, hae_fin] with ω hω hfin
      cases hT : msvaIterCount G κ φ ℓ ω with
      | top => exact absurd hT hfin
      | coe t =>
        obtain ⟨_, _, _, _, _, htot, h66, _⟩ :=
          msva_done_of_valid_and_finite hφ hκ hμ hΔ hκ_le hℓ3 hω hT
        rw [htot]
        norm_cast
    calc ∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P
        ≤ ∫⁻ ω, ((msvaIterCount G κ φ ℓ ω).toENNReal + 1) *
            ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) ∂P := lintegral_mono_ae hae_step
      _ = (∫⁻ ω, ((msvaIterCount G κ φ ℓ ω).toENNReal + 1) ∂P) *
            ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := lintegral_mul_const _ (by
              exact ((Measurable.of_discrete (f := ENat.toENNReal)).comp
                (measurable_msvaIterCount G κ φ ℓ)).add measurable_const)
      _ = ((∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂P) + 1) *
            ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := by
          rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  by_cases hΔ2 : 2 ≤ Δ
  · have hℓ_ge : 35840 * Δ ^ 15 ≤ ℓ := le_trans (le_max_right _ _) hℓ_lo
    have hae_fin : ∀ᵐ ω ∂P, msvaIterCount G κ φ ℓ ω ≠ ⊤ :=
      lemma_7_1_ae_finite hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ_ge
    refine ⟨hae_fin, ?_⟩
    have hET := lemma_7_1_expected_iters hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ_ge
    have hlint_step := hlint_of_ae hae_fin
    set t₀ : ℕ := Nat.ceil (Real.log ((2 * (G.edges.card : ℝ)) /
      ((G.uncolored φ).card : ℝ)) / Real.log 2)
    have h2m_le : 2 * G.edges.card ≤ Δ * Fintype.card V := two_mul_card_edges_le_mul_card G hΔ
    have hlam_le_m : (G.uncolored φ).card ≤ G.edges.card :=
      Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
    have hlam_pos : (0 : ℝ) < ((G.uncolored φ).card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < (G.edges.card : ℝ) := Nat.cast_pos.mpr (by omega)
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      have : 1 ≤ Δ * Fintype.card V := by omega
      have : 0 < Fintype.card V := by nlinarith
      exact Nat.cast_pos.mpr this
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog_bound : Real.log ((2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ)) ≤
        (Δ : ℝ) + logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := by
      have hle_ratio : (2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ) ≤
          (Δ : ℝ) * ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := by
        rw [← mul_div_assoc]
        have h2m_r : 2 * (G.edges.card : ℝ) ≤ (Δ : ℝ) * (Fintype.card V : ℝ) := by
          exact_mod_cast h2m_le
        exact div_le_div_of_nonneg_right h2m_r (le_of_lt hlam_pos)
      calc Real.log ((2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ))
          ≤ Real.log ((Δ : ℝ) * ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ))) :=
            Real.log_le_log (by positivity) hle_ratio
        _ = Real.log (Δ : ℝ) + Real.log ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) :=
            Real.log_mul (ne_of_gt hΔ_pos) (ne_of_gt (by positivity))
        _ ≤ (Δ : ℝ) + logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := by
            have hlogΔ : Real.log (Δ : ℝ) ≤ (Δ : ℝ) := by
              have := Real.log_le_sub_one_of_pos hΔ_pos; linarith
            exact add_le_add hlogΔ (le_max_right _ _)
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_nn : 0 ≤ Real.log ((2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ)) /
        Real.log 2 := by
      refine div_nonneg (Real.log_nonneg ?_) (by linarith)
      rw [one_le_div hlam_pos]
      have : ((G.uncolored φ).card : ℝ) ≤ (G.edges.card : ℝ) := Nat.cast_le.mpr hlam_le_m
      linarith
    have hdiv_le : Real.log ((2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ)) /
        Real.log 2 ≤ 2 * ((Δ : ℝ) + logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ))) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log 2)]
      have hnn : 0 ≤ (Δ : ℝ) + logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := by
        have : 0 ≤ logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := le_max_left _ _
        linarith
      nlinarith
    have ht0_prod : (t₀ : ℝ) + 2 ≤
        4 * (Δ : ℝ) * (logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) + 1) := by
      have hlt := Nat.ceil_lt_add_one hlog_nn
      have hΔ2r : (2 : ℝ) ≤ (Δ : ℝ) := Nat.cast_le.mpr hΔ2
      have hLnn : 0 ≤ logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := le_max_left _ _
      nlinarith
    have hper_iter : ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ) ≤ (C : ℝ) * (537600 * (Δ : ℝ) ^ 15) := by
      exact_mod_cast hper_iter_nat
    have hstep_real : ((t₀ : ℝ) + 2) * ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ) ≤
        (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card := by
      calc ((t₀ : ℝ) + 2) * ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ)
          ≤ (4 * (Δ : ℝ) * (logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) + 1)) *
              ((C : ℝ) * (537600 * (Δ : ℝ) ^ 15)) :=
            mul_le_mul ht0_prod hper_iter (by positivity) (by
              have : 0 ≤ logPos ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ)) := le_max_left _ _
              positivity)
        _ = (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card := by
            unfold msvaExpBound msvaExpConst; ring
    calc ∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P
        ≤ ((∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂P) + 1) *
            ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := hlint_step
      _ ≤ (ENNReal.ofReal ((t₀ : ℝ) + 1) + 1) * ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := by gcongr
      _ = ENNReal.ofReal (((t₀ : ℝ) + 2) * ((6 * Δ + 14 * ℓ + 4 : ℕ) : ℝ)) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
      _ ≤ ENNReal.ofReal ((C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card) :=
          ENNReal.ofReal_le_ofReal hstep_real
  · -- Case `Δ = 1`: deterministic `t = 0` termination (`msvaRun_done_of_maxDeg_one`).
    have hΔ_eq : Δ = 1 := by omega
    subst hΔ_eq
    have hae_zero : ∀ᵐ ω ∂P, msvaIterCount G κ φ ℓ ω = 0 := by
      filter_upwards [ae_validSampleSet hU hℓ1] with ω hω
      obtain ⟨he, hnone, hx⟩ := mem_orientedUncolored.mp hω.1
      obtain ⟨_, _, _, hdone, _, _⟩ :=
        msvaRun_done_of_maxDeg_one hφ hκ hμ hΔ he hnone hx hℓ1 (ω.2 0)
      have hnot1 : ¬ msvaRunningAt G κ φ ℓ ω 1 := by
        rintro ⟨hx', st, ds, hrun1⟩
        have hpre1 : prefixLengths ω.2 1 = [ω.2 0] := rfl
        rw [hpre1, hdone] at hrun1
        simp at hrun1
      have hle0 : msvaIterCount G κ φ ℓ ω ≤ 0 := by
        by_contra hgt
        have h1 : (1 : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω := by
          cases hT : msvaIterCount G κ φ ℓ ω with
          | top => exact le_top
          | coe m =>
            rw [hT] at hgt
            have : 0 < m := by
              by_contra hm; apply hgt; exact Nat.cast_le.mpr (by omega)
            exact Nat.cast_le.mpr this
        exact hnot1 ((msvaIterCount_ge_iff_of_mem hx 1).mp h1)
      exact nonpos_iff_eq_zero.mp hle0
    have hae_fin : ∀ᵐ ω ∂P, msvaIterCount G κ φ ℓ ω ≠ ⊤ := hae_zero.mono fun _ h => by simp [h]
    refine ⟨hae_fin, ?_⟩
    have hlint_step := hlint_of_ae hae_fin
    have hzero : ∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂P = 0 := by
      have hae : (fun ω => (msvaIterCount G κ φ ℓ ω).toENNReal) =ᵐ[P] fun _ => 0 :=
        hae_zero.mono fun ω h => by simp [h]
      rw [lintegral_congr_ae hae, lintegral_zero]
    calc ∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P
        ≤ ((∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂P) + 1) *
            ((6 * 1 + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := hlint_step
      _ = ((6 * 1 + 14 * ℓ + 4 : ℕ) : ℝ≥0∞) := by rw [hzero, zero_add, one_mul]
      _ = ENNReal.ofReal ((6 * 1 + 14 * ℓ + 4 : ℕ) : ℝ) := by rw [ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((C : ℝ) * msvaExpBound 1 (Fintype.card V) (G.uncolored φ).card) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : ((6 * 1 + 14 * ℓ + 4 : ℕ) : ℝ) ≤ (C : ℝ) * (537600 * (1 : ℝ) ^ 15) := by
            exact_mod_cast hper_iter_nat
          have h2 : (537600 * (1 : ℝ) ^ 15) ≤ msvaExpBound 1 (Fintype.card V) (G.uncolored φ).card := by
            unfold msvaExpBound msvaExpConst logPos
            have : (0 : ℝ) ≤ max 0 (Real.log ((Fintype.card V : ℝ) / ((G.uncolored φ).card : ℝ))) :=
              le_max_left _ _
            nlinarith
          nlinarith

/-- **Proposition C.5 (Markov cutoff) for any `ℓ ∈ [msvaParam Δ, C * msvaParam Δ]`**:
with probability at least `1 / 2`, MSVA terminates within `2 * C * msvaExpBound Δ n λ` elementary
steps and extends `φ` to the sampled uncolored edge. -/
theorem proposition_C_5_markov_of_param [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ C : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hC : 1 ≤ C) (hℓ_lo : msvaParam Δ ≤ ℓ) (hℓ_hi : ℓ ≤ C * msvaParam Δ) :
    let P := msvaMeasure G φ ℓ
    let B := (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card
    (1 / 2 : ℝ≥0∞) ≤
      P { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
          (totalSteps : ℕ),
        msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
          .done ch deltas totalSteps ∧
        ((totalSteps + ch.length + κ : ℕ) : ℝ) ≤ 2 * B ∧
        ∃ hhappy : IsHappyChain G κ φ ch,
          let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G κ φ ch hhappy)
          chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
          G.IsPartialColoring κ φ' ∧
          G.ExtendsToEdge κ φ φ' ω.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ ch, φ' e' = φ e' } := by
  intro P B
  have hℓ1 : 1 ≤ ℓ := le_trans (by omega : 1 ≤ 3) (le_trans (le_max_left _ _) hℓ_lo)
  have : IsProbabilityMeasure P := isProbabilityMeasure_msvaMeasure hU hℓ1
  have hΔ1 : 1 ≤ Δ := one_le_maxDeg_of_uncolored_pos hΔ hU
  have hB_pos : 0 < B := mul_pos (Nat.cast_pos.mpr (by omega)) (msvaExpBound_pos hΔ1)
  obtain ⟨hae_ext, hlint, _⟩ :=
    proposition_C_5_model_of_param hφ hκ hμ hΔ hκ_le hU hC hℓ_lo hℓ_hi
  let f : MSVASample V E → ℝ≥0∞ := fun ω => (msvaTotalSteps G κ φ ℓ ω).toENNReal
  have hf_meas : Measurable f :=
    (Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_msvaTotalSteps G κ φ ℓ)
  have hmarkov := mul_meas_ge_le_lintegral (μ := P) hf_meas (ENNReal.ofReal (2 * B))
  have hbad_le : P { ω | ENNReal.ofReal (2 * B) ≤ f ω } ≤ (1 / 2 : ℝ≥0∞) := by
    have hmul_le : P { ω | ENNReal.ofReal (2 * B) ≤ f ω } * ENNReal.ofReal (2 * B) ≤
        ENNReal.ofReal B := by rw [mul_comm]; exact hmarkov.trans hlint
    have h2B_ne0 : ENNReal.ofReal (2 * B) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [← ENNReal.le_div_iff_mul_le (Or.inl h2B_ne0) (Or.inl ENNReal.ofReal_ne_top)] at hmul_le
    refine hmul_le.trans ?_
    rw [← ENNReal.ofReal_div_of_pos (by linarith : 0 < 2 * B)]
    have hdiv : B / (2 * B) = (1 : ℝ) / 2 := by field_simp [ne_of_gt hB_pos]
    rw [hdiv, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  let Good : Set (MSVASample V E) :=
    { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done ch deltas totalSteps ∧
      ((totalSteps + ch.length + κ : ℕ) : ℝ) ≤ 2 * B ∧
      ∃ hhappy : IsHappyChain G κ φ ch,
        let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G κ φ ch hhappy)
        chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring κ φ' ∧
        G.ExtendsToEdge κ φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ ch, φ' e' = φ e' }
  let Ext : Set (MSVASample V E) :=
    { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done ch deltas totalSteps ∧
      msvaTotalSteps G κ φ ℓ ω = ((totalSteps + ch.length + κ : ℕ) : ℕ∞) ∧
      ∃ hhappy : IsHappyChain G κ φ ch,
        let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G κ φ ch hhappy)
        chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring κ φ' ∧
        G.ExtendsToEdge κ φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ ch, φ' e' = φ e' }
  have hsub : { ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext ⊆ Good := by
    rintro ω ⟨hlt, t, hx, ch, deltas, steps, hdone, htot, hext⟩
    have hlt' : f ω < ENNReal.ofReal (2 * B) := lt_of_not_ge hlt
    have hle_real : ((steps + ch.length + κ : ℕ) : ℝ) ≤ 2 * B := by
      have hf_eq : f ω = ENNReal.ofReal ((steps + ch.length + κ : ℕ) : ℝ) := by
        simp only [f, htot, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      rw [hf_eq] at hlt'
      exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt')
    exact ⟨t, hx, ch, deltas, steps, hdone, hle_real, hext⟩
  have hP_compl : (1 / 2 : ℝ≥0∞) ≤ P { ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ := by
    have hmeas_bad : MeasurableSet { ω | ENNReal.ofReal (2 * B) ≤ f ω } :=
      hf_meas measurableSet_Ici
    rw [prob_compl_eq_one_sub hmeas_bad]
    have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
    rw [← h12]
    exact tsub_le_tsub_left hbad_le 1
  have hP_inter : P ({ ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext) =
      P { ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ := by
    have hExt_compl : P Extᶜ = 0 := ae_iff.mp hae_ext
    apply le_antisymm (measure_mono Set.inter_subset_left)
    have hcov : { ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ⊆
        ({ ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext) ∪ Extᶜ := by
      intro ω hω; by_cases hE : ω ∈ Ext <;> [exact Or.inl ⟨hω, hE⟩; exact Or.inr hE]
    calc P { ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ
        ≤ P (({ ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext) ∪ Extᶜ) := measure_mono hcov
      _ ≤ P ({ ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext) + P Extᶜ := measure_union_le _ _
      _ = P ({ ω | ENNReal.ofReal (2 * B) ≤ f ω }ᶜ ∩ Ext) := by rw [hExt_compl, add_zero]
  exact hP_compl.trans (hP_inter.symm.le.trans (measure_mono hsub))

/-- **Proposition C.3 ([BernshteynD23]) for any `ℓ ∈ [msvaParam Δ, C * msvaParam Δ]`**
(simple-graph specialization, `μ = 1`, `κ = Δ + 1`). -/
theorem proposition_C_3_model_of_param [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {Δ C : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring (Δ + 1) φ) (hΔ : ∀ z, G.deg z ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hC : 1 ≤ C) (hℓ_lo : msvaParam Δ ≤ ℓ) (hℓ_hi : ℓ ≤ C * msvaParam Δ) :
    let P := msvaMeasure G φ ℓ
    (∀ᵐ ω ∂P, ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G (Δ + 1) φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done ch deltas totalSteps ∧
      msvaTotalSteps G (Δ + 1) φ ℓ ω = ((totalSteps + ch.length + (Δ + 1) : ℕ) : ℕ∞) ∧
      ∃ hhappy : IsHappyChain G (Δ + 1) φ ch,
        let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G (Δ + 1) φ ch hhappy)
        chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring (Δ + 1) φ' ∧
        G.ExtendsToEdge (Δ + 1) φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ ch, φ' e' = φ e') ∧
    (∫⁻ ω, (msvaTotalSteps G (Δ + 1) φ ℓ ω).toENNReal ∂P ≤
      ENNReal.ofReal ((C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)) ∧
    (∫ ω, ((msvaTotalSteps G (Δ + 1) φ ℓ ω).toNat : ℝ) ∂P ≤
      (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card) := by
  have hΔ1 : 1 ≤ Δ := one_le_maxDeg_of_uncolored_pos hΔ hU
  have hμ : ∀ u v, G.mult u v ≤ 1 := by
    intro u v
    rw [EdgeGraph.mult, Finset.card_le_one]
    intro e1 he1 e2 he2
    rw [Finset.mem_filter] at he1 he2
    exact hsimp e1 he1.1 e2 he2.1 (he1.2.trans he2.2.symm)
  exact proposition_C_5_model_of_param hφ (fun z => by have := hΔ z; omega) hμ hΔ (by omega) hU
    hC hℓ_lo hℓ_hi

/-- **Proposition C.3 (Markov cutoff) for any `ℓ ∈ [msvaParam Δ, C * msvaParam Δ]`**. -/
theorem proposition_C_3_markov_of_param [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {Δ C : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring (Δ + 1) φ) (hΔ : ∀ z, G.deg z ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hC : 1 ≤ C) (hℓ_lo : msvaParam Δ ≤ ℓ) (hℓ_hi : ℓ ≤ C * msvaParam Δ) :
    let P := msvaMeasure G φ ℓ
    let B := (C : ℝ) * msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card
    (1 / 2 : ℝ≥0∞) ≤
      P { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (ch : List E) (deltas : List ℤ)
          (totalSteps : ℕ),
        msvaRun G (Δ + 1) φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
          .done ch deltas totalSteps ∧
        ((totalSteps + ch.length + (Δ + 1) : ℕ) : ℝ) ≤ 2 * B ∧
        ∃ hhappy : IsHappyChain G (Δ + 1) φ ch,
          let φ' := aug φ ch hhappy.1.1.nonempty (happyColor G (Δ + 1) φ ch hhappy)
          chainStart ch hhappy.1.1.nonempty = ω.1.edge ∧
          G.IsPartialColoring (Δ + 1) φ' ∧
          G.ExtendsToEdge (Δ + 1) φ φ' ω.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ ch, φ' e' = φ e' } := by
  have hΔ1 : 1 ≤ Δ := one_le_maxDeg_of_uncolored_pos hΔ hU
  have hμ : ∀ u v, G.mult u v ≤ 1 := by
    intro u v
    rw [EdgeGraph.mult, Finset.card_le_one]
    intro e1 he1 e2 he2
    rw [Finset.mem_filter] at he1 he2
    exact hsimp e1 he1.1 e2 he2.1 (he1.2.trans he2.2.symm)
  exact proposition_C_5_markov_of_param hφ (fun z => by have := hΔ z; omega) hμ hΔ (by omega) hU
    hC hℓ_lo hℓ_hi

/-- **Proposition C.5 ([Dhawan24, Theorem 1.6, part 1]) on the MSVA model** (loopless multigraph
form, `κ = Δ + μ` with `μ ≤ Δ`, more generally `∀ z, G.deg z + μ ≤ κ` and `κ ≤ 2 * Δ`):
for any partial `κ`-coloring `φ` with `λ = (G.uncolored φ).card ≥ 1`:
1. Almost surely under `msvaMeasure G φ (msvaParam Δ)`, MSVA terminates and outputs a happy chain
   whose shift-and-augment extends `φ` to the sampled uncolored edge `ω.1.edge`.
2. The expected total elementary step count satisfies
   `E[msvaTotalSteps] ≤ 2150400 * Δ^16 * (logPos (n / λ) + 1)` (in both `lintegral` and Bochner
   `integral` forms). -/
theorem proposition_C_5_model [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let ℓ := msvaParam Δ
    let P := msvaMeasure G φ ℓ
    (∀ᵐ ω ∂P, ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done C deltas totalSteps ∧
      msvaTotalSteps G κ φ ℓ ω = ((totalSteps + C.length + κ : ℕ) : ℕ∞) ∧
      ∃ hhappy : IsHappyChain G κ φ C,
        let φ' := aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)
        chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring κ φ' ∧
        G.ExtendsToEdge κ φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ C, φ' e' = φ e') ∧
    (∫⁻ ω, (msvaTotalSteps G κ φ ℓ ω).toENNReal ∂P ≤
      ENNReal.ofReal (msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)) ∧
    (∫ ω, ((msvaTotalSteps G κ φ ℓ ω).toNat : ℝ) ∂P ≤
      msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card) := by
  simpa using proposition_C_5_model_of_param hφ hκ hμ hΔ hκ_le hU (C := 1) (ℓ := msvaParam Δ)
    le_rfl le_rfl (by simp)

/-- **Proposition C.5 (Markov cutoff, probability `≥ 1/2` at twice expected step bound)**:
for any loopless multigraph `G` with `∀ z, G.deg z ≤ Δ`, `∀ u v, G.mult u v ≤ μ`,
`∀ z, G.deg z + μ ≤ κ`, `κ ≤ 2 * Δ`, and `λ = (G.uncolored φ).card ≥ 1`, with probability at least
`1 / 2` under `msvaMeasure G φ (msvaParam Δ)`, MSVA terminates within at most
`2 * msvaExpBound Δ n λ` elementary steps and produces an augmenting chain extending `φ` to the
sampled uncolored edge. (This is the exact Markov step used in the proof of Lemma C.4.) -/
theorem proposition_C_5_markov [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let ℓ := msvaParam Δ
    let P := msvaMeasure G φ ℓ
    let B := msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card
    (1 / 2 : ℝ≥0∞) ≤
      P { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ)
          (totalSteps : ℕ),
        msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
          .done C deltas totalSteps ∧
        ((totalSteps + C.length + κ : ℕ) : ℝ) ≤ 2 * B ∧
        ∃ hhappy : IsHappyChain G κ φ C,
          let φ' := aug φ C hhappy.1.1.nonempty (happyColor G κ φ C hhappy)
          chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
          G.IsPartialColoring κ φ' ∧
          G.ExtendsToEdge κ φ φ' ω.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ C, φ' e' = φ e' } := by
  simpa using proposition_C_5_markov_of_param hφ hκ hμ hΔ hκ_le hU (C := 1) (ℓ := msvaParam Δ)
    le_rfl le_rfl (by simp)

/-- **Proposition C.3 ([BernshteynD23]) on the MSVA model** (simple-graph specialization,
`μ = 1`, `κ = Δ + 1`):
for any simple graph `G` with `∀ z, G.deg z ≤ Δ`, partial `(Δ + 1)`-coloring `φ`, and
`λ = (G.uncolored φ).card ≥ 1`:
1. Almost surely under `msvaMeasure G φ (msvaParam Δ)`, MSVA terminates with a happy chain
   extending `φ` to the sampled uncolored edge.
2. The expected total elementary step count is at most
   `2150400 * Δ^16 * (logPos (n / λ) + 1)`. -/
theorem proposition_C_3_model [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring (Δ + 1) φ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let ℓ := msvaParam Δ
    let P := msvaMeasure G φ ℓ
    (∀ᵐ ω ∂P, ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ)
        (totalSteps : ℕ),
      msvaRun G (Δ + 1) φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
        .done C deltas totalSteps ∧
      msvaTotalSteps G (Δ + 1) φ ℓ ω = ((totalSteps + C.length + (Δ + 1) : ℕ) : ℕ∞) ∧
      ∃ hhappy : IsHappyChain G (Δ + 1) φ C,
        let φ' := aug φ C hhappy.1.1.nonempty (happyColor G (Δ + 1) φ C hhappy)
        chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
        G.IsPartialColoring (Δ + 1) φ' ∧
        G.ExtendsToEdge (Δ + 1) φ φ' ω.1.edge ∧
        G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
        (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
        ∀ e' ∉ C, φ' e' = φ e') ∧
    (∫⁻ ω, (msvaTotalSteps G (Δ + 1) φ ℓ ω).toENNReal ∂P ≤
      ENNReal.ofReal (msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card)) ∧
    (∫ ω, ((msvaTotalSteps G (Δ + 1) φ ℓ ω).toNat : ℝ) ∂P ≤
      msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card) := by
  simpa using proposition_C_3_model_of_param hsimp hφ hΔ hU (C := 1) (ℓ := msvaParam Δ)
    le_rfl le_rfl (by simp)

/-- **Proposition C.3 (Markov cutoff, probability `≥ 1/2` at twice expected step bound)**
for simple graphs (`κ = Δ + 1`). -/
theorem proposition_C_3_markov [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring (Δ + 1) φ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let ℓ := msvaParam Δ
    let P := msvaMeasure G φ ℓ
    let B := msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card
    (1 / 2 : ℝ≥0∞) ≤
      P { ω | ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ)
          (totalSteps : ℕ),
        msvaRun G (Δ + 1) φ ω.1.edge ω.1.vert hx ℓ (prefixLengths ω.2 (t + 1)) =
          .done C deltas totalSteps ∧
        ((totalSteps + C.length + (Δ + 1) : ℕ) : ℝ) ≤ 2 * B ∧
        ∃ hhappy : IsHappyChain G (Δ + 1) φ C,
          let φ' := aug φ C hhappy.1.1.nonempty (happyColor G (Δ + 1) φ C hhappy)
          chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
          G.IsPartialColoring (Δ + 1) φ' ∧
          G.ExtendsToEdge (Δ + 1) φ φ' ω.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ C, φ' e' = φ e' } := by
  simpa using proposition_C_3_markov_of_param hsimp hφ hΔ hU (C := 1) (ℓ := msvaParam Δ)
    le_rfl le_rfl (by simp)

end Vizing.MSVA
