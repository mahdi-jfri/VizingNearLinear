module

public import Vizing.SmallDelta.Concentration
public import Vizing.SmallDelta.LemmaC2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Case 2 concentration for Lemma C.4 (arbitrary `c ≥ 1`, cutoff, random `λ₂`, `ℝ≥0∞` costs)

This file generalizes the Case 2 concentration of **Lemma C.4** (`small-delta.tex:56-101`,
`small-delta.tex:109-123`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and
T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3) so that both the MSVA model
(`c = 16`, `Vizing/SmallDelta/MSVAAttempts.lean`) and WordRAM MSVA programs (`c = 17` and
program-specific cutoffs, with random post-Stage-2 edge counts `lam₂(ω) ≤ λ₀` and `ℝ≥0∞`-valued
step costs) can apply it directly:

* **Uniform `appcExpectConst` bounds & cutoff bridges**:
  - `appcExpectConst_two_le_sixteen` (`∀ c, appcExpectConst c 2 ≤ 16`),
  - `appcExpectConst_two_le_one_of_ge_sixteen` (`∀ c ≥ 16, appcExpectConst c 2 ≤ 1`),
  - `lemmaC4Case2ConstGen C_cut := 56 * C_cut`,
  - `cutoff_le_mul_real_log_of_logPos`, `cutoff_le_mul_real_log_of_logPos_add_one`,
    `cutoff_le_mul_real_log_of_nat_log`.
* **Almost-sure termination**: `measure_iInter_attempt_failures_eq_zero`.
* **Parametric deterministic-`l` Case 2 concentration**:
  - `lemma_C_4_case2_weighted_sum_bad_gen` (from geometric tails),
  - `lemma_C_4_case2_totalSteps_whp_ennreal_gen_mult` and
    `lemma_C_4_case2_totalSteps_whp_ennreal_gen` (from attempt-failure filtrations `(𝒢, F, ℓ)`).

(See `Vizing/SmallDelta/LemmaC4RandLam.lean` for the random post-Stage-2 edge count `lam₂(ω) ≤ λ₀`
and `ℝ≥0∞`-cost forms built on top of this file.)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Uniform `appcExpectConst` bounds and cutoff bridges -/

/-- Explicit general constant `lemmaC4Case2ConstGen C_cut := 56 * C_cut` for Lemma C.4, Case 2,
valid for every exponent `c ≥ 1` and cutoff constant `C_cut : ℕ`. -/
def lemmaC4Case2ConstGen (C_cut : ℕ) : ℕ := 56 * C_cut

private lemma nat_add_one_le_two_pow (c : ℕ) : c + 1 ≤ 2 ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ]
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega

/-- Uniform upper bound `appcExpectConst c 2 ≤ 16` valid for every `c : ℕ`. -/
theorem appcExpectConst_two_le_sixteen (c : ℕ) : appcExpectConst c 2 ≤ 16 := by
  unfold appcExpectConst
  have hlog2e : Real.log (2 * Real.exp 1) ≤ 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hpow : ((c : ℝ) + 1) ≤ (2 : ℝ) ^ c := by exact_mod_cast nat_add_one_le_two_pow c
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  rw [div_le_iff₀ hpow_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

private lemma sixteen_mul_add_one_le_two_pow {c : ℕ} (hc : 16 ≤ c) :
    16 * (c + 1) ≤ 2 ^ c := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Sharper bound `appcExpectConst c 2 ≤ 1` for every `c ≥ 16` (covering both the `c = 16` MSVA
model and the `c = 17` WordRAM MSVA program). -/
theorem appcExpectConst_two_le_one_of_ge_sixteen {c : ℕ} (hc : 16 ≤ c) :
    appcExpectConst c 2 ≤ 1 := by
  unfold appcExpectConst
  have hlog2e : Real.log (2 * Real.exp 1) ≤ 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hpow : (16 : ℝ) * ((c : ℝ) + 1) ≤ (2 : ℝ) ^ c := by
    exact_mod_cast sixteen_mul_add_one_le_two_pow hc
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  rw [div_le_one hpow_pos]
  nlinarith [Nat.cast_nonneg (α := ℝ) c]

/-- Bridge from a `max 0 (log (n / i)) + 1` cutoff bound (matching `MSVA.logPos (n / i) + 1`) to
`C_cut * Δ^c * Real.log (n / i)` for `1 ≤ i`, `2 * i ≤ n`. -/
theorem cutoff_le_mul_real_log_of_logPos {c C_exp Δ n i : ℕ} {cutoff : ℕ → ℕ}
    (hi : 1 ≤ i) (h2i : 2 * i ≤ n)
    (h : (cutoff i : ℝ) ≤
      (C_exp : ℝ) * (Δ : ℝ) ^ c * (max 0 (Real.log ((n : ℝ) / (i : ℝ))) + 1)) :
    (cutoff i : ℝ) ≤ ((3 * C_exp : ℕ) : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]; exact_mod_cast h2i
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / (i : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hmax : max 0 (Real.log ((n : ℝ) / (i : ℝ))) = Real.log ((n : ℝ) / (i : ℝ)) :=
    max_eq_right hlog_pos.le
  rw [hmax] at h
  have hcoeff_nn : 0 ≤ (C_exp : ℝ) * (Δ : ℝ) ^ c := by positivity
  have h3 : Real.log ((n : ℝ) / (i : ℝ)) + 1 ≤ 3 * Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h3 hcoeff_nn
  push_cast
  linarith

/-- Ceiling variant (`+ 1`) of `cutoff_le_mul_real_log_of_logPos`. -/
theorem cutoff_le_mul_real_log_of_logPos_add_one {c C_exp Δ n i : ℕ} {cutoff : ℕ → ℕ}
    (hΔ : 1 ≤ Δ) (hi : 1 ≤ i) (h2i : 2 * i ≤ n)
    (h : (cutoff i : ℝ) ≤
      (C_exp : ℝ) * (Δ : ℝ) ^ c * (max 0 (Real.log ((n : ℝ) / (i : ℝ))) + 1) + 1) :
    (cutoff i : ℝ) ≤ ((3 * C_exp + 2 : ℕ) : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]; exact_mod_cast h2i
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / (i : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hmax : max 0 (Real.log ((n : ℝ) / (i : ℝ))) = Real.log ((n : ℝ) / (i : ℝ)) :=
    max_eq_right hlog_pos.le
  rw [hmax] at h
  have hΔc : (1 : ℝ) ≤ (Δ : ℝ) ^ c := one_le_pow₀ (by exact_mod_cast hΔ)
  have hcoeff_nn : 0 ≤ (C_exp : ℝ) * (Δ : ℝ) ^ c := by positivity
  have h1_le : (1 : ℝ) ≤ 2 * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)) := by nlinarith
  have h3 : Real.log ((n : ℝ) / (i : ℝ)) + 1 ≤ 3 * Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_left h3 hcoeff_nn
  push_cast
  linarith

/-- Bridge from a discrete-log cutoff bound `C_exp * Δ^c * (Nat.log 2 (n / i) + 1)` (natural for
WordRAM programs computing `log2 (n / i)`) to `(3 * C_exp) * Δ^c * Real.log (n / i)`. -/
theorem cutoff_le_mul_real_log_of_nat_log {c C_exp Δ n i : ℕ} {cutoff : ℕ → ℕ}
    (hi : 1 ≤ i) (h2i : 2 * i ≤ n)
    (h : (cutoff i : ℝ) ≤ (C_exp : ℝ) * (Δ : ℝ) ^ c * ((Nat.log 2 (n / i) : ℝ) + 1)) :
    (cutoff i : ℝ) ≤ ((3 * C_exp : ℕ) : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_ge1 : 1 ≤ n / i := by
    have : 2 ≤ n / i := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    omega
  have hq_le : ((n / i : ℕ) : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]
    exact_mod_cast Nat.div_mul_le_self n i
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat_le : (Nat.log 2 (n / i) : ℝ) ≤ Real.log ((n : ℝ) / (i : ℝ)) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, mul_comm]
    calc Real.log 2 * (Nat.log 2 (n / i) : ℝ)
        ≤ Real.log ((n / i : ℕ) : ℝ) := log_two_mul_nat_log_le_real_log hq_ge1
      _ ≤ Real.log ((n : ℝ) / (i : ℝ)) :=
          Real.log_le_log (Nat.cast_pos.mpr (by omega)) hq_le
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]; exact_mod_cast h2i
  have h3 := nat_log_div_add_one_le_three_mul_real_log h2_le
  have hle : (Nat.log 2 (n / i) : ℝ) + 1 ≤ 3 * Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hcoeff_nn : 0 ≤ (C_exp : ℝ) * (Δ : ℝ) ^ c := by positivity
  have hmul := mul_le_mul_of_nonneg_left hle hcoeff_nn
  push_cast
  linarith

/-! ### Almost-sure termination of independent/adapted attempts -/

/-- If every attempt `r` fails with conditional probability at most `1 / 2` given `𝒢 r`, then the
event `⋂ r : ℕ, F r` that all attempts fail has measure `0`. -/
theorem measure_iInter_attempt_failures_eq_zero
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (𝒢 : Filtration ℕ m₀) {F : ℕ → Set Ω}
    (hF_meas : ∀ r, MeasurableSet[𝒢 (r + 1)] (F r))
    (hF_fail : ∀ r, ∀ B, MeasurableSet[𝒢 r] B → μ.real (B ∩ F r) ≤ μ.real B * (1 / 2 : ℝ)) :
    μ (⋂ r : ℕ, F r) = 0 := by
  have hprefix : ∀ k : ℕ, μ.real (⋂ r ∈ Finset.range k, F r) ≤ (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
      simp [measureReal_def]
    | succ k ih =>
      have hB_meas : MeasurableSet[𝒢 k] (⋂ r ∈ Finset.range k, F r) := by
        refine Finset.measurableSet_biInter (Finset.range k) fun r hr => ?_
        have hrk : r + 1 ≤ k := Finset.mem_range.mp hr
        exact 𝒢.mono hrk (F r) (hF_meas r)
      have hset : (⋂ r ∈ Finset.range (k + 1), F r) =
          (⋂ r ∈ Finset.range k, F r) ∩ F k := by
        ext ω
        simp only [Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff, Set.mem_inter_iff]
        constructor
        · intro h; exact ⟨fun r hr => h r (le_of_lt hr), h k le_rfl⟩
        · rintro ⟨h1, h2⟩ r hr
          rcases lt_or_eq_of_le hr with hlt | rfl
          · exact h1 r hlt
          · exact h2
      rw [hset, pow_succ]
      calc μ.real ((⋂ r ∈ Finset.range k, F r) ∩ F k)
          ≤ μ.real (⋂ r ∈ Finset.range k, F r) * (1 / 2 : ℝ) := hF_fail k _ hB_meas
        _ ≤ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right ih (by norm_num)
  have hle_all : ∀ k : ℕ, μ.real (⋂ r : ℕ, F r) ≤ (1 / 2 : ℝ) ^ k := fun k => by
    have hsub : (⋂ r : ℕ, F r) ⊆ ⋂ r ∈ Finset.range k, F r :=
      Set.subset_iInter fun r => Set.subset_iInter fun _ => Set.iInter_subset F r
    exact le_trans (measureReal_mono hsub (measure_ne_top μ _)) (hprefix k)
  have hle0 : μ.real (⋂ r : ℕ, F r) ≤ 0 :=
    ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall hle_all)
  have heq0 : μ.real (⋂ r : ℕ, F r) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
  rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq0
  exact heq0.resolve_right (measure_ne_top μ _)

/-! ### General parametric Case 2 concentration (deterministic `l ≤ λ₀`) -/

/-- Core weighted-sum failure bound for Lemma C.4, Case 2, parametric in `c ≥ 1`, cutoff function
`cutoff : ℕ → ℕ`, cutoff constant `C_cut : ℕ`, and expectation multiplier `K_mult : ℕ`. -/
theorem lemma_C_4_case2_weighted_sum_bad_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c C_cut K_mult n m Δ l d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hl : l ≤ smallDeltaLam0 c n m Δ)
    {cutoff : ℕ → ℕ}
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    (hK_mult : 3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ) ≤
      (K_mult : ℝ) * ((d + 2 : ℕ) : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1)) :
    μ {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
        ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  have hlam0_case2 := smallDeltaLam0_case2_le hn hnm hΔ hc hcase2
  have h2lam0 := two_mul_smallDeltaLam0_le_of_case2 hn hnm hhand hΔ hc hcase2
  have h2l : 2 * l ≤ n := by omega
  have hl_le : (l : ℝ) ≤ 2 * (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by
    have hlR : (l : ℝ) ≤ (smallDeltaLam0 c n m Δ : ℝ) := by exact_mod_cast hl
    have heq : 2 * ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) = 2 * (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by ring
    linarith
  have hconc := lemma_C_4_case2_tail_ennreal (d := d + 2) (C_lam := 2) ℱ hn hnm hΔ
    hc (by norm_num : (1 : ℝ) ≤ 2) h2l hl_le h2lam0.2 hcase2 hℓ_meas hℓ_geom
  set BadTime : Set Ω := {ω |
    (3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
      ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))}
  have hsub : {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
        ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ ⊆ BadTime := by
    intro ω hω
    by_contra hnot
    apply hω
    simp only [BadTime, Set.mem_ofPred_eq, not_le] at hnot
    have hsum_le : ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) ≤
        (C_cut : ℝ) * (Δ : ℝ) ^ c *
          ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) := by
      rw [Nat.cast_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Nat.cast_mul]
      have hcut := hcutoff (l - j.val) (by omega) (by omega)
      have hmul := mul_le_mul_of_nonneg_left hcut (Nat.cast_nonneg (α := ℝ) (ℓ j ω))
      linarith
    have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
    have hstep1 : (C_cut : ℝ) * (Δ : ℝ) ^ c *
          ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
        (C_cut : ℝ) * (3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) * (m : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hnot.le (by positivity : 0 ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c)
      have hcancel : (C_cut : ℝ) * (Δ : ℝ) ^ c *
          ((3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c)) =
          (C_cut : ℝ) * (3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) * (m : ℝ) := by
        field_simp [hΔc_pos.ne']
      linarith
    have hcoeff : (C_cut : ℝ) * (3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) ≤
        ((K_mult * C_cut * (d + 2) : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hK_mult (Nat.cast_nonneg (α := ℝ) C_cut)
      push_cast at hmul ⊢
      linarith
    have hstep2 : (C_cut : ℝ) * (3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ)) * (m : ℝ) ≤
        ((K_mult * C_cut * (d + 2) : ℕ) : ℝ) * (m : ℝ) :=
      mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg _)
    have hmlog : (m : ℝ) ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by
      have h1 : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have hK_nn : (0 : ℝ) ≤ ((K_mult * C_cut * (d + 2) : ℕ) : ℝ) := Nat.cast_nonneg _
    have hstep3 : ((K_mult * C_cut * (d + 2) : ℕ) : ℝ) * (m : ℝ) + 1 ≤
        ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
      have hmul1 := mul_le_mul_of_nonneg_left hmlog hK_nn
      push_cast at hmul1 ⊢
      have hmlog_nn : 0 ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by positivity
      have hK_nn' : (0 : ℝ) ≤ (K_mult : ℝ) * (C_cut : ℝ) * ((d : ℝ) + 2) := by positivity
      nlinarith
    show ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
        ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)
    linarith
  exact (measure_mono hsub).trans hconc

/-- **Parametric Lemma C.4, Case 2 `ℝ≥0∞` high-probability bound (custom expectation multiplier
`K_mult`, arbitrary `c ≥ 1` and cutoff `cutoff : ℕ → ℕ`).**

Departure from the paper:
1. Uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_totalSteps_whp_ennreal_gen_mult
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c C_cut K_mult n m Δ l d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hl : l ≤ smallDeltaLam0 c n m Δ)
    {cutoff : ℕ → ℕ}
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    (hK_mult : 3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ) ≤
      (K_mult : ℝ) * ((d + 2 : ℕ) : ℝ))
    (𝒢 : Fin l → Filtration ℕ m₀)
    (h𝒢0 : ∀ j : Fin l, 𝒢 j 0 = ℱ j.val)
    {F : Fin l → ℕ → Set Ω}
    (hF_meas : ∀ j : Fin l, ∀ r, MeasurableSet[𝒢 j (r + 1)] (F j r))
    (hF_fail : ∀ j : Fin l, ∀ r, ∀ B, MeasurableSet[𝒢 j r] B →
      μ.real (B ∩ F j r) ≤ μ.real B * (1 / 2 : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_sub : ∀ j : Fin l, ∀ k ≥ 1, {ω | k ≤ ℓ j ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F j r) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ ({ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r} ∩
        {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
          ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
            ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}) := by
  have hgeom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1) := by
    intro j k hk A hA
    have hA' : MeasurableSet[𝒢 j 0] A := by rwa [h𝒢0 j]
    exact geom_tail_of_attempt_failures (𝒢 j) (hF_meas j) (hF_fail j) (hℓ_sub j) hk hA'
  have hfail_zero : μ {ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r}ᶜ = 0 := by
    have hEq : {ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r}ᶜ = ⋃ j : Fin l, ⋂ r : ℕ, F j r := by
      ext ω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter,
        not_forall, not_exists, not_not]
    rw [hEq]
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (⋃ j : Fin l, ⋂ r : ℕ, F j r)
        ≤ ∑' j : Fin l, μ (⋂ r : ℕ, F j r) := measure_iUnion_le _
      _ = ∑' _j : Fin l, (0 : ℝ≥0∞) := by
          congr 1; funext j
          exact measure_iInter_attempt_failures_eq_zero (𝒢 j) (hF_meas j) (hF_fail j)
      _ = 0 := by simp
  have hbad := lemma_C_4_case2_weighted_sum_bad_gen ℱ hc hn hnm hhand hΔ hcase2 hl hcutoff
    hK_mult hℓ_meas hgeom
  refine prob_ge_one_sub_of_compl_le ?_
  rw [Set.compl_inter]
  calc μ ({ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r}ᶜ ∪
          {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
            ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ)
      ≤ μ {ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r}ᶜ +
          μ {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
            ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ := measure_union_le _ _
    _ = μ {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
            ((K_mult * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ := by rw [hfail_zero, zero_add]
    _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := hbad

/-- **Parametric Lemma C.4, Case 2 `ℝ≥0∞` high-probability bound (valid for every `c ≥ 1` and
arbitrary cutoff `cutoff : ℕ → ℕ` with constant `C_cut : ℕ`).**

Departure from the paper:
1. Uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_totalSteps_whp_ennreal_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c C_cut n m Δ l d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hl : l ≤ smallDeltaLam0 c n m Δ)
    {cutoff : ℕ → ℕ}
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    (𝒢 : Fin l → Filtration ℕ m₀)
    (h𝒢0 : ∀ j : Fin l, 𝒢 j 0 = ℱ j.val)
    {F : Fin l → ℕ → Set Ω}
    (hF_meas : ∀ j : Fin l, ∀ r, MeasurableSet[𝒢 j (r + 1)] (F j r))
    (hF_fail : ∀ j : Fin l, ∀ r, ∀ B, MeasurableSet[𝒢 j r] B →
      μ.real (B ∩ F j r) ≤ μ.real B * (1 / 2 : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_sub : ∀ j : Fin l, ∀ k ≥ 1, {ω | k ≤ ℓ j ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F j r) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ ({ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r} ∩
        {ω | ((∑ j : Fin l, ℓ j ω * cutoff (l - j.val) : ℕ) : ℝ) + 1 ≤
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
            ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}) := by
  have hK : 3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ) ≤
      (56 : ℝ) * ((d + 2 : ℕ) : ℝ) := by
    have h16 := appcExpectConst_two_le_sixteen c
    have hd2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    linarith
  exact lemma_C_4_case2_totalSteps_whp_ennreal_gen_mult (K_mult := 56) ℱ hc hn hnm hhand hΔ
    hcase2 hl hcutoff hK 𝒢 h𝒢0 hF_meas hF_fail hℓ_meas hℓ_sub

end Vizing
