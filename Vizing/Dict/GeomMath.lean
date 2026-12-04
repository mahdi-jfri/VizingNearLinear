module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

/-!
# Geometric MGF and adaptive supermartingale tail bounds

This file proves the exponential concentration inequalities used to bound the background rehash
queue (`Bad_queue`) in Proposition 5.6:

1. `exp_neg_le_factorial_div_pow`: for `x > 0` and `m : ℕ`, `Real.exp (-x) ≤ m! / x^m`.
2. `geom_mgf_real_le`: for `0 ≤ t ≤ 1/2`, the `Geom(3/4)` MGF satisfies
   `Real.exp t + ∑' j, (Real.exp (t * (j + 2)) - Real.exp (t * (j + 1))) * (1/4)^(j + 1) ≤ Real.exp (2*t)`,
   via the quadratic factorization `(e^t - 1)(e^t - 3) ≤ 0`.
3. `lintegral_exp_of_geom_tail`: for any `ℕ`-valued random variable `T ≥ 1` with tail
   `μ {ω | j < T ω} ≤ (1/4)^j` (`j ≥ 1`), `∫⁻ ω, ENNReal.ofReal (Real.exp (t * T ω)) ∂μ ≤ ENNReal.ofReal (Real.exp (2 * t))`.
4. `adaptive_geom_tree_mgf_le` and `adaptive_geom_tree_tail_le`: inductive adaptive MGF
   supermartingale bound for a tree of `L` adaptive weighted `Geom(≥ 3/4)` steps with per-step
   weight `≤ M` and total weight `≤ W`, giving `Pr[TotalWork ≥ 4 * W] ≤ exp (-W / M)`.
-/

@[expose] public section

namespace Vizing.Dict

open MeasureTheory

/-! ### 1. Exponential vs polynomial tail bound -/

/-- For every `x > 0` and `m : ℕ`, `exp (-x) ≤ m! / x^m`. -/
theorem exp_neg_le_factorial_div_pow {x : ℝ} (hx : 0 < x) (m : ℕ) :
    Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
  have h1 : x ^ m / (m.factorial : ℝ) ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx.le (m + 1)
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hterm : x ^ m / (m.factorial : ℝ) ≤
        ∑ i ∈ Finset.range (m + 1), x ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i => x ^ i / (i.factorial : ℝ))
        (fun i _ => by positivity) hmem
    exact hterm.trans hsum
  rw [Real.exp_neg, le_div_iff₀ (pow_pos hx m)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [inv_mul_le_iff₀ hexp_pos]
  rw [div_le_iff₀ hfac_pos] at h1
  linarith

/-! ### 2. `Geom(3/4)` MGF bound via `(e^t - 1)(e^t - 3) ≤ 0` -/

/-- Elementary algebraic bound: for `0 ≤ t ≤ 1/2`, `e^t < 3` and `(3/4) * e^t / (1 - e^t / 4) ≤ e^(2*t)`. -/
theorem geom_mgf_ratio_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t < 3 ∧ (3 / 4 : ℝ) * Real.exp t / (1 - Real.exp t / 4) ≤ Real.exp (2 * t) := by
  have het_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have het_lt3 : Real.exp t < 3 := by
    calc Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr (by linarith)
      _ < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  refine ⟨het_lt3, ?_⟩
  have hden : 0 < 1 - Real.exp t / 4 := by linarith
  rw [div_le_iff₀ hden, show 2 * t = t + t by ring, Real.exp_add]
  have hquad : (Real.exp t - 1) * (Real.exp t - 3) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
  have hpos : 0 < Real.exp t := Real.exp_pos t
  nlinarith

/-- Telescoping tail-sum formula for `Geom(3/4)` MGF: for `0 ≤ t ≤ 1/2`,
`e^t + ∑' j, (e^(t*(j+2)) - e^(t*(j+1))) * (1/4)^(j+1) = (3/4) * e^t / (1 - e^t / 4) ≤ e^(2*t)`. -/
theorem geom_tail_tsum_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.exp t +
      ∑' j : ℕ, (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (1 / 4 : ℝ) ^ (j + 1) ≤ Real.exp (2 * t) := by
  obtain ⟨het_lt3, hratio⟩ := geom_mgf_ratio_le ht0 ht1
  set r : ℝ := Real.exp t / 4
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by simp only [r]; linarith
  have hgeom : HasSum (fun j : ℕ => r ^ j) (1 - r)⁻¹ := hasSum_geometric_of_lt_one hr0 hr1
  have hterm : ∀ j : ℕ,
      (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) * (1 / 4 : ℝ) ^ (j + 1) =
      ((Real.exp t - 1) * r) * r ^ j := by
    intro j
    have he2 : Real.exp (t * ((j + 2 : ℕ) : ℝ)) = Real.exp t * Real.exp t * (Real.exp t) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
      congr 1; push_cast; ring
    have he1 : Real.exp (t * ((j + 1 : ℕ) : ℝ)) = Real.exp t * (Real.exp t) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; push_cast; ring
    rw [he2, he1]
    simp only [r, div_pow, pow_succ]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, hgeom.tsum_eq]
  have h1mr : 1 - r ≠ 0 := by linarith
  have heq : Real.exp t + (Real.exp t - 1) * r * (1 - r)⁻¹ =
      (3 / 4 : ℝ) * Real.exp t / (1 - Real.exp t / 4) := by
    change Real.exp t + (Real.exp t - 1) * r * (1 - r)⁻¹ = (3 / 4 : ℝ) * Real.exp t / (1 - r)
    field_simp [h1mr]
    simp only [r]; ring
  rw [heq]
  exact hratio

/-- Summation-by-parts identity for `exp(t * T)` when `T ≥ 1` (`ℕ`):
`exp(t * T) = exp(t) + ∑' j, (exp(t*(j+2)) - exp(t*(j+1))) * 1[j + 1 < T]`. -/
private theorem ofReal_exp_mul_nat_eq_tsum {t : ℝ} (ht0 : 0 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    ENNReal.ofReal (Real.exp (t * (n : ℝ))) =
    ENNReal.ofReal (Real.exp t) +
      ∑' j : ℕ, ENNReal.ofReal
        (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (if j + 1 < n then (1 : ENNReal) else 0) := by
  -- Only indices `j < n - 1` contribute to the `tsum`.
  have hfin : ∑' j : ℕ, ENNReal.ofReal
        (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (if j + 1 < n then (1 : ENNReal) else 0) =
      ∑ j ∈ Finset.range (n - 1), ENNReal.ofReal
        (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) := by
    rw [tsum_eq_sum (s := Finset.range (n - 1))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j + 1 < n := by have := Finset.mem_range.mp hj; omega
      simp [hlt]
    · intro j hj
      have hge : ¬ j + 1 < n := by
        simp only [Finset.mem_range] at hj; omega
      simp [hge]
  rw [hfin]
  have hnonneg : ∀ j : ℕ,
      0 ≤ Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ)) := by
    intro j
    have : t * ((j + 1 : ℕ) : ℝ) ≤ t * ((j + 2 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ ht0; push_cast; linarith
    linarith [Real.exp_le_exp.mpr this]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hnonneg j),
    ← ENNReal.ofReal_add (Real.exp_pos _).le (Finset.sum_nonneg fun j _ => hnonneg j)]
  congr 1
  -- Telescope `exp t + ∑_{j < n - 1} (exp(t*(j+2)) - exp(t*(j+1))) = exp(t * n)`.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  simp only [Nat.add_sub_cancel_left]
  clear hn hfin
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc (Real.exp t), ← ih]
    have h1 : 1 + (k + 1) = k + 2 := by omega
    have h2 : 1 + k = k + 1 := by omega
    rw [h1, h2]; ring

/-- **MGF bound for any `Geom(≥ 3/4)`-dominated random variable** under a probability measure `μ`:
if `T : Ω → ℕ` satisfies `∀ j ≥ 1, μ {ω | j < T ω} ≤ (1/4)^j`, then for `0 ≤ t ≤ 1/2`,
`∫⁻ ω, ENNReal.ofReal (exp (t * T ω)) ∂μ ≤ ENNReal.ofReal (exp (2 * t))`. -/
theorem lintegral_exp_of_geom_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {T : Ω → ℕ} (hT_meas : Measurable T)
    (hT_tail : ∀ j : ℕ, 1 ≤ j → μ {ω | j < T ω} ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * (T ω : ℝ))) ∂μ ≤ ENNReal.ofReal (Real.exp (2 * t)) := by
  let T' : Ω → ℕ := fun ω => max 1 (T ω)
  have hT'_pos : ∀ ω, 1 ≤ T' ω := fun ω => le_max_left 1 (T ω)
  have hT_le_T' : ∀ ω, T ω ≤ T' ω := fun ω => le_max_right 1 (T ω)
  have hT'_set : ∀ j : ℕ, 1 ≤ j → {ω | j < T' ω} = {ω | j < T ω} := fun j hj => by
    ext ω; simp only [Set.mem_ofPred_eq, T', lt_max_iff]; omega
  refine le_trans (lintegral_mono (g := fun ω => ENNReal.ofReal (Real.exp (t * (T' ω : ℝ))))
    fun ω => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hT_le_T' ω) ht0))) ?_
  have hpoint : ∀ ω, ENNReal.ofReal (Real.exp (t * (T' ω : ℝ))) =
      ENNReal.ofReal (Real.exp t) +
      ∑' j : ℕ, ENNReal.ofReal
        (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        Set.indicator {ω | j + 1 < T' ω} (fun _ => (1 : ENNReal)) ω := by
    intro ω
    rw [ofReal_exp_mul_nat_eq_tsum ht0 (hT'_pos ω)]
    congr 1; congr 1; ext j
    by_cases h : j + 1 < T' ω <;> simp [Set.indicator, h]
  simp_rw [hpoint]
  have hmeas_set : ∀ j : ℕ, MeasurableSet {ω | j + 1 < T' ω} := fun j => by
    rw [hT'_set (j + 1) (by omega)]
    exact measurableSet_lt measurable_const hT_meas
  have hmeas_term : ∀ j : ℕ, Measurable fun ω =>
      ENNReal.ofReal (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        Set.indicator {ω | j + 1 < T' ω} (fun _ => (1 : ENNReal)) ω := fun j =>
    measurable_const.mul (measurable_const.indicator (hmeas_set j))
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_tsum (fun j => (hmeas_term j).aemeasurable)]
  have hterm_le : ∀ j : ℕ,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        Set.indicator {ω | j + 1 < T' ω} (fun _ => (1 : ENNReal)) ω ∂μ ≤
      ENNReal.ofReal ((Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (1 / 4 : ℝ) ^ (j + 1)) := by
    intro j
    rw [lintegral_const_mul _ (measurable_const.indicator (hmeas_set j)),
      lintegral_indicator (hmeas_set j), lintegral_const, one_mul, Measure.restrict_apply_univ,
      hT'_set (j + 1) (by omega)]
    have hdiff_nn : 0 ≤ Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ)) := by
      have : t * ((j + 1 : ℕ) : ℝ) ≤ t * ((j + 2 : ℕ) : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ ht0; push_cast; linarith
      linarith [Real.exp_le_exp.mpr this]
    rw [ENNReal.ofReal_mul hdiff_nn]
    exact mul_le_mul_right (hT_tail (j + 1) (by omega)) _
  have htsum_le := ENNReal.tsum_le_tsum hterm_le
  obtain ⟨het_lt3, _⟩ := geom_mgf_ratio_le ht0 ht1
  have hsummable : Summable fun j : ℕ =>
      (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (1 / 4 : ℝ) ^ (j + 1) := by
    have hgeom : Summable fun j : ℕ => (Real.exp t / 4) ^ j :=
      summable_geometric_of_lt_one (by positivity) (by linarith)
    refine (hgeom.mul_left ((Real.exp t - 1) * (Real.exp t / 4))).congr fun j => ?_
    have he2 : Real.exp (t * ((j + 2 : ℕ) : ℝ)) = Real.exp t * Real.exp t * (Real.exp t) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
    have he1 : Real.exp (t * ((j + 1 : ℕ) : ℝ)) = Real.exp t * (Real.exp t) ^ j := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [he2, he1, div_pow, pow_succ, one_div, inv_pow]; ring
  have hnonneg : ∀ j : ℕ,
      0 ≤ (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
        (1 / 4 : ℝ) ^ (j + 1) := fun j => by
    apply mul_nonneg _ (by positivity)
    have : t * ((j + 1 : ℕ) : ℝ) ≤ t * ((j + 2 : ℕ) : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ ht0; push_cast; linarith
    linarith [Real.exp_le_exp.mpr this]
  calc ENNReal.ofReal (Real.exp t) +
        ∑' j : ℕ, ∫⁻ ω, ENNReal.ofReal
          (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
          Set.indicator {ω | j + 1 < T' ω} (fun _ => (1 : ENNReal)) ω ∂μ
      ≤ ENNReal.ofReal (Real.exp t) +
        ∑' j : ℕ, ENNReal.ofReal
          ((Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
            (1 / 4 : ℝ) ^ (j + 1)) := add_le_add le_rfl htsum_le
    _ = ENNReal.ofReal (Real.exp t +
          ∑' j : ℕ, (Real.exp (t * ((j + 2 : ℕ) : ℝ)) - Real.exp (t * ((j + 1 : ℕ) : ℝ))) *
            (1 / 4 : ℝ) ^ (j + 1)) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg hsummable,
            ← ENNReal.ofReal_add (Real.exp_pos _).le (tsum_nonneg hnonneg)]
    _ ≤ ENNReal.ofReal (Real.exp (2 * t)) := ENNReal.ofReal_le_ofReal (geom_tail_tsum_le ht0 ht1)

/-! ### 3. Adaptive MGF supermartingale for sequential independent `Geom(≥ 3/4)` trials -/

/-- Weighted work of a discrete adaptive process of `L` steps: given past trial counts `hist`,
the next step has weight `w hist` and draws trial count `t 0`. -/
def adaptiveWork (w : List ℕ → ℕ) : (L : ℕ) → (Fin L → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, t => w [] * t 0 + adaptiveWork (fun h => w (t 0 :: h)) L (fun i => t i.succ)

/-- Total weight spent along trajectory `t` by the adaptive process `w`. -/
def adaptiveTotalWeight (w : List ℕ → ℕ) : (L : ℕ) → (Fin L → ℕ) → ℕ
  | 0, _ => 0
  | L + 1, t => w [] + adaptiveTotalWeight (fun h => w (t 0 :: h)) L (fun i => t i.succ)

/-- **Adaptive MGF supermartingale (inductive product-measure form)**:
if `μ : Fin L → Measure ℕ` are probability measures on `ℕ` each satisfying the `Geom(≥ 3/4)` tail
bound, and the adaptive weight function `w : List ℕ → ℕ` has per-step weight `≤ M` (`0 < M`) and
total weight `≤ W` along every trajectory, then for `lam = 1 / (2 * M)`:
`∫⁻ t, ENNReal.ofReal (exp (lam * adaptiveWork w L t)) ∂(Measure.pi μ) ≤ ENNReal.ofReal (exp (2 * lam * W))`. -/
theorem adaptive_geom_mgf_le {M : ℕ} (hM : 0 < M) :
    ∀ (L W : ℕ) (w : List ℕ → ℕ) (μ : Fin L → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)],
      (∀ i, ∀ j : ℕ, 1 ≤ j → μ i {n | j < n} ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j)) →
      (∀ h, w h ≤ M) →
      (∀ t : Fin L → ℕ, adaptiveTotalWeight w L t ≤ W) →
      ∫⁻ t, ENNReal.ofReal (Real.exp ((1 / (2 * (M : ℝ))) * (adaptiveWork w L t : ℝ)))
        ∂(Measure.pi μ) ≤
      ENNReal.ofReal (Real.exp (2 * (1 / (2 * (M : ℝ))) * (W : ℝ))) := by
  intro L
  induction L with
  | zero =>
    intro W w μ _ _ _ _
    simp only [adaptiveWork, Nat.cast_zero, mul_zero, Real.exp_zero, lintegral_const,
      measure_univ, mul_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  | succ L ih =>
    intro W w μ _ htail hw_le htot
    set lam : ℝ := 1 / (2 * (M : ℝ))
    have hlam_pos : 0 < lam := by positivity
    -- Split `Measure.pi μ` into `μ 0` and `Measure.pi (fun i : Fin L => μ i.succ)`.
    let μ' : Fin L → Measure ℕ := fun i => μ i.succ
    have hmp := measurePreserving_piFinSuccAbove μ 0
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℕ) 0
    have hsplit :
        ∫⁻ t, ENNReal.ofReal (Real.exp (lam * (adaptiveWork w (L + 1) t : ℝ))) ∂(Measure.pi μ) =
        ∫⁻ x, ∫⁻ rest,
          ENNReal.ofReal (Real.exp (lam * (w [] * x : ℝ))) *
          ENNReal.ofReal (Real.exp (lam * (adaptiveWork (fun h => w (x :: h)) L rest : ℝ)))
          ∂(Measure.pi μ') ∂(μ 0) := by
      have hcomp := hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding
        (fun t => ENNReal.ofReal (Real.exp (lam * (adaptiveWork w (L + 1) t : ℝ))))
      rw [← hcomp, lintegral_prod]
      · refine lintegral_congr fun x => lintegral_congr fun rest => ?_
        have h0 : (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℕ) 0).symm (x, rest) 0 = x := by simp
        have hs : (fun i : Fin L => (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (L + 1) => ℕ) 0).symm (x, rest) i.succ) = rest := by
          funext i; simp
        simp only [adaptiveWork, h0, hs, Nat.cast_add, Nat.cast_mul, mul_add, Real.exp_add]
        rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      · exact Measurable.aemeasurable (measurable_of_countable _)
    rw [hsplit]
    -- Apply IH to the inner integral for each fixed `x : ℕ` with remaining budget `W - w []`.
    have hw0_le_W : w [] ≤ W := by
      have := htot (fun _ => 0)
      simp only [adaptiveTotalWeight] at this; omega
    have hinner : ∀ x : ℕ,
        ∫⁻ rest,
          ENNReal.ofReal (Real.exp (lam * (w [] * x : ℝ))) *
          ENNReal.ofReal (Real.exp (lam * (adaptiveWork (fun h => w (x :: h)) L rest : ℝ)))
          ∂(Measure.pi μ') ≤
        ENNReal.ofReal (Real.exp (lam * (w [] * x : ℝ))) *
          ENNReal.ofReal (Real.exp (2 * lam * ((W - w [] : ℕ) : ℝ))) := by
      intro x
      rw [lintegral_const_mul _ (measurable_of_countable _)]
      have hih_x := ih (W - w []) (fun h => w (x :: h)) μ'
        (fun i => htail i.succ) (fun h => hw_le (x :: h)) (fun rest => by
          have htot_x := htot (Fin.cons x rest)
          simp only [adaptiveTotalWeight, Fin.cons_zero, Fin.cons_succ] at htot_x
          change w [] + adaptiveTotalWeight (fun h => w (x :: h)) L rest ≤ W at htot_x
          omega)
      gcongr
    have h1 :
        ∫⁻ x, ∫⁻ rest,
          ENNReal.ofReal (Real.exp (lam * (w [] * x : ℝ))) *
          ENNReal.ofReal (Real.exp (lam * (adaptiveWork (fun h => w (x :: h)) L rest : ℝ)))
          ∂(Measure.pi μ') ∂(μ 0) ≤
        (∫⁻ x, ENNReal.ofReal (Real.exp ((lam * (w [] : ℝ)) * (x : ℝ))) ∂(μ 0)) *
          ENNReal.ofReal (Real.exp (2 * lam * ((W - w [] : ℕ) : ℝ))) := by
      calc _ ≤ ∫⁻ x, ENNReal.ofReal (Real.exp (lam * (w [] * x : ℝ))) *
              ENNReal.ofReal (Real.exp (2 * lam * ((W - w [] : ℕ) : ℝ))) ∂(μ 0) :=
              lintegral_mono hinner
        _ = (∫⁻ x, ENNReal.ofReal (Real.exp ((lam * (w [] : ℝ)) * (x : ℝ))) ∂(μ 0)) *
              ENNReal.ofReal (Real.exp (2 * lam * ((W - w [] : ℕ) : ℝ))) := by
              rw [lintegral_mul_const _ (measurable_of_countable _)]
              congr 1; refine lintegral_congr fun x => by congr 2; ring
    -- Apply `lintegral_exp_of_geom_tail` to the outer integral with `t = lam * w [] ≤ 1/2`.
    have ht_le : lam * (w [] : ℝ) ≤ 1 / 2 := by
      have hwM : (w [] : ℝ) ≤ (M : ℝ) := by exact_mod_cast hw_le []
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
      simp only [lam]
      rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have houter :
        ∫⁻ x, ENNReal.ofReal (Real.exp ((lam * (w [] : ℝ)) * (x : ℝ))) ∂(μ 0) ≤
        ENNReal.ofReal (Real.exp (2 * (lam * (w [] : ℝ)))) :=
      lintegral_exp_of_geom_tail (μ 0) measurable_id (htail 0) (by positivity) ht_le
    calc _ ≤ ENNReal.ofReal (Real.exp (2 * (lam * (w [] : ℝ)))) *
            ENNReal.ofReal (Real.exp (2 * lam * ((W - w [] : ℕ) : ℝ))) :=
          h1.trans (by gcongr)
      _ = ENNReal.ofReal (Real.exp (2 * lam * (W : ℝ))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          rw [Nat.cast_sub hw0_le_W]; ring

/-- **Adaptive geometric tail bound (Markov corollary)**:
under the hypotheses of `adaptive_geom_mgf_le`,
`(Measure.pi μ) {t | 4 * W ≤ adaptiveWork w L t} ≤ ENNReal.ofReal (Real.exp (-(W : ℝ) / (M : ℝ)))`. -/
theorem adaptive_geom_tail_le {M L W : ℕ} (hM : 0 < M)
    (w : List ℕ → ℕ) (μ : Fin L → Measure ℕ) [∀ i, IsProbabilityMeasure (μ i)]
    (htail : ∀ i, ∀ j : ℕ, 1 ≤ j → μ i {n | j < n} ≤ ENNReal.ofReal ((1 / 4 : ℝ) ^ j))
    (hw_le : ∀ h, w h ≤ M)
    (htot : ∀ t : Fin L → ℕ, adaptiveTotalWeight w L t ≤ W) :
    Measure.pi μ {t | 4 * W ≤ adaptiveWork w L t} ≤
      ENNReal.ofReal (Real.exp (-(W : ℝ) / (M : ℝ))) := by
  set lam : ℝ := 1 / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmgf := adaptive_geom_mgf_le hM L W w μ htail hw_le htot
  have hmarkov :
      ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) *
        Measure.pi μ {t | 4 * W ≤ adaptiveWork w L t} ≤
      ∫⁻ t, ENNReal.ofReal (Real.exp (lam * (adaptiveWork w L t : ℝ))) ∂(Measure.pi μ) := by
    have hsub : {t : Fin L → ℕ | 4 * W ≤ adaptiveWork w L t} ⊆
        {t | ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) ≤
          ENNReal.ofReal (Real.exp (lam * (adaptiveWork w L t : ℝ)))} := by
      intro t ht
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have ht_r : (4 * (W : ℝ)) ≤ (adaptiveWork w L t : ℝ) := by exact_mod_cast ht
      have hlam_nn : 0 ≤ lam := by positivity
      nlinarith
    calc ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) *
            Measure.pi μ {t | 4 * W ≤ adaptiveWork w L t}
        ≤ ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) *
            Measure.pi μ {t | ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) ≤
              ENNReal.ofReal (Real.exp (lam * (adaptiveWork w L t : ℝ)))} := by gcongr
      _ ≤ ∫⁻ t, ENNReal.ofReal (Real.exp (lam * (adaptiveWork w L t : ℝ))) ∂(Measure.pi μ) :=
          mul_meas_ge_le_lintegral (measurable_of_countable _) _
  have hcomb := hmarkov.trans hmgf
  have hne0 : ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  have hnetop : ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc Measure.pi μ {t | 4 * W ≤ adaptiveWork w L t}
      = (ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))))⁻¹ *
          (ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))) *
            Measure.pi μ {t | 4 * W ≤ adaptiveWork w L t}) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hne0 hnetop, one_mul]
    _ ≤ (ENNReal.ofReal (Real.exp (4 * lam * (W : ℝ))))⁻¹ *
          ENNReal.ofReal (Real.exp (2 * lam * (W : ℝ))) := by gcongr
    _ = ENNReal.ofReal (Real.exp (-(W : ℝ) / (M : ℝ))) := by
          rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2
          simp only [lam]; field_simp; ring

end Vizing.Dict
