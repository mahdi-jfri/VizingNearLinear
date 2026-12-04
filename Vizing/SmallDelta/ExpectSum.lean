module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Interval
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Equation `eq:Delta-expect` and Case 2 arithmetic for Appendix C (Lemma C.4)

This file formalizes the harmonic-log expectation estimate (`eq:Delta-expect`) and the Case 2
tail-exponent arithmetic of Lemma C.4 in Appendix C (`small-delta.tex`) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear
Time* (arXiv:2410.05240v3), together with basic bridges between `Real.log` and `Nat.log 2`.

## Choice of logarithm

We use natural logarithms (`Real.log`) for the factorial bound `k! ≥ (k / e)^k`, the harmonic-log
sum `∑_{i=1}^λ 4 log (n / i)`, and the exponential tail bounds, because they match `Real.exp` and
Stirling's `e`. We also provide conversion lemmas to `Nat.log 2` for the target statements in
`Vizing/Statement/Main.lean`.

## Main results

* **Log bridges**: `Vizing.log_two_mul_nat_log_le_real_log`,
  `Vizing.real_log_le_log_two_mul_nat_log_succ`, `Vizing.real_log_le_nat_log_succ`,
  `Vizing.nat_log_div_add_one_le_three_mul_real_log`.
* **Equation `eq:Delta-expect`**: `Vizing.pow_le_exp_mul_factorial`,
  `Vizing.sum_log_div_Icc_le`, `Vizing.sum_log_div_fin_le`, `Vizing.sum_alpha_le_explicit`,
  `Vizing.sum_alpha_le_const_mul`, `Vizing.sum_alpha_le_quarter` (and corollaries for `c ≥ 10` or
  `Δ ≥ 676`), `Vizing.lambda_bound_le_half_n`, `Vizing.alpha_ge_one_of_two_mul_le`.
* **Lemma C.4, Case 2 tail exponent**: `Vizing.log_cube_le_four_mul`,
  `Vizing.log_le_two_mul_sqrt_div_log`, `Vizing.case2_exponent_ge`,
  `Vizing.exp_neg_case2_le_inv_pow`, `Vizing.case2_lambda_gt_one`.

(Equation `eq:Delta-expect` in `small-delta.tex` writes `∑ α_i = o(m / Δ^c)`, which requires `Δ^c`
large; choosing the free exponent `c ≥ 10` in Proposition C.3 gives `676 ≤ Δ^c` and hence
`∑ α_i ≤ m / (4 Δ^c)` for all `Δ ≥ 2`, while `sum_alpha_le_const_mul` holds for all `c ≥ 1, Δ ≥ 2`.)

Departure from the paper: `small-delta.tex:83` assumes `m ≥ n` in `eq:Delta-expect`, whereas
Corollary C.1 assumes no isolated vertices (`n ≤ 2 m`, which is weaker than `m ≥ n` and still
suffices). See `corrections/paper.md`, "Corollary C.1, isolated vertices".
-/

public section

open Real Set Finset
open scoped BigOperators

namespace Vizing

section LogBridges

/-- Lower bridge from `Nat.log 2` to `Real.log`: `(log 2) · ⌊log₂ k⌋ ≤ log k` for `k ≥ 1`. -/
theorem log_two_mul_nat_log_le_real_log {k : ℕ} (hk : 1 ≤ k) :
    Real.log 2 * (Nat.log 2 k : ℝ) ≤ Real.log (k : ℝ) := by
  have hpow : (2 : ℕ) ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have hpowR : ((2 : ℝ) ^ Nat.log 2 k) ≤ (k : ℝ) := by exact_mod_cast hpow
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 k := by positivity
  have hlog := Real.log_le_log hpos hpowR
  rw [Real.log_pow, mul_comm] at hlog
  exact hlog

/-- Upper bridge from `Real.log` to `Nat.log 2`: `log k ≤ (log 2) · (⌊log₂ k⌋ + 1)` for `k ≥ 1`. -/
theorem real_log_le_log_two_mul_nat_log_succ {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ Real.log 2 * ((Nat.log 2 k : ℝ) + 1) := by
  have hlt : k < 2 ^ (Nat.log 2 k + 1) := Nat.lt_pow_succ_log_self (by omega) k
  have hltR : (k : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 k + 1) := by exact_mod_cast hlt.le
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlog := Real.log_le_log hkpos hltR
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, mul_comm] at hlog
  exact hlog

/-- Simplified upper bridge `Real.log k ≤ Nat.log 2 k + 1` for `k ≥ 1`. -/
theorem real_log_le_nat_log_succ {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by
  have h1 := real_log_le_log_two_mul_nat_log_succ hk
  have h2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hnn : (0 : ℝ) ≤ (Nat.log 2 k : ℝ) + 1 := by positivity
  nlinarith

/-- Comparison between base-2 log plus 1 and natural log: `log₂ x + 1 ≤ 3 · log x` for `x ≥ 2`. -/
theorem nat_log_div_add_one_le_three_mul_real_log {x : ℝ} (hx : 2 ≤ x) :
    Real.log x / Real.log 2 + 1 ≤ 3 * Real.log x := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h1 : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
  have h2 : 2 * Real.log x / Real.log 2 ≤ 3 * Real.log x := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith
  have h3 : Real.log x / Real.log 2 + 1 ≤ 2 * Real.log x / Real.log 2 := by
    have : 2 * Real.log x / Real.log 2 = Real.log x / Real.log 2 + Real.log x / Real.log 2 := by ring
    linarith
  exact le_trans h3 h2

end LogBridges

section EqDeltaExpect

/-- Stirling-type lower bound `k ^ k ≤ exp k · k!` for all `k : ℕ`
(the paper's `x! ≥ (x / e)^x` in `small-delta.tex`, proof of `eq:Delta-expect`). -/
theorem pow_le_exp_mul_factorial (k : ℕ) :
    (k : ℝ) ^ k ≤ Real.exp (k : ℝ) * (k.factorial : ℝ) := by
  have hsum : ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) ≤ Real.exp (k : ℝ) :=
    Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  exact (div_le_iff₀ hfac_pos).mp (le_trans hterm hsum)

private lemma prod_Icc_cast_eq_factorial (l : ℕ) :
    ∏ i ∈ Finset.Icc 1 l, (i : ℝ) = (l.factorial : ℝ) := by
  induction l with
  | zero => simp
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hIcc, Finset.prod_insert hnotmem, ih, Nat.factorial_succ, Nat.cast_mul]

/-- Harmonic-log sum bound: for `n > 0` and `l ≥ 1`,
`∑_{i=1}^l log (n / i) ≤ l · log (e · n / l)` (`small-delta.tex`, proof of `eq:Delta-expect`). -/
theorem sum_log_div_Icc_le {n : ℝ} (hn : 0 < n) {l : ℕ} (hl : 1 ≤ l) :
    ∑ i ∈ Finset.Icc 1 l, Real.log (n / (i : ℝ)) ≤
      (l : ℝ) * Real.log (Real.exp 1 * n / (l : ℝ)) := by
  have hlpos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (l.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have hprod_log : ∑ i ∈ Finset.Icc 1 l, Real.log (n / (i : ℝ)) =
      Real.log (∏ i ∈ Finset.Icc 1 l, (n / (i : ℝ))) := by
    rw [Real.log_prod]
    intro i hi
    have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hi).1
    exact div_ne_zero hn.ne' hi_pos.ne'
  rw [hprod_log, Finset.prod_div_distrib, Finset.prod_const, Nat.card_Icc,
    show l + 1 - 1 = l by omega, prod_Icc_cast_eq_factorial]
  have hquot : n ^ l / (l.factorial : ℝ) ≤ (Real.exp 1 * n / (l : ℝ)) ^ l := by
    have hstirl := pow_le_exp_mul_factorial l
    have hexp : Real.exp (l : ℝ) = (Real.exp 1) ^ l := by
      rw [← Real.exp_nat_mul, mul_one]
    rw [hexp] at hstirl
    rw [div_pow, mul_pow, div_le_div_iff₀ hfac_pos (pow_pos hlpos l)]
    have hn_nn : (0 : ℝ) ≤ n ^ l := by positivity
    calc n ^ l * (l : ℝ) ^ l
        ≤ n ^ l * ((Real.exp 1) ^ l * (l.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hstirl hn_nn
      _ = (Real.exp 1) ^ l * n ^ l * (l.factorial : ℝ) := by ring
  have hlog_le := Real.log_le_log (div_pos (pow_pos hn l) hfac_pos) hquot
  rwa [Real.log_pow] at hlog_le

/-- Reindexing the harmonic-log sum from `Fin l` (chronological step `j` with `l - j` remaining
uncolored edges) to `Finset.Icc 1 l`. -/
theorem sum_log_div_fin_eq_Icc (n : ℝ) (l : ℕ) :
    ∑ j : Fin l, Real.log (n / ((l - j.val : ℕ) : ℝ)) =
      ∑ i ∈ Finset.Icc 1 l, Real.log (n / (i : ℝ)) := by
  refine Finset.sum_bij (fun (j : Fin l) _ => l - j.val) ?_ ?_ ?_ ?_
  · intro j _
    rw [Finset.mem_Icc]
    omega
  · intro j₁ _ j₂ _ heq
    exact Fin.ext (by omega)
  · intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨⟨l - i, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
  · intro j _
    rfl

/-- Chronological `Fin l` form of the harmonic-log sum bound:
`∑_{j : Fin l} log (n / (l - j)) ≤ l · log (e · n / l)`. -/
theorem sum_log_div_fin_le {n : ℝ} (hn : 0 < n) {l : ℕ} (hl : 1 ≤ l) :
    ∑ j : Fin l, Real.log (n / ((l - j.val : ℕ) : ℝ)) ≤
      (l : ℝ) * Real.log (Real.exp 1 * n / (l : ℝ)) := by
  rw [sum_log_div_fin_eq_Icc]
  exact sum_log_div_Icc_le hn hl

/-- The function `x ↦ x · log (e · n / x)` is monotone on `(0, n]`. -/
theorem mul_log_exp_mul_div_mono {n : ℝ} (hn : 0 < n) :
    MonotoneOn (fun x : ℝ => x * Real.log (Real.exp 1 * n / x)) (Set.Ioc 0 n) := by
  let g : ℝ → ℝ := fun x => x * (1 + Real.log n - Real.log x)
  have heq : Set.EqOn (fun x : ℝ => x * Real.log (Real.exp 1 * n / x)) g (Set.Ioc 0 n) := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    dsimp only [g]
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hn).ne' hx_pos.ne',
      Real.log_mul (Real.exp_pos 1).ne' hn.ne', Real.log_exp]
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) n, HasDerivAt g (Real.log n - Real.log x) x := by
    intro x hx
    have hx_pos : 0 < x := hx.1
    have h1 : HasDerivAt (fun t : ℝ => 1 + Real.log n - Real.log t) (0 - x⁻¹) x :=
      (hasDerivAt_const x (1 + Real.log n)).sub (Real.hasDerivAt_log hx_pos.ne')
    have h2 : HasDerivAt (fun t : ℝ => t * (1 + Real.log n - Real.log t))
        (1 * (1 + Real.log n - Real.log x) + x * (0 - x⁻¹)) x :=
      (hasDerivAt_id x).mul h1
    convert h2 using 1
    field_simp [hx_pos.ne']
    ring
  have hg_mono : MonotoneOn g (Set.Ioc 0 n) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 n) ?_ ?_ ?_
    · intro x hx
      have hx_pos : 0 < x := hx.1
      have hcont : ContinuousAt g x :=
        continuousAt_id.mul ((continuousAt_const.sub (Real.continuousAt_log hx_pos.ne')))
      exact hcont.continuousWithinAt
    · rw [interior_Ioc]
      intro x hx
      exact (hderiv x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ioc]
      intro x hx
      rw [(hderiv x hx).deriv]
      exact sub_nonneg.mpr (Real.log_le_log hx.1 hx.2.le)
  intro x hx y hy hxy
  rw [heq hx, heq hy]
  exact hg_mono hx hy hxy

/-- Explicit uniform constant `M(c, C_λ)` for `∑ α_i ≤ M(c, C_λ) · (m / Δ^c)` valid for all
`Δ ≥ 2`, `c ≥ 1`, `C_λ ≥ 1`, and `n ≤ 2 m`. -/
@[expose] noncomputable def appcExpectConst (c : ℕ) (C_lam : ℝ) : ℝ :=
  4 * C_lam * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log 2) / (2 : ℝ) ^ c

theorem appcExpectConst_pos {c : ℕ} {C_lam : ℝ} (hC : 0 < C_lam) :
    0 < appcExpectConst c C_lam := by
  unfold appcExpectConst
  have h1 : 0 < Real.log (2 * Real.exp 1) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have h2 : 0 ≤ 2 * (c : ℝ) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
    positivity
  positivity

private lemma antitoneOn_log_div_pow {c : ℕ} (hc : 1 ≤ c) :
    AntitoneOn (fun x : ℝ => (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log x) / x ^ c)
      (Set.Ici 2) := by
  let f : ℝ → ℝ := fun x => (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log x) / x ^ c
  have hderiv : ∀ x ∈ Set.Ioi (2 : ℝ),
      HasDerivAt f
        ((2 * (c : ℝ) / x * x ^ c -
          (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log x) *
            ((c : ℝ) * x ^ (c - 1))) / (x ^ c) ^ 2) x := by
    intro x hx
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    have hnum : HasDerivAt (fun t : ℝ => Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log t)
        (2 * (c : ℝ) / x) x := by
      have hlog := (Real.hasDerivAt_log hx_pos.ne').const_mul (2 * (c : ℝ))
      convert (hasDerivAt_const x (Real.log (2 * Real.exp 1))).add hlog using 1
      ring
    have hden : HasDerivAt (fun t : ℝ => t ^ c) ((c : ℝ) * x ^ (c - 1)) x :=
      hasDerivAt_pow c x
    exact hnum.div hden (pow_ne_zero c hx_pos.ne')
  refine antitoneOn_of_deriv_nonpos (convex_Ici 2) ?_ ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) hx
    have hcont : ContinuousAt f x :=
      (continuousAt_const.add (continuousAt_const.mul (Real.continuousAt_log hx_pos.ne'))).div
        (continuousAt_id.pow c) (pow_ne_zero c hx_pos.ne')
    exact hcont.continuousWithinAt
  · rw [interior_Ici]
    intro x hx
    exact (hderiv x hx).differentiableAt.differentiableWithinAt
  · rw [interior_Ici]
    intro x hx
    rw [(hderiv x hx).deriv]
    have hx_pos : 0 < x := lt_trans (by norm_num) hx
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg _)
    have hpow : x ^ c = x * x ^ (c - 1) := by
      cases c with
      | zero => omega
      | succ k => simp [pow_succ, mul_comm]
    have hfact : 2 * (c : ℝ) / x * x ^ c -
        (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log x) * ((c : ℝ) * x ^ (c - 1)) =
        (c : ℝ) * x ^ (c - 1) * (2 - Real.log (2 * Real.exp 1) - 2 * (c : ℝ) * Real.log x) := by
      rw [hpow]
      field_simp [hx_pos.ne']
      ring
    rw [hfact]
    have hlog2e : Real.log (2 * Real.exp 1) = Real.log 2 + 1 := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx.le
    have hcR : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    have hneg : 2 - Real.log (2 * Real.exp 1) - 2 * (c : ℝ) * Real.log x ≤ 0 := by
      rw [hlog2e]
      nlinarith
    have hpre : 0 ≤ (c : ℝ) * x ^ (c - 1) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hpre hneg

/-- **Equation `eq:Delta-expect` (explicit form for all `Δ ≥ 2`, `c ≥ 1`, `C_λ ≥ 1`, `n ≤ 2m`).**

Under the no-isolated-vertex bound `n ≤ 2m`, if `l ≤ Λ := C_λ · m / Δ^{2c} ≤ n`, then
`∑_{j : Fin l} 4 log (n / (l - j)) ≤ (4 C_λ (log (2e) + 2c log Δ) / Δ^c) · (m / Δ^c)`. -/
theorem sum_alpha_le_explicit {n m Δ c l : ℕ} {C_lam : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ)) :
    ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      (4 * C_lam * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) / (Δ : ℝ) ^ c) *
        ((m : ℝ) / (Δ : ℝ) ^ c) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 1 ≤ m := by omega
    exact Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2e_pos : 0 < Real.log (2 * Real.exp 1) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  set Λ : ℝ := C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c)
  have hΛ_pos : 0 < Λ := by positivity
  have hl_posR : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl_pos
  have h1 : ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      4 * ((l : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (l : ℝ))) := by
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_log_div_fin_le hn_pos hl_pos) (by norm_num)
  have h2 : (l : ℝ) * Real.log (Real.exp 1 * (n : ℝ) / (l : ℝ)) ≤
      Λ * Real.log (Real.exp 1 * (n : ℝ) / Λ) :=
    mul_log_exp_mul_div_mono hn_pos ⟨hl_posR, le_trans hl_le hLam_le_n⟩ ⟨hΛ_pos, hLam_le_n⟩ hl_le
  have hquot : Real.exp 1 * (n : ℝ) / Λ ≤ 2 * Real.exp 1 * (Δ : ℝ) ^ (2 * c) := by
    have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    have hCpos : 0 < C_lam := lt_of_lt_of_le zero_lt_one hC
    have heq : Real.exp 1 * (n : ℝ) / Λ =
        (Real.exp 1 * (n : ℝ) * (Δ : ℝ) ^ (2 * c)) / (C_lam * (m : ℝ)) := by
      dsimp only [Λ]; field_simp [hm_pos.ne', hCpos.ne', (pow_pos hΔ_pos (2 * c)).ne']
    rw [heq, div_le_iff₀ (mul_pos hCpos hm_pos)]
    have hpow_nn : 0 ≤ (Δ : ℝ) ^ (2 * c) := by positivity
    have hexp_nn : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 * (n : ℝ) * (Δ : ℝ) ^ (2 * c)
        ≤ Real.exp 1 * (2 * (m : ℝ)) * (Δ : ℝ) ^ (2 * c) := by gcongr
      _ = 2 * Real.exp 1 * (Δ : ℝ) ^ (2 * c) * (1 * (m : ℝ)) := by ring
      _ ≤ 2 * Real.exp 1 * (Δ : ℝ) ^ (2 * c) * (C_lam * (m : ℝ)) := by gcongr
  have hlog_quot : Real.log (Real.exp 1 * (n : ℝ) / Λ) ≤
      Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ) := by
    have hle := Real.log_le_log (div_pos (mul_pos (Real.exp_pos 1) hn_pos) hΛ_pos) hquot
    rw [Real.log_mul (by positivity) (pow_pos hΔ_pos (2 * c)).ne', Real.log_pow, Nat.cast_mul,
      Nat.cast_ofNat] at hle
    exact hle
  have h3 : 4 * (Λ * Real.log (Real.exp 1 * (n : ℝ) / Λ)) ≤
      (4 * C_lam * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) / (Δ : ℝ) ^ c) *
        ((m : ℝ) / (Δ : ℝ) ^ c) := by
    have hmul : 4 * (Λ * Real.log (Real.exp 1 * (n : ℝ) / Λ)) ≤
        4 * (Λ * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog_quot hΛ_pos.le) (by norm_num)
    refine le_trans hmul (le_of_eq ?_)
    have hpow2 : (Δ : ℝ) ^ (2 * c) = (Δ : ℝ) ^ c * (Δ : ℝ) ^ c := by
      rw [two_mul, pow_add]
    dsimp only [Λ]
    rw [hpow2]
    field_simp [(pow_pos hΔ_pos c).ne']
  exact le_trans h1 (le_trans (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3)

/-- **Equation `eq:Delta-expect` (uniform constant form valid for all `Δ ≥ 2`, `c ≥ 1`, `C_λ ≥ 1`).**

For all `Δ ≥ 2`, `c ≥ 1`, `C_λ ≥ 1`, `n ≤ 2m`, and `l ≤ C_λ m / Δ^{2c} ≤ n`,
`∑_{j : Fin l} 4 log (n / (l - j)) ≤ appcExpectConst c C_λ · (m / Δ^c)`. -/
theorem sum_alpha_le_const_mul {n m Δ c l : ℕ} {C_lam : ℝ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ)) :
    ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      appcExpectConst c C_lam * ((m : ℝ) / (Δ : ℝ) ^ c) := by
  have hexp := sum_alpha_le_explicit hn hnm hΔ hc hC hl_le hLam_le_n
  have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  have hanti := antitoneOn_log_div_pow hc (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hΔR) hΔR
  have hcoeff : 4 * C_lam * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) /
      (Δ : ℝ) ^ c ≤ appcExpectConst c C_lam := by
    unfold appcExpectConst
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hanti (by positivity)
  have hmΔ_nn : (0 : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ c := by positivity
  exact le_trans hexp (mul_le_mul_of_nonneg_right hcoeff hmΔ_nn)

/-- **Equation `eq:Delta-expect` (the paper's `≤ m / (4 Δ^c)` threshold).**

Whenever `676 ≤ Δ^c` (which holds for all `Δ ≥ 2` when `c ≥ 10`, or for all `c ≥ 1` when
`Δ ≥ 676`), with `C_λ = 1` and `n ≤ 2m`, we get the exact bound needed for `t = m / Δ^c`:
`∑_{j : Fin l} 4 log (n / (l - j)) ≤ m / (4 Δ^c)`.
(Choosing the free `poly(Δ)`-exponent `c ≥ 10` ensures `676 ≤ Δ^c` for all `Δ ≥ 2`, making the
`o(m / Δ^c)` estimate of `eq:Delta-expect` hold unconditionally.)

Departure from the paper: `small-delta.tex:83` assumes `m ≥ n` in `eq:Delta-expect`, whereas this
theorem requires only the no-isolated-vertex bound `n ≤ 2 m`. See `corrections/paper.md`,
"Corollary C.1, isolated vertices". -/
theorem sum_alpha_le_quarter {n m Δ c l : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hΔc : (676 : ℝ) ≤ (Δ : ℝ) ^ c)
    (hl_le : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ)) :
    ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      (m : ℝ) / (4 * (Δ : ℝ) ^ c) := by
  have hexp := sum_alpha_le_explicit (C_lam := 1) hn hnm hΔ hc le_rfl
    (by simpa using hl_le) (by simpa using hLam_le_n)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ c := pow_pos hΔ_pos c
  set y : ℝ := Real.sqrt ((Δ : ℝ) ^ c)
  set z : ℝ := Real.sqrt y
  have hy_ge : 26 ≤ y := by
    have : Real.sqrt 676 ≤ y := Real.sqrt_le_sqrt hΔc
    have h676 : Real.sqrt 676 = 26 := by
      rw [show (676 : ℝ) = 26 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hy_pos : 0 < y := by linarith
  have hz_pos : 0 < z := Real.sqrt_pos.mpr hy_pos
  have hz_sq : z ^ 2 = y := Real.sq_sqrt hy_pos.le
  have hy_sq : y ^ 2 = (Δ : ℝ) ^ c := Real.sq_sqrt hΔc_pos.le
  have hlog_z : Real.log z ≤ z - 1 := Real.log_le_sub_one_of_pos hz_pos
  have hlog_Δc : 2 * (c : ℝ) * Real.log (Δ : ℝ) = 8 * Real.log z := by
    have h1 : Real.log ((Δ : ℝ) ^ c) = (c : ℝ) * Real.log (Δ : ℝ) := Real.log_pow (Δ : ℝ) c
    have h2 : Real.log ((Δ : ℝ) ^ c) = 4 * Real.log z := by
      have : (Δ : ℝ) ^ c = z ^ 4 := by
        calc (Δ : ℝ) ^ c = y ^ 2 := hy_sq.symm
          _ = (z ^ 2) ^ 2 := by rw [hz_sq]
          _ = z ^ 4 := by ring
      rw [this, Real.log_pow]; ring
    linarith
  have hlog2e_le : Real.log (2 * Real.exp 1) ≤ 2 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos 1).ne', Real.log_exp]
    linarith [Real.log_two_lt_d9]
  have hnum_le : 16 * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) ≤
      (Δ : ℝ) ^ c := by
    have hstep1 : Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ) ≤ 8 * z := by
      rw [hlog_Δc]; linarith
    have hstep2 : 128 * z ≤ (Δ : ℝ) ^ c := by
      have h128_sq : (128 * z) ^ 2 ≤ ((Δ : ℝ) ^ c) ^ 2 := by
        have : (128 * z) ^ 2 = 16384 * y := by
          calc (128 * z) ^ 2 = 16384 * z ^ 2 := by ring
            _ = 16384 * y := by rw [hz_sq]
        have hpow4 : ((Δ : ℝ) ^ c) ^ 2 = y ^ 4 := by rw [← hy_sq]; ring
        rw [this, hpow4]
        have hy3 : 16384 ≤ y ^ 3 := by nlinarith
        nlinarith
      nlinarith [sq_nonneg ((Δ : ℝ) ^ c - 128 * z)]
    linarith
  have hcoeff : 4 * 1 * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) /
      (Δ : ℝ) ^ c ≤ 1 / 4 := by
    rw [div_le_div_iff₀ hΔc_pos (by norm_num)]
    linarith
  calc ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))
      ≤ (4 * 1 * (Real.log (2 * Real.exp 1) + 2 * (c : ℝ) * Real.log (Δ : ℝ)) / (Δ : ℝ) ^ c) *
          ((m : ℝ) / (Δ : ℝ) ^ c) := hexp
    _ ≤ (1 / 4) * ((m : ℝ) / (Δ : ℝ) ^ c) :=
        mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (m : ℝ) / (4 * (Δ : ℝ) ^ c) := by ring

/-- Corollary of `sum_alpha_le_quarter` for all `Δ ≥ 2` when `c ≥ 10` (note `2^10 = 1024 ≥ 676`). -/
theorem sum_alpha_le_quarter_of_c_ge_ten {n m Δ c l : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 10 ≤ c)
    (hl_le : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ)) :
    ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      (m : ℝ) / (4 * (Δ : ℝ) ^ c) := by
  refine sum_alpha_le_quarter hn hnm hΔ (by omega) ?_ hl_le hLam_le_n
  have h1 : (2 : ℝ) ^ 10 ≤ (2 : ℝ) ^ c := pow_le_pow_right₀ (by norm_num) hc
  have h2 : (2 : ℝ) ^ c ≤ (Δ : ℝ) ^ c :=
    pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hΔ) c
  norm_num at h1
  linarith

/-- Corollary of `sum_alpha_le_quarter` for all `c ≥ 1` when `Δ ≥ 676`. -/
theorem sum_alpha_le_quarter_of_delta_ge {n m Δ c l : ℕ}
    (hn : 1 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 676 ≤ Δ) (hc : 1 ≤ c)
    (hl_le : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ)) :
    ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤
      (m : ℝ) / (4 * (Δ : ℝ) ^ c) := by
  refine sum_alpha_le_quarter hn hnm (by omega) hc ?_ hl_le hLam_le_n
  have h1 : (Δ : ℝ) ≤ (Δ : ℝ) ^ c := le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ Δ)) (by omega)
  have h2 : (676 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
  linarith

/-- From the handshaking bound `2 m ≤ n Δ`, any `C_λ ≤ Δ^{2c - 1}` gives
`C_λ · m / Δ^{2c} ≤ n / 2` (so in particular `2 l ≤ n` whenever `l ≤ C_λ m / Δ^{2c}`). -/
theorem lambda_bound_le_half_n {n m Δ c : ℕ} {C_lam : ℝ}
    (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hC : C_lam ≤ (Δ : ℝ) ^ (2 * c - 1)) :
    C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / 2 := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpow : (Δ : ℝ) ^ (2 * c) = (Δ : ℝ) ^ (2 * c - 1) * (Δ : ℝ) := by
    rw [← pow_succ, show 2 * c - 1 + 1 = 2 * c by omega]
  have hhandR : 2 * (m : ℝ) ≤ (n : ℝ) * (Δ : ℝ) := by exact_mod_cast hhand
  rw [div_le_div_iff₀ (pow_pos hΔ_pos (2 * c)) (by norm_num)]
  rw [hpow]
  have h1 : C_lam * (m : ℝ) * 2 ≤ (Δ : ℝ) ^ (2 * c - 1) * (2 * (m : ℝ)) := by
    have : C_lam * (m : ℝ) * 2 = C_lam * (2 * (m : ℝ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hC (by positivity)
  have h2 : (Δ : ℝ) ^ (2 * c - 1) * (2 * (m : ℝ)) ≤ (Δ : ℝ) ^ (2 * c - 1) * ((n : ℝ) * (Δ : ℝ)) :=
    mul_le_mul_of_nonneg_left hhandR (by positivity)
  linarith

/-- When `1 ≤ i ≤ l` and `2 l ≤ n`, we have `log 2 ≤ log (n / i)` and `1 ≤ 4 log (n / i)`,
satisfying the `α_i ≥ 1` hypothesis of Proposition 10.3. -/
theorem alpha_ge_one_of_two_mul_le {n l i : ℕ} (hi1 : 1 ≤ i) (hil : i ≤ l) (h2l : 2 * l ≤ n) :
    Real.log 2 ≤ Real.log ((n : ℝ) / (i : ℝ)) ∧ 1 ≤ 4 * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]
    have : 2 * i ≤ n := by omega
    exact_mod_cast this
  have hlog : Real.log 2 ≤ Real.log ((n : ℝ) / (i : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le
  refine ⟨hlog, ?_⟩
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  linarith

end EqDeltaExpect

section Case2TailArith

/-- Elementary bound `(log x)³ ≤ 4 x` for all `x > 1`. -/
theorem log_cube_le_four_mul {x : ℝ} (hx : 1 < x) : (Real.log x) ^ 3 ≤ 4 * x := by
  have hu_pos : 0 < Real.log x := Real.log_pos hx
  set u : ℝ := Real.log x
  have hstep : u / 3 ≤ Real.exp (u / 3 - 1) := by
    have := Real.add_one_le_exp (u / 3 - 1)
    linarith
  have hcube : (u / 3) ^ 3 ≤ (Real.exp (u / 3 - 1)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hstep 3
  have hexp3 : (Real.exp (u / 3 - 1)) ^ 3 = x / (Real.exp 1) ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hx_eq : x = Real.exp u := (Real.exp_log (lt_trans zero_lt_one hx)).symm
    rw [hx_eq, ← Real.exp_sub]
    congr 1; ring
  have he_ge : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he3_ge : (8 : ℝ) ≤ (Real.exp 1) ^ 3 := by
    have : (2 : ℝ) ^ 3 ≤ (Real.exp 1) ^ 3 := pow_le_pow_left₀ (by norm_num) he_ge 3
    linarith
  have hx_div : x / (Real.exp 1) ^ 3 ≤ x / 8 :=
    div_le_div_of_nonneg_left (lt_trans zero_lt_one hx).le (by norm_num) he3_ge
  rw [hexp3] at hcube
  have hu3 : u ^ 3 / 27 ≤ x / 8 := by
    have : (u / 3) ^ 3 = u ^ 3 / 27 := by ring
    linarith
  linarith

/-- Consequence of `log_cube_le_four_mul`: `log x ≤ 2 √(x / log x)` for all `x > 1`. -/
theorem log_le_two_mul_sqrt_div_log {x : ℝ} (hx : 1 < x) :
    Real.log x ≤ 2 * Real.sqrt (x / Real.log x) := by
  have hu_pos : 0 < Real.log x := Real.log_pos hx
  have hcube := log_cube_le_four_mul hx
  have hsq : (Real.log x) ^ 2 ≤ 4 * (x / Real.log x) := by
    rw [mul_div_assoc', le_div_iff₀ hu_pos]
    have : (Real.log x) ^ 2 * Real.log x = (Real.log x) ^ 3 := by ring
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq hu_pos.le, Real.sqrt_mul (by norm_num),
    show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    at hsqrt
  exact hsqrt

/-- In Case 2 of Lemma C.4 (`Δ^{2c} ≤ n / log n`, `n ≤ 2m`, `n ≥ 2`), the concentration exponent
satisfies `(A / 32) · log n ≤ A · m / (8 · Δ^c · log n)` for every `A ≥ 0`. -/
theorem case2_exponent_ge {n m Δ c : ℕ} {A : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hA : 0 ≤ A)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    (A / 32) * Real.log (n : ℝ) ≤
      A * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
  have hΔc_le : (Δ : ℝ) ^ c ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have hsq : ((Δ : ℝ) ^ c) ^ 2 = (Δ : ℝ) ^ (2 * c) := by rw [← pow_mul, mul_comm]
    rw [← Real.sqrt_sq hΔc_pos.le, hsq]
    exact Real.sqrt_le_sqrt hcase2
  have hnmR : (n : ℝ) / 2 ≤ (m : ℝ) := by
    have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    linarith
  have hratio : Real.log (n : ℝ) / 4 ≤ (m : ℝ) / ((Δ : ℝ) ^ c * Real.log (n : ℝ)) := by
    have h1 : (n : ℝ) / (2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) ≤
        (m : ℝ) / ((Δ : ℝ) ^ c * Real.log (n : ℝ)) := by
      have hden_pos : 0 < (Δ : ℝ) ^ c * Real.log (n : ℝ) := mul_pos hΔc_pos hlog_pos
      have hsqrt_pos : 0 < Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) :=
        Real.sqrt_pos.mpr (div_pos (lt_trans zero_lt_one hn1) hlog_pos)
      calc (n : ℝ) / (2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ))
          = ((n : ℝ) / 2) / (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) := by ring
        _ ≤ (m : ℝ) / (Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_right hnmR (mul_pos hsqrt_pos hlog_pos).le
        _ ≤ (m : ℝ) / ((Δ : ℝ) ^ c * Real.log (n : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos
              (mul_le_mul_of_nonneg_right hΔc_le hlog_pos.le)
    have hsimp : (n : ℝ) / (2 * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) * Real.log (n : ℝ)) =
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) / 2 := by
      have hq_nn : 0 ≤ (n : ℝ) / Real.log (n : ℝ) := (div_pos (lt_trans zero_lt_one hn1) hlog_pos).le
      have hsq : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) *
          Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) = (n : ℝ) / Real.log (n : ℝ) :=
        Real.mul_self_sqrt hq_nn
      have hsqrt_ne : Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) ≠ 0 :=
        (Real.sqrt_pos.mpr (div_pos (lt_trans zero_lt_one hn1) hlog_pos)).ne'
      field_simp [hsqrt_ne, hlog_pos.ne']
      have := congrArg (· * Real.log (n : ℝ)) hsq
      field_simp [hlog_pos.ne'] at this
      linarith
    rw [hsimp] at h1
    have h2 := log_le_two_mul_sqrt_div_log hn1
    linarith
  calc (A / 32) * Real.log (n : ℝ)
      = (A / 8) * (Real.log (n : ℝ) / 4) := by ring
    _ ≤ (A / 8) * ((m : ℝ) / ((Δ : ℝ) ^ c * Real.log (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = A * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)) := by ring

/-- **Lemma C.4, Case 2 polynomial tail bound** (holds for all `n ≥ 2` and all `d : ℕ`).

If `n ≥ 2`, `n ≤ 2 m`, `Δ ≥ 1`, `Δ^{2c} ≤ n / log n`, and `A ≥ 32 d`, then
`exp (-(A · m / (8 · Δ^c · log n))) ≤ (n ^ d)⁻¹`. -/
theorem exp_neg_case2_le_inv_pow {n m Δ c d : ℕ} {A : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hA : 32 * (d : ℝ) ≤ A) :
    Real.exp (-(A * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) ≤
      (((n : ℝ) ^ d)⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hA_nn : 0 ≤ A := le_trans (by positivity) hA
  have hexp_ge := case2_exponent_ge hn hnm hΔ hA_nn hcase2
  have hd_le : (d : ℝ) * Real.log (n : ℝ) ≤ (A / 32) * Real.log (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) hlog_nn
  have hle : Real.exp (-(A * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) ≤
      Real.exp (-((d : ℝ) * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  refine le_trans hle (le_of_eq ?_)
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos d)]

/-- In Case 2 (`Δ^{2c} ≤ n / log n` with `Δ ≥ 2, c ≥ 1, n ≥ 2, n ≤ 2m`), necessarily
`2 < log n` and `1 < m / Δ^{2c}`, so rounding `λ₀` up to `⌈m / Δ^{2c}⌉` changes it by at most a
factor of `2`. -/
theorem case2_lambda_gt_one {n m Δ c : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    2 < Real.log (n : ℝ) ∧ 1 < (m : ℝ) / (Δ : ℝ) ^ (2 * c) ∧
      (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) : ℝ) ≤ 2 * ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hu_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have h4_le : (4 : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have h2 : (2 : ℝ) ^ (2 * 1) ≤ (2 : ℝ) ^ (2 * c) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hΔ2 : (2 : ℝ) ^ (2 * c) ≤ (Δ : ℝ) ^ (2 * c) :=
      pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hΔ) (2 * c)
    norm_num at h2
    linarith
  have h2_lt_log : 2 < Real.log (n : ℝ) := by
    by_contra hle
    push Not at hle
    set u : ℝ := Real.log (n : ℝ)
    have he_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hn_eq : (n : ℝ) = Real.exp u := (Real.exp_log (lt_trans zero_lt_one hn1)).symm
    by_cases hu1 : u ≤ 1
    · have hexp_le : (n : ℝ) ≤ Real.exp 1 := by
        rw [hn_eq]; exact Real.exp_le_exp.mpr hu1
      have hlog2 : Real.log 2 ≤ u := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
      have hlog2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h4u : 4 * u ≤ (n : ℝ) := (le_div_iff₀ hu_pos).mp h4_le
      linarith
    · push Not at hu1
      -- For `1 < u ≤ 2`, `u · exp (2 - u) ≥ u · (3 - u) = 2 + (u - 1)(2 - u) ≥ 2`,
      -- so `exp u / u ≤ exp 2 / 2 < 2.72² / 2 < 4`.
      have h3u : 3 - u ≤ Real.exp (2 - u) := by
        have := Real.add_one_le_exp (2 - u)
        linarith
      have h2_le : 2 ≤ u * Real.exp (2 - u) := by
        have hquad : 2 ≤ u * (3 - u) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left h3u hu_pos.le]
      have hprod : 2 * Real.exp u ≤ u * (Real.exp 1) ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right h2_le (Real.exp_pos u).le
        have hexp2 : Real.exp (2 - u) * Real.exp u = (Real.exp 1) ^ 2 := by
          rw [← Real.exp_add, show 2 - u + u = (2 : ℝ) by ring, sq, ← Real.exp_add]
          norm_num
        calc 2 * Real.exp u ≤ u * Real.exp (2 - u) * Real.exp u := hmul
          _ = u * (Real.exp (2 - u) * Real.exp u) := mul_assoc _ _ _
          _ = u * (Real.exp 1) ^ 2 := by rw [hexp2]
      have h4u : 4 * u ≤ Real.exp u := by
        rw [← hn_eq]; exact (le_div_iff₀ hu_pos).mp h4_le
      have he2_lt : (Real.exp 1) ^ 2 < 8 := by nlinarith [Real.exp_pos 1]
      nlinarith
  have h1_lt : 1 < (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by
    have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ (2 * c) := pow_pos (Nat.cast_pos.mpr (by omega)) (2 * c)
    have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    have h1 : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
      rw [div_le_div_iff₀ hn_pos hΔc_pos]
      have hmul := (le_div_iff₀ hu_pos).mp hcase2
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    have h2 : Real.log (n : ℝ) / 2 ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ two_pos (lt_trans zero_lt_one hn1)]
      nlinarith
    linarith
  refine ⟨h2_lt_log, h1_lt, ?_⟩
  have hceil : (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) : ℝ) < (m : ℝ) / (Δ : ℝ) ^ (2 * c) + 1 :=
    Nat.ceil_lt_add_one (by linarith)
  linarith

end Case2TailArith

end Vizing
