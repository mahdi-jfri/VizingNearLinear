module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Data.Nat.Log
public import Vizing.SmallDelta.ExpectSum
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Arithmetic estimates for Lemma C.4 (Case 1) and Lemma C.2

This file formalizes the deterministic arithmetic estimates for Case 1 of Lemma C.4
(`λ₀ = m log n / n`, simple graphs and multigraphs) and for Lemma C.2 (expected runtime and
exponential tail bound) in Appendix C (`small-delta.tex`) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time*
(arXiv:2410.05240v3).

## Choice of logarithm

We use natural logarithms (`Real.log`) for the continuous bounds (`log Δ = Θ(log n)`,
`m log(λ / λ₀) + Δ λ = O(m log Δ)`, `exp (-δ λ₀ / 200) ≤ n^{-d}`), and provide explicit
`Nat.log 2` counterparts (via `Vizing/SmallDelta/ExpectSum.lean`) matching the target statements
in `Vizing/Statement/Main.lean`.

## Main results

* **Lemma C.4, Case 1 (`λ₀ = m log n / n`)**:
  `Vizing.log_sub_log_log_ge_half_log`, `Vizing.one_lt_delta_of_case1`,
  `Vizing.log_n_le_four_mul_c_mul_log_delta`, `Vizing.log_delta_theta_log_n`,
  `Vizing.lemma_C_4_case1_simple`, `Vizing.lemma_C_4_case1_simple_nat_log`,
  `Vizing.lemma_C_4_case1_multigraph_le_n`, `Vizing.lemma_C_4_case1_multigraph_le_n_nat_log`,
  `Vizing.lemma_C_4_case1_multigraph_ge_n`, `Vizing.lemma_C_4_case1_multigraph_ge_n_ceil`.
* **Lemma C.2**:
  `Vizing.lemma_C_2_expected_time`, `Vizing.lemma_C_2_expected_time_nat_log`,
  `Vizing.lemma_C_2_tail_ten`, `Vizing.lemma_C_2_tail`, `Vizing.lemma_C_2_tail_ennreal`,
  `Vizing.lemma_C_2_tail_floor`.

(In Lemma C.2, `2000 · T₀ = (1 + 999) · 2 T₀` gives `exp (-999 λ₀ / 200)` rather than
`exp (-10 λ₀)`, and `lemma_C_2_tail` takes `δ ≥ 400 d` to obtain `n^{-d}` for every `d : ℕ`.)

Departure from the paper:
1. In Lemma C.4, Case 1 for multigraphs, `λ₀ · (Δ + n)` is `O(m log Δ)` only when `Δ ≤ n`. When
   `Δ ≥ n`, we bypass Lemma C.2 and color all `m / Δ` edges left by Lemma A.10 directly in
   `O((m / Δ) (Δ + n)) = O(m)` time (`Vizing.lemma_C_4_case1_multigraph_ge_n`). See
   `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs".
2. Lemma C.2's tail bound `exp (-Θ(m log n / n)) = 1 / poly(n)` (`small-delta.tex:41`) requires
   `m = Ω(n)`. The tail lemmas below assume no isolated vertices (`n ≤ 2 m`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices".
-/

public section

open Real
open scoped ENNReal

namespace Vizing

section Case1Arith

/-- For every `x > 1`, `log x - log (log x) ≥ (log x) / 2`. -/
theorem log_sub_log_log_ge_half_log {x : ℝ} (hx : 1 < x) :
    Real.log x / 2 ≤ Real.log x - Real.log (Real.log x) := by
  have hu : 0 < Real.log x := Real.log_pos hx
  have h1 : Real.log (Real.log x / 2) ≤ Real.log x / 2 - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu two_pos)
  rw [Real.log_div hu.ne' two_ne_zero] at h1
  have hlog2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  linarith

/-- In Case 1 of Lemma C.4 (`n / log n ≤ Δ^{2c}` with `n ≥ 2`), necessarily `Δ ≥ 2`. -/
theorem one_lt_delta_of_case1 {n Δ c : ℕ} (hn : 2 ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) : 2 ≤ Δ := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) / Real.exp 1 := by
    have h := Real.log_le_sub_one_of_pos (div_pos (lt_trans zero_lt_one hn1) (Real.exp_pos 1))
    rw [Real.log_div (lt_trans zero_lt_one hn1).ne' (Real.exp_pos 1).ne', Real.log_exp] at h
    linarith
  have he_le : Real.exp 1 ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have := (le_div_iff₀ (Real.exp_pos 1)).mp hlog_le
    linarith
  have h1_lt : (1 : ℝ) < (Δ : ℝ) ^ (2 * c) := by
    have : (1 : ℝ) < Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    linarith
  by_contra hlt
  have hΔle : Δ ≤ 1 := by omega
  have hpow_le : (Δ : ℝ) ^ (2 * c) ≤ 1 := by
    have hΔR : (Δ : ℝ) ≤ 1 := by exact_mod_cast hΔle
    calc (Δ : ℝ) ^ (2 * c) ≤ (1 : ℝ) ^ (2 * c) :=
          pow_le_pow_left₀ (Nat.cast_nonneg Δ) hΔR (2 * c)
      _ = 1 := one_pow _
  linarith

/-- **Lemma C.4, Case 1 logarithm comparison**: from `n / log n ≤ Δ^{2c}` (`n ≥ 2`),
`log n ≤ 4 c · log Δ` (explicit constants for `log Δ = Θ(log n)`). -/
theorem log_n_le_four_mul_c_mul_log_delta {n Δ c : ℕ} (hn : 2 ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) :
    Real.log (n : ℝ) ≤ 4 * (c : ℝ) * Real.log (Δ : ℝ) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  have hΔ : 2 ≤ Δ := one_lt_delta_of_case1 hn hcase1
  have hlog := Real.log_le_log (div_pos (lt_trans zero_lt_one hn1) hlog_pos) hcase1
  rw [Real.log_div (lt_trans zero_lt_one hn1).ne' hlog_pos.ne', Real.log_pow, Nat.cast_mul,
    Nat.cast_ofNat] at hlog
  have hhalf := log_sub_log_log_ge_half_log hn1
  linarith

/-- Two-sided `log Δ = Θ(log n)` when `Δ ≤ n` and `n / log n ≤ Δ^{2c}`. -/
theorem log_delta_theta_log_n {n Δ c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c) (hΔn : Δ ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) :
    Real.log (n : ℝ) / (4 * (c : ℝ)) ≤ Real.log (Δ : ℝ) ∧ Real.log (Δ : ℝ) ≤ Real.log (n : ℝ) := by
  have hΔ : 2 ≤ Δ := one_lt_delta_of_case1 hn hcase1
  have hc_pos : (0 : ℝ) < 4 * (c : ℝ) := by positivity
  refine ⟨(div_le_iff₀ hc_pos).mpr ?_, Real.log_le_log (Nat.cast_pos.mpr (by omega))
    (by exact_mod_cast hΔn)⟩
  have h := log_n_le_four_mul_c_mul_log_delta hn hcase1
  linarith

/-- **Lemma C.4, Case 1 time bound (simple graphs)**:
when `λ₀ = m log n / n` and `n / log n ≤ Δ^{2c}`, `(C_λ · λ₀) · n ≤ 4 C_λ c · m log Δ`. -/
theorem lemma_C_4_case1_simple {n m Δ c : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hC : 0 ≤ C_lam)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) :
    (C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ))) * (n : ℝ) ≤
      4 * C_lam * (c : ℝ) * ((m : ℝ) * Real.log (Δ : ℝ)) := by
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega : 0 < n)).ne'
  have hlog := log_n_le_four_mul_c_mul_log_delta hn hcase1
  have hlhs : (C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ))) * (n : ℝ) =
      C_lam * (m : ℝ) * Real.log (n : ℝ) := by
    field_simp [hn_ne]
  rw [hlhs]
  have hmul := mul_le_mul_of_nonneg_left hlog (mul_nonneg hC (Nat.cast_nonneg m))
  linarith

/-- **Lemma C.4, Case 1 integer/discrete-log time bound (simple graphs)**:
accounts for integer rounding `l ≤ C_λ · (m log n / n) + 1` and converts to `Nat.log 2 Δ + 1`. -/
theorem lemma_C_4_case1_simple_nat_log {n m Δ c l : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hC : 0 ≤ C_lam)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c))
    (hl : (l : ℝ) ≤ C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) + 1) :
    (l : ℝ) * (n : ℝ) ≤
      (4 * C_lam * (c : ℝ) + 2) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
  have hΔ : 2 ≤ Δ := one_lt_delta_of_case1 hn hcase1
  have h1 := lemma_C_4_case1_simple (m := m) hn hC hcase1
  have hlogΔ : Real.log (Δ : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := real_log_le_nat_log_succ (by omega)
  have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
  have hnat_ge1 : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
  have h2 : (l : ℝ) * (n : ℝ) ≤
      (C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ))) * (n : ℝ) + (n : ℝ) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h3 : 4 * C_lam * (c : ℝ) * ((m : ℝ) * Real.log (Δ : ℝ)) ≤
      4 * C_lam * (c : ℝ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
    gcongr
  have h4 : (n : ℝ) ≤ 2 * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
    calc (n : ℝ) ≤ 2 * (m : ℝ) := hnmR
      _ = 2 * ((m : ℝ) * 1) := by ring
      _ ≤ 2 * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by gcongr
  linarith

/-- **Lemma C.4, Case 1 time bound (multigraphs with `Δ ≤ n`)**:
`λ₀ · (Δ + n) ≤ 8 C_λ c · m log Δ`. -/
theorem lemma_C_4_case1_multigraph_le_n {n m Δ c : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hC : 0 ≤ C_lam) (hΔn : Δ ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) :
    (C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ))) * ((Δ : ℝ) + (n : ℝ)) ≤
      8 * C_lam * (c : ℝ) * ((m : ℝ) * Real.log (Δ : ℝ)) := by
  have hΔnR : (Δ : ℝ) + (n : ℝ) ≤ 2 * (n : ℝ) := by
    have : (Δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hΔn
    linarith
  have hnn : 0 ≤ C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
    have : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    positivity
  have h1 := mul_le_mul_of_nonneg_left hΔnR hnn
  have h2 := lemma_C_4_case1_simple (m := m) hn hC hcase1
  linarith

/-- **Lemma C.4, Case 1 integer/discrete-log time bound (multigraphs with `Δ ≤ n`)**. -/
theorem lemma_C_4_case1_multigraph_le_n_nat_log {n m Δ c l : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hC : 0 ≤ C_lam) (hΔn : Δ ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c))
    (hl : (l : ℝ) ≤ C_lam * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) + 1) :
    (l : ℝ) * ((Δ : ℝ) + (n : ℝ)) ≤
      (8 * C_lam * (c : ℝ) + 4) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
  have hΔnR : (Δ : ℝ) + (n : ℝ) ≤ 2 * (n : ℝ) := by
    have : (Δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hΔn
    linarith
  have h1 : (l : ℝ) * ((Δ : ℝ) + (n : ℝ)) ≤ 2 * ((l : ℝ) * (n : ℝ)) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have h2 := lemma_C_4_case1_simple_nat_log hn hnm hC hcase1 hl
  linarith

/-- **Corollary C.1, part 2 bypass for multigraphs with `Δ ≥ n`**:
when `n ≤ Δ`, coloring `l ≤ C_λ · (m / Δ)` uncolored edges left by Lemma A.10 directly via
multigraph Vizing fans and chains (`O(Δ + n)` per edge) takes at most `2 C_λ · m` time.

Departure from the paper: In `small-delta.tex:60-62, 123`, Lemma C.4 Case 1 charges
`O(λ₀ · (Δ + n))` on multigraphs, which exceeds `O(m log Δ)` when `Δ ≫ n`. Bypassing Lemma C.2 when
`Δ ≥ n` and coloring the `O(m / Δ)` edges left by Lemma A.10 directly gives `O(m)` time. See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem lemma_C_4_case1_multigraph_ge_n {n m Δ : ℕ} {l C_lam : ℝ}
    (hΔ : 1 ≤ Δ) (hnΔ : n ≤ Δ) (hl_nn : 0 ≤ l) (hl : l ≤ C_lam * ((m : ℝ) / (Δ : ℝ))) :
    l * ((Δ : ℝ) + (n : ℝ)) ≤ 2 * C_lam * (m : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (Δ : ℝ) + (n : ℝ) ≤ 2 * (Δ : ℝ) := by
    have : (n : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hnΔ
    linarith
  calc l * ((Δ : ℝ) + (n : ℝ))
      ≤ l * (2 * (Δ : ℝ)) := mul_le_mul_of_nonneg_left hsum hl_nn
    _ ≤ (C_lam * ((m : ℝ) / (Δ : ℝ))) * (2 * (Δ : ℝ)) :=
        mul_le_mul_of_nonneg_right hl (by positivity)
    _ = 2 * C_lam * (m : ℝ) := by field_simp [hΔ_pos.ne']

/-- Integer-ceiling form of `lemma_C_4_case1_multigraph_ge_n`: when `n ≤ Δ ≤ m`, coloring
`⌈m / Δ⌉` uncolored edges at cost `Δ + n` each takes at most `4 m` time.

Departure from the paper: In `small-delta.tex:60-62, 123`, Lemma C.4 Case 1 charges
`O(λ₀ · (Δ + n))` on multigraphs, which exceeds `O(m log Δ)` when `Δ ≫ n`. Bypassing Lemma C.2 when
`Δ ≥ n` gives `O(m)` time directly from Lemma A.10's `≤ ⌈m / Δ⌉` uncolored edges. See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem lemma_C_4_case1_multigraph_ge_n_ceil {n m Δ l : ℕ}
    (hΔ : 1 ≤ Δ) (hnΔ : n ≤ Δ) (hΔm : Δ ≤ m) (hl : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) + 1) :
    (l : ℝ) * ((Δ : ℝ) + (n : ℝ)) ≤ 4 * (m : ℝ) := by
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1_le : (1 : ℝ) ≤ (m : ℝ) / (Δ : ℝ) :=
    (one_le_div hΔ_pos).mpr (by exact_mod_cast hΔm)
  have hl' : (l : ℝ) ≤ 2 * ((m : ℝ) / (Δ : ℝ)) := by linarith
  have h := lemma_C_4_case1_multigraph_ge_n (C_lam := 2) hΔ hnΔ (Nat.cast_nonneg l) hl'
  linarith

end Case1Arith

section LemmaC2Arith

/-- **Lemma C.2 expected time bound (real log)**:
when `λ ≤ m / Δ`, `λ₀ ≥ m / Δ^{2c}`, `Δ ≥ 2`, `c ≥ 1`,
`m · log (λ / λ₀) + Δ · λ ≤ (2c + 1) · m · log Δ`. -/
theorem lemma_C_2_expected_time {m Δ c : ℕ} {lam lam0 : ℝ}
    (hm : 1 ≤ m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (m : ℝ) / (Δ : ℝ))
    (hlam0_ge : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ lam0) :
    (m : ℝ) * Real.log (lam / lam0) + (Δ : ℝ) * lam ≤
      (2 * (c : ℝ) + 1) * ((m : ℝ) * Real.log (Δ : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (div_pos hm_pos (pow_pos hΔ_pos (2 * c))) hlam0_ge
  have hratio : lam / lam0 ≤ (Δ : ℝ) ^ (2 * c - 1) := by
    have h1 : lam / lam0 ≤ ((m : ℝ) / (Δ : ℝ)) / ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) :=
      div_le_div₀ (by positivity) hlam_le (div_pos hm_pos (pow_pos hΔ_pos (2 * c))) hlam0_ge
    refine le_trans h1 (le_of_eq ?_)
    have hpow : (Δ : ℝ) ^ (2 * c) = (Δ : ℝ) ^ (2 * c - 1) * (Δ : ℝ) := by
      rw [← pow_succ, show 2 * c - 1 + 1 = 2 * c by omega]
    rw [hpow]
    field_simp [hm_pos.ne', hΔ_pos.ne']
  have hlog : Real.log (lam / lam0) ≤ ((2 * c - 1 : ℕ) : ℝ) * Real.log (Δ : ℝ) := by
    have h := Real.log_le_log (div_pos hlam_pos hlam0_pos) hratio
    rwa [Real.log_pow] at h
  have hlog_Δ_ge : Real.log 2 ≤ Real.log (Δ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hΔ)
  have hΔlam : (Δ : ℝ) * lam ≤ (m : ℝ) := by
    calc (Δ : ℝ) * lam ≤ (Δ : ℝ) * ((m : ℝ) / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hlam_le hΔ_pos.le
      _ = (m : ℝ) := by field_simp [hΔ_pos.ne']
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log (Δ : ℝ) := by
    have := Real.log_two_gt_d9
    linarith
  have hsub : ((2 * c - 1 : ℕ) : ℝ) = 2 * (c : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hsub] at hlog
  have hterm1 : (m : ℝ) * Real.log (lam / lam0) ≤ (m : ℝ) * ((2 * (c : ℝ) - 1) * Real.log (Δ : ℝ)) :=
    mul_le_mul_of_nonneg_left hlog hm_pos.le
  have hterm2 : (m : ℝ) ≤ (m : ℝ) * (2 * Real.log (Δ : ℝ)) := by nlinarith
  linarith

/-- **Lemma C.2 expected time bound (`Nat.log 2` form, valid for all `Δ ≥ 1`)**:
`m · max 0 (log (λ / λ₀)) + Δ · λ ≤ (2c + 1) · m · (Nat.log 2 Δ + 1)`. -/
theorem lemma_C_2_expected_time_nat_log {m Δ c : ℕ} {lam lam0 : ℝ}
    (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) (hc : 1 ≤ c) (hlam_pos : 0 < lam)
    (hlam_le : lam ≤ (m : ℝ) / (Δ : ℝ))
    (hlam0_ge : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ lam0) :
    (m : ℝ) * max 0 (Real.log (lam / lam0)) + (Δ : ℝ) * lam ≤
      (2 * (c : ℝ) + 1) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam0_pos : 0 < lam0 := lt_of_lt_of_le (div_pos hm_pos (pow_pos hΔ_pos (2 * c))) hlam0_ge
  have hratio : lam / lam0 ≤ (Δ : ℝ) ^ (2 * c - 1) := by
    have h1 : lam / lam0 ≤ ((m : ℝ) / (Δ : ℝ)) / ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) :=
      div_le_div₀ (by positivity) hlam_le (div_pos hm_pos (pow_pos hΔ_pos (2 * c))) hlam0_ge
    refine le_trans h1 (le_of_eq ?_)
    have hpow : (Δ : ℝ) ^ (2 * c) = (Δ : ℝ) ^ (2 * c - 1) * (Δ : ℝ) := by
      rw [← pow_succ, show 2 * c - 1 + 1 = 2 * c by omega]
    rw [hpow]
    field_simp [hm_pos.ne', hΔ_pos.ne']
  have hlog : Real.log (lam / lam0) ≤ (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) := by
    have h1 := Real.log_le_log (div_pos hlam_pos hlam0_pos) hratio
    rw [Real.log_pow] at h1
    have h2 : ((2 * c - 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) := by
      exact_mod_cast (by omega : 2 * c - 1 ≤ 2 * c)
    have h3 : Real.log (Δ : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := real_log_le_nat_log_succ hΔ
    have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
    calc Real.log (lam / lam0)
        ≤ ((2 * c - 1 : ℕ) : ℝ) * Real.log (Δ : ℝ) := h1
      _ ≤ (2 * (c : ℝ)) * Real.log (Δ : ℝ) := mul_le_mul_of_nonneg_right h2 hlogΔ_nn
      _ ≤ (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
  have hmax : max 0 (Real.log (lam / lam0)) ≤ (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) :=
    max_le (by positivity) hlog
  have hΔlam : (Δ : ℝ) * lam ≤ (m : ℝ) := by
    calc (Δ : ℝ) * lam ≤ (Δ : ℝ) * ((m : ℝ) / (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hlam_le hΔ_pos.le
      _ = (m : ℝ) := by field_simp [hΔ_pos.ne']
  have h1_le : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
  nlinarith

/-- **Lemma C.2 fixed-constant tail bound**:
under `n ≥ 2`, `n ≤ 2 m`, and `λ₀ ≥ m log n / n`, `exp (-10 λ₀) ≤ (n ^ d)⁻¹` holds for `d ≤ 5`.
(Lemma C.2's `2000 · T₀` gives `exp (-999 λ₀ / 200)` rather than `exp (-10 λ₀)`; for arbitrary
`d : ℕ`, use `lemma_C_2_tail` with `δ ≥ 400 d`.)

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This bound requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_tail_ten {n m d : ℕ} {lam0 : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hlam0 : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ lam0) (hd : d ≤ 5) :
    Real.exp (-10 * lam0) ≤ (((n : ℝ) ^ d)⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hhalf : Real.log (n : ℝ) / 2 ≤ lam0 := by
    have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    have h1 : Real.log (n : ℝ) / 2 ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ two_pos hn_pos]
      nlinarith
    exact le_trans h1 hlam0
  have hdR : (d : ℝ) ≤ 5 := by exact_mod_cast hd
  have hle : Real.exp (-10 * lam0) ≤ Real.exp (-((d : ℝ) * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (by nlinarith)
  refine le_trans hle (le_of_eq ?_)
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos d)]

/-- **Lemma C.2 general tail bound (for arbitrary `d : ℕ`, all `n ≥ 2`)**:
applying Lemma 10.2 with `δ ≥ 400 d` (so the budget is `(800 d + 2) T₀ = O_d(m log Δ)` with a
single program independent of `d`), under `n ≤ 2m` and `λ₀ ≥ m log n / n`,
`exp (-(δ · λ₀ / 200)) ≤ (n ^ d)⁻¹`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This bound assumes `n ≤ 2 m` (no isolated
vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_tail {n m d : ℕ} {lam0 δ : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hlam0 : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ lam0)
    (hδ : 400 * (d : ℝ) ≤ δ) :
    Real.exp (-(δ * lam0 / 200)) ≤ (((n : ℝ) ^ d)⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hhalf : Real.log (n : ℝ) / 2 ≤ lam0 := by
    have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    have h1 : Real.log (n : ℝ) / 2 ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ two_pos hn_pos]
      nlinarith
    exact le_trans h1 hlam0
  have hlam0_nn : 0 ≤ lam0 := le_trans (by positivity) hhalf
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  have hexp : (d : ℝ) * Real.log (n : ℝ) ≤ δ * lam0 / 200 := by
    calc (d : ℝ) * Real.log (n : ℝ)
        = (400 * (d : ℝ)) * (Real.log (n : ℝ) / 2) / 200 := by ring
      _ ≤ δ * lam0 / 200 := by gcongr
  have hle : Real.exp (-(δ * lam0 / 200)) ≤ Real.exp (-((d : ℝ) * Real.log (n : ℝ))) :=
    Real.exp_le_exp.mpr (by linarith)
  refine le_trans hle (le_of_eq ?_)
  rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos d)]

/-- `ℝ≥0∞` form of `lemma_C_2_tail` matching `Vizing/Statement/Main.lean` (`max n 2`).

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This bound assumes `n ≤ 2 m` (no isolated
vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_tail_ennreal {n m d : ℕ} {lam0 δ : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hlam0 : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ lam0)
    (hδ : 400 * (d : ℝ) ≤ δ) :
    ENNReal.ofReal (Real.exp (-(δ * lam0 / 200))) ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
  have hreal := lemma_C_2_tail hn hnm hlam0 hδ
  have hmax : max n 2 = n := Nat.max_eq_left hn
  rw [hmax]
  have hcast : ENNReal.ofReal (((n : ℝ) ^ d)⁻¹) = (((n : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  rw [← hcast]
  exact ENNReal.ofReal_le_ofReal hreal

/-- Floor-rounded version of `lemma_C_2_tail`: when `n ≥ 8`, `m log n / n ≥ (log 8) / 2 > 1`, so
`⌊λ₀⌋ ≥ λ₀ / 2` and `δ ≥ 800 d` gives `exp (-(δ · ⌊λ₀⌋ / 200)) ≤ (n ^ d)⁻¹`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This bound assumes `n ≤ 2 m` (no isolated
vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_tail_floor {n m d : ℕ} {lam0 δ : ℝ}
    (hn : 8 ≤ n) (hnm : n ≤ 2 * m)
    (hlam0 : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ lam0)
    (hδ : 800 * (d : ℝ) ≤ δ) :
    Real.exp (-(δ * (Nat.floor lam0 : ℝ) / 200)) ≤ (((n : ℝ) ^ d)⁻¹) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog8 : 2 < Real.log (n : ℝ) := by
    have h1 : Real.log (8 : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have h2 : Real.log (8 : ℝ) = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
    have h3 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
    linarith
  have hhalf : Real.log (n : ℝ) / 2 ≤ lam0 := by
    have hnmR : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
    have h1 : Real.log (n : ℝ) / 2 ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ two_pos hn_pos]
      nlinarith
    exact le_trans h1 hlam0
  have h1_lt_lam0 : 1 < lam0 := by linarith
  have hfloor_ge : lam0 / 2 ≤ (Nat.floor lam0 : ℝ) := by
    have hlt : lam0 - 1 < (Nat.floor lam0 : ℝ) := by
      have := Nat.lt_floor_add_one lam0
      linarith
    have hfl1 : (1 : ℝ) ≤ (Nat.floor lam0 : ℝ) := by
      have : 1 ≤ Nat.floor lam0 := Nat.le_floor (by simpa using h1_lt_lam0.le)
      exact_mod_cast this
    by_cases h2 : lam0 ≤ 2
    · linarith
    · linarith
  have hδ_nn : 0 ≤ δ := le_trans (by positivity) hδ
  have hstep : Real.exp (-(δ * (Nat.floor lam0 : ℝ) / 200)) ≤
      Real.exp (-((δ / 2) * lam0 / 200)) := by
    refine Real.exp_le_exp.mpr ?_
    have : (δ / 2) * lam0 ≤ δ * (Nat.floor lam0 : ℝ) := by nlinarith
    linarith
  exact le_trans hstep (lemma_C_2_tail (by omega) hnm hlam0 (by linarith))

end LemmaC2Arith

end Vizing
