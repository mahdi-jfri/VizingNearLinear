module

public import Vizing.SmallDelta.LemmaC2
public import Vizing.MSVAProg.LemmaC4Prog
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# WordRAM computation of `λ₀` and Case 1 vs Case 2 test for Corollary C.1

Computes the Stage 2 threshold `λ₀` and the Case 1 vs Case 2 split for Lemmas C.2 and C.4
(`small-delta.tex:32-66`) in `O(log₂ n + 1)` WordRAM steps, zero memory, and linear word size
(`linearWordSize c`), **without ever forming `Δ^{2c}` or `m · log₂ n`** (neither of which fits in
a `linearWordSize` word in general):

* `smallDeltaProgLog n := Nat.log 2 (max n 2) + 1` (computed by `smallDeltaLogProg`).
* `smallDeltaProgT1 m Δ := ceilDiv m (Δ ^ 34)` (computed by 34 repeated `ceilDiv · Δ` steps,
  using `ceilDiv (ceilDiv a b) c = ceilDiv a (b * c)`, never exceeding `m + Δ`).
* `smallDeltaProgT2 n m := (m / n + 1) * (Nat.log 2 (max n 2) + 1)` (always `≤ m + n` for `2 ≤ n`).
* `smallDeltaProgLam0 n m Δ := max (smallDeltaProgT1 m Δ) (smallDeltaProgT2 n m)` (computed by
  `smallDeltaLam0Prog`): satisfies `smallDeltaLam0 17 n m Δ ≤ smallDeltaProgLam0 n m Δ`, so
  `lemma_C_2_whp_arith_gen` and `extendToT0Gen_antitone_lam0` apply directly.
* `smallDeltaProgIsCase2 n Δ := decide (1 ≤ (n / smallDeltaProgLog n) / Δ ^ 34)` (computed by
  `smallDeltaIsCase2Prog` via 34 repeated divisions by `Δ`, never exceeding `n`):
  - When `true` (Case 2): proves `(Δ : ℝ) ^ 34 ≤ n / Real.log n` (exact `hcase2` for
    `msvaMod_lemmaC4Case2_tailOracle`), `smallDeltaProgLam0 n m Δ ≤ 3 * m / Δ ^ 34`,
    `2 * smallDeltaProgLam0 n m Δ ≤ n`, and `3 * m / Δ ^ 34 ≤ n` (`C_lam = 3`).
  - When `false` (Case 1): proves `n / Real.log n ≤ Δ ^ 36` (`c' = 18`),
    `smallDeltaProgLam0 n m Δ ≤ 12 * (m * Real.log n / n)`, and deterministic Case 1 batch Vizing
    cost `C_init * (m + 1) + lam * (C_edge * (Δ + n + 1)) ≤ (C_init + 2600 * C_edge) * (m * (Nat.log 2 Δ + 1) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Real

namespace Vizing.AppCProg

/-! ### 1. Pure threshold and case-test functions -/

/-- Discrete log factor `L(n) := Nat.log 2 (max n 2) + 1` (always `≥ 2`, and `≤ n` for `n ≥ 2`). -/
def smallDeltaProgLog (n : ℕ) : ℕ :=
  Nat.log 2 (max n 2) + 1

/-- First term `⌈m / Δ^{34}⌉` of `λ₀` (at `c = lemmaC4Exp = 17`). -/
def smallDeltaProgT1 (m Δ : ℕ) : ℕ :=
  ceilDiv m (Δ ^ (2 * MSVAProg.lemmaC4Exp))

/-- Word-safe integer upper bound `(m / n + 1) * (Nat.log 2 (max n 2) + 1)` on `m · log n / n`,
always `≤ m + n` for `n ≥ 2` without forming `m * log n`. -/
def smallDeltaProgT2 (n m : ℕ) : ℕ :=
  (m / n + 1) * smallDeltaProgLog n

/-- Computable WordRAM Stage 2 threshold `max (⌈m / Δ^{34}⌉) ((m / n + 1) * L(n))`. -/
def smallDeltaProgLam0 (n m Δ : ℕ) : ℕ :=
  max (smallDeltaProgT1 m Δ) (smallDeltaProgT2 n m)

/-- Computable Case 2 predicate `Δ^{34} ≤ ⌊n / L(n)⌋` (tested via 34 repeated divisions by `Δ`). -/
def smallDeltaProgIsCase2 (n Δ : ℕ) : Bool :=
  decide (1 ≤ (n / smallDeltaProgLog n) / Δ ^ (2 * MSVAProg.lemmaC4Exp))

/-! ### 2. Pure arithmetic properties of `smallDeltaProgLam0` and `smallDeltaProgIsCase2` -/

theorem two_le_smallDeltaProgLog (n : ℕ) : 2 ≤ smallDeltaProgLog n := by
  unfold smallDeltaProgLog
  have hm2 : 2 ≤ max n 2 := le_max_right n 2
  have hlog : 1 ≤ Nat.log 2 (max n 2) :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  omega

theorem smallDeltaProgLog_le_self {n : ℕ} (hn : 2 ≤ n) : smallDeltaProgLog n ≤ n := by
  unfold smallDeltaProgLog
  rw [max_eq_left hn]
  have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  omega

theorem real_log_le_smallDeltaProgLog {n : ℕ} (hn : 2 ≤ n) :
    Real.log (n : ℝ) ≤ (smallDeltaProgLog n : ℝ) := by
  unfold smallDeltaProgLog
  rw [max_eq_left hn]
  push_cast
  exact real_log_le_nat_log_succ (by omega)

theorem smallDeltaProgLog_le_three_mul_real_log {n : ℕ} (hn : 2 ≤ n) :
    (smallDeltaProgLog n : ℝ) ≤ 3 * Real.log (n : ℝ) := by
  unfold smallDeltaProgLog
  rw [max_eq_left hn]
  have hlog1 : 1 ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hmul := log_two_mul_nat_log_le_real_log (by omega : 0 < n)
  have hlog2 : (2 : ℝ) / 3 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hnat : (Nat.log 2 n : ℝ) + 1 ≤ 2 * (Nat.log 2 n : ℝ) := by
    have : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog1
    linarith
  have hnn : (0 : ℝ) ≤ (Nat.log 2 n : ℝ) := Nat.cast_nonneg _
  push_cast
  nlinarith

theorem one_le_smallDeltaProgLam0 (n m Δ : ℕ) : 1 ≤ smallDeltaProgLam0 n m Δ := by
  unfold smallDeltaProgLam0 smallDeltaProgT2
  have hL := two_le_smallDeltaProgLog n
  have h1 : 1 ≤ (m / n + 1) * smallDeltaProgLog n := Nat.mul_pos (Nat.succ_pos _) (by omega)
  exact le_trans h1 (le_max_right _ _)

theorem smallDeltaProgT1_le_m {m Δ : ℕ} (hΔ : 1 ≤ Δ) : smallDeltaProgT1 m Δ ≤ m := by
  unfold smallDeltaProgT1
  by_cases hm : m = 0
  · subst hm; simp
  · unfold ceilDiv
    have hp : 1 ≤ Δ ^ (2 * MSVAProg.lemmaC4Exp) := Nat.one_le_pow _ _ (by omega)
    have hle : m + Δ ^ (2 * MSVAProg.lemmaC4Exp) - 1 < (m + 1) * Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
      have : m * 1 ≤ m * Δ ^ (2 * MSVAProg.lemmaC4Exp) := Nat.mul_le_mul_left m hp
      have : (m + 1) * Δ ^ (2 * MSVAProg.lemmaC4Exp) =
          m * Δ ^ (2 * MSVAProg.lemmaC4Exp) + Δ ^ (2 * MSVAProg.lemmaC4Exp) := by ring
      omega
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ ^ (2 * MSVAProg.lemmaC4Exp))).mpr hle
    omega

theorem smallDeltaProgT2_le_m_add_n {n m : ℕ} (hn : 2 ≤ n) :
    smallDeltaProgT2 n m ≤ m + n := by
  unfold smallDeltaProgT2
  have hL := smallDeltaProgLog_le_self hn
  have h1 : (m / n) * smallDeltaProgLog n ≤ (m / n) * n := Nat.mul_le_mul_left _ hL
  have h2 : (m / n) * n ≤ m := Nat.div_mul_le_self m n
  have h3 : (m / n + 1) * smallDeltaProgLog n = (m / n) * smallDeltaProgLog n + smallDeltaProgLog n := by
    ring
  omega

theorem smallDeltaProgLam0_le_m_add_n {n m Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) :
    smallDeltaProgLam0 n m Δ ≤ m + n := by
  unfold smallDeltaProgLam0
  exact max_le (le_trans (smallDeltaProgT1_le_m hΔ) (Nat.le_add_right m n))
    (smallDeltaProgT2_le_m_add_n hn)

theorem div_pow_le_smallDeltaProgT1 {m Δ : ℕ} (hΔ : 1 ≤ Δ) :
    (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤ (smallDeltaProgT1 m Δ : ℝ) := by
  unfold smallDeltaProgT1
  have hp : 1 ≤ Δ ^ (2 * MSVAProg.lemmaC4Exp) := Nat.one_le_pow _ _ (by omega)
  have hmul : m ≤ Δ ^ (2 * MSVAProg.lemmaC4Exp) * ceilDiv m (Δ ^ (2 * MSVAProg.lemmaC4Exp)) :=
    le_mul_ceilDiv hp
  have hp_pos : (0 : ℝ) < (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) :=
    pow_pos (Nat.cast_pos.mpr (by omega)) _
  rw [div_le_iff₀ hp_pos]
  have hmulR : (m : ℝ) ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) *
      (ceilDiv m (Δ ^ (2 * MSVAProg.lemmaC4Exp)) : ℝ) := by exact_mod_cast hmul
  linarith

theorem mul_log_div_le_smallDeltaProgT2 {n m : ℕ} (hn : 2 ≤ n) :
    (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ (smallDeltaProgT2 n m : ℝ) := by
  unfold smallDeltaProgT2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_lt : (m : ℝ) / (n : ℝ) ≤ ((m / n + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ hn_pos]
    have hlt : m < (m / n + 1) * n := by
      have h1 := Nat.div_add_mod m n
      have h2 := Nat.mod_lt m (by omega : 0 < n)
      have h3 : (m / n + 1) * n = n * (m / n) + n := by ring
      omega
    exact_mod_cast hlt.le
  have hlog := real_log_le_smallDeltaProgLog hn
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hL_nn : (0 : ℝ) ≤ (smallDeltaProgLog n : ℝ) := Nat.cast_nonneg _
  rw [mul_div_right_comm]
  exact mul_le_mul hdiv_lt hlog hlog_nn (Nat.cast_nonneg _) |> fun h => by
    simpa only [Nat.cast_mul] using h

/-- The computable WordRAM threshold dominates the model threshold `smallDeltaLam0 17 n m Δ`. -/
theorem smallDeltaLam0_le_progLam0 {n m Δ : ℕ} (hn : 2 ≤ n) (hΔ : 1 ≤ Δ) :
    smallDeltaLam0 MSVAProg.lemmaC4Exp n m Δ ≤ smallDeltaProgLam0 n m Δ := by
  unfold smallDeltaLam0 smallDeltaLam0Real
  refine max_le (one_le_smallDeltaProgLam0 n m Δ) ?_
  refine Nat.ceil_le.mpr (max_le ?_ ?_)
  · exact le_trans (div_pow_le_smallDeltaProgT1 hΔ) (by exact_mod_cast le_max_left _ _)
  · exact le_trans (mul_log_div_le_smallDeltaProgT2 hn) (by exact_mod_cast le_max_right _ _)

theorem smallDeltaProgT2_le_three_mul_m_L_div_n {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ 2 * m) :
    (smallDeltaProgT2 n m : ℝ) ≤ 3 * ((m : ℝ) * (smallDeltaProgLog n : ℝ) / (n : ℝ)) := by
  unfold smallDeltaProgT2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_le : ((m / n : ℕ) : ℝ) ≤ (m : ℝ) / (n : ℝ) := by
    rw [le_div_iff₀ hn_pos]
    exact_mod_cast Nat.div_mul_le_self m n
  have h1_le : (1 : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
    rw [← mul_div_assoc, one_le_div hn_pos]
    exact_mod_cast hnm
  have hL_nn : (0 : ℝ) ≤ (smallDeltaProgLog n : ℝ) := Nat.cast_nonneg _
  push_cast
  have hsum : ((m / n : ℕ) : ℝ) + 1 ≤ 3 * ((m : ℝ) / (n : ℝ)) := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsum hL_nn
  linarith [show 3 * ((m : ℝ) / (n : ℝ)) * (smallDeltaProgLog n : ℝ) =
    3 * ((m : ℝ) * (smallDeltaProgLog n : ℝ) / (n : ℝ)) by ring]

/-- **Case 2 consequences (`smallDeltaProgIsCase2 n Δ = true`)**: supplies every arithmetic
hypothesis required by `msvaMod_lemmaC4Case2_tailOracle` (with `C_lam = 3`). -/
theorem case2_of_smallDeltaProgIsCase2_true {n m Δ : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hc2 : smallDeltaProgIsCase2 n Δ = true) :
    (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ) ∧
    (smallDeltaProgLam0 n m Δ : ℝ) ≤ 3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ∧
    2 * smallDeltaProgLam0 n m Δ ≤ n ∧
    3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤ (n : ℝ) := by
  have h1 : 1 ≤ (n / smallDeltaProgLog n) / Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
    simpa [smallDeltaProgIsCase2] using hc2
  have hp_pos : 0 < Δ ^ (2 * MSVAProg.lemmaC4Exp) := pow_pos (by omega) _
  have hL_pos : 0 < smallDeltaProgLog n := by have := two_le_smallDeltaProgLog n; omega
  have hpow_le_div : Δ ^ (2 * MSVAProg.lemmaC4Exp) ≤ n / smallDeltaProgLog n := by
    have := (Nat.le_div_iff_mul_le hp_pos).mp h1
    omega
  have hprod_le : smallDeltaProgLog n * Δ ^ (2 * MSVAProg.lemmaC4Exp) ≤ n := by
    have hmul := Nat.mul_le_mul_left (smallDeltaProgLog n) hpow_le_div
    exact le_trans hmul (Nat.mul_div_le n (smallDeltaProgLog n))
  have hprod_leR : (smallDeltaProgLog n : ℝ) * (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤ (n : ℝ) := by
    exact_mod_cast hprod_le
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hcase2 : (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    have hlog_le := real_log_le_smallDeltaProgLog hn
    have hpow_nn : (0 : ℝ) ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by positivity
    nlinarith
  have hgt1 := case2_lambda_gt_one hn hnm hΔ (by decide : 1 ≤ MSVAProg.lemmaC4Exp) hcase2
  have hp_posR : (0 : ℝ) < (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by positivity
  have ht1_le : (smallDeltaProgT1 m Δ : ℝ) ≤ 2 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
    unfold smallDeltaProgT1
    have hceil_eq : (ceilDiv m (Δ ^ (2 * MSVAProg.lemmaC4Exp)) : ℝ) ≤
        (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) : ℝ) := by
      have hnat : ceilDiv m (Δ ^ (2 * MSVAProg.lemmaC4Exp)) ≤
          Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) := by
        have hle := Nat.le_ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp))
        have hmulR : (m : ℝ) ≤ (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) : ℝ) *
            (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := (div_le_iff₀ hp_posR).mp hle
        have hmulN : m ≤ Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) *
            Δ ^ (2 * MSVAProg.lemmaC4Exp) := by exact_mod_cast hmulR
        unfold ceilDiv
        have hlt : m + Δ ^ (2 * MSVAProg.lemmaC4Exp) - 1 <
            (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) + 1) *
              Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
          have : (Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) + 1) *
              Δ ^ (2 * MSVAProg.lemmaC4Exp) =
              Nat.ceil ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) *
                Δ ^ (2 * MSVAProg.lemmaC4Exp) + Δ ^ (2 * MSVAProg.lemmaC4Exp) := by ring
          omega
        have := (Nat.div_lt_iff_lt_mul hp_pos).mpr hlt
        omega
      exact_mod_cast hnat
    linarith [hgt1.2.2, show 2 * ((m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) =
      2 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) by ring]
  have ht2_le : (smallDeltaProgT2 n m : ℝ) ≤ 3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
    have h1 := smallDeltaProgT2_le_three_mul_m_L_div_n hn hnm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hLdiv : (smallDeltaProgLog n : ℝ) / (n : ℝ) ≤ 1 / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
      rw [div_le_div_iff₀ hn_pos hp_posR]
      linarith
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have h2 : 3 * ((m : ℝ) * (smallDeltaProgLog n : ℝ) / (n : ℝ)) ≤
        3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
      have hrew1 : 3 * ((m : ℝ) * (smallDeltaProgLog n : ℝ) / (n : ℝ)) =
          3 * (m : ℝ) * ((smallDeltaProgLog n : ℝ) / (n : ℝ)) := by ring
      have hrew2 : 3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) =
          3 * (m : ℝ) * (1 / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp)) := by ring
      rw [hrew1, hrew2]
      exact mul_le_mul_of_nonneg_left hLdiv (by positivity)
    linarith
  have hlam0_le : (smallDeltaProgLam0 n m Δ : ℝ) ≤
      3 * (m : ℝ) / (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
    unfold smallDeltaProgLam0
    rw [Nat.cast_max]
    exact max_le (le_trans ht1_le (div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) m]) hp_posR.le)) ht2_le
  have hC_le : (3 : ℝ) ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp - 1) := by
    have hΔ2 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hpow : (2 : ℝ) ^ 33 ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp - 1) := by
      have hexp : 2 * MSVAProg.lemmaC4Exp - 1 = 33 := by unfold MSVAProg.lemmaC4Exp; omega
      rw [hexp]
      exact pow_le_pow_left₀ (by norm_num) hΔ2 33
    linarith [show (3 : ℝ) ≤ (2 : ℝ) ^ 33 by norm_num]
  have hhalf := lambda_bound_le_half_n (C_lam := 3) hhand hΔ
    (by decide : 1 ≤ MSVAProg.lemmaC4Exp) hC_le
  have h2lam0R : (2 * (smallDeltaProgLam0 n m Δ : ℝ)) ≤ (n : ℝ) := by linarith
  have h2lam0 : 2 * smallDeltaProgLam0 n m Δ ≤ n := by exact_mod_cast h2lam0R
  exact ⟨hcase2, hlam0_le, h2lam0, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-- **Case 1 consequences (`smallDeltaProgIsCase2 n Δ = false`)**: proves
`n / Real.log n ≤ Δ ^ 36` (`c' = 18`) and `smallDeltaProgLam0 n m Δ ≤ 12 * (m * Real.log n / n)`. -/
theorem case1_of_smallDeltaProgIsCase2_false {n m Δ : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 3 ≤ Δ)
    (hc1 : smallDeltaProgIsCase2 n Δ = false) :
    (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * (MSVAProg.lemmaC4Exp + 1)) ∧
    (smallDeltaProgLam0 n m Δ : ℝ) ≤ 12 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
  have h0 : (n / smallDeltaProgLog n) / Δ ^ (2 * MSVAProg.lemmaC4Exp) = 0 := by
    have hnot : ¬ (1 ≤ (n / smallDeltaProgLog n) / Δ ^ (2 * MSVAProg.lemmaC4Exp)) := by
      simpa [smallDeltaProgIsCase2] using hc1
    exact Nat.eq_zero_of_not_pos fun hpos => hnot hpos
  have hp_pos : 0 < Δ ^ (2 * MSVAProg.lemmaC4Exp) := pow_pos (by omega) _
  have hL_pos : 0 < smallDeltaProgLog n := by have := two_le_smallDeltaProgLog n; omega
  have hlt_div : n / smallDeltaProgLog n < Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
    rw [Nat.div_eq_zero_iff] at h0
    rcases h0 with h0 | hlt
    · omega
    · exact hlt
  have hn_lt : n < smallDeltaProgLog n * Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
    have := (Nat.div_lt_iff_lt_mul hL_pos).mp hlt_div
    linarith
  have hn_ltR : (n : ℝ) < (smallDeltaProgLog n : ℝ) * (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
    exact_mod_cast hn_lt
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hL3 := smallDeltaProgLog_le_three_mul_real_log hn
  have h3_le : (3 : ℝ) * (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) ≤
      (Δ : ℝ) ^ (2 * (MSVAProg.lemmaC4Exp + 1)) := by
    have hΔ3 : (3 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have hexp : 2 * (MSVAProg.lemmaC4Exp + 1) = 2 * MSVAProg.lemmaC4Exp + 2 := by ring
    rw [hexp, pow_add]
    have hpow_nn : (0 : ℝ) ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by positivity
    have hsq : (3 : ℝ) ≤ (Δ : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * (MSVAProg.lemmaC4Exp + 1)) := by
    rw [div_le_iff₀ hlog_pos]
    have hpow_nn : (0 : ℝ) ≤ (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by positivity
    have h1 : (n : ℝ) ≤ (3 * Real.log (n : ℝ)) * (Δ : ℝ) ^ (2 * MSVAProg.lemmaC4Exp) := by
      nlinarith
    nlinarith
  -- Show `smallDeltaProgT1 m Δ ≤ smallDeltaProgT2 n m`, so `lam0 = t2`.
  have ht1_le_t2 : smallDeltaProgT1 m Δ ≤ smallDeltaProgT2 n m := by
    unfold smallDeltaProgT1 smallDeltaProgT2
    have hm_lt : m < (m / n + 1) * n := by
      have h1 := Nat.div_add_mod m n
      have h2 := Nat.mod_lt m (by omega : 0 < n)
      have h3 : (m / n + 1) * n = n * (m / n) + n := by ring
      omega
    have hm_le_prod : m ≤ (m / n + 1) * (smallDeltaProgLog n * Δ ^ (2 * MSVAProg.lemmaC4Exp)) :=
      le_trans hm_lt.le (Nat.mul_le_mul_left _ hn_lt.le)
    have hrew : (m / n + 1) * (smallDeltaProgLog n * Δ ^ (2 * MSVAProg.lemmaC4Exp)) =
        ((m / n + 1) * smallDeltaProgLog n) * Δ ^ (2 * MSVAProg.lemmaC4Exp) := by ring
    rw [hrew] at hm_le_prod
    unfold ceilDiv
    have hlt : m + Δ ^ (2 * MSVAProg.lemmaC4Exp) - 1 <
        ((m / n + 1) * smallDeltaProgLog n + 1) * Δ ^ (2 * MSVAProg.lemmaC4Exp) := by
      have : ((m / n + 1) * smallDeltaProgLog n + 1) * Δ ^ (2 * MSVAProg.lemmaC4Exp) =
          ((m / n + 1) * smallDeltaProgLog n) * Δ ^ (2 * MSVAProg.lemmaC4Exp) +
            Δ ^ (2 * MSVAProg.lemmaC4Exp) := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul hp_pos).mpr hlt
    omega
  have hlam0_eq : smallDeltaProgLam0 n m Δ = smallDeltaProgT2 n m := max_eq_right ht1_le_t2
  have ht2_le : (smallDeltaProgT2 n m : ℝ) ≤ 12 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
    have h1 := smallDeltaProgT2_le_three_mul_m_L_div_n hn hnm
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
    have h2 : (m : ℝ) * (smallDeltaProgLog n : ℝ) / (n : ℝ) ≤
        3 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) := by
      have hrew : 3 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) =
          (m : ℝ) * (3 * Real.log (n : ℝ)) / (n : ℝ) := by ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL3 hm_nn) hn_pos.le
    have hnn : 0 ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
    linarith
  rw [hlam0_eq]
  exact ⟨hcase1, ht2_le⟩

/-- **Deterministic Case 1 batch Vizing cost bound** (for both simple graphs and multigraphs with
`Δ ≤ n`): when `smallDeltaProgIsCase2 n Δ = false`, `lam ≤ smallDeltaProgLam0 n m Δ`, and
`Δ ≤ n`, the batch Vizing cost `C_init * (m + 1) + lam * (C_edge * (Δ + n + 1))` is at most
`(C_init + 2600 * C_edge) * (m * (Nat.log 2 Δ + 1) + 1)`. -/
theorem case1_vizingBatchCost_le {n m Δ lam C_init C_edge : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ3 : 3 ≤ Δ) (hΔn : Δ ≤ n)
    (hc1 : smallDeltaProgIsCase2 n Δ = false)
    (hlam : lam ≤ smallDeltaProgLam0 n m Δ) :
    C_init * (m + 1) + lam * (C_edge * (Δ + n + 1)) ≤
      (C_init + 2600 * C_edge) * (m * (Nat.log 2 Δ + 1) + 1) := by
  obtain ⟨hcase1, hlam0_le⟩ := case1_of_smallDeltaProgIsCase2_false hn hnm hΔ3 hc1
  have hlog_n : Real.log (n : ℝ) ≤ 72 * Real.log (Δ : ℝ) := by
    have h := log_n_le_four_mul_c_mul_log_delta (c := MSVAProg.lemmaC4Exp + 1) hn hcase1
    unfold MSVAProg.lemmaC4Exp at h
    push_cast at h
    linarith
  have hlog_Δ : Real.log (Δ : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := real_log_le_nat_log_succ (by omega)
  have hlamR : (lam : ℝ) ≤ 12 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) :=
    le_trans (by exact_mod_cast hlam) hlam0_le
  have hΔn1 : Δ + n + 1 ≤ 3 * n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hprod_le : (lam : ℝ) * ((Δ + n + 1 : ℕ) : ℝ) ≤
      2600 * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
    have h1 : (lam : ℝ) * ((Δ + n + 1 : ℕ) : ℝ) ≤ (lam : ℝ) * (3 * (n : ℝ)) := by
      have : ((Δ + n + 1 : ℕ) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hΔn1
      exact mul_le_mul_of_nonneg_left this (Nat.cast_nonneg _)
    have h2 : (lam : ℝ) * (3 * (n : ℝ)) ≤ 36 * (m : ℝ) * Real.log (n : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hlamR (by positivity : (0 : ℝ) ≤ 3 * (n : ℝ))
      have hrew : 12 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) * (3 * (n : ℝ)) =
          36 * (m : ℝ) * Real.log (n : ℝ) := by field_simp [hn_pos.ne']; ring
      linarith
    have h3 : 36 * (m : ℝ) * Real.log (n : ℝ) ≤ 2592 * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      have hlog_le : Real.log (n : ℝ) ≤ 72 * ((Nat.log 2 Δ : ℝ) + 1) := by linarith
      nlinarith
    have hnn : (0 : ℝ) ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by positivity
    linarith
  have hprodN : lam * (Δ + n + 1) ≤ 2600 * (m * (Nat.log 2 Δ + 1)) := by
    have : ((lam * (Δ + n + 1) : ℕ) : ℝ) ≤ ((2600 * (m * (Nat.log 2 Δ + 1)) : ℕ) : ℝ) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using hprod_le
    exact_mod_cast this
  have hinit : C_init * (m + 1) ≤ C_init * (m * (Nat.log 2 Δ + 1) + 1) := by
    refine Nat.mul_le_mul_left C_init ?_
    have : m ≤ m * (Nat.log 2 Δ + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos _)
    omega
  have hedge : lam * (C_edge * (Δ + n + 1)) ≤ 2600 * C_edge * (m * (Nat.log 2 Δ + 1) + 1) := by
    have hrew1 : lam * (C_edge * (Δ + n + 1)) = C_edge * (lam * (Δ + n + 1)) := by ring
    have hrew2 : C_edge * (2600 * (m * (Nat.log 2 Δ + 1))) =
        2600 * C_edge * (m * (Nat.log 2 Δ + 1)) := by ring
    have hmul := Nat.mul_le_mul_left C_edge hprodN
    have hadd : 2600 * C_edge * (m * (Nat.log 2 Δ + 1)) ≤
        2600 * C_edge * (m * (Nat.log 2 Δ + 1) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hdist : (C_init + 2600 * C_edge) * (m * (Nat.log 2 Δ + 1) + 1) =
      C_init * (m * (Nat.log 2 Δ + 1) + 1) + 2600 * C_edge * (m * (Nat.log 2 Δ + 1) + 1) := by
    ring
  omega

/-- **Deterministic multigraph `n ≤ Δ` bypass batch Vizing cost bound**:
when `1 ≤ Δ ≤ m`, `n ≤ Δ`, and `lam ≤ ceilDiv m Δ`, the batch Vizing cost
`C_init * (m + 1) + lam * (C_edge * (Δ + n + 1))` is at most `(C_init + 6 * C_edge) * (m + 1)`. -/
theorem bypass_vizingBatchCost_le {n m Δ lam C_init C_edge : ℕ}
    (hΔ : 1 ≤ Δ) (hnΔ : n ≤ Δ) (hΔm : Δ ≤ m) (hlam : lam ≤ ceilDiv m Δ) :
    C_init * (m + 1) + lam * (C_edge * (Δ + n + 1)) ≤
      (C_init + 6 * C_edge) * (m + 1) := by
  have hΔlam : Δ * lam ≤ 2 * m := by
    have h1 := mul_ceilDiv_lt_add (a := m) hΔ
    have h2 := Nat.mul_le_mul_left Δ hlam
    omega
  have hsum : Δ + n + 1 ≤ 3 * Δ := by omega
  have h1 : lam * (C_edge * (Δ + n + 1)) ≤ lam * (C_edge * (3 * Δ)) :=
    Nat.mul_le_mul_left lam (Nat.mul_le_mul_left C_edge hsum)
  have h2 : lam * (C_edge * (3 * Δ)) = 3 * C_edge * (Δ * lam) := by ring
  have h3 : 3 * C_edge * (Δ * lam) ≤ 3 * C_edge * (2 * m) := Nat.mul_le_mul_left _ hΔlam
  have h4 : 3 * C_edge * (2 * m) = 6 * C_edge * m := by ring
  have h5 : 6 * C_edge * m ≤ 6 * C_edge * (m + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)
  have hdist : (C_init + 6 * C_edge) * (m + 1) = C_init * (m + 1) + 6 * C_edge * (m + 1) := by ring
  omega

/-! ### 3. WordRAM procedures (`smallDeltaLogProg`, `smallDeltaLam0Prog`, `smallDeltaIsCase2Prog`) -/

/-- Compute `smallDeltaProgLog n = Nat.log 2 (max n 2) + 1` with zero memory accesses. -/
wram_def smallDeltaLogProg (n) {
  t := n
  if t < 2 {
    t := 2
  }
  lg := 0
  while 1 < t {
    t := t / 2
    lg := lg + 1
  }
  res := lg + 1
  return res
}

def smallDeltaLogSpec (w : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ smallDeltaProgLog n < 2 ^ w ∧ 2 < 2 ^ w⌝
  post n args r := ⌜args = [n] ∧ r = smallDeltaProgLog n⌝

def smallDeltaLogCost (n : ℕ) : ℕ := 25 * Nat.log 2 (max n 2) + 50

private theorem nat_log_two_step' {t : ℕ} (ht : 1 < t) :
    Nat.log 2 (t / 2) + 1 = Nat.log 2 t := by
  have h := Nat.log_div_base 2 t
  have hge : 1 ≤ Nat.log 2 t :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  omega

theorem smallDeltaLogProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some smallDeltaLogProg) :
    MeetsPriv w p f ((smallDeltaLogSpec w).withCost fun n _ => smallDeltaLogCost n) := by
  intro isPriv
  sep_enter n with hlogw hw2
  have hw1 : 1 < 2 ^ w := by omega
  sep_step
  sep_step
  · have hmax : max n 2 = 2 := max_eq_right (by omega)
    sep_step
    sep_step
    sep_while (fun q : ℕ × ℕ =>
      ⟨[n, q.1, q.2, 0], (), 1 ≤ q.1 ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 (max n 2),
        25 * Nat.log 2 q.1 + 20, []⟩) (fun q => q.1) from (2, 0) with ⟨t, lg⟩
    · have hlog_step := nat_log_two_step' hcond_1
      have hlg_lt : lg + 1 < 2 ^ w := by unfold smallDeltaProgLog at hlogw; omega
      sep_run
    · have ht_eq : t = 1 := by omega
      have hlg_eq : lg = Nat.log 2 (max n 2) := by
        rw [ht_eq, Nat.log_one_right] at hinv_1; omega
      have hres_eq : lg + 1 = smallDeltaProgLog n := by rw [hlg_eq]; rfl
      sep_run
    · unfold smallDeltaLogCost; rw [hmax]; omega
  · have hmax : max n 2 = n := max_eq_left hcond
    sep_step
    sep_step
    sep_while (fun q : ℕ × ℕ =>
      ⟨[n, q.1, q.2, 0], (), 1 ≤ q.1 ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 (max n 2),
        25 * Nat.log 2 q.1 + 20, []⟩) (fun q => q.1) from (n, 0) with ⟨t, lg⟩
    · have hlog_step := nat_log_two_step' hcond_1
      have hlg_lt : lg + 1 < 2 ^ w := by unfold smallDeltaProgLog at hlogw; omega
      sep_run
    · have ht_eq : t = 1 := by omega
      have hlg_eq : lg = Nat.log 2 (max n 2) := by
        rw [ht_eq, Nat.log_one_right] at hinv_1; omega
      have hres_eq : lg + 1 = smallDeltaProgLog n := by rw [hlg_eq]; rfl
      sep_run
    · unfold smallDeltaLogCost; rw [hmax]; omega

/-- Compute `smallDeltaProgLam0 n m Δ = max (⌈m / Δ^{34}⌉) ((m / n + 1) * L(n))` without ever
forming `Δ^{34}` or `m * log n`, touching zero memory. -/
wram_def smallDeltaLam0Prog (logP : ℕ) (n, m, Delta) {
  L := logP(n)
  q := m
  for i in 0 .. 34 {
    tmp := q + Delta
    tmp := tmp - 1
    q := tmp / Delta
  }
  qdiv := m / n
  t2 := (qdiv + 1) * L
  if q < t2 {
    return t2
  } else {
    return q
  }
}

def smallDeltaLam0Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (n, m, Δ) args =>
    ⌜args = [n, m, Δ] ∧ 2 ≤ n ∧ 1 ≤ Δ ∧ Δ ≤ m ∧
      2 * m + n + 35 < 2 ^ w⌝
  post := fun (n, m, Δ) args r =>
    ⌜args = [n, m, Δ] ∧ r = smallDeltaProgLam0 n m Δ⌝

def smallDeltaLam0Cost (n : ℕ) : ℕ := 25 * Nat.log 2 (max n 2) + 1600

private theorem ceilDiv_pow_le_m {m Δ k : ℕ} (hΔ : 1 ≤ Δ) : ceilDiv m (Δ ^ k) ≤ m := by
  have hp : 1 ≤ Δ ^ k := Nat.one_le_pow k Δ (by omega)
  by_cases hm : m = 0
  · subst hm; simp
  · unfold ceilDiv
    have hlt : m + Δ ^ k - 1 < (m + 1) * Δ ^ k := by
      have : m * 1 ≤ m * Δ ^ k := Nat.mul_le_mul_left m hp
      have : (m + 1) * Δ ^ k = m * Δ ^ k + Δ ^ k := by ring
      omega
    have := (Nat.div_lt_iff_lt_mul (by omega : 0 < Δ ^ k)).mpr hlt
    omega

theorem smallDeltaLam0Prog_meetsPriv {w : ℕ} {p : Program} {f logP : ℕ}
    (hp : p.procs[f]? = some (smallDeltaLam0Prog logP))
    (hlog : MeetsPriv w p logP ((smallDeltaLogSpec w).withCost fun n _ => smallDeltaLogCost n)) :
    MeetsPriv w p f ((smallDeltaLam0Spec w).withCost fun x _ => smallDeltaLam0Cost x.1) := by
  intro isPriv
  have hlog' := hlog isPriv
  sep_enter ⟨n, m, Δ⟩ with hn2 hΔ1 hΔm hwbd
  have hL_le_n : smallDeltaProgLog n ≤ n := smallDeltaProgLog_le_self hn2
  have hL_lt : smallDeltaProgLog n < 2 ^ w := by omega
  have hw2 : 2 < 2 ^ w := by omega
  have hw34 : 34 < 2 ^ w := by omega
  sep_step from n
  sep_step
  sep_for (fun i (tmp : ℕ) =>
    ⟨[n, m, Δ, smallDeltaProgLog n, ceilDiv m (Δ ^ i), i, tmp, 0, 0], (),
      i ≤ 34, 30 * (34 - i) + 40, []⟩) with tmp
  · have hq_le : ceilDiv m (Δ ^ i) ≤ m := ceilDiv_pow_le_m hΔ1
    have hstep : (ceilDiv m (Δ ^ i) + Δ - 1) / Δ = ceilDiv m (Δ ^ (i + 1)) := by
      change ceilDiv (ceilDiv m (Δ ^ i)) Δ = ceilDiv m (Δ ^ (i + 1))
      rw [ceilDiv_ceilDiv (a := m) (Nat.one_le_pow i Δ (by omega)) hΔ1, ← pow_succ]
    sep_run
  · have ht2_le : smallDeltaProgT2 n m ≤ m + n := smallDeltaProgT2_le_m_add_n hn2
    have hqdiv_le : m / n ≤ m := Nat.div_le_self m n
    have ht2_eq : (m / n + 1) * smallDeltaProgLog n = smallDeltaProgT2 n m := rfl
    have ht1_eq : ceilDiv m (Δ ^ 34) = smallDeltaProgT1 m Δ := rfl
    sep_step
    sep_step
    sep_step
    · sep_run
      rw [ht2, ht2_eq, ht1_eq] at hcond
      rw [ht2, ht2_eq]
      unfold smallDeltaProgLam0
      exact (max_eq_right hcond.le).symm
    · sep_run
      rw [ht2, ht2_eq, ht1_eq] at hcond
      rw [ht1_eq]
      unfold smallDeltaProgLam0
      exact (max_eq_left hcond).symm
  · unfold smallDeltaLam0Cost smallDeltaLogCost; omega
  · simp [ceilDiv]

/-- Compute `smallDeltaProgIsCase2 n Δ` (`1` if `Δ^{34} ≤ ⌊n / L(n)⌋`, else `0`) without ever
forming `Δ^{34}`, touching zero memory. -/
wram_def smallDeltaIsCase2Prog (logP : ℕ) (n, Δ) {
  L := logP(n)
  q := n / L
  for i in 0 .. 34 {
    q := q / Δ
  }
  if 0 < q {
    return 1
  } else {
    return 0
  }
}

def smallDeltaIsCase2Spec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (n, Δ) args =>
    ⌜args = [n, Δ] ∧ 2 ≤ n ∧ 1 ≤ Δ ∧ n + 35 < 2 ^ w ∧ Δ < 2 ^ w⌝
  post := fun (n, Δ) args r =>
    ⌜args = [n, Δ] ∧ r = if smallDeltaProgIsCase2 n Δ then 1 else 0⌝

def smallDeltaIsCase2Cost (n : ℕ) : ℕ := 25 * Nat.log 2 (max n 2) + 1500

theorem smallDeltaIsCase2Prog_meetsPriv {w : ℕ} {p : Program} {f logP : ℕ}
    (hp : p.procs[f]? = some (smallDeltaIsCase2Prog logP))
    (hlog : MeetsPriv w p logP ((smallDeltaLogSpec w).withCost fun n _ => smallDeltaLogCost n)) :
    MeetsPriv w p f ((smallDeltaIsCase2Spec w).withCost fun x _ => smallDeltaIsCase2Cost x.1) := by
  intro isPriv
  have hlog' := hlog isPriv
  sep_enter ⟨n, Δ⟩ with hn2 hΔ1 hnw hΔw
  have hL_le_n : smallDeltaProgLog n ≤ n := smallDeltaProgLog_le_self hn2
  have hL_pos : 0 < smallDeltaProgLog n := by have := two_le_smallDeltaProgLog n; omega
  sep_step from n
  sep_step
  sep_for fun i =>
    ⟨[n, Δ, smallDeltaProgLog n, (n / smallDeltaProgLog n) / Δ ^ i, i], (),
      i ≤ 34, 25 * (34 - i) + 30, []⟩
  · have hq_le : (n / smallDeltaProgLog n) / Δ ^ i ≤ n :=
      le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _)
    have hstep : ((n / smallDeltaProgLog n) / Δ ^ i) / Δ =
        (n / smallDeltaProgLog n) / Δ ^ (i + 1) := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ]
    sep_run
  · sep_step
    · have htrue : smallDeltaProgIsCase2 n Δ = true := by
        unfold smallDeltaProgIsCase2 MSVAProg.lemmaC4Exp
        simp only [decide_eq_true_eq]
        change 1 ≤ (n / smallDeltaProgLog n) / Δ ^ 34
        omega
      sep_run
    · have hfalse : smallDeltaProgIsCase2 n Δ = false := by
        unfold smallDeltaProgIsCase2 MSVAProg.lemmaC4Exp
        simp only [decide_eq_false_iff_not]
        change ¬ (1 ≤ (n / smallDeltaProgLog n) / Δ ^ 34)
        omega
      sep_run
  · unfold smallDeltaIsCase2Cost smallDeltaLogCost; omega

end Vizing.AppCProg
