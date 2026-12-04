module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Probability.Process.Filtration
public import Vizing.Final.ExtendToArith
public import Vizing.Prob.Domination
public import Vizing.SmallDelta.ExpectSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursion-tree arithmetic and concentration parameters for `Euler-Color` (Lemma 10.4)

This file proves the analysis-only degree-bound recurrence, recursion depth bounds, uncolored-edge
counts, subproblem parameters `(α_H, β_H)`, Proposition 10.3 tree-sum arithmetic via stochastic
domination (`Vizing.proposition_10_3_of_condTail`), and high-probability corollaries for
`Euler-Color` (Lemma 10.4, `logn.tex:112-148`) of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `deltaHat`: analysis-only degree upper bound at depth `d`, `Δ̂₀ = Δ`, `Δ̂_{d+1} = ⌊Δ̂_d / 2⌋ + 1`,
  with the exact closed form `deltaHat Δ d = (Δ - 2) / 2 ^ d + 2` for `Δ ≥ 2`.
* `eulerExactDepth`: exact upper bound `Nat.log 2 (Δ - 2) + 1` (for `Δ ≥ 3`) on the recursion
  depth, proved to satisfy `eulerExactDepth Δ ≤ Nat.clog 2 Δ`,
  `Real.log Δ / Real.log 2 ≤ 2 * eulerExactDepth Δ`,
  `eulerExactDepth (Δ / 2 + 1) + 1 = eulerExactDepth Δ`, and
  `∑_{j < D} 2 ^ j * deltaHat Δ j ≤ 3 * D * Δ`.
* `euler_uncolored_bound`: pure `ℕ` proof that at an internal node `H` (`Δ ≥ 3`) split into
  `H₁, H₂` with `Δ(Hᵢ) ≤ ⌊Δ / 2⌋ + 1` and `Δ ≤ Δ(H₁) + Δ(H₂)`, every non-base child satisfies
  `3 * Δ ≤ 8 * Δ(Hᵢ)`, combining children and uncoloring the `s ≤ 3` smallest color classes leaves
  at most `7 * ⌈m / Δ⌉` uncolored edges.
* `eulerConstC4`, `eulerAlpha`, `eulerBeta`, `eulerT0`: per-subproblem parameters
  `α_H = C₄ · m(H)` and `β_H = ⌈m(H) / Δ(H)⌉ / 200` (matching `logn.tex:134`) with
  `2 * T₀(H) ≤ α_H`, `β_H / (2 α_H) ≥ 1 / (400 C₄ Δ)`, `α_H / β_H ≤ 200 C₄ Δ(H)`,
  Proposition 10.3 arithmetic `euler_prop10_3_arith`, and the tail theorem `lemma_10_4_tail`
  proved by stochastic domination by independent shifted exponentials followed by Proposition 10.3
  for independent variables (`Vizing.proposition_10_3_of_condTail`).
* `lemma_10_4_general_whp_arith` (for Theorem 1.1: `O(d · m log n)` w.h.p. for all simple graphs)
  and `lemma_10_4_no_isolated_whp_arith` (for Corollary C.1: `O(d · m log Δ)` w.h.p. when
  `n ≤ 2 m`). (The paper's "(exactly) `m / Δ`" uncolored edges at `logn.tex:113` is formalized as
  at most `⌈m / Δ⌉`.)

**For WordRAM program proofs:** `lemma_10_4_tail` accepts arbitrary program constants `(C4, Tdet, α, β)`
for `ℝ`-valued costs. For `ℝ≥0∞`-valued program runtimes `costOf` (infinite on a null set), use
`lemma_10_4_tail_ennreal` in `Vizing/Final/ProgramCompositions.lean` together with
`lemma_10_4_general_whp_arith` (for Theorem 1.1) or `lemma_10_4_no_isolated_whp_arith_all` (for
Corollary C.1).

Departure from the paper:
1. `logn.tex:118` claims Euler partition gives `Δ(Gᵢ) ≤ ⌈Δ / 2⌉`, which fails on odd-edge
   even-degree graphs such as `K₃`. We recurse on each `Gᵢ` with its own `Δ(Gᵢ) ≤ ⌊Δ / 2⌋ + 1`,
   stop at `Δ(H) ≤ 2`, uncolor the `s ≤ 3` smallest classes, and use `Δ̂_d` only in the depth and
   level-sum analysis. See `corrections/paper.md`, "The Euler partition, the degree bound".
2. `logn.tex:112-115, 145-146` claims the failure probability `exp(-Θ(m log Δ / Δ))` is always
   `1 / poly(n)`, which fails when `m` is small next to `n`. We expose the parameterized tail bound
   `exp(-δ m log₂ Δ / (200 Δ))`, which yields `O(d m log n)` w.h.p. for all graphs (Theorem 1.1)
   and `O(d m log Δ)` w.h.p. when `n ≤ 2 m` (Corollary C.1). See `corrections/paper.md`,
   "Lemma 10.4, small `m`".
3. `logn.tex:125-135` applies Proposition 10.3 to the subproblem runtimes `X₁, …, X_k` as if they
   were independent, whereas parent calls depend on child colorings. Using the paper's domination
   argument from Lemma C.4 (`small-delta.tex:93-94`), `lemma_10_4_tail` dominates `∑ X_i` by
   independent shifted exponentials and applies independent Proposition 10.3 via
   `Vizing.proposition_10_3_of_condTail`. See `corrections/paper.md`, "Lemma 10.4, independence".
-/

public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Analysis-only degree-bound recurrence `deltaHat` and recursion depth -/

/-- Analysis-only degree upper bound at depth `d` of the Euler-partition recursion:
`Δ̂₀ = Δ`, `Δ̂_{d+1} = ⌊Δ̂_d / 2⌋ + 1`. -/
@[expose] def deltaHat (Δ : ℕ) : ℕ → ℕ
  | 0 => Δ
  | d + 1 => deltaHat Δ d / 2 + 1

@[simp]
theorem deltaHat_zero (Δ : ℕ) : deltaHat Δ 0 = Δ := rfl

@[simp]
theorem deltaHat_succ (Δ d : ℕ) : deltaHat Δ (d + 1) = deltaHat Δ d / 2 + 1 := rfl

theorem deltaHat_shift (Δ d : ℕ) : deltaHat (Δ / 2 + 1) d = deltaHat Δ (d + 1) := by
  induction d with
  | zero => rfl
  | succ k ih => simp only [deltaHat_succ, ih]

/-- Exact closed form of `deltaHat`: for `Δ ≥ 2`, `deltaHat Δ d = (Δ - 2) / 2 ^ d + 2`. -/
theorem deltaHat_eq {Δ : ℕ} (hΔ : 2 ≤ Δ) (d : ℕ) :
    deltaHat Δ d = (Δ - 2) / 2 ^ d + 2 := by
  induction d with
  | zero => simp [deltaHat]; omega
  | succ k ih =>
    rw [deltaHat_succ, ih]
    have hdiv : ((Δ - 2) / 2 ^ k + 2) / 2 = (Δ - 2) / 2 ^ k / 2 + 1 := by omega
    rw [hdiv, Nat.div_div_eq_div_mul, ← pow_succ]

theorem deltaHat_le_self {Δ : ℕ} (hΔ : 2 ≤ Δ) (d : ℕ) : deltaHat Δ d ≤ Δ := by
  rw [deltaHat_eq hΔ]
  have : (Δ - 2) / 2 ^ d ≤ Δ - 2 := Nat.div_le_self _ _
  omega

theorem deltaHat_step_lt {Δ : ℕ} (hΔ : 3 ≤ Δ) : Δ / 2 + 1 < Δ := by omega

theorem deltaHat_step_ge_two {Δ : ℕ} (hΔ : 2 ≤ Δ) : 2 ≤ Δ / 2 + 1 := by omega

/-- Exact number of recursive levels before `deltaHat Δ d` reaches `≤ 2`:
`0` if `Δ ≤ 2`, and `Nat.log 2 (Δ - 2) + 1` if `Δ ≥ 3`. -/
@[expose] def eulerExactDepth (Δ : ℕ) : ℕ :=
  if Δ ≤ 2 then 0 else Nat.log 2 (Δ - 2) + 1

theorem eulerExactDepth_of_le_two {Δ : ℕ} (hΔ : Δ ≤ 2) : eulerExactDepth Δ = 0 := by
  simp [eulerExactDepth, hΔ]

theorem eulerExactDepth_pos {Δ : ℕ} (hΔ : 3 ≤ Δ) : 1 ≤ eulerExactDepth Δ := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  simp [eulerExactDepth, hnot]

/-- Exact step identity for `eulerExactDepth`: for `Δ ≥ 3`,
`eulerExactDepth (Δ / 2 + 1) + 1 = eulerExactDepth Δ`. -/
theorem eulerExactDepth_step {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    eulerExactDepth (Δ / 2 + 1) + 1 = eulerExactDepth Δ := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  by_cases h3 : Δ = 3
  · subst h3
    simp [eulerExactDepth]
  · have h4 : 4 ≤ Δ := by omega
    have hnot' : ¬ (Δ / 2 + 1 ≤ 2) := by omega
    simp only [eulerExactDepth, hnot, hnot', ↓reduceIte]
    have hsub : Δ / 2 + 1 - 2 = (Δ - 2) / 2 := by omega
    rw [hsub]
    have hlog : Nat.log 2 ((Δ - 2) / 2) + 1 = Nat.log 2 (Δ - 2) := by
      have hge2 : 2 ≤ Δ - 2 := by omega
      have h := Nat.log_of_one_lt_of_le (by omega : 1 < 2) hge2
      omega
    omega

/-- At every depth `d < eulerExactDepth Δ`, `3 ≤ deltaHat Δ d`. -/
theorem three_le_deltaHat_of_lt_exactDepth {Δ d : ℕ} (hd : d < eulerExactDepth Δ) :
    3 ≤ deltaHat Δ d := by
  have hΔ : 3 ≤ Δ := by
    by_contra h
    have h0 := eulerExactDepth_of_le_two (by omega : Δ ≤ 2)
    omega
  have hnot : ¬ (Δ ≤ 2) := by omega
  simp only [eulerExactDepth, hnot, ↓reduceIte] at hd
  rw [deltaHat_eq (by omega)]
  have hpow : 2 ^ d ≤ Δ - 2 := by
    calc 2 ^ d ≤ 2 ^ Nat.log 2 (Δ - 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ Δ - 2 := Nat.pow_log_le_self 2 (by omega)
  have hdiv : 1 ≤ (Δ - 2) / 2 ^ d :=
    (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega : 0 < 2))).mpr (by simpa using hpow)
  omega

/-- At depth `d = eulerExactDepth Δ`, `deltaHat Δ d ≤ 2` (hits the base case). -/
theorem deltaHat_exactDepth_le_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    deltaHat Δ (eulerExactDepth Δ) ≤ 2 := by
  by_cases h2 : Δ ≤ 2
  · rw [eulerExactDepth_of_le_two h2, deltaHat_zero]; exact h2
  · have hnot : ¬ (Δ ≤ 2) := h2
    simp only [eulerExactDepth, hnot, ↓reduceIte]
    rw [deltaHat_eq hΔ]
    have hlt : Δ - 2 < 2 ^ (Nat.log 2 (Δ - 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (Δ - 2)
    have hzero : (Δ - 2) / 2 ^ (Nat.log 2 (Δ - 2) + 1) = 0 := Nat.div_eq_of_lt hlt
    omega

/-- Upper bound `eulerExactDepth Δ ≤ ⌈log₂ Δ⌉ = Nat.clog 2 Δ`. -/
theorem eulerExactDepth_le_clog {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    eulerExactDepth Δ ≤ Nat.clog 2 Δ := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  simp only [eulerExactDepth, hnot, ↓reduceIte]
  have hpow : 2 ^ Nat.log 2 (Δ - 2) ≤ Δ - 2 := Nat.pow_log_le_self 2 (by omega)
  have hlt : 2 ^ Nat.log 2 (Δ - 2) < Δ := by omega
  have hlt_clog : Nat.log 2 (Δ - 2) < Nat.clog 2 Δ := by
    by_contra hge
    have hle : Nat.clog 2 Δ ≤ Nat.log 2 (Δ - 2) := by omega
    have h1 : Δ ≤ 2 ^ Nat.clog 2 Δ := Nat.le_pow_clog (by omega) Δ
    have h2 : 2 ^ Nat.clog 2 Δ ≤ 2 ^ Nat.log 2 (Δ - 2) := Nat.pow_le_pow_right (by omega) hle
    omega
  omega

/-- Also `deltaHat Δ (Nat.clog 2 Δ) ≤ 2`. -/
theorem deltaHat_clog_le_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    deltaHat Δ (Nat.clog 2 Δ) ≤ 2 := by
  rw [deltaHat_eq hΔ]
  have hle : Δ ≤ 2 ^ Nat.clog 2 Δ := Nat.le_pow_clog (by omega) Δ
  have hlt : Δ - 2 < 2 ^ Nat.clog 2 Δ := by omega
  have h0 : (Δ - 2) / 2 ^ Nat.clog 2 Δ = 0 := Nat.div_eq_of_lt hlt
  omega

/-- Power bound: for `Δ ≥ 3`, `2 ^ eulerExactDepth Δ ≤ 2 * (Δ - 2)`. -/
theorem two_pow_eulerExactDepth_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    2 ^ eulerExactDepth Δ ≤ 2 * (Δ - 2) := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  simp only [eulerExactDepth, hnot, ↓reduceIte]
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

/-- Lower bound comparing `eulerExactDepth Δ` to `log₂ Δ`:
for every `Δ ≥ 3`, `Real.log Δ / Real.log 2 ≤ 2 * eulerExactDepth Δ`. -/
theorem log2_le_two_mul_eulerExactDepth {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    Real.log (Δ : ℝ) / Real.log 2 ≤ 2 * (eulerExactDepth Δ : ℝ) := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  set D := eulerExactDepth Δ
  have hgt : Δ - 2 < 2 ^ D := by
    dsimp only [D, eulerExactDepth]
    simp only [hnot, ↓reduceIte]
    exact Nat.lt_pow_succ_log_self (by omega) (Δ - 2)
  have hge : Δ - 1 ≤ 2 ^ D := by omega
  have hsq : Δ ≤ (2 ^ D) ^ 2 := by
    have h1 : Δ ≤ (Δ - 1) * (Δ - 1) := by
      have : (Δ - 1) * (Δ - 1) = (Δ - 3) * (Δ - 3) + 4 * (Δ - 3) + 4 := by
        zify [show 1 ≤ Δ by omega, show 3 ≤ Δ by omega]; ring
      omega
    have h2 : (Δ - 1) * (Δ - 1) ≤ 2 ^ D * 2 ^ D := Nat.mul_le_mul hge hge
    rw [sq]; exact le_trans h1 h2
  have hpow2 : Δ ≤ 2 ^ (2 * D) := by
    have : (2 ^ D) ^ 2 = 2 ^ (2 * D) := by rw [← pow_mul, Nat.mul_comm]
    rwa [← this]
  have hpowR : (Δ : ℝ) ≤ (2 : ℝ) ^ (2 * D) := by exact_mod_cast hpow2
  have hΔpos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog := Real.log_le_log hΔpos hpowR
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at hlog
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlog2_pos]
  linarith

/-- Upper bound `eulerExactDepth Δ ≤ Real.log Δ / Real.log 2 + 1` for `Δ ≥ 3`. -/
theorem eulerExactDepth_le_log2_add_one {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    (eulerExactDepth Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 + 1 := by
  have hnot : ¬ (Δ ≤ 2) := by omega
  simp only [eulerExactDepth, hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one]
  have hle : Nat.log 2 (Δ - 2) ≤ Nat.log 2 Δ := Nat.log_mono_right (by omega)
  have hbridge := log_two_mul_nat_log_le_real_log (k := Δ) (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnat : (Nat.log 2 (Δ - 2) : ℝ) ≤ (Nat.log 2 Δ : ℝ) := by exact_mod_cast hle
  have hdiv : (Nat.log 2 Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2_pos, mul_comm]; exact hbridge
  linarith

/-- Level sum bound: for `Δ ≥ 3` and every `j < eulerExactDepth Δ`,
`2 ^ j * deltaHat Δ j ≤ 3 * Δ`. -/
theorem level_deltaHat_le_three_mul {Δ j : ℕ} (hΔ : 3 ≤ Δ) (hj : j < eulerExactDepth Δ) :
    2 ^ j * deltaHat Δ j ≤ 3 * Δ := by
  rw [deltaHat_eq (by omega)]
  have hmul : 2 ^ j * ((Δ - 2) / 2 ^ j + 2) = 2 ^ j * ((Δ - 2) / 2 ^ j) + 2 ^ (j + 1) := by
    rw [Nat.mul_add, pow_succ, Nat.mul_comm (2 ^ j) 2]
  rw [hmul]
  have h1 : 2 ^ j * ((Δ - 2) / 2 ^ j) ≤ Δ - 2 := Nat.mul_div_le (Δ - 2) (2 ^ j)
  have h2 : 2 ^ (j + 1) ≤ 2 ^ eulerExactDepth Δ := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : 2 ^ eulerExactDepth Δ ≤ 2 * (Δ - 2) := two_pow_eulerExactDepth_le hΔ
  omega

/-- Sum of `2 ^ j * deltaHat Δ j` over all internal levels `j < eulerExactDepth Δ` is at most
`3 * eulerExactDepth Δ * Δ`. -/
theorem sum_level_deltaHat_le {Δ : ℕ} (hΔ : 3 ≤ Δ) :
    ∑ j ∈ Finset.range (eulerExactDepth Δ), 2 ^ j * deltaHat Δ j ≤
      3 * eulerExactDepth Δ * Δ := by
  calc ∑ j ∈ Finset.range (eulerExactDepth Δ), 2 ^ j * deltaHat Δ j
      ≤ ∑ _j ∈ Finset.range (eulerExactDepth Δ), 3 * Δ :=
        Finset.sum_le_sum fun j hj => level_deltaHat_le_three_mul hΔ (Finset.mem_range.mp hj)
    _ = eulerExactDepth Δ * (3 * Δ) := by simp
    _ = 3 * eulerExactDepth Δ * Δ := by ring

/-! ### Uncolored-edge arithmetic at an internal node of `Euler-Color` -/

/-- Automatic lower bound on a non-base child's maximum degree: if `Δ ≤ Δ₁ + Δ₂` and
`Δ₂ ≤ ⌊Δ / 2⌋ + 1`, then `Δ₁ ≥ ⌈Δ / 2⌉ - 1`, and whenever `3 ≤ Δ₁` we have `3 * Δ ≤ 8 * Δ₁`. -/
theorem child_maxDeg_lower_bound {Δ Δ₁ Δ₂ : ℕ}
    (hsum : Δ ≤ Δ₁ + Δ₂) (h₂ : Δ₂ ≤ Δ / 2 + 1) (h₁ : 3 ≤ Δ₁) :
    3 * Δ ≤ 8 * Δ₁ := by
  omega

/-- **Uncolored-edge count before `Extend-To` (general palette, covering both Lemma 10.4 and
Lemma A.10):**
at an internal node `H` with `3 ≤ Δ`, `1 ≤ m`, `m₁ + m₂ = m`, `Δ₁, Δ₂ ≤ ⌊Δ / 2⌋ + 1`,
`Δ ≤ Δ₁ + Δ₂`, combined palette size `K ≥ Δ` and target palette size `target ≤ K` with
`K - target ≤ 3` (covering both simple graphs `K = Δ₁ + Δ₂ + 2, target = Δ + 1` and multigraphs
`K = Δ₁ + μ₁ + Δ₂ + μ₂, target = Δ + μ`), child uncolored counts `u₁, u₂` (`0` for base children
`Δᵢ ≤ 2`, at most `⌈mᵢ / Δᵢ⌉` otherwise), and dropped edges `u_drop` satisfying
`K * u_drop ≤ (K - target) * m`:
1. Inherited uncolored edges from children: `u₁ + u₂ ≤ 4 * ⌈m / Δ⌉`.
2. Uncolored edges from the `K - target ≤ 3` smallest color classes: `u_drop ≤ 3 * ⌈m / Δ⌉`.
3. Total uncolored edges before `Extend-To`: `u₁ + u₂ + u_drop ≤ 7 * ⌈m / Δ⌉`. -/
theorem euler_uncolored_bound_of_palette {m m₁ m₂ Δ Δ₁ Δ₂ K target u₁ u₂ u_drop : ℕ}
    (hm : 1 ≤ m) (hΔ : 3 ≤ Δ) (hm_sum : m₁ + m₂ = m)
    (hΔ_sum : Δ ≤ Δ₁ + Δ₂) (hΔ₁ : Δ₁ ≤ Δ / 2 + 1) (hΔ₂ : Δ₂ ≤ Δ / 2 + 1)
    (hK_ge : Δ ≤ K) (hsub_le : K - target ≤ 3)
    (hu₁_base : Δ₁ ≤ 2 → u₁ = 0) (hu₁_rec : 3 ≤ Δ₁ → u₁ ≤ ceilDiv m₁ Δ₁)
    (hu₂_base : Δ₂ ≤ 2 → u₂ = 0) (hu₂_rec : 3 ≤ Δ₂ → u₂ ≤ ceilDiv m₂ Δ₂)
    (hdrop : K * u_drop ≤ (K - target) * m) :
    u₁ + u₂ ≤ 4 * ceilDiv m Δ ∧
    u_drop ≤ 3 * ceilDiv m Δ ∧
    u₁ + u₂ + u_drop ≤ 7 * ceilDiv m Δ := by
  have hlam0_pos : 1 ≤ ceilDiv m Δ := ceilDiv_pos hm (by omega)
  have hm_le : m ≤ Δ * ceilDiv m Δ := le_mul_ceilDiv (by omega)
  -- Helper per child: `q_i := u_i - 1` satisfies `u_i ≤ q_i + 1` and `3 * Δ * q_i ≤ 8 * m_i`
  have hchild : ∀ {mi Δi Δj ui : ℕ},
      Δ ≤ Δi + Δj → Δj ≤ Δ / 2 + 1 →
      (Δi ≤ 2 → ui = 0) → (3 ≤ Δi → ui ≤ ceilDiv mi Δi) →
      3 * Δ * (ui - 1) ≤ 8 * mi := by
    intro mi Δi Δj ui hsum' hj hb hr
    by_cases h2 : Δi ≤ 2
    · rw [hb h2]; simp
    · have h3 : 3 ≤ Δi := by omega
      have hlb : 3 * Δ ≤ 8 * Δi := child_maxDeg_lower_bound hsum' hj h3
      have hceil : ui ≤ mi / Δi + 1 := le_trans (hr h3) (ceilDiv_le_div_add_one mi Δi)
      have hsub : ui - 1 ≤ mi / Δi := Nat.sub_le_of_le_add hceil
      calc 3 * Δ * (ui - 1)
          ≤ 8 * Δi * (ui - 1) := Nat.mul_le_mul_right _ hlb
        _ = 8 * (Δi * (ui - 1)) := by ring
        _ ≤ 8 * (Δi * (mi / Δi)) := Nat.mul_le_mul_left 8 (Nat.mul_le_mul_left Δi hsub)
        _ ≤ 8 * mi := Nat.mul_le_mul_left 8 (Nat.mul_div_le mi Δi)
  have hq1 := hchild hΔ_sum hΔ₂ hu₁_base hu₁_rec
  have hq2 := hchild (by omega : Δ ≤ Δ₂ + Δ₁) hΔ₁ hu₂_base hu₂_rec
  -- Part 1: inherited uncolored edges `≤ 4 * ceilDiv m Δ`
  have h1 : u₁ + u₂ ≤ 4 * ceilDiv m Δ := by
    have hq_sum : 3 * Δ * ((u₁ - 1) + (u₂ - 1)) ≤ 8 * (Δ * ceilDiv m Δ) := by
      have hadd : 3 * Δ * ((u₁ - 1) + (u₂ - 1)) = 3 * Δ * (u₁ - 1) + 3 * Δ * (u₂ - 1) :=
        Nat.mul_add _ _ _
      have h8m : 8 * m ≤ 8 * (Δ * ceilDiv m Δ) := Nat.mul_le_mul_left 8 hm_le
      omega
    have hq_div : 3 * ((u₁ - 1) + (u₂ - 1)) ≤ 8 * ceilDiv m Δ := by
      have hrew1 : 3 * Δ * ((u₁ - 1) + (u₂ - 1)) = Δ * (3 * ((u₁ - 1) + (u₂ - 1))) := by ring
      have hrew2 : 8 * (Δ * ceilDiv m Δ) = Δ * (8 * ceilDiv m Δ) := by ring
      rw [hrew1, hrew2] at hq_sum
      exact Nat.le_of_mul_le_mul_left hq_sum (by omega : 0 < Δ)
    omega
  -- Part 2: dropped color classes `≤ 3 * ceilDiv m Δ`
  have h2 : u_drop ≤ 3 * ceilDiv m Δ := by
    have hΔ_udrop : Δ * u_drop ≤ 3 * m := by
      calc Δ * u_drop ≤ K * u_drop := Nat.mul_le_mul_right u_drop hK_ge
        _ ≤ (K - target) * m := hdrop
        _ ≤ 3 * m := Nat.mul_le_mul_right m hsub_le
    have hbound : Δ * u_drop ≤ Δ * (3 * ceilDiv m Δ) := by
      calc Δ * u_drop ≤ 3 * m := hΔ_udrop
        _ ≤ 3 * (Δ * ceilDiv m Δ) := Nat.mul_le_mul_left 3 hm_le
        _ = Δ * (3 * ceilDiv m Δ) := by ring
    exact Nat.le_of_mul_le_mul_left hbound (by omega : 0 < Δ)
  exact ⟨h1, h2, by omega⟩

/-- **Uncolored-edge count before `Extend-To` (`logn.tex:119-121`):**
simple-graph specialization (`K = Δ₁ + Δ₂ + 2`, `target = Δ + 1`) of
`euler_uncolored_bound_of_palette`. -/
theorem euler_uncolored_bound {m m₁ m₂ Δ Δ₁ Δ₂ u₁ u₂ u_drop : ℕ}
    (hm : 1 ≤ m) (hΔ : 3 ≤ Δ) (hm_sum : m₁ + m₂ = m)
    (hΔ_sum : Δ ≤ Δ₁ + Δ₂) (hΔ₁ : Δ₁ ≤ Δ / 2 + 1) (hΔ₂ : Δ₂ ≤ Δ / 2 + 1)
    (hu₁_base : Δ₁ ≤ 2 → u₁ = 0) (hu₁_rec : 3 ≤ Δ₁ → u₁ ≤ ceilDiv m₁ Δ₁)
    (hu₂_base : Δ₂ ≤ 2 → u₂ = 0) (hu₂_rec : 3 ≤ Δ₂ → u₂ ≤ ceilDiv m₂ Δ₂)
    (hdrop : (Δ₁ + Δ₂ + 2) * u_drop ≤ (Δ₁ + Δ₂ + 2 - (Δ + 1)) * m) :
    u₁ + u₂ ≤ 4 * ceilDiv m Δ ∧
    u_drop ≤ 3 * ceilDiv m Δ ∧
    u₁ + u₂ + u_drop ≤ 7 * ceilDiv m Δ :=
  euler_uncolored_bound_of_palette hm hΔ hm_sum hΔ_sum hΔ₁ hΔ₂ (by omega) (by omega)
    hu₁_base hu₁_rec hu₂_base hu₂_rec hdrop

/-! ### Per-subproblem parameters `α_H = C₄ · m(H)`, `β_H = ⌈m(H) / Δ(H)⌉ / 200` -/

/-- Explicit constant `C₄ := 42 * extendToConstGen cufDenom D_dec constCuf constUf` such that at
every internal subproblem `H` (`Δ(H) ≤ m(H)`, `λ(H) ≤ 7 * λ₀(H)`), `2 * T₀(H) ≤ C₄ * m(H)`. -/
@[expose] def eulerConstC4Gen (cufDenom D_dec constCuf constUf : ℕ) : ℕ :=
  42 * extendToConstGen cufDenom D_dec constCuf constUf

/-- Explicit constant `C₄ := 42 * extendToConst D_dec constCuf constUf` at `cufDenom = 18`. -/
@[expose] def eulerConstC4 (D_dec constCuf constUf : ℕ) : ℕ :=
  eulerConstC4Gen 18 D_dec constCuf constUf

theorem eulerConstC4Gen_pos {cufDenom D_dec constCuf constUf : ℕ} (hD : 2 ≤ D_dec) :
    1 ≤ eulerConstC4Gen cufDenom D_dec constCuf constUf := by
  unfold eulerConstC4Gen
  have := extendToConstGen_pos (cufDenom := cufDenom) (D_dec := D_dec)
    (constCuf := constCuf) (constUf := constUf) hD
  omega

theorem eulerConstC4_pos {D_dec constCuf constUf : ℕ} (hD : 2 ≤ D_dec) :
    1 ≤ eulerConstC4 D_dec constCuf constUf :=
  eulerConstC4Gen_pos hD

/-- Parameter `α_H := C₄ * m(H)` for Proposition 10.3 in Lemma 10.4 (`logn.tex:134`). -/
@[expose] def eulerAlpha (C4 mH : ℕ) : ℝ :=
  (C4 : ℝ) * (mH : ℝ)

/-- Parameter `β_H := ⌈m(H) / Δ(H)⌉ / 200` for Proposition 10.3 in Lemma 10.4 (`logn.tex:134`). -/
@[expose] noncomputable def eulerBeta (mH ΔH : ℕ) : ℝ :=
  (ceilDiv mH ΔH : ℝ) / 200

/-- Bound `2 * T₀(H) ≤ α_H` at every internal subproblem `H` with `1 ≤ Δ(H) ≤ m(H)` and
`λ(H) ≤ 7 * ⌈m(H) / Δ(H)⌉`, for any `Construct-U-Fans` denominator `cufDenom`. -/
theorem euler_two_T0_le_alpha_gen {cufDenom D_dec constCuf constUf mH ΔH lam : ℕ}
    (hD : 2 ≤ D_dec) (hΔ : 1 ≤ ΔH) (hΔm : ΔH ≤ mH)
    (hlam_lo : ceilDiv mH ΔH ≤ lam) (hlam_hi : lam ≤ 7 * ceilDiv mH ΔH) :
    2 * extendToT0Gen cufDenom D_dec constCuf constUf mH ΔH lam (ceilDiv mH ΔH) ≤
      eulerAlpha (eulerConstC4Gen cufDenom D_dec constCuf constUf) mH := by
  set lam0 := ceilDiv mH ΔH
  have hm : 1 ≤ mH := le_trans hΔ hΔm
  have hlam0_pos : 1 ≤ lam0 := ceilDiv_pos hm hΔ
  have hT0 := extendToT0Gen_le_linear_log (cufDenom := cufDenom) (D_dec := D_dec)
    (constCuf := constCuf) (constUf := constUf) (m := mH) (Δ := ΔH) hD hlam0_pos hlam_lo
  have hlam0_posR : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
  have hratio_le7 : (lam : ℝ) / (lam0 : ℝ) ≤ 7 := by
    rw [div_le_iff₀ hlam0_posR]
    exact_mod_cast hlam_hi
  have hratio_pos : (0 : ℝ) < (lam : ℝ) / (lam0 : ℝ) := by
    have : (1 : ℝ) ≤ (lam : ℝ) / (lam0 : ℝ) := (one_le_div hlam0_posR).mpr (by exact_mod_cast hlam_lo)
    linarith
  have hlog_le6 : Real.log ((lam : ℝ) / (lam0 : ℝ)) ≤ 6 := by
    have h1 := Real.log_le_sub_one_of_pos hratio_pos
    linarith
  have hΔlam0 : ΔH * lam0 ≤ 2 * mH := by
    have h : ΔH * lam0 < mH + ΔH := mul_ceilDiv_lt_add (a := mH) (b := ΔH) hΔ
    omega
  have hΔlam : ΔH * lam ≤ 14 * mH := by
    calc ΔH * lam ≤ ΔH * (7 * lam0) := Nat.mul_le_mul_left ΔH hlam_hi
      _ = 7 * (ΔH * lam0) := by ring
      _ ≤ 7 * (2 * mH) := Nat.mul_le_mul_left 7 hΔlam0
      _ = 14 * mH := by ring
  have hΔlamR : (ΔH : ℝ) * (lam : ℝ) ≤ 14 * (mH : ℝ) := by exact_mod_cast hΔlam
  have hinner : (mH : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (ΔH : ℝ) * (lam : ℝ) ≤
      21 * (mH : ℝ) := by
    have hm_nn : (0 : ℝ) ≤ (mH : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold eulerAlpha eulerConstC4Gen
  push_cast
  have hce_nn : (0 : ℝ) ≤ (extendToConstGen cufDenom D_dec constCuf constUf : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Bound `2 * T₀(H) ≤ α_H` at every internal subproblem `H` with `1 ≤ Δ(H) ≤ m(H)` and
`λ(H) ≤ 7 * ⌈m(H) / Δ(H)⌉` (`cufDenom = 18`). -/
theorem euler_two_T0_le_alpha {D_dec constCuf constUf mH ΔH lam : ℕ}
    (hD : 2 ≤ D_dec) (hΔ : 1 ≤ ΔH) (hΔm : ΔH ≤ mH)
    (hlam_lo : ceilDiv mH ΔH ≤ lam) (hlam_hi : lam ≤ 7 * ceilDiv mH ΔH) :
    2 * extendToT0 D_dec constCuf constUf mH ΔH lam (ceilDiv mH ΔH) ≤
      eulerAlpha (eulerConstC4 D_dec constCuf constUf) mH :=
  euler_two_T0_le_alpha_gen hD hΔ hΔm hlam_lo hlam_hi

/-- **Ratio bounds for Lemma 10.4 (`logn.tex:134-142`):**
for every internal subproblem `H` with `1 ≤ mH`, `1 ≤ ΔH ≤ Δ`, and `1 ≤ C₄`:
1. `1 / (400 C₄ Δ) ≤ β_H / (2 α_H)`
2. `α_H / β_H ≤ 200 C₄ Δ_H`. -/
theorem euler_ratio_bounds {C4 mH ΔH Δ : ℕ}
    (hC4 : 1 ≤ C4) (hm : 1 ≤ mH) (hΔH : 1 ≤ ΔH) (hle : ΔH ≤ Δ) :
    1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ eulerBeta mH ΔH / (2 * eulerAlpha C4 mH) ∧
    eulerAlpha C4 mH / eulerBeta mH ΔH ≤ 200 * (C4 : ℝ) * (ΔH : ℝ) := by
  have hC4_pos : (0 : ℝ) < (C4 : ℝ) := by exact_mod_cast (by omega : 0 < C4)
  have hm_pos : (0 : ℝ) < (mH : ℝ) := by exact_mod_cast (by omega : 0 < mH)
  have hΔH_pos : (0 : ℝ) < (ΔH : ℝ) := by exact_mod_cast (by omega : 0 < ΔH)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hceil_pos : (0 : ℝ) < (ceilDiv mH ΔH : ℝ) := by exact_mod_cast (ceilDiv_pos hm hΔH)
  have hm_le : (mH : ℝ) ≤ (ΔH : ℝ) * (ceilDiv mH ΔH : ℝ) := by
    exact_mod_cast le_mul_ceilDiv (a := mH) hΔH
  unfold eulerAlpha eulerBeta
  constructor
  · have hden1 : 0 < 400 * (C4 : ℝ) * (Δ : ℝ) := by positivity
    have hden2 : 0 < 2 * ((C4 : ℝ) * (mH : ℝ)) := by positivity
    rw [div_le_div_iff₀ hden1 hden2]
    have hleR : (ΔH : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hle
    have h1 : (mH : ℝ) ≤ (Δ : ℝ) * (ceilDiv mH ΔH : ℝ) := by nlinarith
    nlinarith
  · have hden : 0 < (ceilDiv mH ΔH : ℝ) / 200 := by positivity
    rw [div_le_iff₀ hden]
    nlinarith

/-- Total expected-time parameter `T₀ := T_det + S_α + 2 S_ratio + C₄ · m · log₂ Δ` for
Lemma 10.4. Including `+ C₄ · m · log₂ Δ` ensures `T₀ ≥ C₄ · m · log₂ Δ` even when some branches
hit the base case `Δ(H) ≤ 2` at depth `< eulerExactDepth Δ`, while keeping `T₀ = O(m log₂ Δ)`. -/
@[expose] noncomputable def eulerT0 (C4 m Δ : ℕ) (Tdet Sα Sratio : ℝ) : ℝ :=
  Tdet + Sα + 2 * Sratio + (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2)

/-- Upper bound `eulerT0 ≤ (C_det + 2402 C₄) · m · (log₂ Δ + 1)` for `Δ ≥ 3`. -/
theorem eulerT0_le {Cdet C4 m Δ : ℕ} (hΔ : 3 ≤ Δ) {Tdet Sα Sratio : ℝ}
    (hTdet : Tdet ≤ (Cdet : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSα : Sα ≤ (C4 : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSratio : Sratio ≤ 1200 * (C4 : ℝ) * (eulerExactDepth Δ : ℝ) * (m : ℝ)) :
    eulerT0 C4 m Δ Tdet Sα Sratio ≤
      ((Cdet + 2402 * C4 : ℕ) : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) := by
  have hD := eulerExactDepth_le_log2_add_one hΔ
  have hC_nn : 0 ≤ ((Cdet : ℝ) + 2401 * (C4 : ℝ)) * (m : ℝ) := by positivity
  have h1 : Tdet + Sα + 2 * Sratio ≤
      ((Cdet : ℝ) + 2401 * (C4 : ℝ)) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hD hC_nn
    linarith
  have hC4m_nn : (0 : ℝ) ≤ (C4 : ℝ) * (m : ℝ) := by positivity
  unfold eulerT0
  push_cast
  nlinarith

/-- **Proposition 10.3 arithmetic for Lemma 10.4 (`logn.tex:134-144`):**
given `Δ ≥ 3`, `C₄ ≥ 1`, `0 ≤ T_det`, `0 ≤ S_α`, `0 ≤ S_ratio`, `s_min ≥ 1 / (400 C₄ Δ)`, and
`δ > 0`:
1. `T_det + X_sum ≥ (1 + δ) · 2 T₀ → X_sum ≥ S_α + (2 S_ratio + 2 δ T₀)`.
2. `exp(-s_min · ((2 S_ratio + 2 δ T₀) - S_ratio)) ≤ exp(-δ m log₂ Δ / (200 Δ))`. -/
theorem euler_prop10_3_arith {C4 m Δ : ℕ} (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    {Tdet Sα Sratio smin δ : ℝ}
    (hTdet : 0 ≤ Tdet) (hSα : 0 ≤ Sα) (hSratio : 0 ≤ Sratio)
    (hsmin : 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ smin)
    (hδ : 0 < δ) :
    let T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
    let t := 2 * Sratio + 2 * δ * T₀
    (∀ X_sum : ℝ, (1 + δ) * (2 * T₀) ≤ Tdet + X_sum → Sα + t ≤ X_sum) ∧
    0 ≤ t ∧
    Real.exp (-smin * (t - Sratio)) ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) := by
  intro T₀ t
  have hC4_pos : (0 : ℝ) < (C4 : ℝ) := by exact_mod_cast (by omega : 0 < C4)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Δ))
  have hlog2Δ_pos : 0 < Real.log (Δ : ℝ) / Real.log 2 := div_pos hlogΔ_pos hlog2_pos
  have hbase_nn : 0 ≤ (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) := by positivity
  have hT₀_ge : (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) ≤ T₀ := by
    unfold T₀ eulerT0; linarith
  have hT₀_nn : 0 ≤ T₀ := le_trans hbase_nn hT₀_ge
  refine ⟨fun X_sum hX => ?_, by unfold t; positivity, Real.exp_le_exp.mpr ?_⟩
  · unfold T₀ eulerT0 at hX
    unfold t T₀ eulerT0
    nlinarith
  · have hdiff_ge : 2 * δ * (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) ≤ t - Sratio := by
      unfold t; nlinarith
    have hdiff_nn : 0 ≤ t - Sratio := le_trans (by positivity) hdiff_ge
    have hstep1 : (1 / (400 * (C4 : ℝ) * (Δ : ℝ))) * (t - Sratio) ≤ smin * (t - Sratio) :=
      mul_le_mul_of_nonneg_right hsmin hdiff_nn
    have hstep2 : (1 / (400 * (C4 : ℝ) * (Δ : ℝ))) *
          (2 * δ * (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2)) ≤
        (1 / (400 * (C4 : ℝ) * (Δ : ℝ))) * (t - Sratio) :=
      mul_le_mul_of_nonneg_left hdiff_ge (by positivity)
    have hcancel : (1 / (400 * (C4 : ℝ) * (Δ : ℝ))) *
          (2 * δ * (C4 : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2)) =
        δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)) := by
      field_simp [hC4_pos.ne', hΔ_pos.ne']
      ring
    linarith

/-- **Lemma 10.4 tail bound (`logn.tex:112-148`) via stochastic domination and Proposition 10.3.**

Applies `Vizing.proposition_10_3_of_condTail` (`Vizing/Prob/Domination.lean`) — dominating the
adapted post-order subproblem runtimes `X_0, …, X_{k-1}` by independent shifted exponentials and
applying Proposition 10.3 for independent variables (`Vizing.proposition_10_3_finset`) — to obtain
`Pr[T_det + ∑ X_i ≥ (1 + δ) · 2 T₀] ≤ exp(-δ m log₂ Δ / (200 Δ))`.

Departure from the paper:
1. `logn.tex:125-135` applies Proposition 10.3 to subproblem runtimes as if independent; we use
   the domination argument of Lemma C.4 (`small-delta.tex:93-94`) via
   `Vizing.proposition_10_3_of_condTail`. See `corrections/paper.md`, "Lemma 10.4, independence".
2. `logn.tex:112-115, 145-146` claims `1 / poly(n)` unconditionally; exposing this parameterized
   tail bound gives `O(d m log n)` w.h.p. for all graphs and `O(d m log Δ)` w.h.p. when `n ≤ 2 m`.
   See `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_10_4_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C4 m Δ : ℕ} (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ' * β i))
    {δ : ℝ} (hδ : 0 < δ) :
    let Sα := ∑ i, α i
    let Sratio := 2 * ∑ i, α i / β i
    let T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
    μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω} ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) := by
  intro Sα Sratio T₀
  have hSα_nn : 0 ≤ Sα := Finset.sum_nonneg fun i _ => (hα i).le
  have hSratio_nn : 0 ≤ Sratio := by
    unfold Sratio
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin k)), 0 ≤ α i / β i := fun i _ =>
      div_nonneg (hα i).le (hβ i).le
    have := Finset.sum_nonneg hterm
    linarith
  set smin := Finset.univ.inf' Finset.univ_nonempty fun i : Fin k => β i / (2 * α i)
  have hsmin : 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ smin := by
    rw [Finset.le_inf'_iff]
    intro i _
    exact hratio i
  have harith := euler_prop10_3_arith (m := m) hC4 hΔ hTdet hSα_nn hSratio_nn hsmin hδ
  set t := 2 * Sratio + 2 * δ * T₀
  have hsub : {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω} ⊆
      {ω | Sα + t ≤ ∑ i, X i ω} := fun ω hω => harith.1 _ hω
  have hprop := proposition_10_3_of_condTail ℱ hX_meas hα hβ htail t
  calc μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω}
      ≤ μ.real {ω | Sα + t ≤ ∑ i, X i ω} := measureReal_mono hsub
    _ ≤ Real.exp (-smin * (t - Sratio)) := hprop
    _ ≤ Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) :=
        harith.2.2

/-! ### High-probability corollaries of Lemma 10.4 (Theorem 1.1 & Corollary C.1) -/

/-- **Corollary 1 of Lemma 10.4 (general graphs, for Theorem 1.1):**
for any simple graph with `Δ ≥ 3`, `Δ ≤ m`, `n ≥ 4`, `Δ ≤ n`, any exponent `d : ℕ`, and any
`C_eul` with `T₀ ≤ C_eul · m · (log₂ Δ + 1)`, setting `δ := 200 (d + 2) · (ln n / log₂ Δ) > 0`
yields:
1. Failure probability `exp(-δ m log₂ Δ / (200 Δ)) ≤ ((max n 2 : ℝ) ^ (d + 2))⁻¹`.
2. Time budget `(1 + δ) · 2 T₀ ≤ 1204 · C_eul · (d + 2) · (m · Nat.log 2 n + 1)`.

Departure from the paper: `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally,
which fails when `m` is small next to `n`; this corollary gives `O(d m log n)` w.h.p. for all
simple graphs. See `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_10_4_general_whp_arith {C_eul n m Δ d : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hn : 4 ≤ n) (hΔn : Δ ≤ n)
    {T₀ : ℝ} (hT₀ : T₀ ≤ (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    let δ := 200 * ((d + 2 : ℕ) : ℝ) * (Real.log (n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2))
    0 < δ ∧
    Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) ≤
      ((1204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
  intro δ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogΔ_gt : Real.log 2 < Real.log (Δ : ℝ) :=
    Real.log_lt_log (by norm_num) (by exact_mod_cast (by omega : 2 < Δ))
  have hlog2Δ_gt1 : 1 < Real.log (Δ : ℝ) / Real.log 2 := (one_lt_div hlog2_pos).mpr hlogΔ_gt
  have hlog2Δ_pos : 0 < Real.log (Δ : ℝ) / Real.log 2 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hmax_eq : max n 2 = n := Nat.max_eq_left (by omega)
  refine ⟨hδ_pos, ?_, ?_⟩
  · rw [hmax_eq]
    have hpow_eq : ((n : ℝ) ^ (d + 2))⁻¹ = Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hn_pos _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := by linarith
    have hsimp : δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)) =
        ((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) * ((m : ℝ) / (Δ : ℝ)) := by
      unfold δ
      field_simp [hlogΔ_pos.ne', hlog2_pos.ne', hΔ_pos.ne']
    rw [hsimp]
    have hm_div_Δ : 1 ≤ (m : ℝ) / (Δ : ℝ) := (one_le_div hΔ_pos).mpr (by exact_mod_cast hΔm)
    have hfac_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) := by positivity
    nlinarith
  · have hlogΔ_le_logn : Real.log (Δ : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log hΔ_pos (by exact_mod_cast hΔn)
    have hlog2Δ_le_log2n : Real.log (Δ : ℝ) / Real.log 2 ≤ Real.log (n : ℝ) / Real.log 2 :=
      div_le_div_of_nonneg_right hlogΔ_le_logn hlog2_pos.le
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log 2 * ((Nat.log 2 n : ℝ) + 1) :=
      real_log_le_log_two_mul_nat_log_succ (by omega)
    have hnatlog_ge2 : 2 ≤ Nat.log 2 n := by
      have : 2 ^ 2 ≤ n := by omega
      exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
    have hnatlog_ge1R : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast (by omega : 1 ≤ Nat.log 2 n)
    have hlog2n_le : Real.log (n : ℝ) / Real.log 2 ≤ 2 * (Nat.log 2 n : ℝ) := by
      rw [div_le_iff₀ hlog2_pos]
      nlinarith
    have hfactor : (1 + δ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ≤
        2 * (Real.log (Δ : ℝ) / Real.log 2) + 400 * ((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) := by
      have hlogΔ_pos : 0 < Real.log (Δ : ℝ) := by linarith
      have hprod : δ * (Real.log (Δ : ℝ) / Real.log 2) = 200 * ((d + 2 : ℕ) : ℝ) * Real.log (n : ℝ) := by
        unfold δ; field_simp [hlogΔ_pos.ne', hlog2_pos.ne']
      have h1 : (1 + δ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ≤
          (1 + δ) * (2 * (Real.log (Δ : ℝ) / Real.log 2)) := by
        have : 0 ≤ 1 + δ := by linarith
        nlinarith
      nlinarith
    have hfactor2 : (1 + δ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ≤
        602 * ((d + 2 : ℕ) : ℝ) * (Nat.log 2 n : ℝ) := by
      have hd2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
      have hlog2_lt : Real.log 2 ≤ 0.7 := le_trans Real.log_two_lt_d9.le (by norm_num)
      have hnat2 : (2 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hnatlog_ge2
      have hlogn_tight : Real.log (n : ℝ) ≤ 1.5 * (Nat.log 2 n : ℝ) := by nlinarith
      nlinarith
    have hCm_nn : 0 ≤ (C_eul : ℝ) * (m : ℝ) := by positivity
    have hstep1 : (1 + δ) * (2 * T₀) ≤
        2 * ((C_eul : ℝ) * (m : ℝ)) * ((1 + δ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) := by
      have : 0 ≤ 1 + δ := by linarith
      nlinarith
    have hstep2 : 2 * ((C_eul : ℝ) * (m : ℝ)) * ((1 + δ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) ≤
        2 * ((C_eul : ℝ) * (m : ℝ)) * (602 * ((d + 2 : ℕ) : ℝ) * (Nat.log 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hfactor2 (by positivity)
    have hstep3 : 2 * ((C_eul : ℝ) * (m : ℝ)) * (602 * ((d + 2 : ℕ) : ℝ) * (Nat.log 2 n : ℝ)) ≤
        ((1204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
      push_cast
      have hnn : 0 ≤ (C_eul : ℝ) * ((d : ℝ) + 2) := by positivity
      nlinarith
    linarith

/-- Key lower bound for graphs without isolated vertices (`n ≤ 2 m`, `Δ ≥ 3`, `Δ ≤ m`, `n ≥ 4`):
`(1 / 4) * Real.log n ≤ (m : ℝ) * (Real.log Δ / Real.log 2) / Δ`. -/
theorem euler_exponent_ge_quarter_log_of_no_isolated {n m Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hn : 4 ≤ n) (hnm : n ≤ 2 * m) :
    Real.log (n : ℝ) / 4 ≤ (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hlog2Δ_ge1 : 1 ≤ Real.log (Δ : ℝ) / Real.log 2 :=
    (one_le_div hlog2_pos).mpr (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ Δ)))
  by_cases hcase : (Δ : ℝ) ≤ Real.sqrt (m : ℝ)
  · have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hm_div_Δ : Real.sqrt (m : ℝ) ≤ (m : ℝ) / (Δ : ℝ) := by
      rw [le_div_iff₀ hΔ_pos]
      have h1 : Real.sqrt (m : ℝ) * (Δ : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
        mul_le_mul_of_nonneg_left hcase hsqrt_pos.le
      rw [Real.mul_self_sqrt hm_pos.le] at h1
      exact h1
    have hhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hsqrt_n2 : Real.sqrt ((n : ℝ) / 2) ≤ Real.sqrt (m : ℝ) := Real.sqrt_le_sqrt hhalf
    set y := Real.sqrt ((n : ℝ) / 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hn_eq : (n : ℝ) = 2 * y ^ 2 := by
      unfold y
      rw [Real.sq_sqrt (by positivity)]
      ring
    have hlogn_le : Real.log (n : ℝ) ≤ 2 * y := by
      rw [hn_eq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have hly := Real.log_le_sub_one_of_pos hy_pos
      push_cast
      linarith
    have hstep : Real.sqrt ((n : ℝ) / 2) ≤ (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ) := by
      rw [mul_div_right_comm]
      have h1 : (m : ℝ) / (Δ : ℝ) ≤ (m : ℝ) / (Δ : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) :=
        le_mul_of_one_le_right (by positivity) hlog2Δ_ge1
      linarith
    linarith
  · push Not at hcase
    have hm_div_Δ : 1 ≤ (m : ℝ) / (Δ : ℝ) := (one_le_div hΔ_pos).mpr (by exact_mod_cast hΔm)
    have hlog_sqrt : Real.log (Real.sqrt (m : ℝ)) < Real.log (Δ : ℝ) :=
      Real.log_lt_log (Real.sqrt_pos.mpr hm_pos) hcase
    rw [Real.log_sqrt hm_pos.le] at hlog_sqrt
    have hhalf : (n : ℝ) / 2 ≤ (m : ℝ) := by
      have : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnm
      linarith
    have hlog_n2 : Real.log ((n : ℝ) / 2) ≤ Real.log (m : ℝ) :=
      Real.log_le_log (by positivity) hhalf
    rw [Real.log_div hn_pos.ne' (by norm_num)] at hlog_n2
    have h2log2 : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
      have h4 : (2 : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have h := Real.log_le_log (by positivity) h4
      rw [Real.log_pow] at h
      simpa using h
    have hquarter : Real.log (n : ℝ) / 4 ≤ Real.log (Δ : ℝ) := by linarith
    have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ Δ))
    have hdiv_ge : Real.log (Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hlogΔ_nn hlog2_le1)
    have hmul_ge : Real.log (Δ : ℝ) / Real.log 2 ≤
        (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ) := by
      rw [mul_div_right_comm]
      exact le_mul_of_one_le_left (by positivity) hm_div_Δ
    linarith

/-- Key lower bound for graphs (including multigraphs with `n ≤ 3`) without isolated vertices
(`n ≤ 2 m`, `Δ ≥ 3`, `Δ ≤ m`):
`(1 / 4) * Real.log (max n 2) ≤ (m : ℝ) * (Real.log Δ / Real.log 2) / Δ`. -/
theorem euler_exponent_ge_quarter_log_of_no_isolated_all {n m Δ : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m) :
    Real.log ((max n 2 : ℕ) : ℝ) / 4 ≤ (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ) := by
  by_cases hn4 : 4 ≤ n
  · have hmax : max n 2 = n := Nat.max_eq_left (by omega)
    rw [hmax]
    exact euler_exponent_ge_quarter_log_of_no_isolated hΔ hΔm hn4 hnm
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
    have hmax_le_Δ : max n 2 ≤ Δ := by omega
    have hmax_pos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n 2)
    have hlog_le : Real.log ((max n 2 : ℕ) : ℝ) ≤ Real.log (Δ : ℝ) :=
      Real.log_le_log hmax_pos (by exact_mod_cast hmax_le_Δ)
    have hlog_nn : 0 ≤ Real.log ((max n 2 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max n 2))
    have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := le_trans hlog_nn hlog_le
    have hdiv_ge : Real.log (Δ : ℝ) ≤ Real.log (Δ : ℝ) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (mul_le_of_le_one_right hlogΔ_nn hlog2_le1)
    have hm_div_Δ : 1 ≤ (m : ℝ) / (Δ : ℝ) := (one_le_div hΔ_pos).mpr (by exact_mod_cast hΔm)
    have hmul_ge : Real.log (Δ : ℝ) / Real.log 2 ≤
        (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ) := by
      rw [mul_div_right_comm]
      exact le_mul_of_one_le_left (by positivity) hm_div_Δ
    linarith

/-- **Corollary 2 of Lemma 10.4 / Lemma A.10 (no isolated vertices `n ≤ 2 m`, all `n : ℕ`):**
works for every `n : ℕ` (including multigraphs with `n = 2` or `n = 3` and `Δ ≥ 3`). Setting
`δ := 800 * (d + 2)` yields:
1. Failure probability `exp(-δ m log₂ Δ / (200 Δ)) ≤ ((max n 2 : ℝ) ^ (d + 2))⁻¹`.
2. Time budget `(1 + δ) · 2 T₀ ≤ 3204 · C_eul · (d + 2) · (m · (Nat.log 2 Δ + 1) + 1)`.

Departure from the paper: `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally,
which fails when `m` is small next to `n`; under the no-isolated-vertex hypothesis `n ≤ 2 m`, the
paper's `Δ ≤ √m` vs `Δ > √m` case split succeeds and yields `O(d m log Δ)` w.h.p. See
`corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_10_4_no_isolated_whp_arith_all {C_eul n m Δ d : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    {T₀ : ℝ} (hT₀ : T₀ ≤ (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    let δ := (800 * (d + 2) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) ≤
      ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro δ
  have hδ_pos : 0 < δ := by unfold δ; positivity
  have hmax_pos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n 2)
  refine ⟨hδ_pos, ?_, ?_⟩
  · have hpow_eq : (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ =
        Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log ((max n 2 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hexp := euler_exponent_ge_quarter_log_of_no_isolated_all hΔ hΔm hnm
    have hsimp : δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)) =
        4 * ((d + 2 : ℕ) : ℝ) * ((m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (Δ : ℝ)) := by
      unfold δ; push_cast; ring
    rw [hsimp]
    have hd2_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  · have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogΔ_le : Real.log (Δ : ℝ) ≤ Real.log 2 * ((Nat.log 2 Δ : ℝ) + 1) :=
      real_log_le_log_two_mul_nat_log_succ (by omega)
    have hlog2Δ_le : Real.log (Δ : ℝ) / Real.log 2 ≤ (Nat.log 2 Δ : ℝ) + 1 := by
      rw [div_le_iff₀ hlog2_pos]; linarith
    have hT₀' : T₀ ≤ 2 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by
      have h1 : Real.log (Δ : ℝ) / Real.log 2 + 1 ≤ 2 * ((Nat.log 2 Δ : ℝ) + 1) := by
        have : (0 : ℝ) ≤ (Nat.log 2 Δ : ℝ) := Nat.cast_nonneg _
        linarith
      have hCm : 0 ≤ (C_eul : ℝ) * (m : ℝ) := by positivity
      nlinarith
    have h1δ : 1 + δ ≤ 801 * ((d + 2 : ℕ) : ℝ) := by
      unfold δ
      have : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
      push_cast; linarith
    have hstep1 : (1 + δ) * (2 * T₀) ≤
        (801 * ((d + 2 : ℕ) : ℝ)) * (4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
      have hT₀_le' : 2 * T₀ ≤ 4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by linarith
      have hnn1 : 0 ≤ 1 + δ := by linarith
      have hnn2 : 0 ≤ 4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by positivity
      calc (1 + δ) * (2 * T₀)
          ≤ (1 + δ) * (4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left hT₀_le' hnn1
        _ ≤ (801 * ((d + 2 : ℕ) : ℝ)) * (4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right h1δ hnn2
    have hstep2 : (801 * ((d + 2 : ℕ) : ℝ)) * (4 * (C_eul : ℝ) * (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      have hnn : 0 ≤ (C_eul : ℝ) * ((d : ℝ) + 2) := by positivity
      nlinarith
    linarith

/-- **Corollary 2 of Lemma 10.4 (no isolated vertices `n ≤ 2 m`, for Corollary C.1):**
setting `δ := 800 * (d + 2)` yields:
1. Failure probability `exp(-δ m log₂ Δ / (200 Δ)) ≤ ((max n 2 : ℝ) ^ (d + 2))⁻¹`.
2. Time budget `(1 + δ) · 2 T₀ ≤ 3204 · C_eul · (d + 2) · (m · (Nat.log 2 Δ + 1) + 1)`.

Departure from the paper: `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally;
under the no-isolated-vertex hypothesis `n ≤ 2 m`, the paper's `Δ ≤ √m` vs `Δ > √m` case split
succeeds and yields `O(d m log Δ)` w.h.p. See `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_10_4_no_isolated_whp_arith {C_eul n m Δ d : ℕ}
    (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (_hn : 4 ≤ n) (hnm : n ≤ 2 * m)
    {T₀ : ℝ} (hT₀ : T₀ ≤ (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    let δ := (800 * (d + 2) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) ≤
      ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) :=
  lemma_10_4_no_isolated_whp_arith_all hΔ hΔm hnm hT₀

end Vizing
