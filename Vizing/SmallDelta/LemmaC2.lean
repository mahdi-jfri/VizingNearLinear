module

public import Vizing.Final.ExtendTo
public import Vizing.Final.MultiExtendTo
public import Vizing.SmallDelta.Arith
public import Vizing.SmallDelta.Compose
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model and high-probability bounds for Lemma C.2 (Stage 2 of Corollary C.1)

This file formalizes **Lemma C.2 (`lem:Delta-first`, `small-delta.tex:32-44`)** and its multigraph
counterpart (`small-delta.tex:109-123`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), as Lean
models built directly on `extendTo` (`lemma_10_2_model`) and `multiExtendTo`
(`lemma_10_2_multi_model`):

* `smallDeltaExpC`: the explicit `poly(Δ)`-exponent `c = 16` of Propositions C.3 and C.5
  (`Vizing/MSVA/ExpectedTime.lean`).
* `smallDeltaLam0Real` and `smallDeltaLam0`: the paper's threshold
  `λ₀ := max(m / Δ^{2c}, m log n / n)` rounded up to an integer `max 1 ⌈λ₀⌉`, with Case 1
  (`≤ m log n / n + 1`) and Case 2 (`≤ 2 m / Δ^{2c}`, `2 λ₀ ≤ n`) bounds.
* `smallDeltaStage2` and `lemma_C_2_model`: Stage 2 model for simple graphs (`Δ + 1` colors).
* `multiSmallDeltaStage2` and `lemma_C_2_multi_model`: Stage 2 model for loopless multigraphs
  (`Δ + μ` colors).
* `lemmaC2ConstGen`, `lemma_C_2_whp_arith_gen`, `lemma_C_2_whp_ennreal`, and
  `lemma_C_2_multi_whp_ennreal`: explicit-constant `O_d(m (log₂ Δ + 1) + 1)` high-probability
  bounds (probability `≥ 1 - (max n 2)^{-(d + 2)}`) via Lemma 10.2's union bound over Lemma 10.1
  and `lemma_C_2_tail`.

(In `small-delta.tex:41`, `2000 · T₀` yields a single fixed exponent `n^{-Θ(1)}`; choosing
`δ = 400 (d + 2)` yields failure probability at most `(max n 2)^{-(d + 2)}` for every `d : ℕ`
with one algorithm independent of `d`, as required by `SmallDegreeEdgeColoringStatement` and
`SmallDegreeMultigraphEdgeColoringStatement`.)

Departure from the paper: `small-delta.tex:41` writes `exp (-Θ(m log n / n)) = 1 / poly(n)`
without excluding isolated vertices, which fails when `m = o(n)`. The high-probability Lemma C.2
theorems here require no isolated vertices (`n ≤ 2 m`). See `corrections/paper.md`,
"Corollary C.1, isolated vertices".
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Exponent `c` and threshold `λ₀ = max(m / Δ^{2c}, m log n / n)` -/

/-- The explicit `poly(Δ)`-exponent `c = 16` from Propositions C.3 and C.5 on the MSVA model
(`Vizing.MSVA.msvaExpBound` in `Vizing/MSVA/ExpectedTime.lean`). -/
def smallDeltaExpC : ℕ := 16

/-- Real-valued Stage 2 threshold `λ₀(c, n, m, Δ) := max(m / Δ^{2c}, m log n / n)` from
Lemmas C.2 and C.4 (`small-delta.tex:33, 57`). -/
noncomputable def smallDeltaLam0Real (c n m Δ : ℕ) : ℝ :=
  max ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ))

/-- Integer-valued Stage 2 threshold `max 1 ⌈max(m / Δ^{2c}, m log n / n)⌉`. -/
noncomputable def smallDeltaLam0 (c n m Δ : ℕ) : ℕ :=
  max 1 (Nat.ceil (smallDeltaLam0Real c n m Δ))

theorem one_le_smallDeltaLam0 (c n m Δ : ℕ) : 1 ≤ smallDeltaLam0 c n m Δ :=
  le_max_left 1 _

theorem smallDeltaLam0Real_le_smallDeltaLam0 (c n m Δ : ℕ) :
    smallDeltaLam0Real c n m Δ ≤ (smallDeltaLam0 c n m Δ : ℝ) := by
  have h1 : smallDeltaLam0Real c n m Δ ≤ (Nat.ceil (smallDeltaLam0Real c n m Δ) : ℝ) :=
    Nat.le_ceil _
  have h2 : (Nat.ceil (smallDeltaLam0Real c n m Δ) : ℝ) ≤ (smallDeltaLam0 c n m Δ : ℝ) := by
    exact_mod_cast le_max_right 1 (Nat.ceil (smallDeltaLam0Real c n m Δ))
  linarith

theorem div_pow_le_smallDeltaLam0 (c n m Δ : ℕ) :
    (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (smallDeltaLam0 c n m Δ : ℝ) :=
  le_trans (le_max_left _ _) (smallDeltaLam0Real_le_smallDeltaLam0 c n m Δ)

theorem mul_log_div_le_smallDeltaLam0 (c n m Δ : ℕ) :
    (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ (smallDeltaLam0 c n m Δ : ℝ) :=
  le_trans (le_max_right _ _) (smallDeltaLam0Real_le_smallDeltaLam0 c n m Δ)

/-- In Case 1 (`n / log n ≤ Δ^{2c}` with `n ≥ 2` and `m ≥ 1`), the second term of `λ₀` dominates
and `(smallDeltaLam0 c n m Δ : ℝ) ≤ m log n / n + 1`. -/
theorem smallDeltaLam0_case1_le {c n m Δ : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c)) :
    (smallDeltaLam0 c n m Δ : ℝ) ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) + 1 := by
  have hΔ : 2 ≤ Δ := one_lt_delta_of_case1 hn hcase1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ (2 * c) := pow_pos (Nat.cast_pos.mpr (by omega)) (2 * c)
  have hdom : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ hΔc_pos hn_pos]
    have hmul := (div_le_iff₀ hlog_pos).mp hcase1
    nlinarith
  have hreal_eq : smallDeltaLam0Real c n m Δ = (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) :=
    max_eq_right hdom
  have hpos : 0 < (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) := by positivity
  have hceil_pos : 1 ≤ Nat.ceil (smallDeltaLam0Real c n m Δ) :=
    Nat.ceil_pos.mpr (by rwa [hreal_eq])
  have hmax_eq : smallDeltaLam0 c n m Δ = Nat.ceil (smallDeltaLam0Real c n m Δ) :=
    max_eq_right hceil_pos
  rw [hmax_eq, hreal_eq]
  exact (Nat.ceil_lt_add_one hpos.le).le

/-- In Case 2 (`Δ^{2c} ≤ n / log n` with `n ≥ 2`, `n ≤ 2 m`, `Δ ≥ 2`, `c ≥ 1`), the first term of
`λ₀` dominates and `(smallDeltaLam0 c n m Δ : ℝ) ≤ 2 · (m / Δ^{2c})`. -/
theorem smallDeltaLam0_case2_le {c n m Δ : ℕ} (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ)
    (hc : 1 ≤ c) (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    (smallDeltaLam0 c n m Δ : ℝ) ≤ 2 * ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ (2 * c) := pow_pos (Nat.cast_pos.mpr (by omega)) (2 * c)
  have hdom : (m : ℝ) * Real.log (n : ℝ) / (n : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by
    rw [div_le_div_iff₀ hn_pos hΔc_pos]
    have hmul := (le_div_iff₀ hlog_pos).mp hcase2
    nlinarith
  have hreal_eq : smallDeltaLam0Real c n m Δ = (m : ℝ) / (Δ : ℝ) ^ (2 * c) :=
    max_eq_left hdom
  have hgt1 := case2_lambda_gt_one hn hnm hΔ hc hcase2
  have hceil_pos : 1 ≤ Nat.ceil (smallDeltaLam0Real c n m Δ) :=
    Nat.ceil_pos.mpr (by rw [hreal_eq]; linarith [hgt1.2.1])
  have hmax_eq : smallDeltaLam0 c n m Δ = Nat.ceil (smallDeltaLam0Real c n m Δ) :=
    max_eq_right hceil_pos
  rw [hmax_eq, hreal_eq]
  exact hgt1.2.2

/-- In Case 2 with the handshaking bound `2 m ≤ n Δ`, `2 * smallDeltaLam0 c n m Δ ≤ n` and
`2 · (m / Δ^{2c}) ≤ n` (feeding `lemma_C_4_case2_tail_of_setMeasure` with `C_lam = 2`). -/
theorem two_mul_smallDeltaLam0_le_of_case2 {c n m Δ : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    2 * smallDeltaLam0 c n m Δ ≤ n ∧ 2 * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) := by
  have hC_le : (2 : ℝ) ≤ (Δ : ℝ) ^ (2 * c - 1) := by
    have h1 : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
    have h2 : (Δ : ℝ) ≤ (Δ : ℝ) ^ (2 * c - 1) :=
      le_self_pow₀ (by linarith) (by omega)
    linarith
  have hhalf := lambda_bound_le_half_n (C_lam := 2) hhand hΔ hc hC_le
  have hlam0 := smallDeltaLam0_case2_le hn hnm hΔ hc hcase2
  have h2lam0R : (2 * (smallDeltaLam0 c n m Δ : ℝ)) ≤ (n : ℝ) := by
    have heq : 2 * ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) = 2 * (m : ℝ) / (Δ : ℝ) ^ (2 * c) := by ring
    linarith
  have h2lam0 : 2 * smallDeltaLam0 c n m Δ ≤ n := by exact_mod_cast h2lam0R
  exact ⟨h2lam0, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩

/-! ### Explicit arithmetic for Lemma C.2 (simple graphs & multigraphs) -/

/-- Explicit time constant for Lemma C.2 (general `Construct-U-Fans` denominator `cufDenom`). -/
def lemmaC2ConstGen (c cufDenom D_dec constCuf constUf : ℕ) : ℕ :=
  802 * (2 * c + 4) * extendToConstGen cufDenom D_dec constCuf constUf

/-- Explicit time constant for Lemma C.2 on simple graphs (`cufDenom = 18`). -/
def lemmaC2Const (c D_dec constCuf constUf : ℕ) : ℕ :=
  lemmaC2ConstGen c 18 D_dec constCuf constUf

/-- **Lemma C.2 tail-to-w.h.p. arithmetic (general `cufDenom`, covering simple graphs and
multigraphs):**
for any `c ≥ 1`, `2 ≤ n`, `n ≤ 2 m`, `1 ≤ Δ ≤ m`, `lam ≤ ⌈m / Δ⌉`, and
`lam0 := smallDeltaLam0 c n m Δ < lam`, setting `δ := 400 · (d + 2)` yields:
1. `exp (-(δ · lam0 / 200)) ≤ ((max n 2) ^ (d + 2))⁻¹` (via `lemma_C_2_tail`);
2. `T₀ ≤ (2c + 4) · C_ext · m · (Nat.log 2 Δ + 1)`;
3. `(1 + δ) · 2 T₀ ≤ lemmaC2ConstGen c cufDenom D_dec constCuf constUf · (d + 2) · (m · (Nat.log 2 Δ + 1) + 1)`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This lemma assumes no isolated vertices
(`n ≤ 2 m`). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_arith_gen {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec) (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m) (hlam_hi : lam ≤ ceilDiv m Δ)
    (hlam_gt : smallDeltaLam0 c n m Δ < lam) :
    let lam0 := smallDeltaLam0 c n m Δ
    let T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConstGen cufDenom D_dec constCuf constUf
    let δ : ℝ := 400 * ((d + 2 : ℕ) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    T₀ ≤ ((2 * c + 4) * Cext : ℕ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) ∧
    (1 + δ) * (2 * T₀) ≤
      ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro lam0 T₀ Cext δ
  have hlam0_pos : 1 ≤ lam0 := one_le_smallDeltaLam0 c n m Δ
  have hm : 1 ≤ m := le_trans hΔ hΔm
  have hδ_pos : 0 < δ := by unfold δ; positivity
  -- Tail bound from `lemma_C_2_tail`
  have htail : Real.exp (-(δ * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ := by
    rw [Nat.max_eq_left hn]
    exact lemma_C_2_tail (d := d + 2) hn hnm (mul_log_div_le_smallDeltaLam0 c n m Δ) le_rfl
  -- Bound `T₀ ≤ (2c + 4) * C_ext * m * (Nat.log 2 Δ + 1)`
  have hT0_le := extendToT0Gen_le_linear_log (cufDenom := cufDenom) (D_dec := D_dec)
    (constCuf := constCuf) (constUf := constUf) (m := m) (Δ := Δ) hD hlam0_pos hlam_gt.le
  have hΔlam : Δ * lam ≤ 2 * m := by
    have h1 : Δ * ceilDiv m Δ < m + Δ := mul_ceilDiv_lt_add hΔ
    have h2 : Δ * lam ≤ Δ * ceilDiv m Δ := Nat.mul_le_mul_left Δ hlam_hi
    omega
  have hΔlamR : (Δ : ℝ) * (lam : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hΔlam
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam0_posR : (0 : ℝ) < (lam0 : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlam_div_le : (lam : ℝ) ≤ 2 * ((m : ℝ) / (Δ : ℝ)) := by
    rw [mul_div_assoc', le_div_iff₀ hΔ_pos]
    linarith
  have hratio : (lam : ℝ) / (lam0 : ℝ) ≤ 2 * (Δ : ℝ) ^ (2 * c - 1) := by
    have h1 : (lam : ℝ) / (lam0 : ℝ) ≤
        (2 * ((m : ℝ) / (Δ : ℝ))) / ((m : ℝ) / (Δ : ℝ) ^ (2 * c)) :=
      div_le_div₀ (by positivity) hlam_div_le
        (div_pos hm_pos (pow_pos hΔ_pos (2 * c))) (div_pow_le_smallDeltaLam0 c n m Δ)
    refine le_trans h1 (le_of_eq ?_)
    have hpow : (Δ : ℝ) ^ (2 * c) = (Δ : ℝ) ^ (2 * c - 1) * (Δ : ℝ) := by
      rw [← pow_succ, show 2 * c - 1 + 1 = 2 * c by omega]
    rw [hpow]
    field_simp [hm_pos.ne', hΔ_pos.ne']
  have hlog_ratio : Real.log ((lam : ℝ) / (lam0 : ℝ)) ≤
      (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) + 1 := by
    have h1 := Real.log_le_log (div_pos hlam_pos hlam0_posR) hratio
    rw [Real.log_mul (by norm_num) (pow_pos hΔ_pos (2 * c - 1)).ne', Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
    have hlogΔ : Real.log (Δ : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := real_log_le_nat_log_succ hΔ
    have hlogΔ_nn : 0 ≤ Real.log (Δ : ℝ) := Real.log_nonneg (by exact_mod_cast hΔ)
    have h2cm1 : ((2 * c - 1 : ℕ) : ℝ) ≤ 2 * (c : ℝ) := by
      exact_mod_cast (by omega : 2 * c - 1 ≤ 2 * c)
    have hterm : ((2 * c - 1 : ℕ) : ℝ) * Real.log (Δ : ℝ) ≤
        (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) := by
      calc ((2 * c - 1 : ℕ) : ℝ) * Real.log (Δ : ℝ)
          ≤ (2 * (c : ℝ)) * Real.log (Δ : ℝ) := mul_le_mul_of_nonneg_right h2cm1 hlogΔ_nn
        _ ≤ (2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hlogΔ (by positivity)
    linarith
  have hnat_ge1 : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
  have hinner : (m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ) ≤
      ((2 * c + 4 : ℕ) : ℝ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
    have hpart1 : (m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) ≤
        (m : ℝ) * ((2 * (c : ℝ)) * ((Nat.log 2 Δ : ℝ) + 1) + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) hm_pos.le
    push_cast
    nlinarith
  have hT0_bound : T₀ ≤ ((2 * c + 4) * Cext : ℕ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
    have hCext_nn : (0 : ℝ) ≤ (Cext : ℝ) := Nat.cast_nonneg _
    have hmul := mul_le_mul_of_nonneg_left hinner hCext_nn
    push_cast at hmul ⊢
    dsimp only [T₀, Cext] at hT0_le ⊢
    nlinarith
  -- Multiply by `(1 + δ) * 2`
  have h1δ : 1 + δ ≤ 401 * ((d + 2 : ℕ) : ℝ) := by
    unfold δ
    have : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    linarith
  have hbudget : (1 + δ) * (2 * T₀) ≤
      ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
    have hnn1 : 0 ≤ 1 + δ := by linarith
    have hnn2 : 0 ≤ 2 * (((2 * c + 4) * Cext : ℕ) : ℝ) *
        ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by positivity
    have hstep1 : (1 + δ) * (2 * T₀) ≤
        (401 * ((d + 2 : ℕ) : ℝ)) *
          (2 * (((2 * c + 4) * Cext : ℕ) : ℝ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) := by
      calc (1 + δ) * (2 * T₀)
          ≤ (1 + δ) * (2 * (((2 * c + 4) * Cext : ℕ) : ℝ) *
              ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (by linarith) hnn1
        _ ≤ (401 * ((d + 2 : ℕ) : ℝ)) *
              (2 * (((2 * c + 4) * Cext : ℕ) : ℝ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_right h1δ hnn2
    have hrew : (401 * ((d + 2 : ℕ) : ℝ)) *
          (2 * (((2 * c + 4) * Cext : ℕ) : ℝ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) =
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
          ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) := by
      unfold lemmaC2ConstGen Cext
      push_cast
      ring
    rw [hrew] at hstep1
    have hmlog_le : (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) ≤
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
      push_cast
      linarith
    have hK_nn : (0 : ℝ) ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) :=
      Nat.cast_nonneg _
    exact le_trans hstep1 (mul_le_mul_of_nonneg_left hmlog_le hK_nn)
  exact ⟨hδ_pos, htail, hT0_bound, hbudget⟩

/-- Simple-graph specialization (`cufDenom = 18`) of `lemma_C_2_whp_arith_gen`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This lemma requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_arith {c D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec) (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m) (hlam_hi : lam ≤ ceilDiv m Δ)
    (hlam_gt : smallDeltaLam0 c n m Δ < lam) :
    let lam0 := smallDeltaLam0 c n m Δ
    let T₀ := extendToT0 D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConst D_dec constCuf constUf
    let δ : ℝ := 400 * ((d + 2 : ℕ) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    T₀ ≤ ((2 * c + 4) * Cext : ℕ) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1)) ∧
    (1 + δ) * (2 * T₀) ≤
      ((lemmaC2Const c D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) :=
  lemma_C_2_whp_arith_gen (cufDenom := 18) hc hD hn hnm hΔ hΔm hlam_hi hlam_gt

/-! ### Stage 2 model and w.h.p. theorems for simple graphs (Lemma C.2) -/

section SimpleLemmaC2

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Lean model of Lemma C.2 (Stage 2 of Corollary C.1, part 1; `small-delta.tex:32-44`).**
Runs `Extend-To(G, χ, λ₀)` (`Vizing/Final/ExtendTo.lean`) with
`λ₀ = smallDeltaLam0 c |V| |E| Δ = max 1 ⌈max(m / Δ^{2c}, m log n / n)⌉`. -/
noncomputable def smallDeltaStage2 (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (c : ℕ) (G : EdgeGraph V E) (χ : E → Option ℕ) :
    ExtendToResult E :=
  extendTo cuf col choices G χ (smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)

/-- **Lemma C.2 (`smallDeltaStage2`, `small-delta.tex:32-44`) — Model correctness and step bounds.**

Given a simple graph `G`, a partial `(G.maxDeg + 1)`-edge coloring `χ`, and `c ≥ 1`:
1. Returns a proper partial `(G.maxDeg + 1)`-edge coloring with at most `λ₀ = smallDeltaLam0 c n m Δ`
   uncolored edges (and at most `λ` uncolored edges).
2. If `λ ≤ λ₀`, executes `0` iterations in `totalSteps = 1`.
3. If `λ₀ < λ`, satisfies `lemma_10_2_model`'s iteration cap, deterministic step bound
   `extendToDetBound`, geometric decay, and per-iteration `Color-U-Fans` invariants. -/
theorem lemma_C_2_model (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (c : ℕ) {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) :
    let res := smallDeltaStage2 cuf col choices c G χ
    let lam := (G.uncolored χ).card
    let m := G.edges.card
    let lam0 := smallDeltaLam0 c (Fintype.card V) m G.maxDeg
    let D_dec := 18 * col.colorDenom
    G.IsPartialColoring (G.maxDeg + 1) res.coloring ∧
    (G.uncolored res.coloring).card ≤ lam0 ∧
    (G.uncolored res.coloring).card ≤ lam ∧
    res.numIters ≤ extendToMaxIters D_dec lam lam0 ∧
    (lam ≤ lam0 → res.numIters = 0 ∧ res.detSteps = 1 ∧ res.randSteps = 0 ∧ res.totalSteps = 1) ∧
    (lam0 < lam → (res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0) ∧
    (∀ (j : ℕ) (hj : j < res.iters.length),
      lam0 < res.iters[j].lamBefore ∧
      (res.iters[j].lamBefore : ℝ) ≤ extendDecay D_dec ^ j * (lam : ℝ) ∧
      (∀ (hj1 : j + 1 < res.iters.length),
        (res.iters[j + 1].lamBefore : ℝ) ≤ extendDecay D_dec * (res.iters[j].lamBefore : ℝ)) ∧
      (res.iters[j].calledColor = true →
        ceilDiv res.iters[j].lamBefore 18 ≤ res.iters[j].ufanCard ∧
        1 ≤ res.iters[j].ufanCard ∧
        2 * res.iters[j].ufanCard ≤ m ∧
        2 ≤ G.maxDeg ∧
        res.iters[j].ufanCard * res.iters[j].randSteps ≤
          res.iters[j].ufanCard * (col.constAct * m) +
            res.iters[j].primeIters * (col.constIter * m)) ∧
      (res.iters[j].calledColor = false →
        res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) :=
  lemma_10_2_model cuf col choices hsimp hχ (one_le_smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)

end SimpleLemmaC2

/-- **Lemma C.2 high-probability bound in `ℝ≥0∞` (general `cufDenom`, covering both simple graphs
and multigraphs):**
combines Lemma 10.2's union bound over Lemma 10.1 (`lemma_10_2_tail_gen`) with
`lemma_C_2_whp_arith_gen`, yielding for every `d : ℕ`:
`1 - (max n 2)^{-(d + 2)} ≤ μ {ω | D_tot + ∑ R_j ω ≤ K_c2 * (d + 2) * (m * (log₂ Δ + 1) + 1)}`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_ennreal_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ), ∀ ω,
      smallDeltaLam0 c n m Δ < lamSeq j ω →
        (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq j ω ≤ smallDeltaLam0 c n m Δ → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ L_lo : ℝ, 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ)))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
  set lam0 := smallDeltaLam0 c n m Δ
  have hm : 1 ≤ m := le_trans hΔ hΔm
  have h0 : 1 ≤ lam0 := one_le_smallDeltaLam0 c n m Δ
  have harith := lemma_C_2_whp_arith_gen (cufDenom := cufDenom) (D_dec := D_dec)
    (constCuf := constCuf) (constUf := constUf) (d := d) hc hD hn hnm hΔ hΔm hlam_hi hlam_gt
  set δ : ℝ := 400 * ((d + 2 : ℕ) : ℝ)
  set T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
  have htail := lemma_10_2_tail_gen ℱ (constCuf := constCuf) (Δ := Δ) hcd hD hcu hm h0 hlam_gt
    hlam_meas hlam_0 hlam_mono hlam_decay hR_zero hR_tail harith.1
  have hbad_real : μ.real {ω | (1 + δ) * (2 * T₀) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    htail.trans harith.2.1
  have hsub : ({ω | (1 + δ) * (2 * T₀) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω})ᶜ ⊆
      {ω | extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact le_trans hω.le harith.2.2.2
  exact prob_ge_one_sub_of_measureReal_compl_le (μ := μ) (n := n) (d := d + 2)
    ((measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top μ _)).trans
      (by simpa [compl_compl] using hbad_real))

/-- **Lemma C.2 high-probability bound in `ℝ≥0∞` for simple graphs (`cufDenom = 18`).**

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ), ∀ ω,
      smallDeltaLam0 c n m Δ < lamSeq j ω →
        (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq j ω ≤ smallDeltaLam0 c n m Δ → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ L_lo : ℝ, 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2Const c D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} :=
  lemma_C_2_whp_ennreal_gen (cufDenom := 18) ℱ hc (by omega) hD hcu hn hnm hΔ hΔm hlam_hi hlam_gt
    hlam_meas hlam_0 hlam_mono hlam_decay hR_zero (by simpa using hR_tail)

/-! ### Stage 2 model and w.h.p. theorems for loopless multigraphs (multigraph Lemma C.2) -/

section MultiLemmaC2

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Lean model of multigraph Lemma C.2 (Stage 2 of Corollary C.1, part 2; `small-delta.tex:109-123`).**
Runs `multiExtendTo(G, χ, λ₀)` (`Vizing/Final/MultiExtendTo.lean`) with
`λ₀ = smallDeltaLam0 c |V| |E| Δ`. -/
noncomputable def multiSmallDeltaStage2 (cuf : MultiConstructUFansAlgo V E)
    (col : MultiColorUFansAlgo V E) (choices : ℕ → col.Choice) (c : ℕ)
    (G : EdgeGraph V E) (χ : E → Option ℕ) : ExtendToResult E :=
  multiExtendTo cuf col choices G χ (smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)

/-- **Multigraph Lemma C.2 (`multiSmallDeltaStage2`) — Model correctness and step bounds.** -/
theorem lemma_C_2_multi_model (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (c : ℕ) {G : EdgeGraph V E}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ) :
    let res := multiSmallDeltaStage2 cuf col choices c G χ
    let lam := (G.uncolored χ).card
    let m := G.edges.card
    let lam0 := smallDeltaLam0 c (Fintype.card V) m G.maxDeg
    let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
    G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
    (G.uncolored res.coloring).card ≤ lam0 ∧
    (G.uncolored res.coloring).card ≤ lam ∧
    res.numIters ≤ extendToMaxIters D_dec lam lam0 ∧
    (lam ≤ lam0 → res.numIters = 0 ∧ res.detSteps = 1 ∧ res.randSteps = 0 ∧ res.totalSteps = 1) ∧
    (lam0 < lam → (res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0) ∧
    (∀ (j : ℕ) (hj : j < res.iters.length),
      lam0 < res.iters[j].lamBefore ∧
      (res.iters[j].lamBefore : ℝ) ≤ extendDecay D_dec ^ j * (lam : ℝ) ∧
      (∀ (hj1 : j + 1 < res.iters.length),
        (res.iters[j + 1].lamBefore : ℝ) ≤ extendDecay D_dec * (res.iters[j].lamBefore : ℝ)) ∧
      (res.iters[j].calledColor = true →
        ceilDiv res.iters[j].lamBefore cuf.cufDenom ≤ res.iters[j].ufanCard ∧
        1 ≤ res.iters[j].ufanCard ∧
        2 * res.iters[j].ufanCard ≤ m ∧
        2 ≤ G.maxDeg ∧
        res.iters[j].ufanCard * res.iters[j].randSteps ≤
          res.iters[j].ufanCard * (col.constAct * m) +
            res.iters[j].primeIters * (col.constIter * m)) ∧
      (res.iters[j].calledColor = false →
        res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) :=
  lemma_10_2_multi_model cuf col choices hχ
    (one_le_smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)

end MultiLemmaC2

/-- **Multigraph Lemma C.2 high-probability bound in `ℝ≥0∞`:**
combines multigraph Lemma 10.2 (`lemma_10_2_multi_tail`) with `lemma_C_2_whp_arith_gen`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_multi_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ), ∀ ω,
      smallDeltaLam0 c n m Δ < lamSeq j ω →
        (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω, lamSeq j ω ≤ smallDeltaLam0 c n m Δ → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ L_lo : ℝ, 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ)))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} :=
  lemma_C_2_whp_ennreal_gen ℱ hc hcd hD hcu hn hnm hΔ hΔm hlam_hi hlam_gt
    hlam_meas hlam_0 hlam_mono hlam_decay hR_zero hR_tail

end Vizing
