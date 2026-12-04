module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Process.Filtration
public import Vizing.Final.Interfaces
public import Vizing.Prob.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Real-number estimates and tail proofs for Lemmas 10.1 and 10.2

This file proves the explicit-constant real-number inequalities and tail bounds for Lemma 10.1
(`Color-U-Fans`) and Lemma 10.2 (`Extend-To`) in Section 10 (`logn.tex:29-91`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* Real-number bridges for `ceilDiv` (`div_le_ceilDiv_real`, `ceilDiv_lt_div_add_one_real`).
* **Lemma 10.1 (`Color-U-Fans`, `logn.tex:29-55`)**: `colorUFansTargetSucc`, `colorUFansConstUf`,
  `colorUFansT0`, expectation bound `colorUFans_expect_le`, tail-threshold reduction
  `colorUFans_tail_iters_ge`, and the tail theorems `lemma_10_1_tail_of_steps` and
  `lemma_10_1_tail_of_steps_condExp`, obtained directly from `Vizing.lemma_10_1_tail_of_setIntegral`
  and `Vizing.lemma_10_1_tail` (`Vizing/Prob/Binomial.lean`, binomial stochastic domination and
  binomial lower-tail bound). (The middle binomial expression at `logn.tex:52` is wrong as written,
  but `Vizing.lemma_10_1_tail` still gives the paper's final bound `exp(-δ λ / 100)`.)
* **Lemma 10.2 (`Extend-To`, `logn.tex:64-91`)**: per-iteration decay `extendDecay` and growth
  factor `extendGamma = 1 / extendDecay`, iteration cap `extendToMaxIters` (`L_max`), finite
  geometric sum `geom_sum_extendDecay_le`, deterministic cost bound `extendToDetBound`,
  `extendToScaleConst`, `extendToT0` with its `O(m (log(λ / λ₀) + 1) + Δ λ)` bound
  `extendToT0_le_linear_log`, the geometric-series bound `extendTo_union_geom_sum_le`, and
  `lemma_10_2_tail` proved by the paper's union bound over the calls of Lemma 10.1 (`logn.tex:84-90`)
  partitioned into disjoint geometric buckets `(λ₀ γ^i, λ₀ γ^{i+1}]`. (Taking the hidden constant
  in `T₀ = O(m (log(λ / λ₀) + 1) + Δ λ)` large enough repairs both the small-`δ` regime of the
  union bound at `logn.tex:86-90` and the `1/18` factor from Lemma 6.2 omitted at `logn.tex:82`.)

**For WordRAM program proofs:** `lemma_10_2_tail_gen` (and `lemma_10_2_tail`) accept arbitrary
program constants `(cufDenom, D_dec, constCuf, constUf)` for `ℝ`-valued costs. For `ℝ≥0∞`-valued
program runtimes `costOf` (equal to `⊤` on a measure-zero non-terminating event), use
`lemma_10_2_tail_gen_ennreal` or `lemma_10_2_tail_ennreal` in `Vizing/Final/ProgramCompositions.lean`
so that diverging runs are excluded automatically rather than mapped to `0` by `⊤.toReal`.
-/

public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Real-number lemmas for `ceilDiv` -/

theorem div_le_ceilDiv_real {a b : ℕ} (hb : 1 ≤ b) :
    (a : ℝ) / (b : ℝ) ≤ (ceilDiv a b : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  rw [div_le_iff₀ hbR]
  have h : a ≤ ceilDiv a b * b := by
    rw [Nat.mul_comm]
    exact le_mul_ceilDiv hb
  exact_mod_cast h

theorem ceilDiv_lt_div_add_one_real {a b : ℕ} (hb : 1 ≤ b) :
    (ceilDiv a b : ℝ) < (a : ℝ) / (b : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have h : b * ceilDiv a b < a + b := mul_ceilDiv_lt_add hb
  have hR : (b : ℝ) * (ceilDiv a b : ℝ) < (a : ℝ) + (b : ℝ) := by exact_mod_cast h
  have hdiv : (ceilDiv a b : ℝ) < ((a : ℝ) + (b : ℝ)) / (b : ℝ) := by
    rw [lt_div_iff₀ hbR, mul_comm]
    exact hR
  have hsplit : ((a : ℝ) + (b : ℝ)) / (b : ℝ) = (a : ℝ) / (b : ℝ) + 1 := by
    rw [add_div, div_self hbR.ne']
  linarith

/-! ### Lemma 10.1 (`Color-U-Fans`) parameters and binomial tail -/

/-- Effective success target `s := max K ⌈λ_fans / 100⌉` for Lemma 10.1, ensuring both `K ≤ s`
(so any run needing at most `K` successes stops before reaching `s` successes) and
`λ_fans / 100 ≤ s` (as required by `Vizing.lemma_10_1_tail`). -/
@[expose] def colorUFansTargetSucc (K lamFans : ℕ) : ℕ :=
  max K (ceilDiv lamFans 100)

theorem colorUFansTargetSucc_pos {K lamFans : ℕ} (hlam : 1 ≤ lamFans) :
    1 ≤ colorUFansTargetSucc K lamFans :=
  le_trans (ceilDiv_pos hlam (by omega)) (le_max_right _ _)

theorem div_hundred_le_colorUFansTargetSucc (K lamFans : ℕ) :
    (lamFans : ℝ) / 100 ≤ (colorUFansTargetSucc K lamFans : ℝ) := by
  have h1 : (lamFans : ℝ) / 100 ≤ (ceilDiv lamFans 100 : ℝ) := by
    simpa using div_le_ceilDiv_real (a := lamFans) (b := 100) (by omega)
  have h2 : (ceilDiv lamFans 100 : ℝ) ≤ (colorUFansTargetSucc K lamFans : ℝ) := by
    exact_mod_cast le_max_right K (ceilDiv lamFans 100)
  linarith

theorem colorUFansTargetSucc_le {K constSucc lamFans : ℕ} (hcs : 1 ≤ constSucc)
    (hK : K ≤ constSucc * lamFans) :
    colorUFansTargetSucc K lamFans ≤ constSucc * lamFans := by
  unfold colorUFansTargetSucc
  refine max_le hK ?_
  have h1 : ceilDiv lamFans 100 ≤ lamFans := by
    rcases Nat.eq_zero_or_pos lamFans with rfl | hpos
    · simp
    · exact (ceilDiv_le_iff (by omega : 1 ≤ 100)).mpr (by omega)
  have h2 : lamFans ≤ constSucc * lamFans := by
    simpa using Nat.mul_le_mul_right lamFans hcs
  omega

/-- Uniform linear-time constant `C_uf := C_act + 4 * C_iter * C_succ` for Lemma 10.1
(`T₀ ≤ C_uf · m`). -/
@[expose] def colorUFansConstUf (constAct constIter constSucc : ℕ) : ℕ :=
  constAct + 4 * constIter * constSucc

theorem colorUFansConstUf_pos {constAct constIter constSucc : ℕ} (ha : 1 ≤ constAct) :
    1 ≤ colorUFansConstUf constAct constIter constSucc := by
  unfold colorUFansConstUf; omega

/-- Expected-time upper bound `T₀ := C_act · m + 4 · C_iter · s · (m / λ_fans)` for Lemma 10.1
with `s = colorUFansTargetSucc K λ_fans`. -/
@[expose] noncomputable def colorUFansT0 (constAct constIter m lamFans K : ℕ) : ℝ :=
  (constAct : ℝ) * (m : ℝ) +
    4 * (constIter : ℝ) * (colorUFansTargetSucc K lamFans : ℝ) * ((m : ℝ) / (lamFans : ℝ))

/-- `T₀ ≤ C_uf · m` whenever `1 ≤ constSucc`, `1 ≤ λ_fans`, and `K ≤ constSucc * λ_fans`. -/
theorem colorUFansT0_le {constAct constIter constSucc m lamFans K : ℕ}
    (hcs : 1 ≤ constSucc) (hlam : 1 ≤ lamFans) (hK : K ≤ constSucc * lamFans) :
    colorUFansT0 constAct constIter m lamFans K ≤
      (colorUFansConstUf constAct constIter constSucc : ℝ) * (m : ℝ) := by
  have hs := colorUFansTargetSucc_le hcs hK
  have hsR : (colorUFansTargetSucc K lamFans : ℝ) ≤ (constSucc : ℝ) * (lamFans : ℝ) := by
    exact_mod_cast hs
  have hlam_pos : (0 : ℝ) < (lamFans : ℝ) := by exact_mod_cast (by omega : 0 < lamFans)
  have hfrac : (colorUFansTargetSucc K lamFans : ℝ) * ((m : ℝ) / (lamFans : ℝ)) ≤
      (constSucc : ℝ) * (m : ℝ) := by
    have h1 : (colorUFansTargetSucc K lamFans : ℝ) * ((m : ℝ) / (lamFans : ℝ)) ≤
        ((constSucc : ℝ) * (lamFans : ℝ)) * ((m : ℝ) / (lamFans : ℝ)) := by
      gcongr
    have h2 : ((constSucc : ℝ) * (lamFans : ℝ)) * ((m : ℝ) / (lamFans : ℝ)) =
        (constSucc : ℝ) * (m : ℝ) := by
      field_simp [hlam_pos.ne']
    linarith
  unfold colorUFansT0 colorUFansConstUf
  push_cast
  have hci : (0 : ℝ) ≤ (constIter : ℝ) := Nat.cast_nonneg _
  nlinarith

/-- Expectation arithmetic for Lemma 10.1: `C_act · m + 4 · C_iter · K · (m / λ_fans) ≤ T₀`. -/
theorem colorUFans_expect_le (constAct constIter m lamFans K : ℕ) :
    (constAct : ℝ) * (m : ℝ) +
      4 * (constIter : ℝ) * (K : ℝ) * ((m : ℝ) / (lamFans : ℝ)) ≤
      colorUFansT0 constAct constIter m lamFans K := by
  unfold colorUFansT0
  have hK_le : (K : ℝ) ≤ (colorUFansTargetSucc K lamFans : ℝ) := by
    exact_mod_cast le_max_left K (ceilDiv lamFans 100)
  have hfac_nn : 0 ≤ 4 * (constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hK_le hfac_nn
  linarith

/-- **Lemma 10.1 tail-threshold reduction:** if the total runtime
`C_act · m + t · C_iter · (m / λ_fans)` is at least `(1 + δ) · 2 T₀` (with `δ > 0`, `m ≥ 1`,
`C_iter ≥ 1`, `λ_fans ≥ 1`), then `t ≥ (1 + δ) · 8 · s` where `s = colorUFansTargetSucc K λ_fans`. -/
theorem colorUFans_tail_iters_ge {constAct constIter m lamFans K : ℕ}
    (hci : 1 ≤ constIter) (hm : 1 ≤ m) (hlam : 1 ≤ lamFans)
    {t : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hT : (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤
      (constAct : ℝ) * (m : ℝ) + t * ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ)))) :
    (1 + δ) * (8 * (colorUFansTargetSucc K lamFans : ℝ)) ≤ t := by
  unfold colorUFansT0 at hT
  have hca_nn : (0 : ℝ) ≤ (constAct : ℝ) * (m : ℝ) := by positivity
  have hstep : (1 + δ) * (8 * (colorUFansTargetSucc K lamFans : ℝ)) *
      ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ))) ≤
      t * ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ))) := by
    nlinarith
  have hfac_pos : 0 < (constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ)) := by
    have h1 : (0 : ℝ) < (constIter : ℝ) := by exact_mod_cast (by omega : 0 < constIter)
    have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have h3 : (0 : ℝ) < (lamFans : ℝ) := by exact_mod_cast (by omega : 0 < lamFans)
    positivity
  exact le_of_mul_le_mul_right hstep hfac_pos

/-- Lift an iteration-count tail bound for `t` to runtime tail bounds at both `colorUFansT0`
and the uniform linear bound `colorUFansConstUf · m`. -/
private theorem colorUFans_steps_tail_of_iters_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {constAct constIter constSucc m lamFans K : ℕ}
    (hci : 1 ≤ constIter) (hcs : 1 ≤ constSucc) (hm : 1 ≤ m) (hlam : 1 ≤ lamFans)
    (hK : K ≤ constSucc * lamFans)
    {t : Ω → ℕ} {T : Ω → ℝ}
    (hT : ∀ ω, T ω ≤ (constAct : ℝ) * (m : ℝ) +
      (t ω : ℝ) * ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ))))
    {δ : ℝ} (hδ : 0 < δ)
    (hbinom : μ.real {ω | (1 + δ) * (8 * (colorUFansTargetSucc K lamFans : ℝ)) ≤ (t ω : ℝ)} ≤
      Real.exp (-δ * (lamFans : ℝ) / 100)) :
    μ.real {ω | (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤ T ω} ≤
      Real.exp (-(δ * (lamFans : ℝ) / 100)) ∧
    μ.real {ω | (1 + δ) * (2 * ((colorUFansConstUf constAct constIter constSucc : ℝ) * (m : ℝ))) ≤
        T ω} ≤ Real.exp (-(δ * (lamFans : ℝ) / 100)) := by
  have hexp_eq : -δ * (lamFans : ℝ) / 100 = -(δ * (lamFans : ℝ) / 100) := by ring
  rw [hexp_eq] at hbinom
  have hsub1 : {ω | (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤ T ω} ⊆
      {ω | (1 + δ) * (8 * (colorUFansTargetSucc K lamFans : ℝ)) ≤ (t ω : ℝ)} := fun ω hω =>
    colorUFans_tail_iters_ge hci hm hlam hδ (le_trans hω (hT ω))
  have htail1 := (measureReal_mono hsub1).trans hbinom
  have hT0_le := colorUFansT0_le (constAct := constAct) (constIter := constIter) (m := m) hcs hlam hK
  have hsub2 : {ω | (1 + δ) *
        (2 * ((colorUFansConstUf constAct constIter constSucc : ℝ) * (m : ℝ))) ≤ T ω} ⊆
      {ω | (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤ T ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢; nlinarith
  exact ⟨htail1, (measureReal_mono hsub2).trans htail1⟩

/-- **Lemma 10.1 runtime tail bound (set-integral form, via `Vizing.lemma_10_1_tail_of_setIntegral`).**

Given adapted `{0, 1}`-valued success indicators `X_0, X_1, …` with conditional success probability
at least `1/4` given `ℱ_i`, stopping iteration count `t` needing at most `K ≤ constSucc * λ_fans`
successes, and total runtime `T ω ≤ C_act · m + t ω · C_iter · (m / λ_fans)`, yields
`Pr[T ≥ (1 + δ) · 2 T₀] ≤ exp(-δ λ_fans / 100)` (and hence also at the uniform `C_uf · m ≥ T₀`)
directly from `Vizing.lemma_10_1_tail_of_setIntegral` (`Vizing/Prob/Binomial.lean`).
(The middle expression at `logn.tex:52` is wrong as written, but dominating `S_{N-1}` by
`Bin(N - 1, 1/4)` and applying the binomial lower-tail bound still gives `exp(-δ λ_fans / 100)`.) -/
theorem lemma_10_1_tail_of_steps
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {constAct constIter constSucc m lamFans K : ℕ}
    (hci : 1 ≤ constIter) (hcs : 1 ≤ constSucc) (hm : 1 ≤ m) (hlam : 1 ≤ lamFans)
    (hK : K ≤ constSucc * lamFans)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i, ∀ A, MeasurableSet[ℱ i] A → μ.real A * (1 / 4 : ℝ) ≤ ∫ ω in A, X i ω ∂μ)
    {t : Ω → ℕ} (ht : ∀ ω (k : ℕ), k < t ω → ∑ i ∈ Finset.range k, X i ω < (K : ℝ))
    {T : Ω → ℝ}
    (hT : ∀ ω, T ω ≤ (constAct : ℝ) * (m : ℝ) +
      (t ω : ℝ) * ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤ T ω} ≤
      Real.exp (-(δ * (lamFans : ℝ) / 100)) ∧
    μ.real {ω | (1 + δ) * (2 * ((colorUFansConstUf constAct constIter constSucc : ℝ) * (m : ℝ))) ≤
        T ω} ≤ Real.exp (-(δ * (lamFans : ℝ) / 100)) :=
  colorUFans_steps_tail_of_iters_tail hci hcs hm hlam hK hT hδ <|
    lemma_10_1_tail_of_setIntegral ℱ hX_meas hX_bin hcond
      (colorUFansTargetSucc_pos hlam) (div_hundred_le_colorUFansTargetSucc K lamFans)
      (fun ω k hk => lt_of_lt_of_le (ht ω k hk) (by exact_mod_cast le_max_left K _)) hδ

/-- Conditional-expectation form of `lemma_10_1_tail_of_steps`, directly invoking
`Vizing.lemma_10_1_tail` (`Vizing/Prob/Binomial.lean`). -/
theorem lemma_10_1_tail_of_steps_condExp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {constAct constIter constSucc m lamFans K : ℕ}
    (hci : 1 ≤ constIter) (hcs : 1 ≤ constSucc) (hm : 1 ≤ m) (hlam : 1 ≤ lamFans)
    (hK : K ≤ constSucc * lamFans)
    {X : ℕ → Ω → ℝ}
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i, (fun _ => (1 / 4 : ℝ)) ≤ᵐ[μ] μ[X i | ℱ i])
    {t : Ω → ℕ} (ht : ∀ ω (k : ℕ), k < t ω → ∑ i ∈ Finset.range k, X i ω < (K : ℝ))
    {T : Ω → ℝ}
    (hT : ∀ ω, T ω ≤ (constAct : ℝ) * (m : ℝ) +
      (t ω : ℝ) * ((constIter : ℝ) * ((m : ℝ) / (lamFans : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (2 * colorUFansT0 constAct constIter m lamFans K) ≤ T ω} ≤
      Real.exp (-(δ * (lamFans : ℝ) / 100)) ∧
    μ.real {ω | (1 + δ) * (2 * ((colorUFansConstUf constAct constIter constSucc : ℝ) * (m : ℝ))) ≤
        T ω} ≤ Real.exp (-(δ * (lamFans : ℝ) / 100)) :=
  colorUFans_steps_tail_of_iters_tail hci hcs hm hlam hK hT hδ <|
    lemma_10_1_tail ℱ hX_meas hX_bin hcond
      (colorUFansTargetSucc_pos hlam) (div_hundred_le_colorUFansTargetSucc K lamFans)
      (fun ω k hk => lt_of_lt_of_le (ht ω k hk) (by exact_mod_cast le_max_left K _)) hδ

/-! ### Lemma 10.2 (`Extend-To`) iteration bound and union bound over Lemma 10.1 -/

/-- Per-iteration decay factor `(D_dec - 1) / D_dec = 1 - 1 / D_dec` of `Extend-To`
(where `D_dec = 18 * col.colorDenom`). -/
@[expose] noncomputable def extendDecay (D_dec : ℕ) : ℝ :=
  ((D_dec - 1 : ℕ) : ℝ) / (D_dec : ℝ)

/-- Inverse per-iteration decay factor `γ := D_dec / (D_dec - 1) > 1` (`logn.tex:87`). -/
@[expose] noncomputable def extendGamma (D_dec : ℕ) : ℝ :=
  (D_dec : ℝ) / ((D_dec - 1 : ℕ) : ℝ)

theorem extendDecay_pos {D_dec : ℕ} (hD : 2 ≤ D_dec) : 0 < extendDecay D_dec := by
  unfold extendDecay
  have h1 : (0 : ℝ) < ((D_dec - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_dec - 1)
  have h2 : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  positivity

theorem extendGamma_gt_one {D_dec : ℕ} (hD : 2 ≤ D_dec) : 1 < extendGamma D_dec := by
  unfold extendGamma
  have h1 : (0 : ℝ) < ((D_dec - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_dec - 1)
  rw [one_lt_div h1]
  exact_mod_cast (by omega : D_dec - 1 < D_dec)

theorem extendDecay_mul_gamma {D_dec : ℕ} (hD : 2 ≤ D_dec) :
    extendDecay D_dec * extendGamma D_dec = 1 := by
  unfold extendDecay extendGamma
  have h1 : ((D_dec - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : D_dec - 1 ≠ 0)
  have h2 : (D_dec : ℝ) ≠ 0 := by exact_mod_cast (by omega : D_dec ≠ 0)
  field_simp [h1, h2]

theorem one_add_inv_le_extendGamma {D_dec : ℕ} (hD : 2 ≤ D_dec) :
    1 + 1 / (D_dec : ℝ) ≤ extendGamma D_dec := by
  unfold extendGamma
  have h1 : (0 : ℝ) < ((D_dec - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < D_dec - 1)
  have h2 : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hsub : ((D_dec - 1 : ℕ) : ℝ) = (D_dec : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one]
  rw [le_div_iff₀ h1, hsub]
  have hmul : (1 + 1 / (D_dec : ℝ)) * ((D_dec : ℝ) - 1) = (D_dec : ℝ) - 1 / (D_dec : ℝ) := by
    field_simp [h2.ne']
    ring
  rw [hmul]
  have : 0 < 1 / (D_dec : ℝ) := by positivity
  linarith

/-- Lower bound `1 / D_dec ≤ log (extendGamma D_dec)` (from `1 - x ≤ exp(-x)` at `x = 1 / D_dec`). -/
theorem inv_le_log_extendGamma {D_dec : ℕ} (hD : 2 ≤ D_dec) :
    1 / (D_dec : ℝ) ≤ Real.log (extendGamma D_dec) := by
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hdec_eq : extendDecay D_dec = 1 - 1 / (D_dec : ℝ) := by
    unfold extendDecay
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one, sub_div, div_self hD_pos.ne']
  have hexp : extendDecay D_dec ≤ Real.exp (-(1 / (D_dec : ℝ))) := by
    rw [hdec_eq]
    have h := Real.add_one_le_exp (-(1 / (D_dec : ℝ)))
    linarith
  have hlog := Real.log_le_log (extendDecay_pos hD) hexp
  rw [Real.log_exp] at hlog
  have hinv : extendGamma D_dec = (extendDecay D_dec)⁻¹ := by
    unfold extendDecay extendGamma
    rw [inv_div]
  rw [hinv, Real.log_inv]
  linarith

/-- Deterministic upper bound `L_max` on the number of active iterations of `Extend-To(G, χ, λ₀)`
starting from `λ` uncolored edges with per-iteration decay denominator `D_dec ≥ 2`. -/
@[expose] noncomputable def extendToMaxIters (D_dec lam lam0 : ℕ) : ℕ :=
  if lam ≤ lam0 ∨ lam0 = 0 ∨ D_dec < 2 then 0
  else Nat.ceil (Real.log ((lam : ℝ) / (lam0 : ℝ)) / Real.log (extendGamma D_dec))

theorem extendToMaxIters_eq_zero_of_le {D_dec lam lam0 : ℕ} (h : lam ≤ lam0) :
    extendToMaxIters D_dec lam lam0 = 0 := by
  simp [extendToMaxIters, h]

theorem extendToMaxIters_pos {D_dec lam lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    (hlt : lam0 < lam) : 1 ≤ extendToMaxIters D_dec lam lam0 := by
  have hnot : ¬ (lam ≤ lam0 ∨ lam0 = 0 ∨ D_dec < 2) := by omega
  simp only [extendToMaxIters, hnot, ↓reduceIte]
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
  have hgt1 : (1 : ℝ) < (lam : ℝ) / (lam0 : ℝ) := by
    rw [one_lt_div hlam0_pos]
    exact_mod_cast hlt
  have hnum_pos : 0 < Real.log ((lam : ℝ) / (lam0 : ℝ)) := Real.log_pos hgt1
  have hden_pos : 0 < Real.log (extendGamma D_dec) := Real.log_pos (extendGamma_gt_one hD)
  exact Nat.ceil_pos.mpr (div_pos hnum_pos hden_pos)

/-- After `L_max = extendToMaxIters D_dec lam lam0` active iterations,
`extendDecay D_dec ^ L_max * lam ≤ lam0` (equivalently `lam ≤ lam0 * extendGamma D_dec ^ L_max`). -/
theorem extendToMaxIters_decay_le {D_dec lam lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    (hlt : lam0 < lam) :
    extendDecay D_dec ^ (extendToMaxIters D_dec lam lam0) * (lam : ℝ) ≤ (lam0 : ℝ) := by
  have hnot : ¬ (lam ≤ lam0 ∨ lam0 = 0 ∨ D_dec < 2) := by omega
  set L := extendToMaxIters D_dec lam lam0
  have hL_eq : L = Nat.ceil (Real.log ((lam : ℝ) / (lam0 : ℝ)) / Real.log (extendGamma D_dec)) := by
    simp only [L, extendToMaxIters, hnot, ↓reduceIte]
  have hden_pos : 0 < Real.log (extendGamma D_dec) := Real.log_pos (extendGamma_gt_one hD)
  have hL_ge : Real.log ((lam : ℝ) / (lam0 : ℝ)) / Real.log (extendGamma D_dec) ≤ (L : ℝ) := by
    rw [hL_eq]; exact Nat.le_ceil _
  have hmul : Real.log ((lam : ℝ) / (lam0 : ℝ)) ≤ (L : ℝ) * Real.log (extendGamma D_dec) :=
    (div_le_iff₀ hden_pos).mp hL_ge
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
  have hdiv_pos : (0 : ℝ) < (lam : ℝ) / (lam0 : ℝ) := div_pos hlam_pos hlam0_pos
  have hexp := Real.exp_le_exp.mpr hmul
  rw [Real.exp_log hdiv_pos] at hexp
  have hgam_pos : 0 < extendGamma D_dec := lt_trans zero_lt_one (extendGamma_gt_one hD)
  have hpow : Real.exp ((L : ℝ) * Real.log (extendGamma D_dec)) = extendGamma D_dec ^ L := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hgam_pos L)]
  rw [hpow] at hexp
  have hprod : extendDecay D_dec ^ L * extendGamma D_dec ^ L = 1 := by
    rw [← mul_pow, extendDecay_mul_gamma hD, one_pow]
  have hdecay_nn : 0 ≤ extendDecay D_dec ^ L := pow_nonneg (extendDecay_pos hD).le L
  have h1 : extendDecay D_dec ^ L * ((lam : ℝ) / (lam0 : ℝ)) ≤
      extendDecay D_dec ^ L * extendGamma D_dec ^ L :=
    mul_le_mul_of_nonneg_left hexp hdecay_nn
  rw [hprod] at h1
  have h2 : extendDecay D_dec ^ L * (lam : ℝ) / (lam0 : ℝ) ≤ 1 := by
    simpa [mul_div_assoc] using h1
  exact (div_le_one hlam0_pos).mp h2

/-- Equivalent form of `extendToMaxIters_decay_le`:
`(lam : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ extendToMaxIters D_dec lam lam0`. -/
theorem lam_le_lam0_mul_gamma_pow {D_dec lam lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    (hlt : lam0 < lam) :
    (lam : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ extendToMaxIters D_dec lam lam0 := by
  set L := extendToMaxIters D_dec lam lam0
  have hdec := extendToMaxIters_decay_le hD h0 hlt
  have hgam_pos : 0 < extendGamma D_dec := lt_trans zero_lt_one (extendGamma_gt_one hD)
  have hpow_pos : 0 < extendGamma D_dec ^ L := pow_pos hgam_pos L
  have h1 := mul_le_mul_of_nonneg_right hdec hpow_pos.le
  have hprod : extendDecay D_dec ^ L * (lam : ℝ) * extendGamma D_dec ^ L = (lam : ℝ) := by
    have hmul : extendDecay D_dec ^ L * extendGamma D_dec ^ L = 1 := by
      rw [← mul_pow, extendDecay_mul_gamma hD, one_pow]
    calc extendDecay D_dec ^ L * (lam : ℝ) * extendGamma D_dec ^ L
        = (extendDecay D_dec ^ L * extendGamma D_dec ^ L) * (lam : ℝ) := by ring
      _ = 1 * (lam : ℝ) := by rw [hmul]
      _ = (lam : ℝ) := one_mul _
  linarith

/-- Upper bound `L_max ≤ D_dec · log(lam / lam0) + 1`. -/
theorem extendToMaxIters_le {D_dec lam lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    (hle : lam0 ≤ lam) :
    (extendToMaxIters D_dec lam lam0 : ℝ) ≤
      (D_dec : ℝ) * Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1 := by
  by_cases heq : lam ≤ lam0
  · rw [extendToMaxIters_eq_zero_of_le heq, Nat.cast_zero]
    have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
    have hge1 : (1 : ℝ) ≤ (lam : ℝ) / (lam0 : ℝ) := by
      rw [one_le_div hlam0_pos]; exact_mod_cast hle
    have hlog_nn : 0 ≤ Real.log ((lam : ℝ) / (lam0 : ℝ)) := Real.log_nonneg hge1
    have hD_nn : (0 : ℝ) ≤ (D_dec : ℝ) := Nat.cast_nonneg _
    nlinarith
  · have hnot : ¬ (lam ≤ lam0 ∨ lam0 = 0 ∨ D_dec < 2) := by omega
    simp only [extendToMaxIters, hnot, ↓reduceIte]
    have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
    have hge1 : (1 : ℝ) ≤ (lam : ℝ) / (lam0 : ℝ) := by
      rw [one_le_div hlam0_pos]; exact_mod_cast hle
    have hnum_nn : 0 ≤ Real.log ((lam : ℝ) / (lam0 : ℝ)) := Real.log_nonneg hge1
    have hden_ge : 1 / (D_dec : ℝ) ≤ Real.log (extendGamma D_dec) := inv_le_log_extendGamma hD
    have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
    have hden_pos : 0 < Real.log (extendGamma D_dec) := lt_of_lt_of_le (by positivity) hden_ge
    have hdiv_le : Real.log ((lam : ℝ) / (lam0 : ℝ)) / Real.log (extendGamma D_dec) ≤
        (D_dec : ℝ) * Real.log ((lam : ℝ) / (lam0 : ℝ)) := by
      rw [div_le_iff₀ hden_pos]
      have h1 : (1 / (D_dec : ℝ)) * ((D_dec : ℝ) * Real.log ((lam : ℝ) / (lam0 : ℝ))) =
          Real.log ((lam : ℝ) / (lam0 : ℝ)) := by
        field_simp [hD_pos.ne']
      have h2 := mul_le_mul_of_nonneg_right hden_ge
        (mul_nonneg hD_pos.le hnum_nn)
      linarith
    have hceil_lt : (Nat.ceil (Real.log ((lam : ℝ) / (lam0 : ℝ)) /
        Real.log (extendGamma D_dec)) : ℝ) <
        Real.log ((lam : ℝ) / (lam0 : ℝ)) / Real.log (extendGamma D_dec) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hnum_nn hden_pos.le)
    linarith

/-- Finite geometric series bound for `extendDecay D_dec`:
`∑_{j < k} extendDecay D_dec ^ j ≤ D_dec`. -/
theorem geom_sum_extendDecay_le {D_dec : ℕ} (hD : 2 ≤ D_dec) (k : ℕ) :
    ∑ j ∈ Finset.range k, extendDecay D_dec ^ j ≤ (D_dec : ℝ) := by
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hdec_eq : extendDecay D_dec = 1 - 1 / (D_dec : ℝ) := by
    unfold extendDecay
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one, sub_div, div_self hD_pos.ne']
  have hne : extendDecay D_dec ≠ 1 := by
    rw [hdec_eq]
    have : 0 < 1 / (D_dec : ℝ) := by positivity
    linarith
  rw [geom_sum_eq hne]
  have hpow_nn : 0 ≤ extendDecay D_dec ^ k := pow_nonneg (extendDecay_pos hD).le k
  have hden : extendDecay D_dec - 1 = -(1 / (D_dec : ℝ)) := by rw [hdec_eq]; ring
  rw [hden, div_neg, neg_le_iff_add_nonneg]
  have hdiv : (extendDecay D_dec ^ k - 1) / (1 / (D_dec : ℝ)) =
      (extendDecay D_dec ^ k - 1) * (D_dec : ℝ) := by
    field_simp [hD_pos.ne']
  rw [hdiv]
  nlinarith

/-- Deterministic cost bound `D_tot` across all iterations of `Extend-To`:
`D_tot := (2 C_cuf + 3) · L_max · m + D_dec · C_cuf · Δ · λ`. -/
@[expose] noncomputable def extendToDetBound (D_dec constCuf m Δ lam lam0 : ℕ) : ℝ :=
  (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0 : ℝ) * (m : ℝ) +
    (D_dec : ℝ) * (constCuf : ℝ) * (Δ : ℝ) * (lam : ℝ)

/-- Hidden constant `c := 100 * cufDenom * D_dec + 1` in `T₀` of Lemma 10.2 (`logn.tex:67, 84-90`)
for a `Construct-U-Fans` denominator `cufDenom ≥ 1`, chosen large enough that the geometric-series
union bound holds for every `δ > 0` and `λ₀ ≥ 1`. -/
@[expose] def extendToScaleConstGen (cufDenom D_dec : ℕ) : ℕ :=
  100 * cufDenom * D_dec + 1

/-- Hidden constant `c := 1800 * D_dec + 1` in `T₀` of Lemma 10.2 (`logn.tex:67, 84-90`) for
`cufDenom = 18`. -/
@[expose] def extendToScaleConst (D_dec : ℕ) : ℕ :=
  extendToScaleConstGen 18 D_dec

/-- Expected-time parameter `T₀ := D_tot + c · L_max · (C_uf · m)` for Lemma 10.2 with general
`Construct-U-Fans` denominator `cufDenom`. -/
@[expose] noncomputable def extendToT0Gen (cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ) : ℝ :=
  extendToDetBound D_dec constCuf m Δ lam lam0 +
    (extendToScaleConstGen cufDenom D_dec : ℝ) * (extendToMaxIters D_dec lam lam0 : ℝ) *
      ((constUf : ℝ) * (m : ℝ))

/-- Expected-time parameter `T₀ := D_tot + c · L_max · (C_uf · m)` for Lemma 10.2
(`logn.tex:67, 84-90`) at `cufDenom = 18`. -/
@[expose] noncomputable def extendToT0 (D_dec constCuf constUf m Δ lam lam0 : ℕ) : ℝ :=
  extendToT0Gen 18 D_dec constCuf constUf m Δ lam lam0

/-- Explicit constant `C_ext` for `extendToT0Gen ≤ C_ext · (m (log(λ/λ₀) + 1) + Δ λ)`. -/
@[expose] def extendToConstGen (cufDenom D_dec constCuf constUf : ℕ) : ℕ :=
  D_dec * (2 * constCuf + 3 + extendToScaleConstGen cufDenom D_dec * constUf)

/-- Explicit constant `C_ext` for `extendToT0 ≤ C_ext · (m (log(λ/λ₀) + 1) + Δ λ)` at
`cufDenom = 18`. -/
@[expose] def extendToConst (D_dec constCuf constUf : ℕ) : ℕ :=
  extendToConstGen 18 D_dec constCuf constUf

theorem extendToConstGen_pos {cufDenom D_dec constCuf constUf : ℕ} (hD : 2 ≤ D_dec) :
    1 ≤ extendToConstGen cufDenom D_dec constCuf constUf := by
  unfold extendToConstGen
  exact Nat.mul_pos (by omega) (by omega)

theorem extendToConst_pos {D_dec constCuf constUf : ℕ} (hD : 2 ≤ D_dec) :
    1 ≤ extendToConst D_dec constCuf constUf :=
  extendToConstGen_pos hD

/-- `extendToT0Gen ≤ C_ext · (m · (log(λ/λ₀) + 1) + Δ · λ)` for `2 ≤ D_dec` and `1 ≤ λ₀ ≤ λ`. -/
theorem extendToT0Gen_le_linear_log {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0) (hle : lam0 ≤ lam) :
    extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0 ≤
      (extendToConstGen cufDenom D_dec constCuf constUf : ℝ) *
        ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ)) := by
  have hL := extendToMaxIters_le hD h0 hle
  have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
  have hlog_nn : 0 ≤ Real.log ((lam : ℝ) / (lam0 : ℝ)) :=
    Real.log_nonneg ((one_le_div hlam0_pos).mpr (by exact_mod_cast hle))
  have hD_ge1 : (1 : ℝ) ≤ (D_dec : ℝ) := by exact_mod_cast (by omega : 1 ≤ D_dec)
  have hL_le : (extendToMaxIters D_dec lam lam0 : ℝ) ≤
      (D_dec : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) := by nlinarith
  unfold extendToT0Gen extendToDetBound extendToConstGen
  push_cast
  have hcc : (0 : ℝ) ≤ (constCuf : ℝ) := Nat.cast_nonneg _
  have hcu : (0 : ℝ) ≤ (constUf : ℝ) := Nat.cast_nonneg _
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
  have hlam_nn : (0 : ℝ) ≤ (lam : ℝ) := Nat.cast_nonneg _
  have hsc_nn : (0 : ℝ) ≤ (extendToScaleConstGen cufDenom D_dec : ℝ) := Nat.cast_nonneg _
  have hfac_nn : 0 ≤ (2 * (constCuf : ℝ) + 3 + (extendToScaleConstGen cufDenom D_dec : ℝ) * (constUf : ℝ)) *
      (m : ℝ) := by positivity
  have hpart1 : (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0 : ℝ) * (m : ℝ) +
      (extendToScaleConstGen cufDenom D_dec : ℝ) * (extendToMaxIters D_dec lam lam0 : ℝ) *
        ((constUf : ℝ) * (m : ℝ)) ≤
      (D_dec : ℝ) * (2 * (constCuf : ℝ) + 3 + (extendToScaleConstGen cufDenom D_dec : ℝ) * (constUf : ℝ)) *
        ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1)) := by
    have hmul := mul_le_mul_of_nonneg_right hL_le hfac_nn
    linarith
  have hpart2 : (D_dec : ℝ) * (constCuf : ℝ) * (Δ : ℝ) * (lam : ℝ) ≤
      (D_dec : ℝ) * (2 * (constCuf : ℝ) + 3 + (extendToScaleConstGen cufDenom D_dec : ℝ) * (constUf : ℝ)) *
        ((Δ : ℝ) * (lam : ℝ)) := by
    have hcoeff : (D_dec : ℝ) * (constCuf : ℝ) ≤
        (D_dec : ℝ) * (2 * (constCuf : ℝ) + 3 + (extendToScaleConstGen cufDenom D_dec : ℝ) * (constUf : ℝ)) := by
      have : (constCuf : ℝ) ≤
          2 * (constCuf : ℝ) + 3 + (extendToScaleConstGen cufDenom D_dec : ℝ) * (constUf : ℝ) := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by linarith)
    have hprod_nn : (0 : ℝ) ≤ (Δ : ℝ) * (lam : ℝ) := by positivity
    nlinarith
  linarith

/-- `extendToT0 ≤ C_ext · (m · (log(λ/λ₀) + 1) + Δ · λ)` for `2 ≤ D_dec` and `1 ≤ λ₀ ≤ λ`. -/
theorem extendToT0_le_linear_log {D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0) (hle : lam0 ≤ lam) :
    extendToT0 D_dec constCuf constUf m Δ lam lam0 ≤
      (extendToConst D_dec constCuf constUf : ℝ) *
        ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ)) :=
  extendToT0Gen_le_linear_log hD h0 hle

/-- Expectation arithmetic for Lemma 10.2 (general `cufDenom`):
`D_tot + L_max · (C_uf · m) ≤ T₀`. -/
theorem extendToGen_expect_le (cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ) :
    extendToDetBound D_dec constCuf m Δ lam lam0 +
      (extendToMaxIters D_dec lam lam0 : ℝ) * ((constUf : ℝ) * (m : ℝ)) ≤
      extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0 := by
  unfold extendToT0Gen extendToScaleConstGen
  push_cast
  have hnn : 0 ≤ (extendToMaxIters D_dec lam lam0 : ℝ) * ((constUf : ℝ) * (m : ℝ)) := by positivity
  have hc_nn : (0 : ℝ) ≤ 100 * (cufDenom : ℝ) * (D_dec : ℝ) := by positivity
  nlinarith

/-- Expectation arithmetic for Lemma 10.2: `D_tot + L_max · (C_uf · m) ≤ T₀`. -/
theorem extendTo_expect_le (D_dec constCuf constUf m Δ lam lam0 : ℕ) :
    extendToDetBound D_dec constCuf m Δ lam lam0 +
      (extendToMaxIters D_dec lam lam0 : ℝ) * ((constUf : ℝ) * (m : ℝ)) ≤
      extendToT0 D_dec constCuf constUf m Δ lam lam0 :=
  extendToGen_expect_le 18 D_dec constCuf constUf m Δ lam lam0

/-- **Geometric-series bound for Lemma 10.2's union bound (`logn.tex:86-90`, general `cufDenom`):**
for `1 ≤ cufDenom`, `2 ≤ D_dec`, `1 ≤ lam0`, `δ > 0`, `c = extendToScaleConstGen cufDenom D_dec`,
and `δ' = (c - 1) + c · δ`, the finite geometric sum over `i < L` satisfies
`∑_{i < L} exp(-δ' · lam0 · γ^i / (100 · cufDenom)) ≤ exp(-δ · lam0 / 200)`. -/
theorem extendTo_union_geom_sum_le_gen {cufDenom D_dec lam0 : ℕ} (hcd : 1 ≤ cufDenom)
    (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0) {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    let c := extendToScaleConstGen cufDenom D_dec
    let δ' : ℝ := ((c - 1 : ℕ) : ℝ) + (c : ℝ) * δ
    ∑ i ∈ Finset.range L,
        Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / ((100 * cufDenom : ℕ) : ℝ))) ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  intro c δ'
  set B : ℝ := ((100 * cufDenom : ℕ) : ℝ)
  set x : ℝ := δ' * (lam0 : ℝ) / B
  set c₀ : ℝ := 1 / (D_dec : ℝ)
  have hB_pos : 0 < B := by unfold B; exact_mod_cast (by omega : 0 < 100 * cufDenom)
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hc₀_pos : 0 < c₀ := by unfold c₀; positivity
  have hlam0_ge1 : (1 : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast h0
  have hcm1 : ((c - 1 : ℕ) : ℝ) = B * (D_dec : ℝ) := by
    unfold c extendToScaleConstGen B
    push_cast
    ring
  have hc_val : (c : ℝ) = B * (D_dec : ℝ) + 1 := by
    unfold c extendToScaleConstGen B
    push_cast
    ring
  have hδ'_pos : 0 < δ' := by
    unfold δ'; rw [hcm1, hc_val]; positivity
  have hx_pos : 0 < x := by unfold x; positivity
  -- Step 1: `γ^i ≥ 1 + i * c₀` by Bernoulli's inequality (`one_add_mul_le_pow`)
  have hterm : ∀ i ∈ Finset.range L,
      Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / B)) ≤
        Real.exp (-x) * (Real.exp (-(x * c₀))) ^ i := by
    intro i _
    have h1 : 1 + (i : ℝ) * c₀ ≤ (1 + c₀) ^ i :=
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ c₀) i
    have h2 : (1 + c₀) ^ i ≤ extendGamma D_dec ^ i :=
      pow_le_pow_left₀ (by linarith) (one_add_inv_le_extendGamma hD) i
    have hbern : 1 + (i : ℝ) * c₀ ≤ extendGamma D_dec ^ i := le_trans h1 h2
    have hmul : x * (1 + (i : ℝ) * c₀) ≤ x * extendGamma D_dec ^ i :=
      mul_le_mul_of_nonneg_left hbern hx_pos.le
    have hrew1 : -(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / B) =
        -(x * extendGamma D_dec ^ i) := by
      unfold x; ring
    have hrew2 : Real.exp (-x) * (Real.exp (-(x * c₀))) ^ i =
        Real.exp (-(x * (1 + (i : ℝ) * c₀))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [hrew1, hrew2]
    exact Real.exp_le_exp.mpr (by linarith)
  -- Step 2: sum the geometric series `∑_{i < L} r^i ≤ 1 / (1 - r)` with `r = exp(-x * c₀)`
  set r : ℝ := Real.exp (-(x * c₀))
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hsum_le : ∑ i ∈ Finset.range L,
        Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / B)) ≤
      Real.exp (-x) / (1 - r) := by
    calc ∑ i ∈ Finset.range L, Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / B))
        ≤ ∑ i ∈ Finset.range L, Real.exp (-x) * r ^ i := Finset.sum_le_sum hterm
      _ = Real.exp (-x) * ∑ i ∈ Finset.range L, r ^ i := (Finset.mul_sum _ _ _).symm
      _ = Real.exp (-x) * ((r ^ L - 1) / (r - 1)) := by rw [geom_sum_eq hr_lt1.ne]
      _ ≤ Real.exp (-x) * (1 / (1 - r)) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          have hrL_nn : 0 ≤ r ^ L := pow_nonneg (Real.exp_pos _).le L
          have hden_pos : 0 < 1 - r := by linarith
          have heq : (r ^ L - 1) / (r - 1) = (1 - r ^ L) / (1 - r) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          rw [heq]
          exact div_le_div_of_nonneg_right (by linarith) hden_pos.le
      _ = Real.exp (-x) / (1 - r) := by ring
  -- Step 3: `x * c₀ ≥ 1 ≥ log 2` so `1 / (1 - r) ≤ 2`, and `exp(-x) ≤ (1/2) * exp(-δ * lam0 / 200)`
  have hlog2_le1 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
  have hxc₀_ge1 : 1 ≤ x * c₀ := by
    have hrew : x * c₀ = ((B * (D_dec : ℝ) + (c : ℝ) * δ) * (lam0 : ℝ)) / (B * (D_dec : ℝ)) := by
      unfold x c₀ δ'; rw [hcm1]; field_simp [hD_pos.ne', hB_pos.ne']
    rw [hrew, one_le_div (by positivity)]
    have hc_pos : (0 : ℝ) ≤ (c : ℝ) * δ := by positivity
    nlinarith
  have hhalf : Real.exp (-Real.log 2) = 1 / 2 := by
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hr_le_half : r ≤ 1 / 2 := by
    have h1 : Real.exp (-(x * c₀)) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by linarith)
    simpa [r, hhalf] using h1
  have hinv_le2 : 1 / (1 - r) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hx_split : -x = -((D_dec : ℝ) * (lam0 : ℝ)) + -((c : ℝ) * δ * (lam0 : ℝ) / B) := by
    unfold x δ'; rw [hcm1]; field_simp [hB_pos.ne']; ring
  have hexp_first : Real.exp (-((D_dec : ℝ) * (lam0 : ℝ))) ≤ 1 / 2 := by
    have hD_ge2 : (2 : ℝ) ≤ (D_dec : ℝ) := by exact_mod_cast hD
    have h1 : Real.exp (-((D_dec : ℝ) * (lam0 : ℝ))) ≤ Real.exp (-Real.log 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    simpa [hhalf] using h1
  have hexp_second : Real.exp (-((c : ℝ) * δ * (lam0 : ℝ) / B)) ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
    apply Real.exp_le_exp.mpr
    have hD_ge2 : (2 : ℝ) ≤ (D_dec : ℝ) := by exact_mod_cast hD
    have hdl_nn : 0 ≤ δ * (lam0 : ℝ) := by positivity
    have hratio : 1 / 200 ≤ (c : ℝ) / B := by
      rw [div_le_div_iff₀ (by norm_num) hB_pos, hc_val]
      nlinarith
    have hmul : (1 / 200) * (δ * (lam0 : ℝ)) ≤ ((c : ℝ) / B) * (δ * (lam0 : ℝ)) :=
      mul_le_mul_of_nonneg_right hratio hdl_nn
    have hrew : ((c : ℝ) / B) * (δ * (lam0 : ℝ)) = (c : ℝ) * δ * (lam0 : ℝ) / B := by ring
    linarith
  have hexp_x : Real.exp (-x) ≤ (1 / 2) * Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
    rw [hx_split, Real.exp_add]
    exact mul_le_mul hexp_first hexp_second (Real.exp_pos _).le (by norm_num)
  calc ∑ i ∈ Finset.range L, Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / B))
      ≤ Real.exp (-x) / (1 - r) := hsum_le
    _ = Real.exp (-x) * (1 / (1 - r)) := by ring
    _ ≤ ((1 / 2) * Real.exp (-(δ * (lam0 : ℝ) / 200))) * 2 :=
        mul_le_mul hexp_x hinv_le2 (by positivity) (by positivity)
    _ = Real.exp (-(δ * (lam0 : ℝ) / 200)) := by ring

/-- **Geometric-series bound for Lemma 10.2's union bound (`logn.tex:86-90`):**
for `2 ≤ D_dec`, `1 ≤ lam0`, `δ > 0`, `c = extendToScaleConst D_dec`, and
`δ' = (c - 1) + c · δ`, the finite geometric sum over `i < L` satisfies
`∑_{i < L} exp(-δ' · lam0 · γ^i / 1800) ≤ exp(-δ · lam0 / 200)`. -/
theorem extendTo_union_geom_sum_le {D_dec lam0 : ℕ} (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0)
    {δ : ℝ} (hδ : 0 < δ) (L : ℕ) :
    let c := extendToScaleConst D_dec
    let δ' : ℝ := ((c - 1 : ℕ) : ℝ) + (c : ℝ) * δ
    ∑ i ∈ Finset.range L, Real.exp (-(δ' * ((lam0 : ℝ) * extendGamma D_dec ^ i) / 1800)) ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  simpa [extendToScaleConst] using
    extendTo_union_geom_sum_le_gen (cufDenom := 18) (by omega) hD h0 hδ L

/-- Helper: every real `y` in `(lam0, lam0 * γ^L]` lies in `(lam0 * γ^i, lam0 * γ^(i+1)]` for
some `i < L`. -/
private lemma exists_geom_bucket {lam0 γ y : ℝ} :
    ∀ L : ℕ, lam0 < y → y ≤ lam0 * γ ^ L →
      ∃ i < L, lam0 * γ ^ i < y ∧ y ≤ lam0 * γ ^ (i + 1) := by
  intro L
  induction L with
  | zero =>
    intro hlt hle
    simp at hle
    linarith
  | succ k ih =>
    intro hlt hle
    by_cases hmid : y ≤ lam0 * γ ^ k
    · obtain ⟨i, hi, h1, h2⟩ := ih hlt hmid
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩
    · push Not at hmid
      exact ⟨k, Nat.lt_succ_self k, hmid, hle⟩

/-- **Lemma 10.2 tail bound (`logn.tex:64-91`, general `cufDenom`) via the paper's union bound over
Lemma 10.1.**

Generalizes `lemma_10_2_tail` to any `Construct-U-Fans` denominator `cufDenom ≥ 1` (covering both
simple graphs at `cufDenom = 18` and multigraphs with Lemma A.7's constant `cufDenom`). -/
theorem lemma_10_2_tail_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m)
    (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (2 * extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  set L := extendToMaxIters D_dec lam lam0
  set D := extendToDetBound D_dec constCuf m Δ lam lam0
  set T'_0 : ℝ := (constUf : ℝ) * (m : ℝ)
  set c := extendToScaleConstGen cufDenom D_dec
  set T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
  set δ' : ℝ := ((c - 1 : ℕ) : ℝ) + (c : ℝ) * δ
  set γ : ℝ := extendGamma D_dec
  have hL_pos : 1 ≤ L := extendToMaxIters_pos hD h0 hlt
  have hγ_gt1 : 1 < γ := extendGamma_gt_one hD
  have hT'_0_pos : 0 < T'_0 := by
    have h1 : (0 : ℝ) < (constUf : ℝ) := by exact_mod_cast (by omega : 0 < constUf)
    have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  have hδ'_pos : 0 < δ' := by
    have hc1 : 1 ≤ c := by unfold c extendToScaleConstGen; omega
    have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
    unfold δ'; positivity
  have h1δ' : 1 + δ' = (c : ℝ) * (1 + δ) := by
    have hc1 : 1 ≤ c := by unfold c extendToScaleConstGen; omega
    unfold δ'
    rw [Nat.cast_sub hc1, Nat.cast_one]
    ring
  -- Monotonicity of `lamSeq` across arbitrary `j₁ ≤ j₂ ≤ L`
  have hlam_antitone : ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → j₂ ≤ L → ∀ ω, lamSeq j₂ ω ≤ lamSeq j₁ ω := by
    intro j₁ j₂ hle hj₂ ω
    induction hle with
    | refl => exact le_rfl
    | @step k hk ih =>
      exact le_trans (hlam_mono k (by omega) ω) (ih (by omega))
  -- Define geometric-bucket events `A i j = {λ_j ∈ (λ₀ γ^i, λ₀ γ^{i+1}]}`
  let A : ℕ → ℕ → Set Ω := fun i j =>
    {ω | (lam0 : ℝ) * γ ^ i < (lamSeq j ω : ℝ) ∧ (lamSeq j ω : ℝ) ≤ (lam0 : ℝ) * γ ^ (i + 1)}
  let Bad : ℕ → Set Ω := fun j => {ω | (1 + δ') * (2 * T'_0) ≤ R j ω}
  -- Step 1: Inclusion into the finite union `⋃ i < L, ⋃ j < L, A i j ∩ Bad j`
  have hcover : {ω | (1 + δ) * (2 * T₀) ≤ D + ∑ j ∈ Finset.range L, R j ω} ⊆
      ⋃ i ∈ Finset.range L, ⋃ j ∈ Finset.range L, (A i j ∩ Bad j) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hD_nn : 0 ≤ D := by unfold D extendToDetBound; positivity
    have hsum_ge : (L : ℝ) * ((1 + δ') * (2 * T'_0)) ≤ ∑ j ∈ Finset.range L, R j ω := by
      have hT0_eq : T₀ = D + (c : ℝ) * (L : ℝ) * T'_0 := rfl
      rw [hT0_eq] at hω
      rw [h1δ']
      nlinarith
    -- Pigeonhole: some `j < L` has `R j ω ≥ (1 + δ') * (2 * T'_0)`
    have hex_j : ∃ j ∈ Finset.range L, (1 + δ') * (2 * T'_0) ≤ R j ω := by
      by_contra hall
      push Not at hall
      have hlt_sum : ∑ j ∈ Finset.range L, R j ω <
          ∑ _j ∈ Finset.range L, (1 + δ') * (2 * T'_0) :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hall
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt_sum
      linarith
    obtain ⟨j, hj, hRj⟩ := hex_j
    have hjlt : j < L := Finset.mem_range.mp hj
    have hlamj_gt : lam0 < lamSeq j ω := by
      by_contra hle
      have h0R : R j ω = 0 := hR_zero j hjlt ω (Nat.le_of_not_lt hle)
      rw [h0R] at hRj
      nlinarith
    have hlamj_le : (lamSeq j ω : ℝ) ≤ (lam0 : ℝ) * γ ^ L := by
      have h1 : lamSeq j ω ≤ lam := le_trans (hlam_antitone (Nat.zero_le j) (by omega) ω) (hlam_0 ω)
      have h1R : (lamSeq j ω : ℝ) ≤ (lam : ℝ) := by exact_mod_cast h1
      exact le_trans h1R (lam_le_lam0_mul_gamma_pow hD h0 hlt)
    have hlamj_gtR : (lam0 : ℝ) < (lamSeq j ω : ℝ) := by exact_mod_cast hlamj_gt
    obtain ⟨i, hi, hAi1, hAi2⟩ := exists_geom_bucket L hlamj_gtR hlamj_le
    exact Set.mem_biUnion (Finset.mem_range.mpr hi)
      (Set.mem_biUnion hj ⟨⟨hAi1, hAi2⟩, hRj⟩)
  -- Step 2: For each bucket `i`, `A i j` is `ℱ j`-measurable and pairwise disjoint in `j < L`
  have hA_meas : ∀ i j, j < L → MeasurableSet[ℱ j] (A i j) := by
    intro i j hj
    have hcast : Measurable[ℱ j] (fun ω => (lamSeq j ω : ℝ)) :=
      (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp (hlam_meas j hj)
    have hIoc : MeasurableSet (Set.Ioc ((lam0 : ℝ) * γ ^ i) ((lam0 : ℝ) * γ ^ (i + 1))) :=
      measurableSet_Ioc
    exact hcast hIoc
  have hA_disj : ∀ i, Set.PairwiseDisjoint (Finset.range L : Set ℕ) (fun j => A i j) := by
    intro i j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    refine Set.disjoint_left.mpr fun ω h1 h2 => ?_
    have hstep : ∀ {a b : ℕ}, a < b → b < L → ω ∈ A i a → ω ∈ A i b → False := by
      intro a b hab hb ha hb_mem
      have hγi_ge1 : (1 : ℝ) ≤ γ ^ i := one_le_pow₀ hγ_gt1.le
      have hlama_gtR : (lam0 : ℝ) < (lamSeq a ω : ℝ) := by
        have hlam0_pos : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
        have : (lam0 : ℝ) ≤ (lam0 : ℝ) * γ ^ i := le_mul_of_one_le_right hlam0_pos.le hγi_ge1
        linarith [ha.1]
      have hlama_gt : lam0 < lamSeq a ω := by exact_mod_cast hlama_gtR
      have hdec := hlam_decay a (by omega) ω hlama_gt
      have hnext_le : (lamSeq (a + 1) ω : ℝ) ≤ (lam0 : ℝ) * γ ^ i := by
        have h1 : extendDecay D_dec * (lamSeq a ω : ℝ) ≤
            extendDecay D_dec * ((lam0 : ℝ) * γ ^ (i + 1)) :=
          mul_le_mul_of_nonneg_left ha.2 (extendDecay_pos hD).le
        have h2 : extendDecay D_dec * ((lam0 : ℝ) * γ ^ (i + 1)) = (lam0 : ℝ) * γ ^ i := by
          rw [pow_succ]
          have hdg := extendDecay_mul_gamma hD
          calc extendDecay D_dec * ((lam0 : ℝ) * (γ ^ i * γ))
              = (extendDecay D_dec * γ) * ((lam0 : ℝ) * γ ^ i) := by ring
            _ = 1 * ((lam0 : ℝ) * γ ^ i) := by rw [hdg]
            _ = (lam0 : ℝ) * γ ^ i := one_mul _
        linarith
      have hmono_b : (lamSeq b ω : ℝ) ≤ (lamSeq (a + 1) ω : ℝ) := by
        exact_mod_cast hlam_antitone (by omega : a + 1 ≤ b) (by omega : b ≤ L) ω
      linarith [hb_mem.1]
    rcases lt_or_gt_of_ne hne with hlt' | hgt'
    · exact hstep hlt' hj₂ h1 h2
    · exact hstep hgt' hj₁ h2 h1
  -- Step 3: Per-bucket bound
  have hbucket : ∀ i ∈ Finset.range L,
      μ.real (⋃ j ∈ Finset.range L, (A i j ∩ Bad j)) ≤
        Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) := by
    intro i _
    have hLlo_nn : 0 ≤ (lam0 : ℝ) * γ ^ i := by positivity
    have hsum_j : μ.real (⋃ j ∈ Finset.range L, (A i j ∩ Bad j)) ≤
        ∑ j ∈ Finset.range L, μ.real (A i j ∩ Bad j) :=
      measureReal_biUnion_finset_le (Finset.range L) _
    have hterm_j : ∀ j ∈ Finset.range L,
        μ.real (A i j ∩ Bad j) ≤
          μ.real (A i j) * Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) := fun j hj => by
      have hjlt := Finset.mem_range.mp hj
      exact hR_tail j hjlt ((lam0 : ℝ) * γ ^ i) hLlo_nn δ' hδ'_pos (A i j)
        (hA_meas i j hjlt) (fun ω hω => hω.1.le)
    have hsum_A_le1 : ∑ j ∈ Finset.range L, μ.real (A i j) ≤ 1 := by
      have hEq : μ.real (⋃ j ∈ Finset.range L, A i j) = ∑ j ∈ Finset.range L, μ.real (A i j) :=
        measureReal_biUnion_finset (hA_disj i) (fun j hj =>
          ℱ.le j _ (hA_meas i j (Finset.mem_range.mp hj)))
      rw [← hEq]
      calc μ.real (⋃ j ∈ Finset.range L, A i j) ≤ μ.real Set.univ :=
            measureReal_mono (Set.subset_univ _)
        _ = 1 := by simp [measureReal_def]
    calc μ.real (⋃ j ∈ Finset.range L, (A i j ∩ Bad j))
        ≤ ∑ j ∈ Finset.range L, μ.real (A i j ∩ Bad j) := hsum_j
      _ ≤ ∑ j ∈ Finset.range L,
            μ.real (A i j) * Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) :=
          Finset.sum_le_sum hterm_j
      _ = (∑ j ∈ Finset.range L, μ.real (A i j)) *
            Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) := (Finset.sum_mul ..).symm
      _ ≤ 1 * Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hsum_A_le1 (Real.exp_pos _).le
      _ = Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) := one_mul _
  -- Step 4: Union bound over `i < L` and geometric series bound
  calc μ.real {ω | (1 + δ) * (2 * T₀) ≤ D + ∑ j ∈ Finset.range L, R j ω}
      ≤ μ.real (⋃ i ∈ Finset.range L, ⋃ j ∈ Finset.range L, (A i j ∩ Bad j)) :=
        measureReal_mono hcover (measure_ne_top μ _)
    _ ≤ ∑ i ∈ Finset.range L, μ.real (⋃ j ∈ Finset.range L, (A i j ∩ Bad j)) :=
        measureReal_biUnion_finset_le (Finset.range L) _
    _ ≤ ∑ i ∈ Finset.range L, Real.exp (-(δ' * ((lam0 : ℝ) * γ ^ i) / ((100 * cufDenom : ℕ) : ℝ))) :=
        Finset.sum_le_sum hbucket
    _ ≤ Real.exp (-(δ * (lam0 : ℝ) / 200)) := extendTo_union_geom_sum_le_gen hcd hD h0 hδ L

/-- **Lemma 10.2 tail bound (`logn.tex:64-91`) via the paper's union bound over Lemma 10.1.**

Specialization of `lemma_10_2_tail_gen` to `cufDenom = 18` (simple graphs, Lemma 6.2). -/
theorem lemma_10_2_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m) (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800)))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | (1 + δ) * (2 * extendToT0 D_dec constCuf constUf m Δ lam lam0) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  simpa [extendToT0] using lemma_10_2_tail_gen (cufDenom := 18) ℱ (by omega) hD hcu hm h0 hlt
    hlam_meas hlam_0 hlam_mono hlam_decay hR_zero (by simpa using hR_tail) hδ

end Vizing
