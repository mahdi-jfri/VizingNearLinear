module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Basic.ENNReal.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three-stage high-probability composition for Corollary C.1

This file formalizes the union-bound and additive-time composition of the three stages of
Corollary C.1 (parts 1 and 2) in Appendix C (`small-delta.tex`) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time*
(arXiv:2410.05240v3):

1. Stage 1: Lemma 10.4 (or Lemma A.10 for multigraphs), leaving `m / Δ` uncolored edges;
2. Stage 2: Lemma C.2 (or its multigraph analogue), leaving `Θ(λ₀)` uncolored edges;
3. Stage 3: Lemma C.4 (or its multigraph analogue), coloring the remaining edges.

All probability statements are in the exact `ℝ≥0∞` and `max n 2` shape used by
`SmallDegreeEdgeColoringStatement` and `SmallDegreeMultigraphEdgeColoringStatement` in
`Vizing/Statement/Main.lean`.

## Main results

* `Vizing.inv_pow_max_two_le_one`, `Vizing.three_mul_inv_pow_max_two_le`: arithmetic on
  `(((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹`, absorbing the union-bound factor `3` into `d + 2` (since
  `(max n 2)^2 ≥ 4 ≥ 3`).
* `Vizing.prob_ge_one_sub_of_compl_le`, `Vizing.compl_le_of_prob_ge_one_sub`,
  `Vizing.prob_ge_one_sub_of_measureReal_compl_le`: conversions between failure-event bounds (in
  `ℝ≥0∞` or `ℝ`) and target success lower bounds `1 - p ≤ μ E`.
* `Vizing.compose_three_stages_compl`, `Vizing.compose_three_stages_compl_absorb`: three stages
  each failing with probability at most `n^{-d}` combine to failure probability at most `3 n^{-d}`
  (and `n^{-d}` from `d + 2`), requiring no measurability assumptions.
* `Vizing.compose_three_stages`, `Vizing.compose_three_stages_absorb`: the same starting from
  `1 - n^{-d} ≤ μ Eᵢ` for measurable `E₁, E₂, E₃`.
* `Vizing.compose_three_stages_seq`, `Vizing.compose_three_stages_seq_absorb`: sequential /
  conditional failure form where Stage 2 is bounded on Stage 1's success event and Stage 3 on the
  success of Stages 1 and 2.
* `Vizing.compose_three_stages_time`, `Vizing.compose_three_stages_whp`: additive time-bound
  composition directly yielding the `∀ d, ∃ K, ∀ x, 1 - (max n 2)^{-d} ≤ μ (Target x (K * f x))`
  quantifier structure of the target statements.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Vizing

section MaxTwoArith

/-- For every `n d : ℕ`, `(((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ 1`. -/
theorem inv_pow_max_two_le_one (n d : ℕ) :
    (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ 1 := by
  have h1 : (1 : ℝ≥0∞) ≤ ((max n 2 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (show 1 ≤ max n 2 by omega)
  have hpow : (1 : ℝ≥0∞) ≤ ((max n 2 : ℕ) : ℝ≥0∞) ^ d := one_le_pow₀ h1
  exact ENNReal.inv_le_one.mpr hpow

/-- Absorbing the factor `3` from a three-stage union bound into `d + 2`:
since `(max n 2)^2 ≥ 4 ≥ 3`, `3 * ((max n 2) ^ (d + 2))⁻¹ ≤ ((max n 2) ^ d)⁻¹`. -/
theorem three_mul_inv_pow_max_two_le (n d : ℕ) :
    3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
  set a : ℝ≥0∞ := ((max n 2 : ℕ) : ℝ≥0∞)
  have ha_ne0 : a ≠ 0 := by
    have : 0 < max n 2 := by omega
    dsimp only [a]
    exact_mod_cast this.ne'
  have ha_top : a ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne0 : a ^ d ≠ 0 := pow_ne_zero d ha_ne0
  have hpow_top : a ^ d ≠ ⊤ := ENNReal.pow_ne_top ha_top
  have h3_le : (3 : ℝ≥0∞) ≤ a ^ 2 := by
    have h4 : (4 : ℕ) ≤ (max n 2) ^ 2 := by
      have h2 : 2 ≤ max n 2 := le_max_right n 2
      nlinarith
    have h34 : (3 : ℕ) ≤ (max n 2) ^ 2 := by omega
    dsimp only [a]
    exact_mod_cast h34
  rw [pow_add, ENNReal.mul_inv (Or.inl hpow_ne0) (Or.inl hpow_top)]
  calc 3 * ((a ^ d)⁻¹ * (a ^ 2)⁻¹)
      = (a ^ d)⁻¹ * (3 * (a ^ 2)⁻¹) := by ring
    _ ≤ (a ^ d)⁻¹ * 1 := by
        gcongr
        rw [mul_comm, ← ENNReal.div_eq_inv_mul,
          ENNReal.div_le_iff (pow_ne_zero 2 ha_ne0) (ENNReal.pow_ne_top ha_top)]
        simpa using h3_le
    _ = (a ^ d)⁻¹ := mul_one _

end MaxTwoArith

section Conversions

/-- From a failure-event upper bound `μ Eᶜ ≤ p` to a success lower bound `1 - p ≤ μ E`
(requires no measurability of `E`). -/
theorem prob_ge_one_sub_of_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {p : ℝ≥0∞} (h : μ Eᶜ ≤ p) :
    1 - p ≤ μ E := by
  rw [tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (E ∪ Eᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ E + μ Eᶜ := measure_union_le E Eᶜ
    _ ≤ μ E + p := add_le_add le_rfl h

/-- From a success lower bound `1 - p ≤ μ E` on a measurable set `E` to a failure upper bound
`μ Eᶜ ≤ p`. -/
theorem compl_le_of_prob_ge_one_sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} (hE : MeasurableSet E) {p : ℝ≥0∞}
    (h : 1 - p ≤ μ E) :
    μ Eᶜ ≤ p := by
  have hadd : μ E + μ Eᶜ = 1 := by
    rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, measure_univ]
  by_cases hp : p ≤ 1
  · have hsum : 1 ≤ μ E + p := tsub_le_iff_right.mp h
    have hfin : μ E ≠ ⊤ := measure_ne_top μ E
    have hle : μ E + μ Eᶜ ≤ μ E + p := by rw [hadd]; exact hsum
    exact (ENNReal.add_le_add_iff_left hfin).mp hle
  · push Not at hp
    exact le_trans prob_le_one hp.le

/-- Bridge from a real failure-probability bound `μ.real Eᶜ ≤ ((max n 2 : ℝ) ^ d)⁻¹` to the
target `ℝ≥0∞` lower bound `1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E`. -/
theorem prob_ge_one_sub_of_measureReal_compl_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : Set Ω} {n d : ℕ}
    (h : μ.real Eᶜ ≤ (((max n 2 : ℕ) : ℝ) ^ d)⁻¹) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E := by
  refine prob_ge_one_sub_of_compl_le ?_
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ Eᶜ)]
  have hcast : ENNReal.ofReal ((((max n 2 : ℕ) : ℝ) ^ d)⁻¹) =
      (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
    have hpos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ d :=
      pow_pos (Nat.cast_pos.mpr (by omega)) d
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  rw [← hcast]
  exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using h)

end Conversions

section ThreeStageComposition

/-- **Three-stage union bound (complement form, no measurability needed).**

If `E₁ ∩ E₂ ∩ E₃ ⊆ E` and each stage fails with probability at most
`(((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹`, then `E` fails with probability at most
`3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹` and succeeds with probability at least
`1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹`. -/
theorem compose_three_stages_compl {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ E : Set Ω} {n d : ℕ}
    (hsub : E₁ ∩ E₂ ∩ E₃ ⊆ E)
    (h₁ : μ E₁ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₂ : μ E₂ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₃ : μ E₃ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹) :
    μ Eᶜ ≤ 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ∧
      1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E := by
  have hcompl_sub : Eᶜ ⊆ E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
    exact hω (hsub ⟨⟨hnot.1.1, hnot.1.2⟩, hnot.2⟩)
  set p : ℝ≥0∞ := (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹
  have hfail : μ Eᶜ ≤ 3 * p := by
    calc μ Eᶜ ≤ μ (E₁ᶜ ∪ E₂ᶜ ∪ E₃ᶜ) := measure_mono hcompl_sub
      _ ≤ μ (E₁ᶜ ∪ E₂ᶜ) + μ E₃ᶜ := measure_union_le _ _
      _ ≤ (μ E₁ᶜ + μ E₂ᶜ) + μ E₃ᶜ := add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (p + p) + p := add_le_add (add_le_add h₁ h₂) h₃
      _ = 3 * p := by ring
  exact ⟨hfail, prob_ge_one_sub_of_compl_le hfail⟩

/-- **Three-stage union bound with `3` absorbed into `d + 2` (complement form).** -/
theorem compose_three_stages_compl_absorb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ E : Set Ω} {n d : ℕ}
    (hsub : E₁ ∩ E₂ ∩ E₃ ⊆ E)
    (h₁ : μ E₁ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₂ : μ E₂ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₃ : μ E₃ᶜ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E := by
  have hfail := (compose_three_stages_compl hsub h₁ h₂ h₃).1
  exact prob_ge_one_sub_of_compl_le (le_trans hfail (three_mul_inv_pow_max_two_le n d))

/-- **Three-stage union bound (success lower-bound form for measurable stage events).**

If `E₁, E₂, E₃` are measurable, `E₁ ∩ E₂ ∩ E₃ ⊆ E`, and `1 - (max n 2)^{-d} ≤ μ Eᵢ` for
`i = 1, 2, 3`, then `1 - 3 · (max n 2)^{-d} ≤ μ E`. -/
theorem compose_three_stages {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ E : Set Ω} {n d : ℕ}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hE₃ : MeasurableSet E₃)
    (hsub : E₁ ∩ E₂ ∩ E₃ ⊆ E)
    (h₁ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E₁)
    (h₂ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E₂)
    (h₃ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E₃) :
    1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E :=
  (compose_three_stages_compl hsub
    (compl_le_of_prob_ge_one_sub hE₁ h₁)
    (compl_le_of_prob_ge_one_sub hE₂ h₂)
    (compl_le_of_prob_ge_one_sub hE₃ h₃)).2

/-- **Three-stage union bound with `3` absorbed into `d + 2` (success lower-bound form).** -/
theorem compose_three_stages_absorb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E₁ E₂ E₃ E : Set Ω} {n d : ℕ}
    (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂) (hE₃ : MeasurableSet E₃)
    (hsub : E₁ ∩ E₂ ∩ E₃ ⊆ E)
    (h₁ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤ μ E₁)
    (h₂ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤ μ E₂)
    (h₃ : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤ μ E₃) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E :=
  compose_three_stages_compl_absorb hsub
    (compl_le_of_prob_ge_one_sub hE₁ h₁)
    (compl_le_of_prob_ge_one_sub hE₂ h₂)
    (compl_le_of_prob_ge_one_sub hE₃ h₃)

/-- **Sequential three-stage union bound.**

Matches sequential composition of randomized algorithms: Stage 1 fails on `Bad₁`, Stage 2 fails
(given Stage 1 succeeded) on `Bad₁ᶜ ∩ Bad₂`, and Stage 3 fails (given Stages 1 and 2 succeeded) on
`Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃`. If each failure event has measure at most `(max n 2)^{-d}` and
`Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃ᶜ ⊆ E`, then `μ Eᶜ ≤ 3 · (max n 2)^{-d}` and
`1 - 3 · (max n 2)^{-d} ≤ μ E`. -/
theorem compose_three_stages_seq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Bad₁ Bad₂ Bad₃ E : Set Ω} {n d : ℕ}
    (hsub : Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃ᶜ ⊆ E)
    (h₁ : μ Bad₁ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₂ : μ (Bad₁ᶜ ∩ Bad₂) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₃ : μ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹) :
    μ Eᶜ ≤ 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ∧
      1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E := by
  have hcompl_sub : Eᶜ ⊆ Bad₁ ∪ (Bad₁ᶜ ∩ Bad₂) ∪ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) := by
    intro ω hω
    by_cases h1 : ω ∈ Bad₁
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : ω ∈ Bad₂
      · exact Or.inl (Or.inr ⟨h1, h2⟩)
      · by_cases h3 : ω ∈ Bad₃
        · exact Or.inr ⟨⟨h1, h2⟩, h3⟩
        · exact absurd (hsub ⟨⟨h1, h2⟩, h3⟩) hω
  set p : ℝ≥0∞ := (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹
  have hfail : μ Eᶜ ≤ 3 * p := by
    calc μ Eᶜ ≤ μ (Bad₁ ∪ (Bad₁ᶜ ∩ Bad₂) ∪ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃)) := measure_mono hcompl_sub
      _ ≤ μ (Bad₁ ∪ (Bad₁ᶜ ∩ Bad₂)) + μ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) := measure_union_le _ _
      _ ≤ (μ Bad₁ + μ (Bad₁ᶜ ∩ Bad₂)) + μ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ (p + p) + p := add_le_add (add_le_add h₁ h₂) h₃
      _ = 3 * p := by ring
  exact ⟨hfail, prob_ge_one_sub_of_compl_le hfail⟩

/-- **Sequential three-stage union bound with `3` absorbed into `d + 2`.** -/
theorem compose_three_stages_seq_absorb {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Bad₁ Bad₂ Bad₃ E : Set Ω} {n d : ℕ}
    (hsub : Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃ᶜ ⊆ E)
    (h₁ : μ Bad₁ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₂ : μ (Bad₁ᶜ ∩ Bad₂) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₃ : μ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ E := by
  have hfail := (compose_three_stages_seq hsub h₁ h₂ h₃).1
  exact prob_ge_one_sub_of_compl_le (le_trans hfail (three_mul_inv_pow_max_two_le n d))

/-- **Three-stage additive-time composition (fixed `d`, explicit `3 · (max n 2)^{-d}` bound).**

If stage `i ∈ {1, 2, 3}` succeeds within budget `Bᵢ` except on a failure set of measure at most
`(max n 2)^{-d}`, and the combined run succeeds within `B₁ + B₂ + B₃` whenever all three stages
succeed within their budgets, then the combined run succeeds within `B₁ + B₂ + B₃` with
probability at least `1 - 3 · (max n 2)^{-d}`. -/
theorem compose_three_stages_time {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d B₁ B₂ B₃ : ℕ}
    {Good₁ Good₂ Good₃ : Set Ω} {T₁ T₂ T₃ : Ω → ℕ}
    {Target : ℕ → Set Ω}
    (hcombine : ∀ ω, ω ∈ Good₁ → T₁ ω ≤ B₁ → ω ∈ Good₂ → T₂ ω ≤ B₂ →
      ω ∈ Good₃ → T₃ ω ≤ B₃ → ω ∈ Target (B₁ + B₂ + B₃))
    (h₁ : μ ({ω | ω ∈ Good₁ ∧ T₁ ω ≤ B₁}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₂ : μ ({ω | ω ∈ Good₂ ∧ T₂ ω ≤ B₂}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₃ : μ ({ω | ω ∈ Good₃ ∧ T₃ ω ≤ B₃}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹) :
    1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ (Target (B₁ + B₂ + B₃)) := by
  refine (compose_three_stages_compl ?_ h₁ h₂ h₃).2
  rintro ω ⟨⟨⟨hg₁, ht₁⟩, ⟨hg₂, ht₂⟩⟩, ⟨hg₃, ht₃⟩⟩
  exact hcombine ω hg₁ ht₁ hg₂ ht₂ hg₃ ht₃

/-- **`ℝ≥0∞`-cost form of `compose_three_stages_time`** for WordRAM program costs `Tᵢ : Ω → ℝ≥0∞`
(which take value `⊤` on non-terminating runs): `Tᵢ ω ≤ (Bᵢ : ℝ≥0∞)` automatically excludes `⊤`. -/
theorem compose_three_stages_time_ennreal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n d B₁ B₂ B₃ : ℕ}
    {Good₁ Good₂ Good₃ : Set Ω} {T₁ T₂ T₃ : Ω → ℝ≥0∞}
    {Target : ℕ → Set Ω}
    (hcombine : ∀ ω, ω ∈ Good₁ → T₁ ω ≤ (B₁ : ℝ≥0∞) → ω ∈ Good₂ → T₂ ω ≤ (B₂ : ℝ≥0∞) →
      ω ∈ Good₃ → T₃ ω ≤ (B₃ : ℝ≥0∞) → ω ∈ Target (B₁ + B₂ + B₃))
    (h₁ : μ ({ω | ω ∈ Good₁ ∧ T₁ ω ≤ (B₁ : ℝ≥0∞)}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₂ : μ ({ω | ω ∈ Good₂ ∧ T₂ ω ≤ (B₂ : ℝ≥0∞)}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)
    (h₃ : μ ({ω | ω ∈ Good₃ ∧ T₃ ω ≤ (B₃ : ℝ≥0∞)}ᶜ) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹) :
    1 - 3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ (Target (B₁ + B₂ + B₃)) := by
  refine (compose_three_stages_compl ?_ h₁ h₂ h₃).2
  rintro ω ⟨⟨⟨hg₁, ht₁⟩, ⟨hg₂, ht₂⟩⟩, ⟨hg₃, ht₃⟩⟩
  exact hcombine ω hg₁ ht₁ hg₂ ht₂ hg₃ ht₃

/-- **Three-stage w.h.p. composition in the quantifier shape of `SmallDegreeEdgeColoringStatement`.**

For a family of problem instances `x : ι` with vertex count `verts x` and time scale `f x`
(for Corollary C.1, `f x = m * (Nat.log 2 Δ + 1) + 1`), if for every exponent `d'` each of the
three stages has a constant `Kᵢ` and failure probability at most `(max (verts x) 2)^{-d'}` (either
unconditionally or sequentially given the earlier stages), and their times add to at most
`B₁ + B₂ + B₃`, then for every `d : ℕ` there is `K : ℕ` such that for every `x : ι`,
`1 - (max (verts x) 2)^{-d} ≤ μ (Target x (K * f x))`. -/
theorem compose_three_stages_whp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (verts f : ι → ℕ)
    (Target : ι → ℕ → Set Ω)
    (hTarget_mono : ∀ x {B B' : ℕ}, B ≤ B' → Target x B ⊆ Target x B')
    (Bad₁ Bad₂ Bad₃ : ι → ℕ → Set Ω)
    (hcombine : ∀ x B₁ B₂ B₃,
      (Bad₁ x B₁)ᶜ ∩ (Bad₂ x B₂)ᶜ ∩ (Bad₃ x B₃)ᶜ ⊆ Target x (B₁ + B₂ + B₃))
    (hstage₁ : ∀ d' : ℕ, ∃ K₁ : ℕ, ∀ x : ι,
      μ (Bad₁ x (K₁ * f x)) ≤ (((max (verts x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₂ : ∀ d' : ℕ, ∃ K₂ : ℕ, ∀ x : ι, ∀ B₁ : ℕ,
      μ ((Bad₁ x B₁)ᶜ ∩ Bad₂ x (K₂ * f x)) ≤ (((max (verts x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₃ : ∀ d' : ℕ, ∃ K₃ : ℕ, ∀ x : ι, ∀ B₁ B₂ : ℕ,
      μ ((Bad₁ x B₁)ᶜ ∩ (Bad₂ x B₂)ᶜ ∩ Bad₃ x (K₃ * f x)) ≤
        (((max (verts x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹) :
    ∀ d : ℕ, ∃ K : ℕ, ∀ x : ι,
      1 - (((max (verts x) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ (Target x (K * f x)) := by
  intro d
  obtain ⟨K₁, hK₁⟩ := hstage₁ (d + 2)
  obtain ⟨K₂, hK₂⟩ := hstage₂ (d + 2)
  obtain ⟨K₃, hK₃⟩ := hstage₃ (d + 2)
  refine ⟨K₁ + K₂ + K₃, fun x => ?_⟩
  have hsum : K₁ * f x + K₂ * f x + K₃ * f x = (K₁ + K₂ + K₃) * f x := by ring
  have hsub : (Bad₁ x (K₁ * f x))ᶜ ∩ (Bad₂ x (K₂ * f x))ᶜ ∩ (Bad₃ x (K₃ * f x))ᶜ ⊆
      Target x ((K₁ + K₂ + K₃) * f x) := by
    refine Set.Subset.trans (hcombine x (K₁ * f x) (K₂ * f x) (K₃ * f x)) ?_
    exact hTarget_mono x (le_of_eq hsum)
  exact compose_three_stages_seq_absorb hsub (hK₁ x) (hK₂ x (K₁ * f x))
    (hK₃ x (K₁ * f x) (K₂ * f x))

end ThreeStageComposition

/-- Elementary exponential-decay helper: if `0 ≤ C`, `0 < a`, and `y ≤ C * exp (-(δ * a))` for
every `δ > 0`, then `y ≤ 0`. Used to derive `μ {cost = ⊤} = 0` from exponential tail bounds. -/
theorem le_zero_of_le_mul_exp_neg {y C a : ℝ} (hC : 0 ≤ C) (ha : 0 < a)
    (h : ∀ δ : ℝ, 0 < δ → y ≤ C * Real.exp (-(δ * a))) : y ≤ 0 := by
  by_contra hy
  push Not at hy
  let δ : ℝ := (C / y + 1) / a
  have hδ : 0 < δ := div_pos (by positivity) ha
  have hbound := h δ hδ
  have hda : δ * a = C / y + 1 := div_mul_cancel₀ _ ha.ne'
  rw [hda, Real.exp_neg] at hbound
  have hexp_ge : C / y + 2 ≤ Real.exp (C / y + 1) := by
    linarith [Real.add_one_le_exp (C / y + 1)]
  have hexp_pos : 0 < Real.exp (C / y + 1) := Real.exp_pos _
  have hmul : y * Real.exp (C / y + 1) ≤ C := by
    have := mul_le_mul_of_nonneg_right hbound hexp_pos.le
    rwa [mul_assoc, inv_mul_cancel₀ hexp_pos.ne', mul_one] at this
  have hmul2 : C + 2 * y ≤ y * Real.exp (C / y + 1) := by
    have := mul_le_mul_of_nonneg_left hexp_ge hy.le
    have hrew : y * (C / y + 2) = C + 2 * y := by field_simp [hy.ne']
    linarith
  linarith

end Vizing
