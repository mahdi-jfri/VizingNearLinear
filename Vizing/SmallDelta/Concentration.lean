module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Basic.ENNReal.Real
public import Vizing.Prob.Domination
public import Vizing.SmallDelta.ExpectSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Concentration for Lemma C.4 (Case 2, equation `eq:Delta-concentration`)

This file formalizes the concentration step in the second case of Lemma C.4 (`small-delta.tex:87-100`,
Appendix C) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), via stochastic domination by
independent random variables (`Vizing.proposition_10_3_of_condTail` in `Vizing/Prob/Domination.lean`,
which dominates the sum by independent shifted exponentials and applies `Vizing.proposition_10_3_finset`).

## Setup

The algorithm colors `l` remaining uncolored edges one at a time. At chronological step
`j : Fin l`, there are `l - j` uncolored edges remaining; the algorithm repeats bounded-time
attempts of Proposition C.3 (or Proposition C.5 for multigraphs), each succeeding with probability
at least `1 / 2` given everything before it, and lets `ℓ j` be the number of attempts until one
succeeds. Thus `ℓ j` is `ℱ (j + 1)`-measurable and satisfies the conditional geometric tail
`Pr[k ≤ ℓ j | ℱ j] ≤ (1 / 2) ^ (k - 1)` for all `k ≥ 1`.

## Main results

* `Vizing.geom_tail_of_attempt_failures`: derives the conditional geometric tail of an attempt
  count `ℓ` from a nested sub-filtration of per-attempt failure events of conditional probability
  at most `1 / 2`.
* `Vizing.step_tail_of_geom_tail_setMeasure` and `Vizing.step_tail_of_geom_tail_condExp`:
  converts the conditional geometric tail of `ℓ` into the Proposition 10.3 exponential tail
  `Pr[(1 + δ) · (4 w) ≤ ℓ · w | m] ≤ exp (-δ)` for any weight `w > 0`.
* `Vizing.lemma_C_4_concentration_of_setMeasure` and `Vizing.lemma_C_4_concentration`:
  concentration bound on `∑_{j : Fin l} ℓ_j · log (n / (l - j))` via stochastic domination and
  Proposition 10.3 (`Vizing.proposition_10_3_of_condTail`).
* `Vizing.lemma_C_4_case2_tail_of_setMeasure`, `Vizing.lemma_C_4_case2_tail`, and
  `Vizing.lemma_C_4_case2_tail_ennreal`: full polynomial tail `≤ n^{-d}` for all `n ≥ 2` and all
  `d : ℕ` with explicit constant `K = 3 · appcExpectConst c C_λ + 32 · d`, valid for all `Δ ≥ 2`,
  `c ≥ 1`, `C_λ ≥ 1`, `n ≤ 2 m`.
* `Vizing.lemma_C_4_case2_paper_bound_of_setMeasure` and `Vizing.lemma_C_4_case2_paper_bound`:
  the paper's `2 m / Δ^c` threshold bound `≤ exp (-m / (16 Δ^c log n))` under `676 ≤ Δ^c`.
  (Line 97 of `small-delta.tex` writes `1 / (4 log n)` for `min_i β_i / (2 α_i) = 1 / (8 log n)`,
  and `eq:Delta-expect` uses `c ≥ 10` or `676 ≤ Δ^c`.)
* `Vizing.lemma_C_4_case2_tail_log2_add_one`: corollary bounding
  `∑ ℓ_j · (log₂ (n / (l - j)) + 1)` as needed for Proposition C.3 / C.5 cutoff costs.

Departure from the paper:
1. `small-delta.tex` (line 68) defines `α_i := 4 log (n / i)` and `X_i := ℓ_i · α_i`, and then
   (line 89) writes `Pr[X_i ≥ (1 + δ) α_i] = Pr[ℓ_i ≥ 4(1 + δ)]`. With `X_i = ℓ_i · α_i`, the event
   is `ℓ_i ≥ 1 + δ` (not `4(1 + δ)`), and for `ℓ_i ~ Geom(1/2)` at `δ = 1`,
   `Pr[ℓ_i ≥ 2] = 1 / 2 > exp (-1)`. We set `X_j := ℓ_j · log (n / (l - j))` while keeping
   `α_j := 4 log (n / (l - j))`, so `X_j ≥ (1 + δ) α_j ↔ ℓ_j ≥ 4(1 + δ)` and the running time
   remains `O(Δ^c · ∑ X_j)`. See `corrections/paper.md`, "Lemma C.4, Case 2, the definition of
   `X_i`".
2. Corollary C.1 assumes no isolated vertices (`n ≤ 2 m`) rather than `m ≥ n`. See
   `corrections/paper.md`, "Corollary C.1, isolated vertices".
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset
open scoped ENNReal BigOperators

namespace Vizing

section GeometricAttempts

/-- **Conditional geometric tail from per-attempt failure bounds.**

Given a sub-filtration `𝒢` (with `𝒢 0` representing the past before coloring the current edge) and
attempt-failure events `F r` (`𝒢 (r + 1)`-measurable) each occurring with conditional probability
at most `1 / 2` given `𝒢 r`, any attempt count `ℓ : Ω → ℕ` such that `k ≤ ℓ ω` implies the first
`k - 1` attempts failed satisfies `Pr[k ≤ ℓ | 𝒢 0] ≤ (1 / 2) ^ (k - 1)` in set-measure form. -/
theorem geom_tail_of_attempt_failures
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsFiniteMeasure μ]
    (𝒢 : Filtration ℕ m₀) {F : ℕ → Set Ω} {ℓ : Ω → ℕ}
    (hF_meas : ∀ r, MeasurableSet[𝒢 (r + 1)] (F r))
    (hF_fail : ∀ r, ∀ B, MeasurableSet[𝒢 r] B → μ.real (B ∩ F r) ≤ μ.real B * (1 / 2 : ℝ))
    (hℓ_sub : ∀ k, 1 ≤ k → {ω | k ≤ ℓ ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F r)
    {k : ℕ} (hk : 1 ≤ k) {A : Set Ω} (hA : MeasurableSet[𝒢 0] A) :
    μ.real (A ∩ {ω | k ≤ ℓ ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1) := by
  have hprefix : ∀ r : ℕ,
      μ.real (A ∩ ⋂ i ∈ Finset.range r, F i) ≤ μ.real A * (1 / 2 : ℝ) ^ r := by
    intro r
    induction r with
    | zero =>
      simp
    | succ r ih =>
      have hB_meas : MeasurableSet[𝒢 r] (A ∩ ⋂ i ∈ Finset.range r, F i) := by
        refine MeasurableSet.inter (𝒢.mono (Nat.zero_le r) A hA) ?_
        refine Finset.measurableSet_biInter (Finset.range r) fun i hi => ?_
        have hir : i + 1 ≤ r := Finset.mem_range.mp hi
        exact 𝒢.mono hir (F i) (hF_meas i)
      have hset : A ∩ (⋂ i ∈ Finset.range (r + 1), F i) =
          (A ∩ ⋂ i ∈ Finset.range r, F i) ∩ F r := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range, Nat.lt_succ_iff]
        constructor
        · rintro ⟨hωA, hωF⟩
          exact ⟨⟨hωA, fun i hi => hωF i (le_of_lt hi)⟩, hωF r le_rfl⟩
        · rintro ⟨⟨hωA, hωF⟩, hωr⟩
          refine ⟨hωA, fun i hi => ?_⟩
          rcases lt_or_eq_of_le hi with hlt | rfl
          · exact hωF i hlt
          · exact hωr
      rw [hset, pow_succ]
      calc μ.real ((A ∩ ⋂ i ∈ Finset.range r, F i) ∩ F r)
          ≤ μ.real (A ∩ ⋂ i ∈ Finset.range r, F i) * (1 / 2 : ℝ) := hF_fail r _ hB_meas
        _ ≤ (μ.real A * (1 / 2 : ℝ) ^ r) * (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right ih (by norm_num)
        _ = μ.real A * ((1 / 2 : ℝ) ^ r * (1 / 2 : ℝ)) := mul_assoc _ _ _
  have hmono : μ.real (A ∩ {ω | k ≤ ℓ ω}) ≤ μ.real (A ∩ ⋂ r ∈ Finset.range (k - 1), F r) :=
    measureReal_mono (Set.inter_subset_inter_right A (hℓ_sub k hk))
  exact le_trans hmono (hprefix (k - 1))

/-- For any `δ > 0`, letting `k = ⌈4 (1 + δ)⌉`, we have `1 ≤ k` and
`(1 / 2) ^ (k - 1) ≤ exp (-δ)` (and `k - 1 ≥ 3 + 4 δ`, fixing `small-delta.tex` line 89). -/
theorem half_pow_ceil_le_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    1 ≤ Nat.ceil (4 * (1 + δ)) ∧ (1 / 2 : ℝ) ^ (Nat.ceil (4 * (1 + δ)) - 1) ≤ Real.exp (-δ) := by
  set k : ℕ := Nat.ceil (4 * (1 + δ))
  have hk_ge_real : 4 * (1 + δ) ≤ (k : ℝ) := Nat.le_ceil _
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < (k : ℝ) := by linarith
    have : 4 < k := by exact_mod_cast this
    omega
  refine ⟨by omega, ?_⟩
  have hsub : 3 + 4 * δ ≤ ((k - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hexp_eq : (1 / 2 : ℝ) ^ (k - 1) = Real.exp (-(((k - 1 : ℕ) : ℝ) * Real.log 2)) := by
    rw [one_div, inv_pow, Real.exp_neg, ← Real.log_pow, Real.exp_log (by positivity)]
  rw [hexp_eq]
  refine Real.exp_le_exp.mpr ?_
  nlinarith

private lemma event_scaled_eq_ceil {Ω : Type*} (ℓ : Ω → ℕ) {w δ : ℝ} (hw : 0 < w) :
    {ω | (1 + δ) * (4 * w) ≤ (ℓ ω : ℝ) * w} = {ω | Nat.ceil (4 * (1 + δ)) ≤ ℓ ω} := by
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h
    have h4 : 4 * (1 + δ) ≤ (ℓ ω : ℝ) := by nlinarith
    exact Nat.ceil_le.mpr h4
  · intro h
    have h4 : 4 * (1 + δ) ≤ (ℓ ω : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast h)
    nlinarith

/-- **Per-step exponential tail from conditional geometric tail (set-measure form).**

With `X ω := ℓ ω · w` and `α := 4 w` (where `w > 0`), the conditional geometric tail
`Pr[k ≤ ℓ | m] ≤ (1 / 2) ^ (k - 1)` implies `Pr[(1 + δ) α ≤ X | m] ≤ exp (-δ)` for all `δ > 0`.

Departure from the paper: defines `X := ℓ · w` rather than `ℓ · 4 w` so that
`X ≥ (1 + δ) (4 w) ↔ ℓ ≥ 4 (1 + δ)` (`small-delta.tex:68, 89`). See `corrections/paper.md`,
"Lemma C.4, Case 2, the definition of `X_i`". -/
theorem step_tail_of_geom_tail_setMeasure
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    {ℓ : Ω → ℕ} {w : ℝ} (hw : 0 < w)
    (hgeom : ∀ k ≥ 1, ∀ A, MeasurableSet[m] A →
      μ.real (A ∩ {ω | k ≤ ℓ ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1))
    {δ : ℝ} (hδ : 0 < δ) {A : Set Ω} (hA : MeasurableSet[m] A) :
    μ.real (A ∩ {ω | (1 + δ) * (4 * w) ≤ (ℓ ω : ℝ) * w}) ≤ μ.real A * Real.exp (-δ) := by
  rw [event_scaled_eq_ceil ℓ hw]
  obtain ⟨hk1, hexp⟩ := half_pow_ceil_le_exp_neg hδ
  exact le_trans (hgeom _ hk1 A hA) (mul_le_mul_of_nonneg_left hexp ENNReal.toReal_nonneg)

/-- **Per-step exponential tail from conditional geometric tail (`condExp` form).** -/
theorem step_tail_of_geom_tail_condExp
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    {ℓ : Ω → ℕ} {w : ℝ} (hw : 0 < w)
    (hgeom : ∀ k ≥ 1,
      μ[{ω | k ≤ ℓ ω}.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ] fun _ => (1 / 2 : ℝ) ^ (k - 1))
    {δ : ℝ} (hδ : 0 < δ) :
    μ[{ω | (1 + δ) * (4 * w) ≤ (ℓ ω : ℝ) * w}.indicator (fun _ => (1 : ℝ)) | m] ≤ᵐ[μ]
      fun _ => Real.exp (-δ) := by
  rw [event_scaled_eq_ceil ℓ hw]
  obtain ⟨hk1, hexp⟩ := half_pow_ceil_le_exp_neg hδ
  exact (hgeom _ hk1).trans (ae_of_all _ fun _ => hexp)

end GeometricAttempts

section LemmaC4Concentration

/-- **Lemma C.4, Case 2: concentration via stochastic domination and Proposition 10.3 (set-measure form).**

Let `ℓ : Fin l → Ω → ℕ` (`l ≥ 1`, `2 l ≤ n`, `2 ≤ n`) be adapted to a filtration `ℱ`, where
`ℓ j` is the number of attempts to color an edge when `l - j` uncolored edges remain, satisfying
the conditional geometric tail `Pr[k ≤ ℓ j | ℱ j] ≤ (1 / 2) ^ (k - 1)` for all `k ≥ 1`.
Setting `X_j := ℓ_j · log (n / (l - j))` and `α_j := 4 log (n / (l - j))`, dominating `∑ X_j` by
independent shifted exponentials and applying `proposition_10_3_finset` (`proposition_10_3_of_condTail`)
gives, for every `t : ℝ`,
```
Pr[∑ α_j + t ≤ ∑ X_j] ≤ exp (-(t - 2 ∑ α_j) / (8 log n)).
```
(Line 97 of `small-delta.tex` writes `1 / (4 log n)` for `min_j 1 / (2 α_j) ≥ 1 / (8 log n)`.)

Departure from the paper: sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` so that
`X_j ≥ (1 + δ) α_j ↔ ℓ_j ≥ 4(1 + δ)`. See `corrections/paper.md`, "Lemma C.4, Case 2, the
definition of `X_i`". -/
theorem lemma_C_4_concentration_of_setMeasure
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n l : ℕ} [NeZero l]
    (hn : 2 ≤ n) (h2l : 2 * l ≤ n)
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1))
    (t : ℝ) :
    μ.real {ω |
      (∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) + t ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      Real.exp (-(t - 2 * ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) /
        (8 * Real.log (n : ℝ))) := by
  let w : Fin l → ℝ := fun j => Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))
  let α : Fin l → ℝ := fun j => 4 * w j
  let β : Fin l → ℝ := fun _ => 1
  let X : Fin l → Ω → ℝ := fun j ω => (ℓ j ω : ℝ) * w j
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hw_pos : ∀ j : Fin l, 0 < w j := fun j => by
    have hge := (alpha_ge_one_of_two_mul_le (n := n) (l := l) (i := l - j.val)
      (by omega) (by omega) h2l).1
    exact lt_of_lt_of_le (Real.log_pos (by norm_num)) hge
  have hα_pos : ∀ j : Fin l, 0 < α j := fun j => mul_pos (by norm_num) (hw_pos j)
  have hX_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (X j) := fun j =>
    ((measurable_from_top.comp (hℓ_meas j)).mul measurable_const)
  have htail : ∀ j : Fin l, ∀ δ > 0, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | (1 + δ) * α j ≤ X j ω}) ≤ μ.real A * Real.exp (-δ * β j) := by
    intro j δ hδ A hA
    simpa [α, β, X] using step_tail_of_geom_tail_setMeasure (hw_pos j) (hℓ_geom j) hδ hA
  have hprop := proposition_10_3_of_condTail ℱ hX_meas hα_pos (fun _ => zero_lt_one) htail t
  -- Simplify `∑ α_j / β_j = ∑ α_j` and bound `inf' (1 / (2 α_j)) ≥ 1 / (8 log n)`
  have hsum_div : ∑ j : Fin l, α j / β j = ∑ j : Fin l, α j := by
    simp [β]
  rw [hsum_div] at hprop
  set S : ℝ := ∑ j : Fin l, α j
  set s : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j : Fin l => β j / (2 * α j)
  by_cases hrem : 0 ≤ t - 2 * S
  · have hs_ge : 1 / (8 * Real.log (n : ℝ)) ≤ s := by
      rw [Finset.le_inf'_iff]
      intro j _
      dsimp only [β, α, w]
      have hle_n : (n : ℝ) / ((l - j.val : ℕ) : ℝ) ≤ (n : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((l - j.val : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ l - j.val)
        exact div_le_self (Nat.cast_nonneg n) h1
      have hlog_le : Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega))
          (Nat.cast_pos.mpr (by omega))) hle_n
      have hα_pos' : 0 < 2 * (4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) :=
        mul_pos two_pos (hα_pos j)
      refine div_le_div_of_nonneg_left zero_le_one hα_pos' ?_
      linarith
    refine le_trans hprop (Real.exp_le_exp.mpr ?_)
    have hmul : 1 / (8 * Real.log (n : ℝ)) * (t - 2 * S) ≤ s * (t - 2 * S) :=
      mul_le_mul_of_nonneg_right hs_ge hrem
    have heq : -(t - 2 * S) / (8 * Real.log (n : ℝ)) = -(1 / (8 * Real.log (n : ℝ)) * (t - 2 * S)) := by
      ring
    rw [heq]
    linarith
  · push Not at hrem
    have hpos : 0 < -(t - 2 * S) / (8 * Real.log (n : ℝ)) :=
      div_pos (by linarith) (by positivity)
    have h1_le : (1 : ℝ) ≤ Real.exp (-(t - 2 * S) / (8 * Real.log (n : ℝ))) :=
      Real.one_le_exp hpos.le
    have hμ_le : μ.real {ω |
        (∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) + t ≤
          ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤ 1 := by
      have := measureReal_mono (μ := μ) (Set.subset_univ
        {ω | (∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) + t ≤
          ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))})
      simpa [measureReal_def] using this
    exact le_trans hμ_le h1_le

/-- **Lemma C.4, Case 2: concentration via stochastic domination (`condExp` form).**

Same statement as `lemma_C_4_concentration_of_setMeasure`, with the conditional geometric tail
hypothesis expressed via `condExp` (`μ[1_{k ≤ ℓ j} | ℱ j] ≤ (1 / 2) ^ (k - 1)` a.e.).

Departure from the paper: sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j`. See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`". -/
theorem lemma_C_4_concentration
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n l : ℕ} [NeZero l]
    (hn : 2 ≤ n) (h2l : 2 * l ≤ n)
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1,
      μ[{ω | k ≤ ℓ j ω}.indicator (fun _ => (1 : ℝ)) | ℱ j.val] ≤ᵐ[μ]
        fun _ => (1 / 2 : ℝ) ^ (k - 1))
    (t : ℝ) :
    μ.real {ω |
      (∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) + t ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      Real.exp (-(t - 2 * ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))) /
        (8 * Real.log (n : ℝ))) := by
  refine lemma_C_4_concentration_of_setMeasure ℱ hn h2l hℓ_meas (fun j k hk A hA => ?_) t
  have hE : MeasurableSet[m₀] {ω | k ≤ ℓ j ω} :=
    measurableSet_le measurable_const ((hℓ_meas j).mono (ℱ.le _) le_rfl)
  exact measureReal_inter_le_of_condExp_indicator_le (ℱ.le j.val) hE (hℓ_geom j k hk) hA

/-- **Lemma C.4, Case 2 full polynomial tail bound (set-measure form, all `n ≥ 2`, `Δ ≥ 2`, `d : ℕ`).**

Combines `lemma_C_4_concentration_of_setMeasure` with `sum_alpha_le_const_mul` (`eq:Delta-expect`)
and `exp_neg_case2_le_inv_pow`: with explicit constant `K = 3 · appcExpectConst c C_λ + 32 · d`,
```
Pr[K · (m / Δ^c) ≤ ∑_{j : Fin l} ℓ_j · log (n / (l - j))] ≤ (n ^ d)⁻¹.
```
Handles `l = 0` as well as `l ≥ 1`, requires only `n ≤ 2 m` (no isolated vertices) and `2 l ≤ n`
(which follows from `2 m ≤ n Δ` via `lambda_bound_le_half_n`), and works for arbitrary `c ≥ 1`,
`Δ ≥ 2`, `C_λ ≥ 1`, and `d : ℕ`.

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` so that
   `X_j ≥ (1 + δ) α_j ↔ ℓ_j ≥ 4(1 + δ)` (`small-delta.tex:68, 89`). See `corrections/paper.md`,
   "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_tail_of_setMeasure
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1)) :
    μ.real {ω |
      (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      (((n : ℝ) ^ d)⁻¹) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
  have hM_pos : 0 < appcExpectConst c C_lam :=
    appcExpectConst_pos (lt_of_lt_of_le zero_lt_one hC)
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have hpos : 0 < (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) := by
      positivity
    have hempty : {ω : Ω |
        (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
          ∑ j : Fin 0, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((0 - j.val : ℕ) : ℝ))} = ∅ := by
      ext ω; simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]; exact hpos
    rw [hempty, measureReal_empty]
    positivity
  have : NeZero l := ⟨by omega⟩
  set M : ℝ := appcExpectConst c C_lam
  set S : ℝ := ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))
  set t : ℝ := (2 * M + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c)
  have hS_le : S ≤ M * ((m : ℝ) / (Δ : ℝ) ^ c) :=
    sum_alpha_le_const_mul (by omega) hnm hΔ hc hC hl_le hLam_le_n
  have hsub : {ω | (3 * M + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ⊆
      {ω | S + t ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hSt : S + t ≤ (3 * M + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) := by
      dsimp only [t]; linarith
    linarith
  have hconc := lemma_C_4_concentration_of_setMeasure ℱ hn h2l hℓ_meas hℓ_geom t
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrem_ge : 32 * (d : ℝ) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤ t - 2 * S := by
    dsimp only [t]; linarith
  have hexp_le : Real.exp (-(t - 2 * S) / (8 * Real.log (n : ℝ))) ≤
      Real.exp (-(32 * (d : ℝ) * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : 32 * (d : ℝ) * ((m : ℝ) / (Δ : ℝ) ^ c) / (8 * Real.log (n : ℝ)) ≤
        (t - 2 * S) / (8 * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hrem_ge (by positivity)
    have hrew : 32 * (d : ℝ) * ((m : ℝ) / (Δ : ℝ) ^ c) / (8 * Real.log (n : ℝ)) =
        32 * (d : ℝ) * (m : ℝ) / (8 * (Δ : ℝ) ^ c * Real.log (n : ℝ)) := by ring
    rw [hrew] at hdiv
    rw [neg_div]
    linarith
  have hpoly := exp_neg_case2_le_inv_pow (d := d) (A := 32 * (d : ℝ))
    hn hnm (by omega) hcase2 le_rfl
  exact le_trans (measureReal_mono hsub) (le_trans hconc (le_trans hexp_le hpoly))

/-- **Lemma C.4, Case 2 full polynomial tail bound (`condExp` form).**

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1,
      μ[{ω | k ≤ ℓ j ω}.indicator (fun _ => (1 : ℝ)) | ℱ j.val] ≤ᵐ[μ]
        fun _ => (1 / 2 : ℝ) ^ (k - 1)) :
    μ.real {ω |
      (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      (((n : ℝ) ^ d)⁻¹) := by
  refine lemma_C_4_case2_tail_of_setMeasure ℱ hn hnm hΔ hc hC h2l hl_le hLam_le_n hcase2
    hℓ_meas (fun j k hk A hA => ?_)
  have hE : MeasurableSet[m₀] {ω | k ≤ ℓ j ω} :=
    measurableSet_le measurable_const ((hℓ_meas j).mono (ℱ.le _) le_rfl)
  exact measureReal_inter_le_of_condExp_indicator_le (ℱ.le j.val) hE (hℓ_geom j k hk) hA

/-- `ℝ≥0∞` / `max n 2` form of `lemma_C_4_case2_tail_of_setMeasure`, directly matching the target
statements in `Vizing/Statement/Main.lean`.

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_tail_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1)) :
    μ {ω |
      (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
  have hreal := lemma_C_4_case2_tail_of_setMeasure (d := d) ℱ hn hnm hΔ hc hC h2l hl_le hLam_le_n
    hcase2 hℓ_meas hℓ_geom
  have hmax : max n 2 = n := Nat.max_eq_left hn
  rw [hmax]
  rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hcast : ENNReal.ofReal (((n : ℝ) ^ d)⁻¹) = (((n : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (by omega)) d
    rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg n),
      ENNReal.ofReal_natCast]
  rw [← hcast]
  exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hreal)

/-- **Equation `eq:Delta-concentration` (paper's exact `2 m / Δ^c` threshold under `676 ≤ Δ^c`).**

When `C_λ = 1` and `676 ≤ Δ^c` (which holds for all `Δ ≥ 2` if `c ≥ 10`, or all `c ≥ 1` if
`Δ ≥ 676`), `sum_alpha_le_quarter` gives `∑ α_j ≤ m / (4 Δ^c)`, so setting `t = m / Δ^c` yields
```
Pr[2 m / Δ^c ≤ ∑_{j : Fin l} ℓ_j · log (n / (l - j))] ≤ exp (-m / (16 · Δ^c · log n)).
```
(Line 97 of `small-delta.tex` writes `1 / (4 log n)` for `min_j 1 / (2 α_j) = 1 / (8 log n)`,
giving `16` instead of `8`, and `eq:Delta-expect` requires `676 ≤ Δ^c`.)

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Uses the no-isolated-vertex bound `n ≤ 2 m` rather than `m ≥ n` (`small-delta.tex:83`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_paper_bound_of_setMeasure
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hΔc : (676 : ℝ) ≤ (Δ : ℝ) ^ c)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1)) :
    μ.real {ω |
      2 * (m : ℝ) / (Δ : ℝ) ^ c ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      Real.exp (-((m : ℝ) / (16 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΔc_pos : (0 : ℝ) < (Δ : ℝ) ^ c := pow_pos (Nat.cast_pos.mpr (by omega)) c
  rcases Nat.eq_zero_or_pos l with rfl | hl_pos
  · have hpos : 0 < 2 * (m : ℝ) / (Δ : ℝ) ^ c := by positivity
    have hempty : {ω : Ω |
        2 * (m : ℝ) / (Δ : ℝ) ^ c ≤
          ∑ j : Fin 0, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((0 - j.val : ℕ) : ℝ))} = ∅ := by
      ext ω; simp only [Finset.univ_eq_empty, Finset.sum_empty, Set.mem_ofPred_eq,
        Set.mem_empty_iff_false, iff_false, not_le]; exact hpos
    rw [hempty, measureReal_empty]
    exact (Real.exp_pos _).le
  have : NeZero l := ⟨by omega⟩
  set S : ℝ := ∑ j : Fin l, 4 * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))
  set t : ℝ := (m : ℝ) / (Δ : ℝ) ^ c
  have hS_le : S ≤ (m : ℝ) / (4 * (Δ : ℝ) ^ c) :=
    sum_alpha_le_quarter (by omega) hnm hΔ hc hΔc hl_le hLam_le_n
  have hsub : {ω | 2 * (m : ℝ) / (Δ : ℝ) ^ c ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ⊆
      {ω | S + t ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hSt : S + t ≤ 2 * (m : ℝ) / (Δ : ℝ) ^ c := by
      have : (m : ℝ) / (4 * (Δ : ℝ) ^ c) + (m : ℝ) / (Δ : ℝ) ^ c =
          (5 / 4) * ((m : ℝ) / (Δ : ℝ) ^ c) := by ring
      have : 2 * (m : ℝ) / (Δ : ℝ) ^ c = 2 * ((m : ℝ) / (Δ : ℝ) ^ c) := by ring
      have : 0 ≤ (m : ℝ) / (Δ : ℝ) ^ c := by positivity
      dsimp only [t]
      linarith
    linarith
  have hconc := lemma_C_4_concentration_of_setMeasure ℱ hn h2l hℓ_meas hℓ_geom t
  have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrem_ge : (m : ℝ) / (2 * (Δ : ℝ) ^ c) ≤ t - 2 * S := by
    have : (m : ℝ) / (Δ : ℝ) ^ c - 2 * ((m : ℝ) / (4 * (Δ : ℝ) ^ c)) =
        (m : ℝ) / (2 * (Δ : ℝ) ^ c) := by ring
    dsimp only [t]
    linarith
  have hexp_le : Real.exp (-(t - 2 * S) / (8 * Real.log (n : ℝ))) ≤
      Real.exp (-((m : ℝ) / (16 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv : (m : ℝ) / (2 * (Δ : ℝ) ^ c) / (8 * Real.log (n : ℝ)) ≤
        (t - 2 * S) / (8 * Real.log (n : ℝ)) :=
      div_le_div_of_nonneg_right hrem_ge (by positivity)
    have hrew : (m : ℝ) / (2 * (Δ : ℝ) ^ c) / (8 * Real.log (n : ℝ)) =
        (m : ℝ) / (16 * (Δ : ℝ) ^ c * Real.log (n : ℝ)) := by ring
    rw [hrew] at hdiv
    rw [neg_div]
    linarith
  exact le_trans (measureReal_mono hsub) (le_trans hconc hexp_le)

/-- `condExp` form of `lemma_C_4_case2_paper_bound_of_setMeasure`.

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Uses the no-isolated-vertex bound `n ≤ 2 m` rather than `m ≥ n` (`small-delta.tex:83`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_paper_bound
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c)
    (hΔc : (676 : ℝ) ≤ (Δ : ℝ) ^ c)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1,
      μ[{ω | k ≤ ℓ j ω}.indicator (fun _ => (1 : ℝ)) | ℱ j.val] ≤ᵐ[μ]
        fun _ => (1 / 2 : ℝ) ^ (k - 1)) :
    μ.real {ω |
      2 * (m : ℝ) / (Δ : ℝ) ^ c ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} ≤
      Real.exp (-((m : ℝ) / (16 * (Δ : ℝ) ^ c * Real.log (n : ℝ)))) := by
  refine lemma_C_4_case2_paper_bound_of_setMeasure ℱ hn hnm hΔ hc hΔc h2l hl_le hLam_le_n
    hℓ_meas (fun j k hk A hA => ?_)
  have hE : MeasurableSet[m₀] {ω | k ≤ ℓ j ω} :=
    measurableSet_le measurable_const ((hℓ_meas j).mono (ℱ.le _) le_rfl)
  exact measureReal_inter_le_of_condExp_indicator_le (ℱ.le j.val) hE (hℓ_geom j k hk) hA

/-- Corollary for Proposition C.3 / C.5 cutoff weights `log₂ (n / (l - j)) + 1`:
since `2 l ≤ n` implies `n / (l - j) ≥ 2`, `log₂ (n / (l - j)) + 1 ≤ 3 · log (n / (l - j))`, so
multiplying the threshold by `3` bounds the base-2 weighted attempt sum with the same probability.

Departure from the paper:
1. Sets `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Uses the no-isolated-vertex bound `n ≤ 2 m` rather than `m ≥ n` (`small-delta.tex:83`). See
   `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_tail_log2_add_one
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {n m Δ c l d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 2 ≤ Δ) (hc : 1 ≤ c) (hC : 1 ≤ C_lam)
    (h2l : 2 * l ≤ n)
    (hl_le : (l : ℝ) ≤ C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c))
    (hLam_le_n : C_lam * (m : ℝ) / (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ))
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_geom : ∀ j : Fin l, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1)) :
    μ.real {ω |
      3 * (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) *
          (Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) / Real.log 2 + 1)} ≤
      (((n : ℝ) ^ d)⁻¹) := by
  have hsub : {ω |
      3 * (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) *
          (Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) / Real.log 2 + 1)} ⊆
      {ω |
      (3 * appcExpectConst c C_lam + 32 * (d : ℝ)) * ((m : ℝ) / (Δ : ℝ) ^ c) ≤
        ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ))} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hsum_le : ∑ j : Fin l, (ℓ j ω : ℝ) *
          (Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) / Real.log 2 + 1) ≤
        3 * ∑ j : Fin l, (ℓ j ω : ℝ) * Real.log ((n : ℝ) / ((l - j.val : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h2_le : (2 : ℝ) ≤ (n : ℝ) / ((l - j.val : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((l - j.val : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [le_div_iff₀ hpos]
        exact_mod_cast (by omega : 2 * (l - j.val) ≤ n)
      have h3 := nat_log_div_add_one_le_three_mul_real_log h2_le
      have hmul := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (ℓ j ω))
      linarith
    linarith
  exact le_trans (measureReal_mono hsub)
    (lemma_C_4_case2_tail_of_setMeasure ℱ hn hnm hΔ hc hC h2l hl_le hLam_le_n hcase2
      hℓ_meas hℓ_geom)

/-- Non-vacuity check: all hypotheses of `lemma_C_4_case2_tail_of_setMeasure` and
`lemma_C_4_case2_paper_bound_of_setMeasure` hold simultaneously (witnessed on the point-mass
probability space with `n = m = 2^25`, `Δ = 2`, `c = 10`, `l = 1`, `C_lam = 1`, `ℓ j _ = 1`). -/
example (d : ℕ) :
    let m₀ : MeasurableSpace Unit := ⊤
    let μ : Measure[m₀] Unit := Measure.dirac ()
    let N : ℕ := 2 ^ 25
    let ℓ : Fin 1 → Unit → ℕ := fun _ _ => 1
    μ.real {ω |
      (3 * appcExpectConst 10 1 + 32 * (d : ℝ)) * ((N : ℝ) / ((2 : ℕ) : ℝ) ^ 10) ≤
        ∑ j : Fin 1, (ℓ j ω : ℝ) * Real.log ((N : ℝ) / ((1 - j.val : ℕ) : ℝ))} ≤
      (((N : ℝ) ^ d)⁻¹) ∧
    μ.real {ω |
      2 * (N : ℝ) / ((2 : ℕ) : ℝ) ^ 10 ≤
        ∑ j : Fin 1, (ℓ j ω : ℝ) * Real.log ((N : ℝ) / ((1 - j.val : ℕ) : ℝ))} ≤
      Real.exp (-((N : ℝ) / (16 * ((2 : ℕ) : ℝ) ^ 10 * Real.log (N : ℝ)))) := by
  intro m₀ μ N ℓ
  let ℱ : Filtration ℕ m₀ := ⟨fun _ => m₀, fun _ _ _ => le_rfl, fun _ => le_rfl⟩
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ 25 := by norm_num [N]
  have hlog : Real.log (N : ℝ) ≤ 25 := by
    rw [hN_cast, Real.log_pow]
    have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    norm_num
    linarith
  have hcase2 : ((2 : ℕ) : ℝ) ^ (2 * 10) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := by
      rw [hN_cast]; exact Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog_pos]
    have hnum : ((2 : ℕ) : ℝ) ^ (2 * 10) * 25 ≤ (N : ℝ) := by rw [hN_cast]; norm_num
    nlinarith
  have hgeom : ∀ j : Fin 1, ∀ k ≥ 1, ∀ A, MeasurableSet[ℱ j.val] A →
      μ.real (A ∩ {ω | k ≤ ℓ j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (k - 1) := by
    intro j k hk A _
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp only [Nat.sub_self, pow_zero, mul_one]
      exact measureReal_mono Set.inter_subset_left
    · have hempty : {ω : Unit | k ≤ ℓ j ω} = ∅ := by
        ext ω; simp only [ℓ, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
      rw [hempty, Set.inter_empty, measureReal_empty]
      positivity
  have hmeas : ∀ j : Fin 1, Measurable[ℱ (j.val + 1)] (ℓ j) := fun _ => measurable_const
  have hl_le : ((1 : ℕ) : ℝ) ≤ (N : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * 10) := by
    rw [hN_cast]; norm_num
  have hLam_le : (N : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * 10) ≤ (N : ℝ) := by
    rw [hN_cast]; norm_num
  have h2N : 2 ≤ N := by decide
  have hN2N : N ≤ 2 * N := by omega
  refine ⟨?_, ?_⟩
  · exact lemma_C_4_case2_tail_of_setMeasure (μ := μ) ℱ (n := N) (m := N)
      (Δ := 2) (c := 10) (l := 1) (d := d) (C_lam := 1) h2N hN2N (by decide)
      (by decide) le_rfl (by omega) (by simpa using hl_le) (by simpa using hLam_le)
      hcase2 hmeas hgeom
  · exact lemma_C_4_case2_paper_bound_of_setMeasure (μ := μ) ℱ (n := N) (m := N)
      (Δ := 2) (c := 10) (l := 1) h2N hN2N (by decide) (by decide) (by norm_num)
      (by omega) hl_le hLam_le hmeas hgeom

end LemmaC4Concentration

end Vizing
