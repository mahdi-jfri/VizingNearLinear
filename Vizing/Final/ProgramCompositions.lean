module

public import Vizing.Final.MainModel
public import Vizing.Final.MultiEulerColor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parametric Program Compositions with Arbitrary Constants and `ℝ≥0∞` Costs

WordRAM Las Vegas programs have instruction-level step constants that differ from the Lean models'
constants, and their running time `costOf : Ω → ℝ≥0∞` takes value `⊤` on the measure-zero
non-terminating event (`(⊤ : ℝ≥0∞).toReal = 0`, so naively converting to `ℝ` via `.toReal` does not
exclude diverging outcomes from `{ω | cost ≤ B}`).

This file provides the parametric, `ℝ≥0∞`-cost forms of the Section 10 and Appendix A probability
compositions for WordRAM program proofs at each stage:

* **Stage `Extend-To` (Lemma 10.2, simple graphs and multigraphs):**
  - `lemma_10_2_tail_gen_ennreal` (arbitrary `cufDenom, D_dec, constCuf, constUf`, `R : ℕ → Ω → ℝ≥0∞`;
    a.s. finiteness is derived internally from `hR_tail` and `hR_zero`) — matches
    `EdgeGraph.lemma_10_1_multi` / WordRAM `costOf` directly.
  - `lemma_10_2_tail_ennreal` (simple-graph specialization `cufDenom = 18`).
  - `lemma_10_2_multi_tail_ennreal` (multigraph wrapper pairing `lemma_10_2_tail_gen_ennreal` with
    `extendToT0Gen_le_linear_log`).
* **Stage `Euler-Color` (Lemma 10.4 & Lemma A.10):**
  - `lemma_10_4_tail_ennreal` (arbitrary `C4, Tdet, α, β`, `X : Fin k → Ω → ℝ≥0∞`; a.s. finiteness
    is derived internally from `htail`).
  - `lemma_A_10_tail_ennreal` (multigraph alias of `lemma_10_4_tail_ennreal`).
  - `lemma_A_10_whp_ennreal_cost` (arbitrary `C_eul, C4`, `X : Fin k → Ω → ℝ≥0∞`, returning
    `1 - (max n 2)^{-(d + 2)} ≤ μ {ω | ofReal Tdet + ∑ X_i ≤ ofReal budget}`, which automatically
    excludes every `X_i ω = ⊤` outcome).
* **Stage `Wrap-Up` (Lemma 10.5) & Top-Level Theorem 1.1:**
  - `lemma_10_5_whp_arith_gen` and `theorem_1_1_tail_to_whp_arith_gen` (arbitrary program constants
    `C_eul, D_dec, constCuf, constUf, constP2`).
  - `theorem_1_1_whp_ennreal_cost` (full parametric three-stage composition for Theorem 1.1 taking
    program constants `(C4, C_eul, D_dec, constCuf, constUf, constP2, K_dict)` and `ℝ≥0∞`-valued
    `X_eul`, `R_wrap`, without requiring dummy subproblems on `Δ ≤ 2` graphs).
  - For abstract event-level three-stage composition, callers may also use
    `theorem_1_1_compose_whp` (`Vizing/Final/MainModel.lean`).
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### General `ℝ≥0∞` → `ℝ` tail-reduction helpers (excluding `⊤` on a null set) -/

section ENNRealHelpers

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}

/-- If `0 < B`, then `B ≤ (X ω).toReal` implies `ENNReal.ofReal B ≤ X ω` (since `⊤.toReal = 0 < B`
forces `X ω ≠ ⊤`). -/
theorem inter_toReal_ge_subset_ennreal {A : Set Ω} {X : Ω → ℝ≥0∞} {B : ℝ} (hB : 0 < B) :
    A ∩ {ω | B ≤ (X ω).toReal} ⊆ A ∩ {ω | ENNReal.ofReal B ≤ X ω} := by
  rintro ω ⟨hA, hle⟩
  simp only [Set.mem_ofPred_eq] at hle
  refine ⟨hA, ?_⟩
  have hne : X ω ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.toReal_top] at hle
    linarith
  have h1 : ENNReal.ofReal B ≤ ENNReal.ofReal (X ω).toReal := ENNReal.ofReal_le_ofReal hle
  rwa [ENNReal.ofReal_toReal hne] at h1

/-- **Reduction of an `ℝ≥0∞` tail probability to `.toReal` under a.s. finiteness:**
if `0 ≤ D` and every `X i` (`i ∈ s`) is finite a.s. (`μ {ω | X i ω = ⊤} = 0`), then
`μ.real {ω | ofReal B ≤ ofReal D + ∑ i ∈ s, X i ω} ≤ μ.real {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal}`.
Crucially, the LHS event includes every outcome with `X i ω = ⊤`, so bounding it controls both
non-termination and excessive finite cost simultaneously. -/
theorem measureReal_ennreal_sum_tail_le [IsProbabilityMeasure μ] {ι : Type*} (s : Finset ι)
    {D B : ℝ} (hD : 0 ≤ D) {X : ι → Ω → ℝ≥0∞}
    (hfin : ∀ i ∈ s, μ {ω | X i ω = ⊤} = 0) :
    μ.real {ω | ENNReal.ofReal B ≤ ENNReal.ofReal D + ∑ i ∈ s, X i ω} ≤
      μ.real {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal} := by
  let N : Set Ω := ⋃ i ∈ s, {ω | X i ω = ⊤}
  have hN_zero : μ N = 0 := by
    have hle : μ N ≤ ∑ i ∈ s, μ {ω | X i ω = ⊤} := measure_biUnion_finset_le s _
    have hsum0 : ∑ i ∈ s, μ {ω | X i ω = ⊤} = 0 := Finset.sum_eq_zero hfin
    exact le_antisymm (hle.trans_eq hsum0) zero_le
  have hsub : {ω | ENNReal.ofReal B ≤ ENNReal.ofReal D + ∑ i ∈ s, X i ω} ⊆
      N ∪ {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal} := by
    intro ω hω
    by_cases hmem : ω ∈ N
    · exact Or.inl hmem
    · right
      have hne : ∀ i ∈ s, X i ω ≠ ⊤ := fun i hi htop =>
        hmem (Set.mem_biUnion hi htop)
      have hsum_eq : ∑ i ∈ s, X i ω = ENNReal.ofReal (∑ i ∈ s, (X i ω).toReal) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun i hi => (ENNReal.ofReal_toReal (hne i hi)).symm
      have hsum_nn : 0 ≤ ∑ i ∈ s, (X i ω).toReal :=
        Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
      have hle' : ENNReal.ofReal B ≤ ENNReal.ofReal (D + ∑ i ∈ s, (X i ω).toReal) := by
        rw [ENNReal.ofReal_add hD hsum_nn, ← hsum_eq]
        exact hω
      exact (ENNReal.ofReal_le_ofReal_iff (by linarith)).mp hle'
  have h1 : μ.real {ω | ENNReal.ofReal B ≤ ENNReal.ofReal D + ∑ i ∈ s, X i ω} ≤
      μ.real (N ∪ {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal}) :=
    measureReal_mono hsub (measure_ne_top μ _)
  have h2 : μ.real (N ∪ {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal}) ≤
      μ.real N + μ.real {ω | B ≤ D + ∑ i ∈ s, (X i ω).toReal} :=
    measureReal_union_le _ _
  have hN_real : μ.real N = 0 := by simp [measureReal_def, hN_zero]
  linarith

end ENNRealHelpers

/-! ### Stage `Extend-To` (Lemma 10.2) with arbitrary program constants and `ℝ≥0∞` costs -/

section ExtendToENNReal

/-- **Lemma 10.2 tail bound (general `cufDenom` and arbitrary program constants, `ℝ≥0∞` phase costs):**
for `R : ℕ → Ω → ℝ≥0∞` (vanishing once `lamSeq j ω ≤ lam0`) satisfying the conditional Lemma 10.1
tail on `ENNReal.ofReal ((1 + δ') * 2 * (constUf * m)) ≤ R j ω`, derives a.s. finiteness
`μ {ω | R j ω = ⊤} = 0` internally via `le_zero_of_le_mul_exp_neg` and bounds the `ℝ≥0∞` total-cost
exceedance event (including any diverging phase `R j ω = ⊤`) by `exp(-δ · lam0 / 200)`. -/
theorem lemma_10_2_tail_gen_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m)
    (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ENNReal.ofReal ((1 + δ) *
          (2 * extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0)) ≤
        ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  have hR_fin : ∀ j < extendToMaxIters D_dec lam lam0, μ {ω | R j ω = ⊤} = 0 := by
    intro j hj
    let A_pos : Set Ω := {ω | lam0 < lamSeq j ω}
    have hA_meas : MeasurableSet[ℱ j] A_pos :=
      measurableSet_lt measurable_const (hlam_meas j hj)
    have hA_lo : ∀ ω ∈ A_pos, (lam0 : ℝ) ≤ (lamSeq j ω : ℝ) := fun ω hω => by
      exact_mod_cast (le_of_lt hω)
    have ha_pos : 0 < (lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ) := by
      have h1 : (0 : ℝ) < (lam0 : ℝ) := by exact_mod_cast (by omega : 0 < lam0)
      have h2 : (0 : ℝ) < ((100 * cufDenom : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 100 * cufDenom)
      exact div_pos h1 h2
    have hreal_le0 : μ.real {ω | R j ω = ⊤} ≤ 0 := by
      refine le_zero_of_le_mul_exp_neg (C := μ.real A_pos) measureReal_nonneg ha_pos fun δ' hδ' => ?_
      have hsub : {ω | R j ω = ⊤} ⊆
          A_pos ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω} := by
        intro ω htop
        simp only [Set.mem_ofPred_eq] at htop
        refine ⟨?_, ?_⟩
        · by_contra hle
          simp only [A_pos, Set.mem_ofPred_eq, not_lt] at hle
          have h0' := hR_zero j hj ω hle
          rw [h0'] at htop
          exact ENNReal.zero_ne_top htop
        · simp [htop]
      have h1 := measureReal_mono hsub (measure_ne_top μ _)
      have h2 := hR_tail j hj (lam0 : ℝ) (Nat.cast_nonneg _) δ' hδ' A_pos hA_meas hA_lo
      have hexp : -(δ' * (lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ)) =
          -(δ' * ((lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ))) := by ring
      rw [← hexp]
      exact h1.trans h2
    have hreal0 : μ.real {ω | R j ω = ⊤} = 0 := le_antisymm hreal_le0 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ _)
  have hD_nn : 0 ≤ extendToDetBound D_dec constCuf m Δ lam lam0 := by
    unfold extendToDetBound; positivity
  have hred := measureReal_ennreal_sum_tail_le (μ := μ)
    (Finset.range (extendToMaxIters D_dec lam lam0)) hD_nn (X := R)
    (B := (1 + δ) * (2 * extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0))
    (fun j hj => hR_fin j (Finset.mem_range.mp hj))
  refine hred.trans ?_
  exact lemma_10_2_tail_gen ℱ hcd hD hcu hm h0 hlt hlam_meas hlam_0 hlam_mono hlam_decay
    (fun j hj ω hle => by simp [hR_zero j hj ω hle])
    (fun j hj L_lo hL δ' hδ' A hA hA_lo => by
      have hB_pos : 0 < (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) := by
        have h1 : (0 : ℝ) < (constUf : ℝ) := by exact_mod_cast (by omega : 0 < constUf)
        have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        positivity
      exact (measureReal_mono (inter_toReal_ge_subset_ennreal hB_pos) (measure_ne_top μ _)).trans
        (hR_tail j hj L_lo hL δ' hδ' A hA hA_lo))
    hδ

/-- Simple-graph (`cufDenom = 18`) specialization of `lemma_10_2_tail_gen_ennreal` for `ℝ≥0∞`
phase costs and arbitrary program constants `(D_dec, constCuf, constUf)`. -/
theorem lemma_10_2_tail_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m) (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800)))
    {δ : ℝ} (hδ : 0 < δ) :
    μ.real {ω | ENNReal.ofReal ((1 + δ) * (2 * extendToT0 D_dec constCuf constUf m Δ lam lam0)) ≤
        ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) := by
  simpa [extendToT0] using lemma_10_2_tail_gen_ennreal (cufDenom := 18) ℱ (by omega) hD hcu hm h0
    hlt hlam_meas hlam_0 hlam_mono hlam_decay hR_zero (by simpa using hR_tail) hδ

/-- Multigraph Lemma 10.2 tail bound with `ℝ≥0∞` phase costs and explicit `O(m (log(λ/λ₀) + 1) + Δ λ)`
bound on `T₀` (`ℝ≥0∞`-cost form of `lemma_10_2_multi_tail` for WordRAM programs). -/
theorem lemma_10_2_multi_tail_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m)
    (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    let T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConstGen cufDenom D_dec constCuf constUf
    μ.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
        ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) ∧
    T₀ ≤ (Cext : ℝ) * ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ)) :=
  ⟨lemma_10_2_tail_gen_ennreal ℱ hcd hD hcu hm h0 hlt hlam_meas hlam_0 hlam_mono hlam_decay
      hR_zero hR_tail hδ,
   extendToT0Gen_le_linear_log hD h0 hlt.le⟩

end ExtendToENNReal

/-! ### Stage `Euler-Color` (Lemma 10.4 & Lemma A.10) with `ℝ≥0∞` costs -/

section EulerColorENNReal

/-- **Lemma 10.4 tail bound (`ℝ≥0∞` subproblem costs, arbitrary program constants):**
for adapted `X : Fin k → Ω → ℝ≥0∞` satisfying the conditional `Extend-To` tail on
`ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω`, derives a.s. finiteness `μ {ω | X i ω = ⊤} = 0`
internally via `le_zero_of_le_mul_exp_neg` and bounds the `ℝ≥0∞` exceedance event (including any
diverging subproblem `X i ω = ⊤`) by `exp(-δ m log₂ Δ / (200 Δ))`.

Departure from the paper:
1. `logn.tex:125-135` applies Proposition 10.3 to subproblem runtimes as if independent; we use
   stochastic domination before independent Proposition 10.3 via `lemma_10_4_tail`. See
   `corrections/paper.md`, "Lemma 10.4, independence".
2. `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally, which fails when `m` is
   small next to `n`; exposing this parameterized tail bound yields `O(d m log n)` w.h.p. for all
   graphs and `O(d m log Δ)` w.h.p. when `n ≤ 2 m`. See `corrections/paper.md`,
   "Lemma 10.4, small `m`". -/
theorem lemma_10_4_tail_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C4 m Δ : ℕ} (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ≥0∞} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω}) ≤
        μ.real A * Real.exp (-δ' * β i))
    {δ : ℝ} (hδ : 0 < δ) :
    let Sα := ∑ i, α i
    let Sratio := 2 * ∑ i, α i / β i
    let T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
    μ.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal Tdet + ∑ i, X i ω} ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) := by
  intro Sα Sratio T₀
  have hX_fin : ∀ i : Fin k, μ {ω | X i ω = ⊤} = 0 := by
    intro i
    have hreal_le0 : μ.real {ω | X i ω = ⊤} ≤ 0 := by
      refine le_zero_of_le_mul_exp_neg (C := μ.real Set.univ) measureReal_nonneg (hβ i) fun δ' hδ' => ?_
      have hsub : {ω | X i ω = ⊤} ⊆
          Set.univ ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω} := by
        intro ω htop
        simp only [Set.mem_ofPred_eq] at htop
        exact ⟨Set.mem_univ _, by simp [htop]⟩
      have h1 := measureReal_mono hsub (measure_ne_top μ _)
      have h2 := htail i δ' hδ' Set.univ MeasurableSet.univ
      simpa [neg_mul] using h1.trans h2
    have hreal0 : μ.real {ω | X i ω = ⊤} = 0 := le_antisymm hreal_le0 measureReal_nonneg
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ _)
  have hred := measureReal_ennreal_sum_tail_le (μ := μ) (Finset.univ : Finset (Fin k)) hTdet
    (X := X) (B := (1 + δ) * (2 * T₀)) (fun i _ => hX_fin i)
  refine hred.trans ?_
  exact lemma_10_4_tail ℱ hC4 hΔ hTdet (fun i => (hX_meas i).ennreal_toReal) hα hβ hratio
    (fun i δ' hδ' A hA => by
      have hB_pos : 0 < (1 + δ') * α i := mul_pos (by linarith) (hα i)
      exact (measureReal_mono (inter_toReal_ge_subset_ennreal hB_pos) (measure_ne_top μ _)).trans
        (htail i δ' hδ' A hA))
    hδ

/-- **Lemma A.10 tail bound (`ℝ≥0∞` subproblem costs, arbitrary program constants):**
multigraph alias of `lemma_10_4_tail_ennreal`.

Departure from the paper:
1. As in Lemma 10.4 (`logn.tex:125-135`), subproblem runtimes are dependent, so this bound applies
   stochastic domination before independent Proposition 10.3 via `lemma_10_4_tail`. See
   `corrections/paper.md`, "Lemma 10.4, independence".
2. The paper claims `O(m log Δ)` w.h.p. unconditionally, which fails when `m` is small next to `n`;
   exposing this parameterized tail bound yields `O(d m log Δ)` w.h.p. when `n ≤ 2 m`. See
   `corrections/paper.md`, "Lemma 10.4, small `m`". -/
theorem lemma_A_10_tail_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C4 m Δ : ℕ} (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ≥0∞} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω}) ≤
        μ.real A * Real.exp (-δ' * β i))
    {δ : ℝ} (hδ : 0 < δ) :
    let Sα := ∑ i, α i
    let Sratio := 2 * ∑ i, α i / β i
    let T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
    μ.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal Tdet + ∑ i, X i ω} ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) :=
  lemma_10_4_tail_ennreal ℱ hC4 hΔ hTdet hX_meas hα hβ hratio htail hδ

/-- **Lemma A.10 high-probability bound in `ℝ≥0∞` for `ℝ≥0∞`-valued costs and arbitrary program
constants `(C_eul, C4)`:**
every outcome in `{ω | ofReal Tdet + ∑ X_i ≤ ofReal budget}` automatically satisfies both
`∀ i, X i ω < ⊤` (termination) and the finite `O(d · m · (log₂ Δ + 1) + 1)` time bound.

Departure from the paper:
1. Obtaining `O(d m log Δ)` w.h.p. requires the no-isolated-vertex hypothesis `n ≤ 2 m`, since the
   paper's unconditional `O(m log Δ)` w.h.p. claim fails when `m ≪ n`. See `corrections/paper.md`,
   "Lemma 10.4, small `m`".
2. Subproblem runtimes are dependent, so `lemma_A_10_tail_ennreal` applies stochastic domination
   before independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, independence". -/
theorem lemma_A_10_whp_ennreal_cost
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C_eul C4 n m Δ d : ℕ}
    (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ≥0∞} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω}) ≤
        μ.real A * Real.exp (-δ' * β i))
    (hT₀ : eulerT0 C4 m Δ Tdet (∑ i, α i) (2 * ∑ i, α i / β i) ≤
      (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | ENNReal.ofReal Tdet + ∑ i, X i ω ≤
        ENNReal.ofReal (((3204 * C_eul * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))} := by
  set Sα := ∑ i, α i
  set Sratio := 2 * ∑ i, α i / β i
  set T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
  have harith := lemma_A_10_whp_arith (C_eul := C_eul) (d := d) hΔ hΔm hnm hT₀
  set δ := (800 * (d + 2) : ℝ)
  have htail_bound := lemma_A_10_tail_ennreal ℱ (m := m) hC4 hΔ hTdet hX_meas hα hβ
    hratio htail harith.1
  have hbad_real : μ.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
        ENNReal.ofReal Tdet + ∑ i, X i ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    htail_bound.trans harith.2.1
  have hsub : ({ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal Tdet + ∑ i, X i ω})ᶜ ⊆
      {ω | ENNReal.ofReal Tdet + ∑ i, X i ω ≤
        ENNReal.ofReal (((3204 * C_eul * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact le_trans hω.le (ENNReal.ofReal_le_ofReal harith.2.2)
  exact prob_ge_one_sub_of_measureReal_compl_le (μ := μ) (n := n) (d := d + 2)
    ((measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top μ _)).trans
      (by simpa [compl_compl] using hbad_real))

end EulerColorENNReal

/-! ### Stage `Wrap-Up` (Lemma 10.5) & Top-Level Theorem 1.1 with arbitrary program constants -/

section Theorem1_1Program

/-- **Parametric Lemma 10.5 w.h.p. arithmetic (arbitrary Phase 2 constant `constP2`):**
generalizes `lemma_10_5_whp_arith` from model constant `987` to any program constant `constP2`. -/
theorem lemma_10_5_whp_arith_gen {D_dec constCuf constUf constP2 n m Δ lam d : ℕ}
    (hD : 2 ≤ D_dec) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m) (hmn : m ≤ n * n)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : wrapUpThreshold n < lam) :
    let lam0 := wrapUpThreshold n
    let T₀ := extendToT0 D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConst D_dec constCuf constUf
    let δ : ℝ := 2 * ((d + 2 : ℕ) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) + (constP2 * (m * Nat.log 2 (max n 2) + 1) : ℕ) + 1 ≤
      ((72 * Cext * (d + 2) + constP2 + 1 : ℕ) : ℝ) *
        ((m * Nat.log 2 (max n 2) + 1 : ℕ) : ℝ) := by
  intro lam0 T₀ Cext δ
  have hbase := lemma_10_5_whp_arith (D_dec := D_dec) (constCuf := constCuf) (constUf := constUf)
    (d := d) hD hΔ hΔm hmn hlam_hi hlam_gt
  refine ⟨hbase.1, hbase.2.1, ?_⟩
  have h2 : (1 + δ) * (2 * T₀) + ((987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) : ℝ) + 1 ≤
      ((72 * Cext * (d + 2) + 988 : ℕ) : ℝ) * ((m * Nat.log 2 (max n 2) + 1 : ℕ) : ℝ) :=
    hbase.2.2
  have hmlog_ge1 : (1 : ℝ) ≤ ((m * Nat.log 2 (max n 2) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 1 ≤ m * Nat.log 2 (max n 2) + 1)
  push_cast at h2 ⊢
  nlinarith

/-- **Parametric Theorem 1.1 tail-to-w.h.p. arithmetic (arbitrary program constants
`C_eul, D_dec, constCuf, constUf, constP2`):**
generalizes `theorem_1_1_tail_to_whp_arith` so WordRAM program proofs can plug in their own
instruction-level constants. -/
theorem theorem_1_1_tail_to_whp_arith_gen {V E : Type*} [Fintype V] [DecidableEq V]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hΔ3 : 3 ≤ G.maxDeg)
    {C_eul D_dec constCuf constUf constP2 lam d : ℕ}
    (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (C_eul : ℝ) * (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam_hi : lam ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let C_ext := extendToConst D_dec constCuf constUf
    let K_alg := (1204 * C_eul + 72 * C_ext) * (d + 2) + constP2 + 2
    ∃ δ_eul δ_wrap : ℝ,
      0 < δ_eul ∧ 0 < δ_wrap ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      Real.exp (-(δ_wrap * (wrapUpThreshold n : ℝ) / 200)) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if wrapUpThreshold n < lam then
          (1 + δ_wrap) * (2 * extendToT0 D_dec constCuf constUf m Δ lam (wrapUpThreshold n))
         else 0) +
        (constP2 * (m * Nat.log 2 (max n 2) + 1) : ℕ) + 2 ≤
        (K_alg : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
  intro n m Δ C_ext K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hΔn1 : Δ + 1 ≤ n := G.maxDeg_add_one_le_card hsimp (by omega)
  have hn4 : 4 ≤ n := by omega
  have hΔn : Δ ≤ n := by omega
  have hmn : m ≤ n * n := G.card_edges_le_card_sq hsimp
  have hlog_eq : m * Nat.log 2 (max n 2) + 1 = m * Nat.log 2 n + 1 := mul_nat_log_max_two_eq G
  have heul := lemma_10_4_general_whp_arith (C_eul := C_eul) (d := d) hΔ3 hΔm hn4 hΔn hT₀_eul
  refine ⟨200 * ((d + 2 : ℕ) : ℝ) * (Real.log (n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2)),
    2 * ((d + 2 : ℕ) : ℝ), heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · have hmax_pos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n 2)
    have hpow_eq : (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ =
        Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log ((max n 2 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hceil : 100 * Real.log ((max n 2 : ℕ) : ℝ) ≤ (wrapUpThreshold n : ℝ) :=
      wrapUpThreshold_ge_real n
    have hd2_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  · have hb1 : (1 + 200 * ((d + 2 : ℕ) : ℝ) * (Real.log (n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2))) *
        (2 * T₀_eul) ≤ ((1204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) :=
      heul.2.2
    have hmlog_ge1 : (1 : ℝ) ≤ ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ m * Nat.log 2 n + 1)
    split_ifs with hgt
    · have hwu := lemma_10_5_whp_arith_gen (D_dec := D_dec) (constCuf := constCuf)
        (constUf := constUf) (constP2 := constP2) (d := d) hD (by omega : 1 ≤ Δ) hΔm hmn
        hlam_hi hgt
      have hb2 := hwu.2.2
      rw [hlog_eq] at hb2 ⊢
      unfold K_alg
      push_cast at hb1 hb2 ⊢
      nlinarith
    · rw [hlog_eq]
      unfold K_alg
      have hnn : (0 : ℝ) ≤ (C_ext : ℝ) * ((d : ℝ) + 2) := by positivity
      push_cast at hb1 hmlog_ge1 ⊢
      nlinarith

private lemma eulerT0_nonneg {C4 m Δ : ℕ} {Tdet Sα Sratio : ℝ}
    (h1 : 0 ≤ Tdet) (h2 : 0 ≤ Sα) (h3 : 0 ≤ Sratio) :
    0 ≤ eulerT0 C4 m Δ Tdet Sα Sratio := by
  unfold eulerT0; positivity

private lemma extendToT0_nonneg (D_dec constCuf constUf m Δ lam lam0 : ℕ) :
    0 ≤ extendToT0 D_dec constCuf constUf m Δ lam lam0 := by
  unfold extendToT0 extendToT0Gen extendToDetBound; positivity

/-- **Three-stage high-probability composition for Theorem 1.1 with arbitrary program constants and
`ℝ≥0∞`-valued stage costs:**

Takes arbitrary program constants `(C4, C_eul, D_dec, constCuf, constUf, constP2, K_dict)` and
`ℝ≥0∞`-valued adapted stage costs `X_eul` (defined only for `3 ≤ Δ`, requiring no dummy subproblem
on `Δ ≤ 2` graphs) and `R_wrap` (a.s. finiteness is derived internally from the exponential tails).
Uses `lemma_10_4_tail_ennreal`, `lemma_10_2_tail_ennreal`, `theorem_1_1_tail_to_whp_arith_gen`, and
`compose_three_stages_seq_absorb` to produce the exact `EdgeColoringStatement` quantifier and `ℝ≥0∞`
bound: `∀ d, ∃ K, ∀ x, 1 - ((max n 2) ^ d)⁻¹ ≤ μ (Target x (K * (m * Nat.log 2 n + 1)))`. -/
theorem theorem_1_1_whp_ennreal_cost {ι Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ]
    (V E : ι → Type) [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [∀ x, DecidableEq (E x)]
    (G : ∀ x, EdgeGraph (V x) (E x)) (hsimp : ∀ x, (G x).IsSimple)
    {C4 C_eul D_dec constCuf constUf constP2 : ℕ}
    (hC4 : 1 ≤ C4) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (Target : ι → ℕ → Set Ω)
    (BadDict : ℕ → ι → Set Ω) (K_dict : ℕ → ℕ)
    (hdict : ∀ d x, μ.real (BadDict d x) ≤ (((max (Fintype.card (V x)) 2 : ℕ) : ℝ) ^ (d + 2))⁻¹)
    -- `Euler-Color` stochastic stage (required ONLY when `3 ≤ (G x).maxDeg`):
    (ℱ_eul : ∀ x, 3 ≤ (G x).maxDeg → Filtration ℕ m₀)
    (k_eul : ∀ x, 3 ≤ (G x).maxDeg → ℕ)
    (hk_pos : ∀ x h, 1 ≤ k_eul x h)
    (Tdet_eul : ∀ x, 3 ≤ (G x).maxDeg → ℝ)
    (X_eul : ∀ x (h : 3 ≤ (G x).maxDeg), Fin (k_eul x h) → Ω → ℝ≥0∞)
    (α_eul β_eul : ∀ x (h : 3 ≤ (G x).maxDeg), Fin (k_eul x h) → ℝ)
    (hTdet_nn : ∀ x h, 0 ≤ Tdet_eul x h)
    (hX_meas : ∀ x h (i : Fin (k_eul x h)), Measurable[ℱ_eul x h (i.val + 1)] (X_eul x h i))
    (hα_pos : ∀ x h i, 0 < α_eul x h i) (hβ_pos : ∀ x h i, 0 < β_eul x h i)
    (hratio : ∀ x (h : 3 ≤ (G x).maxDeg) i,
      1 / (400 * (C4 : ℝ) * ((G x).maxDeg : ℝ)) ≤ β_eul x h i / (2 * α_eul x h i))
    (htail_eul : ∀ x (h : 3 ≤ (G x).maxDeg) (i : Fin (k_eul x h)), ∀ δ' > 0, ∀ A,
      MeasurableSet[ℱ_eul x h i.val] A →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α_eul x h i) ≤ X_eul x h i ω}) ≤
        μ.real A * Real.exp (-δ' * β_eul x h i))
    (hT0_eul : ∀ x (h : 3 ≤ (G x).maxDeg),
      eulerT0 C4 (G x).edges.card (G x).maxDeg (Tdet_eul x h)
        (∑ i, α_eul x h i) (2 * ∑ i, α_eul x h i / β_eul x h i) ≤
        (C_eul : ℝ) * ((G x).edges.card : ℝ) *
          (Real.log ((G x).maxDeg : ℝ) / Real.log 2 + 1))
    -- `Wrap-Up` stochastic stage (used when `3 ≤ Δ` and `wrapUpThreshold n < lam_after x`):
    (lam_after : ι → ℕ) (hlam_hi : ∀ x, lam_after x ≤ ceilDiv (G x).edges.card (G x).maxDeg)
    (ℱ_wrap : ι → Filtration ℕ m₀)
    (lamSeq : ι → ℕ → Ω → ℕ) (R_wrap : ι → ℕ → Ω → ℝ≥0∞)
    (hwrap_meas : ∀ x j, j < extendToMaxIters D_dec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) →
      Measurable[ℱ_wrap x j] (lamSeq x j))
    (hwrap_init : ∀ x ω, lamSeq x 0 ω ≤ lam_after x)
    (hwrap_mono : ∀ x j, j < extendToMaxIters D_dec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω, lamSeq x (j + 1) ω ≤ lamSeq x j ω)
    (hwrap_decay : ∀ x j, j < extendToMaxIters D_dec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω,
      wrapUpThreshold (Fintype.card (V x)) < lamSeq x j ω →
      (lamSeq x (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq x j ω : ℝ))
    (hwrap_zero : ∀ x j, j < extendToMaxIters D_dec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω,
      lamSeq x j ω ≤ wrapUpThreshold (Fintype.card (V x)) → R_wrap x j ω = 0)
    (hwrap_tail : ∀ x, 3 ≤ (G x).maxDeg → wrapUpThreshold (Fintype.card (V x)) < lam_after x →
      ∀ j, j < extendToMaxIters D_dec (lam_after x) (wrapUpThreshold (Fintype.card (V x))) →
      ∀ (L_lo : ℝ), 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ_wrap x j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq x j ω : ℝ)) →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * ((G x).edges.card : ℝ)))) ≤
          R_wrap x j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800)))
    -- Link from bounded `ℝ≥0∞` stage costs (which automatically exclude `⊤`) to `Target`:
    (hgood_base : ∀ d x, (G x).maxDeg ≤ 2 →
      let K_alg := (1204 * C_eul + 72 * extendToConst D_dec constCuf constUf) * (d + 2) + constP2 + 2
      (BadDict d x)ᶜ ⊆
        Target x ((K_dict d + K_alg) *
          ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1)))
    (hgood_rec : ∀ d x (h : 3 ≤ (G x).maxDeg), ∀ ω, ω ∉ BadDict d x →
      let K_alg := (1204 * C_eul + 72 * extendToConst D_dec constCuf constUf) * (d + 2) + constP2 + 2
      ENNReal.ofReal (Tdet_eul x h) + ∑ i, X_eul x h i ω +
        (if wrapUpThreshold (Fintype.card (V x)) < lam_after x then
          ENNReal.ofReal (extendToDetBound D_dec constCuf (G x).edges.card (G x).maxDeg
            (lam_after x) (wrapUpThreshold (Fintype.card (V x)))) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec (lam_after x)
            (wrapUpThreshold (Fintype.card (V x)))), R_wrap x j ω
         else 0) +
        ENNReal.ofReal ((constP2 * ((G x).edges.card * Nat.log 2 (max (Fintype.card (V x)) 2) + 1) : ℕ) + 2) ≤
        ENNReal.ofReal ((K_alg : ℝ) * (((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1 : ℕ) : ℝ)) →
      ω ∈ Target x ((K_dict d + K_alg) *
        ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1))) :
    ∀ d : ℕ, ∃ K : ℕ, ∀ x : ι,
      1 - (((max (Fintype.card (V x)) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        μ (Target x (K * ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1))) := by
  intro d
  let K_alg := (1204 * C_eul + 72 * extendToConst D_dec constCuf constUf) * (d + 2) + constP2 + 2
  refine ⟨K_dict d + K_alg, fun x => ?_⟩
  set n := Fintype.card (V x)
  set m := (G x).edges.card
  set Δ := (G x).maxDeg
  have toENN : ∀ {S : Set Ω},
      μ.real S ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ →
      μ S ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    intro S hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
    have hpos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ (d + 2) :=
      pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
    have hcast : ENNReal.ofReal ((((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
        (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    rw [← hcast]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hS)
  by_cases hΔ2 : Δ ≤ 2
  · exact compose_three_stages_seq_absorb
      (Bad₁ := BadDict d x) (Bad₂ := ∅) (Bad₃ := ∅)
      (hsub := fun ω hω => hgood_base d x hΔ2 hω.1.1)
      (h₁ := toENN (hdict d x))
      (h₂ := by simp)
      (h₃ := by simp)
  · have hΔ3 : 3 ≤ Δ := by omega
    have : NeZero (k_eul x hΔ3) := ⟨by have := hk_pos x hΔ3; omega⟩
    set Sα := ∑ i, α_eul x hΔ3 i
    set Sratio := 2 * ∑ i, α_eul x hΔ3 i / β_eul x hΔ3 i
    set T₀_eul := eulerT0 C4 m Δ (Tdet_eul x hΔ3) Sα Sratio
    obtain ⟨δ_eul, δ_wrap, hδe_pos, hδw_pos, hexp_eul, hexp_wrap, hbudget⟩ :=
      theorem_1_1_tail_to_whp_arith_gen (C_eul := C_eul) (D_dec := D_dec) (constCuf := constCuf)
        (constUf := constUf) (constP2 := constP2) (d := d) (hsimp x) hΔ3 hD (hT0_eul x hΔ3)
        (hlam_hi x)
    set BadEul : Set Ω := {ω | ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul)) ≤
      ENNReal.ofReal (Tdet_eul x hΔ3) + ∑ i, X_eul x hΔ3 i ω}
    set BadWrp : Set Ω :=
      if wrapUpThreshold n < lam_after x then
        {ω | ENNReal.ofReal ((1 + δ_wrap) *
              (2 * extendToT0 D_dec constCuf constUf m Δ (lam_after x) (wrapUpThreshold n))) ≤
          ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ (lam_after x) (wrapUpThreshold n)) +
            ∑ j ∈ Finset.range (extendToMaxIters D_dec (lam_after x) (wrapUpThreshold n)),
              R_wrap x j ω}
      else ∅
    have hBadEul : μ.real BadEul ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
      (lemma_10_4_tail_ennreal (ℱ_eul x hΔ3) hC4 hΔ3 (hTdet_nn x hΔ3) (hX_meas x hΔ3)
        (hα_pos x hΔ3) (hβ_pos x hΔ3) (hratio x hΔ3) (htail_eul x hΔ3)
        hδe_pos).trans hexp_eul
    have hBadWrp : μ.real BadWrp ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ := by
      dsimp only [BadWrp]
      split_ifs with hgt
      · have hm1 : 1 ≤ m := le_trans (by omega : 1 ≤ Δ) (G x).maxDeg_le_card_edges
        exact (lemma_10_2_tail_ennreal (ℱ_wrap x) hD hcu hm1 (wrapUpThreshold_pos n) hgt
          (hwrap_meas x) (hwrap_init x) (hwrap_mono x) (hwrap_decay x)
          (hwrap_zero x) (hwrap_tail x hΔ3 hgt) hδw_pos).trans hexp_wrap
      · simp
    have hsub : (BadDict d x)ᶜ ∩ BadEulᶜ ∩ BadWrpᶜ ⊆
        Target x ((K_dict d + K_alg) * (m * Nat.log 2 n + 1)) := by
      rintro ω ⟨⟨h1, h2⟩, h3⟩
      refine hgood_rec d x hΔ3 ω h1 ?_
      have hlt_eul : ENNReal.ofReal (Tdet_eul x hΔ3) + ∑ i, X_eul x hΔ3 i ω ≤
          ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul)) := by
        have hlt : ENNReal.ofReal (Tdet_eul x hΔ3) + ∑ i, X_eul x hΔ3 i ω <
            ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul)) :=
          lt_of_not_ge (fun hle => h2 hle)
        exact hlt.le
      set W_rhs : ℝ := if wrapUpThreshold n < lam_after x then
          (1 + δ_wrap) * (2 * extendToT0 D_dec constCuf constUf m Δ (lam_after x)
            (wrapUpThreshold n))
        else 0
      have hle_wrap :
          (if wrapUpThreshold n < lam_after x then
            ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ (lam_after x) (wrapUpThreshold n)) +
              ∑ j ∈ Finset.range (extendToMaxIters D_dec (lam_after x) (wrapUpThreshold n)),
                R_wrap x j ω
           else 0) ≤
          ENNReal.ofReal W_rhs := by
        dsimp only [W_rhs]
        split_ifs with hgt
        · have h3' : ¬ ENNReal.ofReal ((1 + δ_wrap) *
              (2 * extendToT0 D_dec constCuf constUf m Δ (lam_after x) (wrapUpThreshold n))) ≤
              ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ (lam_after x) (wrapUpThreshold n)) +
              ∑ j ∈ Finset.range (extendToMaxIters D_dec (lam_after x) (wrapUpThreshold n)),
                R_wrap x j ω := by
            intro hle; exact h3 (by simp only [BadWrp, hgt, ↓reduceIte]; exact hle)
          exact (lt_of_not_ge h3').le
        · simp
      have hT0_nn : 0 ≤ (1 + δ_eul) * (2 * T₀_eul) := by
        have hSα_nn : 0 ≤ Sα := Finset.sum_nonneg fun i _ => (hα_pos x hΔ3 i).le
        have hSrat_nn : 0 ≤ Sratio := mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun i _ => div_nonneg (hα_pos x hΔ3 i).le (hβ_pos x hΔ3 i).le)
        have hT0_ge : 0 ≤ T₀_eul := eulerT0_nonneg (hTdet_nn x hΔ3) hSα_nn hSrat_nn
        exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) hT0_ge)
      have hwrap_nn : 0 ≤ W_rhs := by
        dsimp only [W_rhs]
        split_ifs
        · exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) (extendToT0_nonneg ..))
        · exact le_rfl
      set P2_rhs : ℝ := ((constP2 * (m * Nat.log 2 (max n 2) + 1) : ℕ) : ℝ) + 2
      have hp2_nn : 0 ≤ P2_rhs := by dsimp only [P2_rhs]; positivity
      have hsum_le : ENNReal.ofReal (Tdet_eul x hΔ3) + ∑ i, X_eul x hΔ3 i ω +
          (if wrapUpThreshold n < lam_after x then
            ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ (lam_after x)
              (wrapUpThreshold n)) +
            ∑ j ∈ Finset.range (extendToMaxIters D_dec (lam_after x) (wrapUpThreshold n)),
              R_wrap x j ω
           else 0) + ENNReal.ofReal P2_rhs ≤
          ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul)) + ENNReal.ofReal W_rhs +
            ENNReal.ofReal P2_rhs :=
        add_le_add (add_le_add hlt_eul hle_wrap) le_rfl
      have hcomb : ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul)) + ENNReal.ofReal W_rhs +
          ENNReal.ofReal P2_rhs =
          ENNReal.ofReal ((1 + δ_eul) * (2 * T₀_eul) + W_rhs + P2_rhs) := by
        rw [← ENNReal.ofReal_add hT0_nn hwrap_nn,
          ← ENNReal.ofReal_add (add_nonneg hT0_nn hwrap_nn) hp2_nn]
      have hbud : (1 + δ_eul) * (2 * T₀_eul) + W_rhs + P2_rhs ≤
          (K_alg : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
        dsimp only [P2_rhs]
        linarith [hbudget]
      exact hsum_le.trans (hcomb ▸ ENNReal.ofReal_le_ofReal hbud)
    exact compose_three_stages_seq_absorb
      (Bad₁ := BadDict d x) (Bad₂ := BadEul) (Bad₃ := BadWrp)
      (hsub := hsub)
      (h₁ := toENN (hdict d x))
      (h₂ := toENN ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans hBadEul))
      (h₃ := toENN ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans hBadWrp))

end Theorem1_1Program

end Vizing
