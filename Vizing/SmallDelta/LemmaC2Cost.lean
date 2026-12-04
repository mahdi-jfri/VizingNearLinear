module

public import Vizing.SmallDelta.LemmaC2
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `ℝ≥0∞`-cost forms of Lemma C.2 (Stage 2 of Corollary C.1)

This file lifts the Stage 2 high-probability bounds of `Vizing/SmallDelta/LemmaC2.lean` to
`ℝ≥0∞`-valued random iteration costs `R : ℕ → Ω → ℝ≥0∞` (the shape produced by `costOf` on WordRAM
programs, where `R j ω = ⊤` on a non-terminating iteration `j`):

* `lemma_C_2_whp_ennreal_cost_on_gen`: conditioned on an `ℱ 0`-measurable Stage 1 good event `G₁`,
  derives `μ (G₁ ∩ {ω | R j ω = ⊤}) = 0` automatically from `hR_tail` and `hR_zero` (via
  `le_zero_of_le_mul_exp_neg` in `Vizing/SmallDelta/Compose.lean`), and proves
  `μ (G₁ ∩ Bad₂) ≤ ((max n 2) ^ (d + 2))⁻¹` directly in the shape required by
  `compose_three_stages_whp`.
* `lemma_C_2_whp_ennreal_cost_gen`, `lemma_C_2_whp_ennreal_cost`, and
  `lemma_C_2_multi_whp_ennreal_cost`: unconditional `1 - (max n 2)^{-(d + 2)} ≤ μ {ω | ...}`
  specializations for general `c ≥ 1`, simple graphs (`cufDenom = 18`), and multigraphs.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. These theorems require `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices".
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

private lemma extendToDetBound_nonneg {D_dec constCuf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (hlam0 : 1 ≤ lam0) (hlam : lam0 ≤ lam) :
    0 ≤ extendToDetBound D_dec constCuf m Δ lam lam0 := by
  unfold extendToDetBound
  have hlog_nn : 0 ≤ Real.log ((lam : ℝ) / (lam0 : ℝ)) := by
    refine Real.log_nonneg ?_
    rw [one_le_div (Nat.cast_pos.mpr (by omega))]
    exact_mod_cast hlam
  have hinv_pos : 0 < 1 / (1 - extendDecay D_dec) := by
    unfold extendDecay
    have hD_pos : (0 : ℝ) < (D_dec : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : ((D_dec - 1 : ℕ) : ℝ) / (D_dec : ℝ) < 1 :=
      (div_lt_one hD_pos).mpr (by exact_mod_cast (by omega : D_dec - 1 < D_dec))
    have hsub_pos : 0 < 1 - ((D_dec - 1 : ℕ) : ℝ) / (D_dec : ℝ) := by linarith
    positivity
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- **Lemma C.2 high-probability bound for `ℝ≥0∞`-valued program costs on a Stage 1 good event `G₁`**
(general `c ≥ 1` and `cufDenom ≥ 1`, covering both simple graphs and multigraphs).

Taking `R : ℕ → Ω → ℝ≥0∞` (where `R j ω = ⊤` on a non-terminating iteration `j`), the tail bound
`hR_tail` together with `hR_zero` automatically implies `μ (G₁ ∩ {ω | R j ω = ⊤}) = 0` for every
iteration `j`, so the resulting `ℝ≥0∞` cost bound excludes all non-terminating runs on `G₁` and
matches the `μ (G₁ ∩ Bad₂) ≤ ((max n 2) ^ (d + 2))⁻¹` interface of `compose_three_stages_whp`.

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_ennreal_cost_on_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {G₁ : Set Ω} (hG₁ : MeasurableSet[ℱ 0] G₁)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω ∈ G₁, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω ∈ G₁, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ), ∀ ω ∈ G₁,
      smallDeltaLam0 c n m Δ < lamSeq j ω →
        (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ ω ∈ G₁, lamSeq j ω ≤ smallDeltaLam0 c n m Δ → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam (smallDeltaLam0 c n m Δ),
      ∀ L_lo : ℝ, 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A → A ⊆ G₁ →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ)))) :
    let lam0 := smallDeltaLam0 c n m Δ
    μ (G₁ ∩ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ) ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  set lam0 := smallDeltaLam0 c n m Δ
  set J := extendToMaxIters D_dec lam lam0
  have hm : 1 ≤ m := le_trans hΔ hΔm
  have h0 : 1 ≤ lam0 := one_le_smallDeltaLam0 c n m Δ
  have harith := lemma_C_2_whp_arith_gen (cufDenom := cufDenom) (D_dec := D_dec)
    (constCuf := constCuf) (constUf := constUf) (d := d) hc hD hn hnm hΔ hΔm hlam_hi hlam_gt
  set δ : ℝ := 400 * ((d + 2 : ℕ) : ℝ)
  set T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
  let lamSeq' : ℕ → Ω → ℕ := fun j ω =>
    open Classical in if ω ∈ G₁ then lamSeq j ω else 0
  let R_real : ℕ → Ω → ℝ := fun j ω =>
    open Classical in if ω ∈ G₁ then (R j ω).toReal else 0
  have hG₁_j : ∀ j, MeasurableSet[ℱ j] G₁ := fun j => ℱ.mono (Nat.zero_le j) G₁ hG₁
  have hlam'_meas : ∀ j < J, Measurable[ℱ j] (lamSeq' j) := fun j hj => by
    classical
    exact Measurable.ite (hG₁_j j) (hlam_meas j hj) measurable_const
  have hlam'_0 : ∀ ω, lamSeq' 0 ω ≤ lam := fun ω => by
    classical
    dsimp only [lamSeq']
    split_ifs with h
    · exact hlam_0 ω h
    · exact Nat.zero_le _
  have hlam'_mono : ∀ j < J, ∀ ω, lamSeq' (j + 1) ω ≤ lamSeq' j ω := fun j hj ω => by
    classical
    dsimp only [lamSeq']
    split_ifs with h
    · exact hlam_mono j hj ω h
    · exact le_rfl
  have hlam'_decay : ∀ j < J, ∀ ω, lam0 < lamSeq' j ω →
      (lamSeq' (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq' j ω : ℝ) := fun j hj ω hlt => by
    classical
    dsimp only [lamSeq'] at hlt ⊢
    split_ifs at hlt ⊢ with h
    · exact hlam_decay j hj ω h hlt
    · omega
  have hR'_zero : ∀ j < J, ∀ ω, lamSeq' j ω ≤ lam0 → R_real j ω = 0 := fun j hj ω hle => by
    classical
    dsimp only [lamSeq', R_real] at hle ⊢
    split_ifs at hle ⊢ with h
    · rw [hR_zero j hj ω h hle]; simp
    · rfl
  have hR'_tail : ∀ j < J, ∀ L_lo : ℝ, 0 ≤ L_lo → ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq' j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R_real j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))) := by
    intro j hj L_lo hL_lo δ' hδ' A hA hAL
    have hthresh_pos : 0 < (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) := by positivity
    have hA1_meas : MeasurableSet[ℱ j] (A ∩ G₁) := hA.inter (hG₁_j j)
    have hA1_L : ∀ ω ∈ A ∩ G₁, L_lo ≤ (lamSeq j ω : ℝ) := by
      intro ω ⟨hωA, hωG⟩
      have := hAL ω hωA
      classical
      simpa [lamSeq', hωG] using this
    have hsub_ev : A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R_real j ω} ⊆
        (A ∩ G₁) ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω} := by
      intro ω ⟨hωA, hωR⟩
      classical
      dsimp only [R_real, Set.mem_ofPred_eq] at hωR
      split_ifs at hωR with hωG
      · refine ⟨⟨hωA, hωG⟩, ?_⟩
        have hne : R j ω ≠ ⊤ := by
          intro htop
          rw [htop, ENNReal.toReal_top] at hωR
          linarith
        calc ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))))
            ≤ ENNReal.ofReal (R j ω).toReal := ENNReal.ofReal_le_ofReal hωR
          _ = R j ω := ENNReal.ofReal_toReal hne
      · linarith
    have hstep := hR_tail j hj L_lo hL_lo δ' hδ' (A ∩ G₁) hA1_meas Set.inter_subset_right hA1_L
    have hmonoA : μ.real (A ∩ G₁) ≤ μ.real A :=
      measureReal_mono Set.inter_subset_left (measure_ne_top μ _)
    calc μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R_real j ω})
        ≤ μ.real ((A ∩ G₁) ∩
            {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) :=
          measureReal_mono hsub_ev (measure_ne_top μ _)
      _ ≤ μ.real (A ∩ G₁) * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))) := hstep
      _ ≤ μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hmonoA (Real.exp_pos _).le
  have htail := lemma_10_2_tail_gen ℱ (constCuf := constCuf) (Δ := Δ) hcd hD hcu hm h0 hlam_gt
    hlam'_meas hlam'_0 hlam'_mono hlam'_decay hR'_zero hR'_tail harith.1
  have hbad_real : μ.real {ω | (1 + δ) * (2 * T₀) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range J, R_real j ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    htail.trans harith.2.1
  have htop_zero : ∀ j < J, μ (G₁ ∩ {ω | R j ω = ⊤}) = 0 := by
    intro j hj
    let A_pos : Set Ω := G₁ ∩ {ω | lam0 < lamSeq j ω}
    have hA_meas : MeasurableSet[ℱ j] A_pos :=
      (hG₁_j j).inter (measurableSet_lt measurable_const (hlam_meas j hj))
    have hsub_top : ∀ δ' > 0, G₁ ∩ {ω | R j ω = ⊤} ⊆
        A_pos ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω} := by
      intro δ' _ ω ⟨hωG, hωtop⟩
      simp only [Set.mem_ofPred_eq] at hωtop
      have hgt : lam0 < lamSeq j ω := by
        by_contra hle
        push Not at hle
        have hz := hR_zero j hj ω hωG hle
        rw [hz] at hωtop
        exact ENNReal.zero_ne_top hωtop
      exact ⟨⟨hωG, hgt⟩, by simp only [Set.mem_ofPred_eq, hωtop, le_top]⟩
    have ha_pos : 0 < (lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ) := by positivity
    have hle0 : μ.real (G₁ ∩ {ω | R j ω = ⊤}) ≤ 0 := by
      refine le_zero_of_le_mul_exp_neg (C := μ.real A_pos) measureReal_nonneg ha_pos fun δ' hδ' => ?_
      have h1 := hR_tail j hj (lam0 : ℝ) (Nat.cast_nonneg _) δ' hδ' A_pos hA_meas
        Set.inter_subset_left (fun ω hω => by exact_mod_cast hω.2.le)
      have h2 := measureReal_mono (hsub_top δ' hδ') (measure_ne_top μ _)
      have hrew : δ' * ((lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ)) =
          δ' * (lam0 : ℝ) / ((100 * cufDenom : ℕ) : ℝ) := by ring
      rw [hrew]
      exact h2.trans h1
    have heq0 : μ.real (G₁ ∩ {ω | R j ω = ⊤}) = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq0
    exact heq0.resolve_right (measure_ne_top μ _)
  have hunion_zero : μ (⋃ j ∈ Finset.range J, (G₁ ∩ {ω | R j ω = ⊤})) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (⋃ j ∈ Finset.range J, (G₁ ∩ {ω | R j ω = ⊤}))
        ≤ ∑ j ∈ Finset.range J, μ (G₁ ∩ {ω | R j ω = ⊤}) := measure_biUnion_finset_le _ _
      _ = ∑ _j ∈ Finset.range J, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun j hj => htop_zero j (Finset.mem_range.mp hj)
      _ = 0 := by simp
  set BadReal : Set Ω := {ω | (1 + δ) * (2 * T₀) ≤
      extendToDetBound D_dec constCuf m Δ lam lam0 + ∑ j ∈ Finset.range J, R_real j ω}
  have hsub_all : G₁ ∩ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
        ∑ j ∈ Finset.range J, R j ω ≤
      ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
        (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ ⊆
      (⋃ j ∈ Finset.range J, (G₁ ∩ {ω | R j ω = ⊤})) ∪ BadReal := by
    intro ω ⟨hωG, hωBad⟩
    by_cases hfin : ∀ j ∈ Finset.range J, R j ω ≠ ⊤
    · right
      by_contra hnot
      apply hωBad
      simp only [BadReal, Set.mem_ofPred_eq, not_le] at hnot
      have hreal_le : extendToDetBound D_dec constCuf m Δ lam lam0 +
            ∑ j ∈ Finset.range J, (R j ω).toReal ≤
          ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
            (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) := by
        have hsum_eq : ∑ j ∈ Finset.range J, R_real j ω =
            ∑ j ∈ Finset.range J, (R j ω).toReal := by
          refine Finset.sum_congr rfl fun j _ => ?_
          classical
          simp [R_real, hωG]
        rw [hsum_eq] at hnot
        have hle := le_trans hnot.le harith.2.2.2
        simpa [Nat.cast_mul] using hle
      have hdet_nn : 0 ≤ extendToDetBound D_dec constCuf m Δ lam lam0 :=
        extendToDetBound_nonneg hD h0 hlam_gt.le
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.range J, (R j ω).toReal :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hsum_ofReal : ENNReal.ofReal (∑ j ∈ Finset.range J, (R j ω).toReal) =
          ∑ j ∈ Finset.range J, R j ω := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun j hj => ENNReal.ofReal_toReal (hfin j hj)
      have hof := ENNReal.ofReal_le_ofReal hreal_le
      rw [ENNReal.ofReal_add hdet_nn hsum_nn, hsum_ofReal, ENNReal.ofReal_natCast] at hof
      exact hof
    · left
      push Not at hfin
      obtain ⟨j, hj, htop⟩ := hfin
      exact Set.mem_biUnion hj ⟨hωG, htop⟩
  have hbad_enn : μ BadReal ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ BadReal)]
    have hcast : ENNReal.ofReal ((((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
        (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      have hpos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ (d + 2) :=
        pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    rw [← hcast]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hbad_real)
  calc μ (G₁ ∩ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range J, R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ)
      ≤ μ ((⋃ j ∈ Finset.range J, (G₁ ∩ {ω | R j ω = ⊤})) ∪ BadReal) := measure_mono hsub_all
    _ ≤ μ (⋃ j ∈ Finset.range J, (G₁ ∩ {ω | R j ω = ⊤})) + μ BadReal := measure_union_le _ _
    _ = μ BadReal := by rw [hunion_zero, zero_add]
    _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := hbad_enn

/-- **Unconditional `ℝ≥0∞`-cost form of Lemma C.2** (`G₁ = Set.univ`, general `c ≥ 1`, `cufDenom ≥ 1`).

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_ennreal_cost_gen
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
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
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ)))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)} := by
  have h := lemma_C_2_whp_ennreal_cost_on_gen (constCuf := constCuf) (d := d) ℱ hc hcd hD hcu
    hn hnm hΔ hΔm hlam_hi hlam_gt (G₁ := Set.univ) MeasurableSet.univ hlam_meas
    (fun ω _ => hlam_0 ω) (fun j hj ω _ => hlam_mono j hj ω)
    (fun j hj ω _ => hlam_decay j hj ω) (fun j hj ω _ => hR_zero j hj ω)
    (fun j hj L hL δ' hδ' A hA _ => hR_tail j hj L hL δ' hδ' A hA)
  dsimp only at h ⊢
  rw [Set.univ_inter] at h
  exact prob_ge_one_sub_of_compl_le h

/-- **Simple-graph (`cufDenom = 18`) `ℝ≥0∞`-cost form of Lemma C.2.**

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_whp_ennreal_cost
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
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
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2Const c D_dec constCuf constUf * (d + 2) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)} :=
  lemma_C_2_whp_ennreal_cost_gen (cufDenom := 18) ℱ hc (by omega) hD hcu hn hnm hΔ hΔm hlam_hi
    hlam_gt hlam_meas hlam_0 hlam_mono hlam_decay hR_zero (by simpa using hR_tail)

/-- **Multigraph `ℝ≥0∞`-cost form of Lemma C.2.**

Departure from the paper: `small-delta.tex:41` claims `exp (-Θ(m log n / n)) = 1 / poly(n)` without
excluding isolated vertices, which fails when `m = o(n)`. This theorem requires `n ≤ 2 m` (no
isolated vertices). See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_2_multi_whp_ennreal_cost
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {c cufDenom D_dec constCuf constUf n m Δ lam d : ℕ}
    (hc : 1 ≤ c) (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : smallDeltaLam0 c n m Δ < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ≥0∞}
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
      μ.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ)))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ)))) :
    let lam0 := smallDeltaLam0 c n m Δ
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | ENNReal.ofReal (extendToDetBound D_dec constCuf m Δ lam lam0) +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω ≤
        ((lemmaC2ConstGen c cufDenom D_dec constCuf constUf * (d + 2) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)} :=
  lemma_C_2_whp_ennreal_cost_gen ℱ hc hcd hD hcu hn hnm hΔ hΔm hlam_hi hlam_gt
    hlam_meas hlam_0 hlam_mono hlam_decay hR_zero hR_tail

end Vizing
