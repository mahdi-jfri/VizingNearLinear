module

public import Vizing.SmallDelta.LemmaC4Case2
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Stage 2 edge count `λ₂(ω) ≤ λ₀` and `ℝ≥0∞`-cost forms of Lemma C.4, Case 2

This file provides front-padded concentration wrappers for **Lemma C.4, Case 2**
(`small-delta.tex:56-101`, `small-delta.tex:109-123`) of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3),
accepting a random post-Stage-2 uncolored edge count `lam₂(ω) ≤ smallDeltaLam0 c n m Δ` on a
Stage 1+2 good event `G₀`, arbitrary exponent `c ≥ 1`, arbitrary cutoff `cutoff : ℕ → ℕ`, and
`ℝ≥0∞`-valued step costs `T_step : ℕ → Ω → ℝ≥0∞` (which may take value `⊤` on a null set):

* `lemma_C_4_case2_rand_lam_geom_whp_ennreal`: geometric-tail form taking a natural step-indexed
  filtration `ℋ`, `ℋ 0`-measurable `G₀` and `lam₂`, and building the front-padded filtration of
  length `L = smallDeltaLam0 c n m Δ` internally.
* `lemma_C_4_case2_rand_lam_whp_ennreal`: attempt-failure `(𝒢_step, F_step, ℓ_step)` form with
  random `lam₂` and `ℝ≥0∞`-valued step costs `T_step`.
* `lemma_C_4_case2_rand_lam_ennreal_cost`: direct `ℝ≥0∞`-valued step-cost `T_step` form (deriving
  a.s. finiteness from the per-step geometric tail without needing explicit `(𝒢, F)`).
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Front-padding filtration for a random Stage 2 edge count `lam₂(ω) ≤ λ₀` -/

@[instance_reducible]
private def frontPadMS {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℋ : Filtration ℕ m₀) (L : ℕ) (G₀ : Set Ω) (hG₀ : MeasurableSet[ℋ 0] G₀)
    (lam₂ : Ω → ℕ) (hlam₂_meas : Measurable[ℋ 0] lam₂) (j : ℕ) : MeasurableSpace Ω where
  MeasurableSet' A :=
    MeasurableSet[ℋ 0] (A ∩ G₀ᶜ) ∧
    ∀ k ≤ L, MeasurableSet[ℋ (j - (L - k))] (A ∩ (G₀ ∩ {ω | lam₂ ω = k}))
  measurableSet_empty := ⟨by simp, fun _ _ => by simp⟩
  measurableSet_compl A hA := by
    refine ⟨?_, fun k hk => ?_⟩
    · have heq : Aᶜ ∩ G₀ᶜ = G₀ᶜ \ (A ∩ G₀ᶜ) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
      rw [heq]; exact hG₀.compl.diff hA.1
    · have hPk : MeasurableSet[ℋ (j - (L - k))] (G₀ ∩ {ω | lam₂ ω = k}) :=
        ℋ.mono (Nat.zero_le _) _ (hG₀.inter (hlam₂_meas (MeasurableSet.singleton k)))
      have heq : Aᶜ ∩ (G₀ ∩ {ω | lam₂ ω = k}) =
          (G₀ ∩ {ω | lam₂ ω = k}) \ (A ∩ (G₀ ∩ {ω | lam₂ ω = k})) := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_sdiff]; tauto
      rw [heq]; exact hPk.diff (hA.2 k hk)
  measurableSet_iUnion f hf := by
    refine ⟨?_, fun k hk => ?_⟩
    · rw [Set.iUnion_inter]
      exact MeasurableSet.iUnion fun i => (hf i).1
    · rw [Set.iUnion_inter]
      exact MeasurableSet.iUnion fun i => (hf i).2 k hk

private def frontPadFiltration {Ω : Type*} {m₀ : MeasurableSpace Ω}
    (ℋ : Filtration ℕ m₀) (L : ℕ) (G₀ : Set Ω) (hG₀ : MeasurableSet[ℋ 0] G₀)
    (lam₂ : Ω → ℕ) (hlam₂_meas : Measurable[ℋ 0] lam₂)
    (hlam₂_le : ∀ ω ∈ G₀, lam₂ ω ≤ L) : Filtration ℕ m₀ where
  seq j := frontPadMS ℋ L G₀ hG₀ lam₂ hlam₂_meas j
  mono' i j hij A hA :=
    ⟨hA.1, fun k hk => ℋ.mono (Nat.sub_le_sub_right hij (L - k)) _ (hA.2 k hk)⟩
  le' j A hA := by
    have hdecomp : A = (A ∩ G₀ᶜ) ∪
        ⋃ k ∈ Finset.range (L + 1), (A ∩ (G₀ ∩ {ω | lam₂ ω = k})) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq]
      constructor
      · intro hωA
        by_cases hG : ω ∈ G₀
        · right; exact ⟨lam₂ ω, hlam₂_le ω hG, hωA, hG, rfl⟩
        · left; exact ⟨hωA, hG⟩
      · rintro (⟨hωA, _⟩ | ⟨_, _, hωA, _, _⟩) <;> exact hωA
    rw [hdecomp]
    refine (ℋ.le 0 _ hA.1).union ?_
    refine Finset.measurableSet_biUnion (Finset.range (L + 1)) fun k hk => ?_
    exact ℋ.le (j - (L - k)) _ (hA.2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))

private lemma frontPad_sum_eq {L k : ℕ} (hk : k ≤ L) (g : ℕ → ℕ → ℕ) :
    ∑ j : Fin L, (if L - k ≤ j.val then g (j.val - (L - k)) (L - j.val) else 0) =
      ∑ s : Fin k, g s.val (k - s.val) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, Nat.sub_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hlt : ¬ L ≤ j.val := by omega
    simp [hlt]
  · rw [← Finset.sum_filter]
    symm
    refine Finset.sum_nbij' (fun s : Fin k => (⟨(L - k) + s.val, by omega⟩ : Fin L))
      (fun j : Fin L => if h : L - k ≤ j.val then ⟨j.val - (L - k), by omega⟩ else ⟨0, hk_pos⟩)
      (fun s _ => by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
      (fun j _ => Finset.mem_univ _)
      (fun s _ => by
        have hle : L - k ≤ (L - k) + s.val := by omega
        simp only [hle, ↓reduceDIte]
        ext; dsimp only; omega)
      (fun j hj => by
        have hle : L - k ≤ j.val := (Finset.mem_filter.mp hj).2
        simp only [hle, ↓reduceDIte]
        ext; dsimp only; omega)
      (fun s _ => by
        dsimp only
        have h1 : (L - k) + s.val - (L - k) = s.val := by omega
        have h2 : L - ((L - k) + s.val) = k - s.val := by omega
        rw [h1, h2])

private lemma measurable_nat_ceil {Ω : Type*} {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hf : Measurable[m] f) : Measurable[m] (fun ω => Nat.ceil (f ω)) := by
  intro S _
  have hS : (fun ω => Nat.ceil (f ω)) ⁻¹' S = ⋃ k ∈ S, (fun ω => Nat.ceil (f ω)) ⁻¹' {k} := by
    ext ω; simp
  rw [hS]
  refine MeasurableSet.biUnion (Set.to_countable S) fun k _ => ?_
  cases k with
  | zero =>
    have hEq : (fun ω => Nat.ceil (f ω)) ⁻¹' {0} = {ω | f ω ≤ 0} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Nat.ceil_eq_zero]
    rw [hEq]
    exact measurableSet_le hf measurable_const
  | succ k =>
    have hEq : (fun ω => Nat.ceil (f ω)) ⁻¹' {k + 1} =
        {ω | (k : ℝ) < f ω} ∩ {ω | f ω ≤ ((k + 1 : ℕ) : ℝ)} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · intro h
        have h1 : k < Nat.ceil (f ω) := by omega
        have h2 : Nat.ceil (f ω) ≤ k + 1 := by omega
        exact ⟨Nat.lt_ceil.mp h1, (Nat.ceil_le).mp h2⟩
      · rintro ⟨h1, h2⟩
        have hgt : k < Nat.ceil (f ω) := Nat.lt_ceil.mpr h1
        have hle : Nat.ceil (f ω) ≤ k + 1 := Nat.ceil_le.mpr h2
        omega
    rw [hEq]
    exact (measurableSet_lt measurable_const hf).inter (measurableSet_le hf measurable_const)

/-- **Lemma C.4, Case 2 with a random Stage 2 edge count `lam₂(ω) ≤ λ₀` (geometric-tail form,
arbitrary `c ≥ 1` and cutoff `cutoff : ℕ → ℕ`).**

Takes the program's natural step-indexed filtration `ℋ`, an `ℋ 0`-measurable good event `G₀` from
Stages 1–2, an `ℋ 0`-measurable count `lam₂ : Ω → ℕ` with `lam₂ ω ≤ smallDeltaLam0 c n m Δ` on
`G₀`, and per-step attempt counts `ℓ_step s` adapted to `ℋ (s + 1)` with geometric tail
`≤ (1/2)^(k-1)` given `ℋ s` on `G₀ ∩ {ω | s < lam₂ ω}`. Internally constructs the front-padded
filtration of length `L = smallDeltaLam0 c n m Δ` so that step `s` sits at index `(L - lam₂ ω) + s`
with exact weight `cutoff (lam₂ ω - s)`. -/
theorem lemma_C_4_case2_rand_lam_geom_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m₀)
    {c C_cut n m Δ d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {cutoff : ℕ → ℕ}
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    {G₀ : Set Ω} (hG₀ : MeasurableSet[ℋ 0] G₀)
    {lam₂ : Ω → ℕ} (hlam₂_meas : Measurable[ℋ 0] lam₂)
    (hlam₂_le : ∀ ω ∈ G₀, lam₂ ω ≤ smallDeltaLam0 c n m Δ)
    {ℓ_step : ℕ → Ω → ℕ}
    (hℓ_meas : ∀ s < smallDeltaLam0 c n m Δ, Measurable[ℋ (s + 1)] (ℓ_step s))
    (hℓ_geom : ∀ s < smallDeltaLam0 c n m Δ, ∀ k ≥ 1, ∀ B, MeasurableSet[ℋ s] B →
      B ⊆ G₀ ∩ {ω | s < lam₂ ω} →
      μ.real (B ∩ {ω | k ≤ ℓ_step s ω}) ≤ μ.real B * (1 / 2 : ℝ) ^ (k - 1)) :
    μ (G₀ ∩ {ω | ((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ) + 1 ≤
        ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ) ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  set L := smallDeltaLam0 c n m Δ
  let ℱ' : Filtration ℕ m₀ := frontPadFiltration ℋ L G₀ hG₀ lam₂ hlam₂_meas hlam₂_le
  let ℓ_pad : Fin L → Ω → ℕ := fun j ω =>
    open Classical in if ω ∈ G₀ ∧ L - lam₂ ω ≤ j.val then ℓ_step (j.val - (L - lam₂ ω)) ω else 0
  have hℓ_pad_meas : ∀ j : Fin L, Measurable[ℱ' (j.val + 1)] (ℓ_pad j) := by
    intro j S _
    have hS : ℓ_pad j ⁻¹' S = ⋃ t ∈ S, ℓ_pad j ⁻¹' {t} := by ext ω; simp
    rw [hS]
    refine @MeasurableSet.biUnion Ω ℕ (ℱ' (j.val + 1)) _ _ (Set.to_countable S) fun t _ => ?_
    refine ⟨?_, fun k hk => ?_⟩
    · have hEq : ℓ_pad j ⁻¹' {t} ∩ G₀ᶜ = if t = 0 then G₀ᶜ else ∅ := by
        ext ω
        classical
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
          ℓ_pad]
        split_ifs with h1 h2 h2
        · simp [h1.1]
        · simp [h1.1]
        · simp [h2]
        · simp [eq_comm, h2]
      rw [hEq]
      split_ifs
      · exact hG₀.compl
      · exact @MeasurableSet.empty Ω (ℋ 0)
    · have hPk : MeasurableSet[ℋ (j.val + 1 - (L - k))] (G₀ ∩ {ω | lam₂ ω = k}) :=
        ℋ.mono (Nat.zero_le _) _ (hG₀.inter (hlam₂_meas (MeasurableSet.singleton k)))
      by_cases hjk : L - k ≤ j.val
      · have hs_lt : j.val - (L - k) < L := by omega
        have hs_succ : j.val + 1 - (L - k) = (j.val - (L - k)) + 1 := by omega
        have hEq : ℓ_pad j ⁻¹' {t} ∩ (G₀ ∩ {ω | lam₂ ω = k}) =
            ℓ_step (j.val - (L - k)) ⁻¹' {t} ∩ (G₀ ∩ {ω | lam₂ ω = k}) := by
          ext ω
          classical
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, ℓ_pad]
          constructor
          · rintro ⟨ht, hG, hlam⟩
            rw [hlam] at ht
            simp only [hG, hjk, and_self, ↓reduceIte] at ht
            exact ⟨ht, hG, hlam⟩
          · rintro ⟨ht, hG, hlam⟩
            refine ⟨?_, hG, hlam⟩
            rw [hlam]
            simp only [hG, hjk, and_self, ↓reduceIte]
            exact ht
        rw [hEq, hs_succ]
        refine (hℓ_meas (j.val - (L - k)) hs_lt (MeasurableSet.singleton t)).inter ?_
        rw [← hs_succ]
        exact hPk
      · have hEq : ℓ_pad j ⁻¹' {t} ∩ (G₀ ∩ {ω | lam₂ ω = k}) =
            if t = 0 then G₀ ∩ {ω | lam₂ ω = k} else ∅ := by
          ext ω
          classical
          simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
            Set.mem_ofPred_eq, ℓ_pad]
          constructor
          · rintro ⟨ht, hG, hlam⟩
            rw [hlam] at ht
            have hcond : ¬ (ω ∈ G₀ ∧ L - k ≤ j.val) := fun h => hjk h.2
            rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at ht
            simp only [ht.symm, ↓reduceIte]
            exact ⟨hG, hlam⟩
          · intro h
            split_ifs at h with ht0
            · rcases h with ⟨hG, hlam⟩
              refine ⟨?_, hG, hlam⟩
              rw [hlam]
              have hcond : ¬ (ω ∈ G₀ ∧ L - k ≤ j.val) := fun h' => hjk h'.2
              rw [ite_eq_right_iff.mpr (fun h' => absurd h' hcond), ht0]
            · exact False.elim h
        rw [hEq]
        split_ifs
        · exact hPk
        · exact @MeasurableSet.empty Ω (ℋ (j.val + 1 - (L - k)))
  have hℓ_pad_geom : ∀ j : Fin L, ∀ t ≥ 1, ∀ A, MeasurableSet[ℱ' j.val] A →
      μ.real (A ∩ {ω | t ≤ ℓ_pad j ω}) ≤ μ.real A * (1 / 2 : ℝ) ^ (t - 1) := by
    intro j t ht A hA
    let P : ℕ → Set Ω := fun k => G₀ ∩ {ω | lam₂ ω = k}
    have hP_meas : ∀ k ≤ L, MeasurableSet[m₀] (A ∩ P k) := fun k hk =>
      ℋ.le (j.val - (L - k)) _ (hA.2 k hk)
    have hP_disj : Set.PairwiseDisjoint (Finset.range (L + 1) : Set ℕ) (fun k => A ∩ P k) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Set.disjoint_left]
      intro ω h1 h2
      have e1 : lam₂ ω = k₁ := h1.2.2
      have e2 : lam₂ ω = k₂ := h2.2.2
      exact hne (e1.symm.trans e2)
    have hA_decomp : A = (A ∩ G₀ᶜ) ∪ ⋃ k ∈ Finset.range (L + 1), (A ∩ P k) := by
      ext ω
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
        Finset.mem_range, Nat.lt_succ_iff, Set.mem_ofPred_eq, P]
      constructor
      · intro hωA
        by_cases hG : ω ∈ G₀
        · right; exact ⟨lam₂ ω, hlam₂_le ω hG, hωA, hG, rfl⟩
        · left; exact ⟨hωA, hG⟩
      · rintro (⟨hωA, _⟩ | ⟨_, _, hωA, _, _⟩) <;> exact hωA
    have hdisj_out : Disjoint (A ∩ G₀ᶜ) (⋃ k ∈ Finset.range (L + 1), (A ∩ P k)) := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      simp only [Set.mem_iUnion] at h2
      rcases h2 with ⟨_, _, _, hG, _⟩
      exact h1.2 hG
    have hA_union_meas : MeasurableSet[m₀] (⋃ k ∈ Finset.range (L + 1), (A ∩ P k)) :=
      Finset.measurableSet_biUnion (Finset.range (L + 1))
        fun k hk => hP_meas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hA_real : μ.real A = μ.real (A ∩ G₀ᶜ) + ∑ k ∈ Finset.range (L + 1), μ.real (A ∩ P k) := by
      conv_lhs => rw [hA_decomp]
      rw [measureReal_union hdisj_out hA_union_meas (measure_ne_top μ _) (measure_ne_top μ _),
        measureReal_biUnion_finset hP_disj
          (fun k hk => hP_meas k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))]
    have hsub_ev : A ∩ {ω | t ≤ ℓ_pad j ω} ⊆
        ⋃ k ∈ Finset.range (L + 1), ((A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω}) := by
      intro ω ⟨hωA, hωt⟩
      classical
      simp only [Set.mem_ofPred_eq, ℓ_pad] at hωt
      split_ifs at hωt with hcond
      · refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hlam₂_le ω hcond.1))) ?_
        refine ⟨⟨hωA, hcond.1, rfl⟩, ?_⟩
        simp only [Set.mem_ofPred_eq, ℓ_pad, hcond]
        exact hωt
      · omega
    have hpiece_le : ∀ k ∈ Finset.range (L + 1),
        μ.real ((A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω}) ≤ μ.real (A ∩ P k) * (1 / 2 : ℝ) ^ (t - 1) := by
      intro k hk
      have hkL : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hjk : L - k ≤ j.val
      · have hs_lt : j.val - (L - k) < L := by omega
        have hAk_meas : MeasurableSet[ℋ (j.val - (L - k))] (A ∩ P k) := hA.2 k hkL
        have hAk_sub : A ∩ P k ⊆ G₀ ∩ {ω | j.val - (L - k) < lam₂ ω} := by
          intro ω ⟨_, hG, hlam⟩
          refine ⟨hG, ?_⟩
          simp only [Set.mem_ofPred_eq]
          rw [hlam]; omega
        have hEq_ev : (A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω} =
            (A ∩ P k) ∩ {ω | t ≤ ℓ_step (j.val - (L - k)) ω} := by
          ext ω
          classical
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ℓ_pad, P]
          constructor
          · rintro ⟨⟨hωA, hG, hlam⟩, ht'⟩
            rw [hlam] at ht'
            simp only [hG, hjk, and_self, ↓reduceIte] at ht'
            exact ⟨⟨hωA, hG, hlam⟩, ht'⟩
          · rintro ⟨⟨hωA, hG, hlam⟩, ht'⟩
            refine ⟨⟨hωA, hG, hlam⟩, ?_⟩
            rw [hlam]
            simp only [hG, hjk, and_self, ↓reduceIte]
            exact ht'
        rw [hEq_ev]
        exact hℓ_geom (j.val - (L - k)) hs_lt t ht (A ∩ P k) hAk_meas hAk_sub
      · have hemp : (A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω} = ∅ := by
          ext ω
          classical
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, ℓ_pad, P]
          rintro ⟨_, hG, hlam⟩ ht'
          rw [hlam] at ht'
          have hcond : ¬ (ω ∈ G₀ ∧ L - k ≤ j.val) := fun h => hjk h.2
          rw [ite_eq_right_iff.mpr (fun h => absurd h hcond)] at ht'
          omega
        rw [hemp, measureReal_empty]
        positivity
    calc μ.real (A ∩ {ω | t ≤ ℓ_pad j ω})
        ≤ μ.real (⋃ k ∈ Finset.range (L + 1), ((A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω})) :=
          measureReal_mono hsub_ev (measure_ne_top μ _)
      _ ≤ ∑ k ∈ Finset.range (L + 1), μ.real ((A ∩ P k) ∩ {ω | t ≤ ℓ_pad j ω}) :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ k ∈ Finset.range (L + 1), μ.real (A ∩ P k) * (1 / 2 : ℝ) ^ (t - 1) :=
          Finset.sum_le_sum hpiece_le
      _ = (∑ k ∈ Finset.range (L + 1), μ.real (A ∩ P k)) * (1 / 2 : ℝ) ^ (t - 1) := by
          rw [Finset.sum_mul]
      _ ≤ (μ.real (A ∩ G₀ᶜ) + ∑ k ∈ Finset.range (L + 1), μ.real (A ∩ P k)) *
            (1 / 2 : ℝ) ^ (t - 1) := by
          gcongr; linarith [measureReal_nonneg (μ := μ) (s := A ∩ G₀ᶜ)]
      _ = μ.real A * (1 / 2 : ℝ) ^ (t - 1) := by rw [← hA_real]
  have hK : 3 * appcExpectConst c 2 + 32 * ((d + 2 : ℕ) : ℝ) ≤
      (56 : ℝ) * ((d + 2 : ℕ) : ℝ) := by
    have h16 := appcExpectConst_two_le_sixteen c
    have hd2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    linarith
  have hbad := lemma_C_4_case2_weighted_sum_bad_gen (K_mult := 56) (l := L) ℱ' hc hn hnm hhand hΔ
    hcase2 le_rfl hcutoff hK hℓ_pad_meas hℓ_pad_geom
  have hsub_goal : G₀ ∩ {ω | ((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ) + 1 ≤
        ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ ⊆
      {ω | ((∑ j : Fin L, ℓ_pad j ω * cutoff (L - j.val) : ℕ) : ℝ) + 1 ≤
        ((56 * C_cut * (d + 2) + 1 : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ := by
    intro ω ⟨hωG, hωBad⟩
    have hsum_eq : ∑ j : Fin L, ℓ_pad j ω * cutoff (L - j.val) =
        ∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) := by
      have hterm : ∀ j : Fin L, ℓ_pad j ω * cutoff (L - j.val) =
          if L - lam₂ ω ≤ j.val then ℓ_step (j.val - (L - lam₂ ω)) ω * cutoff (L - j.val) else 0 := by
        intro j
        classical
        simp only [ℓ_pad, hωG, true_and]
        split_ifs <;> simp
      simp_rw [hterm]
      exact frontPad_sum_eq (hlam₂_le ω hωG) (fun s rem => ℓ_step s ω * cutoff rem)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at hωBad ⊢
    rw [hsum_eq]
    exact hωBad
  exact (measure_mono hsub_goal).trans hbad

/-- **Lemma C.4, Case 2 with random Stage 2 edge count `lam₂(ω) ≤ λ₀`, attempt failures `(𝒢, F, ℓ)`,
and `ℝ≥0∞`-valued step costs `T_step`** (arbitrary `c ≥ 1` and cutoff `cutoff : ℕ → ℕ`).

Matches the `μ (G₀ ∩ Bad₃) ≤ ((max n 2) ^ (d + 2))⁻¹` interface of `compose_three_stages_whp`.
If any active step `s < lam₂ ω` fails to terminate (`T_step s ω = ⊤`), then `∑ s, T_step s ω = ⊤`
is excluded by the `ℝ≥0∞` upper bound.

Departure from the paper:
1. Uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_rand_lam_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m₀)
    {c C_cut n m Δ d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {cutoff : ℕ → ℕ}
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    {G₀ : Set Ω} (hG₀ : MeasurableSet[ℋ 0] G₀)
    {lam₂ : Ω → ℕ} (hlam₂_meas : Measurable[ℋ 0] lam₂)
    (hlam₂_le : ∀ ω ∈ G₀, lam₂ ω ≤ smallDeltaLam0 c n m Δ)
    (𝒢_step : ℕ → Filtration ℕ m₀)
    (h𝒢0 : ∀ s < smallDeltaLam0 c n m Δ, 𝒢_step s 0 = ℋ s)
    {F_step : ℕ → ℕ → Set Ω}
    (hF_meas : ∀ s < smallDeltaLam0 c n m Δ, ∀ r, MeasurableSet[𝒢_step s (r + 1)] (F_step s r))
    (hF_fail : ∀ s < smallDeltaLam0 c n m Δ, ∀ r, ∀ B, MeasurableSet[𝒢_step s r] B →
      B ⊆ G₀ ∩ {ω | s < lam₂ ω} → μ.real (B ∩ F_step s r) ≤ μ.real B * (1 / 2 : ℝ))
    {ℓ_step : ℕ → Ω → ℕ}
    (hℓ_meas : ∀ s < smallDeltaLam0 c n m Δ, Measurable[ℋ (s + 1)] (ℓ_step s))
    (hℓ_sub : ∀ s < smallDeltaLam0 c n m Δ, ∀ k ≥ 1,
      G₀ ∩ {ω | s < lam₂ ω} ∩ {ω | k ≤ ℓ_step s ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F_step s r)
    {T_step : ℕ → Ω → ℝ≥0∞}
    (hT_le : ∀ s < smallDeltaLam0 c n m Δ, ∀ ω ∈ G₀, s < lam₂ ω →
      (∃ r : ℕ, ω ∉ F_step s r) →
      T_step s ω ≤ ((ℓ_step s ω * cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞)) :
    μ (G₀ ∩ ({ω | ∀ s : Fin (lam₂ ω), ∃ r : ℕ, ω ∉ F_step s.val r} ∩
        {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
          (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
            (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)})ᶜ) ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  set L := smallDeltaLam0 c n m Δ
  let A_act : ℕ → Set Ω := fun s => G₀ ∩ {ω | s < lam₂ ω}
  have hA_act_meas : ∀ s < L, ∀ r, MeasurableSet[𝒢_step s r] (A_act s) := by
    intro s hs r
    have h0 : MeasurableSet[ℋ 0] (A_act s) :=
      hG₀.inter (measurableSet_lt measurable_const hlam₂_meas)
    have hs' : MeasurableSet[𝒢_step s 0] (A_act s) := by
      rw [h𝒢0 s hs]; exact ℋ.mono (Nat.zero_le s) _ h0
    exact (𝒢_step s).mono (Nat.zero_le r) _ hs'
  let F' : ℕ → ℕ → Set Ω := fun s r => F_step s r ∩ A_act s
  have hF'_meas : ∀ s < L, ∀ r, MeasurableSet[𝒢_step s (r + 1)] (F' s r) :=
    fun s hs r => (hF_meas s hs r).inter (hA_act_meas s hs (r + 1))
  have hF'_fail : ∀ s < L, ∀ r, ∀ B, MeasurableSet[𝒢_step s r] B →
      μ.real (B ∩ F' s r) ≤ μ.real B * (1 / 2 : ℝ) := by
    intro s hs r B hB
    have hEq : B ∩ F' s r = (B ∩ A_act s) ∩ F_step s r := by
      ext ω; simp only [Set.mem_inter_iff, F']; tauto
    rw [hEq]
    have hstep := hF_fail s hs r (B ∩ A_act s) (hB.inter (hA_act_meas s hs r)) Set.inter_subset_right
    have hmono : μ.real (B ∩ A_act s) ≤ μ.real B :=
      measureReal_mono Set.inter_subset_left (measure_ne_top μ _)
    exact hstep.trans (mul_le_mul_of_nonneg_right hmono (by norm_num))
  have hgeom : ∀ s < L, ∀ k ≥ 1, ∀ B, MeasurableSet[ℋ s] B → B ⊆ A_act s →
      μ.real (B ∩ {ω | k ≤ ℓ_step s ω}) ≤ μ.real B * (1 / 2 : ℝ) ^ (k - 1) := by
    intro s hs k hk B hB hBsub
    let ℓ' : Ω → ℕ := fun ω => open Classical in if ω ∈ A_act s then ℓ_step s ω else 0
    have hℓ'_sub : ∀ t ≥ 1, {ω | t ≤ ℓ' ω} ⊆ ⋂ r ∈ Finset.range (t - 1), F' s r := by
      intro t ht ω hω
      classical
      simp only [Set.mem_ofPred_eq, ℓ'] at hω
      split_ifs at hω with hact
      · have hmem := hℓ_sub s hs t ht ⟨hact, hω⟩
        simp only [Set.mem_iInter] at hmem ⊢
        intro r hr
        exact ⟨hmem r hr, hact⟩
      · omega
    have hB' : MeasurableSet[𝒢_step s 0] B := by rwa [h𝒢0 s hs]
    have hEq : B ∩ {ω | k ≤ ℓ_step s ω} = B ∩ {ω | k ≤ ℓ' ω} := by
      ext ω
      classical
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, ℓ']
      constructor
      · rintro ⟨hωB, hωk⟩; exact ⟨hωB, by simp [hBsub hωB, hωk]⟩
      · rintro ⟨hωB, hωk⟩; exact ⟨hωB, by simpa [hBsub hωB] using hωk⟩
    rw [hEq]
    exact geom_tail_of_attempt_failures (𝒢_step s) (hF'_meas s hs) (hF'_fail s hs) hℓ'_sub hk hB'
  have hfail_zero : μ (G₀ ∩ {ω | ∀ s : Fin (lam₂ ω), ∃ r : ℕ, ω ∉ F_step s.val r}ᶜ) = 0 := by
    have hsub : G₀ ∩ {ω | ∀ s : Fin (lam₂ ω), ∃ r : ℕ, ω ∉ F_step s.val r}ᶜ ⊆
        ⋃ s ∈ Finset.range L, ⋂ r : ℕ, F' s r := by
      intro ω ⟨hωG, hωF⟩
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_exists, not_not] at hωF
      obtain ⟨s, hs⟩ := hωF
      have hsL : s.val < L := lt_of_lt_of_le s.isLt (hlam₂_le ω hωG)
      refine Set.mem_biUnion (Finset.mem_range.mpr hsL) ?_
      simp only [Set.mem_iInter, F', A_act]
      exact fun r => ⟨hs r, hωG, s.isLt⟩
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (G₀ ∩ {ω | ∀ s : Fin (lam₂ ω), ∃ r : ℕ, ω ∉ F_step s.val r}ᶜ)
        ≤ μ (⋃ s ∈ Finset.range L, ⋂ r : ℕ, F' s r) := measure_mono hsub
      _ ≤ ∑ s ∈ Finset.range L, μ (⋂ r : ℕ, F' s r) := measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ Finset.range L, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun s hs =>
            measure_iInter_attempt_failures_eq_zero (𝒢_step s)
              (hF'_meas s (Finset.mem_range.mp hs)) (hF'_fail s (Finset.mem_range.mp hs))
      _ = 0 := by simp
  have hbad := lemma_C_4_case2_rand_lam_geom_whp_ennreal (d := d) ℋ hc hn hnm hhand hΔ hcase2
    hcutoff hG₀ hlam₂_meas hlam₂_le hℓ_meas hgeom
  set AllSucc : Set Ω := {ω | ∀ s : Fin (lam₂ ω), ∃ r : ℕ, ω ∉ F_step s.val r}
  set BadSum : Set Ω := {ω | ((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ) + 1 ≤
      ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ
  have hsub_all : G₀ ∩ (AllSucc ∩
        {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
          (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
            (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)})ᶜ ⊆
      (G₀ ∩ AllSuccᶜ) ∪ (G₀ ∩ BadSum) := by
    intro ω ⟨hωG, hωBad⟩
    by_cases hsucc : ω ∈ AllSucc
    · right
      refine ⟨hωG, ?_⟩
      by_contra hnot
      apply hωBad
      refine ⟨hsucc, ?_⟩
      simp only [BadSum, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hnot
      have hnat : (∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val)) + 1 ≤
          (lemmaC4Case2ConstGen C_cut * (d + 2) + 1) * (m * (Nat.log 2 Δ + 1) + 1) := by
        exact_mod_cast hnot
      have hT_sum : ∑ s : Fin (lam₂ ω), T_step s.val ω ≤
          ((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hsL : s.val < L := lt_of_lt_of_le s.isLt (hlam₂_le ω hωG)
        exact hT_le s.val hsL ω hωG s.isLt (hsucc s)
      calc (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1
          ≤ ((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞) + 1 :=
            add_le_add hT_sum le_rfl
        _ = (((∑ s : Fin (lam₂ ω), ℓ_step s.val ω * cutoff (lam₂ ω - s.val)) + 1 : ℕ) : ℝ≥0∞) := by
            push_cast; rfl
        _ ≤ (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
              (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
    · exact Or.inl ⟨hωG, hsucc⟩
  calc μ (G₀ ∩ (AllSucc ∩
          {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
            (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
              (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)})ᶜ)
      ≤ μ ((G₀ ∩ AllSuccᶜ) ∪ (G₀ ∩ BadSum)) := measure_mono hsub_all
    _ ≤ μ (G₀ ∩ AllSuccᶜ) + μ (G₀ ∩ BadSum) := measure_union_le _ _
    _ = μ (G₀ ∩ BadSum) := by rw [hfail_zero, zero_add]
    _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := hbad

/-- **Direct `ℝ≥0∞`-cost form of Lemma C.4, Case 2 with random Stage 2 edge count `lam₂(ω) ≤ λ₀`**
(arbitrary `c ≥ 1`, arbitrary cutoff `cutoff : ℕ → ℕ` with `1 ≤ cutoff i`).

Takes `ℝ≥0∞`-valued step costs `T_step : ℕ → Ω → ℝ≥0∞` (equal to `⊤` on non-terminating runs)
directly satisfying the per-step geometric tail
`Pr[T_step s > (k - 1) * cutoff (lam₂ - s) | ℋ s] ≤ (1 / 2)^(k - 1)` on `G₀ ∩ {s < lam₂}`.
Automatically derives a.s. finiteness of every active step and bounds the `ℝ≥0∞` total cost.

Departure from the paper:
1. Uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_rand_lam_ennreal_cost
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℋ : Filtration ℕ m₀)
    {c C_cut n m Δ d : ℕ}
    (hc : 1 ≤ c) (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * c) ≤ (n : ℝ) / Real.log (n : ℝ))
    {cutoff : ℕ → ℕ}
    (hcutoff_pos : ∀ i, 1 ≤ i → 2 * i ≤ n → 1 ≤ cutoff i)
    (hcutoff : ∀ i, 1 ≤ i → 2 * i ≤ n →
      (cutoff i : ℝ) ≤ (C_cut : ℝ) * (Δ : ℝ) ^ c * Real.log ((n : ℝ) / (i : ℝ)))
    {G₀ : Set Ω} (hG₀ : MeasurableSet[ℋ 0] G₀)
    {lam₂ : Ω → ℕ} (hlam₂_meas : Measurable[ℋ 0] lam₂)
    (hlam₂_le : ∀ ω ∈ G₀, lam₂ ω ≤ smallDeltaLam0 c n m Δ)
    {T_step : ℕ → Ω → ℝ≥0∞}
    (hT_meas : ∀ s < smallDeltaLam0 c n m Δ, Measurable[ℋ (s + 1)] (T_step s))
    (hT_geom : ∀ s < smallDeltaLam0 c n m Δ, ∀ k ≥ 1, ∀ B, MeasurableSet[ℋ s] B →
      B ⊆ G₀ ∩ {ω | s < lam₂ ω} →
      μ.real (B ∩ {ω | (((k - 1 : ℕ) : ℝ≥0∞) * (cutoff (lam₂ ω - s) : ℝ≥0∞)) < T_step s ω}) ≤
        μ.real B * (1 / 2 : ℝ) ^ (k - 1)) :
    μ (G₀ ∩ {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
        (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ) ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  set L := smallDeltaLam0 c n m Δ
  have h2L : 2 * L ≤ n := (two_mul_smallDeltaLam0_le_of_case2 hn hnm hhand hΔ hc hcase2).1
  let A_act : ℕ → Set Ω := fun s => G₀ ∩ {ω | s < lam₂ ω}
  let ℓ_of_T : ℕ → Ω → ℕ := fun s ω =>
    open Classical in
    if ω ∈ A_act s ∧ T_step s ω ≠ ⊤ then
      Nat.ceil ((T_step s ω).toReal / (cutoff (lam₂ ω - s) : ℝ))
    else 0
  have hℓ_meas : ∀ s < L, Measurable[ℋ (s + 1)] (ℓ_of_T s) := by
    intro s hs
    have hact : MeasurableSet[ℋ (s + 1)] (A_act s) :=
      ℋ.mono (Nat.zero_le (s + 1)) _ (hG₀.inter (measurableSet_lt measurable_const hlam₂_meas))
    have hfin : MeasurableSet[ℋ (s + 1)] {ω | T_step s ω ≠ ⊤} :=
      (hT_meas s hs (MeasurableSet.singleton ⊤)).compl
    have hlam_s : Measurable[ℋ (s + 1)] lam₂ := hlam₂_meas.mono (ℋ.mono (Nat.zero_le (s + 1))) le_rfl
    have hnum : Measurable[ℋ (s + 1)] (fun ω => (T_step s ω).toReal) :=
      (hT_meas s hs).ennreal_toReal
    have hden : Measurable[ℋ (s + 1)] (fun ω => (cutoff (lam₂ ω - s) : ℝ)) :=
      (measurable_of_countable (fun k : ℕ => (cutoff (k - s) : ℝ))).comp hlam_s
    have hceil : Measurable[ℋ (s + 1)]
        (fun ω => Nat.ceil ((T_step s ω).toReal / (cutoff (lam₂ ω - s) : ℝ))) :=
      measurable_nat_ceil (hnum.div hden)
    classical
    exact Measurable.ite (hact.inter hfin) hceil measurable_const
  have hℓ_geom : ∀ s < L, ∀ k ≥ 1, ∀ B, MeasurableSet[ℋ s] B → B ⊆ A_act s →
      μ.real (B ∩ {ω | k ≤ ℓ_of_T s ω}) ≤ μ.real B * (1 / 2 : ℝ) ^ (k - 1) := by
    intro s hs k hk B hB hBsub
    have hsub : B ∩ {ω | k ≤ ℓ_of_T s ω} ⊆
        B ∩ {ω | (((k - 1 : ℕ) : ℝ≥0∞) * (cutoff (lam₂ ω - s) : ℝ≥0∞)) < T_step s ω} := by
      intro ω ⟨hωB, hωk⟩
      refine ⟨hωB, ?_⟩
      classical
      simp only [Set.mem_ofPred_eq, ℓ_of_T] at hωk
      split_ifs at hωk with hcond
      · have hact := hcond.1
        have hne := hcond.2
        have hrem_pos : 1 ≤ lam₂ ω - s := by have := hact.2; simp only [Set.mem_ofPred_eq] at this; omega
        have h2rem : 2 * (lam₂ ω - s) ≤ n := by
          have hle := hlam₂_le ω hact.1; omega
        have hc_pos : (0 : ℝ) < (cutoff (lam₂ ω - s) : ℝ) :=
          Nat.cast_pos.mpr (hcutoff_pos (lam₂ ω - s) hrem_pos h2rem)
        have hlt_ceil : k - 1 < Nat.ceil ((T_step s ω).toReal / (cutoff (lam₂ ω - s) : ℝ)) := by omega
        have hlt_div : ((k - 1 : ℕ) : ℝ) < (T_step s ω).toReal / (cutoff (lam₂ ω - s) : ℝ) :=
          Nat.lt_ceil.mp hlt_ceil
        have hlt_real : ((k - 1 : ℕ) : ℝ) * (cutoff (lam₂ ω - s) : ℝ) < (T_step s ω).toReal :=
          (lt_div_iff₀ hc_pos).mp hlt_div
        have hof := (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (by positivity) hlt_real)).mpr hlt_real
        rw [ENNReal.ofReal_toReal hne, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at hof
        exact hof
      · omega
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (hT_geom s hs k hk B hB hBsub)
  have htop_zero : ∀ s < L, μ (A_act s ∩ {ω | T_step s ω = ⊤}) = 0 := by
    intro s hs
    have hact_meas : MeasurableSet[ℋ s] (A_act s) :=
      ℋ.mono (Nat.zero_le s) _ (hG₀.inter (measurableSet_lt measurable_const hlam₂_meas))
    have hle_all : ∀ k : ℕ, μ.real (A_act s ∩ {ω | T_step s ω = ⊤}) ≤ (1 / 2 : ℝ) ^ k := by
      intro k
      have hsub : A_act s ∩ {ω | T_step s ω = ⊤} ⊆
          A_act s ∩ {ω | (((k + 1 - 1 : ℕ) : ℝ≥0∞) * (cutoff (lam₂ ω - s) : ℝ≥0∞)) < T_step s ω} := by
        intro ω ⟨hact, htop⟩
        simp only [Set.mem_ofPred_eq] at htop
        refine ⟨hact, ?_⟩
        simp only [Set.mem_ofPred_eq, htop]
        exact ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (ENNReal.natCast_lt_top _)
      have h1 := (measureReal_mono hsub (measure_ne_top μ _)).trans
        (hT_geom s hs (k + 1) (by omega) (A_act s) hact_meas Set.Subset.rfl)
      have h2 : μ.real (A_act s) ≤ 1 := measureReal_le_one
      have hrew : k + 1 - 1 = k := by omega
      rw [hrew] at h1
      calc μ.real (A_act s ∩ {ω | T_step s ω = ⊤})
          ≤ μ.real (A_act s) * (1 / 2 : ℝ) ^ k := h1
        _ ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = (1 / 2 : ℝ) ^ k := one_mul _
    have hle0 : μ.real (A_act s ∩ {ω | T_step s ω = ⊤}) ≤ 0 :=
      ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        (Filter.Eventually.of_forall hle_all)
    have heq0 : μ.real (A_act s ∩ {ω | T_step s ω = ⊤}) = 0 :=
      le_antisymm hle0 ENNReal.toReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq0
    exact heq0.resolve_right (measure_ne_top μ _)
  have hunion_zero : μ (⋃ s ∈ Finset.range L, (A_act s ∩ {ω | T_step s ω = ⊤})) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (⋃ s ∈ Finset.range L, (A_act s ∩ {ω | T_step s ω = ⊤}))
        ≤ ∑ s ∈ Finset.range L, μ (A_act s ∩ {ω | T_step s ω = ⊤}) := measure_biUnion_finset_le _ _
      _ = ∑ _s ∈ Finset.range L, (0 : ℝ≥0∞) := by
          refine Finset.sum_congr rfl fun s hs => htop_zero s (Finset.mem_range.mp hs)
      _ = 0 := by simp
  have hbad := lemma_C_4_case2_rand_lam_geom_whp_ennreal (d := d) ℋ hc hn hnm hhand hΔ hcase2
    hcutoff hG₀ hlam₂_meas hlam₂_le hℓ_meas hℓ_geom
  set BadSum : Set Ω := {ω | ((∑ s : Fin (lam₂ ω), ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ) + 1 ≤
      ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
        ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}ᶜ
  have hsub_all : G₀ ∩ {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
        (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
          (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ ⊆
      (⋃ s ∈ Finset.range L, (A_act s ∩ {ω | T_step s ω = ⊤})) ∪ (G₀ ∩ BadSum) := by
    intro ω ⟨hωG, hωBad⟩
    by_cases hfin : ∀ s : Fin (lam₂ ω), T_step s.val ω ≠ ⊤
    · right
      refine ⟨hωG, ?_⟩
      by_contra hnot
      apply hωBad
      simp only [BadSum, Set.mem_compl_iff, Set.mem_ofPred_eq, not_not] at hnot
      have hnat : (∑ s : Fin (lam₂ ω), ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val)) + 1 ≤
          (lemmaC4Case2ConstGen C_cut * (d + 2) + 1) * (m * (Nat.log 2 Δ + 1) + 1) := by
        exact_mod_cast hnot
      have hT_sum : ∑ s : Fin (lam₂ ω), T_step s.val ω ≤
          ((∑ s : Fin (lam₂ ω), ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_sum]
        refine Finset.sum_le_sum fun s _ => ?_
        have hrem_pos : 1 ≤ lam₂ ω - s.val := by omega
        have h2rem : 2 * (lam₂ ω - s.val) ≤ n := by have := hlam₂_le ω hωG; omega
        have hc_pos : (0 : ℝ) < (cutoff (lam₂ ω - s.val) : ℝ) :=
          Nat.cast_pos.mpr (hcutoff_pos (lam₂ ω - s.val) hrem_pos h2rem)
        have hcond : ω ∈ A_act s.val ∧ T_step s.val ω ≠ ⊤ := ⟨⟨hωG, s.isLt⟩, hfin s⟩
        have hℓ_eq : ℓ_of_T s.val ω =
            Nat.ceil ((T_step s.val ω).toReal / (cutoff (lam₂ ω - s.val) : ℝ)) := by
          classical
          simp [ℓ_of_T, hcond]
        have hreal : (T_step s.val ω).toReal ≤
            ((ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ) := by
          rw [hℓ_eq, Nat.cast_mul]
          exact (div_le_iff₀ hc_pos).mp (Nat.le_ceil _)
        have hof := ENNReal.ofReal_le_ofReal hreal
        rw [ENNReal.ofReal_toReal (hfin s), ENNReal.ofReal_natCast] at hof
        exact hof
      calc (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1
          ≤ ((∑ s : Fin (lam₂ ω), ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞) + 1 :=
            add_le_add hT_sum le_rfl
        _ = (((∑ s : Fin (lam₂ ω), ℓ_of_T s.val ω * cutoff (lam₂ ω - s.val)) + 1 : ℕ) : ℝ≥0∞) := by
            push_cast; rfl
        _ ≤ (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
              (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞) := by exact_mod_cast hnat
    · left
      push Not at hfin
      obtain ⟨s, htop⟩ := hfin
      have hsL : s.val < L := lt_of_lt_of_le s.isLt (hlam₂_le ω hωG)
      exact Set.mem_biUnion (Finset.mem_range.mpr hsL) ⟨⟨hωG, s.isLt⟩, htop⟩
  calc μ (G₀ ∩ {ω | (∑ s : Fin (lam₂ ω), T_step s.val ω) + 1 ≤
          (((lemmaC4Case2ConstGen C_cut * (d + 2) + 1) *
            (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ)
      ≤ μ ((⋃ s ∈ Finset.range L, (A_act s ∩ {ω | T_step s ω = ⊤})) ∪ (G₀ ∩ BadSum)) :=
        measure_mono hsub_all
    _ ≤ μ (⋃ s ∈ Finset.range L, (A_act s ∩ {ω | T_step s ω = ⊤})) + μ (G₀ ∩ BadSum) :=
        measure_union_le _ _
    _ = μ (G₀ ∩ BadSum) := by rw [hunion_zero, zero_add]
    _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := hbad

end Vizing
