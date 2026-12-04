module

public import Vizing.Final.NonVacuity
public import Vizing.Final.MultiNonVacuity
public import Vizing.SmallDelta.CorC1Simple
public import Vizing.SmallDelta.CorC1Multi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Non-vacuity of the Corollary C.1 (parts 1 and 2) models and w.h.p. compositions

This file verifies that all hypotheses of the Corollary C.1 model compositions and high-probability
theorems (`Vizing/SmallDelta/LemmaC2.lean`, `MSVAAttempts.lean`, `LemmaC4.lean`,
`CorC1Simple.lean`, `CorC1Multi.lean`) are simultaneously satisfiable:

* `corollary_C_1_1_model_nonvacuous`: witnesses `smallDeltaMainModel` on a 3-vertex, 2-edge simple
  star without isolated vertices (`∀ v, 0 < G.deg v`), producing a full `(Δ + 1)`-edge coloring.
* `corollary_C_1_2_model_nonvacuous`: witnesses `multiSmallDeltaMainModel` on a 3-vertex, 5-edge
  loopless multigraph with parallel edges (`Δ = 4, μ = 2, ¬ G.IsSimple, ∀ v, 0 < G.deg v, n ≤ Δ`)
  using `multiEulerPartitionAlgoOfModel`, `multiColorUFansAlgoOfMulti8` (with positive budget
  `B = 100` so the choice stream is genuinely exercised), and `multiConstructUFansAlgo_fin 5`,
  exercising both recursive `multiEulerColor` and the `Δ ≥ n` bypass (`bypassedStage2 = true`,
  full `(Δ + μ)`-edge coloring).
* `lemma_C_4_case2_totalSteps_whp_ennreal_nonvacuous`: witnesses all hypotheses of
  `lemma_C_4_case2_totalSteps_whp_ennreal` (Case 2 regime `Δ^{32} ≤ n / log n`, `n = m = 2^40`,
  `Δ = 2`, `l = 1`, `n ≤ 2 m`, `2 m ≤ n Δ`).
* `lemma_C_4_case2_rand_lam_nonvacuous`: witnesses `lemma_C_4_case2_rand_lam_whp_ennreal` and
  `lemma_C_4_case2_rand_lam_ennreal_cost` at `c = 17` with a non-constant random `lam₂` and
  discrete-log cutoff.
* `stage12_ennreal_cost_nonvacuous`: witnesses the `ℝ≥0∞`-cost Stage 1 and Stage 2 theorems
  (`lemma_10_4_no_isolated_whp_ennreal_cost` and `lemma_C_2_whp_ennreal_cost_on_gen` at `c = 17`).
* `corollary_C_1_1_whp_nonvacuous` and `corollary_C_1_2_whp_nonvacuous`: simultaneous
  satisfiability of `corollary_C_1_1_model_whp`, `corollary_C_1_1_compose_whp`,
  `corollary_C_1_1_simple_graphs_whp`, `corollary_C_1_2_model_whp`, `corollary_C_1_2_compose_whp`,
  and `corollary_C_1_2_multigraphs_whp`.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-- **Non-vacuity of `smallDeltaMainModel` (Corollary C.1, part 1):**
on the 3-vertex, 2-edge simple star `0-1, 0-2` (no isolated vertices), all subroutine interfaces
are inhabited and `smallDeltaMainModel` succeeds with a full `(Δ + 1)`-edge coloring. -/
theorem corollary_C_1_1_model_nonvacuous :
    ∃ (ep : EulerPartitionAlgo (Fin 3) (Fin 2))
      (cuf : ConstructUFansAlgo (Fin 3) (Fin 2))
      (col : ColorUFansAlgo (Fin 3) (Fin 2))
      (c : col.Choice)
      (att : ℕ → ℕ → MSVA.MSVASample (Fin 3) (Fin 2)),
      let G : EdgeGraph (Fin 3) (Fin 2) :=
        { edges := Finset.univ
          ends := fun i => if i = 0 then s((0 : Fin 3), 1) else s((0 : Fin 3), 2)
          loopless := fun i _ => by fin_cases i <;> decide }
      let res := smallDeltaMainModel ep cuf col (fun _ _ => c) (fun _ => c) att G
      G.IsSimple ∧
      (∀ v : Fin 3, 0 < G.deg v) ∧
      res.succeeded = true ∧
      G.IsFullColoring (G.maxDeg + 1) res.coloring := by
  let att : ℕ → ℕ → MSVA.MSVASample (Fin 3) (Fin 2) := fun _ _ => (⟨0, 0⟩, fun _ => 3)
  refine ⟨eulerPartitionAlgo_fin2, constructUFansAlgo_fin2, colorUFansAlgo_fin2, (), att, ?_⟩
  let G : EdgeGraph (Fin 3) (Fin 2) :=
    { edges := Finset.univ
      ends := fun i => if i = 0 then s((0 : Fin 3), 1) else s((0 : Fin 3), 2)
      loopless := fun i _ => by fin_cases i <;> decide }
  have hsimp : G.IsSimple := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [G]
  have hno : ∀ v : Fin 3, 0 < G.deg v := by
    intro v; fin_cases v <;> decide
  have hΔ2 : G.maxDeg ≤ 2 := by decide
  have hspec := smallDeltaMainModel_spec eulerPartitionAlgo_fin2 constructUFansAlgo_fin2
    colorUFansAlgo_fin2 (fun _ _ => ()) (fun _ => ()) att hsimp hno
  have hs : (smallDeltaMainModel eulerPartitionAlgo_fin2 constructUFansAlgo_fin2
      colorUFansAlgo_fin2 (fun _ _ => ()) (fun _ => ()) att G).succeeded = true :=
    (hspec.2.2.2.2.2.1 hΔ2).1
  exact ⟨hsimp, hno, hs, hspec.2.1 hs⟩

/-- **Non-vacuity of `multiSmallDeltaMainModel` (Corollary C.1, part 2):**
on the 3-vertex, 5-edge loopless multigraph with parallel edges (`Δ = 4, μ = 2, ¬ G.IsSimple,
∀ v, 0 < G.deg v, n = 3 ≤ 4 = Δ`), using `multiEulerPartitionAlgoOfModel`,
`multiColorUFansAlgoOfMulti8`, and `multiConstructUFansAlgo_fin 5`, `multiSmallDeltaMainModel`
exercises both recursive `multiEulerColor` and the `Δ ≥ n` bypass, returning a full
`(Δ + μ)`-edge coloring. -/
theorem corollary_C_1_2_model_nonvacuous :
    ∃ (ep : MultiEulerPartitionAlgo (Fin 3) (Fin 5))
      (cuf : MultiConstructUFansAlgo (Fin 3) (Fin 5))
      (col : MultiColorUFansAlgo (Fin 3) (Fin 5))
      (c : col.Choice)
      (att : ℕ → ℕ → MSVA.MSVASample (Fin 3) (Fin 5)),
      let G : EdgeGraph (Fin 3) (Fin 5) :=
        { edges := Finset.univ
          ends := fun i =>
            match i.val with
            | 0 => s((0 : Fin 3), 1)
            | 1 => s((0 : Fin 3), 1)
            | 2 => s((0 : Fin 3), 2)
            | 3 => s((0 : Fin 3), 2)
            | _ => s((1 : Fin 3), 2)
          loopless := fun i _ => by fin_cases i <;> decide }
      let res := multiSmallDeltaMainModel ep cuf col (fun _ _ => c) (fun _ => c) att G
      ¬ G.IsSimple ∧
      (∀ v : Fin 3, 0 < G.deg v) ∧
      res.bypassedStage2 = true ∧
      res.succeeded = true ∧
      G.IsFullColoring (G.maxDeg + G.maxMult) res.coloring ∧
      res.stage3Steps ≤ 26 * G.edges.card + 1 := by
  let ep : MultiEulerPartitionAlgo (Fin 3) (Fin 5) := multiEulerPartitionAlgoOfModel
  let cuf : MultiConstructUFansAlgo (Fin 3) (Fin 5) := multiConstructUFansAlgo_fin 5 (by omega)
  let col : MultiColorUFansAlgo (Fin 3) (Fin 5) := multiColorUFansAlgoOfMulti8
  let c : col.Choice := (100, fun _ => 0)
  let att : ℕ → ℕ → MSVA.MSVASample (Fin 3) (Fin 5) := fun _ _ => (⟨0, 0⟩, fun _ => 3)
  refine ⟨ep, cuf, col, c, att, ?_⟩
  let G : EdgeGraph (Fin 3) (Fin 5) :=
    { edges := Finset.univ
      ends := fun i =>
        match i.val with
        | 0 => s((0 : Fin 3), 1)
        | 1 => s((0 : Fin 3), 1)
        | 2 => s((0 : Fin 3), 2)
        | 3 => s((0 : Fin 3), 2)
        | _ => s((1 : Fin 3), 2)
      loopless := fun i _ => by fin_cases i <;> decide }
  have hnot_simp : ¬ G.IsSimple := by
    intro hs
    have h01 : (0 : Fin 5) = (1 : Fin 5) := hs 0 (Finset.mem_univ _) 1 (Finset.mem_univ _) rfl
    exact absurd h01 (by decide)
  have hno : ∀ v : Fin 3, 0 < G.deg v := by
    intro v; fin_cases v <;> decide
  have hΔ3 : 3 ≤ G.maxDeg := by decide
  have hnΔ : Fintype.card (Fin 3) ≤ G.maxDeg := by decide
  have hspec := multiSmallDeltaMainModel_spec ep cuf col (fun _ _ => c) (fun _ => c) att hno
  have hbyp := hspec.2.2.2.2.1 hΔ3 hnΔ
  exact ⟨hnot_simp, hno, hbyp.1, hbyp.2.1, hspec.2.1 hbyp.2.1, hbyp.2.2.2.2⟩

/-- **Non-vacuity of `lemma_C_4_case2_totalSteps_whp_ennreal`:**
all hypotheses (Case 2 regime `Δ^{32} ≤ n / log n`, `n ≤ 2 m`, `2 m ≤ n Δ`, `l ≤ lam0`,
sub-filtrations `𝒢`, attempt failures `F`, attempt counts `ℓ`) hold simultaneously on
`(Unit, Measure.dirac ())` with `n = m = 2^40`, `Δ = 2`, `l = 1`. -/
theorem lemma_C_4_case2_totalSteps_whp_ennreal_nonvacuous (d : ℕ) :
    let N : ℕ := 2 ^ 40
    1 - (((max N 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      (Measure.dirac () : Measure Unit)
        ({ω | ∀ _j : Fin 1, ∃ _r : ℕ, ω ∉ (∅ : Set Unit)} ∩
          {_ω | ((∑ j : Fin 1, 1 * msvaCutoffSteps 2 N (1 - j.val) : ℕ) : ℝ) + 1 ≤
            ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) *
              ((N * (Nat.log 2 2 + 1) + 1 : ℕ) : ℝ)}) := by
  intro N
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ 40 := by norm_num [N]
  have hlog : Real.log (N : ℝ) ≤ 40 := by
    rw [hN_cast, Real.log_pow]
    have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    norm_num
    linarith
  have hcase2 : ((2 : ℕ) : ℝ) ^ (2 * smallDeltaExpC) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := by
      rw [hN_cast]; exact Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog_pos]
    unfold smallDeltaExpC
    have hnum : ((2 : ℕ) : ℝ) ^ (2 * 16) * 40 ≤ (N : ℝ) := by rw [hN_cast]; norm_num
    nlinarith
  exact lemma_C_4_case2_totalSteps_whp_ennreal (μ := Measure.dirac ()) ℱ
    (n := N) (m := N) (Δ := 2) (l := 1) (d := d)
    (by decide) (by omega) (by omega) (by decide) hcase2
    (one_le_smallDeltaLam0 smallDeltaExpC N N 2)
    (fun _ => ℱ) (fun _ => rfl)
    (F := fun _ _ => ∅) (fun _ _ => MeasurableSet.empty)
    (fun _ _ B _ => by simp [measureReal_def])
    (ℓ := fun _ _ => 1) (fun _ => measurable_const)
    (fun _ k hk ω hω => by
      rcases eq_or_lt_of_le hk with rfl | hgt
      · simp
      · simp only [Set.mem_ofPred_eq] at hω; omega)

/-- **Non-vacuity of the Corollary C.1, part 1 w.h.p. composition theorems**
(`corollary_C_1_1_model_whp`, `corollary_C_1_1_compose_whp`, `corollary_C_1_1_simple_graphs_whp`). -/
theorem corollary_C_1_1_whp_nonvacuous :
    (∀ d : ℕ, ∃ _K : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
          1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
            (Measure.dirac () : Measure Unit) Set.univ) ∧
    (∀ d : ℕ, ∃ _K : ℕ, ∀ n : ℕ,
      1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        (Measure.dirac () : Measure Unit) Set.univ) := by
  refine ⟨?_, ?_⟩
  · exact corollary_C_1_1_simple_graphs_whp (Ω := Unit) (μ := Measure.dirac ())
      (Target := fun _ _ _ _ _ => Set.univ)
      (Bad₁ := fun _ _ _ _ _ => ∅) (Bad₂ := fun _ _ _ _ _ => ∅) (Bad₃ := fun _ _ _ _ _ => ∅)
      (fun _ _ _ _ _ _ _ => Set.Subset.refl _)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ => ⟨1, fun _ _ _ _ _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ _ _ _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ _ _ _ _ _ => by simp⟩)
  · exact corollary_C_1_1_compose_whp (Ω := Unit) (μ := Measure.dirac ())
      (n := fun n : ℕ => n) (m := fun _ => 1) (Δ := fun _ => 2)
      (Target := fun _ _ => Set.univ)
      (Bad₁ := fun _ _ => ∅) (Bad₂ := fun _ _ => ∅) (Bad₃ := fun _ _ => ∅)
      (fun _ _ _ _ => Set.Subset.refl _)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ => ⟨1, fun _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ => by simp⟩)

/-- **Non-vacuity of the Corollary C.1, part 2 w.h.p. composition theorems**
(`corollary_C_1_2_model_whp`, `corollary_C_1_2_compose_whp`, `corollary_C_1_2_multigraphs_whp`). -/
theorem corollary_C_1_2_whp_nonvacuous :
    (∀ d : ℕ, ∃ _K : ℕ,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)),
        IsLoopless es → (∀ v, 0 < multiDegree es v) →
          1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
            (Measure.dirac () : Measure Unit) Set.univ) ∧
    (∀ d : ℕ, ∃ _K : ℕ, ∀ n : ℕ,
      1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        (Measure.dirac () : Measure Unit) Set.univ) := by
  refine ⟨?_, ?_⟩
  · exact corollary_C_1_2_multigraphs_whp (Ω := Unit) (μ := Measure.dirac ())
      (Target := fun _ _ _ => Set.univ)
      (Bad₁ := fun _ _ _ => ∅) (Bad₂ := fun _ _ _ => ∅) (Bad₃ := fun _ _ _ => ∅)
      (fun _ _ _ _ _ => Set.Subset.refl _)
      (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun _ => ⟨1, fun _ _ _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ _ _ _ => by simp⟩)
  · exact corollary_C_1_2_compose_whp (Ω := Unit) (μ := Measure.dirac ())
      (n := fun n : ℕ => n) (m := fun _ => 1) (Δ := fun _ => 2)
      (Target := fun _ _ => Set.univ)
      (Bad₁ := fun _ _ => ∅) (Bad₂ := fun _ _ => ∅) (Bad₃ := fun _ _ => ∅)
      (fun _ _ _ _ => Set.Subset.refl _)
      (fun _ _ _ _ _ _ => trivial)
      (fun _ => ⟨1, fun _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ => by simp⟩)
      (fun _ => ⟨1, fun _ _ _ => by simp⟩)

/-- **Non-vacuity of `lemma_C_4_case2_rand_lam_whp_ennreal` and `lemma_C_4_case2_rand_lam_ennreal_cost`
at `c = 17` (the WordRAM MSVA exponent) with a non-constant random `lam₂` and discrete-log cutoff.** -/
theorem lemma_C_4_case2_rand_lam_nonvacuous (d : ℕ) :
    let N : ℕ := 2 ^ 42
    let cutoff : ℕ → ℕ := fun i => 2 ^ 17 * (Nat.log 2 (N / i) + 1)
    let lam₂ : Fin 2 → ℕ := fun b => b.val
    (Measure.dirac (1 : Fin 2) : Measure (Fin 2))
      (Set.univ ∩ ({ω | ∀ _s : Fin (lam₂ ω), ∃ _r : ℕ, ω ∉ (∅ : Set (Fin 2))} ∩
        {ω | (∑ s : Fin (lam₂ ω), ((cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞)) + 1 ≤
          (((lemmaC4Case2ConstGen 3 * (d + 2) + 1) *
            (N * (Nat.log 2 2 + 1) + 1) : ℕ) : ℝ≥0∞)})ᶜ) ≤
      (((max N 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ∧
    (Measure.dirac (1 : Fin 2) : Measure (Fin 2))
      (Set.univ ∩ {ω | (∑ s : Fin (lam₂ ω), ((cutoff (lam₂ ω - s.val) : ℕ) : ℝ≥0∞)) + 1 ≤
          (((lemmaC4Case2ConstGen 3 * (d + 2) + 1) *
            (N * (Nat.log 2 2 + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ) ≤
      (((max N 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  intro N cutoff lam₂
  let ℋ : Filtration ℕ (⊤ : MeasurableSpace (Fin 2)) :=
    Filtration.const ℕ (⊤ : MeasurableSpace (Fin 2)) le_rfl
  have hN_cast : (N : ℝ) = (2 : ℝ) ^ 42 := by norm_num [N]
  have hlog : Real.log (N : ℝ) ≤ 42 := by
    rw [hN_cast, Real.log_pow]
    have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    norm_num
    linarith
  have hcase2 : ((2 : ℕ) : ℝ) ^ (2 * 17) ≤ (N : ℝ) / Real.log (N : ℝ) := by
    have hlog_pos : 0 < Real.log (N : ℝ) := by
      rw [hN_cast]; exact Real.log_pos (by norm_num)
    rw [le_div_iff₀ hlog_pos]
    have hnum : ((2 : ℕ) : ℝ) ^ (2 * 17) * 42 ≤ (N : ℝ) := by rw [hN_cast]; norm_num
    nlinarith
  have hcut : ∀ i, 1 ≤ i → 2 * i ≤ N →
      (cutoff i : ℝ) ≤ ((3 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) ^ 17 * Real.log ((N : ℝ) / (i : ℝ)) := by
    intro i hi h2i
    refine cutoff_le_mul_real_log_of_nat_log (C_exp := 1) hi h2i ?_
    simp only [cutoff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      one_mul, le_refl]
  have hcut_pos : ∀ i, 1 ≤ i → 2 * i ≤ N → 1 ≤ cutoff i := fun i _ _ => by
    dsimp only [cutoff]
    have h1 : 1 ≤ 2 ^ 17 := by decide
    have h2 : 1 ≤ Nat.log 2 (N / i) + 1 := by omega
    exact Nat.mul_le_mul h1 h2
  have hlam₂_le : ∀ b ∈ (Set.univ : Set (Fin 2)), lam₂ b ≤ smallDeltaLam0 17 N N 2 := fun b _ => by
    have h1 := one_le_smallDeltaLam0 17 N N 2
    fin_cases b <;> dsimp [lam₂] <;> omega
  refine ⟨?_, ?_⟩
  · exact lemma_C_4_case2_rand_lam_whp_ennreal (μ := Measure.dirac (1 : Fin 2)) ℋ
      (c := 17) (C_cut := 3) (n := N) (m := N) (Δ := 2) (d := d)
      (by decide) (by decide) (by omega) (by omega) (by decide) hcase2 hcut
      MeasurableSet.univ (fun _ _ => trivial) hlam₂_le
      (fun _ => ℋ) (fun _ _ => rfl)
      (F_step := fun _ _ => ∅) (fun _ _ _ => MeasurableSet.empty)
      (fun _ _ _ B _ _ => by simp [measureReal_def])
      (ℓ_step := fun _ _ => 1) (fun _ _ => measurable_const)
      (fun _ _ k hk ω hω => by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp
        · simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hω; omega)
      (T_step := fun s ω => ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞))
      (fun _ _ _ _ _ _ => by simp)
  · exact lemma_C_4_case2_rand_lam_ennreal_cost (μ := Measure.dirac (1 : Fin 2)) ℋ
      (c := 17) (C_cut := 3) (n := N) (m := N) (Δ := 2) (d := d)
      (by decide) (by decide) (by omega) (by omega) (by decide) hcase2 hcut_pos hcut
      MeasurableSet.univ (fun _ _ => trivial) hlam₂_le
      (T_step := fun s ω => ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞))
      (fun _ _ _ _ => trivial)
      (fun s _ k hk B _ _ => by
        rcases eq_or_lt_of_le hk with rfl | hgt
        · simp only [Nat.sub_self, pow_zero, mul_one]
          exact measureReal_mono Set.inter_subset_left (measure_ne_top _ _)
        · have hemp : B ∩ {ω | (((k - 1 : ℕ) : ℝ≥0∞) * (cutoff (lam₂ ω - s) : ℝ≥0∞)) <
              ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞)} = ∅ := by
            ext ω
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
              not_and, not_lt]
            intro _
            have h1 : (1 : ℝ≥0∞) ≤ ((k - 1 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ k - 1)
            calc ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞)
                = 1 * ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞) := (one_mul _).symm
              _ ≤ ((k - 1 : ℕ) : ℝ≥0∞) * ((cutoff (lam₂ ω - s) : ℕ) : ℝ≥0∞) := by gcongr
          rw [hemp, measureReal_empty]
          positivity)

/-- **Non-vacuity of the `ℝ≥0∞`-cost Stage 1 (`lemma_10_4_no_isolated_whp_ennreal_cost`) and
Stage 2 (`lemma_C_2_whp_ennreal_cost_on_gen` at `c = 17`) theorems.** -/
theorem stage12_ennreal_cost_nonvacuous (d : ℕ) :
    let N : ℕ := 2 ^ 42
    let lam0 := smallDeltaLam0 17 N N 2
    1 - (((max 6 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      (Measure.dirac () : Measure Unit)
        {_ω | ENNReal.ofReal 0 + ∑ _i : Fin 1, (0 : ℝ≥0∞) ≤
          ((3204 * 2 * (d + 2) * (3 * (Nat.log 2 3 + 1) + 1) : ℕ) : ℝ≥0∞)} ∧
    (Measure.dirac () : Measure Unit)
      (Set.univ ∩ {_ω | ENNReal.ofReal (extendToDetBound 2 1 N 2 (ceilDiv N 2) lam0) +
          ∑ _j ∈ Finset.range (extendToMaxIters 2 (ceilDiv N 2) lam0), (0 : ℝ≥0∞) ≤
        ((lemmaC2ConstGen 17 18 2 1 1 * (d + 2) * (N * (Nat.log 2 2 + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ) ≤
      (((max N 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  intro N lam0
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  refine ⟨?_, ?_⟩
  · refine lemma_10_4_no_isolated_whp_ennreal_cost (μ := Measure.dirac ()) ℱ
      (C_eul := 2) (C4 := 1) (n := 6) (m := 3) (Δ := 3) (d := d)
      le_rfl le_rfl le_rfl (by omega) (Tdet := 0) le_rfl
      (X := fun _ _ => 0) (α := fun _ => 1) (β := fun _ => 1)
      (fun _ => measurable_const) (fun _ => by norm_num) (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun _ δ' hδ' A _ => by
        have hemp : A ∩ {_ω | ENNReal.ofReal ((1 + δ') * 1) ≤ (0 : ℝ≥0∞)} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_le]
          intro _
          exact ENNReal.ofReal_pos.mpr (by linarith)
        rw [hemp, measureReal_empty]
        positivity) ?_
    unfold eulerT0
    have hlog3 : 0 ≤ Real.log 3 / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_pos (by norm_num)).le
    have hlog3_gt : 1 ≤ Real.log 3 / Real.log 2 := by
      rw [one_le_div (Real.log_pos (by norm_num))]
      exact Real.log_le_log (by norm_num) (by norm_num)
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, div_one]
    norm_num
    nlinarith
  · have hN_cast : (N : ℝ) = (2 : ℝ) ^ 42 := by norm_num [N]
    have hlog : Real.log (N : ℝ) ≤ 42 := by
      rw [hN_cast, Real.log_pow]
      have h2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
      norm_num
      linarith
    have hcase2 : ((2 : ℕ) : ℝ) ^ (2 * 17) ≤ (N : ℝ) / Real.log (N : ℝ) := by
      have hlog_pos : 0 < Real.log (N : ℝ) := by
        rw [hN_cast]; exact Real.log_pos (by norm_num)
      rw [le_div_iff₀ hlog_pos]
      have hnum : ((2 : ℕ) : ℝ) ^ (2 * 17) * 42 ≤ (N : ℝ) := by rw [hN_cast]; norm_num
      nlinarith
    have hlam0_le : (lam0 : ℝ) ≤ 2 * ((N : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * 17)) :=
      smallDeltaLam0_case2_le (by decide) (by omega) (by decide) (by decide) hcase2
    have hlam_gt : lam0 < ceilDiv N 2 := by
      have hceil_eq : ceilDiv N 2 = 2 ^ 41 := by decide
      have hltR : (lam0 : ℝ) < ((2 ^ 41 : ℕ) : ℝ) := by
        have hnum : 2 * ((N : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * 17)) < ((2 ^ 41 : ℕ) : ℝ) := by
          rw [hN_cast]; norm_num
        exact lt_of_le_of_lt hlam0_le hnum
      rw [hceil_eq]
      exact_mod_cast hltR
    exact lemma_C_2_whp_ennreal_cost_on_gen (μ := Measure.dirac ()) ℱ
      (c := 17) (cufDenom := 18) (D_dec := 2) (constCuf := 1) (constUf := 1)
      (n := N) (m := N) (Δ := 2) (lam := ceilDiv N 2) (d := d)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by omega)
      (by decide) (by decide) le_rfl hlam_gt MeasurableSet.univ
      (lamSeq := fun _ _ => 0) (R := fun _ _ => 0)
      (fun _ _ => measurable_const) (fun _ _ => Nat.zero_le _)
      (fun _ _ _ _ => le_rfl) (fun _ _ _ _ hlt => by have := one_le_smallDeltaLam0 17 N N 2; omega)
      (fun _ _ _ _ _ => rfl)
      (fun _ _ _ _ δ' hδ' A _ _ _ => by
        have hemp : A ∩ {_ω | ENNReal.ofReal ((1 + δ') * (2 * ((1 : ℕ) * (N : ℝ)))) ≤ (0 : ℝ≥0∞)} = ∅ := by
          ext ω
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
            not_and, not_le]
          intro _
          refine ENNReal.ofReal_pos.mpr ?_
          have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
          positivity
        rw [hemp, measureReal_empty]
        positivity)

end Vizing
