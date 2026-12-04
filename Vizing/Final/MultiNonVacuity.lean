module

public import Vizing.Final.ClosedModels
public import Vizing.Final.ProgramCompositions
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-vacuity of multigraph Section 10 interfaces and theorems (Lemma 10.2 & Lemma A.10)

This file verifies that all multigraph subroutine interfaces (`MultiEulerPartitionAlgo`,
`MultiConstructUFansAlgo`, `MultiColorUFansAlgo`), model theorems (`lemma_10_2_multi_model`,
`lemma_A_10_model`), and probabilistic tail / w.h.p. theorems (`lemma_10_2_multi_expect`,
`lemma_10_2_multi_tail`, `lemma_A_10_tail`, `lemma_A_10_whp_ennreal`) are simultaneously
satisfiable on a genuine loopless multigraph with parallel edges (`Fin 3`, `5` edges, `Δ = 4`,
`μ = 2`, `¬ IsSimple`):

* `multiConstructUFansAlgo_fin`: explicit `MultiConstructUFansAlgo V (Fin k)` for any `k ≤ 18`,
  extending `χ` to one uncolored edge via `multiVizingExtendEdge` (Lemma A.3 + `multiVizing`).
* `multi_interfaces_nonvacuous`: simultaneous witness combining `multiEulerPartitionAlgoOfModel`
  (`Vizing/Graph/EulerModel.lean`), `multiConstructUFansAlgo_fin 5`, and
  `multiColorUFansAlgoOfMulti8` (`Vizing/ColorUFans/`), running both `multiExtendTo` and
  `multiEulerColor` on a 3-vertex, 5-edge loopless multigraph with parallel edges (`Δ = 4, μ = 2`,
  exercising the recursive `Δ ≥ 3` branch of `multiEulerColor`).
* `lemma_10_2_multi_tail_nonvacuous` and `lemma_A_10_whp_ennreal_nonvacuous`: simultaneous
  satisfiability of the probabilistic hypotheses of `lemma_10_2_multi_tail` and
  `lemma_A_10_whp_ennreal` on `(Unit, Measure.dirac ())` with multigraph parameters
  (`n = 3, m = 5, Δ = 4`).
* `theorem_1_1_closed_whp_nonvacuous`, `lemma_A_10_closed_nonvacuous`, and
  `program_compositions_nonvacuous`: non-vacuity checks of the closed compositions
  (`vizingMainClosed`, `theorem_1_1_closed_whp`, `lemma_A_10_closed_model` with positive `B = 100`)
  and the `ℝ≥0∞`-cost program compositions (`lemma_A_10_whp_ennreal_cost`,
  `theorem_1_1_whp_ennreal_cost`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace Vizing

section MultiConstructFin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Explicit `MultiConstructUFansAlgo V (Fin k)` (for `k ≤ 18`) extending `χ` to one uncolored
edge via `multiVizingExtendEdge` (Lemma A.3 + multigraph Vizing chain). Since `m ≤ k ≤ 18`,
`⌈λ / 18⌉ ≤ 1`. -/
noncomputable def multiConstructUFansAlgo_fin (k : ℕ) (hk : k ≤ 18) :
    MultiConstructUFansAlgo V (Fin k) where
  cufDenom := 18
  cufDenom_pos := by omega
  constCuf := 14
  constCuf_pos := by omega
  run G χ :=
    if h : (G.uncolored χ).Nonempty then
      let res := multiVizingExtendEdge G χ h.choose
      (res.1, ∅, res.2)
    else
      (χ, ∅, 1)
  spec G χ hχ := by
    have hm_le : G.edges.card ≤ 18 := by
      have h1 : G.edges.card ≤ (Finset.univ : Finset (Fin k)).card :=
        Finset.card_le_card (Finset.subset_univ _)
      have h2 : (Finset.univ : Finset (Fin k)).card = k := by simp
      omega
    have hlam_le : (G.uncolored χ).card ≤ 18 := le_trans (G.card_uncolored_le_card_edges χ) hm_le
    by_cases hne : (G.uncolored χ).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne)]
      dsimp only
      have hv := multiVizingExtendEdge_spec hχ hne.choose_spec
      have hsep : G.IsSeparable (G.maxDeg + G.maxMult)
          (multiVizingExtendEdge G χ hne.choose).1 ∅ :=
        ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      have hfans : IsUFanOnly (∅ : Finset (UComponent V (Fin k))) := fun _ h => by simp at h
      have hlam_pos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr hne
      have hceil1 : ceilDiv (G.uncolored χ).card 18 = 1 := by
        apply Nat.le_antisymm
        · exact (ceilDiv_le_iff (by omega : 1 ≤ 18)).mpr (by omega)
        · exact ceilDiv_pos hlam_pos (by omega)
      refine ⟨hv.1.1, by omega, hsep, hfans, Or.inl (by omega), ?_⟩
      have hsteps := hv.2.2.2.1
      omega
    · rw [dite_eq_right_of_eq_false (eq_false hne)]
      dsimp only
      have hlam0 : (G.uncolored χ).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
      have hsep : G.IsSeparable (G.maxDeg + G.maxMult) χ ∅ :=
        ⟨fun _ h => by simp at h, fun _ h => by simp at h, fun _ _ h => by simp at h⟩
      have hfans : IsUFanOnly (∅ : Finset (UComponent V (Fin k))) := fun _ h => by simp at h
      refine ⟨hχ, le_rfl, hsep, hfans, Or.inl (by simp [hlam0]), by omega⟩

end MultiConstructFin

/-- **Simultaneous non-vacuity of all multigraph Section 10 interfaces and models on a loopless
multigraph with parallel edges (`Δ = 4`, `μ = 2`, `m = 5`, `¬ IsSimple`):**
uses the real `multiEulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`),
`multiColorUFansAlgoOfMulti8` (`Vizing/ColorUFans/`), and `multiConstructUFansAlgo_fin 5`,
exercising both `multiExtendTo` (`lemma_10_2_multi_model`) and the recursive `Δ ≥ 3` branch of
`multiEulerColor` (`lemma_A_10_model`). -/
theorem multi_interfaces_nonvacuous :
    ∃ (ep : MultiEulerPartitionAlgo (Fin 3) (Fin 5))
      (cuf : MultiConstructUFansAlgo (Fin 3) (Fin 5))
      (col : MultiColorUFansAlgo (Fin 3) (Fin 5))
      (c : col.Choice),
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
      ¬ G.IsSimple ∧
      G.maxDeg = 4 ∧
      G.maxMult = 2 ∧
      (let ext := multiExtendTo cuf col (fun _ => c) G (fun _ => none) 1
       G.IsPartialColoring (G.maxDeg + G.maxMult) ext.coloring ∧
       (G.uncolored ext.coloring).card ≤ 1) ∧
      (let res := multiEulerColor ep cuf col (fun _ _ => c) G
       G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
       (G.uncolored res.coloring).card ≤ ceilDiv G.edges.card G.maxDeg ∧
       res.subproblems ≠ []) := by
  let ep : MultiEulerPartitionAlgo (Fin 3) (Fin 5) := multiEulerPartitionAlgoOfModel
  let cuf : MultiConstructUFansAlgo (Fin 3) (Fin 5) := multiConstructUFansAlgo_fin 5 (by omega)
  let col : MultiColorUFansAlgo (Fin 3) (Fin 5) := multiColorUFansAlgoOfMulti8
  let c : col.Choice := (100, fun _ => 0)
  refine ⟨ep, cuf, col, c, ?_⟩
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
  have hmaxD : G.maxDeg = 4 := by decide
  have hmaxM : G.maxMult = 2 := by decide
  have hχ0 : G.IsPartialColoring (G.maxDeg + G.maxMult) (fun _ => none) :=
    ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩
  have hext := lemma_10_2_multi_model cuf col (fun _ => c) hχ0 (lam0 := 1) le_rfl
  have heul := lemma_A_10_model ep cuf col (fun _ _ => c) G
  have hrec := heul.2.2.2 (by omega : 3 ≤ G.maxDeg)
  exact ⟨hnot_simp, hmaxD, hmaxM, ⟨hext.1, hext.2.1⟩, ⟨heul.1, heul.2.1, hrec.2.2.1⟩⟩

/-- **Non-vacuity of `lemma_10_2_multi_tail`:** all hypotheses hold simultaneously on
`(Unit, Measure.dirac ())` with multigraph parameters (`m = 5, Δ = 4, lam = 5, lam0 = 1`). -/
theorem lemma_10_2_multi_tail_nonvacuous :
    ∀ δ : ℝ, 0 < δ →
      let T₀ := extendToT0Gen 18 18 14 6250 5 4 5 1
      let Cext := extendToConstGen 18 18 14 6250
      (Measure.dirac () : Measure Unit).real
        {_ω | (1 + δ) * (2 * T₀) ≤
          extendToDetBound 18 14 5 4 5 1 +
            ∑ _j ∈ Finset.range (extendToMaxIters 18 5 1), (0 : ℝ)} ≤
        Real.exp (-(δ * (1 : ℝ) / 200)) ∧
      T₀ ≤ (Cext : ℝ) * ((5 : ℝ) * (Real.log ((5 : ℝ) / (1 : ℝ)) + 1) + (4 : ℝ) * (5 : ℝ)) := by
  intro δ hδ
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  simpa using lemma_10_2_multi_tail (μ := Measure.dirac ()) ℱ
    (cufDenom := 18) (D_dec := 18) (constCuf := 14) (constUf := 6250)
    (m := 5) (Δ := 4) (lam := 5) (lam0 := 1)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (lamSeq := fun j _ => if j = 0 then 5 else 1) (R := fun _ _ => (0 : ℝ))
    (fun _ _ => measurable_const)
    (fun _ => le_rfl)
    (fun j _ _ => by cases j <;> simp)
    (fun j _ _ hlt => by
      cases j with
      | zero =>
        simp only [Nat.zero_add, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.cast_ofNat]
        unfold extendDecay; norm_num
      | succ k => simp at hlt)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ δ' hδ' A _ _ => by
      have hT : (0 : ℝ) < (1 + δ') * (2 * (((6250 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))) := by positivity
      have hemp : A ∩ {ω : Unit | (1 + δ') * (2 * (((6250 : ℕ) : ℝ) * ((5 : ℕ) : ℝ))) ≤ (0 : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]; intro _; exact hT
      rw [hemp]; simp [measureReal_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    hδ

/-- **Non-vacuity of `lemma_A_10_whp_ennreal`:** all hypotheses hold simultaneously on
`(Unit, Measure.dirac ())` with genuine multigraph parameters (`n = 3 < 4`, `m = 5`, `Δ = 4`,
`n ≤ 2 m`). -/
theorem lemma_A_10_whp_ennreal_nonvacuous :
    ∀ d : ℕ,
      1 - (((max 3 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
        (Measure.dirac () : Measure Unit)
          {_ω | (0 : ℝ) + ∑ _i : Fin 1, (0 : ℝ) ≤
            ((3204 * 1000 * (d + 2) : ℕ) : ℝ) * ((5 * (Nat.log 2 4 + 1) + 1 : ℕ) : ℝ)} := by
  intro d
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) := Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  exact lemma_A_10_whp_ennreal (μ := Measure.dirac ()) ℱ (k := 1)
    (C_eul := 1000) (C4 := 1) (n := 3) (m := 5) (Δ := 4) (d := d)
    (by omega) (by omega) (by omega) (by omega) (Tdet := 0) le_rfl
    (X := fun _ _ => (0 : ℝ)) (α := fun _ => (5 : ℝ)) (β := fun _ => (1 : ℝ) / 100)
    (fun _ => measurable_const)
    (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun _ => by norm_num)
    (fun _ δ' hδ' A _ => by
      have hpos : (0 : ℝ) < (1 + δ') * 5 := by positivity
      have hemp : A ∩ {ω : Unit | (1 + δ') * 5 ≤ (0 : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]; intro _; exact hpos
      rw [hemp]; simp [measureReal_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (by
      unfold eulerT0
      have hlog4 : Real.log (4 : ℝ) / Real.log 2 = 2 := by
        have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
        rw [h4, Real.log_pow]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        push_cast; field_simp [hlog2]
      simp [hlog4]; norm_num)

/-- **Non-vacuity of `theorem_1_1_closed_model` and `theorem_1_1_closed_whp`:**
all hypotheses of the closed Theorem 1.1 model and w.h.p. composition (with no interface
parameter) hold simultaneously on a concrete simple graph (`K₄`, `n = 4, m = 6, Δ = 3`) and
`(Unit, Measure.dirac ())`. -/
theorem theorem_1_1_closed_whp_nonvacuous :
    ∀ d : ℕ, ∃ _K : ℕ,
      1 - (((max 4 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        (Measure.dirac () : Measure Unit) Set.univ := by
  let G : EdgeGraph (Fin 4) (Fin 6) :=
    { edges := Finset.univ
      ends := fun i =>
        match i.val with
        | 0 => s((0 : Fin 4), 1)
        | 1 => s((0 : Fin 4), 2)
        | 2 => s((0 : Fin 4), 3)
        | 3 => s((1 : Fin 4), 2)
        | 4 => s((1 : Fin 4), 3)
        | _ => s((2 : Fin 4), 3)
      loopless := fun i _ => by fin_cases i <;> decide }
  have hsimp : G.IsSimple := by
    intro i _ j _ hij
    fin_cases i <;> fin_cases j <;> simp_all [G]
  have hmaxD : G.maxDeg = 3 := by decide
  have hm : G.edges.card = 6 := by decide
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  have hclosed := theorem_1_1_closed_whp (ι := Unit) (Ω := Unit) (μ := Measure.dirac ())
    (V := fun _ => Fin 4) (E := fun _ => Fin 6) (G := fun _ => G) (fun _ => hsimp)
    (Target := fun _ _ => Set.univ) (BadDict := fun _ _ => ∅) (K_dict := fun _ => 1)
    (fun _ _ => by simp)
    (ℱ_eul := fun _ => ℱ) (k_eul := fun _ => 1) (Tdet_eul := fun _ => 0)
    (X_eul := fun _ _ _ => (0 : ℝ))
    (α_eul := fun _ _ => (closedC4 : ℝ) * 6)
    (β_eul := fun _ _ => (2 : ℝ) / 200)
    (fun _ => le_rfl)
    (fun _ _ => measurable_const)
    (fun _ _ => by
      have hC4 : 1 ≤ closedC4 := eulerConstC4_pos (by unfold closedDDec; omega)
      positivity)
    (fun _ _ => by norm_num)
    (fun _ _ _ => by
      rw [hmaxD]
      have hC4 : (0 : ℝ) < (closedC4 : ℝ) := by
        exact_mod_cast (eulerConstC4_pos (by unfold closedDDec; omega) : 1 ≤ closedC4)
      have h1 : (2 : ℝ) / 200 / (2 * ((closedC4 : ℝ) * 6)) = 1 / (1200 * (closedC4 : ℝ)) := by
        field_simp [hC4.ne']; ring
      have h2 : 1 / (400 * (closedC4 : ℝ) * (3 : ℝ)) = 1 / (1200 * (closedC4 : ℝ)) := by ring
      push_cast; rw [h1, h2])
    (fun _ _ _ δ' hδ' A _ => by
      have hC4 : 1 ≤ closedC4 := eulerConstC4_pos (by unfold closedDDec; omega)
      have hpos : (0 : ℝ) < (1 + δ') * ((closedC4 : ℝ) * 6) := by positivity
      have hemp : A ∩ {ω : Unit | (1 + δ') * ((closedC4 : ℝ) * 6) ≤ (0 : ℝ)} = ∅ := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_le]; intro _; exact hpos
      rw [hemp]; simp [measureReal_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
    (fun _ _ => by
      have hD3 : eulerExactDepth 3 = 1 := by decide
      have hdet : (0 : ℝ) ≤ ((6 * eulerNodeConst 1 : ℕ) : ℝ) * (eulerExactDepth 3 : ℝ) * (6 : ℝ) := by
        positivity
      have hSα : (∑ _i : Fin 1, (closedC4 : ℝ) * 6) ≤
          (closedC4 : ℝ) * (eulerExactDepth 3 : ℝ) * (6 : ℝ) := by
        simp [hD3]
      have hSrat : 2 * (∑ _i : Fin 1, ((closedC4 : ℝ) * 6) / ((2 : ℝ) / 200)) ≤
          1200 * (closedC4 : ℝ) * (eulerExactDepth 3 : ℝ) * (6 : ℝ) := by
        simp [hD3]; linarith
      rw [hmaxD, hm]
      exact eulerT0_le_const_mul_log2 (D_dec := closedDDec) (constEuler := 1) (constCuf := 390)
        (constAct := 10) (constIter := 780) (constSucc := 2) (by omega : 3 ≤ 3)
        hdet hSα hSrat)
    (lam_after := fun _ => 0) (fun _ => Nat.zero_le _)
    (ℱ_wrap := fun _ => ℱ) (lamSeq := fun _ _ _ => 0) (R_wrap := fun _ _ _ => 0)
    (fun _ _ _ => measurable_const) (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
    (fun _ _ _ _ h => absurd h (by omega))
    (fun _ _ _ _ _ => rfl)
    (fun _ _ hgt => absurd hgt (by omega))
    (fun _ _ _ _ _ => trivial)
    (fun _ _ _ _ _ _ => trivial)
  intro d
  obtain ⟨K, hK⟩ := hclosed d
  exact ⟨K, hK ()⟩

/-- **Non-vacuity of `lemma_A_10_closed_model` (with ZERO interface parameters and positive
choice-stream horizon `B = 100`):**
runs `multiEulerColorClosed` (`multiEulerPartitionAlgoOfModel` + `multiConstructUFansAlgoOfMulti7`
+ `multiColorUFansAlgoOfMulti8`) on the 5-edge loopless multigraph (`Δ = 4, μ = 2, ¬ IsSimple`)
using positive `B = 100` so `seqRunDriven` executes choice-driven `colorUFansSeqStepK` steps. -/
theorem lemma_A_10_closed_nonvacuous :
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
    let res := multiEulerColorClosed (fun _ _ => (100, fun _ => 0)) G
    G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv G.edges.card G.maxDeg ∧
    res.subproblems ≠ [] := by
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
  have hmaxD : G.maxDeg = 4 := by decide
  have h := lemma_A_10_closed_model (fun _ _ => (100, fun _ => 0)) G
  exact ⟨h.1, h.2.1, (h.2.2.2 (by omega)).2.2.1⟩

/-- **Non-vacuity of the `ℝ≥0∞`-cost program compositions (`lemma_A_10_whp_ennreal_cost` and
`theorem_1_1_whp_ennreal_cost`):**
all hypotheses hold simultaneously on `(Unit, Measure.dirac ())` with arbitrary program constants
and `ℝ≥0∞`-valued runtimes (and without dummy `k_eul` on `Δ ≤ 2` graphs). -/
theorem program_compositions_nonvacuous :
    (∀ d : ℕ,
      1 - (((max 3 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
        (Measure.dirac () : Measure Unit)
          {_ω | ENNReal.ofReal (0 : ℝ) + ∑ _i : Fin 1, (0 : ℝ≥0∞) ≤
            ENNReal.ofReal (((3204 * 1000 * (d + 2) : ℕ) : ℝ) *
              ((5 * (Nat.log 2 4 + 1) + 1 : ℕ) : ℝ))}) ∧
    (∀ d : ℕ, ∃ _K : ℕ,
      1 - (((max 3 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        (Measure.dirac () : Measure Unit) Set.univ) := by
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) :=
    Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl
  refine ⟨fun d => ?_, ?_⟩
  · exact lemma_A_10_whp_ennreal_cost (μ := Measure.dirac ()) ℱ (k := 1)
      (C_eul := 1000) (C4 := 1) (n := 3) (m := 5) (Δ := 4) (d := d)
      (by omega) (by omega) (by omega) (by omega) (Tdet := 0) le_rfl
      (X := fun _ _ => (0 : ℝ≥0∞)) (α := fun _ => (5 : ℝ)) (β := fun _ => (1 : ℝ) / 100)
      (fun _ => measurable_const)
      (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun _ => by norm_num)
      (fun _ δ' hδ' A _ => by
        have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((1 + δ') * 5) :=
          ENNReal.ofReal_pos.mpr (by positivity)
        have hemp : A ∩ {ω : Unit | ENNReal.ofReal ((1 + δ') * 5) ≤ (0 : ℝ≥0∞)} = ∅ := by
          ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
            iff_false, not_and, not_le]; intro _; exact hpos
        rw [hemp]; simp [measureReal_def]; exact mul_nonneg ENNReal.toReal_nonneg (Real.exp_pos _).le)
      (by
        unfold eulerT0
        have hlog4 : Real.log (4 : ℝ) / Real.log 2 = 2 := by
          have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
          rw [h4, Real.log_pow]
          have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
          push_cast; field_simp [hlog2]
        simp [hlog4]; norm_num)
  · -- Base-case graph (`Δ = 2 ≤ 2`, 2-edge star on `Fin 3`): no dummy `k_eul` needed!
    let G : EdgeGraph (Fin 3) (Fin 2) :=
      { edges := Finset.univ
        ends := fun i => if i = 0 then s((0 : Fin 3), 1) else s((0 : Fin 3), 2)
        loopless := fun i _ => by fin_cases i <;> decide }
    have hsimp : G.IsSimple := by
      intro i _ j _ hij; fin_cases i <;> fin_cases j <;> simp_all [G]
    have hmaxD : G.maxDeg = 2 := by decide
    have hth := theorem_1_1_whp_ennreal_cost (ι := Unit) (Ω := Unit) (μ := Measure.dirac ())
      (V := fun _ => Fin 3) (E := fun _ => Fin 2) (G := fun _ => G) (fun _ => hsimp)
      (C4 := 10) (C_eul := 100) (D_dec := 100) (constCuf := 50) (constUf := 500) (constP2 := 200)
      (by omega) (by omega) (by omega)
      (Target := fun _ _ => Set.univ) (BadDict := fun _ _ => ∅) (K_dict := fun _ => 1)
      (fun _ _ => by simp)
      (ℱ_eul := fun _ h => absurd h (by omega))
      (k_eul := fun _ h => absurd h (by omega))
      (hk_pos := fun _ h => absurd h (by omega))
      (Tdet_eul := fun _ h => absurd h (by omega))
      (X_eul := fun _ h => absurd h (by omega))
      (α_eul := fun _ h => absurd h (by omega))
      (β_eul := fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (fun _ h => absurd h (by omega))
      (lam_after := fun _ => 0) (fun _ => Nat.zero_le _)
      (ℱ_wrap := fun _ => ℱ) (lamSeq := fun _ _ _ => 0) (R_wrap := fun _ _ _ => 0)
      (fun _ _ _ => measurable_const) (fun _ _ => le_rfl) (fun _ _ _ _ => le_rfl)
      (fun _ _ _ _ h => absurd h (by omega))
      (fun _ _ _ _ _ => rfl)
      (fun _ h => absurd h (by omega))
      (fun _ _ _ _ _ => trivial)
      (fun _ _ h => absurd h (by omega))
    intro d
    obtain ⟨K, hK⟩ := hth d
    exact ⟨K, hK ()⟩

end Vizing
