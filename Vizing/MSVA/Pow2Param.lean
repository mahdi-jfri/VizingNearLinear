module

public import Vizing.MSVA.ExpectedTime
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Power-of-Two MSVA Parameter and Markov Iteration Cutoff

This file defines the power-of-two truncation parameter `msvaPow2Param Δ = 2 ^ Nat.clog 2 (msvaParam Δ)`
used by the WordRAM MSVA program (so that each random length `ℓ' ∈ [ℓ, 2ℓ - 1]` costs a single
`rand` instruction) and proves the finite-counting Markov iteration cutoff (building on the
parameter-general Propositions C.5 and C.3 in `Vizing/MSVA/ExpectedTime.lean`):

* `msvaPow2Log Δ := Nat.clog 2 (msvaParam Δ)` and `msvaPow2Param Δ := 2 ^ msvaPow2Log Δ`.
* `msvaIterBound m lam := Nat.size ((2 * m) / lam) + 2` and `msvaIterCutoff m lam := 4 * msvaIterBound m lam`.
* `lemma_7_1_expected_iters_succ_le_size`: `E[T + 1 | φ] ≤ msvaIterBound m λ` for every
  `ℓ ≥ 35840 * Δ ^ 15` (`3 ≤ ℓ`, `Δ ≥ 1`, `λ ≥ 1`).
* `msvaMeasure_iterCount_ge_cutoff_le` and `runningInputs_card_msvaIterCutoff_le`: by Markov's
  inequality on `E[T + 1 | φ]`, `Pr[T ≥ msvaIterCutoff m λ] ≤ 1/4`, hence
  `4 * (runningInputs G κ φ ℓ (msvaIterCutoff m λ)).card ≤ 2 * λ * ℓ ^ (msvaIterCutoff m λ)`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Power-of-two MSVA truncation parameter -/

/-- Exponent `b = ⌈log₂ (msvaParam Δ)⌉` of the power-of-two MSVA truncation parameter. -/
def msvaPow2Log (Δ : ℕ) : ℕ := Nat.clog 2 (msvaParam Δ)

/-- Power-of-two MSVA truncation parameter `ℓ = 2 ^ ⌈log₂ (msvaParam Δ)⌉`, satisfying
`msvaParam Δ ≤ msvaPow2Param Δ < 2 * msvaParam Δ`. -/
def msvaPow2Param (Δ : ℕ) : ℕ := 2 ^ msvaPow2Log Δ

theorem three_le_msvaParam (Δ : ℕ) : 3 ≤ msvaParam Δ := le_max_left _ _

theorem msvaParam_le_msvaPow2Param (Δ : ℕ) : msvaParam Δ ≤ msvaPow2Param Δ :=
  Nat.le_pow_clog one_lt_two (msvaParam Δ)

theorem three_le_msvaPow2Param (Δ : ℕ) : 3 ≤ msvaPow2Param Δ :=
  le_trans (three_le_msvaParam Δ) (msvaParam_le_msvaPow2Param Δ)

theorem threshold_le_msvaPow2Param (Δ : ℕ) : 35840 * Δ ^ 15 ≤ msvaPow2Param Δ :=
  le_trans (le_max_right _ _) (msvaParam_le_msvaPow2Param Δ)

theorem msvaPow2Param_lt_two_mul (Δ : ℕ) : msvaPow2Param Δ < 2 * msvaParam Δ := by
  have h3 : 3 ≤ msvaParam Δ := three_le_msvaParam Δ
  have hpos : 0 < msvaPow2Log Δ := Nat.clog_pos one_lt_two (by omega)
  have hlt : 2 ^ (msvaPow2Log Δ - 1) < msvaParam Δ :=
    (Nat.lt_clog_iff_pow_lt one_lt_two).mp (by unfold msvaPow2Log at hpos ⊢; omega)
  have hpow : msvaPow2Param Δ = 2 * 2 ^ (msvaPow2Log Δ - 1) := by
    unfold msvaPow2Param
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  omega

theorem msvaPow2Param_le_two_mul (Δ : ℕ) : msvaPow2Param Δ ≤ 2 * msvaParam Δ :=
  le_of_lt (msvaPow2Param_lt_two_mul Δ)

theorem msvaPow2Param_le_mul_pow {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    msvaPow2Param Δ ≤ 71680 * Δ ^ 15 := by
  have hlt := msvaPow2Param_le_two_mul Δ
  have h1 : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ hΔ
  have hp : msvaParam Δ = 35840 * Δ ^ 15 := max_eq_right (by omega)
  rw [hp] at hlt
  omega

/-! ### Integer iteration bound and Markov cutoff -/

/-- Computable upper bound on `E[T + 1 | φ]`: `Nat.size ((2 * m) / λ) + 2`. -/
def msvaIterBound (m lam : ℕ) : ℕ := Nat.size ((2 * m) / lam) + 2

/-- Markov iteration cutoff `4 * (Nat.size ((2 * m) / λ) + 2)` achieving failure probability
at most `1 / 4` by Markov's inequality on `E[T + 1 | φ]`. Whereas `small-delta.tex:64-66`
truncates an attempt at twice its expected time (Markov failure at most `1 / 2`), we cut at four
times the expected number of iterations (Markov failure at most `1 / 4`) so that the uncolored-edge
sampling failure fits in the remaining `1 / 4` (not an error of the paper: the paper samples
exactly, whereas the WordRAM machine does not). -/
def msvaIterCutoff (m lam : ℕ) : ℕ := 4 * msvaIterBound m lam

theorem two_le_msvaIterBound (m lam : ℕ) : 2 ≤ msvaIterBound m lam := by
  unfold msvaIterBound; omega

theorem eight_le_msvaIterCutoff (m lam : ℕ) : 8 ≤ msvaIterCutoff m lam := by
  unfold msvaIterCutoff msvaIterBound; omega

private theorem one_le_Δ_of_uncolored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {φ : E → Option ℕ} {Δ : ℕ}
    (hΔ : ∀ z, G.deg z ≤ Δ) (hU : 1 ≤ (G.uncolored φ).card) : 1 ≤ Δ := by
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (G.uncolored φ).card)
  have he_mem : e ∈ G.edges := (EdgeGraph.mem_uncolored.mp he).1
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (G.ends e)
  have hx : x ∈ G.ends e := by rw [← hxy]; exact Sym2.mem_mk_left x y
  have hdeg_pos : 1 ≤ G.deg x := Finset.card_pos.mpr ⟨e, EdgeGraph.mem_incident.mpr ⟨he_mem, hx⟩⟩
  exact le_trans hdeg_pos (hΔ x)

/-- Upper bound `⌈log₂(2m / λ)⌉ ≤ Nat.size ((2 * m) / λ)` for `1 ≤ λ ≤ m`. -/
theorem ceil_log2_div_le_size {m lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ m) :
    Nat.ceil (Real.log ((2 * (m : ℝ)) / (lam : ℝ)) / Real.log 2) ≤ Nat.size ((2 * m) / lam) := by
  set q := (2 * m) / lam
  have hlam_pos : (0 : ℝ) < (lam : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq_lt : 2 * m < (q + 1) * lam := by
    have hdiv : lam * q + (2 * m) % lam = 2 * m := Nat.div_add_mod (2 * m) lam
    have hmod : (2 * m) % lam < lam := Nat.mod_lt (2 * m) (by omega : 0 < lam)
    have hmul : (q + 1) * lam = lam * q + lam := by ring
    omega
  have hq_lt_pow : q < 2 ^ Nat.size q := Nat.size_le.1 (le_refl (Nat.size q))
  have hq_pow : q + 1 ≤ 2 ^ Nat.size q := by omega
  have h2m_le : (2 * (m : ℝ)) / (lam : ℝ) ≤ (2 : ℝ) ^ Nat.size q := by
    rw [div_le_iff₀ hlam_pos]
    have h1 : (2 * m : ℝ) ≤ ((q + 1 : ℕ) : ℝ) * (lam : ℝ) := by
      exact_mod_cast le_of_lt hq_lt
    have h2 : ((q + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.size q := by exact_mod_cast hq_pow
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (le_of_lt hlam_pos))
  have hm_pos : (0 : ℝ) < 2 * (m : ℝ) / (lam : ℝ) := by
    have : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hlog_le : Real.log ((2 * (m : ℝ)) / (lam : ℝ)) / Real.log 2 ≤ (Nat.size q : ℝ) := by
    rw [div_le_iff₀ hlog2_pos]
    calc Real.log ((2 * (m : ℝ)) / (lam : ℝ))
        ≤ Real.log ((2 : ℝ) ^ Nat.size q) := Real.log_le_log hm_pos h2m_le
      _ = (Nat.size q : ℝ) * Real.log 2 := Real.log_pow 2 (Nat.size q)
  exact Nat.ceil_le.mpr hlog_le

/-- Expected `T + 1` bound for any `ℓ ≥ max 3 (35840 * Δ ^ 15)`:
`E[T + 1 | φ] ≤ Nat.size ((2 * m) / λ) + 2`. -/
theorem lemma_7_1_expected_iters_succ_le_size [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : msvaParam Δ ≤ ℓ) :
    ∫⁻ ω, ((msvaIterCount G κ φ ℓ ω).toENNReal + 1) ∂(msvaMeasure G φ ℓ) ≤
      (msvaIterBound G.edges.card (G.uncolored φ).card : ℝ≥0∞) := by
  have hℓ3 : 3 ≤ ℓ := le_trans (three_le_msvaParam Δ) hℓ
  have hℓ1 : 1 ≤ ℓ := by omega
  have : IsProbabilityMeasure (msvaMeasure G φ ℓ) := isProbabilityMeasure_msvaMeasure hU hℓ1
  have hΔ1 : 1 ≤ Δ := one_le_Δ_of_uncolored hΔ hU
  rw [lintegral_add_right _ measurable_const, lintegral_one, measure_univ]
  by_cases hΔ2 : 2 ≤ Δ
  · have hℓ_ge : 35840 * Δ ^ 15 ≤ ℓ := le_trans (le_max_right _ _) hℓ
    have hET := lemma_7_1_expected_iters hφ hκ hμ hΔ hκ_le hΔ2 hU hℓ_ge
    have hlam_le_m : (G.uncolored φ).card ≤ G.edges.card :=
      Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
    have hceil := ceil_log2_div_le_size hU hlam_le_m
    calc (∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂msvaMeasure G φ ℓ) + 1
        ≤ ENNReal.ofReal ((Nat.ceil (Real.log ((2 * (G.edges.card : ℝ)) /
            ((G.uncolored φ).card : ℝ)) / Real.log 2) : ℝ) + 1) + 1 := add_le_add hET le_rfl
      _ = ((Nat.ceil (Real.log ((2 * (G.edges.card : ℝ)) /
            ((G.uncolored φ).card : ℝ)) / Real.log 2) + 2 : ℕ) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast,
            ENNReal.ofReal_one, add_assoc]
          norm_cast
      _ ≤ (msvaIterBound G.edges.card (G.uncolored φ).card : ℝ≥0∞) := by
          exact_mod_cast (by unfold msvaIterBound; omega :
            Nat.ceil (Real.log ((2 * (G.edges.card : ℝ)) / ((G.uncolored φ).card : ℝ)) /
              Real.log 2) + 2 ≤ msvaIterBound G.edges.card (G.uncolored φ).card)
  · have hΔ_eq : Δ = 1 := by omega
    subst hΔ_eq
    have hae_zero : ∀ᵐ ω ∂(msvaMeasure G φ ℓ), msvaIterCount G κ φ ℓ ω = 0 := by
      filter_upwards [ae_validSampleSet hU hℓ1] with ω hω
      obtain ⟨he, hnone, hx⟩ := mem_orientedUncolored.mp hω.1
      obtain ⟨_, _, _, hdone, _, _⟩ :=
        msvaRun_done_of_maxDeg_one hφ hκ hμ hΔ he hnone hx hℓ1 (ω.2 0)
      have hnot1 : ¬ msvaRunningAt G κ φ ℓ ω 1 := by
        rintro ⟨hx', st, ds, hrun1⟩
        have hpre1 : prefixLengths ω.2 1 = [ω.2 0] := rfl
        rw [hpre1, hdone] at hrun1
        simp at hrun1
      have hle0 : msvaIterCount G κ φ ℓ ω ≤ 0 := by
        by_contra hgt
        have h1 : (1 : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω := by
          cases hT : msvaIterCount G κ φ ℓ ω with
          | top => exact le_top
          | coe m =>
            rw [hT] at hgt
            have : 0 < m := by
              by_contra hm; apply hgt; exact Nat.cast_le.mpr (by omega)
            exact Nat.cast_le.mpr this
        exact hnot1 ((msvaIterCount_ge_iff_of_mem hx 1).mp h1)
      exact nonpos_iff_eq_zero.mp hle0
    have hzero : ∫⁻ ω, (msvaIterCount G κ φ ℓ ω).toENNReal ∂msvaMeasure G φ ℓ = 0 := by
      have hae : (fun ω => (msvaIterCount G κ φ ℓ ω).toENNReal) =ᵐ[msvaMeasure G φ ℓ] fun _ => 0 :=
        hae_zero.mono fun ω h => by simp [h]
      rw [lintegral_congr_ae hae, lintegral_zero]
    rw [hzero, zero_add]
    have h2 : (1 : ℕ) ≤ msvaIterBound G.edges.card (G.uncolored φ).card := by
      unfold msvaIterBound; omega
    exact_mod_cast h2

/-- **Markov's inequality on `E[T + 1 | φ]`**: for any `ℓ ≥ msvaParam Δ`, with
`tMax = msvaIterCutoff m λ = 4 * (Nat.size ((2 * m) / λ) + 2)`,
`Pr[T ≥ tMax] ≤ 1 / 4`. -/
theorem msvaMeasure_iterCount_ge_cutoff_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : msvaParam Δ ≤ ℓ) :
    msvaMeasure G φ ℓ
      { ω | (msvaIterCutoff G.edges.card (G.uncolored φ).card : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } ≤
      (1 / 4 : ℝ≥0∞) := by
  set M := msvaIterBound G.edges.card (G.uncolored φ).card
  set tMax := msvaIterCutoff G.edges.card (G.uncolored φ).card
  have hM2 : 2 ≤ M := two_le_msvaIterBound _ _
  have hEt := lemma_7_1_expected_iters_succ_le_size hφ hκ hμ hΔ hκ_le hU hℓ
  let f : MSVASample V E → ℝ≥0∞ := fun ω => (msvaIterCount G κ φ ℓ ω).toENNReal + 1
  have hf_meas : Measurable f :=
    ((Measurable.of_discrete (f := ENat.toENNReal)).comp (measurable_msvaIterCount G κ φ ℓ)).add
      measurable_const
  have hmarkov := mul_meas_ge_le_lintegral (μ := msvaMeasure G φ ℓ) hf_meas (tMax : ℝ≥0∞)
  have hsub : { ω | (tMax : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } ⊆ { ω | (tMax : ℝ≥0∞) ≤ f ω } := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, f] at hω ⊢
    cases hT : msvaIterCount G κ φ ℓ ω with
    | top => simp
    | coe k =>
      rw [hT] at hω
      have hk : tMax ≤ k := Nat.cast_le.mp hω
      simp only [ENat.toENNReal_coe]
      exact_mod_cast (by omega : tMax ≤ k + 1)
  have hmul : (tMax : ℝ≥0∞) * msvaMeasure G φ ℓ { ω | (tMax : ℕ∞) ≤ msvaIterCount G κ φ ℓ ω } ≤
      (M : ℝ≥0∞) :=
    (mul_le_mul_right (measure_mono hsub) _).trans (hmarkov.trans hEt)
  have htMax_eq : (tMax : ℝ≥0∞) = 4 * (M : ℝ≥0∞) := by
    show ((4 * M : ℕ) : ℝ≥0∞) = 4 * (M : ℝ≥0∞); push_cast; rfl
  have htMax_pos : 0 < tMax := by
    show 0 < 4 * M; omega
  have htMax_ne0 : (tMax : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htMax_netop : (tMax : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top tMax
  rw [mul_comm] at hmul
  rw [← ENNReal.le_div_iff_mul_le (Or.inl htMax_ne0) (Or.inl htMax_netop)] at hmul
  refine hmul.trans ?_
  rw [htMax_eq, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)),
    mul_assoc, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top M),
    mul_one, one_div]

/-- **Finite-counting form of Markov's inequality on `E[T + 1 | φ]`**:
for any `ℓ ≥ msvaParam Δ`, at least `3 / 4` of all `2 * λ * ℓ ^ tMax` input tuples
`(e, x, ℓ₀, ..., ℓ_{tMax - 1})` finish before `tMax = msvaIterCutoff m λ` iterations
(equivalently, `4 * |ℐ^(tMax)| ≤ 2 * λ * ℓ ^ tMax`). -/
theorem runningInputs_card_msvaIterCutoff_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card)
    {ℓ : ℕ} (hℓ : msvaParam Δ ≤ ℓ) :
    4 * (runningInputs G κ φ ℓ (msvaIterCutoff G.edges.card (G.uncolored φ).card)).card ≤
      2 * (G.uncolored φ).card * ℓ ^ (msvaIterCutoff G.edges.card (G.uncolored φ).card) := by
  set tMax := msvaIterCutoff G.edges.card (G.uncolored φ).card
  have hℓ3 : 3 ≤ ℓ := le_trans (three_le_msvaParam Δ) hℓ
  have hle := msvaMeasure_iterCount_ge_cutoff_le hφ hκ hμ hΔ hκ_le hU hℓ
  rw [msvaMeasure_iterCount_ge_eq hU (by omega) tMax] at hle
  set num := (runningInputs G κ φ ℓ tMax).card
  set den := 2 * (G.uncolored φ).card * ℓ ^ tMax
  have hden_pos : 0 < den := by
    have hpow : 0 < ℓ ^ tMax := Nat.pow_pos (by omega)
    exact Nat.mul_pos (by omega) hpow
  have hden_ne0 : (den : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hden_netop : (den : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top den
  have h1 : (num : ℝ≥0∞) ≤ (1 / 4 : ℝ≥0∞) * (den : ℝ≥0∞) :=
    (ENNReal.div_le_iff_le_mul (Or.inl hden_ne0) (Or.inl hden_netop)).mp hle
  have h4 : (4 : ℝ≥0∞) * (num : ℝ≥0∞) ≤ (den : ℝ≥0∞) := by
    calc (4 : ℝ≥0∞) * (num : ℝ≥0∞)
        ≤ (4 : ℝ≥0∞) * ((1 / 4 : ℝ≥0∞) * (den : ℝ≥0∞)) := by gcongr
      _ = ((4 : ℝ≥0∞) * (1 / 4 : ℝ≥0∞)) * (den : ℝ≥0∞) := (mul_assoc _ _ _).symm
      _ = 1 * (den : ℝ≥0∞) := by
          rw [one_div, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
      _ = (den : ℝ≥0∞) := one_mul _
  exact_mod_cast h4

end Vizing.MSVA
