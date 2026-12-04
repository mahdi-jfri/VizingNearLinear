module

public import Vizing.ColorUFans.MultiSeqProb
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph `Color-U-Fans`: Multigraph Lemma 10.1 and Lemma A.8

This file proves Multigraph Lemma 10.1 (`logn.tex:29-55`, via binomial stochastic domination and
a binomial tail bound) and Lemma A.8
(`vizing-for-multi.tex:91-96`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), building
on `Vizing.ColorUFans.MultiSeqProb` and `Vizing.Prob.Binomial`:

* **`lemma_10_1_multi`** (general `(Δ, κ)` form) and **`lemma_10_1_multi_exact`** (specialized to
  `κ = G.maxDeg + G.maxMult`): almost-sure termination with `ExtendsTo κ χ₀ χ' C` and
  `λ ≤ 864 * |C|` (`Ω(λ)` newly colored edges), expectation bound `𝔼[T] ≤ T₀ = 6250 * m = O(m)`
  (via `tsum_lt_le_of_setIntegral`), and exponential tail bound
  `Pr[T ≥ (1 + δ) · 2 T₀] ≤ exp(-δ λ / 100)` (via `Vizing.lemma_10_1_tail_prefix`).
* **`lemma_A_8`**: high-probability `O(m log n)`-time statement of Lemma A.8 (`vizing-for-multi.tex:91-93`)
  at `κ = G.maxDeg + G.maxMult`, derived directly from `lemma_10_1_multi_exact`.
* **`multi_colorUFans_hypotheses_satisfiable`**: non-vacuity witness on a loopless multigraph
  with parallel edges (`Δ = 3`, `μ = 2`, `κ = 5`) and an explicit probability space.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal BigOperators ProbabilityTheory

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- **Multigraph Lemma 10.1 (general `(Δ, κ)` form)** (`logn.tex:29-55`; Appendix A, Lemma A.8):
Given any loopless multigraph `G` with `m = G.edges.card`, parameters `(Δ, κ)` with
`G.maxDeg ≤ Δ`, `Δ ≤ κ ≤ 2 * Δ` (e.g. `κ = Δ + μ` with `μ ≤ Δ`), a partial `κ`-edge coloring `χ₀`,
a separable collection `U₀` of `λ = U₀.card ≥ 1` u-fans, and a uniform adapted choice process
`choice`, the sequential execution of `Color-U-Fans` satisfies (with `T₀ := 6250 * m = O(m)`):
1. **Almost sure termination:** `P {ω | stopTime ω = ⊤} = 0`.
2. **Deterministic progress on every terminating outcome:** extends `χ₀` to `C ⊆ G.uncolored χ₀`
   with `U₀.card ≤ 864 * C.card` (`⌈λ / 864⌉ = Ω(λ)` newly colored edges).
3. **Expectation bound:** `∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal (6250 * m)`.
4. **Exponential tail bound** (via binomial stochastic domination + `Vizing.lemma_10_1_tail_prefix`):
   for every `δ > 0`,
   `P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * (6250 * m))) ≤ totalSteps ω} ≤ exp(-δ * λ / 100)`.

Departure from the paper: The underlying sequential `Color-U-Fans` model inherits the small-`λ`
outer guard `lam0 ≤ 2 * |U|` in Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in
Algorithm 7 (`primeUFansStepK`), and the merge-blocking repair in Algorithm 8 (`activateUFansStepK`,
with `⌈μ / 3⌉` in Lemma 8.9); Lemma 10.1's asymptotic statement and tail bound hold unchanged. See
`corrections/paper.md`, "Claim 8.2 and Lemma 8.8", "`Prime-U-Fans`", and
"`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_10_1_multi [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hdeg : G.maxDeg ≤ Δ) (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparableUFans κ χ₀ U₀) (hlam : 1 ≤ U₀.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω).active Δ U₀.card →
      choice i ω ∈
        (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : ColorUFansSeqState V E,
      st.active Δ U₀.card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω = st} ∩
        {ω | choice i ω ∈ S}) * (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω = st}) *
        (S.card : ℝ)) :
    let state := G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let stopTime := G.colorUFansSeqStopTime Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
    let T₀ : ℝ := 6250 * (G.edges.card : ℝ)
    P {ω | stopTime ω = ⊤} = 0 ∧
    (∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active Δ U₀.card),
      let st := state (Nat.find h) ω
      G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      U₀.card ≤ 864 * st.colored.card) ∧
    ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ ∧
    ∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-δ * (U₀.card : ℝ) / 100) := by
  classical
  have hΔ : 2 ≤ Δ := le_trans (hU₀.two_le_maxDeg (Finset.card_pos.mp (by omega))) hdeg
  have hm : 2 * U₀.card ≤ G.edges.card := hU₀.two_mul_card_le
  set state := G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set X := G.colorUFansSeqSuccAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set stopTime := G.colorUFansSeqStopTime Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set totalSteps := G.colorUFansSeqTotalSteps Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set T₀ : ℝ := 6250 * (G.edges.card : ℝ)
  have hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1 := fun i ω => by
    dsimp only [X, colorUFansSeqSuccAt]; split_ifs <;> simp
  have hcond : ∀ i A, MeasurableSet[ℱ i] A → P.real A * (1 / 4 : ℝ) ≤ ∫ ω in A, X i ω ∂P :=
    fun i A hA => colorUFansSeq_cond_succ_ge_quarter hΔ hdeg hΔκ hκ2Δ pickColors hpcol
      pickFan hpick hχ₀ hU₀ hlam ℱ hvalid hstate_meas hX_meas hunif i A hA
  -- Monotonicity of inactivity: once inactive at `k`, stays inactive for all `j ≥ k`.
  have hstay_inact : ∀ ω k, ¬ (state k ω).active Δ U₀.card →
      ∀ j, k ≤ j → ¬ (state j ω).active Δ U₀.card := by
    intro ω k hk j hkj
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
    clear hkj
    induction d with
    | zero => simpa using hk
    | succ d ih =>
      have hinv := (colorUFansSeqStateAt_mem_reachable_and_inv hΔ hdeg hΔκ hκ2Δ pickColors hpcol
        pickFan hpick hχ₀ hU₀ hlam hvalid (k + d) ω).2
      have hsp := colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick hinv
      have hnoop := (hsp.2 ih).2.2.2.2 (choice (k + d) ω)
      show ¬ (G.colorUFansSeqStepK Δ κ U₀.card pickColors pickFan hpick
        (state (k + d) ω) (choice (k + d) ω)).1.active Δ U₀.card
      rw [hnoop]; exact ih
  -- Characterization of `(N : ℕ∞) < stopTime ω`: iff `(state N ω).active Δ U₀.card`.
  have hstop_gt_iff : ∀ ω (N : ℕ), (N : ℕ∞) < stopTime ω ↔ (state N ω).active Δ U₀.card := by
    intro ω N
    constructor
    · intro hlt
      by_contra hnot
      have hle : stopTime ω ≤ (N : ℕ∞) := iInf₂_le N hnot
      exact not_lt_of_ge hle hlt
    · intro hact
      by_cases hex : ∃ k : ℕ, ¬ (state k ω).active Δ U₀.card
      · have hle : ∀ k : ℕ, ¬ (state k ω).active Δ U₀.card → N < k := fun k hk => by
          by_contra hge
          exact hstay_inact ω k hk N (by omega) hact
        have hfind_gt : N < Nat.find hex := hle _ (Nat.find_spec hex)
        have hstop_eq : stopTime ω = (Nat.find hex : ℕ∞) := by
          apply le_antisymm
          · exact iInf₂_le (Nat.find hex) (Nat.find_spec hex)
          · refine le_iInf₂ fun k hk => ?_
            exact_mod_cast Nat.find_min' hex hk
        rw [hstop_eq]
        exact_mod_cast hfind_gt
      · push Not at hex
        have htop : stopTime ω = ⊤ :=
          top_unique (le_iInf fun k => le_iInf fun hk => absurd (hex k) hk)
        rw [htop]
        exact WithTop.coe_lt_top N
  -- Active at `N` implies `∑_{i < N} X i ω < U₀.card`.
  have hact_sum_lt : ∀ ω (N : ℕ), (state N ω).active Δ U₀.card →
      ∑ i ∈ Finset.range N, X i ω < (U₀.card : ℝ) := by
    intro ω N hact
    have hinit := colorUFansSeqInit_invK hΔ pickColors hpcol hχ₀ hU₀ hlam
    obtain ⟨hst, hsum, hvalL⟩ := colorUFansSeqStateAt_eq_runK G Δ κ U₀.card pickColors
      pickFan hpick χ₀ U₀ choice hvalid N ω
    have hrun := colorUFansSeqRun_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick
      hinit hvalL
    dsimp only [state] at hact
    rw [hst] at hact
    have hlt := (hrun.2.2.1 hact).2
    simp only [colorUFansSeqInit, Nat.zero_add] at hlt
    rw [hsum]
    exact_mod_cast hlt
  -- Measurability of `{ω | (N : ℕ∞) < stopTime ω}` (as finite union over active reachable states).
  have hact_meas : ∀ N : ℕ, MeasurableSet[m₀] {ω | (state N ω).active Δ U₀.card} := by
    intro N
    have heq : {ω | (state N ω).active Δ U₀.card} =
        ⋃ st ∈ (G.reachableSeqStates Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ N).filter
          (fun st => st.active Δ U₀.card), {ω | state N ω = st} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter]
      constructor
      · intro hact
        exact ⟨state N ω,
          ⟨(colorUFansSeqStateAt_mem_reachable_and_inv hΔ hdeg hΔκ hκ2Δ pickColors hpcol
            pickFan hpick hχ₀ hU₀ hlam hvalid N ω).1, hact⟩, rfl⟩
      · rintro ⟨st, ⟨_, hact⟩, hst⟩; rwa [hst]
    rw [heq]
    exact Finset.measurableSet_biUnion _ fun st _ => ℱ.le N _ (hstate_meas N st)
  -- Pointwise total steps bound: `totalSteps ω ≤ 10 * m + (stopTime ω) * (780 * (m / U₀.card))`.
  have hsteps_le : ∀ ω, totalSteps ω ≤
      ((10 * G.edges.card : ℕ) : ℝ≥0∞) +
        (stopTime ω : ℝ≥0∞) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞) := by
    intro ω
    dsimp only [totalSteps, colorUFansSeqTotalSteps]
    by_cases hex : ∃ k : ℕ, ¬ (state k ω).active Δ U₀.card
    · rw [dite_eq_left_of_eq_true (eq_true hex)]
      set k := Nat.find hex
      have hstop_eq : stopTime ω = (k : ℕ∞) := by
        apply le_antisymm
        · exact iInf₂_le k (Nat.find_spec hex)
        · refine le_iInf₂ fun j hj => ?_
          exact_mod_cast Nat.find_min' hex hj
      rw [hstop_eq]
      have hinit := colorUFansSeqInit_invK hΔ pickColors hpcol hχ₀ hU₀ hlam
      obtain ⟨hst, _, hvalL⟩ := colorUFansSeqStateAt_eq_runK G Δ κ U₀.card pickColors
        pickFan hpick χ₀ U₀ choice hvalid k ω
      have hrun := colorUFansSeqRun_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick
        hinit hvalL
      have hst_bound := (hrun.2.2.2.2 (by
        have hspec := Nat.find_spec hex
        dsimp only [state] at hspec
        rwa [hst] at hspec)).2.2
      rw [← hst] at hst_bound
      simp only [colorUFansSeqInit, Nat.add_zero, List.length_map, List.length_range] at hst_bound
      have hcast : (((G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice k ω).detSteps +
          (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice k ω).primeSteps : ℕ) : ℝ≥0∞) ≤
          ((10 * G.edges.card + k * (780 * (G.edges.card / U₀.card)) : ℕ) : ℝ≥0∞) := by
        exact_mod_cast hst_bound
      simpa only [Nat.cast_add, Nat.cast_mul, ENat.toENNReal_coe] using hcast
    · rw [dite_eq_right_of_eq_false (eq_false hex)]
      have htop : stopTime ω = ⊤ :=
        top_unique (le_iInf fun k => le_iInf fun hk => absurd ⟨k, hk⟩ hex)
      have hpos : 0 < 780 * (G.edges.card / U₀.card) := by
        have h2 : 2 ≤ G.edges.card / U₀.card := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      rw [htop, ENat.toENNReal_top, ENNReal.top_mul (by exact_mod_cast hpos.ne'), add_top]
  -- Expected stopping time `∫⁻ ω, stopTime ω ∂P ≤ 4 * U₀.card` via Tonelli + `tsum_lt_le_of_setIntegral`.
  have hE_stop : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P ≤ ENNReal.ofReal (4 * (U₀.card : ℝ)) := by
    have hpt : ∀ ω, (stopTime ω : ℝ≥0∞) =
        ∑' N : ℕ, ({ω | (N : ℕ∞) < stopTime ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
      intro ω
      cases hst : stopTime ω with
      | top =>
        simp only [ENat.toENNReal_top]
        have h1 : ∀ N : ℕ, ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
          fun N => Set.indicator_of_mem (by simp [hst]) _
        simp_rw [h1]
        symm
        exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero
      | coe m =>
        simp only [ENat.toENNReal_coe]
        rw [tsum_eq_sum (s := Finset.range m)]
        · have h1 : ∀ N ∈ Finset.range m,
              ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
            fun N hN => Set.indicator_of_mem (by simp [hst, Finset.mem_range.mp hN]) _
          rw [Finset.sum_congr rfl h1]
          simp
        · intro N hN
          exact Set.indicator_of_notMem (by
            simp only [Set.mem_ofPred_eq, hst, Nat.cast_lt]
            exact fun h => hN (Finset.mem_range.mpr h)) _
    have hmeas_ind : ∀ N : ℕ,
        Measurable[m₀] (({ω | (N : ℕ∞) < stopTime ω}).indicator (fun _ => (1 : ℝ≥0∞))) := by
      intro N
      have heq : {ω | (N : ℕ∞) < stopTime ω} = {ω | (state N ω).active Δ U₀.card} := by
        ext ω; exact hstop_gt_iff ω N
      rw [heq]
      exact measurable_const.indicator (hact_meas N)
    have hsub_lt : ∀ N : ℕ,
        P {ω | (N : ℕ∞) < stopTime ω} ≤ P {ω | ∑ i ∈ Finset.range N, X i ω < (U₀.card : ℝ)} := by
      intro N
      exact measure_mono fun ω hω => hact_sum_lt ω N ((hstop_gt_iff ω N).mp hω)
    calc ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P
        = ∫⁻ ω, ∑' N : ℕ, ({ω | (N : ℕ∞) < stopTime ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
            simp_rw [hpt]
      _ = ∑' N : ℕ, ∫⁻ ω, ({ω | (N : ℕ∞) < stopTime ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P :=
            lintegral_tsum fun N => (hmeas_ind N).aemeasurable
      _ = ∑' N : ℕ, P {ω | (N : ℕ∞) < stopTime ω} := by
            refine tsum_congr fun N => ?_
            have heq : {ω | (N : ℕ∞) < stopTime ω} = {ω | (state N ω).active Δ U₀.card} := by
              ext ω; exact hstop_gt_iff ω N
            rw [heq, lintegral_indicator (hact_meas N), setLIntegral_const, one_mul]
      _ ≤ ∑' N : ℕ, P {ω | ∑ i ∈ Finset.range N, X i ω < (U₀.card : ℝ)} :=
            ENNReal.tsum_le_tsum hsub_lt
      _ ≤ ENNReal.ofReal ((U₀.card : ℝ) / (1 / 4 : ℝ)) :=
            tsum_lt_le_of_setIntegral ℱ X (1 / 4 : ℝ) (by norm_num) U₀.card hX_meas hX_bin
              (fun i A hA => by linarith [hcond i A hA])
      _ = ENNReal.ofReal (4 * (U₀.card : ℝ)) := by
            congr 1; ring
  -- Part 1: Almost sure termination (`stopTime ω < ⊤` a.s., since `∫⁻ stopTime < ⊤`).
  have hterm_as : P {ω | stopTime ω = ⊤} = 0 := by
    have hlt_top : ∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P < ⊤ :=
      lt_of_le_of_lt hE_stop ENNReal.ofReal_lt_top
    have hae := ae_lt_top' (f := fun ω => (stopTime ω : ℝ≥0∞)) (by
      have hmeas_s : Measurable[m₀] (fun ω => (stopTime ω : ℝ≥0∞)) := by
        have hpt : (fun ω => (stopTime ω : ℝ≥0∞)) =
            fun ω => ∑' N : ℕ, ({ω | (N : ℕ∞) < stopTime ω}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
          ext ω
          cases hst : stopTime ω with
          | top =>
            simp only [ENat.toENNReal_top]
            have h1 : ∀ N : ℕ, ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
              fun N => Set.indicator_of_mem (by simp [hst]) _
            simp_rw [h1]; exact (ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero).symm
          | coe m =>
            simp only [ENat.toENNReal_coe]
            rw [tsum_eq_sum (s := Finset.range m)]
            · have h1 : ∀ N ∈ Finset.range m,
                  ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 :=
                fun N hN => Set.indicator_of_mem (by simp [hst, Finset.mem_range.mp hN]) _
              rw [Finset.sum_congr rfl h1]; simp
            · intro N hN
              exact Set.indicator_of_notMem (by
                simp only [Set.mem_ofPred_eq, hst, Nat.cast_lt]
                exact fun h => hN (Finset.mem_range.mpr h)) _
        rw [hpt]
        have hsup : (fun ω => ∑' N : ℕ, ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω) =
            fun ω => ⨆ M : ℕ, ∑ N ∈ Finset.range M,
              ({ω' | (N : ℕ∞) < stopTime ω'}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
          ext ω; exact ENNReal.tsum_eq_iSup_nat
        rw [hsup]
        refine Measurable.iSup fun M => Finset.measurable_sum _ fun N _ => ?_
        have heq : {ω | (N : ℕ∞) < stopTime ω} = {ω | (state N ω).active Δ U₀.card} := by
          ext ω; exact hstop_gt_iff ω N
        rw [heq]; exact measurable_const.indicator (hact_meas N)
      exact hmeas_s.aemeasurable) hlt_top.ne
    rw [ae_iff] at hae
    convert hae using 2
    ext ω
    cases h : stopTime ω <;> simp
  -- Part 2: Deterministic progress on every terminating outcome.
  have hprog : ∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active Δ U₀.card),
      let st := state (Nat.find h) ω
      G.ExtendsTo κ χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      U₀.card ≤ 864 * st.colored.card := by
    intro ω h
    have hinv := (colorUFansSeqStateAt_mem_reachable_and_inv hΔ hdeg hΔκ hκ2Δ pickColors hpcol
      pickFan hpick hχ₀ hU₀ hlam hvalid (Nat.find h) ω).2
    have hsp := colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick hinv
    obtain ⟨hext, hsub, h864, _, _⟩ := hsp.2 (Nat.find_spec h)
    exact ⟨hext, hsub, h864⟩
  -- Part 3: Expected total steps `≤ ENNReal.ofReal (6250 * m)`.
  have hE_steps : ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ := by
    have hdiv_le : U₀.card * (G.edges.card / U₀.card) ≤ G.edges.card := Nat.mul_div_le _ _
    have hmul_le : 4 * (U₀.card : ℝ) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ) ≤
        3120 * (G.edges.card : ℝ) := by
      have h1 : 4 * U₀.card * (780 * (G.edges.card / U₀.card)) ≤ 3120 * G.edges.card := by
        calc 4 * U₀.card * (780 * (G.edges.card / U₀.card))
            = 3120 * (U₀.card * (G.edges.card / U₀.card)) := by ring
          _ ≤ 3120 * G.edges.card := Nat.mul_le_mul_left 3120 hdiv_le
      have h1R : ((4 * U₀.card * (780 * (G.edges.card / U₀.card)) : ℕ) : ℝ) ≤
          ((3120 * G.edges.card : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h1R ⊢
      linarith
    calc ∫⁻ ω, totalSteps ω ∂P
        ≤ ∫⁻ ω, (((10 * G.edges.card : ℕ) : ℝ≥0∞) +
            (stopTime ω : ℝ≥0∞) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞)) ∂P :=
          lintegral_mono hsteps_le
      _ = ((10 * G.edges.card : ℕ) : ℝ≥0∞) +
            (∫⁻ ω, (stopTime ω : ℝ≥0∞) ∂P) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞) := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            lintegral_mul_const']
          exact ENNReal.natCast_ne_top _
      _ ≤ ((10 * G.edges.card : ℕ) : ℝ≥0∞) +
            ENNReal.ofReal (4 * (U₀.card : ℝ)) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞) := by
          gcongr
      _ = ENNReal.ofReal ((10 * (G.edges.card : ℝ)) +
            4 * (U₀.card : ℝ) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ)) := by
          rw [← ENNReal.ofReal_natCast (10 * G.edges.card),
            ← ENNReal.ofReal_natCast (780 * (G.edges.card / U₀.card)),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          push_cast; rfl
      _ ≤ ENNReal.ofReal T₀ := by
          apply ENNReal.ofReal_le_ofReal
          dsimp only [T₀]; linarith
  -- Part 4: Exponential tail bound via `Vizing.lemma_10_1_tail_prefix`.
  have htail : ∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-δ * (U₀.card : ℝ) / 100) := by
    intro δ hδ
    have hsub : {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ⊆
        {ω | ∀ k : ℕ, (k : ℝ) < (1 + δ) * (8 * (U₀.card : ℝ)) →
          ∑ i ∈ Finset.range k, X i ω < (U₀.card : ℝ)} := by
      intro ω hω k hk
      refine hact_sum_lt ω k ?_
      -- If `¬ (state k ω).active`, then `stopTime ω ≤ k`, giving `totalSteps ω < (1 + δ) * 2 T₀`!
      by_contra hnact
      have hle_k : (stopTime ω : ℝ≥0∞) ≤ (k : ℝ≥0∞) := by
        have h1 : stopTime ω ≤ (k : ℕ∞) := iInf₂_le k hnact
        exact_mod_cast h1
      have htot_le : totalSteps ω ≤
          ENNReal.ofReal ((10 : ℝ) * (G.edges.card : ℝ) +
            (k : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ)))) := by
        have hlam_pos : (0 : ℝ) < (U₀.card : ℝ) := by exact_mod_cast (by omega : 0 < U₀.card)
        have hdiv : ((G.edges.card / U₀.card : ℕ) : ℝ) ≤ (G.edges.card : ℝ) / (U₀.card : ℝ) := by
          rw [le_div_iff₀ hlam_pos]
          have h1 : G.edges.card / U₀.card * U₀.card ≤ G.edges.card := by
            rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
          exact_mod_cast h1
        calc totalSteps ω
            ≤ ((10 * G.edges.card : ℕ) : ℝ≥0∞) +
                (stopTime ω : ℝ≥0∞) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞) := hsteps_le ω
          _ ≤ ((10 * G.edges.card : ℕ) : ℝ≥0∞) +
                (k : ℝ≥0∞) * ((780 * (G.edges.card / U₀.card) : ℕ) : ℝ≥0∞) := by gcongr
          _ = ENNReal.ofReal ((10 : ℝ) * (G.edges.card : ℝ) +
                (k : ℝ) * ((780 : ℝ) * ((G.edges.card / U₀.card : ℕ) : ℝ))) := by
              rw [← ENNReal.ofReal_natCast (10 * G.edges.card),
                ← ENNReal.ofReal_natCast k,
                ← ENNReal.ofReal_natCast (780 * (G.edges.card / U₀.card)),
                ← ENNReal.ofReal_mul (Nat.cast_nonneg k),
                ← ENNReal.ofReal_add (by positivity) (by positivity)]
              push_cast; rfl
          _ ≤ ENNReal.ofReal ((10 : ℝ) * (G.edges.card : ℝ) +
                (k : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ)))) := by
              apply ENNReal.ofReal_le_ofReal
              have hnn : 0 ≤ (k : ℝ) * 780 := by positivity
              nlinarith
      have hstrict : (10 : ℝ) * (G.edges.card : ℝ) +
          (k : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ))) <
          (1 + δ) * (2 * T₀) := by
        have hm_pos : (0 : ℝ) < (G.edges.card : ℝ) := by exact_mod_cast (by omega : 0 < G.edges.card)
        have hlam_pos : (0 : ℝ) < (U₀.card : ℝ) := by exact_mod_cast (by omega : 0 < U₀.card)
        have hfac_pos : 0 < (780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ)) := by positivity
        have h1 : (k : ℝ) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ))) <
            ((1 + δ) * (8 * (U₀.card : ℝ))) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ))) :=
          mul_lt_mul_of_pos_right hk hfac_pos
        have h2 : ((1 + δ) * (8 * (U₀.card : ℝ))) * ((780 : ℝ) * ((G.edges.card : ℝ) / (U₀.card : ℝ))) =
            (1 + δ) * (6240 * (G.edges.card : ℝ)) := by
          field_simp [hlam_pos.ne']
          ring
        dsimp only [T₀]
        nlinarith
      have hge := (hω : ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω).trans htot_le
      have hleR := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hge
      linarith
    have hlam_div : (U₀.card : ℝ) / 100 ≤ (U₀.card : ℝ) := by
      have : (0 : ℝ) ≤ (U₀.card : ℝ) := Nat.cast_nonneg _
      linarith
    exact (measureReal_mono hsub).trans
      (lemma_10_1_tail_prefix ℱ hX_meas hX_bin hcond (by omega : 0 < U₀.card) hlam_div hδ)
  exact ⟨hterm_as, hprog, hE_steps, htail⟩

/-- **Multigraph Lemma 10.1 at `Δ = G.maxDeg` and `κ = G.maxDeg + G.maxMult`**:
immediate specialization of `lemma_10_1_multi` using `G.maxMult_le_maxDeg`.

Departure from the paper: Inherits the repaired `Color-U-Fans` model from `lemma_10_1_multi`
(the `lam0 ≤ 2 * |U|` guard in Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in
Algorithm 7, and the merge-blocking repair in Algorithm 8 with `⌈μ / 3⌉` in Lemma 8.9); Lemma
10.1's statement and tail bound stand unchanged. See `corrections/paper.md`, "Claim 8.2 and
Lemma 8.8", "`Prime-U-Fans`", and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_10_1_multi_exact [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    (hU₀ : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ U₀) (hlam : 1 ≤ U₀.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i ω).active G.maxDeg U₀.card →
      choice i ω ∈
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : ColorUFansSeqState V E,
      st.active G.maxDeg U₀.card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
        (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω = st}) * (S.card : ℝ)) :
    let state := G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let stopTime := G.colorUFansSeqStopTime G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let T₀ : ℝ := 6250 * (G.edges.card : ℝ)
    P {ω | stopTime ω = ⊤} = 0 ∧
    (∀ ω (h : ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card),
      let st := state (Nat.find h) ω
      G.ExtendsTo (G.maxDeg + G.maxMult) χ₀ st.prime.coloring st.colored ∧
      st.colored ⊆ G.uncolored χ₀ ∧
      U₀.card ≤ 864 * st.colored.card) ∧
    ∫⁻ ω, totalSteps ω ∂P ≤ ENNReal.ofReal T₀ ∧
    ∀ δ : ℝ, 0 < δ →
      P.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ totalSteps ω} ≤
        Real.exp (-δ * (U₀.card : ℝ) / 100) := by
  have hmult : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  exact lemma_10_1_multi le_rfl (Nat.le_add_right _ _) (by omega)
    pickColors hpcol pickFan hpick hχ₀ hU₀ hlam ℱ hvalid hstate_meas hX_meas hunif

/-- **Lemma A.8 (full high-probability statement)** (Appendix A, `lem:color u-fans:multi`,
`vizing-for-multi.tex:91-93`):
Given any loopless multigraph `G` on `n = Fintype.card V` vertices and `m = G.edges.card` edges
with maximum degree `Δ = G.maxDeg` and maximum multiplicity `μ = G.maxMult`, a partial
`(Δ + μ)`-edge coloring `χ₀`, and a separable collection `U₀` of `λ = U₀.card ≥ 1` u-fans, for
every constant `d : ℕ` (with `K := 12500 * (100 * d + 1)`), with probability at least
`1 - (max n 2)^{-d}`, `Color-U-Fans` terminates within `K * m * (log₂ (max n 2) + 1) = O(m log n)`
steps and extends `χ₀` to `C ⊆ G.uncolored χ₀` with `λ ≤ 864 * |C|` (`Ω(λ)` newly colored edges).

Departure from the paper: Inherits the repaired `Color-U-Fans` model from `lemma_10_1_multi_exact`
(the `lam0 ≤ 2 * |U|` guard in Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in
Algorithm 7, and the merge-blocking repair in Algorithm 8 with `⌈μ / 3⌉` in Lemma 8.9); Lemma A.8's
statement holds unchanged. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8", "`Prime-U-Fans`",
and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem lemma_A_8 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    (hU₀ : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ U₀) (hlam : 1 ≤ U₀.card)
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀)
    {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i ω).active G.maxDeg U₀.card →
      choice i ω ∈
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans)
    (hstate_meas : ∀ i st, MeasurableSet[ℱ i]
      {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i ω = st})
    (hX_meas : ∀ i, Measurable[ℱ (i + 1)]
      (G.colorUFansSeqSuccAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
        pickColors pickFan hpick χ₀ U₀ choice i))
    (hunif : ∀ i A, MeasurableSet[ℱ i] A → ∀ st : ColorUFansSeqState V E,
      st.active G.maxDeg U₀.card → ∀ S ⊆ st.prime.ufans,
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
        (st.prime.ufans.card : ℝ) =
      P.real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω = st}) * (S.card : ℝ))
    (d : ℕ) :
    let state := G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let totalSteps := G.colorUFansSeqTotalSteps G.maxDeg (G.maxDeg + G.maxMult) U₀.card
      pickColors pickFan hpick χ₀ U₀ choice
    let n2 : ℕ := max (Fintype.card V) 2
    let budget : ℕ := 12500 * (100 * d + 1) * G.edges.card * (Nat.log 2 n2 + 1)
    1 - ((n2 : ℝ≥0∞) ^ d)⁻¹ ≤
      P {ω | ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card ∧
        G.ExtendsTo (G.maxDeg + G.maxMult) χ₀ (state k ω).prime.coloring (state k ω).colored ∧
        (state k ω).colored ⊆ G.uncolored χ₀ ∧
        U₀.card ≤ 864 * (state k ω).colored.card ∧
        totalSteps ω ≤ (budget : ℝ≥0∞)} := by
  classical
  set state := G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
    pickColors pickFan hpick χ₀ U₀ choice
  set totalSteps := G.colorUFansSeqTotalSteps G.maxDeg (G.maxDeg + G.maxMult) U₀.card
    pickColors pickFan hpick χ₀ U₀ choice
  set n2 : ℕ := max (Fintype.card V) 2
  set budget : ℕ := 12500 * (100 * d + 1) * G.edges.card * (Nat.log 2 n2 + 1)
  by_cases hd0 : d = 0
  · subst hd0
    simp
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
  have hn2_ge2 : 2 ≤ n2 := le_max_right _ _
  have hn2_gt1 : (1 : ℝ) < (n2 : ℝ) := by exact_mod_cast (by omega : 1 < n2)
  have hlog_pos : 0 < Real.log (n2 : ℝ) := Real.log_pos hn2_gt1
  set δ : ℝ := 100 * (d : ℝ) * Real.log (n2 : ℝ)
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨_, hprog, _, htail⟩ := lemma_10_1_multi_exact pickColors hpcol pickFan hpick
    hχ₀ hU₀ hlam ℱ hvalid hstate_meas hX_meas hunif
  -- Compare `(1 + δ) * 2 * (6250 * m)` with `budget`.
  have hlog_le : Real.log (n2 : ℝ) ≤ (Nat.log 2 n2 + 1 : ℝ) := by
    have hpow : (n2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n2 + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n2
    have h1 : Real.log (n2 : ℝ) ≤ ((Nat.log 2 n2 + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by linarith) hpow.le
      rwa [Real.log_pow] at h
    have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
    push_cast at h1
    nlinarith
  have hbud_ge : (1 + δ) * (2 * (6250 * (G.edges.card : ℝ))) ≤ (budget : ℝ) := by
    have h1 : 1 + δ ≤ (100 * (d : ℝ) + 1) * (Nat.log 2 n2 + 1 : ℝ) := by
      dsimp only [δ]
      have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      have hl_ge1 : (1 : ℝ) ≤ (Nat.log 2 n2 + 1 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n2)]
      nlinarith
    have h2 : (budget : ℝ) = 12500 * ((100 * (d : ℝ) + 1) * (Nat.log 2 n2 + 1 : ℝ)) *
        (G.edges.card : ℝ) := by
      dsimp only [budget]; push_cast; ring
    have hm_nn : (0 : ℝ) ≤ (G.edges.card : ℝ) := Nat.cast_nonneg _
    nlinarith
  -- Good event `Good` contains the complement of `{ENNReal.ofReal ((1 + δ) * 2 T₀) ≤ totalSteps}`.
  let Bad := {ω | ENNReal.ofReal ((1 + δ) * (2 * (6250 * (G.edges.card : ℝ)))) ≤ totalSteps ω}
  let Good := {ω | ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card ∧
    G.ExtendsTo (G.maxDeg + G.maxMult) χ₀ (state k ω).prime.coloring (state k ω).colored ∧
    (state k ω).colored ⊆ G.uncolored χ₀ ∧
    U₀.card ≤ 864 * (state k ω).colored.card ∧
    totalSteps ω ≤ (budget : ℝ≥0∞)}
  have hcompl_sub : Badᶜ ⊆ Good := by
    intro ω hnotBad
    simp only [Set.mem_compl_iff, Bad, Set.mem_ofPred_eq, not_le] at hnotBad
    have hlt_top : totalSteps ω < ⊤ := lt_of_lt_of_le hnotBad le_top
    have hex : ∃ k : ℕ, ¬ (state k ω).active G.maxDeg U₀.card := by
      by_contra hno
      have htop : totalSteps ω = ⊤ := by
        dsimp only [totalSteps, colorUFansSeqTotalSteps]
        rw [dite_eq_right_of_eq_false (eq_false hno)]
      exact hlt_top.ne htop
    obtain ⟨hext, hsub, h864⟩ := hprog ω hex
    refine ⟨Nat.find hex, Nat.find_spec hex, hext, hsub, h864, ?_⟩
    exact le_trans hnotBad.le (by
      rw [← ENNReal.ofReal_natCast budget]
      exact ENNReal.ofReal_le_ofReal hbud_ge)
  -- Bound `P Bad ≤ ((n2 : ℝ≥0∞) ^ d)⁻¹`.
  have hBad_le : P Bad ≤ ((n2 : ℝ≥0∞) ^ d)⁻¹ := by
    have ht := htail δ hδ_pos
    have hexp_le : Real.exp (-δ * (U₀.card : ℝ) / 100) ≤ ((n2 : ℝ) ^ d)⁻¹ := by
      have hlam1 : (1 : ℝ) ≤ (U₀.card : ℝ) := by exact_mod_cast hlam
      have harg : -δ * (U₀.card : ℝ) / 100 ≤ -((d : ℝ) * Real.log (n2 : ℝ)) := by
        dsimp only [δ]
        have hpos : 0 ≤ (d : ℝ) * Real.log (n2 : ℝ) := by positivity
        nlinarith
      calc Real.exp (-δ * (U₀.card : ℝ) / 100)
          ≤ Real.exp (-((d : ℝ) * Real.log (n2 : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp ((d : ℝ) * Real.log (n2 : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n2 : ℝ) ^ d)⁻¹ := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
    have hreal : P.real Bad ≤ ((n2 : ℝ) ^ d)⁻¹ := ht.trans hexp_le
    rw [← ENNReal.ofReal_toReal (measure_ne_top P Bad)]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  -- Conclude `1 - ((n2 : ℝ≥0∞) ^ d)⁻¹ ≤ P Good`.
  have hcover : (Set.univ : Set Ω) ⊆ Good ∪ Bad := fun ω _ => by
    by_cases h : ω ∈ Bad
    · exact Or.inr h
    · exact Or.inl (hcompl_sub h)
  have h1 : (1 : ℝ≥0∞) ≤ P Good + P Bad := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P (Good ∪ Bad) := measure_mono hcover
      _ ≤ P Good + P Bad := measure_union_le Good Bad
  have h2 : (1 : ℝ≥0∞) ≤ P Good + ((n2 : ℝ≥0∞) ^ d)⁻¹ := by
    calc (1 : ℝ≥0∞) ≤ P Good + P Bad := h1
      _ ≤ P Good + ((n2 : ℝ≥0∞) ^ d)⁻¹ := by gcongr
  exact tsub_le_iff_right.mpr h2

/-! ### Non-vacuity witness on a genuine multigraph (`Δ = 3, μ = 2, κ = 5`) -/

/-- Existence witness verifying that all hypotheses of `lemma_A_8_counting`, `lemma_10_1_multi`,
`lemma_10_1_multi_exact`, and `lemma_A_8` are simultaneously satisfiable on a loopless multigraph
with parallel edges (`Δ = 3`, `μ = 2`, `κ = 5`) and an explicit probability space. -/
theorem multi_colorUFans_hypotheses_satisfiable :
    ∃ (G : EdgeGraph (Fin 3) (Fin 3)) (χ₀ : Fin 3 → Option ℕ)
      (U₀ : Finset (UFan (Fin 3) (Fin 3)))
      (pickColors : (Fin 3 → Option ℕ) → ℕ × ℕ)
      (pickFan : (Φ : Finset (UFan (Fin 3) (Fin 3))) → Φ.Nonempty → UFan (Fin 3) (Fin 3))
      (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
      (choice : ℕ → Unit → UFan (Fin 3) (Fin 3)),
      G.maxDeg = 3 ∧ G.maxMult = 2 ∧
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀ ∧
      G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ U₀ ∧
      U₀.card = 1 ∧
      (∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
        G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2) ∧
      (∀ i ω,
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
          pickColors pickFan hpick χ₀ U₀ choice i ω).active G.maxDeg U₀.card →
        choice i ω ∈
          (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) U₀.card
            pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans) ∧
      (∀ i A, MeasurableSet[(Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) i] A →
        ∀ st : ColorUFansSeqState (Fin 3) (Fin 3),
        st.active G.maxDeg U₀.card → ∀ S ⊆ st.prime.ufans,
        (Measure.dirac ()).real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult)
            U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω = st} ∩ {ω | choice i ω ∈ S}) *
          (st.prime.ufans.card : ℝ) =
        (Measure.dirac ()).real (A ∩ {ω | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult)
            U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω = st}) * (S.card : ℝ)) := by
  classical
  let G : EdgeGraph (Fin 3) (Fin 3) :=
    { edges := Finset.univ
      ends := fun i => if i = 1 then s(0, 2) else s(0, 1)
      loopless := fun i _ => by fin_cases i <;> decide }
  have hmaxD : G.maxDeg = 3 := by decide
  have hmaxM : G.maxMult = 2 := by decide
  have hκ : G.maxDeg + G.maxMult = 5 := by omega
  let χ₀ : Fin 3 → Option ℕ := fun i => if i = 2 then some 5 else none
  let f : UFan (Fin 3) (Fin 3) := ⟨0, 1, 2, 0, 1, 1, 2⟩
  let pickColors : (Fin 3 → Option ℕ) → ℕ × ℕ := fun χ => G.twoLeastCommon (G.maxDeg + G.maxMult) χ
  let pickFan : (Φ : Finset (UFan (Fin 3) (Fin 3))) → Φ.Nonempty → UFan (Fin 3) (Fin 3) :=
    fun _ hΦ => hΦ.choose
  have hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ := fun _ hΦ => hΦ.choose_spec
  let choice : ℕ → Unit → UFan (Fin 3) (Fin 3) := fun _ _ => f
  have hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀ := by
    rw [hκ]
    refine ⟨?_, ?_⟩
    · intro e _ c hc
      fin_cases e <;> simp [χ₀] at hc
      omega
    · intro e₁ _ e₂ _ hne _ c hc₁ hc₂
      fin_cases e₁ <;> fin_cases e₂ <;> simp [χ₀] at hc₁ hc₂
      exact hne rfl
  have hU₀ : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ₀ {f} := by
    rw [hκ]
    refine IsSeparableUFans.of_fields ?_ ?_ ?_
    · intro g hg
      rw [Finset.mem_singleton] at hg; subst hg
      refine ⟨by decide, by decide, by decide, by decide,
        Finset.mem_univ _, rfl, rfl, Finset.mem_univ _, rfl, rfl,
        mem_miss.mpr ⟨by decide, fun e _ _ h => by fin_cases e <;> simp [χ₀, f] at h⟩,
        mem_miss.mpr ⟨by decide, fun e _ _ h => by fin_cases e <;> simp [χ₀, f] at h⟩,
        mem_miss.mpr ⟨by decide, fun e _ _ h => by fin_cases e <;> simp [χ₀, f] at h⟩⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact absurd (hg₁.trans hg₂.symm) hne
    · intro _ g₁ hg₁ g₂ hg₂ _ _ _
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact hg₁.trans hg₂.symm
  have hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2 :=
    fun χ' _ => G.twoLeastCommon_spec (by omega) χ'
  -- Step 0 immediately finishes round 0 (`primeTarget 3 1 = 1`, `round 1 = 3 / 2`, so inactive for `i ≥ 1`)!
  have hstep0_inact : ¬ (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
      pickColors pickFan hpick χ₀ {f} choice 1 ()).active G.maxDeg ({f} : Finset _).card := by
    have hinit := colorUFansSeqInit_invK (by omega : 2 ≤ G.maxDeg) pickColors hpcol hχ₀ hU₀ (by simp)
    have hsp := colorUFansSeq_step_specK (by omega : 2 ≤ G.maxDeg) le_rfl (Nat.le_add_right _ _)
      (by omega : G.maxDeg + G.maxMult ≤ 2 * G.maxDeg) hU₀.two_mul_card_le (by simp)
      pickColors hpcol pickFan hpick hinit
    have hact0 : (colorUFansSeqInit G.maxDeg pickColors χ₀ {f}).active G.maxDeg 1 := by
      simp [ColorUFansSeqState.active, colorUFansSeqInit, hmaxD]
    have hgood := (hsp.1 (by simpa using hact0)).2.2.2.1
    have hf_good : (G.colorUFansSeqStepK G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
        pickColors pickFan hpick (colorUFansSeqInit G.maxDeg pickColors χ₀ {f}) f).2 = true := by
      by_contra hfalse
      have hemp : (({f} : Finset _).filter fun g =>
          (G.colorUFansSeqStepK G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
            pickColors pickFan hpick (colorUFansSeqInit G.maxDeg pickColors χ₀ {f}) g).2 = true) = ∅ := by
        ext g; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact hfalse h
      have hgood' : ({f} : Finset _).card ≤ 4 *
          (({f} : Finset _).filter fun g =>
            (G.colorUFansSeqStepK G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
              pickColors pickFan hpick (colorUFansSeqInit G.maxDeg pickColors χ₀ {f}) g).2 = true).card :=
        hgood
      rw [hemp, Finset.card_empty, Finset.card_singleton] at hgood'
      omega
    have hsucc := ((hsp.1 (by simpa using hact0)).2.2.2.2 f (by simp [colorUFansSeqInit])).2.2
    rw [hf_good] at hsucc
    have hinv1 := ((hsp.1 (by simpa using hact0)).2.2.2.2 f (by simp [colorUFansSeqInit])).1
    have hsp1 := colorUFansSeq_step_specK (by omega : 2 ≤ G.maxDeg) le_rfl (Nat.le_add_right _ _)
      (by omega : G.maxDeg + G.maxMult ≤ 2 * G.maxDeg) hU₀.two_mul_card_le (by simp)
      pickColors hpcol pickFan hpick hinv1
    intro hact1
    have hlt := (hsp1.1 hact1).2.2.1
    simp only [colorUFansSeqInit, Finset.card_singleton, ↓reduceIte] at hsucc hlt
    omega
  have hinact_ge1 : ∀ i ≥ 1, ¬ (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult)
      ({f} : Finset _).card pickColors pickFan hpick χ₀ {f} choice i ()).active G.maxDeg
      ({f} : Finset _).card := by
    intro i hi
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction d with
    | zero => simpa using hstep0_inact
    | succ d ih =>
      have hnoop : G.colorUFansSeqStepK G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
          pickColors pickFan hpick
          (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
            pickColors pickFan hpick χ₀ {f} choice (1 + d) ()) f =
          (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
            pickColors pickFan hpick χ₀ {f} choice (1 + d) (), true) := by
        dsimp only [colorUFansSeqStepK]
        rw [ite_eq_right_iff.mpr fun h => absurd h ih]
      show ¬ (G.colorUFansSeqStepK G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
        pickColors pickFan hpick
        (G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult) ({f} : Finset _).card
          pickColors pickFan hpick χ₀ {f} choice (1 + d) ()) f).1.active G.maxDeg ({f} : Finset _).card
      rw [hnoop]; exact ih
  refine ⟨G, χ₀, {f}, pickColors, pickFan, hpick, choice, hmaxD, hmaxM, hχ₀, hU₀, by simp,
    hpcol, ?_, ?_⟩
  · intro i ω hact
    cases i with
    | zero => simp [colorUFansSeqStateAt, colorUFansSeqInit, choice]
    | succ k => exact absurd hact (hinact_ge1 (k + 1) (by omega))
  · intro i A _ st hact S hS
    cases i with
    | zero =>
      by_cases hst : st = colorUFansSeqInit G.maxDeg pickColors χ₀ {f}
      · subst hst
        have hUcard : (colorUFansSeqInit G.maxDeg pickColors χ₀ {f}).prime.ufans.card = 1 := by
          simp [colorUFansSeqInit]
        rw [hUcard, Nat.cast_one, mul_one]
        rcases Finset.subset_singleton_iff.mp (by simpa [colorUFansSeqInit] using hS) with rfl | rfl
        · simp [choice]
        · simp [choice]
      · have hemp : {ω : Unit | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult)
            ({f} : Finset _).card pickColors pickFan hpick χ₀ {f} choice 0 ω = st} = ∅ := by
          ext ω; simp [colorUFansSeqStateAt, Ne.symm hst]
        rw [hemp]; simp
    | succ k =>
      have hemp : {ω : Unit | G.colorUFansSeqStateAt G.maxDeg (G.maxDeg + G.maxMult)
          ({f} : Finset _).card pickColors pickFan hpick χ₀ {f} choice (k + 1) ω = st} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro heq
        exact hinact_ge1 (k + 1) (by omega) (heq.symm ▸ hact)
      rw [hemp]; simp

end EdgeGraph

end Vizing
