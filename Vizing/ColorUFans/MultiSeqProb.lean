module

public import Mathlib.Probability.Process.Filtration
public import Vizing.ColorUFans.SeqInterface
public import Vizing.Multi.MultiVizingFan
public import Vizing.Prob.Binomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph `Color-U-Fans`: Sequential Probabilistic Setup and Lemma A.8 Counting

This file sets up the sequential probabilistic trajectory and supporting lemmas for Lemma A.8
(`vizing-for-multi.tex:91-96`) and Multigraph Lemma 10.1 (`logn.tex:29-55`, via binomial stochastic
domination)
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), for loopless multigraphs with
palette `[κ]` (`G.maxDeg ≤ Δ`, `Δ ≤ κ ≤ 2 * Δ`, in particular `κ = Δ + μ`):

* **`tsum_lt_le_of_setIntegral`**: waiting-time expectation bound
  `∑' N, P {∑_{i < N} X_i < s} ≤ s / p` for any adapted `{0, 1}`-valued process with
  conditional success probability `≥ p > 0`.
* **`lemma_A_8_counting`**: counting and deterministic runtime part of Lemma A.8 directly from
  `lemma_6_3_counting_kappa` at `Δ = G.maxDeg`, `κ = G.maxDeg + G.maxMult` (`λ ≤ 864 * |C|`,
  steps `≤ 17 * m + t * (990 * (m / λ))`).
* Sequential probabilistic execution of multigraph `Color-U-Fans`: `colorUFansSeqStateAt`,
  `colorUFansSeqSuccAt`, `colorUFansSeqStopTime`, `colorUFansSeqTotalSteps`, finite reachable
  state sets `reachableSeqStates`, `colorUFansSeqStateAt_mem_reachable_and_inv`,
  `colorUFansSeqStateAt_eq_runK`, and `colorUFansSeq_cond_succ_ge_quarter` (uniform sampling +
  `colorUFansSeq_step_specK` / Lemma 8.5 gives conditional success probability `≥ 1/4`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set unitInterval
open scoped ENNReal BigOperators ProbabilityTheory

namespace Vizing

/-! ### Waiting-time expectation bound for adapted binary processes -/

section WaitingTimeExpect

/-- Pointwise identity for binary sequences `z : ℕ → ℝ`:
counting indices `N < M` where `z N = 1` while `∑_{i < N} z i < s` equals `min (∑_{i < M} z i) s`. -/
private theorem sum_indicator_lt_mul_eq_min_nat {s : ℕ} {z : ℕ → ℝ}
    (hz : ∀ i : ℕ, z i = 0 ∨ z i = 1) (M : ℕ) :
    ∑ N ∈ Finset.range M,
      (if ∑ i ∈ Finset.range N, z i < (s : ℝ) then z N else 0) =
    min (∑ i ∈ Finset.range M, z i) (s : ℝ) := by
  induction M with
  | zero =>
    simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
    set S := ∑ i ∈ Finset.range k, z i
    have hS_nat : ∃ m : ℕ, S = (m : ℝ) := by
      have hgen : ∀ n, ∃ m : ℕ, ∑ i ∈ Finset.range n, z i = (m : ℝ) := by
        intro n
        induction n with
        | zero => exact ⟨0, by simp⟩
        | succ n ihn =>
          obtain ⟨m, hm⟩ := ihn
          rw [Finset.sum_range_succ, hm]
          rcases hz n with h0 | h1
          · exact ⟨m, by simp [h0]⟩
          · exact ⟨m + 1, by simp [h1]⟩
      exact hgen k
    obtain ⟨m, hm⟩ := hS_nat
    rcases hz k with h0 | h1
    · rw [h0]; split_ifs <;> simp
    · rw [h1, hm]
      by_cases hlt : (m : ℝ) < (s : ℝ)
      · have hms : m < s := Nat.cast_lt.mp hlt
        have hle1 : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hms
        simp only [hlt, ↓reduceIte, min_eq_left hlt.le]
        rw [min_eq_left hle1]
      · push Not at hlt
        simp only [not_lt.mpr hlt, ↓reduceIte, add_zero, min_eq_right hlt]
        rw [min_eq_right (by linarith)]

/-- Waiting-time expectation bound for an adapted `{0, 1}`-valued process:
if `X : ℕ → Ω → ℝ` is `ℱ`-adapted (`X i` is `ℱ (i + 1)`-measurable), takes values in `{0, 1}`,
and satisfies `p * P.real A ≤ ∫ ω in A, X i ω ∂P` for every `i` and `ℱ i`-measurable set `A`,
then `∑' N : ℕ, P {ω | ∑ i ∈ Finset.range N, X i ω < (s : ℝ)} ≤ ENNReal.ofReal ((s : ℝ) / p)`. -/
theorem tsum_lt_le_of_setIntegral {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure[m₀] Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) (X : ℕ → Ω → ℝ) (p : ℝ) (hp : 0 < p) (s : ℕ)
    (hmeas : ∀ i, Measurable[ℱ (i + 1)] (X i))
    (hbin : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hcond : ∀ i A, MeasurableSet[ℱ i] A → p * P.real A ≤ ∫ ω in A, X i ω ∂P) :
    ∑' N : ℕ, P {ω | ∑ i ∈ Finset.range N, X i ω < (s : ℝ)} ≤
      ENNReal.ofReal ((s : ℝ) / p) := by
  refine ENNReal.tsum_le_of_sum_range_le fun M => ?_
  have hreal : ∀ N, P {ω | ∑ i ∈ Finset.range N, X i ω < (s : ℝ)} =
      ENNReal.ofReal (P.real {ω | ∑ i ∈ Finset.range N, X i ω < (s : ℝ)}) := fun N => by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [Finset.sum_congr rfl fun N _ => hreal N,
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => measureReal_nonneg)]
  refine ENNReal.ofReal_le_ofReal ?_
  let A : ℕ → Set Ω := fun N => {ω | ∑ i ∈ Finset.range N, X i ω < (s : ℝ)}
  have hA_meas_F : ∀ N, MeasurableSet[ℱ N] (A N) := by
    intro N
    have hsum_meas : Measurable[ℱ N] (fun ω => ∑ i ∈ Finset.range N, X i ω) := by
      refine Finset.measurable_sum _ fun i hi => ?_
      exact (hmeas i).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hi))) le_rfl
    exact measurableSet_lt hsum_meas measurable_const
  have hA_meas : ∀ N, MeasurableSet[m₀] (A N) := fun N => ℱ.le N _ (hA_meas_F N)
  let f : ℕ → Ω → ℝ := fun N => (A N).indicator (X N)
  have hf_int : ∀ N, Integrable (f N) P := by
    intro N
    have hXm : Measurable[m₀] (X N) := (hmeas N).mono (ℱ.le (N + 1)) le_rfl
    refine Integrable.of_bound (hXm.indicator (hA_meas N)).aestronglyMeasurable 1 (ae_of_all P fun ω => ?_)
    dsimp only [f, Set.indicator]
    split_ifs
    · rcases hbin N ω with h0 | h1
      · simp [h0]
      · simp [h1]
    · simp
  have hterm : ∀ N, p * P.real (A N) ≤ ∫ ω, f N ω ∂P := by
    intro N
    have hc := hcond N (A N) (hA_meas_F N)
    rwa [← integral_indicator (hA_meas N)] at hc
  have hsum_le : p * (∑ N ∈ Finset.range M, P.real (A N)) ≤ (s : ℝ) := by
    calc p * (∑ N ∈ Finset.range M, P.real (A N))
        = ∑ N ∈ Finset.range M, p * P.real (A N) := Finset.mul_sum _ _ _
      _ ≤ ∑ N ∈ Finset.range M, ∫ ω, f N ω ∂P := Finset.sum_le_sum fun N _ => hterm N
      _ = ∫ ω, (∑ N ∈ Finset.range M, f N ω) ∂P :=
            (integral_finsetSum _ fun N _ => hf_int N).symm
      _ ≤ ∫ _ω, (s : ℝ) ∂P := by
            refine integral_mono (integrable_finsetSum _ fun N _ => hf_int N)
              (integrable_const _) fun ω => ?_
            have hpt : ∑ N ∈ Finset.range M, f N ω =
                ∑ N ∈ Finset.range M,
                  (if ∑ i ∈ Finset.range N, X i ω < (s : ℝ) then X N ω else 0) := by
              refine Finset.sum_congr rfl fun N _ => ?_
              simp [f, A, Set.indicator]
            rw [hpt, sum_indicator_lt_mul_eq_min_nat (fun i => hbin i ω) M]
            exact min_le_right _ _
      _ = (s : ℝ) := by simp
  exact (le_div_iff₀' hp).mpr hsum_le

end WaitingTimeExpect

/-! ### Lemma A.8 (counting and deterministic runtime part) -/

namespace EdgeGraph

variable {V E : Type*}

/-- **Lemma A.8 (counting and deterministic runtime part)** (Appendix A, `lem:color u-fans:multi`,
`vizing-for-multi.tex:91-96`):
Given any loopless multigraph `G` with maximum degree `Δ = G.maxDeg` and maximum multiplicity
`μ = G.maxMult`, a partial `(Δ + μ)`-edge coloring `χ`, and a separable collection `U` of
`λ = U.card ≥ 1` u-fans, Algorithm 6 (`colorUFansRunK`) extends `χ` to a set `C ⊆ G.uncolored χ`
with `λ ≤ 864 * |C|` (`⌈λ / 864⌉ = Ω(λ)` newly colored edges) in at most
`17 * m + t * (990 * (m / λ))` steps, where `t` is the total number of `Prime-U-Fans` iterations. -/
theorem lemma_A_8_counting [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring (G.maxDeg + G.maxMult) χ' →
      G.IsTwoLeastCommon (G.maxDeg + G.maxMult) χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    (hU : G.IsSeparableUFans (G.maxDeg + G.maxMult) χ U)
    (hlam : 1 ≤ U.card)
    {roundChoices : List (List (UFan V E))}
    (hlen : roundChoices.length = G.maxDeg / 2)
    (hval : G.ColorUFansValidRoundsK G.maxDeg (G.maxDeg + G.maxMult) U.card
      pickColors pickFan hpick χ U roundChoices) :
    let res := G.colorUFansRunK G.maxDeg (G.maxDeg + G.maxMult) U.card
      pickColors pickFan hpick χ U roundChoices
    G.ExtendsTo (G.maxDeg + G.maxMult) χ res.1 res.2.2.1 ∧
    res.2.2.1 ⊆ G.uncolored χ ∧
    G.IsSeparableUFans (G.maxDeg + G.maxMult) res.1 res.2.1 ∧
    U.card ≤ 864 * res.2.2.1.card ∧
    (G.uncolored res.1).card + res.2.2.1.card ≤ (G.uncolored χ).card ∧
    (96 * G.maxDeg ≤ U.card → U.card ≤ 2 * res.2.1.card) ∧
    res.2.2.2.2 ≤ 17 * G.edges.card + res.2.2.2.1 * (990 * (G.edges.card / U.card)) :=
  lemma_6_3_counting_kappa (hU.two_le_maxDeg (Finset.card_pos.mp (by omega)))
    (Nat.le_add_right _ _) pickColors hpcol pickFan hpick hχ hU hlam hlen hval

/-! ### Sequential probabilistic model for Multigraph Lemma 10.1 and Lemma A.8 -/

/-- State of the sequential multigraph `Color-U-Fans` run after `i` random draws. -/
noncomputable def colorUFansSeqStateAt [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E))
    {Ω : Type*} (choice : ℕ → Ω → UFan V E) : ℕ → Ω → ColorUFansSeqState V E
  | 0, _ => colorUFansSeqInit Δ pickColors χ₀ U₀
  | i + 1, ω =>
    (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick
      (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice i ω)
      (choice i ω)).1

/-- Success indicator `X i ω ∈ {0, 1}` of sequential step `i` (`1` on success or once inactive). -/
noncomputable def colorUFansSeqSuccAt [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E))
    {Ω : Type*} (choice : ℕ → Ω → UFan V E) (i : ℕ) (ω : Ω) : ℝ :=
  if (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick
      (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice i ω)
      (choice i ω)).2 then 1 else 0

/-- First iteration index `k` at which `Color-U-Fans` becomes inactive (`⊤` if never). -/
noncomputable def colorUFansSeqStopTime [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E))
    {Ω : Type*} (choice : ℕ → Ω → UFan V E) (ω : Ω) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ¬ (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice k ω).active Δ lam0),
    (k : ℕ∞)

/-- Total steps `detSteps + primeSteps` at termination (`⊤` if the run never terminates). -/
noncomputable def colorUFansSeqTotalSteps [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E))
    {Ω : Type*} (choice : ℕ → Ω → UFan V E) (ω : Ω) : ℝ≥0∞ := by
  classical
  exact if h : ∃ k : ℕ,
      ¬ (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice k ω).active Δ lam0 then
    let st := G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice (Nat.find h) ω
    ((st.detSteps + st.primeSteps : ℕ) : ℝ≥0∞)
  else
    ⊤

/-- Finite set of all sequential states reachable from `colorUFansSeqInit` in `i` valid steps. -/
noncomputable def reachableSeqStates [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E)) : ℕ → Finset (ColorUFansSeqState V E) := by
  classical
  intro i
  induction i with
  | zero => exact {colorUFansSeqInit Δ pickColors χ₀ U₀}
  | succ k ih =>
    exact ih.biUnion fun st =>
      if st.active Δ lam0 then
        st.prime.ufans.image fun f =>
          (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).1
      else
        {st}

/-- Every state produced by a valid random choice sequence belongs to `reachableSeqStates i` and
satisfies `ColorUFansSeqInvK`. -/
theorem colorUFansSeqStateAt_mem_reachable_and_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDeg ≤ Δ)
    (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ)
    (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (hpcol : ∀ χ', G.IsPartialColoring κ χ' →
      G.IsTwoLeastCommon κ χ' (pickColors χ').1 (pickColors χ').2)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UFan V E)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparableUFans κ χ₀ U₀) (hlam : 1 ≤ U₀.card)
    {Ω : Type*} {choice : ℕ → Ω → UFan V E}
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω).active Δ U₀.card →
      choice i ω ∈
        (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans)
    (i : ℕ) (ω : Ω) :
    G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω ∈
      G.reachableSeqStates Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ i ∧
    G.ColorUFansSeqInvK Δ κ U₀.card χ₀
      (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω) := by
  classical
  have hm : 2 * U₀.card ≤ G.edges.card := hU₀.two_mul_card_le
  induction i with
  | zero =>
    refine ⟨by simp [colorUFansSeqStateAt, reachableSeqStates], ?_⟩
    exact colorUFansSeqInit_invK hΔ pickColors hpcol hχ₀ hU₀ hlam
  | succ k ih =>
    obtain ⟨hmem, hinv⟩ := ih
    set st := G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice k ω
    have hsp := colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick hinv
    by_cases hact : st.active Δ U₀.card
    · have hfU : choice k ω ∈ st.prime.ufans := hvalid k ω hact
      have hnext := (hsp.1 hact).2.2.2.2 (choice k ω) hfU
      refine ⟨?_, hnext.1⟩
      simp only [colorUFansSeqStateAt, reachableSeqStates, Finset.mem_biUnion]
      refine ⟨st, hmem, ?_⟩
      rw [ite_eq_left_iff.mpr fun h => absurd hact h]
      exact Finset.mem_image.mpr ⟨choice k ω, hfU, rfl⟩
    · have hnoop := (hsp.2 hact).2.2.2.2 (choice k ω)
      refine ⟨?_, ?_⟩
      · simp only [colorUFansSeqStateAt, reachableSeqStates, Finset.mem_biUnion]
        refine ⟨st, hmem, ?_⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h hact, hnoop]
        simp
      · change G.ColorUFansSeqInvK Δ κ U₀.card χ₀
          (G.colorUFansSeqStepK Δ κ U₀.card pickColors pickFan hpick st (choice k ω)).1
        rw [hnoop]
        exact hinv

/-- Equivalence between `colorUFansSeqStateAt` / `colorUFansSeqSuccAt` and the list-based
`colorUFansSeqRunK` / `colorUFansSeqRunSuccsK` on the prefix list `[choice 0 ω, …, choice (k-1) ω]`. -/
theorem colorUFansSeqStateAt_eq_runK [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ κ lam0 : ℕ) (pickColors : (E → Option ℕ) → ℕ × ℕ)
    (pickFan : (Φ : Finset (UFan V E)) → Φ.Nonempty → UFan V E)
    (hpick : ∀ Φ hΦ, pickFan Φ hΦ ∈ Φ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UFan V E))
    {Ω : Type*} (choice : ℕ → Ω → UFan V E)
    (hvalid : ∀ i ω,
      (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice i ω).active Δ lam0 →
      choice i ω ∈
        (G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice i ω).prime.ufans)
    (k : ℕ) (ω : Ω) :
    let cs := (List.range k).map fun i => choice i ω
    G.colorUFansSeqStateAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice k ω =
      G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick
        (colorUFansSeqInit Δ pickColors χ₀ U₀) cs ∧
    ∑ i ∈ Finset.range k,
      G.colorUFansSeqSuccAt Δ κ lam0 pickColors pickFan hpick χ₀ U₀ choice i ω =
      (G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick
        (colorUFansSeqInit Δ pickColors χ₀ U₀) cs : ℝ) ∧
    G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick
      (colorUFansSeqInit Δ pickColors χ₀ U₀) cs := by
  have hrun_snoc : ∀ (st : ColorUFansSeqState V E) (l : List (UFan V E)) (f : UFan V E),
      G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st (l ++ [f]) =
        (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick
          (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st l) f).1 ∧
      G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st (l ++ [f]) =
        G.colorUFansSeqRunSuccsK Δ κ lam0 pickColors pickFan hpick st l +
        (if (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick
          (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st l) f).2 then 1 else 0) ∧
      (G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick st (l ++ [f]) ↔
        G.ColorUFansSeqValidChoicesK Δ κ lam0 pickColors pickFan hpick st l ∧
        ((G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st l).active Δ lam0 →
          f ∈ (G.colorUFansSeqRunK Δ κ lam0 pickColors pickFan hpick st l).prime.ufans)) := by
    intro st l f
    induction l generalizing st with
    | nil =>
      refine ⟨rfl, ?_, by simp [colorUFansSeqRunK, ColorUFansSeqValidChoicesK]⟩
      simp only [List.nil_append, colorUFansSeqRunSuccsK, colorUFansSeqRunK, add_zero, zero_add]
      by_cases hb : (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st f).2 = true <;>
        simp [hb]
    | cons g gs ih =>
      simp only [List.cons_append, colorUFansSeqRunK, colorUFansSeqRunSuccsK,
        ColorUFansSeqValidChoicesK]
      obtain ⟨h1, h2, h3⟩ := ih (G.colorUFansSeqStepK Δ κ lam0 pickColors pickFan hpick st g).1
      refine ⟨h1, ?_, ?_⟩
      · rw [h2, ← Nat.add_assoc]
        congr 1
      · rw [h3]; tauto
  induction k with
  | zero =>
    simp [colorUFansSeqStateAt, colorUFansSeqRunK, colorUFansSeqRunSuccsK, ColorUFansSeqValidChoicesK]
  | succ k ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [List.range_succ, List.map_append, List.map_singleton]
    obtain ⟨hs1, hs2, hs3⟩ := hrun_snoc (colorUFansSeqInit Δ pickColors χ₀ U₀)
      ((List.range k).map fun i => choice i ω) (choice k ω)
    refine ⟨?_, ?_, ?_⟩
    · rw [hs1, ← h1]; rfl
    · rw [Finset.sum_range_succ, h2, hs2, Nat.cast_add, ← h1]
      unfold colorUFansSeqSuccAt
      split_ifs <;> simp
    · rw [hs3, ← h1]
      exact ⟨h3, hvalid k ω⟩

/-- **Conditional `≥ 1/4` success probability from uniform sampling** (Lemma 8.5 in probability):
if `choice i` is uniformly distributed on `(state i).prime.ufans` given `ℱ i` whenever `state i`
is active, then for every `i` and every `ℱ i`-measurable set `A`,
`P.real A * (1 / 4) ≤ ∫ ω in A, X i ω ∂P`. -/
theorem colorUFansSeq_cond_succ_ge_quarter [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDeg ≤ Δ)
    (hΔκ : Δ ≤ κ) (hκ2Δ : κ ≤ 2 * Δ)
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
        (S.card : ℝ))
    (i : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ i] A) :
    P.real A * (1 / 4 : ℝ) ≤
      ∫ ω in A, G.colorUFansSeqSuccAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω ∂P := by
  classical
  have hm : 2 * U₀.card ≤ G.edges.card := hU₀.two_mul_card_le
  set state := G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set X := G.colorUFansSeqSuccAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice
  set R := G.reachableSeqStates Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ i
  have hX_m₀ : Measurable[m₀] (X i) := (hX_meas i).mono (ℱ.le _) le_rfl
  have hX_int : Integrable (X i) P := by
    refine Integrable.of_bound hX_m₀.aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
    dsimp only [X, colorUFansSeqSuccAt]; split_ifs <;> simp
  let piece (st : ColorUFansSeqState V E) : Set Ω := A ∩ {ω | state i ω = st}
  have hpiece_meas : ∀ st, MeasurableSet[m₀] (piece st) := fun st =>
    (ℱ.le i _ hA).inter (ℱ.le i _ (hstate_meas i st))
  have hdisj : Set.PairwiseDisjoint (R : Set (ColorUFansSeqState V E)) piece := by
    intro st₁ _ st₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h1 h2
    exact hne (h1.2.symm.trans h2.2)
  have hunion : A = ⋃ st ∈ R, piece st := by
    ext ω
    simp only [Set.mem_iUnion, piece, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro hωA
      exact ⟨state i ω,
        (colorUFansSeqStateAt_mem_reachable_and_inv hΔ hdeg hΔκ hκ2Δ pickColors hpcol
          pickFan hpick hχ₀ hU₀ hlam hvalid i ω).1,
        hωA, rfl⟩
    · rintro ⟨_, _, hωA, _⟩; exact hωA
  have hP_sum : P.real A = ∑ st ∈ R, P.real (piece st) := by
    conv_lhs => rw [hunion]
    rw [measureReal_biUnion_finset hdisj (fun st _ => hpiece_meas st)]
  have hint_sum : ∫ ω in A, X i ω ∂P = ∑ st ∈ R, ∫ ω in piece st, X i ω ∂P := by
    conv_lhs => rw [hunion]
    rw [integral_biUnion_finset R (fun st _ => hpiece_meas st) hdisj
      (fun st _ => hX_int.integrableOn)]
  rw [hP_sum, hint_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun st hstR => ?_
  by_cases hne : (piece st).Nonempty
  · obtain ⟨ω₀, _, hst_eq⟩ := hne
    have hinv : G.ColorUFansSeqInvK Δ κ U₀.card χ₀ st := by
      rw [← hst_eq]
      exact (colorUFansSeqStateAt_mem_reachable_and_inv hΔ hdeg hΔκ hκ2Δ pickColors hpcol
        pickFan hpick hχ₀ hU₀ hlam hvalid i ω₀).2
    have hsp := colorUFansSeq_step_specK hΔ hdeg hΔκ hκ2Δ hm hlam pickColors hpcol pickFan hpick hinv
    by_cases hact : st.active Δ U₀.card
    · obtain ⟨_, hUpos, _, hgood_card, _⟩ := hsp.1 hact
      let good := st.prime.ufans.filter fun f =>
        (G.colorUFansSeqStepK Δ κ U₀.card pickColors pickFan hpick st f).2 = true
      have hgood_sub : good ⊆ st.prime.ufans := Finset.filter_subset _ _
      -- On `piece st`, `X i ω = 1 ↔ choice i ω ∈ good`.
      have hset_eq : piece st ∩ {ω | X i ω = 1} = piece st ∩ {ω | choice i ω ∈ good} := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, piece]
        refine and_congr_right fun hω => ?_
        have hstω' : state i ω = st := hω.2
        have hstω : G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω =
            st := hω.2
        have hfU : choice i ω ∈ st.prime.ufans := by
          have := hvalid i ω (hstω'.symm ▸ hact)
          rwa [hstω'] at this
        simp only [X, colorUFansSeqSuccAt, hstω, good, Finset.mem_filter, hfU, true_and]
        cases (G.colorUFansSeqStepK Δ κ U₀.card pickColors pickFan hpick st (choice i ω)).2 <;> simp
      have hX_ind : X i = {ω | X i ω = 1}.indicator (fun _ => (1 : ℝ)) := by
        ext ω
        dsimp only [X, colorUFansSeqSuccAt, Set.indicator]
        by_cases h : (G.colorUFansSeqStepK Δ κ U₀.card pickColors pickFan hpick
            (G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω)
            (choice i ω)).2 = true <;> simp [h]
      have hE1_meas : MeasurableSet[m₀] {ω | X i ω = 1} :=
        measurableSet_eq_fun hX_m₀ measurable_const
      have hint_eq : ∫ ω in piece st, X i ω ∂P = P.real (piece st ∩ {ω | choice i ω ∈ good}) := by
        conv_lhs => rw [hX_ind]
        rw [setIntegral_indicator hE1_meas, setIntegral_const, smul_eq_mul, mul_one, hset_eq]
      rw [hint_eq]
      have hun := hunif i A hA st hact good hgood_sub
      have hUposR : (0 : ℝ) < (st.prime.ufans.card : ℝ) := by exact_mod_cast (by omega : 0 < st.prime.ufans.card)
      have h4R : (st.prime.ufans.card : ℝ) ≤ 4 * (good.card : ℝ) := by exact_mod_cast hgood_card
      have hPnn : 0 ≤ P.real (piece st) := measureReal_nonneg
      have hmul_le : P.real (piece st) * (1 / 4 : ℝ) * (st.prime.ufans.card : ℝ) ≤
          P.real (piece st ∩ {ω | choice i ω ∈ good}) * (st.prime.ufans.card : ℝ) := by
        rw [show P.real (piece st ∩ {ω | choice i ω ∈ good}) * (st.prime.ufans.card : ℝ) =
            P.real (piece st) * (good.card : ℝ) from hun]
        nlinarith
      exact le_of_mul_le_mul_right hmul_le hUposR
    · -- Inactive state: `X i ω = 1` everywhere on `piece st`!
      have hnoop := (hsp.2 hact).2.2.2.2
      have hconst : Set.EqOn (X i) (fun _ => (1 : ℝ)) (piece st) := by
        intro ω hω
        have hstω : G.colorUFansSeqStateAt Δ κ U₀.card pickColors pickFan hpick χ₀ U₀ choice i ω =
            st := hω.2
        simp only [X, colorUFansSeqSuccAt, hstω, hnoop (choice i ω), ↓reduceIte]
      rw [setIntegral_congr_fun (hpiece_meas st) hconst, setIntegral_const, smul_eq_mul, mul_one]
      have hPnn : 0 ≤ P.real (piece st) := measureReal_nonneg
      linarith
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp


end EdgeGraph

end Vizing
