module

public import Vizing.MSVA.ExpectedTime
public import Vizing.SmallDelta.LemmaC4RandLam
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Markov-cutoff MSVA attempts and Case 2 concentration (Lemma C.4)

This file formalizes the Markov-cutoff MSVA attempt loop used in Case 2 of **Lemma C.4**
(`small-delta.tex:64-100`, `small-delta.tex:109-123`) of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3),
connecting `Vizing/MSVA/ExpectedTime.lean` (`proposition_C_3_markov`, `proposition_C_5_markov`)
directly to `Vizing/SmallDelta/Concentration.lean` (`geom_tail_of_attempt_failures`,
`lemma_C_4_case2_tail_of_setMeasure`):

* **Single-attempt Markov cutoff**: `msvaCutoffSteps`, `msvaAttemptSucceeds`,
  `msvaAttemptSucceeds_measurableSet`, `proposition_C_3_attempt_failure_le_half`,
  `proposition_C_5_attempt_failure_le_half`, and `msvaCutoffSteps_le_const_mul_log`.
* **Multi-edge Case 2 model**: `msvaExtendOneStep`, `msvaExtendOneStep_spec`, `MSVACase2Result`,
  `msvaColorAllLoop`, `msvaColorAll`, and `msvaColorAll_spec`.
* **Almost-sure termination & `ℝ≥0∞` concentration**: `appcExpectConst_sixteen_two_le_one`,
  `measure_iInter_attempt_failures_eq_zero`, `lemmaC4Case2Const`, and
  `lemma_C_4_case2_totalSteps_whp_ennreal` (via stochastic domination + independent Proposition 10.3).
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Single-attempt MSVA Markov cutoff (Propositions C.3 and C.5) -/

/-- Deterministic step cutoff `⌈2 · msvaExpBound Δ n lam⌉` for one Markov-truncated attempt of
MSVA (`small-delta.tex:64-66`). -/
noncomputable def msvaCutoffSteps (Δ n lam : ℕ) : ℕ :=
  Nat.ceil (2 * MSVA.msvaExpBound Δ n lam)

/-- Predicate asserting that a single MSVA attempt on sample `ω` terminates within twice the
expected step bound `2 · msvaExpBound Δ |V| |(G.uncolored φ)|` and yields a happy augmenting chain
extending `φ` to `ω.1.edge` (matching `proposition_C_3_markov` and `proposition_C_5_markov` in
`Vizing/MSVA/ExpectedTime.lean`). -/
def msvaAttemptSucceeds {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ Δ : ℕ) (φ : E → Option ℕ) (ω : MSVA.MSVASample V E) : Prop :=
  let ℓ := MSVA.msvaParam Δ
  let B := MSVA.msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card
  ∃ (t : ℕ) (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ) (totalSteps : ℕ),
    MSVA.msvaRun G κ φ ω.1.edge ω.1.vert hx ℓ (MSVA.prefixLengths ω.2 (t + 1)) =
      .done C deltas totalSteps ∧
    ((totalSteps + C.length + κ : ℕ) : ℝ) ≤ 2 * B ∧
    ∃ hhappy : MSVA.IsHappyChain G κ φ C,
      let φ' := MSVA.aug φ C hhappy.1.1.nonempty (MSVA.happyColor G κ φ C hhappy)
      MSVA.chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
      G.IsPartialColoring κ φ' ∧
      G.ExtendsToEdge κ φ φ' ω.1.edge ∧
      G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
      (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
      ∀ e' ∉ C, φ' e' = φ e'

private theorem measurableSet_msvaSample_of_prefix {V E : Type*} (t : ℕ)
    {P : MSVA.MSVAStart V E × (Fin t → ℕ) → Prop} :
    MeasurableSet { ω : MSVA.MSVASample V E | P (ω.1, fun i : Fin t => ω.2 i.val) } := by
  let proj : MSVA.MSVASample V E → MSVA.MSVAStart V E × (Fin t → ℕ) :=
    fun ω => (ω.1, fun i : Fin t => ω.2 i.val)
  have hproj : Measurable proj := by
    refine Measurable.prodMk measurable_fst ?_
    rw [measurable_pi_iff]
    intro i
    exact (measurable_pi_apply i.val).comp measurable_snd
  let A : Set (MSVA.MSVAStart V E × (Fin t → ℕ)) := { x | P x }
  have hA : MeasurableSet A := by
    have hdecomp : A = ⋃ f : Fin t → ℕ,
        ({ s : MSVA.MSVAStart V E | (s, f) ∈ A } ×ˢ ({f} : Set (Fin t → ℕ))) := by
      ext ⟨s, f⟩
      simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h; exact ⟨f, h, rfl⟩
      · rintro ⟨g, hg, rfl⟩; exact hg
    rw [hdecomp]
    refine MeasurableSet.iUnion fun f => MeasurableSet.prod MeasurableSet.of_discrete ?_
    have hsing : ({f} : Set (Fin t → ℕ)) = Set.pi Set.univ fun i : Fin t => ({f i} : Set ℕ) := by
      ext g; simp [funext_iff]
    rw [hsing]
    exact MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete
  exact hproj hA

/-- The Markov-cutoff success event `{ω | msvaAttemptSucceeds G κ Δ φ ω}` is measurable on
`MSVA.MSVASample V E`. -/
theorem msvaAttemptSucceeds_measurableSet {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ Δ : ℕ) (φ : E → Option ℕ) :
    MeasurableSet { ω : MSVA.MSVASample V E | msvaAttemptSucceeds G κ Δ φ ω } := by
  have hEq : { ω : MSVA.MSVASample V E | msvaAttemptSucceeds G κ Δ φ ω } =
      ⋃ t : ℕ, { ω : MSVA.MSVASample V E |
        ∃ (hx : ω.1.vert ∈ G.ends ω.1.edge) (C : List E) (deltas : List ℤ) (totalSteps : ℕ),
          MSVA.msvaRun G κ φ ω.1.edge ω.1.vert hx (MSVA.msvaParam Δ)
              (List.ofFn fun i : Fin (t + 1) => ω.2 i.val) =
            .done C deltas totalSteps ∧
          ((totalSteps + C.length + κ : ℕ) : ℝ) ≤
            2 * MSVA.msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card ∧
          ∃ hhappy : MSVA.IsHappyChain G κ φ C,
            let φ' := MSVA.aug φ C hhappy.1.1.nonempty (MSVA.happyColor G κ φ C hhappy)
            MSVA.chainStart C hhappy.1.1.nonempty = ω.1.edge ∧
            G.IsPartialColoring κ φ' ∧
            G.ExtendsToEdge κ φ φ' ω.1.edge ∧
            G.uncolored φ' = (G.uncolored φ).erase ω.1.edge ∧
            (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
            ∀ e' ∉ C, φ' e' = φ e' } := by
    ext ω
    simp only [msvaAttemptSucceeds, MSVA.prefixLengths, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [hEq]
  refine MeasurableSet.iUnion fun t => ?_
  exact measurableSet_msvaSample_of_prefix (t + 1)
    (P := fun p =>
      ∃ (hx : p.1.vert ∈ G.ends p.1.edge) (C : List E) (deltas : List ℤ) (totalSteps : ℕ),
        MSVA.msvaRun G κ φ p.1.edge p.1.vert hx (MSVA.msvaParam Δ) (List.ofFn p.2) =
          .done C deltas totalSteps ∧
        ((totalSteps + C.length + κ : ℕ) : ℝ) ≤
          2 * MSVA.msvaExpBound Δ (Fintype.card V) (G.uncolored φ).card ∧
        ∃ hhappy : MSVA.IsHappyChain G κ φ C,
          let φ' := MSVA.aug φ C hhappy.1.1.nonempty (MSVA.happyColor G κ φ C hhappy)
          MSVA.chainStart C hhappy.1.1.nonempty = p.1.edge ∧
          G.IsPartialColoring κ φ' ∧
          G.ExtendsToEdge κ φ φ' p.1.edge ∧
          G.uncolored φ' = (G.uncolored φ).erase p.1.edge ∧
          (G.uncolored φ').card + 1 = (G.uncolored φ).card ∧
          ∀ e' ∉ C, φ' e' = φ e')

/-- **Single-attempt failure probability `≤ 1/2` from Proposition C.5 (multigraphs):**
directly from `MSVA.proposition_C_5_markov` and `msvaAttemptSucceeds_measurableSet`. -/
theorem proposition_C_5_attempt_failure_le_half {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let P := MSVA.msvaMeasure G φ (MSVA.msvaParam Δ)
    P { ω | ¬ msvaAttemptSucceeds G κ Δ φ ω } ≤ (1 / 2 : ℝ≥0∞) ∧
    P.real { ω | ¬ msvaAttemptSucceeds G κ Δ φ ω } ≤ (1 / 2 : ℝ) := by
  intro P
  have hℓ1 : 1 ≤ MSVA.msvaParam Δ := le_trans (by omega : 1 ≤ 3) (le_max_left _ _)
  have : IsProbabilityMeasure P := MSVA.isProbabilityMeasure_msvaMeasure hU hℓ1
  have hsucc : (1 / 2 : ℝ≥0∞) ≤ P { ω | msvaAttemptSucceeds G κ Δ φ ω } :=
    MSVA.proposition_C_5_markov hφ hκ hμ hΔ hκ_le hU
  have hmeas := msvaAttemptSucceeds_measurableSet G κ Δ φ
  have hfail : P { ω | ¬ msvaAttemptSucceeds G κ Δ φ ω } ≤ (1 / 2 : ℝ≥0∞) := by
    change P { ω | msvaAttemptSucceeds G κ Δ φ ω }ᶜ ≤ (1 / 2 : ℝ≥0∞)
    rw [prob_compl_eq_one_sub hmeas]
    have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
    rw [← h12]
    exact tsub_le_tsub_left hsucc 1
  refine ⟨hfail, ?_⟩
  rw [measureReal_def]
  have hhalf_eq : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [← hhalf_eq]
  exact ENNReal.toReal_mono (by simp) hfail

/-- **Single-attempt failure probability `≤ 1/2` from Proposition C.3 (simple graphs):**
directly from `MSVA.proposition_C_3_markov` and `msvaAttemptSucceeds_measurableSet`. -/
theorem proposition_C_3_attempt_failure_le_half {V E : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : EdgeGraph V E} (hsimp : G.IsSimple) {Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring (Δ + 1) φ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    (hU : 1 ≤ (G.uncolored φ).card) :
    let P := MSVA.msvaMeasure G φ (MSVA.msvaParam Δ)
    P { ω | ¬ msvaAttemptSucceeds G (Δ + 1) Δ φ ω } ≤ (1 / 2 : ℝ≥0∞) ∧
    P.real { ω | ¬ msvaAttemptSucceeds G (Δ + 1) Δ φ ω } ≤ (1 / 2 : ℝ) := by
  intro P
  have hℓ1 : 1 ≤ MSVA.msvaParam Δ := le_trans (by omega : 1 ≤ 3) (le_max_left _ _)
  have : IsProbabilityMeasure P := MSVA.isProbabilityMeasure_msvaMeasure hU hℓ1
  have hsucc : (1 / 2 : ℝ≥0∞) ≤ P { ω | msvaAttemptSucceeds G (Δ + 1) Δ φ ω } :=
    MSVA.proposition_C_3_markov hsimp hφ hΔ hU
  have hmeas := msvaAttemptSucceeds_measurableSet G (Δ + 1) Δ φ
  have hfail : P { ω | ¬ msvaAttemptSucceeds G (Δ + 1) Δ φ ω } ≤ (1 / 2 : ℝ≥0∞) := by
    change P { ω | msvaAttemptSucceeds G (Δ + 1) Δ φ ω }ᶜ ≤ (1 / 2 : ℝ≥0∞)
    rw [prob_compl_eq_one_sub hmeas]
    have h12 : (1 : ℝ≥0∞) - 1 / 2 = 1 / 2 := by
      rw [ENNReal.sub_eq_of_eq_add (by simp)]
      rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self two_ne_zero ENNReal.ofNat_ne_top]
    rw [← h12]
    exact tsub_le_tsub_left hsucc 1
  refine ⟨hfail, ?_⟩
  rw [measureReal_def]
  have hhalf_eq : ((1 / 2 : ℝ≥0∞)).toReal = (1 / 2 : ℝ) := by simp
  rw [← hhalf_eq]
  exact ENNReal.toReal_mono (by simp) hfail

/-- Per-attempt step cutoff bound in terms of `Δ^16 · log (n / i)`:
for `2 ≤ Δ`, `1 ≤ i`, and `2 * i ≤ n`,
`(msvaCutoffSteps Δ n i : ℝ) ≤ 12902402 * Δ^16 * log (n / i)`. -/
theorem msvaCutoffSteps_le_const_mul_log {Δ n i : ℕ} (hΔ : 2 ≤ Δ) (hi : 1 ≤ i) (h2i : 2 * i ≤ n) :
    (msvaCutoffSteps Δ n i : ℝ) ≤
      12902402 * (Δ : ℝ) ^ smallDeltaExpC * Real.log ((n : ℝ) / (i : ℝ)) := by
  have hi_pos : (0 : ℝ) < (i : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2_le : (2 : ℝ) ≤ (n : ℝ) / (i : ℝ) := by
    rw [le_div_iff₀ hi_pos]
    exact_mod_cast h2i
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / (i : ℝ)) :=
    Real.log_le_log (by norm_num) h2_le
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_pos : 0 < Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have h1_le_2log : (1 : ℝ) ≤ 2 * Real.log ((n : ℝ) / (i : ℝ)) := by linarith
  have hlogPos_eq : MSVA.logPos ((n : ℝ) / (i : ℝ)) = Real.log ((n : ℝ) / (i : ℝ)) :=
    max_eq_right hlog_pos.le
  have hB_nn : 0 ≤ 2 * MSVA.msvaExpBound Δ n i := by
    have := MSVA.msvaExpBound_pos (Δ := Δ) (n := n) (lam := i) (by omega)
    linarith
  have hceil : (msvaCutoffSteps Δ n i : ℝ) < 2 * MSVA.msvaExpBound Δ n i + 1 :=
    Nat.ceil_lt_add_one hB_nn
  have hΔ16 : (1 : ℝ) ≤ (Δ : ℝ) ^ smallDeltaExpC :=
    one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ Δ))
  unfold MSVA.msvaExpBound MSVA.msvaExpConst at hceil
  rw [hlogPos_eq] at hceil
  change (msvaCutoffSteps Δ n i : ℝ) <
      2 * (2150400 * (Δ : ℝ) ^ smallDeltaExpC * (Real.log ((n : ℝ) / (i : ℝ)) + 1)) + 1 at hceil
  nlinarith

/-! ### Case 2 multi-edge MSVA model (`msvaColorAll`) -/

/-- Result of running Case 2 of Lemma C.4 (repeated Markov-cutoff MSVA attempts until every
remaining uncolored edge is colored). -/
structure MSVACase2Result (E : Type*) where
  coloring : E → Option ℕ
  succeeded : Bool
  attemptCounts : List ℕ
  totalSteps : ℕ

section MSVACase2Model

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- One edge-extension step of Case 2 of Lemma C.4 (`small-delta.tex:64-66`):
repeats Markov-cutoff MSVA attempts `attempts 0, attempts 1, …` until an attempt succeeds within
`2 · msvaExpBound Δ |V| |(G.uncolored φ)|` steps. Returns `(φ', ℓ, ℓ * cutoff, ok)`. -/
noncomputable def msvaExtendOneStep (G : EdgeGraph V E) (κ Δ : ℕ) (φ : E → Option ℕ)
    (attempts : ℕ → MSVA.MSVASample V E) : (E → Option ℕ) × ℕ × ℕ × Bool :=
  open Classical in
  if h : ∃ r : ℕ, msvaAttemptSucceeds G κ Δ φ (attempts r) then
    let r₀ := Nat.find h
    have hspec : msvaAttemptSucceeds G κ Δ φ (attempts r₀) := Nat.find_spec h
    let C := hspec.choose_spec.choose_spec.choose
    let hhappy := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.choose
    let φ' := MSVA.aug φ C hhappy.1.1.nonempty (MSVA.happyColor G κ φ C hhappy)
    let cutoff := msvaCutoffSteps Δ (Fintype.card V) (G.uncolored φ).card
    (φ', r₀ + 1, (r₀ + 1) * cutoff, true)
  else
    (φ, 0, 0, false)

/-- Specification of one Case 2 edge-extension step `msvaExtendOneStep`. -/
theorem msvaExtendOneStep_spec {G : EdgeGraph V E} {κ Δ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) (attempts : ℕ → MSVA.MSVASample V E) :
    let step := msvaExtendOneStep G κ Δ φ attempts
    G.IsPartialColoring κ step.1 ∧
    (step.2.2.2 = true ↔ ∃ r : ℕ, msvaAttemptSucceeds G κ Δ φ (attempts r)) ∧
    (step.2.2.2 = true →
      (G.uncolored step.1).card + 1 = (G.uncolored φ).card ∧
      1 ≤ step.2.1 ∧
      (∀ r < step.2.1 - 1, ¬ msvaAttemptSucceeds G κ Δ φ (attempts r)) ∧
      step.2.2.1 = step.2.1 * msvaCutoffSteps Δ (Fintype.card V) (G.uncolored φ).card) ∧
    (step.2.2.2 = false → step.1 = φ ∧ step.2.1 = 0 ∧ step.2.2.1 = 0) := by
  classical
  dsimp only [msvaExtendOneStep]
  split_ifs with h
  · dsimp only
    set r₀ := Nat.find h
    have hspec := Nat.find_spec h
    have hprops := hspec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.choose_spec
    refine ⟨hprops.2.1, ⟨fun _ => h, fun _ => rfl⟩, ?_, fun hf => by cases hf⟩
    intro _
    refine ⟨hprops.2.2.2.2.1, by omega, ?_, rfl⟩
    intro r hr
    exact Nat.find_min h (by omega : r < r₀)
  · dsimp only
    exact ⟨hφ, ⟨fun ht => (by cases ht), fun hex => absurd hex h⟩, fun ht => (by cases ht),
      fun _ => ⟨rfl, rfl, rfl⟩⟩

/-- Loop coloring `rem` remaining uncolored edges one at a time via `msvaExtendOneStep`. -/
noncomputable def msvaColorAllLoop (G : EdgeGraph V E) (κ Δ : ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    ℕ → ℕ → (E → Option ℕ) → MSVACase2Result E
  | 0, _, φ => ⟨φ, true, [], 0⟩
  | rem + 1, j, φ =>
    let step := msvaExtendOneStep G κ Δ φ (attempts j)
    let rest := msvaColorAllLoop G κ Δ attempts rem (j + 1) step.1
    ⟨rest.coloring, step.2.2.2 && rest.succeeded, step.2.1 :: rest.attemptCounts,
      step.2.2.1 + rest.totalSteps⟩

/-- **Lean model of Case 2 of Lemma C.4 (`small-delta.tex:64-66`):**
colors all `(G.uncolored χ).card` remaining uncolored edges one at a time via repeated
Markov-cutoff MSVA attempts. -/
noncomputable def msvaColorAll (G : EdgeGraph V E) (κ Δ : ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) (χ : E → Option ℕ) : MSVACase2Result E :=
  msvaColorAllLoop G κ Δ attempts (G.uncolored χ).card 0 χ

private theorem msvaColorAllLoop_spec {G : EdgeGraph V E} {κ Δ : ℕ}
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    ∀ (rem j : ℕ) (φ : E → Option ℕ),
      G.IsPartialColoring κ φ →
      (G.uncolored φ).card = rem →
      let res := msvaColorAllLoop G κ Δ attempts rem j φ
      G.IsPartialColoring κ res.coloring ∧
      res.attemptCounts.length = rem ∧
      (res.succeeded = true →
        G.IsFullColoring κ res.coloring ∧
        res.totalSteps = ∑ idx : Fin rem,
          res.attemptCounts.getD idx.val 0 *
            msvaCutoffSteps Δ (Fintype.card V) (rem - idx.val)) := by
  intro rem
  induction rem with
  | zero =>
    intro j φ hφ hcard
    dsimp only [msvaColorAllLoop]
    refine ⟨hφ, rfl, fun _ => ?_⟩
    have hemp : G.uncolored φ = ∅ := Finset.card_eq_zero.mp hcard
    refine ⟨(G.isFullColoring_iff_uncolored_empty).mpr ⟨hφ, hemp⟩, by simp⟩
  | succ rem ih =>
    intro j φ hφ hcard
    dsimp only [msvaColorAllLoop]
    have hstep := msvaExtendOneStep_spec (Δ := Δ) hφ (attempts j)
    set step := msvaExtendOneStep G κ Δ φ (attempts j)
    by_cases hok : step.2.2.2 = true
    · have hcard' : (G.uncolored step.1).card = rem := by
        have := (hstep.2.2.1 hok).1
        omega
      have hih := ih (j + 1) step.1 hstep.1 hcard'
      set rest := msvaColorAllLoop G κ Δ attempts rem (j + 1) step.1
      have hlen : (step.2.1 :: rest.attemptCounts).length = rem + 1 := by
        simp [hih.2.1]
      refine ⟨hih.1, hlen, fun hs => ?_⟩
      simp only [hok, Bool.true_and] at hs
      have hih_s := hih.2.2 hs
      refine ⟨hih_s.1, ?_⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Fin.val_succ]
      have hhead : step.2.2.1 =
          (step.2.1 :: rest.attemptCounts).getD 0 0 *
            msvaCutoffSteps Δ (Fintype.card V) (rem + 1 - 0) := by
        simp only [List.getD_cons_zero, Nat.sub_zero, ← hcard]
        exact (hstep.2.2.1 hok).2.2.2
      have htail : rest.totalSteps =
          ∑ x : Fin rem,
            (step.2.1 :: rest.attemptCounts).getD (x.val + 1) 0 *
              msvaCutoffSteps Δ (Fintype.card V) (rem + 1 - (x.val + 1)) := by
        rw [hih_s.2]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
      rw [hhead, htail]
    · have hf : step.2.2.2 = false := Bool.eq_false_iff.mpr hok
      have hlen_loop : ∀ (r k : ℕ) (ψ : E → Option ℕ),
          G.IsPartialColoring κ ψ →
          G.IsPartialColoring κ (msvaColorAllLoop G κ Δ attempts r k ψ).coloring ∧
          (msvaColorAllLoop G κ Δ attempts r k ψ).attemptCounts.length = r := by
        intro r
        induction r with
        | zero => intro _ _ hψ; exact ⟨hψ, rfl⟩
        | succ r' ihr =>
          intro k ψ hψ
          have hs := msvaExtendOneStep_spec (Δ := Δ) hψ (attempts k)
          have hnext := ihr (k + 1) _ hs.1
          exact ⟨hnext.1, by simp [msvaColorAllLoop, hnext.2]⟩
      have hrest := hlen_loop rem (j + 1) step.1 hstep.1
      refine ⟨hrest.1, by simp [hrest.2], fun hs => by simp [hf] at hs⟩

/-- **Specification of `msvaColorAll` (Case 2 of Lemma C.4):**
given any graph `G` (simple or loopless multigraph) and partial `κ`-coloring `χ` with
`l = (G.uncolored χ).card`, if every edge step succeeds (`res.succeeded = true`), then:
1. `res.coloring` is a full `κ`-edge coloring of `G`;
2. `res.totalSteps = ∑ j : Fin l, ℓ_j * msvaCutoffSteps Δ |V| (l - j)`;
3. Under `2 ≤ Δ` and `2 * l ≤ |V|`,
   `(res.totalSteps : ℝ) ≤ 12902402 * Δ^16 * ∑ j : Fin l, ℓ_j * log (|V| / (l - j))`. -/
theorem msvaColorAll_spec {G : EdgeGraph V E} {κ Δ : ℕ}
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) :
    let l := (G.uncolored χ).card
    let res := msvaColorAll G κ Δ attempts χ
    G.IsPartialColoring κ res.coloring ∧
    res.attemptCounts.length = l ∧
    (res.succeeded = true →
      G.IsFullColoring κ res.coloring ∧
      res.totalSteps = ∑ j : Fin l,
        res.attemptCounts.getD j.val 0 *
          msvaCutoffSteps Δ (Fintype.card V) (l - j.val) ∧
      (2 ≤ Δ → 2 * l ≤ Fintype.card V →
        (res.totalSteps : ℝ) ≤
          12902402 * (Δ : ℝ) ^ smallDeltaExpC *
            ∑ j : Fin l, (res.attemptCounts.getD j.val 0 : ℝ) *
              Real.log ((Fintype.card V : ℝ) / ((l - j.val : ℕ) : ℝ)))) := by
  intro l res
  have hloop := msvaColorAllLoop_spec (Δ := Δ) attempts l 0 χ hχ rfl
  refine ⟨hloop.1, hloop.2.1, fun hs => ?_⟩
  have hs' := hloop.2.2 hs
  refine ⟨hs'.1, hs'.2, fun hΔ h2l => ?_⟩
  dsimp only [res, msvaColorAll]
  rw [hs'.2, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Nat.cast_mul]
  have hcut := msvaCutoffSteps_le_const_mul_log (n := Fintype.card V) (i := l - j.val)
    hΔ (by omega) (by omega)
  have hmul := mul_le_mul_of_nonneg_left hcut
    (Nat.cast_nonneg (α := ℝ) ((msvaColorAllLoop G κ Δ attempts l 0 χ).attemptCounts.getD j.val 0))
  linarith

end MSVACase2Model

/-! ### Case 2 almost-sure termination & `ℝ≥0∞` high-probability concentration -/

/-- Explicit constant `lemmaC4Case2Const := 438681668` (`= 12902402 * 34`) for Lemma C.4, Case 2
on the `c = 16` MSVA model. -/
def lemmaC4Case2Const : ℕ := 438681668

/-- `appcExpectConst 16 2 ≤ 1` (corollary of `appcExpectConst_two_le_one_of_ge_sixteen`). -/
theorem appcExpectConst_sixteen_two_le_one : appcExpectConst smallDeltaExpC 2 ≤ 1 :=
  appcExpectConst_two_le_one_of_ge_sixteen (by decide)

/-- **Lemma C.4, Case 2 full `ℝ≥0∞` high-probability bound on the `c = 16` MSVA model**
(corollary of `lemma_C_4_case2_totalSteps_whp_ennreal_gen_mult` at `c = 16`, `C_cut = 12902402`,
`K_mult = 34`).

Departure from the paper:
1. Uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j` (`small-delta.tex:68, 89`). See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
2. Assumes no isolated vertices (`n ≤ 2 m`) instead of the paper's `m ≥ n` assumption at
   `small-delta.tex:83`. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemma_C_4_case2_totalSteps_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {n m Δ l d : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ) (hΔ : 2 ≤ Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * smallDeltaExpC) ≤ (n : ℝ) / Real.log (n : ℝ))
    (hl : l ≤ smallDeltaLam0 smallDeltaExpC n m Δ)
    (𝒢 : Fin l → Filtration ℕ m₀)
    (h𝒢0 : ∀ j : Fin l, 𝒢 j 0 = ℱ j.val)
    {F : Fin l → ℕ → Set Ω}
    (hF_meas : ∀ j : Fin l, ∀ r, MeasurableSet[𝒢 j (r + 1)] (F j r))
    (hF_fail : ∀ j : Fin l, ∀ r, ∀ B, MeasurableSet[𝒢 j r] B →
      μ.real (B ∩ F j r) ≤ μ.real B * (1 / 2 : ℝ))
    {ℓ : Fin l → Ω → ℕ}
    (hℓ_meas : ∀ j : Fin l, Measurable[ℱ (j.val + 1)] (ℓ j))
    (hℓ_sub : ∀ j : Fin l, ∀ k ≥ 1, {ω | k ≤ ℓ j ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F j r) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ ({ω | ∀ j : Fin l, ∃ r : ℕ, ω ∉ F j r} ∩
        {ω | ((∑ j : Fin l, ℓ j ω * msvaCutoffSteps Δ n (l - j.val) : ℕ) : ℝ) + 1 ≤
          ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) *
            ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)}) := by
  have hK : 3 * appcExpectConst smallDeltaExpC 2 + 32 * ((d + 2 : ℕ) : ℝ) ≤
      ((34 : ℕ) : ℝ) * ((d + 2 : ℕ) : ℝ) := by
    have h1 := appcExpectConst_sixteen_two_le_one
    have hd2 : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
    push_cast
    linarith
  have hgen := lemma_C_4_case2_totalSteps_whp_ennreal_gen_mult (c := smallDeltaExpC)
    (C_cut := 12902402) (K_mult := 34) (cutoff := msvaCutoffSteps Δ n)
    ℱ (by decide) hn hnm hhand hΔ hcase2 hl
    (fun i hi h2i => msvaCutoffSteps_le_const_mul_log hΔ hi h2i) hK
    𝒢 h𝒢0 hF_meas hF_fail hℓ_meas hℓ_sub
  exact hgen

end Vizing
