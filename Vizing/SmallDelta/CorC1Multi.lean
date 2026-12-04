module

public import Vizing.Final.MultiEulerColor
public import Vizing.SmallDelta.CorC1Simple
public import Vizing.SmallDelta.LemmaC4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model composition for Corollary C.1, part 2 (loopless multigraphs, `O(m log Δ)` w.h.p.)

This file composes the three stages of **Corollary C.1, part 2 (`small-delta.tex:9-16, 107-124`)**
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem
in Near-Linear Time* (arXiv:2410.05240v3) on loopless multigraphs without isolated vertices
(`∀ v, 0 < G.deg v`, whence `n ≤ 2 m`), using `Δ + μ` colors:

1. **Stage 1 (`multiEulerColor`, Lemma A.10)**: colors all but at most `⌈m / Δ⌉` edges (or all
   edges if `Δ ≤ 2`) in `O_d(m (log₂ Δ + 1) + 1)` steps w.h.p. via stochastic domination and
   independent Proposition 10.3 (`lemma_A_10_whp_ennreal`).
2. **Branch on `n ≤ Δ` (`Δ ≥ n` bypass)**:
   - If `n ≤ Δ`: bypass Stage 2 (`stage2Steps = 1`) and run `multiBypassStage3`, coloring all
     `≤ ⌈m / Δ⌉` uncolored edges left by Lemma A.10 directly via multigraph Vizing fans and chains
     (`multiVizingColorRemaining`) in `≤ 26 * m + 1` deterministic steps.
   - If `Δ < n`:
     - **Stage 2 (`multiSmallDeltaStage2`, multigraph Lemma C.2)**: runs `multiExtendTo` down to
       `λ₀ = smallDeltaLam0 16 n m Δ` uncolored edges in `O_d(m (log₂ Δ + 1) + 1)` steps w.h.p.
       via multigraph Lemma 10.2's union bound over multigraph Lemma 10.1 (`lemma_C_2_multi_whp_ennreal`).
     - **Stage 3 (`multiSmallDeltaStage3`, multigraph Lemma C.4)**: in Case 1 (`n / log n ≤ Δ^{32}`),
       colors all remaining edges deterministically via `multiVizingColorRemaining` in
       `≤ 1585 * (m * (log₂ Δ + 1) + 1)` steps; in Case 2 (`Δ^{32} < n / log n`), colors them via
       Markov-cutoff MSVA attempts (`msvaColorAll`), using Markov's inequality
       (`proposition_C_5_markov`), stochastic domination, and independent Proposition 10.3
       (`lemma_C_4_case2_totalSteps_whp_ennreal`).

## Main results

* `MultiSmallDeltaResult`, `multiSmallDeltaMainModel`, `multiSmallDeltaMainModel_spec`,
  `multiSmallDeltaMainModel_isMultiEdgeColoring`: top-level model and bridge to
  `IsMultiEdgeColoring es (multiMaxDegree es + maxEdgeMultiplicity es)` (`Vizing/Statement/Multigraph.lean`).
* `corC1MultiConst`, `corollary_C_1_2_tail_to_whp_arith`: explicit-constant combined arithmetic
  covering both the `Δ ≥ n` bypass and `Δ < n` (Case 1 and Case 2).
* `corollary_C_1_2_model_whp`, `corollary_C_1_2_compose_whp`, and
  `corollary_C_1_2_multigraphs_whp`: three-stage `ℝ≥0∞` high-probability compositions matching the
  exact quantifier and `max n 2` shape of `SmallDegreeMultigraphEdgeColoringStatement` in
  `Vizing/Statement/Main.lean`.

Departure from the paper:
1. `small-delta.tex:9-16` states Corollary C.1 for any multigraph, while its proofs of Lemmas C.2
   and C.4 rely on `m = Ω(n)` / `m ≥ n` (`small-delta.tex:41, 83`). This formalization assumes no
   isolated vertices (`∀ v, 0 < multiDegree es v`, implying `n ≤ 2 m`). See `corrections/paper.md`,
   "Corollary C.1, isolated vertices".
2. In `small-delta.tex:60-62, 109-123`, Case 1 of multigraph Lemma C.4 charges `O(λ₀ (Δ + n))`,
   which exceeds `O(m log Δ)` when `Δ ≫ n` in a multigraph. Bypassing Stage 2 when `n ≤ Δ` and
   coloring all `≤ ⌈m / Δ⌉` uncolored edges directly via Vizing fans and chains repairs this in
   `O(m)` deterministic steps. See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs".
3. Stage 1 (`lemma_A_10_no_isolated_whp_ennreal_cost`) requires `n ≤ 2 m` and stochastic domination
   before independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, small `m`", and
   `corrections/paper.md`, "Lemma 10.4, independence".
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Top-level model for Corollary C.1, part 2 (loopless multigraphs) -/

/-- Output of the top-level algorithm model of Corollary C.1, part 2 (loopless multigraphs). -/
structure MultiSmallDeltaResult (E : Type*) where
  coloring : E → Option ℕ
  succeeded : Bool
  bypassedStage2 : Bool
  stage1Steps : ℕ
  stage2Steps : ℕ
  stage3Steps : ℕ
  stage3UsedCase2 : Bool

namespace MultiSmallDeltaResult

variable {E : Type*}

/-- Total model steps across all three stages plus `1` top-level step. -/
def totalSteps (r : MultiSmallDeltaResult E) : ℕ :=
  r.stage1Steps + r.stage2Steps + r.stage3Steps + 1

end MultiSmallDeltaResult

section CorC1MultiModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Parametric top-level Lean model of Corollary C.1, part 2 (`small-delta.tex:107-124`)**
for an arbitrary exponent `c : ℕ` in the threshold `λ₀ = max(m / Δ^{2c}, m log n / n)`.

Departure from the paper: In `small-delta.tex:60-62, 109-123`, Case 1 of multigraph Lemma C.4
charges `O(λ₀ (Δ + n))`, which exceeds `O(m log Δ)` when `Δ ≫ n`. This model tests `n ≤ Δ` after
Stage 1 and bypasses Stage 2 via `multiBypassStage3` in `O(m)` time. See `corrections/paper.md`,
"Lemma C.4, Case 1 in multigraphs". -/
noncomputable def multiSmallDeltaMainModelGen (c : ℕ) (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    (G : EdgeGraph V E) : MultiSmallDeltaResult E :=
  let s1 := multiEulerColor ep cuf col stage1Choices G
  if Fintype.card V ≤ G.maxDeg then
    let s3 := multiBypassStage3 G s1.coloring
    ⟨s3.coloring, s3.succeeded, true, s1.totalSteps, 1, s3.totalSteps, false⟩
  else
    let s2 := multiSmallDeltaStage2 cuf col stage2Choices c G s1.coloring
    let s3 := multiSmallDeltaStage3Gen c G s2.coloring stage3Attempts
    ⟨s3.coloring, s3.succeeded, false, s1.totalSteps, s2.totalSteps, s3.totalSteps, s3.usedCase2⟩

/-- **Top-level Lean model of Corollary C.1, part 2 (`small-delta.tex:107-124`)**
specialized at `c = 16` (`smallDeltaExpC`).

Departure from the paper: In `small-delta.tex:60-62, 109-123`, Case 1 of multigraph Lemma C.4
charges `O(λ₀ (Δ + n))`, which exceeds `O(m log Δ)` when `Δ ≫ n`. When `n ≤ Δ`, this model
bypasses Stage 2 via `multiBypassStage3` to color the `≤ ⌈m / Δ⌉` remaining edges in `O(m)` time.
See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
noncomputable def multiSmallDeltaMainModel (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    (G : EdgeGraph V E) : MultiSmallDeltaResult E :=
  multiSmallDeltaMainModelGen smallDeltaExpC ep cuf col stage1Choices stage2Choices stage3Attempts G

/-- **Parametric correctness and step decomposition of `multiSmallDeltaMainModelGen c` (arbitrary `c : ℕ`).** -/
theorem multiSmallDeltaMainModelGen_spec (c : ℕ) (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    {G : EdgeGraph V E} (hno : ∀ v : V, 0 < G.deg v) :
    let res := multiSmallDeltaMainModelGen c ep cuf col stage1Choices stage2Choices stage3Attempts G
    let s1 := multiEulerColor ep cuf col stage1Choices G
    let s2 := multiSmallDeltaStage2 cuf col stage2Choices c G s1.coloring
    let s3 := multiSmallDeltaStage3Gen c G s2.coloring stage3Attempts
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam2 := (G.uncolored s2.coloring).card
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + μ) res.coloring) ∧
    (G.uncolored s1.coloring).card ≤ ceilDiv m Δ ∧
    (Δ ≤ 2 →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage1Steps ≤ 10 * m + 1 ∧ res.stage2Steps = 1 ∧ res.stage3Steps = 1 ∧
      res.totalSteps ≤ 10 * m + 4) ∧
    (3 ≤ Δ → n ≤ Δ →
      res.bypassedStage2 = true ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage2Steps = 1 ∧ res.stage3Steps ≤ 26 * m + 1) ∧
    (3 ≤ Δ → Δ < n →
      res.bypassedStage2 = false ∧
      lam2 ≤ smallDeltaLam0 c n m Δ ∧
      ((n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) →
        res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
        res.stage3Steps ≤ lemmaC4Case1MultiConstGen c 12 * (m * (Nat.log 2 Δ + 1) + 1)) ∧
      ((Δ : ℝ) ^ (2 * c) < (n : ℝ) / Real.log (n : ℝ) →
        (lam2 = 0 ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧ res.stage3Steps = 1) ∨
        (1 ≤ lam2 ∧ res.stage3UsedCase2 = true ∧ s3.attemptCounts.length = lam2 ∧
          (res.succeeded = true →
            res.stage3Steps = (∑ j : Fin lam2,
              s3.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam2 - j.val)) + 1)))) := by
  intro res s1 s2 s3 n m Δ μ lam2
  have hs1 := lemma_A_10_model ep cuf col stage1Choices G
  by_cases hnΔ : n ≤ Δ
  · have hres_eq : res = ⟨(multiBypassStage3 G s1.coloring).coloring,
        (multiBypassStage3 G s1.coloring).succeeded, true, s1.totalSteps, 1,
        (multiBypassStage3 G s1.coloring).totalSteps, false⟩ := by
      unfold res multiSmallDeltaMainModelGen
      exact ite_eq_left_iff.mpr fun h => absurd hnΔ h
    have hbyp := multiBypassStage3_spec hs1.1
    rw [hres_eq]
    dsimp only
    refine ⟨hbyp.1.1, fun _ => hbyp.1, hs1.2.1, ?_, ?_, fun _ hlt => by omega⟩
    · intro hΔ2
      have hbase1 : (G.uncolored s1.coloring).card = 0 ∧ s1.subproblems = [] ∧
          s1.totalSteps ≤ 10 * m + 1 := hs1.2.2.1 hΔ2
      have hbyp0 : (multiBypassStage3 G s1.coloring).totalSteps = 1 := hbyp.2.2.2.1 hbase1.1
      refine ⟨hbyp.2.2.1, rfl, hbase1.2.2, rfl, hbyp0, ?_⟩
      change s1.totalSteps + 1 + (multiBypassStage3 G s1.coloring).totalSteps + 1 ≤ 10 * m + 4
      omega
    · intro hΔ3 _
      refine ⟨rfl, hbyp.2.2.1, rfl, rfl, hbyp.2.2.2.2 (by omega) hnΔ hs1.2.1⟩
  · have hΔlt : Δ < n := by omega
    have hres_eq : res = ⟨s3.coloring, s3.succeeded, false, s1.totalSteps, s2.totalSteps,
        s3.totalSteps, s3.usedCase2⟩ := by
      unfold res multiSmallDeltaMainModelGen
      exact ite_eq_right_iff.mpr fun h => absurd h hnΔ
    have hs2 := lemma_C_2_multi_model cuf col stage2Choices c hs1.1
    have hs3 := lemma_C_4_multi_model_gen c hno hs2.1 hs2.2.1 stage3Attempts
    rw [hres_eq]
    dsimp only
    refine ⟨hs3.1, hs3.2.1, hs1.2.1, ?_, fun _ hle => absurd hle hnΔ, ?_⟩
    · intro hΔ2
      have hbase1 : (G.uncolored s1.coloring).card = 0 ∧ s1.subproblems = [] ∧
          s1.totalSteps ≤ 10 * m + 1 := hs1.2.2.1 hΔ2
      have hlam1_le : (G.uncolored s1.coloring).card ≤ smallDeltaLam0 c n m Δ := by
        have := one_le_smallDeltaLam0 c n m Δ
        omega
      have hbase2 : s2.numIters = 0 ∧ s2.detSteps = 1 ∧ s2.randSteps = 0 ∧ s2.totalSteps = 1 :=
        hs2.2.2.2.2.1 hlam1_le
      have hlam2_zero : lam2 = 0 := by
        have hle : lam2 ≤ (G.uncolored s1.coloring).card := hs2.2.2.1
        omega
      have hbase3 : s3.usedCase2 = false ∧ s3.succeeded = true ∧ s3.totalSteps = 1 :=
        hs3.2.2.1 hlam2_zero
      refine ⟨hbase3.2.1, hbase3.1, hbase1.2.2, hbase2.2.2.2, hbase3.2.2, ?_⟩
      change s1.totalSteps + s2.totalSteps + s3.totalSteps + 1 ≤ 10 * m + 4
      omega
    · intro hΔ3 _
      refine ⟨rfl, hs2.2.1, ?_, ?_⟩
      · intro hcase1
        have hc1 := hs3.2.2.2.1 (by omega) (by omega) hcase1
        exact ⟨hc1.2.1, hc1.1, hc1.2.2⟩
      · intro hcase2
        rcases Nat.eq_zero_or_pos lam2 with h0 | hpos
        · have hc0 := hs3.2.2.1 h0
          exact Or.inl ⟨h0, hc0.2.1, hc0.1, hc0.2.2⟩
        · have hc2 := hs3.2.2.2.2 (by omega) (by omega) hcase2 hpos
          exact Or.inr ⟨hpos, hc2.1, hc2.2.1, hc2.2.2⟩

/-- **Correctness and step decomposition of `multiSmallDeltaMainModel` (Corollary C.1, part 2, `c = 16`).** -/
theorem multiSmallDeltaMainModel_spec (ep : MultiEulerPartitionAlgo V E)
    (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    {G : EdgeGraph V E} (hno : ∀ v : V, 0 < G.deg v) :
    let res := multiSmallDeltaMainModel ep cuf col stage1Choices stage2Choices stage3Attempts G
    let s1 := multiEulerColor ep cuf col stage1Choices G
    let s2 := multiSmallDeltaStage2 cuf col stage2Choices smallDeltaExpC G s1.coloring
    let s3 := multiSmallDeltaStage3 G s2.coloring stage3Attempts
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam2 := (G.uncolored s2.coloring).card
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + μ) res.coloring) ∧
    (G.uncolored s1.coloring).card ≤ ceilDiv m Δ ∧
    (Δ ≤ 2 →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage1Steps ≤ 10 * m + 1 ∧ res.stage2Steps = 1 ∧ res.stage3Steps = 1 ∧
      res.totalSteps ≤ 10 * m + 4) ∧
    (3 ≤ Δ → n ≤ Δ →
      res.bypassedStage2 = true ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage2Steps = 1 ∧ res.stage3Steps ≤ 26 * m + 1) ∧
    (3 ≤ Δ → Δ < n →
      res.bypassedStage2 = false ∧
      lam2 ≤ smallDeltaLam0 smallDeltaExpC n m Δ ∧
      ((n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) →
        res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
        res.stage3Steps ≤ lemmaC4Case1MultiConst * (m * (Nat.log 2 Δ + 1) + 1)) ∧
      ((Δ : ℝ) ^ (2 * smallDeltaExpC) < (n : ℝ) / Real.log (n : ℝ) →
        (lam2 = 0 ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧ res.stage3Steps = 1) ∨
        (1 ≤ lam2 ∧ res.stage3UsedCase2 = true ∧ s3.attemptCounts.length = lam2 ∧
          (res.succeeded = true →
            res.stage3Steps = (∑ j : Fin lam2,
              s3.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam2 - j.val)) + 1)))) :=
  multiSmallDeltaMainModelGen_spec smallDeltaExpC ep cuf col stage1Choices stage2Choices
    stage3Attempts hno

/-- **Bridge to `IsMultiEdgeColoring` (`Vizing/Statement/Multigraph.lean`) for Corollary C.1,
part 2:**
whenever `multiSmallDeltaMainModel` succeeds on `EdgeGraph.ofEdgeList es hloop` (under
`IsLoopless es` and `∀ v, 0 < multiDegree es v`), its output coloring gives a valid
`(multiMaxDegree es + maxEdgeMultiplicity es)`-edge coloring of the multigraph `es`. -/
theorem multiSmallDeltaMainModel_isMultiEdgeColoring {n : ℕ} {es : List (Fin n × Fin n)}
    (hloop : IsLoopless es) (hno : ∀ v : Fin n, 0 < multiDegree es v)
    (ep : MultiEulerPartitionAlgo (Fin n) (Fin es.length))
    (cuf : MultiConstructUFansAlgo (Fin n) (Fin es.length))
    (col : MultiColorUFansAlgo (Fin n) (Fin es.length))
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample (Fin n) (Fin es.length)) :
    let G := EdgeGraph.ofEdgeList es hloop
    let res := multiSmallDeltaMainModel ep cuf col stage1Choices stage2Choices stage3Attempts G
    res.succeeded = true →
    IsMultiEdgeColoring es (multiMaxDegree es + maxEdgeMultiplicity es)
        (fun i => (res.coloring i).getD 0) ∧
      ∀ i : Fin es.length, res.coloring i = some ((res.coloring i).getD 0) := by
  intro G res hs
  have hspec := multiSmallDeltaMainModel_spec ep cuf col stage1Choices stage2Choices stage3Attempts
    (no_isolated_ofEdgeList hloop hno)
  have hfull : G.IsFullColoring (multiMaxDegree es + maxEdgeMultiplicity es) res.coloring := by
    rw [← EdgeGraph.maxDeg_ofEdgeList es hloop, ← EdgeGraph.maxMult_ofEdgeList es hloop]
    exact hspec.2.1 hs
  exact EdgeGraph.isMultiEdgeColoring_of_isFullColoring hfull

end CorC1MultiModel

/-! ### Stage 1 `ℝ≥0∞`-cost bounds for multigraphs (Lemma A.10 under `n ≤ 2 m`) -/

/-- **Lemma A.10 failure-event bound for `ℝ≥0∞`-valued program costs under `n ≤ 2 m` (Stage 1 of
Corollary C.1, part 2):** alias of `lemma_10_4_no_isolated_bad_ennreal_cost`. -/
theorem lemma_A_10_no_isolated_bad_ennreal_cost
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
    μ {ω | ENNReal.ofReal Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ ≤
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ :=
  lemma_10_4_no_isolated_bad_ennreal_cost ℱ hC4 hΔ hΔm hnm hTdet hX_meas hα hβ hratio htail hT₀

/-- **Lemma A.10 high-probability bound for `ℝ≥0∞`-valued program costs under `n ≤ 2 m`**
(deriving a.s. finiteness automatically from `htail`, complementing `lemma_A_10_whp_ennreal_cost`
in `Vizing/Final/ProgramCompositions.lean`).

Departure from the paper:
1. As in Lemma 10.4 (`logn.tex:112-115, 145-146`), obtaining `O(d m log Δ)` w.h.p. requires the
   no-isolated-vertex hypothesis `n ≤ 2 m`, since the unconditional claim fails when `m ≪ n`. See
   `corrections/paper.md`, "Lemma 10.4, small `m`".
2. Subproblem runtimes are dependent, so the underlying tail bound applies stochastic domination
   before independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, independence". -/
theorem lemma_A_10_no_isolated_whp_ennreal_cost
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
        ((3204 * C_eul * (d + 2) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)} :=
  lemma_10_4_no_isolated_whp_ennreal_cost ℱ hC4 hΔ hΔm hnm hTdet hX_meas hα hβ hratio htail hT₀

/-! ### Explicit combined three-stage arithmetic for Corollary C.1, part 2 -/

/-- Parametric explicit time constant `K(c, C_viz, C_bypass, C_cut, ..., d)` for Corollary C.1,
part 2 across all three stages (arbitrary exponent `c ≥ 1`, per-edge multigraph Vizing constant
`C_viz : ℕ`, `n ≤ Δ` bypass constant `C_bypass : ℕ`, and Case 2 cutoff constant `C_cut : ℕ`). -/
def corC1MultiConstGen (c C_viz C_bypass C_cut cufDenom D_dec constEuler constCuf constAct
    constIter constSucc d : ℕ) : ℕ :=
  let C_eul := multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc
  let C_uf := colorUFansConstUf constAct constIter constSucc
  let C_c2 := lemmaC2ConstGen c cufDenom D_dec constCuf C_uf
  (3204 * C_eul + C_c2 + lemmaC4Case2ConstGen C_cut) * (d + 2) +
    max (lemmaC4Case1MultiConstGen c C_viz) (C_bypass + 1) + 3

/-- **Parametric combined Corollary C.1, part 2 tail-to-w.h.p. arithmetic (arbitrary `c ≥ 1`,
per-edge multigraph Vizing constant `C_viz : ℕ`, `n ≤ Δ` bypass constant `C_bypass : ℕ`, and
cutoff constant `C_cut : ℕ`):** covers both the `n ≤ Δ` bypass and `Δ < n` (Case 1 and Case 2) for
both the `c = 16`, `C_viz = 12`, `C_bypass = 26` MSVA model and WordRAM programs with arbitrary
constants. -/
theorem corollary_C_1_2_tail_to_whp_arith_gen {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hno : ∀ v : V, 0 < G.deg v) (hΔ3 : 3 ≤ G.maxDeg)
    {c C_viz C_bypass C_cut cufDenom D_dec constEuler constCuf constAct constIter constSucc lam1 d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam1_hi : lam1 ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam0 := smallDeltaLam0 c n m Δ
    let C_uf := colorUFansConstUf constAct constIter constSucc
    let K_alg := corC1MultiConstGen c C_viz C_bypass C_cut cufDenom D_dec constEuler constCuf
      constAct constIter constSucc d
    ∃ δ_eul δ_c2 : ℝ,
      0 < δ_eul ∧ 0 < δ_c2 ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (Δ < n → Real.exp (-(δ_c2 * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if n ≤ Δ then
          (1 : ℝ) + ((C_bypass * m + 1 : ℕ) : ℝ)
         else
          (if lam0 < lam1 then
            (1 + δ_c2) * (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0)
           else 1) +
          (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) then
            ((lemmaC4Case1MultiConstGen c C_viz * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
           else
            ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))) + 1 ≤
        (K_alg : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro n m Δ lam0 C_uf K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  set C_eul := multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc
  have heul := lemma_A_10_whp_arith (C_eul := C_eul) (d := d) hΔ3 hΔm hnm hT₀_eul
  refine ⟨(800 * (d + 2) : ℝ), 400 * ((d + 2 : ℕ) : ℝ),
    heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · intro hΔlt
    have hn2 : 2 ≤ n := by omega
    rw [Nat.max_eq_left hn2]
    exact lemma_C_2_tail (d := d + 2) hn2 hnm
      (mul_log_div_le_smallDeltaLam0 c n m Δ) le_rfl
  · set F : ℝ := ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)
    set M_s3 : ℕ := max (lemmaC4Case1MultiConstGen c C_viz) (C_bypass + 1)
    have hF_ge1 : (1 : ℝ) ≤ F := by
      unfold F; exact_mod_cast (by omega : 1 ≤ m * (Nat.log 2 Δ + 1) + 1)
    have hF_nn : 0 ≤ F := by linarith
    have hb1 : (1 + (800 * (d + 2) : ℝ)) * (2 * T₀_eul) ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * F := heul.2.2
    have hK_eq : (K_alg : ℝ) =
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) +
        ((lemmaC2ConstGen c cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) +
        ((lemmaC4Case2ConstGen C_cut * (d + 2) + M_s3 + 1 : ℕ) : ℝ) + 1 := by
      unfold K_alg corC1MultiConstGen C_eul C_uf M_s3
      push_cast
      ring
    have hle_c1 : (lemmaC4Case1MultiConstGen c C_viz : ℝ) ≤ (M_s3 : ℝ) := by
      exact_mod_cast le_max_left (lemmaC4Case1MultiConstGen c C_viz) (C_bypass + 1)
    have hle_byp : ((C_bypass + 1 : ℕ) : ℝ) ≤ (M_s3 : ℝ) := by
      exact_mod_cast le_max_right (lemmaC4Case1MultiConstGen c C_viz) (C_bypass + 1)
    split_ifs with hnΔ hgt hcase1
    · have hbyp : (1 : ℝ) + ((C_bypass * m + 1 : ℕ) : ℝ) ≤ ((C_bypass + 1 : ℕ) : ℝ) * F := by
        have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 3 ≤ m by omega)
        have hlog_ge1 : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
        have hm_le : (m : ℝ) ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by nlinarith
        have hcb_nn : (0 : ℝ) ≤ (C_bypass : ℝ) := Nat.cast_nonneg _
        unfold F; push_cast; nlinarith
      have hK_ge : ((3204 * C_eul * (d + 2) : ℕ) : ℝ) + ((C_bypass + 1 : ℕ) : ℝ) + 1 ≤ (K_alg : ℝ) := by
        rw [hK_eq]
        push_cast at hle_byp ⊢
        have h1 : (0 : ℝ) ≤ (lemmaC2ConstGen c cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        have h2 : (0 : ℝ) ≤ (lemmaC4Case2ConstGen C_cut : ℝ) * ((d : ℝ) + 2) := by positivity
        nlinarith
      linarith [mul_le_mul_of_nonneg_right hK_ge hF_nn]
    · have hc2 := lemma_C_2_whp_arith_gen (c := c) (cufDenom := cufDenom)
        (D_dec := D_dec) (constCuf := constCuf) (constUf := C_uf) (d := d)
        hc hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
      have hle2 : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
            (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0) ≤
          ((lemmaC2ConstGen c cufDenom D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
        hc2.2.2.2
      have hb3 : ((lemmaC4Case1MultiConstGen c C_viz * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) ≤
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + M_s3 + 1 : ℕ) : ℝ) * F := by
        rw [Nat.cast_mul]
        change (lemmaC4Case1MultiConstGen c C_viz : ℝ) * F ≤ _
        have hnn : (0 : ℝ) ≤ (lemmaC4Case2ConstGen C_cut : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        push_cast; nlinarith
      rw [hK_eq]; push_cast at hle2 hb1 hb3 ⊢; linarith
    · have hc2 := lemma_C_2_whp_arith_gen (c := c) (cufDenom := cufDenom)
        (D_dec := D_dec) (constCuf := constCuf) (constUf := C_uf) (d := d)
        hc hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
      have hle2 : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
            (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0) ≤
          ((lemmaC2ConstGen c cufDenom D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
        hc2.2.2.2
      have hb3 : ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) * F ≤
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + M_s3 + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤ (M_s3 : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      rw [hK_eq]; push_cast at hle2 hb1 hb3 ⊢; linarith
    · have hb2 : (1 : ℝ) ≤
          ((lemmaC2ConstGen c cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤
            (lemmaC2ConstGen c cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by positivity
        push_cast; nlinarith
      have hb3 : ((lemmaC4Case1MultiConstGen c C_viz * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) ≤
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + M_s3 + 1 : ℕ) : ℝ) * F := by
        rw [Nat.cast_mul]
        change (lemmaC4Case1MultiConstGen c C_viz : ℝ) * F ≤ _
        have hnn : (0 : ℝ) ≤ (lemmaC4Case2ConstGen C_cut : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        push_cast; nlinarith
      rw [hK_eq]; linarith
    · have hb2 : (1 : ℝ) ≤
          ((lemmaC2ConstGen c cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤
            (lemmaC2ConstGen c cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by positivity
        push_cast; nlinarith
      have hb3 : ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) * F ≤
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + M_s3 + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤ (M_s3 : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      rw [hK_eq]; linarith

/-- Explicit time constant `K(d)` for Corollary C.1, part 2 across all three stages (`c = 16`). -/
def corC1MultiConst (cufDenom D_dec constEuler constCuf constAct constIter constSucc d : ℕ) : ℕ :=
  let C_eul := multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc
  let C_uf := colorUFansConstUf constAct constIter constSucc
  let C_c2 := lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf
  (3204 * C_eul + C_c2 + lemmaC4Case2Const) * (d + 2) + lemmaC4Case1MultiConst + 3

/-- **Combined Corollary C.1, part 2 tail-to-w.h.p. arithmetic (one algorithm for all `d : ℕ`):**
on any loopless multigraph `G` without isolated vertices (`∀ v, 0 < G.deg v`, `Δ ≥ 3`), given
`T₀_eul ≤ C_eul · m · (log₂ Δ + 1)` and `lam1 ≤ ⌈m / Δ⌉`:
- Stage 1 (`δ_eul = 800 (d + 2)`) has tail probability `≤ ((max n 2) ^ (d + 2))⁻¹` (including
  `n = 2, 3`);
- When `Δ < n`, Stage 2 (`δ_c2 = 400 (d + 2)`) also has tail probability `≤ ((max n 2) ^ (d + 2))⁻¹`;
- In BOTH branches (`n ≤ Δ` bypass and `Δ < n` Case 1 / Case 2), the combined step budget is at
  most `corC1MultiConst ... d * (m * (Nat.log 2 Δ + 1) + 1)`. -/
theorem corollary_C_1_2_tail_to_whp_arith {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hno : ∀ v : V, 0 < G.deg v) (hΔ3 : 3 ≤ G.maxDeg)
    {cufDenom D_dec constEuler constCuf constAct constIter constSucc lam1 d : ℕ}
    (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam1_hi : lam1 ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam0 := smallDeltaLam0 smallDeltaExpC n m Δ
    let C_uf := colorUFansConstUf constAct constIter constSucc
    let K_alg := corC1MultiConst cufDenom D_dec constEuler constCuf constAct constIter constSucc d
    ∃ δ_eul δ_c2 : ℝ,
      0 < δ_eul ∧ 0 < δ_c2 ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (Δ < n → Real.exp (-(δ_c2 * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if n ≤ Δ then
          (1 : ℝ) + ((26 * m + 1 : ℕ) : ℝ)
         else
          (if lam0 < lam1 then
            (1 + δ_c2) * (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0)
           else 1) +
          (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) then
            ((lemmaC4Case1MultiConst * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
           else
            ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))) + 1 ≤
        (K_alg : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro n m Δ lam0 C_uf K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  set C_eul := multiEulerTotalConst cufDenom D_dec constEuler constCuf constAct constIter constSucc
  have heul := lemma_A_10_whp_arith (C_eul := C_eul) (d := d) hΔ3 hΔm hnm hT₀_eul
  refine ⟨(800 * (d + 2) : ℝ), 400 * ((d + 2 : ℕ) : ℝ),
    heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · intro hΔlt
    have hn2 : 2 ≤ n := by omega
    rw [Nat.max_eq_left hn2]
    exact lemma_C_2_tail (d := d + 2) hn2 hnm
      (mul_log_div_le_smallDeltaLam0 smallDeltaExpC n m Δ) le_rfl
  · set F : ℝ := ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)
    have hF_ge1 : (1 : ℝ) ≤ F := by
      unfold F; exact_mod_cast (by omega : 1 ≤ m * (Nat.log 2 Δ + 1) + 1)
    have hF_nn : 0 ≤ F := by linarith
    have hb1 : (1 + (800 * (d + 2) : ℝ)) * (2 * T₀_eul) ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * F := heul.2.2
    have hK_eq : (K_alg : ℝ) =
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) +
        ((lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) +
        ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1MultiConst + 1 : ℕ) : ℝ) + 1 := by
      unfold K_alg corC1MultiConst C_eul C_uf
      push_cast
      ring
    split_ifs with hnΔ hgt hcase1
    · have h26 : (1 : ℝ) + ((26 * m + 1 : ℕ) : ℝ) ≤ ((27 : ℕ) : ℝ) * F := by
        have hm_le : (m : ℝ) ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by
          have : (1 : ℝ) ≤ (Nat.log 2 Δ : ℝ) + 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 Δ)]
          nlinarith [Nat.cast_nonneg (α := ℝ) m]
        unfold F; push_cast; nlinarith
      have hK_ge : ((3204 * C_eul * (d + 2) : ℕ) : ℝ) + ((27 : ℕ) : ℝ) + 1 ≤ (K_alg : ℝ) := by
        rw [hK_eq]
        unfold lemmaC4Case1MultiConst lemmaC4Case1MultiConstGen smallDeltaExpC
        push_cast
        have h1 : (0 : ℝ) ≤ (lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        have h2 : (0 : ℝ) ≤ (lemmaC4Case2Const : ℝ) * ((d : ℝ) + 2) := by positivity
        nlinarith
      nlinarith
    · have hc2 := lemma_C_2_whp_arith_gen (c := smallDeltaExpC) (cufDenom := cufDenom)
        (D_dec := D_dec) (constCuf := constCuf) (constUf := C_uf) (d := d)
        (by decide) hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
      have hle2 : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
            (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0) ≤
          ((lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
        hc2.2.2.2
      have hb3 : ((lemmaC4Case1MultiConst * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) ≤
          ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1MultiConst + 1 : ℕ) : ℝ) * F := by
        rw [Nat.cast_mul]
        change (lemmaC4Case1MultiConst : ℝ) * F ≤ _
        have hnn : (0 : ℝ) ≤ (lemmaC4Case2Const : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        push_cast; nlinarith
      rw [hK_eq]; push_cast at hle2 hb1 hb3 ⊢; nlinarith
    · have hc2 := lemma_C_2_whp_arith_gen (c := smallDeltaExpC) (cufDenom := cufDenom)
        (D_dec := D_dec) (constCuf := constCuf) (constUf := C_uf) (d := d)
        (by decide) hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
      have hle2 : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
            (2 * extendToT0Gen cufDenom D_dec constCuf C_uf m Δ lam1 lam0) ≤
          ((lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
        hc2.2.2.2
      have hb3 : ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) * F ≤
          ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1MultiConst + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤ (lemmaC4Case1MultiConst : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      rw [hK_eq]; push_cast at hle2 hb1 hb3 ⊢; nlinarith
    · have hb2 : (1 : ℝ) ≤
          ((lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤
            (lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        push_cast; nlinarith
      have hb3 : ((lemmaC4Case1MultiConst * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) ≤
          ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1MultiConst + 1 : ℕ) : ℝ) * F := by
        rw [Nat.cast_mul]
        change (lemmaC4Case1MultiConst : ℝ) * F ≤ _
        have hnn : (0 : ℝ) ≤ (lemmaC4Case2Const : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        push_cast; nlinarith
      rw [hK_eq]; nlinarith
    · have hb2 : (1 : ℝ) ≤
          ((lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤
            (lemmaC2ConstGen smallDeltaExpC cufDenom D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        push_cast; nlinarith
      have hb3 : ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) * F ≤
          ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1MultiConst + 1 : ℕ) : ℝ) * F := by
        have hnn : (0 : ℝ) ≤ (lemmaC4Case1MultiConst : ℝ) := Nat.cast_nonneg _
        push_cast; nlinarith
      rw [hK_eq]; nlinarith

/-! ### Three-stage `ℝ≥0∞` high-probability compositions for Corollary C.1, part 2 -/

/-- **Concrete per-multigraph three-stage `ℝ≥0∞` composition for Corollary C.1, part 2:**
combines Stage 1 (`lemma_A_10_whp_ennreal`), Stage 2 (`lemma_C_2_multi_whp_ennreal`, or `0` failure
in the `Δ ≥ n` bypass), and Stage 3 (`lemma_C_4_case2_totalSteps_whp_ennreal`, or `0` failure in
Case 1 / `Δ ≥ n` bypass) via `compose_three_stages_seq_absorb`.

Departure from the paper:
1. `small-delta.tex:9-16` states Corollary C.1 without excluding isolated vertices, whereas Lemmas
   C.2 and C.4 rely on `m = Ω(n)` / `m ≥ n` (`small-delta.tex:41, 83`). The Stage 1–3 failure
   bounds composed here assume no isolated vertices (`n ≤ 2 m`). See `corrections/paper.md`,
   "Corollary C.1, isolated vertices".
2. When `Δ ≥ n`, multigraph Lemma C.4 Case 1's `O(λ₀ (Δ + n))` exceeds `O(m log Δ)`, so this
   composition incorporates the `Δ ≥ n` bypass (`multiBypassStage3`). See `corrections/paper.md`,
   "Lemma C.4, Case 1 in multigraphs". -/
theorem corollary_C_1_2_model_whp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n m Δ d K₁ K₂ K₃ : ℕ}
    {Target : ℕ → Set Ω}
    {Bad₁ Bad₂ Bad₃ : Set Ω}
    (hgood : Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃ᶜ ⊆
      Target ((K₁ + K₂ + K₃) * (m * (Nat.log 2 Δ + 1) + 1)))
    (h₁ : μ Bad₁ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₂ : μ (Bad₁ᶜ ∩ Bad₂) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)
    (h₃ : μ (Bad₁ᶜ ∩ Bad₂ᶜ ∩ Bad₃) ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
      μ (Target ((K₁ + K₂ + K₃) * (m * (Nat.log 2 Δ + 1) + 1))) :=
  compose_three_stages_seq_absorb hgood h₁ h₂ h₃

/-- **Three-stage high-probability composition for Corollary C.1, part 2 (general family):**
directly invokes `Vizing.compose_three_stages_whp` (`Vizing/SmallDelta/Compose.lean`) with time
scale `f x = m x * (Nat.log 2 (Δ x) + 1) + 1`. -/
theorem corollary_C_1_2_compose_whp {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (n m Δ : ι → ℕ) (Target : ι → ℕ → Set Ω)
    (Bad₁ Bad₂ Bad₃ : ι → ℕ → Set Ω)
    (hTarget_mono : ∀ x {T₁ T₂}, T₁ ≤ T₂ → Target x T₁ ⊆ Target x T₂)
    (hcombine : ∀ x B₁ B₂ B₃,
      (Bad₁ x B₁)ᶜ ∩ (Bad₂ x B₂)ᶜ ∩ (Bad₃ x B₃)ᶜ ⊆ Target x (B₁ + B₂ + B₃))
    (hstage₁ : ∀ d' : ℕ, ∃ K₁ : ℕ, ∀ x : ι,
      μ (Bad₁ x (K₁ * (m x * (Nat.log 2 (Δ x) + 1) + 1))) ≤
        (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₂ : ∀ d' : ℕ, ∃ K₂ : ℕ, ∀ x : ι, ∀ B₁ : ℕ,
      μ ((Bad₁ x B₁)ᶜ ∩ Bad₂ x (K₂ * (m x * (Nat.log 2 (Δ x) + 1) + 1))) ≤
        (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₃ : ∀ d' : ℕ, ∃ K₃ : ℕ, ∀ x : ι, ∀ B₁ B₂ : ℕ,
      μ ((Bad₁ x B₁)ᶜ ∩ (Bad₂ x B₂)ᶜ ∩ Bad₃ x (K₃ * (m x * (Nat.log 2 (Δ x) + 1) + 1))) ≤
        (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹) :
    ∀ d : ℕ, ∃ K : ℕ, ∀ x : ι,
      1 - (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        μ (Target x (K * (m x * (Nat.log 2 (Δ x) + 1) + 1))) :=
  compose_three_stages_whp n (fun x => m x * (Nat.log 2 (Δ x) + 1) + 1) Target
    hTarget_mono Bad₁ Bad₂ Bad₃ hcombine hstage₁ hstage₂ hstage₃

/-- **Three-stage high-probability composition quantified over all loopless multigraphs without
isolated vertices (`SmallDegreeMultigraphEdgeColoringStatement` shape, `Vizing/Statement/Main.lean`):**
for every `d : ℕ` there exists `K : ℕ` (independent of the multigraph) such that on every loopless
edge list `es : List (Fin n × Fin n)` with `∀ v, 0 < multiDegree es v`,
`1 - (max n 2)^{-d} ≤ μ (Target n es (K * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1)))`.

Departure from the paper:
1. `small-delta.tex:9-16` states Corollary C.1 for any multigraph, whereas its proofs of Lemmas C.2
   and C.4 rely on `m = Ω(n)` / `m ≥ n` (`small-delta.tex:41, 83`). This theorem assumes no isolated
   vertices (`∀ v, 0 < multiDegree es v`, implying `n ≤ 2 m`). See `corrections/paper.md`,
   "Corollary C.1, isolated vertices".
2. For multigraphs with `Δ ≥ n`, Lemma C.4 Case 1's `O(λ₀ (Δ + n))` exceeds `O(m log Δ)`, so Stage
   2 is bypassed (`multiBypassStage3`) and the `≤ ⌈m / Δ⌉` remaining edges are colored directly in
   `O(m)` time. See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem corollary_C_1_2_multigraphs_whp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (Target : ∀ (n : ℕ), List (Fin n × Fin n) → ℕ → Set Ω)
    (Bad₁ Bad₂ Bad₃ : ∀ (n : ℕ), List (Fin n × Fin n) → ℕ → Set Ω)
    (hTarget_mono : ∀ (n : ℕ) (es : List (Fin n × Fin n)) {T₁ T₂},
      T₁ ≤ T₂ → Target n es T₁ ⊆ Target n es T₂)
    (hcombine : ∀ (n : ℕ) (es : List (Fin n × Fin n)),
      IsLoopless es → (∀ v, 0 < multiDegree es v) → ∀ B₁ B₂ B₃,
        (Bad₁ n es B₁)ᶜ ∩ (Bad₂ n es B₂)ᶜ ∩ (Bad₃ n es B₃)ᶜ ⊆
          Target n es (B₁ + B₂ + B₃))
    (hstage₁ : ∀ d' : ℕ, ∃ K₁ : ℕ,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)),
        IsLoopless es → (∀ v, 0 < multiDegree es v) →
        μ (Bad₁ n es (K₁ * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₂ : ∀ d' : ℕ, ∃ K₂ : ℕ,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)),
        IsLoopless es → (∀ v, 0 < multiDegree es v) → ∀ B₁ : ℕ,
        μ ((Bad₁ n es B₁)ᶜ ∩
            Bad₂ n es (K₂ * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₃ : ∀ d' : ℕ, ∃ K₃ : ℕ,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)),
        IsLoopless es → (∀ v, 0 < multiDegree es v) → ∀ B₁ B₂ : ℕ,
        μ ((Bad₁ n es B₁)ᶜ ∩ (Bad₂ n es B₂)ᶜ ∩
            Bad₃ n es (K₃ * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹) :
    ∀ d : ℕ, ∃ K : ℕ,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)),
        IsLoopless es → (∀ v, 0 < multiDegree es v) →
          1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
            μ (Target n es (K * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1))) := by
  intro d
  obtain ⟨K₁, hK₁⟩ := hstage₁ (d + 2)
  obtain ⟨K₂, hK₂⟩ := hstage₂ (d + 2)
  obtain ⟨K₃, hK₃⟩ := hstage₃ (d + 2)
  refine ⟨K₁ + K₂ + K₃, fun n es hloop hno => ?_⟩
  set f := es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1
  have hsum : K₁ * f + K₂ * f + K₃ * f = (K₁ + K₂ + K₃) * f := by ring
  have hsub : (Bad₁ n es (K₁ * f))ᶜ ∩ (Bad₂ n es (K₂ * f))ᶜ ∩ (Bad₃ n es (K₃ * f))ᶜ ⊆
      Target n es ((K₁ + K₂ + K₃) * f) :=
    Set.Subset.trans (hcombine n es hloop hno (K₁ * f) (K₂ * f) (K₃ * f))
      (hTarget_mono n es (le_of_eq hsum))
  exact compose_three_stages_seq_absorb hsub (hK₁ n es hloop hno)
    (hK₂ n es hloop hno (K₁ * f)) (hK₃ n es hloop hno (K₁ * f) (K₂ * f))

end Vizing
