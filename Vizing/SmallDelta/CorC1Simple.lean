module

public import Vizing.Final.MainModel
public import Vizing.SmallDelta.LemmaC2Cost
public import Vizing.SmallDelta.LemmaC4
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model composition for Corollary C.1, part 1 (simple graphs, `O(m log Δ)` w.h.p.)

This file composes the three stages of **Corollary C.1, part 1 (`small-delta.tex:9-16, 103-105`)**
of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem
in Near-Linear Time* (arXiv:2410.05240v3) on simple graphs without isolated vertices (`∀ v, 0 < G.deg v`,
whence `n ≤ 2 m`):

1. **Stage 1 (`eulerColor`, Lemma 10.4)**: colors all but at most `⌈m / Δ⌉` edges (or all edges if
   `Δ ≤ 2`) in `O_d(m (log₂ Δ + 1) + 1)` steps w.h.p. via stochastic domination and independent
   Proposition 10.3 (`lemma_10_4_no_isolated_whp_ennreal`).
2. **Stage 2 (`smallDeltaStage2`, Lemma C.2)**: runs `Extend-To` down to
   `λ₀ = smallDeltaLam0 16 n m Δ = max 1 ⌈max(m / Δ^{32}, m log n / n)⌉` uncolored edges in
   `O_d(m (log₂ Δ + 1) + 1)` steps w.h.p. via Lemma 10.2's union bound over Lemma 10.1
   (`lemma_C_2_whp_ennreal`).
3. **Stage 3 (`smallDeltaStage3`, Lemma C.4)**: in Case 1 (`n / log n ≤ Δ^{32}`), colors all
   remaining edges deterministically via Vizing fans and chains (`vizingColorRemaining`); in Case 2
   (`Δ^{32} < n / log n`), colors them via Markov-cutoff MSVA attempts (`msvaColorAll`), using
   Markov's inequality (`proposition_C_3_markov`), stochastic domination, and independent
   Proposition 10.3 (`lemma_C_4_case2_totalSteps_whp_ennreal`).

## Main results

* `SmallDeltaResult`, `smallDeltaMainModel`, `smallDeltaMainModel_spec`,
  `smallDeltaMainModel_isEdgeColoring`: top-level three-stage model and bridge to
  `IsEdgeColoring G (G.maxDegree + 1)` (`Vizing/Statement/Graph.lean`).
* `lemma_10_4_no_isolated_whp_ennreal`: `ℝ≥0∞` Stage 1 w.h.p. theorem under `n ≤ 2 m`.
* `corC1SimpleConst`, `corollary_C_1_1_tail_to_whp_arith`: explicit-constant combined arithmetic
  for all three stages.
* `corollary_C_1_1_model_whp`: concrete per-graph three-stage `ℝ≥0∞` union-bound composition
  combining the Stage 1, Stage 2, and Stage 3 w.h.p. theorems directly.
* `corollary_C_1_1_compose_whp` and `corollary_C_1_1_simple_graphs_whp`: three-stage w.h.p.
  compositions via `Vizing.compose_three_stages_whp` matching the exact quantifier and `max n 2`
  shape of `SmallDegreeEdgeColoringStatement` in `Vizing/Statement/Main.lean`.

Departure from the paper:
1. `small-delta.tex:9-16` states Corollary C.1 for any graph, while its proofs of Lemmas C.2 and
   C.4 rely on `m = Ω(n)` / `m ≥ n` (`small-delta.tex:41, 83`). This formalization assumes no
   isolated vertices (`∀ v, 0 < G.deg v`, implying `n ≤ 2 m`). See `corrections/paper.md`,
   "Corollary C.1, isolated vertices".
2. Stage 1 (`lemma_10_4_no_isolated_whp_ennreal*`) requires `n ≤ 2 m` for the `O(m log Δ)` w.h.p.
   bound and uses stochastic domination before independent Proposition 10.3. See
   `corrections/paper.md`, "Lemma 10.4, small `m`", and `corrections/paper.md`,
   "Lemma 10.4, independence".
3. Stage 3 Case 2 uses `X_j := ℓ_j · log (n / (l - j))` instead of `ℓ_j · α_j`. See
   `corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`".
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Top-level three-stage model for Corollary C.1, part 1 -/

/-- Output of the top-level three-stage algorithm model of Corollary C.1, part 1. -/
structure SmallDeltaResult (E : Type*) where
  coloring : E → Option ℕ
  succeeded : Bool
  stage1Steps : ℕ
  stage2Steps : ℕ
  stage3Steps : ℕ
  stage3UsedCase2 : Bool

namespace SmallDeltaResult

variable {E : Type*}

/-- Total model steps across all three stages plus `1` top-level step. -/
def totalSteps (r : SmallDeltaResult E) : ℕ :=
  r.stage1Steps + r.stage2Steps + r.stage3Steps + 1

end SmallDeltaResult

section CorC1SimpleModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Parametric top-level Lean model of Corollary C.1, part 1 (`small-delta.tex:103-105`)**
for an arbitrary exponent `c : ℕ` in the threshold `λ₀ = max(m / Δ^{2c}, m log n / n)`. -/
noncomputable def smallDeltaMainModelGen (c : ℕ) (ep : EulerPartitionAlgo V E)
    (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    (G : EdgeGraph V E) : SmallDeltaResult E :=
  let s1 := eulerColor ep cuf col stage1Choices G
  let s2 := smallDeltaStage2 cuf col stage2Choices c G s1.coloring
  let s3 := smallDeltaStage3Gen c G s2.coloring stage3Attempts
  ⟨s3.coloring, s3.succeeded, s1.totalSteps, s2.totalSteps, s3.totalSteps, s3.usedCase2⟩

/-- **Top-level Lean model of Corollary C.1, part 1 (`small-delta.tex:103-105`)**
specialized at `c = 16` (`smallDeltaExpC`). -/
noncomputable def smallDeltaMainModel (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    (G : EdgeGraph V E) : SmallDeltaResult E :=
  smallDeltaMainModelGen smallDeltaExpC ep cuf col stage1Choices stage2Choices stage3Attempts G

/-- **Parametric correctness and step decomposition of `smallDeltaMainModelGen c` (arbitrary `c : ℕ`).** -/
theorem smallDeltaMainModelGen_spec (c : ℕ) (ep : EulerPartitionAlgo V E)
    (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hno : ∀ v : V, 0 < G.deg v) :
    let res := smallDeltaMainModelGen c ep cuf col stage1Choices stage2Choices stage3Attempts G
    let s1 := eulerColor ep cuf col stage1Choices G
    let s2 := smallDeltaStage2 cuf col stage2Choices c G s1.coloring
    let s3 := smallDeltaStage3Gen c G s2.coloring stage3Attempts
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam2 := (G.uncolored s2.coloring).card
    G.IsPartialColoring (Δ + 1) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + 1) res.coloring) ∧
    (G.uncolored s1.coloring).card ≤ ceilDiv m Δ ∧
    lam2 ≤ smallDeltaLam0 c n m Δ ∧
    res.totalSteps = s1.totalSteps + s2.totalSteps + s3.totalSteps + 1 ∧
    (Δ ≤ 2 →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage1Steps ≤ 10 * m + 1 ∧ res.stage2Steps = 1 ∧ res.stage3Steps = 1 ∧
      res.totalSteps ≤ 10 * m + 4) ∧
    (3 ≤ Δ → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage3Steps ≤ lemmaC4Case1SimpleConstGen c 6 * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (3 ≤ Δ → (Δ : ℝ) ^ (2 * c) < (n : ℝ) / Real.log (n : ℝ) →
      (lam2 = 0 ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧ res.stage3Steps = 1) ∨
      (1 ≤ lam2 ∧ res.stage3UsedCase2 = true ∧ s3.attemptCounts.length = lam2 ∧
        (res.succeeded = true →
          res.stage3Steps = (∑ j : Fin lam2,
            s3.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam2 - j.val)) + 1))) := by
  intro res s1 s2 s3 n m Δ lam2
  have hs1 := lemma_10_4_model ep cuf col stage1Choices hsimp
  have hs2 := lemma_C_2_model cuf col stage2Choices c hsimp hs1.1
  have hs3 := lemma_C_4_model_gen c hsimp hno hs2.1 hs2.2.1 stage3Attempts
  refine ⟨hs3.1, hs3.2.1, hs1.2.1, hs2.2.1, rfl, ?_, ?_, ?_⟩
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
  · intro hΔ3 hcase1
    have hn4 : 4 ≤ n := by
      have := G.maxDeg_add_one_le_card hsimp (by omega : 1 ≤ Δ)
      omega
    have hc1 := hs3.2.2.2.1 (by omega) hcase1
    exact ⟨hc1.2.1, hc1.1, hc1.2.2⟩
  · intro hΔ3 hcase2
    have hn4 : 4 ≤ n := by
      have := G.maxDeg_add_one_le_card hsimp (by omega : 1 ≤ Δ)
      omega
    rcases Nat.eq_zero_or_pos lam2 with h0 | hpos
    · have hc0 := hs3.2.2.1 h0
      exact Or.inl ⟨h0, hc0.2.1, hc0.1, hc0.2.2⟩
    · have hc2 := hs3.2.2.2.2 (by omega) (by omega) hcase2 hpos
      exact Or.inr ⟨hpos, hc2.1, hc2.2.1, hc2.2.2⟩

/-- **Correctness and step decomposition of `smallDeltaMainModel` (Corollary C.1, part 1, `c = 16`).** -/
theorem smallDeltaMainModel_spec (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E)
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample V E)
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hno : ∀ v : V, 0 < G.deg v) :
    let res := smallDeltaMainModel ep cuf col stage1Choices stage2Choices stage3Attempts G
    let s1 := eulerColor ep cuf col stage1Choices G
    let s2 := smallDeltaStage2 cuf col stage2Choices smallDeltaExpC G s1.coloring
    let s3 := smallDeltaStage3 G s2.coloring stage3Attempts
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam2 := (G.uncolored s2.coloring).card
    G.IsPartialColoring (Δ + 1) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + 1) res.coloring) ∧
    (G.uncolored s1.coloring).card ≤ ceilDiv m Δ ∧
    lam2 ≤ smallDeltaLam0 smallDeltaExpC n m Δ ∧
    res.totalSteps = s1.totalSteps + s2.totalSteps + s3.totalSteps + 1 ∧
    (Δ ≤ 2 →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage1Steps ≤ 10 * m + 1 ∧ res.stage2Steps = 1 ∧ res.stage3Steps = 1 ∧
      res.totalSteps ≤ 10 * m + 4) ∧
    (3 ≤ Δ → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) →
      res.succeeded = true ∧ res.stage3UsedCase2 = false ∧
      res.stage3Steps ≤ lemmaC4Case1SimpleConst * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (3 ≤ Δ → (Δ : ℝ) ^ (2 * smallDeltaExpC) < (n : ℝ) / Real.log (n : ℝ) →
      (lam2 = 0 ∧ res.succeeded = true ∧ res.stage3UsedCase2 = false ∧ res.stage3Steps = 1) ∨
      (1 ≤ lam2 ∧ res.stage3UsedCase2 = true ∧ s3.attemptCounts.length = lam2 ∧
        (res.succeeded = true →
          res.stage3Steps = (∑ j : Fin lam2,
            s3.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam2 - j.val)) + 1))) :=
  smallDeltaMainModelGen_spec smallDeltaExpC ep cuf col stage1Choices stage2Choices stage3Attempts
    hsimp hno

/-- **Bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`) for Corollary C.1, part 1:**
whenever `smallDeltaMainModel` succeeds on `EdgeGraph.ofSimpleGraph G es hes` (under `∀ v, ∃ w, G.Adj v w`),
its output coloring gives a valid `(G.maxDegree + 1)`-edge coloring of `G : SimpleGraph (Fin n)`. -/
theorem smallDeltaMainModel_isEdgeColoring {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (hno : ∀ v : Fin n, ∃ w : Fin n, G.Adj v w)
    (ep : EulerPartitionAlgo (Fin n) (Fin es.length))
    (cuf : ConstructUFansAlgo (Fin n) (Fin es.length))
    (col : ColorUFansAlgo (Fin n) (Fin es.length))
    (stage1Choices : List Bool → ℕ → col.Choice)
    (stage2Choices : ℕ → col.Choice)
    (stage3Attempts : ℕ → ℕ → MSVA.MSVASample (Fin n) (Fin es.length)) :
    let G' := EdgeGraph.ofSimpleGraph G es hes
    let res := smallDeltaMainModel ep cuf col stage1Choices stage2Choices stage3Attempts G'
    res.succeeded = true →
    ∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ_s ∧
      ∀ i : Fin es.length, res.coloring i = some (χ_s s((es.get i).1, (es.get i).2)) := by
  intro G' res hs
  have hspec := smallDeltaMainModel_spec ep cuf col stage1Choices stage2Choices stage3Attempts
    (EdgeGraph.isSimple_ofSimpleGraph hes) (no_isolated_ofSimpleGraph hes hno)
  have hfull : G'.IsFullColoring (G.maxDegree + 1) res.coloring := by
    rw [← EdgeGraph.maxDeg_ofSimpleGraph hes]
    exact hspec.2.1 hs
  exact EdgeGraph.exists_isEdgeColoring_of_isFullColoring hfull

end CorC1SimpleModel

/-! ### Stage 1 `ℝ≥0∞` w.h.p. bound (Lemma 10.4 under `n ≤ 2 m`) -/

/-- **Lemma 10.4 high-probability bound in `ℝ≥0∞` under `n ≤ 2 m` (Stage 1 of Corollary C.1, part 1):**
combines `lemma_10_4_tail` (stochastic domination + independent Proposition 10.3) with
`lemma_10_4_no_isolated_whp_arith_all`, yielding for every `d : ℕ`:
`1 - (max n 2)^{-(d + 2)} ≤ μ {ω | T_det + ∑ X_i ≤ 3204 · C_eul · (d + 2) · (m · (log₂ Δ + 1) + 1)}`.

Departure from the paper:
1. `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally, which fails when `m` is
   small next to `n`. This theorem assumes no isolated vertices (`n ≤ 2 m`). See
   `corrections/paper.md`, "Lemma 10.4, small `m`".
2. Subproblem runtimes are dependent, so `lemma_10_4_tail` applies stochastic domination before
   independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, independence". -/
theorem lemma_10_4_no_isolated_whp_ennreal
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {C_eul C4 n m Δ d : ℕ}
    (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ' * β i))
    (hT₀ : eulerT0 C4 m Δ Tdet (∑ i, α i) (2 * ∑ i, α i / β i) ≤
      (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
  set Sα := ∑ i, α i
  set Sratio := 2 * ∑ i, α i / β i
  set T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
  have harith := lemma_10_4_no_isolated_whp_arith_all (C_eul := C_eul) (d := d) hΔ hΔm hnm hT₀
  set δ := (800 * (d + 2) : ℝ)
  have htail_bound := lemma_10_4_tail ℱ (m := m) hC4 hΔ hTdet hX_meas hα hβ hratio htail harith.1
  have hbad_real : μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    htail_bound.trans harith.2.1
  have hsub : ({ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X i ω})ᶜ ⊆
      {ω | Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)} := by
    intro ω hω
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω ⊢
    exact le_trans hω.le harith.2.2
  exact prob_ge_one_sub_of_measureReal_compl_le (μ := μ) (n := n) (d := d + 2)
    ((measureReal_mono (Set.compl_subset_compl.mpr hsub) (measure_ne_top μ _)).trans
      (by simpa [compl_compl] using hbad_real))

/-- **Lemma 10.4 failure-event bound for `ℝ≥0∞`-valued program costs under `n ≤ 2 m` (Stage 1 of
Corollary C.1, parts 1 and 2):**
takes `X : Fin k → Ω → ℝ≥0∞` (where `X i ω = ⊤` on a non-terminating subproblem `i`), derives
`μ {ω | X i ω = ⊤} = 0` automatically from `htail`, and bounds the `ℝ≥0∞` total cost (excluding
all non-terminating runs) in the `μ Bad₁ ≤ ((max n 2) ^ (d + 2))⁻¹` shape of
`compose_three_stages_whp`. -/
theorem lemma_10_4_no_isolated_bad_ennreal_cost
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
      (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  let X_real : Fin k → Ω → ℝ := fun i ω => (X i ω).toReal
  have hXr_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X_real i) :=
    fun i => (hX_meas i).ennreal_toReal
  have hXr_tail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X_real i ω}) ≤ μ.real A * Real.exp (-δ' * β i) := by
    intro i δ' hδ' A hA
    have hthresh_pos : 0 < (1 + δ') * α i := mul_pos (by linarith) (hα i)
    have hsub : A ∩ {ω | (1 + δ') * α i ≤ X_real i ω} ⊆
        A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω} := by
      intro ω ⟨hωA, hωX⟩
      refine ⟨hωA, ?_⟩
      simp only [Set.mem_ofPred_eq, X_real] at hωX
      have hne : X i ω ≠ ⊤ := by
        intro htop; rw [htop, ENNReal.toReal_top] at hωX; linarith
      calc ENNReal.ofReal ((1 + δ') * α i)
          ≤ ENNReal.ofReal (X i ω).toReal := ENNReal.ofReal_le_ofReal hωX
        _ = X i ω := ENNReal.ofReal_toReal hne
    exact (measureReal_mono hsub (measure_ne_top μ _)).trans (htail i δ' hδ' A hA)
  set Sα := ∑ i, α i
  set Sratio := 2 * ∑ i, α i / β i
  set T₀ := eulerT0 C4 m Δ Tdet Sα Sratio
  have harith := lemma_10_4_no_isolated_whp_arith_all (C_eul := C_eul) (d := d) hΔ hΔm hnm hT₀
  set δ := (800 * (d + 2) : ℝ)
  have hbad_real : μ.real {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X_real i ω} ≤
      (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
    (lemma_10_4_tail ℱ (m := m) hC4 hΔ hTdet hXr_meas hα hβ hratio hXr_tail harith.1).trans
      harith.2.1
  -- Every subproblem `i : Fin k` is a.s. finite (from `htail` on `A = univ`).
  have htop_zero : ∀ i : Fin k, μ {ω | X i ω = ⊤} = 0 := by
    intro i
    have hle0 : μ.real {ω | X i ω = ⊤} ≤ 0 := by
      refine le_zero_of_le_mul_exp_neg (C := μ.real Set.univ) measureReal_nonneg (hβ i) fun δ' hδ' => ?_
      have hsub : {ω | X i ω = ⊤} ⊆ Set.univ ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X i ω} := by
        intro ω htop
        simp only [Set.mem_ofPred_eq] at htop
        exact ⟨trivial, by simp only [Set.mem_ofPred_eq, htop, le_top]⟩
      have h1 := htail i δ' hδ' Set.univ (@MeasurableSet.univ Ω (ℱ i.val))
      rw [neg_mul] at h1
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans h1
    have heq0 : μ.real {ω | X i ω = ⊤} = 0 := le_antisymm hle0 ENNReal.toReal_nonneg
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at heq0
    exact heq0.resolve_right (measure_ne_top μ _)
  have hunion_zero : μ (⋃ i : Fin k, {ω | X i ω = ⊤}) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc μ (⋃ i : Fin k, {ω | X i ω = ⊤})
        ≤ ∑' i : Fin k, μ {ω | X i ω = ⊤} := measure_iUnion_le _
      _ = ∑' _i : Fin k, (0 : ℝ≥0∞) := by congr 1; funext i; exact htop_zero i
      _ = 0 := by simp
  set BadReal : Set Ω := {ω | (1 + δ) * (2 * T₀) ≤ Tdet + ∑ i, X_real i ω}
  have hsub_all : {ω | ENNReal.ofReal Tdet + ∑ i, X i ω ≤
        ((3204 * C_eul * (d + 2) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ ⊆
      (⋃ i : Fin k, {ω | X i ω = ⊤}) ∪ BadReal := by
    intro ω hωBad
    by_cases hfin : ∀ i : Fin k, X i ω ≠ ⊤
    · right
      by_contra hnot
      apply hωBad
      simp only [BadReal, Set.mem_ofPred_eq, not_le] at hnot
      have hreal_le : Tdet + ∑ i, (X i ω).toReal ≤
          ((3204 * C_eul * (d + 2) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) := by
        have hle := le_trans hnot.le harith.2.2
        simpa [Nat.cast_mul, X_real] using hle
      have hsum_nn : 0 ≤ ∑ i : Fin k, (X i ω).toReal :=
        Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      have hsum_ofReal : ENNReal.ofReal (∑ i : Fin k, (X i ω).toReal) = ∑ i : Fin k, X i ω := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => ENNReal.toReal_nonneg)]
        exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hfin i)
      have hof := ENNReal.ofReal_le_ofReal hreal_le
      rw [ENNReal.ofReal_add hTdet hsum_nn, hsum_ofReal, ENNReal.ofReal_natCast] at hof
      exact hof
    · left
      push Not at hfin
      obtain ⟨i, htop⟩ := hfin
      exact Set.mem_iUnion.mpr ⟨i, htop⟩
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
  calc μ {ω | ENNReal.ofReal Tdet + ∑ i, X i ω ≤
          ((3204 * C_eul * (d + 2) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ≥0∞)}ᶜ
      ≤ μ ((⋃ i : Fin k, {ω | X i ω = ⊤}) ∪ BadReal) := measure_mono hsub_all
    _ ≤ μ (⋃ i : Fin k, {ω | X i ω = ⊤}) + μ BadReal := measure_union_le _ _
    _ = μ BadReal := by rw [hunion_zero, zero_add]
    _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := hbad_enn

/-- **Lemma 10.4 high-probability bound for `ℝ≥0∞`-valued program costs under `n ≤ 2 m`.**

Departure from the paper:
1. `logn.tex:112-115, 145-146` claims `O(m log Δ)` w.h.p. unconditionally, which fails when `m` is
   small next to `n`. This theorem assumes no isolated vertices (`n ≤ 2 m`). See
   `corrections/paper.md`, "Lemma 10.4, small `m`".
2. Subproblem runtimes are dependent, so the underlying tail bound applies stochastic domination
   before independent Proposition 10.3. See `corrections/paper.md`, "Lemma 10.4, independence". -/
theorem lemma_10_4_no_isolated_whp_ennreal_cost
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
  prob_ge_one_sub_of_compl_le
    (lemma_10_4_no_isolated_bad_ennreal_cost ℱ hC4 hΔ hΔm hnm hTdet hX_meas hα hβ hratio htail hT₀)

/-! ### Explicit combined three-stage arithmetic for Corollary C.1, part 1 -/

/-- Parametric explicit time constant `K(c, C_viz, C_cut, ..., d)` for Corollary C.1, part 1 across
all three stages (arbitrary exponent `c ≥ 1`, per-edge Vizing constant `C_viz : ℕ`, and Case 2
cutoff constant `C_cut : ℕ`). -/
def corC1SimpleConstGen (c C_viz C_cut D_dec constEuler constCuf constAct constIter constSucc d : ℕ) : ℕ :=
  let C_eul := eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc
  let C_uf := colorUFansConstUf constAct constIter constSucc
  let C_c2 := lemmaC2Const c D_dec constCuf C_uf
  (3204 * C_eul + C_c2 + lemmaC4Case2ConstGen C_cut) * (d + 2) +
    lemmaC4Case1SimpleConstGen c C_viz + 3

/-- **Parametric combined Corollary C.1, part 1 tail-to-w.h.p. arithmetic (arbitrary `c ≥ 1`,
per-edge Vizing constant `C_viz : ℕ`, and cutoff constant `C_cut : ℕ`):** works identically for
the `c = 16`, `C_viz = 6` MSVA model and WordRAM programs with arbitrary constants. -/
theorem corollary_C_1_1_tail_to_whp_arith_gen {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hno : ∀ v : V, 0 < G.deg v)
    (hΔ3 : 3 ≤ G.maxDeg)
    {c C_viz C_cut D_dec constEuler constCuf constAct constIter constSucc lam1 d : ℕ}
    (hc : 1 ≤ c) (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam1_hi : lam1 ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam0 := smallDeltaLam0 c n m Δ
    let C_uf := colorUFansConstUf constAct constIter constSucc
    let K_alg := corC1SimpleConstGen c C_viz C_cut D_dec constEuler constCuf constAct constIter constSucc d
    ∃ δ_eul δ_c2 : ℝ,
      0 < δ_eul ∧ 0 < δ_c2 ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      Real.exp (-(δ_c2 * (lam0 : ℝ) / 200)) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if lam0 < lam1 then
          (1 + δ_c2) * (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0)
         else 1) +
        (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) then
          ((lemmaC4Case1SimpleConstGen c C_viz * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
         else
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) *
            ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)) + 1 ≤
        (K_alg : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro n m Δ lam0 C_uf K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  have hn4 : 4 ≤ n := by
    have := G.maxDeg_add_one_le_card hsimp (by omega : 1 ≤ Δ)
    omega
  set C_eul := eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc
  have heul := lemma_10_4_no_isolated_whp_arith_all (C_eul := C_eul) (d := d) hΔ3 hΔm hnm hT₀_eul
  refine ⟨(800 * (d + 2) : ℝ), 400 * ((d + 2 : ℕ) : ℝ),
    heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · rw [Nat.max_eq_left (by omega : 2 ≤ n)]
    exact lemma_C_2_tail (d := d + 2) (by omega) hnm
      (mul_log_div_le_smallDeltaLam0 c n m Δ) le_rfl
  · set F : ℝ := ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)
    have hF_ge1 : (1 : ℝ) ≤ F := by
      unfold F; exact_mod_cast (by omega : 1 ≤ m * (Nat.log 2 Δ + 1) + 1)
    have hb1 : (1 + (800 * (d + 2) : ℝ)) * (2 * T₀_eul) ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * F := heul.2.2
    have hb2 : (if lam0 < lam1 then
          (1 + 400 * ((d + 2 : ℕ) : ℝ)) * (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0)
         else 1) ≤
        ((lemmaC2Const c D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
      split_ifs with hgt
      · have hc2 := lemma_C_2_whp_arith (c := c) (D_dec := D_dec)
          (constCuf := constCuf) (constUf := C_uf) (d := d)
          hc hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
        have hle : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
              (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0) ≤
            ((lemmaC2Const c D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
          hc2.2.2.2
        have hF_nn : 0 ≤ F := by linarith
        push_cast at hle ⊢
        nlinarith
      · have hnn : (0 : ℝ) ≤ (lemmaC2Const c D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        push_cast
        nlinarith
    have hb3 : (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) then
          ((lemmaC4Case1SimpleConstGen c C_viz * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
         else
          ((lemmaC4Case2ConstGen C_cut * (d + 2) + 1 : ℕ) : ℝ) * F) ≤
        ((lemmaC4Case2ConstGen C_cut * (d + 2) + lemmaC4Case1SimpleConstGen c C_viz + 1 : ℕ) : ℝ) * F := by
      split_ifs
      · have hnn : (0 : ℝ) ≤ (lemmaC4Case2ConstGen C_cut : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        have hF_nn : 0 ≤ F := by linarith
        rw [Nat.cast_mul]
        change (lemmaC4Case1SimpleConstGen c C_viz : ℝ) * F ≤ _
        push_cast
        nlinarith
      · have hnn : (0 : ℝ) ≤ (lemmaC4Case1SimpleConstGen c C_viz : ℝ) := Nat.cast_nonneg _
        have hF_nn : 0 ≤ F := by linarith
        push_cast
        nlinarith
    have hK_eq : (K_alg : ℝ) =
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) +
        ((lemmaC2Const c D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) +
        ((lemmaC4Case2ConstGen C_cut * (d + 2) + lemmaC4Case1SimpleConstGen c C_viz + 1 : ℕ) : ℝ) + 1 := by
      unfold K_alg corC1SimpleConstGen C_eul C_uf
      push_cast
      ring
    rw [hK_eq]
    nlinarith

/-- Explicit time constant `K(d)` for Corollary C.1, part 1 across all three stages (`c = 16`). -/
def corC1SimpleConst (D_dec constEuler constCuf constAct constIter constSucc d : ℕ) : ℕ :=
  let C_eul := eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc
  let C_uf := colorUFansConstUf constAct constIter constSucc
  let C_c2 := lemmaC2Const smallDeltaExpC D_dec constCuf C_uf
  (3204 * C_eul + C_c2 + lemmaC4Case2Const) * (d + 2) + lemmaC4Case1SimpleConst + 3

/-- **Combined Corollary C.1, part 1 tail-to-w.h.p. arithmetic (one algorithm for all `d : ℕ`):**
on any simple graph `G` without isolated vertices (`∀ v, 0 < G.deg v`, `Δ ≥ 3`), given
`T₀_eul ≤ C_eul · m · (log₂ Δ + 1)` and `lam1 ≤ ⌈m / Δ⌉`:
- Stage 1 (`δ_eul = 800 (d + 2)`) and Stage 2 (`δ_c2 = 400 (d + 2)`) both have tail probability
  `≤ ((max n 2) ^ (d + 2))⁻¹`,
- AND the combined budget of Stage 1 + Stage 2 + Stage 3 (whether Case 1 deterministic or Case 2
  w.h.p.) + 1 is at most `corC1SimpleConst ... d * (m * (Nat.log 2 Δ + 1) + 1)`. -/
theorem corollary_C_1_1_tail_to_whp_arith {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hno : ∀ v : V, 0 < G.deg v)
    (hΔ3 : 3 ≤ G.maxDeg)
    {D_dec constEuler constCuf constAct constIter constSucc lam1 d : ℕ}
    (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam1_hi : lam1 ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam0 := smallDeltaLam0 smallDeltaExpC n m Δ
    let C_uf := colorUFansConstUf constAct constIter constSucc
    let K_alg := corC1SimpleConst D_dec constEuler constCuf constAct constIter constSucc d
    ∃ δ_eul δ_c2 : ℝ,
      0 < δ_eul ∧ 0 < δ_c2 ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      Real.exp (-(δ_c2 * (lam0 : ℝ) / 200)) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if lam0 < lam1 then
          (1 + δ_c2) * (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0)
         else 1) +
        (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) then
          ((lemmaC4Case1SimpleConst * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
         else
          ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) *
            ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)) + 1 ≤
        (K_alg : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) := by
  intro n m Δ lam0 C_uf K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  have hn4 : 4 ≤ n := by
    have := G.maxDeg_add_one_le_card hsimp (by omega : 1 ≤ Δ)
    omega
  set C_eul := eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc
  have heul := lemma_10_4_no_isolated_whp_arith_all (C_eul := C_eul) (d := d) hΔ3 hΔm hnm hT₀_eul
  refine ⟨(800 * (d + 2) : ℝ), 400 * ((d + 2 : ℕ) : ℝ),
    heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · rw [Nat.max_eq_left (by omega : 2 ≤ n)]
    exact lemma_C_2_tail (d := d + 2) (by omega) hnm
      (mul_log_div_le_smallDeltaLam0 smallDeltaExpC n m Δ) le_rfl
  · set F : ℝ := ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ)
    have hF_ge1 : (1 : ℝ) ≤ F := by
      unfold F; exact_mod_cast (by omega : 1 ≤ m * (Nat.log 2 Δ + 1) + 1)
    have hb1 : (1 + (800 * (d + 2) : ℝ)) * (2 * T₀_eul) ≤
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) * F := heul.2.2
    have hb2 : (if lam0 < lam1 then
          (1 + 400 * ((d + 2 : ℕ) : ℝ)) * (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0)
         else 1) ≤
        ((lemmaC2Const smallDeltaExpC D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) * F := by
      split_ifs with hgt
      · have hc2 := lemma_C_2_whp_arith (c := smallDeltaExpC) (D_dec := D_dec)
          (constCuf := constCuf) (constUf := C_uf) (d := d)
          (by decide) hD (by omega) hnm (by omega) hΔm hlam1_hi hgt
        have hle : (1 + 400 * ((d + 2 : ℕ) : ℝ)) *
              (2 * extendToT0 D_dec constCuf C_uf m Δ lam1 lam0) ≤
            ((lemmaC2Const smallDeltaExpC D_dec constCuf C_uf * (d + 2) : ℕ) : ℝ) * F :=
          hc2.2.2.2
        have hF_nn : 0 ≤ F := by linarith
        push_cast at hle ⊢
        nlinarith
      · have hnn : (0 : ℝ) ≤ (lemmaC2Const smallDeltaExpC D_dec constCuf C_uf : ℝ) * ((d : ℝ) + 2) := by
          positivity
        push_cast
        nlinarith
    have hb3 : (if (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) then
          ((lemmaC4Case1SimpleConst * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ)
         else
          ((lemmaC4Case2Const * (d + 2) + 1 : ℕ) : ℝ) * F) ≤
        ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1SimpleConst + 1 : ℕ) : ℝ) * F := by
      split_ifs
      · have hnn : (0 : ℝ) ≤ (lemmaC4Case2Const : ℝ) * ((d : ℝ) + 2) + 1 := by positivity
        have hF_nn : 0 ≤ F := by linarith
        rw [Nat.cast_mul]
        change (lemmaC4Case1SimpleConst : ℝ) * F ≤ _
        push_cast
        nlinarith
      · have hnn : (0 : ℝ) ≤ (lemmaC4Case1SimpleConst : ℝ) := Nat.cast_nonneg _
        have hF_nn : 0 ≤ F := by linarith
        push_cast
        nlinarith
    have hK_eq : (K_alg : ℝ) =
        ((3204 * C_eul * (d + 2) : ℕ) : ℝ) +
        ((lemmaC2Const smallDeltaExpC D_dec constCuf C_uf * (d + 2) + 1 : ℕ) : ℝ) +
        ((lemmaC4Case2Const * (d + 2) + lemmaC4Case1SimpleConst + 1 : ℕ) : ℝ) + 1 := by
      unfold K_alg corC1SimpleConst C_eul C_uf
      push_cast
      ring
    rw [hK_eq]
    nlinarith

/-! ### Three-stage `ℝ≥0∞` high-probability compositions for Corollary C.1, part 1 -/

/-- **Concrete per-graph three-stage `ℝ≥0∞` composition for Corollary C.1, part 1:**
combines the three stage failure bounds directly (Stage 1 `lemma_10_4_no_isolated_whp_ennreal`,
Stage 2 `lemma_C_2_whp_ennreal`, Stage 3 `lemma_C_4_case2_totalSteps_whp_ennreal` or deterministic
Case 1) via `compose_three_stages_seq_absorb`, yielding
`1 - (max n 2)^{-d} ≤ μ (Target ((K₁ + K₂ + K₃) * (m * (log₂ Δ + 1) + 1)))`.

Departure from the paper: Corollary C.1 (`small-delta.tex:9-16`) omits the no-isolated-vertex
hypothesis needed by its Lemmas C.2 and C.4 (`small-delta.tex:41, 83`). The Stage 1–3 failure
bounds plugged into this composition assume no isolated vertices (`n ≤ 2 m`). See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_1_model_whp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

/-- **Three-stage high-probability composition for Corollary C.1, part 1 (general family):**
directly invokes `Vizing.compose_three_stages_whp` (`Vizing/SmallDelta/Compose.lean`) with time
scale `f x = m x * (Nat.log 2 (Δ x) + 1) + 1` to combine:
1. Stage 1 (`Euler-Color`, Lemma 10.4),
2. Stage 2 (`Extend-To` to `λ₀`, Lemma C.2),
3. Stage 3 (Case 1 Vizing chains / Case 2 MSVA Markov-cutoff attempts, Lemma C.4). -/
theorem corollary_C_1_1_compose_whp {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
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

/-- **Three-stage high-probability composition quantified over all simple graphs without isolated
vertices (`SmallDegreeEdgeColoringStatement` shape, `Vizing/Statement/Main.lean`):**
for every `d : ℕ` there exists `K : ℕ` (independent of the graph) such that on every simple graph
`G : SimpleGraph (Fin n)` with `∀ v, ∃ w, G.Adj v w` and edge list `es` (`IsEdgeList G es`),
`1 - (max n 2)^{-d} ≤ μ (Target G es (K * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1)))`.

Departure from the paper: `small-delta.tex:9-16` states Corollary C.1 for any graph, whereas its
proofs of Lemmas C.2 and C.4 require `m = Ω(n)` / `m ≥ n` (`small-delta.tex:41, 83`). This theorem
assumes no isolated vertices (`∀ v, ∃ w, G.Adj v w`, implying `n ≤ 2 m`). See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_1_simple_graphs_whp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (Target : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      List (Fin n × Fin n) → ℕ → Set Ω)
    (Bad₁ Bad₂ Bad₃ : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      List (Fin n × Fin n) → ℕ → Set Ω)
    (hTarget_mono : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (es : List (Fin n × Fin n)) {T₁ T₂}, T₁ ≤ T₂ → Target n G es T₁ ⊆ Target n G es T₂)
    (hcombine : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (es : List (Fin n × Fin n)), (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
      ∀ B₁ B₂ B₃,
        (Bad₁ n G es B₁)ᶜ ∩ (Bad₂ n G es B₂)ᶜ ∩ (Bad₃ n G es B₃)ᶜ ⊆
          Target n G es (B₁ + B₂ + B₃))
    (hstage₁ : ∀ d' : ℕ, ∃ K₁ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
        μ (Bad₁ n G es (K₁ * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₂ : ∀ d' : ℕ, ∃ K₂ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es → ∀ B₁ : ℕ,
        μ ((Bad₁ n G es B₁)ᶜ ∩
            Bad₂ n G es (K₂ * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹)
    (hstage₃ : ∀ d' : ℕ, ∃ K₃ : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es → ∀ B₁ B₂ : ℕ,
        μ ((Bad₁ n G es B₁)ᶜ ∩ (Bad₂ n G es B₂)ᶜ ∩
            Bad₃ n G es (K₃ * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1))) ≤
          (((max n 2 : ℕ) : ℝ≥0∞) ^ d')⁻¹) :
    ∀ d : ℕ, ∃ K : ℕ,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
          1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
            μ (Target n G es (K * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1))) := by
  intro d
  obtain ⟨K₁, hK₁⟩ := hstage₁ (d + 2)
  obtain ⟨K₂, hK₂⟩ := hstage₂ (d + 2)
  obtain ⟨K₃, hK₃⟩ := hstage₃ (d + 2)
  refine ⟨K₁ + K₂ + K₃, fun n G _ es hno hes => ?_⟩
  set f := G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1
  have hsum : K₁ * f + K₂ * f + K₃ * f = (K₁ + K₂ + K₃) * f := by ring
  have hsub : (Bad₁ n G es (K₁ * f))ᶜ ∩ (Bad₂ n G es (K₂ * f))ᶜ ∩ (Bad₃ n G es (K₃ * f))ᶜ ⊆
      Target n G es ((K₁ + K₂ + K₃) * f) :=
    Set.Subset.trans (hcombine n G es hno hes (K₁ * f) (K₂ * f) (K₃ * f))
      (hTarget_mono n G es (le_of_eq hsum))
  exact compose_three_stages_seq_absorb hsub (hK₁ n G es hno hes)
    (hK₂ n G es hno hes (K₁ * f)) (hK₃ n G es hno hes (K₁ * f) (K₂ * f))

end Vizing
