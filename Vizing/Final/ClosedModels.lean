module

public import Vizing.Final.MainModel
public import Vizing.Final.SubroutineBridges
public import Vizing.Final.MultiEulerBridge
public import Vizing.Final.MultiEulerColor
public import Vizing.Final.MultiColorBridge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed Model Compositions for Theorem 1.1 and Lemma A.10

This file plugs the concrete algorithm models from Sections 7, 8, and the Euler partition into the
Section 10 compositions (`Vizing/Final/MainModel.lean` and `Vizing/Final/MultiEulerColor.lean`),
yielding closed deterministic model statements and constant-specialized w.h.p. templates:

1. **Simple graphs (Theorem 1.1):**
   Plugs in `eulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`, `constEuler = 1`),
   `constructUFansAlgoOfSec7` (`Vizing/ConstructUFans/Main.lean`, `constCuf = 390`), and
   `colorUFansAlgoOfSec8` (`Vizing/Final/SubroutineBridges.lean`, `colorDenom = 864`,
   `constAct = 10`, `constIter = 780`, `constSucc = 2`, `colorUFansConstUf 10 780 2 = 6250`):
   * `eulerColorClosed`, `wrapUpClosed`, `vizingMainClosed`: concrete top-level models with no
     interface parameter. Because `colorUFansAlgoOfSec8` drives `colorUFansSeqStepK` via
     `seqRunDriven` (which switches to a good u-fan fallback after `B` steps so `run` is total),
     these models terminate for every trace `(B, ρ)`; the paper's actual run (`colorUFansSeqRunK`)
     is the case where every call's trace ends within `B` steps (`seqRunDriven_eq_colorUFansSeqRunK`).
   * `theorem_1_1_closed_model` and `theorem_1_1_closed_isEdgeColoring`: deterministic model
     compositions with no interface parameter (total for every trace via the `seqRunDriven`
     fallback; matching the paper's run when each call ends within `B` steps).
   * `theorem_1_1_closed_whp`: three-stage high-probability composition over **abstract** adapted
     real-valued random variables (`X_eul`, `R_wrap`, `Tdet_eul`, `lam_after`) specialized to the
     concrete constants of `vizingMainClosed` (`closedC4`, `closedCEul`, `closedConstUf = 6250`,
     `390`, `987`, `closedKAlg`). It does **not** mention `vizingMainClosed`, `eulerColorClosed`,
     or `wrapUpClosed` (nor the `seqRunDriven` fallback).

2. **Loopless multigraphs (Lemma A.10):**
   Plugs in `multiEulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`, `constEuler = 1`),
   `multiConstructUFansAlgoOfMulti7` (`Vizing/MultiConstruct/Main.lean`, `cufDenom = 18`,
   `constCuf = 718`), and `multiColorUFansAlgoOfMulti8` (`Vizing/Final/MultiColorBridge.lean`,
   `colorDenom = 864`, `constAct = 10`, `constIter = 780`, `constSucc = 2`,
   `colorUFansConstUf 10 780 2 = 6250`):
   * `multiEulerColorClosed`, `lemma_A_10_closed_model`, `lemma_A_10_closed_ofEdgeList`: concrete
     multigraph `Euler-Color` model and deterministic compositions with no interface parameter
     (total for every trace via `seqRunDriven`'s fallback after `B` steps; matching the paper's
     run when each call ends within `B` steps, `seqRunDriven_eq_colorUFansSeqRunK`).
   * `lemma_A_10_closed_whp`: high-probability composition over **abstract** adapted real-valued
     random variables (`X`, `Tdet`) specialized to the concrete constants of
     `multiEulerColorClosed` (`multiClosedC4`, `multiClosedCEul`). It does **not** mention
     `multiEulerColorClosed` (nor the `seqRunDriven` fallback).

**For WordRAM program proofs:** do NOT use `theorem_1_1_closed_whp` or `lemma_A_10_closed_whp`
(which hardcode the Lean models' step constants and use `ℝ`-valued costs). Instead use the
parametric, `ℝ≥0∞`-cost lemmas in `Vizing/Final/ProgramCompositions.lean` and
`Vizing/Final/MainModel.lean`:
- `Extend-To` (Lemma 10.2): `lemma_10_2_tail_gen_ennreal` / `lemma_10_2_tail_ennreal` /
  `lemma_10_2_multi_tail_ennreal`.
- `Euler-Color` (Lemma 10.4 / Lemma A.10): `lemma_10_4_tail_ennreal`, `lemma_A_10_tail_ennreal`,
  and `lemma_A_10_whp_ennreal_cost`.
- `Wrap-Up` (Lemma 10.5) & Theorem 1.1: `lemma_10_5_whp_arith_gen`,
  `theorem_1_1_tail_to_whp_arith_gen`, `theorem_1_1_whp_ennreal_cost`, and
  `theorem_1_1_compose_whp`.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Concrete constants for the plugged-in Section 7, Section 8, and Euler-partition models -/

/-- Decay denominator `18 * 864 = 15552` for simple-graph `Extend-To` with `constructUFansAlgoOfSec7`
and `colorUFansAlgoOfSec8`. -/
def closedDDec : ℕ := 18 * 864

/-- Linear-time constant `colorUFansConstUf 10 780 2 = 6250` for Section 8 `Color-U-Fans` (matching
`EdgeGraph.lemma_10_1_multi`'s `T₀ = 6250 · m` identically). -/
def closedConstUf : ℕ := colorUFansConstUf 10 780 2

/-- Subproblem constant `C₄` for closed simple-graph `Euler-Color`. -/
def closedC4 : ℕ := eulerConstC4 closedDDec 390 closedConstUf

/-- Total expected-time constant `C_eul` for closed simple-graph `Euler-Color`. -/
def closedCEul : ℕ := eulerTotalConst closedDDec 1 390 10 780 2

/-- Total expected-time constant `C_ext` for closed simple-graph `Extend-To`. -/
def closedCExt : ℕ := extendToConst closedDDec 390 closedConstUf

/-- Combined algorithm time constant `K_alg(d)` for closed Theorem 1.1 (`(1204 C_eul + 72 C_ext)(d+2) + 989`). -/
def closedKAlg (d : ℕ) : ℕ := (1204 * closedCEul + 72 * closedCExt) * (d + 2) + 989

/-! ### Part 1: Closed Theorem 1.1 model composition (no interface parameters) -/

section ClosedTheorem1_1

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Closed simple-graph `Euler-Color` model with `eulerPartitionAlgoOfModel`,
`constructUFansAlgoOfSec7`, and `colorUFansAlgoOfSec8` plugged in. Total for every choice trace
`(B, ρ)` via `seqRunDriven`'s good-u-fan fallback at `idx ≥ B`; coincides identically with the
paper's `EdgeGraph.colorUFansSeqRunK` whenever each `Color-U-Fans` call ends within `B` steps
(`seqRunDriven_eq_colorUFansSeqRunK`). -/
noncomputable def eulerColorClosed (choices : List Bool → ℕ → ℕ × (ℕ → ℕ))
    (G : EdgeGraph V E) : EulerColorResult E :=
  eulerColor eulerPartitionAlgoOfModel constructUFansAlgoOfSec7 colorUFansAlgoOfSec8 choices G

/-- Closed simple-graph `Wrap-Up` model with `constructUFansAlgoOfSec7` and `colorUFansAlgoOfSec8`
plugged in. Total for every trace `(B, ρ)` via `seqRunDriven`'s fallback at `idx ≥ B`; coincides
with `EdgeGraph.colorUFansSeqRunK` whenever each call ends within `B` steps
(`seqRunDriven_eq_colorUFansSeqRunK`). -/
noncomputable def wrapUpClosed (choices : ℕ → ℕ × (ℕ → ℕ))
    (G : EdgeGraph V E) (χ : E → Option ℕ) : WrapUpResult E :=
  wrapUp constructUFansAlgoOfSec7 colorUFansAlgoOfSec8 choices G χ

/-- **Closed Theorem 1.1 top-level algorithm model (no interface parameters):**
runs `eulerColorClosed` followed by `wrapUpClosed` using `eulerPartitionAlgoOfModel`,
`constructUFansAlgoOfSec7`, and `colorUFansAlgoOfSec8`. Total for every trace `(B, ρ)` because
`colorUFansAlgoOfSec8` uses `seqRunDriven`'s good-u-fan fallback after `B` steps; coincides with
the paper's `EdgeGraph.colorUFansSeqRunK` whenever every `Color-U-Fans` call ends within `B` steps
(`seqRunDriven_eq_colorUFansSeqRunK`). -/
noncomputable def vizingMainClosed (eulerChoices : List Bool → ℕ → ℕ × (ℕ → ℕ))
    (wrapChoices : ℕ → ℕ × (ℕ → ℕ)) (G : EdgeGraph V E) : VizingMainResult E :=
  vizingMainModel eulerPartitionAlgoOfModel constructUFansAlgoOfSec7 colorUFansAlgoOfSec8
    eulerChoices wrapChoices G

/-- **Closed Theorem 1.1 deterministic model composition (one statement, no interface parameter):**

For every simple graph `G` on `V` (`n = |V|`, `m = |E|`, `Δ = G.maxDeg`) and all choice traces
`eulerChoices`, `wrapChoices`, running `vizingMainClosed` (which plugs in
`eulerPartitionAlgoOfModel`, `constructUFansAlgoOfSec7`, and `colorUFansAlgoOfSec8`) satisfies:
1. Full `(Δ + 1)`-edge coloring correctness (`G.IsFullColoring (Δ + 1) res.coloring`).
2. Step decomposition and `Euler-Color` output bound (`(G.uncolored ec.coloring).card ≤ ⌈m / Δ⌉`,
   `wu.phase2Steps ≤ 987 · (m · Nat.log 2 (max n 2) + 1)`).
3. Base case (`Δ ≤ 2`): `ec` colors all edges deterministically with `ec.subproblems = []` and
   `res.totalSteps ≤ 10 * m + 3`.
4. Recursive case (`3 ≤ Δ`): `ec.subproblems` is nonempty, every subproblem satisfies the
   Proposition 10.3 bounds with `closedC4`, `eulerT0 ≤ closedCEul · m · (log₂ Δ + 1)`, and for
   every `d : ℕ` there exist `δ_eul > 0` and `δ_wrap > 0` whose `Euler-Color` and `Wrap-Up` tail
   bounds are each `≤ ((max n 2) ^ (d + 2))⁻¹` at combined time budget
   `≤ closedKAlg d · (m · Nat.log 2 n + 1)`.

**Totality fallback:** this theorem holds unconditionally for every trace `(B, ρ)` because
`colorUFansAlgoOfSec8` uses `seqRunDriven`'s good-u-fan fallback after `B` steps. The paper's
actual algorithm (`EdgeGraph.colorUFansSeqRunK`) is the case where every `Color-U-Fans` call ends
within `B` steps (`seqRunDriven_eq_colorUFansSeqRunK`). -/
theorem theorem_1_1_closed_model (eulerChoices : List Bool → ℕ → ℕ × (ℕ → ℕ))
    (wrapChoices : ℕ → ℕ × (ℕ → ℕ)) {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    let res := vizingMainClosed eulerChoices wrapChoices G
    let ec := eulerColorClosed eulerChoices G
    let wu := wrapUpClosed wrapChoices G ec.coloring
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let D := eulerExactDepth Δ
    let lam := (G.uncolored ec.coloring).card
    G.IsFullColoring (Δ + 1) res.coloring ∧
    lam ≤ ceilDiv m Δ ∧
    res.eulerSteps = ec.totalSteps ∧
    res.wrapSteps = wu.totalSteps ∧
    res.totalSteps = ec.totalSteps + wu.totalSteps + 1 ∧
    wu.phase2Steps ≤ 987 * (m * Nat.log 2 (max n 2) + 1) ∧
    (Δ ≤ 2 →
      lam = 0 ∧ ec.subproblems = [] ∧ res.totalSteps ≤ 10 * m + 3) ∧
    (3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      ec.subproblems ≠ [] ∧
      (∀ sub ∈ ec.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.lam0H = ceilDiv sub.mH sub.ΔH ∧
        sub.lamBefore ≤ 7 * sub.lam0H ∧
        1 / (400 * (closedC4 : ℝ) * (Δ : ℝ)) ≤
          eulerBeta sub.mH sub.ΔH / (2 * eulerAlpha closedC4 sub.mH)) ∧
      let T₀_eul := eulerT0 closedC4 m Δ (ec.eulerDetSteps : ℝ)
        (subproblemsAlphaSum closedC4 ec.subproblems)
        (subproblemsRatioSum closedC4 ec.subproblems)
      T₀_eul ≤ (closedCEul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      ∀ d : ℕ, ∃ δ_eul δ_wrap : ℝ,
        0 < δ_eul ∧ 0 < δ_wrap ∧
        Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
          (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
        Real.exp (-(δ_wrap * (wrapUpThreshold n : ℝ) / 200)) ≤
          (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
        (1 + δ_eul) * (2 * T₀_eul) +
          (if wrapUpThreshold n < lam then
            (1 + δ_wrap) * (2 * extendToT0 closedDDec 390 closedConstUf m Δ lam (wrapUpThreshold n))
           else 0) +
          (987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) + 2 ≤
          (closedKAlg d : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ)) := by
  have hmain := vizingMainModel_spec eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
    colorUFansAlgoOfSec8 eulerChoices wrapChoices hsimp
  have hec := lemma_10_4_model eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
    colorUFansAlgoOfSec8 eulerChoices hsimp
  have hwu := lemma_10_5_model constructUFansAlgoOfSec7 colorUFansAlgoOfSec8 wrapChoices hsimp hec.1
  dsimp only [vizingMainClosed, eulerColorClosed, wrapUpClosed]
  refine ⟨hmain.1, hmain.2.1, hmain.2.2.1, hmain.2.2.2.1, hmain.2.2.2.2.1, hwu.2.2.1, ?_, ?_⟩
  · intro hle2
    exact ⟨(hec.2.2.1 hle2).1, (hec.2.2.1 hle2).2.1, (hmain.2.2.2.2.2 hle2).2.2⟩
  · intro hΔ3
    have hrec := hec.2.2.2 hΔ3
    have hdetR : ((eulerColor eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
        colorUFansAlgoOfSec8 eulerChoices G).eulerDetSteps : ℝ) ≤
        ((6 * eulerNodeConst 1 : ℕ) : ℝ) * (eulerExactDepth G.maxDeg : ℝ) *
          (G.edges.card : ℝ) := by
      have h1 : (eulerColor eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
          colorUFansAlgoOfSec8 eulerChoices G).eulerDetSteps ≤
          6 * eulerNodeConst 1 * eulerExactDepth G.maxDeg * G.edges.card := hrec.2.2.2.2.2.1
      have h2 : ((6 * eulerNodeConst 1 * eulerExactDepth G.maxDeg * G.edges.card : ℕ) : ℝ) =
          ((6 * eulerNodeConst 1 : ℕ) : ℝ) * (eulerExactDepth G.maxDeg : ℝ) *
            (G.edges.card : ℝ) := by push_cast; ring
      exact le_trans (by exact_mod_cast h1) (le_of_eq h2)
    have hT0 : eulerT0 closedC4 G.edges.card G.maxDeg
        ((eulerColor eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
          colorUFansAlgoOfSec8 eulerChoices G).eulerDetSteps : ℝ)
        (subproblemsAlphaSum closedC4 (eulerColor eulerPartitionAlgoOfModel
          constructUFansAlgoOfSec7 colorUFansAlgoOfSec8 eulerChoices G).subproblems)
        (subproblemsRatioSum closedC4 (eulerColor eulerPartitionAlgoOfModel
          constructUFansAlgoOfSec7 colorUFansAlgoOfSec8 eulerChoices G).subproblems) ≤
        (closedCEul : ℝ) * (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1) :=
      eulerT0_le_const_mul_log2 (D_dec := closedDDec) (constEuler := 1) (constCuf := 390)
        (constAct := 10) (constIter := 780) (constSucc := 2) hΔ3 hdetR
        hrec.2.2.2.2.2.2.1 hrec.2.2.2.2.2.2.2
    refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hT0, fun d => ?_⟩
    exact theorem_1_1_tail_to_whp_arith (D_dec := closedDDec) (constEuler := 1) (constCuf := 390)
      (constAct := 10) (constIter := 780) (constSucc := 2) (d := d) hsimp hΔ3
      (by unfold closedDDec; omega) hT0 hec.2.1

/-- **Closed bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`) for Theorem 1.1 (no
interface parameter):** running `vizingMainClosed` on `EdgeGraph.ofSimpleGraph G es hes` produces
a valid `(G.maxDegree + 1)`-edge coloring of `G : SimpleGraph (Fin n)`. Holds for every trace
`(B, ρ)` via `seqRunDriven`'s fallback after `B` steps; coincides with the paper's run
(`EdgeGraph.colorUFansSeqRunK`) whenever each call ends within `B` steps
(`seqRunDriven_eq_colorUFansSeqRunK`). -/
theorem theorem_1_1_closed_isEdgeColoring {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (eulerChoices : List Bool → ℕ → ℕ × (ℕ → ℕ)) (wrapChoices : ℕ → ℕ × (ℕ → ℕ)) :
    let G' := EdgeGraph.ofSimpleGraph G es hes
    let res := vizingMainClosed eulerChoices wrapChoices G'
    ∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ_s ∧
      ∀ i : Fin es.length, res.coloring i = some (χ_s s((es.get i).1, (es.get i).2)) :=
  vizingMainModel_isEdgeColoring hes eulerPartitionAlgoOfModel constructUFansAlgoOfSec7
    colorUFansAlgoOfSec8 eulerChoices wrapChoices

/-- **Three-stage high-probability composition over abstract adapted random variables specialized
to the constants of `vizingMainClosed`:**

This theorem does **not** mention `vizingMainClosed`, `eulerColorClosed`, or `wrapUpClosed` (and
never uses `seqRunDriven`'s fallback); it composes abstract adapted real-valued random variables
(`X_eul`, `R_wrap`, `Tdet_eul`, `lam_after`) on an arbitrary probability space with the concrete
constants of `theorem_1_1_closed_model` (`closedDDec = 15552`, `closedConstUf = 6250`, `closedC4`,
`closedCEul`, `closedCExt`, `closedKAlg`):
1. Dictionary restarts (`BadDict d x`, failing with probability `≤ ((max n 2) ^ (d + 2))⁻¹`),
2. `Euler-Color` (`lemma_10_4_tail` over `X_eul`),
3. `Wrap-Up` (`lemma_10_2_tail` over `R_wrap` at `closedConstUf = 6250`),

handling both `Δ ≤ 2` (deterministic base case; when instantiating across all simple graphs, pass a
dummy `k_eul x = 1`, `X_eul = 0`, `α_eul = β_eul = 1` on `Δ ≤ 2` graphs) and `3 ≤ Δ` uniformly to
obtain `∀ d, ∃ K, ∀ x, 1 - ((max n 2) ^ d)⁻¹ ≤ μ (Target x (K * (m * Nat.log 2 n + 1)))`.

**For WordRAM program proofs:** use `theorem_1_1_whp_ennreal_cost`
(`Vizing/Final/ProgramCompositions.lean`) instead, which accepts arbitrary program constants,
`ℝ≥0∞`-valued runtimes (excluding `⊤` on a null set), and requires no dummy `k_eul` for `Δ ≤ 2`. -/
theorem theorem_1_1_closed_whp {ι Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω}
    [IsProbabilityMeasure μ]
    (V E : ι → Type) [∀ x, Fintype (V x)] [∀ x, DecidableEq (V x)] [∀ x, DecidableEq (E x)]
    (G : ∀ x, EdgeGraph (V x) (E x)) (hsimp : ∀ x, (G x).IsSimple)
    (Target : ι → ℕ → Set Ω)
    (BadDict : ℕ → ι → Set Ω) (K_dict : ℕ → ℕ)
    (hdict : ∀ d x, μ.real (BadDict d x) ≤ (((max (Fintype.card (V x)) 2 : ℕ) : ℝ) ^ (d + 2))⁻¹)
    -- `Euler-Color` stochastic stage for `3 ≤ Δ`:
    (ℱ_eul : ι → Filtration ℕ m₀) (k_eul : ι → ℕ) [∀ x, NeZero (k_eul x)]
    (Tdet_eul : ι → ℝ) (X_eul : ∀ x, Fin (k_eul x) → Ω → ℝ)
    (α_eul β_eul : ∀ x, Fin (k_eul x) → ℝ)
    (hTdet_nn : ∀ x, 0 ≤ Tdet_eul x)
    (hX_meas : ∀ x (i : Fin (k_eul x)), Measurable[ℱ_eul x (i.val + 1)] (X_eul x i))
    (hα_pos : ∀ x i, 0 < α_eul x i) (hβ_pos : ∀ x i, 0 < β_eul x i)
    (hratio : ∀ x, 3 ≤ (G x).maxDeg → ∀ i,
      1 / (400 * (closedC4 : ℝ) * ((G x).maxDeg : ℝ)) ≤ β_eul x i / (2 * α_eul x i))
    (htail_eul : ∀ x, 3 ≤ (G x).maxDeg → ∀ (i : Fin (k_eul x)), ∀ δ' > 0, ∀ A,
      MeasurableSet[ℱ_eul x i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α_eul x i ≤ X_eul x i ω}) ≤
        μ.real A * Real.exp (-δ' * β_eul x i))
    (hT0_eul : ∀ x, 3 ≤ (G x).maxDeg →
      eulerT0 closedC4 (G x).edges.card (G x).maxDeg (Tdet_eul x)
        (∑ i, α_eul x i) (2 * ∑ i, α_eul x i / β_eul x i) ≤
        (closedCEul : ℝ) * ((G x).edges.card : ℝ) *
          (Real.log ((G x).maxDeg : ℝ) / Real.log 2 + 1))
    -- `Wrap-Up` stochastic stage for `3 ≤ Δ` when `wrapUpThreshold n < lam x`:
    (lam_after : ι → ℕ) (hlam_hi : ∀ x, lam_after x ≤ ceilDiv (G x).edges.card (G x).maxDeg)
    (ℱ_wrap : ι → Filtration ℕ m₀)
    (lamSeq : ι → ℕ → Ω → ℕ) (R_wrap : ι → ℕ → Ω → ℝ)
    (hwrap_meas : ∀ x j, j < extendToMaxIters closedDDec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) →
      Measurable[ℱ_wrap x j] (lamSeq x j))
    (hwrap_init : ∀ x ω, lamSeq x 0 ω ≤ lam_after x)
    (hwrap_mono : ∀ x j, j < extendToMaxIters closedDDec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω, lamSeq x (j + 1) ω ≤ lamSeq x j ω)
    (hwrap_decay : ∀ x j, j < extendToMaxIters closedDDec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω,
      wrapUpThreshold (Fintype.card (V x)) < lamSeq x j ω →
      (lamSeq x (j + 1) ω : ℝ) ≤ extendDecay closedDDec * (lamSeq x j ω : ℝ))
    (hwrap_zero : ∀ x j, j < extendToMaxIters closedDDec (lam_after x)
        (wrapUpThreshold (Fintype.card (V x))) → ∀ ω,
      lamSeq x j ω ≤ wrapUpThreshold (Fintype.card (V x)) → R_wrap x j ω = 0)
    (hwrap_tail : ∀ x, 3 ≤ (G x).maxDeg → wrapUpThreshold (Fintype.card (V x)) < lam_after x →
      ∀ j, j < extendToMaxIters closedDDec (lam_after x) (wrapUpThreshold (Fintype.card (V x))) →
      ∀ (L_lo : ℝ), 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ_wrap x j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq x j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((closedConstUf : ℝ) * ((G x).edges.card : ℝ))) ≤
          R_wrap x j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / 1800)))
    -- Link from bounded stage runtimes to `Target`:
    (hgood_base : ∀ d x, (G x).maxDeg ≤ 2 →
      (BadDict d x)ᶜ ⊆
        Target x ((K_dict d + closedKAlg d) *
          ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1)))
    (hgood_rec : ∀ d x, 3 ≤ (G x).maxDeg → ∀ ω, ω ∉ BadDict d x →
      Tdet_eul x + ∑ i, X_eul x i ω +
        (if wrapUpThreshold (Fintype.card (V x)) < lam_after x then
          extendToDetBound closedDDec 390 (G x).edges.card (G x).maxDeg (lam_after x)
            (wrapUpThreshold (Fintype.card (V x))) +
          ∑ j ∈ Finset.range (extendToMaxIters closedDDec (lam_after x)
            (wrapUpThreshold (Fintype.card (V x)))), R_wrap x j ω
         else 0) +
        (987 * ((G x).edges.card * Nat.log 2 (max (Fintype.card (V x)) 2) + 1) : ℕ) + 2 ≤
        (closedKAlg d : ℝ) * (((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1 : ℕ) : ℝ) →
      ω ∈ Target x ((K_dict d + closedKAlg d) *
        ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1))) :
    ∀ d : ℕ, ∃ K : ℕ, ∀ x : ι,
      1 - (((max (Fintype.card (V x)) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
        μ (Target x (K * ((G x).edges.card * Nat.log 2 (Fintype.card (V x)) + 1))) := by
  intro d
  refine ⟨K_dict d + closedKAlg d, fun x => ?_⟩
  set n := Fintype.card (V x)
  set m := (G x).edges.card
  set Δ := (G x).maxDeg
  have toENN : ∀ {S : Set Ω},
      μ.real S ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ →
      μ S ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    intro S hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
    have hpos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ (d + 2) :=
      pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
    have hcast : ENNReal.ofReal ((((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
        (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    rw [← hcast]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hS)
  by_cases hΔ2 : Δ ≤ 2
  · exact compose_three_stages_seq_absorb
      (Bad₁ := BadDict d x) (Bad₂ := ∅) (Bad₃ := ∅)
      (hsub := fun ω hω => hgood_base d x hΔ2 hω.1.1)
      (h₁ := toENN (hdict d x))
      (h₂ := by simp)
      (h₃ := by simp)
  · have hΔ3 : 3 ≤ Δ := by omega
    have hC4_pos : 1 ≤ closedC4 := eulerConstC4_pos (by unfold closedDDec; omega)
    set Sα := ∑ i, α_eul x i
    set Sratio := 2 * ∑ i, α_eul x i / β_eul x i
    set T₀_eul := eulerT0 closedC4 m Δ (Tdet_eul x) Sα Sratio
    obtain ⟨δ_eul, δ_wrap, hδe_pos, hδw_pos, hexp_eul, hexp_wrap, hbudget⟩ :=
      theorem_1_1_tail_to_whp_arith (D_dec := closedDDec) (constEuler := 1) (constCuf := 390)
        (constAct := 10) (constIter := 780) (constSucc := 2) (d := d)
        (hsimp x) hΔ3 (by unfold closedDDec; omega) (hT0_eul x hΔ3) (hlam_hi x)
    set BadEul : Set Ω := {ω | (1 + δ_eul) * (2 * T₀_eul) ≤ Tdet_eul x + ∑ i, X_eul x i ω}
    set BadWrp : Set Ω :=
      if wrapUpThreshold n < lam_after x then
        {ω | (1 + δ_wrap) * (2 * extendToT0 closedDDec 390 closedConstUf m Δ (lam_after x)
            (wrapUpThreshold n)) ≤
          extendToDetBound closedDDec 390 m Δ (lam_after x) (wrapUpThreshold n) +
            ∑ j ∈ Finset.range (extendToMaxIters closedDDec (lam_after x) (wrapUpThreshold n)),
              R_wrap x j ω}
      else ∅
    have hBadEul : μ.real BadEul ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ :=
      (lemma_10_4_tail (ℱ_eul x) hC4_pos hΔ3 (hTdet_nn x) (hX_meas x) (hα_pos x) (hβ_pos x)
        (hratio x hΔ3) (htail_eul x hΔ3) hδe_pos).trans hexp_eul
    have hBadWrp : μ.real BadWrp ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ := by
      dsimp only [BadWrp]
      split_ifs with hgt
      · have hm1 : 1 ≤ m := le_trans (by omega : 1 ≤ Δ) (G x).maxDeg_le_card_edges
        have htail_w := lemma_10_2_tail (ℱ_wrap x) (D_dec := closedDDec) (constCuf := 390)
          (constUf := closedConstUf) (m := m) (Δ := Δ) (lam := lam_after x)
          (lam0 := wrapUpThreshold n) (by unfold closedDDec; omega)
          (by unfold closedConstUf colorUFansConstUf; omega) hm1 (wrapUpThreshold_pos n) hgt
          (hwrap_meas x) (hwrap_init x) (hwrap_mono x) (hwrap_decay x) (hwrap_zero x)
          (hwrap_tail x hΔ3 hgt) hδw_pos
        exact htail_w.trans hexp_wrap
      · simp
    exact compose_three_stages_seq_absorb
      (Bad₁ := BadDict d x) (Bad₂ := BadEul) (Bad₃ := BadWrp)
      (hsub := fun ω ⟨⟨h1, h2⟩, h3⟩ => by
        refine hgood_rec d x hΔ3 ω h1 ?_
        have hlt_eul : Tdet_eul x + ∑ i, X_eul x i ω < (1 + δ_eul) * (2 * T₀_eul) := by
          simpa [BadEul, Set.mem_compl_iff, not_le] using h2
        have hle_wrap :
            (if wrapUpThreshold n < lam_after x then
              extendToDetBound closedDDec 390 m Δ (lam_after x) (wrapUpThreshold n) +
                ∑ j ∈ Finset.range (extendToMaxIters closedDDec (lam_after x) (wrapUpThreshold n)),
                  R_wrap x j ω
             else 0) ≤
            (if wrapUpThreshold n < lam_after x then
              (1 + δ_wrap) * (2 * extendToT0 closedDDec 390 closedConstUf m Δ (lam_after x)
                (wrapUpThreshold n))
             else 0) := by
          split_ifs with hgt
          · have hlt_w : extendToDetBound closedDDec 390 m Δ (lam_after x) (wrapUpThreshold n) +
                ∑ j ∈ Finset.range (extendToMaxIters closedDDec (lam_after x) (wrapUpThreshold n)),
                  R_wrap x j ω <
                (1 + δ_wrap) * (2 * extendToT0 closedDDec 390 closedConstUf m Δ (lam_after x)
                  (wrapUpThreshold n)) := by
              simpa [BadWrp, hgt, Set.mem_compl_iff, not_le] using h3
            exact hlt_w.le
          · exact le_rfl
        change (Tdet_eul x + ∑ i, X_eul x i ω +
            (if wrapUpThreshold n < lam_after x then
              extendToDetBound closedDDec 390 m Δ (lam_after x) (wrapUpThreshold n) +
                ∑ j ∈ Finset.range (extendToMaxIters closedDDec (lam_after x) (wrapUpThreshold n)),
                  R_wrap x j ω
             else 0)) +
            ((987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) : ℝ) + 2 ≤
            (closedKAlg d : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ)
        have hbud : ((1 + δ_eul) * (2 * T₀_eul) +
            (if wrapUpThreshold n < lam_after x then
              (1 + δ_wrap) * (2 * extendToT0 closedDDec 390 closedConstUf m Δ (lam_after x)
                (wrapUpThreshold n))
             else 0)) +
            ((987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) : ℝ) + 2 ≤
            (closedKAlg d : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
          simpa [closedKAlg, closedCEul, closedCExt, closedConstUf, T₀_eul, Sα, Sratio, n, m, Δ]
            using hbudget
        linarith)
      (h₁ := toENN (hdict d x))
      (h₂ := toENN ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans hBadEul))
      (h₃ := toENN ((measureReal_mono Set.inter_subset_right (measure_ne_top μ _)).trans hBadWrp))

end ClosedTheorem1_1

/-! ### Part 2: Closed Lemma A.10 model composition (no interface parameters) -/

/-- Decay denominator `max 2 (18 * 864) = 15552` for closed multigraph `Extend-To` with
`multiConstructUFansAlgoOfMulti7` (`cufDenom = 18`) and `multiColorUFansAlgoOfMulti8`
(`colorDenom = 864`). -/
def multiClosedDDec : ℕ :=
  multiExtendDecayDenom 18 864

/-- Subproblem constant `C₄` for closed multigraph `Euler-Color` with
`multiConstructUFansAlgoOfMulti7` (`cufDenom = 18, constCuf = 718`) and
`multiColorUFansAlgoOfMulti8` (`constUf = 6250`). -/
def multiClosedC4 : ℕ :=
  eulerConstC4Gen 18 multiClosedDDec 718 closedConstUf

/-- Total expected-time constant `C_eul` for closed multigraph `Euler-Color` with
`multiEulerPartitionAlgoOfModel` (`constEuler = 1`), `multiConstructUFansAlgoOfMulti7`
(`cufDenom = 18, constCuf = 718`), and `multiColorUFansAlgoOfMulti8` (`(10, 780, 2)`). -/
def multiClosedCEul : ℕ :=
  multiEulerTotalConst 18 multiClosedDDec 1 718 10 780 2

section ClosedLemmaA_10

variable {V E : Type} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Closed multigraph `Euler-Color` model (no interface parameters):**
plugs in `multiEulerPartitionAlgoOfModel` (`Vizing/Graph/EulerModel.lean`),
`multiConstructUFansAlgoOfMulti7` (`Vizing/MultiConstruct/Main.lean`), and
`multiColorUFansAlgoOfMulti8` (`Vizing/Final/MultiColorBridge.lean`). Total for every trace
`(B, ρ)` because `multiColorUFansAlgoOfMulti8` uses `seqRunDriven`'s good-u-fan fallback after
`B` steps; coincides identically with `EdgeGraph.colorUFansSeqRunK` whenever each `Color-U-Fans`
call ends within `B` steps (`seqRunDriven_eq_colorUFansSeqRunK`). -/
noncomputable def multiEulerColorClosed (choices : List Bool → ℕ → ℕ × (ℕ → ℕ))
    (G : EdgeGraph V E) : EulerColorResult E :=
  multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
    multiColorUFansAlgoOfMulti8 choices G

/-- **Closed Lemma A.10 deterministic model composition (one statement, no interface parameter):**

Plugs `multiEulerPartitionAlgoOfModel`, `multiConstructUFansAlgoOfMulti7`, and
`multiColorUFansAlgoOfMulti8` into `multiEulerColor`. On every loopless multigraph `G`
(`n = |V|`, `m = |E|`, `Δ = G.maxDeg`, `μ = G.maxMult`):
1. Returns a partial `(Δ + μ)`-edge coloring leaving at most `⌈m / Δ⌉` uncolored edges.
2. Base case (`Δ ≤ 2`): colors all edges with `res.subproblems = []` and `res.totalSteps ≤ 10 m + 1`.
3. Recursive case (`3 ≤ Δ`): `res.subproblems ≠ []`, all subproblem invariants hold with
   `multiClosedC4`, `eulerT0 ≤ multiClosedCEul · m · (log₂ Δ + 1)`, and whenever `n ≤ 2 m` (no
   isolated vertices) and `d : ℕ`, setting `δ = 800 (d + 2)` yields failure probability
   `≤ ((max n 2) ^ (d + 2))⁻¹` at time `≤ 3204 · multiClosedCEul · (d + 2) · (m · (Nat.log 2 Δ + 1) + 1)`.

**Totality fallback:** this theorem holds unconditionally for every trace `(B, ρ)` because
`multiColorUFansAlgoOfMulti8` uses `seqRunDriven`'s good-u-fan fallback after `B` steps. The
paper's actual algorithm (`EdgeGraph.colorUFansSeqRunK`) is the case where every `Color-U-Fans`
call ends within `B` steps (`seqRunDriven_eq_colorUFansSeqRunK`). -/
theorem lemma_A_10_closed_model (choices : List Bool → ℕ → ℕ × (ℕ → ℕ)) (G : EdgeGraph V E) :
    let res := multiEulerColorClosed choices G
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let D := eulerExactDepth Δ
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv m Δ ∧
    (Δ ≤ 2 →
      (G.uncolored res.coloring).card = 0 ∧
      res.subproblems = [] ∧
      res.totalSteps ≤ 10 * m + 1) ∧
    (3 ≤ Δ →
      1 ≤ D ∧ D ≤ Nat.clog 2 Δ ∧
      res.subproblems ≠ [] ∧
      (∀ sub ∈ res.subproblems,
        sub.depth < D ∧ 3 ≤ sub.ΔH ∧ sub.ΔH ≤ sub.mH ∧ sub.ΔH ≤ Δ ∧
        sub.lam0H = ceilDiv sub.mH sub.ΔH ∧
        sub.lamBefore ≤ 7 * sub.lam0H ∧
        1 / (400 * (multiClosedC4 : ℝ) * (Δ : ℝ)) ≤
          eulerBeta sub.mH sub.ΔH / (2 * eulerAlpha multiClosedC4 sub.mH)) ∧
      let T₀ := eulerT0 multiClosedC4 m Δ (res.eulerDetSteps : ℝ)
        (subproblemsAlphaSum multiClosedC4 res.subproblems)
        (subproblemsRatioSum multiClosedC4 res.subproblems)
      T₀ ≤ (multiClosedCEul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      (n ≤ 2 * m → ∀ d : ℕ,
        let δ := (800 * (d + 2) : ℝ)
        0 < δ ∧
        Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
          (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
        (1 + δ) * (2 * T₀) ≤
          ((3204 * multiClosedCEul * (d + 2) : ℕ) : ℝ) * ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))) := by
  have hmod := lemma_A_10_model multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
    multiColorUFansAlgoOfMulti8 choices G
  dsimp only [multiEulerColorClosed]
  refine ⟨hmod.1, hmod.2.1, hmod.2.2.1, ?_⟩
  intro hΔ3
  have hrec := hmod.2.2.2 hΔ3
  have hdetR : ((multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
      multiColorUFansAlgoOfMulti8 choices G).eulerDetSteps : ℝ) ≤
      ((6 * eulerNodeConst 1 : ℕ) : ℝ) * (eulerExactDepth G.maxDeg : ℝ) *
        (G.edges.card : ℝ) := by
    have h1 : (multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
        multiColorUFansAlgoOfMulti8 choices G).eulerDetSteps ≤
        6 * eulerNodeConst 1 * eulerExactDepth G.maxDeg * G.edges.card := hrec.2.2.2.2.2.1
    have h2 : ((6 * eulerNodeConst 1 * eulerExactDepth G.maxDeg * G.edges.card : ℕ) : ℝ) =
        ((6 * eulerNodeConst 1 : ℕ) : ℝ) * (eulerExactDepth G.maxDeg : ℝ) *
          (G.edges.card : ℝ) := by push_cast; ring
    exact le_trans (by exact_mod_cast h1) (le_of_eq h2)
  have hT0 : eulerT0 multiClosedC4 G.edges.card G.maxDeg
      ((multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
        multiColorUFansAlgoOfMulti8 choices G).eulerDetSteps : ℝ)
      (subproblemsAlphaSum multiClosedC4
        (multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
          multiColorUFansAlgoOfMulti8 choices G).subproblems)
      (subproblemsRatioSum multiClosedC4
        (multiEulerColor multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
          multiColorUFansAlgoOfMulti8 choices G).subproblems) ≤
      (multiClosedCEul : ℝ) * (G.edges.card : ℝ) *
        (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1) :=
    multiEulerT0_le_const_mul_log2 (cufDenom := 18) (D_dec := multiClosedDDec)
      (constEuler := 1) (constCuf := 718) (constAct := 10) (constIter := 780) (constSucc := 2)
      hΔ3 hdetR hrec.2.2.2.2.2.2.1 hrec.2.2.2.2.2.2.2
  refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hT0, fun hnm d => ?_⟩
  exact lemma_A_10_whp_arith hΔ3 G.maxDeg_le_card_edges hnm hT0

/-- Closed `EdgeGraph.ofEdgeList es hloop` bridge for Lemma A.10 (no interface parameter). Holds
for every trace `(B, ρ)` via `seqRunDriven`'s fallback after `B` steps; coincides with
`EdgeGraph.colorUFansSeqRunK` whenever each call ends within `B` steps
(`seqRunDriven_eq_colorUFansSeqRunK`). -/
theorem lemma_A_10_closed_ofEdgeList {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (choices : List Bool → ℕ → ℕ × (ℕ → ℕ)) :
    let G := EdgeGraph.ofEdgeList es hloop
    let res := multiEulerColorClosed choices G
    G.IsPartialColoring (multiMaxDegree es + maxEdgeMultiplicity es) res.coloring ∧
    (G.uncolored res.coloring).card ≤ ceilDiv es.length (multiMaxDegree es) :=
  lemma_A_10_ofEdgeList hloop multiEulerPartitionAlgoOfModel multiConstructUFansAlgoOfMulti7
    multiColorUFansAlgoOfMulti8 choices

omit [DecidableEq E] in
/-- **High-probability Lemma A.10 composition over abstract adapted real-valued random variables
specialized to the constants of `multiEulerColorClosed`:**

This theorem does **not** mention `multiEulerColorClosed` (and never uses `seqRunDriven`'s
fallback); it specializes `lemma_A_10_whp_ennreal` over abstract adapted real-valued random
variables (`X`, `Tdet`) to the concrete constants `multiClosedC4` and `multiClosedCEul` of
`lemma_A_10_closed_model` (for `3 ≤ G.maxDeg` and `n ≤ 2 m`).

**For WordRAM program proofs:** use `lemma_A_10_whp_ennreal_cost`
(`Vizing/Final/ProgramCompositions.lean`) instead, which accepts arbitrary program constants
`(C_eul, C4)` and `ℝ≥0∞`-valued runtimes (excluding `⊤` on a null set). -/
theorem lemma_A_10_closed_whp
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀) {k : ℕ} [NeZero k]
    {G : EdgeGraph V E} (hΔ : 3 ≤ G.maxDeg) (hnm : Fintype.card V ≤ 2 * G.edges.card)
    {Tdet : ℝ} (hTdet : 0 ≤ Tdet)
    {X : Fin k → Ω → ℝ} {α β : Fin k → ℝ}
    (hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X i))
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i,
      1 / (400 * (multiClosedC4 : ℝ) * (G.maxDeg : ℝ)) ≤ β i / (2 * α i))
    (htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      μ.real (A ∩ {ω | (1 + δ') * α i ≤ X i ω}) ≤ μ.real A * Real.exp (-δ' * β i))
    (hT₀ : eulerT0 multiClosedC4 G.edges.card G.maxDeg Tdet
        (∑ i, α i) (2 * ∑ i, α i / β i) ≤
      (multiClosedCEul : ℝ) * (G.edges.card : ℝ) *
        (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (d : ℕ) :
    1 - (((max (Fintype.card V) 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      μ {ω | Tdet + ∑ i, X i ω ≤
        ((3204 * multiClosedCEul * (d + 2) : ℕ) : ℝ) *
          ((G.edges.card * (Nat.log 2 G.maxDeg + 1) + 1 : ℕ) : ℝ)} :=
  lemma_A_10_whp_ennreal ℱ
    (eulerConstC4Gen_pos (two_le_multiExtendDecayDenom 18 864))
    hΔ G.maxDeg_le_card_edges hnm hTdet hX_meas hα hβ hratio htail hT₀

end ClosedLemmaA_10

end Vizing
