module

public import Vizing.Final.EulerColor
public import Vizing.Final.WrapUp
public import Vizing.SmallDelta.Compose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-level composition for Theorem 1.1 (`Euler-Color` + `Wrap-Up`)

This file composes `Euler-Color` (Lemma 10.4, `Vizing/Final/EulerColor.lean`) and `Wrap-Up`
(Lemma 10.5, `Vizing/Final/WrapUp.lean`) into the top-level algorithm model of Theorem 1.1
(`intro.tex:13`, `logn.tex:169`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), and proves
the final arithmetic and high-probability composition matching `EdgeColoringStatement` in
`Vizing/Statement/Main.lean`:

* `VizingMainResult`, `vizingMainModel`, `vizingMainModel_spec`: top-level model running
  `Euler-Color` (Lemma 10.4) followed directly by `Wrap-Up` (Lemma 10.5), as stated at
  `logn.tex:169`, returning a full `(Δ + 1)`-edge coloring of any simple graph `G`.
* `vizingMainModel_isEdgeColoring`: bridge to `IsEdgeColoring G (G.maxDegree + 1)` on
  `SimpleGraph (Fin n)` with `IsEdgeList G es`.
* `mul_nat_log_max_two_eq`: exact equality `m * Nat.log 2 (max n 2) + 1 = m * Nat.log 2 n + 1`
  for every simple graph on `V` (`n = Fintype.card V`), connecting `max n 2` in the analysis to
  `Vizing/Statement/Main.lean`.
* `theorem_1_1_tail_to_whp_arith`: explicit-constant real-number arithmetic combining
  Lemma 10.4 (Corollary 1) and Lemma 10.5 for every `d : ℕ` (with one algorithm independent of
  `d`) into failure bounds `≤ ((max n 2) ^ (d + 2))⁻¹` at total time
  `≤ K(d) · (m · Nat.log 2 n + 1)`.
* `theorem_1_1_compose_whp`: three-stage high-probability composition (dictionary restarts +
  `Euler-Color` + `Wrap-Up`) via `Vizing.compose_three_stages_seq_absorb`
  (`Vizing/SmallDelta/Compose.lean`), directly yielding the exact
  `∀ d, ∃ K, ∀ G, 1 - (max n 2)^{-d} ≤ μ (Good G (K * (m * Nat.log 2 n + 1)))` shape of
  `EdgeColoringStatement`.

**For WordRAM program proofs:** use `theorem_1_1_compose_whp` (abstract event-level composition with
arbitrary program constants `K_dict, K_euler, K_wrap`), or `theorem_1_1_whp_ennreal_cost` together
with `theorem_1_1_tail_to_whp_arith_gen`, `lemma_10_4_tail_ennreal`, and `lemma_10_2_tail_ennreal`
in `Vizing/Final/ProgramCompositions.lean` for arbitrary program constants and `ℝ≥0∞`-valued costs
(do not use `ClosedModels.lean`, which hardcodes the Lean models' step constants).
-/

@[expose] public section

open Real MeasureTheory Set
open scoped ENNReal

namespace Vizing

/-! ### Top-level model for Theorem 1.1 -/

/-- Output of the top-level Section 10 algorithm model (`Euler-Color` followed by `Wrap-Up`). -/
structure VizingMainResult (E : Type*) where
  coloring : E → Option ℕ
  eulerSteps : ℕ
  wrapSteps : ℕ

namespace VizingMainResult

variable {E : Type*}

/-- Total model steps of the top-level algorithm. -/
def totalSteps (r : VizingMainResult E) : ℕ :=
  r.eulerSteps + r.wrapSteps + 1

end VizingMainResult

section MainModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Top-level Lean model of the Theorem 1.1 algorithm (`logn.tex:169`).**
Runs `Euler-Color(G)` (Lemma 10.4) to color all but at most `⌈m / Δ⌉` edges (or all edges when
`Δ ≤ 2`), then runs `Wrap-Up(G, χ)` (Lemma 10.5) to color any remaining uncolored edges. -/
noncomputable def vizingMainModel (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E)
    (eulerChoices : List Bool → ℕ → col.Choice) (wrapChoices : ℕ → col.Choice)
    (G : EdgeGraph V E) : VizingMainResult E :=
  let ec := eulerColor ep cuf col eulerChoices G
  let wu := wrapUp cuf col wrapChoices G ec.coloring
  ⟨wu.coloring, ec.totalSteps, wu.totalSteps⟩

/-- **Correctness and step decomposition of `vizingMainModel` (Theorem 1.1 model).**

On every simple graph `G`:
1. Returns a full `(G.maxDeg + 1)`-edge coloring of `G`.
2. Records `eulerSteps = ec.totalSteps`, `wrapSteps = wu.totalSteps`, and
   `totalSteps = ec.totalSteps + wu.totalSteps + 1`, with `(G.uncolored ec.coloring).card ≤ ⌈m / Δ⌉`.
3. When `Δ ≤ 2` (which includes `m = 0`), `Euler-Color` finishes in its base case with `0`
   uncolored edges and `Wrap-Up` returns immediately, so `totalSteps ≤ 10 * m + 3`. -/
theorem vizingMainModel_spec (ep : EulerPartitionAlgo V E) (cuf : ConstructUFansAlgo V E)
    (col : ColorUFansAlgo V E)
    (eulerChoices : List Bool → ℕ → col.Choice) (wrapChoices : ℕ → col.Choice)
    {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    let res := vizingMainModel ep cuf col eulerChoices wrapChoices G
    let ec := eulerColor ep cuf col eulerChoices G
    let wu := wrapUp cuf col wrapChoices G ec.coloring
    let m := G.edges.card
    G.IsFullColoring (G.maxDeg + 1) res.coloring ∧
    (G.uncolored ec.coloring).card ≤ ceilDiv m G.maxDeg ∧
    res.eulerSteps = ec.totalSteps ∧
    res.wrapSteps = wu.totalSteps ∧
    res.totalSteps = ec.totalSteps + wu.totalSteps + 1 ∧
    (G.maxDeg ≤ 2 → res.eulerSteps ≤ 10 * m + 1 ∧ res.wrapSteps = 1 ∧
      res.totalSteps ≤ 10 * m + 3) := by
  have hec := lemma_10_4_model ep cuf col eulerChoices hsimp
  set ec := eulerColor ep cuf col eulerChoices G
  have hwu := lemma_10_5_model cuf col wrapChoices hsimp hec.1
  refine ⟨hwu.1, hec.2.1, rfl, rfl, rfl, ?_⟩
  intro hle2
  have hbase := hec.2.2.1 hle2
  have hwu_triv : (wrapUp cuf col wrapChoices G ec.coloring).totalSteps = 1 := by
    unfold wrapUp
    have hcond : G.edges.card = 0 ∨ (G.uncolored ec.coloring).card = 0 := Or.inr hbase.1
    rw [ite_eq_left hcond]
    rfl
  change ec.totalSteps ≤ 10 * G.edges.card + 1 ∧
    (wrapUp cuf col wrapChoices G ec.coloring).totalSteps = 1 ∧
    ec.totalSteps + (wrapUp cuf col wrapChoices G ec.coloring).totalSteps + 1 ≤
      10 * G.edges.card + 3
  omega

/-- **Bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`) for Theorem 1.1:**
running `vizingMainModel` on `EdgeGraph.ofSimpleGraph G es hes` produces a valid
`(G.maxDegree + 1)`-edge coloring of `G : SimpleGraph (Fin n)`. -/
theorem vizingMainModel_isEdgeColoring {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es)
    (ep : EulerPartitionAlgo (Fin n) (Fin es.length))
    (cuf : ConstructUFansAlgo (Fin n) (Fin es.length))
    (col : ColorUFansAlgo (Fin n) (Fin es.length))
    (eulerChoices : List Bool → ℕ → col.Choice) (wrapChoices : ℕ → col.Choice) :
    let G' := EdgeGraph.ofSimpleGraph G es hes
    let res := vizingMainModel ep cuf col eulerChoices wrapChoices G'
    ∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ_s ∧
      ∀ i : Fin es.length, res.coloring i = some (χ_s s((es.get i).1, (es.get i).2)) := by
  intro G' res
  have hspec := vizingMainModel_spec ep cuf col eulerChoices wrapChoices
    (EdgeGraph.isSimple_ofSimpleGraph hes)
  have hfull : G'.IsFullColoring (G.maxDegree + 1) res.coloring := by
    rw [← EdgeGraph.maxDeg_ofSimpleGraph hes]
    exact hspec.1
  exact EdgeGraph.exists_isEdgeColoring_of_isFullColoring hfull

omit [DecidableEq E] in
/-- For every simple graph `G` on `V` (`n = Fintype.card V`, `m = G.edges.card`),
`m * Nat.log 2 (max n 2) + 1 = m * Nat.log 2 n + 1`. -/
theorem mul_nat_log_max_two_eq (G : EdgeGraph V E) :
    G.edges.card * Nat.log 2 (max (Fintype.card V) 2) + 1 =
      G.edges.card * Nat.log 2 (Fintype.card V) + 1 := by
  by_cases hn : Fintype.card V ≤ 1
  · have hm0 : G.edges.card = 0 := G.card_edges_eq_zero_of_card_le_one hn
    simp [hm0]
  · have hmax : max (Fintype.card V) 2 = Fintype.card V := Nat.max_eq_left (by omega)
    rw [hmax]

end MainModel

/-! ### Real-number and `ℝ≥0∞` high-probability composition for Theorem 1.1 -/

/-- Explicit time constant for `Euler-Color` (`C_eul := 6 * C_node + 2402 * C₄`) such that
`eulerT0 ≤ C_eul · m · (log₂ Δ + 1)`. -/
def eulerTotalConst (D_dec constEuler constCuf constAct constIter constSucc : ℕ) : ℕ :=
  6 * eulerNodeConst constEuler +
    2402 * eulerConstC4 D_dec constCuf (colorUFansConstUf constAct constIter constSucc)

/-- Combined `Euler-Color` expected-time upper bound `T₀ ≤ C_eul · m · (log₂ Δ + 1)` from the
tree bounds of `lemma_10_4_model`. -/
theorem eulerT0_le_const_mul_log2 {D_dec constEuler constCuf constAct constIter constSucc m Δ : ℕ}
    (hΔ : 3 ≤ Δ) {Tdet Sα Sratio : ℝ}
    (hTdet : Tdet ≤ (6 * eulerNodeConst constEuler : ℕ) * (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSα : Sα ≤
      (eulerConstC4 D_dec constCuf (colorUFansConstUf constAct constIter constSucc) : ℝ) *
        (eulerExactDepth Δ : ℝ) * (m : ℝ))
    (hSratio : Sratio ≤
      1200 * (eulerConstC4 D_dec constCuf (colorUFansConstUf constAct constIter constSucc) : ℝ) *
        (eulerExactDepth Δ : ℝ) * (m : ℝ)) :
    eulerT0 (eulerConstC4 D_dec constCuf (colorUFansConstUf constAct constIter constSucc))
        m Δ Tdet Sα Sratio ≤
      (eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc : ℝ) * (m : ℝ) *
        (Real.log (Δ : ℝ) / Real.log 2 + 1) :=
  eulerT0_le hΔ hTdet hSα hSratio

/-- **Combined Theorem 1.1 tail-to-w.h.p. arithmetic (for every `d : ℕ` with one algorithm):**
on any simple graph `G` on `V` (`n = Fintype.card V`, `m = G.edges.card`, `Δ = G.maxDeg ≥ 3`),
given `2 ≤ D_dec`, `T₀_eul ≤ C_eul · m · (log₂ Δ + 1)`, and `lam ≤ ⌈m / Δ⌉`:
- There exist `δ_eul > 0` and `δ_wrap > 0` (independent of the algorithm, depending on `d`) such
  that BOTH tail probabilities are `≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹`,
- AND the combined time budget `(1 + δ_eul) · 2 T₀_eul + wrapBudget + 1` is at most
  `K_alg(d) · (m · Nat.log 2 n + 1)` where
  `K_alg(d) = (1204 * C_eul + 72 * C_ext) * (d + 2) + 989`. -/
theorem theorem_1_1_tail_to_whp_arith {V E : Type*} [Fintype V] [DecidableEq V]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (hΔ3 : 3 ≤ G.maxDeg)
    {D_dec constEuler constCuf constAct constIter constSucc lam d : ℕ}
    (hD : 2 ≤ D_dec)
    {T₀_eul : ℝ}
    (hT₀_eul : T₀_eul ≤
      (eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc : ℝ) *
        (G.edges.card : ℝ) * (Real.log (G.maxDeg : ℝ) / Real.log 2 + 1))
    (hlam_hi : lam ≤ ceilDiv G.edges.card G.maxDeg) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let C_eul := eulerTotalConst D_dec constEuler constCuf constAct constIter constSucc
    let C_uf := colorUFansConstUf constAct constIter constSucc
    let C_ext := extendToConst D_dec constCuf C_uf
    let K_alg := (1204 * C_eul + 72 * C_ext) * (d + 2) + 989
    ∃ δ_eul δ_wrap : ℝ,
      0 < δ_eul ∧ 0 < δ_wrap ∧
      Real.exp (-(δ_eul * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      Real.exp (-(δ_wrap * (wrapUpThreshold n : ℝ) / 200)) ≤
        (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
      (1 + δ_eul) * (2 * T₀_eul) +
        (if wrapUpThreshold n < lam then
          (1 + δ_wrap) * (2 * extendToT0 D_dec constCuf C_uf m Δ lam (wrapUpThreshold n))
         else 0) +
        (987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) + 2 ≤
        (K_alg : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
  intro n m Δ C_eul C_uf C_ext K_alg
  have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
  have hΔn1 : Δ + 1 ≤ n := G.maxDeg_add_one_le_card hsimp (by omega)
  have hn4 : 4 ≤ n := by omega
  have hΔn : Δ ≤ n := by omega
  have hmn : m ≤ n * n := G.card_edges_le_card_sq hsimp
  have hlog_eq : m * Nat.log 2 (max n 2) + 1 = m * Nat.log 2 n + 1 := mul_nat_log_max_two_eq G
  have heul := lemma_10_4_general_whp_arith (C_eul := C_eul) (d := d) hΔ3 hΔm hn4 hΔn hT₀_eul
  refine ⟨200 * ((d + 2 : ℕ) : ℝ) * (Real.log (n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2)),
    2 * ((d + 2 : ℕ) : ℝ), heul.1, by positivity, heul.2.1, ?_, ?_⟩
  · have hmax_pos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n 2)
    have hpow_eq : (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ =
        Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log ((max n 2 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hceil : 100 * Real.log ((max n 2 : ℕ) : ℝ) ≤ (wrapUpThreshold n : ℝ) :=
      wrapUpThreshold_ge_real n
    have hd2_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  · have hb1 : (1 + 200 * ((d + 2 : ℕ) : ℝ) * (Real.log (n : ℝ) / (Real.log (Δ : ℝ) / Real.log 2))) *
        (2 * T₀_eul) ≤ ((1204 * C_eul * (d + 2) : ℕ) : ℝ) * ((m * Nat.log 2 n + 1 : ℕ) : ℝ) :=
      heul.2.2
    split_ifs with hgt
    · have hwu := lemma_10_5_whp_arith (D_dec := D_dec) (constCuf := constCuf) (constUf := C_uf)
        (d := d) hD (by omega : 1 ≤ Δ) hΔm hmn hlam_hi hgt
      have hb2 : (1 + 2 * ((d + 2 : ℕ) : ℝ)) *
            (2 * extendToT0 D_dec constCuf C_uf m Δ lam (wrapUpThreshold n)) +
          ((987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) : ℝ) + 1 ≤
          ((72 * C_ext * (d + 2) + 988 : ℕ) : ℝ) * ((m * Nat.log 2 (max n 2) + 1 : ℕ) : ℝ) :=
        hwu.2.2
      rw [hlog_eq] at hb2 ⊢
      have hcast : (K_alg : ℝ) =
          ((1204 * C_eul * (d + 2) : ℕ) : ℝ) + ((72 * C_ext * (d + 2) + 988 : ℕ) : ℝ) + 1 := by
        unfold K_alg
        push_cast
        ring
      rw [hcast]
      have hmlog_ge1 : (1 : ℝ) ≤ ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m * Nat.log 2 n + 1)
      nlinarith
    · rw [hlog_eq, Nat.cast_mul, Nat.cast_ofNat]
      have hmlog_ge1 : (1 : ℝ) ≤ ((m * Nat.log 2 n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ m * Nat.log 2 n + 1)
      have hK_ge : ((1204 * C_eul * (d + 2) : ℕ) : ℝ) + 989 ≤ (K_alg : ℝ) := by
        unfold K_alg
        push_cast
        have hnn : 0 ≤ (C_ext : ℝ) * ((d : ℝ) + 2) := by positivity
        nlinarith
      nlinarith

/-- **Three-stage high-probability composition for Theorem 1.1 (`EdgeColoringStatement` shape).**

Combines three sequential events on a probability space `(Ω, μ)`:
1. Dictionary event (`BadDict`): restarting dynamic dictionary attempts (Proposition 5.6,
   [DietzfelbingerH90]) succeed with total dictionary steps `≤ K_dict d · f`, failing with
   probability at most `((max n 2) ^ (d + 2))⁻¹`.
2. `Euler-Color` event (`BadEuler`, conditioned on `BadDictᶜ`): finishes in `≤ K_euler d · f`
   steps, failing with probability at most `((max n 2) ^ (d + 2))⁻¹` (Lemma 10.4, Corollary 1).
3. `Wrap-Up` event (`BadWrap`, conditioned on `BadDictᶜ ∩ BadEulerᶜ`): finishes in `≤ K_wrap d · f`
   steps, failing with probability at most `((max n 2) ^ (d + 2))⁻¹` (Lemma 10.5).

Yields the exact quantifier and `ℝ≥0∞` probability shape of `EdgeColoringStatement` in
`Vizing/Statement/Main.lean`: for every `d : ℕ` there exists `K : ℕ` (independent of the graph)
such that on every graph `x`, `1 - (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ (Target x (K * f x))`. -/
theorem theorem_1_1_compose_whp {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    (n : ι → ℕ) (f : ι → ℕ) (Target : ι → ℕ → Set Ω)
    (BadDict BadEuler BadWrap : ℕ → ι → Set Ω)
    (K_dict K_euler K_wrap : ℕ → ℕ)
    (hTarget_mono : ∀ x {T₁ T₂}, T₁ ≤ T₂ → Target x T₁ ⊆ Target x T₂)
    (hgood : ∀ d x,
      (BadDict d x)ᶜ ∩ (BadEuler d x)ᶜ ∩ (BadWrap d x)ᶜ ⊆
        Target x ((K_dict d + K_euler d + K_wrap d) * f x))
    (hdict : ∀ d x, μ.real (BadDict d x) ≤ (((max (n x) 2 : ℕ) : ℝ) ^ d)⁻¹)
    (heuler : ∀ d x, μ.real ((BadDict d x)ᶜ ∩ BadEuler d x) ≤ (((max (n x) 2 : ℕ) : ℝ) ^ d)⁻¹)
    (hwrap : ∀ d x,
      μ.real ((BadDict d x)ᶜ ∩ (BadEuler d x)ᶜ ∩ BadWrap d x) ≤
        (((max (n x) 2 : ℕ) : ℝ) ^ d)⁻¹) :
    ∀ d : ℕ, ∃ K : ℕ, ∀ x : ι,
      1 - (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤ μ (Target x (K * f x)) := by
  intro d
  refine ⟨K_dict (d + 2) + K_euler (d + 2) + K_wrap (d + 2), fun x => ?_⟩
  have toENN : ∀ {S : Set Ω},
      μ.real S ≤ (((max (n x) 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ →
      μ S ≤ (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    intro S hS
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ S)]
    have hpos : (0 : ℝ) < ((max (n x) 2 : ℕ) : ℝ) ^ (d + 2) :=
      pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
    have hcast : ENNReal.ofReal ((((max (n x) 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
        (((max (n x) 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast]
    rw [← hcast]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hS)
  exact compose_three_stages_seq_absorb
    (hsub := fun ω hω => hTarget_mono x le_rfl (hgood (d + 2) x hω))
    (h₁ := toENN (hdict (d + 2) x))
    (h₂ := toENN (heuler (d + 2) x))
    (h₃ := toENN (hwrap (d + 2) x))

end Vizing
