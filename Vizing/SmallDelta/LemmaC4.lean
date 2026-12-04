module

public import Vizing.SmallDelta.MSVAAttempts
public import Vizing.SmallDelta.VizingPerEdge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Full models for Lemma C.4 and the multigraph `Δ ≥ n` bypass (Stage 3 of Corollary C.1)

This file formalizes **Lemma C.4 (`lem:Delta-second`, `small-delta.tex:56-101`)**, its multigraph
analogue (`small-delta.tex:109-123`), and the multigraph `Δ ≥ n` bypass (see `corrections/paper.md`,
"Lemma C.4, Case 1 in multigraphs") of S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `Stage3Result`: output structure of Stage 3 recording the coloring, whether Case 2 ran,
  whether all MSVA steps succeeded, the per-edge attempt counts, and total steps.
* `smallDeltaStage3` and `lemma_C_4_model`: Stage 3 model for simple graphs (`Δ + 1` colors),
  splitting on `n / log n ≤ Δ^{2c}` (Case 1: deterministic `vizingColorRemaining` in
  `≤ 397 * (m * (log₂ Δ + 1) + 1)` steps) vs `Δ^{2c} < n / log n` (Case 2: `msvaColorAll`).
* `multiSmallDeltaStage3` and `lemma_C_4_multi_model`: Stage 3 model for loopless multigraphs
  with `Δ ≤ n` (`Δ + μ` colors), splitting Case 1 (deterministic `multiVizingColorRemaining` in
  `≤ 1585 * (m * (log₂ Δ + 1) + 1)` steps) vs Case 2 (`msvaColorAll`).
* `multiBypassStage3` and `multiBypassStage3_spec`: for multigraphs with `n ≤ Δ`, bypasses Stage 2
  and colors all `≤ ⌈m / Δ⌉` uncolored edges left by Lemma A.10 directly via
  `multiVizingColorRemaining` in `≤ 26 * m + 1` deterministic steps.

Departure from the paper:
1. `small-delta.tex:9-16, 41, 83` assumes `m ≥ n` in Lemma C.4 without excluding isolated vertices
   in Corollary C.1. The Stage 3 models here require no isolated vertices (`∀ v, 0 < G.deg v`,
   implying `n ≤ 2 m`). See `corrections/paper.md`, "Corollary C.1, isolated vertices".
2. In `small-delta.tex:60-62, 109-123`, Case 1 of multigraph Lemma C.4 charges `O(λ₀ (Δ + n))`,
   which exceeds `O(m log Δ)` when `Δ ≫ n`. The theorem `lemma_C_4_multi_model` restricts Case 1 to
   `Δ ≤ n`, and `multiBypassStage3` bypasses Stage 2 when `Δ ≥ n` to color Lemma A.10's `≤ ⌈m / Δ⌉`
   uncolored edges directly in `O(m)` time. See `corrections/paper.md`, "Lemma C.4, Case 1 in
   multigraphs".
-/

@[expose] public section

open Real Finset
open scoped BigOperators

namespace Vizing

/-- Output of Stage 3 (Lemma C.4 or the multigraph `Δ ≥ n` bypass). -/
structure Stage3Result (E : Type*) where
  coloring : E → Option ℕ
  usedCase2 : Bool
  succeeded : Bool
  attemptCounts : List ℕ
  totalSteps : ℕ

/-- Explicit parametric Case 1 time constant for Lemma C.4 on simple graphs (`C_viz * (4 * c + 2) + 1`),
for arbitrary Proposition C.3 exponent `c` and per-edge Vizing constant `C_viz` (`C_viz = 6` for
`vizingColorRemaining`, giving `24 * c + 13`). -/
def lemmaC4Case1SimpleConstGen (c C_viz : ℕ) : ℕ := C_viz * (4 * c + 2) + 1

/-- Explicit parametric Case 1 time constant for multigraph Lemma C.4 when `Δ ≤ n`
(`C_viz * (8 * c + 4) + 1`), for arbitrary exponent `c` and per-edge multigraph Vizing constant
`C_viz` (`C_viz = 12` for `multiVizingColorRemaining`, giving `96 * c + 49`). -/
def lemmaC4Case1MultiConstGen (c C_viz : ℕ) : ℕ := C_viz * (8 * c + 4) + 1

/-- Explicit deterministic time constant for Lemma C.4, Case 1 on simple graphs at `c = 16`,
`C_viz = 6` (`397`). -/
def lemmaC4Case1SimpleConst : ℕ := lemmaC4Case1SimpleConstGen smallDeltaExpC 6

/-- Explicit deterministic time constant for multigraph Lemma C.4, Case 1 when `Δ ≤ n` at `c = 16`,
`C_viz = 12` (`1585`). -/
def lemmaC4Case1MultiConst : ℕ := lemmaC4Case1MultiConstGen smallDeltaExpC 12

/-! ### Parametric Case 1 and bypass step-count bounds (for both models and WordRAM programs) -/

/-- **Parametric Lemma C.4, Case 1 step bound for simple graphs (arbitrary `c : ℕ` and per-edge
Vizing constant `C_viz : ℕ`):** if `lam ≤ smallDeltaLam0 c n m Δ` and deterministic Vizing
extension costs at most `lam * (C_viz * n)` steps, then
`steps + 1 ≤ (C_viz * (4 * c + 2) + 1) * (m * (Nat.log 2 Δ + 1) + 1)`. -/
theorem lemma_C_4_case1_simple_steps_le {c C_viz n m Δ lam steps : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c))
    (hlam : lam ≤ smallDeltaLam0 c n m Δ) (hsteps : steps ≤ lam * (C_viz * n)) :
    steps + 1 ≤ (C_viz * (4 * c + 2) + 1) * (m * (Nat.log 2 Δ + 1) + 1) := by
  have hm1 : 1 ≤ m := by omega
  have hlam0_le := smallDeltaLam0_case1_le hn hm1 hcase1
  have hlamR : (lam : ℝ) ≤ 1 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) + 1 := by
    have : (lam : ℝ) ≤ (smallDeltaLam0 c n m Δ : ℝ) := by exact_mod_cast hlam
    linarith
  have hcase1_arith := lemma_C_4_case1_simple_nat_log (C_lam := 1) hn hnm zero_le_one hcase1 hlamR
  have hpR : ((steps + 1 : ℕ) : ℝ) ≤
      (((C_viz * (4 * c + 2) + 1) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) := by
    have h1 : (steps : ℝ) ≤ (C_viz : ℝ) * ((lam : ℝ) * (n : ℝ)) := by
      have : (steps : ℝ) ≤ (lam : ℝ) * ((C_viz : ℝ) * (n : ℝ)) := by exact_mod_cast hsteps
      linarith
    have h2 : (C_viz : ℝ) * ((lam : ℝ) * (n : ℝ)) ≤
        (C_viz : ℝ) * ((4 * 1 * (c : ℝ) + 2) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hcase1_arith (Nat.cast_nonneg _)
    have hmlog_nn : 0 ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by positivity
    have hcv_nn : (0 : ℝ) ≤ (C_viz : ℝ) * (4 * (c : ℝ) + 2) := by positivity
    push_cast at h2 ⊢
    nlinarith
  exact_mod_cast hpR

/-- **Parametric Lemma C.4, Case 1 step bound for multigraphs with `Δ ≤ n` (arbitrary `c : ℕ` and
per-edge Vizing constant `C_viz : ℕ`):** if `lam ≤ smallDeltaLam0 c n m Δ` and deterministic
multigraph Vizing extension costs at most `lam * (C_viz * (Δ + n))` steps, then
`steps + 1 ≤ (C_viz * (8 * c + 4) + 1) * (m * (Nat.log 2 Δ + 1) + 1)`. -/
theorem lemma_C_4_case1_multigraph_steps_le {c C_viz n m Δ lam steps : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔn : Δ ≤ n)
    (hcase1 : (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c))
    (hlam : lam ≤ smallDeltaLam0 c n m Δ) (hsteps : steps ≤ lam * (C_viz * (Δ + n))) :
    steps + 1 ≤ (C_viz * (8 * c + 4) + 1) * (m * (Nat.log 2 Δ + 1) + 1) := by
  have hm1 : 1 ≤ m := by omega
  have hlam0_le := smallDeltaLam0_case1_le hn hm1 hcase1
  have hlamR : (lam : ℝ) ≤ 1 * ((m : ℝ) * Real.log (n : ℝ) / (n : ℝ)) + 1 := by
    have : (lam : ℝ) ≤ (smallDeltaLam0 c n m Δ : ℝ) := by exact_mod_cast hlam
    linarith
  have hcase1_arith := lemma_C_4_case1_multigraph_le_n_nat_log (C_lam := 1)
    hn hnm zero_le_one hΔn hcase1 hlamR
  have hpR : ((steps + 1 : ℕ) : ℝ) ≤
      (((C_viz * (8 * c + 4) + 1) * (m * (Nat.log 2 Δ + 1) + 1) : ℕ) : ℝ) := by
    have h1 : (steps : ℝ) ≤ (C_viz : ℝ) * ((lam : ℝ) * ((Δ : ℝ) + (n : ℝ))) := by
      have : (steps : ℝ) ≤ (lam : ℝ) * ((C_viz : ℝ) * ((Δ : ℝ) + (n : ℝ))) := by exact_mod_cast hsteps
      linarith
    have h2 : (C_viz : ℝ) * ((lam : ℝ) * ((Δ : ℝ) + (n : ℝ))) ≤
        (C_viz : ℝ) * ((8 * 1 * (c : ℝ) + 4) * ((m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hcase1_arith (Nat.cast_nonneg _)
    have hmlog_nn : 0 ≤ (m : ℝ) * ((Nat.log 2 Δ : ℝ) + 1) := by positivity
    have hcv_nn : (0 : ℝ) ≤ (C_viz : ℝ) * (8 * (c : ℝ) + 4) := by positivity
    push_cast at h2 ⊢
    nlinarith
  exact_mod_cast hpR

/-- **Parametric multigraph `Δ ≥ n` bypass step bound (arbitrary per-edge Vizing constant `C_viz : ℕ`):**
if `1 ≤ Δ ≤ m`, `n ≤ Δ`, `lam ≤ ceilDiv m Δ`, and `steps ≤ lam * (C_viz * (Δ + n))`, then
`steps + 1 ≤ 4 * C_viz * m + 1`. -/
theorem lemma_C_4_bypass_multigraph_steps_le {C_viz n m Δ lam steps : ℕ}
    (hΔ : 1 ≤ Δ) (hnΔ : n ≤ Δ) (hΔm : Δ ≤ m)
    (hlam : lam ≤ ceilDiv m Δ) (hsteps : steps ≤ lam * (C_viz * (Δ + n))) :
    steps + 1 ≤ 4 * C_viz * m + 1 := by
  have hΔlam : Δ * lam ≤ 2 * m := by
    have h1 : Δ * ceilDiv m Δ < m + Δ := mul_ceilDiv_lt_add hΔ
    have h2 : Δ * lam ≤ Δ * ceilDiv m Δ := Nat.mul_le_mul_left Δ hlam
    omega
  have h1 : lam * (C_viz * (Δ + n)) ≤ lam * (C_viz * (2 * Δ)) :=
    Nat.mul_le_mul_left lam (Nat.mul_le_mul_left C_viz (by omega))
  have h2 : lam * (C_viz * (2 * Δ)) = 2 * C_viz * (Δ * lam) := by ring
  have h3 : 2 * C_viz * (Δ * lam) ≤ 2 * C_viz * (2 * m) := Nat.mul_le_mul_left _ hΔlam
  have h4 : 2 * C_viz * (2 * m) = 4 * C_viz * m := by ring
  omega

section LemmaC4Models

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Parametric Lean model of Lemma C.4 (Stage 3 of Corollary C.1, part 1; `small-delta.tex:56-101`)**
for an arbitrary exponent `c : ℕ` in the threshold `λ₀ = max(m / Δ^{2c}, m log n / n)`.

Note: `c` is the `poly(Δ)`-exponent of Proposition C.3 (`small-delta.tex:56`), which is `16` for
the concrete `msvaColorAll` model (`msvaCutoffSteps`); accordingly this model matches the paper's
Stage 3 specification for `c ≥ 16` only. -/
noncomputable def smallDeltaStage3Gen (c : ℕ) (G : EdgeGraph V E) (χ : E → Option ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) : Stage3Result E :=
  if (G.uncolored χ).card = 0 then
    ⟨χ, false, true, [], 1⟩
  else if Fintype.card V < 2 ∨ G.maxDeg < 2 ∨
      (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ≤
        (G.maxDeg : ℝ) ^ (2 * c) then
    let p := vizingColorRemaining G (G.uncolored χ).toList χ
    ⟨p.1, false, true, [], p.2 + 1⟩
  else
    let r := msvaColorAll G (G.maxDeg + 1) G.maxDeg attempts χ
    ⟨r.coloring, true, r.succeeded, r.attemptCounts, r.totalSteps + 1⟩

/-- **Lean model of Lemma C.4 (Stage 3 of Corollary C.1, part 1; `small-delta.tex:56-101`)**
specialized at `c = 16` (`smallDeltaExpC`). -/
noncomputable def smallDeltaStage3 (G : EdgeGraph V E) (χ : E → Option ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) : Stage3Result E :=
  smallDeltaStage3Gen smallDeltaExpC G χ attempts

/-- **Parametric Lemma C.4 (`smallDeltaStage3Gen c`) — Model specification (simple graphs, arbitrary `c : ℕ`).**

Departure from the paper: `small-delta.tex:9-16, 83` assumes `m ≥ n` in Lemma C.4 without excluding
isolated vertices in Corollary C.1. This theorem assumes no isolated vertices (`∀ v, 0 < G.deg v`,
hence `n ≤ 2 m`), which suffices for both Case 1 and Case 2. See `corrections/paper.md`,
"Corollary C.1, isolated vertices". -/
theorem lemma_C_4_model_gen (c : ℕ) {G : EdgeGraph V E} (hsimp : G.IsSimple)
    (hno : ∀ v : V, 0 < G.deg v) {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    (hlam : (G.uncolored χ).card ≤ smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam := (G.uncolored χ).card
    let res := smallDeltaStage3Gen c G χ attempts
    G.IsPartialColoring (Δ + 1) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + 1) res.coloring) ∧
    (lam = 0 → res.usedCase2 = false ∧ res.succeeded = true ∧ res.totalSteps = 1) ∧
    (2 ≤ n → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) →
      res.usedCase2 = false ∧ res.succeeded = true ∧
      res.totalSteps ≤ lemmaC4Case1SimpleConstGen c 6 * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (2 ≤ n → 2 ≤ Δ → (Δ : ℝ) ^ (2 * c) < (n : ℝ) / Real.log (n : ℝ) → 1 ≤ lam →
      res.usedCase2 = true ∧
      res.attemptCounts.length = lam ∧
      (res.succeeded = true →
        res.totalSteps = (∑ j : Fin lam,
          res.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam - j.val)) + 1)) := by
  intro n m Δ lam res
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  dsimp only [res, smallDeltaStage3Gen]
  split_ifs with h0 hcase1
  · have hfull : G.IsFullColoring (Δ + 1) χ :=
      (G.isFullColoring_iff_uncolored_empty).mpr ⟨hχ, Finset.card_eq_zero.mp h0⟩
    refine ⟨hχ, fun _ => hfull, fun _ => ⟨rfl, rfl, rfl⟩, ?_, fun _ _ _ h1 => by omega⟩
    intro _ _
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    unfold lemmaC4Case1SimpleConstGen
    have : 1 ≤ m * (Nat.log 2 Δ + 1) + 1 := by omega
    have : 1 ≤ 6 * (4 * c + 2) + 1 := by omega
    nlinarith
  · have hmem : ∀ e ∈ (G.uncolored χ).toList, e ∈ G.edges := fun e he =>
      (EdgeGraph.mem_uncolored.mp (Finset.mem_toList.mp he)).1
    have hp := vizingColorRemaining_spec_vert hsimp (G.uncolored χ).toList χ hmem hχ
    have hfull : G.IsFullColoring (Δ + 1) (vizingColorRemaining G (G.uncolored χ).toList χ).1 := by
      refine ⟨hp.1, fun e he => ?_⟩
      by_cases hnone : χ e = none
      · exact hp.2.2.1 e (Finset.mem_toList.mpr (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩))
      · exact hp.2.1 e he hnone
    refine ⟨hp.1, fun _ => hfull, fun hz => absurd hz h0, ?_, ?_⟩
    · intro hn2 hle
      refine ⟨rfl, rfl, ?_⟩
      dsimp only
      have hlen_eq : (G.uncolored χ).toList.length = lam := Finset.length_toList _
      have hp_steps : (vizingColorRemaining G (G.uncolored χ).toList χ).2 ≤ lam * (6 * n) := by
        have h1 : (vizingColorRemaining G (G.uncolored χ).toList χ).2 ≤ lam * (5 * n + 2) := by
          simpa [hlen_eq, n] using hp.2.2.2.2
        have h2 : 5 * n + 2 ≤ 6 * n := by omega
        exact le_trans h1 (Nat.mul_le_mul_left lam h2)
      have hbd := lemma_C_4_case1_simple_steps_le (C_viz := 6) hn2 hnm hle hlam hp_steps
      exact hbd
    · intro hn2 hΔ2 hlt _
      rcases hcase1 with hlt_n | hlt_Δ | hle
      · omega
      · omega
      · linarith
  · have hmsva := msvaColorAll_spec (Δ := Δ) attempts hχ
    refine ⟨hmsva.1, fun hs => (hmsva.2.2 hs).1, fun hz => absurd hz h0, ?_, ?_⟩
    · intro _ hle
      exact absurd (Or.inr (Or.inr hle)) hcase1
    · intro _ _ _ _
      refine ⟨rfl, hmsva.2.1, fun hs => ?_⟩
      dsimp only
      rw [(hmsva.2.2 hs).2.1]

/-- **Lemma C.4 (`smallDeltaStage3`, `small-delta.tex:56-101`) — Model specification (simple graphs, `c = 16`).**

Departure from the paper: `small-delta.tex:9-16, 83` assumes `m ≥ n` in Lemma C.4 without excluding
isolated vertices in Corollary C.1. This theorem assumes no isolated vertices (`∀ v, 0 < G.deg v`,
hence `n ≤ 2 m`), which suffices for both Case 1 and Case 2. See `corrections/paper.md`,
"Corollary C.1, isolated vertices". -/
theorem lemma_C_4_model {G : EdgeGraph V E} (hsimp : G.IsSimple)
    (hno : ∀ v : V, 0 < G.deg v) {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    (hlam : (G.uncolored χ).card ≤ smallDeltaLam0 smallDeltaExpC (Fintype.card V) G.edges.card G.maxDeg)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let lam := (G.uncolored χ).card
    let res := smallDeltaStage3 G χ attempts
    G.IsPartialColoring (Δ + 1) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + 1) res.coloring) ∧
    (lam = 0 → res.usedCase2 = false ∧ res.succeeded = true ∧ res.totalSteps = 1) ∧
    (2 ≤ n → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) →
      res.usedCase2 = false ∧ res.succeeded = true ∧
      res.totalSteps ≤ lemmaC4Case1SimpleConst * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (2 ≤ n → 2 ≤ Δ → (Δ : ℝ) ^ (2 * smallDeltaExpC) < (n : ℝ) / Real.log (n : ℝ) → 1 ≤ lam →
      res.usedCase2 = true ∧
      res.attemptCounts.length = lam ∧
      (res.succeeded = true →
        res.totalSteps = (∑ j : Fin lam,
          res.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam - j.val)) + 1)) :=
  lemma_C_4_model_gen smallDeltaExpC hsimp hno hχ hlam attempts

/-- **Parametric Lean model of multigraph Lemma C.4 (Stage 3 of Corollary C.1, part 2 when `Δ ≤ n`;
`small-delta.tex:109-123`)** for an arbitrary exponent `c : ℕ`.

Note: `c` is the `poly(Δ)`-exponent of Proposition C.3 / C.5 (`small-delta.tex:56`), which is `16`
for the concrete `msvaColorAll` model (`msvaCutoffSteps`); accordingly this model matches the
paper's Stage 3 specification for `c ≥ 16` only. -/
noncomputable def multiSmallDeltaStage3Gen (c : ℕ) (G : EdgeGraph V E) (χ : E → Option ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) : Stage3Result E :=
  if (G.uncolored χ).card = 0 then
    ⟨χ, false, true, [], 1⟩
  else if Fintype.card V < 2 ∨ G.maxDeg < 2 ∨
      (Fintype.card V : ℝ) / Real.log (Fintype.card V : ℝ) ≤
        (G.maxDeg : ℝ) ^ (2 * c) then
    let p := multiVizingColorRemaining G (G.uncolored χ).toList χ
    ⟨p.1, false, true, [], p.2 + 1⟩
  else
    let r := msvaColorAll G (G.maxDeg + G.maxMult) G.maxDeg attempts χ
    ⟨r.coloring, true, r.succeeded, r.attemptCounts, r.totalSteps + 1⟩

/-- **Lean model of multigraph Lemma C.4** specialized at `c = 16` (`smallDeltaExpC`). -/
noncomputable def multiSmallDeltaStage3 (G : EdgeGraph V E) (χ : E → Option ℕ)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) : Stage3Result E :=
  multiSmallDeltaStage3Gen smallDeltaExpC G χ attempts

/-- **Parametric multigraph Lemma C.4 (`multiSmallDeltaStage3Gen c`) — Model specification (when `Δ ≤ n`).**

Departure from the paper:
1. Assumes no isolated vertices (`∀ v, 0 < G.deg v`, hence `n ≤ 2 m`) rather than `m ≥ n`
   (`small-delta.tex:9-16, 83`). See `corrections/paper.md`, "Corollary C.1, isolated vertices".
2. Restricts Case 1 to `Δ ≤ n`, because `small-delta.tex:60-62, 109-123` charges `O(λ₀ (Δ + n))` on
   multigraphs, which exceeds `O(m log Δ)` when `Δ ≫ n`. The `Δ ≥ n` regime is handled by
   `multiBypassStage3`. See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem lemma_C_4_multi_model_gen (c : ℕ) {G : EdgeGraph V E}
    (hno : ∀ v : V, 0 < G.deg v) {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    (hlam : (G.uncolored χ).card ≤ smallDeltaLam0 c (Fintype.card V) G.edges.card G.maxDeg)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam := (G.uncolored χ).card
    let res := multiSmallDeltaStage3Gen c G χ attempts
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + μ) res.coloring) ∧
    (lam = 0 → res.usedCase2 = false ∧ res.succeeded = true ∧ res.totalSteps = 1) ∧
    (2 ≤ n → Δ ≤ n → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * c) →
      res.usedCase2 = false ∧ res.succeeded = true ∧
      res.totalSteps ≤ lemmaC4Case1MultiConstGen c 12 * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (2 ≤ n → 2 ≤ Δ → (Δ : ℝ) ^ (2 * c) < (n : ℝ) / Real.log (n : ℝ) → 1 ≤ lam →
      res.usedCase2 = true ∧
      res.attemptCounts.length = lam ∧
      (res.succeeded = true →
        res.totalSteps = (∑ j : Fin lam,
          res.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam - j.val)) + 1)) := by
  intro n m Δ μ lam res
  have hnm : n ≤ 2 * m := card_le_two_mul_card_edges_of_no_isolated hno
  dsimp only [res, multiSmallDeltaStage3Gen]
  split_ifs with h0 hcase1
  · have hfull : G.IsFullColoring (Δ + μ) χ :=
      (G.isFullColoring_iff_uncolored_empty).mpr ⟨hχ, Finset.card_eq_zero.mp h0⟩
    refine ⟨hχ, fun _ => hfull, fun _ => ⟨rfl, rfl, rfl⟩, ?_, fun _ _ _ h1 => by omega⟩
    intro _ _ _
    refine ⟨rfl, rfl, ?_⟩
    dsimp only
    unfold lemmaC4Case1MultiConstGen
    have : 1 ≤ m * (Nat.log 2 Δ + 1) + 1 := by omega
    have : 1 ≤ 12 * (8 * c + 4) + 1 := by omega
    nlinarith
  · have hmem : ∀ e ∈ (G.uncolored χ).toList, e ∈ G.edges := fun e he =>
      (EdgeGraph.mem_uncolored.mp (Finset.mem_toList.mp he)).1
    have hp := multiVizingColorRemaining_spec (G.uncolored χ).toList χ hmem hχ
    have hfull : G.IsFullColoring (Δ + μ) (multiVizingColorRemaining G (G.uncolored χ).toList χ).1 := by
      refine ⟨hp.1, fun e he => ?_⟩
      by_cases hnone : χ e = none
      · exact hp.2.2.1 e (Finset.mem_toList.mpr (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩))
      · exact hp.2.1 e he hnone
    refine ⟨hp.1, fun _ => hfull, fun hz => absurd hz h0, ?_, ?_⟩
    · intro hn2 hΔn hle
      refine ⟨rfl, rfl, ?_⟩
      dsimp only
      have hlen_eq : (G.uncolored χ).toList.length = lam := Finset.length_toList _
      have hp_steps : (multiVizingColorRemaining G (G.uncolored χ).toList χ).2 ≤
          lam * (12 * (Δ + n)) := by
        have h1 : (multiVizingColorRemaining G (G.uncolored χ).toList χ).2 ≤
            lam * (11 * Δ + n + 2) := by
          simpa [hlen_eq, n, Δ] using hp.2.2.2.1
        have h2 : 11 * Δ + n + 2 ≤ 12 * (Δ + n) := by omega
        exact le_trans h1 (Nat.mul_le_mul_left lam h2)
      have hbd := lemma_C_4_case1_multigraph_steps_le (C_viz := 12) hn2 hnm hΔn hle hlam hp_steps
      exact hbd
    · intro hn2 hΔ2 hlt _
      rcases hcase1 with hlt_n | hlt_Δ | hle
      · omega
      · omega
      · linarith
  · have hmsva := msvaColorAll_spec (Δ := Δ) attempts hχ
    refine ⟨hmsva.1, fun hs => (hmsva.2.2 hs).1, fun hz => absurd hz h0, ?_, ?_⟩
    · intro _ _ hle
      exact absurd (Or.inr (Or.inr hle)) hcase1
    · intro _ _ _ _
      refine ⟨rfl, hmsva.2.1, fun hs => ?_⟩
      dsimp only
      rw [(hmsva.2.2 hs).2.1]

/-- **Multigraph Lemma C.4 (`multiSmallDeltaStage3`) — Model specification (when `Δ ≤ n`, `c = 16`).**

Departure from the paper:
1. Assumes no isolated vertices (`∀ v, 0 < G.deg v`, hence `n ≤ 2 m`) rather than `m ≥ n`
   (`small-delta.tex:9-16, 83`). See `corrections/paper.md`, "Corollary C.1, isolated vertices".
2. Restricts Case 1 to `Δ ≤ n`, because `small-delta.tex:60-62, 109-123` charges `O(λ₀ (Δ + n))` on
   multigraphs, which exceeds `O(m log Δ)` when `Δ ≫ n`. The `Δ ≥ n` regime is handled by
   `multiBypassStage3`. See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem lemma_C_4_multi_model {G : EdgeGraph V E}
    (hno : ∀ v : V, 0 < G.deg v) {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    (hlam : (G.uncolored χ).card ≤ smallDeltaLam0 smallDeltaExpC (Fintype.card V) G.edges.card G.maxDeg)
    (attempts : ℕ → ℕ → MSVA.MSVASample V E) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam := (G.uncolored χ).card
    let res := multiSmallDeltaStage3 G χ attempts
    G.IsPartialColoring (Δ + μ) res.coloring ∧
    (res.succeeded = true → G.IsFullColoring (Δ + μ) res.coloring) ∧
    (lam = 0 → res.usedCase2 = false ∧ res.succeeded = true ∧ res.totalSteps = 1) ∧
    (2 ≤ n → Δ ≤ n → (n : ℝ) / Real.log (n : ℝ) ≤ (Δ : ℝ) ^ (2 * smallDeltaExpC) →
      res.usedCase2 = false ∧ res.succeeded = true ∧
      res.totalSteps ≤ lemmaC4Case1MultiConst * (m * (Nat.log 2 Δ + 1) + 1)) ∧
    (2 ≤ n → 2 ≤ Δ → (Δ : ℝ) ^ (2 * smallDeltaExpC) < (n : ℝ) / Real.log (n : ℝ) → 1 ≤ lam →
      res.usedCase2 = true ∧
      res.attemptCounts.length = lam ∧
      (res.succeeded = true →
        res.totalSteps = (∑ j : Fin lam,
          res.attemptCounts.getD j.val 0 * msvaCutoffSteps Δ n (lam - j.val)) + 1)) :=
  lemma_C_4_multi_model_gen smallDeltaExpC hno hχ hlam attempts

/-- **Multigraph `Δ ≥ n` bypass (Corollary C.1, part 2):**
when `Fintype.card V ≤ G.maxDeg`, bypass Stage 2 and color all `≤ ⌈m / Δ⌉` uncolored edges left by
Lemma A.10 directly via `multiVizingColorRemaining` in `O((m / Δ) (Δ + n)) = O(m)` deterministic
steps.

Departure from the paper: In `small-delta.tex:60-62, 109-123`, Lemma C.4 Case 1 charges
`O(λ₀ (Δ + n))`, which exceeds `O(m log Δ)` when `Δ ≫ n`. Bypassing Stage 2 when `Δ ≥ n` repairs
this. See `corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
noncomputable def multiBypassStage3 (G : EdgeGraph V E) (χ : E → Option ℕ) : Stage3Result E :=
  if (G.uncolored χ).card = 0 then
    ⟨χ, false, true, [], 1⟩
  else
    let p := multiVizingColorRemaining G (G.uncolored χ).toList χ
    ⟨p.1, false, true, [], p.2 + 1⟩

/-- **Specification of `multiBypassStage3` (`Δ ≥ n` multigraph bypass):**
returns a full `(Δ + μ)`-edge coloring deterministically (`succeeded = true`, `usedCase2 = false`),
and when `2 ≤ Δ`, `n ≤ Δ`, and `lam ≤ ⌈m / Δ⌉`, runs in at most `26 * m + 1` steps.

Departure from the paper: In `small-delta.tex:60-62, 109-123`, Lemma C.4 Case 1 charges
`O(λ₀ (Δ + n))` on multigraphs, which exceeds `O(m log Δ)` when `Δ ≫ n`. Bypassing Stage 2 when
`Δ ≥ n` colors Lemma A.10's `≤ ⌈m / Δ⌉` uncolored edges directly in `O(m)` time. See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
theorem multiBypassStage3_spec {G : EdgeGraph V E} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ) :
    let n := Fintype.card V
    let m := G.edges.card
    let Δ := G.maxDeg
    let μ := G.maxMult
    let res := multiBypassStage3 G χ
    G.IsFullColoring (Δ + μ) res.coloring ∧
    res.usedCase2 = false ∧
    res.succeeded = true ∧
    ((G.uncolored χ).card = 0 → res.totalSteps = 1) ∧
    (2 ≤ Δ → n ≤ Δ → (G.uncolored χ).card ≤ ceilDiv m Δ → res.totalSteps ≤ 26 * m + 1) := by
  intro n m Δ μ res
  dsimp only [res, multiBypassStage3]
  split_ifs with h0
  · have hfull : G.IsFullColoring (Δ + μ) χ :=
      (G.isFullColoring_iff_uncolored_empty).mpr ⟨hχ, Finset.card_eq_zero.mp h0⟩
    refine ⟨hfull, rfl, rfl, fun _ => rfl, fun _ _ _ => ?_⟩
    dsimp only; omega
  · have hmem : ∀ e ∈ (G.uncolored χ).toList, e ∈ G.edges := fun e he =>
      (EdgeGraph.mem_uncolored.mp (Finset.mem_toList.mp he)).1
    have hp := multiVizingColorRemaining_spec (G.uncolored χ).toList χ hmem hχ
    have hfull : G.IsFullColoring (Δ + μ) (multiVizingColorRemaining G (G.uncolored χ).toList χ).1 := by
      refine ⟨hp.1, fun e he => ?_⟩
      by_cases hnone : χ e = none
      · exact hp.2.2.1 e (Finset.mem_toList.mpr (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩))
      · exact hp.2.1 e he hnone
    refine ⟨hfull, rfl, rfl, fun hz => absurd hz h0, fun hΔ2 hnΔ hlam => ?_⟩
    dsimp only
    have hΔm : Δ ≤ m := G.maxDeg_le_card_edges
    have hlen_eq : (G.uncolored χ).toList.length = (G.uncolored χ).card := Finset.length_toList _
    have hp_steps : (multiVizingColorRemaining G (G.uncolored χ).toList χ).2 ≤
        (G.uncolored χ).card * (13 * Δ) := by
      have h1 : (multiVizingColorRemaining G (G.uncolored χ).toList χ).2 ≤
          (G.uncolored χ).card * (11 * Δ + n + 2) := by
        simpa [hlen_eq, n, Δ] using hp.2.2.2.1
      have h2 : 11 * Δ + n + 2 ≤ 13 * Δ := by omega
      exact le_trans h1 (Nat.mul_le_mul_left _ h2)
    have hΔlam : Δ * (G.uncolored χ).card ≤ 2 * m := by
      have h1 : Δ * ceilDiv m Δ < m + Δ := mul_ceilDiv_lt_add (by omega)
      have h2 : Δ * (G.uncolored χ).card ≤ Δ * ceilDiv m Δ := Nat.mul_le_mul_left Δ hlam
      omega
    have h26 : (G.uncolored χ).card * (13 * Δ) ≤ 26 * m := by
      have heq : (G.uncolored χ).card * (13 * Δ) = 13 * (Δ * (G.uncolored χ).card) := by ring
      omega
    omega

end LemmaC4Models

end Vizing
