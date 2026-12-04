module

public import Vizing.Final.ExtendTo
public import Vizing.SmallDelta.ExpectSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model and arithmetic of `Wrap-Up` (Lemma 10.5, Section 10)

This file formalizes the wrap-up algorithm `Wrap-Up(G, χ)` of Lemma 10.5 (`logn.tex:153-167`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `wrapUpThreshold`: `λ₀(n) := ⌈100 ln (max n 2)⌉`, proved to satisfy `70 ≤ λ₀(n)` and
  `λ₀(n) ≤ 141 · Nat.log 2 (max n 2)`.
* `vizingColorRemaining` and `vizingColorRemaining_spec`: Phase 2 loop coloring each remaining
  uncolored edge via `vizingExtendEdge` (Algorithm 2 + Algorithm 3, Lemma 4.2 from
  `Vizing/Coloring/VizingChain.lean` plugged in directly) in `≤ 5 m + 2` steps per edge.
* `WrapUpResult`, `wrapUp`, and `lemma_10_5_model`: line-by-line model of `Wrap-Up(G, χ)`
  (Phase 1 `Extend-To` down to `λ₀` when `λ > λ₀`, followed by Phase 2 Vizing chains), proving
  full `(G.maxDeg + 1)`-edge coloring correctness and deterministic Phase 2 bound
  `≤ 987 · (m · Nat.log 2 (max n 2) + 1)`. (When `λ ≤ λ₀`, `Extend-To`'s `while` loop executes `0`
  iterations; guarding Phase 1 with `λ > λ₀` makes the skip explicit.)
* `lemma_10_5_whp_arith`: explicit-constant real-number arithmetic turning Lemma 10.2's tail
  bound at `δ = 2 (d + 2)` (giving failure probability `n^{-d}` for every `d`, rather than the
  single fixed exponent from `2000 · T₀` at `logn.tex:162`) and Phase 2's deterministic bound
  into failure probability at most `((max n 2) ^ (d + 2))⁻¹` within
  `K_wrap(d) · (m · Nat.log 2 (max n 2) + 1)` steps.

Departure from the paper: `logn.tex:165` bounds Phase 2 by `O(n)` per edge (`O(n log n)` total),
which exceeds `O(m log n)` when `m ≪ n`. Plugging in `lemma_4_2` (`O(Δ + |P|)`) with `Δ ≤ m` and
`|P| ≤ m` gives `≤ 5 m + 2` per edge (`O(m log n)` total). See `corrections/paper.md`,
"Lemma 10.5, the last edges".
-/

@[expose] public section

open Real Finset
open scoped BigOperators

namespace Vizing

/-! ### Wrap-Up threshold `λ₀(n) = ⌈100 ln (max n 2)⌉` -/

/-- Wrap-up threshold `λ₀(n) := ⌈100 · ln (max n 2)⌉` (`logn.tex:158`). -/
noncomputable def wrapUpThreshold (n : ℕ) : ℕ :=
  Nat.ceil (100 * Real.log ((max n 2 : ℕ) : ℝ))

theorem wrapUpThreshold_ge_real (n : ℕ) :
    100 * Real.log ((max n 2 : ℕ) : ℝ) ≤ (wrapUpThreshold n : ℝ) :=
  Nat.le_ceil _

theorem wrapUpThreshold_ge_70 (n : ℕ) : 70 ≤ wrapUpThreshold n := by
  have h2 : (2 : ℝ) ≤ ((max n 2 : ℕ) : ℝ) := by exact_mod_cast le_max_right n 2
  have hlog2 : Real.log 2 ≤ Real.log ((max n 2 : ℕ) : ℝ) := Real.log_le_log (by norm_num) h2
  have hgt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hceil := wrapUpThreshold_ge_real n
  have h69 : (69 : ℝ) < (wrapUpThreshold n : ℝ) := by linarith
  have h69N : 69 < wrapUpThreshold n := by exact_mod_cast h69
  omega

theorem wrapUpThreshold_pos (n : ℕ) : 1 ≤ wrapUpThreshold n :=
  le_trans (by omega) (wrapUpThreshold_ge_70 n)

theorem wrapUpThreshold_le_nat_log (n : ℕ) :
    wrapUpThreshold n ≤ 141 * Nat.log 2 (max n 2) := by
  have hm2 : 2 ≤ max n 2 := le_max_right n 2
  have hlog_pos : 1 ≤ Nat.log 2 (max n 2) := by
    have : 2 ^ 1 ≤ max n 2 := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hlog_le : Real.log ((max n 2 : ℕ) : ℝ) ≤
      Real.log 2 * ((Nat.log 2 (max n 2) : ℝ) + 1) :=
    real_log_le_log_two_mul_nat_log_succ (by omega)
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hnn : 0 ≤ 100 * Real.log ((max n 2 : ℕ) : ℝ) :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ max n 2)))
  have hceil_lt : (wrapUpThreshold n : ℝ) < 100 * Real.log ((max n 2 : ℕ) : ℝ) + 1 :=
    Nat.ceil_lt_add_one hnn
  have hnat_ge1 : (1 : ℝ) ≤ (Nat.log 2 (max n 2) : ℝ) := by exact_mod_cast hlog_pos
  have hbound : (wrapUpThreshold n : ℝ) ≤ (141 * (Nat.log 2 (max n 2) : ℝ)) := by nlinarith
  exact_mod_cast hbound

/-! ### Phase 2: coloring remaining edges via Lemma 4.2 (`vizingExtendEdge`) -/

section Phase2

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- Phase 2 loop of `Wrap-Up`: extend `χ` to each edge in `es` using `vizingExtendEdge`
(Algorithm 2 `vizingFan` + Algorithm 3 `vizing`, Lemma 4.2). -/
noncomputable def vizingColorRemaining (G : EdgeGraph V E) :
    List E → (E → Option ℕ) → (E → Option ℕ) × ℕ
  | [], χ => (χ, 0)
  | e :: es, χ =>
    let step := vizingExtendEdge G χ e
    let rest := vizingColorRemaining G es step.1
    (rest.1, step.2 + rest.2)

/-- Specification of `vizingColorRemaining`: extends `χ` to every edge in `es` (preserving all
already-colored edges) in at most `es.length * (5 * m + 2)` steps. -/
theorem vizingColorRemaining_spec {G : EdgeGraph V E} (hsimp : G.IsSimple) :
    ∀ (es : List E) (χ : E → Option ℕ),
      (∀ e ∈ es, e ∈ G.edges) →
      G.IsPartialColoring (G.maxDeg + 1) χ →
      let res := vizingColorRemaining G es χ
      G.IsPartialColoring (G.maxDeg + 1) res.1 ∧
      (∀ e ∈ G.edges, χ e ≠ none → res.1 e ≠ none) ∧
      (∀ e ∈ es, res.1 e ≠ none) ∧
      res.2 ≤ es.length * (5 * G.edges.card + 2) := by
  intro es
  induction es with
  | nil =>
    intro χ _ hχ
    exact ⟨hχ, fun _ _ h => h, fun _ h => by simp at h, by simp [vizingColorRemaining]⟩
  | cons e es ih =>
    intro χ hmem hχ
    have he_mem : e ∈ G.edges := hmem e (List.mem_cons_self ..)
    have hes_mem : ∀ e' ∈ es, e' ∈ G.edges := fun e' he' => hmem e' (List.mem_cons_of_mem _ he')
    set step := vizingExtendEdge G χ e
    have hstep : G.IsPartialColoring (G.maxDeg + 1) step.1 ∧
        (∀ e' ∈ G.edges, χ e' ≠ none → step.1 e' ≠ none) ∧
        step.1 e ≠ none ∧
        step.2 ≤ 5 * G.edges.card + 2 := by
      by_cases hnone : χ e = none
      · have he_unc : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he_mem, hnone⟩
        have hv := vizingExtendEdge_spec hsimp hχ he_unc
        exact ⟨hv.1.1, hv.1.2.2, hv.1.2.1 e (Finset.mem_singleton_self e), hv.2.2.2⟩
      · have hnot : ¬ (e ∈ G.edges ∧ χ e = none) := fun h => hnone h.2
        have hstep_eq : step = (χ, 1) := by
          unfold step vizingExtendEdge
          exact dite_eq_right_of_eq_false (eq_false hnot)
        rw [hstep_eq]
        exact ⟨hχ, fun _ _ h => h, hnone, by omega⟩
    have hih := ih step.1 hes_mem hstep.1
    dsimp only [vizingColorRemaining]
    refine ⟨hih.1, fun e' he' hne => hih.2.1 e' he' (hstep.2.1 e' he' hne), ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · exact hih.2.1 e' he_mem hstep.2.2.1
      · exact hih.2.2.1 e' he'
    · rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add hih.2.2.2 hstep.2.2.2

end Phase2

/-! ### Full model of `Wrap-Up` (Lemma 10.5) -/

/-- Result of running `Wrap-Up(G, χ)`. -/
structure WrapUpResult (E : Type*) where
  coloring : E → Option ℕ
  ranPhase1 : Bool
  phase1Steps : ℕ
  phase1DetSteps : ℕ
  phase1RandSteps : ℕ
  phase2Steps : ℕ

namespace WrapUpResult

variable {E : Type*}

/-- Total model steps of `Wrap-Up`. -/
def totalSteps (r : WrapUpResult E) : ℕ :=
  r.phase1Steps + r.phase2Steps + 1

end WrapUpResult

section WrapUpModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- **Lean model of `Wrap-Up(G, χ)` (Lemma 10.5, `logn.tex:153-167`).**
1. If `m = 0` or `λ = 0`: return `χ` immediately.
2. Compute `λ₀ := wrapUpThreshold |V| = ⌈100 ln (max |V| 2)⌉`.
3. **Phase 1:** if `λ > λ₀`, run `Extend-To(G, χ, λ₀)` (when `λ ≤ λ₀`, `Extend-To`'s `while`
   loop already stops after `0` iterations).
4. **Phase 2:** extend the resulting coloring to all remaining `≤ λ₀` uncolored edges using
   `vizingColorRemaining` (Lemma 4.2). -/
noncomputable def wrapUp (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (G : EdgeGraph V E) (χ : E → Option ℕ) : WrapUpResult E :=
  if G.edges.card = 0 ∨ (G.uncolored χ).card = 0 then
    ⟨χ, false, 0, 0, 0, 0⟩
  else
    let lam0 := wrapUpThreshold (Fintype.card V)
    if (G.uncolored χ).card > lam0 then
      let ext := extendTo cuf col choices G χ lam0
      let p2 := vizingColorRemaining G (G.uncolored ext.coloring).toList ext.coloring
      ⟨p2.1, true, ext.totalSteps, ext.detSteps, ext.randSteps, p2.2⟩
    else
      let p2 := vizingColorRemaining G (G.uncolored χ).toList χ
      ⟨p2.1, false, 0, 0, 0, p2.2⟩

/-- **Lemma 10.5 (`Wrap-Up`, `logn.tex:153-167`) — Model correctness and step bounds.**

When `λ ≤ λ₀`, Phase 1 is skipped (matching `Extend-To`'s `while` loop executing `0` iterations).

Departure from the paper: Phase 2 uses `lemma_4_2` (`≤ 5 m + 2` steps per edge) rather than
`O(n)` per edge (`logn.tex:165`), giving `≤ 987 · (m · Nat.log 2 (max n 2) + 1)` deterministic
steps. See `corrections/paper.md`, "Lemma 10.5, the last edges". -/
theorem lemma_10_5_model (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ) :
    let res := wrapUp cuf col choices G χ
    let n := Fintype.card V
    let m := G.edges.card
    let lam := (G.uncolored χ).card
    let lam0 := wrapUpThreshold n
    let D_dec := 18 * col.colorDenom
    G.IsFullColoring (G.maxDeg + 1) res.coloring ∧
    res.phase2Steps ≤ lam0 * (5 * m + 2) ∧
    res.phase2Steps ≤ 987 * (m * Nat.log 2 (max n 2) + 1) ∧
    (res.ranPhase1 = false → res.phase1Steps = 0) ∧
    (res.ranPhase1 = true →
      lam0 < lam ∧
      res.phase1Steps = res.phase1DetSteps + res.phase1RandSteps ∧
      (res.phase1DetSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0) := by
  set n := Fintype.card V
  set m := G.edges.card
  set lam := (G.uncolored χ).card
  set lam0 := wrapUpThreshold n
  have hlam0_pos : 1 ≤ lam0 := wrapUpThreshold_pos n
  have hlam0_le : lam0 ≤ 141 * Nat.log 2 (max n 2) := wrapUpThreshold_le_nat_log n
  have hp2_log : 1 ≤ m → lam0 * (5 * m + 2) ≤ 987 * (m * Nat.log 2 (max n 2) + 1) := by
    intro hm1
    have h5m : 5 * m + 2 ≤ 7 * m := by omega
    have h1 : lam0 * (5 * m + 2) ≤ (141 * Nat.log 2 (max n 2)) * (7 * m) :=
      Nat.mul_le_mul hlam0_le h5m
    have h2 : (141 * Nat.log 2 (max n 2)) * (7 * m) = 987 * (m * Nat.log 2 (max n 2)) := by ring
    omega
  dsimp only [wrapUp]
  split_ifs with htriv hgt
  · -- Trivial case: `m = 0` or `lam = 0`
    have hfull : G.IsFullColoring (G.maxDeg + 1) χ := by
      refine ⟨hχ, fun e he => ?_⟩
      rcases htriv with hm0 | hlam0
      · have hemp : G.edges = ∅ := Finset.card_eq_zero.mp hm0
        rw [hemp] at he; simp at he
      · have hemp : G.uncolored χ = ∅ := Finset.card_eq_zero.mp hlam0
        intro hnone
        have : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩
        rw [hemp] at this; simp at this
    exact ⟨hfull, Nat.zero_le _, Nat.zero_le _, fun _ => rfl, fun h => by cases h⟩
  · -- Phase 1 ran (`lam > lam0`) + Phase 2
    have hm1 : 1 ≤ m := by
      push Not at htriv
      exact Nat.pos_of_ne_zero htriv.1
    have hext := lemma_10_2_model cuf col choices hsimp hχ hlam0_pos
    set ext := extendTo cuf col choices G χ lam0
    have hrem_mem : ∀ e ∈ (G.uncolored ext.coloring).toList, e ∈ G.edges := fun e he =>
      (EdgeGraph.mem_uncolored.mp (Finset.mem_toList.mp he)).1
    have hp2 := vizingColorRemaining_spec hsimp (G.uncolored ext.coloring).toList
      ext.coloring hrem_mem hext.1
    set p2 := vizingColorRemaining G (G.uncolored ext.coloring).toList ext.coloring
    have hfull : G.IsFullColoring (G.maxDeg + 1) p2.1 := by
      refine ⟨hp2.1, fun e he => ?_⟩
      by_cases hnone : ext.coloring e = none
      · exact hp2.2.2.1 e (Finset.mem_toList.mpr (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩))
      · exact hp2.2.1 e he hnone
    have hlen_le : (G.uncolored ext.coloring).toList.length ≤ lam0 := by
      rw [Finset.length_toList]; exact hext.2.1
    have hp2_bound : p2.2 ≤ lam0 * (5 * m + 2) :=
      le_trans hp2.2.2.2 (Nat.mul_le_mul_right _ hlen_le)
    refine ⟨hfull, hp2_bound, le_trans hp2_bound (hp2_log hm1), fun h => (by cases h), ?_⟩
    intro _
    exact ⟨hgt, rfl, hext.2.2.2.2.2.1 hgt⟩
  · -- Phase 1 skipped (`lam ≤ lam0`), Phase 2 only
    have hm1 : 1 ≤ m := by
      push Not at htriv
      exact Nat.pos_of_ne_zero htriv.1
    have hle_lam0 : lam ≤ lam0 := Nat.le_of_not_lt hgt
    have hrem_mem : ∀ e ∈ (G.uncolored χ).toList, e ∈ G.edges := fun e he =>
      (EdgeGraph.mem_uncolored.mp (Finset.mem_toList.mp he)).1
    have hp2 := vizingColorRemaining_spec hsimp (G.uncolored χ).toList χ hrem_mem hχ
    set p2 := vizingColorRemaining G (G.uncolored χ).toList χ
    have hfull : G.IsFullColoring (G.maxDeg + 1) p2.1 := by
      refine ⟨hp2.1, fun e he => ?_⟩
      by_cases hnone : χ e = none
      · exact hp2.2.2.1 e (Finset.mem_toList.mpr (EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩))
      · exact hp2.2.1 e he hnone
    have hlen_le : (G.uncolored χ).toList.length ≤ lam0 := by
      rw [Finset.length_toList]; exact hle_lam0
    have hp2_bound : p2.2 ≤ lam0 * (5 * m + 2) :=
      le_trans hp2.2.2.2 (Nat.mul_le_mul_right _ hlen_le)
    exact ⟨hfull, hp2_bound, le_trans hp2_bound (hp2_log hm1), fun _ => rfl, fun h => by cases h⟩

end WrapUpModel

/-! ### High-probability arithmetic for Lemma 10.5 (`Wrap-Up`) -/

/-- **Lemma 10.5 tail-to-w.h.p. arithmetic (`logn.tex:158-167`):**
for any `D_dec ≥ 2` and `n, m, Δ, lam, d` with `1 ≤ Δ ≤ m`, `m ≤ n ^ 2`, `lam ≤ ⌈m / Δ⌉`, and
`lam0 := wrapUpThreshold n < lam`, choosing `δ := 2 * (d + 2)` (so the probability bound holds
with exponent `d` for every `d`, generalizing the fixed `2000 · T₀` choice at `logn.tex:162`)
gives:
1. Phase 1 tail bound: `exp(-δ · lam0 / 200) ≤ ((max n 2) ^ (d + 2))⁻¹`.
2. Total budget (Phase 1 budget `(1 + δ) · 2 T₀` + Phase 2 bound `987 · (m · log₂(max n 2) + 1)`
   + `1` overhead): at most `(72 * C_ext * (d + 2) + 988) · (m · Nat.log 2 (max n 2) + 1)`.

Departure from the paper: `logn.tex:165` charges `O(n)` per edge (`O(n log n)` total) in Phase 2,
which exceeds `O(m log n)` when `m ≪ n`; this budget uses the `O(m log n)` Phase 2 bound from
Lemma 4.2 (`lemma_10_5_model`). See `corrections/paper.md`, "Lemma 10.5, the last edges". -/
theorem lemma_10_5_whp_arith {D_dec constCuf constUf n m Δ lam d : ℕ}
    (hD : 2 ≤ D_dec) (hΔ : 1 ≤ Δ) (hΔm : Δ ≤ m) (hmn : m ≤ n * n)
    (hlam_hi : lam ≤ ceilDiv m Δ) (hlam_gt : wrapUpThreshold n < lam) :
    let lam0 := wrapUpThreshold n
    let T₀ := extendToT0 D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConst D_dec constCuf constUf
    let δ : ℝ := 2 * ((d + 2 : ℕ) : ℝ)
    0 < δ ∧
    Real.exp (-(δ * (lam0 : ℝ) / 200)) ≤ (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ ∧
    (1 + δ) * (2 * T₀) + (987 * (m * Nat.log 2 (max n 2) + 1) : ℕ) + 1 ≤
      ((72 * Cext * (d + 2) + 988 : ℕ) : ℝ) * ((m * Nat.log 2 (max n 2) + 1 : ℕ) : ℝ) := by
  intro lam0 T₀ Cext δ
  have hlam0_pos : 1 ≤ lam0 := wrapUpThreshold_pos n
  have hmax2 : 2 ≤ max n 2 := le_max_right n 2
  have hmax_pos : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < max n 2)
  have hδ_pos : 0 < δ := by unfold δ; positivity
  refine ⟨hδ_pos, ?_, ?_⟩
  · have hpow_eq : (((max n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹ =
        Real.exp (-(((d + 2 : ℕ) : ℝ) * Real.log ((max n 2 : ℕ) : ℝ))) := by
      rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos hmax_pos _)]
    rw [hpow_eq]
    apply Real.exp_le_exp.mpr
    have hceil : 100 * Real.log ((max n 2 : ℕ) : ℝ) ≤ (lam0 : ℝ) := wrapUpThreshold_ge_real n
    have hsimp : δ * (lam0 : ℝ) / 200 = ((d + 2 : ℕ) : ℝ) * ((lam0 : ℝ) / 100) := by
      unfold δ; ring
    rw [hsimp]
    have hd2_nn : 0 ≤ ((d + 2 : ℕ) : ℝ) := by positivity
    nlinarith
  · have hT0_le := extendToT0_le_linear_log (D_dec := D_dec) (constCuf := constCuf)
      (constUf := constUf) (m := m) (Δ := Δ) hD hlam0_pos hlam_gt.le
    have hΔlam : Δ * lam ≤ 2 * m := by
      have h1 : Δ * ceilDiv m Δ < m + Δ := mul_ceilDiv_lt_add hΔ
      have h2 : Δ * lam ≤ Δ * ceilDiv m Δ := Nat.mul_le_mul_left Δ hlam_hi
      omega
    have hΔlamR : (Δ : ℝ) * (lam : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hΔlam
    have hlam_le_m : lam ≤ m := by
      have h3 : ceilDiv m Δ ≤ m := (ceilDiv_le_iff hΔ).mpr (by nlinarith)
      omega
    have hlam0_ge1R : (1 : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hlam0_pos
    have hlam_div_le : (lam : ℝ) / (lam0 : ℝ) ≤ ((max n 2 : ℕ) : ℝ) ^ 2 := by
      have hle1 : (lam : ℝ) / (lam0 : ℝ) ≤ (lam : ℝ) :=
        div_le_self (Nat.cast_nonneg _) hlam0_ge1R
      have hle2 : lam ≤ max n 2 * max n 2 := by
        have hnm : n ≤ max n 2 := le_max_left n 2
        exact le_trans (le_trans hlam_le_m hmn) (Nat.mul_le_mul hnm hnm)
      have hle2R : (lam : ℝ) ≤ ((max n 2 : ℕ) : ℝ) ^ 2 := by
        rw [sq]; exact_mod_cast hle2
      linarith
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have hlog_le : Real.log ((lam : ℝ) / (lam0 : ℝ)) ≤ 2 * Real.log ((max n 2 : ℕ) : ℝ) := by
      have h1 := Real.log_le_log (div_pos hlam_pos (by linarith)) hlam_div_le
      rwa [Real.log_pow] at h1
    have hnatlog_ge1 : 1 ≤ Nat.log 2 (max n 2) := by
      have : 2 ^ 1 ≤ max n 2 := by omega
      exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
    have hnatlog_ge1R : (1 : ℝ) ≤ (Nat.log 2 (max n 2) : ℝ) := by exact_mod_cast hnatlog_ge1
    have hlog_nat : Real.log ((max n 2 : ℕ) : ℝ) ≤ 1.4 * (Nat.log 2 (max n 2) : ℝ) := by
      have h1 := real_log_le_log_two_mul_nat_log_succ (k := max n 2) (by omega)
      have h2 : Real.log 2 ≤ 0.7 := le_trans Real.log_two_lt_d9.le (by norm_num)
      nlinarith
    have hinner : (m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ) ≤
        6 * (m : ℝ) * (Nat.log 2 (max n 2) : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hT0_bound : T₀ ≤ 6 * (Cext : ℝ) * (m : ℝ) * (Nat.log 2 (max n 2) : ℝ) := by
      have hCext_nn : (0 : ℝ) ≤ (Cext : ℝ) := Nat.cast_nonneg _
      have := mul_le_mul_of_nonneg_left hinner hCext_nn
      dsimp only [T₀, Cext] at hT0_le ⊢
      linarith
    have h1δ : 1 + δ ≤ 3 * ((d + 2 : ℕ) : ℝ) := by
      unfold δ
      have : (2 : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ d + 2)
      linarith
    have hphase1 : (1 + δ) * (2 * T₀) ≤
        36 * (Cext : ℝ) * ((d + 2 : ℕ) : ℝ) * ((m : ℝ) * (Nat.log 2 (max n 2) : ℝ)) := by
      have hnn1 : 0 ≤ 1 + δ := by linarith
      have hnn2 : 0 ≤ 12 * (Cext : ℝ) * (m : ℝ) * (Nat.log 2 (max n 2) : ℝ) := by positivity
      calc (1 + δ) * (2 * T₀)
          ≤ (1 + δ) * (12 * (Cext : ℝ) * (m : ℝ) * (Nat.log 2 (max n 2) : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) hnn1
        _ ≤ (3 * ((d + 2 : ℕ) : ℝ)) * (12 * (Cext : ℝ) * (m : ℝ) * (Nat.log 2 (max n 2) : ℝ)) :=
            mul_le_mul_of_nonneg_right h1δ hnn2
        _ = 36 * (Cext : ℝ) * ((d + 2 : ℕ) : ℝ) * ((m : ℝ) * (Nat.log 2 (max n 2) : ℝ)) := by ring
    push_cast at hphase1 ⊢
    have hCext_d_nn : 0 ≤ (Cext : ℝ) * ((d : ℝ) + 2) := by positivity
    have hmlog_nn : 0 ≤ (m : ℝ) * (Nat.log 2 (max n 2) : ℝ) := by positivity
    nlinarith

end Vizing
