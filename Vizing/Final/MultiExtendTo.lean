module

public import Vizing.Final.MultiInterfaces
public import Vizing.Final.ExtendTo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph `Extend-To` and Multigraph Lemma 10.2 (Appendix A & Section 10)

This file formalizes the multigraph form of `Extend-To(G, χ, λ₀)` and Lemma 10.2
(`logn.tex:64-91`, `vizing-for-multi.tex:111`, `small-delta.tex:109-123`) of S. Assadi,
S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), operating on any loopless multigraph
`G` with `G.maxDeg + G.maxMult` colors and parameterized by `MultiConstructUFansAlgo` (Lemma A.7)
and `MultiColorUFansAlgo` (multigraph Lemma 10.1 / Lemma A.8):

* `multiExtendDecayDenom`, `multiExtendToStep`, `multiExtendToLoop`, `multiExtendTo`: line-by-line
  model of multigraph `Extend-To` (reusing `ExtendToIterLog` and `ExtendToResult` from
  `Vizing/Final/ExtendTo.lean`).
* `multiExtendToStep_spec` and `lemma_10_2_multi_model`: proper partial
  `(G.maxDeg + G.maxMult)`-edge coloring leaving at most `λ₀` uncolored edges, iteration cap
  `numIters ≤ extendToMaxIters D_dec λ λ₀`, deterministic step bound `extendToDetBound`,
  consecutive per-iteration geometric decay, and per-iteration `Color-U-Fans` invariants.
* `lemma_10_2_multi_expect`: expected runtime bound
  `𝔼[D_tot + ∑_{j < L_max} R_j] ≤ T₀ = O(m (log(λ / λ₀) + 1) + Δ λ)` from the per-iteration
  multigraph Lemma 10.1 expectation bound `𝔼[R_j] ≤ C_uf · m`.
* `lemma_10_2_multi_tail`: exponential tail bound
  `Pr[D_tot + ∑_{j < L_max} R_j ≥ (1 + δ) · 2 T₀] ≤ exp(-δ λ₀ / 200)` proved by the paper's union
  bound over the calls of multigraph Lemma 10.1 (`lemma_10_2_tail_gen` in
  `Vizing/Final/ExtendToArith.lean`).

**For WordRAM program proofs:** use `lemma_10_2_multi_tail_ennreal` (or `lemma_10_2_tail_gen_ennreal`)
in `Vizing/Final/ProgramCompositions.lean` for arbitrary program constants and `ℝ≥0∞`-valued phase
costs.
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Finset
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Multigraph `Extend-To` model -/

/-- Decay denominator `D_dec := max 2 (cufDenom * colorDenom)` for multigraph `Extend-To`,
guaranteeing `2 ≤ D_dec` for all positive `cufDenom, colorDenom` (and equal to
`cufDenom * colorDenom` whenever `cufDenom * colorDenom ≥ 2`). -/
def multiExtendDecayDenom (cufDenom colorDenom : ℕ) : ℕ :=
  max 2 (cufDenom * colorDenom)

theorem two_le_multiExtendDecayDenom (cufDenom colorDenom : ℕ) :
    2 ≤ multiExtendDecayDenom cufDenom colorDenom :=
  le_max_left 2 _

section MultiExtendToModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- One active iteration of multigraph `Extend-To` (`logn.tex:73-74`, `vizing-for-multi.tex:111`):
1. Run multigraph `Construct-U-Fans(G, χ)` (Lemma A.7) to get `(χ₁, U_fans, s_cuf)`.
2. If net newly colored edges `ψ_c < ⌈λ / cuf.cufDenom⌉`, run multigraph
   `Color-U-Fans(G, χ₁, U_fans, choice)` (multigraph Lemma 10.1).
3. Clear `U_fans` in `|U_fans| + 1` steps. -/
def multiExtendToStep (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (G : EdgeGraph V E) (χ : E → Option ℕ) (choice : col.Choice) :
    (E → Option ℕ) × ExtendToIterLog :=
  let lam := (G.uncolored χ).card
  let cufRes := cuf.run G χ
  let χ₁ := cufRes.1
  let U := cufRes.2.1
  let sCuf := cufRes.2.2
  let ψc := lam - (G.uncolored χ₁).card
  let sDet := sCuf + U.card + 1
  if ψc < ceilDiv lam cuf.cufDenom then
    let colRes := col.run G χ₁ U choice
    (colRes.1, ⟨lam, sDet, true, U.card, colRes.2.1, colRes.2.2⟩)
  else
    (χ₁, ⟨lam, sDet, false, 0, 0, 0⟩)

/-- Fuelled `while`-loop of multigraph `Extend-To` starting at iteration index `idx`. -/
def multiExtendToLoop (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (G : EdgeGraph V E) (lam0 : ℕ) :
    ℕ → ℕ → (E → Option ℕ) → ExtendToResult E
  | 0, _, χ => ⟨χ, []⟩
  | fuel + 1, idx, χ =>
    if (G.uncolored χ).card ≤ lam0 then
      ⟨χ, []⟩
    else
      let step := multiExtendToStep cuf col G χ (choices idx)
      let rest := multiExtendToLoop cuf col choices G lam0 fuel (idx + 1) step.1
      ⟨rest.coloring, step.2 :: rest.iters⟩

/-- **Lean model of multigraph `Extend-To(G, χ, λ₀)` (multigraph Lemma 10.2).** -/
def multiExtendTo (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (G : EdgeGraph V E) (χ : E → Option ℕ) (lam0 : ℕ) :
    ExtendToResult E :=
  multiExtendToLoop cuf col choices G lam0 (G.uncolored χ).card 0 χ

/-! ### Single-iteration analysis (`multiExtendToStep_spec`) -/

private lemma multi_decay_real_of_sub_ceilDiv {D_dec lam lam' : ℕ} (hD : 2 ≤ D_dec)
    (h : lam' ≤ lam - ceilDiv lam D_dec) :
    (lam' : ℝ) ≤ extendDecay D_dec * (lam : ℝ) := by
  have hD_pos : (0 : ℝ) < (D_dec : ℝ) := by exact_mod_cast (by omega : 0 < D_dec)
  have hceil : (lam : ℝ) / (D_dec : ℝ) ≤ (ceilDiv lam D_dec : ℝ) :=
    div_le_ceilDiv_real (by omega)
  have hsub : ceilDiv lam D_dec ≤ lam := (ceilDiv_le_iff (by omega : 1 ≤ D_dec)).mpr (by
    have : 1 * lam ≤ D_dec * lam := Nat.mul_le_mul_right lam (by omega)
    simpa using this)
  have hle : (lam' : ℝ) ≤ (lam : ℝ) - (ceilDiv lam D_dec : ℝ) := by
    have hcast : ((lam - ceilDiv lam D_dec : ℕ) : ℝ) = (lam : ℝ) - (ceilDiv lam D_dec : ℝ) :=
      Nat.cast_sub hsub
    rw [← hcast]
    exact_mod_cast h
  have hdec_eq : extendDecay D_dec * (lam : ℝ) = (lam : ℝ) - (lam : ℝ) / (D_dec : ℝ) := by
    unfold extendDecay
    rw [Nat.cast_sub (by omega : 1 ≤ D_dec), Nat.cast_one]
    field_simp [hD_pos.ne']
  linarith

/-- Specification of one active iteration `multiExtendToStep` on any loopless multigraph `G`
with `G.maxDeg + G.maxMult` colors. -/
theorem multiExtendToStep_spec (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    {G : EdgeGraph V E} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    (hlam_pos : 1 ≤ (G.uncolored χ).card) (choice : col.Choice) :
    let step := multiExtendToStep cuf col G χ choice
    let χ' := step.1
    let log := step.2
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored χ').card
    let m := G.edges.card
    let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
    G.IsPartialColoring (G.maxDeg + G.maxMult) χ' ∧
    log.lamBefore = lam ∧
    lam' ≤ lam - ceilDiv lam D_dec ∧
    (lam' : ℝ) ≤ extendDecay D_dec * (lam : ℝ) ∧
    lam' < lam ∧
    log.detSteps ≤ (2 * cuf.constCuf + 3) * m + cuf.constCuf * G.maxDeg * lam ∧
    (log.calledColor = true →
      ceilDiv lam cuf.cufDenom ≤ log.ufanCard ∧
      1 ≤ log.ufanCard ∧
      2 * log.ufanCard ≤ m ∧
      2 ≤ G.maxDeg ∧
      log.ufanCard * log.randSteps ≤
        log.ufanCard * (col.constAct * m) + log.primeIters * (col.constIter * m)) ∧
    (log.calledColor = false → log.randSteps = 0 ∧ log.primeIters = 0) := by
  set lam := (G.uncolored χ).card
  set m := G.edges.card
  set D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
  have hD_ge2 : 2 ≤ D_dec := two_le_multiExtendDecayDenom cuf.cufDenom col.colorDenom
  have hprod_pos : 1 ≤ cuf.cufDenom * col.colorDenom :=
    Nat.mul_pos cuf.cufDenom_pos col.colorDenom_pos
  have hprod_le_D : cuf.cufDenom * col.colorDenom ≤ D_dec := le_max_right 2 _
  have hm_ge_lam : lam ≤ m := G.card_uncolored_le_card_edges χ
  have hm_pos : 1 ≤ m := le_trans hlam_pos hm_ge_lam
  have hcuf := cuf.spec G χ hχ
  set cufRes := cuf.run G χ
  set χ₁ := cufRes.1
  set U := cufRes.2.1
  set sCuf := cufRes.2.2
  have hχ₁_col : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₁ := hcuf.1
  have hlam₁_le : (G.uncolored χ₁).card ≤ lam := hcuf.2.1
  have hU_sep : G.IsSeparable (G.maxDeg + G.maxMult) χ₁ U := hcuf.2.2.1
  have hU_fans : IsUFanOnly U := hcuf.2.2.2.1
  have hU_or : ceilDiv lam cuf.cufDenom ≤ lam - (G.uncolored χ₁).card ∨
      ceilDiv lam cuf.cufDenom ≤ U.card := hcuf.2.2.2.2.1
  have hsCuf_le : sCuf ≤ cuf.constCuf * (m + G.maxDeg * lam + 1) := hcuf.2.2.2.2.2
  have h2U_le_m : 2 * U.card ≤ m := two_mul_card_le_card_edges_of_separable_fans hU_sep hU_fans
  have hsDet_le : sCuf + U.card + 1 ≤ (2 * cuf.constCuf + 3) * m + cuf.constCuf * G.maxDeg * lam := by
    have hmul : cuf.constCuf * (m + G.maxDeg * lam + 1) =
        cuf.constCuf * m + cuf.constCuf * (G.maxDeg * lam) + cuf.constCuf := by ring
    have hcc_le : cuf.constCuf ≤ cuf.constCuf * m := by
      simpa using Nat.mul_le_mul_left cuf.constCuf hm_pos
    have hassoc : cuf.constCuf * (G.maxDeg * lam) = cuf.constCuf * G.maxDeg * lam :=
      (Nat.mul_assoc _ _ _).symm
    have h2 : (2 * cuf.constCuf + 3) * m = cuf.constCuf * m + cuf.constCuf * m + 3 * m := by ring
    omega
  have hceil_pos : 1 ≤ ceilDiv lam D_dec := ceilDiv_pos hlam_pos (by omega)
  dsimp only [multiExtendToStep]
  split_ifs with hcond
  · -- Outcome 2: `Color-U-Fans` runs on `U` with `|U| ≥ ⌈lam / cuf.cufDenom⌉`
    change lam - (G.uncolored χ₁).card < ceilDiv lam cuf.cufDenom at hcond
    have hU_ge : ceilDiv lam cuf.cufDenom ≤ U.card := by
      rcases hU_or with h1 | h2
      · omega
      · exact h2
    have hU_pos : 1 ≤ U.card := le_trans (ceilDiv_pos hlam_pos cuf.cufDenom_pos) hU_ge
    have hΔ_ge2 : 2 ≤ G.maxDeg :=
      two_le_maxDeg_of_separable_fans_nonempty hU_sep hU_fans (Finset.card_pos.mp hU_pos)
    have hcol := col.spec G χ₁ U choice hχ₁_col hU_sep hU_fans hU_pos
    set colRes := col.run G χ₁ U choice
    obtain ⟨C, hC_sub, hext, hC_card⟩ := hcol.1
    have hcard_unc := card_uncolored_add_le_of_extendsTo hC_sub hext
    have hdrop_ceil : ceilDiv lam D_dec ≤ (G.uncolored χ₁).card - (G.uncolored colRes.1).card := by
      have h0 : ceilDiv lam D_dec ≤ ceilDiv lam (cuf.cufDenom * col.colorDenom) :=
        ceilDiv_antitone_right hprod_pos hprod_le_D
      have h1 : ceilDiv lam (cuf.cufDenom * col.colorDenom) =
          ceilDiv (ceilDiv lam cuf.cufDenom) col.colorDenom :=
        (ceilDiv_ceilDiv lam cuf.cufDenom_pos col.colorDenom_pos).symm
      have h2 : ceilDiv lam D_dec ≤ C.card :=
        calc ceilDiv lam D_dec ≤ ceilDiv (ceilDiv lam cuf.cufDenom) col.colorDenom := by
                rwa [← h1]
          _ ≤ ceilDiv U.card col.colorDenom := ceilDiv_mono_left hU_ge
          _ ≤ C.card := hC_card
      omega
    have hlam'_le : (G.uncolored colRes.1).card ≤ lam - ceilDiv lam D_dec := by omega
    dsimp only
    refine ⟨hext.1, rfl, hlam'_le, multi_decay_real_of_sub_ceilDiv hD_ge2 hlam'_le,
      lt_of_le_of_lt hlam'_le (by omega), hsDet_le, ?_, ?_⟩
    · intro _
      exact ⟨hU_ge, hU_pos, h2U_le_m, hΔ_ge2, hcol.2⟩
    · intro hf; cases hf
  · -- Outcome 1: `Construct-U-Fans` alone colored at least `⌈lam / cuf.cufDenom⌉` edges
    change ¬ (lam - (G.uncolored χ₁).card < ceilDiv lam cuf.cufDenom) at hcond
    have hdropCuf : ceilDiv lam cuf.cufDenom ≤ lam - (G.uncolored χ₁).card := by omega
    have hcd_le_D : cuf.cufDenom ≤ D_dec :=
      le_trans (Nat.le_mul_of_pos_right cuf.cufDenom col.colorDenom_pos) hprod_le_D
    have hdropD : ceilDiv lam D_dec ≤ ceilDiv lam cuf.cufDenom :=
      ceilDiv_antitone_right cuf.cufDenom_pos hcd_le_D
    have hlam'_le : (G.uncolored χ₁).card ≤ lam - ceilDiv lam D_dec := by omega
    dsimp only
    refine ⟨hχ₁_col, rfl, hlam'_le, multi_decay_real_of_sub_ceilDiv hD_ge2 hlam'_le,
      lt_of_le_of_lt hlam'_le (by omega), hsDet_le, ?_, ?_⟩
    · intro ht; cases ht
    · intro _; exact ⟨rfl, rfl⟩

/-! ### Full multigraph `Extend-To` loop analysis (`lemma_10_2_multi_model`) -/

private theorem multiExtendToLoop_spec (cuf : MultiConstructUFansAlgo V E)
    (col : MultiColorUFansAlgo V E) (choices : ℕ → col.Choice) {G : EdgeGraph V E}
    {lam0 : ℕ} (h0 : 1 ≤ lam0) :
    ∀ (fuel idx : ℕ) (χ : E → Option ℕ),
      G.IsPartialColoring (G.maxDeg + G.maxMult) χ →
      (G.uncolored χ).card ≤ fuel →
      let res := multiExtendToLoop cuf col choices G lam0 fuel idx χ
      let lam := (G.uncolored χ).card
      let m := G.edges.card
      let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
      G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
      (G.uncolored res.coloring).card ≤ lam0 ∧
      (G.uncolored res.coloring).card ≤ lam ∧
      (∀ (h0ne : 0 < res.iters.length), res.iters[0].lamBefore = lam) ∧
      (∀ (j : ℕ) (hj : j < res.iters.length),
        lam0 < res.iters[j].lamBefore ∧
        (res.iters[j].lamBefore : ℝ) ≤ extendDecay D_dec ^ j * (lam : ℝ) ∧
        (∀ (hj1 : j + 1 < res.iters.length),
          (res.iters[j + 1].lamBefore : ℝ) ≤ extendDecay D_dec * (res.iters[j].lamBefore : ℝ)) ∧
        res.iters[j].detSteps ≤
          (2 * cuf.constCuf + 3) * m + cuf.constCuf * G.maxDeg * res.iters[j].lamBefore ∧
        (res.iters[j].calledColor = true →
          ceilDiv res.iters[j].lamBefore cuf.cufDenom ≤ res.iters[j].ufanCard ∧
          1 ≤ res.iters[j].ufanCard ∧
          2 * res.iters[j].ufanCard ≤ m ∧
          2 ≤ G.maxDeg ∧
          res.iters[j].ufanCard * res.iters[j].randSteps ≤
            res.iters[j].ufanCard * (col.constAct * m) +
              res.iters[j].primeIters * (col.constIter * m)) ∧
        (res.iters[j].calledColor = false →
          res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) := by
  intro fuel
  have hD_ge2 : 2 ≤ multiExtendDecayDenom cuf.cufDenom col.colorDenom :=
    two_le_multiExtendDecayDenom cuf.cufDenom col.colorDenom
  induction fuel with
  | zero =>
    intro idx χ hχ hfuel
    dsimp only [multiExtendToLoop]
    refine ⟨hχ, by omega, le_rfl, fun h => by simp at h, fun j hj => by simp at hj⟩
  | succ fuel ih =>
    intro idx χ hχ hfuel
    dsimp only [multiExtendToLoop]
    split_ifs with hdone
    · exact ⟨hχ, hdone, le_rfl, fun h => by simp at h, fun j hj => by simp at hj⟩
    · have hlam_gt : lam0 < (G.uncolored χ).card := by omega
      have hlam_pos : 1 ≤ (G.uncolored χ).card := by omega
      have hstep := multiExtendToStep_spec cuf col hχ hlam_pos (choices idx)
      set step := multiExtendToStep cuf col G χ (choices idx)
      have hfuel' : (G.uncolored step.1).card ≤ fuel := by omega
      have hih := ih (idx + 1) step.1 hstep.1 hfuel'
      set rest := multiExtendToLoop cuf col choices G lam0 fuel (idx + 1) step.1
      refine ⟨hih.1, hih.2.1, le_trans hih.2.2.1 (by omega), ?_, ?_⟩
      · intro _
        simp only [List.getElem_cons_zero]
        exact hstep.2.1
      · intro j hj
        cases j with
        | zero =>
          simp only [List.getElem_cons_zero, pow_zero, one_mul]
          refine ⟨by rw [hstep.2.1]; exact hlam_gt, by rw [hstep.2.1], ?_,
            by rw [hstep.2.1]; exact hstep.2.2.2.2.2.1, ?_, hstep.2.2.2.2.2.2.2⟩
          · intro hj1
            simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj1
            simp only [List.getElem_cons_succ, hih.2.2.2.1 hj1, hstep.2.1]
            exact hstep.2.2.2.1
          · intro htrue
            rw [hstep.2.1]
            exact hstep.2.2.2.2.2.2.1 htrue
        | succ k =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj
          simp only [List.getElem_cons_succ]
          have hk := hih.2.2.2.2 k hj
          refine ⟨hk.1, ?_, fun hj1 => hk.2.2.1 (by simp only [List.length_cons] at hj1; omega),
            hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2⟩
          have hdec_nn : 0 ≤ extendDecay (multiExtendDecayDenom cuf.cufDenom col.colorDenom) ^ k :=
            pow_nonneg (extendDecay_pos hD_ge2).le k
          calc (rest.iters[k].lamBefore : ℝ)
              ≤ extendDecay (multiExtendDecayDenom cuf.cufDenom col.colorDenom) ^ k *
                  ((G.uncolored step.1).card : ℝ) := hk.2.1
            _ ≤ extendDecay (multiExtendDecayDenom cuf.cufDenom col.colorDenom) ^ k *
                  (extendDecay (multiExtendDecayDenom cuf.cufDenom col.colorDenom) *
                    ((G.uncolored χ).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep.2.2.2.1 hdec_nn
            _ = extendDecay (multiExtendDecayDenom cuf.cufDenom col.colorDenom) ^ (k + 1) *
                  ((G.uncolored χ).card : ℝ) := by
                rw [pow_succ]; ring

/-- **Multigraph Lemma 10.2 (`multiExtendTo`, `logn.tex:64-91`, `vizing-for-multi.tex:111`) —
Model correctness, iteration cap, and deterministic step bounds.**

Given any loopless multigraph `G`, a partial `(G.maxDeg + G.maxMult)`-edge coloring `χ` with
`λ = |G.uncolored χ|` uncolored edges, and `1 ≤ λ₀` (with
`D_dec = multiExtendDecayDenom cuf.cufDenom col.colorDenom`):
1. `res.coloring` is a proper partial `(G.maxDeg + G.maxMult)`-edge coloring with at most `λ₀`
   uncolored edges (and at most `λ` uncolored edges).
2. The number of executed iterations satisfies `res.numIters ≤ extendToMaxIters D_dec λ λ₀`.
3. If `λ ≤ λ₀`, `0` iterations execute and `res.detSteps = 1`, `res.randSteps = 0`,
   `res.totalSteps = 1`.
4. If `λ₀ < λ`, `(res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg λ λ₀`.
5. Every executed iteration `j < res.numIters` satisfies consecutive geometric decay and, whenever
   `Color-U-Fans` is invoked, passes a collection of at least `⌈λ_j / cuf.cufDenom⌉` u-fans
   satisfying the Lemma 10.1 cost decomposition. -/
theorem lemma_10_2_multi_model (cuf : MultiConstructUFansAlgo V E) (col : MultiColorUFansAlgo V E)
    (choices : ℕ → col.Choice) {G : EdgeGraph V E}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ)
    {lam0 : ℕ} (h0 : 1 ≤ lam0) :
    let res := multiExtendTo cuf col choices G χ lam0
    let lam := (G.uncolored χ).card
    let m := G.edges.card
    let D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
    G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
    (G.uncolored res.coloring).card ≤ lam0 ∧
    (G.uncolored res.coloring).card ≤ lam ∧
    res.numIters ≤ extendToMaxIters D_dec lam lam0 ∧
    (lam ≤ lam0 → res.numIters = 0 ∧ res.detSteps = 1 ∧ res.randSteps = 0 ∧ res.totalSteps = 1) ∧
    (lam0 < lam → (res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0) ∧
    (∀ (j : ℕ) (hj : j < res.iters.length),
      lam0 < res.iters[j].lamBefore ∧
      (res.iters[j].lamBefore : ℝ) ≤ extendDecay D_dec ^ j * (lam : ℝ) ∧
      (∀ (hj1 : j + 1 < res.iters.length),
        (res.iters[j + 1].lamBefore : ℝ) ≤ extendDecay D_dec * (res.iters[j].lamBefore : ℝ)) ∧
      (res.iters[j].calledColor = true →
        ceilDiv res.iters[j].lamBefore cuf.cufDenom ≤ res.iters[j].ufanCard ∧
        1 ≤ res.iters[j].ufanCard ∧
        2 * res.iters[j].ufanCard ≤ m ∧
        2 ≤ G.maxDeg ∧
        res.iters[j].ufanCard * res.iters[j].randSteps ≤
          res.iters[j].ufanCard * (col.constAct * m) +
            res.iters[j].primeIters * (col.constIter * m)) ∧
      (res.iters[j].calledColor = false →
        res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) := by
  set lam := (G.uncolored χ).card
  set m := G.edges.card
  set D_dec := multiExtendDecayDenom cuf.cufDenom col.colorDenom
  have hD_ge2 : 2 ≤ D_dec := two_le_multiExtendDecayDenom cuf.cufDenom col.colorDenom
  set res := multiExtendTo cuf col choices G χ lam0
  have hloop := multiExtendToLoop_spec cuf col choices h0 lam 0 χ hχ le_rfl
  dsimp only at hloop
  change G.IsPartialColoring (G.maxDeg + G.maxMult) res.coloring ∧
    (G.uncolored res.coloring).card ≤ lam0 ∧
    (G.uncolored res.coloring).card ≤ lam ∧
    (∀ (h0ne : 0 < res.iters.length), res.iters[0].lamBefore = lam) ∧
    (∀ (j : ℕ) (hj : j < res.iters.length),
      lam0 < res.iters[j].lamBefore ∧
      (res.iters[j].lamBefore : ℝ) ≤ extendDecay D_dec ^ j * (lam : ℝ) ∧
      (∀ (hj1 : j + 1 < res.iters.length),
        (res.iters[j + 1].lamBefore : ℝ) ≤ extendDecay D_dec * (res.iters[j].lamBefore : ℝ)) ∧
      res.iters[j].detSteps ≤
        (2 * cuf.constCuf + 3) * m + cuf.constCuf * G.maxDeg * res.iters[j].lamBefore ∧
      (res.iters[j].calledColor = true →
        ceilDiv res.iters[j].lamBefore cuf.cufDenom ≤ res.iters[j].ufanCard ∧
        1 ≤ res.iters[j].ufanCard ∧
        2 * res.iters[j].ufanCard ≤ m ∧
        2 ≤ G.maxDeg ∧
        res.iters[j].ufanCard * res.iters[j].randSteps ≤
          res.iters[j].ufanCard * (col.constAct * m) +
            res.iters[j].primeIters * (col.constIter * m)) ∧
      (res.iters[j].calledColor = false →
        res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) at hloop
  have hnum_le : res.numIters ≤ extendToMaxIters D_dec lam lam0 := by
    by_cases hle : lam ≤ lam0
    · rw [extendToMaxIters_eq_zero_of_le hle]
      by_contra hpos
      have hlt0 : 0 < res.iters.length := by
        unfold ExtendToResult.numIters at hpos; omega
      have h0_it := hloop.2.2.2.2 0 hlt0
      have h1 : (res.iters[0].lamBefore : ℝ) ≤ (lam : ℝ) := by simpa using h0_it.2.1
      have h1N : res.iters[0].lamBefore ≤ lam := by exact_mod_cast h1
      omega
    · have hlt : lam0 < lam := by omega
      by_contra hgt
      have hL_lt : extendToMaxIters D_dec lam lam0 < res.iters.length := by
        unfold ExtendToResult.numIters at hgt; omega
      have hL_it := hloop.2.2.2.2 (extendToMaxIters D_dec lam lam0) hL_lt
      have hdec := extendToMaxIters_decay_le hD_ge2 h0 hlt
      have hle_lam0 : (res.iters[extendToMaxIters D_dec lam lam0].lamBefore : ℝ) ≤ (lam0 : ℝ) :=
        le_trans hL_it.2.1 hdec
      have hle_lam0N : res.iters[extendToMaxIters D_dec lam lam0].lamBefore ≤ lam0 := by
        exact_mod_cast hle_lam0
      omega
  have hle_case : lam ≤ lam0 →
      res.numIters = 0 ∧ res.detSteps = 1 ∧ res.randSteps = 0 ∧ res.totalSteps = 1 := by
    intro hle
    have h0_len : res.numIters = 0 := by
      have := extendToMaxIters_eq_zero_of_le (D_dec := D_dec) hle
      omega
    have hnil : res.iters = [] := List.eq_nil_of_length_eq_zero h0_len
    simp [ExtendToResult.numIters, ExtendToResult.detSteps, ExtendToResult.randSteps,
      ExtendToResult.totalSteps, hnil]
  have hlt_case : lam0 < lam →
      (res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0 := by
    intro hlt
    have hne : res.iters ≠ [] := by
      cases hlam_eq : (G.uncolored χ).card with
      | zero => omega
      | succ k =>
        have hnot : ¬ (k + 1 ≤ lam0) := by omega
        change (multiExtendToLoop cuf col choices G lam0 (G.uncolored χ).card 0 χ).iters ≠ []
        rw [hlam_eq]
        simp [multiExtendToLoop, hlam_eq, hnot]
    have hnot_empty : res.iters.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
    have hdet_eq : res.detSteps = (res.iters.map (·.detSteps)).sum := by
      simp [ExtendToResult.detSteps, hnot_empty]
    rw [hdet_eq]
    set k := res.iters.length
    have hlist_sum : ∀ (l : List ExtendToIterLog),
        (((l.map (·.detSteps)).sum : ℕ) : ℝ) =
          ∑ j ∈ Finset.range l.length,
            if hj : j < l.length then (l[j].detSteps : ℝ) else 0 := by
      intro l
      induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.map_cons, List.sum_cons, Nat.cast_add, List.length_cons,
          Finset.sum_range_succ', Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero,
          Nat.add_lt_add_iff_right, List.getElem_cons_succ]
        rw [ih, add_comm]
    rw [hlist_sum res.iters]
    have hterm : ∀ j ∈ Finset.range k,
        (if hj : j < k then (res.iters[j].detSteps : ℝ) else 0) ≤
          (2 * (cuf.constCuf : ℝ) + 3) * (m : ℝ) +
            (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (extendDecay D_dec ^ j * (lam : ℝ)) := by
      intro j hj
      have hjlt : j < k := Finset.mem_range.mp hj
      simp only [hjlt, ↓reduceDIte]
      have hit := hloop.2.2.2.2 j hjlt
      have hdR : (res.iters[j].detSteps : ℝ) ≤
          (2 * (cuf.constCuf : ℝ) + 3) * (m : ℝ) +
            (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (res.iters[j].lamBefore : ℝ) := by
        exact_mod_cast hit.2.2.2.1
      have hcc_nn : (0 : ℝ) ≤ (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) := by positivity
      have hlam_bound : (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (res.iters[j].lamBefore : ℝ) ≤
          (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (extendDecay D_dec ^ j * (lam : ℝ)) :=
        mul_le_mul_of_nonneg_left hit.2.1 hcc_nn
      linarith
    have hsum_le : ∑ j ∈ Finset.range k,
          (if hj : j < k then (res.iters[j].detSteps : ℝ) else 0) ≤
        ∑ j ∈ Finset.range k,
          ((2 * (cuf.constCuf : ℝ) + 3) * (m : ℝ) +
            (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (extendDecay D_dec ^ j * (lam : ℝ))) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_le
    have hgeom_eq : ∑ j ∈ Finset.range k,
          (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (extendDecay D_dec ^ j * (lam : ℝ)) =
        (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (lam : ℝ) *
          ∑ j ∈ Finset.range k, extendDecay D_dec ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hgeom_eq] at hsum_le
    have hgeom := geom_sum_extendDecay_le hD_ge2 k
    have hk_le : (k : ℝ) ≤ (extendToMaxIters D_dec lam lam0 : ℝ) := by exact_mod_cast hnum_le
    unfold extendToDetBound
    have hconst_nn : (0 : ℝ) ≤ (2 * (cuf.constCuf : ℝ) + 3) * (m : ℝ) := by positivity
    have hcdl_nn : (0 : ℝ) ≤ (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (lam : ℝ) := by positivity
    have hpart1 : (k : ℝ) * ((2 * (cuf.constCuf : ℝ) + 3) * (m : ℝ)) ≤
        (2 * (cuf.constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0 : ℝ) * (m : ℝ) := by
      have := mul_le_mul_of_nonneg_right hk_le hconst_nn
      linarith
    have hpart2 : (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (lam : ℝ) *
          (∑ j ∈ Finset.range k, extendDecay D_dec ^ j) ≤
        (D_dec : ℝ) * (cuf.constCuf : ℝ) * (G.maxDeg : ℝ) * (lam : ℝ) := by
      have := mul_le_mul_of_nonneg_left hgeom hcdl_nn
      linarith
    linarith
  refine ⟨hloop.1, hloop.2.1, hloop.2.2.1, hnum_le, hle_case, hlt_case, ?_⟩
  intro j hj
  have hit := hloop.2.2.2.2 j hj
  exact ⟨hit.1, hit.2.1, hit.2.2.1, hit.2.2.2.2.1, hit.2.2.2.2.2⟩

end MultiExtendToModel

/-! ### Multigraph Lemma 10.2 expected runtime and tail bound (union bound over Lemma 10.1) -/

/-- **Multigraph Lemma 10.2 expected runtime (`logn.tex:75-77`, `vizing-for-multi.tex:111`):**
if each of the at most `L_max = extendToMaxIters D_dec λ λ₀` calls to multigraph `Color-U-Fans`
has expected runtime at most `C_uf · m` (as proved in `EdgeGraph.lemma_10_1_multi_exact` with
`C_uf = 6250`), then the expected total runtime of multigraph `Extend-To` is at most
`T₀ = extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0 ≤ C_ext · (m (log(λ/λ₀) + 1) + Δ λ)`. -/
theorem lemma_10_2_multi_expect
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hD : 2 ≤ D_dec) (h0 : 1 ≤ lam0) (hle : lam0 ≤ lam)
    {R : ℕ → Ω → ℝ≥0∞}
    (hR_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[m₀] (R j))
    (hR_exp : ∀ j < extendToMaxIters D_dec lam lam0,
      ∫⁻ ω, R j ω ∂μ ≤ ENNReal.ofReal ((constUf : ℝ) * (m : ℝ))) :
    let L := extendToMaxIters D_dec lam lam0
    let D := extendToDetBound D_dec constCuf m Δ lam lam0
    let T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConstGen cufDenom D_dec constCuf constUf
    ∫⁻ ω, (ENNReal.ofReal D + ∑ j ∈ Finset.range L, R j ω) ∂μ ≤ ENNReal.ofReal T₀ ∧
    T₀ ≤ (Cext : ℝ) * ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ)) := by
  intro L D T₀ Cext
  refine ⟨?_, extendToT0Gen_le_linear_log hD h0 hle⟩
  have hD_nn : 0 ≤ D := by unfold D extendToDetBound; positivity
  have hT_nn : 0 ≤ (constUf : ℝ) * (m : ℝ) := by positivity
  have hsum_meas : Measurable[m₀] (fun ω => ∑ j ∈ Finset.range L, R j ω) :=
    Finset.measurable_sum (Finset.range L) fun j hj => hR_meas j (Finset.mem_range.mp hj)
  have hadd : ∫⁻ ω, (ENNReal.ofReal D + ∑ j ∈ Finset.range L, R j ω) ∂μ =
      ENNReal.ofReal D + ∫⁻ ω, (∑ j ∈ Finset.range L, R j ω) ∂μ := by
    rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one]
  have hsum_int : ∫⁻ ω, (∑ j ∈ Finset.range L, R j ω) ∂μ =
      ∑ j ∈ Finset.range L, ∫⁻ ω, R j ω ∂μ :=
    lintegral_finsetSum (Finset.range L) fun j hj => hR_meas j (Finset.mem_range.mp hj)
  have hsum_le : ∑ j ∈ Finset.range L, ∫⁻ ω, R j ω ∂μ ≤
      ENNReal.ofReal ((L : ℝ) * ((constUf : ℝ) * (m : ℝ))) := by
    calc ∑ j ∈ Finset.range L, ∫⁻ ω, R j ω ∂μ
        ≤ ∑ _j ∈ Finset.range L, ENNReal.ofReal ((constUf : ℝ) * (m : ℝ)) :=
          Finset.sum_le_sum fun j hj => hR_exp j (Finset.mem_range.mp hj)
      _ = (L : ℝ≥0∞) * ENNReal.ofReal ((constUf : ℝ) * (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ENNReal.ofReal ((L : ℝ) * ((constUf : ℝ) * (m : ℝ))) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg L), ENNReal.ofReal_natCast]
  calc ∫⁻ ω, (ENNReal.ofReal D + ∑ j ∈ Finset.range L, R j ω) ∂μ
      = ENNReal.ofReal D + ∑ j ∈ Finset.range L, ∫⁻ ω, R j ω ∂μ := by rw [hadd, hsum_int]
    _ ≤ ENNReal.ofReal D + ENNReal.ofReal ((L : ℝ) * ((constUf : ℝ) * (m : ℝ))) := by gcongr
    _ = ENNReal.ofReal (D + (L : ℝ) * ((constUf : ℝ) * (m : ℝ))) :=
        (ENNReal.ofReal_add hD_nn (by positivity)).symm
    _ ≤ ENNReal.ofReal T₀ := ENNReal.ofReal_le_ofReal (extendToGen_expect_le ..)

/-- **Multigraph Lemma 10.2 tail bound (`logn.tex:64-91`, `vizing-for-multi.tex:111`)** via the
paper's union bound over the calls of multigraph Lemma 10.1 (`lemma_10_2_tail_gen`).

For any `Construct-U-Fans` denominator `cufDenom ≥ 1` (Lemma A.7), decay denominator `D_dec ≥ 2`,
and `Color-U-Fans` linear constant `constUf ≥ 1` (e.g. `constUf = 6250` from
`EdgeGraph.lemma_10_1_multi_exact`), gives:
1. `Pr[D_tot + ∑_{j < L_max} R_j ≥ (1 + δ) · 2 T₀] ≤ exp(-δ λ₀ / 200)` for every `δ > 0`;
2. `T₀ ≤ C_ext · (m · (log(λ / λ₀) + 1) + Δ · λ)`. -/
theorem lemma_10_2_multi_tail
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure[m₀] Ω} [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m₀)
    {cufDenom D_dec constCuf constUf m Δ lam lam0 : ℕ}
    (hcd : 1 ≤ cufDenom) (hD : 2 ≤ D_dec) (hcu : 1 ≤ constUf) (hm : 1 ≤ m)
    (h0 : 1 ≤ lam0) (hlt : lam0 < lam)
    {lamSeq : ℕ → Ω → ℕ} {R : ℕ → Ω → ℝ}
    (hlam_meas : ∀ j < extendToMaxIters D_dec lam lam0, Measurable[ℱ j] (lamSeq j))
    (hlam_0 : ∀ ω, lamSeq 0 ω ≤ lam)
    (hlam_mono : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq (j + 1) ω ≤ lamSeq j ω)
    (hlam_decay : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω,
      lam0 < lamSeq j ω → (lamSeq (j + 1) ω : ℝ) ≤ extendDecay D_dec * (lamSeq j ω : ℝ))
    (hR_zero : ∀ j < extendToMaxIters D_dec lam lam0, ∀ ω, lamSeq j ω ≤ lam0 → R j ω = 0)
    (hR_tail : ∀ j < extendToMaxIters D_dec lam lam0, ∀ L_lo : ℝ, 0 ≤ L_lo →
      ∀ δ' > 0, ∀ A, MeasurableSet[ℱ j] A →
      (∀ ω ∈ A, L_lo ≤ (lamSeq j ω : ℝ)) →
      μ.real (A ∩ {ω | (1 + δ') * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ R j ω}) ≤
        μ.real A * Real.exp (-(δ' * L_lo / ((100 * cufDenom : ℕ) : ℝ))))
    {δ : ℝ} (hδ : 0 < δ) :
    let T₀ := extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0
    let Cext := extendToConstGen cufDenom D_dec constCuf constUf
    μ.real {ω | (1 + δ) * (2 * T₀) ≤
        extendToDetBound D_dec constCuf m Δ lam lam0 +
          ∑ j ∈ Finset.range (extendToMaxIters D_dec lam lam0), R j ω} ≤
      Real.exp (-(δ * (lam0 : ℝ) / 200)) ∧
    T₀ ≤ (Cext : ℝ) * ((m : ℝ) * (Real.log ((lam : ℝ) / (lam0 : ℝ)) + 1) + (Δ : ℝ) * (lam : ℝ)) :=
  ⟨lemma_10_2_tail_gen ℱ hcd hD hcu hm h0 hlt hlam_meas hlam_0 hlam_mono hlam_decay hR_zero
    hR_tail hδ, extendToT0Gen_le_linear_log hD h0 hlt.le⟩

end Vizing
