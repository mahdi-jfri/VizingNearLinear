module

public import Vizing.Final.ExtendToArith
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Model of `Extend-To` (Lemma 10.2, Section 10)

This file formalizes the algorithm `Extend-To(G, χ, λ₀)` of Lemma 10.2 (`logn.tex:64-91`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3) as a Lean model parameterized by
`ConstructUFansAlgo` (Lemma 6.2) and `ColorUFansAlgo` (Lemmas 6.3 and 10.1), operating directly
with `G.maxDeg + 1` colors:

* `ExtendToIterLog` and `ExtendToResult`: per-iteration execution logs and final result of
  `Extend-To`, cleanly separating deterministic steps (`Construct-U-Fans` + u-fan cleanup) from
  per-iteration randomized `Color-U-Fans` steps and `Prime-U-Fans` iteration counts.
* `extendToStep`, `extendToLoop`, `extendTo`: line-by-line model of `Extend-To` following
  `logn.tex:73-74` (repeatedly applying Lemma 6.2 and Lemma 10.1 while more than `λ₀` uncolored
  edges remain).
* `extendToStep_spec`: single-iteration correctness, geometric decrease by
  `1 - 1 / (18 * col.colorDenom)`, deterministic step bound, and `Color-U-Fans` call invariants
  (`|U_fans| ≥ ⌈λ / 18⌉`).
* `lemma_10_2_model`: correctness (proper partial `(G.maxDeg + 1)`-edge coloring with at most `λ₀`
  uncolored edges), exact iteration cap `numIters ≤ extendToMaxIters (18 * col.colorDenom) λ λ₀`,
  deterministic step bound `detSteps ≤ extendToDetBound`, consecutive per-iteration geometric
  decay, and per-iteration `Color-U-Fans` bounds ready for `lemma_10_2_tail`.
-/

@[expose] public section

open Real Finset
open scoped BigOperators

namespace Vizing

/-! ### Execution logs and model of `Extend-To` -/

/-- Execution log of one active iteration of `Extend-To`. -/
structure ExtendToIterLog where
  lamBefore : ℕ
  detSteps : ℕ
  calledColor : Bool
  ufanCard : ℕ
  primeIters : ℕ
  randSteps : ℕ

/-- Result of running `Extend-To(G, χ, λ₀)`. -/
structure ExtendToResult (E : Type*) where
  coloring : E → Option ℕ
  iters : List ExtendToIterLog

namespace ExtendToResult

variable {E : Type*}

/-- Number of active `while`-loop iterations executed. -/
def numIters (r : ExtendToResult E) : ℕ := r.iters.length

/-- Total deterministic steps (`1` when `0` iterations run, else the sum of per-iteration
deterministic steps). -/
def detSteps (r : ExtendToResult E) : ℕ :=
  if r.iters.isEmpty then 1 else (r.iters.map (·.detSteps)).sum

/-- Total randomized `Color-U-Fans` steps across all iterations. -/
def randSteps (r : ExtendToResult E) : ℕ :=
  (r.iters.map (·.randSteps)).sum

/-- Total model steps of `Extend-To`. -/
def totalSteps (r : ExtendToResult E) : ℕ :=
  r.detSteps + r.randSteps

end ExtendToResult

section ExtendToModel

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

/-- One active iteration of `Extend-To` (`logn.tex:73-74`):
1. Run `Construct-U-Fans(G, χ)` (Lemma 6.2) to get `(χ₁, U_fans, s_cuf)`.
2. If net newly colored edges `ψ_c < ⌈λ / 18⌉`, run `Color-U-Fans(G, χ₁, U_fans, choice)`
   (Lemma 10.1).
3. Clear `U_fans` in `|U_fans| + 1` steps. -/
def extendToStep (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (G : EdgeGraph V E) (χ : E → Option ℕ) (choice : col.Choice) :
    (E → Option ℕ) × ExtendToIterLog :=
  let lam := (G.uncolored χ).card
  let cufRes := cuf.run G χ
  let χ₁ := cufRes.1
  let U := cufRes.2.1
  let sCuf := cufRes.2.2
  let ψc := lam - (G.uncolored χ₁).card
  let sDet := sCuf + U.card + 1
  if ψc < ceilDiv lam 18 then
    let colRes := col.run G χ₁ U choice
    (colRes.1, ⟨lam, sDet, true, U.card, colRes.2.1, colRes.2.2⟩)
  else
    (χ₁, ⟨lam, sDet, false, 0, 0, 0⟩)

/-- Fuelled `while`-loop of `Extend-To` starting at iteration index `idx`. -/
def extendToLoop (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (G : EdgeGraph V E) (lam0 : ℕ) :
    ℕ → ℕ → (E → Option ℕ) → ExtendToResult E
  | 0, _, χ => ⟨χ, []⟩
  | fuel + 1, idx, χ =>
    if (G.uncolored χ).card ≤ lam0 then
      ⟨χ, []⟩
    else
      let step := extendToStep cuf col G χ (choices idx)
      let rest := extendToLoop cuf col choices G lam0 fuel (idx + 1) step.1
      ⟨rest.coloring, step.2 :: rest.iters⟩

/-- **Lean model of `Extend-To(G, χ, λ₀)` (Lemma 10.2, Section 10).**
Runs `extendToLoop` with fuel `(G.uncolored χ).card` (proved below to be strictly more than the
maximum number of active iterations `extendToMaxIters (18 * col.colorDenom) λ λ₀`). -/
def extendTo (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) (G : EdgeGraph V E) (χ : E → Option ℕ) (lam0 : ℕ) :
    ExtendToResult E :=
  extendToLoop cuf col choices G lam0 (G.uncolored χ).card 0 χ

/-! ### Single-iteration analysis (`extendToStep_spec`) -/

/-- Real-number form of the decay inequality:
`λ' ≤ λ - ⌈λ / D_dec⌉ → (λ' : ℝ) ≤ extendDecay D_dec * λ`. -/
private lemma decay_real_of_sub_ceilDiv {D_dec lam lam' : ℕ} (hD : 2 ≤ D_dec)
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

/-- Specification of one active iteration `extendToStep`. -/
theorem extendToStep_spec (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    (hlam_pos : 1 ≤ (G.uncolored χ).card) (choice : col.Choice) :
    let step := extendToStep cuf col G χ choice
    let χ' := step.1
    let log := step.2
    let lam := (G.uncolored χ).card
    let lam' := (G.uncolored χ').card
    let m := G.edges.card
    let D_dec := 18 * col.colorDenom
    G.IsPartialColoring (G.maxDeg + 1) χ' ∧
    log.lamBefore = lam ∧
    lam' ≤ lam - ceilDiv lam D_dec ∧
    (lam' : ℝ) ≤ extendDecay D_dec * (lam : ℝ) ∧
    lam' < lam ∧
    log.detSteps ≤ (2 * cuf.constCuf + 3) * m + cuf.constCuf * G.maxDeg * lam ∧
    (log.calledColor = true →
      ceilDiv lam 18 ≤ log.ufanCard ∧
      1 ≤ log.ufanCard ∧
      2 * log.ufanCard ≤ m ∧
      2 ≤ G.maxDeg ∧
      log.ufanCard * log.randSteps ≤
        log.ufanCard * (col.constAct * m) + log.primeIters * (col.constIter * m)) ∧
    (log.calledColor = false → log.randSteps = 0 ∧ log.primeIters = 0) := by
  set lam := (G.uncolored χ).card
  set m := G.edges.card
  set D_dec := 18 * col.colorDenom
  have hD_ge2 : 2 ≤ D_dec := by
    have := col.colorDenom_pos; unfold D_dec; omega
  have hm_ge_lam : lam ≤ m := G.card_uncolored_le_card_edges χ
  have hm_pos : 1 ≤ m := le_trans hlam_pos hm_ge_lam
  have hcuf := cuf.spec G χ hsimp hχ
  set cufRes := cuf.run G χ
  set χ₁ := cufRes.1
  set U := cufRes.2.1
  set sCuf := cufRes.2.2
  have hχ₁_col : G.IsPartialColoring (G.maxDeg + 1) χ₁ := hcuf.1
  have hlam₁_le : (G.uncolored χ₁).card ≤ lam := hcuf.2.1
  have hU_sep : G.IsSeparable (G.maxDeg + 1) χ₁ U := hcuf.2.2.1
  have hU_fans : IsUFanOnly U := hcuf.2.2.2.1
  have hU_or : ceilDiv lam 18 ≤ lam - (G.uncolored χ₁).card ∨ ceilDiv lam 18 ≤ U.card :=
    hcuf.2.2.2.2.1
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
  dsimp only [extendToStep]
  split_ifs with hcond
  · -- Outcome 2: `Color-U-Fans` runs on `U` with `|U| ≥ ⌈lam / 18⌉`
    change lam - (G.uncolored χ₁).card < ceilDiv lam 18 at hcond
    have hU_ge : ceilDiv lam 18 ≤ U.card := by
      rcases hU_or with h1 | h2
      · omega
      · exact h2
    have hU_pos : 1 ≤ U.card := le_trans (ceilDiv_pos hlam_pos (by omega)) hU_ge
    have hΔ_ge2 : 2 ≤ G.maxDeg :=
      two_le_maxDeg_of_separable_fans_nonempty hU_sep hU_fans (Finset.card_pos.mp hU_pos)
    have hcol := col.spec G χ₁ U choice hsimp hχ₁_col hU_sep hU_fans hU_pos
    set colRes := col.run G χ₁ U choice
    obtain ⟨C, hC_sub, hext, hC_card⟩ := hcol.1
    have hcard_unc := card_uncolored_add_le_of_extendsTo hC_sub hext
    have hdrop_ceil : ceilDiv lam D_dec ≤ (G.uncolored χ₁).card - (G.uncolored colRes.1).card := by
      have h1 : ceilDiv lam D_dec = ceilDiv (ceilDiv lam 18) col.colorDenom :=
        (ceilDiv_ceilDiv lam (b := 18) (c := col.colorDenom) (by omega) col.colorDenom_pos).symm
      rw [h1]
      have h2 : ceilDiv (ceilDiv lam 18) col.colorDenom ≤ C.card :=
        le_trans (ceilDiv_mono_left hU_ge) hC_card
      omega
    have hlam'_le : (G.uncolored colRes.1).card ≤ lam - ceilDiv lam D_dec := by omega
    dsimp only
    refine ⟨hext.1, rfl, hlam'_le, decay_real_of_sub_ceilDiv hD_ge2 hlam'_le,
      lt_of_le_of_lt hlam'_le (by omega), hsDet_le, ?_, ?_⟩
    · intro _
      exact ⟨hU_ge, hU_pos, h2U_le_m, hΔ_ge2, hcol.2⟩
    · intro hf; cases hf
  · -- Outcome 1: `Construct-U-Fans` alone colored at least `⌈lam / 18⌉` edges
    change ¬ (lam - (G.uncolored χ₁).card < ceilDiv lam 18) at hcond
    have hdrop18 : ceilDiv lam 18 ≤ lam - (G.uncolored χ₁).card := by omega
    have hdropD : ceilDiv lam D_dec ≤ ceilDiv lam 18 := by
      rw [ceilDiv_le_iff (by omega : 1 ≤ D_dec)]
      have h18 := le_mul_ceilDiv (a := lam) (b := 18) (by omega)
      have h1 : 18 * ceilDiv lam 18 ≤ D_dec * ceilDiv lam 18 :=
        Nat.mul_le_mul_right _ (by have := col.colorDenom_pos; unfold D_dec; omega)
      exact le_trans h18 h1
    have hlam'_le : (G.uncolored χ₁).card ≤ lam - ceilDiv lam D_dec := by omega
    dsimp only
    refine ⟨hχ₁_col, rfl, hlam'_le, decay_real_of_sub_ceilDiv hD_ge2 hlam'_le,
      lt_of_le_of_lt hlam'_le (by omega), hsDet_le, ?_, ?_⟩
    · intro ht; cases ht
    · intro _; exact ⟨rfl, rfl⟩

/-! ### Full `Extend-To` loop analysis (`lemma_10_2_model`) -/

/-- Auxiliary induction invariant for `extendToLoop` over `fuel`. -/
private theorem extendToLoop_spec (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) {G : EdgeGraph V E} (hsimp : G.IsSimple) {lam0 : ℕ}
    (h0 : 1 ≤ lam0) :
    ∀ (fuel idx : ℕ) (χ : E → Option ℕ),
      G.IsPartialColoring (G.maxDeg + 1) χ →
      (G.uncolored χ).card ≤ fuel →
      let res := extendToLoop cuf col choices G lam0 fuel idx χ
      let lam := (G.uncolored χ).card
      let m := G.edges.card
      let D_dec := 18 * col.colorDenom
      G.IsPartialColoring (G.maxDeg + 1) res.coloring ∧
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
          ceilDiv res.iters[j].lamBefore 18 ≤ res.iters[j].ufanCard ∧
          1 ≤ res.iters[j].ufanCard ∧
          2 * res.iters[j].ufanCard ≤ m ∧
          2 ≤ G.maxDeg ∧
          res.iters[j].ufanCard * res.iters[j].randSteps ≤
            res.iters[j].ufanCard * (col.constAct * m) +
              res.iters[j].primeIters * (col.constIter * m)) ∧
        (res.iters[j].calledColor = false →
          res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) := by
  intro fuel
  have hD_ge2 : 2 ≤ 18 * col.colorDenom := by have := col.colorDenom_pos; omega
  induction fuel with
  | zero =>
    intro idx χ hχ hfuel
    dsimp only [extendToLoop]
    refine ⟨hχ, by omega, le_rfl, fun h => by simp at h, fun j hj => by simp at hj⟩
  | succ fuel ih =>
    intro idx χ hχ hfuel
    dsimp only [extendToLoop]
    split_ifs with hdone
    · exact ⟨hχ, hdone, le_rfl, fun h => by simp at h, fun j hj => by simp at hj⟩
    · have hlam_gt : lam0 < (G.uncolored χ).card := by omega
      have hlam_pos : 1 ≤ (G.uncolored χ).card := by omega
      have hstep := extendToStep_spec cuf col hsimp hχ hlam_pos (choices idx)
      set step := extendToStep cuf col G χ (choices idx)
      have hfuel' : (G.uncolored step.1).card ≤ fuel := by omega
      have hih := ih (idx + 1) step.1 hstep.1 hfuel'
      set rest := extendToLoop cuf col choices G lam0 fuel (idx + 1) step.1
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
          have hdec_nn : 0 ≤ extendDecay (18 * col.colorDenom) ^ k :=
            pow_nonneg (extendDecay_pos hD_ge2).le k
          calc (rest.iters[k].lamBefore : ℝ)
              ≤ extendDecay (18 * col.colorDenom) ^ k * ((G.uncolored step.1).card : ℝ) := hk.2.1
            _ ≤ extendDecay (18 * col.colorDenom) ^ k *
                  (extendDecay (18 * col.colorDenom) * ((G.uncolored χ).card : ℝ)) :=
                mul_le_mul_of_nonneg_left hstep.2.2.2.1 hdec_nn
            _ = extendDecay (18 * col.colorDenom) ^ (k + 1) * ((G.uncolored χ).card : ℝ) := by
                rw [pow_succ]; ring

/-- **Lemma 10.2 (`Extend-To`, `logn.tex:64-91`) — Model correctness, iteration cap, and step bounds.**

Given a simple graph `G`, a partial `(G.maxDeg + 1)`-edge coloring `χ` with
`λ = |G.uncolored χ|` uncolored edges, and `1 ≤ λ₀` (with `D_dec = 18 * col.colorDenom`):
1. `res.coloring` is a proper partial `(G.maxDeg + 1)`-edge coloring with at most `λ₀` uncolored
   edges (and at most `λ` uncolored edges).
2. The number of executed iterations satisfies `res.numIters ≤ extendToMaxIters D_dec λ λ₀`.
3. If `λ ≤ λ₀`, `0` iterations execute and `res.detSteps = 1`, `res.randSteps = 0`,
   `res.totalSteps = 1`.
4. If `λ₀ < λ`, `(res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg λ λ₀`.
5. Every executed iteration `j < res.numIters` satisfies consecutive geometric decay
   `λ_{j+1} ≤ extendDecay D_dec · λ_j` and, whenever `Color-U-Fans` is invoked, passes a collection
   of at least `⌈λ_j / 18⌉` u-fans satisfying the Lemma 10.1 cost decomposition. -/
theorem lemma_10_2_model (cuf : ConstructUFansAlgo V E) (col : ColorUFansAlgo V E)
    (choices : ℕ → col.Choice) {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring (G.maxDeg + 1) χ)
    {lam0 : ℕ} (h0 : 1 ≤ lam0) :
    let res := extendTo cuf col choices G χ lam0
    let lam := (G.uncolored χ).card
    let m := G.edges.card
    let D_dec := 18 * col.colorDenom
    G.IsPartialColoring (G.maxDeg + 1) res.coloring ∧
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
        ceilDiv res.iters[j].lamBefore 18 ≤ res.iters[j].ufanCard ∧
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
  set D_dec := 18 * col.colorDenom
  have hD_ge2 : 2 ≤ D_dec := by have := col.colorDenom_pos; unfold D_dec; omega
  set res := extendTo cuf col choices G χ lam0
  have hloop := extendToLoop_spec cuf col choices hsimp h0 lam 0 χ hχ le_rfl
  dsimp only at hloop
  change G.IsPartialColoring (G.maxDeg + 1) res.coloring ∧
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
        ceilDiv res.iters[j].lamBefore 18 ≤ res.iters[j].ufanCard ∧
        1 ≤ res.iters[j].ufanCard ∧
        2 * res.iters[j].ufanCard ≤ m ∧
        2 ≤ G.maxDeg ∧
        res.iters[j].ufanCard * res.iters[j].randSteps ≤
          res.iters[j].ufanCard * (col.constAct * m) +
            res.iters[j].primeIters * (col.constIter * m)) ∧
      (res.iters[j].calledColor = false →
        res.iters[j].randSteps = 0 ∧ res.iters[j].primeIters = 0)) at hloop
  -- Helper: `res.numIters ≤ extendToMaxIters D_dec lam lam0`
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
  -- Helper: when `lam ≤ lam0`, `res.iters = []`
  have hle_case : lam ≤ lam0 →
      res.numIters = 0 ∧ res.detSteps = 1 ∧ res.randSteps = 0 ∧ res.totalSteps = 1 := by
    intro hle
    have h0_len : res.numIters = 0 := by
      have := extendToMaxIters_eq_zero_of_le (D_dec := D_dec) hle
      omega
    have hnil : res.iters = [] := List.eq_nil_of_length_eq_zero h0_len
    simp [ExtendToResult.numIters, ExtendToResult.detSteps, ExtendToResult.randSteps,
      ExtendToResult.totalSteps, hnil]
  -- Helper: when `lam0 < lam`, bound `detSteps` by `extendToDetBound`
  have hlt_case : lam0 < lam →
      (res.detSteps : ℝ) ≤ extendToDetBound D_dec cuf.constCuf m G.maxDeg lam lam0 := by
    intro hlt
    have hne : res.iters ≠ [] := by
      cases hlam_eq : (G.uncolored χ).card with
      | zero => omega
      | succ k =>
        have hnot : ¬ (k + 1 ≤ lam0) := by omega
        change (extendToLoop cuf col choices G lam0 (G.uncolored χ).card 0 χ).iters ≠ []
        rw [hlam_eq]
        simp [extendToLoop, hlam_eq, hnot]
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

end ExtendToModel

end Vizing
