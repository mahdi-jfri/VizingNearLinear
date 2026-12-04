module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Log
public import Vizing.Bipartite.ForAndTotal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma 3.2: single-run Markov bound and multi-copy high-probability amplification

This file proves **Lemma 3.2** (`lem:main:bipartite`, Section 3 of `bipartite.tex`) from
Lemma 3.8 (`Vizing/Bipartite/ForAndTotal.lean`):

* `singleWhileBudget m Δ := 68 * m / Δ + 1` and horizon `singleWhileHorizon m Δ := singleWhileBudget m Δ + 1`.
* `lemma_3_2_singleRun`: by Markov's inequality on `Fin (B + 1) → U` and Lemma 3.8, at least half
  of all draw sequences of length `B + 1` terminate the **while** loop within `B` steps, finish
  Algorithm 1 in at most `76 * m / Δ` total model steps, and extend `χ₀` to a subset of `U` of
  size at least `max(1, ⌈λ / (20Δ)⌉)`.
* `exists_bipartiteExtension_good_run`: since the good set has positive size, a succeeding run
  exists for every bipartite graph and nonempty uncolored matching `U`.
* `bipartiteExtensionCopies`: models running `r` independent copies of Algorithm 1 in parallel
  (each with while-loop step budget `B`) and returning the coloring of whichever successful copy
  finishes first (fewest `totalSteps`, breaking ties by smallest index), terminating the rest at
  that point and charging `r` times its steps across all `r` copies.
* `lemma_3_2_copies`: the failure fraction over `r` independent copies is at most `(1 / 2) ^ r`
  (success fraction at least `1 - (1 / 2) ^ r`), with total work across all `r` copies at most
  `76 * r * (m / Δ)`.
* `lemma_3_2`: setting `r = d * (Nat.log 2 (max n 2) + 1)` gives success fraction at least
  `1 - (max n 2)^{-d}` for every constant `d` in at most `76 * d * (log₂(max n 2) + 1) * (m / Δ)`
  model steps (`Õ(m / Δ)`).
-/

@[expose] public section

namespace Vizing

namespace Bipartite

open EdgeGraph

variable {V E : Type*}

/-! ### Single-run Markov budget and success set -/

/-- While-loop step cutoff for a single copy of Algorithm 1: `B = ⌊68 m / Δ⌋ + 1`, strictly above
twice the expected while-loop cost `34 m / Δ` of Lemma 3.8. -/
def singleWhileBudget (m Δ : ℕ) : ℕ :=
  68 * m / Δ + 1

/-- Draw horizon `B + 1`: any run using at most `B` while-loop steps must terminate within `B + 1`
iterations (by `whileRun_steps_ge_of_not_terminated`). -/
def singleWhileHorizon (m Δ : ℕ) : ℕ :=
  singleWhileBudget m Δ + 1

/-- A single draw sequence `seq : Fin (B + 1) → U` succeeds within budget `B` if its **while**
loop uses at most `B` steps (which implies termination). -/
noncomputable def singleRunSucceeds [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (Δ : ℕ)
    (ch : BipExtChoices G Δ) (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ)
    (seq : Fin (singleWhileHorizon G.edges.card Δ) → U) : Bool :=
  decide ((whileRun G Δ ch U (singleWhileHorizon G.edges.card Δ) (initState χ₀ α β)
    (fun i => (seq i).1)).2.1 ≤ singleWhileBudget G.edges.card Δ)

/-- **Single-run guarantee for Lemma 3.2**: for `B = ⌊68m / Δ⌋ + 1` and horizon `t = B + 1`:
1. At least half of all draw sequences `seq : Fin (B + 1) → U` satisfy `singleRunSucceeds = true`
   (failure count `2 * |fail| ≤ |U|^(B + 1)`, success fraction `≥ 1 / 2`).
2. Every succeeding sequence terminates Algorithm 1 with total model steps `Δ * totalSteps ≤ 76 * m`
   and extends `χ₀` to `newlyColored ⊆ U` with `U.card ≤ 20 * Δ * newlyColored.card` and
   `1 ≤ newlyColored.card`. -/
theorem lemma_3_2_singleRun [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) :
    let t := singleWhileHorizon G.edges.card Δ
    let failSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
      singleRunSucceeds G Δ ch U χ₀ α β seq = false
    let succSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
      singleRunSucceeds G Δ ch U χ₀ α β seq = true
    -- (1) Failure count ≤ half, success count ≥ half
    2 * failSet.card ≤ U.card ^ t ∧
    U.card ^ t ≤ 2 * succSet.card ∧
    (1 / 2 : ℝ) ≤ (succSet.card : ℝ) / (U.card : ℝ) ^ t ∧
    -- (2) Every succeeding run is correct, extends to `Ω(λ/Δ)` edges, and takes `≤ 76m/Δ` steps
    ∀ seq : Fin t → U, singleRunSucceeds G Δ ch U χ₀ α β seq = true →
      let out := bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)
      out.terminated = true ∧
      G.IsPartialColoring Δ out.χ ∧
      G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
      out.newlyColored ⊆ U ∧
      U.card ≤ 20 * Δ * out.newlyColored.card ∧
      1 ≤ out.newlyColored.card ∧
      Δ * out.totalSteps ≤ 76 * G.edges.card := by
  set B := singleWhileBudget G.edges.card Δ
  set t := singleWhileHorizon G.edges.card Δ
  set failSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
    singleRunSucceeds G Δ ch U χ₀ α β seq = false
  set succSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
    singleRunSucceeds G Δ ch U χ₀ α β seq = true
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have hU_posR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
  have hpow_posR : (0 : ℝ) < (U.card : ℝ) ^ t := pow_pos hU_posR t
  -- Bound `68 * m < Δ * B` and `Δ * B ≤ 69 * m`.
  have hB_gt : 68 * G.edges.card < Δ * B := by
    unfold B singleWhileBudget
    have hmod := Nat.div_add_mod (68 * G.edges.card) Δ
    have hlt := Nat.mod_lt (68 * G.edges.card) hΔ_pos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hB_le : Δ * B ≤ 69 * G.edges.card := by
    unfold B singleWhileBudget
    have hle := Nat.mul_div_le (68 * G.edges.card) Δ
    rw [Nat.mul_add, Nat.mul_one]
    omega
  -- Finite Markov's inequality on `Fin t → U`
  have hfail_card_R : (failSet.card : ℝ) * (B : ℝ) ≤
      (34 * ((G.edges.card : ℝ) / (Δ : ℝ))) * (U.card : ℝ) ^ t := by
    have hmarkov : (failSet.card : ℝ) * (B : ℝ) ≤
        ∑ seq : Fin t → U, ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ) := by
      calc (failSet.card : ℝ) * (B : ℝ)
          = ∑ _seq ∈ failSet, (B : ℝ) := by simp
        _ ≤ ∑ seq ∈ failSet,
              ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ) := by
            refine Finset.sum_le_sum fun seq hseq => ?_
            have hf := (Finset.mem_filter.mp hseq).2
            unfold singleRunSucceeds at hf
            have hgt : B < (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 := by
              have hnot : ¬ ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 ≤ B) :=
                of_decide_eq_false hf
              omega
            exact_mod_cast le_of_lt hgt
        _ ≤ ∑ seq : Fin t → U,
              ((whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hbridge := whileExpCost_mul_pow_eq_sum G Δ ch hU_pos t (initState χ₀ α β)
    have hexp := lemma_3_8_whileExpCost (ch := ch) hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc t
    have hmul := mul_le_mul_of_nonneg_right hexp (le_of_lt hpow_posR)
    linarith
  have h68_lt_B : 68 * ((G.edges.card : ℝ) / (Δ : ℝ)) < (B : ℝ) := by
    rw [mul_div_assoc', div_lt_iff₀ hΔ_posR]
    have hcast : (68 * G.edges.card : ℝ) < (Δ * B : ℝ) := by exact_mod_cast hB_gt
    linarith
  have h2fail_R : 2 * (failSet.card : ℝ) ≤ (U.card : ℝ) ^ t := by
    have h1 : (2 * (failSet.card : ℝ)) * (B : ℝ) ≤
        (68 * ((G.edges.card : ℝ) / (Δ : ℝ))) * (U.card : ℝ) ^ t := by linarith
    have h2 : (68 * ((G.edges.card : ℝ) / (Δ : ℝ))) * (U.card : ℝ) ^ t ≤
        (B : ℝ) * (U.card : ℝ) ^ t :=
      mul_le_mul_of_nonneg_right (le_of_lt h68_lt_B) (le_of_lt hpow_posR)
    have h3 : (2 * (failSet.card : ℝ)) * (B : ℝ) ≤ ((U.card : ℝ) ^ t) * (B : ℝ) := by linarith
    exact le_of_mul_le_mul_right h3 hB_posR
  have h2fail : 2 * failSet.card ≤ U.card ^ t := by exact_mod_cast h2fail_R
  have hpart : succSet.card + failSet.card = U.card ^ t := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin t → U)))
      (p := fun seq => singleRunSucceeds G Δ ch U χ₀ α β seq = true)
    have huniv : (Finset.univ : Finset (Fin t → U)).card = U.card ^ t := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    simpa only [Bool.not_eq_true, huniv] using h
  have h2succ : U.card ^ t ≤ 2 * succSet.card := by omega
  have hhalf : (1 / 2 : ℝ) ≤ (succSet.card : ℝ) / (U.card : ℝ) ^ t := by
    rw [le_div_iff₀ hpow_posR]
    have hcast : ((U.card : ℝ) ^ t) ≤ 2 * (succSet.card : ℝ) := by exact_mod_cast h2succ
    linarith
  -- (2) Guarantees for every succeeding sequence
  have hsucc_props : ∀ seq : Fin t → U, singleRunSucceeds G Δ ch U χ₀ α β seq = true →
      let out := bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)
      out.terminated = true ∧
      G.IsPartialColoring Δ out.χ ∧
      G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
      out.newlyColored ⊆ U ∧
      U.card ≤ 20 * Δ * out.newlyColored.card ∧
      1 ≤ out.newlyColored.card ∧
      Δ * out.totalSteps ≤ 76 * G.edges.card := by
    intro seq hok
    have hw_le : (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 ≤ B :=
      of_decide_eq_true hok
    have hterm : (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.2 = true := by
      by_contra hnt
      have hfalse : (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.2 = false := by
        cases h : (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.2
        · rfl
        · exact absurd h hnt
      have hge := whileRun_steps_ge_of_not_terminated G Δ ch U t (initState χ₀ α β)
        (fun i => (seq i).1) hfalse
      have ht_eq : t = B + 1 := rfl
      omega
    have h38 := lemma_3_8 (ch := ch) hbip hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc t
    have hfor := h38.1 seq
    have hcorr := h38.2.1 seq hterm
    refine ⟨hterm, hcorr.1, hcorr.2.1, hcorr.2.2.1, hcorr.2.2.2.1, hcorr.2.2.2.2, ?_⟩
    have htot : (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).totalSteps =
        1 + (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 +
          (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seq i).1)).forSteps := by
      unfold bipartiteExtensionRun; dsimp only; omega
    have hmul_w : Δ * (whileRun G Δ ch U t (initState χ₀ α β) (fun i => (seq i).1)).2.1 ≤
        69 * G.edges.card := le_trans (Nat.mul_le_mul_left Δ hw_le) hB_le
    rw [htot, Nat.mul_add, Nat.mul_add, Nat.mul_one]
    omega
  exact ⟨h2fail, h2succ, hhalf, hsucc_props⟩

/-- **Existence of a succeeding run of Algorithm 1**: for every bipartite graph `G` with `2 ≤ Δ`,
partial `Δ`-coloring `χ₀`, and nonempty uncolored matching `U`, there exists a draw sequence for
which Algorithm 1 terminates within `76m / Δ` steps and extends `χ₀` to `≥ max(1, ⌈λ/(20Δ)⌉)`
edges of `U`. -/
theorem exists_bipartiteExtension_good_run [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} (ch : BipExtChoices G Δ) {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) :
    ∃ χ' : E → Option ℕ, ∃ S : Finset E,
      G.IsPartialColoring Δ χ' ∧
      G.ExtendsTo Δ χ₀ χ' S ∧
      S ⊆ U ∧
      U.card ≤ 20 * Δ * S.card ∧
      1 ≤ S.card := by
  have hsingle := lemma_3_2_singleRun (ch := ch) hbip hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc
  have hpow_pos : 0 < U.card ^ singleWhileHorizon G.edges.card Δ := pow_pos hU_pos _
  have hsucc_pos : 0 < ((Finset.univ : Finset (Fin (singleWhileHorizon G.edges.card Δ) → U)).filter
      fun seq => singleRunSucceeds G Δ ch U χ₀ α β seq = true).card := by
    have h2 := hsingle.2.1
    omega
  obtain ⟨seq, hseq⟩ := Finset.card_pos.mp hsucc_pos
  have hok := (Finset.mem_filter.mp hseq).2
  have hp := hsingle.2.2.2 seq hok
  set out := bipartiteExtensionRun G Δ ch U χ₀ α β (singleWhileHorizon G.edges.card Δ)
    (fun i => (seq i).1)
  exact ⟨out.χ, out.newlyColored, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩

/-! ### Multi-copy amplification and Lemma 3.2 -/

/-- Output of running `r` independent copies of Algorithm 1 (`bipartiteExtensionCopies`). -/
structure BipExtCopiesOut (E : Type*) where
  χ : E → Option ℕ
  newlyColored : Finset E
  succeeded : Bool
  totalSteps : ℕ

/-- Among the indices `j : Fin r` with `ok j = true`, return the one minimizing `cost j`, breaking
ties by the smallest index `j`. Returns `none` when no index satisfies `ok j = true`. -/
def fastestIndex {r : ℕ} (ok : Fin r → Bool) (cost : Fin r → ℕ) : Option (Fin r) :=
  let succs : Finset (Fin r) := Finset.univ.filter fun j => ok j = true
  if h : succs.Nonempty then
    let minCost : ℕ := (succs.image cost).min' (h.image cost)
    let fastest : Finset (Fin r) := succs.filter fun j => cost j = minCost
    have hfast : fastest.Nonempty := by
      have hmem : minCost ∈ succs.image cost := Finset.min'_mem _ _
      obtain ⟨j, hj, hcost⟩ := Finset.mem_image.mp hmem
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hcost⟩⟩
    some (fastest.min' hfast)
  else
    none

theorem fastestIndex_eq_none_iff {r : ℕ} (ok : Fin r → Bool) (cost : Fin r → ℕ) :
    fastestIndex ok cost = none ↔ ∀ j : Fin r, ok j = false := by
  unfold fastestIndex
  dsimp only
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨j, hj⟩ := h
    have htrue := (Finset.mem_filter.mp hj).2
    intro hall
    have hfalse := hall j
    rw [htrue] at hfalse
    exact absurd hfalse (by decide)
  · simp only [true_iff]
    rw [Finset.not_nonempty_iff_eq_empty] at h
    intro j
    have hnot : j ∉ Finset.univ.filter (fun k : Fin r => ok k = true) := by
      rw [h]; exact Finset.notMem_empty j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    cases hs : ok j
    · rfl
    · exact absurd hs hnot

theorem fastestIndex_eq_some_spec {r : ℕ} {ok : Fin r → Bool} {cost : Fin r → ℕ} {j : Fin r}
    (hj : fastestIndex ok cost = some j) :
    ok j = true ∧
    (∀ k : Fin r, ok k = true → cost j ≤ cost k) ∧
    (∀ k : Fin r, ok k = true → cost k = cost j → j ≤ k) := by
  unfold fastestIndex at hj
  dsimp only at hj
  split_ifs at hj with h
  · have hj_eq := Option.some.inj hj
    have hj_mem := hj_eq ▸ Finset.min'_mem _ _
    have hj_filt := Finset.mem_filter.mp hj_mem
    have hj_ok : ok j = true := (Finset.mem_filter.mp hj_filt.1).2
    have hj_cost : cost j = ((Finset.univ.filter fun k => ok k = true).image cost).min'
        (h.image cost) := hj_filt.2
    refine ⟨hj_ok, ?_, ?_⟩
    · intro k hk
      have hk_mem : k ∈ Finset.univ.filter (fun i => ok i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hj_cost]
      exact Finset.min'_le _ (cost k) (Finset.mem_image.mpr ⟨k, hk_mem, rfl⟩)
    · intro k hk hkeq
      have hk_mem : k ∈ Finset.univ.filter (fun i => ok i = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      have hk_fast : k ∈ (Finset.univ.filter fun i => ok i = true).filter
          (fun i => cost i = ((Finset.univ.filter fun l => ok l = true).image cost).min'
            (h.image cost)) :=
        Finset.mem_filter.mpr ⟨hk_mem, hkeq.trans hj_cost⟩
      rw [← hj_eq]
      exact Finset.min'_le _ k hk_fast

/-- Among the copies in `seqs` that succeed within `singleWhileBudget`, select the index
`j : Fin r` whose run finishes in the fewest total model steps (`totalSteps`), breaking ties by
the smallest index `j`. Returns `none` when no copy succeeds within `singleWhileBudget`. -/
noncomputable def fastestSucceedingCopy [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ : ℕ) (ch : BipExtChoices G Δ) (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ) (r : ℕ)
    (seqs : Fin r → (Fin (singleWhileHorizon G.edges.card Δ) → U)) : Option (Fin r) :=
  fastestIndex
    (fun j => singleRunSucceeds G Δ ch U χ₀ α β (seqs j))
    (fun j => (bipartiteExtensionRun G Δ ch U χ₀ α β (singleWhileHorizon G.edges.card Δ)
      (fun i => (seqs j i).1)).totalSteps)

theorem fastestSucceedingCopy_eq_none_iff [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ : ℕ) (ch : BipExtChoices G Δ) (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ) (r : ℕ)
    (seqs : Fin r → (Fin (singleWhileHorizon G.edges.card Δ) → U)) :
    fastestSucceedingCopy G Δ ch U χ₀ α β r seqs = none ↔
      ∀ j : Fin r, singleRunSucceeds G Δ ch U χ₀ α β (seqs j) = false :=
  fastestIndex_eq_none_iff _ _

theorem fastestSucceedingCopy_eq_some_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ} {r : ℕ}
    {seqs : Fin r → (Fin (singleWhileHorizon G.edges.card Δ) → U)} {j : Fin r}
    (hj : fastestSucceedingCopy G Δ ch U χ₀ α β r seqs = some j) :
    let t := singleWhileHorizon G.edges.card Δ
    let stepsOf (k : Fin r) : ℕ :=
      (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seqs k i).1)).totalSteps
    singleRunSucceeds G Δ ch U χ₀ α β (seqs j) = true ∧
    (∀ k : Fin r, singleRunSucceeds G Δ ch U χ₀ α β (seqs k) = true →
      stepsOf j ≤ stepsOf k) ∧
    (∀ k : Fin r, singleRunSucceeds G Δ ch U χ₀ α β (seqs k) = true →
      stepsOf k = stepsOf j → j ≤ k) :=
  fastestIndex_eq_some_spec hj

/-- Run `r` independent copies of Algorithm 1 in parallel, each capped at `singleWhileBudget`
while-loop steps, and return the coloring of whichever successful copy finishes first (fewest
`totalSteps`, breaking ties by smallest index `j : Fin r`), terminating the rest at that point and
charging `r * out.totalSteps` steps across all `r` copies. -/
noncomputable def bipartiteExtensionCopies [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (Δ : ℕ) (ch : BipExtChoices G Δ) (U : Finset E) (χ₀ : E → Option ℕ) (α β : ℕ) (r : ℕ)
    (seqs : Fin r → (Fin (singleWhileHorizon G.edges.card Δ) → U)) : BipExtCopiesOut E :=
  match fastestSucceedingCopy G Δ ch U χ₀ α β r seqs with
  | some j =>
    let out := bipartiteExtensionRun G Δ ch U χ₀ α β (singleWhileHorizon G.edges.card Δ)
      (fun i => (seqs j i).1)
    { χ := out.χ
      newlyColored := out.newlyColored
      succeeded := true
      totalSteps := r * out.totalSteps }
  | none =>
    { χ := χ₀
      newlyColored := ∅
      succeeded := false
      totalSteps := r * (1 + singleWhileBudget G.edges.card Δ) }

/-- **Multi-copy amplification for Lemma 3.2**: running `r` independent copies of Algorithm 1 in
parallel and stopping when the fastest successful copy finishes succeeds on at least a
`1 - (1 / 2) ^ r` fraction of all `r`-tuples of draw sequences; on every succeeding tuple it
extends `χ₀` to `Ω(λ / Δ)` edges of `U` with total work across all `r` copies at most
`76 * r * (m / Δ)` steps (`Δ * totalSteps ≤ 76 * r * m`). -/
theorem lemma_3_2_copies [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (r : ℕ) :
    let t := singleWhileHorizon G.edges.card Δ
    let Ω := Fin r → (Fin t → U)
    let succSet := (Finset.univ : Finset Ω).filter fun seqs =>
      (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true
    -- (1) High success fraction `≥ 1 - (1 / 2) ^ r`
    1 - (1 / 2 : ℝ) ^ r ≤ (succSet.card : ℝ) / (Fintype.card Ω : ℝ) ∧
    -- (2) Every succeeding tuple extends `χ₀` to `Ω(λ/Δ)` edges in `≤ 76 * r * m / Δ` total steps
    ∀ seqs : Ω, (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true →
      let out := bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs
      G.IsPartialColoring Δ out.χ ∧
      G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
      out.newlyColored ⊆ U ∧
      U.card ≤ 20 * Δ * out.newlyColored.card ∧
      1 ≤ out.newlyColored.card ∧
      Δ * out.totalSteps ≤ 76 * r * G.edges.card := by
  classical
  set t := singleWhileHorizon G.edges.card Δ
  set Ω := Fin r → (Fin t → U)
  set failSingle := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
    singleRunSucceeds G Δ ch U χ₀ α β seq = false
  set failAll := (Finset.univ : Finset Ω).filter fun seqs =>
    (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = false
  set succSet := (Finset.univ : Finset Ω).filter fun seqs =>
    (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true
  have hsingle := lemma_3_2_singleRun (ch := ch) hbip hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc
  -- Characterize `failAll` as `{seqs | ∀ j, seqs j ∈ failSingle}` and compute its cardinality.
  have hfailAll_eq : failAll = Fintype.piFinset (fun _ : Fin r => failSingle) := by
    ext seqs
    simp only [failAll, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset,
      failSingle]
    unfold bipartiteExtensionCopies
    rcases hfast : fastestSucceedingCopy G Δ ch U χ₀ α β r seqs with _ | j
    · simp only [true_iff]
      exact (fastestSucceedingCopy_eq_none_iff G Δ ch U χ₀ α β r seqs).mp hfast
    · simp only [Bool.true_eq_false, false_iff]
      have hj_true := (fastestSucceedingCopy_eq_some_spec hfast).1
      intro hall
      have hfj := hall j
      rw [hj_true] at hfj
      exact absurd hfj (by decide)
  have hfailAll_card : failAll.card = failSingle.card ^ r := by
    rw [hfailAll_eq, Fintype.card_piFinset_const]
  have hcard_Ω : Fintype.card Ω = (U.card ^ t) ^ r := by
    simp [Ω, Fintype.card_fin, Fintype.card_coe]
  have h2r_fail : 2 ^ r * failAll.card ≤ Fintype.card Ω := by
    rw [hfailAll_card, hcard_Ω, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left hsingle.1 r
  have hpart : succSet.card + failAll.card = Fintype.card Ω := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω))
      (p := fun seqs => (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true)
    simpa only [Bool.not_eq_true, Finset.card_univ] using h
  have hΩ_pos : 0 < Fintype.card Ω := by
    rw [hcard_Ω]; exact pow_pos (pow_pos hU_pos t) r
  have hΩ_posR : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr hΩ_pos
  have hfrac : 1 - (1 / 2 : ℝ) ^ r ≤ (succSet.card : ℝ) / (Fintype.card Ω : ℝ) := by
    have hfail_le : (failAll.card : ℝ) / (Fintype.card Ω : ℝ) ≤ (1 / 2 : ℝ) ^ r := by
      have hcast : (2 : ℝ) ^ r * (failAll.card : ℝ) ≤ (Fintype.card Ω : ℝ) := by
        exact_mod_cast h2r_fail
      rw [div_le_iff₀ hΩ_posR, one_div, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      linarith
    have hsumR : (succSet.card : ℝ) + (failAll.card : ℝ) = (Fintype.card Ω : ℝ) := by
      exact_mod_cast hpart
    have hdiv : (succSet.card : ℝ) / (Fintype.card Ω : ℝ) =
        1 - (failAll.card : ℝ) / (Fintype.card Ω : ℝ) := by
      field_simp [ne_of_gt hΩ_posR]; linarith
    linarith
  -- (2) Guarantees on every succeeding tuple
  have hsucc_props : ∀ seqs : Ω,
      (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true →
      let out := bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs
      G.IsPartialColoring Δ out.χ ∧
      G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
      out.newlyColored ⊆ U ∧
      U.card ≤ 20 * Δ * out.newlyColored.card ∧
      1 ≤ out.newlyColored.card ∧
      Δ * out.totalSteps ≤ 76 * r * G.edges.card := by
    intro seqs hok
    unfold bipartiteExtensionCopies at hok ⊢
    rcases hfast : fastestSucceedingCopy G Δ ch U χ₀ α β r seqs with _ | j
    · rw [hfast] at hok; simp at hok
    · dsimp only
      have hj_true := (fastestSucceedingCopy_eq_some_spec hfast).1
      have hp := hsingle.2.2.2 (seqs j) hj_true
      refine ⟨hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, ?_⟩
      have hstep := hp.2.2.2.2.2.2
      calc Δ * (r * (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seqs j i).1)).totalSteps)
          = r * (Δ * (bipartiteExtensionRun G Δ ch U χ₀ α β t (fun i => (seqs j i).1)).totalSteps) := by
            ring
        _ ≤ r * (76 * G.edges.card) := Nat.mul_le_mul_left r hstep
        _ = 76 * r * G.edges.card := by ring
  exact ⟨hfrac, hsucc_props⟩

/-- **Lemma 3.2** (Section 3, `lem:main:bipartite`): for every constant `d : ℕ`, running
`r = d * (Nat.log 2 (max n 2) + 1)` independent copies of Algorithm 1 in parallel and keeping the
fastest successful copy succeeds with probability (fraction over the product sample space) at least
`1 - (max n 2)^{-d}`, extending `χ₀` to `Ω(λ / Δ)` edges of `U`
(`U.card ≤ 20 * Δ * newlyColored.card`, `1 ≤ newlyColored.card`) in at most
`76 * d * (Nat.log 2 (max n 2) + 1) * (m / Δ)` model steps (`Õ(m / Δ)`). -/
theorem lemma_3_2 [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {ch : BipExtChoices G Δ} {U : Finset E}
    {χ₀ : E → Option ℕ} {α β : ℕ}
    (hbip : G.toSimpleGraph.IsBipartite)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) (d : ℕ) :
    let n := Fintype.card V
    let r := d * (Nat.log 2 (max n 2) + 1)
    let t := singleWhileHorizon G.edges.card Δ
    let Ω := Fin r → (Fin t → U)
    let succSet := (Finset.univ : Finset Ω).filter fun seqs =>
      (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true
    1 - (((max n 2 : ℕ) : ℝ) ^ d)⁻¹ ≤ (succSet.card : ℝ) / (Fintype.card Ω : ℝ) ∧
    ∀ seqs : Ω, (bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs).succeeded = true →
      let out := bipartiteExtensionCopies G Δ ch U χ₀ α β r seqs
      G.IsPartialColoring Δ out.χ ∧
      G.ExtendsTo Δ χ₀ out.χ out.newlyColored ∧
      out.newlyColored ⊆ U ∧
      U.card ≤ 20 * Δ * out.newlyColored.card ∧
      1 ≤ out.newlyColored.card ∧
      Δ * out.totalSteps ≤ 76 * (d * (Nat.log 2 (max n 2) + 1)) * G.edges.card := by
  set n := Fintype.card V
  set r := d * (Nat.log 2 (max n 2) + 1)
  have hcopies := lemma_3_2_copies (ch := ch) hbip hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc r
  have hpow_nat : (max n 2) ^ d ≤ 2 ^ r := by
    have hlt : max n 2 < 2 ^ (Nat.log 2 (max n 2) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max n 2)
    calc (max n 2) ^ d
        ≤ (2 ^ (Nat.log 2 (max n 2) + 1)) ^ d := Nat.pow_le_pow_left (le_of_lt hlt) d
      _ = 2 ^ ((Nat.log 2 (max n 2) + 1) * d) := (Nat.pow_mul 2 _ d).symm
      _ = 2 ^ r := by rw [Nat.mul_comm]
  have hinv : (1 / 2 : ℝ) ^ r ≤ (((max n 2 : ℕ) : ℝ) ^ d)⁻¹ := by
    have hpos1 : (0 : ℝ) < ((max n 2 : ℕ) : ℝ) ^ d := by positivity
    have hcast : (((max n 2 : ℕ) : ℝ) ^ d) ≤ (2 : ℝ) ^ r := by exact_mod_cast hpow_nat
    rw [one_div, inv_pow]
    exact inv_anti₀ hpos1 hcast
  exact ⟨by linarith [hcopies.1], hcopies.2⟩

end Bipartite

end Vizing
