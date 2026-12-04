module

public import Mathlib.Basic.Real.Basic
public import Vizing.Bipartite.Lemma32
public import WordRAM.Sep.ProbLoop
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# State-dependent while-loop analysis and `TriP.loop_retry` (`Sec3ProbModel`)

Provides the model-level while-loop Markov bound and the `TriP` batch retry amplification rule
for Lemma 3.2 (`bipartite.tex`):

1. **State-dependent while-loop analysis** (`whileRunGen`, `whileExpCostGen`,
   `lemma_3_8_whileExpCostGen`, `singleRunGen_markov_half`): generalizes
   `Vizing/Bipartite/ForAndTotal.lean`'s `lemma_3_8_whileExpCost` to the setting where the
   missing-color choice `chOf s : BipExtChoices G Δ` may depend on the concrete data-structure
   state `s : S` (as with `bipViewMissingColor`). At the model's `singleWhileBudget m Δ = 68 * m / Δ + 1`
   (`2×` expected while-loop steps), Markov's inequality gives failure fraction `≤ 1 / 2` over
   uniform draws `Fin (singleWhileHorizon m Δ) → U`.
2. **Batch retry amplification** (`TriP.loop_retry`): proves that repeating an independent batch
   with single-batch failure probability `≤ p_fail` at most `b` times in a loop achieves failure
   probability at most `p_fail ^ b`, allowing one program independent of `d` to achieve
   `1 - (max n 2)^{-d}`.
-/

@[expose] public section

namespace Vizing

namespace Sec3

open Vizing.Bipartite EdgeGraph WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### 1. State-dependent while-loop analysis (generalizing Lemma 3.8) -/

section StateDepWhile

variable {V E S : Type*}

/-- Generalized **while** loop of Algorithm 1 where the concrete data-structure state `s : S`
projects to `proj s : BipExtState E`, determines the missing-color choice `chOf s`, and transitions
deterministically via `nextS s e` agreeing with `whileStep` on `proj`. -/
noncomputable def whileRunGen [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (U : Finset E)
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S) :
    (t : ℕ) → S → (Fin t → E) → S × ℕ × Bool
  | 0, s, _ => (s, 0, decide (¬ whileCond U Δ (proj s)))
  | t + 1, s, seq =>
      if whileCond U Δ (proj s) then
        let e := seq 0
        let res := whileStep G Δ (chOf s) (proj s) e
        let s' := nextS s e
        let tail := whileRunGen G Δ U proj chOf nextS t s' (fun i => seq i.succ)
        (tail.1, res.steps + tail.2.1, tail.2.2)
      else
        (s, 0, true)

/-- Exact expected **while**-loop step count from concrete state `s : S` over uniform draws
`Fin t → U`, with state-dependent choices `chOf`. -/
noncomputable def whileExpCostGen [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (U : Finset E)
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S) :
    ℕ → S → ℝ
  | 0, _ => 0
  | t + 1, s =>
      if whileCond U Δ (proj s) then
        (1 / (U.card : ℝ)) * ∑ e ∈ U,
          (((whileStep G Δ (chOf s) (proj s) e).steps : ℝ) +
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e))
      else
        0

theorem whileRunGen_preserves_inv [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    {proj : S → BipExtState E} {chOf : S → BipExtChoices G Δ} {nextS : S → E → S}
    (hnext : ∀ s e, proj (nextS s e) = (whileStep G Δ (chOf s) (proj s) e).state)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hU : G.IsMatching U)
    (hα : α ∈ Finset.Icc 1 Δ) (hβ : β ∈ Finset.Icc 1 Δ) (hαβ : α ≠ β) :
    ∀ (t : ℕ) (s : S) (seq : Fin t → E),
      WhileInv G Δ U χ₀ α β (proj s) → (∀ i, seq i ∈ U) →
      let out := whileRunGen G Δ U proj chOf nextS t s seq
      WhileInv G Δ U χ₀ α β (proj out.1) ∧ (out.2.2 = true → ¬ whileCond U Δ (proj out.1))
  | 0, s, _, hinv, _ => by
    simp only [whileRunGen]
    exact ⟨hinv, fun h => of_decide_eq_true h⟩
  | t + 1, s, seq, hinv, hseq => by
    simp only [whileRunGen]
    split_ifs with hc
    · have hstep := whileStep_preserves_inv (ch := chOf s) hΔ_pos hΔ hU hα hβ hαβ hinv hc (hseq 0)
      have hinv' : WhileInv G Δ U χ₀ α β (proj (nextS s (seq 0))) := by
        rw [hnext]; exact hstep.1
      exact whileRunGen_preserves_inv hnext hΔ_pos hΔ hU hα hβ hαβ t (nextS s (seq 0))
        (fun i => seq i.succ) hinv' (fun i => hseq i.succ)
    · exact ⟨hinv, fun _ => hc⟩

theorem whileRunGen_steps_ge_of_not_terminated [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) (U : Finset E)
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S) :
    ∀ (t : ℕ) (s : S) (seq : Fin t → E),
      (whileRunGen G Δ U proj chOf nextS t s seq).2.2 = false →
      t ≤ (whileRunGen G Δ U proj chOf nextS t s seq).2.1
  | 0, _, _, _ => Nat.zero_le _
  | t + 1, s, seq, hnt => by
    simp only [whileRunGen] at hnt ⊢
    split_ifs at hnt ⊢ with hc
    · have h1 : 1 ≤ (whileStep G Δ (chOf s) (proj s) (seq 0)).steps :=
        whileStep_steps_pos G Δ (chOf s) (proj s) (seq 0)
      have htail := whileRunGen_steps_ge_of_not_terminated G Δ U proj chOf nextS t
        (nextS s (seq 0)) (fun i => seq i.succ) hnt
      dsimp only at htail ⊢
      omega

theorem whileExpCostGen_mul_pow_eq_sum [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (Δ : ℕ) {U : Finset E}
    (proj : S → BipExtState E) (chOf : S → BipExtChoices G Δ) (nextS : S → E → S)
    (hU_pos : 0 < U.card) :
    ∀ (t : ℕ) (s : S),
      whileExpCostGen G Δ U proj chOf nextS t s * (U.card : ℝ) ^ t =
        ∑ seq : Fin t → U, ((whileRunGen G Δ U proj chOf nextS t s (fun i => (seq i).1)).2.1 : ℝ)
  | 0, s => by simp [whileExpCostGen, whileRunGen]
  | t + 1, s => by
    have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
    simp only [whileExpCostGen, whileRunGen]
    split_ifs with hc
    · have hequiv : ∑ seq : Fin (t + 1) → U,
            (((whileStep G Δ (chOf s) (proj s) (seq 0).1).steps +
              (whileRunGen G Δ U proj chOf nextS t (nextS s (seq 0).1)
                (fun i => (seq i.succ).1)).2.1 : ℕ) : ℝ) =
          ∑ p : U × (Fin t → U),
            (((whileStep G Δ (chOf s) (proj s) p.1.1).steps : ℝ) +
              ((whileRunGen G Δ U proj chOf nextS t (nextS s p.1.1)
                (fun i => (p.2 i).1)).2.1 : ℝ)) := by
        refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (t + 1) => U)).symm _ _ fun seq => ?_
        simp [Fin.consEquiv, Fin.tail]
      rw [hequiv, Fintype.sum_prod_type]
      have hinner : ∀ e : U,
          ∑ tail : Fin t → U,
            (((whileStep G Δ (chOf s) (proj s) e.1).steps : ℝ) +
              ((whileRunGen G Δ U proj chOf nextS t (nextS s e.1)
                (fun i => (tail i).1)).2.1 : ℝ)) =
          (((whileStep G Δ (chOf s) (proj s) e.1).steps : ℝ) +
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e.1)) * (U.card : ℝ) ^ t := by
        intro e
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_coe, nsmul_eq_mul,
          ← whileExpCostGen_mul_pow_eq_sum G Δ proj chOf nextS hU_pos t (nextS s e.1)]
        push_cast; ring
      simp_rw [hinner, ← Finset.sum_mul]
      rw [Finset.sum_coe_sort U (f := fun e =>
        ((whileStep G Δ (chOf s) (proj s) e).steps : ℝ) +
          whileExpCostGen G Δ U proj chOf nextS t (nextS s e)), pow_succ']
      field_simp [ne_of_gt hUposR]
    · simp only [zero_mul, Nat.cast_zero, Finset.sum_const_zero]

theorem lemma_3_8_whileExpCostGen_state [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    {proj : S → BipExtState E} {chOf : S → BipExtChoices G Δ} {nextS : S → E → S}
    (hnext : ∀ s e, proj (nextS s e) = (whileStep G Δ (chOf s) (proj s) e).state)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) :
    ∀ (t : ℕ) (s : S), WhileInv G Δ U χ₀ α β (proj s) →
      whileExpCostGen G Δ U proj chOf nextS t s ≤
        2 * ((whileTarget U.card Δ - ((proj s).Φ.card + (proj s).C.card) : ℕ) : ℝ) *
          (17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)))
  | 0, s, _ => by simp only [whileExpCostGen]; positivity
  | t + 1, s, hinv => by
    set B : ℝ := 17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ))
    have hB_nonneg : 0 ≤ B := by positivity
    unfold whileExpCostGen
    by_cases hc : whileCond U Δ (proj s)
    · simp only [hc, ↓reduceIte]
      have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
      have hα := hlc.1; have hβ := hlc.2.1; have hαβ := hlc.2.2.1
      have h35 := lemma_3_5 (ch := chOf s) hΔ_pos hΔ hU hα hβ hαβ hinv hc
      have h36 := (lemma_3_6 (ch := chOf s) hΔ_pos hΔ hΔ_le_m hU hU_pos hlc hinv).2.2.2.2
      have hlt_K : (proj s).Φ.card + (proj s).C.card < whileTarget U.card Δ :=
        (whileCond_iff_lt_whileTarget hΔ_pos (proj s)).mp hc
      set R : ℕ := whileTarget U.card Δ - ((proj s).Φ.card + (proj s).C.card)
      have hR_pos : 1 ≤ R := by omega
      rw [Finset.sum_add_distrib, mul_add]
      have hstep_avg : (1 / (U.card : ℝ)) *
          ∑ e ∈ U, ((whileStep G Δ (chOf s) (proj s) e).steps : ℝ) ≤ B := by
        rw [one_div_mul_eq_div]; exact h36
      have hnext_split :
          ∑ e ∈ U, whileExpCostGen G Δ U proj chOf nextS t (nextS s e) =
          ∑ e ∈ goodEdges G Δ (chOf s) U (proj s),
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e) +
          ∑ e ∈ badEdges G Δ (chOf s) U (proj s),
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e) := by
        unfold goodEdges badEdges
        have h := Finset.sum_filter_add_sum_filter_not U
          (fun e => (whileStep G Δ (chOf s) (proj s) e).succeeded = true)
          (fun e => whileExpCostGen G Δ U proj chOf nextS t (nextS s e))
        simpa only [Bool.not_eq_true] using h.symm
      have hgood_bound :
          ∑ e ∈ goodEdges G Δ (chOf s) U (proj s),
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e) ≤
          ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * ((R : ℝ) - 1) * B) := by
        calc _ ≤ ∑ _e ∈ goodEdges G Δ (chOf s) U (proj s), (2 * ((R : ℝ) - 1) * B) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hf := Finset.mem_filter.mp he
              have hstep := whileStep_preserves_inv (ch := chOf s) hΔ_pos hΔ hU hα hβ hαβ hinv hc hf.1
              have hinv' : WhileInv G Δ U χ₀ α β (proj (nextS s e)) := by
                rw [hnext]; exact hstep.1
              have hih := lemma_3_8_whileExpCostGen_state hnext hΔ_pos hΔ hΔ_le_m hU hU_pos hlc
                t (nextS s e) hinv'
              have hsz := hstep.2.1 hf.2
              have hsub_nat : whileTarget U.card Δ -
                  ((proj (nextS s e)).Φ.card + (proj (nextS s e)).C.card) = R - 1 := by
                rw [hnext]; omega
              rw [hsub_nat, Nat.cast_sub hR_pos, Nat.cast_one] at hih
              exact hih
          _ = ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * ((R : ℝ) - 1) * B) := by simp
      have hbad_bound :
          ∑ e ∈ badEdges G Δ (chOf s) U (proj s),
            whileExpCostGen G Δ U proj chOf nextS t (nextS s e) ≤
          ((badEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * (R : ℝ) * B) := by
        calc _ ≤ ∑ _e ∈ badEdges G Δ (chOf s) U (proj s), (2 * (R : ℝ) * B) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hf := Finset.mem_filter.mp he
              have hst_eq : proj (nextS s e) = proj s := by
                rw [hnext, whileStep_failed_state G Δ (chOf s) (proj s) e hf.2]
              have hih := lemma_3_8_whileExpCostGen_state hnext hΔ_pos hΔ hΔ_le_m hU hU_pos hlc
                t (nextS s e) (hst_eq ▸ hinv)
              simpa only [hst_eq] using hih
          _ = ((badEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * (R : ℝ) * B) := by simp
      have hpart_gb : ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) +
          ((badEdges G Δ (chOf s) U (proj s)).card : ℝ) = (U.card : ℝ) := by
        have hnat : (goodEdges G Δ (chOf s) U (proj s)).card +
            (badEdges G Δ (chOf s) U (proj s)).card = U.card := by
          unfold goodEdges badEdges
          have h := Finset.card_filter_add_card_filter_not (s := U)
            (p := fun e => (whileStep G Δ (chOf s) (proj s) e).succeeded = true)
          simpa only [Bool.not_eq_true] using h
        exact_mod_cast hnat
      have hgood_half : (U.card : ℝ) ≤ 2 * ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) := by
        exact_mod_cast h35.2.2
      have hnext_sum :
          ∑ e ∈ U, whileExpCostGen G Δ U proj chOf nextS t (nextS s e) ≤
          (U.card : ℝ) * (2 * (R : ℝ) * B) - (U.card : ℝ) * B := by
        have h1 : ∑ e ∈ U, whileExpCostGen G Δ U proj chOf nextS t (nextS s e) ≤
            ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * ((R : ℝ) - 1) * B) +
            ((badEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * (R : ℝ) * B) := by
          rw [hnext_split]; linarith
        have h2 : ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * ((R : ℝ) - 1) * B) +
            ((badEdges G Δ (chOf s) U (proj s)).card : ℝ) * (2 * (R : ℝ) * B) =
            (U.card : ℝ) * (2 * (R : ℝ) * B) -
              (2 * ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ)) * B := by
          rw [← hpart_gb]; ring
        have h3 : (U.card : ℝ) * B ≤ (2 * ((goodEdges G Δ (chOf s) U (proj s)).card : ℝ)) * B :=
          mul_le_mul_of_nonneg_right hgood_half hB_nonneg
        linarith
      have hnext_avg :
          (1 / (U.card : ℝ)) * ∑ e ∈ U, whileExpCostGen G Δ U proj chOf nextS t (nextS s e) ≤
          2 * (R : ℝ) * B - B := by
        have hmul := mul_le_mul_of_nonneg_left hnext_sum (by positivity : (0 : ℝ) ≤ 1 / (U.card : ℝ))
        have heq : (1 / (U.card : ℝ)) * ((U.card : ℝ) * (2 * (R : ℝ) * B) - (U.card : ℝ) * B) =
            2 * (R : ℝ) * B - B := by field_simp [ne_of_gt hUposR]
        linarith
      linarith
    · simp only [hc, ↓reduceIte]; positivity

/-- Expected **while**-loop step count from an initial concrete state `s₀` projecting to
`initState χ₀ α β` is at most `34 * (m / Δ)` for every horizon `t`, even with state-dependent
missing-color choices `chOf` (Lemma 3.8, `lem:bipartite-before-last`, Section 3 of `bipartite.tex`).

Departure from the paper: The proof of Lemma 3.8 (`bipartite.tex:213-217`) bounds `T(0)` by
`(λ / (10Δ)) · Õ(m/λ) = Õ(m/Δ)`, dropping the ceiling on `⌈λ / (10Δ)⌉`, which fails when
`1 ≤ λ < 10Δ` (`⌈λ / (10Δ)⌉ = 1`, where `m/λ` can be `≫ m/Δ`). Here, as in
`Vizing.Bipartite.lemma_3_8_whileExpCost` (`Vizing/Bipartite/ForAndTotal.lean`), we branch on
`10 * Δ ≤ U.card` versus `1 ≤ U.card < 10 * Δ` and use the deterministic `O(m/Δ)` bound
(`min(m/λ, m/Δ)`) of Claim 3.3 in the small-`λ` regime. See `corrections/paper.md`, "Lemma 3.8,
the while loop when `λ < 10Δ`". -/
theorem lemma_3_8_whileExpCostGen [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    {proj : S → BipExtState E} {chOf : S → BipExtChoices G Δ} {nextS : S → E → S}
    (hnext : ∀ s e, proj (nextS s e) = (whileStep G Δ (chOf s) (proj s) e).state)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) {s₀ : S} (hs₀ : proj s₀ = initState χ₀ α β) (t : ℕ) :
    whileExpCostGen G Δ U proj chOf nextS t s₀ ≤ 34 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
  have hinv0 : WhileInv G Δ U χ₀ α β (proj s₀) := by rw [hs₀]; exact whileInv_init hχ₀ hU_uncol
  have hbound := lemma_3_8_whileExpCostGen_state hnext hΔ_pos hΔ hΔ_le_m hU hU_pos hlc t s₀ hinv0
  have hPhi0 : (proj s₀).Φ.card + (proj s₀).C.card = 0 := by simp [hs₀, initState]
  rw [hPhi0, Nat.sub_zero] at hbound
  have hUposR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
  have hΔposR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  by_cases hbig : 10 * Δ ≤ U.card
  · have hK : (5 * Δ * whileTarget U.card Δ : ℝ) ≤ (U.card : ℝ) := by
      exact_mod_cast mul_whileTarget_le hΔ_pos hbig
    have hmin_le : min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) ≤
        (G.edges.card : ℝ) / (U.card : ℝ) := min_le_left _ _
    have hK_le : (whileTarget U.card Δ : ℝ) ≤ (U.card : ℝ) / (5 * (Δ : ℝ)) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (Δ : ℝ))]; linarith
    have h1 : 2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) ≤
        (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_right hK_le
        (by positivity : (0 : ℝ) ≤ 34 * ((G.edges.card : ℝ) / (U.card : ℝ)))
      have heq1 : (whileTarget U.card Δ : ℝ) * (34 * ((G.edges.card : ℝ) / (U.card : ℝ))) =
          2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) := by ring
      have heq2 : ((U.card : ℝ) / (5 * (Δ : ℝ))) * (34 * ((G.edges.card : ℝ) / (U.card : ℝ))) =
          (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
        field_simp [ne_of_gt hUposR, ne_of_gt hΔposR]
      linarith
    have h2 : 2 * (whileTarget U.card Δ : ℝ) *
        (17 * min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ))) ≤
        2 * (whileTarget U.card Δ : ℝ) * (17 * ((G.edges.card : ℝ) / (U.card : ℝ))) := by
      have hnonneg : (0 : ℝ) ≤ 2 * (whileTarget U.card Δ : ℝ) * 17 := by positivity
      have := mul_le_mul_of_nonneg_left hmin_le hnonneg
      linarith
    have h3 : (34 / 5 : ℝ) * ((G.edges.card : ℝ) / (Δ : ℝ)) ≤
        34 * ((G.edges.card : ℝ) / (Δ : ℝ)) := by
      have : (0 : ℝ) ≤ (G.edges.card : ℝ) / (Δ : ℝ) := by positivity
      linarith
    linarith
  · have hK1 : whileTarget U.card Δ = 1 := whileTarget_eq_one_of_lt hΔ_pos hU_pos (by omega)
    rw [hK1, Nat.cast_one] at hbound
    have hmin_le : min ((G.edges.card : ℝ) / (U.card : ℝ)) ((G.edges.card : ℝ) / (Δ : ℝ)) ≤
        (G.edges.card : ℝ) / (Δ : ℝ) := min_le_right _ _
    linarith

/-- **Half-Markov bound for state-dependent while-loop runs at the model's `singleWhileBudget`**:
at cutoff `B = singleWhileBudget m Δ = 68 * m / Δ + 1` (`2×` expected while-loop steps) and horizon
`t = singleWhileHorizon m Δ = B + 1`, at most `1 / 2` of all draw sequences `seq : Fin t → U`
exceed `B` steps, and every sequence with `steps ≤ B` terminates the **while** loop. Paired with
`8 * t` masked WordRAM draws per copy (rejection-sampling exhaustion `≤ 1 / 4`), each copy fails
with probability at most `1 / 2 + 1 / 4 = 3 / 4`. -/
theorem singleRunGen_markov_half [DecidableEq V] [DecidableEq E] [Fintype V]
    {G : EdgeGraph V E} {Δ : ℕ} {U : Finset E} {χ₀ : E → Option ℕ} {α β : ℕ}
    {proj : S → BipExtState E} {chOf : S → BipExtChoices G Δ} {nextS : S → E → S}
    (hnext : ∀ s e, proj (nextS s e) = (whileStep G Δ (chOf s) (proj s) e).state)
    (hΔ_pos : 1 ≤ Δ) (hΔ : G.maxDeg ≤ Δ) (hΔ_le_m : Δ ≤ G.edges.card)
    (hU : G.IsMatching U) (hU_pos : 0 < U.card)
    (hχ₀ : G.IsPartialColoring Δ χ₀) (hU_uncol : ∀ e ∈ U, χ₀ e = none)
    (hlc : G.IsTwoLeastCommon Δ χ₀ α β) {s₀ : S} (hs₀ : proj s₀ = initState χ₀ α β) :
    let B := singleWhileBudget G.edges.card Δ
    let t := singleWhileHorizon G.edges.card Δ
    let failSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
      B < (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1
    2 * failSet.card ≤ U.card ^ t ∧
    ∀ seq : Fin t → U,
      (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1 ≤ B →
      (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.2 = true := by
  set B := singleWhileBudget G.edges.card Δ
  set t := singleWhileHorizon G.edges.card Δ
  set failSet := (Finset.univ : Finset (Fin t → U)).filter fun seq =>
    B < (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1
  have hB_pos : 0 < B := Nat.succ_pos _
  have hB_posR : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB_pos
  have hΔ_posR : (0 : ℝ) < (Δ : ℝ) := Nat.cast_pos.mpr hΔ_pos
  have hU_posR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.mpr hU_pos
  have hpow_posR : (0 : ℝ) < (U.card : ℝ) ^ t := pow_pos hU_posR t
  have hB_gt : 68 * G.edges.card < Δ * B := by
    unfold B singleWhileBudget
    have hmod := Nat.div_add_mod (68 * G.edges.card) Δ
    have hlt := Nat.mod_lt (68 * G.edges.card) hΔ_pos
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have hmarkov : (failSet.card : ℝ) * (B : ℝ) ≤
      (34 * ((G.edges.card : ℝ) / (Δ : ℝ))) * (U.card : ℝ) ^ t := by
    have hsum_ge : (failSet.card : ℝ) * (B : ℝ) ≤
        ∑ seq : Fin t → U,
          ((whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1 : ℝ) := by
      calc (failSet.card : ℝ) * (B : ℝ)
          = ∑ _seq ∈ failSet, (B : ℝ) := by simp
        _ ≤ ∑ seq ∈ failSet,
              ((whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1 : ℝ) := by
            refine Finset.sum_le_sum fun seq hseq => ?_
            have hgt := (Finset.mem_filter.mp hseq).2
            exact_mod_cast le_of_lt hgt
        _ ≤ ∑ seq : Fin t → U,
              ((whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.1 : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.cast_nonneg _
    have hbridge := whileExpCostGen_mul_pow_eq_sum G Δ proj chOf nextS hU_pos t s₀
    have hexp := lemma_3_8_whileExpCostGen hnext hΔ_pos hΔ hΔ_le_m hU hU_pos hχ₀ hU_uncol hlc hs₀ t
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
  refine ⟨h2fail, fun seq hle => ?_⟩
  by_contra hnt
  have hfalse : (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.2 = false := by
    cases h : (whileRunGen G Δ U proj chOf nextS t s₀ (fun i => (seq i).1)).2.2
    · rfl
    · exact absurd h hnt
  have hge := whileRunGen_steps_ge_of_not_terminated G Δ U proj chOf nextS t s₀
    (fun i => (seq i).1) hfalse
  have ht_eq : t = B + 1 := rfl
  omega

end StateDepWhile

/-! ### 3. Batch retry amplification for `TriP` -/

/-- **Retry-loop amplification rule for `TriP`**: if a loop `while (e) { body }` with remaining
batch budget `b : ℕ` satisfies:
* when `e` evaluates to `0`, the loop exits cleanly into `Q .normal`;
* when `e` evaluates to `≠ 0`, `body` deterministically (`Tri`) either returns with `Q (.returned u)`
  or ends `.normal` in `I b`, AND fails to return with probability at most `p_fail` (`TriP` into
  `outcomePost (fun _ => ⌜False⌝) (fun u => Q (.returned u))`),
then starting from `I b`, the loop fails with probability at most `p_fail ^ b`.

This lets a single program (independent of `d`) retry independent Lemma 3.2 batches until one
succeeds, while any chosen ghost budget `b` gives failure probability `≤ p_fail ^ b` and cost
`b` batches. -/
theorem TriP.loop_retry {w : ℕ} {p : Program} {e : Expr} {body : Stmt}
    (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn} {p_fail : ENNReal}
    (hI : ∀ b ρ, ∃ v, EvalsTo w ρ (I (b + 1) ρ) e v ∧
      (v = 0 → $ (-(e.size + 1)) * I (b + 1) ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 →
        Tri w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I (b + 1) ρ) body
          (outcomePost (I b) fun u => Q (.returned u)) ∧
        TriP w p (fun ρ' => ⌜ρ' = ρ⌝ * $ (-(e.size + 1)) * I (b + 1) ρ) body
          (outcomePost (fun _ => ⌜False⌝) fun u => Q (.returned u)) p_fail))
    (b : ℕ) : TriP w p (I b) (.loop e body) Q (p_fail ^ b) := by
  induction b with
  | zero =>
    rw [pow_zero]
    exact TriP.of_one_le le_rfl
  | succ b ih =>
    intro st h hf c hIb hd hin hok hw
    obtain ⟨v, hev, hz, hnz⟩ := hI b st.regs
    have hval := hev.eval rfl hIb hin.of_union_left
    have hpay : ($ (-(e.size + 1)) * I (b + 1) st.regs) h (c - (e.size + 1)) :=
      Assn.credits_mul_apply.mpr (by rwa [show c - (e.size + 1) - -(e.size + 1 : ℤ) = c by ring])
    by_cases hv : v = 0
    · subst hv
      exact coins_not_endsOk_of_forall (fun ω => ⟨.normal, st, e.size + 1, h, c - (e.size + 1),
        runs_loop_iff.mpr (Or.inl ⟨hval, rfl, rfl, rfl⟩), hz rfl _ _ hpay, hd, hin, hok,
        by push_cast; omega⟩) _
    · obtain ⟨htri, hfailP⟩ := hnz hv
      have hpre : (⌜st.regs = st.regs⌝ * $ (-(e.size + 1)) * I (b + 1) st.regs) h
          (c - (e.size + 1)) := by
        rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hpay⟩
      -- Choose a canonical middle heap/credit witnessing a `.normal` end of `body`.
      let M : State × ℕ → Heap × ℤ → Prop := fun x m =>
        (I b x.1.regs * Assn.gc) m.1 m.2 ∧ m.1.Disjoint hf ∧ (m.1.union hf).In x.1.mem ∧
          m.1.AddrOk w ∧ (x.2 : ℤ) + m.2 ≤ c - (e.size + 1)
      have hmid_ex : ∀ x, ∃ m, (∃ m', M x m') → M x m := fun x => by
        by_cases hx : ∃ m', M x m'
        · obtain ⟨m, hm⟩ := hx; exact ⟨m, fun _ => hm⟩
        · exact ⟨(Heap.empty, 0), fun h' => absurd h' hx⟩
      choose mid hmid using hmid_ex
      let F : (ℕ → Bool) → State × ℕ → Prop := fun ω x =>
        Runs w p ω body st .normal x.1 x.2 ∧ ∃ m, M x m
      classical
      let τ : (ℕ → Bool) → Option (ℕ × (State × ℕ)) := fun ω =>
        if hx : ∃ x, F ω x then some (hx.choose.1.pos, hx.choose) else none
      have huniq : ∀ ω x y, F ω x → F ω y → x = y := by
        rintro ω x y ⟨hx, -⟩ ⟨hy, -⟩
        obtain ⟨-, h1, h2⟩ := hx.det hy
        exact Prod.ext h1 h2
      have hτ_some : ∀ ω q x, τ ω = some (q, x) → q = x.1.pos ∧ F ω x := by
        intro ω q x hω
        simp only [τ] at hω
        split_ifs at hω with hx
        simp only [Option.some.injEq, Prod.mk.injEq] at hω
        obtain ⟨rfl, rfl⟩ := hω
        exact ⟨rfl, hx.choose_spec⟩
      have hτ_of : ∀ ω x, F ω x → τ ω = some (x.1.pos, x) := by
        intro ω x hFx
        have hx : ∃ x, F ω x := ⟨x, hFx⟩
        have hc : hx.choose = x := huniq ω _ _ hx.choose_spec hFx
        show (if hx : ∃ x, F ω x then some (hx.choose.1.pos, hx.choose) else none) =
          some (x.1.pos, x)
        rw [dite_eq_left hx, hc]
      have hτ : PrefixDetermined τ := by
        intro ω ω' q x hω heq
        obtain ⟨rfl, hx, hm⟩ := hτ_some ω q x hω
        exact hτ_of ω' x ⟨hx.congr_bits fun i _ hi => heq i hi, hm⟩
      let E' : ℕ → (State × ℕ) → Set (ℕ → Bool) := fun q x =>
        {ω | q = x.1.pos ∧ ¬ EndsOk w p ω (.loop e body) Q x.1 hf (mid x).2}
      have hE'_dep : ∀ q x, DependsOn (E' q x) {i | q ≤ i} := by
        intro q x ω₁ ω₂ heq
        apply propext
        constructor
        · rintro ⟨rfl, hnot⟩
          exact ⟨rfl, cast (dependsOn_not_endsOk (.loop e body) Q x.1 hf _ heq) hnot⟩
        · rintro ⟨rfl, hnot⟩
          exact ⟨rfl, cast (dependsOn_not_endsOk (.loop e body) Q x.1 hf _ heq).symm hnot⟩
      have hE'_prob : ∀ ω q x, τ ω = some (q, x) → coins (E' q x) ≤ p_fail ^ b := by
        intro ω q x hω
        obtain ⟨rfl, hx, hm⟩ := hτ_some ω q x hω
        obtain ⟨hIb', hd', hin', hok', -⟩ := hmid x hm
        refine le_trans (measure_mono fun _ h => h.2) ?_
        exact (TriP.gc_pre ih) x.1 (mid x).1 hf (mid x).2 hIb' hd' hin' hok' (Runs.wordsOk hx hw).1
      -- Any `ω` with `(τ ω).isSome` causes `body` to fail `outcomePost (fun _ => ⌜False⌝) Q_ret`.
      have hτ_prob : coins {ω | (τ ω).isSome} ≤ p_fail := by
        refine le_trans (measure_mono ?_)
          (hfailP st h hf (c - (e.size + 1)) hpre hd hin hok hw)
        intro ω hsome hend
        obtain ⟨⟨q, x⟩, hω⟩ := Option.isSome_iff_exists.mp hsome
        obtain ⟨-, hrunN, -⟩ := hτ_some ω q x hω
        obtain ⟨o, st', k', h', c', hrun', hq', -, -, -, -⟩ := hend
        obtain ⟨rfl, -, -⟩ := hrunN.det hrun'
        obtain ⟨h₁, h₂, c₁, c₂, -, -, -, hF, -⟩ := hq'
        exact hF.1
      -- Every `ω` where the loop fails must have `body` end `.normal` and the rest fail.
      have hsub : {ω | ¬ EndsOk w p ω (.loop e body) Q st hf c} ⊆
          {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E' q x} := by
        intro ω hnot
        obtain ⟨o, st₁, k₁, h₁, c₁, hrun, hq, hd₁, hin₁, hok₁, hk₁⟩ :=
          htri st ω h hf (c - (e.size + 1)) hpre hd hin hok hw
        cases o with
        | returned u =>
          exact absurd ⟨.returned u, st₁, e.size + k₁ + 1, h₁, c₁,
            runs_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hrun, rfl, rfl⟩)),
            hq, hd₁, hin₁, hok₁, by push_cast; omega⟩ hnot
        | normal =>
          have hm : ∃ m, M (st₁, k₁) m := ⟨(h₁, c₁), hq, hd₁, hin₁, hok₁, hk₁⟩
          have hFx : F ω (st₁, k₁) := ⟨hrun, hm⟩
          refine ⟨st₁.pos, (st₁, k₁), hτ_of ω (st₁, k₁) hFx, rfl, fun hend2 => hnot ?_⟩
          obtain ⟨o₂, st₂, k₂, h₂, c₂, hrun₂, hq₂, hd₂, hin₂, hok₂, hk₂⟩ := hend2
          have hmid_le := (hmid (st₁, k₁) hm).2.2.2.2
          exact ⟨o₂, st₂, e.size + k₁ + k₂ + 1, h₂, c₂,
            runs_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, k₁, k₂, hval, hv, hrun, hrun₂, rfl⟩)),
            hq₂, hd₂, hin₂, hok₂, by push_cast; omega⟩
      calc coins {ω | ¬ EndsOk w p ω (.loop e body) Q st hf c}
          ≤ coins {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E' q x} := measure_mono hsub
        _ ≤ coins {ω | (τ ω).isSome} * p_fail ^ b :=
            coins_fresh_bits_mul τ hτ E' hE'_dep hE'_prob
        _ ≤ p_fail * p_fail ^ b := by gcongr
        _ = p_fail ^ (b + 1) := (pow_succ' p_fail b).symm

end Sec3

end Vizing
