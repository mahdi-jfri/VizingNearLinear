module

public import Vizing.Prob.BinomLogic
public import Vizing.Prob.OBinomBudgeted

/-!
# Budgeted-loop binomial domination (`TriBinom.loop_budgeted`, `TriTail.loop_binom_budgeted`)

Non-oracle specialization of `Vizing/Prob/OBinomBudgeted.lean` at `Oracle.none`. Every theorem keeps
its exact signature and delegates directly to `OTriBinom.loop_budgeted` /
`OTriTail.loop_binom_budgeted*`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace TriBinom

variable {w : ℕ} {p : Program}

/-- **Budgeted-loop rule** for `TriBinom`: each non-exiting iteration of `.loop e body` either
performs deterministic work paid from the remaining budget `d` (`e.size + 1 + k₁ ≤ d`, preserving
`m`) or performs one randomized iteration of cost at most `C` (`e.size + C + 1` including loop
overhead) that preserves `d`, never increases `m`, and succeeds (`j < m`) with conditional
probability at least `pEff`. -/
theorem loop_budgeted {e : Expr} {body : Stmt} {C : ℕ} {pEff : unitInterval}
    (I : ℕ → ℕ → Regs → Assn) {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hI : ∀ m d ρ, ∃ v, EvalsTo w ρ (I m d ρ) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ≤ Q m (d - (e.size + 1)) .normal ρ * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            EndsAt w p ω body
              (outcomePost (fun ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ')
                (fun u' ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ'))
              st hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ'))
                st hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ'))
                st hf k₁})))
    (m₀ d₀ : ℕ) :
    TriBinom w p (e.size + C + 1) pEff m₀ d₀ (I m₀ d₀) (.loop e body) Q := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  refine OTriBinom.loop_budgeted (O := Oracle.none) (fun m d ρ _ => I m d ρ)
    (Q := fun m d o ρ _ => Q m d o ρ) (fun m d ρ ⟨⟩ => ?_) m₀ d₀
  obtain ⟨v, hev, hz, hnz⟩ := hI m d ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  rcases hnz hv with hdet | ⟨hm0, hrand⟩
  · left
    intro st h hf c hc hpre hd hin hok hw ω
    obtain ⟨k₁, hk, hend⟩ := hdet st h hf c hc hpre hd hin hok.addrOk hw ω
    refine ⟨k₁, hk, (oEndsAt_none_iff.mpr hend).mono_post fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩
  · right
    refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw => ?_⟩
    obtain ⟨hall, hprob⟩ := hrand st h hf c hc hpre hd hin hok.addrOk hw
    refine ⟨fun ω => ?_, le_trans hprob (measure_mono fun ω ⟨k₁, hend⟩ =>
      ⟨k₁, (oEndsAt_none_iff.mpr hend).mono_post fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩)⟩
    obtain ⟨k₁, hk, hend⟩ := hall ω
    exact ⟨k₁, hk, (oEndsAt_none_iff.mpr hend).mono_post fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _⟩

end TriBinom

namespace TriTail

variable {w : ℕ} {p : Program}

/-- **Parametric exponential tail for a budgeted loop**: if each non-exiting iteration either does
deterministic work charged to budget `D` or a randomized step of cost at most `C` succeeding with
conditional probability at least `pEff > 0`, ending after at most `s` successes, then total cost is
at most `(1 + δ) * (D + (2 * s / pEff) * (e.size + C + 1))` except with probability
`exp(-δ * s)`. -/
theorem loop_binom_budgeted {e : Expr} {body : Stmt} {C : ℕ} {pEff : unitInterval}
    (hp : (0 : ℝ) < (pEff : ℝ))
    (I : ℕ → ℕ → Regs → Assn) {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hI : ∀ m d ρ, ∃ v, EvalsTo w ρ (I m d ρ) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ≤ Q m (d - (e.size + 1)) .normal ρ * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            EndsAt w p ω body
              (outcomePost (fun ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ')
                (fun u' ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ'))
              st hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ'))
                st hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ'))
                st hf k₁})))
    (s D : ℕ) :
    TriTail w p (I s D) (.loop e body) (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((D : ℝ) + (2 * (s : ℝ) / (pEff : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (s : ℝ) :=
  (TriBinom.loop_budgeted I hI s D).to_triTail hp

/-- **General-`pEff` Lemma 10.1 specialization of `loop_binom_budgeted`**: works for any per-attempt
success probability `pEff > 0` (including rejection-sampling probabilities `< 1 / 4`), giving total
cost at most `(1 + δ) * (D + (2 * s / pEff) * (e.size + C + 1))` except with probability
`exp(-δ * (lam / 100))` whenever `lam / 100 ≤ s`. -/
theorem loop_binom_budgeted_lemma_10_1_of_p {e : Expr} {body : Stmt} {C : ℕ}
    {pEff : unitInterval} (hp : 0 < (pEff : ℝ))
    (I : ℕ → ℕ → Regs → Assn) {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hI : ∀ m d ρ, ∃ v, EvalsTo w ρ (I m d ρ) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ≤ Q m (d - (e.size + 1)) .normal ρ * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            EndsAt w p ω body
              (outcomePost (fun ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ')
                (fun u' ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ'))
              st hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ'))
                st hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ'))
                st hf k₁})))
    {s D : ℕ} {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    TriTail w p (I s D) (.loop e body) (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((D : ℝ) + (2 * (s : ℝ) / (pEff : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (lam / 100) :=
  (TriBinom.loop_budgeted I hI s D).to_triTail_lemma_10_1_of_p hp hlam

/-- **Lemma 10.1 (`p = 1 / 4`) specialization of `loop_binom_budgeted`**, derived directly from
`TriTail.loop_binom_budgeted_lemma_10_1_of_p`. -/
theorem loop_binom_budgeted_lemma_10_1 {e : Expr} {body : Stmt} {C : ℕ}
    (I : ℕ → ℕ → Regs → Assn) {Q : ℕ → ℕ → Outcome → Regs → Assn}
    (hI : ∀ m d ρ, ∃ v, EvalsTo w ρ (I m d ρ) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ≤ Q m (d - (e.size + 1)) .normal ρ * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            EndsAt w p ω body
              (outcomePost (fun ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ')
                (fun u' ρ' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ'))
              st hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ'))
                st hf k₁) ∧
            ENNReal.ofReal (1 / 4 : ℝ) ≤ coins {ω | ∃ k₁,
              EndsAt w p ω body
                (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j d ρ')
                  (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ'))
                st hf k₁})))
    {s D : ℕ} (_hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    TriTail w p (I s D) (.loop e body) (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ)
      ((D : ℝ) + (8 * (s : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (lam / 100) := by
  let pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have h := loop_binom_budgeted_lemma_10_1_of_p (pEff := pQuarter) (D := D) (by norm_num) I hI hlam
  have heq : 2 * (s : ℝ) / (pQuarter : ℝ) = 8 * (s : ℝ) := by simp [pQuarter]; ring
  simpa only [heq] using h

end TriTail

end Vizing
