module

public import Vizing.Prob.LoopBinom
public import Vizing.Prob.OBinomLoops

/-!
# Rejection sampling folded into binomial domination (`OTriTail` / `TriTail.loop_binom_randBelowMask`)

This file derives both the oracle-parametric `OTriTail.loop_binom_randBelowMask` and its
non-oracle specialization `TriTail.loop_binom_randBelowMask` directly from
`OTriBinom.loop_randBelowMask` (`Vizing/Prob/OBinomLoops.lean`) at `c_mask = 2` and
`d₀ = e.size + 1`.

The single-draw helpers `coins_readWord_and_mask_mem` and `dependsOn_readWord_and_mask_mem`
live in `Vizing/Prob/Uniform.lean` (re-exported via `OBinomLoops`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace OTriTail

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric geometric-progress `while` loop calling `randBelowMask`, proved via
binomial domination**: folds rejection sampling into `OTriBinom.loop_randBelowMask` at
`c_mask = 2`, giving
`Pr[cost ≥ (1 + δ) * ((e.size + 1) + (4 * s / pProb) * (e.size + argsSize [ek, emask] + 28 + C))] ≤ exp(-δ * s)`. -/
theorem loop_binom_randBelowMask {e : Expr} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    (I : ℕ → Regs → σ → Assn) {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval}
    (hp : 0 < (pProb : ℝ)) (hOrbm : O.call rbm = none) (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ ∃ (k b : ℕ) (Good : Finset ℕ),
        1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ 2 * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
        EvalsArgsO O.isPriv w ρ (I m ρ ds) [ek, emask] [k, 2 ^ b - 1] ∧
        Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
        (∀ u < k, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C, OEndsAt O w p ω t
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u' ρ' ds' => Q (.returned u') ρ' ds') st ds hf kt) ∧
        (∀ u ∈ Good, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C, OEndsAt O w p ω t
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u' ρ' ds' => Q (.returned u') ρ' ds') st ds hf kt)))
    (s : ℕ) :
    OTriTail O w p (I s) (.loop e (.seq (.call r rbm [ek, emask]) t)) Q
      (((e.size + 1 : ℕ) : ℝ) +
        (4 * (s : ℝ) / (pProb : ℝ)) * ((e.size + argsSize [ek, emask] + 28 + C : ℕ) : ℝ))
      (s : ℝ) := by
  have hbinom := OTriBinom.loop_randBelowMask (O := O) (c_mask := 2) (C_t := C) (by norm_num) I
    (Q := fun _ o ρ ds => Q o ρ ds) (pProb := pProb) hOrbm hrbm (fun m ρ ds => by
      obtain ⟨v, hev, hz, hnz⟩ := hI m ρ ds
      refine ⟨v, hev, hz, fun hv => ?_⟩
      obtain ⟨hm0, k, b, Good, hk1, hkb, h2k, hb, hw1, hargs, hGood, hcard, ht_all, ht_good⟩ :=
        hnz hv
      refine ⟨hm0, k, b, Good, hk1, hkb, h2k, hb, hw1, hargs, hGood, hcard, ?_, ?_⟩
      · intro u hu st h hf c hc hpre hd hin hok hw ω
        obtain ⟨kt, hktC, he⟩ := ht_all u hu st h hf c hc hpre hd hin hok hw ω
        refine ⟨kt, hktC, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩
        cases o with
        | normal => exact Assn.le_mul_gc _ h₁ c₁ H
        | returned u' =>
          exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
            ⟨m, Assn.pure_mul_apply.mpr ⟨le_rfl, H⟩⟩)
      · intro u hu st h hf c hc hpre hd hin hok hw ω
        obtain ⟨kt, hktC, he⟩ := ht_good u hu st h hf c hc hpre hd hin hok hw ω
        refine ⟨kt, hktC, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩
        cases o with
        | normal => exact Assn.le_mul_gc _ h₁ c₁ H
        | returned u' =>
          exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
            ⟨0, Assn.pure_mul_apply.mpr ⟨Nat.pos_of_ne_zero hm0, H⟩⟩))
    s (e.size + 1) le_rfl
  have hp2 : (0 : ℝ) < (pProb : ℝ) / ((2 : ℕ) : ℝ) := by positivity
  have htail := hbinom.to_otriTail hp2
  refine htail.conseq (fun _ _ => Assn.le_mul_gc _)
    (fun o ρ ds h c H => by
      obtain ⟨_, hm⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨_, hd⟩ := (Assn.iSup_apply _ _ _).mp hm
      exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mp hd).2)
    (le_of_eq (by push_cast; ring)) le_rfl

end OTriTail

namespace TriTail

variable {w : ℕ} {p : Program}

/-- **Geometric-progress `while` loop calling `randBelowMask`, proved via binomial domination**
(folds rejection sampling into the same binomial domination argument at `p / 2`, with no
generating functions).

For `.loop e (.seq (.call r rbm [ek, emask]) t)` where `p.procs[rbm]? = some randBelowMask`:
whenever `e` evaluates to `v ≠ 0` under `I m ρ`, there are draw parameters `(k, b)` with
`1 ≤ k ≤ 2 ^ b ≤ 2 * k`, `b ≤ w`, `1 < 2 ^ w`, and a subset `Good ⊆ Finset.range k` with
`pProb * k ≤ Good.card` such that `t` halts deterministically in `≤ C` steps (maintaining
`j ≤ m` or returning) for every `u < k`, and strictly decreases `m` (or returns) for every
`u ∈ Good`. Then every raw `rand` attempt succeeds with conditional probability at least
`pProb / 2` and contributes at most `C_raw = e.size + argsSize [ek, emask] + 28 + C` steps,
giving:
`Pr[cost ≥ (1 + δ) * ((e.size + 1) + (4 * s / pProb) * (e.size + argsSize [ek, emask] + 28 + C))] ≤ exp(-δ * s)`. -/
theorem loop_binom_randBelowMask {e : Expr} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval}
    (hp : 0 < (pProb : ℝ)) (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ ∃ (k b : ℕ) (Good : Finset ℕ),
        1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ 2 * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
        EvalsArgs w ρ (I m ρ) [ek, emask] [k, 2 ^ b - 1] ∧
        Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
        (∀ u < k, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C, EndsAt w p ω t
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u' => Q (.returned u')) st hf kt) ∧
        (∀ u ∈ Good, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C, EndsAt w p ω t
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u' => Q (.returned u')) st hf kt)))
    (s : ℕ) :
    TriTail w p (I s) (.loop e (.seq (.call r rbm [ek, emask]) t)) Q
      (((e.size + 1 : ℕ) : ℝ) +
        (4 * (s : ℝ) / (pProb : ℝ)) * ((e.size + argsSize [ek, emask] + 28 + C : ℕ) : ℝ))
      (s : ℝ) := by
  refine triTail_iff_otriTail_none.mpr ?_
  refine OTriTail.loop_binom_randBelowMask (O := Oracle.none) (fun m ρ _ => I m ρ)
    (Q := fun o ρ _ => Q o ρ) hp rfl hrbm (fun m ρ ⟨⟩ => ?_) s
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hP _ hin => by
    rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hP hin, hz, fun hv => ?_⟩
  obtain ⟨hm0, k, b, Good, hk1, hkb, h2k, hb, hw1, hargs, hGood, hcard, ht_all, ht_good⟩ := hnz hv
  have hpost : ∀ (R : Regs → Assn),
      outcomePostO (fun ρ' (_ : Unit) => R ρ') (fun u' ρ' _ => Q (.returned u') ρ') =
        fun o ρ' _ => outcomePost R (fun u' => Q (.returned u')) o ρ' := fun R => by
    funext o ρ' _; cases o <;> rfl
  refine ⟨hm0, k, b, Good, hk1, hkb, h2k, hb, hw1,
    fun st h c hρ hP _ hin => by
      rw [Oracle.none_isPriv, WordRAM.evalArgsOut_false]; exact hargs st h c hρ hP hin,
    hGood, hcard, ?_, ?_⟩
  · intro u hu st h hf c hc hpre hd hin hok hw ω
    obtain ⟨kt, hktC, hk⟩ := ht_all u hu st h hf c hc hpre hd hin hok.addrOk hw ω
    exact ⟨kt, hktC, by rw [hpost]; exact oEndsAt_none_iff.mpr hk⟩
  · intro u hu st h hf c hc hpre hd hin hok hw ω
    obtain ⟨kt, hktC, hk⟩ := ht_good u hu st h hf c hc hpre hd hin hok.addrOk hw ω
    exact ⟨kt, hktC, by rw [hpost]; exact oEndsAt_none_iff.mpr hk⟩

end TriTail

end Vizing
