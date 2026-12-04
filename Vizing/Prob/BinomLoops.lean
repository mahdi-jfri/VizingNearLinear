module

public import Vizing.Prob.BinomLogic
public import Vizing.Prob.OBinomLoops

/-!
# Randomized inner-loop rules for `TriBinom` (`loop_randBelowMask`, `loop_randBelowMask_pre`)

Non-oracle specialization of `Vizing/Prob/OBinomLoops.lean` at `Oracle.none`. Both
`TriBinom.loop_randBelowMask_pre` and `TriBinom.loop_randBelowMask` keep their exact signatures
and are derived directly from `OTriBinom.loop_randBelowMask_pre` and `OTriBinom.loop_randBelowMask`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace TriBinom

variable {w : ℕ} {p : Program}

/-- **`TriBinom` rule for a `randBelowMask` inner loop with deterministic pre-step `pre_in`**
(matches `Prime-U-Fans` when reading `|U|` via `idxSetSize` or adjusting `mask` before calling
`randBelowMask`):
for `.loop e (.seq pre_in (.seq (.call r rbm [ek, emask]) t))`, folds rejection sampling into
binomial domination at `pProb / c_mask` (`k ≤ 2 ^ b ≤ c_mask * k`), charges `e.size + 1` to the
deterministic budget `d₀` on exit, and charges `e.size + C_pre + argsSize [ek, emask] + 29 + C_t`
per raw `rand` attempt. -/
theorem loop_randBelowMask_pre {e : Expr} {pre_in : Stmt} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    {c_mask C_pre C_t : ℕ} (hc_mask : 1 ≤ c_mask)
    (I : ℕ → Regs → Assn) {Q : ℕ → Outcome → Regs → Assn} {pProb : unitInterval}
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q m .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m ρ) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ st_pre k_pre,
            Runs w p ω pre_in st .normal st_pre k_pre ∧ k_pre ≤ C_pre ∧ WordsOk w st_pre ∧
            ∃ (k b : ℕ) (Good : Finset ℕ),
              1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
              evalArgs w st_pre [ek, emask] = some [k, 2 ^ b - 1] ∧
              Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
              (∀ u < k, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ kt h₁, Runs w p ω' t st_u o₁ st₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ')
                      (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j (.returned u') ρ') o₁ st₁.regs * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOk w) ∧
              (∀ u ∈ Good, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ kt h₁, Runs w p ω' t st_u o₁ st₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ')
                      (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j (.returned u') ρ') o₁ st₁.regs * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOk w)))
    (m₀ d₀ : ℕ) (hd_exit : e.size + 1 ≤ d₀) :
    TriBinom w p (e.size + C_pre + argsSize [ek, emask] + 29 + C_t)
      ⟨(pProb : ℝ) / (c_mask : ℝ),
        div_nonneg pProb.2.1 (Nat.cast_nonneg c_mask),
        (div_le_one (by exact_mod_cast (by omega : 0 < c_mask))).mpr
          (le_trans pProb.2.2 (by exact_mod_cast hc_mask))⟩
      m₀ d₀ (I m₀) (.loop e (.seq pre_in (.seq (.call r rbm [ek, emask]) t)))
      (fun m' d' o ρ => ⌜d' = d₀ - (e.size + 1)⌝ * Q m' o ρ) := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  refine OTriBinom.loop_randBelowMask_pre (O := Oracle.none) hc_mask (fun m ρ _ => I m ρ)
    (Q := fun m o ρ _ => Q m o ρ) rfl hrbm (fun m ρ ⟨⟩ => ?_) m₀ d₀ hd_exit
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  obtain ⟨hm0, hrest⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw ω => ?_⟩
  obtain ⟨st_pre, k_pre, hrun, hkpre, hwpre, k, b, Good, hk1, hkb, hck, hb, hw1, hvs,
    hGood, hcard, ht_all, ht_good⟩ := hrest st h hf c hc hpre hd hin hok.addrOk hw ω
  refine ⟨st_pre, (), k_pre, runsO_none_iff.mpr hrun, hkpre, hwpre, k, b, Good,
    hk1, hkb, hck, hb, hw1, by rw [Oracle.none_isPriv, WordRAM.evalArgsOut_false]; exact hvs, hGood, hcard, ?_, ?_⟩
  · intro u hu pos' ω'
    obtain ⟨o₁, st₁, kt, h₁, hr₁, hkt, hq₁, hd₁, hin₁, hok₁⟩ := ht_all u hu pos' ω'
    exact ⟨o₁, st₁, (), kt, h₁, runsO_none_iff.mpr hr₁, hkt,
      by cases o₁ <;> exact hq₁, hd₁, hin₁, Heap.addrOkO_false_iff.mpr hok₁⟩
  · intro u hu pos' ω'
    obtain ⟨o₁, st₁, kt, h₁, hr₁, hkt, hq₁, hd₁, hin₁, hok₁⟩ := ht_good u hu pos' ω'
    exact ⟨o₁, st₁, (), kt, h₁, runsO_none_iff.mpr hr₁, hkt,
      by cases o₁ <;> exact hq₁, hd₁, hin₁, Heap.addrOkO_false_iff.mpr hok₁⟩

/-- **`TriBinom` rule for a `randBelowMask` inner loop** (without a pre-draw step):
for `.loop e (.seq (.call r rbm [ek, emask]) t)`, folds rejection sampling into binomial domination
at `pProb / c_mask` (`k ≤ 2 ^ b ≤ c_mask * k`), charges `e.size + 1` to the deterministic budget
`d₀` on exit, and charges `e.size + argsSize [ek, emask] + 28 + C_t` per raw `rand` attempt. -/
theorem loop_randBelowMask {e : Expr} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    {c_mask C_t : ℕ} (hc_mask : 1 ≤ c_mask)
    (I : ℕ → Regs → Assn) {Q : ℕ → Outcome → Regs → Assn} {pProb : unitInterval}
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q m .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ ∃ (k b : ℕ) (Good : Finset ℕ),
        1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
        EvalsArgs w ρ (I m ρ) [ek, emask] [k, 2 ^ b - 1] ∧
        Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
        (∀ u < k, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C_t, EndsAt w p ω t
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ')
              (fun u' ρ' => ⨆ j, ⌜j ≤ m⌝ * Q j (.returned u') ρ')) st hf kt) ∧
        (∀ u ∈ Good, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C_t, EndsAt w p ω t
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ')
              (fun u' ρ' => ⨆ j, ⌜j < m⌝ * Q j (.returned u') ρ')) st hf kt)))
    (m₀ d₀ : ℕ) (hd_exit : e.size + 1 ≤ d₀) :
    TriBinom w p (e.size + argsSize [ek, emask] + 28 + C_t)
      ⟨(pProb : ℝ) / (c_mask : ℝ),
        div_nonneg pProb.2.1 (Nat.cast_nonneg c_mask),
        (div_le_one (by exact_mod_cast (by omega : 0 < c_mask))).mpr
          (le_trans pProb.2.2 (by exact_mod_cast hc_mask))⟩
      m₀ d₀ (I m₀) (.loop e (.seq (.call r rbm [ek, emask]) t))
      (fun m' d' o ρ => ⌜d' = d₀ - (e.size + 1)⌝ * Q m' o ρ) := by
  refine triBinom_iff_otriBinom_none.mpr ?_
  refine OTriBinom.loop_randBelowMask (O := Oracle.none) hc_mask (fun m ρ _ => I m ρ)
    (Q := fun m o ρ _ => Q m o ρ) rfl hrbm (fun m ρ ⟨⟩ => ?_) m₀ d₀ hd_exit
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hH hin,
    hz, fun hv => ?_⟩
  obtain ⟨hm0, k, b, Good, hk1, hkb, hck, hb, hw1, hargs, hGood, hcard, ht_all, ht_good⟩ := hnz hv
  refine ⟨hm0, k, b, Good, hk1, hkb, hck, hb, hw1,
    fun st h c hρ hH _ hin => by rw [Oracle.none_isPriv, WordRAM.evalArgsOut_false]; exact hargs st h c hρ hH hin,
    hGood, hcard, ?_, ?_⟩
  · intro u hu st h hf c hc hpre hd hin hok hw ω
    obtain ⟨kt, hkt, hend⟩ := ht_all u hu st h hf c hc hpre hd hin hok.addrOk hw ω
    refine ⟨kt, hkt, ?_⟩
    exact (oEndsAt_none_iff.mpr hend).mono_post fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _
  · intro u hu st h hf c hc hpre hd hin hok hw ω
    obtain ⟨kt, hkt, hend⟩ := ht_good u hu st h hf c hc hpre hd hin hok.addrOk hw ω
    refine ⟨kt, hkt, ?_⟩
    exact (oEndsAt_none_iff.mpr hend).mono_post fun o ρ' _ => by cases o <;> exact Assn.le_mul_gc _

end TriBinom

end Vizing
