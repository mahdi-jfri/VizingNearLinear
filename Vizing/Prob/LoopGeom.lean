module

public import Vizing.Prob.LoopBase
public import Vizing.Prob.OLoopGeom

/-!
# Expected cost of geometric-progress while loops (`TriE.loop_geom`)

This file derives `TriE.loop_geom` from the oracle-parametric `OTriE.loop_geom`
in `Vizing/Prob/OLoopGeom.lean` at `Oracle.none`: for a while loop with invariant `I k`
(`k` successes remaining, exiting at `k = 0`) where each iteration from `k > 0` has expected cost
at most `E_step` and succeeds (`m < k` or early return) with probability at least `pProb > 0`,
the total expected cost is at most `(e.size + 1) + s * (E_step + (e.size + 1)) / pProb`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace TriE

variable {w : ℕ} {p : Program}

/-- **Geometric-progress while-loop rule for `TriE`** (used for Lemma 3.8 and the expectation
bound of Lemma 10.1): if `I k` records `k` successes remaining (exiting at `k = 0`), and at every
`k > 0` each iteration of `body` has expected cost at most `E_step` and succeeds (`m < k` or early
return) with probability at least `pProb > 0`, then the loop has expected cost at most
`(e.size + 1) + s * (E_step + (e.size + 1)) / pProb`. -/
theorem loop_geom {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {E_step pProb : ENNReal} (hp0 : pProb ≠ 0) (hp1 : pProb ≤ 1)
    (hI : ∀ k ρ, ∃ v, EvalsTo w ρ (I k ρ) e v ∧
      (k = 0 → v = 0 ∧ I 0 ρ ≤ Q .normal ρ * Assn.gc) ∧
      (k ≠ 0 → v ≠ 0 ∧
        TriE w p (fun ρ' => ⌜ρ' = ρ⌝ * I k ρ') body
          (outcomePost (fun ρ' => ⨆ m, ⌜m ≤ k⌝ * I m ρ') fun u => Q (.returned u)) E_step ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I k st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          pProb ≤ coins {ω | ∃ c₁, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ m, ⌜m < k⌝ * I m ρ') fun u => Q (.returned u)) st hf c₁}))
    (s : ℕ) :
    TriE w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ENNReal) +
        (s : ENNReal) * (E_step + ((e.size + 1 : ℕ) : ENNReal)) / pProb) := by
  refine triE_iff_otriE_none.mpr ?_
  refine OTriE.loop_geom (O := Oracle.none) (fun k ρ _ => I k ρ) (Q := fun o ρ _ => Q o ρ)
    hp0 hp1 (fun k ρ ⟨⟩ => ?_) s
  obtain ⟨v, hev, hz, hnz⟩ := hI k ρ
  refine ⟨v, fun st h c hρ hP _ hin => by
    rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hP hin, hz, fun hk => ?_⟩
  obtain ⟨hv, htri, hprob⟩ := hnz hk
  refine ⟨hv, ?_, ?_⟩
  · have hpost : outcomePostO (fun ρ' (_ : Unit) => ⨆ m, ⌜m ≤ k⌝ * I m ρ')
        (fun u ρ' _ => Q (.returned u) ρ') =
        fun o ρ' _ =>
          outcomePost (fun ρ'' => ⨆ m, ⌜m ≤ k⌝ * I m ρ'') (fun u => Q (.returned u)) o ρ' := by
      funext o ρ' _; cases o <;> rfl
    have hpre : (fun ρ' (_ : Unit) => ⌜ρ' = ρ ∧ () = ()⌝ * I k ρ') =
        (fun ρ' _ => ⌜ρ' = ρ⌝ * I k ρ') := by
      funext ρ' _; simp
    rw [hpre, hpost]
    exact triE_iff_otriE_none.mp htri
  · intro st ⟨⟩ h hf c hc hP hd hin hok hw
    obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
    have hle := hprob st h hf c hc (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd hin hok.addrOk hw
    have heq : {ω | ∃ c₁, OEndsAt Oracle.none w p ω body
          (outcomePostO (fun ρ' _ => ⨆ m, ⌜m < k⌝ * I m ρ')
            fun u ρ' _ => Q (.returned u) ρ') st () hf c₁} =
        {ω | ∃ c₁, EndsAt w p ω body
          (outcomePost (fun ρ' => ⨆ m, ⌜m < k⌝ * I m ρ')
            fun u => Q (.returned u)) st hf c₁} := by
      ext ω
      refine exists_congr fun c₁ => ?_
      have hpost : outcomePostO (fun ρ' (_ : Unit) => ⨆ m, ⌜m < k⌝ * I m ρ')
          (fun u ρ' _ => Q (.returned u) ρ') =
          fun o ρ' _ =>
            outcomePost (fun ρ'' => ⨆ m, ⌜m < k⌝ * I m ρ'') (fun u => Q (.returned u)) o ρ' := by
        funext o ρ' _; cases o <;> rfl
      rw [hpost]; exact oEndsAt_none_iff
    rwa [heq]

end TriE

end Vizing
