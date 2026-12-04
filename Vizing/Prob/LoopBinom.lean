module

public import Vizing.Prob.Tail
public import Vizing.Prob.OBinomBudgeted

/-!
# Binomial-domination tail bounds for geometric-progress `while` loops (Lemma 10.1)

This file provides both oracle-parametric (`OTriTail`) and non-oracle (`TriTail`) binomial
domination loop rules for a `while` loop whose iteration body costs at most `C` steps
deterministically and succeeds (strictly decreases `m` or returns) with probability at least `p`
given the past. All four `OTriTail` rules are derived directly from `OTriBinom.loop_budgeted`
(`Vizing/Prob/OBinomBudgeted.lean`) at `d₀ = e.size + 1`, and the non-oracle `TriTail` rules are
derived at `Oracle.none`:

* `OTriTail.loop_binom_iterations` / `TriTail.loop_binom_iterations`: exact binomial domination
  of the loop's cost after `N` iterations by `Bin(N, p)`.
* `OTriTail.loop_binom` / `TriTail.loop_binom`: parametric exponential tail for any `p ∈ (0, 1]`
  and `s : ℕ`.
* `OTriTail.loop_binom_of_tri` / `TriTail.loop_binom_of_tri`: convenience wrapper taking
  deterministic `OTri` / `Tri` for the per-iteration cost bound `C`.
* `OTriTail.loop_binom_lemma_10_1` / `TriTail.loop_binom_lemma_10_1`: the `p = 1 / 4`
  specialization invoking `Vizing.lemma_10_1_tail_prefix` directly.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Helper reducing fixed-cost loops to `OTriBinom.loop_budgeted` -/

private theorem loop_binom_to_otriBinom {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval}
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    (s : ℕ) :
    OTriBinom O w p (e.size + C + 1) pProb s (e.size + 1)
      (fun ρ ds => ⌜e.size + 1 = e.size + 1⌝ * I s ρ ds) (.loop e body)
      (fun _ _ o ρ ds => Q o ρ ds) := by
  let I' : ℕ → ℕ → Regs → σ → Assn := fun m d ρ ds => ⌜d = e.size + 1⌝ * I m ρ ds
  refine OTriBinom.loop_budgeted (C := C) (pEff := pProb) I'
    (Q := fun _ _ o ρ ds => Q o ρ ds) (fun m d ρ ds => ?_) s (e.size + 1)
  by_cases hd : d = e.size + 1
  · subst hd
    obtain ⟨v, hev, hz, hnz⟩ := hI m ρ ds
    have hev' : EvalsToO O.isPriv w ρ (I' m (e.size + 1) ρ ds) e v := by
      intro st h c hρ hP hok hin
      have hP' : (I m ρ ds * ⊤) h c := by
        obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hI', _⟩ := hP
        obtain ⟨_, hIm⟩ := Assn.pure_mul_apply.mp hI'
        exact ⟨h₁, h₂, c₁, c₂, hd, rfl, rfl, hIm, trivial⟩
      exact hev st h c hρ hP' hok hin
    refine ⟨v, hev', fun hv => ⟨le_rfl, fun h c H => hz hv h c (Assn.pure_mul_apply.mp H).2⟩,
      fun hv => Or.inr ?_⟩
    obtain ⟨hm0, hbody⟩ := hnz hv
    refine ⟨hm0, fun st h hf c hc hP hd_hf hin hok hw => ?_⟩
    obtain ⟨hρ, hI'⟩ := Assn.pure_mul_apply.mp hP
    obtain ⟨_, hIm⟩ := Assn.pure_mul_apply.mp hI'
    obtain ⟨hdet, hprob⟩ := hbody st h hf c hc
      (Assn.pure_mul_apply.mpr ⟨hρ, hρ ▸ hIm⟩) hd_hf hin hok hw
    refine ⟨fun ω => ?_, ?_⟩
    · obtain ⟨k, hkC, he⟩ := hdet ω
      refine ⟨k, hkC, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩
      cases o with
      | normal =>
        obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp H
        obtain ⟨hjle, hIj⟩ := Assn.pure_mul_apply.mp hj
        exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
          ⟨j, Assn.pure_mul_apply.mpr ⟨hjle, Assn.pure_mul_apply.mpr ⟨rfl, hIj⟩⟩⟩)
      | returned u =>
        exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
          ⟨m, Assn.pure_mul_apply.mpr ⟨le_rfl, H⟩⟩)
    · refine le_trans hprob (measure_mono fun ω ⟨k, he⟩ => ⟨k, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩)
      cases o with
      | normal =>
        obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp H
        obtain ⟨hjlt, hIj⟩ := Assn.pure_mul_apply.mp hj
        exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
          ⟨j, Assn.pure_mul_apply.mpr ⟨hjlt, Assn.pure_mul_apply.mpr ⟨rfl, hIj⟩⟩⟩)
      | returned u =>
        exact Assn.le_mul_gc _ h₁ c₁ ((Assn.iSup_apply _ _ _).mpr
          ⟨0, Assn.pure_mul_apply.mpr ⟨Nat.pos_of_ne_zero hm0, H⟩⟩)
  · refine ⟨1, ?_, fun h => absurd h one_ne_zero, fun _ => Or.inl ?_⟩
    · intro st h c _ hP _ _
      obtain ⟨_, _, _, _, _, _, _, hI', _⟩ := hP
      exact absurd (Assn.pure_mul_apply.mp hI').1 hd
    · intro st h hf c _ hP _ _ _ _
      exact absurd (Assn.pure_mul_apply.mp (Assn.pure_mul_apply.mp hP).2).1 hd

/-! ### Oracle-parametric binomial loop rules (`OTriTail`) -/

namespace OTriTail

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric exact binomial domination of a geometric-progress `while` loop**
(`Bin(N, p)`): if each iteration of `body` under oracle `O` costs at most `C` steps
deterministically and succeeds with probability at least `pProb` given the past, then the
probability that the loop takes more than `(e.size + 1) + N * (e.size + 1 + C)` steps is at most
`Pr[Bin(N, pProb) ≤ s - 1]`. -/
theorem loop_binom_iterations {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval}
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    {s : ℕ} {st₀ : State} {ds₀ : σ} {h₀ hf : Heap} {c₀ : ℤ}
    (hc₀ : c₀ ≤ 0) (hP₀ : I s st₀.regs ds₀ h₀ c₀)
    (hd₀ : h₀.Disjoint hf) (hin₀ : (h₀.union hf).In st₀.mem)
    (hok₀ : h₀.AddrOkO O.isPriv w) (hw₀ : WordsOk w st₀) (N : ℕ) :
    coins.real {ω | (((e.size + 1) + N * (e.size + 1 + C) : ℕ) : ENNReal) <
        costOfO O w p (.loop e body) Q st₀ ds₀ hf ω} ≤
      (bernoulliPi N pProb).real {z | ∑ i : Fin N, z i ≤ (s : ℝ) - 1} := by
  obtain ⟨W⟩ := loop_binom_to_otriBinom I hI s st₀ ds₀ h₀ hf c₀ hc₀
    (Assn.pure_mul_apply.mpr ⟨rfl, hP₀⟩) hd₀ hin₀ hok₀ hw₀
  let ℱ := stoppedFiltration (fun i ω => some (W.pos i ω)) fun i ω q₂ hq₂ => by
    simp only [Option.some.injEq] at hq₂
    exact ⟨W.pos i ω, hq₂ ▸ W.pos_mono i ω, rfl⟩
  have hsum_nat : ∀ ω, ∃ m : ℕ, ∑ i ∈ Finset.range N, W.X i ω = (m : ℝ) := fun ω => by
    induction N with
    | zero => exact ⟨0, by simp⟩
    | succ k ih =>
      rcases ih with ⟨m, hm⟩
      rw [Finset.sum_range_succ, hm]
      rcases W.X_bin k ω with h0 | h1
      · exact ⟨m, by simp [h0]⟩
      · exact ⟨m + 1, by simp [h1]⟩
  have hsub : {ω | (((e.size + 1) + N * (e.size + 1 + C) : ℕ) : ENNReal) <
        costOfO O w p (.loop e body) Q st₀ ds₀ hf ω} ⊆
      {ω | ∑ i ∈ Finset.range N, W.X i ω ≤ (s : ℝ) - 1} := by
    intro ω hω
    cases hdN : W.done N ω with
    | true =>
      exfalso
      obtain ⟨o, st', ds', cost, h', m', d', hr, _, hq, hd', hin', hok', _, hcost⟩ :=
        W.end_ok ω N hdN
      have hused := usedSteps_le W.done N ω
      have hend : OEndsAt O w p ω (.loop e body) Q st₀ ds₀ hf cost :=
        ⟨o, st', ds', h', hr, hq, hd', hin', hok'⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend, Nat.cast_lt] at hω
      have hmul : usedSteps W.done N ω * (e.size + C + 1) ≤ N * (e.size + 1 + C) :=
        le_trans (Nat.mul_le_mul_right _ hused) (le_of_eq (by ring))
      have hcost' : cost ≤ e.size + 1 + usedSteps W.done N ω * (e.size + C + 1) := by omega
      omega
    | false =>
      have hlt := W.not_done_bound ω N hdN
      obtain ⟨m, hm⟩ := hsum_nat ω
      have hms : m < s := by rw [hm] at hlt; exact Nat.cast_lt.mp hlt
      have hm1 : (m : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hms
      show ∑ i ∈ Finset.range N, W.X i ω ≤ (s : ℝ) - 1
      linarith
  exact (measureReal_mono hsub).trans
    (binomial_domination_of_setIntegral ℱ N pProb (fun i _ => W.X_meas i)
      (fun i _ => W.X_bin i) (fun i _ => W.X_cond i) ((s : ℝ) - 1))

/-- **Oracle-parametric exponential tail for a geometric-progress `while` loop via binomial
domination**: for any `pProb ∈ (0, 1]` and `s : ℕ`,
`Pr[cost ≥ (1 + δ) * ((e.size + 1) + (2 * s / pProb) * (e.size + 1 + C))] ≤ exp(-δ * s)`. -/
theorem loop_binom {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    (s : ℕ) :
    OTriTail O w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (s : ℝ) := by
  have htail := (loop_binom_to_otriBinom I hI s).to_otriTail hp
  refine htail.conseq (fun ρ ds h c H => Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨rfl, H⟩))
    (fun o ρ ds h c H => by
      obtain ⟨_, hm⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨_, hd⟩ := (Assn.iSup_apply _ _ _).mp hm
      exact Assn.le_mul_gc _ h c hd)
    (le_of_eq (by push_cast; ring)) le_rfl

/-- Convenience wrapper for `OTriTail.loop_binom` when the deterministic per-iteration bound `C`
is supplied as a standard WordRAM `OTri`. -/
theorem loop_binom_of_tri {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI_zero : ∀ m ρ ds, Assn.ZeroCredit (I m ρ ds))
    (hQ_zero : ∀ u ρ ds, Assn.ZeroCredit (Q (.returned u) ρ ds))
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        OTri O w p (fun ρ' ds' => $ (C : ℤ) * (⌜ρ' = ρ ∧ ds' = ds⌝ * I m ρ' ds')) body
          (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
            fun u ρ' ds' => Q (.returned u) ρ' ds') ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    (s : ℕ) :
    OTriTail O w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (s : ℝ) := by
  refine loop_binom I hp (fun m ρ ds => ?_) s
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ ds
  refine ⟨v, hev, hz, fun hv => ?_⟩
  obtain ⟨hm0, htri, hprob⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw =>
    ⟨fun ω => ?_, hprob st h hf c hc hpre hd hin hok hw⟩⟩
  obtain ⟨hρ, hIm⟩ := Assn.pure_mul_apply.mp hpre
  have hpre' : ($ (C : ℤ) * (⌜st.regs = ρ ∧ ds = ds⌝ * I m st.regs ds)) h ((C : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by
      have h1 : (⌜st.regs = ρ ∧ ds = ds⌝ * I m st.regs ds) h c :=
        Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hIm⟩
      simpa using h1)
  have he : OEndsOk O w p ω body
      (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
        fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf ((C : ℤ) + c) :=
    htri st ds ω h hf _ hpre' hd hin hok hw
  have hpost_zero : ∀ o ρ' ds', Assn.ZeroCredit
      (outcomePostO (fun ρ'' ds'' => ⨆ j, ⌜j ≤ m⌝ * I j ρ'' ds'')
        (fun u ρ'' ds'' => Q (.returned u) ρ'' ds'') o ρ' ds') := fun o ρ' ds' => by
    cases o with
    | normal =>
      exact Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (hI_zero _ _ _)
    | returned u => exact hQ_zero u ρ' ds'
  obtain ⟨k, hkC, hk⟩ := OEndsAt.of_oEndsOk (he.mono_credits (c' := (C : ℤ)) (by omega)) hpost_zero
  exact ⟨k, Int.ofNat_le.mp hkC, hk⟩

/-- **Oracle-parametric general-`pEff` Lemma 10.1 binomial loop tail**: works for any per-attempt
success probability `pProb > 0` (including rejection-sampling probabilities `< 1 / 4` from
`randBelowMask`), whenever `lam / 100 ≤ s`. -/
theorem loop_binom_lemma_10_1_of_p {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    {s : ℕ} {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    OTriTail O w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (lam / 100) := by
  have htail := (loop_binom_to_otriBinom (pProb := pProb) I hI s).to_otriTail_lemma_10_1_of_p hp hlam
  refine htail.conseq (fun ρ ds h c H => Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨rfl, H⟩))
    (fun o ρ ds h c H => by
      obtain ⟨_, hm⟩ := (Assn.iSup_apply _ _ _).mp H
      obtain ⟨_, hd⟩ := (Assn.iSup_apply _ _ _).mp hm
      exact Assn.le_mul_gc _ h c hd)
    (le_of_eq (by push_cast; ring)) le_rfl

/-- **Oracle-parametric binomial loop tail at `p = 1 / 4`**, derived directly from
`OTriTail.loop_binom_lemma_10_1_of_p`. -/
theorem loop_binom_lemma_10_1 {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {C : ℕ}
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k) ∧
          ENNReal.ofReal (1 / 4 : ℝ) ≤ coins {ω | ∃ k, OEndsAt O w p ω body
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              fun u ρ' ds' => Q (.returned u) ρ' ds') st ds hf k})))
    {s : ℕ} (_hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    OTriTail O w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (8 * (s : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (lam / 100) := by
  let pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have h := loop_binom_lemma_10_1_of_p (pProb := pQuarter) I (by norm_num) hI hlam
  have heq : 2 * (s : ℝ) / (pQuarter : ℝ) = 8 * (s : ℝ) := by simp [pQuarter]; ring
  simpa only [heq] using h

end OTriTail

/-! ### Non-oracle specialization at `Oracle.none` (`TriTail`) -/

private theorem lift_hI_none {w : ℕ} {p : Program} {e : Expr} {body : Stmt}
    {I : ℕ → Regs → Assn} {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval}
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k}))) :
    ∀ m ρ (_ : Unit), ∃ v, EvalsToO Oracle.none.isPriv w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO Oracle.none.isPriv w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, OEndsAt Oracle.none w p ω body
            (outcomePostO (fun ρ' _ => ⨆ j, ⌜j ≤ m⌝ * I j ρ')
              fun u ρ' _ => Q (.returned u) ρ') st () hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, OEndsAt Oracle.none w p ω body
            (outcomePostO (fun ρ' _ => ⨆ j, ⌜j < m⌝ * I j ρ')
              fun u ρ' _ => Q (.returned u) ρ') st () hf k})) := by
  intro m ρ ⟨⟩
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, fun st h c hρ hP _ hin => by
    rw [Oracle.none_isPriv, Expr.evalOut_false]; exact hev st h c hρ hP hin, hz, fun hv => ?_⟩
  obtain ⟨hm0, hbody⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw => ?_⟩
  obtain ⟨hdet, hprob⟩ := hbody st h hf c hc hpre hd hin hok.addrOk hw
  have hpost : ∀ (R : Regs → Assn),
      outcomePostO (fun ρ' (_ : Unit) => R ρ') (fun u ρ' _ => Q (.returned u) ρ') =
        fun o ρ' _ => outcomePost R (fun u => Q (.returned u)) o ρ' := fun R => by
    funext o ρ' _; cases o <;> rfl
  refine ⟨fun ω => ?_, ?_⟩
  · obtain ⟨k, hkC, hk⟩ := hdet ω
    exact ⟨k, hkC, by rw [hpost]; exact oEndsAt_none_iff.mpr hk⟩
  · refine le_trans hprob (measure_mono fun ω ⟨k, hk⟩ => ⟨k, ?_⟩)
    rw [hpost]; exact oEndsAt_none_iff.mpr hk

namespace TriTail

variable {w : ℕ} {p : Program}

/-- **Exact binomial domination of a geometric-progress `while` loop** (`Bin(N, p)`):
if each iteration of `body` costs at most `C` steps deterministically and succeeds with probability
at least `pProb` given the past, then the probability that the loop takes more than
`(e.size + 1) + N * (e.size + 1 + C)` steps is at most `Pr[Bin(N, pProb) ≤ s - 1]`. -/
theorem loop_binom_iterations {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval}
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k})))
    {s : ℕ}
    {st₀ : State} {h₀ hf : Heap} {c₀ : ℤ} (hc₀ : c₀ ≤ 0) (hP₀ : I s st₀.regs h₀ c₀)
    (hd₀ : h₀.Disjoint hf) (hin₀ : (h₀.union hf).In st₀.mem) (hok₀ : h₀.AddrOk w) (hw₀ : WordsOk w st₀)
    (N : ℕ) :
    coins.real {ω | (((e.size + 1) + N * (e.size + 1 + C) : ℕ) : ENNReal) <
        costOf w p (.loop e body) Q st₀ hf ω} ≤
      (bernoulliPi N pProb).real {z | ∑ i : Fin N, z i ≤ (s : ℝ) - 1} := by
  have hO := OTriTail.loop_binom_iterations (O := Oracle.none) (fun m ρ _ => I m ρ)
    (Q := fun o ρ _ => Q o ρ) (ds₀ := ()) (lift_hI_none hI) hc₀ hP₀ hd₀ hin₀
    (fun a v ha => ⟨hok₀ a v ha, rfl⟩) hw₀ N
  have heq : {ω | (((e.size + 1) + N * (e.size + 1 + C) : ℕ) : ENNReal) <
        costOf w p (.loop e body) Q st₀ hf ω} =
      {ω | (((e.size + 1) + N * (e.size + 1 + C) : ℕ) : ENNReal) <
        costOfO Oracle.none w p (.loop e body) (fun o ρ _ => Q o ρ) st₀ () hf ω} := by
    ext ω; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, costOfO_none]
  rwa [heq]

/-- **Parametric exponential tail for a geometric-progress `while` loop via binomial domination**
(proved via `Vizing.binomial_domination_of_setIntegral` and
`Vizing.binomial_lower_tail_le`):
for any `pProb ∈ (0, 1]` and any `s : ℕ`,
`Pr[cost ≥ (1 + δ) * ((e.size + 1) + (2 * s / pProb) * (e.size + 1 + C))] ≤ exp(-δ * s)`. -/
theorem loop_binom {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k})))
    (s : ℕ) :
    TriTail w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (s : ℝ) :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.loop_binom (O := Oracle.none) (fun m ρ _ => I m ρ) (Q := fun o ρ _ => Q o ρ)
      hp (lift_hI_none hI) s)

/-- Convenience wrapper for `TriTail.loop_binom` when the deterministic per-iteration bound `C` is
supplied as a standard WordRAM `Tri`. -/
theorem loop_binom_of_tri {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI_zero : ∀ m ρ, Assn.ZeroCredit (I m ρ))
    (hQ_zero : ∀ u ρ, Assn.ZeroCredit (Q (.returned u) ρ))
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        Tri w p (fun ρ' => $ (C : ℤ) * (⌜ρ' = ρ⌝ * I m ρ')) body
          (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k})))
    (s : ℕ) :
    TriTail w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (s : ℝ) := by
  refine loop_binom I hp (fun m ρ => ?_) s
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
  refine ⟨v, hev, hz, fun hv => ?_⟩
  obtain ⟨hm0, htri, hprob⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw =>
    ⟨fun ω => ?_, hprob st h hf c hc hpre hd hin hok hw⟩⟩
  have hpre' : ($ (C : ℤ) * (⌜st.regs = ρ⌝ * I m st.regs)) h ((C : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by simpa using hpre)
  have he : EndsOk w p ω body
      (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf ((C : ℤ) + c) :=
    htri st ω h hf _ hpre' hd hin hok hw
  have hpost_zero : ∀ o ρ', Assn.ZeroCredit
      (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') (fun u => Q (.returned u)) o ρ') := fun o ρ' => by
    cases o with
    | normal =>
      exact Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (hI_zero _ _)
    | returned u => exact hQ_zero u ρ'
  obtain ⟨k, hkC, hk⟩ := EndsAt.of_endsOk (he.mono_credits (c' := (C : ℤ)) (by omega)) hpost_zero
  exact ⟨k, Int.ofNat_le.mp hkC, hk⟩

/-- **General-`pEff` Lemma 10.1 binomial loop tail** for a single non-oracle loop. -/
theorem loop_binom_lemma_10_1_of_p {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {C : ℕ} {pProb : unitInterval} (hp : 0 < (pProb : ℝ))
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf k) ∧
          ENNReal.ofReal (pProb : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k})))
    {s : ℕ} {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    TriTail w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (2 * (s : ℝ) / (pProb : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (lam / 100) :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.loop_binom_lemma_10_1_of_p (O := Oracle.none) (fun m ρ _ => I m ρ)
      (Q := fun o ρ _ => Q o ρ) hp (lift_hI_none (pProb := pProb) hI) hlam)

/-- **Binomial loop tail at `p = 1 / 4`**, derived directly from `TriTail.loop_binom_lemma_10_1_of_p`. -/
theorem loop_binom_lemma_10_1 {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn)
    {Q : Outcome → Regs → Assn} {C : ℕ}
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m st.regs) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOk w → WordsOk w st →
          (∀ ω, ∃ k ≤ C, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * I j ρ') fun u => Q (.returned u)) st hf k) ∧
          ENNReal.ofReal (1 / 4 : ℝ) ≤ coins {ω | ∃ k, EndsAt w p ω body
            (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u)) st hf k})))
    {s : ℕ} (hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    TriTail w p (I s) (.loop e body) Q
      (((e.size + 1 : ℕ) : ℝ) + (8 * (s : ℝ)) * ((e.size + 1 + C : ℕ) : ℝ))
      (lam / 100) := by
  let pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  exact triTail_iff_otriTail_none.mpr
    (OTriTail.loop_binom_lemma_10_1 (O := Oracle.none) (fun m ρ _ => I m ρ)
      (Q := fun o ρ _ => Q o ρ) (lift_hI_none (pProb := pQuarter) hI) hs hlam)

end TriTail

end Vizing
