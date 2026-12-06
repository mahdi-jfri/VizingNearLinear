module

public import Vizing.Prob.CostRV
public import WordRAM.Sep.OracleProbSpec
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Oracle-parametric exponential-tail separation logic (`OTriTail`, `OMeetsTail`) and union bounds

Lifts `TriTail` / `MeetsTail` to an arbitrary `Oracle σ` (`WordRAM/Oracle.lean`):

* `OTriTail O w p P s Q α β`: for every valid `(st, ds, h, hf, c)` with `c ≤ 0` and
  `P st.regs ds h c`, and every `δ > 0`,
  `coins {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} ≤ ENNReal.ofReal (Real.exp (-δ * β))`.
* `OMeetsTail O w p f S a b`: procedure-level form over `OSpec σ α`, handling both oracle calls
  (`O.call f = some fn`) and normal procedures (`O.call f = none`).
* Structural/control rules (`of_otri`, `mono_bound`, `mono_pre`, `mono_post`, `post_gc`, `frame`,
  `gc_pre`, `conseq`, `pure_pre`, `exists_pre`, `of_regs`, `of_oracle`, `of_wordFact`, `to_otriP`,
  `cond`, `call`, `seq_det_left`, `seq_det_right`), oracle transfer (`transfer`, `OMeetsTail.transfer`,
  `OMeetsTail.of_priv`), and direct fresh-bits union bounds (`union_seq`, `union_loop`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal BigOperators

universe u

/-! ### Definitions -/

/-- **Oracle-parametric exponential-tail separation-logic triple**: for every `δ > 0`,
`Pr[costOfO ≥ (1 + δ) * α] ≤ exp(-δ * β)`. -/
def OTriTail {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (P : Regs → σ → Assn) (s : Stmt)
    (Q : Outcome → Regs → σ → Assn) (α β : ℝ) : Prop :=
  ∀ st ds h hf c, c ≤ 0 → P st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
    h.AddrOkO O.isPriv w → WordsOk w st → ∀ δ : ℝ, 0 < δ →
      coins {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} ≤
        ENNReal.ofReal (Real.exp (-δ * β))

/-- **Procedure-level oracle exponential-tail specification.**
When `O.call f = some fn`, `f` is answered deterministically by `fn` at cost `argsSize args + 1`
(requiring `0 ≤ a x args ds`); when `O.call f = none`, `p.procs[f]?` satisfies `OTriTail`. -/
def OMeetsTail {σ : Type} {α : Type u} (O : Oracle σ) (w : ℕ) (p : Program) (f : ℕ)
    (S : OSpec σ α) (a b : α → List ℕ → σ → ℝ) : Prop :=
  match O.call f with
  | some fn =>
    ∀ x args ds h hf c, c ≤ 0 → S.pre x args ds h c → h.Disjoint hf → h.AddrOkO O.isPriv w →
      ∀ mem, (h.union hf).In mem → (∀ addr, mem addr < 2 ^ w) → (∀ v ∈ args, v < 2 ^ w) →
      0 ≤ a x args ds ∧
      ∃ u ds', fn ds args = some (u, ds') ∧ u < 2 ^ w ∧
        ∃ h', (S.post x args ds u ds' * Assn.gc) h' 0 ∧
          h'.Disjoint hf ∧ (h'.union hf).In mem ∧ h'.AddrOkO O.isPriv w
  | none =>
    ∃ body, p.procs[f]? = some body ∧ ∀ x args ds₀,
      OTriTail O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds') (a x args ds₀) (b x args ds₀)

/-- Helper: `outcomePost` for oracle-state-indexed postconditions. -/
def oOutcomePost {σ : Type} (N : Regs → σ → Assn) (R : ℕ → Regs → σ → Assn) :
    Outcome → Regs → σ → Assn
  | .normal, ρ, ds => N ρ ds
  | .returned v, ρ, ds => R v ρ ds

/-! ### Structural and control rules for `OTriTail` -/

namespace OTriTail

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}

/-- Lift a deterministic `OTri` with cost `C` (and `ZeroCredit` post) into `OTriTail` for any
`α > 0` with `C ≤ α` and any `β : ℝ`. -/
theorem of_otri {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {C : ℕ} {α β : ℝ}
    (hα : 0 < α) (hC : (C : ℝ) ≤ α)
    (ht : OTri O w p (fun ρ ds => $ (C : ℤ) * P ρ ds) s Q)
    (hQ : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds)) :
    OTriTail O w p P s Q α β := by
  intro st ds h hf c hc hPre hd hin hok hw δ hδ
  have hpre' : ($ (C : ℤ) * P st.regs ds) h ((C : ℤ) + c) :=
    Assn.credits_mul_apply.mpr (by simpa using hPre)
  have hempty : {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have he : OEndsOk O w p ω s Q st ds hf ((C : ℤ) + c) := ht st ds ω h hf _ hpre' hd hin hok hw
    have hcost := costOfO_le_of_oEndsOk (he.mono_credits (c' := (C : ℤ)) (by omega)) hQ
    have hlt : (C : ENNReal) < ENNReal.ofReal ((1 + δ) * α) := by
      rw [← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by nlinarith)
    exact lt_of_le_of_lt hcost hlt
  rw [hempty, measure_empty]
  exact zero_le

theorem mono_bound {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α α' β β' : ℝ}
    (ht : OTriTail O w p P s Q α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    OTriTail O w p P s Q α' β' := by
  intro st ds h hf c hc hP hd hin hok hw δ hδ
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * α') ≤ costOfO O w p s Q st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} := fun ω hω =>
    le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hα (by linarith))) hω
  calc coins {ω | ENNReal.ofReal ((1 + δ) * α') ≤ costOfO O w p s Q st ds hf ω}
      ≤ coins {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp (-δ * β)) := ht st ds h hf c hc hP hd hin hok hw δ hδ
    _ ≤ ENNReal.ofReal (Real.exp (-δ * β')) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))

theorem mono_pre {P P' : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s Q α β) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds) :
    OTriTail O w p P' s Q α β :=
  fun st ds h hf c hc hP' => ht st ds h hf c hc (hP _ _ _ _ hP')

theorem mono_post {P : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s Q α β) (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) :
    OTriTail O w p P s Q' α β := by
  intro st ds h hf c hc hP hd hin hok hw δ hδ
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q' st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} := fun ω hω =>
    le_trans hω (costOfO_mono_post hQ)
  exact le_trans (measure_mono hsub) (ht st ds h hf c hc hP hd hin hok hw δ hδ)

theorem post_gc {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s (fun o ρ ds => Q o ρ ds * Assn.gc) α β) :
    OTriTail O w p P s Q α β :=
  ht.mono_post fun _ _ _ => le_rfl

/-- **Frame rule for `OTriTail`**, for any `ZeroCredit` frame `R`. -/
theorem frame {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s Q α β) {R : Assn} (hR : Assn.ZeroCredit R) :
    OTriTail O w p (fun ρ ds => P ρ ds * R) s (fun o ρ ds => Q o ρ ds * R) α β := by
  intro st ds h hf c hc hpre hd hin hok hw δ hδ
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hR₂⟩ := hpre
  have hc₂ : c₂ = 0 := hR h₂ c₂ hR₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO O w p s (fun o ρ ds' => Q o ρ ds' * R) st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds (h₂.union hf) ω} := fun ω hω =>
    le_trans hω (costOfO_frame (O := O) (w := w) (p := p) (s := s) (Q := Q) (st := st) (ds := ds)
      (ω := ω) hR₂ (by omega) hok.2 hd.2)
  exact le_trans (measure_mono hsub)
    (ht st ds h₁ (h₂.union hf) c₁ hc₁ hP (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw δ hδ)

/-- Garbage in the precondition may be discarded. -/
theorem gc_pre {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s Q α β) : OTriTail O w p (fun ρ ds => P ρ ds * Assn.gc) s Q α β := by
  intro st ds h hf c hc hpre hd hin hok hw δ hδ
  obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hP, hc₂⟩ := hpre
  have h2 : 0 ≤ c₂ := hc₂
  have hc₁ : c₁ ≤ 0 := by omega
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.union_assoc] at hin
  rw [Heap.addrOkO_union] at hok
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds (h₂.union hf) ω} := fun ω hω => by
    refine le_trans hω (le_trans (costOfO_mono_post fun _ _ _ => le_rfl) ?_)
    exact costOfO_frame (show Assn.gc h₂ 0 from le_rfl) le_rfl hok.2 hd.2
  exact le_trans (measure_mono hsub)
    (ht st ds h₁ (h₂.union hf) c₁ hc₁ hP (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw δ hδ)

/-- **Consequence** with affine entailment on both sides and looser tail parameters. -/
theorem conseq {P P' : Regs → σ → Assn} {Q Q' : Outcome → Regs → σ → Assn} {α α' β β' : ℝ}
    (ht : OTriTail O w p P s Q α β) (hP : ∀ ρ ds, P' ρ ds ≤ P ρ ds * Assn.gc)
    (hQ : ∀ o ρ ds, Q o ρ ds ≤ Q' o ρ ds * Assn.gc) (hα : α ≤ α') (hβ : β' ≤ β) :
    OTriTail O w p P' s Q' α' β' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_bound hα hβ

theorem pure_pre {φ : Prop} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : φ → OTriTail O w p P s Q α β) : OTriTail O w p (fun ρ ds => ⌜φ⌝ * P ρ ds) s Q α β := by
  intro st ds h hf c hc hP
  obtain ⟨hφ, hP⟩ := Assn.pure_mul_apply.mp hP
  exact ht hφ st ds h hf c hc hP

theorem exists_pre {ι : Sort*} {P : ι → Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {α β : ℝ} (ht : ∀ x, OTriTail O w p (P x) s Q α β) :
    OTriTail O w p (fun ρ ds => ⨆ x, P x ρ ds) s Q α β := by
  intro st ds h hf c hc hP
  obtain ⟨x, hx⟩ := (Assn.iSup_apply _ h c).mp hP
  exact ht x st ds h hf c hc hx

theorem of_regs {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → OTriTail O w p (fun ρ ds => ⌜ρ = ρ₀⌝ * P ρ ds) s Q α β) :
    OTriTail O w p P s Q α β := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht st.regs hw.1 st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_oracle {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : ∀ ds₀, OTriTail O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ ds) s Q α β) :
    OTriTail O w p P s Q α β := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht ds st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin hok hw

theorem of_wordFact {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {φ : Prop} {α β : ℝ}
    (hφ : ∀ ρ ds, WordFact w (P ρ ds) φ) (ht : φ → OTriTail O w p P s Q α β) :
    OTriTail O w p P s Q α β := by
  intro st ds h hf c hc hP hd hin hok hw
  exact ht (hφ _ _ h c hP hok.addrOk st.mem hin.of_union_left hw.2) st ds h hf c hc hP hd hin hok hw

/-- **Convert `OTriTail` into `OTriP`** at any `δ > 0` and integer budget `T` with
`(1 + δ) * α ≤ T + 1`. -/
theorem to_otriP {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {α β : ℝ}
    (ht : OTriTail O w p P s Q α β) (hP : ∀ ρ ds, Assn.ZeroCredit (P ρ ds))
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * α ≤ (T + 1 : ℕ)) :
    OTriP O w p (fun ρ ds => $ (T : ℤ) * P ρ ds) s Q (ENNReal.ofReal (Real.exp (-δ * β))) := by
  intro st ds h hf c hpre hd hin hok hw
  have hP' : P st.regs ds h (c - (T : ℤ)) := Assn.credits_mul_apply.mp hpre
  have hcT : c - (T : ℤ) = 0 := hP st.regs ds h (c - (T : ℤ)) hP'
  have hsub : {ω | ¬ OEndsOk O w p ω s Q st ds hf c} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s Q st ds hf ω} := by
    intro ω hω
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    have hfin : costOfO O w p s Q st ds hf ω < ⊤ := lt_trans hlt ENNReal.ofReal_lt_top
    obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hfin
    rw [costOfO_eq_nat_iff.mpr hk] at hlt
    have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) :=
      lt_of_lt_of_le hlt (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hT)
    have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
    exact hω (hk.to_oEndsOk (by omega))
  exact le_trans (measure_mono hsub) (ht st ds h hf _ (by omega) hP' hd hin hok hw δ hδ)

/-- **Transfer `OTriTail` between two oracles with the same `isPriv`** when `s` never reaches an
oracle index of either. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ds₁ : σ₁) (ds₂ : σ₂)
    (hall : s.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none))
    (ht : OTriTail O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * P ρ) s (fun o ρ _ => Q o ρ) α β) :
    OTriTail O₂ w p (fun ρ ds => ⌜ds = ds₂⌝ * P ρ) s (fun o ρ ds' => ⌜ds' = ds₂⌝ * Q o ρ) α β := by
  intro st ds h hf c hc hpre hd hin hok hw δ hδ
  obtain ⟨rfl, hP⟩ := Assn.pure_mul_apply.mp hpre
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO O₂ w p s (fun o ρ ds' => ⌜ds' = ds⌝ * Q o ρ) st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO O₁ w p s (fun o ρ _ => Q o ρ) st ds₁ hf ω} := fun ω hω =>
    le_trans hω (costOfO_transfer hpriv hall)
  exact le_trans (measure_mono hsub)
    (ht st ds₁ h hf c hc (Assn.pure_mul_apply.mpr ⟨rfl, hP⟩) hd hin (hpriv ▸ hok) hw δ hδ)

/-- **Conditional rule for `OTriTail`**. -/
theorem cond {e : Expr} {s₁ s₂ : Stmt} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn}
    {v : ℕ} {α β : ℝ}
    (hev : ∀ ρ ds, EvalsToO O.isPriv w ρ (P ρ ds) e v)
    (h1 : v ≠ 0 → OTriTail O w p P s₁ Q α β)
    (h2 : v = 0 → OTriTail O w p P s₂ Q α β) :
    OTriTail O w p P (.cond e s₁ s₂) Q (α + (e.size + 1 : ℕ)) β := by
  intro st ds h hf c hc hPre hd hin hok hw δ hδ
  have hval : e.evalOut w O.isPriv st = some v := (hev st.regs ds).eval rfl hPre hok hin.of_union_left
  have hbr : ∀ (s' : Stmt), (∀ ω o st' ds' k, RunsO O w p ω s' st ds o st' ds' k →
        RunsO O w p ω (.cond e s₁ s₂) st ds o st' ds' (e.size + k + 1)) →
      OTriTail O w p P s' Q α β →
      coins {ω | ENNReal.ofReal ((1 + δ) * (α + (e.size + 1 : ℕ))) ≤
          costOfO O w p (.cond e s₁ s₂) Q st ds hf ω} ≤ ENNReal.ofReal (Real.exp (-δ * β)) := by
    intro s' hstep hs'
    have hsub : {ω | ENNReal.ofReal ((1 + δ) * (α + (e.size + 1 : ℕ))) ≤
          costOfO O w p (.cond e s₁ s₂) Q st ds hf ω} ⊆
        {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s' Q st ds hf ω} := by
      intro ω hω
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp (lt_trans hlt ENNReal.ofReal_lt_top)
      obtain ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩ := hk
      have hcond : OEndsAt O w p ω (.cond e s₁ s₂) Q st ds hf (e.size + k + 1) :=
        ⟨o, st', ds', h', hstep ω o st' ds' k hrun, hq, hd', hin', hok'⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hcond] at hω
      rw [costOfO_eq_nat_iff.mpr ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩] at hlt
      have hk' : (k : ℝ) < (1 + δ) * α := by
        have hpos : 0 < (1 + δ) * α := by
          by_contra hnp; push Not at hnp
          rw [ENNReal.ofReal_of_nonpos hnp] at hlt; exact not_lt_zero hlt
        rw [← ENNReal.ofReal_natCast] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt
      have hge' : (1 + δ) * (α + (e.size + 1 : ℕ)) ≤ ((e.size + k + 1 : ℕ) : ℝ) := by
        rw [← ENNReal.ofReal_natCast] at hω
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hω
      push_cast at hge'; nlinarith
    exact le_trans (measure_mono hsub) (hs' st ds h hf c hc hPre hd hin hok hw δ hδ)
  by_cases hv : v = 0
  · exact hbr s₂ (fun _ _ _ _ _ hr => runsO_cond_iff.mpr ⟨v, _, hval, by simpa [hv] using hr, rfl⟩) (h2 hv)
  · exact hbr s₁ (fun _ _ _ _ _ hr => runsO_cond_iff.mpr ⟨v, _, hval, by simpa [hv] using hr, rfl⟩) (h1 hv)

/-- **Unified procedure call rule for `OTriTail`**: handles both oracle procedures
(`O.call f = some fn`, deterministic cost `argsSize es + 1`) and normal procedures
(`O.call f = none`). -/
theorem call {ι : Type u} {S : OSpec σ ι} {a b : ι → List ℕ → σ → ℝ} {f r : ℕ} {es : List Expr}
    {x : ι} {vs : List ℕ} {ρ : Regs} {ds : σ} {F : Assn}
    (hS : OMeetsTail O w p f S a b) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgsO O.isPriv w ρ (S.pre x vs ds * F) es vs) :
    OTriTail O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * (S.pre x vs ds * F)) (.call r f es)
      (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs ds v ds' * F))
      (a x vs ds + (argsSize es + 1 : ℕ)) (b x vs ds) := by
  unfold OMeetsTail at hS
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hS
    intro st ds₀ h hf c hc hpre hd hin hok hw δ hδ
    obtain ⟨⟨rfl, rfl⟩, hSF⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hPre, hF₂⟩ := hSF
    have hc₂ : c₂ = 0 := hF h₂ c₂ hF₂
    have hc₁ : c₁ ≤ 0 := by omega
    have hvs := hev.eval rfl (Assn.mul_intro hd₁₂ hPre hF₂) hok hin.of_union_left
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.union_assoc] at hin
    rw [Heap.addrOkO_union] at hok
    obtain ⟨ha0, u, ds', hfn, hu, h', hq, hd', hin', hok'⟩ :=
      hS x vs ds₀ h₁ (h₂.union hf) c₁ hc₁ hPre (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩)
        hok.1 st.mem hin hw.2 (evalArgsOut_lt hw.1 hw.2 hvs)
    rw [Heap.disjoint_union_right] at hd'
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost, hcg⟩ := hq
    have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
    have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
    have hempty : {ω | ENNReal.ofReal ((1 + δ) * (a x vs ds₀ + (argsSize es + 1 : ℕ))) ≤
        costOfO O w p (.call r f es)
          (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ *
            (S.post x vs ds₀ v ds' * F)) st ds₀ hf ω} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hcall : RunsO O w p ω (.call r f es) st ds₀ .normal
          { st with regs := Function.update st.regs r u } ds' (argsSize es + 1) :=
        (runsO_call_oracle_iff hO).mpr ⟨vs, u, hvs, hfn, hu, rfl, rfl, rfl⟩
      have hend : OEndsAt O w p ω (.call r f es)
          (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ *
            (S.post x vs ds₀ v ds' * F)) st ds₀ hf (argsSize es + 1) := by
        refine ⟨.normal, { st with regs := Function.update st.regs r u }, ds',
          (hp.union h₂).union hg, hcall, ?_, ?_, ?_, ?_⟩
        · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
            Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
          · dsimp only; rw [Assn.iSup_apply]
            exact ⟨u, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost hF₂⟩⟩
          · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
        · exact Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
        · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
            have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
              rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
            rw [hcomm, Heap.union_assoc]
          rwa [hunion]
        · rw [Heap.addrOkO_union] at hok' ⊢
          exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩
      rw [costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast]
      have hpos_arg : (0 : ℝ) < ((argsSize es + 1 : ℕ) : ℝ) := by positivity
      exact (ENNReal.ofReal_lt_ofReal_iff (by nlinarith)).mpr (by nlinarith)
    rw [hempty, measure_empty]; exact zero_le
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, hspec⟩ := hS
    intro st ds₀ h hf c hc hpre hd hin hok hw δ hδ
    obtain ⟨⟨rfl, rfl⟩, hSF⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hPre, hF₂⟩ := hSF
    have hc₂ : c₂ = 0 := hF h₂ c₂ hF₂
    have hc₁ : c₁ ≤ 0 := by omega
    have hvs := hev.eval rfl (Assn.mul_intro hd₁₂ hPre hF₂) hok hin.of_union_left
    let st₀ : State := startState vs st.mem st.pos
    have hw₀ : WordsOk w st₀ := wordsOk_startState (evalArgsOut_lt hw.1 hw.2 hvs) hw.2
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.union_assoc] at hin
    rw [Heap.addrOkO_union] at hok
    have hsub : {ω | ENNReal.ofReal ((1 + δ) * (a x vs ds₀ + (argsSize es + 1 : ℕ))) ≤
          costOfO O w p (.call r f es)
            (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ *
              (S.post x vs ds₀ v ds' * F)) st ds₀ hf ω} ⊆
        {ω | ENNReal.ofReal ((1 + δ) * a x vs ds₀) ≤
          costOfO O w p body (fun o _ ds' => S.post x vs ds₀ o.value ds') st₀ ds₀ (h₂.union hf) ω} := by
      intro ω hω
      by_contra hlt
      rw [Set.mem_ofPred_eq, not_le] at hlt
      obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp (lt_trans hlt ENNReal.ofReal_lt_top)
      obtain ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩ := hk
      rw [Heap.disjoint_union_right] at hd'
      obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost, hcg⟩ := hq
      have hd_hp : hp.Disjoint h₂ ∧ hg.Disjoint h₂ := Heap.disjoint_union_left.mp hd'.1
      have hd_hf : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd'.2
      have hcall : RunsO O w p ω (.call r f es) st ds₀ .normal
          { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos } ds'
          (argsSize es + k + 1) :=
        (runsO_call_proc_iff hO).mpr ⟨vs, body, o, st', k, hvs, hproc, hrun, rfl, rfl, rfl⟩
      have hend : OEndsAt O w p ω (.call r f es)
          (fun o ρ' ds' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update st.regs r v⌝ *
            (S.post x vs ds₀ v ds' * F)) st ds₀ hf (argsSize es + k + 1) := by
        refine ⟨.normal, { mem := st'.mem, regs := Function.update st.regs r o.value, pos := st'.pos },
          ds', (hp.union h₂).union hg, hcall, ?_, ?_, ?_, ?_⟩
        · refine ⟨hp.union h₂, hg, cp + c₂, cg - c₂,
            Heap.disjoint_union_left.mpr ⟨hdpg, hd_hp.2.symm⟩, rfl, by omega, ?_, ?_⟩
          · dsimp only; rw [Assn.iSup_apply]
            exact ⟨o.value, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.mul_intro hd_hp.1 hpost hF₂⟩⟩
          · show 0 ≤ cg - c₂; have : 0 ≤ cg := hcg; omega
        · exact Heap.disjoint_union_left.mpr
            ⟨Heap.disjoint_union_left.mpr ⟨hd_hf.1, hd.2⟩, hd_hf.2⟩
        · have hunion : ((hp.union h₂).union hg).union hf = (hp.union hg).union (h₂.union hf) := by
            have hcomm : (hp.union h₂).union hg = (hp.union hg).union h₂ := by
              rw [Heap.union_assoc, Heap.union_comm hd_hp.2.symm, ← Heap.union_assoc]
            rw [hcomm, Heap.union_assoc]
          rwa [hunion]
        · rw [Heap.addrOkO_union] at hok' ⊢
          exact ⟨Heap.addrOkO_union.mpr ⟨hok'.1, hok.2⟩, hok'.2⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
      rw [costOfO_eq_nat_iff.mpr ⟨o, st', ds', hp.union hg, hrun, ⟨hp, hg, cp, cg, hdpg, rfl, hcsum, hpost, hcg⟩,
        Heap.disjoint_union_right.mpr ⟨Heap.disjoint_union_left.mpr hd_hp, Heap.disjoint_union_left.mpr hd_hf⟩,
        hin', hok'⟩] at hlt
      have hk' : (k : ℝ) < (1 + δ) * a x vs ds₀ := by
        have hpos : 0 < (1 + δ) * a x vs ds₀ := by
          by_contra hnp; push Not at hnp
          rw [ENNReal.ofReal_of_nonpos hnp] at hlt; exact not_lt_zero hlt
        rw [← ENNReal.ofReal_natCast] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff hpos).mp hlt
      have hge' : (1 + δ) * (a x vs ds₀ + (argsSize es + 1 : ℕ)) ≤ ((argsSize es + k + 1 : ℕ) : ℝ) := by
        rw [← ENNReal.ofReal_natCast] at hω
        exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg _)).mp hω
      push_cast at hge'; nlinarith
    exact le_trans (measure_mono hsub)
      (hspec x vs ds₀ st₀ ds₀ h₁ (h₂.union hf) c₁ hc₁ (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hPre⟩)
        (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩) hin hok.1 hw₀ δ hδ)

/-- Prefixing a deterministic `OTri` statement `s` of cost `≤ C` before an `OTriTail` statement `t`
preserves the exponent `β` and adds `C + 1` to `α`. -/
theorem seq_det_left {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {C : ℕ} {α β : ℝ} (hα : 0 < α)
    (hs : OTri O w p (fun ρ ds => $ (C : ℤ) * P ρ ds) s R)
    (hR_zero : ∀ o ρ ds, Assn.ZeroCredit (R o ρ ds))
    (ht : OTriTail O w p (R .normal) t Q α β)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriTail O w p P (.seq s t) Q (α + (C + 1 : ℕ)) β := by
  intro st ds h hf c hc hPre hd hin hok hw δ hδ
  have hs_end : ∀ ω, ∃ k₁ ≤ C, OEndsAt O w p ω s R st ds hf k₁ := fun ω => by
    have hpre' : ($ (C : ℤ) * P st.regs ds) h ((C : ℤ) + c) :=
      Assn.credits_mul_apply.mpr (by simpa using hPre)
    have he : OEndsOk O w p ω s R st ds hf ((C : ℤ) + c) := hs st ds ω h hf _ hpre' hd hin hok hw
    obtain ⟨k₁, hk₁, he₁⟩ := OEndsAt.of_oEndsOk (he.mono_credits (c' := (C : ℤ)) (by omega)) hR_zero
    exact ⟨k₁, Int.ofNat_le.mp hk₁, he₁⟩
  classical
  let GoodNorm (st₁ : State) (ds₁ : σ) (k₁ : ℕ) : Prop :=
    k₁ ≤ C ∧
    ∃ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
      h₁.AddrOkO O.isPriv w
  let τ : (ℕ → Bool) → Option (ℕ × (State × σ × ℕ)) := fun ω =>
    if h : ∃ x : State × σ × ℕ, RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧
        GoodNorm x.1 x.2.1 x.2.2 then
      some (h.choose.1.pos, h.choose)
    else none
  have hτ_some : ∀ ω q x, τ ω = some (q, x) →
      q = x.1.pos ∧ RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ GoodNorm x.1 x.2.1 x.2.2 := by
    intro ω q x hω
    dsimp only [τ] at hω; split_ifs at hω with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl⟩ := hω; exact ⟨rfl, h.choose_spec⟩
  have hτ : PrefixDetermined τ := by
    intro ω ω' q x hω heq
    obtain ⟨rfl, hr, hg⟩ := hτ_some ω q x hω
    have hr' := hr.congr_bits fun i _ hi => heq i hi
    have h' : ∃ y : State × σ × ℕ, RunsO O w p ω' s st ds .normal y.1 y.2.1 y.2.2 ∧
        GoodNorm y.1 y.2.1 y.2.2 := ⟨x, hr', hg⟩
    dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true h')]
    have hdet := h'.choose_spec.1.det hr'
    have hpeq : h'.choose = x := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
    rw [hpeq]
  let E : ℕ → State × σ × ℕ → Set (ℕ → Bool) := fun q x =>
    {ω | q ≤ x.1.pos ∧ ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p t Q x.1 x.2.1 hf ω}
  have hE_dep : ∀ q x, DependsOn (· ∈ E q x) {i | q ≤ i} := by
    intro q x ω₁ ω₂ heq
    apply propext
    constructor
    · rintro ⟨hq, hge⟩
      have hc' := dependsOn_costOfO O w p t Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
      exact ⟨hq, hc' ▸ hge⟩
    · rintro ⟨hq, hge⟩
      have hc' := dependsOn_costOfO O w p t Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
      exact ⟨hq, hc'.symm ▸ hge⟩
  have hE_prob : ∀ ω q x, τ ω = some (q, x) →
      coins (E q x) ≤ ENNReal.ofReal (Real.exp (-δ * β)) := by
    intro ω q x hω
    obtain ⟨_, hr, _, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_some ω q x hω
    obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hRr, hcg⟩ := hq₁
    have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
    rw [Heap.disjoint_union_left] at hd₁
    rw [Heap.union_assoc] at hin₁
    rw [Heap.addrOkO_union] at hok₁
    have hsub : E q x ⊆ {ω' | ENNReal.ofReal ((1 + δ) * α) ≤
        costOfO O w p t Q x.1 x.2.1 (h_g.union hf) ω'} := by
      intro ω' ⟨_, hge⟩
      refine le_trans hge (le_trans (costOfO_mono_post fun _ _ _ => le_rfl)
        (costOfO_frame (show Assn.gc h_g 0 from le_rfl) le_rfl hok₁.2 hd₁.2))
    exact le_trans (measure_mono hsub)
      (ht x.1 x.2.1 h_r (h_g.union hf) c_r hcr hRr
        (Heap.disjoint_union_right.mpr ⟨hd_rg, hd₁.1⟩) hin₁ hok₁.1 (hr.wordsOk hw).1 δ hδ)
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) ≤
        costOfO O w p (.seq s t) Q st ds hf ω} ⊆
      {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E q x} := by
    intro ω hω
    obtain ⟨k₁, hk₁C, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hs_end ω
    cases o₁ with
    | returned v =>
      exfalso
      have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + 1) := by
        refine ⟨.returned v, st₁, ds₁, h₁, runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hr₁, rfl, rfl⟩), ?_,
          hd₁, hin₁, hok₁⟩
        rw [← Assn.mul_gc_mul_gc]
        exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq₁
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
      have hlt : ((k₁ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) := by
        rw [← ENNReal.ofReal_natCast]
        have hk1R : (k₁ : ℝ) ≤ (C : ℝ) := by exact_mod_cast hk₁C
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; nlinarith)
      exact not_le_of_gt hlt hω
    | normal =>
      have hg : GoodNorm st₁ ds₁ k₁ := ⟨hk₁C, h₁, hq₁, hd₁, hin₁, hok₁⟩
      have hτw : τ ω = some (st₁.pos, (st₁, ds₁, k₁)) := by
        have hex : ∃ y : State × σ × ℕ, RunsO O w p ω s st ds .normal y.1 y.2.1 y.2.2 ∧
            GoodNorm y.1 y.2.1 y.2.2 := ⟨(st₁, ds₁, k₁), hr₁, hg⟩
        dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hex)]
        have hdet := hex.choose_spec.1.det hr₁
        have hpeq : hex.choose = (st₁, ds₁, k₁) := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
        rw [hpeq]
      refine ⟨st₁.pos, (st₁, ds₁, k₁), hτw, le_rfl, ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨k₂, hk₂⟩ := costOfO_lt_top_iff.mp (lt_trans hlt ENNReal.ofReal_lt_top)
      obtain ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
      rw [costOfO_eq_nat_iff.mpr ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩] at hlt
      have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + k₂ + 1) :=
        ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hr₁, hr₂, rfl⟩),
          hq₂, hd₂, hin₂, hok₂⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
      have hk₂' : (k₂ : ℝ) < (1 + δ) * α := by
        rw [← ENNReal.ofReal_natCast] at hlt
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
      have hk1R : (k₁ : ℝ) ≤ (C : ℝ) := by exact_mod_cast hk₁C
      have hlt_all : ((k₁ + k₂ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; nlinarith)
      exact not_le_of_gt hlt_all hω
  exact le_trans (measure_mono hsub) (coins_fresh_bits τ hτ E hE_dep hE_prob)

/-- Suffixing a deterministic `OTri` statement `t` of cost `≤ C` after an `OTriTail` statement `s`
preserves the exponent `β` and adds `C + 1` to `α`. -/
theorem seq_det_right {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {C : ℕ} {α β : ℝ} (hα : 0 < α)
    (hs : OTriTail O w p P s R α β)
    (ht : OTri O w p (fun ρ ds => $ (C : ℤ) * R .normal ρ ds) t Q)
    (hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds))
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriTail O w p P (.seq s t) Q (α + (C + 1 : ℕ)) β := by
  intro st ds h hf c hc hPre hd hin hok hw δ hδ
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) ≤
        costOfO O w p (.seq s t) Q st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOfO O w p s R st ds hf ω} := by
    intro ω hω
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    obtain ⟨k₁, hk₁⟩ := costOfO_lt_top_iff.mp (lt_trans hlt ENNReal.ofReal_lt_top)
    obtain ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hk₁
    rw [costOfO_eq_nat_iff.mpr ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩] at hlt
    have hk₁' : (k₁ : ℝ) < (1 + δ) * α := by
      rw [← ENNReal.ofReal_natCast] at hlt
      exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hlt
    cases o₁ with
    | returned v =>
      have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + 1) := by
        refine ⟨.returned v, st₁, ds₁, h₁, runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hr₁, rfl, rfl⟩), ?_,
          hd₁, hin₁, hok₁⟩
        rw [← Assn.mul_gc_mul_gc]
        exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq₁
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
      have hlt_all : ((k₁ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; nlinarith)
      exact not_le_of_gt hlt_all hω
    | normal =>
      obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hRr, hcg⟩ := hq₁
      have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
      rw [Heap.disjoint_union_left] at hd₁
      rw [Heap.union_assoc] at hin₁
      rw [Heap.addrOkO_union] at hok₁
      have hpre' : ($ (C : ℤ) * R .normal st₁.regs ds₁) h_r ((C : ℤ) + c_r) :=
        Assn.credits_mul_apply.mpr (by simpa using hRr)
      have he₂ : OEndsOk O w p ω t Q st₁ ds₁ (h_g.union hf) ((C : ℤ) + c_r) :=
        ht st₁ ds₁ ω h_r (h_g.union hf) _ hpre'
          (Heap.disjoint_union_right.mpr ⟨hd_rg, hd₁.1⟩) hin₁ hok₁.1 (hr₁.wordsOk hw).1
      obtain ⟨k₂, hk₂C, hk₂⟩ := OEndsAt.of_oEndsOk (he₂.mono_credits (c' := (C : ℤ)) (by omega)) hQ_zero
      have hk₂_fr : OEndsAt O w p ω t Q st₁ ds₁ hf k₂ :=
        (hk₂.frame (show Assn.gc h_g 0 from le_rfl) le_rfl hok₁.2 hd₁.2).mono_post fun _ _ _ => le_rfl
      obtain ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂_fr
      have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + k₂ + 1) :=
        ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hr₁, hr₂, rfl⟩),
          hq₂, hd₂, hin₂, hok₂⟩
      rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
      have hk₂R : (k₂ : ℝ) ≤ (C : ℝ) := by exact_mod_cast Int.ofNat_le.mp hk₂C
      have hlt_all : ((k₁ + k₂ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α + (C + 1 : ℕ))) := by
        rw [← ENNReal.ofReal_natCast]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; nlinarith)
      exact not_le_of_gt hlt_all hω
  exact le_trans (measure_mono hsub) (hs st ds h hf c hc hPre hd hin hok hw δ hδ)

/-! ### Union bounds (Lemma 10.2) -/

/-- **Union bound over two sequential statements with parametric tails** under oracle `O`. -/
theorem union_seq {t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hs : OTriTail O w p P s R α₁ β₁) (ht : OTriTail O w p (R .normal) t Q α₂ β₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc)
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hPre : P st.regs ds h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) ≤
        costOfO O w p (.seq s t) Q st ds hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * β₁)) + ENNReal.ofReal (Real.exp (-δ * β₂)) := by
  classical
  let GoodNorm (st₁ : State) (ds₁ : σ) (k₁ : ℕ) : Prop :=
    (k₁ : ENNReal) < ENNReal.ofReal ((1 + δ) * α₁) ∧
    ∃ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
      h₁.AddrOkO O.isPriv w
  let τ : (ℕ → Bool) → Option (ℕ × (State × σ × ℕ)) := fun ω =>
    if h : ∃ x : State × σ × ℕ, RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧
        GoodNorm x.1 x.2.1 x.2.2 then
      some (h.choose.1.pos, h.choose)
    else none
  have hτ_some : ∀ ω q x, τ ω = some (q, x) →
      q = x.1.pos ∧ RunsO O w p ω s st ds .normal x.1 x.2.1 x.2.2 ∧ GoodNorm x.1 x.2.1 x.2.2 := by
    intro ω q x hω
    dsimp only [τ] at hω; split_ifs at hω with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl⟩ := hω; exact ⟨rfl, h.choose_spec⟩
  have hτ : PrefixDetermined τ := by
    intro ω ω' q x hω heq
    obtain ⟨rfl, hr, hg⟩ := hτ_some ω q x hω
    have hr' := hr.congr_bits fun i _ hi => heq i hi
    have h' : ∃ y : State × σ × ℕ, RunsO O w p ω' s st ds .normal y.1 y.2.1 y.2.2 ∧
        GoodNorm y.1 y.2.1 y.2.2 := ⟨x, hr', hg⟩
    dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true h')]
    have hdet := h'.choose_spec.1.det hr'
    have hpeq : h'.choose = x := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
    rw [hpeq]
  let E : ℕ → State × σ × ℕ → Set (ℕ → Bool) := fun q x =>
    {ω | q ≤ x.1.pos ∧ ENNReal.ofReal ((1 + δ) * α₂) ≤ costOfO O w p t Q x.1 x.2.1 hf ω}
  have hE_dep : ∀ q x, DependsOn (· ∈ E q x) {i | q ≤ i} := by
    intro q x ω₁ ω₂ heq
    apply propext
    constructor
    · rintro ⟨hq, hge⟩
      have hc' := dependsOn_costOfO O w p t Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
      exact ⟨hq, hc' ▸ hge⟩
    · rintro ⟨hq, hge⟩
      have hc' := dependsOn_costOfO O w p t Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
      exact ⟨hq, hc'.symm ▸ hge⟩
  have hE_prob : ∀ ω q x, τ ω = some (q, x) →
      coins (E q x) ≤ ENNReal.ofReal (Real.exp (-δ * β₂)) := by
    intro ω q x hω
    obtain ⟨_, hr, _, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_some ω q x hω
    obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hRr, hcg⟩ := hq₁
    have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
    rw [Heap.disjoint_union_left] at hd₁
    rw [Heap.union_assoc] at hin₁
    rw [Heap.addrOkO_union] at hok₁
    have hsub : E q x ⊆ {ω' | ENNReal.ofReal ((1 + δ) * α₂) ≤
        costOfO O w p t Q x.1 x.2.1 (h_g.union hf) ω'} := by
      intro ω' ⟨_, hge⟩
      refine le_trans hge (le_trans (costOfO_mono_post fun _ _ _ => le_rfl)
        (costOfO_frame (show Assn.gc h_g 0 from le_rfl) le_rfl hok₁.2 hd₁.2))
    exact le_trans (measure_mono hsub)
      (ht x.1 x.2.1 h_r (h_g.union hf) c_r hcr hRr
        (Heap.disjoint_union_right.mpr ⟨hd_rg, hd₁.1⟩) hin₁ hok₁.1 (hr.wordsOk hw).1 δ hδ)
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) ≤
        costOfO O w p (.seq s t) Q st ds hf ω} ⊆
      {ω | ENNReal.ofReal ((1 + δ) * α₁) ≤ costOfO O w p s R st ds hf ω} ∪
      {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E q x} := by
    intro ω hω
    by_cases h1 : ENNReal.ofReal ((1 + δ) * α₁) ≤ costOfO O w p s R st ds hf ω
    · exact Or.inl h1
    · right
      push Not at h1
      obtain ⟨k₁, hk₁⟩ := costOfO_lt_top_iff.mp (lt_trans h1 ENNReal.ofReal_lt_top)
      have ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hk₁
      rw [costOfO_eq_nat_iff.mpr hk₁] at h1
      cases o₁ with
      | returned v =>
        exfalso
        have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + 1) := by
          refine ⟨.returned v, st₁, ds₁, h₁, runsO_seq_iff.mpr (Or.inl ⟨v, k₁, hr₁, rfl, rfl⟩), ?_,
            hd₁, hin₁, hok₁⟩
          rw [← Assn.mul_gc_mul_gc]
          exact Assn.mul_le_mul_of_le (hret v _ _) le_rfl _ _ hq₁
        rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
        have hlt_all : ((k₁ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) := by
          have h1' : (k₁ : ℝ) < (1 + δ) * α₁ := by
            rw [← ENNReal.ofReal_natCast] at h1
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by push_cast; nlinarith)
        exact not_le_of_gt hlt_all hω
      | normal =>
        have hg : GoodNorm st₁ ds₁ k₁ := ⟨h1, h₁, hq₁, hd₁, hin₁, hok₁⟩
        have hτw : τ ω = some (st₁.pos, (st₁, ds₁, k₁)) := by
          have hex : ∃ y : State × σ × ℕ, RunsO O w p ω s st ds .normal y.1 y.2.1 y.2.2 ∧
              GoodNorm y.1 y.2.1 y.2.2 := ⟨(st₁, ds₁, k₁), hr₁, hg⟩
          dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hdet := hex.choose_spec.1.det hr₁
          have hpeq : hex.choose = (st₁, ds₁, k₁) := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
          rw [hpeq]
        refine ⟨st₁.pos, (st₁, ds₁, k₁), hτw, le_rfl, ?_⟩
        by_contra h2
        push Not at h2
        obtain ⟨k₂, hk₂⟩ := costOfO_lt_top_iff.mp (lt_trans h2 ENNReal.ofReal_lt_top)
        have ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
        rw [costOfO_eq_nat_iff.mpr hk₂] at h2
        have hend : OEndsAt O w p ω (.seq s t) Q st ds hf (k₁ + k₂ + 1) :=
          ⟨o₂, st₂, ds₂, h₂, runsO_seq_iff.mpr (Or.inr ⟨st₁, ds₁, k₁, k₂, hr₁, hr₂, rfl⟩), hq₂,
            hd₂, hin₂, hok₂⟩
        rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
        have h1' : (k₁ : ℝ) < (1 + δ) * α₁ := by
          rw [← ENNReal.ofReal_natCast] at h1
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
        have h2' : (k₂ : ℝ) < (1 + δ) * α₂ := by
          rw [← ENNReal.ofReal_natCast] at h2
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h2
        have hlt_all : ((k₁ + k₂ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) := by
          rw [← ENNReal.ofReal_natCast]
          exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by push_cast; nlinarith)
        exact not_le_of_gt hlt_all hω
  calc coins {ω | ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) ≤
          costOfO O w p (.seq s t) Q st ds hf ω}
      ≤ coins {ω | ENNReal.ofReal ((1 + δ) * α₁) ≤ costOfO O w p s R st ds hf ω} +
          coins {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E q x} :=
        le_trans (measure_mono hsub) (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (Real.exp (-δ * β₁)) + ENNReal.ofReal (Real.exp (-δ * β₂)) :=
        add_le_add (hs st ds h hf c hc hPre hd hin hok hw δ hδ)
          (coins_fresh_bits τ hτ E hE_dep hE_prob)

/-- **Union bound over a bounded-count `while` loop under oracle `O`** (Lemma 10.2,
`logn.tex:79-90`). -/
theorem union_loop {e : Expr} {body : Stmt} (I : ℕ → Regs → σ → Assn)
    {Q : Outcome → Regs → σ → Assn} {α β : ℕ → ℝ} (hα : ∀ m, 1 ≤ m → 0 < α m)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ OTriTail O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * I m ρ' ds') body
        (oOutcomePost (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds') fun u => Q (.returned u))
        (α m) (β m))) :
    ∀ n st ds h hf c, c ≤ 0 → I n st.regs ds h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOkO O.isPriv w → WordsOk w st → ∀ δ : ℝ, 0 < δ →
      coins {ω | ENNReal.ofReal
          ((1 + δ) * ((e.size + 1 : ℕ) + ∑ i ∈ Finset.Icc 1 n, ((e.size + 1 : ℕ) + α i))) ≤
        costOfO O w p (.loop e body) Q st ds hf ω} ≤
      ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.exp (-δ * β i)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro st ds h hf c hc hPre hd hin hok hw δ hδ
    let B (m : ℕ) : ℝ :=
      (e.size + 1 : ℕ) + ∑ i ∈ Finset.Icc 1 m, ((e.size + 1 : ℕ) + α i)
    have hB_pos : ∀ m, 0 < B m := fun m => by
      dsimp only [B]
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 m, ((e.size + 1 : ℕ) + α i) :=
        Finset.sum_nonneg fun i hi => by have := hα i (Finset.mem_Icc.mp hi).1; positivity
      positivity
    have hB_mono : ∀ {j m}, j ≤ m → B j ≤ B m := fun hjm => by
      dsimp only [B]
      refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hjm) ?_)
      intro i hi _; have := hα i (Finset.mem_Icc.mp hi).1; positivity
    obtain ⟨v, hev, hz, hnz⟩ := hI n st.regs ds
    have hval : e.evalOut w O.isPriv st = some v := hev.eval rfl hPre hok hin.of_union_left
    by_cases hv : v = 0
    · have hq : (Q .normal st.regs ds * Assn.gc) h 0 := by
        obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, hcs, hQ1, hc2⟩ := hz hv h c hPre
        exact ⟨h₁, h₂, c₁, -c₁, hd12, rfl, by omega, hQ1, by show 0 ≤ -c₁; have : 0 ≤ c₂ := hc2; omega⟩
      have hempty : {ω | ENNReal.ofReal ((1 + δ) * B n) ≤
          costOfO O w p (.loop e body) Q st ds hf ω} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
        have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + 1) :=
          ⟨.normal, st, ds, h, runsO_loop_iff.mpr (Or.inl ⟨hv ▸ hval, rfl, rfl, rfl, rfl⟩),
            hq, hd, hin, hok⟩
        rw [costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast]
        have hle : ((e.size + 1 : ℕ) : ℝ) ≤ B n := by
          dsimp only [B]
          have hsum_nn : 0 ≤ ∑ i ∈ Finset.Icc 1 n, ((e.size + 1 : ℕ) + α i) :=
            Finset.sum_nonneg fun i hi => by have := hα i (Finset.mem_Icc.mp hi).1; positivity
          linarith
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) (hB_pos n))).mpr (by
          have : (0 : ℝ) < (e.size + 1 : ℕ) := by positivity
          nlinarith)
      rw [hempty, measure_empty]; exact zero_le
    · obtain ⟨hn0, hbody⟩ := hnz hv
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      have hα_pos : 0 < α (m + 1) := hα (m + 1) (by omega)
      have hIcc_succ : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
      have hB_succ : B (m + 1) = ((e.size + 1 : ℕ) + α (m + 1)) + B m := by
        dsimp only [B]; rw [hIcc_succ, Finset.sum_insert hnotmem]; ring
      classical
      let R : Outcome → Regs → σ → Assn :=
        oOutcomePost (fun ρ' ds' => ⨆ j, ⌜j < m + 1⌝ * I j ρ' ds') fun u => Q (.returned u)
      let GoodNorm (st₁ : State) (ds₁ : σ) (k₁ : ℕ) : Prop :=
        (k₁ : ENNReal) < ENNReal.ofReal ((1 + δ) * α (m + 1)) ∧
        ∃ h₁, (R .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧
          h₁.AddrOkO O.isPriv w
      let τ : (ℕ → Bool) → Option (ℕ × (State × σ × ℕ)) := fun ω =>
        if h : ∃ x : State × σ × ℕ, RunsO O w p ω body st ds .normal x.1 x.2.1 x.2.2 ∧
            GoodNorm x.1 x.2.1 x.2.2 then
          some (h.choose.1.pos, h.choose)
        else none
      have hτ_some : ∀ ω q x, τ ω = some (q, x) →
          q = x.1.pos ∧ RunsO O w p ω body st ds .normal x.1 x.2.1 x.2.2 ∧
            GoodNorm x.1 x.2.1 x.2.2 := by
        intro ω q x hω
        dsimp only [τ] at hω; split_ifs at hω with h
        simp only [Option.some.injEq, Prod.mk.injEq] at hω
        obtain ⟨rfl, rfl⟩ := hω; exact ⟨rfl, h.choose_spec⟩
      have hτ : PrefixDetermined τ := by
        intro ω ω' q x hω heq
        obtain ⟨rfl, hr, hg⟩ := hτ_some ω q x hω
        have hr' := hr.congr_bits fun i _ hi => heq i hi
        have h' : ∃ y : State × σ × ℕ, RunsO O w p ω' body st ds .normal y.1 y.2.1 y.2.2 ∧
            GoodNorm y.1 y.2.1 y.2.2 := ⟨x, hr', hg⟩
        dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true h')]
        have hdet := h'.choose_spec.1.det hr'
        have hpeq : h'.choose = x := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
        rw [hpeq]
      let E : ℕ → State × σ × ℕ → Set (ℕ → Bool) := fun q x =>
        {ω | q ≤ x.1.pos ∧ ENNReal.ofReal ((1 + δ) * B m) ≤
          costOfO O w p (.loop e body) Q x.1 x.2.1 hf ω}
      have hE_dep : ∀ q x, DependsOn (· ∈ E q x) {i | q ≤ i} := by
        intro q x ω₁ ω₂ heq
        apply propext
        constructor
        · rintro ⟨hq, hge⟩
          have hc' := dependsOn_costOfO O w p (.loop e body) Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
          exact ⟨hq, hc' ▸ hge⟩
        · rintro ⟨hq, hge⟩
          have hc' := dependsOn_costOfO O w p (.loop e body) Q x.1 x.2.1 hf fun i hi => heq i (le_trans hq hi)
          exact ⟨hq, hc'.symm ▸ hge⟩
      have hE_prob : ∀ ω q x, τ ω = some (q, x) →
          coins (E q x) ≤ ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal (Real.exp (-δ * β i)) := by
        intro ω q x hω
        obtain ⟨_, hr, _, h₁, hq₁, hd₁, hin₁, hok₁⟩ := hτ_some ω q x hω
        obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hRr, hcg⟩ := hq₁
        have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
        rw [Heap.disjoint_union_left] at hd₁
        rw [Heap.union_assoc] at hin₁
        rw [Heap.addrOkO_union] at hok₁
        obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hRr
        obtain ⟨hj_lt, hIj⟩ := Assn.pure_mul_apply.mp hj
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp hj_lt
        have hsub : E q x ⊆
            {ω' | ENNReal.ofReal ((1 + δ) * B j) ≤
              costOfO O w p (.loop e body) Q x.1 x.2.1 (h_g.union hf) ω'} := by
          intro ω' ⟨_, hge⟩
          refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hB_mono hj_le) (by linarith))) ?_
          refine le_trans hge (le_trans (costOfO_mono_post fun _ _ _ => le_rfl)
            (costOfO_frame (show Assn.gc h_g 0 from le_rfl) le_rfl hok₁.2 hd₁.2))
        have hih := ih j hj_lt x.1 x.2.1 h_r (h_g.union hf) c_r hcr hIj
          (Heap.disjoint_union_right.mpr ⟨hd_rg, hd₁.1⟩) hin₁ hok₁.1 (hr.wordsOk hw).1 δ hδ
        have hsum_le : ∑ i ∈ Finset.Icc 1 j, ENNReal.ofReal (Real.exp (-δ * β i)) ≤
            ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal (Real.exp (-δ * β i)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj_le) fun _ _ _ => zero_le
        exact le_trans (le_trans (measure_mono hsub) hih) hsum_le
      have hsub : {ω | ENNReal.ofReal ((1 + δ) * B (m + 1)) ≤
            costOfO O w p (.loop e body) Q st ds hf ω} ⊆
          {ω | ENNReal.ofReal ((1 + δ) * α (m + 1)) ≤ costOfO O w p body R st ds hf ω} ∪
          {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E q x} := by
        intro ω hω
        by_cases h1 : ENNReal.ofReal ((1 + δ) * α (m + 1)) ≤ costOfO O w p body R st ds hf ω
        · exact Or.inl h1
        · right
          push Not at h1
          obtain ⟨k₁, hk₁⟩ := costOfO_lt_top_iff.mp (lt_trans h1 ENNReal.ofReal_lt_top)
          have ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hk₁
          rw [costOfO_eq_nat_iff.mpr hk₁] at h1
          have h1' : (k₁ : ℝ) < (1 + δ) * α (m + 1) := by
            rw [← ENNReal.ofReal_natCast] at h1
            exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp h1
          cases o₁ with
          | returned u =>
            exfalso
            have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + k₁ + 1) :=
              ⟨.returned u, st₁, ds₁, h₁,
                runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u, k₁, hval, hv, hr₁, rfl, rfl⟩)),
                hq₁, hd₁, hin₁, hok₁⟩
            rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
            have hlt_all : ((e.size + k₁ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * B (m + 1)) := by
              rw [← ENNReal.ofReal_natCast]
              have hBm := hB_pos m
              exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) (hB_pos (m + 1)))).mpr
                (by rw [hB_succ]; push_cast; nlinarith)
            exact not_le_of_gt hlt_all hω
          | normal =>
            have hg : GoodNorm st₁ ds₁ k₁ := ⟨h1, h₁, hq₁, hd₁, hin₁, hok₁⟩
            have hτw : τ ω = some (st₁.pos, (st₁, ds₁, k₁)) := by
              have hex : ∃ y : State × σ × ℕ, RunsO O w p ω body st ds .normal y.1 y.2.1 y.2.2 ∧
                  GoodNorm y.1 y.2.1 y.2.2 := ⟨(st₁, ds₁, k₁), hr₁, hg⟩
              dsimp only [τ]; rw [dite_eq_left_of_eq_true (eq_true hex)]
              have hdet := hex.choose_spec.1.det hr₁
              have hpeq : hex.choose = (st₁, ds₁, k₁) := Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
              rw [hpeq]
            refine ⟨st₁.pos, (st₁, ds₁, k₁), hτw, le_rfl, ?_⟩
            by_contra h2
            push Not at h2
            obtain ⟨k₂, hk₂⟩ := costOfO_lt_top_iff.mp (lt_trans h2 ENNReal.ofReal_lt_top)
            have ⟨o₂, st₂, ds₂, h₂, hr₂, hq₂, hd₂, hin₂, hok₂⟩ := hk₂
            rw [costOfO_eq_nat_iff.mpr hk₂] at h2
            have h2' : (k₂ : ℝ) < (1 + δ) * B m := by
              rw [← ENNReal.ofReal_natCast] at h2
              exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) (hB_pos m))).mp h2
            have hend : OEndsAt O w p ω (.loop e body) Q st ds hf (e.size + k₁ + k₂ + 1) :=
              ⟨o₂, st₂, ds₂, h₂,
                runsO_loop_iff.mpr (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k₂, hval, hv, hr₁, hr₂, rfl⟩)),
                hq₂, hd₂, hin₂, hok₂⟩
            rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend] at hω
            have hlt_all : ((e.size + k₁ + k₂ + 1 : ℕ) : ENNReal) < ENNReal.ofReal ((1 + δ) * B (m + 1)) := by
              rw [← ENNReal.ofReal_natCast]
              exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by linarith) (hB_pos (m + 1)))).mpr
                (by rw [hB_succ]; push_cast; nlinarith)
            exact not_le_of_gt hlt_all hω
      have hbody_tail := hbody st ds h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, hPre⟩) hd hin hok hw δ hδ
      calc coins {ω | ENNReal.ofReal ((1 + δ) * B (m + 1)) ≤
              costOfO O w p (.loop e body) Q st ds hf ω}
          ≤ coins {ω | ENNReal.ofReal ((1 + δ) * α (m + 1)) ≤ costOfO O w p body R st ds hf ω} +
              coins {ω | ∃ q x, τ ω = some (q, x) ∧ ω ∈ E q x} :=
            le_trans (measure_mono hsub) (measure_union_le _ _)
        _ ≤ ENNReal.ofReal (Real.exp (-δ * β (m + 1))) +
              ∑ i ∈ Finset.Icc 1 m, ENNReal.ofReal (Real.exp (-δ * β i)) :=
            add_le_add hbody_tail (coins_fresh_bits τ hτ E hE_dep hE_prob)
        _ = ∑ i ∈ Finset.Icc 1 (m + 1), ENNReal.ofReal (Real.exp (-δ * β i)) := by
            rw [hIcc_succ, Finset.sum_insert hnotmem]

end OTriTail

/-! ### `OMeetsTail` rules -/

namespace OMeetsTail

variable {σ : Type} {α : Type u} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}

theorem of_body {S : OSpec σ α} {a b : α → List ℕ → σ → ℝ} {body : Stmt}
    (hO : O.call f = none) (hp : p.procs[f]? = some body)
    (ht : ∀ x args ds₀,
      OTriTail O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * S.pre x args ds₀) body
        (fun o _ ds' => S.post x args ds₀ o.value ds') (a x args ds₀) (b x args ds₀)) :
    OMeetsTail O w p f S a b := by
  unfold OMeetsTail; rw [hO]; exact ⟨body, hp, ht⟩

theorem of_omeets_withCost {S : OSpec σ α} {T : α → List ℕ → ℕ} {a b : α → List ℕ → σ → ℝ}
    (ha : ∀ x args ds, 0 < a x args ds) (hT : ∀ x args ds, (T x args : ℝ) ≤ a x args ds)
    (hS : OMeets O w p f (S.withCost T))
    (hQ : ∀ x args ds v ds', Assn.ZeroCredit (S.post x args ds v ds')) :
    OMeetsTail O w p f S a b := by
  unfold OMeetsTail; unfold OMeets at hS
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hS
    intro x args ds h hf c hc hpre hd hok mem hin hmem hargs
    have hpre' : (S.withCost T).pre x args ds h (c + (T x args : ℤ)) := by
      simp only [OSpec.withCost]
      rw [mul_comm]
      exact Assn.credits_mul_apply.mpr (by simpa using hpre)
    obtain ⟨u, ds', hfn, hu, h', c', hq, hd', hin', hok', hk⟩ :=
      hS x args ds h hf (c + (T x args : ℤ)) hpre' hd hok mem hin hmem hargs
    exact ⟨(ha x args ds).le, u, ds', hfn, hu, h',
      Assn.mul_gc_zero_of_noCredit (hQ x args ds u ds').noCredit hq, hd', hin', hok'⟩
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ =>
      OTriTail.of_otri (ha x args ds₀) (hT x args ds₀) ?_ (fun o _ ds' => hQ x args ds₀ o.value ds')⟩
    refine (ht x args ds₀).mono_pre fun ρ ds => ?_
    simp only [OSpec.withCost]
    rw [mul_left_comm, mul_comm (S.pre x args ds₀)]

theorem mono_bound {S : OSpec σ α} {a a' b b' : α → List ℕ → σ → ℝ}
    (hS : OMeetsTail O w p f S a b)
    (ha : ∀ x args ds, a x args ds ≤ a' x args ds)
    (hb : ∀ x args ds, b' x args ds ≤ b x args ds) :
    OMeetsTail O w p f S a' b' := by
  unfold OMeetsTail at hS ⊢
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hS
    intro x args ds h hf c hc hpre hd hok mem hin hmem hargs
    obtain ⟨ha0, rest⟩ := hS x args ds h hf c hc hpre hd hok mem hin hmem hargs
    exact ⟨le_trans ha0 (ha x args ds), rest⟩
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    exact ⟨body, hproc, fun x args ds₀ => (ht x args ds₀).mono_bound (ha x args ds₀) (hb x args ds₀)⟩

theorem conseq {S S' : OSpec σ α} {a a' b b' : α → List ℕ → σ → ℝ}
    (hS : OMeetsTail O w p f S a b)
    (hpre : ∀ x args ds, S'.pre x args ds ≤ S.pre x args ds * Assn.gc)
    (hpost : ∀ x args ds v ds', S.post x args ds v ds' ≤ S'.post x args ds v ds' * Assn.gc)
    (ha : ∀ x args ds, a x args ds ≤ a' x args ds)
    (hb : ∀ x args ds, b' x args ds ≤ b x args ds) :
    OMeetsTail O w p f S' a' b' := by
  unfold OMeetsTail at hS ⊢
  cases hO : O.call f with
  | some fn =>
    rw [hO] at hS
    intro x args ds h hf c hc hP hd hok mem hin hmem hargs
    obtain ⟨h₁, h₂, c₁, c₂, hd₁₂, rfl, rfl, hpre₁, hc₂⟩ := hpre x args ds h c hP
    have h2 : 0 ≤ c₂ := hc₂
    have hc₁ : c₁ ≤ 0 := by omega
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.union_assoc] at hin
    rw [Heap.addrOkO_union] at hok
    obtain ⟨ha0, u, ds', hfn, hu, h', hq, hd', hin', hok'⟩ :=
      hS x args ds h₁ (h₂.union hf) c₁ hc₁ hpre₁ (Heap.disjoint_union_right.mpr ⟨hd₁₂, hd.1⟩)
        hok.1 mem hin hmem hargs
    rw [Heap.disjoint_union_right] at hd'
    refine ⟨le_trans ha0 (ha x args ds), u, ds', hfn, hu, h'.union h₂, ?_,
      Heap.disjoint_union_left.mpr ⟨hd'.2, hd.2⟩, by rwa [Heap.union_assoc],
      Heap.addrOkO_union.mpr ⟨hok', hok.2⟩⟩
    have hq' : (S'.post x args ds u ds' * Assn.gc) h' 0 := by
      rw [← Assn.mul_gc_mul_gc]
      exact Assn.mul_le_mul_of_le (hpost x args ds u ds') le_rfl _ _ hq
    exact Assn.mul_gc_union hq' hd'.1 (show (0 : ℤ) ≤ 0 from le_rfl)
  | none =>
    rw [hO] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ =>
      (ht x args ds₀).conseq (fun ρ ds => ?_) (fun o _ ds' => hpost x args ds₀ _ ds')
        (ha x args ds₀) (hb x args ds₀)⟩
    rw [mul_assoc]; exact Assn.mul_le_mul_of_le le_rfl (hpre x args ds₀)

/-- **Transfer `OMeetsTail` between two oracles with the same `isPriv`** when `f` never reaches an
oracle index of either. -/
theorem transfer {σ₁ σ₂ : Type} {O₁ : Oracle σ₁} {O₂ : Oracle σ₂}
    (hpriv : O₁.isPriv = O₂.isPriv) {S : Spec α} {a b : α → List ℕ → ℝ}
    (ds₁ : σ₁) (hno₁ : p.NoOracle O₁ f) (hno₂ : p.NoOracle O₂ f)
    (hS : OMeetsTail O₁ w p f (S.toOSpec σ₁) (fun x args _ => a x args) (fun x args _ => b x args)) :
    OMeetsTail O₂ w p f (S.toOSpec σ₂) (fun x args _ => a x args) (fun x args _ => b x args) := by
  have hO₁ : O₁.call f = none := hno₁ f .refl
  have hO₂ : O₂.call f = none := hno₂ f .refl
  unfold OMeetsTail at hS ⊢
  rw [hO₁] at hS; rw [hO₂]
  obtain ⟨body, hproc, ht⟩ := hS
  refine ⟨body, hproc, fun x args ds₂ => ?_⟩
  have hall : body.AllCalls p (fun g => O₁.call g = none ∧ O₂.call g = none) :=
    fun g hg k hgk => ⟨hno₁.body_allCalls hproc g hg k hgk, hno₂.body_allCalls hproc g hg k hgk⟩
  have h1 : OTriTail O₁ w p (fun ρ ds => ⌜ds = ds₁⌝ * (⌜ρ = argRegs args⌝ * S.pre x args)) body
      (fun o _ _ => S.post x args o.value) (a x args) (b x args) := by
    refine (ht x args ds₁).conseq (fun ρ ds => ?_) (fun o _ ds' => ?_) le_rfl le_rfl
    · rw [Assn.pure_and, mul_assoc]
      exact Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => by
        rw [mul_assoc]; exact Assn.le_pure_mul hρ (Assn.le_pure_mul hds (Assn.le_mul_gc _))
    · exact Assn.pure_mul_le.mpr fun _ => Assn.le_mul_gc _
  refine (h1.transfer hpriv ds₁ ds₂ hall).conseq (fun ρ ds => ?_)
    (fun _ _ _ => Assn.le_mul_gc _) le_rfl le_rfl
  rw [Assn.pure_and, mul_assoc]
  exact Assn.pure_mul_le.mpr fun hρ => Assn.pure_mul_le.mpr fun hds => by
    rw [mul_assoc, mul_assoc]
    exact Assn.le_pure_mul hds (Assn.le_pure_mul hρ (Assn.le_mul_gc _))

/-- Lift a private-region `OMeetsTail (Oracle.priv O.isPriv)` proof to any oracle `O` when `f`
never reaches an oracle index of `O`. -/
theorem of_priv {S : Spec α} {a b : α → List ℕ → ℝ} (hno : p.NoOracle O f)
    (hpriv : OMeetsTail (Oracle.priv O.isPriv) w p f (S.toOSpec Unit)
      (fun x args _ => a x args) (fun x args _ => b x args)) :
    OMeetsTail O w p f (S.toOSpec σ) (fun x args _ => a x args) (fun x args _ => b x args) :=
  OMeetsTail.transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl () (fun _ _ => rfl) hno hpriv

end OMeetsTail

end Vizing
