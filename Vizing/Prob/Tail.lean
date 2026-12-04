module

public import Vizing.Prob.OTail
public import WordRAM.Sep.CostSpec
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential-tail separation logic (`TriTail`, `MeetsTail`) and union bounds

Non-oracle specialization of `OTriTail` / `OMeetsTail` (`Vizing/Prob/OTail.lean`): every rule
in this file is derived directly from its oracle-parametric counterpart at `Oracle.none`
(`triTail_iff_otriTail_none`, `meetsTail_iff_omeetsTail_none`), preserving all existing names
and statements unchanged.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal BigOperators

universe u

/-! ### Definitions and `Oracle.none` equivalences -/

/-- **Parametric exponential-tail separation-logic triple** (the shape of Lemmas 10.1, 10.2, C.4
and Proposition 10.3): for every `δ > 0`, `Pr[cost ≥ (1 + δ) * α] ≤ exp(-δ * β)`. -/
def TriTail (w : ℕ) (p : Program) (P : Regs → Assn) (s : Stmt)
    (Q : Outcome → Regs → Assn) (α β : ℝ) : Prop :=
  ∀ st h hf c, c ≤ 0 → P st.regs h c → h.Disjoint hf → (h.union hf).In st.mem → h.AddrOk w →
    WordsOk w st → ∀ δ : ℝ, 0 < δ →
      coins {ω | ENNReal.ofReal ((1 + δ) * α) ≤ costOf w p s Q st hf ω} ≤
        ENNReal.ofReal (Real.exp (-δ * β))

/-- **Procedure-level parametric exponential-tail specification.** -/
def MeetsTail {α : Type u} (w : ℕ) (p : Program) (f : ℕ) (S : Spec α)
    (a b : α → List ℕ → ℝ) : Prop :=
  ∃ body, p.procs[f]? = some body ∧ ∀ x args,
    TriTail w p (fun ρ => ⌜ρ = argRegs args⌝ * S.pre x args) body
      (fun o _ => S.post x args o.value) (a x args) (b x args)

/-- At `Oracle.none`, `OTriTail` is equivalent to `TriTail`. -/
theorem triTail_iff_otriTail_none {w : ℕ} {p : Program} {P : Regs → Assn} {s : Stmt}
    {Q : Outcome → Regs → Assn} {α β : ℝ} :
    TriTail w p P s Q α β ↔
      OTriTail Oracle.none w p (fun ρ _ => P ρ) s (fun o ρ _ => Q o ρ) α β := by
  constructor
  · intro ht st ⟨⟩ h hf c hc hP hd hin hok hw δ hδ
    simpa only [costOfO_none] using ht st h hf c hc hP hd hin hok.addrOk hw δ hδ
  · intro ht st h hf c hc hP hd hin hok hw δ hδ
    simpa only [costOfO_none] using
      ht st () h hf c hc hP hd hin (Heap.addrOkO_false_iff.mpr hok) hw δ hδ

/-- At `Oracle.none`, `OMeetsTail` on `S.toOSpec Unit` is equivalent to `MeetsTail`. -/
theorem meetsTail_iff_omeetsTail_none {α : Type u} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {a b : α → List ℕ → ℝ} :
    MeetsTail w p f S a b ↔
      OMeetsTail Oracle.none w p f (S.toOSpec Unit)
        (fun x args _ => a x args) (fun x args _ => b x args) := by
  simp only [MeetsTail, OMeetsTail, Oracle.none_call, Spec.toOSpec]
  constructor
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args ⟨⟩ => ?_⟩
    have h := triTail_iff_otriTail_none.mp (ht x args)
    refine (h.mono_pre fun ρ ⟨⟩ => ?_).mono_post fun o _ ⟨⟩ => ?_
    · exact le_of_eq (by simp)
    · intro h c H; exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨trivial, H⟩)
  · rintro ⟨body, hproc, ht⟩
    refine ⟨body, hproc, fun x args => triTail_iff_otriTail_none.mpr ?_⟩
    refine ((ht x args ()).mono_pre fun ρ ⟨⟩ => ?_).mono_post fun o _ ⟨⟩ => ?_
    · exact le_of_eq (by simp)
    · intro h c H; exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mp H).2

/-- Any `ENNReal`-valued random variable with an exponential upper tail (`α > 0`, `β > 0`) is
finite almost surely under `coins`. -/
theorem coins_eq_top_zero_of_tail {X : (ℕ → Bool) → ENNReal} {α β : ℝ}
    (_hα : 0 < α) (hβ : 0 < β)
    (htail : ∀ δ : ℝ, 0 < δ →
      coins {ω | ENNReal.ofReal ((1 + δ) * α) ≤ X ω} ≤ ENNReal.ofReal (Real.exp (-δ * β))) :
    coins {ω | X ω = ⊤} = 0 := by
  refine le_antisymm ?_ zero_le
  have hle_exp : ∀ n : ℕ,
      coins {ω | X ω = ⊤} ≤ ENNReal.ofReal (Real.exp (-((n + 1 : ℕ) : ℝ) * β)) := fun n => by
    have hsub : {ω | X ω = ⊤} ⊆ {ω | ENNReal.ofReal ((1 + ((n + 1 : ℕ) : ℝ)) * α) ≤ X ω} := by
      intro ω hω; rw [Set.mem_ofPred_eq] at hω ⊢; rw [hω]; exact le_top
    exact le_trans (measure_mono hsub) (htail (n + 1 : ℕ) (by positivity))
  by_contra hne
  have hpos : 0 < coins {ω | X ω = ⊤} := pos_iff_ne_zero.mpr (fun h => hne (le_of_eq h))
  have hfin : coins {ω | X ω = ⊤} ≠ ⊤ := measure_ne_top coins _
  have hrpos : 0 < (coins {ω | X ω = ⊤}).toReal := ENNReal.toReal_pos hpos.ne' hfin
  obtain ⟨n, hn⟩ := exists_nat_gt (-Real.log (coins {ω | X ω = ⊤}).toReal / β)
  have hreal : (coins {ω | X ω = ⊤}).toReal ≤ Real.exp (-((n + 1 : ℕ) : ℝ) * β) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_exp n)
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
  have hlt : Real.exp (-((n + 1 : ℕ) : ℝ) * β) < (coins {ω | X ω = ⊤}).toReal := by
    rw [← Real.exp_log hrpos]
    apply Real.exp_lt_exp.mpr
    have h1 : -Real.log (coins {ω | X ω = ⊤}).toReal < (n : ℝ) * β := by
      rwa [div_lt_iff₀ hβ] at hn
    push_cast
    nlinarith
  linarith

/-! ### Structural and control rules for `TriTail` (derived from `OTriTail`) -/

namespace TriTail

variable {w : ℕ} {p : Program} {s : Stmt}

private theorem evalsTo_to_evalsToO_none {ρ : Regs} {H : Assn} {e : Expr} {v : ℕ}
    (hev : EvalsTo w ρ H e v) : EvalsToO Oracle.none.isPriv w ρ H e v :=
  fun st h c hρ hH _ hin => by
    rw [Oracle.none_isPriv, Expr.evalOut_false]
    exact hev st h c hρ hH hin

private theorem evalsArgs_to_evalsArgsO_none {ρ : Regs} {H : Assn} {es : List Expr} {vs : List ℕ}
    (hev : EvalsArgs w ρ H es vs) : EvalsArgsO Oracle.none.isPriv w ρ H es vs :=
  fun st h c hρ hH _ hin => by
    rw [Oracle.none_isPriv, evalArgsOut_false]
    exact hev st h c hρ hH hin

theorem of_tri {P : Regs → Assn} {Q : Outcome → Regs → Assn} {C : ℕ} {α β : ℝ}
    (hα : 0 < α) (hC : (C : ℝ) ≤ α)
    (ht : Tri w p (fun ρ => $ (C : ℤ) * P ρ) s Q)
    (hQ : ∀ o ρ, Assn.ZeroCredit (Q o ρ)) :
    TriTail w p P s Q α β :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.of_otri hα hC (tri_iff_otri_none.mp ht) fun o ρ _ => hQ o ρ)

theorem mono_bound {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α α' β β' : ℝ}
    (ht : TriTail w p P s Q α β) (hα : α ≤ α') (hβ : β' ≤ β) :
    TriTail w p P s Q α' β' :=
  triTail_iff_otriTail_none.mpr ((triTail_iff_otriTail_none.mp ht).mono_bound hα hβ)

theorem mono_pre {P P' : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s Q α β) (hP : ∀ ρ, P' ρ ≤ P ρ) : TriTail w p P' s Q α β :=
  triTail_iff_otriTail_none.mpr ((triTail_iff_otriTail_none.mp ht).mono_pre fun ρ _ => hP ρ)

theorem mono_post {P : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s Q α β) (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) :
    TriTail w p P s Q' α β :=
  triTail_iff_otriTail_none.mpr ((triTail_iff_otriTail_none.mp ht).mono_post fun o ρ _ => hQ o ρ)

theorem post_gc {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s (fun o ρ => Q o ρ * Assn.gc) α β) : TriTail w p P s Q α β :=
  ht.mono_post fun _ _ => le_rfl

theorem frame {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s Q α β) {R : Assn} (hR : Assn.ZeroCredit R) :
    TriTail w p (fun ρ => P ρ * R) s (fun o ρ => Q o ρ * R) α β :=
  triTail_iff_otriTail_none.mpr ((triTail_iff_otriTail_none.mp ht).frame hR)

theorem gc_pre {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s Q α β) : TriTail w p (fun ρ => P ρ * Assn.gc) s Q α β :=
  triTail_iff_otriTail_none.mpr (triTail_iff_otriTail_none.mp ht).gc_pre

theorem conseq {P P' : Regs → Assn} {Q Q' : Outcome → Regs → Assn} {α α' β β' : ℝ}
    (ht : TriTail w p P s Q α β) (hP : ∀ ρ, P' ρ ≤ P ρ * Assn.gc)
    (hQ : ∀ o ρ, Q o ρ ≤ Q' o ρ * Assn.gc) (hα : α ≤ α') (hβ : β' ≤ β) :
    TriTail w p P' s Q' α' β' :=
  ((ht.gc_pre.mono_pre hP).mono_post hQ).mono_bound hα hβ

theorem pure_pre {φ : Prop} {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : φ → TriTail w p P s Q α β) : TriTail w p (fun ρ => ⌜φ⌝ * P ρ) s Q α β :=
  triTail_iff_otriTail_none.mpr (OTriTail.pure_pre fun hφ => triTail_iff_otriTail_none.mp (ht hφ))

theorem exists_pre {ι : Sort*} {P : ι → Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : ∀ x, TriTail w p (P x) s Q α β) : TriTail w p (fun ρ => ⨆ x, P x ρ) s Q α β :=
  triTail_iff_otriTail_none.mpr (OTriTail.exists_pre fun x => triTail_iff_otriTail_none.mp (ht x))

theorem of_regs {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : ∀ ρ₀, (∀ r, ρ₀ r < 2 ^ w) → TriTail w p (fun ρ => ⌜ρ = ρ₀⌝ * P ρ) s Q α β) :
    TriTail w p P s Q α β :=
  triTail_iff_otriTail_none.mpr (OTriTail.of_regs fun ρ₀ hρ => triTail_iff_otriTail_none.mp (ht ρ₀ hρ))

theorem of_wordFact {P : Regs → Assn} {Q : Outcome → Regs → Assn} {φ : Prop} {α β : ℝ}
    (hφ : ∀ ρ, WordFact w (P ρ) φ) (ht : φ → TriTail w p P s Q α β) :
    TriTail w p P s Q α β :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.of_wordFact (fun ρ _ => hφ ρ) fun h => triTail_iff_otriTail_none.mp (ht h))

theorem to_triP {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ}
    (ht : TriTail w p P s Q α β) (hP : ∀ ρ, Assn.ZeroCredit (P ρ))
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * α ≤ (T + 1 : ℕ)) :
    TriP w p (fun ρ => $ (T : ℤ) * P ρ) s Q (ENNReal.ofReal (Real.exp (-δ * β))) :=
  triP_iff_otriP_none.mpr ((triTail_iff_otriTail_none.mp ht).to_otriP (fun ρ _ => hP ρ) hδ hT)

theorem cond {e : Expr} {s₁ s₂ : Stmt} {P : Regs → Assn} {Q : Outcome → Regs → Assn}
    {v : ℕ} {α β : ℝ}
    (hev : ∀ ρ, EvalsTo w ρ (P ρ) e v)
    (h1 : v ≠ 0 → TriTail w p P s₁ Q α β)
    (h2 : v = 0 → TriTail w p P s₂ Q α β) :
    TriTail w p P (.cond e s₁ s₂) Q (α + (e.size + 1 : ℕ)) β :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.cond (fun ρ _ => evalsTo_to_evalsToO_none (hev ρ))
      (fun hv => triTail_iff_otriTail_none.mp (h1 hv))
      (fun hv => triTail_iff_otriTail_none.mp (h2 hv)))

theorem call {ι : Type u} {S : Spec ι} {a b : ι → List ℕ → ℝ} {f r : ℕ} {es : List Expr}
    {x : ι} {vs : List ℕ} {ρ : Regs} {F : Assn}
    (hS : MeetsTail w p f S a b) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgs w ρ (S.pre x vs * F) es vs) :
    TriTail w p (fun ρ' => ⌜ρ' = ρ⌝ * (S.pre x vs * F)) (.call r f es)
      (fun o ρ' => ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (S.post x vs v * F))
      (a x vs + (argsSize es + 1 : ℕ)) (b x vs) := by
  refine triTail_iff_otriTail_none.mpr ?_
  have hc := OTriTail.call (O := Oracle.none) (r := r) (ds := ()) (meetsTail_iff_omeetsTail_none.mp hS) hF
    (evalsArgs_to_evalsArgsO_none hev)
  refine (hc.mono_pre fun ρ' ⟨⟩ => le_of_eq (by simp [Spec.toOSpec])).mono_post fun o ρ' ⟨⟩ => ?_
  refine le_trans (iSup_mono fun v => ?_) (Assn.le_mul_gc _)
  intro h c H
  obtain ⟨h1, h2⟩ := Assn.pure_mul_apply.mp H
  refine Assn.pure_mul_apply.mpr ⟨h1, ?_⟩
  obtain ⟨ha, hb, ca, cb, hd, rfl, rfl, hpa, hfb⟩ := h2
  exact Assn.mul_intro hd (Assn.pure_mul_apply.mp hpa).2 hfb

theorem seq_det_left {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn}
    {C : ℕ} {α β : ℝ} (hα : 0 < α)
    (hs : Tri w p (fun ρ => $ (C : ℤ) * P ρ) s R)
    (hR_zero : ∀ o ρ, Assn.ZeroCredit (R o ρ))
    (ht : TriTail w p (R .normal) t Q α β)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    TriTail w p P (.seq s t) Q (α + (C + 1 : ℕ)) β :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.seq_det_left hα (tri_iff_otri_none.mp hs) (fun o ρ _ => hR_zero o ρ)
      (triTail_iff_otriTail_none.mp ht) (fun v ρ _ => hret v ρ))

theorem seq_det_right {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn}
    {C : ℕ} {α β : ℝ} (hα : 0 < α)
    (hs : TriTail w p P s R α β)
    (ht : Tri w p (fun ρ => $ (C : ℤ) * R .normal ρ) t Q)
    (hQ_zero : ∀ o ρ, Assn.ZeroCredit (Q o ρ))
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc) :
    TriTail w p P (.seq s t) Q (α + (C + 1 : ℕ)) β :=
  triTail_iff_otriTail_none.mpr
    (OTriTail.seq_det_right hα (triTail_iff_otriTail_none.mp hs) (tri_iff_otri_none.mp ht)
      (fun o ρ _ => hQ_zero o ρ) (fun v ρ _ => hret v ρ))

theorem union_seq {t : Stmt} {P : Regs → Assn} {R Q : Outcome → Regs → Assn}
    {α₁ β₁ α₂ β₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hs : TriTail w p P s R α₁ β₁) (ht : TriTail w p (R .normal) t Q α₂ β₂)
    (hret : ∀ v ρ, R (.returned v) ρ ≤ Q (.returned v) ρ * Assn.gc)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hPre : P st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * (α₁ + α₂) + 1) ≤ costOf w p (.seq s t) Q st hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * β₁)) + ENNReal.ofReal (Real.exp (-δ * β₂)) := by
  simpa only [← costOfO_none] using
    OTriTail.union_seq (O := Oracle.none) (ds := ()) hα₁ hα₂
      (triTail_iff_otriTail_none.mp hs) (triTail_iff_otriTail_none.mp ht)
      (fun v ρ _ => hret v ρ) hc hPre hd hin (Heap.addrOkO_false_iff.mpr hok) hw hδ

theorem union_loop {e : Expr} {body : Stmt} (I : ℕ → Regs → Assn) {Q : Outcome → Regs → Assn}
    {α β : ℕ → ℝ} (hα : ∀ m, 1 ≤ m → 0 < α m)
    (hI : ∀ m ρ, ∃ v, EvalsTo w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ TriTail w p (fun ρ' => ⌜ρ' = ρ⌝ * I m ρ') body
        (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * I j ρ') fun u => Q (.returned u))
        (α m) (β m))) :
    ∀ n st h hf c, c ≤ 0 → I n st.regs h c → h.Disjoint hf → (h.union hf).In st.mem →
      h.AddrOk w → WordsOk w st → ∀ δ : ℝ, 0 < δ →
      coins {ω | ENNReal.ofReal
          ((1 + δ) * ((e.size + 1 : ℕ) + ∑ i ∈ Finset.Icc 1 n, ((e.size + 1 : ℕ) + α i))) ≤
        costOf w p (.loop e body) Q st hf ω} ≤
      ∑ i ∈ Finset.Icc 1 n, ENNReal.ofReal (Real.exp (-δ * β i)) := by
  intro n st h hf c hc hPre hd hin hok hw δ hδ
  have hIO : ∀ m ρ (_ : Unit), ∃ v, EvalsToO Oracle.none.isPriv w ρ (I m ρ) e v ∧
      (v = 0 → I m ρ ≤ Q .normal ρ * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ OTriTail Oracle.none w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ()⌝ * I m ρ') body
        (oOutcomePost (fun ρ' _ => ⨆ j, ⌜j < m⌝ * I j ρ') fun u ρ' _ => Q (.returned u) ρ')
        (α m) (β m)) := by
    intro m ρ ⟨⟩
    obtain ⟨v, hev, hz, hnz⟩ := hI m ρ
    refine ⟨v, evalsTo_to_evalsToO_none hev, hz, fun hv => ?_⟩
    obtain ⟨hm, hb⟩ := hnz hv
    refine ⟨hm, ?_⟩
    have hbO := triTail_iff_otriTail_none.mp hb
    refine (hbO.mono_pre fun ρ' ⟨⟩ => le_of_eq (by simp)).mono_post fun o ρ' ⟨⟩ => ?_
    cases o <;> exact Assn.le_mul_gc _
  simpa only [← costOfO_none] using
    OTriTail.union_loop (O := Oracle.none) (fun m ρ _ => I m ρ) (Q := fun o ρ _ => Q o ρ)
      hα hIO n st () h hf c hc hPre hd hin (Heap.addrOkO_false_iff.mpr hok) hw δ hδ

/-- Transfer plain `TriTail` to any oracle with `O.isPriv = fun _ => false` when `s` never reaches
an oracle index. -/
theorem toOracle {σ : Type} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {P : Regs → Assn} {Q : Outcome → Regs → Assn} {α β : ℝ} (ds₀ : σ)
    (hall : s.AllCalls p (fun g => O.call g = none)) (ht : TriTail w p P s Q α β) :
    OTriTail O w p (fun ρ ds => ⌜ds = ds₀⌝ * P ρ) s (fun o ρ ds' => ⌜ds' = ds₀⌝ * Q o ρ) α β :=
  ((triTail_iff_otriTail_none.mp ht).mono_pre fun _ _ => Assn.pure_mul_le.mpr fun _ => le_rfl).transfer
    hpriv.symm () ds₀ (fun g hg k hgk => ⟨rfl, hall g hg k hgk⟩)

end TriTail

/-! ### `MeetsTail` rules (derived from `OMeetsTail`) -/

namespace MeetsTail

variable {α : Type u} {w : ℕ} {p : Program} {f : ℕ}

theorem of_meets_withCost {S : Spec α} {T : α → List ℕ → ℕ} {a b : α → List ℕ → ℝ}
    (ha : ∀ x args, 0 < a x args) (hT : ∀ x args, (T x args : ℝ) ≤ a x args)
    (hS : Meets w p f (S.withCost T))
    (hQ : ∀ x args v, Assn.ZeroCredit (S.post x args v)) :
    MeetsTail w p f S a b := by
  refine meetsTail_iff_omeetsTail_none.mpr ?_
  have hSO : OMeets Oracle.none w p f ((S.toOSpec Unit).withCost T) :=
    meets_iff_omeets_none.mp hS
  exact OMeetsTail.of_omeets_withCost (fun x args _ => ha x args) (fun x args _ => hT x args) hSO
    fun x args _ v _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (hQ x args v)

theorem mono_bound {S : Spec α} {a a' b b' : α → List ℕ → ℝ} (hS : MeetsTail w p f S a b)
    (ha : ∀ x args, a x args ≤ a' x args) (hb : ∀ x args, b' x args ≤ b x args) :
    MeetsTail w p f S a' b' :=
  meetsTail_iff_omeetsTail_none.mpr
    ((meetsTail_iff_omeetsTail_none.mp hS).mono_bound (fun x args _ => ha x args)
      (fun x args _ => hb x args))

theorem conseq {S S' : Spec α} {a a' b b' : α → List ℕ → ℝ}
    (hS : MeetsTail w p f S a b)
    (hpre : ∀ x args, S'.pre x args ≤ S.pre x args * Assn.gc)
    (hpost : ∀ x args v, S.post x args v ≤ S'.post x args v * Assn.gc)
    (ha : ∀ x args, a x args ≤ a' x args) (hb : ∀ x args, b' x args ≤ b x args) :
    MeetsTail w p f S' a' b' := by
  refine meetsTail_iff_omeetsTail_none.mpr ?_
  refine (meetsTail_iff_omeetsTail_none.mp hS).conseq
    (fun x args _ => hpre x args)
    (fun x args ds v ds' => ?_)
    (fun x args _ => ha x args)
    (fun x args _ => hb x args)
  simp only [Spec.toOSpec]
  rw [mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (hpost x args v)

/-- Transfer plain `MeetsTail` to any oracle with `O.isPriv = fun _ => false` when `f` never
reaches an oracle index. -/
theorem toOracle {σ : Type} {O : Oracle σ} (hpriv : O.isPriv = fun _ => false)
    {S : Spec α} {a b : α → List ℕ → ℝ} (hno : p.NoOracle O f) (hS : MeetsTail w p f S a b) :
    OMeetsTail O w p f (S.toOSpec σ) (fun x args _ => a x args) (fun x args _ => b x args) :=
  (meetsTail_iff_omeetsTail_none.mp hS).transfer hpriv.symm () (fun _ _ => rfl) hno

end MeetsTail

end Vizing
