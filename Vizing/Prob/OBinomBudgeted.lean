module

public import Vizing.Prob.OBinomLogic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oracle-parametric budgeted-loop binomial domination (`OTriBinom.loop_budgeted`)

Lifts `TriBinom.loop_budgeted`, `TriTail.loop_binom_budgeted`, and
`TriTail.loop_binom_budgeted_lemma_10_1` to an arbitrary `Oracle σ`.

## Main results

* `OTriBinom.loop_budgeted`: compositional `OTriBinom` rule for a mixed deterministic/randomized
  budgeted `while` loop under oracle `O`.
* `OTriTail.loop_binom_budgeted`: direct `OTriTail` corollary.
* `OTriTail.loop_binom_budgeted_lemma_10_1`: `p = 1 / 4` specialization invoking
  `Vizing.lemma_10_1_tail_prefix` directly.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Internal snapshot type for budgeted loops under an oracle -/

private inductive OBudgetSnap (σ : Type) where
  | done (o : Outcome) (st' : State) (ds' : σ) (cost m_end d_end : ℕ)
  | rand (m d : ℕ) (st_cur : State) (ds_cur : σ) (acc : ℕ)

private def OBudgetSnap.pos {σ : Type} : OBudgetSnap σ → ℕ
  | .done _ st' _ _ _ _ => st'.pos
  | .rand _ _ st_cur _ _ => st_cur.pos

private def OBudgetSnap.rem {σ : Type} : OBudgetSnap σ → ℕ
  | .done _ _ _ _ m_end _ => m_end
  | .rand m _ _ _ _ => m

private def OBudgetSnap.isDone {σ : Type} : OBudgetSnap σ → Bool
  | .done _ _ _ _ _ _ => true
  | .rand _ _ _ _ _ => false

private def OBudgetSnap.stepSucceeded {σ : Type} : OBudgetSnap σ → OBudgetSnap σ → Bool
  | .done _ _ _ _ _ _, _ => true
  | .rand m _ _ _ _, .done _ _ _ _ m_end _ => decide (m_end < m)
  | .rand m _ _ _ _, .rand m' _ _ _ _ => decide (m' < m)

namespace OTriBinom

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric budgeted-loop rule** for `OTriBinom`: each non-exiting iteration of
`.loop e body` either performs deterministic work paid from the remaining budget `d`
(`e.size + 1 + k₁ ≤ d`, preserving `m`) or performs one randomized iteration of cost at most `C`
(`e.size + C + 1` including loop overhead) that preserves `d`, never increases `m`, and succeeds
(`j < m`) with conditional probability at least `pEff`. -/
theorem loop_budgeted {e : Expr} {body : Stmt} {C : ℕ} {pEff : unitInterval}
    (I : ℕ → ℕ → Regs → σ → Assn) {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hI : ∀ m d ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m d ρ ds) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ds ≤ Q m (d - (e.size + 1)) .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            OEndsAt O w p ω body
              (outcomePostO (fun ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ' ds')
                (fun u' ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ' ds'))
              st ds hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁})))
    (m₀ d₀ : ℕ) :
    OTriBinom O w p (e.size + C + 1) pEff m₀ d₀ (I m₀ d₀) (.loop e body) Q := by
  classical
  let C_iter := e.size + C + 1
  intro st₀ ds₀ h₀ hf c₀ hc₀ hP₀ hd₀ hin₀ hok₀ hw₀
  let GoodI (m d : ℕ) (st : State) (ds : σ) : Prop :=
    WordsOk w st ∧
    ∃ h, (I m d st.regs ds * Assn.gc) h 0 ∧ h.Disjoint hf ∧ (h.union hf).In st.mem ∧
      h.AddrOkO O.isPriv w
  let GoodEnd (m d : ℕ) (o : Outcome) (st : State) (ds : σ) : Prop :=
    ∃ h, (Q m d o st.regs ds * Assn.gc) h 0 ∧ h.Disjoint hf ∧ (h.union hf).In st.mem ∧
      h.AddrOkO O.isPriv w
  let isDet (m d : ℕ) (ρ : Regs) (ds : σ) : Prop :=
    ∀ st h hf' c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf' →
      (h.union hf').In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
      ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
        OEndsAt O w p ω body
          (outcomePostO (fun ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ' ds')
            (fun u' ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ' ds'))
          st ds hf' k₁
  have hframe_ends : ∀ {Post : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {h_g : Heap}
      {k₁ : ℕ} {ω : ℕ → Bool},
      h_g.Disjoint hf → h_g.AddrOkO O.isPriv w →
      OEndsAt O w p ω body Post st ds (h_g.union hf) k₁ → OEndsAt O w p ω body Post st ds hf k₁ := by
    intro Post st ds h_g k₁ ω hd_gf hok_g ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩
    rw [Heap.disjoint_union_right] at hd₁
    obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcs, hPost, hcg⟩ := hq₁
    have hd_g : hp.Disjoint h_g ∧ hg.Disjoint h_g := Heap.disjoint_union_left.mp hd₁.1
    have hd_f : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd₁.2
    refine ⟨o₁, st₁, ds₁, hp.union (hg.union h_g), hr₁,
      ⟨hp, hg.union h_g, cp, cg, Heap.disjoint_union_right.mpr ⟨hdpg, hd_g.1⟩, rfl, hcs, hPost, hcg⟩,
      Heap.disjoint_union_left.mpr ⟨hd_f.1, Heap.disjoint_union_left.mpr ⟨hd_f.2, hd_gf⟩⟩, ?_,
      Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok₁).1,
        Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok₁).2, hok_g⟩⟩⟩
    rw [Heap.union_assoc] at hin₁ ⊢; rw [Heap.union_assoc]; exact hin₁
  have hstep_data : ∀ m d st ds, GoodI m d st ds →
      (e.evalOut w O.isPriv st = some 0 ∧ e.size + 1 ≤ d ∧ GoodEnd m (d - (e.size + 1)) .normal st ds) ∨
      (∃ v, v ≠ 0 ∧ e.evalOut w O.isPriv st = some v ∧
        ((isDet m d st.regs ds ∧
          ∀ ω, ∃ o₁ st₁ ds₁ k₁, RunsO O w p ω body st ds o₁ st₁ ds₁ k₁ ∧ e.size + 1 + k₁ ≤ d ∧
            (match o₁ with
             | .returned u' => ∃ d', d' + (e.size + 1 + k₁) ≤ d ∧ GoodEnd m d' (.returned u') st₁ ds₁
             | .normal => ∃ d', d' + (e.size + 1 + k₁) ≤ d ∧ GoodI m d' st₁ ds₁)) ∨
        (¬ isDet m d st.regs ds ∧ m ≠ 0 ∧
          (∀ ω, ∃ o₁ st₁ ds₁ k₁, RunsO O w p ω body st ds o₁ st₁ ds₁ k₁ ∧ k₁ ≤ C ∧
            (match o₁ with
             | .returned u' => ∃ j ≤ m, GoodEnd j d (.returned u') st₁ ds₁
             | .normal => ∃ j ≤ m, GoodI j d st₁ ds₁)) ∧
          ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
            OEndsAt O w p ω body
              (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
              st ds hf k₁}))) := by
    intro m d st ds ⟨hw, h, hI_gc, hd, hin, hok⟩
    obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hIm, hcg⟩ := hI_gc
    have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
    obtain ⟨v, hev, hz, hnz⟩ := hI m d st.regs ds
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.addrOkO_union] at hok
    have hval : e.evalOut w O.isPriv st = some v :=
      hev.eval rfl hIm hok.1 ((Heap.in_union hd_rg).mp hin.of_union_left).1
    by_cases hv : v = 0
    · left
      obtain ⟨hd_le, hq_le⟩ := hz hv
      obtain ⟨h_q, h_g2, c_q, c_g2, hd_q, rfl, hcsum2, hQ_r, hcg2⟩ := hq_le h_r c_r hIm
      have hd_q2 : h_q.Disjoint h_g ∧ h_g2.Disjoint h_g := Heap.disjoint_union_left.mp hd_rg
      have hd_qf : h_q.Disjoint hf ∧ h_g2.Disjoint hf := Heap.disjoint_union_left.mp hd.1
      refine ⟨hv ▸ hval, hd_le, h_q.union (h_g2.union h_g), ?_, ?_, ?_, ?_⟩
      · refine ⟨h_q, h_g2.union h_g, c_q, c_g2 + c_g,
          Heap.disjoint_union_right.mpr ⟨hd_q, hd_q2.1⟩, rfl, by omega, hQ_r, ?_⟩
        show 0 ≤ c_g2 + c_g; have : 0 ≤ c_g2 := hcg2; have : 0 ≤ c_g := hcg; omega
      · exact Heap.disjoint_union_left.mpr ⟨hd_qf.1, Heap.disjoint_union_left.mpr ⟨hd_qf.2, hd.2⟩⟩
      · rw [Heap.union_assoc, Heap.union_assoc] at hin ⊢; exact hin
      · exact Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok.1).1,
          Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok.1).2, hok.2⟩⟩
    · right
      refine ⟨v, hv, hval, ?_⟩
      by_cases hdet : isDet m d st.regs ds
      · left
        refine ⟨hdet, fun ω => ?_⟩
        obtain ⟨k₁, hk_le, hend⟩ := hdet st h_r (h_g.union hf) c_r hcr
          (Assn.pure_mul_apply.mpr ⟨rfl, hIm⟩)
          (Heap.disjoint_union_right.mpr ⟨hd_rg, hd.1⟩)
          ((Heap.union_assoc h_r h_g hf).symm ▸ hin) hok.1 hw ω
        obtain ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hframe_ends hd.2 hok.2 hend
        refine ⟨o₁, st₁, ds₁, k₁, hr₁, hk_le, ?_⟩
        obtain ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hsup, hcb⟩ := hq₁
        cases o₁ with
        | returned u' =>
          obtain ⟨d', hd'⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hd'_le, hQd'⟩ := Assn.pure_mul_apply.mp hd'
          exact ⟨d', hd'_le, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hQd', hcb⟩, hd₁, hin₁, hok₁⟩
        | normal =>
          obtain ⟨d', hd'⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hd'_le, hId'⟩ := Assn.pure_mul_apply.mp hd'
          exact ⟨d', hd'_le, (hr₁.wordsOk hw).1, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hId', hcb⟩, hd₁, hin₁, hok₁⟩
      · right
        rcases hnz hv with hdet_alt | ⟨hm0, hrand⟩
        · exact absurd hdet_alt hdet
        · obtain ⟨hall, hprob⟩ := hrand st h_r (h_g.union hf) c_r hcr
            (Assn.pure_mul_apply.mpr ⟨rfl, hIm⟩)
            (Heap.disjoint_union_right.mpr ⟨hd_rg, hd.1⟩)
            ((Heap.union_assoc h_r h_g hf).symm ▸ hin) hok.1 hw
          refine ⟨hdet, hm0, fun ω => ?_, ?_⟩
          · obtain ⟨k₁, hkC, hend⟩ := hall ω
            obtain ⟨o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hframe_ends hd.2 hok.2 hend
            refine ⟨o₁, st₁, ds₁, k₁, hr₁, hkC, ?_⟩
            obtain ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hsup, hcb⟩ := hq₁
            cases o₁ with
            | returned u' =>
              obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
              obtain ⟨hj_le, hQj⟩ := Assn.pure_mul_apply.mp hj
              exact ⟨j, hj_le, h_a.union h_b,
                ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hQj, hcb⟩, hd₁, hin₁, hok₁⟩
            | normal =>
              obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
              obtain ⟨hj_le, hIj⟩ := Assn.pure_mul_apply.mp hj
              exact ⟨j, hj_le, (hr₁.wordsOk hw).1, h_a.union h_b,
                ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hIj, hcb⟩, hd₁, hin₁, hok₁⟩
          · refine le_trans hprob (measure_mono fun ω ⟨k₁, hend⟩ => ⟨k₁, hframe_ends hd.2 hok.2 hend⟩)
  let drainDet (ω : ℕ → Bool) (fuel : ℕ) : ℕ → ℕ → State → σ → ℕ → OBudgetSnap σ :=
    Nat.rec
      (fun m _ st ds acc => .done .normal st ds (acc + (e.size + 1)) m 0)
      (fun _ rec m d st ds acc =>
        if e.evalOut w O.isPriv st = some 0 then
          .done .normal st ds (acc + (e.size + 1)) m (d - (e.size + 1))
        else if isDet m d st.regs ds then
          if h_run : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 then
            let o₁ := h_run.choose.1
            let st₁ := h_run.choose.2.1
            let ds₁ := h_run.choose.2.2.1
            let k₁ := h_run.choose.2.2.2
            let iterCost := e.size + k₁ + 1
            match o₁ with
            | .returned u' =>
              let d' := if h : ∃ d', d' + iterCost ≤ d ∧ GoodEnd m d' (.returned u') st₁ ds₁
                then h.choose else 0
              .done (.returned u') st₁ ds₁ (acc + iterCost) m d'
            | .normal =>
              let d' := if h : ∃ d', d' + iterCost ≤ d ∧ GoodI m d' st₁ ds₁ then h.choose else 0
              rec m d' st₁ ds₁ (acc + iterCost)
          else .rand m d st ds acc
        else .rand m d st ds acc)
      fuel
  let stepRand (ω : ℕ → Bool) : OBudgetSnap σ → OBudgetSnap σ
    | .done o st' ds' cost m_end d_end => .done o st' ds' cost m_end d_end
    | .rand m d st ds acc =>
      if h_run : ∃ y : Outcome × State × σ × ℕ,
          RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 then
        let o₁ := h_run.choose.1
        let st₁ := h_run.choose.2.1
        let ds₁ := h_run.choose.2.2.1
        let k₁ := h_run.choose.2.2.2
        let iterCost := e.size + k₁ + 1
        match o₁ with
        | .returned u' =>
          let m_end :=
            if h_lt : ∃ j' < m, GoodEnd j' d (.returned u') st₁ ds₁ then h_lt.choose
            else if h_le : ∃ j' ≤ m, GoodEnd j' d (.returned u') st₁ ds₁ then h_le.choose
            else m
          .done (.returned u') st₁ ds₁ (acc + iterCost) m_end d
        | .normal =>
          let m_next :=
            if h_lt : ∃ j' < m, GoodI j' d st₁ ds₁ then h_lt.choose
            else if h_le : ∃ j' ≤ m, GoodI j' d st₁ ds₁ then h_le.choose
            else m
          drainDet ω (d + 1) m_next d st₁ ds₁ (acc + iterCost)
      else .rand m d st ds acc
  let snap : ℕ → (ℕ → Bool) → OBudgetSnap σ :=
    fun i ω => Nat.rec (drainDet ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0) (fun _ sn => stepRand ω sn) i
  have hsnap_succ : ∀ i ω, snap (i + 1) ω = stepRand ω (snap i ω) := fun _ _ => rfl
  let pos (i : ℕ) (ω : ℕ → Bool) : ℕ := (snap i ω).pos
  let done (i : ℕ) (ω : ℕ → Bool) : Bool := (snap i ω).isDone
  let X (i : ℕ) (ω : ℕ → Bool) : ℝ :=
    if OBudgetSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) then 1 else 0
  have hdone_mono : ∀ i ω, done i ω = true → done (i + 1) ω = true := fun i ω hd => by
    dsimp only [done] at hd ⊢; rw [hsnap_succ]
    cases hsn : snap i ω with
    | done _ _ _ _ _ _ => rfl
    | rand _ _ _ _ _ => rw [hsn] at hd; cases hd
  have hdrain_rem : ∀ ω fuel m d st ds acc, (drainDet ω fuel m d st ds acc).rem = m := by
    intro ω fuel
    induction fuel with
    | zero => intro _ _ _ _ _; rfl
    | succ fuel ih =>
      intro m d st ds acc
      dsimp only [drainDet]
      by_cases he0 : e.evalOut w O.isPriv st = some 0
      · rw [ite_eq_left he0]; rfl
      · rw [ite_eq_right (fun h => (he0 h).elim)]
        by_cases hdet : isDet m d st.regs ds
        · rw [ite_eq_left hdet]
          by_cases hrun : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2
          · rw [dite_eq_left hrun]
            cases hrun.choose.1 with
            | returned _ => rfl
            | normal => dsimp only; exact ih _ _ _ _ _
          · rw [dite_eq_right (fun h => (hrun h).elim)]; rfl
        · rw [ite_eq_right (fun h => (hdet h).elim)]; rfl
  have hdrain_pos : ∀ ω fuel m d st ds acc, st.pos ≤ (drainDet ω fuel m d st ds acc).pos := by
    intro ω fuel
    induction fuel with
    | zero => intro _ _ _ _ _; exact le_rfl
    | succ fuel ih =>
      intro m d st ds acc
      dsimp only [drainDet]
      by_cases he0 : e.evalOut w O.isPriv st = some 0
      · rw [ite_eq_left he0]; exact le_rfl
      · rw [ite_eq_right (fun h => (he0 h).elim)]
        by_cases hdet : isDet m d st.regs ds
        · rw [ite_eq_left hdet]
          by_cases hrun : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2
          · rw [dite_eq_left hrun]
            have hle : st.pos ≤ hrun.choose.2.1.pos := hrun.choose_spec.pos_le
            cases hrun.choose.1 with
            | returned _ => exact hle
            | normal => dsimp only; exact le_trans hle (ih _ _ _ _ _)
          · rw [dite_eq_right (fun h => (hrun h).elim)]; exact le_rfl
        · rw [ite_eq_right (fun h => (hdet h).elim)]; exact le_rfl
  let DrainPost (ω : ℕ → Bool) (m B : ℕ) : OBudgetSnap σ → Prop
    | .done o st' ds' cost m_end d_end =>
      m_end = m ∧
      RunsO O w p ω (.loop e body) st₀ ds₀ o st' ds' cost ∧
      GoodEnd m_end d_end o st' ds' ∧
      cost + d_end ≤ B
    | .rand m' d' st' ds' acc' =>
      m' = m ∧ 1 ≤ m' ∧ GoodI m' d' st' ds' ∧ e.evalOut w O.isPriv st' ≠ some 0 ∧
      ¬ isDet m' d' st'.regs ds' ∧ st₀.pos ≤ st'.pos ∧ acc' + d' ≤ B ∧
      (∀ o st_f ds_f k_rest, RunsO O w p ω (.loop e body) st' ds' o st_f ds_f k_rest →
        RunsO O w p ω (.loop e body) st₀ ds₀ o st_f ds_f (acc' + k_rest))
  have hdrain_inv : ∀ ω fuel m d st ds acc B,
      d < fuel → GoodI m d st ds → st₀.pos ≤ st.pos → acc + d ≤ B →
      (∀ o st_f ds_f k_rest, RunsO O w p ω (.loop e body) st ds o st_f ds_f k_rest →
        RunsO O w p ω (.loop e body) st₀ ds₀ o st_f ds_f (acc + k_rest)) →
      DrainPost ω m B (drainDet ω fuel m d st ds acc) := by
    intro ω fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro m d st ds acc B hlt hGI hpos hacc hcont
      dsimp only [drainDet]
      rcases hstep_data m d st ds hGI with ⟨he0, hd_le, hGE⟩ | ⟨v, hv, hval, hbranch⟩
      · rw [ite_eq_left he0]
        refine ⟨rfl,
          hcont .normal st ds (e.size + 1) (runsO_loop_iff.mpr (Or.inl ⟨he0, rfl, rfl, rfl, rfl⟩)),
          hGE, by omega⟩
      · have hne0 : e.evalOut w O.isPriv st ≠ some 0 := by
          rw [hval]; intro h; injection h with h0; exact hv h0
        rw [ite_eq_right (fun h => (hne0 h).elim)]
        rcases hbranch with ⟨hdet, hdet_run⟩ | ⟨hndet, hm0, _, _⟩
        · rw [ite_eq_left hdet]
          obtain ⟨o₁, st₁, ds₁, k₁, hr₁, hk_le, hpost₁⟩ := hdet_run ω
          have hrun_ex : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
          rw [dite_eq_left_of_eq_true (eq_true hrun_ex)]
          have hdet_r := hrun_ex.choose_spec.det hr₁
          rw [hdet_r.1, hdet_r.2.1, hdet_r.2.2.1, hdet_r.2.2.2]
          cases o₁ with
          | returned u' =>
            obtain ⟨d₁, hd₁_le, hGE₁⟩ := hpost₁
            have hex_d : ∃ d', d' + (e.size + k₁ + 1) ≤ d ∧ GoodEnd m d' (.returned u') st₁ ds₁ :=
              ⟨d₁, by omega, hGE₁⟩
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hex_d)]
            have hloop_ret : RunsO O w p ω (.loop e body) st ds (.returned u') st₁ ds₁ (e.size + k₁ + 1) :=
              runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u', k₁, hval, hv, hr₁, rfl, rfl⟩))
            exact ⟨rfl, hcont _ _ _ _ hloop_ret, hex_d.choose_spec.2,
              by have := hex_d.choose_spec.1; omega⟩
          | normal =>
            obtain ⟨d₁, hd₁_le, hGI₁⟩ := hpost₁
            have hex_d : ∃ d', d' + (e.size + k₁ + 1) ≤ d ∧ GoodI m d' st₁ ds₁ :=
              ⟨d₁, by omega, hGI₁⟩
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hex_d)]
            have hd'_le := hex_d.choose_spec.1
            refine ih m hex_d.choose st₁ ds₁ (acc + (e.size + k₁ + 1)) B (by omega)
              hex_d.choose_spec.2 (le_trans hpos hr₁.pos_le) (by omega)
              fun o st_f ds_f k_rest hr_rest => ?_
            have hloop_step : RunsO O w p ω (.loop e body) st ds o st_f ds_f (e.size + k₁ + k_rest + 1) :=
              runsO_loop_iff.mpr
                (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k_rest, hval, hv, hr₁, hr_rest, rfl⟩))
            exact (show acc + (e.size + k₁ + k_rest + 1) = acc + (e.size + k₁ + 1) + k_rest by omega) ▸
              hcont o st_f ds_f _ hloop_step
        · rw [ite_eq_right (fun h => (hndet h).elim)]
          exact ⟨rfl, by omega, hGI, hne0, hndet, hpos, hacc, hcont⟩
  have hdrain_prefix : ∀ fuel m d st ds acc ω ω',
      d < fuel → GoodI m d st ds →
      (∀ l < (drainDet ω fuel m d st ds acc).pos, ω' l = ω l) →
      drainDet ω' fuel m d st ds acc = drainDet ω fuel m d st ds acc := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro m d st ds acc ω ω' hlt hGI heq
      dsimp only [drainDet]
      rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
      · rw [ite_eq_left he0, ite_eq_left he0]
      · have hne0 : e.evalOut w O.isPriv st ≠ some 0 := by
          rw [hval]; intro h; injection h with h0; exact hv h0
        rw [ite_eq_right (fun h => (hne0 h).elim), ite_eq_right (fun h => (hne0 h).elim)]
        rcases hbranch with ⟨hdet, hdet_run⟩ | ⟨hndet, _, _, _⟩
        · rw [ite_eq_left hdet, ite_eq_left hdet]
          obtain ⟨o₁, st₁, ds₁, k₁, hr₁, hk_le, hpost₁⟩ := hdet_run ω
          have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
          have hdet₁ := hrun₁.choose_spec.det hr₁
          have hst₁_pos_le : st₁.pos ≤ (drainDet ω (fuel + 1) m d st ds acc).pos := by
            dsimp only [drainDet]
            rw [ite_eq_right (fun h => (hne0 h).elim), ite_eq_left hdet,
              dite_eq_left_of_eq_true (eq_true hrun₁), hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
            cases o₁ with
            | returned _ => exact le_rfl
            | normal => exact hdrain_pos ω fuel _ _ st₁ ds₁ _
          have hr₁' : RunsO O w p ω' body st ds o₁ st₁ ds₁ k₁ :=
            hr₁.congr_bits fun l _ hl => heq l (lt_of_lt_of_le hl hst₁_pos_le)
          have hrun₁' : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω' body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁'⟩
          have hdet₁' := hrun₁'.choose_spec.det hr₁'
          rw [dite_eq_left_of_eq_true (eq_true hrun₁'), dite_eq_left_of_eq_true (eq_true hrun₁),
            hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
            hdet₁'.1, hdet₁'.2.1, hdet₁'.2.2.1, hdet₁'.2.2.2]
          cases o₁ with
          | returned _ => rfl
          | normal =>
            obtain ⟨d₁, hd₁_le, hGI₁⟩ := hpost₁
            have hex_d : ∃ d', d' + (e.size + k₁ + 1) ≤ d ∧ GoodI m d' st₁ ds₁ :=
              ⟨d₁, by omega, hGI₁⟩
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hex_d)]
            have hd'_le := hex_d.choose_spec.1
            have hpos_eq : (drainDet ω fuel m hex_d.choose st₁ ds₁ (acc + (e.size + k₁ + 1))).pos =
                (drainDet ω (fuel + 1) m d st ds acc).pos := by
              dsimp only [drainDet]
              rw [ite_eq_right (fun h => (hne0 h).elim), ite_eq_left hdet,
                dite_eq_left_of_eq_true (eq_true hrun₁),
                hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
              dsimp only; rw [dite_eq_left_of_eq_true (eq_true hex_d)]
            exact ih m hex_d.choose st₁ ds₁ (acc + (e.size + k₁ + 1)) ω ω' (by omega)
              hex_d.choose_spec.2 (hpos_eq.symm ▸ heq)
        · rw [ite_eq_right (fun h => (hndet h).elim), ite_eq_right (fun h => (hndet h).elim)]
  have hdrain_dep : ∀ fuel m d st ds acc ω₁ ω₂,
      d < fuel → GoodI m d st ds → st₀.pos ≤ st.pos →
      (∀ l, st₀.pos ≤ l → ω₁ l = ω₂ l) →
      drainDet ω₁ fuel m d st ds acc = drainDet ω₂ fuel m d st ds acc := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ _ _ _ _ hlt; omega
    | succ fuel ih =>
      intro m d st ds acc ω₁ ω₂ hlt hGI hpos heq
      dsimp only [drainDet]
      rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
      · rw [ite_eq_left he0, ite_eq_left he0]
      · have hne0 : e.evalOut w O.isPriv st ≠ some 0 := by
          rw [hval]; intro h; injection h with h0; exact hv h0
        rw [ite_eq_right (fun h => (hne0 h).elim), ite_eq_right (fun h => (hne0 h).elim)]
        rcases hbranch with ⟨hdet, hdet_run⟩ | ⟨hndet, _, _, _⟩
        · rw [ite_eq_left hdet, ite_eq_left hdet]
          obtain ⟨o₁, st₁, ds₁, k₁, hr₂, hk_le, hpost₁⟩ := hdet_run ω₂
          have hr₁ : RunsO O w p ω₁ body st ds o₁ st₁ ds₁ k₁ :=
            hr₂.congr_bits_ge fun l hl => heq l (le_trans hpos hl)
          have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω₁ body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
          have hrun₂ : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω₂ body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₂⟩
          have hdet₁ := hrun₁.choose_spec.det hr₁
          have hdet₂ := hrun₂.choose_spec.det hr₂
          rw [dite_eq_left_of_eq_true (eq_true hrun₁), dite_eq_left_of_eq_true (eq_true hrun₂),
            hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
            hdet₂.1, hdet₂.2.1, hdet₂.2.2.1, hdet₂.2.2.2]
          cases o₁ with
          | returned _ => rfl
          | normal =>
            obtain ⟨d₁, hd₁_le, hGI₁⟩ := hpost₁
            have hex_d : ∃ d', d' + (e.size + k₁ + 1) ≤ d ∧ GoodI m d' st₁ ds₁ :=
              ⟨d₁, by omega, hGI₁⟩
            dsimp only
            rw [dite_eq_left_of_eq_true (eq_true hex_d)]
            have hd'_le := hex_d.choose_spec.1
            exact ih m hex_d.choose st₁ ds₁ (acc + (e.size + k₁ + 1)) ω₁ ω₂ (by omega)
              hex_d.choose_spec.2 (le_trans hpos hr₂.pos_le) heq
        · rw [ite_eq_right (fun h => (hndet h).elim), ite_eq_right (fun h => (hndet h).elim)]
  let BudInv (i : ℕ) (ω : ℕ → Bool) : OBudgetSnap σ → Prop
    | .done o st' ds' cost m_end d_end =>
      RunsO O w p ω (.loop e body) st₀ ds₀ o st' ds' cost ∧
      GoodEnd m_end d_end o st' ds' ∧
      (m_end : ℝ) + (∑ r' ∈ Finset.range (usedSteps done i ω), X r' ω) ≤ (m₀ : ℝ) ∧
      cost + d_end ≤ d₀ + usedSteps done i ω * C_iter
    | .rand m d st ds acc =>
      1 ≤ m ∧ m ≤ m₀ ∧ GoodI m d st ds ∧ e.evalOut w O.isPriv st ≠ some 0 ∧
      ¬ isDet m d st.regs ds ∧ st₀.pos ≤ st.pos ∧
      (m : ℝ) + (∑ r' ∈ Finset.range i, X r' ω) ≤ (m₀ : ℝ) ∧
      acc + d ≤ d₀ + i * C_iter ∧
      (∀ o st_f ds_f k_rest, RunsO O w p ω (.loop e body) st ds o st_f ds_f k_rest →
        RunsO O w p ω (.loop e body) st₀ ds₀ o st_f ds_f (acc + k_rest))
  have hGoodI₀ : GoodI m₀ d₀ st₀ ds₀ :=
    ⟨hw₀, h₀, ⟨h₀, Heap.empty, c₀, -c₀, Heap.disjoint_empty_right h₀, (Heap.union_empty h₀).symm,
      by omega, hP₀, by show 0 ≤ -c₀; omega⟩, hd₀, hin₀, hok₀⟩
  have hInv : ∀ i ω, BudInv i ω (snap i ω) := by
    intro i ω
    induction i with
    | zero =>
      have hdp := hdrain_inv ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0 d₀ (Nat.lt_succ_self d₀) hGoodI₀ le_rfl
        (by omega) (fun _ _ _ _ hr => by simpa using hr)
      change BudInv 0 ω (drainDet ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0)
      cases hsn : drainDet ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0 with
      | done o st' ds' cost m_end d_end =>
        rw [hsn] at hdp
        obtain ⟨rfl, hr, hGE, hcost⟩ := hdp
        have hused0 : usedSteps done 0 ω = 0 := by simp [usedSteps]
        refine ⟨hr, hGE, ?_, ?_⟩
        · rw [hused0]; simp
        · rw [hused0]; simpa using hcost
      | rand m d st ds acc =>
        rw [hsn] at hdp
        obtain ⟨rfl, hm1, hGI, hne0, hndet, hpos, hacc, hcont⟩ := hdp
        exact ⟨hm1, le_rfl, hGI, hne0, hndet, hpos, by simp, by simpa using hacc, hcont⟩
    | succ i ih =>
      rw [hsnap_succ]
      cases hsn : snap i ω with
      | done o st' ds' cost m_end d_end =>
        rw [hsn] at ih
        have hdone_i : done i ω = true := by dsimp only [done]; rw [hsn]; rfl
        have hused_eq : usedSteps done (i + 1) ω = usedSteps done i ω :=
          usedSteps_const_ge hdone_mono (Nat.le_succ i) hdone_i
        obtain ⟨hr, hg, hm_le, hcost_le⟩ := ih
        dsimp only [stepRand, BudInv]; rw [hused_eq]
        exact ⟨hr, hg, hm_le, hcost_le⟩
      | rand m d st ds acc =>
        rw [hsn] at ih
        obtain ⟨hm1, hmm0, hGI, hne0, hndet, hpos, hrem_le, hacc, hcont⟩ := ih
        have hdone_i : done i ω = false := by dsimp only [done]; rw [hsn]; rfl
        rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
        · exact absurd he0 hne0
        · rcases hbranch with ⟨hdet, _⟩ | ⟨_, _, hrand_run, _⟩
          · exact absurd hdet hndet
          · obtain ⟨o₁, st₁, ds₁, k₁, hr₁, hkC, hpost₁⟩ := hrand_run ω
            have hrun_ex : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 :=
              ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
            have hdet_r := hrun_ex.choose_spec.det hr₁
            have hacc_next : acc + (e.size + k₁ + 1) + d ≤ d₀ + (i + 1) * C_iter := by
              have hmul : (i + 1) * C_iter = i * C_iter + C_iter := by ring
              dsimp only [C_iter] at hmul hacc ⊢; omega
            dsimp only [stepRand]
            rw [dite_eq_left_of_eq_true (eq_true hrun_ex),
              hdet_r.1, hdet_r.2.1, hdet_r.2.2.1, hdet_r.2.2.2]
            cases o₁ with
            | returned u' =>
              obtain ⟨j₀, hj₀m, hGE₀⟩ := hpost₁
              set m_end :=
                if h_lt : ∃ j' < m, GoodEnd j' d (.returned u') st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodEnd j' d (.returned u') st₁ ds₁ then h_le.choose
                else m
              have hm_end_spec : m_end ≤ m ∧ GoodEnd m_end d (.returned u') st₁ ds₁ := by
                dsimp only [m_end]
                split_ifs with h_lt h_le
                · exact ⟨le_of_lt h_lt.choose_spec.1, h_lt.choose_spec.2⟩
                · exact h_le.choose_spec
                · exact absurd ⟨j₀, hj₀m, hGE₀⟩ h_le
              have hsnap_eq : snap (i + 1) ω =
                  .done (.returned u') st₁ ds₁ (acc + (e.size + k₁ + 1)) m_end d := by
                rw [hsnap_succ, hsn]; dsimp only [stepRand]
                rw [dite_eq_left_of_eq_true (eq_true hrun_ex),
                  hdet_r.1, hdet_r.2.1, hdet_r.2.2.1, hdet_r.2.2.2]
              have hused_i1 : usedSteps done (i + 1) ω = i + 1 := by
                refine usedSteps_eq_first hdone_mono le_rfl (by dsimp only [done]; rw [hsnap_eq]; rfl) fun l hl => ?_
                cases hdl : done l ω with
                | false => rfl
                | true =>
                  have := done_mono_le hdone_mono (Nat.le_of_lt_succ hl) hdl
                  rw [hdone_i] at this; cases this
              have hX_step : (m_end : ℝ) + X i ω ≤ (m : ℝ) := by
                dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBudgetSnap.stepSucceeded]
                by_cases hlt : m_end < m
                · simp only [decide_eq_true hlt, ↓reduceIte]; exact_mod_cast (hlt : m_end + 1 ≤ m)
                · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                  exact_mod_cast hm_end_spec.1
              have hloop_ret : RunsO O w p ω (.loop e body) st ds (.returned u') st₁ ds₁ (e.size + k₁ + 1) :=
                runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u', k₁, hval, hv, hr₁, rfl, rfl⟩))
              refine ⟨hcont _ _ _ _ hloop_ret, hm_end_spec.2, ?_, ?_⟩
              · rw [hused_i1, Finset.sum_range_succ]; linarith
              · rw [hused_i1]; exact hacc_next
            | normal =>
              obtain ⟨j₀, hj₀m, hGI₀⟩ := hpost₁
              set m_next :=
                if h_lt : ∃ j' < m, GoodI j' d st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodI j' d st₁ ds₁ then h_le.choose
                else m
              have hm_next_spec : m_next ≤ m ∧ GoodI m_next d st₁ ds₁ := by
                dsimp only [m_next]
                split_ifs with h_lt h_le
                · exact ⟨le_of_lt h_lt.choose_spec.1, h_lt.choose_spec.2⟩
                · exact h_le.choose_spec
                · exact absurd ⟨j₀, hj₀m, hGI₀⟩ h_le
              have hcont' : ∀ o st_f ds_f k_rest,
                  RunsO O w p ω (.loop e body) st₁ ds₁ o st_f ds_f k_rest →
                  RunsO O w p ω (.loop e body) st₀ ds₀ o st_f ds_f (acc + (e.size + k₁ + 1) + k_rest) := by
                intro o st_f ds_f k_rest hr_rest
                have hloop_step : RunsO O w p ω (.loop e body) st ds o st_f ds_f (e.size + k₁ + k_rest + 1) :=
                  runsO_loop_iff.mpr
                    (Or.inr (Or.inr ⟨v, st₁, ds₁, k₁, k_rest, hval, hv, hr₁, hr_rest, rfl⟩))
                exact (show acc + (e.size + k₁ + k_rest + 1) = acc + (e.size + k₁ + 1) + k_rest by omega) ▸
                  hcont o st_f ds_f _ hloop_step
              have hdp := hdrain_inv ω (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1))
                (d₀ + (i + 1) * C_iter) (Nat.lt_succ_self d) hm_next_spec.2
                (le_trans hpos hr₁.pos_le) hacc_next hcont'
              have hsnap_eq : snap (i + 1) ω =
                  drainDet ω (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1)) := by
                rw [hsnap_succ, hsn]; dsimp only [stepRand]
                rw [dite_eq_left_of_eq_true (eq_true hrun_ex),
                  hdet_r.1, hdet_r.2.1, hdet_r.2.2.1, hdet_r.2.2.2]
              cases hdn : drainDet ω (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1)) with
              | done o st' ds' cost m_end d_end =>
                rw [hdn] at hdp hsnap_eq
                obtain ⟨rfl, hr_f, hGE_f, hcost_f⟩ := hdp
                have hused_i1 : usedSteps done (i + 1) ω = i + 1 := by
                  refine usedSteps_eq_first hdone_mono le_rfl (by dsimp only [done]; rw [hsnap_eq]; rfl) fun l hl => ?_
                  cases hdl : done l ω with
                  | false => rfl
                  | true =>
                    have := done_mono_le hdone_mono (Nat.le_of_lt_succ hl) hdl
                    rw [hdone_i] at this; cases this
                have hX_step : (m_next : ℝ) + X i ω ≤ (m : ℝ) := by
                  dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBudgetSnap.stepSucceeded]
                  by_cases hlt : m_next < m
                  · simp only [decide_eq_true hlt, ↓reduceIte]; exact_mod_cast (hlt : m_next + 1 ≤ m)
                  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                    exact_mod_cast hm_next_spec.1
                refine ⟨hr_f, hGE_f, ?_, ?_⟩
                · rw [hused_i1, Finset.sum_range_succ]; linarith
                · rw [hused_i1]; exact hcost_f
              | rand m' d' st' ds' acc' =>
                rw [hdn] at hdp hsnap_eq
                obtain ⟨rfl, hm1', hGI', hne0', hndet', hpos', hacc', hcont''⟩ := hdp
                have hX_step : (m_next : ℝ) + X i ω ≤ (m : ℝ) := by
                  dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBudgetSnap.stepSucceeded]
                  by_cases hlt : m_next < m
                  · simp only [decide_eq_true hlt, ↓reduceIte]; exact_mod_cast (hlt : m_next + 1 ≤ m)
                  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                    exact_mod_cast hm_next_spec.1
                refine ⟨hm1', le_trans hm_next_spec.1 hmm0, hGI', hne0', hndet', hpos', ?_, hacc', hcont''⟩
                rw [Finset.sum_range_succ]; linarith
  have hpos_ge : ∀ i ω, st₀.pos ≤ pos i ω := fun i ω => by
    have hinv := hInv i ω
    cases hsn : snap i ω with
    | done o st' ds' cost m_end d_end => rw [hsn] at hinv; dsimp only [pos]; rw [hsn]; exact hinv.1.pos_le
    | rand m d st ds acc => rw [hsn] at hinv; dsimp only [pos]; rw [hsn]; exact hinv.2.2.2.2.2.1
  have hpos_step : ∀ i ω, pos i ω ≤ pos (i + 1) ω := fun i ω => by
    dsimp only [pos]; rw [hsnap_succ]
    cases hsn : snap i ω with
    | done _ _ _ _ _ _ => exact le_rfl
    | rand m d st ds acc =>
      dsimp only [stepRand]
      by_cases hrun : ∃ y : Outcome × State × σ × ℕ,
          RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2
      · rw [dite_eq_left hrun]
        have hle : st.pos ≤ hrun.choose.2.1.pos := hrun.choose_spec.pos_le
        cases hrun.choose.1 with
        | returned _ => exact hle
        | normal =>
          dsimp only
          exact le_trans hle (hdrain_pos ω (d + 1) _ d hrun.choose.2.1 hrun.choose.2.2.1 _)
      · rw [dite_eq_right (fun h => (hrun h).elim)]
  let τ (i : ℕ) (ω : ℕ → Bool) : Option (ℕ × OBudgetSnap σ) := some (pos i ω, snap i ω)
  have hτ_prefix : ∀ i, PrefixDetermined (τ i) := by
    intro i
    induction i with
    | zero =>
      intro ω ω' q sn hω heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at hω
      obtain ⟨rfl, rfl⟩ := hω
      have h0 := hdrain_prefix (d₀ + 1) m₀ d₀ st₀ ds₀ 0 ω ω' (Nat.lt_succ_self d₀) hGoodI₀ heq
      show some ((drainDet ω' (d₀ + 1) m₀ d₀ st₀ ds₀ 0).pos, drainDet ω' (d₀ + 1) m₀ d₀ st₀ ds₀ 0) =
        some ((drainDet ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0).pos, drainDet ω (d₀ + 1) m₀ d₀ st₀ ds₀ 0)
      rw [h0]
    | succ i ih =>
      intro ω ω' q sn hω heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at hω
      obtain ⟨rfl, rfl⟩ := hω
      have hprev := ih (show τ i ω = some (pos i ω, snap i ω) from rfl)
        fun l hl => heq l (lt_of_lt_of_le hl (hpos_step i ω))
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at hprev
      have hprev_eq : snap i ω' = snap i ω := hprev.2
      have hnext_eq : snap (i + 1) ω' = snap (i + 1) ω := by
        rw [hsnap_succ, hsnap_succ, hprev_eq]
        cases hsn : snap i ω with
        | done _ _ _ _ _ _ => rfl
        | rand m d st ds acc =>
          have hinv := hInv i ω
          rw [hsn] at hinv
          obtain ⟨_, _, hGI, hne0, hndet, -, -, -, -⟩ := hinv
          rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
          · exact absurd he0 hne0
          · rcases hbranch with ⟨hdet, _⟩ | ⟨_, _, hrand_run, _⟩
            · exact absurd hdet hndet
            · obtain ⟨o₁, st₁, ds₁, k₁, hr₁, _, hpost₁⟩ := hrand_run ω
              have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
                  RunsO O w p ω body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
              have hdet₁ := hrun₁.choose_spec.det hr₁
              have hst₁_pos_le : st₁.pos ≤ pos (i + 1) ω := by
                dsimp only [pos]; rw [hsnap_succ, hsn]; dsimp only [stepRand]
                rw [dite_eq_left_of_eq_true (eq_true hrun₁),
                  hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
                cases o₁ with
                | returned _ => exact le_rfl
                | normal => dsimp only; exact hdrain_pos ω (d + 1) _ d st₁ ds₁ _
              have hr₁' : RunsO O w p ω' body st ds o₁ st₁ ds₁ k₁ :=
                hr₁.congr_bits fun l _ hl => heq l (lt_of_lt_of_le hl hst₁_pos_le)
              have hrun₁' : ∃ y : Outcome × State × σ × ℕ,
                  RunsO O w p ω' body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁'⟩
              have hdet₁' := hrun₁'.choose_spec.det hr₁'
              dsimp only [stepRand]
              rw [dite_eq_left_of_eq_true (eq_true hrun₁'), dite_eq_left_of_eq_true (eq_true hrun₁),
                hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
                hdet₁'.1, hdet₁'.2.1, hdet₁'.2.2.1, hdet₁'.2.2.2]
              cases o₁ with
              | returned _ => rfl
              | normal =>
                obtain ⟨j₀, hj₀m, hGI₀⟩ := hpost₁
                set m_next :=
                  if h_lt : ∃ j' < m, GoodI j' d st₁ ds₁ then h_lt.choose
                  else if h_le : ∃ j' ≤ m, GoodI j' d st₁ ds₁ then h_le.choose
                  else m
                have hGI_next : GoodI m_next d st₁ ds₁ := by
                  dsimp only [m_next]
                  split_ifs with h_lt h_le
                  · exact h_lt.choose_spec.2
                  · exact h_le.choose_spec.2
                  · exact absurd ⟨j₀, hj₀m, hGI₀⟩ h_le
                have hpos_dn :
                    (drainDet ω (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1))).pos =
                      pos (i + 1) ω := by
                  dsimp only [pos]; rw [hsnap_succ, hsn]; dsimp only [stepRand]
                  rw [dite_eq_left_of_eq_true (eq_true hrun₁),
                    hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
                exact hdrain_prefix (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1)) ω ω'
                  (Nat.lt_succ_self d) hGI_next (hpos_dn.symm ▸ heq)
      simp only [τ, pos, hnext_eq]
  have hsnap_dep : ∀ i, DependsOn (snap i) {j | st₀.pos ≤ j} := fun i => by
    induction i with
    | zero =>
      intro ω₁ ω₂ heq
      exact hdrain_dep (d₀ + 1) m₀ d₀ st₀ ds₀ 0 ω₁ ω₂ (Nat.lt_succ_self d₀) hGoodI₀ le_rfl heq
    | succ i ih =>
      intro ω₁ ω₂ heq
      have hprev := ih heq
      rw [hsnap_succ, hsnap_succ, hprev]
      cases hsn : snap i ω₂ with
      | done _ _ _ _ _ _ => rfl
      | rand m d st ds acc =>
        have hinv := hInv i ω₂
        rw [hsn] at hinv
        obtain ⟨_, _, hGI, hne0, hndet, hpos, -, -, -⟩ := hinv
        rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
        · exact absurd he0 hne0
        · rcases hbranch with ⟨hdet, _⟩ | ⟨_, _, hrand_run, _⟩
          · exact absurd hdet hndet
          · obtain ⟨o₁, st₁, ds₁, k₁, hr₂, _, hpost₁⟩ := hrand_run ω₂
            have hr₁ : RunsO O w p ω₁ body st ds o₁ st₁ ds₁ k₁ :=
              hr₂.congr_bits_ge fun l hl => heq l (le_trans hpos hl)
            have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω₁ body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
            have hrun₂ : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω₂ body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, k₁), hr₂⟩
            have hdet₁ := hrun₁.choose_spec.det hr₁
            have hdet₂ := hrun₂.choose_spec.det hr₂
            dsimp only [stepRand]
            rw [dite_eq_left_of_eq_true (eq_true hrun₁), dite_eq_left_of_eq_true (eq_true hrun₂),
              hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
              hdet₂.1, hdet₂.2.1, hdet₂.2.2.1, hdet₂.2.2.2]
            cases o₁ with
            | returned _ => rfl
            | normal =>
              obtain ⟨j₀, hj₀m, hGI₀⟩ := hpost₁
              set m_next :=
                if h_lt : ∃ j' < m, GoodI j' d st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodI j' d st₁ ds₁ then h_le.choose
                else m
              have hGI_next : GoodI m_next d st₁ ds₁ := by
                dsimp only [m_next]
                split_ifs with h_lt h_le
                · exact h_lt.choose_spec.2
                · exact h_le.choose_spec.2
                · exact absurd ⟨j₀, hj₀m, hGI₀⟩ h_le
              exact hdrain_dep (d + 1) m_next d st₁ ds₁ (acc + (e.size + k₁ + 1)) ω₁ ω₂
                (Nat.lt_succ_self d) hGI_next (le_trans hpos hr₂.pos_le) heq
  let τPair (i : ℕ) (ω : ℕ → Bool) : Option (ℕ × (OBudgetSnap σ × OBudgetSnap σ)) :=
    some (pos (i + 1) ω, (snap i ω, snap (i + 1) ω))
  have hτPair_prefix : ∀ i, PrefixDetermined (τPair i) := by
    intro i ω ω' q xy hω heq
    simp only [τPair, Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl, rfl⟩ := hω
    have h1 := hτ_prefix (i + 1) (show τ (i + 1) ω = some (pos (i + 1) ω, snap (i + 1) ω) from rfl) heq
    have h0 := hτ_prefix i (show τ i ω = some (pos i ω, snap i ω) from rfl)
      fun l hl => heq l (lt_of_lt_of_le hl (hpos_step i ω))
    simp only [τ, Option.some.injEq, Prod.mk.injEq] at h0 h1
    simp only [τPair, pos, h0.2, h1.2]
  have hdone_meas : ∀ i, Measurable (done i) := fun i => by
    have hm := measurable_match_prefixDetermined_fun (τ i) (hτ_prefix i) false
      (fun sn _ => sn.isDone) (fun _ _ _ _ => measurable_const)
    refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hm
    simp [τ, done]
  have hX_meas : ∀ i, Measurable[stoppedAlgebra (fun ω => some (pos (i + 1) ω))] (X i) := fun i => by
    have hm0 : Measurable (X i) := by
      have hm := measurable_match_prefixDetermined_fun (τPair i) (hτPair_prefix i) (0 : ℝ)
        (fun xy _ => if OBudgetSnap.stepSucceeded xy.1 xy.2 then (1 : ℝ) else 0)
        (fun _ _ _ _ => measurable_const)
      refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hm
      simp [τPair, X]
    refine measurable_stoppedAlgebra_of_prefix hm0 fun ω ω' q hq heq => ?_
    simp only [Option.some.injEq] at hq
    have hp' := hτPair_prefix i
      (show τPair i ω = some (q, (snap i ω, snap (i + 1) ω)) by simp [τPair, hq]) heq
    simp only [τPair, Option.some.injEq, Prod.mk.injEq] at hp'
    simp only [X, hp'.2.1, hp'.2.2]
  have hX_cond : ∀ i A, MeasurableSet[stoppedAlgebra (fun ω => some (pos i ω))] A →
      coins.real A * (pEff : ℝ) ≤ ∫ ω in A, X i ω ∂coins := by
    intro i A hA
    let E : Set (ℕ → Bool) := {ω | OBudgetSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true}
    have hX_ind : X i = E.indicator (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases h : OBudgetSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true <;> simp [X, E, h]
    have hE_meas : MeasurableSet E := by
      have hX_m0 : Measurable (X i) := (hX_meas i).mono (stoppedAlgebra_le _) le_rfl
      have hE_eq : E = {ω | X i ω = 1} := by
        ext ω
        by_cases h : OBudgetSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true <;> simp [X, E, h]
      rw [hE_eq]; exact measurableSet_eq_fun hX_m0 measurable_const
    rw [hX_ind]
    have hA' : MeasurableSet[stoppedAlgebra (fun ω => (τ i ω).map Prod.fst)] A := hA
    refine le_setIntegral_indicator_of_prefix (τ i) (hτ_prefix i) hA' hE_meas pEff.2.1 pEff.2.2
      (fun _ hnone => by simp [τ] at hnone) ?_
    intro ω q sn hτw
    simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτw
    obtain ⟨rfl, rfl⟩ := hτw
    have hinv := hInv i ω
    cases hsn : snap i ω with
    | done o st' ds' cost m_end d_end =>
      refine ⟨Set.univ, fun _ _ _ => rfl, ?_, fun ω' heq _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal pEff.2.2
      · have hτ' := hτ_prefix i (show τ i ω = some ((OBudgetSnap.done o st' ds' cost m_end d_end).pos,
            .done o st' ds' cost m_end d_end) by simp [τ, pos, hsn]) (by simpa [pos, hsn] using heq)
        simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτ'
        rw [Set.mem_ofPred_eq, hτ'.2]; rfl
    | rand m d st ds acc =>
      rw [hsn] at hinv
      obtain ⟨_, _, hGI, hne0, hndet, -, -, -, -⟩ := hinv
      rcases hstep_data m d st ds hGI with ⟨he0, _, _⟩ | ⟨v, hv, hval, hbranch⟩
      · exact absurd he0 hne0
      · rcases hbranch with ⟨hdet, _⟩ | ⟨_, _, _, hprob⟩
        · exact absurd hdet hndet
        · let G : Set (ℕ → Bool) := {ω' | ∃ k₁,
            OEndsAt O w p ω' body
              (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
              st ds hf k₁}
          refine ⟨G, ?_, hprob, fun ω' heq hG => ?_⟩
          · intro ω₁ ω₂ hagree
            have hiff : ∀ k₁, OEndsAt O w p ω₁ body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds')) st ds hf k₁ ↔
                OEndsAt O w p ω₂ body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds')) st ds hf k₁ := fun k₁ =>
              ⟨fun he => he.congr_bits_ge fun l hl => (hagree l (by simpa [pos, hsn, OBudgetSnap.pos] using hl)).symm,
               fun he => he.congr_bits_ge fun l hl => hagree l (by simpa [pos, hsn, OBudgetSnap.pos] using hl)⟩
            exact propext (exists_congr hiff)
          · have hτ' := hτ_prefix i (show τ i ω = some ((OBudgetSnap.rand m d st ds acc).pos,
                .rand m d st ds acc) by simp [τ, pos, hsn]) (by simpa [pos, hsn] using heq)
            simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτ'
            have hsn' : snap i ω' = .rand m d st ds acc := hτ'.2
            obtain ⟨k₁, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ := hG
            have hrun' : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω' body st ds y.1 y.2.1 y.2.2.1 y.2.2.2 :=
              ⟨(o₁, st₁, ds₁, k₁), hr₁⟩
            have hdet' := hrun'.choose_spec.det hr₁
            obtain ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hsup, hcb⟩ := hq₁
            rw [Set.mem_ofPred_eq, hsnap_succ, hsn']
            dsimp only [stepRand]
            rw [dite_eq_left_of_eq_true (eq_true hrun'),
              hdet'.1, hdet'.2.1, hdet'.2.2.1, hdet'.2.2.2]
            cases o₁ with
            | returned u' =>
              obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
              obtain ⟨hj_lt, hQj⟩ := Assn.pure_mul_apply.mp hj
              have h_lt : ∃ j' < m, GoodEnd j' d (.returned u') st₁ ds₁ :=
                ⟨j, hj_lt, h_a.union h_b,
                  ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hQj, hcb⟩, hd₁, hin₁, hok₁⟩
              dsimp only; rw [dite_eq_left_of_eq_true (eq_true h_lt)]
              simp [OBudgetSnap.stepSucceeded, h_lt.choose_spec.1]
            | normal =>
              obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
              obtain ⟨hj_lt, hIj⟩ := Assn.pure_mul_apply.mp hj
              have h_lt : ∃ j' < m, GoodI j' d st₁ ds₁ :=
                ⟨j, hj_lt, (hr₁.wordsOk hGI.1).1, h_a.union h_b,
                  ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hIj, hcb⟩, hd₁, hin₁, hok₁⟩
              dsimp only; rw [dite_eq_left_of_eq_true (eq_true h_lt)]
              have hrem := hdrain_rem ω' (d + 1) h_lt.choose d st₁ ds₁ (acc + (e.size + k₁ + 1))
              cases hdn : drainDet ω' (d + 1) h_lt.choose d st₁ ds₁ (acc + (e.size + k₁ + 1)) with
              | done _ _ _ _ m_end _ =>
                rw [hdn] at hrem; dsimp only [OBudgetSnap.rem] at hrem; subst hrem
                simp [OBudgetSnap.stepSucceeded, h_lt.choose_spec.1]
              | rand m' _ _ _ _ =>
                rw [hdn] at hrem; dsimp only [OBudgetSnap.rem] at hrem; subst hrem
                simp [OBudgetSnap.stepSucceeded, h_lt.choose_spec.1]
  refine ⟨{
    pos := pos
    done := done
    X := X
    pos_ge := hpos_ge
    pos_dep := fun i ω₁ ω₂ heq => congrArg OBudgetSnap.pos (hsnap_dep i heq)
    pos_prefix := fun i ω ω' q hq heq => by
      simp only [Option.some.injEq] at hq
      have h1 := hτ_prefix i (show τ i ω = some (q, snap i ω) by simp [τ, hq]) heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at h1
      exact congrArg some h1.1
    pos_mono := hpos_step
    done_mono := hdone_mono
    done_prefix := fun i ω ω' heq => by
      have h1 := hτ_prefix i (show τ i ω = some (pos i ω, snap i ω) from rfl) heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at h1
      exact congrArg OBudgetSnap.isDone h1.2
    done_dep := fun i ω₁ ω₂ heq => congrArg OBudgetSnap.isDone (hsnap_dep i heq)
    done_meas := hdone_meas
    X_meas := hX_meas
    X_dep := fun i ω₁ ω₂ heq => by dsimp only [X]; rw [hsnap_dep i heq, hsnap_dep (i + 1) heq]
    X_bin := fun i ω => by dsimp only [X]; split_ifs <;> simp
    X_cond := hX_cond
    end_ok := fun ω N hdN => by
      have hinv := hInv N ω
      cases hsn : snap N ω with
      | rand _ _ _ _ _ => dsimp only [done] at hdN; rw [hsn] at hdN; cases hdN
      | done o st' ds' cost m_end d_end =>
        rw [hsn] at hinv
        obtain ⟨hr, ⟨h', hq', hd', hin', hok'⟩, hm_le, hcost_le⟩ := hinv
        exact ⟨o, st', ds', cost, h', m_end, d_end, hr, by dsimp only [pos]; rw [hsn]; rfl,
          hq', hd', hin', hok', hm_le, hcost_le⟩
    not_done_bound := fun ω N hdN => by
      have hinv := hInv N ω
      cases hsn : snap N ω with
      | done _ _ _ _ _ _ => dsimp only [done] at hdN; rw [hsn] at hdN; cases hdN
      | rand m d st ds acc =>
        rw [hsn] at hinv
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hinv.1
        have hrem := hinv.2.2.2.2.2.2.1
        linarith
  }⟩

end OTriBinom

namespace OTriTail

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric exponential tail for a budgeted loop**. -/
theorem loop_binom_budgeted {e : Expr} {body : Stmt} {C : ℕ} {pEff : unitInterval}
    (hp : (0 : ℝ) < (pEff : ℝ))
    (I : ℕ → ℕ → Regs → σ → Assn) {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hI : ∀ m d ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m d ρ ds) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ds ≤ Q m (d - (e.size + 1)) .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            OEndsAt O w p ω body
              (outcomePostO (fun ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ' ds')
                (fun u' ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ' ds'))
              st ds hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁})))
    (s D : ℕ) :
    OTriTail O w p (I s D) (.loop e body) (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((D : ℝ) + (2 * (s : ℝ) / (pEff : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (s : ℝ) :=
  (OTriBinom.loop_budgeted I hI s D).to_otriTail hp

/-- **Oracle-parametric general-`pEff` Lemma 10.1 specialization of `loop_binom_budgeted`**: works
for any per-attempt success probability `pEff > 0` (including rejection-sampling probabilities
`< 1 / 4` from `randBelowMask`), whenever `lam / 100 ≤ s`. -/
theorem loop_binom_budgeted_lemma_10_1_of_p {e : Expr} {body : Stmt} {C : ℕ}
    {pEff : unitInterval} (hp : 0 < (pEff : ℝ))
    (I : ℕ → ℕ → Regs → σ → Assn) {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hI : ∀ m d ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m d ρ ds) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ds ≤ Q m (d - (e.size + 1)) .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            OEndsAt O w p ω body
              (outcomePostO (fun ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ' ds')
                (fun u' ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ' ds'))
              st ds hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁) ∧
            ENNReal.ofReal (pEff : ℝ) ≤ coins {ω | ∃ k₁,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁})))
    {s D : ℕ} {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    OTriTail O w p (I s D) (.loop e body) (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((D : ℝ) + (2 * (s : ℝ) / (pEff : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (lam / 100) :=
  (OTriBinom.loop_budgeted I hI s D).to_otriTail_lemma_10_1_of_p hp hlam

/-- **Oracle-parametric Lemma 10.1 (`p = 1 / 4`) specialization of `loop_binom_budgeted`**, derived
directly from `OTriTail.loop_binom_budgeted_lemma_10_1_of_p`. -/
theorem loop_binom_budgeted_lemma_10_1 {e : Expr} {body : Stmt} {C : ℕ}
    (I : ℕ → ℕ → Regs → σ → Assn) {Q : ℕ → ℕ → Outcome → Regs → σ → Assn}
    (hI : ∀ m d ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m d ρ ds) e v ∧
      (v = 0 → e.size + 1 ≤ d ∧ I m d ρ ds ≤ Q m (d - (e.size + 1)) .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 →
        (∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ k₁, e.size + 1 + k₁ ≤ d ∧
            OEndsAt O w p ω body
              (outcomePostO (fun ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * I m d' ρ' ds')
                (fun u' ρ' ds' => ⨆ d', ⌜d' + (e.size + 1 + k₁) ≤ d⌝ * Q m d' (.returned u') ρ' ds'))
              st ds hf k₁) ∨
        (m ≠ 0 ∧
          ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m d ρ ds) h c → h.Disjoint hf →
            (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
            (∀ ω, ∃ k₁ ≤ C,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁) ∧
            ENNReal.ofReal (1 / 4 : ℝ) ≤ coins {ω | ∃ k₁,
              OEndsAt O w p ω body
                (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j d ρ' ds')
                  (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j d (.returned u') ρ' ds'))
                st ds hf k₁})))
    {s D : ℕ} (_hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    OTriTail O w p (I s D) (.loop e body) (fun o ρ ds => ⨆ m', ⨆ d', Q m' d' o ρ ds)
      ((D : ℝ) + (8 * (s : ℝ)) * ((e.size + C + 1 : ℕ) : ℝ)) (lam / 100) := by
  let pQuarter : unitInterval := ⟨1 / 4, by norm_num, by norm_num⟩
  have h := loop_binom_budgeted_lemma_10_1_of_p (pEff := pQuarter) (D := D) (by norm_num) I hI hlam
  have heq : 2 * (s : ℝ) / (pQuarter : ℝ) = 8 * (s : ℝ) := by simp [pQuarter]; ring
  simpa only [heq] using h

end OTriTail

end Vizing
