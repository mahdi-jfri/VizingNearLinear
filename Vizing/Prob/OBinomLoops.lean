module

public import Vizing.Prob.OBinomLogic
public import Vizing.Prob.OracleBridge
public import Vizing.Prob.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Oracle-parametric randomized inner-loop rules for `OTriBinom`

Lifts `TriBinom.loop_randBelowMask_pre` and `TriBinom.loop_randBelowMask` to an arbitrary
`Oracle σ`, directly matching Algorithm 7 (`Prime-U-Fans`) calling the dictionary oracle and
sampling via `randBelowMask`.

## Main results

* `OTriBinom.loop_randBelowMask_pre`: inner `while` loop
  `.loop e (.seq pre_in (.seq (.call r rbm [ek, emask]) t))` under oracle `O`.
* `OTriBinom.loop_randBelowMask`: inner `while` loop `.loop e (.seq (.call r rbm [ek, emask]) t)`
  under oracle `O` (no pre-draw step).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Memory-free transfer for `randBelowMask` -/

private theorem noMemStmt_randBelowMask : NoMemStmt randBelowMask := by
  simp [randBelowMask, NoMemStmt, NoMemExpr]

private theorem allCalls_randBelowMask {σ : Type} {O : Oracle σ} {p : Program} :
    randBelowMask.AllCalls p fun g => O.call g = none := by
  intro g hg
  simp [randBelowMask, Stmt.DirectCalls] at hg

private theorem runsO_randBelowMask_of_round {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {mem : ℕ → ℕ} {pos k b j u : ℕ} {ds : σ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) (hu : u < k)
    (hrej : ∀ l < j, k ≤ readWord ω (pos + l * w) b)
    (hacc : readWord ω (pos + j * w) b = u) :
    ∃ st', RunsO O w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) ds
        (.returned u) st' ds (15 + (j + 1) * 10) ∧
      st'.mem = mem ∧ st'.pos = pos + (j + 1) * w := by
  obtain ⟨st', hrun, hmem, hpos⟩ :=
    runs_randBelowMask_of_round (w := w) (p := p) (ω := ω) (mem := mem) (pos := pos)
      hk1 hkb hb hw1 hu hrej hacc
  have hrunO : RunsO O w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) ds
      (.returned u) st' ds (15 + (j + 1) * 10) :=
    (runsO_iff_runs_of_noMem noMemStmt_randBelowMask allCalls_randBelowMask
      (fun g hg => by simp [randBelowMask, Stmt.DirectCalls] at hg)).mpr ⟨rfl, hrun⟩
  exact ⟨st', hrunO, hmem, hpos⟩

/-! ### Internal snapshot type for stepping one raw `rand` attempt at a time -/

private inductive OBinomRbmSnap (σ : Type) where
  | done (o : Outcome) (st' : State) (ds' : σ) (cost : ℕ) (m_end : ℕ)
  | inRbm (m : ℕ) (st_iter : State) (ds_iter : σ) (st_pre : State) (ds_pre : σ)
      (k_pre k b j acc : ℕ)

private def OBinomRbmSnap.pos {σ : Type} (w : ℕ) : OBinomRbmSnap σ → ℕ
  | .done _ st' _ _ _ => st'.pos
  | .inRbm _ _ _ st_pre _ _ _ _ j _ => st_pre.pos + j * w

private def OBinomRbmSnap.isDone {σ : Type} : OBinomRbmSnap σ → Bool
  | .done _ _ _ _ _ => true
  | .inRbm _ _ _ _ _ _ _ _ _ _ => false

private def OBinomRbmSnap.stepSucceeded {σ : Type} : OBinomRbmSnap σ → OBinomRbmSnap σ → Bool
  | .done _ _ _ _ _, _ => true
  | .inRbm m _ _ _ _ _ _ _ _ _, .done _ _ _ _ m_end => decide (m_end < m)
  | .inRbm m _ _ _ _ _ _ _ _ _, .inRbm m' _ _ _ _ _ _ _ _ _ => decide (m' < m)

/-- Loop body for `pre_in : Option Stmt`: either `rbm ;; t` or `s_pre ;; (rbm ;; t)`. -/
private def optORbmBody (pre_in : Option Stmt) (r rbm : ℕ) (ek emask : Expr) (t : Stmt) : Stmt :=
  match pre_in with
  | none => .seq (.call r rbm [ek, emask]) t
  | some s_pre => .seq s_pre (.seq (.call r rbm [ek, emask]) t)

/-- Body cost helper for `optORbmBody`. -/
private def optORbmBodyCost (pre_in : Option Stmt) (k_pre innerCost : ℕ) : ℕ :=
  match pre_in with
  | none => innerCost
  | some _ => k_pre + innerCost + 1

/-- Deterministic per-raw-attempt cost overhead for `optORbmBody`. -/
private def optORbmRawCost (pre_in : Option Stmt) (e ek emask : Expr) (C_pre C_t : ℕ) : ℕ :=
  match pre_in with
  | none => e.size + argsSize [ek, emask] + 28 + C_t
  | some _ => e.size + C_pre + argsSize [ek, emask] + 29 + C_t

/-- Shared core theorem proving `OTriBinom` for `.loop e (optORbmBody pre_in r rbm ek emask t)`. -/
private theorem otriBinom_optRbmBody {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {e : Expr} {pre_in : Option Stmt} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    {c_mask C_pre C_t : ℕ} (hc_mask : 1 ≤ c_mask)
    (I : ℕ → Regs → σ → Assn) {Q : ℕ → Outcome → Regs → σ → Assn} {pProb : unitInterval}
    (hOrbm : O.call rbm = none) (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q m .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ st_pre ds_pre k_pre,
            (match pre_in with
             | none => st_pre = st ∧ ds_pre = ds ∧ k_pre = 0
             | some s_pre => RunsO O w p ω s_pre st ds .normal st_pre ds_pre k_pre ∧ k_pre ≤ C_pre) ∧
            WordsOk w st_pre ∧
            ∃ (k b : ℕ) (Good : Finset ℕ),
              1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
              WordRAM.evalArgsOut w O.isPriv st_pre [ek, emask] = some [k, 2 ^ b - 1] ∧
              Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
              (∀ u < k, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ ds₁ kt h₁, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
                      (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j (.returned u') ρ' ds')
                      o₁ st₁.regs ds₁ * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w) ∧
              (∀ u ∈ Good, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ ds₁ kt h₁, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
                      (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j (.returned u') ρ' ds')
                      o₁ st₁.regs ds₁ * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w)))
    (m₀ d₀ : ℕ) (hd_exit : e.size + 1 ≤ d₀) :
    let pEff : unitInterval := ⟨(pProb : ℝ) / (c_mask : ℝ),
      div_nonneg pProb.2.1 (Nat.cast_nonneg c_mask),
      by
        have hcm1 : (1 : ℝ) ≤ (c_mask : ℝ) := by exact_mod_cast hc_mask
        exact (div_le_one (by linarith)).mpr (le_trans pProb.2.2 hcm1)⟩
    OTriBinom O w p (optORbmRawCost pre_in e ek emask C_pre C_t) pEff m₀ d₀ (I m₀)
      (.loop e (optORbmBody pre_in r rbm ek emask t))
      (fun m' d' o ρ ds => ⌜d' = d₀ - (e.size + 1)⌝ * Q m' o ρ ds) := by
  classical
  intro pEff
  let body := optORbmBody pre_in r rbm ek emask t
  let C_raw := optORbmRawCost pre_in e ek emask C_pre C_t
  intro st₀ ds₀ h₀ hf c₀ hc₀ hP₀ hd₀ hin₀ hok₀ hw₀
  let GoodI (m : ℕ) (st : State) (ds : σ) : Prop :=
    WordsOk w st ∧
    ∃ h, (I m st.regs ds * Assn.gc) h 0 ∧ h.Disjoint hf ∧ (h.union hf).In st.mem ∧
      h.AddrOkO O.isPriv w
  let GoodEnd (m : ℕ) (o : Outcome) (st : State) (ds : σ) : Prop :=
    ∃ h, (Q m o st.regs ds * Assn.gc) h 0 ∧ h.Disjoint hf ∧ (h.union hf).In st.mem ∧
      h.AddrOkO O.isPriv w
  let ActiveData (m : ℕ) (st_pre : State) (ds_pre : σ) (k b : ℕ) (Good : Finset ℕ) : Prop :=
    WordsOk w st_pre ∧
    1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
    WordRAM.evalArgsOut w O.isPriv st_pre [ek, emask] = some [k, 2 ^ b - 1] ∧
    Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
    (∀ u < k, ∀ pos' : ℕ, ∀ ω',
      let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
      ∃ o₁ st₁ ds₁ kt, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
        (match o₁ with
         | .returned u' => ∃ j ≤ m, GoodEnd j (.returned u') st₁ ds₁
         | .normal => ∃ j ≤ m, GoodI j st₁ ds₁)) ∧
    (∀ u ∈ Good, ∀ pos' : ℕ, ∀ ω',
      let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
      ∃ o₁ st₁ ds₁ kt, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
        (match o₁ with
         | .returned u' => ∃ j < m, GoodEnd j (.returned u') st₁ ds₁
         | .normal => ∃ j < m, GoodI j st₁ ds₁))
  let PreOk (m : ℕ) (st : State) (ds : σ) (st_pre : State) (ds_pre : σ) (k_pre : ℕ)
      (ω : ℕ → Bool) : Prop :=
    (match pre_in with
     | none => st_pre = st ∧ ds_pre = ds ∧ k_pre = 0
     | some s_pre => RunsO O w p ω s_pre st ds .normal st_pre ds_pre k_pre ∧ k_pre ≤ C_pre) ∧
    ∃ k b Good, ActiveData m st_pre ds_pre k b Good
  have hstep_data : ∀ m st ds, GoodI m st ds →
      (GoodEnd m .normal st ds ∧ e.evalOut w O.isPriv st = some 0) ∨
      (∃ v, v ≠ 0 ∧ m ≠ 0 ∧ e.evalOut w O.isPriv st = some v ∧
        ∀ ω, ∃ st_pre ds_pre k_pre, PreOk m st ds st_pre ds_pre k_pre ω) := by
    intro m st ds ⟨hw, h, hI_gc, hd, hin, hok⟩
    obtain ⟨h_r, h_g, c_r, c_g, hd_rg, rfl, hcsum, hIm, hcg⟩ := hI_gc
    have hcr : c_r ≤ 0 := by have : 0 ≤ c_g := hcg; omega
    obtain ⟨v, hev, hz, hnz⟩ := hI m st.regs ds
    rw [Heap.disjoint_union_left] at hd
    rw [Heap.addrOkO_union] at hok
    have hval : e.evalOut w O.isPriv st = some v :=
      hev.eval rfl hIm hok.1 ((Heap.in_union hd_rg).mp hin.of_union_left).1
    by_cases hv : v = 0
    · left
      have hq := hz hv h_r c_r hIm
      obtain ⟨h_q, h_g2, c_q, c_g2, hd_q, rfl, hcsum2, hQ_r, hcg2⟩ := hq
      have hd_q2 : h_q.Disjoint h_g ∧ h_g2.Disjoint h_g := Heap.disjoint_union_left.mp hd_rg
      have hd_qf : h_q.Disjoint hf ∧ h_g2.Disjoint hf := Heap.disjoint_union_left.mp hd.1
      refine ⟨⟨h_q.union (h_g2.union h_g), ?_, ?_, ?_, ?_⟩, hv ▸ hval⟩
      · refine ⟨h_q, h_g2.union h_g, c_q, c_g2 + c_g,
          Heap.disjoint_union_right.mpr ⟨hd_q, hd_q2.1⟩, rfl, by omega, hQ_r, ?_⟩
        show 0 ≤ c_g2 + c_g; have : 0 ≤ c_g2 := hcg2; have : 0 ≤ c_g := hcg; omega
      · exact Heap.disjoint_union_left.mpr ⟨hd_qf.1, Heap.disjoint_union_left.mpr ⟨hd_qf.2, hd.2⟩⟩
      · rw [Heap.union_assoc, Heap.union_assoc] at hin ⊢; exact hin
      · exact Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok.1).1,
          Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok.1).2, hok.2⟩⟩
    · right
      obtain ⟨hm0, hpre_all⟩ := hnz hv
      refine ⟨v, hv, hm0, hval, fun ω => ?_⟩
      obtain ⟨st_pre, ds_pre, k_pre, hpre_run, hw_pre, k, b, Good, hk1, hkb, hck, hb, hw1, hvs,
        hGood, hcard, ht_all, ht_good⟩ :=
        hpre_all st h_r (h_g.union hf) c_r hcr (Assn.pure_mul_apply.mpr ⟨rfl, hIm⟩)
          (Heap.disjoint_union_right.mpr ⟨hd_rg, hd.1⟩)
          ((Heap.union_assoc h_r h_g hf).symm ▸ hin) hok.1 hw ω
      have hframe_post : ∀ {o₁ : Outcome} {st₁ : State} {h₁ : Heap} {A : Assn},
          (A * Assn.gc) h₁ 0 → h₁.Disjoint (h_g.union hf) → (h₁.union (h_g.union hf)).In st₁.mem →
          h₁.AddrOkO O.isPriv w →
          ∃ h₂, (A * Assn.gc) h₂ 0 ∧ h₂.Disjoint hf ∧ (h₂.union hf).In st₁.mem ∧
            h₂.AddrOkO O.isPriv w := by
        intro o₁ st₁ h₁ A hA hd₁ hin₁ hok₁
        rw [Heap.disjoint_union_right] at hd₁
        obtain ⟨hp, hg, cp, cg, hdpg, rfl, hcs, hAp, hcg1⟩ := hA
        have hd_g : hp.Disjoint h_g ∧ hg.Disjoint h_g := Heap.disjoint_union_left.mp hd₁.1
        have hd_f : hp.Disjoint hf ∧ hg.Disjoint hf := Heap.disjoint_union_left.mp hd₁.2
        refine ⟨hp.union (hg.union h_g),
          ⟨hp, hg.union h_g, cp, cg, Heap.disjoint_union_right.mpr ⟨hdpg, hd_g.1⟩, rfl, hcs, hAp, hcg1⟩,
          Heap.disjoint_union_left.mpr ⟨hd_f.1, Heap.disjoint_union_left.mpr ⟨hd_f.2, hd.2⟩⟩, ?_,
          Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok₁).1,
            Heap.addrOkO_union.mpr ⟨(Heap.addrOkO_union.mp hok₁).2, hok.2⟩⟩⟩
        rw [Heap.union_assoc] at hin₁ ⊢; rw [Heap.union_assoc]; exact hin₁
      refine ⟨st_pre, ds_pre, k_pre, ?_, k, b, Good, hw_pre, hk1, hkb, hck, hb, hw1, hvs,
        hGood, hcard, ?_, ?_⟩
      · cases pre_in <;> exact hpre_run
      · intro u hu pos' ω'
        obtain ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hktC, hq₁, hd₁, hin₁, hok₁⟩ := ht_all u hu pos' ω'
        obtain ⟨h₂, hq₂, hd₂, hin₂, hok₂⟩ := hframe_post (o₁ := o₁) hq₁ hd₁ hin₁ hok₁
        have hu_lt : u < 2 ^ w :=
          lt_of_lt_of_le (lt_of_lt_of_le hu hkb) (Nat.pow_le_pow_right (by norm_num) hb)
        have hst_u_w : WordsOk w { st_pre with regs := Function.update st_pre.regs r u, pos := pos' } :=
          ⟨fun i => by by_cases hi : i = r <;> simp [hi, hu_lt, hw_pre.1], hw_pre.2⟩
        refine ⟨o₁, st₁, ds₁, kt, hr₁, hktC, ?_⟩
        obtain ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hsup, hcb⟩ := hq₂
        cases o₁ with
        | returned u' =>
          obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hj_le, hQj⟩ := Assn.pure_mul_apply.mp hj
          exact ⟨j, hj_le, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hQj, hcb⟩, hd₂, hin₂, hok₂⟩
        | normal =>
          obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hj_le, hIj⟩ := Assn.pure_mul_apply.mp hj
          exact ⟨j, hj_le, (hr₁.wordsOk hst_u_w).1, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hIj, hcb⟩, hd₂, hin₂, hok₂⟩
      · intro u hu pos' ω'
        have hu_k : u < k := Finset.mem_range.mp (hGood hu)
        obtain ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hktC, hq₁, hd₁, hin₁, hok₁⟩ := ht_good u hu pos' ω'
        obtain ⟨h₂, hq₂, hd₂, hin₂, hok₂⟩ := hframe_post (o₁ := o₁) hq₁ hd₁ hin₁ hok₁
        have hu_lt : u < 2 ^ w :=
          lt_of_lt_of_le (lt_of_lt_of_le hu_k hkb) (Nat.pow_le_pow_right (by norm_num) hb)
        have hst_u_w : WordsOk w { st_pre with regs := Function.update st_pre.regs r u, pos := pos' } :=
          ⟨fun i => by by_cases hi : i = r <;> simp [hi, hu_lt, hw_pre.1], hw_pre.2⟩
        refine ⟨o₁, st₁, ds₁, kt, hr₁, hktC, ?_⟩
        obtain ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hsup, hcb⟩ := hq₂
        cases o₁ with
        | returned u' =>
          obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hj_lt, hQj⟩ := Assn.pure_mul_apply.mp hj
          exact ⟨j, hj_lt, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hQj, hcb⟩, hd₂, hin₂, hok₂⟩
        | normal =>
          obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp hsup
          obtain ⟨hj_lt, hIj⟩ := Assn.pure_mul_apply.mp hj
          exact ⟨j, hj_lt, (hr₁.wordsOk hst_u_w).1, h_a.union h_b,
            ⟨h_a, h_b, c_a, c_b, hd_ab, rfl, hcs, hIj, hcb⟩, hd₂, hin₂, hok₂⟩
  let pickPre (ω : ℕ → Bool) (st : State) (ds : σ) : State × σ × ℕ :=
    match pre_in with
    | none => (st, ds, 0)
    | some s_pre =>
      if h : ∃ y : State × σ × ℕ, RunsO O w p ω s_pre st ds .normal y.1 y.2.1 y.2.2 then h.choose
      else (st, ds, 0)
  let pickKB (m : ℕ) (st_pre : State) (ds_pre : σ) : ℕ × ℕ :=
    if h : ∃ kb : ℕ × ℕ, ∃ Good, ActiveData m st_pre ds_pre kb.1 kb.2 Good then h.choose else (1, 0)
  have hpickPre_eq : ∀ m st ds ω st_pre ds_pre k_pre,
      PreOk m st ds st_pre ds_pre k_pre ω →
      pickPre ω st ds = (st_pre, ds_pre, k_pre) := by
    intro m st ds ω st_pre ds_pre k_pre ⟨hpr, _⟩
    dsimp only [pickPre]
    cases pre_in with
    | none => exact Prod.ext hpr.1.symm (Prod.ext hpr.2.1.symm hpr.2.2.symm)
    | some s_pre =>
      dsimp only
      have hex : ∃ y : State × σ × ℕ, RunsO O w p ω s_pre st ds .normal y.1 y.2.1 y.2.2 :=
        ⟨(st_pre, ds_pre, k_pre), hpr.1⟩
      rw [dite_eq_left hex]
      have hdet := hex.choose_spec.det hpr.1
      exact Prod.ext hdet.2.1 (Prod.ext hdet.2.2.1 hdet.2.2.2)
  have hpickKB : ∀ m st_pre ds_pre, (∃ k b Good, ActiveData m st_pre ds_pre k b Good) →
      ∃ Good, ActiveData m st_pre ds_pre (pickKB m st_pre ds_pre).1 (pickKB m st_pre ds_pre).2 Good := by
    intro m st_pre ds_pre ⟨k, b, Good, hact⟩
    have hex : ∃ kb : ℕ × ℕ, ∃ Good, ActiveData m st_pre ds_pre kb.1 kb.2 Good := ⟨(k, b), Good, hact⟩
    dsimp only [pickKB]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact hex.choose_spec
  let enterIter (ω : ℕ → Bool) (m : ℕ) (st : State) (ds : σ) (acc : ℕ) : OBinomRbmSnap σ :=
    if e.evalOut w O.isPriv st = some 0 then
      .done .normal st ds (acc + (e.size + 1)) m
    else
      let pr := pickPre ω st ds
      let kb := pickKB m pr.1 pr.2.1
      .inRbm m st ds pr.1 pr.2.1 pr.2.2 kb.1 kb.2 0 acc
  let nextSnap (ω : ℕ → Bool) : OBinomRbmSnap σ → OBinomRbmSnap σ
    | .done o st' ds' cost m_end => .done o st' ds' cost m_end
    | .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
      let x := readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
      if k ≤ x then
        .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b (j + 1) acc
      else
        let st_u : State :=
          { st_pre with regs := Function.update st_pre.regs r x, pos := st_pre.pos + (j + 1) * w }
        if h_run : ∃ y : Outcome × State × σ × ℕ,
            RunsO O w p ω t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 then
          let o₁ := h_run.choose.1
          let st₁ := h_run.choose.2.1
          let ds₁ := h_run.choose.2.2.1
          let kt := h_run.choose.2.2.2
          let innerCost := argsSize [ek, emask] + (15 + (j + 1) * 10) + 1 + kt + 1
          let bodyCost := optORbmBodyCost pre_in k_pre innerCost
          let iterCost := e.size + bodyCost + 1
          match o₁ with
          | .returned u' =>
            let m_end :=
              if h_lt : ∃ j' < m, GoodEnd j' (.returned u') st₁ ds₁ then h_lt.choose
              else if h_le : ∃ j' ≤ m, GoodEnd j' (.returned u') st₁ ds₁ then h_le.choose
              else m
            .done (.returned u') st₁ ds₁ (acc + iterCost) m_end
          | .normal =>
            let m_next :=
              if h_lt : ∃ j' < m, GoodI j' st₁ ds₁ then h_lt.choose
              else if h_le : ∃ j' ≤ m, GoodI j' st₁ ds₁ then h_le.choose
              else m
            enterIter ω m_next st₁ ds₁ (acc + iterCost)
        else
          .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b (j + 1) acc
  let initSnap (ω : ℕ → Bool) : OBinomRbmSnap σ := enterIter ω m₀ st₀ ds₀ 0
  let snap : ℕ → (ℕ → Bool) → OBinomRbmSnap σ :=
    fun i ω => Nat.rec (initSnap ω) (fun _ sn => nextSnap ω sn) i
  have hsnap_succ : ∀ i ω, snap (i + 1) ω = nextSnap ω (snap i ω) := fun _ _ => rfl
  let pos (i : ℕ) (ω : ℕ → Bool) : ℕ := (snap i ω).pos w
  let done (i : ℕ) (ω : ℕ → Bool) : Bool := (snap i ω).isDone
  let X (i : ℕ) (ω : ℕ → Bool) : ℝ :=
    if OBinomRbmSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) then 1 else 0
  have hGoodI₀ : GoodI m₀ st₀ ds₀ :=
    ⟨hw₀, h₀, ⟨h₀, Heap.empty, c₀, -c₀, Heap.disjoint_empty_right h₀, (Heap.union_empty h₀).symm,
      by omega, hP₀, by show 0 ≤ -c₀; omega⟩, hd₀, hin₀, hok₀⟩
  let RbmInv (i : ℕ) (ω : ℕ → Bool) : OBinomRbmSnap σ → Prop
    | .done o st' ds' cost m_end =>
      RunsO O w p ω (.loop e body) st₀ ds₀ o st' ds' cost ∧
      GoodEnd m_end o st' ds' ∧
      (m_end : ℝ) + (∑ r' ∈ Finset.range (usedSteps done i ω), X r' ω) ≤ (m₀ : ℝ) ∧
      cost + (d₀ - (e.size + 1)) ≤ d₀ + usedSteps done i ω * C_raw
    | .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
      1 ≤ m ∧ m ≤ m₀ ∧ GoodI m st_iter ds_iter ∧ e.evalOut w O.isPriv st_iter ≠ some 0 ∧
      st₀.pos ≤ st_iter.pos ∧ st_iter.pos ≤ st_pre.pos ∧
      (match pre_in with
       | none => st_pre = st_iter ∧ ds_pre = ds_iter ∧ k_pre = 0
       | some s_pre => RunsO O w p ω s_pre st_iter ds_iter .normal st_pre ds_pre k_pre ∧ k_pre ≤ C_pre) ∧
      (∃ Good, ActiveData m st_pre ds_pre k b Good) ∧
      (∀ l < j, k ≤ readWord ω (st_pre.pos + l * w) w &&& (2 ^ b - 1)) ∧
      (m : ℝ) + (∑ r' ∈ Finset.range i, X r' ω) ≤ (m₀ : ℝ) ∧
      acc + j * 10 ≤ i * C_raw ∧
      (∀ o st' ds' k_rest, RunsO O w p ω (.loop e body) st_iter ds_iter o st' ds' k_rest →
        RunsO O w p ω (.loop e body) st₀ ds₀ o st' ds' (acc + k_rest))
  have hdone_mono : ∀ i ω, done i ω = true → done (i + 1) ω = true := fun i ω hd => by
    dsimp only [done] at hd ⊢
    rw [hsnap_succ]
    cases hsn : snap i ω with
    | done _ _ _ _ _ => rfl
    | inRbm _ _ _ _ _ _ _ _ _ _ => rw [hsn] at hd; cases hd
  have hInv : ∀ i ω, RbmInv i ω (snap i ω) := by
    intro i ω
    induction i with
    | zero =>
      dsimp only [snap, initSnap, enterIter]
      rcases hstep_data m₀ st₀ ds₀ hGoodI₀ with ⟨hg0, he0⟩ | ⟨v, hv, hm0, hval, hpre⟩
      · rw [ite_eq_left he0]
        have hused0 : usedSteps done 0 ω = 0 := by simp [usedSteps]
        refine ⟨runsO_loop_iff.mpr (Or.inl ⟨he0, rfl, rfl, rfl, by omega⟩), hg0, ?_, ?_⟩
        · rw [hused0]; simp
        · rw [hused0]; omega
      · have hne0 : e.evalOut w O.isPriv st₀ ≠ some 0 := by
          rw [hval]; intro h; injection h with h0; exact hv h0
        rw [ite_eq_right (fun h => (hne0 h).elim)]
        obtain ⟨st_pre, ds_pre, k_pre, hpr_ok⟩ := hpre ω
        have hpeq := hpickPre_eq m₀ st₀ ds₀ ω st_pre ds_pre k_pre hpr_ok
        rw [hpeq]
        have hpos_pre : st₀.pos ≤ st_pre.pos := by
          have h1 := hpr_ok.1
          cases pre_in with
          | none => rw [h1.1]
          | some _ => exact h1.1.pos_le
        refine ⟨by omega, le_rfl, hGoodI₀, hne0, le_rfl, hpos_pre, hpr_ok.1,
          hpickKB m₀ st_pre ds_pre hpr_ok.2,
          fun _ hl => absurd hl (Nat.not_lt_zero _), by simp, by simp,
          fun _ _ _ _ hr => by simpa using hr⟩
    | succ i ih =>
      rw [hsnap_succ]
      cases hsn : snap i ω with
      | done o st' ds' cost m_end =>
        rw [hsn] at ih
        have hdone_i : done i ω = true := by dsimp only [done]; rw [hsn]; rfl
        have hused_eq : usedSteps done (i + 1) ω = usedSteps done i ω :=
          usedSteps_const_ge hdone_mono (Nat.le_succ i) hdone_i
        obtain ⟨hr, hg, hm_le, hcost_le⟩ := ih
        dsimp only [nextSnap, RbmInv]
        rw [hused_eq]
        exact ⟨hr, hg, hm_le, hcost_le⟩
      | inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
        rw [hsn] at ih
        obtain ⟨hm1, hmm0, hGI, hne0, hpos0, hpos_pre, hpre_run, ⟨Good, hact⟩,
          hrej, hrem_le, hacc, hcont⟩ := ih
        have hdone_i : done i ω = false := by dsimp only [done]; rw [hsn]; rfl
        obtain ⟨hw_pre, hk1, hkb, hck, hb, hw1, hvs, hGood, hcard, ht_all, ht_good⟩ := hact
        dsimp only [nextSnap]
        by_cases hx : k ≤ readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
        · rw [ite_eq_left hx]
          have hX_i : X i ω = 0 := by
            dsimp only [X]; rw [hsnap_succ, hsn]; dsimp only [nextSnap]
            simp only [ite_eq_left hx, OBinomRbmSnap.stepSucceeded, lt_self_iff_false, decide_false,
              Bool.false_eq_true, ↓reduceIte]
          refine ⟨hm1, hmm0, hGI, hne0, hpos0, hpos_pre, hpre_run,
            ⟨Good, hw_pre, hk1, hkb, hck, hb, hw1, hvs, hGood, hcard, ht_all, ht_good⟩,
            fun l hl => (Nat.lt_succ_iff_lt_or_eq.mp hl).elim (hrej l) (fun h => h ▸ hx),
            ?_, ?_, hcont⟩
          · rw [Finset.sum_range_succ, hX_i, add_zero]; exact hrem_le
          · have hmul1 : (i + 1) * C_raw = i * C_raw + C_raw := by ring
            have hmul2 : (j + 1) * 10 = j * 10 + 10 := by ring
            have hC_ge10 : 10 ≤ C_raw := by
              dsimp only [C_raw]; cases pre_in <;> dsimp only [optORbmRawCost] <;> omega
            omega
        · rw [ite_eq_right (fun h => (hx h).elim)]
          have hx_lt : readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1) < k := Nat.lt_of_not_ge hx
          set u := readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
          set st_u : State :=
            { st_pre with regs := Function.update st_pre.regs r u, pos := st_pre.pos + (j + 1) * w }
          obtain ⟨o₁, st₁, ds₁, kt, hr₁, hktC, hpost₁⟩ :=
            ht_all u hx_lt (st_pre.pos + (j + 1) * w) ω
          have hrun_ex : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₁⟩
          rw [dite_eq_left_of_eq_true (eq_true hrun_ex)]
          have hdet := hrun_ex.choose_spec.det hr₁
          rw [hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2]
          obtain ⟨st_rbm, hrun_rbm, hmem_rbm, hpos_rbm⟩ :=
            runsO_randBelowMask_of_round (O := O) (w := w) (p := p) (ω := ω) (mem := st_pre.mem)
              (pos := st_pre.pos) (ds := ds_pre) hk1 hkb hb hw1 hx_lt
              (fun l hl => by rw [← readWord_and_mask ω _ hb]; exact hrej l hl)
              (by rw [← readWord_and_mask ω _ hb])
          have hcall : RunsO O w p ω (.call r rbm [ek, emask]) st_pre ds_pre .normal st_u ds_pre
              (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1) := by
            refine runsO_call_proc_iff hOrbm |>.mpr
              ⟨[k, 2 ^ b - 1], randBelowMask, .returned u, st_rbm, 15 + (j + 1) * 10,
                hvs, hrbm, hrun_rbm, rfl, ?_, rfl⟩
            cases st_rbm; dsimp only [st_u] at hmem_rbm hpos_rbm ⊢; rw [hmem_rbm, hpos_rbm]; rfl
          have hinner_run : RunsO O w p ω (.seq (.call r rbm [ek, emask]) t) st_pre ds_pre
              o₁ st₁ ds₁ (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1 + kt + 1) :=
            runsO_seq_iff.mpr (Or.inr ⟨st_u, ds_pre, _, kt, hcall, hr₁, rfl⟩)
          let innerCost := argsSize [ek, emask] + (15 + (j + 1) * 10) + 1 + kt + 1
          let bodyCost := optORbmBodyCost pre_in k_pre innerCost
          let iterCost := e.size + bodyCost + 1
          have hbody_run : RunsO O w p ω body st_iter ds_iter o₁ st₁ ds₁ bodyCost := by
            dsimp only [body, optORbmBody, bodyCost, optORbmBodyCost] at hpre_run ⊢
            cases pre_in with
            | none => rw [← hpre_run.1, ← hpre_run.2.1]; exact hinner_run
            | some s_pre =>
              exact runsO_seq_iff.mpr (Or.inr ⟨st_pre, ds_pre, k_pre, innerCost, hpre_run.1, hinner_run, rfl⟩)
          have hacc_bound : acc + iterCost ≤ (i + 1) * C_raw := by
            have hstep_eq : (i + 1) * C_raw = i * C_raw + C_raw := by ring
            have hmul : (j + 1) * 10 = j * 10 + 10 := by ring
            dsimp only [iterCost, bodyCost, innerCost, C_raw] at hstep_eq hacc ⊢
            cases pre_in with
            | none => dsimp only [optORbmBodyCost, optORbmRawCost] at hstep_eq hacc hpre_run ⊢; omega
            | some _ =>
              dsimp only [optORbmBodyCost, optORbmRawCost] at hstep_eq hacc hpre_run ⊢
              have := hpre_run.2; omega
          rcases hstep_data m st_iter ds_iter hGI with ⟨_, he0⟩ | ⟨v, hv, _, hval, _⟩
          · exact absurd he0 hne0
          · cases o₁ with
            | returned u' =>
              obtain ⟨j₀, hj₀m, hGE_j₀⟩ := hpost₁
              set m_end :=
                if h_lt : ∃ j' < m, GoodEnd j' (.returned u') st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodEnd j' (.returned u') st₁ ds₁ then h_le.choose
                else m
              have hm_end_spec : m_end ≤ m ∧ GoodEnd m_end (.returned u') st₁ ds₁ := by
                dsimp only [m_end]
                split_ifs with h_lt h_le
                · exact ⟨le_of_lt h_lt.choose_spec.1, h_lt.choose_spec.2⟩
                · exact h_le.choose_spec
                · exact absurd ⟨j₀, hj₀m, hGE_j₀⟩ h_le
              have hsnap_eq : snap (i + 1) ω = .done (.returned u') st₁ ds₁ (acc + iterCost) m_end := by
                rw [hsnap_succ, hsn]; dsimp only [nextSnap]
                rw [ite_eq_right (fun h => (hx h).elim), dite_eq_left_of_eq_true (eq_true hrun_ex),
                  hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2]
              have hused_i1 : usedSteps done (i + 1) ω = i + 1 := by
                refine usedSteps_eq_first hdone_mono le_rfl (by dsimp only [done]; rw [hsnap_eq]; rfl) fun l hl => ?_
                cases hdl : done l ω with
                | false => rfl
                | true =>
                  have := done_mono_le hdone_mono (Nat.le_of_lt_succ hl) hdl
                  rw [hdone_i] at this; cases this
              have hX_step : (m_end : ℝ) + X i ω ≤ (m : ℝ) := by
                dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBinomRbmSnap.stepSucceeded]
                by_cases hlt : m_end < m
                · simp only [decide_eq_true hlt, ↓reduceIte]
                  exact_mod_cast (hlt : m_end + 1 ≤ m)
                · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                  exact_mod_cast hm_end_spec.1
              have hloop_ret : RunsO O w p ω (.loop e body) st_iter ds_iter (.returned u') st₁ ds₁ iterCost :=
                runsO_loop_iff.mpr (Or.inr (Or.inl ⟨v, u', bodyCost, hval, hv, hbody_run, rfl, rfl⟩))
              refine ⟨hcont _ _ _ _ hloop_ret, hm_end_spec.2, ?_, ?_⟩
              · rw [hused_i1, Finset.sum_range_succ]; linarith
              · rw [hused_i1]; dsimp only [iterCost, bodyCost, innerCost] at hacc_bound; omega
            | normal =>
              obtain ⟨j₀, hj₀m, hGI_j₀⟩ := hpost₁
              set m_next :=
                if h_lt : ∃ j' < m, GoodI j' st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodI j' st₁ ds₁ then h_le.choose
                else m
              have hm_next_spec : m_next ≤ m ∧ GoodI m_next st₁ ds₁ := by
                dsimp only [m_next]
                split_ifs with h_lt h_le
                · exact ⟨le_of_lt h_lt.choose_spec.1, h_lt.choose_spec.2⟩
                · exact h_le.choose_spec
                · exact absurd ⟨j₀, hj₀m, hGI_j₀⟩ h_le
              have hcont' : ∀ o st' ds' k_rest,
                  RunsO O w p ω (.loop e body) st₁ ds₁ o st' ds' k_rest →
                  RunsO O w p ω (.loop e body) st₀ ds₀ o st' ds' (acc + iterCost + k_rest) := by
                intro o st' ds' k_rest hr_rest
                have hloop_step : RunsO O w p ω (.loop e body) st_iter ds_iter o st' ds'
                    (e.size + bodyCost + k_rest + 1) :=
                  runsO_loop_iff.mpr
                    (Or.inr (Or.inr ⟨v, st₁, ds₁, bodyCost, k_rest, hval, hv, hbody_run, hr_rest, rfl⟩))
                have h1 := hcont o st' ds' _ hloop_step
                have heq : acc + (e.size + bodyCost + k_rest + 1) = acc + iterCost + k_rest := by
                  dsimp only [iterCost]; omega
                exact heq ▸ h1
              have hst₁_pos : st₀.pos ≤ st₁.pos := by
                have h1 : st_pre.pos ≤ st_u.pos := by dsimp only [st_u]; omega
                exact le_trans hpos0 (le_trans hpos_pre (le_trans h1 hr₁.pos_le))
              dsimp only [enterIter]
              rcases hstep_data m_next st₁ ds₁ hm_next_spec.2 with
                ⟨hg1, he1⟩ | ⟨v', hv', hm_next0, hval', hpre'⟩
              · rw [ite_eq_left he1]
                have hsnap_eq : snap (i + 1) ω =
                    .done .normal st₁ ds₁ (acc + iterCost + (e.size + 1)) m_next := by
                  rw [hsnap_succ, hsn]; dsimp only [nextSnap]
                  rw [ite_eq_right (fun h => (hx h).elim), dite_eq_left_of_eq_true (eq_true hrun_ex),
                    hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2]
                  dsimp only [enterIter]; rw [ite_eq_left he1]
                have hused_i1 : usedSteps done (i + 1) ω = i + 1 := by
                  refine usedSteps_eq_first hdone_mono le_rfl (by dsimp only [done]; rw [hsnap_eq]; rfl) fun l hl => ?_
                  cases hdl : done l ω with
                  | false => rfl
                  | true =>
                    have := done_mono_le hdone_mono (Nat.le_of_lt_succ hl) hdl
                    rw [hdone_i] at this; cases this
                have hX_step : (m_next : ℝ) + X i ω ≤ (m : ℝ) := by
                  dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBinomRbmSnap.stepSucceeded]
                  by_cases hlt : m_next < m
                  · simp only [decide_eq_true hlt, ↓reduceIte]; exact_mod_cast (hlt : m_next + 1 ≤ m)
                  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                    exact_mod_cast hm_next_spec.1
                refine ⟨hcont' .normal st₁ ds₁ (e.size + 1)
                  (runsO_loop_iff.mpr (Or.inl ⟨he1, rfl, rfl, rfl, rfl⟩)), hg1, ?_, ?_⟩
                · rw [hused_i1, Finset.sum_range_succ]; linarith
                · rw [hused_i1]; dsimp only [iterCost, bodyCost, innerCost] at hacc_bound; omega
              · have hne1 : e.evalOut w O.isPriv st₁ ≠ some 0 := by
                  rw [hval']; intro h; injection h with h0; exact hv' h0
                rw [ite_eq_right (fun h => (hne1 h).elim)]
                obtain ⟨st_pre', ds_pre', k_pre', hpr'_ok⟩ := hpre' ω
                have hpeq' := hpickPre_eq m_next st₁ ds₁ ω st_pre' ds_pre' k_pre' hpr'_ok
                rw [hpeq']
                have hpos_pre' : st₁.pos ≤ st_pre'.pos := by
                  have h1 := hpr'_ok.1
                  cases pre_in with
                  | none => rw [h1.1]
                  | some _ => exact h1.1.pos_le
                have hsnap_eq : snap (i + 1) ω = .inRbm m_next st₁ ds₁ st_pre' ds_pre' k_pre'
                    (pickKB m_next st_pre' ds_pre').1 (pickKB m_next st_pre' ds_pre').2 0 (acc + iterCost) := by
                  rw [hsnap_succ, hsn]; dsimp only [nextSnap]
                  rw [ite_eq_right (fun h => (hx h).elim), dite_eq_left_of_eq_true (eq_true hrun_ex),
                    hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2]
                  dsimp only [enterIter]; rw [ite_eq_right (fun h => (hne1 h).elim), hpeq']
                have hX_step : (m_next : ℝ) + X i ω ≤ (m : ℝ) := by
                  dsimp only [X]; rw [hsn, hsnap_eq]; simp only [OBinomRbmSnap.stepSucceeded]
                  by_cases hlt : m_next < m
                  · simp only [decide_eq_true hlt, ↓reduceIte]; exact_mod_cast (hlt : m_next + 1 ≤ m)
                  · simp only [decide_eq_false hlt, Bool.false_eq_true, ↓reduceIte, add_zero]
                    exact_mod_cast hm_next_spec.1
                refine ⟨by omega, le_trans hm_next_spec.1 hmm0, hm_next_spec.2, hne1,
                  hst₁_pos, hpos_pre', hpr'_ok.1, hpickKB m_next st_pre' ds_pre' hpr'_ok.2,
                  fun _ hl => absurd hl (Nat.not_lt_zero _), ?_, ?_, hcont'⟩
                · rw [Finset.sum_range_succ]; linarith
                · simp only [zero_mul, add_zero]; exact hacc_bound
  have hpos_ge : ∀ i ω, st₀.pos ≤ pos i ω := fun i ω => by
    have hinv := hInv i ω
    dsimp only [pos]
    cases hsn : snap i ω with
    | done _ _ _ _ _ => rw [hsn] at hinv; exact hinv.1.pos_le
    | inRbm _ _ _ _ _ _ _ _ _ _ => rw [hsn] at hinv; dsimp only [OBinomRbmSnap.pos]; omega
  have hpickPre_pos : ∀ ω st ds, st.pos ≤ (pickPre ω st ds).1.pos := fun ω st ds => by
    dsimp only [pickPre]
    cases pre_in with
    | none => exact le_rfl
    | some s_pre =>
      dsimp only
      by_cases hpr : ∃ y : State × σ × ℕ, RunsO O w p ω s_pre st ds .normal y.1 y.2.1 y.2.2
      · rw [dite_eq_left_of_eq_true (eq_true hpr)]; exact hpr.choose_spec.pos_le
      · rw [dite_eq_right_of_eq_false (eq_false hpr)]
  have hpos_step : ∀ i ω, pos i ω ≤ pos (i + 1) ω := fun i ω => by
    have hinv := hInv i ω
    dsimp only [pos]
    rw [hsnap_succ]
    cases hsn : snap i ω with
    | done _ _ _ _ _ => exact le_rfl
    | inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
      rw [hsn] at hinv
      dsimp only [nextSnap, OBinomRbmSnap.pos]
      by_cases hx : k ≤ readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
      · rw [ite_eq_left hx]; dsimp only
        have hmul : (j + 1) * w = j * w + w := by ring
        omega
      · rw [ite_eq_right (fun h => (hx h).elim)]
        set u := readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
        set st_u : State :=
          { st_pre with regs := Function.update st_pre.regs r u, pos := st_pre.pos + (j + 1) * w }
        have hx_lt : u < k := Nat.lt_of_not_ge hx
        obtain ⟨Good, hact⟩ := hinv.2.2.2.2.2.2.2.1
        obtain ⟨o₁, st₁, ds₁, kt, hr₁, -, hpost₁⟩ :=
          hact.2.2.2.2.2.2.2.2.2.1 u hx_lt (st_pre.pos + (j + 1) * w) ω
        have hrun_ex : ∃ y : Outcome × State × σ × ℕ,
            RunsO O w p ω t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₁⟩
        have hdet := hrun_ex.choose_spec.det hr₁
        rw [dite_eq_left_of_eq_true (eq_true hrun_ex), hdet.1, hdet.2.1, hdet.2.2.1, hdet.2.2.2]
        have hle_st₁ : st_pre.pos + j * w ≤ st₁.pos := by
          have h1 : st_u.pos ≤ st₁.pos := hr₁.pos_le
          dsimp only [st_u] at h1
          have hmul : (j + 1) * w = j * w + w := by ring
          omega
        cases o₁ with
        | returned _ => exact hle_st₁
        | normal =>
          dsimp only [enterIter]
          by_cases he1 : e.evalOut w O.isPriv st₁ = some 0
          · rw [ite_eq_left he1]; exact hle_st₁
          · rw [ite_eq_right (fun h => (he1 h).elim)]
            simp only [zero_mul, add_zero]
            exact le_trans hle_st₁ (hpickPre_pos ω st₁ ds₁)
  have henter_prefix : ∀ m st ds acc ω ω', GoodI m st ds →
      (∀ l < (enterIter ω m st ds acc).pos w, ω' l = ω l) →
      enterIter ω' m st ds acc = enterIter ω m st ds acc := by
    intro m st ds acc ω ω' hGI heq
    dsimp only [enterIter] at heq ⊢
    by_cases he0 : e.evalOut w O.isPriv st = some 0
    · simp only [ite_eq_left he0]
    · simp only [ite_eq_right (fun h => (he0 h).elim)] at heq ⊢
      simp only [OBinomRbmSnap.pos, zero_mul, add_zero] at heq
      rcases hstep_data m st ds hGI with ⟨_, hez⟩ | ⟨_, _, _, _, hpre⟩
      · exact absurd hez he0
      · obtain ⟨st_pre, ds_pre, k_pre, hpr_ok⟩ := hpre ω
        have hpeq := hpickPre_eq m st ds ω st_pre ds_pre k_pre hpr_ok
        rw [hpeq] at heq ⊢
        have hpr_ok' : PreOk m st ds st_pre ds_pre k_pre ω' := by
          refine ⟨?_, hpr_ok.2⟩
          have h1 := hpr_ok.1
          cases pre_in with
          | none => exact h1
          | some s_pre => exact ⟨h1.1.congr_bits fun l _ hl => heq l hl, h1.2⟩
        rw [hpickPre_eq m st ds ω' st_pre ds_pre k_pre hpr_ok']
  have henter_dep : ∀ m st ds acc ω₁ ω₂, GoodI m st ds → st₀.pos ≤ st.pos →
      (∀ l, st₀.pos ≤ l → ω₁ l = ω₂ l) →
      enterIter ω₁ m st ds acc = enterIter ω₂ m st ds acc := by
    intro m st ds acc ω₁ ω₂ hGI hpos_st heq
    dsimp only [enterIter]
    by_cases he0 : e.evalOut w O.isPriv st = some 0
    · simp only [ite_eq_left he0]
    · simp only [ite_eq_right (fun h => (he0 h).elim)]
      rcases hstep_data m st ds hGI with ⟨_, hez⟩ | ⟨_, _, _, _, hpre⟩
      · exact absurd hez he0
      · obtain ⟨st_pre, ds_pre, k_pre, hpr_ok⟩ := hpre ω₁
        have hpeq := hpickPre_eq m st ds ω₁ st_pre ds_pre k_pre hpr_ok
        have hpr_ok' : PreOk m st ds st_pre ds_pre k_pre ω₂ := by
          refine ⟨?_, hpr_ok.2⟩
          have h1 := hpr_ok.1
          cases pre_in with
          | none => exact h1
          | some s_pre =>
            exact ⟨h1.1.congr_bits_ge fun l hl => (heq l (le_trans hpos_st hl)).symm, h1.2⟩
        rw [hpeq, hpickPre_eq m st ds ω₂ st_pre ds_pre k_pre hpr_ok']
  let τ (i : ℕ) (ω : ℕ → Bool) : Option (ℕ × OBinomRbmSnap σ) := some (pos i ω, snap i ω)
  have hτ_prefix : ∀ i, PrefixDetermined (τ i) := by
    intro i
    induction i with
    | zero =>
      intro ω ω' q x hω heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at hω
      obtain ⟨rfl, rfl⟩ := hω
      have h0 : initSnap ω' = initSnap ω := henter_prefix m₀ st₀ ds₀ 0 ω ω' hGoodI₀ heq
      change some ((initSnap ω').pos w, initSnap ω') = some ((initSnap ω).pos w, initSnap ω)
      rw [h0]
    | succ i ih =>
      intro ω ω' q x hω heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at hω
      obtain ⟨rfl, rfl⟩ := hω
      have hprev_eq : snap i ω' = snap i ω := by
        have h := ih (show τ i ω = some (pos i ω, snap i ω) from rfl)
          fun l hl => heq l (lt_of_lt_of_le hl (hpos_step i ω))
        simp only [τ, Option.some.injEq, Prod.mk.injEq] at h
        exact h.2
      have hnext_eq : snap (i + 1) ω' = snap (i + 1) ω := by
        rw [hsnap_succ, hsnap_succ, hprev_eq]
        cases hsn : snap i ω with
        | done _ _ _ _ _ => rfl
        | inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
          have hinv := hInv i ω
          rw [hsn] at hinv
          obtain ⟨_, _, _, _, _, _, _, ⟨Good, hact⟩, -, -, -, -⟩ := hinv
          have hnext_pos_ge : st_pre.pos + (j + 1) * w ≤ pos (i + 1) ω := by
            dsimp only [pos]; rw [hsnap_succ, hsn]; dsimp only [nextSnap]
            by_cases hx : k ≤ readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
            · rw [ite_eq_left hx]; rfl
            · rw [ite_eq_right (fun h => (hx h).elim)]
              set u := readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
              set st_u : State :=
                { st_pre with regs := Function.update st_pre.regs r u, pos := st_pre.pos + (j + 1) * w }
              obtain ⟨o₁, st₁, ds₁, kt, hr₁, -, -⟩ :=
                hact.2.2.2.2.2.2.2.2.2.1 u (Nat.lt_of_not_ge hx) (st_pre.pos + (j + 1) * w) ω
              have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
                  RunsO O w p ω t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₁⟩
              have hdet₁ := hrun₁.choose_spec.det hr₁
              rw [dite_eq_left_of_eq_true (eq_true hrun₁), hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
              have hle1 : st_pre.pos + (j + 1) * w ≤ st₁.pos := hr₁.pos_le
              cases o₁ with
              | returned _ => exact hle1
              | normal =>
                dsimp only [enterIter]
                by_cases he1 : e.evalOut w O.isPriv st₁ = some 0
                · rw [ite_eq_left he1]; exact hle1
                · rw [ite_eq_right (fun h => (he1 h).elim)]
                  simp only [OBinomRbmSnap.pos, zero_mul, add_zero]
                  exact le_trans hle1 (hpickPre_pos ω st₁ ds₁)
          have hrw_eq : readWord ω' (st_pre.pos + j * w) w = readWord ω (st_pre.pos + j * w) w :=
            readWord_congr fun l hl₁ hl₂ => heq l (by
              have hmul : (j + 1) * w = j * w + w := by ring
              omega)
          dsimp only [nextSnap]; rw [hrw_eq]
          by_cases hx : k ≤ readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
          · simp only [ite_eq_left hx]
          · simp only [ite_eq_right (fun h => (hx h).elim)]
            have hx_lt : readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1) < k := Nat.lt_of_not_ge hx
            set u := readWord ω (st_pre.pos + j * w) w &&& (2 ^ b - 1)
            set st_u : State :=
              { st_pre with regs := Function.update st_pre.regs r u, pos := st_pre.pos + (j + 1) * w }
            obtain ⟨o₁, st₁, ds₁, kt, hr₁, -, hpost₁⟩ :=
              hact.2.2.2.2.2.2.2.2.2.1 u hx_lt (st_pre.pos + (j + 1) * w) ω
            have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₁⟩
            have hdet₁ := hrun₁.choose_spec.det hr₁
            have hpos_st₁_le : st₁.pos ≤ pos (i + 1) ω := by
              dsimp only [pos]; rw [hsnap_succ, hsn]; dsimp only [nextSnap]
              rw [ite_eq_right (fun h => (hx h).elim), dite_eq_left_of_eq_true (eq_true hrun₁),
                hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
              cases o₁ with
              | returned _ => exact le_rfl
              | normal =>
                dsimp only [enterIter]
                by_cases he1 : e.evalOut w O.isPriv st₁ = some 0
                · rw [ite_eq_left he1]; exact le_rfl
                · rw [ite_eq_right (fun h => (he1 h).elim)]
                  simp only [OBinomRbmSnap.pos, zero_mul, add_zero]
                  exact hpickPre_pos ω st₁ ds₁
            have hr₁' : RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt :=
              hr₁.congr_bits fun l _ hl => heq l (lt_of_lt_of_le hl hpos_st₁_le)
            have hrun₁' : ∃ y : Outcome × State × σ × ℕ,
                RunsO O w p ω' t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 :=
              ⟨(o₁, st₁, ds₁, kt), hr₁'⟩
            have hdet₁' := hrun₁'.choose_spec.det hr₁'
            rw [dite_eq_left_of_eq_true (eq_true hrun₁'), dite_eq_left_of_eq_true (eq_true hrun₁),
              hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
              hdet₁'.1, hdet₁'.2.1, hdet₁'.2.2.1, hdet₁'.2.2.2]
            cases o₁ with
            | returned _ => rfl
            | normal =>
              obtain ⟨j₀, hj₀m, hGI_j₀⟩ := hpost₁
              set m_next :=
                if h_lt : ∃ j' < m, GoodI j' st₁ ds₁ then h_lt.choose
                else if h_le : ∃ j' ≤ m, GoodI j' st₁ ds₁ then h_le.choose
                else m
              have hGI_next : GoodI m_next st₁ ds₁ := by
                dsimp only [m_next]
                split_ifs with h_lt h_le
                · exact h_lt.choose_spec.2
                · exact h_le.choose_spec.2
                · exact absurd ⟨j₀, hj₀m, hGI_j₀⟩ h_le
              let acc' := acc + (e.size + optORbmBodyCost pre_in k_pre
                (argsSize [ek, emask] + (15 + (j + 1) * 10) + 1 + kt + 1) + 1)
              have hpos_enter : (enterIter ω m_next st₁ ds₁ acc').pos w = pos (i + 1) ω := by
                dsimp only [pos]; rw [hsnap_succ, hsn]; dsimp only [nextSnap]
                rw [ite_eq_right (fun h => (hx h).elim), dite_eq_left_of_eq_true (eq_true hrun₁),
                  hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2]
              exact henter_prefix m_next st₁ ds₁ acc' ω ω' hGI_next (hpos_enter.symm ▸ heq)
      simp only [τ, pos, hnext_eq]
  have hsnap_dep : ∀ i, DependsOn (snap i) {j | st₀.pos ≤ j} := fun i => by
    induction i with
    | zero => intro ω₁ ω₂ heq; exact henter_dep m₀ st₀ ds₀ 0 ω₁ ω₂ hGoodI₀ le_rfl heq
    | succ i ih =>
      intro ω₁ ω₂ heq
      have hprev := ih heq
      rw [hsnap_succ, hsnap_succ, hprev]
      cases hsn : snap i ω₂ with
      | done _ _ _ _ _ => rfl
      | inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
        have hinv := hInv i ω₂
        rw [hsn] at hinv
        obtain ⟨_, _, _, _, hpos0, hpos_pre, _, ⟨Good, hact⟩, -, -, -, -⟩ := hinv
        have hrw_eq : readWord ω₁ (st_pre.pos + j * w) w = readWord ω₂ (st_pre.pos + j * w) w :=
          readWord_congr fun l hl₁ _ => heq l (show st₀.pos ≤ l by omega)
        dsimp only [nextSnap]; rw [hrw_eq]
        by_cases hx : k ≤ readWord ω₂ (st_pre.pos + j * w) w &&& (2 ^ b - 1)
        · simp only [ite_eq_left hx]
        · simp only [ite_eq_right (fun h => (hx h).elim)]
          have hx_lt := Nat.lt_of_not_ge hx
          set u := readWord ω₂ (st_pre.pos + j * w) w &&& (2 ^ b - 1)
          set st_u : State :=
            { st_pre with regs := Function.update st_pre.regs r u, pos := st_pre.pos + (j + 1) * w }
          obtain ⟨o₁, st₁, ds₁, kt, hr₂, -, hpost₁⟩ :=
            hact.2.2.2.2.2.2.2.2.2.1 u hx_lt (st_pre.pos + (j + 1) * w) ω₂
          have hr₁ : RunsO O w p ω₁ t st_u ds_pre o₁ st₁ ds₁ kt :=
            hr₂.congr_bits_ge fun l hl => heq l (show st₀.pos ≤ l by dsimp only [st_u] at hl; omega)
          have hrun₁ : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω₁ t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₁⟩
          have hrun₂ : ∃ y : Outcome × State × σ × ℕ,
              RunsO O w p ω₂ t st_u ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 := ⟨(o₁, st₁, ds₁, kt), hr₂⟩
          have hdet₁ := hrun₁.choose_spec.det hr₁
          have hdet₂ := hrun₂.choose_spec.det hr₂
          rw [dite_eq_left_of_eq_true (eq_true hrun₁), dite_eq_left_of_eq_true (eq_true hrun₂),
            hdet₁.1, hdet₁.2.1, hdet₁.2.2.1, hdet₁.2.2.2,
            hdet₂.1, hdet₂.2.1, hdet₂.2.2.1, hdet₂.2.2.2]
          cases o₁ with
          | returned _ => rfl
          | normal =>
            obtain ⟨j₀, hj₀m, hGI_j₀⟩ := hpost₁
            set m_next :=
              if h_lt : ∃ j' < m, GoodI j' st₁ ds₁ then h_lt.choose
              else if h_le : ∃ j' ≤ m, GoodI j' st₁ ds₁ then h_le.choose
              else m
            have hGI_next : GoodI m_next st₁ ds₁ := by
              dsimp only [m_next]
              split_ifs with h_lt h_le
              · exact h_lt.choose_spec.2
              · exact h_le.choose_spec.2
              · exact absurd ⟨j₀, hj₀m, hGI_j₀⟩ h_le
            have hst₁_ge : st₀.pos ≤ st₁.pos := by
              have h1 : st_u.pos ≤ st₁.pos := hr₂.pos_le
              dsimp only [st_u] at h1; omega
            exact henter_dep m_next st₁ ds₁ _ ω₁ ω₂ hGI_next hst₁_ge heq
  let τPair (i : ℕ) (ω : ℕ → Bool) : Option (ℕ × (OBinomRbmSnap σ × OBinomRbmSnap σ)) :=
    some (pos (i + 1) ω, (snap i ω, snap (i + 1) ω))
  have hτPair_prefix : ∀ i, PrefixDetermined (τPair i) := by
    intro i ω ω' q xy hω heq
    simp only [τPair, Option.some.injEq, Prod.mk.injEq] at hω
    obtain ⟨rfl, rfl, rfl⟩ := hω
    have h1 := hτ_prefix (i + 1)
      (show τ (i + 1) ω = some (pos (i + 1) ω, snap (i + 1) ω) from rfl) heq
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
        (fun xy _ => if OBinomRbmSnap.stepSucceeded xy.1 xy.2 then (1 : ℝ) else 0)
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
    let E : Set (ℕ → Bool) := {ω | OBinomRbmSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true}
    have hX_ind : X i = E.indicator (fun _ => (1 : ℝ)) := by
      ext ω
      by_cases h : OBinomRbmSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true <;>
        simp [X, E, h]
    have hE_meas : MeasurableSet E := by
      have hX_m0 : Measurable (X i) := (hX_meas i).mono (stoppedAlgebra_le _) le_rfl
      have hE_eq : E = {ω | X i ω = 1} := by
        ext ω
        by_cases h : OBinomRbmSnap.stepSucceeded (snap i ω) (snap (i + 1) ω) = true <;>
          simp [X, E, h]
      rw [hE_eq]; exact measurableSet_eq_fun hX_m0 measurable_const
    rw [hX_ind]
    have hA' : MeasurableSet[stoppedAlgebra (fun ω => (τ i ω).map Prod.fst)] A := hA
    refine le_setIntegral_indicator_of_prefix (τ i) (hτ_prefix i) hA' hE_meas pEff.2.1 pEff.2.2
      (fun ω hnone => by simp [τ] at hnone) ?_
    intro ω q sn hτw
    simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτw
    obtain ⟨rfl, rfl⟩ := hτw
    have hinv := hInv i ω
    cases hsn : snap i ω with
    | done o st' ds' cost m_end =>
      refine ⟨Set.univ, fun _ _ _ => rfl, ?_, fun ω' heq _ => ?_⟩
      · rw [measure_univ, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal pEff.2.2
      · have hτ' := hτ_prefix i (show τ i ω = some (pos i ω, .done o st' ds' cost m_end) by
            simp [τ, hsn]) heq
        simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτ'
        rw [Set.mem_ofPred_eq, hsnap_succ, hτ'.2]; rfl
    | inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc =>
      rw [hsn] at hinv
      obtain ⟨_, _, _, _, _, _, _, ⟨Good, _, hk1, hkb, hck, hb, hw1, hvs, hGood, hcard, _, ht_good⟩,
        -, -, -, -⟩ := hinv
      let qDraw := st_pre.pos + j * w
      have hpos_eq : pos i ω = qDraw := by dsimp only [pos, qDraw]; rw [hsn]; rfl
      let G : Set (ℕ → Bool) := {ω' | (readWord ω' qDraw w &&& (2 ^ b - 1)) ∈ Good}
      refine ⟨G, hpos_eq.symm ▸ dependsOn_readWord_and_mask_mem hb qDraw Good, ?_, fun ω' heq hG => ?_⟩
      · have hGood2b : Good ⊆ Finset.range (2 ^ b) := Finset.Subset.trans hGood (Finset.range_mono hkb)
        rw [coins_readWord_and_mask_mem hb qDraw hGood2b]
        have h2b_pos : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
        have hcm_pos : (0 : ℝ) < (c_mask : ℝ) := by exact_mod_cast (by omega : 0 < c_mask)
        have hle_real : (pEff : ℝ) ≤ (Good.card : ℝ) / (2 ^ b : ℝ) := by
          dsimp only [pEff]
          rw [div_le_div_iff₀ hcm_pos h2b_pos]
          have hckR : (2 ^ b : ℝ) ≤ (c_mask : ℝ) * (k : ℝ) := by exact_mod_cast hck
          nlinarith [pProb.2.1]
        calc ENNReal.ofReal (pEff : ℝ)
            ≤ ENNReal.ofReal ((Good.card : ℝ) / (2 ^ b : ℝ)) := ENNReal.ofReal_le_ofReal hle_real
          _ = (Good.card : ENNReal) / (2 ^ b : ENNReal) := by
              rw [ENNReal.ofReal_div_of_pos h2b_pos, ENNReal.ofReal_natCast,
                ENNReal.ofReal_pow (by norm_num)]
              simp
      · have hτ' := hτ_prefix i (show τ i ω = some (pos i ω,
            .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc) by simp [τ, hsn]) heq
        simp only [τ, Option.some.injEq, Prod.mk.injEq] at hτ'
        have hsn' : snap i ω' = .inRbm m st_iter ds_iter st_pre ds_pre k_pre k b j acc := hτ'.2
        have hu_good : (readWord ω' qDraw w &&& (2 ^ b - 1)) ∈ Good := hG
        have hu_lt : readWord ω' qDraw w &&& (2 ^ b - 1) < k := Finset.mem_range.mp (hGood hu_good)
        have hnot_ge : ¬ k ≤ readWord ω' qDraw w &&& (2 ^ b - 1) := not_le.mpr hu_lt
        obtain ⟨o₁, st₁, ds₁, kt, hr₁, -, hpost₁⟩ :=
          ht_good _ hu_good (st_pre.pos + (j + 1) * w) ω'
        have hrun' : ∃ y : Outcome × State × σ × ℕ,
            RunsO O w p ω' t ({ st_pre with
              regs := Function.update st_pre.regs r (readWord ω' qDraw w &&& (2 ^ b - 1)),
              pos := st_pre.pos + (j + 1) * w } : State) ds_pre y.1 y.2.1 y.2.2.1 y.2.2.2 :=
          ⟨(o₁, st₁, ds₁, kt), hr₁⟩
        have hdet' := hrun'.choose_spec.det hr₁
        rw [Set.mem_ofPred_eq, hsnap_succ, hsn']
        dsimp only [nextSnap]
        rw [ite_eq_right (fun h => (hnot_ge h).elim), dite_eq_left_of_eq_true (eq_true hrun'),
          hdet'.1, hdet'.2.1, hdet'.2.2.1, hdet'.2.2.2]
        cases o₁ with
        | returned u' =>
          have h_lt : ∃ j' < m, GoodEnd j' (.returned u') st₁ ds₁ := hpost₁
          dsimp only; rw [dite_eq_left_of_eq_true (eq_true h_lt)]
          simp [OBinomRbmSnap.stepSucceeded, h_lt.choose_spec.1]
        | normal =>
          have h_lt : ∃ j' < m, GoodI j' st₁ ds₁ := hpost₁
          dsimp only [enterIter]
          rw [dite_eq_left_of_eq_true (eq_true h_lt)]
          split_ifs <;> simp [OBinomRbmSnap.stepSucceeded, h_lt.choose_spec.1]
  refine ⟨{
    pos := pos
    done := done
    X := X
    pos_ge := hpos_ge
    pos_dep := fun i ω₁ ω₂ heq => congrArg (OBinomRbmSnap.pos w) (hsnap_dep i heq)
    pos_prefix := fun i ω ω' q hq heq => by
      simp only [Option.some.injEq] at hq ⊢; subst hq
      have h := hτ_prefix i (show τ i ω = some (pos i ω, snap i ω) from rfl) heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at h
      exact h.1
    pos_mono := hpos_step
    done_mono := hdone_mono
    done_prefix := fun i ω ω' heq => by
      have h := hτ_prefix i (show τ i ω = some (pos i ω, snap i ω) from rfl) heq
      simp only [τ, Option.some.injEq, Prod.mk.injEq] at h
      simp only [done, h.2]
    done_dep := fun i ω₁ ω₂ heq => congrArg OBinomRbmSnap.isDone (hsnap_dep i heq)
    done_meas := hdone_meas
    X_meas := hX_meas
    X_dep := fun i ω₁ ω₂ heq => by simp only [X, hsnap_dep i heq, hsnap_dep (i + 1) heq]
    X_bin := fun i ω => by dsimp only [X]; split_ifs <;> simp
    X_cond := hX_cond
    end_ok := fun ω N hdN => by
      have hinv := hInv N ω
      cases hsn : snap N ω with
      | inRbm _ _ _ _ _ _ _ _ _ _ => dsimp only [done] at hdN; rw [hsn] at hdN; cases hdN
      | done o st' ds' cost m_end =>
        rw [hsn] at hinv
        obtain ⟨hr, ⟨h', hq', hd', hin', hok'⟩, hm_le, hcost_le⟩ := hinv
        have hpos_eq : pos N ω = st'.pos := by dsimp only [pos]; rw [hsn]; rfl
        refine ⟨o, st', ds', cost, h', m_end, d₀ - (e.size + 1), hr, hpos_eq.symm,
          ?_, hd', hin', hok', hm_le, hcost_le⟩
        refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq'
    not_done_bound := fun ω N hdN => by
      have hinv := hInv N ω
      cases hsn : snap N ω with
      | done _ _ _ _ _ => dsimp only [done] at hdN; rw [hsn] at hdN; cases hdN
      | inRbm m _ _ _ _ _ _ _ _ _ =>
        rw [hsn] at hinv
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hinv.1
        have hrem := hinv.2.2.2.2.2.2.2.2.2.1
        linarith
  }⟩

namespace OTriBinom

variable {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}

/-- **Oracle-parametric `OTriBinom` rule for a `randBelowMask` inner loop with deterministic
pre-step `pre_in`**. -/
theorem loop_randBelowMask_pre {e : Expr} {pre_in : Stmt} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    {c_mask C_pre C_t : ℕ} (hc_mask : 1 ≤ c_mask)
    (I : ℕ → Regs → σ → Assn) {Q : ℕ → Outcome → Regs → σ → Assn} {pProb : unitInterval}
    (hOrbm : O.call rbm = none) (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q m .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧
        ∀ st h hf c, c ≤ 0 → (⌜st.regs = ρ⌝ * I m ρ ds) h c → h.Disjoint hf →
          (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ st_pre ds_pre k_pre,
            RunsO O w p ω pre_in st ds .normal st_pre ds_pre k_pre ∧ k_pre ≤ C_pre ∧
            WordsOk w st_pre ∧
            ∃ (k b : ℕ) (Good : Finset ℕ),
              1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
              WordRAM.evalArgsOut w O.isPriv st_pre [ek, emask] = some [k, 2 ^ b - 1] ∧
              Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
              (∀ u < k, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ ds₁ kt h₁, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
                      (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j (.returned u') ρ' ds')
                      o₁ st₁.regs ds₁ * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w) ∧
              (∀ u ∈ Good, ∀ pos' : ℕ, ∀ ω',
                let st_u : State := { st_pre with regs := Function.update st_pre.regs r u, pos := pos' }
                ∃ o₁ st₁ ds₁ kt h₁, RunsO O w p ω' t st_u ds_pre o₁ st₁ ds₁ kt ∧ kt ≤ C_t ∧
                  ((outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
                      (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j (.returned u') ρ' ds')
                      o₁ st₁.regs ds₁ * Assn.gc) h₁ 0) ∧
                  h₁.Disjoint hf ∧ (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w)))
    (m₀ d₀ : ℕ) (hd_exit : e.size + 1 ≤ d₀) :
    OTriBinom O w p (e.size + C_pre + argsSize [ek, emask] + 29 + C_t)
      ⟨(pProb : ℝ) / (c_mask : ℝ),
        div_nonneg pProb.2.1 (Nat.cast_nonneg c_mask),
        (div_le_one (by exact_mod_cast (by omega : 0 < c_mask))).mpr
          (le_trans pProb.2.2 (by exact_mod_cast hc_mask))⟩
      m₀ d₀ (I m₀) (.loop e (.seq pre_in (.seq (.call r rbm [ek, emask]) t)))
      (fun m' d' o ρ ds => ⌜d' = d₀ - (e.size + 1)⌝ * Q m' o ρ ds) := by
  refine otriBinom_optRbmBody (pre_in := some pre_in) hc_mask I hOrbm hrbm
    (fun m ρ ds => ?_) m₀ d₀ hd_exit
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ ds
  refine ⟨v, hev, hz, fun hv => ?_⟩
  obtain ⟨hm0, hrest⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw ω => ?_⟩
  obtain ⟨st_pre, ds_pre, k_pre, hrun, hkpre, hwpre, hdata⟩ :=
    hrest st h hf c hc hpre hd hin hok hw ω
  exact ⟨st_pre, ds_pre, k_pre, ⟨hrun, hkpre⟩, hwpre, hdata⟩

/-- **Oracle-parametric `OTriBinom` rule for a `randBelowMask` inner loop** (no pre-draw step). -/
theorem loop_randBelowMask {e : Expr} {r rbm : ℕ} {ek emask : Expr} {t : Stmt}
    {c_mask C_t : ℕ} (hc_mask : 1 ≤ c_mask)
    (I : ℕ → Regs → σ → Assn) {Q : ℕ → Outcome → Regs → σ → Assn} {pProb : unitInterval}
    (hOrbm : O.call rbm = none) (hrbm : p.procs[rbm]? = some randBelowMask)
    (hI : ∀ m ρ ds, ∃ v, EvalsToO O.isPriv w ρ (I m ρ ds) e v ∧
      (v = 0 → I m ρ ds ≤ Q m .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → m ≠ 0 ∧ ∃ (k b : ℕ) (Good : Finset ℕ),
        1 ≤ k ∧ k ≤ 2 ^ b ∧ 2 ^ b ≤ c_mask * k ∧ b ≤ w ∧ 1 < 2 ^ w ∧
        EvalsArgsO O.isPriv w ρ (I m ρ ds) [ek, emask] [k, 2 ^ b - 1] ∧
        Good ⊆ Finset.range k ∧ (pProb : ℝ) * (k : ℝ) ≤ (Good.card : ℝ) ∧
        (∀ u < k, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C_t, OEndsAt O w p ω t
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * I j ρ' ds')
              (fun u' ρ' ds' => ⨆ j, ⌜j ≤ m⌝ * Q j (.returned u') ρ' ds')) st ds hf kt) ∧
        (∀ u ∈ Good, ∀ st h hf c, c ≤ 0 → (⌜st.regs = Function.update ρ r u⌝ * I m ρ ds) h c →
          h.Disjoint hf → (h.union hf).In st.mem → h.AddrOkO O.isPriv w → WordsOk w st →
          ∀ ω, ∃ kt ≤ C_t, OEndsAt O w p ω t
            (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < m⌝ * I j ρ' ds')
              (fun u' ρ' ds' => ⨆ j, ⌜j < m⌝ * Q j (.returned u') ρ' ds')) st ds hf kt)))
    (m₀ d₀ : ℕ) (hd_exit : e.size + 1 ≤ d₀) :
    OTriBinom O w p (e.size + argsSize [ek, emask] + 28 + C_t)
      ⟨(pProb : ℝ) / (c_mask : ℝ),
        div_nonneg pProb.2.1 (Nat.cast_nonneg c_mask),
        (div_le_one (by exact_mod_cast (by omega : 0 < c_mask))).mpr
          (le_trans pProb.2.2 (by exact_mod_cast hc_mask))⟩
      m₀ d₀ (I m₀) (.loop e (.seq (.call r rbm [ek, emask]) t))
      (fun m' d' o ρ ds => ⌜d' = d₀ - (e.size + 1)⌝ * Q m' o ρ ds) := by
  refine otriBinom_optRbmBody (pre_in := none) (C_pre := 0) hc_mask I hOrbm hrbm
    (fun m ρ ds => ?_) m₀ d₀ hd_exit
  obtain ⟨v, hev, hz, hnz⟩ := hI m ρ ds
  refine ⟨v, hev, hz, fun hv => ?_⟩
  obtain ⟨hm0, k, b, Good, hk1, hkb, hck, hb, hw1, hargs, hGood, hcard, ht_all, ht_good⟩ := hnz hv
  refine ⟨hm0, fun st h hf c hc hpre hd hin hok hw ω => ?_⟩
  obtain ⟨hregs, hIm⟩ := Assn.pure_mul_apply.mp hpre
  have hvs : WordRAM.evalArgsOut w O.isPriv st [ek, emask] = some [k, 2 ^ b - 1] :=
    hargs.eval hregs hIm hok hin.of_union_left
  have hst_u_w : ∀ u < k, ∀ pos' : ℕ,
      WordsOk w { st with regs := Function.update st.regs r u, pos := pos' } := by
    intro u hu pos'
    have hu_lt : u < 2 ^ w :=
      lt_of_lt_of_le (lt_of_lt_of_le hu hkb) (Nat.pow_le_pow_right (by norm_num) hb)
    exact ⟨fun i => by by_cases hi : i = r <;> simp [hi, hu_lt, hw.1], hw.2⟩
  refine ⟨st, ds, 0, ⟨rfl, rfl, rfl⟩, hw, k, b, Good, hk1, hkb, hck, hb, hw1, hvs,
    hGood, hcard, ?_, ?_⟩
  · intro u hu pos' ω'
    obtain ⟨kt, hktC, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ :=
      ht_all u hu { st with regs := Function.update st.regs r u, pos := pos' } h hf c hc
        (Assn.pure_mul_apply.mpr ⟨by simp [hregs], hIm⟩) hd hin hok (hst_u_w u hu pos') ω'
    exact ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hktC, hq₁, hd₁, hin₁, hok₁⟩
  · intro u hu pos' ω'
    have hu_k : u < k := Finset.mem_range.mp (hGood hu)
    obtain ⟨kt, hktC, o₁, st₁, ds₁, h₁, hr₁, hq₁, hd₁, hin₁, hok₁⟩ :=
      ht_good u hu { st with regs := Function.update st.regs r u, pos := pos' } h hf c hc
        (Assn.pure_mul_apply.mpr ⟨by simp [hregs], hIm⟩) hd hin hok (hst_u_w u hu_k pos') ω'
    exact ⟨o₁, st₁, ds₁, kt, h₁, hr₁, hktC, hq₁, hd₁, hin₁, hok₁⟩

end OTriBinom

end Vizing
