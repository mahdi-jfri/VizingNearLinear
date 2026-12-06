module

public import Vizing.MSVAProg.MSVAProg
public import Vizing.Prob.TailSeq
public import Vizing.Prob.OTailSeq
public import Vizing.SmallDelta.Concentration
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Lemma C.4 (Case 2) on WordRAM programs

Implements the Case 2 coloring loop of Lemma C.4 (`small-delta.tex:60-100`, Appendix C) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), on top of `msvaAttemptProg`
(`Vizing/MSVAProg/MSVAProg.lean`), and proves the high-probability `O(m)` running-time tail bound
(both for loopless multigraphs and for simple graphs).

## Faithful proof chain

1. **`colorOneEdgeProg` & `colorOneEdgeProg_meetsTail`**:
   Repeats `msvaAttemptProg` in a `while ok == 0` loop until one attempt succeeds (`ok = 1`).
   Using the prefix stopping-time filtration of attempt boundaries (`stoppedFiltration`),
   `coins_real_inter_le_of_prefix`, and the per-attempt failure bound `≤ 1 / 2`
   (`msvaAttemptProg_proposition_C_5`), we apply:
   - `Vizing.geom_tail_of_attempt_failures` (`Vizing/SmallDelta/Concentration.lean`) to get the
     conditional geometric tail `Pr[k ≤ ℓ | 𝒢 0] ≤ (1 / 2) ^ (k - 1)`, and
   - `Vizing.step_tail_of_geom_tail_setMeasure` (`Vizing/SmallDelta/Concentration.lean`) to get
     the Proposition 10.3 exponential tail `TriTail` with `α = 4 * W_edge` and `β = 1`.
2. **`lemmaC4Case2Prog` & `lemmaC4Case2Prog_tail`**:
   Precomputes `ell := msvaPow2Param Δ` once and `maskU := nextPow2Mask λ` once, then loops
   while `lam := mem[uncolP]` is nonzero, calling `colorOneEdgeProg` and maintaining
   `maskU = 2 ^ Nat.clog 2 lam - 1` in `O(1)` time per edge (`maskU_step_eq`).
   Applies `TriTail.loop_nat_prop_10_3` (`Vizing/Prob/TailSeq.lean`, reducing via prefix
   filtrations and stochastic domination to `Vizing.proposition_10_3_of_condTail`), and combines
   the resulting Proposition 10.3 bound with `Vizing.sum_alpha_le_const_mul` and
   `Vizing.exp_neg_case2_le_inv_pow` (`Vizing/SmallDelta/ExpectSum.lean`) at exponent `c = 17`
   to obtain the exact `1 - n^{-d}` tail bound in `O(m)` time with all scratch returned zeroed.
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.MSVA MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### 1. `colorOneEdgeProg` and its `MeetsTail` specification -/

/-- Repeatedly runs `attemptP` until one attempt succeeds (`ok = 1`), coloring one uncolored edge
and deleting it from `uncolP`, with all scratch returned zeroed. -/
wram_def colorOneEdgeProg (attemptP : ℕ)
    (eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
     stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
     candFP, candPP, state5P, tmp3P, out4P, kappa, delta, ell, randBufP, m, maskU) {
  ok := 0
  while ok == 0 {
    ok := attemptP(eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
            stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
            candFP, candPP, state5P, tmp3P, out4P, kappa, delta, ell, randBufP, m, maskU)
  }
  return 0
}

/-- Specification of `colorOneEdgeProg`: consumes the same precondition as `msvaAttemptSpec`,
always returns `0`, and guarantees that one uncolored edge was colored and deleted from `uncolP`
with all scratch returned zeroed. -/
def colorOneEdgeSpec (w : ℕ) : Spec MSVAAttemptArg where
  pre := (msvaAttemptSpec w).pre
  post := fun a args r => ⌜r = 0⌝ * (msvaAttemptSpec w).post a args 1

/-- Per-attempt step weight inside `colorOneEdgeProg` (one `msvaAttemptProg` call plus loop
control overhead). -/
def colorOneEdgeWeight (Δ κ ℓ fanCap pathCap m lam : ℕ) : ℕ :=
  msvaAttemptCost Δ κ ℓ fanCap pathCap m lam + 60

theorem zeroCredit_msvaAttemptPre (w : ℕ) (a : MSVAAttemptArg) (args : List ℕ) :
    Assn.ZeroCredit ((msvaAttemptSpec w).pre a args) := by
  unfold msvaAttemptSpec
  refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => ?_
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
      (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)))
    (Assn.zeroCredit_list _ _)

theorem zeroCredit_colorOneEdgePost (w : ℕ) (a : MSVAAttemptArg) (args : List ℕ) (r : ℕ) :
    Assn.ZeroCredit ((colorOneEdgeSpec w).post a args r) :=
  Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_msvaAttemptPost w a args 1)

/-- When `msvaAttemptSpec` returns `0` (`φ' = φ`), its postcondition restores its precondition
verbatim (given the original pure preconditions). -/
private theorem msvaAttemptPost_zero_to_pre {w : ℕ} {a : MSVAAttemptArg} {args : List ℕ}
    {h₀ h : Heap} (hpre₀ : (msvaAttemptSpec w).pre a args h₀ 0)
    (hpost : (msvaAttemptSpec w).post a args 0 h 0) :
    (msvaAttemptSpec w).pre a args h 0 := by
  dsimp only [msvaAttemptSpec] at hpre₀ hpost ⊢
  simp only [Assn.iSup_apply] at hpre₀ hpost ⊢
  obtain ⟨eP0, headP0, nextP0, colP0, uncolP0, usedP0, curP0, inFanP0, visVP0, visEP0,
    stkMetaP0, stkFanP0, stkPathP0, candFP0, candPP0, state5P0, tmp3P0, out4P0, randBufP0, h0⟩ := hpre₀
  obtain ⟨h0_m, _, _, _, _, _, _, h0_mp, _⟩ := h0
  obtain ⟨hpure0, _⟩ := Assn.pure_mul_apply.mp h0_mp
  obtain ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, φ', h1⟩ := hpost
  obtain ⟨h1_m, h1_r, c1_m, c1_r, hd1, rfl, hcs1, h1_mp, h1_rb⟩ := h1
  obtain ⟨hp1, h1_cu⟩ := Assn.pure_mul_apply.mp h1_mp
  have hargs1 := hp1.1
  have hφeq : φ' = a.φ := hp1.2.2.2 trivial
  subst hφeq
  have hargs_eq := hpure0.1.symm.trans hargs1
  simp only [List.cons.injEq] at hargs_eq
  rcases hargs_eq with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, _, _,
    rfl, rfl, rfl, rfl, rfl, _, _, _, rfl, _⟩
  refine ⟨eP0, headP0, nextP0, colP0, uncolP0, usedP0, curP0, inFanP0, visVP0, visEP0,
    stkMetaP0, stkFanP0, stkPathP0, candFP0, candPP0, state5P0, tmp3P0, out4P0, randBufP0, ?_⟩
  exact ⟨h1_m, h1_r, c1_m, c1_r, hd1, rfl, hcs1, Assn.pure_mul_apply.mpr ⟨hpure0, h1_cu⟩, h1_rb⟩

private theorem runsO_while_eq_zero_of_step {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {body : Stmt} {st₁ st₂ st₃ : State} {c₁ c₂ : ℕ}
    (hw1 : 1 < 2 ^ w) (hok : st₁.regs 26 = 0)
    (hbody : RunsO (Oracle.priv isPriv) w p ω body st₁ () .normal st₂ () c₁)
    (hrest : RunsO (Oracle.priv isPriv) w p ω (.loop (.bin .eq (.reg 26) (.const 0)) body)
      st₂ () .normal st₃ () c₂) :
    RunsO (Oracle.priv isPriv) w p ω (.loop (.bin .eq (.reg 26) (.const 0)) body)
      st₁ () .normal st₃ () (3 + c₁ + c₂ + 1) := by
  refine runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, st₂, (), c₁, c₂, ?_, by omega, hbody, hrest, rfl⟩))
  simp [Expr.evalOut, BinOp.eval, hok, hw1, show 0 < 2 ^ w by omega]

private theorem runsO_while_eq_zero_exit {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {body : Stmt} {st : State} (hw1 : 1 < 2 ^ w) (hok : st.regs 26 = 1) :
    RunsO (Oracle.priv isPriv) w p ω (.loop (.bin .eq (.reg 26) (.const 0)) body)
      st () .normal st () 4 := by
  refine runsO_loop_iff.mpr (Or.inl ⟨?_, rfl, rfl, rfl, rfl⟩)
  simp [Expr.evalOut, BinOp.eval, hok, show 0 < 2 ^ w by omega]

private theorem colorOneEdgeProg_omeetsTail {w : ℕ} {p : Program} {f attemptP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (colorOneEdgeProg attemptP))
    (hatt_det : OMeets (Oracle.priv isPriv) w p attemptP
      (((msvaAttemptSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit))
    (hatt_prob : OMeetsP (Oracle.priv isPriv) w p attemptP
      (((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit)
      (fun _ _ _ => (1 / 2 : ENNReal))) :
    OMeetsTail (Oracle.priv isPriv) w p f ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1) := by
  classical
  refine OMeetsTail.of_body rfl hp fun a args ⟨⟩ => ?_
  set C_att := msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
    ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
  set W_edge := colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
    ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
  obtain ⟨attBody, hatt_proc, hatt_tri⟩ := hatt_det
  obtain ⟨attBody', hatt_proc', hatt_triP⟩ := hatt_prob
  rw [hatt_proc] at hatt_proc'; cases hatt_proc'
  intro st ⟨⟩ h hf c hc hPre hd hin hok hw δ hδ
  obtain ⟨⟨hregs, _⟩, hpre0⟩ := Assn.pure_mul_apply.mp hPre
  have hc0 : c = 0 := zeroCredit_msvaAttemptPre w a args h c hpre0
  subst hc0
  have hpre_facts : args.length = 26 ∧ 6 < 2 ^ w := by
    have hcopy := hpre0
    dsimp only [Spec.toOSpec, colorOneEdgeSpec, msvaAttemptSpec] at hcopy
    simp only [Assn.iSup_apply] at hcopy
    obtain ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, h1⟩ := hcopy
    obtain ⟨_, _, _, _, _, _, _, h1m, _⟩ := h1
    obtain ⟨hp1, _⟩ := Assn.pure_mul_apply.mp h1m
    exact ⟨by simp [hp1.1], hp1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hargs_len, hw6⟩ := hpre_facts
  have hw1 : 1 < 2 ^ w := by omega
  have hargs_lt : ∀ v ∈ args, v < 2 ^ w := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have hri : st.regs i = args[i]'hi := by rw [hregs]; simp [argRegs, hi]
    exact hri ▸ hw.1 i
  let argExprs : List Expr :=
    [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8, .reg 9,
     .reg 10, .reg 11, .reg 12, .reg 13, .reg 14, .reg 15, .reg 16, .reg 17, .reg 18, .reg 19,
     .reg 20, .reg 21, .reg 22, .reg 23, .reg 24, .reg 25]
  let callStmt : Stmt := .call 26 attemptP argExprs
  let loopStmt : Stmt := .loop (.bin .eq (.reg 26) (.const 0)) callStmt
  have hprog_eq : colorOneEdgeProg attemptP =
      (.assign 26 (.const 0) ;; (loopStmt ;; .ret (.const 0))) := rfl
  let st0 : State := { st with regs := Function.update st.regs 26 0 }
  have hrun0 : ∀ ω, RunsO (Oracle.priv isPriv) w p ω (.assign 26 (.const 0)) st () .normal st0 () 2 :=
    fun ω => runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega], rfl, rfl, rfl, rfl⟩
  have hw0 : WordsOk w st0 := (RunsO.wordsOk (hrun0 (fun _ => false)) hw).1
  have heval_args : ∀ st' : State, st'.regs = st0.regs →
      WordRAM.evalArgsOut w isPriv st' argExprs = some args := by
    intro st' hst'
    have hget : ∀ i (hi : i < 26), st'.regs i = args[i]'(by omega) := fun i hi => by
      rw [hst']; simp [st0, show i ≠ 26 by omega, hregs, argRegs, show i < args.length by omega]
    rcases args_eq : args with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | ⟨v6, _ |
      ⟨v7, _ | ⟨v8, _ | ⟨v9, _ | ⟨v10, _ | ⟨v11, _ | ⟨v12, _ | ⟨v13, _ | ⟨v14, _ | ⟨v15, _ |
      ⟨v16, _ | ⟨v17, _ | ⟨v18, _ | ⟨v19, _ | ⟨v20, _ | ⟨v21, _ | ⟨v22, _ | ⟨v23, _ | ⟨v24, _ |
      ⟨v25, rest⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;> simp [args_eq] at hargs_len
    cases rest with
    | cons _ _ => simp at hargs_len
    | nil =>
      simp only [argExprs, WordRAM.evalArgsOut, Expr.evalOut]
      repeat' (rw [hget _ (by omega)]; simp only [args_eq, List.getElem_cons_zero, List.getElem_cons_succ])
  -- Valid running state predicate (existential over live heap `h_r` and garbage `h_gc`).
  let ValidRun (st_r : State) : Prop :=
    st_r.regs = st0.regs ∧ WordsOk w st_r ∧
    ∃ h_r h_gc : Heap,
      (msvaAttemptSpec w).pre a args h_r 0 ∧
      h_r.Disjoint (h_gc.union hf) ∧ (h_r.union (h_gc.union hf)).In st_r.mem ∧
      h_r.AddrOkO isPriv w ∧ h_gc.Disjoint hf ∧ h_gc.AddrOkO isPriv w
  have hvalid0 : ValidRun st0 := by
    refine ⟨rfl, hw0, h, Heap.empty, hpre0, ?_, ?_, hok, Heap.disjoint_empty_left hf,
      Heap.addrOkO_empty isPriv w⟩
    · have he : Heap.empty.union hf = hf := by funext x; simp [Heap.union, Heap.empty]
      rw [he]; exact hd
    · have he : Heap.empty.union hf = hf := by funext x; simp [Heap.union, Heap.empty]
      rw [he]; exact hin
  -- Deterministic one-attempt transition from any `ValidRun st_r`.
  have hstep_call : ∀ (ω : ℕ → Bool) (st_r : State), ValidRun st_r →
      ∃ (st_next : State) (c_iter : ℕ),
        RunsO (Oracle.priv isPriv) w p ω callStmt st_r () .normal st_next () c_iter ∧
        st_r.pos ≤ st_next.pos ∧
        c_iter ≤ C_att + 27 ∧
        (st_next.regs 26 = 0 ∨ st_next.regs 26 = 1) ∧
        (st_next.regs 26 = 0 → ValidRun st_next) ∧
        (st_next.regs 26 = 1 →
          ∃ h_f, ((colorOneEdgeSpec w).post a args 0 * Assn.gc) h_f 0 ∧
            h_f.Disjoint hf ∧ (h_f.union hf).In st_next.mem ∧ h_f.AddrOkO isPriv w) := by
    intro ω st_r ⟨hreg_r, hw_r, h_r, h_gc, hpre_r, hd_r, hin_r, hok_r, hd_gf, hok_g⟩
    have hpre_c : (⌜(startState args st_r.mem st_r.pos).regs = argRegs args ∧ () = ()⌝ *
        (((msvaAttemptSpec w).withCost fun a _ =>
          msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
            ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit).pre a args ())
        h_r C_att := by
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      dsimp only [Spec.toOSpec, Spec.withCost]
      rw [mul_comm]
      exact Assn.credits_mul_apply.mpr (by simpa [C_att] using hpre_r)
    have hok_att := hatt_tri a args () (startState args st_r.mem st_r.pos) () ω h_r (h_gc.union hf) C_att
      hpre_c hd_r hin_r hok_r (wordsOk_startState hargs_lt hw_r.2)
    obtain ⟨o, st_b, ⟨⟩, k_att, h_out, c_out, hrun_b, hq_out, hd_out, hin_out, hok_out, hk_att⟩ := hok_att
    obtain ⟨h_p, h_g, c_p, c_g, hd_pg, rfl, hcs, hpost_p, hcg⟩ := hq_out
    obtain ⟨_, hpost_p⟩ := Assn.pure_mul_apply.mp hpost_p
    have hcp0 : c_p = 0 := zeroCredit_msvaAttemptPost w a args o.value h_p c_p hpost_p
    subst hcp0
    have hcg0 : (0 : ℤ) ≤ c_g := hcg
    have hval01 : o.value = 0 ∨ o.value = 1 := by
      have hp := hpost_p
      unfold Spec.withCost msvaAttemptSpec at hp; simp only [Assn.iSup_apply] at hp
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp'⟩ := hp
      obtain ⟨_, _, _, _, _, _, _, hp_m, _⟩ := hp'
      exact (Assn.pure_mul_apply.mp hp_m).1.2.1
    let st_next : State := { st_b with regs := Function.update st_r.regs 26 o.value }
    have hrun_call : RunsO (Oracle.priv isPriv) w p ω callStmt st_r () .normal st_next () (26 + k_att + 1) := by
      refine (runsO_call_proc_iff rfl).mpr ⟨args, attBody, o, st_b, k_att, heval_args st_r hreg_r,
        hatt_proc, hrun_b, rfl, rfl, ?_⟩
      show argsSize argExprs + k_att + 1 = 26 + k_att + 1
      rfl
    have hw_next : WordsOk w st_next := (RunsO.wordsOk hrun_call hw_r).1
    have hd_out' := Heap.disjoint_union_left.mp hd_out
    have hok_out' := Heap.addrOkO_union.mp hok_out
    have hd_g_gc := (Heap.disjoint_union_right.mp hd_out'.2).1
    have hd_g_f := (Heap.disjoint_union_right.mp hd_out'.2).2
    have hd_p_gc := (Heap.disjoint_union_right.mp hd_out'.1).1
    have hd_p_f := (Heap.disjoint_union_right.mp hd_out'.1).2
    refine ⟨st_next, 26 + k_att + 1, hrun_call, hrun_b.pos_le, by omega,
      by simpa [st_next] using hval01, ?_, ?_⟩
    · intro h0
      have ho0 : o.value = 0 := by simpa [st_next] using h0
      have hreg_next : st_next.regs = st0.regs := by
        funext i
        by_cases hi : i = 26
        · subst hi; simp [st_next, ho0, st0]
        · simp [st_next, hi, hreg_r]
      refine ⟨hreg_next, hw_next, h_p, h_g.union h_gc,
        msvaAttemptPost_zero_to_pre hpre0 (ho0 ▸ hpost_p),
        Heap.disjoint_union_right.mpr ⟨Heap.disjoint_union_right.mpr ⟨hd_pg, hd_p_gc⟩, hd_p_f⟩,
        ?_, hok_out'.1, Heap.disjoint_union_left.mpr ⟨hd_g_f, hd_gf⟩,
        Heap.addrOkO_union.mpr ⟨hok_out'.2, hok_g⟩⟩
      have heq_u : h_p.union ((h_g.union h_gc).union hf) = (h_p.union h_g).union (h_gc.union hf) := by
        rw [Heap.union_assoc, Heap.union_assoc]
      rw [heq_u]; exact hin_out
    · intro h1
      have ho1 : o.value = 1 := by simpa [st_next] using h1
      refine ⟨h_p.union (h_g.union h_gc),
        ⟨h_p, h_g.union h_gc, 0, 0, Heap.disjoint_union_right.mpr ⟨hd_pg, hd_p_gc⟩, rfl, rfl,
          Assn.pure_mul_apply.mpr ⟨rfl, ho1 ▸ hpost_p⟩, le_rfl⟩,
        Heap.disjoint_union_left.mpr ⟨hd_p_f, Heap.disjoint_union_left.mpr ⟨hd_g_f, hd_gf⟩⟩,
        ?_, Heap.addrOkO_union.mpr ⟨hok_out'.1, Heap.addrOkO_union.mpr ⟨hok_out'.2, hok_g⟩⟩⟩
      have heq_u : (h_p.union (h_g.union h_gc)).union hf = (h_p.union h_g).union (h_gc.union hf) := by
        rw [Heap.union_assoc, Heap.union_assoc, Heap.union_assoc]
      rw [heq_u]; exact hin_out
  -- Define canonical `PrefixDetermined` trace.
  let stepFn : (ℕ → Bool) → ℕ × Option (State × ℕ) → ℕ × Option (State × ℕ) := fun ω prev =>
    match prev.2 with
    | none => prev
    | some (st_r, cost_r) =>
      if hv : ValidRun st_r then
        let hex := hstep_call ω st_r hv
        let st_next := hex.choose
        let c_iter := hex.choose_spec.choose
        if st_next.regs 26 = 0 then
          (st_next.pos, some (st_next, cost_r + (3 + c_iter + 1)))
        else
          (st_next.pos, none)
      else prev
  let traceVal : ℕ → (ℕ → Bool) → ℕ × Option (State × ℕ) := fun r ω =>
    Nat.rec (st0.pos, some (st0, 0)) (fun _ prev => stepFn ω prev) r
  let trace : ℕ → (ℕ → Bool) → Option (ℕ × Option (State × ℕ)) := fun r ω => some (traceVal r ω)
  let pos : ℕ → (ℕ → Bool) → Option ℕ := fun r ω => (trace r ω).map Prod.fst
  have htrace_inv : ∀ r ω,
      match traceVal r ω with
      | (q, some (st_r, cost_r)) =>
          st_r.pos = q ∧ ValidRun st_r ∧ cost_r ≤ r * (C_att + 35) ∧
          (∀ st_end k_rest, RunsO (Oracle.priv isPriv) w p ω loopStmt st_r () .normal st_end () k_rest →
            RunsO (Oracle.priv isPriv) w p ω loopStmt st0 () .normal st_end () (cost_r + k_rest))
      | (q, none) =>
          ∃ st_f h_f cost_f,
            RunsO (Oracle.priv isPriv) w p ω loopStmt st0 () .normal st_f () cost_f ∧
            st_f.pos = q ∧
            ((colorOneEdgeSpec w).post a args 0 * Assn.gc) h_f 0 ∧
            h_f.Disjoint hf ∧ (h_f.union hf).In st_f.mem ∧ h_f.AddrOkO isPriv w ∧
            cost_f ≤ r * (C_att + 35) + 4 := by
    intro r ω
    induction r with
    | zero =>
      exact ⟨rfl, hvalid0, by omega, fun st_end k_rest hr => by simpa using hr⟩
    | succ r ih =>
      have hstep_tr : traceVal (r + 1) ω = stepFn ω (traceVal r ω) := rfl
      rw [hstep_tr]
      cases hprev : traceVal r ω with
      | mk q opt =>
        rw [hprev] at ih
        cases opt with
        | none =>
          dsimp only [stepFn]
          obtain ⟨st_f, h_f, cost_f, hrun_f, hpos_f, hpost_f, hd_f, hin_f, hok_f, hcost_f⟩ := ih
          exact ⟨st_f, h_f, cost_f, hrun_f, hpos_f, hpost_f, hd_f, hin_f, hok_f,
            by rw [Nat.succ_mul]; omega⟩
        | some sc =>
          rcases sc with ⟨st_r, cost_r⟩
          obtain ⟨hpos_r, hv_r, hcost_r, hcont_r⟩ := ih
          dsimp only [stepFn]
          simp only [hv_r, ↓reduceDIte]
          set hex := hstep_call ω st_r hv_r
          set st_next := hex.choose
          set c_iter := hex.choose_spec.choose
          obtain ⟨hrun_c, _, hc_le, h01, h0_val, h1_val⟩ := hex.choose_spec.choose_spec
          have hok_r : st_r.regs 26 = 0 := by rw [hv_r.1]; simp [st0]
          by_cases h0 : st_next.regs 26 = 0
          · have h0' : (hstep_call ω st_r hv_r).choose.regs 26 = 0 := h0
            simp only [h0', ↓reduceIte]
            refine ⟨trivial, h0_val h0, by rw [Nat.succ_mul]; omega, fun st_end k_rest hrest => ?_⟩
            have hstep := runsO_while_eq_zero_of_step hw1 hok_r hrun_c hrest
            have hfull := hcont_r st_end (3 + c_iter + k_rest + 1) hstep
            have heq : cost_r + (3 + c_iter + k_rest + 1) = cost_r + (3 + c_iter + 1) + k_rest := by omega
            rwa [heq] at hfull
          · have h0' : ¬ (hstep_call ω st_r hv_r).choose.regs 26 = 0 := h0
            simp only [h0', ↓reduceIte]
            have h1 : st_next.regs 26 = 1 := h01.resolve_left h0
            obtain ⟨h_f, hpost_f, hd_f, hin_f, hok_f⟩ := h1_val h1
            have hexit := runsO_while_eq_zero_exit (isPriv := isPriv) (p := p) (ω := ω) (body := callStmt) hw1 h1
            have hstep := runsO_while_eq_zero_of_step hw1 hok_r hrun_c hexit
            have hfull := hcont_r st_next (3 + c_iter + 4 + 1) hstep
            refine ⟨st_next, h_f, cost_r + (3 + c_iter + 4 + 1), hfull, rfl, hpost_f,
              hd_f, hin_f, hok_f, by rw [Nat.succ_mul]; omega⟩
  have hpos_mono : ∀ r ω q₂, pos (r + 1) ω = some q₂ → ∃ q₁ ≤ q₂, pos r ω = some q₁ := by
    intro r ω q₂ hq₂
    simp only [pos, trace, Option.map_some, Option.some.injEq] at hq₂ ⊢
    cases hprev : traceVal r ω with
    | mk q₁ opt =>
      refine ⟨q₁, ?_, rfl⟩
      have hinv := htrace_inv r ω
      rw [hprev] at hinv
      have hstep_eq : (stepFn ω (q₁, opt)).1 = q₂ := by
        simpa [traceVal, hprev] using hq₂
      cases opt with
      | none => simpa [stepFn] using hstep_eq.le
      | some sc =>
        rcases sc with ⟨st_r, cost_r⟩
        obtain ⟨hpos_r, hv_r, -, -⟩ := hinv
        simp only [stepFn, hv_r, ↓reduceDIte] at hstep_eq
        have hle := (hstep_call ω st_r hv_r).choose_spec.choose_spec.2.1
        split_ifs at hstep_eq <;> omega
  have htrace_prefix : ∀ r, PrefixDetermined (trace r) := by
    intro r
    induction r with
    | zero =>
      intro ω ω' q x hω _
      simpa [trace, traceVal] using hω
    | succ r ih =>
      intro ω ω' q₂ x₂ hω heq
      simp only [trace, Option.some.injEq] at hω ⊢
      have hprev_inv := htrace_inv r ω
      cases hprev : traceVal r ω with
      | mk q₁ opt =>
        have hq₁₂ : q₁ ≤ q₂ := by
          have hp2 : pos (r + 1) ω = some q₂ := by simp [pos, trace, hω]
          obtain ⟨q₁', hle', hp1'⟩ := hpos_mono r ω q₂ hp2
          simp only [pos, trace, hprev, Option.map_some, Option.some.injEq] at hp1'
          omega
        have hprev' : traceVal r ω' = (q₁, opt) := by
          have := ih (show trace r ω = some (q₁, opt) by simp [trace, hprev])
            fun j hj => heq j (lt_of_lt_of_le hj hq₁₂)
          simpa [trace] using this
        rw [hprev] at hprev_inv
        show stepFn ω' (traceVal r ω') = (q₂, x₂)
        rw [hprev']
        have hstep_ω : stepFn ω (q₁, opt) = (q₂, x₂) := by
          simpa [traceVal, hprev] using hω
        cases opt with
        | none => simpa [stepFn] using hstep_ω
        | some sc =>
          rcases sc with ⟨st_r, cost_r⟩
          obtain ⟨hpos_r, hv_r, -, -⟩ := hprev_inv
          simp only [stepFn, hv_r, ↓reduceDIte] at hstep_ω ⊢
          set hex := hstep_call ω st_r hv_r
          set hex' := hstep_call ω' st_r hv_r
          have hrun_ω := hex.choose_spec.choose_spec.1
          have hrun_ω' := hex'.choose_spec.choose_spec.1
          have hpos_q₂ : hex.choose.pos = q₂ := by
            split_ifs at hstep_ω <;> exact congrArg Prod.fst hstep_ω
          have hrun_transfer : RunsO (Oracle.priv isPriv) w p ω' callStmt st_r () .normal
              hex.choose () hex.choose_spec.choose :=
            hrun_ω.congr_bits fun j _ hj => heq j (hpos_q₂ ▸ hj)
          have hdet := hrun_ω'.det hrun_transfer
          have hst_eq : hex'.choose = hex.choose := hdet.2.1
          have hc_eq : hex'.choose_spec.choose = hex.choose_spec.choose := hdet.2.2.2
          have hpair_eq : (hex'.choose, hex'.choose_spec.choose) =
              (hex.choose, hex.choose_spec.choose) := Prod.ext hst_eq hc_eq
          have hfn_eq := congrArg
            (fun p : State × ℕ =>
              if p.1.regs 26 = 0 then (p.1.pos, some (p.1, cost_r + (3 + p.2 + 1)))
              else (p.1.pos, none))
            hpair_eq
          exact hfn_eq.trans hstep_ω
  let 𝒢 := stoppedFiltration pos hpos_mono
  let F : ℕ → Set (ℕ → Bool) := fun r => {ω | (traceVal (r + 1) ω).2.isSome}
  have hF_meas : ∀ r, MeasurableSet[𝒢 (r + 1)] (F r) := fun r => by
    have hF_base : MeasurableSet (F r) := by
      let g : Option (State × ℕ) → (ℕ → Bool) → Bool := fun x _ => x.isSome
      have hm' := measurable_match_prefixDetermined_fun (trace (r + 1)) (htrace_prefix (r + 1))
        false g fun _ _ _ _ => measurable_const
      have hpre_eq : F r =
          (fun ω => match trace (r + 1) ω with | none => false | some (_, x) => g x ω) ⁻¹' {true} := by
        ext ω; simp [F, trace, g]
      rw [hpre_eq]
      exact hm' (measurableSet_singleton _)
    refine ⟨hF_base, fun ω ω' q hq heq => ?_⟩
    have hq' : trace (r + 1) ω = some (q, (traceVal (r + 1) ω).2) := by
      simp only [pos, trace, Option.map_some, Option.some.injEq] at hq
      simp [trace, ← hq]
    have hω' : traceVal (r + 1) ω' = (q, (traceVal (r + 1) ω).2) :=
      Option.some.inj (htrace_prefix (r + 1) hq' heq)
    have h2 : (traceVal (r + 1) ω').2 = (traceVal (r + 1) ω).2 := by
      simpa using congrArg Prod.snd hω'
    simp [F, h2]
  have hF_fail : ∀ r, ∀ B, MeasurableSet[𝒢 r] B →
      coins.real (B ∩ F r) ≤ coins.real B * (1 / 2 : ℝ) := by
    intro r B hB
    refine coins_real_inter_le_of_prefix (trace r) (htrace_prefix r) hB (by norm_num)
      (by
        have hempty : {ω : ℕ → Bool | trace r ω = none} = ∅ := by ext ω; simp [trace]
        rw [hempty, Set.inter_empty, Set.empty_inter, measure_empty]; exact zero_le) ?_
    intro ω q x hτ
    cases x with
    | none =>
      refine ⟨∅, fun _ _ _ => rfl, by simp, fun ω' heq hω'F => ?_⟩
      have hτ' := htrace_prefix r hτ heq
      simp only [trace, Option.some.injEq] at hτ'
      simp only [F, Set.mem_ofPred_eq] at hω'F
      change (stepFn ω' (traceVal r ω')).2.isSome = true at hω'F
      rw [hτ'] at hω'F
      simp [stepFn] at hω'F
    | some sc =>
      rcases sc with ⟨st_r, cost_r⟩
      have hinv_r := htrace_inv r ω
      simp only [trace, Option.some.injEq] at hτ
      rw [hτ] at hinv_r
      obtain ⟨hpos_r, hv_r, -, -⟩ := hinv_r
      have ⟨hreg_r, hw_r, h_r, h_gc, hpre_r, hd_r, hin_r, hok_r, hd_gf, hok_g⟩ := hv_r
      let Qsucc : Outcome → Regs → Unit → Assn := fun o _ ds' =>
        (((msvaAttemptSuccSpec w).withCost fun a _ =>
          msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
            ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit).post a args () o.value ds'
      let BadAtt : Set (ℕ → Bool) :=
        {ω' | ¬ OEndsOk (Oracle.priv isPriv) w p ω' attBody Qsucc
          (startState args st_r.mem st_r.pos) () (h_gc.union hf) C_att}
      have hBad_dep : DependsOn (· ∈ BadAtt) {j | q ≤ j} := by
        intro ω₁ ω₂ heq
        have hiff : OEndsOk (Oracle.priv isPriv) w p ω₁ attBody Qsucc
              (startState args st_r.mem st_r.pos) () (h_gc.union hf) C_att ↔
            OEndsOk (Oracle.priv isPriv) w p ω₂ attBody Qsucc
              (startState args st_r.mem st_r.pos) () (h_gc.union hf) C_att := by
          constructor
          · rintro ⟨o, st', ds', k, h', c', hr, hq', hd', hin', hok', hk'⟩
            exact ⟨o, st', ds', k, h', c', hr.congr_bits_ge fun j hj => (heq j (hpos_r ▸ hj)).symm,
              hq', hd', hin', hok', hk'⟩
          · rintro ⟨o, st', ds', k, h', c', hr, hq', hd', hin', hok', hk'⟩
            exact ⟨o, st', ds', k, h', c', hr.congr_bits_ge fun j hj => heq j (hpos_r ▸ hj),
              hq', hd', hin', hok', hk'⟩
        exact propext (not_congr hiff)
      have hBad_le : coins BadAtt ≤ ENNReal.ofReal (1 / 2 : ℝ) := by
        have hpre_c : (⌜(startState args st_r.mem st_r.pos).regs = argRegs args ∧ () = ()⌝ *
            (((msvaAttemptSuccSpec w).withCost fun a _ =>
              msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
                ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card).toOSpec Unit).pre a args ())
            h_r C_att := by
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          dsimp only [Spec.toOSpec, Spec.withCost, msvaAttemptSuccSpec]
          rw [mul_comm]
          exact Assn.credits_mul_apply.mpr (by simpa [C_att] using hpre_r)
        have hprob := hatt_triP a args () (startState args st_r.mem st_r.pos) () h_r (h_gc.union hf) C_att
          hpre_c hd_r hin_r hok_r (wordsOk_startState hargs_lt hw_r.2)
        have hhalf : (1 / 2 : ENNReal) = ENNReal.ofReal (1 / 2 : ℝ) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
        rw [← hhalf]
        exact hprob
      refine ⟨BadAtt, hBad_dep, hBad_le, fun ω' heq hω'F => ?_⟩
      have hτ' : traceVal r ω' = (q, some (st_r, cost_r)) := by
        have := htrace_prefix r (show trace r ω = some (q, some (st_r, cost_r)) by simp [trace, hτ]) heq
        simpa [trace] using this
      simp only [F, Set.mem_ofPred_eq] at hω'F
      change (stepFn ω' (traceVal r ω')).2.isSome = true at hω'F
      rw [hτ'] at hω'F
      dsimp only [stepFn] at hω'F
      simp only [hv_r, ↓reduceDIte] at hω'F
      have hreg26_0 : (hstep_call ω' st_r hv_r).choose.regs 26 = 0 := by
        by_contra hne
        simp only [hne, ↓reduceIte, Option.isSome_none, Bool.false_eq_true] at hω'F
      have hrun_call' := (hstep_call ω' st_r hv_r).choose_spec.choose_spec.1
      obtain ⟨vs', body', o', st_b', k', hvs', hproc', hrun_b', _, hst_eq', _⟩ :=
        (runsO_call_proc_iff rfl).mp hrun_call'
      rw [oracle_priv_isPriv, heval_args st_r hreg_r] at hvs'; cases hvs'
      rw [hatt_proc] at hproc'; cases hproc'
      have ho'0 : o'.value = 0 := by
        have := congrArg (fun s : State => s.regs 26) hst_eq'
        simpa [hreg26_0] using this.symm
      intro hok_succ
      obtain ⟨o_s, st_s, ⟨⟩, k_s, h_s, c_s, hrun_s, hq_s, -, -, -, -⟩ := hok_succ
      obtain ⟨h_sp, _, _, _, _, _, _, hpost_s, _⟩ := hq_s
      obtain ⟨_, hpost_s'⟩ := Assn.pure_mul_apply.mp hpost_s
      have ho_s1 : o_s.value = 1 := (Assn.pure_mul_apply.mp hpost_s').1
      have hdet := hrun_s.det hrun_b'
      have : o_s.value = o'.value := congrArg Outcome.value hdet.1
      omega
  let ℓ : (ℕ → Bool) → ℕ := fun ω => if h : ∃ r, ω ∉ F r then Nat.find h + 1 else 0
  have hℓ_sub : ∀ k, 1 ≤ k → {ω | k ≤ ℓ ω} ⊆ ⋂ r ∈ Finset.range (k - 1), F r := by
    intro k hk ω hω
    simp only [Set.mem_ofPred_eq, ℓ] at hω
    split_ifs at hω with hex
    · simp only [Set.mem_iInter, Finset.mem_range]
      intro r hr
      by_contra hnot
      have hle := Nat.find_min' hex hnot
      omega
    · omega
  have hgeom : ∀ k ≥ 1, ∀ A, MeasurableSet[𝒢 0] A →
      coins.real (A ∩ {ω | k ≤ ℓ ω}) ≤ coins.real A * (1 / 2 : ℝ) ^ (k - 1) :=
    fun k hk A hA => geom_tail_of_attempt_failures 𝒢 hF_meas hF_fail hℓ_sub hk hA
  have hW_pos : (0 : ℝ) < (W_edge : ℝ) := by
    have : 0 < W_edge := by unfold W_edge colorOneEdgeWeight; omega
    exact_mod_cast this
  have hstep_tail := step_tail_of_geom_tail_setMeasure hW_pos hgeom hδ MeasurableSet.univ
  rw [Set.univ_inter, show coins.real Set.univ = 1 by simp [measureReal_def], one_mul] at hstep_tail
  have hN_zero : coins (⋂ r : ℕ, F r) = 0 := by
    refine le_antisymm ?_ zero_le
    have hreal0 : coins.real (⋂ r : ℕ, F r) = 0 := by
      refine le_antisymm ?_ ENNReal.toReal_nonneg
      by_contra hpos
      push Not at hpos
      have hpow_le : ∀ k : ℕ, coins.real (⋂ r : ℕ, F r) ≤ (1 / 2 : ℝ) ^ k := fun k => by
        have hsub : (⋂ r : ℕ, F r) ⊆ Set.univ ∩ ⋂ r ∈ Finset.range k, F r := fun ω hω =>
          ⟨trivial, Set.mem_iInter₂.mpr fun r _ => Set.mem_iInter.mp hω r⟩
        have hpref : ∀ m : ℕ,
            coins.real (Set.univ ∩ ⋂ r ∈ Finset.range m, F r) ≤ (1 / 2 : ℝ) ^ m := by
          intro m
          induction m with
          | zero => simp [measureReal_def]
          | succ m ihm =>
            have hBm : MeasurableSet[𝒢 m] (Set.univ ∩ ⋂ r ∈ Finset.range m, F r) := by
              refine MeasurableSet.inter MeasurableSet.univ ?_
              refine Finset.measurableSet_biInter (Finset.range m) fun i hi =>
                𝒢.mono (Finset.mem_range.mp hi) (F i) (hF_meas i)
            have hset : Set.univ ∩ (⋂ r ∈ Finset.range (m + 1), F r) =
                (Set.univ ∩ ⋂ r ∈ Finset.range m, F r) ∩ F m := by
              ext ω; simp only [Set.mem_inter_iff, Set.mem_univ, true_and, Set.mem_iInter,
                Finset.mem_range, Nat.lt_succ_iff]
              constructor
              · intro h; exact ⟨fun i hi => h i (le_of_lt hi), h m le_rfl⟩
              · rintro ⟨h, hm⟩ i hi; rcases lt_or_eq_of_le hi with hlt | rfl; exact h i hlt; exact hm
            rw [hset, pow_succ]
            exact le_trans (hF_fail m _ hBm) (mul_le_mul_of_nonneg_right ihm (by norm_num))
        exact le_trans (measureReal_mono hsub) (hpref k)
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos (by norm_num : (1 / 2 : ℝ) < 1)
      linarith [hpow_le k]
    have hfin : coins (⋂ r : ℕ, F r) ≠ ⊤ := measure_ne_top coins _
    rw [← ENNReal.ofReal_toReal hfin, ← measureReal_def, hreal0, ENNReal.ofReal_zero]
  have hcost_le : ∀ ω, ω ∉ ⋂ r : ℕ, F r →
      costOfO (Oracle.priv isPriv) w p (colorOneEdgeProg attemptP)
        (fun o _ ds' => ⌜ds' = ()⌝ * (colorOneEdgeSpec w).post a args o.value)
        st () hf ω ≤ ((ℓ ω * W_edge : ℕ) : ENNReal) := by
    intro ω hnotN
    have hex : ∃ r, ω ∉ F r := by
      by_contra hall; push Not at hall; exact hnotN (Set.mem_iInter.mpr hall)
    set r₀ := Nat.find hex
    have hnotF : ω ∉ F r₀ := Nat.find_spec hex
    have hnone : (traceVal (r₀ + 1) ω).2 = none := by
      cases h2 : (traceVal (r₀ + 1) ω).2 with
      | none => rfl
      | some _ => exfalso; exact hnotF (by simp [F, h2])
    have hinv := htrace_inv (r₀ + 1) ω
    cases htr : traceVal (r₀ + 1) ω with
    | mk q opt =>
      rw [htr] at hnone hinv; dsimp only at hnone; subst hnone
      obtain ⟨st_f, h_f, cost_f, hrun_loop, -, hpost_f, hd_f, hin_f, hok_f, hcost_f⟩ := hinv
      have hrun_ret : RunsO (Oracle.priv isPriv) w p ω (.ret (.const 0)) st_f () (.returned 0) st_f () 2 :=
        runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega], rfl, rfl, rfl, rfl⟩
      have hrun_lr : RunsO (Oracle.priv isPriv) w p ω (loopStmt ;; .ret (.const 0)) st0 () (.returned 0) st_f ()
          (cost_f + 2 + 1) :=
        runsO_seq_iff.mpr (Or.inr ⟨st_f, (), cost_f, 2, hrun_loop, hrun_ret, rfl⟩)
      have hrun_all : RunsO (Oracle.priv isPriv) w p ω (colorOneEdgeProg attemptP) st () (.returned 0) st_f ()
          (2 + (cost_f + 2 + 1) + 1) :=
        runsO_seq_iff.mpr (Or.inr ⟨st0, (), 2, cost_f + 2 + 1, hrun0 ω, hrun_lr, rfl⟩)
      have hpost_f' : ((⌜(() : Unit) = ()⌝ * (colorOneEdgeSpec w).post a args 0) * Assn.gc) h_f 0 := by
        rw [mul_assoc]; exact Assn.pure_mul_apply.mpr ⟨rfl, hpost_f⟩
      have hend : OEndsAt (Oracle.priv isPriv) w p ω (colorOneEdgeProg attemptP)
          (fun o _ ds' => ⌜ds' = ()⌝ * (colorOneEdgeSpec w).post a args o.value)
          st () hf (2 + (cost_f + 2 + 1) + 1) :=
        ⟨.returned 0, st_f, (), h_f, hrun_all, hpost_f', hd_f, hin_f, hok_f⟩
      rw [costOfO_eq_nat_iff.mpr hend]
      have hℓ_eq : ℓ ω = r₀ + 1 := by simp [ℓ, hex, r₀]
      have hbound : 2 + (cost_f + 2 + 1) + 1 ≤ (r₀ + 1) * W_edge := by
        have hW_def : W_edge = C_att + 60 := rfl
        rw [hW_def, Nat.mul_add]
        rw [Nat.mul_add] at hcost_f
        omega
      rw [hℓ_eq]; exact_mod_cast hbound
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (4 * (W_edge : ℝ))) ≤
        costOfO (Oracle.priv isPriv) w p (colorOneEdgeProg attemptP)
          (fun o _ ds' => ⌜ds' = ()⌝ * (colorOneEdgeSpec w).post a args o.value)
          st () hf ω} ⊆
      (⋂ r : ℕ, F r) ∪ {ω | (1 + δ) * (4 * (W_edge : ℝ)) ≤ (ℓ ω : ℝ) * (W_edge : ℝ)} := by
    intro ω hω
    by_cases hN : ω ∈ ⋂ r : ℕ, F r
    · exact Or.inl hN
    · right
      have hle := le_trans (show ENNReal.ofReal ((1 + δ) * (4 * (W_edge : ℝ))) ≤ _ from hω)
        (hcost_le ω hN)
      rw [← ENNReal.ofReal_natCast, Nat.cast_mul] at hle
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle
  calc coins {ω | ENNReal.ofReal ((1 + δ) * (4 * (W_edge : ℝ))) ≤
        costOfO (Oracle.priv isPriv) w p (colorOneEdgeProg attemptP)
          (fun o _ ds' => ⌜ds' = ()⌝ * (colorOneEdgeSpec w).post a args o.value)
          st () hf ω}
      ≤ coins ((⋂ r : ℕ, F r) ∪ {ω | (1 + δ) * (4 * (W_edge : ℝ)) ≤ (ℓ ω : ℝ) * (W_edge : ℝ)}) :=
        measure_mono hsub
    _ ≤ coins (⋂ r : ℕ, F r) + coins {ω | (1 + δ) * (4 * (W_edge : ℝ)) ≤ (ℓ ω : ℝ) * (W_edge : ℝ)} :=
        measure_union_le _ _
    _ = coins {ω | (1 + δ) * (4 * (W_edge : ℝ)) ≤ (ℓ ω : ℝ) * (W_edge : ℝ)} := by
        rw [hN_zero, zero_add]
    _ ≤ ENNReal.ofReal (Real.exp (-δ * 1)) := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top coins _), mul_one]
        exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hstep_tail)

/-- **Private-region-parametric `OMeetsTail` for `colorOneEdgeProg`**:
for every private memory region `isPriv`, `colorOneEdgeProg` satisfies `OMeetsTail (Oracle.priv isPriv)`
with `α = 4 * (C_att + 60)` and `β = 1`, liftable to any dictionary oracle via `OMeetsTail.of_priv`. -/
theorem colorOneEdgeProg_omeetsTailPriv {w : ℕ} {p : Program} {f attemptP : ℕ}
    (hp : p.procs[f]? = some (colorOneEdgeProg attemptP))
    (hatt_det : MeetsPriv w p attemptP ((msvaAttemptSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card))
    (hatt_prob : MeetsPPriv w p attemptP ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal))) :
    ∀ isPriv, OMeetsTail (Oracle.priv isPriv) w p f ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1) :=
  fun isPriv => colorOneEdgeProg_omeetsTail isPriv hp (hatt_det isPriv) (hatt_prob isPriv)

/-- **`MeetsTail` for `colorOneEdgeProg` (via the geometric-attempt chain)**:
given `msvaAttemptProg_meets` (deterministic worst-case `C_att`) and
`msvaAttemptProg_proposition_C_5` (`≤ 1 / 2` failure probability per attempt), `colorOneEdgeProg`
satisfies `MeetsTail` with `α = 4 * (C_att + 60)` and `β = 1`. -/
theorem colorOneEdgeProg_meetsTail {w : ℕ} {p : Program} {f attemptP : ℕ}
    (hp : p.procs[f]? = some (colorOneEdgeProg attemptP))
    (hatt_det : Meets w p attemptP ((msvaAttemptSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card))
    (hatt_prob : MeetsP w p attemptP ((msvaAttemptSuccSpec w).withCost fun a _ =>
      msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal))) :
    MeetsTail w p f (colorOneEdgeSpec w)
      (fun a _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ => 1) := by
  have hO := colorOneEdgeProg_omeetsTail (fun _ => false) hp
    (meets_iff_omeets_none.mp hatt_det) (meetsP_iff_omeetsP_none.mp hatt_prob)
  obtain ⟨body, hproc, ht⟩ := hO
  refine ⟨body, hproc, fun a args st h hf c hc hPre hd hin hok hw δ hδ => ?_⟩
  obtain ⟨hregs, hpre0⟩ := Assn.pure_mul_apply.mp hPre
  have h1 := ht a args () st () h hf c hc (Assn.pure_mul_apply.mpr ⟨⟨hregs, rfl⟩, hpre0⟩)
    hd hin (fun x v hx => ⟨hok x v hx, rfl⟩) hw δ hδ
  have hq : (fun (o : Outcome) (_ : ℕ → ℕ) (ds' : Unit) =>
      ((colorOneEdgeSpec w).toOSpec Unit).post a args () o.value ds') =
      (fun (o : Outcome) (_ : ℕ → ℕ) (_ : Unit) =>
        (colorOneEdgeSpec w).post a args o.value) := by
    funext o ρ ⟨⟩; simp [Spec.toOSpec]
  simpa only [oracle_priv_false, hq, costOfO_none] using h1

/-! ### 2. `O(1)` mask update and log-weight bridge for Lemma C.4 (Case 2) -/

/-- Maintaining `maskU = 2 ^ Nat.clog 2 lam - 1` in `O(1)` time as `lam` decrements by 1. -/
theorem maskU_step_eq {lamOld : ℕ} (h2 : 2 ≤ lamOld) :
    let lam := lamOld - 1
    let maskU := 2 ^ Nat.clog 2 lamOld - 1
    let b := maskU + 1
    (if lam + lam ≤ b then b / 2 - 1 else maskU) = 2 ^ Nat.clog 2 lam - 1 := by
  dsimp only
  set k := Nat.clog 2 lamOld
  have hk1 : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hle := le_two_pow_clog lamOld
    rw [show Nat.clog 2 lamOld = 0 from hk0, pow_zero] at hle
    omega
  have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hpow_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have hb_eq : 2 ^ k - 1 + 1 = 2 ^ k := by omega
  have hle_old : lamOld ≤ 2 ^ k := le_two_pow_clog lamOld
  have hlt_old : 2 ^ k < 2 * lamOld := two_pow_clog_lt_two_mul (by omega)
  rw [hb_eq]
  split_ifs with hcond
  · have hlam_eq : lamOld - 1 = 2 ^ (k - 1) := by omega
    have hclog : Nat.clog 2 (lamOld - 1) = k - 1 := by
      rw [hlam_eq, Nat.clog_pow _ _ (by omega)]
    rw [hclog, hpow_eq, Nat.mul_div_cancel_left _ (by omega)]
  · have hgt : 2 ^ (k - 1) < lamOld - 1 := by omega
    have hclog_le : Nat.clog 2 (lamOld - 1) ≤ k :=
      Nat.clog_le_iff_le_pow (by omega) |>.mpr (by omega)
    have hclog_ge : k ≤ Nat.clog 2 (lamOld - 1) := by
      by_contra hlt
      have h1 : Nat.clog 2 (lamOld - 1) ≤ k - 1 := by omega
      have h2 := le_two_pow_clog (lamOld - 1)
      have h3 : 2 ^ Nat.clog 2 (lamOld - 1) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by omega) h1
      omega
    rw [show Nat.clog 2 (lamOld - 1) = k by omega]

private theorem nat_size_eq_log_add_one {q : ℕ} (hq : 0 < q) :
    Nat.size q = Nat.log 2 q + 1 :=
  Nat.le_antisymm
    (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) q))
    (Nat.lt_size.mpr (Nat.pow_log_le_self 2 hq.ne'))

/-- Bridge from `Nat.size ((2 * m) / k) + 2` to `12 * Δ * Real.log (n / k)` under `2 * m ≤ n * Δ`
and `2 * k ≤ n`. -/
theorem nat_size_div_add_two_le_real_log {n m Δ k : ℕ}
    (hΔ : 1 ≤ Δ) (hk : 1 ≤ k) (h2k : 2 * k ≤ n) (hhand : 2 * m ≤ n * Δ) :
    ((Nat.size ((2 * m) / k) + 2 : ℕ) : ℝ) ≤
      12 * (Δ : ℝ) * Real.log ((n : ℝ) / (k : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) / (k : ℝ) := div_pos hn_pos hk_pos
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := Nat.one_le_cast.mpr hΔ
  have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_ge : Real.log 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) := by
    refine Real.log_le_log (by norm_num) ?_
    rw [le_div_iff₀ hk_pos]
    exact_mod_cast h2k
  have hlog_half : (1 : ℝ) / 2 ≤ Real.log ((n : ℝ) / (k : ℝ)) := le_trans hlog2_ge hlog_ge
  set q := (2 * m) / k
  rcases Nat.eq_zero_or_pos q with hq0 | hq_pos
  · have hsz : Nat.size q = 0 := by rw [hq0]; rfl
    rw [hsz, zero_add, Nat.cast_ofNat]
    nlinarith
  · have hsz : Nat.size q = Nat.log 2 q + 1 := nat_size_eq_log_add_one hq_pos
    have hlog_q : Real.log 2 * (Nat.log 2 q : ℝ) ≤ Real.log (q : ℝ) :=
      log_two_mul_nat_log_le_real_log hq_pos
    have hq_le : (q : ℝ) ≤ (Δ : ℝ) * ((n : ℝ) / (k : ℝ)) := by
      have h1 : (q : ℝ) ≤ (2 * m : ℝ) / (k : ℝ) := by
        rw [le_div_iff₀ hk_pos]
        exact_mod_cast Nat.div_mul_le_self (2 * m) k
      have h2 : (2 * m : ℝ) / (k : ℝ) ≤ (Δ : ℝ) * ((n : ℝ) / (k : ℝ)) := by
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ hk_pos.le
        have : (2 * m : ℝ) ≤ (n : ℝ) * (Δ : ℝ) := by exact_mod_cast hhand
        linarith
      exact le_trans h1 h2
    have hlog_le : Real.log (q : ℝ) ≤ (Δ : ℝ) + Real.log ((n : ℝ) / (k : ℝ)) := by
      have h1 : Real.log (q : ℝ) ≤ Real.log ((Δ : ℝ) * ((n : ℝ) / (k : ℝ))) :=
        Real.log_le_log (Nat.cast_pos.mpr hq_pos) hq_le
      rw [Real.log_mul (by positivity) hnk_pos.ne'] at h1
      have hlogΔ : Real.log (Δ : ℝ) ≤ (Δ : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (Δ : ℝ)); linarith
      linarith
    have hnatlog_le : (Nat.log 2 q : ℝ) ≤ 2 * ((Δ : ℝ) + Real.log ((n : ℝ) / (k : ℝ))) := by
      nlinarith
    rw [hsz, Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith

/-! ### 3. `lemmaC4Case2Prog` and its `O(m)` high-probability tail bound -/

/-- **Lemma C.4 (Case 2) WordRAM program**: computes `ell := pow2ParamP(delta)`, reads
`lam := mem[uncolP]`, initializes `maskU := nextPow2MaskP(lam)` once in `O(log m)` time, and
loops while `lam ≠ 0`, calling `colorOneEdgeP` and updating `maskU` in `O(1)` time per edge.
Colors every remaining uncolored edge and returns all scratch zeroed. -/
wram_def lemmaC4Case2Prog (pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ)
    (eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
     stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
     candFP, candPP, state5P, tmp3P, out4P, kappa, delta, randBufP, m) {
  ell := pow2ParamP(delta)
  lam := mem[uncolP]
  if lam {
    maskU := nextPow2MaskP(lam)
    while lam {
      z := colorOneEdgeP(eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
              stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
              candFP, candPP, state5P, tmp3P, out4P, kappa, delta, ell, randBufP, m, maskU)
      lam := mem[uncolP]
      if lam {
        lam2 := lam + lam
        b := maskU + 1
        if lam2 < b + 1 {
          b2 := b / 2
          maskU := b2 - 1
        }
      }
    }
  }
  return 0
}

/-- Specification of `lemmaC4Case2Prog`: starts with any partial `κ`-coloring `φ` of a loopless
multigraph `(n, es)` with `uncolP` holding the uncolored edges, and ends with a complete
`κ`-edge coloring `φ'` (`G.uncolored φ' = ∅`), empty `uncolP`, and all scratch returned zeroed. -/
def lemmaC4Case2Spec (w : ℕ) : Spec MSVAAttemptArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ),
      (⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, randBufP, a.es.length] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        a.κ ≤ 2 * a.Δ ∧
        1 ≤ a.Δ ∧
        a.fanCap = a.Δ ∧ a.pathCap = 2 * msvaPow2Param a.Δ ∧
        msvaIterCutoff a.es.length 1 ≤ a.maxCap ∧
        2 * a.es.length < 2 ^ w ∧
        a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ a.pathCap < 2 ^ w ∧
        a.maxCap < 2 ^ w ∧ 2 * msvaParam a.Δ < 2 ^ w ∧ 35840 < 2 ^ w ∧
        2 * msvaPow2Param a.Δ ≤ 2 ^ w ∧ 6 < 2 ^ w ∧
        msvaPow2Log a.Δ ≤ w ∧
        randBufP + a.maxCap ≤ 2 ^ w⌝ *
      (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap a.φ
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP a.es.length ((G.uncolored a.φ).image Fin.val))) *
      Assn.list randBufP (List.replicate a.maxCap 0)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ)
      (φ' : Fin a.es.length → Option ℕ),
      (⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, randBufP, a.es.length] ∧
        r = 0 ∧
        G.IsPartialColoring a.κ φ' ∧
        G.uncolored φ' = ∅⌝ *
      (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap φ'
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP a.es.length ∅)) *
      Assn.list randBufP (List.replicate a.maxCap 0)

/-- Exponent `c = 17` for Lemma C.4 (Case 2) on WordRAM programs (absorbing `Δ^16` per attempt
plus one factor of `Δ` from `2 m / λ ≤ Δ · (n / λ)`). -/
def lemmaC4Exp : ℕ := 17

/-- Per-unit constant in the Proposition 10.3 `α_k` weight for `lemmaC4Case2Prog`. -/
def lemmaC4UnitConst : ℕ := 12 * (msvaAttemptPolyConst + 200)

/-- Explicit `O(m)` running-time constant `K(d, C_lam)` for Lemma C.4 (Case 2) on WordRAM
programs: holds for every `d : ℕ` and `C_lam ≥ 1`, with failure probability at most `n ^ (-d)`. -/
noncomputable def lemmaC4TimeConst (d : ℕ) (C_lam : ℝ) : ℝ :=
  (3 * appcExpectConst lemmaC4Exp C_lam + 32 * (d : ℝ)) * (lemmaC4UnitConst : ℝ) + 4000

/-- Helper: `msvaIterCutoff m k ≤ msvaIterCutoff m 1` for all `1 ≤ k`. -/
theorem msvaIterCutoff_le_one (m k : ℕ) (hk : 1 ≤ k) :
    msvaIterCutoff m k ≤ msvaIterCutoff m 1 := by
  unfold msvaIterCutoff msvaIterBound
  have hq : (2 * m) / k ≤ (2 * m) / 1 := Nat.div_le_div_left hk (by omega)
  have hsz : Nat.size ((2 * m) / k) ≤ Nat.size ((2 * m) / 1) := by
    rcases Nat.eq_zero_or_pos ((2 * m) / k) with h0 | hp
    · rw [h0]; exact Nat.zero_le _
    · have hp1 : 0 < (2 * m) / 1 := lt_of_lt_of_le hp hq
      rw [nat_size_eq_log_add_one hp, nat_size_eq_log_add_one hp1]
      exact Nat.add_le_add_right (Nat.log_mono_right hq) 1
  omega

/-- Deterministic `O(1)` post-attempt step inside `lemmaC4Case2Prog`'s `while` loop under
`Oracle.priv isPriv`: reads `lam := mem[uncolP]` and updates `maskU` if `lam ≠ 0`. -/
private theorem otri_maskU_update {w : ℕ} {p : Program}
    (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {uncolP : ℕ}
    {φ' : Fin a.es.length → Option ℕ} {kOld : ℕ} {ρ0 : Regs}
    (hkOld : 1 ≤ kOld)
    (hcard : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φ').card = kOld - 1)
    (h2m : 2 * a.es.length < 2 ^ w) (hkOld_le : kOld ≤ a.es.length) (hw6 : 6 < 2 ^ w)
    (hρ_uncol : ρ0 4 = uncolP) (hρ_mask : ρ0 26 = 2 ^ Nat.clog 2 kOld - 1) :
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let sTail : Stmt :=
      .assign 25 (.load (.reg 4)) ;;
      .cond (.reg 25)
        (.assign 28 (.bin .add (.reg 25) (.reg 25)) ;;
         .assign 29 (.bin .add (.reg 26) (.const 1)) ;;
         .cond (.bin .lt (.reg 28) (.bin .add (.reg 29) (.const 1)))
           (.assign 30 (.bin .div (.reg 29) (.const 2)) ;;
            .assign 26 (.bin .sub (.reg 30) (.const 1)))
           .nop)
        .nop
    OTri (Oracle.priv isPriv) w p
      (fun ρ _ => $ (60 : ℤ) * (⌜ρ = ρ0⌝ *
        idxSet uncolP a.es.length ((G.uncolored φ').image Fin.val)))
      sTail
      (fun o ρ _ => ⌜o = .normal ∧ ρ 25 = kOld - 1 ∧
        (1 ≤ kOld - 1 → ρ 26 = 2 ^ Nat.clog 2 (kOld - 1) - 1) ∧
        (∀ r, r < 25 → ρ r = ρ0 r)⌝ *
        idxSet uncolP a.es.length ((G.uncolored φ').image Fin.val)) := by
  intro G sTail st ⟨⟩ ω h hf c hpre hd hin hok hw
  obtain ⟨rfl, hun⟩ := Assn.pure_mul_apply.mp (Assn.credits_mul_apply.mp hpre)
  have hc0 : c - 60 = 0 := zeroCredit_idxSet _ _ _ h (c - 60) hun
  -- Read `st.mem uncolP = kOld - 1` and `isPriv uncolP = false` from `hun` and `hok`.
  have huncol_u : st.mem uncolP = kOld - 1 ∧ isPriv uncolP = false := by
    have hun' := hun
    rw [idxSet_eq, Assn.iSup_apply] at hun'
    obtain ⟨l, hl⟩ := hun'
    obtain ⟨hl_fin, hl_list⟩ := Assn.pure_mul_apply.mp hl
    rw [idxSetList_eq, Assn.iSup_apply] at hl_list
    obtain ⟨elems, hl1⟩ := hl_list
    rw [Assn.iSup_apply] at hl1
    obtain ⟨posArr, hl2⟩ := hl1
    rw [mul_assoc, mul_assoc, mul_assoc] at hl2
    obtain ⟨hI, hrest⟩ := Assn.pure_mul_apply.mp hl2
    obtain ⟨h_u0, _, _, _, hd_u0, rfl, _, hu0, _⟩ := hrest
    obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hu0
    have hin0 : (Heap.single uncolP l.length).In st.mem :=
      (Heap.in_union hd_u0).mp ((Heap.in_union hd).mp hin).1 |>.1
    have hv := hin0 uncolP l.length (by simp [Heap.single])
    have hnp := ((Heap.addrOkO_union.mp hok).1 uncolP l.length (by simp [Heap.single])).2
    have hlen : l.length = kOld - 1 := by
      have h1 := Finset.card_image_of_injective (G.uncolored φ') Fin.val_injective
      rw [← hl_fin, List.toFinset_card_of_nodup hI.nodup] at h1
      rw [h1, hcard]
    exact ⟨by rw [← hlen]; exact hv, hnp⟩
  have hmem_u : st.mem uncolP = kOld - 1 := huncol_u.1
  have hnp_u : isPriv uncolP = false := huncol_u.2
  let sInner : Stmt :=
    .assign 30 (.bin .div (.reg 29) (.const 2)) ;;
    .assign 26 (.bin .sub (.reg 30) (.const 1))
  let sIf2 : Stmt := .cond (.bin .lt (.reg 28) (.bin .add (.reg 29) (.const 1))) sInner .nop
  let sIfBody : Stmt :=
    .assign 28 (.bin .add (.reg 25) (.reg 25)) ;;
    .assign 29 (.bin .add (.reg 26) (.const 1)) ;;
    sIf2
  let st1 : State := { st with regs := Function.update st.regs 25 (kOld - 1) }
  have hrun1 : RunsO (Oracle.priv isPriv) w p ω (.assign 25 (.load (.reg 4))) st () .normal st1 () 3 :=
    runsO_assign_iff.mpr ⟨kOld - 1, by simp [Expr.evalOut, hρ_uncol, hnp_u, hmem_u], rfl, rfl, rfl, rfl⟩
  by_cases hk1 : kOld - 1 = 0
  · have hrun_c : RunsO (Oracle.priv isPriv) w p ω (.cond (.reg 25) sIfBody .nop) st1 () .normal st1 () 3 :=
      runsO_cond_iff.mpr ⟨0, 1, by simp [Expr.evalOut, st1, hk1],
        by simp; exact runsO_nop_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    have hrun_all : RunsO (Oracle.priv isPriv) w p ω sTail st () .normal st1 () 7 :=
      runsO_seq_iff.mpr (Or.inr ⟨st1, (), 3, 3, hrun1, hrun_c, rfl⟩)
    refine ⟨.normal, st1, (), 7, h, 0, hrun_all, ?_, hd, hin, hok, by omega⟩
    refine ⟨h, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
      by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
    exact Assn.pure_mul_apply.mpr ⟨⟨rfl, by simp [st1], fun h => by omega,
      fun r hr => by simp [st1, show r ≠ 25 by omega]⟩, hc0 ▸ hun⟩
  · have hk2 : 2 ≤ kOld := by omega
    have hlam_pos : 1 ≤ kOld - 1 := by omega
    have h2lam_w : (kOld - 1) + (kOld - 1) < 2 ^ w := by omega
    have hB_lt : 2 ^ Nat.clog 2 kOld < 2 * kOld := two_pow_clog_lt_two_mul hkOld
    have hB_pos : 1 ≤ 2 ^ Nat.clog 2 kOld := Nat.one_le_two_pow
    have hB_w : 2 ^ Nat.clog 2 kOld < 2 ^ w := by omega
    have hB1_w : 2 ^ Nat.clog 2 kOld + 1 < 2 ^ w := by
      have hclog_lt : Nat.clog 2 kOld < w :=
        (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hB_w
      have hw3 : 3 ≤ w := by
        by_contra hlt; push Not at hlt
        have : 2 ^ w ≤ 4 := Nat.pow_le_pow_right (by omega) (by omega : w ≤ 2)
        omega
      have hpow_le : 2 ^ Nat.clog 2 kOld ≤ 2 ^ (w - 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have h2w : 2 ^ w = 2 ^ (w - 1) + 2 ^ (w - 1) := by
        conv_lhs => rw [show w = (w - 1) + 1 by omega, pow_succ]
        omega
      have hhalf_ge : 4 ≤ 2 ^ (w - 1) :=
        le_trans (by norm_num : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) (by omega))
      omega
    let lam := kOld - 1
    let B := 2 ^ Nat.clog 2 kOld
    let st2 : State := { st1 with regs := Function.update st1.regs 28 (lam + lam) }
    have hrun2 : RunsO (Oracle.priv isPriv) w p ω (.assign 28 (.bin .add (.reg 25) (.reg 25)))
        st1 () .normal st2 () 4 :=
      runsO_assign_iff.mpr ⟨lam + lam, by simp [Expr.evalOut, BinOp.eval, st1, lam, h2lam_w],
        rfl, rfl, rfl, rfl⟩
    let st3 : State := { st2 with regs := Function.update st2.regs 29 B }
    have hrun3 : RunsO (Oracle.priv isPriv) w p ω (.assign 29 (.bin .add (.reg 26) (.const 1)))
        st2 () .normal st3 () 4 :=
      runsO_assign_iff.mpr ⟨B, by
        simp [Expr.evalOut, BinOp.eval, st2, st1, hρ_mask, B, show 1 < 2 ^ w by omega,
          show 2 ^ Nat.clog 2 kOld - 1 + 1 = 2 ^ Nat.clog 2 kOld by omega, hB_w],
        rfl, rfl, rfl, rfl⟩
    by_cases hle : lam + lam ≤ B
    · have hB2_w : B / 2 < 2 ^ w := by omega
      have hB2_pos : 1 ≤ B / 2 := by omega
      let st4 : State := { st3 with regs := Function.update st3.regs 30 (B / 2) }
      have hrun4 : RunsO (Oracle.priv isPriv) w p ω (.assign 30 (.bin .div (.reg 29) (.const 2)))
          st3 () .normal st4 () 4 :=
        runsO_assign_iff.mpr ⟨B / 2, by
          simp [Expr.evalOut, BinOp.eval, st3, show 2 < 2 ^ w by omega, hB2_w], rfl, rfl, rfl, rfl⟩
      let st5 : State := { st4 with regs := Function.update st4.regs 26 (B / 2 - 1) }
      have hrun5 : RunsO (Oracle.priv isPriv) w p ω (.assign 26 (.bin .sub (.reg 30) (.const 1)))
          st4 () .normal st5 () 4 :=
        runsO_assign_iff.mpr ⟨B / 2 - 1, by
          simp [Expr.evalOut, BinOp.eval, st4, show 1 < 2 ^ w by omega, show B / 2 - 1 < 2 ^ w by omega],
          rfl, rfl, rfl, rfl⟩
      have hrun_in : RunsO (Oracle.priv isPriv) w p ω sInner st3 () .normal st5 () 9 :=
        runsO_seq_iff.mpr (Or.inr ⟨st4, (), 4, 4, hrun4, hrun5, rfl⟩)
      have hrun_if2 : RunsO (Oracle.priv isPriv) w p ω sIf2 st3 () .normal st5 () 15 :=
        runsO_cond_iff.mpr ⟨1, 9, by
          simp [Expr.evalOut, BinOp.eval, st3, st2, show 1 < 2 ^ w by omega,
            show B + 1 < 2 ^ w from hB1_w, show lam + lam < B + 1 by omega],
          by simp; exact hrun_in, rfl⟩
      have hrun_body : RunsO (Oracle.priv isPriv) w p ω sIfBody st1 () .normal st5 () 25 :=
        runsO_seq_iff.mpr (Or.inr ⟨st2, (), 4, 20, hrun2,
          runsO_seq_iff.mpr (Or.inr ⟨st3, (), 4, 15, hrun3, hrun_if2, rfl⟩), rfl⟩)
      have hrun_if1 : RunsO (Oracle.priv isPriv) w p ω (.cond (.reg 25) sIfBody .nop) st1 () .normal st5 () 27 :=
        runsO_cond_iff.mpr ⟨lam, 25, by simp [Expr.evalOut, st1, lam],
          by simp [lam, hk1]; exact hrun_body, rfl⟩
      have hrun_all : RunsO (Oracle.priv isPriv) w p ω sTail st () .normal st5 () 31 :=
        runsO_seq_iff.mpr (Or.inr ⟨st1, (), 3, 27, hrun1, hrun_if1, rfl⟩)
      have hmask_eq : B / 2 - 1 = 2 ^ Nat.clog 2 lam - 1 := by
        have hms := maskU_step_eq hk2
        have hB_eq' : 2 ^ Nat.clog 2 kOld - 1 + 1 = B := by omega
        dsimp only at hms
        rw [hB_eq'] at hms
        simpa [lam, hle] using hms
      refine ⟨.normal, st5, (), 31, h, 0, hrun_all, ?_, hd, hin, hok, by omega⟩
      refine ⟨h, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
        by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl, by simp [st5, st4, st3, st2, st1],
        fun _ => by simpa [st5, lam] using hmask_eq,
        fun r hr => by simp [st5, st4, st3, st2, st1, show r ≠ 25 by omega, show r ≠ 26 by omega,
          show r ≠ 28 by omega, show r ≠ 29 by omega, show r ≠ 30 by omega]⟩, hc0 ▸ hun⟩
    · have hrun_if2 : RunsO (Oracle.priv isPriv) w p ω sIf2 st3 () .normal st3 () 7 :=
        runsO_cond_iff.mpr ⟨0, 1, by
          simp [Expr.evalOut, BinOp.eval, st3, st2, show 1 < 2 ^ w by omega,
            show B + 1 < 2 ^ w from hB1_w, show ¬ (lam + lam < B + 1) by omega],
          by simp; exact runsO_nop_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
      have hrun_body : RunsO (Oracle.priv isPriv) w p ω sIfBody st1 () .normal st3 () 17 :=
        runsO_seq_iff.mpr (Or.inr ⟨st2, (), 4, 12, hrun2,
          runsO_seq_iff.mpr (Or.inr ⟨st3, (), 4, 7, hrun3, hrun_if2, rfl⟩), rfl⟩)
      have hrun_if1 : RunsO (Oracle.priv isPriv) w p ω (.cond (.reg 25) sIfBody .nop) st1 () .normal st3 () 19 :=
        runsO_cond_iff.mpr ⟨lam, 17, by simp [Expr.evalOut, st1, lam],
          by simp [lam, hk1]; exact hrun_body, rfl⟩
      have hrun_all : RunsO (Oracle.priv isPriv) w p ω sTail st () .normal st3 () 23 :=
        runsO_seq_iff.mpr (Or.inr ⟨st1, (), 3, 19, hrun1, hrun_if1, rfl⟩)
      have hmask_eq : 2 ^ Nat.clog 2 kOld - 1 = 2 ^ Nat.clog 2 lam - 1 := by
        have hms := maskU_step_eq hk2
        have hB_eq' : 2 ^ Nat.clog 2 kOld - 1 + 1 = B := by omega
        dsimp only at hms
        rw [hB_eq'] at hms
        simpa [lam, hle] using hms
      refine ⟨.normal, st3, (), 23, h, 0, hrun_all, ?_, hd, hin, hok, by omega⟩
      refine ⟨h, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
        by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
      exact Assn.pure_mul_apply.mpr ⟨⟨rfl, by simp [st3, st2, st1],
        fun _ => by simpa [st3, st2, st1, hρ_mask, lam] using hmask_eq,
        fun r hr => by simp [st3, st2, st1, show r ≠ 25 by omega, show r ≠ 28 by omega,
          show r ≠ 29 by omega]⟩, hc0 ▸ hun⟩

private structure LemmaC4Ptrs where
  eP : ℕ
  headP : ℕ
  nextP : ℕ
  colP : ℕ
  uncolP : ℕ
  usedP : ℕ
  curP : ℕ
  inFanP : ℕ
  visVP : ℕ
  visEP : ℕ
  stkMetaP : ℕ
  stkFanP : ℕ
  stkPathP : ℕ
  candFP : ℕ
  candPP : ℕ
  state5P : ℕ
  tmp3P : ℕ
  out4P : ℕ
  randBufP : ℕ

private def lemmaC4Col1Args : List Expr :=
  [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8, .reg 9,
   .reg 10, .reg 11, .reg 12, .reg 13, .reg 14, .reg 15, .reg 16, .reg 17, .reg 18, .reg 19,
   .reg 20, .reg 21, .reg 24, .reg 22, .reg 23, .reg 26]

private def lemmaC4TailStmt : Stmt :=
  .assign 25 (.load (.reg 4)) ;;
  .cond (.reg 25)
    (.assign 28 (.bin .add (.reg 25) (.reg 25)) ;;
     .assign 29 (.bin .add (.reg 26) (.const 1)) ;;
     .cond (.bin .lt (.reg 28) (.bin .add (.reg 29) (.const 1)))
       (.assign 30 (.bin .div (.reg 29) (.const 2)) ;;
        .assign 26 (.bin .sub (.reg 30) (.const 1)))
       .nop)
    .nop

private def lemmaC4LoopBody (colorOneEdgeP : ℕ) : Stmt :=
  .call 27 colorOneEdgeP lemmaC4Col1Args ;; lemmaC4TailStmt

private def lemmaC4LoopStmt (colorOneEdgeP : ℕ) : Stmt :=
  .loop (.reg 25) (lemmaC4LoopBody colorOneEdgeP)

private noncomputable abbrev lemmaC4LoopInv (a : MSVAAttemptArg) (stRegs : Regs)
    (ptrs : LemmaC4Ptrs) : ℕ → Regs → Unit → Assn := fun k ρ _ =>
  ⨆ (φk : Fin a.es.length → Option ℕ),
    (⌜k ≤ ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ∧
      (∀ i, i < 24 → ρ i = stRegs i) ∧
      ρ 24 = msvaPow2Param a.Δ ∧ ρ 25 = k ∧
      (1 ≤ k → ρ 26 = 2 ^ Nat.clog 2 k - 1) ∧
      (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ φk ∧
      ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card = k⌝ *
    (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap φk
        ptrs.eP ptrs.headP ptrs.nextP ptrs.colP ptrs.usedP ptrs.curP ptrs.inFanP
        ptrs.visVP ptrs.visEP ptrs.stkMetaP ptrs.stkFanP ptrs.stkPathP
        ptrs.candFP ptrs.candPP ptrs.state5P ptrs.tmp3P ptrs.out4P *
      idxSet ptrs.uncolP a.es.length (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).image Fin.val))) *
    Assn.list ptrs.randBufP (List.replicate a.maxCap 0)

private noncomputable abbrev lemmaC4PAfterLam (a : MSVAAttemptArg) (stRegs : Regs)
    (ptrs : LemmaC4Ptrs) : Regs → Unit → Assn := fun ρ _ =>
  ⌜(∀ i, i < 24 → ρ i = stRegs i) ∧ ρ 24 = msvaPow2Param a.Δ ∧
    ρ 25 = ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card⌝ *
  ((msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap a.φ
      ptrs.eP ptrs.headP ptrs.nextP ptrs.colP ptrs.usedP ptrs.curP ptrs.inFanP
      ptrs.visVP ptrs.visEP ptrs.stkMetaP ptrs.stkFanP ptrs.stkPathP
      ptrs.candFP ptrs.candPP ptrs.state5P ptrs.tmp3P ptrs.out4P *
    idxSet ptrs.uncolP a.es.length (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).image Fin.val)) *
  Assn.list ptrs.randBufP (List.replicate a.maxCap 0))

private noncomputable abbrev lemmaC4PStart (a : MSVAAttemptArg) (stRegs : Regs)
    (ptrs : LemmaC4Ptrs) : Regs → Unit → Assn := fun ρ _ =>
  ⌜ρ = stRegs⌝ *
  ((msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap a.φ
      ptrs.eP ptrs.headP ptrs.nextP ptrs.colP ptrs.usedP ptrs.curP ptrs.inFanP
      ptrs.visVP ptrs.visEP ptrs.stkMetaP ptrs.stkFanP ptrs.stkPathP
      ptrs.candFP ptrs.candPP ptrs.state5P ptrs.tmp3P ptrs.out4P *
    idxSet ptrs.uncolP a.es.length (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).image Fin.val)) *
  Assn.list ptrs.randBufP (List.replicate a.maxCap 0))

private noncomputable abbrev lemmaC4Qloop (w : ℕ) (a : MSVAAttemptArg) (args : List ℕ) :
    Outcome → Regs → Unit → Assn := fun o _ _ =>
  ⌜o = .normal⌝ * (lemmaC4Case2Spec w).post a args 0

private theorem lemmaC4Case2Spec_post_zeroCredit (w : ℕ) (a : MSVAAttemptArg)
    (args : List ℕ) (v : ℕ) : Assn.ZeroCredit ((lemmaC4Case2Spec w).post a args v) := by
  unfold lemmaC4Case2Spec
  refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
      (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)))
    (Assn.zeroCredit_list _ _)

private theorem lemmaC4LoopInv_zeroCredit (a : MSVAAttemptArg) (stRegs : Regs)
    (ptrs : LemmaC4Ptrs) (k : ℕ) (ρ : Regs) (ds : Unit) :
    Assn.ZeroCredit (lemmaC4LoopInv a stRegs ptrs k ρ ds) :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul
    (Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
      (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)))
    (Assn.zeroCredit_list _ _)

private theorem lemmaC4Case2_pref_cost {a : MSVAAttemptArg}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hΔ2 : 2 ≤ a.Δ)
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ)) :
    13 * msvaPow2Log a.Δ + 120 +
      (13 * Nat.clog 2 ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card + 16) + 50 ≤
    2000 * a.es.length := by
  have hm_pos : 1 ≤ a.es.length := by omega
  have hΔ_le_n : a.Δ ≤ a.n := by
    have hlog_ge : 1 ≤ Real.log (a.n : ℝ) := by
      have := (case2_lambda_gt_one hn hnm hΔ2 (by unfold lemmaC4Exp; omega) hcase2).1
      linarith
    have h1 : (a.Δ : ℝ) ≤ (a.Δ : ℝ) ^ (2 * lemmaC4Exp) :=
      le_self_pow₀ (by exact_mod_cast (by omega : 1 ≤ a.Δ)) (by unfold lemmaC4Exp; omega)
    have h2 : (a.n : ℝ) / Real.log (a.n : ℝ) ≤ (a.n : ℝ) :=
      div_le_self (Nat.cast_nonneg _) hlog_ge
    exact_mod_cast le_trans h1 (le_trans hcase2 h2)
  have hlogΔ : msvaPow2Log a.Δ ≤ 30 * a.Δ := by
    unfold msvaPow2Log msvaParam
    have hpar : max 3 (35840 * a.Δ ^ 15) ≤ 2 ^ (30 * a.Δ) := by
      have h35 : 35840 ≤ 2 ^ 16 := by decide
      have hΔp : a.Δ ≤ 2 ^ a.Δ := Nat.lt_two_pow_self.le
      have hΔ15 : a.Δ ^ 15 ≤ 2 ^ (15 * a.Δ) := by
        calc a.Δ ^ 15 ≤ (2 ^ a.Δ) ^ 15 := Nat.pow_le_pow_left hΔp 15
          _ = 2 ^ (15 * a.Δ) := by rw [← pow_mul, mul_comm]
      calc max 3 (35840 * a.Δ ^ 15) ≤ 35840 * a.Δ ^ 15 :=
            max_le (by have := Nat.one_le_pow 15 a.Δ (by omega); omega) le_rfl
        _ ≤ 2 ^ 16 * 2 ^ (15 * a.Δ) := Nat.mul_le_mul h35 hΔ15
        _ = 2 ^ (16 + 15 * a.Δ) := (pow_add 2 16 (15 * a.Δ)).symm
        _ ≤ 2 ^ (30 * a.Δ) := Nat.pow_le_pow_right (by omega) (by omega)
    exact (Nat.clog_le_iff_le_pow (by omega)).mpr hpar
  have hclog_lam : Nat.clog 2 ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤
      a.es.length := by
    have hlam_le_m : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.es.length := by
      calc ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
          ≤ (EdgeGraph.ofEdgeList a.es a.hloop).edges.card :=
            Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
        _ = a.es.length := by simp [EdgeGraph.ofEdgeList]
    exact (Nat.clog_le_iff_le_pow (by omega)).mpr (le_trans hlam_le_m Nat.lt_two_pow_self.le)
  omega

private theorem lemmaC4Case2_lam0_zero {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (isPriv : ℕ → Bool)
    (hpow2 : OMeets (Oracle.priv isPriv) w p pow2ParamP
      (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ} {ptrs : LemmaC4Ptrs}
    (hC : 1 ≤ C_lam)
    (hlam0 : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card = 0)
    (hargs : args = [ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP,
      ptrs.curP, ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
      a.fanCap, a.pathCap, ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P,
      a.κ, a.Δ, ptrs.randBufP, a.es.length])
    (hφ : (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ)
    (h2par_lt : 2 * msvaParam a.Δ < 2 ^ w)
    (h35840 : 35840 < 2 ^ w)
    (hm_pos : 1 ≤ a.es.length)
    (hpref_cost : 13 * msvaPow2Log a.Δ + 120 +
      (13 * Nat.clog 2 ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card + 16) + 50 ≤
      2000 * a.es.length)
    {st : State} {hMain h_rb hf : Heap}
    (hr21 : st.regs 21 = a.Δ) (hr4 : st.regs 4 = ptrs.uncolP)
    (hd_mrb : hMain.Disjoint h_rb)
    (hCoreUn : (msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap a.φ
        ptrs.eP ptrs.headP ptrs.nextP ptrs.colP ptrs.usedP ptrs.curP ptrs.inFanP
        ptrs.visVP ptrs.visEP ptrs.stkMetaP ptrs.stkFanP ptrs.stkPathP
        ptrs.candFP ptrs.candPP ptrs.state5P ptrs.tmp3P ptrs.out4P *
      idxSet ptrs.uncolP a.es.length
        (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).image Fin.val)) hMain 0)
    (hrb_list : Assn.list ptrs.randBufP (List.replicate a.maxCap 0) h_rb 0)
    (hd : (hMain.union h_rb).Disjoint hf)
    (hin : ((hMain.union h_rb).union hf).In st.mem)
    (hok : (hMain.union h_rb).AddrOkO isPriv w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  set G := EdgeGraph.ofEdgeList a.es a.hloop
  set ℓ := msvaPow2Param a.Δ
  let Qpost : Outcome → Regs → Unit → Assn := fun o _ _ => (lemmaC4Case2Spec w).post a args o.value
  obtain ⟨p2Body, hp2_proc, hp2_tri⟩ := hpow2
  have hempty_set : {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
      costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
        Qpost st () hf ω} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hp2_pre : (⌜(startState [a.Δ] st.mem st.pos).regs = argRegs [a.Δ] ∧ () = ()⌝ *
        (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit).pre a.Δ [a.Δ] ())
        Heap.empty (13 * msvaPow2Log a.Δ + 120) := by
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      dsimp only [Spec.toOSpec, Spec.withCost, msvaPow2ParamSpec]
      rw [mul_comm]
      refine Assn.credits_mul_apply.mpr ?_
      simp only [Assn.pure_apply]
      exact ⟨⟨trivial, h2par_lt, h35840⟩, trivial, by omega⟩
    have hp2_ok := hp2_tri a.Δ [a.Δ] () (startState [a.Δ] st.mem st.pos) () ω Heap.empty
      ((hMain.union h_rb).union hf) (13 * msvaPow2Log a.Δ + 120) hp2_pre
      (Heap.disjoint_empty_left _)
      (by
        have he : Heap.empty.union ((hMain.union h_rb).union hf) = (hMain.union h_rb).union hf := by
          funext x; simp [Heap.union, Heap.empty]
        rw [he]; exact hin)
      (Heap.addrOkO_empty isPriv w)
      (wordsOk_startState (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv; exact hr21 ▸ hw.1 21) hw.2)
    obtain ⟨o_p2, st_p2, ⟨⟩, k_p2, h_p2, c_p2, hrun_p2, hq_p2, hd_p2, hin_p2, _, hk_p2⟩ := hp2_ok
    obtain ⟨_, _, _, c_p2g, _, _, hcs_p2, hq_p21, hc_p2g⟩ := hq_p2
    obtain ⟨_, hq_p21'⟩ := Assn.pure_mul_apply.mp hq_p21
    obtain ⟨⟨_, ho_p2⟩, _, hc_p21⟩ := Assn.pure_apply.mp hq_p21'
    have hmem_p2 : ((hMain.union h_rb).union hf).In st_p2.mem :=
      (Heap.in_union hd_p2).mp hin_p2 |>.2
    let st1 : State := { st_p2 with regs := Function.update st.regs 24 ℓ }
    have hrun1 : RunsO (Oracle.priv isPriv) w p ω (.call 24 pow2ParamP [.reg 21])
        st () .normal st1 () (1 + k_p2 + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[a.Δ], p2Body, o_p2, st_p2, k_p2,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hr21], hp2_proc, hrun_p2, rfl,
        by simp [st1, ho_p2, ℓ], rfl⟩
    have huncol_u1 : st1.mem ptrs.uncolP = 0 ∧ isPriv ptrs.uncolP = false := by
      obtain ⟨hC, hU, _, _, hdCU, rfl, _, _, hUn⟩ := hCoreUn
      rw [idxSet_eq, Assn.iSup_apply] at hUn
      obtain ⟨l, hl⟩ := hUn
      obtain ⟨hl_fin, hl_list⟩ := Assn.pure_mul_apply.mp hl
      rw [idxSetList_eq, Assn.iSup_apply] at hl_list
      obtain ⟨elems, hl1⟩ := hl_list
      rw [Assn.iSup_apply] at hl1
      obtain ⟨posArr, hl2⟩ := hl1
      rw [mul_assoc, mul_assoc, mul_assoc] at hl2
      obtain ⟨hI, hrest⟩ := Assn.pure_mul_apply.mp hl2
      obtain ⟨h_u0, _, _, _, hd_u0, rfl, _, hu0, _⟩ := hrest
      obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hu0
      have hin0 : (Heap.single ptrs.uncolP l.length).In st1.mem :=
        (Heap.in_union hd_u0).mp ((Heap.in_union hdCU).mp ((Heap.in_union hd_mrb).mp
          ((Heap.in_union hd).mp hmem_p2).1).1).2 |>.1
      have hv := hin0 ptrs.uncolP l.length (by simp [Heap.single])
      have hnp := ((Heap.addrOkO_union.mp (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hok).1).2).1
        ptrs.uncolP l.length (by simp [Heap.single])).2
      have hlen : l.length = 0 := by
        have h1 := Finset.card_image_of_injective (G.uncolored a.φ) Fin.val_injective
        rw [← hl_fin, List.toFinset_card_of_nodup hI.nodup] at h1
        omega
      exact ⟨by rw [← hlen]; exact hv, hnp⟩
    let st2 : State := { st1 with regs := Function.update st1.regs 25 0 }
    have hrun2 : RunsO (Oracle.priv isPriv) w p ω (.assign 25 (.load (.reg 4))) st1 () .normal st2 () 3 :=
      runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, st1, hr4, huncol_u1.2]; exact huncol_u1.1,
        rfl, rfl, rfl, rfl⟩
    have hrun3 : RunsO (Oracle.priv isPriv) w p ω
        (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop)
        st2 () .normal st2 () 3 :=
      runsO_cond_iff.mpr ⟨0, 1, by simp [Expr.evalOut, st2],
        by simp; exact runsO_nop_iff.mpr ⟨rfl, rfl, rfl, rfl⟩, rfl⟩
    have hrun4 : RunsO (Oracle.priv isPriv) w p ω (.ret (.const 0)) st2 () (.returned 0) st2 () 2 :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega], rfl, rfl, rfl, rfl⟩
    have hrun_all : RunsO (Oracle.priv isPriv) w p ω
        (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP) st () (.returned 0) st2 () _ :=
      runsO_seq_iff.mpr (Or.inr ⟨st1, (), _, _, hrun1,
        runsO_seq_iff.mpr (Or.inr ⟨st2, (), _, _, hrun2,
          runsO_seq_iff.mpr (Or.inr ⟨st2, (), _, _, hrun3, hrun4, rfl⟩), rfl⟩), rfl⟩)
    have hunc_empty : G.uncolored a.φ = ∅ := Finset.card_eq_zero.mp hlam0
    have hpost0 : (Qpost (.returned 0) st2.regs () * Assn.gc) (hMain.union h_rb) 0 := by
      refine ⟨hMain.union h_rb, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
        by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
      dsimp only [Qpost, lemmaC4Case2Spec]
      simp only [Assn.iSup_apply]
      refine ⟨ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP, ptrs.curP,
        ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
        ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P, ptrs.randBufP, a.φ, ?_⟩
      refine ⟨hMain, h_rb, 0, 0, hd_mrb, rfl, rfl, ?_, hrb_list⟩
      refine Assn.pure_mul_apply.mpr ⟨⟨hargs, rfl, hφ, hunc_empty⟩, ?_⟩
      have : (G.uncolored a.φ).image Fin.val = ∅ := by rw [hunc_empty]; simp
      rw [← this]; exact hCoreUn
    have hend : OEndsAt (Oracle.priv isPriv) w p ω
        (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP) Qpost
        st () hf (1 + k_p2 + 1 + (3 + (3 + 2 + 1) + 1) + 1) :=
      ⟨.returned 0, st2, (), hMain.union h_rb, hrun_all, hpost0, hd, hmem_p2, hok⟩
    rw [costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast]
    have hk_p2_le : k_p2 ≤ 13 * msvaPow2Log a.Δ + 120 := by
      have : (0 : ℤ) ≤ c_p2g := hc_p2g; omega
    have hconst_gt : (1 + k_p2 + 1 + (3 + (3 + 2 + 1) + 1) + 1 : ℝ) <
        lemmaC4TimeConst d C_lam * (a.es.length : ℝ) := by
      unfold lemmaC4TimeConst
      have hEC_pos : 0 < appcExpectConst lemmaC4Exp C_lam := appcExpectConst_pos (by linarith)
      have hlt_nat : 1 + k_p2 + 1 + (3 + (3 + 2 + 1) + 1) + 1 < 4000 * a.es.length := by omega
      have hlt_R : ((1 + k_p2 + 1 + (3 + (3 + 2 + 1) + 1) + 1 : ℕ) : ℝ) <
          4000 * (a.es.length : ℝ) := by exact_mod_cast hlt_nat
      push_cast at hlt_R
      have hterm_nn : 0 ≤ (3 * appcExpectConst lemmaC4Exp C_lam + 32 * (d : ℝ)) *
          (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ) := by positivity
      linarith
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [Nat.cast_nonneg (α := ℝ) (1 + k_p2 + 1 + (3 + (3 + 2 + 1) + 1) + 1)])).mpr
      (by exact_mod_cast hconst_gt)
  rw [hempty_set, measure_empty]; exact zero_le

private theorem lemmaC4Case2_tailStmt_otri {w : ℕ} {p : Program}
    (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {args : List ℕ} {stRegs ρ : Regs} {ptrs : LemmaC4Ptrs}
    {φk : Fin a.es.length → Option ℕ} {k : ℕ}
    (hk1 : 1 ≤ k) (hk_le : k ≤ ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
    (hk_le_m : k ≤ a.es.length)
    (hcard_k : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card = k)
    (hρ_lt24 : ∀ i, i < 24 → ρ i = stRegs i)
    (hr4 : stRegs 4 = ptrs.uncolP)
    (hρ24 : ρ 24 = msvaPow2Param a.Δ)
    (hρ26_eq : ρ 26 = 2 ^ Nat.clog 2 k - 1)
    (hm2_lt : 2 * a.es.length < 2 ^ w)
    (hw6 : 6 < 2 ^ w) :
    let ak : MSVAAttemptArg :=
      ⟨a.n, a.es, a.hloop, a.head, a.next, a.Δ, a.μ, a.κ, φk, a.fanCap, a.pathCap, a.maxCap⟩
    let c1Args : List ℕ :=
      [ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP, ptrs.curP,
       ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
       a.fanCap, a.pathCap, ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P,
       a.κ, a.Δ, msvaPow2Param a.Δ, ptrs.randBufP, a.es.length, 2 ^ Nat.clog 2 k - 1]
    OTri (Oracle.priv isPriv) w p
      (fun ρ' ds' => $ (60 : ℤ) *
        (⨆ v, ⌜.normal = Outcome.normal ∧ ρ' = Function.update ρ 27 v⌝ *
          ((((colorOneEdgeSpec w).toOSpec Unit).post ak c1Args () v ds') * 1)))
      lemmaC4TailStmt
      (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < k⌝ * lemmaC4LoopInv a stRegs ptrs j ρ' ds')
        fun u => lemmaC4Qloop w a args (.returned u)) := by
  intro ak c1Args stM ⟨⟩ ωM hM hfM cM hpreM hdM hinM hokM hwM
  obtain ⟨v, h1⟩ := (Assn.iSup_apply _ _ _).mp (Assn.credits_mul_apply.mp hpreM)
  obtain ⟨⟨_, hregM⟩, hpostM⟩ := Assn.pure_mul_apply.mp h1
  rw [mul_one] at hpostM
  obtain ⟨_, hpostM'⟩ := Assn.pure_mul_apply.mp hpostM
  obtain ⟨rfl, hpostM1⟩ := Assn.pure_mul_apply.mp hpostM'
  dsimp only [msvaAttemptSpec] at hpostM1
  simp only [Assn.iSup_apply] at hpostM1
  obtain ⟨eP', headP', nextP', colP', uncolP', usedP', curP', inFanP', visVP', visEP',
    stkMetaP', stkFanP', stkPathP', candFP', candPP', state5P', tmp3P', out4P', randBufP',
    φ', h2⟩ := hpostM1
  obtain ⟨h2m, h2r, c2m, c2r, hd2, rfl, hcs2, h2mp, h2rb⟩ := h2
  obtain ⟨⟨hc1_eq, _, hsucc, _⟩, h2cu⟩ := Assn.pure_mul_apply.mp h2mp
  obtain ⟨e_col, _, hφ'_col, _, _, hcard_succ⟩ := hsucc trivial
  have hptrs : ptrs.eP = eP' ∧ ptrs.headP = headP' ∧ ptrs.nextP = nextP' ∧ ptrs.colP = colP' ∧
      ptrs.uncolP = uncolP' ∧ ptrs.usedP = usedP' ∧ ptrs.curP = curP' ∧ ptrs.inFanP = inFanP' ∧
      ptrs.visVP = visVP' ∧ ptrs.visEP = visEP' ∧ ptrs.stkMetaP = stkMetaP' ∧
      ptrs.stkFanP = stkFanP' ∧ ptrs.stkPathP = stkPathP' ∧ ptrs.candFP = candFP' ∧
      ptrs.candPP = candPP' ∧ ptrs.state5P = state5P' ∧ ptrs.tmp3P = tmp3P' ∧
      ptrs.out4P = out4P' ∧ ptrs.randBufP = randBufP' := by
    simp only [c1Args, List.cons.injEq] at hc1_eq
    rcases hc1_eq with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, _, _,
      h15, h16, h17, h18, h19, _, _, _, h23, _⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h15, h16, h17, h18, h19, h23⟩
  rcases hptrs with ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    h15, h16, h17, h18, h19, h23⟩
  rw [← h0, ← h1, ← h2, ← h3, ← h4, ← h5, ← h6, ← h7, ← h8, ← h9, ← h10, ← h11, ← h12,
    ← h15, ← h16, ← h17, ← h18, ← h19] at h2cu
  rw [← h23] at h2rb
  obtain ⟨h2C, h2U, c2C, c2U, hd2CU, rfl, hcs2CU, h2Core, h2Un⟩ := h2cu
  have hc2C0 : c2C = 0 := zeroCredit_msvaAttemptCore _ _ h2Core
  have hc2U0 : c2U = 0 := zeroCredit_idxSet _ _ _ _ _ h2Un
  have hc2r0 : c2r = 0 := Assn.zeroCredit_list _ _ _ _ h2rb
  have hcM_eq : cM = 60 := by omega
  have hdU_fr : h2U.Disjoint ((h2C.union h2r).union hfM) := by
    have hd_m_f := (Heap.disjoint_union_left.mp hdM).1
    have hd_r_f := (Heap.disjoint_union_left.mp hdM).2
    have hd_u_r := (Heap.disjoint_union_left.mp hd2).2
    have hd_u_f := (Heap.disjoint_union_left.mp hd_m_f).2
    exact Heap.disjoint_union_right.mpr
      ⟨Heap.disjoint_union_right.mpr ⟨hd2CU.symm, hd_u_r⟩, hd_u_f⟩
  have hinU_fr : (h2U.union ((h2C.union h2r).union hfM)).In stM.mem := by
    have heq : h2U.union ((h2C.union h2r).union hfM) =
        ((h2C.union h2U).union h2r).union hfM := by
      funext x; simp only [Heap.union]
      rcases hd2CU x with h | h
      · cases h2U x <;> simp [h]
      · cases h2C x <;> simp [h]
    rw [heq]; exact hinM
  have hokU : h2U.AddrOkO isPriv w :=
    (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hokM).1).2
  have hρM_u : stM.regs 4 = ptrs.uncolP := by
    rw [hregM]; simp [show (4 : ℕ) ≠ 27 by omega, hρ_lt24 4 (by omega), hr4]
  have hρM_m : stM.regs 26 = 2 ^ Nat.clog 2 k - 1 := by
    rw [hregM]; simp [show (26 : ℕ) ≠ 27 by omega, hρ26_eq]
  have hcard_φ' : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φ').card = k - 1 := by
    have h1 : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φ').card + 1 =
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card := hcard_succ
    omega
  have hmask_ok := otri_maskU_update isPriv (p := p) (a := a) (uncolP := ptrs.uncolP)
    (φ' := φ') (kOld := k) (ρ0 := stM.regs) hk1 hcard_φ' hm2_lt hk_le_m hw6 hρM_u hρM_m
    stM () ωM h2U ((h2C.union h2r).union hfM) 60
    (Assn.credits_mul_apply.mpr (Assn.pure_mul_apply.mpr ⟨rfl, by simpa [hc2U0] using h2Un⟩))
    hdU_fr hinU_fr hokU hwM
  obtain ⟨oT, stT, ⟨⟩, kT, hT, cT, hrunT, hqT, hdT, hinT, hokT, hkT⟩ := hmask_ok
  obtain ⟨hTp, hTg, cTp, cTg, hdTpg, rfl, hcsT, hpostT, hcTg⟩ := hqT
  obtain ⟨⟨rfl, hT25, hT26, hTlt25⟩, hT_un⟩ := Assn.pure_mul_apply.mp hpostT
  have hcTp0 : cTp = 0 := zeroCredit_idxSet _ _ _ _ _ hT_un
  have hdTp_all := (Heap.disjoint_union_left.mp hdT).1
  have hdTg_all := (Heap.disjoint_union_left.mp hdT).2
  have hdTp_C := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hdTp_all).1).1
  have hdTp_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hdTp_all).1).2
  have hdTp_f := (Heap.disjoint_union_right.mp hdTp_all).2
  have hdTg_C := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hdTg_all).1).1
  have hdTg_r := (Heap.disjoint_union_right.mp (Heap.disjoint_union_right.mp hdTg_all).1).2
  have hdTg_f := (Heap.disjoint_union_right.mp hdTg_all).2
  have hdC_r := (Heap.disjoint_union_left.mp hd2).1
  have hdC_f := (Heap.disjoint_union_left.mp (Heap.disjoint_union_left.mp hdM).1).1
  have hdr_f := (Heap.disjoint_union_left.mp hdM).2
  let h_fin : Heap := ((h2C.union hTp).union h2r).union hTg
  refine ⟨.normal, stT, (), kT, h_fin, cTg, hrunT, ?_, ?_, ?_, ?_, by omega⟩
  · refine ⟨(h2C.union hTp).union h2r, hTg, 0, cTg,
      Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hdTg_C.symm, hdTpg⟩, hdTg_r.symm⟩,
      rfl, by omega, ?_, hcTg⟩
    dsimp only [outcomePostO]
    rw [Assn.iSup_apply]
    refine ⟨k - 1, Assn.pure_mul_apply.mpr ⟨by omega, ?_⟩⟩
    dsimp only [lemmaC4LoopInv]; rw [Assn.iSup_apply]
    refine ⟨φ', ⟨h2C.union hTp, h2r, 0, 0,
      Heap.disjoint_union_left.mpr ⟨hdC_r, hdTp_r⟩, rfl, rfl, ?_, hc2r0 ▸ h2rb⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨by omega, ?_, ?_, hT25, hT26, hφ'_col, hcard_φ'⟩,
      ⟨h2C, hTp, 0, 0, hdTp_C.symm, rfl, rfl, hc2C0 ▸ h2Core, hcTp0 ▸ hT_un⟩⟩
    · intro i hi
      rw [hTlt25 i (by omega), hregM]
      simp [show i ≠ 27 by omega, hρ_lt24 i hi]
    · rw [hTlt25 24 (by omega), hregM]
      simp [show (24 : ℕ) ≠ 27 by omega, hρ24]
  · exact Heap.disjoint_union_left.mpr
      ⟨Heap.disjoint_union_left.mpr ⟨Heap.disjoint_union_left.mpr ⟨hdC_f, hdTp_f⟩, hdr_f⟩, hdTg_f⟩
  · have heq : h_fin.union hfM = (hTp.union hTg).union ((h2C.union h2r).union hfM) := by
      funext x; simp only [h_fin, Heap.union]
      cases h1 : hTp x with
      | some v =>
        have hC0 : h2C x = none := (hdTp_C x).resolve_left (by simp [h1])
        simp [hC0]
      | none =>
        cases h2 : hTg x with
        | some v =>
          have hC0 : h2C x = none := (hdTg_C x).resolve_left (by simp [h2])
          have hr0 : h2r x = none := (hdTg_r x).resolve_left (by simp [h2])
          simp [hC0, hr0]
        | none => simp
    rw [heq]; exact hinT
  · exact Heap.addrOkO_union.mpr
      ⟨Heap.addrOkO_union.mpr
        ⟨Heap.addrOkO_union.mpr
          ⟨(Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hokM).1).1, (Heap.addrOkO_union.mp hokT).1⟩,
         (Heap.addrOkO_union.mp hokM).2⟩,
       (Heap.addrOkO_union.mp hokT).2⟩

private theorem lemmaC4Case2_loopStep {w : ℕ} {p : Program} {colorOneEdgeP : ℕ}
    (isPriv : ℕ → Bool)
    (hcol1 : OMeetsTail (Oracle.priv isPriv) w p colorOneEdgeP ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1))
    {a : MSVAAttemptArg} {args : List ℕ} {stRegs : Regs} {ptrs : LemmaC4Ptrs}
    (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hargs : args = [ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP,
      ptrs.curP, ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
      a.fanCap, a.pathCap, ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P,
      a.κ, a.Δ, ptrs.randBufP, a.es.length])
    (hargs_st : ∀ i (hi : i < 24), stRegs i = args[i]'(by simp [hargs]; omega))
    (hr4 : stRegs 4 = ptrs.uncolP)
    (hinc : GraphInc a.es a.head a.next)
    (hdeg : ∀ (z : Fin a.n), (EdgeGraph.ofEdgeList a.es a.hloop).deg z ≤ a.Δ)
    (hκ : ∀ (z : Fin a.n), (EdgeGraph.ofEdgeList a.es a.hloop).deg z + a.μ ≤ a.κ)
    (hμ : ∀ (u v : Fin a.n), (EdgeGraph.ofEdgeList a.es a.hloop).mult u v ≤ a.μ)
    (hκ_le : a.κ ≤ 2 * a.Δ) (hΔ1 : 1 ≤ a.Δ)
    (hfc_eq : a.fanCap = a.Δ) (hpc_eq : a.pathCap = 2 * msvaPow2Param a.Δ)
    (hcut1_le : msvaIterCutoff a.es.length 1 ≤ a.maxCap)
    (hm2_lt : 2 * a.es.length < 2 ^ w) (hκ_lt : a.κ + 1 < 2 ^ w)
    (hfc_lt : a.fanCap + 1 < 2 ^ w) (hpc_lt : a.pathCap < 2 ^ w)
    (hmax_lt : a.maxCap < 2 ^ w)
    (h2ℓw : 2 * msvaPow2Param a.Δ ≤ 2 ^ w) (hw6 : 6 < 2 ^ w)
    (hbell_w : msvaPow2Log a.Δ ≤ w)
    (hrb_end : ptrs.randBufP + a.maxCap ≤ 2 ^ w) :
    let lam0 := ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
    let M_Δ : ℝ := (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp
    let αClamped : ℕ → ℝ := fun k => M_Δ * (4 * Real.log ((a.n : ℝ) / ((min k lam0 : ℕ) : ℝ)))
    ∀ k ρ ds, ∃ v, EvalsToO isPriv w ρ (lemmaC4LoopInv a stRegs ptrs k ρ ds) (.reg 25) v ∧
      (v = 0 → lemmaC4LoopInv a stRegs ptrs k ρ ds ≤ lemmaC4Qloop w a args .normal ρ ds * Assn.gc) ∧
      (v ≠ 0 → k ≠ 0 ∧ OTriTail (Oracle.priv isPriv) w p
        (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * lemmaC4LoopInv a stRegs ptrs k ρ' ds')
        (lemmaC4LoopBody colorOneEdgeP)
        (outcomePostO (fun ρ' ds' => ⨆ j, ⌜j < k⌝ * lemmaC4LoopInv a stRegs ptrs j ρ' ds')
          fun u => lemmaC4Qloop w a args (.returned u))
        (αClamped k) 1) := by
  intro lam0 M_Δ αClamped k ρ ⟨⟩
  set G := EdgeGraph.ofEdgeList a.es a.hloop
  set ℓ := msvaPow2Param a.Δ
  refine ⟨k, ?_, ?_, ?_⟩
  · intro stE hI cI hregE hpre _ _
    obtain ⟨hI1, _, _, _, _, _, _, hP, _⟩ := hpre
    dsimp only [lemmaC4LoopInv] at hP
    rw [Assn.iSup_apply] at hP
    obtain ⟨φk, h1⟩ := hP
    obtain ⟨h1m, _, _, _, _, _, _, h1mp, _⟩ := h1
    obtain ⟨⟨_, _, _, hρ25, _⟩, _⟩ := Assn.pure_mul_apply.mp h1mp
    simp [Expr.evalOut, hregE, hρ25]
  · intro hk0; subst hk0
    intro hI cI hpre
    dsimp only [lemmaC4LoopInv] at hpre
    rw [Assn.iSup_apply] at hpre
    obtain ⟨φk, h1⟩ := hpre
    obtain ⟨h1m, h1r, c1m, c1r, hd1, rfl, hcs1, h1mp, h1rb⟩ := h1
    obtain ⟨⟨_, _, _, _, _, hφk, hcard0⟩, h1cu⟩ := Assn.pure_mul_apply.mp h1mp
    have hunc0 : G.uncolored φk = ∅ := Finset.card_eq_zero.mp hcard0
    refine ⟨h1m.union h1r, Heap.empty, c1m + c1r, 0, Heap.disjoint_empty_right _,
      by funext x; simp [Heap.union, Heap.empty], by omega, ?_, le_rfl⟩
    refine Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩
    dsimp only [lemmaC4Case2Spec]; simp only [Assn.iSup_apply]
    refine ⟨ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP, ptrs.curP,
      ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
      ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P, ptrs.randBufP, φk, ?_⟩
    refine ⟨h1m, h1r, c1m, c1r, hd1, rfl, rfl, ?_, h1rb⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs, trivial, hφk, hunc0⟩, ?_⟩
    have himg0 : (G.uncolored φk).image Fin.val = ∅ := by rw [hunc0]; simp
    rwa [himg0] at h1cu
  · intro hk_ne
    refine ⟨hk_ne, ?_⟩
    have hpre_le : ∀ ρ' ds', ⌜ρ' = ρ ∧ ds' = ()⌝ * lemmaC4LoopInv a stRegs ptrs k ρ' ds' ≤
        (fun ρ'' ds'' => ⨆ φk : Fin a.es.length → Option ℕ,
          ⌜k ≤ lam0 ∧ (∀ i, i < 24 → ρ i = stRegs i) ∧
            ρ 24 = ℓ ∧ ρ 25 = k ∧ (1 ≤ k → ρ 26 = 2 ^ Nat.clog 2 k - 1) ∧
            G.IsPartialColoring a.κ φk ∧ (G.uncolored φk).card = k⌝ *
          (⌜ρ'' = ρ ∧ ds'' = ()⌝ *
            ((msvaAttemptCore a.es a.head a.next a.κ a.fanCap a.pathCap a.maxCap φk
                ptrs.eP ptrs.headP ptrs.nextP ptrs.colP ptrs.usedP ptrs.curP ptrs.inFanP
                ptrs.visVP ptrs.visEP ptrs.stkMetaP ptrs.stkFanP ptrs.stkPathP
                ptrs.candFP ptrs.candPP ptrs.state5P ptrs.tmp3P ptrs.out4P *
              idxSet ptrs.uncolP a.es.length ((G.uncolored φk).image Fin.val)) *
            Assn.list ptrs.randBufP (List.replicate a.maxCap 0)))) ρ' ds' := by
      intro ρ' ⟨⟩ hI cI hpre
      obtain ⟨⟨rfl, _⟩, hIk⟩ := Assn.pure_mul_apply.mp hpre
      dsimp only [lemmaC4LoopInv] at hIk ⊢
      rw [Assn.iSup_apply] at hIk ⊢
      obtain ⟨φk, h1⟩ := hIk
      obtain ⟨h1m, h1r, c1m, c1r, hd1, rfl, hcs1, h1mp, h1rb⟩ := h1
      obtain ⟨hpk, h1cu⟩ := Assn.pure_mul_apply.mp h1mp
      exact ⟨φk, Assn.pure_mul_apply.mpr ⟨hpk, Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩,
        ⟨h1m, h1r, c1m, c1r, hd1, rfl, hcs1, h1cu, h1rb⟩⟩⟩⟩
    refine (OTriTail.exists_pre fun φk => OTriTail.pure_pre fun hpk => ?_).mono_pre hpre_le
    obtain ⟨hk_le, hρ_lt24, hρ24, hρ25, hρ26, hφk, hcard_k⟩ := hpk
    have hk1 : 1 ≤ k := by omega
    have hρ26_eq : ρ 26 = 2 ^ Nat.clog 2 k - 1 := hρ26 hk1
    let ak : MSVAAttemptArg :=
      ⟨a.n, a.es, a.hloop, a.head, a.next, a.Δ, a.μ, a.κ, φk, a.fanCap, a.pathCap, a.maxCap⟩
    let c1Args : List ℕ :=
      [ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP, ptrs.curP,
       ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
       a.fanCap, a.pathCap, ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P,
       a.κ, a.Δ, ℓ, ptrs.randBufP, a.es.length, 2 ^ Nat.clog 2 k - 1]
    have hk_le_m : k ≤ a.es.length := by
      calc k = (G.uncolored φk).card := hcard_k.symm
        _ ≤ G.edges.card := Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
        _ = a.es.length := by simp [G, EdgeGraph.ofEdgeList]
    have hclog_k_w : Nat.clog 2 k ≤ w :=
      (Nat.clog_le_iff_le_pow (by omega)).mpr (by omega)
    have hcut_k_le : msvaIterCutoff a.es.length k ≤ a.maxCap :=
      le_trans (msvaIterCutoff_le_one a.es.length k hk1) hcut1_le
    have hev_col1 : EvalsArgsO isPriv w ρ (((colorOneEdgeSpec w).toOSpec Unit).pre ak c1Args () * 1)
        lemmaC4Col1Args c1Args := by
      intro stE _ _ hregE _ _ _
      have hget : ∀ i (hi : i < 24), ρ i = args[i]'(by simp [hargs]; omega) := fun i hi => by
        rw [hρ_lt24 i hi]; exact hargs_st i hi
      simp only [lemmaC4Col1Args, c1Args, WordRAM.evalArgsOut, Expr.evalOut, hregE, hρ24, hρ26_eq]
      rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
        hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega),
        hget 8 (by omega), hget 9 (by omega), hget 10 (by omega), hget 11 (by omega),
        hget 12 (by omega), hget 13 (by omega), hget 14 (by omega), hget 15 (by omega),
        hget 16 (by omega), hget 17 (by omega), hget 18 (by omega), hget 19 (by omega),
        hget 20 (by omega), hget 21 (by omega), hget 22 (by omega), hget 23 (by omega)]
      simp [hargs]
    have hcall := OTriTail.call (r := 27) (ds := ()) hcol1 Assn.zeroCredit_one hev_col1
    have htail_tri := lemmaC4Case2_tailStmt_otri (w := w) (p := p) isPriv (args := args)
      hk1 hk_le hk_le_m hcard_k hρ_lt24 hr4 hρ24 hρ26_eq hm2_lt hw6
    have hQ_zero : ∀ o ρ' ds', Assn.ZeroCredit
        (outcomePostO (fun ρ'' ds'' => ⨆ j, ⌜j < k⌝ * lemmaC4LoopInv a stRegs ptrs j ρ'' ds'')
          (fun u => lemmaC4Qloop w a args (.returned u)) o ρ' ds') := by
      intro o ρ' ds'; cases o with
      | normal =>
        exact Assn.zeroCredit_iSup fun j =>
          Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (lemmaC4LoopInv_zeroCredit a stRegs ptrs j ρ' ds')
      | returned u =>
        intro h' c' hP; obtain ⟨hfalse, _⟩ := Assn.pure_mul_apply.mp hP; cases hfalse
    have hcall_α_pos : 0 < 4 * (colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card : ℝ) +
        ((argsSize lemmaC4Col1Args + 1 : ℕ) : ℝ) := by
      have : 0 < colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card := by
        unfold colorOneEdgeWeight; omega
      positivity
    have hseq := OTriTail.seq_det_right hcall_α_pos hcall htail_tri hQ_zero fun v ρ' ds' h' c' hR => by
      obtain ⟨u, hu⟩ := (Assn.iSup_apply _ _ _).mp hR
      obtain ⟨⟨hno, _⟩, _⟩ := Assn.pure_mul_apply.mp hu
      cases hno
    have hα_le : (4 * (colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length
        ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card : ℝ) +
        ((argsSize lemmaC4Col1Args + 1 : ℕ) : ℝ)) + ((60 + 1 : ℕ) : ℝ) ≤ αClamped k := by
      have hcard_eq : ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored φk).card = k := hcard_k
      rw [hcard_eq]
      have hmin_eq : min k lam0 = k := Nat.min_eq_left hk_le
      dsimp only [αClamped, M_Δ]
      rw [hmin_eq]
      have hcost_nat := msvaAttemptCost_le_const_mul (m := a.es.length) (lam := k) hΔ1 hκ_le
      have hargs26 : argsSize lemmaC4Col1Args = 26 := rfl
      have hW_le : (colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length k : ℝ) + 25 ≤
          ((msvaAttemptPolyConst + 200 : ℕ) : ℝ) * (a.Δ : ℝ) ^ 16 *
            ((Nat.size ((2 * a.es.length) / k) + 2 : ℕ) : ℝ) := by
        rw [hfc_eq, hpc_eq]
        have h1 : colorOneEdgeWeight a.Δ a.κ ℓ a.Δ (2 * ℓ) a.es.length k + 25 ≤
            (msvaAttemptPolyConst + 200) * a.Δ ^ 16 * (Nat.size ((2 * a.es.length) / k) + 2) := by
          unfold colorOneEdgeWeight
          dsimp only [ℓ]
          have hΔ16 : 1 ≤ a.Δ ^ 16 := Nat.one_le_pow 16 a.Δ (by omega)
          have hS2 : 2 ≤ Nat.size ((2 * a.es.length) / k) + 2 := by omega
          have h200 : 200 * 1 * 2 ≤ 200 * a.Δ ^ 16 * (Nat.size ((2 * a.es.length) / k) + 2) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 200 hΔ16) hS2
          have hdist : (msvaAttemptPolyConst + 200) * a.Δ ^ 16 *
              (Nat.size ((2 * a.es.length) / k) + 2) =
              msvaAttemptPolyConst * a.Δ ^ 16 * (Nat.size ((2 * a.es.length) / k) + 2) +
              200 * a.Δ ^ 16 * (Nat.size ((2 * a.es.length) / k) + 2) := by ring
          omega
        exact_mod_cast h1
      have hsz_le := nat_size_div_add_two_le_real_log hΔ1 hk1
        (by dsimp only [lam0] at hk_le; dsimp only [G] at h2l; omega) hhand
      have hcoef : ((msvaAttemptPolyConst + 200 : ℕ) : ℝ) * (a.Δ : ℝ) ^ 16 *
          (12 * (a.Δ : ℝ) * Real.log ((a.n : ℝ) / (k : ℝ))) =
          (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp * Real.log ((a.n : ℝ) / (k : ℝ)) := by
        unfold lemmaC4UnitConst lemmaC4Exp; push_cast; ring
      have hcomb : (colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length k : ℝ) + 25 ≤
          (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp * Real.log ((a.n : ℝ) / (k : ℝ)) := by
        calc (colorOneEdgeWeight a.Δ a.κ ℓ a.fanCap a.pathCap a.es.length k : ℝ) + 25
            ≤ ((msvaAttemptPolyConst + 200 : ℕ) : ℝ) * (a.Δ : ℝ) ^ 16 *
                ((Nat.size ((2 * a.es.length) / k) + 2 : ℕ) : ℝ) := hW_le
          _ ≤ ((msvaAttemptPolyConst + 200 : ℕ) : ℝ) * (a.Δ : ℝ) ^ 16 *
                (12 * (a.Δ : ℝ) * Real.log ((a.n : ℝ) / (k : ℝ))) :=
              mul_le_mul_of_nonneg_left hsz_le (by positivity)
          _ = (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp *
                Real.log ((a.n : ℝ) / (k : ℝ)) := hcoef
      rw [hargs26]
      push_cast
      linarith
    refine (hseq.mono_bound hα_le le_rfl).mono_pre fun ρ' ds' h' c' hP => ?_
    obtain ⟨⟨rfl, rfl⟩, hCU_rb⟩ := Assn.pure_mul_apply.mp hP
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    rw [mul_one]
    dsimp only [Spec.toOSpec, colorOneEdgeSpec, msvaAttemptSpec]; simp only [Assn.iSup_apply]
    refine ⟨ptrs.eP, ptrs.headP, ptrs.nextP, ptrs.colP, ptrs.uncolP, ptrs.usedP, ptrs.curP,
      ptrs.inFanP, ptrs.visVP, ptrs.visEP, ptrs.stkMetaP, ptrs.stkFanP, ptrs.stkPathP,
      ptrs.candFP, ptrs.candPP, ptrs.state5P, ptrs.tmp3P, ptrs.out4P, ptrs.randBufP, ?_⟩
    obtain ⟨hCU, hR, cCU, cR, hdCR, rfl, hcsCR, hcu, hrb⟩ := hCU_rb
    refine ⟨hCU, hR, cCU, cR, hdCR, rfl, hcsCR, Assn.pure_mul_apply.mpr ⟨?_, hcu⟩, hrb⟩
    have hcard_k' : ((EdgeGraph.ofEdgeList ak.es ak.hloop).uncolored ak.φ).card = k := hcard_k
    refine ⟨by simp [c1Args, ak, hcard_k', ℓ], hinc, hφk, hdeg, hκ, hμ, hκ_le,
      by rw [hcard_k']; exact hk1, by rw [hcard_k']; exact hcut_k_le,
      by dsimp only [ak]; omega, by dsimp only [ak]; omega, by dsimp only [ak]; omega,
      hm2_lt, hκ_lt, hfc_lt, hpc_lt, hmax_lt, h2ℓw, hw6,
      hbell_w, by rw [hcard_k']; exact hclog_k_w, hrb_end⟩

private theorem lemmaC4Case2_mask_stages {w : ℕ} {p : Program} {nextPow2MaskP : ℕ}
    (isPriv : ℕ → Bool)
    (hmask : OMeets (Oracle.priv isPriv) w p nextPow2MaskP
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec Unit))
    {a : MSVAAttemptArg} {args : List ℕ} {stRegs : Regs} {ptrs : LemmaC4Ptrs}
    (hφ : (EdgeGraph.ofEdgeList a.es a.hloop).IsPartialColoring a.κ a.φ)
    (hlam0_pos : 0 < ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
    (h1lt : 1 < 2 ^ w) :
    let lam0 := ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
    OTriStages (Oracle.priv isPriv) w p (lemmaC4PAfterLam a stRegs ptrs)
      (.call 26 nextPow2MaskP [.reg 25])
      (outcomePostO (lemmaC4LoopInv a stRegs ptrs lam0)
        fun u => lemmaC4Qloop w a args (.returned u))
      0 Fin.elim0 Fin.elim0 (13 * Nat.clog 2 lam0 + 16 + 2) := by
  intro lam0
  have hmask_tri : OTri (Oracle.priv isPriv) w p
      (fun ρ ds => $ ((13 * Nat.clog 2 lam0 + 16 + 2 : ℕ) : ℤ) * lemmaC4PAfterLam a stRegs ptrs ρ ds)
      (.call 26 nextPow2MaskP [.reg 25])
      (outcomePostO (lemmaC4LoopInv a stRegs ptrs lam0)
        fun u => lemmaC4Qloop w a args (.returned u)) := by
    intro stM ⟨⟩ ωM hM hfM cM hpreM hdM hinM hokM hwM
    obtain ⟨⟨hρ_lt24, hρ24, hρ25⟩, hM_body⟩ :=
      Assn.pure_mul_apply.mp (Assn.credits_mul_apply.mp hpreM)
    have hρ25' : stM.regs 25 = lam0 := hρ25
    have hcM0 : cM - ((13 * Nat.clog 2 lam0 + 16 + 2 : ℕ) : ℤ) = 0 :=
      (Assn.zeroCredit_mul (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _))
        (Assn.zeroCredit_list _ _)) _ _ hM_body
    obtain ⟨mBody, hm_proc, hm_tri⟩ := hmask
    have hm_pre : (⌜(startState [lam0] stM.mem stM.pos).regs = argRegs [lam0] ∧ () = ()⌝ *
        (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec Unit).pre lam0 [lam0] ())
        Heap.empty (13 * Nat.clog 2 lam0 + 16) := by
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      dsimp only [Spec.toOSpec, Spec.withCost, nextPow2MaskSpec]
      rw [mul_comm]
      refine Assn.credits_mul_apply.mpr ?_
      simp only [Assn.pure_apply]
      exact ⟨⟨trivial, hlam0_pos, h1lt⟩, trivial, by omega⟩
    have hm_ok := hm_tri lam0 [lam0] () (startState [lam0] stM.mem stM.pos) () ωM Heap.empty
      (hM.union hfM) (13 * Nat.clog 2 lam0 + 16) hm_pre (Heap.disjoint_empty_left _)
      (by have he : Heap.empty.union (hM.union hfM) = hM.union hfM := by
            funext x; simp [Heap.union, Heap.empty]
          rw [he]; exact hinM)
      (Heap.addrOkO_empty isPriv w)
      (wordsOk_startState (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv; exact hρ25' ▸ hwM.1 25) hwM.2)
    obtain ⟨o_m, st_m, ⟨⟩, k_m, h_m, c_m, hrun_m, hq_m, hd_m, hin_m, _, hk_m⟩ := hm_ok
    obtain ⟨_, _, _, c_mg, _, _, hcs_m, hq_m1, hc_mg⟩ := hq_m
    obtain ⟨_, hq_m1'⟩ := Assn.pure_mul_apply.mp hq_m1
    obtain ⟨⟨_, ho_m⟩, _, hc_m1⟩ := Assn.pure_apply.mp hq_m1'
    let st_next : State := { st_m with regs := Function.update stM.regs 26 (2 ^ Nat.clog 2 lam0 - 1) }
    have hrun_call : RunsO (Oracle.priv isPriv) w p ωM (.call 26 nextPow2MaskP [.reg 25])
        stM () .normal st_next () (1 + k_m + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[lam0], mBody, o_m, st_m, k_m,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hρ25'], hm_proc, hrun_m, rfl,
        by simp [st_next, ho_m], rfl⟩
    refine ⟨.normal, st_next, (), 1 + k_m + 1, hM, 0, hrun_call, ?_, hdM,
      (Heap.in_union hd_m).mp hin_m |>.2, hokM, by have : (0 : ℤ) ≤ c_mg := hc_mg; omega⟩
    refine ⟨hM, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
      by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
    dsimp only [outcomePostO, lemmaC4LoopInv]; rw [Assn.iSup_apply]
    obtain ⟨hC, hR, cC, cR, hdCR, rfl, hcsCR, hcu, hrb⟩ := hM_body
    refine ⟨a.φ, ⟨hC, hR, cC, cR, hdCR, rfl, by omega, Assn.pure_mul_apply.mpr ⟨?_, hcu⟩, hrb⟩⟩
    exact ⟨le_rfl, fun i hi => by simp [st_next, show i ≠ 26 by omega, hρ_lt24 i hi],
      by simp [st_next, hρ24], by simp [st_next, hρ25'], fun _ => by simp [st_next], hφ, rfl⟩
  exact OTriStages.of_otri hmask_tri fun o ρ ds => by
    cases o with
    | normal => exact lemmaC4LoopInv_zeroCredit a stRegs ptrs lam0 ρ ds
    | returned u =>
      intro h' c' hP; obtain ⟨hfalse, _⟩ := Assn.pure_mul_apply.mp hP; cases hfalse

private theorem lemmaC4Case2_pref_stages {w : ℕ} {p : Program} {pow2ParamP : ℕ}
    (isPriv : ℕ → Bool)
    (hpow2 : OMeets (Oracle.priv isPriv) w p pow2ParamP
      (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit))
    {a : MSVAAttemptArg} {args : List ℕ} {stRegs : Regs} {ptrs : LemmaC4Ptrs}
    (hr21 : stRegs 21 = a.Δ) (hr4 : stRegs 4 = ptrs.uncolP)
    (h2par_lt : 2 * msvaParam a.Δ < 2 ^ w)
    (h35840 : 35840 < 2 ^ w) :
    OTriStages (Oracle.priv isPriv) w p (lemmaC4PStart a stRegs ptrs)
      (.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4)))
      (outcomePostO (lemmaC4PAfterLam a stRegs ptrs)
        fun u => lemmaC4Qloop w a args (.returned u))
      0 Fin.elim0 Fin.elim0 (13 * msvaPow2Log a.Δ + 120 + 10) := by
  set G := EdgeGraph.ofEdgeList a.es a.hloop
  set lam0 := (G.uncolored a.φ).card
  set ℓ := msvaPow2Param a.Δ
  obtain ⟨p2Body, hp2_proc, hp2_tri⟩ := hpow2
  have hpref_tri : OTri (Oracle.priv isPriv) w p
      (fun ρ ds => $ ((13 * msvaPow2Log a.Δ + 120 + 10 : ℕ) : ℤ) * lemmaC4PStart a stRegs ptrs ρ ds)
      (.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4)))
      (outcomePostO (lemmaC4PAfterLam a stRegs ptrs)
        fun u => lemmaC4Qloop w a args (.returned u)) := by
    intro stS ⟨⟩ ωS hS hfS cS hpreS hdS hinS hokS hwS
    obtain ⟨hregS, hS_body⟩ := Assn.pure_mul_apply.mp (Assn.credits_mul_apply.mp hpreS)
    have hcS0 : cS - ((13 * msvaPow2Log a.Δ + 120 + 10 : ℕ) : ℤ) = 0 :=
      (Assn.zeroCredit_mul (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _))
        (Assn.zeroCredit_list _ _)) _ _ hS_body
    have hp2_pre : (⌜(startState [a.Δ] stS.mem stS.pos).regs = argRegs [a.Δ] ∧ () = ()⌝ *
        (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit).pre a.Δ [a.Δ] ())
        Heap.empty (13 * msvaPow2Log a.Δ + 120) := by
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      dsimp only [Spec.toOSpec, Spec.withCost, msvaPow2ParamSpec]
      rw [mul_comm]
      refine Assn.credits_mul_apply.mpr ?_
      simp only [Assn.pure_apply]
      exact ⟨⟨trivial, h2par_lt, h35840⟩, trivial, by omega⟩
    have hp2_ok := hp2_tri a.Δ [a.Δ] () (startState [a.Δ] stS.mem stS.pos) () ωS Heap.empty
      (hS.union hfS) (13 * msvaPow2Log a.Δ + 120) hp2_pre (Heap.disjoint_empty_left _)
      (by have he : Heap.empty.union (hS.union hfS) = hS.union hfS := by
            funext x; simp [Heap.union, Heap.empty]
          rw [he]; exact hinS)
      (Heap.addrOkO_empty isPriv w)
      (wordsOk_startState (fun v hv => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; subst hv
        exact (hregS ▸ hr21) ▸ hwS.1 21) hwS.2)
    obtain ⟨o_p2, st_p2, ⟨⟩, k_p2, h_p2, c_p2, hrun_p2, hq_p2, hd_p2, hin_p2, _, hk_p2⟩ := hp2_ok
    obtain ⟨_, _, _, c_p2g, _, _, hcs_p2, hq_p21, hc_p2g⟩ := hq_p2
    obtain ⟨_, hq_p21'⟩ := Assn.pure_mul_apply.mp hq_p21
    obtain ⟨⟨_, ho_p2⟩, _, hc_p21⟩ := Assn.pure_apply.mp hq_p21'
    have hmem_p2 : (hS.union hfS).In st_p2.mem := (Heap.in_union hd_p2).mp hin_p2 |>.2
    let st1 : State := { st_p2 with regs := Function.update stS.regs 24 ℓ }
    have hrun1 : RunsO (Oracle.priv isPriv) w p ωS (.call 24 pow2ParamP [.reg 21])
        stS () .normal st1 () (1 + k_p2 + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[a.Δ], p2Body, o_p2, st_p2, k_p2,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hregS, hr21], hp2_proc, hrun_p2, rfl,
        by simp [st1, ho_p2, ℓ], rfl⟩
    have huncol_u1 : st1.mem ptrs.uncolP = lam0 ∧ isPriv ptrs.uncolP = false := by
      obtain ⟨hCU, hR, _, _, hdCR, rfl, _, hcu, _⟩ := hS_body
      obtain ⟨hC, hU, _, _, hdCU, rfl, _, _, hUn⟩ := hcu
      rw [idxSet_eq, Assn.iSup_apply] at hUn
      obtain ⟨l, hl⟩ := hUn
      obtain ⟨hl_fin, hl_list⟩ := Assn.pure_mul_apply.mp hl
      rw [idxSetList_eq, Assn.iSup_apply] at hl_list
      obtain ⟨elems, hl1⟩ := hl_list
      rw [Assn.iSup_apply] at hl1
      obtain ⟨posArr, hl2⟩ := hl1
      rw [mul_assoc, mul_assoc, mul_assoc] at hl2
      obtain ⟨hI, hrest⟩ := Assn.pure_mul_apply.mp hl2
      obtain ⟨h_u0, _, _, _, hd_u0, rfl, _, hu0, _⟩ := hrest
      obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hu0
      have hin0 : (Heap.single ptrs.uncolP l.length).In st1.mem :=
        (Heap.in_union hd_u0).mp ((Heap.in_union hdCU).mp ((Heap.in_union hdCR).mp
          ((Heap.in_union hdS).mp hmem_p2).1).1).2 |>.1
      have hv := hin0 ptrs.uncolP l.length (by simp [Heap.single])
      have hnp := ((Heap.addrOkO_union.mp (Heap.addrOkO_union.mp (Heap.addrOkO_union.mp hokS).1).2).1
        ptrs.uncolP l.length (by simp [Heap.single])).2
      have hlen : l.length = lam0 := by
        have h1 := Finset.card_image_of_injective (G.uncolored a.φ) Fin.val_injective
        rw [← hl_fin, List.toFinset_card_of_nodup hI.nodup] at h1
        exact h1
      exact ⟨by rw [← hlen]; exact hv, hnp⟩
    let st2 : State := { st1 with regs := Function.update st1.regs 25 lam0 }
    have hrun2 : RunsO (Oracle.priv isPriv) w p ωS (.assign 25 (.load (.reg 4))) st1 () .normal st2 () 3 :=
      runsO_assign_iff.mpr ⟨lam0, by simp [Expr.evalOut, st1, hregS, hr4, huncol_u1.2]; exact huncol_u1.1,
        rfl, rfl, rfl, rfl⟩
    have hrun12 : RunsO (Oracle.priv isPriv) w p ωS
        (.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4)))
        stS () .normal st2 () (1 + k_p2 + 1 + 3 + 1) :=
      runsO_seq_iff.mpr (Or.inr ⟨st1, (), 1 + k_p2 + 1, 3, hrun1, hrun2, rfl⟩)
    refine ⟨.normal, st2, (), 1 + k_p2 + 1 + 3 + 1, hS, 0, hrun12, ?_, hdS, hmem_p2, hokS,
      by have : (0 : ℤ) ≤ c_p2g := hc_p2g; omega⟩
    refine ⟨hS, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
      by funext x; simp [Heap.union, Heap.empty], rfl, ?_, le_rfl⟩
    dsimp only [outcomePostO, lemmaC4PAfterLam]
    refine Assn.pure_mul_apply.mpr ⟨⟨fun i hi => by
        simp [st2, st1, show i ≠ 24 by omega, show i ≠ 25 by omega, hregS],
      by simp [st2, st1, ℓ], by simp [st2, lam0, G]⟩, hcS0 ▸ hS_body⟩
  exact OTriStages.of_otri hpref_tri fun o ρ _ => by
    cases o with
    | normal =>
      dsimp only [outcomePostO, lemmaC4PAfterLam]
      exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _))
          (Assn.zeroCredit_list _ _))
    | returned u =>
      intro h' c' hP; obtain ⟨hfalse, _⟩ := Assn.pure_mul_apply.mp hP; cases hfalse

private theorem lemmaC4Case2_ret_stages {w : ℕ} {p : Program}
    (isPriv : ℕ → Bool) {a : MSVAAttemptArg} {args : List ℕ} (hw6 : 6 < 2 ^ w) :
    OTriStages (Oracle.priv isPriv) w p (lemmaC4Qloop w a args .normal) (.ret (.const 0))
      (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) 0 Fin.elim0 Fin.elim0 2 := by
  have hret_tri : OTri (Oracle.priv isPriv) w p
      (fun ρ ds => $ (2 : ℤ) * lemmaC4Qloop w a args .normal ρ ds)
      (.ret (.const 0)) (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) := by
    intro stR ⟨⟩ ωR hR hfR cR hpreR hdR hinR hokR _
    obtain ⟨_, hpostR⟩ := Assn.pure_mul_apply.mp (Assn.credits_mul_apply.mp hpreR)
    have hcR0 : cR - 2 = 0 := lemmaC4Case2Spec_post_zeroCredit w a args 0 _ _ hpostR
    refine ⟨.returned 0, stR, (), 2, hR, 0,
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, show 0 < 2 ^ w by omega], rfl, rfl, rfl, rfl⟩,
      ⟨hR, Heap.empty, 0, 0, Heap.disjoint_empty_right _,
        by funext x; simp [Heap.union, Heap.empty], rfl, hcR0 ▸ hpostR, le_rfl⟩,
      hdR, hinR, hokR, by omega⟩
  exact OTriStages.of_otri hret_tri fun o _ _ => lemmaC4Case2Spec_post_zeroCredit w a args o.value

private theorem lemmaC4Case2_costOfO_assoc {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (isPriv : ℕ → Bool) (Qpost : Outcome → Regs → Unit → Assn)
    (st : State) (hf : Heap) (ω : Nat → Bool) :
    costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
        Qpost st () hf ω =
    costOfO (Oracle.priv isPriv) w p
      ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
        (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
          .ret (.const 0)))
      Qpost st () hf ω := by
  have hiff : ∀ k, OEndsAt (Oracle.priv isPriv) w p ω
        (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP) Qpost st () hf k ↔
      OEndsAt (Oracle.priv isPriv) w p ω
        ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
          (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
            .ret (.const 0)))
        Qpost st () hf k := by
    intro k
    constructor
    · rintro ⟨o, st', ⟨⟩, h', hrun, hq, hd', hin', hok'⟩
      unfold lemmaC4Case2Prog at hrun
      rcases runsO_seq_iff.mp hrun with ⟨v, c₁, h1, rfl, rfl⟩ | ⟨st1, ⟨⟩, c₁, c₂₃, h1, h23, rfl⟩
      · exfalso; obtain ⟨_, _, _, _, _, _, _, _, hno, _, _⟩ := (runsO_call_proc_iff rfl).mp h1; cases hno
      · rcases runsO_seq_iff.mp h23 with ⟨v, c₂, h2, rfl, rfl⟩ | ⟨st2, ⟨⟩, c₂, c₃, h2, h3, rfl⟩
        · exact ⟨.returned v, st', (), h',
            runsO_seq_iff.mpr (Or.inl ⟨v, c₁ + c₂ + 1, runsO_seq_iff.mpr (Or.inr ⟨st1, (), c₁, c₂, h1, h2, rfl⟩), rfl, by omega⟩),
            hq, hd', hin', hok'⟩
        · exact ⟨o, st', (), h',
            runsO_seq_iff.mpr (Or.inr ⟨st2, (), c₁ + c₂ + 1, c₃,
              runsO_seq_iff.mpr (Or.inr ⟨st1, (), c₁, c₂, h1, h2, rfl⟩), h3, by omega⟩),
            hq, hd', hin', hok'⟩
    · rintro ⟨o, st', ⟨⟩, h', hrun, hq, hd', hin', hok'⟩
      unfold lemmaC4Case2Prog
      rcases runsO_seq_iff.mp hrun with ⟨v, c₁₂, h12, rfl, rfl⟩ | ⟨st2, ⟨⟩, c₁₂, c₃, h12, h3, rfl⟩
      · rcases runsO_seq_iff.mp h12 with ⟨v', c₁, h1, hv, rfl⟩ | ⟨st1, ⟨⟩, c₁, c₂, h1, h2, rfl⟩
        · exfalso; obtain ⟨_, _, _, _, _, _, _, _, hno, _, _⟩ := (runsO_call_proc_iff rfl).mp h1; cases hno
        · exact ⟨.returned v, st', (), h',
            runsO_seq_iff.mpr (Or.inr ⟨st1, (), c₁, c₂ + 1, h1,
              runsO_seq_iff.mpr (Or.inl ⟨v, c₂, h2, rfl, rfl⟩), by omega⟩),
            hq, hd', hin', hok'⟩
      · rcases runsO_seq_iff.mp h12 with ⟨v, c₁, h1, hno, _⟩ | ⟨st1, ⟨⟩, c₁, c₂, h1, h2, rfl⟩
        · cases hno
        · exact ⟨o, st', (), h',
            runsO_seq_iff.mpr (Or.inr ⟨st1, (), c₁, c₂ + c₃ + 1, h1,
              runsO_seq_iff.mpr (Or.inr ⟨st2, (), c₂, c₃, h2, h3, rfl⟩), by omega⟩),
            hq, hd', hin', hok'⟩
  by_cases hfin : ∃ k, OEndsAt (Oracle.priv isPriv) w p ω
      (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP) Qpost st () hf k
  · obtain ⟨k, hk⟩ := hfin
    rw [costOfO_eq_nat_iff.mpr hk, costOfO_eq_nat_iff.mpr ((hiff k).mp hk)]
  · have hfin2 : ¬ ∃ k, OEndsAt (Oracle.priv isPriv) w p ω
        ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
          (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
            .ret (.const 0)))
        Qpost st () hf k := fun ⟨k, hk⟩ => hfin ⟨k, (hiff k).mpr hk⟩
    have h1 : costOfO (Oracle.priv isPriv) w p
        (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP) Qpost st () hf ω = ⊤ := by
      by_contra hne; exact hfin (costOfO_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))
    have h2 : costOfO (Oracle.priv isPriv) w p
        ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
          (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
            .ret (.const 0)))
        Qpost st () hf ω = ⊤ := by
      by_contra hne; exact hfin2 (costOfO_lt_top_iff.mp (lt_top_iff_ne_top.mpr hne))
    rw [h1, h2]

private theorem lemmaC4Case2_exp_bound {a : MSVAAttemptArg} {d : ℕ} {C_lam : ℝ}
    [NeZero ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card]
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ)) :
    let lam0 := ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card
    let M_Δ : ℝ := (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp
    let αClamped : ℕ → ℝ := fun k => M_Δ * (4 * Real.log ((a.n : ℝ) / ((min k lam0 : ℕ) : ℝ)))
    let t_ex : ℝ := (2 * appcExpectConst lemmaC4Exp C_lam + 32 * (d : ℝ)) *
      (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ)
    (∑ i : Fin lam0, αClamped (lam0 - i.val)) ≤
      appcExpectConst lemmaC4Exp C_lam * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ) ∧
    Real.exp
      (-(Finset.univ.inf' Finset.univ_nonempty fun i : Fin lam0 =>
          1 / (2 * αClamped (lam0 - i.val))) *
        (t_ex - 2 * ∑ i : Fin lam0, αClamped (lam0 - i.val) / 1)) ≤
      ((a.n : ℝ) ^ d)⁻¹ := by
  intro lam0 M_Δ αClamped t_ex
  have hMΔ_pos : 0 < M_Δ := by
    dsimp only [M_Δ]; unfold lemmaC4UnitConst msvaAttemptPolyConst; positivity
  set S_log : ℝ := ∑ i : Fin lam0, 4 * Real.log ((a.n : ℝ) / ((lam0 - i.val : ℕ) : ℝ))
  have hS_log_le : S_log ≤ appcExpectConst lemmaC4Exp C_lam * ((a.es.length : ℝ) / (a.Δ : ℝ) ^ lemmaC4Exp) :=
    sum_alpha_le_const_mul (by omega) hnm hΔ2 (by unfold lemmaC4Exp; omega) hC hl_le hLam_le_n
  have hsum_α_eq : ∑ i : Fin lam0, αClamped (lam0 - i.val) = M_Δ * S_log := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmin : min (lam0 - i.val) lam0 = lam0 - i.val := Nat.min_eq_left (by omega)
    dsimp only [αClamped]; rw [hmin]
  have hsum_α_le : ∑ i : Fin lam0, αClamped (lam0 - i.val) ≤
      appcExpectConst lemmaC4Exp C_lam * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ) := by
    rw [hsum_α_eq]
    have hΔc_pos : (0 : ℝ) < (a.Δ : ℝ) ^ lemmaC4Exp := pow_pos (by positivity) _
    calc M_Δ * S_log
        ≤ M_Δ * (appcExpectConst lemmaC4Exp C_lam * ((a.es.length : ℝ) / (a.Δ : ℝ) ^ lemmaC4Exp)) :=
          mul_le_mul_of_nonneg_left hS_log_le hMΔ_pos.le
      _ = appcExpectConst lemmaC4Exp C_lam * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ) := by
          dsimp only [M_Δ]; field_simp [hΔc_pos.ne']
  refine ⟨hsum_α_le, ?_⟩
  have hlogn_pos : 0 < Real.log (a.n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a.n))
  have hinf_ge : 1 / (8 * M_Δ * Real.log (a.n : ℝ)) ≤
      Finset.univ.inf' Finset.univ_nonempty fun i : Fin lam0 =>
        1 / (2 * αClamped (lam0 - i.val)) := by
    rw [Finset.le_inf'_iff]
    intro i _
    have hmin : min (lam0 - i.val) lam0 = lam0 - i.val := Nat.min_eq_left (by omega)
    dsimp only [αClamped]; rw [hmin]
    have hlog_le : Real.log ((a.n : ℝ) / ((lam0 - i.val : ℕ) : ℝ)) ≤ Real.log (a.n : ℝ) :=
      Real.log_le_log (div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega)))
        (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ lam0 - i.val)))
    have hge := (alpha_ge_one_of_two_mul_le (n := a.n) (l := lam0) (i := lam0 - i.val)
      (by omega) (by omega) h2l).2
    have hpos_i : 0 < 2 * (M_Δ * (4 * Real.log ((a.n : ℝ) / ((lam0 - i.val : ℕ) : ℝ)))) := by
      positivity
    refine one_div_le_one_div_of_le hpos_i ?_
    nlinarith
  have hrem_ge : 32 * (d : ℝ) * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ) ≤
      t_ex - 2 * ∑ i : Fin lam0, αClamped (lam0 - i.val) / 1 := by
    simp only [div_one]; dsimp only [t_ex]; linarith
  have hprod_ge : 32 * (d : ℝ) * (a.es.length : ℝ) /
      (8 * (a.Δ : ℝ) ^ lemmaC4Exp * Real.log (a.n : ℝ)) ≤
      (Finset.univ.inf' Finset.univ_nonempty fun i : Fin lam0 =>
        1 / (2 * αClamped (lam0 - i.val))) *
      (t_ex - 2 * ∑ i : Fin lam0, αClamped (lam0 - i.val) / 1) := by
    have hC_pos : (0 : ℝ) < (lemmaC4UnitConst : ℝ) := by
      unfold lemmaC4UnitConst msvaAttemptPolyConst; positivity
    have h1 : (1 / (8 * M_Δ * Real.log (a.n : ℝ))) *
        (32 * (d : ℝ) * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ)) ≤
        (Finset.univ.inf' Finset.univ_nonempty fun i : Fin lam0 =>
          1 / (2 * αClamped (lam0 - i.val))) *
        (t_ex - 2 * ∑ i : Fin lam0, αClamped (lam0 - i.val) / 1) :=
      mul_le_mul hinf_ge hrem_ge (by positivity) (le_trans (by positivity) hinf_ge)
    have h2 : (1 / (8 * M_Δ * Real.log (a.n : ℝ))) *
        (32 * (d : ℝ) * (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ)) =
        32 * (d : ℝ) * (a.es.length : ℝ) /
          (8 * (a.Δ : ℝ) ^ lemmaC4Exp * Real.log (a.n : ℝ)) := by
      dsimp only [M_Δ]
      have hΔc_pos : (0 : ℝ) < (a.Δ : ℝ) ^ lemmaC4Exp := pow_pos (by positivity) _
      field_simp [hC_pos.ne', hΔc_pos.ne', hlogn_pos.ne']
    linarith
  have hexp1 : Real.exp
      (-(Finset.univ.inf' Finset.univ_nonempty fun i : Fin lam0 =>
          1 / (2 * αClamped (lam0 - i.val))) *
        (t_ex - 2 * ∑ i : Fin lam0, αClamped (lam0 - i.val) / 1)) ≤
      Real.exp (-(32 * (d : ℝ) * (a.es.length : ℝ) /
        (8 * (a.Δ : ℝ) ^ lemmaC4Exp * Real.log (a.n : ℝ)))) :=
    Real.exp_le_exp.mpr (by linarith)
  exact le_trans hexp1 (exp_neg_case2_le_inv_pow hn hnm (by omega) hcase2 le_rfl)

private theorem lemmaC4Case2Prog_tailO {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (isPriv : ℕ → Bool)
    (hpow2 : OMeets (Oracle.priv isPriv) w p pow2ParamP
      (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit))
    (hmask : OMeets (Oracle.priv isPriv) w p nextPow2MaskP
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec Unit))
    (hcol1 : OMeetsTail (Oracle.priv isPriv) w p colorOneEdgeP ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  classical
  set G := EdgeGraph.ofEdgeList a.es a.hloop
  set lam0 := (G.uncolored a.φ).card
  set M_Δ : ℝ := (lemmaC4UnitConst : ℝ) * (a.Δ : ℝ) ^ lemmaC4Exp
  obtain ⟨hregs, hpre0⟩ := Assn.pure_mul_apply.mp hPre
  dsimp only [lemmaC4Case2Spec] at hpre0
  simp only [Assn.iSup_apply] at hpre0
  obtain ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, hpre1⟩ := hpre0
  let ptrs : LemmaC4Ptrs :=
    ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
     stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP⟩
  obtain ⟨hMain, h_rb, cMain, c_rb, hd_mrb, rfl, hcs_mrb, hpreMain, hrb_list⟩ := hpre1
  obtain ⟨hpure, hCoreUn⟩ := Assn.pure_mul_apply.mp hpreMain
  obtain ⟨hargs, hinc, hφ, hdeg, hκ, hμ, hκ_le, hΔ1, hfc_eq, hpc_eq, hcut1_le,
    hm2_lt, hκ_lt, hfc_lt, hpc_lt, hmax_lt, h2par_lt, h35840, h2ℓw, hw6, hbell_w, hrb_end⟩ := hpure
  have hc_rb0 : c_rb = 0 := Assn.zeroCredit_list _ _ _ _ hrb_list
  have hc_m0 : cMain = 0 :=
    (Assn.zeroCredit_mul zeroCredit_msvaAttemptCore (zeroCredit_idxSet _ _ _)) _ _ hCoreUn
  have hc0 : c = 0 := by omega
  subst hc0
  have h1lt : 1 < 2 ^ w := by omega
  have hm_pos : 1 ≤ a.es.length := by omega
  have hargs_st : ∀ i (hi : i < 24), st.regs i = args[i]'(by simp [hargs]; omega) := fun i hi => by
    rw [hregs]; simp [argRegs, show i < args.length by simp [hargs]; omega]
  have hr21 : st.regs 21 = a.Δ := by rw [hargs_st 21 (by omega)]; simp [hargs]
  have hr4 : st.regs 4 = uncolP := by rw [hargs_st 4 (by omega)]; simp [hargs]
  have hpref_cost := lemmaC4Case2_pref_cost hn hnm hΔ2 hcase2
  rcases Nat.eq_zero_or_pos lam0 with hlam0 | hlam0_pos
  · exact lemmaC4Case2_lam0_zero isPriv hpow2 (ptrs := ptrs) hC hlam0 hargs hφ h2par_lt h35840
      hm_pos hpref_cost hr21 hr4 hd_mrb (hc_m0 ▸ hCoreUn) (hc_rb0 ▸ hrb_list) hd hin hok hw
  have : NeZero lam0 := ⟨by omega⟩
  let Qpost : Outcome → Regs → Unit → Assn := fun o _ _ => (lemmaC4Case2Spec w).post a args o.value
  let αClamped : ℕ → ℝ := fun k => M_Δ * (4 * Real.log ((a.n : ℝ) / ((min k lam0 : ℕ) : ℝ)))
  have hMΔ_pos : 0 < M_Δ := by
    dsimp only [M_Δ]; unfold lemmaC4UnitConst msvaAttemptPolyConst; positivity
  have hαC_pos : ∀ k, 1 ≤ k → 0 < αClamped k := fun k hk => by
    have hge := (alpha_ge_one_of_two_mul_le (n := a.n) (l := lam0) (i := min k lam0)
      (by omega) (Nat.min_le_right k lam0) h2l).2
    dsimp only [αClamped]; positivity
  have hI_step := lemmaC4Case2_loopStep isPriv hcol1 (stRegs := st.regs) (ptrs := ptrs)
    hhand h2l hargs hargs_st hr4 hinc hdeg hκ hμ hκ_le hΔ1 hfc_eq hpc_eq hcut1_le
    hm2_lt hκ_lt hfc_lt hpc_lt hmax_lt h2ℓw hw6 hbell_w hrb_end
  have hloop_stages : OTriStages (Oracle.priv isPriv) w p
      (lemmaC4LoopInv a st.regs ptrs lam0) (lemmaC4LoopStmt colorOneEdgeP) (lemmaC4Qloop w a args)
      lam0 (fun i : Fin lam0 => αClamped (lam0 - i.val)) (fun _ => 1)
      ((lam0 + 1) * ((Expr.reg 25).size + 1)) :=
    OTriStages.loop_nat (lemmaC4LoopInv a st.regs ptrs) hαC_pos (fun _ _ => zero_lt_one) hI_step lam0
  have hmask_stages := lemmaC4Case2_mask_stages isPriv hmask (args := args)
    (stRegs := st.regs) (ptrs := ptrs) hφ hlam0_pos h1lt
  have hifBody_stages := OTriStages.seq (fun i => hαC_pos (lam0 - i.val) (by omega))
    hmask_stages hloop_stages (fun _ _ _ => Assn.le_mul_gc _)
  have hif_stages : OTriStages (Oracle.priv isPriv) w p (lemmaC4PAfterLam a st.regs ptrs)
      (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop)
      (lemmaC4Qloop w a args) (0 + lam0)
      (Fin.append Fin.elim0 fun i : Fin lam0 => αClamped (lam0 - i.val))
      (Fin.append Fin.elim0 fun _ : Fin lam0 => (1 : ℝ))
      ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
        (Expr.reg 25).size + 1) :=
    OTriStages.cond (v := lam0)
      (fun ρ _ stE _ _ hregE hP _ _ => by
        obtain ⟨_, _, _, _, _, _, _, hP1, _⟩ := hP
        obtain ⟨⟨_, _, h25⟩, _⟩ := Assn.pure_mul_apply.mp hP1
        simp [Expr.evalOut, hregE, h25, lam0, G])
      (fun _ => hifBody_stages)
      (fun h0 => absurd h0 (by omega))
  have hpref_stages := lemmaC4Case2_pref_stages isPriv hpow2 (args := args)
    (stRegs := st.regs) (ptrs := ptrs) hr21 hr4 h2par_lt h35840
  have hret_stages := lemmaC4Case2_ret_stages (p := p) isPriv (a := a) (args := args) hw6
  have hif_ret := OTriStages.seq (k₂ := 0) (fun i => Fin.elim0 i) hif_stages hret_stages
    fun v ρ _ h' c' hQ => by obtain ⟨hno, _⟩ := Assn.pure_mul_apply.mp hQ; cases hno
  have hall_stages := OTriStages.seq
    (α₂ := Fin.append (Fin.append Fin.elim0 fun i : Fin lam0 => αClamped (lam0 - i.val)) Fin.elim0)
    (fun i => by
      have hi : i.val < lam0 := by omega
      have h1 : Fin.append (Fin.append Fin.elim0 fun j : Fin lam0 => αClamped (lam0 - j.val)) Fin.elim0 i =
          αClamped (lam0 - i.val) := by
        simp [Fin.append, Fin.addCases]; omega
      rw [h1]; exact hαC_pos (lam0 - i.val) (by omega))
    hpref_stages hif_ret
    fun v ρ _ h' c' hQ => by obtain ⟨hno, _⟩ := Assn.pure_mul_apply.mp hQ; cases hno
  have hk_cast : 0 + (0 + lam0 + 0) = lam0 := by omega
  have hP_start_holds : lemmaC4PStart a st.regs ptrs st.regs () (hMain.union h_rb) 0 :=
    Assn.pure_mul_apply.mpr ⟨rfl, ⟨hMain, h_rb, 0, 0, hd_mrb, rfl, rfl, hc_m0 ▸ hCoreUn, hc_rb0 ▸ hrb_list⟩⟩
  obtain ⟨W0⟩ := hall_stages st () (hMain.union h_rb) hf 0 le_rfl hP_start_holds hd hin hok hw
  have W : OStageWitness (Oracle.priv isPriv) w p
      ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
        (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
          .ret (.const 0)))
      Qpost st () hf lam0 (fun i : Fin lam0 => αClamped (lam0 - i.val)) (fun _ => 1)
      ((13 * msvaPow2Log a.Δ + 120 + 10) +
        ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
          (Expr.reg 25).size + 1 + 2 + 1) + 1) :=
    W0.cast hk_cast
      (fun i => by simp [Fin.append, Fin.addCases, Fin.cast])
      (fun i => by simp [Fin.append, Fin.addCases, Fin.cast])
      rfl
  set t_ex : ℝ := (2 * appcExpectConst lemmaC4Exp C_lam + 32 * (d : ℝ)) *
    (lemmaC4UnitConst : ℝ) * (a.es.length : ℝ)
  have hprop := W.prop_10_3 (fun i => hαC_pos (lam0 - i.val) (by omega)) (fun _ => zero_lt_one) t_ex
  obtain ⟨hsum_α_le, hexp_le⟩ :=
    lemmaC4Case2_exp_bound (d := d) hn hnm hΔ2 hC h2l hl_le hLam_le_n hcase2
  have hD_le : (((13 * msvaPow2Log a.Δ + 120 + 10) +
      ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
        (Expr.reg 25).size + 1 + 2 + 1) + 1 : ℕ) : ℝ) ≤ 4000 * (a.es.length : ℝ) := by
    have hlam_le_m : lam0 ≤ a.es.length := by
      calc lam0 = (G.uncolored a.φ).card := rfl
        _ ≤ G.edges.card := Finset.card_le_card fun e he => (EdgeGraph.mem_uncolored.mp he).1
        _ = a.es.length := by simp [G, EdgeGraph.ofEdgeList]
    have hreg_sz : (Expr.reg 25).size = 1 := rfl
    have hpref_cost' : 13 * msvaPow2Log a.Δ + 120 + (13 * Nat.clog 2 lam0 + 16) + 50 ≤
        2000 * a.es.length := hpref_cost
    have hnat : (13 * msvaPow2Log a.Δ + 120 + 10) +
        ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
          (Expr.reg 25).size + 1 + 2 + 1) + 1 ≤ 4000 * a.es.length := by
      rw [hreg_sz]; omega
    exact_mod_cast hnat
  have hthresh_le : (∑ i : Fin lam0, αClamped (lam0 - i.val)) +
      (((13 * msvaPow2Log a.Δ + 120 + 10) +
        ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
          (Expr.reg 25).size + 1 + 2 + 1) + 1 : ℕ) : ℝ) + t_ex ≤
      lemmaC4TimeConst d C_lam * (a.es.length : ℝ) := by
    dsimp only [t_ex, lemmaC4TimeConst]
    linarith
  have hsub_ev : {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          Qpost st () hf ω} ⊆
      {ω | ENNReal.ofReal ((∑ i : Fin lam0, αClamped (lam0 - i.val)) +
        (((13 * msvaPow2Log a.Δ + 120 + 10) +
          ((13 * Nat.clog 2 lam0 + 16 + 2 + (lam0 + 1) * ((Expr.reg 25).size + 1) + 1) +
            (Expr.reg 25).size + 1 + 2 + 1) + 1 : ℕ) : ℝ) + t_ex) ≤
        costOfO (Oracle.priv isPriv) w p ((.call 24 pow2ParamP [.reg 21] ;; .assign 25 (.load (.reg 4))) ;;
          (.cond (.reg 25) (.call 26 nextPow2MaskP [.reg 25] ;; lemmaC4LoopStmt colorOneEdgeP) .nop ;;
            .ret (.const 0)))
          Qpost st () hf ω} := fun ω hω => by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← lemmaC4Case2_costOfO_assoc isPriv Qpost st hf ω]
    exact le_trans (ENNReal.ofReal_le_ofReal hthresh_le) hω
  exact le_trans (measure_mono hsub_ev) (le_trans hprop (ENNReal.ofReal_le_ofReal hexp_le))

/-- **Private-region-parametric Lemma C.4, Case 2 on WordRAM programs (loopless multigraphs,
`κ ≤ 2 * Δ`)**: holds for every private memory region `isPriv : ℕ → Bool` under
`Oracle.priv isPriv`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (instead of `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`, for which
`X_i ≥ (1 + δ) α_i` would only give `ℓ_i ≥ 1 + δ` rather than `ℓ_i ≥ 4 (1 + δ)`), and assumes
no isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem lemmaC4Case2Prog_tailPriv {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (hpow2 : MeetsPriv w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ =>
      13 * msvaPow2Log Δ + 120))
    (hmask : MeetsPriv w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ =>
      13 * Nat.clog 2 k + 16))
    (hcol1 : ∀ isPriv, OMeetsTail (Oracle.priv isPriv) w p colorOneEdgeP ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1))
    (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) :=
  lemmaC4Case2Prog_tailO isPriv (hpow2 isPriv) (hmask isPriv) (hcol1 isPriv)
    hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin hok hw

/-- **Private-region-parametric Lemma C.4, Case 2 (simple-graph specialization)**.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem lemmaC4Case2Prog_tailPriv_simple {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (hpow2 : MeetsPriv w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ =>
      13 * msvaPow2Log Δ + 120))
    (hmask : MeetsPriv w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ =>
      13 * Nat.clog 2 k + 16))
    (hcol1 : ∀ isPriv, OMeetsTail (Oracle.priv isPriv) w p colorOneEdgeP ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1))
    (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO (Oracle.priv isPriv) w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) :=
  lemmaC4Case2Prog_tailPriv hpow2 hmask hcol1 isPriv hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n
    hcase2 hc hPre hd hin hok hw

/-- **Arbitrary-oracle transfer of Lemma C.4, Case 2 (`lemmaC4Case2Prog_tailOracle`)**:
lifts `lemmaC4Case2Prog_tailPriv` directly to any oracle `O : Oracle σ` (such as the dictionary
oracle) whenever `lemmaC4Case2Prog` reaches no oracle procedure of `O`, preserving the oracle
state `ds' = ds`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem lemmaC4Case2Prog_tailOracle {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (hpow2 : MeetsPriv w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ =>
      13 * msvaPow2Log Δ + 120))
    (hmask : MeetsPriv w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ =>
      13 * Nat.clog 2 k + 16))
    (hcol1 : ∀ isPriv, OMeetsTail (Oracle.priv isPriv) w p colorOneEdgeP ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1))
    (hall : (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP).AllCalls p
      (fun g => O.call g = none))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w)
    (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOfO O w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ ds' => ⌜ds' = ds⌝ * (lemmaC4Case2Spec w).post a args o.value) st ds hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  have hpriv := lemmaC4Case2Prog_tailPriv (d := d) hpow2 hmask hcol1 O.isPriv hn hnm hhand hΔ2 hC h2l
    hl_le hLam_le_n hcase2 hc hPre hd hin hok hw
  refine le_trans (measure_mono fun ω hω => ?_) hpriv
  exact le_trans hω (costOfO_transfer (O₁ := Oracle.priv O.isPriv) (O₂ := O) rfl
    (fun g hg k hgk => ⟨rfl, hall g hg k hgk⟩))

/-- **Lemma C.4, Case 2 on WordRAM programs (loopless multigraphs, `κ ≤ 2 * Δ`)**:
under the Case 2 hypotheses (`2 ≤ n`, `n ≤ 2 * m`, `2 * m ≤ n * Δ`, `2 ≤ Δ`, `C_lam ≥ 1`,
`λ ≤ C_lam * m / Δ^{2c}`, `2 * λ ≤ n`, `Δ^{2c} ≤ n / log n` with `c = 17`),
for every `d : ℕ`, `lemmaC4Case2Prog` completes the edge coloring (`G.uncolored φ' = ∅`, all
scratch returned zeroed) within `lemmaC4TimeConst d C_lam * m` steps with probability at least
`1 - n ^ (-d)`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (instead of `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`, for which
`X_i ≥ (1 + δ) α_i` would only give `ℓ_i ≥ 1 + δ` rather than `ℓ_i ≥ 4 (1 + δ)`), and assumes
no isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem lemmaC4Case2Prog_tail {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (hpow2 : Meets w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ =>
      13 * msvaPow2Log Δ + 120))
    (hmask : Meets w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ =>
      13 * Nat.clog 2 k + 16))
    (hcol1 : MeetsTail w p colorOneEdgeP (colorOneEdgeSpec w)
      (fun a _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ => 1))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOf w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ => (lemmaC4Case2Spec w).post a args o.value) st hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  have hcol1O : OMeetsTail (Oracle.priv fun _ => false) w p colorOneEdgeP
      ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1) := by
    obtain ⟨body, hproc, ht⟩ := hcol1
    refine OMeetsTail.of_body rfl hproc fun a' args' ⟨⟩ st' ⟨⟩ h' hf' c' hc' hP' hd' hin' hok' hw' δ hδ => ?_
    obtain ⟨⟨hreg', _⟩, hpre'⟩ := Assn.pure_mul_apply.mp hP'
    have h1 := ht a' args' st' h' hf' c' hc' (Assn.pure_mul_apply.mpr ⟨hreg', hpre'⟩)
      hd' hin' hok'.addrOk hw' δ hδ
    have hq : (fun (o : Outcome) (_ : ℕ → ℕ) (ds' : Unit) =>
        ((colorOneEdgeSpec w).toOSpec Unit).post a' args' () o.value ds') =
        (fun (o : Outcome) (_ : ℕ → ℕ) (_ : Unit) =>
          (colorOneEdgeSpec w).post a' args' o.value) := by
      funext o ρ ⟨⟩; simp [Spec.toOSpec]
    simpa only [oracle_priv_false, hq, costOfO_none] using h1
  have h1 := lemmaC4Case2Prog_tailO (d := d) (fun _ => false)
    (meets_iff_omeets_none.mp hpow2) (meets_iff_omeets_none.mp hmask) hcol1O
    hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin
    (fun x v hx => ⟨hok x v hx, rfl⟩) hw
  simpa only [oracle_priv_false, costOfO_none] using h1

/-- **Lemma C.4, Case 2 on WordRAM programs (simple-graph specialization, `μ = 1`, `κ = Δ + 1`)**.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem lemmaC4Case2Prog_tail_simple {w : ℕ} {p : Program}
    {pow2ParamP nextPow2MaskP colorOneEdgeP : ℕ}
    (hpow2 : Meets w p pow2ParamP ((msvaPow2ParamSpec w).withCost fun Δ _ =>
      13 * msvaPow2Log Δ + 120))
    (hmask : Meets w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ =>
      13 * Nat.clog 2 k + 16))
    (hcol1 : MeetsTail w p colorOneEdgeP (colorOneEdgeSpec w)
      (fun a _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ => 1))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
        costOf w p (lemmaC4Case2Prog pow2ParamP nextPow2MaskP colorOneEdgeP)
          (fun o _ => (lemmaC4Case2Spec w).post a args o.value) st hf ω} ≤
      ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) :=
  lemmaC4Case2Prog_tail hpow2 hmask hcol1 hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2
    hc hPre hd hin hok hw

end Vizing.MSVAProg
