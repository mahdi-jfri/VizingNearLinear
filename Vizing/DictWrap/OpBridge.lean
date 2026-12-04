module

public import Vizing.DictWrap.StepBridge
import Mathlib.Tactic

/-!
# Rebuild Stage 1/2 coupling and fast-path operation bridge (`OpBridge`)

Completes the operational bridge from `StepBridge.lean`:
1. **`rdictTryRebuild_stage1_stage2`**: decomposes `rdictTryRebuild(D, es.length)` into Stage 1
   (`fClear(D + roffBuf, k)`, deterministic and prefix-determined) and Stage 2 (`fCreate` + `es`
   re-inserts), proving both:
   - `k < K0 → o1.value = 1` (small mode always succeeds), and
   - `DictAttemptStaysFast ... (esOps ++ phaseOps) stClr.mem stClr.pos ω → o1.value = 1 ∧
     DictOpsStayFast ... phaseOps st1.mem st1.pos`.
2. **`encodeDictOp`, `dictOpReturnVal`, `DictOpValid`, `rdictModel_encodeDictOp`**: bridges
   `Vizing.Dict.DictOp` to `rdictModel` (`Vizing/DS9/DictOracle.lean`).
3. **`rdictCoreOp_runsO` and `rdictFastOp_runsO`**: fast-path `rdictLookup`, `rdictDelete`, and
   `rdictInsert` (when `opCount < k / 2 ∧ HDR_FALLBACK = 0`) execute in `≤ R.B.opConst + 200`
   steps under `Oracle.priv (fun a => !isPriv a)`, stay fast in small mode (`k < K0`) and under
   `DictOpsStayFast`, and discharge `ExecDictSeq.cons` via `ExecDictSeq.cons_of_runsO_priv`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. `rdictTryRebuild` Stage 1/2 decomposition -/

/-- The inner re-insertion `while i < cnt` loop of `rdictTryRebuild`. -/
private def rdictTryRebuildLoop (fIns : ℕ) : Stmt :=
  .loop (.bin .lt (.reg 10) (.reg 1))
    (.seq (.cond (.bin .eq (.reg 9) (.const 0))
      (.seq (.assign 11 (.load (.bin .add (.reg 5) (.reg 10))))
      (.seq (.assign 12 (.load (.bin .add (.reg 6) (.reg 10))))
      (.seq (.assign 13 (.load (.bin .add (.reg 7) (.reg 10))))
      (.seq (.call 8 fIns [.reg 4, .reg 11, .reg 12, .reg 13])
        (.assign 9 (.load (.bin .add (.reg 4) (.const 3)))))))) .nop)
      (.assign 10 (.bin .add (.reg 10) (.const 1))))

private theorem dictOpsStayFast_fb0 {w k pBuf outPtr : ℕ} {p : Program}
    {fLk fDel fIns : ℕ} {ω : ℕ → Bool} {ops : List DictOp} {mem : ℕ → ℕ} {pos : ℕ}
    (h : DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr ops mem pos) :
    mem (pBuf + HDR_FALLBACK) = 0 := by
  cases h <;> assumption

private theorem step_assign_seq {w : ℕ} {p : Program} {isPriv : ℕ → Bool} {ω : ℕ → Bool}
    {r : ℕ} {e : Expr} {t : Stmt} {stA st1 : State} {o1 : Outcome} {cA : ℕ} (v : ℕ)
    (hr : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.seq (.assign r e) t) stA () o1 st1 () cA)
    (he : e.evalOut w (fun a => !isPriv a) stA = some v) :
    ∃ cB, RunsO (Oracle.priv fun a => !isPriv a) w p ω t
      { stA with regs := Function.update stA.regs r v } () o1 st1 () cB := by
  rcases runsO_seq_iff.mp hr with ⟨_, _, ha, _, _⟩ | ⟨stB, _, _, cB, ha, ht, _⟩
  · obtain ⟨_, _, hne, _, _, _⟩ := runsO_assign_iff.mp ha; cases hne
  · obtain ⟨v', he', _, rfl, _, _⟩ := runsO_assign_iff.mp ha
    dsimp only [Oracle.priv] at he'
    rw [he] at he'; injection he' with hv; subst hv; exact ⟨cB, ht⟩

/-- Small-mode (`k < K0`) induction for `rdictTryRebuildLoop`: `fb` (reg `9`) remains `0`. -/
private theorem rdictTryRebuild_loop_small {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {es : List (ℕ × ℕ × ℕ)} {ω : ℕ → Bool}
    (hk_small : k < K0) (hParams : RDictParamsOk w k bWord)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hes_le : es.length ≤ k / 2) {stAfterLoop : State} :
    ∀ (m i : ℕ) (stA : State) (ms : DictMemState) (cL : ℕ),
      i + m = es.length →
      stA.regs 1 = es.length → stA.regs 4 = D + roffBuf →
      stA.regs 5 = D + roffK1 k → stA.regs 6 = D + roffK2 k → stA.regs 7 = D + roffV k →
      stA.regs 9 = 0 → stA.regs 10 = i →
      (∀ a, stA.mem a < 2 ^ w) →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffK1 k + j) = es[j].1) →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffK2 k + j) = es[j].2.1) →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffV k + j) = es[j].2.2) →
      DictFullInv w k ms (insertEntries Vizing.Dict.DictState.empty (es.take i)) →
      ms.hdr.getD HDR_FALLBACK 0 = 0 →
      ms.hdr.getD HDR_POOLLEN 0 ≤ i →
      ListAt stA.mem (D + roffBuf) ms.toList →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuildLoop R.fInsert)
        stA () .normal stAfterLoop () cL →
      stAfterLoop.regs 9 = 0 := by
  have h1w : 1 < 2 ^ w := by have := hParams.2.1; omega
  have h3_lt : 3 < 2 ^ w := by have := hParams.2.1; omega
  have hbuf_lt : D + roffBuf < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have hbuf3_lt : D + roffBuf + 3 < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have hpriv3 : isPriv (D + roffBuf + 3) = true :=
    hPriv _ (by unfold roffBuf; omega) (by unfold roffBuf rdictMemSize dictMemSize RDICT_HDR_SIZE; omega)
  intro m
  induction m with
  | zero =>
    intro i stA ms cL him hr1_e _ _ _ _ hr9_0 hr10_i _ _ _ _ _ _ _ _ hlp_i
    have hlt_eval : Expr.evalOut w (fun a => !isPriv a) stA (.bin .lt (.reg 10) (.reg 1)) = some 0 := by
      simp [Expr.evalOut, hr10_i, hr1_e, BinOp.eval, show ¬(i < es.length) by omega]
    unfold rdictTryRebuildLoop at hlp_i
    rcases runsO_loop_iff.mp hlp_i with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, he, hv, _, _, _⟩ |
        ⟨_, _, _, _, _, he, hv, _, _, _⟩
    · exact hr9_0
    · dsimp only [Oracle.priv] at he; rw [hlt_eval] at he; injection he with h0; exact absurd h0.symm hv
    · dsimp only [Oracle.priv] at he; rw [hlt_eval] at he; injection he with h0; exact absurd h0.symm hv
  | succ m ih =>
    intro i stA ms cL him hr1_e hr4_e hr5_e hr6_e hr7_e hr9_0 hr10_i hmemA hk1A hk2A hvA
      hFullA hfbA hplA hlistA hlp_i
    have hi_lt : i < es.length := by omega
    have hlt_eval : Expr.evalOut w (fun a => !isPriv a) stA (.bin .lt (.reg 10) (.reg 1)) = some 1 := by
      simp [Expr.evalOut, hr10_i, hr1_e, BinOp.eval, hi_lt, h1w]
    unfold rdictTryRebuildLoop at hlp_i
    rcases runsO_loop_iff.mp hlp_i with ⟨he0, _, _, _, _⟩ | ⟨_, _, _, _, _, hb, _, _⟩ |
        ⟨_, stMid, _, _, _, he, _, hb, htl, _⟩
    · dsimp only [Oracle.priv] at he0; rw [hlt_eval] at he0; cases he0
    · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hb) (fun h => by cases h)
    rcases runsO_seq_iff.mp hb with ⟨_, _, hc_fb, _, _⟩ | ⟨stIn, _, _, _, hc_fb, hinc, _⟩
    · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hc_fb) (fun h => by cases h)
    obtain ⟨vfb, _, he_fb, hbr_fb, _⟩ := runsO_cond_iff.mp hc_fb
    have hvfb1 : vfb = 1 := by simp [Expr.evalOut, hr9_0, BinOp.eval, h1w] at he_fb; exact he_fb.symm
    subst hvfb1; simp only [one_ne_zero, ↓reduceIte] at hbr_fb
    have hk1_lt : D + roffK1 k + i < 2 ^ w := by
      unfold roffK1 RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
    have hk2_lt : D + roffK2 k + i < 2 ^ w := by
      unfold roffK2 RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
    have hv_lt_a : D + roffV k + i < 2 ^ w := by
      unfold roffV RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
    have hpk1 : isPriv (D + roffK1 k + i) = true :=
      hPriv _ (by unfold roffK1; omega) (by unfold roffK1 rdictMemSize RDICT_HDR_SIZE; omega)
    have hpk2 : isPriv (D + roffK2 k + i) = true :=
      hPriv _ (by unfold roffK2; omega) (by unfold roffK2 rdictMemSize RDICT_HDR_SIZE; omega)
    have hpv : isPriv (D + roffV k + i) = true :=
      hPriv _ (by unfold roffV; omega) (by unfold roffV rdictMemSize RDICT_HDR_SIZE; omega)
    obtain ⟨_, hb1⟩ := step_assign_seq es[i].1 hbr_fb (by
      simp [Expr.evalOut, hr5_e, hr10_i, BinOp.eval, hk1_lt, hpk1, hk1A i hi_lt])
    obtain ⟨_, hb2⟩ := step_assign_seq es[i].2.1 hb1 (by
      simp [Expr.evalOut, hr6_e, hr10_i, BinOp.eval, hk2_lt, hpk2, hk2A i hi_lt])
    obtain ⟨_, hb3⟩ := step_assign_seq es[i].2.2 hb2 (by
      simp [Expr.evalOut, hr7_e, hr10_i, BinOp.eval, hv_lt_a, hpv, hvA i hi_lt])
    have hmsA_len : ms.toList.length = dictMemSize k := DictMemState.toList_length hFullA.1.hwf
    obtain ⟨hm0, hlm0, hinm0, hokm0, hdomm0⟩ := exists_list_heap_priv (w := w) hlistA
      (by unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega)
      (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
        (by unfold roffBuf RDICT_HDR_SIZE at ha2; unfold rdictMemSize RDICT_HDR_SIZE; omega))
    have hsmall_ms : ∀ s, ms ≠ .big s := fun s hs => by
      have := hFullA.1.hShape; rw [hs] at this; dsimp only [DictMemState.ShapeOk] at this; omega
    have hpre_ins : ((dictInsertSpec w).withCost fun x _ =>
        (if x.2.1.isFast then R.B.K_ff + R.B.K_inf
         else R.B.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
        (k, ms, es[i].1, es[i].2.1, es[i].2.2, fun _ => True)
        [D + roffBuf, es[i].1, es[i].2.1, es[i].2.2] hm0
        (((if ms.isFast then R.B.K_ff + R.B.K_inf
           else R.B.K_ps * (ms.hdr.getD HDR_POOLLEN 0 + 1)) + 160 : ℕ) : ℤ) := by
      refine ⟨hm0, Heap.empty, 0, _, Heap.disjoint_empty_right hm0, (Heap.union_empty hm0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr ⟨?_, ?_⟩⟩
      · refine ⟨rfl, hFullA.toFindReady, hFullA.findEntryVal_bound es[i].1 es[i].2.1,
          fun _ => by omega, ?_⟩
        cases ms with | small _ => trivial | big s => exact absurd rfl (hsmall_ms s)
      · rwa [DictMemState.toAssn_eq_list hFullA.1.hwf (D + roffBuf)]
    have hk1_w : es[i].1 < 2 ^ w := by rw [← hk1A i hi_lt]; exact hmemA _
    have hk2_w : es[i].2.1 < 2 ^ w := by rw [← hk2A i hi_lt]; exact hmemA _
    have hv_w : es[i].2.2 < 2 ^ w := by rw [← hvA i hi_lt]; exact hmemA _
    obtain ⟨bodyIns, oIns, stIns, cIns, hIns', _, hprocIns, hrunIns, hqIns, hinIns, _, _, hpresIns, hmemIns⟩ :=
      meetsPriv_exec R.B.hInsert hpre_ins hinm0 hokm0 (by simp [hbuf_lt, hk1_w, hk2_w, hv_w]) hmemA ω
    rcases runsO_seq_iff.mp hb3 with ⟨_, _, hcallI, _, _⟩ | ⟨stAfterI, _, _, _, hcallI, hfb_ld, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hne, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallI; cases hne
    let regsI := Function.update (Function.update (Function.update stA.regs 11 es[i].1) 12 es[i].2.1) 13 es[i].2.2
    have hcallOI : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 8 R.fInsert [.reg 4, .reg 11, .reg 12, .reg 13])
        { stA with regs := regsI } () .normal
        { stIns with regs := Function.update regsI 8 oIns.value } ()
        (argsSize [.reg 4, .reg 11, .reg 12, .reg 13] + cIns + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D + roffBuf, es[i].1, es[i].2.1, es[i].2.2], bodyIns,
        oIns, stIns, cIns, by simp [WordRAM.evalArgsOut, Expr.evalOut, regsI, hr4_e],
        hprocIns, hrunIns, rfl, rfl, rfl⟩
    obtain ⟨_, rfl, _, _⟩ := hcallI.det hcallOI
    obtain ⟨hIa, _, _, _, hdI, rfl, _, hpostI, _⟩ := hqIns
    obtain ⟨pBuf', hpostI'⟩ := (Assn.iSup_apply _ _ _).mp hpostI
    obtain ⟨ms', hpostI''⟩ := (Assn.iSup_apply _ _ _).mp hpostI'
    obtain ⟨⟨hargsI, _, hms'_wf, hInsPost⟩, hms'_a⟩ := Assn.pure_mul_apply.mp hpostI''
    injection hargsI with hpBuf_eq; subst hpBuf_eq
    have hfb'_ms : ms'.hdr.getD HDR_FALLBACK 0 = 0 := dictInsertPost_small_fb0 hsmall_ms hfbA hInsPost
    have hFull' : DictFullInv w k ms' (insertEntries Vizing.Dict.DictState.empty (es.take (i + 1))) := by
      have htk : insertEntries Vizing.Dict.DictState.empty (es.take (i + 1)) =
          (DictOp.insert es[i].1 es[i].2.1 es[i].2.2 |>.eval
            (insertEntries Vizing.Dict.DictState.empty (es.take i))).1 := by
        rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some,
          insertEntries_append, dictOp_insert_eval_eq]; rfl
      rw [htk]
      exact (hFullA.insert_preserves hms'_wf (by omega)
        (by cases ms with
            | big s => exact absurd rfl (hsmall_ms s)
            | small _ => cases ms' <;> exact hInsPost)).1
    have hpl' : ms'.hdr.getD HDR_POOLLEN 0 ≤ i + 1 := by
      cases ms with
      | big s => exact absurd rfl (hsmall_ms s)
      | small s =>
        cases ms' with
        | big _ => exact False.elim hInsPost
        | small s' =>
          dsimp only [DictInsertPost] at hInsPost
          split_ifs at hInsPost
          · subst hInsPost; dsimp only [DictMemState.hdr] at hplA ⊢; omega
          · subst hInsPost; dsimp only [DictMemState.hdr] at hplA ⊢
            have hl32 : s.hdr.length = 32 := hFullA.1.hwf.2.1
            rw [inv_getD_set_self (by unfold HDR_POOLLEN; omega)]; omega
    rw [DictMemState.toAssn_eq_list hms'_wf (D + roffBuf)] at hms'_a
    have hlist' : ListAt stIns.mem (D + roffBuf) ms'.toList :=
      Assn.listAt_of_list hms'_a ((Heap.in_union hdI).mp hinIns).1
    have hfb'_mem : stIns.mem (D + roffBuf + 3) = 0 :=
      (dictMem_hdr_fb_eq_mem hms'_wf hlist').trans hfb'_ms
    obtain ⟨vfb', he_fb', _, rfl, _, _⟩ := runsO_assign_iff.mp hfb_ld
    have hvfb'0 : vfb' = 0 := by
      simp [Expr.evalOut, regsI, hr4_e, BinOp.eval, h3_lt, hbuf3_lt, hpriv3, hfb'_mem] at he_fb'
      exact he_fb'.symm
    subst hvfb'0
    obtain ⟨vi1, hei1, _, rfl, _, _⟩ := runsO_assign_iff.mp hinc
    have hi1_lt : i + 1 < 2 ^ w := by have := hParams.k_lt; omega
    have hvi1 : vi1 = i + 1 := by
      simp [Expr.evalOut, regsI, hr10_i, BinOp.eval, h1w, hi1_lt] at hei1; exact hei1.symm
    subst hvi1
    let stNext : State :=
      { stIns with regs := Function.update (Function.update (Function.update regsI 8 oIns.value) 9 0) 10 (i + 1) }
    exact ih (i + 1) stNext ms' _ (by omega)
      (by simp [stNext, regsI, hr1_e]) (by simp [stNext, regsI, hr4_e])
      (by simp [stNext, regsI, hr5_e]) (by simp [stNext, regsI, hr6_e])
      (by simp [stNext, regsI, hr7_e]) (by simp [stNext]) (by simp [stNext]) hmemIns
      (fun j hj => (hpresIns _ (hdomm0 _ (Or.inr (by unfold roffBuf roffK1; omega)))).trans (hk1A j hj))
      (fun j hj => (hpresIns _ (hdomm0 _ (Or.inr (by unfold roffBuf roffK2; omega)))).trans (hk2A j hj))
      (fun j hj => (hpresIns _ (hdomm0 _ (Or.inr (by unfold roffBuf roffV; omega)))).trans (hvA j hj))
      hFull' hfb'_ms hpl' hlist' htl

/-- `DictOpsStayFast` coupling induction for `rdictTryRebuildLoop`. -/
private theorem rdictTryRebuild_loop_stay {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {es : List (ℕ × ℕ × ℕ)} {phaseOps : List DictOp}
    {ω : ℕ → Bool} (hParams : RDictParamsOk w k bWord)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hes_le : es.length ≤ k / 2) {stAfterLoop : State} :
    ∀ (m i : ℕ) (stA : State) (cL : ℕ),
      i + m = es.length →
      stA.regs 1 = es.length → stA.regs 4 = D + roffBuf →
      stA.regs 5 = D + roffK1 k → stA.regs 6 = D + roffK2 k → stA.regs 7 = D + roffV k →
      stA.regs 9 = 0 → stA.regs 10 = i →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffK1 k + j) = es[j].1) →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffK2 k + j) = es[j].2.1) →
      (∀ (j : ℕ) (hj : j < es.length), stA.mem (D + roffV k + j) = es[j].2.2) →
      DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
        ((es.drop i).map (fun e => DictOp.insert e.1 e.2.1 e.2.2) ++ phaseOps) stA.mem stA.pos →
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuildLoop R.fInsert)
        stA () .normal stAfterLoop () cL →
      stAfterLoop.regs 9 = 0 ∧
      DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
        phaseOps stAfterLoop.mem stAfterLoop.pos := by
  have h1w : 1 < 2 ^ w := by have := hParams.2.1; omega
  have h3_lt : 3 < 2 ^ w := by have := hParams.2.1; omega
  have hbuf3_lt : D + roffBuf + 3 < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have hpriv3 : isPriv (D + roffBuf + 3) = true :=
    hPriv _ (by unfold roffBuf; omega) (by unfold roffBuf rdictMemSize dictMemSize RDICT_HDR_SIZE; omega)
  have hout_k1 : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffK1 k + j) = false := fun j _ => by
    unfold dictBufPriv roffBuf roffK1 RDICT_HDR_SIZE; simp; omega
  have hout_k2 : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffK2 k + j) = false := fun j _ => by
    unfold dictBufPriv roffBuf roffK2 RDICT_HDR_SIZE; simp; omega
  have hout_v : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffV k + j) = false := fun j _ => by
    unfold dictBufPriv roffBuf roffV RDICT_HDR_SIZE; simp; omega
  intro m
  induction m with
  | zero =>
    intro i stA cL him hr1_e _ _ _ _ hr9_0 hr10_i _ _ _ hstA hlp_i
    have hdrop : es.drop i = [] := List.drop_eq_nil_iff.mpr (by omega)
    rw [hdrop, List.map_nil, List.nil_append] at hstA
    have hlt_eval : Expr.evalOut w (fun a => !isPriv a) stA (.bin .lt (.reg 10) (.reg 1)) = some 0 := by
      simp [Expr.evalOut, hr10_i, hr1_e, BinOp.eval, show ¬(i < es.length) by omega]
    unfold rdictTryRebuildLoop at hlp_i
    rcases runsO_loop_iff.mp hlp_i with ⟨_, _, rfl, _, _⟩ | ⟨_, _, _, he, hv, _, _, _⟩ |
        ⟨_, _, _, _, _, he, hv, _, _, _⟩
    · exact ⟨hr9_0, hstA⟩
    · dsimp only [Oracle.priv] at he; rw [hlt_eval] at he; injection he with h0; exact absurd h0.symm hv
    · dsimp only [Oracle.priv] at he; rw [hlt_eval] at he; injection he with h0; exact absurd h0.symm hv
  | succ m ih =>
    intro i stA cL him hr1_e hr4_e hr5_e hr6_e hr7_e hr9_0 hr10_i hk1A hk2A hvA hstA hlp_i
    have hi_lt : i < es.length := by omega
    have hdrop : es.drop i = es[i] :: es.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    rw [hdrop, List.map_cons, List.cons_append] at hstA
    cases hstA with
    | cons_insert _ hprocIns hrunIns_buf hrest_stay =>
      have hlt_eval : Expr.evalOut w (fun a => !isPriv a) stA (.bin .lt (.reg 10) (.reg 1)) = some 1 := by
        simp [Expr.evalOut, hr10_i, hr1_e, BinOp.eval, hi_lt, h1w]
      unfold rdictTryRebuildLoop at hlp_i
      rcases runsO_loop_iff.mp hlp_i with ⟨he0, _, _, _, _⟩ | ⟨_, _, _, _, _, hb, _, _⟩ |
          ⟨_, stMid, _, _, _, he, _, hb, htl, _⟩
      · dsimp only [Oracle.priv] at he0; rw [hlt_eval] at he0; cases he0
      · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hb) (fun h => by cases h)
      rcases runsO_seq_iff.mp hb with ⟨_, _, hc_fb, _, _⟩ | ⟨stIn, _, _, _, hc_fb, hinc, _⟩
      · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hc_fb) (fun h => by cases h)
      obtain ⟨vfb, _, he_fb, hbr_fb, _⟩ := runsO_cond_iff.mp hc_fb
      have hvfb1 : vfb = 1 := by simp [Expr.evalOut, hr9_0, BinOp.eval, h1w] at he_fb; exact he_fb.symm
      subst hvfb1; simp only [one_ne_zero, ↓reduceIte] at hbr_fb
      have hk1_lt : D + roffK1 k + i < 2 ^ w := by
        unfold roffK1 RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
      have hk2_lt : D + roffK2 k + i < 2 ^ w := by
        unfold roffK2 RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
      have hv_lt_a : D + roffV k + i < 2 ^ w := by
        unfold roffV RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
      have hpk1 : isPriv (D + roffK1 k + i) = true :=
        hPriv _ (by unfold roffK1; omega) (by unfold roffK1 rdictMemSize RDICT_HDR_SIZE; omega)
      have hpk2 : isPriv (D + roffK2 k + i) = true :=
        hPriv _ (by unfold roffK2; omega) (by unfold roffK2 rdictMemSize RDICT_HDR_SIZE; omega)
      have hpv : isPriv (D + roffV k + i) = true :=
        hPriv _ (by unfold roffV; omega) (by unfold roffV rdictMemSize RDICT_HDR_SIZE; omega)
      obtain ⟨_, hb1⟩ := step_assign_seq es[i].1 hbr_fb (by
        simp [Expr.evalOut, hr5_e, hr10_i, BinOp.eval, hk1_lt, hpk1, hk1A i hi_lt])
      obtain ⟨_, hb2⟩ := step_assign_seq es[i].2.1 hb1 (by
        simp [Expr.evalOut, hr6_e, hr10_i, BinOp.eval, hk2_lt, hpk2, hk2A i hi_lt])
      obtain ⟨_, hb3⟩ := step_assign_seq es[i].2.2 hb2 (by
        simp [Expr.evalOut, hr7_e, hr10_i, BinOp.eval, hv_lt_a, hpv, hvA i hi_lt])
      rcases runsO_seq_iff.mp hb3 with ⟨_, _, hcallI, _, _⟩ | ⟨stAfterI, _, _, _, hcallI, hfb_ld, _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hne, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallI; cases hne
      obtain ⟨vsI, bodyI', oIns, stIns, cIns, hargsI, hprocI', hrunIns, _, rfl, _⟩ :=
        (runsO_call_proc_iff rfl).mp hcallI
      rw [hprocIns] at hprocI'; injection hprocI' with hbi; subst hbi
      let regsI := Function.update (Function.update (Function.update stA.regs 11 es[i].1) 12 es[i].2.1) 13 es[i].2.2
      have hvsI : vsI = [D + roffBuf, es[i].1, es[i].2.1, es[i].2.2] := by
        simp [WordRAM.evalArgsOut, Expr.evalOut, hr4_e] at hargsI; exact hargsI.symm
      subst hvsI
      obtain ⟨_, hposI_eq, _, hmemI_eq⟩ :=
        runsO_priv_agree_on_subregion hrunIns hrunIns_buf rfl rfl (fun _ _ => rfl)
      have hpresI_out : ∀ a, dictBufPriv (D + roffBuf) k (D + 3) a = false → stIns.mem a = stA.mem a := by
        intro a ha
        obtain ⟨f2, hf2⟩ := hrunIns_buf
        have hfr := (execO_priv_frame hf2).2 stA.mem (fun _ _ => rfl)
        obtain ⟨f1, hf1⟩ := hrunIns
        have ⟨_, hst_eq, _⟩ := Runs.det ⟨f1, execO_priv_to_exec hf1⟩ ⟨f2, execO_priv_to_exec hfr⟩
        have hm := congrArg (fun st => st.mem a) hst_eq
        simpa [ha] using hm
      have hstay_next : DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          ((es.drop (i + 1)).map (fun e => DictOp.insert e.1 e.2.1 e.2.2) ++ phaseOps)
          stIns.mem stIns.pos := by
        rw [hposI_eq]; exact dictOpsStayFast_congr_mem hmemI_eq hrest_stay
      have hfb'_mem : stIns.mem (D + roffBuf + 3) = 0 := by
        simpa [HDR_FALLBACK] using dictOpsStayFast_fb0 hstay_next
      obtain ⟨vfb', he_fb', _, rfl, _, _⟩ := runsO_assign_iff.mp hfb_ld
      have hvfb'0 : vfb' = 0 := by
        simp [Expr.evalOut, hr4_e, BinOp.eval, h3_lt, hbuf3_lt, hpriv3, hfb'_mem] at he_fb'
        exact he_fb'.symm
      subst hvfb'0
      obtain ⟨vi1, hei1, _, rfl, _, _⟩ := runsO_assign_iff.mp hinc
      have hi1_lt : i + 1 < 2 ^ w := by have := hParams.k_lt; omega
      have hvi1 : vi1 = i + 1 := by
        simp [Expr.evalOut, hr10_i, BinOp.eval, h1w, hi1_lt] at hei1; exact hei1.symm
      subst hvi1
      let stNext : State :=
        { stIns with regs := Function.update (Function.update (Function.update regsI 8 oIns.value) 9 0) 10 (i + 1) }
      exact ih (i + 1) stNext _ (by omega)
        (by simp [stNext, regsI, hr1_e]) (by simp [stNext, regsI, hr4_e]) (by simp [stNext, regsI, hr5_e])
        (by simp [stNext, regsI, hr6_e]) (by simp [stNext, regsI, hr7_e]) (by simp [stNext]) (by simp [stNext])
        (fun j hj => (hpresI_out _ (hout_k1 j hj)).trans (hk1A j hj))
        (fun j hj => (hpresI_out _ (hout_k2 j hj)).trans (hk2A j hj))
        (fun j hj => (hpresI_out _ (hout_v j hj)).trans (hvA j hj))
        hstay_next htl

/-- **Stage 1 / Stage 2 decomposition of `rdictTryRebuild`**:
1. Running `fClear(D + roffBuf, k)` on `(mem, pos)` terminates deterministically at `(stClr.mem,
   stClr.pos)` with `[D + roffBuf, D + roffBuf + dictMemSize k)` zeroed.
2. If `k < K0`, `rdictTryRebuild` ALWAYS returns `1`.
3. If `DictAttemptStaysFast` holds for `(es.map insert) ++ phaseOps` starting from `(stClr.mem,
   stClr.pos)`, THEN `rdictTryRebuild` returns `1` and leaves `DictOpsStayFast` holding for
   `phaseOps` at `(st1.mem, st1.pos)`. -/
theorem rdictTryRebuild_stage1_stage2 {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {es : List (ℕ × ℕ × ℕ)}
    {mem : ℕ → ℕ} {pos c1 : ℕ} {o1 : Outcome} {st1 : State} {ω : ℕ → Bool}
    (hk_eq : rs.k = k) (hbw_eq : rs.bWord = bWord)
    (hParams : RDictParamsOk w k bWord) (hWF : rs.WF)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hes_le : es.length ≤ k / 2)
    (ho1 : rs.o1.take es.length = es.map (·.1))
    (ho2 : rs.o2.take es.length = es.map (·.2.1))
    (hov : rs.ov.take es.length = es.map (·.2.2))
    (hList : ListAt mem D (rs.toList D)) (hMem : ∀ a, mem a < 2 ^ w)
    (hrun : RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuild R.fClear R.fCreate R.fInsert)
      (startState [D, es.length] mem pos) () o1 st1 () c1) :
    ∃ (bodyClr : Stmt) (oClr : Outcome) (stClr : State) (cClr : ℕ),
      p.procs[R.fClear]? = some bodyClr ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyClr
        (startState [D + roffBuf, k] mem pos) () oClr stClr () cClr ∧
      (∀ a, D + roffBuf ≤ a → a < D + roffBuf + dictMemSize k → stClr.mem a = 0) ∧
      (∀ a, stClr.mem a < 2 ^ w) ∧
      (k < K0 → o1.value = 1) ∧
      (∀ phaseOps : List DictOp,
        DictAttemptStaysFast w p R.fCreate R.fLookup R.fDelete R.fInsert
          k bWord (D + roffBuf) (D + 3)
          (es.map (fun e => DictOp.insert e.1 e.2.1 e.2.2) ++ phaseOps)
          stClr.mem stClr.pos ω →
        o1.value = 1 ∧
        DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          phaseOps st1.mem st1.pos) := by
  have hD_lt : D < 2 ^ w := by unfold rdictMemSize dictMemSize at hBound; omega
  have hbuf_lt : D + roffBuf < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have hbuf3_lt : D + roffBuf + 3 < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have h3_lt : 3 < 2 ^ w := by have := hParams.2.1; omega
  have h1w : 1 < 2 ^ w := by have := hParams.2.1; omega
  obtain ⟨hhdr_at, hms_at, ho1_at, ho2_at, hov_at⟩ := rdict_toList_sections hk_eq hWF hList
  have hmem0 : mem D = k := by
    simpa [RDictState.hdrList, hk_eq] using hhdr_at 0 (by rw [RDictState.hdrList_length]; decide)
  have hmem1 : mem (D + 1) = bWord := by
    simpa [RDictState.hdrList, hbw_eq] using hhdr_at 1 (by rw [RDictState.hdrList_length]; decide)
  have hmem4 : mem (D + 4) = D + roffBuf := by
    simpa [RDictState.hdrList] using hhdr_at 4 (by rw [RDictState.hdrList_length]; decide)
  have hmem5 : mem (D + 5) = D + roffK1 k := by
    simpa [RDictState.hdrList, hk_eq] using hhdr_at 5 (by rw [RDictState.hdrList_length]; decide)
  have hmem6 : mem (D + 6) = D + roffK2 k := by
    simpa [RDictState.hdrList, hk_eq] using hhdr_at 6 (by rw [RDictState.hdrList_length]; decide)
  have hmem7 : mem (D + 7) = D + roffV k := by
    simpa [RDictState.hdrList, hk_eq] using hhdr_at 7 (by rw [RDictState.hdrList_length]; decide)
  have hms_len : rs.ms.toList.length = dictMemSize k := by rw [DictMemState.toList_length hWF.1, hk_eq]
  obtain ⟨hbuf0, hlbuf0, hinbuf0, hokbuf0, hdombuf0⟩ := exists_list_heap_priv (w := w) hms_at
    (by unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega)
    (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
      (by unfold roffBuf RDICT_HDR_SIZE at ha2; unfold rdictMemSize RDICT_HDR_SIZE; omega))
  have hpre_clr : ((dictClearSpec w).withCost fun x _ => R.B.K_clr * (x.1 + 1)).pre
      (k, rs.ms.toList) [D + roffBuf, k] hbuf0 ((R.B.K_clr * (k + 1) : ℕ) : ℤ) := by
    refine ⟨hbuf0, Heap.empty, 0, _, Heap.disjoint_empty_right hbuf0, (Heap.union_empty hbuf0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hms_len, hParams.dictMemSize_lt⟩, hlbuf0⟩⟩
  obtain ⟨bodyClr, oClr, stClr, cClr, hClr', _, hprocClr, hrunClr, hqClr, hinClr, _, _, hpresClr, hmemClr⟩ :=
    meetsPriv_exec R.B.hClear hpre_clr hinbuf0 hokbuf0 (by simp [hbuf_lt, hParams.k_lt]) hMem ω
  obtain ⟨hClra, _, _, _, hdClr, rfl, _, hpostClr, _⟩ := hqClr
  obtain ⟨pBuf', hpostClr'⟩ := (Assn.iSup_apply _ _ _).mp hpostClr
  obtain ⟨⟨hargsClr, _⟩, hzero_a⟩ := Assn.pure_mul_apply.mp hpostClr'
  injection hargsClr with hpBuf_eq; subst hpBuf_eq
  have hzeroClr : ListAt stClr.mem (D + roffBuf) (List.replicate (dictMemSize k) 0) :=
    Assn.listAt_of_list hzero_a ((Heap.in_union hdClr).mp hinClr).1
  have hzeroClr_pt : ∀ a, D + roffBuf ≤ a → a < D + roffBuf + dictMemSize k → stClr.mem a = 0 := by
    intro a ha1 ha2
    have h := hzeroClr (a - (D + roffBuf)) (by simp; omega)
    simp only [List.getElem_replicate, show D + roffBuf + (a - (D + roffBuf)) = a by omega] at h
    exact h
  unfold rdictTryRebuild at hrun
  have hpD : ∀ i < 8, isPriv (D + i) = true := fun i hi =>
    hPriv _ (by omega) (by unfold rdictMemSize dictMemSize RDICT_HDR_SIZE; omega)
  have hD_i : ∀ i < 8, D + i < 2 ^ w := fun i hi => by
    unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  obtain ⟨_, hr1⟩ := step_assign_seq k hrun (by
    have h0p : isPriv D = true := by simpa using hpD 0 (by omega)
    simp [Expr.evalOut, startState, h0p, hmem0])
  obtain ⟨_, hr2⟩ := step_assign_seq bWord hr1 (by
    simp [Expr.evalOut, startState, BinOp.eval, h1w, hD_i 1 (by omega), hpD 1 (by omega), hmem1])
  obtain ⟨_, hr3⟩ := step_assign_seq (D + roffBuf) hr2 (by
    have h4w : 4 < 2 ^ w := by have := hParams.2.1; omega
    simp [Expr.evalOut, startState, BinOp.eval, h4w, hD_i 4 (by omega), hpD 4 (by omega), hmem4])
  obtain ⟨_, hr4⟩ := step_assign_seq (D + roffK1 k) hr3 (by
    have h5w : 5 < 2 ^ w := by have := hParams.2.1; omega
    simp [Expr.evalOut, startState, BinOp.eval, h5w, hD_i 5 (by omega), hpD 5 (by omega), hmem5])
  obtain ⟨_, hr5⟩ := step_assign_seq (D + roffK2 k) hr4 (by
    have h6w : 6 < 2 ^ w := by have := hParams.2.1; omega
    simp [Expr.evalOut, startState, BinOp.eval, h6w, hD_i 6 (by omega), hpD 6 (by omega), hmem6])
  obtain ⟨_, hr6⟩ := step_assign_seq (D + roffV k) hr5 (by
    have h7w : 7 < 2 ^ w := by have := hParams.2.1; omega
    simp [Expr.evalOut, startState, BinOp.eval, h7w, hD_i 7 (by omega), hpD 7 (by omega), hmem7])
  rcases runsO_seq_iff.mp hr6 with ⟨_, _, hcallClr, _, _⟩ | ⟨stA, _, _, _, hcallClr, hr7, _⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallClr; cases hret
  let regs6 := Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (startState [D, es.length] mem pos).regs 2 k) 3 bWord) 4 (D + roffBuf))
    5 (D + roffK1 k)) 6 (D + roffK2 k)) 7 (D + roffV k)
  have hcallOClr : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 8 R.fClear [.reg 4, .reg 2]) { mem := mem, regs := regs6, pos := pos } () .normal
      { stClr with regs := Function.update regs6 8 oClr.value } ()
      (argsSize [.reg 4, .reg 2] + cClr + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D + roffBuf, k], bodyClr, oClr, stClr, cClr,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, regs6], hprocClr, hrunClr, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, _, _⟩ := hcallClr.det hcallOClr
  let regs7 := Function.update regs6 8 oClr.value
  have henum_k1 : ∀ (i : ℕ) (hi : i < es.length), stClr.mem (D + roffK1 k + i) = es[i].1 := by
    intro i hi
    rw [hpresClr _ (hdombuf0 _ (Or.inr (by unfold roffBuf roffK1; omega))),
      ho1_at i (by rw [hWF.2.1, hk_eq]; omega)]
    have htake : (rs.o1.take es.length)[i]'(by simp [hWF.2.1, hk_eq]; omega) =
        (es.map (·.1))[i]'(by simp; omega) := by simp only [ho1]
    simpa [List.getElem_take, List.getElem_map] using htake
  have henum_k2 : ∀ (i : ℕ) (hi : i < es.length), stClr.mem (D + roffK2 k + i) = es[i].2.1 := by
    intro i hi
    rw [hpresClr _ (hdombuf0 _ (Or.inr (by unfold roffBuf roffK2; omega))),
      ho2_at i (by rw [hWF.2.2.1, hk_eq]; omega)]
    have htake : (rs.o2.take es.length)[i]'(by simp [hWF.2.2.1, hk_eq]; omega) =
        (es.map (·.2.1))[i]'(by simp; omega) := by simp only [ho2]
    simpa [List.getElem_take, List.getElem_map] using htake
  have henum_v : ∀ (i : ℕ) (hi : i < es.length), stClr.mem (D + roffV k + i) = es[i].2.2 := by
    intro i hi
    rw [hpresClr _ (hdombuf0 _ (Or.inr (by unfold roffBuf roffV; omega))),
      hov_at i (by rw [hWF.2.2.2, hk_eq]; omega)]
    have htake : (rs.ov.take es.length)[i]'(by simp [hWF.2.2.2, hk_eq]; omega) =
        (es.map (·.2.2))[i]'(by simp; omega) := by simp only [hov]
    simpa [List.getElem_take, List.getElem_map] using htake
  have hpriv3 : isPriv (D + roffBuf + 3) = true :=
    hPriv _ (by unfold roffBuf; omega) (by unfold roffBuf rdictMemSize dictMemSize RDICT_HDR_SIZE; omega)
  refine ⟨bodyClr, oClr, stClr, cClr, hprocClr, hrunClr, hzeroClr_pt, hmemClr, ?_, ?_⟩
  · -- Part (a): `k < K0 → o1.value = 1`
    intro hk_small
    have hbd_buf : D + roffBuf + (List.replicate (dictMemSize k) 0).length ≤ 2 ^ w := by
      simp only [List.length_replicate]; unfold roffBuf RDICT_HDR_SIZE
      unfold rdictMemSize RDICT_HDR_SIZE at hBound; omega
    obtain ⟨hz0, hlz0, hinz0, hokz0, hdomz0⟩ := exists_list_heap_priv (w := w) hzeroClr hbd_buf
      (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
        (by simp only [List.length_replicate] at ha2; unfold roffBuf RDICT_HDR_SIZE at ha2
            unfold rdictMemSize RDICT_HDR_SIZE; omega))
    have hbw_lt : bWord < 2 ^ w := by rw [← hmem1]; exact hMem (D + 1)
    have hpre_cr : ((dictCreateSpec w).withCost fun x _ => R.B.K_cr * (x.1 + 1)).pre
        (k, bWord) [D + roffBuf, k, bWord] hz0 ((R.B.K_cr * (k + 1) : ℕ) : ℤ) := by
      refine ⟨hz0, Heap.empty, 0, _, Heap.disjoint_empty_right hz0, (Heap.union_empty hz0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      exact (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, by have := hParams.1; omega, hParams.2.1, hParams.dictMemSize_lt, hParams.2.2.2⟩, hlz0⟩⟩
    obtain ⟨bodyCr, oCr, stCr, cCr, hCr', _, hprocCr, hrunCr, hqCr, hinCr, _, _, hpresCr, hmemCr⟩ :=
      meetsPriv_exec R.B.hCreate hpre_cr hinz0 hokz0 (by simp [hbuf_lt, hParams.k_lt, hbw_lt]) hmemClr ω
    obtain ⟨hCra, _, _, _, hdCr, rfl, _, hpostCr, _⟩ := hqCr
    obtain ⟨pBuf', hpostCr'⟩ := (Assn.iSup_apply _ _ _).mp hpostCr
    obtain ⟨ms0, hpostCr''⟩ := (Assn.iSup_apply _ _ _).mp hpostCr'
    obtain ⟨⟨hargsCr, _, hPost⟩, hms0_a⟩ := Assn.pure_mul_apply.mp hpostCr''
    injection hargsCr with hpBuf_eq; subst hpBuf_eq
    have hFull0 : DictFullInv w k ms0 Vizing.Dict.DictState.empty :=
      DictFullInv.of_postCreate (by have := hParams.1; omega) hParams.dictMemSize_lt hPost
    have hfb0_ms0 : ms0.hdr.getD HDR_FALLBACK 0 = 0 := dictPostCreate_small_fb0 hk_small hPost
    have hpl0_ms0 : ms0.hdr.getD HDR_POOLLEN 0 = 0 := dictPostCreate_poolLen_eq_zero hPost
    rw [DictMemState.toAssn_eq_list hFull0.1.hwf (D + roffBuf)] at hms0_a
    have hat0 : ListAt stCr.mem (D + roffBuf) ms0.toList :=
      Assn.listAt_of_list hms0_a ((Heap.in_union hdCr).mp hinCr).1
    rcases runsO_seq_iff.mp hr7 with ⟨_, _, hcallCr, _, _⟩ | ⟨stB, _, _, _, hcallCr, hr8, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallCr; cases hret
    have hcallOCr : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 8 R.fCreate [.reg 4, .reg 2, .reg 3]) { stClr with regs := regs7 } () .normal
        { stCr with regs := Function.update regs7 8 oCr.value } ()
        (argsSize [.reg 4, .reg 2, .reg 3] + cCr + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D + roffBuf, k, bWord], bodyCr, oCr, stCr, cCr,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, regs7, regs6], hprocCr, hrunCr, rfl, rfl, rfl⟩
    obtain ⟨_, rfl, _, _⟩ := hcallCr.det hcallOCr
    have hfb0_mem : stCr.mem (D + roffBuf + 3) = 0 :=
      (dictMem_hdr_fb_eq_mem hFull0.1.hwf hat0).trans hfb0_ms0
    obtain ⟨_, hr9⟩ := step_assign_seq 0 hr8 (by
      simp [Expr.evalOut, regs7, regs6, BinOp.eval, h3_lt, hbuf3_lt, hpriv3, hfb0_mem])
    rcases runsO_seq_iff.mp hr9 with ⟨_, _, hcond0, _, _⟩ | ⟨stAfterLoop, _, _, _, hcond0, hr10, _⟩
    · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hcond0) (fun h => by cases h)
    obtain ⟨vc0, _, hec0, hbr0, _⟩ := runsO_cond_iff.mp hcond0
    have hvc0 : vc0 = 1 := by simp [Expr.evalOut, BinOp.eval, h1w] at hec0; exact hec0.symm
    subst hvc0; simp only [one_ne_zero, ↓reduceIte] at hbr0
    rcases runsO_seq_iff.mp hbr0 with ⟨_, _, ha_i, _, _⟩ | ⟨stLoop0, _, _, _, ha_i, hlp, _⟩
    · obtain ⟨_, _, hne, _, _, _⟩ := runsO_assign_iff.mp ha_i; cases hne
    obtain ⟨vi0, hei0, _, rfl, _, _⟩ := runsO_assign_iff.mp ha_i
    have hvi0 : vi0 = 0 := by simp [Expr.evalOut] at hei0; exact hei0.symm
    subst hvi0
    let stLoopS : State :=
      { stCr with regs := Function.update (Function.update (Function.update regs7 8 oCr.value) 9 0) 10 0 }
    have hfb_final : stAfterLoop.regs 9 = 0 :=
      rdictTryRebuild_loop_small R hk_small hParams hBound hPriv hes_le es.length 0 stLoopS ms0 _ (by omega)
        (by simp [stLoopS, regs7, regs6, startState]) (by simp [stLoopS, regs7, regs6])
        (by simp [stLoopS, regs7, regs6]) (by simp [stLoopS, regs7, regs6])
        (by simp [stLoopS, regs7, regs6]) (by simp [stLoopS]) (by simp [stLoopS]) hmemCr
        (fun j hj => (hpresCr _ (hdomz0 _ (Or.inr (by simp; unfold roffBuf roffK1; omega)))).trans (henum_k1 j hj))
        (fun j hj => (hpresCr _ (hdomz0 _ (Or.inr (by simp; unfold roffBuf roffK2; omega)))).trans (henum_k2 j hj))
        (fun j hj => (hpresCr _ (hdomz0 _ (Or.inr (by simp; unfold roffBuf roffV; omega)))).trans (henum_v j hj))
        (by simpa [insertEntries] using hFull0) hfb0_ms0 (by omega) hat0 hlp
    rcases runsO_seq_iff.mp hr10 with ⟨vret, _, hcond1, rfl, _⟩ | ⟨_, _, _, _, hcond1, _, _⟩
    · obtain ⟨vc1, _, hec1, hbr1, _⟩ := runsO_cond_iff.mp hcond1
      have hvc1 : vc1 = 1 := by simp [Expr.evalOut, hfb_final, BinOp.eval, h1w] at hec1; exact hec1.symm
      subst hvc1; simp only [one_ne_zero, ↓reduceIte] at hbr1
      obtain ⟨v1, he1, hvret, _, _, _⟩ := runsO_ret_iff.mp hbr1
      have hv1 : v1 = 1 := by simp [Expr.evalOut, h1w] at he1; exact he1.symm
      subst hv1; injection hvret
    · obtain ⟨vc1, _, hec1, hbr1, _⟩ := runsO_cond_iff.mp hcond1
      have hvc1 : vc1 = 1 := by simp [Expr.evalOut, hfb_final, BinOp.eval, h1w] at hec1; exact hec1.symm
      subst hvc1; simp only [one_ne_zero, ↓reduceIte] at hbr1
      obtain ⟨_, _, hne, _, _, _⟩ := runsO_ret_iff.mp hbr1; cases hne
  · -- Part (b): `DictAttemptStaysFast → o1.value = 1 ∧ DictOpsStayFast phaseOps st1.mem st1.pos`
    intro phaseOps hstay
    obtain ⟨bodyCr, oCr0, stCr0, cCr0, hprocCr, hrunCr_buf, hstay_ops⟩ := hstay
    rcases runsO_seq_iff.mp hr7 with ⟨_, _, hcallCr, _, _⟩ | ⟨stB, _, _, _, hcallCr, hr8, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallCr; cases hret
    obtain ⟨vsCr, bodyCr', oCr, stCr, cCr, hargsCr, hprocCr', hrunCr, _, rfl, _⟩ :=
      (runsO_call_proc_iff rfl).mp hcallCr
    rw [hprocCr] at hprocCr'; injection hprocCr' with hbeq; subst hbeq
    have hvsCr : vsCr = [D + roffBuf, k, bWord] := by
      simp [WordRAM.evalArgsOut, Expr.evalOut, regs6] at hargsCr; exact hargsCr.symm
    subst hvsCr
    obtain ⟨_, hposCr_eq, _, hmemCr_eq⟩ :=
      runsO_priv_agree_on_subregion hrunCr hrunCr_buf rfl rfl (fun _ _ => rfl)
    have hpresCr_out : ∀ a, dictBufPriv (D + roffBuf) k (D + 3) a = false → stCr.mem a = stClr.mem a := by
      intro a ha
      obtain ⟨f2, hf2⟩ := hrunCr_buf
      have hfr := (execO_priv_frame hf2).2 stClr.mem (fun _ _ => rfl)
      obtain ⟨f1, hf1⟩ := hrunCr
      have ⟨_, hst_eq, _⟩ := Runs.det ⟨f1, execO_priv_to_exec hf1⟩ ⟨f2, execO_priv_to_exec hfr⟩
      have hm := congrArg (fun st => st.mem a) hst_eq
      simpa [ha] using hm
    have hstay_cr : DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
        (es.map (fun e => DictOp.insert e.1 e.2.1 e.2.2) ++ phaseOps) stCr.mem stCr.pos := by
      rw [hposCr_eq]; exact dictOpsStayFast_congr_mem hmemCr_eq hstay_ops
    have hfb0_cr : stCr.mem (D + roffBuf + 3) = 0 := by
      simpa [HDR_FALLBACK] using dictOpsStayFast_fb0 hstay_cr
    obtain ⟨_, hr9⟩ := step_assign_seq 0 hr8 (by
      simp [Expr.evalOut, regs6, BinOp.eval, h3_lt, hbuf3_lt, hpriv3, hfb0_cr])
    rcases runsO_seq_iff.mp hr9 with ⟨_, _, hcond0, _, _⟩ | ⟨stAfterLoop, _, _, _, hcond0, hr10, _⟩
    · exact absurd (runsO_outcome_eq_normal_of_noRet (by simp [stmtNoRet]) hcond0) (fun h => by cases h)
    obtain ⟨vc0, _, hec0, hbr0, _⟩ := runsO_cond_iff.mp hcond0
    have hvc0 : vc0 = 1 := by simp [Expr.evalOut, BinOp.eval, h1w] at hec0; exact hec0.symm
    subst hvc0; simp only [one_ne_zero, ↓reduceIte] at hbr0
    rcases runsO_seq_iff.mp hbr0 with ⟨_, _, ha_i, _, _⟩ | ⟨stLoop0, _, _, _, ha_i, hlp, _⟩
    · obtain ⟨_, _, hne, _, _, _⟩ := runsO_assign_iff.mp ha_i; cases hne
    obtain ⟨vi0, hei0, _, rfl, _, _⟩ := runsO_assign_iff.mp ha_i
    have hvi0 : vi0 = 0 := by simp [Expr.evalOut] at hei0; exact hei0.symm
    subst hvi0
    have hout_k1 : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffK1 k + j) = false := fun j _ => by
      unfold dictBufPriv roffBuf roffK1 RDICT_HDR_SIZE; simp; omega
    have hout_k2 : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffK2 k + j) = false := fun j _ => by
      unfold dictBufPriv roffBuf roffK2 RDICT_HDR_SIZE; simp; omega
    have hout_v : ∀ j < es.length, dictBufPriv (D + roffBuf) k (D + 3) (D + roffV k + j) = false := fun j _ => by
      unfold dictBufPriv roffBuf roffV RDICT_HDR_SIZE; simp; omega
    let stLoopB : State :=
      { stCr with regs := Function.update (Function.update (Function.update regs7 8 oCr.value) 9 0) 10 0 }
    obtain ⟨hfb_final, hstay_after⟩ := rdictTryRebuild_loop_stay R hParams hBound hPriv hes_le
      es.length 0 stLoopB _ (by omega)
      (by simp [stLoopB, regs7, regs6, startState]) (by simp [stLoopB, regs7, regs6])
      (by simp [stLoopB, regs7, regs6]) (by simp [stLoopB, regs7, regs6])
      (by simp [stLoopB, regs7, regs6]) (by simp [stLoopB]) (by simp [stLoopB])
      (fun j hj => (hpresCr_out _ (hout_k1 j hj)).trans (henum_k1 j hj))
      (fun j hj => (hpresCr_out _ (hout_k2 j hj)).trans (henum_k2 j hj))
      (fun j hj => (hpresCr_out _ (hout_v j hj)).trans (henum_v j hj))
      (by simpa using hstay_cr) hlp
    rcases runsO_seq_iff.mp hr10 with ⟨vret, _, hcond1, rfl, _⟩ | ⟨_, _, _, _, hcond1, _, _⟩
    · obtain ⟨vc1, _, hec1, hbr1, _⟩ := runsO_cond_iff.mp hcond1
      have hvc1 : vc1 = 1 := by simp [Expr.evalOut, hfb_final, BinOp.eval, h1w] at hec1; exact hec1.symm
      subst hvc1; simp only [one_ne_zero, ↓reduceIte] at hbr1
      obtain ⟨v1, he1, hvret, rfl, _, _⟩ := runsO_ret_iff.mp hbr1
      have hv1 : v1 = 1 := by simp [Expr.evalOut, h1w] at he1; exact he1.symm
      subst hv1; injection hvret with h'
      exact ⟨h', hstay_after⟩
    · obtain ⟨vc1, _, hec1, hbr1, _⟩ := runsO_cond_iff.mp hcond1
      have hvc1 : vc1 = 1 := by simp [Expr.evalOut, hfb_final, BinOp.eval, h1w] at hec1; exact hec1.symm
      subst hvc1; simp only [one_ne_zero, ↓reduceIte] at hbr1
      obtain ⟨_, _, hne, _, _, _⟩ := runsO_ret_iff.mp hbr1; cases hne

/-! ### 2. Fast-path operation bridge (`rdictCoreOp_runsO` and `rdictFastOp_runsO`) -/

/-- Encode a `DictOp` as a `(procIdx, args)` pair for `rdictModel` / `ExecDictSeq`. -/
def encodeDictOp (dp : RDictProcs) (D : ℕ) : DictOp → ℕ × List ℕ
  | .lookup k1 k2 => (dp.fLookup, [D, k1, k2])
  | .delete k1 k2 => (dp.fDelete, [D, k1, k2])
  | .insert k1 k2 val => (dp.fInsert, [D, k1, k2, val])

/-- Model return value and next `DictState` of `op` on `ds`. -/
def dictOpReturnVal (ds : Vizing.Dict.DictState) : DictOp → ℕ × Vizing.Dict.DictState
  | .lookup k1 k2 => (match ds (k1, k2) with | none => 0 | some v => v + 1, ds)
  | .delete k1 k2 => (0, Function.update ds (k1, k2) none)
  | .insert k1 k2 val => (0, Function.update ds (k1, k2) (some val))

/-- Side-conditions for a single `DictOp` to be valid on `ds`. -/
def DictOpValid (w k : ℕ) (ds : Vizing.Dict.DictState) : DictOp → Prop
  | .lookup k1 k2 =>
      k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ ∀ v, ds (k1, k2) = some v → v + 1 < 2 ^ w
  | .delete k1 k2 => k1 < 2 ^ w ∧ k2 < 2 ^ w
  | .insert k1 k2 val =>
      k1 < 2 ^ w ∧ k2 < 2 ^ w ∧ val < 2 ^ w ∧
      LiveCardLe (Function.update ds (k1, k2) (some val)) (k / 2)

theorem DictOpValid.wordsOk {w k : ℕ} {ds : Vizing.Dict.DictState} {op : DictOp}
    (h : DictOpValid w k ds op) : DictOpWordsOk w op := by
  cases op with
  | lookup _ _ => exact ⟨h.1, h.2.1⟩
  | delete _ _ => exact h
  | insert _ _ _ => exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem rdictPlainModel_encodeDictOp {w k : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {D : ℕ} {ds : Vizing.Dict.DictState} {op : DictOp} (hv : DictOpValid w k ds op) :
    rdictPlainModel w dp ds (encodeDictOp dp D op).1 (encodeDictOp dp D op).2 =
      some (dictOpReturnVal ds op) := by
  cases op with
  | lookup k1 k2 =>
    dsimp only [encodeDictOp, dictOpReturnVal, rdictPlainModel]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hdp.1.symm), ite_eq_left_iff.mpr (fun h => absurd rfl h)]
    cases hds : ds (k1, k2) with
    | none => rfl
    | some v => simp [hv.2.2 v hds]
  | delete k1 k2 =>
    dsimp only [encodeDictOp, dictOpReturnVal, rdictPlainModel]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hdp.2.2.1.symm),
        ite_eq_right_iff.mpr (fun h => absurd h hdp.2.2.2.2.2.1.symm),
        ite_eq_right_iff.mpr (fun h => absurd h hdp.2.2.2.2.2.2.2.1.symm),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]
  | insert k1 k2 val =>
    dsimp only [encodeDictOp, dictOpReturnVal, rdictPlainModel]
    rw [ite_eq_right_iff.mpr (fun h => absurd h hdp.2.1.symm),
        ite_eq_right_iff.mpr (fun h => absurd h hdp.2.2.2.2.1.symm),
        ite_eq_left_iff.mpr (fun h => absurd rfl h)]

/-- Execute a single core operation (`rdictLookupCore` / `rdictDeleteCore` / `rdictInsertCore`)
when `rs.opCount < k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0`. -/
theorem rdictCoreOp_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} {op : DictOp}
    (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    (hop : rs.opCount < k / 2) (hfb0 : rs.ms.hdr.getD HDR_FALLBACK 0 = 0)
    (hval : DictOpValid w k ds op) (pos : ℕ) (ω : ℕ → Bool) :
    let fCore := match op with
      | .lookup _ _ => R.fLookupCore
      | .delete _ _ => R.fDeleteCore
      | .insert _ _ _ => R.fInsertCore
    let args := (encodeDictOp dp D op).2
    let (u, ds') := dictOpReturnVal ds op
    ∃ bodyC oC stC cC rs',
      p.procs[fCore]? = some bodyC ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyC (startState args mem pos) () oC stC () cC ∧
      oC.value = u ∧ cC ≤ R.B.opConst + 80 ∧
      RDictHoldsIn w D k bWord isPriv rs' ds' stC.mem ∧
      rs'.opCount = rs.opCount + 1 ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → stC.mem a = mem a) ∧
      (k < K0 → rs'.ms.hdr.getD HDR_FALLBACK 0 = 0) ∧
      (∀ rest : List DictOp,
        DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          (op :: rest) mem pos →
        rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          rest stC.mem stC.pos) := by
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  have hbw_eq := hInv.hbWord_eq
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hlen0 : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hInv.hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hD2_lt : D + 2 < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hD3_lt : D + 3 < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hD4_lt : D + 4 < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have h2w : 2 < 2 ^ w := by have := hInv.hParams.2.1; omega
  have h3w : 3 < 2 ^ w := by have := hInv.hParams.2.1; omega
  have h4w : 4 < 2 ^ w := by have := hInv.hParams.2.1; omega
  have hpD2 : isPriv (D + 2) = true := hH.hPriv _ (by omega) (by unfold rdictMemSize dictMemSize; omega)
  have hpD4 : isPriv (D + 4) = true := hH.hPriv _ (by omega) (by unfold rdictMemSize dictMemSize; omega)
  obtain ⟨hhdr_at, hms_at, _, _, _⟩ := rdict_toList_sections hk_eq hInv.hWF hH.hList
  have hmem2 : mem (D + 2) = rs.opCount := by
    simpa [RDictState.hdrList] using hhdr_at 2 (by rw [RDictState.hdrList_length]; decide)
  have hmem4 : mem (D + 4) = D + roffBuf := by
    simpa [RDictState.hdrList] using hhdr_at 4 (by rw [RDictState.hdrList_length]; decide)
  have hout_D2 : dictBufPriv (D + roffBuf) k (D + 3) (D + 2) = false := by
    unfold dictBufPriv roffBuf RDICT_HDR_SIZE; simp
  cases op with
  | lookup k1 k2 =>
    obtain ⟨hk1, hk2, hv_lt⟩ := hval
    have hpre : ((rdictLookupCoreSpec w).withCost fun _ _ => R.B.opConst + 80).pre
        (rs, ds, k1, k2) [D, k1, k2] h0 ((R.B.opConst + 80 : ℕ) : ℤ) := by
      refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv, hk_eq ▸ hop, hfb0, hv_lt⟩, ?_⟩⟩
      rwa [rs.toAssn_eq_list hInv.hWF D]
    obtain ⟨bodyC, oC, stC, cC, hC', cC_rem, hprocC, hrunC, hqC, hinC, _, hcC, hpresC, hmemC⟩ :=
      meetsPriv_exec (rdictLookupCore_meetsPriv R.hLookupCore R.B) hpre hin0 hok0
        (by simp [hD_lt, hk1, hk2]) hH.hMem ω
    obtain ⟨hCa, hCb, cCa, cCb, hdC, rfl, rfl, hpostC, hgcC⟩ := hqC
    obtain ⟨D', hpostC'⟩ := (Assn.iSup_apply _ _ _).mp hpostC
    obtain ⟨rs', hpostC''⟩ := (Assn.iSup_apply _ _ _).mp hpostC'
    obtain ⟨⟨hargsC, hans_eq, hInv', hop', hfb', _⟩, hrs'_a⟩ := Assn.pure_mul_apply.mp hpostC''
    injection hargsC with hDeq; subst hDeq
    rw [hk_eq, hbw_eq] at hInv'
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_a
    have hnd : 0 ≤ cCa := Assn.noDebt_list _ _ _ _ hrs'_a
    have hgc0 : 0 ≤ cCb := hgcC
    refine ⟨bodyC, oC, stC, cC, rs', hprocC, hrunC, hans_eq, by omega,
      ⟨hInv', hH.hBound, hH.hPriv, Assn.listAt_of_list hrs'_a ((Heap.in_union hdC).mp hinC).1, hmemC⟩,
      hop', fun a ha => hpresC a (hdom0 a (by omega)), fun _ => hfb', fun rest hst => ?_⟩
    refine ⟨hfb', ?_⟩
    cases hst with
    | cons_lookup _ hprocLk hrunLk_buf hrest_stay =>
      rw [R.hLookupCore] at hprocC; injection hprocC with hbody; subst hbody
      unfold rdictLookupCore at hrunC
      obtain ⟨_, h1⟩ := step_assign_seq rs.opCount hrunC (by
        simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt, hpD2, hmem2])
      obtain ⟨_, h2⟩ := step_assign_seq (D + roffBuf) h1 (by
        simp [Expr.evalOut, startState, BinOp.eval, h4w, hD4_lt, hpD4, hmem4])
      rcases runsO_seq_iff.mp h2 with ⟨_, _, hcallLk, _, _⟩ | ⟨_, _, _, _, hcallLk, h3, _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hne, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallLk; cases hne
      obtain ⟨vsLk, bodyLk', oLk, stLk, cLk, hargsLk, hprocLk', hrunLk, _, rfl, _⟩ :=
        (runsO_call_proc_iff rfl).mp hcallLk
      rw [hprocLk] at hprocLk'; injection hprocLk' with hbl; subst hbl
      have hvsLk : vsLk = [D + roffBuf, k1, k2, D + 3] := by
        simp [WordRAM.evalArgsOut, Expr.evalOut, startState, BinOp.eval, h3w, hD3_lt] at hargsLk
        exact hargsLk.symm
      subst hvsLk
      obtain ⟨_, hpos_eq, _, hmem_eq⟩ :=
        runsO_priv_agree_on_subregion hrunLk hrunLk_buf rfl rfl (fun _ _ => rfl)
      have hpos3 : stC.pos = stLk.pos := by
        apply runsO_pos_eq_of_noRandNoCall _ h3
        simp [stmtNoRandNoCall]
      have hmem3 : ∀ a, a ≠ D + 2 → stC.mem a = stLk.mem a := by
        rcases runsO_seq_iff.mp h3 with ⟨_, _, hs, _, _⟩ | ⟨stS, _, _, _, hs, h4, _⟩
        · obtain ⟨_, _, _, _, _, hne, _, _, _⟩ := runsO_store_iff.mp hs; cases hne
        obtain ⟨xa, va, hea, _, _, _, hstS, _, _⟩ := runsO_store_iff.mp hs
        have hxa : xa = D + 2 := by
          simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt] at hea; exact hea.symm
        have hm4 : stC.mem = stS.mem := by
          apply runsO_mem_eq_of_noStoreNoCall _ h4
          simp [stmtNoStoreNoCall]
        intro a hne; simp [hm4, hstS, hxa, hne]
      rw [hpos3, hpos_eq]
      exact dictOpsStayFast_congr_mem (fun a ha => by
        have hne : a ≠ D + 2 := fun h => by rw [h, hout_D2] at ha; cases ha
        exact (hmem3 a hne).trans (hmem_eq a ha)) hrest_stay
  | delete k1 k2 =>
    obtain ⟨hk1, hk2⟩ := hval
    have hpre : ((rdictDeleteCoreSpec w).withCost fun _ _ => R.B.opConst + 60).pre
        (rs, ds, k1, k2) [D, k1, k2] h0 ((R.B.opConst + 60 : ℕ) : ℤ) := by
      refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv, hk_eq ▸ hop, hfb0⟩, ?_⟩⟩
      rwa [rs.toAssn_eq_list hInv.hWF D]
    obtain ⟨bodyC, oC, stC, cC, hC', cC_rem, hprocC, hrunC, hqC, hinC, _, hcC, hpresC, hmemC⟩ :=
      meetsPriv_exec (rdictDeleteCore_meetsPriv R.hDeleteCore R.B) hpre hin0 hok0
        (by simp [hD_lt, hk1, hk2]) hH.hMem ω
    obtain ⟨hCa, hCb, cCa, cCb, hdC, rfl, rfl, hpostC, hgcC⟩ := hqC
    obtain ⟨D', hpostC'⟩ := (Assn.iSup_apply _ _ _).mp hpostC
    obtain ⟨rs', hpostC''⟩ := (Assn.iSup_apply _ _ _).mp hpostC'
    obtain ⟨⟨hargsC, hret0, hInv', hop', hfb', _⟩, hrs'_a⟩ := Assn.pure_mul_apply.mp hpostC''
    injection hargsC with hDeq; subst hDeq
    rw [hk_eq, hbw_eq] at hInv'
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_a
    have hnd : 0 ≤ cCa := Assn.noDebt_list _ _ _ _ hrs'_a
    have hgc0 : 0 ≤ cCb := hgcC
    refine ⟨bodyC, oC, stC, cC, rs', hprocC, hrunC, hret0, by omega,
      ⟨hInv', hH.hBound, hH.hPriv, Assn.listAt_of_list hrs'_a ((Heap.in_union hdC).mp hinC).1, hmemC⟩,
      hop', fun a ha => hpresC a (hdom0 a (by omega)), fun _ => hfb', fun rest hst => ?_⟩
    refine ⟨hfb', ?_⟩
    cases hst with
    | cons_delete _ hprocDel hrunDel_buf hrest_stay =>
      rw [R.hDeleteCore] at hprocC; injection hprocC with hbody; subst hbody
      unfold rdictDeleteCore at hrunC
      obtain ⟨_, h1⟩ := step_assign_seq rs.opCount hrunC (by
        simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt, hpD2, hmem2])
      obtain ⟨_, h2⟩ := step_assign_seq (D + roffBuf) h1 (by
        simp [Expr.evalOut, startState, BinOp.eval, h4w, hD4_lt, hpD4, hmem4])
      rcases runsO_seq_iff.mp h2 with ⟨_, _, hcallDel, _, _⟩ | ⟨_, _, _, _, hcallDel, h3, _⟩
      · obtain ⟨_, _, _, _, _, _, _, _, hne, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallDel; cases hne
      obtain ⟨vsDel, bodyDel', oDel, stDel, cDel, hargsDel, hprocDel', hrunDel, _, rfl, _⟩ :=
        (runsO_call_proc_iff rfl).mp hcallDel
      rw [hprocDel] at hprocDel'; injection hprocDel' with hbd; subst hbd
      have hvsDel : vsDel = [D + roffBuf, k1, k2] := by
        simp [WordRAM.evalArgsOut, Expr.evalOut, startState] at hargsDel; exact hargsDel.symm
      subst hvsDel
      obtain ⟨_, hpos_eq, _, hmem_eq⟩ :=
        runsO_priv_agree_on_subregion hrunDel hrunDel_buf rfl rfl (fun _ _ => rfl)
      rcases runsO_seq_iff.mp h3 with ⟨_, _, hs, _, _⟩ | ⟨stS, _, _, _, hs, h4, _⟩
      · obtain ⟨_, _, _, _, _, hne, _, _, _⟩ := runsO_store_iff.mp hs; cases hne
      obtain ⟨xa, va, hea, _, _, _, hstS, _, _⟩ := runsO_store_iff.mp hs
      have hxa : xa = D + 2 := by
        simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt] at hea; exact hea.symm
      obtain ⟨_, _, _, hstC, _, _⟩ := runsO_ret_iff.mp h4
      rw [hstC, hstS, hxa]; dsimp only; rw [hpos_eq]
      exact dictOpsStayFast_congr_mem (fun a ha => by
        have hne : a ≠ D + 2 := fun h => by rw [h, hout_D2] at ha; cases ha
        simpa [Function.update_of_ne hne] using hmem_eq a ha) hrest_stay
  | insert k1 k2 val =>
    obtain ⟨hk1, hk2, hv, hlive'⟩ := hval
    have hpre : ((rdictInsertCoreSpec w).withCost fun _ _ => R.B.opConst + 60).pre
        (rs, ds, k1, k2, val) [D, k1, k2, val] h0 ((R.B.opConst + 60 : ℕ) : ℤ) := by
      refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
        by dsimp; omega, ?_, rfl, rfl⟩
      refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv, hk_eq ▸ hop, hfb0, hk_eq ▸ hlive'⟩, ?_⟩⟩
      rwa [rs.toAssn_eq_list hInv.hWF D]
    obtain ⟨bodyC, oC, stC, cC, hC', cC_rem, hprocC, hrunC, hqC, hinC, _, hcC, hpresC, hmemC⟩ :=
      meetsPriv_exec (rdictInsertCore_meetsPriv R.hInsertCore R.B) hpre hin0 hok0
        (by simp [hD_lt, hk1, hk2, hv]) hH.hMem ω
    obtain ⟨hCa, hCb, cCa, cCb, hdC, rfl, rfl, hpostC, hgcC⟩ := hqC
    obtain ⟨D', hpostC'⟩ := (Assn.iSup_apply _ _ _).mp hpostC
    obtain ⟨rs', hpostC''⟩ := (Assn.iSup_apply _ _ _).mp hpostC'
    obtain ⟨⟨hargsC, hret0, hInv', hop', _⟩, hrs'_a⟩ := Assn.pure_mul_apply.mp hpostC''
    injection hargsC with hDeq; subst hDeq
    rw [hk_eq, hbw_eq] at hInv'
    rw [rs'.toAssn_eq_list hInv'.hWF D] at hrs'_a
    have hnd : 0 ≤ cCa := Assn.noDebt_list _ _ _ _ hrs'_a
    have hgc0 : 0 ≤ cCb := hgcC
    have hlist' : ListAt stC.mem D (rs'.toList D) :=
      Assn.listAt_of_list hrs'_a ((Heap.in_union hdC).mp hinC).1
    have hfb'_eq_mem : rs'.ms.hdr.getD HDR_FALLBACK 0 = stC.mem (D + roffBuf + HDR_FALLBACK) := by
      have hms'_at := (rdict_toList_sections hInv'.hk_eq hInv'.hWF hlist').2.1
      simpa [HDR_FALLBACK] using (dictMem_hdr_fb_eq_mem (hInv'.hk_eq ▸ hInv'.hWF.1) hms'_at).symm
    rw [R.hInsertCore] at hprocC; injection hprocC with hbody; subst hbody
    have hunpack := hrunC
    unfold rdictInsertCore at hunpack
    obtain ⟨_, h1⟩ := step_assign_seq rs.opCount hunpack (by
      simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt, hpD2, hmem2])
    obtain ⟨_, h2⟩ := step_assign_seq (D + roffBuf) h1 (by
      simp [Expr.evalOut, startState, BinOp.eval, h4w, hD4_lt, hpD4, hmem4])
    rcases runsO_seq_iff.mp h2 with ⟨_, _, hcallIns, _, _⟩ | ⟨_, _, _, _, hcallIns, h3, _⟩
    · obtain ⟨_, _, _, _, _, _, _, _, hne, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallIns; cases hne
    obtain ⟨vsIns, bodyIns', oIns, stIns, cIns, hargsIns, hprocIns', hrunIns, _, rfl, _⟩ :=
      (runsO_call_proc_iff rfl).mp hcallIns
    have hvsIns : vsIns = [D + roffBuf, k1, k2, val] := by
      simp [WordRAM.evalArgsOut, Expr.evalOut, startState] at hargsIns; exact hargsIns.symm
    subst hvsIns
    rcases runsO_seq_iff.mp h3 with ⟨_, _, hs, _, _⟩ | ⟨stS, _, _, _, hs, h4, _⟩
    · obtain ⟨_, _, _, _, _, hne, _, _, _⟩ := runsO_store_iff.mp hs; cases hne
    obtain ⟨xa, va, hea, _, _, _, hstS, _, _⟩ := runsO_store_iff.mp hs
    have hxa : xa = D + 2 := by
      simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt] at hea; exact hea.symm
    obtain ⟨_, _, _, hstC, _, _⟩ := runsO_ret_iff.mp h4
    refine ⟨rdictInsertCore R.fInsert, oC, stC, cC, rs', R.hInsertCore, hrunC, hret0, by omega,
      ⟨hInv', hH.hBound, hH.hPriv, hlist', hmemC⟩, hop',
      fun a ha => hpresC a (hdom0 a (by omega)), ?_, ?_⟩
    · -- `k < K0 → rs'.ms.hdr.getD HDR_FALLBACK 0 = 0`
      intro hk_small
      have hms_len : rs.ms.toList.length = dictMemSize k := by rw [DictMemState.toList_length hInv.hWF.1, hk_eq]
      obtain ⟨hm0, hlm0, hinm0, hokm0, _⟩ := exists_list_heap_priv (w := w) hms_at
        (by have := hH.hBound; unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize RDICT_HDR_SIZE at this; omega)
        (fun a ha1 ha2 => hH.hPriv a (by unfold roffBuf at ha1; omega)
          (by unfold roffBuf RDICT_HDR_SIZE at ha2; unfold rdictMemSize RDICT_HDR_SIZE; omega))
      have hsmall_ms : ∀ s, rs.ms ≠ .big s := fun s hs => by
        have := hInv.hFull.1.hShape; rw [hs] at this; dsimp only [DictMemState.ShapeOk] at this; omega
      have hpre_ins : ((dictInsertSpec w).withCost fun x _ =>
          (if x.2.1.isFast then R.B.K_ff + R.B.K_inf
           else R.B.K_ps * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160).pre
          (k, rs.ms, k1, k2, val, fun _ => True) [D + roffBuf, k1, k2, val] hm0
          (((if rs.ms.isFast then R.B.K_ff + R.B.K_inf
             else R.B.K_ps * (rs.ms.hdr.getD HDR_POOLLEN 0 + 1)) + 160 : ℕ) : ℤ) := by
        refine ⟨hm0, Heap.empty, 0, _, Heap.disjoint_empty_right hm0, (Heap.union_empty hm0).symm,
          by dsimp; omega, ?_, rfl, rfl⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr ⟨?_, ?_⟩⟩
        · refine ⟨rfl, hInv.hFull.toFindReady, hInv.hFull.findEntryVal_bound k1 k2,
            fun _ => hInv.plen_lt_of_opCount_lt hop, ?_⟩
          cases hms : rs.ms with | small _ => trivial | big s => exact absurd hms (hsmall_ms s)
        · rwa [DictMemState.toAssn_eq_list hInv.hFull.1.hwf (D + roffBuf)]
      have hbuf_lt : D + roffBuf < 2 ^ w := by
        have := hH.hBound; unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at this; omega
      obtain ⟨bodyI0, oI0, stI0, cI0, _, _, hprocI0, hrunI0, hqI0, hinI0, _, _, _, _⟩ :=
        meetsPriv_exec R.B.hInsert hpre_ins hinm0 hokm0 (by simp [hbuf_lt, hk1, hk2, hv]) hH.hMem ω
      rw [hprocI0] at hprocIns'; injection hprocIns' with hbi0; subst hbi0
      obtain ⟨_, rfl, _, _⟩ := hrunIns.det hrunI0
      obtain ⟨hI0a, _, _, _, hdI0, rfl, _, hpostI0, _⟩ := hqI0
      obtain ⟨pBuf', hpostI0'⟩ := (Assn.iSup_apply _ _ _).mp hpostI0
      obtain ⟨ms0', hpostI0''⟩ := (Assn.iSup_apply _ _ _).mp hpostI0'
      obtain ⟨⟨hargsI0, _, hms0'_wf, hInsPost0⟩, hms0'_a⟩ := Assn.pure_mul_apply.mp hpostI0''
      injection hargsI0 with hpBuf_eq; subst hpBuf_eq
      have hfb0' := dictInsertPost_small_fb0 hsmall_ms hfb0 hInsPost0
      rw [DictMemState.toAssn_eq_list hms0'_wf (D + roffBuf)] at hms0'_a
      have hfb_stI0 : stIns.mem (D + roffBuf + 3) = 0 :=
        (dictMem_hdr_fb_eq_mem hms0'_wf (Assn.listAt_of_list hms0'_a ((Heap.in_union hdI0).mp hinI0).1)).trans hfb0'
      rw [hfb'_eq_mem, hstC, hstS, hxa]
      have hne : D + roffBuf + 3 ≠ D + 2 := by unfold roffBuf; omega
      simpa [HDR_FALLBACK, Function.update_of_ne hne] using hfb_stI0
    · -- `DictOpsStayFast` coupling
      intro rest hst
      cases hst with
      | cons_insert _ hprocIns hrunIns_buf hrest_stay =>
        rw [hprocIns] at hprocIns'; injection hprocIns' with hbi; subst hbi
        obtain ⟨_, hpos_eq, _, hmem_eq⟩ :=
          runsO_priv_agree_on_subregion hrunIns hrunIns_buf rfl rfl (fun _ _ => rfl)
        have hstay_next : DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
            rest stC.mem stC.pos := by
          rw [hstC, hstS, hxa]; dsimp only; rw [hpos_eq]
          exact dictOpsStayFast_congr_mem (fun a ha => by
            have hne : a ≠ D + 2 := fun h => by rw [h, hout_D2] at ha; cases ha
            simpa [Function.update_of_ne hne] using hmem_eq a ha) hrest_stay
        have hfb_mem : stC.mem (D + roffBuf + HDR_FALLBACK) = 0 := by cases hstay_next <;> assumption
        exact ⟨hfb'_eq_mem.trans hfb_mem, hstay_next⟩

/-- **Fast-path `rdictLookup`/`rdictDelete`/`rdictInsert` execution**: when `rs.opCount < k / 2`
and `rs.ms.hdr.getD HDR_FALLBACK 0 = 0`, the full entry point runs in `≤ R.B.opConst + 200` steps
under `Oracle.priv (fun a => !isPriv a)`, stays fast in small mode and under `DictOpsStayFast`,
and produces an `ExecDictSeq.cons` step via `ExecDictSeq.cons_of_runsO_priv`. -/
theorem rdictFastOp_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} {op : DictOp}
    (hH : RDictHoldsIn w D k bWord isPriv rs ds mem)
    (hop : rs.opCount < k / 2) (hfb0 : rs.ms.hdr.getD HDR_FALLBACK 0 = 0)
    (hval : DictOpValid w k ds op) (pos : ℕ) (ω : ℕ → Bool) :
    let (f, args) := encodeDictOp dp D op
    let (u, ds') := dictOpReturnVal ds op
    ∃ body st' c rs',
      p.procs[f]? = some body ∧
      RunsO (Oracle.priv fun a => !isPriv a) w p ω body (startState args mem pos) ()
        (.returned u) st' () c ∧
      c ≤ R.B.opConst + 200 ∧
      RDictHoldsIn w D k bWord isPriv rs' ds' st'.mem ∧
      rs'.opCount = rs.opCount + 1 ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st'.mem a = mem a) ∧
      (k < K0 → rs'.ms.hdr.getD HDR_FALLBACK 0 = 0) ∧
      (∀ rest : List DictOp,
        DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          (op :: rest) mem pos →
        rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
          rest st'.mem st'.pos) ∧
      (∀ restOps mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds' restOps st'.mem st'.pos mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds ((f, args) :: restOps) mem pos mem₂ pos₂ (c + c₂)) := by
  obtain ⟨oN, stN, cN, hrunN, hneed0, hposN, hmemN_eq, hcN⟩ := rdictNeedRebuild_runsO R hH pos ω
  have hneed_eq0 : oN.value = 0 := by
    rw [hneed0, ite_eq_left_iff.mpr (fun h => absurd ⟨hop, hfb0⟩ h)]
  let stN1 : State := { stN with regs := Function.update (startState [D] mem pos).regs 1 oN.value }
  have hcallN : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 1 R.fNeedRebuild [.reg 0]) (startState [D] mem pos) () .normal stN1 ()
      (argsSize [.reg 0] + cN + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D], rdictNeedRebuild, oN, stN, cN,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hNeedRebuild, hrunN, rfl, rfl, rfl⟩
  have hcondN : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.cond (.reg 1) (.call 2 R.fRebuild [.reg 0]) .nop) stN1 () .normal stN1 ()
      ((Expr.reg 1).size + 1 + 1) :=
    runsO_cond_iff.mpr ⟨0, 1, by simp [Expr.evalOut, stN1, hneed_eq0], by simp [runsO_nop_iff], rfl⟩
  have hretN : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stN1 ()
      (.returned 0) stN1 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  have hrunEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictEnsureFast R.fNeedRebuild R.fRebuild) (startState [D] mem pos) ()
      (.returned 0) stN1 ()
      ((argsSize [.reg 0] + cN + 1) + (((Expr.reg 1).size + 1 + 1) + ((Expr.const 0).size + 1) + 1) + 1) := by
    unfold rdictEnsureFast
    exact runsO_seq_iff.mpr (Or.inr ⟨stN1, (), _, _, hcallN,
      runsO_seq_iff.mpr (Or.inr ⟨stN1, (), _, _, hcondN, hretN, rfl⟩), rfl⟩)
  obtain ⟨bodyC, oC, stC, cC, rs', hprocC, hrunC, hansC, hcC, hH', hop', hpresC, hsmall', hstay'⟩ :=
    rdictCoreOp_runsO R hH hop hfb0 hval pos ω
  have hstN1_mem : stN1.mem = mem := hmemN_eq
  have hstN1_pos : stN1.pos = pos := hposN
  have hM := rdictPlainModel_encodeDictOp R.hDistinct (D := D) hval
  cases op with
  | lookup k1 k2 =>
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hrunC hansC hH' hM ⊢
    let stE := { stN1 with regs := Function.update (startState [D, k1, k2] mem pos).regs 3 0 }
    let stF := { stC with regs := Function.update stE.regs 4 oC.value }
    have hcallE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fEnsureFast [.reg 0]) (startState [D, k1, k2] mem pos) () .normal stE () _ :=
      (runsO_call_proc_iff rfl).mpr ⟨[D], _, .returned 0, stN1, _,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fLookupCore [.reg 0, .reg 1, .reg 2]) stE () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE, startState], hprocC,
        by simpa [stE, hstN1_mem, hstN1_pos] using hrunC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.reg 4)) stF ()
        (.returned (match ds (k1, k2) with | none => 0 | some v => v + 1)) stF ()
        ((Expr.reg 4).size + 1) :=
      runsO_ret_iff.mpr ⟨_, by simp only [Expr.evalOut, stF, Function.update_self]; rw [hansC],
        rfl, rfl, rfl, rfl⟩
    let cEns := (argsSize [.reg 0] + cN + 1) + (((Expr.reg 1).size + 1 + 1) + ((Expr.const 0).size + 1) + 1) + 1
    let cAll := (argsSize [.reg 0] + cEns + 1) + ((argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) + ((Expr.reg 4).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictLookup R.fEnsureFast R.fLookupCore) (startState [D, k1, k2] mem pos) ()
        (.returned (match ds (k1, k2) with | none => 0 | some v => v + 1)) stF () cAll := by
      unfold rdictLookup
      exact runsO_seq_iff.mpr (Or.inr ⟨stE, (), _, _, hcallE,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨_, stF, cAll, rs', R.hLookup, hrunAll, ?_, hH', hop', hpresC, hsmall', hstay',
      fun _ _ _ _ htail => ExecDictSeq.cons_of_runsO_priv hM R.hLookup hrunAll rfl htail⟩
    simp only [cAll, cEns, argsSize, Expr.size]; omega
  | delete k1 k2 =>
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hrunC hansC hH' hM ⊢
    let stE := { stN1 with regs := Function.update (startState [D, k1, k2] mem pos).regs 3 0 }
    let stF := { stC with regs := Function.update stE.regs 3 oC.value }
    have hcallE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fEnsureFast [.reg 0]) (startState [D, k1, k2] mem pos) () .normal stE () _ :=
      (runsO_call_proc_iff rfl).mpr ⟨[D], _, .returned 0, stN1, _,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fDeleteCore [.reg 0, .reg 1, .reg 2]) stE () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE, startState], hprocC,
        by simpa [stE, hstN1_mem, hstN1_pos] using hrunC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stF ()
        (.returned 0) stF () ((Expr.const 0).size + 1) :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
    let cEns := (argsSize [.reg 0] + cN + 1) + (((Expr.reg 1).size + 1 + 1) + ((Expr.const 0).size + 1) + 1) + 1
    let cAll := (argsSize [.reg 0] + cEns + 1) + ((argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) + ((Expr.const 0).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictDelete R.fEnsureFast R.fDeleteCore) (startState [D, k1, k2] mem pos) ()
        (.returned 0) stF () cAll := by
      unfold rdictDelete
      exact runsO_seq_iff.mpr (Or.inr ⟨stE, (), _, _, hcallE,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨_, stF, cAll, rs', R.hDelete, hrunAll, ?_, hH', hop', hpresC, hsmall', hstay',
      fun _ _ _ _ htail => ExecDictSeq.cons_of_runsO_priv hM R.hDelete hrunAll rfl htail⟩
    simp only [cAll, cEns, argsSize, Expr.size]; omega
  | insert k1 k2 val =>
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hrunC hansC hH' hM ⊢
    let stE := { stN1 with regs := Function.update (startState [D, k1, k2, val] mem pos).regs 4 0 }
    let stF := { stC with regs := Function.update stE.regs 4 oC.value }
    have hcallE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fEnsureFast [.reg 0]) (startState [D, k1, k2, val] mem pos) () .normal stE () _ :=
      (runsO_call_proc_iff rfl).mpr ⟨[D], _, .returned 0, stN1, _,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fInsertCore [.reg 0, .reg 1, .reg 2, .reg 3]) stE () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[D, k1, k2, val], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE, startState], hprocC,
        by simpa [stE, hstN1_mem, hstN1_pos] using hrunC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stF ()
        (.returned 0) stF () ((Expr.const 0).size + 1) :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
    let cEns := (argsSize [.reg 0] + cN + 1) + (((Expr.reg 1).size + 1 + 1) + ((Expr.const 0).size + 1) + 1) + 1
    let cAll := (argsSize [.reg 0] + cEns + 1) + ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + cC + 1) + ((Expr.const 0).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictInsert R.fEnsureFast R.fInsertCore) (startState [D, k1, k2, val] mem pos) ()
        (.returned 0) stF () cAll := by
      unfold rdictInsert
      exact runsO_seq_iff.mpr (Or.inr ⟨stE, (), _, _, hcallE,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨_, stF, cAll, rs', R.hInsert, hrunAll, ?_, hH', hop', hpresC, hsmall', hstay',
      fun _ _ _ _ htail => ExecDictSeq.cons_of_runsO_priv hM R.hInsert hrunAll rfl htail⟩
    simp only [cAll, cEns, argsSize, Expr.size]; omega

end Vizing.DictWrap
