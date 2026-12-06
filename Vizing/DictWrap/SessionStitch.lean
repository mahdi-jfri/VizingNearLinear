module

public import Vizing.DictWrap.AttemptAnalysis
import Mathlib.Tactic

/-!
# Stitching attempt traces into `ExecDictSeq`

Converts any terminating sequence of `RAttemptRun` transitions for a session `s : RDictSession`
into a genuine `ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (s.encodeOps dp) ...` derivation
whose real WordRAM step cost is bounded by the sum of attempt costs (`cReal ≤ cTot`).

## Main definitions and results

* `execDictSeq_append`: concatenates two `ExecDictSeq` derivations along `DictModel.runSeq`.
* `AttemptTrace`: `n`-step sequence of `RAttemptRun` transitions from `(mode, mem, pos)` to `.done`.
* `rdictModel_session_runSeq`: evaluates `(rdictModel w dp).runSeq ds₀ (s.encodeOps dp)`.
* `stitchSession_execDictSeq`: given `RDictZeroIn w s.D s.k isPriv mem₀`, the deterministic
  `rdictInitSetup` output `memS`, and an `AttemptTrace` from `(.initWait, memS, pos₀)` to `.done`
  with cost `cTot`, produces `ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (s.encodeOps dp)
  mem₀ pos₀ mem₂ pos₂ cReal` with `cReal ≤ cTot`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9
open scoped ENNReal

namespace Vizing.DictWrap

/-! ### 1. `ExecDictSeq` concatenation and model evaluation of a session -/

theorem execDictSeq_append {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    {M : DictModel σ} {ωH : ℕ → Bool} {ds₀ ds₁ : σ} {ops₁ ops₂ : List (ℕ × List ℕ)}
    {mem₀ mem₁ mem₂ : ℕ → ℕ} {pos₀ pos₁ pos₂ c₁ c₂ : ℕ}
    (h₁ : ExecDictSeq w p isPriv M ωH ds₀ ops₁ mem₀ pos₀ mem₁ pos₁ c₁)
    (hM : M.runSeq ds₀ ops₁ = some ds₁)
    (h₂ : ExecDictSeq w p isPriv M ωH ds₁ ops₂ mem₁ pos₁ mem₂ pos₂ c₂) :
    ExecDictSeq w p isPriv M ωH ds₀ (ops₁ ++ ops₂) mem₀ pos₀ mem₂ pos₂ (c₁ + c₂) := by
  induction h₁ with
  | nil ds mem pos =>
    simp only [DictModel.runSeq, Option.some.injEq] at hM
    subst hM; simpa using h₂
  | cons hstep hproc hrun hval hpres hframe hrest ih =>
    simp only [DictModel.runSeq, hstep] at hM
    rw [List.cons_append, Nat.add_assoc]
    exact .cons hstep hproc hrun hval hpres hframe (ih hM h₂)

theorem rdictPlainModel_init {w : ℕ} {dp : RDictProcs} (ds : Vizing.Dict.DictState) (D k bWord : ℕ) :
    rdictPlainModel w dp ds dp.fInit [D, k, bWord] = some (0, Vizing.Dict.DictState.empty) := by
  simp [rdictPlainModel]

theorem rdictPlainModel_clear {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (ds : Vizing.Dict.DictState) (D : ℕ) :
    rdictPlainModel w dp ds dp.fClear [D] = some (0, Vizing.Dict.DictState.empty) := by
  rcases hdp with ⟨_, _, _, h1, _, _, h2, _, h3, h4⟩
  simp [rdictPlainModel, h1.symm, h2.symm, h3.symm, h4.symm]

theorem rdictPlainModel_runSeq_ops {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {s : RDictSession}
    (hOps : s.OpsValid w) :
    ∀ (idx : ℕ) (_hidx : idx ≤ s.ops.length),
      (rdictPlainModel w dp).runSeq (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
        ((s.ops.drop idx).map (encodeDictOp dp s.D)) =
      some (dictEvalPrefix Vizing.Dict.DictState.empty s.ops) := by
  intro idx
  induction hrem : s.ops.length - idx generalizing idx with
  | zero =>
    intro hidx
    have heq : idx = s.ops.length := by omega
    subst heq
    simp [DictModel.runSeq]
  | succ rem ih =>
    intro hidx
    have hi : idx < s.ops.length := by omega
    rw [List.drop_eq_getElem_cons hi, List.map_cons, DictModel.runSeq,
      rdictPlainModel_encodeDictOp hdp (hOps idx hi)]
    dsimp only
    have hds := (dictEvalPrefix_take_succ Vizing.Dict.DictState.empty s.ops hi).symm
    rw [hds]
    exact ih (idx + 1) (by omega) (by omega)

theorem rdictPlainModel_session_runSeq {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {s : RDictSession} (hOps : s.OpsValid w) (ds₀ : Vizing.Dict.DictState) :
    (rdictPlainModel w dp).runSeq ds₀ (s.encodeOps dp) =
      some (if s.hasClear then Vizing.Dict.DictState.empty
            else dictEvalPrefix Vizing.Dict.DictState.empty s.ops) := by
  unfold RDictSession.encodeOps
  simp only [DictModel.runSeq, rdictPlainModel_init]
  have h1 := rdictPlainModel_runSeq_ops hdp hOps 0 (Nat.zero_le _)
  simp only [List.take_zero, dictEvalPrefix, List.drop_zero] at h1
  cases hclr : s.hasClear with
  | false => simpa using h1
  | true =>
    have hrun_app : ∀ (ds : Vizing.Dict.DictState) (xs ys : List (ℕ × List ℕ)) (ds₁ : Vizing.Dict.DictState),
        (rdictPlainModel w dp).runSeq ds xs = some ds₁ →
        (rdictPlainModel w dp).runSeq ds (xs ++ ys) = (rdictPlainModel w dp).runSeq ds₁ ys := by
      intro ds xs ys ds₁ hxs
      induction xs generalizing ds with
      | nil => simp only [DictModel.runSeq, Option.some.injEq] at hxs; subst hxs; rfl
      | cons x xs ih =>
        simp only [DictModel.runSeq] at hxs ⊢
        cases hst : rdictPlainModel w dp ds x.1 x.2 with
        | none => rw [hst] at hxs; cases hxs
        | some p => rw [hst] at hxs; rw [List.cons_append, DictModel.runSeq, hst]; exact ih p.2 hxs
    simp only [↓reduceIte]
    rw [hrun_app _ _ [(dp.fClear, [s.D])] _ h1]
    simp [DictModel.runSeq, rdictPlainModel_clear hdp]

/-! ### 2. Step-indexed attempt trace and `FastPhaseRun` emission helper -/

/-- An `n`-step sequence of `RAttemptRun` transitions from `(mode, mem, pos)` reaching `.done` at
`(mem₂, pos₂)` with total attempt cost `c`. -/
inductive AttemptTrace {w : ℕ} {p : Program} {dp : RDictProcs} (R : RDictPlaced w p dp)
    (isPriv : ℕ → Bool) (s : RDictSession) (ω : ℕ → Bool) :
    ℕ → SessMode → (ℕ → ℕ) → ℕ → (ℕ → ℕ) → ℕ → ℕ → Prop
  | done {mem : ℕ → ℕ} {pos : ℕ} :
      AttemptTrace R isPriv s ω 0 .done mem pos mem pos 0
  | step {n : ℕ} {mode mode' : SessMode} {mem mem' mem₂ : ℕ → ℕ} {pos pos' pos₂ c₁ c₂ : ℕ}
      {ok : Bool} :
      RAttemptRun R isPriv s ω mode mem pos ok mode' mem' pos' c₁ →
      AttemptTrace R isPriv s ω n mode' mem' pos' mem₂ pos₂ c₂ →
      AttemptTrace R isPriv s ω (n + 1) mode mem pos mem₂ pos₂ (c₁ + c₂)

/-- An `AttemptTrace` starting at `.done` leaves `mem` and `pos` unchanged. -/
theorem AttemptTrace.of_done {w : ℕ} {p : Program} {dp : RDictProcs} {R : RDictPlaced w p dp}
    {isPriv : ℕ → Bool} {s : RDictSession} {ω : ℕ → Bool}
    {n pos pos₂ c : ℕ} {mem mem₂ : ℕ → ℕ}
    (h : AttemptTrace R isPriv s ω n .done mem pos mem₂ pos₂ c) :
    mem₂ = mem ∧ pos₂ = pos := by
  induction n generalizing mem pos c with
  | zero => cases h; exact ⟨rfl, rfl⟩
  | succ n ih =>
    cases h with
    | step hrun hrest =>
      cases hrun with
      | done => exact ih hrest

/-- Lift a `FastPhaseRun` into an `ExecDictSeq` prefix emitter using `fastPhaseRun_exists` and
`FastPhaseRun.det`. -/
private theorem fastPhaseRun_emit_execDictSeq {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv)
    {idx : ℕ} {rs : RDictState} {mem : ℕ → ℕ} {pos idx' opCount' pos' c : ℕ} {mem' : ℕ → ℕ}
    {ω : ℕ → Bool}
    (hidx : idx ≤ s.ops.length) (hop : rs.opCount ≤ s.k / 2)
    (hH : RDictHoldsIn w s.D s.k s.bWord isPriv rs
      (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) mem)
    (hfpr : FastPhaseRun w p dp isPriv s ω idx rs.opCount mem pos idx' opCount' mem' pos' c) :
    ∃ rs',
      idx ≤ idx' ∧ idx' ≤ s.ops.length ∧
      RDictHoldsIn w s.D s.k s.bWord isPriv rs'
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx')) mem' ∧
      (∀ restOps mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx'))
          restOps mem' pos' mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
          (((s.ops.drop idx).take (idx' - idx)).map (encodeDictOp dp s.D) ++ restOps)
          mem pos mem₂ pos₂ (c + c₂)) := by
  obtain ⟨idx₁, op₁, mem₁, pos₁, c₁, rs₁, hfpr₁, hle₁, hidx₁, _, _, _, hH₁, _, _, _, _, _, hseq₁⟩ :=
    fastPhaseRun_exists R hV (s.k / 2 - rs.opCount) idx rs mem pos ω hidx hop rfl hH
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hfpr.det hfpr₁
  exact ⟨rs₁, hle₁, hidx₁, hH₁, hseq₁⟩

/-! ### 3. Loop stitching for `rdictInit` and `rdictRebuild` -/

/-- Stitch a sequence of failing `rdictTryCreate` attempts followed by one succeeding
`rdictTryCreate` into a complete `RunsO` of the `while ok == 0 { ok := fTryCr(...) }` loop inside
`rdictInit`. -/
private theorem stitch_init_loop {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) {ω : ℕ → Bool}
    {mem₂ : ℕ → ℕ} {pos₂ : ℕ} :
    ∀ {n : ℕ} {mode : SessMode} {mem : ℕ → ℕ} {pos cTot : ℕ},
      AttemptTrace R isPriv s ω n mode mem pos mem₂ pos₂ cTot →
      mode = .initWait →
      InitWaitInv w s mem →
      ∀ (regs : ℕ → ℕ),
        regs 1 = s.k → regs 2 = s.bWord → regs 4 = s.D + roffBuf → regs 5 = 0 →
        ∃ (stL : State) (cL : ℕ) (idx' opCount' posF cF posT cT nRest cRest : ℕ)
          (memF memT : ℕ → ℕ) (mode' : SessMode) (rs0 : RDictState),
          RunsO (Oracle.priv fun a => !isPriv a) w p ω
            (.loop (.bin .eq (.reg 5) (.const 0)) (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]))
            ⟨mem, regs, pos⟩ () .normal stL () cL ∧
          cL + 160 + cF + cT + cRest ≤ cTot ∧
          RDictHoldsIn w s.D s.k s.bWord isPriv rs0
            (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take 0)) stL.mem ∧
          rs0.opCount = 0 ∧
          FastPhaseRun w p dp isPriv s ω 0 0 stL.mem stL.pos idx' opCount' memF posF cF ∧
          PhaseTailRun w p R.fEnum isPriv s ω idx' memF posF mode' memT posT cT ∧
          AttemptTrace R isPriv s ω nRest mode' memT posT mem₂ pos₂ cRest := by
  have h1w : 1 < 2 ^ w := by have := hV.hParams.2.1; omega
  have h0w : 0 < 2 ^ w := by omega
  intro n mode mem pos cTot htr
  induction htr with
  | done => intro hmode; cases hmode
  | @step n mode mode' mem mem' mem₂ pos pos' pos₂ c₁ c₂ ok hrun hrest ih =>
    intro hmode hInv regs hr1 hr2 hr4 hr5
    subst hmode
    obtain ⟨hhdr, hbuf0, ho10, ho20, hov0, hmem_w⟩ := hInv
    cases hrun with
    | @initFail _ _ cTry o1 st1 htry hv0 =>
      obtain ⟨o1', st1', c1', htry', _, _, hpres1, hmem1, hzero1, _⟩ :=
        rdictTryCreate_runsO R hV.hParams hV.hb_lt hV.hBound hV.hPriv hbuf0 hmem_w pos ω
      obtain ⟨rfl, rfl, _, rfl⟩ := htry.det htry'
      have hInv' : InitWaitInv w s st1.mem := by
        refine ⟨?_, hzero1 hv0, ?_, ?_, ?_, hmem1⟩
        · intro i hi
          have hi16 : i < 16 := by simpa using hi
          rw [hpres1 (s.D + i) (Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega))]
          exact hhdr i hi
        · intro i hi
          rw [hpres1 (s.D + roffK1 s.k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
          exact ho10 i hi
        · intro i hi
          rw [hpres1 (s.D + roffK2 s.k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
          exact ho20 i hi
        · intro i hi
          rw [hpres1 (s.D + roffV s.k + i) (Or.inr (by unfold roffBuf roffV; omega))]
          exact hov0 i hi
      let regs' := Function.update regs 5 o1.value
      obtain ⟨stL, cL, idx', opCount', posF, cF, posT, cT, nRest, cRest, memF, memT, mode', rs0,
        hloop, hcost, hH0, hop0, hfpr, htail, htr'⟩ :=
        ih rfl hInv' regs' (by simp [regs', hr1]) (by simp [regs', hr2])
          (by simp [regs', hr4]) (by simp [regs', hv0])
      have hcall : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]) ⟨mem, regs, pos⟩ () .normal
          { st1 with regs := regs' } () (argsSize [.reg 4, .reg 1, .reg 2] + cTry + 1) :=
        (runsO_call_proc_iff rfl).mpr ⟨[s.D + roffBuf, s.k, s.bWord],
          rdictTryCreate R.fCreate R.fClear, o1, st1, cTry,
          by simp [WordRAM.evalArgsOut, Expr.evalOut, hr1, hr2, hr4],
          R.hTryCreate, htry, rfl, rfl, rfl⟩
      have hloop_full : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 5) (.const 0)) (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]))
          ⟨mem, regs, pos⟩ () .normal stL ()
          ((Expr.bin .eq (.reg 5) (.const 0)).size +
            (argsSize [.reg 4, .reg 1, .reg 2] + cTry + 1) + cL + 1) :=
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, { st1 with regs := regs' }, (), _, _,
          by simp [Expr.evalOut, BinOp.eval, hr5, h0w, h1w],
          Nat.one_ne_zero, hcall, hloop, rfl⟩))
      refine ⟨stL, _, idx', opCount', posF, cF, posT, cT, nRest, cRest, memF, memT, mode', rs0,
        hloop_full, ?_, hH0, hop0, hfpr, htail, htr'⟩
      simp only [Expr.size, argsSize]; omega
    | @initSucc _ _ cTry idx' opCount' posF cF _ cT o1 st1 memF _ _ htry hv1 hfpr htail =>
      obtain ⟨o1', st1', c1', htry', _, _, hpres1, hmem1, _, hsucc1⟩ :=
        rdictTryCreate_runsO R hV.hParams hV.hb_lt hV.hBound hV.hPriv hbuf0 hmem_w pos ω
      obtain ⟨rfl, rfl, _, rfl⟩ := htry.det htry'
      obtain ⟨ms, hFull, _, hpl0, hms_at⟩ := hsucc1 hv1
      let rs0 : RDictState :=
        ⟨s.k, s.bWord, 0, 0, ms, List.replicate s.k 0, List.replicate s.k 0, List.replicate s.k 0⟩
      have hWF0 : rs0.WF := ⟨hFull.1.hwf, by simp [rs0], by simp [rs0], by simp [rs0]⟩
      have hInv0 : RDictInv w s.k s.bWord rs0 Vizing.Dict.DictState.empty :=
        ⟨rfl, rfl, hV.hb_lt, hV.hParams, hWF0, hFull, Nat.zero_le _, by dsimp [rs0]; omega,
          liveCardLe_empty _⟩
      have hList0 : ListAt st1.mem s.D (rs0.toList s.D) := by
        have hlen_ms : ms.toList.length = dictMemSize s.k := DictMemState.toList_length hFull.1.hwf
        have hhdr1 : ListAt st1.mem s.D (rs0.hdrList s.D) := fun i hi => by
          have hi16 : i < 16 := by simpa [RDictState.hdrList_length, RDICT_HDR_SIZE] using hi
          rw [hpres1 (s.D + i) (Or.inl (by unfold roffBuf RDICT_HDR_SIZE; omega))]
          exact hhdr i hi
        have ho11 : ListAt st1.mem (s.D + roffK1 s.k) rs0.o1 := fun i hi => by
          rw [hpres1 (s.D + roffK1 s.k + i) (Or.inr (by unfold roffBuf roffK1; omega))]
          exact ho10 i hi
        have ho21 : ListAt st1.mem (s.D + roffK2 s.k) rs0.o2 := fun i hi => by
          rw [hpres1 (s.D + roffK2 s.k + i) (Or.inr (by unfold roffBuf roffK2; omega))]
          exact ho20 i hi
        have hov1 : ListAt st1.mem (s.D + roffV s.k) rs0.ov := fun i hi => by
          rw [hpres1 (s.D + roffV s.k + i) (Or.inr (by unfold roffBuf roffV; omega))]
          exact hov0 i hi
        have h1 : ListAt st1.mem s.D (rs0.hdrList s.D ++ rs0.ms.toList) := by
          intro i hi; rw [List.length_append] at hi
          by_cases hlt : i < (rs0.hdrList s.D).length
          · rw [List.getElem_append_left hlt]; exact hhdr1 i hlt
          · rw [List.getElem_append_right (by omega)]
            have h := hms_at (i - (rs0.hdrList s.D).length) (by
              rw [RDictState.hdrList_length] at hlt hi ⊢
              dsimp only [rs0] at hi; rw [hlen_ms] at hi ⊢; omega)
            rw [show s.D + roffBuf + (i - (rs0.hdrList s.D).length) = s.D + i by
              rw [RDictState.hdrList_length] at hlt ⊢; unfold roffBuf; omega] at h
            exact h
        have h2 : ListAt st1.mem s.D (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1) := by
          intro i hi; rw [List.length_append] at hi
          by_cases hlt : i < (rs0.hdrList s.D ++ rs0.ms.toList).length
          · rw [List.getElem_append_left hlt]; exact h1 i hlt
          · rw [List.getElem_append_right (by omega)]
            have hlen1 : (rs0.hdrList s.D ++ rs0.ms.toList).length = roffK1 s.k := by
              simp [RDictState.hdrList_length, rs0, hlen_ms, roffK1]
            have h := ho11 (i - (rs0.hdrList s.D ++ rs0.ms.toList).length) (by omega)
            rw [show s.D + roffK1 s.k + (i - (rs0.hdrList s.D ++ rs0.ms.toList).length) = s.D + i by
              omega] at h
            exact h
        have h3 : ListAt st1.mem s.D (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1 ++ rs0.o2) := by
          intro i hi; rw [List.length_append] at hi
          by_cases hlt : i < (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1).length
          · rw [List.getElem_append_left hlt]; exact h2 i hlt
          · rw [List.getElem_append_right (by omega)]
            have hlen2 : (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1).length = roffK2 s.k := by
              simp [RDictState.hdrList_length, rs0, hlen_ms, roffK2, Nat.add_assoc]
            have h := ho21 (i - (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1).length) (by omega)
            rw [show s.D + roffK2 s.k + (i - (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1).length) =
              s.D + i by omega] at h
            exact h
        intro i hi
        unfold RDictState.toList at hi ⊢
        rw [List.length_append] at hi
        by_cases hlt : i < (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1 ++ rs0.o2).length
        · rw [List.getElem_append_left hlt]; exact h3 i hlt
        · rw [List.getElem_append_right (by omega)]
          have hlen3 : (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1 ++ rs0.o2).length = roffV s.k := by
            simp [RDictState.hdrList_length, rs0, hlen_ms, roffV, Nat.two_mul, Nat.add_assoc]
          have h := hov1 (i - (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1 ++ rs0.o2).length) (by omega)
          rw [show s.D + roffV s.k +
            (i - (rs0.hdrList s.D ++ rs0.ms.toList ++ rs0.o1 ++ rs0.o2).length) = s.D + i by
            omega] at h
          exact h
      let regs1 := Function.update regs 5 o1.value
      have hcall : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]) ⟨mem, regs, pos⟩ () .normal
          { st1 with regs := regs1 } () (argsSize [.reg 4, .reg 1, .reg 2] + cTry + 1) :=
        (runsO_call_proc_iff rfl).mpr ⟨[s.D + roffBuf, s.k, s.bWord],
          rdictTryCreate R.fCreate R.fClear, o1, st1, cTry,
          by simp [WordRAM.evalArgsOut, Expr.evalOut, hr1, hr2, hr4],
          R.hTryCreate, htry, rfl, rfl, rfl⟩
      have hexit : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 5) (.const 0)) (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]))
          { st1 with regs := regs1 } () .normal { st1 with regs := regs1 } ()
          ((Expr.bin .eq (.reg 5) (.const 0)).size + 1) :=
        runsO_loop_iff.mpr (Or.inl ⟨by simp [Expr.evalOut, BinOp.eval, regs1, hv1, h0w], rfl, rfl, rfl, rfl⟩)
      have hloop_full : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 5) (.const 0)) (.call 5 R.fTryCreate [.reg 4, .reg 1, .reg 2]))
          ⟨mem, regs, pos⟩ () .normal { st1 with regs := regs1 } ()
          ((Expr.bin .eq (.reg 5) (.const 0)).size +
            (argsSize [.reg 4, .reg 1, .reg 2] + cTry + 1) +
            ((Expr.bin .eq (.reg 5) (.const 0)).size + 1) + 1) :=
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, { st1 with regs := regs1 }, (), _, _,
          by simp [Expr.evalOut, BinOp.eval, hr5, h0w, h1w],
          Nat.one_ne_zero, hcall, hexit, rfl⟩))
      refine ⟨{ st1 with regs := regs1 }, _, idx', opCount', posF, cF, pos', cT, n, c₂,
        memF, mem', mode', rs0, hloop_full, ?_,
        ⟨hInv0, hV.hBound, hV.hPriv, hList0, hmem1⟩, rfl, hfpr, htail, hrest⟩
      simp only [Expr.size, argsSize]; omega

/-- Stitch a sequence of failing `rdictTryRebuild` attempts followed by one succeeding
`rdictTryRebuild` into a complete `RunsO` of the `while ok == 0 { ok := fTryReb(D, cnt) }` loop
inside `rdictRebuild`, with strictly smaller remaining trace length `nRest < n`. -/
private theorem stitch_rebuild_loop {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) {ω : ℕ → Bool}
    {mem₂ : ℕ → ℕ} {pos₂ : ℕ} :
    ∀ {n : ℕ} {mode : SessMode} {mem : ℕ → ℕ} {pos cTot : ℕ},
      AttemptTrace R isPriv s ω n mode mem pos mem₂ pos₂ cTot →
      ∀ {idx cnt : ℕ},
        mode = .rebuildWait idx cnt →
        RebuildWaitInv w s idx cnt mem →
        ∀ (regs : ℕ → ℕ),
          regs 0 = s.D → regs 1 = cnt → regs 2 = 0 →
          ∃ (hi : idx < s.ops.length) (stL stR stC : State) (oR oC : Outcome) (bodyC : Stmt)
            (cL cR cC idx' opCount' posF cF posT cT nRest cRest : ℕ)
            (memF memT : ℕ → ℕ) (mode' : SessMode) (rsC : RDictState),
            RunsO (Oracle.priv fun a => !isPriv a) w p ω
              (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
              ⟨mem, regs, pos⟩ () .normal stL () cL ∧
            stL.regs 0 = s.D ∧
            RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictResetOpCount
              (startState [s.D] stL.mem stL.pos) () oR stR () cR ∧
            p.procs[match s.ops[idx] with
              | .lookup _ _ => R.fLookupCore
              | .delete _ _ => R.fDeleteCore
              | .insert _ _ _ => R.fInsertCore]? = some bodyC ∧
            RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyC
              (startState (encodeDictOp dp s.D s.ops[idx]).2 stR.mem stR.pos) () oC stC () cC ∧
            oC.value = (dictOpReturnVal
              (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) s.ops[idx]).1 ∧
            cL + cR + cC + 60 + cF + cT + cRest ≤ cTot ∧
            RDictHoldsIn w s.D s.k s.bWord isPriv rsC
              (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1))) stC.mem ∧
            rsC.opCount = 1 ∧
            FastPhaseRun w p dp isPriv s ω (idx + 1) 1 stC.mem stC.pos idx' opCount' memF posF cF ∧
            PhaseTailRun w p R.fEnum isPriv s ω idx' memF posF mode' memT posT cT ∧
            nRest < n ∧
            AttemptTrace R isPriv s ω nRest mode' memT posT mem₂ pos₂ cRest := by
  have h1w : 1 < 2 ^ w := by have := hV.hParams.2.1; omega
  have h0w : 0 < 2 ^ w := by omega
  intro n mode mem pos cTot htr
  induction htr with
  | done => intro idx cnt hmode; cases hmode
  | @step n mode mode' mem mem' mem₂ pos pos' pos₂ c₁ c₂ ok hrun hrest ih =>
    intro idx cnt hmode hInv regs hr0 hr1 hr2
    subst hmode
    obtain ⟨hi, hcnt_le, rs, es, hlen_es, hk_eq, hbw_eq, hWF, hins_eq,
      ho1, ho2, hov, hList, hmem_w⟩ := hInv
    cases hrun with
    | @rebuildFail _ _ _ _ cTry o1 st1 htry hv0 =>
      obtain ⟨o1', st1', c1', ms', htry', _, _, hwf', hlist1, _, hmem1, _⟩ :=
        rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
          (by omega) ho1 ho2 hov hList hmem_w pos ω
      rw [hlen_es] at htry'
      obtain ⟨rfl, rfl, _, rfl⟩ := htry.det htry'
      have hInv' : RebuildWaitInv w s idx cnt st1.mem :=
        ⟨hi, hcnt_le, { rs with ms := ms' }, es, hlen_es, hk_eq, hbw_eq,
          ⟨hk_eq ▸ hwf', hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩, hins_eq, ho1, ho2, hov, hlist1, hmem1⟩
      let regs' := Function.update regs 2 o1.value
      obtain ⟨hi', stL, stR, stC, oR, oC, bodyC, cL, cR, cC, idx', opCount', posF, cF,
        posT, cT, nRest, cRest, memF, memT, mode', rsC,
        hloop, hstL0, hR, hprocC, hC, hvalC, hcost, hHC, hopC, hfpr, htail, hn_lt, htr'⟩ :=
        ih rfl hInv' regs' (by simp [regs', hr0]) (by simp [regs', hr1]) (by simp [regs', hv0])
      have hcall : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.call 2 R.fTryRebuild [.reg 0, .reg 1]) ⟨mem, regs, pos⟩ () .normal
          { st1 with regs := regs' } () (argsSize [.reg 0, .reg 1] + cTry + 1) :=
        (runsO_call_proc_iff rfl).mpr ⟨[s.D, cnt],
          rdictTryRebuild R.fClear R.fCreate R.fInsert, o1, st1, cTry,
          by simp [WordRAM.evalArgsOut, Expr.evalOut, hr0, hr1],
          R.hTryRebuild, htry, rfl, rfl, rfl⟩
      have hloop_full : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
          ⟨mem, regs, pos⟩ () .normal stL ()
          ((Expr.bin .eq (.reg 2) (.const 0)).size +
            (argsSize [.reg 0, .reg 1] + cTry + 1) + cL + 1) :=
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, { st1 with regs := regs' }, (), _, _,
          by simp [Expr.evalOut, BinOp.eval, hr2, h0w, h1w],
          Nat.one_ne_zero, hcall, hloop, rfl⟩))
      refine ⟨hi', stL, stR, stC, oR, oC, bodyC, _, cR, cC, idx', opCount', posF, cF,
        posT, cT, nRest, cRest, memF, memT, mode', rsC,
        hloop_full, hstL0, hR, hprocC, hC, hvalC, ?_, hHC, hopC, hfpr, htail, by omega, htr'⟩
      simp only [Expr.size, argsSize]; omega
    | @rebuildSucc _ _ _ _ _ cTry cR cC idx' opCount' posF cF _ cT o1 oR oC st1 stR stC
        bodyC memF _ _ htry hv1 hR hprocC hC hfpr htail =>
      obtain ⟨o1', st1', c1', ms', htry', _, _, hwf', hlist1, _, hmem1, hsucc1⟩ :=
        rdictTryRebuild_runsO R hk_eq hbw_eq hV.hParams hWF hV.hBound hV.hPriv
          (by omega) ho1 ho2 hov hList hmem_w pos ω
      rw [hlen_es] at htry'
      obtain ⟨rfl, rfl, _, rfl⟩ := htry.det htry'
      obtain ⟨hFull', hfb0', hpl'⟩ := hsucc1 hv1
      let rs1 : RDictState := { rs with ms := ms' }
      have hWF1 : rs1.WF := ⟨hk_eq ▸ hwf', hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩
      obtain ⟨oR', stR', cR', hR', _, _, hlistR, _, hmemR⟩ :=
        rdictResetOpCount_runsO R (rs := rs1) hk_eq (by have := hV.hParams.2.1; omega)
          hWF1 hV.hBound hV.hPriv hlist1 hmem1 st1.pos ω
      obtain ⟨rfl, rfl, _, rfl⟩ := hR.det hR'
      let rsR : RDictState := { rs1 with opCount := 0 }
      have hInvR : RDictInv w s.k s.bWord rsR
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) :=
        ⟨hk_eq, hbw_eq, hV.hb_lt, hV.hParams, hWF1, hins_eq ▸ hFull',
          Nat.zero_le _, by dsimp [rsR, rs1]; omega, liveCardLe_dictEvalPrefix hV.hOps idx (by omega)⟩
      have hHR : RDictHoldsIn w s.D s.k s.bWord isPriv rsR
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) stR.mem :=
        ⟨hInvR, hV.hBound, hV.hPriv, hlistR, hmemR⟩
      obtain ⟨bodyC', oC', stC', cC', rsC, hprocC', hC', hvalC', _, hHC', hopC', _, _, _⟩ :=
        rdictCoreOp_runsO R hHR (by have := hV.hParams.1; change 0 < s.k / 2; omega)
          hfb0' (hV.hOps idx hi) stR.pos ω
      have hbeq := Option.some.inj (hprocC.symm.trans hprocC')
      subst hbeq
      obtain ⟨rfl, rfl, _, rfl⟩ := hC.det hC'
      have hds_eq : (dictOpReturnVal (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
          s.ops[idx]).2 = dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)) :=
        (dictEvalPrefix_take_succ _ _ hi).symm
      dsimp only [dictOpReturnVal] at hds_eq
      rw [hds_eq] at hHC'
      let regs1 := Function.update regs 2 o1.value
      have hcall : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.call 2 R.fTryRebuild [.reg 0, .reg 1]) ⟨mem, regs, pos⟩ () .normal
          { st1 with regs := regs1 } () (argsSize [.reg 0, .reg 1] + cTry + 1) :=
        (runsO_call_proc_iff rfl).mpr ⟨[s.D, cnt],
          rdictTryRebuild R.fClear R.fCreate R.fInsert, o1, st1, cTry,
          by simp [WordRAM.evalArgsOut, Expr.evalOut, hr0, hr1],
          R.hTryRebuild, htry, rfl, rfl, rfl⟩
      have hexit : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
          { st1 with regs := regs1 } () .normal { st1 with regs := regs1 } ()
          ((Expr.bin .eq (.reg 2) (.const 0)).size + 1) :=
        runsO_loop_iff.mpr (Or.inl ⟨by simp [Expr.evalOut, BinOp.eval, regs1, hv1, h0w], rfl, rfl, rfl, rfl⟩)
      have hloop_full : RunsO (Oracle.priv fun a => !isPriv a) w p ω
          (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
          ⟨mem, regs, pos⟩ () .normal { st1 with regs := regs1 } ()
          ((Expr.bin .eq (.reg 2) (.const 0)).size +
            (argsSize [.reg 0, .reg 1] + cTry + 1) +
            ((Expr.bin .eq (.reg 2) (.const 0)).size + 1) + 1) :=
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, { st1 with regs := regs1 }, (), _, _,
          by simp [Expr.evalOut, BinOp.eval, hr2, h0w, h1w],
          Nat.one_ne_zero, hcall, hexit, rfl⟩))
      refine ⟨hi, { st1 with regs := regs1 }, stR, stC, oR, oC, bodyC, _, cR, cC,
        idx', opCount', posF, cF, pos', cT, n, c₂, memF, mem', mode', rsC,
        hloop_full, by simp [regs1, hr0], hR, hprocC, hC, hvalC', ?_, hHC',
        by simpa [rsR] using hopC', hfpr, htail, Nat.lt_succ_self n, hrest⟩
      simp only [Expr.size, argsSize]; omega

/-! ### 4. Complete session stitching (`stitchSession_execDictSeq`) -/

/-- Wrap `rdictNeedRebuild` (= 1) + `rdictEnumStep` + `rdictTryRebuild` loop + `rdictResetOpCount`
+ `rdictCoreOp` into a complete `RunsO` of `rdictLookup` / `rdictDelete` / `rdictInsert` and emit
an `ExecDictSeq.cons` step. -/
private theorem wrap_rebuilding_op {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) {ω : ℕ → Bool}
    {idx : ℕ} (hi : idx < s.ops.length) {mem : ℕ → ℕ} {pos : ℕ}
    {oN oE oR oC : Outcome} {stN stE stL stR stC : State} {bodyC : Stmt}
    {cN cE cL cR cC : ℕ}
    (hN : RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictNeedRebuild
      (startState [s.D] mem pos) () oN stN () cN)
    (hN1 : oN.value = 1)
    (hE : RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictEnumStep R.fEnum)
      (startState [s.D] stN.mem stN.pos) () oE stE () cE)
    (hL : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.loop (.bin .eq (.reg 2) (.const 0)) (.call 2 R.fTryRebuild [.reg 0, .reg 1]))
      ⟨stE.mem, Function.update (Function.update (startState [s.D] stN.mem stN.pos).regs 1 oE.value) 2 0, stE.pos⟩
      () .normal stL () cL)
    (hstL0 : stL.regs 0 = s.D)
    (hR : RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictResetOpCount
      (startState [s.D] stL.mem stL.pos) () oR stR () cR)
    (hprocC : p.procs[match s.ops[idx] with
      | .lookup _ _ => R.fLookupCore
      | .delete _ _ => R.fDeleteCore
      | .insert _ _ _ => R.fInsertCore]? = some bodyC)
    (hC : RunsO (Oracle.priv fun a => !isPriv a) w p ω bodyC
      (startState (encodeDictOp dp s.D s.ops[idx]).2 stR.mem stR.pos) () oC stC () cC)
    (hvalC : oC.value = (dictOpReturnVal
      (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) s.ops[idx]).1) :
    ∃ cOp,
      cOp ≤ cN + cE + cL + cR + cC + 55 ∧
      ∀ restOps mem₂ pos₂ c₂,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)))
          restOps stC.mem stC.pos mem₂ pos₂ c₂ →
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
          (encodeDictOp dp s.D s.ops[idx] :: restOps) mem pos mem₂ pos₂ (cOp + c₂) := by
  have h0w : 0 < 2 ^ w := by have := hV.hParams.2.1; omega
  -- 1. Build `rdictRebuild(s.D)` from `(stN.mem, stN.pos)` to `(stR.mem, stR.pos)`.
  let stE1 : State := { stE with regs := Function.update (startState [s.D] stN.mem stN.pos).regs 1 oE.value }
  let stE2 : State := { stE with regs := Function.update stE1.regs 2 0 }
  let stR1 : State := { stR with regs := Function.update stL.regs 3 oR.value }
  have hcallE : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 1 R.fEnumStep [.reg 0]) (startState [s.D] stN.mem stN.pos) () .normal stE1 ()
      (argsSize [.reg 0] + cE + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, oE, stE, cE,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnumStep, hE, rfl, rfl, rfl⟩
  have hok0 : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 2 (.const 0)) stE1 () .normal stE2 () ((Expr.const 0).size + 1) :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
  have hcallR : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fResetOp [.reg 0]) stL () .normal stR1 () (argsSize [.reg 0] + cR + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, oR, stR, cR,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, hstL0], R.hResetOp, hR, rfl, rfl, rfl⟩
  have hretReb : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.ret (.const 0)) stR1 () (.returned 0) stR1 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
  let cReb := (argsSize [.reg 0] + cE + 1) + (((Expr.const 0).size + 1) +
    (cL + ((argsSize [.reg 0] + cR + 1) + ((Expr.const 0).size + 1) + 1) + 1) + 1) + 1
  have hrunReb : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictRebuild R.fEnumStep R.fTryRebuild R.fResetOp) (startState [s.D] stN.mem stN.pos) ()
      (.returned 0) stR1 () cReb := by
    unfold rdictRebuild
    exact runsO_seq_iff.mpr (Or.inr ⟨stE1, (), _, _, hcallE,
      runsO_seq_iff.mpr (Or.inr ⟨stE2, (), _, _, hok0,
        runsO_seq_iff.mpr (Or.inr ⟨stL, (), _, _, hL,
          runsO_seq_iff.mpr (Or.inr ⟨stR1, (), _, _, hcallR, hretReb, rfl⟩), rfl⟩), rfl⟩), rfl⟩)
  -- 2. Build `rdictEnsureFast(s.D)` from `(mem, pos)` to `(stR.mem, stR.pos)`.
  let stN1 : State := { stN with regs := Function.update (startState [s.D] mem pos).regs 1 oN.value }
  let stReb1 : State := { stR1 with regs := Function.update stN1.regs 2 0 }
  have hcallN : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 1 R.fNeedRebuild [.reg 0]) (startState [s.D] mem pos) () .normal stN1 ()
      (argsSize [.reg 0] + cN + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, oN, stN, cN,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hNeedRebuild, hN, rfl, rfl, rfl⟩
  have hcallReb : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 2 R.fRebuild [.reg 0]) stN1 () .normal stReb1 () (argsSize [.reg 0] + cReb + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, .returned 0, stR1, cReb,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, stN1, startState], R.hRebuild, hrunReb,
      rfl, rfl, rfl⟩
  have hcondN : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.cond (.reg 1) (.call 2 R.fRebuild [.reg 0]) .nop) stN1 () .normal stReb1 ()
      ((Expr.reg 1).size + (argsSize [.reg 0] + cReb + 1) + 1) :=
    runsO_cond_iff.mpr ⟨1, _, by simp [Expr.evalOut, stN1, hN1], by simpa using hcallReb,
      by simp [argsSize]⟩
  have hretEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.ret (.const 0)) stReb1 () (.returned 0) stReb1 () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
  let cEns := (argsSize [.reg 0] + cN + 1) + (((Expr.reg 1).size +
    (argsSize [.reg 0] + cReb + 1) + 1) + ((Expr.const 0).size + 1) + 1) + 1
  have hrunEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictEnsureFast R.fNeedRebuild R.fRebuild) (startState [s.D] mem pos) ()
      (.returned 0) stReb1 () cEns := by
    unfold rdictEnsureFast
    exact runsO_seq_iff.mpr (Or.inr ⟨stN1, (), _, _, hcallN,
      runsO_seq_iff.mpr (Or.inr ⟨stReb1, (), _, _, hcondN, hretEns, rfl⟩), rfl⟩)
  -- 3. Build `rdictLookup` / `rdictDelete` / `rdictInsert` from `(mem, pos)` to `(stC.mem, stC.pos)`.
  have hM := rdictPlainModel_encodeDictOp R.hDistinct (D := s.D) (hV.hOps idx hi)
  have hds_eq : (dictOpReturnVal (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
      s.ops[idx]).2 = dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take (idx + 1)) :=
    (dictEvalPrefix_take_succ _ _ hi).symm
  cases hop : s.ops[idx] with
  | lookup k1 k2 =>
    rw [hop] at hprocC hC hvalC hM hds_eq
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hC hvalC hM hds_eq ⊢
    let stE0 := { stReb1 with regs := Function.update (startState [s.D, k1, k2] mem pos).regs 3 0 }
    let stF := { stC with regs := Function.update stE0.regs 4 oC.value }
    have hcallEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fEnsureFast [.reg 0]) (startState [s.D, k1, k2] mem pos) () .normal stE0 ()
        (argsSize [.reg 0] + cEns + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, .returned 0, stReb1, cEns,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fLookupCore [.reg 0, .reg 1, .reg 2]) stE0 () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D, k1, k2], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE0, startState], hprocC,
        by simpa [stE0, stReb1, stR1] using hC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.reg 4)) stF ()
        (.returned (match dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx) (k1, k2) with
          | none => 0 | some v => v + 1)) stF () ((Expr.reg 4).size + 1) :=
      runsO_ret_iff.mpr ⟨_, by simp only [Expr.evalOut, stF, Function.update_self]; rw [hvalC]; rfl,
        rfl, rfl, rfl, rfl⟩
    let cAll := (argsSize [.reg 0] + cEns + 1) +
      ((argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) + ((Expr.reg 4).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictLookup R.fEnsureFast R.fLookupCore) (startState [s.D, k1, k2] mem pos) ()
        (.returned (match dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx) (k1, k2) with
          | none => 0 | some v => v + 1)) stF () cAll := by
      unfold rdictLookup
      exact runsO_seq_iff.mpr (Or.inr ⟨stE0, (), _, _, hcallEns,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨cAll, ?_, fun restOps mem₂ pos₂ c₂ htail => ?_⟩
    · simp only [cAll, cEns, cReb, argsSize, Expr.size]; omega
    · rw [← hds_eq] at htail
      exact ExecDictSeq.cons_of_runsO_priv hM R.hLookup hrunAll rfl htail
  | delete k1 k2 =>
    rw [hop] at hprocC hC hvalC hM hds_eq
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hC hvalC hM hds_eq ⊢
    let stE0 := { stReb1 with regs := Function.update (startState [s.D, k1, k2] mem pos).regs 3 0 }
    let stF := { stC with regs := Function.update stE0.regs 3 oC.value }
    have hcallEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fEnsureFast [.reg 0]) (startState [s.D, k1, k2] mem pos) () .normal stE0 ()
        (argsSize [.reg 0] + cEns + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, .returned 0, stReb1, cEns,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 3 R.fDeleteCore [.reg 0, .reg 1, .reg 2]) stE0 () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D, k1, k2], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE0, startState], hprocC,
        by simpa [stE0, stReb1, stR1] using hC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stF ()
        (.returned 0) stF () ((Expr.const 0).size + 1) :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
    let cAll := (argsSize [.reg 0] + cEns + 1) +
      ((argsSize [.reg 0, .reg 1, .reg 2] + cC + 1) + ((Expr.const 0).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictDelete R.fEnsureFast R.fDeleteCore) (startState [s.D, k1, k2] mem pos) ()
        (.returned 0) stF () cAll := by
      unfold rdictDelete
      exact runsO_seq_iff.mpr (Or.inr ⟨stE0, (), _, _, hcallEns,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨cAll, ?_, fun restOps mem₂ pos₂ c₂ htail => ?_⟩
    · simp only [cAll, cEns, cReb, argsSize, Expr.size]; omega
    · rw [← hds_eq] at htail
      exact ExecDictSeq.cons_of_runsO_priv hM R.hDelete hrunAll rfl htail
  | insert k1 k2 val =>
    rw [hop] at hprocC hC hvalC hM hds_eq
    dsimp only [encodeDictOp, dictOpReturnVal] at hprocC hC hvalC hM hds_eq ⊢
    let stE0 := { stReb1 with regs := Function.update (startState [s.D, k1, k2, val] mem pos).regs 4 0 }
    let stF := { stC with regs := Function.update stE0.regs 4 oC.value }
    have hcallEns : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fEnsureFast [.reg 0]) (startState [s.D, k1, k2, val] mem pos) () .normal stE0 ()
        (argsSize [.reg 0] + cEns + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D], _, .returned 0, stReb1, cEns,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hEnsureFast, hrunEns, rfl, rfl, rfl⟩
    have hcallC : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (.call 4 R.fInsertCore [.reg 0, .reg 1, .reg 2, .reg 3]) stE0 () .normal stF ()
        (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + cC + 1) :=
      (runsO_call_proc_iff rfl).mpr ⟨[s.D, k1, k2, val], bodyC, oC, stC, cC,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, stE0, startState], hprocC,
        by simpa [stE0, stReb1, stR1] using hC, rfl, rfl, rfl⟩
    have hretF : RunsO (Oracle.priv fun a => !isPriv a) w p ω (.ret (.const 0)) stF ()
        (.returned 0) stF () ((Expr.const 0).size + 1) :=
      runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
    let cAll := (argsSize [.reg 0] + cEns + 1) +
      ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + cC + 1) + ((Expr.const 0).size + 1) + 1) + 1
    have hrunAll : RunsO (Oracle.priv fun a => !isPriv a) w p ω
        (rdictInsert R.fEnsureFast R.fInsertCore) (startState [s.D, k1, k2, val] mem pos) ()
        (.returned 0) stF () cAll := by
      unfold rdictInsert
      exact runsO_seq_iff.mpr (Or.inr ⟨stE0, (), _, _, hcallEns,
        runsO_seq_iff.mpr (Or.inr ⟨stF, (), _, _, hcallC, hretF, rfl⟩), rfl⟩)
    refine ⟨cAll, ?_, fun restOps mem₂ pos₂ c₂ htail => ?_⟩
    · simp only [cAll, cEns, cReb, argsSize, Expr.size]; omega
    · rw [← hds_eq] at htail
      exact ExecDictSeq.cons_of_runsO_priv hM R.hInsert hrunAll rfl htail

/-- Stitch a `PhaseTailRun` plus the remaining `AttemptTrace` into an `ExecDictSeq` for all
remaining session operations `(s.ops.drop idx).map (encodeDictOp dp s.D) ++ clearOp`, by strong
induction on the trace length `n`. -/
private theorem stitch_from_tail {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) {ω : ℕ → Bool}
    {mem₂ : ℕ → ℕ} {pos₂ : ℕ} :
    ∀ (n : ℕ) {idx : ℕ} {rs : RDictState} {mem memT : ℕ → ℕ} {pos posT cT cRest : ℕ}
      {mode' : SessMode},
      idx ≤ s.ops.length →
      RDictHoldsIn w s.D s.k s.bWord isPriv rs
        (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) mem →
      PhaseTailRun w p R.fEnum isPriv s ω idx mem pos mode' memT posT cT →
      AttemptTrace R isPriv s ω n mode' memT posT mem₂ pos₂ cRest →
      ∃ cReal,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ω
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx))
          ((s.ops.drop idx).map (encodeDictOp dp s.D) ++
            if s.hasClear then [(dp.fClear, [s.D])] else [])
          mem pos mem₂ pos₂ cReal ∧
        cReal ≤ cT + cRest := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro idx rs mem memT pos posT cT cRest mode' hidx hH htail htr
    cases htail with
    | finishNoClear hfc =>
      obtain ⟨rfl, rfl⟩ := htr.of_done
      simp only [List.drop_length, List.map_nil, hfc, Bool.false_eq_true, ↓reduceIte,
        List.append_nil]
      exact ⟨0, .nil _ _ _, Nat.zero_le _⟩
    | finishClear htc hclr =>
      obtain ⟨rfl, rfl⟩ := htr.of_done
      simp only [List.drop_length, List.map_nil, htc, ↓reduceIte, List.nil_append]
      exact ⟨_, ExecDictSeq.cons_of_runsO_priv (rdictPlainModel_clear R.hDistinct _ _) R.hClear hclr rfl
        (.nil _ _ _), by omega⟩
    | @toRebuild _ _ _ cN cE oN oE stN stE hi hN hN1 hE =>
      obtain ⟨oN', stN', cN', hN', _, _, hmemN, _⟩ := rdictNeedRebuild_runsO R hH pos ω
      obtain ⟨rfl, rfl, _, rfl⟩ := hN.det hN'
      have hH_N : RDictHoldsIn w s.D s.k s.bWord isPriv rs
          (dictEvalPrefix Vizing.Dict.DictState.empty (s.ops.take idx)) stN.mem := by
        rw [hmemN]; exact hH
      obtain ⟨oE', stE', cE', o1', o2', ov', hE', hoE', _, hes_le, hins_eq,
        ho1_l, ho2_l, hov_l, ho1_t, ho2_t, hov_t, hlistE, _, hmemE⟩ :=
        rdictEnumStep_runsO R hH_N stN.pos ω
      obtain ⟨rfl, rfl, _, rfl⟩ := hE.det hE'
      let rsE : RDictState := { rs with o1 := o1', o2 := o2', ov := ov' }
      have hInvReb : RebuildWaitInv w s idx oE.value stE.mem :=
        ⟨hi, hoE' ▸ hes_le, rsE, poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0),
          hoE'.symm, hH.hInv.hk_eq, hH.hInv.hbWord_eq,
          ⟨hH.hInv.hWF.1, by simp [rsE, hH.hInv.hk_eq, ho1_l],
           by simp [rsE, hH.hInv.hk_eq, ho2_l], by simp [rsE, hH.hInv.hk_eq, hov_l]⟩,
          hins_eq, ho1_t, ho2_t, hov_t, hlistE, hmemE⟩
      let regsL := Function.update (Function.update (startState [s.D] stN.mem stN.pos).regs 1 oE.value) 2 0
      obtain ⟨_, stL, stR, stC, oR, oC, bodyC, cL, cR, cC, idx', opCount', posF, cF,
        posT', cT', nRest, cRest', memF, memT', mode'', rsC,
        hL, hstL0, hR, hprocC, hC, hvalC, hcostL, hHC, hopC, hfpr, htail', hn_lt, htr'⟩ :=
        stitch_rebuild_loop R hV htr rfl hInvReb regsL
          (by simp [regsL, startState]) (by simp [regsL]) (by simp [regsL])
      obtain ⟨cOp, hcOp, hwrap⟩ := wrap_rebuilding_op R hV hi hN hN1 hE hL hstL0 hR hprocC hC hvalC
      have hfpr' : FastPhaseRun w p dp isPriv s ω (idx + 1) rsC.opCount stC.mem stC.pos
          idx' opCount' memF posF cF := by rw [hopC]; exact hfpr
      obtain ⟨rsF, hleF, hidxF, hHF, hseqF⟩ :=
        fastPhaseRun_emit_execDictSeq R hV (by omega)
          (by have := hV.hParams.1; omega) hHC hfpr'
      obtain ⟨cTail, hexTail, hcTail⟩ := ih nRest hn_lt hidxF hHF htail' htr'
      have hexAfterC := hseqF _ _ _ _ hexTail
      have hdrop_split :
          ((s.ops.drop (idx + 1)).take (idx' - (idx + 1))).map (encodeDictOp dp s.D) ++
            ((s.ops.drop idx').map (encodeDictOp dp s.D) ++
              if s.hasClear then [(dp.fClear, [s.D])] else []) =
          (s.ops.drop (idx + 1)).map (encodeDictOp dp s.D) ++
            if s.hasClear then [(dp.fClear, [s.D])] else [] := by
        rw [← List.append_assoc, ← List.map_append]
        congr 2
        have h1 : (s.ops.drop (idx + 1)).take (idx' - (idx + 1)) ++
            (s.ops.drop (idx + 1)).drop (idx' - (idx + 1)) = s.ops.drop (idx + 1) :=
          List.take_append_drop _ _
        rw [List.drop_drop, show idx + 1 + (idx' - (idx + 1)) = idx' by omega] at h1
        exact h1
      rw [hdrop_split] at hexAfterC
      have hdrop_cons :
          (s.ops.drop idx).map (encodeDictOp dp s.D) ++
            (if s.hasClear then [(dp.fClear, [s.D])] else []) =
          encodeDictOp dp s.D s.ops[idx] ::
            ((s.ops.drop (idx + 1)).map (encodeDictOp dp s.D) ++
              if s.hasClear then [(dp.fClear, [s.D])] else []) := by
        rw [List.drop_eq_getElem_cons hi, List.map_cons, List.cons_append]
      rw [hdrop_cons]
      exact ⟨cOp + (cF + cTail), hwrap _ _ _ _ hexAfterC, by omega⟩

/-- **Main stitching theorem (`stitchSession_execDictSeq`)**:
Given a zeroed private block `RDictZeroIn w s.D s.k isPriv mem₀`, the deterministic `rdictInitSetup`
state `memS`, and any `AttemptTrace` from `(.initWait, memS, pos₀)` reaching `.done` at
`(mem₂, pos₂)` with total attempt cost `cTot`, produces a real `ExecDictSeq` for `s.encodeOps dp`
starting at `(ds₀, mem₀, pos₀)` and ending at `(mem₂, pos₂)` with real step cost `cReal ≤ cTot`. -/
theorem stitchSession_execDictSeq {w : ℕ} {p : Program} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (R : RDictPlaced w p dp) {s : RDictSession} (hV : s.Valid w isPriv) {ω : ℕ → Bool}
    {ds₀ : Vizing.Dict.DictState} {mem₀ memS mem₂ : ℕ → ℕ} {pos₀ pos₂ n cTot : ℕ}
    (hZ : RDictZeroIn w s.D s.k isPriv mem₀)
    {oS : Outcome} {stS : State} {cS : ℕ}
    (hSetup : RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictInitSetup
      (startState [s.D, s.k, s.bWord] mem₀ pos₀) () oS stS () cS)
    (hmemS : stS.mem = memS)
    (htr : AttemptTrace R isPriv s ω n .initWait memS pos₀ mem₂ pos₂ cTot) :
    ∃ cReal,
      ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds₀ (s.encodeOps dp) mem₀ pos₀ mem₂ pos₂ cReal ∧
      cReal ≤ cTot := by
  have h0w : 0 < 2 ^ w := by have := hV.hParams.2.1; omega
  have h16w : 16 < 2 ^ w := by have := hV.hParams.2.1; omega
  have hbuf_lt : s.D + 16 < 2 ^ w := by
    have := hV.hBound; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at this; omega
  obtain ⟨oS', stS', cS', hSetup', _, hposS, hcS, hhdr, hbuf0, ho10, ho20, hov0, _, hmemS_w⟩ :=
    rdictInitSetup_runsO R hV.hParams hV.hb_lt hZ pos₀ ω
  obtain ⟨rfl, rfl, _, rfl⟩ := hSetup.det hSetup'
  subst hmemS
  have hInvInit : InitWaitInv w s stS.mem := ⟨hhdr, hbuf0, ho10, ho20, hov0, hmemS_w⟩
  -- Build `rdictInit` prefix before the `while ok == 0` loop.
  let stS1 : State := { stS with regs := Function.update (startState [s.D, s.k, s.bWord] mem₀ pos₀).regs 3 oS.value }
  let stS2 : State := { stS1 with regs := Function.update stS1.regs 4 (s.D + 16) }
  let stS3 : State := { stS2 with regs := Function.update stS2.regs 5 0 }
  have hcallS : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fInitSetup [.reg 0, .reg 1, .reg 2]) (startState [s.D, s.k, s.bWord] mem₀ pos₀)
      () .normal stS1 () (argsSize [.reg 0, .reg 1, .reg 2] + cS + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[s.D, s.k, s.bWord], rdictInitSetup, oS, stS, cS,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], R.hInitSetup, hSetup, rfl, rfl, rfl⟩
  have hpbuf : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 4 (.bin .add (.reg 0) (.const 16))) stS1 () .normal stS2 ()
      ((Expr.bin .add (.reg 0) (.const 16)).size + 1) :=
    runsO_assign_iff.mpr ⟨s.D + 16,
      by simp [Expr.evalOut, BinOp.eval, stS1, startState, h16w, hbuf_lt], rfl, rfl, rfl, rfl⟩
  have hok0 : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.assign 5 (.const 0)) stS2 () .normal stS3 () ((Expr.const 0).size + 1) :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
  have htr_pos : AttemptTrace R isPriv s ω n .initWait stS.mem stS.pos mem₂ pos₂ cTot := by
    rw [hposS]; exact htr
  obtain ⟨stL, cL, idx', opCount', posF, cF, posT, cT, nRest, cRest, memF, memT, mode', rs0,
    hloop, hcostL, hH0, hop0, hfpr, htail, htr'⟩ :=
    stitch_init_loop R hV htr_pos rfl hInvInit stS3.regs
      (by simp [stS3, stS2, stS1, startState]) (by simp [stS3, stS2, stS1, startState])
      (by simp [stS3, stS2, roffBuf, RDICT_HDR_SIZE]) (by simp [stS3])
  have hret0 : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.ret (.const 0)) stL () (.returned 0) stL () ((Expr.const 0).size + 1) :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut, h0w], rfl, rfl, rfl, rfl⟩
  let cInit := (argsSize [.reg 0, .reg 1, .reg 2] + cS + 1) +
    (((Expr.bin .add (.reg 0) (.const 16)).size + 1) +
      (((Expr.const 0).size + 1) + (cL + ((Expr.const 0).size + 1) + 1) + 1) + 1) + 1
  have hrunInit : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (rdictInit R.fInitSetup R.fTryCreate) (startState [s.D, s.k, s.bWord] mem₀ pos₀) ()
      (.returned 0) stL () cInit := by
    unfold rdictInit
    exact runsO_seq_iff.mpr (Or.inr ⟨stS1, (), _, _, hcallS,
      runsO_seq_iff.mpr (Or.inr ⟨stS2, (), _, _, hpbuf,
        runsO_seq_iff.mpr (Or.inr ⟨stS3, (), _, _, hok0,
          runsO_seq_iff.mpr (Or.inr ⟨stL, (), _, _, hloop, hret0, rfl⟩), rfl⟩), rfl⟩), rfl⟩)
  have hfpr' : FastPhaseRun w p dp isPriv s ω 0 rs0.opCount stL.mem stL.pos
      idx' opCount' memF posF cF := by rw [hop0]; exact hfpr
  obtain ⟨rsF, _, hidxF, hHF, hseqF⟩ :=
    fastPhaseRun_emit_execDictSeq R hV (Nat.zero_le _) (by omega) hH0 hfpr'
  obtain ⟨cTail, hexTail, hcTail⟩ := stitch_from_tail R hV nRest hidxF hHF htail htr'
  have hexOps := hseqF _ _ _ _ hexTail
  have hdrop0 :
      ((s.ops.drop 0).take (idx' - 0)).map (encodeDictOp dp s.D) ++
        ((s.ops.drop idx').map (encodeDictOp dp s.D) ++
          if s.hasClear then [(dp.fClear, [s.D])] else []) =
      s.ops.map (encodeDictOp dp s.D) ++
        if s.hasClear then [(dp.fClear, [s.D])] else [] := by
    rw [← List.append_assoc, ← List.map_append]
    congr 2
    simp
  rw [hdrop0, List.take_zero] at hexOps
  dsimp only [dictEvalPrefix] at hexOps
  refine ⟨cInit + (cF + cTail),
    ExecDictSeq.cons_of_runsO_priv (rdictPlainModel_init ds₀ s.D s.k s.bWord) R.hInit hrunInit rfl hexOps,
    ?_⟩
  simp only [cInit, argsSize, Expr.size]; omega

end Vizing.DictWrap
