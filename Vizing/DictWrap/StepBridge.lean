module

public import Vizing.DictWrap.EntryProgs
public import Vizing.Prob.DictFrame
public import WordRAM.OracleProb
public import WordRAM.CoinsFresh
import Mathlib.Tactic

/-!
# Operational bridge for restarting dictionary attempts (`StepBridge`)

Provides the core deterministic operational lemmas connecting `RunsO` executions of `rdict*`
building blocks (`EntryProgs.lean`, `CoreProgs.lean`, `AttemptProgs.lean`) to:
1. **Tape shifts (`readWord_shift`, `execO_shift_pos`, `runsO_shift_pos`)**: shifting the tape
   `ω` by `shift` shifts `st.pos` and `st'.pos` by `shift`.
2. **Subregion frame coupling (`runsO_priv_agree_on_subregion`)**: a backend call under
   `Oracle.priv (fun a => !isPriv a)` agrees bit-for-bit on `{a | subPriv a = true}` and `st.pos`
   with the same call under `Oracle.priv (fun a => !subPriv a)`.
3. **Syntactic statement invariants (`stmtNoRandNoCall`, `stmtNoRet`, `stmtNoStore`)**: preserve
   tape position, `.normal` outcome, and memory respectively.
4. **Section extraction and small-mode helpers**: `listAt_split_append`, `rdict_toList_sections`,
   `dictMem_hdr_fb_eq_mem`, `dictPostCreate_small_fb0`, `dictInsertPost_small_fb0`.
5. **Deterministic `RunsO` extractions**: `rdictInitSetup_runsO`, `rdictNeedRebuild_runsO`,
   `rdictResetOpCount_runsO`, `rdictEnumStep_runsO`, `rdictTryCreate_runsO`,
   `rdictTryCreate_stayFast`, `rdictTryCreate_small_eq_one`, `rdictTryRebuild_runsO`, and
   `dictOpsStayFast_congr_mem`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. Tape shift, subregion agreement, and syntactic statement invariants -/

/-- Shifting the random tape by `shift` shifts `readWord` by `shift`. -/
theorem readWord_shift (ω : ℕ → Bool) (shift pos : ℕ) :
    ∀ k : ℕ, readWord (fun i => ω (shift + i)) pos k = readWord ω (shift + pos) k
  | 0 => rfl
  | k + 1 => by
    simp only [readWord_succ, readWord_shift ω shift (pos + 1) k, add_assoc]

/-- `Expr.evalOut` is independent of `st.pos`. -/
theorem evalOut_with_pos {w : ℕ} {forbid : ℕ → Bool} {st : State} {q : ℕ} (e : Expr) :
    e.evalOut w forbid { st with pos := q } = e.evalOut w forbid st := by
  induction e with
  | const _ => rfl
  | reg _ => rfl
  | load a ih => simp only [Expr.evalOut, ih]
  | bin op a b iha ihb => simp only [Expr.evalOut, iha, ihb]

/-- `evalArgsOut` is independent of `st.pos`. -/
theorem evalArgsOut_with_pos {w : ℕ} {forbid : ℕ → Bool} {st : State} {q : ℕ}
    (args : List Expr) :
    WordRAM.evalArgsOut w forbid { st with pos := q } args =
      WordRAM.evalArgsOut w forbid st args := by
  induction args with
  | nil => rfl
  | cons e es ih => simp only [WordRAM.evalArgsOut, evalOut_with_pos, ih]

/-- Shifting the tape `ω` by `shift` shifts `st.pos` and `st'.pos` by `shift` in `execO`. -/
theorem execO_shift_pos {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    (shift : ℕ) :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      execO O w p (fun i => ω (shift + i)) fuel s st ds = some (o, st', ds', c) →
      execO O w p ω fuel s { st with pos := shift + st.pos } ds =
        some (o, { st' with pos := shift + st'.pos }, ds', c) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds o st' ds' c h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | assign r e =>
      simp only [execO] at h ⊢
      rw [evalOut_with_pos]
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | store a e =>
      simp only [execO, evalOut_with_pos] at h ⊢
      cases ha : a.evalOut w O.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w O.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h ⊢
          cases hf : O.isPriv x with
          | true => simp [hf] at h
          | false =>
            simp only [hf, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h ⊢
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨rfl, ?_, rfl, rfl⟩
      simp only [readWord_shift, add_assoc]
    | seq s t =>
      simp only [execO] at h ⊢
      cases h1 : execO O w p (fun i => ω (shift + i)) fuel s st ds with
      | none => simp [h1] at h
      | some res1 =>
        rcases res1 with ⟨o1, st1, ds1, c1⟩
        have h1' := ih h1
        rw [h1']
        cases o1 with
        | returned u =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
        | normal =>
          simp only [h1] at h
          cases h2 : execO O w p (fun i => ω (shift + i)) fuel t st1 ds1 with
          | none => simp [h2] at h
          | some res2 =>
            rcases res2 with ⟨o2, st2, ds2, c2⟩
            have h2' := ih h2
            simp only [h2'] at ⊢
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h ⊢
            obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | cond e s t =>
      simp only [execO] at h ⊢
      rw [evalOut_with_pos]
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        cases hb : execO O w p (fun i => ω (shift + i)) fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o1, st1, ds1, c1⟩
          rw [ih hb]
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | loop e body =>
      simp only [execO] at h ⊢
      rw [evalOut_with_pos]
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h ⊢
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
        · simp only [hv, ↓reduceIte] at h ⊢
          cases hb : execO O w p (fun i => ω (shift + i)) fuel body st ds with
          | none => simp [hb] at h
          | some res1 =>
            rcases res1 with ⟨o1, st1, ds1, c1⟩
            have hb' := ih hb
            rw [hb']
            cases o1 with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p (fun i => ω (shift + i)) fuel (.loop e body) st1 ds1 with
              | none => simp [hl] at h
              | some res2 =>
                rcases res2 with ⟨o2, st2, ds2, c2⟩
                have hl' := ih hl
                simp only [hl'] at ⊢
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h ⊢
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
    | call r f args =>
      simp only [execO] at h ⊢
      rw [evalArgsOut_with_pos]
      cases hargs : WordRAM.evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h ⊢
        cases hcall : O.call f with
        | some fn =>
          simp only [hcall] at h ⊢
          cases hfn : fn ds vs with
          | none => simp [hfn] at h
          | some res =>
            rcases res with ⟨v, ds1⟩
            simp only [hfn] at h ⊢
            by_cases hv : v < 2 ^ w
            · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩
            · simp [hv] at h
        | none =>
          simp only [hcall] at h ⊢
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h ⊢
            cases hb : execO O w p (fun i => ω (shift + i)) fuel body
                { st with regs := fun i => vs.getD i 0 } ds with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o1, st1, ds1, c1⟩
              have hb' := ih hb
              simp only [hb'] at ⊢
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h ⊢
              obtain ⟨rfl, rfl, rfl, rfl⟩ := h
              cases o1 <;> exact ⟨rfl, rfl, rfl, rfl⟩
    | ret e =>
      simp only [execO] at h ⊢
      rw [evalOut_with_pos]
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl, rfl, rfl⟩ := h; exact ⟨rfl, rfl, rfl, rfl⟩

/-- `RunsO` tape-shift lemma: shifting `ω` by `shift` shifts `st.pos` and `st'.pos` by `shift`. -/
theorem runsO_shift_pos {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ} (shift : ℕ)
    (h : RunsO O w p (fun i => ω (shift + i)) s st ds o st' ds' c) :
    RunsO O w p ω s { st with pos := shift + st.pos } ds o { st' with pos := shift + st'.pos } ds' c :=
  let ⟨fuel, hf⟩ := h
  ⟨fuel, execO_shift_pos shift hf⟩

/-- **Subregion agreement**: if a body runs under `Oracle.priv (fun a => !isPriv a)` from `st₁` and
under `Oracle.priv (fun a => !subPriv a)` from `st₂`, where `st₁` and `st₂` have the same
registers, tape position, and memory on `{a | subPriv a = true}`, then both runs produce the exact
same outcome, final tape position, cost, and updated memory on `{a | subPriv a = true}`. -/
theorem runsO_priv_agree_on_subregion {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {isPriv subPriv : ℕ → Bool} {s : Stmt} {st₁ st₂ st₁' st₂' : State} {o₁ o₂ : Outcome}
    {c₁ c₂ : ℕ}
    (h1 : RunsO (Oracle.priv fun a => !isPriv a) w p ω s st₁ () o₁ st₁' () c₁)
    (h2 : RunsO (Oracle.priv fun a => !subPriv a) w p ω s st₂ () o₂ st₂' () c₂)
    (hregs : st₁.regs = st₂.regs) (hpos : st₁.pos = st₂.pos)
    (hmem : ∀ a, subPriv a = true → st₁.mem a = st₂.mem a) :
    o₁ = o₂ ∧ st₁'.pos = st₂'.pos ∧ c₁ = c₂ ∧
      ∀ a, subPriv a = true → st₁'.mem a = st₂'.mem a := by
  obtain ⟨fuel2, hf2⟩ := h2
  have hfr := (execO_priv_frame hf2).2 st₁.mem (fun a ha => hmem a (by simpa using ha))
  have hst_eq : ({ st₂ with mem := st₁.mem } : State) = st₁ := by
    cases st₁; cases st₂; simp only at hregs hpos; subst hregs; subst hpos; rfl
  rw [hst_eq] at hfr
  have hrun2_plain : Runs w p ω s st₁ o₂
      { st₂' with mem := fun a => if !subPriv a then st₁.mem a else st₂'.mem a } c₂ :=
    ⟨fuel2, execO_priv_to_exec hfr⟩
  obtain ⟨fuel1, hf1⟩ := h1
  have hrun1_plain : Runs w p ω s st₁ o₁ st₁' c₁ := ⟨fuel1, execO_priv_to_exec hf1⟩
  obtain ⟨ho, hst', hc⟩ := hrun1_plain.det hrun2_plain
  refine ⟨ho, ?_, hc, fun a ha => ?_⟩
  · exact congrArg (fun st => st.pos) hst'
  · have hma := congrArg (fun st => st.mem a) hst'
    simpa [ha] using hma

/-- Pure syntactic predicate: a statement contains neither `rand` nor `call` (so any `RunsO`
execution preserves `st.pos`). -/
def stmtNoRandNoCall : Stmt → Prop
  | .nop | .assign _ _ | .store _ _ | .ret _ => True
  | .rand _ | .call _ _ _ => False
  | .seq s t | .cond _ s t => stmtNoRandNoCall s ∧ stmtNoRandNoCall t
  | .loop _ body => stmtNoRandNoCall body

theorem execO_pos_eq_of_noRandNoCall {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      stmtNoRandNoCall s →
      execO O w p ω fuel s st ds = some (o, st', ds', c) →
      st'.pos = st.pos := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds o st' ds' c hnr h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, _⟩ := h; rfl
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, _⟩ := h; rfl
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w O.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w O.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          split_ifs at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h; rfl
    | rand _ => exact False.elim hnr
    | call _ _ _ => exact False.elim hnr
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl, _, _⟩ := h; rfl
    | seq s t =>
      simp only [execO] at h
      cases h1 : execO O w p ω fuel s st ds with
      | none => simp [h1] at h
      | some res1 =>
        rcases res1 with ⟨o1, st1, ds1, c1⟩
        have hp1 := ih hnr.1 h1
        cases o1 with
        | returned _ =>
          simp only [h1, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h; exact hp1
        | normal =>
          simp only [h1] at h
          cases h2 : execO O w p ω fuel t st1 ds1 with
          | none => simp [h2] at h
          | some res2 =>
            rcases res2 with ⟨o2, st2, ds2, c2⟩
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, rfl, _, _⟩ := h
            exact (ih hnr.2 h2).trans hp1
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o1, st1, ds1, c1⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := t) hnr.2 hb
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := s) hnr.1 hb
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl, _, _⟩ := h; rfl
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res1 =>
            rcases res1 with ⟨o1, st1, ds1, c1⟩
            have hp1 := ih (s := body) hnr hb
            cases o1 with
            | returned _ =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, rfl, _, _⟩ := h; exact hp1
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st1 ds1 with
              | none => simp [hl] at h
              | some res2 =>
                rcases res2 with ⟨o2, st2, ds2, c2⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, rfl, _, _⟩ := h
                exact (ih (s := .loop e body) hnr hl).trans hp1

theorem runsO_pos_eq_of_noRandNoCall {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}
    (hnr : stmtNoRandNoCall s) (h : RunsO O w p ω s st ds o st' ds' c) : st'.pos = st.pos :=
  let ⟨_, hf⟩ := h
  execO_pos_eq_of_noRandNoCall hnr hf

/-- Pure syntactic predicate: a statement contains no `ret` (so any `RunsO` execution completes with
outcome `.normal`). -/
def stmtNoRet : Stmt → Prop
  | .nop | .assign _ _ | .store _ _ | .rand _ | .call _ _ _ => True
  | .ret _ => False
  | .seq s t | .cond _ s t => stmtNoRet s ∧ stmtNoRet t
  | .loop _ body => stmtNoRet body

theorem execO_outcome_eq_normal_of_noRet {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      stmtNoRet s →
      execO O w p ω fuel s st ds = some (o, st', ds', c) →
      o = .normal := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds o st' ds' c hnr h
    cases s with
    | nop => simp only [execO, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v => simp only [he, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w O.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w O.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h; split_ifs at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | rand _ => simp only [execO, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | call r f args =>
      simp only [execO] at h
      cases hargs : WordRAM.evalArgsOut w O.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hcall : O.call f with
        | some fn =>
          simp only [hcall] at h
          cases hfn : fn ds vs with
          | none => simp [hfn] at h
          | some res =>
            simp only [hfn] at h; split_ifs at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
        | none =>
          simp only [hcall] at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO O w p ω fuel body { st with regs := fun i => vs.getD i 0 } ds with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o1, st1, ds1, c1⟩
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | ret _ => exact False.elim hnr
    | seq s t =>
      simp only [execO] at h
      cases h1 : execO O w p ω fuel s st ds with
      | none => simp [h1] at h
      | some res1 =>
        rcases res1 with ⟨o1, st1, ds1, c1⟩
        have ho1 := ih hnr.1 h1; subst ho1
        simp only [h1] at h
        cases h2 : execO O w p ω fuel t st1 ds1 with
        | none => simp [h2] at h
        | some res2 =>
          rcases res2 with ⟨o2, st2, ds2, c2⟩
          have ho2 := ih hnr.2 h2; subst ho2
          simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o1, st1, ds1, c1⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := t) hnr.2 hb
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := s) hnr.1 hb
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res1 =>
            rcases res1 with ⟨o1, st1, ds1, c1⟩
            have ho1 := ih (s := body) hnr hb; subst ho1
            simp only [hb] at h
            cases hl : execO O w p ω fuel (.loop e body) st1 ds1 with
            | none => simp [hl] at h
            | some res2 =>
              rcases res2 with ⟨o2, st2, ds2, c2⟩
              have ho2 := ih (s := .loop e body) hnr hl; subst ho2
              simp only [hl, Option.some.injEq, Prod.mk.injEq] at h; exact h.1.symm

theorem runsO_outcome_eq_normal_of_noRet {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}
    (hnr : stmtNoRet s) (h : RunsO O w p ω s st ds o st' ds' c) : o = .normal :=
  let ⟨_, hf⟩ := h
  execO_outcome_eq_normal_of_noRet hnr hf

/-- Pure syntactic predicate: a statement contains neither `store` nor `call` (so any `RunsO`
execution leaves `st.mem` unchanged). -/
def stmtNoStoreNoCall : Stmt → Prop
  | .nop | .assign _ _ | .rand _ | .ret _ => True
  | .store _ _ | .call _ _ _ => False
  | .seq s t | .cond _ s t => stmtNoStoreNoCall s ∧ stmtNoStoreNoCall t
  | .loop _ body => stmtNoStoreNoCall body

theorem execO_mem_eq_of_noStoreNoCall {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {o : Outcome} {st' : State} {ds' : σ} {c : ℕ},
      stmtNoStoreNoCall s →
      execO O w p ω fuel s st ds = some (o, st', ds', c) →
      st'.mem = st.mem := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds o st' ds' c hns h
    cases s with
    | nop => simp only [execO, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; rfl
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v => simp only [he, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; rfl
    | rand _ => simp only [execO, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; rfl
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v => simp only [he, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; rfl
    | store _ _ => exact False.elim hns
    | call _ _ _ => exact False.elim hns
    | seq s t =>
      simp only [execO] at h
      cases h1 : execO O w p ω fuel s st ds with
      | none => simp [h1] at h
      | some res1 =>
        rcases res1 with ⟨o1, st1, ds1, c1⟩
        have hm1 := ih hns.1 h1
        cases o1 with
        | returned _ => simp only [h1, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; exact hm1
        | normal =>
          simp only [h1] at h
          cases h2 : execO O w p ω fuel t st1 ds1 with
          | none => simp [h2] at h
          | some res2 =>
            rcases res2 with ⟨o2, st2, ds2, c2⟩
            simp only [h2, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h
            exact (ih hns.2 h2).trans hm1
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO O w p ω fuel (if v = 0 then t else s) st ds with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o1, st1, ds1, c1⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := t) hns.2 hb
          · simp only [hv, ↓reduceIte] at hb; exact ih (s := s) hns.1 hb
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w O.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; rfl
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO O w p ω fuel body st ds with
          | none => simp [hb] at h
          | some res1 =>
            rcases res1 with ⟨o1, st1, ds1, c1⟩
            have hm1 := ih (s := body) hns hb
            cases o1 with
            | returned _ => simp only [hb, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h; exact hm1
            | normal =>
              simp only [hb] at h
              cases hl : execO O w p ω fuel (.loop e body) st1 ds1 with
              | none => simp [hl] at h
              | some res2 =>
                rcases res2 with ⟨o2, st2, ds2, c2⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl, _, _⟩ := h
                exact (ih (s := .loop e body) hns hl).trans hm1

theorem runsO_mem_eq_of_noStoreNoCall {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ω : ℕ → Bool} {s : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}
    (hns : stmtNoStoreNoCall s) (h : RunsO O w p ω s st ds o st' ds' c) : st'.mem = st.mem :=
  let ⟨_, hf⟩ := h
  execO_mem_eq_of_noStoreNoCall hns hf

/-! ### 2. List section extraction and small-mode (`k < K0`) helpers -/

/-- Split `ListAt mem base (xs ++ ys)` into its left and right halves. -/
theorem listAt_split_append {mem : ℕ → ℕ} {base : ℕ} {xs ys : List ℕ}
    (h : ListAt mem base (xs ++ ys)) :
    ListAt mem base xs ∧ ListAt mem (base + xs.length) ys :=
  ⟨fun i hi => by
     have h1 := h i (by simp; omega)
     rwa [List.getElem_append_left hi] at h1,
   fun i hi => by
     have h1 := h (xs.length + i) (by simp; omega)
     have h2 : (xs ++ ys)[xs.length + i]'(by simp; omega) = ys[i]'hi := by
       simp [List.getElem_append_right (Nat.le_add_right xs.length i)]
     rw [← h2, add_assoc]; exact h1⟩

/-- Extract all five sections of `RDictState.toList D` from `ListAt mem D (rs.toList D)`. -/
theorem rdict_toList_sections {mem : ℕ → ℕ} {D k : ℕ} {rs : RDictState}
    (hk : rs.k = k) (hWF : rs.WF) (h : ListAt mem D (rs.toList D)) :
    ListAt mem D (rs.hdrList D) ∧
    ListAt mem (D + roffBuf) rs.ms.toList ∧
    ListAt mem (D + roffK1 k) rs.o1 ∧
    ListAt mem (D + roffK2 k) rs.o2 ∧
    ListAt mem (D + roffV k) rs.ov := by
  unfold RDictState.toList at h
  obtain ⟨h1234, hv⟩ := listAt_split_append h
  obtain ⟨h123, hk2⟩ := listAt_split_append h1234
  obtain ⟨h12, hk1⟩ := listAt_split_append h123
  obtain ⟨hhdr, hms⟩ := listAt_split_append h12
  have hms_len : rs.ms.toList.length = dictMemSize k := by
    rw [DictMemState.toList_length hWF.1, hk]
  refine ⟨hhdr, ?_, ?_, ?_, ?_⟩
  · simpa [RDictState.hdrList_length, roffBuf] using hms
  · have he : D + (rs.hdrList D ++ rs.ms.toList).length = D + roffK1 k := by
      simp [RDictState.hdrList_length, hms_len, roffK1]
    rwa [he] at hk1
  · have he : D + (rs.hdrList D ++ rs.ms.toList ++ rs.o1).length = D + roffK2 k := by
      simp [RDictState.hdrList_length, hms_len, hWF.2.1, hk, roffK2]; omega
    rwa [he] at hk2
  · have he : D + (rs.hdrList D ++ rs.ms.toList ++ rs.o1 ++ rs.o2).length = D + roffV k := by
      simp [RDictState.hdrList_length, hms_len, hWF.2.1, hWF.2.2.1, hk, roffV]; omega
    rwa [he] at hv

/-- Read `HDR_FALLBACK` directly from `ListAt mem pBuf ms.toList`. -/
theorem dictMem_hdr_fb_eq_mem {mem : ℕ → ℕ} {pBuf k : ℕ} {ms : DictMemState}
    (hwf : ms.WF k) (h : ListAt mem pBuf ms.toList) :
    mem (pBuf + 3) = ms.hdr.getD HDR_FALLBACK 0 := by
  have hhdr_len : ms.hdr.length = 32 := dictMem_hdr_length hwf
  cases ms with
  | small s =>
    unfold DictMemState.toList DictSmallState.toList at h
    have h1 := (listAt_split_append (listAt_split_append h).1).1 3 (by simp [DictMemState.hdr] at hhdr_len; omega)
    rw [h1, ← List.getD_eq_getElem s.hdr 0 (by simp [DictMemState.hdr] at hhdr_len; omega)]
    rfl
  | big s =>
    unfold DictMemState.toList DictBigState.toList DictBigState.fixedList at h
    have hfix := (listAt_split_append h).1
    have hhdr : ListAt mem pBuf s.hdr := by
      repeat (first | exact (listAt_split_append hfix).1 | set hfix := (listAt_split_append hfix).1)
    have h1 := hhdr 3 (by simp [DictMemState.hdr] at hhdr_len; omega)
    rw [h1, ← List.getD_eq_getElem s.hdr 0 (by simp [DictMemState.hdr] at hhdr_len; omega)]
    rfl

/-- For `k < K0`, `DictPostCreate` forces `HDR_FALLBACK = 0`. -/
theorem dictPostCreate_small_fb0 {w k bWord : ℕ} {ms : DictMemState}
    (hk : k < K0) (h : DictPostCreate w k bWord ms) :
    ms.hdr.getD HDR_FALLBACK 0 = 0 := by
  cases ms with
  | small st => exact h.2.2.2.2.2.1
  | big st => exact absurd h.1 (by omega)

/-- For `k < K0`, `DictInsertPost` preserves `HDR_FALLBACK = 0`. -/
theorem dictInsertPost_small_fb0 {k1 k2 val : ℕ} {I : DictBigState → Prop}
    {ms ms' : DictMemState} (hsmall : ∀ st, ms ≠ .big st)
    (hfb : ms.hdr.getD HDR_FALLBACK 0 = 0)
    (hpost : DictInsertPost k1 k2 val I ms ms') :
    ms'.hdr.getD HDR_FALLBACK 0 = 0 := by
  cases ms with
  | big st => exact absurd rfl (hsmall st)
  | small st =>
    cases ms' with
    | big _ => exact False.elim hpost
    | small st' =>
      dsimp only [DictInsertPost] at hpost
      split_ifs at hpost
      · subst hpost; exact hfb
      · subst hpost
        dsimp only [DictMemState.hdr] at hfb ⊢
        rw [inv_getD_set_ne (by unfold HDR_POOLLEN HDR_FALLBACK; omega)]
        exact hfb

/-- Transfer `DictOpsStayFast` across any two memories agreeing on `dictBufPriv`. -/
theorem dictOpsStayFast_congr_mem {w k pBuf outPtr : ℕ} {p : Program}
    {fLk fDel fIns : ℕ} {ω : ℕ → Bool} {ops : List DictOp} {m1 m2 : ℕ → ℕ} {q : ℕ}
    (hm : ∀ a, dictBufPriv pBuf k outPtr a = true → m1 a = m2 a)
    (hst : DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr ops m2 q) :
    DictOpsStayFast w p fLk fDel fIns ω k pBuf outPtr ops m1 q := by
  induction ops generalizing m1 m2 q with
  | nil =>
    cases hst with
    | nil _ _ hfb =>
      refine .nil m1 q ?_
      rw [hm (pBuf + HDR_FALLBACK) (by unfold dictBufPriv HDR_FALLBACK dictMemSize; simp; left; omega)]
      exact hfb
  | cons op rest ih =>
    have hfb_m1 : m1 (pBuf + HDR_FALLBACK) = 0 := by
      have hfb_m2 : m2 (pBuf + HDR_FALLBACK) = 0 := by cases hst <;> assumption
      rw [hm _ (by unfold dictBufPriv HDR_FALLBACK dictMemSize; simp; left; omega)]
      exact hfb_m2
    cases hst with
    | cons_lookup _ hpr hro hrest =>
      obtain ⟨fuel, hf⟩ := hro
      have hfr := (execO_priv_frame hf).2 m1 (fun a ha => hm a (by simpa using ha))
      exact .cons_lookup hfb_m1 hpr ⟨fuel, hfr⟩ (ih (fun a ha => by simp [ha]) hrest)
    | cons_delete _ hpr hro hrest =>
      obtain ⟨fuel, hf⟩ := hro
      have hfr := (execO_priv_frame hf).2 m1 (fun a ha => hm a (by simpa using ha))
      exact .cons_delete hfb_m1 hpr ⟨fuel, hfr⟩ (ih (fun a ha => by simp [ha]) hrest)
    | cons_insert _ hpr hro hrest =>
      obtain ⟨fuel, hf⟩ := hro
      have hfr := (execO_priv_frame hf).2 m1 (fun a ha => hm a (by simpa using ha))
      exact .cons_insert hfb_m1 hpr ⟨fuel, hfr⟩ (ih (fun a ha => by simp [ha]) hrest)

/-! ### 3. Deterministic `RunsO` step lemmas for helper procedures -/

/-- `rdictInitSetup(D, k, bWord)` runs in `≤ 120` steps without reading random bits. -/
theorem rdictInitSetup_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {mem : ℕ → ℕ}
    (hParams : RDictParamsOk w k bWord) (hb_lt : bWord < 2 ^ w)
    (hZ : RDictZeroIn w D k isPriv mem) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ oS stS cS,
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictInitSetup
        (startState [D, k, bWord] mem pos) () oS stS () cS ∧
      oS.value = 0 ∧ stS.pos = pos ∧ cS ≤ 120 ∧
      ListAt stS.mem D [k, bWord, 0, 0, D + roffBuf, D + roffK1 k, D + roffK2 k,
        D + roffV k, 0, 0, 0, 0, 0, 0, 0, 0] ∧
      ListAt stS.mem (D + roffBuf) (List.replicate (dictMemSize k) 0) ∧
      ListAt stS.mem (D + roffK1 k) (List.replicate k 0) ∧
      ListAt stS.mem (D + roffK2 k) (List.replicate k 0) ∧
      ListAt stS.mem (D + roffV k) (List.replicate k 0) ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → stS.mem a = mem a) ∧
      (∀ a, stS.mem a < 2 ^ w) := by
  have hD_lt : D < 2 ^ w := by have := hZ.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hzero_list : ListAt mem D (List.replicate (rdictMemSize k) 0) := fun i hi => by
    simp only [List.length_replicate] at hi
    rw [List.getElem_replicate]
    exact hZ.hZero (D + i) (by omega) (by omega)
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hzero_list
    (by simpa using hZ.hBound) (fun a ha1 ha2 => hZ.hPriv a ha1 (by simpa using ha2))
  have hpre : ((rdictInitSetupSpec w).withCost fun _ _ => 120).pre
      (k, bWord) [D, k, bWord] h0 120 := by
    refine ⟨h0, Heap.empty, 0, 120, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by omega, ?_, rfl, rfl⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hParams⟩, hl0⟩⟩
  obtain ⟨body, oS, stS, cS, hS', cS_rem, hproc, hrun, hq, hinS, _, hcS, hpres, hmemS⟩ :=
    meetsPriv_exec (rdictInitSetup_meetsPriv R.hInitSetup) hpre hin0 hok0
      (by simp [hD_lt, hParams.k_lt, hb_lt]) hZ.hMem ω
  rw [R.hInitSetup] at hproc; injection hproc with hbody; subst hbody
  have hpos : stS.pos = pos :=
    runsO_pos_eq_of_noRandNoCall (by unfold rdictInitSetup stmtNoRandNoCall; trivial) hrun
  obtain ⟨hSa, hSb, cSa, cSb, hdS, rfl, rfl, hpostS, hgcS⟩ := hq
  obtain ⟨D', hpostS'⟩ := (Assn.iSup_apply _ _ _).mp hpostS
  simp only [mul_assoc] at hpostS'
  obtain ⟨⟨hargsS, hoS0⟩, hmem_atoms⟩ := Assn.pure_mul_apply.mp hpostS'
  injection hargsS with hDeq; subst hDeq
  have hinSa : hSa.In stS.mem := ((Heap.in_union hdS).mp hinS).1
  obtain ⟨hShdr, hS1234, ch1, ch2, hdShdr, hEq1, hce1, hShdr_a, hS1234_a⟩ := hmem_atoms
  obtain ⟨hSbuf, hS123, ch3, ch4, hdSbuf, hEq2, hce2, hSbuf_a, hS123_a⟩ := hS1234_a
  obtain ⟨hSk1, hS12, ch5, ch6, hdSk1, hEq3, hce3, hSk1_a, hS12_a⟩ := hS123_a
  obtain ⟨hSk2, hSv, ch7, ch8, hdSk2, hEq4, hce4, hSk2_a, hSv_a⟩ := hS12_a
  have hnd : 0 ≤ cSa := by
    have := Assn.noDebt_list _ _ _ _ hShdr_a
    have := Assn.noDebt_list _ _ _ _ hSbuf_a
    have := Assn.noDebt_list _ _ _ _ hSk1_a
    have := Assn.noDebt_list _ _ _ _ hSk2_a
    have := Assn.noDebt_list _ _ _ _ hSv_a
    omega
  have hgc0 : 0 ≤ cSb := hgcS
  rw [hEq1] at hinSa
  have hinHdr := ((Heap.in_union hdShdr).mp hinSa).1
  have hin1234 := ((Heap.in_union hdShdr).mp hinSa).2
  rw [hEq2] at hin1234
  have hinBuf := ((Heap.in_union hdSbuf).mp hin1234).1
  have hin123 := ((Heap.in_union hdSbuf).mp hin1234).2
  rw [hEq3] at hin123
  have hinK1 := ((Heap.in_union hdSk1).mp hin123).1
  have hin12 := ((Heap.in_union hdSk1).mp hin123).2
  rw [hEq4] at hin12
  have hinK2 := ((Heap.in_union hdSk2).mp hin12).1
  have hinV := ((Heap.in_union hdSk2).mp hin12).2
  exact ⟨oS, stS, cS, hrun, hoS0, hpos, by omega,
    Assn.listAt_of_list hShdr_a hinHdr, Assn.listAt_of_list hSbuf_a hinBuf,
    Assn.listAt_of_list hSk1_a hinK1, Assn.listAt_of_list hSk2_a hinK2,
    Assn.listAt_of_list hSv_a hinV,
    fun a ha => hpres a (hdom0 a (by simpa using ha)), hmemS⟩

/-- `rdictNeedRebuild(D)` runs in `≤ 60` steps without reading random bits or modifying memory. -/
theorem rdictNeedRebuild_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ oN stN cN,
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictNeedRebuild (startState [D] mem pos) ()
        oN stN () cN ∧
      oN.value = (if rs.opCount < k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0 then 0 else 1) ∧
      stN.pos = pos ∧ stN.mem = mem ∧ cN ≤ 60 := by
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  have hbw_eq := hInv.hbWord_eq
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hlen0 : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hInv.hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, _⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hpre : ((rdictNeedRebuildSpec w).withCost fun _ _ => 60).pre rs [D] h0 60 := by
    refine ⟨h0, Heap.empty, 0, 60, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq ▸ hbw_eq ▸ hInv.hParams, hInv.hWF⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hInv.hWF D]
  obtain ⟨body, oN, stN, cN, hN', cN_rem, hproc, hrun, hq, _, _, hcN, _, _⟩ :=
    meetsPriv_exec (rdictNeedRebuild_meetsPriv R.hNeedRebuild) hpre hin0 hok0
      (by simp [hD_lt]) hH.hMem ω
  rw [R.hNeedRebuild] at hproc; injection hproc with hbody; subst hbody
  have hpos : stN.pos = pos :=
    runsO_pos_eq_of_noRandNoCall (by unfold rdictNeedRebuild stmtNoRandNoCall; trivial) hrun
  have hmem_eq : stN.mem = mem :=
    runsO_mem_eq_of_noStoreNoCall (by unfold rdictNeedRebuild stmtNoStoreNoCall; trivial) hrun
  obtain ⟨hNa, hNb, cNa, cNb, _, rfl, rfl, hpostN, hgcN⟩ := hq
  obtain ⟨D', hpostN'⟩ := (Assn.iSup_apply _ _ _).mp hpostN
  obtain ⟨⟨hargsN, hneed_eq⟩, hrsN⟩ := Assn.pure_mul_apply.mp hpostN'
  injection hargsN with hDeq; subst hDeq
  rw [rs.toAssn_eq_list hInv.hWF D] at hrsN
  have hnd : 0 ≤ cNa := Assn.noDebt_list _ _ _ _ hrsN
  have hgc0 : 0 ≤ cNb := hgcN
  exact ⟨oN, stN, cN, hrun, by rw [hneed_eq, hk_eq], hpos, hmem_eq, by omega⟩

/-- `rdictResetOpCount(D)` runs in `≤ 20` steps without reading random bits, modifying only `D + 2`. -/
theorem rdictResetOpCount_runsO {w D k : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {mem : ℕ → ℕ}
    (hk_eq : rs.k = k) (h4w : 4 < 2 ^ w) (hWF : rs.WF)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hList : ListAt mem D (rs.toList D)) (hMem : ∀ a, mem a < 2 ^ w) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ oR stR cR,
      RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictResetOpCount (startState [D] mem pos) ()
        oR stR () cR ∧
      stR.pos = pos ∧ cR ≤ 20 ∧
      ListAt stR.mem D ({ rs with opCount := 0 }.toList D) ∧
      (∀ a, a ≠ D + 2 → stR.mem a = mem a) ∧
      (∀ a, stR.mem a < 2 ^ w) := by
  have hD_lt : D < 2 ^ w := by unfold rdictMemSize dictMemSize at hBound; omega
  have hlen : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, _⟩ := exists_list_heap_priv (w := w) hList
    (by omega) (fun a ha1 ha2 => hPriv a ha1 (by omega))
  have hpre : ((rdictResetOpCountSpec w).withCost fun _ _ => 20).pre rs [D] h0 20 := by
    refine ⟨h0, Heap.empty, 0, 20, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, h4w⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hWF D]
  obtain ⟨body, oR, stR, cR, hR', cR_rem, hproc, hrun, hq, hinR, _, hcR, _, hmemR⟩ :=
    meetsPriv_exec (rdictResetOpCount_meetsPriv R.hResetOp) hpre hin0 hok0
      (by simp [hD_lt]) hMem ω
  rw [R.hResetOp] at hproc; injection hproc with hbody; subst hbody
  have hpos : stR.pos = pos :=
    runsO_pos_eq_of_noRandNoCall (by unfold rdictResetOpCount stmtNoRandNoCall; trivial) hrun
  obtain ⟨hRa, hRb, cRa, cRb, hdR, rfl, rfl, hpostR, hgcR⟩ := hq
  obtain ⟨D', hpostR'⟩ := (Assn.iSup_apply _ _ _).mp hpostR
  obtain ⟨⟨hargsR, _⟩, hrsR⟩ := Assn.pure_mul_apply.mp hpostR'
  injection hargsR with hDeq; subst hDeq
  let rs' : RDictState := { rs with opCount := 0 }
  rw [rs'.toAssn_eq_list hWF D] at hrsR
  have hnd : 0 ≤ cRa := Assn.noDebt_list _ _ _ _ hrsR
  have hgc0 : 0 ≤ cRb := hgcR
  have hlist' : ListAt stR.mem D (rs'.toList D) :=
    Assn.listAt_of_list hrsR ((Heap.in_union hdR).mp hinR).1
  refine ⟨oR, stR, cR, hrun, hpos, by omega, hlist', fun a hne => ?_, hmemR⟩
  have hrun' := hrun
  unfold rdictResetOpCount at hrun'
  rcases runsO_seq_iff.mp hrun' with ⟨_, _, hs, _, _⟩ | ⟨stS, _, _, _, hs, hr, _⟩
  · obtain ⟨_, _, _, _, _, hne', _, _, _⟩ := runsO_store_iff.mp hs; cases hne'
  obtain ⟨xa, va, hea, _, _, _, hstS, _, _⟩ := runsO_store_iff.mp hs
  have hxa : xa = D + 2 := by
    have h2w : 2 < 2 ^ w := by omega
    have hD2_lt : D + 2 < 2 ^ w := by unfold rdictMemSize dictMemSize at hBound; omega
    simp [Expr.evalOut, startState, BinOp.eval, h2w, hD2_lt] at hea; exact hea.symm
  obtain ⟨_, _, _, hstR, _, _⟩ := runsO_ret_iff.mp hr
  rw [hstR, hstS, hxa]
  exact Function.update_of_ne hne va mem

/-- `rdictEnumStep(D)` runs in `≤ 90 * (k + 1) + 50` steps, enumerating live entries `es` of
length `≤ k / 2` into `(o1', o2', ov')`. -/
theorem rdictEnumStep_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {ds : Vizing.Dict.DictState}
    {mem : ℕ → ℕ} (hH : RDictHoldsIn w D k bWord isPriv rs ds mem) (pos : ℕ) (ω : ℕ → Bool) :
    let es := poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0)
    ∃ oE stE cE o1' o2' ov',
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictEnumStep R.fEnum)
        (startState [D] mem pos) () oE stE () cE ∧
      oE.value = es.length ∧ cE ≤ 90 * (k + 1) + 50 ∧
      es.length ≤ k / 2 ∧
      insertEntries Vizing.Dict.DictState.empty es = ds ∧
      o1'.length = k ∧ o2'.length = k ∧ ov'.length = k ∧
      o1'.take es.length = es.map (·.1) ∧
      o2'.take es.length = es.map (·.2.1) ∧
      ov'.take es.length = es.map (·.2.2) ∧
      ListAt stE.mem D ({ rs with o1 := o1', o2 := o2', ov := ov' }.toList D) ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → stE.mem a = mem a) ∧
      (∀ a, stE.mem a < 2 ^ w) := by
  intro es
  have hInv := hH.hInv
  have hk_eq := hInv.hk_eq
  have hbw_eq := hInv.hbWord_eq
  have hD_lt : D < 2 ^ w := by have := hH.hBound; unfold rdictMemSize dictMemSize at this; omega
  have hlen0 : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hInv.hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hH.hList
    (by have := hH.hBound; omega) (fun a ha1 ha2 => hH.hPriv a ha1 (by omega))
  have hpre : ((rdictEnumStepSpec w).withCost fun x _ => 90 * (x.1.k + 1) + 50).pre
      (rs, ds) [D] h0 ((90 * (rs.k + 1) + 50 : ℕ) : ℤ) := by
    refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr ⟨⟨rfl, hk_eq.symm ▸ hbw_eq.symm ▸ hInv⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hInv.hWF D]
  obtain ⟨body, oE, stE, cE, hE', cE_rem, hproc, hrun, hq, hinE, _, hcE, hpres, hmemE⟩ :=
    meetsPriv_exec (rdictEnumStep_meetsPriv R.hEnumStep R.B) hpre hin0 hok0
      (by simp [hD_lt]) hH.hMem ω
  rw [R.hEnumStep] at hproc; injection hproc with hbody; subst hbody
  obtain ⟨hEa, hEb, cEa, cEb, hdE, rfl, rfl, hpostE, hgcE⟩ := hq
  obtain ⟨D', hpostE'⟩ := (Assn.iSup_apply _ _ _).mp hpostE
  obtain ⟨o1', hpostE''⟩ := (Assn.iSup_apply _ _ _).mp hpostE'
  obtain ⟨o2', hpostE'''⟩ := (Assn.iSup_apply _ _ _).mp hpostE''
  obtain ⟨ov', hpostE4⟩ := (Assn.iSup_apply _ _ _).mp hpostE'''
  obtain ⟨⟨hargsE, hcnt_eq, ho1l, ho2l, hovl, ht1, ht2, htv⟩, hrsE⟩ :=
    Assn.pure_mul_apply.mp hpostE4
  injection hargsE with hDeq; subst hDeq
  let rsE : RDictState := { rs with o1 := o1', o2 := o2', ov := ov' }
  have hWFE : rsE.WF := ⟨hInv.hWF.1, ho1l, ho2l, hovl⟩
  rw [rsE.toAssn_eq_list hWFE D] at hrsE
  have hnd : 0 ≤ cEa := Assn.noDebt_list _ _ _ _ hrsE
  have hgc0 : 0 ≤ cEb := hgcE
  have hes_ds : insertEntries Vizing.Dict.DictState.empty es = ds := by
    obtain ⟨hnd_e, hiff⟩ := hInv.hFull.1.enum_correct
    exact insertEntries_empty_eq_of_enum hnd_e hiff
  refine ⟨oE, stE, cE, o1', o2', ov', hrun, hcnt_eq, by rw [hk_eq] at hcE; omega,
    hInv.enum_length_le, hes_ds, hk_eq ▸ ho1l, hk_eq ▸ ho2l, hk_eq ▸ hovl,
    ht1, ht2, htv, Assn.listAt_of_list hrsE ((Heap.in_union hdE).mp hinE).1,
    fun a ha => hpres a (hdom0 a (by omega)), hmemE⟩

/-! ### 4. `rdictTryCreate` and `rdictTryRebuild` `RunsO` + coupling -/

/-- `rdictTryCreate(D + roffBuf, k, bWord)` runs in `≤ tryCreateCostK R.B * (k + 1)` steps. -/
theorem rdictTryCreate_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {mem : ℕ → ℕ}
    (hParams : RDictParamsOk w k bWord) (hb_lt : bWord < 2 ^ w)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hZero : ListAt mem (D + roffBuf) (List.replicate (dictMemSize k) 0))
    (hMem : ∀ a, mem a < 2 ^ w) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ o1 st1 c1,
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryCreate R.fCreate R.fClear)
        (startState [D + roffBuf, k, bWord] mem pos) () o1 st1 () c1 ∧
      (o1.value = 0 ∨ o1.value = 1) ∧
      c1 ≤ tryCreateCostK R.B * (k + 1) ∧
      (∀ a, (a < D + roffBuf ∨ D + roffBuf + dictMemSize k ≤ a) → st1.mem a = mem a) ∧
      (∀ a, st1.mem a < 2 ^ w) ∧
      (o1.value = 0 → ListAt st1.mem (D + roffBuf) (List.replicate (dictMemSize k) 0)) ∧
      (o1.value = 1 → ∃ ms : DictMemState,
        DictFullInv w k ms Vizing.Dict.DictState.empty ∧
        ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        ms.hdr.getD HDR_POOLLEN 0 = 0 ∧
        ListAt st1.mem (D + roffBuf) ms.toList) := by
  have hbd_buf : D + roffBuf + (List.replicate (dictMemSize k) 0).length ≤ 2 ^ w := by
    simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at hBound ⊢; omega
  have hbuf_lt : D + roffBuf < 2 ^ w := by unfold dictMemSize at hbd_buf; simp at hbd_buf; omega
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hZero hbd_buf
    (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
      (by simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at ha2 ⊢; omega))
  have hpre : ((rdictTryCreateSpec w).withCost fun x _ => tryCreateCostK R.B * (x.1 + 1)).pre
      (k, bWord) [D + roffBuf, k, bWord] h0 ((tryCreateCostK R.B * (k + 1) : ℕ) : ℤ) := by
    refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr ⟨⟨rfl, hParams⟩, hl0⟩⟩
  obtain ⟨body, o1, st1, c1, h1', c1_rem, hproc, hrun, hq, hin1, _, hc1, hpres, hmem1⟩ :=
    meetsPriv_exec (rdictTryCreate_meetsPriv R.hTryCreate R.B) hpre hin0 hok0
      (by simp [hbuf_lt, hParams.k_lt, hb_lt]) hMem ω
  rw [R.hTryCreate] at hproc; injection hproc with hbody; subst hbody
  obtain ⟨h1a, h1b, c1a, c1b, hd1, rfl, rfl, hpost1, hgc1⟩ := hq
  obtain ⟨pBuf', hpost1'⟩ := (Assn.iSup_apply _ _ _).mp hpost1
  obtain ⟨⟨hargs1, hv01⟩, hbr⟩ := Assn.pure_mul_apply.mp hpost1'
  injection hargs1 with hpBuf_eq; subst hpBuf_eq
  have hgc0 : 0 ≤ c1b := hgc1
  have hnd : 0 ≤ c1a := by
    rcases hv01 with hv0 | hv1
    · rw [hv0] at hbr; simp only [zero_ne_one, ↓reduceIte] at hbr
      exact Assn.noDebt_list _ _ _ _ hbr
    · rw [hv1] at hbr; simp only [↓reduceIte] at hbr
      obtain ⟨ms, hms⟩ := (Assn.iSup_apply _ _ _).mp hbr
      obtain ⟨⟨hFull, _, _⟩, hms_a⟩ := Assn.pure_mul_apply.mp hms
      rw [DictMemState.toAssn_eq_list hFull.1.hwf (D + roffBuf)] at hms_a
      exact Assn.noDebt_list _ _ _ _ hms_a
  refine ⟨o1, st1, c1, hrun, hv01, by omega,
    fun a ha => hpres a (hdom0 a (by simpa using ha)), hmem1, fun hv0 => ?_, fun hv1 => ?_⟩
  · rw [hv0] at hbr; simp only [zero_ne_one, ↓reduceIte] at hbr
    exact Assn.listAt_of_list hbr ((Heap.in_union hd1).mp hin1).1
  · rw [hv1] at hbr; simp only [↓reduceIte] at hbr
    obtain ⟨ms, hms⟩ := (Assn.iSup_apply _ _ _).mp hbr
    obtain ⟨⟨hFull, hfb0, hpl0⟩, hms_a⟩ := Assn.pure_mul_apply.mp hms
    rw [DictMemState.toAssn_eq_list hFull.1.hwf (D + roffBuf)] at hms_a
    exact ⟨ms, hFull, hfb0, hpl0, Assn.listAt_of_list hms_a ((Heap.in_union hd1).mp hin1).1⟩

/-- Coupling `rdictTryCreate` to `DictAttemptStaysFast`: if `DictAttemptStaysFast` holds for
`phaseOps` starting from `(mem, pos)`, then `rdictTryCreate` returns `1` and leaves
`DictOpsStayFast` holding for `phaseOps` at `(st1.mem, st1.pos)`. -/
theorem rdictTryCreate_stayFast {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {mem : ℕ → ℕ} {pos c1 : ℕ}
    {o1 : Outcome} {st1 : State} {ω : ℕ → Bool} {phaseOps : List DictOp}
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hrun : RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryCreate R.fCreate R.fClear)
      (startState [D + roffBuf, k, bWord] mem pos) () o1 st1 () c1)
    (hstay : DictAttemptStaysFast w p R.fCreate R.fLookup R.fDelete R.fInsert
      k bWord (D + roffBuf) (D + 3) phaseOps mem pos ω) :
    o1.value = 1 ∧
      DictOpsStayFast w p R.fLookup R.fDelete R.fInsert ω k (D + roffBuf) (D + 3)
        phaseOps st1.mem st1.pos := by
  obtain ⟨bodyCr, oCr0, stCr0, cCr0, hprocCr, hrunCr_buf, hstay_ops⟩ := hstay
  have hfb0_buf : stCr0.mem (D + roffBuf + HDR_FALLBACK) = 0 := by
    cases hstay_ops <;> assumption
  have hbuf3_lt : D + roffBuf + 3 < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have h3_lt : 3 < 2 ^ w := by omega
  unfold rdictTryCreate at hrun
  rcases runsO_seq_iff.mp hrun with ⟨_, _, hcallCr, _, _⟩ | ⟨stA, _, _, _, hcallCr, hrest1, _⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallCr; cases hret
  obtain ⟨vsCr, bodyCr', oCr, stCr, cCr, hargsCr, hprocCr', hrunCr, _, rfl, _⟩ :=
    (runsO_call_proc_iff rfl).mp hcallCr
  rw [hprocCr] at hprocCr'; injection hprocCr' with hbeq; subst hbeq
  have hvsCr : vsCr = [D + roffBuf, k, bWord] := by
    simp [WordRAM.evalArgsOut, Expr.evalOut, startState] at hargsCr; exact hargsCr.symm
  subst hvsCr
  obtain ⟨_, hpos_eq, _, hmem_eq⟩ :=
    runsO_priv_agree_on_subregion hrunCr hrunCr_buf rfl rfl (fun _ _ => rfl)
  have hfb0 : stCr.mem (D + roffBuf + 3) = 0 := by
    have hpriv3 : dictBufPriv (D + roffBuf) k (D + 3) (D + roffBuf + HDR_FALLBACK) = true := by
      unfold dictBufPriv HDR_FALLBACK dictMemSize; simp; left; omega
    have := hmem_eq (D + roffBuf + HDR_FALLBACK) hpriv3
    simpa [HDR_FALLBACK] using this.trans hfb0_buf
  rcases runsO_seq_iff.mp hrest1 with ⟨_, _, hfb_a, _, _⟩ | ⟨stB, _, _, _, hfb_a, hrest2, _⟩
  · obtain ⟨_, _, hret, _, _, _⟩ := runsO_assign_iff.mp hfb_a; cases hret
  obtain ⟨vfb, hefb, _, rfl, _, _⟩ := runsO_assign_iff.mp hfb_a
  have hvfb0 : vfb = 0 := by
    simp only [Expr.evalOut, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), startState,
      List.getD, List.getElem?_cons_zero, Option.getD_some, BinOp.eval, h3_lt, ↓reduceIte,
      hbuf3_lt] at hefb
    cases hf : isPriv (D + roffBuf + 3) with
    | false => simp [hf] at hefb
    | true => simp [hf, hfb0] at hefb; exact hefb.symm
  subst hvfb0
  rcases runsO_seq_iff.mp hrest2 with ⟨vret, _, hcond, rfl, _⟩ | ⟨_, _, _, _, hcond, _, _⟩
  · obtain ⟨vc, _, hec, hbr, _⟩ := runsO_cond_iff.mp hcond
    have hvc1 : vc = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, BinOp.eval, h1w] at hec; exact hec.symm
    subst hvc1
    simp only [one_ne_zero, ↓reduceIte] at hbr
    obtain ⟨v1, he1, hvret, rfl, _, _⟩ := runsO_ret_iff.mp hbr
    have hv1 : v1 = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, h1w] at he1; exact he1.symm
    subst hv1
    injection hvret with hvret'
    refine ⟨hvret', ?_⟩
    rw [hpos_eq]
    exact dictOpsStayFast_congr_mem hmem_eq hstay_ops
  · obtain ⟨vc, _, hec, hbr, _⟩ := runsO_cond_iff.mp hcond
    have hvc1 : vc = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, BinOp.eval, h1w] at hec; exact hec.symm
    subst hvc1
    simp only [one_ne_zero, ↓reduceIte] at hbr
    obtain ⟨_, _, hne, _, _, _⟩ := runsO_ret_iff.mp hbr; cases hne

/-- For `k < K0`, `rdictTryCreate` ALWAYS returns `1`. -/
theorem rdictTryCreate_small_eq_one {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {mem : ℕ → ℕ} {pos c1 : ℕ}
    {o1 : Outcome} {st1 : State} {ω : ℕ → Bool}
    (hk_small : k < K0) (hParams : RDictParamsOk w k bWord) (hb_lt : bWord < 2 ^ w)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hZero : ListAt mem (D + roffBuf) (List.replicate (dictMemSize k) 0))
    (hMem : ∀ a, mem a < 2 ^ w)
    (hrun : RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryCreate R.fCreate R.fClear)
      (startState [D + roffBuf, k, bWord] mem pos) () o1 st1 () c1) :
    o1.value = 1 := by
  have hbd_buf : D + roffBuf + (List.replicate (dictMemSize k) 0).length ≤ 2 ^ w := by
    simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at hBound ⊢; omega
  have hbuf_lt : D + roffBuf < 2 ^ w := by unfold dictMemSize at hbd_buf; simp at hbd_buf; omega
  have hbuf3_lt : D + roffBuf + 3 < 2 ^ w := by
    unfold roffBuf RDICT_HDR_SIZE; unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hBound; omega
  have h3_lt : 3 < 2 ^ w := by omega
  obtain ⟨h0, hl0, hin0, hok0, _⟩ := exists_list_heap_priv (w := w) hZero hbd_buf
    (fun a ha1 ha2 => hPriv a (by unfold roffBuf at ha1; omega)
      (by simp only [List.length_replicate, roffBuf, rdictMemSize, RDICT_HDR_SIZE] at ha2 ⊢; omega))
  have hpre_cr : ((dictCreateSpec w).withCost fun x _ => R.B.K_cr * (x.1 + 1)).pre
      (k, bWord) [D + roffBuf, k, bWord] h0 ((R.B.K_cr * (k + 1) : ℕ) : ℤ) := by
    refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    exact (Assn.iSup_apply _ _ _).mpr ⟨D + roffBuf, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, by have := hParams.1; omega, hParams.2.1, hParams.dictMemSize_lt, hParams.2.2.2⟩, hl0⟩⟩
  obtain ⟨bodyCr, oCr, stCr, cCr, hCr', _, hprocCr, hrunCr, hqCr, hinCr, _, _, _, _⟩ :=
    meetsPriv_exec R.B.hCreate hpre_cr hin0 hok0 (by simp [hbuf_lt, hParams.k_lt, hb_lt]) hMem ω
  obtain ⟨hCra, _, _, _, hdCr, rfl, _, hpostCr, _⟩ := hqCr
  obtain ⟨pBuf', hpostCr'⟩ := (Assn.iSup_apply _ _ _).mp hpostCr
  obtain ⟨ms, hpostCr''⟩ := (Assn.iSup_apply _ _ _).mp hpostCr'
  obtain ⟨⟨hargsCr, _, hPost⟩, hms_a⟩ := Assn.pure_mul_apply.mp hpostCr''
  injection hargsCr with hpBuf_eq; subst hpBuf_eq
  have hfb0_ms : ms.hdr.getD HDR_FALLBACK 0 = 0 := dictPostCreate_small_fb0 hk_small hPost
  have hwf_ms : ms.WF k :=
    (DictFullInv.of_postCreate (by have := hParams.1; omega) hParams.dictMemSize_lt hPost).1.hwf
  rw [DictMemState.toAssn_eq_list hwf_ms (D + roffBuf)] at hms_a
  have hfb0 : stCr.mem (D + roffBuf + 3) = 0 :=
    (dictMem_hdr_fb_eq_mem hwf_ms (Assn.listAt_of_list hms_a ((Heap.in_union hdCr).mp hinCr).1)).trans hfb0_ms
  unfold rdictTryCreate at hrun
  rcases runsO_seq_iff.mp hrun with ⟨_, _, hcallCr, _, _⟩ | ⟨stA, _, _, _, hcallCr, hrest1, _⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hret, _, _⟩ := (runsO_call_proc_iff rfl).mp hcallCr; cases hret
  have hcallOCr : RunsO (Oracle.priv fun a => !isPriv a) w p ω
      (.call 3 R.fCreate [.reg 0, .reg 1, .reg 2]) (startState [D + roffBuf, k, bWord] mem pos) ()
      .normal { stCr with regs := Function.update (startState [D + roffBuf, k, bWord] mem pos).regs 3 oCr.value } ()
      (argsSize [.reg 0, .reg 1, .reg 2] + cCr + 1) :=
    (runsO_call_proc_iff rfl).mpr ⟨[D + roffBuf, k, bWord], bodyCr, oCr, stCr, cCr,
      by simp [WordRAM.evalArgsOut, Expr.evalOut, startState], hprocCr, hrunCr, rfl, rfl, rfl⟩
  obtain ⟨_, rfl, _, _⟩ := hcallCr.det hcallOCr
  rcases runsO_seq_iff.mp hrest1 with ⟨_, _, hfb_a, _, _⟩ | ⟨stB, _, _, _, hfb_a, hrest2, _⟩
  · obtain ⟨_, _, hret, _, _, _⟩ := runsO_assign_iff.mp hfb_a; cases hret
  obtain ⟨vfb, hefb, _, rfl, _, _⟩ := runsO_assign_iff.mp hfb_a
  have hpriv3 : isPriv (D + roffBuf + 3) = true :=
    hPriv _ (by unfold roffBuf; omega) (by unfold roffBuf rdictMemSize dictMemSize RDICT_HDR_SIZE; omega)
  have hvfb0 : vfb = 0 := by
    simp [Expr.evalOut, startState, BinOp.eval, h3_lt, hbuf3_lt, hpriv3, hfb0] at hefb
    exact hefb.symm
  subst hvfb0
  rcases runsO_seq_iff.mp hrest2 with ⟨vret, _, hcond, rfl, _⟩ | ⟨_, _, _, _, hcond, _, _⟩
  · obtain ⟨vc, _, hec, hbr, _⟩ := runsO_cond_iff.mp hcond
    have hvc1 : vc = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, BinOp.eval, h1w] at hec; exact hec.symm
    subst hvc1
    simp only [one_ne_zero, ↓reduceIte] at hbr
    obtain ⟨v1, he1, hvret, _, _, _⟩ := runsO_ret_iff.mp hbr
    have hv1 : v1 = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, h1w] at he1; exact he1.symm
    subst hv1; injection hvret
  · obtain ⟨vc, _, hec, hbr, _⟩ := runsO_cond_iff.mp hcond
    have hvc1 : vc = 1 := by
      have h1w : 1 < 2 ^ w := by omega
      simp [Expr.evalOut, BinOp.eval, h1w] at hec; exact hec.symm
    subst hvc1
    simp only [one_ne_zero, ↓reduceIte] at hbr
    obtain ⟨_, _, hne, _, _, _⟩ := runsO_ret_iff.mp hbr; cases hne

/-- `rdictTryRebuild(D, es.length)` runs in `≤ tryRebuildCostK R.B * (k + 1)` steps. -/
theorem rdictTryRebuild_runsO {w D k bWord : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} (R : RDictPlaced w p dp) {rs : RDictState} {es : List (ℕ × ℕ × ℕ)}
    {mem : ℕ → ℕ}
    (hk_eq : rs.k = k) (hbw_eq : rs.bWord = bWord)
    (hParams : RDictParamsOk w k bWord) (hWF : rs.WF)
    (hBound : D + rdictMemSize k ≤ 2 ^ w)
    (hPriv : ∀ a, D ≤ a → a < D + rdictMemSize k → isPriv a = true)
    (hes_le : es.length ≤ k / 2)
    (ho1 : rs.o1.take es.length = es.map (·.1))
    (ho2 : rs.o2.take es.length = es.map (·.2.1))
    (hov : rs.ov.take es.length = es.map (·.2.2))
    (hList : ListAt mem D (rs.toList D)) (hMem : ∀ a, mem a < 2 ^ w) (pos : ℕ) (ω : ℕ → Bool) :
    ∃ o1 st1 c1 ms',
      RunsO (Oracle.priv fun a => !isPriv a) w p ω (rdictTryRebuild R.fClear R.fCreate R.fInsert)
        (startState [D, es.length] mem pos) () o1 st1 () c1 ∧
      (o1.value = 0 ∨ o1.value = 1) ∧
      c1 ≤ tryRebuildCostK R.B * (k + 1) ∧
      ms'.WF k ∧
      ListAt st1.mem D ({ rs with ms := ms' }.toList D) ∧
      (∀ a, (a < D ∨ D + rdictMemSize k ≤ a) → st1.mem a = mem a) ∧
      (∀ a, st1.mem a < 2 ^ w) ∧
      (o1.value = 1 →
        DictFullInv w k ms' (insertEntries Vizing.Dict.DictState.empty es) ∧
        ms'.hdr.getD HDR_FALLBACK 0 = 0 ∧
        ms'.hdr.getD HDR_POOLLEN 0 ≤ es.length) := by
  have hD_lt : D < 2 ^ w := by unfold rdictMemSize dictMemSize at hBound; omega
  have hes_lt : es.length < 2 ^ w := by have := hParams.k_lt; omega
  have hlen : (rs.toList D).length = rdictMemSize k := by rw [rs.toList_length hWF D, hk_eq]
  obtain ⟨h0, hl0, hin0, hok0, hdom0⟩ := exists_list_heap_priv (w := w) hList
    (by omega) (fun a ha1 ha2 => hPriv a ha1 (by omega))
  have hpre : ((rdictTryRebuildSpec w).withCost fun x _ => tryRebuildCostK R.B * (x.1.k + 1)).pre
      (rs, es) [D, es.length] h0 ((tryRebuildCostK R.B * (rs.k + 1) : ℕ) : ℤ) := by
    refine ⟨h0, Heap.empty, 0, _, Heap.disjoint_empty_right h0, (Heap.union_empty h0).symm,
      by dsimp; omega, ?_, rfl, rfl⟩
    refine (Assn.iSup_apply _ _ _).mpr ⟨D, Assn.pure_mul_apply.mpr
      ⟨⟨rfl, hk_eq ▸ hbw_eq ▸ hParams, hWF, hk_eq ▸ hes_le, ho1, ho2, hov⟩, ?_⟩⟩
    rwa [rs.toAssn_eq_list hWF D]
  obtain ⟨body, o1, st1, c1, h1', c1_rem, hproc, hrun, hq, hin1, _, hc1, hpres, hmem1⟩ :=
    meetsPriv_exec (rdictTryRebuild_meetsPriv R.hTryRebuild R.B) hpre hin0 hok0
      (by simp [hD_lt, hes_lt]) hMem ω
  rw [R.hTryRebuild] at hproc; injection hproc with hbody; subst hbody
  obtain ⟨h1a, h1b, c1a, c1b, hd1, rfl, rfl, hpost1, hgc1⟩ := hq
  obtain ⟨D', hpost1'⟩ := (Assn.iSup_apply _ _ _).mp hpost1
  obtain ⟨ms', hpost1''⟩ := (Assn.iSup_apply _ _ _).mp hpost1'
  obtain ⟨⟨hargs1, hv01, hms'_wf, hok_imp⟩, hrs'_a⟩ := Assn.pure_mul_apply.mp hpost1''
  injection hargs1 with hDeq; subst hDeq
  let rs' : RDictState := { rs with ms := ms' }
  have hWF' : rs'.WF := ⟨hms'_wf, hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩
  rw [rs'.toAssn_eq_list hWF' D] at hrs'_a
  have hnd : 0 ≤ c1a := Assn.noDebt_list _ _ _ _ hrs'_a
  have hgc0 : 0 ≤ c1b := hgc1
  refine ⟨o1, st1, c1, ms', hrun, hv01, by rw [hk_eq] at hc1; omega, hk_eq ▸ hms'_wf,
    Assn.listAt_of_list hrs'_a ((Heap.in_union hd1).mp hin1).1,
    fun a ha => hpres a (hdom0 a (by omega)), hmem1, fun hv1 => ?_⟩
  obtain ⟨hFull, hfb0, hpl⟩ := hok_imp hv1
  exact ⟨hk_eq ▸ hFull, hfb0, hpl⟩

end Vizing.DictWrap
