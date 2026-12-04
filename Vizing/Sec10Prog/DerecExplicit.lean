module

public import WordRAM.Derec.Main
public import WordRAM.Derec.Simulate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Explicit word-size threshold for `WordRAM.derec_linear`

`WordRAM.derec_linear Q hQ` (`WordRAM/Derec/Main.lean`) existentially hides the word-size
threshold `W` above which `WordRAM.Derec.compileHost Q` simulates `Q`. For `vizingMainProg`,
which opens one shared dictionary for the entire run, the main procedure computes the dictionary
half-word parameter `bWord = linearWordSize cProg (encodeGraph n es) / 2` using a compile-time
constant `cProg`, so `cProg` must already satisfy `W ≤ cProg` before `Q` is finalized.

This file exposes the exact AST-level threshold `derecMinC Q` directly from the public
compilation primitives in `WordRAM/Derec/Simulate.lean` and proves `derec_linear_explicit`
with `W = derecMinC Q`. Because `compileProg.length`, `progRegBound`, and `procs.length`
depend only on AST structure and not on `.const` literal values, `derecMinC` is invariant
under changing numeric constants inside `vizingMainProg`, breaking any circularity cleanly.

Main exports:
* `derecMinC`: explicit word-size threshold for `WordRAM.Derec.compileHost Q`.
* `derec_linear_explicit`: `WordRAM.derec_linear` with explicit threshold `derecMinC Q` and
  host program `WordRAM.Derec.compileHost Q`.
-/

@[expose] public section

open WordRAM WordRAM.Derec MeasureTheory

namespace Vizing

/-- Explicit word-size threshold above which `WordRAM.Derec.compileHost Q` simulates any guarded
program `Q` at `linearWordSize (c + 1) x`. -/
def derecMinC (Q : Program) : ℕ :=
  max ((compileProg Q).length + frameSize (progRegBound Q) + 3)
      (2 * (frameSize (progRegBound Q) * Q.procs.length) + 2) + 1

private theorem mul_succ_le_two_pow_explicit (a w : ℕ) (hw : 2 * a + 2 ≤ w) :
    a * (w + 1) ≤ 2 ^ w := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
  have ha : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  induction j with
  | zero =>
    have h4 : 2 ^ (2 * a + 2 + 0) = 4 * (2 ^ a) ^ 2 := by ring
    rw [h4]
    nlinarith
  | succ j ih =>
    have hle : a ≤ 2 ^ (2 * a + 2 + j) :=
      le_trans (by omega) (le_trans ha (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have := ih (by omega)
    rw [show 2 * a + 2 + (j + 1) = (2 * a + 2 + j) + 1 by omega, pow_succ]
    nlinarith

private theorem compileHost_runsTo_explicit (Q : Program) {w : ℕ}
    (hw : (compileProg Q).length + frameSize (progRegBound Q) + 3 ≤ w)
    (x : List ℕ) (hx : ∀ v ∈ x, v < 2 ^ w) {D : ℕ}
    (hD : frameSize (progRegBound Q) * D ≤ 2 ^ w)
    (ω : ℕ → Bool) (y : List ℕ) (k : ℕ)
    (hrunD : RunsToD w Q D x (subBits (w + 1) w 1 ω) y k) :
    ∃ cost, RunsTo (w + 1) (compileHost Q) x ω y cost ∧
      cost ≤ simStepConst Q * k + 15 * (x.length + y.length) + (6 * progRegBound Q + 50) := by
  rcases hrunD with ⟨fuel, hrunD⟩
  simp only [runD] at hrunD
  cases fuel with
  | zero => simp [execD] at hrunD
  | succ fuel =>
    simp only [execD] at hrunD
    cases D with
    | zero => simp at hrunD
    | succ d₀ =>
      cases hargs : evalArgs w { mem := initMem x, regs := fun _ => 0, pos := 0 } [.const x.length] with
      | none => simp [hargs] at hrunD
      | some vs =>
        cases hproc0 : Q.procs[0]? with
        | none => simp [hargs, hproc0] at hrunD
        | some body0 =>
          simp only [hargs, hproc0] at hrunD
          cases hbody0 : execD w Q (subBits (w + 1) w 1 ω) d₀ fuel body0
              { mem := initMem x, regs := fun i => vs.getD i 0, pos := 0 } with
          | none => simp only [hbody0] at hrunD; cases hrunD
          | some res0 =>
            rcases res0 with ⟨o₀, stQ', c₀⟩
            simp only [hbody0, Option.some.injEq, Prod.mk.injEq] at hrunD
            rcases hrunD with ⟨ry, rk⟩
            have hxn : x.length < 2 ^ w ∧ vs = [x.length] := by
              simp only [evalArgs, Expr.eval] at hargs
              split_ifs at hargs with hlt
              · simp only [Option.some.injEq] at hargs
                exact ⟨hlt, hargs.symm⟩
            rcases hxn with ⟨hxlen, rfl⟩
            have hpowW : (compileProg Q).length + frameSize (progRegBound Q) + 3 < 2 ^ w :=
              lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hw)
            have hw2 : 2 < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hF_lt : 2 * frameSize (progRegBound Q) < 2 ^ (w + 1) := by rw [pow_succ]; omega
            have hM_lt : (compileProg Q).length < 2 ^ (w + 1) := by rw [pow_succ]; omega
            set C : SimCtx := ⟨Q, w, d₀ + 1, ω, hw2, hF_lt, hM_lt, hD⟩
            have hinitMem_lt : ∀ a, initMem x a < 2 ^ w := fun a => getD_lt_two_pow hx a
            have hinitReg_lt : ∀ r, ([x.length].getD r 0) < 2 ^ w :=
              getD_lt_two_pow (by simpa using hxlen)
            have ⟨hmQ', hrQ', ho₀_lt⟩ := execD_lt_two_pow hbody0 hinitMem_lt hinitReg_lt
            have hyLen : y.length = o₀.value := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hy_eq : y = (List.range o₀.value).map stQ'.mem := by
              rw [← ry]
              cases o₀ <;> simp [Outcome.value]
            have hk_eq : k = c₀ + 2 := by
              rw [← rk]; simp [argsSize]; omega
            obtain ⟨st1, hmvIn, hlen1, hpos1, heven1⟩ :=
              runs_moveInput (H := compileHost Q) (ω := ω) hw2 hxlen
            have hentry0_le : procEntry Q.procs 0 + stmtLen body0 ≤ (compileProg Q).length :=
              procEntry_add_stmtLen_le Q hproc0
            have hentry0_lt : procEntry Q.procs 0 < 2 ^ (w + 1) := by
              have := one_le_stmtLen body0; omega
            obtain ⟨st2, c2, hinitF, hc2, hpos2, hsp2, hpc2, heven2, hlbl2, hoff2, hregs2⟩ :=
              runs_initFrame0 (H := compileHost Q) (ω := ω) (one_le_progRegBound Q) hF_lt
                hentry0_lt hlen1
            have hcode0 := codeAt_compileProg Q hproc0
            have hinv2 : SimInv C 0 0 0
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 } st2 :=
              ⟨hinitMem_lt, hinitReg_lt, fun a => (heven2 a).trans (heven1 a),
                by simpa [SimCtx.F] using hregs2, by simpa [SimCtx.F] using hsp2,
                by simpa [SimCtx.F] using hlbl2, by simpa [SimCtx.F] using hoff2,
                ⟨0, by simp, by rw [hpos2, hpos1]; simp⟩⟩
            obtain ⟨st3, c3, hsr3, hc3, heven3, hpos3, hrest3⟩ :=
              sim_execD C hbody0 (depth := 0) (retLbl := 0) (retOff := 0)
                (start := procEntry Q.procs 0) (next := procEntry Q.procs 0 + stmtLen body0)
                (show 0 + d₀ < d₀ + 1 by omega) hcode0.left
                (by have := one_le_procEntry Q.procs 0; omega)
                hentry0_le (stmtRegBound_le_progRegBound hproc0) rfl hinv2 hpc2
            have hphase3 : ∃ st4 c4, Runs (w + 1) (compileHost Q) ω (mainLoop Q) st2 .normal st4 c4 ∧
                c4 ≤ simStepConst Q * k + 2 ∧
                st4.regs regVal = o₀.value ∧
                (∀ a, st4.mem (2 * a) = stQ'.mem a) := by
              have hCQ : C.Q = Q := rfl
              rw [hCQ] at hc3
              have hAk : simStepConst Q * k = simStepConst Q * c₀ + 2 * simStepConst Q := by
                rw [hk_eq]; ring
              cases o₀ with
              | returned v =>
                rcases hrest3 with ⟨hpc3, hval3⟩
                refine ⟨st3, c3 + 2, hsr3.to_loop hpc3, by omega, hval3, heven3⟩
              | normal =>
                rcases hrest3 with ⟨hpc3, hsp3, hregs3, hlbl3, hoff3, _⟩
                have hinv3 : SimInv C 0 0 0 stQ' st3 :=
                  ⟨hmQ', hrQ', heven3, hregs3, hsp3, hlbl3, hoff3, hpos3⟩
                have hcodeRet : C.code[procEntry Q.procs 0 + stmtLen body0 - 1]? =
                    some (.ret (.const 0)) := by
                  have hr := hcode0.right
                  simp only [compileStmt_length] at hr
                  exact hr.get
                obtain ⟨st4, cRet, hsrRet, hcRet, heven4, _, hpc4, hval4⟩ :=
                  stepRun_ret_const_zero C (depth := 0) (retLbl := 0) (retOff := 0)
                    (show 0 < d₀ + 1 by omega)
                    (by have := one_le_procEntry Q.procs 0; omega) hentry0_le hcodeRet rfl hinv3 hpc3
                refine ⟨st4, c3 + cRet + 2, (hsr3.trans hsrRet).to_loop hpc4, ?_, hval4, heven4⟩
                have hA : 4 * C.code.length + 35 ≤ simStepConst Q := by
                  rw [C.simStepConst_eq]; omega
                omega
            obtain ⟨st4, c4, hloop, hc4, hval4, heven4⟩ := hphase3
            obtain ⟨st5, hmvOut, hmem5⟩ :=
              runs_moveOutput (H := compileHost Q) (ω := ω) hw2 ho₀_lt hval4 heven4
            have h34 : Runs (w + 1) (compileHost Q) ω (.seq (mainLoop Q) moveOutput)
                st2 (.returned o₀.value) st5 (c4 + (15 * o₀.value + 10) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st4, c4, 15 * o₀.value + 10, hloop, hmvOut, rfl⟩
            have h24 : Runs (w + 1) (compileHost Q) ω
                (.seq (initFrame0 (progRegBound Q) (procEntry Q.procs 0))
                  (.seq (mainLoop Q) moveOutput))
                st1 (.returned o₀.value) st5 (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) := by
              rw [runs_seq_iff]; exact Or.inr ⟨st2, c2, _, hinitF, h34, rfl⟩
            have hbodyH : Runs (w + 1) (compileHost Q) ω (hostBody Q)
                { mem := initMem x, regs := fun i => [x.length].getD i 0, pos := 0 }
                (.returned o₀.value) st5
                ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) := by
              simp only [hostBody]
              rw [runs_seq_iff]
              exact Or.inr ⟨st1, 13 * x.length + 5, _, hmvIn, h24, rfl⟩
            set cTotal := 1 + ((13 * x.length + 5) + (c2 + (c4 + (15 * o₀.value + 10) + 1) + 1) + 1) + 1
            have hcallH : Runs (w + 1) (compileHost Q) ω (.call 0 0 [.const x.length])
                { mem := initMem x, regs := fun _ => 0, pos := 0 }
                .normal { st5 with regs := Function.update (fun _ => 0) 0 o₀.value } cTotal := by
              rw [runs_call_iff]
              refine ⟨[x.length], hostBody Q, .returned o₀.value, st5, _, ?_, rfl, hbodyH,
                rfl, rfl, by simp [cTotal, argsSize]⟩
              simp [evalArgs, Expr.eval, show x.length < 2 ^ (w + 1) by rw [pow_succ]; omega]
            rcases hcallH with ⟨fH, hfH⟩
            refine ⟨cTotal, ⟨fH, ?_⟩, by omega⟩
            simp only [run, hfH, Function.update_self, Option.some.injEq, Prod.mk.injEq, and_true]
            rw [hy_eq]
            exact List.map_congr_left fun j hj => hmem5 j (List.mem_range.mp hj)

/-- **Explicit-threshold `WordRAM.derec_linear`**: for any guarded program `Q` and any
`c ≥ derecMinC Q`, `WordRAM.Derec.compileHost Q` (which is non-recursive by
`WordRAM.Derec.compileHost_isNonRecursive Q`) simulates `Q` at `linearWordSize (c + 1) x`
with linear step overhead `A * k + B * (x.length + y.length) + C`. -/
theorem derec_linear_explicit (Q : Program) (hQ : Q.IsGuarded) :
    ∃ A B C : ℕ, ∀ c, derecMinC Q ≤ c →
      ∀ (x : List ℕ) (E : List ℕ → ℕ → Prop),
        coins {ω | ∃ y k, RunsTo (linearWordSize c x) Q x ω y k ∧ E y k} ≤
          coins {ω | ∃ y k cost, RunsTo (linearWordSize (c + 1) x) (compileHost Q) x ω y cost ∧
            E y k ∧ cost ≤ A * k + B * (x.length + y.length) + C} := by
  refine ⟨simStepConst Q, 15, 6 * progRegBound Q + 50, fun c hc x E => ?_⟩
  rw [linearWordSize_succ]
  set w := linearWordSize c x
  have hw_ge : derecMinC Q ≤ w := le_trans hc (lt_linearWordSize c x).le
  have hw1 : (compileProg Q).length + frameSize (progRegBound Q) + 3 ≤ w := by
    unfold derecMinC at hw_ge; omega
  have hw2 : 2 * (frameSize (progRegBound Q) * Q.procs.length) + 2 ≤ w := by
    unfold derecMinC at hw_ge; omega
  have hD : frameSize (progRegBound Q) * (Q.procs.length * (w + 1)) ≤ 2 ^ w := by
    rw [← Nat.mul_assoc]
    exact mul_succ_le_two_pow_explicit (frameSize (progRegBound Q) * Q.procs.length) w hw2
  have hx : ∀ v ∈ x, v < 2 ^ w := fun _ hv => lt_two_pow_linearWordSize_of_mem c hv
  have hw_pos : 1 ≤ w := by unfold derecMinC at hw_ge; omega
  have hmap : coins.map (subBits (w + 1) w 1) = coins :=
    coins_map_subBits 1 (by omega) (by omega)
  calc coins {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k}
      = coins.map (subBits (w + 1) w 1) {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k} := by
        rw [hmap]
    _ = coins (subBits (w + 1) w 1 ⁻¹' {ω | ∃ y k, RunsTo w Q x ω y k ∧ E y k}) :=
        Measure.map_apply (measurable_subBits _ _ _) (measurableSet_runsTo w Q x E)
    _ ≤ _ := by
        refine measure_mono fun ω hω => ?_
        obtain ⟨y, k, hQrun, hE⟩ := hω
        obtain ⟨cost, hHrun, hcost⟩ :=
          compileHost_runsTo_explicit Q hw1 x hx hD ω y k (hQ.runsToD hx hQrun)
        exact ⟨y, k, cost, hHrun, hE, hcost⟩

end Vizing
