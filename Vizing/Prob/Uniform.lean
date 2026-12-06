module

public import Vizing.Prob.Expect
public import Vizing.Prob.OFinal
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax
public import WordRAM.Std.Bits
import Mathlib.Data.Nat.Bitwise

/-!
# Uniform random choice below `k` (`nextPow2Mask` and `randBelowMask`)

Implements uniform sampling of a random number in `{0, …, k - 1}` for any word `1 ≤ k < 2 ^ w`
without overflowing `2 ^ w` (even when `k > 2 ^ (w - 1)`):

* `nextPow2Mask (k)`: deterministic procedure computing `2 ^ (Nat.clog 2 k) - 1` in
  `O(Nat.clog 2 k + 1)` steps (`nextPow2Mask_meets`, `nextPow2Mask_meetsO`).
* `randBelowMask (k, mask)`: given `mask = 2 ^ b - 1` with `1 ≤ k ≤ 2 ^ b` and `b ≤ w`,
  draws `x := rand(); x := x &&& mask` until `x < k`.
  - Exact operational characterization `runs_randBelowMask_iff` (cost `15 + (r + 1) * 10` on
    acceptance at round `r + 1`).
  - Exact joint law `coins_randBelowMask_round`: `((2^b - k) / 2^b)^r * (2^b)⁻¹`.
  - Exact uniform law `coins_randBelowMask_eq`: `k⁻¹` for `v < k`, `0` otherwise.
  - Expected cost `randBelowMask_meetsE`: `15 + 10 * (2 ^ b / k)` (`≤ 35` when `2^b ≤ 2 * k`).
  - Tail bound `randBelowMask_meetsP`: `Pr[cost > 15 + R * 10] ≤ ((2^b - k) / 2^b) ^ R`.

Caller expected-cost averaging rules (`TriE.call_randBelowMask`, `TriE.call_randBelowMask_prob`,
`randBelow`, `uniformMod`) are in `Vizing/Prob/UniformRules.lean`; binomial-domination tails for
loops calling `randBelowMask` are in `Vizing/Prob/LoopBinomRbm.lean`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

/-! ### `nextPow2Mask`: computing `2 ^ (Nat.clog 2 k) - 1` without overflow -/

/-- Compute `2 ^ (Nat.clog 2 k) - 1` for any `k ≥ 1`, without overflowing `2 ^ w`. -/
wram_def nextPow2Mask (k) {
  y := k - 1
  mask := 0
  while y {
    mask := mask + mask + 1
    y := y >>> 1
  }
  return mask
}

/-- Specification of `nextPow2Mask`: returns `2 ^ (Nat.clog 2 k) - 1`. -/
def nextPow2MaskSpec (w : ℕ) : Spec ℕ where
  pre k args := ⌜args = [k] ∧ 1 ≤ k ∧ 1 < 2 ^ w⌝
  post k args v := ⌜args = [k] ∧ v = 2 ^ Nat.clog 2 k - 1⌝

theorem nextPow2MaskSpec_post_zeroCredit (w : ℕ) (k : ℕ) (args : List ℕ) (v : ℕ) :
    Assn.ZeroCredit ((nextPow2MaskSpec w).post k args v) :=
  Assn.zeroCredit_pure _

/-- `nextPow2Mask` meets its specification in `13 * Nat.clog 2 k + 16` steps. -/
theorem nextPow2Mask_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) :
    Meets w p f ((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16) := by
  sep_enter k with hk1 hw1
  sep_words
  have hkm1_lt : k - 1 < 2 ^ w := by wr_omega
  have hsw : Nat.size (k - 1) ≤ w := Nat.size_le.2 hkm1_lt
  have hclog : Nat.clog 2 k = Nat.size (k - 1) := clog_two_eq_size_sub_one k
  sep_run
  sep_while
    (fun q : ℕ × ℕ × ℕ =>
      (⟨[k, q.1, q.2.1],
        q.2.2 + Nat.size q.1 = Nat.size (k - 1) ∧ q.2.1 = 2 ^ q.2.2 - 1,
        13 * Nat.size q.1 + 6, []⟩ : SInv))
    (fun q => q.1) from (k - 1, 0, 0) with ⟨y, mask, j⟩
  · have hy := size_shiftRight_one (Nat.pos_of_ne_zero hcond)
    have hsy : 1 ≤ Nat.size y := Nat.size_pos.2 (Nat.pos_of_ne_zero hcond)
    have hj_lt : j < w := by wr_omega
    have hpow_le : 2 ^ j ≤ 2 ^ (w - 1) :=
      Nat.pow_le_pow_right (by norm_num) (by wr_omega)
    have h2w : 2 * 2 ^ (w - 1) = 2 ^ w := by
      rw [← pow_succ', Nat.sub_add_cancel (by wr_omega : 1 ≤ w)]
    have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hfit1 : (2 ^ j - 1) + (2 ^ j - 1) < 2 ^ w := by wr_omega
    have hfit2 : (2 ^ j - 1) + (2 ^ j - 1) + 1 < 2 ^ w := by wr_omega
    have hpow_step : (2 ^ j - 1) + (2 ^ j - 1) + 1 = 2 ^ (j + 1) - 1 := by
      rw [pow_succ']; wr_omega
    sep_run
    refine le_trans (le_iSup_of_le (y >>> 1, mask_1, j + 1) ?_) (Assn.le_mul_gc _)
    have hlt_y : y >>> 1 < y := by
      rw [Nat.shiftRight_eq_div_pow, pow_one]; omega
    sep_entail
  · simp only [Nat.size_zero, Nat.add_zero] at hinv
    sep_run

/-- `nextPow2Mask` costs `O(Nat.clog 2 k + 1)`. -/
theorem nextPow2Mask_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) :
    MeetsO w p f (nextPow2MaskSpec w) fun k _ => Nat.clog 2 k + 1 :=
  MeetsO.of_meets (nextPow2Mask_meets hp) (by wram_dominated)

/-- Key inequality for `Nat.clog 2 k`: for `1 ≤ k`, `2 ^ Nat.clog 2 k < 2 * k`. -/
theorem two_pow_clog_lt_two_mul {k : ℕ} (hk : 1 ≤ k) : 2 ^ Nat.clog 2 k < 2 * k := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · simp
  · have hpos : 0 < Nat.clog 2 k := Nat.clog_pos (by norm_num) hgt
    have hlt : 2 ^ (Nat.clog 2 k - 1) < k := (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (by omega)
    have hpow : 2 ^ Nat.clog 2 k = 2 * 2 ^ (Nat.clog 2 k - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    omega

theorem le_two_pow_clog (k : ℕ) : k ≤ 2 ^ Nat.clog 2 k :=
  Nat.le_pow_clog (by norm_num) k

theorem clog_le_of_lt_two_pow {k w : ℕ} (hk : k < 2 ^ w) : Nat.clog 2 k ≤ w := by
  rw [clog_two_eq_size_sub_one]
  exact Nat.size_le.2 (by omega)

/-! ### `randBelowMask`: rejection sampling with a bit mask -/

/-- Sample a uniformly random number in `{0, …, k - 1}` using bit-mask `mask = 2 ^ b - 1`
(where `1 ≤ k ≤ 2 ^ b` and `b ≤ w`). -/
wram_def randBelowMask (k, mask) {
  k1 := k - 1
  x := k
  while k1 < x {
    x := rand()
    x := x &&& mask
  }
  return x
}

/-- Specification of `randBelowMask`: given `k` and `mask = 2 ^ b - 1` with `1 ≤ k ≤ 2 ^ b`
and `b ≤ w`, returns a word `v < k`. -/
def randBelowMaskSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre kb args := ⌜args = [kb.1, 2 ^ kb.2 - 1] ∧ 1 ≤ kb.1 ∧ kb.1 ≤ 2 ^ kb.2 ∧ kb.2 ≤ w ∧ 1 < 2 ^ w⌝
  post kb args v := ⌜args = [kb.1, 2 ^ kb.2 - 1] ∧ v < kb.1⌝

theorem randBelowMaskSpec_post_zeroCredit (w : ℕ) (kb : ℕ × ℕ) (args : List ℕ) (v : ℕ) :
    Assn.ZeroCredit ((randBelowMaskSpec w).post kb args v) :=
  Assn.zeroCredit_pure _

/-- Helper: bitwise AND with `2 ^ b - 1` equals `% 2 ^ b`. -/
theorem nat_and_two_pow_sub_one (x b : ℕ) : x &&& (2 ^ b - 1) = x % 2 ^ b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  exact Bool.and_comm _ _

/-- Bitwise AND of `readWord ω pos w` with `2 ^ b - 1` equals `readWord ω pos b` when `b ≤ w`. -/
theorem readWord_and_mask (ω : ℕ → Bool) (pos : ℕ) {b w : ℕ} (hb : b ≤ w) :
    readWord ω pos w &&& (2 ^ b - 1) = readWord ω pos b := by
  rw [nat_and_two_pow_sub_one, readWord_mod ω pos hb]

/-- Loop body of `randBelowMask` runs in `6` steps, putting `readWord ω st.pos b` into reg `3`. -/
private theorem runs_rbm_body_iff {w : ℕ} {p : Program} {ω : ℕ → Bool} {b : ℕ}
    (hb : b ≤ w) {st : State} (hmask : st.regs 1 = 2 ^ b - 1) {o : Outcome} {st' : State} {c : ℕ} :
    Runs w p ω (.seq (.rand 3) (.assign 3 (.bin .and (.reg 3) (.reg 1)))) st o st' c ↔
      o = .normal ∧
      st' = { st with regs := Function.update st.regs 3 (readWord ω st.pos b), pos := st.pos + w } ∧
      c = 6 := by
  have hlt_b : readWord ω st.pos b < 2 ^ w :=
    lt_of_lt_of_le (readWord_lt ω st.pos b) (Nat.pow_le_pow_right (by norm_num) hb)
  constructor
  · intro h
    rcases runs_seq_iff.mp h with ⟨v, c₁, hr, _⟩ | ⟨st₁, c₁, c₂, hr, ha, rfl⟩
    · have := (runs_rand_iff.mp hr).1; cases this
    · obtain ⟨-, rfl, rfl⟩ := runs_rand_iff.mp hr
      obtain ⟨v, he, rfl, rfl, rfl⟩ := runs_assign_iff.mp ha
      simp only [Expr.eval, Function.update_self, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
        hmask, BinOp.eval, readWord_and_mask ω st.pos hb, hlt_b, ↓reduceIte, Option.some.injEq] at he
      subst he
      refine ⟨rfl, ?_, by simp [Expr.size]⟩
      congr 1; funext r; by_cases hr3 : r = 3 <;> simp [hr3]
  · rintro ⟨rfl, rfl, rfl⟩
    let st₁ : State :=
      { st with regs := Function.update st.regs 3 (readWord ω st.pos w), pos := st.pos + w }
    have hr : Runs w p ω (.rand 3) st .normal st₁ 1 := runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩
    have ha : Runs w p ω (.assign 3 (.bin .and (.reg 3) (.reg 1))) st₁ .normal
        { st with regs := Function.update st.regs 3 (readWord ω st.pos b), pos := st.pos + w } 4 := by
      refine runs_assign_iff.mpr ⟨readWord ω st.pos b, ?_, rfl, ?_, by simp [Expr.size]⟩
      · simp [st₁, Expr.eval, hmask, BinOp.eval, readWord_and_mask ω st.pos hb, hlt_b]
      · simp only [st₁]; congr 1; funext r; by_cases hr3 : r = 3 <;> simp [hr3]
    exact runs_seq_iff.mpr (Or.inr ⟨st₁, 1, 4, hr, ha, rfl⟩)

/-- Loop of `randBelowMask`: executes `r` rejections and 1 acceptance (`r ≥ 0`), costing
`4 + r * 10` when starting with `x < k` already (i.e. `r = 0`) or `4 + (r + 1) * 10` when starting
with `k ≤ x`. -/
private theorem runs_rbm_loop_iff {w : ℕ} {p : Program} {ω : ℕ → Bool} {k b : ℕ}
    (hk1 : 1 ≤ k) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) :
    ∀ {c : ℕ} {st : State} {o : Outcome} {st' : State},
      st.regs 1 = 2 ^ b - 1 → st.regs 2 = k - 1 →
      (Runs w p ω (.loop (.bin .lt (.reg 2) (.reg 3))
          (.seq (.rand 3) (.assign 3 (.bin .and (.reg 3) (.reg 1))))) st o st' c ↔
        (st.regs 3 < k ∧ o = .normal ∧ st' = st ∧ c = 4) ∨
        (k ≤ st.regs 3 ∧ ∃ r : ℕ,
          (∀ j < r, k ≤ readWord ω (st.pos + j * w) b) ∧
          readWord ω (st.pos + r * w) b < k ∧
          o = .normal ∧
          st' = { st with
            regs := Function.update st.regs 3 (readWord ω (st.pos + r * w) b),
            pos := st.pos + (r + 1) * w } ∧
          c = 4 + (r + 1) * 10)) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro st o st' hmask hk2
    have heval : (Expr.bin .lt (.reg 2) (.reg 3)).eval w st =
        some (if k - 1 < st.regs 3 then 1 else 0) := by
      simp only [Expr.eval, hk2, BinOp.eval]
      split_ifs <;> first | rfl | omega
    constructor
    · intro hrun
      rcases runs_loop_iff.mp hrun with
          ⟨he, ho, hst', hc⟩
        | ⟨v, u, c₁, he, hv, hbody, rfl, rfl⟩
        | ⟨v, st₁, c₁, c₂, he, hv, hbody, hrest, rfl⟩
      · rw [heval] at he; injection he with hv0
        have hnot : ¬ (k - 1 < st.regs 3) := by split_ifs at hv0 with h; exact h
        exact Or.inl ⟨by omega, ho, hst', by simpa [Expr.size] using hc⟩
      · have := ((runs_rbm_body_iff hb hmask).mp hbody).1; cases this
      · rw [heval] at he; injection he with hv1
        have hge : k ≤ st.regs 3 := by
          have : k - 1 < st.regs 3 := by split_ifs at hv1 with h <;> simp_all
          omega
        obtain ⟨-, rfl, rfl⟩ := (runs_rbm_body_iff hb hmask).mp hbody
        let st₁' : State :=
          { st with regs := Function.update st.regs 3 (readWord ω st.pos b), pos := st.pos + w }
        have hmask₁ : st₁'.regs 1 = 2 ^ b - 1 := by simp [st₁', hmask]
        have hk2₁ : st₁'.regs 2 = k - 1 := by simp [st₁', hk2]
        have hih := (ih c₂ (by simp [Expr.size]) (st := st₁') hmask₁ hk2₁).mp hrest
        right; refine ⟨hge, ?_⟩
        rcases hih with ⟨hxlt, rfl, rfl, rfl⟩ | ⟨hxge, r, hall, hlast, rfl, rfl, rfl⟩
        · simp only [st₁', Function.update_self] at hxlt
          refine ⟨0, fun j hj => by omega, by simpa using hxlt, rfl, ?_, by simp [Expr.size]⟩
          simp [st₁']
        · simp only [st₁', Function.update_self] at hxge
          refine ⟨r + 1, fun j hj => ?_, ?_, rfl, ?_, by simp [Expr.size]; omega⟩
          · cases j with
            | zero => simpa using hxge
            | succ j =>
              have := hall j (by omega)
              rwa [show st.pos + w + j * w = st.pos + (j + 1) * w by ring] at this
          · rwa [show st.pos + w + r * w = st.pos + (r + 1) * w by ring] at hlast
          · simp only [st₁']
            congr 1
            · funext i
              by_cases hi : i = 3
              · subst hi; simp [show st.pos + w + r * w = st.pos + (r + 1) * w by ring]
              · simp [hi]
            · ring
    · rintro (⟨hlt, ho, hst', hc⟩ | ⟨hge, r, hall, hlast, ho, hst', hc⟩)
      · rw [ho, hst', hc]
        have he0 : (Expr.bin .lt (.reg 2) (.reg 3)).eval w st = some 0 := by
          rw [heval, ite_eq_right (by omega)]
        exact runs_loop_iff.mpr (Or.inl ⟨he0, rfl, rfl, by simp [Expr.size]⟩)
      · rw [ho, hst', hc]
        have he1 : (Expr.bin .lt (.reg 2) (.reg 3)).eval w st = some 1 := by
          rw [heval, ite_eq_left (by omega)]
        let st₁ : State :=
          ⟨st.mem, Function.update st.regs 3 (readWord ω st.pos b), st.pos + w⟩
        have hbody : Runs w p ω (.seq (.rand 3) (.assign 3 (.bin .and (.reg 3) (.reg 1)))) st .normal st₁ 6 :=
          (runs_rbm_body_iff hb hmask).mpr ⟨rfl, rfl, rfl⟩
        have hmask₁ : st₁.regs 1 = 2 ^ b - 1 := by simp [st₁, hmask]
        have hk2₁ : st₁.regs 2 = k - 1 := by
          simp [st₁, hk2]
        cases r with
        | zero =>
          simp only [zero_mul, add_zero] at hlast
          have hrest := (ih 4 (by omega) (st := st₁) hmask₁ hk2₁).mpr
            (Or.inl ⟨by simpa [st₁] using hlast, rfl, rfl, rfl⟩)
          exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨1, st₁, 6, 4, he1, one_ne_zero, hbody,
            by simpa [st₁] using hrest, by simp [Expr.size]⟩))
        | succ r =>
          have hxge : k ≤ st₁.regs 3 := by simpa [st₁] using hall 0 (Nat.zero_lt_succ r)
          let stFinal : State :=
            ⟨st.mem, Function.update st.regs 3 (readWord ω (st.pos + (r + 1) * w) b), st.pos + (r + 2) * w⟩
          have hrest : Runs w p ω (.loop (.bin .lt (.reg 2) (.reg 3))
              (.seq (.rand 3) (.assign 3 (.bin .and (.reg 3) (.reg 1))))) st₁ .normal
              stFinal (4 + (r + 1) * 10) := by
            have h1 := (ih (4 + (r + 1) * 10) (by omega) (st := st₁) hmask₁ hk2₁).mpr (Or.inr ⟨hxge, r,
              fun j hj => by
                have := hall (j + 1) (by omega)
                rwa [show st.pos + (j + 1) * w = st₁.pos + j * w by dsimp [st₁]; ring] at this,
              by rwa [show st.pos + (r + 1) * w = st₁.pos + r * w by dsimp [st₁]; ring] at hlast,
              rfl, rfl, rfl⟩)
            have heq : stFinal = { st₁ with
                regs := Function.update st₁.regs 3 (readWord ω (st₁.pos + r * w) b),
                pos := st₁.pos + (r + 1) * w } := by
              simp only [stFinal, st₁]
              congr 1
              · funext i
                by_cases hi : i = 3
                · subst hi; simp [show st.pos + w + r * w = st.pos + (r + 1) * w by ring]
                · simp [hi]
              · ring
            rwa [heq]
          exact runs_loop_iff.mpr (Or.inr (Or.inr ⟨1, st₁, 6, 4 + (r + 1) * 10, he1, one_ne_zero,
            hbody, hrest, by simp [Expr.size]; omega⟩))

/-- Forward characterization of `randBelowMask`: any halting run finds a first round `r` with
`v = readWord ω (pos + r * w) b < k`, returns `v` in `15 + (r + 1) * 10` steps, preserves memory,
and advances `pos` by `(r + 1) * w`. -/
theorem runs_randBelowMask_mp {w : ℕ} {p : Program} {ω : ℕ → Bool} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    {mem : ℕ → ℕ} {pos : ℕ} {o : Outcome} {st' : State} {c : ℕ}
    (hrun : Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) o st' c) :
    ∃ r v, v < k ∧
      (∀ j < r, k ≤ readWord ω (pos + j * w) b) ∧
      readWord ω (pos + r * w) b = v ∧
      o = .returned v ∧
      st'.mem = mem ∧
      st'.pos = pos + (r + 1) * w ∧
      c = 15 + (r + 1) * 10 := by
  have hkm1_lt : k - 1 < 2 ^ w := by
    have := le_trans hkb (Nat.pow_le_pow_right (by norm_num) hb); omega
  let st0 := startState [k, 2 ^ b - 1] mem pos
  let st1 : State := { st0 with regs := Function.update st0.regs 2 (k - 1) }
  let st2 : State := { st1 with regs := Function.update st1.regs 3 k }
  have h1 : Runs w p ω (.assign 2 (.bin .sub (.reg 0) (.const 1))) st0 .normal st1 4 := by
    refine runs_assign_iff.mpr ⟨k - 1, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [st0, startState, Expr.eval, hw1, BinOp.eval, hkm1_lt]
  have h2 : Runs w p ω (.assign 3 (.reg 0)) st1 .normal st2 2 := by
    refine runs_assign_iff.mpr ⟨k, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [st1, st0, startState, Expr.eval]
  have hmask2 : st2.regs 1 = 2 ^ b - 1 := by
    simp [st2, st1, st0, startState]
  have hk2 : st2.regs 2 = k - 1 := by
    simp [st2, st1]
  have hx2 : st2.regs 3 = k := by simp [st2]
  unfold randBelowMask at hrun
  rcases runs_seq_iff.mp hrun with ⟨_, _, ha1, _⟩ | ⟨sa1, ca1, cr1, ha1, hr1, rfl⟩
  · cases (ha1.det h1).1
  · obtain ⟨_, rfl, rfl⟩ := ha1.det h1
    rcases runs_seq_iff.mp hr1 with ⟨_, _, ha2, _⟩ | ⟨sa2, ca2, cr2, ha2, hr2, rfl⟩
    · cases (ha2.det h2).1
    · obtain ⟨_, rfl, rfl⟩ := ha2.det h2
      rcases runs_seq_iff.mp hr2 with ⟨_, _, hlp, _⟩ | ⟨slp, clp, crt, hlp, hrt, rfl⟩
      · rcases (runs_rbm_loop_iff hk1 hb hw1 hmask2 hk2).mp hlp with ⟨_, hno, _⟩ | ⟨_, _, _, _, hno, _⟩ <;> cases hno
      · rcases (runs_rbm_loop_iff hk1 hb hw1 hmask2 hk2).mp hlp with ⟨hlt, _⟩ | ⟨_, r, hall, hlast, -, rfl, rfl⟩
        · omega
        · obtain ⟨v, hev, rfl, rfl, rfl⟩ := runs_ret_iff.mp hrt
          simp only [Expr.eval, Function.update_self, Option.some.injEq] at hev
          subst hev
          exact ⟨r, readWord ω (pos + r * w) b, hlast, hall, rfl, rfl, rfl, rfl, by simp [Expr.size]; omega⟩

/-- Backward characterization of `randBelowMask`: if round `r` is the first round with
`readWord ω (pos + r * w) b = v < k`, then `randBelowMask` returns `v` in `15 + (r + 1) * 10`
steps, preserving memory and advancing `pos` by `(r + 1) * w`. -/
theorem runs_randBelowMask_of_round {w : ℕ} {p : Program} {ω : ℕ → Bool} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    {mem : ℕ → ℕ} {pos r v : ℕ} (hv : v < k)
    (hall : ∀ j < r, k ≤ readWord ω (pos + j * w) b)
    (hlast : readWord ω (pos + r * w) b = v) :
    ∃ st', Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) (.returned v) st'
        (15 + (r + 1) * 10) ∧
      st'.mem = mem ∧ st'.pos = pos + (r + 1) * w := by
  have hkm1_lt : k - 1 < 2 ^ w := by
    have := le_trans hkb (Nat.pow_le_pow_right (by norm_num) hb); omega
  let st0 := startState [k, 2 ^ b - 1] mem pos
  let st1 : State := { st0 with regs := Function.update st0.regs 2 (k - 1) }
  let st2 : State := { st1 with regs := Function.update st1.regs 3 k }
  let slp : State :=
    { st2 with regs := Function.update st2.regs 3 v, pos := pos + (r + 1) * w }
  have h1 : Runs w p ω (.assign 2 (.bin .sub (.reg 0) (.const 1))) st0 .normal st1 4 := by
    refine runs_assign_iff.mpr ⟨k - 1, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [st0, startState, Expr.eval, hw1, BinOp.eval, hkm1_lt]
  have h2 : Runs w p ω (.assign 3 (.reg 0)) st1 .normal st2 2 := by
    refine runs_assign_iff.mpr ⟨k, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [st1, st0, startState, Expr.eval]
  have hmask2 : st2.regs 1 = 2 ^ b - 1 := by
    simp [st2, st1, st0, startState]
  have hk2 : st2.regs 2 = k - 1 := by
    simp [st2, st1]
  have hlp : Runs w p ω (.loop (.bin .lt (.reg 2) (.reg 3))
      (.seq (.rand 3) (.assign 3 (.bin .and (.reg 3) (.reg 1))))) st2 .normal slp (4 + (r + 1) * 10) := by
    refine (runs_rbm_loop_iff hk1 hb hw1 hmask2 hk2).mpr (Or.inr ⟨by simp [st2], r, hall,
      ?_, rfl, ?_, rfl⟩)
    · simpa [st2, st1, st0, startState, hlast] using hv
    · simp [slp, st2, st1, st0, startState, hlast]
  have hrt : Runs w p ω (.ret (.reg 3)) slp (.returned v) slp 2 :=
    runs_ret_iff.mpr ⟨v, by simp [slp, Expr.eval], rfl, rfl, by simp [Expr.size]⟩
  refine ⟨slp, ?_, rfl, rfl⟩
  unfold randBelowMask
  refine runs_seq_iff.mpr (Or.inr ⟨st1, 4, 2 + (4 + (r + 1) * 10 + 2 + 1) + 1, h1, ?_, by omega⟩)
  refine runs_seq_iff.mpr (Or.inr ⟨st2, 2, 4 + (r + 1) * 10 + 2 + 1, h2, ?_, by omega⟩)
  exact runs_seq_iff.mpr (Or.inr ⟨slp, 4 + (r + 1) * 10, 2, hlp, hrt, by omega⟩)

/-! ### Exact joint and marginal laws of `randBelowMask` -/

/-- Event that `randBelowMask` starting at bit `pos` rejects the first `r` draws and accepts `v`
on draw `r` (0-indexed). -/
def rbmRoundSet (w k b pos r v : ℕ) : Set (ℕ → Bool) :=
  {ω | (∀ j < r, k ≤ readWord ω (pos + j * w) b) ∧ readWord ω (pos + r * w) b = v}

theorem dependsOn_rbmRoundSet (w k b pos r v : ℕ) (hb : b ≤ w) :
    DependsOn (· ∈ rbmRoundSet w k b pos r v) {i | pos ≤ i ∧ i < pos + (r + 1) * w} := by
  intro ω₁ ω₂ h
  have hword : ∀ j ≤ r, readWord ω₁ (pos + j * w) b = readWord ω₂ (pos + j * w) b := by
    intro j hj
    refine readWord_congr fun i hi₁ hi₂ => h i ⟨by omega, ?_⟩
    have : (j + 1) * w ≤ (r + 1) * w := Nat.mul_le_mul_right w (by omega)
    rw [Nat.succ_mul] at this
    omega
  show ((∀ j < r, k ≤ readWord ω₁ (pos + j * w) b) ∧ readWord ω₁ (pos + r * w) b = v) =
    ((∀ j < r, k ≤ readWord ω₂ (pos + j * w) b) ∧ readWord ω₂ (pos + r * w) b = v)
  apply propext
  constructor
  · rintro ⟨hall, hlast⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [← hword j (by omega)]; exact hall j hj
    · rw [← hword r le_rfl]; exact hlast
  · rintro ⟨hall, hlast⟩
    refine ⟨fun j hj => ?_, ?_⟩
    · rw [hword j (by omega)]; exact hall j hj
    · rw [hword r le_rfl]; exact hlast

theorem measurableSet_rbmRoundSet (w k b pos r v : ℕ) (hb : b ≤ w) :
    MeasurableSet (rbmRoundSet w k b pos r v) :=
  measurableSet_of_dependsOn_finite
    ((Set.finite_lt_nat (pos + (r + 1) * w)).subset fun _ hi => (Set.mem_ofPred_eq.mp hi).2)
    (dependsOn_rbmRoundSet w k b pos r v hb)

theorem rbmRoundSet_disjoint {w k b pos r₁ r₂ v₁ v₂ : ℕ}
    (hv₁ : v₁ < k) (hv₂ : v₂ < k) (hne : (r₁, v₁) ≠ (r₂, v₂)) :
    Disjoint (rbmRoundSet w k b pos r₁ v₁) (rbmRoundSet w k b pos r₂ v₂) := by
  rw [Set.disjoint_left]
  rintro ω ⟨hall₁, hlast₁⟩ ⟨hall₂, hlast₂⟩
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · have := hall₂ r₁ hlt; omega
  · exact hne (Prod.ext rfl (hlast₁.symm.trans hlast₂))
  · have := hall₁ r₂ hgt; omega

/-- Helper: `1 - (k / 2 ^ b) = (2 ^ b - k) / 2 ^ b` in `ENNReal` when `k ≤ 2 ^ b`. -/
theorem one_sub_div_two_pow {k b : ℕ} (_hkb : k ≤ 2 ^ b) :
    (1 : ENNReal) - (k : ENNReal) / (2 ^ b : ENNReal) =
      ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal) := by
  have h2pos : (2 ^ b : ENNReal) ≠ 0 := by positivity
  have h2top : (2 ^ b : ENNReal) ≠ ⊤ := by simp
  rw [show (1 : ENNReal) = (2 ^ b : ENNReal) / (2 ^ b : ENNReal) from (ENNReal.div_self h2pos h2top).symm]
  rw [← ENNReal.sub_div fun _ _ => h2pos]
  have hsub : ((2 ^ b - k : ℕ) : ENNReal) = (2 ^ b : ENNReal) - (k : ENNReal) := by
    rw [ENNReal.natCast_sub]; simp
  rw [hsub]

/-- Exact measure of `rbmRoundSet w k b pos r v`: `((2 ^ b - k) / 2 ^ b) ^ r * (2 ^ b)⁻¹`. -/
theorem coins_rbmRoundSet {w k b : ℕ} (hkb : k ≤ 2 ^ b) (hb : b ≤ w)
    (pos r v : ℕ) (hv : v < k) :
    coins (rbmRoundSet w k b pos r v) =
      (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ r * (2 ^ b : ENNReal)⁻¹ := by
  induction r generalizing pos with
  | zero =>
    have hset : rbmRoundSet w k b pos 0 v = {ω | readWord ω pos b = v} := by
      ext ω; simp [rbmRoundSet]
    rw [hset, pow_zero, one_mul]
    exact coins_readWord_eq pos b v (lt_of_lt_of_le hv hkb)
  | succ r ih =>
    have hset : rbmRoundSet w k b pos (r + 1) v =
        {ω | k ≤ readWord ω pos b} ∩ rbmRoundSet w k b (pos + w) r v := by
      ext ω
      simp only [rbmRoundSet, Set.mem_inter_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hall, hlast⟩
        refine ⟨by simpa using hall 0 (Nat.zero_lt_succ r), fun j hj => ?_, ?_⟩
        · have := hall (j + 1) (by omega)
          rwa [show pos + (j + 1) * w = pos + w + j * w by ring] at this
        · rwa [show pos + (r + 1) * w = pos + w + r * w by ring] at hlast
      · rintro ⟨h0, hall, hlast⟩
        refine ⟨fun j hj => ?_, ?_⟩
        · cases j with
          | zero => simpa using h0
          | succ j =>
            have := hall j (by omega)
            rwa [show pos + w + j * w = pos + (j + 1) * w by ring] at this
        · rwa [show pos + w + r * w = pos + (r + 1) * w by ring] at hlast
    have hA : DependsOn (· ∈ {ω : ℕ → Bool | k ≤ readWord ω pos b}) {i | i < pos + w} := by
      intro ω₁ ω₂ h
      have hw : readWord ω₁ pos b = readWord ω₂ pos b :=
        readWord_congr fun i hi₁ hi₂ => h i (show i < pos + w by omega)
      show (k ≤ readWord ω₁ pos b) = (k ≤ readWord ω₂ pos b)
      rw [hw]
    have hB : DependsOn (· ∈ rbmRoundSet w k b (pos + w) r v) {i | pos + w ≤ i} :=
      (dependsOn_rbmRoundSet w k b (pos + w) r v hb).mono fun _ hi => (Set.mem_ofPred_eq.mp hi).1
    have hge_meas : coins {ω | k ≤ readWord ω pos b} =
        ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal) := by
      have hcompl : {ω : ℕ → Bool | k ≤ readWord ω pos b} = {ω | readWord ω pos b < k}ᶜ := by
        ext ω; simp [not_lt]
      have hm : MeasurableSet {ω : ℕ → Bool | readWord ω pos b < k} :=
        (measurable_readWord pos b) (measurableSet_Iio)
      rw [hcompl, prob_compl_eq_one_sub hm, coins_readWord_lt pos b k hkb, one_sub_div_two_pow hkb]
    rw [hset, coins_inter_eq_mul_lt_ge (pos + w) hA hB, hge_meas, ih (pos + w), pow_succ', mul_assoc]

/-- Exact probability of accepting `v < k` on round `r + 1` (after `r` rejections). -/
theorem coins_randBelowMask_round {w : ℕ} {p : Program} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (mem : ℕ → ℕ) (pos : ℕ) (r v : ℕ) (hv : v < k) :
    coins {ω | ∃ st', Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
        (.returned v) st' (15 + (r + 1) * 10)} =
      (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ r * (2 ^ b : ENNReal)⁻¹ := by
  have hset : {ω | ∃ st', Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
      (.returned v) st' (15 + (r + 1) * 10)} = rbmRoundSet w k b pos r v := by
    ext ω
    constructor
    · rintro ⟨st', hrun⟩
      obtain ⟨r', v', -, hall, hlast, ho, -, -, hc⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
      injection ho with hv'
      have hr' : r' = r := by omega
      subst hr'; subst hv'
      exact ⟨hall, hlast⟩
    · rintro ⟨hall, hlast⟩
      obtain ⟨st', hrun, -, -⟩ := runs_randBelowMask_of_round hk1 hkb hb hw1 hv hall hlast
      exact ⟨st', hrun⟩
  rw [hset]
  exact coins_rbmRoundSet hkb hb pos r v hv

/-- **Exact uniform law of `randBelowMask`**: for every `v < k`, `randBelowMask` returns `v`
with exact probability `1 / k`. -/
theorem coins_randBelowMask_eq {w : ℕ} {p : Program} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (mem : ℕ → ℕ) (pos v : ℕ) (hv : v < k) :
    coins {ω | ∃ st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
        (.returned v) st' c} = (k : ENNReal)⁻¹ := by
  have hset : {ω | ∃ st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
      (.returned v) st' c} = ⋃ r : ℕ, rbmRoundSet w k b pos r v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨st', c, hrun⟩
      obtain ⟨r, v', -, hall, hlast, ho, -, -, -⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
      injection ho with hv'; subst hv'
      exact ⟨r, hall, hlast⟩
    · rintro ⟨r, hall, hlast⟩
      obtain ⟨st', hrun, -, -⟩ := runs_randBelowMask_of_round hk1 hkb hb hw1 hv hall hlast
      exact ⟨st', 15 + (r + 1) * 10, hrun⟩
  rw [hset, measure_iUnion]
  · simp_rw [coins_rbmRoundSet hkb hb pos _ v hv, ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    rw [← one_sub_div_two_pow hkb]
    have hle1 : (k : ENNReal) / (2 ^ b : ENNReal) ≤ 1 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
      exact_mod_cast hkb
    have hsub : (1 : ENNReal) - (1 - (k : ENNReal) / (2 ^ b : ENNReal)) =
        (k : ENNReal) / (2 ^ b : ENNReal) := by
      have hne : (k : ENNReal) / (2 ^ b : ENNReal) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.one_ne_top hle1
      have h1 : (1 : ENNReal) - (k : ENNReal) / (2 ^ b : ENNReal) + (k : ENNReal) / (2 ^ b : ENNReal) = 1 :=
        tsub_add_cancel_of_le hle1
      exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm
    have hk_ne0 : (k : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hsub, ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)),
      div_eq_mul_inv, mul_comm (2 ^ b : ENNReal), mul_assoc,
      ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
  · intro r₁ r₂ hne
    exact rbmRoundSet_disjoint hv hv (fun h => hne (congrArg Prod.fst h))
  · intro r
    exact measurableSet_rbmRoundSet w k b pos r v hb

/-- `randBelowMask` never returns a value `≥ k`. -/
theorem coins_randBelowMask_eq_of_ge {w : ℕ} {p : Program} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (mem : ℕ → ℕ) (pos v : ℕ) (hv : k ≤ v) :
    coins {ω | ∃ st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
        (.returned v) st' c} = 0 := by
  have hempty : {ω | ∃ st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
      (.returned v) st' c} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists]
    intro st' c hrun
    obtain ⟨_, v', hv', _, _, ho, _, _, _⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
    injection ho with hv''; omega
  rw [hempty, measure_empty]

/-- Measure of accepting any `v < k` on round `r + 1`. -/
theorem coins_rbmRoundUnion {w k b : ℕ} (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (pos r : ℕ) :
    coins (⋃ v ∈ Finset.range k, rbmRoundSet w k b pos r v) =
      (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ r *
        ((k : ENNReal) / (2 ^ b : ENNReal)) := by
  rw [measure_biUnion_finset]
  · simp_rw [Finset.sum_congr rfl fun v hv =>
      coins_rbmRoundSet hkb hb pos r v (Finset.mem_range.mp hv)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, ← div_eq_mul_inv]
  · intro v₁ hv₁ v₂ hv₂ hne
    exact rbmRoundSet_disjoint (Finset.mem_range.mp hv₁) (Finset.mem_range.mp hv₂)
      (fun h => hne (congrArg Prod.snd h))
  · intro v _
    exact measurableSet_rbmRoundSet w k b pos r v hb

/-- `randBelowMask` terminates with probability `1`. -/
theorem coins_randBelowMask_halts {w : ℕ} {p : Program} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (mem : ℕ → ℕ) (pos : ℕ) :
    coins {ω | ∃ o st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) o st' c} = 1 := by
  have hset : {ω | ∃ o st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) o st' c} =
      ⋃ v ∈ Finset.range k, {ω | ∃ st' c, Runs w p ω randBelowMask
        (startState [k, 2 ^ b - 1] mem pos) (.returned v) st' c} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
    constructor
    · rintro ⟨o, st', c, hrun⟩
      obtain ⟨_, v, hv, _, _, rfl, _, _, _⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
      exact ⟨v, hv, st', c, hrun⟩
    · rintro ⟨v, -, st', c, hrun⟩
      exact ⟨.returned v, st', c, hrun⟩
  rw [hset, measure_biUnion_finset]
  · have hsum : ∑ v ∈ Finset.range k, coins {ω | ∃ st' c, Runs w p ω randBelowMask
        (startState [k, 2 ^ b - 1] mem pos) (.returned v) st' c} =
        ∑ _v ∈ Finset.range k, (k : ENNReal)⁻¹ :=
      Finset.sum_congr rfl fun v hv =>
        coins_randBelowMask_eq hk1 hkb hb hw1 mem pos v (Finset.mem_range.mp hv)
    rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp)]
  · intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨st₁, c₁, h₁⟩ ⟨st₂, c₂, h₂⟩
    have ho := (h₁.det h₂).1
    injection ho with hv; exact hne hv
  · intro v hv
    have heq : {ω | ∃ st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos)
        (.returned v) st' c} = ⋃ r : ℕ, rbmRoundSet w k b pos r v := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · rintro ⟨st', c, hrun⟩
        obtain ⟨r, v', -, hall, hlast, ho, -, -, -⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
        injection ho with hv'; subst hv'; exact ⟨r, hall, hlast⟩
      · rintro ⟨r, hall, hlast⟩
        obtain ⟨st', hrun, -, -⟩ := runs_randBelowMask_of_round hk1 hkb hb hw1
          (Finset.mem_range.mp hv) hall hlast
        exact ⟨st', 15 + (r + 1) * 10, hrun⟩
    rw [heq]
    exact MeasurableSet.iUnion fun r => measurableSet_rbmRoundSet w k b pos r v hb

/-- Failure probability after `R` rejection-sampling rounds:
`coins {ω | ¬ ∃ o st' c, Runs ... ∧ c ≤ 15 + R * 10} = ((2 ^ b - k) / 2 ^ b) ^ R`. -/
theorem coins_randBelowMask_cost_gt {w : ℕ} {p : Program} {k b : ℕ}
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (hb : b ≤ w) (hw1 : 1 < 2 ^ w)
    (mem : ℕ → ℕ) (pos R : ℕ) :
    coins {ω | ¬ ∃ o st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) o st' c ∧
        c ≤ 15 + R * 10} =
      (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R := by
  have hset : {ω | ¬ ∃ o st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] mem pos) o st' c ∧
      c ≤ 15 + R * 10} = {ω | ∀ j < R, k ≤ readWord ω (pos + j * w) b} := by
    ext ω
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le]
    constructor
    · intro h j hj
      by_contra hlt
      push Not at hlt
      let S := {j' : ℕ | readWord ω (pos + j' * w) b < k}
      have hne : S.Nonempty := ⟨j, hlt⟩
      let r := Nat.find hne
      have hr_lt : readWord ω (pos + r * w) b < k := Nat.find_spec hne
      have hr_le : r ≤ j := Nat.find_min' hne hlt
      have hall : ∀ i < r, k ≤ readWord ω (pos + i * w) b := by
        intro i hi
        have := Nat.find_min hne hi
        simpa [S] using this
      obtain ⟨st', hrun, -, -⟩ := runs_randBelowMask_of_round hk1 hkb hb hw1 hr_lt hall rfl
      have hgt := h (.returned (readWord ω (pos + r * w) b)) st' (15 + (r + 1) * 10) hrun
      omega
    · intro hall o st' c hrun
      obtain ⟨r, v, hv, -, hlast, -, -, -, rfl⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
      have hr_ge : R ≤ r := by
        by_contra hlt; push Not at hlt
        have := hall r hlt; omega
      omega
  rw [hset]
  clear hset
  induction R generalizing pos with
  | zero => simp
  | succ R ih =>
    have hsplit : {ω : ℕ → Bool | ∀ j < R + 1, k ≤ readWord ω (pos + j * w) b} =
        {ω | k ≤ readWord ω pos b} ∩ {ω | ∀ j < R, k ≤ readWord ω (pos + w + j * w) b} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro h
        refine ⟨by simpa using h 0 (Nat.zero_lt_succ R), fun j hj => ?_⟩
        have := h (j + 1) (by omega)
        rwa [show pos + (j + 1) * w = pos + w + j * w by ring] at this
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
          have := hrest j (by omega)
          rwa [show pos + w + j * w = pos + (j + 1) * w by ring] at this
    have hA : DependsOn (· ∈ {ω : ℕ → Bool | k ≤ readWord ω pos b}) {i | i < pos + w} := by
      intro ω₁ ω₂ h
      have hw : readWord ω₁ pos b = readWord ω₂ pos b :=
        readWord_congr fun i hi₁ hi₂ => h i (show i < pos + w by omega)
      show (k ≤ readWord ω₁ pos b) = (k ≤ readWord ω₂ pos b)
      rw [hw]
    have hB : DependsOn (· ∈ {ω : ℕ → Bool | ∀ j < R, k ≤ readWord ω (pos + w + j * w) b}) {i | pos + w ≤ i} := by
      intro ω₁ ω₂ h
      have hword : ∀ j < R, readWord ω₁ (pos + w + j * w) b = readWord ω₂ (pos + w + j * w) b :=
        fun j _ => readWord_congr fun i hi₁ _ => h i (show pos + w ≤ i by omega)
      show (∀ j < R, k ≤ readWord ω₁ (pos + w + j * w) b) =
        (∀ j < R, k ≤ readWord ω₂ (pos + w + j * w) b)
      exact propext ⟨fun H j hj => hword j hj ▸ H j hj, fun H j hj => (hword j hj).symm ▸ H j hj⟩
    have hge_meas : coins {ω | k ≤ readWord ω pos b} =
        ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal) := by
      have hcompl : {ω : ℕ → Bool | k ≤ readWord ω pos b} = {ω | readWord ω pos b < k}ᶜ := by
        ext ω; simp [not_lt]
      have hm : MeasurableSet {ω : ℕ → Bool | readWord ω pos b < k} :=
        (measurable_readWord pos b) measurableSet_Iio
      rw [hcompl, prob_compl_eq_one_sub hm, coins_readWord_lt pos b k hkb, one_sub_div_two_pow hkb]
    rw [hsplit, coins_inter_eq_mul_lt_ge (pos + w) hA hB, hge_meas, ih (pos + w), pow_succ']

/-! ### `MeetsP` and `MeetsE` for `randBelowMask` -/

/-- For any `R : ℕ`, `randBelowMask` finishes within `15 + R * 10` steps with failure probability
at most `((2 ^ b - k) / 2 ^ b) ^ R`. -/
theorem randBelowMask_meetsP {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) (R : ℕ) :
    MeetsP w p f ((randBelowMaskSpec w).withCost fun _ _ => 15 + R * 10)
      (fun kb _ => (((2 ^ kb.2 - kb.1 : ℕ) : ENNReal) / (2 ^ kb.2 : ENNReal)) ^ R) := by
  refine ⟨randBelowMask, hp, fun ⟨k, b⟩ args => ?_⟩
  intro st h hf c hpre hd hin hok hw
  simp only [Spec.withCost, randBelowMaskSpec, Assn.mul_apply, Assn.pure_apply, Assn.credits_apply] at hpre
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨hregs, h1e, hc1⟩,
    h₃, h₄, c₃, c₄, -, rfl, rfl, ⟨⟨rfl, hk1, hkb, hb, hw1⟩, h3e, hc3⟩, ⟨h4e, hc4⟩⟩ := hpre
  subst h1e; subst h3e; subst h4e; subst hc1; subst hc3
  have hst : st = startState [k, 2 ^ b - 1] st.mem st.pos := by
    cases st; simp only [startState] at hregs ⊢; rw [hregs]; rfl
  calc coins {ω | ¬EndsOk w p ω randBelowMask
          (fun o _ => ((randBelowMaskSpec w).withCost fun _ _ => 15 + R * 10).post (k, b)
            [k, 2 ^ b - 1] o.value) st hf (0 + (0 + c₄))}
      ≤ coins {ω | ¬ ∃ o st' c', Runs w p ω randBelowMask
          (startState [k, 2 ^ b - 1] st.mem st.pos) o st' c' ∧ c' ≤ 15 + R * 10} := by
        refine measure_mono fun ω hnot ⟨o, st', c', hrun, hle⟩ => hnot ?_
        obtain ⟨r, v, hv, -, -, rfl, hmem', -, -⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
        refine ⟨.returned v, st', c', Heap.empty, 0, by rwa [hst], ?_, Heap.disjoint_empty_left hf,
          by simpa [Heap.empty_union, hmem'] using hin, Heap.addrOk_empty w, by omega⟩
        simp only [Spec.withCost, randBelowMaskSpec, Outcome.value, Assn.mul_apply, Assn.pure_apply,
          Assn.gc_apply]
        exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
          by simp, by simp, ⟨⟨trivial, hv⟩, rfl, rfl⟩, le_rfl⟩
    _ = (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R :=
        coins_randBelowMask_cost_gt hk1 hkb hb hw1 st.mem st.pos R

/-- Helper: `∑' r : ℕ, ((r + 1 : ℕ) : ENNReal) * q ^ r = (1 - q)⁻¹ ^ 2` for all `q : ENNReal`. -/
private theorem tsum_succ_mul_pow_eq (q : ENNReal) :
    (∑' r : ℕ, ((r + 1 : ℕ) : ENNReal) * q ^ r) = (1 - q)⁻¹ ^ 2 := by
  let e : (Σ r : ℕ, Fin (r + 1)) ≃ ℕ × ℕ :=
    { toFun := fun ⟨r, a⟩ => (a.1, r - a.1)
      invFun := fun p => ⟨p.1 + p.2, ⟨p.1, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
      left_inv := fun ⟨r, a⟩ => by
        have hr : a.1 + (r - a.1) = r := Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)
        exact Sigma.ext hr ((Fin.heq_ext_iff (congrArg (· + 1) hr)).mpr rfl)
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (Nat.add_sub_cancel_left a b) }
  have h1 : (1 - q)⁻¹ ^ 2 = ∑' p : ℕ × ℕ, q ^ (p.1 + p.2) := by
    rw [sq, ← ENNReal.tsum_geometric, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left, ← pow_add]
    exact (tsum_prod' (f := fun p : ℕ × ℕ => q ^ (p.1 + p.2))).symm
  rw [h1, ← e.tsum_eq]
  rw [tsum_sigma']
  refine tsum_congr fun r => ?_
  have hval : ∀ a : Fin (r + 1), q ^ ((e ⟨r, a⟩).1 + (e ⟨r, a⟩).2) = q ^ r := fun a => by
    dsimp [e]; rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp a.2)]
  simp_rw [hval, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Helper: `1 - (1 - k / 2 ^ b) = k / 2 ^ b` in `ENNReal` when `k ≤ 2 ^ b`. -/
private theorem one_sub_one_sub_div_two_pow {k b : ℕ} (hkb : k ≤ 2 ^ b) :
    (1 : ENNReal) - ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal) =
      (k : ENNReal) / (2 ^ b : ENNReal) := by
  rw [← one_sub_div_two_pow hkb]
  have hle1 : (k : ENNReal) / (2 ^ b : ENNReal) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (by positivity)) (Or.inl (by simp)), one_mul]
    exact_mod_cast hkb
  have h1 : (1 : ENNReal) - (k : ENNReal) / (2 ^ b : ENNReal) + (k : ENNReal) / (2 ^ b : ENNReal) = 1 :=
    tsub_add_cancel_of_le hle1
  exact ENNReal.sub_eq_of_eq_add_rev (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self) h1.symm

/-- Exact expected-cost bound for `randBelowMask`:
`E[cost] ≤ 15 + 10 * (2 ^ b / k)` (and `≤ 35` whenever `2 ^ b ≤ 2 * k`). -/
theorem randBelowMask_meetsE {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) :
    MeetsE w p f (randBelowMaskSpec w)
      (fun kb _ => 15 + 10 * ((2 ^ kb.2 : ENNReal) / (kb.1 : ENNReal))) := by
  refine ⟨randBelowMask, hp, fun ⟨k, b⟩ args => ?_⟩
  intro st h hf c hc hpre hd hin hok hw
  simp only [randBelowMaskSpec, Assn.mul_apply, Assn.pure_apply] at hpre
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨hregs, h1empty, hc1⟩, ⟨⟨rfl, hk1, hkb, hb, hw1⟩, h2empty, hc2⟩⟩ := hpre
  subst h1empty; subst h2empty; subst hc1; subst hc2
  have hst : st = startState [k, 2 ^ b - 1] st.mem st.pos := by
    cases st; simp only [startState] at hregs ⊢; rw [hregs]; rfl
  let U : ℕ → Set (ℕ → Bool) := fun r => ⋃ v ∈ Finset.range k, rbmRoundSet w k b st.pos r v
  have hmU : ∀ r, MeasurableSet (U r) := fun r =>
    MeasurableSet.biUnion (Set.to_countable _) fun v _ =>
      measurableSet_rbmRoundSet w k b st.pos r v hb
  have hdisjU : Pairwise (Function.onFun Disjoint U) := by
    intro r₁ r₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    simp only [U, Set.mem_iUnion, Finset.mem_range] at h₁ h₂
    obtain ⟨v₁, hv₁, hm₁⟩ := h₁
    obtain ⟨v₂, hv₂, hm₂⟩ := h₂
    exact (Set.disjoint_left.mp (rbmRoundSet_disjoint hv₁ hv₂ fun h => hne (congrArg Prod.fst h))) hm₁ hm₂
  have hunion_meas : coins (⋃ r, U r) = 1 := by
    have hsub : {ω | ∃ o st' c, Runs w p ω randBelowMask (startState [k, 2 ^ b - 1] st.mem st.pos) o st' c} ⊆
        ⋃ r, U r := by
      intro ω ⟨o, st', c', hrun⟩
      obtain ⟨r, v, hv, hall, hlast, -, -, -, -⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
      exact Set.mem_iUnion.mpr ⟨r, Set.mem_biUnion (Finset.mem_range.mpr hv) ⟨hall, hlast⟩⟩
    exact le_antisymm prob_le_one
      (le_trans (le_of_eq (coins_randBelowMask_halts hk1 hkb hb hw1 st.mem st.pos).symm) (measure_mono hsub))
  have hae : (⋃ r, U r : Set (ℕ → Bool)) =ᵐ[coins] Set.univ := by
    rw [ae_eq_univ, prob_compl_eq_one_sub (MeasurableSet.iUnion hmU), hunion_meas, tsub_self]
  have hcost_on : ∀ r ω, ω ∈ U r →
      costOf w p randBelowMask (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) st hf ω =
        ((15 + (r + 1) * 10 : ℕ) : ENNReal) := by
    intro r ω hω
    simp only [U, Set.mem_iUnion, Finset.mem_range] at hω
    obtain ⟨v, hv, hall, hlast⟩ := hω
    obtain ⟨st', hrun, hmem', -⟩ := runs_randBelowMask_of_round hk1 hkb hb hw1 hv hall hlast
    rw [hst]
    refine costOf_eq_nat_iff.mpr ⟨.returned v, st', Heap.empty, hrun, ?_,
      Heap.disjoint_empty_left hf, by simpa [Heap.empty_union, hmem'] using hin⟩
    simp only [randBelowMaskSpec, Outcome.value, Assn.mul_apply, Assn.pure_apply, Assn.gc_apply]
    exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
      by simp, by simp, ⟨⟨trivial, hv⟩, rfl, rfl⟩, le_rfl⟩
  have hEq : (∫⁻ ω, costOf w p randBelowMask
        (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) st hf ω ∂coins) =
      ∑' r : ℕ, ((15 + (r + 1) * 10 : ℕ) : ENNReal) * coins (U r) := by
    rw [← setLIntegral_univ, ← setLIntegral_congr hae, lintegral_iUnion hmU hdisjU]
    refine tsum_congr fun r => ?_
    rw [setLIntegral_congr_fun (hmU r) (fun ω hω => hcost_on r ω hω), setLIntegral_const]
  rw [hEq]
  let q : ENNReal := ((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)
  let pProb : ENNReal := (k : ENNReal) / (2 ^ b : ENNReal)
  have h1mq : (1 : ENNReal) - q = pProb := one_sub_one_sub_div_two_pow hkb
  have hcoinsU : ∀ r, coins (U r) = q ^ r * pProb := fun r => coins_rbmRoundUnion hkb hb st.pos r
  simp_rw [hcoinsU, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_mul, tsum_add]
  have hterm1 : (∑' r : ℕ, (15 : ENNReal) * (q ^ r * pProb)) = 15 := by
    have hmul : ∀ r : ℕ, (15 : ENNReal) * (q ^ r * pProb) = 15 * pProb * q ^ r := fun r => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, ENNReal.tsum_geometric, h1mq, mul_assoc]
    have hp_ne0 : pProb ≠ 0 := ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by simp⟩
    have hp_netop : pProb ≠ ⊤ := ENNReal.div_ne_top (by simp) (by positivity)
    rw [ENNReal.mul_inv_cancel hp_ne0 hp_netop, mul_one]
  have hterm2 : (∑' r : ℕ, ((r + 1 : ℕ) : ENNReal) * 10 * (q ^ r * pProb)) =
      10 * ((2 ^ b : ENNReal) / (k : ENNReal)) := by
    have hmul : ∀ r : ℕ, ((r + 1 : ℕ) : ENNReal) * 10 * (q ^ r * pProb) =
        10 * pProb * (((r + 1 : ℕ) : ENNReal) * q ^ r) := fun r => by ring
    simp_rw [hmul, ENNReal.tsum_mul_left, tsum_succ_mul_pow_eq, h1mq, sq]
    have hp_ne0 : pProb ≠ 0 := ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by simp⟩
    have hp_netop : pProb ≠ ⊤ := ENNReal.div_ne_top (by simp) (by positivity)
    rw [mul_assoc (10 : ENNReal), ← mul_assoc pProb, ENNReal.mul_inv_cancel hp_ne0 hp_netop, one_mul]
    rw [ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp))]
  rw [hterm1, hterm2]

/-- Expected cost of `randBelowMask` is at most `35` whenever `2 ^ b ≤ 2 * k` (in particular
for `b = Nat.clog 2 k`). -/
theorem randBelowMask_meetsE_le_35 {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) {k b : ℕ} (h2k : 2 ^ b ≤ 2 * k) :
    TriE w p (fun ρ => ⌜ρ = argRegs [k, 2 ^ b - 1]⌝ * (randBelowMaskSpec w).pre (k, b) [k, 2 ^ b - 1])
      randBelowMask (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) 35 := by
  obtain ⟨body, hbody, hspec⟩ := randBelowMask_meetsE hp
  rw [hp, Option.some.injEq] at hbody; subst hbody
  refine (hspec (k, b) [k, 2 ^ b - 1]).mono_bound ?_
  by_cases hk0 : k = 0
  · subst hk0
    have := Nat.two_pow_pos b; omega
  · have hdiv : (2 ^ b : ENNReal) / (k : ENNReal) ≤ 2 := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr hk0)) (Or.inl (by simp))]
      exact_mod_cast h2k
    calc (15 : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal))
        ≤ 15 + 10 * 2 := by gcongr
      _ = 35 := by norm_num

/-! ### Exponential tail for `randBelowMask` and private-region oracle specs -/

/-- `nextPow2Mask` uses no memory operations. -/
theorem nextPow2Mask_noMem : NoMemStmt nextPow2Mask := by
  simp [nextPow2Mask, NoMemStmt, NoMemExpr]

/-- Helper: if a procedure body has no direct calls, only `f` itself is reachable from `f`. -/
private theorem reaches_eq_self_of_noCalls {p : Program} {f : ℕ} {body : Stmt}
    (hp : p.procs[f]? = some body) (hnc : ∀ g, ¬ body.DirectCalls g) :
    ∀ g, p.Reaches f g → g = f := by
  intro g hr
  induction hr with
  | refl => rfl
  | step _ hproc hdir ih =>
    subst ih
    rw [hp, Option.some.injEq] at hproc; subst hproc
    exact absurd hdir (hnc _)

/-- Every procedure reachable from a `nextPow2Mask` slot is memory-free. -/
theorem nextPow2Mask_noMemReachable {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) : NoMemReachable p f := by
  intro g hr body hbody
  have hgf : g = f := reaches_eq_self_of_noCalls hp
    (fun k hk => by simp [nextPow2Mask, Stmt.DirectCalls] at hk) g hr
  subst hgf; rw [hp, Option.some.injEq] at hbody; subst hbody; exact nextPow2Mask_noMem

/-- `randBelowMask` uses no memory operations. -/
theorem randBelowMask_noMem : NoMemStmt randBelowMask := by
  simp [randBelowMask, NoMemStmt, NoMemExpr]

/-- Every procedure reachable from a `randBelowMask` slot is memory-free. -/
theorem randBelowMask_noMemReachable {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) : NoMemReachable p f := by
  intro g hr body hbody
  have hgf : g = f := reaches_eq_self_of_noCalls hp
    (fun k hk => by simp [randBelowMask, Stmt.DirectCalls] at hk) g hr
  subst hgf; rw [hp, Option.some.injEq] at hbody; subst hbody; exact randBelowMask_noMem

/-- **Exponential tail bound (`MeetsTail`) for `randBelowMask`**:
`Pr[cost ≥ (1 + δ) * (25 * 2^b / k)] ≤ exp(-δ * 1)` for every `δ > 0`.
(In particular, when `2^b ≤ 2 * k`, `25 * 2^b / k ≤ 50`.) -/
theorem randBelowMask_meetsTail {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) :
    MeetsTail w p f (randBelowMaskSpec w)
      (fun kb _ => 25 * ((2 ^ kb.2 : ℝ) / (kb.1 : ℝ))) (fun _ _ => 1) := by
  refine ⟨randBelowMask, hp, fun ⟨k, b⟩ args => ?_⟩
  intro st h hf c hc hpre hd hin hok hw δ hδ
  simp only [randBelowMaskSpec, Assn.mul_apply, Assn.pure_apply] at hpre
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨hregs, h1empty, hc1⟩,
    ⟨⟨rfl, hk1, hkb, hb, hw1⟩, h2empty, hc2⟩⟩ := hpre
  subst h1empty; subst h2empty; subst hc1; subst hc2
  have hst : st = startState [k, 2 ^ b - 1] st.mem st.pos := by
    cases st; simp only [startState] at hregs ⊢; rw [hregs]; rfl
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2bR : (0 : ℝ) < (2 ^ b : ℝ) := by positivity
  have hr1 : (1 : ℝ) ≤ (2 ^ b : ℝ) / (k : ℝ) := by
    rw [one_le_div hkR]; exact_mod_cast hkb
  set r : ℝ := (2 ^ b : ℝ) / (k : ℝ)
  set R : ℕ := Nat.ceil (δ * r)
  have hR_ge : δ * r ≤ (R : ℝ) := Nat.le_ceil (δ * r)
  have hR_lt : (R : ℝ) < δ * r + 1 := Nat.ceil_lt_add_one (by positivity)
  have hcost_lt : (15 + R * 10 : ℝ) < (1 + δ) * (25 * r) := by nlinarith
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (25 * r)) ≤
      costOf w p randBelowMask
        (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) st hf ω} ⊆
      {ω | ¬ ∃ o st' c', Runs w p ω randBelowMask
        (startState [k, 2 ^ b - 1] st.mem st.pos) o st' c' ∧ c' ≤ 15 + R * 10} := by
    intro ω hω ⟨o, st', c', hrun, hle⟩
    obtain ⟨r', v, hv, -, -, rfl, hmem', -, -⟩ := runs_randBelowMask_mp hk1 hkb hb hw1 hrun
    have hend : EndsAt w p ω randBelowMask
        (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) st hf c' := by
      refine ⟨.returned v, st', Heap.empty, by rwa [hst], ?_, Heap.disjoint_empty_left hf,
        by simpa [Heap.empty_union, hmem'] using hin, Heap.addrOk_empty w⟩
      simp only [randBelowMaskSpec, Outcome.value, Assn.mul_apply, Assn.pure_apply, Assn.gc_apply]
      exact ⟨Heap.empty, Heap.empty, 0, 0, Heap.disjoint_empty_left Heap.empty,
        by simp, by simp, ⟨⟨trivial, hv⟩, rfl, rfl⟩, le_rfl⟩
    rw [Set.mem_ofPred_eq, costOf_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast] at hω
    have hge : (1 + δ) * (25 * r) ≤ (c' : ℝ) :=
      (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg c')).mp hω
    have hleR : (c' : ℝ) ≤ (15 + R * 10 : ℝ) := by exact_mod_cast hle
    linarith
  have hpow_le : (((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R ≤ Real.exp (-δ * 1) := by
    have hbase_nn : 0 ≤ ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) := by positivity
    have hbase_eq : ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) = 1 - (k : ℝ) / (2 ^ b : ℝ) := by
      rw [Nat.cast_sub hkb, Nat.cast_pow, Nat.cast_ofNat, sub_div, div_self h2bR.ne']
    have hbase_exp : ((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ) ≤ Real.exp (-((k : ℝ) / (2 ^ b : ℝ))) := by
      rw [hbase_eq]
      have := Real.add_one_le_exp (-((k : ℝ) / (2 ^ b : ℝ)))
      linarith
    calc (((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R
        ≤ (Real.exp (-((k : ℝ) / (2 ^ b : ℝ)))) ^ R := pow_le_pow_left₀ hbase_nn hbase_exp R
      _ = Real.exp ((R : ℝ) * -((k : ℝ) / (2 ^ b : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-δ * 1) := by
          apply Real.exp_le_exp.mpr
          have hprod : (δ * r) * ((k : ℝ) / (2 ^ b : ℝ)) = δ := by
            dsimp only [r]; field_simp [hkR.ne', h2bR.ne']
          have hmul : (δ * r) * ((k : ℝ) / (2 ^ b : ℝ)) ≤ (R : ℝ) * ((k : ℝ) / (2 ^ b : ℝ)) :=
            mul_le_mul_of_nonneg_right hR_ge (by positivity)
          linarith
  calc coins {ω | ENNReal.ofReal ((1 + δ) * (25 * r)) ≤
          costOf w p randBelowMask
            (fun o _ => (randBelowMaskSpec w).post (k, b) [k, 2 ^ b - 1] o.value) st hf ω}
      ≤ coins {ω | ¬ ∃ o st' c', Runs w p ω randBelowMask
          (startState [k, 2 ^ b - 1] st.mem st.pos) o st' c' ∧ c' ≤ 15 + R * 10} := measure_mono hsub
    _ = (((2 ^ b - k : ℕ) : ENNReal) / (2 ^ b : ENNReal)) ^ R :=
        coins_randBelowMask_cost_gt hk1 hkb hb hw1 st.mem st.pos R
    _ = ENNReal.ofReal ((((2 ^ b - k : ℕ) : ℝ) / (2 ^ b : ℝ)) ^ R) := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos h2bR,
          ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num)]
        simp
    _ ≤ ENNReal.ofReal (Real.exp (-δ * 1)) := ENNReal.ofReal_le_ofReal hpow_le

/-- Private-region oracle spec for `nextPow2Mask`: holds under `Oracle.priv isPriv` for every
`isPriv : ℕ → Bool` (hence lifts to any oracle `O` avoiding `f` via `OMeets.of_priv`). -/
theorem nextPow2Mask_omeets_priv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) (isPriv : ℕ → Bool) :
    OMeets (Oracle.priv isPriv) w p f
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec Unit) :=
  Meets.toOracle_priv_of_noMem (nextPow2Mask_meets hp) (nextPow2Mask_noMemReachable hp) isPriv

/-- Private-region big-O oracle spec for `nextPow2Mask`. -/
theorem nextPow2Mask_omeetsO_priv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) (isPriv : ℕ → Bool) :
    OMeetsO (Oracle.priv isPriv) w p f ((nextPow2MaskSpec w).toOSpec Unit)
      fun k _ => Nat.clog 2 k + 1 := by
  obtain ⟨K, hK⟩ := nextPow2Mask_meetsO (w := w) hp
  refine ⟨K, ?_⟩
  have h1 := Meets.toOracle_priv_of_noMem hK (nextPow2Mask_noMemReachable hp) isPriv
  simpa [Spec.withCost, OSpec.withCost, Spec.toOSpec] using h1

/-- `MeetsPriv` form (matching `Vizing/Prob/OracleGlue.lean`) for `nextPow2Mask`. -/
theorem nextPow2Mask_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) :
    MeetsPriv w p f ((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16) :=
  fun isPriv => nextPow2Mask_omeets_priv hp isPriv

/-- `MeetsPrivO` form (matching `Vizing/Prob/OracleGlue.lean`) for `nextPow2Mask`. -/
theorem nextPow2Mask_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some nextPow2Mask) :
    MeetsPrivO w p f (nextPow2MaskSpec w) (fun k _ => Nat.clog 2 k + 1) := by
  obtain ⟨K, hK⟩ := nextPow2Mask_meetsO (w := w) hp
  exact ⟨K, fun isPriv =>
    Meets.toOracle_priv_of_noMem hK (nextPow2Mask_noMemReachable hp) isPriv⟩

/-- Private-region `OMeetsP` spec for `randBelowMask` under `Oracle.priv isPriv`. -/
theorem randBelowMask_omeetsP_priv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) (R : ℕ) (isPriv : ℕ → Bool) :
    OMeetsP (Oracle.priv isPriv) w p f
      (((randBelowMaskSpec w).withCost fun _ _ => 15 + R * 10).toOSpec Unit)
      (fun kb _ _ => (((2 ^ kb.2 - kb.1 : ℕ) : ENNReal) / (2 ^ kb.2 : ENNReal)) ^ R) :=
  MeetsP.toOracle_priv_of_noMem (randBelowMask_meetsP hp R) (randBelowMask_noMemReachable hp) isPriv

/-- Private-region `OMeetsE` spec for `randBelowMask` under `Oracle.priv isPriv`. -/
theorem randBelowMask_omeetsE_priv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) (isPriv : ℕ → Bool) :
    OMeetsE (Oracle.priv isPriv) w p f ((randBelowMaskSpec w).toOSpec Unit)
      (fun kb _ _ => 15 + 10 * ((2 ^ kb.2 : ENNReal) / (kb.1 : ENNReal))) :=
  (randBelowMask_meetsE hp).toOracle_priv_of_noMem (randBelowMask_noMemReachable hp) isPriv

/-- Private-region `OMeetsTail` spec for `randBelowMask` under `Oracle.priv isPriv`. -/
theorem randBelowMask_omeetsTail_priv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some randBelowMask) (isPriv : ℕ → Bool) :
    OMeetsTail (Oracle.priv isPriv) w p f ((randBelowMaskSpec w).toOSpec Unit)
      (fun kb _ _ => 25 * ((2 ^ kb.2 : ℝ) / (kb.1 : ℝ))) (fun _ _ _ => 1) :=
  (randBelowMask_meetsTail hp).toOracle_priv_of_noMem (randBelowMask_noMemReachable hp) isPriv

/-- Oracle-run operational lemma for `randBelowMask`: because `randBelowMask` is memory-free and
makes no calls, it executes identically under any oracle `O` while leaving `ds` unchanged. -/
theorem runsO_randBelowMask_of_round' {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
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
    (runsO_iff_runs_of_noMem randBelowMask_noMem
      (fun g hg => by simp [randBelowMask, Stmt.DirectCalls] at hg)
      (fun g hg => by simp [randBelowMask, Stmt.DirectCalls] at hg)).mpr ⟨rfl, hrun⟩
  exact ⟨st', hrunO, hmem, hpos⟩

/-! ### Single masked word draw probability -/

/-- A single masked word draw `readWord ω q w &&& (2 ^ b - 1)` (`b ≤ w`) depends only on bits
`[q, q + b)` (hence on bits `≥ q`), and lands in `Good ⊆ Finset.range (2 ^ b)` with exact
`coins`-measure `Good.card / 2 ^ b`. -/
theorem coins_readWord_and_mask_mem {w b : ℕ} (hb : b ≤ w) (q : ℕ)
    {Good : Finset ℕ} (hGood : Good ⊆ Finset.range (2 ^ b)) :
    coins {ω | (readWord ω q w &&& (2 ^ b - 1)) ∈ Good} =
      (Good.card : ENNReal) / (2 ^ b : ENNReal) := by
  have hpart : {ω | (readWord ω q w &&& (2 ^ b - 1)) ∈ Good} =
      ⋃ v ∈ Good, {ω | readWord ω q b = v} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, readWord_and_mask ω q hb]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨v, hv, heq⟩ => heq ▸ hv⟩
  have hdisj : (Good : Set ℕ).PairwiseDisjoint (fun v => {ω | readWord ω q b = v}) := by
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro ω h₁ h₂
    exact hne (h₁.symm.trans h₂)
  have hmeas : ∀ v ∈ Good, MeasurableSet {ω | readWord ω q b = v} := fun v _ =>
    measurableSet_of_dependsOn_finite (Set.finite_Ico q (q + b)) fun ω₁ ω₂ heq => by
      have hr : readWord ω₁ q b = readWord ω₂ q b :=
        readWord_congr fun i hi₁ hi₂ => heq i ⟨hi₁, hi₂⟩
      show (readWord ω₁ q b = v) = (readWord ω₂ q b = v)
      rw [hr]
  rw [hpart, measure_biUnion_finset hdisj hmeas]
  have hterm : ∀ v ∈ Good, coins {ω | readWord ω q b = v} = (2 ^ b : ENNReal)⁻¹ := fun v hv =>
    coins_readWord_eq q b v (Finset.mem_range.mp (hGood hv))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- `DependsOn` for a single masked word draw event. -/
theorem dependsOn_readWord_and_mask_mem {w b : ℕ} (hb : b ≤ w) (q : ℕ) (Good : Finset ℕ) :
    DependsOn (· ∈ {ω | (readWord ω q w &&& (2 ^ b - 1)) ∈ Good}) {i | q ≤ i} := by
  intro ω₁ ω₂ heq
  have hr : readWord ω₁ q b = readWord ω₂ q b :=
    readWord_congr fun i hi₁ _ => heq i hi₁
  show ((readWord ω₁ q w &&& (2 ^ b - 1)) ∈ Good) = ((readWord ω₂ q w &&& (2 ^ b - 1)) ∈ Good)
  rw [readWord_and_mask ω₁ q hb, readWord_and_mask ω₂ q hb, hr]

end Vizing
