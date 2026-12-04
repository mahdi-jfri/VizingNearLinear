module

public import Vizing.Prob.UniformRules
public import Vizing.Prob.LoopGeom
public import Vizing.Prob.LoopBinomRbm
public import Vizing.Prob.TailSeq
public import Vizing.Prob.HashCond
public import Vizing.Prob.Final
public import Vizing.Prob.BinomLoops

/-!
# Worked examples for the probability framework

Demonstrates the general probability framework on concrete WordRAM programs:

1. **Example 1 (geometric-progress while loop)**:
   `geomLoopStmt rbm` repeatedly calls `u := randBelowMask(k, mask)` and decrements `s` whenever
   `u < t` (success probability `t / k`). Proved with `TriE.call_randBelowMask`,
   `TriE.call_randBelowMask_prob`, `TriE.loop_geom` (`geomLoop_triE`) and with binomial
   domination + binomial lower tail via `TriTail.loop_binom_randBelowMask` (`geomLoop_triTail`).
2. **Example 2 (sequential sum of dependent exponential-tail stages)**:
   Two sequential geometric-progress loops composed via `TriTail.seq_prop_10_3` (prefix filtration
   + `Vizing.proposition_10_3_of_condTail`, `twoPhase_tail_bound`).
3. **Example 3 (hashmap conditioning via `HashCond.combine`)**:
   A complete two-procedure WordRAM program `hashExampleProg` where procedure `0` draws a random
   query `q` on `ωA` and calls a randomized hash-backed dictionary procedure `1` (using `ωH` and
   private memory cell `100`), proved end-to-end with `HashCond.combine` (`hashExample_runsTo`).
4. **Example 4 (Algorithm 6 `Color-U-Fans` nested-loop shape via `TriBinom`)**:
   An outer `for round in 0 .. R` loop (`colorUFansToyStmt`) guarding and calling a separate
   `Prime-U-Fans`-shaped procedure (`primeToyProc`, inner `while` loop calling `randBelowMask`)
   followed by a separate deterministic `Activate-U-Fans`-shaped teardown procedure (`actToyProc`,
   `O(c_act)` deterministic work per round), composed via `TriBinom.forRange`, `TriBinom.cond`,
   `TriBinom.seq`, `TriBinom.call`, `TriBinom.loop_randBelowMask`, `TriBinom.of_tri`, and
   extracted via `TriBinom.to_triTail` (`colorUFansToy_triTail`) and
   `TriBinom.to_triTail_lemma_10_1` (`colorUFansToy_lemma_10_1`).
5. **Example 5 (End-to-end oracle + `randBelowMask` + `HashCond.combine`)**:
   A complete three-procedure WordRAM program `dictRandProg dictProc` whose main procedure `0`
   loads `s` from `input = [s]`, loops calling `randBelowMask(2, 1)` (procedure `1`) and an
   abstract dictionary procedure `2` (intercepted by `(Oracle.ofModel isHash isPriv M).withLog`),
   writes `0` to cell `0`, and returns `1`. Proved under the dictionary oracle using
   `OTriTail.loop_binom_randBelowMask`, `OTriTail.frame`, `OTriTail.seq_det_right`,
   `OTriTail.seq_det_left`, and `OMeetsTail.of_body` (`dictRandProg_omeetsTail`), then combined
   via `HashCond.combine_omeetsTail_entryFor` with a dictionary `ExecDictSeq` hypothesis to yield
   a single-tape `RunsTo` probability bound on the real machine (`dictRandProg_runsTo`).
-/

@[expose] public section

namespace Vizing.Examples

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Example 1: Geometric-progress while loop calling `randBelowMask` (Arguments 1, 2, 3) -/

/-- One iteration of the geometric-progress loop: draw `u := rbm(k, mask)` and decrement `s`
(register `0`) if `u < t` (register `3`). -/
def geomStep (rbm : ℕ) : Stmt :=
  .seq (.call 4 rbm [.reg 1, .reg 2])
    (.cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)

/-- While-loop repeating `geomStep rbm` until `s = 0`. -/
def geomLoopStmt (rbm : ℕ) : Stmt :=
  .loop (.reg 0) (geomStep rbm)

/-- Loop invariant for `geomLoopStmt`: register `0` holds remaining successes `m`, register `1`
holds `k`, register `2` holds `2 ^ b - 1`, register `3` holds threshold `t`. -/
def geomInv (k b t : ℕ) (m : ℕ) (ρ : Regs) : Assn :=
  ⌜ρ 0 = m ∧ ρ 1 = k ∧ ρ 2 = 2 ^ b - 1 ∧ ρ 3 = t⌝

private theorem geomCont_tri_hit {w : ℕ} {p : Program} {k b t m u : ℕ} {ρ : Regs}
    (hw1 : 1 < 2 ^ w) (hm : m ≠ 0) (hu : u < t)
    (hρ0 : ρ 0 = m) (hρ1 : ρ 1 = k) (hρ2 : ρ 2 = 2 ^ b - 1) (hρ3 : ρ 3 = t) :
    Tri w p (fun ρ' => $ (9 : ℤ) * (⌜ρ' = Function.update ρ 4 u⌝ * 1))
      (.cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
      (outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * geomInv k b t j ρ') fun _ _ => ⊥) := by
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, H2⟩ := hpre
  obtain ⟨hregs, h2e, hc2⟩ := Assn.pure_mul_apply.mp H2
  subst h1e; subst h2e
  have hm_lt : m < 2 ^ w := by have := hw.1 0; rwa [hregs, Function.update_of_ne (by decide), hρ0] at this
  have hcond : (Expr.bin .lt (.reg 4) (.reg 3)).eval w st = some 1 := by
    simp [Expr.eval, hregs, hρ3, BinOp.eval, hu, hw1]
  have hsub : (Expr.bin .sub (.reg 0) (.const 1)).eval w st = some (m - 1) := by
    simp [Expr.eval, hregs, hρ0, BinOp.eval, hw1, show m - 1 < 2 ^ w by omega]
  let st' : State := { st with regs := Function.update st.regs 0 (m - 1) }
  have hassign : Runs w p ω (.assign 0 (.bin .sub (.reg 0) (.const 1))) st .normal st' 4 :=
    runs_assign_iff.mpr ⟨m - 1, hsub, rfl, rfl, by simp [Expr.size]⟩
  have hrun : Runs w p ω
      (.cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
      st .normal st' 8 :=
    runs_cond_iff.mpr ⟨1, 4, hcond, by simpa using hassign, by simp [Expr.size]⟩
  refine ⟨.normal, st', 8, Heap.empty, 0, hrun, ?_, Heap.disjoint_empty_left hf,
    by simpa [Heap.empty_union] using hin, Heap.addrOk_empty w, by omega⟩
  refine Assn.le_mul_gc _ Heap.empty 0 ?_
  simp only [outcomePost, Assn.iSup_apply]
  refine ⟨m - 1, Assn.pure_mul_apply.mpr ⟨by omega, ?_⟩⟩
  simp only [geomInv, Assn.pure_apply, st']
  exact ⟨⟨by simp, by simp [hregs, hρ1], by simp [hregs, hρ2], by simp [hregs, hρ3]⟩, trivial, trivial⟩

private theorem geomCont_tri_miss {w : ℕ} {p : Program} {k b t m u : ℕ} {ρ : Regs}
    (_hw1 : 1 < 2 ^ w) (hu : t ≤ u)
    (hρ0 : ρ 0 = m) (hρ1 : ρ 1 = k) (hρ2 : ρ 2 = 2 ^ b - 1) (hρ3 : ρ 3 = t) :
    Tri w p (fun ρ' => $ (9 : ℤ) * (⌜ρ' = Function.update ρ 4 u⌝ * 1))
      (.cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
      (outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * geomInv k b t j ρ') fun _ _ => ⊥) := by
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, H2⟩ := hpre
  obtain ⟨hregs, h2e, hc2⟩ := Assn.pure_mul_apply.mp H2
  subst h1e; subst h2e
  have hcond : (Expr.bin .lt (.reg 4) (.reg 3)).eval w st = some 0 := by
    simp [Expr.eval, hregs, hρ3, BinOp.eval, not_lt.mpr hu, Nat.two_pow_pos w]
  have hnop : Runs w p ω .nop st .normal st 1 := runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩
  have hrun : Runs w p ω
      (.cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
      st .normal st 5 :=
    runs_cond_iff.mpr ⟨0, 1, hcond, by simpa using hnop, by simp [Expr.size]⟩
  refine ⟨.normal, st, 5, Heap.empty, 0, hrun, ?_, Heap.disjoint_empty_left hf,
    by simpa [Heap.empty_union] using hin, Heap.addrOk_empty w, by omega⟩
  refine Assn.le_mul_gc _ Heap.empty 0 ?_
  simp only [outcomePost, Assn.iSup_apply]
  refine ⟨m, Assn.pure_mul_apply.mpr ⟨le_rfl, ?_⟩⟩
  simp only [geomInv, Assn.pure_apply]
  exact ⟨⟨by simp [hregs, hρ0], by simp [hregs, hρ1], by simp [hregs, hρ2], by simp [hregs, hρ3]⟩, trivial, trivial⟩

private theorem geomCont_post_zeroCredit (k b t : ℕ) (P : ℕ → Prop) (o : Outcome) (ρ : Regs) :
    Assn.ZeroCredit (outcomePost (fun ρ' => ⨆ j, ⌜P j⌝ * geomInv k b t j ρ') (fun _ _ => ⊥) o ρ) := by
  cases o with
  | normal =>
    exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_pure _)
  | returned _ => intro _ _ h; cases h

/-- **Example 1a (Expected cost via `TriE.loop_geom`)**:
`geomLoopStmt rbm` reaches `s = 0` in expected time at most `2 + s * 50 / (t / k)`
whenever `1 ≤ t ≤ k ≤ 2 ^ b ≤ 2 * k` and `b ≤ w`. -/
theorem geomLoop_triE {w : ℕ} {p : Program} {rbm k b t : ℕ}
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b ≤ 2 * k) (hb : b ≤ w)
    (hw1 : 1 < 2 ^ w) (s : ℕ) :
    TriE w p (geomInv k b t s) (geomLoopStmt rbm)
      (outcomePost (geomInv k b t 0) fun _ _ => ⊥)
      (2 + (s : ENNReal) * (48 + 2) / ((t : ENNReal) / (k : ENNReal))) := by
  have hk1 : 1 ≤ k := le_trans ht1 htk
  have hp0 : (t : ENNReal) / (k : ENNReal) ≠ 0 :=
    ENNReal.div_ne_zero.mpr ⟨Nat.cast_ne_zero.mpr (by omega), by simp⟩
  have hp1 : (t : ENNReal) / (k : ENNReal) ≤ 1 := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (by simp)), one_mul]
    exact_mod_cast htk
  have hloop := TriE.loop_geom (w := w) (p := p) (e := .reg 0) (body := geomStep rbm)
    (geomInv k b t) (Q := outcomePost (geomInv k b t 0) fun _ _ => ⊥)
    (E_step := 48) (pProb := (t : ENNReal) / (k : ENNReal)) hp0 hp1 (fun m ρ => ?_) s
  · simpa [geomLoopStmt, Expr.size] using hloop
  · refine ⟨m, fun st h c hρ hH _ => ?_, ?_, ?_⟩
    · obtain ⟨h₁, -, c₁, -, -, -, -, ⟨⟨h0, -, -, -⟩, -, -⟩, -⟩ := hH
      simp [Expr.eval, hρ, h0]
    · intro hm0; subst hm0
      exact ⟨rfl, Assn.le_mul_gc _⟩
    · intro hm0
      refine ⟨hm0, ?_, ?_⟩
      · refine (TriE.pure_pre (φ := ρ 0 = m ∧ ρ 1 = k ∧ ρ 2 = 2 ^ b - 1 ∧ ρ 3 = t)
          (P := fun ρ' => ⌜ρ' = ρ⌝ * 1) fun ⟨hρ0, hρ1, hρ2, hρ3⟩ => ?_).mono_pre
          (fun ρ' h c H => ?_)
        · have hargs : EvalsArgs w ρ 1 [.reg 1, .reg 2] [k, 2 ^ b - 1] :=
            fun st _ _ hρ' _ _ => by simp [evalArgs, Expr.eval, hρ', hρ1, hρ2]
          have hstep := TriE.call_randBelowMask (f := rbm) (r := 4)
            (ek := .reg 1) (emask := .reg 2)
            (t := .cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
            (H := 1)
            (Q := outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * geomInv k b t j ρ') fun _ _ => ⊥)
            (E := fun _ => (9 : ENNReal)) hrbm hk1 hkb hb hw1 hargs (fun u _ => ?_)
          · refine (hstep.mono_post fun o ρ' => by cases o <;> exact Assn.le_mul_gc _).mono_bound ?_
            have hdiv : (2 ^ b : ENNReal) / (k : ENNReal) ≤ 2 := by
              rw [ENNReal.div_le_iff_le_mul (Or.inl (Nat.cast_ne_zero.mpr (by omega))) (Or.inl (by simp))]
              exact_mod_cast h2k
            simp only [argsSize, Expr.size, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            rw [← mul_assoc (k : ENNReal)⁻¹, ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (by simp), one_mul]
            calc ((1 + (1 + 0) + 17 : ℕ) : ENNReal) + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) + 9
                = 19 + 10 * ((2 ^ b : ENNReal) / (k : ENNReal)) + 9 := by norm_num
              _ ≤ 19 + 10 * 2 + 9 := by gcongr
              _ = 48 := by norm_num
          · by_cases hu : u < t
            · refine (TriE.of_tri (geomCont_tri_hit hw1 hm0 hu hρ0 hρ1 hρ2 hρ3)
                (geomCont_post_zeroCredit k b t (· < m))).mono_post fun o ρ' => ?_
              cases o with
              | normal =>
                refine le_trans (iSup_mono fun j => ?_) (Assn.le_mul_gc _)
                intro h c H
                obtain ⟨hlt, hinv⟩ := Assn.pure_mul_apply.mp H
                exact Assn.pure_mul_apply.mpr ⟨le_of_lt hlt, hinv⟩
              | returned _ => intro _ _ h; cases h
            · exact TriE.of_tri (geomCont_tri_miss hw1 (not_lt.mp hu) hρ0 hρ1 hρ2 hρ3)
                (geomCont_post_zeroCredit k b t (· ≤ m))
        · obtain ⟨rfl, hinv⟩ := Assn.pure_mul_apply.mp H
          obtain ⟨hregs, h1e, hc1⟩ := hinv
          exact Assn.pure_mul_apply.mpr ⟨hregs, Assn.pure_mul_apply.mpr ⟨rfl, h1e, hc1⟩⟩
      · intro st h hf c hc hpre hd hin hok hw
        obtain ⟨rfl, hinv⟩ := Assn.pure_mul_apply.mp hpre
        obtain ⟨⟨hρ0, hρ1, hρ2, hρ3⟩, h1e, hc1⟩ := hinv
        have hargs : EvalsArgs w st.regs 1 [.reg 1, .reg 2] [k, 2 ^ b - 1] :=
          fun st' _ _ hρ' _ _ => by simp [evalArgs, Expr.eval, hρ', hρ1, hρ2]
        have hGood : Finset.range t ⊆ Finset.range k := Finset.range_mono htk
        have hprob := TriE.call_randBelowMask_prob (f := rbm) (r := 4)
          (ek := .reg 1) (emask := .reg 2) (H := 1)
          (Q_good := outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * geomInv k b t j ρ') fun _ _ => ⊥)
          (Good := Finset.range t) (E_good := fun _ => 9)
          hrbm hk1 hkb hb hw1 hargs hGood
          (fun u hu => TriE.of_tri (geomCont_tri_hit hw1 hm0 (Finset.mem_range.mp hu) hρ0 hρ1 hρ2 hρ3)
            (geomCont_post_zeroCredit k b t (· < m)))
          (fun _ _ => by simp) hc
          (Assn.pure_mul_apply.mpr ⟨rfl, h1e, hc1⟩) hd hin hok hw
        rw [Finset.card_range] at hprob
        exact hprob

/-- **Example 1b (Exponential tail bound via `TriTail.loop_binom_randBelowMask` — Lemma 10.1 shape)**:
`geomLoopStmt rbm` has exponential upper tail
`Pr[cost ≥ (1 + δ) * (2 + (4 * s / (t / k)) * 40)] ≤ exp(-δ * s)` for every `δ > 0`,
proved by folding `randBelowMask` rejection sampling into binomial domination (`Binomial.lean`). -/
theorem geomLoop_triTail {w : ℕ} {p : Program} {rbm k b t : ℕ}
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b ≤ 2 * k) (hb : b ≤ w)
    (hw1 : 1 < 2 ^ w) (s : ℕ) :
    TriTail w p (geomInv k b t s) (geomLoopStmt rbm)
      (outcomePost (geomInv k b t 0) fun _ _ => ⊥)
      (2 + (4 * (s : ℝ) / ((t : ℝ) / (k : ℝ))) * 40) (s : ℝ) := by
  have hk1 : 1 ≤ k := le_trans ht1 htk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hp0 : (0 : ℝ) < (t : ℝ) / (k : ℝ) := div_pos ht_pos hk_pos
  have hp1 : (t : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast htk)
  let pProb : unitInterval := ⟨(t : ℝ) / (k : ℝ), hp0.le, hp1⟩
  have hloop := TriTail.loop_binom_randBelowMask (w := w) (p := p)
    (e := .reg 0) (r := 4) (rbm := rbm) (ek := .reg 1) (emask := .reg 2)
    (t := .cond (.bin .lt (.reg 4) (.reg 3)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
    (geomInv k b t) (Q := outcomePost (geomInv k b t 0) fun _ _ => ⊥)
    (C := 9) (pProb := pProb) hp0 hrbm (fun m ρ => ?_) s
  · have hbound : (((Expr.reg 0).size + 1 : ℕ) : ℝ) +
        (4 * (s : ℝ) / (pProb : ℝ)) * (((Expr.reg 0).size + argsSize [.reg 1, .reg 2] + 28 + 9 : ℕ) : ℝ) =
        2 + (4 * (s : ℝ) / ((t : ℝ) / (k : ℝ))) * 40 := by
      simp [pProb, Expr.size, argsSize]
    rw [hbound] at hloop
    exact hloop
  · refine ⟨m, fun st h c hρ hH _ => ?_, ?_, ?_⟩
    · obtain ⟨h₁, -, c₁, -, -, -, -, ⟨⟨h0, -, -, -⟩, -, -⟩, -⟩ := hH
      simp [Expr.eval, hρ, h0]
    · intro hm0; subst hm0
      exact Assn.le_mul_gc _
    · intro hm0
      refine ⟨hm0, k, b, Finset.range t, hk1, hkb, h2k, hb, hw1, ?_, Finset.range_mono htk, ?_, ?_, ?_⟩
      · intro st h c hρ hH _
        obtain ⟨h₁, -, c₁, -, -, -, -, ⟨⟨-, h1, h2, -⟩, -, -⟩, -⟩ := hH
        simp [evalArgs, Expr.eval, hρ, h1, h2]
      · rw [Finset.card_range]
        dsimp only [pProb]
        rw [div_mul_cancel₀ _ hk_pos.ne']
      · intro u _ st h hf c hc hpre hd hin hok hw ω
        obtain ⟨hregs, ⟨hρ0, hρ1, hρ2, hρ3⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp hpre
        have hpre' : (fun ρ' => $ (9 : ℤ) * (⌜ρ' = Function.update ρ 4 u⌝ * 1)) st.regs h (c + 9) :=
          ⟨Heap.empty, h, 9, c, Heap.disjoint_empty_left h, (Heap.empty_union h).symm,
            by omega, ⟨rfl, rfl⟩, Assn.pure_mul_apply.mpr ⟨hregs, h1e, hc1⟩⟩
        by_cases hu : u < t
        · obtain ⟨o', st', kt, h', c', hr, hq, hd', hin', hok', hle⟩ :=
            geomCont_tri_hit hw1 hm0 hu hρ0 hρ1 hρ2 hρ3 st ω h hf (c + 9) hpre' hd hin hok hw
          have hzc := geomCont_post_zeroCredit k b t (· < m) o' st'.regs
          have hc' : 0 ≤ c' := by
            obtain ⟨_, _, c₁, c₂, -, -, rfl, hq₁, hc₂⟩ := hq
            rw [hzc _ _ hq₁, zero_add]; exact hc₂
          refine ⟨kt, by omega, o', st', h', hr, ?_, hd', hin', hok'⟩
          have hsub : outcomePost (fun ρ' => ⨆ j, ⌜j < m⌝ * geomInv k b t j ρ') (fun _ _ => ⊥) o' st'.regs * Assn.gc ≤
              outcomePost (fun ρ' => ⨆ j, ⌜j ≤ m⌝ * geomInv k b t j ρ') (fun _ _ => ⊥) o' st'.regs * Assn.gc := by
            refine Assn.mul_le_mul_of_le ?_ le_rfl
            cases o' with
            | returned _ => exact le_rfl
            | normal =>
              refine iSup_mono fun j => fun h'' c'' H => ?_
              obtain ⟨hlt, hinv⟩ := Assn.pure_mul_apply.mp H
              exact Assn.pure_mul_apply.mpr ⟨le_of_lt hlt, hinv⟩
          exact hsub _ _ (Assn.mul_gc_zero_of_noCredit hzc.noCredit hq)
        · obtain ⟨o', st', kt, h', c', hr, hq, hd', hin', hok', hle⟩ :=
            geomCont_tri_miss hw1 (not_lt.mp hu) hρ0 hρ1 hρ2 hρ3 st ω h hf (c + 9) hpre' hd hin hok hw
          have hzc := geomCont_post_zeroCredit k b t (· ≤ m) o' st'.regs
          have hc' : 0 ≤ c' := by
            obtain ⟨_, _, c₁, c₂, -, -, rfl, hq₁, hc₂⟩ := hq
            rw [hzc _ _ hq₁, zero_add]; exact hc₂
          exact ⟨kt, by omega, o', st', h', hr, Assn.mul_gc_zero_of_noCredit hzc.noCredit hq, hd', hin', hok'⟩
      · intro u hu st h hf c hc hpre hd hin hok hw ω
        obtain ⟨hregs, ⟨hρ0, hρ1, hρ2, hρ3⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp hpre
        have hpre' : (fun ρ' => $ (9 : ℤ) * (⌜ρ' = Function.update ρ 4 u⌝ * 1)) st.regs h (c + 9) :=
          ⟨Heap.empty, h, 9, c, Heap.disjoint_empty_left h, (Heap.empty_union h).symm,
            by omega, ⟨rfl, rfl⟩, Assn.pure_mul_apply.mpr ⟨hregs, h1e, hc1⟩⟩
        obtain ⟨o', st', kt, h', c', hr, hq, hd', hin', hok', hle⟩ :=
          geomCont_tri_hit hw1 hm0 (Finset.mem_range.mp hu) hρ0 hρ1 hρ2 hρ3 st ω h hf (c + 9) hpre' hd hin hok hw
        have hzc := geomCont_post_zeroCredit k b t (· < m) o' st'.regs
        have hc' : 0 ≤ c' := by
          obtain ⟨_, _, c₁, c₂, -, -, rfl, hq₁, hc₂⟩ := hq
          rw [hzc _ _ hq₁, zero_add]; exact hc₂
        exact ⟨kt, by omega, o', st', h', hr, Assn.mul_gc_zero_of_noCredit hzc.noCredit hq, hd', hin', hok'⟩

/-! ### Example 2: Sequential sum of dependent exponential-tail stages -/

/-- Two-phase statement: run `geomLoopStmt rbm` for `s₁` successes, reset register `0` to `s₂`,
and run `geomLoopStmt rbm` again for `s₂` successes. -/
def twoPhaseStmt (rbm s₂ : ℕ) : Stmt :=
  .seq (geomLoopStmt rbm) (.seq (.assign 0 (.const s₂)) (geomLoopStmt rbm))

/-- **Example 2 (sequential Proposition 10.3 via `TriTail.seq_prop_10_3`)**:
composes two sequential `geomLoopStmt` phases into a single exponential tail bound on their
sum by constructing the prefix stopping-time filtration and applying
`Vizing.proposition_10_3_of_condTail`. -/
theorem twoPhase_tail_bound {w : ℕ} {p : Program} {rbm k b t s₁ s₂ : ℕ}
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b ≤ 2 * k) (hb : b ≤ w)
    (hw1 : 1 < 2 ^ w) (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂) (hs₂_lt : s₂ < 2 ^ w)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0) (hP : geomInv k b t s₁ st.regs h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st)
    (t_ex : ℝ) :
    let α₁ : ℝ := 2 + (4 * (s₁ : ℝ) / ((t : ℝ) / (k : ℝ))) * 40
    let α₂ : ℝ := 3 + (2 + (4 * (s₂ : ℝ) / ((t : ℝ) / (k : ℝ))) * 40)
    coins {ω | ENNReal.ofReal (α₁ + α₂ + 1 + t_ex) ≤
        costOf w p (twoPhaseStmt rbm s₂) (outcomePost (geomInv k b t 0) fun _ _ => ⊥) st hf ω} ≤
      ENNReal.ofReal (Real.exp
        (-min ((s₁ : ℝ) / (2 * α₁)) ((s₂ : ℝ) / (2 * α₂)) *
          (t_ex - 2 * (α₁ / (s₁ : ℝ) + α₂ / (s₂ : ℝ))))) := by
  intro α₁ α₂
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hp_pos : (0 : ℝ) < (t : ℝ) / (k : ℝ) := div_pos ht_pos hk_pos
  have hβ₁ : (0 : ℝ) < (s₁ : ℝ) := by exact_mod_cast (by omega : 0 < s₁)
  have hβ₂ : (0 : ℝ) < (s₂ : ℝ) := by exact_mod_cast (by omega : 0 < s₂)
  have hα₁ : 0 < α₁ := by dsimp only [α₁]; positivity
  have hα₂ : 0 < α₂ := by dsimp only [α₂]; positivity
  have hphase1 : TriTail w p (geomInv k b t s₁) (geomLoopStmt rbm)
      (outcomePost (geomInv k b t 0) fun _ _ => ⊥) α₁ (s₁ : ℝ) :=
    geomLoop_triTail hrbm ht1 htk hkb h2k hb hw1 s₁
  have hphase2_raw : TriTail w p (geomInv k b t s₂) (geomLoopStmt rbm)
      (outcomePost (geomInv k b t 0) fun _ _ => ⊥)
      (2 + (4 * (s₂ : ℝ) / ((t : ℝ) / (k : ℝ))) * 40) (s₂ : ℝ) :=
    geomLoop_triTail hrbm ht1 htk hkb h2k hb hw1 s₂
  -- Phase 2 prefixed by deterministic `s := s₂` (costs 2 + 1 = 3 steps).
  have hassign_tri : Tri w p (fun ρ => $ (2 : ℤ) * geomInv k b t 0 ρ) (.assign 0 (.const s₂))
      (outcomePost (geomInv k b t s₂) fun _ _ => ⊥) := by
    intro st₂ ω h₂ hf₂ c₂ hpre hd₂ hin₂ hok₂ hw₂
    obtain ⟨h₁, h₂', c₁, c₂', -, rfl, rfl, ⟨h1e, hc1⟩, ⟨⟨-, hρ1, hρ2, hρ3⟩, h2e, hc2⟩⟩ := hpre
    subst h1e; subst h2e
    let st₂' : State := { st₂ with regs := Function.update st₂.regs 0 s₂ }
    have hrun : Runs w p ω (.assign 0 (.const s₂)) st₂ .normal st₂' 2 :=
      runs_assign_iff.mpr ⟨s₂, by simp [Expr.eval, hs₂_lt], rfl, rfl, by simp [Expr.size]⟩
    refine ⟨.normal, st₂', 2, Heap.empty, 0, hrun, Assn.le_mul_gc _ Heap.empty 0 ?_,
      Heap.disjoint_empty_left hf₂, by simpa [Heap.empty_union] using hin₂,
      Heap.addrOk_empty w, by omega⟩
    exact ⟨⟨by simp [st₂'], by simp [st₂', hρ1], by simp [st₂', hρ2], by simp [st₂', hρ3]⟩, rfl, rfl⟩
  have hphase2 : TriTail w p (geomInv k b t 0) (.seq (.assign 0 (.const s₂)) (geomLoopStmt rbm))
      (outcomePost (geomInv k b t 0) fun _ _ => ⊥) α₂ (s₂ : ℝ) := by
    have h := TriTail.seq_det_left (C := 2) (by positivity) hassign_tri
      (fun o ρ => by cases o <;> [exact Assn.zeroCredit_pure _; exact fun _ _ h => False.elim h])
      hphase2_raw (fun _ _ _ _ h => False.elim h)
    refine h.mono_bound ?_ le_rfl
    dsimp only [α₂]; norm_num; linarith
  exact TriTail.seq_prop_10_3 hα₁ hβ₁ hα₂ hβ₂ hphase1 hphase2
    (fun _ _ _ _ h => False.elim h) hc hP hd hin hok hw t_ex

/-! ### Example 3: Randomized hash-backed dictionary via `HashCond.combine` -/

/-- Procedure 0 (`main`): draws a random query `q := rand() &&& 7` on `ωA`, calls dictionary
procedure `1` (`hashLookup(q)`), writes the answer to `mem[0]`, and returns `1`. -/
def hashMainProc : Stmt :=
  .seq (.rand 1)
    (.seq (.assign 1 (.bin .and (.reg 1) (.const 7)))
      (.seq (.call 2 1 [.reg 1])
        (.seq (.store (.const 0) (.reg 2))
          (.ret (.const 1)))))

/-- Procedure 1 (`hashLookup(key)`): draws a random hash bit `h := rand() &&& 1` on `ωH`,
records it in private cell `mem[100]`, and returns `key + 1` fast if `h = 0` (no collision,
probability `1 / 2`) or after an extra fallback step if `h = 1` (collision, still exact!). -/
def hashLookupProc : Stmt :=
  .seq (.rand 1)
    (.seq (.assign 1 (.bin .and (.reg 1) (.const 1)))
      (.seq (.store (.const 100) (.reg 1))
        (.seq (.cond (.reg 1)
            (.seq (.assign 2 (.const 0)) (.assign 2 (.bin .add (.reg 2) (.const 1))))
            .nop)
          (.ret (.bin .add (.reg 0) (.const 1))))))

/-- Complete 2-procedure WordRAM program for Example 3. -/
def hashExampleProg : Program := ⟨[hashMainProc, hashLookupProc]⟩

/-- Abstract deterministic dictionary specification for Example 3: procedure `1` on `[key]`
always returns `key + 1` (regardless of the hash bit drawn by `hashLookupProc`). -/
def hashExampleModel : DictModel Unit :=
  fun _ f vs =>
    match f, vs with
    | 1, [key] => some (key + 1, ())
    | _, _ => none

/-- **Example 3 (end-to-end hashmap conditioning via `HashCond.combine`)**:
on any word size `w ≥ 7` (so `100 < 2 ^ w`), `hashExampleProg` on input `[0]` halts with output
`[q + 1]` for some `q < 8` within `50` total steps with probability at least `1 / 2`.
Demonstrates both the oracle-model separation (`RunsOracle`) and non-vacuity of `ExecDictSeq`. -/
theorem hashExample_runsTo {w : ℕ} (hw : 7 ≤ w) :
    (1 / 2 : ENNReal) ≤
      coins {ω | ∃ out cost, RunsTo w hashExampleProg [0] ω out cost ∧
        (∃ q < 8, out = [q + 1]) ∧ cost ≤ 50} := by
  have hw128 : 128 ≤ 2 ^ w := le_trans (by norm_num : 128 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by norm_num) hw)
  let isHash : ℕ → Bool := fun f => f == 1
  let isPriv : ℕ → Bool := fun a => a == 100
  let ValidOps : List (ℕ × List ℕ) → Prop := fun ops => ∃ q < 8, ops = [(1, [q])]
  -- Step 1: Oracle-model analysis on `ωA` (succeeds deterministically with `δ_alg = 0`, `T_A = 25`).
  have hA : coins {ωA | ¬ ∃ out costA ops,
      RunsOracle w hashExampleProg isHash isPriv hashExampleModel () [0] ωA out costA ops ∧
        (∃ q < 8, out = [q + 1]) ∧ costA ≤ 25 ∧ ValidOps ops} ≤ 0 := by
    have hempty : {ωA | ¬ ∃ out costA ops,
        RunsOracle w hashExampleProg isHash isPriv hashExampleModel () [0] ωA out costA ops ∧
          (∃ q < 8, out = [q + 1]) ∧ costA ≤ 25 ∧ ValidOps ops} = ∅ := by
      ext ωA
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
      let q : ℕ := readWord ωA 0 w &&& 7
      have hq_lt : q < 8 := by
        dsimp only [q]
        have : readWord ωA 0 w &&& (2 ^ 3 - 1) = readWord ωA 0 w % 2 ^ 3 := nat_and_two_pow_sub_one _ 3
        change readWord ωA 0 w &&& (2 ^ 3 - 1) < 8
        rw [this]
        exact Nat.mod_lt _ (by norm_num)
      refine ⟨[q + 1], 18, [(1, [q])], ⟨10, ?_⟩, ⟨q, hq_lt, rfl⟩, by omega, ⟨q, hq_lt, rfl⟩⟩
      simp only [runOracle, execOracle, evalArgsOut, evalOut, hashExampleProg, hashMainProc,
        isHash, isPriv, hashExampleModel, BinOp.eval, Expr.size, argsSize,
        List.length_singleton, show 1 < 2 ^ w by omega, show 7 < 2 ^ w by omega,
        show 0 < 2 ^ w by omega, show readWord ωA 0 w &&& 7 < 2 ^ w by omega,
        show (0 == 1) = false from rfl, show (1 == 1) = true from rfl,
        show (0 == 100) = false from rfl, ↓reduceIte, Bool.false_eq_true,
        Function.update_self, List.getElem?_cons_zero, List.range_one, List.map_cons, List.map_nil,
        List.all_cons, List.all_nil, Bool.not_false, Bool.and_self, List.nil_append, List.append_nil]
      rfl
    rw [hempty, measure_empty]
  -- Step 2: Fixed-sequence dictionary analysis on `ωH` (succeeds with `cH ≤ 25` except prob `≤ 1/2`).
  have hDict : ∀ ops, ValidOps ops →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w hashExampleProg isPriv hashExampleModel ωH () ops (initMem [0]) 0 memH' posH' cH ∧
          cH ≤ 25} ≤ (2 : ENNReal)⁻¹ := by
    rintro ops ⟨q, hq_lt, rfl⟩
    have hsub : {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w hashExampleProg isPriv hashExampleModel ωH () [(1, [q])]
            (initMem [0]) 0 memH' posH' cH ∧ cH ≤ 25} ⊆
        {ωH | ωH 0 = true} := by
      intro ωH hnot
      by_contra hfalse
      have hbit0 : ωH 0 = false := Bool.eq_false_iff.mpr hfalse
      apply hnot
      have hrw_and : readWord ωH 0 w &&& 1 = 0 := by
        have h1 : readWord ωH 0 w &&& (2 ^ 1 - 1) = readWord ωH 0 1 :=
          readWord_and_mask ωH 0 (by omega : 1 ≤ w)
        change readWord ωH 0 w &&& (2 ^ 1 - 1) = 0
        rw [h1, readWord_succ, readWord_zero, hbit0]
        rfl
      have hrun_any : ∀ mem : ℕ → ℕ,
          Runs w hashExampleProg ωH hashLookupProc (startState [q] mem 0) (.returned (q + 1))
            { mem := Function.update mem 100 0,
              regs := Function.update (Function.update (argRegs [q]) 1 (readWord ωH 0 w)) 1 0,
              pos := w } 19 := fun mem => by
        refine ⟨10, ?_⟩
        simp only [exec, Expr.eval, BinOp.eval, Expr.size, hashLookupProc, startState,
          hrw_and, show 0 < 2 ^ w by omega, show 1 < 2 ^ w by omega, show 100 < 2 ^ w by omega,
          show q + 1 < 2 ^ w by omega, ↓reduceIte, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
          List.getD_cons_zero, Nat.zero_add]
        rfl
      refine ⟨Function.update (initMem [0]) 100 0, w, 19, ?_, by omega⟩
      refine ExecDictSeq.cons (u := q + 1) (ds' := ())
        (body := hashLookupProc) (o := .returned (q + 1))
        (st₁ := { mem := Function.update (initMem [0]) 100 0,
                  regs := Function.update (Function.update (argRegs [q]) 1 (readWord ωH 0 w)) 1 0,
                  pos := w })
        rfl (by simp [hashExampleProg]) (hrun_any (initMem [0])) rfl ?_ ?_
        (ExecDictSeq.nil () _ _)
      · intro a ha
        have hne : a ≠ 100 := by intro heq; subst heq; simp [isPriv] at ha
        simp [hne]
      · intro mem' hagree
        refine ⟨_, hrun_any mem', ?_, ?_, rfl⟩
        · intro a ha
          have ha100 : a = 100 := by simpa [isPriv] using ha
          subst ha100; simp
        · intro a ha
          have hne : a ≠ 100 := by intro heq; subst heq; simp [isPriv] at ha
          simp [hne]
    exact le_trans (measure_mono hsub) (le_of_eq (coins_bit 0 true))
  -- Step 3: Combine via `HashCond.combine`.
  have hcomb := HashCond.combine (T_A := 25) (T_H := 25) (δ_alg := 0) (δ_dict := (2 : ENNReal)⁻¹)
    hA hDict
  have hhalf : (1 / 2 : ENNReal) = 1 - (0 + (2 : ENNReal)⁻¹) := by
    rw [zero_add, one_div]
    have hsum : (2 : ENNReal)⁻¹ + (2 : ENNReal)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
    exact (ENNReal.sub_eq_of_eq_add_rev (by simp) hsum.symm).symm
  rw [hhalf]
  exact hcomb

/-! ### Example 4: Algorithm 6 (`Color-U-Fans`) nested-loop shape via `TriBinom` -/

/-- Guard `(0 < r0) &&& (0 < r1)` for `primeToyProc`'s inner `while` loop (stops when either the
global remaining success counter `r0` or the per-round quota `r1` hits `0`). -/
def primeCondExpr : Expr :=
  .bin .and (.bin .lt (.const 0) (.reg 0)) (.bin .lt (.const 0) (.reg 1))

/-- Continuation after `u := randBelowMask(k, mask)` in `primeToyProc`: if `u < t`, decrement
both the global counter `r0` and per-round quota `r1`. -/
def primeContStmt : Stmt :=
  .cond (.bin .lt (.reg 5) (.reg 4))
    (.seq (.assign 0 (.bin .sub (.reg 0) (.const 1)))
          (.assign 1 (.bin .sub (.reg 1) (.const 1))))
    .nop

/-- `Prime-U-Fans`-shaped procedure: inner `while (0 < m_glob &&& 0 < loc_cap)` loop calling
`randBelowMask`, returning the updated global counter `m_glob`. -/
def primeToyProc (rbm : ℕ) : Stmt :=
  .seq (.loop primeCondExpr (.seq (.call 5 rbm [.reg 2, .reg 3]) primeContStmt)) (.ret (.reg 0))

/-- `Activate-U-Fans`-shaped deterministic procedure: performs `c_act` loop iterations (`O(c_act)`
steps, modeling `O(m / Δ)` deterministic teardown per round) and returns `0`. -/
def actToyProc : Stmt :=
  .seq (.loop (.reg 0) (.assign 0 (.bin .sub (.reg 0) (.const 1)))) (.ret (.const 0))

/-- `Color-U-Fans`-shaped outer statement: `for round in 0 .. R` with guard `if 0 < m_glob`,
calling `primeToyProc` (inner `while` + `randBelowMask`) followed by `actToyProc` (deterministic
per-round teardown). -/
def colorUFansToyStmt (primeProc actProc : ℕ) : Stmt :=
  forRange 0 (.const 0) (.reg 1)
    (.cond (.bin .lt (.const 0) (.reg 2))
      (.seq (.call 2 primeProc [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6])
            (.call 8 actProc [.reg 7]))
      .nop)

private def primeToyInv (k b t : ℕ) (m : ℕ) (ρ : Regs) : Assn :=
  ⌜ρ 0 = m ∧ ρ 2 = k ∧ ρ 3 = 2 ^ b - 1 ∧ ρ 4 = t⌝

private theorem primeCont_run {w : ℕ} {p : Program} {k b t m u : ℕ} {ρ : Regs}
    (hw1 : 1 < 2 ^ w)
    (hρ0 : ρ 0 = m) (hρ2 : ρ 2 = k) (hρ3 : ρ 3 = 2 ^ b - 1) (hρ4 : ρ 4 = t)
    {st : State} {hf : Heap} (hregs : st.regs = Function.update ρ 5 u)
    (hin : hf.In st.mem) (hw : WordsOk w st) (ω : ℕ → Bool) :
    ∃ st₁ kt, Runs w p ω primeContStmt st .normal st₁ kt ∧ kt ≤ 13 ∧
      ((u < t → primeToyInv k b t (m - 1) st₁.regs Heap.empty 0) ∧
       (t ≤ u → primeToyInv k b t m st₁.regs Heap.empty 0)) ∧
      hf.In st₁.mem := by
  by_cases hu : u < t
  · have hm_lt : m < 2 ^ w := by have := hw.1 0; rwa [hregs, Function.update_of_ne (by decide), hρ0] at this
    have hloc_lt : ρ 1 < 2 ^ w := by have := hw.1 1; rwa [hregs, Function.update_of_ne (by decide)] at this
    have hcond : (Expr.bin .lt (.reg 5) (.reg 4)).eval w st = some 1 := by
      simp [Expr.eval, hregs, hρ4, BinOp.eval, hu, hw1]
    have hsub0 : (Expr.bin .sub (.reg 0) (.const 1)).eval w st = some (m - 1) := by
      simp [Expr.eval, hregs, hρ0, BinOp.eval, hw1, show m - 1 < 2 ^ w by omega]
    let st₁ : State := { st with regs := Function.update st.regs 0 (m - 1) }
    have hrun0 : Runs w p ω (.assign 0 (.bin .sub (.reg 0) (.const 1))) st .normal st₁ 4 :=
      runs_assign_iff.mpr ⟨m - 1, hsub0, rfl, rfl, by simp [Expr.size]⟩
    have hsub1 : (Expr.bin .sub (.reg 1) (.const 1)).eval w st₁ = some (ρ 1 - 1) := by
      simp [st₁, Expr.eval, hregs, BinOp.eval, hw1, show ρ 1 - 1 < 2 ^ w by omega]
    let st₂ : State := { st₁ with regs := Function.update st₁.regs 1 (ρ 1 - 1) }
    have hrun1 : Runs w p ω (.assign 1 (.bin .sub (.reg 1) (.const 1))) st₁ .normal st₂ 4 :=
      runs_assign_iff.mpr ⟨ρ 1 - 1, hsub1, rfl, rfl, by simp [Expr.size]⟩
    have hseq : Runs w p ω (.seq (.assign 0 (.bin .sub (.reg 0) (.const 1)))
        (.assign 1 (.bin .sub (.reg 1) (.const 1)))) st .normal st₂ 9 :=
      runs_seq_iff.mpr (Or.inr ⟨st₁, 4, 4, hrun0, hrun1, rfl⟩)
    have hrun : Runs w p ω primeContStmt st .normal st₂ 13 :=
      runs_cond_iff.mpr ⟨1, 9, hcond, by simpa using hseq, by simp [Expr.size]⟩
    refine ⟨st₂, 13, hrun, le_rfl, ⟨fun _ => ?_, fun hle => absurd hu (not_lt.mpr hle)⟩, hin⟩
    exact ⟨⟨by simp [st₂, st₁], by simp [st₂, st₁, hregs, hρ2],
      by simp [st₂, st₁, hregs, hρ3], by simp [st₂, st₁, hregs, hρ4]⟩, rfl, rfl⟩
  · have hcond : (Expr.bin .lt (.reg 5) (.reg 4)).eval w st = some 0 := by
      simp [Expr.eval, hregs, hρ4, BinOp.eval, hu, Nat.two_pow_pos w]
    have hrun : Runs w p ω primeContStmt st .normal st 5 :=
      runs_cond_iff.mpr ⟨0, 1, hcond, by simpa using runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩, by simp [Expr.size]⟩
    refine ⟨st, 5, hrun, by omega, ⟨fun hlt => absurd hlt hu, fun _ => ?_⟩, hin⟩
    exact ⟨⟨by simp [hregs, hρ0], by simp [hregs, hρ2],
      by simp [hregs, hρ3], by simp [hregs, hρ4]⟩, rfl, rfl⟩

/-- `MeetsBinom` specification for `primeToyProc`: per-attempt cost `50`, effective success
probability `(t / k) / c_mask`, deterministic overhead `11`, returning the updated global counter
`m'`. -/
theorem primeToy_meetsBinom {w : ℕ} {p : Program} {primeProc rbm k b t c_mask : ℕ}
    (hprime : p.procs[primeProc]? = some (primeToyProc rbm))
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hc_mask : 1 ≤ c_mask) (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b)
    (hck : 2 ^ b ≤ c_mask * k) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) :
    let pEff : unitInterval :=
      ⟨(t : ℝ) / (k : ℝ) / (c_mask : ℝ),
        by positivity,
        by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hcm1 : (1 : ℝ) ≤ (c_mask : ℝ) := by exact_mod_cast hc_mask
          have htk1 : (t : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast htk)
          exact (div_le_one (by linarith)).mpr (le_trans htk1 hcm1)⟩
    MeetsBinom (ι := Unit) w p primeProc 50 pEff
      (fun _ args => ⌜∃ m loc, args = [m, loc, k, 2 ^ b - 1, t]⌝)
      (fun _ _ m' _ v => ⌜v = m'⌝)
      (fun _ args => args.getD 0 0)
      (fun _ _ => 11) := by
  intro pEff
  have hk1 : 1 ≤ k := le_trans ht1 htk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let pProb : unitInterval :=
    ⟨(t : ℝ) / (k : ℝ), by positivity, (div_le_one hk_pos).mpr (by exact_mod_cast htk)⟩
  refine ⟨primeToyProc rbm, hprime, fun _ args => ?_⟩
  -- Extract `[m, loc, k, 2 ^ b - 1, t]` from `pre`.
  refine (TriBinom.pure_pre (φ := ∃ m loc, args = [m, loc, k, 2 ^ b - 1, t])
    (P := fun ρ => ⌜ρ = argRegs args⌝ * 1) fun ⟨m, loc, hargs⟩ => ?_).mono_pre
    (fun ρ' h c H => by
      obtain ⟨hρ, hEx⟩ := Assn.pure_mul_apply.mp H
      exact Assn.pure_mul_apply.mpr ⟨hEx.1, Assn.pure_mul_apply.mpr ⟨hρ, hEx.2.1, hEx.2.2⟩⟩)
  subst hargs
  simp only [List.getD_cons_zero]
  -- Inner `while` loop proved via `TriBinom.loop_randBelowMask`.
  have hloop := TriBinom.loop_randBelowMask (w := w) (p := p) (e := primeCondExpr)
    (r := 5) (rbm := rbm) (ek := .reg 2) (emask := .reg 3) (t := primeContStmt)
    (c_mask := c_mask) (C_t := 13) hc_mask (primeToyInv k b t)
    (Q := fun m' o ρ' => outcomePost (primeToyInv k b t m') (fun _ _ => ⊥) o ρ')
    (pProb := pProb) hrbm (fun m₁ ρ₁ => ?_) m 10 (by simp [primeCondExpr, Expr.size])
  · -- Sequence the inner loop (`d₀ = 10`, leaving `d' = 2`) with `.ret (.reg 0)` (`K = 2`).
    have hcost_eq : primeCondExpr.size + argsSize [.reg 2, .reg 3] + 28 + 13 = 50 := by
      simp [primeCondExpr, Expr.size, argsSize]
    rw [hcost_eq] at hloop
    have hret_step : ∀ m₁ d₁, TriBinom w p 50 pEff m₁ d₁
        (fun ρ' => ⌜d₁ = 10 - (primeCondExpr.size + 1)⌝ * primeToyInv k b t m₁ ρ')
        (.ret (.reg 0)) (fun m' _ o _ => ⌜o.value = m'⌝) := fun m₁ d₁ => by
      refine TriBinom.pure_pre fun hd1 => ?_
      have hd1_eq : d₁ = 2 := by simp [primeCondExpr, Expr.size] at hd1; exact hd1
      subst hd1_eq
      have htri : Tri w p (fun ρ' => $ (2 : ℤ) * primeToyInv k b t m₁ ρ') (.ret (.reg 0))
          (fun o _ => ⌜o.value = m₁⌝) := by
        intro st ω h hf c hpre hd hin hok hw
        obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, ⟨⟨h0, -, -, -⟩, h2e, hc2⟩⟩ := hpre
        subst h1e; subst h2e
        have hrun : Runs w p ω (.ret (.reg 0)) st (.returned m₁) st 2 :=
          runs_ret_iff.mpr ⟨m₁, by simp [Expr.eval, h0], rfl, rfl, by simp [Expr.size]⟩
        refine ⟨.returned m₁, st, 2, Heap.empty, 0, hrun, Assn.le_mul_gc _ Heap.empty 0 ⟨rfl, rfl, rfl⟩,
          Heap.disjoint_empty_left hf, by simpa [Heap.empty_union] using hin, Heap.addrOk_empty w, by omega⟩
      refine (TriBinom.of_tri (C := 50) (pEff := pEff) (m₀ := m₁) (d₀ := 2) (K := 2) le_rfl htri
        (fun _ _ => Assn.zeroCredit_pure _)).mono_post fun m' d' o ρ' h c H => by
          obtain ⟨⟨rfl, rfl⟩, hret⟩ := Assn.pure_mul_apply.mp H
          exact Assn.le_mul_gc _ h c hret
    have hseq := TriBinom.seq hloop hret_step (fun _ _ _ _ _ _ H => by
      obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H; cases hbot)
    refine hseq.mono_pre fun ρ' h c H => ?_
    obtain ⟨hρ, h1e, hc1⟩ := Assn.pure_mul_apply.mp H
    subst h1e
    exact ⟨⟨by simp [hρ, argRegs], by simp [hρ, argRegs],
      by simp [hρ, argRegs], by simp [hρ, argRegs]⟩, rfl, hc1⟩
  · -- Verify inner `while` loop hypotheses at `(m₁, ρ₁)`.
    refine ⟨if 0 < m₁ ∧ 0 < ρ₁ 1 then 1 else 0, ?_, ?_, ?_⟩
    · intro st h c hρ hH _
      obtain ⟨_, _, _, _, -, -, -, ⟨⟨h0, -, -, -⟩, -, -⟩, _⟩ := hH
      by_cases hm : 0 < m₁ <;> by_cases h1 : 0 < ρ₁ 1 <;>
        simp [primeCondExpr, Expr.eval, BinOp.eval, hρ, h0, hm, h1, hw1, Nat.two_pow_pos w]
    · intro _; exact Assn.le_mul_gc _
    · intro hv
      have hpos01 : 0 < m₁ ∧ 0 < ρ₁ 1 := by by_contra hnot; simp [hnot] at hv
      refine ⟨by omega, k, b, Finset.range t, hk1, hkb, hck, hb, hw1, ?_, Finset.range_mono htk, ?_, ?_, ?_⟩
      · intro st h c hρ hH _
        obtain ⟨_, _, _, _, -, -, -, ⟨⟨-, h2, h3, -⟩, -, -⟩, _⟩ := hH
        simp [evalArgs, Expr.eval, hρ, h2, h3]
      · rw [Finset.card_range]; dsimp only [pProb]; rw [div_mul_cancel₀ _ hk_pos.ne']
      · intro u _ st h hf c hc hpre hd hin hok hw ω
        obtain ⟨hregs, ⟨hρ0, hρ2, hρ3, hρ4⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp hpre
        subst h1e; rw [Heap.empty_union] at hin
        obtain ⟨st₁, kt, hr₁, hkt, ⟨hhit, hmiss⟩, hin₁⟩ :=
          primeCont_run hw1 hρ0 hρ2 hρ3 hρ4 hregs hin hw ω
        refine ⟨kt, hkt, .normal, st₁, Heap.empty, hr₁, ?_, Heap.disjoint_empty_left hf,
          by simpa [Heap.empty_union] using hin₁, Heap.addrOk_empty w⟩
        refine Assn.le_mul_gc _ Heap.empty 0 ?_
        simp only [outcomePost, Assn.iSup_apply]
        by_cases hu : u < t
        · exact ⟨m₁ - 1, Assn.pure_mul_apply.mpr ⟨Nat.sub_le m₁ 1, hhit hu⟩⟩
        · exact ⟨m₁, Assn.pure_mul_apply.mpr ⟨le_rfl, hmiss (not_lt.mp hu)⟩⟩
      · intro u hu st h hf c hc hpre hd hin hok hw ω
        obtain ⟨hregs, ⟨hρ0, hρ2, hρ3, hρ4⟩, h1e, hc1⟩ := Assn.pure_mul_apply.mp hpre
        subst h1e; rw [Heap.empty_union] at hin
        obtain ⟨st₁, kt, hr₁, hkt, ⟨hhit, _⟩, hin₁⟩ :=
          primeCont_run hw1 hρ0 hρ2 hρ3 hρ4 hregs hin hw ω
        refine ⟨kt, hkt, .normal, st₁, Heap.empty, hr₁, ?_, Heap.disjoint_empty_left hf,
          by simpa [Heap.empty_union] using hin₁, Heap.addrOk_empty w⟩
        refine Assn.le_mul_gc _ Heap.empty 0 ?_
        simp only [outcomePost, Assn.iSup_apply]
        exact ⟨m₁ - 1, Assn.pure_mul_apply.mpr ⟨by omega, hhit (Finset.mem_range.mp hu)⟩⟩

private theorem actLoop_runs {w : ℕ} {p : Program} (hw1 : 1 < 2 ^ w) :
    ∀ (n : ℕ) (ω : ℕ → Bool) (st : State), st.regs 0 = n → WordsOk w st →
      ∃ st', Runs w p ω (.loop (.reg 0) (.assign 0 (.bin .sub (.reg 0) (.const 1)))) st .normal st' (6 * n + 2) ∧
        st'.mem = st.mem := by
  intro n
  induction n with
  | zero =>
    intro ω st h0 _
    refine ⟨st, runs_loop_iff.mpr (Or.inl ⟨by simp [Expr.eval, h0], rfl, rfl, by simp [Expr.size]⟩), rfl⟩
  | succ n ih =>
    intro ω st h0 hw
    have hn_lt : n + 1 < 2 ^ w := by have := hw.1 0; rwa [h0] at this
    have hsub : (Expr.bin .sub (.reg 0) (.const 1)).eval w st = some n := by
      simp [Expr.eval, h0, BinOp.eval, hw1, show n < 2 ^ w by omega]
    let st₁ : State := { st with regs := Function.update st.regs 0 n }
    have hassign : Runs w p ω (.assign 0 (.bin .sub (.reg 0) (.const 1))) st .normal st₁ 4 :=
      runs_assign_iff.mpr ⟨n, hsub, rfl, rfl, by simp [Expr.size]⟩
    have hw₁ : WordsOk w st₁ := (hassign.wordsOk hw).1
    obtain ⟨st', hr', hmem'⟩ := ih ω st₁ (by simp [st₁]) hw₁
    refine ⟨st', runs_loop_iff.mpr (Or.inr (Or.inr ⟨n + 1, st₁, 4, 6 * n + 2,
      by simp [Expr.eval, h0], by omega, hassign, hr', by simp [Expr.size]; omega⟩)), hmem'⟩

/-- Deterministic `Tri` specification for calling `actToyProc` (`O(c_act)` teardown per round). -/
theorem actToy_call_tri {w : ℕ} {p : Program} {actProc c_act : ℕ} {ρ : Regs}
    (hact : p.procs[actProc]? = some actToyProc) (hw1 : 1 < 2 ^ w) (hρ7 : ρ 7 = c_act) :
    Tri w p (fun ρ' => $ ((6 * c_act + 7 : ℕ) : ℤ) * ⌜ρ' = ρ⌝) (.call 8 actProc [.reg 7])
      (outcomePost (fun ρ' => ⌜ρ' = Function.update ρ 8 0⌝) fun _ _ => ⊥) := by
  intro st ω h hf c hpre hd hin hok hw
  obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, ⟨hregs, h2e, hc2⟩⟩ := hpre
  subst h1e; subst h2e
  have hargs : evalArgs w st [.reg 7] = some [c_act] := by simp [evalArgs, Expr.eval, hregs, hρ7]
  let st₀ : State := startState [c_act] st.mem st.pos
  have hw₀ : WordsOk w st₀ := wordsOk_startState (evalArgs_lt hw.1 hw.2 hargs) hw.2
  obtain ⟨st₁, hloop, hmem₁⟩ := actLoop_runs (p := p) hw1 c_act ω st₀ rfl hw₀
  have hret : Runs w p ω (.ret (.const 0)) st₁ (.returned 0) st₁ 2 :=
    runs_ret_iff.mpr ⟨0, by simp [Expr.eval, Nat.two_pow_pos w], rfl, rfl, by simp [Expr.size]⟩
  have hbody : Runs w p ω actToyProc st₀ (.returned 0) st₁ (6 * c_act + 5) :=
    runs_seq_iff.mpr (Or.inr ⟨st₁, 6 * c_act + 2, 2, hloop, hret, by omega⟩)
  let st' : State := { mem := st₁.mem, regs := Function.update st.regs 8 0, pos := st₁.pos }
  have hcall : Runs w p ω (.call 8 actProc [.reg 7]) st .normal st' (6 * c_act + 7) :=
    runs_call_iff.mpr ⟨[c_act], actToyProc, .returned 0, st₁, 6 * c_act + 5, hargs, hact, hbody,
      rfl, rfl, by simp [argsSize, Expr.size]; omega⟩
  refine ⟨.normal, st', 6 * c_act + 7, Heap.empty, 0, hcall,
    Assn.le_mul_gc _ Heap.empty 0 ⟨by simp [st', hregs], rfl, rfl⟩,
    Heap.disjoint_empty_left hf, ?_,
    Heap.addrOk_empty w, by omega⟩
  rw [Heap.empty_union] at hin ⊢; dsimp only [st']; rw [hmem₁]; exact hin

/-- Precondition for `colorUFansToyStmt`: registers hold `(R, s, loc_cap, k, 2 ^ b - 1, t, c_act)`. -/
def colorToyPre (R s loc_cap k b t c_act : ℕ) (ρ : Regs) : Assn :=
  ⌜ρ 1 = R ∧ ρ 2 = s ∧ ρ 3 = loc_cap ∧ ρ 4 = k ∧ ρ 5 = 2 ^ b - 1 ∧ ρ 6 = t ∧ ρ 7 = c_act⌝

/-- **Example 4a (Compositional `TriBinom` for Algorithm 6's nested-loop shape)**:
composes the outer `for round in 0 .. R` loop, per-round guard `0 < m_glob`, call to
`primeToyProc` (inner `while` + `randBelowMask`), and deterministic `actToyProc` teardown (`O(c_act)`
per round) into a single `TriBinom` judgment with additive deterministic budget
`D = R * (6 * c_act + 38) + 7` and per-raw-attempt cost `50`. -/
theorem colorUFansToy_triBinom {w : ℕ} {p : Program}
    {primeProc actProc rbm R s loc_cap k b t c_mask c_act : ℕ}
    (hprime : p.procs[primeProc]? = some (primeToyProc rbm))
    (hact : p.procs[actProc]? = some actToyProc)
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hc_mask : 1 ≤ c_mask) (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b)
    (hck : 2 ^ b ≤ c_mask * k) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) (hR : R < 2 ^ w) :
    let pEff : unitInterval :=
      ⟨(t : ℝ) / (k : ℝ) / (c_mask : ℝ),
        by positivity,
        by
          have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
          have hcm1 : (1 : ℝ) ≤ (c_mask : ℝ) := by exact_mod_cast hc_mask
          have htk1 : (t : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast htk)
          exact (div_le_one (by linarith)).mpr (le_trans htk1 hcm1)⟩
    TriBinom w p 50 pEff s (R * (6 * c_act + 38) + 7)
      (colorToyPre R s loc_cap k b t c_act)
      (colorUFansToyStmt primeProc actProc)
      (fun _ _ o _ => outcomePost (fun _ => 1) (fun _ _ => ⊥) o fun _ => 0) := by
  intro pEff
  let d_body : ℕ := 6 * c_act + 29
  have hprime_mb := primeToy_meetsBinom hprime hrbm hc_mask ht1 htk hkb hck hb hw1
  let I (i m d : ℕ) (ρ : Regs) : Assn :=
    ⌜(R - i) * d_body ≤ d ∧ ρ 0 = i ∧ ρ 1 = R ∧ ρ 2 = m ∧ ρ 3 = loc_cap ∧
      ρ 4 = k ∧ ρ 5 = 2 ^ b - 1 ∧ ρ 6 = t ∧ ρ 7 = c_act⌝
  have hfor := TriBinom.forRange (w := w) (p := p) (C := 50) (pEff := pEff)
    (r := 0) (lo := .const 0) (hi := .reg 1)
    (body := .cond (.bin .lt (.const 0) (.reg 2))
      (.seq (.call 2 primeProc [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6])
            (.call 8 actProc [.reg 7]))
      .nop)
    0 R s (R * d_body) hw1 (Nat.zero_le R) hR (colorToyPre R s loc_cap k b t c_act) I
    (Q_ret := fun _ _ _ _ => ⊥)
    (fun _ st _ _ _ _ _ => by simp [Expr.eval, Nat.two_pow_pos w])
    (fun ρ h c H => by
      obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hhe, hce⟩ := H
      exact ⟨⟨by simp, by simp, by simp [h1], by simp [h2], by simp [h3], by simp [h4],
        by simp [h5], by simp [h6], by simp [h7]⟩, hhe, hce⟩)
    (fun i _ m d ρ h c H => Assn.pure_mul_apply.mpr ⟨H.1.2.1, H⟩)
    (fun i _ m d ρ st _ _ hρ H _ => by
      obtain ⟨_, _, _, _, -, -, -, ⟨⟨_, _, h1, _⟩, _, _⟩, _⟩ := H
      simp [Expr.eval, hρ, h1])
    (fun _ _ _ _ _ => Assn.zeroCredit_pure _)
    (fun i hi m d ρ => by
      refine (TriBinom.pure_pre (φ := (R - i) * d_body ≤ d ∧ ρ 0 = i ∧ ρ 1 = R ∧ ρ 2 = m ∧
        ρ 3 = loc_cap ∧ ρ 4 = k ∧ ρ 5 = 2 ^ b - 1 ∧ ρ 6 = t ∧ ρ 7 = c_act)
        (P := fun ρ' => ⌜ρ' = ρ⌝ * 1)
        fun ⟨hd_ge, hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7⟩ => ?_).mono_pre
        (fun ρ' h c H => by
          obtain ⟨rfl, hI⟩ := Assn.pure_mul_apply.mp H
          exact Assn.pure_mul_apply.mpr ⟨hI.1, Assn.pure_mul_apply.mpr ⟨rfl, hI.2.1, hI.2.2⟩⟩)
      have hrem_add : (R - i) * d_body = d_body + (R - (i + 1)) * d_body := by
        have : R - i = (R - (i + 1)) + 1 := by omega
        rw [this, Nat.add_mul, one_mul, Nat.add_comm]
      -- Prove the round body using `d_body = 6 * c_act + 29` deterministic steps, then shift by `d - d_body`.
      have hbody_core : TriBinom w p 50 pEff m d_body (fun ρ' => ⌜ρ' = ρ⌝ * 1)
          (.cond (.bin .lt (.const 0) (.reg 2))
            (.seq (.call 2 primeProc [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6])
                  (.call 8 actProc [.reg 7]))
            .nop)
          (fun m' _ o ρ' => outcomePost
            (fun ρ'' => ⌜ρ'' 0 = i ∧ ρ'' 1 = R ∧ ρ'' 2 = m' ∧ ρ'' 3 = loc_cap ∧
              ρ'' 4 = k ∧ ρ'' 5 = 2 ^ b - 1 ∧ ρ'' 6 = t ∧ ρ'' 7 = c_act⌝)
            (fun _ _ => ⊥) o ρ') := by
        have hcond_eq : (6 * c_act + 25) + ((Expr.bin .lt (.const 0) (.reg 2)).size + 1) = d_body := by
          simp [d_body, Expr.size]
        rw [← hcond_eq]
        refine TriBinom.cond (v := if 0 < m then 1 else 0) (fun ρ' st _ _ hρ' H _ => ?_) ?_ ?_
        · obtain ⟨_, _, _, _, -, -, -, h1, _⟩ := H
          obtain ⟨rfl, -, -⟩ := Assn.pure_mul_apply.mp h1
          by_cases hm : 0 < m <;> simp [Expr.eval, BinOp.eval, hρ', hρ2, hm, hw1, Nat.two_pow_pos w]
        · intro _
          -- Branch `0 < m`: call `primeToyProc` then call `actToyProc`.
          have hcall_prime := TriBinom.call (x := ()) (vs := [m, loc_cap, k, 2 ^ b - 1, t])
            (r := 2) (es := [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6]) (ρ := ρ) (F := 1)
            hprime_mb (Assn.zeroCredit_one) (fun st _ _ hρ' _ _ => by
              simp [evalArgs, Expr.eval, hρ', hρ2, hρ3, hρ4, hρ5, hρ6])
          simp only [List.getD_cons_zero] at hcall_prime
          have hcall_prime' : TriBinom w p 50 pEff m (11 + argsSize [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6] + 1)
              (fun ρ' => ⌜ρ' = ρ⌝ * 1)
              (.call 2 primeProc [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6])
              (fun m' _ o ρ' => ⌜o = .normal ∧ ρ' = Function.update ρ 2 m'⌝) :=
            (hcall_prime.mono_pre fun ρ' h c H => by
              obtain ⟨rfl, h1e, hc1⟩ := Assn.pure_mul_apply.mp H
              exact Assn.pure_mul_apply.mpr ⟨rfl, Heap.empty, h, 0, c, Heap.disjoint_empty_left h,
                (Heap.empty_union h).symm, (zero_add c).symm, ⟨⟨m, loc_cap, rfl⟩, rfl, rfl⟩, h1e, hc1⟩).mono_post
              fun m' d' o ρ' h c H => by
                obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp H
                obtain ⟨⟨ho, hregs⟩, H2⟩ := Assn.pure_mul_apply.mp hv
                obtain ⟨h1, h2, c1, c2, -, rfl, rfl, ⟨rfl, h1e, hc1⟩, h2e, hc2⟩ := H2
                subst h1e; subst h2e; subst hc1; subst hc2
                rw [Heap.empty_union, zero_add]
                exact Assn.le_mul_gc _ Heap.empty 0 ⟨⟨ho, hregs⟩, rfl, rfl⟩
          have hcall_prime_sh := hcall_prime'.add_d (6 * c_act + 7)
          have hseq_eq : 11 + argsSize [.reg 2, .reg 3, .reg 4, .reg 5, .reg 6] + 1 + (6 * c_act + 7) + 1 =
              6 * c_act + 25 := by simp [argsSize, Expr.size]; omega
          rw [← hseq_eq]
          refine TriBinom.seq hcall_prime_sh (fun m₁ d₁ => ?_)
            (fun _ _ _ _ _ _ H => by obtain ⟨_, ⟨hno, _⟩, _, _⟩ := Assn.pure_mul_apply.mp H; cases hno)
          refine TriBinom.pure_pre fun hd1 => ?_
          refine (TriBinom.of_tri (C := 50) (pEff := pEff) (m₀ := m₁) (d₀ := d₁) (K := 6 * c_act + 7) hd1
            (actToy_call_tri hact hw1 (ρ := Function.update ρ 2 m₁) (by simp [hρ7]))
            (fun o ρ' => by cases o <;> [exact Assn.zeroCredit_pure _; exact fun _ _ h => False.elim h])).conseq
            (fun ρ' h c H => Assn.le_mul_gc _ h c ⟨H.1.2, H.2.1, H.2.2⟩)
            (fun m' d' o ρ' h c H => by
              obtain ⟨⟨rfl, rfl⟩, Hpost⟩ := Assn.pure_mul_apply.mp H
              cases o with
              | returned _ => cases Hpost
              | normal =>
                obtain ⟨hregs, h1e, hc1⟩ := Hpost
                refine Assn.le_mul_gc _ h c ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h1e, hc1⟩ <;>
                  simp [hregs, hρ0, hρ1, hρ3, hρ4, hρ5, hρ6, hρ7])
        · intro _
          -- Branch `m = 0`: `.nop` costs `1 ≤ 6 * c_act + 25`.
          have hnop_tri : Tri w p (fun ρ' => $ (1 : ℤ) * (⌜ρ' = ρ⌝ * 1)) .nop
              (outcomePost (fun ρ' => ⌜ρ' = ρ⌝) fun _ _ => ⊥) := by
            intro st ω h hf c hpre hd hin hok _
            obtain ⟨h₁, h₂, c₁, c₂, -, rfl, rfl, ⟨h1e, hc1⟩, H2⟩ := hpre
            obtain ⟨hregs, h2e, hc2⟩ := Assn.pure_mul_apply.mp H2
            subst h1e; subst h2e
            refine ⟨.normal, st, 1, Heap.empty, 0, runs_nop_iff.mpr ⟨rfl, rfl, rfl⟩,
              Assn.le_mul_gc _ Heap.empty 0 ⟨hregs, rfl, rfl⟩, Heap.disjoint_empty_left hf,
              by simpa [Heap.empty_union] using hin, Heap.addrOk_empty w, by omega⟩
          refine (TriBinom.of_tri (C := 50) (pEff := pEff) (m₀ := m) (d₀ := 6 * c_act + 25) (K := 1)
            (by omega) hnop_tri
            (fun o ρ' => by cases o <;> [exact Assn.zeroCredit_pure _; exact fun _ _ h => False.elim h])).mono_post
            fun m' d' o ρ' h c H => by
              obtain ⟨⟨rfl, rfl⟩, Hpost⟩ := Assn.pure_mul_apply.mp H
              cases o with
              | returned _ => cases Hpost
              | normal =>
                obtain ⟨hregs, h1e, hc1⟩ := Hpost
                refine Assn.le_mul_gc _ h c ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h1e, hc1⟩ <;>
                  simp [hregs, hρ0, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ7]
      have hshifted := hbody_core.add_d (d - d_body)
      have hd_eq : d_body + (d - d_body) = d := by omega
      rw [hd_eq] at hshifted
      refine hshifted.mono_post fun m' d' o ρ' h c H => ?_
      obtain ⟨hd'_ge, Hpost⟩ := Assn.pure_mul_apply.mp H
      cases o with
      | returned _ => cases Hpost
      | normal =>
        obtain ⟨⟨h0, h1, h2, h3, h4, h5, h6, h7⟩, h1e, hc1⟩ := Hpost
        refine Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨h0, ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, h1e, hc1⟩⟩) <;>
          simp [h1, h2, h3, h4, h5, h6, h7])
  have hbudget_eq : R * d_body + (R - 0) * ((Expr.reg 1).size + 8) + ((Expr.reg 1).size + 3) +
      ((Expr.const 0).size + 1) + 1 = R * (6 * c_act + 38) + 7 := by
    simp only [d_body, Expr.size, Nat.sub_zero]; ring
  rw [hbudget_eq] at hfor
  refine hfor.mono_post fun m' d' o ρ' h c H => ?_
  cases o with
  | normal =>
    obtain ⟨_, h1e, hc1⟩ := H
    subst h1e
    exact Assn.le_mul_gc _ Heap.empty c ⟨rfl, hc1⟩
  | returned _ =>
    obtain ⟨_, H'⟩ := (Assn.iSup_apply _ _ _).mp H
    obtain ⟨_, hbot⟩ := Assn.pure_mul_apply.mp H'; cases hbot

/-- **Example 4b (`TriTail` bound for Algorithm 6's nested-loop shape)**:
total cost is at most `(1 + δ) * (D + (2 * s / (p / c_mask)) * 50)` except with probability
`exp(-δ * s)`, where `D = R * (6 * c_act + 38) + 7 = O(R * c_act)` is additive (not multiplied by `s`). -/
theorem colorUFansToy_triTail {w : ℕ} {p : Program}
    {primeProc actProc rbm R s loc_cap k b t c_mask c_act : ℕ}
    (hprime : p.procs[primeProc]? = some (primeToyProc rbm))
    (hact : p.procs[actProc]? = some actToyProc)
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hc_mask : 1 ≤ c_mask) (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b)
    (hck : 2 ^ b ≤ c_mask * k) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) (hR : R < 2 ^ w) :
    TriTail w p (colorToyPre R s loc_cap k b t c_act) (colorUFansToyStmt primeProc actProc)
      (outcomePost (fun _ => 1) fun _ _ => ⊥)
      (((R * (6 * c_act + 38) + 7 : ℕ) : ℝ) +
        (2 * (s : ℝ) / ((t : ℝ) / (k : ℝ) / (c_mask : ℝ))) * 50) (s : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hcm_pos : (0 : ℝ) < (c_mask : ℝ) := by exact_mod_cast (by omega : 0 < c_mask)
  have hp_pos : (0 : ℝ) < (t : ℝ) / (k : ℝ) / (c_mask : ℝ) := div_pos (div_pos ht_pos hk_pos) hcm_pos
  have htb := (colorUFansToy_triBinom (s := s) (loc_cap := loc_cap) (c_act := c_act)
    hprime hact hrbm hc_mask ht1 htk hkb hck hb hw1 hR).to_triTail hp_pos
  refine htb.mono_post fun o ρ h c H => ?_
  obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  cases o with
  | normal => exact Assn.le_mul_gc _ h c H2
  | returned _ => cases H2

/-- **Example 4c (Lemma 10.1 specialization at effective success probability `≥ 1 / 4`)**:
directly invokes `TriBinom.to_triTail_lemma_10_1` (`Vizing.lemma_10_1_tail_prefix`), giving total
cost `(1 + δ) * (D + 8 * s * 50)` except with probability `exp(-δ * (lam / 100))` whenever
`0 < s` and `lam / 100 ≤ s`. -/
theorem colorUFansToy_lemma_10_1 {w : ℕ} {p : Program}
    {primeProc actProc rbm R s loc_cap k b t c_mask c_act : ℕ}
    (hprime : p.procs[primeProc]? = some (primeToyProc rbm))
    (hact : p.procs[actProc]? = some actToyProc)
    (hrbm : p.procs[rbm]? = some randBelowMask)
    (hc_mask : 1 ≤ c_mask) (ht1 : 1 ≤ t) (htk : t ≤ k) (hkb : k ≤ 2 ^ b)
    (hck : 2 ^ b ≤ c_mask * k) (hb : b ≤ w) (hw1 : 1 < 2 ^ w) (hR : R < 2 ^ w)
    (hquarter : (1 / 4 : ℝ) ≤ (t : ℝ) / (k : ℝ) / (c_mask : ℝ))
    (hs : 0 < s) {lam : ℝ} (hlam : lam / 100 ≤ (s : ℝ)) :
    TriTail w p (colorToyPre R s loc_cap k b t c_act) (colorUFansToyStmt primeProc actProc)
      (outcomePost (fun _ => 1) fun _ _ => ⊥)
      (((R * (6 * c_act + 38) + 7 : ℕ) : ℝ) + (8 * (s : ℝ)) * 50) (lam / 100) := by
  have htb := ((colorUFansToy_triBinom (s := s) (loc_cap := loc_cap) (c_act := c_act)
    hprime hact hrbm hc_mask ht1 htk hkb hck hb hw1 hR).mono_p
    (pEff' := ⟨1 / 4, by norm_num, by norm_num⟩) hquarter).to_triTail_lemma_10_1 hs hlam
  refine htb.mono_post fun o ρ h c H => ?_
  obtain ⟨_, H1⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨_, H2⟩ := (Assn.iSup_apply _ _ _).mp H1
  cases o with
  | normal => exact Assn.le_mul_gc _ h c H2
  | returned _ => cases H2

/-! ### Example 5: End-to-end oracle loop with `randBelowMask` and `HashCond.combine` -/

/-- Continuation inside the loop of `dictRandProg`: queries dictionary procedure `2` with the
sampled value `r1`, then decrements `r0` if `r1 < 1` (i.e., `r1 = 0`). -/
def dictRandCont : Stmt :=
  .seq (.call 2 2 [.reg 1])
    (.cond (.bin .lt (.reg 1) (.const 1)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)

/-- Loop of `dictRandProg`: repeats `randBelowMask(2, 1)` (procedure `1`) followed by
`dictRandCont` until `r0 = 0`. -/
def dictRandLoop : Stmt :=
  .loop (.reg 0) (.seq (.call 1 1 [.const 2, .const 1]) dictRandCont)

/-- Entry procedure `0` of `dictRandProg`: loads `s` from cell `0`, runs `dictRandLoop`,
writes `r0` (`= 0`) back to cell `0`, and returns `1` (`= [0].length`). -/
def dictRandMain : Stmt :=
  .seq (.assign 0 (.load (.const 0)))
    (.seq dictRandLoop (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1))))

/-- Three-procedure whole program combining `dictRandMain` (proc `0`), `randBelowMask` (proc `1`),
and an arbitrary dictionary implementation `dictProc` (proc `2`). -/
def dictRandProg (dictProc : Stmt) : Program :=
  ⟨[dictRandMain, randBelowMask, dictProc]⟩

/-- Oracle indicator marking procedure `2` as the dictionary procedure. -/
def dictRandIsHash (g : ℕ) : Bool := decide (g = 2)

/-- Validity predicate on logged dictionary operations: every call targets procedure `2` with a
single argument `u < 2`. -/
def DictRandValidOps (ops : List (ℕ × List ℕ)) : Prop :=
  ∀ op ∈ ops, op.1 = 2 ∧ ∃ u < 2, op.2 = [u]

/-- Loop invariant for `dictRandLoop`: register `0` holds `m` and all logged calls are valid. -/
private def dictRandInv {σ : Type} (m : ℕ) (ρ : Regs) (ds : σ × List (ℕ × List ℕ)) : Assn :=
  ⌜ρ 0 = m ∧ DictRandValidOps ds.2⌝

/-- One execution of `dictRandCont` under `(Oracle.ofModel dictRandIsHash isPriv M).withLog`
takes at most `12` steps, appends `(2, [u])` to the log, and decrements `m` when `u = 0`. -/
private theorem dictRandCont_oEndsAt {σ : Type} {w : ℕ} {dictProc : Stmt}
    {isPriv : ℕ → Bool} {M : DictModel σ}
    (hM : ∀ ds u, u < 2 → ∃ v ds', M ds 2 [u] = some (v, ds') ∧ v < 2 ^ w)
    (hw1 : 1 < 2 ^ w) {m u : ℕ} (hm : m ≠ 0) (hu : u < 2) {ρ : Regs}
    {st : State} {ds : σ × List (ℕ × List ℕ)} {h hf : Heap} {c : ℤ}
    (_hc : c ≤ 0) (hpre : (⌜st.regs = Function.update ρ 1 u⌝ * dictRandInv m ρ ds) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem)
    (hok : h.AddrOkO ((Oracle.ofModel dictRandIsHash isPriv M).withLog).isPriv w)
    (hw : WordsOk w st) (ω : ℕ → Bool) :
    ∃ kt ≤ 12, OEndsAt (Oracle.ofModel dictRandIsHash isPriv M).withLog w
      (dictRandProg dictProc) ω dictRandCont
      (outcomePostO
        (fun ρ' ds' => ⨆ j, ⌜(if u = 0 then j < m else j ≤ m)⌝ * dictRandInv j ρ' ds')
        (fun _ _ _ => ⊥))
      st ds hf kt := by
  let O := (Oracle.ofModel dictRandIsHash isPriv M).withLog
  obtain ⟨hregs, ⟨hρ0, hops⟩, hhe, hce⟩ := Assn.pure_mul_apply.mp hpre
  subst hhe
  obtain ⟨v, ds₁, hMv, hv_lt⟩ := hM ds.1 u hu
  have hcall_O : O.call 2 = some fun (d, l) vs =>
      (M d 2 vs).map fun (r, d') => (r, (d', l ++ [(2, vs)])) := by
    simp [O, Oracle.withLog, Oracle.ofModel, dictRandIsHash]
  have hargs : WordRAM.evalArgsOut w O.isPriv st [.reg 1] = some [u] := by
    simp [WordRAM.evalArgsOut, Expr.evalOut, hregs]
  let st₁ : State := { st with regs := Function.update st.regs 2 v }
  let ds' : σ × List (ℕ × List ℕ) := (ds₁, ds.2 ++ [(2, [u])])
  have hcall : RunsO O w (dictRandProg dictProc) ω (.call 2 2 [.reg 1]) st ds .normal st₁ ds' 2 :=
    (runsO_call_oracle_iff hcall_O).mpr
      ⟨[u], v, hargs, by simp [hMv, ds'], hv_lt, rfl, rfl, by simp [argsSize, Expr.size]⟩
  have hops' : DictRandValidOps ds'.2 := by
    intro op hop
    simp only [ds', List.mem_append, List.mem_singleton] at hop
    rcases hop with hmem | rfl
    · exact hops op hmem
    · exact ⟨rfl, u, hu, rfl⟩
  have hm_lt : m < 2 ^ w := by
    have := hw.1 0; rwa [hregs, Function.update_of_ne (by decide), hρ0] at this
  by_cases hu0 : u = 0
  · subst hu0
    have hcond : (Expr.bin .lt (.reg 1) (.const 1)).evalOut w O.isPriv st₁ = some 1 := by
      simp [Expr.evalOut, st₁, hregs, BinOp.eval, hw1]
    have hsub : (Expr.bin .sub (.reg 0) (.const 1)).evalOut w O.isPriv st₁ = some (m - 1) := by
      simp [Expr.evalOut, st₁, hregs, hρ0, BinOp.eval, hw1, show m - 1 < 2 ^ w by omega]
    let st₂ : State := { st₁ with regs := Function.update st₁.regs 0 (m - 1) }
    have hassign : RunsO O w (dictRandProg dictProc) ω
        (.assign 0 (.bin .sub (.reg 0) (.const 1))) st₁ ds' .normal st₂ ds' 4 :=
      runsO_assign_iff.mpr ⟨m - 1, hsub, rfl, rfl, rfl, by simp [Expr.size]⟩
    have hcond_run : RunsO O w (dictRandProg dictProc) ω
        (.cond (.bin .lt (.reg 1) (.const 1)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
        st₁ ds' .normal st₂ ds' 8 :=
      runsO_cond_iff.mpr ⟨1, 4, hcond, by simpa using hassign, by simp [Expr.size]⟩
    have hseq : RunsO O w (dictRandProg dictProc) ω dictRandCont st ds .normal st₂ ds' 11 :=
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds', 2, 8, hcall, hcond_run, rfl⟩)
    refine ⟨11, by omega, .normal, st₂, ds', Heap.empty, hseq, ?_, Heap.disjoint_empty_left hf,
      by simpa [Heap.empty_union, st₂, st₁] using hin, Heap.addrOkO_empty _ _⟩
    refine Assn.le_mul_gc _ Heap.empty 0 ?_
    simp only [outcomePostO, Assn.iSup_apply]
    refine ⟨m - 1, Assn.pure_mul_apply.mpr ⟨by simp; omega, ?_⟩⟩
    exact ⟨⟨by simp [st₂], hops'⟩, rfl, rfl⟩
  · have hu1 : 1 ≤ u := by omega
    have hcond : (Expr.bin .lt (.reg 1) (.const 1)).evalOut w O.isPriv st₁ = some 0 := by
      simp [Expr.evalOut, st₁, hregs, BinOp.eval, not_lt.mpr hu1, hw1, Nat.two_pow_pos w]
    have hnop : RunsO O w (dictRandProg dictProc) ω .nop st₁ ds' .normal st₁ ds' 1 :=
      runsO_nop_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
    have hcond_run : RunsO O w (dictRandProg dictProc) ω
        (.cond (.bin .lt (.reg 1) (.const 1)) (.assign 0 (.bin .sub (.reg 0) (.const 1))) .nop)
        st₁ ds' .normal st₁ ds' 5 :=
      runsO_cond_iff.mpr ⟨0, 1, hcond, by simpa using hnop, by simp [Expr.size]⟩
    have hseq : RunsO O w (dictRandProg dictProc) ω dictRandCont st ds .normal st₁ ds' 8 :=
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds', 2, 5, hcall, hcond_run, rfl⟩)
    refine ⟨8, by omega, .normal, st₁, ds', Heap.empty, hseq, ?_, Heap.disjoint_empty_left hf,
      by simpa [Heap.empty_union, st₁] using hin, Heap.addrOkO_empty _ _⟩
    refine Assn.le_mul_gc _ Heap.empty 0 ?_
    simp only [outcomePostO, Assn.iSup_apply]
    refine ⟨m, Assn.pure_mul_apply.mpr ⟨by simp [hu0], ?_⟩⟩
    exact ⟨⟨by simp [st₁, hregs, hρ0], hops'⟩, rfl, rfl⟩

/-- **Example 5a (`OMeetsTail` on `dictRandProg` under the dictionary oracle)**:
proves procedure `0` of `dictRandProg dictProc` under
`(Oracle.ofModel dictRandIsHash isPriv M).withLog` using `OTriTail.loop_binom_randBelowMask`,
`OTriTail.frame`, `OTriTail.seq_det_right`, and `OTriTail.seq_det_left`. -/
theorem dictRandProg_omeetsTail {σ : Type} {w : ℕ} {dictProc : Stmt}
    {isPriv : ℕ → Bool} {M : DictModel σ}
    (hw2 : 2 ≤ w)
    (hM : ∀ ds u, u < 2 → ∃ v ds', M ds 2 [u] = some (v, ds') ∧ v < 2 ^ w) :
    OMeetsTail (Oracle.ofModel dictRandIsHash isPriv M).withLog w (dictRandProg dictProc) 0
      (entryOSpecNoCostFor (Oracle.ofModel dictRandIsHash isPriv M).withLog w
        (fun s : ℕ => [s]) (fun s ds => (1 ≤ s ∧ s < 2 ^ w) ∧ ds.2 = [])
        (fun _ _ out (_, ops) => out = [0] ∧ DictRandValidOps ops))
      (fun s _ _ => 344 * (s : ℝ) + 13) (fun s _ _ => (s : ℝ)) := by
  let O := (Oracle.ofModel dictRandIsHash isPriv M).withLog
  have hw1 : 1 < 2 ^ w :=
    lt_of_lt_of_le (by norm_num : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw2)
  have h2w : 2 < 2 ^ w :=
    lt_of_lt_of_le (by norm_num : 2 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw2)
  have hO0 : O.call 0 = none := by simp [O, Oracle.withLog, Oracle.ofModel, dictRandIsHash]
  have hO1 : O.call 1 = none := by simp [O, Oracle.withLog, Oracle.ofModel, dictRandIsHash]
  have hrbm : (dictRandProg dictProc).procs[1]? = some randBelowMask := rfl
  let R_free : Assn :=
    Assn.cells {a | 1 ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)
  have hR_free_zc : Assn.ZeroCredit R_free := fun _ _ h => h.2
  refine OMeetsTail.of_body hO0 rfl fun s args ⟨ds₀, ops₀⟩ => ?_
  refine (OTriTail.pure_pre (φ := args = [1] ∧ (1 ≤ s ∧ s < 2 ^ w) ∧ ops₀ = [])
    (P := fun ρ ds => ⌜ρ = argRegs [1] ∧ ds = (ds₀, [])⌝ * ((0 ↦ s) * R_free))
    (fun ⟨_, ⟨hs1, hsw⟩, hops0⟩ => ?_)).mono_pre (fun ρ ds h c H => by
      obtain ⟨⟨hρ, hds⟩, hpre⟩ := Assn.pure_mul_apply.mp H
      obtain ⟨⟨hargs, hval, hops0⟩, hmem⟩ := Assn.pure_mul_apply.mp hpre
      simp only [List.length_singleton, Assn.list, mul_one] at hmem
      exact Assn.pure_mul_apply.mpr ⟨⟨hargs, hval, hops0⟩,
        Assn.pure_mul_apply.mpr ⟨⟨by simpa [hargs] using hρ, by
          dsimp only at hops0; rwa [hops0] at hds⟩, hmem⟩⟩)
  subst hops0
  -- Step 1: `dictRandLoop` via `OTriTail.loop_binom_randBelowMask` at `k = 2, b = 1, p = 1/2`.
  let pHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hloop_raw := OTriTail.loop_binom_randBelowMask (O := O) (w := w) (p := dictRandProg dictProc)
    (e := .reg 0) (r := 1) (rbm := 1) (ek := .const 2) (emask := .const 1) (t := dictRandCont)
    (dictRandInv (σ := σ)) (Q := outcomePostO (dictRandInv 0) fun _ _ _ => ⊥)
    (C := 12) (pProb := pHalf) (by norm_num) hO1 hrbm (fun m ρ ds => by
      refine ⟨m, fun st h c hρ hH _ _ => ?_, fun hm0 => hm0 ▸ Assn.le_mul_gc _, fun hm0 => ?_⟩
      · obtain ⟨_, _, _, _, _, _, _, ⟨⟨h0, _⟩, _, _⟩, _⟩ := hH
        simp [Expr.evalOut, hρ, h0]
      · refine ⟨hm0, 2, 1, {0}, by omega, by omega, by omega, by omega, hw1,
          fun st _ _ _ _ _ _ => by simp [WordRAM.evalArgsOut, Expr.evalOut, h2w, hw1],
          by simp, by norm_num [pHalf], ?_, ?_⟩
        · intro u hu st h hf c hc hpre hd hin hok hw ω
          obtain ⟨kt, hkt, he⟩ := dictRandCont_oEndsAt hM hw1 hm0 hu hc hpre hd hin hok hw ω
          refine ⟨kt, hkt, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩
          cases o with
          | returned _ => cases H
          | normal =>
            obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp H
            obtain ⟨hj_cond, hinv⟩ := Assn.pure_mul_apply.mp hj
            have hj_le : j ≤ m := by by_cases hu0 : u = 0 <;> simp [hu0] at hj_cond <;> omega
            exact Assn.le_mul_gc _ h₁ c₁
              ((Assn.iSup_apply _ _ _).mpr ⟨j, Assn.pure_mul_apply.mpr ⟨hj_le, hinv⟩⟩)
        · intro u hu st h hf c hc hpre hd hin hok hw ω
          have hu0 : u = 0 := Finset.mem_singleton.mp hu
          subst hu0
          obtain ⟨kt, hkt, he⟩ :=
            dictRandCont_oEndsAt hM hw1 hm0 (by omega : 0 < 2) hc hpre hd hin hok hw ω
          refine ⟨kt, hkt, he.mono_post fun o ρ' ds' h₁ c₁ H => ?_⟩
          cases o with
          | returned _ => cases H
          | normal =>
            obtain ⟨j, hj⟩ := (Assn.iSup_apply _ _ _).mp H
            obtain ⟨hj_lt, hinv⟩ := Assn.pure_mul_apply.mp hj
            simp only [↓reduceIte] at hj_lt
            exact Assn.le_mul_gc _ h₁ c₁
              ((Assn.iSup_apply _ _ _).mpr ⟨j, Assn.pure_mul_apply.mpr ⟨hj_lt, hinv⟩⟩)) s
  have hloop_bound :
      (((Expr.reg 0).size + 1 : ℕ) : ℝ) +
        (4 * (s : ℝ) / (pHalf : ℝ)) *
          (((Expr.reg 0).size + argsSize [.const 2, .const 1] + 28 + 12 : ℕ) : ℝ) =
      344 * (s : ℝ) + 2 := by
    simp only [pHalf, Expr.size, argsSize]; norm_num; ring
  rw [hloop_bound] at hloop_raw
  have hloop_fr : OTriTail O w (dictRandProg dictProc)
      (fun ρ ds => dictRandInv s ρ ds * ((0 ↦ s) * R_free))
      dictRandLoop
      (fun o ρ ds => outcomePostO (dictRandInv 0) (fun _ _ _ => ⊥) o ρ ds * ((0 ↦ s) * R_free))
      (344 * (s : ℝ) + 2) (s : ℝ) :=
    hloop_raw.frame (Assn.zeroCredit_mul (Assn.zeroCredit_pointsTo 0 s) hR_free_zc)
  -- Step 2: suffix `mem[0] := r0 ;; ret 1` (cost `6`) via `OTriTail.seq_det_right`.
  let Post : Outcome → Regs → σ × List (ℕ × List ℕ) → Assn := fun o _ ds' =>
    (entryOSpecNoCostFor O w (fun s : ℕ => [s]) (fun s ds => (1 ≤ s ∧ s < 2 ^ w) ∧ ds.2 = [])
      (fun _ _ out (_, ops) => out = [0] ∧ DictRandValidOps ops)).post s args (ds₀, []) o.value ds'
  have hpost_otri : OTri O w (dictRandProg dictProc)
      (fun ρ ds => $ (6 : ℤ) * (dictRandInv 0 ρ ds * ((0 ↦ s) * R_free)))
      (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1))) Post := by
    intro st ds ω h hf c hpre hd hin hok hw
    obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, H1⟩ := hpre
    obtain ⟨h_i, h_m, c_i, c_m, hd_im, rfl, rfl, ⟨⟨hρ0, hops⟩, rfl, rfl⟩, Hmem⟩ := H1
    obtain ⟨h_0, h_f, c_0, c_f, hd_0f, rfl, rfl, ⟨rfl, rfl⟩, hRf⟩ := Hmem
    simp only [Heap.empty_union, zero_add] at hd hin hok ⊢
    have hok0 : 0 < 2 ^ w ∧ O.isPriv 0 = false :=
      hok 0 s (by simp [Heap.union, Heap.single])
    have h0_eval : (Expr.const 0).evalOut w O.isPriv st = some 0 := by
      simp [Expr.evalOut, hok0.1]
    have hr0_eval : (Expr.reg 0).evalOut w O.isPriv st = some 0 := by
      simp [Expr.evalOut, hρ0]
    let st₁ : State := { st with mem := Function.update st.mem 0 0 }
    have hstore : RunsO O w (dictRandProg dictProc) ω (.store (.const 0) (.reg 0)) st ds
        .normal st₁ ds 3 :=
      runsO_store_iff.mpr ⟨0, 0, h0_eval, hr0_eval, hok0.2, rfl, rfl, rfl, by simp [Expr.size]⟩
    have h1_eval : (Expr.const 1).evalOut w O.isPriv st₁ = some 1 := by
      simp [Expr.evalOut, hw1]
    have hret : RunsO O w (dictRandProg dictProc) ω (.ret (.const 1)) st₁ ds
        (.returned 1) st₁ ds 2 :=
      runsO_ret_iff.mpr ⟨1, h1_eval, rfl, rfl, rfl, by simp [Expr.size]⟩
    have hseq : RunsO O w (dictRandProg dictProc) ω
        (.seq (.store (.const 0) (.reg 0)) (.ret (.const 1))) st ds (.returned 1) st₁ ds 6 :=
      runsO_seq_iff.mpr (Or.inr ⟨st₁, ds, 3, 2, hstore, hret, rfl⟩)
    have h0_disj_f : (Heap.single 0 0).Disjoint h_f := by
      intro a
      by_cases ha : a = 0
      · subst ha; right
        rcases hd_0f 0 with h0none | hfnone
        · simp [Heap.single] at h0none
        · exact hfnone
      · left; simp [Heap.single, ha]
    have h0_disj_hf : (Heap.single 0 0).Disjoint hf := by
      intro a
      by_cases ha : a = 0
      · subst ha; right
        rcases (Heap.disjoint_union_left.mp hd).1 0 with h0none | hfnone
        · simp [Heap.single] at h0none
        · exact hfnone
      · left; simp [Heap.single, ha]
    have hin₁ : ((Heap.single 0 0).union (h_f.union hf)).In st₁.mem := by
      intro a v ha
      by_cases ha0 : a = 0
      · subst ha0
        simp only [Heap.union, Heap.single, ↓reduceIte, Option.some_or, Option.some.injEq] at ha
        subst ha; simp [st₁]
      · simp only [Heap.union, Heap.single, ha0, ↓reduceIte, Option.none_or] at ha
        have hmem_old : st.mem a = v := by
          have hin' : ((Heap.single 0 s).union (h_f.union hf)).In st.mem := by
            rwa [← Heap.union_assoc]
          exact hin' a v (by simp [Heap.union, Heap.single, ha0, ha])
        simp [st₁, ha0, hmem_old]
    have hok₁ : ((Heap.single 0 0).union h_f).AddrOkO O.isPriv w := by
      refine Heap.addrOkO_union.mpr ⟨?_, (Heap.addrOkO_union.mp hok).2⟩
      intro a v ha
      simp only [Heap.single] at ha
      split_ifs at ha with ha0
      · subst ha0; exact hok0
    refine ⟨.returned 1, st₁, ds, 6, (Heap.single 0 0).union h_f, 0, hseq, ?_,
      Heap.disjoint_union_left.mpr ⟨h0_disj_hf, (Heap.disjoint_union_left.mp hd).2⟩,
      by rwa [Heap.union_assoc], hok₁, by have := hR_free_zc h_f c_f hRf; omega⟩
    refine ⟨Heap.single 0 0, h_f, 0, 0, h0_disj_f, rfl, by omega, ?_, le_rfl⟩
    simp only [Post, entryOSpecNoCostFor, Outcome.value, Assn.iSup_apply]
    refine ⟨[0], Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl, hops⟩, ?_⟩⟩
    simp only [Assn.list, mul_one]; exact ⟨rfl, rfl⟩
  have hloop_post := OTriTail.seq_det_right (by positivity : (0 : ℝ) < 344 * (s : ℝ) + 2)
    hloop_fr hpost_otri
    (fun o _ ds' => entryOSpecNoCostFor_post_zeroCredit _ _ _ _ _ _ _ _ _ _)
    (fun v ρ ds h c H => by obtain ⟨_, _, _, _, _, _, _, hbot, _⟩ := H; cases hbot)
  -- Step 3: prefix `r0 := mem[0]` (cost `3`) via `OTriTail.seq_det_left`.
  have hpre_otri : OTri O w (dictRandProg dictProc)
      (fun ρ ds => $ (3 : ℤ) * (⌜ρ = argRegs [1] ∧ ds = (ds₀, [])⌝ * ((0 ↦ s) * R_free)))
      (.assign 0 (.load (.const 0)))
      (outcomePostO (fun ρ ds => dictRandInv s ρ ds * ((0 ↦ s) * R_free)) fun _ _ _ => ⊥) := by
    intro st ds ω h hf c hpre hd hin hok hw
    obtain ⟨h_c, h_r, c_c, c_r, hd_cr, rfl, rfl, ⟨rfl, rfl⟩, H1⟩ := hpre
    obtain ⟨⟨_, rfl⟩, Hmem⟩ := Assn.pure_mul_apply.mp H1
    obtain ⟨h_0, h_f, c_0, c_f, hd_0f, rfl, rfl, ⟨rfl, rfl⟩, hRf⟩ := Hmem
    simp only [Heap.empty_union, zero_add] at hd hin hok ⊢
    have hok0 : 0 < 2 ^ w ∧ O.isPriv 0 = false :=
      hok 0 s (by simp [Heap.union, Heap.single])
    have hmem0 : st.mem 0 = s :=
      hin 0 s (by simp [Heap.union, Heap.single])
    have hload : (Expr.load (.const 0)).evalOut w O.isPriv st = some s := by
      simp [Expr.evalOut, hok0.1, hok0.2, hmem0]
    let st₁ : State := { st with regs := Function.update st.regs 0 s }
    have hassign : RunsO O w (dictRandProg dictProc) ω (.assign 0 (.load (.const 0))) st
        (ds₀, []) .normal st₁ (ds₀, []) 3 :=
      runsO_assign_iff.mpr ⟨s, hload, rfl, rfl, rfl, by simp [Expr.size]⟩
    refine ⟨.normal, st₁, (ds₀, []), 3, (Heap.single 0 s).union h_f, 0, hassign, ?_,
      hd, hin, hok, by have := hR_free_zc h_f c_f hRf; omega⟩
    refine Assn.le_mul_gc _ _ 0 ?_
    refine Assn.pure_mul_apply.mpr ⟨⟨by simp [st₁], fun _ h => by cases h⟩, ?_⟩
    exact Assn.mul_intro hd_0f (show (0 ↦ s) (Heap.single 0 s) 0 from ⟨rfl, rfl⟩)
      (by have hc0 := hR_free_zc h_f c_f hRf; simpa [hc0] using hRf)
  have hR_zc : ∀ o ρ (ds : σ × List (ℕ × List ℕ)), Assn.ZeroCredit
      (outcomePostO (fun ρ' ds' => dictRandInv s ρ' ds' * ((0 ↦ s) * R_free))
        (fun _ _ _ => ⊥) o ρ ds) := fun o ρ ds => by
    cases o with
    | normal =>
      dsimp only [outcomePostO, dictRandInv]
      exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_pointsTo 0 s) hR_free_zc)
    | returned _ => intro _ _ h; cases h
  have hmain := OTriTail.seq_det_left
    (by positivity : (0 : ℝ) < (344 * (s : ℝ) + 2) + ((6 + 1 : ℕ) : ℝ))
    hpre_otri hR_zc hloop_post (fun _ _ _ _ _ h => False.elim h)
  refine hmain.mono_bound (le_of_eq (by push_cast; ring)) le_rfl

/-- **Example 5b (End-to-end single-tape `RunsTo` bound via `HashCond.combine_omeetsTail_entryFor`)**:
combines `dictRandProg_omeetsTail` (proved under the dictionary oracle with `OTriTail`) with an
abstract dictionary implementation bound `hDict` on `ExecDictSeq`, yielding a real single-tape
`RunsTo` probability lower bound on `dictRandProg dictProc`. -/
theorem dictRandProg_runsTo {σ : Type} {w : ℕ} {dictProc : Stmt}
    {isPriv : ℕ → Bool} {M : DictModel σ}
    (hw2 : 2 ≤ w) (hpriv0 : isPriv 0 = false)
    (hM : ∀ ds u, u < 2 → ∃ v ds', M ds 2 [u] = some (v, ds') ∧ v < 2 ^ w)
    {s : ℕ} (hs1 : 1 ≤ s) (hsw : s < 2 ^ w) (ds₀ : σ)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * (344 * (s : ℝ) + 13) ≤ (T_A + 1 : ℕ))
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, DictRandValidOps ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w (dictRandProg dictProc) isPriv M ωH ds₀ ops (initMem [s]) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (ENNReal.ofReal (Real.exp (-δ * (s : ℝ))) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w (dictRandProg dictProc) [s] ω out cost ∧
        out = [0] ∧ cost ≤ (T_A + 2) + T_H} := by
  have hw1 : 1 < 2 ^ w :=
    lt_of_lt_of_le (by norm_num : 1 < 2 ^ 2) (Nat.pow_le_pow_right (by norm_num) hw2)
  exact HashCond.combine_omeetsTail_entryFor (isHash := dictRandIsHash) (isPriv := isPriv)
    (M := M) (enc := fun s : ℕ => [s]) (Valid := fun s _ => 1 ≤ s ∧ s < 2 ^ w)
    (Good := fun _ out => out = [0]) (ValidOps := fun _ ops => DictRandValidOps ops)
    (by decide) (dictRandProg_omeetsTail hw2 hM) ds₀ ⟨hs1, hsw⟩
    (by simpa using hw1) (by simpa using hsw)
    (fun a ha => by simp at ha; subst ha; exact hpriv0)
    hδ hT hDict

end Vizing.Examples

