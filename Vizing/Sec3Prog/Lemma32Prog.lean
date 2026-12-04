module

public import Vizing.Sec3Prog.Lemma32Wire

/-!
# Lemma 3.2 WordRAM program (`Lemma32Prog`)

Assembles the top-level **Lemma 3.2** (`lem:main:bipartite`, Section 3 of `bipartite.tex`)
WordRAM procedure `lemma32Prog` and discharges the Theorem 3.1 callee contract
`Vizing.Sec3Top.Lemma32MeetsP` (`Vizing/Sec3Top/Lemma32Spec.lean`).

* `lemma32Prog`: retry loop calling `lemma32Batch` (which runs `r = 3 * (Nat.log 2 (max n 2) + 1)`
  interleaved parallel copies of Algorithm 1 on a shared model-step clock, each on its own
  `bipView`, its own copy state, its own `PathUF` `for` loop, and its own slice of a pre-drawn
  random tape, stopping operationally at the first `(tick, j)` with `done == 1`) until a batch
  succeeds (`ok == 1`). While the paper runs `Θ(log n)` copies once with `d` inside the constant
  (`bipartite.tex:227-228`), `lemma32Prog` repeats batches of `r = 3 * (Nat.log 2 (max n 2) + 1)`
  copies so that one fixed program achieves failure probability at most `(max n 2)^{-d}` for every
  `d ≥ 1` (see `README.md`, "With high probability"). `lemma32RunInterleaved_good_meets` certifies that some copy
  `win < r` succeeds with a `WinnerWitness` (without proving `win = fastestSucceedingCopy`, as
  `Lemma32MeetsP` and `bipartite.tex:227-228` need only a successful copy).
* `lemma32Prog_meetsP`: proves via `TriP.loop_retry` (`Vizing/Sec3Prog/Sec3ProbModel.lean`) that
  for every confidence parameter `d ≥ 1`, ONE fixed program `lemma32Prog` (independent of `d`)
  succeeds within `d` batches with failure probability at most `((max n 2) ^ d)⁻¹`.
* `lemma32Cfg : Vizing.Sec3Top.Lemma32Cfg`: resource configuration with exact scratch size
  `lemma32ParScratchSize`, uniform polynomial scratch bound `lemma32ParScratchBound`
  (`50_000 * (n + m + 2) ^ 3`), word bound `lemma32ParWordBound`, and uniform step constant
  `L32_C32 = 60_000_000` (independent of `w` and `d`).
* `lemma32Mod` & `lemma32AllMods`: non-recursive top-down module bundle (`lemma32AllMods_nodup`,
  `lemma32AllMods_isNonRecursive`).
* `lemma32Prog_Lemma32MeetsP`: proves `∀ w, Vizing.Sec3Top.Lemma32MeetsP lemma32Cfg w p (idx "lemma32Prog")`
  from `Placed` assumptions of `lemma32Mod` and `sec3DSMods`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open scoped ENNReal

namespace Vizing

namespace Sec3

open Bipartite EdgeGraph

/-! ### 1. Top-level retry procedure (`lemma32Prog`) -/

/-- Top-level **Lemma 3.2** WordRAM procedure (`fL32(bh, uPtr, uLen, scrPtr)`):
repeatedly runs an independent parallel batch `fBatch(bh, uPtr, uLen, scrPtr)` of
`r = 3 * (Nat.log 2 (max n 2) + 1)` interleaved Algorithm 1 copies until a batch succeeds
(`ok == 1`) and returns `0`. The code is completely independent of the confidence parameter `d`. -/
wram_def lemma32Prog (fBatch : ℕ) (bh, uPtr, uLen, scrPtr) {
  while 1 {
    ok := fBatch(bh, uPtr, uLen, scrPtr)
    if ok == 1 {
      return 0
    }
  }
  return 0
}

/-! ### 2. Resource configuration (`lemma32Cfg : Vizing.Sec3Top.Lemma32Cfg`) -/

/-- Uniform step constant `C₃₂` in `C₃₂ * d * (Nat.log 2 (max n 2) + 1) ^ 2 * (m / Δ + 1)`. -/
def L32_C32 : ℕ := 60_000_000

/-- Concrete `Vizing.Sec3Top.Lemma32Cfg` for the Section 3 interleaved-copies Lemma 3.2
implementation. -/
def lemma32Cfg : Vizing.Sec3Top.Lemma32Cfg where
  scratchSize := lemma32ParScratchSize
  scratchBound := lemma32ParScratchBound
  hscratch_le _ _ _ _ hm hΔ2 hΔm _ := lemma32ParScratchSize_le_bound hm hΔ2 hΔm
  scratchCoeff := 50_000
  scratchExp := 3
  hscratch_poly _ _ := le_rfl
  wordBound := lemma32ParWordBound
  wordCoeff := 2000
  wordExp := 2
  hword_poly n m' _ _ := by
    unfold lemma32ParWordBound
    have h4 : 4 ≤ (n + m' + 2) ^ 2 := by
      have : 2 * 2 ≤ (n + m' + 2) * (n + m' + 2) := Nat.mul_le_mul (by omega) (by omega)
      simpa only [sq] using this
    omega
  C32 := L32_C32

/-- One retry iteration of `lemma32Batch` plus loop overhead fits within
`L32_C32 * (Nat.log 2 (max n 2) + 1) ^ 2 * (m / Δ + 1)`. -/
private theorem batchStepCost_le_C32 (n m Δ : ℕ) (hΔ : 1 ≤ Δ) :
    lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean n m Δ + 60 ≤
      L32_C32 * (Nat.log 2 (max n 2) + 1) ^ 2 * (m / Δ + 1) := by
  set L := Nat.log 2 (max n 2) + 1
  set q := m / Δ
  have hL_ge : 2 ≤ L := by
    have : 1 ≤ Nat.log 2 (max n 2) := by
      have h2 : 2 ≤ max n 2 := le_max_right n 2
      exact Nat.le_log_of_pow_le (by norm_num) (by simp)
    omega
  have hB1 : parBudget m Δ + 1 ≤ 70 * (q + 1) := by
    unfold parBudget singleWhileBudget
    have hmul : 68 * m ≤ Δ * (68 * (q + 1)) := by
      have hm_le : m < Δ * (q + 1) := by
        have := Nat.lt_div_mul_add (a := m) (b := Δ) (by omega)
        have hcomm : m / Δ * Δ + Δ = Δ * (q + 1) := by dsimp only [q]; ring
        omega
      calc 68 * m ≤ 68 * (Δ * (q + 1)) := Nat.mul_le_mul_left 68 (le_of_lt hm_le)
        _ = Δ * (68 * (q + 1)) := by ring
    have hdiv : 68 * m / Δ ≤ 68 * (q + 1) := Nat.div_le_of_le_mul hmul
    dsimp only [q] at hdiv ⊢
    generalize 68 * m / Δ = d68 at hdiv ⊢
    generalize m / Δ = q' at hdiv ⊢
    omega
  have hrB : parCopies n * (parBudget m Δ + 1) ≤ 210 * (L ^ 2 * (q + 1)) := by
    have hr_eq : parCopies n = 3 * L := rfl
    rw [hr_eq]
    have hL_le : L ≤ L ^ 2 := by
      have : L * 1 ≤ L * L := Nat.mul_le_mul_left L (by omega)
      simpa only [sq, mul_one] using this
    calc 3 * L * (parBudget m Δ + 1)
        ≤ 3 * L * (70 * (q + 1)) := Nat.mul_le_mul_left _ hB1
      _ = 210 * (L * (q + 1)) := by ring
      _ ≤ 210 * (L ^ 2 * (q + 1)) := Nat.mul_le_mul_left 210 (Nat.mul_le_mul_right _ hL_le)
  have hrBL : parCopies n * ((parBudget m Δ + 1) * L) ≤ 210 * (L ^ 2 * (q + 1)) := by
    have hr_eq : parCopies n = 3 * L := rfl
    rw [hr_eq]
    calc 3 * L * ((parBudget m Δ + 1) * L)
        ≤ 3 * L * (70 * (q + 1) * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hB1)
      _ = 210 * (L ^ 2 * (q + 1)) := by ring
  have h1 : 1 ≤ L ^ 2 * (q + 1) := Nat.mul_pos (by nlinarith) (by omega)
  have hL_le_T : L ≤ L ^ 2 * (q + 1) := by
    have hL_le : L ≤ L ^ 2 := by
      have : L * 1 ≤ L * L := Nat.mul_le_mul_left L (by omega)
      simpa only [sq, mul_one] using this
    exact le_trans hL_le (Nat.le_mul_of_pos_right _ (by omega))
  have hq_le_T : q ≤ L ^ 2 * (q + 1) :=
    le_trans (Nat.le_succ q) (Nat.le_mul_of_pos_left _ (by nlinarith))
  unfold lemma32BatchCost lemma32BatchTailCost lemma32RunCost
  unfold L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean L32_C32
  have hpar_eq : parCopies n = 3 * L := rfl
  have hrhs : 60_000_000 * L ^ 2 * (q + 1) = 60_000_000 * (L ^ 2 * (q + 1)) := by ring
  rw [hrhs]
  change (18000 + 6 * 3200 + 1200 + 4000) * (parCopies n * ((parBudget m Δ + 1) * L)) + 300 +
      (235211 + 360) * (parCopies n * (parBudget m Δ + 1)) + 300 +
      610 * (parCopies n + q + (L - 1) + 3) + 800 + 60 ≤
    60_000_000 * (L ^ 2 * (q + 1))
  omega

/-! ### 3. Retry-loop soundness (`lemma32Prog_meetsP`) via `TriP.loop_retry` -/

/-- Helper: convert `lemma32BatchSpec w True` postcondition on `ret = 1` into `lemma32Spec`
postcondition. -/
private theorem batchPost_ret1_le_lemma32Post {w : ℕ} {x : Sec3Top.Lemma32Input} {args : List ℕ}
    {AllowFail : Prop} :
    (lemma32BatchSpec w AllowFail).post x args 1 ≤
      (Sec3Top.lemma32Spec lemma32Cfg w).post x args 0 := by
  intro h c hx
  simp only [lemma32BatchSpec, Assn.iSup_apply] at hx
  obtain ⟨bh, uPtr, scrPtr, χ', hpost⟩ := hx
  simp only [mul_assoc] at hpost
  obtain ⟨⟨hargs, _, _, h1⟩, hbody⟩ := Assn.pure_mul_apply.mp hpost
  obtain ⟨C, hExt, hCU, h20, hC1⟩ := h1 trivial
  simp only [Sec3Top.lemma32Spec, Assn.iSup_apply, mul_assoc]
  exact ⟨bh, uPtr, scrPtr, χ', C, Assn.pure_mul_apply.mpr ⟨⟨hargs, trivial, hExt, hCU, h20, hC1⟩, hbody⟩⟩

/-- Helper: convert `lemma32BatchSpec w True` postcondition on `ret = 0` back into the
precondition `(lemma32BatchSpec w True).pre x args` (given the static input facts). -/
private theorem batchPost_ret0_le_pre {w : ℕ} {x : Sec3Top.Lemma32Input} {args : List ℕ}
    (hbip : x.G.toSimpleGraph.IsBipartite) (hΔ2 : 2 ≤ x.cfg.Δ) (hΔm : x.cfg.Δ ≤ x.cfg.m)
    (hnd : x.uList.Nodup) (hu_pos : 0 < x.uList.length) (hu_lt : ∀ e ∈ x.uList, e < x.cfg.m)
    (hmatch : x.G.IsMatching (Sec3Top.edgeFinsetOfList x.cfg.m x.uList))
    (huncol : ∀ e ∈ Sec3Top.edgeFinsetOfList x.cfg.m x.uList, x.χ e = none)
    (hwb : lemma32ParWordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w) :
    (lemma32BatchSpec w True).post x args 0 ≤ (lemma32BatchSpec w True).pre x args := by
  intro h c hx
  simp only [lemma32BatchSpec, Assn.iSup_apply] at hx ⊢
  obtain ⟨bh, uPtr, scrPtr, χ', hpost⟩ := hx
  simp only [mul_assoc] at hpost
  obtain ⟨⟨hargs, _, h0, _⟩, hbody⟩ := Assn.pure_mul_apply.mp hpost
  obtain ⟨_, rfl⟩ := h0 trivial
  refine ⟨bh, uPtr, scrPtr, ?_⟩
  simp only [mul_assoc]
  exact Assn.pure_mul_apply.mpr
    ⟨⟨hargs, hbip, hΔ2, hΔm, hnd, hu_pos, hu_lt, hmatch, huncol, hwb⟩, hbody⟩

/-- **Abstract retry amplification for `lemma32Prog`**: given all-`ω` `Meets` and single-batch
`MeetsP` (failure probability `≤ (max n 2)⁻¹`) for `fBatch`, ONE fixed program `lemma32Prog fBatch`
achieves failure probability at most `((max n 2) ^ d)⁻¹` within `d * (batchCost + 60)` steps for
every `d ≥ 1`. -/
theorem lemma32Prog_meetsP {w : ℕ} {p : Program} {f fBatch : ℕ}
    {batchCost : ℕ → ℕ → ℕ → ℕ}
    (hw : 256 < 2 ^ w)
    (hp : p.procs[f]? = some (lemma32Prog fBatch))
    (hAll : Meets w p fBatch ((lemma32BatchSpec w True).withCost fun x _ =>
      batchCost x.cfg.n x.cfg.m x.cfg.Δ))
    (hGood : MeetsP w p fBatch
      ((lemma32BatchSpec w False).withCost fun x _ => batchCost x.cfg.n x.cfg.m x.cfg.Δ)
      (fun x _ => ((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹))
    (d : ℕ) (hd : 1 ≤ d) :
    MeetsP w p f
      ((Sec3Top.lemma32Spec lemma32Cfg w).withCost fun x _ =>
        d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60))
      (fun x _ => (((max x.cfg.n 2 : ℕ) : ENNReal) ^ d)⁻¹) := by
  refine ⟨lemma32Prog fBatch, hp, fun x args => ?_⟩
  have hw1 : 1 < 2 ^ w := by omega
  let B : ℕ := batchCost x.cfg.n x.cfg.m x.cfg.Δ + 59
  let Q : Outcome → Regs → Assn :=
    fun o _ => ((Sec3Top.lemma32Spec lemma32Cfg w).withCost fun x _ =>
      d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60)).post x args o.value
  let Qloop : Outcome → Regs → Assn :=
    outcomePost (fun _ => ⌜False⌝) fun u => Q (.returned u)
  let body : Stmt :=
    .seq (.call 4 fBatch [.reg 0, .reg 1, .reg 2, .reg 3])
      (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
  -- Pull out the static pure preconditions of `x` and `args` first
  let StaticP : Prop :=
    ∃ bh uPtr scrPtr,
      args = [bh, uPtr, x.uList.length, scrPtr] ∧
      x.G.toSimpleGraph.IsBipartite ∧
      2 ≤ x.cfg.Δ ∧ x.cfg.Δ ≤ x.cfg.m ∧
      x.uList.Nodup ∧ 0 < x.uList.length ∧ (∀ e ∈ x.uList, e < x.cfg.m) ∧
      x.G.IsMatching (Sec3Top.edgeFinsetOfList x.cfg.m x.uList) ∧
      (∀ e ∈ Sec3Top.edgeFinsetOfList x.cfg.m x.uList, x.χ e = none) ∧
      lemma32ParWordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w
  refine TriP.mono_pre
    (P := fun ρ => ⌜StaticP⌝ *
      (⌜ρ = argRegs args⌝ *
        ((Sec3Top.lemma32Spec lemma32Cfg w).withCost fun x _ =>
          d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60)).pre x args))
    ?_ (fun ρ h c hx => by
      obtain ⟨hρ, hrest⟩ := Assn.pure_mul_apply.mp hx
      obtain ⟨h_s, h_c, c_s, c_c, hd_sc, rfl, rfl, hs', hc'⟩ := hrest
      have hStat : StaticP := by
        simp only [Sec3Top.lemma32Spec, Assn.iSup_apply] at hs'
        obtain ⟨bh, uPtr, scrPtr, hpre_m⟩ := hs'
        simp only [mul_assoc] at hpre_m
        obtain ⟨hfacts, _⟩ := Assn.pure_mul_apply.mp hpre_m
        exact ⟨bh, uPtr, scrPtr, hfacts⟩
      exact Assn.pure_mul_apply.mpr ⟨hStat, Assn.pure_mul_apply.mpr ⟨hρ, h_s, h_c, c_s, c_c, hd_sc, rfl, rfl, hs', hc'⟩⟩)
  refine TriP.pure_pre fun ⟨bh, uPtr, scrPtr, hargs, hbip, hΔ2, hΔm, hnd, hu_pos, hu_lt,
      hmatch, huncol, hwb⟩ => ?_
  -- Loop invariant `I b ρ`: `b` batches of credit `B` remaining, registers `args` (with any `ok` in reg 4)
  let I : ℕ → Regs → Assn := fun b ρ =>
    ⨆ (ok : ℕ),
      ⌜ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok]⌝ *
      $ (b * B : ℤ) *
      (lemma32BatchSpec w True).pre x args
  -- Common post-call conditional helper for `if ok == 1 { return 0 } else { nop }`
  have hCondDet : ∀ (ρ : Regs) (b ok : ℕ),
      Tri w p
        (fun ρ' => ⌜ρ' = Function.update ρ 4 ok⌝ *
          ⌜ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ρ 4]⌝ *
          $ ((b * B + 40 : ℕ) : ℤ) *
          (lemma32BatchSpec w True).post x args ok)
        (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
        (outcomePost (I b) fun u => Q (.returned u)) := by
    intro ρ b ok st ω h_c hf_c c_c hpre_c hd_c hin_c hok_c hw_c
    simp only [mul_assoc] at hpre_c
    obtain ⟨hρ_c, hpre_c1⟩ := Assn.pure_mul_apply.mp hpre_c
    obtain ⟨hρ_form, hpre_c2⟩ := Assn.pure_mul_apply.mp hpre_c1
    have hpost_c := Assn.credits_mul_apply.mp hpre_c2
    have hreg4 : st.regs 4 = ok := by simp [hρ_c]
    have hok_w : ok < 2 ^ w := hreg4 ▸ hw_c.1 4
    have htest_eq : Expr.eval w st (.bin .eq (.reg 4) (.const 1)) =
        some (if ok = 1 then 1 else 0) := by
      by_cases hok1 : ok = 1 <;> simp [Expr.eval, BinOp.eval, hreg4, hw1, hok1, show 0 < 2 ^ w by omega]
    have hρ_upd : Function.update ρ 4 ok = argRegs [bh, uPtr, x.uList.length, scrPtr, ok] := by
      funext i
      by_cases hi : i = 4
      · subst hi; simp [argRegs]
      · rw [Function.update_of_ne hi, hρ_form]
        clear hρ_form
        rcases i with _ | _ | _ | _ | _ | i' <;> simp_all [argRegs]
    -- Unpack `ok = 0 ∨ ok = 1`
    have hok01 : ok = 0 ∨ ok = 1 := by
      have hcopy := hpost_c
      simp only [lemma32BatchSpec, Assn.iSup_apply] at hcopy
      obtain ⟨_, _, _, _, hp_m⟩ := hcopy
      simp only [mul_assoc] at hp_m
      exact (Assn.pure_mul_apply.mp hp_m).1.2.1
    rcases hok01 with rfl | rfl
    · -- `ok = 0`: test is `0`, run `.nop`, continue loop with `I b`!
      have htest0 : Expr.eval w st (.bin .eq (.reg 4) (.const 1)) = some 0 := by
        simpa using htest_eq
      have hrun_cond : Runs w p ω (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
          st .normal st (Expr.size (.bin .eq (.reg 4) (.const 1)) + 1 + 1) :=
        runs_cond_iff.mpr ⟨0, 1, htest0, by simp only [↓reduceIte, runs_nop_iff, and_self], rfl⟩
      have hesz : Expr.size (.bin .eq (.reg 4) (.const 1)) = 3 := rfl
      refine ⟨.normal, st, Expr.size (.bin .eq (.reg 4) (.const 1)) + 1 + 1, h_c,
        c_c - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 1 + 1 : ℕ),
        hrun_cond, ?_, hd_c, hin_c, hok_c, by omega⟩
      refine ⟨h_c, Heap.empty, c_c - 40, 40 - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 1 + 1 : ℕ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_,
        by change 0 ≤ _; rw [hesz]; omega⟩
      simp only [outcomePost, I, Assn.iSup_apply]
      refine ⟨0, Assn.pure_credits_apply.mpr ⟨by rw [hρ_c, hρ_upd], ?_⟩⟩
      have hsub : c_c - 40 - (b * B : ℤ) = c_c - ((b * B + 40 : ℕ) : ℤ) := by push_cast; omega
      rw [hsub]
      exact batchPost_ret0_le_pre hbip hΔ2 hΔm hnd hu_pos hu_lt hmatch huncol hwb h_c _ hpost_c
    · -- `ok = 1`: test is `1`, run `.ret (.const 0)`, return `0` with `Q (.returned 0)`!
      have htest1 : Expr.eval w st (.bin .eq (.reg 4) (.const 1)) = some 1 := by
        simpa using htest_eq
      have hret0 : Runs w p ω (.ret (.const 0)) st (.returned 0) st 2 :=
        runs_ret_iff.mpr ⟨0, by simp [Expr.eval, show 0 < 2 ^ w by omega], rfl, rfl, rfl⟩
      have hrun_cond : Runs w p ω (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
          st (.returned 0) st (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1) :=
        runs_cond_iff.mpr ⟨1, 2, htest1, by simpa using hret0, rfl⟩
      have hesz : Expr.size (.bin .eq (.reg 4) (.const 1)) = 3 := rfl
      refine ⟨.returned 0, st, Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1, h_c,
        c_c - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1 : ℕ),
        hrun_cond, ?_, hd_c, hin_c, hok_c, by omega⟩
      refine ⟨h_c, Heap.empty, c_c - ((b * B + 40 : ℕ) : ℤ),
        ((b * B + 40 : ℕ) : ℤ) - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1 : ℕ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_,
        by change 0 ≤ _; rw [hesz]; omega⟩
      simp only [outcomePost, Q, Spec.withCost]
      exact batchPost_ret1_le_lemma32Post h_c _ hpost_c
  have hCondGood : ∀ (ρ : Regs) (b ok : ℕ),
      Tri w p
        (fun ρ' => ⌜ρ' = Function.update ρ 4 ok⌝ *
          $ ((b * B + 40 : ℕ) : ℤ) *
          (lemma32BatchSpec w False).post x args ok)
        (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
        (outcomePost (fun _ => ⌜False⌝) fun u => Q (.returned u)) := by
    intro ρ b ok st ω h_c hf_c c_c hpre_c hd_c hin_c hok_c hw_c
    obtain ⟨hρ_c, hpost_c⟩ := Assn.pure_credits_apply.mp hpre_c
    have hok1 : ok = 1 := by
      have hcopy := hpost_c
      simp only [lemma32BatchSpec, Assn.iSup_apply] at hcopy
      obtain ⟨_, _, _, _, hp_m⟩ := hcopy
      simp only [mul_assoc] at hp_m
      have ⟨_, h01, h0, _⟩ := (Assn.pure_mul_apply.mp hp_m).1
      rcases h01 with rfl | rfl
      · exact False.elim (h0 rfl).1
      · rfl
    subst hok1
    have hreg4 : st.regs 4 = 1 := by simp [hρ_c]
    have htest1 : Expr.eval w st (.bin .eq (.reg 4) (.const 1)) = some 1 := by
      simp [Expr.eval, BinOp.eval, hreg4, hw1]
    have hret0 : Runs w p ω (.ret (.const 0)) st (.returned 0) st 2 :=
      runs_ret_iff.mpr ⟨0, by simp [Expr.eval, show 0 < 2 ^ w by omega], rfl, rfl, rfl⟩
    have hrun_cond : Runs w p ω (.cond (.bin .eq (.reg 4) (.const 1)) (.ret (.const 0)) .nop)
        st (.returned 0) st (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1) :=
      runs_cond_iff.mpr ⟨1, 2, htest1, by simpa using hret0, rfl⟩
    have hesz : Expr.size (.bin .eq (.reg 4) (.const 1)) = 3 := rfl
    refine ⟨.returned 0, st, Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1, h_c,
      c_c - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1 : ℕ),
      hrun_cond, ?_, hd_c, hin_c, hok_c, by omega⟩
    refine ⟨h_c, Heap.empty, c_c - ((b * B + 40 : ℕ) : ℤ),
      ((b * B + 40 : ℕ) : ℤ) - (Expr.size (.bin .eq (.reg 4) (.const 1)) + 2 + 1 : ℕ),
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_,
      by change 0 ≤ _; rw [hesz]; omega⟩
    simp only [outcomePost, Q, Spec.withCost]
    exact batchPost_ret1_le_lemma32Post h_c _ hpost_c
  -- Apply `TriP.loop_retry` to `.loop (.const 1) body`!
  have hLoop : TriP w p (I d) (.loop (.const 1) body) Qloop
      ((((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) ^ d) := by
    refine TriP.loop_retry I (Q := Qloop) (p_fail := ((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) ?_ d
    intro b ρ
    refine ⟨1, fun st _ _ _ _ _ => by simp [Expr.eval, hw1], fun h => by omega, fun _ => ?_⟩
    -- Extract `ok0` so `ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok0]`
    have hPreEq : ∀ P_in : Assn,
        (fun ρ' => ⌜ρ' = ρ⌝ * $ (-((Expr.const 1).size + 1 : ℤ)) * I (b + 1) ρ) =
        (fun ρ' => ⨆ (ok0 : ℕ), ⌜ρ' = ρ ∧ ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok0]⌝ *
          $ (((b + 1) * B - 2 : ℕ) : ℤ) * (lemma32BatchSpec w True).pre x args) := by
      intro _; funext ρ' h_x c_x
      have hes : (Expr.const 1).size = 1 := rfl
      have hB2 : 2 ≤ (b + 1) * B := by
        have : 59 ≤ B := by dsimp only [B]; omega
        nlinarith
      simp only [I, Assn.iSup_apply]
      apply propext
      constructor
      · intro hx
        obtain ⟨hρ', hx2⟩ := Assn.pure_credits_apply.mp hx
        simp only [Assn.iSup_apply] at hx2
        obtain ⟨ok0, hok0⟩ := hx2
        obtain ⟨hρform, hbody⟩ := Assn.pure_credits_apply.mp hok0
        refine ⟨ok0, Assn.pure_credits_apply.mpr ⟨⟨hρ', hρform⟩, ?_⟩⟩
        have hce : c_x - (((b + 1) * B - 2 : ℕ) : ℤ) =
            c_x - -((Expr.const 1).size + 1 : ℤ) - ((b + 1 : ℕ) : ℤ) * (B : ℤ) := by
          rw [hes]; push_cast [hB2]; omega
        rw [hce]; exact hbody
      · rintro ⟨ok0, hok0⟩
        obtain ⟨⟨hρ', hρform⟩, hbody⟩ := Assn.pure_credits_apply.mp hok0
        refine Assn.pure_credits_apply.mpr ⟨hρ', ?_⟩
        simp only [Assn.iSup_apply]
        refine ⟨ok0, Assn.pure_credits_apply.mpr ⟨hρform, ?_⟩⟩
        have hce : c_x - -((Expr.const 1).size + 1 : ℤ) - ((b + 1 : ℕ) : ℤ) * (B : ℤ) =
            c_x - (((b + 1) * B - 2 : ℕ) : ℤ) := by
          rw [hes]; push_cast [hB2]; omega
        rw [hce]; exact hbody
    -- Helper: `EvalsArgs` for `[.reg 0, .reg 1, .reg 2, .reg 3]`
    have hEvArgs : ∀ (ok0 : ℕ) (H : Assn),
        ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok0] →
        EvalsArgs w ρ H [.reg 0, .reg 1, .reg 2, .reg 3] args := by
      intro ok0 H hρform st_e _ _ hρ_e _ _
      have h0 : st_e.regs 0 = bh := by simp [hρ_e, hρform, argRegs]
      have h1 : st_e.regs 1 = uPtr := by simp [hρ_e, hρform, argRegs]
      have h2 : st_e.regs 2 = x.uList.length := by simp [hρ_e, hρform, argRegs]
      have h3 : st_e.regs 3 = scrPtr := by simp [hρ_e, hρform, argRegs]
      simp [evalArgs, Expr.eval, hargs, h0, h1, h2, h3]
    constructor
    · -- (A) Deterministic `Tri` branch via `hAll`
      rw [hPreEq 1]
      refine Tri.exists_pre fun ok0 => ?_
      refine Tri.mono_pre (P := fun ρ' =>
        ⌜ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok0]⌝ *
        (⌜ρ' = ρ⌝ * $ (((b + 1) * B - 2 : ℕ) : ℤ) * (lemma32BatchSpec w True).pre x args))
        ?_ (fun ρ' h_x c_x hx => by
          obtain ⟨⟨hρ', hρf⟩, hbd⟩ := Assn.pure_credits_apply.mp hx
          exact Assn.pure_mul_apply.mpr ⟨hρf, Assn.pure_credits_apply.mpr ⟨hρ', hbd⟩⟩)
      refine Tri.pure_pre fun hρf => ?_
      have hCallDet : Tri w p
          (fun ρ' => ⌜ρ' = ρ⌝ * $ ((b * B + 50 : ℕ) : ℤ) *
            (((lemma32BatchSpec w True).withCost fun x _ => batchCost x.cfg.n x.cfg.m x.cfg.Δ).pre x args * 1))
          (.call 4 fBatch [.reg 0, .reg 1, .reg 2, .reg 3])
          (fun o ρ' => ⨆ ok, ⌜o = .normal ∧ ρ' = Function.update ρ 4 ok⌝ *
            $ (((b * B + 50 : ℕ) : ℤ) - (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 1 : ℕ)) *
            (((lemma32BatchSpec w True).withCost fun x _ => batchCost x.cfg.n x.cfg.m x.cfg.Δ).post x args ok * 1)) :=
        Tri.call hAll (hEvArgs ok0 _ hρf)
      have hAsz : argsSize [.reg 0, .reg 1, .reg 2, .reg 3] = 4 := rfl
      have hSeqDet := Tri.seq_normal
        (R := fun ρ' => ⨆ ok, ⌜ρ' = Function.update ρ 4 ok⌝ *
          ⌜ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ρ 4]⌝ *
          $ ((b * B + 45 : ℕ) : ℤ) *
          (lemma32BatchSpec w True).post x args ok)
        (hCallDet.mono_post fun o ρ' => by
          cases o with
          | normal =>
            intro h_x c_x hx
            simp only [Assn.iSup_apply] at hx
            obtain ⟨ok, hok⟩ := hx
            obtain ⟨⟨_, hρu⟩, hrest⟩ := Assn.pure_credits_apply.mp hok
            rw [mul_one] at hrest
            rw [Assn.pure_mul_apply]
            refine ⟨rfl, ?_⟩
            simp only [Assn.iSup_apply, mul_assoc]
            have hρ4 : ρ 4 = ok0 := by simp [hρf, argRegs]
            refine ⟨ok, Assn.pure_mul_apply.mpr ⟨hρu, Assn.pure_mul_apply.mpr ⟨by rw [hρ4]; exact hρf, ?_⟩⟩⟩
            refine Assn.credits_mul_apply.mpr ?_
            have hce : c_x - ((b * B + 45 : ℕ) : ℤ) =
                c_x - (((b * B + 50 : ℕ) : ℤ) - (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 1 : ℕ)) := by
              rw [hAsz]; push_cast; omega
            rw [hce]; exact hrest
          | returned _ =>
            refine iSup_le fun ok h_x c_x hx => ?_
            obtain ⟨⟨habs, _⟩, _⟩ := Assn.pure_credits_apply.mp hx
            cases habs)
        (Tri.exists_pre fun ok =>
          (hCondDet ρ b ok).gc_pre.mono_pre fun ρ' h_x c_x hx => by
            simp only [mul_assoc] at hx
            obtain ⟨hρu, h1⟩ := Assn.pure_mul_apply.mp hx
            obtain ⟨hρfm, h2⟩ := Assn.pure_mul_apply.mp h1
            have hrest := Assn.credits_mul_apply.mp h2
            refine ⟨h_x, Heap.empty, c_x - 5, 5, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
              by omega, ?_, by change 0 ≤ (5 : ℤ); omega⟩
            simp only [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨hρu, Assn.pure_mul_apply.mpr ⟨hρfm, Assn.credits_mul_apply.mpr ?_⟩⟩
            have : c_x - 5 - ((b * B + 40 : ℕ) : ℤ) = c_x - ((b * B + 45 : ℕ) : ℤ) := by push_cast; omega
            rw [this]; exact hrest)
      refine hSeqDet.gc_pre.mono_pre fun ρ' h_x c_x hx => ?_
      obtain ⟨rfl, hpre_b⟩ := Assn.pure_credits_apply.mp hx
      have hBdef : B = batchCost x.cfg.n x.cfg.m x.cfg.Δ + 59 := rfl
      have hcred_eq : ((b + 1) * B - 2 : ℕ) = 1 + (b * B + 50) + batchCost x.cfg.n x.cfg.m x.cfg.Δ + 6 := by
        rw [Nat.add_mul, Nat.one_mul, hBdef]; omega
      refine ⟨h_x, Heap.empty, c_x - 6, 6, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
        by omega, ?_, by change 0 ≤ (6 : ℤ); omega⟩
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨rfl, ?_⟩
      rw [mul_one]
      refine ⟨h_x, Heap.empty, c_x - 6 - 1 - ((b * B + 50 : ℕ) : ℤ) - (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ),
        (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_, rfl, rfl⟩
      have hce : c_x - 6 - 1 - ((b * B + 50 : ℕ) : ℤ) - (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ) =
          c_x - (((b + 1) * B - 2 : ℕ) : ℤ) := by
        rw [hcred_eq]; push_cast; omega
      rw [hce]; exact hpre_b
    · -- (B) Probabilistic `TriP` branch via `hGood`
      rw [hPreEq 1]
      refine TriP.exists_pre fun ok0 => ?_
      refine TriP.mono_pre (P := fun ρ' =>
        ⌜ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, ok0]⌝ *
        (⌜ρ' = ρ⌝ * $ (((b + 1) * B - 2 : ℕ) : ℤ) * (lemma32BatchSpec w True).pre x args))
        ?_ (fun ρ' h_x c_x hx => by
          obtain ⟨⟨hρ', hρf⟩, hbd⟩ := Assn.pure_credits_apply.mp hx
          exact Assn.pure_mul_apply.mpr ⟨hρf, Assn.pure_credits_apply.mpr ⟨hρ', hbd⟩⟩)
      refine TriP.pure_pre fun hρf => ?_
      have hCallGood : TriP w p
          (fun ρ' => ⌜ρ' = ρ⌝ * $ ((b * B + 50 : ℕ) : ℤ) *
            (((lemma32BatchSpec w False).withCost fun x _ => batchCost x.cfg.n x.cfg.m x.cfg.Δ).pre x args * 1))
          (.call 4 fBatch [.reg 0, .reg 1, .reg 2, .reg 3])
          (fun o ρ' => ⨆ ok, ⌜o = .normal ∧ ρ' = Function.update ρ 4 ok⌝ *
            $ (((b * B + 50 : ℕ) : ℤ) - (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 1 : ℕ)) *
            (((lemma32BatchSpec w False).withCost fun x _ => batchCost x.cfg.n x.cfg.m x.cfg.Δ).post x args ok * 1))
          (((max x.cfg.n 2 : ℕ) : ENNReal)⁻¹) :=
        TriP.call hGood (hEvArgs ok0 _ hρf)
      have hAsz : argsSize [.reg 0, .reg 1, .reg 2, .reg 3] = 4 := rfl
      have hSeqGood := TriP.seq_normal
        (R := fun ρ' => ⨆ ok, ⌜ρ' = Function.update ρ 4 ok⌝ *
          $ ((b * B + 45 : ℕ) : ℤ) *
          (lemma32BatchSpec w False).post x args ok)
        (hCallGood.mono_post fun o ρ' => by
          cases o with
          | normal =>
            intro h_x c_x hx
            simp only [Assn.iSup_apply] at hx
            obtain ⟨ok, hok⟩ := hx
            obtain ⟨⟨_, hρu⟩, hrest⟩ := Assn.pure_credits_apply.mp hok
            rw [mul_one] at hrest
            rw [Assn.pure_mul_apply]
            refine ⟨rfl, ?_⟩
            simp only [Assn.iSup_apply]
            refine ⟨ok, Assn.pure_credits_apply.mpr ⟨hρu, ?_⟩⟩
            have hce : c_x - ((b * B + 45 : ℕ) : ℤ) =
                c_x - (((b * B + 50 : ℕ) : ℤ) - (argsSize [.reg 0, .reg 1, .reg 2, .reg 3] + 1 : ℕ)) := by
              rw [hAsz]; push_cast; omega
            rw [hce]; exact hrest
          | returned _ =>
            refine iSup_le fun ok h_x c_x hx => ?_
            obtain ⟨⟨habs, _⟩, _⟩ := Assn.pure_credits_apply.mp hx
            cases habs)
        (TriP.exists_pre fun ok =>
          (TriP.of_tri (hCondGood ρ b ok)).gc_pre.mono_pre fun ρ' h_x c_x hx => by
            obtain ⟨hρu, hrest⟩ := Assn.pure_credits_apply.mp hx
            refine ⟨h_x, Heap.empty, c_x - 5, 5, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
              by omega, Assn.pure_credits_apply.mpr ⟨hρu, by
                have : c_x - 5 - ((b * B + 40 : ℕ) : ℤ) = c_x - ((b * B + 45 : ℕ) : ℤ) := by push_cast; omega
                rw [this]; exact hrest⟩, by change 0 ≤ (5 : ℤ); omega⟩)
      rw [add_zero] at hSeqGood
      refine hSeqGood.gc_pre.mono_pre fun ρ' h_x c_x hx => ?_
      obtain ⟨rfl, hpre_b⟩ := Assn.pure_credits_apply.mp hx
      have hBdef : B = batchCost x.cfg.n x.cfg.m x.cfg.Δ + 59 := rfl
      have hcred_eq : ((b + 1) * B - 2 : ℕ) = 1 + (b * B + 50) + batchCost x.cfg.n x.cfg.m x.cfg.Δ + 6 := by
        rw [Nat.add_mul, Nat.one_mul, hBdef]; omega
      refine ⟨h_x, Heap.empty, c_x - 6, 6, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
        by omega, ?_, by change 0 ≤ (6 : ℤ); omega⟩
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨rfl, ?_⟩
      rw [mul_one]
      refine ⟨h_x, Heap.empty, c_x - 6 - 1 - ((b * B + 50 : ℕ) : ℤ) - (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ),
        (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ),
        Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by omega, ?_, rfl, rfl⟩
      have hce : c_x - 6 - 1 - ((b * B + 50 : ℕ) : ℤ) - (batchCost x.cfg.n x.cfg.m x.cfg.Δ : ℤ) =
          c_x - (((b + 1) * B - 2 : ℕ) : ℤ) := by
        rw [hcred_eq]; push_cast; omega
      rw [hce]; exact hpre_b
  -- Compose `hLoop` with the unreachable trailing `.ret (.const 0)`!
  unfold lemma32Prog
  have hSeq := TriP.seq (t := .ret (.const 0)) hLoop
    (TriP.pure_pre (P := fun _ => 1) (Q := Q) (δ := 0) False.elim |>.mono_pre fun _ => by
      simp [Qloop])
    (fun v ρ => by simp only [Qloop, outcomePost]; exact Assn.le_mul_gc _)
  rw [add_zero, ← ENNReal.inv_pow] at hSeq
  refine hSeq.gc_pre.mono_pre fun ρ h_x c_x hx => ?_
  obtain ⟨hρ, hrest⟩ := Assn.pure_mul_apply.mp hx
  obtain ⟨h_s, h_c, c_s, c_c, _, rfl, rfl, hs', ⟨rfl, hcc⟩⟩ := hrest
  rw [Heap.union_empty]
  have hextra : d * B + 1 ≤ d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60) := by
    have : d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60) = d * B + d := by dsimp only [B]; ring
    omega
  refine ⟨h_s, Heap.empty, c_s + (d * B + 1 : ℕ),
    (d * (batchCost x.cfg.n x.cfg.m x.cfg.Δ + 60) : ℕ) - (d * B + 1 : ℕ),
    Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by dsimp only at hcc; omega, ?_,
    by change 0 ≤ _; omega⟩
  refine Assn.credits_mul_apply.mpr ?_
  simp only [I, Assn.iSup_apply]
  have hρ0 : ρ = argRegs [bh, uPtr, x.uList.length, scrPtr, 0] := by
    funext i
    simp only [hρ, hargs, argRegs]
    rcases i with _ | _ | _ | _ | _ | i' <;> rfl
  refine ⟨0, Assn.pure_credits_apply.mpr ⟨hρ0, ?_⟩⟩
  have hce : c_s + ((d * B + 1 : ℕ) : ℤ) - 1 - (d : ℤ) * (B : ℤ) = c_s := by push_cast; omega
  rw [hce]
  exact hs'

/-! ### 4. Complete module bundle (`lemma32Mod`, `lemma32AllMods`) and main theorem -/

/-- Complete top-down Lemma 3.2 module (`lemma32Prog` followed by `lemma32CoreMod`). -/
def lemma32Mod : Module String :=
  ⟨("lemma32Prog", fun idx => lemma32Prog (idx "lemma32Batch")) :: lemma32CoreMod.procs⟩

theorem lemma32Mod_names_nodup : (lemma32Mod.procs.map Prod.fst).Nodup :=
  nodup_of_check (by decide)

/-- Combined module list placing `lemma32Mod` above `sec3DSMods` (`bipColorMod`, `pathUFForMod`,
`pathUFCoreMod`, `vsetsMod`, `idxSetMod`, `colorCountMod`). -/
def lemma32AllMods : List (Module String) :=
  lemma32Mod :: sec3DSMods

theorem lemma32AllMods_nodup : (linkNames lemma32AllMods).Nodup := by
  have hsplit : linkNames lemma32AllMods = (lemma32Mod.procs.map Prod.fst) ++ linkNames sec3DSMods := by
    simp [lemma32AllMods, linkNames, linkProcs]
  rw [hsplit, List.nodup_append]
  refine ⟨lemma32Mod_names_nodup, sec3DSMods_nodup, ?_⟩
  have hdisj : ((lemma32Mod.procs.map Prod.fst).all fun a => !((linkNames sec3DSMods).contains a)) = true := by
    decide
  intro a ha b hb hab
  subst hab
  have h1 := (List.all_eq_true.mp hdisj) a ha
  have h2 : (linkNames sec3DSMods).contains a = true := List.contains_iff_mem.mpr hb
  rw [h2] at h1
  exact Bool.noConfusion h1

private theorem linkIndex_lemma32AllMods_eq (s : String) :
    linkIndex lemma32AllMods s =
      if s ∈ lemma32Mod.procs.map Prod.fst then (lemma32Mod.procs.map Prod.fst).idxOf s
      else 47 + linkIndex sec3DSMods s := by
  have hsplit : linkNames lemma32AllMods = (lemma32Mod.procs.map Prod.fst) ++ linkNames sec3DSMods := by
    simp [lemma32AllMods, linkNames, linkProcs]
  have hlen : (lemma32Mod.procs.map Prod.fst).length = 47 := rfl
  unfold linkIndex
  rw [hsplit]
  split_ifs with h
  · exact List.idxOf_append_of_mem h
  · rw [List.idxOf_append_of_notMem h, hlen]

/-- Fast non-recursive index function on `lemma32Mod` using its 47-element name list directly
(returns `47` for any external `sec3DSMods` procedure, which is strictly above `0..46`). -/
private def fastIdx32 (s : String) : ℕ :=
  (lemma32Mod.procs.map Prod.fst).idxOf s

private theorem fastIdx32_le_linkIndex (s : String) :
    fastIdx32 s ≤ linkIndex lemma32AllMods s := by
  rw [linkIndex_lemma32AllMods_eq]
  unfold fastIdx32
  split_ifs with h
  · exact le_rfl
  · have hlen : (lemma32Mod.procs.map Prod.fst).length = 47 := rfl
    have := List.idxOf_le_length (l := lemma32Mod.procs.map Prod.fst) (a := s)
    omega

private theorem fastIdx32_eq_of_mem {s : String} (h : s ∈ lemma32Mod.procs.map Prod.fst) :
    fastIdx32 s = linkIndex lemma32AllMods s := by
  rw [linkIndex_lemma32AllMods_eq]; simp [h, fastIdx32]

private theorem calls_false_of_noCalls {s : Stmt} (h : stmtNoCalls s = true) {j : ℕ}
    (hj : s.Calls j) : False := by
  have := stmtCallsStrictlyAbove_sound (i := j) (stmtCallsStrictlyAbove_of_noCalls h) j hj
  omega

theorem lemma32AllMods_isNonRecursive : (link lemma32AllMods).IsNonRecursive := by
  refine link_isNonRecursive lemma32AllMods_nodup ?_
  intro m hm
  simp only [lemma32AllMods, sec3DSMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  have hshift_ds : ∀ {nm : String}, nm ∈ linkNames sec3DSMods →
      linkIndex lemma32AllMods nm = 47 + linkIndex sec3DSMods nm := by
    intro nm hnm
    have hsplit : linkNames lemma32AllMods = (lemma32Mod.procs.map Prod.fst) ++ linkNames sec3DSMods := by
      simp [lemma32AllMods, linkNames, linkProcs]
    have hnd := lemma32AllMods_nodup
    rw [hsplit, List.nodup_append] at hnd
    have hnot : nm ∉ lemma32Mod.procs.map Prod.fst := fun h => hnd.2.2 nm h nm hnm rfl
    rw [linkIndex_lemma32AllMods_eq]; simp [hnot]
  have hds_proc : ∀ (s : String) (b : (String → ℕ) → Stmt),
      (∃ m' ∈ sec3DSMods, (s, b) ∈ m'.procs) →
      (∀ idx₁ idx₂ : String → ℕ, (∀ nm, nm ∈ linkNames sec3DSMods → idx₂ nm = 47 + idx₁ nm) →
        ∀ j₂, (b idx₂).Calls j₂ → ∃ j₁, (b idx₁).Calls j₁ ∧ j₂ = 47 + j₁) →
      ∀ j, (b (linkIndex lemma32AllMods)).Calls j → linkIndex lemma32AllMods s < j := by
    intro s b ⟨m', hm', hq'⟩ hsh j hj
    have hs_mem : s ∈ linkNames sec3DSMods := by
      simp only [linkNames, linkProcs, List.mem_map, List.mem_flatMap]
      exact ⟨(s, b), ⟨m', hm', hq'⟩, rfl⟩
    obtain ⟨j₁, hj₁, rfl⟩ := hsh (linkIndex sec3DSMods) (linkIndex lemma32AllMods)
      (fun nm hnm => hshift_ds hnm) j hj
    rw [hshift_ds hs_mem]
    have hnr := sec3DSMods_isNonRecursive
    have hplaced := link_placed sec3DSMods_nodup hm'
    have hp_ds : (link sec3DSMods).procs[linkIndex sec3DSMods s]? = some (b (linkIndex sec3DSMods)) :=
      hplaced.get hq'
    have hlt := hnr (linkIndex sec3DSMods s) (b (linkIndex sec3DSMods)) hp_ds j₁ hj₁
    omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- `lemma32Mod`: each proc checked against `fastIdx32` (47-element list!)
    intro q hq j hj
    have hmem_name : q.1 ∈ lemma32Mod.procs.map Prod.fst := List.mem_map.mpr ⟨q, hq, rfl⟩
    rw [← fastIdx32_eq_of_mem hmem_name]
    simp only [lemma32Mod, lemma32CoreMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (have h1 : ∀ nm, fastIdx32 nm ≤ linkIndex lemma32AllMods nm := fastIdx32_le_linkIndex
         revert hj
         simp only [Stmt.Calls, forRange, forUp, lemma32Prog, lemma32Batch, lemma32BatchTail, lemma32ParPrep,
           lemma32ParPrepAB, lemma32ParWriteHdr, lemma32ParInitSlots, lemma32RunInterleaved,
           lemma32AdvanceCopy, lemma32StepWhile, lemma32DrawEdge, lemma32StepForSetup,
           lemma32StepFor, lemma32ParCleanup, lemma32ParWriteWinner, lemma32ParFreeCopies,
           lemma32ParTeardown, alg1ForViewSetup, alg1ForViewPrep, alg1ForViewInitUF,
           alg1ForViewStep, alg1ForViewWriteBack, alg1ForViewClear, alg1WhileStep,
           alg1WhileCasePaths, alg1WhileCasePathV, alg1WhileFinishPaths, alg1ZeroBothBufs,
           alg1WhileCheckHit, alg1CommitFlip, alg1WhileCaseDirect, bipViewTraversePath,
           bipViewFlipBuf, alg1ClearCopyState, or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro hj; subst hj; refine lt_of_lt_of_le (by decide) (h1 _)))
  · -- `bipColorMod`
    intro q hq j hj
    have hq0 := hq
    simp only [bipColorMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (refine hds_proc _ _ ⟨bipColorMod, by simp [sec3DSMods], hq0⟩ ?_ j hj
         intro idx₁ idx₂ hsh j₂ hj₂
         revert hj₂
         simp only [Stmt.Calls, forRange, forUp, bipViewsCommitWinner, bipViewsDiscardRange, bipViewsInitAll,
           bipViewCommit, bipViewCommitPass1, bipViewCommitPass2, bipViewDiscard, bipViewMissingColor,
           bipViewScanCur, bipViewScanFreed, bipViewAdvCur, bipViewSetColor, bipViewUncolor,
           bipViewColor, bipViewEdgeOfColor, bipViewGetColor, bipBaseClear, bipBaseInit,
           bipBaseTouchAll, bipBaseTouchVert, bipBaseSetColor, bipBaseColor, bipBaseUncolor,
           bipBaseTwoLeastCommon, bipBaseMissingColor, or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro heq; subst heq; refine ⟨idx₁ _, by simp, hsh _ (by decide)⟩))
  · -- `pathUFForMod`
    intro q hq j hj
    have hq0 := hq
    simp only [pathUFForMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (refine hds_proc _ _ ⟨pathUFForMod, by simp [sec3DSMods], hq0⟩ ?_ j hj
         intro idx₁ idx₂ hsh j₂ hj₂
         revert hj₂
         simp only [Stmt.Calls, forRange, forUp, pathUFRunForLoop, pathUFForRun, pathUFForStep, pathUFInitAB,
           pathUFReadout, pathUFAddTrackedEdge, pathUFForClear, pathUFMapVerts, or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro heq; subst heq; refine ⟨idx₁ _, by simp, hsh _ (by decide)⟩))
  · -- `pathUFCoreMod`
    intro q hq j hj
    have hq0 := hq
    simp only [pathUFCoreMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (refine hds_proc _ _ ⟨pathUFCoreMod, by simp [sec3DSMods], hq0⟩ ?_ j hj
         intro idx₁ idx₂ hsh j₂ hj₂
         revert hj₂
         simp only [Stmt.Calls, pathUFMerge, pathUFFlip, pathUFOtherEnd, pathUFIsMiss,
           or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro heq; subst heq; refine ⟨idx₁ _, by simp, hsh _ (by decide)⟩))
  · -- `vsetsMod`
    intro q hq j hj
    have hq0 := hq
    simp only [vsetsMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (refine hds_proc _ _ ⟨vsetsMod, by simp [sec3DSMods], hq0⟩ ?_ j hj
         intro idx₁ idx₂ hsh j₂ hj₂
         revert hj₂
         simp only [Stmt.Calls, vsetsTouch, vsetsInsert, vsetsDelete, vsetsMem, vsetsSize,
           vsetsAny, vsetsFillAll, vsetsClear, or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro heq; subst heq; refine ⟨idx₁ _, by simp, hsh _ (by decide)⟩))
  · -- `idxSetMod` (all leaves, zero calls!)
    intro q hq j hj
    simp only [idxSetMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact absurd hj (calls_false_of_noCalls rfl)
  · -- `colorCountMod` (only `colorCountInit` calls 4 leaves)
    intro q hq j hj
    have hq0 := hq
    simp only [colorCountMod, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd hj (calls_false_of_noCalls rfl)
      | (refine hds_proc _ _ ⟨colorCountMod, by simp [sec3DSMods], hq0⟩ ?_ j hj
         intro idx₁ idx₂ hsh j₂ hj₂
         revert hj₂
         simp only [Stmt.Calls, colorCountInit, or_false, false_or, or_imp]
         repeat' apply And.intro
         all_goals (intro heq; subst heq; refine ⟨idx₁ _, by simp, hsh _ (by decide)⟩))

/-- **Main Lemma 3.2 discharge theorem (`Vizing.Sec3Top.Lemma32MeetsP`)**:
for any program `p` placing `lemma32Mod` and `sec3DSMods`, and for EVERY word size `w : ℕ`,
the single fixed procedure `idx "lemma32Prog"` satisfies `Vizing.Sec3Top.Lemma32MeetsP lemma32Cfg w p (idx "lemma32Prog")`. -/
theorem lemma32Prog_Lemma32MeetsP {p : Program} {idx : String → ℕ}
    (hpL : lemma32Mod.Placed p idx)
    (hpB : bipColorMod.Placed p idx) (hpF : pathUFForMod.Placed p idx)
    (hpC : pathUFCoreMod.Placed p idx) (hpVS : vsetsMod.Placed p idx)
    (hpIS : idxSetMod.Placed p idx) (hpCC : colorCountMod.Placed p idx) :
    ∀ w : ℕ, Vizing.Sec3Top.Lemma32MeetsP lemma32Cfg w p (idx "lemma32Prog") := by
  intro w d hd
  have hpProg : p.procs[idx "lemma32Prog"]? = some (lemma32Prog (idx "lemma32Batch")) :=
    hpL.get (n := "lemma32Prog") (b := fun idx => lemma32Prog (idx "lemma32Batch"))
      (by simp [lemma32Mod])
  by_cases hw : 256 < 2 ^ w
  · have hpCore : lemma32CoreMod.Placed p idx :=
      fun n b hmem => hpL.get (n := n) (b := b) (List.mem_cons_of_mem _ hmem)
    have hAll := lemma32Batch_wired_meets hw hpCore hpB hpF hpC hpVS hpIS hpCC
    have hGood := lemma32Batch_wired_meetsP hw hpCore hpB hpF hpC hpVS hpIS hpCC
    have hProg := lemma32Prog_meetsP hw hpProg hAll hGood d hd
    refine ⟨lemma32Prog (idx "lemma32Batch"), hpProg, fun x args => ?_⟩
    obtain ⟨body, hpb, htri⟩ := hProg
    rw [hpProg] at hpb; cases hpb
    refine (htri x args).gc_pre.mono_pre fun ρ h c hx => ?_
    obtain ⟨hρ, hrest⟩ := Assn.pure_mul_apply.mp hx
    obtain ⟨h_s, h_c, c_s, c_c, _, rfl, rfl, hs', ⟨rfl, hcc⟩⟩ := hrest
    rw [Heap.union_empty]
    have hΔ1 : 1 ≤ x.cfg.Δ := by
      simp only [Sec3Top.lemma32Spec, Assn.iSup_apply] at hs'
      obtain ⟨_, _, _, hpm⟩ := hs'
      simp only [mul_assoc] at hpm
      have := (Assn.pure_mul_apply.mp hpm).1.2.2.1
      omega
    have hcle : d * (lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
        x.cfg.n x.cfg.m x.cfg.Δ + 60) ≤
        Sec3Top.lemma32Cost lemma32Cfg d x.cfg.n x.cfg.m x.cfg.Δ := by
      unfold Sec3Top.lemma32Cost lemma32Cfg
      dsimp only
      have h1 := batchStepCost_le_C32 x.cfg.n x.cfg.m x.cfg.Δ hΔ1
      calc d * (lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
              x.cfg.n x.cfg.m x.cfg.Δ + 60)
          ≤ d * (L32_C32 * (Nat.log 2 (max x.cfg.n 2) + 1) ^ 2 * (x.cfg.m / x.cfg.Δ + 1)) :=
            Nat.mul_le_mul_left d h1
        _ = L32_C32 * d * (Nat.log 2 (max x.cfg.n 2) + 1) ^ 2 * (x.cfg.m / x.cfg.Δ + 1) := by ring
    refine ⟨h_s, Heap.empty, c_s + (d * (lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
        x.cfg.n x.cfg.m x.cfg.Δ + 60) : ℕ),
      (Sec3Top.lemma32Cost lemma32Cfg d x.cfg.n x.cfg.m x.cfg.Δ : ℤ) -
        (d * (lemma32BatchCost L32_KPrep L32_stepCred L32_KSetup L32_KStep L32_KClean
        x.cfg.n x.cfg.m x.cfg.Δ + 60) : ℕ),
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, by dsimp only at hcc; omega, ?_,
      by change 0 ≤ _; omega⟩
    exact Assn.pure_mul_apply.mpr ⟨hρ, h_s, Heap.empty, c_s, _,
      Heap.disjoint_empty_right _, (Heap.union_empty _).symm, rfl, hs', rfl, rfl⟩
  · -- Small word size `2 ^ w ≤ 256`: precondition `wordBound < 2 ^ w` is vacuously false!
    refine ⟨lemma32Prog (idx "lemma32Batch"), hpProg, fun x args => ?_⟩
    intro st h hf c hpre _ _ _ _
    exfalso
    obtain ⟨_, hrest⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨_, _, _, _, _, _, _, hs', _⟩ := hrest
    simp only [Sec3Top.lemma32Spec, lemma32Cfg, lemma32ParWordBound, Assn.iSup_apply] at hs'
    obtain ⟨_, _, _, hpm⟩ := hs'
    simp only [mul_assoc] at hpm
    have hwb := (Assn.pure_mul_apply.mp hpm).1.2.2.2.2.2.2.2.2.2
    omega

end Sec3

end Vizing
