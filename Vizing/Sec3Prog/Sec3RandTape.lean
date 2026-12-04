module

public import Vizing.Prob.Uniform
public import Vizing.Sec3Prog.Sec3Prob
public import WordRAM.Module
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Pre-drawn random tape filling and deterministic rejection sampling (`Sec3RandTape`)

Implements the pre-drawn random tape architecture for Lemma 3.2 (`bipartite.tex`):

* `fillRandTape (tapeBase, totalWords, mask)`: draws `totalWords` words `rand() &&& mask` and
  writes them into `tapeBase[0 .. totalWords - 1]` in `O(totalWords + 1)` steps.
  - `fillRandTape_meets`: all-`ω` `Meets` specification (returns a list of `totalWords` words
    `< 2 ^ b` in `45 * totalWords + 25` steps).
  - `runs_fillRandTape`: exact operational characterization showing that for every `ω : ℕ → Bool`
    and starting bit position `pos`, `fillRandTape` writes `readWord ω (pos + i * w) b` to
    `tapeBase + i`, leaves all other memory cells untouched, and advances `pos` by
    `totalWords * w` in `22 * totalWords + 13` steps.
  - `triP_fillRandTape_seq_state_half`: bridges `call fFill(args)` evaluating to
    `[tapeBase, r * (8 * t), 2 ^ b - 1]` followed by any deterministic batch statement `s_body`
    directly to `Sec3Prob.coins_multiCopy_fail_le_three_quarters_pow`, giving a `TriP` with failure
    probability `≤ (3 / 4) ^ r`.
* `tapeDrawNext (tapeBase, pos, endPos, k, outValAddr)`: deterministically scans
  `tapeBase[pos .. endPos - 1]` for the first word `< k`, writing it to `outValAddr` and
  returning `nextPos ≤ endPos` (or returning `endPos + 1` on exhaustion) in
  `O((nextPos - pos) + 1)` steps (which telescopes to `O(endPos + 1)` across an entire copy).
* `tapeScanSeq_eq_tapeExtractSeq`: proves that iterating `tapeDrawNext` `t` times over a block
  `f : Fin (8 * t) → Fin (2 ^ b)` yields the exact same result (`some seq` or `none`) as
  `Sec3Prob.tapeExtractSeq k f t`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory
open scoped ENNReal

namespace Vizing

namespace Sec3

/-! ### 1. `fillRandTape`: pre-drawing masked random words into an array -/

/-- Fill `tapeBase[0 .. totalWords - 1]` with `totalWords` independent masked random words
`rand() &&& mask`. -/
wram_def fillRandTape (tapeBase, totalWords, mask) {
  i := 0
  while i < totalWords {
    x := rand()
    x := x &&& mask
    mem[tapeBase + i] := x
    i := i + 1
  }
  return 0
}

/-- All-`ω` specification for `fillRandTape`: writes `totalWords` words `< 2 ^ b` into
`tapeBase[0 .. totalWords - 1]`. -/
def fillRandTapeSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (tapeBase, totalWords, b) args =>
    ⌜args = [tapeBase, totalWords, 2 ^ b - 1] ∧
      b ≤ w ∧ tapeBase + totalWords < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.free tapeBase totalWords
  post := fun (tapeBase, totalWords, b) args v =>
    ⨆ xs : List ℕ,
      ⌜args = [tapeBase, totalWords, 2 ^ b - 1] ∧ v = 0 ∧
        xs.length = totalWords ∧ (∀ x ∈ xs, x < 2 ^ b)⌝ *
      Assn.list tapeBase xs

theorem fillRandTape_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillRandTape) :
    Meets w p f ((fillRandTapeSpec w).withCost fun x _ => 45 * x.2.1 + 25) := by
  sep_enter ⟨tapeBase, totalWords, b⟩ with hb htb hw1
  sep_words
  simp only [Assn.free]
  sep_step
  sep_while
    (fun q : ℕ × ℕ × List ℕ =>
      (⟨[tapeBase, totalWords, 2 ^ b - 1, q.1, q.2.1],
        q.1 ≤ totalWords ∧ q.2.2.length = q.1 ∧ (∀ x ∈ q.2.2, x < 2 ^ b),
        21 * (totalWords - q.1) + 10,
        [Assn.list tapeBase (q.2.2 ++ List.replicate (totalWords - q.1) 0)]⟩ : SInv))
    (fun q => totalWords - q.1) from (0, 0, []) with ⟨i, x, acc⟩
  · have hlen : (acc ++ List.replicate (totalWords - i) 0).length = totalWords := by
      simp; omega
    sep_step
    sep_step; subst hx_2
    have hlt_b : x_1 &&& (2 ^ b - 1) < 2 ^ b := by
      rw [nat_and_two_pow_sub_one]
      exact Nat.mod_lt _ (Nat.two_pow_pos b)
    have hlt_w : x_1 &&& (2 ^ b - 1) < 2 ^ w :=
      lt_of_lt_of_le hlt_b (Nat.pow_le_pow_right (by norm_num) hb)
    have hset : (acc ++ List.replicate (totalWords - i) 0).set i (x_1 &&& (2 ^ b - 1)) =
        (acc ++ [x_1 &&& (2 ^ b - 1)]) ++ List.replicate (totalWords - (i + 1)) 0 := by
      refine List.ext_getElem (by simp; omega) fun j h₁ h₂ => ?_
      simp only [List.getElem_set]
      by_cases hj : i = j
      · subst hj
        simp only [↓reduceIte, List.append_assoc]
        rw [List.getElem_append_right (by omega)]
        simp [show i - acc.length = 0 by omega]
      · simp only [hj, ↓reduceIte]
        by_cases hlt : j < i
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp; omega),
            List.getElem_append_left (by omega)]
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp; omega)]
          simp
    sep_run
    refine le_trans (le_iSup_of_le (i + 1, x_1 &&& (2 ^ b - 1), acc ++ [x_1 &&& (2 ^ b - 1)]) ?_)
      (Assn.le_mul_gc _)
    have hmem' : ∀ y ∈ acc ++ [x_1 &&& (2 ^ b - 1)], y < 2 ^ b := by
      intro y hy
      rcases List.mem_append.mp hy with h1 | h2
      · exact hinv_2 y h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hlt_b
    rw [hset]
    sep_entail
  · have hi_eq : i = totalWords := by omega
    subst hi_eq
    simp only [Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_run
  · simp

theorem fillRandTape_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillRandTape) :
    MeetsO w p f (fillRandTapeSpec w) fun x _ => x.2.1 + 1 :=
  MeetsO.of_meets (fillRandTape_meets hp) (by wram_dominated)

/-- Helper: memory update writing `readWord ω (pos + k * w) b` to `tapeBase + i + k` for
`k < rem`. -/
def writeTapeMem (w b tapeBase : ℕ) (ω : ℕ → Bool) (pos i rem : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  fun a =>
    if tapeBase + i ≤ a ∧ a < tapeBase + i + rem then
      readWord ω (pos + (a - (tapeBase + i)) * w) b
    else
      mem a

private theorem runs_fillRandTape_body {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {tapeBase totalWords b i : ℕ} (hb : b ≤ w) (htb : tapeBase + totalWords < 2 ^ w)
    (hw1 : 1 < 2 ^ w) (hi : i < totalWords) {st : State}
    (hr0 : st.regs 0 = tapeBase) (hr2 : st.regs 2 = 2 ^ b - 1) (hr3 : st.regs 3 = i) :
    Runs w p ω
      (.seq (.rand 4)
        (.seq (.assign 4 (.bin .and (.reg 4) (.reg 2)))
          (.seq (.store (.bin .add (.reg 0) (.reg 3)) (.reg 4))
            (.assign 3 (.bin .add (.reg 3) (.const 1))))))
      st .normal
      { mem := Function.update st.mem (tapeBase + i) (readWord ω st.pos b),
        regs := Function.update (Function.update st.regs 4 (readWord ω st.pos b)) 3 (i + 1),
        pos := st.pos + w } 17 := by
  have hval_lt : readWord ω st.pos b < 2 ^ w :=
    lt_of_lt_of_le (readWord_lt ω st.pos b) (Nat.pow_le_pow_right (by norm_num) hb)
  have haddr_lt : tapeBase + i < 2 ^ w := by omega
  have hi1_lt : i + 1 < 2 ^ w := by omega
  let st1 : State := { st with regs := Function.update st.regs 4 (readWord ω st.pos w), pos := st.pos + w }
  let st2 : State := { st with regs := Function.update st.regs 4 (readWord ω st.pos b), pos := st.pos + w }
  let st3 : State := { st2 with mem := Function.update st.mem (tapeBase + i) (readWord ω st.pos b) }
  let st4 : State := { st3 with regs := Function.update st2.regs 3 (i + 1) }
  have h1 : Runs w p ω (.rand 4) st .normal st1 1 := runs_rand_iff.mpr ⟨rfl, rfl, rfl⟩
  have h2 : Runs w p ω (.assign 4 (.bin .and (.reg 4) (.reg 2))) st1 .normal st2 4 := by
    refine runs_assign_iff.mpr ⟨readWord ω st.pos b, ?_, rfl, ?_, by simp [Expr.size]⟩
    · simp [st1, Expr.eval, hr2, BinOp.eval, readWord_and_mask ω st.pos hb, hval_lt]
    · simp only [st1, st2]; congr 1; funext r; by_cases hr : r = 4 <;> simp [hr]
  have h3 : Runs w p ω (.store (.bin .add (.reg 0) (.reg 3)) (.reg 4)) st2 .normal st3 5 := by
    refine runs_store_iff.mpr ⟨tapeBase + i, readWord ω st.pos b, ?_, ?_, rfl, rfl, by simp [Expr.size]⟩
    · simp [st2, Expr.eval, hr0, hr3, BinOp.eval, haddr_lt]
    · simp [st2, Expr.eval]
  have h4 : Runs w p ω (.assign 3 (.bin .add (.reg 3) (.const 1))) st3 .normal st4 4 := by
    refine runs_assign_iff.mpr ⟨i + 1, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [st3, st2, Expr.eval, hr3, hw1, BinOp.eval, hi1_lt]
  refine runs_seq_iff.mpr (Or.inr ⟨st1, 1, 15, h1, ?_, rfl⟩)
  refine runs_seq_iff.mpr (Or.inr ⟨st2, 4, 10, h2, ?_, rfl⟩)
  exact runs_seq_iff.mpr (Or.inr ⟨st3, 5, 4, h3, h4, rfl⟩)

private theorem runs_fillRandTape_loop {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {tapeBase totalWords b : ℕ} (hb : b ≤ w) (htb : tapeBase + totalWords < 2 ^ w)
    (hw1 : 1 < 2 ^ w) :
    ∀ (rem i : ℕ) (st : State),
      i + rem = totalWords →
      st.regs 0 = tapeBase → st.regs 1 = totalWords → st.regs 2 = 2 ^ b - 1 → st.regs 3 = i →
      ∃ regs', Runs w p ω
        (.loop (.bin .lt (.reg 3) (.reg 1))
          (.seq (.rand 4)
            (.seq (.assign 4 (.bin .and (.reg 4) (.reg 2)))
              (.seq (.store (.bin .add (.reg 0) (.reg 3)) (.reg 4))
                (.assign 3 (.bin .add (.reg 3) (.const 1)))))))
        st .normal
        { mem := writeTapeMem w b tapeBase ω st.pos i rem st.mem,
          regs := regs',
          pos := st.pos + rem * w }
        (4 + rem * 21) := by
  intro rem
  induction rem with
  | zero =>
    intro i st hi hr0 hr1 hr2 hr3
    have hmem : writeTapeMem w b tapeBase ω st.pos i 0 st.mem = st.mem := by
      funext a; unfold writeTapeMem; simp
    refine ⟨st.regs, ?_⟩
    rw [hmem, Nat.zero_mul, Nat.add_zero, Nat.zero_mul, Nat.add_zero]
    refine runs_loop_iff.mpr (Or.inl ⟨?_, rfl, rfl, by simp [Expr.size]⟩)
    simp [Expr.eval, hr1, hr3, BinOp.eval, show ¬ i < totalWords by omega]
  | succ rem ih =>
    intro i st hi hr0 hr1 hr2 hr3
    have hilt : i < totalWords := by omega
    have he1 : (Expr.bin .lt (.reg 3) (.reg 1)).eval w st = some 1 := by
      simp [Expr.eval, hr1, hr3, BinOp.eval, hilt, hw1]
    have hbody := runs_fillRandTape_body (p := p) (ω := ω) hb htb hw1 hilt hr0 hr2 hr3
    set st1 : State :=
      { mem := Function.update st.mem (tapeBase + i) (readWord ω st.pos b),
        regs := Function.update (Function.update st.regs 4 (readWord ω st.pos b)) 3 (i + 1),
        pos := st.pos + w }
    obtain ⟨regs', hrest⟩ := ih (i + 1) st1 (by omega)
      (by simp [st1, hr0]) (by simp [st1, hr1]) (by simp [st1, hr2]) (by simp [st1])
    have hmem_eq : writeTapeMem w b tapeBase ω st1.pos (i + 1) rem st1.mem =
        writeTapeMem w b tapeBase ω st.pos i (rem + 1) st.mem := by
      funext a
      unfold writeTapeMem
      by_cases ha : a = tapeBase + i
      · subst ha
        have h1 : ¬ (tapeBase + (i + 1) ≤ tapeBase + i ∧ tapeBase + i < tapeBase + (i + 1) + rem) := by omega
        have h2 : tapeBase + i ≤ tapeBase + i ∧ tapeBase + i < tapeBase + i + (rem + 1) := by omega
        rw [ite_eq_right h1, ite_eq_left h2]
        simp [st1]
      · by_cases hrange : tapeBase + (i + 1) ≤ a ∧ a < tapeBase + (i + 1) + rem
        · have h2 : tapeBase + i ≤ a ∧ a < tapeBase + i + (rem + 1) := by omega
          rw [ite_eq_left hrange, ite_eq_left h2]
          dsimp only [st1]
          congr 1
          have hsub : a - (tapeBase + i) = (a - (tapeBase + (i + 1))) + 1 := by omega
          rw [hsub]
          set d := a - (tapeBase + (i + 1))
          ring
        · have h2 : ¬ (tapeBase + i ≤ a ∧ a < tapeBase + i + (rem + 1)) := by omega
          rw [ite_eq_right hrange, ite_eq_right h2]
          simp [st1, ha]
    have hpos_eq : st1.pos + rem * w = st.pos + (rem + 1) * w := by
      dsimp only [st1]; ring
    rw [hmem_eq, hpos_eq] at hrest
    refine ⟨regs', runs_loop_iff.mpr (Or.inr (Or.inr ⟨1, st1, 17, 4 + rem * 21, he1, one_ne_zero,
      hbody, hrest, by simp [Expr.size]; omega⟩))⟩

/-- **Exact operational characterization of `fillRandTape`**: for EVERY random bit sequence
`ω : ℕ → Bool`, `fillRandTape` halts in `10 + totalWords * 21` steps, writes
`readWord ω (pos + i * w) b` to `tapeBase + i` (`i < totalWords`), leaves all other memory cells
unchanged, and advances `pos` by `totalWords * w`. -/
theorem runs_fillRandTape {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {tapeBase totalWords b : ℕ} (hb : b ≤ w) (htb : tapeBase + totalWords < 2 ^ w)
    (hw1 : 1 < 2 ^ w) (mem : ℕ → ℕ) (pos : ℕ) :
    ∃ st', Runs w p ω fillRandTape
        (startState [tapeBase, totalWords, 2 ^ b - 1] mem pos)
        (.returned 0) st' (10 + totalWords * 21) ∧
      st'.mem = writeTapeMem w b tapeBase ω pos 0 totalWords mem ∧
      st'.pos = pos + totalWords * w := by
  let st0 := startState [tapeBase, totalWords, 2 ^ b - 1] mem pos
  let st1 : State := { st0 with regs := Function.update st0.regs 3 0 }
  have h1 : Runs w p ω (.assign 3 (.const 0)) st0 .normal st1 2 := by
    refine runs_assign_iff.mpr ⟨0, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [Expr.eval, Nat.two_pow_pos w]
  obtain ⟨regs', hlp⟩ := runs_fillRandTape_loop (p := p) (ω := ω) hb htb hw1 totalWords 0 st1
    (by omega) (by simp [st1, st0, startState]) (by simp [st1, st0, startState])
    (by simp [st1, st0, startState]) (by simp [st1])
  set st2 : State :=
    { mem := writeTapeMem w b tapeBase ω pos 0 totalWords mem,
      regs := regs', pos := pos + totalWords * w }
  have hret : Runs w p ω (.ret (.const 0)) st2 (.returned 0) st2 2 := by
    refine runs_ret_iff.mpr ⟨0, ?_, rfl, rfl, by simp [Expr.size]⟩
    simp [Expr.eval, Nat.two_pow_pos w]
  refine ⟨st2, ?_, rfl, rfl⟩
  unfold fillRandTape
  refine runs_seq_iff.mpr (Or.inr ⟨st1, 2, (4 + totalWords * 21) + 2 + 1, h1, ?_, by omega⟩)
  exact runs_seq_iff.mpr (Or.inr ⟨st2, 4 + totalWords * 21, 2, hlp, hret, by omega⟩)

/-! ### 2. `TriP` bridge from `fillRandTape` + deterministic batch to `coins_multiCopy_fail_le_three_quarters_pow` -/

/-- Extract the `j`-th copy's `8 * t` words (as `Fin (8 * t) → Fin (2 ^ b)`) from a flat tape
list `xs` of length `r * (8 * t)`. -/
def tapeSlice {r t b : ℕ} (xs : List ℕ) (hxs : xs.length = r * (8 * t))
    (hlt : ∀ x ∈ xs, x < 2 ^ b) (j : Fin r) : Fin (8 * t) → Fin (2 ^ b) :=
  fun i =>
    have hidx : j.1 * (8 * t) + i.1 < xs.length := by
      rw [hxs]
      have h1 : (j.1 + 1) * (8 * t) ≤ r * (8 * t) := Nat.mul_le_mul_right _ j.2
      rw [Nat.succ_mul] at h1
      omega
    ⟨xs[j.1 * (8 * t) + i.1]'hidx, hlt _ (List.getElem_mem hidx)⟩

private theorem list_dom_rev {a : ℕ} {l : List ℕ} {h : Heap} {c : ℤ} (hl : Assn.list a l h c)
    {b : ℕ} (hb : a ≤ b ∧ b < a + l.length) : h b ≠ none := by
  induction l generalizing a h c with
  | nil => simp at hb; omega
  | cons x xs ih =>
    obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, ⟨rfl, -⟩, h₂'⟩ := hl
    by_cases hba : b = a
    · subst hba; simp [Heap.union, Heap.single]
    · rw [Heap.union_apply_of_none (Heap.single_apply_of_ne hba)]
      exact ih h₂' (by simp only [List.length_cons] at hb; omega)

/-- Pin a separation-logic assertion `R` to a specific concrete heap `h0`. -/
def pinHeap (R : Assn) (h0 : Heap) : Assn := fun h c => R h c ∧ h = h0

theorem pinHeap_le (R : Assn) (h0 : Heap) : pinHeap R h0 ≤ R :=
  fun _ _ hx => hx.1

/-- **State-dependent half-Markov probabilistic batch composition rule** (for register/expression
arguments `args` to `fillRandTape`): calling `fFill(args)` evaluating to
`[tapeBase, r * (8 * t), 2 ^ b - 1]` followed by `s_body` satisfies `TriP` with failure
probability at most `(3 / 4) ^ r` whenever, for every concrete pre-state heap `h2` owning `R`,
there exists a family `Bad : Fin r → Finset (Fin t → Fin k)` with `∀ j, 2 * (Bad j).card ≤ k ^ t`
such that `s_body` succeeds deterministically (`Tri` with `h2` pinned via `pinHeap R h2`) whenever
at least one copy `j : Fin r` avoids `Bad j`. -/
theorem triP_fillRandTape_seq_state_half {w : ℕ} {p : Program} {fFill rDst : ℕ}
    {args : List Expr} {tapeBase r t b k : ℕ} {c : ℤ} {R : Assn} {s_body : Stmt}
    {Q : Outcome → Regs → Assn} {ρ : Regs}
    (hpFill : p.procs[fFill]? = some fillRandTape)
    (hargs : EvalsArgs w ρ (Assn.free tapeBase (r * (8 * t)) * R) args
      [tapeBase, r * (8 * t), 2 ^ b - 1])
    (hk1 : 1 ≤ k) (hkb : k ≤ 2 ^ b) (h2k : 2 ^ b < 2 * k) (hb : b ≤ w) (ht : 1 ≤ t)
    (htb : tapeBase + r * (8 * t) < 2 ^ w) (hw1 : 1 < 2 ^ w)
    (hbody : ∀ (h2 : Heap) (c2 : ℤ), R h2 c2 → h2.AddrOk w →
      ∃ (Bad : Fin r → Finset (Fin t → Fin k)),
        (∀ j, 2 * (Bad j).card ≤ k ^ t) ∧
        ∀ (xs : List ℕ) (hlen : xs.length = r * (8 * t)) (hlt : ∀ x ∈ xs, x < 2 ^ b),
          (∃ j : Fin r, ∃ seq, tapeExtractSeq k (tapeSlice xs hlen hlt j) t = some seq ∧ seq ∉ Bad j) →
          Tri w p (fun ρ' => ⌜ρ' = Function.update ρ rDst 0⌝ *
              $ (c - (argsSize args + (12 + (r * (8 * t)) * 21) : ℕ)) *
              (Assn.list tapeBase xs * pinHeap R h2))
            s_body Q) :
    TriP w p
      (fun ρ' => ⌜ρ' = ρ⌝ * $ c * (Assn.free tapeBase (r * (8 * t)) * R))
      (.seq (.call rDst fFill args) s_body)
      Q
      (((3 : ENNReal) / 4) ^ r) := by
  intro st h hf c₀ hpre hd hin hok hw
  obtain ⟨hρ, hRest⟩ := Assn.pure_credits_apply.mp hpre
  have hevalArgs : evalArgs w st args = some [tapeBase, r * (8 * t), 2 ^ b - 1] :=
    hargs.eval hρ hRest hin.of_union_left
  obtain ⟨h1, h2, c1, c2, hd12, rfl, hc0, hfree, hR⟩ := hRest
  rw [Heap.disjoint_union_left] at hd
  rw [Heap.addrOk_union] at hok
  obtain ⟨Bad, hBad, hbody'⟩ := hbody h2 c2 hR hok.2
  let totalWords := r * (8 * t)
  refine le_trans (measure_mono ?_)
    (coins_multiCopy_fail_le_three_quarters_pow (w := w) (b := b) (k := k) (base := st.pos) (t := t)
      hk1 hkb h2k hb ht Bad hBad)
  intro ω hnot
  by_contra hgood
  simp only [Set.mem_iInter, not_forall] at hgood
  obtain ⟨jWin, hjWin⟩ := hgood
  obtain ⟨stFill, hrunFill, hmemFill, hposFill⟩ :=
    runs_fillRandTape (p := p) (ω := ω) (tapeBase := tapeBase) (totalWords := totalWords)
      hb htb hw1 st.mem st.pos
  let stMid : State :=
    { mem := stFill.mem, regs := Function.update st.regs rDst 0, pos := stFill.pos }
  have hcall : Runs w p ω (.call rDst fFill args) st .normal stMid
      (argsSize args + (10 + totalWords * 21) + 1) :=
    runs_call_iff.mpr ⟨[tapeBase, totalWords, 2 ^ b - 1], fillRandTape, .returned 0, stFill,
      10 + totalWords * 21, hevalArgs, hpFill, hrunFill, rfl, rfl, rfl⟩
  let xs : List ℕ := List.ofFn fun i : Fin totalWords => readWord ω (st.pos + i.1 * w) b
  have hxs_len : xs.length = totalWords := by simp [xs]
  have hxs_lt : ∀ x ∈ xs, x < 2 ^ b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    simp [xs, readWord_lt]
  have hslice_eq : tapeSlice xs hxs_len hxs_lt jWin =
      tapeWords w b (st.pos + jWin.1 * (8 * t) * w) (8 * t) ω := by
    funext i; apply Fin.ext
    simp only [tapeSlice, tapeWords, xs, List.getElem_ofFn]
    congr 1; ring
  have hwin : ∃ j : Fin r, ∃ seq,
      tapeExtractSeq k (tapeSlice xs hxs_len hxs_lt j) t = some seq ∧ seq ∉ Bad j := by
    refine ⟨jWin, ?_⟩
    simp only [copyFailEvent, Set.mem_ofPred_eq] at hjWin
    rw [hslice_eq]
    cases h : tapeExtractSeq k (tapeWords w b (st.pos + jWin.1 * (8 * t) * w) (8 * t) ω) t with
    | none => simp [h] at hjWin
    | some seq =>
      simp only [h] at hjWin
      exact ⟨seq, rfl, hjWin⟩
  have hlistAt : ListAt stMid.mem tapeBase xs := by
    intro i hi
    rw [hxs_len] at hi
    simp only [stMid, hmemFill, writeTapeMem, xs, List.getElem_ofFn, Nat.add_zero]
    rw [ite_eq_left (by omega)]
    simp [show tapeBase + i - tapeBase = i by omega]
  obtain ⟨h1', hh1', hin1', hok1'⟩ := Assn.exists_list_of_listAt (w := w) hlistAt (by rw [hxs_len]; omega)
  have hd12' : h1'.Disjoint h2 := by
    intro a
    rcases hd12 a with h | h
    · left
      by_contra hne
      have hr := Assn.list_dom hh1' hne
      rw [hxs_len] at hr
      exact list_dom_rev hfree (by simp [List.length_replicate]; exact hr) h
    · exact Or.inr h
  have hd1f' : h1'.Disjoint hf := by
    intro a
    rcases hd.1 a with h | h
    · left
      by_contra hne
      have hr := Assn.list_dom hh1' hne
      rw [hxs_len] at hr
      exact list_dom_rev hfree (by simp [List.length_replicate]; exact hr) h
    · exact Or.inr h
  have hin_other : (h2.union hf).In stMid.mem := by
    have hold : (h2.union hf).In st.mem :=
      ((Heap.in_union (Heap.disjoint_union_right.mpr ⟨hd12, hd.1⟩)).mp
        (by rwa [← Heap.union_assoc])).2
    intro a v hav
    have hnotin : ¬ (tapeBase ≤ a ∧ a < tapeBase + totalWords) := by
      intro hr
      have h1ne : h1 a ≠ none := list_dom_rev hfree (by simp [List.length_replicate]; exact hr)
      have h2none : h2 a = none := (hd12 a).resolve_left h1ne
      have hfnone : hf a = none := (hd.1 a).resolve_left h1ne
      simp [Heap.union, h2none, hfnone] at hav
    have hmem_same : stMid.mem a = st.mem a := by
      simp only [stMid, hmemFill, writeTapeMem, Nat.add_zero, hnotin, ↓reduceIte]
    rw [hmem_same]
    exact hold a v hav
  have hc1_zero : c1 = 0 := Assn.zeroCredit_free tapeBase totalWords h1 c1 hfree
  let fillCost : ℕ := argsSize args + (12 + totalWords * 21)
  have hpreMid : (⌜stMid.regs = Function.update ρ rDst 0⌝ *
      $ (c - (fillCost : ℕ)) *
      (Assn.list tapeBase xs * pinHeap R h2))
      (h1'.union h2) (c₀ - (fillCost : ℕ)) := by
    refine Assn.pure_credits_apply.mpr ⟨by simp [stMid, hρ], ?_⟩
    have hc_eq : c₀ - (fillCost : ℕ) - (c - (fillCost : ℕ)) = 0 + c2 := by omega
    rw [hc_eq]
    exact Assn.mul_intro hd12' hh1' ⟨hR, rfl⟩
  have hwMid : WordsOk w stMid := (Runs.wordsOk hcall hw).1
  obtain ⟨o, st', k', h', c', hrunBody, hq, hd', hin', hok', hk'⟩ :=
    hbody' xs hxs_len hxs_lt hwin stMid ω (h1'.union h2) hf (c₀ - (fillCost : ℕ))
      hpreMid (Heap.disjoint_union_left.mpr ⟨hd1f', hd.2⟩)
      (by rw [Heap.union_assoc]; exact (Heap.in_union (Heap.disjoint_union_right.mpr ⟨hd12', hd1f'⟩)).mpr ⟨hin1', hin_other⟩)
      (Heap.addrOk_union.mpr ⟨hok1', hok.2⟩) hwMid
  apply hnot
  refine ⟨o, st', (argsSize args + (10 + totalWords * 21) + 1) + k' + 1, h', c',
    runs_seq_iff.mpr (Or.inr ⟨stMid, argsSize args + (10 + totalWords * 21) + 1, k', hcall, hrunBody, rfl⟩),
    hq, hd', hin', hok', by dsimp only [fillCost] at hk'; push_cast at hk' ⊢; omega⟩

/-! ### 3. `tapeDrawNext`: deterministic rejection sampling from a pre-drawn tape -/

/-- Scan `tapeBase[pos .. endPos - 1]` for the first entry `< k`. If found at `p`, store
`tapeBase[p]` at `outValAddr` and return `p + 1 ≤ endPos`. Otherwise return `endPos + 1`. -/
wram_def tapeDrawNext (tapeBase, pos, endPos, k, outValAddr) {
  while pos < endPos {
    v := mem[tapeBase + pos]
    pos := pos + 1
    if v < k {
      mem[outValAddr] := v
      return pos
    }
  }
  return endPos + 1
}

/-- Pure model of `tapeDrawNext`: returns `some (v, nextPos)` with `pos < nextPos ≤ endPos` and
`v < k`, or `none` if all entries in `pos .. endPos - 1` are `≥ k`. -/
def tapeDrawModel (tape : List ℕ) (endPos k : ℕ) : ℕ → Option (ℕ × ℕ) :=
  fun pos =>
    if h : pos < endPos then
      if tape.getD pos 0 < k then
        some (tape.getD pos 0, pos + 1)
      else
        tapeDrawModel tape endPos k (pos + 1)
    else
      none
termination_by pos => endPos - pos

theorem tapeDrawModel_spec (tape : List ℕ) (endPos k pos : ℕ) :
    match tapeDrawModel tape endPos k pos with
    | some (v, nextPos) =>
      pos < nextPos ∧ nextPos ≤ endPos ∧
      v = tape.getD (nextPos - 1) 0 ∧ v < k ∧
      ∀ j, pos ≤ j → j < nextPos - 1 → k ≤ tape.getD j 0
    | none =>
      ∀ j, pos ≤ j → j < endPos → k ≤ tape.getD j 0 := by
  unfold tapeDrawModel
  split_ifs with hlt hvk
  · exact ⟨by omega, by omega, by simp, hvk, fun j hj1 hj2 => by omega⟩
  · have ih := tapeDrawModel_spec tape endPos k (pos + 1)
    cases h : tapeDrawModel tape endPos k (pos + 1) with
    | none =>
      rw [h] at ih
      intro j hj1 hj2
      by_cases hj : j = pos
      · subst hj; omega
      · exact ih j (by omega) hj2
    | some p =>
      rw [h] at ih
      rcases p with ⟨v, nextPos⟩
      refine ⟨by omega, ih.2.1, ih.2.2.1, ih.2.2.2.1, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = pos
      · subst hj; omega
      · exact ih.2.2.2.2 j (by omega) hj2
  · intro j hj1 hj2; omega
termination_by endPos - pos

/-- Iterating `tapeDrawModel` `t` times from `pos` to extract `t` accepted samples in `Fin k`. -/
def tapeScanSeq (tape : List ℕ) (endPos k : ℕ) : (t : ℕ) → ℕ → Option ((Fin t → Fin k) × ℕ)
  | 0, pos => some (Fin.elim0, pos)
  | t + 1, pos =>
    match tapeDrawModel tape endPos k pos with
    | none => none
    | some (v, nextPos) =>
      if hv : v < k then
        match tapeScanSeq tape endPos k t nextPos with
        | none => none
        | some (tail, finalPos) => some (Fin.cons ⟨v, hv⟩ tail, finalPos)
      else
        none

/-- Exact equivalence between sequential `tapeScanSeq` and `Sec3Prob.tapeExtractSeq` on any
`f : Fin cap → Fin (2 ^ b)`. -/
theorem tapeScanSeq_eq_tapeExtractSeq {cap b k : ℕ} (f : Fin cap → Fin (2 ^ b)) (t : ℕ) :
    (tapeScanSeq (List.ofFn fun i : Fin cap => (f i).1) cap k t 0).map Prod.fst =
      tapeExtractSeq k f t := by
  let tape : List ℕ := List.ofFn fun i : Fin cap => (f i).1
  have htape_get : ∀ j (hj : j < cap), tape.getD j 0 = (f ⟨j, hj⟩).1 := by
    intro j hj
    rw [List.getD_eq_getElem _ _ (by simp [tape]; exact hj)]
    simp [tape]
  -- Prove generalized statement from any `pos` whose preceding accepted count is `r`:
  -- the `m`-th accepted index in `[pos, cap)` is the `(r + m)`-th accepted index overall.
  let I := acceptedIndices k f
  have hgen : ∀ (m pos r : ℕ),
      pos ≤ cap →
      (I.filter fun idx : Fin cap => idx.1 < pos).card = r →
      (∀ idx ∈ I, idx.1 < pos ∨ pos ≤ idx.1) →
      (tapeScanSeq tape cap k m pos).map Prod.fst =
        if h : r + m ≤ I.card then
          some fun j : Fin m =>
            let idx : Fin cap := I.orderEmbOfFin rfl ⟨r + j.1, by omega⟩
            ⟨(f idx).1, (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem I rfl _)).2⟩
        else none := by
    intro m
    induction m with
    | zero =>
      intro pos r hpos hcard _
      have hr_le : r ≤ I.card := hcard ▸ Finset.card_le_card (Finset.filter_subset _ _)
      simp only [tapeScanSeq, Option.map_some, Nat.add_zero, hr_le, ↓reduceDIte, Option.some.injEq]
      funext j; exact j.elim0
    | succ m ih =>
      intro pos r hpos hcard _
      have hdraw := tapeDrawModel_spec tape cap k pos
      cases hd : tapeDrawModel tape cap k pos with
      | none =>
        rw [hd] at hdraw
        have hall_lt : ∀ idx ∈ I, idx.1 < pos := by
          intro idx hidx
          by_contra hge
          have h1 : k ≤ tape.getD idx.1 0 := hdraw idx.1 (by omega) idx.2
          rw [htape_get idx.1 idx.2, Fin.eta] at h1
          have h2 : (f idx).1 < k := (Finset.mem_filter.mp hidx).2
          omega
        have hfilt : I.filter (fun idx : Fin cap => idx.1 < pos) = I :=
          Finset.filter_true_of_mem hall_lt
        have hr_eq : r = I.card := by rw [← hcard, hfilt]
        have hnot : ¬ (r + (m + 1) ≤ I.card) := by omega
        simp [tapeScanSeq, hd, hnot]
      | some vp =>
        rw [hd] at hdraw
        rcases vp with ⟨v, nextPos⟩
        obtain ⟨hgt, hle, hv_eq, hvk, hskip⟩ := hdraw
        have hp_lt : nextPos - 1 < cap := by omega
        let idx0 : Fin cap := ⟨nextPos - 1, hp_lt⟩
        have hv_f : v = (f idx0).1 := by
          rw [hv_eq, htape_get (nextPos - 1) hp_lt]
        have hidx0_mem : idx0 ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_f ▸ hvk⟩
        -- The accepted indices `< nextPos` are exactly those `< pos` union `{idx0}`.
        have hfilt_next : I.filter (fun idx : Fin cap => idx.1 < nextPos) =
            insert idx0 (I.filter fun idx : Fin cap => idx.1 < pos) := by
          ext idx
          simp only [Finset.mem_filter, Finset.mem_insert, Fin.ext_iff, idx0]
          constructor
          · rintro ⟨hmem, hlt⟩
            by_cases hltp : idx.1 < pos
            · exact Or.inr ⟨hmem, hltp⟩
            · left
              by_contra hne
              have hge_k := hskip idx.1 (by omega) (by omega)
              rw [htape_get idx.1 idx.2, Fin.eta] at hge_k
              have hlt_k : (f idx).1 < k := (Finset.mem_filter.mp hmem).2
              omega
          · rintro (heq | ⟨hmem, hltp⟩)
            · have hidx_eq : idx = idx0 := Fin.ext heq
              exact ⟨hidx_eq ▸ hidx0_mem, by omega⟩
            · exact ⟨hmem, by omega⟩
        have hnot_in : idx0 ∉ I.filter (fun idx : Fin cap => idx.1 < pos) := by
          simp [idx0]; omega
        have hcard_next : (I.filter fun idx : Fin cap => idx.1 < nextPos).card = r + 1 := by
          rw [hfilt_next, Finset.card_insert_of_notMem hnot_in, hcard]
        have hr1_le : r + 1 ≤ I.card := hcard_next ▸ Finset.card_le_card (Finset.filter_subset _ _)
        -- `idx0` is the `r`-th element of `I` in order!
        have hidx0_emb : I.orderEmbOfFin rfl ⟨r, by omega⟩ = idx0 := by
          have hmem_emb := Finset.orderEmbOfFin_mem I rfl ⟨r, by omega⟩
          -- Count elements of `I` strictly less than `idx0`: that's `r`!
          have hlt_idx0 : (I.filter fun idx : Fin cap => idx < idx0) =
              I.filter (fun idx : Fin cap => idx.1 < pos) := by
            ext idx
            simp only [Finset.mem_filter, Fin.lt_def, idx0]
            constructor
            · rintro ⟨hmem, hlt⟩
              refine ⟨hmem, ?_⟩
              by_contra hge
              have hge_k := hskip idx.1 (by omega) hlt
              rw [htape_get idx.1 idx.2, Fin.eta] at hge_k
              have hlt_k : (f idx).1 < k := (Finset.mem_filter.mp hmem).2
              omega
            · rintro ⟨hmem, hlt⟩; exact ⟨hmem, by omega⟩
          have hrank : (I.filter fun idx : Fin cap => idx < idx0).card = r := by
            rw [hlt_idx0, hcard]
          -- By order isomorphism, `I.orderEmbOfFin rfl ⟨k, _⟩ = idx0` where `k = |{x ∈ I | x < idx0}|`.
          obtain ⟨kIdx, hkIdx⟩ : ∃ kIdx : Fin I.card, I.orderEmbOfFin rfl kIdx = idx0 := by
            have := Finset.range_orderEmbOfFin I rfl
            have hmem : idx0 ∈ Set.range (I.orderEmbOfFin rfl) := by rw [this]; exact hidx0_mem
            exact hmem
          have hk_eq : kIdx.1 = r := by
            have hbij : (I.filter fun idx : Fin cap => idx < idx0) =
                (Finset.univ.filter fun j : Fin I.card => j < kIdx).image (I.orderEmbOfFin rfl) := by
              ext idx
              simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hmem, hlt⟩
                have hmem' : idx ∈ Set.range (I.orderEmbOfFin rfl) := by
                  rw [Finset.range_orderEmbOfFin I rfl]; exact hmem
                obtain ⟨j, rfl⟩ := hmem'
                refine ⟨j, ?_, rfl⟩
                rw [← hkIdx] at hlt
                exact (I.orderEmbOfFin rfl).lt_iff_lt.mp hlt
              · rintro ⟨j, hj, rfl⟩
                exact ⟨Finset.orderEmbOfFin_mem I rfl j, hkIdx ▸ (I.orderEmbOfFin rfl).strictMono hj⟩
            have hcard_j : (Finset.univ.filter fun j : Fin I.card => j < kIdx).card = kIdx.1 := by
              have heq : (Finset.univ.filter fun j : Fin I.card => j < kIdx) =
                  (Finset.range kIdx.1).attach.image fun x =>
                    ⟨x.1, lt_trans (Finset.mem_range.mp x.2) kIdx.2⟩ := by
                ext j
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                  Finset.mem_attach, Subtype.exists, Finset.mem_range, Fin.lt_def]
                exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨a, ha, hja⟩ => hja ▸ ha⟩
              rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
                Finset.card_attach, Finset.card_range]
            rw [← hrank, hbij, Finset.card_image_of_injective _ (I.orderEmbOfFin rfl).injective,
              hcard_j]
          rw [← hkIdx]; congr 1; exact Fin.ext hk_eq.symm
        have hih := ih nextPos (r + 1) hle hcard_next (fun _ _ => by omega)
        simp only [tapeScanSeq, hd, hvk, ↓reduceDIte]
        cases htail : tapeScanSeq tape cap k m nextPos with
        | none =>
          rw [htail] at hih
          simp only [Option.map_none] at hih
          split_ifs at hih with hle_m
          have hnot : ¬ (r + (m + 1) ≤ I.card) := by omega
          simp [hnot]
        | some tf =>
          rw [htail] at hih
          simp only [Option.map_some] at hih
          split_ifs at hih with hle_m
          have hle_tot : r + (m + 1) ≤ I.card := by omega
          simp only [Option.some.injEq] at hih
          simp only [Option.map_some, hle_tot, ↓reduceDIte, Option.some.injEq]
          funext j
          refine Fin.cases ?_ ?_ j
          · simp only [Fin.cons_zero, Fin.val_zero, Nat.add_zero]
            apply Fin.ext; dsimp only
            rw [hidx0_emb, hv_f]
          · intro j'
            simp only [Fin.cons_succ]
            have := congrFun hih j'
            rw [this]
            apply Fin.ext; dsimp only
            have heq_idx : (⟨r + 1 + j'.1, by omega⟩ : Fin I.card) =
                ⟨r + j'.succ.1, by omega⟩ := Fin.ext (by simp; omega)
            rw [heq_idx]
  have h0 := hgen t 0 0 (Nat.zero_le cap) (by simp) (fun _ _ => Or.inr (Nat.zero_le _))
  simpa only [tapeExtractSeq, Nat.zero_add, I] using h0

/-- Specification of `tapeDrawNext`: costs `40 * (steps) + 25` where `steps = nextPos - pos` on
success and `steps = endPos - pos` on exhaustion. -/
structure TapeDrawData where
  tapeBase : ℕ
  pos : ℕ
  endPos : ℕ
  k : ℕ
  outValAddr : ℕ
  tape : List ℕ
  oldOut : ℕ

def tapeDrawSteps (D : TapeDrawData) : ℕ :=
  match tapeDrawModel D.tape D.endPos D.k D.pos with
  | some (_, nextPos) => nextPos - D.pos
  | none => D.endPos - D.pos

def tapeDrawNextSpec (w : ℕ) : Spec TapeDrawData where
  pre D args :=
    ⌜args = [D.tapeBase, D.pos, D.endPos, D.k, D.outValAddr] ∧
      D.pos ≤ D.endPos ∧ D.endPos ≤ D.tape.length ∧
      D.tapeBase + D.tape.length < 2 ^ w ∧ D.endPos + 1 < 2 ^ w ∧
      D.outValAddr < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list D.tapeBase D.tape * (D.outValAddr ↦ D.oldOut)
  post D args v :=
    match tapeDrawModel D.tape D.endPos D.k D.pos with
    | some (val, nextPos) =>
      ⌜args = [D.tapeBase, D.pos, D.endPos, D.k, D.outValAddr] ∧ v = nextPos⌝ *
      Assn.list D.tapeBase D.tape * (D.outValAddr ↦ val)
    | none =>
      ⌜args = [D.tapeBase, D.pos, D.endPos, D.k, D.outValAddr] ∧ v = D.endPos + 1⌝ *
      Assn.list D.tapeBase D.tape * (D.outValAddr ↦ D.oldOut)

theorem tapeDrawNext_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some tapeDrawNext) :
    Meets w p f ((tapeDrawNextSpec w).withCost fun D _ => 45 * tapeDrawSteps D + 25) := by
  sep_enter D with hpe hend htb he1 hout hw1
  sep_words
  let remSteps : ℕ → ℕ := fun pos =>
    match tapeDrawModel D.tape D.endPos D.k pos with
    | some (_, np) => np - pos
    | none => D.endPos - pos
  have hrem0 : remSteps D.pos = tapeDrawSteps D := rfl
  sep_while
    (fun q : ℕ × ℕ =>
      (⟨[D.tapeBase, q.1, D.endPos, D.k, D.outValAddr, q.2],
        D.pos ≤ q.1 ∧ q.1 ≤ D.endPos ∧
          tapeDrawModel D.tape D.endPos D.k q.1 = tapeDrawModel D.tape D.endPos D.k D.pos ∧
          (∀ j, D.pos ≤ j → j < q.1 → D.k ≤ D.tape.getD j 0),
        20 * (remSteps q.1 : ℤ) + 12,
        [Assn.list D.tapeBase D.tape, D.outValAddr ↦ D.oldOut]⟩ : SInv))
    (fun q => D.endPos - q.1) from (D.pos, 0) with ⟨cur, v⟩
  · have hcur_lt : cur < D.tape.length := by omega
    have hget : D.tape.getD cur 0 = D.tape[cur]'hcur_lt := List.getD_eq_getElem _ _ hcur_lt
    have hunfold : tapeDrawModel D.tape D.endPos D.k cur =
        if D.tape[cur]'hcur_lt < D.k then some (D.tape[cur]'hcur_lt, cur + 1)
        else tapeDrawModel D.tape D.endPos D.k (cur + 1) := by
      conv_lhs => unfold tapeDrawModel
      rw [dite_eq_left hcond, hget]
    sep_step; subst hv_1
    sep_step
    sep_step
    · -- Accepted: `D.tape[cur] < D.k`, return `cur + 1`!
      have hmod : tapeDrawModel D.tape D.endPos D.k D.pos = some (D.tape[cur]'hcur_lt, cur + 1) := by
        rw [← hinv_2, hunfold, ite_eq_left hcond_1]
      have hrem_cur : remSteps cur = 1 := by
        simp only [remSteps, hunfold, ite_eq_left hcond_1]; omega
      sep_run
      simp only [hmod, hrem_cur]
      sep_entail
    · -- Rejected: `D.k ≤ D.tape[cur]`, continue from `cur + 1`!
      have hmod_step : tapeDrawModel D.tape D.endPos D.k (cur + 1) =
          tapeDrawModel D.tape D.endPos D.k cur := by
        rw [hunfold, ite_eq_right (by omega)]
      have hsteps_dec : remSteps (cur + 1) + 1 = remSteps cur := by
        simp only [remSteps, hmod_step]
        have hspec := tapeDrawModel_spec D.tape D.endPos D.k cur
        cases hm : tapeDrawModel D.tape D.endPos D.k cur with
        | none => dsimp only; omega
        | some p =>
          rw [hm] at hspec
          dsimp only
          have hgt := hspec.1
          have hne : p.2 ≠ cur + 1 := by
            intro heq
            have hv := hspec.2.2.1
            have hlt := hspec.2.2.2.1
            rw [heq, Nat.add_sub_cancel, hget] at hv
            omega
          omega
      have hskip' : ∀ j, D.pos ≤ j → j < cur + 1 → D.k ≤ D.tape.getD j 0 := by
        intro j hj1 hj2
        by_cases hj : j = cur
        · subst hj; rw [hget]; omega
        · exact hinv_3 j hj1 (by omega)
      sep_step
  · have hcur_eq : cur = D.endPos := by omega
    subst hcur_eq
    have hnone_cur : tapeDrawModel D.tape D.endPos D.k D.endPos = none := by
      unfold tapeDrawModel; simp
    have hnone : tapeDrawModel D.tape D.endPos D.k D.pos = none := by
      rw [← hinv_2, hnone_cur]
    have hrem_end : remSteps D.endPos = 0 := by
      simp [remSteps, hnone_cur]
    sep_run
    simp only [hnone, hrem_end]
    sep_entail

/-! ### 4. Bundled module -/

/-- Bundled WordRAM module for the pre-drawn random tape (`fillRandTape`, `tapeDrawNext`). -/
def sec3TapeMod : Module String := ⟨[
  ("fillRandTape", fun _ => fillRandTape),
  ("tapeDrawNext", fun _ => tapeDrawNext)
]⟩

theorem sec3TapeMod_names_nodup : sec3TapeMod.names.Nodup :=
  nodup_of_check (by decide)

end Sec3

end Vizing
