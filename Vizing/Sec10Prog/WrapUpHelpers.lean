module

public import Vizing.Sec10Prog.WrapUpSpec
public import WordRAM.Sep.Tactic
public import WordRAM.Std.ListFacts

/-!
# Deterministic leaf helpers for `Wrap-Up` (Lemma 10.5)

Provides the two deterministic leaf WordRAM procedures called by `wrapUpProg`
(`Vizing/Sec10Prog/WrapUpProg.lean`):

* `countUncolProg (col, m)`: counts uncolored edges (`col[i] = 0`) in `35 * m + 25` steps
  (`MeetsPriv`), proved equal to `(G.uncolored (colOfList m col)).card`.
* `wrapThresholdProg (n)`: computes `wrapUpProgThreshold n = 70 * (Nat.log 2 (max n 2) + 1)` in
  `25 * Nat.log 2 (max n 2) + 50` steps (`MeetsPriv`), touching zero memory.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### 1. Counting uncolored edges (`countUncolProg`) -/

/-- Count how many entries in `col[0 .. m - 1]` are equal to `0` (uncolored). -/
wram_def countUncolProg (col, m) {
  cnt := 0
  for i in 0 .. m {
    if mem[col + i] == 0 {
      cnt := cnt + 1
    }
  }
  return cnt
}

def countUncolSpec (w : ℕ) : Spec (List ℕ) where
  pre col args := ⨆ cP : ℕ,
    ⌜args = [cP, col.length] ∧ col.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list cP col
  post col args r := ⨆ cP : ℕ,
    ⌜args = [cP, col.length] ∧ r = col.count 0⌝ *
    Assn.list cP col

def countUncolCost (m : ℕ) : ℕ := 35 * m + 25

private theorem count_take_succ (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).count 0 = (l.take i).count 0 + (if l[i] = 0 then 1 else 0) := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.count_append]
  simp only [List.count_singleton, beq_iff_eq]

private theorem count_take_le (l : List ℕ) (i : ℕ) : (l.take i).count 0 ≤ l.length :=
  le_trans List.count_le_length (by simp)

theorem countUncolProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countUncolProg) :
    MeetsPriv w p f ((countUncolSpec w).withCost fun col _ => countUncolCost col.length) := by
  intro isPriv
  sep_enter col with hlen hw1
  sep_step
  sep_for fun i =>
    ⟨[cP, col.length, (col.take i).count 0, i], (), i ≤ col.length,
      25 * (col.length - i) + 5, [Assn.list cP col]⟩
  · have hcnt_le : (col.take i).count 0 ≤ col.length := count_take_le col i
    have hstep := count_take_succ col hhi
    sep_step
    · sep_run
    · sep_run
  · sep_run
  · unfold countUncolCost; omega

private theorem card_filter_getD_eq_countP :
    ∀ (l : List ℕ) (m : ℕ), l.length = m →
      (Finset.univ.filter (fun e : Fin m => l.getD e.val 0 = 0)).card =
        l.countP (fun x => x == 0)
  | [], m, hm => by subst hm; simp
  | a :: t, m, hm => by
    subst hm
    change (Finset.univ.filter (fun e : Fin (t.length + 1) => (a :: t).getD e.val 0 = 0)).card = _
    rw [Fin.card_filter_univ_succ, List.countP_cons, ← card_filter_getD_eq_countP t t.length rfl]
    simp only [Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, beq_iff_eq]
    split_ifs with h <;> omega

/-- Bridge between `col.count 0` and `(G.uncolored (colOfList es.length col)).card`. -/
theorem card_uncolored_ofEdgeList_eq_count_zero {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {col : List ℕ} (hlen : col.length = es.length) :
    ((EdgeGraph.ofEdgeList es hloop).uncolored (colOfList es.length col)).card =
      col.count 0 := by
  have h1 : (EdgeGraph.ofEdgeList es hloop).uncolored (colOfList es.length col) =
      Finset.univ.filter (fun e : Fin es.length => col.getD e.val 0 = 0) := by
    ext e
    simp only [EdgeGraph.mem_uncolored, EdgeGraph.ofEdgeList, Finset.mem_univ, true_and,
      Finset.mem_filter, colOfList_eq_none_iff]
  rw [h1, List.count_eq_countP, card_filter_getD_eq_countP col es.length hlen]

/-! ### 2. Computing `wrapUpProgThreshold n` (`wrapThresholdProg`) -/

/-- Compute `wrapUpProgThreshold n = 70 * (Nat.log 2 (max n 2) + 1)` with zero memory accesses. -/
wram_def wrapThresholdProg (n) {
  t := n
  if t < 2 {
    t := 2
  }
  lg := 0
  while 1 < t {
    t := t / 2
    lg := lg + 1
  }
  res := 70 * (lg + 1)
  return res
}

def wrapThresholdSpec (w : ℕ) : Spec ℕ where
  pre n args := ⌜args = [n] ∧ wrapUpProgThreshold n < 2 ^ w ∧ 70 < 2 ^ w⌝
  post n args r := ⌜args = [n] ∧ r = wrapUpProgThreshold n⌝

def wrapThresholdCost (n : ℕ) : ℕ := 25 * Nat.log 2 (max n 2) + 50

private theorem nat_log_two_step {t : ℕ} (ht : 1 < t) :
    Nat.log 2 (t / 2) + 1 = Nat.log 2 t := by
  have h := Nat.log_div_base 2 t
  have hge : 1 ≤ Nat.log 2 t := by
    have : 2 ^ 1 ≤ t := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  omega

theorem wrapThresholdProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wrapThresholdProg) :
    MeetsPriv w p f ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n) := by
  intro isPriv
  sep_enter n with hthr hw70
  have hw2 : 2 < 2 ^ w := by omega
  have hw1 : 1 < 2 ^ w := by omega
  sep_step
  sep_step
  · -- `n < 2`, so `max n 2 = 2`
    have hmax : max n 2 = 2 := max_eq_right (by omega)
    sep_step
    sep_step
    sep_while (fun q : ℕ × ℕ =>
      ⟨[n, q.1, q.2, 0], (), 1 ≤ q.1 ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 (max n 2),
        25 * Nat.log 2 q.1 + 20, []⟩) (fun q => q.1) from (2, 0) with ⟨t, lg⟩
    · have hlog_step := nat_log_two_step hcond_1
      have hthr_lg : lg + 1 < 2 ^ w := by
        unfold wrapUpProgThreshold at hthr; omega
      sep_run
    · have ht_eq : t = 1 := by omega
      have hlg_eq : lg = Nat.log 2 (max n 2) := by
        rw [ht_eq, Nat.log_one_right] at hinv_1; omega
      have hthr_eq : 70 * (lg + 1) = wrapUpProgThreshold n := by
        rw [hlg_eq]; rfl
      sep_run
    · unfold wrapThresholdCost; rw [hmax]; omega
  · -- `2 ≤ n`, so `max n 2 = n`
    have hmax : max n 2 = n := max_eq_left hcond
    sep_step
    sep_step
    sep_while (fun q : ℕ × ℕ =>
      ⟨[n, q.1, q.2, 0], (), 1 ≤ q.1 ∧ q.2 + Nat.log 2 q.1 = Nat.log 2 (max n 2),
        25 * Nat.log 2 q.1 + 20, []⟩) (fun q => q.1) from (n, 0) with ⟨t, lg⟩
    · have hlog_step := nat_log_two_step hcond_1
      have hthr_lg : lg + 1 < 2 ^ w := by
        unfold wrapUpProgThreshold at hthr; omega
      sep_run
    · have ht_eq : t = 1 := by omega
      have hlg_eq : lg = Nat.log 2 (max n 2) := by
        rw [ht_eq, Nat.log_one_right] at hinv_1; omega
      have hthr_eq : 70 * (lg + 1) = wrapUpProgThreshold n := by
        rw [hlg_eq]; rfl
      sep_run
    · unfold wrapThresholdCost; rw [hmax]; omega

end Vizing
