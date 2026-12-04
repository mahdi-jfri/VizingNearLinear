module

public import Vizing.Sec3Top.SubgraphBridge
public import Vizing.Sec3Prog.BipColorBaseOps
public import WordRAM.Sep.Tactic
public import WordRAM.Std.ListFacts
public import WordRAM.Syntax

/-!
# Deterministic `O(m' + Δ + 1)` helper procedures for Theorem 3.1

Implements and verifies the small, single-loop deterministic helper procedures used at every node
of the Theorem 3.1 recursion (`Vizing/Sec3Top/`):

* `bipBaseCaseProg (sub, m', col)`: colors every edge in `sub` with color `1` (`Δ ≤ 1` base case),
  preserving `col` outside `sub` in `O(m' + 1)` steps.
* `bipShiftSub2Prog (sub2, m2, kappa, col)`: shifts `col[e] := col[e] + kappa` for `e ∈ sub2` in
  `O(m2 + 1)` steps.
* `bipCountColorsProg (sub, m', col, cnt)`: tallies `col[sub[i]]` into `cnt[0 .. K]` in
  `O(m' + 1)` steps.
* `bipFindTwoLeastScan (K, cnt, c1, c2, out2)` and `bipFindTwoLeastProg (fScan) (K, cnt, out2)`:
  scans `cnt[1 .. K]` for the two distinct least common colors `a < b`, writes `(a, b)` into
  `out2[0 .. 1]`, and resets `cnt[0 .. K]` to zeros in `O(K + 1)` steps.
* `bipExtractEndsProg (edges, sub, m', locU, locV)`: extracts `localUList` and `localVList` from
  `edgeCells (toNatEdges es)` in `O(m' + 1)` steps.
* `bipCompactUProg (fGetColor) (baseH, uBuf, uLen)`: compacts uncolored edges in `uBuf[0 .. uLen - 1]`
  using `bipBaseGetColor`, zeroing the vacated tail and returning `newLen` in `O(uLen + 1)` steps.
* `bipWriteBackProg (fGetColor) (baseH, sub, m', col)`: writes `bipBase` colors back to `col[sub[i]]`
  for `i ∈ 0 .. m' - 1` in `O(m' + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

namespace Sec3Top

open Vizing.Sec3 EdgeGraph Bipartite

/-! ### Small list-update helpers -/

private theorem set_replicate_append_drop {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  rw [List.set_append]
  simp only [List.length_replicate, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
    List.drop_eq_getElem_cons hi, List.set_cons_zero, List.replicate_succ', List.append_assoc,
    List.singleton_append]

private theorem set_take_append_replicate {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (xs.take i ++ List.replicate (xs.length - i) 0).set i (xs[i]'hi) =
      xs.take (i + 1) ++ List.replicate (xs.length - (i + 1)) 0 := by
  have h1 : xs.length - i = (xs.length - (i + 1)) + 1 := by omega
  rw [h1, List.replicate_succ, List.set_append]
  simp only [List.length_take, Nat.min_eq_left hi.le, lt_self_iff_false, ↓reduceIte, Nat.sub_self,
    List.set_cons_zero, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some,
    List.append_assoc, List.singleton_append]

/-! ### 1. Base-case matching coloring (`bipBaseCaseProg`, `Δ ≤ 1`) -/

/-- Pure prefix model of `bipBaseCaseProg`: sets `col[sub[j]] := 1` for `j < i`. -/
def baseCasePrefix (sub col : List ℕ) : ℕ → List ℕ
  | 0 => col
  | i + 1 => (baseCasePrefix sub col i).set (sub.getD i 0) 1

@[simp, sep_len] theorem length_baseCasePrefix (sub col : List ℕ) (i : ℕ) :
    (baseCasePrefix sub col i).length = col.length := by
  induction i with
  | zero => rfl
  | succ k ih => simp [baseCasePrefix, ih]

theorem baseCasePrefix_getD_le (sub col : List ℕ) :
    ∀ i, i ≤ sub.length → ∀ e < col.length,
      (baseCasePrefix sub col i).getD e 0 =
        if e ∈ sub.take i then 1 else col.getD e 0
  | 0, _, e, _ => by simp [baseCasePrefix]
  | i + 1, hi, e, he => by
    unfold baseCasePrefix
    have hi' : i < sub.length := by omega
    have hlen : (baseCasePrefix sub col i).length = col.length := length_baseCasePrefix sub col i
    have htake : sub.take (i + 1) = sub.take i ++ [sub[i]'hi'] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hget : sub.getD i 0 = sub[i]'hi' := List.getD_eq_getElem sub 0 hi'
    rw [hget]
    by_cases heq : e = sub[i]'hi'
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp [hlen, he]), List.getElem_set_self,
          ite_eq_left (by rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _))]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, he]),
          List.getElem_set_ne (Ne.symm heq), ← List.getD_eq_getElem _ _ (by omega),
          baseCasePrefix_getD_le sub col i (by omega) e he]
      by_cases hm : e ∈ sub.take i
      · rw [ite_eq_left hm, ite_eq_left (by rw [htake]; exact List.mem_append_left _ hm)]
      · rw [ite_eq_right hm, ite_eq_right (by
          rw [htake]; intro h; rcases List.mem_append.mp h with h1 | h2
          · exact hm h1
          · exact heq (List.mem_singleton.mp h2))]

/-- Color every edge in `sub[0 .. m' - 1]` with color `1` (base case `Δ ≤ 1`). -/
wram_def bipBaseCaseProg (sub, m', col) {
  for i in 0 .. m' {
    e := mem[sub + i]
    mem[col + e] := 1
  }
  return 0
}

def bipBaseCaseSpec (w : ℕ) : Spec (List ℕ × List ℕ) where
  pre := fun ⟨sub, col⟩ args => ⨆ (sP : ℕ) (cP : ℕ),
    ⌜args = [sP, sub.length, cP] ∧
      (∀ e ∈ sub, e < col.length) ∧
      sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
    Assn.list sP sub * Assn.list cP col
  post := fun ⟨sub, col⟩ args r => ⨆ (sP : ℕ) (cP : ℕ) (col' : List ℕ),
    ⌜args = [sP, sub.length, cP] ∧ r = 0 ∧
      AgreeOutsideSub sub col col' ∧
      ∀ e ∈ sub, col'.getD e 0 = 1⌝ *
    Assn.list sP sub * Assn.list cP col'

def bipBaseCaseCost (m' : ℕ) : ℕ := 30 * m' + 20

theorem bipBaseCaseProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipBaseCaseProg) :
    Meets w p f ((bipBaseCaseSpec w).withCost fun x _ => bipBaseCaseCost x.1.length) := by
  sep_enter ⟨sub, col⟩ with hsub hmw hw
  have hcost : bipBaseCaseCost sub.length = 30 * sub.length + 20 := rfl
  sep_for (fun i (te : ℕ) =>
    ⟨[sP, sub.length, cP, i, te], i ≤ sub.length, 20 * (sub.length - i) + 5,
      [Assn.list sP sub, Assn.list cP (baseCasePrefix sub col i)]⟩) with te
  · have he_lt : sub[i]'hhi < col.length := hsub _ (List.getElem_mem hhi)
    sep_run
    rw [baseCasePrefix, List.getD_eq_getElem sub 0 hhi]
  · sep_run
    · refine ⟨(length_baseCasePrefix sub col sub.length).symm, fun e he hnot => ?_⟩
      rw [baseCasePrefix_getD_le sub col sub.length le_rfl e he, List.take_length,
        ite_eq_right_iff.mpr fun h => absurd h hnot]
    · intro e he
      rw [baseCasePrefix_getD_le sub col sub.length le_rfl e (hsub e he), List.take_length,
        ite_eq_left_iff.mpr fun h => absurd he h]

/-! ### 2. Shifting `sub₂` colors (`bipShiftSub2Prog`) -/

/-- Pure prefix model of `bipShiftSub2Prog`: adds `kappa` to `col[sub2[j]]` for `j < i`. -/
def shiftSub2Prefix (sub2 : List ℕ) (kappa : ℕ) (col : List ℕ) : ℕ → List ℕ
  | 0 => col
  | i + 1 =>
    let cur := shiftSub2Prefix sub2 kappa col i
    let e := sub2.getD i 0
    cur.set e (cur.getD e 0 + kappa)

@[simp, sep_len] theorem length_shiftSub2Prefix (sub2 : List ℕ) (kappa : ℕ) (col : List ℕ) (i : ℕ) :
    (shiftSub2Prefix sub2 kappa col i).length = col.length := by
  induction i with
  | zero => rfl
  | succ k ih => simp [shiftSub2Prefix, ih]

theorem shiftSub2Prefix_getD (sub2 : List ℕ) (kappa : ℕ) (col : List ℕ) (hnd : sub2.Nodup) :
    ∀ i, i ≤ sub2.length → ∀ e < col.length,
      (shiftSub2Prefix sub2 kappa col i).getD e 0 =
        if e ∈ sub2.take i then col.getD e 0 + kappa else col.getD e 0
  | 0, _, e, _ => by simp [shiftSub2Prefix]
  | i + 1, hi, e, he => by
    unfold shiftSub2Prefix
    dsimp only
    have hi' : i < sub2.length := by omega
    have hlen := length_shiftSub2Prefix sub2 kappa col i
    have htake : sub2.take (i + 1) = sub2.take i ++ [sub2[i]'hi'] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hget : sub2.getD i 0 = sub2[i]'hi' := List.getD_eq_getElem sub2 0 hi'
    rw [hget]
    by_cases heq : e = sub2[i]'hi'
    · subst heq
      have hnot_prev : sub2[i]'hi' ∉ sub2.take i := fun hm => by
        obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
        have hj_lt : j < i := by simp at hj; omega
        have hgetj : (sub2.take i)[j]'hj = sub2[j]'(by omega) := List.getElem_take
        rw [hgetj] at hje
        have := (List.Nodup.getElem_inj_iff hnd).mp hje
        omega
      rw [List.getD_eq_getElem _ _ (by simp [hlen, he]), List.getElem_set_self,
          shiftSub2Prefix_getD sub2 kappa col hnd i (by omega) _ he,
          ite_eq_right_iff.mpr fun h => absurd h hnot_prev,
          ite_eq_left (by rw [htake]; exact List.mem_append_right _ (List.mem_singleton_self _))]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, he]),
          List.getElem_set_ne (Ne.symm heq), ← List.getD_eq_getElem _ _ (by omega),
          shiftSub2Prefix_getD sub2 kappa col hnd i (by omega) e he]
      by_cases hm : e ∈ sub2.take i
      · rw [ite_eq_left hm, ite_eq_left (by rw [htake]; exact List.mem_append_left _ hm)]
      · rw [ite_eq_right hm, ite_eq_right (by
          rw [htake]; intro h; rcases List.mem_append.mp h with h1 | h2
          · exact hm h1
          · exact heq (List.mem_singleton.mp h2))]

/-- Shift every color on `sub2[0 .. m2 - 1]` up by `kappa`. -/
wram_def bipShiftSub2Prog (sub2, m2, kappa, col) {
  for i in 0 .. m2 {
    e := mem[sub2 + i]
    c := mem[col + e]
    mem[col + e] := c + kappa
  }
  return 0
}

def bipShiftSub2Spec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun ⟨sub2, kappa, col⟩ args => ⨆ (s2P : ℕ) (cP : ℕ),
    ⌜args = [s2P, sub2.length, kappa, cP] ∧
      sub2.Nodup ∧
      (∀ e ∈ sub2, e < col.length ∧ col.getD e 0 + kappa < 2 ^ w) ∧
      sub2.length + 1 < 2 ^ w ∧ kappa < 2 ^ w⌝ *
    Assn.list s2P sub2 * Assn.list cP col
  post := fun ⟨sub2, kappa, col⟩ args r => ⨆ (s2P : ℕ) (cP : ℕ) (col' : List ℕ),
    ⌜args = [s2P, sub2.length, kappa, cP] ∧ r = 0 ∧
      col'.length = col.length ∧
      ∀ e < col.length, col'.getD e 0 =
        if e ∈ sub2 then col.getD e 0 + kappa else col.getD e 0⌝ *
    Assn.list s2P sub2 * Assn.list cP col'

def bipShiftSub2Cost (m2 : ℕ) : ℕ := 40 * m2 + 20

theorem bipShiftSub2Prog_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipShiftSub2Prog) :
    Meets w p f ((bipShiftSub2Spec w).withCost fun x _ => bipShiftSub2Cost x.1.length) := by
  sep_enter ⟨sub2, kappa, col⟩ with hnd hsub2 hmw hkw
  have hcost : bipShiftSub2Cost sub2.length = 40 * sub2.length + 20 := rfl
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[s2P, sub2.length, kappa, cP, i, t.1, t.2], i ≤ sub2.length, 30 * (sub2.length - i) + 5,
      [Assn.list s2P sub2, Assn.list cP (shiftSub2Prefix sub2 kappa col i)]⟩) with ⟨te, tc⟩
  · have he_lt : sub2[i]'hhi < col.length := (hsub2 _ (List.getElem_mem hhi)).1
    have hnot_prev : sub2[i]'hhi ∉ sub2.take i := fun hm => by
      obtain ⟨j, hj, hje⟩ := List.getElem_of_mem hm
      have hj_lt : j < i := by simp at hj; omega
      have hgetj : (sub2.take i)[j]'hj = sub2[j]'(by omega) := List.getElem_take
      rw [hgetj] at hje
      have := (List.Nodup.getElem_inj_iff hnd).mp hje
      omega
    have hval_eq : (shiftSub2Prefix sub2 kappa col i)[sub2[i]'hhi]'(by simp [he_lt]) =
        col.getD (sub2[i]'hhi) 0 := by
      rw [← List.getD_eq_getElem _ _ (by simp [he_lt]),
          shiftSub2Prefix_getD sub2 kappa col hnd i (by omega) _ he_lt,
          ite_eq_right_iff.mpr fun h => absurd h hnot_prev]
    have hsum_lt : (shiftSub2Prefix sub2 kappa col i)[sub2[i]'hhi]'(by simp [he_lt]) + kappa < 2 ^ w := by
      rw [hval_eq]; exact (hsub2 _ (List.getElem_mem hhi)).2
    sep_run
    rw [hc, shiftSub2Prefix, List.getD_eq_getElem sub2 0 hhi,
        List.getD_eq_getElem _ _ (by simp [he_lt])]
  · sep_run
    intro e he
    rw [shiftSub2Prefix_getD sub2 kappa col hnd sub2.length le_rfl e he, List.take_length]

/-! ### 3. Counting color classes (`bipCountColorsProg`) and finding two least (`bipFindTwoLeastProg`) -/

/-- Pure prefix count array `cnt[c] = |{j < i | col[sub[j]] = c}|` for `c ≤ K`. -/
def countColorsPrefix (sub col : List ℕ) (K i : ℕ) : List ℕ :=
  List.ofFn fun c : Fin (K + 1) => ((sub.take i).filter fun e => col.getD e 0 = c.1).length

@[simp, sep_len] theorem length_countColorsPrefix (sub col : List ℕ) (K i : ℕ) :
    (countColorsPrefix sub col K i).length = K + 1 := by
  simp [countColorsPrefix]

theorem countColorsPrefix_getElem (sub col : List ℕ) (K i c : ℕ) (hc : c < K + 1) :
    (countColorsPrefix sub col K i)[c]'(by simp [hc]) =
      ((sub.take i).filter fun e => col.getD e 0 = c).length := by
  change (List.ofFn fun c : Fin (K + 1) =>
    ((sub.take i).filter fun e => col.getD e 0 = c.1).length)[c]'(by simp [hc]) = _
  rw [List.getElem_ofFn]

theorem countColorsPrefix_zero (sub col : List ℕ) (K : ℕ) :
    countColorsPrefix sub col K 0 = List.replicate (K + 1) 0 := by
  refine List.ext_getElem (by simp) fun j hj _ => ?_
  have hjK : j < K + 1 := by simpa using hj
  rw [countColorsPrefix_getElem sub col K 0 j hjK, List.getElem_replicate]
  simp

theorem countColorsPrefix_step {sub col : List ℕ} {K i : ℕ} (hi : i < sub.length)
    (hc : col.getD (sub[i]'hi) 0 ≤ K) :
    let cur := countColorsPrefix sub col K i
    let c := col.getD (sub[i]'hi) 0
    cur.set c (cur[c]'(by simp [cur]; omega) + 1) = countColorsPrefix sub col K (i + 1) := by
  intro cur c
  have htake : sub.take (i + 1) = sub.take i ++ [sub[i]'hi] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  refine List.ext_getElem (by simp [cur]) fun j hj _ => ?_
  have hjK : j < K + 1 := by simpa [cur] using hj
  rw [countColorsPrefix_getElem sub col K (i + 1) j hjK, htake, List.filter_append]
  by_cases hcj : c = j
  · subst hcj
    rw [List.getElem_set_self, List.length_append, List.filter_cons]
    simp only [c, decide_true, ↓reduceIte, List.filter_nil, List.length_singleton]
    rw [countColorsPrefix_getElem sub col K i _ hjK]
  · rw [List.getElem_set_ne hcj, List.length_append, List.filter_cons]
    simp only [show decide (col.getD (sub[i]'hi) 0 = j) = false from decide_eq_false hcj,
      Bool.false_eq_true, ↓reduceIte, List.filter_nil, List.length_nil, Nat.add_zero]
    rw [countColorsPrefix_getElem sub col K i j hjK]

/-- Count frequencies of `col[sub[i]]` into `cnt[0 .. K]`. -/
wram_def bipCountColorsProg (sub, m', col, cnt) {
  for i in 0 .. m' {
    e := mem[sub + i]
    c := mem[col + e]
    mem[cnt + c] := mem[cnt + c] + 1
  }
  return 0
}

def bipCountColorsSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun ⟨sub, col, K⟩ args => ⨆ (sP : ℕ) (cP : ℕ) (cntP : ℕ),
    ⌜args = [sP, sub.length, cP, cntP] ∧
      (∀ e ∈ sub, e < col.length ∧ col.getD e 0 ≤ K) ∧
      sub.length + 1 < 2 ^ w⌝ *
    Assn.list sP sub * Assn.list cP col * Assn.list cntP (List.replicate (K + 1) 0)
  post := fun ⟨sub, col, K⟩ args r => ⨆ (sP : ℕ) (cP : ℕ) (cntP : ℕ),
    ⌜args = [sP, sub.length, cP, cntP] ∧ r = 0⌝ *
    Assn.list sP sub * Assn.list cP col * Assn.list cntP (countColorsPrefix sub col K sub.length)

def bipCountColorsCost (m' : ℕ) : ℕ := 45 * m' + 20

theorem bipCountColorsProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipCountColorsProg) :
    Meets w p f ((bipCountColorsSpec w).withCost fun x _ => bipCountColorsCost x.1.length) := by
  sep_enter ⟨sub, col, K⟩ with hsub hmw
  have hcost : bipCountColorsCost sub.length = 45 * sub.length + 20 := rfl
  rw [← countColorsPrefix_zero sub col K]
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[sP, sub.length, cP, cntP, i, t.1, t.2], i ≤ sub.length, 35 * (sub.length - i) + 5,
      [Assn.list sP sub, Assn.list cP col, Assn.list cntP (countColorsPrefix sub col K i)]⟩) with ⟨te, tc⟩
  · have hmem := hsub _ (List.getElem_mem hhi)
    have hce_eq : col[sub[i]'hhi]'hmem.1 = col.getD (sub[i]'hhi) 0 :=
      (List.getD_eq_getElem col 0 hmem.1).symm
    have hce_le : col[sub[i]'hhi]'hmem.1 ≤ K := by rw [hce_eq]; exact hmem.2
    have hval_le : (countColorsPrefix sub col K i)[col[sub[i]'hhi]'hmem.1]'(by simp; omega) ≤ i := by
      rw [countColorsPrefix_getElem sub col K i _ (by omega)]
      exact le_trans (List.length_filter_le _ _) (by simp)
    sep_run
    subst hc
    have hstep := countColorsPrefix_step hhi hmem.2
    have h1 : col[sub[i]'hhi]'hmem.1 = col.getD (sub[i]'hhi) 0 := hce_eq
    simpa only [← h1] using hstep
  · sep_run

/-- Scan `cnt[3 .. K]` starting from `(c1, c2) = findTwoLeastLoop cnt 2` and write sorted `(a, b)`
into `out2[0 .. 1]` (leaving `cnt` intact for the caller to zero). -/
wram_def bipFindTwoLeastScan (K, cnt, c1, c2, out2) {
  for c in 3 .. K + 1 {
    vc := mem[cnt + c]
    vc1 := mem[cnt + c1]
    if vc < vc1 {
      c2 := c1
      c1 := c
    } else {
      vc2 := mem[cnt + c2]
      if vc < vc2 {
        c2 := c
      }
    }
  }
  if c1 < c2 {
    mem[out2] := c1
    mem[out2 + 1] := c2
  } else {
    mem[out2] := c2
    mem[out2 + 1] := c1
  }
  return 0
}

def bipFindTwoLeastScanSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun ⟨K, cnt⟩ args => ⨆ (cntP : ℕ) (out2 : ℕ),
    ⌜args = [K, cntP, (findTwoLeastLoop cnt 2).1, (findTwoLeastLoop cnt 2).2, out2] ∧
      2 ≤ K ∧ cnt.length = K + 1 ∧ K + 2 < 2 ^ w⌝ *
    Assn.list cntP cnt * (out2 ↦ 0) * (out2 + 1 ↦ 0)
  post := fun ⟨K, cnt⟩ args r => ⨆ (cntP : ℕ) (out2 : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [K, cntP, (findTwoLeastLoop cnt 2).1, (findTwoLeastLoop cnt 2).2, out2] ∧ r = 0 ∧
      1 ≤ a ∧ a < b ∧ b ≤ K ∧
      ∀ γ, 1 ≤ γ → γ ≤ K → γ ≠ a → γ ≠ b →
        cnt.getD a 0 ≤ cnt.getD γ 0 ∧ cnt.getD b 0 ≤ cnt.getD γ 0⌝ *
    Assn.list cntP cnt * (out2 ↦ a) * (out2 + 1 ↦ b)

def bipFindTwoLeastScanCost (K : ℕ) : ℕ := 65 * K + 80

theorem bipFindTwoLeastScan_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipFindTwoLeastScan) :
    Meets w p f ((bipFindTwoLeastScanSpec w).withCost fun x _ => bipFindTwoLeastScanCost x.1) := by
  sep_enter ⟨K, cnt⟩ with hK2 hlen hKw
  have hcost : bipFindTwoLeastScanCost K = 65 * K + 80 := rfl
  sep_words
  sep_for (fun c (t : ℕ × ℕ × ℕ) =>
    let pr := findTwoLeastLoop cnt (c - 1)
    ⟨[K, cntP, pr.1, pr.2, out2, c, t.1, t.2.1, t.2.2],
     3 ≤ c ∧ c ≤ K + 1,
     50 * (K + 1 - c) + 45,
     [Assn.list cntP cnt, out2 ↦ 0, out2 + 1 ↦ 0]⟩) with ⟨tvc, tvc1, tvc2⟩
  · have hsp := findTwoLeastLoop_spec cnt (c - 1) (by omega)
    have hstep_eq : findTwoLeastLoop cnt c =
        findTwoLeastStep cnt (findTwoLeastLoop cnt (c - 1)).1 (findTwoLeastLoop cnt (c - 1)).2 c := by
      obtain ⟨k, rfl⟩ : ∃ k, c = k + 3 := ⟨c - 3, by omega⟩
      rfl
    have hc_lt : c < cnt.length := by omega
    have hc1_lt : (findTwoLeastLoop cnt (c - 1)).1 < cnt.length := by omega
    have hc2_lt : (findTwoLeastLoop cnt (c - 1)).2 < cnt.length := by omega
    sep_run
    all_goals
      try rw [Nat.add_sub_cancel, hstep_eq, findTwoLeastStep]
      try rw [List.getD_eq_getElem cnt 0 hc_lt]
      try rw [List.getD_eq_getElem cnt 0 hc1_lt]
      try rw [List.getD_eq_getElem cnt 0 hc2_lt]
      split_ifs <;> try omega
  · have hsp := findTwoLeastLoop_spec cnt K hK2
    rw [Nat.add_sub_cancel] at *
    sep_run
    · intro γ h1 h2 hne1 hne2
      exact ⟨le_trans hsp.2.2.2.2.2.1 (hsp.2.2.2.2.2.2 γ h1 h2 hne1 hne2),
        hsp.2.2.2.2.2.2 γ h1 h2 hne1 hne2⟩
    · intro γ h1 h2 hne1 hne2
      exact ⟨hsp.2.2.2.2.2.2 γ h1 h2 hne2 hne1,
        le_trans hsp.2.2.2.2.2.1 (hsp.2.2.2.2.2.2 γ h1 h2 hne2 hne1)⟩

/-- Wrapper initializing `(c1, c2)` from `cnt[1], cnt[2]`, calling `bipFindTwoLeastScan`, and
zeroing `cnt[0 .. K]`. -/
wram_def bipFindTwoLeastProg (fScan : ℕ) (K, cnt, out2) {
  v1 := mem[cnt + 1]
  v2 := mem[cnt + 2]
  c1 := 1
  c2 := 2
  if v2 < v1 {
    c1 := 2
    c2 := 1
  }
  r := fScan(K, cnt, c1, c2, out2)
  for c in 0 .. K + 1 {
    mem[cnt + c] := 0
  }
  return 0
}

def bipFindTwoLeastSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun ⟨K, cnt⟩ args => ⨆ (cntP : ℕ) (out2 : ℕ),
    ⌜args = [K, cntP, out2] ∧ 2 ≤ K ∧ cnt.length = K + 1 ∧ K + 2 < 2 ^ w⌝ *
    Assn.list cntP cnt * (out2 ↦ 0) * (out2 + 1 ↦ 0)
  post := fun ⟨K, cnt⟩ args r => ⨆ (cntP : ℕ) (out2 : ℕ) (a : ℕ) (b : ℕ),
    ⌜args = [K, cntP, out2] ∧ r = 0 ∧
      1 ≤ a ∧ a < b ∧ b ≤ K ∧
      ∀ γ, 1 ≤ γ → γ ≤ K → γ ≠ a → γ ≠ b →
        cnt.getD a 0 ≤ cnt.getD γ 0 ∧ cnt.getD b 0 ≤ cnt.getD γ 0⌝ *
    Assn.list cntP (List.replicate (K + 1) 0) * (out2 ↦ a) * (out2 + 1 ↦ b)

def bipFindTwoLeastCost (K : ℕ) : ℕ := 95 * K + 170

theorem bipFindTwoLeastProg_meets {w : ℕ} {p : Program} {f fScan : ℕ}
    (hp : p.procs[f]? = some (bipFindTwoLeastProg fScan))
    (hScan : Meets w p fScan ((bipFindTwoLeastScanSpec w).withCost fun x _ => bipFindTwoLeastScanCost x.1)) :
    Meets w p f ((bipFindTwoLeastSpec w).withCost fun x _ => bipFindTwoLeastCost x.1) := by
  sep_enter ⟨K, cnt⟩ with hK2 hlen hKw
  have hcost : bipFindTwoLeastCost K = 95 * K + 170 := rfl
  have hscost : bipFindTwoLeastScanCost K = 65 * K + 80 := rfl
  sep_words
  have h1_lt : 1 < cnt.length := by omega
  have h2_lt : 2 < cnt.length := by omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  · sep_step; sep_step; sep_step
    have hpr : findTwoLeastLoop cnt 2 = (2, 1) := by
      simp only [findTwoLeastLoop]
      rw [List.getD_eq_getElem cnt 0 h1_lt, List.getD_eq_getElem cnt 0 h2_lt,
          ite_eq_right (by omega : ¬ (cnt[1]'h1_lt ≤ cnt[2]'h2_lt))]
    have h1 : (2 : ℕ) = (findTwoLeastLoop cnt 2).1 := by rw [hpr]
    have h2 : (1 : ℕ) = (findTwoLeastLoop cnt 2).2 := by rw [hpr]
    sep_step from (K, cnt) with ha1 hab hbK hmin
    sep_for (fun c =>
      ⟨[K, cntP, out2, cnt[1]'h1_lt, cnt[2]'h2_lt, 2, 1, 0, c], c ≤ K + 1, 15 * (K + 1 - c) + 5,
       [Assn.list cntP (List.replicate c 0 ++ cnt.drop c), out2 ↦ a, out2 + 1 ↦ b]⟩)
    · sep_run
      exact set_replicate_append_drop (by omega)
    · sep_run
      simp [hlen]
  · sep_step
    have hpr : findTwoLeastLoop cnt 2 = (1, 2) := by
      simp only [findTwoLeastLoop]
      rw [List.getD_eq_getElem cnt 0 h1_lt, List.getD_eq_getElem cnt 0 h2_lt,
          ite_eq_left (by omega : cnt[1]'h1_lt ≤ cnt[2]'h2_lt)]
    have h1 : (1 : ℕ) = (findTwoLeastLoop cnt 2).1 := by rw [hpr]
    have h2 : (2 : ℕ) = (findTwoLeastLoop cnt 2).2 := by rw [hpr]
    sep_step from (K, cnt) with ha1 hab hbK hmin
    sep_for (fun c =>
      ⟨[K, cntP, out2, cnt[1]'h1_lt, cnt[2]'h2_lt, 1, 2, 0, c], c ≤ K + 1, 15 * (K + 1 - c) + 5,
       [Assn.list cntP (List.replicate c 0 ++ cnt.drop c), out2 ↦ a, out2 + 1 ↦ b]⟩)
    · sep_run
      exact set_replicate_append_drop (by omega)
    · sep_run
      simp [hlen]

/-! ### 4. Extracting local endpoints (`bipExtractEndsProg`) -/

/-- Extract `localUList es sub` and `localVList es sub` into `locU` and `locV`. -/
wram_def bipExtractEndsProg (edges, sub, m', locU, locV) {
  for i in 0 .. m' {
    e := mem[sub + i]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    mem[locU + i] := u
    mem[locV + i] := v
  }
  return 0
}

def bipExtractEndsSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨_, es, sub⟩ args => ⨆ (eP : ℕ) (sP : ℕ) (uP : ℕ) (vP : ℕ),
    ⌜args = [eP, sP, sub.length, uP, vP] ∧
      (∀ e ∈ sub, e < es.length) ∧
      sub.length + 1 < 2 ^ w⌝ *
    Assn.list eP (edgeCells (toNatEdges es)) *
    Assn.list sP sub *
    Assn.free uP sub.length *
    Assn.free vP sub.length
  post := fun ⟨_, es, sub⟩ args r => ⨆ (eP : ℕ) (sP : ℕ) (uP : ℕ) (vP : ℕ),
    ⌜args = [eP, sP, sub.length, uP, vP] ∧ r = 0⌝ *
    Assn.list eP (edgeCells (toNatEdges es)) *
    Assn.list sP sub *
    Assn.list uP (localUList es sub) *
    Assn.list vP (localVList es sub)

def bipExtractEndsCost (m' : ℕ) : ℕ := 55 * m' + 20

theorem bipExtractEndsProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bipExtractEndsProg) :
    Meets w p f ((bipExtractEndsSpec w).withCost fun x _ => bipExtractEndsCost x.2.2.length) := by
  sep_enter ⟨n, es, sub⟩ with hsub hmw
  have hcost : bipExtractEndsCost sub.length = 55 * sub.length + 20 := rfl
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have hu0 : Assn.free uP sub.length =
      Assn.list uP ((localUList es sub).take 0 ++ List.replicate (sub.length - 0) 0) := by
    simp [Assn.free]
  have hv0 : Assn.free vP sub.length =
      Assn.list vP ((localVList es sub).take 0 ++ List.replicate (sub.length - 0) 0) := by
    simp [Assn.free]
  sep_apply hu0.le
  sep_apply hv0.le
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
    ⟨[eP, sP, sub.length, uP, vP, i, t.1, t.2.1, t.2.2], i ≤ sub.length, 45 * (sub.length - i) + 5,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list sP sub,
       Assn.list uP ((localUList es sub).take i ++ List.replicate (sub.length - i) 0),
       Assn.list vP ((localVList es sub).take i ++ List.replicate (sub.length - i) 0)]⟩) with ⟨te, tu, tv⟩
  · have he_lt : sub[i]'hhi < es.length := hsub _ (List.getElem_mem hhi)
    have hu_eq : (edgeCells (toNatEdges es))[sub[i]'hhi + sub[i]'hhi]'(by wr_omega) =
        (localUList es sub)[i]'(by simp [hhi]) := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt),
          (toNatEdges_getD he_lt).1, localUList_getElem hsub hhi]
    have hv_eq : (edgeCells (toNatEdges es))[sub[i]'hhi + sub[i]'hhi + 1]'(by wr_omega) =
        (localVList es sub)[i]'(by simp [hhi]) := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt),
          (toNatEdges_getD he_lt).2, localVList_getElem hsub hhi]
    sep_run
    · rw [hu, hu_eq]
      simpa [length_localUList] using set_take_append_replicate (xs := localUList es sub) (by simp [hhi])
    · rw [hv, hv_eq]
      simpa [length_localVList] using set_take_append_replicate (xs := localVList es sub) (by simp [hhi])
  · sep_run

/-! ### 5. Compacting still-uncolored edges of `U` (`bipCompactUProg`) -/

/-- Pure filter of `uList` keeping only edges `e` with `χ e = none`. -/
def filterUncolList {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) : List ℕ :=
  uList.filter fun e => if h : e < m then decide (χ ⟨e, h⟩ = none) else false

@[simp] theorem filterUncolList_nil {m : ℕ} (χ : Fin m → Option ℕ) :
    filterUncolList χ [] = [] := rfl

theorem filterUncolList_nodup {m : ℕ} (χ : Fin m → Option ℕ) {uList : List ℕ}
    (hnd : uList.Nodup) : (filterUncolList χ uList).Nodup :=
  hnd.filter _

theorem filterUncolList_subset {m : ℕ} (χ : Fin m → Option ℕ) {uList : List ℕ} :
    ∀ e ∈ filterUncolList χ uList, e ∈ uList := fun _ he =>
  (List.mem_filter.mp he).1

theorem filterUncolList_length_le {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) :
    (filterUncolList χ uList).length ≤ uList.length :=
  List.length_filter_le _ _

theorem mem_filterUncolList_iff {m : ℕ} {χ : Fin m → Option ℕ} {uList : List ℕ}
    {e : ℕ} (he : e < m) :
    e ∈ filterUncolList χ uList ↔ e ∈ uList ∧ χ ⟨e, he⟩ = none := by
  simp [filterUncolList, he]

theorem edgeFinsetOfList_filterUncol {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) :
    edgeFinsetOfList m (filterUncolList χ uList) =
      (edgeFinsetOfList m uList).filter fun e => χ e = none := by
  ext e
  simp only [mem_edgeFinsetOfList_iff, Finset.mem_filter, mem_filterUncolList_iff e.2]

/-- Compact `uBuf[0 .. uLen - 1]` in place, keeping only edges `e` with `fGetColor(baseH, e) == 0`,
zeroing `uBuf[newLen .. uLen - 1]`, and returning `newLen`. -/
wram_def bipCompactUProg (fGetColor : ℕ) (baseH, uBuf, uLen) {
  k := 0
  for i in 0 .. uLen {
    e := mem[uBuf + i]
    c := fGetColor(baseH, e)
    if c == 0 {
      mem[uBuf + k] := e
      k := k + 1
    }
  }
  for j in k .. uLen {
    mem[uBuf + j] := 0
  }
  return k
}

def bipCompactUSpec (w : ℕ) :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × List ℕ) where
  pre := fun ⟨cfg, G, χ, uList⟩ args => ⨆ (h : ℕ) (uPtr : ℕ),
    ⌜args = [h, uPtr, uList.length] ∧
      (∀ e ∈ uList, e < cfg.m) ∧
      uList.length + 1 < 2 ^ w⌝ *
    bipBase h cfg G χ * Assn.list uPtr uList
  post := fun ⟨cfg, G, χ, uList⟩ args k =>
    let kept := filterUncolList χ uList
    ⨆ (h : ℕ) (uPtr : ℕ),
      ⌜args = [h, uPtr, uList.length] ∧ k = kept.length⌝ *
      bipBase h cfg G χ *
      Assn.list uPtr (kept ++ List.replicate (uList.length - kept.length) 0)

def bipCompactUCost (uLen : ℕ) : ℕ := 95 * uLen + 45

/-- Deterministic buffer state after `i` turns of `bipCompactUProg`'s compaction loop. -/
def compactPrefix {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) : ℕ → List ℕ
  | 0 => uList
  | i + 1 =>
    let prev := compactPrefix χ uList i
    let kept := filterUncolList χ (uList.take i)
    let e := uList.getD i 0
    if h1 : e < m then
      if χ ⟨e, h1⟩ = none then prev.set kept.length e else prev
    else prev

@[simp, sep_len] theorem length_compactPrefix {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) (i : ℕ) :
    (compactPrefix χ uList i).length = uList.length := by
  induction i with
  | zero => rfl
  | succ k ih => unfold compactPrefix; dsimp only; split_ifs <;> simp [ih]

theorem compactPrefix_spec {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) :
    ∀ i, i ≤ uList.length →
      (compactPrefix χ uList i).take (filterUncolList χ (uList.take i)).length =
        filterUncolList χ (uList.take i) ∧
      (compactPrefix χ uList i).drop i = uList.drop i
  | 0, _ => by simp [compactPrefix, filterUncolList]
  | i + 1, hi => by
    have hi' : i < uList.length := by omega
    have ih := compactPrefix_spec χ uList i (by omega)
    set prev := compactPrefix χ uList i
    set kept := filterUncolList χ (uList.take i)
    have hprev_len : prev.length = uList.length := length_compactPrefix χ uList i
    have hkept_le : kept.length ≤ i :=
      le_trans (filterUncolList_length_le χ (uList.take i))
        (le_of_eq (List.length_take_of_le (by omega)))
    have htake : uList.take (i + 1) = uList.take i ++ [uList[i]'hi'] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hget : uList.getD i 0 = uList[i]'hi' := List.getD_eq_getElem uList 0 hi'
    have hdrop_step : ∀ j (hj : j < uList.length - (i + 1)),
        prev[i + 1 + j]'(by omega) = uList[i + 1 + j]'(by omega) := fun j hj => by
      have h1 := congrArg (·[j + 1]?) ih.2
      rw [List.getElem?_eq_getElem (by simp [hprev_len]; omega),
          List.getElem?_eq_getElem (by simp; omega)] at h1
      have h2 := Option.some.inj h1
      simpa [List.getElem_drop, Nat.add_assoc, Nat.add_comm 1 j] using h2
    unfold compactPrefix; dsimp only; rw [hget]
    by_cases h1 : uList[i]'hi' < m
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : χ ⟨uList[i]'hi', h1⟩ = none
      · simp only [h2, ↓reduceIte]
        have hkept' : filterUncolList χ (uList.take (i + 1)) = kept ++ [uList[i]'hi'] := by
          unfold kept filterUncolList
          rw [htake, List.filter_append]
          simp [h1, h2]
        rw [hkept']
        constructor
        · refine List.ext_getElem (by simp; omega) fun j hj _ => ?_
          have hj' : j < kept.length + 1 := by
            have hplen : (prev.set kept.length (uList[i]'hi')).length = uList.length := by simp [hprev_len]
            rw [List.length_take, hplen] at hj
            have hkl : (kept ++ [uList[i]'hi']).length = kept.length + 1 := by simp
            rw [hkl, Nat.min_eq_left (by omega)] at hj
            exact hj
          rw [List.getElem_take]
          by_cases hjk : j = kept.length
          · subst hjk; rw [List.getElem_set_self, List.getElem_append_right le_rfl]; simp
          · have hjlt : j < kept.length := by omega
            rw [List.getElem_set_ne (Ne.symm hjk), List.getElem_append_left hjlt]
            have htk := congrArg (·[j]?) ih.1
            rw [List.getElem?_eq_getElem (by simp [hprev_len]; omega),
                List.getElem?_eq_getElem hjlt] at htk
            simpa [List.getElem_take] using Option.some.inj htk
        · refine List.ext_getElem (by simp) fun j hj _ => ?_
          have hj' : j < uList.length - (i + 1) := by simpa [hprev_len] using hj
          have hkl_le : (filterUncolList χ (uList.take i)).length ≤ i := hkept_le
          rw [List.getElem_drop, List.getElem_drop, List.getElem_set_ne (by omega)]
          exact hdrop_step j hj'
      · simp only [h2, ↓reduceIte]
        have hkept' : filterUncolList χ (uList.take (i + 1)) = kept := by
          unfold kept filterUncolList
          rw [htake, List.filter_append]
          simp [h1, h2]
        rw [hkept']
        refine ⟨ih.1, List.ext_getElem (by simp) fun j hj _ => ?_⟩
        have hj' : j < uList.length - (i + 1) := by simpa [hprev_len] using hj
        rw [List.getElem_drop, List.getElem_drop]
        exact hdrop_step j hj'
    · simp only [h1, ↓reduceDIte]
      have hkept' : filterUncolList χ (uList.take (i + 1)) = kept := by
        unfold kept filterUncolList
        rw [htake, List.filter_append]
        simp [h1]
      rw [hkept']
      refine ⟨ih.1, List.ext_getElem (by simp) fun j hj _ => ?_⟩
      have hj' : j < uList.length - (i + 1) := by simpa [hprev_len] using hj
      rw [List.getElem_drop, List.getElem_drop]
      exact hdrop_step j hj'

/-- Length of `filterUncolList χ (uList.take i)`, definitionally `0` at `i = 0`. -/
def compactKeptLen {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => (filterUncolList χ (uList.take (i + 1))).length

theorem compactKeptLen_eq {m : ℕ} (χ : Fin m → Option ℕ) (uList : List ℕ) (i : ℕ) :
    compactKeptLen χ uList i = (filterUncolList χ (uList.take i)).length := by
  cases i <;> rfl

theorem bipCompactUProg_meets {w : ℕ} {p : Program} {f fGetColor : ℕ}
    (hp : p.procs[f]? = some (bipCompactUProg fGetColor))
    (hGet : Meets w p fGetColor (bipBaseGetColorSpec.withCost fun _ _ => 25)) :
    Meets w p f ((bipCompactUSpec w).withCost fun x _ => bipCompactUCost x.2.2.2.length) := by
  sep_enter ⟨cfg, G, χ, uList⟩ with hlt huw
  have hcost : bipCompactUCost uList.length = 95 * uList.length + 45 := rfl
  sep_words
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[h, uPtr, uList.length, compactKeptLen χ uList i, i, t.1, t.2, 0],
     i ≤ uList.length,
     60 * (uList.length - i) + 25 * uList.length + 25,
     [bipBase h cfg G χ, Assn.list uPtr (compactPrefix χ uList i)]⟩) with ⟨te, tc⟩
  · have he_lt : uList[i]'hhi < cfg.m := hlt _ (List.getElem_mem hhi)
    have hcp := compactPrefix_spec χ uList i (by omega)
    have hkl_eq : compactKeptLen χ uList i = (filterUncolList χ (uList.take i)).length :=
      compactKeptLen_eq χ uList i
    have hkept_le : compactKeptLen χ uList i ≤ i := by
      rw [hkl_eq]
      exact le_trans (filterUncolList_length_le χ (uList.take i))
        (le_of_eq (List.length_take_of_le (by omega)))
    have hidx_eq : (compactPrefix χ uList i)[i]'(by simp [hhi]) = uList[i]'hhi := by
      have h1 := congrArg (·[0]?) hcp.2
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at h1
      simpa [List.getElem_drop] using Option.some.inj h1
    have htake : uList.take (i + 1) = uList.take i ++ [uList[i]'hhi] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hhi]; rfl
    sep_step
    rw [hidx_eq] at he
    have he_lt' : e < cfg.m := he ▸ he_lt
    sep_step from ⟨cfg, G, χ⟩
    have hc_eq : c = optColorWord (χ ⟨uList[i]'hhi, he_lt⟩) := by
      have h1 := h_1 he_lt'
      simpa [he] using h1
    sep_step
    · have hnone : χ ⟨uList[i]'hhi, he_lt⟩ = none := by
        cases hχ : χ ⟨uList[i]'hhi, he_lt⟩ with
        | none => rfl
        | some colv =>
          have hc1 : 1 ≤ colv := (hwords_3.1 ⟨uList[i]'hhi, he_lt⟩
            (by rw [hwords_2]; exact Finset.mem_univ _) colv hχ).1
          rw [hc_eq, hχ] at hcond; change colv = 0 at hcond; omega
      have hkept_succ : filterUncolList χ (uList.take (i + 1)) =
          filterUncolList χ (uList.take i) ++ [uList[i]'hhi] := by
        unfold filterUncolList; rw [htake, List.filter_append]; simp [he_lt, hnone]
      have hcp_succ : (compactPrefix χ uList i).set
            (compactKeptLen χ uList i) (uList[i]'hhi) =
          compactPrefix χ uList (i + 1) := by
        rw [hkl_eq]
        conv_rhs => unfold compactPrefix
        dsimp only
        rw [List.getD_eq_getElem uList 0 hhi]
        simp only [he_lt, ↓reduceDIte, hnone, ↓reduceIte]
      sep_run
      rw [hkl_eq, compactKeptLen_eq, hkept_succ]; simp
    · have hsome : χ ⟨uList[i]'hhi, he_lt⟩ ≠ none := fun h => by
        rw [hc_eq, h] at hcond; exact hcond rfl
      have hkept_succ : filterUncolList χ (uList.take (i + 1)) =
          filterUncolList χ (uList.take i) := by
        unfold filterUncolList; rw [htake, List.filter_append]; simp [he_lt, hsome]
      have hcp_succ : compactPrefix χ uList i = compactPrefix χ uList (i + 1) := by
        conv_rhs => unfold compactPrefix
        dsimp only
        rw [List.getD_eq_getElem uList 0 hhi]
        simp only [he_lt, ↓reduceDIte, hsome, ↓reduceIte]
      sep_run
      rw [hkl_eq, compactKeptLen_eq, hkept_succ]
  · rw [compactKeptLen_eq, List.take_length]
    set kept := filterUncolList χ uList
    set finBuf := compactPrefix χ uList uList.length
    have hfin_len : finBuf.length = uList.length := length_compactPrefix χ uList uList.length
    have hkept_le : kept.length ≤ uList.length := filterUncolList_length_le χ uList
    have htake_eq : finBuf.take kept.length = kept := by
      have := (compactPrefix_spec χ uList uList.length le_rfl).1
      simpa [kept, finBuf] using this
    have hsplit0 : finBuf = kept ++ List.replicate (kept.length - kept.length) 0 ++ finBuf.drop kept.length := by
      calc finBuf = finBuf.take kept.length ++ finBuf.drop kept.length := (List.take_append_drop _ _).symm
        _ = kept ++ List.replicate (kept.length - kept.length) 0 ++ finBuf.drop kept.length := by
            rw [htake_eq, Nat.sub_self, List.replicate_zero, List.append_nil]
    rw [hsplit0]
    sep_for (fun j =>
      ⟨[h, uPtr, uList.length, kept.length, uList.length, te, tc, j],
       kept.length ≤ j ∧ j ≤ uList.length,
       15 * (uList.length - j) + 5,
       [bipBase h cfg G χ,
        Assn.list uPtr (kept ++ List.replicate (j - kept.length) 0 ++ finBuf.drop j)]⟩)
    · sep_run
      rw [List.append_assoc, List.set_append]
      simp only [show ¬ (j < kept.length) by omega, ↓reduceIte]
      have hdrop : finBuf.drop j = (finBuf.drop kept.length).drop (j - kept.length) := by
        rw [List.drop_drop, show kept.length + (j - kept.length) = j by omega]
      have hdrop1 : finBuf.drop (j + 1) = (finBuf.drop kept.length).drop (j + 1 - kept.length) := by
        rw [List.drop_drop, show kept.length + (j + 1 - kept.length) = j + 1 by omega]
      rw [hdrop, set_replicate_append_drop (by simp [hfin_len]; omega),
          show j - kept.length + 1 = j + 1 - kept.length by omega,
          ← hdrop1, ← List.append_assoc]
    · sep_run
      rw [List.drop_eq_nil_of_le hfin_len.le, List.append_nil]

/-! ### 6. Writing back `bipBase` colors to global `col` (`bipWriteBackProg`) -/

/-- Pure prefix model of `bipWriteBackProg`: sets `col[sub[j]] := optColorWord (χ j)` for `j < i`. -/
def writeBackPrefix {m' : ℕ} (sub col : List ℕ) (χ : Fin m' → Option ℕ) (hm' : m' = sub.length) :
    ℕ → List ℕ
  | 0 => col
  | i + 1 =>
    if hi : i < m' then
      (writeBackPrefix sub col χ hm' i).set (sub.getD i 0) (optColorWord (χ ⟨i, hi⟩))
    else
      writeBackPrefix sub col χ hm' i

@[simp, sep_len] theorem length_writeBackPrefix {m' : ℕ} (sub col : List ℕ)
    (χ : Fin m' → Option ℕ) (hm' : m' = sub.length) (i : ℕ) :
    (writeBackPrefix sub col χ hm' i).length = col.length := by
  induction i with
  | zero => rfl
  | succ k ih => unfold writeBackPrefix; split_ifs <;> simp [ih]

theorem writeBackPrefix_getD {m' : ℕ} (sub col : List ℕ) (χ : Fin m' → Option ℕ)
    (hm' : m' = sub.length) (hnd : sub.Nodup) :
    ∀ i, i ≤ m' → ∀ e < col.length,
      (writeBackPrefix sub col χ hm' i).getD e 0 =
        if h : ∃ j : Fin m', j.1 < i ∧ sub[j.1]'(hm' ▸ j.2) = e then
          optColorWord (χ h.choose)
        else
          col.getD e 0
  | 0, _, e, _ => by simp [writeBackPrefix]
  | i + 1, hi, e, he => by
    have hi_m : i < m' := by omega
    have hi_s : i < sub.length := by omega
    unfold writeBackPrefix
    simp only [hi_m, ↓reduceDIte]
    have hlen := length_writeBackPrefix sub col χ hm' i
    have hget : sub.getD i 0 = sub[i]'hi_s := List.getD_eq_getElem sub 0 hi_s
    rw [hget]
    by_cases heq : e = sub[i]'hi_s
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp [hlen, he]), List.getElem_set_self]
      have hex : ∃ j : Fin m', j.1 < i + 1 ∧ sub[j.1]'(hm' ▸ j.2) = sub[i]'hi_s :=
        ⟨⟨i, hi_m⟩, Nat.lt_succ_self i, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hji : (⟨i, hi_m⟩ : Fin m') = hex.choose :=
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hex.choose_spec.2).symm
      rw [hji]
    · rw [List.getD_eq_getElem _ _ (by simp [hlen, he]),
          List.getElem_set_ne (Ne.symm heq), ← List.getD_eq_getElem _ _ (by omega),
          writeBackPrefix_getD sub col χ hm' hnd i (by omega) e he]
      by_cases hex : ∃ j : Fin m', j.1 < i ∧ sub[j.1]'(hm' ▸ j.2) = e
      · have hex' : ∃ j : Fin m', j.1 < i + 1 ∧ sub[j.1]'(hm' ▸ j.2) = e := by
          obtain ⟨j, hj1, hj2⟩ := hex; exact ⟨j, by omega, hj2⟩
        rw [dite_eq_left_of_eq_true (eq_true hex), dite_eq_left_of_eq_true (eq_true hex')]
        have hjj : hex.choose = hex'.choose :=
          Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp (hex.choose_spec.2.trans hex'.choose_spec.2.symm))
        rw [hjj]
      · have hnot' : ¬ ∃ j : Fin m', j.1 < i + 1 ∧ sub[j.1]'(hm' ▸ j.2) = e := by
          rintro ⟨j, hj1, hj2⟩
          by_cases hji : j.1 = i
          · exact heq (by rw [← hj2]; congr 1)
          · exact hex ⟨j, by omega, hj2⟩
        rw [dite_eq_right_of_eq_false (eq_false hex), dite_eq_right_of_eq_false (eq_false hnot')]

/-- Write colors from `bipBase` at `baseH` back into `col[sub[i]]` for `i ∈ 0 .. m' - 1`. -/
wram_def bipWriteBackProg (fGetColor : ℕ) (baseH, sub, m', col) {
  for i in 0 .. m' {
    e := mem[sub + i]
    c := fGetColor(baseH, i)
    mem[col + e] := c
  }
  return 0
}

def bipWriteBackSpec (w : ℕ) :
    Spec (Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
      List ℕ × List ℕ) where
  pre := fun ⟨cfg, G, χ, sub, col⟩ args => ⨆ (h : ℕ) (sP : ℕ) (cP : ℕ),
    ⌜args = [h, sP, sub.length, cP] ∧
      cfg.m = sub.length ∧
      sub.Nodup ∧
      (∀ e ∈ sub, e < col.length) ∧
      sub.length + 1 < 2 ^ w⌝ *
    bipBase h cfg G χ * Assn.list sP sub * Assn.list cP col
  post := fun ⟨cfg, G, χ, sub, col⟩ args r => ⨆ (h : ℕ) (sP : ℕ) (cP : ℕ) (col' : List ℕ),
    ⌜args = [h, sP, sub.length, cP] ∧ r = 0 ∧
      AgreeOutsideSub sub col col' ∧
      ∀ (i : Fin sub.length) (hi : i.1 < cfg.m),
        col'.getD (sub[i.1]'i.2) 0 = optColorWord (χ ⟨i.1, hi⟩)⌝ *
    bipBase h cfg G χ * Assn.list sP sub * Assn.list cP col'

def bipWriteBackCost (m' : ℕ) : ℕ := 75 * m' + 30

theorem bipWriteBackProg_meets {w : ℕ} {p : Program} {f fGetColor : ℕ}
    (hp : p.procs[f]? = some (bipWriteBackProg fGetColor))
    (hGet : Meets w p fGetColor (bipBaseGetColorSpec.withCost fun _ _ => 25)) :
    Meets w p f ((bipWriteBackSpec w).withCost fun x _ => bipWriteBackCost x.2.2.2.1.length) := by
  sep_enter ⟨cfg, G, χ, sub, col⟩ with hm' hnd hsub hmw
  have hcost : bipWriteBackCost sub.length = 75 * sub.length + 30 := rfl
  sep_words
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[h, sP, sub.length, cP, i, t.1, t.2], i ≤ sub.length, 65 * (sub.length - i) + 5,
      [bipBase h cfg G χ, Assn.list sP sub,
       Assn.list cP (writeBackPrefix sub col χ hm' i)]⟩) with ⟨te, tc⟩
  · have he_lt : sub[i]'hhi < col.length := hsub _ (List.getElem_mem hhi)
    have hi_m : i < cfg.m := by omega
    sep_step
    sep_step from ⟨cfg, G, χ⟩ with hcol_eq
    rw [hcol_eq hi_m]
    sep_run
    rw [writeBackPrefix, dite_eq_left_of_eq_true (eq_true hi_m), List.getD_eq_getElem sub 0 hhi]
  · sep_run
    · refine ⟨(length_writeBackPrefix sub col χ hm' sub.length).symm, fun e he hnot => ?_⟩
      rw [writeBackPrefix_getD sub col χ hm' hnd sub.length (by omega) e he]
      have hno : ¬ ∃ j : Fin cfg.m, j.1 < sub.length ∧ sub[j.1]'(hm' ▸ j.2) = e := by
        rintro ⟨j, _, rfl⟩; exact hnot (List.getElem_mem _)
      rw [dite_eq_right_of_eq_false (eq_false hno)]
    · intro i hi
      have he_lt : sub[i.1]'i.2 < col.length := hsub _ (List.getElem_mem i.2)
      rw [writeBackPrefix_getD sub col χ hm' hnd sub.length (by omega) _ he_lt]
      have hex : ∃ j : Fin cfg.m, j.1 < sub.length ∧ sub[j.1]'(hm' ▸ j.2) = sub[i.1]'i.2 :=
        ⟨⟨i.1, hi⟩, i.2, rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      have hlt : hex.choose.1 < sub.length := by omega
      have hspec : sub[hex.choose.1]'hlt = sub[i.1]'i.2 := by convert hex.choose_spec.2
      have hji : hex.choose = ⟨i.1, hi⟩ :=
        Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hspec)
      rw [hji]

end Sec3Top

end Vizing
