module

public import Vizing.Sec10Prog.BaseCombineModel
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic

/-!
# WordRAM procedures for `Euler-Color` base case and combine / uncolor / relabel

This file implements and verifies in `MeetsPriv` / `MeetsPrivO` form (under arbitrary private-coin
oracles, with linear time and zero `V`-scans):

* `baseCaseColorProg`: greedy coloring of a subgraph `sub` with `Δ(H) ≤ 2` using a zeroed
  vertex-scratch array `used` of length `n` (restored to zeros in Pass 2 over the `2 m'`
  endpoints), running in `O(m' + 1)` time (`baseCaseColorProg_meetsPriv`,
  `baseCaseColorProg_meetsPrivO`).
* `combineUncolorRelabelProg` (composed from `shiftSub2Prog`, `countClassesProg`,
  `findMinClassProg`, `pickDropRelabelProg`, `applyRemapProg`, and `fill`): shifts positive colors
  on `sub₂` by `κ₁`, counts class sizes in `1 .. K`, drops `s` smallest classes, relabels the
  remaining `K - s` classes to `1 .. K - s`, clears its `2 (K + 1)` scratch cells back to zero,
  and returns the resulting uncolored edge count `uncol`, running in `O(m' + (s + 1) K + 1)` time
  (`O(m' + 1)` when `s ≤ 3` and `K = O(m' + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Helper: base-case color selection (`pickBaseColor`) -/

/-- Return the smallest color in `{1, 2, 3}` distinct from `cu` and `cv`. -/
wram_def pickBaseColorProg (cu, cv) {
  c := 1
  if cu == 1 {
    c := 2
  } else {
    if cv == 1 {
      c := 2
    } else {
      skip
    }
  }
  if c == 2 {
    if cu == 2 {
      c := 3
    } else {
      if cv == 2 {
        c := 3
      } else {
        skip
      }
    }
  } else {
    skip
  }
  return c
}

def pickBaseColorSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun ⟨cu, cv⟩ args =>
    ⌜args = [cu, cv] ∧ cu < 2 ^ w ∧ cv < 2 ^ w ∧ 4 < 2 ^ w⌝
  post := fun ⟨cu, cv⟩ args r =>
    ⌜args = [cu, cv] ∧ r = pickBaseColor cu cv⌝

theorem pickBaseColorProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pickBaseColorProg) :
    MeetsPriv w p f ((pickBaseColorSpec w).withCost fun _ _ => 35) := by
  intro isPriv
  sep_enter ⟨cu, cv⟩ with hcu hcv hw
  sep_run
  all_goals (unfold pickBaseColor; split_ifs <;> wr_omega)

/-! ### Base-case greedy coloring (`Δ(H) ≤ 2`) in `O(m' + 1)` -/

/-- Greedy base-case edge coloring when `Δ(H) ≤ 2`. Pass 1 colors every edge in `sub` into
`col[e]` using `used[u], used[v]` to record the previously assigned incident color; Pass 2 resets
`used[u]` and `used[v]` back to `0` over the `2 m'` endpoints without scanning `V`. -/
wram_def baseCaseColorProg (pickP : ℕ) (edges, sub, m', col, used) {
  for i in 0 .. m' {
    e := mem[sub + i]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    cu := mem[used + u]
    cv := mem[used + v]
    c := pickP(cu, cv)
    mem[col + e] := c
    mem[used + u] := c
    mem[used + v] := c
  }
  for i in 0 .. m' {
    e := mem[sub + i]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    mem[used + u] := 0
    mem[used + v] := 0
  }
  return 0
}

def baseCaseColorSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ) where
  pre := fun ⟨n, es, sub, col⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (uP : ℕ),
      ⌜args = [eP, sP, sub.length, cP, uP] ∧
        (∀ e ∈ sub, e < es.length) ∧
        col.length = es.length ∧
        sub.length + 1 < 2 ^ w ∧ 4 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list cP col *
      Assn.list uP (List.replicate n 0)
  post := fun ⟨n, es, sub, col⟩ args r =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (uP : ℕ),
      ⌜args = [eP, sP, sub.length, cP, uP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list cP (baseCaseRun es col (List.replicate n 0) sub).1 *
      Assn.list uP (List.replicate n 0)

def baseCaseColorCost (m' : ℕ) : ℕ := 175 * m' + 60

private theorem baseCaseColorProg_omeets {w : ℕ} {p : Program} {f pickP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (baseCaseColorProg pickP))
    (hpick : OMeets (Oracle.priv isPriv) w p pickP
      (((pickBaseColorSpec w).withCost fun _ _ => 35).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, col⟩ with hsub hcol hmw hw
  have hcost : baseCaseColorCost sub.length = 175 * sub.length + 60 := rfl
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let st := baseCaseRun es col (List.replicate n 0) (sub.take i)
      ⟨[eP, sP, sub.length, cP, uP, i, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2], (),
       i ≤ sub.length,
       100 * (sub.length - i) + 60 * sub.length + 35,
       [Assn.list eP (edgeCells (toNatEdges es)),
        Assn.list sP sub,
        Assn.list cP st.1,
        Assn.list uP st.2]⟩) with ⟨te, tu, tv, tcu, tcv, tc⟩
  · have hi : i < sub.length := hhi
    set st := baseCaseRun es col (List.replicate n 0) (sub.take i)
    have hst_lens := baseCaseRun_lengths es col (List.replicate n 0) (sub.take i)
    have hst1_len : st.1.length = es.length := hst_lens.1.trans hcol
    have hst2_len : st.2.length = n := hst_lens.2.trans List.length_replicate
    have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi)
    have hu_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i]]'(by wr_omega) = (es[sub[i]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i] + 1]'(by wr_omega) = (es[sub[i]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[i]]).1.val < n := (es[sub[i]]).1.isLt
    have hv_lt : (es[sub[i]]).2.val < n := (es[sub[i]]).2.isLt
    have hstep_eq : baseCaseRun es col (List.replicate n 0) (sub.take (i + 1)) =
        (st.1.set sub[i] (pickBaseColor (st.2[(es[sub[i]]).1.val]'(by wr_omega))
            (st.2[(es[sub[i]]).2.val]'(by wr_omega))),
         (st.2.set (es[sub[i]]).1.val (pickBaseColor (st.2[(es[sub[i]]).1.val]'(by wr_omega))
            (st.2[(es[sub[i]]).2.val]'(by wr_omega)))).set (es[sub[i]]).2.val
            (pickBaseColor (st.2[(es[sub[i]]).1.val]'(by wr_omega))
              (st.2[(es[sub[i]]).2.val]'(by wr_omega)))) := by
      rw [baseCaseRun_take_succ es col (List.replicate n 0) sub hi]
      unfold baseCaseStep
      rw [List.getElem?_eq_getElem he_lt]
      change (st.1.set sub[i] _, (st.2.set _ _).set _ _) = _
      rw [List.getD_eq_getElem st.2 0 (by wr_omega), List.getD_eq_getElem st.2 0 (by wr_omega)]
      simp only [List.get_eq_getElem]
    have hc_le : pickBaseColor (st.2[(es[sub[i]]).1.val]'(by wr_omega))
        (st.2[(es[sub[i]]).2.val]'(by wr_omega)) ≤ 3 := pickBaseColor_le_three _ _
    sep_words
    sep_step; sep_step; sep_step
    have hu_val : u = (es[sub[i]]).1.val := by rw [hu, ← hu_eq]
    have hv_val : v = (es[sub[i]]).2.val := by rw [hv, ← hv_eq]
    subst hu_val; subst hv_val
    sep_step; sep_step
    subst hcu; subst hcv
    sep_step from (st.2[(es[sub[i]]).1.val]'(by wr_omega), st.2[(es[sub[i]]).2.val]'(by wr_omega))
    subst hc
    sep_run
    all_goals (rw [hstep_eq])
  · rw [List.take_length]
    set res1 := baseCaseRun es col (List.replicate n 0) sub
    have hres2_len : res1.2.length = n :=
      (baseCaseRun_lengths es col (List.replicate n 0) sub).2.trans List.length_replicate
    sep_for (fun i (t : ℕ × ℕ × ℕ) =>
        ⟨[eP, sP, sub.length, cP, uP, i, t.1, t.2.1, t.2.2, tcu, tcv, tc], (),
         i ≤ sub.length,
         45 * (sub.length - i) + 10,
         [Assn.list eP (edgeCells (toNatEdges es)),
          Assn.list sP sub,
          Assn.list cP res1.1,
          Assn.list uP (baseCaseClearRun es res1.2 (sub.take i))]⟩) with ⟨te2, tu2, tv2⟩
    · have hi : i < sub.length := hhi
      have he_lt : sub[i] < es.length := hsub _ (List.getElem_mem hi)
      have hu_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i]]'(by wr_omega) = (es[sub[i]]).1.val := by
        rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
      have hv_eq : (edgeCells (toNatEdges es))[sub[i] + sub[i] + 1]'(by wr_omega) = (es[sub[i]]).2.val := by
        rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
      have hu_lt : (es[sub[i]]).1.val < n := (es[sub[i]]).1.isLt
      have hv_lt : (es[sub[i]]).2.val < n := (es[sub[i]]).2.isLt
      have hcur_len : (baseCaseClearRun es res1.2 (sub.take i)).length = n :=
        (baseCaseClearRun_length es res1.2 (sub.take i)).trans hres2_len
      have hstep_eq : baseCaseClearRun es res1.2 (sub.take (i + 1)) =
          ((baseCaseClearRun es res1.2 (sub.take i)).set (es[sub[i]]).1.val 0).set (es[sub[i]]).2.val 0 := by
        rw [baseCaseClearRun_take_succ es res1.2 sub hi]
        unfold baseCaseClearStep
        rw [List.getElem?_eq_getElem he_lt]
      sep_words
      sep_step; sep_step; sep_step
      have hu_val : u = (es[sub[i]]).1.val := by rw [hu, ← hu_eq]
      have hv_val : v = (es[sub[i]]).2.val := by rw [hv, ← hv_eq]
      subst hu_val; subst hv_val
      sep_run
      all_goals (rw [hstep_eq])
    · rw [List.take_length]
      sep_apply (congrArg (Assn.list uP) (baseCaseClearRun_eq_replicate_zero es col sub))
      sep_run

theorem baseCaseColorProg_meetsPriv {w : ℕ} {p : Program} {f pickP : ℕ}
    (hp : p.procs[f]? = some (baseCaseColorProg pickP))
    (hpick : MeetsPriv w p pickP ((pickBaseColorSpec w).withCost fun _ _ => 35)) :
    MeetsPriv w p f ((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length) :=
  fun isPriv => baseCaseColorProg_omeets isPriv hp (hpick isPriv)

theorem baseCaseColorProg_meetsPrivO {w : ℕ} {p : Program} {f pickP : ℕ}
    (hp : p.procs[f]? = some (baseCaseColorProg pickP))
    (hpick : p.procs[pickP]? = some pickBaseColorProg) :
    MeetsPrivO w p f (baseCaseColorSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (baseCaseColorProg_meetsPriv hp (pickBaseColorProg_meetsPriv hpick))
    ⟨175, fun _ => by simp only [baseCaseColorCost]; wr_omega⟩

/-! ### Combine, uncolor, and relabel sub-procedures -/

/-- Shift positive colors on `sub₂` by `kappa1` in `O(m₂ + 1)`. -/
wram_def shiftSub2Prog (sub2, m2, kappa1, col) {
  for i in 0 .. m2 {
    e := mem[sub2 + i]
    c := mem[col + e]
    if c {
      mem[col + e] := c + kappa1
    } else {
      skip
    }
  }
  return 0
}

def shiftSub2Spec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨sub2, kappa1, K, col⟩ args =>
    ⨆ (s2P : ℕ) (cP : ℕ),
      ⌜args = [s2P, sub2.length, kappa1, cP] ∧
        (∀ e ∈ sub2, e < col.length) ∧
        (∀ e ∈ sub2, col.getD e 0 + kappa1 ≤ K) ∧
        sub2.Nodup ∧
        sub2.length + 1 < 2 ^ w ∧ K + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list s2P sub2 *
      Assn.list cP col
  post := fun ⟨sub2, kappa1, _, col⟩ args r =>
    ⨆ (s2P : ℕ) (cP : ℕ),
      ⌜args = [s2P, sub2.length, kappa1, cP] ∧ r = 0⌝ *
      Assn.list s2P sub2 *
      Assn.list cP (shiftSub2Run kappa1 col sub2)

theorem shiftSub2Prog_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some shiftSub2Prog) :
    MeetsPriv w p f ((shiftSub2Spec w).withCost fun x _ => 60 * x.1.length + 30) := by
  intro isPriv
  sep_enter ⟨sub2, kappa1, K, col⟩ with hsub2 hle hnd hmw hKw hw
  sep_for (fun i (t : ℕ × ℕ) =>
      ⟨[s2P, sub2.length, kappa1, cP, i, t.1, t.2], (),
       i ≤ sub2.length,
       45 * (sub2.length - i) + 10,
       [Assn.list s2P sub2,
        Assn.list cP (shiftSub2Run kappa1 col (sub2.take i))]⟩) with ⟨te, tc⟩
  · have hi : i < sub2.length := hhi
    set cur := shiftSub2Run kappa1 col (sub2.take i)
    have hcur_len : cur.length = col.length := shiftSub2Run_length kappa1 col (sub2.take i)
    have he_lt : sub2[i] < col.length := hsub2 _ (List.getElem_mem hi)
    have hnot_take : sub2[i] ∉ sub2.take i := by
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
      have hj_i : j < i := by simp at hj; omega
      rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hnd).1 hj_eq
      omega
    have hsame : cur[sub2[i]]'(by wr_omega) = col.getD sub2[i] 0 := by
      rw [← List.getD_eq_getElem cur 0 (by wr_omega)]
      exact ((shiftSub2Run_agreeOutside kappa1 col (sub2.take i)).2 sub2[i] he_lt hnot_take).symm
    have hsum_le : cur[sub2[i]]'(by wr_omega) + kappa1 ≤ K := by
      rw [hsame]; exact hle _ (List.getElem_mem hi)
    have hstep_eq : shiftSub2Run kappa1 col (sub2.take (i + 1)) =
        if cur[sub2[i]]'(by wr_omega) = 0 then cur
        else cur.set sub2[i] (cur[sub2[i]]'(by wr_omega) + kappa1) := by
      rw [shiftSub2Run_take_succ kappa1 col sub2 hi]
      unfold shiftSub2Step
      change (if cur.getD sub2[i] 0 = 0 then cur else cur.set sub2[i] (cur.getD sub2[i] 0 + kappa1)) = _
      rw [List.getD_eq_getElem cur 0 (by wr_omega)]
    sep_words
    sep_step; sep_step; subst hc
    sep_step
    · have hnz : cur[sub2[i]]'(by wr_omega) ≠ 0 := by wr_omega
      have hs1 : cur.set sub2[i] (cur[sub2[i]]'(by wr_omega) + kappa1) =
          shiftSub2Run kappa1 col (sub2.take (i + 1)) := by
        rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
      sep_run
    · have hz : cur[sub2[i]]'(by wr_omega) = 0 := by wr_omega
      have hs0 : cur = shiftSub2Run kappa1 col (sub2.take (i + 1)) := by
        rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
      sep_run
  · rw [List.take_length]
    sep_run

/-- Count sizes of color classes `1 .. K` on `sub` into `cnt[0 .. K]` in `O(m' + 1)`. -/
wram_def countClassesProg (sub, m', col, cnt) {
  for i in 0 .. m' {
    e := mem[sub + i]
    c := mem[col + e]
    if c {
      v := mem[cnt + c] + 1
      mem[cnt + c] := v
    } else {
      skip
    }
  }
  return 0
}

def countClassesSpec (w : ℕ) : Spec (List ℕ × ℕ × List ℕ) where
  pre := fun ⟨sub, K, col⟩ args =>
    ⨆ (sP : ℕ) (cP : ℕ) (cntP : ℕ),
      ⌜args = [sP, sub.length, cP, cntP] ∧
        (∀ e ∈ sub, e < col.length) ∧
        (∀ e ∈ sub, col.getD e 0 ≤ K) ∧
        sub.length + 1 < 2 ^ w ∧ K + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sP sub *
      Assn.list cP col *
      Assn.list cntP (List.replicate (K + 1) 0)
  post := fun ⟨sub, K, col⟩ args r =>
    ⨆ (sP : ℕ) (cP : ℕ) (cntP : ℕ),
      ⌜args = [sP, sub.length, cP, cntP] ∧ r = 0⌝ *
      Assn.list sP sub *
      Assn.list cP col *
      Assn.list cntP (countClassesRun col (List.replicate (K + 1) 0) sub)

theorem countClassesProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some countClassesProg) :
    MeetsPriv w p f ((countClassesSpec w).withCost fun x _ => 70 * x.1.length + 30) := by
  intro isPriv
  sep_enter ⟨sub, K, col⟩ with hsub hle hmw hKw hw
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      ⟨[sP, sub.length, cP, cntP, i, t.1, t.2.1, t.2.2], (),
       i ≤ sub.length,
       55 * (sub.length - i) + 10,
       [Assn.list sP sub,
        Assn.list cP col,
        Assn.list cntP (countClassesRun col (List.replicate (K + 1) 0) (sub.take i))]⟩)
    with ⟨te, tc, tv⟩
  · have hi : i < sub.length := hhi
    set cur := countClassesRun col (List.replicate (K + 1) 0) (sub.take i)
    have hcur_len : cur.length = K + 1 :=
      (countClassesRun_length col _ (sub.take i)).trans List.length_replicate
    have he_lt : sub[i] < col.length := hsub _ (List.getElem_mem hi)
    have hc_le : col[sub[i]] ≤ K := by
      rw [← List.getD_eq_getElem col 0 he_lt]
      exact hle _ (List.getElem_mem hi)
    have hstep_eq : countClassesRun col (List.replicate (K + 1) 0) (sub.take (i + 1)) =
        if col[sub[i]] = 0 then cur
        else cur.set col[sub[i]] (cur.getD col[sub[i]] 0 + 1) := by
      rw [countClassesRun_take_succ col _ sub hi]
      unfold countClassesStep
      change (if col.getD sub[i] 0 = 0 then cur else cur.set (col.getD sub[i] 0) (cur.getD (col.getD sub[i] 0) 0 + 1)) = _
      rw [List.getD_eq_getElem col 0 he_lt]
    sep_words
    sep_step; sep_step; subst hc
    sep_step
    · have hnz : col[sub[i]] ≠ 0 := by wr_omega
      have hcnt_le_i : cur[col[sub[i]]]'(by wr_omega) ≤ i := by
        rw [← List.getD_eq_getElem cur 0 (by wr_omega),
          countClassesRun_from_zero_getD col (sub.take i) (by wr_omega) hc_le]
        calc (sub.take i).countP _ ≤ (sub.take i).length := List.countP_le_length
          _ = i := List.length_take_of_le (by wr_omega)
      have hs1 : cur.set col[sub[i]] (cur[col[sub[i]]]'(by wr_omega) + 1) =
          countClassesRun col (List.replicate (K + 1) 0) (sub.take (i + 1)) := by
        rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz,
          List.getD_eq_getElem cur 0 (by wr_omega)]
      sep_step; subst hv
      sep_run
    · have hz : col[sub[i]] = 0 := by wr_omega
      have hs0 : cur = countClassesRun col (List.replicate (K + 1) 0) (sub.take (i + 1)) := by
        rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
      sep_run
  · rw [List.take_length]
    sep_run

/-- Find the unmarked color `c ∈ {1, ..., K}` minimizing `cnt[c]` in `O(K + 1)`. -/
wram_def findMinClassProg (K, m', cnt, remap) {
  best := 0
  bestSz := m' + 1
  for i in 0 .. K {
    c := i + 1
    flag := mem[remap + c]
    if flag {
      skip
    } else {
      sz := mem[cnt + c]
      if sz < bestSz {
        best := c
        bestSz := sz
      } else {
        skip
      }
    }
  }
  return best
}

def findMinClassSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun ⟨K, m', cnt, remap⟩ args =>
    ⨆ (cntP : ℕ) (remP : ℕ),
      ⌜args = [K, m', cntP, remP] ∧
        cnt.length = K + 1 ∧
        remap.length = K + 1 ∧
        K + 1 < 2 ^ w ∧ m' + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list cntP cnt *
      Assn.list remP remap
  post := fun ⟨K, m', cnt, remap⟩ args r =>
    ⨆ (cntP : ℕ) (remP : ℕ),
      ⌜args = [K, m', cntP, remP] ∧ r = (findMinClassRun K m' cnt remap).1⌝ *
      Assn.list cntP cnt *
      Assn.list remP remap

theorem findMinClassProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some findMinClassProg) :
    MeetsPriv w p f ((findMinClassSpec w).withCost fun x _ => 70 * x.1 + 35) := by
  intro isPriv
  sep_enter ⟨K, m', cnt, remap⟩ with hcl hrl hKw hmw hw
  sep_step; sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      let st := findMinClassRun i m' cnt remap
      ⟨[K, m', cntP, remP, st.1, st.2, i, t.1, t.2.1, t.2.2], (),
       i ≤ K,
       55 * (K - i) + 10,
       [Assn.list cntP cnt, Assn.list remP remap]⟩) with ⟨tc, tf, ts⟩
  · have hi : i < K := hhi
    set st := findMinClassRun i m' cnt remap
    have hstep_eq : findMinClassRun (i + 1) m' cnt remap =
        if remap[i + 1]'(by wr_omega) = 0 then
          if cnt[i + 1]'(by wr_omega) < st.2 then (i + 1, cnt[i + 1]'(by wr_omega)) else st
        else st := by
      rw [findMinClassRun_succ]
      unfold findMinClassStep
      change (if remap.getD (i + 1) 0 = 0 then if cnt.getD (i + 1) 0 < st.2 then (i + 1, cnt.getD (i + 1) 0) else st else st) = _
      rw [List.getD_eq_getElem remap 0 (by wr_omega), List.getD_eq_getElem cnt 0 (by wr_omega)]
    sep_words
    sep_step; sep_step; subst hflag
    sep_step
    · have hnz : remap[i + 1]'(by wr_omega) ≠ 0 := by wr_omega
      have hst_next : findMinClassRun (i + 1) m' cnt remap = st := by
        rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
      sep_run
    · have hz : remap[i + 1]'(by wr_omega) = 0 := by wr_omega
      sep_step; subst hsz
      sep_step
      · have hlt : cnt[i + 1]'(by wr_omega) < st.2 := by wr_omega
        have hst_next : findMinClassRun (i + 1) m' cnt remap = (i + 1, cnt[i + 1]'(by wr_omega)) := by
          rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h,
            ite_eq_left_iff.2 fun h => absurd hlt h]
        sep_run
      · have hge : ¬ (cnt[i + 1]'(by wr_omega) < st.2) := by wr_omega
        have hst_next : findMinClassRun (i + 1) m' cnt remap = st := by
          rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h,
            ite_eq_right_iff.2 fun h => absurd h hge]
        sep_run
  · sep_run

/-- Mark the `s` smallest color classes in `remap` and then relabel kept classes to `1 .. K - s`
and dropped classes to `0`, in `O((s + 1) * K + 1)`. -/
wram_def pickDropRelabelProg (findMinP : ℕ) (K, s, m', cnt, remap) {
  for j in 0 .. s {
    best := findMinP(K, m', cnt, remap)
    mem[remap + best] := 1
  }
  nxt := 1
  for i in 0 .. K {
    c := i + 1
    flag := mem[remap + c]
    if flag {
      mem[remap + c] := 0
    } else {
      mem[remap + c] := nxt
      nxt := nxt + 1
    }
  }
  return 0
}

def pickDropRelabelSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨K, s, m', cnt⟩ args =>
    ⨆ (cntP : ℕ) (remP : ℕ),
      ⌜args = [K, s, m', cntP, remP] ∧
        s ≤ K ∧
        cnt.length = K + 1 ∧
        (∀ c, 1 ≤ c → c ≤ K → cnt.getD c 0 ≤ m') ∧
        K + 1 < 2 ^ w ∧ m' + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list cntP cnt *
      Assn.list remP (List.replicate (K + 1) 0)
  post := fun ⟨K, s, m', cnt⟩ args r =>
    let marks := markDropsRun K s m' cnt (List.replicate (K + 1) 0)
    ⨆ (cntP : ℕ) (remP : ℕ),
      ⌜args = [K, s, m', cntP, remP] ∧ r = 0⌝ *
      Assn.list cntP cnt *
      Assn.list remP (relabelRun K marks).1

private theorem pickDropRelabelProg_omeets {w : ℕ} {p : Program} {f findMinP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (pickDropRelabelProg findMinP))
    (hfind : OMeets (Oracle.priv isPriv) w p findMinP
      (((findMinClassSpec w).withCost fun x _ => 70 * x.1 + 35).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((pickDropRelabelSpec w).withCost fun x _ =>
        (70 * x.1 + 75) * x.2.1 + 60 * x.1 + 60).toOSpec Unit) := by
  sep_enter ⟨K, s, m', cnt⟩ with hsK hcl hcnt_le hKw hmw hw
  sep_for (fun j (tb : ℕ) =>
      ⟨[K, s, m', cntP, remP, j, tb, 0, 0, 0, 0], (),
       j ≤ s,
       (70 * K + 60) * (s - j) + 60 * K + 35,
       [Assn.list cntP cnt,
        Assn.list remP (markDropsRun K j m' cnt (List.replicate (K + 1) 0))]⟩) with tb
  · have hj : j < s := hhi
    set r := markDropsRun K j m' cnt (List.replicate (K + 1) 0)
    have hmd_j := markDropsRun_spec (s := j) (by wr_omega : j ≤ K) hcnt_le
    dsimp only at hmd_j
    have hr_len : r.length = K + 1 := hmd_j.1
    -- There exists an unmarked color in `{1, ..., K}` since `j < s ≤ K`.
    have hex : ∃ c, 1 ≤ c ∧ c ≤ K ∧ r.getD c 0 = 0 := by
      set D := (Finset.Icc 1 K).filter (fun c => r.getD c 0 ≠ 0)
      have hcard : D.card = j := hmd_j.2.2.1
      have hpos : 0 < (Finset.Icc 1 K \ D).card := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hcard]
        simp; wr_omega
      obtain ⟨c0, hc0⟩ := Finset.card_pos.1 hpos
      rw [Finset.mem_sdiff, Finset.mem_filter] at hc0
      refine ⟨c0, (Finset.mem_Icc.1 hc0.1).1, (Finset.mem_Icc.1 hc0.1).2, ?_⟩
      by_contra hnz; exact hc0.2 ⟨hc0.1, hnz⟩
    have hmin := findMinClassRun_spec hcnt_le hex
    have hb_le : (findMinClassRun K m' cnt r).1 ≤ K := hmin.2.1
    have hstep_eq : r.set (findMinClassRun K m' cnt r).1 1 =
        markDropsRun K (j + 1) m' cnt (List.replicate (K + 1) 0) := by
      rw [markDropsRun_succ]; rfl
    have hsub_mul : (70 * K + 60) * (s - j) = (70 * K + 60) * (s - (j + 1)) + (70 * K + 60) := by
      have : s - j = (s - (j + 1)) + 1 := by wr_omega
      rw [this, Nat.mul_add, Nat.mul_one]
    sep_words
    sep_step from (K, m', cnt, r)
    sep_run
  · set marks := markDropsRun K s m' cnt (List.replicate (K + 1) 0)
    have hmd := markDropsRun_spec hsK hcnt_le
    dsimp only at hmd
    have hmarks_len : marks.length = K + 1 := hmd.1
    have hrel_len : ∀ i ≤ K, (relabelRun i marks).1.length = K + 1 ∧ (relabelRun i marks).2 ≤ i + 1 := by
      intro i
      induction i with
      | zero => intro _; exact ⟨hmarks_len, le_rfl⟩
      | succ i ih =>
          intro hile
          rcases ih (by omega) with ⟨hl, hn⟩
          rw [relabelRun_succ]
          unfold relabelStep; dsimp only
          split_ifs <;> exact ⟨by simp [hl], by omega⟩
    sep_step
    sep_for (fun i (t : ℕ × ℕ) =>
        let st := relabelRun i marks
        ⟨[K, s, m', cntP, remP, s, tb, st.2, i, t.1, t.2], (),
         i ≤ K,
         45 * (K - i) + 10,
         [Assn.list cntP cnt, Assn.list remP st.1]⟩) with ⟨tc, tf⟩
    · have hi : i < K := hhi
      set st := relabelRun i marks
      have hst_info := hrel_len i (by wr_omega)
      have hst_len : st.1.length = K + 1 := hst_info.1
      have hst_nxt : st.2 ≤ i + 1 := hst_info.2
      have hstep_eq : relabelRun (i + 1) marks =
          if st.1[i + 1]'(by wr_omega) = 0 then (st.1.set (i + 1) st.2, st.2 + 1)
          else (st.1.set (i + 1) 0, st.2) := by
        rw [relabelRun_succ]
        unfold relabelStep
        change (if st.1.getD (i + 1) 0 = 0 then (st.1.set (i + 1) st.2, st.2 + 1) else (st.1.set (i + 1) 0, st.2)) = _
        rw [List.getD_eq_getElem st.1 0 (by wr_omega)]
      sep_words
      sep_step; sep_step; subst hflag
      sep_step
      · have hnz : st.1[i + 1]'(by wr_omega) ≠ 0 := by wr_omega
        have hs1 : st.1.set (i + 1) 0 = (relabelRun (i + 1) marks).1 := by
          rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
        have hn1 : st.2 = (relabelRun (i + 1) marks).2 := by
          rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
        sep_run
      · have hz : st.1[i + 1]'(by wr_omega) = 0 := by wr_omega
        have hs0 : st.1.set (i + 1) st.2 = (relabelRun (i + 1) marks).1 := by
          rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
        have hn0 : st.2 + 1 = (relabelRun (i + 1) marks).2 := by
          rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
        sep_run
    · sep_run

theorem pickDropRelabelProg_meetsPriv {w : ℕ} {p : Program} {f findMinP : ℕ}
    (hp : p.procs[f]? = some (pickDropRelabelProg findMinP))
    (hfind : MeetsPriv w p findMinP ((findMinClassSpec w).withCost fun x _ => 70 * x.1 + 35)) :
    MeetsPriv w p f ((pickDropRelabelSpec w).withCost fun x _ =>
      (70 * x.1 + 75) * x.2.1 + 60 * x.1 + 60) :=
  fun isPriv => pickDropRelabelProg_omeets isPriv hp (hfind isPriv)

/-- Apply `remap` to `col[sub[i]]` and return the count of uncolored edges in `sub`, in `O(m' + 1)`. -/
wram_def applyRemapProg (sub, m', col, remap) {
  uncol := 0
  for i in 0 .. m' {
    e := mem[sub + i]
    c := mem[col + e]
    if c {
      nc := mem[remap + c]
      mem[col + e] := nc
      if nc {
        skip
      } else {
        uncol := uncol + 1
      }
    } else {
      uncol := uncol + 1
    }
  }
  return uncol
}

def applyRemapSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun ⟨sub, col, remap⟩ args =>
    ⨆ (sP : ℕ) (cP : ℕ) (remP : ℕ),
      ⌜args = [sP, sub.length, cP, remP] ∧
        sub.Nodup ∧
        (∀ e ∈ sub, e < col.length) ∧
        (∀ e ∈ sub, col.getD e 0 < remap.length) ∧
        sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sP sub *
      Assn.list cP col *
      Assn.list remP remap
  post := fun ⟨sub, col, remap⟩ args r =>
    let res := applyRemapRun remap col sub
    ⨆ (sP : ℕ) (cP : ℕ) (remP : ℕ),
      ⌜args = [sP, sub.length, cP, remP] ∧ r = res.2⌝ *
      Assn.list sP sub *
      Assn.list cP res.1 *
      Assn.list remP remap

theorem applyRemapProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some applyRemapProg) :
    MeetsPriv w p f ((applyRemapSpec w).withCost fun x _ => 80 * x.1.length + 35) := by
  intro isPriv
  sep_enter ⟨sub, col, remap⟩ with hnd hsub hrem hmw hw
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      let st := applyRemapRun remap col (sub.take i)
      ⟨[sP, sub.length, cP, remP, st.2, i, t.1, t.2.1, t.2.2], (),
       i ≤ sub.length,
       65 * (sub.length - i) + 10,
       [Assn.list sP sub,
        Assn.list cP st.1,
        Assn.list remP remap]⟩) with ⟨te, tc, tnc⟩
  · have hi : i < sub.length := hhi
    set st := applyRemapRun remap col (sub.take i)
    have hst_len : st.1.length = col.length := applyRemapRun_length remap col (sub.take i)
    have he_lt : sub[i] < col.length := hsub _ (List.getElem_mem hi)
    have hnot_take : sub[i] ∉ sub.take i := by
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
      have hj_i : j < i := by simp at hj; omega
      rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hnd).1 hj_eq
      omega
    have hsame : st.1[sub[i]]'(by wr_omega) = col.getD sub[i] 0 := by
      rw [← List.getD_eq_getElem st.1 0 (by wr_omega)]
      exact ((applyRemapRun_agreeOutside remap col (sub.take i)).2 sub[i] he_lt hnot_take).symm
    have hc_lt_rem : st.1[sub[i]]'(by wr_omega) < remap.length := by
      rw [hsame]; exact hrem _ (List.getElem_mem hi)
    have hst2_le : st.2 ≤ i := by
      have hsp := applyRemapRun_spec remap (hnd.sublist (List.take_sublist i sub))
        (fun x hx => hsub x (List.mem_of_mem_take hx))
      dsimp only at hsp
      have h1 : st.2 = (sub.take i).countP _ := hsp.2
      calc st.2 ≤ (sub.take i).length := h1 ▸ List.countP_le_length
        _ = i := List.length_take_of_le (by wr_omega)
    have hstep_eq : applyRemapRun remap col (sub.take (i + 1)) =
        if st.1[sub[i]]'(by wr_omega) = 0 then (st.1, st.2 + 1)
        else
          let nc := remap[st.1[sub[i]]'(by wr_omega)]'(by wr_omega)
          (st.1.set sub[i] nc, if nc = 0 then st.2 + 1 else st.2) := by
      rw [applyRemapRun_take_succ remap col sub hi]
      unfold applyRemapStep
      change (if st.1.getD sub[i] 0 = 0 then (st.1, st.2 + 1) else
        (st.1.set sub[i] (remap.getD (st.1.getD sub[i] 0) 0),
          if remap.getD (st.1.getD sub[i] 0) 0 = 0 then st.2 + 1 else st.2)) = _
      rw [List.getD_eq_getElem st.1 0 (by wr_omega), List.getD_eq_getElem remap 0 hc_lt_rem]
    sep_words
    sep_step; sep_step; subst hc
    sep_step
    · have hnz : st.1[sub[i]]'(by wr_omega) ≠ 0 := by wr_omega
      sep_step; subst hnc
      sep_step
      have hcol_eq : st.1.set sub[i] (remap[st.1[sub[i]]'(by wr_omega)]'(by wr_omega)) =
          (applyRemapRun remap col (sub.take (i + 1))).1 := by
        rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
      sep_apply (congrArg (Assn.list cP) hcol_eq)
      sep_step
      · have hnc_nz : remap[st.1[sub[i]]'(by wr_omega)]'(by wr_omega) ≠ 0 := by wr_omega
        have hu_eq : st.2 = (applyRemapRun remap col (sub.take (i + 1))).2 := by
          rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
          dsimp only
          rw [ite_eq_right_iff.2 fun h => absurd h hnc_nz]
        sep_run
      · have hnc_z : remap[st.1[sub[i]]'(by wr_omega)]'(by wr_omega) = 0 := by wr_omega
        have hu_eq : st.2 + 1 = (applyRemapRun remap col (sub.take (i + 1))).2 := by
          rw [hstep_eq, ite_eq_right_iff.2 fun h => absurd h hnz]
          dsimp only
          rw [ite_eq_left_iff.2 fun h => absurd hnc_z h]
        sep_run
    · have hz : st.1[sub[i]]'(by wr_omega) = 0 := by wr_omega
      have hcol_eq : st.1 = (applyRemapRun remap col (sub.take (i + 1))).1 := by
        rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
      have hu_eq : st.2 + 1 = (applyRemapRun remap col (sub.take (i + 1))).2 := by
        rw [hstep_eq, ite_eq_left_iff.2 fun h => absurd hz h]
      sep_apply (congrArg (Assn.list cP) hcol_eq)
      sep_run
  · rw [List.take_length]
    sep_run

/-! ### Top-level combine, uncolor, and relabel procedure -/

/-- Combine two child colorings on `sub₁, sub₂` (stored in the global `col` array), drop the `s`
smallest color classes out of `K = κ₁ + κ₂`, relabel the kept classes to `1 .. K - s`, clear the
`2 (K + 1)` scratch words at `scr`, and return the resulting number of uncolored edges `uncol`. -/
wram_def combineUncolorRelabelProg (shiftP countP pickP applyP fillP : ℕ)
    (sub, m', sub2, m2, kappa1, K, s, col, scr) {
  k1 := K + 1
  cnt := scr
  remap := scr + k1
  r := shiftP(sub2, m2, kappa1, col)
  r := countP(sub, m', col, cnt)
  r := pickP(K, s, m', cnt, remap)
  uncol := applyP(sub, m', col, remap)
  sz := k1 + k1
  r := fillP(scr, sz, 0)
  return uncol
}

def combineUncolorRelabelSpec (w : ℕ) :
    Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun ⟨sub, sub2, kappa1, K, s, col⟩ args =>
    ⨆ (sP : ℕ) (s2P : ℕ) (cP : ℕ) (scrP : ℕ),
      ⌜args = [sP, sub.length, s2P, sub2.length, kappa1, K, s, cP, scrP] ∧
        sub.Nodup ∧ sub2.Nodup ∧
        (∀ e ∈ sub, e < col.length) ∧
        (∀ e ∈ sub2, e < col.length) ∧
        (∀ e ∈ sub2, col.getD e 0 + kappa1 ≤ K) ∧
        (∀ e ∈ sub, (shiftSub2Run kappa1 col sub2).getD e 0 ≤ K) ∧
        s ≤ K ∧
        sub.length + 1 < 2 ^ w ∧
        sub2.length + 1 < 2 ^ w ∧
        2 * (K + 1) + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list sP sub *
      Assn.list s2P sub2 *
      Assn.list cP col *
      Assn.list scrP (List.replicate (2 * (K + 1)) 0)
  post := fun ⟨sub, sub2, kappa1, K, s, col⟩ args r =>
    let res := combineUncolorRelabelModel sub sub2 kappa1 K s col
    ⨆ (sP : ℕ) (s2P : ℕ) (cP : ℕ) (scrP : ℕ),
      ⌜args = [sP, sub.length, s2P, sub2.length, kappa1, K, s, cP, scrP] ∧ r = res.2⌝ *
      Assn.list sP sub *
      Assn.list s2P sub2 *
      Assn.list cP res.1 *
      Assn.list scrP (List.replicate (2 * (K + 1)) 0)

def combineUncolorRelabelCost (m' m2 K s : ℕ) : ℕ :=
  160 * m' + 60 * m2 + (70 * K + 75) * s + 100 * K + 250

private theorem combineUncolorRelabelProg_omeets {w : ℕ} {p : Program}
    {f shiftP countP pickP applyP fillP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (combineUncolorRelabelProg shiftP countP pickP applyP fillP))
    (hshift : OMeets (Oracle.priv isPriv) w p shiftP
      (((shiftSub2Spec w).withCost fun x _ => 60 * x.1.length + 30).toOSpec Unit))
    (hcount : OMeets (Oracle.priv isPriv) w p countP
      (((countClassesSpec w).withCost fun x _ => 70 * x.1.length + 30).toOSpec Unit))
    (hpick : OMeets (Oracle.priv isPriv) w p pickP
      (((pickDropRelabelSpec w).withCost fun x _ =>
        (70 * x.1 + 75) * x.2.1 + 60 * x.1 + 60).toOSpec Unit))
    (happly : OMeets (Oracle.priv isPriv) w p applyP
      (((applyRemapSpec w).withCost fun x _ => 80 * x.1.length + 35).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((combineUncolorRelabelSpec w).withCost fun x _ =>
        combineUncolorRelabelCost x.1.length x.2.1.length x.2.2.2.1 x.2.2.2.2.1).toOSpec Unit) := by
  sep_enter ⟨sub, sub2, kappa1, K, s, col⟩ with hnd hnd2 hsub hsub2 hle2 hleC hsK hmw hm2w hKw hw
  have hcost : combineUncolorRelabelCost sub.length sub2.length K s =
      160 * sub.length + 60 * sub2.length + (70 * K + 75) * s + 100 * K + 250 := rfl
  have hscr_split : List.replicate (2 * (K + 1)) 0 =
      List.replicate (K + 1) 0 ++ List.replicate (K + 1) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  set colC := shiftSub2Run kappa1 col sub2
  set cnt := countClassesRun colC (List.replicate (K + 1) 0) sub
  set marks := markDropsRun K s sub.length cnt (List.replicate (K + 1) 0)
  set rem := (relabelRun K marks).1
  have hne_2k1 : List.replicate (2 * (K + 1)) 0 ≠ [] := by simp
  have hmod_eq : combineUncolorRelabelModel sub sub2 kappa1 K s col = applyRemapRun rem colC sub := rfl
  sep_words
  have hscr_bound : scrP + 2 * (K + 1) ≤ 2 ^ w := by
    have := hwords_4 hne_2k1; simp at this; wr_omega
  sep_apply (congrArg (Assn.list scrP) hscr_split)
  sep_apply (Assn.list_append scrP (List.replicate (K + 1) 0) (List.replicate (K + 1) 0)).le
  sep_step; sep_step; sep_step
  have hremP : remap = scrP + (List.replicate (K + 1) 0).length := by
    rw [hremap, List.length_replicate]
  subst hremP
  have hcolC_len : colC.length = col.length := shiftSub2Run_length kappa1 col sub2
  have hcnt_len : cnt.length = K + 1 :=
    (countClassesRun_length colC _ sub).trans List.length_replicate
  have hcnt_le : ∀ c, 1 ≤ c → c ≤ K → cnt.getD c 0 ≤ sub.length := fun c hc1 hcK =>
    countClassesRun_from_zero_le colC sub hc1 hcK
  have hmd := markDropsRun_spec hsK hcnt_le
  dsimp only at hmd
  have hrel := relabelRun_spec hmd.1 hmd.2.2.1
  dsimp only at hrel
  have hrem_len : rem.length = K + 1 := hrel.1
  sep_step from (sub2, kappa1, K, col)
  sep_step from (sub, K, colC)
  sep_step from (K, s, sub.length, cnt)
  sep_step from (sub, colC, rem)
  sep_step
  have hrecomb : Assn.list scrP cnt * Assn.list (scrP + (List.replicate (K + 1) 0).length) rem ≤
      Assn.list scrP (cnt ++ rem) := by
    rw [List.length_replicate, ← hcnt_len]
    exact (Assn.list_append scrP cnt rem).ge
  sep_apply hrecomb
  have hcat_len : (cnt ++ rem).length = 2 * (K + 1) := by
    rw [List.length_append, hcnt_len, hrem_len]; omega
  sep_step from (cnt ++ rem, 0)
  sep_apply (congrArg (fun k => Assn.list scrP (List.replicate k 0)) hcat_len)
  sep_run
  exact fun e he => by rw [hrem_len]; have := hleC e he; wr_omega

theorem combineUncolorRelabelProg_meetsPriv {w : ℕ} {p : Program}
    {f shiftP countP pickP applyP fillP : ℕ}
    (hp : p.procs[f]? = some (combineUncolorRelabelProg shiftP countP pickP applyP fillP))
    (hshift : MeetsPriv w p shiftP ((shiftSub2Spec w).withCost fun x _ => 60 * x.1.length + 30))
    (hcount : MeetsPriv w p countP ((countClassesSpec w).withCost fun x _ => 70 * x.1.length + 30))
    (hpick : MeetsPriv w p pickP ((pickDropRelabelSpec w).withCost fun x _ =>
      (70 * x.1 + 75) * x.2.1 + 60 * x.1 + 60))
    (happly : MeetsPriv w p applyP ((applyRemapSpec w).withCost fun x _ => 80 * x.1.length + 35))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((combineUncolorRelabelSpec w).withCost fun x _ =>
      combineUncolorRelabelCost x.1.length x.2.1.length x.2.2.2.1 x.2.2.2.2.1) :=
  fun isPriv => combineUncolorRelabelProg_omeets isPriv hp
    (hshift isPriv) (hcount isPriv) (hpick isPriv) (happly isPriv) (hfill isPriv)

theorem combineUncolorRelabelProg_meetsPrivO {w : ℕ} {p : Program}
    {f shiftP countP findMinP pickP applyP fillP : ℕ}
    (hp : p.procs[f]? = some (combineUncolorRelabelProg shiftP countP pickP applyP fillP))
    (hshift : p.procs[shiftP]? = some shiftSub2Prog)
    (hcount : p.procs[countP]? = some countClassesProg)
    (hfind : p.procs[findMinP]? = some findMinClassProg)
    (hpick : p.procs[pickP]? = some (pickDropRelabelProg findMinP))
    (happly : p.procs[applyP]? = some applyRemapProg)
    (hfill : p.procs[fillP]? = some fill) :
    MeetsPrivO w p f (combineUncolorRelabelSpec w) fun x _ =>
      x.1.length + x.2.1.length + (x.2.2.2.2.1 + 1) * x.2.2.2.1 + x.2.2.2.2.1 + 1 :=
  MeetsPrivO.of_meetsPriv
    (combineUncolorRelabelProg_meetsPriv hp
      (shiftSub2Prog_meetsPriv hshift)
      (countClassesProg_meetsPriv hcount)
      (pickDropRelabelProg_meetsPriv hpick (findMinClassProg_meetsPriv hfind))
      (applyRemapProg_meetsPriv happly)
      (fill_meetsPriv hfill))
    ⟨250, fun ⟨⟨sub, sub2, kappa1, K, s, col⟩, _⟩ => by
      simp only [combineUncolorRelabelCost]
      have hmul : (70 * K + 75) * s = 70 * (s * K) + 75 * s := by ring
      have hmul2 : (s + 1) * K = s * K + K := by ring
      rw [hmul, hmul2]
      wr_omega⟩

end Vizing
