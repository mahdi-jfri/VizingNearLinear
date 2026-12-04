module

public import Vizing.Sec10Prog.SubgraphMultModel
public import Vizing.Graph.ParallelPairProg
public import Vizing.Prob.OracleGlue
public import WordRAM.Sep.Tactic
public import WordRAM.Syntax

/-!
# Computing subgraph maximum multiplicity in `O(m' + 1)` time (`subMaxMultProg`)

Provides `subMaxMultProg (bucketP scanP fillP) (edges, sub, m', head, deg, scr)` together with
its sub-procedures `subMaxMultPass1`, `subMaxMultPass2`, and `subMaxMultScan`. Reuses `ppBucket`
(`Vizing/Graph/`) and `fill` (`WordRAM.Std.Array`) to compute
`maxEdgeMultiplicity (subgraphEdges es sub)` in `O(m' + 1)` deterministic time with no scan of
`V`, restoring `head[0..n-1]`, `deg[0..n-1]`, and `scr[0..2*m'-1]` to all zeros, proved under
`MeetsPriv` (uniformly over every private dictionary region `isPriv`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### WordRAM procedures -/

/-- Pass 1 on one linked-list bucket: increment `cnt[max(u, v)]` for each edge in the bucket
and return the updated maximum multiplicity. -/
wram_def subMaxMultPass1 (edges, sub, next, p, cnt, mx) {
  while p {
    k := p - 1
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    if u < v {
      u := v
    } else {
      skip
    }
    c := mem[cnt + u] + 1
    mem[cnt + u] := c
    if mx < c {
      mx := c
    } else {
      skip
    }
    p := mem[next + k]
  }
  return mx
}

/-- Pass 2 on one linked-list bucket: clear `cnt[max(u, v)] := 0` for every edge in the bucket. -/
wram_def subMaxMultPass2 (edges, sub, next, p, cnt) {
  while p {
    k := p - 1
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    if u < v {
      u := v
    } else {
      skip
    }
    mem[cnt + u] := 0
    p := mem[next + k]
  }
  return 0
}

/-- Scan all active buckets, returning the maximum edge multiplicity and clearing `head`,
`active`, and `cnt` back to all zeros. -/
wram_def subMaxMultScan (pass1P pass2P : ℕ)
    (edges, sub, head, next, active, actLen, cnt) {
  mx := 0
  for i in 0 .. actLen {
    u := mem[active + i]
    p := mem[head + u]
    mx := pass1P(edges, sub, next, p, cnt, mx)
    r := pass2P(edges, sub, next, p, cnt)
    mem[head + u] := 0
    mem[active + i] := 0
  }
  return mx
}

/-- Top-level `O(m' + 1)` maximum edge multiplicity procedure: buckets edges by `min(u, v)` via
`ppBucket`, scans all active buckets with `subMaxMultScan`, zeroes `next` via `fill`, and returns
`maxEdgeMultiplicity (subgraphEdges es sub)`. Uses `2 * m'` scratch cells (`scr[0..2*m'-1]`). -/
wram_def subMaxMultProg (bucketP scanP fillP : ℕ) (edges, sub, m', head, deg, scr) {
  next := scr
  active := scr + m'
  al := bucketP(edges, sub, m', head, next, active)
  mx := scanP(edges, sub, head, next, active, al, deg)
  r := fillP(next, m', 0)
  return mx
}

/-! ### Specifications -/

def subMaxMultPass1Spec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × List ℕ × ℕ) where
  pre := fun ⟨n, es, sub, next, pStart, cnt, mx⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, cntP, mx] ∧
        (∀ x ∈ sub, x < es.length) ∧
        next.length = sub.length ∧
        pStart ≤ sub.length ∧
        (∀ j < sub.length, next.getD j 0 ≤ j) ∧
        cnt.length = n ∧
        (∀ v < n, cnt.getD v 0 + (ppChain next sub.length pStart).length ≤ sub.length) ∧
        sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list cntP cnt
  post := fun ⟨_, es, sub, next, pStart, cnt, mx⟩ args r =>
    let res := multPass1Run es sub (cnt, mx) (ppChain next sub.length pStart)
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, cntP, mx] ∧ r = res.2⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list cntP res.1

def subMaxMultPass2Spec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × List ℕ) where
  pre := fun ⟨n, es, sub, next, pStart, cnt⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, cntP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        next.length = sub.length ∧
        pStart ≤ sub.length ∧
        (∀ j < sub.length, next.getD j 0 ≤ j) ∧
        cnt.length = n ∧
        sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list cntP cnt
  post := fun ⟨_, es, sub, next, pStart, cnt⟩ args r =>
    let cnt' := multPass2Run es sub cnt (ppChain next sub.length pStart)
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, cntP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list cntP cnt'

def subMaxMultScanSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨n, es, sub⟩ args =>
    let bst := ppBucketRun es sub sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, headP, nextP, actP, bst.active.length, cntP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP bst.head *
      Assn.list nextP bst.next *
      Assn.list actP (padZeros bst.active sub.length) *
      Assn.list cntP (List.replicate n 0)
  post := fun ⟨n, es, sub⟩ args r =>
    let bst := ppBucketRun es sub sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (cntP : ℕ),
      ⌜args = [eP, sP, headP, nextP, actP, bst.active.length, cntP] ∧
        r = maxEdgeMultiplicity (subgraphEdges es sub)⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list nextP bst.next *
      Assn.list actP (List.replicate sub.length 0) *
      Assn.list cntP (List.replicate n 0)

def subMaxMultSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨n, es, sub⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (scrP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, degP, scrP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list scrP (List.replicate (2 * sub.length) 0)
  post := fun ⟨n, es, sub⟩ args r =>
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (scrP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, degP, scrP] ∧
        r = maxEdgeMultiplicity (subgraphEdges es sub)⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list scrP (List.replicate (2 * sub.length) 0)

def subMaxMultCost (m' : ℕ) : ℕ := 650 * m' + 120

/-! ### Proofs (`MeetsPriv`) -/

private theorem ppChain_drop_step' {next : List ℕ} {m t k : ℕ} {bucket : List ℕ}
    (hk : k < m) (hdec : ∀ j < m, next.getD j 0 ≤ j)
    (hdrop : ppChain next m (k + 1) = bucket.drop t) :
    ∃ ht : t < bucket.length,
      bucket[t]'ht = k ∧
      ppChain next m (next.getD k 0) = bucket.drop (t + 1) := by
  have hch : ppChain next m (k + 1) = k :: ppChain next m (next.getD k 0) :=
    ppChain_succ_sub hk hdec
  have hdrop_eq : k :: ppChain next m (next.getD k 0) = bucket.drop t := hch.symm.trans hdrop
  have ht_lt : t < bucket.length := by
    by_contra hge
    have hnil : bucket.drop t = [] := List.drop_eq_nil_iff.2 (Nat.le_of_not_lt hge)
    rw [hnil] at hdrop_eq; exact List.cons_ne_nil _ _ hdrop_eq
  rw [List.drop_eq_getElem_cons ht_lt] at hdrop_eq
  exact ⟨ht_lt, (List.cons.inj hdrop_eq).1.symm, (List.cons.inj hdrop_eq).2⟩

theorem subMaxMultPass1_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some subMaxMultPass1) :
    MeetsPriv w p f ((subMaxMultPass1Spec w).withCost fun x _ =>
      120 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) := by
  intro isPriv
  sep_enter ⟨n, es, sub, next, pStart, cnt, mx⟩ with hsub hnl hp_le hdec hcl hcb hmw hw
  set bucket := ppChain next sub.length pStart
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have hbucket_lt : ∀ k ∈ bucket, k < sub.length := fun k hk =>
    ppChain_mem_lt' hdec hp_le hk
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let pCur := s.1
      let t := s.2.1
      let cur := multPass1Run es sub (cnt, mx) (bucket.take t)
      ⟨[eP, sP, nextP, pCur, cntP, cur.2, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2.1, s.2.2.2.2.2.2],
       (),
       t ≤ bucket.length ∧ pCur ≤ sub.length ∧ ppChain next sub.length pCur = bucket.drop t,
       110 * (bucket.length - t) + 10,
       [Assn.list eP (edgeCells (toNatEdges es)),
        Assn.list sP sub,
        Assn.list nextP next,
        Assn.list cntP cur.1]⟩)
    (fun s => bucket.length - s.2.1) from (pStart, 0, 0, 0, 0, 0, 0) with ⟨pCur, t, tk, te, tu, tv, tc⟩
  · obtain ⟨k, rfl⟩ : ∃ k, pCur = k + 1 := ⟨pCur - 1, by wr_omega⟩
    have hk : k < sub.length := by wr_omega
    obtain ⟨ht_lt, hbk, hdrop_next⟩ := ppChain_drop_step' hk hdec hinv_2
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    have hhi_eq : subHi es sub k = max (es[sub[k]]).1.val (es[sub[k]]).2.val :=
      subHi_eq hk he_lt
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) = (es[sub[k]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) = (es[sub[k]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[k]]).1.val < n := (es[sub[k]]).1.isLt
    have hv_lt : (es[sub[k]]).2.val < n := (es[sub[k]]).2.isLt
    have hcur_inv := multPass1Run_inv hsub (bucket.take t) cnt mx hcl
      (fun j hj => hbucket_lt j (List.mem_of_mem_take hj))
    set cur := multPass1Run es sub (cnt, mx) (bucket.take t)
    have hcur_len : cur.1.length = n := hcur_inv.1
    have hcur_le : ∀ v < n, cur.1.getD v 0 + 1 ≤ sub.length := fun v hv => by
      rw [hcur_inv.2.1 v hv]
      have hcp : (bucket.take t).countP (fun j => decide (subHi es sub j = v)) ≤ (bucket.take t).length :=
        List.countP_le_length
      have htl : (bucket.take t).length = t := List.length_take_of_le (by wr_omega)
      have hb_v := hcb v hv
      wr_omega
    have hstep_eq : multPass1Run es sub (cnt, mx) (bucket.take (t + 1)) =
        multPass1Step es sub cur k := by
      rw [multPass1Run_take_succ es sub (cnt, mx) bucket ht_lt, hbk]
    have hnk_le : next[k]'(by wr_omega) ≤ k := by
      have := hdec k hk
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hdrop_next' : ppChain next sub.length (next[k]'(by wr_omega)) = bucket.drop (t + 1) := by
      rwa [← List.getD_eq_getElem next 0 (by wr_omega)]
    sep_words
    sep_step; sep_step; sep_step; sep_step
    have hu_val : u = (es[sub[k]]).1.val := by rw [hu, ← hu_eq]
    have hv_val : v = (es[sub[k]]).2.val := by rw [hv, ← hv_eq]
    subst hu_val; subst hv_val
    sep_step
    · have hhi_v : subHi es sub k = (es[sub[k]]).2.val := by
        rw [hhi_eq, Nat.max_eq_right (by wr_omega)]
      have hc_le : cur.1[(es[sub[k]]).2.val]'(by wr_omega) + 1 ≤ sub.length := by
        have := hcur_le _ hv_lt
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
      have hstep_v : multPass1Run es sub (cnt, mx) (bucket.take (t + 1)) =
          (cur.1.set (es[sub[k]]).2.val (cur.1[(es[sub[k]]).2.val]'(by wr_omega) + 1),
           max cur.2 (cur.1[(es[sub[k]]).2.val]'(by wr_omega) + 1)) := by
        rw [hstep_eq]
        dsimp only [multPass1Step]
        rw [hhi_v, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step; subst hu_1; sep_step; sep_step; subst hc
      sep_apply (congrArg (Assn.list cntP) (congrArg Prod.fst hstep_v).symm)
      sep_run
      all_goals (rw [hstep_v]; dsimp only; wr_omega)
    · have hhi_u : subHi es sub k = (es[sub[k]]).1.val := by
        rw [hhi_eq, Nat.max_eq_left (by wr_omega)]
      have hc_le : cur.1[(es[sub[k]]).1.val]'(by wr_omega) + 1 ≤ sub.length := by
        have := hcur_le _ hu_lt
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
      have hstep_u : multPass1Run es sub (cnt, mx) (bucket.take (t + 1)) =
          (cur.1.set (es[sub[k]]).1.val (cur.1[(es[sub[k]]).1.val]'(by wr_omega) + 1),
           max cur.2 (cur.1[(es[sub[k]]).1.val]'(by wr_omega) + 1)) := by
        rw [hstep_eq]
        dsimp only [multPass1Step]
        rw [hhi_u, List.getD_eq_getElem _ _ (by wr_omega)]
      sep_step; sep_step; sep_step; subst hc
      sep_apply (congrArg (Assn.list cntP) (congrArg Prod.fst hstep_u).symm)
      sep_run
      all_goals (rw [hstep_u]; dsimp only; wr_omega)
  · have ht_eq : t = bucket.length := by
      rw [ppChain_zero_eq] at hinv_2
      have := List.drop_eq_nil_iff.mp hinv_2.symm
      wr_omega
    have htake : bucket.take t = bucket := by rw [ht_eq, List.take_length]
    sep_apply (congrArg (fun l => Assn.list cntP (multPass1Run es sub (cnt, mx) l).1) htake)
    sep_run
    rw [htake]

theorem subMaxMultPass2_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some subMaxMultPass2) :
    MeetsPriv w p f ((subMaxMultPass2Spec w).withCost fun x _ =>
      90 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) := by
  intro isPriv
  sep_enter ⟨n, es, sub, next, pStart, cnt⟩ with hsub hnl hp_le hdec hcl hmw hw
  set bucket := ppChain next sub.length pStart
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have hlen_run : ∀ t, (multPass2Run es sub cnt (bucket.take t)).length = n := fun t => by
    have hfold : ∀ (l : List ℕ) (c : List ℕ), (l.foldl (multPass2Step es sub) c).length = c.length := by
      intro l
      induction l with
      | nil => intro c; rfl
      | cons a rest ih => intro c; simp [List.foldl_cons, multPass2Step, ih]
    exact (hfold _ cnt).trans hcl
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let pCur := s.1
      let t := s.2.1
      ⟨[eP, sP, nextP, pCur, cntP, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2],
       (),
       t ≤ bucket.length ∧ pCur ≤ sub.length ∧ ppChain next sub.length pCur = bucket.drop t,
       80 * (bucket.length - t) + 10,
       [Assn.list eP (edgeCells (toNatEdges es)),
        Assn.list sP sub,
        Assn.list nextP next,
        Assn.list cntP (multPass2Run es sub cnt (bucket.take t))]⟩)
    (fun s => bucket.length - s.2.1) from (pStart, 0, 0, 0, 0, 0) with ⟨pCur, t, tk, te, tu, tv⟩
  · obtain ⟨k, rfl⟩ : ∃ k, pCur = k + 1 := ⟨pCur - 1, by wr_omega⟩
    have hk : k < sub.length := by wr_omega
    obtain ⟨ht_lt, hbk, hdrop_next⟩ := ppChain_drop_step' hk hdec hinv_2
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    have hhi_eq : subHi es sub k = max (es[sub[k]]).1.val (es[sub[k]]).2.val :=
      subHi_eq hk he_lt
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) = (es[sub[k]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) = (es[sub[k]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[k]]).1.val < n := (es[sub[k]]).1.isLt
    have hv_lt : (es[sub[k]]).2.val < n := (es[sub[k]]).2.isLt
    have hcur_len : (multPass2Run es sub cnt (bucket.take t)).length = n := hlen_run t
    have hstep_eq : multPass2Run es sub cnt (bucket.take (t + 1)) =
        (multPass2Run es sub cnt (bucket.take t)).set (subHi es sub k) 0 := by
      rw [multPass2Run_take_succ es sub cnt bucket ht_lt, hbk]; rfl
    have hnk_le : next[k]'(by wr_omega) ≤ k := by
      have := hdec k hk
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hdrop_next' : ppChain next sub.length (next[k]'(by wr_omega)) = bucket.drop (t + 1) := by
      rwa [← List.getD_eq_getElem next 0 (by wr_omega)]
    sep_words
    sep_step; sep_step; sep_step; sep_step
    have hu_val : u = (es[sub[k]]).1.val := by rw [hu, ← hu_eq]
    have hv_val : v = (es[sub[k]]).2.val := by rw [hv, ← hv_eq]
    subst hu_val; subst hv_val
    sep_step
    · have hhi_v : subHi es sub k = (es[sub[k]]).2.val := by
        rw [hhi_eq, Nat.max_eq_right (by wr_omega)]
      have hset_v : (multPass2Run es sub cnt (bucket.take t)).set (es[sub[k]]).2.val 0 =
          multPass2Run es sub cnt (bucket.take (t + 1)) := by
        rw [hstep_eq, hhi_v]
      sep_step; subst hu_1; sep_step
      sep_apply (congrArg (Assn.list cntP) hset_v)
      sep_run
    · have hhi_u : subHi es sub k = (es[sub[k]]).1.val := by
        rw [hhi_eq, Nat.max_eq_left (by wr_omega)]
      have hset_u : (multPass2Run es sub cnt (bucket.take t)).set (es[sub[k]]).1.val 0 =
          multPass2Run es sub cnt (bucket.take (t + 1)) := by
        rw [hstep_eq, hhi_u]
      sep_step; sep_step
      sep_apply (congrArg (Assn.list cntP) hset_u)
      sep_run
  · have ht_eq : t = bucket.length := by
      rw [ppChain_zero_eq] at hinv_2
      have := List.drop_eq_nil_iff.mp hinv_2.symm
      wr_omega
    have htake : bucket.take t = bucket := by rw [ht_eq, List.take_length]
    sep_apply (congrArg (fun l => Assn.list cntP (multPass2Run es sub cnt l)) htake)
    sep_run

private theorem subMaxMultScan_omeets {w : ℕ} {p : Program} {f p1P p2P : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (subMaxMultScan p1P p2P))
    (hp1 : OMeets (Oracle.priv isPriv) w p p1P
      (((subMaxMultPass1Spec w).withCost fun x _ =>
        120 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20).toOSpec Unit))
    (hp2 : OMeets (Oracle.priv isPriv) w p p2P
      (((subMaxMultPass2Spec w).withCost fun x _ =>
        90 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((subMaxMultScanSpec w).withCost fun x _ => 450 * x.2.2.length + 50).toOSpec Unit) := by
  sep_enter ⟨n, es, sub⟩ with hl hsub hmw hw
  set bst := ppBucketRun es sub sub.length
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  have hal_le : bst.active.length ≤ sub.length := hbinv.active_len_le
  have hsum0 : (bst.active.flatMap (loBucket es sub sub.length)).length = sub.length :=
    ppBucket_active_sum_len hsub
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      let mx := (bst.active.take i).foldl (fun acc u => max acc (bucketMaxMult es sub u)) 0
      let remLen := ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length
      ⟨[eP, sP, headP, nextP, actP, bst.active.length, cntP, mx, i, t.1, t.2.1, t.2.2], (),
       i ≤ bst.active.length,
       230 * remLen + 120 * (bst.active.length - i) + 20,
       [Assn.list eP (edgeCells (toNatEdges es)),
        Assn.list sP sub,
        Assn.list headP (clearAt bst.head bst.active i),
        Assn.list nextP bst.next,
        Assn.list actP (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i),
        Assn.list cntP (List.replicate n 0)]⟩) with ⟨tu, tp, tr⟩
  · have hi : i < bst.active.length := hhi
    set mx := (bst.active.take i).foldl (fun acc u => max acc (bucketMaxMult es sub u)) 0
    set u := bst.active[i]
    set bucket := loBucket es sub sub.length u
    have hu_mem : u ∈ bst.active := List.getElem_mem hi
    have hu_lt : u < n := hbinv.active_lt u hu_mem
    have hact_len : (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i).length = sub.length := by
      simp [length_padZeros hal_le]; wr_omega
    have hact_get : (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i)[i]'(by wr_omega) = u := by
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_replicate, Nat.sub_self, List.getElem_drop, Nat.add_zero]
      simp only [padZeros, List.getElem_append_left hi, u]
    have hu_not_mem : u ∉ bst.active.take i := by
      intro hmem
      obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmem
      have hj_len : j < i := by simp at hj_lt; omega
      rw [List.getElem_take] at hj_eq
      have := (List.Nodup.getElem_inj_iff hbinv.active_nodup).1 hj_eq
      omega
    have hhd_len : (clearAt bst.head bst.active i).length = n := by
      rw [length_clearAt, hbinv.head_len]
    have hhead_get : (clearAt bst.head bst.active i)[u]'(by wr_omega) = bst.head.getD u 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega),
        clearAt_getD (by rw [hbinv.head_len]; exact hu_lt),
        ite_eq_right_iff.2 fun h => absurd h hu_not_mem]
    have hchain_eq : ppChain bst.next sub.length (bst.head.getD u 0) = bucket :=
      hbinv.chain_eq u hu_lt
    have hbucket_lt : ∀ k ∈ bucket, k < sub.length := fun k hk =>
      ppChain_mem_lt' hbinv.next_dec (hbinv.head_le u hu_lt) (hchain_eq.symm ▸ hk)
    have hbucket_len_le : bucket.length ≤ sub.length := by
      have hdrop_eq : bst.active.drop i = u :: bst.active.drop (i + 1) := List.drop_eq_getElem_cons hi
      have h1 : ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length =
          bucket.length + ((bst.active.drop (i + 1)).flatMap (loBucket es sub sub.length)).length := by
        rw [hdrop_eq, List.flatMap_cons, List.length_append]
      have htake_drop : (bst.active.flatMap (loBucket es sub sub.length)).length =
          ((bst.active.take i).flatMap (loBucket es sub sub.length)).length +
          ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length := by
        conv_lhs => rw [← List.take_append_drop i bst.active]
        rw [List.flatMap_append, List.length_append]
      omega
    have hp1_res := multPass1Run_from_zero hsub hbucket_lt mx
    have hp2_clear : multPass2Run es sub (multPass1Run es sub (List.replicate n 0, mx) bucket).1 bucket =
        List.replicate n 0 := by
      apply multPass2Run_clear bucket _ hp1_res.1
      intro v hv hnz
      rw [hp1_res.2.1 v hv] at hnz
      have hpos : 0 < bucket.countP (fun k => decide (subHi es sub k = v)) := Nat.pos_of_ne_zero hnz
      obtain ⟨k, hk_mem, hk_eq⟩ := List.countP_pos_iff.mp hpos
      exact ⟨k, hk_mem, of_decide_eq_true hk_eq⟩
    have htake_mx : (bst.active.take (i + 1)).foldl (fun acc v => max acc (bucketMaxMult es sub v)) 0 =
        (multPass1Run es sub (List.replicate n 0, mx) bucket).2 := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact hp1_res.2.2.symm
    have hrem_split : ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length =
        bucket.length + ((bst.active.drop (i + 1)).flatMap (loBucket es sub sub.length)).length := by
      rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, List.length_append]
    have hclr_head : (clearAt bst.head bst.active i).set u 0 = clearAt bst.head bst.active (i + 1) :=
      (clearAt_succ hi).symm
    have hclr_act : (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i).set i 0 =
        List.replicate (i + 1) 0 ++ (padZeros bst.active sub.length).drop (i + 1) :=
      replicate_append_drop_set (by rw [length_padZeros hal_le]; wr_omega)
    sep_words
    sep_step; sep_step
    have hu_eq : u_1 = u := by rw [hu_1, hact_get]
    subst hu_eq
    have hp_eq : p_1 = bst.head.getD u 0 := by rw [hp_1, hhead_get]
    subst hp_eq
    sep_step from (⟨n, es, sub, bst.next, bst.head.getD u 0, List.replicate n 0, mx⟩ :
      Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × List ℕ × ℕ)
    sep_step from (⟨n, es, sub, bst.next, bst.head.getD u 0,
      (multPass1Run es sub (List.replicate n 0, mx) (ppChain bst.next sub.length (bst.head.getD u 0))).1⟩ :
      Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × List ℕ)
    have hcnt_clear : multPass2Run es sub
        (multPass1Run es sub (List.replicate n 0, mx) (ppChain bst.next sub.length (bst.head.getD u 0))).1
        (ppChain bst.next sub.length (bst.head.getD u 0)) = List.replicate n 0 := by
      simp only [hchain_eq]; exact hp2_clear
    sep_apply (congrArg (Assn.list cntP) hcnt_clear)
    sep_run
    all_goals
      first
      | exact hbinv.next_len
      | exact hbinv.head_le u hu_lt
      | exact hbinv.next_dec
      | (intro v hv; rw [getD_replicate_zero, hchain_eq]; wr_omega)
      | (rw [hchain_eq]; exact hp1_res.1)
      | (rw [hchain_eq, htake_mx])
      | (rw [hchain_eq] at *; wr_omega)
  · have hhead_zero : clearAt bst.head bst.active bst.active.length = List.replicate n 0 := by
      rw [← hbinv.head_len]
      exact clearAt_eq_replicate_zero fun v hv hnot => by
        by_contra hne
        exact hnot ((hbinv.active_mem_iff v (by rw [← hbinv.head_len]; exact hv)).2 hne)
    have hact_zero : List.replicate bst.active.length 0 ++
        (padZeros bst.active sub.length).drop bst.active.length = List.replicate sub.length 0 := by
      rw [padZeros_drop_length_eq_replicate, ← List.replicate_add]
      congr 1; wr_omega
    have hmx_end : (bst.active.take bst.active.length).foldl
        (fun acc u => max acc (bucketMaxMult es sub u)) 0 =
        maxEdgeMultiplicity (subgraphEdges es sub) := by
      rw [List.take_length]
      exact foldl_bucketMaxMult_eq hl hsub
    sep_apply (congrArg (Assn.list headP) hhead_zero)
    sep_apply (congrArg (Assn.list actP) hact_zero)
    sep_run
  · simp only [List.drop_zero, hsum0]; wr_omega

theorem subMaxMultScan_meetsPriv {w : ℕ} {p : Program} {f p1P p2P : ℕ}
    (hp : p.procs[f]? = some (subMaxMultScan p1P p2P))
    (hp1 : MeetsPriv w p p1P ((subMaxMultPass1Spec w).withCost fun x _ =>
      120 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20))
    (hp2 : MeetsPriv w p p2P ((subMaxMultPass2Spec w).withCost fun x _ =>
      90 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20)) :
    MeetsPriv w p f ((subMaxMultScanSpec w).withCost fun x _ => 450 * x.2.2.length + 50) :=
  fun isPriv => subMaxMultScan_omeets isPriv hp (hp1 isPriv) (hp2 isPriv)

private theorem subMaxMultProg_omeets {w : ℕ} {p : Program} {f bucketP scanP fillP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (subMaxMultProg bucketP scanP fillP))
    (hbucket : OMeets (Oracle.priv isPriv) w p bucketP
      (((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25).toOSpec Unit))
    (hscan : OMeets (Oracle.priv isPriv) w p scanP
      (((subMaxMultScanSpec w).withCost fun x _ => 450 * x.2.2.length + 50).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub⟩ with hl hsub hmw hw
  have hcost : subMaxMultCost sub.length = 650 * sub.length + 120 := rfl
  have hscr_split : List.replicate (2 * sub.length) 0 =
      List.replicate sub.length 0 ++ List.replicate sub.length 0 := by
    rw [← List.replicate_add]; congr 1; omega
  sep_apply (congrArg (Assn.list scrP) hscr_split)
  sep_apply (Assn.list_append scrP (List.replicate sub.length 0) (List.replicate sub.length 0)).le
  sep_words
  sep_step; sep_step
  have hact_eq : active = scrP + (List.replicate sub.length 0).length := by
    rw [hactive, List.length_replicate]
  subst hact_eq
  sep_step from (⟨n, es, sub⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
  sep_step from (⟨n, es, sub⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
  have hnext_len : (ppBucketRun es sub sub.length).next.length = sub.length :=
    (ppBucketRun_inv hsub sub.length le_rfl).next_len
  sep_step from ((ppBucketRun es sub sub.length).next, 0)
  have hrecomb : Assn.list scrP (List.replicate (ppBucketRun es sub sub.length).next.length 0) *
      Assn.list (scrP + (List.replicate sub.length 0).length) (List.replicate sub.length 0) ≤
      Assn.list scrP (List.replicate (2 * sub.length) 0) := by
    rw [hnext_len, hscr_split]
    exact (Assn.list_append scrP (List.replicate sub.length 0) (List.replicate sub.length 0)).ge
  sep_apply hrecomb
  sep_run

theorem subMaxMultProg_meetsPriv {w : ℕ} {p : Program} {f bucketP scanP fillP : ℕ}
    (hp : p.procs[f]? = some (subMaxMultProg bucketP scanP fillP))
    (hbucket : MeetsPriv w p bucketP ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25))
    (hscan : MeetsPriv w p scanP ((subMaxMultScanSpec w).withCost fun x _ => 450 * x.2.2.length + 50))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length) :=
  fun isPriv => subMaxMultProg_omeets isPriv hp (hbucket isPriv) (hscan isPriv) (hfill isPriv)

theorem subMaxMultProg_meetsPrivO {w : ℕ} {p : Program} {f bucketP scanP fillP : ℕ}
    (hp : p.procs[f]? = some (subMaxMultProg bucketP scanP fillP))
    (hbucket : MeetsPriv w p bucketP ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25))
    (hscan : MeetsPriv w p scanP ((subMaxMultScanSpec w).withCost fun x _ => 450 * x.2.2.length + 50))
    (hfill : p.procs[fillP]? = some fill) :
    MeetsPrivO w p f (subMaxMultSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (subMaxMultProg_meetsPriv hp hbucket hscan (fill_meetsPriv hfill))
    ⟨650, fun _ => by simp only [subMaxMultCost]; wr_omega⟩

end Vizing
