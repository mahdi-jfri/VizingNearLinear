module

public import Vizing.Graph.ParallelPairModel
public import Vizing.Graph.IncidenceProg

/-!
# Parallel-edge pairing sub-procedures (`ppBucket`, `ppPass1`, `ppPass2`)

This file implements and verifies the three single-loop sub-procedures of Stage A
(parallel-edge pairing for loopless multigraphs):
- `ppBucket`: buckets edge positions `0 .. m' - 1` by `lo = min(u, v)` into `(head, next, active)`
  matching `ppBucketRun`, in `O(m' + 1)` time.
- `ppPass1`: scans one linked-list bucket, pairing parallel edges into `(out1, out2)` and recording
  unpaired edges in `seen`, matching `ppPass1Run`, in `O(|bucket| + 1)` time.
- `ppPass2`: rescans the bucket, emitting remaining unpaired edges from `seen` into `rem` and
  clearing every touched entry of `seen` back to `0`, matching `ppPass2Run`, in `O(|bucket| + 1)`
  time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Helper: `ppBucket` -/

/-- Bucket the `m'` subgraph edges by `lo = min(u, v)` into singly-linked lists `(head, next)`
and collect distinct bucket roots in `active`. Returns `actLen`. -/
wram_def ppBucket (edges, sub, m', head, next, active) {
  al := 0
  for k in 0 .. m' {
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    if v < u {
      u := v
    } else {
      skip
    }
    h := mem[head + u]
    if h == 0 {
      mem[active + al] := u
      al := al + 1
    } else {
      skip
    }
    mem[next + k] := h
    mem[head + u] := k + 1
  }
  return al
}

/-- Specification of `ppBucket`: matches `ppBucketRun es sub sub.length` in `O(sub.length + 1)` time. -/
def ppBucketSpec (w : ℕ) : Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ) where
  pre := fun ⟨n, es, sub⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, nextP, actP] ∧
        (∀ x ∈ sub, x < es.length) ∧ sub.length + 1 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list nextP (List.replicate sub.length 0) *
      Assn.list actP (List.replicate sub.length 0)
  post := fun ⟨_, es, sub⟩ args r =>
    let st := ppBucketRun es sub sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, nextP, actP] ∧ r = st.active.length⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP st.head *
      Assn.list nextP st.next *
      Assn.list actP (padZeros st.active sub.length)

theorem ppBucket_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppBucket) :
    MeetsPriv w p f ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25) := by
  intro isPriv
  sep_enter ⟨n, es, sub⟩ with hsub hmw hw
  sep_apply (congrArg (Assn.list actP) (padZeros_nil sub.length)).symm
  sep_step
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ) =>
      let st := ppBucketRun es sub k
      ⟨[eP, sP, sub.length, headP, nextP, actP, st.active.length, k, t.1, t.2.1, t.2.2.1, t.2.2.2],
        (), k ≤ sub.length, 100 * (sub.length - k) + 10,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list headP st.head,
         Assn.list nextP st.next,
         Assn.list actP (padZeros st.active sub.length)]⟩) with ⟨e, u, v, h⟩
  · have hk : k < sub.length := hhi
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
      rw [length_edgeCells, length_toNatEdges]
    have hinv := ppBucketRun_inv hsub k (by wr_omega)
    set st := ppBucketRun es sub k
    have hst_hl : st.head.length = n := hinv.head_len
    have hst_nl : st.next.length = sub.length := hinv.next_len
    have hst_al : st.active.length ≤ k := hinv.active_len_le
    have hpad_len : (padZeros st.active sub.length).length = sub.length :=
      length_padZeros (by wr_omega)
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) = (es[sub[k]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) = (es[sub[k]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[k]]).1.val < n := (es[sub[k]]).1.isLt
    have hv_lt : (es[sub[k]]).2.val < n := (es[sub[k]]).2.isLt
    have hlo_eq : subLo es sub k = min (es[sub[k]]).1.val (es[sub[k]]).2.val :=
      subLo_eq hk he_lt
    sep_step; sep_step; sep_step; sep_step
    · -- `v < u`, so `lo = v`
      have hv_val : v_1 = (es[sub[k]]).2.val := by wr_omega
      have hlo_v : subLo es sub k = v_1 := by
        rw [hlo_eq, Nat.min_eq_right (by wr_omega), hv_val]
      sep_step; sep_step; sep_step
      · -- `h = 0`
        have hhd0 : st.head.getD v_1 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hh_1.symm.trans hcond_1
        have hstep : ppBucketRun es sub (k + 1) =
            { head := st.head.set v_1 (k + 1), next := st.next.set k 0,
              active := st.active ++ [v_1] } := by
          simp only [ppBucketRun_succ, ppBucketStep, st, hlo_v, hhd0, ↓reduceIte]
        sep_run
        · rw [hstep]; congr 1
        · rw [hstep]; exact padZeros_set_append (by wr_omega)
      · -- `h ≠ 0`
        have hhd_eq : st.head.getD v_1 0 = h_1 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hh_1.symm
        have hstep : ppBucketRun es sub (k + 1) =
            { head := st.head.set v_1 (k + 1), next := st.next.set k h_1,
              active := st.active } := by
          simp only [ppBucketRun_succ, ppBucketStep, st, hlo_v, hhd_eq, hcond_1, ↓reduceIte]
        sep_run
    · -- `u ≤ v`, so `lo = u`
      have hu_val : u_1 = (es[sub[k]]).1.val := by wr_omega
      have hlo_u : subLo es sub k = u_1 := by
        rw [hlo_eq, Nat.min_eq_left (by wr_omega), hu_val]
      sep_step; sep_step; sep_step
      · -- `h = 0`
        have hhd0 : st.head.getD u_1 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hh_1.symm.trans hcond_1
        have hstep : ppBucketRun es sub (k + 1) =
            { head := st.head.set u_1 (k + 1), next := st.next.set k 0,
              active := st.active ++ [u_1] } := by
          simp only [ppBucketRun_succ, ppBucketStep, st, hlo_u, hhd0, ↓reduceIte]
        sep_run
        · rw [hstep]; congr 1
        · rw [hstep]; exact padZeros_set_append (by wr_omega)
      · -- `h ≠ 0`
        have hhd_eq : st.head.getD u_1 0 = h_1 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hh_1.symm
        have hstep : ppBucketRun es sub (k + 1) =
            { head := st.head.set u_1 (k + 1), next := st.next.set k h_1,
              active := st.active } := by
          simp only [ppBucketRun_succ, ppBucketStep, st, hlo_u, hhd_eq, hcond_1, ↓reduceIte]
        sep_run
  · sep_run

theorem ppBucket_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppBucket) :
    Meets w p f ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25) :=
  (ppBucket_meetsPriv hp).meets

/-! ### Helper: `ppPass1` -/

/-- Pass 1 over one linked-list bucket starting at 1-based pointer `pStart`.
Pairs parallel edges into `(out1, out2)` (updating `mem[info] = pairCount`), and records
unpaired positions `k + 1` in `seen[hi(k)]`. -/
wram_def ppPass1 (edges, sub, next, pStart, seen, out1, out2, info) {
  p := pStart
  while p {
    k := p - 1
    p := mem[next + k]
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    if v < u {
      v := u
    } else {
      skip
    }
    s := mem[seen + v]
    if s == 0 {
      mem[seen + v] := k + 1
    } else {
      mem[seen + v] := 0
      c := mem[info]
      mem[out1 + c] := mem[sub + (s - 1)]
      mem[out2 + c] := e
      mem[info] := c + 1
    }
  }
  return 0
}

/-- Specification of `ppPass1`: matches `ppPass1Run es sub st (ppChain next sub.length pStart)` in
`O(|bucket| + 1)` time. -/
def ppPass1Spec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × PPPass1State × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, next, pStart, st, cap1, cap2⟩ args =>
    let bucket := ppChain next sub.length pStart
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (seenP : ℕ) (o1P : ℕ) (o2P : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, seenP, o1P, o2P, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        next.length = sub.length ∧
        pStart ≤ sub.length ∧
        (∀ j < sub.length, next.getD j 0 ≤ j) ∧
        st.seen.length = n ∧
        (∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length) ∧
        st.p1.length = st.p2.length ∧
        2 * st.p1.length + (seenEdges sub st.seen).length + bucket.length ≤ 2 * cap1 + 1 ∧
        2 * st.p2.length + (seenEdges sub st.seen).length + bucket.length ≤ 2 * cap2 + 1 ∧
        sub.length + 1 < 2 ^ w ∧ cap1 < 2 ^ w ∧ cap2 < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list seenP st.seen *
      Assn.list o1P (padZeros st.p1 cap1) *
      Assn.list o2P (padZeros st.p2 cap2) *
      (infoP ↦ st.p1.length)
  post := fun ⟨_, es, sub, next, pStart, st, cap1, cap2⟩ args r =>
    let bucket := ppChain next sub.length pStart
    let st' := ppPass1Run es sub st bucket
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (seenP : ℕ) (o1P : ℕ) (o2P : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, seenP, o1P, o2P, infoP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list seenP st'.seen *
      Assn.list o1P (padZeros st'.p1 cap1) *
      Assn.list o2P (padZeros st'.p2 cap2) *
      (infoP ↦ st'.p1.length)

theorem ppChain_succ_sub {next : List ℕ} {m k : ℕ} (hk : k < m)
    (hdec : ∀ j < m, next.getD j 0 ≤ j) :
    ppChain next m (k + 1) = k :: ppChain next m (next.getD k 0) := by
  obtain ⟨f, hf⟩ : ∃ f, m = f + 1 := ⟨m - 1, by omega⟩
  rw [hf]
  simp only [ppChain]
  congr 1
  have hnk : next.getD k 0 ≤ k := hdec k (by omega)
  exact ppChain_fuel_ge (by omega) (by omega) (fun j hj => hdec j (by omega))

theorem ppPass1Run_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : PPPass1State) (l : List ℕ) {t : ℕ} (ht : t < l.length) :
    ppPass1Run es sub st (l.take (t + 1)) =
      ppPass1Step es sub (ppPass1Run es sub st (l.take t)) l[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, ppPass1Run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ppPass2Run_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : PPPass2State) (l : List ℕ) {t : ℕ} (ht : t < l.length) :
    ppPass2Run es sub st (l.take (t + 1)) =
      ppPass2Step es sub (ppPass2Run es sub st (l.take t)) l[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, ppPass2Run, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem ppChain_drop_step {next : List ℕ} {m t k : ℕ} {bucket : List ℕ}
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

private theorem ppPass1Step_prog_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {st : PPPass1State} {k bLen t cap1 cap2 : ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hk : k < sub.length) (ht : t < bLen)
    (hsl : st.seen.length = n)
    (hsval : ∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length)
    (hp12 : st.p1.length = st.p2.length)
    (hc1 : 2 * st.p1.length + (seenEdges sub st.seen).length + (bLen - t) ≤ 2 * cap1 + 1)
    (hc2 : 2 * st.p2.length + (seenEdges sub st.seen).length + (bLen - t) ≤ 2 * cap2 + 1) :
    let st' := ppPass1Step es sub st k
    st'.seen.length = n ∧
    (∀ v < n, st'.seen.getD v 0 ≠ 0 → st'.seen.getD v 0 - 1 < sub.length) ∧
    st'.p1.length = st'.p2.length ∧
    2 * st'.p1.length + (seenEdges sub st'.seen).length + (bLen - (t + 1)) ≤ 2 * cap1 + 1 ∧
    2 * st'.p2.length + (seenEdges sub st'.seen).length + (bLen - (t + 1)) ≤ 2 * cap2 + 1 := by
  simp only [ppPass1Step]
  have hhi_lt : subHi es sub k < st.seen.length := by rw [hsl]; exact subHi_lt hsub hk
  split_ifs with hs0
  · have hse := (seenEdges_set_of_zero (sub := sub) hhi_lt hs0 (by omega : k + 1 ≠ 0)).length_eq
    simp only [List.length_cons] at hse
    refine ⟨by simp [hsl], ?_, hp12, by dsimp; omega, by dsimp; omega⟩
    intro v hv hne
    by_cases heq : subHi es sub k = v
    · subst heq; rw [getD_set_self' hhi_lt]; omega
    · rw [getD_set_ne' heq] at hne ⊢; exact hsval v hv hne
  · have hse := (seenEdges_set_zero_of_ne (sub := sub) hhi_lt hs0).length_eq
    simp only [List.length_cons] at hse
    refine ⟨by simp [hsl], ?_, by simp [hp12], by simp; omega, by simp; omega⟩
    intro v hv hne
    by_cases heq : subHi es sub k = v
    · subst heq; exact absurd (getD_set_self' hhi_lt) hne
    · rw [getD_set_ne' heq] at hne ⊢; exact hsval v hv hne

private theorem ppPass1_seenEdges_pos {sub seen : List ℕ} {hi : ℕ}
    (hhi : hi < seen.length) (hne : seen.getD hi 0 ≠ 0) :
    1 ≤ (seenEdges sub seen).length := by
  have := (seenEdges_set_zero_of_ne (sub := sub) hhi hne).length_eq
  simp only [List.length_cons] at this; omega

private def ppPass1Tail : Stmt :=
  match ppPass1 with
  | .seq _ (.seq (.loop _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ (.seq _ t))))))) _) => t
  | _ => .nop

private theorem ppPass1_tail_se {w : ℕ} {p : Program} {n : ℕ} (isPriv : ℕ → Bool)
    {es : List (Fin n × Fin n)} {sub next : List ℕ} {st0 : PPPass1State}
    {eP sP nextP pStart seenP o1P o2P infoP k u hi ts tc t cap1 cap2 : ℕ}
    {c : ℤ}
    (hk : k < sub.length)
    (ht_lt : t < (ppChain next sub.length pStart).length)
    (hnl : next.length = sub.length)
    (hbk : (ppChain next sub.length pStart)[t]'ht_lt = k)
    (hhi_lt : hi < n)
    (hmax : subHi es sub k = hi)
    (hseen_len : (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).seen.length = n)
    (hsval : ∀ v < n, (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).seen.getD v 0 ≠ 0 →
      (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).seen.getD v 0 - 1 < sub.length)
    (hp12 : (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).p1.length =
      (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).p2.length)
    (hc1 : 2 * (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).p1.length +
      (seenEdges sub (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).seen).length +
      ((ppChain next sub.length pStart).length - t) ≤ 2 * cap1 + 1)
    (hc2 : 2 * (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).p2.length +
      (seenEdges sub (ppPass1Run es sub st0 ((ppChain next sub.length pStart).take t)).seen).length +
      ((ppChain next sub.length pStart).length - t) ≤ 2 * cap2 + 1)
    (hmw : sub.length + 1 < 2 ^ w) (_hc1w : cap1 < 2 ^ w) (hc2w : cap2 < 2 ^ w) (hw : 1 < 2 ^ w) :
    let bucket := ppChain next sub.length pStart
    let st := ppPass1Run es sub st0 (bucket.take t)
    let st' := ppPass1Run es sub st0 (bucket.take (t + 1))
    OSE (Oracle.priv isPriv) w p []
      [eP, sP, nextP, pStart, seenP, o1P, o2P, infoP, next[k]'(by omega), k, sub[k]'hk, u, hi, ts, tc]
      () c
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list sP sub,
       Assn.list nextP next,
       Assn.list seenP st.seen,
       Assn.list o1P (padZeros st.p1 cap1),
       Assn.list o2P (padZeros st.p2 cap2),
       infoP ↦ st.p1.length]
      ppPass1Tail
      (fun o ρ _ => ⨆ (s' : ℕ) (c' : ℕ),
        ⌜o = .normal ∧ ρ = argRegs [eP, sP, nextP, pStart, seenP, o1P, o2P, infoP,
          next[k]'(by omega), k, sub[k]'hk, u, hi, s', c']⌝ *
        $ (c - 45) *
        Assn.list eP (edgeCells (toNatEdges es)) *
        Assn.list sP sub *
        Assn.list nextP next *
        Assn.list seenP st'.seen *
        Assn.list o1P (padZeros st'.p1 cap1) *
        Assn.list o2P (padZeros st'.p2 cap2) *
        (infoP ↦ st'.p1.length)) := by
  dsimp only [ppPass1Tail, ppPass1]
  set bucket := ppChain next sub.length pStart
  set st := ppPass1Run es sub st0 (bucket.take t)
  set st' := ppPass1Run es sub st0 (bucket.take (t + 1))
  have hstep_eq : st' = ppPass1Step es sub st k := by
    rw [show st' = ppPass1Run es sub st0 (bucket.take (t + 1)) from rfl,
      ppPass1Run_take_succ es sub st0 bucket ht_lt, hbk]
  have hpad1 : (padZeros st.p1 cap1).length = cap1 := length_padZeros (by wr_omega)
  have hpad2 : (padZeros st.p2 cap2).length = cap2 := length_padZeros (by wr_omega)
  sep_step; sep_step
  · -- `x = 0`
    have hsg : st.seen.getD hi 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hx.symm.trans hcond
    have hstep : st' = { seen := st.seen.set hi (k + 1), p1 := st.p1, p2 := st.p2 } := by
      simp only [hstep_eq, ppPass1Step, hmax, hsg, ↓reduceIte]
    sep_step
    · rw [hstep]
    · rw [hstep]
    · rw [hstep]
    · have hlen : st.p1.length = st'.p1.length := by rw [hstep]
      rw [hlen, mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by omega))
  · -- `x ≠ 0`
    have hget : st.seen.getD hi 0 = x := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hx.symm
    have hne : st.seen.getD hi 0 ≠ 0 := by rw [hget]; exact hcond
    have hs_lt : x - 1 < sub.length := by rw [← hget]; exact hsval hi hhi_lt hne
    have hse_pos : 1 ≤ (seenEdges sub st.seen).length :=
      ppPass1_seenEdges_pos (by wr_omega) hne
    have hlt1 : st.p1.length < cap1 := by wr_omega
    have hlt2 : st.p2.length < cap2 := by wr_omega
    have hstep : st' =
        { seen := st.seen.set hi 0, p1 := st.p1 ++ [sub[x - 1]], p2 := st.p2 ++ [sub[k]] } := by
      simp only [hstep_eq, ppPass1Step, hmax, hget, hcond, ↓reduceIte,
        List.getD_eq_getElem _ _ hs_lt, List.getD_eq_getElem _ _ hk]
    sep_step; sep_step; sep_step; sep_step; sep_step
    · rw [hstep]
    · rw [hstep, hx_1, padZeros_set_append hlt1]
    · rw [hstep, hx_1, hp12, padZeros_set_append hlt2]
    · have hlen : x_1 + 1 = st'.p1.length := by rw [hstep, hx_1]; simp
      rw [hlen, mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by omega))

theorem ppPass1_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppPass1) :
    MeetsPriv w p f ((ppPass1Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) := by
  intro isPriv
  sep_enter ⟨n, es, sub, next, pStart, st0, cap1, cap2⟩ with
    hsub hnl hp0 hdec hsl0 hsval0 hp120 hcap1 hcap2 hmw hc1w hc2w hw
  set bucket := ppChain next sub.length pStart
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let t := q.1
      let pCur := q.2.1
      let st := ppPass1Run es sub st0 (bucket.take t)
      ⟨[eP, sP, nextP, pStart, seenP, o1P, o2P, infoP, pCur, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
        q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2], (),
        t ≤ bucket.length ∧
        pCur ≤ sub.length ∧
        ppChain next sub.length pCur = bucket.drop t ∧
        st.seen.length = n ∧
        (∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length) ∧
        st.p1.length = st.p2.length ∧
        2 * st.p1.length + (seenEdges sub st.seen).length + (bucket.length - t) ≤ 2 * cap1 + 1 ∧
        2 * st.p2.length + (seenEdges sub st.seen).length + (bucket.length - t) ≤ 2 * cap2 + 1,
        120 * (bucket.length - t) + 10,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list nextP next,
         Assn.list seenP st.seen,
         Assn.list o1P (padZeros st.p1 cap1),
         Assn.list o2P (padZeros st.p2 cap2),
         infoP ↦ st.p1.length]⟩)
    (fun q => bucket.length - q.1)
    from (0, pStart, 0, 0, 0, 0, 0, 0) with ⟨t, pCur, tk, te, tu, tv, ts, tc⟩
  · -- Loop body: `pCur ≠ 0`
    obtain ⟨k, rfl⟩ : ∃ k, pCur = k + 1 := ⟨pCur - 1, by wr_omega⟩
    have hk : k < sub.length := by wr_omega
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    obtain ⟨ht_lt, hbk, hdrop_next⟩ := ppChain_drop_step hk hdec hinv_2
    have hnk_le : next.getD k 0 ≤ k := hdec k hk
    have hnk_eq : next[k]'(by wr_omega) = next.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    set st := ppPass1Run es sub st0 (bucket.take t)
    set st' := ppPass1Run es sub st0 (bucket.take (t + 1))
    have hstep_eq : st' = ppPass1Step es sub st k := by
      rw [show st' = ppPass1Run es sub st0 (bucket.take (t + 1)) from rfl,
        ppPass1Run_take_succ es sub st0 bucket ht_lt, hbk]
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) = (es[sub[k]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) = (es[sub[k]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[k]]).1.val < n := (es[sub[k]]).1.isLt
    have hv_lt : (es[sub[k]]).2.val < n := (es[sub[k]]).2.isLt
    have hhi_eq : subHi es sub k = max (es[sub[k]]).1.val (es[sub[k]]).2.val := subHi_eq hk he_lt
    have hstep_inv := ppPass1Step_prog_inv hsub hk ht_lt hinv_3 hinv_4 hinv_5 hinv_6 hinv_7
    rw [← hstep_eq] at hstep_inv
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    · -- Branch 1: `v < u`, so `hi = u`
      sep_step
      have hu_val : u = (es[sub[k]]).1.val := by wr_omega
      have hmax : subHi es sub k = u := by rw [hhi_eq, Nat.max_eq_left (by wr_omega), hu_val]
      refine OTri.conseq (ppPass1_tail_se isPriv hk ht_lt hnl hbk (by wr_omega) hmax
        hinv_3 hinv_4 hinv_5 hinv_6 hinv_7 hmw hc1w hc2w hw)
        (fun _ _ => Assn.le_mul_gc _) fun o ρ ds' => iSup_le fun s' => iSup_le fun c' => ?_
      cases o with
      | returned _ => sep_entail
      | normal =>
        dsimp only [OSE.loopPost]
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of (t + 1, next[k]'(by wr_omega), k, sub[k], u, u, s', c') le_rfl) le_rfl)
        sep_entail
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2.1
        · exact hstep_inv.2.2.2.1
        · exact hstep_inv.2.2.2.2
    · -- Branch 2: `u ≤ v`, so `hi = v`
      sep_step
      have hv_val : v = (es[sub[k]]).2.val := by wr_omega
      have hmax : subHi es sub k = v := by rw [hhi_eq, Nat.max_eq_right (by wr_omega), hv_val]
      refine OTri.conseq (ppPass1_tail_se isPriv hk ht_lt hnl hbk (by wr_omega) hmax
        hinv_3 hinv_4 hinv_5 hinv_6 hinv_7 hmw hc1w hc2w hw)
        (fun _ _ => Assn.le_mul_gc _) fun o ρ ds' => iSup_le fun s' => iSup_le fun c' => ?_
      cases o with
      | returned _ => sep_entail
      | normal =>
        dsimp only [OSE.loopPost]
        refine le_trans ?_ (Assn.mul_le_mul_of_le
          (Assn.le_iSup_of (t + 1, next[k]'(by wr_omega), k, sub[k], u, v, s', c') le_rfl) le_rfl)
        sep_entail
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2.1
        · exact hstep_inv.2.2.2.1
        · exact hstep_inv.2.2.2.2
  · -- Loop exit: `pCur = 0`
    have hch0 : ppChain next sub.length 0 = [] := by cases sub.length <;> rfl
    rw [hch0] at hinv_2
    have ht_eq : t = bucket.length := by
      have := List.drop_eq_nil_iff.1 hinv_2.symm
      wr_omega
    subst ht_eq
    rw [List.take_length]
    sep_run
  · -- Initial state
    simp only [List.take_zero, ppPass1Run, List.foldl_nil]
    sep_entail
  · exact hsl0
  · exact hp120
  · simpa [ppPass1Run] using hcap1
  · simpa [ppPass1Run] using hcap2

theorem ppPass1_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppPass1) :
    Meets w p f ((ppPass1Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) :=
  (ppPass1_meetsPriv hp).meets

/-! ### Helper: `ppPass2` -/

/-- Pass 2 over one linked-list bucket starting at 1-based pointer `pStart`.
Emits each remaining nonzero `seen[hi(k)] - 1` into `rem` (updating `mem[info + 1]`) and clears
`seen[hi(k)]` to `0`. -/
wram_def ppPass2 (edges, sub, next, pStart, seen, rem, info) {
  p := pStart
  while p {
    k := p - 1
    p := mem[next + k]
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    if v < u {
      v := u
    } else {
      skip
    }
    s := mem[seen + v]
    if s == 0 {
      skip
    } else {
      mem[seen + v] := 0
      c := mem[info + 1]
      mem[rem + c] := mem[sub + (s - 1)]
      mem[info + 1] := c + 1
    }
  }
  return 0
}

/-- Specification of `ppPass2`: matches `ppPass2Run es sub st (ppChain next sub.length pStart)` in
`O(|bucket| + 1)` time. -/
def ppPass2Spec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × PPPass2State × ℕ) where
  pre := fun ⟨n, es, sub, next, pStart, st, capRem⟩ args =>
    let bucket := ppChain next sub.length pStart
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (seenP : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, seenP, remP, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        next.length = sub.length ∧
        pStart ≤ sub.length ∧
        (∀ j < sub.length, next.getD j 0 ≤ j) ∧
        st.seen.length = n ∧
        (∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length) ∧
        st.rem.length + bucket.length ≤ capRem ∧
        sub.length + 1 < 2 ^ w ∧ capRem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list seenP st.seen *
      Assn.list remP (padZeros st.rem capRem) *
      ((infoP + 1) ↦ st.rem.length)
  post := fun ⟨_, es, sub, next, pStart, st, capRem⟩ args r =>
    let bucket := ppChain next sub.length pStart
    let st' := ppPass2Run es sub st bucket
    ⨆ (eP : ℕ) (sP : ℕ) (nextP : ℕ) (seenP : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, nextP, pStart, seenP, remP, infoP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list nextP next *
      Assn.list seenP st'.seen *
      Assn.list remP (padZeros st'.rem capRem) *
      ((infoP + 1) ↦ st'.rem.length)

private theorem ppPass2Step_prog_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    {st : PPPass2State} {k bLen t capRem : ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hk : k < sub.length) (ht : t < bLen)
    (hsl : st.seen.length = n)
    (hsval : ∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length)
    (hcR : st.rem.length + (bLen - t) ≤ capRem) :
    let st' := ppPass2Step es sub st k
    st'.seen.length = n ∧
    (∀ v < n, st'.seen.getD v 0 ≠ 0 → st'.seen.getD v 0 - 1 < sub.length) ∧
    st'.rem.length + (bLen - (t + 1)) ≤ capRem := by
  simp only [ppPass2Step]
  split_ifs with hs0
  · exact ⟨hsl, hsval, by omega⟩
  · refine ⟨by simp [hsl], ?_, by simp; omega⟩
    intro v hv hne
    by_cases heq : subHi es sub k = v
    · subst heq; exact absurd (getD_set_self' (by rw [hsl]; exact subHi_lt hsub hk)) hne
    · rw [getD_set_ne' heq] at hne ⊢; exact hsval v hv hne

theorem ppPass2_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppPass2) :
    MeetsPriv w p f ((ppPass2Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) := by
  intro isPriv
  sep_enter ⟨n, es, sub, next, pStart, st0, capRem⟩ with
    hsub hnl hp0 hdec hsl0 hsval0 hcapR hmw hcRw hw
  set bucket := ppChain next sub.length pStart
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  sep_step
  sep_while (fun (q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let t := q.1
      let pCur := q.2.1
      let st := ppPass2Run es sub st0 (bucket.take t)
      ⟨[eP, sP, nextP, pStart, seenP, remP, infoP, pCur, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1,
        q.2.2.2.2.2.1, q.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2], (),
        t ≤ bucket.length ∧
        pCur ≤ sub.length ∧
        ppChain next sub.length pCur = bucket.drop t ∧
        st.seen.length = n ∧
        (∀ v < n, st.seen.getD v 0 ≠ 0 → st.seen.getD v 0 - 1 < sub.length) ∧
        st.rem.length + (bucket.length - t) ≤ capRem,
        120 * (bucket.length - t) + 10,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list nextP next,
         Assn.list seenP st.seen,
         Assn.list remP (padZeros st.rem capRem),
         (infoP + 1) ↦ st.rem.length]⟩)
    (fun q => bucket.length - q.1)
    from (0, pStart, 0, 0, 0, 0, 0, 0) with ⟨t, pCur, tk, te, tu, tv, ts, tc⟩
  · -- Loop body: `pCur ≠ 0`
    obtain ⟨k, rfl⟩ : ∃ k, pCur = k + 1 := ⟨pCur - 1, by wr_omega⟩
    have hk : k < sub.length := by wr_omega
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    obtain ⟨ht_lt, hbk, hdrop_next⟩ := ppChain_drop_step hk hdec hinv_2
    have hnk_le : next.getD k 0 ≤ k := hdec k hk
    have hnk_eq : next[k]'(by wr_omega) = next.getD k 0 := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    set st := ppPass2Run es sub st0 (bucket.take t)
    set st' := ppPass2Run es sub st0 (bucket.take (t + 1))
    have hstep_eq : st' = ppPass2Step es sub st k := by
      rw [show st' = ppPass2Run es sub st0 (bucket.take (t + 1)) from rfl,
        ppPass2Run_take_succ es sub st0 bucket ht_lt, hbk]
    have hpadR : (padZeros st.rem capRem).length = capRem := length_padZeros (by wr_omega)
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) = (es[sub[k]]).1.val := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).1]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) = (es[sub[k]]).2.val := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt), (toNatEdges_getD he_lt).2]
    have hu_lt : (es[sub[k]]).1.val < n := (es[sub[k]]).1.isLt
    have hv_lt : (es[sub[k]]).2.val < n := (es[sub[k]]).2.isLt
    have hhi_eq : subHi es sub k = max (es[sub[k]]).1.val (es[sub[k]]).2.val := subHi_eq hk he_lt
    have hltR : st.rem.length < capRem := by wr_omega
    have hstep_inv := ppPass2Step_prog_inv hsub hk ht_lt hinv_3 hinv_4 hinv_5
    rw [← hstep_eq] at hstep_inv
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    · -- Branch 1: `v < u`, so `hi = u`
      sep_step; sep_step; sep_step
      · -- `s = 0`
        have hu_val : u = (es[sub[k]]).1.val := by wr_omega
        have hmax : subHi es sub k = u := by rw [hhi_eq, Nat.max_eq_left (by wr_omega), hu_val]
        have hsg : st.seen.getD u 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hs.symm.trans hcond_2
        have hstep : st = st' := by
          simp only [hstep_eq, ppPass2Step, hmax, hsg, ↓reduceIte]
        rw [hstep]
        sep_step
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2
      · -- `s ≠ 0`
        have hu_val : u = (es[sub[k]]).1.val := by wr_omega
        have hget : st.seen.getD u 0 = s := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hs.symm
        have hne : st.seen.getD u 0 ≠ 0 := by rw [hget]; exact hcond_2
        have hs_lt : s - 1 < sub.length := by rw [← hget]; exact hinv_4 u (by wr_omega) hne
        have hmax : subHi es sub k = u := by rw [hhi_eq, Nat.max_eq_left (by wr_omega), hu_val]
        have hstep : st' = { seen := st.seen.set u 0, rem := st.rem ++ [sub[s - 1]] } := by
          simp only [hstep_eq, ppPass2Step, hmax, hget, hcond_2, ↓reduceIte,
            List.getD_eq_getElem _ _ hs_lt]
        sep_step; sep_step; sep_step
        have hseen_r : st.seen.set u 0 = st'.seen := by rw [hstep]
        have hrem_r : (padZeros st.rem capRem).set c sub[s - 1] = padZeros st'.rem capRem := by
          rw [hstep, hc, padZeros_set_append hltR]
        sep_apply (congrArg (Assn.list seenP) hseen_r)
        sep_apply (congrArg (Assn.list remP) hrem_r)
        sep_step
        · have hc_eq : c + 1 = (ppPass2Run es sub st0 (bucket.take (t + 1))).rem.length := by
            change c + 1 = st'.rem.length; rw [hstep, hc]; simp
          rw [hc_eq, mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by wr_omega))
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2
    · -- Branch 2: `u ≤ v`, so `hi = v`
      sep_step; sep_step; sep_step
      · -- `s = 0`
        have hv_val : v = (es[sub[k]]).2.val := by wr_omega
        have hmax : subHi es sub k = v := by rw [hhi_eq, Nat.max_eq_right (by wr_omega), hv_val]
        have hsg : st.seen.getD v 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hs.symm.trans hcond_2
        have hstep : st = st' := by
          simp only [hstep_eq, ppPass2Step, hmax, hsg, ↓reduceIte]
        rw [hstep]
        sep_step
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2
      · -- `s ≠ 0`
        have hv_val : v = (es[sub[k]]).2.val := by wr_omega
        have hget : st.seen.getD v 0 = s := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hs.symm
        have hne : st.seen.getD v 0 ≠ 0 := by rw [hget]; exact hcond_2
        have hs_lt : s - 1 < sub.length := by rw [← hget]; exact hinv_4 v (by wr_omega) hne
        have hmax : subHi es sub k = v := by rw [hhi_eq, Nat.max_eq_right (by wr_omega), hv_val]
        have hstep : st' = { seen := st.seen.set v 0, rem := st.rem ++ [sub[s - 1]] } := by
          simp only [hstep_eq, ppPass2Step, hmax, hget, hcond_2, ↓reduceIte,
            List.getD_eq_getElem _ _ hs_lt]
        sep_step; sep_step; sep_step
        have hseen_r : st.seen.set v 0 = st'.seen := by rw [hstep]
        have hrem_r : (padZeros st.rem capRem).set c sub[s - 1] = padZeros st'.rem capRem := by
          rw [hstep, hc, padZeros_set_append hltR]
        sep_apply (congrArg (Assn.list seenP) hseen_r)
        sep_apply (congrArg (Assn.list remP) hrem_r)
        sep_step
        · have hc_eq : c + 1 = (ppPass2Run es sub st0 (bucket.take (t + 1))).rem.length := by
            change c + 1 = st'.rem.length; rw [hstep, hc]; simp
          rw [hc_eq, mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by wr_omega))
        · rw [hnk_eq]; exact hdrop_next
        · exact hstep_inv.1
        · exact hstep_inv.2.1
        · exact hstep_inv.2.2
  · -- Loop exit: `pCur = 0`
    have hch0 : ppChain next sub.length 0 = [] := by cases sub.length <;> rfl
    rw [hch0] at hinv_2
    have ht_eq : t = bucket.length := by
      have := List.drop_eq_nil_iff.1 hinv_2.symm
      wr_omega
    subst ht_eq
    rw [List.take_length]
    sep_run
  · -- Initial state
    simp only [List.take_zero, ppPass2Run, List.foldl_nil]
    sep_entail
  · exact hsl0
  · simpa [ppPass2Run] using hcapR

theorem ppPass2_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ppPass2) :
    Meets w p f ((ppPass2Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20) :=
  (ppPass2_meetsPriv hp).meets

end Vizing
