module

public import Vizing.Graph.ParallelPairPasses
public import WordRAM.Std.Array

/-!
# Complete WordRAM implementation of Stage A (`ppScanAll`, `parallelPair`)

This file implements and verifies:
- `ppScanAll`: iterates over active vertices `0 .. actLen - 1`, calling `ppPass1` and `ppPass2` on
  each bucket and clearing `head[u]` and `active[i]` back to `0`, in `O(m' + 1)` total time.
- `parallelPair`: runs `ppBucket`, `ppScanAll`, clears `next` via `fill` and zeroes the 2-word
  `info` block, returning `k = (parallelPairModel es sub).p1.length` in `O(m' + 1)` time with
  all scratch arrays (`head`, `seen`, `next`, `active`, `info`) restored to all zeros.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Helper lemmas for bucket-sum accounting and array clearing -/

theorem ppBucket_active_sum_len {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    ((ppBucketRun es sub sub.length).active.flatMap (loBucket es sub sub.length)).length =
      sub.length := by
  have hperm := loBucket_flatMap_perm hsub
  rw [hperm.length_eq, List.length_range]

theorem ppScan_prefix_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (i : ℕ)
    (hi : i ≤ (ppBucketRun es sub sub.length).active.length) :
    let active := (ppBucketRun es sub sub.length).active
    let res := (active.take i).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩
    res.p1.length = res.p2.length ∧
    2 * res.p1.length + res.rem.length =
      ((active.take i).flatMap (loBucket es sub sub.length)).length := by
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  set active := (ppBucketRun es sub sub.length).active
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < active.length := by omega
    obtain ⟨heq, hsum⟩ := ih (by omega)
    set res := (active.take i).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩
    set u := active[i]
    set bucket := loBucket es sub sub.length u
    have hu_mem : u ∈ active := List.getElem_mem hi'
    have hu_lt : u < n := hbinv.active_lt u hu_mem
    have htake : active.take (i + 1) = active.take i ++ [u] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hfold : (active.take (i + 1)).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩ =
        ppScanVertexModel es sub res u := by
      rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hbucket : ∀ k ∈ bucket, k < sub.length ∧ subLo es sub k = u := by
      intro k hk
      simp only [bucket, loBucket, List.mem_reverse, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hk
      exact hk
    have hp1_len : ∀ (b : List ℕ) (st : PPPass1State),
        st.seen.length = n → st.p1.length = st.p2.length →
        (∀ k ∈ b, k < sub.length) →
        let st' := ppPass1Run es sub st b
        st'.seen.length = n ∧
        st'.p1.length = st'.p2.length ∧
        2 * st'.p1.length + (seenEdges sub st'.seen).length =
          2 * st.p1.length + (seenEdges sub st.seen).length + b.length := by
      intro b
      induction b with
      | nil =>
        intro st hlen hp12 _
        exact ⟨hlen, hp12, by simp [ppPass1Run]⟩
      | cons k rest ihr =>
        intro st hlen hp12 hb
        have hk : k < sub.length := hb k (List.mem_cons_self ..)
        have hhi_lt : subHi es sub k < st.seen.length := by rw [hlen]; exact subHi_lt hsub hk
        have hstep_l : (ppPass1Step es sub st k).seen.length = n ∧
            (ppPass1Step es sub st k).p1.length = (ppPass1Step es sub st k).p2.length ∧
            2 * (ppPass1Step es sub st k).p1.length +
              (seenEdges sub (ppPass1Step es sub st k).seen).length =
              2 * st.p1.length + (seenEdges sub st.seen).length + 1 := by
          simp only [ppPass1Step]
          split_ifs with hs0
          · have hse := (seenEdges_set_of_zero (sub := sub) hhi_lt hs0 (by omega : k + 1 ≠ 0)).length_eq
            simp only [List.length_cons] at hse
            exact ⟨by simp [hlen], hp12, by dsimp; omega⟩
          · have hse := (seenEdges_set_zero_of_ne (sub := sub) hhi_lt hs0).length_eq
            simp only [List.length_cons] at hse
            exact ⟨by simp [hlen], by simp [hp12], by simp; omega⟩
        obtain ⟨h1, h2, h3⟩ := ihr (ppPass1Step es sub st k) hstep_l.1 hstep_l.2.1
          (fun j hj => hb j (List.mem_cons_of_mem _ hj))
        refine ⟨h1, h2, ?_⟩
        simp only [ppPass1Run, List.foldl_cons, List.length_cons] at h3 ⊢; omega
    have hp1_full := ppPass1Run_inv (p1₀ := []) (p2₀ := []) hsub (by simp [ParallelMatched]) hbucket
    have hseen_indep : ∀ (b : List ℕ) (seen p1a p2a p1b p2b : List ℕ),
        (ppPass1Run es sub ⟨seen, p1a, p2a⟩ b).seen =
          (ppPass1Run es sub ⟨seen, p1b, p2b⟩ b).seen := by
      intro b
      induction b with
      | nil => intros; rfl
      | cons k rest ihr =>
        intro seen p1a p2a p1b p2b
        simp only [ppPass1Run, List.foldl_cons, ppPass1Step]
        split_ifs <;> exact ihr ..
    obtain ⟨hsl1, hp12_1, hsum1⟩ := hp1_len bucket ⟨List.replicate n 0, res.p1, res.p2⟩
      (by simp) heq (fun k hk => (hbucket k hk).1)
    set st1 := ppPass1Run es sub ⟨List.replicate n 0, res.p1, res.p2⟩ bucket
    have hseen_eq : st1.seen = (ppPass1Run es sub ⟨List.replicate n 0, [], []⟩ bucket).seen :=
      hseen_indep bucket (List.replicate n 0) res.p1 res.p2 [] []
    have hp2 := ppPass2Run_inv (u := ⟨u, hu_lt⟩) (seen₀ := st1.seen) (rem₀ := res.rem) hsub
      (by rw [hseen_eq]; exact hp1_full.seen_len)
      (by rw [hseen_eq]; exact hp1_full.seen_valid)
      (fun k hk => (hbucket k hk).1)
    dsimp only
    rw [hfold]
    simp only [ppScanVertexModel, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.length_append, htake]
    have hperm2 := hp2.2.1.length_eq
    simp only [List.length_append] at hperm2
    simp only [seenEdges_replicate_zero, List.length_nil, Nat.add_zero] at hsum1
    refine ⟨hp12_1, ?_⟩
    change 2 * st1.p1.length + (ppPass2Run es sub ⟨st1.seen, res.rem⟩ bucket).rem.length =
      ((active.take i).flatMap (loBucket es sub sub.length)).length + bucket.length
    omega

theorem padZeros_drop_length_eq_replicate {xs : List ℕ} {cap : ℕ} :
    (padZeros xs cap).drop xs.length = List.replicate (cap - xs.length) 0 := by
  simp [padZeros]

theorem replicate_append_drop_set {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  have hdrop : xs.drop i = xs[i] :: xs.drop (i + 1) := List.drop_eq_getElem_cons hi
  rw [hdrop]
  apply List.ext_getElem
  · simp; omega
  · intro j hj1 hj2
    by_cases hji : j = i
    · subst hji
      rw [List.getElem_set_self, List.getElem_append_left (by simp), List.getElem_replicate]
    · rw [List.getElem_set_ne (Ne.symm hji)]
      rcases Nat.lt_or_gt_of_ne hji with hlt | hgt
      · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate,
            List.getElem_append_left (by simp; omega), List.getElem_replicate]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        have : j - i = (j - (i + 1)) + 1 := by omega
        simp [this]; congr 1; omega

/-! ### `ppScanAll` -/

/-- Scan every active vertex's bucket twice (Pass 1 pairs parallel edges, Pass 2 emits unpaired
edges into `rem` and clears `seen`), and clear `head` and `active` back to all zeros. -/
wram_def ppScanAll (pass1P pass2P : ℕ)
    (edges, sub, head, next, active, actLen, seen, out1, out2, rem, info) {
  for i in 0 .. actLen {
    u := mem[active + i]
    p := mem[head + u]
    r1 := pass1P(edges, sub, next, p, seen, out1, out2, info)
    r2 := pass2P(edges, sub, next, p, seen, rem, info)
    mem[head + u] := 0
    mem[active + i] := 0
  }
  return 0
}

/-- Specification of `ppScanAll`: matches `parallelPairModel es sub` starting from the output of
`ppBucket`, restoring `head`, `active`, and `seen` to all zeros in `O(sub.length + 1)` time. -/
def ppScanAllSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, cap1, cap2, capRem⟩ args =>
    let bst := ppBucketRun es sub sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ)
      (seenP : ℕ) (o1P : ℕ) (o2P : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, headP, nextP, actP, bst.active.length, seenP, o1P, o2P, remP, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        sub.length / 2 ≤ cap1 ∧ sub.length / 2 ≤ cap2 ∧ sub.length ≤ capRem ∧
        sub.length + 1 < 2 ^ w ∧ cap1 < 2 ^ w ∧ cap2 < 2 ^ w ∧ capRem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP bst.head *
      Assn.list nextP bst.next *
      Assn.list actP (padZeros bst.active sub.length) *
      Assn.list seenP (List.replicate n 0) *
      Assn.list o1P (List.replicate cap1 0) *
      Assn.list o2P (List.replicate cap2 0) *
      Assn.list remP (List.replicate capRem 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0)
  post := fun ⟨n, es, sub, cap1, cap2, capRem⟩ args r =>
    let bst := ppBucketRun es sub sub.length
    let res := parallelPairModel es sub
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ)
      (seenP : ℕ) (o1P : ℕ) (o2P : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, headP, nextP, actP, bst.active.length, seenP, o1P, o2P, remP, infoP] ∧
        r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list nextP bst.next *
      Assn.list actP (List.replicate sub.length 0) *
      Assn.list seenP (List.replicate n 0) *
      Assn.list o1P (padZeros res.p1 cap1) *
      Assn.list o2P (padZeros res.p2 cap2) *
      Assn.list remP (padZeros res.rem capRem) *
      (infoP ↦ res.p1.length) * ((infoP + 1) ↦ res.rem.length)

private theorem ppScanAll_omeets {w : ℕ} {p : Program} {f p1P p2P : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (ppScanAll p1P p2P))
    (hp1 : OMeets (Oracle.priv isPriv) w p p1P
      (((ppPass1Spec w).withCost fun x _ =>
        130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20).toOSpec Unit))
    (hp2 : OMeets (Oracle.priv isPriv) w p p2P
      (((ppPass2Spec w).withCost fun x _ =>
        130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, cap1, cap2, capRem⟩ with hsub hc1 hc2 hcR hmw hc1w hc2w hcRw hw
  set bst := ppBucketRun es sub sub.length
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  have hal_le : bst.active.length ≤ sub.length := hbinv.active_len_le
  have hsum0 : (bst.active.flatMap (loBucket es sub sub.length)).length = sub.length :=
    ppBucket_active_sum_len hsub
  sep_apply (congrArg (Assn.list o1P) (padZeros_nil cap1)).symm
  sep_apply (congrArg (Assn.list o2P) (padZeros_nil cap2)).symm
  sep_apply (congrArg (Assn.list remP) (padZeros_nil capRem)).symm
  sep_for (fun i (t : ℕ × ℕ × ℕ × ℕ) =>
      let res := (bst.active.take i).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩
      let remLen := ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length
      ⟨[eP, sP, headP, nextP, actP, bst.active.length, seenP, o1P, o2P, remP, infoP,
        i, t.1, t.2.1, t.2.2.1, t.2.2.2], (),
        i ≤ bst.active.length,
        260 * remLen + 140 * (bst.active.length - i) + 10,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list headP (clearAt bst.head bst.active i),
         Assn.list nextP bst.next,
         Assn.list actP (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i),
         Assn.list seenP (List.replicate n 0),
         Assn.list o1P (padZeros res.p1 cap1),
         Assn.list o2P (padZeros res.p2 cap2),
         Assn.list remP (padZeros res.rem capRem),
         infoP ↦ res.p1.length,
         (infoP + 1) ↦ res.rem.length]⟩) with ⟨tu, tp, tr1, tr2⟩
  · -- Loop body: `i < bst.active.length`
    have hi : i < bst.active.length := hhi
    set res := (bst.active.take i).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩
    set u := bst.active[i]
    set bucket := loBucket es sub sub.length u
    have hu_mem : u ∈ bst.active := List.getElem_mem hi
    have hu_lt : u < n := hbinv.active_lt u hu_mem
    have hact_len : (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i).length =
        sub.length := by
      simp [length_padZeros hal_le]; omega
    have hu_get : (List.replicate i 0 ++ (padZeros bst.active sub.length).drop i)[i]'(by wr_omega) = u := by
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
    have hp_get : (clearAt bst.head bst.active i)[u]'(by wr_omega) = bst.head.getD u 0 := by
      rw [← List.getD_eq_getElem _ _ (by wr_omega),
        clearAt_getD (by rw [hbinv.head_len]; exact hu_lt),
        ite_eq_right_iff.2 fun h => absurd h hu_not_mem]
    have hch : ppChain bst.next sub.length (bst.head.getD u 0) = bucket := hbinv.chain_eq u hu_lt
    have hp_le : bst.head.getD u 0 ≤ sub.length := hbinv.head_le u hu_lt
    have hdrop_split : bst.active.drop i = u :: bst.active.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hrem_split : ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length =
        bucket.length + ((bst.active.drop (i + 1)).flatMap (loBucket es sub sub.length)).length := by
      rw [hdrop_split, List.flatMap_cons, List.length_append]
    have htake_drop : ((bst.active.take i).flatMap (loBucket es sub sub.length)).length +
        ((bst.active.drop i).flatMap (loBucket es sub sub.length)).length = sub.length := by
      rw [← List.length_append, ← List.flatMap_append, List.take_append_drop, hsum0]
    obtain ⟨hp12, hlen_eq⟩ := ppScan_prefix_inv hsub i (by omega)
    have hbucket_sub : ∀ k ∈ bucket, k < sub.length ∧ subLo es sub k = u := by
      intro k hk
      simp only [bucket, loBucket, List.mem_reverse, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hk
      exact hk
    have hp1_model := ppPass1Run_inv (p1₀ := []) (p2₀ := []) hsub (by simp [ParallelMatched]) hbucket_sub
    have hseen_indep : ∀ (b : List ℕ) (seen p1a p2a p1b p2b : List ℕ),
        (ppPass1Run es sub ⟨seen, p1a, p2a⟩ b).seen =
          (ppPass1Run es sub ⟨seen, p1b, p2b⟩ b).seen := by
      intro b
      induction b with
      | nil => intros; rfl
      | cons k rest ihr =>
        intro seen p1a p2a p1b p2b
        simp only [ppPass1Run, List.foldl_cons, ppPass1Step]
        split_ifs <;> exact ihr ..
    set st1 := ppPass1Run es sub ⟨List.replicate n 0, res.p1, res.p2⟩ bucket
    have hst1_seen : st1.seen = (ppPass1Run es sub ⟨List.replicate n 0, [], []⟩ bucket).seen :=
      hseen_indep bucket (List.replicate n 0) res.p1 res.p2 [] []
    have hp2_inv := ppPass2Run_inv (u := ⟨u, hu_lt⟩) (seen₀ := st1.seen) (rem₀ := res.rem) hsub
      (by rw [hst1_seen]; exact hp1_model.seen_len)
      (by rw [hst1_seen]; exact hp1_model.seen_valid)
      (fun k hk => (hbucket_sub k hk).1)
    have hfold_succ : (bst.active.take (i + 1)).foldl (ppScanVertexModel es sub) ⟨[], [], []⟩ =
        ppScanVertexModel es sub res u := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    sep_step; sep_step
    have hst1_seen_len : st1.seen.length = n := by rw [hst1_seen]; exact hp1_model.seen_len
    have hst1_seen_val : ∀ v < n, st1.seen.getD v 0 ≠ 0 → st1.seen.getD v 0 - 1 < sub.length :=
      fun v hv hne => by rw [hst1_seen] at hne ⊢; exact (hp1_model.seen_valid v hv hne).1
    have hse0 : (seenEdges sub (List.replicate n 0)).length = 0 := by
      simp [seenEdges_replicate_zero]
    have hp_val : p_1 = bst.head.getD u 0 := by rw [hp_1, ← hp_get]; congr 1; rw [hu_1, hu_get]
    have hnl_eq : bst.next.length = sub.length := hbinv.next_len
    have hndec : ∀ j < sub.length, bst.next.getD j 0 ≤ j := hbinv.next_dec
    have hsz0 : ∀ v < n, (List.replicate n 0).getD v 0 ≠ 0 →
        (List.replicate n 0).getD v 0 - 1 < sub.length := fun _ _ hne => by simp at hne
    have hc1_ok : 2 * res.p1.length + (seenEdges sub (List.replicate n 0)).length +
        (ppChain bst.next sub.length (bst.head.getD u 0)).length ≤ 2 * cap1 + 1 := by
      rw [hch, hse0]
      have h1 : 2 * res.p1.length + res.rem.length =
          ((bst.active.take i).flatMap (loBucket es sub sub.length)).length := hlen_eq
      omega
    have hc2_ok : 2 * res.p2.length + (seenEdges sub (List.replicate n 0)).length +
        (ppChain bst.next sub.length (bst.head.getD u 0)).length ≤ 2 * cap2 + 1 := by
      rw [hch, hse0]
      have h1 : 2 * res.p1.length + res.rem.length =
          ((bst.active.take i).flatMap (loBucket es sub sub.length)).length := hlen_eq
      have h2 : res.p1.length = res.p2.length := hp12
      omega
    have hcR_ok : res.rem.length +
        (ppChain bst.next sub.length (bst.head.getD u 0)).length ≤ capRem := by
      rw [hch]
      have h1 : 2 * res.p1.length + res.rem.length =
          ((bst.active.take i).flatMap (loBucket es sub sub.length)).length := hlen_eq
      omega
    sep_step from (⟨n, es, sub, bst.next, bst.head.getD u 0,
      ⟨List.replicate n 0, res.p1, res.p2⟩, cap1, cap2⟩ :
        Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × PPPass1State × ℕ × ℕ)
    · rw [hch]
      sep_step from (⟨n, es, sub, bst.next, bst.head.getD u 0,
        ⟨st1.seen, res.rem⟩, capRem⟩ :
          Σ n : ℕ, List (Fin n × Fin n) × List ℕ × List ℕ × ℕ × PPPass2State × ℕ)
      · rw [hch]
        sep_run
        · rw [hu_1, hu_get]; exact (clearAt_succ hi).symm
        · exact replicate_append_drop_set (by rw [length_padZeros hal_le]; omega)
        · exact hp2_inv.1
        · rw [hfold_succ]; rfl
        · rw [hfold_succ]; rfl
        · rw [hfold_succ]; rfl
        · rw [hfold_succ]; dsimp only [ppScanVertexModel]; sep_entail
  · -- Loop exit: `i = bst.active.length`
    have hhead0 : clearAt bst.head bst.active bst.active.length = List.replicate n 0 := by
      rw [← hbinv.head_len]
      exact clearAt_eq_replicate_zero fun v hv hnot => by
        by_contra hne
        exact hnot ((hbinv.active_mem_iff v (by rw [← hbinv.head_len]; exact hv)).2 hne)
    have hact0 : List.replicate bst.active.length 0 ++
        (padZeros bst.active sub.length).drop bst.active.length = List.replicate sub.length 0 := by
      rw [padZeros_drop_length_eq_replicate, ← List.replicate_add]
      congr 1; omega
    have hppm : bst.active.foldl (ppScanVertexModel es sub) ⟨[], [], []⟩ =
        parallelPairModel es sub := rfl
    rw [hhead0, hact0, List.take_length, hppm]
    sep_run
  · -- Initial state
    simp only [List.take_zero, List.drop_zero, List.foldl_nil, hsum0, Nat.sub_zero, List.length_nil]
    sep_entail

theorem ppScanAll_meetsPriv {w : ℕ} {p : Program} {f p1P p2P : ℕ}
    (hp : p.procs[f]? = some (ppScanAll p1P p2P))
    (hp1 : MeetsPriv w p p1P ((ppPass1Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20))
    (hp2 : MeetsPriv w p p2P ((ppPass2Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20)) :
    MeetsPriv w p f ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30) :=
  fun isPriv => ppScanAll_omeets isPriv hp (hp1 isPriv) (hp2 isPriv)

theorem ppScanAll_meets {w : ℕ} {p : Program} {f p1P p2P : ℕ}
    (hp : p.procs[f]? = some (ppScanAll p1P p2P))
    (hp1 : Meets w p p1P ((ppPass1Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20))
    (hp2 : Meets w p p2P ((ppPass2Spec w).withCost fun x _ =>
      130 * (ppChain x.2.2.2.1 x.2.2.1.length x.2.2.2.2.1).length + 20)) :
    Meets w p f ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30) :=
  meets_iff_omeets_none.mpr
    (ppScanAll_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hp1) (meets_iff_omeets_none.mp hp2))

/-! ### `parallelPair` -/

/-- Complete Stage A parallel-edge pairing procedure.
Buckets `sub` into `(head, next, active)`, runs `ppScanAll` to produce `(p1, p2, rem)` and clear
`head`, `active`, `seen`, zeroes `next` via `fill` and zeroes `info`, and returns `k = p1.length`. -/
wram_def parallelPair (bucketP scanAllP fillP : ℕ)
    (edges, sub, m', head, seen, next, active, out1, out2, rem, info) {
  al := bucketP(edges, sub, m', head, next, active)
  r1 := scanAllP(edges, sub, head, next, active, al, seen, out1, out2, rem, info)
  r2 := fillP(next, m', 0)
  k := mem[info]
  mem[info] := 0
  mem[info + 1] := 0
  return k
}

/-- Specification of `parallelPair`: implements `parallelPairModel es sub` in `O(sub.length + 1)`
time, returning `k = res.p1.length` and restoring all scratch arrays (`head`, `seen`, `next`,
`active`, `info`) to zero. -/
def parallelPairSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, cap1, cap2, capRem⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (seenP : ℕ) (nextP : ℕ) (actP : ℕ)
      (o1P : ℕ) (o2P : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, seenP, nextP, actP, o1P, o2P, remP, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        sub.length / 2 ≤ cap1 ∧ sub.length / 2 ≤ cap2 ∧ sub.length ≤ capRem ∧
        sub.length + 1 < 2 ^ w ∧ cap1 < 2 ^ w ∧ cap2 < 2 ^ w ∧ capRem < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list seenP (List.replicate n 0) *
      Assn.list nextP (List.replicate sub.length 0) *
      Assn.list actP (List.replicate sub.length 0) *
      Assn.list o1P (List.replicate cap1 0) *
      Assn.list o2P (List.replicate cap2 0) *
      Assn.list remP (List.replicate capRem 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0)
  post := fun ⟨n, es, sub, cap1, cap2, capRem⟩ args r =>
    let res := parallelPairModel es sub
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (seenP : ℕ) (nextP : ℕ) (actP : ℕ)
      (o1P : ℕ) (o2P : ℕ) (remP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, seenP, nextP, actP, o1P, o2P, remP, infoP] ∧
        r = res.p1.length⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list seenP (List.replicate n 0) *
      Assn.list nextP (List.replicate sub.length 0) *
      Assn.list actP (List.replicate sub.length 0) *
      Assn.list o1P (padZeros res.p1 cap1) *
      Assn.list o2P (padZeros res.p2 cap2) *
      Assn.list remP (padZeros res.rem capRem) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0)

/-- Explicit cost bound for `parallelPair`. -/
def parallelPairCost (m' : ℕ) : ℕ := 650 * m' + 120

private theorem parallelPair_omeets {w : ℕ} {p : Program} {f bP sP fP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (parallelPair bP sP fP))
    (hb : OMeets (Oracle.priv isPriv) w p bP
      (((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25).toOSpec Unit))
    (hs : OMeets (Oracle.priv isPriv) w p sP
      (((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30).toOSpec Unit))
    (hf : OMeets (Oracle.priv isPriv) w p fP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, cap1, cap2, capRem⟩ with hsub hc1 hc2 hcR hmw hc1w hc2w hcRw hw
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  have hcost_eq : parallelPairCost sub.length = 650 * sub.length + 120 := rfl
  sep_step from (⟨n, es, sub⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ)
  sep_step from (⟨n, es, sub, cap1, cap2, capRem⟩ :
    Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ)
  sep_step from ((ppBucketRun es sub sub.length).next, 0)
  · rw [hbinv.next_len]
    sep_run
  · exact hbinv.next_len.symm

theorem parallelPair_meetsPriv {w : ℕ} {p : Program} {f bP sP fP : ℕ}
    (hp : p.procs[f]? = some (parallelPair bP sP fP))
    (hb : MeetsPriv w p bP ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25))
    (hs : MeetsPriv w p sP ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30))
    (hf : MeetsPriv w p fP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length) :=
  fun isPriv => parallelPair_omeets isPriv hp (hb isPriv) (hs isPriv) (hf isPriv)

theorem parallelPair_meets {w : ℕ} {p : Program} {f bP sP fP : ℕ}
    (hp : p.procs[f]? = some (parallelPair bP sP fP))
    (hb : Meets w p bP ((ppBucketSpec w).withCost fun x _ => 110 * x.2.2.length + 25))
    (hs : Meets w p sP ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30))
    (hf : Meets w p fP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length) :=
  meets_iff_omeets_none.mpr
    (parallelPair_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hb) (meets_iff_omeets_none.mp hs) (meets_iff_omeets_none.mp hf))

theorem parallelPair_meetsPrivO {w : ℕ} {p : Program} {f bP sP fP : ℕ}
    (hp : p.procs[f]? = some (parallelPair bP sP fP))
    (hb : p.procs[bP]? = some ppBucket)
    (hs : MeetsPriv w p sP ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30))
    (hf : p.procs[fP]? = some fill) :
    MeetsPrivO w p f (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) :=
  MeetsPrivO.of_meetsPriv (parallelPair_meetsPriv hp (ppBucket_meetsPriv hb) hs (fill_meetsPriv hf))
    ⟨650, fun x => by simp only [parallelPairCost]; wr_omega⟩

theorem parallelPair_meetsO {w : ℕ} {p : Program} {f bP sP fP : ℕ}
    (hp : p.procs[f]? = some (parallelPair bP sP fP))
    (hb : p.procs[bP]? = some ppBucket)
    (hs : Meets w p sP ((ppScanAllSpec w).withCost fun x _ => 500 * x.2.2.1.length + 30))
    (hf : p.procs[fP]? = some fill) :
    MeetsO w p f (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) :=
  MeetsO.of_meets (parallelPair_meets hp (ppBucket_meets hb) hs (fill_meets hf))
    ⟨650, fun x => by simp only [parallelPairCost]; wr_omega⟩

end Vizing
