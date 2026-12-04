module

public import Vizing.Graph.HierholzerModel

/-!
# Euler tour loop over components (Stage B step invariant)

This file defines the component-tour loop `eulerWalkAll` and Stage B model `simpleEulerModel`,
proves that `augEdges es sub dst.dummyEnd` is an `EvenGraph`, and proves the single-component step
invariant `eulerTourStep_loopInv`.
-/

@[expose] public section

namespace Vizing

/-! ### Stage B: Running Hierholzer across all components and splitting edges -/

/-- State across all Hierholzer tours of Stage B. -/
structure EulerWalkState where
  head : List ℕ
  used : List ℕ
  part0 : List ℕ
  part1 : List ℕ
  parity : Bool

/-- Run one Hierholzer tour starting at `s` (if `head[s] ≠ 0`), appending its real edges
(`< r`) alternately to `part0`/`part1` using `parity`, and updating `head`, `used`, `parity`. -/
def eulerTourStep (E : List (ℕ × ℕ)) (next : List ℕ) (r fuel : ℕ) (st : EulerWalkState)
    (s : ℕ) : EulerWalkState :=
  if st.head.getD s 0 = 0 then st
  else
    let hst := hierRun E next fuel ⟨st.head, st.used, [(s, 0)], []⟩
    let sp := splitWalk r st.parity hst.out
    { head := hst.head
      used := hst.used
      part0 := st.part0 ++ sp.1
      part1 := st.part1 ++ sp.2.1
      parity := sp.2.2 }

/-- Run `eulerTourStep` first from the dummy vertex `n`, then over every `u ∈ active`. -/
def eulerWalkAll (n r : ℕ) (E : List (ℕ × ℕ)) (next head₀ active : List ℕ) : EulerWalkState :=
  let fuel := 4 * E.length + 1
  let st0 : EulerWalkState := ⟨head₀, List.replicate E.length 0, [], [], false⟩
  let st1 := eulerTourStep E next r fuel st0 n
  active.foldl (eulerTourStep E next r fuel) st1

/-- Stage B alone: forward-star incidence lists, dummy-vertex augmentation, and Hierholzer tour
splitting on a loopless subgraph `sub` of `es`. Returns `(sub₁, sub₂)` of edge indices into `es`. -/
def simpleEulerModel {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : List ℕ × List ℕ :=
  let nextLen := 6 * sub.length
  let ist := incBuildRun es sub nextLen sub.length
  let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  let E := augEdges es sub dst.dummyEnd
  let wst := eulerWalkAll n sub.length E dst.next dst.head ist.active
  (wst.part0.map fun k => sub.getD k 0, wst.part1.map fun k => sub.getD k 0)

/-! ### Helper lemmas connecting `augEdges`, `natDegree`, `walkDeg`, and `multiDegree` -/

theorem ppChain_zero_eq (next : List ℕ) (fuel : ℕ) : ppChain next fuel 0 = [] := by
  cases fuel <;> rfl

theorem hierRun_head_zero {N : ℕ} {E : List (ℕ × ℕ)} {next : List ℕ} {v : ℕ} :
    ∀ fuel (st : HierState), st.head.length = N → st.head.getD v 0 = 0 →
      (hierRun E next fuel st).head.getD v 0 = 0 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ h; exact h
  | succ fuel ih =>
    intro st hlen h0
    simp only [hierRun]
    split_ifs
    · exact h0
    · apply ih
      · simp only [hierStep]
        cases st.stack with
        | nil => exact hlen
        | cons p _ =>
          rcases p with ⟨u, _⟩
          by_cases hu0 : st.head.getD u 0 = 0
          · simp only [hu0, ↓reduceIte]; exact hlen
          · simp only [hu0, ↓reduceIte]
            by_cases huu : st.used.getD ((st.head.getD u 0 - 1) / 2) 0 ≠ 0
            · rw [ite_eq_left_iff.2 fun h => absurd huu h]; simp [hlen]
            · rw [ite_eq_right_iff.2 fun h => absurd h huu]; simp [hlen]
      · simp only [hierStep]
        cases st.stack with
        | nil => exact h0
        | cons p _ =>
          rcases p with ⟨u, _⟩
          by_cases hu0 : st.head.getD u 0 = 0
          · simp only [hu0, ↓reduceIte]; exact h0
          · simp only [hu0, ↓reduceIte]
            have huv : u ≠ v := fun heq => hu0 (heq ▸ h0)
            by_cases huu : st.used.getD ((st.head.getD u 0 - 1) / 2) 0 ≠ 0
            · rw [ite_eq_left_iff.2 fun h => absurd huu h, getD_set_ne' huv]; exact h0
            · rw [ite_eq_right_iff.2 fun h => absurd h huu, getD_set_ne' huv]; exact h0

theorem eulerTourStep_head_zero {N r fuel : ℕ} {E : List (ℕ × ℕ)} {next : List ℕ}
    {st : EulerWalkState} {s v : ℕ} (hlen : st.head.length = N) (h0 : st.head.getD v 0 = 0) :
    (eulerTourStep E next r fuel st s).head.getD v 0 = 0 := by
  simp only [eulerTourStep]
  split_ifs
  · exact h0
  · exact hierRun_head_zero fuel ⟨st.head, st.used, [(s, 0)], []⟩ hlen h0

theorem remChainSum_le_of_sub {N : ℕ} {E : List (ℕ × ℕ)} {next head : List ℕ}
    (hsub : ∀ v < N, ∀ h ∈ ppChain next (2 * E.length) (head.getD v 0), h ∈ augHalfBucket E v)
    (hdec : ∀ j < 2 * E.length, next.getD j 0 ≤ j)
    (hle : ∀ v < N, head.getD v 0 ≤ 2 * E.length) :
    remChainSum N E.length head next ≤ 2 * E.length := by
  have hchain_nd : ∀ p ≤ 2 * E.length, (ppChain next (2 * E.length) p).Nodup := by
    intro p hp
    induction p using Nat.strong_induction_on with
    | _ p ih =>
      cases p with
      | zero => rw [ppChain_zero_eq]; exact List.nodup_nil
      | succ h =>
        rw [ppChain_succ_eq hp hdec, List.nodup_cons]
        have hnh : next.getD h 0 ≤ h := hdec h (by omega)
        refine ⟨?_, ih (next.getD h 0) (by omega) (by omega)⟩
        intro hmem
        have hlt_all : ∀ q ≤ h, ∀ x ∈ ppChain next (2 * E.length) q, x < q := by
          intro q hq
          induction q using Nat.strong_induction_on with
          | _ q ihq =>
            intro x hx
            cases q with
            | zero => rw [ppChain_zero_eq] at hx; simp at hx
            | succ q' =>
              rw [ppChain_succ_eq (by omega) hdec, List.mem_cons] at hx
              rcases hx with rfl | hx'
              · omega
              · have hnq' : next.getD q' 0 ≤ q' := hdec q' (by omega)
                have := ihq (next.getD q' 0) (by omega) (by omega) x hx'
                omega
        have := hlt_all (next.getD h 0) hnh h hmem
        omega
  have hflat_nd : ((List.range N).flatMap fun v => ppChain next (2 * E.length) (head.getD v 0)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun v hv => hchain_nd _ (hle v (List.mem_range.1 hv)), ?_⟩
    rw [List.pairwise_iff_getElem]
    intro a b ha hb hab x hxa hxb
    simp only [List.length_range] at ha hb
    simp only [List.getElem_range] at hxa hxb
    have h1 := hsub a ha x hxa
    have h2 := hsub b hb x hxb
    simp only [augHalfBucket, List.mem_reverse, List.mem_filter, decide_eq_true_eq] at h1 h2
    omega
  have hflat_sub : ∀ x ∈ (List.range N).flatMap (fun v => ppChain next (2 * E.length) (head.getD v 0)),
      x < 2 * E.length := by
    intro x hx
    obtain ⟨v, hv, hxv⟩ := List.mem_flatMap.1 hx
    have h1 := hsub v (List.mem_range.1 hv) x hxv
    simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range] at h1
    exact h1.1
  have hlen : ((List.range N).flatMap fun v => ppChain next (2 * E.length) (head.getD v 0)).length ≤
      2 * E.length := by
    rw [← List.toFinset_card_of_nodup hflat_nd]
    calc ((List.range N).flatMap fun v => ppChain next (2 * E.length) (head.getD v 0)).toFinset.card
        ≤ (Finset.range (2 * E.length)).card :=
          Finset.card_le_card fun x hx => Finset.mem_range.2 (hflat_sub x (List.mem_toFinset.1 hx))
      _ = 2 * E.length := Finset.card_range _
  have hsum_eq : remChainSum N E.length head next =
      ((List.range N).flatMap fun v => ppChain next (2 * E.length) (head.getD v 0)).length := by
    simp [remChainSum, List.length_flatMap]
  omega

theorem augEdges_evenGraph {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    EvenGraph (n + 1) E dst.next := by
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * sub.length) le_rfl
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  obtain ⟨hinv, hnd, hlt, hmem, _, hev_len⟩ := hda
  have hElen : E.length = sub.length + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    simp only [augEdges, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨e, he, rfl⟩ | ⟨u, hu, rfl⟩
    · have hne := isLoopless_subgraphEdges hl sub e he
      exact fun h => hne (Fin.ext h)
    · have := hlt u hu; omega
  · intro p hp
    simp only [augEdges, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨e, _, rfl⟩ | ⟨u, hu, rfl⟩
    · exact ⟨Nat.lt_succ_of_lt e.1.isLt, Nat.lt_succ_of_lt e.2.isLt⟩
    · exact ⟨Nat.lt_succ_self n, Nat.lt_succ_of_lt (hlt u hu)⟩
  · intro v hv
    simp only [augEdges, natDegree, List.countP_append, List.countP_map]
    by_cases hvn : v < n
    · have hreal : (subgraphEdges es sub).countP (fun e => decide (e.1.val = v ∨ e.2.val = v)) =
          multiDegree (subgraphEdges es sub) ⟨v, hvn⟩ := by
        simp only [multiDegree, Fin.ext_iff]
      have hdummy : dst.dummyEnd.countP (fun u => decide (n = v ∨ u = v)) =
          if v ∈ dst.dummyEnd then 1 else 0 := by
        have hne : n ≠ v := by omega
        simp only [hne, false_or]
        rw [List.countP_eq_length_filter]
        by_cases hm : v ∈ dst.dummyEnd
        · have hperm : (dst.dummyEnd.filter fun u => decide (u = v)).Perm [v] := by
            refine (List.perm_ext_iff_of_nodup (hnd.filter _) (List.nodup_singleton v)).2 fun x => ?_
            simp only [List.mem_filter, decide_eq_true_eq, List.mem_singleton]
            exact ⟨fun h => h.2, fun h => by subst h; exact ⟨hm, rfl⟩⟩
          simp [hm, hperm.length_eq]
        · have hnil : dst.dummyEnd.filter (fun u => decide (u = v)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            simp only [decide_eq_true_eq]
            exact fun heq => hm (heq ▸ hx)
          simp [hm, hnil]
      change Even ((subgraphEdges es sub).countP (fun e => decide (e.1.val = v ∨ e.2.val = v)) +
          dst.dummyEnd.countP (fun u => decide (n = v ∨ u = v)))
      rw [hreal, hdummy]
      by_cases hm : v ∈ dst.dummyEnd
      · have hodd := (hmem ⟨v, hvn⟩).1 hm
        obtain ⟨k, hk⟩ := hodd
        simp only [hm, ↓reduceIte, hk]
        exact ⟨k + 1, by omega⟩
      · have hev : Even (multiDegree (subgraphEdges es sub) ⟨v, hvn⟩) :=
          Nat.not_odd_iff_even.1 fun hodd => hm ((hmem ⟨v, hvn⟩).2 hodd)
        simpa [hm] using hev
    · have hveq : v = n := by omega
      rw [hveq]
      have hreal : (subgraphEdges es sub).countP (fun e => decide (e.1.val = n ∨ e.2.val = n)) = 0 := by
        rw [List.countP_eq_zero]
        intro e _; simp; exact ⟨Nat.ne_of_lt e.1.isLt, Nat.ne_of_lt e.2.isLt⟩
      have hdummy : dst.dummyEnd.countP (fun u => decide (n = n ∨ u = n)) = dst.dummyEnd.length := by
        rw [List.countP_eq_length]; intro u _; simp
      change Even ((subgraphEdges es sub).countP (fun e => decide (e.1.val = n ∨ e.2.val = n)) +
          dst.dummyEnd.countP (fun u => decide (n = n ∨ u = n)))
      rw [hreal, hdummy, Nat.zero_add]
      exact hev_len
  · intro j hj
    rw [hElen] at hj
    exact hinv.next_dec j hj

/-- Relating `walkDeg` on real edge positions (`< sub.length`) to `multiDegree (subgraphEdges es ...)`. -/
theorem walkDeg_augEdges_eq_multiDegree {n : ℕ} {es : List (Fin n × Fin n)} {sub dummyEnd A : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hA : ∀ k ∈ A, k < sub.length) (v : Fin n) :
    walkDeg (augEdges es sub dummyEnd) A v.val =
      multiDegree (subgraphEdges es (A.map fun k => sub.getD k 0)) v := by
  induction A with
  | nil => simp [walkDeg, multiDegree]
  | cons k A ih =>
    have hk : k < sub.length := hA k (List.mem_cons_self ..)
    have hrest : ∀ j ∈ A, j < sub.length := fun j hj => hA j (List.mem_cons_of_mem _ hj)
    have hElen : k < (augEdges es sub dummyEnd).length := by
      simp [augEdges, subgraphEdges_length hsub]; omega
    have hsub_k : sub.getD k 0 < es.length := by
      rw [List.getD_eq_getElem _ _ hk]; exact hsub _ (List.getElem_mem hk)
    have hEk : (augEdges es sub dummyEnd)[k]'hElen =
        ((es[sub.getD k 0]'hsub_k).1.val, (es[sub.getD k 0]'hsub_k).2.val) := by
      have h1 : k < ((subgraphEdges es sub).map fun e => (e.1.val, e.2.val)).length := by
        rw [List.length_map, subgraphEdges_length hsub]; exact hk
      simp only [augEdges, List.getElem_append_left h1, List.getElem_map,
        subgraphEdges_getElem hsub hk]
      have hkd : sub.getD k 0 = sub[k] := List.getD_eq_getElem _ _ hk
      generalize sub.getD k 0 = idx at hsub_k hkd
      subst hkd
      rfl
    rw [walkDeg_cons hElen, List.map_cons, subgraphEdges_cons_of_lt hsub_k, multiDegree_cons,
      ih hrest, hEk]
    simp [Fin.ext_iff]

/-- Helper: turning `Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ c` with `a + b = d` into `a ≤ (d + c) / 2`
and `b ≤ (d + c) / 2`. -/
theorem le_of_natAbs_sub_le {a b c d : ℕ} (hsum : a + b = d)
    (hdiff : Int.natAbs ((a : ℤ) - (b : ℤ)) ≤ c) :
    a ≤ (d + c) / 2 ∧ b ≤ (d + c) / 2 := by
  omega

/-! ### Component-tour loop invariant -/

/-- State invariant during the loop over `active` in `eulerWalkAll`. -/
structure EulerLoopInv {n : ℕ} (es : List (Fin n × Fin n)) (sub dummyEnd next : List ℕ)
    (st : EulerWalkState) (prevUsed : List ℕ) : Prop where
  bt : BetweenToursInv (n + 1) (augEdges es sub dummyEnd) next st.head st.used prevUsed
  part0_lt : ∀ k ∈ st.part0, k < sub.length
  part1_lt : ∀ k ∈ st.part1, k < sub.length
  parts_perm : (st.part0 ++ st.part1).Perm (prevUsed.filter (· < sub.length))
  parts_len : st.part0.length = ((prevUsed.filter (· < sub.length)).length + 1) / 2 ∧
    st.part1.length = (prevUsed.filter (· < sub.length)).length / 2 ∧
    st.parity = decide ((prevUsed.filter (· < sub.length)).length % 2 = 1)
  head_n_zero : st.head.getD n 0 = 0
  deg_diff_general : ∀ v : Fin n,
    Int.natAbs (walkDegDiff (augEdges es sub dummyEnd) st.part0 st.part1 v.val) ≤
      if v.val ∈ dummyEnd then 1 else 2
  deg_diff_bipartite : IsBipartiteEdges (subgraphEdges es sub) → ∀ v : Fin n,
    Int.natAbs (walkDegDiff (augEdges es sub dummyEnd) st.part0 st.part1 v.val) ≤
      if v.val ∈ dummyEnd then 1 else 0

theorem eulerTourStep_loopInv {n : ℕ} {es : List (Fin n × Fin n)} {sub dummyEnd next : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length)
    (hG : EvenGraph (n + 1) (augEdges es sub dummyEnd) next)
    {st : EulerWalkState} {prevUsed : List ℕ}
    (hinv : EulerLoopInv es sub dummyEnd next st prevUsed) {s : ℕ} (hs : s < n) :
    ∃ prevUsed',
      EulerLoopInv es sub dummyEnd next
        (eulerTourStep (augEdges es sub dummyEnd) next sub.length
          (4 * (augEdges es sub dummyEnd).length + 1) st s) prevUsed' ∧
      (eulerTourStep (augEdges es sub dummyEnd) next sub.length
          (4 * (augEdges es sub dummyEnd).length + 1) st s).head.getD s 0 = 0 := by
  set E := augEdges es sub dummyEnd
  set fuel := 4 * E.length + 1
  simp only [eulerTourStep]
  by_cases h0 : st.head.getD s 0 = 0
  · rw [ite_eq_left_iff.2 fun h => absurd h0 h]
    exact ⟨prevUsed, hinv, h0⟩
  · rw [ite_eq_right_iff.2 fun h => absurd h h0]
    have hrem_le : remChainSum (n + 1) E.length st.head next ≤ 2 * E.length :=
      remChainSum_le_of_sub hinv.bt.head_sub hG.next_dec hinv.bt.head_le
    have htour := hierRun_tour_spec hG hinv.bt (Nat.lt_succ_of_lt hs) (fuel := fuel) (by omega)
    set hst := hierRun E next fuel ⟨st.head, st.used, [(s, 0)], []⟩
    obtain ⟨_, hwalk, _, hs_zero, hdisj_e, hdisj_v, hbt'⟩ := htour
    have hout_real : ∀ e ∈ hst.out, e < sub.length := by
      intro e he
      have helt : e < E.length := hwalk.mem_lt he
      by_contra hge
      have hge' : sub.length ≤ e := by omega
      have hE1 : E[e].1 = n := by
        have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
          rw [List.length_map, subgraphEdges_length hsub]
        simp only [E, augEdges]
        rw [List.getElem_append_right (by omega)]
        simp
      have hmem_b : 2 * e ∈ augHalfBucket E n := by
        simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        have hdiv : (2 * e) / 2 = e := by omega
        simp [augHalfEnd, hdiv, helt, hE1]
      have hnot_ch : 2 * e ∉ ppChain next (2 * E.length) (st.head.getD n 0) := by
        rw [hinv.head_n_zero, ppChain_zero_eq]; simp
      have hused := hinv.bt.popped_used n (Nat.lt_succ_self n) _ hmem_b hnot_ch
      have hdiv : (2 * e) / 2 = e := by omega
      rw [hdiv, hinv.bt.used_iff e helt] at hused
      exact hdisj_e e he hused
    have hn_zero : hst.head.getD n 0 = 0 :=
      hierRun_head_zero fuel ⟨st.head, st.used, [(s, 0)], []⟩ hinv.bt.head_len hinv.head_n_zero
    have hsp_perm := splitWalk_perm (r := sub.length) st.parity hst.out
    have hsp_len := splitWalk_lengths (r := sub.length) st.parity hst.out
    rcases hsp_eq : splitWalk sub.length st.parity hst.out with ⟨sp0, sp1, sp_par⟩
    rw [hsp_eq] at hsp_perm hsp_len
    dsimp only at hsp_perm hsp_len ⊢
    have hfilt_out : hst.out.filter (· < sub.length) = hst.out := by
      rw [List.filter_eq_self]; intro e he; exact decide_eq_true (hout_real e he)
    have hsp_lt : ∀ k ∈ sp0, k < sub.length := fun k hk =>
      hout_real k (hfilt_out ▸ hsp_perm.subset (List.mem_append_left _ hk))
    have hsp_lt2 : ∀ k ∈ sp1, k < sub.length := fun k hk =>
      hout_real k (hfilt_out ▸ hsp_perm.subset (List.mem_append_right _ hk))
    refine ⟨hst.out ++ prevUsed, ?_, hs_zero⟩
    refine ⟨hbt', ?_, ?_, ?_, ?_, hn_zero, ?_, ?_⟩
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact hinv.part0_lt k hk
      · exact hsp_lt k hk
    · intro k hk
      rcases List.mem_append.1 hk with hk | hk
      · exact hinv.part1_lt k hk
      · exact hsp_lt2 k hk
    · rw [List.filter_append]
      have h1 : ((st.part0 ++ sp0) ++ (st.part1 ++ sp1)).Perm
          ((sp0 ++ sp1) ++ (st.part0 ++ st.part1)) := by
        have ha : ((st.part0 ++ sp0) ++ (st.part1 ++ sp1)).Perm
            ((st.part0 ++ st.part1) ++ (sp0 ++ sp1)) := by
          simp only [List.append_assoc]
          refine List.Perm.append_left st.part0 ?_
          have hb : (sp0 ++ (st.part1 ++ sp1)).Perm ((sp0 ++ st.part1) ++ sp1) := by
            simp [List.append_assoc]
          have hc : (sp0 ++ st.part1).Perm (st.part1 ++ sp0) := List.perm_append_comm
          exact hb.trans ((hc.append_right sp1).trans (by simp [List.append_assoc]))
        exact ha.trans List.perm_append_comm
      exact h1.trans (hsp_perm.append hinv.parts_perm)
    · rw [List.filter_append, List.length_append, List.length_append, List.length_append]
      obtain ⟨hl0, hl1, hpar⟩ := hinv.parts_len
      obtain ⟨hsplen, hsppar⟩ := hsp_len
      set a := (hst.out.filter (· < sub.length)).length
      set b := (prevUsed.filter (· < sub.length)).length
      by_cases hbm : b % 2 = 1
      · have hp1 : st.parity = true := by rw [hpar]; simp [hbm]
        rw [hp1] at hsplen hsppar
        simp only [↓reduceIte, Bool.true_xor] at hsplen hsppar
        refine ⟨by omega, by omega, ?_⟩
        rw [hsppar]
        by_cases ham : a % 2 = 1
        · have hab : (a + b) % 2 ≠ 1 := by omega
          simp [ham, hab]
        · have hab : (a + b) % 2 = 1 := by omega
          simp [ham, hab]
      · have hp0 : st.parity = false := by rw [hpar]; simp [hbm]
        rw [hp0] at hsplen hsppar
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hsplen hsppar
        refine ⟨by omega, by omega, ?_⟩
        rw [hsppar]
        by_cases ham : a % 2 = 1
        · have hab : (a + b) % 2 = 1 := by omega
          simp [ham, hab]
        · have hab : (a + b) % 2 ≠ 1 := by omega
          simp [ham, hab]
    · -- General degree difference bound
      intro v
      have hreal_diff := splitWalk_real_degDiff hG.loopless hwalk hout_real st.parity v.val
      rw [hsp_eq] at hreal_diff
      dsimp only at hreal_diff
      have hadd : walkDegDiff E (st.part0 ++ sp0) (st.part1 ++ sp1) v.val =
          walkDegDiff E st.part0 st.part1 v.val + walkDegDiff E sp0 sp1 v.val := by
        simp only [walkDegDiff, walkDeg_append]; push_cast; omega
      rw [hadd]
      by_cases hvs : s = v.val
      · cases hout_eq : hst.out with
        | nil =>
          have hsp0 : sp0 = [] ∧ sp1 = [] := by
            rw [hout_eq] at hsp_eq; simp [splitWalk] at hsp_eq; exact ⟨hsp_eq.1, hsp_eq.2.1⟩
          rw [hsp0.1, hsp0.2]
          simp only [walkDegDiff, walkDeg_nil, sub_self, add_zero]
          exact hinv.deg_diff_general v
        | cons e₀ rest₀ =>
          have hv_not_prev : walkDeg E st.part0 v.val = 0 ∧ walkDeg E st.part1 v.val = 0 := by
            have he₀_mem : e₀ ∈ hst.out := by rw [hout_eq]; exact List.mem_cons_self ..
            have he₀_lt : e₀ < E.length := hwalk.mem_lt he₀_mem
            have he₀_inc : E[e₀].1 = v.val ∨ E[e₀].2 = v.val := by
              rw [hout_eq] at hwalk
              cases hwalk with
              | cons _ hend _ =>
                rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
                · exact Or.inl (h1.trans hvs)
                · exact Or.inr (h2.trans hvs)
            have hnot_inc : ∀ e₂ ∈ prevUsed, ∀ he₂ : e₂ < E.length, E[e₂].1 ≠ v.val ∧ E[e₂].2 ≠ v.val := by
              intro e₂ he₂ hlt₂
              have hd := hdisj_v e₀ he₀_mem he₀_lt e₂ he₂ hlt₂
              rcases he₀_inc with h1 | h2
              · exact ⟨fun h => hd.1 (h1.trans h.symm), fun h => hd.2.1 (h1.trans h.symm)⟩
              · exact ⟨fun h => hd.2.2.1 (h2.trans h.symm), fun h => hd.2.2.2 (h2.trans h.symm)⟩
            have hzero_list : ∀ L : List ℕ, (∀ e ∈ L, e ∈ prevUsed) → walkDeg E L v.val = 0 := by
              intro L hL
              rw [walkDeg, List.countP_eq_zero]
              intro e he
              have hep := hL e he
              have helt : e < E.length := hinv.bt.prev_lt e hep
              have ⟨h1, h2⟩ := hnot_inc e hep helt
              rw [List.getElem?_eq_getElem helt]
              simp [h1, h2]
            exact ⟨hzero_list st.part0 fun e he => (List.mem_filter.1 (hinv.parts_perm.subset (List.mem_append_left _ he))).1,
              hzero_list st.part1 fun e he => (List.mem_filter.1 (hinv.parts_perm.subset (List.mem_append_right _ he))).1⟩
          have hv_not_dum : v.val ∉ dummyEnd := by
            intro hvd
            obtain ⟨j, hj, hju⟩ := List.mem_iff_getElem.1 hvd
            set ed := sub.length + j
            have hed_lt : ed < E.length := by simp [E, augEdges, subgraphEdges_length hsub, ed]; omega
            have hed_eq : E[ed] = (n, v.val) := by
              have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
                rw [List.length_map, subgraphEdges_length hsub]
              simp only [E, augEdges, ed]
              rw [List.getElem_append_right (by omega)]
              simp [hlen_r, hju]
            have hed_prev : ed ∈ prevUsed := by
              rw [← hinv.bt.used_iff ed hed_lt]
              have hmem_b : 2 * ed ∈ augHalfBucket E n := by
                simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
                  decide_eq_true_eq]
                refine ⟨by omega, ?_⟩
                have hdiv : (2 * ed) / 2 = ed := by omega
                simp [augHalfEnd, hdiv, hed_lt, hed_eq]
              have hnot_ch : 2 * ed ∉ ppChain next (2 * E.length) (st.head.getD n 0) := by
                rw [hinv.head_n_zero, ppChain_zero_eq]; simp
              have hused := hinv.bt.popped_used n (Nat.lt_succ_self n) _ hmem_b hnot_ch
              have hdiv : (2 * ed) / 2 = ed := by omega
              rwa [hdiv] at hused
            have he₀_mem : e₀ ∈ hst.out := by rw [hout_eq]; exact List.mem_cons_self ..
            have he₀_lt : e₀ < E.length := hwalk.mem_lt he₀_mem
            have hd := hdisj_v e₀ he₀_mem he₀_lt ed hed_prev hed_lt
            rw [hout_eq] at hwalk
            cases hwalk with
            | cons _ hend _ =>
              rcases hend with ⟨h1, _⟩ | ⟨_, h2⟩
              · exact hd.2.1 (by rw [h1, hvs, hed_eq])
              · exact hd.2.2.2 (by rw [h2, hvs, hed_eq])
          have h0diff : walkDegDiff E st.part0 st.part1 v.val = 0 := by
            simp [walkDegDiff, hv_not_prev.1, hv_not_prev.2]
          rw [h0diff, zero_add, hreal_diff]
          simp only [hv_not_dum, ↓reduceIte, hvs]
          cases st.parity <;> cases sp_par <;> simp [paritySign]
      · have hz : walkDegDiff E sp0 sp1 v.val = 0 := by
          rw [hreal_diff]; simp [hvs]
        rw [hz, add_zero]
        exact hinv.deg_diff_general v
    · -- Bipartite degree difference bound
      intro hbip v
      obtain ⟨side, hside⟩ := hbip
      let sideN : ℕ → Bool := fun u => if hu : u < n then side ⟨u, hu⟩ else false
      have hbip_walk : ∀ e ∈ hst.out, ∀ he : e < E.length, sideN E[e].1 ≠ sideN E[e].2 := by
        intro e he helt
        have her : e < sub.length := hout_real e he
        have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
          rw [List.length_map, subgraphEdges_length hsub]
        have hEe : E[e] = ((subgraphEdges es sub)[e]'(by rw [subgraphEdges_length hsub]; exact her) |>.1.val,
            (subgraphEdges es sub)[e]'(by rw [subgraphEdges_length hsub]; exact her) |>.2.val) := by
          simp only [E, augEdges]
          rw [List.getElem_append_left (by omega), List.getElem_map]
        rw [hEe]
        set edge := (subgraphEdges es sub)[e]'(by rw [subgraphEdges_length hsub]; exact her)
        simp only [sideN, edge.1.isLt, edge.2.isLt, ↓reduceDIte]
        exact hside edge (List.getElem_mem _)
      have heven_len : hst.out.length % 2 = 0 := hwalk.bipartite_even hbip_walk
      have hpar_eq : sp_par = st.parity := by
        have h := hsp_len.2
        rw [hfilt_out] at h
        have hne1 : hst.out.length % 2 ≠ 1 := by omega
        simp [hne1] at h
        exact h
      have hreal_diff := splitWalk_real_degDiff hG.loopless hwalk hout_real st.parity v.val
      rw [hsp_eq] at hreal_diff
      dsimp only at hreal_diff
      have hz : walkDegDiff E sp0 sp1 v.val = 0 := by
        rw [hreal_diff, hpar_eq, sub_self]
      have hadd : walkDegDiff E (st.part0 ++ sp0) (st.part1 ++ sp1) v.val =
          walkDegDiff E st.part0 st.part1 v.val + walkDegDiff E sp0 sp1 v.val := by
        simp only [walkDegDiff, walkDeg_append]; push_cast; omega
      rw [hadd, hz, add_zero]
      exact hinv.deg_diff_bipartite ⟨side, hside⟩ v

end Vizing
