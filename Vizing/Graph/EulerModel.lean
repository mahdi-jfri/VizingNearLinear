module

public import Vizing.Graph.ParallelPairModel
public import Vizing.Graph.EulerTourModel

/-!
# Mathematical model of the Euler partition (simple graphs, bipartite graphs, and multigraphs)

This file proves the complete specifications of:
- `simpleEulerModel_spec`: Stage B (incidence lists + dummy-vertex augmentation + Hierholzer tours
  + alternating walk coloring) on any loopless subgraph.
- `eulerPartitionModel` and `eulerPartitionModel_spec`: Stage A (`parallelPairModel`) followed by
  Stage B (`simpleEulerModel`), proving all partition bounds for simple graphs, bipartite graphs,
  and loopless multigraphs:
  1. `(sub₁ ++ sub₂).Perm sub`,
  2. `sub₁.length = (sub.length + 1) / 2` and `sub₂.length = sub.length / 2`,
  3. `edgeMultiplicity esᵢ u v ≤ (edgeMultiplicity es' u v + 1) / 2` and
     `maxEdgeMultiplicity esᵢ ≤ (maxEdgeMultiplicity es' + 1) / 2`,
  4. for bipartite graphs: `multiDegree esᵢ v ≤ (multiDegree es' v + 1) / 2` for every `v`, hence
     `multiMaxDegree esᵢ ≤ (multiMaxDegree es' + 1) / 2` (`Δ(Gᵢ) ≤ ⌈Δ/2⌉`);
  5. for general loopless multigraphs: `multiDegree esᵢ v = 0` if `multiDegree es' v = 0`,
     `multiDegree esᵢ v ≤ (multiDegree es' v + 1) / 2` if `multiDegree es' v` is odd, and
     `multiDegree esᵢ v ≤ multiDegree es' v / 2 + 1` if `multiDegree es' v > 0`, hence
     `multiMaxDegree esᵢ ≤ if Δ = 0 then 0 else Δ / 2 + 1`.

Departure from the paper: For general (non-bipartite) graphs, the proofs of Theorem 6.1,
Lemma 10.4, and Lemma A.10 claim `Δ(G₁), Δ(G₂) ≤ ⌈Δ/2⌉`, which is false on graphs such as `K₃`
and `K_{4r+3}` (proved in `Vizing/Graph/Subgraph.lean`), so this partition achieves
`Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` on general graphs and `⌈Δ/2⌉` on bipartite graphs. See `corrections/paper.md`,
"The Euler partition, the degree bound". In addition, a plain Euler tour of a multigraph does not
halve edge multiplicities to `⌈μ/2⌉` (for example on a doubled 4-cycle), so Stage A
(`parallelPairModel`) pairs parallel edges evenly before Stage B runs the Euler partition on the
remaining simple graph. See `corrections/paper.md`, "The Euler partition of a multigraph".
-/

@[expose] public section

namespace Vizing

/-! ### Complete specification of Stage B (`simpleEulerModel_spec`) -/

/-- Complete specification of Stage B (`simpleEulerModel`) on a loopless subgraph `(es, sub)`. -/
theorem simpleEulerModel_spec {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let (sub₁, sub₂) := simpleEulerModel es sub
    (sub₁ ++ sub₂).Perm sub ∧
    sub₁.length = (sub.length + 1) / 2 ∧
    sub₂.length = sub.length / 2 ∧
    (∀ v : Fin n,
      (multiDegree (subgraphEdges es sub) v = 0 →
        multiDegree (subgraphEdges es sub₁) v = 0 ∧ multiDegree (subgraphEdges es sub₂) v = 0) ∧
      (Odd (multiDegree (subgraphEdges es sub) v) →
        multiDegree (subgraphEdges es sub₁) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
        multiDegree (subgraphEdges es sub₂) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2) ∧
      (0 < multiDegree (subgraphEdges es sub) v →
        multiDegree (subgraphEdges es sub₁) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1 ∧
        multiDegree (subgraphEdges es sub₂) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1)) ∧
    (IsBipartiteEdges (subgraphEdges es sub) → ∀ v : Fin n,
      multiDegree (subgraphEdges es sub₁) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
      multiDegree (subgraphEdges es sub₂) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2) := by
  have hinc := incBuildRun_inv hsub (nextLen := 6 * sub.length) (by omega) sub.length le_rfl
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * sub.length) le_rfl
  have hG := augEdges_evenGraph hl hsub
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  set fuel := 4 * E.length + 1
  obtain ⟨hdinv, hd_nd, hd_lt, hd_mem, _, _⟩ := hda
  have hElen : E.length = sub.length + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub]
  -- Initial `BetweenToursInv` before the first tour (from `n`)
  have hbt0 : BetweenToursInv (n + 1) E dst.next dst.head (List.replicate E.length 0) [] := by
    refine ⟨hdinv.head_len, by simp, ?_, List.nodup_nil, by simp, fun _ _ => ⟨0, rfl⟩,
      fun e _ => by simp, ?_, ?_, by simp⟩
    · intro v hv; rw [hElen]; exact hdinv.head_le v (by omega)
    · intro v hv h hh
      rw [hElen] at hh
      rw [hdinv.chain_eq v (by omega)] at hh
      exact hh
    · intro v hv h hb hnot
      rw [hElen] at hnot
      rw [hdinv.chain_eq v (by omega)] at hnot
      exact absurd hb hnot
  -- Tour 0: starting from dummy vertex `n`
  have hrem0 : remChainSum (n + 1) E.length dst.head dst.next ≤ 2 * E.length :=
    remChainSum_le_of_sub hbt0.head_sub hG.next_dec hbt0.head_le
  set st0 : EulerWalkState := ⟨dst.head, List.replicate E.length 0, [], [], false⟩
  set st1 := eulerTourStep E dst.next sub.length fuel st0 n
  have hst1_inv : ∃ prev1, EulerLoopInv es sub dst.dummyEnd dst.next st1 prev1 := by
    change ∃ prev1, EulerLoopInv es sub dst.dummyEnd dst.next
      (eulerTourStep E dst.next sub.length fuel st0 n) prev1
    simp only [eulerTourStep, st0]
    by_cases h0 : dst.head.getD n 0 = 0
    · rw [ite_eq_left_iff.2 fun h => absurd h0 h]
      refine ⟨[], hbt0, by simp, by simp, by simp, by simp, h0, ?_, fun _ v => ?_⟩
      · intro v; simp [walkDegDiff, walkDeg_nil]
      · simp [walkDegDiff, walkDeg_nil]
    · rw [ite_eq_right_iff.2 fun h => absurd h h0]
      have hfuel0 : 1 + 2 * remChainSum (n + 1) E.length dst.head dst.next ≤ fuel := by
        dsimp only [fuel]; omega
      have htour := hierRun_tour_spec hG hbt0 (Nat.lt_succ_self n) hfuel0
      set hst := hierRun E dst.next fuel ⟨dst.head, List.replicate E.length 0, [(n, 0)], []⟩
      obtain ⟨_, hwalk, hnd_out, hn_zero, _, _, hbt1⟩ := htour
      rw [List.append_nil] at hbt1
      have hsp_perm := splitWalk_perm (r := sub.length) false hst.out
      have hsp_len := splitWalk_lengths (r := sub.length) false hst.out
      rcases hsp_eq : splitWalk sub.length false hst.out with ⟨sp0, sp1, sp_par⟩
      rw [hsp_eq] at hsp_perm hsp_len
      dsimp only at hsp_perm hsp_len ⊢
      have hreal_lt : ∀ e (he : e < E.length), e < sub.length → E[e].1 < n ∧ E[e].2 < n := by
        intro e he her
        have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
          rw [List.length_map, subgraphEdges_length hsub]
        simp only [E, augEdges]
        rw [List.getElem_append_left (by omega), List.getElem_map]
        exact ⟨((subgraphEdges es sub)[e]'(by rw [subgraphEdges_length hsub]; exact her)).1.isLt,
          ((subgraphEdges es sub)[e]'(by rw [subgraphEdges_length hsub]; exact her)).2.isLt⟩
      have hdummy_n : ∀ e (he : e < E.length), sub.length ≤ e → E[e].1 = n ∧ E[e].2 < n := by
        intro e he hge
        have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
          rw [List.length_map, subgraphEdges_length hsub]
        simp only [E, augEdges]
        rw [List.getElem_append_right (by omega), List.getElem_map]
        exact ⟨rfl, hd_lt _ (List.getElem_mem _)⟩
      have hdiff_bound : ∀ v : Fin n,
          Int.natAbs (walkDegDiff E sp0 sp1 v.val) ≤ if v.val ∈ dst.dummyEnd then 1 else 0 := by
        intro v
        have hbd := splitWalk_dummy_degDiff_abs hG.loopless hreal_lt hdummy_n hwalk false v.isLt
        rw [hsp_eq] at hbd
        dsimp only at hbd
        have hnv : n ≠ v.val := Nat.ne_of_gt v.isLt
        simp only [hnv, false_and, ↓reduceIte, sub_zero, Nat.zero_add] at hbd
        have hdum_le : walkDummyDeg E sub.length hst.out v.val ≤
            if v.val ∈ dst.dummyEnd then 1 else 0 := by
          have hnd_filt : (hst.out.filter (fun e => decide (sub.length ≤ e))).Nodup := hnd_out.filter _
          unfold walkDummyDeg walkDeg
          rw [List.countP_eq_length_filter]
          set fl := (hst.out.filter (fun e => decide (sub.length ≤ e))).filter fun e =>
            match E[e]? with | some p => decide (p.1 = v.val ∨ p.2 = v.val) | none => false
          change fl.length ≤ if v.val ∈ dst.dummyEnd then 1 else 0
          have hfl_nd : fl.Nodup := hnd_filt.filter _
          have hfl_prop : ∀ e ∈ fl, sub.length ≤ e ∧ e - sub.length < dst.dummyEnd.length ∧
              dst.dummyEnd[e - sub.length]? = some v.val := by
            intro e he
            have h1 := List.mem_filter.1 he
            have h2 := List.mem_filter.1 h1.1
            have helt : e < E.length := hwalk.mem_lt h2.1
            have hge : sub.length ≤ e := of_decide_eq_true h2.2
            have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
              rw [List.length_map, subgraphEdges_length hsub]
            have hjlt : e - sub.length < dst.dummyEnd.length := by rw [hElen] at helt; omega
            have hEe : E[e] = (n, dst.dummyEnd[e - sub.length]) := by
              simp only [E, augEdges]
              rw [List.getElem_append_right (by omega), List.getElem_map]
              simp [hlen_r]
            have hinc : E[e].1 = v.val ∨ E[e].2 = v.val := by
              simpa [List.getElem?_eq_getElem helt] using h1.2
            rw [hEe] at hinc
            have hveq : dst.dummyEnd[e - sub.length] = v.val := hinc.resolve_left (Nat.ne_of_gt v.isLt)
            exact ⟨hge, hjlt, by rw [List.getElem?_eq_getElem hjlt, hveq]⟩
          by_cases hm : v.val ∈ dst.dummyEnd
          · simp only [hm, ↓reduceIte]
            cases hfl : fl with
            | nil => simp
            | cons e₁ rest =>
              cases rest with
              | nil => simp
              | cons e₂ rest' =>
                exfalso
                rw [hfl] at hfl_nd
                have hne12 : e₁ ≠ e₂ := fun h => (List.nodup_cons.1 hfl_nd).1 (h ▸ List.mem_cons_self ..)
                have ⟨hge1, hj1, hv1⟩ := hfl_prop e₁ (by rw [hfl]; simp)
                have ⟨hge2, hj2, hv2⟩ := hfl_prop e₂ (by rw [hfl]; simp)
                rw [List.getElem?_eq_getElem hj1, Option.some.injEq] at hv1
                rw [List.getElem?_eq_getElem hj2, Option.some.injEq] at hv2
                have hidx_eq : e₁ - sub.length = e₂ - sub.length :=
                  (List.Nodup.getElem_inj_iff hd_nd).1 (hv1.trans hv2.symm)
                omega
          · simp only [hm, ↓reduceIte, Nat.le_zero, List.length_eq_zero_iff]
            cases hfl : fl with
            | nil => rfl
            | cons e₁ rest =>
              exfalso
              have ⟨_, _, hv1⟩ := hfl_prop e₁ (by rw [hfl]; simp)
              exact hm (List.mem_of_getElem? hv1)
        exact hbd.trans hdum_le
      refine ⟨hst.out, hbt1, ?_, ?_, ?_, ?_, hn_zero, ?_, ?_⟩
      · intro k hk
        exact of_decide_eq_true (List.mem_filter.1 (hsp_perm.subset (List.mem_append_left _ hk))).2
      · intro k hk
        exact of_decide_eq_true (List.mem_filter.1 (hsp_perm.subset (List.mem_append_right _ hk))).2
      · simpa using hsp_perm
      · simp only [List.nil_append, Bool.false_eq_true, ↓reduceIte, Bool.false_xor] at hsp_len ⊢
        exact ⟨hsp_len.1.1, hsp_len.1.2, hsp_len.2⟩
      · intro v
        have h := hdiff_bound v
        simp only [List.nil_append]
        exact h.trans (by split_ifs <;> omega)
      · intro _ v
        simpa only [List.nil_append] using hdiff_bound v
  obtain ⟨prev1, hinv1⟩ := hst1_inv
  -- Loop over `ist.active`
  have hloop : ∀ pref rest : List ℕ, (∀ u ∈ pref, u < n) → (∀ u ∈ rest, u < n) →
      ∀ st prev, EulerLoopInv es sub dst.dummyEnd dst.next st prev →
        (∀ u ∈ pref, st.head.getD u 0 = 0) →
        (∀ v < n, v ∉ ist.active → st.head.getD v 0 = 0) →
        ∃ prev',
          EulerLoopInv es sub dst.dummyEnd dst.next
            (rest.foldl (eulerTourStep E dst.next sub.length fuel) st) prev' ∧
          (∀ u ∈ pref ++ rest,
            (rest.foldl (eulerTourStep E dst.next sub.length fuel) st).head.getD u 0 = 0) ∧
          (∀ v < n, v ∉ ist.active →
            (rest.foldl (eulerTourStep E dst.next sub.length fuel) st).head.getD v 0 = 0) := by
    intro pref rest
    induction rest generalizing pref with
    | nil =>
      intro _ _ st prev hinv hz hna
      exact ⟨prev, hinv, by simpa using hz, hna⟩
    | cons u rest ih =>
      intro hplt hlt st prev hinv hz hna
      have hu : u < n := hlt u (List.mem_cons_self ..)
      obtain ⟨prev', hinv', hu0⟩ := eulerTourStep_loopInv hsub hG hinv hu
      have hz' : ∀ w ∈ pref ++ [u],
          (eulerTourStep E dst.next sub.length fuel st u).head.getD w 0 = 0 := by
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact eulerTourStep_head_zero hinv.bt.head_len (hz w hw)
        · simp only [List.mem_singleton] at hw; subst hw; exact hu0
      have hna' : ∀ v < n, v ∉ ist.active →
          (eulerTourStep E dst.next sub.length fuel st u).head.getD v 0 = 0 :=
        fun v hv hvna => eulerTourStep_head_zero hinv.bt.head_len (hna v hv hvna)
      have hplt' : ∀ w ∈ pref ++ [u], w < n := by
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact hplt w hw
        · simp only [List.mem_singleton] at hw; subst hw; exact hu
      have hlt' : ∀ w ∈ rest, w < n := fun w hw => hlt w (List.mem_cons_of_mem _ hw)
      have := ih (pref ++ [u]) hplt' hlt' _ prev' hinv' hz' hna'
      simpa only [List.foldl_cons, List.append_assoc, List.singleton_append] using this
  have hna0 : ∀ v < n, v ∉ ist.active → st1.head.getD v 0 = 0 := by
    intro v hv hvna
    have hdst0 : dst.head.getD v 0 = 0 := by
      have hch := hdinv.chain_eq v (by omega)
      have hna_ist : ist.head.getD v 0 = 0 := by
        by_contra hne; exact hvna ((hinc.active_mem_iff v hv).2 hne)
      have hnot_dum : v ∉ dst.dummyEnd := by
        rw [hdinv.dummy_eq, List.mem_filter]; exact fun h => hvna h.1
      have hbuck_nil : augHalfBucket E v = [] := by
        unfold augHalfBucket
        rw [List.reverse_eq_nil_iff, List.filter_eq_nil_iff]
        intro h hh
        simp only [decide_eq_true_eq]
        have hlt_h : h < 2 * E.length := List.mem_range.1 hh
        have he_lt : h / 2 < E.length := by omega
        by_cases her : h / 2 < sub.length
        · have hne : halfEnd es sub h ≠ v := by
            intro heq
            have hmem : h ∈ halfBucket es sub (2 * sub.length) v := by
              simp [halfBucket, List.mem_range, heq]; omega
            rw [← hinc.chain_eq v hv, hna_ist, ppChain_zero_eq] at hmem
            simp at hmem
          have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
            rw [List.length_map, subgraphEdges_length hsub]
          have hsub_e : sub[h / 2] < es.length := hsub _ (List.getElem_mem her)
          have hget := subgraphEdges_getElem hsub her
          have haug_eq : augHalfEnd E h = halfEnd es sub h := by
            have hEe : E[h / 2] = (es[sub[h / 2]].1.val, es[sub[h / 2]].2.val) := by
              simp only [E, augEdges]
              rw [List.getElem_append_left (by omega), List.getElem_map, hget]
            rw [augHalfEnd, List.getElem?_eq_getElem he_lt, hEe, halfEnd,
              List.getElem?_eq_getElem her]
            dsimp only
            rw [List.getElem?_eq_getElem hsub_e]
          rw [haug_eq]; exact hne
        · have hge : sub.length ≤ h / 2 := by omega
          have hlen_r : ((subgraphEdges es sub).map fun x => (x.1.val, x.2.val)).length = sub.length := by
            rw [List.length_map, subgraphEdges_length hsub]
          have hjlt : h / 2 - sub.length < dst.dummyEnd.length := by rw [hElen] at he_lt; omega
          have hEe : E[h / 2] = (n, dst.dummyEnd[h / 2 - sub.length]) := by
            simp only [E, augEdges]
            rw [List.getElem_append_right (by omega), List.getElem_map]
            simp [hlen_r]
          simp only [augHalfEnd, List.getElem?_eq_getElem he_lt, hEe]
          split_ifs
          · omega
          · intro heq; exact hnot_dum (heq ▸ List.getElem_mem hjlt)
      rw [hbuck_nil] at hch
      by_contra hne
      obtain ⟨h, hh⟩ : ∃ h, dst.head.getD v 0 = h + 1 := ⟨dst.head.getD v 0 - 1, by omega⟩
      have hle := hdinv.head_le v (by omega)
      rw [hh] at hch hle
      obtain ⟨f, hf⟩ : ∃ f, 2 * (sub.length + dst.dummyEnd.length) = f + 1 :=
        ⟨2 * (sub.length + dst.dummyEnd.length) - 1, by omega⟩
      rw [hf] at hch
      simp [ppChain] at hch
    exact eulerTourStep_head_zero hdinv.head_len hdst0
  obtain ⟨prevF, hinvF, hall_act0, hall_na0⟩ :=
    hloop [] ist.active (by simp) hinc.active_lt st1 prev1 hinv1 (by simp) hna0
  rw [List.nil_append] at hall_act0
  set wst := eulerWalkAll n sub.length E dst.next dst.head ist.active
  change EulerLoopInv es sub dst.dummyEnd dst.next wst prevF at hinvF
  change ∀ u ∈ ist.active, wst.head.getD u 0 = 0 at hall_act0
  change ∀ v < n, v ∉ ist.active → wst.head.getD v 0 = 0 at hall_na0
  have hall_head0 : ∀ v ≤ n, wst.head.getD v 0 = 0 := by
    intro v hv
    by_cases hvn : v < n
    · by_cases ha : v ∈ ist.active
      · exact hall_act0 v ha
      · exact hall_na0 v hvn ha
    · have : v = n := by omega
      subst this; exact hinvF.head_n_zero
  have hprevF_all : (prevF.filter (· < sub.length)).Perm (List.range sub.length) := by
    refine (List.perm_ext_iff_of_nodup (hinvF.bt.prev_nodup.filter _) List.nodup_range).2 fun k => ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_range]
    constructor
    · exact fun h => h.2
    · intro hk
      refine ⟨?_, hk⟩
      have hkE : k < E.length := by rw [hElen]; omega
      rw [← hinvF.bt.used_iff k hkE]
      have hu_lt : E[k].1 < n + 1 := (hG.ends_lt _ (List.getElem_mem hkE)).1
      have hmem_b : 2 * k ∈ augHalfBucket E E[k].1 := by
        simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
          decide_eq_true_eq]
        refine ⟨by omega, ?_⟩
        have hdiv : (2 * k) / 2 = k := by omega
        simp [augHalfEnd, hdiv, hkE]
      have hnot_ch : 2 * k ∉ ppChain dst.next (2 * E.length) (wst.head.getD E[k].1 0) := by
        rw [hall_head0 E[k].1 (by omega), ppChain_zero_eq]; simp
      have hused := hinvF.bt.popped_used E[k].1 hu_lt _ hmem_b hnot_ch
      have hdiv : (2 * k) / 2 = k := by omega
      rwa [hdiv] at hused
  have hmap_range : ((List.range sub.length).map fun k => sub.getD k 0) = sub := by
    refine List.ext_getElem (by simp) fun k hk _ => ?_
    simp only [List.length_map, List.length_range] at hk
    simp only [List.getElem_map, List.getElem_range]
    exact List.getD_eq_getElem _ _ hk
  have hperm_idx : (wst.part0 ++ wst.part1).Perm (List.range sub.length) :=
    hinvF.parts_perm.trans hprevF_all
  have hperm_sub : ((wst.part0.map fun k => sub.getD k 0) ++
      (wst.part1.map fun k => sub.getD k 0)).Perm sub := by
    rw [← List.map_append]
    have hm := hperm_idx.map (fun k => sub.getD k 0)
    rwa [hmap_range] at hm
  have hlen_filt : (prevF.filter (· < sub.length)).length = sub.length := by
    rw [hprevF_all.length_eq, List.length_range]
  have hdef : simpleEulerModel es sub =
      (wst.part0.map fun k => sub.getD k 0, wst.part1.map fun k => sub.getD k 0) := rfl
  rw [hdef]
  dsimp only
  refine ⟨hperm_sub, ?_, ?_, ?_, ?_⟩
  · rw [List.length_map, hinvF.parts_len.1, hlen_filt]
  · rw [List.length_map, hinvF.parts_len.2.1, hlen_filt]
  · intro v
    have hsum : multiDegree (subgraphEdges es (wst.part0.map fun k => sub.getD k 0)) v +
        multiDegree (subgraphEdges es (wst.part1.map fun k => sub.getD k 0)) v =
        multiDegree (subgraphEdges es sub) v := by
      rw [← multiDegree_append, ← subgraphEdges_append,
        multiDegree_perm (subgraphEdges_perm es hperm_sub)]
    have hdiff := hinvF.deg_diff_general v
    rw [walkDegDiff, walkDeg_augEdges_eq_multiDegree hsub hinvF.part0_lt v,
      walkDeg_augEdges_eq_multiDegree hsub hinvF.part1_lt v] at hdiff
    refine ⟨fun hz => by omega, fun hodd => ?_, fun hpos => ?_⟩
    · have hm : v.val ∈ dst.dummyEnd := (hd_mem v).2 hodd
      simp only [hm, ↓reduceIte] at hdiff
      exact le_of_natAbs_sub_le hsum hdiff
    · have hle2 : Int.natAbs ((multiDegree (subgraphEdges es (wst.part0.map fun k => sub.getD k 0)) v : ℤ) -
          (multiDegree (subgraphEdges es (wst.part1.map fun k => sub.getD k 0)) v : ℤ)) ≤ 2 := by
        split_ifs at hdiff <;> omega
      have ⟨h1, h2⟩ := le_of_natAbs_sub_le hsum hle2
      exact ⟨by omega, by omega⟩
  · intro hbip v
    have hsum : multiDegree (subgraphEdges es (wst.part0.map fun k => sub.getD k 0)) v +
        multiDegree (subgraphEdges es (wst.part1.map fun k => sub.getD k 0)) v =
        multiDegree (subgraphEdges es sub) v := by
      rw [← multiDegree_append, ← subgraphEdges_append,
        multiDegree_perm (subgraphEdges_perm es hperm_sub)]
    have hdiff := hinvF.deg_diff_bipartite hbip v
    rw [walkDegDiff, walkDeg_augEdges_eq_multiDegree hsub hinvF.part0_lt v,
      walkDeg_augEdges_eq_multiDegree hsub hinvF.part1_lt v] at hdiff
    have hle1 : Int.natAbs ((multiDegree (subgraphEdges es (wst.part0.map fun k => sub.getD k 0)) v : ℤ) -
        (multiDegree (subgraphEdges es (wst.part1.map fun k => sub.getD k 0)) v : ℤ)) ≤ 1 := by
      split_ifs at hdiff <;> omega
    exact le_of_natAbs_sub_le hsum hle1

/-! ### Complete multigraph Euler partition (`eulerPartitionModel`) -/

/-- Full Euler partition model for any loopless multigraph subgraph `(es, sub)`:
1. Stage A (`parallelPairModel`): splits parallel edges evenly into `(p1, p2)` and simple `rem`.
2. Stage B (`simpleEulerModel`): partitions `rem` into `(r0, r1)` via Eulerian tours.
Returns `(p1 ++ r0, p2 ++ r1)`. -/
def eulerPartitionModel {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : List ℕ × List ℕ :=
  let pp := parallelPairModel es sub
  let (r0, r1) := simpleEulerModel es pp.rem
  (pp.p1 ++ r0, pp.p2 ++ r1)

/-- **Main mathematical theorem for the Euler partition (simple graphs, bipartite graphs, and
multigraphs)** (cited result `[gabow1985algorithms, sinnamon2019fast]` and Appendix A).
Proves the achievable bounds:
- `m(G₁) = ⌈m/2⌉`, `m(G₂) = ⌊m/2⌋`;
- `edgeMultiplicity Gᵢ u v ≤ ⌈edgeMultiplicity G u v / 2⌉` (hence `μ(Gᵢ) ≤ ⌈μ/2⌉`);
- for bipartite graphs: `deg_{Gᵢ}(v) ≤ ⌈deg_G(v)/2⌉` for every `v` (hence `Δ(Gᵢ) ≤ ⌈Δ/2⌉`);
- for general graphs: `deg_{Gᵢ}(v) = 0` when `deg_G(v) = 0`, `deg_{Gᵢ}(v) ≤ ⌈deg_G(v)/2⌉` when
  `deg_G(v)` is odd, and `deg_{Gᵢ}(v) ≤ ⌊deg_G(v)/2⌋ + 1` when `deg_G(v) > 0` (hence
  `Δ(Gᵢ) ≤ if Δ = 0 then 0 else Δ / 2 + 1`).

Departure from the paper: For general (non-bipartite) graphs, the proofs of Theorem 6.1, Lemma 10.4,
and Lemma A.10 claim `Δ(G₁), Δ(G₂) ≤ ⌈Δ/2⌉`, which is impossible on `K₃` and `K_{4r+3}`, so this
theorem gives `Δ(Gᵢ) ≤ ⌊Δ/2⌋ + 1` on general graphs and `⌈Δ/2⌉` on bipartite graphs. See
`corrections/paper.md`, "The Euler partition, the degree bound". For multigraphs, a plain Euler
tour does not achieve `μ(Gᵢ) ≤ ⌈μ/2⌉` (for example on a doubled 4-cycle), so `eulerPartitionModel`
first splits parallel edges evenly via `parallelPairModel` and then runs the Euler tour partition
on the simple remainder. See `corrections/paper.md`, "The Euler partition of a multigraph". -/
theorem eulerPartitionModel_spec {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let (sub₁, sub₂) := eulerPartitionModel es sub
    (sub₁ ++ sub₂).Perm sub ∧
    sub₁.length = (sub.length + 1) / 2 ∧
    sub₂.length = sub.length / 2 ∧
    (∀ u v : Fin n,
      edgeMultiplicity (subgraphEdges es sub₁) u v ≤
        (edgeMultiplicity (subgraphEdges es sub) u v + 1) / 2 ∧
      edgeMultiplicity (subgraphEdges es sub₂) u v ≤
        (edgeMultiplicity (subgraphEdges es sub) u v + 1) / 2) ∧
    maxEdgeMultiplicity (subgraphEdges es sub₁) ≤
      (maxEdgeMultiplicity (subgraphEdges es sub) + 1) / 2 ∧
    maxEdgeMultiplicity (subgraphEdges es sub₂) ≤
      (maxEdgeMultiplicity (subgraphEdges es sub) + 1) / 2 ∧
    (∀ v : Fin n,
      (multiDegree (subgraphEdges es sub) v = 0 →
        multiDegree (subgraphEdges es sub₁) v = 0 ∧ multiDegree (subgraphEdges es sub₂) v = 0) ∧
      (Odd (multiDegree (subgraphEdges es sub) v) →
        multiDegree (subgraphEdges es sub₁) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
        multiDegree (subgraphEdges es sub₂) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2) ∧
      (0 < multiDegree (subgraphEdges es sub) v →
        multiDegree (subgraphEdges es sub₁) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1 ∧
        multiDegree (subgraphEdges es sub₂) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1)) ∧
    multiMaxDegree (subgraphEdges es sub₁) ≤
      (if multiMaxDegree (subgraphEdges es sub) = 0 then 0
       else multiMaxDegree (subgraphEdges es sub) / 2 + 1) ∧
    multiMaxDegree (subgraphEdges es sub₂) ≤
      (if multiMaxDegree (subgraphEdges es sub) = 0 then 0
       else multiMaxDegree (subgraphEdges es sub) / 2 + 1) ∧
    (IsBipartiteEdges (subgraphEdges es sub) →
      (∀ v : Fin n,
        multiDegree (subgraphEdges es sub₁) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
        multiDegree (subgraphEdges es sub₂) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2) ∧
      multiMaxDegree (subgraphEdges es sub₁) ≤ (multiMaxDegree (subgraphEdges es sub) + 1) / 2 ∧
      multiMaxDegree (subgraphEdges es sub₂) ≤ (multiMaxDegree (subgraphEdges es sub) + 1) / 2) := by
  have hpp := parallelPairModel_spec hsub
  set pp := parallelPairModel es sub
  obtain ⟨hpp_perm, hpp_match, _, hpp_mult⟩ := hpp
  have hrem_sub : ∀ x ∈ pp.rem, x < es.length := fun x hx =>
    hsub x (hpp_perm.subset (List.mem_append_right _ hx))
  have hse := simpleEulerModel_spec hl hrem_sub
  rcases hsm : simpleEulerModel es pp.rem with ⟨r0, r1⟩
  rw [hsm] at hse
  obtain ⟨hse_perm, hse_len1, hse_len2, hse_deg, hse_bip⟩ := hse
  have hdef : eulerPartitionModel es sub = (pp.p1 ++ r0, pp.p2 ++ r1) := by
    simp only [eulerPartitionModel, pp, hsm]
  rw [hdef]
  dsimp only
  have hperm : ((pp.p1 ++ r0) ++ (pp.p2 ++ r1)).Perm sub := by
    have h1 : ((pp.p1 ++ r0) ++ (pp.p2 ++ r1)).Perm ((pp.p1 ++ pp.p2) ++ (r0 ++ r1)) := by
      simp only [List.append_assoc]
      refine List.Perm.append_left pp.p1 ?_
      have ha : (r0 ++ (pp.p2 ++ r1)).Perm ((r0 ++ pp.p2) ++ r1) := by simp [List.append_assoc]
      have hb : (r0 ++ pp.p2).Perm (pp.p2 ++ r0) := List.perm_append_comm
      exact ha.trans ((hb.append_right r1).trans (by simp [List.append_assoc]))
    exact (h1.trans (List.Perm.append_left _ hse_perm)).trans hpp_perm
  have htot_len : sub.length = 2 * pp.p1.length + pp.rem.length := by
    have := hpp_perm.length_eq
    simp only [List.length_append] at this
    have := hpp_match.1
    omega
  have hlen1 : (pp.p1 ++ r0).length = (sub.length + 1) / 2 := by
    rw [List.length_append, hse_len1, htot_len]; omega
  have hlen2 : (pp.p2 ++ r1).length = sub.length / 2 := by
    rw [List.length_append, hse_len2, htot_len, ← hpp_match.1]; omega
  have hmult : ∀ u v : Fin n,
      edgeMultiplicity (subgraphEdges es (pp.p1 ++ r0)) u v ≤
        (edgeMultiplicity (subgraphEdges es sub) u v + 1) / 2 ∧
      edgeMultiplicity (subgraphEdges es (pp.p2 ++ r1)) u v ≤
        (edgeMultiplicity (subgraphEdges es sub) u v + 1) / 2 := by
    intro u v
    obtain ⟨hm1, hm2, hmr⟩ := hpp_mult u v
    have htot_r : edgeMultiplicity (subgraphEdges es r0) u v +
        edgeMultiplicity (subgraphEdges es r1) u v =
        edgeMultiplicity (subgraphEdges es pp.rem) u v := by
      rw [← edgeMultiplicity_append, ← subgraphEdges_append,
        edgeMultiplicity_perm (subgraphEdges_perm es hse_perm)]
    rw [subgraphEdges_append, edgeMultiplicity_append, subgraphEdges_append,
      edgeMultiplicity_append, hm1, hm2]
    omega
  have hmax_m1 : maxEdgeMultiplicity (subgraphEdges es (pp.p1 ++ r0)) ≤
      (maxEdgeMultiplicity (subgraphEdges es sub) + 1) / 2 := by
    rw [maxEdgeMultiplicity_le_iff]
    intro u v
    have h1 := (hmult u v).1
    have h2 := edgeMultiplicity_le_maxEdgeMultiplicity (subgraphEdges es sub) u v
    omega
  have hmax_m2 : maxEdgeMultiplicity (subgraphEdges es (pp.p2 ++ r1)) ≤
      (maxEdgeMultiplicity (subgraphEdges es sub) + 1) / 2 := by
    rw [maxEdgeMultiplicity_le_iff]
    intro u v
    have h1 := (hmult u v).2
    have h2 := edgeMultiplicity_le_maxEdgeMultiplicity (subgraphEdges es sub) u v
    omega
  have hdeg_gen : ∀ v : Fin n,
      (multiDegree (subgraphEdges es sub) v = 0 →
        multiDegree (subgraphEdges es (pp.p1 ++ r0)) v = 0 ∧
        multiDegree (subgraphEdges es (pp.p2 ++ r1)) v = 0) ∧
      (Odd (multiDegree (subgraphEdges es sub) v) →
        multiDegree (subgraphEdges es (pp.p1 ++ r0)) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
        multiDegree (subgraphEdges es (pp.p2 ++ r1)) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2) ∧
      (0 < multiDegree (subgraphEdges es sub) v →
        multiDegree (subgraphEdges es (pp.p1 ++ r0)) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1 ∧
        multiDegree (subgraphEdges es (pp.p2 ++ r1)) v ≤ multiDegree (subgraphEdges es sub) v / 2 + 1) := by
    intro v
    have heq_p := hpp_match.multiDegree_eq v
    have htot_d : multiDegree (subgraphEdges es sub) v =
        2 * multiDegree (subgraphEdges es pp.p1) v + multiDegree (subgraphEdges es pp.rem) v := by
      have h := multiDegree_perm (subgraphEdges_perm es hpp_perm) v
      rw [subgraphEdges_append, subgraphEdges_append, multiDegree_append, multiDegree_append, heq_p] at h
      omega
    obtain ⟨hr0, hrodd, hrpos⟩ := hse_deg v
    rw [subgraphEdges_append, multiDegree_append, subgraphEdges_append, multiDegree_append, ← heq_p]
    refine ⟨fun hz => ?_, fun hodd => ?_, fun hpos => ?_⟩
    · have h1 : multiDegree (subgraphEdges es pp.p1) v = 0 := by omega
      have h2 : multiDegree (subgraphEdges es pp.rem) v = 0 := by omega
      obtain ⟨ha, hb⟩ := hr0 h2
      omega
    · have hro : Odd (multiDegree (subgraphEdges es pp.rem) v) := by
        obtain ⟨k, hk⟩ := hodd
        exact ⟨k - multiDegree (subgraphEdges es pp.p1) v, by omega⟩
      obtain ⟨ha, hb⟩ := hrodd hro
      omega
    · by_cases hrz : multiDegree (subgraphEdges es pp.rem) v = 0
      · obtain ⟨ha, hb⟩ := hr0 hrz
        omega
      · obtain ⟨ha, hb⟩ := hrpos (Nat.pos_of_ne_zero hrz)
        omega
  have hmax_d1 : multiMaxDegree (subgraphEdges es (pp.p1 ++ r0)) ≤
      (if multiMaxDegree (subgraphEdges es sub) = 0 then 0
       else multiMaxDegree (subgraphEdges es sub) / 2 + 1) := by
    rw [multiMaxDegree_le_iff]
    intro v
    have hv := multiDegree_le_multiMaxDegree (subgraphEdges es sub) v
    by_cases h0 : multiDegree (subgraphEdges es sub) v = 0
    · rw [(hdeg_gen v).1 h0 |>.1]; exact Nat.zero_le _
    · have hpos : 0 < multiDegree (subgraphEdges es sub) v := Nat.pos_of_ne_zero h0
      have hΔ : multiMaxDegree (subgraphEdges es sub) ≠ 0 := by omega
      simp only [hΔ, ↓reduceIte]
      have h1 := ((hdeg_gen v).2.2 hpos).1
      omega
  have hmax_d2 : multiMaxDegree (subgraphEdges es (pp.p2 ++ r1)) ≤
      (if multiMaxDegree (subgraphEdges es sub) = 0 then 0
       else multiMaxDegree (subgraphEdges es sub) / 2 + 1) := by
    rw [multiMaxDegree_le_iff]
    intro v
    have hv := multiDegree_le_multiMaxDegree (subgraphEdges es sub) v
    by_cases h0 : multiDegree (subgraphEdges es sub) v = 0
    · rw [(hdeg_gen v).1 h0 |>.2]; exact Nat.zero_le _
    · have hpos : 0 < multiDegree (subgraphEdges es sub) v := Nat.pos_of_ne_zero h0
      have hΔ : multiMaxDegree (subgraphEdges es sub) ≠ 0 := by omega
      simp only [hΔ, ↓reduceIte]
      have h1 := ((hdeg_gen v).2.2 hpos).2
      omega
  refine ⟨hperm, hlen1, hlen2, hmult, hmax_m1, hmax_m2, hdeg_gen, hmax_d1, hmax_d2, fun hbip => ?_⟩
  have hbip_rem : IsBipartiteEdges (subgraphEdges es pp.rem) := by
    obtain ⟨side, hside⟩ := hbip
    refine ⟨side, fun e he => hside e ?_⟩
    exact (subgraphEdges_perm es hpp_perm).subset (by rw [subgraphEdges_append]; exact List.mem_append_right _ he)
  have hdeg_b : ∀ v : Fin n,
      multiDegree (subgraphEdges es (pp.p1 ++ r0)) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 ∧
      multiDegree (subgraphEdges es (pp.p2 ++ r1)) v ≤ (multiDegree (subgraphEdges es sub) v + 1) / 2 := by
    intro v
    have heq_p := hpp_match.multiDegree_eq v
    have htot_d : multiDegree (subgraphEdges es sub) v =
        2 * multiDegree (subgraphEdges es pp.p1) v + multiDegree (subgraphEdges es pp.rem) v := by
      have h := multiDegree_perm (subgraphEdges_perm es hpp_perm) v
      rw [subgraphEdges_append, subgraphEdges_append, multiDegree_append, multiDegree_append, heq_p] at h
      omega
    obtain ⟨ha, hb⟩ := hse_bip hbip_rem v
    rw [subgraphEdges_append, multiDegree_append, subgraphEdges_append, multiDegree_append, ← heq_p]
    omega
  refine ⟨hdeg_b, ?_, ?_⟩
  · rw [multiMaxDegree_le_iff]
    intro v
    have h1 := (hdeg_b v).1
    have h2 := multiDegree_le_multiMaxDegree (subgraphEdges es sub) v
    omega
  · rw [multiMaxDegree_le_iff]
    intro v
    have h1 := (hdeg_b v).2
    have h2 := multiDegree_le_multiMaxDegree (subgraphEdges es sub) v
    omega

end Vizing
