module

public import Vizing.Graph.EulerModel
public import Vizing.Graph.HierholzerProg
public import Vizing.Prob.OracleGlue
public import WordRAM.Std.Array

/-!
# WordRAM Stage B assembly (`eulerWalkActive`, `eulerWalkAllProg`, `simpleEulerPartition`)

This file implements and verifies:
- `eulerWalkActive`: runs `hierholzerTour` from each `u ∈ active[0 .. actLen - 1]` (if
  `head[u] ≠ 0`), matching the active-vertex loop of `eulerWalkAll` in amortized `O(r + 1)` time.
- `eulerWalkAllProg`: runs `hierholzerTour` from dummy vertex `n` (if `head[n] ≠ 0`) and then
  calls `eulerWalkActive`, matching `eulerWalkAll` in `O(r + 1)` time and restoring `head`,
  `vStack`, and `eStack` to all zeros.
- `simpleEulerPartition`: executes Stage B (`incBuild` → `eulerAddDummies` → `eulerWalkAllProg` →
  clearing `deg`, `active`, `next`, `dummyEnd`, `used`, `info`, `state`), matching
  `simpleEulerModel` in `O(r + 1)` time with no `n` term and all scratch arrays restored to zero.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Lightweight prefix invariant for `eulerWalkAll` -/

/-- Step lemma for `BetweenToursInv` + `(part0, part1, parity)` balance across one `eulerTourStep`. -/
theorem eulerTourStep_prog_inv {n r : ℕ} {E : List (ℕ × ℕ)} {next : List ℕ}
    (hG : EvenGraph (n + 1) E next)
    {st : EulerWalkState} {prevUsed : List ℕ}
    (hbt : BetweenToursInv (n + 1) E next st.head st.used prevUsed)
    (hperm : (st.part0 ++ st.part1).Perm (prevUsed.filter (· < r)))
    (hbal : st.part0.length = if st.parity then st.part1.length + 1 else st.part1.length)
    {s : ℕ} (hs : s < n + 1) :
    let st' := eulerTourStep E next r (4 * E.length + 1) st s
    ∃ prevUsed',
      BetweenToursInv (n + 1) E next st'.head st'.used prevUsed' ∧
      (st'.part0 ++ st'.part1).Perm (prevUsed'.filter (· < r)) ∧
      st'.part0.length = (if st'.parity then st'.part1.length + 1 else st'.part1.length) ∧
      st'.head.getD s 0 = 0 ∧
      remChainSum (n + 1) E.length st'.head next ≤ remChainSum (n + 1) E.length st.head next := by
  dsimp only [eulerTourStep]
  by_cases h0 : st.head.getD s 0 = 0
  · rw [ite_eq_left_iff.2 fun h => absurd h0 h]
    exact ⟨prevUsed, hbt, hperm, hbal, h0, le_rfl⟩
  · rw [ite_eq_right_iff.2 fun h => absurd h h0]
    have hrem := remChainSum_le_of_sub hbt.head_sub hG.next_dec hbt.head_le
    have htour := hierRun_tour_spec hG hbt hs
      (by omega : 1 + 2 * remChainSum (n + 1) E.length st.head next ≤ 4 * E.length + 1)
    set hst := hierRun E next (4 * E.length + 1) ⟨st.head, st.used, [(s, 0)], []⟩
    obtain ⟨_, _, _, hs0, _, _, hbt'⟩ := htour
    have hinit : HierInv (n + 1) E next prevUsed s ⟨st.head, st.used, [(s, 0)], []⟩ :=
      ⟨hbt.head_len, hbt.used_len, hbt.head_le, Or.inr ⟨rfl, rfl, hs⟩,
        ⟨s, hs, .nil s, fun h => by simp at h⟩,
        by simpa [stackEdges] using hbt.prev_nodup,
        by simpa [stackEdges] using hbt.prev_lt,
        fun e he => by simpa [stackEdges] using hbt.used_iff e he,
        hbt.head_sub, hbt.popped_used, hbt.prev_head_zero,
        fun _ h => by simp at h, fun h => by simp at h⟩
    have hrem_le : remChainSum (n + 1) E.length hst.head next ≤
        remChainSum (n + 1) E.length st.head next :=
      remChainSum_hierRun_le hG hbt.prev_even (4 * E.length + 1) _ hinit
    set sp := splitWalk r st.parity hst.out
    have hperm' : ((st.part0 ++ sp.1) ++ (st.part1 ++ sp.2.1)).Perm
        ((hst.out ++ prevUsed).filter (· < r)) := by
      have h1 : ((st.part0 ++ sp.1) ++ (st.part1 ++ sp.2.1)).Perm
          ((st.part0 ++ st.part1) ++ (sp.1 ++ sp.2.1)) := by
        have ha : (st.part0 ++ sp.1) ++ (st.part1 ++ sp.2.1) =
            st.part0 ++ ((sp.1 ++ st.part1) ++ sp.2.1) := by simp [List.append_assoc]
        have hb : (st.part0 ++ st.part1) ++ (sp.1 ++ sp.2.1) =
            st.part0 ++ ((st.part1 ++ sp.1) ++ sp.2.1) := by simp [List.append_assoc]
        rw [ha, hb]
        exact List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)
      have h2 : ((st.part0 ++ st.part1) ++ (sp.1 ++ sp.2.1)).Perm
          (prevUsed.filter (· < r) ++ hst.out.filter (· < r)) :=
        hperm.append (splitWalk_perm st.parity hst.out)
      exact (h1.trans h2).trans (by rw [List.filter_append]; exact List.perm_append_comm)
    have hbal' : (st.part0 ++ sp.1).length =
        if sp.2.2 then (st.part1 ++ sp.2.1).length + 1 else (st.part1 ++ sp.2.1).length := by
      simpa [List.length_append] using splitWalk_parity_bal (r := r) (w := hst.out) hbal
    exact ⟨hst.out ++ prevUsed, hbt', hperm', hbal', hs0, hrem_le⟩

/-- Prefix invariant along `ist.active.take i` in `eulerWalkAll`. -/
theorem eulerWalkAll_prefix_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    let fuel := 4 * E.length + 1
    let st0 : EulerWalkState := ⟨dst.head, List.replicate E.length 0, [], [], false⟩
    let st1 := eulerTourStep E dst.next sub.length fuel st0 n
    BetweenToursInv (n + 1) E dst.next dst.head (List.replicate E.length 0) [] ∧
    ∀ i ≤ ist.active.length,
      let sti := (ist.active.take i).foldl (eulerTourStep E dst.next sub.length fuel) st1
      ∃ prev,
        BetweenToursInv (n + 1) E dst.next sti.head sti.used prev ∧
        (sti.part0 ++ sti.part1).Perm (prev.filter (· < sub.length)) ∧
        sti.part0.length = (if sti.parity then sti.part1.length + 1 else sti.part1.length) ∧
        sti.head.getD n 0 = 0 ∧
        (∀ u ∈ ist.active.take i, sti.head.getD u 0 = 0) ∧
        (∀ v < n, v ∉ ist.active → sti.head.getD v 0 = 0) := by
  have hinc := incBuildRun_inv hsub (nextLen := 6 * sub.length) (by omega) sub.length le_rfl
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * sub.length) le_rfl
  have hG := augEdges_evenGraph hl hsub
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  set fuel := 4 * E.length + 1
  obtain ⟨hdinv, _, _, hd_mem, _, _⟩ := hda
  have hElen : E.length = sub.length + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub]
  have hbt0 : BetweenToursInv (n + 1) E dst.next dst.head (List.replicate E.length 0) [] := by
    refine ⟨hdinv.head_len, by simp, ?_, List.nodup_nil, by simp, fun _ _ => ⟨0, rfl⟩,
      fun e _ => by simp, ?_, ?_, by simp⟩
    · intro v hv; rw [hElen]; exact hdinv.head_le v (by omega)
    · intro v hv h hh; rw [hElen] at hh; rw [hdinv.chain_eq v (by omega)] at hh; exact hh
    · intro v hv h hb hnot; rw [hElen] at hnot; rw [hdinv.chain_eq v (by omega)] at hnot
      exact absurd hb hnot
  have hnot_act0 : ∀ v < n, v ∉ ist.active → dst.head.getD v 0 = 0 := by
    intro v hv hnot
    have hch := hdinv.chain_eq v (by omega)
    have hdeg0 : multiDegree (subgraphEdges es sub) ⟨v, hv⟩ = 0 := by
      rw [← incBuildRun_deg_eq hl hsub (nextLen := 6 * sub.length) (by omega)]
      have hh0 : ist.head.getD v 0 = 0 := by
        by_contra hne
        exact hnot ((hinc.active_mem_iff v hv).2 hne)
      rw [hinc.deg_eq v hv, ← hinc.chain_eq v hv, hh0, ppChain_zero_eq]
      rfl
    have hnot_d : v ∉ dst.dummyEnd := fun hmem => by
      have hodd := (hd_mem ⟨v, hv⟩).1 hmem
      rw [hdeg0] at hodd; exact Nat.not_odd_zero hodd
    have hbucket0 : augHalfBucket E v = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro h hh
      simp only [augHalfBucket, List.mem_reverse, List.mem_filter, List.mem_range,
        decide_eq_true_eq] at hh
      have hlt_e : h / 2 < E.length := by omega
      have h1 : augHalfEnd E h = v := hh.2
      unfold augHalfEnd at h1
      rw [List.getElem?_eq_getElem hlt_e] at h1
      by_cases hr : h / 2 < sub.length
      · have h2 : (E[h / 2]'hlt_e) =
            ((es[sub[h / 2]]'(hsub _ (List.getElem_mem hr))).1.val,
             (es[sub[h / 2]]'(hsub _ (List.getElem_mem hr))).2.val) := by
          rw [← List.getD_eq_getElem _ _ hlt_e]
          exact augEdges_getD_real hsub hr
        rw [h2] at h1
        have hmem_sg : es[sub[h / 2]]'(hsub _ (List.getElem_mem hr)) ∈ subgraphEdges es sub := by
          rw [← subgraphEdges_getElem hsub hr]
          exact List.getElem_mem (by rw [subgraphEdges_length hsub]; exact hr)
        have hpos : 0 < multiDegree (subgraphEdges es sub) ⟨v, hv⟩ := by
          unfold multiDegree
          rw [List.countP_pos_iff]
          refine ⟨es[sub[h / 2]]'(hsub _ (List.getElem_mem hr)), hmem_sg, ?_⟩
          simp only [decide_eq_true_eq, Fin.ext_iff]
          split_ifs at h1 <;> [exact Or.inl h1; exact Or.inr h1]
        omega
      · have h2 : (E[h / 2]'hlt_e) = (n, dst.dummyEnd[h / 2 - sub.length]'(by rw [hElen] at hlt_e; omega)) := by
          rw [← List.getD_eq_getElem _ _ hlt_e]
          exact augEdges_getD_dummy hsub (by omega) (by rw [hElen] at hlt_e; exact hlt_e)
        rw [h2] at h1
        dsimp only at h1
        split_ifs at h1
        · omega
        · exact hnot_d (h1 ▸ List.getElem_mem _)
    change ppChain dst.next (2 * (sub.length + dst.dummyEnd.length)) (dst.head.getD v 0) =
      augHalfBucket E v at hch
    rw [hbucket0] at hch
    by_contra hne
    obtain ⟨h, hh⟩ : ∃ h, dst.head.getD v 0 = h + 1 := ⟨dst.head.getD v 0 - 1, by omega⟩
    have hle : dst.head.getD v 0 ≤ 2 * (sub.length + dst.dummyEnd.length) := hdinv.head_le v (by omega)
    have hndec : ∀ j < 2 * (sub.length + dst.dummyEnd.length), dst.next.getD j 0 ≤ j :=
      fun j hj => hdinv.next_dec j hj
    rw [hh, ppChain_succ_eq (by omega) hndec] at hch
    exact List.cons_ne_nil _ _ hch
  refine ⟨hbt0, ?_⟩
  intro i hi
  induction i with
  | zero =>
    simp only [List.take_zero, List.foldl_nil]
    obtain ⟨prev1, hbt1, hperm1, hbal1, hn0, _⟩ :=
      eulerTourStep_prog_inv hG hbt0 (r := sub.length) (st := ⟨dst.head, List.replicate E.length 0, [], [], false⟩)
        (by simp) (by simp) (Nat.lt_succ_self n)
    refine ⟨prev1, hbt1, hperm1, hbal1, hn0, by simp, fun v hv hnot => ?_⟩
    exact eulerTourStep_head_zero hbt0.head_len (hnot_act0 v hv hnot)
  | succ i ih =>
    have hi' : i < ist.active.length := by omega
    obtain ⟨prev, hbt, hperm, hbal, hn0, hpre0, hnot0⟩ := ih (by omega)
    have htake : ist.active.take (i + 1) = ist.active.take i ++ [ist.active[i]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have hu_lt : ist.active[i] < n := hinc.active_lt _ (List.getElem_mem hi')
    obtain ⟨prev', hbt', hperm', hbal', hu0, _⟩ :=
      eulerTourStep_prog_inv hG hbt hperm hbal (by omega : ist.active[i] < n + 1)
    dsimp only
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    refine ⟨prev', hbt', hperm', hbal',
      eulerTourStep_head_zero hbt.head_len hn0, ?_,
      fun v hv hnot => eulerTourStep_head_zero hbt.head_len (hnot0 v hv hnot)⟩
    intro u hu
    rcases List.mem_append.1 hu with hu | hu
    · exact eulerTourStep_head_zero hbt.head_len (hpre0 u hu)
    · simp only [List.mem_singleton] at hu; subst hu; exact hu0

theorem eulerWalkAll_head_eq_replicate_zero {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    (eulerWalkAll n sub.length E dst.next dst.head ist.active).head = List.replicate (n + 1) 0 := by
  have ⟨_, hall⟩ := eulerWalkAll_prefix_inv hl hsub
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  obtain ⟨_, hbt, _, _, hn0, hact0, hnot0⟩ := hall ist.active.length le_rfl
  rw [List.take_length] at hbt hn0 hact0 hnot0
  unfold eulerWalkAll
  refine List.ext_getElem (by rw [hbt.head_len, List.length_replicate]) fun v hv _ => ?_
  rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ hv]
  rw [hbt.head_len] at hv
  by_cases hvn : v < n
  · by_cases hm : v ∈ ist.active
    · exact hact0 v hm
    · exact hnot0 v hvn hm
  · have hveq : v = n := by omega
    rw [hveq]; exact hn0

/-! ### Helper: `eulerWalkActive` (loop over active vertices) -/

/-- Run `hierholzerTour` from every active vertex `active[0 .. actLen - 1]` with `head[u] ≠ 0`. -/
wram_def eulerWalkActive (tourP : ℕ)
    (edges, sub, r, n, head, next, active, actLen, dummyEnd, used, vStack, eStack, out1, out2, state) {
  for i in 0 .. actLen {
    u := mem[active + i]
    hv := mem[head + u]
    if hv == 0 {
      skip
    } else {
      r1 := tourP(edges, sub, r, n, head, next, dummyEnd, used, vStack, eStack, out1, out2, state, u)
    }
  }
  return 0
}

/-- Specification of `eulerWalkActive`: starting from the post-dummy-tour state `st1`, runs the
active-vertex loop of `eulerWalkAll`, restoring `head`, `vStack`, and `eStack` to all zeros in
amortized `O(remChainSum st1.head + actLen + 1)` time. -/
def eulerWalkActiveSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ args =>
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    let st1 := eulerTourStep E dst.next sub.length (4 * E.length + 1)
      ⟨dst.head, List.replicate E.length 0, [], [], false⟩ n
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, sub.length, n, headP, nextP, actP, ist.active.length,
          dummyP, usedP, vStkP, eStkP, o1P, o2P, stP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        ist.active.length ≤ actCap ∧
        dst.dummyEnd.length ≤ dCap ∧
        E.length + 1 ≤ stkCap ∧
        (sub.length + 1) / 2 ≤ cap0 ∧
        sub.length / 2 ≤ cap1 ∧
        stkCap < 2 ^ w ∧ cap0 < 2 ^ w ∧ cap1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP st1.head *
      Assn.list nextP dst.next *
      Assn.list actP (padZeros ist.active actCap) *
      Assn.list dummyP (padZeros dst.dummyEnd dCap) *
      Assn.list usedP st1.used *
      Assn.list vStkP (List.replicate stkCap 0) *
      Assn.list eStkP (List.replicate stkCap 0) *
      Assn.list o1P (padZeros (st1.part0.map fun k => sub.getD k 0) cap0) *
      Assn.list o2P (padZeros (st1.part1.map fun k => sub.getD k 0) cap1) *
      (stP ↦ st1.part0.length) * ((stP + 1) ↦ st1.part1.length) *
      ((stP + 2) ↦ if st1.parity then 1 else 0)
  post := fun ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ args r =>
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    let wst := eulerWalkAll n sub.length E dst.next dst.head ist.active
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, sub.length, n, headP, nextP, actP, ist.active.length,
          dummyP, usedP, vStkP, eStkP, o1P, o2P, stP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list nextP dst.next *
      Assn.list actP (padZeros ist.active actCap) *
      Assn.list dummyP (padZeros dst.dummyEnd dCap) *
      Assn.list usedP wst.used *
      Assn.list vStkP (List.replicate stkCap 0) *
      Assn.list eStkP (List.replicate stkCap 0) *
      Assn.list o1P (padZeros (wst.part0.map fun k => sub.getD k 0) cap0) *
      Assn.list o2P (padZeros (wst.part1.map fun k => sub.getD k 0) cap1) *
      (stP ↦ wst.part0.length) * ((stP + 1) ↦ wst.part1.length) *
      ((stP + 2) ↦ if wst.parity then 1 else 0)

/-- Amortized cost bound for `eulerWalkActive`. -/
def eulerWalkActiveCost {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : ℕ :=
  let ist := incBuildRun es sub (6 * sub.length) sub.length
  let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  let E := augEdges es sub dst.dummyEnd
  let st1 := eulerTourStep E dst.next sub.length (4 * E.length + 1)
    ⟨dst.head, List.replicate E.length 0, [], [], false⟩ n
  400 * remChainSum (n + 1) E.length st1.head dst.next + 440 * ist.active.length + 120

private theorem eulerWalkActive_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program} {f tourP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkActive tourP))
    (htour : OMeets (Oracle.priv isPriv) w p tourP
      (((hierholzerTourSpec w).withCost fun a _ => hierTourCost a).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((eulerWalkActiveSpec w).withCost fun x _ =>
        eulerWalkActiveCost x.2.1 x.2.2.1).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ with
    hl hsub hactCap hdCap hstkCap hcap0 hcap1 hstkW hc0W hc1W hw2
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  set fuel := 4 * E.length + 1
  set st0 : EulerWalkState := ⟨dst.head, List.replicate E.length 0, [], [], false⟩
  set st1 := eulerTourStep E dst.next sub.length fuel st0 n
  have hinc := incBuildRun_inv hsub (nextLen := 6 * sub.length) (by omega) sub.length le_rfl
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * sub.length) le_rfl
  have hG := augEdges_evenGraph hl hsub
  have ⟨_, hpref⟩ := eulerWalkAll_prefix_inv hl hsub
  have hElen : E.length = sub.length + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub]
  have hal_le : ist.active.length ≤ 2 * sub.length := hinc.active_len_le
  have hd_le : dst.dummyEnd.length ≤ ist.active.length := by
    have := (addDummiesRun_prefix_lens n sub.length ist.head ist.deg ist.next ist.active
      hinc.head_len ist.active.length le_rfl).2.2
    simpa [dst, addDummiesRun, List.take_length] using this
  have hnext_len : 2 * E.length ≤ dst.next.length := by
    rw [hda.1.next_len, hElen]; omega
  have hEW : E.length + 1 < 2 ^ w := by omega
  have hcost_eq : eulerWalkActiveCost es sub =
      400 * remChainSum (n + 1) E.length st1.head dst.next + 440 * ist.active.length + 120 := rfl
  sep_for (fun i (t : ℕ × ℕ × ℕ) =>
      let sti := (ist.active.take i).foldl (eulerTourStep E dst.next sub.length fuel) st1
      ⟨[eP, sP, sub.length, n, headP, nextP, actP, ist.active.length,
        dummyP, usedP, vStkP, eStkP, o1P, o2P, stP, i, t.1, t.2.1, t.2.2], (),
        i ≤ ist.active.length,
        400 * remChainSum (n + 1) E.length sti.head dst.next + 420 * (ist.active.length - i) + 20,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list headP sti.head,
         Assn.list nextP dst.next,
         Assn.list actP (padZeros ist.active actCap),
         Assn.list dummyP (padZeros dst.dummyEnd dCap),
         Assn.list usedP sti.used,
         Assn.list vStkP (List.replicate stkCap 0),
         Assn.list eStkP (List.replicate stkCap 0),
         Assn.list o1P (padZeros (sti.part0.map fun k => sub.getD k 0) cap0),
         Assn.list o2P (padZeros (sti.part1.map fun k => sub.getD k 0) cap1),
         stP ↦ sti.part0.length,
         (stP + 1) ↦ sti.part1.length,
         (stP + 2) ↦ if sti.parity then 1 else 0]⟩) with ⟨tu, thu, tr1⟩
  · -- Loop body: `i < ist.active.length`
    have hi : i < ist.active.length := hhi
    set sti := (ist.active.take i).foldl (eulerTourStep E dst.next sub.length fuel) st1
    obtain ⟨prev, hbt, hperm, hbal, _, _, _⟩ := hpref i (by omega)
    have hact_pad_len : (padZeros ist.active actCap).length = actCap := length_padZeros hactCap
    have hu_get : (padZeros ist.active actCap)[i]'(by wr_omega) = ist.active[i] := by
      simp only [padZeros, List.getElem_append_left hi]
    have hu_lt : ist.active[i] < n := hinc.active_lt _ (List.getElem_mem hi)
    have hhd_len : sti.head.length = n + 1 := hbt.head_len
    have hfold_succ : (ist.active.take (i + 1)).foldl (eulerTourStep E dst.next sub.length fuel) st1 =
        eulerTourStep E dst.next sub.length fuel sti ist.active[i] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi]
      simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl
    sep_step; sep_step; sep_step
    · -- `head[u] = 0`: skip
      have hu_eq : u = ist.active[i] := by rw [hu, hu_get]
      have hhd0 : sti.head.getD ist.active[i] 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hu_eq] using hhv.symm.trans hcond
      have hstep : eulerTourStep E dst.next sub.length fuel sti ist.active[i] = sti := by
        simp only [eulerTourStep, hhd0, ↓reduceIte]
      sep_run
      all_goals rw [hfold_succ, hstep]; try sep_entail
    · -- `head[u] ≠ 0`: call `hierholzerTour`
      have hu_eq : u = ist.active[i] := by rw [hu, hu_get]
      have hhd_ne : sti.head.getD ist.active[i] 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa [hu_eq] using hhv.symm.trans_ne hcond
      have hstep : eulerTourStep E dst.next sub.length fuel sti ist.active[i] =
          let hst := hierRun E dst.next fuel ⟨sti.head, sti.used, [(ist.active[i], 0)], []⟩
          let sp := splitWalk sub.length sti.parity hst.out
          { head := hst.head, used := hst.used, part0 := sti.part0 ++ sp.1,
            part1 := sti.part1 ++ sp.2.1, parity := sp.2.2 } := by
        simp only [eulerTourStep, hhd_ne, ↓reduceIte]
      have hrem_le : remChainSum (n + 1) E.length
          (hierRun E dst.next fuel ⟨sti.head, sti.used, [(ist.active[i], 0)], []⟩).head dst.next ≤
          remChainSum (n + 1) E.length sti.head dst.next := by
        have ⟨_, _, _, _, _, hle⟩ :=
          eulerTourStep_prog_inv hG hbt hperm hbal (by omega : ist.active[i] < n + 1)
        rw [hstep] at hle
        exact hle
      sep_step from (⟨n, es, sub, dst.dummyEnd, dst.next, sti.head, sti.used, prev,
        sti.part0, sti.part1, sti.parity, dCap, stkCap, cap0, cap1, ist.active[i]⟩ : HierTourArg)
      · rw [hfold_succ, hstep]; rfl
      · rw [hfold_succ, hstep]; rfl
      · rw [hfold_succ, hstep]; rfl
      · rw [hfold_succ, hstep]; rfl
      · rw [hfold_succ, hstep]
        dsimp only [hierTourEnd, hierTourCost, E, fuel, sti, st1, st0] at hrem_le ⊢
        sep_entail
        rw [mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by wr_omega))
  · -- Loop exit: `i = ist.active.length`
    have hhd_fin : ((ist.active.take ist.active.length).foldl
        (eulerTourStep E dst.next sub.length fuel) st1).head = List.replicate (n + 1) 0 := by
      rw [List.take_length]
      exact eulerWalkAll_head_eq_replicate_zero hl hsub
    have hwalk_eq : (ist.active.take ist.active.length).foldl
        (eulerTourStep E dst.next sub.length fuel) st1 =
        eulerWalkAll n sub.length E dst.next dst.head ist.active := by
      rw [List.take_length]; rfl
    sep_apply (congrArg (Assn.list headP) hhd_fin)
    rw [hwalk_eq]
    sep_run
  · -- Initial state of `for`
    simp only [List.take_zero, List.foldl_nil, Nat.sub_zero]
    rw [hcost_eq]
    dsimp only [st1, st0, E, fuel]
    sep_entail
    rw [mul_comm]; exact Assn.mul_le_mul_gc (Assn.noDebt_credits (by wr_omega))

theorem eulerWalkActive_meetsPriv {w : ℕ} {p : Program} {f tourP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkActive tourP))
    (htour : MeetsPriv w p tourP ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a)) :
    MeetsPriv w p f
      ((eulerWalkActiveSpec w).withCost fun x _ => eulerWalkActiveCost x.2.1 x.2.2.1) :=
  fun isPriv => eulerWalkActive_omeets isPriv hp (htour isPriv)

theorem eulerWalkActive_meets {w : ℕ} {p : Program} {f tourP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkActive tourP))
    (htour : Meets w p tourP ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a)) :
    Meets w p f ((eulerWalkActiveSpec w).withCost fun x _ => eulerWalkActiveCost x.2.1 x.2.2.1) :=
  meets_iff_omeets_none.mpr <|
    eulerWalkActive_omeets (fun _ => false) hp (meets_iff_omeets_none.mp htour)

/-! ### `eulerWalkAllProg` -/

/-- Run `hierholzerTour` from dummy vertex `n` (if `head[n] ≠ 0`) and then call `eulerWalkActive`. -/
wram_def eulerWalkAllProg (tourP activeP : ℕ)
    (edges, sub, r, n, head, next, active, actLen, dummyEnd, used, vStack, eStack, out1, out2, state) {
  hn := mem[head + n]
  if hn == 0 {
    skip
  } else {
    r0 := tourP(edges, sub, r, n, head, next, dummyEnd, used, vStack, eStack, out1, out2, state, n)
  }
  r1 := activeP(edges, sub, r, n, head, next, active, actLen, dummyEnd, used, vStack, eStack, out1, out2, state)
  return 0
}

/-- Specification of `eulerWalkAllProg`: matches `eulerWalkAll` in `O(sub.length + 1)` time,
restoring `head`, `vStack`, and `eStack` to all zeros. -/
def eulerWalkAllSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ args =>
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, sub.length, n, headP, nextP, actP, ist.active.length,
          dummyP, usedP, vStkP, eStkP, o1P, o2P, stP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        ist.active.length ≤ actCap ∧
        dst.dummyEnd.length ≤ dCap ∧
        E.length + 1 ≤ stkCap ∧
        (sub.length + 1) / 2 ≤ cap0 ∧
        sub.length / 2 ≤ cap1 ∧
        stkCap < 2 ^ w ∧ cap0 < 2 ^ w ∧ cap1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP dst.head *
      Assn.list nextP dst.next *
      Assn.list actP (padZeros ist.active actCap) *
      Assn.list dummyP (padZeros dst.dummyEnd dCap) *
      Assn.list usedP (List.replicate E.length 0) *
      Assn.list vStkP (List.replicate stkCap 0) *
      Assn.list eStkP (List.replicate stkCap 0) *
      Assn.list o1P (List.replicate cap0 0) *
      Assn.list o2P (List.replicate cap1 0) *
      (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0)
  post := fun ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ args r =>
    let ist := incBuildRun es sub (6 * sub.length) sub.length
    let dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
    let E := augEdges es sub dst.dummyEnd
    let wst := eulerWalkAll n sub.length E dst.next dst.head ist.active
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, sub.length, n, headP, nextP, actP, ist.active.length,
          dummyP, usedP, vStkP, eStkP, o1P, o2P, stP] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list nextP dst.next *
      Assn.list actP (padZeros ist.active actCap) *
      Assn.list dummyP (padZeros dst.dummyEnd dCap) *
      Assn.list usedP wst.used *
      Assn.list vStkP (List.replicate stkCap 0) *
      Assn.list eStkP (List.replicate stkCap 0) *
      Assn.list o1P (padZeros (wst.part0.map fun k => sub.getD k 0) cap0) *
      Assn.list o2P (padZeros (wst.part1.map fun k => sub.getD k 0) cap1) *
      (stP ↦ wst.part0.length) * ((stP + 1) ↦ wst.part1.length) *
      ((stP + 2) ↦ if wst.parity then 1 else 0)

/-- Explicit linear cost bound for `eulerWalkAllProg` (`O(r + 1)`, no `n` term). -/
def eulerWalkAllCost (r : ℕ) : ℕ := 3500 * r + 600

private theorem eulerWalkAllProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program} {f tourP activeP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkAllProg tourP activeP))
    (htour : OMeets (Oracle.priv isPriv) w p tourP
      (((hierholzerTourSpec w).withCost fun a _ => hierTourCost a).toOSpec Unit))
    (hact : OMeets (Oracle.priv isPriv) w p activeP
      (((eulerWalkActiveSpec w).withCost fun x _ =>
        eulerWalkActiveCost x.2.1 x.2.2.1).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((eulerWalkAllSpec w).withCost fun x _ => eulerWalkAllCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ with
    hl hsub hactCap hdCap hstkCap hcap0 hcap1 hstkW hc0W hc1W hw2
  set ist := incBuildRun es sub (6 * sub.length) sub.length
  set dst := addDummiesRun n sub.length ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  set fuel := 4 * E.length + 1
  set st0 : EulerWalkState := ⟨dst.head, List.replicate E.length 0, [], [], false⟩
  set st1 := eulerTourStep E dst.next sub.length fuel st0 n
  have hinc := incBuildRun_inv hsub (nextLen := 6 * sub.length) (by omega) sub.length le_rfl
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * sub.length) le_rfl
  have hG := augEdges_evenGraph hl hsub
  have ⟨hbt0, _⟩ := eulerWalkAll_prefix_inv hl hsub
  have hElen : E.length = sub.length + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub]
  have hal_le : ist.active.length ≤ 2 * sub.length := hinc.active_len_le
  have hd_le : dst.dummyEnd.length ≤ ist.active.length := by
    have := (addDummiesRun_prefix_lens n sub.length ist.head ist.deg ist.next ist.active
      hinc.head_len ist.active.length le_rfl).2.2
    simpa [dst, addDummiesRun, List.take_length] using this
  have hnext_len : 2 * E.length ≤ dst.next.length := by
    rw [hda.1.next_len, hElen]; omega
  have hR0_le : remChainSum (n + 1) E.length dst.head dst.next ≤ 2 * E.length :=
    remChainSum_le_of_sub hbt0.head_sub hG.next_dec hbt0.head_le
  have hEW : E.length + 1 < 2 ^ w := by omega
  have hhd0_len : dst.head.length = n + 1 := hbt0.head_len
  have hcost_eq : eulerWalkAllCost sub.length = 3500 * sub.length + 600 := rfl
  have hact_cost : eulerWalkActiveCost es sub =
      400 * remChainSum (n + 1) E.length st1.head dst.next + 440 * ist.active.length + 120 := rfl
  sep_apply (congrArg (Assn.list o1P) (padZeros_nil cap0)).symm
  sep_apply (congrArg (Assn.list o2P) (padZeros_nil cap1)).symm
  sep_step; sep_step
  · -- `dst.head[n] = 0`: skip tour from `n`, call `eulerWalkActive`
    have hhd0 : dst.head.getD n 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hhn.symm.trans hcond
    have hst1_eq : st1 = st0 := by simp only [st1, eulerTourStep, st0, hhd0, ↓reduceIte]
    sep_step
    have hhd_r : dst.head = st1.head := by rw [hst1_eq]
    have hus_r : List.replicate E.length 0 = st1.used := by rw [hst1_eq]
    have ho1_r : padZeros [] cap0 = padZeros (st1.part0.map fun k => sub.getD k 0) cap0 := by
      rw [hst1_eq]; rfl
    have ho2_r : padZeros [] cap1 = padZeros (st1.part1.map fun k => sub.getD k 0) cap1 := by
      rw [hst1_eq]; rfl
    have hs0_r : (0 : ℕ) = st1.part0.length := by rw [hst1_eq]; rfl
    have hs1_r : (0 : ℕ) = st1.part1.length := by rw [hst1_eq]; rfl
    have hs2_r : (0 : ℕ) = (if st1.parity then 1 else 0) := by rw [hst1_eq]; rfl
    sep_apply (congrArg (Assn.list headP) hhd_r)
    sep_apply (congrArg (Assn.list usedP) hus_r)
    sep_apply (congrArg (Assn.list o1P) ho1_r)
    sep_apply (congrArg (Assn.list o2P) ho2_r)
    sep_apply (congrArg (fun v => stP ↦ v) hs0_r)
    sep_apply (congrArg (fun v => (stP + 1) ↦ v) hs1_r)
    sep_apply (congrArg (fun v => (stP + 2) ↦ v) hs2_r)
    sep_step from (⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ :
      Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    sep_run
    rw [hact_cost, hst1_eq]; dsimp only [st0, E] at hR0_le hElen ⊢; wr_omega
  · -- `dst.head[n] ≠ 0`: run tour from `n`, then call `eulerWalkActive`
    have hhd_ne : dst.head.getD n 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hhn.symm.trans_ne hcond
    have hst1_eq : st1 =
        let hst := hierRun E dst.next fuel ⟨dst.head, List.replicate E.length 0, [(n, 0)], []⟩
        let sp := splitWalk sub.length false hst.out
        { head := hst.head, used := hst.used, part0 := sp.1, part1 := sp.2.1, parity := sp.2.2 } := by
      simp only [st1, eulerTourStep, st0, hhd_ne, ↓reduceIte, List.nil_append]
    have hrem_le1 : remChainSum (n + 1) E.length st1.head dst.next ≤
        remChainSum (n + 1) E.length dst.head dst.next := by
      have ⟨_, _, _, _, _, hle⟩ :=
        eulerTourStep_prog_inv hG hbt0 (r := sub.length) (st := st0)
          (by simp [st0]) (by simp [st0]) (Nat.lt_succ_self n)
      exact hle
    have hzero_len : (0 : ℕ) = ([] : List ℕ).length := rfl
    have hzero_par : (0 : ℕ) = (if false then 1 else 0) := rfl
    sep_apply (congrArg (fun v => stP ↦ v) hzero_len)
    sep_apply (congrArg (fun v => (stP + 1) ↦ v) hzero_len)
    sep_apply (congrArg (fun v => (stP + 2) ↦ v) hzero_par)
    sep_step from (⟨n, es, sub, dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [],
      [], [], false, dCap, stkCap, cap0, cap1, n⟩ : HierTourArg)
    have hhd_r : (hierTourEnd ⟨n, es, sub, dst.dummyEnd, dst.next, dst.head,
        List.replicate E.length 0, [], [], [], false, dCap, stkCap, cap0, cap1, n⟩).head =
        st1.head := by rw [hst1_eq]; rfl
    have hus_r : (hierTourEnd ⟨n, es, sub, dst.dummyEnd, dst.next, dst.head,
        List.replicate E.length 0, [], [], [], false, dCap, stkCap, cap0, cap1, n⟩).used =
        st1.used := by rw [hst1_eq]; rfl
    have ho1_r : padZeros (([] ++ (splitWalk sub.length false (hierTourEnd ⟨n, es, sub,
        dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [], [], [], false,
        dCap, stkCap, cap0, cap1, n⟩).out).1).map fun k => sub.getD k 0) cap0 =
        padZeros (st1.part0.map fun k => sub.getD k 0) cap0 := by rw [hst1_eq]; rfl
    have ho2_r : padZeros (([] ++ (splitWalk sub.length false (hierTourEnd ⟨n, es, sub,
        dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [], [], [], false,
        dCap, stkCap, cap0, cap1, n⟩).out).2.1).map fun k => sub.getD k 0) cap1 =
        padZeros (st1.part1.map fun k => sub.getD k 0) cap1 := by rw [hst1_eq]; rfl
    have hs0_r : ([] ++ (splitWalk sub.length false (hierTourEnd ⟨n, es, sub,
        dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [], [], [], false,
        dCap, stkCap, cap0, cap1, n⟩).out).1).length = st1.part0.length := by rw [hst1_eq]; rfl
    have hs1_r : ([] ++ (splitWalk sub.length false (hierTourEnd ⟨n, es, sub,
        dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [], [], [], false,
        dCap, stkCap, cap0, cap1, n⟩).out).2.1).length = st1.part1.length := by rw [hst1_eq]; rfl
    have hs2_r : (if (splitWalk sub.length false (hierTourEnd ⟨n, es, sub,
        dst.dummyEnd, dst.next, dst.head, List.replicate E.length 0, [], [], [], false,
        dCap, stkCap, cap0, cap1, n⟩).out).2.2 then 1 else 0) =
        (if st1.parity then 1 else 0) := by rw [hst1_eq]; rfl
    sep_apply (congrArg (Assn.list headP) hhd_r)
    sep_apply (congrArg (Assn.list usedP) hus_r)
    sep_apply (congrArg (Assn.list o1P) ho1_r)
    sep_apply (congrArg (Assn.list o2P) ho2_r)
    sep_apply (congrArg (fun v => stP ↦ v) hs0_r)
    sep_apply (congrArg (fun v => (stP + 1) ↦ v) hs1_r)
    sep_apply (congrArg (fun v => (stP + 2) ↦ v) hs2_r)
    sep_step from (⟨n, es, sub, actCap, dCap, stkCap, cap0, cap1⟩ :
      Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
    sep_run
    rw [hact_cost, hcost_eq, hst1_eq]
    rw [hst1_eq] at hrem_le1
    dsimp only [hierTourCost, hierTourEnd, E, fuel] at hR0_le hElen hrem_le1 ⊢
    wr_omega

theorem eulerWalkAllProg_meetsPriv {w : ℕ} {p : Program} {f tourP activeP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkAllProg tourP activeP))
    (htour : MeetsPriv w p tourP ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a))
    (hact : MeetsPriv w p activeP ((eulerWalkActiveSpec w).withCost fun x _ =>
      eulerWalkActiveCost x.2.1 x.2.2.1)) :
    MeetsPriv w p f ((eulerWalkAllSpec w).withCost fun x _ => eulerWalkAllCost x.2.2.1.length) :=
  fun isPriv => eulerWalkAllProg_omeets isPriv hp (htour isPriv) (hact isPriv)

theorem eulerWalkAllProg_meets {w : ℕ} {p : Program} {f tourP activeP : ℕ}
    (hp : p.procs[f]? = some (eulerWalkAllProg tourP activeP))
    (htour : Meets w p tourP ((hierholzerTourSpec w).withCost fun a _ => hierTourCost a))
    (hact : Meets w p activeP ((eulerWalkActiveSpec w).withCost fun x _ =>
      eulerWalkActiveCost x.2.1 x.2.2.1)) :
    Meets w p f ((eulerWalkAllSpec w).withCost fun x _ => eulerWalkAllCost x.2.2.1.length) :=
  meets_iff_omeets_none.mpr <|
    eulerWalkAllProg_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp htour) (meets_iff_omeets_none.mp hact)

/-! ### Complete Stage B procedure: `simpleEulerPartition` -/

/-- Complete Stage B WordRAM procedure: builds forward-star incidence lists, augments with dummy
vertex `n`, runs `eulerWalkAllProg`, and restores every scratch array (`head`, `deg`, `next`,
`active`, `dummyEnd`, `used`, `vStack`, `eStack`, `info`, `state`) to all zeros in `O(r + 1)` time. -/
wram_def simpleEulerPartition (incBuildP addDummyP walkAllP clearVertsP fillP : ℕ)
    (edges, sub, r, n, head, deg, next, active, dummyEnd, used, vStack, eStack, out1, out2, info, state) {
  al := incBuildP(edges, sub, r, head, deg, next, active, info)
  d := addDummyP(n, r, head, deg, next, active, al, dummyEnd)
  r0 := walkAllP(edges, sub, r, n, head, next, active, al, dummyEnd, used, vStack, eStack, out1, out2, state)
  r1 := clearVertsP(head, deg, active, al)
  r2 := r + r
  r3 := fillP(next, r2 + r2 + r2, 0)
  r4 := fillP(dummyEnd, r2, 0)
  r5 := fillP(used, r + r2, 0)
  mem[info] := 0
  mem[info + 1] := 0
  mem[state] := 0
  mem[state + 1] := 0
  mem[state + 2] := 0
  return 0
}

/-- Specification of `simpleEulerPartition`: implements `simpleEulerModel es sub` in
`O(sub.length + 1)` time with no `n` term, restoring all scratch and vertex-indexed arrays
to all zeros. -/
def simpleEulerSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, cap0, cap1⟩ args =>
    let r := sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (infoP : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, r, n, headP, degP, nextP, actP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, infoP, stP] ∧
        IsLoopless es ∧
        (∀ x ∈ sub, x < es.length) ∧
        (r + 1) / 2 ≤ cap0 ∧ r / 2 ≤ cap1 ∧
        6 * r + 2 < 2 ^ w ∧ cap0 < 2 ^ w ∧ cap1 < 2 ^ w ∧ 2 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list nextP (List.replicate (6 * r) 0) *
      Assn.list actP (List.replicate (2 * r) 0) *
      Assn.list dummyP (List.replicate (2 * r) 0) *
      Assn.list usedP (List.replicate (3 * r) 0) *
      Assn.list vStkP (List.replicate (3 * r + 1) 0) *
      Assn.list eStkP (List.replicate (3 * r + 1) 0) *
      Assn.list o1P (List.replicate cap0 0) *
      Assn.list o2P (List.replicate cap1 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0) *
      (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0)
  post := fun ⟨n, es, sub, cap0, cap1⟩ args res =>
    let r := sub.length
    let (sub₁, sub₂) := simpleEulerModel es sub
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (dummyP : ℕ)
      (usedP : ℕ) (vStkP : ℕ) (eStkP : ℕ) (o1P : ℕ) (o2P : ℕ) (infoP : ℕ) (stP : ℕ),
      ⌜args = [eP, sP, r, n, headP, degP, nextP, actP, dummyP, usedP,
          vStkP, eStkP, o1P, o2P, infoP, stP] ∧ res = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list nextP (List.replicate (6 * r) 0) *
      Assn.list actP (List.replicate (2 * r) 0) *
      Assn.list dummyP (List.replicate (2 * r) 0) *
      Assn.list usedP (List.replicate (3 * r) 0) *
      Assn.list vStkP (List.replicate (3 * r + 1) 0) *
      Assn.list eStkP (List.replicate (3 * r + 1) 0) *
      Assn.list o1P (padZeros sub₁ cap0) *
      Assn.list o2P (padZeros sub₂ cap1) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0) *
      (stP ↦ 0) * ((stP + 1) ↦ 0) * ((stP + 2) ↦ 0)

/-- Explicit linear cost bound for `simpleEulerPartition` (`O(r + 1)`). -/
def simpleEulerCost (r : ℕ) : ℕ := 4500 * r + 900

private theorem simpleEulerPartition_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f incP dumP walkP clrP fillP : ℕ}
    (hp : p.procs[f]? = some (simpleEulerPartition incP dumP walkP clrP fillP))
    (hinc : OMeets (Oracle.priv isPriv) w p incP
      (((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length).toOSpec Unit))
    (hdum : OMeets (Oracle.priv isPriv) w p dumP
      (((eulerAddDummiesSpec w).withCost fun x _ =>
        eulerAddDummiesCost x.2.2.2.2.2.1.length).toOSpec Unit))
    (hwalk : OMeets (Oracle.priv isPriv) w p walkP
      (((eulerWalkAllSpec w).withCost fun x _ =>
        eulerWalkAllCost x.2.2.1.length).toOSpec Unit))
    (hclr : OMeets (Oracle.priv isPriv) w p clrP
      (((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, cap0, cap1⟩ with hl hsub hcap0 hcap1 h6r hc0W hc1W hw2
  set r := sub.length
  set ist := incBuildRun es sub (6 * r) r
  set dst := addDummiesRun n r ist.head ist.deg ist.next ist.active
  set E := augEdges es sub dst.dummyEnd
  set wst := eulerWalkAll n r E dst.next dst.head ist.active
  have hinc_inv := incBuildRun_inv hsub (nextLen := 6 * r) (by omega) r le_rfl
  have hdeg_zero : ∀ v < n, v ∉ ist.active → ist.deg[v]?.getD 0 = 0 := by
    intro v hv hnot
    have hh0 : ist.head.getD v 0 = 0 := by
      by_contra hne
      exact hnot ((hinc_inv.active_mem_iff v hv).2 hne)
    have hd := hinc_inv.deg_eq v hv
    rw [← hinc_inv.chain_eq v hv, hh0, ppChain_zero_eq] at hd
    exact hd
  have hda := addDummiesRun_inv hl hsub (nextLen := 6 * r) le_rfl
  have hElen : E.length = r + dst.dummyEnd.length := by
    simp [E, augEdges, subgraphEdges_length hsub, r]
  have hal_le : ist.active.length ≤ 2 * r := hinc_inv.active_len_le
  have hd_le : dst.dummyEnd.length ≤ ist.active.length := by
    have := (addDummiesRun_prefix_lens n r ist.head ist.deg ist.next ist.active
      hinc_inv.head_len ist.active.length le_rfl).2.2
    simpa [dst, addDummiesRun, List.take_length] using this
  have hEle3r : E.length ≤ 3 * r := by omega
  have hnext_len_eq : dst.next.length = 6 * r := hda.1.next_len
  have hpadD_len_eq : (padZeros dst.dummyEnd (2 * r)).length = 2 * r := length_padZeros (by omega)
  have hcost_eq : simpleEulerCost r = 4500 * r + 900 := rfl
  -- Split `head` of length `n + 1` into `head[0..n-1]` and `head[n]` for `incBuild`
  have hhead_split : List.replicate (n + 1) 0 = List.replicate n 0 ++ [0] := by
    rw [List.replicate_succ']
  sep_apply (congrArg (Assn.list headP) hhead_split)
  sep_apply (Assn.list_append headP (List.replicate n 0) [0]).le
  -- Call 1: `incBuild`
  sep_step from (⟨n, es, sub, 6 * r, 2 * r⟩ : Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ)
  -- Recombine `ist.head ++ [0]` for `eulerAddDummies`
  have hhead_len : ist.head.length = n := hinc_inv.head_len
  have hhead_recomb : Assn.list headP ist.head * Assn.list (headP + (List.replicate n 0).length) [0] ≤
      Assn.list headP (ist.head ++ [0]) := by
    rw [List.length_replicate, ← hhead_len]; exact (Assn.list_append headP ist.head [0]).ge
  sep_apply hhead_recomb
  -- Call 2: `eulerAddDummies`
  sep_step from (n, r, ist.head, ist.deg, ist.next, ist.active, 2 * r, 2 * r)
  -- Split `used` of length `3 * r` at `E.length` for `eulerWalkAllProg`
  have hused_split : List.replicate (3 * r) 0 =
      List.replicate E.length 0 ++ List.replicate (3 * r - E.length) 0 := by
    rw [← List.replicate_add]; congr 1; omega
  sep_apply (congrArg (Assn.list usedP) hused_split)
  sep_apply (Assn.list_append usedP (List.replicate E.length 0) (List.replicate (3 * r - E.length) 0)).le
  -- Call 3: `eulerWalkAllProg`
  sep_step from (⟨n, es, sub, 2 * r, 2 * r, 3 * r + 1, cap0, cap1⟩ :
    Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ)
  -- Split `head = replicate (n + 1) 0` for `incClearVerts`
  sep_apply (congrArg (Assn.list headP) hhead_split)
  sep_apply (Assn.list_append headP (List.replicate n 0) [0]).le
  -- Call 4: `incClearVerts` (clears `ist.deg` and `ist.active`, keeps `head[0..n-1]` all zero)
  sep_step from (List.replicate n 0, ist.deg, ist.active, 2 * r)
  -- Recombine `head` back to `List.replicate (n + 1) 0`
  have hhead_recomb2 : Assn.list headP (List.replicate n 0) * Assn.list (headP + (List.replicate n 0).length) [0] ≤
      Assn.list headP (List.replicate (n + 1) 0) := by
    rw [hhead_split]; exact (Assn.list_append headP (List.replicate n 0) [0]).ge
  sep_apply hhead_recomb2
  -- Recombine `used` back to length `3 * r`
  have hused_wst_len : wst.used.length = E.length := by
    have ⟨_, hpref⟩ := eulerWalkAll_prefix_inv hl hsub
    obtain ⟨_, hbt, _⟩ := hpref ist.active.length le_rfl
    rw [List.take_length] at hbt
    exact hbt.used_len
  have hused_recomb : Assn.list usedP wst.used *
      Assn.list (usedP + (List.replicate E.length 0).length) (List.replicate (3 * r - E.length) 0) ≤
      Assn.list usedP (wst.used ++ List.replicate (3 * r - E.length) 0) := by
    rw [List.length_replicate, ← hused_wst_len]; exact (Assn.list_append usedP wst.used _).ge
  sep_apply hused_recomb
  -- Step `r2 := r + r`
  sep_step
  -- Call 5, 6, 7: `fill` on `next` (`6 * r`), `dummyEnd` (`2 * r`), `used` (`3 * r`)
  have hused_tot_len : (wst.used ++ List.replicate (3 * r - E.length) 0).length = 3 * r := by
    rw [List.length_append, hused_wst_len, List.length_replicate]; omega
  sep_step from (dst.next, 0)
  sep_step from (padZeros dst.dummyEnd (2 * r), 0)
  sep_step from (wst.used ++ List.replicate (3 * r - E.length) 0, 0)
  -- Remaining stores to `info`, `state`, and `return 0`
  have hdeg_len : ist.deg.length = n := hinc_inv.deg_len
  have hsub1_eq : wst.part0.map (fun k => sub.getD k 0) = (simpleEulerModel es sub).1 := rfl
  have hsub2_eq : wst.part1.map (fun k => sub.getD k 0) = (simpleEulerModel es sub).2 := rfl
  sep_apply (congrArg (Assn.list degP) (congrArg (fun k => List.replicate k 0) hdeg_len))
  sep_apply (congrArg (Assn.list nextP) (congrArg (fun k => List.replicate k 0) hnext_len_eq))
  sep_apply (congrArg (Assn.list dummyP) (congrArg (fun k => List.replicate k 0) hpadD_len_eq))
  sep_apply (congrArg (Assn.list usedP) (congrArg (fun k => List.replicate k 0) hused_tot_len))
  sep_apply (congrArg (fun xs => Assn.list o1P (padZeros xs cap0)) hsub1_eq)
  sep_apply (congrArg (fun xs => Assn.list o2P (padZeros xs cap1)) hsub2_eq)
  sep_run
  -- Discharge any leftover pure side conditions from the calls
  all_goals
    first
    | exact hinc_inv.deg_len
    | (simp only [List.length_replicate]; exact hinc_inv.deg_len)
    | (rw [hinc_inv.next_len]; omega)
    | exact hinc_inv.active_lt
    | (simpa using hinc_inv.active_lt)
    | (intro v hv hnot; exact ⟨by simp, hdeg_zero v (by simpa using hv) hnot⟩)
    | (try simp only [hnext_len_eq, hpadD_len_eq, hused_tot_len,
         hcost_eq, incBuildCost, eulerAddDummiesCost, eulerWalkAllCost] at *;
       dsimp only [r, ist, dst, E] at *; wr_omega)

theorem simpleEulerPartition_meetsPriv {w : ℕ} {p : Program}
    {f incP dumP walkP clrP fillP : ℕ}
    (hp : p.procs[f]? = some (simpleEulerPartition incP dumP walkP clrP fillP))
    (hinc : MeetsPriv w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length))
    (hdum : MeetsPriv w p dumP ((eulerAddDummiesSpec w).withCost fun x _ =>
      eulerAddDummiesCost x.2.2.2.2.2.1.length))
    (hwalk : MeetsPriv w p walkP ((eulerWalkAllSpec w).withCost fun x _ =>
      eulerWalkAllCost x.2.2.1.length))
    (hclr : MeetsPriv w p clrP ((incClearVertsSpec w).withCost fun x _ =>
      45 * x.2.2.1.length + 15))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length) :=
  fun isPriv => simpleEulerPartition_omeets isPriv hp
    (hinc isPriv) (hdum isPriv) (hwalk isPriv) (hclr isPriv) (hfill isPriv)

theorem simpleEulerPartition_meets {w : ℕ} {p : Program}
    {f incP dumP walkP clrP fillP : ℕ}
    (hp : p.procs[f]? = some (simpleEulerPartition incP dumP walkP clrP fillP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length))
    (hdum : Meets w p dumP ((eulerAddDummiesSpec w).withCost fun x _ =>
      eulerAddDummiesCost x.2.2.2.2.2.1.length))
    (hwalk : Meets w p walkP ((eulerWalkAllSpec w).withCost fun x _ =>
      eulerWalkAllCost x.2.2.1.length))
    (hclr : Meets w p clrP ((incClearVertsSpec w).withCost fun x _ =>
      45 * x.2.2.1.length + 15))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length) :=
  meets_iff_omeets_none.mpr <|
    simpleEulerPartition_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hinc) (meets_iff_omeets_none.mp hdum)
      (meets_iff_omeets_none.mp hwalk) (meets_iff_omeets_none.mp hclr)
      (meets_iff_omeets_none.mp hfill)

theorem simpleEulerPartition_meetsPrivO {w : ℕ} {p : Program}
    {f incP dumP walkP clrP fillP : ℕ}
    (hp : p.procs[f]? = some (simpleEulerPartition incP dumP walkP clrP fillP))
    (hinc : MeetsPriv w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length))
    (hdum : p.procs[dumP]? = some eulerAddDummies)
    (hwalk : MeetsPriv w p walkP ((eulerWalkAllSpec w).withCost fun x _ =>
      eulerWalkAllCost x.2.2.1.length))
    (hclr : p.procs[clrP]? = some incClearVerts)
    (hfill : p.procs[fillP]? = some fill) :
    MeetsPrivO w p f (simpleEulerSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv
    (simpleEulerPartition_meetsPriv hp hinc (eulerAddDummies_meetsPriv hdum) hwalk
      (incClearVerts_meetsPriv hclr) (fill_meetsPriv hfill))
    ⟨4500, fun x => by simp only [simpleEulerCost]; wr_omega⟩

theorem simpleEulerPartition_meetsO {w : ℕ} {p : Program}
    {f incP dumP walkP clrP fillP : ℕ}
    (hp : p.procs[f]? = some (simpleEulerPartition incP dumP walkP clrP fillP))
    (hinc : Meets w p incP ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length))
    (hdum : p.procs[dumP]? = some eulerAddDummies)
    (hwalk : Meets w p walkP ((eulerWalkAllSpec w).withCost fun x _ =>
      eulerWalkAllCost x.2.2.1.length))
    (hclr : p.procs[clrP]? = some incClearVerts)
    (hfill : p.procs[fillP]? = some fill) :
    MeetsO w p f (simpleEulerSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsO.of_meets
    (simpleEulerPartition_meets hp hinc (eulerAddDummies_meets hdum) hwalk
      (incClearVerts_meets hclr) (fill_meets hfill))
    ⟨4500, fun x => by simp only [simpleEulerCost]; wr_omega⟩

end Vizing
