module

public import Vizing.Sec10Prog.SubgraphColor
public import Vizing.Graph.ParallelPairModel

/-!
# Multiplicity-counting bucket model for `subMaxMultProg`

Provides the pure list-level model (`multPass1Step`, `multPass1Run`, `multPass2Step`, `multPass2Run`,
`bucketMaxMult`) matching the two-pass bucket scan of `subMaxMultProg`, and proves that folding
`bucketMaxMult` over `(ppBucketRun es sub sub.length).active` yields
`maxEdgeMultiplicity (subgraphEdges es sub)`.
-/

@[expose] public section

namespace Vizing

/-- Every index in `ppChain next m p` is `< m` when `p ≤ m` and `next` is strictly decreasing. -/
theorem ppChain_mem_lt' {next : List ℕ} {m : ℕ} (hdec : ∀ j < m, next.getD j 0 ≤ j) :
    ∀ {f p k : ℕ}, p ≤ m → k ∈ ppChain next f p → k < m := by
  intro f
  induction f with
  | zero => intro p k _ hk; simp [ppChain] at hk
  | succ f ih =>
    intro p k hp hk
    cases p with
    | zero => simp [ppChain] at hk
    | succ q =>
      simp only [ppChain, List.mem_cons] at hk
      rcases hk with rfl | hrest
      · omega
      · exact ih (le_trans (hdec q (by omega)) (by omega)) hrest

/-- Pass 1 step on one edge position `k`: increment `cnt[subHi k]` and update running maximum. -/
def multPass1Step {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : List ℕ × ℕ) (k : ℕ) : List ℕ × ℕ :=
  let hi := subHi es sub k
  let c := st.1.getD hi 0 + 1
  (st.1.set hi c, max st.2 c)

/-- Pass 1 over a bucket list `b`. -/
def multPass1Run {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : List ℕ × ℕ) (b : List ℕ) : List ℕ × ℕ :=
  b.foldl (multPass1Step es sub) st

/-- Pass 2 step on one edge position `k`: clear `cnt[subHi k]` back to `0`. -/
def multPass2Step {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (cnt : List ℕ) (k : ℕ) : List ℕ :=
  cnt.set (subHi es sub k) 0

/-- Pass 2 over a bucket list `b`. -/
def multPass2Run {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (cnt : List ℕ) (b : List ℕ) : List ℕ :=
  b.foldl (multPass2Step es sub) cnt

theorem multPass1Run_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (st : List ℕ × ℕ) (b : List ℕ) {t : ℕ} (ht : t < b.length) :
    multPass1Run es sub st (b.take (t + 1)) =
      multPass1Step es sub (multPass1Run es sub st (b.take t)) b[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, multPass1Run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem multPass2Run_take_succ {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ)
    (cnt : List ℕ) (b : List ℕ) {t : ℕ} (ht : t < b.length) :
    multPass2Run es sub cnt (b.take (t + 1)) =
      multPass2Step es sub (multPass2Run es sub cnt (b.take t)) b[t] := by
  rw [List.take_add_one, List.getElem?_eq_getElem ht]
  simp only [Option.toList_some, multPass2Run, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem multPass1Run_inv {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) :
    ∀ (b : List ℕ) (cnt : List ℕ) (mx : ℕ),
      cnt.length = n →
      (∀ k ∈ b, k < sub.length) →
      let res := multPass1Run es sub (cnt, mx) b
      res.1.length = n ∧
      (∀ v < n, res.1.getD v 0 = cnt.getD v 0 + b.countP (fun k => decide (subHi es sub k = v))) ∧
      res.2 = max mx (List.foldr max 0 ((List.range n).map fun v =>
        if b.countP (fun k => decide (subHi es sub k = v)) = 0 then 0
        else cnt.getD v 0 + b.countP (fun k => decide (subHi es sub k = v)))) := by
  intro b
  induction b with
  | nil =>
    intro cnt mx hlen _
    refine ⟨hlen, fun v _ => by simp [multPass1Run], ?_⟩
    have hz : List.foldr max 0 ((List.range n).map fun _ => 0) = 0 := by
      rw [← Nat.le_zero, foldr_max_le_iff]
      intro x hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      exact le_rfl
    change mx = max mx (List.foldr max 0 ((List.range n).map fun _ => 0))
    rw [hz, Nat.max_zero]
  | cons k rest ih =>
    intro cnt mx hlen hb
    have hk : k < sub.length := hb k (List.mem_cons_self ..)
    have hrest : ∀ j ∈ rest, j < sub.length := fun j hj => hb j (List.mem_cons_of_mem _ hj)
    have hhi_lt : subHi es sub k < n := subHi_lt hsub hk
    set hi := subHi es sub k
    set c := cnt.getD hi 0 + 1
    have hih := ih (cnt.set hi c) (max mx c) (by simp [hlen]) hrest
    dsimp only [multPass1Run, List.foldl_cons, multPass1Step] at hih ⊢
    refine ⟨hih.1, ?_, ?_⟩
    · intro v hv
      rw [hih.2.1 v hv, List.countP_cons]
      by_cases hvi : hi = v
      · subst hvi
        rw [getD_set_self' (by omega)]
        simp only [hi, decide_true, ↓reduceIte, c]
        omega
      · rw [getD_set_ne' hvi]
        have hne : ¬ (subHi es sub k = v) := hvi
        simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    · rw [hih.2.2]
      let fFull (v : ℕ) : ℕ :=
        if (k :: rest).countP (fun j => decide (subHi es sub j = v)) = 0 then 0
        else cnt.getD v 0 + (k :: rest).countP (fun j => decide (subHi es sub j = v))
      let fRest (v : ℕ) : ℕ :=
        if rest.countP (fun j => decide (subHi es sub j = v)) = 0 then 0
        else (cnt.set hi c).getD v 0 + rest.countP (fun j => decide (subHi es sub j = v))
      change max (max mx c) (List.foldr max 0 ((List.range n).map fRest)) =
        max mx (List.foldr max 0 ((List.range n).map fFull))
      have hfFull_hi : fFull hi = c + rest.countP (fun j => decide (subHi es sub j = hi)) := by
        dsimp only [fFull]
        rw [List.countP_cons]
        simp only [hi, decide_true, ↓reduceIte, c]
        rw [ite_eq_right_iff.mpr (fun h => by omega)]
        omega
      apply Nat.le_antisymm
      · rw [max_le_iff, max_le_iff, foldr_max_le_iff]
        refine ⟨⟨le_max_left _ _, ?_⟩, ?_⟩
        · refine le_trans ?_ (le_max_right _ _)
          refine le_trans (by omega : c ≤ fFull hi) ?_
          exact le_foldr_max_of_mem (List.mem_map.mpr ⟨hi, List.mem_range.mpr hhi_lt, rfl⟩)
        · intro x hx
          obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hx
          have hv : v < n := List.mem_range.mp hv_mem
          refine le_trans ?_ (le_max_right _ _)
          refine le_trans ?_ (le_foldr_max_of_mem (List.mem_map.mpr ⟨v, hv_mem, rfl⟩))
          by_cases hr0 : rest.countP (fun j => decide (subHi es sub j = v)) = 0
          · simp only [fRest, hr0, ↓reduceIte, Nat.zero_le]
          · by_cases hvi : hi = v
            · subst hvi
              rw [hfFull_hi]
              dsimp only [fRest]
              rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), getD_set_self' (by omega)]
            · dsimp only [fRest, fFull]
              rw [List.countP_cons]
              have hne : ¬ (subHi es sub k = v) := hvi
              simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
                getD_set_ne' hvi, le_refl]
      · rw [max_le_iff, foldr_max_le_iff]
        refine ⟨le_trans (le_max_left _ _) (le_max_left _ _), ?_⟩
        intro x hx
        obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hx
        have hv : v < n := List.mem_range.mp hv_mem
        by_cases hvi : hi = v
        · subst hvi
          rw [hfFull_hi]
          by_cases hr0 : rest.countP (fun j => decide (subHi es sub j = hi)) = 0
          · rw [hr0, Nat.add_zero]
            exact le_trans (le_max_right _ _) (le_max_left _ _)
          · refine le_trans ?_ (le_max_right _ _)
            have hfR : fRest hi = c + rest.countP (fun j => decide (subHi es sub j = hi)) := by
              dsimp only [fRest]
              rw [ite_eq_right_iff.mpr (fun h => absurd h hr0), getD_set_self' (by omega)]
            rw [← hfR]
            exact le_foldr_max_of_mem (List.mem_map.mpr ⟨hi, hv_mem, rfl⟩)
        · have hne : ¬ (subHi es sub k = v) := hvi
          have hfeq : fFull v = fRest v := by
            dsimp only [fFull, fRest]
            rw [List.countP_cons]
            simp only [hne, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              getD_set_ne' hvi]
          rw [hfeq]
          exact le_trans (le_foldr_max_of_mem (List.mem_map.mpr ⟨v, hv_mem, rfl⟩)) (le_max_right _ _)

theorem multPass1Run_from_zero {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) {b : List ℕ} (hb : ∀ k ∈ b, k < sub.length) (mx : ℕ) :
    let res := multPass1Run es sub (List.replicate n 0, mx) b
    res.1.length = n ∧
    (∀ v < n, res.1.getD v 0 = b.countP (fun k => decide (subHi es sub k = v))) ∧
    res.2 = max mx (List.foldr max 0 ((List.range n).map fun v =>
      b.countP (fun k => decide (subHi es sub k = v)))) := by
  have h := multPass1Run_inv hsub b (List.replicate n 0) mx (by simp) hb
  refine ⟨h.1, fun v hv => by simpa [getD_replicate_zero] using h.2.1 v hv, ?_⟩
  rw [h.2.2]
  congr 1
  congr 1
  refine List.map_congr_left fun v _ => ?_
  rw [getD_replicate_zero, Nat.zero_add]
  split_ifs with h0
  · exact h0.symm
  · rfl

theorem multPass2Run_clear {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ} :
    ∀ (b : List ℕ) (cnt : List ℕ),
      cnt.length = n →
      (∀ v < n, cnt.getD v 0 ≠ 0 → ∃ k ∈ b, subHi es sub k = v) →
      multPass2Run es sub cnt b = List.replicate n 0 := by
  intro b
  induction b with
  | nil =>
    intro cnt hlen hnz
    refine List.ext_getElem (by simp [multPass2Run, hlen]) fun v hv _ => ?_
    have hvn : v < n := by simpa [multPass2Run, hlen] using hv
    rw [List.getElem_replicate]
    change cnt[v]'(by omega) = 0
    rw [← List.getD_eq_getElem cnt 0 (by omega)]
    by_contra hne
    obtain ⟨_, hm, _⟩ := hnz v hvn hne
    simp at hm
  | cons k rest ih =>
    intro cnt hlen hnz
    simp only [multPass2Run, List.foldl_cons, multPass2Step]
    apply ih _ (by simp [hlen])
    intro v hv hne
    by_cases hvk : subHi es sub k = v
    · subst hvk
      by_cases hlt : subHi es sub k < cnt.length
      · exact absurd (getD_set_self' hlt) hne
      · omega
    · rw [getD_set_ne' hvk] at hne
      obtain ⟨j, hj, hjeq⟩ := hnz v hv hne
      rcases List.mem_cons.mp hj with rfl | hjr
      · exact absurd hjeq hvk
      · exact ⟨j, hjr, hjeq⟩

/-- Maximum multiplicity found in the bucket for vertex `u`. -/
def bucketMaxMult {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) (u : ℕ) : ℕ :=
  List.foldr max 0 ((List.range n).map fun v =>
    (loBucket es sub sub.length u).countP (fun k => decide (subHi es sub k = v)))

theorem loBucket_countP_subHi_eq_edgeMultiplicity {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) (u v : Fin n) :
    (loBucket es sub sub.length u.val).countP (fun k => decide (subHi es sub k = v.val)) =
      if u.val < v.val then edgeMultiplicity (subgraphEdges es sub) u v else 0 := by
  have h1 : (loBucket es sub sub.length u.val).countP (fun k => decide (subHi es sub k = v.val)) =
      (List.range sub.length).countP (fun k =>
        decide (subLo es sub k = u.val ∧ subHi es sub k = v.val)) := by
    unfold loBucket
    rw [List.countP_reverse, List.countP_eq_length_filter, List.countP_eq_length_filter,
      List.filter_filter]
    congr 1
    refine List.filter_congr fun k _ => ?_
    simp [Bool.and_comm]
  rw [h1]
  have hrange : List.range sub.length = (List.finRange sub.length).map Fin.val := by
    refine List.ext_getElem (by simp) fun k hk _ => by simp
  have hsg : subgraphEdges es sub =
      (List.finRange sub.length).map (fun k : Fin sub.length =>
        es[sub[k.val]'k.isLt]'(hsub _ (List.getElem_mem k.isLt))) := by
    refine List.ext_getElem (by rw [subgraphEdges_length hsub]; simp) fun k hk _ => ?_
    have hk' : k < sub.length := by rwa [subgraphEdges_length hsub] at hk
    rw [subgraphEdges_getElem hsub hk']
    simp
  rw [hrange, List.countP_map]
  split_ifs with huv
  · unfold edgeMultiplicity
    rw [hsg, List.countP_map]
    refine List.countP_congr fun k _ => ?_
    have he_lt : sub[k.val]'k.isLt < es.length := hsub _ (List.getElem_mem k.isLt)
    simp only [Function.comp_apply, subLo_eq k.isLt he_lt, subHi_eq k.isLt he_lt,
      decide_eq_true_eq]
    have hlo_uv : loEnd (u, v) = u.val := Nat.min_eq_left huv.le
    have hhi_uv : hiEnd (u, v) = v.val := Nat.max_eq_right huv.le
    rw [sym2_eq_iff_loEnd_hiEnd (es[sub[k.val]]'he_lt) (u, v), hlo_uv, hhi_uv]
  · rw [List.countP_eq_zero]
    intro k _
    have he_lt : sub[k.val]'k.isLt < es.length := hsub _ (List.getElem_mem k.isLt)
    have hne : (es[sub[k.val]'k.isLt]'he_lt).1 ≠ (es[sub[k.val]'k.isLt]'he_lt).2 :=
      hl _ (List.getElem_mem he_lt)
    have hlt : loEnd (es[sub[k.val]'k.isLt]'he_lt) < hiEnd (es[sub[k.val]'k.isLt]'he_lt) :=
      loEnd_lt_hiEnd hne
    simp only [Function.comp_apply, subLo_eq k.isLt he_lt, subHi_eq k.isLt he_lt,
      decide_eq_true_eq]
    omega

theorem foldl_bucketMaxMult_eq {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) :
    (ppBucketRun es sub sub.length).active.foldl (fun mx u => max mx (bucketMaxMult es sub u)) 0 =
      maxEdgeMultiplicity (subgraphEdges es sub) := by
  have hfold_max : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
      l.foldl (fun mx u => max mx (f u)) init = max init (List.foldr max 0 (l.map f)) := by
    intro l f
    induction l with
    | nil => intro init; simp
    | cons a t ih =>
      intro init
      simp only [List.foldl_cons, List.map_cons, List.foldr_cons, ih]
      omega
  rw [hfold_max, Nat.zero_max]
  have hbinv := ppBucketRun_inv hsub sub.length le_rfl
  apply Nat.le_antisymm
  · rw [foldr_max_le_iff]
    intro x hx
    obtain ⟨u, hu_mem, rfl⟩ := List.mem_map.mp hx
    have hu_lt : u < n := hbinv.active_lt u hu_mem
    unfold bucketMaxMult
    rw [foldr_max_le_iff]
    intro y hy
    obtain ⟨v, hv_mem, rfl⟩ := List.mem_map.mp hy
    have hv_lt : v < n := List.mem_range.mp hv_mem
    rw [loBucket_countP_subHi_eq_edgeMultiplicity hl hsub ⟨u, hu_lt⟩ ⟨v, hv_lt⟩]
    split_ifs
    · exact edgeMultiplicity_le_maxEdgeMultiplicity _ _ _
    · exact Nat.zero_le _
  · rw [maxEdgeMultiplicity_le_iff]
    intro u v
    by_cases h0 : edgeMultiplicity (subgraphEdges es sub) u v = 0
    · omega
    · have hpos : 0 < (subgraphEdges es sub).countP (fun e => decide (s(e.1, e.2) = s(u, v))) :=
        Nat.pos_of_ne_zero h0
      rw [List.countP_pos_iff] at hpos
      obtain ⟨e, he_mem, he_eq⟩ := hpos
      simp only [decide_eq_true_eq] at he_eq
      have hlo_lt : loEnd e < hiEnd e := loEnd_lt_hiEnd (isLoopless_subgraphEdges hl sub e he_mem)
      have hlo_n : loEnd e < n := loEnd_lt e
      have hhi_n : hiEnd e < n := hiEnd_lt e
      rw [List.mem_iff_getElem] at he_mem
      obtain ⟨k, hk, rfl⟩ := he_mem
      have hk_sub : k < sub.length := by rwa [subgraphEdges_length hsub] at hk
      have hke : (subgraphEdges es sub)[k]'hk = es[sub[k]'hk_sub]'(hsub _ (List.getElem_mem hk_sub)) :=
        subgraphEdges_getElem hsub hk_sub
      have hlo_mem : loEnd ((subgraphEdges es sub)[k]'hk) ∈ (ppBucketRun es sub sub.length).active := by
        have hch := hbinv.chain_eq (loEnd ((subgraphEdges es sub)[k]'hk)) hlo_n
        have hk_in : k ∈ loBucket es sub sub.length (loEnd ((subgraphEdges es sub)[k]'hk)) := by
          unfold loBucket
          rw [List.mem_reverse, List.mem_filter]
          refine ⟨List.mem_range.mpr hk_sub, ?_⟩
          simp only [decide_eq_true_eq, subLo_eq hk_sub (hsub _ (List.getElem_mem hk_sub)), ← hke]
        have hne_ch : ppChain (ppBucketRun es sub sub.length).next sub.length
            ((ppBucketRun es sub sub.length).head.getD (loEnd ((subgraphEdges es sub)[k]'hk)) 0) ≠ [] := by
          rw [hch]; exact List.ne_nil_of_mem hk_in
        have hhd_nz : (ppBucketRun es sub sub.length).head.getD (loEnd ((subgraphEdges es sub)[k]'hk)) 0 ≠ 0 := by
          intro hz; rw [hz, ppChain_zero_eq] at hne_ch; exact hne_ch rfl
        exact (hbinv.active_mem_iff _ hlo_n).mpr hhd_nz
      have he_mult : edgeMultiplicity (subgraphEdges es sub) u v =
          edgeMultiplicity (subgraphEdges es sub)
            ⟨loEnd ((subgraphEdges es sub)[k]'hk), hlo_n⟩
            ⟨hiEnd ((subgraphEdges es sub)[k]'hk), hhi_n⟩ := by
        unfold edgeMultiplicity
        congr 1; funext e'
        congr 1
        have hsym : s(u, v) = s(⟨loEnd ((subgraphEdges es sub)[k]'hk), hlo_n⟩,
            ⟨hiEnd ((subgraphEdges es sub)[k]'hk), hhi_n⟩) := by
          rw [← he_eq, sym2_eq_iff_loEnd_hiEnd ((subgraphEdges es sub)[k]'hk)
            (⟨loEnd ((subgraphEdges es sub)[k]'hk), hlo_n⟩,
             ⟨hiEnd ((subgraphEdges es sub)[k]'hk), hhi_n⟩)]
          simp only [loEnd, hiEnd]; omega
        rw [hsym]
      rw [he_mult]
      refine le_trans ?_ (le_foldr_max_of_mem (List.mem_map.mpr ⟨_, hlo_mem, rfl⟩))
      unfold bucketMaxMult
      refine le_trans ?_ (le_foldr_max_of_mem
        (List.mem_map.mpr ⟨hiEnd ((subgraphEdges es sub)[k]'hk), List.mem_range.mpr hhi_n, rfl⟩))
      rw [loBucket_countP_subHi_eq_edgeMultiplicity hl hsub
        ⟨loEnd ((subgraphEdges es sub)[k]'hk), hlo_n⟩
        ⟨hiEnd ((subgraphEdges es sub)[k]'hk), hhi_n⟩]
      simp [hlo_lt]

end Vizing
