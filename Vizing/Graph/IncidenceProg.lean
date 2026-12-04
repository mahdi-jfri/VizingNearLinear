module

public import Vizing.Graph.IncidenceModel
public import WordRAM.Sep.Tactic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Std.Array
public import WordRAM.Std.ListFacts
public import Vizing.Prob.OracleGlue

/-!
# Incidence lists of a subgraph (WordRAM procedures)

This file implements Item 2 of the graph library in `O(m')` time with no dependence on `n`:
- `incAddHalfProg`: inserts one 0-based half-edge `h` at vertex `u` into forward-star arrays
  `(head, deg, next, active)` and updates `[actLen, maxDeg]` stored at `meta`.
- `incBuild`: given the input edge array `edges` and a subgraph list `sub` of `m'` edge numbers,
  builds `head`, `deg`, `next`, `active`, and `maxDeg` matching `incBuildRun` in `O(m' + 1)` time.
- `incClearVerts` and `incClear`: clear `head`, `deg`, `active`, and `next` back to all zeros in
  `O(m' + 1)` time, scanning only the active vertices and `2 * m'` half-edge slots so that
  recursive callers (Lemma 10.4) can reuse vertex-indexed memory without ever scanning `0 .. n - 1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### List helpers for active-prefix and clearing -/

/-- Padded active array: `active` followed by zeros up to total length `cap`. -/
def padZeros (xs : List ℕ) (cap : ℕ) : List ℕ :=
  xs ++ List.replicate (cap - xs.length) 0

theorem length_padZeros {xs : List ℕ} {cap : ℕ} (h : xs.length ≤ cap) :
    (padZeros xs cap).length = cap := by
  simp [padZeros]; omega

theorem padZeros_nil (cap : ℕ) : padZeros [] cap = List.replicate cap 0 := by
  simp [padZeros]

theorem padZeros_set_append {xs : List ℕ} {cap u : ℕ} (h : xs.length < cap) :
    (padZeros xs cap).set xs.length u = padZeros (xs ++ [u]) cap := by
  unfold padZeros
  rw [List.set_append]
  have hnot : ¬ xs.length < xs.length := Nat.lt_irrefl _
  simp only [hnot, ↓reduceIte, Nat.sub_self]
  obtain ⟨k, hk⟩ : ∃ k, cap - xs.length = k + 1 := ⟨cap - xs.length - 1, by omega⟩
  rw [hk, List.replicate_succ, List.set_cons_zero]
  have hk' : cap - (xs ++ [u]).length = k := by simp; omega
  rw [hk', List.append_assoc, List.singleton_append]

theorem padZeros_getElem {xs : List ℕ} {cap i : ℕ} (hi : i < xs.length)
    (h : i < (padZeros xs cap).length) :
    (padZeros xs cap)[i] = xs[i] := by
  simp [padZeros, List.getElem_append_left hi]

/-- Clear the first `i` vertices of `active` in `arr` (`head` or `deg`). -/
def clearAt (arr active : List ℕ) (i : ℕ) : List ℕ :=
  (active.take i).foldl (fun a u => a.set u 0) arr

theorem clearAt_zero (arr active : List ℕ) : clearAt arr active 0 = arr := rfl

theorem clearAt_succ {arr active : List ℕ} {i : ℕ} (hi : i < active.length) :
    clearAt arr active (i + 1) = (clearAt arr active i).set active[i] 0 := by
  unfold clearAt
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

theorem length_clearAt (arr active : List ℕ) (i : ℕ) :
    (clearAt arr active i).length = arr.length := by
  unfold clearAt
  generalize active.take i = l
  induction l generalizing arr with
  | nil => rfl
  | cons u l ih => simp [ih]

theorem clearAt_getD {arr active : List ℕ} {i v : ℕ} (hv : v < arr.length) :
    (clearAt arr active i).getD v 0 =
      if v ∈ active.take i then 0 else arr.getD v 0 := by
  unfold clearAt
  generalize active.take i = l
  induction l generalizing arr with
  | nil => simp
  | cons u l ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have hv' : v < (arr.set u 0).length := by simp [hv]
    rw [ih hv']
    by_cases hl : v ∈ l
    · simp [hl]
    · simp only [hl, or_false, ↓reduceIte]
      by_cases huv : u = v
      · subst huv
        simp only [↓reduceIte]
        exact getD_set_self' hv
      · have hne : v ≠ u := Ne.symm huv
        simp only [hne, ↓reduceIte]
        exact getD_set_ne' huv

theorem clearAt_eq_replicate_zero {arr active : List ℕ}
    (hzero : ∀ v < arr.length, v ∉ active → arr.getD v 0 = 0) :
    clearAt arr active active.length = List.replicate arr.length 0 := by
  refine List.ext_getElem (by rw [length_clearAt, List.length_replicate]) fun v hv _ => ?_
  rw [length_clearAt] at hv
  rw [List.getElem_replicate, ← List.getD_eq_getElem _ _ (by rw [length_clearAt]; exact hv),
    clearAt_getD hv, List.take_length]
  split_ifs with hm
  · rfl
  · exact hzero v hv hm

/-! ### Helper procedure: `incAddHalfProg` -/

/-- Insert one 0-based half-edge `h` at vertex `u` into forward-star arrays `(head, deg, next, active)`,
updating `actLen = mem[info]` and `maxDeg = mem[info + 1]`. -/
wram_def incAddHalfProg (head, deg, next, active, info, h, u) {
  hu := mem[head + u]
  if hu == 0 {
    al := mem[info]
    mem[active + al] := u
    mem[info] := al + 1
  } else {
    skip
  }
  mem[next + h] := hu
  mem[head + u] := h + 1
  du := mem[deg + u] + 1
  mem[deg + u] := du
  md := mem[info + 1]
  if md < du {
    mem[info + 1] := du
  } else {
    skip
  }
  return 0
}

/-- Specification of `incAddHalfProg` in terms of `incAddHalf`. -/
def incAddHalfSpec (w : ℕ) : Spec (IncState × ℕ × ℕ × ℕ) where
  pre := fun (st, cap, h, u) args =>
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [headP, degP, nextP, actP, infoP, h, u] ∧
        u < st.head.length ∧ u < st.deg.length ∧ h < st.next.length ∧
        st.active.length < cap ∧
        h + 1 < 2 ^ w ∧ st.deg.getD u 0 + 1 < 2 ^ w ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP st.head * Assn.list degP st.deg * Assn.list nextP st.next *
      Assn.list actP (padZeros st.active cap) * (infoP ↦ st.active.length) *
      ((infoP + 1) ↦ st.maxDeg)
  post := fun (st, cap, h, u) args r =>
    let st' := incAddHalf st h u
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [headP, degP, nextP, actP, infoP, h, u] ∧ r = 0⌝ *
      Assn.list headP st'.head * Assn.list degP st'.deg * Assn.list nextP st'.next *
      Assn.list actP (padZeros st'.active cap) * (infoP ↦ st'.active.length) *
      ((infoP + 1) ↦ st'.maxDeg)

theorem incAddHalfProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incAddHalfProg) :
    MeetsPriv w p f ((incAddHalfSpec w).withCost fun _ _ => 80) := by
  intro isPriv
  sep_enter ⟨st, cap, h, u⟩ with hu_h hu_d hh_n hal_cap hh1 hdu1 hcap hw
  have hpad_len : (padZeros st.active cap).length = cap := length_padZeros (by wr_omega)
  have hhu_eq : st.head[u]'hu_h = st.head.getD u 0 := (List.getD_eq_getElem _ _ hu_h).symm
  have hdu_eq : st.deg[u]'hu_d = st.deg.getD u 0 := (List.getD_eq_getElem _ _ hu_d).symm
  sep_run
  all_goals
    simp only [incAddHalf, ← hhu_eq, ← hdu_eq]
    try (have h0 : st.head[u]'hu_h = 0 := by wr_omega
         simp only [h0, ↓reduceIte, List.length_append, List.length_singleton])
    try (have hne : st.head[u]'hu_h ≠ 0 := by wr_omega
         simp only [hne, ↓reduceIte])
    try (have hmax : max st.maxDeg (st.deg[u]'hu_d + 1) = st.deg[u]'hu_d + 1 :=
           Nat.max_eq_right (by wr_omega)
         rw [hmax])
    try (have hmax : max st.maxDeg (st.deg[u]'hu_d + 1) = st.maxDeg :=
           Nat.max_eq_left (by wr_omega)
         rw [hmax])
    try sep_entail
  all_goals
    subst_vars
    first
    | exact padZeros_set_append hal_cap
    | rfl
    | congr 1

theorem incAddHalfProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incAddHalfProg) :
    Meets w p f ((incAddHalfSpec w).withCost fun _ _ => 80) :=
  (incAddHalfProg_meetsPriv hp).meets

/-! ### Building incidence lists of a subgraph: `incBuild` -/

/-- Build forward-star incidence lists for a subgraph `sub` of `m'` edge indices in `O(m')` time.
Writes `[actLen, maxDeg]` to `info` and returns `actLen`. -/
wram_def incBuild (addHalfP : ℕ) (edges, sub, m', head, deg, next, active, info) {
  for k in 0 .. m' {
    e := mem[sub + k]
    u := mem[edges + e + e]
    v := mem[edges + e + e + 1]
    x := addHalfP(head, deg, next, active, info, k + k, u)
    x := addHalfP(head, deg, next, active, info, k + k + 1, v)
  }
  al := mem[info]
  return al
}

/-- Specification of `incBuild`: given `es : List (Fin n × Fin n)`, `sub : List ℕ` of edge indices,
`nextLen ≥ 2 * sub.length`, and `cap ≥ 2 * sub.length` (with `2 * sub.length + 1 < 2 ^ w` and
`cap < 2 ^ w`), builds `st = incBuildRun es sub nextLen sub.length` in `O(sub.length + 1)` time,
with zero scan over `0 .. n - 1`. -/
def incBuildSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ) where
  pre := fun ⟨n, es, sub, nextLen, cap⟩ args =>
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, degP, nextP, actP, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        2 * sub.length ≤ nextLen ∧ 2 * sub.length ≤ cap ∧
        2 * sub.length + 1 < 2 ^ w ∧ cap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP (List.replicate n 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list nextP (List.replicate nextLen 0) *
      Assn.list actP (List.replicate cap 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0)
  post := fun ⟨_, es, sub, nextLen, cap⟩ args r =>
    let st := incBuildRun es sub nextLen sub.length
    ⨆ (eP : ℕ) (sP : ℕ) (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [eP, sP, sub.length, headP, degP, nextP, actP, infoP] ∧
        r = st.active.length⌝ *
      Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP sub *
      Assn.list headP st.head *
      Assn.list degP st.deg *
      Assn.list nextP st.next *
      Assn.list actP (padZeros st.active cap) *
      (infoP ↦ st.active.length) * ((infoP + 1) ↦ st.maxDeg)

/-- Explicit linear cost of `incBuild` (`O(m' + 1)` with no `n` term). -/
def incBuildCost (m' : ℕ) : ℕ := 230 * m' + 30

private theorem incBuild_omeets {w : ℕ} {p : Program} {f addHalfP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (incBuild addHalfP))
    (hadd : OMeets (Oracle.priv isPriv) w p addHalfP
      (((incAddHalfSpec w).withCost fun _ _ => 80).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, nextLen, cap⟩ with hsub hnext hcap h2m hcapw hw
  sep_apply (congrArg (Assn.list actP) (padZeros_nil cap)).symm
  have hcost_eq : incBuildCost sub.length = 230 * sub.length + 30 := rfl
  sep_for (fun k (t : ℕ × ℕ × ℕ × ℕ) =>
      let st := incBuildRun es sub nextLen k
      ⟨[eP, sP, sub.length, headP, degP, nextP, actP, infoP, k, t.1, t.2.1, t.2.2.1, t.2.2.2, 0],
        (), k ≤ sub.length, 220 * (sub.length - k) + 15,
        [Assn.list eP (edgeCells (toNatEdges es)),
         Assn.list sP sub,
         Assn.list headP st.head,
         Assn.list degP st.deg,
         Assn.list nextP st.next,
         Assn.list actP (padZeros st.active cap),
         infoP ↦ st.active.length,
         (infoP + 1) ↦ st.maxDeg]⟩) with ⟨e, u, v, x⟩
  · have hk : k < sub.length := hhi
    have he_lt : sub[k] < es.length := hsub _ (List.getElem_mem hk)
    have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
      rw [length_edgeCells, length_toNatEdges]
    have hinv := incBuildRun_inv hsub hnext k (by wr_omega)
    set st := incBuildRun es sub nextLen k
    have hu_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k]]'(by wr_omega) =
        halfEnd es sub (2 * k) := by
      rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact he_lt),
        (toNatEdges_getD he_lt).1, halfEnd_even hk he_lt]
    have hv_eq : (edgeCells (toNatEdges es))[sub[k] + sub[k] + 1]'(by wr_omega) =
        halfEnd es sub (2 * k + 1) := by
      rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact he_lt),
        (toNatEdges_getD he_lt).2, halfEnd_odd hk he_lt]
    have hu_lt : halfEnd es sub (2 * k) < n := halfEnd_lt hsub (by wr_omega)
    have hv_lt : halfEnd es sub (2 * k + 1) < n := halfEnd_lt hsub (by wr_omega)
    have hst_hl : st.head.length = n := hinv.head_len
    have hst_dl : st.deg.length = n := hinv.deg_len
    have hst_nl : st.next.length = nextLen := hinv.next_len
    have hst_al : st.active.length ≤ 2 * k := hinv.active_len_le
    have hst_deg_le : st.deg.getD (halfEnd es sub (2 * k)) 0 ≤ 2 * k := by
      rw [hinv.deg_eq _ hu_lt]
      unfold halfBucket
      rw [List.length_reverse]
      exact (List.length_filter_le _ _).trans (by simp)
    have hinv1 := incAddHalf_inv hsub (by wr_omega) (by wr_omega) hinv
    set st1 := incAddHalf st (2 * k) (halfEnd es sub (2 * k))
    have hst1_hl : st1.head.length = n := hinv1.head_len
    have hst1_dl : st1.deg.length = n := hinv1.deg_len
    have hst1_nl : st1.next.length = nextLen := hinv1.next_len
    have hst1_al : st1.active.length ≤ 2 * k + 1 := hinv1.active_len_le
    have hst1_deg_le : st1.deg.getD (halfEnd es sub (2 * k + 1)) 0 ≤ 2 * k + 1 := by
      rw [hinv1.deg_eq _ hv_lt]
      unfold halfBucket
      rw [List.length_reverse]
      exact (List.length_filter_le _ _).trans (by simp)
    sep_step
    sep_step
    sep_step
    have h2k : k + k = 2 * k := by wr_omega
    have hu_val : u_1 = halfEnd es sub (2 * k) := by rw [hu_1, hu_eq]
    have hv_val : v_1 = halfEnd es sub (2 * k + 1) := by rw [hv_1, hv_eq]
    sep_step from (st, cap, 2 * k, halfEnd es sub (2 * k))
    sep_step from (st1, cap, 2 * k + 1, halfEnd es sub (2 * k + 1))
    all_goals simp only [incBuildRun_succ, incBuildStep, st, st1]
    sep_entail
  · sep_run
  · simp only [incBuildRun_zero, incInit, List.length_nil]
    sep_entail

theorem incBuild_meetsPriv {w : ℕ} {p : Program} {f addHalfP : ℕ}
    (hp : p.procs[f]? = some (incBuild addHalfP))
    (hadd : MeetsPriv w p addHalfP ((incAddHalfSpec w).withCost fun _ _ => 80)) :
    MeetsPriv w p f ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length) :=
  fun isPriv => incBuild_omeets isPriv hp (hadd isPriv)

theorem incBuild_meets {w : ℕ} {p : Program} {f addHalfP : ℕ}
    (hp : p.procs[f]? = some (incBuild addHalfP))
    (hadd : Meets w p addHalfP ((incAddHalfSpec w).withCost fun _ _ => 80)) :
    Meets w p f ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length) :=
  meets_iff_omeets_none.mpr (incBuild_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hadd))

theorem incBuild_meetsPrivO {w : ℕ} {p : Program} {f addHalfP : ℕ}
    (hp : p.procs[f]? = some (incBuild addHalfP))
    (hadd : p.procs[addHalfP]? = some incAddHalfProg) :
    MeetsPrivO w p f (incBuildSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (incBuild_meetsPriv hp (incAddHalfProg_meetsPriv hadd))
    ⟨230, fun x => by simp only [incBuildCost]; wr_omega⟩

theorem incBuild_meetsO {w : ℕ} {p : Program} {f addHalfP : ℕ}
    (hp : p.procs[f]? = some (incBuild addHalfP))
    (hadd : p.procs[addHalfP]? = some incAddHalfProg) :
    MeetsO w p f (incBuildSpec w) fun x _ => x.2.2.1.length + 1 :=
  (incBuild_meetsPrivO hp hadd).meetsO

/-! ### Clearing incidence lists in `O(m')` time: `incClearVerts` and `incClear` -/

/-- Clear `head[u]`, `deg[u]`, and `active[i]` for every `i ∈ 0 .. actLen - 1`. -/
wram_def incClearVerts (head, deg, active, actLen) {
  for i in 0 .. actLen {
    u := mem[active + i]
    mem[head + u] := 0
    mem[deg + u] := 0
    mem[active + i] := 0
  }
  return 0
}

/-- Specification of `incClearVerts`: zeroes `head[u]` and `deg[u]` for every `u ∈ active`
(and zeroes `active` itself) in `O(active.length + 1)` time, leaving `head` and `deg` all zero
when every nonzero entry belongs to `active`. -/
def incClearVertsSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × ℕ) where
  pre := fun (head, deg, active, cap) args =>
    ⨆ (headP : ℕ) (degP : ℕ) (actP : ℕ),
      ⌜args = [headP, degP, actP, active.length] ∧
        deg.length = head.length ∧
        active.length ≤ cap ∧
        (∀ u ∈ active, u < head.length) ∧
        (∀ v < head.length, v ∉ active → head.getD v 0 = 0 ∧ deg.getD v 0 = 0) ∧
        1 < 2 ^ w⌝ *
      Assn.list headP head * Assn.list degP deg * Assn.list actP (padZeros active cap)
  post := fun (head, deg, active, cap) args r =>
    ⨆ (headP : ℕ) (degP : ℕ) (actP : ℕ),
      ⌜args = [headP, degP, actP, active.length] ∧ r = 0⌝ *
      Assn.list headP (List.replicate head.length 0) *
      Assn.list degP (List.replicate deg.length 0) *
      Assn.list actP (List.replicate cap 0)

theorem incClearVerts_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incClearVerts) :
    MeetsPriv w p f ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15) := by
  intro isPriv
  sep_enter ⟨head, deg, active, cap⟩ with hdl hcap hlt hzero hw
  have hpad0 : padZeros active cap = List.replicate 0 0 ++ active.drop 0 ++ List.replicate (cap - active.length) 0 := by
    simp [padZeros]
  sep_for (fun i (u : ℕ) =>
      ⟨[headP, degP, actP, active.length, i, u], (), i ≤ active.length,
        35 * (active.length - i) + 5,
        [Assn.list headP (clearAt head active i),
         Assn.list degP (clearAt deg active i),
         Assn.list actP (List.replicate i 0 ++ active.drop i ++ List.replicate (cap - active.length) 0)]⟩)
    with u
  · have hcl_h : (clearAt head active i).length = head.length := length_clearAt head active i
    have hcl_d : (clearAt deg active i).length = deg.length := length_clearAt deg active i
    have hact_len : (List.replicate i 0 ++ active.drop i ++ List.replicate (cap - active.length) 0).length = cap := by
      simp; wr_omega
    have hu_eq : (List.replicate i 0 ++ active.drop i ++ List.replicate (cap - active.length) 0)[i]'(by wr_omega) =
        active[i]'hhi := by
      rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
      simp
    have hu_lt : active[i]'hhi < head.length := hlt _ (List.getElem_mem hhi)
    sep_run
    · rw [hu_1, hu_eq]; exact (clearAt_succ hhi).symm
    · rw [hu_1, hu_eq]; exact (clearAt_succ hhi).symm
    · have hlt1 : i < (List.replicate i 0 ++ active.drop i).length := by simp; wr_omega
      rw [List.set_append, ite_eq_left_iff.2 fun h => absurd hlt1 h,
        List.set_append, ite_eq_right_iff.2 fun h => by simp at h,
        List.length_replicate, Nat.sub_self, List.drop_eq_getElem_cons hhi, List.set_cons_zero]
      simp [List.replicate_succ', List.append_assoc]
  · sep_run
    · exact clearAt_eq_replicate_zero fun v hv hnv => (hzero v hv hnv).1
    · exact clearAt_eq_replicate_zero fun v hv hnv => (hzero v (hdl ▸ hv) hnv).2

theorem incClearVerts_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incClearVerts) :
    Meets w p f ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15) :=
  (incClearVerts_meetsPriv hp).meets

theorem incClearVerts_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incClearVerts) :
    MeetsPrivO w p f (incClearVertsSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (incClearVerts_meetsPriv hp) ⟨45, fun _ => by dsimp only; wr_omega⟩

theorem incClearVerts_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some incClearVerts) :
    MeetsO w p f (incClearVertsSpec w) fun x _ => x.2.2.1.length + 1 :=
  (incClearVerts_meetsPrivO hp).meetsO

/-- Clear all arrays produced by `incBuild` (`head`, `deg`, `next[0..2*m'-1]`, `active`, `info`)
back to all zeros in `O(m' + 1)` time. -/
wram_def incClear (clearVP fillP : ℕ) (m', head, deg, next, active, info) {
  al := mem[info]
  x := clearVP(head, deg, active, al)
  x := fillP(next, m' + m', 0)
  mem[info] := 0
  mem[info + 1] := 0
  return 0
}

/-- Specification of `incClear`: inverse of `incBuild`, returning `head`, `deg`, `next`, `active`,
and `info` all zeroed in `O(sub.length + 1)` time with no `n` term. -/
def incClearSpec (w : ℕ) :
    Spec (Σ n : ℕ, List (Fin n × Fin n) × List ℕ × ℕ × ℕ) where
  pre := fun ⟨_, es, sub, nextLen, cap⟩ args =>
    let st := incBuildRun es sub nextLen sub.length
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [sub.length, headP, degP, nextP, actP, infoP] ∧
        (∀ x ∈ sub, x < es.length) ∧
        2 * sub.length ≤ nextLen ∧ 2 * sub.length ≤ cap ∧
        2 * sub.length < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list headP st.head *
      Assn.list degP st.deg *
      Assn.list nextP st.next *
      Assn.list actP (padZeros st.active cap) *
      (infoP ↦ st.active.length) * ((infoP + 1) ↦ st.maxDeg)
  post := fun ⟨n, _, sub, nextLen, cap⟩ args r =>
    ⨆ (headP : ℕ) (degP : ℕ) (nextP : ℕ) (actP : ℕ) (infoP : ℕ),
      ⌜args = [sub.length, headP, degP, nextP, actP, infoP] ∧ r = 0⌝ *
      Assn.list headP (List.replicate n 0) *
      Assn.list degP (List.replicate n 0) *
      Assn.list nextP (List.replicate nextLen 0) *
      Assn.list actP (List.replicate cap 0) *
      (infoP ↦ 0) * ((infoP + 1) ↦ 0)

/-- Explicit linear cost of `incClear` (`O(m' + 1)`). -/
def incClearCost (m' : ℕ) : ℕ := 125 * m' + 60

private theorem incClear_omeets {w : ℕ} {p : Program} {f clearVP fillP : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (incClear clearVP fillP))
    (hcv : OMeets (Oracle.priv isPriv) w p clearVP
      (((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15).toOSpec Unit))
    (hfill : OMeets (Oracle.priv isPriv) w p fillP
      (((fillSpec w).withCost fun x _ => 14 * x.1.length + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((incClearSpec w).withCost fun x _ => incClearCost x.2.2.1.length).toOSpec Unit) := by
  sep_enter ⟨n, es, sub, nextLen, cap⟩ with hsub hnext hcap h2m hw
  have hinv := incBuildRun_inv hsub hnext sub.length le_rfl
  set st := incBuildRun es sub nextLen sub.length
  have hst_hl : st.head.length = n := hinv.head_len
  have hst_dl : st.deg.length = n := hinv.deg_len
  have hst_nl : st.next.length = nextLen := hinv.next_len
  have hst_al : st.active.length ≤ 2 * sub.length := hinv.active_len_le
  have hzero_na : ∀ v < st.head.length, v ∉ st.active →
      st.head.getD v 0 = 0 ∧ st.deg.getD v 0 = 0 := by
    intro v hv hnv
    have hvn : v < n := hst_hl ▸ hv
    have hh0 : st.head.getD v 0 = 0 := by
      by_contra hne; exact hnv ((hinv.active_mem_iff v hvn).2 hne)
    have hd0 : st.deg.getD v 0 = 0 := by
      rw [hinv.deg_eq v hvn, ← hinv.chain_eq v hvn, hh0]
      cases 2 * sub.length <;> rfl
    exact ⟨hh0, hd0⟩
  -- Split `st.next` at `2 * sub.length`: the tail is ALREADY all zero!
  have hnext_split : st.next = st.next.take (2 * sub.length) ++
      List.replicate (nextLen - 2 * sub.length) 0 := by
    have htail : st.next.drop (2 * sub.length) = List.replicate (nextLen - 2 * sub.length) 0 := by
      refine List.ext_getElem (by simp [hst_nl]) fun j hj _ => ?_
      simp only [List.length_drop, hst_nl] at hj
      rw [List.getElem_drop, List.getElem_replicate, ← List.getD_eq_getElem _ _ (by rw [hst_nl]; wr_omega)]
      exact hinv.next_zero_ge (2 * sub.length + j) (by wr_omega) (by wr_omega)
    rw [← htail, List.take_append_drop]
  have htake_len : (st.next.take (2 * sub.length)).length = 2 * sub.length := by
    rw [List.length_take, hst_nl, Nat.min_eq_left hnext]
  have hact_lt : ∀ u ∈ st.active, u < st.head.length := fun u hu => hst_hl.symm ▸ hinv.active_lt u hu
  sep_apply (congrArg (Assn.list nextP) hnext_split)
  sep_apply (Assn.list_append nextP (st.next.take (2 * sub.length))
    (List.replicate (nextLen - 2 * sub.length) 0))
  sep_step
  sep_step from (st.head, st.deg, st.active, cap)
  sep_step from (st.next.take (2 * sub.length), 0)
  have hjoin :
      Assn.list nextP (List.replicate (st.next.take (2 * sub.length)).length 0) *
        Assn.list (nextP + (st.next.take (2 * sub.length)).length)
          (List.replicate (nextLen - 2 * sub.length) 0) =
      Assn.list nextP (List.replicate nextLen 0) := by
    have h1 := (Assn.list_append nextP (List.replicate (st.next.take (2 * sub.length)).length 0)
      (List.replicate (nextLen - 2 * sub.length) 0)).symm
    rw [List.length_replicate, ← List.replicate_add, htake_len, Nat.add_sub_of_le hnext] at h1
    simpa [htake_len] using h1
  sep_apply hjoin
  sep_run
  rw [htake_len, incClearCost]; push_cast; wr_omega

theorem incClear_meetsPriv {w : ℕ} {p : Program} {f clearVP fillP : ℕ}
    (hp : p.procs[f]? = some (incClear clearVP fillP))
    (hcv : MeetsPriv w p clearVP ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15))
    (hfill : MeetsPriv w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    MeetsPriv w p f ((incClearSpec w).withCost fun x _ => incClearCost x.2.2.1.length) :=
  fun isPriv => incClear_omeets isPriv hp (hcv isPriv) (hfill isPriv)

theorem incClear_meets {w : ℕ} {p : Program} {f clearVP fillP : ℕ}
    (hp : p.procs[f]? = some (incClear clearVP fillP))
    (hcv : Meets w p clearVP ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15))
    (hfill : Meets w p fillP ((fillSpec w).withCost fun x _ => 14 * x.1.length + 10)) :
    Meets w p f ((incClearSpec w).withCost fun x _ => incClearCost x.2.2.1.length) :=
  meets_iff_omeets_none.mpr
    (incClear_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hcv) (meets_iff_omeets_none.mp hfill))

theorem incClear_meetsPrivO {w : ℕ} {p : Program} {f clearVP fillP : ℕ}
    (hp : p.procs[f]? = some (incClear clearVP fillP))
    (hcv : p.procs[clearVP]? = some incClearVerts)
    (hfill : p.procs[fillP]? = some fill) :
    MeetsPrivO w p f (incClearSpec w) fun x _ => x.2.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (incClear_meetsPriv hp (incClearVerts_meetsPriv hcv) (fill_meetsPriv hfill))
    ⟨125, fun x => by simp only [incClearCost]; wr_omega⟩

theorem incClear_meetsO {w : ℕ} {p : Program} {f clearVP fillP : ℕ}
    (hp : p.procs[f]? = some (incClear clearVP fillP))
    (hcv : p.procs[clearVP]? = some incClearVerts)
    (hfill : p.procs[fillP]? = some fill) :
    MeetsO w p f (incClearSpec w) fun x _ => x.2.2.1.length + 1 :=
  (incClear_meetsPrivO hp hcv hfill).meetsO

end Vizing
