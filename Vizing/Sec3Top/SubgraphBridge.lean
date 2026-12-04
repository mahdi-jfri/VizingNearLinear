module

public import Vizing.Sec3Top.Lemma32Spec
public import Vizing.Sec10Prog.SubgraphColor
public import Vizing.Bipartite.ColorCombine
public import WordRAM.Entry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Subgraph, coloring, matching-decay, and space/probability bridges for Theorem 3.1

Provides the pure mathematical infrastructure shared across `Vizing/Sec3Top/`:

1. **Local subgraph `localEdgeGraph`**: constructs `EdgeGraph (Fin n) (Fin sub.length)` with
   `edges = Finset.univ` directly from `(es, sub)` and proves degree, max-degree, bipartiteness,
   `BipGraphRep`, and coloring-transfer equivalences with `subEdgeGraph es hloop sub`.
2. **Color combination, two-least-common scan, and uncoloring**: pure models `findTwoLeastStep`
   and `findTwoLeastLoop` for finding the two least common colors `1 ≤ a < b ≤ K`, proving
   `IsTwoLeastCommon`, `colorCount ≤ m' / Δ`, and matching/partial-coloring invariants after
   `relabelDropTwo`.
3. **Matching-decay iteration measure (`matchingIters`)**: exact decreasing measure for
   `TriP.loop_nat` in `ExtendMatchingProg`, proving strict decrease whenever `U.card ≤ 20 * Δ * C.card`
   and `1 ≤ C.card`, and the upper bound `matchingIters Δ u ≤ 20 * Δ * (Nat.log 2 (max n 2) + 1)`
   for `u ≤ max n 2`.
4. **Probabilistic recursion rule (`meetsP_of_below`)** and **union-bound / word-size arithmetic**
   (`sec3_total_calls_le_pow`, `sec3_union_bound_le_inv_pow`, `bipWorkSize`, `bipTotalSpace`,
   `bipWordSizeC`).
-/

@[expose] public section

open WordRAM WordRAM.Sep
open scoped ENNReal BigOperators

namespace Vizing

namespace Sec3Top

open Vizing.Sec3 EdgeGraph Bipartite

/-! ### 1. Local subgraph `localEdgeGraph` and bridges to `subEdgeGraph` -/

/-- The `EdgeGraph (Fin n) (Fin sub.length)` whose `i`-th edge is `es[sub[i]]`, with
`edges = Finset.univ`. Matches the dense `0 .. m' - 1` indexing of `bipBase`. -/
def localEdgeGraph {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) (hsub : ∀ e ∈ sub, e < es.length) : EdgeGraph (Fin n) (Fin sub.length) where
  edges := Finset.univ
  ends i :=
    let e := es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))
    s(e.1, e.2)
  loopless i _ := by
    have he := hloop (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))) (List.getElem_mem _)
    simpa [Sym2.mk_isDiag_iff] using he

theorem localEdgeGraph_edges {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) (hsub : ∀ e ∈ sub, e < es.length) :
    (localEdgeGraph es hloop sub hsub).edges = Finset.univ := rfl

/-- Local endpoint `u`-list extracted from `(es, sub)`. -/
def localUList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin sub.length =>
    match es[sub[i.1]'i.2]? with
    | some e => e.1.val
    | none => 0

/-- Local endpoint `v`-list extracted from `(es, sub)`. -/
def localVList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : List ℕ :=
  List.ofFn fun i : Fin sub.length =>
    match es[sub[i.1]'i.2]? with
    | some e => e.2.val
    | none => 0

@[simp, sep_len] theorem length_localUList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    (localUList es sub).length = sub.length := by
  simp [localUList]

@[simp, sep_len] theorem length_localVList {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) :
    (localVList es sub).length = sub.length := by
  simp [localVList]

theorem localUList_getElem {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) {i : ℕ} (hi : i < sub.length) :
    (localUList es sub)[i]'(by simp [hi]) = (es[sub[i]'hi]'(hsub _ (List.getElem_mem hi))).1.val := by
  simp [localUList, List.getElem?_eq_getElem (hsub _ (List.getElem_mem hi))]

theorem localVList_getElem {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ e ∈ sub, e < es.length) {i : ℕ} (hi : i < sub.length) :
    (localVList es sub)[i]'(by simp [hi]) = (es[sub[i]'hi]'(hsub _ (List.getElem_mem hi))).2.val := by
  simp [localVList, List.getElem?_eq_getElem (hsub _ (List.getElem_mem hi))]

theorem bipGraphRep_localEdgeGraph {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) (hsub : ∀ e ∈ sub, e < es.length) :
    BipGraphRep (localEdgeGraph es hloop sub hsub) (localUList es sub) (localVList es sub) where
  edges_univ := rfl
  uArr_len := length_localUList es sub
  vArr_len := length_localVList es sub
  ends_eq i := by
    have hu : (localUList es sub).getD i.1 0 = (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1.val := by
      rw [List.getD_eq_getElem _ _ (by simp [i.2])]; exact localUList_getElem hsub i.2
    have hv : (localVList es sub).getD i.1 0 = (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2.val := by
      rw [List.getD_eq_getElem _ _ (by simp [i.2])]; exact localVList_getElem hsub i.2
    refine ⟨by rw [hu]; exact (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1.isLt,
            by rw [hv]; exact (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2.isLt, ?_⟩
    change s((es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1,
      (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2) = _
    congr 1
    · exact Fin.ext hu.symm
    · exact Fin.ext hv.symm

theorem localEdgeGraph_deg {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) (hsub : ∀ e ∈ sub, e < es.length) (v : Fin n) :
    (localEdgeGraph es hloop sub hsub).deg v = multiDegree (subgraphEdges es sub) v := by
  unfold EdgeGraph.deg EdgeGraph.incident localEdgeGraph multiDegree
  dsimp only
  have h1 : ((Finset.univ : Finset (Fin sub.length)).filter fun i =>
      v ∈ s((es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1,
            (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2)).card =
      (List.finRange sub.length).countP fun i =>
        decide (v ∈ s((es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1,
                      (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2)) := by
    rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)]
    congr 1; ext i; simp
  rw [h1]
  have hsg : subgraphEdges es sub = (List.finRange sub.length).map fun i =>
      es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2)) := by
    refine List.ext_getElem (by rw [subgraphEdges_length hsub, List.length_map, List.length_finRange])
      fun k hk _ => ?_
    have hk' : k < sub.length := by rwa [subgraphEdges_length hsub] at hk
    rw [subgraphEdges_getElem hsub hk', List.getElem_map, List.getElem_finRange]
    rfl
  rw [hsg, List.countP_map]
  refine List.countP_congr fun i _ => ?_
  simp only [Function.comp_apply, Sym2.mem_iff, decide_eq_true_eq]
  tauto

theorem localEdgeGraph_maxDeg {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (sub : List ℕ) (hsub : ∀ e ∈ sub, e < es.length) :
    (localEdgeGraph es hloop sub hsub).maxDeg = multiMaxDegree (subgraphEdges es sub) := by
  apply Nat.le_antisymm
  · rw [EdgeGraph.maxDeg, Finset.sup_le_iff]
    intro v _
    rw [localEdgeGraph_deg es hloop sub hsub v]
    exact multiDegree_le_multiMaxDegree _ v
  · rw [multiMaxDegree_le_iff]
    intro v
    rw [← localEdgeGraph_deg es hloop sub hsub v]
    exact (localEdgeGraph es hloop sub hsub).deg_le_maxDeg v

theorem localEdgeGraph_isBipartite {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub : List ℕ} {hsub : ∀ e ∈ sub, e < es.length}
    (hbip : IsBipartiteEdges (subgraphEdges es sub)) :
    (localEdgeGraph es hloop sub hsub).toSimpleGraph.IsBipartite := by
  obtain ⟨f, hf⟩ := hbip
  refine ⟨⟨fun v => if f v then 0 else 1, fun {u v} ⟨i, _, hi⟩ => ?_⟩⟩
  have hmem : es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2)) ∈ subgraphEdges es sub := by
    have hk : i.1 < (subgraphEdges es sub).length := by rw [subgraphEdges_length hsub]; exact i.2
    rw [← subgraphEdges_getElem hsub i.2]
    exact List.getElem_mem hk
  have hne := hf _ hmem
  change s((es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).1,
    (es[sub[i.1]'i.2]'(hsub _ (List.getElem_mem i.2))).2) = s(u, v) at hi
  rw [Sym2.eq_iff] at hi
  rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1; subst h2; cases hfa : f _ <;> cases hfb : f _ <;> simp_all
  · subst h1; subst h2; cases hfa : f _ <;> cases hfb : f _ <;> simp_all

/-- Interpret global color list `col` on local edges `i : Fin sub.length`. -/
def localColOfGlobal (col : List ℕ) (sub : List ℕ) (i : Fin sub.length) : Option ℕ :=
  let c := col.getD (sub[i.1]'i.2) 0
  if c = 0 then none else some c

theorem localColOfGlobal_eq_none_iff {col sub : List ℕ} {i : Fin sub.length} :
    localColOfGlobal col sub i = none ↔ col.getD (sub[i.1]'i.2) 0 = 0 := by
  simp [localColOfGlobal]

theorem localColOfGlobal_eq_some_iff {col sub : List ℕ} {i : Fin sub.length} {c : ℕ} :
    localColOfGlobal col sub i = some c ↔ col.getD (sub[i.1]'i.2) 0 = c ∧ c ≠ 0 := by
  unfold localColOfGlobal
  by_cases h : col.getD (sub[i.1]'i.2) 0 = 0
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, not_and]; intro hc; exact absurd hc.symm
  · simp only [h, ↓reduceIte, Option.some.injEq]; exact ⟨fun hc => ⟨hc, hc ▸ h⟩, fun hc => hc.1⟩

/-- If `col` gives a full `κ`-coloring of `localEdgeGraph es hloop sub hsub` (with `sub.Nodup`),
then `colOfList es.length col` is a full `κ`-coloring of `subEdgeGraph es hloop sub`. -/
theorem subEdgeGraph_isFullColoring_of_local {n κ : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {sub col : List ℕ}
    (_hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length)
    (hfull : (localEdgeGraph es hloop sub hsub).IsFullColoring κ (localColOfGlobal col sub)) :
    (subEdgeGraph es hloop sub).IsFullColoring κ (colOfList es.length col) := by
  have hfind : ∀ e : Fin es.length, e ∈ subFinset es sub →
      ∃ i : Fin sub.length, sub[i.1]'i.2 = e.1 := fun e he => by
    have hm : e.1 ∈ sub := (mem_subFinset_iff es sub e).mp he
    obtain ⟨idx, hidx, hval⟩ := List.getElem_of_mem hm
    exact ⟨⟨idx, hidx⟩, hval⟩
  have hcol_eq : ∀ (e : Fin es.length) (i : Fin sub.length), sub[i.1]'i.2 = e.1 →
      colOfList es.length col e = localColOfGlobal col sub i := fun e i hi => by
    unfold colOfList localColOfGlobal; rw [hi]
  have hends_eq : ∀ (e : Fin es.length) (i : Fin sub.length), sub[i.1]'i.2 = e.1 →
      (subEdgeGraph es hloop sub).ends e = (localEdgeGraph es hloop sub hsub).ends i := fun e i hi => by
    simp only [subEdgeGraph_ends, localEdgeGraph, List.get_eq_getElem]
    congr 2 <;> simp [hi]
  refine ⟨⟨fun e he c hc => ?_, fun e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂ => ?_⟩, fun e he => ?_⟩
  · obtain ⟨i, hi⟩ := hfind e he
    rw [hcol_eq e i hi] at hc
    exact hfull.1.1 i (Finset.mem_univ i) c hc
  · obtain ⟨i₁, hi₁⟩ := hfind e₁ he₁
    obtain ⟨i₂, hi₂⟩ := hfind e₂ he₂
    have hine : i₁ ≠ i₂ := fun h => hne (Fin.ext (by rw [← hi₁, ← hi₂, h]))
    rw [hcol_eq e₁ i₁ hi₁] at hc₁
    rw [hcol_eq e₂ i₂ hi₂] at hc₂
    rw [hends_eq e₁ i₁ hi₁, hends_eq e₂ i₂ hi₂] at hadj
    exact hfull.1.2 i₁ (Finset.mem_univ _) i₂ (Finset.mem_univ _) hine hadj c hc₁ hc₂
  · obtain ⟨i, hi⟩ := hfind e he
    rw [hcol_eq e i hi]
    exact hfull.2 i (Finset.mem_univ _)

/-- Transfer a full `κ`-coloring of `subEdgeGraph es hloop sub` to `localEdgeGraph`. -/
theorem localEdgeGraph_isFullColoring_of_sub {n κ : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {sub col : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length)
    (hfull : (subEdgeGraph es hloop sub).IsFullColoring κ (colOfList es.length col)) :
    (localEdgeGraph es hloop sub hsub).IsFullColoring κ (localColOfGlobal col sub) := by
  let toE (i : Fin sub.length) : Fin es.length := ⟨sub[i.1]'i.2, hsub _ (List.getElem_mem i.2)⟩
  have hmem : ∀ i, toE i ∈ (subEdgeGraph es hloop sub).edges := fun i =>
    (mem_subFinset_iff es sub (toE i)).mpr (List.getElem_mem i.2)
  have hcol : ∀ i, localColOfGlobal col sub i = colOfList es.length col (toE i) := fun _ => rfl
  have hends : ∀ i, (localEdgeGraph es hloop sub hsub).ends i =
      (subEdgeGraph es hloop sub).ends (toE i) := fun i => by
    simp [localEdgeGraph, subEdgeGraph_ends, toE]
  refine ⟨⟨fun i _ c hc => hfull.1.1 (toE i) (hmem i) c (by rwa [← hcol]),
           fun i₁ _ i₂ _ hne hadj c hc₁ hc₂ => ?_⟩,
          fun i _ => by rw [hcol]; exact hfull.2 (toE i) (hmem i)⟩
  have hne' : toE i₁ ≠ toE i₂ := fun h => by
    have hv : sub[i₁.1]'i₁.2 = sub[i₂.1]'i₂.2 := congrArg Fin.val h
    exact hne (Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hv))
  rw [hends i₁, hends i₂] at hadj
  exact hfull.1.2 (toE i₁) (hmem i₁) (toE i₂) (hmem i₂) hne' hadj c (by rwa [← hcol]) (by rwa [← hcol])

/-- Shifting `col[e] := col[e] + κ` on `sub₂` (for a partition `(sub₁, sub₂)` of `sub`) produces
a full `(2 * κ)`-coloring on `localEdgeGraph es hloop sub hsub`. -/
theorem shiftSub2_isFullColoring {n κ : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {sub sub₁ sub₂ col col' : List ℕ}
    (hnd : sub.Nodup) (hsub : ∀ e ∈ sub, e < es.length)
    (hperm : (sub₁ ++ sub₂).Perm sub)
    (_hcol_len : col.length = es.length)
    (_hcol'_len : col'.length = es.length)
    (h1 : (subEdgeGraph es hloop sub₁).IsFullColoring κ (colOfList es.length col))
    (h2 : (subEdgeGraph es hloop sub₂).IsFullColoring κ (colOfList es.length col))
    (hshift : ∀ e < es.length, col'.getD e 0 =
      if e ∈ sub₂ then col.getD e 0 + κ else col.getD e 0) :
    (localEdgeGraph es hloop sub hsub).IsFullColoring (2 * κ) (localColOfGlobal col' sub) := by
  have hpart := subFinset_partition_of_perm (es := es) hnd hsub hperm
  have hsub₁_lt : ∀ e ∈ sub₁, e < es.length := fun e he =>
    hsub e (hperm.subset (List.mem_append_left _ he))
  have hsub₂_lt : ∀ e ∈ sub₂, e < es.length := fun e he =>
    hsub e (hperm.subset (List.mem_append_right _ he))
  have hcomb := isFullColoring_combineDisjointColorings
    (G := subEdgeGraph es hloop sub) (E₁ := subFinset es sub₁) (E₂ := subFinset es sub₂)
    (Finset.subset_union_left.trans hpart.2.2.2.2.2.subset)
    (Finset.subset_union_right.trans hpart.2.2.2.2.2.subset)
    hpart.2.2.2.2.2
    (by rwa [subEdgeGraph_restrict_eq])
    (by rwa [subEdgeGraph_restrict_eq])
  have hagree : ∀ e ∈ (subEdgeGraph es hloop sub).edges,
      colOfList es.length col' e =
        combineDisjointColorings (subFinset es sub₁) κ
          (colOfList es.length col) (colOfList es.length col) e := by
    intro e he
    have he_mem : e.1 ∈ sub := (mem_subFinset_iff es sub e).mp he
    have he_app : e.1 ∈ sub₁ ++ sub₂ := hperm.mem_iff.mpr he_mem
    have hdisj : ¬ (e.1 ∈ sub₁ ∧ e.1 ∈ sub₂) := by
      rintro ⟨h1m, h2m⟩
      exact Finset.disjoint_left.mp hpart.2.2.2.2.1
        ((mem_subFinset_iff es sub₁ e).mpr h1m) ((mem_subFinset_iff es sub₂ e).mpr h2m)
    unfold combineDisjointColorings colOfList
    rw [hshift e.1 e.2]
    rcases List.mem_append.mp he_app with h1m | h2m
    · have hnot2 : e.1 ∉ sub₂ := fun h => hdisj ⟨h1m, h⟩
      have he1 : e ∈ subFinset es sub₁ := (mem_subFinset_iff es sub₁ e).mpr h1m
      simp [hnot2, he1]
    · have hnot1 : e ∉ subFinset es sub₁ := fun h =>
        hdisj ⟨(mem_subFinset_iff es sub₁ e).mp h, h2m⟩
      have he2 : e ∈ subFinset es sub₂ := (mem_subFinset_iff es sub₂ e).mpr h2m
      have hne0 : col.getD e.1 0 ≠ 0 := by
        have hf := h2.2 e he2
        unfold colOfList at hf
        simpa using hf
      simp only [h2m, hnot1, ↓reduceIte, hne0, show col.getD e.1 0 + κ ≠ 0 by omega,
        Option.map_some]
  have hsub_full : (subEdgeGraph es hloop sub).IsFullColoring (2 * κ) (colOfList es.length col') := by
    refine ⟨(isPartialColoring_congr_on_edges (fun e he => (hagree e he).symm)).mp hcomb.1,
      fun e he => by rw [hagree e he]; exact hcomb.2 e he⟩
  exact localEdgeGraph_isFullColoring_of_sub hnd hsub hsub_full

/-! ### 2. Two least common colors model and count bounds -/

/-- Pure step scanning `c = 3 .. K` to maintain the two distinct colors `(c1, c2)` in `[1 .. K]`
with smallest counts (`cnt.getD c1 0 ≤ cnt.getD c2 0`). -/
def findTwoLeastStep (cnt : List ℕ) (c1 c2 c : ℕ) : ℕ × ℕ :=
  let v := cnt.getD c 0
  if v < cnt.getD c1 0 then (c, c1)
  else if v < cnt.getD c2 0 then (c1, c)
  else (c1, c2)

/-- Pure prefix loop for finding the two least common colors among `1 .. j` (`2 ≤ j`). -/
def findTwoLeastLoop (cnt : List ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 2)
  | 1 => (1, 2)
  | 2 => if cnt.getD 1 0 ≤ cnt.getD 2 0 then (1, 2) else (2, 1)
  | j + 1 =>
    let (c1, c2) := findTwoLeastLoop cnt j
    findTwoLeastStep cnt c1 c2 (j + 1)

theorem findTwoLeastLoop_spec (cnt : List ℕ) :
    ∀ j, 2 ≤ j →
      let (c1, c2) := findTwoLeastLoop cnt j
      1 ≤ c1 ∧ c1 ≤ j ∧ 1 ≤ c2 ∧ c2 ≤ j ∧ c1 ≠ c2 ∧
      cnt.getD c1 0 ≤ cnt.getD c2 0 ∧
      ∀ γ, 1 ≤ γ → γ ≤ j → γ ≠ c1 → γ ≠ c2 → cnt.getD c2 0 ≤ cnt.getD γ 0 := by
  intro j hj
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk
      by_cases h : cnt.getD 1 0 ≤ cnt.getD 2 0
      · simp only [show 1 + 1 = 2 from rfl, findTwoLeastLoop, h, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, by omega, trivial,
          fun γ h1 h2 hne1 hne2 => by omega⟩
      · simp only [show 1 + 1 = 2 from rfl, findTwoLeastLoop, h, ↓reduceIte]
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega,
          fun γ h1 h2 hne1 hne2 => by omega⟩
    · have hk2 : 2 ≤ k := by omega
      have hih := ih hk2
      have heq : findTwoLeastLoop cnt (k + 1) =
          findTwoLeastStep cnt (findTwoLeastLoop cnt k).1 (findTwoLeastLoop cnt k).2 (k + 1) := by
        cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero => omega
          | succ k'' => rfl
      rw [heq]
      rcases hf : findTwoLeastLoop cnt k with ⟨c1, c2⟩
      rw [hf] at hih
      obtain ⟨hc1a, hc1b, hc2a, hc2b, hne, hle, hmin⟩ := hih
      unfold findTwoLeastStep
      dsimp only
      split_ifs with hlt1 hlt2
      · dsimp only
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun γ h1 h2 hne1 hne2 => ?_⟩
        by_cases hγc2 : γ = c2
        · subst hγc2; exact hle
        · exact le_trans hle (hmin γ h1 (by omega) hne2 hγc2)
      · dsimp only
        refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, fun γ h1 h2 hne1 hne2 => ?_⟩
        by_cases hγc2 : γ = c2
        · subst hγc2; omega
        · exact le_trans (by omega) (hmin γ h1 (by omega) hne1 hγc2)
      · dsimp only
        refine ⟨by omega, by omega, by omega, by omega, hne, hle, fun γ h1 h2 hne1 hne2 => ?_⟩
        by_cases hγk : γ = k + 1
        · subst hγk; omega
        · exact hmin γ h1 (by omega) hne1 hne2

/-- Each of the two least common colors in a `(Δ + 2)`-coloring has at most `m / Δ` edges. -/
theorem colorCount_le_div_of_isTwoLeastCommon {V E : Type*} [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ} {χ : E → Option ℕ}
    (hΔ : 1 ≤ Δ) (hlc : G.IsTwoLeastCommon (Δ + 2) χ α β) :
    G.colorCount χ α ≤ G.edges.card / Δ ∧ G.colorCount χ β ≤ G.edges.card / Δ := by
  have hrest_card : ((Finset.Icc 1 (Δ + 2)).erase α |>.erase β).card = Δ := by
    have hα : α ∈ Finset.Icc 1 (Δ + 2) := hlc.1
    have hβ : β ∈ (Finset.Icc 1 (Δ + 2)).erase α := Finset.mem_erase.mpr ⟨hlc.2.2.1.symm, hlc.2.1⟩
    rw [Finset.card_erase_of_mem hβ, Finset.card_erase_of_mem hα, Nat.card_Icc]
    omega
  have hsum : ∑ γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ γ ≤ G.edges.card := by
    calc ∑ γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ γ
        ≤ ∑ γ ∈ Finset.Icc 1 (Δ + 2), G.colorCount χ γ :=
          Finset.sum_le_sum_of_subset_of_nonneg
            ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun _ _ _ => Nat.zero_le _)
      _ ≤ G.edges.card := G.sum_colorCount_le (Δ + 2) χ
  have hα_mul : Δ * G.colorCount χ α ≤ G.edges.card := by
    calc Δ * G.colorCount χ α
        = ∑ _γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ α := by
          rw [Finset.sum_const, smul_eq_mul, hrest_card]
      _ ≤ ∑ γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ γ := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have h1 := Finset.mem_erase.mp hγ
          have h2 := Finset.mem_erase.mp h1.2
          exact (hlc.2.2.2 γ h2.2 h2.1 h1.1).1
      _ ≤ G.edges.card := hsum
  have hβ_mul : Δ * G.colorCount χ β ≤ G.edges.card := by
    calc Δ * G.colorCount χ β
        = ∑ _γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ β := by
          rw [Finset.sum_const, smul_eq_mul, hrest_card]
      _ ≤ ∑ γ ∈ ((Finset.Icc 1 (Δ + 2)).erase α).erase β, G.colorCount χ γ := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          have h1 := Finset.mem_erase.mp hγ
          have h2 := Finset.mem_erase.mp h1.2
          exact (hlc.2.2.2 γ h2.2 h2.1 h1.1).2
      _ ≤ G.edges.card := hsum
  exact ⟨(Nat.le_div_iff_mul_le hΔ).mpr (by rw [Nat.mul_comm]; exact hα_mul),
         (Nat.le_div_iff_mul_le hΔ).mpr (by rw [Nat.mul_comm]; exact hβ_mul)⟩

/-- Dropping colors `a < b` from a full `(Δ + 2)`-coloring and relabeling the rest into `1 .. Δ`
gives a partial `Δ`-coloring whose uncolored edges are exactly the two matchings `colorClass a`
and `colorClass b`. -/
def dropTwoColoring {E : Type*} (a b : ℕ) (χ_comb : E → Option ℕ) (e : E) : Option ℕ :=
  match χ_comb e with
  | none => none
  | some c => if c = a ∨ c = b then none else some (relabelDropTwo a b c)

theorem dropTwoColoring_spec {V E : Type*} [DecidableEq E] {G : EdgeGraph V E} {Δ a b : ℕ}
    {χ_comb : E → Option ℕ}
    (hfull : G.IsFullColoring (Δ + 2) χ_comb) (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ Δ + 2) :
    G.IsPartialColoring Δ (dropTwoColoring a b χ_comb) ∧
    G.IsMatching (G.colorClass χ_comb a) ∧
    G.IsMatching (G.colorClass χ_comb b) ∧
    ∀ e ∈ G.edges, dropTwoColoring a b χ_comb e = none ↔
      e ∈ G.colorClass χ_comb a ∨ e ∈ G.colorClass χ_comb b := by
  refine ⟨⟨?_, ?_⟩, hfull.1.isMatching_colorClass a, hfull.1.isMatching_colorClass b, ?_⟩
  · intro e he c hc
    unfold dropTwoColoring at hc
    rcases Option.eq_none_or_eq_some (χ_comb e) with hn | ⟨d, hd⟩
    · rw [hn] at hc; simp at hc
    · rw [hd] at hc; dsimp only at hc
      split_ifs at hc with habd
      push Not at habd
      simp only [Option.some.injEq] at hc
      have hdb := hfull.1.1 e he d hd
      rw [← hc]
      exact relabelDropTwo_bounds ha hab hb hdb.1 hdb.2 habd.1 habd.2
  · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
    unfold dropTwoColoring at hc₁ hc₂
    rcases Option.eq_none_or_eq_some (χ_comb e₁) with hn₁ | ⟨d₁, hd₁⟩
    · rw [hn₁] at hc₁; simp at hc₁
    · rcases Option.eq_none_or_eq_some (χ_comb e₂) with hn₂ | ⟨d₂, hd₂⟩
      · rw [hn₂] at hc₂; simp at hc₂
      · rw [hd₁] at hc₁; rw [hd₂] at hc₂; dsimp only at hc₁ hc₂
        split_ifs at hc₁ hc₂ with h1 h2
        push Not at h1 h2
        simp only [Option.some.injEq] at hc₁ hc₂
        have hdeq := relabelDropTwo_inj hab h1.1 h1.2 h2.1 h2.2 (hc₁.trans hc₂.symm)
        exact hfull.1.2 e₁ he₁ e₂ he₂ hne hadj d₁ hd₁ (hdeq ▸ hd₂)
  · intro e he
    simp only [dropTwoColoring, mem_colorClass]
    rcases Option.eq_none_or_eq_some (χ_comb e) with hn | ⟨d, hd⟩
    · exact absurd hn (hfull.2 e he)
    · rw [hd]; dsimp only
      by_cases habd : d = a ∨ d = b
      · simp [habd, he]
      · simp only [habd, ↓reduceIte, reduceCtorEq, false_iff]
        push Not at habd
        rintro (⟨_, hda⟩ | ⟨_, hdb⟩)
        · exact habd.1 (Option.some.inj hda)
        · exact habd.2 (Option.some.inj hdb)

/-! ### 3. Matching-decay iteration measure (`matchingIters`) -/

theorem mul_pred_div_lt {N u : ℕ} (hN : 1 ≤ N) (hu : 0 < u) :
    u * (N - 1) / N < u :=
  Nat.div_lt_of_lt_mul (by
    have h1 : u * (N - 1) + u = u * N := by
      have : N - 1 + 1 = N := by omega
      calc u * (N - 1) + u = u * (N - 1 + 1) := by ring
        _ = u * N := by rw [this]
    rw [Nat.mul_comm N u]; omega)

/-- Exact decreasing iteration measure for `extendMatching`: maximum number of Lemma 3.2 calls
needed from a matching of size `u` when each call reduces `u` to at most
`⌊u * (20 * Δ - 1) / (20 * Δ)⌋`. -/
def matchingIters (Δ : ℕ) : ℕ → ℕ
  | 0 => 0
  | u + 1 =>
    if h : 1 ≤ Δ then
      have _hlt : (u + 1) * (20 * Δ - 1) / (20 * Δ) < u + 1 :=
        mul_pred_div_lt (by omega) (Nat.succ_pos u)
      matchingIters Δ ((u + 1) * (20 * Δ - 1) / (20 * Δ)) + 1
    else
      0
termination_by u => u

theorem matchingIters_zero (Δ : ℕ) : matchingIters Δ 0 = 0 := by
  simp [matchingIters]

theorem matchingIters_pos {Δ u : ℕ} (hΔ : 1 ≤ Δ) (hu : 0 < u) : 0 < matchingIters Δ u := by
  cases u with
  | zero => omega
  | succ k => unfold matchingIters; simp [hΔ]

theorem matchingIters_mono {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ {u₁ u₂ : ℕ}, u₁ ≤ u₂ → matchingIters Δ u₁ ≤ matchingIters Δ u₂ := by
  intro u₁ u₂
  induction u₂ using Nat.strong_induction_on generalizing u₁ with
  | _ u₂ ih =>
    intro hle
    cases u₁ with
    | zero => rw [matchingIters_zero]; exact Nat.zero_le _
    | succ k₁ =>
      cases u₂ with
      | zero => omega
      | succ k₂ =>
        unfold matchingIters
        simp only [hΔ, ↓reduceDIte]
        have hstep : (k₁ + 1) * (20 * Δ - 1) / (20 * Δ) ≤ (k₂ + 1) * (20 * Δ - 1) / (20 * Δ) :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ hle)
        have hlt : (k₂ + 1) * (20 * Δ - 1) / (20 * Δ) < k₂ + 1 :=
          mul_pred_div_lt (by omega) (Nat.succ_pos k₂)
        exact Nat.add_le_add_right (ih _ hlt hstep) 1

/-- Strict decrease of `matchingIters` after one Lemma 3.2 call coloring `c` edges with
`u ≤ 20 * Δ * c`, `1 ≤ c`, and `u' + c ≤ u`. -/
theorem matchingIters_step_lt {Δ u u' c : ℕ} (hΔ : 1 ≤ Δ) (hu : 0 < u)
    (hsub : u' + c ≤ u) (hprog : u ≤ 20 * Δ * c) :
    matchingIters Δ u' < matchingIters Δ u := by
  cases u with
  | zero => omega
  | succ k =>
    have hmul : 20 * Δ * u' ≤ (k + 1) * (20 * Δ - 1) := by
      have h1 : 20 * Δ * u' + 20 * Δ * c ≤ 20 * Δ * (k + 1) := by
        rw [← Nat.mul_add]; exact Nat.mul_le_mul_left _ hsub
      have h2 : (k + 1) * (20 * Δ - 1) + (k + 1) = 20 * Δ * (k + 1) := by
        have hN : 20 * Δ - 1 + 1 = 20 * Δ := by omega
        calc (k + 1) * (20 * Δ - 1) + (k + 1)
            = (k + 1) * (20 * Δ - 1 + 1) := by ring
          _ = 20 * Δ * (k + 1) := by rw [hN, Nat.mul_comm]
      omega
    have hdiv : u' ≤ (k + 1) * (20 * Δ - 1) / (20 * Δ) :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact hmul)
    have hle := matchingIters_mono hΔ hdiv
    conv_rhs => unfold matchingIters
    simp only [hΔ, ↓reduceDIte]
    omega

private theorem matchingIters_geom {Δ : ℕ} (hΔ : 1 ≤ Δ) :
    ∀ u : ℕ, 0 < matchingIters Δ u →
      (20 * Δ) ^ (matchingIters Δ u - 1) ≤ (20 * Δ - 1) ^ (matchingIters Δ u - 1) * u := by
  intro u
  induction u using Nat.strong_induction_on with
  | _ u ih =>
    intro hpos
    cases u with
    | zero => rw [matchingIters_zero] at hpos; omega
    | succ k =>
      set u' := (k + 1) * (20 * Δ - 1) / (20 * Δ)
      have heq : matchingIters Δ (k + 1) = matchingIters Δ u' + 1 := by
        conv_lhs => unfold matchingIters
        simp only [hΔ, ↓reduceDIte]
        rfl
      rw [heq, Nat.add_sub_cancel]
      by_cases hu'0 : matchingIters Δ u' = 0
      · rw [hu'0, pow_zero, pow_zero, one_mul]; exact Nat.succ_pos k
      · have hlt : u' < k + 1 := mul_pred_div_lt (by omega) (Nat.succ_pos k)
        have hih := ih u' hlt (by omega)
        have hmul_div : 20 * Δ * u' ≤ (k + 1) * (20 * Δ - 1) := Nat.mul_div_le _ _
        have hm := matchingIters Δ u'
        have hp1 : (20 * Δ) ^ matchingIters Δ u' = (20 * Δ) ^ (matchingIters Δ u' - 1) * (20 * Δ) := by
          have : matchingIters Δ u' = (matchingIters Δ u' - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        have hp2 : (20 * Δ - 1) ^ matchingIters Δ u' =
            (20 * Δ - 1) ^ (matchingIters Δ u' - 1) * (20 * Δ - 1) := by
          have : matchingIters Δ u' = (matchingIters Δ u' - 1) + 1 := by omega
          conv_lhs => rw [this, pow_succ]
        calc (20 * Δ) ^ matchingIters Δ u'
            = (20 * Δ) ^ (matchingIters Δ u' - 1) * (20 * Δ) := hp1
          _ ≤ ((20 * Δ - 1) ^ (matchingIters Δ u' - 1) * u') * (20 * Δ) :=
              Nat.mul_le_mul_right _ hih
          _ = (20 * Δ - 1) ^ (matchingIters Δ u' - 1) * (20 * Δ * u') := by ring
          _ ≤ (20 * Δ - 1) ^ (matchingIters Δ u' - 1) * ((k + 1) * (20 * Δ - 1)) :=
              Nat.mul_le_mul_left _ hmul_div
          _ = (20 * Δ - 1) ^ matchingIters Δ u' * (k + 1) := by rw [hp2]; ring

private theorem pow_add_mul_le_succ_pow' (a : ℕ) :
    ∀ n : ℕ, 1 ≤ n → a ^ n + n * a ^ (n - 1) ≤ (a + 1) ^ n
  | 0, h => by omega
  | 1, _ => by simp
  | k + 2, _ => by
    have ih := pow_add_mul_le_succ_pow' a (k + 1) (by omega)
    have hmul := Nat.mul_le_mul_right (a + 1) ih
    have hexp : (a + 1) ^ (k + 2) = (a + 1) ^ (k + 1) * (a + 1) := pow_succ (a + 1) (k + 1)
    have hpow1 : a ^ (k + 2) = a ^ (k + 1) * a := pow_succ a (k + 1)
    have hpow2 : a ^ (k + 1) = a ^ k * a := pow_succ a k
    rw [show k + 2 - 1 = k + 1 by omega, hexp]
    have hcalc : a ^ (k + 2) + (k + 2) * a ^ (k + 1) ≤
        (a ^ (k + 1) + (k + 1) * a ^ k) * (a + 1) := by
      rw [hpow1, hpow2]
      have h1 : (a ^ k * a + (k + 1) * a ^ k) * (a + 1) =
          a ^ k * a * a + (k + 2) * (a ^ k * a) + (k + 1) * a ^ k := by ring
      omega
    exact le_trans hcalc hmul

private theorem two_mul_pred_pow_le_pow' {N : ℕ} (hN : 2 ≤ N) : 2 * (N - 1) ^ N ≤ N ^ N := by
  have h := pow_add_mul_le_succ_pow' (N - 1) N (by omega)
  have hN_eq : N - 1 + 1 = N := by omega
  rw [hN_eq] at h
  have h1 : (N - 1) ^ N = (N - 1) ^ (N - 1) * (N - 1) := by rw [← pow_succ, hN_eq]
  have h2 : 2 * (N - 1) ^ N ≤ (N - 1) ^ N + N * (N - 1) ^ (N - 1) := by
    have : (N - 1) * (N - 1) ^ (N - 1) ≤ N * (N - 1) ^ (N - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_comm] at h1; omega
  exact le_trans h2 h

/-- `O(Δ · log n)` upper bound on `matchingIters Δ u` for any matching of size `u ≤ max n 2`. -/
theorem matchingIters_le {Δ u n : ℕ} (hΔ : 1 ≤ Δ) (hu : u ≤ max n 2) :
    matchingIters Δ u ≤ 20 * Δ * (Nat.log 2 (max n 2) + 1) := by
  by_contra hgt
  push Not at hgt
  set N := 20 * Δ
  set L := Nat.log 2 (max n 2) + 1
  have hN2 : 2 ≤ N := by omega
  have hpos : 0 < matchingIters Δ u := by omega
  have hgeom := matchingIters_geom hΔ u hpos
  have hmono : N ^ (N * L) ≤ (N - 1) ^ (N * L) * u := by
    have hdiff : N * L + (matchingIters Δ u - 1 - N * L) = matchingIters Δ u - 1 := by omega
    have hpow_le : (N - 1) ^ (matchingIters Δ u - 1 - N * L) ≤ N ^ (matchingIters Δ u - 1 - N * L) :=
      Nat.pow_le_pow_left (by omega) _
    have h1 : N ^ (N * L) * N ^ (matchingIters Δ u - 1 - N * L) ≤
        ((N - 1) ^ (N * L) * (N - 1) ^ (matchingIters Δ u - 1 - N * L)) * u := by
      rw [← pow_add, ← pow_add, hdiff]; exact hgeom
    have h2 : ((N - 1) ^ (N * L) * (N - 1) ^ (matchingIters Δ u - 1 - N * L)) * u ≤
        ((N - 1) ^ (N * L) * u) * N ^ (matchingIters Δ u - 1 - N * L) := by
      calc ((N - 1) ^ (N * L) * (N - 1) ^ (matchingIters Δ u - 1 - N * L)) * u
          = ((N - 1) ^ (N * L) * u) * (N - 1) ^ (matchingIters Δ u - 1 - N * L) := by ring
        _ ≤ ((N - 1) ^ (N * L) * u) * N ^ (matchingIters Δ u - 1 - N * L) :=
            Nat.mul_le_mul_left _ hpow_le
    exact Nat.le_of_mul_le_mul_right (le_trans h1 h2) (pow_pos (by omega : 0 < N) _)
  have h2L : 2 ^ L * (N - 1) ^ (N * L) ≤ N ^ (N * L) := by
    rw [pow_mul (N - 1) N L, pow_mul N N L, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pred_pow_le_pow' hN2) L
  have hult : u < 2 ^ L :=
    lt_of_le_of_lt hu (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (max n 2))
  have hstrict : (N - 1) ^ (N * L) * u < (N - 1) ^ (N * L) * 2 ^ L :=
    Nat.mul_lt_mul_of_pos_left hult (pow_pos (by omega : 0 < N - 1) _)
  rw [Nat.mul_comm] at h2L
  omega

/-! ### 4. Probabilistic recursion rule (`meetsP_of_below`) and union-bound / space arithmetic -/

/-- Structural induction rule for recursive `MeetsP` procedures, mirroring `WordRAM.meets_of_below`. -/
theorem meetsP_of_below {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {δ : α → List ℕ → ENNReal} {body : Stmt}
    (μ : α → List ℕ → ℕ) (hproc : p.procs[f]? = some body)
    (hstep : ∀ N, MeetsP w p f (S.below μ N) δ → MeetsP w p f (S.below μ (N + 1)) δ) :
    MeetsP w p f S δ := by
  have hall : ∀ N, MeetsP w p f (S.below μ N) δ := by
    intro N
    induction N with
    | zero =>
      refine ⟨body, hproc, fun x args =>
        TriP.mono_pre (TriP.pure_pre fun h => absurd h (Nat.not_lt_zero _))
          fun ρ => le_of_eq (mul_left_comm _ _ _)⟩
    | succ N ih => exact hstep N ih
  refine ⟨body, hproc, fun x args => ?_⟩
  refine ((hall (μ x args + 1)).triP hproc x args).mono_pre fun ρ => ?_
  exact le_trans (Assn.le_pure_mul (Nat.lt_succ_self _) le_rfl) (le_of_eq (mul_left_comm _ _ _))

/-- Total Lemma 3.2 call count across the recursion tree is bounded by `(max n 2) ^ 10` for any
simple graph (`m ≤ n * n`, `Δ ≤ n`). -/
theorem sec3_total_calls_le_pow {n m Δ : ℕ} (hm : m ≤ n * n) (hΔ : Δ ≤ n) :
    40 * m * (Nat.log 2 (max n 2) + 1) * Nat.clog 2 Δ ≤ (max n 2) ^ 10 := by
  set N := max n 2
  have hN2 : 2 ≤ N := le_max_right n 2
  have hnN : n ≤ N := le_max_left n 2
  have hmN : m ≤ N ^ 2 := by
    calc m ≤ n * n := hm
      _ ≤ N * N := Nat.mul_le_mul hnN hnN
      _ = N ^ 2 := (sq N).symm
  have hlog : Nat.log 2 N + 1 ≤ N := by
    have hlt : Nat.log 2 N < N := Nat.log_lt_self 2 (by omega)
    omega
  have hclog : Nat.clog 2 Δ ≤ N := by
    by_cases h0 : Δ ≤ 1
    · have : Nat.clog 2 Δ = 0 := by interval_cases Δ <;> simp
      omega
    · have h1 : Δ ≤ 2 ^ Δ := Nat.le_of_lt Nat.lt_two_pow_self
      exact le_trans ((Nat.clog_le_iff_le_pow (by norm_num)).mpr h1) (le_trans hΔ hnN)
  have h40 : 40 ≤ N ^ 6 := by
    calc 40 ≤ 2 ^ 6 := by norm_num
      _ ≤ N ^ 6 := Nat.pow_le_pow_left hN2 6
  calc 40 * m * (Nat.log 2 N + 1) * Nat.clog 2 Δ
      ≤ N ^ 6 * N ^ 2 * N * N :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h40 hmN) hlog) hclog
    _ = N ^ 10 := by ring

/-- Union bound over `C ≤ (max n 2) ^ 10` Lemma 3.2 calls at confidence `d + 10`. -/
theorem sec3_union_bound_le_inv_pow {n C d : ℕ} (hC : C ≤ (max n 2) ^ 10) :
    (C : ENNReal) * (((max n 2 : ℕ) : ENNReal) ^ (d + 10))⁻¹ ≤
      (((max n 2 : ℕ) : ENNReal) ^ d)⁻¹ := by
  set N : ℕ := max n 2
  have hN0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNtop : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hC_le : (C : ENNReal) ≤ (N : ENNReal) ^ 10 := by exact_mod_cast hC
  have h10_ne0 : ((N : ENNReal) ^ 10) ≠ 0 := pow_ne_zero 10 hN0
  have h10_netop : ((N : ENNReal) ^ 10) ≠ ⊤ := ENNReal.pow_ne_top hNtop
  calc (C : ENNReal) * (((N : ENNReal) ^ (d + 10))⁻¹)
      ≤ (N : ENNReal) ^ 10 * (((N : ENNReal) ^ (d + 10))⁻¹) := by gcongr
    _ = (N : ENNReal) ^ 10 * (((N : ENNReal) ^ d * (N : ENNReal) ^ 10)⁻¹) := by rw [pow_add]
    _ = (N : ENNReal) ^ 10 * (((N : ENNReal) ^ 10)⁻¹ * ((N : ENNReal) ^ d)⁻¹) := by
        rw [ENNReal.mul_inv (Or.inl (pow_ne_zero d hN0)) (Or.inl (ENNReal.pow_ne_top hNtop)),
          mul_comm (((N : ENNReal) ^ d)⁻¹)]
    _ = ((N : ENNReal) ^ 10 * ((N : ENNReal) ^ 10)⁻¹) * ((N : ENNReal) ^ d)⁻¹ := by ring
    _ = 1 * ((N : ENNReal) ^ d)⁻¹ := by rw [ENNReal.mul_inv_cancel h10_ne0 h10_netop]
    _ = ((N : ENNReal) ^ d)⁻¹ := one_mul _

/-- Reusable workspace size carved once at the top of Theorem 3.1 (returned 100% zeroed at
every recursive level):
`u1Len (1) + u2Len (1) + out2 (2) + cnt (n + 3) + locU/locV/u1Buf/u2Buf (4 * m) +
bipBaseSpace n m n + l32Cfg.scratchBound n m`. -/
def bipWorkSize (l32Cfg : Lemma32Cfg) (n m : ℕ) : ℕ :=
  (n + 7) + 4 * m + bipBaseSpace n m n + l32Cfg.scratchBound n m

/-- Total memory addresses used by Theorem 3.1 on a graph with `n` vertices and `m` edges:
input `(2 * m + 2)` + `sub (m)` + `col (m)` + `head (n + 1)` + `deg (n)` +
`pool (50 * m + 25 * n + 45)` (upper-bounding `eulerPoolSize 25 20 m (Nat.clog 2 n + 1)`) +
`work (bipWorkSize l32Cfg n m)`. -/
def bipTotalSpace (l32Cfg : Lemma32Cfg) (n m : ℕ) : ℕ :=
  (2 * m + 2) + m + m + (n + 1) + n + (50 * m + 25 * n + 45) + bipWorkSize l32Cfg n m

/-- Fixed word-size constant `c` depending only on `l32Cfg` so that `bipTotalSpace`,
`l32Cfg.wordBound`, and all intermediate values fit strictly below `2 ^ wordSize c (encodeGraph n es)`. -/
def bipWordSizeC (l32Cfg : Lemma32Cfg) : ℕ :=
  max (max l32Cfg.scratchExp l32Cfg.wordExp) 2 +
    (Nat.log 2 (l32Cfg.scratchCoeff + l32Cfg.wordCoeff + 200) + 2)

theorem bipWordSizeC_ge_four (l32Cfg : Lemma32Cfg) : 4 ≤ bipWordSizeC l32Cfg := by
  unfold bipWordSizeC
  have h1 : 2 ≤ max (max l32Cfg.scratchExp l32Cfg.wordExp) 2 := le_max_right _ _
  have h2 : 0 ≤ Nat.log 2 (l32Cfg.scratchCoeff + l32Cfg.wordCoeff + 200) := Nat.zero_le _
  omega

/-- Lower bound on `encodeGraph`'s size parameter `N = input.length + input.foldr max 0 + 2`. -/
theorem encodeGraph_N_ge_add (n : ℕ) (es : List (Fin n × Fin n)) :
    n + es.length + 2 ≤ (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 2 := by
  have hlen : (encodeGraph n es).length = 2 * es.length + 2 := by
    unfold encodeGraph
    have hf : (es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).length = 2 * es.length := by
      induction es with
      | nil => simp
      | cons _ tl ih => simp [ih]; omega
    simp [hf]
  have hmax : n ≤ (encodeGraph n es).foldr max 0 := by simp [encodeGraph]
  omega

theorem bipTotalSpace_lt_two_pow_wordSize (l32Cfg : Lemma32Cfg) {c : ℕ}
    (hc : bipWordSizeC l32Cfg ≤ c) (n : ℕ) (es : List (Fin n × Fin n)) :
    bipTotalSpace l32Cfg n es.length + 100 < 2 ^ wordSize c (encodeGraph n es) ∧
    (∀ m' Δ', m' ≤ es.length → Δ' ≤ n →
      l32Cfg.wordBound n m' Δ' < 2 ^ wordSize c (encodeGraph n es)) := by
  set m := es.length
  set x := encodeGraph n es
  set N := x.length + x.foldr max 0 + 2
  set E := max (max l32Cfg.scratchExp l32Cfg.wordExp) 2
  set K := l32Cfg.scratchCoeff + l32Cfg.wordCoeff + 200
  have hN_ge : n + m + 2 ≤ N := encodeGraph_N_ge_add n es
  have hN_ge2 : 2 ≤ N := by omega
  have hK_lt : K < N ^ (Nat.log 2 K + 2) := by
    have h1 : K < 2 ^ (Nat.log 2 K + 1) := Nat.lt_pow_succ_log_self (by norm_num) K
    have h2 : 2 ^ (Nat.log 2 K + 1) ≤ N ^ (Nat.log 2 K + 1) := Nat.pow_le_pow_left hN_ge2 _
    have h3 : N ^ (Nat.log 2 K + 1) ≤ N ^ (Nat.log 2 K + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc_pos : 1 ≤ c := le_trans (by omega) (le_trans (bipWordSizeC_ge_four l32Cfg) hc)
  have hpow_c : N ^ c < 2 ^ wordSize c x := pow_lt_two_pow_wordSize hc_pos x
  have hKE_lt : K * N ^ E < 2 ^ wordSize c x := by
    have h1 : K * N ^ E < N ^ (Nat.log 2 K + 2) * N ^ E :=
      Nat.mul_lt_mul_of_pos_right hK_lt (pow_pos (by omega) E)
    have h2 : N ^ (Nat.log 2 K + 2) * N ^ E = N ^ (E + (Nat.log 2 K + 2)) := by
      rw [← pow_add, Nat.add_comm]
    have h3 : N ^ (E + (Nat.log 2 K + 2)) ≤ N ^ c :=
      Nat.pow_le_pow_right (by omega) hc
    omega
  have hE2 : (n + m + 2) ^ 2 ≤ N ^ E :=
    le_trans (Nat.pow_le_pow_left hN_ge 2) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hEs : (n + m + 2) ^ l32Cfg.scratchExp ≤ N ^ E :=
    le_trans (Nat.pow_le_pow_left hN_ge _)
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hEw : (n + m + 2) ^ l32Cfg.wordExp ≤ N ^ E :=
    le_trans (Nat.pow_le_pow_left hN_ge _)
      (Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _)))
  constructor
  · have hscr : l32Cfg.scratchBound n m ≤ l32Cfg.scratchCoeff * N ^ E :=
      le_trans (l32Cfg.hscratch_poly n m) (Nat.mul_le_mul_left _ hEs)
    have hrest : bipTotalSpace l32Cfg n m + 100 - l32Cfg.scratchBound n m ≤ 200 * N ^ E := by
      have hsq : n * n + 100 * n + 100 * m + 200 ≤ 200 * (n + m + 2) ^ 2 := by nlinarith
      have hts : bipTotalSpace l32Cfg n m + 100 - l32Cfg.scratchBound n m ≤
          n * n + 100 * n + 100 * m + 200 := by
        unfold bipTotalSpace bipWorkSize bipBaseSpace
        omega
      exact le_trans hts (le_trans hsq (Nat.mul_le_mul_left 200 hE2))
    have hle : bipTotalSpace l32Cfg n m + 100 ≤ K * N ^ E := by
      have hsum : l32Cfg.scratchCoeff * N ^ E + 200 * N ^ E ≤ K * N ^ E := by
        rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
      have hsub : l32Cfg.scratchBound n m ≤ bipTotalSpace l32Cfg n m + 100 := by
        unfold bipTotalSpace bipWorkSize; omega
      omega
    exact lt_of_le_of_lt hle hKE_lt
  · intro m' Δ' hm' hΔ'
    have h1 : l32Cfg.wordBound n m' Δ' ≤ l32Cfg.wordCoeff * (n + m + 2) ^ l32Cfg.wordExp :=
      le_trans (l32Cfg.hword_poly n m' Δ' hΔ')
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
    have h2 : l32Cfg.wordCoeff * (n + m + 2) ^ l32Cfg.wordExp ≤ K * N ^ E :=
      Nat.mul_le_mul (by omega) hEw
    exact lt_of_le_of_lt (le_trans h1 h2) hKE_lt

end Sec3Top

end Vizing
