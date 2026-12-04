module

public import Vizing.Statement.Graph
public import Vizing.Statement.Multigraph
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import WordRAM.Std.Adjacency

/-!
# Subgraphs, multigraph degree and multiplicity helpers

This file defines subgraphs given as lists of edge indices into a base edge list
`es : List (Fin n × Fin n)`, together with helpers relating `subgraphEdges`, `multiDegree`,
`multiMaxDegree`, `edgeMultiplicity`, `maxEdgeMultiplicity`, and bipartite edge lists.

It also connects `IsEdgeList G es` for a `SimpleGraph (Fin n)` to the multigraph quantities
(`multiDegree`, `multiMaxDegree`, `edgeMultiplicity`, `maxEdgeMultiplicity`, `IsBipartiteEdges`),
and records the `K₃` (and general `K_{4r+3}`) counterexample showing that partitioning a non-bipartite
graph into two edge-disjoint subgraphs with `Δ(Gᵢ) ≤ ⌈Δ/2⌉` is impossible in general.
-/

@[expose] public section

namespace Vizing

/-! ### Subgraph edge lists and integer edge lists -/

/-- The edges of the subgraph given by the list `sub` of edge positions in `es`.
Positions out of bounds are ignored (for valid subgraphs, every entry is `< es.length`). -/
def subgraphEdges {n : ℕ} (es : List (Fin n × Fin n)) (sub : List ℕ) : List (Fin n × Fin n) :=
  sub.filterMap fun i => es[i]?

/-- Forget the `Fin n` proof on the endpoints of `es`, matching `WordRAM.Std.edgeCells`. -/
def toNatEdges {n : ℕ} (es : List (Fin n × Fin n)) : List (ℕ × ℕ) :=
  es.map fun e => (e.1.val, e.2.val)

/-- A multigraph edge list is bipartite if its vertices have a 2-coloring with no monochromatic
edge. -/
def IsBipartiteEdges {n : ℕ} (es : List (Fin n × Fin n)) : Prop :=
  ∃ side : Fin n → Bool, ∀ e ∈ es, side e.1 ≠ side e.2

theorem edgeCells_toNatEdges {n : ℕ} (es : List (Fin n × Fin n)) :
    WordRAM.Std.edgeCells (toNatEdges es) = es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [toNatEdges, List.map_cons, WordRAM.Std.edgeCells, List.flatMap_cons] at ih ⊢
    rw [ih]

theorem encodeGraph_eq {n : ℕ} (es : List (Fin n × Fin n)) :
    encodeGraph n es = n :: es.length :: WordRAM.Std.edgeCells (toNatEdges es) := by
  rw [encodeGraph, edgeCells_toNatEdges]

@[simp]
theorem length_toNatEdges {n : ℕ} (es : List (Fin n × Fin n)) :
    (toNatEdges es).length = es.length := by
  simp [toNatEdges]

theorem toNatEdges_getD {n : ℕ} {es : List (Fin n × Fin n)} {i : ℕ} (hi : i < es.length) :
    ((toNatEdges es).getD i (0, 0)).1 = (es[i]).1.val ∧
      ((toNatEdges es).getD i (0, 0)).2 = (es[i]).2.val := by
  rw [List.getD_eq_getElem _ _ (by simp [hi])]
  simp [toNatEdges]

theorem toNatEdges_lt {n : ℕ} {es : List (Fin n × Fin n)} {x : ℕ × ℕ} (hx : x ∈ toNatEdges es) :
    x.1 < n ∧ x.2 < n := by
  simp only [toNatEdges, List.mem_map] at hx
  obtain ⟨e, _, rfl⟩ := hx
  exact ⟨e.1.isLt, e.2.isLt⟩

/-! ### Basic properties of `subgraphEdges` -/

@[simp]
theorem subgraphEdges_nil {n : ℕ} (es : List (Fin n × Fin n)) :
    subgraphEdges es [] = [] := rfl

@[simp]
theorem subgraphEdges_cons_of_lt {n : ℕ} {es : List (Fin n × Fin n)} {i : ℕ} (hi : i < es.length)
    (sub : List ℕ) :
    subgraphEdges es (i :: sub) = es[i] :: subgraphEdges es sub := by
  simp [subgraphEdges, hi]

@[simp]
theorem subgraphEdges_append {n : ℕ} (es : List (Fin n × Fin n)) (sub₁ sub₂ : List ℕ) :
    subgraphEdges es (sub₁ ++ sub₂) = subgraphEdges es sub₁ ++ subgraphEdges es sub₂ := by
  simp [subgraphEdges]

theorem subgraphEdges_length {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ i ∈ sub, i < es.length) :
    (subgraphEdges es sub).length = sub.length := by
  induction sub with
  | nil => rfl
  | cons i sub ih =>
    have hi : i < es.length := hsub i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ sub, j < es.length := fun j hj => hsub j (List.mem_cons_of_mem _ hj)
    rw [subgraphEdges_cons_of_lt hi, List.length_cons, List.length_cons, ih hrest]

theorem subgraphEdges_getElem {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ i ∈ sub, i < es.length) {k : ℕ} (hk : k < sub.length) :
    (subgraphEdges es sub)[k]'(by rw [subgraphEdges_length hsub]; exact hk) =
      es[sub[k]]'(hsub _ (List.getElem_mem hk)) := by
  induction sub generalizing k with
  | nil => simp at hk
  | cons i sub ih =>
    have hi : i < es.length := hsub i (List.mem_cons_self ..)
    have hrest : ∀ j ∈ sub, j < es.length := fun j hj => hsub j (List.mem_cons_of_mem _ hj)
    cases k with
    | zero => simp [hi]
    | succ k =>
      simp only [subgraphEdges_cons_of_lt hi, List.getElem_cons_succ]
      exact ih hrest (by simpa using hk)

theorem subgraphEdges_perm {n : ℕ} (es : List (Fin n × Fin n)) {sub₁ sub₂ : List ℕ}
    (hp : sub₁.Perm sub₂) :
    (subgraphEdges es sub₁).Perm (subgraphEdges es sub₂) :=
  hp.filterMap _

theorem subgraphEdges_range {n : ℕ} (es : List (Fin n × Fin n)) :
    subgraphEdges es (List.range es.length) = es := by
  have hsub : ∀ i ∈ List.range es.length, i < es.length := fun i hi => List.mem_range.1 hi
  refine List.ext_getElem (by rw [subgraphEdges_length hsub, List.length_range]) fun k hk _ => ?_
  rw [subgraphEdges_length hsub, List.length_range] at hk
  rw [subgraphEdges_getElem hsub (by simpa using hk)]
  simp

theorem isLoopless_subgraphEdges {n : ℕ} {es : List (Fin n × Fin n)} (hl : IsLoopless es)
    (sub : List ℕ) : IsLoopless (subgraphEdges es sub) := by
  intro e he
  simp only [subgraphEdges, List.mem_filterMap] at he
  obtain ⟨i, _, hi⟩ := he
  exact hl e (List.mem_of_getElem? hi)

theorem isBipartiteEdges_subgraphEdges {n : ℕ} {es : List (Fin n × Fin n)}
    (hb : IsBipartiteEdges es) (sub : List ℕ) : IsBipartiteEdges (subgraphEdges es sub) := by
  obtain ⟨side, hside⟩ := hb
  refine ⟨side, fun e he => ?_⟩
  simp only [subgraphEdges, List.mem_filterMap] at he
  obtain ⟨i, _, hi⟩ := he
  exact hside e (List.mem_of_getElem? hi)

/-! ### Degrees and multiplicities on lists -/

theorem multiDegree_nil {n : ℕ} (v : Fin n) : multiDegree ([] : List (Fin n × Fin n)) v = 0 := rfl

theorem multiDegree_cons {n : ℕ} (e : Fin n × Fin n) (es : List (Fin n × Fin n)) (v : Fin n) :
    multiDegree (e :: es) v = (if e.1 = v ∨ e.2 = v then 1 else 0) + multiDegree es v := by
  simp only [multiDegree, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

theorem multiDegree_append {n : ℕ} (es₁ es₂ : List (Fin n × Fin n)) (v : Fin n) :
    multiDegree (es₁ ++ es₂) v = multiDegree es₁ v + multiDegree es₂ v := by
  simp [multiDegree, List.countP_append]

theorem multiDegree_perm {n : ℕ} {es₁ es₂ : List (Fin n × Fin n)} (hp : es₁.Perm es₂) (v : Fin n) :
    multiDegree es₁ v = multiDegree es₂ v :=
  hp.countP_eq _

theorem edgeMultiplicity_nil {n : ℕ} (u v : Fin n) :
    edgeMultiplicity ([] : List (Fin n × Fin n)) u v = 0 := rfl

theorem edgeMultiplicity_cons {n : ℕ} (e : Fin n × Fin n) (es : List (Fin n × Fin n))
    (u v : Fin n) :
    edgeMultiplicity (e :: es) u v =
      (if s(e.1, e.2) = s(u, v) then 1 else 0) + edgeMultiplicity es u v := by
  simp only [edgeMultiplicity, List.countP_cons, decide_eq_true_eq]
  split_ifs <;> omega

theorem edgeMultiplicity_append {n : ℕ} (es₁ es₂ : List (Fin n × Fin n)) (u v : Fin n) :
    edgeMultiplicity (es₁ ++ es₂) u v =
      edgeMultiplicity es₁ u v + edgeMultiplicity es₂ u v := by
  simp [edgeMultiplicity, List.countP_append]

theorem edgeMultiplicity_perm {n : ℕ} {es₁ es₂ : List (Fin n × Fin n)} (hp : es₁.Perm es₂)
    (u v : Fin n) :
    edgeMultiplicity es₁ u v = edgeMultiplicity es₂ u v :=
  hp.countP_eq _

theorem edgeMultiplicity_symm {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) :
    edgeMultiplicity es u v = edgeMultiplicity es v u := by
  simp [edgeMultiplicity, Sym2.eq_swap]

theorem foldr_max_le_iff {l : List ℕ} {k : ℕ} :
    l.foldr max 0 ≤ k ↔ ∀ x ∈ l, x ≤ k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem le_foldr_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) :
    x ≤ l.foldr max 0 :=
  foldr_max_le_iff.1 le_rfl x hx

theorem multiDegree_le_multiMaxDegree {n : ℕ} (es : List (Fin n × Fin n)) (v : Fin n) :
    multiDegree es v ≤ multiMaxDegree es := by
  apply le_foldr_max_of_mem
  exact List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩

theorem multiMaxDegree_le_iff {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) :
    multiMaxDegree es ≤ k ↔ ∀ v : Fin n, multiDegree es v ≤ k := by
  rw [multiMaxDegree, foldr_max_le_iff]
  constructor
  · intro h v; exact h _ (List.mem_map.2 ⟨v, List.mem_finRange v, rfl⟩)
  · intro h x hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.1 hx
    exact h v

theorem multiMaxDegree_perm {n : ℕ} {es₁ es₂ : List (Fin n × Fin n)} (hp : es₁.Perm es₂) :
    multiMaxDegree es₁ = multiMaxDegree es₂ := by
  apply Nat.le_antisymm
  · rw [multiMaxDegree_le_iff]; intro v; rw [multiDegree_perm hp]; exact multiDegree_le_multiMaxDegree es₂ v
  · rw [multiMaxDegree_le_iff]; intro v; rw [← multiDegree_perm hp]; exact multiDegree_le_multiMaxDegree es₁ v

theorem multiMaxDegree_eq_zero_iff {n : ℕ} (es : List (Fin n × Fin n)) :
    multiMaxDegree es = 0 ↔ es = [] := by
  constructor
  · intro h
    cases es with
    | nil => rfl
    | cons e es =>
      have h0 : multiDegree (e :: es) e.1 ≤ 0 := (multiMaxDegree_le_iff _ 0).1 (le_of_eq h) e.1
      rw [multiDegree_cons] at h0
      simp at h0
  · rintro rfl
    rw [← Nat.le_zero, multiMaxDegree_le_iff]
    intro v; rfl

theorem edgeMultiplicity_le_maxEdgeMultiplicity {n : ℕ} (es : List (Fin n × Fin n)) (u v : Fin n) :
    edgeMultiplicity es u v ≤ maxEdgeMultiplicity es := by
  by_cases h : edgeMultiplicity es u v = 0
  · omega
  · have hpos : 0 < es.countP (fun e => s(e.1, e.2) = s(u, v)) := Nat.pos_of_ne_zero h
    rw [List.countP_pos_iff] at hpos
    obtain ⟨e, he, hseq⟩ := hpos
    simp only [decide_eq_true_eq] at hseq
    have heq : edgeMultiplicity es u v = edgeMultiplicity es e.1 e.2 := by
      simp only [edgeMultiplicity, hseq]
    rw [heq]
    apply le_foldr_max_of_mem
    exact List.mem_map.2 ⟨e, he, rfl⟩

theorem maxEdgeMultiplicity_le_iff {n : ℕ} (es : List (Fin n × Fin n)) (k : ℕ) :
    maxEdgeMultiplicity es ≤ k ↔ ∀ u v : Fin n, edgeMultiplicity es u v ≤ k := by
  constructor
  · intro h u v; exact (edgeMultiplicity_le_maxEdgeMultiplicity es u v).trans h
  · intro h
    rw [maxEdgeMultiplicity, foldr_max_le_iff]
    intro x hx
    obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
    exact h e.1 e.2

/-- Handshaking lemma for loopless multigraph edge lists: the sum of all vertex degrees equals
`2 * es.length`. -/
theorem sum_multiDegree {n : ℕ} {es : List (Fin n × Fin n)} (hl : IsLoopless es) :
    ((List.finRange n).map (multiDegree es)).sum = 2 * es.length := by
  induction es with
  | nil =>
    rw [show (List.finRange n).map (multiDegree []) = List.replicate n 0 by
      refine List.ext_getElem (by simp) fun i _ _ => by simp [multiDegree_nil]]
    simp
  | cons e es ih =>
    have he : e.1 ≠ e.2 := hl e (List.mem_cons_self ..)
    have hl' : IsLoopless es := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hstep :
        ((List.finRange n).map (multiDegree (e :: es))).sum =
          ((List.finRange n).map (fun v => if e.1 = v ∨ e.2 = v then 1 else 0)).sum +
            ((List.finRange n).map (multiDegree es)).sum := by
      clear ih hl hl' he
      induction (List.finRange n) with
      | nil => simp
      | cons v vs ihv =>
        simp only [List.map_cons, List.sum_cons, multiDegree_cons]
        omega
    rw [hstep, ih hl', List.length_cons]
    have hcount :
        ((List.finRange n).map (fun v => if e.1 = v ∨ e.2 = v then 1 else 0)).sum = 2 := by
      have hsum_eq :
          ((List.finRange n).map (fun v => if e.1 = v ∨ e.2 = v then 1 else 0)).sum =
            (List.finRange n).countP (fun v => e.1 = v ∨ e.2 = v) := by
        clear he
        induction (List.finRange n) with
        | nil => simp
        | cons v vs ihv =>
          simp only [List.map_cons, List.sum_cons, List.countP_cons, decide_eq_true_eq, ihv]
          split_ifs <;> omega
      rw [hsum_eq, List.countP_eq_length_filter]
      have hnodup : ((List.finRange n).filter (fun v => decide (e.1 = v ∨ e.2 = v))).Nodup :=
        (List.nodup_finRange n).filter _
      have hperm : ((List.finRange n).filter (fun v => decide (e.1 = v ∨ e.2 = v))).Perm [e.1, e.2] := by
        refine (List.perm_ext_iff_of_nodup hnodup (by simp [he])).2 fun v => ?_
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
          List.mem_cons, List.not_mem_nil, or_false]
        exact ⟨fun h => h.imp Eq.symm Eq.symm, fun h => h.imp Eq.symm Eq.symm⟩
      rw [hperm.length_eq]
      rfl
    omega

/-! ### Bridges to `SimpleGraph` -/

theorem isLoopless_of_isEdgeList {n : ℕ} {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)}
    (h : IsEdgeList G es) : IsLoopless es := by
  intro e he
  have hmem : s(e.1, e.2) ∈ G.edgeSet := (h.2 s(e.1, e.2)).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  exact G.ne_of_adj hmem

theorem isBipartiteEdges_of_isBipartite {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (hb : G.IsBipartite) (h : IsEdgeList G es) :
    IsBipartiteEdges es := by
  obtain ⟨c⟩ := hb
  refine ⟨fun v => decide (c v = 0), fun e he => ?_⟩
  have hadj : G.Adj e.1 e.2 := (h.2 s(e.1, e.2)).2 (List.mem_map.2 ⟨e, he, rfl⟩)
  have hne : c e.1 ≠ c e.2 := c.valid hadj
  have h1 : (c e.1).val = 0 ∨ (c e.1).val = 1 := by have := (c e.1).isLt; omega
  have h2 : (c e.2).val = 0 ∨ (c e.2).val = 1 := by have := (c e.2).isLt; omega
  have hne' : (c e.1).val ≠ (c e.2).val := fun h => hne (Fin.ext h)
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hne'
  · simp [Fin.ext_iff, h1, h2]
  · simp [Fin.ext_iff, h1, h2]
  · exact absurd (h1.trans h2.symm) hne'

theorem edgeMultiplicity_le_one_of_isEdgeList {n : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} (h : IsEdgeList G es) (u v : Fin n) :
    edgeMultiplicity es u v ≤ 1 := by
  rw [edgeMultiplicity, List.countP_eq_length_filter]
  have hnodup : (es.map fun e => s(e.1, e.2)).Nodup := h.1
  have h1 : ((es.filter fun e => decide (s(e.1, e.2) = s(u, v))).map fun e => s(e.1, e.2)).Nodup :=
    hnodup.sublist ((List.filter_sublist).map _)
  by_contra hgt
  have h2 : 2 ≤ (es.filter fun e => decide (s(e.1, e.2) = s(u, v))).length := by omega
  match hm : es.filter (fun e => decide (s(e.1, e.2) = s(u, v))) with
  | [] => rw [hm] at h2; simp at h2
  | [_] => rw [hm] at h2; simp at h2
  | a :: b :: rest =>
    rw [hm] at h1
    have ha : s(a.1, a.2) = s(u, v) := by
      have : a ∈ es.filter (fun e => decide (s(e.1, e.2) = s(u, v))) := by rw [hm]; simp
      simpa using (List.mem_filter.1 this).2
    have hb : s(b.1, b.2) = s(u, v) := by
      have : b ∈ es.filter (fun e => decide (s(e.1, e.2) = s(u, v))) := by rw [hm]; simp
      simpa using (List.mem_filter.1 this).2
    simp only [List.map_cons, List.nodup_cons, List.mem_cons] at h1
    exact h1.1 (Or.inl (ha.trans hb.symm))

theorem multiDegree_eq_simpleGraph_degree {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (h : IsEdgeList G es) (v : Fin n) :
    multiDegree es v = G.degree v := by
  rw [multiDegree, List.countP_eq_length_filter]
  have hnodup_map : ((es.filter fun e => decide (e.1 = v ∨ e.2 = v)).map fun e => s(e.1, e.2)).Nodup :=
    h.1.sublist ((List.filter_sublist).map _)
  have hlen : (es.filter fun e => decide (e.1 = v ∨ e.2 = v)).length =
      ((es.filter fun e => decide (e.1 = v ∨ e.2 = v)).map fun e => s(e.1, e.2)).toFinset.card := by
    rw [List.toFinset_card_of_nodup hnodup_map, List.length_map]
  rw [hlen, ← G.card_incidenceFinset_eq_degree]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq,
    SimpleGraph.mem_incidenceFinset]
  constructor
  · rintro ⟨e, ⟨he, hv⟩, rfl⟩
    refine ⟨(h.2 s(e.1, e.2)).2 (List.mem_map.2 ⟨e, he, rfl⟩), ?_⟩
    rcases hv with rfl | rfl <;> simp
  · rintro ⟨hxG, hvx⟩
    have hxmem : x ∈ es.map fun e => s(e.1, e.2) := (h.2 x).1 hxG
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hxmem
    refine ⟨e, ⟨he, ?_⟩, rfl⟩
    rcases Sym2.mem_iff.1 hvx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem multiMaxDegree_eq_simpleGraph_maxDegree {n : ℕ} {G : SimpleGraph (Fin n)}
    [DecidableRel G.Adj] {es : List (Fin n × Fin n)} (h : IsEdgeList G es) :
    multiMaxDegree es = G.maxDegree := by
  apply Nat.le_antisymm
  · rw [multiMaxDegree_le_iff]
    intro v
    rw [multiDegree_eq_simpleGraph_degree h]
    exact G.degree_le_maxDegree v
  · by_cases hn : n = 0
    · subst hn
      simp [SimpleGraph.maxDegree]
    · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
      obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
      rw [hv, ← multiDegree_eq_simpleGraph_degree h]
      exact multiDegree_le_multiMaxDegree es v

/-! ### Counterexample to `Δ(Gᵢ) ≤ ⌈Δ/2⌉` on general graphs -/

/-- Counterexample showing that for a general (non-bipartite) simple graph, partitioning into two
edge-disjoint subgraphs with `Δ(G₁), Δ(G₂) ≤ ⌈Δ/2⌉` is impossible in general: on the triangle `K₃`
(`Δ = 2`, `⌈Δ/2⌉ = 1`), any two-part partition of the `3` edges puts at least `2` edges in one
part, and any `2` edges of `K₃` share a vertex. More generally, on any `2k`-regular graph with an
odd number of edges (such as `K_{4r+3}` with `Δ = 4r + 2` and `m = (4r + 3)(2r + 1)`), forcing
`deg_{Gᵢ}(v) ≤ 2r + 1` makes `G₁` `(2r + 1)`-regular on `4r + 3` vertices, contradicting the
handshaking lemma. -/
theorem not_exists_ceil_half_partition_of_even_regular_odd_edges {n k : ℕ}
    {es : List (Fin n × Fin n)} (hl : IsLoopless es)
    (hreg : ∀ v : Fin n, multiDegree es v = 2 * k) (hodd : Odd es.length) :
    ¬ ∃ es₁ es₂ : List (Fin n × Fin n), (es₁ ++ es₂).Perm es ∧
      multiMaxDegree es₁ ≤ (multiMaxDegree es + 1) / 2 ∧
      multiMaxDegree es₂ ≤ (multiMaxDegree es + 1) / 2 := by
  rintro ⟨es₁, es₂, hperm, h₁, h₂⟩
  have hΔ : multiMaxDegree es ≤ 2 * k := (multiMaxDegree_le_iff es (2 * k)).2 fun v => le_of_eq (hreg v)
  have hceil : (multiMaxDegree es + 1) / 2 ≤ k := by omega
  have h₁' : ∀ v : Fin n, multiDegree es₁ v ≤ k := fun v =>
    (multiDegree_le_multiMaxDegree es₁ v).trans (h₁.trans hceil)
  have h₂' : ∀ v : Fin n, multiDegree es₂ v ≤ k := fun v =>
    (multiDegree_le_multiMaxDegree es₂ v).trans (h₂.trans hceil)
  have hsum : ∀ v : Fin n, multiDegree es₁ v + multiDegree es₂ v = 2 * k := by
    intro v
    rw [← multiDegree_append, multiDegree_perm hperm, hreg v]
  have heq₁ : ∀ v : Fin n, multiDegree es₁ v = k := fun v => by
    have := h₁' v; have := h₂' v; have := hsum v; omega
  have hl₁ : IsLoopless es₁ := fun e he => hl e (hperm.subset (List.mem_append_left _ he))
  have hhs₁ := sum_multiDegree hl₁
  have hhs := sum_multiDegree hl
  have hmap₁ : ((List.finRange n).map (multiDegree es₁)).sum = n * k := by
    rw [show (List.finRange n).map (multiDegree es₁) = List.replicate n k by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [heq₁]]
    simp
  have hmap : ((List.finRange n).map (multiDegree es)).sum = n * (2 * k) := by
    rw [show (List.finRange n).map (multiDegree es) = List.replicate n (2 * k) by
      refine List.ext_getElem (by simp) fun i hi _ => ?_
      simp [hreg]]
    simp
  rw [hmap₁] at hhs₁
  rw [hmap] at hhs
  obtain ⟨t, ht⟩ := hodd
  have h2m : 2 * es.length = 2 * (2 * es₁.length) := by
    calc 2 * es.length = n * (2 * k) := hhs.symm
      _ = 2 * (n * k) := by ring
      _ = 2 * (2 * es₁.length) := by rw [hhs₁]
  omega

/-- Concrete instance on `K₃`: no partition of `K₃` has `Δ(G₁), Δ(G₂) ≤ ⌈2/2⌉ = 1`. -/
theorem not_exists_ceil_half_partition_K3 :
    let es : List (Fin 3 × Fin 3) := [(0, 1), (1, 2), (2, 0)]
    ¬ ∃ es₁ es₂ : List (Fin 3 × Fin 3), (es₁ ++ es₂).Perm es ∧
      multiMaxDegree es₁ ≤ (multiMaxDegree es + 1) / 2 ∧
      multiMaxDegree es₂ ≤ (multiMaxDegree es + 1) / 2 := by
  intro es
  refine not_exists_ceil_half_partition_of_even_regular_odd_edges (k := 1) ?_ ?_ ?_
  · intro e he
    simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> decide
  · intro v
    fin_cases v <;> decide
  · exact ⟨1, rfl⟩

end Vizing
