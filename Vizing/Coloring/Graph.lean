module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Sym.Sym2
public import Vizing.Statement.Graph
public import Vizing.Statement.Multigraph

/-!
# Edge-identified graphs for simple graphs and multigraphs

This file defines the shared graph representation `EdgeGraph V E` used throughout the
formalization of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3).

Edges have an identity in an ambient type `E` with endpoint map `ends : E → Sym2 V`, and a graph
is given by a finite set of loopless edges `edges : Finset E`. This serves:
* simple graphs (`G : SimpleGraph (Fin n)` with edge list `es`, where `ends` is injective on
  `edges`),
* loopless multigraphs (`es : List (Fin n × Fin n)` with `IsLoopless es`, where parallel edges are
  distinct elements of `E` with the same endpoints, matching Appendix A, "Notation for
  Multigraphs"), and
* subgraphs on the same vertex set (`EdgeGraph.restrict`, used in the Euler-partition recursion).
-/

@[expose] public section

namespace Vizing

/-- A loopless finite (multi)graph with vertex type `V` and edge identifier type `E`.
Each edge `e ∈ edges` has unordered endpoints `ends e : Sym2 V` with `¬ (ends e).IsDiag`. -/
structure EdgeGraph (V E : Type*) where
  edges : Finset E
  ends : E → Sym2 V
  loopless : ∀ e ∈ edges, ¬ (ends e).IsDiag

namespace EdgeGraph

variable {V E : Type*}

/-- A graph `G` is *simple* if no two distinct edges in `G.edges` share the same endpoints. -/
def IsSimple (G : EdgeGraph V E) : Prop :=
  ∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges, G.ends e₁ = G.ends e₂ → e₁ = e₂

/-- Restrict `G` to a subset of edges `H ⊆ G.edges` on the same vertex set. -/
def restrict (G : EdgeGraph V E) (H : Finset E) (hH : H ⊆ G.edges) : EdgeGraph V E where
  edges := H
  ends := G.ends
  loopless _ he := G.loopless _ (hH he)

/-- The set of edges of `G` incident to a vertex `u`. -/
def incident [DecidableEq V] (G : EdgeGraph V E) (u : V) : Finset E :=
  G.edges.filter fun e => u ∈ G.ends e

/-- The degree of a vertex `u` in `G`. -/
def deg [DecidableEq V] (G : EdgeGraph V E) (u : V) : ℕ :=
  (G.incident u).card

/-- The maximum degree `Δ` of `G` (`0` if `V` is empty). -/
def maxDeg [Fintype V] [DecidableEq V] (G : EdgeGraph V E) : ℕ :=
  Finset.univ.sup G.deg

/-- The multiplicity of the unordered pair `{u, v}` in `G`. -/
def mult [DecidableEq V] (G : EdgeGraph V E) (u v : V) : ℕ :=
  (G.edges.filter fun e => G.ends e = s(u, v)).card

/-- The maximum edge multiplicity `μ` of `G` (`0` if `G.edges` is empty). -/
def maxMult [DecidableEq V] (G : EdgeGraph V E) : ℕ :=
  G.edges.sup fun e => (G.edges.filter fun e' => G.ends e' = G.ends e).card

/-- Two edges are adjacent if they are distinct and share an endpoint. -/
def Adjacent (G : EdgeGraph V E) (e₁ e₂ : E) : Prop :=
  e₁ ≠ e₂ ∧ ∃ v : V, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂

/-- The other endpoint of an edge `e` incident to `u`. -/
def otherEnd [DecidableEq V] (G : EdgeGraph V E) {e : E} {u : V} (hu : u ∈ G.ends e) : V :=
  Sym2.Mem.other' hu

@[simp]
theorem mem_incident [DecidableEq V] {G : EdgeGraph V E} {u : V} {e : E} :
    e ∈ G.incident u ↔ e ∈ G.edges ∧ u ∈ G.ends e := by
  simp [incident]

theorem otherEnd_spec [DecidableEq V] {G : EdgeGraph V E} {e : E} {u : V} (hu : u ∈ G.ends e) :
    s(u, G.otherEnd hu) = G.ends e :=
  Sym2.other_spec' hu

theorem otherEnd_mem [DecidableEq V] {G : EdgeGraph V E} {e : E} {u : V} (hu : u ∈ G.ends e) :
    G.otherEnd hu ∈ G.ends e :=
  Sym2.other_mem' hu

theorem otherEnd_ne [DecidableEq V] {G : EdgeGraph V E} {e : E} {u : V}
    (he : e ∈ G.edges) (hu : u ∈ G.ends e) : G.otherEnd hu ≠ u := by
  rw [otherEnd, ← Sym2.other_eq_other']
  exact Sym2.other_ne (G.loopless e he) hu

theorem otherEnd_eq_of_ends_eq [DecidableEq V] {G : EdgeGraph V E} {e : E} {u v : V}
    (hu : u ∈ G.ends e) (h : G.ends e = s(u, v)) : G.otherEnd hu = v := by
  have h1 := G.otherEnd_spec hu
  rw [h] at h1
  exact (Sym2.congr_right.mp h1)

theorem ne_of_ends_eq {G : EdgeGraph V E} {e : E} {u v : V}
    (he : e ∈ G.edges) (h : G.ends e = s(u, v)) : u ≠ v := by
  intro huv
  subst huv
  exact G.loopless e he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)

theorem deg_le_maxDeg [Fintype V] [DecidableEq V] (G : EdgeGraph V E) (u : V) :
    G.deg u ≤ G.maxDeg :=
  Finset.le_sup (f := G.deg) (Finset.mem_univ u)

theorem mult_le_maxMult [DecidableEq V] (G : EdgeGraph V E) (u v : V) :
    G.mult u v ≤ G.maxMult := by
  by_cases h : (G.edges.filter fun e => G.ends e = s(u, v)).Nonempty
  · obtain ⟨e, he⟩ := h
    rw [Finset.mem_filter] at he
    have hle : (G.edges.filter fun e' => G.ends e' = G.ends e).card ≤ G.maxMult :=
      Finset.le_sup (f := fun e => (G.edges.filter fun e' => G.ends e' = G.ends e).card) he.1
    simpa [mult, he.2] using hle
  · rw [Finset.not_nonempty_iff_eq_empty] at h
    simp [mult, h]

theorem IsSimple.restrict {G : EdgeGraph V E} (hs : G.IsSimple) (H : Finset E)
    (hH : H ⊆ G.edges) : (G.restrict H hH).IsSimple :=
  fun _ he₁ _ he₂ => hs _ (hH he₁) _ (hH he₂)

theorem IsSimple.eq_of_ends [DecidableEq V] {G : EdgeGraph V E} (hs : G.IsSimple)
    {e₁ e₂ : E} (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (h : G.ends e₁ = G.ends e₂) : e₁ = e₂ :=
  hs e₁ he₁ e₂ he₂ h

/-- Underlying `SimpleGraph V` formed by forgetting parallel edges. -/
def toSimpleGraph (G : EdgeGraph V E) : SimpleGraph V where
  Adj u v := ∃ e ∈ G.edges, G.ends e = s(u, v)
  symm := ⟨fun _ _ ⟨e, he, h⟩ => ⟨e, he, h.trans (Sym2.eq_swap)⟩⟩
  loopless := ⟨fun _ ⟨e, he, h⟩ => G.loopless e he (by rw [h]; exact Sym2.mk_isDiag_iff.mpr rfl)⟩

/-- Construct an `EdgeGraph` from a loopless edge list `es : List (Fin n × Fin n)`,
with edge identifiers `Fin es.length`. -/
def ofEdgeList {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    EdgeGraph (Fin n) (Fin es.length) where
  edges := Finset.univ
  ends i := s((es.get i).1, (es.get i).2)
  loopless i _ := by
    rw [Sym2.mk_isDiag_iff]
    exact hloop (es.get i) (List.get_mem es i)

/-- Every edge list of a `SimpleGraph` is loopless. -/
theorem isLoopless_of_isEdgeList {n : ℕ} {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) : IsLoopless es := by
  intro e he
  have hmem : s(e.1, e.2) ∈ G.edgeSet :=
    (hes.2 s(e.1, e.2)).mpr (List.mem_map.mpr ⟨e, he, rfl⟩)
  exact G.ne_of_adj hmem

/-- Construct an `EdgeGraph` from a `SimpleGraph` and its edge list `es`. -/
def ofSimpleGraph {n : ℕ} (G : SimpleGraph (Fin n)) (es : List (Fin n × Fin n))
    (hes : IsEdgeList G es) : EdgeGraph (Fin n) (Fin es.length) :=
  ofEdgeList es (isLoopless_of_isEdgeList hes)

theorem isSimple_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) : (ofSimpleGraph G es hes).IsSimple := by
  intro i _ j _ hij
  have hnodup : (es.map fun e => s(e.1, e.2)).Nodup := hes.1
  rw [List.nodup_iff_injective_get] at hnodup
  have hget : (es.map fun e => s(e.1, e.2)).get ⟨i.1, by simp⟩ =
      (es.map fun e => s(e.1, e.2)).get ⟨j.1, by simp⟩ := by
    simpa [ofSimpleGraph, ofEdgeList] using hij
  have hfin := hnodup hget
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

theorem toSimpleGraph_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} {es : List (Fin n × Fin n)}
    (hes : IsEdgeList G es) : (ofSimpleGraph G es hes).toSimpleGraph = G := by
  ext u v
  change (∃ i : Fin es.length, i ∈ Finset.univ ∧ s((es.get i).1, (es.get i).2) = s(u, v)) ↔
    G.Adj u v
  have hmem := hes.2 s(u, v)
  rw [SimpleGraph.mem_edgeSet] at hmem
  rw [hmem, List.mem_map]
  constructor
  · rintro ⟨i, _, hi⟩
    exact ⟨es.get i, List.get_mem es i, hi⟩
  · rintro ⟨e, he, h⟩
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
    exact ⟨i, Finset.mem_univ i, h⟩

/-- Helper relating `List.countP` to `Finset.card` over `Fin es.length`. -/
private theorem countP_eq_card_filter {α : Type*} (l : List α) (p : α → Bool) :
    l.countP p = (Finset.univ.filter fun i : Fin l.length => p (l.get i) = true).card := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.countP_cons, ih]
    have hsplit : (Finset.univ.filter fun i : Fin (a :: t).length => p ((a :: t).get i) = true) =
        (if p a = true then {(0 : Fin (a :: t).length)} else ∅) ∪
        (Finset.univ.filter fun i : Fin t.length => p (t.get i) = true).map
          ⟨Fin.succ, Fin.succ_injective _⟩ := by
      ext i
      refine Fin.cases ?_ ?_ i
      · split_ifs with h <;> simp [h]
      · intro j
        split_ifs <;> simp
    rw [hsplit, Finset.card_union_of_disjoint]
    · rw [Finset.card_map]
      split_ifs <;> simp [Nat.add_comm]
    · split_ifs <;> simp

theorem deg_ofEdgeList {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) (v : Fin n) :
    (ofEdgeList es hloop).deg v = multiDegree es v := by
  rw [deg, incident, multiDegree, countP_eq_card_filter]
  congr 1
  ext i
  simp only [ofEdgeList, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff,
    decide_eq_true_eq]
  constructor <;> rintro (h | h)
  · exact Or.inl h.symm
  · exact Or.inr h.symm
  · exact Or.inl h.symm
  · exact Or.inr h.symm

theorem maxDeg_ofEdgeList {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (ofEdgeList es hloop).maxDeg = multiMaxDegree es := by
  rw [maxDeg, multiMaxDegree]
  have hfold : ∀ (l : List (Fin n)) (f : Fin n → ℕ),
      (l.map f).foldr max 0 = l.toFinset.sup f := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ih, List.toFinset_cons, Finset.sup_insert]
  rw [hfold]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext x; simp
  rw [hfin]
  exact Finset.sup_congr rfl fun v _ => deg_ofEdgeList es hloop v

theorem mult_ofEdgeList {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (u v : Fin n) : (ofEdgeList es hloop).mult u v = edgeMultiplicity es u v := by
  rw [mult, edgeMultiplicity, countP_eq_card_filter]
  congr 1

theorem maxMult_ofEdgeList {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (ofEdgeList es hloop).maxMult = maxEdgeMultiplicity es := by
  rw [maxMult, maxEdgeMultiplicity]
  have hfold : ∀ (l : List (Fin n × Fin n)) (f : Fin n × Fin n → ℕ),
      (l.map f).foldr max 0 = (Finset.univ : Finset (Fin l.length)).sup (fun i => f (l.get i)) := by
    intro l f
    induction l with
    | nil => simp
    | cons a t ih =>
      simp only [List.map_cons, List.foldr_cons, ih]
      change max (f a) _ = (Finset.univ : Finset (Fin (t.length + 1))).sup _
      rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
      rfl
  rw [hfold]
  refine Finset.sup_congr rfl fun i _ => ?_
  simpa [ofEdgeList, mult] using mult_ofEdgeList es hloop (es.get i).1 (es.get i).2

theorem deg_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) (v : Fin n) :
    (ofSimpleGraph G es hes).deg v = G.degree v := by
  rw [deg, ← SimpleGraph.card_incidenceFinset_eq_degree]
  refine Finset.card_bij (fun i _ => (ofSimpleGraph G es hes).ends i) ?_ ?_ ?_
  · intro i hi
    rw [mem_incident] at hi
    rw [SimpleGraph.mem_incidenceFinset]
    refine ⟨?_, hi.2⟩
    exact (hes.2 _).mpr (List.mem_map.mpr ⟨es.get i, List.get_mem es i, rfl⟩)
  · intro i _ j _ hij
    exact isSimple_ofSimpleGraph hes i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · intro e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((hes.2 e).mp he.1)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    refine ⟨i, ?_, hpe⟩
    rw [mem_incident]
    exact ⟨Finset.mem_univ i, by change v ∈ s((es.get i).1, (es.get i).2); rw [hpe]; exact he.2⟩

theorem maxDeg_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) :
    (ofSimpleGraph G es hes).maxDeg = G.maxDegree := by
  rw [maxDeg, SimpleGraph.maxDegree]
  have h2 : (Finset.univ : Finset (Fin n)).sup (ofSimpleGraph G es hes).deg =
      (Finset.univ : Finset (Fin n)).sup (fun v => G.degree v) :=
    Finset.sup_congr rfl fun v _ => deg_ofSimpleGraph hes v
  rw [h2]
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · have hmax : (Finset.univ.image fun v => G.degree v).max =
        ↑((Finset.univ : Finset (Fin n)).sup fun v => G.degree v) := by
      rw [Finset.max_eq_sup_coe, Finset.sup_image]
      refine le_antisymm ?_ ?_
      · exact Finset.sup_le fun v _ =>
          WithBot.coe_le_coe.mpr (Finset.le_sup (f := fun x => G.degree x) (Finset.mem_univ v))
      · obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ hn (fun x => G.degree x)
        rw [hv]
        exact Finset.le_sup (f := fun x => (G.degree x : WithBot ℕ)) (Finset.mem_univ v)
    simp [hmax]
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    simp [hn]

theorem card_edges_ofSimpleGraph {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (hes : IsEdgeList G es) :
    (ofSimpleGraph G es hes).edges.card = G.edgeFinset.card := by
  refine Finset.card_bij (fun i _ => (ofSimpleGraph G es hes).ends i) ?_ ?_ ?_
  · intro i _
    rw [SimpleGraph.mem_edgeFinset]
    exact (hes.2 _).mpr (List.mem_map.mpr ⟨es.get i, List.get_mem es i, rfl⟩)
  · intro i _ j _ hij
    exact isSimple_ofSimpleGraph hes i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · intro e he
    rw [SimpleGraph.mem_edgeFinset] at he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((hes.2 e).mp he)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact ⟨i, Finset.mem_univ i, hpe⟩

end EdgeGraph

end Vizing
