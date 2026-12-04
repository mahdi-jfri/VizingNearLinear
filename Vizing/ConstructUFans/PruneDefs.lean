module

public import Vizing.Coloring.UAvoid
public import Vizing.Bipartite.Basic

/-!
# Definitions and model for `Prune-Vizing-Fans` (Section 7.1)

This file sets up the shared Section 7 helper definitions and the Lean model of the subroutine
`Prune-Vizing-Fans` (`build-ufans.tex`, Section 7.1) from S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* Extraction of the u-fans `U \ E(U)` (`uFans`), u-edges `E(U)` (`uEdges`), and `α`-primed u-edges
  `E_α(U)` (`uEdgesOfColor`) from a collection `U : Finset (UComponent V E)`, plus color counts
  `colorCount`.
* `MissingColorOracle` and `IsMissingColorOracle`: model of the Section 5.2 `Missing-Color_U(x)`
  query across changing states `(χ, U)`, with an existence lemma `exists_missingColorOracle` from
  Claim 5.5.
* `VizingFan.VertexDisjoint` and `IsGoodFanSet`: the output predicate of Lemma 7.1 and input
  predicate of `Reduce-U-Edges` (a set of pairwise vertex-disjoint `U`-avoiding Vizing fans in
  bijection with `E_α(U)`).
* `pruneStep` and `pruneVizingFans`: line-by-line model of `Prune-Vizing-Fans(U, α)` counting
  data-structure steps.

Departure from the paper: in Case 3 of `Prune-Vizing-Fans` (`build-ufans.tex`, line 55), the
paper creates a u-fan `(w, u_i, u_j, β, α)` for an arbitrary `β ∈ miss_χ(w) \ C_U(w)`, which can
have `β = α` and violate Definition 5.1 (`β ≠ α`). When the `Missing-Color_U(w)` query returns
`β = α`, `pruneStep` instead sets `χ(u_i, w) ← α`, extending `χ` to one more edge while keeping
`U` separable and preserving all of Lemmas 7.1–7.4. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3".
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### U-fans, u-edges, and `α`-primed u-edges in a collection `U` -/

/-- The set `E(U)` of u-edges in a collection `U` (Section 7.1). -/
def uEdges [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) : Finset (UEdge V E) :=
  U.biUnion fun g => match g with | .edge e => {e} | .fan _ => ∅

/-- The set `E_α(U)` of `α`-primed u-edges in a collection `U` (Section 7.1). -/
def uEdgesOfColor [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) (α : ℕ) :
    Finset (UEdge V E) :=
  (uEdges U).filter fun e => e.color = α

/-- The set `U \ E(U)` of u-fans in a collection `U` (Section 7.3). -/
def uFans [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) : Finset (UFan V E) :=
  U.biUnion fun g => match g with | .fan f => {f} | .edge _ => ∅

/-- Predicate testing whether a u-component is a u-fan. -/
def isFanComponent : UComponent V E → Bool
  | .fan _ => true
  | .edge _ => false

/-- The subcollection of `U` consisting only of its u-fans (as `UComponent`s). -/
def uFanCollection [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) :
    Finset (UComponent V E) :=
  U.filter fun g => isFanComponent g = true

/-- The subcollection of `U` consisting only of its u-edges (as `UComponent`s). -/
def uEdgeCollection [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) :
    Finset (UComponent V E) :=
  U.filter fun g => isFanComponent g = false

@[simp]
theorem mem_uEdges [DecidableEq V] [DecidableEq E] {U : Finset (UComponent V E)}
    {e : UEdge V E} : e ∈ uEdges U ↔ UComponent.edge e ∈ U := by
  simp only [uEdges, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hgU, hge⟩
    cases g with
    | fan f => simp at hge
    | edge e' =>
      simp only [Finset.mem_singleton] at hge
      subst hge; exact hgU
  · intro heU
    exact ⟨.edge e, heU, by simp⟩

@[simp]
theorem mem_uEdgesOfColor [DecidableEq V] [DecidableEq E] {U : Finset (UComponent V E)}
    {α : ℕ} {e : UEdge V E} :
    e ∈ uEdgesOfColor U α ↔ UComponent.edge e ∈ U ∧ e.color = α := by
  simp [uEdgesOfColor]

@[simp]
theorem mem_uFans [DecidableEq V] [DecidableEq E] {U : Finset (UComponent V E)}
    {f : UFan V E} : f ∈ uFans U ↔ UComponent.fan f ∈ U := by
  simp only [uFans, Finset.mem_biUnion]
  constructor
  · rintro ⟨g, hgU, hgf⟩
    cases g with
    | fan f' =>
      simp only [Finset.mem_singleton] at hgf
      subst hgf; exact hgU
    | edge e' => simp at hgf
  · intro hfU
    exact ⟨.fan f, hfU, by simp⟩

@[simp]
theorem mem_uFanCollection [DecidableEq V] [DecidableEq E] {U : Finset (UComponent V E)}
    {g : UComponent V E} :
    g ∈ uFanCollection U ↔ g ∈ U ∧ ∃ f, g = .fan f := by
  rw [uFanCollection, Finset.mem_filter]
  cases g <;> simp [isFanComponent]

@[simp]
theorem mem_uEdgeCollection [DecidableEq V] [DecidableEq E] {U : Finset (UComponent V E)}
    {g : UComponent V E} :
    g ∈ uEdgeCollection U ↔ g ∈ U ∧ ∃ e, g = .edge e := by
  rw [uEdgeCollection, Finset.mem_filter]
  cases g <;> simp [isFanComponent]

theorem uFanCollection_subset [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) :
    uFanCollection U ⊆ U :=
  Finset.filter_subset _ U

theorem card_uFanCollection [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E)) :
    (uFanCollection U).card = (uFans U).card := by
  symm
  refine Finset.card_bij (fun f _ => UComponent.fan f) ?_ ?_ ?_
  · intro f hf
    rw [mem_uFans] at hf
    exact mem_uFanCollection.mpr ⟨hf, f, rfl⟩
  · intro f₁ _ f₂ _ h
    exact UComponent.fan.inj h
  · intro g hg
    obtain ⟨hgU, f, rfl⟩ := mem_uFanCollection.mp hg
    exact ⟨f, mem_uFans.mpr hgU, rfl⟩

@[simp]
theorem uEdges_empty [DecidableEq V] [DecidableEq E] :
    uEdges (∅ : Finset (UComponent V E)) = ∅ := by
  ext e; simp

@[simp]
theorem uFans_empty [DecidableEq V] [DecidableEq E] :
    uFans (∅ : Finset (UComponent V E)) = ∅ := by
  ext f; simp

@[simp]
theorem uEdges_erase_edge [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (e : UEdge V E) : uEdges (U.erase (.edge e)) = (uEdges U).erase e := by
  ext e'; simp

@[simp]
theorem uFans_erase_edge [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (e : UEdge V E) : uFans (U.erase (.edge e)) = uFans U := by
  ext f; simp

@[simp]
theorem uEdges_insert_fan [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (f : UFan V E) : uEdges (insert (.fan f) U) = uEdges U := by
  ext e; simp

@[simp]
theorem uFans_insert_fan [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (f : UFan V E) : uFans (insert (.fan f) U) = insert f (uFans U) := by
  ext f'; simp

@[simp]
theorem uEdges_insert_edge [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (e : UEdge V E) : uEdges (insert (.edge e) U) = insert e (uEdges U) := by
  ext e'; simp

@[simp]
theorem uFans_insert_edge [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (e : UEdge V E) : uFans (insert (.edge e) U) = uFans U := by
  ext f; simp

@[simp]
theorem uEdgesOfColor_erase_edge [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (α : ℕ) (e : UEdge V E) :
    uEdgesOfColor (U.erase (.edge e)) α = (uEdgesOfColor U α).erase e := by
  ext e'; simp [and_assoc]

@[simp]
theorem uEdgesOfColor_insert_fan [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (α : ℕ) (f : UFan V E) :
    uEdgesOfColor (insert (.fan f) U) α = uEdgesOfColor U α := by
  ext e'; simp

theorem uEdges_mono [DecidableEq V] [DecidableEq E] {U₁ U₂ : Finset (UComponent V E)}
    (h : U₁ ⊆ U₂) : uEdges U₁ ⊆ uEdges U₂ :=
  fun _ he => mem_uEdges.mpr (h (mem_uEdges.mp he))

theorem uEdgesOfColor_mono [DecidableEq V] [DecidableEq E] {U₁ U₂ : Finset (UComponent V E)}
    {α : ℕ} (h : uEdges U₁ ⊆ uEdges U₂) : uEdgesOfColor U₁ α ⊆ uEdgesOfColor U₂ α :=
  fun e he => by
    rw [mem_uEdgesOfColor] at he ⊢
    exact ⟨mem_uEdges.mp (h (mem_uEdges.mpr he.1)), he.2⟩

theorem card_uFans_add_card_uEdges [DecidableEq V] [DecidableEq E]
    (U : Finset (UComponent V E)) : (uFans U).card + (uEdges U).card = U.card := by
  rw [← card_uFanCollection]
  have hdisj : Disjoint (uFanCollection U) (uEdgeCollection U) := by
    rw [Finset.disjoint_left]
    intro g hg1 hg2
    cases g <;> simp at hg1 hg2
  have hunion : uFanCollection U ∪ uEdgeCollection U = U := by
    ext g; cases g <;> simp
  have hedge_card : (uEdges U).card = (uEdgeCollection U).card := by
    refine Finset.card_bij (fun e _ => UComponent.edge e) ?_ ?_ ?_
    · intro e he; exact mem_uEdgeCollection.mpr ⟨mem_uEdges.mp he, e, rfl⟩
    · intro e₁ _ e₂ _ h; exact UComponent.edge.inj h
    · intro g hg
      obtain ⟨hgU, e, rfl⟩ := mem_uEdgeCollection.mp hg
      exact ⟨e, mem_uEdges.mpr hgU, rfl⟩
  rw [hedge_card, ← Finset.card_union_of_disjoint hdisj, hunion]

theorem sum_colorCount_le_card_edges [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} :
    ∑ c ∈ Finset.Icc 1 κ, G.colorCount χ c ≤ G.edges.card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 κ) : Set ℕ)
      (fun c => G.colorClass χ c) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    rw [mem_colorClass] at he₁ he₂
    exact hne (Option.some.inj (he₁.2.symm.trans he₂.2))
  rw [show ∑ c ∈ Finset.Icc 1 κ, G.colorCount χ c =
      ((Finset.Icc 1 κ).biUnion fun c => G.colorClass χ c).card from
    (Finset.card_biUnion hdisj).symm]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

/-- Any separable collection `U` contains at most `|E(G)|` u-components, since distinct
u-components are edge-disjoint and each contains at least one edge of `G`. -/
theorem IsSeparable.card_le_card_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U) :
    U.card ≤ G.edges.card := by
  have hdisj : Set.PairwiseDisjoint (U : Set (UComponent V E)) UComponent.edges := by
    intro g₁ hg₁ g₂ hg₂ hne
    exact hU.2.1 g₁ hg₁ g₂ hg₂ hne
  have hsub : U.biUnion UComponent.edges ⊆ G.edges := by
    intro e he
    obtain ⟨g, hgU, hge⟩ := Finset.mem_biUnion.mp he
    cases g with
    | edge eu =>
      simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at hge
      subst hge; exact (hU.1 (.edge eu) hgU).1
    | fan f =>
      have hf := hU.1 (.fan f) hgU
      simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hge
      rcases hge with rfl | rfl
      · exact hf.2.2.2.2.1
      · exact hf.2.2.2.2.2.2.2.1
  have hge1 : ∀ g ∈ U, 1 ≤ g.edges.card := by
    intro g _
    cases g with
    | edge eu => simp [UComponent.edges, UEdge.edges]
    | fan f =>
      refine Finset.one_le_card.mpr ⟨f.edge₁, ?_⟩
      simp [UComponent.edges, UFan.edges]
  calc U.card = ∑ _g ∈ U, 1 := by simp
    _ ≤ ∑ g ∈ U, g.edges.card := Finset.sum_le_sum hge1
    _ = (U.biUnion UComponent.edges).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edges.card := Finset.card_le_card hsub

/-- The `Missing-Color_U(x)` query oracle of Section 5.2, parameterized by the current coloring
`χ` and separable collection `U`. -/
abbrev MissingColorOracle (V E : Type*) :=
  (E → Option ℕ) → Finset (UComponent V E) → V → ℕ

/-- Validity of a `Missing-Color_U` oracle (Section 5.2): whenever `χ` is a proper partial
`κ`-edge coloring and `U` is separable, `mc χ U x ∈ miss_χ(x) \ C_U(x)` for every `x`. -/
def IsMissingColorOracle [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) : Prop :=
  ∀ χ U x, G.IsPartialColoring κ χ → G.IsSeparable κ χ U →
    G.IsMissingColorResult κ χ U x (mc χ U x)

/-- Non-vacuity of `IsMissingColorOracle`: by Claim 5.5, whenever `deg(x) + 1 ≤ κ` for every
vertex `x` (in particular `κ = Δ + 1`), a valid `Missing-Color_U` oracle exists. -/
theorem exists_missingColorOracle [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    (hκ : ∀ x : V, G.deg x + 1 ≤ κ) :
    ∃ mc : MissingColorOracle V E, G.IsMissingColorOracle κ mc := by
  classical
  refine ⟨fun χ U x =>
    if h : G.IsPartialColoring κ χ ∧ G.IsSeparable κ χ U then
      (G.claim_5_5 h.1 h.2 (hκ x)).choose
    else 0, ?_⟩
  intro χ U x hχ hU
  have h : G.IsPartialColoring κ χ ∧ G.IsSeparable κ χ U := ⟨hχ, hU⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (G.claim_5_5 hχ hU (hκ x)).choose_spec

end EdgeGraph

/-! ### Vertex-disjoint Vizing fan sets (Lemma 7.1 / Section 7.2 input) -/

namespace VizingFan

variable {V E : Type*}

/-- Two Vizing fans are *vertex-disjoint* if no vertex appears in both (center or leaf). -/
def VertexDisjoint (F₁ F₂ : VizingFan V E) : Prop :=
  ∀ x, x ∈ F₁.vertices → x ∉ F₂.vertices

theorem VertexDisjoint.symm {F₁ F₂ : VizingFan V E} (h : F₁.VertexDisjoint F₂) :
    F₂.VertexDisjoint F₁ :=
  fun x hx₂ hx₁ => h x hx₁ hx₂

/-- The `Finset` of all vertices appearing in a Vizing fan `F` (center and leaves). -/
def vertexSet [DecidableEq V] (F : VizingFan V E) : Finset V :=
  F.vertices.toFinset

@[simp]
theorem mem_vertexSet [DecidableEq V] {F : VizingFan V E} {v : V} :
    v ∈ F.vertexSet ↔ v = F.center ∨ v ∈ F.leafVertices := by
  simp [VizingFan.vertexSet, VizingFan.vertices]

theorem vertexDisjoint_iff_disjoint_vertexSet [DecidableEq V] {F₁ F₂ : VizingFan V E} :
    F₁.VertexDisjoint F₂ ↔ Disjoint F₁.vertexSet F₂.vertexSet := by
  rw [Finset.disjoint_left]
  simp only [VertexDisjoint, vertexSet, List.mem_toFinset]

theorem VertexDisjoint.disjoint_vertexSet [DecidableEq V] {F₁ F₂ : VizingFan V E}
    (h : F₁.VertexDisjoint F₂) : Disjoint F₁.vertexSet F₂.vertexSet :=
  vertexDisjoint_iff_disjoint_vertexSet.mp h

/-- The u-edge corresponding to a non-empty Vizing fan `F`: `(F.center, v₁, e₁, F.prime)`. -/
def toUEdge (F : VizingFan V E) (h : F.leaves ≠ []) : UEdge V E :=
  ⟨F.center, F.firstVertex h, F.firstEdge h, F.prime⟩

theorem isVizingFanOfUEdge_iff {F : VizingFan V E} {e : UEdge V E} :
    EdgeGraph.IsVizingFanOfUEdge F e ↔ ∃ h : F.leaves ≠ [], F.toUEdge h = e := by
  constructor
  · rintro ⟨hc, hp, hne, hv, he⟩
    refine ⟨hne, ?_⟩
    cases e; simp only [toUEdge] at *; simp [hc, hp, hv, he]
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, rfl, hne, rfl, rfl⟩

end VizingFan

section FanCollections

variable {V E : Type*}

/-- A set `ℱ` of Vizing fans is *vertex-disjoint* if any two distinct fans in `ℱ` share no
vertex (center or leaf). -/
def FansVertexDisjoint (ℱ : Finset (VizingFan V E)) : Prop :=
  ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → F₁.VertexDisjoint F₂

theorem FansVertexDisjoint.disjoint_vertexSet [DecidableEq V] {ℱ : Finset (VizingFan V E)}
    (h : FansVertexDisjoint ℱ) {F₁ F₂ : VizingFan V E} (h1 : F₁ ∈ ℱ) (h2 : F₂ ∈ ℱ)
    (hne : F₁ ≠ F₂) : Disjoint F₁.vertexSet F₂.vertexSet :=
  (h F₁ h1 F₂ h2 hne).disjoint_vertexSet

/-- A set `ℱ` of Vizing fans matches the `α`-primed u-edges `E_α(U)` in `U`: every fan in `ℱ`
is a Vizing fan of some `e ∈ E_α(U)`, and every `e ∈ E_α(U)` has a Vizing fan in `ℱ`. -/
def FansMatchUEdges [DecidableEq V] [DecidableEq E]
    (U : Finset (UComponent V E)) (α : ℕ) (ℱ : Finset (VizingFan V E)) : Prop :=
  (∀ F ∈ ℱ, ∃ e ∈ EdgeGraph.uEdgesOfColor U α, EdgeGraph.IsVizingFanOfUEdge F e) ∧
  (∀ e ∈ EdgeGraph.uEdgesOfColor U α, ∃ F ∈ ℱ, EdgeGraph.IsVizingFanOfUEdge F e)

theorem FansMatchUEdges.card_eq [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {α : ℕ} {ℱ : Finset (VizingFan V E)}
    (hdisj : FansVertexDisjoint ℱ) (hmatch : FansMatchUEdges U α ℱ) :
    ℱ.card = (EdgeGraph.uEdgesOfColor U α).card := by
  classical
  have hmap : ∀ F ∈ ℱ, ∃ e ∈ EdgeGraph.uEdgesOfColor U α, EdgeGraph.IsVizingFanOfUEdge F e :=
    hmatch.1
  refine Finset.card_bij (fun F hF => (hmap F hF).choose) ?_ ?_ ?_
  · intro F hF
    exact (hmap F hF).choose_spec.1
  · intro F₁ hF₁ F₂ hF₂ heq
    have hFe₁ := (hmap F₁ hF₁).choose_spec.2
    have hFe₂ := (hmap F₂ hF₂).choose_spec.2
    rw [← heq] at hFe₂
    by_contra hne
    have hc : F₁.center = F₂.center := hFe₁.1.trans hFe₂.1.symm
    exact hdisj F₁ hF₁ F₂ hF₂ hne F₁.center
      (by simp [VizingFan.vertices]) (by rw [hc]; simp [VizingFan.vertices])
  · intro e he
    obtain ⟨F, hF, hFe⟩ := hmatch.2 e he
    refine ⟨F, hF, ?_⟩
    obtain ⟨hne1, hto1⟩ := VizingFan.isVizingFanOfUEdge_iff.mp (hmap F hF).choose_spec.2
    obtain ⟨hne2, hto2⟩ := VizingFan.isVizingFanOfUEdge_iff.mp hFe
    exact hto1.symm.trans hto2

end FanCollections

namespace EdgeGraph

variable {V E : Type*}

/-- **Output predicate of Lemma 7.1 and input predicate of `Reduce-U-Edges` (Section 7.1–7.2):**
`ℱ` is a set of pairwise vertex-disjoint `U`-avoiding Vizing fans for all u-edges in `E_α(U)`. -/
structure IsGoodFanSet [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UComponent V E)) (α : ℕ)
    (ℱ : Finset (VizingFan V E)) : Prop where
  uAvoiding : ∀ F ∈ ℱ, G.IsUAvoiding κ χ U F
  vertexDisjoint : FansVertexDisjoint ℱ
  matchesUEdges : FansMatchUEdges U α ℱ

/-- In a good fan set, `|ℱ| = |E_α(U)|`. -/
theorem IsGoodFanSet.card_eq [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UComponent V E)} {α : ℕ} {ℱ : Finset (VizingFan V E)}
    (hℱ : G.IsGoodFanSet κ χ U α ℱ) :
    ℱ.card = (uEdgesOfColor U α).card :=
  hℱ.matchesUEdges.card_eq hℱ.vertexDisjoint

/-! ### Lean model of `Prune-Vizing-Fans` (Section 7.1) -/

/-- State maintained during the scan of `Prune-Vizing-Fans` over `e₁, …, e_ℓ ∈ E_α(U)`:
the current coloring `χ`, collection `U`, active `(u-edge, fan)` list `fans`, and step count. -/
structure PruneState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  fans : List (UEdge V E × VizingFan V E)
  steps : ℕ

/-- Find the first 0-based leaf index `p` of `F` whose vertex appears in some fan of `fans`,
returning `some (p, (e_j, F_j))`, or `none` if all leaves of `F` are disjoint from `fans`. -/
def firstLeafHit [DecidableEq V] (fans : List (UEdge V E × VizingFan V E))
    (F : VizingFan V E) : Option (ℕ × (UEdge V E × VizingFan V E)) :=
  go 0 F.leaves
where
  go : ℕ → List (FanLeaf V E) → Option (ℕ × (UEdge V E × VizingFan V E))
  | _, [] => none
  | idx, l :: ls =>
    match fans.find? (fun p => decide (l.vertex ∈ p.2.vertices)) with
    | some hit => some (idx, hit)
    | none => go (idx + 1) ls

theorem firstLeafHit_go_eq_none [DecidableEq V] {fans : List (UEdge V E × VizingFan V E)}
    (k : ℕ) (ls : List (FanLeaf V E))
    (h : firstLeafHit.go fans k ls = none) :
    ∀ l ∈ ls, ∀ p ∈ fans, l.vertex ∉ p.2.vertices := by
  induction ls generalizing k with
  | nil => intro _ hl; simp at hl
  | cons hd tl ih =>
    simp only [firstLeafHit.go] at h
    cases hfind : fans.find? (fun p => decide (hd.vertex ∈ p.2.vertices)) with
    | some hit => rw [hfind] at h; simp at h
    | none =>
      rw [hfind] at h
      intro l hl p hp
      rw [List.mem_cons] at hl
      rcases hl with rfl | htl
      · have hres := List.find?_eq_none.mp hfind p hp
        simpa using hres
      · exact ih (k + 1) h l htl p hp

theorem firstLeafHit_eq_none [DecidableEq V] {fans : List (UEdge V E × VizingFan V E)}
    {F : VizingFan V E} (h : firstLeafHit fans F = none) :
    ∀ l ∈ F.leaves, ∀ p ∈ fans, l.vertex ∉ p.2.vertices :=
  firstLeafHit_go_eq_none 0 F.leaves h

theorem firstLeafHit_go_eq_some [DecidableEq V] {fans : List (UEdge V E × VizingFan V E)}
    (k : ℕ) (ls : List (FanLeaf V E)) {idx : ℕ} {hit : UEdge V E × VizingFan V E}
    (h : firstLeafHit.go fans k ls = some (idx, hit)) :
    k ≤ idx ∧ ∃ hlt : idx - k < ls.length,
      hit ∈ fans ∧
      ls[idx - k].vertex ∈ hit.2.vertices ∧
      ∀ (r : ℕ) (hr : r < idx - k), ∀ p ∈ fans, (ls[r]'(by omega)).vertex ∉ p.2.vertices := by
  induction ls generalizing k with
  | nil => simp [firstLeafHit.go] at h
  | cons hd tl ih =>
    simp only [firstLeafHit.go] at h
    cases hfind : fans.find? (fun p => decide (hd.vertex ∈ p.2.vertices)) with
    | some hit' =>
      rw [hfind] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : hd.vertex ∈ hit'.2.vertices := by
        simpa using List.find?_some hfind
      refine ⟨le_refl _, by simp, hmem, by simpa using hpred, fun r hr => by omega⟩
    | none =>
      rw [hfind] at h
      obtain ⟨hk, hlt, hmem, hhit, hprev⟩ := ih (k + 1) h
      have hhd : ∀ p ∈ fans, hd.vertex ∉ p.2.vertices := by
        intro p hp; simpa using List.find?_eq_none.mp hfind p hp
      have hsub : idx - k = (idx - (k + 1)) + 1 := by omega
      refine ⟨by omega, by simp; omega, hmem, ?_, ?_⟩
      · have hget : (hd :: tl)[idx - k]'(by simp; omega) = tl[idx - (k + 1)]'hlt := by
          simp [hsub]
        rw [hget]; exact hhit
      · intro r hr p hp
        cases r with
        | zero => exact hhd p hp
        | succ r' =>
          have hr' : r' < idx - (k + 1) := by omega
          exact hprev r' hr' p hp

theorem firstLeafHit_eq_some [DecidableEq V] {fans : List (UEdge V E × VizingFan V E)}
    {F : VizingFan V E} {idx : ℕ} {hit : UEdge V E × VizingFan V E}
    (h : firstLeafHit fans F = some (idx, hit)) :
    ∃ hlt : idx < F.leaves.length,
      hit ∈ fans ∧
      F.leaves[idx].vertex ∈ hit.2.vertices ∧
      ∀ (r : ℕ) (hr : r < idx), ∀ p ∈ fans, (F.leaves[r]'(by omega)).vertex ∉ p.2.vertices := by
  obtain ⟨_, hlt, hmem, hhit, hprev⟩ := firstLeafHit_go_eq_some 0 F.leaves h
  exact ⟨by simpa using hlt, hmem, by simpa using hhit, fun r hr p hp => by
    simpa using hprev r (by simpa using hr) p hp⟩

/-- One iteration of `Prune-Vizing-Fans` (Section 7.1, `build-ufans.tex` lines 45–56) processing
the `α`-primed u-edge `e_i = (u_i, v_i, α)`.

Steps counted (one data-structure operation = 1 step, Lemma 7.4):
* Constructing `F_i` via Lemma 5.8 (`fanSteps`),
* Checking `u_i` and leaves of `F_i` in the vertex-to-fan map `S`,
* Rotating fan(s), updating `χ`, removing/inserting in `U`, and updating `S`.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can choose `β = α`, violating Definition 5.1 (`β ≠ α`). When
`Missing-Color_U(w)` returns `β = α`, `pruneStep` instead sets `χ(u_i, w) ← α`, extending `χ` by
one edge rather than creating an invalid u-fan. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3". -/
noncomputable def pruneStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) (st : PruneState V E) (e_i : UEdge V E) : PruneState V E :=
  let fanRes := G.uAvoidingVizingFan κ st.χ (mc st.χ st.U) e_i
  let F_i := fanRes.1
  let fanSteps := fanRes.2
  let α := e_i.color
  -- Check if center `u_i` appears in some fan `F_j ∈ fans` (Case 1).
  match st.fans.find? (fun p => decide (e_i.center ∈ p.2.vertices)) with
  | some (e_j, F_j) =>
    -- Case 1: `u_i` is a leaf of `F_j`. Rotate `F_j` so `(u_j, u_i)` is uncolored,
    -- color `(u_j, u_i) ← α`, remove `F_j` from `fans`, and remove `e_i, e_j` from `U`.
    let q := F_j.leafVertices.idxOf e_i.center
    if hq : q < F_j.leaves.length then
      let χ₁ := rotateFan st.χ F_j q
      let χ₂ := Function.update χ₁ F_j.leaves[q].edge (some α)
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
      let cost := fanSteps + 1 + (q + 1) + 1 + (F_j.leaves.length + 1) + 2
      ⟨χ₂, U₂, fans₂, st.steps + cost⟩
    else
      ⟨st.χ, st.U, st.fans, st.steps + fanSteps + 1⟩
  | none =>
    -- `u_i` does not appear in `fans`; scan leaves of `F_i` for the first vertex in `fans`.
    match firstLeafHit st.fans F_i with
    | none =>
      -- `F_i` is vertex-disjoint from all fans in `fans`: add `F_i` to `fans`.
      let cost := fanSteps + (F_i.leaves.length + 1) + (F_i.leaves.length + 1)
      ⟨st.χ, st.U, (e_i, F_i) :: st.fans, st.steps + cost⟩
    | some (p, (e_j, F_j)) =>
      if hp : p < F_i.leaves.length then
        let w := F_i.leaves[p].vertex
        let e_iw := F_i.leaves[p].edge
        if w = F_j.center then
          -- Case 2: `w = u_j`. Rotate `F_i` so `(u_i, w)` is uncolored, color `(u_i, w) ← α`,
          -- remove `F_j` from `fans`, and remove `e_i, e_j` from `U`.
          let χ₁ := rotateFan st.χ F_i p
          let χ₂ := Function.update χ₁ e_iw (some α)
          let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
          let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
          let cost := fanSteps + (p + 2) + (p + 1) + 1 + (F_j.leaves.length + 1) + 2
          ⟨χ₂, U₂, fans₂, st.steps + cost⟩
        else
          -- Case 3: `w` is a leaf of `F_j`. Rotate `F_i` and `F_j` so `(u_i, w)` and `(u_j, w)`
          -- are uncolored, remove `e_i, e_j` from `U`, query `β := Missing-Color_U(w)`:
          -- if `β ≠ α`, add u-fan `(w, u_i, u_j, β, α)` to `U`; else color `(u_i, w) ← α`.
          let q := F_j.leafVertices.idxOf w
          if hq : q < F_j.leaves.length then
            let e_jw := F_j.leaves[q].edge
            let χ₁ := rotateFan st.χ F_i p
            let χ₂ := rotateFan χ₁ F_j q
            let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
            let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
            let β := mc χ₂ U₂ w
            let cost := fanSteps + (p + 2) + (p + 1) + (q + 1) + 2 + 1 + 1 + (F_j.leaves.length + 1)
            if β ≠ α then
              let f : UFan V E := ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩
              ⟨χ₂, insert (.fan f) U₂, fans₂, st.steps + cost⟩
            else
              let χ₃ := Function.update χ₂ e_iw (some α)
              ⟨χ₃, U₂, fans₂, st.steps + cost⟩
          else
            ⟨st.χ, st.U, st.fans, st.steps + fanSteps + (p + 2)⟩
      else
        ⟨st.χ, st.U, st.fans, st.steps + fanSteps + 1⟩

/-- Output of `Prune-Vizing-Fans`: the updated coloring `χ`, updated separable collection `U`,
set of vertex-disjoint `U`-avoiding Vizing fans `ℱ`, and total model step count. -/
structure PruneResult (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  fans : Finset (VizingFan V E)
  steps : ℕ

/-- **Subroutine `Prune-Vizing-Fans` (Section 7.1, `build-ufans.tex` lines 44–57)** given an
explicit scan order `es` of `E_α(U)`. Includes clearing the vertex-to-fan map `S` for remaining
fans at the end (`∑_{F ∈ fans} (|F.leaves| + 1)` steps). -/
noncomputable def pruneVizingFansOn [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) (U : Finset (UComponent V E))
    (es : List (UEdge V E)) : PruneResult V E :=
  let final := es.foldl (pruneStep G κ mc) ⟨χ, U, [], 0⟩
  let cleanup := (final.fans.map fun p => p.2.leaves.length + 1).sum
  ⟨final.χ, final.U, (final.fans.map Prod.snd).toFinset, final.steps + cleanup⟩

/-- **Subroutine `Prune-Vizing-Fans(U, α)` (Section 7.1)** scanning `E_α(U)` in canonical list
order `(uEdgesOfColor U α).toList`. -/
noncomputable def pruneVizingFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) (U : Finset (UComponent V E)) (α : ℕ) :
    PruneResult V E :=
  pruneVizingFansOn G κ mc χ U (uEdgesOfColor U α).toList

end EdgeGraph

end Vizing
