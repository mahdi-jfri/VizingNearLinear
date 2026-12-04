module

public import Vizing.Multi.MultiUAvoid
public import Vizing.ConstructUFans.PruneDefs

/-!
# Definitions and model for multigraph `Prune-Vizing-Fans` (Appendix A.3, Section 7.1)

This file defines the multigraph `Prune-Vizing-Fans` model (`vizing-for-multi.tex`, lines 133–140;
`build-ufans.tex`, Section 7.1) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon
and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), reusing the shared
Section 7 definitions (`uEdges`, `uEdgesOfColor`, `uFans`, `uFanCollection`, `MissingColorOracle`)
from `Vizing/ConstructUFans/PruneDefs.lean` and multigraph Vizing fans from `Vizing/Multi/`:

* `MultiMissingColorsOracle` and `IsMultiMissingColorsOracle`: model of the multigraph missing-color
  query returning `μ` colors in `miss_χ(x) \ C_U(x)` (Appendix A.1, Lemma A.5), with existence
  `exists_multiMissingColorsOracle` and single-color extraction `singleOfMultiOracle`.
* `MultiVizingFan.VertexDisjoint`, `MultiVizingFan.vertexSet`, `MultiFansVertexDisjoint`,
  `MultiFansMatchUEdges`, and `EdgeGraph.IsGoodMultiFanSet`: the multigraph analogue of
  `IsGoodFanSet` (output of Lemma 7.1 and input of multigraph `Reduce-U-Edges`).
* **Step 0 (`multiPrunePreStep`, `multiPrunePreOn`, `multiPrunePre`)**: preprocessing pass over
  `E_α(U)` that matches parallel `α`-primed u-edges, colors one with `α`, and deletes both from `U`
  (`vizing-for-multi.tex:137-138`), ensuring no remaining u-edges in `E_α(U)` are parallel.
* **Main loop (`multiPruneStep`, `multiPruneVizingFansOn`, `multiPruneVizingFans`)**: constructs
  `U`-avoiding multigraph Vizing fans via Lemma A.5 (`uAvoidingMultiVizingFan`) and resolves vertex
  intersections by parent-chain rotation (`rotateMultiFan`).

Departure from the paper: in Case 3 of `Prune-Vizing-Fans` (`build-ufans.tex`, line 55), picking an
arbitrary `β ∈ miss_χ(w) \ C_U(w)` can choose `β = α`, violating Definition 5.1 (`β ≠ α`). When
the query returns `β = α`, `multiPruneStep` instead sets `χ(u_i, w) ← α`, matching the simple-graph
repair of `Vizing/ConstructUFans/PruneDefs.lean`. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3".
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Multigraph missing-color-set oracle -/

/-- Oracle returning a set of `μ` missing colors at vertex `x` avoiding `C_U(x)`, parameterized by
the current coloring `χ` and separable collection `U` (Appendix A.1, Lemma A.5). -/
abbrev MultiMissingColorsOracle (V E : Type*) :=
  (E → Option ℕ) → Finset (UComponent V E) → V → Finset ℕ

/-- Validity of a `MultiMissingColorsOracle`: whenever `χ` is a proper partial `κ`-edge coloring
and `U` is separable, `clrs χ U x ⊆ miss_χ(x) \ C_U(x)` has cardinality `μ`. -/
def IsMultiMissingColorsOracle [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ μ : ℕ)
    (clrs : MultiMissingColorsOracle V E) : Prop :=
  ∀ χ U x, G.IsPartialColoring κ χ → G.IsSeparable κ χ U →
    G.IsMultiMissingColorsResult κ μ χ U x (clrs χ U x)

/-- Non-vacuity of `IsMultiMissingColorsOracle`: by multigraph Claim 5.5 (`multi_claim_5_5`),
whenever `deg(x) + μ ≤ κ` for every vertex `x` (in particular `κ = Δ + μ` and `μ = G.maxMult`),
a valid `MultiMissingColorsOracle` exists. -/
theorem exists_multiMissingColorsOracle [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} (hκ : ∀ x : V, G.deg x + μ ≤ κ) :
    ∃ clrs : MultiMissingColorsOracle V E, G.IsMultiMissingColorsOracle κ μ clrs := by
  classical
  refine ⟨fun χ U x =>
    if h : G.IsPartialColoring κ χ ∧ G.IsSeparable κ χ U then
      (exists_multiMissingColors_fn h.1 h.2 hκ).choose x
    else ∅, ?_⟩
  intro χ U x hχ hU
  have h : G.IsPartialColoring κ χ ∧ G.IsSeparable κ χ U := ⟨hχ, hU⟩
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true h)]
  exact (exists_multiMissingColors_fn hχ hU hκ).choose_spec x

/-- Extract a single missing color from a `MultiMissingColorsOracle` (valid whenever `1 ≤ μ`). -/
def singleOfMultiOracle (clrs : MultiMissingColorsOracle V E) : MissingColorOracle V E :=
  fun χ U x =>
    if h : (clrs χ U x).Nonempty then (clrs χ U x).min' h else 0

/-- When `1 ≤ μ`, extracting a single color from a `MultiMissingColorsOracle` yields a valid
`MissingColorOracle`. -/
theorem isMissingColorOracle_singleOfMultiOracle [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {clrs : MultiMissingColorsOracle V E}
    (hclrs : G.IsMultiMissingColorsOracle κ μ clrs) (hμ : 1 ≤ μ) :
    G.IsMissingColorOracle κ (singleOfMultiOracle clrs) := by
  intro χ U x hχ hU
  obtain ⟨hsub, hcard⟩ := hclrs χ U x hχ hU
  have hne : (clrs χ U x).Nonempty := Finset.card_pos.mp (by omega)
  dsimp only [singleOfMultiOracle]
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact hsub (Finset.min'_mem _ hne)

end EdgeGraph

/-! ### Vertex-disjoint multigraph Vizing fan sets -/

namespace MultiVizingFan

variable {V E : Type*}

/-- Two multigraph Vizing fans are *vertex-disjoint* if no vertex appears in both. -/
def VertexDisjoint (F₁ F₂ : MultiVizingFan V E) : Prop :=
  ∀ x, x ∈ F₁.vertices → x ∉ F₂.vertices

theorem VertexDisjoint.symm {F₁ F₂ : MultiVizingFan V E} (h : F₁.VertexDisjoint F₂) :
    F₂.VertexDisjoint F₁ :=
  fun x hx₂ hx₁ => h x hx₁ hx₂

/-- The `Finset` of all vertices appearing in a multigraph Vizing fan `F` (center and leaves). -/
def vertexSet [DecidableEq V] (F : MultiVizingFan V E) : Finset V :=
  F.vertices.toFinset

@[simp]
theorem mem_vertexSet [DecidableEq V] {F : MultiVizingFan V E} {v : V} :
    v ∈ F.vertexSet ↔ v = F.center ∨ v ∈ F.leafVertices := by
  simp [MultiVizingFan.vertexSet, MultiVizingFan.vertices]

theorem vertexDisjoint_iff_disjoint_vertexSet [DecidableEq V] {F₁ F₂ : MultiVizingFan V E} :
    F₁.VertexDisjoint F₂ ↔ Disjoint F₁.vertexSet F₂.vertexSet := by
  rw [Finset.disjoint_left]
  simp only [VertexDisjoint, vertexSet, List.mem_toFinset]

theorem VertexDisjoint.disjoint_vertexSet [DecidableEq V] {F₁ F₂ : MultiVizingFan V E}
    (h : F₁.VertexDisjoint F₂) : Disjoint F₁.vertexSet F₂.vertexSet :=
  vertexDisjoint_iff_disjoint_vertexSet.mp h

/-- The u-edge corresponding to a non-empty multigraph Vizing fan `F`. -/
def toUEdge (F : MultiVizingFan V E) (h : F.leaves ≠ []) : UEdge V E :=
  ⟨F.center, F.firstVertex h, F.firstEdge h, F.prime⟩

theorem isMultiVizingFanOfUEdge_iff {F : MultiVizingFan V E} {e : UEdge V E} :
    EdgeGraph.IsMultiVizingFanOfUEdge F e ↔ ∃ h : F.leaves ≠ [], F.toUEdge h = e := by
  constructor
  · rintro ⟨hc, hp, hne, hv, he⟩
    refine ⟨hne, ?_⟩
    cases e; simp only [toUEdge] at *; simp [hc, hp, hv, he]
  · rintro ⟨hne, rfl⟩
    exact ⟨rfl, rfl, hne, rfl, rfl⟩

/-- Extract the u-edge `(u, v₁, e₁, α)` associated with a non-empty multigraph Vizing fan `F`. -/
def uEdge? (F : MultiVizingFan V E) : Option (UEdge V E) :=
  match F.leaves with
  | [] => none
  | l :: _ => some ⟨F.center, l.vertex, l.edge, F.prime⟩

theorem uEdge?_eq_some_of_isMultiVizingFanOfUEdge {F : MultiVizingFan V E} {e : UEdge V E}
    (h : EdgeGraph.IsMultiVizingFanOfUEdge F e) : F.uEdge? = some e := by
  obtain ⟨hc, hp, hne, hv, hedge⟩ := h
  cases hl : F.leaves with
  | nil => exact absurd hl hne
  | cons l rest =>
    simp only [MultiVizingFan.uEdge?, hl]
    simp only [MultiVizingFan.firstVertex, MultiVizingFan.firstEdge, hl, List.head_cons] at hv hedge
    cases e
    simp only at hc hp hv hedge
    subst hc; subst hp; subst hv; subst hedge; rfl

theorem isMultiVizingFanOfUEdge_of_uEdge?_eq_some {F : MultiVizingFan V E} {e : UEdge V E}
    (h : F.uEdge? = some e) : EdgeGraph.IsMultiVizingFanOfUEdge F e := by
  cases hl : F.leaves with
  | nil => simp [MultiVizingFan.uEdge?, hl] at h
  | cons l rest =>
    simp only [MultiVizingFan.uEdge?, hl, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, by simp [hl], ?_, ?_⟩
    · simp [MultiVizingFan.firstVertex, hl]
    · simp [MultiVizingFan.firstEdge, hl]

end MultiVizingFan

section MultiFanCollections

variable {V E : Type*}

/-- A set `ℱ` of multigraph Vizing fans is *vertex-disjoint* if any two distinct fans in `ℱ` share
no vertex (center or leaf). -/
def MultiFansVertexDisjoint (ℱ : Finset (MultiVizingFan V E)) : Prop :=
  ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → F₁.VertexDisjoint F₂

theorem MultiFansVertexDisjoint.disjoint_vertexSet [DecidableEq V]
    {ℱ : Finset (MultiVizingFan V E)} (h : MultiFansVertexDisjoint ℱ)
    {F₁ F₂ : MultiVizingFan V E} (h1 : F₁ ∈ ℱ) (h2 : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) :
    Disjoint F₁.vertexSet F₂.vertexSet :=
  (h F₁ h1 F₂ h2 hne).disjoint_vertexSet

/-- A set `ℱ` of multigraph Vizing fans matches the `α`-primed u-edges `E_α(U)` in `U`. -/
def MultiFansMatchUEdges [DecidableEq V] [DecidableEq E]
    (U : Finset (UComponent V E)) (α : ℕ) (ℱ : Finset (MultiVizingFan V E)) : Prop :=
  (∀ F ∈ ℱ, ∃ e ∈ EdgeGraph.uEdgesOfColor U α, EdgeGraph.IsMultiVizingFanOfUEdge F e) ∧
  (∀ e ∈ EdgeGraph.uEdgesOfColor U α, ∃ F ∈ ℱ, EdgeGraph.IsMultiVizingFanOfUEdge F e)

theorem MultiFansMatchUEdges.card_eq [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {α : ℕ} {ℱ : Finset (MultiVizingFan V E)}
    (hdisj : MultiFansVertexDisjoint ℱ) (hmatch : MultiFansMatchUEdges U α ℱ) :
    ℱ.card = (EdgeGraph.uEdgesOfColor U α).card := by
  classical
  have hmap : ∀ F ∈ ℱ, ∃ e ∈ EdgeGraph.uEdgesOfColor U α, EdgeGraph.IsMultiVizingFanOfUEdge F e :=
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
      (by simp [MultiVizingFan.vertices]) (by rw [hc]; simp [MultiVizingFan.vertices])
  · intro e he
    obtain ⟨F, hF, hFe⟩ := hmatch.2 e he
    refine ⟨F, hF, ?_⟩
    obtain ⟨hne1, hto1⟩ := MultiVizingFan.isMultiVizingFanOfUEdge_iff.mp (hmap F hF).choose_spec.2
    obtain ⟨hne2, hto2⟩ := MultiVizingFan.isMultiVizingFanOfUEdge_iff.mp hFe
    exact hto1.symm.trans hto2

end MultiFanCollections

namespace EdgeGraph

variable {V E : Type*}

/-- **Output predicate of multigraph Lemma 7.1 and input predicate of multigraph `Reduce-U-Edges`**
(Appendix A.3, Section 7.1–7.2): `ℱ` is a set of pairwise vertex-disjoint `U`-avoiding multigraph
Vizing fans for all u-edges in `E_α(U)`. -/
structure IsGoodMultiFanSet [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UComponent V E)) (α : ℕ)
    (ℱ : Finset (MultiVizingFan V E)) : Prop where
  uAvoiding : ∀ F ∈ ℱ, G.IsMultiUAvoiding κ μ χ U F
  vertexDisjoint : MultiFansVertexDisjoint ℱ
  matchesUEdges : MultiFansMatchUEdges U α ℱ

/-- In a good multigraph fan set, `|ℱ| = |E_α(U)|`. -/
theorem IsGoodMultiFanSet.card_eq [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UComponent V E)} {α : ℕ} {ℱ : Finset (MultiVizingFan V E)}
    (hℱ : G.IsGoodMultiFanSet κ μ χ U α ℱ) :
    ℱ.card = (uEdgesOfColor U α).card :=
  hℱ.matchesUEdges.card_eq hℱ.vertexDisjoint

/-! ### Step 0 of multigraph `Prune-Vizing-Fans`: parallel `α`-primed u-edges -/

/-- State maintained during the parallel-u-edge preprocessing scan of multigraph `Prune-Vizing-Fans`
(`vizing-for-multi.tex`, lines 137–138): current coloring `χ`, collection `U`, unmatched u-edges
`par` keyed by unordered endpoint pair `G.ends e.edge`, and step count. -/
structure MultiPrunePreState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  par : List (UEdge V E)
  steps : ℕ

/-- One step of the parallel-u-edge preprocessing pass (`vizing-for-multi.tex:137–138`):
if `par` already contains a u-edge `e_j` parallel to `e_i`, color `e_i.edge ← e_i.color`, remove
both `e_i` and `e_j` from `U`, and delete `e_j` from `par` (4 steps); otherwise insert `e_i` into
`par` (1 step). -/
def multiPrunePreStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (st : MultiPrunePreState V E) (e_i : UEdge V E) : MultiPrunePreState V E :=
  match st.par.find? (fun e' => decide (G.ends e'.edge = G.ends e_i.edge)) with
  | some e_j =>
    let χ₁ := Function.update st.χ e_i.edge (some e_i.color)
    let U₁ := (st.U.erase (.edge e_i)).erase (.edge e_j)
    let par₁ := st.par.filter (fun e' => decide (e' ≠ e_j))
    ⟨χ₁, U₁, par₁, st.steps + 4⟩
  | none =>
    ⟨st.χ, st.U, e_i :: st.par, st.steps + 1⟩

/-- Step 0 of multigraph `Prune-Vizing-Fans` on an explicit list `es` of `E_α(U)`, including
`res.par.length` cleanup steps to zero the temporary hashmap `par`. -/
def multiPrunePreOn [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (χ : E → Option ℕ) (U : Finset (UComponent V E)) (es : List (UEdge V E)) :
    MultiPrunePreState V E :=
  let res := es.foldl (multiPrunePreStep G) ⟨χ, U, [], 0⟩
  ⟨res.χ, res.U, res.par, res.steps + res.par.length⟩

/-! ### Main loop of multigraph `Prune-Vizing-Fans` -/

/-- State maintained during the main fan-building scan of multigraph `Prune-Vizing-Fans`:
current coloring `χ`, collection `U`, active `(u-edge, multigraph fan)` list `fans`, and steps. -/
structure MultiPruneState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  fans : List (UEdge V E × MultiVizingFan V E)
  steps : ℕ

/-- Find the first 0-based leaf index `p` of `F` whose vertex appears in some fan of `fans`,
returning `some (p, (e_j, F_j))`, or `none` if all leaves of `F` are disjoint from `fans`. -/
def multiFirstLeafHit [DecidableEq V] (fans : List (UEdge V E × MultiVizingFan V E))
    (F : MultiVizingFan V E) : Option (ℕ × (UEdge V E × MultiVizingFan V E)) :=
  go 0 F.leaves
where
  go : ℕ → List (MultiFanLeaf V E) → Option (ℕ × (UEdge V E × MultiVizingFan V E))
  | _, [] => none
  | idx, l :: ls =>
    match fans.find? (fun p => decide (l.vertex ∈ p.2.vertices)) with
    | some hit => some (idx, hit)
    | none => go (idx + 1) ls

theorem multiFirstLeafHit_go_eq_none [DecidableEq V]
    {fans : List (UEdge V E × MultiVizingFan V E)} (k : ℕ) (ls : List (MultiFanLeaf V E))
    (h : multiFirstLeafHit.go fans k ls = none) :
    ∀ l ∈ ls, ∀ p ∈ fans, l.vertex ∉ p.2.vertices := by
  induction ls generalizing k with
  | nil => intro _ hl; simp at hl
  | cons hd tl ih =>
    simp only [multiFirstLeafHit.go] at h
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

theorem multiFirstLeafHit_eq_none [DecidableEq V]
    {fans : List (UEdge V E × MultiVizingFan V E)} {F : MultiVizingFan V E}
    (h : multiFirstLeafHit fans F = none) :
    ∀ l ∈ F.leaves, ∀ p ∈ fans, l.vertex ∉ p.2.vertices :=
  multiFirstLeafHit_go_eq_none 0 F.leaves h

theorem multiFirstLeafHit_go_eq_some [DecidableEq V]
    {fans : List (UEdge V E × MultiVizingFan V E)} (k : ℕ) (ls : List (MultiFanLeaf V E))
    {idx : ℕ} {hit : UEdge V E × MultiVizingFan V E}
    (h : multiFirstLeafHit.go fans k ls = some (idx, hit)) :
    k ≤ idx ∧ ∃ hlt : idx - k < ls.length,
      hit ∈ fans ∧
      ls[idx - k].vertex ∈ hit.2.vertices ∧
      ∀ (r : ℕ) (hr : r < idx - k), ∀ p ∈ fans, (ls[r]'(by omega)).vertex ∉ p.2.vertices := by
  induction ls generalizing k with
  | nil => simp [multiFirstLeafHit.go] at h
  | cons hd tl ih =>
    simp only [multiFirstLeafHit.go] at h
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

theorem multiFirstLeafHit_eq_some [DecidableEq V]
    {fans : List (UEdge V E × MultiVizingFan V E)} {F : MultiVizingFan V E}
    {idx : ℕ} {hit : UEdge V E × MultiVizingFan V E}
    (h : multiFirstLeafHit fans F = some (idx, hit)) :
    ∃ hlt : idx < F.leaves.length,
      hit ∈ fans ∧
      F.leaves[idx].vertex ∈ hit.2.vertices ∧
      ∀ (r : ℕ) (hr : r < idx), ∀ p ∈ fans, (F.leaves[r]'(by omega)).vertex ∉ p.2.vertices := by
  obtain ⟨_, hlt, hmem, hhit, hprev⟩ := multiFirstLeafHit_go_eq_some 0 F.leaves h
  exact ⟨by simpa using hlt, hmem, by simpa using hhit, fun r hr p hp => by
    simpa using hprev r (by simpa using hr) p hp⟩

/-- One iteration of the main loop of multigraph `Prune-Vizing-Fans`
(`vizing-for-multi.tex:133–140`, `build-ufans.tex:45–56`) processing the `α`-primed u-edge
`e_i = (u_i, v_i, e_i.edge, α)`.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can choose `β = α`, violating Definition 5.1 (`β ≠ α`). When
`singleOfMultiOracle clrs χ₂ U₂ w` returns `β = α`, `multiPruneStep` instead sets `χ(u_i, w) ← α`,
extending `χ` by one edge rather than forming an invalid u-fan (matching
`Vizing/ConstructUFans/PruneDefs.lean`). See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3". -/
noncomputable def multiPruneStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ μ : ℕ)
    (clrs : MultiMissingColorsOracle V E) (st : MultiPruneState V E) (e_i : UEdge V E) :
    MultiPruneState V E :=
  let fanRes := G.uAvoidingMultiVizingFan κ μ st.χ (clrs st.χ st.U) e_i
  let F_i := fanRes.1
  let fanSteps := fanRes.2
  let α := e_i.color
  match st.fans.find? (fun p => decide (e_i.center ∈ p.2.vertices)) with
  | some (e_j, F_j) =>
    -- Case 1: `u_i` is a leaf of `F_j`. Rotate `F_j` along its parent chain to `u_i`,
    -- color that fan edge `← α`, remove `F_j` from `fans`, and remove `e_i, e_j` from `U`.
    let q := F_j.leafVertices.idxOf e_i.center
    if hq : q < F_j.leaves.length then
      let χ₁ := rotateMultiFan st.χ F_j q
      let χ₂ := Function.update χ₁ F_j.leaves[q].edge (some α)
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
      let cost := fanSteps + 1 + (F_j.parentChain q).length + 1 + (F_j.leaves.length + 1) + 2
      ⟨χ₂, U₂, fans₂, st.steps + cost⟩
    else
      ⟨st.χ, st.U, st.fans, st.steps + fanSteps + 1⟩
  | none =>
    match multiFirstLeafHit st.fans F_i with
    | none =>
      -- Disjoint: add `(e_i, F_i)` to `fans`.
      let cost := fanSteps + (F_i.leaves.length + 1) + (F_i.leaves.length + 1)
      ⟨st.χ, st.U, (e_i, F_i) :: st.fans, st.steps + cost⟩
    | some (p, (e_j, F_j)) =>
      if hp : p < F_i.leaves.length then
        let w := F_i.leaves[p].vertex
        let e_iw := F_i.leaves[p].edge
        if w = F_j.center then
          -- Case 2: `w = u_j`. Rotate `F_i` along its parent chain to `w`, color `e_iw ← α`,
          -- remove `F_j` from `fans`, and remove `e_i, e_j` from `U`.
          let χ₁ := rotateMultiFan st.χ F_i p
          let χ₂ := Function.update χ₁ e_iw (some α)
          let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
          let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
          let cost := fanSteps + (p + 2) + (F_i.parentChain p).length + 1 + (F_j.leaves.length + 1) + 2
          ⟨χ₂, U₂, fans₂, st.steps + cost⟩
        else
          -- Case 3: `w` is a leaf of `F_j`. Rotate `F_i` to `p` and `F_j` to `q`,
          -- remove `e_i, e_j` from `U`, query `β := Missing-Color_U(w)`:
          -- if `β ≠ α`, insert u-fan `(w, u_i, u_j, e_iw, e_jw, β, α)`; else color `e_iw ← α`.
          let q := F_j.leafVertices.idxOf w
          if hq : q < F_j.leaves.length then
            let e_jw := F_j.leaves[q].edge
            let χ₁ := rotateMultiFan st.χ F_i p
            let χ₂ := rotateMultiFan χ₁ F_j q
            let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
            let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
            let β := singleOfMultiOracle clrs χ₂ U₂ w
            let cost := fanSteps + (p + 2) + (F_i.parentChain p).length +
              (F_j.parentChain q).length + 2 + 1 + 1 + (F_j.leaves.length + 1)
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

/-- Output of multigraph `Prune-Vizing-Fans`. -/
structure MultiPruneResult (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  fans : Finset (MultiVizingFan V E)
  steps : ℕ

/-- **Multigraph `Prune-Vizing-Fans`** (`vizing-for-multi.tex:133–140`, `build-ufans.tex:44–57`)
on an explicit scan order `es` of `E_α(U)`:
1. Runs Step 0 (`multiPrunePreOn`) to eliminate all parallel `α`-primed u-edges in `E_α(U)`.
2. Scans the remaining non-parallel `α`-primed u-edges (`pre.par`) with `multiPruneStep`.
3. Charges cleanup of the vertex-to-fan map `S` for remaining fans. -/
noncomputable def multiPruneVizingFansOn [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ μ : ℕ) (clrs : MultiMissingColorsOracle V E) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (es : List (UEdge V E)) : MultiPruneResult V E :=
  let pre := multiPrunePreOn G χ U es
  let final := pre.par.foldl (multiPruneStep G κ μ clrs) ⟨pre.χ, pre.U, [], 0⟩
  let cleanup := (final.fans.map fun p => p.2.leaves.length + 1).sum
  ⟨final.χ, final.U, (final.fans.map Prod.snd).toFinset, pre.steps + final.steps + cleanup⟩

/-- **Multigraph `Prune-Vizing-Fans(U, α)`** scanning `E_α(U)` in canonical list order. -/
noncomputable def multiPruneVizingFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ μ : ℕ) (clrs : MultiMissingColorsOracle V E) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (α : ℕ) : MultiPruneResult V E :=
  multiPruneVizingFansOn G κ μ clrs χ U (uEdgesOfColor U α).toList

end EdgeGraph

end Vizing
