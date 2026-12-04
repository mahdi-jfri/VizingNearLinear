module

public import Mathlib.Data.List.Nodup
public import Vizing.Coloring.Flip

/-!
# Vizing fans, rotation, and Algorithm 2 (`Vizing-Fan`) (Section 4)

This file formalizes Section 4 (`prelim.tex`, lines 7–42) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* **Definition 4.1 (`IsVizingFan`)**: an `α`-primed Vizing fan `F = (u, α), (v₁, c₁), …, (v_k, c_k)`
  with center `u`, leaves `v₁, …, v_k` (each carrying its edge `e_i` between `u` and `v_i` and
  missing color `c_i`), and trivial Vizing fans (`IsTrivial`).
* **Rotating a Vizing fan (`rotateFan`)**: setting `χ(u, v₁) ← c₁, …, χ(u, v_{i-1}) ← c_{i-1},
  χ(u, v_i) ← ⊥`, preserving `IsPartialColoring` and changing palettes only by removing `c_r` at
  leaf `v_r` for `r < i`.
* **Algorithm 2 (`vizingFan`)**: Lean model following the paper's listing line by line, proved to
  return a valid Vizing fan in `≤ 3 · deg(u) ≤ 3 · Δ` model steps (`vizingFan_spec`).
* Agreement lemma with the paper's simple-graph wording (`IsVizingFan.eq_of_isSimple`).
-/

@[expose] public section

namespace Vizing

/-- One leaf entry `(v_i, e_i, c_i)` of a Vizing fan, recording the leaf vertex `v_i`, the edge
`e_i` joining the center to `v_i`, and the color `c_i ∈ miss_χ(v_i)` assigned to `v_i`. -/
structure FanLeaf (V E : Type*) where
  vertex : V
  edge : E
  color : ℕ
  deriving DecidableEq

/-- A Vizing fan `F = (u, α), (v₁, c₁), …, (v_k, c_k)` (Definition 4.1, Section 4), with each leaf
carrying its incident edge `e_i` from `center` to `vertex`. -/
structure VizingFan (V E : Type*) where
  center : V
  prime : ℕ
  leaves : List (FanLeaf V E)
  deriving DecidableEq

namespace VizingFan

variable {V E : Type*}

/-- The list of leaf vertices `[v₁, …, v_k]` of `F`. -/
def leafVertices (F : VizingFan V E) : List V :=
  F.leaves.map (·.vertex)

/-- The list of fan edges `[e₁, …, e_k]` of `F`. -/
def leafEdges (F : VizingFan V E) : List E :=
  F.leaves.map (·.edge)

/-- The list of leaf colors `[c₁, …, c_k]` of `F`. -/
def leafColors (F : VizingFan V E) : List ℕ :=
  F.leaves.map (·.color)

/-- All vertices appearing in `F` (its center and leaves). -/
def vertices (F : VizingFan V E) : List V :=
  F.center :: F.leafVertices

/-- The last color `c_k` of a Vizing fan (`0` if `leaves` is empty). -/
def lastColor (F : VizingFan V E) : ℕ :=
  (F.leaves.getLast?.map (·.color)).getD 0

/-- The first leaf vertex `v₁` of `F` (when `F.leaves ≠ []`). -/
def firstVertex (F : VizingFan V E) (h : F.leaves ≠ []) : V :=
  (F.leaves.head h).vertex

/-- The first edge `e₁ = (u, v₁)` of `F` (when `F.leaves ≠ []`). -/
def firstEdge (F : VizingFan V E) (h : F.leaves ≠ []) : E :=
  (F.leaves.head h).edge

/-- A Vizing fan `F` is *trivial* if `c_k ∈ miss_χ(u)` (Section 4). -/
def IsTrivial [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (F : VizingFan V E) : Prop :=
  F.lastColor ∈ G.miss κ χ F.center

instance [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (F : VizingFan V E) : Decidable (F.IsTrivial G κ χ) :=
  inferInstanceAs (Decidable (F.lastColor ∈ G.miss κ χ F.center))

theorem lastColor_eq_getElem {F : VizingFan V E} (hne : F.leaves ≠ []) :
    F.lastColor = (F.leaves[F.leaves.length - 1]'(by
      have := List.length_pos_iff.mpr hne; omega)).color := by
  simp [lastColor, List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]

theorem firstEdge_eq_getElem {F : VizingFan V E} (hne : F.leaves ≠ []) :
    F.firstEdge hne = (F.leaves[0]'(List.length_pos_iff.mpr hne)).edge := by
  simp [firstEdge, List.head_eq_getElem_zero]

theorem firstVertex_eq_getElem {F : VizingFan V E} (hne : F.leaves ≠ []) :
    F.firstVertex hne = (F.leaves[0]'(List.length_pos_iff.mpr hne)).vertex := by
  simp [firstVertex, List.head_eq_getElem_zero]

end VizingFan

namespace EdgeGraph

variable {V E : Type*}

/-- **Definition 4.1 (Vizing fan, Section 4).**
A Vizing fan `F = (u, α), (v₁, c₁), …, (v_k, c_k)` has `k ≥ 1`, distinct vertices
`u, v₁, …, v_k`, and satisfies:
1. `α ∈ miss_χ(u)` and `c_i ∈ miss_χ(v_i)` for all `i ∈ [k]`.
2. `v₁, …, v_k` are distinct neighbors of `u` via edges `e_i` with `ends e_i = s(u, v_i)`.
3. `χ(e₁) = ⊥` and `χ(e_i) = c_{i-1}` for all `i > 1`.
4. Either `c_k ∈ miss_χ(u)` or `c_k ∈ {c₁, …, c_{k-1}}`. -/
structure IsVizingFan [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (F : VizingFan V E) : Prop where
  nonempty : F.leaves ≠ []
  center_not_mem : F.center ∉ F.leafVertices
  leaves_nodup : F.leafVertices.Nodup
  prime_miss : F.prime ∈ G.miss κ χ F.center
  leaf_color_miss : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ l.vertex
  leaf_edges_mem : ∀ l ∈ F.leaves, l.edge ∈ G.edges ∧ G.ends l.edge = s(F.center, l.vertex)
  first_uncolored : χ (F.leaves[0]'(List.length_pos_iff.mpr nonempty)).edge = none
  chain_color : ∀ (i : ℕ) (hi : i + 1 < F.leaves.length),
    χ F.leaves[i + 1].edge = some (F.leaves[i]'(by omega)).color
  term_cond : F.lastColor ∈ G.miss κ χ F.center ∨
    ∃ (i : ℕ) (hi : i + 1 < F.leaves.length), (F.leaves[i]'(by omega)).color = F.lastColor

/-! ### Basic structural properties of Vizing fans -/

theorem IsVizingFan.vertices_nodup [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    F.vertices.Nodup :=
  List.nodup_cons.mpr ⟨hF.center_not_mem, hF.leaves_nodup⟩

theorem IsVizingFan.leafEdges_nodup [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    F.leafEdges.Nodup := by
  rw [VizingFan.leafEdges, List.nodup_map_iff_inj_on]
  · intro l₁ hl₁ l₂ hl₂ heq
    have h1 := (hF.leaf_edges_mem l₁ hl₁).2
    have h2 := (hF.leaf_edges_mem l₂ hl₂).2
    rw [heq] at h1
    have hv : l₁.vertex = l₂.vertex := Sym2.congr_right.mp (h1.symm.trans h2)
    -- `l₁` and `l₂` share vertex and `leafVertices` is `Nodup`, so `l₁ = l₂`!
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hl₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hl₂
    have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa [VizingFan.leafVertices] using hi₁⟩)
      (a₂ := ⟨i₂, by simpa [VizingFan.leafVertices] using hi₂⟩) (by simpa [VizingFan.leafVertices] using hv)
    have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
    subst hii; rfl
  · exact List.Nodup.of_map _ hF.leaves_nodup

theorem IsVizingFan.length_le_deg [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    F.leaves.length ≤ G.deg F.center := by
  classical
  have hsub : F.leafEdges.toFinset ⊆ G.incident F.center := by
    intro e he
    rw [List.mem_toFinset, VizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hm := hF.leaf_edges_mem l hl
    exact mem_incident.mpr ⟨hm.1, by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  calc F.leaves.length = F.leafEdges.length := by simp [VizingFan.leafEdges]
    _ = F.leafEdges.toFinset.card := (List.toFinset_card_of_nodup hF.leafEdges_nodup).symm
    _ ≤ (G.incident F.center).card := Finset.card_le_card hsub

theorem IsVizingFan.length_le_maxDeg [Fintype V] [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    F.leaves.length ≤ G.maxDeg :=
  le_trans hF.length_le_deg (G.deg_le_maxDeg F.center)

/-- None of the first `k - 1` colors `c₁, …, c_{k-1}` of a Vizing fan is missing at the center `u`
(since `χ(u, v_{i+1}) = c_i`), and hence none equals `F.prime`. -/
theorem IsVizingFan.init_color_not_mem_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i + 1 < F.leaves.length) :
    (F.leaves[i]'(by omega)).color ∉ G.miss κ χ F.center := by
  have hm := hF.leaf_edges_mem F.leaves[i + 1] (List.getElem_mem hi)
  have hu : F.center ∈ G.ends F.leaves[i + 1].edge := by rw [hm.2]; exact Sym2.mem_mk_left _ _
  exact not_mem_miss_of_color hm.1 hu (hF.chain_color i hi)

theorem IsVizingFan.init_color_ne_prime [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i + 1 < F.leaves.length) :
    (F.leaves[i]'(by omega)).color ≠ F.prime :=
  fun heq => hF.init_color_not_mem_miss hi (heq ▸ hF.prime_miss)

/-- The first `k - 1` colors `c₁, …, c_{k-1}` of a Vizing fan are pairwise distinct (because they
appear on distinct edges `(u, v₂), …, (u, v_k)` incident to `u`). -/
theorem IsVizingFan.init_color_inj [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i j : ℕ}
    (hi : i + 1 < F.leaves.length) (hj : j + 1 < F.leaves.length)
    (heq : (F.leaves[i]'(by omega)).color = (F.leaves[j]'(by omega)).color) : i = j := by
  have hmi := hF.leaf_edges_mem F.leaves[i + 1] (List.getElem_mem hi)
  have hmj := hF.leaf_edges_mem F.leaves[j + 1] (List.getElem_mem hj)
  have hui : F.center ∈ G.ends F.leaves[i + 1].edge := by rw [hmi.2]; exact Sym2.mem_mk_left _ _
  have huj : F.center ∈ G.ends F.leaves[j + 1].edge := by rw [hmj.2]; exact Sym2.mem_mk_left _ _
  have hedge := hχ.eq_of_mem_ends_color hmi.1 hmj.1 hui huj
    (hF.chain_color i hi) (heq ▸ hF.chain_color j hj)
  have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
  have hfin := hinj (a₁ := ⟨i + 1, by simpa [VizingFan.leafEdges] using hi⟩)
    (a₂ := ⟨j + 1, by simpa [VizingFan.leafEdges] using hj⟩)
    (by simpa [VizingFan.leafEdges] using hedge)
  have hval : i + 1 = j + 1 := by simpa using congrArg Fin.val hfin
  omega

/-- For a non-trivial Vizing fan, there is a unique index `j` with `j + 1 < k` and `c_j = c_k`. -/
theorem IsVizingFan.exists_unique_repeat [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ) :
    ∃ j : ℕ, ∃ hj : j + 1 < F.leaves.length,
      (F.leaves[j]'(by omega)).color = F.lastColor ∧
      ∀ j' (hj' : j' + 1 < F.leaves.length),
        (F.leaves[j']'(by omega)).color = F.lastColor → j' = j := by
  rcases hF.term_cond with htriv | ⟨j, hj, hcj⟩
  · exact absurd htriv hnt
  · exact ⟨j, hj, hcj, fun j' hj' hcj' => hF.init_color_inj hχ hj' hj (hcj'.trans hcj.symm)⟩

/-- Agreement with the paper's simple-graph wording: in a simple graph, two Vizing fans with the
same center, prime color, and `(vertex, color)` leaf pairs have the exact same edges (hence are
equal). -/
theorem IsVizingFan.eq_of_isSimple [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ} {F₁ F₂ : VizingFan V E}
    (hF₁ : G.IsVizingFan κ χ F₁) (hF₂ : G.IsVizingFan κ χ F₂)
    (hc : F₁.center = F₂.center) (hp : F₁.prime = F₂.prime)
    (hl : F₁.leaves.map (fun l => (l.vertex, l.color)) =
          F₂.leaves.map (fun l => (l.vertex, l.color))) : F₁ = F₂ := by
  have hlen : F₁.leaves.length = F₂.leaves.length := by
    have := congrArg List.length hl; simpa using this
  have hleaves : F₁.leaves = F₂.leaves := by
    refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
    have hpair : (F₁.leaves[i].vertex, F₁.leaves[i].color) =
        (F₂.leaves[i].vertex, F₂.leaves[i].color) := by
      have hget := congrArg (fun l => l[i]?) hl
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] at hget
      exact hget
    have hv : F₁.leaves[i].vertex = F₂.leaves[i].vertex := congrArg Prod.fst hpair
    have hcol : F₁.leaves[i].color = F₂.leaves[i].color := congrArg Prod.snd hpair
    have hm1 := hF₁.leaf_edges_mem F₁.leaves[i] (List.getElem_mem hi₁)
    have hm2 := hF₂.leaf_edges_mem F₂.leaves[i] (List.getElem_mem hi₂)
    have he : F₁.leaves[i].edge = F₂.leaves[i].edge :=
      hsimp _ hm1.1 _ hm2.1 (by rw [hm1.2, hm2.2, hc, hv])
    cases h1 : F₁.leaves[i]; cases h2 : F₂.leaves[i]
    simp only [h1, h2] at hv hcol he
    subst hv; subst hcol; subst he; rfl
  cases F₁; cases F₂
  simp only at hc hp hleaves
  subst hc; subst hp; subst hleaves; rfl

/-! ### Rotating a Vizing fan -/

/-- **Rotating colors around a Vizing fan** `F` up to 0-based leaf index `i` (`i < F.leaves.length`,
Section 4): sets `χ(u, v₁) ← c₁, …, χ(u, v_i) ← c_i, χ(u, v_{i+1}) ← ⊥` (in 1-based indexing),
leaving all other edges unchanged. -/
def rotateFan [DecidableEq E] (χ : E → Option ℕ) (F : VizingFan V E) (i : ℕ) (e : E) :
    Option ℕ :=
  match F.leafEdges.idxOf? e with
  | some r =>
    if hr : r < i ∧ r < F.leaves.length then some F.leaves[r].color
    else if r = i then none
    else χ e
  | none => χ e

theorem rotateFan_of_not_mem [DecidableEq E] (χ : E → Option ℕ) (F : VizingFan V E) (i : ℕ)
    {e : E} (he : e ∉ F.leafEdges) : rotateFan χ F i e = χ e := by
  have hnone : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr he
  simp [rotateFan, hnone]

private theorem idxOf?_getElem_of_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) {r : ℕ} (hr : r < l.length) : l.idxOf? l[r] = some r := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hr, by simp, fun j hj => ?_⟩
  intro heq
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨r, hr⟩) heq
  have hval : j = r := by simpa using congrArg Fin.val hfin
  omega

theorem rotateFan_leafEdge_lt [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i r : ℕ} (hri : r < i) (hr : r < F.leaves.length) :
    rotateFan χ F i F.leaves[r].edge = some F.leaves[r].color := by
  have hidx : F.leafEdges.idxOf? F.leaves[r].edge = some r := by
    have h1 := idxOf?_getElem_of_nodup hF.leafEdges_nodup (r := r)
      (by simpa [VizingFan.leafEdges] using hr)
    simpa [VizingFan.leafEdges] using h1
  simp [rotateFan, hidx, hri, hr]

theorem rotateFan_leafEdge_eq [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i < F.leaves.length) :
    rotateFan χ F i F.leaves[i].edge = none := by
  have hidx : F.leafEdges.idxOf? F.leaves[i].edge = some i := by
    have h1 := idxOf?_getElem_of_nodup hF.leafEdges_nodup (r := i)
      (by simpa [VizingFan.leafEdges] using hi)
    simpa [VizingFan.leafEdges] using h1
  simp [rotateFan, hidx]

theorem rotateFan_leafEdge_gt [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i r : ℕ} (hir : i < r) (hr : r < F.leaves.length) :
    rotateFan χ F i F.leaves[r].edge = χ F.leaves[r].edge := by
  have hidx : F.leafEdges.idxOf? F.leaves[r].edge = some r := by
    have h1 := idxOf?_getElem_of_nodup hF.leafEdges_nodup (r := r)
      (by simpa [VizingFan.leafEdges] using hr)
    simpa [VizingFan.leafEdges] using h1
  have h1 : ¬ r < i := by omega
  have h2 : r ≠ i := by omega
  simp [rotateFan, hidx, h1, h2]

theorem rotateFan_zero [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    rotateFan χ F 0 = χ := by
  funext e
  by_cases he : e ∈ F.leafEdges
  · rw [VizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    cases r with
    | zero =>
      rw [rotateFan_leafEdge_eq hF hr, hF.first_uncolored]
    | succ s =>
      rw [rotateFan_leafEdge_gt hF (Nat.zero_lt_succ s) hr]
  · exact rotateFan_of_not_mem χ F 0 he

/-- Rotating colors around a Vizing fan `F` preserves `IsPartialColoring` (Section 4). -/
theorem IsVizingFan.rotateFan_isPartialColoring [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    G.IsPartialColoring κ (rotateFan χ F i) := by
  -- Helper: if `e = F.leaves[r].edge` with `r < i`, then `rotateFan χ F i e = some F.leaves[r].color`.
  have hmem_leafEdge : ∀ {e : E}, e ∈ F.leafEdges →
      ∃ r, ∃ hr : r < F.leaves.length, e = F.leaves[r].edge := by
    intro e he
    rw [VizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    exact ⟨r, hr, rfl⟩
  refine ⟨?_, ?_⟩
  · intro e he c hc
    by_cases hfe : e ∈ F.leafEdges
    · obtain ⟨r, hr, rfl⟩ := hmem_leafEdge hfe
      by_cases hlt : r < i
      · rw [rotateFan_leafEdge_lt hF hlt hr] at hc
        have hceq : c = F.leaves[r].color := (Option.some.inj hc).symm
        subst hceq
        exact (mem_miss.mp (hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr))).1
      · by_cases heq : r = i
        · subst heq; rw [rotateFan_leafEdge_eq hF hr] at hc; simp at hc
        · rw [rotateFan_leafEdge_gt hF (by omega) hr] at hc
          exact hχ.1 _ he c hc
    · rw [rotateFan_of_not_mem _ _ _ hfe] at hc
      exact hχ.1 _ he c hc
  · intro e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
    -- Helper: if `e₁ = F.leaves[r].edge` with `r < i`, then `e₂` cannot also have color `c = c_r`.
    have hchanged : ∀ {r : ℕ} (hri : r < i) (hr : r < F.leaves.length) {e' : E}
        (he' : e' ∈ G.edges) (hne' : F.leaves[r].edge ≠ e')
        (hw_r : w ∈ G.ends F.leaves[r].edge) (hw' : w ∈ G.ends e'),
        rotateFan χ F i e' = some F.leaves[r].color → False := by
      intro r hri hr e' he' hne' hw_r hw' hc'
      have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
      rw [hmr.2, Sym2.mem_iff] at hw_r
      rcases hw_r with rfl | rfl
      · -- `w = F.center`: in `χ`, edge `F.leaves[r + 1].edge` has color `c_r` at `F.center`!
        have hr1 : r + 1 < F.leaves.length := by omega
        have hmr1 := hF.leaf_edges_mem F.leaves[r + 1] (List.getElem_mem hr1)
        have hcr := hF.chain_color r hr1
        by_cases hfe' : e' ∈ F.leafEdges
        · obtain ⟨s, hs, rfl⟩ := hmem_leafEdge hfe'
          by_cases hslt : s < i
          · rw [rotateFan_leafEdge_lt hF hslt hs] at hc'
            have hcs : F.leaves[s].color = F.leaves[r].color := Option.some.inj hc'
            have hrs : s = r := hF.init_color_inj hχ (by omega) hr1 hcs
            subst hrs; exact hne' rfl
          · by_cases hseq : s = i
            · subst hseq; rw [rotateFan_leafEdge_eq hF hs] at hc'; simp at hc'
            · rw [rotateFan_leafEdge_gt hF (by omega) hs] at hc'
              -- `s > i ≥ r + 1`, so `F.leaves[s].edge ≠ F.leaves[r + 1].edge`!
              have hne_s : F.leaves[s].edge ≠ F.leaves[r + 1].edge := by
                intro heq
                have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
                have hfin := hinj (a₁ := ⟨s, by simpa [VizingFan.leafEdges] using hs⟩)
                  (a₂ := ⟨r + 1, by simpa [VizingFan.leafEdges] using hr1⟩)
                  (by simpa [VizingFan.leafEdges] using heq)
                have hval : s = r + 1 := by simpa using congrArg Fin.val hfin
                omega
              have hu1 : F.center ∈ G.ends F.leaves[r + 1].edge := by
                rw [hmr1.2]; exact Sym2.mem_mk_left _ _
              exact hχ.2 _ he' _ hmr1.1 hne_s ⟨F.center, hw', hu1⟩ _ hc' hcr
        · rw [rotateFan_of_not_mem _ _ _ hfe'] at hc'
          have hne_r1 : e' ≠ F.leaves[r + 1].edge := fun heq =>
            hfe' (heq ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr1, rfl⟩)
          have hu1 : F.center ∈ G.ends F.leaves[r + 1].edge := by
            rw [hmr1.2]; exact Sym2.mem_mk_left _ _
          exact hχ.2 _ he' _ hmr1.1 hne_r1 ⟨F.center, hw', hu1⟩ _ hc' hcr
      · -- `w = F.leaves[r].vertex`: no other fan edge is incident to `v_r`, and `c_r ∈ miss_χ(v_r)`!
        have hnot_fe' : e' ∉ F.leafEdges := by
          intro hfe'
          obtain ⟨s, hs, rfl⟩ := hmem_leafEdge hfe'
          have hms := hF.leaf_edges_mem F.leaves[s] (List.getElem_mem hs)
          rw [hms.2, Sym2.mem_iff] at hw'
          rcases hw' with hvc | hvv
          · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
          · have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
            have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
              (a₂ := ⟨s, by simpa [VizingFan.leafVertices] using hs⟩)
              (by simpa [VizingFan.leafVertices] using hvv)
            have hrs : r = s := by simpa using congrArg Fin.val hfin
            subst hrs; exact hne' rfl
        rw [rotateFan_of_not_mem _ _ _ hnot_fe'] at hc'
        exact (mem_miss.mp (hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr))).2 e' he' hw' hc'
    by_cases h1 : e₁ ∈ F.leafEdges
    · obtain ⟨r₁, hr₁, rfl⟩ := hmem_leafEdge h1
      by_cases hlt1 : r₁ < i
      · rw [rotateFan_leafEdge_lt hF hlt1 hr₁] at hc₁
        have hceq : c = F.leaves[r₁].color := (Option.some.inj hc₁).symm
        subst hceq
        exact hchanged hlt1 hr₁ he₂ hne hw₁ hw₂ hc₂
      · by_cases heq1 : r₁ = i
        · subst heq1; rw [rotateFan_leafEdge_eq hF hr₁] at hc₁; simp at hc₁
        · rw [rotateFan_leafEdge_gt hF (by omega) hr₁] at hc₁
          by_cases h2 : e₂ ∈ F.leafEdges
          · obtain ⟨r₂, hr₂, rfl⟩ := hmem_leafEdge h2
            by_cases hlt2 : r₂ < i
            · rw [rotateFan_leafEdge_lt hF hlt2 hr₂] at hc₂
              have hceq : c = F.leaves[r₂].color := (Option.some.inj hc₂).symm
              subst hceq
              exact hchanged hlt2 hr₂ he₁ hne.symm hw₂ hw₁
                (by rw [rotateFan_leafEdge_gt hF (by omega) hr₁]; exact hc₁)
            · by_cases heq2 : r₂ = i
              · subst heq2; rw [rotateFan_leafEdge_eq hF hr₂] at hc₂; simp at hc₂
              · rw [rotateFan_leafEdge_gt hF (by omega) hr₂] at hc₂
                exact hχ.2 _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
          · rw [rotateFan_of_not_mem _ _ _ h2] at hc₂
            exact hχ.2 _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
    · rw [rotateFan_of_not_mem _ _ _ h1] at hc₁
      by_cases h2 : e₂ ∈ F.leafEdges
      · obtain ⟨r₂, hr₂, rfl⟩ := hmem_leafEdge h2
        by_cases hlt2 : r₂ < i
        · rw [rotateFan_leafEdge_lt hF hlt2 hr₂] at hc₂
          have hceq : c = F.leaves[r₂].color := (Option.some.inj hc₂).symm
          subst hceq
          exact hchanged hlt2 hr₂ he₁ hne.symm hw₂ hw₁
            (by rw [rotateFan_of_not_mem _ _ _ h1]; exact hc₁)
        · by_cases heq2 : r₂ = i
          · subst heq2; rw [rotateFan_leafEdge_eq hF hr₂] at hc₂; simp at hc₂
          · rw [rotateFan_leafEdge_gt hF (by omega) hr₂] at hc₂
            exact hχ.2 _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
      · rw [rotateFan_of_not_mem _ _ _ h2] at hc₂
        exact hχ.2 _ he₁ _ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂

/-- Rotating a Vizing fan `F` leaves the palette of the center `u` unchanged. -/
theorem IsVizingFan.miss_rotateFan_center [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i < F.leaves.length) :
    G.miss κ (rotateFan χ F i) F.center = G.miss κ χ F.center := by
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => ⟨fun h e he hu hc => ?_, fun h e he hu hc => ?_⟩
  · -- Suppose `χ e = some c` at `u`; show some edge at `u` has color `c` after rotation.
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      by_cases hr0 : r = 0
      · subst hr0; rw [hF.first_uncolored] at hc; simp at hc
      · by_cases hri : r ≤ i
        · -- `1 ≤ r ≤ i`: `c = c_{r-1}`, which is now on `F.leaves[r - 1].edge`!
          have hchain := hF.chain_color (r - 1) (by omega)
          have hidx : r - 1 + 1 = r := by omega
          simp only [hidx] at hchain
          rw [hchain] at hc
          have hceq : c = (F.leaves[r - 1]'(by omega)).color := (Option.some.inj hc).symm
          have hm := hF.leaf_edges_mem (F.leaves[r - 1]'(by omega)) (List.getElem_mem (by omega))
          have hu' : F.center ∈ G.ends (F.leaves[r - 1]'(by omega)).edge := by
            rw [hm.2]; exact Sym2.mem_mk_left _ _
          exact h _ hm.1 hu' (by rw [rotateFan_leafEdge_lt hF (by omega) (by omega), hceq])
        · exact h _ he hu (by rw [rotateFan_leafEdge_gt hF (by omega) hr]; exact hc)
    · exact h _ he hu (by rw [rotateFan_of_not_mem _ _ _ hfe]; exact hc)
  · -- Conversely, suppose `rotateFan χ F i e = some c` at `u`; show some edge at `u` had color `c`.
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      by_cases hlt : r < i
      · rw [rotateFan_leafEdge_lt hF hlt hr] at hc
        have hceq : c = F.leaves[r].color := (Option.some.inj hc).symm
        have hr1 : r + 1 < F.leaves.length := by omega
        have hm1 := hF.leaf_edges_mem F.leaves[r + 1] (List.getElem_mem hr1)
        have hu1 : F.center ∈ G.ends F.leaves[r + 1].edge := by
          rw [hm1.2]; exact Sym2.mem_mk_left _ _
        exact h _ hm1.1 hu1 (by rw [hF.chain_color r hr1, hceq])
      · by_cases heq : r = i
        · subst heq; rw [rotateFan_leafEdge_eq hF hr] at hc; simp at hc
        · rw [rotateFan_leafEdge_gt hF (by omega) hr] at hc
          exact h _ he hu hc
    · rw [rotateFan_of_not_mem _ _ _ hfe] at hc
      exact h _ he hu hc

/-- Rotating colors around a Vizing fan `F` can only remove color `c_r` from the palette of leaf
`v_r` for `r < i` (used in Lemma 5.9, part 1). -/
theorem IsVizingFan.mem_sdiff_miss_rotateFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} (hi : i < F.leaves.length) {z : V} {c : ℕ}
    (hc : c ∈ G.miss κ χ z) (hc' : c ∉ G.miss κ (rotateFan χ F i) z) :
    ∃ r, ∃ _ : r < i, ∃ hr : r < F.leaves.length,
      z = F.leaves[r].vertex ∧ c = F.leaves[r].color := by
  have hbounds := (mem_miss.mp hc).1
  obtain ⟨e, he, hze, hce⟩ := exists_edge_of_not_mem_miss (Finset.mem_Icc.mpr hbounds) hc'
  have hfe : e ∈ F.leafEdges := by
    by_contra hnot
    rw [rotateFan_of_not_mem _ _ _ hnot] at hce
    exact (mem_miss.mp hc).2 e he hze hce
  rw [VizingFan.leafEdges, List.mem_map] at hfe
  obtain ⟨l, hl, rfl⟩ := hfe
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
  by_cases hlt : r < i
  · rw [rotateFan_leafEdge_lt hF hlt hr] at hce
    have hceq : c = F.leaves[r].color := (Option.some.inj hce).symm
    have hmr := hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hr)
    rw [hmr.2, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · rw [hF.miss_rotateFan_center hi] at hc'
      exact absurd hc hc'
    · exact ⟨r, hlt, hr, rfl, hceq⟩
  · by_cases heq : r = i
    · subst heq; rw [rotateFan_leafEdge_eq hF hr] at hce; simp at hce
    · rw [rotateFan_leafEdge_gt hF (by omega) hr] at hce
      exact absurd hce ((mem_miss.mp hc).2 _ he hze)

/-- The only edge that can change from uncolored to colored during `rotateFan` is the first edge
`e₁ = (u, v₁)` of `F` (when `i > 0`). -/
theorem IsVizingFan.rotateFan_newly_colored [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {i : ℕ} {e : E}
    (hnone : χ e = none) (hsome : rotateFan χ F i e ≠ none) :
    e = F.firstEdge hF.nonempty := by
  by_cases hfe : e ∈ F.leafEdges
  · rw [VizingFan.leafEdges, List.mem_map] at hfe
    obtain ⟨l, hl, rfl⟩ := hfe
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    cases r with
    | zero => rw [F.firstEdge_eq_getElem hF.nonempty]
    | succ s =>
      have hcol := hF.chain_color s hr
      rw [hnone] at hcol; simp at hcol
  · rw [rotateFan_of_not_mem _ _ _ hfe] at hsome
    exact absurd hnone hsome

/-! ### Algorithm 2 (`Vizing-Fan`) -/

/-- The unique edge incident to `u` with color `c` (modeling the data-structure query `φ'_u(c)`
of Section 9). -/
noncomputable def edgeOfColor (G : EdgeGraph V E) (χ : E → Option ℕ) (u : V) (c : ℕ) : Option E := by
  classical
  exact if h : ∃ e ∈ G.edges, u ∈ G.ends e ∧ χ e = some c then some h.choose else none

theorem edgeOfColor_eq_some [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {u : V} {c : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hnot : c ∉ G.miss κ χ u) :
    ∃ e, G.edgeOfColor χ u c = some e ∧ e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = some c := by
  classical
  have hex : ∃ e ∈ G.edges, u ∈ G.ends e ∧ χ e = some c := exists_edge_of_not_mem_miss hc hnot
  refine ⟨hex.choose, ?_, hex.choose_spec⟩
  simp only [edgeOfColor, hex, ↓reduceDIte]

/-- The `while` loop of Algorithm 2 (`Vizing-Fan`, Section 4), returning `(leaves, steps)` where
each data-structure lookup / query counts as one step. -/
noncomputable def vizingFanLoop [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (clr : V → ℕ) (u : V) :
    ℕ → List (FanLeaf V E) → ℕ → List (FanLeaf V E) × ℕ
  | 0, acc, steps => (acc, steps)
  | fuel + 1, acc, steps =>
    match acc.getLast? with
    | none => (acc, steps)
    | some last =>
      let c := last.color
      let prevColors := acc.dropLast.map (·.color)
      if c ∈ prevColors ∨ c ∈ G.miss κ χ u then
        (acc, steps + 1)
      else
        match G.edgeOfColor χ u c with
        | none => (acc, steps + 1)
        | some e' =>
          if hu : u ∈ G.ends e' then
            let v' := G.otherEnd hu
            vizingFanLoop G κ χ clr u fuel (acc ++ [⟨v', e', clr v'⟩]) (steps + 3)
          else (acc, steps + 1)

/-- **Algorithm 2 (`Vizing-Fan(u, v, α)`, Section 4).**
Given a missing-color choice `clr : V → ℕ` (with `clr x ∈ miss_χ(x)`), an uncolored edge `e`
between `u` and `v`, and `α ∈ miss_χ(u)`, returns `(F, steps)` where `F` is an `α`-primed Vizing
fan with center `u` and first leaf `v`, and `steps` counts the model steps (each data-structure
operation counting as one step). -/
noncomputable def vizingFan [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (clr : V → ℕ) (u v : V) (e : E) (α : ℕ) :
    VizingFan V E × ℕ :=
  let res := vizingFanLoop G κ χ clr u (G.deg u) [⟨v, e, clr v⟩] 1
  (⟨u, α, res.1⟩, res.2)

/-- Partial-fan invariant maintained by `vizingFanLoop` (conditions 1–3 of Definition 4.1, plus
distinctness of all leaves constructed so far and `l.color = clr l.vertex`). -/
private structure PartialFanInv [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (clr : V → ℕ) (u v : V) (e : E) (acc : List (FanLeaf V E)) : Prop where
  nonempty : acc ≠ []
  head_eq : acc.head nonempty = ⟨v, e, clr v⟩
  center_not_mem : u ∉ acc.map (·.vertex)
  leaves_nodup : (acc.map (·.vertex)).Nodup
  color_eq : ∀ l ∈ acc, l.color = clr l.vertex
  leaf_edges_mem : ∀ l ∈ acc, l.edge ∈ G.edges ∧ G.ends l.edge = s(u, l.vertex)
  chain_color : ∀ (i : ℕ) (hi : i + 1 < acc.length),
    χ acc[i + 1].edge = some (acc[i]'(by omega)).color

private theorem partialFanInv_length_le_deg [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {clr : V → ℕ} {u v : V} {e : E} {acc : List (FanLeaf V E)}
    (hinv : PartialFanInv G κ χ clr u v e acc) : acc.length ≤ G.deg u := by
  classical
  have hnodup_e : (acc.map (·.edge)).Nodup := by
    rw [List.nodup_map_iff_inj_on]
    · intro l₁ hl₁ l₂ hl₂ heq
      have h1 := (hinv.leaf_edges_mem l₁ hl₁).2
      have h2 := (hinv.leaf_edges_mem l₂ hl₂).2
      rw [heq] at h1
      have hv : l₁.vertex = l₂.vertex := Sym2.congr_right.mp (h1.symm.trans h2)
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hl₁
      obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem hl₂
      have hinj := List.nodup_iff_injective_getElem.mp hinv.leaves_nodup
      have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
        (by simpa using hv)
      have hii : i₁ = i₂ := by simpa using congrArg Fin.val hfin
      subst hii; rfl
    · exact List.Nodup.of_map _ hinv.leaves_nodup
  have hsub : (acc.map (·.edge)).toFinset ⊆ G.incident u := by
    intro e' he'
    rw [List.mem_toFinset, List.mem_map] at he'
    obtain ⟨l, hl, rfl⟩ := he'
    have hm := hinv.leaf_edges_mem l hl
    exact mem_incident.mpr ⟨hm.1, by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  calc acc.length = (acc.map (·.edge)).length := by simp
    _ = (acc.map (·.edge)).toFinset.card := (List.toFinset_card_of_nodup hnodup_e).symm
    _ ≤ (G.incident u).card := Finset.card_le_card hsub

/-- Correctness and step bound of `vizingFanLoop`. -/
private theorem vizingFanLoop_spec [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ}
    {clr : V → ℕ} (hclr : ∀ x, clr x ∈ G.miss κ χ x)
    {u v : V} {e : E} (hnone : χ e = none) :
    ∀ (fuel : ℕ) (acc : List (FanLeaf V E)) (steps : ℕ),
      PartialFanInv G κ χ clr u v e acc →
      G.deg u - acc.length < fuel →
      let res := vizingFanLoop G κ χ clr u fuel acc steps
      PartialFanInv G κ χ clr u v e res.1 ∧
      (∀ (h : res.1 ≠ []),
        let lastC := (res.1.getLast h).color
        lastC ∈ G.miss κ χ u ∨
          ∃ (i : ℕ) (hi : i + 1 < res.1.length), (res.1[i]'(by omega)).color = lastC) ∧
      res.2 + 3 * acc.length ≤ steps + 3 * res.1.length + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro acc steps _ hfuel; omega
  | succ fuel ih =>
    intro acc steps hinv hfuel
    have hne : acc ≠ [] := hinv.nonempty
    have hlast : acc.getLast? = some (acc.getLast hne) := List.getLast?_eq_some_getLast hne
    set last := acc.getLast hne
    set c := last.color
    set prevColors := acc.dropLast.map (·.color)
    by_cases hstop : c ∈ prevColors ∨ c ∈ G.miss κ χ u
    · have hunf : vizingFanLoop G κ χ clr u (fuel + 1) acc steps = (acc, steps + 1) := by
        rw [vizingFanLoop, hlast]
        simp only [c, last, prevColors, hstop, ↓reduceIte]
      dsimp only
      simp only [hunf]
      refine ⟨hinv, fun _ => ?_, by omega⟩
      rcases hstop with hprev | hmiss
      · right
        rw [List.mem_map] at hprev
        obtain ⟨l, hl, hlc⟩ := hprev
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have hi_lt : i + 1 < acc.length := by
          simp only [List.length_dropLast] at hi; omega
        refine ⟨i, hi_lt, ?_⟩
        simpa [List.getElem_dropLast] using hlc
      · left; exact hmiss
    · push Not at hstop
      have hc_miss_v : c ∈ G.miss κ χ last.vertex := by
        have hcol := hinv.color_eq last (List.getLast_mem hne)
        show last.color ∈ G.miss κ χ last.vertex
        rw [hcol]
        exact hclr last.vertex
      have hc_Icc : c ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hc_miss_v).1
      obtain ⟨e', he'_eq, he'_mem, hu_e', hce'⟩ := edgeOfColor_eq_some hc_Icc hstop.2
      set v' := G.otherEnd hu_e'
      have hunf : vizingFanLoop G κ χ clr u (fuel + 1) acc steps =
          vizingFanLoop G κ χ clr u fuel (acc ++ [⟨v', e', clr v'⟩]) (steps + 3) := by
        rw [vizingFanLoop, hlast]
        have hcond : ¬ (c ∈ prevColors ∨ c ∈ G.miss κ χ u) := by tauto
        simp only [c, last, prevColors, hcond, ↓reduceIte, he'_eq, hu_e', ↓reduceDIte, v']
      dsimp only
      simp only [hunf]
      have hends_e' : G.ends e' = s(u, v') := (G.otherEnd_spec hu_e').symm
      have hv'_ne_u : v' ≠ u := G.otherEnd_ne he'_mem hu_e'
      -- Show `v' ∉ acc.map (·.vertex)` using simplicity of `G` and `c ∉ prevColors`!
      have hv'_not_mem : v' ∉ acc.map (·.vertex) := by
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨l, hl, hlv⟩ := hmem
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        have hmi := hinv.leaf_edges_mem acc[i] (List.getElem_mem hi)
        -- Since `G` is simple, `e' = acc[i].edge`!
        have heq_e : e' = acc[i].edge :=
          hsimp _ he'_mem _ hmi.1 (by rw [hends_e', hmi.2, hlv])
        cases i with
        | zero =>
          have h0 : acc[0] = ⟨v, e, clr v⟩ := by
            rw [← List.head_eq_getElem_zero hne]; exact hinv.head_eq
          have hce0 : χ acc[0].edge = none := by rw [h0]; exact hnone
          rw [← heq_e, hce'] at hce0; simp at hce0
        | succ j =>
          have hcj := hinv.chain_color j hi
          rw [← heq_e, hce'] at hcj
          have hceq : (acc[j]'(by omega)).color = c := (Option.some.inj hcj).symm
          have hj_mem : c ∈ prevColors := by
            rw [List.mem_map]
            refine ⟨acc[j]'(by omega), ?_, hceq⟩
            have hj_dl : j < acc.dropLast.length := by simp; omega
            have hget : acc.dropLast[j] = acc[j]'(by omega) := List.getElem_dropLast hj_dl
            rw [← hget]
            exact List.getElem_mem hj_dl
          exact hstop.1 hj_mem
      -- Show `PartialFanInv` holds for `acc ++ [⟨v', e', clr v'⟩]`
      have hinv' : PartialFanInv G κ χ clr u v e (acc ++ [⟨v', e', clr v'⟩]) := by
        refine ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [List.head_append_of_ne_nil hne]; exact hinv.head_eq
        · simp [hinv.center_not_mem, hv'_ne_u.symm]
        · rw [List.map_append, List.map_singleton]
          exact List.nodup_append.mpr ⟨hinv.leaves_nodup, List.nodup_singleton v',
            fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hv'_not_mem ha⟩
        · intro l hl
          rw [List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact hinv.color_eq l hl
          · rfl
        · intro l hl
          rw [List.mem_append, List.mem_singleton] at hl
          rcases hl with hl | rfl
          · exact hinv.leaf_edges_mem l hl
          · exact ⟨he'_mem, hends_e'⟩
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i + 1 < acc.length
          · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega)]
            exact hinv.chain_color i hlt
          · have hi_eq : i = acc.length - 1 := by omega
            have hi1 : i + 1 = acc.length := by omega
            have hget1 : (acc ++ [⟨v', e', clr v'⟩])[i + 1]'(by simp; omega) =
                FanLeaf.mk v' e' (clr v') := by
              simp [hi1]
            have hget0 : (acc ++ [⟨v', e', clr v'⟩])[i]'(by simp; omega) = last := by
              rw [List.getElem_append_left (by omega)]
              have hgl : last = acc[acc.length - 1]'(by
                have := List.length_pos_iff.mpr hne; omega) := List.getLast_eq_getElem hne
              rw [hgl]; congr 1
            rw [hget1, hget0]
            exact hce'
      have hlen_le' := partialFanInv_length_le_deg hinv'
      simp only [List.length_append, List.length_singleton] at hlen_le'
      have hfuel' : G.deg u - (acc ++ [FanLeaf.mk v' e' (clr v')]).length < fuel := by
        simp only [List.length_append, List.length_singleton]; omega
      have hih := ih (acc ++ [⟨v', e', clr v'⟩]) (steps + 3) hinv' hfuel'
      refine ⟨hih.1, hih.2.1, ?_⟩
      have hsteps := hih.2.2
      simp only [List.length_append, List.length_singleton] at hsteps
      omega

/-- **Correctness and `O(Δ)` work bound of Algorithm 2 (`Vizing-Fan`, Section 4).**
Given a simple graph `G`, any edge-coloring function `χ` (without assuming `IsPartialColoring`),
a missing-color function `clr`, an uncolored edge `e = (u, v)`, and `α ∈ miss_χ(u)`, `vizingFan`
returns an `α`-primed Vizing fan `F` with center `u`, first leaf `v` (via `e`), every leaf `l`
colored by `clr l.vertex`, in at most `3 · deg(u)` steps (`≤ 3 · Δ`). -/
theorem vizingFan_spec [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ}
    {clr : V → ℕ} (hclr : ∀ x, clr x ∈ G.miss κ χ x)
    {u v : V} {e : E} (he : e ∈ G.edges) (hends : G.ends e = s(u, v)) (hnone : χ e = none)
    {α : ℕ} (hα : α ∈ G.miss κ χ u) :
    let res := G.vizingFan κ χ clr u v e α
    G.IsVizingFan κ χ res.1 ∧
    res.1.center = u ∧
    res.1.prime = α ∧
    (∀ h, res.1.firstVertex h = v ∧ res.1.firstEdge h = e) ∧
    (∀ l ∈ res.1.leaves, l.color = clr l.vertex) ∧
    res.2 ≤ 3 * G.deg u := by
  have huv : u ≠ v := ne_of_ends_eq he hends
  have hinit : PartialFanInv G κ χ clr u v e [⟨v, e, clr v⟩] := by
    refine ⟨by simp, rfl, by simp [huv], List.nodup_singleton v, ?_, ?_, ?_⟩
    · intro l hl; simp at hl; subst hl; rfl
    · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
    · intro i hi; simp at hi
  have hdeg_pos : 1 ≤ G.deg u := by
    have hmem : e ∈ G.incident u := mem_incident.mpr ⟨he, by rw [hends]; exact Sym2.mem_mk_left _ _⟩
    exact Finset.card_pos.mpr ⟨e, hmem⟩
  dsimp only [vizingFan]
  obtain ⟨hinv, hterm, hsteps⟩ :=
    vizingFanLoop_spec hsimp hclr hnone (G.deg u) [⟨v, e, clr v⟩] 1 hinit (by simp; omega)
  have hF : G.IsVizingFan κ χ
      ⟨u, α, (vizingFanLoop G κ χ clr u (G.deg u) [⟨v, e, clr v⟩] 1).1⟩ := by
    refine ⟨hinv.nonempty, hinv.center_not_mem, hinv.leaves_nodup, hα, ?_, hinv.leaf_edges_mem,
      ?_, hinv.chain_color, ?_⟩
    · intro l hl
      rw [hinv.color_eq l hl]
      exact hclr l.vertex
    · change χ ((vizingFanLoop G κ χ clr u (G.deg u) [⟨v, e, clr v⟩] 1).1[0]'(
        List.length_pos_iff.mpr hinv.nonempty)).edge = none
      rw [← List.head_eq_getElem_zero hinv.nonempty, hinv.head_eq]
      exact hnone
    · have ht := hterm hinv.nonempty
      have hlc : (VizingFan.mk u α
          (vizingFanLoop G κ χ clr u (G.deg u) [⟨v, e, clr v⟩] 1).1).lastColor =
          ((vizingFanLoop G κ χ clr u (G.deg u) [⟨v, e, clr v⟩] 1).1.getLast hinv.nonempty).color := by
        simp [VizingFan.lastColor, List.getLast?_eq_some_getLast hinv.nonempty]
      rw [hlc]
      exact ht
  refine ⟨hF, rfl, rfl, ?_, hinv.color_eq, ?_⟩
  · intro h
    simp only [VizingFan.firstVertex, VizingFan.firstEdge]
    rw [hinv.head_eq]
    exact ⟨rfl, rfl⟩
  · have hlen := hF.length_le_deg
    simp only [List.length_singleton] at hsteps
    dsimp only at hlen
    omega

end EdgeGraph

end Vizing
