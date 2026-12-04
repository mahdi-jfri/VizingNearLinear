module

public import Vizing.ConstructUFans.PruneDefs

/-!
# Helper lemmas for `Prune-Vizing-Fans` (Section 7.1)

This file proves the local coloring, palette, count, separability, and fan-preservation lemmas
used in the inductive analysis of `Prune-Vizing-Fans` (`Vizing/ConstructUFans/Prune.lean`):

* `rotateFan` preserves `|uncolored|` (`rotateFan_card_uncolored`) and every `colorCount`
  (`rotateFan_colorCount`).
* Single-edge coloring `Function.update χ e₀ (some α)` of an uncolored edge decreases
  `|uncolored|` by `1` and increases `colorCount` of `α` by `1` while leaving other colors
  unchanged (`update_some_card_uncolored`, `update_some_colorCount`).
* Palette preservation outside a rotated fan prefix (`rotateFan_miss_eq_of_not_mem_prefix`) and
  monotonicity at the target leaf (`rotateFan_miss_subset_leaf_eq`).
* Preservation of a `U`-avoiding Vizing fan `F'` whose vertices are untouched by a coloring and
  collection update (`isUAvoiding_of_agree`).
* Double-rotation validity in Case 3 (`isUAvoiding_after_prefix_rotate`): rotating `F_i` up to its
  first vertex `w` hitting `F_j` keeps `F_j` a valid `(U \ {e_i})`-avoiding Vizing fan.
* Separability preservation when coloring an uncolored edge with `α` (Cases 1, 2, 3b) or adding a
  new u-fan `(w, u_i, u_j, β, α)` (Case 3a).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### `rotateFan` count preservation -/

/-- Helper: `F.leaves[r].edge` is injective in `r` for a valid Vizing fan `F`. -/
theorem IsVizingFan.leafEdge_inj [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < F.leaves.length) (hr₂ : r₂ < F.leaves.length)
    (heq : F.leaves[r₁].edge = F.leaves[r₂].edge) : r₁ = r₂ := by
  have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
  have hfin := hinj (a₁ := ⟨r₁, by simpa [VizingFan.leafEdges] using hr₁⟩)
    (a₂ := ⟨r₂, by simpa [VizingFan.leafEdges] using hr₂⟩)
    (by simpa [VizingFan.leafEdges] using heq)
  simpa using congrArg Fin.val hfin

/-- Helper: `F.leaves[r].vertex` is injective in `r` for a valid Vizing fan `F`. -/
theorem IsVizingFan.leafVertex_inj [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < F.leaves.length) (hr₂ : r₂ < F.leaves.length)
    (heq : F.leaves[r₁].vertex = F.leaves[r₂].vertex) : r₁ = r₂ := by
  have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
  have hfin := hinj (a₁ := ⟨r₁, by simpa [VizingFan.leafVertices] using hr₁⟩)
    (a₂ := ⟨r₂, by simpa [VizingFan.leafVertices] using hr₂⟩)
    (by simpa [VizingFan.leafVertices] using heq)
  simpa using congrArg Fin.val hfin

/-- Rotating colors around a Vizing fan `F` preserves the number of uncolored edges. -/
theorem IsVizingFan.rotateFan_card_uncolored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    (G.uncolored (rotateFan χ F i)).card = (G.uncolored χ).card := by
  cases i with
  | zero => rw [rotateFan_zero hF]
  | succ i' =>
    have h0 : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have he0_mem : F.leaves[0].edge ∈ G.uncolored χ :=
      mem_uncolored.mpr ⟨(hF.leaf_edges_mem _ (List.getElem_mem h0)).1, hF.first_uncolored⟩
    have hei_not : F.leaves[i' + 1].edge ∉ G.uncolored χ := by
      intro hmem
      have hnone := (mem_uncolored.mp hmem).2
      have hcol := hF.chain_color i' hi
      rw [hnone] at hcol; simp at hcol
    have huncol : G.uncolored (rotateFan χ F (i' + 1)) =
        insert F.leaves[i' + 1].edge ((G.uncolored χ).erase F.leaves[0].edge) := by
      ext e
      simp only [mem_uncolored, Finset.mem_insert, Finset.mem_erase]
      by_cases hfe : e ∈ F.leafEdges
      · rw [VizingFan.leafEdges, List.mem_map] at hfe
        obtain ⟨l, hl, rfl⟩ := hfe
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        by_cases hlt : r < i' + 1
        · rw [rotateFan_leafEdge_lt hF hlt hr]
          have hne_i : F.leaves[r].edge ≠ F.leaves[i' + 1].edge := fun h => by
            have := hF.leafEdge_inj hr hi h; omega
          cases r with
          | zero => simp [hne_i]
          | succ s =>
            have hcol := hF.chain_color s hr
            simp [hne_i, hcol]
        · by_cases heq : r = i' + 1
          · subst heq
            rw [rotateFan_leafEdge_eq hF hr]
            exact ⟨fun _ => Or.inl rfl,
              fun _ => ⟨(hF.leaf_edges_mem _ (List.getElem_mem hr)).1, rfl⟩⟩
          · rw [rotateFan_leafEdge_gt hF (by omega) hr]
            have hne_i : F.leaves[r].edge ≠ F.leaves[i' + 1].edge := fun h =>
              heq (hF.leafEdge_inj hr hi h)
            have hne_0 : F.leaves[r].edge ≠ F.leaves[0].edge := fun h => by
              have := hF.leafEdge_inj hr h0 h; omega
            simp [hne_i, hne_0]
      · rw [rotateFan_of_not_mem _ _ _ hfe]
        have hne_i : e ≠ F.leaves[i' + 1].edge := fun h =>
          hfe (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)
        have hne_0 : e ≠ F.leaves[0].edge := fun h =>
          hfe (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem h0, rfl⟩)
        simp [hne_i, hne_0]
    rw [huncol, Finset.card_insert_of_notMem (fun h => hei_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem he0_mem]
    have hpos : 1 ≤ (G.uncolored χ).card := Finset.one_le_card.mpr ⟨_, he0_mem⟩
    omega

/-- Rotating colors around a Vizing fan `F` preserves the count `colorCount` of every color `γ`. -/
theorem IsVizingFan.rotateFan_colorCount [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) (γ : ℕ) :
    G.colorCount (rotateFan χ F i) γ = G.colorCount χ γ := by
  -- Bijection between `{e ∈ G.edges | rotateFan χ F i e = some γ}` and `{e ∈ G.edges | χ e = some γ}`:
  -- shifts `F.leaves[r].edge ↦ F.leaves[r + 1].edge` for `r < i` and fixes all other edges.
  let φ : E → E := fun e =>
    match F.leafEdges.idxOf? e with
    | some r => if hr : r < i ∧ r + 1 < F.leaves.length then F.leaves[r + 1].edge else e
    | none => e
  have hidx_get : ∀ (r : ℕ) (hr : r < F.leaves.length),
      F.leafEdges.idxOf? F.leaves[r].edge = some r := by
    intro r hr
    rw [List.idxOf?_eq_some_iff]
    refine ⟨by simpa [VizingFan.leafEdges] using hr, by simp [VizingFan.leafEdges], fun j hj => ?_⟩
    simp only [VizingFan.leafEdges, List.getElem_map]
    intro heq
    have := hF.leafEdge_inj (by omega) hr heq; omega
  have hφ_lt : ∀ {r : ℕ} (hri : r < i) (hr1 : r + 1 < F.leaves.length),
      φ F.leaves[r].edge = F.leaves[r + 1].edge := by
    intro r hri hr1
    simp only [φ, hidx_get r (by omega), hri, hr1, and_self, ↓reduceDIte]
  have hφ_gt : ∀ {r : ℕ} (hir : i < r) (hr : r < F.leaves.length),
      φ F.leaves[r].edge = F.leaves[r].edge := by
    intro r hir hr
    have hnot : ¬ (r < i ∧ r + 1 < F.leaves.length) := by omega
    simp only [φ, hidx_get r hr, hnot, ↓reduceDIte]
  have hφ_not : ∀ {e : E}, e ∉ F.leafEdges → φ e = e := by
    intro e he
    simp only [φ, List.idxOf?_eq_none_iff.mpr he]
  simp only [colorCount, colorClass]
  refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      by_cases hlt : r < i
      · have hr1 : r + 1 < F.leaves.length := by omega
        rw [hφ_lt hlt hr1]
        rw [rotateFan_leafEdge_lt hF hlt hr] at he
        exact ⟨(hF.leaf_edges_mem _ (List.getElem_mem hr1)).1,
          (hF.chain_color r hr1).trans he.2⟩
      · by_cases heq : r = i
        · subst heq; rw [rotateFan_leafEdge_eq hF hr] at he; simp at he
        · rw [hφ_gt (by omega) hr]
          rw [rotateFan_leafEdge_gt hF (by omega) hr] at he
          exact he
    · rw [hφ_not hfe]
      rw [rotateFan_of_not_mem _ _ _ hfe] at he
      exact he
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    by_cases h1 : e₁ ∈ F.leafEdges <;> by_cases h2 : e₂ ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at h1 h2
      obtain ⟨_, hl₁, rfl⟩ := h1; obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem hl₁
      obtain ⟨_, hl₂, rfl⟩ := h2; obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem hl₂
      have hne1 : r₁ ≠ i := fun h => by subst h; rw [rotateFan_leafEdge_eq hF hr₁] at he₁; simp at he₁
      have hne2 : r₂ ≠ i := fun h => by subst h; rw [rotateFan_leafEdge_eq hF hr₂] at he₂; simp at he₂
      by_cases hlt1 : r₁ < i <;> by_cases hlt2 : r₂ < i
      · rw [hφ_lt hlt1 (by omega), hφ_lt hlt2 (by omega)] at heq
        have := hF.leafEdge_inj (by omega) (by omega) heq
        have : r₁ = r₂ := by omega
        subst this; rfl
      · rw [hφ_lt hlt1 (by omega), hφ_gt (by omega) hr₂] at heq
        have := hF.leafEdge_inj (by omega) hr₂ heq; omega
      · rw [hφ_gt (by omega) hr₁, hφ_lt hlt2 (by omega)] at heq
        have := hF.leafEdge_inj hr₁ (by omega) heq; omega
      · rw [hφ_gt (by omega) hr₁, hφ_gt (by omega) hr₂] at heq
        exact heq
    · rw [hφ_not h2] at heq
      rw [VizingFan.leafEdges, List.mem_map] at h1
      obtain ⟨_, hl₁, rfl⟩ := h1; obtain ⟨r₁, hr₁, rfl⟩ := List.getElem_of_mem hl₁
      by_cases hlt1 : r₁ < i
      · rw [hφ_lt hlt1 (by omega)] at heq
        exact absurd (heq ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩) h2
      · by_cases heq1 : r₁ = i
        · subst heq1; rw [rotateFan_leafEdge_eq hF hr₁] at he₁; simp at he₁
        · rw [hφ_gt (by omega) hr₁] at heq
          exact absurd (heq ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr₁, rfl⟩) h2
    · rw [hφ_not h1] at heq
      rw [VizingFan.leafEdges, List.mem_map] at h2
      obtain ⟨_, hl₂, rfl⟩ := h2; obtain ⟨r₂, hr₂, rfl⟩ := List.getElem_of_mem hl₂
      by_cases hlt2 : r₂ < i
      · rw [hφ_lt hlt2 (by omega)] at heq
        exact absurd (heq.symm ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩) h1
      · by_cases heq2 : r₂ = i
        · subst heq2; rw [rotateFan_leafEdge_eq hF hr₂] at he₂; simp at he₂
        · rw [hφ_gt (by omega) hr₂] at heq
          exact absurd (heq.symm ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr₂, rfl⟩) h1
    · rw [hφ_not h1, hφ_not h2] at heq; exact heq
  · intro e he
    rw [Finset.mem_filter] at he
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨_, hl, rfl⟩ := hfe; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      cases r with
      | zero => rw [hF.first_uncolored] at he; simp at he
      | succ s =>
        by_cases hsi : s < i
        · refine ⟨F.leaves[s]'(by omega) |>.edge, ?_, hφ_lt hsi hr⟩
          rw [Finset.mem_filter]
          refine ⟨(hF.leaf_edges_mem _ (List.getElem_mem (by omega))).1, ?_⟩
          rw [rotateFan_leafEdge_lt hF hsi (by omega)]
          have hchain := hF.chain_color s hr
          rw [he.2] at hchain; exact hchain.symm
        · refine ⟨F.leaves[s + 1].edge, ?_, hφ_gt (by omega) hr⟩
          rw [Finset.mem_filter]
          exact ⟨he.1, by rw [rotateFan_leafEdge_gt hF (by omega) hr]; exact he.2⟩
    · refine ⟨e, ?_, hφ_not hfe⟩
      rw [Finset.mem_filter]
      exact ⟨he.1, by rw [rotateFan_of_not_mem _ _ _ hfe]; exact he.2⟩

/-! ### Single-edge coloring counts -/

theorem update_some_card_uncolored [DecidableEq E] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {e₀ : E} (he₀ : e₀ ∈ G.edges) (hnone : χ e₀ = none) (α : ℕ) :
    (G.uncolored (Function.update χ e₀ (some α))).card + 1 = (G.uncolored χ).card := by
  have heq : G.uncolored (Function.update χ e₀ (some α)) = (G.uncolored χ).erase e₀ := by
    ext e
    simp only [mem_uncolored, Finset.mem_erase]
    by_cases h : e = e₀
    · subst h; simp
    · simp [h]
  have hmem : e₀ ∈ G.uncolored χ := mem_uncolored.mpr ⟨he₀, hnone⟩
  rw [heq, Finset.card_erase_of_mem hmem]
  have hpos : 1 ≤ (G.uncolored χ).card := Finset.one_le_card.mpr ⟨_, hmem⟩
  omega

theorem update_some_colorCount [DecidableEq E] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {e₀ : E} (he₀ : e₀ ∈ G.edges) (hnone : χ e₀ = none) (α γ : ℕ) :
    G.colorCount (Function.update χ e₀ (some α)) γ =
      G.colorCount χ γ + if γ = α then 1 else 0 := by
  by_cases hγα : γ = α
  · subst hγα
    have heq : G.edges.filter (fun e => Function.update χ e₀ (some γ) e = some γ) =
        insert e₀ (G.edges.filter fun e => χ e = some γ) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_insert]
      by_cases h : e = e₀
      · subst h; simp [he₀]
      · simp [h]
    have hnot : e₀ ∉ G.edges.filter (fun e => χ e = some γ) := by
      simp [hnone]
    simp only [colorCount, colorClass, heq, Finset.card_insert_of_notMem hnot, ↓reduceIte]
  · have heq : G.edges.filter (fun e => Function.update χ e₀ (some α) e = some γ) =
        G.edges.filter (fun e => χ e = some γ) := by
      ext e
      simp only [Finset.mem_filter]
      by_cases h : e = e₀
      · subst h; simp [hnone, Ne.symm hγα]
      · simp [Function.update_of_ne h]
    simp [colorCount, colorClass, heq, hγα]

/-! ### Palette and edge locality of `rotateFan` -/

/-- Rotating `F` up to index `i` leaves every edge not incident to `F.center` unchanged. -/
theorem IsVizingFan.rotateFan_eq_of_center_not_mem [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (i : ℕ) {e : E} (hc : F.center ∉ G.ends e) :
    rotateFan χ F i e = χ e := by
  apply rotateFan_of_not_mem
  intro hmem
  rw [VizingFan.leafEdges, List.mem_map] at hmem
  obtain ⟨l, hl, rfl⟩ := hmem
  exact hc (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)

/-- Rotating `F` up to index `i` leaves any edge unchanged if it has an endpoint not in the rotated
prefix `{F.center} ∪ {F.leaves[r].vertex | r ≤ i}`. -/
theorem IsVizingFan.rotateFan_eq_of_endpoint_not_in_prefix [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) {e : E} {x : V}
    (hx : x ∈ G.ends e) (hxc : x ≠ F.center)
    (hxl : ∀ (r : ℕ) (hr : r ≤ i), x ≠ (F.leaves[r]'(by omega)).vertex) :
    rotateFan χ F i e = χ e := by
  by_cases hfe : e ∈ F.leafEdges
  · rw [VizingFan.leafEdges, List.mem_map] at hfe
    obtain ⟨l, hl, rfl⟩ := hfe
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hm := (hF.leaf_edges_mem _ (List.getElem_mem hr)).2
    rw [hm, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact absurd rfl hxc
    · have hgt : i < r := by
        by_contra hle; exact hxl r (by omega) rfl
      exact rotateFan_leafEdge_gt hF hgt hr
  · exact rotateFan_of_not_mem _ _ _ hfe

/-- Rotating `F` up to index `i` leaves `miss(x)` unchanged for any vertex `x` outside the rotated
prefix `{F.center} ∪ {F.leaves[r].vertex | r ≤ i}`. -/
theorem IsVizingFan.rotateFan_miss_eq_of_not_mem_prefix [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) {x : V}
    (hxc : x ≠ F.center)
    (hxl : ∀ (r : ℕ) (hr : r ≤ i), x ≠ (F.leaves[r]'(by omega)).vertex) :
    G.miss κ (rotateFan χ F i) x = G.miss κ χ x := by
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun hxe => ?_
  rw [hF.rotateFan_eq_of_endpoint_not_in_prefix hi hxe hxc hxl]

/-- Rotating `F` up to index `i` never removes any color from `miss(F.leaves[i].vertex)`. -/
theorem IsVizingFan.rotateFan_miss_subset_leaf_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    G.miss κ χ F.leaves[i].vertex ⊆ G.miss κ (rotateFan χ F i) F.leaves[i].vertex := by
  intro c hc
  by_contra hnot
  obtain ⟨r, hri, hr, hv, _⟩ := hF.mem_sdiff_miss_rotateFan hi hc hnot
  have := hF.leafVertex_inj hi hr hv
  omega

/-! ### Preservation of `U`-avoiding Vizing fans -/

/-- If `χ'` agrees with `χ` on every edge incident to any vertex of `F'`, and `C_{U'}(x) ⊆ C_U(x)`
for every leaf `x` of `F'`, then `F'` stays a valid `U'`-avoiding Vizing fan under `χ'`. -/
theorem isUAvoiding_of_agree [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {U U' : Finset (UComponent V E)} {F' : VizingFan V E}
    (hF' : G.IsUAvoiding κ χ U F')
    (hχ_agree : ∀ e ∈ G.edges, (∃ x ∈ F'.vertices, x ∈ G.ends e) → χ' e = χ e)
    (hC_sub : ∀ l ∈ F'.leaves, assignedColors U' l.vertex ⊆ assignedColors U l.vertex) :
    G.IsUAvoiding κ χ' U' F' := by
  have hmiss_eq : ∀ x ∈ F'.vertices, G.miss κ χ' x = G.miss κ χ x := by
    intro x hx
    ext c
    simp only [mem_miss]
    refine and_congr_right fun _ => forall₂_congr fun e he => imp_congr_right fun hxe => ?_
    rw [hχ_agree e he ⟨x, hx, hxe⟩]
  have hleaf_eq : ∀ l ∈ F'.leaves, χ' l.edge = χ l.edge := by
    intro l hl
    have hm := hF'.1.leaf_edges_mem l hl
    exact hχ_agree l.edge hm.1 ⟨F'.center, by simp [VizingFan.vertices],
      by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  have hc_mem : F'.center ∈ F'.vertices := by simp [VizingFan.vertices]
  refine ⟨⟨hF'.1.nonempty, hF'.1.center_not_mem, hF'.1.leaves_nodup, ?_, ?_,
    hF'.1.leaf_edges_mem, ?_, ?_, ?_⟩, ?_⟩
  · rw [hmiss_eq F'.center hc_mem]; exact hF'.1.prime_miss
  · intro l hl
    have hl_mem : l.vertex ∈ F'.vertices := by
      simp [VizingFan.vertices, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩
    rw [hmiss_eq l.vertex hl_mem]; exact hF'.1.leaf_color_miss l hl
  · rw [hleaf_eq _ (List.getElem_mem _)]; exact hF'.1.first_uncolored
  · intro i hi
    rw [hleaf_eq _ (List.getElem_mem hi)]; exact hF'.1.chain_color i hi
  · rw [hmiss_eq F'.center hc_mem]; exact hF'.1.term_cond
  · intro l hl
    have hl_mem : l.vertex ∈ F'.vertices := by
      simp [VizingFan.vertices, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩
    have hmem := Finset.mem_sdiff.mp (hF'.2 l hl)
    rw [Finset.mem_sdiff, hmiss_eq l.vertex hl_mem]
    exact ⟨hmem.1, fun h => hmem.2 (hC_sub l hl h)⟩

/-- Double-rotation lemma for Case 3: if `F_i` is rotated up to its first leaf `p` intersecting
`F_j` (where `F_i.center ∉ F_j.vertices`, earlier leaves of `F_i` are disjoint from `F_j`, and
`F_i.leaves[p].vertex ≠ F_j.center`), then `F_j` remains a valid `(U.erase (.edge e_i))`-avoiding
Vizing fan under `rotateFan χ F_i p`. -/
theorem isUAvoiding_after_prefix_rotate [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    {F_i F_j : VizingFan V E} {p : ℕ} (hF_i : G.IsVizingFan κ χ F_i)
    (hF_j : G.IsUAvoiding κ χ U F_j) (hp : p < F_i.leaves.length)
    (hcenter_not : F_i.center ∉ F_j.vertices)
    (hprev_not : ∀ (r : ℕ) (hr : r < p), (F_i.leaves[r]'(by omega)).vertex ∉ F_j.vertices)
    (hw_ne_center : F_i.leaves[p].vertex ≠ F_j.center) (e_i : UEdge V E) :
    G.IsUAvoiding κ (rotateFan χ F_i p) (U.erase (.edge e_i)) F_j := by
  set χ₁ := rotateFan χ F_i p
  have hleaf_eq : ∀ l ∈ F_j.leaves, χ₁ l.edge = χ l.edge := by
    intro l hl
    have hm := hF_j.1.leaf_edges_mem l hl
    apply hF_i.rotateFan_eq_of_center_not_mem p
    rw [hm.2, Sym2.mem_iff]
    rintro (heq | heq)
    · exact hcenter_not (heq ▸ by simp [VizingFan.vertices])
    · exact hcenter_not (heq ▸ by
        simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩)
  have hmiss_center : G.miss κ χ₁ F_j.center = G.miss κ χ F_j.center := by
    apply hF_i.rotateFan_miss_eq_of_not_mem_prefix hp
    · intro heq; exact hcenter_not (heq ▸ by simp [VizingFan.vertices])
    · intro r hr heq
      by_cases hlt : r < p
      · exact hprev_not r hlt (heq ▸ by simp [VizingFan.vertices])
      · have hreq : r = p := by omega
        subst hreq; exact hw_ne_center heq.symm
  have hmiss_leaf_sub : ∀ l ∈ F_j.leaves, G.miss κ χ l.vertex ⊆ G.miss κ χ₁ l.vertex := by
    intro l hl
    by_cases hlw : l.vertex = F_i.leaves[p].vertex
    · rw [hlw]; exact hF_i.rotateFan_miss_subset_leaf_eq hp
    · have heq : G.miss κ χ₁ l.vertex = G.miss κ χ l.vertex := by
        apply hF_i.rotateFan_miss_eq_of_not_mem_prefix hp
        · intro heq
          exact hcenter_not (heq ▸ by
            simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
            exact Or.inr ⟨l, hl, rfl⟩)
        · intro r hr heq
          by_cases hlt : r < p
          · exact hprev_not r hlt (heq ▸ by
              simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
              exact Or.inr ⟨l, hl, rfl⟩)
          · have hreq : r = p := by omega
            subst hreq; exact hlw heq
      rw [heq]
  refine ⟨⟨hF_j.1.nonempty, hF_j.1.center_not_mem, hF_j.1.leaves_nodup, ?_, ?_,
    hF_j.1.leaf_edges_mem, ?_, ?_, ?_⟩, ?_⟩
  · rw [hmiss_center]; exact hF_j.1.prime_miss
  · intro l hl; exact hmiss_leaf_sub l hl (hF_j.1.leaf_color_miss l hl)
  · rw [hleaf_eq _ (List.getElem_mem _)]; exact hF_j.1.first_uncolored
  · intro i hi; rw [hleaf_eq _ (List.getElem_mem hi)]; exact hF_j.1.chain_color i hi
  · rw [hmiss_center]; exact hF_j.1.term_cond
  · intro l hl
    have hmem := Finset.mem_sdiff.mp (hF_j.2 l hl)
    rw [Finset.mem_sdiff]
    refine ⟨hmiss_leaf_sub l hl hmem.1, fun hc => hmem.2 ?_⟩
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩

/-! ### Separability preservation helpers -/

/-- Coloring an uncolored edge `e₀ = (u, v)` with color `α` preserves separability of `U₂`
provided `e₀` is not in any u-component of `U₂` and `α ∉ C_{U₂}(u) ∪ C_{U₂}(v)`. -/
theorem isSeparable_update_some [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U₂ : Finset (UComponent V E)} (hU₂ : G.IsSeparable κ χ U₂)
    {e₀ : E} {u v : V} {α : ℕ} (hends : G.ends e₀ = s(u, v))
    (he₀_not : ∀ g ∈ U₂, e₀ ∉ g.edges)
    (hα_u : α ∉ assignedColors U₂ u) (hα_v : α ∉ assignedColors U₂ v) :
    G.IsSeparable κ (Function.update χ e₀ (some α)) U₂ := by
  set χ' := Function.update χ e₀ (some α)
  refine ⟨fun g hg => ?_, hU₂.2.1, hU₂.2.2⟩
  by_contra hdam
  have hval := hU₂.1 g hg
  have hdam' : G.IsDamaged κ χ' g := hdam
  rw [isDamaged_iff_of_valid hval] at hdam'
  rcases hdam' with ⟨e, heg, hne⟩ | ⟨x, c, hcx, hnot⟩
  · have he_ne : e ≠ e₀ := fun h => he₀_not g hg (h ▸ heg)
    have hnone : χ e = none := by
      cases g with
      | fan f =>
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
        rcases heg with rfl | rfl
        · exact hval.2.2.2.2.2.2.1
        · exact hval.2.2.2.2.2.2.2.2.2.1
      | edge e' =>
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at heg
        subst heg; exact hval.2.2.1
    rw [show χ' e = χ e from Function.update_of_ne he_ne _ _] at hne
    exact hne hnone
  · have hc_miss : c ∈ G.miss κ χ x := hval.colorAt_mem_miss hcx
    have hbounds := (mem_miss.mp hc_miss).1
    obtain ⟨e, he, hxe, hce⟩ := exists_edge_of_not_mem_miss (Finset.mem_Icc.mpr hbounds) hnot
    have he_eq : e = e₀ := by
      by_contra hne
      rw [show χ' e = χ e from Function.update_of_ne hne _ _] at hce
      exact (mem_miss.mp hc_miss).2 e he hxe hce
    subst he_eq
    simp only [χ', Function.update_self, Option.some.injEq] at hce
    subst hce
    rw [hends, Sym2.mem_iff] at hxe
    rcases hxe with rfl | rfl
    · exact hα_u (mem_assignedColors.mpr ⟨g, hg, hcx⟩)
    · exact hα_v (mem_assignedColors.mpr ⟨g, hg, hcx⟩)

/-- Inserting a valid u-fan `f` into a separable collection `U₂` preserves separability provided
both edges of `f` are disjoint from `U₂` and `f`'s colors at its three vertices avoid `C_{U₂}`. -/
theorem isSeparable_insert_fan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U₂ : Finset (UComponent V E)} (hU₂ : G.IsSeparable κ χ U₂)
    {f : UFan V E} (hf : G.IsUFan κ χ f)
    (he₁_not : ∀ g ∈ U₂, f.edge₁ ∉ g.edges) (he₂_not : ∀ g ∈ U₂, f.edge₂ ∉ g.edges)
    (hα_c : f.alpha ∉ assignedColors U₂ f.center)
    (hβ_l₁ : f.beta ∉ assignedColors U₂ f.leaf₁)
    (hβ_l₂ : f.beta ∉ assignedColors U₂ f.leaf₂) :
    G.IsSeparable κ χ (insert (.fan f) U₂) := by
  have hf_col : ∀ x c, (UComponent.fan f).colorAt x = some c → c ∉ assignedColors U₂ x := by
    intro x c hxc
    simp only [UComponent.colorAt, UFan.colorAt] at hxc
    split_ifs at hxc with h1 h2
    · subst h1; simp only [Option.some.injEq] at hxc; subst hxc; exact hα_c
    · simp only [Option.some.injEq] at hxc; subst hxc
      rcases h2 with rfl | rfl
      · exact hβ_l₁
      · exact hβ_l₂
  have hf_disj : ∀ g ∈ U₂, Disjoint (UComponent.fan f).edges g.edges := by
    intro g hg
    rw [Finset.disjoint_left]
    intro e he
    simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact he₁_not g hg
    · exact he₂_not g hg
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    rw [Finset.mem_insert] at hg
    rcases hg with rfl | hg
    · exact hf
    · exact hU₂.1 g hg
  · intro g₁ hg₁ g₂ hg₂ hne
    rw [Finset.mem_insert] at hg₁ hg₂
    rcases hg₁ with rfl | hg₁ <;> rcases hg₂ with rfl | hg₂
    · exact absurd rfl hne
    · exact hf_disj g₂ hg₂
    · exact (hf_disj g₁ hg₁).symm
    · exact hU₂.2.1 g₁ hg₁ g₂ hg₂ hne
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    rw [Finset.mem_insert] at hg₁ hg₂
    rcases hg₁ with rfl | hg₁ <;> rcases hg₂ with rfl | hg₂
    · rfl
    · exact absurd (mem_assignedColors.mpr ⟨g₂, hg₂, hc₂⟩) (hf_col x c hc₁)
    · exact absurd (mem_assignedColors.mpr ⟨g₁, hg₁, hc₁⟩) (hf_col x c hc₂)
    · exact hU₂.2.2 x g₁ hg₁ g₂ hg₂ c hc₁ hc₂

/-- For a valid Vizing fan `F` of `e ∈ U` in a separable collection `U`, the `p`-th fan edge
`F.leaves[p].edge` does not belong to any u-component in `U.erase (.edge e)`. -/
theorem IsVizingFan.leafEdge_not_mem_other_uComponent [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) (hFe : IsVizingFanOfUEdge F e)
    {p : ℕ} (hp : p < F.leaves.length) {g : UComponent V E} (hg : g ∈ U.erase (.edge e)) :
    F.leaves[p].edge ∉ g.edges := by
  cases p with
  | zero =>
    obtain ⟨_, _, hne, _, hfe⟩ := hFe
    rw [F.firstEdge_eq_getElem hne] at hfe
    rw [hfe]
    rw [Finset.mem_erase] at hg
    have hdisj := hU.2.1 g hg.2 (.edge e) heU hg.1
    exact fun hmem => Finset.disjoint_left.mp hdisj hmem (by simp [UComponent.edges, UEdge.edges])
  | succ p' =>
    intro hmem
    have hcol := hF.chain_color p' hp
    have hval := hU.1 g (Finset.mem_of_mem_erase hg)
    have hnone : χ F.leaves[p' + 1].edge = none := by
      cases g with
      | fan f =>
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · rw [h1]; exact hval.2.2.2.2.2.2.1
        · rw [h2]; exact hval.2.2.2.2.2.2.2.2.2.1
      | edge e' =>
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at hmem
        rw [hmem]; exact hval.2.2.1
    rw [hnone] at hcol; simp at hcol

/-- In a separable collection `U`, after erasing a u-edge `e ∈ U`, its color `e.color` is no
longer in `assignedColors (U.erase (.edge e)) e.center`. -/
theorem IsSeparable.color_not_mem_assignedColors_erase [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U) :
    e.color ∉ assignedColors (U.erase (.edge e)) e.center := by
  intro hc
  obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
  rw [Finset.mem_erase] at hg
  have hec : (UComponent.edge e).colorAt e.center = some e.color := by
    simp [UComponent.colorAt, UEdge.colorAt]
  exact hg.1 (hU.2.2 e.center g hg.2 (.edge e) heU e.color hgc hec)

/-- In a separable collection `U`, distinct `α`-primed u-edges have distinct centers. -/
theorem IsSeparable.uEdge_centers_ne [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e₁ e₂ : UEdge V E}
    (h₁ : UComponent.edge e₁ ∈ U) (h₂ : UComponent.edge e₂ ∈ U)
    (hcol : e₁.color = e₂.color) (hne : e₁ ≠ e₂) :
    e₁.center ≠ e₂.center := by
  intro hc
  have h1 : (UComponent.edge e₁).colorAt e₁.center = some e₁.color := by
    simp [UComponent.colorAt, UEdge.colorAt]
  have h2 : (UComponent.edge e₂).colorAt e₁.center = some e₁.color := by
    simp [UComponent.colorAt, UEdge.colorAt, hc, hcol]
  exact hne (UComponent.edge.inj (hU.2.2 e₁.center (.edge e₁) h₁ (.edge e₂) h₂ e₁.color h1 h2))

end EdgeGraph

end Vizing
