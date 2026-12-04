module

public import Vizing.MultiConstruct.PruneDefs
public import Vizing.ConstructUFans.PruneHelpers

/-!
# Helper lemmas for multigraph `Prune-Vizing-Fans` (Appendix A.3, Section 7.1)

This file proves the local coloring, palette, count, and fan-preservation lemmas for multigraph
Vizing fan rotation (`rotateMultiFan` / `rotateChain`), reusing the graph-level separability and
single-edge coloring helpers from `Vizing/ConstructUFans/PruneHelpers.lean`:

* `IsValidRotationChain.rotateChain_card_uncolored` and `rotateChain_colorCount`: rotating any
  valid chain preserves `|uncolored|` and every `colorCount` (reused both here and in multigraph
  `Update-Path`).
* `IsMultiVizingFan.rotateMultiFan_card_uncolored` and `rotateMultiFan_colorCount`.
* Palette and edge locality of `rotateMultiFan` along `parentChain` (`parentChain_spec` guarantees
  every touched leaf index is `≤ i`): `rotateMultiFan_eq_of_center_not_mem`,
  `rotateMultiFan_eq_of_endpoint_not_in_prefix`, `rotateMultiFan_miss_eq_of_not_mem_prefix`, and
  `rotateMultiFan_miss_subset_leaf_eq`.
* Fan preservation: `isMultiUAvoiding_of_agree`, `isMultiUAvoiding_after_prefix_rotate`, and
  `IsMultiVizingFan.leafEdge_not_mem_other_uComponent`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### `rotateChain` and `rotateMultiFan` count preservation -/

/-- Rotating colors along a valid rotation chain preserves the number of uncolored edges. -/
theorem IsValidRotationChain.rotateChain_card_uncolored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) :
    (G.uncolored (rotateChain χ es)).card = (G.uncolored χ).card := by
  have hpos : 0 < es.length := List.length_pos_iff.mpr hc.nonempty
  have hnodup := hc.es_nodup
  by_cases hlen1 : es.length = 1
  · have hes : es = [es[0]'hpos] := by
      cases es with
      | nil => simp at hlen1
      | cons a t =>
        cases t with
        | nil => rfl
        | cons _ _ => simp at hlen1
    have hrot : rotateChain χ es = χ := by
      conv_lhs => rw [hes]
      exact rotateChain_singleton hc.first_uncolored
    rw [hrot]
  · have hge2 : 2 ≤ es.length := by omega
    let e0 := es[0]'hpos
    let elast := es[es.length - 1]'(by omega)
    have he0_mem : e0 ∈ G.uncolored χ :=
      mem_uncolored.mpr ⟨(hc.edges_mem 0 hpos).1, hc.first_uncolored⟩
    have helast_not : elast ∉ G.uncolored χ := by
      intro hmem
      have hnone := (mem_uncolored.mp hmem).2
      have hlt : es.length - 2 + 1 < es.length := by omega
      obtain ⟨c, hcol, _⟩ := hc.step_miss (es.length - 2) hlt
      have hidx : es.length - 2 + 1 = es.length - 1 := by omega
      simp only [hidx] at hcol
      rw [hnone] at hcol; simp at hcol
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have huncol : G.uncolored (rotateChain χ es) = insert elast ((G.uncolored χ).erase e0) := by
      ext e
      simp only [mem_uncolored, Finset.mem_insert, Finset.mem_erase]
      by_cases hmem : e ∈ es
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
        by_cases hlt : t + 1 < es.length
        · rw [rotateChain_getElem_lt χ hnodup hlt]
          obtain ⟨c, hct, _⟩ := hc.step_miss t hlt
          have hne_last : es[t] ≠ elast := fun heq => by
            have hfin := hinj (a₁ := ⟨t, ht⟩) (a₂ := ⟨es.length - 1, by omega⟩) heq
            have hval : t = es.length - 1 := by simpa using congrArg Fin.val hfin
            omega
          cases t with
          | zero => simp [hct, hne_last, e0]
          | succ s =>
            obtain ⟨c', hc', _⟩ := hc.step_miss s ht
            simp [hct, hc', hne_last]
        · have hteq : t = es.length - 1 := by omega
          subst hteq
          rw [rotateChain_getElem_last χ hnodup hc.nonempty]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨(hc.edges_mem _ ht).1, rfl⟩⟩
      · rw [rotateChain_of_not_mem _ _ hmem]
        have hne_last : e ≠ elast := fun h => hmem (h ▸ List.getElem_mem (by omega))
        have hne_0 : e ≠ e0 := fun h => hmem (h ▸ List.getElem_mem hpos)
        simp [hne_last, hne_0]
    rw [huncol, Finset.card_insert_of_notMem (fun h => helast_not (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem he0_mem]
    have h1 : 1 ≤ (G.uncolored χ).card := Finset.one_le_card.mpr ⟨_, he0_mem⟩
    omega

/-- Rotating colors along a valid rotation chain preserves `colorCount` for every color `γ`. -/
theorem IsValidRotationChain.rotateChain_colorCount [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) (γ : ℕ) :
    G.colorCount (rotateChain χ es) γ = G.colorCount χ γ := by
  have hnodup := hc.es_nodup
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hidx_get : ∀ {t : ℕ} (ht : t < es.length), es.idxOf? es[t] = some t := by
    intro t ht
    rw [List.idxOf?_eq_some_iff]
    refine ⟨ht, by simp, fun j hj heq => ?_⟩
    have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, ht⟩) heq
    have hval : j = t := by simpa using congrArg Fin.val hfin
    omega
  let φ : E → E := fun e =>
    match es.idxOf? e with
    | some t => if ht : t + 1 < es.length then es[t + 1]'ht else e
    | none => e
  have hφ_lt : ∀ {t : ℕ} (ht : t + 1 < es.length), φ (es[t]'(by omega)) = es[t + 1]'ht := by
    intro t ht
    simp only [φ, hidx_get (by omega : t < es.length), ht, ↓reduceDIte]
  have hφ_not : ∀ {e : E}, e ∉ es → φ e = e := by
    intro e he
    simp only [φ, List.idxOf?_eq_none_iff.mpr he]
  simp only [colorCount, colorClass]
  refine Finset.card_bij (fun e _ => φ e) ?_ ?_ ?_
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    by_cases hmem : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
      by_cases hlt : t + 1 < es.length
      · rw [hφ_lt hlt]
        rw [rotateChain_getElem_lt χ hnodup hlt] at he
        exact ⟨(hc.edges_mem (t + 1) hlt).1, he.2⟩
      · have hteq : t = es.length - 1 := by omega
        subst hteq
        rw [rotateChain_getElem_last χ hnodup hc.nonempty] at he
        simp at he
    · rw [hφ_not hmem]
      rw [rotateChain_of_not_mem _ _ hmem] at he
      exact he
  · intro e₁ he₁ e₂ he₂ heq
    rw [Finset.mem_filter] at he₁ he₂
    by_cases h1 : e₁ ∈ es <;> by_cases h2 : e₂ ∈ es
    · obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem h1
      obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem h2
      have hlt1 : t₁ + 1 < es.length := by
        by_contra hnot
        have hteq : t₁ = es.length - 1 := by omega
        subst hteq; rw [rotateChain_getElem_last χ hnodup hc.nonempty] at he₁; simp at he₁
      have hlt2 : t₂ + 1 < es.length := by
        by_contra hnot
        have hteq : t₂ = es.length - 1 := by omega
        subst hteq; rw [rotateChain_getElem_last χ hnodup hc.nonempty] at he₂; simp at he₂
      rw [hφ_lt hlt1, hφ_lt hlt2] at heq
      have hfin := hinj (a₁ := ⟨t₁ + 1, hlt1⟩) (a₂ := ⟨t₂ + 1, hlt2⟩) heq
      have hval : t₁ + 1 = t₂ + 1 := by simpa using congrArg Fin.val hfin
      have ht_eq : t₁ = t₂ := by omega
      subst ht_eq; rfl
    · obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem h1
      have hlt1 : t₁ + 1 < es.length := by
        by_contra hnot
        have hteq : t₁ = es.length - 1 := by omega
        subst hteq; rw [rotateChain_getElem_last χ hnodup hc.nonempty] at he₁; simp at he₁
      rw [hφ_lt hlt1, hφ_not h2] at heq
      exact absurd (heq ▸ List.getElem_mem hlt1) h2
    · obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem h2
      have hlt2 : t₂ + 1 < es.length := by
        by_contra hnot
        have hteq : t₂ = es.length - 1 := by omega
        subst hteq; rw [rotateChain_getElem_last χ hnodup hc.nonempty] at he₂; simp at he₂
      rw [hφ_not h1, hφ_lt hlt2] at heq
      exact absurd (heq.symm ▸ List.getElem_mem hlt2) h1
    · rw [hφ_not h1, hφ_not h2] at heq; exact heq
  · intro e he
    rw [Finset.mem_filter] at he
    by_cases hmem : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
      cases t with
      | zero => rw [hc.first_uncolored] at he; simp at he
      | succ s =>
        refine ⟨es[s]'(by omega), ?_, hφ_lt ht⟩
        rw [Finset.mem_filter]
        refine ⟨(hc.edges_mem s (by omega)).1, ?_⟩
        rw [rotateChain_getElem_lt χ hnodup ht]
        exact he.2
    · refine ⟨e, ?_, hφ_not hmem⟩
      rw [Finset.mem_filter]
      exact ⟨he.1, by rw [rotateChain_of_not_mem _ _ hmem]; exact he.2⟩

/-- Helper: `F.leaves[r].edge` is injective in `r` for a valid multigraph Vizing fan `F`. -/
theorem IsMultiVizingFan.leafEdge_inj [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < F.leaves.length) (hr₂ : r₂ < F.leaves.length)
    (heq : F.leaves[r₁].edge = F.leaves[r₂].edge) : r₁ = r₂ := by
  have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
  have hfin := hinj (a₁ := ⟨r₁, by simpa [MultiVizingFan.leafEdges] using hr₁⟩)
    (a₂ := ⟨r₂, by simpa [MultiVizingFan.leafEdges] using hr₂⟩)
    (by simpa [MultiVizingFan.leafEdges] using heq)
  simpa using congrArg Fin.val hfin

/-- Helper: `F.leaves[r].vertex` is injective in `r` for a valid multigraph Vizing fan `F`. -/
theorem IsMultiVizingFan.leafVertex_inj [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    {r₁ r₂ : ℕ} (hr₁ : r₁ < F.leaves.length) (hr₂ : r₂ < F.leaves.length)
    (heq : F.leaves[r₁].vertex = F.leaves[r₂].vertex) : r₁ = r₂ := by
  have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
  have hfin := hinj (a₁ := ⟨r₁, by simpa [MultiVizingFan.leafVertices] using hr₁⟩)
    (a₂ := ⟨r₂, by simpa [MultiVizingFan.leafVertices] using hr₂⟩)
    (by simpa [MultiVizingFan.leafVertices] using heq)
  simpa using congrArg Fin.val hfin

/-- Rotating colors around a multigraph Vizing fan `F` preserves the number of uncolored edges. -/
theorem IsMultiVizingFan.rotateMultiFan_card_uncolored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    (G.uncolored (rotateMultiFan χ F i)).card = (G.uncolored χ).card :=
  (hF.parentChain_isValidRotationChain hi).rotateChain_card_uncolored

/-- Rotating colors around a multigraph Vizing fan `F` preserves `colorCount` for every color `γ`. -/
theorem IsMultiVizingFan.rotateMultiFan_colorCount [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) (γ : ℕ) :
    G.colorCount (rotateMultiFan χ F i) γ = G.colorCount χ γ :=
  (hF.parentChain_isValidRotationChain hi).rotateChain_colorCount γ

/-! ### Palette and edge locality of `rotateMultiFan` -/

/-- Every edge on `F.parentChainEdges i` is a fan edge `F.leaves[r].edge` with `r ≤ i`. -/
theorem IsMultiVizingFan.mem_parentChainEdges_exists [DecidableEq V] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length)
    {e : E} (he : e ∈ F.parentChainEdges i) :
    ∃ r, ∃ _ : r ≤ i, ∃ hr : r < F.leaves.length, e = F.leaves[r].edge := by
  have hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem he
  rw [F.parentChainEdges_getElem hp hi ht]
  have ht' : t < (F.parentChain i).length := by rwa [F.parentChainEdges_length hp hi] at ht
  have hle : (F.parentChain i)[t]'ht' ≤ i := (F.parentChain_spec hp hi).2.1 _ (List.getElem_mem ht')
  exact ⟨(F.parentChain i)[t]'ht', hle, by omega, rfl⟩

/-- Rotating `F` along `parentChain i` leaves every edge not incident to `F.center` unchanged. -/
theorem IsMultiVizingFan.rotateMultiFan_eq_of_center_not_mem [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length)
    {e : E} (hc : F.center ∉ G.ends e) :
    rotateMultiFan χ F i e = χ e := by
  apply rotateChain_of_not_mem
  intro hmem
  obtain ⟨r, _, hr, rfl⟩ := hF.mem_parentChainEdges_exists hi hmem
  exact hc (by rw [(hF.leaf_edges_mem _ (List.getElem_mem hr)).2]; exact Sym2.mem_mk_left _ _)

/-- Rotating `F` along `parentChain i` leaves any edge unchanged if it has an endpoint not in the
prefix `{F.center} ∪ {F.leaves[r].vertex | r ≤ i}`. -/
theorem IsMultiVizingFan.rotateMultiFan_eq_of_endpoint_not_in_prefix [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) {e : E} {x : V}
    (hx : x ∈ G.ends e) (hxc : x ≠ F.center)
    (hxl : ∀ (r : ℕ) (hr : r ≤ i), x ≠ (F.leaves[r]'(by omega)).vertex) :
    rotateMultiFan χ F i e = χ e := by
  apply rotateChain_of_not_mem
  intro hmem
  obtain ⟨r, hri, hr, rfl⟩ := hF.mem_parentChainEdges_exists hi hmem
  have hm := (hF.leaf_edges_mem _ (List.getElem_mem hr)).2
  rw [hm, Sym2.mem_iff] at hx
  rcases hx with rfl | rfl
  · exact hxc rfl
  · exact hxl r hri rfl

/-- Rotating `F` along `parentChain i` leaves `miss(x)` unchanged for any vertex `x` outside the
prefix `{F.center} ∪ {F.leaves[r].vertex | r ≤ i}`. -/
theorem IsMultiVizingFan.rotateMultiFan_miss_eq_of_not_mem_prefix [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) {x : V}
    (hxc : x ≠ F.center)
    (hxl : ∀ (r : ℕ) (hr : r ≤ i), x ≠ (F.leaves[r]'(by omega)).vertex) :
    G.miss κ (rotateMultiFan χ F i) x = G.miss κ χ x := by
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun hxe => ?_
  rw [hF.rotateMultiFan_eq_of_endpoint_not_in_prefix hi hxe hxc hxl]

/-- Rotating `F` along `parentChain i` never removes any color from `miss(F.leaves[i].vertex)`. -/
theorem IsMultiVizingFan.rotateMultiFan_miss_subset_leaf_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    G.miss κ χ F.leaves[i].vertex ⊆ G.miss κ (rotateMultiFan χ F i) F.leaves[i].vertex := by
  intro c hc
  by_contra hnot
  obtain ⟨r, hri, hr, hv, _⟩ := hF.mem_sdiff_miss_rotateMultiFan hi hc hnot
  have := hF.leafVertex_inj hi hr hv
  omega

/-! ### Preservation of `U`-avoiding multigraph Vizing fans -/

/-- If `χ'` agrees with `χ` on every edge incident to any vertex of `F'`, and `C_{U'}(x) ⊆ C_U(x)`
for every leaf `x` of `F'`, then `F'` stays a valid `U'`-avoiding multigraph Vizing fan. -/
theorem isMultiUAvoiding_of_agree [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ' : E → Option ℕ} {U U' : Finset (UComponent V E)} {F' : MultiVizingFan V E}
    (hF' : G.IsMultiUAvoiding κ μ χ U F')
    (hχ_agree : ∀ e ∈ G.edges, (∃ x ∈ F'.vertices, x ∈ G.ends e) → χ' e = χ e)
    (hC_sub : ∀ l ∈ F'.leaves, assignedColors U' l.vertex ⊆ assignedColors U l.vertex) :
    G.IsMultiUAvoiding κ μ χ' U' F' := by
  have hmiss_eq : ∀ x ∈ F'.vertices, G.miss κ χ' x = G.miss κ χ x := by
    intro x hx
    ext c
    simp only [mem_miss]
    refine and_congr_right fun _ => forall₂_congr fun e he => imp_congr_right fun hxe => ?_
    rw [hχ_agree e he ⟨x, hx, hxe⟩]
  have hleaf_eq : ∀ l ∈ F'.leaves, χ' l.edge = χ l.edge := by
    intro l hl
    have hm := hF'.1.leaf_edges_mem l hl
    exact hχ_agree l.edge hm.1 ⟨F'.center, by simp [MultiVizingFan.vertices],
      by rw [hm.2]; exact Sym2.mem_mk_left _ _⟩
  have hc_mem : F'.center ∈ F'.vertices := by simp [MultiVizingFan.vertices]
  refine ⟨⟨hF'.1.nonempty, hF'.1.center_not_mem, hF'.1.leaves_nodup, ?_, ?_,
    hF'.1.leaf_colors_card, hF'.1.leaf_edges_mem, ?_, ?_, ?_, hF'.1.init_pairwise_disjoint, ?_⟩, ?_⟩
  · rw [hmiss_eq F'.center hc_mem]; exact hF'.1.prime_miss
  · intro l hl
    have hl_mem : l.vertex ∈ F'.vertices := by
      simp [MultiVizingFan.vertices, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩
    rw [hmiss_eq l.vertex hl_mem]; exact hF'.1.leaf_colors_miss l hl
  · rw [hleaf_eq _ (List.getElem_mem _)]; exact hF'.1.first_uncolored
  · intro i hi hpos
    rw [hleaf_eq _ (List.getElem_mem hi)]; exact hF'.1.parent_spec i hi hpos
  · intro i hi
    rw [hmiss_eq F'.center hc_mem]; exact hF'.1.init_disjoint_miss i hi
  · rw [hmiss_eq F'.center hc_mem]; exact hF'.1.term_cond
  · intro l hl c hc
    have hl_mem : l.vertex ∈ F'.vertices := by
      simp [MultiVizingFan.vertices, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩
    have hmem := Finset.mem_sdiff.mp (hF'.2 l hl hc)
    rw [Finset.mem_sdiff, hmiss_eq l.vertex hl_mem]
    exact ⟨hmem.1, fun h => hmem.2 (hC_sub l hl h)⟩

/-- Double-rotation lemma for Case 3 of multigraph `Prune-Vizing-Fans`:
if `F_i` is rotated along `parentChain p` up to its first leaf `p` intersecting `F_j` (where
`F_i.center ∉ F_j.vertices`, earlier leaves of `F_i` are disjoint from `F_j`, and
`F_i.leaves[p].vertex ≠ F_j.center`), then `F_j` remains a valid `(U.erase (.edge e_i))`-avoiding
multigraph Vizing fan under `rotateMultiFan χ F_i p`. -/
theorem isMultiUAvoiding_after_prefix_rotate [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    {F_i F_j : MultiVizingFan V E} {p : ℕ} (hF_i : G.IsMultiVizingFan κ μ χ F_i)
    (hF_j : G.IsMultiUAvoiding κ μ χ U F_j) (hp : p < F_i.leaves.length)
    (hcenter_not : F_i.center ∉ F_j.vertices)
    (hprev_not : ∀ (r : ℕ) (hr : r < p), (F_i.leaves[r]'(by omega)).vertex ∉ F_j.vertices)
    (hw_ne_center : F_i.leaves[p].vertex ≠ F_j.center) (e_i : UEdge V E) :
    G.IsMultiUAvoiding κ μ (rotateMultiFan χ F_i p) (U.erase (.edge e_i)) F_j := by
  set χ₁ := rotateMultiFan χ F_i p
  have hleaf_eq : ∀ l ∈ F_j.leaves, χ₁ l.edge = χ l.edge := by
    intro l hl
    have hm := hF_j.1.leaf_edges_mem l hl
    apply hF_i.rotateMultiFan_eq_of_center_not_mem hp
    rw [hm.2, Sym2.mem_iff]
    rintro (heq | heq)
    · exact hcenter_not (heq ▸ by simp [MultiVizingFan.vertices])
    · exact hcenter_not (heq ▸ by
        simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨l, hl, rfl⟩)
  have hmiss_center : G.miss κ χ₁ F_j.center = G.miss κ χ F_j.center := by
    apply hF_i.rotateMultiFan_miss_eq_of_not_mem_prefix hp
    · intro heq; exact hcenter_not (heq ▸ by simp [MultiVizingFan.vertices])
    · intro r hr heq
      by_cases hlt : r < p
      · exact hprev_not r hlt (heq ▸ by simp [MultiVizingFan.vertices])
      · have hreq : r = p := by omega
        subst hreq; exact hw_ne_center heq.symm
  have hmiss_leaf_sub : ∀ l ∈ F_j.leaves, G.miss κ χ l.vertex ⊆ G.miss κ χ₁ l.vertex := by
    intro l hl
    by_cases hlw : l.vertex = F_i.leaves[p].vertex
    · rw [hlw]; exact hF_i.rotateMultiFan_miss_subset_leaf_eq hp
    · have heq : G.miss κ χ₁ l.vertex = G.miss κ χ l.vertex := by
        apply hF_i.rotateMultiFan_miss_eq_of_not_mem_prefix hp
        · intro heq
          exact hcenter_not (heq ▸ by
            simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
            exact Or.inr ⟨l, hl, rfl⟩)
        · intro r hr heq
          by_cases hlt : r < p
          · exact hprev_not r hlt (heq ▸ by
              simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
              exact Or.inr ⟨l, hl, rfl⟩)
          · have hreq : r = p := by omega
            subst hreq; exact hlw heq
      rw [heq]
  refine ⟨⟨hF_j.1.nonempty, hF_j.1.center_not_mem, hF_j.1.leaves_nodup, ?_, ?_,
    hF_j.1.leaf_colors_card, hF_j.1.leaf_edges_mem, ?_, ?_, ?_, hF_j.1.init_pairwise_disjoint, ?_⟩, ?_⟩
  · rw [hmiss_center]; exact hF_j.1.prime_miss
  · intro l hl; exact Finset.Subset.trans (hF_j.1.leaf_colors_miss l hl) (hmiss_leaf_sub l hl)
  · rw [hleaf_eq _ (List.getElem_mem _)]; exact hF_j.1.first_uncolored
  · intro i hi hpos; rw [hleaf_eq _ (List.getElem_mem hi)]; exact hF_j.1.parent_spec i hi hpos
  · intro i hi; rw [hmiss_center]; exact hF_j.1.init_disjoint_miss i hi
  · rw [hmiss_center]; exact hF_j.1.term_cond
  · intro l hl c hc
    have hmem := Finset.mem_sdiff.mp (hF_j.2 l hl hc)
    rw [Finset.mem_sdiff]
    refine ⟨hmiss_leaf_sub l hl hmem.1, fun hcU => hmem.2 ?_⟩
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hcU
    exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩

/-- For a valid multigraph Vizing fan `F` of `e ∈ U` in a separable collection `U`, the `p`-th fan
edge `F.leaves[p].edge` does not belong to any u-component in `U.erase (.edge e)`. -/
theorem IsMultiVizingFan.leafEdge_not_mem_other_uComponent [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F) (hFe : IsMultiVizingFanOfUEdge F e)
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
    obtain ⟨_, c, _, hcol⟩ := hF.parent_spec (p' + 1) hp (by omega)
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

end EdgeGraph

end Vizing
