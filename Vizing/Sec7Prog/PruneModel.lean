module

public import Vizing.ConstructUFans.PruneHelpers
public import Vizing.DS9.UCompOps
public import Vizing.Sec7Prog.FanPoolDef

/-!
# Pure `V = ℕ` Model Lemmas for `Prune-Vizing-Fans` (`Vizing/Sec7Prog/PruneModel.lean`)

Provides the `[Fintype V]`-free, `V = ℕ`, `Finset (VizingFan ℕ ℕ)` inductive invariant
`PruneProgInv` and per-case transition lemmas (Disjoint, Case 1, Case 2, Case 3 rotation,
Case 3a u-fan insertion, Case 3b `β = α` edge coloring) for `pruneVizingFansProg`, built
directly on `Vizing/ConstructUFans/PruneHelpers.lean`.

Also proves:
* `PruneProgInv.to_isGoodFanSet`: at loop exit (`remaining = []`), `PruneProgInv` yields
  `EdgeGraph.IsGoodFanSet G κ χ U α ℱ` (Lemmas 7.1–7.3).
* `bucketSet_uEdgesOfColor_equiv`: bijects the `UCompDS` color-`α` bucket IDs returned by
  `uEdgesOfColorCopy` with `EdgeGraph.uEdgesOfColor U α`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open Vizing.EdgeGraph Vizing.DS9

/-! ### Canonical u-edge of a Vizing fan -/

/-- The u-edge `(F.center, firstV, firstE, F.prime)` associated to a Vizing fan `F`. -/
def fanUEdge (F : VizingFan ℕ ℕ) : UEdge ℕ ℕ :=
  ⟨F.center, (F.leaves.headD ⟨0, 0, 0⟩).vertex, (F.leaves.headD ⟨0, 0, 0⟩).edge, F.prime⟩

theorem fanUEdge_eq_of_isVizingFanOfUEdge {F : VizingFan ℕ ℕ} {e : UEdge ℕ ℕ}
    (h : IsVizingFanOfUEdge F e) : fanUEdge F = e := by
  obtain ⟨h1, h2, hne, h3, h4⟩ := h
  cases hl : F.leaves with
  | nil => exact absurd hl hne
  | cons a rest =>
    cases e with
    | mk ec el ee eco =>
      simp only [fanUEdge, hl, List.headD_cons, UEdge.mk.injEq]
      have hv : a.vertex = el := by simpa [VizingFan.firstVertex, hl] using h3
      have he : a.edge = ee := by simpa [VizingFan.firstEdge, hl] using h4
      exact ⟨h1, hv, he, h2⟩

theorem fanUEdge_inj_of_vertexDisjoint {ℱ : Finset (VizingFan ℕ ℕ)}
    (hdisj : FansVertexDisjoint ℱ) {F₁ F₂ : VizingFan ℕ ℕ}
    (h1 : F₁ ∈ ℱ) (h2 : F₂ ∈ ℱ) (heq : fanUEdge F₁ = fanUEdge F₂) : F₁ = F₂ := by
  by_contra hne
  have hc : F₁.center = F₂.center := congrArg UEdge.center heq
  exact hdisj F₁ h1 F₂ h2 hne F₁.center (by simp [VizingFan.vertices])
    (by rw [hc]; simp [VizingFan.vertices])

/-! ### `PruneProgInv`: loop invariant for `pruneVizingFansProg` -/

/-- Inductive invariant of `pruneVizingFansProg` on `G : EdgeGraph ℕ ℕ` after scanning
`processed` of the initial `α`-primed u-edges (with `remaining` left to scan). -/
structure PruneProgInv (G : EdgeGraph ℕ ℕ) (κ α : ℕ)
    (χ₀ : ℕ → Option ℕ) (U₀ : Finset (UComponent ℕ ℕ))
    (processed remaining : List (UEdge ℕ ℕ))
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (VizingFan ℕ ℕ)) : Prop where
  isPartial : G.IsPartialColoring κ χ
  sep : G.IsSeparable κ χ U
  rem_mem : ∀ e ∈ remaining, UComponent.edge e ∈ U
  uEdges_sub : uEdges U ⊆ uEdges U₀
  fans_valid : ∀ F ∈ ℱ,
    G.IsUAvoiding κ χ U F ∧ IsVizingFanOfUEdge F (fanUEdge F) ∧
    fanUEdge F ∈ uEdgesOfColor U α ∧ fanUEdge F ∈ processed
  fans_disj : FansVertexDisjoint ℱ
  fans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor U α → ∃ F ∈ ℱ, fanUEdge F = e
  uncol_le : (G.uncolored χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ).card)) +
      (uEdges U).card

theorem pruneProgInv_init {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    (hχ₀ : G.IsPartialColoring κ χ₀) (hU₀ : G.IsSeparable κ χ₀ U₀)
    (hes : ∀ e ∈ es, e ∈ uEdgesOfColor U₀ α) :
    PruneProgInv G κ α χ₀ U₀ [] es χ₀ U₀ ∅ :=
  { isPartial := hχ₀
    sep := hU₀
    rem_mem := fun e he => (mem_uEdgesOfColor.mp (hes e he)).1
    uEdges_sub := Finset.Subset.rfl
    fans_valid := fun _ h => absurd h (Finset.notMem_empty _)
    fans_disj := fun _ h => absurd h (Finset.notMem_empty _)
    fans_cover := fun _ h => by simp at h
    uncol_le := le_rfl
    colorCount_le := fun _ => by simp
    pot_le := by simp }

theorem PruneProgInv.to_isGoodFanSet {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    (hinv : PruneProgInv G κ α χ₀ U₀ es [] χ U ℱ)
    (hes_cover : ∀ e ∈ uEdgesOfColor U₀ α, e ∈ es) :
    G.IsGoodFanSet κ χ U α ℱ := by
  refine
    { uAvoiding := fun F hF => (hinv.fans_valid F hF).1
      vertexDisjoint := hinv.fans_disj
      matchesUEdges := ⟨?_, ?_⟩ }
  · intro F hF
    have hv := hinv.fans_valid F hF
    exact ⟨fanUEdge F, hv.2.2.1, hv.2.1⟩
  · intro e he
    have he0 : e ∈ uEdgesOfColor U₀ α := uEdgesOfColor_mono hinv.uEdges_sub he
    obtain ⟨F, hF, hFeq⟩ := hinv.fans_cover e (hes_cover e he0) he
    exact ⟨F, hF, hFeq ▸ (hinv.fans_valid F hF).2.1⟩

/-! ### Private local helpers (mirroring `PruneCases.lean`, `[Fintype V]`-free) -/

private theorem isSeparable_rotateFan_erase {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent ℕ ℕ)} (hU : G.IsSeparable κ χ U)
    {e : UEdge ℕ ℕ} (heU : UComponent.edge e ∈ U)
    {F : VizingFan ℕ ℕ} (hFA : G.IsUAvoiding κ χ U F) (hFe : IsVizingFanOfUEdge F e)
    {i : ℕ} (hi : i < F.leaves.length) :
    G.IsSeparable κ (rotateFan χ F i) (U.erase (.edge e)) := by
  have hdam := (G.lemma_5_9 hχ hU heU hFA hFe).1 i hi
  have hsep := (hU.subset (Finset.erase_subset (.edge e) U)).sdiff_damagedSet
    (χ' := rotateFan χ F i)
  rw [hdam, Finset.sdiff_empty] at hsep
  exact hsep

private theorem card_erase_two_uEdges {U : Finset (UComponent ℕ ℕ)} {e_i e_j : UEdge ℕ ℕ}
    (hi : UComponent.edge e_i ∈ U) (hj : UComponent.edge e_j ∈ U) (hne : e_i ≠ e_j) :
    (uEdges ((U.erase (.edge e_i)).erase (.edge e_j))).card + 2 = (uEdges U).card := by
  have hi1 : e_i ∈ uEdges U := mem_uEdges.mpr hi
  have hj1 : e_j ∈ (uEdges U).erase e_i := Finset.mem_erase.mpr ⟨hne.symm, mem_uEdges.mpr hj⟩
  rw [uEdges_erase_edge, uEdges_erase_edge, Finset.card_erase_of_mem hj1,
    Finset.card_erase_of_mem hi1]
  have hpos1 : 1 ≤ ((uEdges U).erase e_i).card := Finset.one_le_card.mpr ⟨_, hj1⟩
  have hpos2 : 1 ≤ (uEdges U).card := Finset.one_le_card.mpr ⟨_, hi1⟩
  have hcard : ((uEdges U).erase e_i).card = (uEdges U).card - 1 :=
    Finset.card_erase_of_mem hi1
  omega

private theorem pot_le_of_step {f₀ e₀ f₁ e₁ f₂ e₂ c₀ c₁ c₂ : ℕ}
    (hc1 : c₁ ≤ c₀)
    (hpot1 : 3 * f₀ + e₀ ≤ 3 * (f₁ + 2 * (c₀ - c₁)) + e₁)
    (hstep : e₂ + 2 = e₁ ∧
      ((c₂ + 1 = c₁ ∧ f₂ = f₁) ∨ (c₂ = c₁ ∧ f₂ = f₁ + 1))) :
    3 * f₀ + e₀ ≤ 3 * (f₂ + 2 * (c₀ - c₂)) + e₂ := by
  rcases hstep with ⟨he, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩ <;> omega

private theorem fans_erase_cover {ℱ : Finset (VizingFan ℕ ℕ)} {processed : List (UEdge ℕ ℕ)}
    {U U' : Finset (UComponent ℕ ℕ)} {α : ℕ} {e_i : UEdge ℕ ℕ} {F_j : VizingFan ℕ ℕ}
    (hfans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor U α → ∃ F ∈ ℱ, fanUEdge F = e)
    (hU'_edges : uEdges U' = ((uEdges U).erase e_i).erase (fanUEdge F_j)) :
    ∀ e ∈ processed ++ [e_i], e ∈ uEdgesOfColor U' α → ∃ F ∈ ℱ.erase F_j, fanUEdge F = e := by
  intro e he_proc he_U'
  have he_mem : e ∈ uEdges U' := (Finset.mem_filter.mp he_U').1
  rw [hU'_edges, Finset.mem_erase, Finset.mem_erase] at he_mem
  obtain ⟨hne_j, hne_i, he_U⟩ := he_mem
  rw [List.mem_append, List.mem_singleton] at he_proc
  have he_p : e ∈ processed := he_proc.resolve_right hne_i
  have he_U_α : e ∈ uEdgesOfColor U α :=
    mem_uEdgesOfColor.mpr ⟨mem_uEdges.mp he_U, (mem_uEdgesOfColor.mp he_U').2⟩
  obtain ⟨F, hF, hFeq⟩ := hfans_cover e he_p he_U_α
  refine ⟨F, Finset.mem_erase.mpr ⟨fun h => hne_j (hFeq ▸ congrArg fanUEdge h), hF⟩, hFeq⟩

private theorem rem_mem_erase_two {U : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)} {e_i e_j : UEdge ℕ ℕ}
    (hrem : ∀ e ∈ e_i :: rem, UComponent.edge e ∈ U)
    (hnodup : (processed ++ e_i :: rem).Nodup) (he_j_proc : e_j ∈ processed) :
    ∀ e ∈ rem, UComponent.edge e ∈ (U.erase (.edge e_i)).erase (.edge e_j) := by
  intro e he
  have hrem_nodup := (List.nodup_append.mp hnodup).2.1
  have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
  have hne_j : e ≠ e_j := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
  exact Finset.mem_erase.mpr ⟨by simp [hne_j],
    Finset.mem_erase.mpr ⟨by simp [hne_i], hrem e (List.mem_cons_of_mem _ he)⟩⟩

private theorem fan_edges_disj_of_vertexDisjoint {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {F₁ F₂ : VizingFan ℕ ℕ}
    (hF₂ : G.IsVizingFan κ χ F₂) (hdisj : F₁.VertexDisjoint F₂)
    {e x : ℕ} (hx : x ∈ F₁.vertices) (hxe : x ∈ G.ends e) :
    e ∉ F₂.leafEdges := by
  intro hfe
  rw [VizingFan.leafEdges, List.mem_map] at hfe
  obtain ⟨l, hl, rfl⟩ := hfe
  have hml := (hF₂.leaf_edges_mem l hl).2
  rw [hml, Sym2.mem_iff] at hxe
  rcases hxe with rfl | rfl
  · exact hdisj _ hx (by simp [VizingFan.vertices])
  · exact hdisj _ hx (by
      simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
      exact Or.inr ⟨l, hl, rfl⟩)

/-! ### Transition 0: Disjoint fan insertion -/

theorem pruneProgInv_step_disjoint {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_i : VizingFan ℕ ℕ}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hcol_i : e_i.color = α)
    (hF_i_avoid : G.IsUAvoiding κ χ U F_i) (hF_i_edge : IsVizingFanOfUEdge F_i e_i)
    (hdisj : ∀ F ∈ ℱ, F_i.VertexDisjoint F) :
    PruneProgInv G κ α χ₀ U₀ (processed ++ [e_i]) rem χ U (insert F_i ℱ) := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have hFeq : fanUEdge F_i = e_i := fanUEdge_eq_of_isVizingFanOfUEdge hF_i_edge
  refine
    { isPartial := hinv.isPartial
      sep := hinv.sep
      rem_mem := fun e he => hinv.rem_mem e (List.mem_cons_of_mem _ he)
      uEdges_sub := hinv.uEdges_sub
      fans_valid := fun F hF => by
        rcases Finset.mem_insert.mp hF with rfl | hF'
        · refine ⟨hF_i_avoid, hFeq.symm ▸ hF_i_edge, ?_, by simp [hFeq]⟩
          rw [hFeq]; exact mem_uEdgesOfColor.mpr ⟨he_i_U, hcol_i⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hinv.fans_valid F hF'
          exact ⟨h1, h2, h3, List.mem_append_left _ h4⟩
      fans_disj := fun F₁ h1 F₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · exact hdisj F₂ h2'
        · exact (hdisj F₁ h1').symm
        · exact hinv.fans_disj F₁ h1' F₂ h2' hne
      fans_cover := fun e he heU => by
        rw [List.mem_append, List.mem_singleton] at he
        rcases he with hp | rfl
        · obtain ⟨F, hF, hFe⟩ := hinv.fans_cover e hp heU
          exact ⟨F, Finset.mem_insert_of_mem hF, hFe⟩
        · exact ⟨F_i, Finset.mem_insert_self _ _, hFeq⟩
      uncol_le := hinv.uncol_le
      colorCount_le := hinv.colorCount_le
      pot_le := hinv.pot_le }

/-! ### Transition 1: Case 1 (`u_i` is a leaf of `F_j ∈ ℱ`) -/

/-- Precondition and invariant preservation for Case 1: `e_i.center` belongs to `F_j ∈ ℱ` (so it
cannot be `F_j.center` and must be `F_j.leaves[q].vertex`). -/
theorem pruneProgInv_step_case1 {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_j : VizingFan ℕ ℕ} {q : ℕ}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFj_mem : F_j ∈ ℱ) (hq : q < F_j.leaves.length) (hleaf_v : F_j.leaves[q].vertex = e_i.center) :
    let e_j := fanUEdge F_j
    let e_jq := F_j.leaves[q].edge
    let χ₁ := rotateFan χ F_j q
    let χ₂ := Function.update χ₁ e_jq (some α)
    let U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
    e_jq ∈ G.edges ∧
    (∀ y ∈ G.ends e_jq, α ∈ G.miss κ χ₁ y) ∧
    UComponent.edge e_i ∈ U ∧
    UComponent.edge e_j ∈ U.erase (.edge e_i) ∧
    PruneProgInv G κ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ U₂ (ℱ.erase F_j) := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  obtain ⟨hFj_avoid, hFj_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  set e_j := fanUEdge F_j
  have he_j_U : UComponent.edge e_j ∈ U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have he_j_U1 : UComponent.edge e_j ∈ U.erase (.edge e_i) :=
    Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  set e_jq := F_j.leaves[q].edge
  set χ₁ := rotateFan χ F_j q
  set χ₂ := Function.update χ₁ e_jq (some α)
  set U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
  have hχ₁ : G.IsPartialColoring κ χ₁ := hFj_avoid.1.rotateFan_isPartialColoring hinv.isPartial hq
  have hm_jq := hFj_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have hends_jq : G.ends e_jq = s(F_j.center, e_i.center) := by rw [hm_jq.2, hleaf_v]
  have hnone_jq : χ₁ e_jq = none := rotateFan_leafEdge_eq hFj_avoid.1 hq
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [hFj_avoid.1.miss_rotateFan_center hq, ← hcol_j, ← hFj_edge.2.1]
    exact hFj_avoid.1.prime_miss
  have hα_ui : α ∈ G.miss κ χ₁ e_i.center := by
    rw [← hleaf_v]
    apply hFj_avoid.1.rotateFan_miss_subset_leaf_eq hq
    rw [hleaf_v, ← hcol_i]; exact he_i_valid.2.2.2
  have hmiss_all : ∀ y ∈ G.ends e_jq, α ∈ G.miss κ χ₁ y := by
    intro y hy; rw [hends_jq, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl; exact hα_uj; exact hα_ui
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_jq.1 hends_jq hα_uj hα_ui
  have hU₁_sep : G.IsSeparable κ χ₁ (U.erase (.edge e_j)) :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_j_U hFj_avoid hFj_edge hq
  have hU₂_sub_ej : U₂ ⊆ U.erase (.edge e_j) := fun g hg => by
    rw [Finset.mem_erase, Finset.mem_erase] at hg; exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some (hU₁_sep.subset hU₂_sub_ej) hends_jq
    · intro g hg
      exact hFj_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_j_U hFj_edge hq (hU₂_sub_ej hg)
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hcol_j, ← hFj_edge.1] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_ej hg, hgc⟩)
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_i] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
  have hcard_edges := card_erase_two_uEdges he_i_U he_j_U he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored χ).card := by
    rw [update_some_card_uncolored hm_jq.1 hnone_jq α, hFj_avoid.1.rotateFan_card_uncolored hq]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount χ γ + if γ = α then 1 else 0 := fun γ => by
    rw [update_some_colorCount hm_jq.1 hnone_jq α γ, hFj_avoid.1.rotateFan_colorCount hq γ]
  refine ⟨hm_jq.1, hmiss_all, he_i_U, he_j_U1, ?_⟩
  refine
    { isPartial := hχ₂
      sep := hU₂_sep
      rem_mem := rem_mem_erase_two hinv.rem_mem hnodup he_j_proc
      uEdges_sub := Finset.Subset.trans (by
        simp only [uEdges_erase_edge]
        exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hinv.uEdges_sub
      fans_valid := fun F hF => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        obtain ⟨hp_avoid, hp_edge, hp_col, hp_proc⟩ := hinv.fans_valid F hFm
        have hdisj := hinv.fans_disj F hFm F_j hFj_mem hneF
        have hne_ej : fanUEdge F ≠ e_j := fun h => hneF (fanUEdge_inj_of_vertexDisjoint hinv.fans_disj hFm hFj_mem h)
        have hne_ei : fanUEdge F ≠ e_i := fun h => he_i_not_proc (h ▸ hp_proc)
        have hagree : ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₂ e = χ e := by
          intro e _ ⟨x, hxF, hxe⟩
          have hnot_Fj := fan_edges_disj_of_vertexDisjoint hFj_avoid.1 hdisj hxF hxe
          have hne_jq : e ≠ e_jq := fun h => hnot_Fj (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
          rw [show χ₂ e = χ₁ e from Function.update_of_ne hne_jq _ _]
          exact rotateFan_of_not_mem χ F_j q hnot_Fj
        refine ⟨isUAvoiding_of_agree hp_avoid hagree (fun l _ c hc => by
            obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
            exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
          hp_edge, ?_, List.mem_append_left _ hp_proc⟩
        rw [mem_uEdgesOfColor] at hp_col ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩, hp_col.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover (by simp [e_j])
      uncol_le := by change (G.uncolored χ₂).card ≤ _; have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        change G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
        have := hinv.colorCount_le γ; have := hinv.uncol_le; have := hcc_χ₂ γ
        split_ifs at this <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_edges, Or.inl ⟨huncol_χ₂, by simp⟩⟩ }

/-- In Case 1, `e_i.center` cannot equal `F_j.center` (so `vFanPos[e_i.center]` is strictly positive). -/
theorem case1_center_ne {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_j : VizingFan ℕ ℕ}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hFj_mem : F_j ∈ ℱ) :
    e_i.center ≠ F_j.center := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨_, hFj_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ fanUEdge F_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  rw [hFj_edge.1]
  exact hinv.sep.uEdge_centers_ne he_i_U (mem_uEdgesOfColor.mp he_j_col).1
    (hcol_i.trans (mem_uEdgesOfColor.mp he_j_col).2.symm) he_ne

/-! ### Transition 2: Case 2 (`F_i.leaves[p].vertex = F_j.center`) -/

theorem pruneProgInv_step_case2 {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_i F_j : VizingFan ℕ ℕ} {p : ℕ}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFi_avoid : G.IsUAvoiding κ χ U F_i) (hFi_edge : IsVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ F ∈ ℱ, e_i.center ∉ F.vertices)
    (hFj_mem : F_j ∈ ℱ) (hp : p < F_i.leaves.length)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ ℱ, (F_i.leaves[r]'(by omega)).vertex ∉ F.vertices)
    (hw_eq : F_i.leaves[p].vertex = F_j.center) :
    let e_j := fanUEdge F_j
    let e_iw := F_i.leaves[p].edge
    let χ₁ := rotateFan χ F_i p
    let χ₂ := Function.update χ₁ e_iw (some α)
    let U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
    e_iw ∈ G.edges ∧
    (∀ y ∈ G.ends e_iw, α ∈ G.miss κ χ₁ y) ∧
    UComponent.edge e_i ∈ U ∧
    UComponent.edge e_j ∈ U.erase (.edge e_i) ∧
    PruneProgInv G κ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ U₂ (ℱ.erase F_j) := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hFj_avoid, hFj_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  set e_j := fanUEdge F_j
  have he_j_U : UComponent.edge e_j ∈ U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have he_j_U1 : UComponent.edge e_j ∈ U.erase (.edge e_i) :=
    Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  set e_iw := F_i.leaves[p].edge
  set χ₁ := rotateFan χ F_i p
  set χ₂ := Function.update χ₁ e_iw (some α)
  set U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
  have hχ₁ : G.IsPartialColoring κ χ₁ := hFi_avoid.1.rotateFan_isPartialColoring hinv.isPartial hp
  have hm_iw := hFi_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hends_iw : G.ends e_iw = s(F_i.center, F_j.center) := by rw [hm_iw.2, hw_eq]
  have hnone_iw : χ₁ e_iw = none := rotateFan_leafEdge_eq hFi_avoid.1 hp
  have hα_ui : α ∈ G.miss κ χ₁ F_i.center := by
    rw [hFi_avoid.1.miss_rotateFan_center hp, ← hcol_i, ← hFi_edge.2.1]
    exact hFi_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [← hw_eq]
    apply hFi_avoid.1.rotateFan_miss_subset_leaf_eq hp
    rw [hw_eq, ← hcol_j, ← hFj_edge.2.1]; exact hFj_avoid.1.prime_miss
  have hmiss_all : ∀ y ∈ G.ends e_iw, α ∈ G.miss κ χ₁ y := by
    intro y hy; rw [hends_iw, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl; exact hα_ui; exact hα_uj
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_iw.1 hends_iw hα_ui hα_uj
  have hU₁_sep : G.IsSeparable κ χ₁ (U.erase (.edge e_i)) :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_i_U hFi_avoid hFi_edge hp
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some (hU₁_sep.subset (Finset.erase_subset _ _)) hends_iw
    · intro g hg
      exact hFi_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hFi_edge hp
        (Finset.mem_of_mem_erase hg)
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_i, ← hFi_edge.1] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
    · intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hcol_j, ← hFj_edge.1] at hnot
      have hg' : g ∈ U.erase (.edge e_j) := by
        rw [Finset.mem_erase, Finset.mem_erase] at hg; exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
      exact hnot (mem_assignedColors.mpr ⟨g, hg', hgc⟩)
  have hcard_edges := card_erase_two_uEdges he_i_U he_j_U he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored χ).card := by
    rw [update_some_card_uncolored hm_iw.1 hnone_iw α, hFi_avoid.1.rotateFan_card_uncolored hp]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount χ γ + if γ = α then 1 else 0 := fun γ => by
    rw [update_some_colorCount hm_iw.1 hnone_iw α γ, hFi_avoid.1.rotateFan_colorCount hp γ]
  refine ⟨hm_iw.1, hmiss_all, he_i_U, he_j_U1, ?_⟩
  refine
    { isPartial := hχ₂
      sep := hU₂_sep
      rem_mem := rem_mem_erase_two hinv.rem_mem hnodup he_j_proc
      uEdges_sub := Finset.Subset.trans (by
        simp only [uEdges_erase_edge]
        exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hinv.uEdges_sub
      fans_valid := fun F hF => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        obtain ⟨hp_avoid, hp_edge, hp_col, hp_proc⟩ := hinv.fans_valid F hFm
        have hdisj := hinv.fans_disj F hFm F_j hFj_mem hneF
        have hne_ej : fanUEdge F ≠ e_j := fun h => hneF (fanUEdge_inj_of_vertexDisjoint hinv.fans_disj hFm hFj_mem h)
        have hne_ei : fanUEdge F ≠ e_i := fun h => he_i_not_proc (h ▸ hp_proc)
        have hagree : ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₂ e = χ e := by
          intro e _ ⟨x, hxF, hxe⟩
          have hxc : x ≠ F_i.center := fun h => hu_not F hFm (by rw [← hFi_edge.1, ← h]; exact hxF)
          have hxl : ∀ (r : ℕ) (hr : r ≤ p), x ≠ (F_i.leaves[r]'(by omega)).vertex := by
            intro r hr hrx
            by_cases hlt : r < p
            · exact hprev r hlt F hFm (hrx ▸ hxF)
            · have hreq : r = p := by omega
              subst hreq
              exact hdisj x hxF (by rw [hrx, hw_eq]; simp [VizingFan.vertices])
          have hne_iw : e ≠ e_iw := fun h => by
            rw [h, hends_iw, Sym2.mem_iff] at hxe
            rcases hxe with rfl | rfl
            · exact hxc rfl
            · exact hdisj F_j.center hxF (by simp [VizingFan.vertices])
          rw [show χ₂ e = χ₁ e from Function.update_of_ne hne_iw _ _]
          exact hFi_avoid.1.rotateFan_eq_of_endpoint_not_in_prefix hp hxe hxc hxl
        refine ⟨isUAvoiding_of_agree hp_avoid hagree (fun l _ c hc => by
            obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
            exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
          hp_edge, ?_, List.mem_append_left _ hp_proc⟩
        rw [mem_uEdgesOfColor] at hp_col ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩, hp_col.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover (by simp [e_j])
      uncol_le := by change (G.uncolored χ₂).card ≤ _; have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        change G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
        have := hinv.colorCount_le γ; have := hinv.uncol_le; have := hcc_χ₂ γ
        split_ifs at this <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_edges, Or.inl ⟨huncol_χ₂, by simp⟩⟩ }

/-! ### Transition 3: Case 3 (`F_i.leaves[p].vertex = F_j.leaves[q].vertex = w`) -/

/-- Bundle of Case 3 post-double-rotation facts used by both Subcase 3a (`β ≠ α`) and Subcase 3b
(`β = α`). -/
structure Case3PostRot (G : EdgeGraph ℕ ℕ) (κ α : ℕ)
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ)) (ℱ : Finset (VizingFan ℕ ℕ))
    (e_i : UEdge ℕ ℕ) (F_i F_j : VizingFan ℕ ℕ) (p q : ℕ)
    (hp : p < F_i.leaves.length) (hq : q < F_j.leaves.length) : Prop where
  Fj_avoid1 : G.IsUAvoiding κ (rotateFan χ F_i p) (U.erase (.edge e_i)) F_j
  isPartial2 : G.IsPartialColoring κ (rotateFan (rotateFan χ F_i p) F_j q)
  sep2 : G.IsSeparable κ (rotateFan (rotateFan χ F_i p) F_j q)
    ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j)))
  ei_mem : UComponent.edge e_i ∈ U
  ej_mem1 : UComponent.edge (fanUEdge F_j) ∈ U.erase (.edge e_i)
  w_deg_pos : 0 < G.deg F_i.leaves[p].vertex
  hm_iw : F_i.leaves[p].edge ∈ G.edges ∧ G.ends F_i.leaves[p].edge = s(F_i.center, F_i.leaves[p].vertex)
  hm_jw : F_j.leaves[q].edge ∈ G.edges ∧ G.ends F_j.leaves[q].edge = s(F_j.center, F_i.leaves[p].vertex)
  hnone_iw : rotateFan (rotateFan χ F_i p) F_j q F_i.leaves[p].edge = none
  hnone_jw : rotateFan (rotateFan χ F_i p) F_j q F_j.leaves[q].edge = none
  hα_ui : α ∈ G.miss κ (rotateFan (rotateFan χ F_i p) F_j q) F_i.center
  hα_uj : α ∈ G.miss κ (rotateFan (rotateFan χ F_i p) F_j q) F_j.center
  he_iw_not : ∀ g ∈ (U.erase (.edge e_i)).erase (.edge (fanUEdge F_j)), F_i.leaves[p].edge ∉ g.edges
  he_jw_not : ∀ g ∈ (U.erase (.edge e_i)).erase (.edge (fanUEdge F_j)), F_j.leaves[q].edge ∉ g.edges
  hα_not_ui : α ∉ assignedColors ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))) F_i.center
  hα_not_uj : α ∉ assignedColors ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))) F_j.center
  hu_ne : F_i.center ≠ F_j.center
  hw_ne_ui : F_i.leaves[p].vertex ≠ F_i.center
  hw_ne_uj : F_i.leaves[p].vertex ≠ F_j.center
  huncol2 : (G.uncolored (rotateFan (rotateFan χ F_i p) F_j q)).card = (G.uncolored χ).card
  hcc2 : ∀ γ, G.colorCount (rotateFan (rotateFan χ F_i p) F_j q) γ = G.colorCount χ γ
  hcard_edges : (uEdges ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j)))).card + 2 = (uEdges U).card
  hagree : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) →
    rotateFan (rotateFan χ F_i p) F_j q e = χ e
  hf_disj : ∀ F ∈ ℱ.erase F_j, F_i.center ∉ F.vertices ∧ F_i.leaves[p].vertex ∉ F.vertices

theorem pruneProgInv_step_case3_rot {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_i F_j : VizingFan ℕ ℕ} {p q : ℕ}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFi_avoid : G.IsUAvoiding κ χ U F_i) (hFi_edge : IsVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ F ∈ ℱ, e_i.center ∉ F.vertices)
    (hFj_mem : F_j ∈ ℱ) (hp : p < F_i.leaves.length) (hq : q < F_j.leaves.length)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ ℱ, (F_i.leaves[r]'(by omega)).vertex ∉ F.vertices)
    (hw_eq : F_j.leaves[q].vertex = F_i.leaves[p].vertex) :
    Case3PostRot G κ α χ U ℱ e_i F_i F_j p q hp hq := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hFj_avoid, hFj_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  set e_j := fanUEdge F_j
  have he_j_U : UComponent.edge e_j ∈ U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have hu_ne : F_i.center ≠ F_j.center := by
    rw [hFi_edge.1, hFj_edge.1]
    exact hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_i.trans hcol_j.symm) he_ne
  set w := F_i.leaves[p].vertex
  have hw_ne_ui : w ≠ F_i.center := fun h =>
    hFi_avoid.1.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hp, rfl⟩)
  have hw_ne_uj : w ≠ F_j.center := fun h =>
    hFj_avoid.1.center_not_mem (by rw [← h, ← hw_eq, VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
  have hw_in_Fj : w ∈ F_j.vertices := by
    rw [← hw_eq, VizingFan.vertices]; exact List.mem_cons_of_mem _
      (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
  set χ₁ := rotateFan χ F_i p
  set χ₂ := rotateFan χ₁ F_j q
  set U₁ := U.erase (.edge e_i)
  set U₂ := U₁.erase (.edge e_j)
  have hχ₁ : G.IsPartialColoring κ χ₁ := hFi_avoid.1.rotateFan_isPartialColoring hinv.isPartial hp
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_i_U hFi_avoid hFi_edge hp
  have hcenter_i_not_j : F_i.center ∉ F_j.vertices := by rw [hFi_edge.1]; exact hu_not F_j hFj_mem
  have hFj_avoid1 : G.IsUAvoiding κ χ₁ U₁ F_j :=
    isUAvoiding_after_prefix_rotate hFi_avoid.1 hFj_avoid hp hcenter_i_not_j
      (fun r hr => hprev r hr F_j hFj_mem) hw_ne_uj e_i
  have he_j_U1 : UComponent.edge e_j ∈ U₁ := Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  have hχ₂ : G.IsPartialColoring κ χ₂ := hFj_avoid1.1.rotateFan_isPartialColoring hχ₁ hq
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ :=
    isSeparable_rotateFan_erase hχ₁ hU₁_sep he_j_U1 hFj_avoid1 hFj_edge hq
  have hm_iw := hFi_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hm_jw := hFj_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have he_iw_not_Fj : F_j.center ∉ G.ends F_i.leaves[p].edge := by
    rw [hm_iw.2, Sym2.mem_iff]; rintro (h | h); exact hu_ne h.symm; exact hw_ne_uj h.symm
  have hnone_iw : χ₂ F_i.leaves[p].edge = none := by
    rw [show χ₂ F_i.leaves[p].edge = χ₁ F_i.leaves[p].edge from
      hFj_avoid1.1.rotateFan_eq_of_center_not_mem q he_iw_not_Fj]
    exact rotateFan_leafEdge_eq hFi_avoid.1 hp
  have hnone_jw : χ₂ F_j.leaves[q].edge = none := rotateFan_leafEdge_eq hFj_avoid1.1 hq
  have hα_ui : α ∈ G.miss κ χ₂ F_i.center := by
    have hmiss_eq : G.miss κ χ₂ F_i.center = G.miss κ χ₁ F_i.center := by
      apply hFj_avoid1.1.rotateFan_miss_eq_of_not_mem_prefix hq hu_ne
      intro r hr heq
      exact hcenter_i_not_j (heq ▸ by
        simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩)
    rw [hmiss_eq, hFi_avoid.1.miss_rotateFan_center hp, ← hcol_i, ← hFi_edge.2.1]
    exact hFi_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₂ F_j.center := by
    rw [hFj_avoid1.1.miss_rotateFan_center hq, ← hcol_j, ← hFj_edge.2.1]
    exact hFj_avoid1.1.prime_miss
  refine
    { Fj_avoid1 := hFj_avoid1
      isPartial2 := hχ₂
      sep2 := hU₂_sep
      ei_mem := he_i_U
      ej_mem1 := he_j_U1
      w_deg_pos := Finset.card_pos.mpr ⟨F_i.leaves[p].edge, Finset.mem_filter.mpr
        ⟨hm_iw.1, by rw [hm_iw.2]; exact Sym2.mem_mk_right _ _⟩⟩
      hm_iw := hm_iw
      hm_jw := ⟨hm_jw.1, by rw [hm_jw.2, hw_eq]⟩
      hnone_iw := hnone_iw
      hnone_jw := hnone_jw
      hα_ui := hα_ui
      hα_uj := hα_uj
      he_iw_not := fun g hg =>
        hFi_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hFi_edge hp (Finset.mem_of_mem_erase hg)
      he_jw_not := fun g hg =>
        hFj_avoid1.1.leafEdge_not_mem_other_uComponent hU₁_sep he_j_U1 hFj_edge hq hg
      hα_not_ui := fun hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
        rw [hcol_i, ← hFi_edge.1] at hnot
        exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
      hα_not_uj := fun hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
        rw [hcol_j, ← hFj_edge.1] at hnot
        have hg' : g ∈ U.erase (.edge e_j) := by
          rw [Finset.mem_erase, Finset.mem_erase] at hg; exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
        exact hnot (mem_assignedColors.mpr ⟨g, hg', hgc⟩)
      hu_ne := hu_ne
      hw_ne_ui := hw_ne_ui
      hw_ne_uj := hw_ne_uj
      huncol2 := by rw [hFj_avoid1.1.rotateFan_card_uncolored hq, hFi_avoid.1.rotateFan_card_uncolored hp]
      hcc2 := fun γ => by rw [hFj_avoid1.1.rotateFan_colorCount hq γ, hFi_avoid.1.rotateFan_colorCount hp γ]
      hcard_edges := card_erase_two_uEdges he_i_U he_j_U he_ne
      hagree := fun F hF e _ ⟨x, hxF, hxe⟩ => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        have hdisj := hinv.fans_disj F hFm F_j hFj_mem hneF
        have hnot_Fj := fan_edges_disj_of_vertexDisjoint hFj_avoid.1 hdisj hxF hxe
        rw [rotateFan_of_not_mem (rotateFan χ F_i p) F_j q hnot_Fj]
        have hxc : x ≠ F_i.center := fun h => hu_not F hFm (by rw [← hFi_edge.1, ← h]; exact hxF)
        have hxl : ∀ (r : ℕ) (hr : r ≤ p), x ≠ (F_i.leaves[r]'(by omega)).vertex := by
          intro r hr hrx
          by_cases hlt : r < p
          · exact hprev r hlt F hFm (hrx ▸ hxF)
          · have hreq : r = p := by omega
            subst hreq
            exact hdisj x hxF (hrx ▸ hw_in_Fj)
        exact hFi_avoid.1.rotateFan_eq_of_endpoint_not_in_prefix hp hxe hxc hxl
      hf_disj := fun F hF => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        exact ⟨by rw [hFi_edge.1]; exact hu_not F hFm,
          fun hwF => hinv.fans_disj F hFm F_j hFj_mem hneF w hwF hw_in_Fj⟩ }

/-- Subcase 3a (`β ≠ α`): inserting u-fan `f = ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩`
keeps `U` separable (so `uInsertFan` succeeds) and preserves `PruneProgInv`. -/
theorem pruneProgInv_step_case3a {G : EdgeGraph ℕ ℕ} {κ α β : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_i F_j : VizingFan ℕ ℕ} {p q : ℕ}
    {hp : p < F_i.leaves.length} {hq : q < F_j.leaves.length}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hFj_mem : F_j ∈ ℱ)
    (hrot : Case3PostRot G κ α χ U ℱ e_i F_i F_j p q hp hq)
    (hβ : G.IsMissingColorResult κ (rotateFan (rotateFan χ F_i p) F_j q)
      ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))) F_i.leaves[p].vertex β)
    (hβα : β ≠ α) :
    let χ₂ := rotateFan (rotateFan χ F_i p) F_j q
    let U₂ := (U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))
    let f : UFan ℕ ℕ := ⟨F_i.leaves[p].vertex, F_i.center, F_j.center,
      F_i.leaves[p].edge, F_j.leaves[q].edge, β, α⟩
    G.IsUFan κ χ₂ f ∧
    G.IsSeparable κ χ₂ (insert (.fan f) U₂) ∧
    PruneProgInv G κ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ (insert (.fan f) U₂) (ℱ.erase F_j) := by
  set χ₂ := rotateFan (rotateFan χ F_i p) F_j q
  set e_j := fanUEdge F_j
  set U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
  set f : UFan ℕ ℕ := ⟨F_i.leaves[p].vertex, F_i.center, F_j.center,
    F_i.leaves[p].edge, F_j.leaves[q].edge, β, α⟩
  have hβ_spec := Finset.mem_sdiff.mp hβ
  have hf_valid : G.IsUFan κ χ₂ f :=
    ⟨hrot.hw_ne_ui, hrot.hw_ne_uj, hrot.hu_ne, hβα, hrot.hm_iw.1, by rw [hrot.hm_iw.2, Sym2.eq_swap],
     hrot.hnone_iw, hrot.hm_jw.1, by rw [hrot.hm_jw.2, Sym2.eq_swap], hrot.hnone_jw,
     hβ_spec.1, hrot.hα_ui, hrot.hα_uj⟩
  have hU₃_sep : G.IsSeparable κ χ₂ (insert (.fan f) U₂) :=
    isSeparable_insert_fan hrot.sep2 hf_valid hrot.he_iw_not hrot.he_jw_not
      hβ_spec.2 hrot.hα_not_ui hrot.hα_not_uj
  have hf_not_U₂ : UComponent.fan f ∉ U₂ := fun hmem =>
    hrot.he_iw_not (.fan f) hmem (by simp [UComponent.edges, UFan.edges, f])
  have hcard_uFans : (uFans (insert (.fan f) U₂)).card = (uFans U).card + 1 := by
    have hnot_f : f ∉ uFans U₂ := fun hf => hf_not_U₂ (mem_uFans.mp hf)
    rw [uFans_insert_fan, Finset.card_insert_of_notMem hnot_f]; simp [U₂]
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  obtain ⟨_, _, _, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  refine ⟨hf_valid, hU₃_sep, ?_⟩
  refine
    { isPartial := hrot.isPartial2
      sep := hU₃_sep
      rem_mem := fun e he => Finset.mem_insert_of_mem (rem_mem_erase_two hinv.rem_mem hnodup he_j_proc e he)
      uEdges_sub := Finset.Subset.trans (by
        simp only [U₂, uEdges_insert_fan, uEdges_erase_edge]
        exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hinv.uEdges_sub
      fans_valid := fun F hF => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        obtain ⟨hp_avoid, hp_edge, hp_col, hp_proc⟩ := hinv.fans_valid F hFm
        have hdisj := hinv.fans_disj F hFm F_j hFj_mem hneF
        have hne_ej : fanUEdge F ≠ e_j := fun h => hneF (fanUEdge_inj_of_vertexDisjoint hinv.fans_disj hFm hFj_mem h)
        have hne_ei : fanUEdge F ≠ e_i := fun h => he_i_not_proc (h ▸ hp_proc)
        have hcol_sub : ∀ l ∈ F.leaves, ∀ c ∈ assignedColors (insert (.fan f) U₂) l.vertex,
            c ∈ assignedColors U l.vertex := by
          intro l hl c hc
          obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
          rw [Finset.mem_insert] at hg
          rcases hg with rfl | hg₂
          · -- `l.vertex` cannot be any vertex of `f` (`w`, `F_i.center`, `F_j.center`)!
            have hl_mem : l.vertex ∈ F.vertices := by
              rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
                (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨l, hl, rfl⟩)
            simp only [UComponent.colorAt, UFan.colorAt, f] at hgc
            split_ifs at hgc with h1 h2
            · exact absurd (h1 ▸ hl_mem) (hrot.hf_disj F hF).2
            · rcases h2 with h2a | h2b
              · exact absurd (h2a ▸ hl_mem) (hrot.hf_disj F hF).1
              · exact absurd (h2b ▸ hl_mem) (fun h => hdisj _ h (by simp [VizingFan.vertices]))
          · exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg₂), hgc⟩
        refine ⟨isUAvoiding_of_agree hp_avoid (hrot.hagree F hF) hcol_sub, hp_edge, ?_,
          List.mem_append_left _ hp_proc⟩
        rw [mem_uEdgesOfColor] at hp_col ⊢
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩), hp_col.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover (by simp [U₂, e_j])
      uncol_le := by rw [hrot.huncol2]; exact hinv.uncol_le
      colorCount_le := fun γ => by rw [hrot.hcc2, hrot.huncol2]; exact hinv.colorCount_le γ
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨by simpa [U₂] using hrot.hcard_edges, Or.inr ⟨hrot.huncol2, hcard_uFans⟩⟩ }

/-- Subcase 3b (`β = α`): coloring `e_iw = (u_i, w)` with `α` preserves `PruneProgInv`. -/
theorem pruneProgInv_step_case3b {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (VizingFan ℕ ℕ)}
    {e_i : UEdge ℕ ℕ} {F_i F_j : VizingFan ℕ ℕ} {p q : ℕ}
    {hp : p < F_i.leaves.length} {hq : q < F_j.leaves.length}
    (hinv : PruneProgInv G κ α χ₀ U₀ processed (e_i :: rem) χ U ℱ)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hFj_mem : F_j ∈ ℱ)
    (hrot : Case3PostRot G κ α χ U ℱ e_i F_i F_j p q hp hq)
    (hα_w : G.IsMissingColorResult κ (rotateFan (rotateFan χ F_i p) F_j q)
      ((U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))) F_i.leaves[p].vertex α) :
    let χ₂ := rotateFan (rotateFan χ F_i p) F_j q
    let U₂ := (U.erase (.edge e_i)).erase (.edge (fanUEdge F_j))
    let χ₃ := Function.update χ₂ F_i.leaves[p].edge (some α)
    F_i.leaves[p].edge ∈ G.edges ∧
    (∀ y ∈ G.ends F_i.leaves[p].edge, α ∈ G.miss κ χ₂ y) ∧
    PruneProgInv G κ α χ₀ U₀ (processed ++ [e_i]) rem χ₃ U₂ (ℱ.erase F_j) := by
  set χ₂ := rotateFan (rotateFan χ F_i p) F_j q
  set e_j := fanUEdge F_j
  set U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
  set e_iw := F_i.leaves[p].edge
  set χ₃ := Function.update χ₂ e_iw (some α)
  have hα_w_spec := Finset.mem_sdiff.mp hα_w
  have hmiss_all : ∀ y ∈ G.ends e_iw, α ∈ G.miss κ χ₂ y := by
    intro y hy; rw [hrot.hm_iw.2, Sym2.mem_iff] at hy
    rcases hy with rfl | rfl; exact hrot.hα_ui; exact hα_w_spec.1
  have hχ₃ : G.IsPartialColoring κ χ₃ :=
    hrot.isPartial2.update_some hrot.hm_iw.1 hrot.hm_iw.2 hrot.hα_ui hα_w_spec.1
  have hU₂_sep3 : G.IsSeparable κ χ₃ U₂ :=
    isSeparable_update_some hrot.sep2 hrot.hm_iw.2 hrot.he_iw_not hrot.hα_not_ui hα_w_spec.2
  have huncol_χ₃ : (G.uncolored χ₃).card + 1 = (G.uncolored χ).card := by
    rw [update_some_card_uncolored hrot.hm_iw.1 hrot.hnone_iw α, hrot.huncol2]
  have hcc_χ₃ : ∀ γ, G.colorCount χ₃ γ = G.colorCount χ γ + if γ = α then 1 else 0 := fun γ => by
    rw [update_some_colorCount hrot.hm_iw.1 hrot.hnone_iw α γ, hrot.hcc2]
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  obtain ⟨_, _, _, he_j_proc⟩ := hinv.fans_valid F_j hFj_mem
  refine ⟨hrot.hm_iw.1, hmiss_all, ?_⟩
  refine
    { isPartial := hχ₃
      sep := hU₂_sep3
      rem_mem := rem_mem_erase_two hinv.rem_mem hnodup he_j_proc
      uEdges_sub := Finset.Subset.trans (by
        simp only [U₂, uEdges_erase_edge]
        exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)) hinv.uEdges_sub
      fans_valid := fun F hF => by
        obtain ⟨hneF, hFm⟩ := Finset.mem_erase.mp hF
        obtain ⟨hp_avoid, hp_edge, hp_col, hp_proc⟩ := hinv.fans_valid F hFm
        have hne_ej : fanUEdge F ≠ e_j := fun h => hneF (fanUEdge_inj_of_vertexDisjoint hinv.fans_disj hFm hFj_mem h)
        have hne_ei : fanUEdge F ≠ e_i := fun h => he_i_not_proc (h ▸ hp_proc)
        have hagree : ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₃ e = χ e := by
          intro e he ⟨x, hxF, hxe⟩
          have hne_iw : e ≠ e_iw := fun h => by
            rw [h, hrot.hm_iw.2, Sym2.mem_iff] at hxe
            rcases hxe with rfl | rfl
            · exact (hrot.hf_disj F hF).1 hxF
            · exact (hrot.hf_disj F hF).2 hxF
          rw [show χ₃ e = χ₂ e from Function.update_of_ne hne_iw _ _]
          exact hrot.hagree F hF e he ⟨x, hxF, hxe⟩
        refine ⟨isUAvoiding_of_agree hp_avoid hagree (fun l _ c hc => by
            obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
            exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
          hp_edge, ?_, List.mem_append_left _ hp_proc⟩
        rw [mem_uEdgesOfColor] at hp_col ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩, hp_col.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover (by simp [U₂, e_j])
      uncol_le := by change (G.uncolored χ₃).card ≤ _; have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        change G.colorCount χ₃ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₃).card)
        have := hinv.colorCount_le γ; have := hinv.uncol_le; have := hcc_χ₃ γ
        split_ifs at this <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hrot.hcard_edges, Or.inl ⟨huncol_χ₃, by simp [U₂]⟩⟩ }

/-! ### `UCompDS` color-`α` bucket to `uEdgesOfColor U α` bridge -/

/-- The list of `α`-primed u-edges extracted from a `Nodup` list `ids` of `UCompDS` color-`α`
bucket IDs is `Nodup` and has `.toFinset = uEdgesOfColor U α`. -/
theorem bucketIds_to_uEdgesOfColor {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL)
    {α : ℕ} {ids : List ℕ} (hnd : ids.Nodup)
    (hfin : ids.toFinset = bucketSet uCfg.m (ueBucket uCfg.m idMap) α) :
    let getUE := fun id => match idMap id with | some (.edge e) => e | _ => ⟨0, 0, 0, 0⟩
    (ids.map getUE).Nodup ∧
    (ids.map getUE).toFinset = uEdgesOfColor U α ∧
    (∀ id ∈ ids, id < uCfg.m ∧ idMap id = some (.edge (getUE id)) ∧ (getUE id).color = α) := by
  intro getUE
  have hmem_id : ∀ id ∈ ids, id < uCfg.m ∧ ∃ e, idMap id = some (.edge e) ∧ e.color = α := by
    intro id hid
    have hm : id ∈ bucketSet uCfg.m (ueBucket uCfg.m idMap) α := by
      rw [← hfin, List.mem_toFinset]; exact hid
    simp [bucketSet, ueBucket] at hm
    obtain ⟨hlt, hcol⟩ := hm
    refine ⟨hlt, ?_⟩
    cases hm2 : idMap id with
    | none => simp [hm2] at hcol
    | some g =>
      cases g with
      | fan _ => simp [hm2] at hcol
      | edge e => simp [hm2] at hcol; exact ⟨e, rfl, hcol⟩
  have hget : ∀ id ∈ ids, id < uCfg.m ∧ idMap id = some (.edge (getUE id)) ∧ (getUE id).color = α := by
    intro id hid
    obtain ⟨hlt, e, hm, hcol⟩ := hmem_id id hid
    exact ⟨hlt, by simp [getUE, hm], by simp [getUE, hm, hcol]⟩
  refine ⟨?_, ?_, hget⟩
  · rw [List.nodup_map_iff_inj_on hnd]
    intro id₁ h1 id₂ h2 heq
    have hm1 := (hget id₁ h1).2.1
    have hm2 := (hget id₂ h2).2.1
    rw [heq] at hm1
    exact hI.id_inj id₁ id₂ (.edge (getUE id₂)) hm1 hm2
  · ext e; simp only [List.mem_toFinset, List.mem_map, mem_uEdgesOfColor]
    constructor
    · rintro ⟨id, hid, rfl⟩
      have hg := hget id hid
      exact ⟨hI.id_mem_U id (.edge (getUE id)) hg.2.1, hg.2.2⟩
    · rintro ⟨heU, hcol⟩
      obtain ⟨id, hid_fr, hm⟩ := hI.U_mem_id (.edge e) heU
      have hid_m : id < uCfg.m := by have := hI.fresh_le; have := hI.m_eq; omega
      have hid_b : id ∈ bucketSet uCfg.m (ueBucket uCfg.m idMap) α := by
        simp [bucketSet, ueBucket, hid_m, hm, hcol]
      have hid_ids : id ∈ ids := List.mem_toFinset.mp (hfin ▸ hid_b)
      exact ⟨id, hid_ids, by simp [getUE, hm]⟩

end Vizing.Sec7Prog
