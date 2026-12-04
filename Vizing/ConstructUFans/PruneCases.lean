module

public import Vizing.ConstructUFans.PruneHelpers

/-!
# Loop invariant and per-case proofs for `Prune-Vizing-Fans` (Section 7.1)

This file formalizes the analysis of `Prune-Vizing-Fans` (`build-ufans.tex`, lines 59–109) from
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `PruneInv`: the inductive invariant maintained after scanning a prefix `processed` of `E_α(U₀)`.
* `PruneStepEffect`: the exact per-step effect of `pruneStep` on `|uncolored|`, `|uEdges|`,
  `|uFans|`, and `colorCount`.
* **`lemma_7_1`** (Lemma 7.1, `lem:good Vfans`): `pruneVizingFans` returns a set `ℱ` of
  vertex-disjoint `U`-avoiding Vizing fans for all remaining u-edges in `E_α(U)`.
* **`lemma_7_2`** (Lemma 7.2): `pruneVizingFans` maintains the invariant that `U` is separable.
* **`lemma_7_3`** (Lemma 7.3, `lem:potential prune`): each time `pruneStep` modifies `χ`, it
  removes at most `2` (in fact exactly `2`) u-edges from `E_α(U)` and either (1) extends `χ` to
  one more edge, or (2) adds a u-fan to `U`.
* **`lemma_7_4`** (Lemma 7.4, `lem:prune`): `pruneVizingFans` runs in `≤ 18 · Δ · λ_α` steps
  (`O(Δ λ_α)` time).
* `pruneVizingFans_spec`: combined specification used in Section 7.3 (Algorithm 4 and Lemma 6.2).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Loop invariant maintained by `Prune-Vizing-Fans` after scanning `processed` (with `remaining`
left) from the initial state `(χ₀, U₀)`. -/
structure PruneInv [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α : ℕ) (χ₀ : E → Option ℕ) (U₀ : Finset (UComponent V E))
    (processed remaining : List (UEdge V E)) (st : PruneState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  sep : G.IsSeparable κ st.χ st.U
  rem_mem : ∀ e ∈ remaining, UComponent.edge e ∈ st.U
  uEdges_sub : uEdges st.U ⊆ uEdges U₀
  fans_nodup : (st.fans.map Prod.fst).Nodup
  fans_valid : ∀ p ∈ st.fans,
    G.IsUAvoiding κ st.χ st.U p.2 ∧ IsVizingFanOfUEdge p.2 p.1 ∧
    p.1 ∈ uEdgesOfColor st.U α ∧ p.1 ∈ processed
  fans_disj : ∀ p₁ ∈ st.fans, ∀ p₂ ∈ st.fans, p₁ ≠ p₂ → p₁.2.VertexDisjoint p₂.2
  fans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor st.U α → ∃ F, (e, F) ∈ st.fans
  uncol_le : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount st.χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored st.χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans st.U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored st.χ).card)) +
      (uEdges st.U).card
  steps_le : st.steps ≤ 16 * G.maxDeg * processed.length

/-- Per-step effect of `pruneStep` (Lemma 7.3): either `χ` and `U` are unchanged, or `pruneStep`
removes 2 u-edges from `E_α(U)` (and no other u-edges) and either decreases `|uncolored|` by 1
(keeping `uFans` unchanged) or adds 1 u-fan to `U` (keeping `|uncolored|` unchanged). -/
def PruneStepEffect [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (α : ℕ)
    (st st' : PruneState V E) : Prop :=
  (st'.χ = st.χ ∧ st'.U = st.U) ∨
  ((uEdges st'.U).card + 2 = (uEdges st.U).card ∧
   (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
   (((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧ uFans st'.U = uFans st.U) ∨
    ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
     (uFans st'.U).card = (uFans st.U).card + 1)))

/-! ### Common list and cardinality helpers for `pruneStep` -/

private theorem card_erase_two_uEdges [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {α : ℕ} {e_i e_j : UEdge V E}
    (hi : UComponent.edge e_i ∈ U) (hj : UComponent.edge e_j ∈ U)
    (hci : e_i.color = α) (hcj : e_j.color = α) (hne : e_i ≠ e_j) :
    (uEdges ((U.erase (.edge e_i)).erase (.edge e_j))).card + 2 = (uEdges U).card ∧
    (uEdgesOfColor ((U.erase (.edge e_i)).erase (.edge e_j)) α).card + 2 =
      (uEdgesOfColor U α).card := by
  have hi1 : e_i ∈ uEdges U := mem_uEdges.mpr hi
  have hj1 : e_j ∈ (uEdges U).erase e_i := Finset.mem_erase.mpr ⟨hne.symm, mem_uEdges.mpr hj⟩
  have h1 : (uEdges ((U.erase (.edge e_i)).erase (.edge e_j))).card + 2 = (uEdges U).card := by
    rw [uEdges_erase_edge, uEdges_erase_edge, Finset.card_erase_of_mem hj1,
      Finset.card_erase_of_mem hi1]
    have hpos1 : 1 ≤ ((uEdges U).erase e_i).card := Finset.one_le_card.mpr ⟨_, hj1⟩
    have hpos2 : 1 ≤ (uEdges U).card := Finset.one_le_card.mpr ⟨_, hi1⟩
    have hcard : ((uEdges U).erase e_i).card = (uEdges U).card - 1 :=
      Finset.card_erase_of_mem hi1
    omega
  have hi2 : e_i ∈ uEdgesOfColor U α := mem_uEdgesOfColor.mpr ⟨hi, hci⟩
  have hj2 : e_j ∈ (uEdgesOfColor U α).erase e_i :=
    Finset.mem_erase.mpr ⟨hne.symm, mem_uEdgesOfColor.mpr ⟨hj, hcj⟩⟩
  have h2 : (uEdgesOfColor ((U.erase (.edge e_i)).erase (.edge e_j)) α).card + 2 =
      (uEdgesOfColor U α).card := by
    rw [uEdgesOfColor_erase_edge, uEdgesOfColor_erase_edge, Finset.card_erase_of_mem hj2,
      Finset.card_erase_of_mem hi2]
    have hpos1 : 1 ≤ ((uEdgesOfColor U α).erase e_i).card := Finset.one_le_card.mpr ⟨_, hj2⟩
    have hpos2 : 1 ≤ (uEdgesOfColor U α).card := Finset.one_le_card.mpr ⟨_, hi2⟩
    have hcard : ((uEdgesOfColor U α).erase e_i).card = (uEdgesOfColor U α).card - 1 :=
      Finset.card_erase_of_mem hi2
    omega
  exact ⟨h1, h2⟩

private theorem fans_filter_props [DecidableEq V] [DecidableEq E]
    {fans : List (UEdge V E × VizingFan V E)} {processed : List (UEdge V E)}
    {U U' : Finset (UComponent V E)} {α : ℕ} {e_i e_j : UEdge V E} {F_j : VizingFan V E}
    (hfans_nodup : (fans.map Prod.fst).Nodup)
    (hfans_disj : ∀ p₁ ∈ fans, ∀ p₂ ∈ fans, p₁ ≠ p₂ → p₁.2.VertexDisjoint p₂.2)
    (hfans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor U α → ∃ F, (e, F) ∈ fans)
    (hU'_edges : uEdges U' = ((uEdges U).erase e_i).erase e_j) :
    let fans₂ := fans.filter (fun p => decide (p ≠ (e_j, F_j)))
    (fans₂.map Prod.fst).Nodup ∧
    (∀ p₁ ∈ fans₂, ∀ p₂ ∈ fans₂, p₁ ≠ p₂ → p₁.2.VertexDisjoint p₂.2) ∧
    (∀ e ∈ processed ++ [e_i], e ∈ uEdgesOfColor U' α → ∃ F, (e, F) ∈ fans₂) := by
  intro fans₂
  refine ⟨?_, ?_, ?_⟩
  · exact hfans_nodup.sublist (List.Sublist.map _ (List.filter_sublist))
  · intro p₁ hp₁ p₂ hp₂ hne
    exact hfans_disj p₁ (List.mem_of_mem_filter hp₁) p₂ (List.mem_of_mem_filter hp₂) hne
  · intro e he_proc he_U'
    have he_mem : e ∈ uEdges U' := (Finset.mem_filter.mp he_U').1
    rw [hU'_edges, Finset.mem_erase, Finset.mem_erase] at he_mem
    obtain ⟨hne_j, hne_i, he_U⟩ := he_mem
    rw [List.mem_append, List.mem_singleton] at he_proc
    have he_p : e ∈ processed := he_proc.resolve_right hne_i
    have he_U_α : e ∈ uEdgesOfColor U α :=
      mem_uEdgesOfColor.mpr ⟨mem_uEdges.mp he_U, (mem_uEdgesOfColor.mp he_U').2⟩
    obtain ⟨F, hF⟩ := hfans_cover e he_p he_U_α
    refine ⟨F, List.mem_filter.mpr ⟨hF, ?_⟩⟩
    simp only [decide_eq_true_eq]
    intro heq
    exact hne_j (congrArg Prod.fst heq)

private theorem isSeparable_rotateFan_erase [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : VizingFan V E} (hFA : G.IsUAvoiding κ χ U F) (hFe : IsVizingFanOfUEdge F e)
    {i : ℕ} (hi : i < F.leaves.length) :
    G.IsSeparable κ (rotateFan χ F i) (U.erase (.edge e)) := by
  have hdam := (G.lemma_5_9 hχ hU heU hFA hFe).1 i hi
  have hsep := (hU.subset (Finset.erase_subset (.edge e) U)).sdiff_damagedSet
    (χ' := rotateFan χ F i)
  rw [hdam, Finset.sdiff_empty] at hsep
  exact hsep

/-- Helper to update the potential inequality after a single modifying step. -/
private theorem pot_le_of_step {f₀ e₀ f₁ e₁ f₂ e₂ c₀ c₁ c₂ : ℕ}
    (hc1 : c₁ ≤ c₀)
    (hpot1 : 3 * f₀ + e₀ ≤ 3 * (f₁ + 2 * (c₀ - c₁)) + e₁)
    (hstep : e₂ + 2 = e₁ ∧
      ((c₂ + 1 = c₁ ∧ f₂ = f₁) ∨ (c₂ = c₁ ∧ f₂ = f₁ + 1))) :
    3 * f₀ + e₀ ≤ 3 * (f₂ + 2 * (c₀ - c₂)) + e₂ := by
  rcases hstep with ⟨he, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩ <;> omega

/-! ### Per-case proofs for `pruneStep` -/

/-- Case 1 of `pruneStep`: `u_i` is a leaf of some `(e_j, F_j) ∈ st.fans`. -/
theorem pruneStep_case1 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : PruneState V E}
    {e_i e_j : UEdge V E} {F_j : VizingFan V E} {fanSteps : ℕ}
    (hinv : PruneInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 3 * G.maxDeg)
    (hmem_j : (e_j, F_j) ∈ st.fans) (hu_in : e_i.center ∈ F_j.vertices) :
    let q := F_j.leafVertices.idxOf e_i.center
    ∃ hq : q < F_j.leaves.length,
      let χ₁ := rotateFan st.χ F_j q
      let χ₂ := Function.update χ₁ F_j.leaves[q].edge (some α)
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
      let cost := fanSteps + 1 + (q + 1) + 1 + (F_j.leaves.length + 1) + 2
      let st' : PruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
      PruneInv G κ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧ PruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ st.χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := by
    have hdisj := List.nodup_append.mp hnodup |>.2.2
    exact fun h => hdisj e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have hu_ne : e_i.center ≠ e_j.center :=
    hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_i.trans hcol_j.symm) he_ne
  have hu_leaf : e_i.center ∈ F_j.leafVertices := by
    rw [VizingFan.vertices, List.mem_cons] at hu_in
    exact hu_in.resolve_left (by rw [hF_j_edge.1]; exact hu_ne)
  set q := F_j.leafVertices.idxOf e_i.center
  have hq_lv : q < F_j.leafVertices.length := List.idxOf_lt_length_of_mem hu_leaf
  have hq : q < F_j.leaves.length := by simpa [VizingFan.leafVertices] using hq_lv
  have hleaf_v : F_j.leaves[q].vertex = e_i.center := by
    have hget : F_j.leafVertices[q]'hq_lv = e_i.center := List.getElem_idxOf hq_lv
    simpa [VizingFan.leafVertices] using hget
  refine ⟨hq, ?_⟩
  set χ₁ := rotateFan st.χ F_j q
  set e_jq := F_j.leaves[q].edge
  set χ₂ := Function.update χ₁ e_jq (some α)
  set U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
  set fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
  set cost := fanSteps + 1 + (q + 1) + 1 + (F_j.leaves.length + 1) + 2
  set st' : PruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
  have hχ₁ : G.IsPartialColoring κ χ₁ := hF_j_avoid.1.rotateFan_isPartialColoring hinv.isPartial hq
  have hm_jq := hF_j_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have hends_jq : G.ends e_jq = s(F_j.center, e_i.center) := by rw [hm_jq.2, hleaf_v]
  have hnone_jq : χ₁ e_jq = none := rotateFan_leafEdge_eq hF_j_avoid.1 hq
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [hF_j_avoid.1.miss_rotateFan_center hq, ← hcol_j, ← hF_j_edge.2.1]
    exact hF_j_avoid.1.prime_miss
  have hα_ui : α ∈ G.miss κ χ₁ e_i.center := by
    rw [← hleaf_v]
    apply hF_j_avoid.1.rotateFan_miss_subset_leaf_eq hq
    rw [hleaf_v, ← hcol_i]
    exact he_i_valid.2.2.2
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_jq.1 hends_jq hα_uj hα_ui
  have hU₁_sep : G.IsSeparable κ χ₁ (st.U.erase (.edge e_j)) :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_j_U hF_j_avoid hF_j_edge hq
  have hU₂_sub_ej : U₂ ⊆ st.U.erase (.edge e_j) := by
    intro g hg
    rw [Finset.mem_erase, Finset.mem_erase] at hg
    exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
  have hU₂_sep₁ : G.IsSeparable κ χ₁ U₂ := hU₁_sep.subset hU₂_sub_ej
  have hU₂_sep₂ : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some hU₂_sep₁ hends_jq
    · intro g hg
      exact hF_j_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_j_U hF_j_edge hq
        (hU₂_sub_ej hg)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hcol_j, ← hF_j_edge.1] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_ej hg, hgc⟩)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_i] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
  have hcard_edges := card_erase_two_uEdges he_i_U he_j_U hcol_i hcol_j he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored st.χ).card := by
    rw [update_some_card_uncolored hm_jq.1 hnone_jq α,
      hF_j_avoid.1.rotateFan_card_uncolored hq]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount hm_jq.1 hnone_jq α γ,
      hF_j_avoid.1.rotateFan_colorCount hq γ]
  have hrem_U₂ : ∀ e ∈ rem, UComponent.edge e ∈ U₂ := by
    intro e he
    have hrem_nodup := (List.nodup_append.mp hnodup).2.1
    have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
    have hne_j : e ≠ e_j := fun h =>
      (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
    exact Finset.mem_erase.mpr ⟨by simp [hne_j],
      Finset.mem_erase.mpr ⟨by simp [hne_i], hinv.rem_mem e (List.mem_cons_of_mem _ he)⟩⟩
  have hU₂_edges_eq : uEdges U₂ = ((uEdges st.U).erase e_i).erase e_j := by
    simp [U₂]
  obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
    fans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
  have hfans₂_valid : ∀ p ∈ fans₂,
      G.IsUAvoiding κ χ₂ U₂ p.2 ∧ IsVizingFanOfUEdge p.2 p.1 ∧
      p.1 ∈ uEdgesOfColor U₂ α ∧ p.1 ∈ processed ++ [e_i] := by
    intro p hp
    have hp_mem : p ∈ st.fans := List.mem_of_mem_filter hp
    have hp_ne : p ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hp).2
    obtain ⟨hp_avoid, hp_edge, hp_col, hp_proc⟩ := hinv.fans_valid p hp_mem
    have hdisj : p.2.VertexDisjoint F_j := hinv.fans_disj p hp_mem (e_j, F_j) hmem_j hp_ne
    have hne_ej : p.1 ≠ e_j := by
      intro hpeq
      have huniq : p = (e_j, F_j) := by
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hp_mem
        obtain ⟨i₂, hi₂, heq2⟩ := List.getElem_of_mem hmem_j
        have hinj := List.nodup_iff_injective_getElem.mp hinv.fans_nodup
        have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
          (by simpa [heq2] using hpeq)
        have hidx : i₁ = i₂ := by simpa using congrArg Fin.val hfin
        subst hidx; exact heq2
      exact hp_ne huniq
    have hne_ei : p.1 ≠ e_i := fun h => he_i_not_proc (h ▸ hp_proc)
    have hagree' : ∀ e ∈ G.edges, (∃ x ∈ p.2.vertices, x ∈ G.ends e) → χ₂ e = st.χ e := by
      intro e _ ⟨x, hxp, hxe⟩
      have hx_not_Fj : x ∉ F_j.vertices := hdisj x hxp
      have he_not_Fj : e ∉ F_j.leafEdges := by
        intro hfe
        rw [VizingFan.leafEdges, List.mem_map] at hfe
        obtain ⟨l, hl, rfl⟩ := hfe
        have hml := (hF_j_avoid.1.leaf_edges_mem l hl).2
        rw [hml, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hx_not_Fj (by simp [VizingFan.vertices])
        · exact hx_not_Fj (by
            simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
            exact Or.inr ⟨l, hl, rfl⟩)
      have he_ne_jq : e ≠ e_jq := fun heq =>
        he_not_Fj (heq ▸ List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
      rw [show χ₂ e = χ₁ e from Function.update_of_ne he_ne_jq _ _]
      exact rotateFan_of_not_mem st.χ F_j q he_not_Fj
    refine ⟨isUAvoiding_of_agree hp_avoid hagree' (fun l _ c hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
      hp_edge, ?_, List.mem_append_left _ hp_proc⟩
    rw [mem_uEdgesOfColor] at hp_col ⊢
    exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
      Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩, hp_col.2⟩
  have hstep_eff : PruneStepEffect G α st st' :=
    Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₂, by simp [st', U₂]⟩⟩
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  refine ⟨⟨hχ₂, hU₂_sep₂, hrem_U₂, ?_, hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover,
    ?_, ?_, ?_, ?_⟩, hstep_eff⟩
  · intro e he
    rw [hU₂_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
    exact hinv.uEdges_sub he.2.2
  · show (G.uncolored χ₂).card ≤ (G.uncolored χ₀).card
    have := hinv.uncol_le; omega
  · intro γ
    show G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
    have h1 := hinv.colorCount_le γ
    have h2 := hcc_χ₂ γ
    have h3 := hinv.uncol_le
    split_ifs at h2 <;> omega
  · show 3 * (uFans U₀).card + (uEdges U₀).card ≤
      3 * ((uFans U₂).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₂).card)) + (uEdges U₂).card
    exact pot_le_of_step hinv.uncol_le hinv.pot_le
      ⟨hcard_edges.1, Or.inl ⟨huncol_χ₂, by simp [U₂]⟩⟩
  · show st.steps + cost ≤ 16 * G.maxDeg * (processed ++ [e_i]).length
    have hsteps := hinv.steps_le
    simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
    omega

/-- Case 2 of `pruneStep`: `u_i` is not in `st.fans`, first leaf hit `w` equals `F_j.center`. -/
theorem pruneStep_case2 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : PruneState V E}
    {e_i e_j : UEdge V E} {F_i F_j : VizingFan V E} {p fanSteps : ℕ}
    (hinv : PruneInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 3 * G.maxDeg)
    (hF_i_avoid : G.IsUAvoiding κ st.χ st.U F_i) (hF_i_edge : IsVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices)
    (hp : p < F_i.leaves.length) (hmem_j : (e_j, F_j) ∈ st.fans)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ q ∈ st.fans, (F_i.leaves[r]'(by omega)).vertex ∉ q.2.vertices)
    (hw_eq : F_i.leaves[p].vertex = F_j.center) :
    let χ₁ := rotateFan st.χ F_i p
    let χ₂ := Function.update χ₁ F_i.leaves[p].edge (some α)
    let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
    let fans₂ := st.fans.filter (fun q => decide (q ≠ (e_j, F_j)))
    let cost := fanSteps + (p + 2) + (p + 1) + 1 + (F_j.leaves.length + 1) + 2
    let st' : PruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
    PruneInv G κ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧ PruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  set χ₁ := rotateFan st.χ F_i p
  set e_iw := F_i.leaves[p].edge
  set χ₂ := Function.update χ₁ e_iw (some α)
  set U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
  set fans₂ := st.fans.filter (fun q => decide (q ≠ (e_j, F_j)))
  set cost := fanSteps + (p + 2) + (p + 1) + 1 + (F_j.leaves.length + 1) + 2
  set st' : PruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
  have hχ₁ : G.IsPartialColoring κ χ₁ := hF_i_avoid.1.rotateFan_isPartialColoring hinv.isPartial hp
  have hm_iw := hF_i_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hends_iw : G.ends e_iw = s(F_i.center, F_j.center) := by rw [hm_iw.2, hw_eq]
  have hnone_iw : χ₁ e_iw = none := rotateFan_leafEdge_eq hF_i_avoid.1 hp
  have hα_ui : α ∈ G.miss κ χ₁ F_i.center := by
    rw [hF_i_avoid.1.miss_rotateFan_center hp, ← hcol_i, ← hF_i_edge.2.1]
    exact hF_i_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [← hw_eq]
    apply hF_i_avoid.1.rotateFan_miss_subset_leaf_eq hp
    rw [hw_eq, ← hcol_j, ← hF_j_edge.2.1]
    exact hF_j_avoid.1.prime_miss
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_iw.1 hends_iw hα_ui hα_uj
  have hU₁_sep : G.IsSeparable κ χ₁ (st.U.erase (.edge e_i)) :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_i_U hF_i_avoid hF_i_edge hp
  have hU₂_sep₁ : G.IsSeparable κ χ₁ U₂ := hU₁_sep.subset (Finset.erase_subset _ _)
  have hU₂_sep₂ : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some hU₂_sep₁ hends_iw
    · intro g hg
      exact hF_i_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hF_i_edge hp
        (Finset.mem_of_mem_erase hg)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_i, ← hF_i_edge.1] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hcol_j, ← hF_j_edge.1] at hnot
      have hg_ej : g ∈ st.U.erase (.edge e_j) := by
        rw [Finset.mem_erase, Finset.mem_erase] at hg
        exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
      exact hnot (mem_assignedColors.mpr ⟨g, hg_ej, hgc⟩)
  have hcard_edges := card_erase_two_uEdges he_i_U he_j_U hcol_i hcol_j he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored st.χ).card := by
    rw [update_some_card_uncolored hm_iw.1 hnone_iw α,
      hF_i_avoid.1.rotateFan_card_uncolored hp]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount hm_iw.1 hnone_iw α γ,
      hF_i_avoid.1.rotateFan_colorCount hp γ]
  have hrem_U₂ : ∀ e ∈ rem, UComponent.edge e ∈ U₂ := by
    intro e he
    have hrem_nodup := (List.nodup_append.mp hnodup).2.1
    have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
    have hne_j : e ≠ e_j := fun h =>
      (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
    exact Finset.mem_erase.mpr ⟨by simp [hne_j],
      Finset.mem_erase.mpr ⟨by simp [hne_i], hinv.rem_mem e (List.mem_cons_of_mem _ he)⟩⟩
  have hU₂_edges_eq : uEdges U₂ = ((uEdges st.U).erase e_i).erase e_j := by simp [U₂]
  obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
    fans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
  have hfans₂_valid : ∀ q ∈ fans₂,
      G.IsUAvoiding κ χ₂ U₂ q.2 ∧ IsVizingFanOfUEdge q.2 q.1 ∧
      q.1 ∈ uEdgesOfColor U₂ α ∧ q.1 ∈ processed ++ [e_i] := by
    intro q hq
    have hq_mem : q ∈ st.fans := List.mem_of_mem_filter hq
    have hq_ne : q ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq).2
    obtain ⟨hq_avoid, hq_edge, hq_col, hq_proc⟩ := hinv.fans_valid q hq_mem
    have hdisj : q.2.VertexDisjoint F_j := hinv.fans_disj q hq_mem (e_j, F_j) hmem_j hq_ne
    have hne_ej : q.1 ≠ e_j := by
      intro hqeq
      obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hq_mem
      obtain ⟨i₂, hi₂, heq2⟩ := List.getElem_of_mem hmem_j
      have hinj := List.nodup_iff_injective_getElem.mp hinv.fans_nodup
      have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
        (by simpa [heq2] using hqeq)
      have hidx : i₁ = i₂ := by simpa using congrArg Fin.val hfin
      subst hidx; exact hq_ne heq2
    have hne_ei : q.1 ≠ e_i := fun h => he_i_not_proc (h ▸ hq_proc)
    have hagree : ∀ e ∈ G.edges, (∃ x ∈ q.2.vertices, x ∈ G.ends e) → χ₂ e = st.χ e := by
      intro e _ ⟨x, hxq, hxe⟩
      have hxc : x ≠ F_i.center := fun h => hu_not q hq_mem (by rw [← hF_i_edge.1, ← h]; exact hxq)
      have hxl : ∀ (r : ℕ) (hr : r ≤ p), x ≠ (F_i.leaves[r]'(by omega)).vertex := by
        intro r hr hrx
        by_cases hlt : r < p
        · exact hprev r hlt q hq_mem (hrx ▸ hxq)
        · have hreq : r = p := by omega
          subst hreq
          exact hdisj x hxq (by rw [hrx, hw_eq]; simp [VizingFan.vertices])
      have he_ne_iw : e ≠ e_iw := by
        intro heq; subst heq
        rw [hm_iw.2, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hxc rfl
        · exact hxl p (le_refl p) rfl
      rw [show χ₂ e = χ₁ e from Function.update_of_ne he_ne_iw _ _]
      exact hF_i_avoid.1.rotateFan_eq_of_endpoint_not_in_prefix hp hxe hxc hxl
    refine ⟨isUAvoiding_of_agree hq_avoid hagree (fun l _ c hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
      hq_edge, ?_, List.mem_append_left _ hq_proc⟩
    rw [mem_uEdgesOfColor] at hq_col ⊢
    exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
      Finset.mem_erase.mpr ⟨by simp [hne_ei], hq_col.1⟩⟩, hq_col.2⟩
  have hstep_eff : PruneStepEffect G α st st' :=
    Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₂, by simp [st', U₂]⟩⟩
  have hlen_Fi : F_i.leaves.length ≤ G.maxDeg := hF_i_avoid.1.length_le_maxDeg
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  refine ⟨⟨hχ₂, hU₂_sep₂, hrem_U₂, ?_, hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover,
    ?_, ?_, ?_, ?_⟩, hstep_eff⟩
  · intro e he
    rw [hU₂_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
    exact hinv.uEdges_sub he.2.2
  · show (G.uncolored χ₂).card ≤ (G.uncolored χ₀).card
    have := hinv.uncol_le; omega
  · intro γ
    show G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
    have h1 := hinv.colorCount_le γ
    have h2 := hcc_χ₂ γ
    have h3 := hinv.uncol_le
    split_ifs at h2 <;> omega
  · show 3 * (uFans U₀).card + (uEdges U₀).card ≤
      3 * ((uFans U₂).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₂).card)) + (uEdges U₂).card
    exact pot_le_of_step hinv.uncol_le hinv.pot_le
      ⟨hcard_edges.1, Or.inl ⟨huncol_χ₂, by simp [U₂]⟩⟩
  · show st.steps + cost ≤ 16 * G.maxDeg * (processed ++ [e_i]).length
    have hsteps := hinv.steps_le
    simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
    omega

/-- Case 3 of `pruneStep`: `u_i` is not in `st.fans`, first leaf hit `w` is a leaf of `F_j`.
Handles both Subcase 3a (`β ≠ α`: adds u-fan `(w, u_i, u_j, β, α)`) and Subcase 3b (`β = α`:
colors `(u_i, w) ← α`).

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can yield `β = α`, violating Definition 5.1 (`β ≠ α`). Subcase 3b
instead sets `χ(u_i, w) ← α`, extending `χ` by one edge while preserving separability and the
potential. See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3". -/
theorem pruneStep_case3 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {mc : MissingColorOracle V E}
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : PruneState V E}
    {e_i e_j : UEdge V E} {F_i F_j : VizingFan V E} {p fanSteps : ℕ}
    (hmc : G.IsMissingColorOracle κ mc)
    (hinv : PruneInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 3 * G.maxDeg)
    (hF_i_avoid : G.IsUAvoiding κ st.χ st.U F_i) (hF_i_edge : IsVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices)
    (hp : p < F_i.leaves.length) (hmem_j : (e_j, F_j) ∈ st.fans)
    (hw_in : F_i.leaves[p].vertex ∈ F_j.vertices)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ q ∈ st.fans, (F_i.leaves[r]'(by omega)).vertex ∉ q.2.vertices)
    (hw_ne : F_i.leaves[p].vertex ≠ F_j.center) :
    let w := F_i.leaves[p].vertex
    let q := F_j.leafVertices.idxOf w
    ∃ hq : q < F_j.leaves.length,
      let e_iw := F_i.leaves[p].edge
      let e_jw := F_j.leaves[q].edge
      let χ₁ := rotateFan st.χ F_i p
      let χ₂ := rotateFan χ₁ F_j q
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun r => decide (r ≠ (e_j, F_j)))
      let β := mc χ₂ U₂ w
      let cost := fanSteps + (p + 2) + (p + 1) + (q + 1) + 2 + 1 + 1 + (F_j.leaves.length + 1)
      let st' : PruneState V E :=
        if β ≠ α then
          ⟨χ₂, insert (.fan ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩) U₂, fans₂, st.steps + cost⟩
        else
          ⟨Function.update χ₂ e_iw (some α), U₂, fans₂, st.steps + cost⟩
      PruneInv G κ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧ PruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have hu_ne : F_i.center ≠ F_j.center := by
    rw [hF_i_edge.1, hF_j_edge.1]
    exact hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_i.trans hcol_j.symm) he_ne
  set w := F_i.leaves[p].vertex
  have hw_leaf_j : w ∈ F_j.leafVertices := by
    rw [VizingFan.vertices, List.mem_cons] at hw_in
    exact hw_in.resolve_left hw_ne
  set q := F_j.leafVertices.idxOf w
  have hq_lv : q < F_j.leafVertices.length := List.idxOf_lt_length_of_mem hw_leaf_j
  have hq : q < F_j.leaves.length := by simpa [VizingFan.leafVertices] using hq_lv
  have hleaf_jv : F_j.leaves[q].vertex = w := by
    have hget : F_j.leafVertices[q]'hq_lv = w := List.getElem_idxOf hq_lv
    simpa [VizingFan.leafVertices] using hget
  refine ⟨hq, ?_⟩
  set e_iw := F_i.leaves[p].edge
  set e_jw := F_j.leaves[q].edge
  set χ₁ := rotateFan st.χ F_i p
  set χ₂ := rotateFan χ₁ F_j q
  set U₁ := st.U.erase (.edge e_i)
  set U₂ := U₁.erase (.edge e_j)
  set fans₂ := st.fans.filter (fun r => decide (r ≠ (e_j, F_j)))
  set β := mc χ₂ U₂ w
  set cost := fanSteps + (p + 2) + (p + 1) + (q + 1) + 2 + 1 + 1 + (F_j.leaves.length + 1)
  -- Step A: rotate `F_i` to `p`
  have hχ₁ : G.IsPartialColoring κ χ₁ := hF_i_avoid.1.rotateFan_isPartialColoring hinv.isPartial hp
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateFan_erase hinv.isPartial hinv.sep he_i_U hF_i_avoid hF_i_edge hp
  have hcenter_i_not_j : F_i.center ∉ F_j.vertices := by
    rw [hF_i_edge.1]; exact hu_not (e_j, F_j) hmem_j
  have hF_j_avoid₁ : G.IsUAvoiding κ χ₁ U₁ F_j :=
    isUAvoiding_after_prefix_rotate hF_i_avoid.1 hF_j_avoid hp hcenter_i_not_j
      (fun r hr => hprev r hr (e_j, F_j) hmem_j) hw_ne e_i
  have he_j_U₁ : UComponent.edge e_j ∈ U₁ :=
    Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  -- Step B: rotate `F_j` to `q`
  have hχ₂ : G.IsPartialColoring κ χ₂ := hF_j_avoid₁.1.rotateFan_isPartialColoring hχ₁ hq
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ :=
    isSeparable_rotateFan_erase hχ₁ hU₁_sep he_j_U₁ hF_j_avoid₁ hF_j_edge hq
  have hm_iw := hF_i_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hm_jw := hF_j_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have he_iw_not_Fj : F_j.center ∉ G.ends e_iw := by
    rw [hm_iw.2, Sym2.mem_iff]
    rintro (h | h)
    · exact hu_ne h.symm
    · exact hw_ne h.symm
  have hnone_iw : χ₂ e_iw = none := by
    rw [show χ₂ e_iw = χ₁ e_iw from hF_j_avoid₁.1.rotateFan_eq_of_center_not_mem q he_iw_not_Fj]
    exact rotateFan_leafEdge_eq hF_i_avoid.1 hp
  have hnone_jw : χ₂ e_jw = none := rotateFan_leafEdge_eq hF_j_avoid₁.1 hq
  have hα_ui : α ∈ G.miss κ χ₂ F_i.center := by
    have hmiss_eq : G.miss κ χ₂ F_i.center = G.miss κ χ₁ F_i.center := by
      apply hF_j_avoid₁.1.rotateFan_miss_eq_of_not_mem_prefix hq hu_ne
      intro r hr heq
      exact hcenter_i_not_j (heq ▸ by
        simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩)
    rw [hmiss_eq, hF_i_avoid.1.miss_rotateFan_center hp, ← hcol_i, ← hF_i_edge.2.1]
    exact hF_i_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₂ F_j.center := by
    rw [hF_j_avoid₁.1.miss_rotateFan_center hq, ← hcol_j, ← hF_j_edge.2.1]
    exact hF_j_avoid₁.1.prime_miss
  have he_iw_not_U₂ : ∀ g ∈ U₂, e_iw ∉ g.edges := fun g hg =>
    hF_i_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hF_i_edge hp
      (Finset.mem_of_mem_erase hg)
  have he_jw_not_U₂ : ∀ g ∈ U₂, e_jw ∉ g.edges := fun g hg =>
    hF_j_avoid₁.1.leafEdge_not_mem_other_uComponent hU₁_sep he_j_U₁ hF_j_edge hq hg
  have hα_not_ui : α ∉ assignedColors U₂ F_i.center := by
    intro hc
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
    rw [hcol_i, ← hF_i_edge.1] at hnot
    exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
  have hα_not_uj : α ∉ assignedColors U₂ F_j.center := by
    intro hc
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
    rw [hcol_j, ← hF_j_edge.1] at hnot
    have hg_ej : g ∈ st.U.erase (.edge e_j) := by
      rw [Finset.mem_erase, Finset.mem_erase] at hg
      exact Finset.mem_erase.mpr ⟨hg.1, hg.2.2⟩
    exact hnot (mem_assignedColors.mpr ⟨g, hg_ej, hgc⟩)
  have huncol_χ₂ : (G.uncolored χ₂).card = (G.uncolored st.χ).card := by
    rw [hF_j_avoid₁.1.rotateFan_card_uncolored hq, hF_i_avoid.1.rotateFan_card_uncolored hp]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ := fun γ => by
    rw [hF_j_avoid₁.1.rotateFan_colorCount hq γ, hF_i_avoid.1.rotateFan_colorCount hp γ]
  have hβ_spec := Finset.mem_sdiff.mp (hmc χ₂ U₂ w hχ₂ hU₂_sep)
  have hcard_edges := card_erase_two_uEdges he_i_U he_j_U hcol_i hcol_j he_ne
  have hrem_U₂ : ∀ e ∈ rem, UComponent.edge e ∈ U₂ := by
    intro e he
    have hrem_nodup := (List.nodup_append.mp hnodup).2.1
    have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
    have hne_j : e ≠ e_j := fun h =>
      (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
    exact Finset.mem_erase.mpr ⟨by simp [hne_j],
      Finset.mem_erase.mpr ⟨by simp [hne_i], hinv.rem_mem e (List.mem_cons_of_mem _ he)⟩⟩
  have hU₂_edges_eq : uEdges U₂ = ((uEdges st.U).erase e_i).erase e_j := by simp [U₂, U₁]
  have hlen_Fi : F_i.leaves.length ≤ G.maxDeg := hF_i_avoid.1.length_le_maxDeg
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  have hcost_le : st.steps + cost ≤ 16 * G.maxDeg * (processed ++ [e_i]).length := by
    have hsteps := hinv.steps_le
    simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
    omega
  -- Helper: any remaining fan `q' ∈ fans₂` is untouched by `χ₂`
  have hχ₂_agree : ∀ q' ∈ fans₂,
      ∀ e ∈ G.edges, (∃ x ∈ q'.2.vertices, x ∈ G.ends e) → χ₂ e = st.χ e := by
    intro q' hq' e _ ⟨x, hxq', hxe⟩
    have hq'_mem : q' ∈ st.fans := List.mem_of_mem_filter hq'
    have hq'_ne : q' ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq').2
    have hdisj : q'.2.VertexDisjoint F_j := hinv.fans_disj q' hq'_mem (e_j, F_j) hmem_j hq'_ne
    have hx_not_Fj : x ∉ F_j.vertices := hdisj x hxq'
    have he_not_Fj : e ∉ F_j.leafEdges := by
      intro hfe
      rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      have hml := (hF_j_avoid.1.leaf_edges_mem l hl).2
      rw [hml, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hx_not_Fj (by simp [VizingFan.vertices])
      · exact hx_not_Fj (by
          simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
          exact Or.inr ⟨l, hl, rfl⟩)
    rw [show χ₂ e = χ₁ e from rotateFan_of_not_mem χ₁ F_j q he_not_Fj]
    have hxc : x ≠ F_i.center := fun h => hu_not q' hq'_mem (by rw [← hF_i_edge.1, ← h]; exact hxq')
    have hxl : ∀ (r : ℕ) (hr : r ≤ p), x ≠ (F_i.leaves[r]'(by omega)).vertex := by
      intro r hr hrx
      by_cases hlt : r < p
      · exact hprev r hlt q' hq'_mem (hrx ▸ hxq')
      · have hreq : r = p := by omega
        subst hreq; exact hx_not_Fj (hrx ▸ hw_in)
    exact hF_i_avoid.1.rotateFan_eq_of_endpoint_not_in_prefix hp hxe hxc hxl
  have hq'_uEdges : ∀ q' ∈ fans₂, q'.1 ≠ e_j ∧ q'.1 ≠ e_i := by
    intro q' hq'
    have hq'_mem : q' ∈ st.fans := List.mem_of_mem_filter hq'
    have hq'_ne : q' ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq').2
    obtain ⟨_, _, _, hq'_proc⟩ := hinv.fans_valid q' hq'_mem
    refine ⟨?_, fun h => he_i_not_proc (h ▸ hq'_proc)⟩
    intro hqeq
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hq'_mem
    obtain ⟨i₂, hi₂, heq2⟩ := List.getElem_of_mem hmem_j
    have hinj := List.nodup_iff_injective_getElem.mp hinv.fans_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simpa [heq2] using hqeq)
    have hidx : i₁ = i₂ := by simpa using congrArg Fin.val hfin
    subst hidx; exact hq'_ne heq2
  by_cases hβα : β ≠ α
  · -- Subcase 3a: `β ≠ α`, add u-fan `f = (w, u_i, u_j, β, α)` to `U₂`.
    set f : UFan V E := ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩
    set U₃ := insert (.fan f) U₂
    set st' : PruneState V E := ⟨χ₂, U₃, fans₂, st.steps + cost⟩
    have hw_ne_ui : w ≠ F_i.center := fun h =>
      hF_i_avoid.1.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hp, rfl⟩)
    have hf_valid : G.IsUFan κ χ₂ f :=
      ⟨hw_ne_ui, hw_ne, hu_ne, hβα, hm_iw.1, by rw [hm_iw.2, Sym2.eq_swap], hnone_iw,
       hm_jw.1, by rw [hm_jw.2, hleaf_jv, Sym2.eq_swap], hnone_jw, hβ_spec.1, hα_ui, hα_uj⟩
    have hU₃_sep : G.IsSeparable κ χ₂ U₃ :=
      isSeparable_insert_fan hU₂_sep hf_valid he_iw_not_U₂ he_jw_not_U₂
        hβ_spec.2 hα_not_ui hα_not_uj
    have hf_not_U₂ : f ∉ uFans U₂ := fun hmem =>
      he_iw_not_U₂ (.fan f) (mem_uFans.mp hmem) (by simp [UComponent.edges, UFan.edges, f])
    have hcard_fans : (uFans U₃).card = (uFans st.U).card + 1 := by
      rw [uFans_insert_fan, Finset.card_insert_of_notMem hf_not_U₂]
      simp [U₂, U₁]
    have hU₃_edges_eq : uEdges U₃ = ((uEdges st.U).erase e_i).erase e_j := by simp [U₃, U₂, U₁]
    obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
      fans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₃_edges_eq
    have hfans₂_valid : ∀ q' ∈ fans₂,
        G.IsUAvoiding κ χ₂ U₃ q'.2 ∧ IsVizingFanOfUEdge q'.2 q'.1 ∧
        q'.1 ∈ uEdgesOfColor U₃ α ∧ q'.1 ∈ processed ++ [e_i] := by
      intro q' hq'
      have hq'_mem : q' ∈ st.fans := List.mem_of_mem_filter hq'
      have hq'_ne : q' ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq').2
      obtain ⟨hq'_avoid, hq'_edge, hq'_col, hq'_proc⟩ := hinv.fans_valid q' hq'_mem
      have hdisj : q'.2.VertexDisjoint F_j := hinv.fans_disj q' hq'_mem (e_j, F_j) hmem_j hq'_ne
      obtain ⟨hne_ej, hne_ei⟩ := hq'_uEdges q' hq'
      refine ⟨isUAvoiding_of_agree hq'_avoid (hχ₂_agree q' hq') (fun l hl c hc => ?_),
        hq'_edge, ?_, List.mem_append_left _ hq'_proc⟩
      · obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        rw [Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · have hl_mem : l.vertex ∈ q'.2.vertices := by
            simp only [VizingFan.vertices, VizingFan.leafVertices, List.mem_cons, List.mem_map]
            exact Or.inr ⟨l, hl, rfl⟩
          simp only [UComponent.colorAt, UFan.colorAt, f] at hgc
          split_ifs at hgc with h1 h2
          · exact absurd (h1 ▸ hw_in) (hdisj l.vertex hl_mem)
          · rcases h2 with h2 | h2
            · exact absurd (by rw [← hF_i_edge.1, ← h2]; exact hl_mem) (hu_not q' hq'_mem)
            · exact absurd (by rw [h2]; simp [VizingFan.vertices]) (hdisj l.vertex hl_mem)
        · exact mem_assignedColors.mpr
            ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩
      · rw [uEdgesOfColor_insert_fan, mem_uEdgesOfColor]
        rw [mem_uEdgesOfColor] at hq'_col
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hq'_col.1⟩⟩, hq'_col.2⟩
    have hstep_eff : PruneStepEffect G α st st' :=
      Or.inr ⟨by simpa [st', U₃, U₂, U₁] using hcard_edges.1,
        by simpa [st', U₃, U₂, U₁] using hcard_edges.2, Or.inr ⟨huncol_χ₂, hcard_fans⟩⟩
    dsimp only
    rw [ite_eq_left_iff.mpr fun h => absurd hβα h]
    refine ⟨⟨hχ₂, hU₃_sep, fun e he => Finset.mem_insert_of_mem (hrem_U₂ e he),
      fun e he => by
        rw [hU₃_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
        exact hinv.uEdges_sub he.2.2,
      hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover,
      by rw [huncol_χ₂]; exact hinv.uncol_le,
      fun γ => by rw [hcc_χ₂ γ, huncol_χ₂]; exact hinv.colorCount_le γ,
      pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨by simpa [U₃, U₂, U₁] using hcard_edges.1, Or.inr ⟨huncol_χ₂, hcard_fans⟩⟩,
      hcost_le⟩, hstep_eff⟩
  · -- Subcase 3b: `β = α`, color `(u_i, w) ← α` directly (`build-ufans.tex:55`).
    have hβα_eq : β = α := not_not.mp hβα
    set χ₃ := Function.update χ₂ e_iw (some α)
    set st' : PruneState V E := ⟨χ₃, U₂, fans₂, st.steps + cost⟩
    have hα_w : α ∈ G.miss κ χ₂ w := hβα_eq ▸ hβ_spec.1
    have hα_not_w : α ∉ assignedColors U₂ w := hβα_eq ▸ hβ_spec.2
    have hχ₃ : G.IsPartialColoring κ χ₃ := hχ₂.update_some hm_iw.1 hm_iw.2 hα_ui hα_w
    have hU₂_sep₃ : G.IsSeparable κ χ₃ U₂ :=
      isSeparable_update_some hU₂_sep hm_iw.2 he_iw_not_U₂ hα_not_ui hα_not_w
    have huncol_χ₃ : (G.uncolored χ₃).card + 1 = (G.uncolored st.χ).card := by
      rw [update_some_card_uncolored hm_iw.1 hnone_iw α, huncol_χ₂]
    have hcc_χ₃ : ∀ γ, G.colorCount χ₃ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := fun γ => by
      rw [update_some_colorCount hm_iw.1 hnone_iw α γ, hcc_χ₂ γ]
    obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
      fans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
    have hfans₂_valid : ∀ q' ∈ fans₂,
        G.IsUAvoiding κ χ₃ U₂ q'.2 ∧ IsVizingFanOfUEdge q'.2 q'.1 ∧
        q'.1 ∈ uEdgesOfColor U₂ α ∧ q'.1 ∈ processed ++ [e_i] := by
      intro q' hq'
      have hq'_mem : q' ∈ st.fans := List.mem_of_mem_filter hq'
      have hq'_ne : q' ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq').2
      obtain ⟨hq'_avoid, hq'_edge, hq'_col, hq'_proc⟩ := hinv.fans_valid q' hq'_mem
      have hdisj : q'.2.VertexDisjoint F_j := hinv.fans_disj q' hq'_mem (e_j, F_j) hmem_j hq'_ne
      obtain ⟨hne_ej, hne_ei⟩ := hq'_uEdges q' hq'
      have hagree : ∀ e ∈ G.edges, (∃ x ∈ q'.2.vertices, x ∈ G.ends e) → χ₃ e = st.χ e := by
        intro e he ⟨x, hxq', hxe⟩
        have he_ne_iw : e ≠ e_iw := by
          intro heq; subst heq
          rw [hm_iw.2, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact hu_not q' hq'_mem (hF_i_edge.1 ▸ hxq')
          · exact hdisj w hxq' hw_in
        rw [show χ₃ e = χ₂ e from Function.update_of_ne he_ne_iw _ _]
        exact hχ₂_agree q' hq' e he ⟨x, hxq', hxe⟩
      refine ⟨isUAvoiding_of_agree hq'_avoid hagree (fun l _ c hc => by
          obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
          exact mem_assignedColors.mpr
            ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
        hq'_edge, ?_, List.mem_append_left _ hq'_proc⟩
      rw [mem_uEdgesOfColor] at hq'_col ⊢
      exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
        Finset.mem_erase.mpr ⟨by simp [hne_ei], hq'_col.1⟩⟩, hq'_col.2⟩
    have hstep_eff : PruneStepEffect G α st st' :=
      Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₃, by simp [st', U₂, U₁]⟩⟩
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => absurd h hβα]
    refine ⟨⟨hχ₃, hU₂_sep₃, hrem_U₂,
      fun e he => by
        rw [hU₂_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
        exact hinv.uEdges_sub he.2.2,
      hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover,
      by show (G.uncolored χ₃).card ≤ (G.uncolored χ₀).card; have := hinv.uncol_le; omega,
      fun γ => by
        show G.colorCount χ₃ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₃).card)
        have h1 := hinv.colorCount_le γ
        have h2 := hcc_χ₃ γ
        have h3 := hinv.uncol_le
        split_ifs at h2 <;> omega,
      by
        show 3 * (uFans U₀).card + (uEdges U₀).card ≤
          3 * ((uFans U₂).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₃).card)) + (uEdges U₂).card
        exact pot_le_of_step hinv.uncol_le hinv.pot_le
          ⟨hcard_edges.1, Or.inl ⟨huncol_χ₃, by simp [U₂, U₁]⟩⟩,
      hcost_le⟩, hstep_eff⟩


end EdgeGraph

end Vizing
