module

public import Vizing.MultiConstruct.PrunePre

/-!
# Loop invariant and per-case proofs for multigraph `Prune-Vizing-Fans` (Appendix A.3, Section 7.1)

This file proves Cases 1, 2, and 3 of the main fan-building loop (`multiPruneStep`) of multigraph
`Prune-Vizing-Fans` (`vizing-for-multi.tex`, lines 133–140; `build-ufans.tex`, lines 44–109):

* `MultiPruneInv`: the inductive invariant maintained after scanning `processed` of `pre.par`.
* `MultiPruneStepEffect`: the exact per-step effect of `multiPruneStep` (Lemma 7.3).
* `multiPruneStep_case1`, `multiPruneStep_case2`, `multiPruneStep_case3`: invariant preservation,
  Lemma 7.3 effect, and `≤ 18 · Δ` step count per iteration using Lemma A.6 (`lemma_A_6`) and
  parent-chain rotation (`rotateMultiFan`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Loop invariant maintained by the main loop of multigraph `Prune-Vizing-Fans` after scanning
`processed` (with `remaining` left) from the post-Step-0 state `(χ₀, U₀)`. -/
structure MultiPruneInv [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ μ α : ℕ) (χ₀ : E → Option ℕ) (U₀ : Finset (UComponent V E))
    (processed remaining : List (UEdge V E)) (st : MultiPruneState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  sep : G.IsSeparable κ st.χ st.U
  rem_mem : ∀ e ∈ remaining, UComponent.edge e ∈ st.U
  uEdges_sub : uEdges st.U ⊆ uEdges U₀
  fans_nodup : (st.fans.map Prod.fst).Nodup
  fans_valid : ∀ p ∈ st.fans,
    G.IsMultiUAvoiding κ μ st.χ st.U p.2 ∧ IsMultiVizingFanOfUEdge p.2 p.1 ∧
    p.1 ∈ uEdgesOfColor st.U α ∧ p.1 ∈ processed
  fans_disj : ∀ p₁ ∈ st.fans, ∀ p₂ ∈ st.fans, p₁ ≠ p₂ → p₁.2.VertexDisjoint p₂.2
  fans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor st.U α → ∃ F, (e, F) ∈ st.fans
  uncol_le : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount st.χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored st.χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans st.U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored st.χ).card)) +
      (uEdges st.U).card
  steps_le : st.steps ≤ 18 * G.maxDeg * processed.length

/-- Per-step effect of `multiPruneStep` (Lemma 7.3). -/
def MultiPruneStepEffect [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (α : ℕ)
    (st st' : MultiPruneState V E) : Prop :=
  (st'.χ = st.χ ∧ st'.U = st.U) ∨
  ((uEdges st'.U).card + 2 = (uEdges st.U).card ∧
   (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
   (((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧ uFans st'.U = uFans st.U) ∨
    ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
     (uFans st'.U).card = (uFans st.U).card + 1)))

/-! ### Common list, separability, and potential helpers -/

private theorem multiFans_filter_props [DecidableEq V] [DecidableEq E]
    {fans : List (UEdge V E × MultiVizingFan V E)} {processed : List (UEdge V E)}
    {U U' : Finset (UComponent V E)} {α : ℕ} {e_i e_j : UEdge V E} {F_j : MultiVizingFan V E}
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

private theorem isSeparable_rotateMultiFan_erase [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : MultiVizingFan V E} (hFA : G.IsMultiUAvoiding κ μ χ U F)
    (hFe : IsMultiVizingFanOfUEdge F e) {i : ℕ} (hi : i < F.leaves.length) :
    G.IsSeparable κ (rotateMultiFan χ F i) (U.erase (.edge e)) := by
  have hdam := (G.lemma_A_6 hχ hU heU hFA hFe).1 i hi
  have hsep := (hU.subset (Finset.erase_subset (.edge e) U)).sdiff_damagedSet
    (χ' := rotateMultiFan χ F i)
  rw [hdam, Finset.sdiff_empty] at hsep
  exact hsep

private theorem pot_le_of_step {f₀ e₀ f₁ e₁ f₂ e₂ c₀ c₁ c₂ : ℕ}
    (hc1 : c₁ ≤ c₀)
    (hpot1 : 3 * f₀ + e₀ ≤ 3 * (f₁ + 2 * (c₀ - c₁)) + e₁)
    (hstep : e₂ + 2 = e₁ ∧
      ((c₂ + 1 = c₁ ∧ f₂ = f₁) ∨ (c₂ = c₁ ∧ f₂ = f₁ + 1))) :
    3 * f₀ + e₀ ≤ 3 * (f₂ + 2 * (c₀ - c₂)) + e₂ := by
  rcases hstep with ⟨he, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩ <;> omega

private theorem parentChain_length_le_maxDeg [Fintype V] [DecidableEq V]
    {G : EdgeGraph V E} {κ μ : ℕ} {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) {i : ℕ} (hi : i < F.leaves.length) :
    (F.parentChain i).length ≤ G.maxDeg := by
  have h1 := F.parentChain_length_le (fun r hr hpos => hF.parent_lt hr hpos) hi
  have h2 := hF.length_le_maxDeg
  omega

/-! ### Per-case proofs for `multiPruneStep` -/

/-- Case 1 of `multiPruneStep`: `u_i` is a leaf of some `(e_j, F_j) ∈ st.fans`. -/
theorem multiPruneStep_case1 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPruneState V E}
    {e_i e_j : UEdge V E} {F_j : MultiVizingFan V E} {fanSteps : ℕ}
    (hinv : MultiPruneInv G κ μ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 8 * G.maxDeg)
    (hmem_j : (e_j, F_j) ∈ st.fans) (hu_in : e_i.center ∈ F_j.vertices) :
    let q := F_j.leafVertices.idxOf e_i.center
    ∃ hq : q < F_j.leaves.length,
      let χ₁ := rotateMultiFan st.χ F_j q
      let χ₂ := Function.update χ₁ F_j.leaves[q].edge (some α)
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
      let cost := fanSteps + 1 + (F_j.parentChain q).length + 1 + (F_j.leaves.length + 1) + 2
      let st' : MultiPruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
      MultiPruneInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧
      MultiPruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ st.χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have hu_ne : e_i.center ≠ e_j.center :=
    hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_i.trans hcol_j.symm) he_ne
  have hu_leaf : e_i.center ∈ F_j.leafVertices := by
    rw [MultiVizingFan.vertices, List.mem_cons] at hu_in
    exact hu_in.resolve_left (by rw [hF_j_edge.1]; exact hu_ne)
  set q := F_j.leafVertices.idxOf e_i.center
  have hq_lv : q < F_j.leafVertices.length := List.idxOf_lt_length_of_mem hu_leaf
  have hq : q < F_j.leaves.length := by simpa [MultiVizingFan.leafVertices] using hq_lv
  have hleaf_v : F_j.leaves[q].vertex = e_i.center := by
    have hget : F_j.leafVertices[q]'hq_lv = e_i.center := List.getElem_idxOf hq_lv
    simpa [MultiVizingFan.leafVertices] using hget
  refine ⟨hq, ?_⟩
  set χ₁ := rotateMultiFan st.χ F_j q
  set e_jq := F_j.leaves[q].edge
  set χ₂ := Function.update χ₁ e_jq (some α)
  set U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
  set fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
  set cost := fanSteps + 1 + (F_j.parentChain q).length + 1 + (F_j.leaves.length + 1) + 2
  set st' : MultiPruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
  have hχ₁ : G.IsPartialColoring κ χ₁ :=
    hF_j_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hq
  have hm_jq := hF_j_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have hends_jq : G.ends e_jq = s(F_j.center, e_i.center) := by rw [hm_jq.2, hleaf_v]
  have hnone_jq : χ₁ e_jq = none := hF_j_avoid.1.rotateMultiFan_target_eq_none hq
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [hF_j_avoid.1.miss_rotateMultiFan_center hq, ← hcol_j, ← hF_j_edge.2.1]
    exact hF_j_avoid.1.prime_miss
  have hα_ui : α ∈ G.miss κ χ₁ e_i.center := by
    rw [← hleaf_v]
    apply hF_j_avoid.1.rotateMultiFan_miss_subset_leaf_eq hq
    rw [hleaf_v, ← hcol_i]
    exact he_i_valid.2.2.2
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_jq.1 hends_jq hα_uj hα_ui
  have hU₁_sep : G.IsSeparable κ χ₁ (st.U.erase (.edge e_j)) :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_j_U hF_j_avoid hF_j_edge hq
  have hU₂_sub_ej : U₂ ⊆ st.U.erase (.edge e_j) := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
      (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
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
  have hcard_edges := card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored st.χ).card := by
    rw [update_some_card_uncolored hm_jq.1 hnone_jq α,
      hF_j_avoid.1.rotateMultiFan_card_uncolored hq]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount hm_jq.1 hnone_jq α γ,
      hF_j_avoid.1.rotateMultiFan_colorCount hq γ]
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
    multiFans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
  have hfans₂_valid : ∀ p ∈ fans₂,
      G.IsMultiUAvoiding κ μ χ₂ U₂ p.2 ∧ IsMultiVizingFanOfUEdge p.2 p.1 ∧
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
      have he_not_ch : e ∉ F_j.parentChainEdges q := by
        intro hmem
        obtain ⟨r, _, hr, rfl⟩ := hF_j_avoid.1.mem_parentChainEdges_exists hq hmem
        have hml := (hF_j_avoid.1.leaf_edges_mem _ (List.getElem_mem hr)).2
        rw [hml, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hx_not_Fj (by simp [MultiVizingFan.vertices])
        · exact hx_not_Fj (by
            simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons,
              List.mem_map]
            exact Or.inr ⟨F_j.leaves[r], List.getElem_mem hr, rfl⟩)
      have he_ne_jq : e ≠ e_jq := by
        intro heq; subst heq
        rw [hm_jq.2, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hx_not_Fj (by simp [MultiVizingFan.vertices])
        · exact hx_not_Fj (by
            simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons,
              List.mem_map]
            exact Or.inr ⟨F_j.leaves[q], List.getElem_mem hq, rfl⟩)
      rw [show χ₂ e = χ₁ e from Function.update_of_ne he_ne_jq _ _]
      exact rotateChain_of_not_mem st.χ (F_j.parentChainEdges q) he_not_ch
    refine ⟨isMultiUAvoiding_of_agree hp_avoid hagree' (fun l _ c hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
      hp_edge, ?_, List.mem_append_left _ hp_proc⟩
    rw [mem_uEdgesOfColor] at hp_col ⊢
    exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
      Finset.mem_erase.mpr ⟨by simp [hne_ei], hp_col.1⟩⟩, hp_col.2⟩
  have hstep_eff : MultiPruneStepEffect G α st st' :=
    Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₂, by simp [st', U₂]⟩⟩
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  have hch_Fj : (F_j.parentChain q).length ≤ G.maxDeg := parentChain_length_le_maxDeg hF_j_avoid.1 hq
  have hΔ : 1 ≤ G.maxDeg := by omega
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
  · show st.steps + cost ≤ 18 * G.maxDeg * (processed ++ [e_i]).length
    have hsteps := hinv.steps_le
    simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
    omega

/-- Case 2 of `multiPruneStep`: `u_i` is not in `st.fans`, first leaf hit `w` equals `F_j.center`. -/
theorem multiPruneStep_case2 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPruneState V E}
    {e_i e_j : UEdge V E} {F_i F_j : MultiVizingFan V E} {p fanSteps : ℕ}
    (hinv : MultiPruneInv G κ μ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 8 * G.maxDeg)
    (hF_i_avoid : G.IsMultiUAvoiding κ μ st.χ st.U F_i) (hF_i_edge : IsMultiVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices)
    (hp : p < F_i.leaves.length) (hmem_j : (e_j, F_j) ∈ st.fans)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ q ∈ st.fans, (F_i.leaves[r]'(by omega)).vertex ∉ q.2.vertices)
    (hw_eq : F_i.leaves[p].vertex = F_j.center) :
    let χ₁ := rotateMultiFan st.χ F_i p
    let χ₂ := Function.update χ₁ F_i.leaves[p].edge (some α)
    let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
    let fans₂ := st.fans.filter (fun q => decide (q ≠ (e_j, F_j)))
    let cost := fanSteps + (p + 2) + (F_i.parentChain p).length + 1 + (F_j.leaves.length + 1) + 2
    let st' : MultiPruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
    MultiPruneInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧
    MultiPruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  set χ₁ := rotateMultiFan st.χ F_i p
  set e_iw := F_i.leaves[p].edge
  set χ₂ := Function.update χ₁ e_iw (some α)
  set U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
  set fans₂ := st.fans.filter (fun q => decide (q ≠ (e_j, F_j)))
  set cost := fanSteps + (p + 2) + (F_i.parentChain p).length + 1 + (F_j.leaves.length + 1) + 2
  set st' : MultiPruneState V E := ⟨χ₂, U₂, fans₂, st.steps + cost⟩
  have hχ₁ : G.IsPartialColoring κ χ₁ :=
    hF_i_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hp
  have hm_iw := hF_i_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hends_iw : G.ends e_iw = s(F_i.center, F_j.center) := by rw [hm_iw.2, hw_eq]
  have hnone_iw : χ₁ e_iw = none := hF_i_avoid.1.rotateMultiFan_target_eq_none hp
  have hα_ui : α ∈ G.miss κ χ₁ F_i.center := by
    rw [hF_i_avoid.1.miss_rotateMultiFan_center hp, ← hcol_i, ← hF_i_edge.2.1]
    exact hF_i_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [← hw_eq]
    apply hF_i_avoid.1.rotateMultiFan_miss_subset_leaf_eq hp
    rw [hw_eq, ← hcol_j, ← hF_j_edge.2.1]
    exact hF_j_avoid.1.prime_miss
  have hχ₂ : G.IsPartialColoring κ χ₂ := hχ₁.update_some hm_iw.1 hends_iw hα_ui hα_uj
  have hU₁_sep : G.IsSeparable κ χ₁ (st.U.erase (.edge e_i)) :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_i_U hF_i_avoid hF_i_edge hp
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
      have hg_ej : g ∈ st.U.erase (.edge e_j) :=
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)⟩
      exact hnot (mem_assignedColors.mpr ⟨g, hg_ej, hgc⟩)
  have hcard_edges := card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card + 1 = (G.uncolored st.χ).card := by
    rw [update_some_card_uncolored hm_iw.1 hnone_iw α,
      hF_i_avoid.1.rotateMultiFan_card_uncolored hp]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount hm_iw.1 hnone_iw α γ,
      hF_i_avoid.1.rotateMultiFan_colorCount hp γ]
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
    multiFans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
  have hfans₂_valid : ∀ q ∈ fans₂,
      G.IsMultiUAvoiding κ μ χ₂ U₂ q.2 ∧ IsMultiVizingFanOfUEdge q.2 q.1 ∧
      q.1 ∈ uEdgesOfColor U₂ α ∧ q.1 ∈ processed ++ [e_i] := by
    intro q hq
    have hq_mem : q ∈ st.fans := List.mem_of_mem_filter hq
    have hq_ne : q ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hq).2
    obtain ⟨hq_avoid, hq_edge, hq_col, hq_proc⟩ := hinv.fans_valid q hq_mem
    have hdisj : q.2.VertexDisjoint F_j := hinv.fans_disj q hq_mem (e_j, F_j) hmem_j hq_ne
    have hne_ej : q.1 ≠ e_j := by
      intro hqeq
      have huniq : q = (e_j, F_j) := by
        obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hq_mem
        obtain ⟨i₂, hi₂, heq2⟩ := List.getElem_of_mem hmem_j
        have hinj := List.nodup_iff_injective_getElem.mp hinv.fans_nodup
        have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
          (by simpa [heq2] using hqeq)
        have hidx : i₁ = i₂ := by simpa using congrArg Fin.val hfin
        subst hidx; exact heq2
      exact hq_ne huniq
    have hne_ei : q.1 ≠ e_i := fun h => he_i_not_proc (h ▸ hq_proc)
    have hagree' : ∀ e ∈ G.edges, (∃ x ∈ q.2.vertices, x ∈ G.ends e) → χ₂ e = st.χ e := by
      intro e _ ⟨x, hxq, hxe⟩
      have hx_ne_ui : x ≠ F_i.center := fun h =>
        hu_not q hq_mem (by rw [← hF_i_edge.1, ← h]; exact hxq)
      have hx_ne_pref : ∀ (r : ℕ) (hr : r ≤ p), x ≠ (F_i.leaves[r]'(by omega)).vertex := by
        intro r hr heq
        by_cases hlt : r < p
        · exact hprev r hlt q hq_mem (heq ▸ hxq)
        · have hreq : r = p := by omega
          subst hreq; rw [hw_eq] at heq
          exact hdisj x hxq (heq ▸ by simp [MultiVizingFan.vertices])
      have he_ne_iw : e ≠ e_iw := by
        intro heq; subst heq
        rw [hm_iw.2, Sym2.mem_iff] at hxe
        rcases hxe with rfl | rfl
        · exact hx_ne_ui rfl
        · exact hx_ne_pref p (le_refl p) rfl
      rw [show χ₂ e = χ₁ e from Function.update_of_ne he_ne_iw _ _]
      exact hF_i_avoid.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hp hxe hx_ne_ui hx_ne_pref
    refine ⟨isMultiUAvoiding_of_agree hq_avoid hagree' (fun l _ c hc => by
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
      hq_edge, ?_, List.mem_append_left _ hq_proc⟩
    rw [mem_uEdgesOfColor] at hq_col ⊢
    exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
      Finset.mem_erase.mpr ⟨by simp [hne_ei], hq_col.1⟩⟩, hq_col.2⟩
  have hstep_eff : MultiPruneStepEffect G α st st' :=
    Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₂, by simp [st', U₂]⟩⟩
  have hlen_Fi : F_i.leaves.length ≤ G.maxDeg := hF_i_avoid.1.length_le_maxDeg
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  have hch_Fi : (F_i.parentChain p).length ≤ G.maxDeg := parentChain_length_le_maxDeg hF_i_avoid.1 hp
  have hΔ : 1 ≤ G.maxDeg := by omega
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
  · show st.steps + cost ≤ 18 * G.maxDeg * (processed ++ [e_i]).length
    have hsteps := hinv.steps_le
    simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
    omega

/-- Case 3 of `multiPruneStep`: `u_i` is not in `st.fans`, first leaf hit `w` is a leaf of `F_j`.

Departure from the paper: in Case 3 (`build-ufans.tex:55`), picking an arbitrary
`β ∈ miss_χ(w) \ C_U(w)` can yield `β = α`, violating Definition 5.1 (`β ≠ α`). When `β = α`,
`multiPruneStep` instead colors `(u_i, w) ← α`, extending `χ` by one edge while preserving
separability and the potential. See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3". -/
theorem multiPruneStep_case3 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPruneState V E}
    {e_i e_j : UEdge V E} {F_i F_j : MultiVizingFan V E} {p fanSteps : ℕ}
    (hinv : MultiPruneInv G κ μ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α) (hfanSteps : fanSteps ≤ 8 * G.maxDeg)
    (hF_i_avoid : G.IsMultiUAvoiding κ μ st.χ st.U F_i) (hF_i_edge : IsMultiVizingFanOfUEdge F_i e_i)
    (hu_not : ∀ q ∈ st.fans, e_i.center ∉ q.2.vertices)
    (hp : p < F_i.leaves.length) (hmem_j : (e_j, F_j) ∈ st.fans)
    (hw_in : F_i.leaves[p].vertex ∈ F_j.vertices)
    (hprev : ∀ (r : ℕ) (hr : r < p), ∀ q ∈ st.fans, (F_i.leaves[r]'(by omega)).vertex ∉ q.2.vertices)
    (hw_ne : F_i.leaves[p].vertex ≠ F_j.center) :
    let w := F_i.leaves[p].vertex
    let e_iw := F_i.leaves[p].edge
    let q := F_j.leafVertices.idxOf w
    ∃ hq : q < F_j.leaves.length,
      let e_jw := F_j.leaves[q].edge
      let χ₁ := rotateMultiFan st.χ F_i p
      let χ₂ := rotateMultiFan χ₁ F_j q
      let U₂ := (st.U.erase (.edge e_i)).erase (.edge e_j)
      let fans₂ := st.fans.filter (fun p => decide (p ≠ (e_j, F_j)))
      let β := singleOfMultiOracle clrs χ₂ U₂ w
      let cost := fanSteps + (p + 2) + (F_i.parentChain p).length +
        (F_j.parentChain q).length + 2 + 1 + 1 + (F_j.leaves.length + 1)
      let st' : MultiPruneState V E :=
        if β ≠ α then
          ⟨χ₂, insert (.fan ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩) U₂, fans₂, st.steps + cost⟩
        else
          ⟨Function.update χ₂ e_iw (some α), U₂, fans₂, st.steps + cost⟩
      MultiPruneInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem st' ∧
      MultiPruneStepEffect G α st st' := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  obtain ⟨hF_j_avoid, hF_j_edge, he_j_col, he_j_proc⟩ := hinv.fans_valid (e_j, F_j) hmem_j
  have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
  have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
  have hμ_pos : 1 ≤ μ := hF_i_avoid.1.mu_pos
  have hmc : G.IsMissingColorOracle κ (singleOfMultiOracle clrs) :=
    isMissingColorOracle_singleOfMultiOracle hclrs hμ_pos
  set w := F_i.leaves[p].vertex
  set e_iw := F_i.leaves[p].edge
  have hw_leaf : w ∈ F_j.leafVertices := by
    rw [MultiVizingFan.vertices, List.mem_cons] at hw_in
    exact hw_in.resolve_left hw_ne
  set q := F_j.leafVertices.idxOf w
  have hq_lv : q < F_j.leafVertices.length := List.idxOf_lt_length_of_mem hw_leaf
  have hq : q < F_j.leaves.length := by simpa [MultiVizingFan.leafVertices] using hq_lv
  have hleaf_v : F_j.leaves[q].vertex = w := by
    have hget : F_j.leafVertices[q]'hq_lv = w := List.getElem_idxOf hq_lv
    simpa [MultiVizingFan.leafVertices] using hget
  refine ⟨hq, ?_⟩
  set e_jw := F_j.leaves[q].edge
  set χ₁ := rotateMultiFan st.χ F_i p
  set χ₂ := rotateMultiFan χ₁ F_j q
  set U₁ := st.U.erase (.edge e_i)
  set U₂ := U₁.erase (.edge e_j)
  set fans₂ := st.fans.filter (fun r => decide (r ≠ (e_j, F_j)))
  set β := singleOfMultiOracle clrs χ₂ U₂ w
  set cost := fanSteps + (p + 2) + (F_i.parentChain p).length +
    (F_j.parentChain q).length + 2 + 1 + 1 + (F_j.leaves.length + 1)
  have hχ₁ : G.IsPartialColoring κ χ₁ :=
    hF_i_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hp
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_i_U hF_i_avoid hF_i_edge hp
  have hFi_not_Fj : F_i.center ∉ F_j.vertices := by
    rw [hF_i_edge.1]; exact hu_not (e_j, F_j) hmem_j
  have hFj_after : G.IsMultiUAvoiding κ μ χ₁ U₁ F_j :=
    isMultiUAvoiding_after_prefix_rotate hF_i_avoid.1 hF_j_avoid hp hFi_not_Fj
      (fun r hr => hprev r hr (e_j, F_j) hmem_j) hw_ne e_i
  have he_j_U₁ : UComponent.edge e_j ∈ U₁ :=
    Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  have hχ₂ : G.IsPartialColoring κ χ₂ := hFj_after.1.rotateMultiFan_isPartialColoring hχ₁ hq
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ :=
    isSeparable_rotateMultiFan_erase hχ₁ hU₁_sep he_j_U₁ hFj_after hF_j_edge hq
  have hm_iw := hF_i_avoid.1.leaf_edges_mem F_i.leaves[p] (List.getElem_mem hp)
  have hm_jw := hF_j_avoid.1.leaf_edges_mem F_j.leaves[q] (List.getElem_mem hq)
  have hends_iw : G.ends e_iw = s(w, F_i.center) := by rw [hm_iw.2, Sym2.eq_swap]
  have hends_jw : G.ends e_jw = s(w, F_j.center) := by rw [hm_jw.2, hleaf_v, Sym2.eq_swap]
  have hnone_iw1 : χ₁ e_iw = none := hF_i_avoid.1.rotateMultiFan_target_eq_none hp
  have heiw_not_Fj : F_j.center ∉ G.ends e_iw := by
    rw [hm_iw.2, Sym2.mem_iff]; push Not
    exact ⟨fun h => hFi_not_Fj (h ▸ by simp [MultiVizingFan.vertices]), hw_ne.symm⟩
  have hnone_iw2 : χ₂ e_iw = none := by
    dsimp only [χ₂]
    rw [hFj_after.1.rotateMultiFan_eq_of_center_not_mem hq heiw_not_Fj, hnone_iw1]
  have hnone_jw2 : χ₂ e_jw = none := hFj_after.1.rotateMultiFan_target_eq_none hq
  have hα_ui : α ∈ G.miss κ χ₂ F_i.center := by
    have hmiss2 : G.miss κ χ₂ F_i.center = G.miss κ χ₁ F_i.center := by
      apply hFj_after.1.rotateMultiFan_miss_eq_of_not_mem_prefix hq
      · intro h; exact hFi_not_Fj (h ▸ by simp [MultiVizingFan.vertices])
      · intro r hr h
        exact hFi_not_Fj (h ▸ by
          simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons,
            List.mem_map]
          exact Or.inr ⟨F_j.leaves[r]'(by omega), List.getElem_mem (by omega), rfl⟩)
    rw [hmiss2, hF_i_avoid.1.miss_rotateMultiFan_center hp, ← hcol_i, ← hF_i_edge.2.1]
    exact hF_i_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₂ F_j.center := by
    rw [hFj_after.1.miss_rotateMultiFan_center hq, ← hcol_j, ← hF_j_edge.2.1]
    exact hFj_after.1.prime_miss
  have hβ_spec := Finset.mem_sdiff.mp (hmc χ₂ U₂ w hχ₂ hU₂_sep)
  have hcard_edges := card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne
  have huncol_χ₂ : (G.uncolored χ₂).card = (G.uncolored st.χ).card := by
    rw [hFj_after.1.rotateMultiFan_card_uncolored hq,
      hF_i_avoid.1.rotateMultiFan_card_uncolored hp]
  have hcc_χ₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount st.χ γ := by
    intro γ
    rw [hFj_after.1.rotateMultiFan_colorCount hq γ,
      hF_i_avoid.1.rotateMultiFan_colorCount hp γ]
  have heiw_not_U₂ : ∀ g ∈ U₂, e_iw ∉ g.edges := fun g hg =>
    hF_i_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hF_i_edge hp
      (Finset.mem_of_mem_erase hg)
  have hejw_not_U₂ : ∀ g ∈ U₂, e_jw ∉ g.edges := fun g hg =>
    hFj_after.1.leafEdge_not_mem_other_uComponent hU₁_sep he_j_U₁ hF_j_edge hq hg
  have hα_not_ui : α ∉ assignedColors U₂ F_i.center := fun hc => by
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
    rw [hcol_i, ← hF_i_edge.1] at hnot
    exact hnot (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
  have hα_not_uj : α ∉ assignedColors U₂ F_j.center := fun hc => by
    obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
    rw [hcol_j, ← hF_j_edge.1] at hnot
    have hg_ej : g ∈ st.U.erase (.edge e_j) :=
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
        Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)⟩
    exact hnot (mem_assignedColors.mpr ⟨g, hg_ej, hgc⟩)
  have hrem_U₂ : ∀ e ∈ rem, UComponent.edge e ∈ U₂ := by
    intro e he
    have hrem_nodup := (List.nodup_append.mp hnodup).2.1
    have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
    have hne_j : e ≠ e_j := fun h =>
      (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
    exact Finset.mem_erase.mpr ⟨by simp [hne_j],
      Finset.mem_erase.mpr ⟨by simp [hne_i], hinv.rem_mem e (List.mem_cons_of_mem _ he)⟩⟩
  have hU₂_edges_eq : uEdges U₂ = ((uEdges st.U).erase e_i).erase e_j := by simp [U₂, U₁]
  have hagree_other : ∀ r ∈ fans₂, ∀ e ∈ G.edges,
      (∃ x ∈ r.2.vertices, x ∈ G.ends e) → χ₂ e = st.χ e := by
    intro r hr e _ ⟨x, hxr, hxe⟩
    have hr_mem : r ∈ st.fans := List.mem_of_mem_filter hr
    have hr_ne : r ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hr).2
    have hdisj : r.2.VertexDisjoint F_j := hinv.fans_disj r hr_mem (e_j, F_j) hmem_j hr_ne
    have hx_not_Fj : x ∉ F_j.vertices := hdisj x hxr
    have he_not_chj : e ∉ F_j.parentChainEdges q := by
      intro hmem
      obtain ⟨idx, _, hidx, rfl⟩ := hFj_after.1.mem_parentChainEdges_exists hq hmem
      have hml := (hFj_after.1.leaf_edges_mem _ (List.getElem_mem hidx)).2
      rw [hml, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hx_not_Fj (by simp [MultiVizingFan.vertices])
      · exact hx_not_Fj (by
          simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons,
            List.mem_map]
          exact Or.inr ⟨F_j.leaves[idx], List.getElem_mem hidx, rfl⟩)
    rw [show χ₂ e = χ₁ e from rotateChain_of_not_mem χ₁ (F_j.parentChainEdges q) he_not_chj]
    have hx_ne_ui : x ≠ F_i.center := fun h =>
      hu_not r hr_mem (by rw [← hF_i_edge.1, ← h]; exact hxr)
    have hx_ne_pref : ∀ (k : ℕ) (hk : k ≤ p), x ≠ (F_i.leaves[k]'(by omega)).vertex := by
      intro k hk heq
      by_cases hlt : k < p
      · exact hprev k hlt r hr_mem (heq ▸ hxr)
      · have hkeq : k = p := by omega
        subst hkeq; exact hx_not_Fj (heq ▸ hw_in)
    exact hF_i_avoid.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hp hxe hx_ne_ui hx_ne_pref
  have hother_ne : ∀ r ∈ fans₂, r.1 ≠ e_j ∧ r.1 ≠ e_i := by
    intro r hr
    have hr_mem : r ∈ st.fans := List.mem_of_mem_filter hr
    have hr_ne : r ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hr).2
    have hr_proc := (hinv.fans_valid r hr_mem).2.2.2
    refine ⟨?_, fun h => he_i_not_proc (h ▸ hr_proc)⟩
    intro hreq
    obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem hr_mem
    obtain ⟨i₂, hi₂, heq2⟩ := List.getElem_of_mem hmem_j
    have hinj := List.nodup_iff_injective_getElem.mp hinv.fans_nodup
    have hfin := hinj (a₁ := ⟨i₁, by simpa using hi₁⟩) (a₂ := ⟨i₂, by simpa using hi₂⟩)
      (by simpa [heq2] using hreq)
    have hidx : i₁ = i₂ := by simpa using congrArg Fin.val hfin
    subst hidx; exact hr_ne heq2
  have hlen_Fi : F_i.leaves.length ≤ G.maxDeg := hF_i_avoid.1.length_le_maxDeg
  have hlen_Fj : F_j.leaves.length ≤ G.maxDeg := hF_j_avoid.1.length_le_maxDeg
  have hch_Fi : (F_i.parentChain p).length ≤ G.maxDeg := parentChain_length_le_maxDeg hF_i_avoid.1 hp
  have hch_Fj : (F_j.parentChain q).length ≤ G.maxDeg := parentChain_length_le_maxDeg hFj_after.1 hq
  have hΔ : 1 ≤ G.maxDeg := by omega
  dsimp only
  by_cases hβα : β ≠ α
  · -- Subcase 3a (`β ≠ α`): insert u-fan `f = ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩`.
    rw [ite_eq_left_iff.mpr fun h => absurd hβα h]
    set f : UFan V E := ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩
    set U₃ := insert (.fan f) U₂
    have hw_ne_ui : w ≠ F_i.center := fun h =>
      hF_i_avoid.1.center_not_mem (h ▸ List.mem_map.mpr ⟨F_i.leaves[p], List.getElem_mem hp, rfl⟩)
    have hui_ne_uj : F_i.center ≠ F_j.center := fun h =>
      hFi_not_Fj (h ▸ by simp [MultiVizingFan.vertices])
    have hf_valid : G.IsUFan κ χ₂ f :=
      ⟨hw_ne_ui, hw_ne, hui_ne_uj, hβα, hm_iw.1, hends_iw, hnone_iw2, hm_jw.1, hends_jw, hnone_jw2,
       hβ_spec.1, hα_ui, hα_uj⟩
    have hU₃_sep : G.IsSeparable κ χ₂ U₃ :=
      isSeparable_insert_fan hU₂_sep hf_valid heiw_not_U₂ hejw_not_U₂ hβ_spec.2 hα_not_ui hα_not_uj
    have hf_not_U₂ : f ∉ uFans U₂ := fun hf_in =>
      heiw_not_U₂ (.fan f) (mem_uFans.mp hf_in) (by simp [UComponent.edges, UFan.edges, f])
    have hcard_uFans : (uFans U₃).card = (uFans st.U).card + 1 := by
      rw [uFans_insert_fan, Finset.card_insert_of_notMem hf_not_U₂]
      simp [U₂, U₁]
    have hU₃_edges_eq : uEdges U₃ = ((uEdges st.U).erase e_i).erase e_j := by
      simp [U₃, U₂, U₁]
    obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
      multiFans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₃_edges_eq
    have hfans₂_valid : ∀ r ∈ fans₂,
        G.IsMultiUAvoiding κ μ χ₂ U₃ r.2 ∧ IsMultiVizingFanOfUEdge r.2 r.1 ∧
        r.1 ∈ uEdgesOfColor U₃ α ∧ r.1 ∈ processed ++ [e_i] := by
      intro r hr
      have hr_mem : r ∈ st.fans := List.mem_of_mem_filter hr
      have hr_ne : r ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hr).2
      obtain ⟨hr_avoid, hr_edge, hr_col, hr_proc⟩ := hinv.fans_valid r hr_mem
      have hdisj : r.2.VertexDisjoint F_j := hinv.fans_disj r hr_mem (e_j, F_j) hmem_j hr_ne
      obtain ⟨hne_ej, hne_ei⟩ := hother_ne r hr
      refine ⟨isMultiUAvoiding_of_agree hr_avoid (hagree_other r hr) (fun l hl c hc => ?_),
        hr_edge, ?_, List.mem_append_left _ hr_proc⟩
      · obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        rw [Finset.mem_insert] at hg
        rcases hg with rfl | hg
        · have hl_vert : l.vertex ∈ r.2.vertices := by
            simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons,
              List.mem_map]
            exact Or.inr ⟨l, hl, rfl⟩
          have hne_w : l.vertex ≠ w := fun h => hdisj l.vertex hl_vert (h ▸ hw_in)
          have hne_ui : l.vertex ≠ F_i.center := fun h =>
            hu_not r hr_mem (by rw [← hF_i_edge.1, ← h]; exact hl_vert)
          have hne_uj : l.vertex ≠ F_j.center := fun h =>
            hdisj l.vertex hl_vert (h ▸ by simp [MultiVizingFan.vertices])
          simp [UComponent.colorAt, UFan.colorAt, f, hne_w, hne_ui, hne_uj] at hgc
        · exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩
      · rw [mem_uEdgesOfColor] at hr_col ⊢
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hr_col.1⟩⟩), hr_col.2⟩
    have hcard_edges3 : (uEdges U₃).card + 2 = (uEdges st.U).card ∧
        (uEdgesOfColor U₃ α).card + 2 = (uEdgesOfColor st.U α).card := by
      simpa [U₃, U₂, U₁] using hcard_edges
    refine ⟨⟨hχ₂, hU₃_sep, fun e he => Finset.mem_insert_of_mem (hrem_U₂ e he), ?_,
      hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover, ?_, ?_, ?_, ?_⟩,
      Or.inr ⟨hcard_edges3.1, hcard_edges3.2, Or.inr ⟨huncol_χ₂, hcard_uFans⟩⟩⟩
    · intro e he
      rw [hU₃_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
      exact hinv.uEdges_sub he.2.2
    · show (G.uncolored χ₂).card ≤ (G.uncolored χ₀).card
      rw [huncol_χ₂]; exact hinv.uncol_le
    · intro γ
      show G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
      rw [hcc_χ₂ γ, huncol_χ₂]; exact hinv.colorCount_le γ
    · show 3 * (uFans U₀).card + (uEdges U₀).card ≤
        3 * ((uFans U₃).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₂).card)) + (uEdges U₃).card
      exact pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_edges3.1, Or.inr ⟨huncol_χ₂, hcard_uFans⟩⟩
    · show st.steps + cost ≤ 18 * G.maxDeg * (processed ++ [e_i]).length
      have hsteps := hinv.steps_le
      simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
      omega
  · -- Subcase 3b (`β = α`): color `e_iw ← α`.
    rw [ite_eq_right_iff.mpr fun h => absurd h hβα]
    push Not at hβα
    set χ₃ := Function.update χ₂ e_iw (some α)
    have hα_w : α ∈ G.miss κ χ₂ w := hβα ▸ hβ_spec.1
    have hα_not_w : α ∉ assignedColors U₂ w := hβα ▸ hβ_spec.2
    have hχ₃ : G.IsPartialColoring κ χ₃ := hχ₂.update_some hm_iw.1 hends_iw hα_w hα_ui
    have hU₂_sep₃ : G.IsSeparable κ χ₃ U₂ :=
      isSeparable_update_some hU₂_sep hends_iw heiw_not_U₂ hα_not_w hα_not_ui
    have huncol_χ₃ : (G.uncolored χ₃).card + 1 = (G.uncolored st.χ).card := by
      rw [update_some_card_uncolored hm_iw.1 hnone_iw2 α, huncol_χ₂]
    have hcc_χ₃ : ∀ γ, G.colorCount χ₃ γ = G.colorCount st.χ γ + if γ = α then 1 else 0 := by
      intro γ
      rw [update_some_colorCount hm_iw.1 hnone_iw2 α γ, hcc_χ₂ γ]
    obtain ⟨hfans₂_nodup, hfans₂_disj, hfans₂_cover⟩ :=
      multiFans_filter_props hinv.fans_nodup hinv.fans_disj hinv.fans_cover hU₂_edges_eq
    have hfans₂_valid : ∀ r ∈ fans₂,
        G.IsMultiUAvoiding κ μ χ₃ U₂ r.2 ∧ IsMultiVizingFanOfUEdge r.2 r.1 ∧
        r.1 ∈ uEdgesOfColor U₂ α ∧ r.1 ∈ processed ++ [e_i] := by
      intro r hr
      have hr_mem : r ∈ st.fans := List.mem_of_mem_filter hr
      have hr_ne : r ≠ (e_j, F_j) := by simpa using (List.mem_filter.mp hr).2
      obtain ⟨hr_avoid, hr_edge, hr_col, hr_proc⟩ := hinv.fans_valid r hr_mem
      have hdisj : r.2.VertexDisjoint F_j := hinv.fans_disj r hr_mem (e_j, F_j) hmem_j hr_ne
      obtain ⟨hne_ej, hne_ei⟩ := hother_ne r hr
      have hagree3 : ∀ e ∈ G.edges, (∃ x ∈ r.2.vertices, x ∈ G.ends e) → χ₃ e = st.χ e := by
        intro e he ⟨x, hxr, hxe⟩
        have he_ne_iw : e ≠ e_iw := by
          intro heq; subst heq
          rw [hm_iw.2, Sym2.mem_iff] at hxe
          rcases hxe with rfl | rfl
          · exact hu_not r hr_mem (by rw [← hF_i_edge.1]; exact hxr)
          · exact hdisj w hxr hw_in
        rw [show χ₃ e = χ₂ e from Function.update_of_ne he_ne_iw _ _]
        exact hagree_other r hr e he ⟨x, hxr, hxe⟩
      refine ⟨isMultiUAvoiding_of_agree hr_avoid hagree3 (fun l _ c hc => by
          obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
          exact mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg), hgc⟩),
        hr_edge, ?_, List.mem_append_left _ hr_proc⟩
      rw [mem_uEdgesOfColor] at hr_col ⊢
      exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
        Finset.mem_erase.mpr ⟨by simp [hne_ei], hr_col.1⟩⟩, hr_col.2⟩
    refine ⟨⟨hχ₃, hU₂_sep₃, hrem_U₂, ?_, hfans₂_nodup, hfans₂_valid, hfans₂_disj, hfans₂_cover,
      ?_, ?_, ?_, ?_⟩,
      Or.inr ⟨hcard_edges.1, hcard_edges.2, Or.inl ⟨huncol_χ₃, by simp [U₂, U₁]⟩⟩⟩
    · intro e he
      rw [hU₂_edges_eq, Finset.mem_erase, Finset.mem_erase] at he
      exact hinv.uEdges_sub he.2.2
    · show (G.uncolored χ₃).card ≤ (G.uncolored χ₀).card
      have := hinv.uncol_le; omega
    · intro γ
      show G.colorCount χ₃ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₃).card)
      have h1 := hinv.colorCount_le γ
      have h2 := hcc_χ₃ γ
      have h3 := hinv.uncol_le
      split_ifs at h2 <;> omega
    · show 3 * (uFans U₀).card + (uEdges U₀).card ≤
        3 * ((uFans U₂).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₃).card)) + (uEdges U₂).card
      exact pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_edges.1, Or.inl ⟨huncol_χ₃, by simp [U₂, U₁]⟩⟩
    · show st.steps + cost ≤ 18 * G.maxDeg * (processed ++ [e_i]).length
      have hsteps := hinv.steps_le
      simp only [cost, List.length_append, List.length_singleton, Nat.mul_succ]
      omega

end EdgeGraph

end Vizing
