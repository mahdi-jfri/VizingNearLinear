module

public import Vizing.MultiConstruct.UpdatePathInvDefs

/-!
# Preservation of invariants in Case 3 of multigraph `Update-Path` (Appendix A.3, Section 7.2)

This file proves `multiUpdatePathCase3_preserves`: calling `multiUpdatePathCase3` (used by both
Case 3 and the pre-maximal branch of multigraph `Update-Path`) preserves `MultiReduceInv` (hence
Strengthened Invariant 7.5), shrinks `st.ℱ` to a subset of `st.ℱ.erase F`, preserves `st.pref` on
remaining fans, decreases `(G.uncolored χ).card` by `1`, and bounds `colorCount` growth by `+1`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- Helper: if `pref` are pairwise edge-disjoint on `ℱ`, erasing `F` from `ℱ` subtracts
`(pref F).toFinset` from `ℱ.biUnion (fun G => (pref G).toFinset)`. -/
theorem multi_biUnion_erase_eq_sdiff [DecidableEq V] [DecidableEq E]
    {ℱ : Finset (MultiVizingFan V E)} {pref : MultiVizingFan V E → List E}
    (hdisj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Disjoint (pref F₁).toFinset (pref F₂).toFinset)
    {F : MultiVizingFan V E} (hF : F ∈ ℱ) :
    (ℱ.erase F).biUnion (fun G => (pref G).toFinset) =
      (ℱ.biUnion fun G => (pref G).toFinset) \ (pref F).toFinset := by
  ext e
  simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
  constructor
  · rintro ⟨G, ⟨hne, hG⟩, he⟩
    refine ⟨⟨G, hG, he⟩, ?_⟩
    exact Finset.disjoint_left.mp (hdisj G hG F hF hne) he
  · rintro ⟨⟨G, hG, he⟩, hnot⟩
    refine ⟨G, ⟨?_, hG⟩, he⟩
    intro heq; subst heq; exact hnot he

/-- `multiUpdatePathCase3` preserves `MultiReduceInv` (including Strengthened Invariant 7.5),
preserves `st.pref` on remaining fans, removes `F` (and at most one other fan `F'` containing `y`),
removes `e_F`, possibly `e_{F'}`, and at most one other u-component `g` from `U` (Lemma A.6),
and decreases `(G.uncolored χ).card` by `1`. -/
theorem multiUpdatePathCase3_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E} {F : MultiVizingFan V E}
    (hχ : G.IsPartialColoring κ st.χ)
    (h75 : MultiInvariant7_5 G κ μ α st)
    (hmatch : MultiFansMatchUEdges st.U α st.ℱ)
    (hnt : ∀ F' ∈ st.ℱ, ¬ F'.IsTrivial G κ st.χ)
    (hcenters : ∀ F₁ ∈ st.ℱ.erase F, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
      F₂.center ∉ walkVerticesFrom G F₁.center (st.pref F₁))
    (hpref_le : ∀ F' ∈ st.ℱ, (st.pref F').length ≤ st.L)
    (hFmem : F ∈ st.ℱ)
    (hmax : st.pref F = G.multiVizingPath κ st.χ F) :
    let res := multiUpdatePathCase3 G κ st F
    let st' := res.1
    MultiReduceInv G κ μ α st' ∧
    st'.ℱ ⊆ st.ℱ.erase F ∧
    st'.U ⊆ st.U ∧
    st'.L = st.L ∧
    st'.pref = st.pref ∧
    (G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
    (∀ γ, EdgeGraph.colorCount G st'.χ γ ≤ EdgeGraph.colorCount G st.χ γ + 1) ∧
    (∀ F₁ ∈ st.ℱ \ st'.ℱ, st'.removedAt F₁ = some st.L) ∧
    (∀ F₁ ∉ st.ℱ \ st'.ℱ, st'.removedAt F₁ = st.removedAt F₁) := by
  obtain ⟨eF, heF_prim, hFeF⟩ := hmatch.1 F hFmem
  have heF_U : UComponent.edge eF ∈ st.U := (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1
  have hFA : G.IsMultiUAvoiding κ μ st.χ st.U F := h75.uAvoiding F hFmem
  have hF : G.IsMultiVizingFan κ μ st.χ F := hFA.1
  have hF_nt : ¬ F.IsTrivial G κ st.χ := hnt F hFmem
  have hvspec := G.multiVizing_spec hχ hF
  have hA6 := G.lemma_A_6 hχ h75.isSeparable heF_U hFA hFeF
  obtain ⟨hP_spec, hP_ne, _, hc_Icc, hα_Icc⟩ := G.multiVizingPath_spec hχ hF hF_nt
  set χ₁ := (G.multiVizing κ st.χ F).1
  set c := G.multiVizingColor κ st.χ F
  set y := G.multiVizingPathEnd κ st.χ F
  set q := G.multiVizingDamagedQuery κ st.χ F
  set ℱ₁ := st.ℱ.erase F
  set U₁ := eraseMultiFanUEdge st.U F
  have hU₁_eq : U₁ = st.U.erase (.edge eF) :=
    eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF
  set S₁ := st.S \ (st.pref F).toFinset
  set U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  have hU₂_sub_U₁ : U₂ ⊆ U₁ := by
    dsimp only [U₂]
    rcases Option.eq_none_or_eq_some (EdgeGraph.findComponent U₁ q.1 q.2) with h | ⟨g, h⟩
    · rw [h]
    · rw [h]; exact Finset.erase_subset g U₁
  have hU₂_sub : U₂ ⊆ st.U := Finset.Subset.trans hU₂_sub_U₁ (hU₁_eq ▸ Finset.erase_subset _ _)
  have hU₂_undam : ∀ g ∈ U₂, G.IsUComponent κ χ₁ g := by
    intro g hg
    by_contra hdam
    have hgU₁ : g ∈ st.U.erase (.edge eF) := hU₁_eq ▸ hU₂_sub_U₁ hg
    have hg_dam : g ∈ G.damagedSet κ χ₁ (st.U.erase (.edge eF)) :=
      Finset.mem_filter.mpr ⟨hgU₁, hdam⟩
    have hres_U := EdgeGraph.findComponent_spec st.U q.1 q.2
    have hsome_U : EdgeGraph.findComponent st.U q.1 q.2 = some g := hA6.2.2 _ hres_U g hg_dam
    have hgc : g.colorAt q.1 = some q.2 := (hres_U.1 g hsome_U).2
    have hU₁_sep : G.IsSeparable κ st.χ U₁ :=
      h75.isSeparable.subset (hU₁_eq ▸ Finset.erase_subset _ _)
    have hsome_U₁ : EdgeGraph.findComponent U₁ q.1 q.2 = some g :=
      (EdgeGraph.findComponent_spec U₁ q.1 q.2).eq_some_of_mem hU₁_sep (hU₁_eq ▸ hgU₁) hgc
    simp only [U₂, hsome_U₁] at hg
    exact (Finset.mem_erase.mp hg).1 rfl
  have hq1 : q.1 = y := by simp [q, y, EdgeGraph.multiVizingDamagedQuery, hF_nt]
  -- For any vertex `z ∉ F.vertexSet` with `z ≠ y`, `G.miss κ χ₁ z = G.miss κ st.χ z`.
  have hmiss_eq : ∀ z, z ∉ F.vertexSet → z ≠ y → G.miss κ χ₁ z = G.miss κ st.χ z := by
    intro z hz hzy
    have hflip_miss : G.miss κ (flipPath st.χ F.prime c (G.multiVizingPath κ st.χ F)) z =
        G.miss κ st.χ z :=
      hP_spec.miss_flipPath_of_ne (fun h => hz (by simp [h])) hzy
    rw [← hflip_miss]
    refine miss_eq_of_eq_on_incident fun e _ hze => ?_
    obtain ⟨hj1, _⟩ := G.multiVizingRepeatIndex_spec hF hF_nt
    have hj : G.multiVizingRepeatIndex κ st.χ F < F.leaves.length := by omega
    have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
    have hne_leaf : ∀ (r : ℕ) (hr : r < F.leaves.length), e ≠ F.leaves[r].edge := by
      intro r hr heq; subst heq
      rw [(hF.leaf_edges_mem _ (List.getElem_mem hr)).2, Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact hz (by simp)
      · exact hz (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨F.leaves[r], List.getElem_mem hr, rfl⟩)
    have hnot_ch : ∀ i (hi : i < F.leaves.length), e ∉ F.parentChainEdges i := by
      intro i hi hmem
      obtain ⟨r, _, hr, rfl⟩ := hF.mem_parentChainEdges_exists hi hmem
      exact hne_leaf r hr rfl
    dsimp only [χ₁, EdgeGraph.multiVizing]
    simp only [hF_nt, ↓reduceIte, hj, ↓reduceDIte]
    by_cases hyj : G.multiVizingPathEnd κ st.χ F ≠ (F.leaves[G.multiVizingRepeatIndex κ st.χ F]'hj).vertex
    · rw [ite_eq_left_iff.mpr fun h => absurd hyj h]
      dsimp only
      rw [Function.update_of_ne (hne_leaf _ hj), EdgeGraph.rotateMultiFan,
        EdgeGraph.rotateChain_of_not_mem _ _ (hnot_ch _ hj)]
    · rw [ite_eq_right_iff.mpr fun h => absurd h hyj, dite_eq_left_of_eq_true (eq_true hk1)]
      dsimp only
      rw [Function.update_of_ne (hne_leaf _ hk1), EdgeGraph.rotateMultiFan,
        EdgeGraph.rotateChain_of_not_mem _ _ (hnot_ch _ hk1)]
  -- For any `F'' ∈ ℱ₁` with `y ∉ F''.vertexSet`, `F''` stays valid, non-trivial, `U'`-avoiding,
  -- and `st.pref F''` remains a prefix of `G.multiVizingPath κ χ₁ F''`.
  have hfan_stay : ∀ (U_fin : Finset (UComponent V E)), U_fin ⊆ U₂ →
      ∀ F'' ∈ ℱ₁, y ∉ F''.vertexSet →
        G.IsMultiUAvoiding κ μ χ₁ U_fin F'' ∧
        ¬ F''.IsTrivial G κ χ₁ ∧
        ((st.pref F'').length ≤ (G.multiVizingPath κ χ₁ F'').length ∧
         st.pref F'' = (G.multiVizingPath κ χ₁ F'').take (st.pref F'').length) := by
    intro U_fin hUfin F'' hF'' hy_not
    obtain ⟨hne'', hF''mem⟩ := Finset.mem_erase.mp hF''
    have hvd := h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne''
    have hFA'' := h75.uAvoiding F'' hF''mem
    have hF''v := hFA''.1
    have hF''_nt := hnt F'' hF''mem
    have hc_not_F : F''.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F''.center ∈ F''.vertexSet)
    have hc_ne_y : F''.center ≠ y := fun h => hy_not (by simp [h])
    have hl_not_F : ∀ l ∈ F''.leaves, l.vertex ∉ F.vertexSet := fun l hl =>
      Finset.disjoint_left.mp hvd
        (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hl_ne_y : ∀ l ∈ F''.leaves, l.vertex ≠ y := fun l hl h =>
      hy_not (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, h⟩)
    have hF''_α : F''.prime = α := by
      obtain ⟨e'', he'', hFe''⟩ := hmatch.1 F'' hF''mem
      exact hFe''.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp he'').2
    have hF_α : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
    have hα_miss'' : F.prime ∈ G.miss κ st.χ F''.center := by
      rw [hF_α, ← hF''_α]; exact hF''v.prime_miss
    have hedge_eq : ∀ e ∈ F''.leafEdges, χ₁ e = st.χ e := by
      intro e he
      refine multiVizing_eq_of_not_mem hF ?_ ?_
      · intro hmem
        rw [MultiVizingFan.leafEdges, List.mem_map] at he hmem
        obtain ⟨l'', hl'', rfl⟩ := he
        obtain ⟨l, hl, heq⟩ := hmem
        have h1 := (hF''v.leaf_edges_mem l'' hl'').2
        have h2 := (hF.leaf_edges_mem l hl).2
        rw [heq] at h2
        have hc_mem : F''.center ∈ s(F.center, l.vertex) := by
          rw [← h2, h1]; exact Sym2.mem_mk_left _ _
        rw [Sym2.mem_iff] at hc_mem
        rcases hc_mem with hc | hc
        · exact hc_not_F (by simp [hc])
        · exact hc_not_F (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
      · intro hmem
        obtain ⟨vsP, hwP, hhP, hlP, _⟩ := hP_spec.1.1
        have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
        rw [MultiVizingFan.leafEdges, List.mem_map] at he
        obtain ⟨l'', hl'', heq⟩ := he
        have hc_in : F''.center ∈ G.ends (G.multiVizingPath κ st.χ F)[i] := by
          rw [← heq, (hF''v.leaf_edges_mem l'' hl'').2]; exact Sym2.mem_mk_left _ _
        rw [(hwP.2 i hi).2, Sym2.mem_iff] at hc_in
        rcases hc_in with hvi | hvi1
        · by_cases hi0 : i = 0
          · subst hi0
            have hv0 : vsP[0]'(by rw [hwP.1]; omega) = F.center := by
              cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa using hhP
            exact hc_not_F (by rw [hvi, hv0]; simp)
          · exact not_mem_walkVertices_internal_of_miss hwP hAltP hα_miss'' (by omega) hi hvi.symm
        · by_cases hilast : i + 1 = (G.multiVizingPath κ st.χ F).length
          · have hvy : vsP[i + 1]'(by rw [hwP.1]; omega) = y := by
              have hne_vs : vsP ≠ [] := by have hlen := hwP.1; intro hnil; simp [hnil] at hlen
              have hgl := List.getLast?_eq_some_getLast hne_vs
              rw [hlP] at hgl
              have h1 := Option.some.inj hgl.symm
              rw [List.getLast_eq_getElem] at h1
              convert h1 using 2; have := hwP.1; omega
            exact hc_ne_y (hvi1.trans hvy)
          · exact not_mem_walkVertices_internal_of_miss hwP hAltP hα_miss'' (by omega) (by omega) hvi1.symm
    have hF''_new : G.IsMultiVizingFan κ μ χ₁ F'' :=
      isMultiVizingFan_of_agree_on_vertices hF''v hedge_eq (hmiss_eq _ hc_not_F hc_ne_y)
        (fun l hl => by rw [hmiss_eq _ (hl_not_F l hl) (hl_ne_y l hl)]; exact hF''v.leaf_colors_miss l hl)
    have hF''_nt_new : ¬ F''.IsTrivial G κ χ₁ := by
      simp only [MultiVizingFan.IsTrivial, hmiss_eq _ hc_not_F hc_ne_y]; exact hF''_nt
    have hF''_av : G.IsMultiUAvoiding κ μ χ₁ U_fin F'' := by
      refine ⟨hF''_new, fun l hl d hd => ?_⟩
      rw [hmiss_eq _ (hl_not_F l hl) (hl_ne_y l hl)]
      have hav := Finset.mem_sdiff.mp (hFA''.2 l hl hd)
      exact Finset.mem_sdiff.mpr
        ⟨hav.1, fun h => hav.2 (assignedColors_subset_of_subset (Finset.Subset.trans hUfin hU₂_sub) _ h)⟩
    obtain ⟨hP''_spec, hP''_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF''v hF''_nt
    obtain ⟨hP''_spec1, _, _, _, _⟩ := G.multiVizingPath_spec hvspec.1.1 hF''_new hF''_nt_new
    obtain ⟨vs'', hw'', hh'', _, _⟩ := hP''_spec.1.1
    have hPF''_le := (h75.pref_is_prefix F'' hF''mem).1
    have hPF''_eq := (h75.pref_is_prefix F'' hF''mem).2
    have hpref_agree : ∀ e ∈ st.pref F'', χ₁ e = st.χ e := by
      intro e he
      refine multiVizing_eq_of_not_mem hF ?_ ?_
      · intro hmem
        rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
        obtain ⟨l, hl, rfl⟩ := hmem
        have hnc := hcenters F'' hF'' F hFmem hne''
        have hwalk_eq : walkVerticesFrom G F''.center (st.pref F'') =
            vs''.take ((st.pref F'').length + 1) := by
          conv_lhs => rw [hPF''_eq]; exact walkVerticesFrom_take hw'' hh'' hPF''_le
        rw [hwalk_eq] at hnc
        exact edge_not_incident_of_not_mem_walkVertices (hw''.take _ hPF''_le) hnc
          (hPF''_eq ▸ he) (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
      · rw [← hmax]
        intro hmem
        exact Finset.disjoint_left.mp (h75.pref_edge_disjoint hF''mem hFmem hne'')
          (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hmem)
    obtain ⟨z'', hz''⟩ : ∃ z, G.IsPathFrom F''.center z (st.pref F'') := by
      rw [hPF''_eq]; exact hP''_spec.1.1.take _ hPF''_le
    have hcol''_eq : G.multiVizingColor κ χ₁ F'' = G.multiVizingColor κ st.χ F'' :=
      (multiRepeatColor_eq hF''_nt_new).symm.trans (multiRepeatColor_eq hF''_nt)
    have hAlt''_old : EdgeGraph.AltColors st.χ (G.multiVizingColor κ χ₁ F'') F''.prime (st.pref F'') := by
      rw [hcol''_eq, hPF''_eq]
      exact altColors_take (hP''_spec.first_altColors_of_miss hF''v.prime_miss hP''_ne).1 _
    exact ⟨hF''_av, hF''_nt_new,
      eq_take_of_isMaxAltPathFrom hvspec.1.1 hP''_spec1 hF''_new.prime_miss hz''
        (altColors_congr hAlt''_old hpref_agree)⟩
  have hcard_unc : (G.uncolored χ₁).card + 1 = (G.uncolored st.χ).card :=
    card_uncolored_multiVizing hχ hF
  have hcc : ∀ γ, EdgeGraph.colorCount G χ₁ γ ≤ EdgeGraph.colorCount G st.χ γ + 1 := by
    intro γ
    have h := colorCount_multiVizing_le hχ hF γ
    change EdgeGraph.colorCount G (G.multiVizing κ st.χ F).1 γ ≤ _
    split_ifs at h <;> omega
  have hvd_ℱ₁ : MultiFansVertexDisjoint ℱ₁ := fun F₁ h1 F₂ h2 hne =>
    h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  have hS₁_eq : S₁ = ℱ₁.biUnion fun G => (st.pref G).toFinset := by
    dsimp only [S₁, ℱ₁]
    rw [h75.S_eq_union, ← multi_biUnion_erase_eq_sdiff (fun F₁ h1 F₂ h2 hne => h75.pref_edge_disjoint h1 h2 hne) hFmem]
  have hprim_survive : ∀ F'' ∈ ℱ₁, y ∉ F''.vertexSet →
      ∀ e'' ∈ EdgeGraph.uEdgesOfColor st.U α, EdgeGraph.IsMultiVizingFanOfUEdge F'' e'' →
        e'' ∈ EdgeGraph.uEdgesOfColor U₂ α := by
    intro F'' hF'' hy_not e'' he'' hFe''
    obtain ⟨hne'', hF''mem⟩ := Finset.mem_erase.mp hF''
    have hvd := h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne''
    have he''_ne_eF : UComponent.edge e'' ≠ UComponent.edge eF := by
      intro heq; have hee := UComponent.edge.inj heq; subst hee
      exact Finset.disjoint_left.mp hvd (by simp : F''.center ∈ F''.vertexSet)
        (by simp [hFe''.1.trans hFeF.1.symm])
    have he''_U₁ : UComponent.edge e'' ∈ U₁ := by
      rw [hU₁_eq]; exact Finset.mem_erase.mpr ⟨he''_ne_eF, (EdgeGraph.mem_uEdgesOfColor.mp he'').1⟩
    rw [EdgeGraph.mem_uEdgesOfColor]
    refine ⟨?_, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
    dsimp only [U₂]
    rcases Option.eq_none_or_eq_some (EdgeGraph.findComponent U₁ q.1 q.2) with h | ⟨g, h⟩
    · rw [h]; exact he''_U₁
    · rw [h]; refine Finset.mem_erase.mpr ⟨?_, he''_U₁⟩
      intro heq; subst heq
      have hgc := ((EdgeGraph.findComponent_spec U₁ q.1 q.2).1 _ h).2
      rw [hq1] at hgc
      simp only [UComponent.colorAt, UEdge.colorAt] at hgc
      split_ifs at hgc with hcy
      exact hy_not (by simp [hFe''.1.trans hcy.symm])
  dsimp only [multiUpdatePathCase3]
  rcases Option.eq_none_or_eq_some (findMultiFanOfVertex ℱ₁ y) with hnone | ⟨F', hsome⟩
  · -- Subcase A: no fan `F' ∈ ℱ₁` contains `y`.
    have hnone' : findMultiFanOfVertex (st.ℱ.erase F) (G.multiVizingPathEnd κ st.χ F) = none := hnone
    simp only [hnone']
    have hy_none : ∀ F'' ∈ ℱ₁, y ∉ F''.vertexSet := findMultiFanOfVertex_eq_none_iff.mp hnone
    have hmatch' : MultiFansMatchUEdges U₂ α ℱ₁ := by
      refine ⟨?_, ?_⟩
      · intro F'' hF''
        obtain ⟨e'', he'', hFe''⟩ := hmatch.1 F'' (Finset.mem_of_mem_erase hF'')
        exact ⟨e'', hprim_survive F'' hF'' (hy_none F'' hF'') e'' he'' hFe'', hFe''⟩
      · intro e'' he''
        have he''_old : e'' ∈ EdgeGraph.uEdgesOfColor st.U α :=
          EdgeGraph.mem_uEdgesOfColor.mpr
            ⟨hU₂_sub (EdgeGraph.mem_uEdgesOfColor.mp he'').1, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
        obtain ⟨F'', hF''mem, hFe''⟩ := hmatch.2 e'' he''_old
        have hne'' : F'' ≠ F := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF
          rw [h1] at h2; have hee := Option.some.inj h2; subst hee
          have hmem := hU₂_sub_U₁ (EdgeGraph.mem_uEdgesOfColor.mp he'').1
          rw [hU₁_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        exact ⟨F'', Finset.mem_erase.mpr ⟨hne'', hF''mem⟩, hFe''⟩
    have hsep' : G.IsSeparable κ χ₁ U₂ :=
      ⟨hU₂_undam,
       fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₂_sub h1) g₂ (hU₂_sub h2),
       fun x g₁ h1 g₂ h2 => h75.isSeparable.2.2 x g₁ (hU₂_sub h1) g₂ (hU₂_sub h2)⟩
    refine ⟨⟨hvspec.1.1,
      ⟨fun F'' hF'' => (hfan_stay U₂ (Finset.Subset.refl _) F'' hF'' (hy_none F'' hF'')).2.2,
       fun F₁ h1 F₂ h2 hne =>
         h75.pref_not_parallel F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne,
       hS₁_eq, hsep', hmatch'.card_eq hvd_ℱ₁,
       fun F'' hF'' => (hfan_stay U₂ (Finset.Subset.refl _) F'' hF'' (hy_none F'' hF'')).1,
       hvd_ℱ₁⟩,
      hmatch',
      fun F'' hF'' => (hfan_stay U₂ (Finset.Subset.refl _) F'' hF'' (hy_none F'' hF'')).2.1,
      fun F₁ h1 F₂ h2 hne => hcenters F₁ h1 F₂ (Finset.mem_of_mem_erase h2) hne,
      fun F'' hF'' => hpref_le F'' (Finset.mem_of_mem_erase hF'')⟩,
      Finset.Subset.refl _, hU₂_sub, trivial, trivial, hcard_unc, hcc, ?_, ?_⟩
    · intro F₁ hF₁
      rw [Finset.mem_sdiff] at hF₁
      have hFeq : F₁ = F := by
        by_contra hne
        exact hF₁.2 (Finset.mem_erase.mpr ⟨hne, hF₁.1⟩)
      subst hFeq; simp
    · intro F₁ hF₁
      have hne : F₁ ≠ F := by
        intro heq; subst heq
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hFmem, Finset.notMem_erase F₁ st.ℱ⟩)
      exact Function.update_of_ne hne (some st.L) st.removedAt
  · -- Subcase B: unique fan `F' ∈ ℱ₁` contains `y`.
    have hsome' : findMultiFanOfVertex (st.ℱ.erase F) (G.multiVizingPathEnd κ st.χ F) = some F' := hsome
    simp only [hsome']
    obtain ⟨hF'_ℱ₁, hy_F'⟩ := (findMultiFanOfVertex_eq_some_iff hvd_ℱ₁).mp hsome
    obtain ⟨hF'_ne_F, hF'_mem⟩ := Finset.mem_erase.mp hF'_ℱ₁
    obtain ⟨eF', _, hFeF'⟩ := hmatch.1 F' hF'_mem
    set ℱ₂ := ℱ₁.erase F'
    set U₃ := eraseMultiFanUEdge U₂ F'
    have hU₃_eq : U₃ = U₂.erase (.edge eF') :=
      eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF'
    have hU₃_sub_U₂ : U₃ ⊆ U₂ := hU₃_eq ▸ Finset.erase_subset _ _
    have hU₃_sub : U₃ ⊆ st.U := Finset.Subset.trans hU₃_sub_U₂ hU₂_sub
    have hy_not_ℱ₂ : ∀ F'' ∈ ℱ₂, y ∉ F''.vertexSet := by
      intro F'' hF''
      obtain ⟨hne', hF''₁⟩ := Finset.mem_erase.mp hF''
      exact Finset.disjoint_right.mp (hvd_ℱ₁.disjoint_vertexSet hF''₁ hF'_ℱ₁ hne') hy_F'
    have hvd_ℱ₂ : MultiFansVertexDisjoint ℱ₂ := fun F₁ h1 F₂ h2 hne =>
      hvd_ℱ₁ F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
    have hS₂_eq : S₁ \ (st.pref F').toFinset = ℱ₂.biUnion fun G => (st.pref G).toFinset := by
      dsimp only [ℱ₂]
      rw [hS₁_eq, ← multi_biUnion_erase_eq_sdiff (fun F₁ h1 F₂ h2 hne =>
        h75.pref_edge_disjoint (Finset.mem_of_mem_erase h1) (Finset.mem_of_mem_erase h2) hne) hF'_ℱ₁]
    have hmatch' : MultiFansMatchUEdges U₃ α ℱ₂ := by
      refine ⟨?_, ?_⟩
      · intro F'' hF''
        obtain ⟨hne', hF''₁⟩ := Finset.mem_erase.mp hF''
        obtain ⟨e'', he'', hFe''⟩ := hmatch.1 F'' (Finset.mem_of_mem_erase hF''₁)
        have he''_U₂ := hprim_survive F'' hF''₁ (hy_not_ℱ₂ F'' hF'') e'' he'' hFe''
        have he''_ne_eF' : UComponent.edge e'' ≠ UComponent.edge eF' := by
          intro heq; have hee := UComponent.edge.inj heq; subst hee
          exact Finset.disjoint_left.mp (hvd_ℱ₁.disjoint_vertexSet hF''₁ hF'_ℱ₁ hne')
            (by simp : F''.center ∈ F''.vertexSet) (by simp [hFe''.1.trans hFeF'.1.symm])
        refine ⟨e'', EdgeGraph.mem_uEdgesOfColor.mpr ⟨?_, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩, hFe''⟩
        rw [hU₃_eq]
        exact Finset.mem_erase.mpr ⟨he''_ne_eF', (EdgeGraph.mem_uEdgesOfColor.mp he''_U₂).1⟩
      · intro e'' he''
        have he''_old : e'' ∈ EdgeGraph.uEdgesOfColor st.U α :=
          EdgeGraph.mem_uEdgesOfColor.mpr
            ⟨hU₃_sub (EdgeGraph.mem_uEdgesOfColor.mp he'').1, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
        obtain ⟨F'', hF''mem, hFe''⟩ := hmatch.2 e'' he''_old
        have hne_F : F'' ≠ F := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF
          rw [h1] at h2; have hee := Option.some.inj h2; subst hee
          have hmem := hU₂_sub_U₁ (hU₃_sub_U₂ (EdgeGraph.mem_uEdgesOfColor.mp he'').1)
          rw [hU₁_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hne_F' : F'' ≠ F' := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF'
          rw [h1] at h2; have hee := Option.some.inj h2; subst hee
          have hmem := (EdgeGraph.mem_uEdgesOfColor.mp he'').1
          rw [hU₃_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        exact ⟨F'', Finset.mem_erase.mpr ⟨hne_F', Finset.mem_erase.mpr ⟨hne_F, hF''mem⟩⟩, hFe''⟩
    have hsep' : G.IsSeparable κ χ₁ U₃ :=
      ⟨fun g hg => hU₂_undam g (hU₃_sub_U₂ hg),
       fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₃_sub h1) g₂ (hU₃_sub h2),
       fun x g₁ h1 g₂ h2 => h75.isSeparable.2.2 x g₁ (hU₃_sub h1) g₂ (hU₃_sub h2)⟩
    refine ⟨⟨hvspec.1.1,
      ⟨fun F'' hF'' => (hfan_stay U₃ hU₃_sub_U₂ F'' (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).2.2,
       fun F₁ h1 F₂ h2 hne =>
         h75.pref_not_parallel F₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
           F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne,
       hS₂_eq, hsep', hmatch'.card_eq hvd_ℱ₂,
       fun F'' hF'' => (hfan_stay U₃ hU₃_sub_U₂ F'' (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).1,
       hvd_ℱ₂⟩,
      hmatch',
      fun F'' hF'' => (hfan_stay U₃ hU₃_sub_U₂ F'' (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).2.1,
      fun F₁ h1 F₂ h2 hne =>
        hcenters F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne,
      fun F'' hF'' => hpref_le F'' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF''))⟩,
      Finset.erase_subset F' ℱ₁, hU₃_sub, trivial, trivial, hcard_unc, hcc, ?_, ?_⟩
    · intro F₁ hF₁
      rw [Finset.mem_sdiff] at hF₁
      by_cases h1 : F₁ = F'
      · subst h1; simp
      · have h2 : F₁ = F := by
          by_contra hne
          exact hF₁.2 (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨hne, hF₁.1⟩⟩)
        subst h2
        rw [Function.update_of_ne h1, Function.update_self]
    · intro F₁ hF₁
      have hne1 : F₁ ≠ F' := by
        intro heq; subst heq
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hF'_mem, Finset.notMem_erase F₁ ℱ₁⟩)
      have hne2 : F₁ ≠ F := by
        intro heq; subst heq
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hFmem, fun h => Finset.notMem_erase F₁ st.ℱ (Finset.mem_of_mem_erase h)⟩)
      rw [Function.update_of_ne hne1, Function.update_of_ne hne2]

end Vizing
