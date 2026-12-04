module

public import Vizing.ConstructUFans.UpdatePathInvDefs

/-!
# Preservation of invariants in Case 3 of `Update-Path` (Section 7.2)

This file proves that `updatePathCase3` (used by both Case 3 and the pre-maximal branch of
Algorithm 5, `Update-Path`) preserves `ReduceInv` (hence Invariant 7.5), shrinks `st.ℱ` to a
subset of `st.ℱ.erase F`, preserves `st.pref` on remaining fans, and records the exact changes
to `χ`, `U`, and `ℱ` needed by Lemma 7.9 and Claim 7.10.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- Helper: if `S = ℱ.biUnion (fun G => (pref G).toFinset)` and `pref` are pairwise edge-disjoint
on `ℱ`, then erasing `F` from `ℱ` corresponds to subtracting `(pref F).toFinset` from `S`. -/
theorem biUnion_erase_eq_sdiff [DecidableEq V] [DecidableEq E] {ℱ : Finset (VizingFan V E)}
    {pref : VizingFan V E → List E}
    (hdisj : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → Disjoint (pref F₁).toFinset (pref F₂).toFinset)
    {F : VizingFan V E} (hF : F ∈ ℱ) :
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

/-- `updatePathCase3` preserves `ReduceInv` (and hence Invariant 7.5), preserves `st.pref` on
remaining fans, removes `F` (and at most one other fan `F'` containing `y`), removes `e_F`,
possibly `e_{F'}`, and at most one other u-component `g` from `U`, and decreases
`(G.uncolored χ).card` by `1`. -/
theorem updatePathCase3_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E} {F : VizingFan V E}
    (hχ : G.IsPartialColoring κ st.χ)
    (h75 : Invariant7_5 G κ α st)
    (hmatch : FansMatchUEdges st.U α st.ℱ)
    (hnt : ∀ F' ∈ st.ℱ, ¬ F'.IsTrivial G κ st.χ)
    (hcenters : ∀ F₁ ∈ st.ℱ.erase F, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
      F₂.center ∉ walkVerticesFrom G F₁.center (st.pref F₁))
    (hpref_le : ∀ F' ∈ st.ℱ, (st.pref F').length ≤ st.L)
    (hFmem : F ∈ st.ℱ)
    (hmax : st.pref F = G.vizingPath κ st.χ F) :
    let res := updatePathCase3 G κ st F
    let st' := res.1
    ReduceInv G κ α st' ∧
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
  have hFA : G.IsUAvoiding κ st.χ st.U F := h75.uAvoiding F hFmem
  have hF : G.IsVizingFan κ st.χ F := hFA.1
  have hF_nt : ¬ F.IsTrivial G κ st.χ := hnt F hFmem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hvspec := EdgeGraph.vizing_spec hχ hF
  have h59 := EdgeGraph.lemma_5_9 hχ h75.isSeparable heF_U hFA hFeF
  obtain ⟨hP_spec, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF hF_nt
  set χ₁ := (G.vizing κ st.χ F).1
  set y := G.vizingPathEnd κ st.χ F
  set q := G.vizingDamagedQuery κ st.χ F
  set ℱ₁ := st.ℱ.erase F
  set U₁ := eraseFanUEdge st.U F
  have hU₁_eq : U₁ = st.U.erase (.edge eF) := eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF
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
  -- Any `g ∈ U₂` is undamaged under `χ₁`.
  have hU₂_undam : ∀ g ∈ U₂, G.IsUComponent κ χ₁ g := by
    intro g hg
    by_contra hdam
    have hgU₁ : g ∈ st.U.erase (.edge eF) := hU₁_eq ▸ hU₂_sub_U₁ hg
    have hg_dam : g ∈ G.damagedSet κ χ₁ (st.U.erase (.edge eF)) :=
      Finset.mem_filter.mpr ⟨hgU₁, hdam⟩
    have hres_U := EdgeGraph.findComponent_spec st.U q.1 q.2
    have hsome_U : EdgeGraph.findComponent st.U q.1 q.2 = some g := h59.2.2 _ hres_U g hg_dam
    have hgc : g.colorAt q.1 = some q.2 := (hres_U.1 g hsome_U).2
    have hU₁_sep : G.IsSeparable κ st.χ U₁ :=
      h75.isSeparable.subset (hU₁_eq ▸ Finset.erase_subset _ _)
    have hsome_U₁ : EdgeGraph.findComponent U₁ q.1 q.2 = some g :=
      (EdgeGraph.findComponent_spec U₁ q.1 q.2).eq_some_of_mem hU₁_sep (hU₁_eq ▸ hgU₁) hgc
    simp only [U₂, hsome_U₁] at hg
    exact (Finset.mem_erase.mp hg).1 rfl
  -- Note `q.1 = y` since `F` is non-trivial.
  have hq1 : q.1 = y := by simp [q, y, EdgeGraph.vizingDamagedQuery, hF_nt]
  -- For any vertex `z ∉ F.vertexSet` with `z ≠ y`, `G.miss κ χ₁ z = G.miss κ st.χ z`!
  -- Proof: `vizing` flips `P` (changes `miss` only at `F.center` and `y`) and rotates `F`
  -- (changes edges only incident to `F.vertexSet`).
  have hmiss_eq : ∀ z, z ∉ F.vertexSet → z ≠ y → G.miss κ χ₁ z = G.miss κ st.χ z := by
    intro z hz hzy
    have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
      Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hF.prime_miss).1
    obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hF_nt
    have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
      rw [← hcj]
      exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem (by omega)))).1
    have hflip_miss : G.miss κ (flipPath st.χ F.prime F.lastColor (G.vizingPath κ st.χ F)) z =
        G.miss κ st.χ z :=
      hP_spec.miss_flipPath_of_ne (fun h => hz (by simp [h])) hzy
    rw [← hflip_miss]
    refine miss_eq_of_eq_on_incident fun e he hze => ?_
    have he_not_F : e ∉ F.leafEdges := by
      intro hmem
      rw [VizingFan.leafEdges, List.mem_map] at hmem
      obtain ⟨l, hl, rfl⟩ := hmem
      rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact hz (by simp)
      · exact hz (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    -- Show `χ₁ e = flipPath st.χ F.prime F.lastColor P e` whenever `e ∉ F.leafEdges`!
    have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by omega
    change (G.vizing κ st.χ F).1 e = _
    simp only [EdgeGraph.vizing, hF_nt, ↓reduceIte, hj_lt, ↓reduceDIte]
    split_ifs
    · have hnot' : e ∉ (⟨F.center, F.lastColor, F.leaves.take (EdgeGraph.repeatIndex F + 1)⟩ :
          VizingFan V E).leafEdges := by
        intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm
        obtain ⟨l, hl, rfl⟩ := hm
        exact he_not_F (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨l, List.mem_of_mem_take hl, rfl⟩)
      simp [EdgeGraph.extendTrivialFan, List.idxOf?_eq_none_iff.mpr hnot']
    · have hnot' : e ∉ (⟨F.center, F.lastColor, F.leaves.set (EdgeGraph.repeatIndex F)
          ⟨F.leaves[EdgeGraph.repeatIndex F].vertex, F.leaves[EdgeGraph.repeatIndex F].edge, F.prime⟩⟩ :
          VizingFan V E).leafEdges := by
        intro hm; rw [VizingFan.leafEdges, List.mem_map] at hm
        obtain ⟨l, hl, rfl⟩ := hm
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        simp only [List.length_set] at hr
        by_cases hrj : r = EdgeGraph.repeatIndex F
        · subst hrj; simp only [List.getElem_set_self] at he_not_F ⊢
          exact he_not_F (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj_lt, rfl⟩)
        · simp only [List.getElem_set_ne (Ne.symm hrj)] at he_not_F
          exact he_not_F (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
      simp [EdgeGraph.extendTrivialFan, List.idxOf?_eq_none_iff.mpr hnot']
  -- For any remaining fan `F'' ∈ ℱ₁` with `y ∉ F''.vertexSet`:
  -- 1. `F''.center` does not appear in `G.vizingPath κ st.χ F`, so `F''.leafEdges` is untouched.
  -- 2. `st.pref F''` is disjoint from `G.vizingPath κ st.χ F` and from `F.leafEdges`, so untouched.
  -- 3. `F''` stays valid, non-trivial, `U'`-avoiding, and `st.pref F''` stays a prefix of `vizingPath`!
  have hrem_fan : ∀ {U' : Finset (UComponent V E)} (hU'_sub : U' ⊆ st.U)
      {F'' : VizingFan V E} (hF'' : F'' ∈ ℱ₁) (hy'' : y ∉ F''.vertexSet),
      G.IsUAvoiding κ χ₁ U' F'' ∧
      ¬ F''.IsTrivial G κ χ₁ ∧
      ((st.pref F'').length ≤ (G.vizingPath κ χ₁ F'').length ∧
        st.pref F'' = (G.vizingPath κ χ₁ F'').take (st.pref F'').length) := by
    intro U' hU'_sub F'' hF'' hy''
    obtain ⟨hne'', hF''mem⟩ := Finset.mem_erase.mp hF''
    have hvd := h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne''
    have hFA'' := h75.uAvoiding F'' hF''mem
    have hF''v := hFA''.1
    have hF''_nt := hnt F'' hF''mem
    obtain ⟨e'', he''_prim, hFe''⟩ := hmatch.1 F'' hF''mem
    have hF''_prime : F''.prime = α := hFe''.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp he''_prim).2
    have hα_c'' : F.prime ∈ G.miss κ st.χ F''.center := by
      rw [hF_prime, ← hF''_prime]; exact hF''v.prime_miss
    have hc''_not_F : F''.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F''.center ∈ F''.vertexSet)
    have hc''_ne_y : F''.center ≠ y := fun h => hy'' (by simp [h])
    have hl''_not_F : ∀ l ∈ F''.leaves, l.vertex ∉ F.vertexSet := fun l hl =>
      Finset.disjoint_left.mp hvd (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hl''_ne_y : ∀ l ∈ F''.leaves, l.vertex ≠ y := fun l hl h =>
      hy'' (by rw [← h]; simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    -- `F''.center` is not on `G.vizingPath κ st.χ F`!
    obtain ⟨vsP, hwP, hhP, hlP, _⟩ := hP_spec.1.1
    have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
    have hc''_not_vsP : F''.center ∉ vsP := by
      intro hmem
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
      have hvlP := hwP.1
      by_cases hi0 : i = 0
      · subst hi0
        have hv0 : vsP[0]'(by omega) = F.center := by
          cases vsP with | nil => simp at hvlP | cons a t => simpa using hhP
        rw [hv0] at heq
        exact hc''_not_F (by simp [heq])
      · by_cases hil : i = (G.vizingPath κ st.χ F).length
        · subst hil
          have hvsP_ne : vsP ≠ [] := by intro h; simp [h] at hvlP
          have hyl : vsP[(G.vizingPath κ st.χ F).length]'(by omega) = y := by
            have hgl := List.getLast?_eq_some_getLast hvsP_ne
            rw [hlP] at hgl
            have h1 := Option.some.inj hgl.symm
            rw [List.getLast_eq_getElem] at h1
            convert h1 using 2; omega
          rw [hyl] at heq
          exact hc''_ne_y heq.symm
        · exact not_mem_walkVertices_internal_of_miss hwP hAltP hα_c'' (by omega) (by omega) heq
    -- Every edge of `F''.leafEdges` is disjoint from `F.leafEdges` and from `G.vizingPath κ st.χ F`.
    have hedge_F'' : ∀ e ∈ F''.leafEdges, χ₁ e = st.χ e := by
      intro e he
      rw [VizingFan.leafEdges, List.mem_map] at he
      obtain ⟨l'', hl'', rfl⟩ := he
      have hc_e : F''.center ∈ G.ends l''.edge := by
        rw [(hF''v.leaf_edges_mem l'' hl'').2]; exact Sym2.mem_mk_left _ _
      refine vizing_eq_of_not_mem hχ hF ?_ ?_
      · intro hmem
        rw [VizingFan.leafEdges, List.mem_map] at hmem
        obtain ⟨l, hl, heq⟩ := hmem
        rw [← heq, (hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hc_e
        rcases hc_e with hc | hc
        · exact hc''_not_F (by simp [hc])
        · exact hc''_not_F (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
      · intro hmem
        exact edge_not_incident_of_not_mem_walkVertices hwP hc''_not_vsP hmem hc_e
    have hF''_new : G.IsVizingFan κ χ₁ F'' :=
      isVizingFan_of_agree_on_vertices hF''v hedge_F''
        (by rw [hmiss_eq _ hc''_not_F hc''_ne_y]; exact hF''v.prime_miss)
        (fun l hl => by rw [hmiss_eq _ (hl''_not_F l hl) (hl''_ne_y l hl)]; exact hF''v.leaf_color_miss l hl)
        (fun h => by rw [hmiss_eq _ hc''_not_F hc''_ne_y]; exact h)
    have hF''_nt_new : ¬ F''.IsTrivial G κ χ₁ := by
      simp only [VizingFan.IsTrivial, hmiss_eq _ hc''_not_F hc''_ne_y]; exact hF''_nt
    have hF''_av : G.IsUAvoiding κ χ₁ U' F'' := by
      refine ⟨hF''_new, fun l hl => ?_⟩
      rw [hmiss_eq _ (hl''_not_F l hl) (hl''_ne_y l hl)]
      have hav := Finset.mem_sdiff.mp (hFA''.2 l hl)
      exact Finset.mem_sdiff.mpr ⟨hav.1, fun h => hav.2 (assignedColors_subset_of_subset hU'_sub _ h)⟩
    -- Prefix preservation for `F''`: every edge of `st.pref F''` is untouched by `Vizing(F)`.
    have hpref_agree : ∀ e ∈ st.pref F'', χ₁ e = st.χ e := by
      intro e he
      refine vizing_eq_of_not_mem hχ hF ?_ ?_
      · intro hmem
        rw [VizingFan.leafEdges, List.mem_map] at hmem
        obtain ⟨l, hl, rfl⟩ := hmem
        have hcF_mem : F.center ∈ G.ends l.edge := by
          rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _
        obtain ⟨hP''_spec, _, _⟩ := EdgeGraph.vizingPath_spec hχ hF''v hF''_nt
        have hPF''_le := (h75.pref_is_prefix F'' hF''mem).1
        have hPF''_eq := (h75.pref_is_prefix F'' hF''mem).2
        obtain ⟨vs'', hw'', hh'', _, _⟩ := hP''_spec.1.1
        have hwt := hw''.take (st.pref F'').length hPF''_le
        have hht : (vs''.take ((st.pref F'').length + 1)).head? = some F''.center := by
          cases vs'' with | nil => exact absurd hw''.1 (by simp) | cons a t => simpa using hh''
        have hwalk_eq : walkVerticesFrom G F''.center (st.pref F'') =
            vs''.take ((st.pref F'').length + 1) := by
          conv_lhs => rw [hPF''_eq]
          exact walkVerticesFrom_take hw'' hh'' hPF''_le
        have hcF_not := hcenters F'' hF'' F hFmem hne''
        rw [hwalk_eq] at hcF_not
        rw [hPF''_eq] at he
        exact edge_not_incident_of_not_mem_walkVertices hwt hcF_not he hcF_mem
      · rw [← hmax]
        intro hmem
        exact Finset.disjoint_left.mp (h75.pref_edge_disjoint F'' hF''mem F hFmem hne'')
          (List.mem_toFinset.mpr he) (List.mem_toFinset.mpr hmem)
    obtain ⟨hP''_spec, hP''_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF''v hF''_nt
    obtain ⟨hP''_spec1, _, _⟩ := EdgeGraph.vizingPath_spec hvspec.1.1 hF''_new hF''_nt_new
    have hPF''_le := (h75.pref_is_prefix F'' hF''mem).1
    have hPF''_eq := (h75.pref_is_prefix F'' hF''mem).2
    have hPF''_path : ∃ z, G.IsPathFrom F''.center z (st.pref F'') := by
      rw [hPF''_eq]; exact hP''_spec.1.1.take _ hPF''_le
    obtain ⟨z'', hz''⟩ := hPF''_path
    have hAlt''_old : EdgeGraph.AltColors st.χ F''.lastColor F''.prime (st.pref F'') := by
      rw [hPF''_eq]
      exact altColors_take (hP''_spec.first_altColors_of_miss hF''v.prime_miss hP''_ne).1 _
    have hAlt''_new : EdgeGraph.AltColors χ₁ F''.lastColor F''.prime (st.pref F'') :=
      altColors_congr hAlt''_old hpref_agree
    have hpref_new := eq_take_of_isMaxAltPathFrom hvspec.1.1 hP''_spec1 hF''_new.prime_miss
      hz'' hAlt''_new
    exact ⟨hF''_av, hF''_nt_new, hpref_new⟩
  -- Helper: any `e' ∈ EdgeGraph.uEdgesOfColor st.U α` whose fan `F'' ∈ ℱ₁` satisfies `y ∉ F''.vertexSet`
  -- survives into `U₂` (it is neither `eF` nor the `g` removed at `q.1 = y`).
  have hU₂_keeps : ∀ {F'' : VizingFan V E} (hF'' : F'' ∈ ℱ₁) (hy'' : y ∉ F''.vertexSet)
      {e'' : UEdge V E} (he'' : e'' ∈ EdgeGraph.uEdgesOfColor st.U α)
      (hFe'' : EdgeGraph.IsVizingFanOfUEdge F'' e''),
      e'' ∈ EdgeGraph.uEdgesOfColor U₂ α := by
    intro F'' hF'' hy'' e'' he'' hFe''
    obtain ⟨hne'', hF''mem⟩ := Finset.mem_erase.mp hF''
    have hvd := h75.vertexDisjoint.disjoint_vertexSet hF''mem hFmem hne''
    have he''_ne_eF : UComponent.edge e'' ≠ UComponent.edge eF := by
      intro heq
      have hee := UComponent.edge.inj heq
      subst hee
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
      split_ifs at hgc with hyc
      exact hy'' (by simp [hyc, hFe''.1])
  -- Helper: `S₁` equals `ℱ₁.biUnion (fun G => (st.pref G).toFinset)`.
  have hS₁_eq : S₁ = ℱ₁.biUnion fun G => (st.pref G).toFinset := by
    rw [biUnion_erase_eq_sdiff h75.pref_edge_disjoint hFmem, ← h75.S_eq_union]
  have hvd_ℱ₁ : FansVertexDisjoint ℱ₁ := fun F₁ h1 F₂ h2 hne =>
    h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  have hcard_unc : (G.uncolored χ₁).card + 1 = (G.uncolored st.χ).card :=
    card_uncolored_vizing hχ hF
  have hcc : ∀ γ, EdgeGraph.colorCount G χ₁ γ ≤ EdgeGraph.colorCount G st.χ γ + 1 := fun γ => by
    have h := colorCount_vizing_le hχ hF γ
    change EdgeGraph.colorCount G (G.vizing κ st.χ F).1 γ ≤ _
    split_ifs at h <;> omega
  -- Now split on `findFanOfVertex ℱ₁ y`!
  dsimp only [updatePathCase3]
  rcases Option.eq_none_or_eq_some (findFanOfVertex ℱ₁ y) with hnone | ⟨F', hsome⟩
  · have hnone' : findFanOfVertex (st.ℱ.erase F) (G.vizingPathEnd κ st.χ F) = none := hnone
    simp only [hnone']
    have hy_not_all : ∀ F'' ∈ ℱ₁, y ∉ F''.vertexSet :=
      findFanOfVertex_eq_none_iff.mp hnone
    have hU₂_sep : G.IsSeparable κ χ₁ U₂ :=
      ⟨hU₂_undam,
       fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₂_sub h1) g₂ (hU₂_sub h2),
       fun x g₁ h1 g₂ h2 => h75.isSeparable.2.2 x g₁ (hU₂_sub h1) g₂ (hU₂_sub h2)⟩
    have hmatch' : FansMatchUEdges U₂ α ℱ₁ := by
      refine ⟨?_, ?_⟩
      · intro F'' hF''
        obtain ⟨e'', he'', hFe''⟩ := hmatch.1 F'' (Finset.mem_of_mem_erase hF'')
        exact ⟨e'', hU₂_keeps hF'' (hy_not_all F'' hF'') he'' hFe'', hFe''⟩
      · intro e'' he''
        have he''_old : e'' ∈ EdgeGraph.uEdgesOfColor st.U α :=
          EdgeGraph.mem_uEdgesOfColor.mpr ⟨hU₂_sub (EdgeGraph.mem_uEdgesOfColor.mp he'').1, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
        obtain ⟨F'', hF''mem, hFe''⟩ := hmatch.2 e'' he''_old
        have hne'' : F'' ≠ F := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF
          rw [h1] at h2
          have hee := Option.some.inj h2; subst hee
          have hmem := hU₂_sub_U₁ (EdgeGraph.mem_uEdgesOfColor.mp he'').1
          rw [hU₁_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        exact ⟨F'', Finset.mem_erase.mpr ⟨hne'', hF''mem⟩, hFe''⟩
    refine ⟨⟨hvspec.1.1, ?_, hmatch', ?_, ?_, ?_⟩, Finset.Subset.refl _, hU₂_sub, trivial, trivial,
      hcard_unc, hcc, ?_, ?_⟩
    · refine ⟨fun F'' hF'' => (hrem_fan hU₂_sub hF'' (hy_not_all F'' hF'')).2.2,
        fun F₁ h1 F₂ h2 hne => h75.pref_edge_disjoint F₁ (Finset.mem_of_mem_erase h1)
          F₂ (Finset.mem_of_mem_erase h2) hne,
        hS₁_eq, hU₂_sep, hmatch'.card_eq hvd_ℱ₁,
        fun F'' hF'' => (hrem_fan hU₂_sub hF'' (hy_not_all F'' hF'')).1, hvd_ℱ₁⟩
    · intro F'' hF''; exact (hrem_fan hU₂_sub hF'' (hy_not_all F'' hF'')).2.1
    · intro F₁ h1 F₂ h2 hne
      exact hcenters F₁ h1 F₂ (Finset.mem_of_mem_erase h2) hne
    · intro F'' hF''; exact hpref_le F'' (Finset.mem_of_mem_erase hF'')
    · intro F₁ hF₁
      rw [Finset.mem_sdiff] at hF₁
      have heq : F₁ = F := by
        by_contra hne
        exact hF₁.2 (Finset.mem_erase.mpr ⟨hne, hF₁.1⟩)
      subst heq; simp
    · intro F₁ hF₁
      have hne : F₁ ≠ F := by
        intro heq; subst F₁
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hFmem, Finset.notMem_erase F st.ℱ⟩)
      simp [Function.update_of_ne hne]
  · have hsome' : findFanOfVertex (st.ℱ.erase F) (G.vizingPathEnd κ st.χ F) = some F' := hsome
    simp only [hsome']
    obtain ⟨hF'_ℱ₁, hy_F'⟩ := (findFanOfVertex_eq_some_iff hvd_ℱ₁).mp hsome
    obtain ⟨hF'_ne_F, hF'_mem⟩ := Finset.mem_erase.mp hF'_ℱ₁
    obtain ⟨eF', heF'_prim, hFeF'⟩ := hmatch.1 F' hF'_mem
    set ℱ₂ := ℱ₁.erase F'
    set U₃ := eraseFanUEdge U₂ F'
    have hU₃_eq : U₃ = U₂.erase (.edge eF') := eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF'
    have hU₃_sub_U₂ : U₃ ⊆ U₂ := hU₃_eq ▸ Finset.erase_subset _ _
    have hU₃_sub : U₃ ⊆ st.U := Finset.Subset.trans hU₃_sub_U₂ hU₂_sub
    have hU₃_sep : G.IsSeparable κ χ₁ U₃ :=
      ⟨fun g hg => hU₂_undam g (hU₃_sub_U₂ hg),
       fun g₁ h1 g₂ h2 => h75.isSeparable.2.1 g₁ (hU₃_sub h1) g₂ (hU₃_sub h2),
       fun x g₁ h1 g₂ h2 => h75.isSeparable.2.2 x g₁ (hU₃_sub h1) g₂ (hU₃_sub h2)⟩
    have hy_not_ℱ₂ : ∀ F'' ∈ ℱ₂, y ∉ F''.vertexSet := by
      intro F'' hF''
      obtain ⟨hne', hF''_ℱ₁⟩ := Finset.mem_erase.mp hF''
      exact Finset.disjoint_right.mp (hvd_ℱ₁.disjoint_vertexSet hF''_ℱ₁ hF'_ℱ₁ hne') hy_F'
    have hvd_ℱ₂ : FansVertexDisjoint ℱ₂ := fun F₁ h1 F₂ h2 hne =>
      hvd_ℱ₁ F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
    have hdisj_ℱ₁ : ∀ F₁ ∈ ℱ₁, ∀ F₂ ∈ ℱ₁, F₁ ≠ F₂ →
        Disjoint (st.pref F₁).toFinset (st.pref F₂).toFinset :=
      fun F₁ h1 F₂ h2 hne =>
        h75.pref_edge_disjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
    have hS₂_eq : S₁ \ (st.pref F').toFinset = ℱ₂.biUnion fun G => (st.pref G).toFinset := by
      rw [biUnion_erase_eq_sdiff hdisj_ℱ₁ hF'_ℱ₁, ← hS₁_eq]
    have hmatch' : FansMatchUEdges U₃ α ℱ₂ := by
      refine ⟨?_, ?_⟩
      · intro F'' hF''
        obtain ⟨hne', hF''_ℱ₁⟩ := Finset.mem_erase.mp hF''
        obtain ⟨e'', he'', hFe''⟩ := hmatch.1 F'' (Finset.mem_of_mem_erase hF''_ℱ₁)
        have he''_U₂ := hU₂_keeps hF''_ℱ₁ (hy_not_ℱ₂ F'' hF'') he'' hFe''
        have he''_ne : UComponent.edge e'' ≠ UComponent.edge eF' := by
          intro heq
          have hee := UComponent.edge.inj heq; subst hee
          exact Finset.disjoint_left.mp (hvd_ℱ₁.disjoint_vertexSet hF''_ℱ₁ hF'_ℱ₁ hne')
            (by simp : F''.center ∈ F''.vertexSet) (by simp [hFe''.1.trans hFeF'.1.symm])
        refine ⟨e'', EdgeGraph.mem_uEdgesOfColor.mpr ⟨?_, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩, hFe''⟩
        rw [hU₃_eq]
        exact Finset.mem_erase.mpr ⟨he''_ne, (EdgeGraph.mem_uEdgesOfColor.mp he''_U₂).1⟩
      · intro e'' he''
        have he''_old : e'' ∈ EdgeGraph.uEdgesOfColor st.U α :=
          EdgeGraph.mem_uEdgesOfColor.mpr ⟨hU₃_sub (EdgeGraph.mem_uEdgesOfColor.mp he'').1, (EdgeGraph.mem_uEdgesOfColor.mp he'').2⟩
        obtain ⟨F'', hF''mem, hFe''⟩ := hmatch.2 e'' he''_old
        have hne_F : F'' ≠ F := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF
          rw [h1] at h2
          have hee := Option.some.inj h2; subst hee
          have hmem := hU₂_sub_U₁ (hU₃_sub_U₂ (EdgeGraph.mem_uEdgesOfColor.mp he'').1)
          rw [hU₁_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        have hne_F' : F'' ≠ F' := by
          intro heq; subst heq
          have h1 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFe''
          have h2 := F''.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF'
          rw [h1] at h2
          have hee := Option.some.inj h2; subst hee
          have hmem := (EdgeGraph.mem_uEdgesOfColor.mp he'').1
          rw [hU₃_eq] at hmem
          exact (Finset.mem_erase.mp hmem).1 rfl
        exact ⟨F'', Finset.mem_erase.mpr ⟨hne_F', Finset.mem_erase.mpr ⟨hne_F, hF''mem⟩⟩, hFe''⟩
    refine ⟨⟨hvspec.1.1, ?_, hmatch', ?_, ?_, ?_⟩, Finset.erase_subset F' ℱ₁, hU₃_sub, trivial, trivial,
      hcard_unc, hcc, ?_, ?_⟩
    · refine ⟨fun F'' hF'' => (hrem_fan hU₃_sub (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).2.2,
        fun F₁ h1 F₂ h2 hne => hdisj_ℱ₁ F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne,
        hS₂_eq, hU₃_sep, hmatch'.card_eq hvd_ℱ₂,
        fun F'' hF'' => (hrem_fan hU₃_sub (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).1,
        hvd_ℱ₂⟩
    · intro F'' hF''; exact (hrem_fan hU₃_sub (Finset.mem_of_mem_erase hF'') (hy_not_ℱ₂ F'' hF'')).2.1
    · intro F₁ h1 F₂ h2 hne
      exact hcenters F₁ (Finset.mem_of_mem_erase h1) F₂
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne
    · intro F'' hF''; exact hpref_le F'' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF''))
    · intro F₁ hF₁
      rw [Finset.mem_sdiff] at hF₁
      by_cases h1 : F₁ = F'
      · subst h1; simp
      · have h2 : F₁ = F := by
          by_contra hne
          exact hF₁.2 (Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨hne, hF₁.1⟩⟩)
        subst h2; simp [Function.update_of_ne h1]
    · intro F₁ hF₁
      have hne_F : F₁ ≠ F := by
        intro heq; subst F₁
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hFmem,
          fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl⟩)
      have hne_F' : F₁ ≠ F' := by
        intro heq; subst F₁
        exact hF₁ (Finset.mem_sdiff.mpr ⟨hF'_mem, Finset.notMem_erase F' ℱ₁⟩)
      simp [Function.update_of_ne hne_F', Function.update_of_ne hne_F]

end Vizing

