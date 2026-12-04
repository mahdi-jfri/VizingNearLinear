module

public import Vizing.ConstructUFans.UpdatePathColor

/-!
# Invariants 7.5 and 7.6 and trivial-fan base case (Section 7.2)

This file defines:
* **Invariant 7.5** (`Invariant7_5`, `build-ufans.tex:124–133`),
* **Invariant 7.6** (`Invariant7_6`, `build-ufans.tex:135–137`),
* the full inductive invariant `ReduceInv` maintained throughout `Reduce-U-Edges`,
* the per-round invariant `RoundInv` used during `reduceRoundList`, and
* preservation of `ReduceInput` and establishment of `ReduceInv` + `Invariant7_6` after
  activating all trivial Vizing fans in step 1 of `Reduce-U-Edges` (`activateTrivialFans_inv`).
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Invariant 7.5, Invariant 7.6, and inductive state invariants -/

/-- **Invariant 7.5** (Section 7.2, `invaraint:paths`, `build-ufans.tex:124–133`):
1. For each `F ∈ ℱ`, `P_F` is the length-`|P_F|` prefix of `Vizing-Path(F)`.
2. The prefix paths `{P_F}_{F ∈ ℱ}` are pairwise edge-disjoint.
3. `S` is the union of all edges in `{P_F}_{F ∈ ℱ}`.
4. `U` is separable and `|ℱ| = |E_α(U)|`.
5. The Vizing fans in `ℱ` are `U`-avoiding and vertex-disjoint. -/
structure Invariant7_5 [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α : ℕ) (st : ReduceState V E) : Prop where
  pref_is_prefix : ∀ F ∈ st.ℱ,
    (st.pref F).length ≤ (G.vizingPath κ st.χ F).length ∧
    st.pref F = (G.vizingPath κ st.χ F).take (st.pref F).length
  pref_edge_disjoint : ∀ F₁ ∈ st.ℱ, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
    Disjoint (st.pref F₁).toFinset (st.pref F₂).toFinset
  S_eq_union : st.S = st.ℱ.biUnion fun F => (st.pref F).toFinset
  isSeparable : G.IsSeparable κ st.χ st.U
  card_eq : st.ℱ.card = (EdgeGraph.uEdgesOfColor st.U α).card
  uAvoiding : ∀ F ∈ st.ℱ, G.IsUAvoiding κ st.χ st.U F
  vertexDisjoint : FansVertexDisjoint st.ℱ

/-- **Invariant 7.6** (Section 7.2, `invaraint:iterations`, `build-ufans.tex:135–137`):
At the start of each round, `|P_F| = L` for all `F ∈ ℱ`. -/
def Invariant7_6 (st : ReduceState V E) : Prop :=
  ∀ F ∈ st.ℱ, (st.pref F).length = st.L

/-- Full inductive invariant maintained after trivial-fan activation and after every `Update-Path`
call in `Reduce-U-Edges`: Invariant 7.5 together with `IsPartialColoring`, the 1-1 matching
`FansMatchUEdges`, non-triviality of all remaining fans, avoidance of other fan centers by
prefix paths, and `|P_F| ≤ L`. -/
structure ReduceInv [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α : ℕ) (st : ReduceState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  inv75 : Invariant7_5 G κ α st
  matchesUEdges : FansMatchUEdges st.U α st.ℱ
  nonTrivial : ∀ F ∈ st.ℱ, ¬ F.IsTrivial G κ st.χ
  centers_disjoint_prefs : ∀ F₁ ∈ st.ℱ, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
    F₂.center ∉ walkVerticesFrom G F₁.center (st.pref F₁)
  pref_le_L : ∀ F ∈ st.ℱ, (st.pref F).length ≤ st.L

/-- Auxiliary invariant during `reduceRoundList G κ st rest` in round `st.L ≥ 1`:
fans still in `rest` have prefix length `st.L - 1`, and fans already processed (`∉ rest`) have
prefix length `st.L`. -/
def RoundInv (st : ReduceState V E) (rest : List (VizingFan V E)) : Prop :=
  1 ≤ st.L ∧
  (∀ F ∈ st.ℱ, F ∈ rest → (st.pref F).length = st.L - 1) ∧
  (∀ F ∈ st.ℱ, F ∉ rest → (st.pref F).length = st.L)

/-! ### Helper lemmas for `eraseFanUEdge` and `IsUAvoiding` -/

theorem eraseFanUEdge_eq_of_isVizingFanOfUEdge [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {F : VizingFan V E} {e : UEdge V E}
    (hFe : EdgeGraph.IsVizingFanOfUEdge F e) :
    eraseFanUEdge U F = U.erase (.edge e) := by
  simp [eraseFanUEdge, F.uEdge?_eq_some_of_isVizingFanOfUEdge hFe]

theorem assignedColors_subset_of_subset [DecidableEq V] {U₁ U₂ : Finset (UComponent V E)}
    (hsub : U₁ ⊆ U₂) (x : V) : assignedColors U₁ x ⊆ assignedColors U₂ x := by
  intro c hc
  obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
  exact mem_assignedColors.mpr ⟨g, hsub hg, hgc⟩

theorem isUAvoiding_of_subset_U [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U₁ U₂ : Finset (UComponent V E)} {F : VizingFan V E}
    (hFA : G.IsUAvoiding κ χ U₂ F) (hsub : U₁ ⊆ U₂) :
    G.IsUAvoiding κ χ U₁ F := by
  refine ⟨hFA.1, fun l hl => ?_⟩
  have hmem := Finset.mem_sdiff.mp (hFA.2 l hl)
  exact Finset.mem_sdiff.mpr ⟨hmem.1, fun h => hmem.2 (assignedColors_subset_of_subset hsub _ h)⟩

theorem isVizingFan_of_agree_on_vertices [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    (hedges : ∀ e ∈ F.leafEdges, χ' e = χ e)
    (hmiss_c : F.prime ∈ G.miss κ χ' F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ' l.vertex)
    (htriv_eq : F.lastColor ∈ G.miss κ χ F.center → F.lastColor ∈ G.miss κ χ' F.center) :
    G.IsVizingFan κ χ' F := by
  refine ⟨hF.nonempty, hF.center_not_mem, hF.leaves_nodup, hmiss_c, hmiss_l, hF.leaf_edges_mem,
    ?_, ?_, ?_⟩
  · have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    rw [hedges _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hpos, rfl⟩)]
    exact hF.first_uncolored
  · intro i hi
    rw [hedges _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)]
    exact hF.chain_color i hi
  · rcases hF.term_cond with htriv | hrep
    · exact Or.inl (htriv_eq htriv)
    · exact Or.inr hrep

theorem miss_eq_of_eq_on_incident [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {z : V}
    (h : ∀ e ∈ G.edges, z ∈ G.ends e → χ' e = χ e) :
    G.miss κ χ' z = G.miss κ χ z := by
  ext c
  simp only [EdgeGraph.mem_miss]
  constructor <;> rintro ⟨hb, hall⟩ <;> refine ⟨hb, fun e he hz => ?_⟩
  · rw [← h e he hz]; exact hall e he hz
  · rw [h e he hz]; exact hall e he hz

/-! ### Step 1: Trivial-fan activation preserves `ReduceInput` and establishes `ReduceInv` -/

/-- Activating a single trivial fan `F ∈ st.ℱ` preserves `ReduceInput` and shrinks `st.ℱ` to
`st.ℱ.erase F`, keeping `L = 0`, `pref = fun _ => []`, and `S = ∅`. -/
theorem activateTrivialFan_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinp : ReduceInput G κ st.χ α st.U st.ℱ)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    let st' := (activateTrivialFan G κ st F).1
    ReduceInput G κ st'.χ α st'.U st'.ℱ ∧
    st'.ℱ = st.ℱ.erase F ∧
    st'.U ⊆ st.U ∧
    st'.L = st.L ∧
    st'.pref = st.pref ∧
    st'.S = st.S ∧
    (∀ F' ∈ st'.ℱ, F'.IsTrivial G κ st'.χ ↔ F'.IsTrivial G κ st.χ) := by
  obtain ⟨eF, heF_prim, hFeF⟩ := hinp.matchesUEdges.1 F hFmem
  have heF_U : UComponent.edge eF ∈ st.U := (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1
  have hFA : G.IsUAvoiding κ st.χ st.U F := hinp.uAvoiding F hFmem
  have hF : G.IsVizingFan κ st.χ F := hFA.1
  have hvspec := EdgeGraph.vizing_spec hinp.isPartial hF
  have h59 := EdgeGraph.lemma_5_9 hinp.isPartial hinp.isSeparable heF_U hFA hFeF
  set χ₁ := (G.vizing κ st.χ F).1
  set q := G.vizingDamagedQuery κ st.χ F
  set U₁ := eraseFanUEdge st.U F
  have hU₁_eq : U₁ = st.U.erase (.edge eF) := eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF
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
    -- Note `findComponent U₁ q.1 q.2 = findComponent st.U q.1 q.2` on `U₁`?
    -- Actually, apply `h59.2.2` to `findComponent st.U q.1 q.2` directly or check `g.colorAt q.1 = some q.2`!
    have hres_U := EdgeGraph.findComponent_spec st.U q.1 q.2
    have hsome_U : EdgeGraph.findComponent st.U q.1 q.2 = some g := h59.2.2 _ hres_U g hg_dam
    have hgc : g.colorAt q.1 = some q.2 := (hres_U.1 g hsome_U).2
    have hU₁_sep : G.IsSeparable κ st.χ U₁ :=
      hinp.isSeparable.subset (hU₁_eq ▸ Finset.erase_subset _ _)
    have hsome_U₁ : EdgeGraph.findComponent U₁ q.1 q.2 = some g :=
      (EdgeGraph.findComponent_spec U₁ q.1 q.2).eq_some_of_mem hU₁_sep (hU₁_eq ▸ hgU₁) hgc
    simp only [U₂, hsome_U₁] at hg
    exact (Finset.mem_erase.mp hg).1 rfl
  have hU₂_sep : G.IsSeparable κ χ₁ U₂ :=
    ⟨hU₂_undam,
     fun g₁ h1 g₂ h2 => hinp.isSeparable.2.1 g₁ (hU₂_sub h1) g₂ (hU₂_sub h2),
     fun x g₁ h1 g₂ h2 => hinp.isSeparable.2.2 x g₁ (hU₂_sub h1) g₂ (hU₂_sub h2)⟩
  -- For any `F' ∈ st.ℱ.erase F`, `F'` is vertex-disjoint from `F`, so `χ₁` agrees with `st.χ`
  -- on EVERY edge incident to any vertex of `F'`!
  have hP_nil : G.vizingPath κ st.χ F = [] := by
    simp only [EdgeGraph.vizingPath, htriv, ↓reduceIte]
  have hmiss_disj : ∀ z, z ∉ F.vertexSet → G.miss κ χ₁ z = G.miss κ st.χ z := by
    intro z hz
    refine miss_eq_of_eq_on_incident fun e he hze => ?_
    refine vizing_eq_of_not_mem hinp.isPartial hF ?_ (by rw [hP_nil]; simp)
    intro hmem
    rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact hz (by simp)
    · exact hz (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
  have hedge_disj : ∀ F' ∈ st.ℱ.erase F, ∀ e ∈ F'.leafEdges, χ₁ e = st.χ e := by
    intro F' hF' e he
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hF'v := (hinp.uAvoiding F' hF'mem).1
    refine vizing_eq_of_not_mem hinp.isPartial hF ?_ (by rw [hP_nil]; simp)
    intro hmem
    rw [VizingFan.leafEdges, List.mem_map] at he hmem
    obtain ⟨l', hl', rfl⟩ := he
    obtain ⟨l, hl, heq⟩ := hmem
    have h1 := (hF'v.leaf_edges_mem l' hl').2
    have h2 := (hF.leaf_edges_mem l hl).2
    rw [heq] at h2
    have hc_mem : F'.center ∈ s(F.center, l.vertex) := by
      rw [← h2, h1]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hc_mem
    rcases hc_mem with hc | hc
    · exact Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet) (by simp [hc])
    · exact Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
        (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
  -- `g` removed by `findComponent U₁ q.1 q.2` cannot be any `e_{F'}` for `F' ∈ st.ℱ.erase F`!
  have hU₂_primed : ∀ F' ∈ st.ℱ.erase F, ∀ e' ∈ EdgeGraph.uEdgesOfColor st.U α,
      EdgeGraph.IsVizingFanOfUEdge F' e' → e' ∈ EdgeGraph.uEdgesOfColor U₂ α := by
    intro F' hF' e' he' hFe'
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have he'_ne_eF : UComponent.edge e' ≠ UComponent.edge eF := by
      intro heq
      have hee := UComponent.edge.inj heq
      subst hee
      have hc : F'.center = F.center := hFe'.1.trans hFeF.1.symm
      exact Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet) (by simp [hc])
    have he'_U₁ : UComponent.edge e' ∈ U₁ := by
      rw [hU₁_eq]; exact Finset.mem_erase.mpr ⟨he'_ne_eF, (EdgeGraph.mem_uEdgesOfColor.mp he').1⟩
    rw [EdgeGraph.mem_uEdgesOfColor]
    refine ⟨?_, (EdgeGraph.mem_uEdgesOfColor.mp he').2⟩
    dsimp only [U₂]
    rcases Option.eq_none_or_eq_some (EdgeGraph.findComponent U₁ q.1 q.2) with h | ⟨g, h⟩
    · rw [h]; exact he'_U₁
    · rw [h]; refine Finset.mem_erase.mpr ⟨?_, he'_U₁⟩
      intro heq
      subst heq
      have hgc := ((EdgeGraph.findComponent_spec U₁ q.1 q.2).1 _ h).2
      have hq1 : q.1 = F.center := by simp [q, EdgeGraph.vizingDamagedQuery, htriv]
      rw [hq1] at hgc
      simp only [UComponent.colorAt, UEdge.colorAt] at hgc
      split_ifs at hgc with hcf
      have hc : F'.center = F.center := hFe'.1.trans hcf.symm
      exact Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet) (by simp [hc])
  -- Assemble all conclusions!
  have hst' : (activateTrivialFan G κ st F).1 =
      ⟨χ₁, U₂, st.ℱ.erase F, st.L, st.pref, st.S, Function.update st.removedAt F (some st.L)⟩ := rfl
  dsimp only
  rw [hst']
  refine ⟨⟨hvspec.1.1, hU₂_sep, ⟨?_, ?_, ?_⟩⟩, rfl, hU₂_sub, rfl, rfl, rfl, ?_⟩
  · -- `uAvoiding`
    intro F' hF'
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hFA' := hinp.uAvoiding F' hF'mem
    have hF'v := hFA'.1
    have hc_not : F'.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
    have hl_not : ∀ l ∈ F'.leaves, l.vertex ∉ F.vertexSet := fun l hl =>
      Finset.disjoint_left.mp hvd (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hF'_new : G.IsVizingFan κ χ₁ F' :=
      isVizingFan_of_agree_on_vertices hF'v (hedge_disj F' hF')
        (by rw [hmiss_disj _ hc_not]; exact hF'v.prime_miss)
        (fun l hl => by rw [hmiss_disj _ (hl_not l hl)]; exact hF'v.leaf_color_miss l hl)
        (fun h => by rw [hmiss_disj _ hc_not]; exact h)
    refine ⟨hF'_new, fun l hl => ?_⟩
    rw [hmiss_disj _ (hl_not l hl)]
    have hav := Finset.mem_sdiff.mp (hFA'.2 l hl)
    exact Finset.mem_sdiff.mpr ⟨hav.1, fun h => hav.2 (assignedColors_subset_of_subset hU₂_sub _ h)⟩
  · -- `vertexDisjoint`
    intro F₁ h1 F₂ h2 hne
    exact hinp.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  · -- `matchesUEdges`
    refine ⟨?_, ?_⟩
    · intro F' hF'
      obtain ⟨e', he', hFe'⟩ := hinp.matchesUEdges.1 F' (Finset.mem_of_mem_erase hF')
      exact ⟨e', hU₂_primed F' hF' e' he' hFe', hFe'⟩
    · intro e' he'
      have he'_old : e' ∈ EdgeGraph.uEdgesOfColor st.U α :=
        EdgeGraph.mem_uEdgesOfColor.mpr ⟨hU₂_sub (EdgeGraph.mem_uEdgesOfColor.mp he').1, (EdgeGraph.mem_uEdgesOfColor.mp he').2⟩
      obtain ⟨F', hF'mem, hFe'⟩ := hinp.matchesUEdges.2 e' he'_old
      have hne' : F' ≠ F := by
        intro heq; subst heq
        have h1 := F'.uEdge?_eq_some_of_isVizingFanOfUEdge hFe'
        have h2 := F'.uEdge?_eq_some_of_isVizingFanOfUEdge hFeF
        rw [h1] at h2
        have hee := Option.some.inj h2
        subst hee
        have hmem := hU₂_sub_U₁ (EdgeGraph.mem_uEdgesOfColor.mp he').1
        rw [hU₁_eq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      exact ⟨F', Finset.mem_erase.mpr ⟨hne', hF'mem⟩, hFe'⟩
  · -- triviality unchanged for `F' ∈ st.ℱ.erase F`
    intro F' hF'
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hc_not : F'.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
    simp only [VizingFan.IsTrivial, hmiss_disj _ hc_not]

/-- Scanning a list `l` with `activateTrivialFansList` preserves `ReduceInput` and leaves no
trivial fan from `l` in `ℱ`. -/
theorem activateTrivialFansList_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} (l : List (VizingFan V E)) :
    ∀ {st : ReduceState V E},
      ReduceInput G κ st.χ α st.U st.ℱ →
      let st' := (activateTrivialFansList G κ st l).1
      ReduceInput G κ st'.χ α st'.U st'.ℱ ∧
      st'.ℱ ⊆ st.ℱ ∧
      st'.U ⊆ st.U ∧
      st'.L = st.L ∧
      st'.pref = st.pref ∧
      st'.S = st.S ∧
      (∀ F ∈ st'.ℱ, F ∈ l → ¬ F.IsTrivial G κ st'.χ) ∧
      (∀ F ∈ st'.ℱ, F.IsTrivial G κ st'.χ ↔ F.IsTrivial G κ st.χ) := by
  induction l with
  | nil =>
    intro st hinp
    exact ⟨hinp, Finset.Subset.refl _, Finset.Subset.refl _, rfl, rfl, rfl,
      fun _ _ h => absurd h (List.not_mem_nil), fun _ _ => Iff.rfl⟩
  | cons F rest ih =>
    intro st hinp
    dsimp only [activateTrivialFansList]
    by_cases hcond : F ∈ st.ℱ ∧ F.IsTrivial G κ st.χ
    · simp only [hcond, and_self, ↓reduceIte]
      have hstep := activateTrivialFan_preserves hinp hcond.1 hcond.2
      have hrest := ih hstep.1
      refine ⟨hrest.1, Finset.Subset.trans hrest.2.1 (hstep.2.1 ▸ Finset.erase_subset _ _),
        Finset.Subset.trans hrest.2.2.1 hstep.2.2.1,
        hrest.2.2.2.1.trans hstep.2.2.2.1,
        hrest.2.2.2.2.1.trans hstep.2.2.2.2.1,
        hrest.2.2.2.2.2.1.trans hstep.2.2.2.2.2.1, ?_, ?_⟩
      · intro F' hF' hmem
        rcases List.mem_cons.mp hmem with rfl | hmem_rest
        · have h1 := hrest.2.1 hF'
          rw [hstep.2.1] at h1
          exact absurd rfl (Finset.mem_erase.mp h1).1
        · exact hrest.2.2.2.2.2.2.1 F' hF' hmem_rest
      · intro F' hF'
        exact (hrest.2.2.2.2.2.2.2 F' hF').trans (hstep.2.2.2.2.2.2 F' (hrest.2.1 hF'))
    · simp only [hcond, ↓reduceIte]
      have hrest := ih hinp
      refine ⟨hrest.1, hrest.2.1, hrest.2.2.1, hrest.2.2.2.1, hrest.2.2.2.2.1, hrest.2.2.2.2.2.1,
        ?_, hrest.2.2.2.2.2.2.2⟩
      intro F' hF' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem_rest
      · intro htriv'
        have htriv := (hrest.2.2.2.2.2.2.2 F' hF').mp htriv'
        exact hcond ⟨hrest.2.1 hF', htriv⟩
      · exact hrest.2.2.2.2.2.2.1 F' hF' hmem_rest

/-- **Base case of Lemma 7.7 and Lemma 7.8**: after step 1 of `Reduce-U-Edges`
(`activateTrivialFans` on `initReduceState χ U ℱ`), `ReduceInv` (hence Invariant 7.5) and
Invariant 7.6 (`|P_F| = 0 = L`) both hold. -/
theorem activateTrivialFans_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let st₁ := (activateTrivialFans G κ (initReduceState χ U ℱ)).1
    ReduceInv G κ α st₁ ∧ Invariant7_6 st₁ ∧ st₁.L = 0 ∧ st₁.ℱ ⊆ ℱ := by
  have h := activateTrivialFansList_inv (st := initReduceState χ U ℱ)
    (initReduceState χ U ℱ).ℱ.toList hinp
  dsimp only [activateTrivialFans]
  set st₁ := (activateTrivialFansList G κ (initReduceState χ U ℱ)
    (initReduceState χ U ℱ).ℱ.toList).1
  have hL : st₁.L = 0 := h.2.2.2.1
  have hpref : st₁.pref = fun _ => [] := h.2.2.2.2.1
  have hS : st₁.S = ∅ := h.2.2.2.2.2.1
  refine ⟨⟨h.1.isPartial, ?_, h.1.matchesUEdges, ?_, ?_, ?_⟩, ?_, hL, h.2.1⟩
  · refine ⟨?_, ?_, ?_, h.1.isSeparable,
      h.1.matchesUEdges.card_eq h.1.vertexDisjoint, h.1.uAvoiding, h.1.vertexDisjoint⟩
    · intro F _; simp [hpref]
    · intro F₁ _ F₂ _ _; simp [hpref]
    · ext e; simp [hS, hpref]
  · intro F hF
    exact h.2.2.2.2.2.2.1 F hF (Finset.mem_toList.mpr (h.2.1 hF))
  · intro F₁ h1 F₂ h2 hne
    simp only [hpref, walkVerticesFrom, List.mem_singleton]
    intro heq
    exact Finset.disjoint_left.mp (h.1.vertexDisjoint.disjoint_vertexSet h1 h2 hne)
      (by simp : F₁.center ∈ F₁.vertexSet) (by simp [heq])
  · intro F _; simp [hpref]
  · intro F _; simp [hpref, hL]

end Vizing
