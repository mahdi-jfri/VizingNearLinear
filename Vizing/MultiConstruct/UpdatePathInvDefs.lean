module

public import Vizing.MultiConstruct.UpdatePathTrunc
public import Vizing.ConstructUFans.UpdatePathInvDefs

/-!
# Strengthened Invariant 7.5, Invariant 7.6, and trivial-fan base case (Appendix A.3, Section 7.2)

This file defines:
* **Strengthened Invariant 7.5** (`MultiInvariant7_5`, `vizing-for-multi.tex:153`,
  `build-ufans.tex:124–133`): Condition 2 is strengthened from "pairwise edge-disjoint" to
  **no two edges in distinct prefix paths `{P_F}_{F ∈ ℱ}` are parallel** (`G.ends e₁ ≠ G.ends e₂`,
  which implies edge-disjointness via `pref_edge_disjoint`).
* **Invariant 7.6** (`MultiInvariant7_6`, `build-ufans.tex:135–137`).
* `MultiReduceInv` (full inductive invariant maintained throughout multigraph `Reduce-U-Edges`,
  including `centers_disjoint_prefs`, non-triviality, and `|P_F| ≤ L`) and `MultiRoundInv`.
* Preservation of `MultiReduceInput` and establishment of `MultiReduceInv` + `MultiInvariant7_6`
  after activating all trivial multigraph Vizing fans in Phase 0 (`activateTrivialMultiFans_inv`).
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Strengthened Invariant 7.5, Invariant 7.6, and inductive state invariants -/

/-- **Strengthened Invariant 7.5** (`vizing-for-multi.tex:153`, `build-ufans.tex:124–133`):
1. For each `F ∈ ℱ`, `P_F` is the length-`|P_F|` prefix of `G.multiVizingPath κ st.χ F`.
2. **(Strengthened for multigraphs)** No two edges in distinct prefix paths `{P_F}_{F ∈ ℱ}` are
   equal or parallel (`G.ends e₁ ≠ G.ends e₂`).
3. `S` is the union of all edges in `{P_F}_{F ∈ ℱ}`.
4. `U` is separable and `|ℱ| = |E_α(U)|`.
5. The multigraph Vizing fans in `ℱ` are `U`-avoiding and vertex-disjoint. -/
structure MultiInvariant7_5 [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ μ α : ℕ) (st : MultiReduceState V E) : Prop where
  pref_is_prefix : ∀ F ∈ st.ℱ,
    (st.pref F).length ≤ (G.multiVizingPath κ st.χ F).length ∧
    st.pref F = (G.multiVizingPath κ st.χ F).take (st.pref F).length
  pref_not_parallel : ∀ F₁ ∈ st.ℱ, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
    ∀ e₁ ∈ st.pref F₁, ∀ e₂ ∈ st.pref F₂, G.ends e₁ ≠ G.ends e₂
  S_eq_union : st.S = st.ℱ.biUnion fun F => (st.pref F).toFinset
  isSeparable : G.IsSeparable κ st.χ st.U
  card_eq : st.ℱ.card = (EdgeGraph.uEdgesOfColor st.U α).card
  uAvoiding : ∀ F ∈ st.ℱ, G.IsMultiUAvoiding κ μ st.χ st.U F
  vertexDisjoint : MultiFansVertexDisjoint st.ℱ

/-- Strengthened Condition 2 (`pref_not_parallel`) implies pairwise edge-disjointness of `{P_F}`. -/
theorem MultiInvariant7_5.pref_edge_disjoint [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (h : MultiInvariant7_5 G κ μ α st)
    {F₁ F₂ : MultiVizingFan V E} (h1 : F₁ ∈ st.ℱ) (h2 : F₂ ∈ st.ℱ) (hne : F₁ ≠ F₂) :
    Disjoint (st.pref F₁).toFinset (st.pref F₂).toFinset := by
  rw [Finset.disjoint_left]
  intro e he1 he2
  exact h.pref_not_parallel F₁ h1 F₂ h2 hne e (List.mem_toFinset.mp he1) e
    (List.mem_toFinset.mp he2) rfl

/-- **Invariant 7.6** (`build-ufans.tex:135–137`): at the start of each round, `|P_F| = L` for all
`F ∈ ℱ`. -/
def MultiInvariant7_6 (st : MultiReduceState V E) : Prop :=
  ∀ F ∈ st.ℱ, (st.pref F).length = st.L

/-- Full inductive invariant maintained after trivial-fan activation and after every `Update-Path`
call in multigraph `Reduce-U-Edges`. -/
structure MultiReduceInv [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ μ α : ℕ) (st : MultiReduceState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  inv75 : MultiInvariant7_5 G κ μ α st
  matchesUEdges : MultiFansMatchUEdges st.U α st.ℱ
  nonTrivial : ∀ F ∈ st.ℱ, ¬ F.IsTrivial G κ st.χ
  centers_disjoint_prefs : ∀ F₁ ∈ st.ℱ, ∀ F₂ ∈ st.ℱ, F₁ ≠ F₂ →
    F₂.center ∉ walkVerticesFrom G F₁.center (st.pref F₁)
  pref_le_L : ∀ F ∈ st.ℱ, (st.pref F).length ≤ st.L

/-- Auxiliary invariant during `multiReduceRoundList G κ st rest` in round `st.L ≥ 1`. -/
def MultiRoundInv (st : MultiReduceState V E) (rest : List (MultiVizingFan V E)) : Prop :=
  1 ≤ st.L ∧
  (∀ F ∈ st.ℱ, F ∈ rest → (st.pref F).length = st.L - 1) ∧
  (∀ F ∈ st.ℱ, F ∉ rest → (st.pref F).length = st.L)

/-! ### Helper lemmas for `eraseMultiFanUEdge` and `IsMultiVizingFan` -/

theorem eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {F : MultiVizingFan V E} {e : UEdge V E}
    (hFe : EdgeGraph.IsMultiVizingFanOfUEdge F e) :
    eraseMultiFanUEdge U F = U.erase (.edge e) := by
  simp [eraseMultiFanUEdge, F.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe]

/-- If `χ'` agrees with `χ` on all fan edges of `F`, keeps `miss(F.center)` unchanged, and does not
shrink `miss` at any leaf of `F`, then `F` remains a valid multigraph Vizing fan under `χ'`. -/
theorem isMultiVizingFan_of_agree_on_vertices [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ χ' : E → Option ℕ} {F : MultiVizingFan V E} (hF : G.IsMultiVizingFan κ μ χ F)
    (hedges : ∀ e ∈ F.leafEdges, χ' e = χ e)
    (hmiss_c : G.miss κ χ' F.center = G.miss κ χ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ' l.vertex) :
    G.IsMultiVizingFan κ μ χ' F := by
  refine ⟨hF.nonempty, hF.center_not_mem, hF.leaves_nodup,
    hmiss_c ▸ hF.prime_miss, hmiss_l, hF.leaf_colors_card, hF.leaf_edges_mem, ?_, ?_, ?_,
    hF.init_pairwise_disjoint, hmiss_c ▸ hF.term_cond⟩
  · have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    rw [hedges _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hpos, rfl⟩)]
    exact hF.first_uncolored
  · intro i hi hpos
    rw [hedges _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩)]
    exact hF.parent_spec i hi hpos
  · intro i hi
    rw [hmiss_c]; exact hF.init_disjoint_miss i hi

/-- Under `MultiReduceInv`, every single prefix path `st.pref F` has pairwise distinct endpoint pairs. -/
theorem MultiReduceInv.pref_ends_inj [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st) {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ)
    {e₁ e₂ : E} (h1 : e₁ ∈ st.pref F) (h2 : e₂ ∈ st.pref F) (heq : G.ends e₁ = G.ends e₂) :
    e₁ = e₂ := by
  have hF := (hinv.inv75.uAvoiding F hFmem).1
  have hnt := hinv.nonTrivial F hFmem
  obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hinv.isPartial hF hnt
  have hPF_eq := (hinv.inv75.pref_is_prefix F hFmem).2
  rw [hPF_eq] at h1 h2
  exact hP_spec.1.1.eq_of_mem_of_ends_eq (List.mem_of_mem_take h1) (List.mem_of_mem_take h2) heq

/-! ### Phase 0: Trivial-fan activation preserves `MultiReduceInput` and establishes `MultiReduceInv` -/

/-- Activating a single trivial multigraph fan `F ∈ st.ℱ` preserves `MultiReduceInput` and shrinks
`st.ℱ` to `st.ℱ.erase F`. -/
theorem activateTrivialMultiFan_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinp : MultiReduceInput G κ μ st.χ α st.U st.ℱ)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    let st' := (activateTrivialMultiFan G κ st F).1
    MultiReduceInput G κ μ st'.χ α st'.U st'.ℱ ∧
    st'.ℱ = st.ℱ.erase F ∧
    st'.U ⊆ st.U ∧
    st'.L = st.L ∧
    st'.pref = st.pref ∧
    st'.S = st.S ∧
    (∀ F' ∈ st'.ℱ, F'.IsTrivial G κ st'.χ ↔ F'.IsTrivial G κ st.χ) := by
  obtain ⟨eF, heF_prim, hFeF⟩ := hinp.matchesUEdges.1 F hFmem
  have heF_U : UComponent.edge eF ∈ st.U := (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1
  have hFA : G.IsMultiUAvoiding κ μ st.χ st.U F := hinp.uAvoiding F hFmem
  have hF : G.IsMultiVizingFan κ μ st.χ F := hFA.1
  have hvspec := G.multiVizing_spec hinp.isPartial hF
  have hA6 := G.lemma_A_6 hinp.isPartial hinp.isSeparable heF_U hFA hFeF
  set χ₁ := (G.multiVizing κ st.χ F).1
  set q := G.multiVizingDamagedQuery κ st.χ F
  set U₁ := eraseMultiFanUEdge st.U F
  have hU₁_eq : U₁ = st.U.erase (.edge eF) :=
    eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF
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
      hinp.isSeparable.subset (hU₁_eq ▸ Finset.erase_subset _ _)
    have hsome_U₁ : EdgeGraph.findComponent U₁ q.1 q.2 = some g :=
      (EdgeGraph.findComponent_spec U₁ q.1 q.2).eq_some_of_mem hU₁_sep (hU₁_eq ▸ hgU₁) hgc
    simp only [U₂, hsome_U₁] at hg
    exact (Finset.mem_erase.mp hg).1 rfl
  have hU₂_sep : G.IsSeparable κ χ₁ U₂ :=
    ⟨hU₂_undam,
     fun g₁ h1 g₂ h2 => hinp.isSeparable.2.1 g₁ (hU₂_sub h1) g₂ (hU₂_sub h2),
     fun x g₁ h1 g₂ h2 => hinp.isSeparable.2.2 x g₁ (hU₂_sub h1) g₂ (hU₂_sub h2)⟩
  have hP_nil : G.multiVizingPath κ st.χ F = [] := by
    simp only [EdgeGraph.multiVizingPath, htriv, ↓reduceIte]
  have hmiss_disj : ∀ z, z ∉ F.vertexSet → G.miss κ χ₁ z = G.miss κ st.χ z := by
    intro z hz
    refine miss_eq_of_eq_on_incident fun e he hze => ?_
    refine multiVizing_eq_of_not_mem hF ?_ (by rw [hP_nil]; simp)
    intro hmem
    rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · exact hz (by simp)
    · exact hz (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
  have hedge_disj : ∀ F' ∈ st.ℱ.erase F, ∀ e ∈ F'.leafEdges, χ₁ e = st.χ e := by
    intro F' hF' e he
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hF'v := (hinp.uAvoiding F' hF'mem).1
    refine multiVizing_eq_of_not_mem hF ?_ (by rw [hP_nil]; simp)
    intro hmem
    rw [MultiVizingFan.leafEdges, List.mem_map] at he hmem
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
        (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
  have hU₂_primed : ∀ F' ∈ st.ℱ.erase F, ∀ e' ∈ EdgeGraph.uEdgesOfColor st.U α,
      EdgeGraph.IsMultiVizingFanOfUEdge F' e' → e' ∈ EdgeGraph.uEdgesOfColor U₂ α := by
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
      intro heq; subst heq
      have hgc := ((EdgeGraph.findComponent_spec U₁ q.1 q.2).1 _ h).2
      have hq1 : q.1 = F.center := by simp [q, EdgeGraph.multiVizingDamagedQuery, htriv]
      rw [hq1] at hgc
      simp only [UComponent.colorAt, UEdge.colorAt] at hgc
      split_ifs at hgc with hcf
      have hc : F'.center = F.center := hFe'.1.trans hcf.symm
      exact Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet) (by simp [hc])
  have hst' : (activateTrivialMultiFan G κ st F).1 =
      ⟨χ₁, U₂, st.ℱ.erase F, st.L, st.pref, st.S, Function.update st.removedAt F (some st.L)⟩ := rfl
  dsimp only
  rw [hst']
  refine ⟨⟨hvspec.1.1, hU₂_sep, ⟨?_, ?_, ?_⟩⟩, rfl, hU₂_sub, rfl, rfl, rfl, ?_⟩
  · intro F' hF'
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hFA' := hinp.uAvoiding F' hF'mem
    have hF'v := hFA'.1
    have hc_not : F'.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
    have hl_not : ∀ l ∈ F'.leaves, l.vertex ∉ F.vertexSet := fun l hl =>
      Finset.disjoint_left.mp hvd (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    have hF'_new : G.IsMultiVizingFan κ μ χ₁ F' :=
      isMultiVizingFan_of_agree_on_vertices hF'v (hedge_disj F' hF') (hmiss_disj _ hc_not)
        (fun l hl => by rw [hmiss_disj _ (hl_not l hl)]; exact hF'v.leaf_colors_miss l hl)
    refine ⟨hF'_new, fun l hl c hc => ?_⟩
    rw [hmiss_disj _ (hl_not l hl)]
    have hav := Finset.mem_sdiff.mp (hFA'.2 l hl hc)
    exact Finset.mem_sdiff.mpr ⟨hav.1, fun h => hav.2 (assignedColors_subset_of_subset hU₂_sub _ h)⟩
  · intro F₁ h1 F₂ h2 hne
    exact hinp.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  · refine ⟨?_, ?_⟩
    · intro F' hF'
      obtain ⟨e', he', hFe'⟩ := hinp.matchesUEdges.1 F' (Finset.mem_of_mem_erase hF')
      exact ⟨e', hU₂_primed F' hF' e' he' hFe', hFe'⟩
    · intro e' he'
      have he'_old : e' ∈ EdgeGraph.uEdgesOfColor st.U α :=
        EdgeGraph.mem_uEdgesOfColor.mpr
          ⟨hU₂_sub (EdgeGraph.mem_uEdgesOfColor.mp he').1, (EdgeGraph.mem_uEdgesOfColor.mp he').2⟩
      obtain ⟨F', hF'mem, hFe'⟩ := hinp.matchesUEdges.2 e' he'_old
      have hne' : F' ≠ F := by
        intro heq; subst heq
        have h1 := F'.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFe'
        have h2 := F'.uEdge?_eq_some_of_isMultiVizingFanOfUEdge hFeF
        rw [h1] at h2
        have hee := Option.some.inj h2
        subst hee
        have hmem := hU₂_sub_U₁ (EdgeGraph.mem_uEdgesOfColor.mp he').1
        rw [hU₁_eq] at hmem
        exact (Finset.mem_erase.mp hmem).1 rfl
      exact ⟨F', Finset.mem_erase.mpr ⟨hne', hF'mem⟩, hFe'⟩
  · intro F' hF'
    obtain ⟨hne', hF'mem⟩ := Finset.mem_erase.mp hF'
    have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'mem hFmem hne'
    have hc_not : F'.center ∉ F.vertexSet :=
      Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
    simp only [MultiVizingFan.IsTrivial, hmiss_disj _ hc_not]

/-- Scanning a list `l` with `activateTrivialMultiFansList` preserves `MultiReduceInput` and leaves
no trivial fan from `l` in `ℱ`. -/
theorem activateTrivialMultiFansList_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} (l : List (MultiVizingFan V E)) :
    ∀ {st : MultiReduceState V E},
      MultiReduceInput G κ μ st.χ α st.U st.ℱ →
      let st' := (activateTrivialMultiFansList G κ st l).1
      MultiReduceInput G κ μ st'.χ α st'.U st'.ℱ ∧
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
    dsimp only [activateTrivialMultiFansList]
    by_cases hcond : F ∈ st.ℱ ∧ F.IsTrivial G κ st.χ
    · simp only [hcond, and_self, ↓reduceIte]
      have hstep := activateTrivialMultiFan_preserves hinp hcond.1 hcond.2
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

/-- **Base case of multigraph Lemma 7.7 and Lemma 7.8**: after Phase 0 (`activateTrivialMultiFans`
on `initMultiReduceState χ U ℱ`), `MultiReduceInv` (hence Strengthened Invariant 7.5) and
`MultiInvariant7_6` (`|P_F| = 0 = L`) both hold. -/
theorem activateTrivialMultiFans_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    let st₁ := (activateTrivialMultiFans G κ (initMultiReduceState χ U ℱ)).1
    MultiReduceInv G κ μ α st₁ ∧ MultiInvariant7_6 st₁ ∧ st₁.L = 0 ∧ st₁.ℱ ⊆ ℱ := by
  have h := activateTrivialMultiFansList_inv (st := initMultiReduceState χ U ℱ)
    (initMultiReduceState χ U ℱ).ℱ.toList hinp
  dsimp only [activateTrivialMultiFans]
  set st₁ := (activateTrivialMultiFansList G κ (initMultiReduceState χ U ℱ)
    (initMultiReduceState χ U ℱ).ℱ.toList).1
  have hL : st₁.L = 0 := h.2.2.2.1
  have hpref : st₁.pref = fun _ => [] := h.2.2.2.2.1
  have hS : st₁.S = ∅ := h.2.2.2.2.2.1
  refine ⟨⟨h.1.isPartial, ?_, h.1.matchesUEdges, ?_, ?_, ?_⟩, ?_, hL, h.2.1⟩
  · refine ⟨?_, ?_, ?_, h.1.isSeparable,
      h.1.matchesUEdges.card_eq h.1.vertexDisjoint, h.1.uAvoiding, h.1.vertexDisjoint⟩
    · intro F _; simp [hpref]
    · intro F₁ _ F₂ _ _ e₁ he₁; simp [hpref] at he₁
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
