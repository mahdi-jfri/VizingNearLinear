module

public import Vizing.MultiConstruct.PrunePre
public import Vizing.MultiConstructProg.MultiFanPoolDef
public import Vizing.DS9.UCompOps

/-!
# Pure `V = ℕ` Model Lemmas for Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PruneModel.lean`)

Provides the `[Fintype V]`-free, `V = ℕ`, `Finset (MultiVizingFan ℕ ℕ)` inductive invariant
`MultiPruneProgInv` and per-case transition lemmas (Disjoint, Case 1, Case 2, Case 3 rotation,
Case 3a u-fan insertion, Case 3b `β = α` edge coloring) for `multiPruneVizingFansProg`, built
directly on `Vizing/MultiConstruct/PruneHelpers.lean` and `Vizing/MultiConstruct/PrunePre.lean`.

Also proves:
* `MultiPruneProgInv.to_isGoodMultiFanSet`: at loop exit (`remaining = []`), `MultiPruneProgInv`
  yields `EdgeGraph.IsGoodMultiFanSet G κ μ χ U α ℱ` (multigraph Lemmas 7.1–7.3).
* `multiFanMeta` preservation across all transitions (since no edge incident to surviving fans
  in `ℱ` is modified).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open Vizing.EdgeGraph Vizing.DS9 Vizing.Sec7Prog

/-! ### Canonical u-edge of a multigraph Vizing fan -/

/-- The u-edge `(F.center, firstV, firstE, F.prime)` associated to a multigraph Vizing fan `F`. -/
def multiFanUEdge (F : MultiVizingFan ℕ ℕ) : UEdge ℕ ℕ :=
  ⟨F.center, (F.leaves.headD ⟨0, 0, ∅, 0⟩).vertex, (F.leaves.headD ⟨0, 0, ∅, 0⟩).edge, F.prime⟩

theorem multiFanUEdge_eq_of_isMultiVizingFanOfUEdge {F : MultiVizingFan ℕ ℕ} {e : UEdge ℕ ℕ}
    (h : IsMultiVizingFanOfUEdge F e) : multiFanUEdge F = e := by
  obtain ⟨h1, h2, hne, h3, h4⟩ := h
  cases hl : F.leaves with
  | nil => exact absurd hl hne
  | cons a rest =>
    cases e with
    | mk ec el ee eco =>
      simp only [multiFanUEdge, hl, List.headD_cons, UEdge.mk.injEq]
      have hv : a.vertex = el := by simpa [MultiVizingFan.firstVertex, hl] using h3
      have he : a.edge = ee := by simpa [MultiVizingFan.firstEdge, hl] using h4
      exact ⟨h1, hv, he, h2⟩

theorem multiFanUEdge_inj_of_vertexDisjoint {ℱ : Finset (MultiVizingFan ℕ ℕ)}
    (hdisj : MultiFansVertexDisjoint ℱ) {F₁ F₂ : MultiVizingFan ℕ ℕ}
    (h1 : F₁ ∈ ℱ) (h2 : F₂ ∈ ℱ) (heq : multiFanUEdge F₁ = multiFanUEdge F₂) : F₁ = F₂ := by
  by_contra hne
  have hc : F₁.center = F₂.center := congrArg UEdge.center heq
  exact hdisj F₁ h1 F₂ h2 hne F₁.center (by simp [MultiVizingFan.vertices])
    (by rw [hc]; simp [MultiVizingFan.vertices])

theorem isMultiVizingFan_length_le_deg {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F) :
    F.leaves.length ≤ G.deg F.center := by
  have hnd : F.leafEdges.Nodup := hF.leafEdges_nodup
  have hsub : F.leafEdges.toFinset ⊆ G.edges.filter (fun e => F.center ∈ G.ends e) := by
    intro e he
    rw [List.mem_toFinset, MultiVizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hm := hF.leaf_edges_mem l hl
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2 ▸ Sym2.mem_mk_left _ _⟩
  calc F.leaves.length = F.leafEdges.length := by simp [MultiVizingFan.leafEdges]
    _ = F.leafEdges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (G.edges.filter (fun e => F.center ∈ G.ends e)).card := Finset.card_le_card hsub
    _ = G.deg F.center := rfl

/-! ### `MultiPruneProgInv`: loop invariant for `multiPruneVizingFansProg` -/

/-- Inductive invariant of the main loop of `multiPruneVizingFansProg` on `G : EdgeGraph ℕ ℕ`
after scanning `processed` of the non-parallel `α`-primed u-edges returned by Step 0 (with
`remaining` left to scan). -/
structure MultiPruneProgInv (G : EdgeGraph ℕ ℕ) (κ μ α : ℕ)
    (χ₀ : ℕ → Option ℕ) (U₀ : Finset (UComponent ℕ ℕ))
    (processed remaining : List (UEdge ℕ ℕ))
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (MultiVizingFan ℕ ℕ))
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) : Prop where
  isPartial : G.IsPartialColoring κ χ
  sep : G.IsSeparable κ χ U
  rem_mem : ∀ e ∈ remaining, UComponent.edge e ∈ U
  uEdges_sub : uEdges U ⊆ uEdges U₀
  no_parallel_α : ∀ e₁ ∈ uEdgesOfColor U α, ∀ e₂ ∈ uEdgesOfColor U α,
    e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge
  fans_valid : ∀ F ∈ ℱ,
    G.IsMultiUAvoiding κ μ χ U F ∧ IsMultiVizingFanOfUEdge F (multiFanUEdge F) ∧
    multiFanUEdge F ∈ uEdgesOfColor U α ∧ multiFanUEdge F ∈ processed
  fans_disj : MultiFansVertexDisjoint ℱ
  fans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor U α → ∃ F ∈ ℱ, multiFanUEdge F = e
  meta_ok : ∀ F ∈ ℱ, fMeta F = multiFanMeta G κ χ F
  uncol_le : (G.uncolored χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ).card)) +
      (uEdges U).card

theorem multiPruneProgInv_init {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ χ₁ : ℕ → Option ℕ} {U₀ U₁ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    (hχ₁ : G.IsPartialColoring κ χ₁) (hU₁ : G.IsSeparable κ χ₁ U₁)
    (hes : ∀ e ∈ es, e ∈ uEdgesOfColor U₁ α)
    (hsub : uEdges U₁ ⊆ uEdges U₀)
    (hnopar : ∀ e₁ ∈ uEdgesOfColor U₁ α, ∀ e₂ ∈ uEdgesOfColor U₁ α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge)
    (huncol : (G.uncolored χ₁).card ≤ (G.uncolored χ₀).card)
    (hcc : ∀ γ, G.colorCount χ₁ γ ≤
      G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₁).card))
    (hpot : 3 * (uFans U₀).card + (uEdges U₀).card ≤
      3 * ((uFans U₁).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₁).card)) +
        (uEdges U₁).card)
    (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ) :
    MultiPruneProgInv G κ μ α χ₀ U₀ [] es χ₁ U₁ ∅ fMeta :=
  { isPartial := hχ₁
    sep := hU₁
    rem_mem := fun e he => (mem_uEdgesOfColor.mp (hes e he)).1
    uEdges_sub := hsub
    no_parallel_α := hnopar
    fans_valid := fun _ h => absurd h (Finset.notMem_empty _)
    fans_disj := fun _ h => absurd h (Finset.notMem_empty _)
    fans_cover := fun _ h => by simp at h
    meta_ok := fun _ h => absurd h (Finset.notMem_empty _)
    uncol_le := huncol
    colorCount_le := hcc
    pot_le := hpot }

theorem MultiPruneProgInv.to_isGoodMultiFanSet {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ U₁ : Finset (UComponent ℕ ℕ)} {es : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {ℱ : Finset (MultiVizingFan ℕ ℕ)}
    {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ es [] χ U ℱ fMeta)
    (hU_sub_U₁ : uEdges U ⊆ uEdges U₁)
    (hes_cover : ∀ e ∈ uEdgesOfColor U₁ α, e ∈ es) :
    G.IsGoodMultiFanSet κ μ χ U α ℱ := by
  refine
    { uAvoiding := fun F hF => (hinv.fans_valid F hF).1
      vertexDisjoint := hinv.fans_disj
      matchesUEdges := ⟨?_, ?_⟩ }
  · intro F hF
    have hv := hinv.fans_valid F hF
    exact ⟨multiFanUEdge F, hv.2.2.1, hv.2.1⟩
  · intro e he
    have he1 : e ∈ uEdgesOfColor U₁ α := uEdgesOfColor_mono hU_sub_U₁ he
    obtain ⟨F, hF, hFeq⟩ := hinv.fans_cover e (hes_cover e he1) he
    exact ⟨F, hF, hFeq ▸ (hinv.fans_valid F hF).2.1⟩

/-! ### Private local helpers -/

private theorem isSeparable_rotateMultiFan_erase {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent ℕ ℕ)} (hU : G.IsSeparable κ χ U)
    {e : UEdge ℕ ℕ} (heU : UComponent.edge e ∈ U)
    {F : MultiVizingFan ℕ ℕ} (hFA : G.IsMultiUAvoiding κ μ χ U F)
    (hFe : IsMultiVizingFanOfUEdge F e)
    {i : ℕ} (hi : i < F.leaves.length) :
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

private theorem fans_erase_cover {ℱ : Finset (MultiVizingFan ℕ ℕ)} {processed : List (UEdge ℕ ℕ)}
    {U U' : Finset (UComponent ℕ ℕ)} {α : ℕ} {e_i : UEdge ℕ ℕ} {F_j : MultiVizingFan ℕ ℕ}
    (hfans_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor U α → ∃ F ∈ ℱ, multiFanUEdge F = e)
    (hU'_edges : uEdges U' = ((uEdges U).erase e_i).erase (multiFanUEdge F_j)) :
    ∀ e ∈ processed ++ [e_i], e ∈ uEdgesOfColor U' α →
      ∃ F ∈ ℱ.erase F_j, multiFanUEdge F = e := by
  intro e he_proc he_U'
  have he_mem : e ∈ uEdges U' := (Finset.mem_filter.mp he_U').1
  rw [hU'_edges, Finset.mem_erase, Finset.mem_erase] at he_mem
  obtain ⟨hne_j, hne_i, he_U⟩ := he_mem
  rw [List.mem_append, List.mem_singleton] at he_proc
  have he_p : e ∈ processed := he_proc.resolve_right hne_i
  have he_U_α : e ∈ uEdgesOfColor U α :=
    mem_uEdgesOfColor.mpr ⟨mem_uEdges.mp he_U, (mem_uEdgesOfColor.mp he_U').2⟩
  obtain ⟨F, hF, hFeq⟩ := hfans_cover e he_p he_U_α
  refine ⟨F, Finset.mem_erase.mpr ⟨fun h => hne_j (hFeq ▸ congrArg multiFanUEdge h), hF⟩, hFeq⟩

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

private theorem no_parallel_of_uEdges_sub {G : EdgeGraph ℕ ℕ} {α : ℕ}
    {U U' : Finset (UComponent ℕ ℕ)}
    (hnopar : ∀ e₁ ∈ uEdgesOfColor U α, ∀ e₂ ∈ uEdgesOfColor U α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge)
    (hsub : uEdges U' ⊆ uEdges U) :
    ∀ e₁ ∈ uEdgesOfColor U' α, ∀ e₂ ∈ uEdgesOfColor U' α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge :=
  fun e₁ h1 e₂ h2 hne => hnopar e₁ (uEdgesOfColor_mono hsub h1) e₂ (uEdgesOfColor_mono hsub h2) hne

private theorem assignedColors_mono_u {U₁ U₂ : Finset (UComponent ℕ ℕ)} (h : U₁ ⊆ U₂) (x : ℕ) :
    assignedColors U₁ x ⊆ assignedColors U₂ x := fun c hc => by
  obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
  exact mem_assignedColors.mpr ⟨g, h hg, hgc⟩

private theorem miss_center_eq_of_agree {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ χ' : ℕ → Option ℕ} {x : ℕ}
    (hagree : ∀ e ∈ G.edges, x ∈ G.ends e → χ' e = χ e) :
    G.miss κ χ' x = G.miss κ χ x := by
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e he => imp_congr_right fun hxe => ?_
  rw [hagree e he hxe]

/-! ### Transition 0: Disjoint fan insertion -/

theorem multiPruneProgInv_step_disjoint {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_i : MultiVizingFan ℕ ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hcol_i : e_i.color = α)
    (hF_i_avoid : G.IsMultiUAvoiding κ μ χ U F_i)
    (hF_i_edge : IsMultiVizingFanOfUEdge F_i e_i)
    (hdisj : ∀ F ∈ ℱ, F_i.VertexDisjoint F) :
    MultiPruneProgInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem χ U (insert F_i ℱ)
      (Function.update fMeta F_i (multiFanMeta G κ χ F_i)) := by
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have hFeq : multiFanUEdge F_i = e_i := multiFanUEdge_eq_of_isMultiVizingFanOfUEdge hF_i_edge
  have hF_i_not : F_i ∉ ℱ := fun hm =>
    hdisj F_i hm F_i.center (by simp [MultiVizingFan.vertices]) (by simp [MultiVizingFan.vertices])
  refine
    { isPartial := hinv.isPartial
      sep := hinv.sep
      rem_mem := fun e he => hinv.rem_mem e (List.mem_cons_of_mem _ he)
      uEdges_sub := hinv.uEdges_sub
      no_parallel_α := hinv.no_parallel_α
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
      meta_ok := fun F hF => by
        rcases Finset.mem_insert.mp hF with rfl | hF'
        · simp
        · have hne : F ≠ F_i := fun h => hF_i_not (h ▸ hF')
          rw [Function.update_of_ne hne]; exact hinv.meta_ok F hF'
      uncol_le := hinv.uncol_le
      colorCount_le := hinv.colorCount_le
      pot_le := hinv.pot_le }

/-! ### Transition 1: Case 1 (`u_i` is a leaf of `F_j ∈ ℱ`) -/

/-- Precondition and invariant preservation for Case 1: `e_i.center` belongs to `F_j ∈ ℱ` (so it
cannot be `F_j.center` and must be `F_j.leaves[q].vertex`). -/
theorem multiPruneProgInv_step_case1 {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_j : MultiVizingFan ℕ ℕ} {q : ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFj_mem : F_j ∈ ℱ) (hq : q < F_j.leaves.length) (hleaf_v : F_j.leaves[q].vertex = e_i.center) :
    let e_j := multiFanUEdge F_j
    let e_jq := F_j.leaves[q].edge
    let χ₁ := rotateMultiFan χ F_j q
    let χ₂ := Function.update χ₁ e_jq (some α)
    let U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
    UComponent.edge e_i ∈ U ∧ UComponent.edge e_j ∈ U ∧ e_i ≠ e_j ∧
    G.IsMultiUAvoiding κ μ χ U F_j ∧ IsMultiVizingFanOfUEdge F_j e_j ∧
    e_jq ∈ G.edges ∧ G.ends e_jq = s(F_j.center, e_i.center) ∧
    χ₁ e_jq = none ∧
    1 ≤ α ∧ α ≤ κ ∧
    (∀ x ∈ G.ends e_jq, α ∈ G.miss κ χ₁ x) ∧
    G.IsPartialColoring κ χ₁ ∧
    MultiPruneProgInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ U₂ (ℱ.erase F_j) fMeta := by
  obtain ⟨hFj_avoid, hFj_edge, hej_col, hej_proc⟩ := hinv.fans_valid F_j hFj_mem
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_j_U : UComponent.edge (multiFanUEdge F_j) ∈ U := (mem_uEdgesOfColor.mp hej_col).1
  have hcol_j : (multiFanUEdge F_j).color = α := (mem_uEdgesOfColor.mp hej_col).2
  have he_ne : e_i ≠ multiFanUEdge F_j := fun h =>
    (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F_j) hej_proc e_i (List.mem_cons_self ..) h.symm
  have hei_val : G.IsUEdge κ χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  have hejq_mem := hFj_avoid.1.leaf_edges_mem _ (List.getElem_mem hq)
  have hejq_ends : G.ends F_j.leaves[q].edge = s(F_j.center, e_i.center) := by
    rw [hejq_mem.2, hleaf_v]
  set χ₁ := rotateMultiFan χ F_j q
  set χ₂ := Function.update χ₁ F_j.leaves[q].edge (some α)
  set U₁ := U.erase (.edge (multiFanUEdge F_j))
  set U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
  have hU₂_sub_U₁ : U₂ ⊆ U₁ := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
  have hU₂_sub_Ui : U₂ ⊆ U.erase (.edge e_i) := Finset.erase_subset _ _
  have hU₂_sub : U₂ ⊆ U := Finset.Subset.trans hU₂_sub_Ui (Finset.erase_subset _ _)
  have hχ₁_part : G.IsPartialColoring κ χ₁ := hFj_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hq
  have hχ₁_uncol : χ₁ F_j.leaves[q].edge = none := hFj_avoid.1.rotateMultiFan_target_eq_none hq
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    have hα_Fj : F_j.prime = α := hFj_edge.2.1.trans hcol_j
    rw [← hα_Fj, hFj_avoid.1.miss_rotateMultiFan_center hq]; exact hFj_avoid.1.prime_miss
  have hα_ui : α ∈ G.miss κ χ₁ e_i.center := by
    rw [← hleaf_v]
    exact hFj_avoid.1.rotateMultiFan_miss_subset_leaf_eq hq (by rw [hleaf_v, ← hcol_i]; exact hei_val.2.2.2)
  have hα_ends : ∀ x ∈ G.ends F_j.leaves[q].edge, α ∈ G.miss κ χ₁ x := by
    intro x hx; rw [hejq_ends, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hα_uj
    · exact hα_ui
  have hα_bounds : 1 ≤ α ∧ α ≤ κ := (mem_miss.mp hα_uj).1
  have hχ₂_part : G.IsPartialColoring κ χ₂ :=
    hχ₁_part.update_some hejq_mem.1 hejq_ends hα_uj hα_ui
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_j_U hFj_avoid hFj_edge hq
  have hU₂_sep1 : G.IsSeparable κ χ₁ U₂ := hU₁_sep.subset hU₂_sub_U₁
  have hU₂_sep2 : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some hU₂_sep1 hejq_ends
    · intro g hg
      exact hFj_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_j_U hFj_edge hq (hU₂_sub_U₁ hg)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hFj_edge.1.symm, hcol_j] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_U₁ hg, hgc⟩)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hcol_i] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_Ui hg, hgc⟩)
  have hcard_u : (uEdges U₂).card + 2 = (uEdges U).card :=
    (card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne).1
  have huncol₁ : (G.uncolored χ₁).card = (G.uncolored χ).card :=
    hFj_avoid.1.rotateMultiFan_card_uncolored hq
  have huncol₂ : (G.uncolored χ₂).card + 1 = (G.uncolored χ).card := by
    have h1 : (G.uncolored χ₂).card + 1 = (G.uncolored χ₁).card :=
      update_some_card_uncolored hejq_mem.1 hχ₁_uncol α
    omega
  have hcc₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount hejq_mem.1 hχ₁_uncol α γ, hFj_avoid.1.rotateMultiFan_colorCount hq γ]
  have hagree_other : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₂ e = χ e := by
    intro F hF e _ ⟨x, hxF, hxe⟩
    have hdisj := hinv.fans_disj F (Finset.mem_of_mem_erase hF) F_j hFj_mem (Finset.mem_erase.mp hF).1
    have hx_not_Fj : x ∉ F_j.vertices := hdisj x hxF
    have hne_ejq : e ≠ F_j.leaves[q].edge := fun h => by
      subst h; rw [hejq_mem.2, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hx_not_Fj (by simp [MultiVizingFan.vertices])
      · exact hx_not_Fj (by
          simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, List.getElem_mem hq, rfl⟩)
    dsimp only [χ₂, χ₁]
    rw [Function.update_of_ne hne_ejq]
    apply hFj_avoid.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hq hxe
    · intro hc; exact hx_not_Fj (hc ▸ by simp [MultiVizingFan.vertices])
    · intro r hr hlv; exact hx_not_Fj (hlv ▸ by
        simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩)
  have hU₂_edges : uEdges U₂ = ((uEdges U).erase e_i).erase (multiFanUEdge F_j) := by
    simp only [U₂, uEdges_erase_edge]
  have hU₂_sub_edges : uEdges U₂ ⊆ uEdges U := by
    rw [hU₂_edges]
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  refine ⟨he_i_U, he_j_U, he_ne, hFj_avoid, hFj_edge, hejq_mem.1, hejq_ends, hχ₁_uncol,
    hα_bounds.1, hα_bounds.2, hα_ends, hχ₁_part, ?_⟩
  refine
    { isPartial := hχ₂_part
      sep := hU₂_sep2
      rem_mem := rem_mem_erase_two hinv.rem_mem hnodup hej_proc
      uEdges_sub := Finset.Subset.trans hU₂_sub_edges hinv.uEdges_sub
      no_parallel_α := no_parallel_of_uEdges_sub hinv.no_parallel_α hU₂_sub_edges
      fans_valid := fun F hF => by
        have hF' := Finset.mem_of_mem_erase hF
        obtain ⟨hFa, hFe, hFc, hFp⟩ := hinv.fans_valid F hF'
        have hne_ej : multiFanUEdge F ≠ multiFanUEdge F_j := fun h =>
          (Finset.mem_erase.mp hF).1 (multiFanUEdge_inj_of_vertexDisjoint hinv.fans_disj hF' hFj_mem h)
        have hne_ei : multiFanUEdge F ≠ e_i := fun h =>
          (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F) hFp e_i (List.mem_cons_self ..) h
        refine ⟨isMultiUAvoiding_of_agree hFa (hagree_other F hF)
            (fun l _ => assignedColors_mono_u hU₂_sub l.vertex),
          hFe, ?_, List.mem_append_left _ hFp⟩
        rw [mem_uEdgesOfColor] at hFc ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hFc.1⟩⟩, hFc.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover hU₂_edges
      meta_ok := fun F hF => by
        rw [hinv.meta_ok F (Finset.mem_of_mem_erase hF)]
        symm
        apply multiFanMeta_of_miss_eq
        exact miss_center_eq_of_agree fun e he hxe =>
          hagree_other F hF e he ⟨F.center, by simp [MultiVizingFan.vertices], hxe⟩
      uncol_le := by
        show (G.uncolored χ₂).card ≤ (G.uncolored χ₀).card
        have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        show G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
        have h1 := hinv.colorCount_le γ
        have h2 := hcc₂ γ
        have h3 := hinv.uncol_le
        split_ifs at h2 <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_u, Or.inl ⟨huncol₂, by simp only [uFans_erase_edge]⟩⟩ }

/-! ### Transition 2: Case 2 (`w = F_i.leaves[p].vertex = F_j.center`) -/

theorem multiPruneProgInv_step_case2 {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_i F_j : MultiVizingFan ℕ ℕ} {p : ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFi_avoid : G.IsMultiUAvoiding κ μ χ U F_i) (hFi_edge : IsMultiVizingFanOfUEdge F_i e_i)
    (hcenter_not : ∀ F ∈ ℱ, F_i.center ∉ F.vertices)
    (hFj_mem : F_j ∈ ℱ) (hp : p < F_i.leaves.length)
    (hprev_not : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ ℱ, (F_i.leaves[r]'(by omega)).vertex ∉ F.vertices)
    (hw_center : F_i.leaves[p].vertex = F_j.center) :
    let e_j := multiFanUEdge F_j
    let e_iw := F_i.leaves[p].edge
    let χ₁ := rotateMultiFan χ F_i p
    let χ₂ := Function.update χ₁ e_iw (some α)
    let U₂ := (U.erase (.edge e_i)).erase (.edge e_j)
    UComponent.edge e_i ∈ U ∧ UComponent.edge e_j ∈ U ∧ e_i ≠ e_j ∧
    e_iw ∈ G.edges ∧ G.ends e_iw = s(F_i.center, F_j.center) ∧
    χ₁ e_iw = none ∧
    1 ≤ α ∧ α ≤ κ ∧
    (∀ x ∈ G.ends e_iw, α ∈ G.miss κ χ₁ x) ∧
    G.IsPartialColoring κ χ₁ ∧
    MultiPruneProgInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ U₂ (ℱ.erase F_j) fMeta := by
  obtain ⟨hFj_avoid, hFj_edge, hej_col, hej_proc⟩ := hinv.fans_valid F_j hFj_mem
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_j_U : UComponent.edge (multiFanUEdge F_j) ∈ U := (mem_uEdgesOfColor.mp hej_col).1
  have hcol_j : (multiFanUEdge F_j).color = α := (mem_uEdgesOfColor.mp hej_col).2
  have he_ne : e_i ≠ multiFanUEdge F_j := fun h =>
    (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F_j) hej_proc e_i (List.mem_cons_self ..) h.symm
  have heiw_mem := hFi_avoid.1.leaf_edges_mem _ (List.getElem_mem hp)
  have heiw_ends : G.ends F_i.leaves[p].edge = s(F_i.center, F_j.center) := by
    rw [heiw_mem.2, hw_center]
  set χ₁ := rotateMultiFan χ F_i p
  set χ₂ := Function.update χ₁ F_i.leaves[p].edge (some α)
  set U₁ := U.erase (.edge e_i)
  set U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
  have hU₂_sub_Ui : U₂ ⊆ U₁ := Finset.erase_subset _ _
  have hU₂_sub_Uj : U₂ ⊆ U.erase (.edge (multiFanUEdge F_j)) := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
  have hU₂_sub : U₂ ⊆ U := Finset.Subset.trans hU₂_sub_Ui (Finset.erase_subset _ _)
  have hχ₁_part : G.IsPartialColoring κ χ₁ := hFi_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hp
  have hχ₁_uncol : χ₁ F_i.leaves[p].edge = none := hFi_avoid.1.rotateMultiFan_target_eq_none hp
  have hα_ui : α ∈ G.miss κ χ₁ F_i.center := by
    have hα_Fi : F_i.prime = α := hFi_edge.2.1.trans hcol_i
    rw [← hα_Fi, hFi_avoid.1.miss_rotateMultiFan_center hp]; exact hFi_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₁ F_j.center := by
    rw [← hw_center]
    exact hFi_avoid.1.rotateMultiFan_miss_subset_leaf_eq hp
      (by rw [hw_center, ← hcol_j, ← hFj_edge.2.1]; exact hFj_avoid.1.prime_miss)
  have hα_ends : ∀ x ∈ G.ends F_i.leaves[p].edge, α ∈ G.miss κ χ₁ x := by
    intro x hx; rw [heiw_ends, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hα_ui
    · exact hα_uj
  have hα_bounds : 1 ≤ α ∧ α ≤ κ := (mem_miss.mp hα_ui).1
  have hχ₂_part : G.IsPartialColoring κ χ₂ :=
    hχ₁_part.update_some heiw_mem.1 heiw_ends hα_ui hα_uj
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_i_U hFi_avoid hFi_edge hp
  have hU₂_sep1 : G.IsSeparable κ χ₁ U₂ := hU₁_sep.subset hU₂_sub_Ui
  have hU₂_sep2 : G.IsSeparable κ χ₂ U₂ := by
    apply isSeparable_update_some hU₂_sep1 heiw_ends
    · intro g hg
      exact hFi_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hFi_edge hp (hU₂_sub_Ui hg)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
      rw [hFi_edge.1.symm, hcol_i] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_Ui hg, hgc⟩)
    · intro hc
      obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
      have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
      rw [hFj_edge.1.symm, hcol_j] at hnot
      exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_Uj hg, hgc⟩)
  have hcard_u : (uEdges U₂).card + 2 = (uEdges U).card :=
    (card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne).1
  have huncol₁ : (G.uncolored χ₁).card = (G.uncolored χ).card :=
    hFi_avoid.1.rotateMultiFan_card_uncolored hp
  have huncol₂ : (G.uncolored χ₂).card + 1 = (G.uncolored χ).card := by
    have h1 : (G.uncolored χ₂).card + 1 = (G.uncolored χ₁).card :=
      update_some_card_uncolored heiw_mem.1 hχ₁_uncol α
    omega
  have hcc₂ : ∀ γ, G.colorCount χ₂ γ = G.colorCount χ γ + if γ = α then 1 else 0 := by
    intro γ
    rw [update_some_colorCount heiw_mem.1 hχ₁_uncol α γ, hFi_avoid.1.rotateMultiFan_colorCount hp γ]
  have hagree_other : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₂ e = χ e := by
    intro F hF e _ ⟨x, hxF, hxe⟩
    have hF' := Finset.mem_of_mem_erase hF
    have hx_ne_ui : x ≠ F_i.center := fun h => hcenter_not F hF' (h ▸ hxF)
    have hx_ne_uj : x ≠ F_j.center := fun h =>
      hinv.fans_disj F hF' F_j hFj_mem (Finset.mem_erase.mp hF).1 x hxF
        (h ▸ by simp [MultiVizingFan.vertices])
    have hne_eiw : e ≠ F_i.leaves[p].edge := fun h => by
      subst h; rw [heiw_ends, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hx_ne_ui rfl
      · exact hx_ne_uj rfl
    dsimp only [χ₂, χ₁]
    rw [Function.update_of_ne hne_eiw]
    apply hFi_avoid.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hp hxe hx_ne_ui
    intro r hr hlv
    by_cases hlt : r < p
    · exact hprev_not r hlt F hF' (hlv ▸ hxF)
    · have hreq : r = p := by omega
      subst hreq; exact hx_ne_uj (hlv.trans hw_center)
  have hU₂_edges : uEdges U₂ = ((uEdges U).erase e_i).erase (multiFanUEdge F_j) := by
    simp only [U₂, uEdges_erase_edge]
  have hU₂_sub_edges : uEdges U₂ ⊆ uEdges U := by
    rw [hU₂_edges]
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  refine ⟨he_i_U, he_j_U, he_ne, heiw_mem.1, heiw_ends, hχ₁_uncol,
    hα_bounds.1, hα_bounds.2, hα_ends, hχ₁_part, ?_⟩
  refine
    { isPartial := hχ₂_part
      sep := hU₂_sep2
      rem_mem := rem_mem_erase_two hinv.rem_mem hnodup hej_proc
      uEdges_sub := Finset.Subset.trans hU₂_sub_edges hinv.uEdges_sub
      no_parallel_α := no_parallel_of_uEdges_sub hinv.no_parallel_α hU₂_sub_edges
      fans_valid := fun F hF => by
        have hF' := Finset.mem_of_mem_erase hF
        obtain ⟨hFa, hFe, hFc, hFp⟩ := hinv.fans_valid F hF'
        have hne_ej : multiFanUEdge F ≠ multiFanUEdge F_j := fun h =>
          (Finset.mem_erase.mp hF).1 (multiFanUEdge_inj_of_vertexDisjoint hinv.fans_disj hF' hFj_mem h)
        have hne_ei : multiFanUEdge F ≠ e_i := fun h =>
          (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F) hFp e_i (List.mem_cons_self ..) h
        refine ⟨isMultiUAvoiding_of_agree hFa (hagree_other F hF)
            (fun l _ => assignedColors_mono_u hU₂_sub l.vertex),
          hFe, ?_, List.mem_append_left _ hFp⟩
        rw [mem_uEdgesOfColor] at hFc ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hFc.1⟩⟩, hFc.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover hU₂_edges
      meta_ok := fun F hF => by
        rw [hinv.meta_ok F (Finset.mem_of_mem_erase hF)]
        symm
        apply multiFanMeta_of_miss_eq
        exact miss_center_eq_of_agree fun e he hxe =>
          hagree_other F hF e he ⟨F.center, by simp [MultiVizingFan.vertices], hxe⟩
      uncol_le := by
        show (G.uncolored χ₂).card ≤ (G.uncolored χ₀).card
        have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        show G.colorCount χ₂ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₂).card)
        have h1 := hinv.colorCount_le γ
        have h2 := hcc₂ γ
        have h3 := hinv.uncol_le
        split_ifs at h2 <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hcard_u, Or.inl ⟨huncol₂, by simp only [U₁, uFans_erase_edge]⟩⟩ }

/-! ### Transition 3: Case 3 (`w` is a leaf of both `F_i` and `F_j`) -/

/-- Bundled post-rotation state of Case 3 after rotating `F_i` to `p`, rotating `F_j` to `q`, and
erasing `e_i` and `e_j` from `U`. -/
structure MultiCase3Rotated (G : EdgeGraph ℕ ℕ) (κ μ α : ℕ)
    (χ₀ : ℕ → Option ℕ) (U₀ : Finset (UComponent ℕ ℕ))
    (processed rem : List (UEdge ℕ ℕ))
    (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (MultiVizingFan ℕ ℕ)) (fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ)
    (e_i : UEdge ℕ ℕ) (F_i F_j : MultiVizingFan ℕ ℕ) (p q : ℕ)
    (hp : p < F_i.leaves.length) (hq : q < F_j.leaves.length) : Prop where
  he_i_U : UComponent.edge e_i ∈ U
  he_j_U : UComponent.edge (multiFanUEdge F_j) ∈ U
  he_ne : e_i ≠ multiFanUEdge F_j
  hFj_avoid₁ : G.IsMultiUAvoiding κ μ (rotateMultiFan χ F_i p) (U.erase (.edge e_i)) F_j
  hFj_edge : IsMultiVizingFanOfUEdge F_j (multiFanUEdge F_j)
  hχ₁_part : G.IsPartialColoring κ (rotateMultiFan χ F_i p)
  hU₁_sep : G.IsSeparable κ (rotateMultiFan χ F_i p) (U.erase (.edge e_i))
  hχ₂_part : G.IsPartialColoring κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q)
  hU₂_sep : G.IsSeparable κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q)
    ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j)))
  hw_ne_ui : F_i.leaves[p].vertex ≠ F_i.center
  hw_ne_uj : F_i.leaves[p].vertex ≠ F_j.center
  hui_ne_uj : F_i.center ≠ F_j.center
  heiw_mem : F_i.leaves[p].edge ∈ G.edges
  heiw_ends : G.ends F_i.leaves[p].edge = s(F_i.leaves[p].vertex, F_i.center)
  hejw_mem : F_j.leaves[q].edge ∈ G.edges
  hejw_ends : G.ends F_j.leaves[q].edge = s(F_i.leaves[p].vertex, F_j.center)
  heiw_uncol : rotateMultiFan (rotateMultiFan χ F_i p) F_j q F_i.leaves[p].edge = none
  hejw_uncol : rotateMultiFan (rotateMultiFan χ F_i p) F_j q F_j.leaves[q].edge = none
  hα_ui : α ∈ G.miss κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q) F_i.center
  hα_uj : α ∈ G.miss κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q) F_j.center
  hα_not_C_ui : α ∉ assignedColors ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))) F_i.center
  hα_not_C_uj : α ∉ assignedColors ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))) F_j.center
  heiw_not_U₂ : ∀ g ∈ (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j)),
    F_i.leaves[p].edge ∉ g.edges
  hejw_not_U₂ : ∀ g ∈ (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j)),
    F_j.leaves[q].edge ∉ g.edges
  huncol_eq : (G.uncolored (rotateMultiFan (rotateMultiFan χ F_i p) F_j q)).card = (G.uncolored χ).card
  hcc_eq : ∀ γ, G.colorCount (rotateMultiFan (rotateMultiFan χ F_i p) F_j q) γ = G.colorCount χ γ
  hcard_u : (uEdges ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j)))).card + 2 = (uEdges U).card
  hagree_other : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) →
    rotateMultiFan (rotateMultiFan χ F_i p) F_j q e = χ e
  hrem_U₂ : ∀ e ∈ rem, UComponent.edge e ∈ (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
  hU₂_edges : uEdges ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))) =
    ((uEdges U).erase e_i).erase (multiFanUEdge F_j)
  hmeta_dummy : ∀ F ∈ ℱ, fMeta F = multiFanMeta G κ χ F

theorem multiPruneProgInv_step_case3_rotate {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_i F_j : MultiVizingFan ℕ ℕ} {p q : ℕ}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hcol_i : e_i.color = α)
    (hFi_avoid : G.IsMultiUAvoiding κ μ χ U F_i) (hFi_edge : IsMultiVizingFanOfUEdge F_i e_i)
    (hcenter_not : ∀ F ∈ ℱ, F_i.center ∉ F.vertices)
    (hFj_mem : F_j ∈ ℱ) (hp : p < F_i.leaves.length) (hq : q < F_j.leaves.length)
    (hprev_not : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ ℱ, (F_i.leaves[r]'(by omega)).vertex ∉ F.vertices)
    (hw_leaf : F_j.leaves[q].vertex = F_i.leaves[p].vertex) :
    MultiCase3Rotated G κ μ α χ₀ U₀ processed rem χ U ℱ fMeta e_i F_i F_j p q hp hq := by
  obtain ⟨hFj_avoid, hFj_edge, hej_col, hej_proc⟩ := hinv.fans_valid F_j hFj_mem
  have he_i_U : UComponent.edge e_i ∈ U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_j_U : UComponent.edge (multiFanUEdge F_j) ∈ U := (mem_uEdgesOfColor.mp hej_col).1
  have hcol_j : (multiFanUEdge F_j).color = α := (mem_uEdgesOfColor.mp hej_col).2
  have he_ne : e_i ≠ multiFanUEdge F_j := fun h =>
    (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F_j) hej_proc e_i (List.mem_cons_self ..) h.symm
  have hw_ne_ui : F_i.leaves[p].vertex ≠ F_i.center := fun h =>
    hFi_avoid.1.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hp, rfl⟩)
  have hw_ne_uj : F_i.leaves[p].vertex ≠ F_j.center := fun h =>
    hFj_avoid.1.center_not_mem (by rw [← h, ← hw_leaf]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
  have hui_ne_uj : F_i.center ≠ F_j.center := fun h =>
    hcenter_not F_j hFj_mem (h ▸ by simp [MultiVizingFan.vertices])
  set χ₁ := rotateMultiFan χ F_i p
  set χ₂ := rotateMultiFan χ₁ F_j q
  set U₁ := U.erase (.edge e_i)
  set U₂ := U₁.erase (.edge (multiFanUEdge F_j))
  have hU₂_sub_U₁ : U₂ ⊆ U₁ := Finset.erase_subset _ _
  have hU₂_sub_Uj : U₂ ⊆ U.erase (.edge (multiFanUEdge F_j)) := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
  have hχ₁_part : G.IsPartialColoring κ χ₁ := hFi_avoid.1.rotateMultiFan_isPartialColoring hinv.isPartial hp
  have hU₁_sep : G.IsSeparable κ χ₁ U₁ :=
    isSeparable_rotateMultiFan_erase hinv.isPartial hinv.sep he_i_U hFi_avoid hFi_edge hp
  have hej_U₁ : UComponent.edge (multiFanUEdge F_j) ∈ U₁ :=
    Finset.mem_erase.mpr ⟨by simp [he_ne.symm], he_j_U⟩
  have hFj_avoid₁ : G.IsMultiUAvoiding κ μ χ₁ U₁ F_j :=
    isMultiUAvoiding_after_prefix_rotate hFi_avoid.1 hFj_avoid hp (hcenter_not F_j hFj_mem)
      (fun r hr => hprev_not r hr F_j hFj_mem) hw_ne_uj e_i
  have hχ₂_part : G.IsPartialColoring κ χ₂ := hFj_avoid₁.1.rotateMultiFan_isPartialColoring hχ₁_part hq
  have hU₂_sep : G.IsSeparable κ χ₂ U₂ :=
    isSeparable_rotateMultiFan_erase hχ₁_part hU₁_sep hej_U₁ hFj_avoid₁ hFj_edge hq
  have heiw_m := hFi_avoid.1.leaf_edges_mem _ (List.getElem_mem hp)
  have hejw_m := hFj_avoid.1.leaf_edges_mem _ (List.getElem_mem hq)
  have heiw_ends : G.ends F_i.leaves[p].edge = s(F_i.leaves[p].vertex, F_i.center) := by
    rw [heiw_m.2, Sym2.eq_swap]
  have hejw_ends : G.ends F_j.leaves[q].edge = s(F_i.leaves[p].vertex, F_j.center) := by
    rw [hejw_m.2, hw_leaf, Sym2.eq_swap]
  have heiw_uncol : χ₂ F_i.leaves[p].edge = none := by
    dsimp only [χ₂]
    rw [hFj_avoid₁.1.rotateMultiFan_eq_of_center_not_mem hq]
    · exact hFi_avoid.1.rotateMultiFan_target_eq_none hp
    · rw [heiw_m.2, Sym2.mem_iff]; push Not; exact ⟨hui_ne_uj.symm, hw_ne_uj.symm⟩
  have hejw_uncol : χ₂ F_j.leaves[q].edge = none := hFj_avoid₁.1.rotateMultiFan_target_eq_none hq
  have hα_ui : α ∈ G.miss κ χ₂ F_i.center := by
    have hmiss_eq : G.miss κ χ₂ F_i.center = G.miss κ χ₁ F_i.center := by
      apply hFj_avoid₁.1.rotateMultiFan_miss_eq_of_not_mem_prefix hq hui_ne_uj
      intro r hr heq
      exact hcenter_not F_j hFj_mem (heq ▸ by
        simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩)
    rw [hmiss_eq]
    have hα_Fi : F_i.prime = α := hFi_edge.2.1.trans hcol_i
    rw [← hα_Fi, hFi_avoid.1.miss_rotateMultiFan_center hp]; exact hFi_avoid.1.prime_miss
  have hα_uj : α ∈ G.miss κ χ₂ F_j.center := by
    have hα_Fj : F_j.prime = α := hFj_edge.2.1.trans hcol_j
    rw [← hα_Fj, hFj_avoid₁.1.miss_rotateMultiFan_center hq]; exact hFj_avoid₁.1.prime_miss
  have hα_not_C_ui : α ∉ assignedColors U₂ F_i.center := by
    intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_i_U
    rw [hFi_edge.1.symm, hcol_i] at hnot
    exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_U₁ hg, hgc⟩)
  have hα_not_C_uj : α ∉ assignedColors U₂ F_j.center := by
    intro hc; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
    have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
    rw [hFj_edge.1.symm, hcol_j] at hnot
    exact hnot (mem_assignedColors.mpr ⟨g, hU₂_sub_Uj hg, hgc⟩)
  have hagree_other : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₂ e = χ e := by
    intro F hF e _ ⟨x, hxF, hxe⟩
    have hF' := Finset.mem_of_mem_erase hF
    have hdisj := hinv.fans_disj F hF' F_j hFj_mem (Finset.mem_erase.mp hF).1
    have hx_not_Fj : x ∉ F_j.vertices := hdisj x hxF
    have hx_ne_ui : x ≠ F_i.center := fun h => hcenter_not F hF' (h ▸ hxF)
    have hstep2 : χ₂ e = χ₁ e := by
      apply hFj_avoid₁.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hq hxe
      · intro h; exact hx_not_Fj (h ▸ by simp [MultiVizingFan.vertices])
      · intro r hr h; exact hx_not_Fj (h ▸ by
          simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, List.getElem_mem (by omega), rfl⟩)
    rw [hstep2]
    apply hFi_avoid.1.rotateMultiFan_eq_of_endpoint_not_in_prefix hp hxe hx_ne_ui
    intro r hr hlv
    by_cases hlt : r < p
    · exact hprev_not r hlt F hF' (hlv ▸ hxF)
    · have hreq : r = p := by omega
      subst hreq
      exact hx_not_Fj (hlv ▸ hw_leaf ▸ by
        simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, List.getElem_mem hq, rfl⟩)
  refine
    { he_i_U, he_j_U, he_ne, hFj_avoid₁, hFj_edge, hχ₁_part, hU₁_sep, hχ₂_part, hU₂_sep,
      hw_ne_ui, hw_ne_uj, hui_ne_uj,
      heiw_mem := heiw_m.1, heiw_ends, hejw_mem := hejw_m.1, hejw_ends,
      heiw_uncol, hejw_uncol, hα_ui, hα_uj, hα_not_C_ui, hα_not_C_uj,
      heiw_not_U₂ := fun g hg =>
        hFi_avoid.1.leafEdge_not_mem_other_uComponent hinv.sep he_i_U hFi_edge hp (hU₂_sub_U₁ hg),
      hejw_not_U₂ := fun g hg =>
        hFj_avoid₁.1.leafEdge_not_mem_other_uComponent hU₁_sep hej_U₁ hFj_edge hq hg,
      huncol_eq := by
        rw [hFj_avoid₁.1.rotateMultiFan_card_uncolored hq, hFi_avoid.1.rotateMultiFan_card_uncolored hp],
      hcc_eq := fun γ => by
        rw [hFj_avoid₁.1.rotateMultiFan_colorCount hq γ, hFi_avoid.1.rotateMultiFan_colorCount hp γ],
      hcard_u := (card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne).1,
      hagree_other,
      hrem_U₂ := rem_mem_erase_two hinv.rem_mem hnodup hej_proc,
      hU₂_edges := by simp only [uEdges_erase_edge],
      hmeta_dummy := hinv.meta_ok }

/-- Case 3a (`β ≠ α`): inserting the new u-fan `(w, u_i, u_j, e_iw, e_jw, β, α)` preserves
`MultiPruneProgInv`. -/
theorem multiPruneProgInv_step_case3a {G : EdgeGraph ℕ ℕ} {κ μ α β : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_i F_j : MultiVizingFan ℕ ℕ} {p q : ℕ}
    {hp : p < F_i.leaves.length} {hq : q < F_j.leaves.length}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hFj_mem : F_j ∈ ℱ)
    (hr : MultiCase3Rotated G κ μ α χ₀ U₀ processed rem χ U ℱ fMeta e_i F_i F_j p q hp hq)
    (hcenter_not : ∀ F ∈ ℱ, F_i.center ∉ F.vertices)
    (hw_leaf : F_j.leaves[q].vertex = F_i.leaves[p].vertex)
    (hβ : IsMissingColorResult G κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q)
      ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))) F_i.leaves[p].vertex β)
    (hβα : β ≠ α) :
    let χ₂ := rotateMultiFan (rotateMultiFan χ F_i p) F_j q
    let U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
    let f : UFan ℕ ℕ := ⟨F_i.leaves[p].vertex, F_i.center, F_j.center,
      F_i.leaves[p].edge, F_j.leaves[q].edge, β, α⟩
    G.IsSeparable κ χ₂ (insert (.fan f) U₂) ∧
    MultiPruneProgInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem χ₂ (insert (.fan f) U₂)
      (ℱ.erase F_j) fMeta := by
  set χ₂ := rotateMultiFan (rotateMultiFan χ F_i p) F_j q
  set U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
  set w := F_i.leaves[p].vertex
  set e_iw := F_i.leaves[p].edge
  set e_jw := F_j.leaves[q].edge
  set f : UFan ℕ ℕ := ⟨w, F_i.center, F_j.center, e_iw, e_jw, β, α⟩
  have hβ_sdiff := Finset.mem_sdiff.mp hβ
  have hf_valid : G.IsUFan κ χ₂ f :=
    ⟨hr.hw_ne_ui, hr.hw_ne_uj, hr.hui_ne_uj, hβα,
     hr.heiw_mem, hr.heiw_ends, hr.heiw_uncol, hr.hejw_mem, hr.hejw_ends, hr.hejw_uncol,
     hβ_sdiff.1, hr.hα_ui, hr.hα_uj⟩
  have hU₃_sep : G.IsSeparable κ χ₂ (insert (.fan f) U₂) := by
    refine ⟨fun g hg => ?_, fun g₁ h1 g₂ h2 hne => ?_, fun x g₁ h1 g₂ h2 c hc₁ hc₂ => ?_⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg₂
      · exact hf_valid
      · exact hr.hU₂_sep.1 g hg₂
    · rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]; intro e he
        simp only [f, UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hr.heiw_not_U₂ g₂ h2'
        · exact hr.hejw_not_U₂ g₂ h2'
      · rw [Finset.disjoint_right]; intro e he
        simp only [f, UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hr.heiw_not_U₂ g₁ h1'
        · exact hr.hejw_not_U₂ g₁ h1'
      · exact hr.hU₂_sep.2.1 g₁ h1' g₂ h2' hne
    · rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
      rcases Finset.mem_insert.mp h2 with rfl | h2'
      · rfl
      · exfalso
        simp only [f, UComponent.colorAt, UFan.colorAt] at hc₁
        split_ifs at hc₁ with hxw hxui
        · rw [hxw] at hc₂; rcases Option.some.inj hc₁ with rfl
          exact hβ_sdiff.2 (mem_assignedColors.mpr ⟨g₂, h2', hc₂⟩)
        · rcases Option.some.inj hc₁ with rfl
          rcases hxui with h | h
          · rw [h] at hc₂; exact hr.hα_not_C_ui (mem_assignedColors.mpr ⟨g₂, h2', hc₂⟩)
          · rw [h] at hc₂; exact hr.hα_not_C_uj (mem_assignedColors.mpr ⟨g₂, h2', hc₂⟩)
      · exfalso
        simp only [f, UComponent.colorAt, UFan.colorAt] at hc₂
        split_ifs at hc₂ with hxw hxui
        · rw [hxw] at hc₁; rcases Option.some.inj hc₂ with rfl
          exact hβ_sdiff.2 (mem_assignedColors.mpr ⟨g₁, h1', hc₁⟩)
        · rcases Option.some.inj hc₂ with rfl
          rcases hxui with h | h
          · rw [h] at hc₁; exact hr.hα_not_C_ui (mem_assignedColors.mpr ⟨g₁, h1', hc₁⟩)
          · rw [h] at hc₁; exact hr.hα_not_C_uj (mem_assignedColors.mpr ⟨g₁, h1', hc₁⟩)
      · exact hr.hU₂_sep.2.2 x g₁ h1' g₂ h2' c hc₁ hc₂
  have hf_not_U₂ : f ∉ uFans U₂ := fun hfU =>
    hr.heiw_not_U₂ (.fan f) (mem_uFans.mp hfU) (by simp [f, UComponent.edges, UFan.edges, e_iw])
  have hU₃_edges : uEdges (insert (.fan f) U₂) = ((uEdges U).erase e_i).erase (multiFanUEdge F_j) := by
    rw [uEdges_insert_fan, hr.hU₂_edges]
  have hU₃_sub_edges : uEdges (insert (.fan f) U₂) ⊆ uEdges U := by
    rw [hU₃_edges]
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU₃_fans_card : (uFans (insert (.fan f) U₂)).card = (uFans U).card + 1 := by
    rw [uFans_insert_fan, Finset.card_insert_of_notMem hf_not_U₂]; simp [U₂]
  have hU₂_sub : U₂ ⊆ U := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  refine ⟨hU₃_sep, ?_⟩
  refine
    { isPartial := hr.hχ₂_part
      sep := hU₃_sep
      rem_mem := fun e he => Finset.mem_insert_of_mem (hr.hrem_U₂ e he)
      uEdges_sub := Finset.Subset.trans hU₃_sub_edges hinv.uEdges_sub
      no_parallel_α := no_parallel_of_uEdges_sub hinv.no_parallel_α hU₃_sub_edges
      fans_valid := fun F hF => by
        have hF' := Finset.mem_of_mem_erase hF
        obtain ⟨hFa, hFe, hFc, hFp⟩ := hinv.fans_valid F hF'
        have hne_ej : multiFanUEdge F ≠ multiFanUEdge F_j := fun h =>
          (Finset.mem_erase.mp hF).1 (multiFanUEdge_inj_of_vertexDisjoint hinv.fans_disj hF' hFj_mem h)
        have hne_ei : multiFanUEdge F ≠ e_i := fun h =>
          (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F) hFp e_i (List.mem_cons_self ..) h
        have hC_sub : ∀ l ∈ F.leaves, assignedColors (insert (.fan f) U₂) l.vertex ⊆ assignedColors U l.vertex := by
          intro l hl c hc
          obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
          rcases Finset.mem_insert.mp hg with rfl | hg₂
          · exfalso
            have hl_mem : l.vertex ∈ F.vertices := by
              simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
              exact Or.inr ⟨l, hl, rfl⟩
            have hdisj := hinv.fans_disj F hF' F_j hFj_mem (Finset.mem_erase.mp hF).1
            simp only [f, UComponent.colorAt, UFan.colorAt] at hgc
            split_ifs at hgc with hlw hlui
            · exact hdisj l.vertex hl_mem (by
                rw [hlw, ← hw_leaf]
                simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
                exact Or.inr ⟨_, List.getElem_mem hq, rfl⟩)
            · rcases hlui with h | h
              · exact hcenter_not F hF' (h ▸ hl_mem)
              · exact hdisj l.vertex hl_mem (h ▸ by simp [MultiVizingFan.vertices])
          · exact mem_assignedColors.mpr ⟨g, hU₂_sub hg₂, hgc⟩
        refine ⟨isMultiUAvoiding_of_agree hFa (hr.hagree_other F hF) hC_sub,
          hFe, ?_, List.mem_append_left _ hFp⟩
        rw [mem_uEdgesOfColor] at hFc ⊢
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hFc.1⟩⟩), hFc.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover hU₃_edges
      meta_ok := fun F hF => by
        rw [hinv.meta_ok F (Finset.mem_of_mem_erase hF)]
        symm
        apply multiFanMeta_of_miss_eq
        exact miss_center_eq_of_agree fun e he hxe =>
          hr.hagree_other F hF e he ⟨F.center, by simp [MultiVizingFan.vertices], hxe⟩
      uncol_le := by rw [hr.huncol_eq]; exact hinv.uncol_le
      colorCount_le := fun γ => by rw [hr.hcc_eq γ, hr.huncol_eq]; exact hinv.colorCount_le γ
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨by rw [uEdges_insert_fan]; exact hr.hcard_u, Or.inr ⟨hr.huncol_eq, hU₃_fans_card⟩⟩ }

/-- Case 3b (`β = α`): coloring `e_iw ← α` directly (repairing the paper's Case 3 `β = α` slip)
preserves `MultiPruneProgInv`. -/
theorem multiPruneProgInv_step_case3b {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {χ₀ : ℕ → Option ℕ} {U₀ : Finset (UComponent ℕ ℕ)}
    {processed rem : List (UEdge ℕ ℕ)}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {ℱ : Finset (MultiVizingFan ℕ ℕ)} {fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ}
    {e_i : UEdge ℕ ℕ} {F_i F_j : MultiVizingFan ℕ ℕ} {p q : ℕ}
    {hp : p < F_i.leaves.length} {hq : q < F_j.leaves.length}
    (hinv : MultiPruneProgInv G κ μ α χ₀ U₀ processed (e_i :: rem) χ U ℱ fMeta)
    (hnodup : (processed ++ e_i :: rem).Nodup)
    (hFj_mem : F_j ∈ ℱ)
    (hr : MultiCase3Rotated G κ μ α χ₀ U₀ processed rem χ U ℱ fMeta e_i F_i F_j p q hp hq)
    (hcenter_not : ∀ F ∈ ℱ, F_i.center ∉ F.vertices)
    (hw_leaf : F_j.leaves[q].vertex = F_i.leaves[p].vertex)
    (hα_w : IsMissingColorResult G κ (rotateMultiFan (rotateMultiFan χ F_i p) F_j q)
      ((U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))) F_i.leaves[p].vertex α) :
    let χ₂ := rotateMultiFan (rotateMultiFan χ F_i p) F_j q
    let χ₃ := Function.update χ₂ F_i.leaves[p].edge (some α)
    let U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
    1 ≤ α ∧ α ≤ κ ∧
    (∀ x ∈ G.ends F_i.leaves[p].edge, α ∈ G.miss κ χ₂ x) ∧
    MultiPruneProgInv G κ μ α χ₀ U₀ (processed ++ [e_i]) rem χ₃ U₂ (ℱ.erase F_j) fMeta := by
  set χ₂ := rotateMultiFan (rotateMultiFan χ F_i p) F_j q
  set χ₃ := Function.update χ₂ F_i.leaves[p].edge (some α)
  set U₂ := (U.erase (.edge e_i)).erase (.edge (multiFanUEdge F_j))
  have hα_sdiff := Finset.mem_sdiff.mp hα_w
  have hα_ends : ∀ x ∈ G.ends F_i.leaves[p].edge, α ∈ G.miss κ χ₂ x := by
    intro x hx; rw [hr.heiw_ends, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hα_sdiff.1
    · exact hr.hα_ui
  have hα_bounds : 1 ≤ α ∧ α ≤ κ := (mem_miss.mp hr.hα_ui).1
  have hχ₃_part : G.IsPartialColoring κ χ₃ :=
    hr.hχ₂_part.update_some hr.heiw_mem hr.heiw_ends hα_sdiff.1 hr.hα_ui
  have hU₂_sep3 : G.IsSeparable κ χ₃ U₂ :=
    isSeparable_update_some hr.hU₂_sep hr.heiw_ends hr.heiw_not_U₂ hα_sdiff.2 hr.hα_not_C_ui
  have huncol₃ : (G.uncolored χ₃).card + 1 = (G.uncolored χ).card := by
    have := update_some_card_uncolored hr.heiw_mem hr.heiw_uncol α
    rw [hr.huncol_eq] at this; exact this
  have hcc₃ : ∀ γ, G.colorCount χ₃ γ = G.colorCount χ γ + if γ = α then 1 else 0 := by
    intro γ; rw [update_some_colorCount hr.heiw_mem hr.heiw_uncol α γ, hr.hcc_eq γ]
  have hagree3 : ∀ F ∈ ℱ.erase F_j, ∀ e ∈ G.edges, (∃ x ∈ F.vertices, x ∈ G.ends e) → χ₃ e = χ e := by
    intro F hF e he ⟨x, hxF, hxe⟩
    have hF' := Finset.mem_of_mem_erase hF
    have hdisj := hinv.fans_disj F hF' F_j hFj_mem (Finset.mem_erase.mp hF).1
    have hne : e ≠ F_i.leaves[p].edge := fun h => by
      subst h; rw [hr.heiw_ends, Sym2.mem_iff] at hxe
      rcases hxe with rfl | rfl
      · exact hdisj _ hxF (hw_leaf ▸ by
          simp only [MultiVizingFan.vertices, MultiVizingFan.leafVertices, List.mem_cons, List.mem_map]
          exact Or.inr ⟨_, List.getElem_mem hq, rfl⟩)
      · exact hcenter_not F hF' hxF
    dsimp only [χ₃]
    rw [Function.update_of_ne hne]
    exact hr.hagree_other F hF e he ⟨x, hxF, hxe⟩
  have hU₂_sub : U₂ ⊆ U := Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hU₂_sub_edges : uEdges U₂ ⊆ uEdges U := by
    rw [hr.hU₂_edges]
    exact Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  refine ⟨hα_bounds.1, hα_bounds.2, hα_ends, ?_⟩
  refine
    { isPartial := hχ₃_part
      sep := hU₂_sep3
      rem_mem := hr.hrem_U₂
      uEdges_sub := Finset.Subset.trans hU₂_sub_edges hinv.uEdges_sub
      no_parallel_α := no_parallel_of_uEdges_sub hinv.no_parallel_α hU₂_sub_edges
      fans_valid := fun F hF => by
        have hF' := Finset.mem_of_mem_erase hF
        obtain ⟨hFa, hFe, hFc, hFp⟩ := hinv.fans_valid F hF'
        have hne_ej : multiFanUEdge F ≠ multiFanUEdge F_j := fun h =>
          (Finset.mem_erase.mp hF).1 (multiFanUEdge_inj_of_vertexDisjoint hinv.fans_disj hF' hFj_mem h)
        have hne_ei : multiFanUEdge F ≠ e_i := fun h =>
          (List.nodup_append.mp hnodup).2.2 (multiFanUEdge F) hFp e_i (List.mem_cons_self ..) h
        refine ⟨isMultiUAvoiding_of_agree hFa (hagree3 F hF)
            (fun l _ => assignedColors_mono_u hU₂_sub l.vertex),
          hFe, ?_, List.mem_append_left _ hFp⟩
        rw [mem_uEdgesOfColor] at hFc ⊢
        exact ⟨Finset.mem_erase.mpr ⟨by simp [hne_ej],
          Finset.mem_erase.mpr ⟨by simp [hne_ei], hFc.1⟩⟩, hFc.2⟩
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hinv.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fans_cover := fans_erase_cover hinv.fans_cover hr.hU₂_edges
      meta_ok := fun F hF => by
        rw [hinv.meta_ok F (Finset.mem_of_mem_erase hF)]
        symm
        apply multiFanMeta_of_miss_eq
        exact miss_center_eq_of_agree fun e he hxe =>
          hagree3 F hF e he ⟨F.center, by simp [MultiVizingFan.vertices], hxe⟩
      uncol_le := by
        show (G.uncolored χ₃).card ≤ (G.uncolored χ₀).card
        have := hinv.uncol_le; omega
      colorCount_le := fun γ => by
        show G.colorCount χ₃ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₃).card)
        have h1 := hinv.colorCount_le γ
        have h2 := hcc₃ γ
        have h3 := hinv.uncol_le
        split_ifs at h2 <;> omega
      pot_le := pot_le_of_step hinv.uncol_le hinv.pot_le
        ⟨hr.hcard_u, Or.inl ⟨huncol₃, by simp [U₂]⟩⟩ }

end Vizing.MultiConstructProg
