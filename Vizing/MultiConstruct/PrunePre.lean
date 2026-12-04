module

public import Vizing.MultiConstruct.PruneHelpers

/-!
# Step 0 of multigraph `Prune-Vizing-Fans`: preprocessing parallel `α`-primed u-edges (Appendix A.3)

This file formalizes the analysis of the preprocessing pass `multiPrunePreOn`
(`vizing-for-multi.tex`, lines 133–140) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `MultiPrunePreInv`: loop invariant for scanning `E_α(U₀)` with `multiPrunePreStep`.
* `MultiPrunePreStepEffect`: each modifying step removes 2 `α`-primed u-edges from `U` and extends
  `χ` to 1 edge (matching Lemma 7.3 Outcome 1).
* `multiPrunePreStep_spec` and `multiPrunePreOn_spec`: proves that after Step 0, `χ` is a valid
  partial `κ`-coloring, `U` is separable, **no two distinct u-edges in `E_α(U)` are parallel**,
  `par` is a duplicate-free list of `E_α(U)`, the Claim 7.17 potential does not decrease, and Step 0
  runs in `≤ 5 · |E_α(U₀)|` steps (`O(λ_α)` time).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Loop invariant maintained during Step 0 (`multiPrunePreStep`) of multigraph
`Prune-Vizing-Fans` after scanning `processed` (with `remaining` left). -/
structure MultiPrunePreInv [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ α : ℕ) (χ₀ : E → Option ℕ) (U₀ : Finset (UComponent V E))
    (processed remaining : List (UEdge V E)) (st : MultiPrunePreState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  sep : G.IsSeparable κ st.χ st.U
  rem_mem : ∀ e ∈ remaining, UComponent.edge e ∈ st.U
  uEdges_sub : uEdges st.U ⊆ uEdges U₀
  uFans_eq : uFans st.U = uFans U₀
  par_nodup : st.par.Nodup
  par_valid : ∀ e ∈ st.par, e ∈ uEdgesOfColor st.U α ∧ e ∈ processed
  par_not_parallel : ∀ e₁ ∈ st.par, ∀ e₂ ∈ st.par, e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge
  par_cover : ∀ e ∈ processed, e ∈ uEdgesOfColor st.U α → e ∈ st.par
  uncol_le : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card
  colorCount_le : ∀ γ, G.colorCount st.χ γ ≤
    G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored st.χ).card)
  pot_le : 3 * (uFans U₀).card + (uEdges U₀).card ≤
    3 * ((uFans st.U).card + 2 * ((G.uncolored χ₀).card - (G.uncolored st.χ).card)) +
      (uEdges st.U).card
  uncol_par_le : ((G.uncolored χ₀).card - (G.uncolored st.χ).card) + st.par.length ≤ processed.length
  steps_le : st.steps ≤ 4 * processed.length

/-- Per-step effect of Step 0 (`multiPrunePreStep`, Lemma 7.3 Outcome 1). -/
def MultiPrunePreStepEffect [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (α : ℕ)
    (st st' : MultiPrunePreState V E) : Prop :=
  (st'.χ = st.χ ∧ st'.U = st.U) ∨
  ((uEdges st'.U).card + 2 = (uEdges st.U).card ∧
   (uEdgesOfColor st'.U α).card + 2 = (uEdgesOfColor st.U α).card ∧
   (G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
   uFans st'.U = uFans st.U)

/-- Shared cardinality helper when erasing two distinct `α`-primed u-edges from `U`. -/
theorem card_erase_two_uEdges_multi [DecidableEq V] [DecidableEq E]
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
    have hcard : ((uEdges U).erase e_i).card = (uEdges U).card - 1 := Finset.card_erase_of_mem hi1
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

/-- One step of Step 0 (`multiPrunePreStep`) preserves `MultiPrunePreInv` and satisfies
`MultiPrunePreStepEffect`. -/
theorem multiPrunePreStep_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)}
    {processed rem : List (UEdge V E)} {st : MultiPrunePreState V E} {e_i : UEdge V E}
    (hinv : MultiPrunePreInv G κ α χ₀ U₀ processed (e_i :: rem) st)
    (hnodup : (processed ++ e_i :: rem).Nodup) (hcol_i : e_i.color = α) :
    MultiPrunePreInv G κ α χ₀ U₀ (processed ++ [e_i]) rem (multiPrunePreStep G st e_i) ∧
    MultiPrunePreStepEffect G α st (multiPrunePreStep G st e_i) := by
  have he_i_U : UComponent.edge e_i ∈ st.U := hinv.rem_mem e_i (List.mem_cons_self ..)
  have he_i_valid : G.IsUEdge κ st.χ e_i := hinv.sep.1 (.edge e_i) he_i_U
  have he_i_not_proc : e_i ∉ processed := fun h =>
    (List.nodup_append.mp hnodup).2.2 e_i h e_i (List.mem_cons_self ..) rfl
  dsimp only [multiPrunePreStep]
  cases hfind : st.par.find? (fun e' => decide (G.ends e'.edge = G.ends e_i.edge)) with
  | none =>
    have hnot_par : ∀ e' ∈ st.par, G.ends e'.edge ≠ G.ends e_i.edge := fun e' he' => by
      simpa using List.find?_eq_none.mp hfind e' he'
    have he_i_not_par : e_i ∉ st.par := fun h => he_i_not_proc (hinv.par_valid e_i h).2
    refine ⟨⟨hinv.isPartial, hinv.sep, fun e he => hinv.rem_mem e (List.mem_cons_of_mem _ he),
      hinv.uEdges_sub, hinv.uFans_eq, List.nodup_cons.mpr ⟨he_i_not_par, hinv.par_nodup⟩,
      ?_, ?_, ?_, hinv.uncol_le, hinv.colorCount_le, hinv.pot_le, ?_, ?_⟩, Or.inl ⟨rfl, rfl⟩⟩
    · intro e he
      rw [List.mem_cons] at he
      rcases he with rfl | he
      · exact ⟨mem_uEdgesOfColor.mpr ⟨he_i_U, hcol_i⟩,
          List.mem_append_right _ (List.mem_singleton_self _)⟩
      · exact ⟨(hinv.par_valid e he).1, List.mem_append_left _ (hinv.par_valid e he).2⟩
    · intro e₁ h₁ e₂ h₂ hne
      rw [List.mem_cons] at h₁ h₂
      rcases h₁ with rfl | h₁ <;> rcases h₂ with rfl | h₂
      · exact absurd rfl hne
      · exact (hnot_par e₂ h₂).symm
      · exact hnot_par e₁ h₁
      · exact hinv.par_not_parallel e₁ h₁ e₂ h₂ hne
    · intro e he_proc he_U
      rw [List.mem_append, List.mem_singleton] at he_proc
      rcases he_proc with he_p | rfl
      · exact List.mem_cons_of_mem _ (hinv.par_cover e he_p he_U)
      · exact List.mem_cons_self ..
    · have hup := hinv.uncol_par_le
      simp only [List.length_cons, List.length_append]
      omega
    · have hsteps := hinv.steps_le
      simp only [List.length_append, List.length_singleton, Nat.mul_succ]
      omega
  | some e_j =>
    dsimp only
    have he_j_par : e_j ∈ st.par := List.mem_of_find?_eq_some hfind
    have hends_eq : G.ends e_j.edge = G.ends e_i.edge := by
      simpa using List.find?_some hfind
    obtain ⟨he_j_col, he_j_proc⟩ := hinv.par_valid e_j he_j_par
    have he_j_U : UComponent.edge e_j ∈ st.U := (mem_uEdgesOfColor.mp he_j_col).1
    have hcol_j : e_j.color = α := (mem_uEdgesOfColor.mp he_j_col).2
    have he_j_valid : G.IsUEdge κ st.χ e_j := hinv.sep.1 (.edge e_j) he_j_U
    have he_ne : e_i ≠ e_j := fun h => he_i_not_proc (h ▸ he_j_proc)
    have hcent_ne : e_i.center ≠ e_j.center :=
      hinv.sep.uEdge_centers_ne he_i_U he_j_U (hcol_i.trans hcol_j.symm) he_ne
    -- Since `{e_i.center, e_i.leaf} = {e_j.center, e_j.leaf}` and `e_i.center ≠ e_j.center`,
    -- `e_j.center = e_i.leaf` (and `e_j.leaf = e_i.center`).
    have hsym : s(e_j.center, e_j.leaf) = s(e_i.center, e_i.leaf) :=
      he_j_valid.2.1.symm.trans (hends_eq.trans he_i_valid.2.1)
    have hjc_eq_il : e_j.center = e_i.leaf := by
      rw [Sym2.eq_iff] at hsym
      rcases hsym with ⟨hc, _⟩ | ⟨hc, _⟩
      · exact absurd hc.symm hcent_ne
      · exact hc
    set χ₁ := Function.update st.χ e_i.edge (some e_i.color)
    set U₁ := (st.U.erase (.edge e_i)).erase (.edge e_j)
    set par₁ := st.par.filter (fun e' => decide (e' ≠ e_j))
    have hα_ic : e_i.color ∈ G.miss κ st.χ e_i.center := he_i_valid.2.2.2
    have hα_il : e_i.color ∈ G.miss κ st.χ e_i.leaf := by
      rw [← hjc_eq_il, hcol_i, ← hcol_j]; exact he_j_valid.2.2.2
    have hχ₁ : G.IsPartialColoring κ χ₁ :=
      hinv.isPartial.update_some he_i_valid.1 he_i_valid.2.1 hα_ic hα_il
    have hU₁_sub : U₁ ⊆ st.U :=
      Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
    have hU₁_sub_ej : U₁ ⊆ st.U.erase (.edge e_j) := fun g hg =>
      Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
        (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).2⟩
    have hU₁_sep0 : G.IsSeparable κ st.χ U₁ := hinv.sep.subset hU₁_sub
    have hU₁_sep : G.IsSeparable κ χ₁ U₁ := by
      apply isSeparable_update_some hU₁_sep0 he_i_valid.2.1
      · intro g hg hmem
        have hg_ne : g ≠ .edge e_i := (Finset.mem_erase.mp (Finset.mem_erase.mp hg).2).1
        have hdisj := hinv.sep.2.1 g (hU₁_sub hg) (.edge e_i) he_i_U hg_ne
        exact Finset.disjoint_left.mp hdisj hmem (by simp [UComponent.edges, UEdge.edges])
      · intro hc
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        exact hinv.sep.color_not_mem_assignedColors_erase he_i_U
          (mem_assignedColors.mpr ⟨g, Finset.mem_of_mem_erase hg, hgc⟩)
      · intro hc
        obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hc
        have hnot := hinv.sep.color_not_mem_assignedColors_erase he_j_U
        rw [hcol_j, ← hcol_i, hjc_eq_il] at hnot
        exact hnot (mem_assignedColors.mpr ⟨g, hU₁_sub_ej hg, hgc⟩)
    have hcard_edges := card_erase_two_uEdges_multi he_i_U he_j_U hcol_i hcol_j he_ne
    have huncol_χ₁ : (G.uncolored χ₁).card + 1 = (G.uncolored st.χ).card :=
      update_some_card_uncolored he_i_valid.1 he_i_valid.2.2.1 e_i.color
    have hcc_χ₁ : ∀ γ, G.colorCount χ₁ γ = G.colorCount st.χ γ + if γ = e_i.color then 1 else 0 :=
      update_some_colorCount he_i_valid.1 he_i_valid.2.2.1 e_i.color
    have hU₁_fans : uFans U₁ = uFans st.U := by simp [U₁]
    have hrem_U₁ : ∀ e ∈ rem, UComponent.edge e ∈ U₁ := by
      intro e he
      have hrem_nodup := (List.nodup_append.mp hnodup).2.1
      have hne_i : e ≠ e_i := fun h => (List.nodup_cons.mp hrem_nodup).1 (h ▸ he)
      have hne_j : e ≠ e_j := fun h =>
        (List.nodup_append.mp hnodup).2.2 e_j he_j_proc e (List.mem_cons_of_mem _ he) h.symm
      exact Finset.mem_erase.mpr ⟨by simp [hne_j],
        Finset.mem_erase.mpr ⟨by simp [hne_i], hinv.rem_mem e (List.mem_cons_of_mem _ he)⟩⟩
    have hU₁_edges_sub : uEdges U₁ ⊆ uEdges U₀ :=
      Finset.Subset.trans (uEdges_mono hU₁_sub) hinv.uEdges_sub
    refine ⟨⟨hχ₁, hU₁_sep, hrem_U₁, hU₁_edges_sub, hU₁_fans.trans hinv.uFans_eq,
      hinv.par_nodup.sublist List.filter_sublist, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
      Or.inr ⟨hcard_edges.1, hcard_edges.2, huncol_χ₁, hU₁_fans⟩⟩
    · intro e he
      have he_mem : e ∈ st.par := List.mem_of_mem_filter he
      have he_ne_j : e ≠ e_j := by simpa using (List.mem_filter.mp he).2
      obtain ⟨he_col, he_proc⟩ := hinv.par_valid e he_mem
      have he_ne_i : e ≠ e_i := fun h => he_i_not_proc (h ▸ he_proc)
      refine ⟨mem_uEdgesOfColor.mpr ⟨Finset.mem_erase.mpr ⟨by simp [he_ne_j],
        Finset.mem_erase.mpr ⟨by simp [he_ne_i], (mem_uEdgesOfColor.mp he_col).1⟩⟩,
        (mem_uEdgesOfColor.mp he_col).2⟩, List.mem_append_left _ he_proc⟩
    · intro e₁ h₁ e₂ h₂ hne
      exact hinv.par_not_parallel e₁ (List.mem_of_mem_filter h₁) e₂ (List.mem_of_mem_filter h₂) hne
    · intro e he_proc he_U₁
      have he_mem := (mem_uEdgesOfColor.mp he_U₁).1
      rw [Finset.mem_erase, Finset.mem_erase] at he_mem
      have he_ne_j : e ≠ e_j := fun h => he_mem.1 (congrArg UComponent.edge h)
      have he_ne_i : e ≠ e_i := fun h => he_mem.2.1 (congrArg UComponent.edge h)
      rw [List.mem_append, List.mem_singleton] at he_proc
      have he_p : e ∈ processed := he_proc.resolve_right he_ne_i
      have he_st : e ∈ uEdgesOfColor st.U α :=
        mem_uEdgesOfColor.mpr ⟨he_mem.2.2, (mem_uEdgesOfColor.mp he_U₁).2⟩
      exact List.mem_filter.mpr ⟨hinv.par_cover e he_p he_st, by simpa using he_ne_j⟩
    · change (G.uncolored χ₁).card ≤ (G.uncolored χ₀).card
      have := hinv.uncol_le; omega
    · intro γ
      change G.colorCount χ₁ γ ≤ G.colorCount χ₀ γ + ((G.uncolored χ₀).card - (G.uncolored χ₁).card)
      have h1 := hinv.colorCount_le γ
      have h2 := hcc_χ₁ γ
      have h3 := hinv.uncol_le
      split_ifs at h2 <;> omega
    · have h1 := hinv.pot_le
      have h2 := hinv.uncol_le
      have hc1 : (uEdges U₁).card + 2 = (uEdges st.U).card := hcard_edges.1
      change 3 * (uFans U₀).card + (uEdges U₀).card ≤
        3 * ((uFans U₁).card + 2 * ((G.uncolored χ₀).card - (G.uncolored χ₁).card)) + (uEdges U₁).card
      rw [hU₁_fans]
      omega
    · dsimp only
      have hup := hinv.uncol_par_le
      have hsub_len : par₁.length ≤ st.par.length := List.length_filter_le _ _
      have hun := hinv.uncol_le
      change ((G.uncolored χ₀).card - (G.uncolored χ₁).card) + par₁.length ≤ (processed ++ [e_i]).length
      simp only [List.length_append, List.length_singleton]
      omega
    · dsimp only
      have hsteps := hinv.steps_le
      simp only [List.length_append, List.length_singleton, Nat.mul_succ]
      omega

private theorem multiPrunePre_foldl_inv [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} :
    ∀ (rem processed : List (UEdge V E)) (st : MultiPrunePreState V E),
      MultiPrunePreInv G κ α χ₀ U₀ processed rem st →
      (processed ++ rem).Nodup →
      (∀ e ∈ rem, e.color = α) →
      MultiPrunePreInv G κ α χ₀ U₀ (processed ++ rem) [] (rem.foldl (multiPrunePreStep G) st) ∧
      (G.uncolored st.χ).card ≤
        (G.uncolored (rem.foldl (multiPrunePreStep G) st).χ).card + rem.length := by
  intro rem
  induction rem with
  | nil =>
    intro processed st hinv _ _
    exact ⟨by simpa using hinv, by simp⟩
  | cons e_i tl ih =>
    intro processed st hinv hnodup hcols
    have hstep := multiPrunePreStep_spec hinv hnodup (hcols e_i (List.mem_cons_self ..))
    have huncol_step : (G.uncolored st.χ).card ≤
        (G.uncolored (multiPrunePreStep G st e_i).χ).card + 1 := by
      rcases hstep.2 with ⟨hχ, _⟩ | ⟨_, _, h1, _⟩
      · rw [hχ]; omega
      · omega
    have hnodup' : ((processed ++ [e_i]) ++ tl).Nodup := by
      simpa [List.append_assoc] using hnodup
    have hres := ih (processed ++ [e_i]) (multiPrunePreStep G st e_i) hstep.1 hnodup'
      (fun e he => hcols e (List.mem_cons_of_mem _ he))
    refine ⟨by simpa [List.foldl_cons, List.append_assoc] using hres.1, ?_⟩
    simp only [List.foldl_cons, List.length_cons]
    have h2 := hres.2
    omega

/-- Full specification of Step 0 (`multiPrunePreOn`, `vizing-for-multi.tex:137–138`):
eliminates all parallel `α`-primed u-edges from `E_α(U)` in `≤ 5 · |E_α(U)|` steps, preserves
separability, potential, and color counts, and returns a duplicate-free list `pre.par` of all
remaining `α`-primed u-edges. -/
theorem multiPrunePreOn_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {es : List (UEdge V E)} (hnodup : es.Nodup)
    (hes : ∀ e, e ∈ es ↔ e ∈ uEdgesOfColor U α) :
    let pre := multiPrunePreOn G χ U es
    G.IsPartialColoring κ pre.χ ∧
    G.IsSeparable κ pre.χ pre.U ∧
    pre.par.Nodup ∧
    (∀ e, e ∈ pre.par ↔ e ∈ uEdgesOfColor pre.U α) ∧
    (∀ e₁ ∈ uEdgesOfColor pre.U α, ∀ e₂ ∈ uEdgesOfColor pre.U α,
      e₁ ≠ e₂ → G.ends e₁.edge ≠ G.ends e₂.edge) ∧
    uEdges pre.U ⊆ uEdges U ∧
    (G.uncolored pre.χ).card ≤ (G.uncolored χ).card ∧
    ((G.uncolored χ).card - (G.uncolored pre.χ).card) + pre.par.length ≤ es.length ∧
    (∀ γ, G.colorCount pre.χ γ ≤
      G.colorCount χ γ + ((G.uncolored χ).card - (G.uncolored pre.χ).card)) ∧
    3 * (uFans U).card + (uEdges U).card ≤
      3 * ((uFans pre.U).card + 2 * ((G.uncolored χ).card - (G.uncolored pre.χ).card)) +
        (uEdges pre.U).card ∧
    pre.par.length ≤ es.length ∧
    pre.steps ≤ 5 * es.length := by
  have hinit : MultiPrunePreInv G κ α χ U [] es ⟨χ, U, [], 0⟩ :=
    ⟨hχ, hU, fun e he => (mem_uEdgesOfColor.mp ((hes e).mp he)).1, Finset.Subset.refl _, rfl,
     List.nodup_nil, fun _ h => by simp at h, fun _ h => by simp at h,
     fun _ h => by simp at h, le_refl _, fun _ => by simp, by simp, by simp, by simp⟩
  have hfold := multiPrunePre_foldl_inv es [] ⟨χ, U, [], 0⟩ hinit (by simpa using hnodup)
    (fun e he => (mem_uEdgesOfColor.mp ((hes e).mp he)).2)
  have hfin := hfold.1
  simp only [List.nil_append] at hfin
  set res := es.foldl (multiPrunePreStep G) ⟨χ, U, [], 0⟩
  have hiff : ∀ e, e ∈ res.par ↔ e ∈ uEdgesOfColor res.U α := by
    intro e
    constructor
    · exact fun h => (hfin.par_valid e h).1
    · intro h
      exact hfin.par_cover e ((hes e).mpr (uEdgesOfColor_mono hfin.uEdges_sub h)) h
  have hpar_len : res.par.length ≤ es.length := by
    have hsub : res.par.toFinset ⊆ es.toFinset := fun e he =>
      List.mem_toFinset.mpr (hfin.par_valid e (List.mem_toFinset.mp he)).2
    calc res.par.length = res.par.toFinset.card := (List.toFinset_card_of_nodup hfin.par_nodup).symm
      _ ≤ es.toFinset.card := Finset.card_le_card hsub
      _ = es.length := List.toFinset_card_of_nodup hnodup
  dsimp only [multiPrunePreOn]
  refine ⟨hfin.isPartial, hfin.sep, hfin.par_nodup, hiff,
    fun e₁ h₁ e₂ h₂ hne => hfin.par_not_parallel e₁ ((hiff e₁).mpr h₁) e₂ ((hiff e₂).mpr h₂) hne,
    hfin.uEdges_sub, hfin.uncol_le, hfin.uncol_par_le, hfin.colorCount_le, hfin.pot_le, hpar_len, ?_⟩
  have hs := hfin.steps_le
  change res.steps + res.par.length ≤ 5 * es.length
  omega

end EdgeGraph

end Vizing
