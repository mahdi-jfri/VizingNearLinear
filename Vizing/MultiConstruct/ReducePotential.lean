module

public import Vizing.MultiConstruct.UpdatePathInv
import Vizing.ConstructUFans.UpdatePathInv

/-!
# Multigraph Lemma 7.9 and whole-run potential / color-count guarantees for `Reduce-U-Edges` (Appendix A.3 / Section 7.2)

This file formalizes **Lemma 7.9** (`lem:potential for reduce`, Section 7.2,
`build-ufans.tex:246–252`, lifted to multigraphs in Appendix A.3) for both trivial-fan activation
(`activateTrivialMultiFan`) and every multigraph `Update-Path` call (`multiUpdatePath`), and
derives the compositional whole-run guarantees needed by Claim 7.17 and Claim 7.12:

* `multi_lemma_7_9_trivial`, `multi_lemma_7_9_updatePath`: each coloring modification removes at
  most 2 `α`-primed u-edges from `E_α(U)` and either (1) extends `χ` to 1 more edge while removing
  at most 1 other u-component from `U`, or (2) adds a u-fan to `U`.
* `multi_lemma_7_9_potential_step`: each Lemma 7.9 step preserves the Claim 7.17 potential
  `3 · (Ψ_f + 2 · Ψ_c) + Ψ_e`.
* `multiReduceUEdges_potential`, `multiReduceUEdges_uEdges_subset`, `multiReduceUEdges_uncolored_le`,
  `multiReduceUEdges_colorCount_le`, `multiReduceUEdges_alpha_colorCount_le`,
  `multiReduceUEdges_colorCount_le_primed`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Multigraph Lemma 7.9 step statement and proofs -/

/-- The per-step guarantee of **multigraph Lemma 7.9** (`lem:potential for reduce`,
`build-ufans.tex:246–252`, Appendix A.3): each step either makes no changes to `χ` and `U`, or
removes at most 2 u-edges from `E_α(U)` and either
1. extends `χ` to one more edge and removes at most one other u-component from `U`, or
2. adds one u-fan to `U` (removing only the 2 `α`-primed u-edges). -/
def MultiLemma7_9Step [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st st' : MultiReduceState V E) : Prop :=
  EdgeGraph.uEdges st'.U ⊆ EdgeGraph.uEdges st.U ∧
  (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card ≤ 2 ∧
  ((st'.χ = st.χ ∧ st'.U = st.U) ∨
   ((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
      EdgeGraph.uFans st'.U ⊆ EdgeGraph.uFans st.U ∧
      (EdgeGraph.uFans st.U).card ≤ (EdgeGraph.uFans st'.U).card + 1 ∧
      (st.U \ st'.U).card ≤
        (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card + 1) ∨
   ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
      (EdgeGraph.uFans st'.U).card = (EdgeGraph.uFans st.U).card + 1 ∧
      (EdgeGraph.uEdges st.U).card ≤ (EdgeGraph.uEdges st'.U).card + 2 ∧
      (st.U \ st'.U).card = 2))

/-- **Multigraph Lemma 7.9** (trivial-fan activation step): activating a trivial multigraph Vizing
fan `F ∈ st.ℱ` removes `e_F` from `E_α(U)`, extends `χ` to one more edge, removes at most one
other u-component from `U`, increases `EdgeGraph.colorCount G · γ` by at most `1`, and does not
increase `EdgeGraph.colorCount G · α + |ℱ|`. -/
theorem multi_lemma_7_9_trivial [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinp : MultiReduceInput G κ μ st.χ α st.U st.ℱ)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    let st' := (activateTrivialMultiFan G κ st F).1
    MultiLemma7_9Step G α st st' ∧
    (∀ γ, EdgeGraph.colorCount G st'.χ γ ≤ EdgeGraph.colorCount G st.χ γ + 1) ∧
    EdgeGraph.colorCount G st'.χ α + st'.ℱ.card ≤ EdgeGraph.colorCount G st.χ α + st.ℱ.card := by
  have hpres := activateTrivialMultiFan_preserves hinp hFmem htriv
  have hF := (hinp.uAvoiding F hFmem).1
  obtain ⟨eF, _, hFeF⟩ := hinp.matchesUEdges.1 F hFmem
  have hU₁_eq : eraseMultiFanUEdge st.U F = st.U.erase (.edge eF) :=
    eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF
  have hcard_unc : (G.uncolored (G.multiVizing κ st.χ F).1).card + 1 = (G.uncolored st.χ).card :=
    card_uncolored_multiVizing hinp.isPartial hF
  have hcc : ∀ γ, EdgeGraph.colorCount G (G.multiVizing κ st.χ F).1 γ ≤
      EdgeGraph.colorCount G st.χ γ + 1 := by
    intro γ
    have h := colorCount_multiVizing_le hinp.isPartial hF γ
    split_ifs at h <;> omega
  dsimp only [activateTrivialMultiFan]
  set U₁ := eraseMultiFanUEdge st.U F
  set q := G.multiVizingDamagedQuery κ st.χ F
  set U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  have hU₂_sub : U₂ ⊆ st.U := hpres.2.2.1
  have hprim_sub : EdgeGraph.uEdgesOfColor U₂ α ⊆ EdgeGraph.uEdgesOfColor st.U α :=
    primedUEdges_subset_of_subset hU₂_sub
  have hprim_sdiff : (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₂ α).card = 1 := by
    have hcard2 : (st.ℱ.erase F).card = (EdgeGraph.uEdgesOfColor U₂ α).card :=
      hpres.1.matchesUEdges.card_eq hpres.1.vertexDisjoint
    have hcard_er : (st.ℱ.erase F).card + 1 = st.ℱ.card := Finset.card_erase_add_one hFmem
    rw [Finset.card_sdiff_of_subset hprim_sub,
      ← hinp.matchesUEdges.card_eq hinp.vertexDisjoint, ← hcard2]
    omega
  have hU₁_fans : (EdgeGraph.uFans st.U).card = (EdgeGraph.uFans U₁).card := by
    rw [show U₁ = st.U.erase (.edge eF) from hU₁_eq, card_uFans_erase_edge]
  have hU₂_fans : (EdgeGraph.uFans U₁).card ≤ (EdgeGraph.uFans U₂).card + 1 := by
    dsimp only [U₂]
    cases EdgeGraph.findComponent U₁ q.1 q.2 with
    | none => dsimp only; omega
    | some g => dsimp only; exact card_uFans_erase_le U₁ g
  have hU₂_card : st.U.card ≤ U₂.card + 2 := by
    have h1 : st.U.card ≤ U₁.card + 1 := by
      rw [show U₁ = st.U.erase (.edge eF) from hU₁_eq]
      by_cases hmem : UComponent.edge eF ∈ st.U
      · have := Finset.card_erase_add_one hmem; omega
      · rw [Finset.erase_eq_of_notMem hmem]; omega
    have h2 : U₁.card ≤ U₂.card + 1 := by
      dsimp only [U₂]
      cases EdgeGraph.findComponent U₁ q.1 q.2 with
      | none => dsimp only; omega
      | some g =>
        dsimp only
        by_cases hmem : g ∈ U₁
        · have := Finset.card_erase_add_one hmem; omega
        · rw [Finset.erase_eq_of_notMem hmem]; omega
    omega
  have hsdiff_U : (st.U \ U₂).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hU₂_sub]; omega
  refine ⟨⟨uEdges_subset_of_subset hU₂_sub, ?_, Or.inr (Or.inl ⟨hcard_unc,
    uFans_subset_of_subset hU₂_sub,
    le_trans (le_of_eq hU₁_fans) hU₂_fans, ?_⟩)⟩, hcc, ?_⟩
  · exact le_trans (le_of_eq hprim_sdiff) (by omega)
  · exact le_trans hsdiff_U
      (le_of_eq (show 2 = (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₂ α).card + 1 by
        rw [hprim_sdiff]))
  · have hcard_er : (st.ℱ.erase F).card + 1 = st.ℱ.card := Finset.card_erase_add_one hFmem
    have hα := hcc α
    omega

/-- **Multigraph Lemma 7.9** (`Update-Path` step): each call to `multiUpdatePath` satisfies
`MultiLemma7_9Step`. -/
theorem multi_lemma_7_9_updatePath [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    MultiLemma7_9Step G α st (multiUpdatePath G κ st F).1 := by
  have hspec := multiUpdatePath_spec hinv hFmem hL hPF_len hPF_min
  rcases hspec.keep_or_remove with hkeep | hrem
  · refine ⟨by rw [hkeep.2.2.2.1], by rw [hkeep.2.2.2.1]; simp,
      Or.inl ⟨hkeep.2.2.1, hkeep.2.2.2.1⟩⟩
  · refine ⟨hrem.2.2.2.1, by rw [hrem.2.2.2.2.1]; exact hrem.2.2.1, ?_⟩
    rcases hrem.2.2.2.2.2.2.2.2.2 with hopt1 | hopt2
    · exact Or.inr (Or.inl ⟨hopt1.1, hopt1.2.1, hopt1.2.2.1, hopt1.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨hopt2.1, hopt2.2.1, hopt2.2.2.1, hopt2.2.2.2.1⟩)

/-- **Potential-function consequence of multigraph Lemma 7.9** (for Claim 7.17): any step
satisfying `MultiLemma7_9Step` does not increase the number of uncolored edges and does not
decrease the potential `3 · (Ψ_f + 2 · Ψ_c) + Ψ_e`. -/
theorem multi_lemma_7_9_potential_step [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {α : ℕ} {st st' : MultiReduceState V E}
    (h : MultiLemma7_9Step G α st st') :
    (G.uncolored st'.χ).card ≤ (G.uncolored st.χ).card ∧
    3 * (EdgeGraph.uFans st.U).card + (EdgeGraph.uEdges st.U).card ≤
      3 * ((EdgeGraph.uFans st'.U).card +
            2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)) +
        (EdgeGraph.uEdges st'.U).card := by
  rcases h with ⟨huE_sub, hprim_le, hcases⟩
  rcases hcases with ⟨hχ, hU⟩ | ⟨hunc, huF_sub, huF_le, hUsdiff⟩ | ⟨hunc, huF_eq, huE_le, _⟩
  · rw [hχ, hU]; exact ⟨le_rfl, by omega⟩
  · have hU_sub : st'.U ⊆ st.U := by
      intro g hg
      cases g with
      | edge e => exact EdgeGraph.mem_uEdges.mp (huE_sub (EdgeGraph.mem_uEdges.mpr hg))
      | fan f => exact EdgeGraph.mem_uFans.mp (huF_sub (EdgeGraph.mem_uFans.mpr hg))
    have hcard_st := EdgeGraph.card_uFans_add_card_uEdges st.U
    have hcard_st' := EdgeGraph.card_uFans_add_card_uEdges st'.U
    have hcard_sdiff : (st.U \ st'.U).card = st.U.card - st'.U.card :=
      Finset.card_sdiff_of_subset hU_sub
    have hcard_le : st'.U.card ≤ st.U.card := Finset.card_le_card hU_sub
    exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩

/-! ### Compositional whole-run delta (`MultiReduceDelta`) -/

/-- Compositional whole-run accounting invariant across any sequence of multigraph
`Reduce-U-Edges` steps: monotonicity of `uEdges` and uncolored-edge count, Claim 7.17 potential
non-decrease, per-color edge-count bound `m'_γ ≤ m_γ + 2 · Δc`, and `m'_α + |ℱ'| ≤ m_α + |ℱ|`. -/
structure MultiReduceDelta [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st st' : MultiReduceState V E) : Prop where
  uEdges_sub : EdgeGraph.uEdges st'.U ⊆ EdgeGraph.uEdges st.U
  uncolored_le : (G.uncolored st'.χ).card ≤ (G.uncolored st.χ).card
  potential_le :
    3 * (EdgeGraph.uFans st.U).card + (EdgeGraph.uEdges st.U).card ≤
      3 * ((EdgeGraph.uFans st'.U).card +
            2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)) +
        (EdgeGraph.uEdges st'.U).card
  colorCount_le : ∀ γ,
    EdgeGraph.colorCount G st'.χ γ ≤
      EdgeGraph.colorCount G st.χ γ + 2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)
  alpha_plus_fans_le :
    EdgeGraph.colorCount G st'.χ α + st'.ℱ.card ≤ EdgeGraph.colorCount G st.χ α + st.ℱ.card
  uncolored_sub_le_fans_sub :
    (G.uncolored st.χ).card + st'.ℱ.card ≤ (G.uncolored st'.χ).card + st.ℱ.card

theorem MultiReduceDelta.refl [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st : MultiReduceState V E) :
    MultiReduceDelta G α st st :=
  ⟨Finset.Subset.refl _, le_rfl, by omega, fun _ => by omega, le_rfl, le_rfl⟩

theorem MultiReduceDelta.trans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {α : ℕ} {st₁ st₂ st₃ : MultiReduceState V E}
    (h12 : MultiReduceDelta G α st₁ st₂) (h23 : MultiReduceDelta G α st₂ st₃) :
    MultiReduceDelta G α st₁ st₃ :=
  ⟨Finset.Subset.trans h23.uEdges_sub h12.uEdges_sub,
   le_trans h23.uncolored_le h12.uncolored_le,
   by have := h12.uncolored_le; have := h23.uncolored_le
      have := h12.potential_le; have := h23.potential_le; omega,
   fun γ => by
     have := h12.uncolored_le; have := h23.uncolored_le
     have := h12.colorCount_le γ; have := h23.colorCount_le γ; omega,
   le_trans h23.alpha_plus_fans_le h12.alpha_plus_fans_le,
   by have := h12.uncolored_sub_le_fans_sub; have := h23.uncolored_sub_le_fans_sub; omega⟩

/-- Single-step `MultiReduceDelta` for `activateTrivialMultiFan`. -/
theorem activateTrivialMultiFan_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinp : MultiReduceInput G κ μ st.χ α st.U st.ℱ)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    MultiReduceDelta G α st (activateTrivialMultiFan G κ st F).1 := by
  obtain ⟨h79, hcc, hα⟩ := multi_lemma_7_9_trivial hinp hFmem htriv
  have hpot := multi_lemma_7_9_potential_step h79
  have hunc : (G.uncolored (activateTrivialMultiFan G κ st F).1.χ).card + 1 =
      (G.uncolored st.χ).card :=
    card_uncolored_multiVizing hinp.isPartial (hinp.uAvoiding F hFmem).1
  have hcard_er : (st.ℱ.erase F).card + 1 = st.ℱ.card := Finset.card_erase_add_one hFmem
  refine ⟨h79.1, hpot.1, hpot.2, fun γ => ?_, hα, ?_⟩
  · have := hcc γ; omega
  · change (G.uncolored st.χ).card + (st.ℱ.erase F).card ≤
      (G.uncolored (activateTrivialMultiFan G κ st F).1.χ).card + st.ℱ.card
    omega

/-- `MultiReduceDelta` across `activateTrivialMultiFansList`. -/
theorem activateTrivialMultiFansList_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} (l : List (MultiVizingFan V E)) :
    ∀ {st : MultiReduceState V E},
      MultiReduceInput G κ μ st.χ α st.U st.ℱ →
      MultiReduceDelta G α st (activateTrivialMultiFansList G κ st l).1 := by
  induction l with
  | nil => intro st _; exact MultiReduceDelta.refl G α st
  | cons F rest ih =>
    intro st hinp
    dsimp only [activateTrivialMultiFansList]
    split_ifs with hcond
    · have h1 := activateTrivialMultiFan_delta hinp hcond.1 hcond.2
      have hpres := activateTrivialMultiFan_preserves hinp hcond.1 hcond.2
      exact h1.trans (ih hpres.1)
    · exact ih hinp

/-- Single-step `MultiReduceDelta` for `multiUpdatePath`. -/
theorem multiUpdatePath_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F : MultiVizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    MultiReduceDelta G α st (multiUpdatePath G κ st F).1 := by
  have hspec := multiUpdatePath_spec hinv hFmem hL hPF_len hPF_min
  have h79 := multi_lemma_7_9_updatePath hinv hFmem hL hPF_len hPF_min
  have hpot := multi_lemma_7_9_potential_step h79
  rcases hspec.keep_or_remove with hkeep | hrem
  · refine ⟨h79.1, hpot.1, hpot.2, fun γ => by rw [hkeep.2.2.1]; omega,
      by rw [hkeep.2.2.1, hkeep.2.1], by rw [hkeep.2.2.1, hkeep.2.1]⟩
  · have hcard_dec : (multiUpdatePath G κ st F).1.ℱ.card + 1 ≤ st.ℱ.card := by
      have h1 := Finset.card_le_card hrem.2.1
      have h2 := Finset.card_erase_add_one hFmem
      omega
    refine ⟨h79.1, hpot.1, hpot.2, fun γ => ?_, hrem.2.2.2.2.2.2.2.1, ?_⟩
    · rcases hrem.2.2.2.2.2.2.2.2.2 with hopt1 | hopt2
      · have := hopt1.1; have := hopt1.2.2.2.2 γ; omega
      · have := hopt2.1; have := hopt2.2.2.2.2 γ; omega
    · rcases hrem.2.2.2.2.2.2.2.2.2 with hopt1 | hopt2
      · have := hopt1.1; omega
      · have := hopt2.1; omega

/-- `MultiReduceDelta` across `multiReduceRoundList`. -/
theorem multiReduceRoundList_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} (rest : List (MultiVizingFan V E)) :
    ∀ {st : MultiReduceState V E},
      rest.Nodup →
      MultiReduceInv G κ μ α st →
      MultiRoundInv st rest →
      MultiReduceDelta G α st (multiReduceRoundList G κ st rest).1 := by
  induction rest with
  | nil => intro st _ _ _; exact MultiReduceDelta.refl G α st
  | cons F tl ih =>
    intro st hnodup hinv hrnd
    rw [List.nodup_cons] at hnodup
    dsimp only [multiReduceRoundList]
    split_ifs with hFmem
    · have hPF_len : (st.pref F).length = st.L - 1 := hrnd.2.1 F hFmem List.mem_cons_self
      have hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length := by
        intro F' hF'
        by_cases hmem : F' ∈ F :: tl
        · have := hrnd.2.1 F' hF' hmem; omega
        · have := hrnd.2.2 F' hF' hmem; omega
      have hstep := multiUpdatePath_spec hinv hFmem hrnd.1 hPF_len hPF_min
      have hdelta1 := multiUpdatePath_delta hinv hFmem hrnd.1 hPF_len hPF_min
      set st₁ := (multiUpdatePath G κ st F).1
      have hrnd₁ : MultiRoundInv st₁ tl := by
        refine ⟨by rw [hstep.L_eq]; exact hrnd.1, ?_, ?_⟩
        · intro F' hF' htl
          have hne : F' ≠ F := fun h => hnodup.1 (h ▸ htl)
          rw [hstep.pref_other F' hF' hne, hstep.L_eq]
          exact hrnd.2.1 F' (hstep.fans_sub hF') (List.mem_cons_of_mem F htl)
        · intro F' hF' hnot_tl
          by_cases h1 : F' = F
          · subst h1
            rcases hstep.keep_or_remove with hkeep | hrem
            · rw [hkeep.2.2.2.2.2.1, hstep.L_eq, hPF_len]; have := hrnd.1; omega
            · exact absurd hF' hrem.1
          · rw [hstep.pref_other F' hF' h1, hstep.L_eq]
            exact hrnd.2.2 F' (hstep.fans_sub hF') (fun hm =>
              (List.mem_cons.mp hm).elim h1 hnot_tl)
      exact hdelta1.trans (ih hnodup.2 hstep.inv' hrnd₁)
    · have hrnd' : MultiRoundInv st tl :=
        ⟨hrnd.1, fun F' hF' htl => hrnd.2.1 F' hF' (List.mem_cons_of_mem F htl),
         fun F' hF' hnot_tl => hrnd.2.2 F' hF' (fun hm =>
           (List.mem_cons.mp hm).elim (fun heq => hFmem (heq ▸ hF')) hnot_tl)⟩
      exact ih hnodup.2 hinv hrnd'

/-- `MultiReduceDelta` across `multiReduceRound`. -/
theorem multiReduceRound_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st) (h76 : MultiInvariant7_6 st) :
    MultiReduceDelta G α st (multiReduceRound G κ st).1 := by
  dsimp only [multiReduceRound]
  set st_inc : MultiReduceState V E := { st with L := st.L + 1 }
  have hinv_inc : MultiReduceInv G κ μ α st_inc :=
    ⟨hinv.isPartial,
      ⟨hinv.inv75.pref_is_prefix, hinv.inv75.pref_not_parallel, hinv.inv75.S_eq_union,
        hinv.inv75.isSeparable, hinv.inv75.card_eq, hinv.inv75.uAvoiding, hinv.inv75.vertexDisjoint⟩,
      hinv.matchesUEdges, hinv.nonTrivial,
      hinv.centers_disjoint_prefs,
      fun F hF => by dsimp only [st_inc]; have := hinv.pref_le_L F hF; omega⟩
  have hrnd_inc : MultiRoundInv st_inc st_inc.ℱ.toList :=
    ⟨by dsimp only [st_inc]; omega,
     fun F hF _ => by dsimp only [st_inc]; rw [h76 F hF]; omega,
     fun F hF hnot => absurd (Finset.mem_toList.mpr hF) hnot⟩
  have h := multiReduceRoundList_delta st_inc.ℱ.toList (Finset.nodup_toList _) hinv_inc hrnd_inc
  exact ⟨h.uEdges_sub, h.uncolored_le, h.potential_le, h.colorCount_le,
    h.alpha_plus_fans_le, h.uncolored_sub_le_fans_sub⟩

/-- `MultiReduceDelta` across `multiReduceLoop`. -/
theorem multiReduceLoop_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : MultiReduceState V E},
      MultiReduceInv G κ μ α st →
      MultiInvariant7_6 st →
      MultiReduceDelta G α st (multiReduceLoop G κ lam0 st fuel).1 := by
  induction fuel with
  | zero => intro st _ _; exact MultiReduceDelta.refl G α st
  | succ fuel ih =>
    intro st hinv h76
    dsimp only [multiReduceLoop]
    split_ifs with hstop
    · exact MultiReduceDelta.refl G α st
    · have h1 := multiReduceRound_inv hinv h76
      exact (multiReduceRound_delta hinv h76).trans (ih h1.1 h1.2.1)

/-! ### Whole-run corollaries for `multiReduceUEdges` -/

/-- Whole-run `MultiReduceDelta` for `multiReduceUEdges`. -/
theorem multiReduceUEdges_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    MultiReduceDelta G α (initMultiReduceState χ U ℱ) (multiReduceUEdges G κ χ U ℱ).state := by
  dsimp only [multiReduceUEdges]
  have h1 := activateTrivialMultiFans_inv hinp
  have hd1 := activateTrivialMultiFansList_delta (st := initMultiReduceState χ U ℱ)
    (initMultiReduceState χ U ℱ).ℱ.toList hinp
  exact hd1.trans (multiReduceLoop_delta (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1)

/-- `multiReduceUEdges` does not increase the number of uncolored edges. -/
theorem multiReduceUEdges_uncolored_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    (G.uncolored (multiReduceUEdges G κ χ U ℱ).state.χ).card ≤ (G.uncolored χ).card :=
  (multiReduceUEdges_delta hinp).uncolored_le

/-- `multiReduceUEdges` only removes u-edges from `U` (never adds new u-edges). -/
theorem multiReduceUEdges_uEdges_subset [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    EdgeGraph.uEdges (multiReduceUEdges G κ χ U ℱ).state.U ⊆ EdgeGraph.uEdges U :=
  (multiReduceUEdges_delta hinp).uEdges_sub

/-- **Whole-run potential bound from multigraph Lemma 7.9** (for Claim 7.17):
`3 · Ψ_f + Ψ_e` does not decrease when accounting for newly colored edges via `2 · Δc`. -/
theorem multiReduceUEdges_potential [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    let res := multiReduceUEdges G κ χ U ℱ
    3 * (EdgeGraph.uFans U).card + (EdgeGraph.uEdges U).card ≤
      3 * ((EdgeGraph.uFans res.state.U).card +
            2 * ((G.uncolored χ).card - (G.uncolored res.state.χ).card)) +
        (EdgeGraph.uEdges res.state.U).card :=
  (multiReduceUEdges_delta hinp).potential_le

/-- Per-color edge-count bound across `multiReduceUEdges`: for every color `γ`,
`EdgeGraph.colorCount G χ' γ ≤ EdgeGraph.colorCount G χ γ + 2 · (|uncolored χ| - |uncolored χ'|)`. -/
theorem multiReduceUEdges_colorCount_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) (γ : ℕ) :
    let res := multiReduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ γ ≤
      EdgeGraph.colorCount G χ γ + 2 * ((G.uncolored χ).card - (G.uncolored res.state.χ).card) :=
  (multiReduceUEdges_delta hinp).colorCount_le γ

/-- Alpha-colored edge count bound across `multiReduceUEdges`: `m'_α + |ℱ'| ≤ m_α + |ℱ|`. -/
theorem multiReduceUEdges_alpha_colorCount_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) :
    let res := multiReduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ α + res.state.ℱ.card ≤
      EdgeGraph.colorCount G χ α + ℱ.card :=
  (multiReduceUEdges_delta hinp).alpha_plus_fans_le

/-- Per-color edge-count bound in terms of `λ_α = |E_α(U)|` (used in Claim 7.15):
for every color `γ`, `m'_γ ≤ m_γ + 2 · |E_α(U)|`. -/
theorem multiReduceUEdges_colorCount_le_primed [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (hinp : MultiReduceInput G κ μ χ α U ℱ) (γ : ℕ) :
    let res := multiReduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ γ ≤
      EdgeGraph.colorCount G χ γ + 2 * (EdgeGraph.uEdgesOfColor U α).card := by
  have hd := multiReduceUEdges_delta hinp
  have h1 := hd.colorCount_le γ
  have h2 := hd.uncolored_sub_le_fans_sub
  have hcard : ℱ.card = (EdgeGraph.uEdgesOfColor U α).card :=
    hinp.matchesUEdges.card_eq hinp.vertexDisjoint
  dsimp only [initMultiReduceState] at h1 h2
  omega

end Vizing
