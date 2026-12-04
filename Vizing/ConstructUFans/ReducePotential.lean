module

public import Vizing.ConstructUFans.UpdatePathInv

/-!
# Lemma 7.9 and whole-run potential / color-count guarantees for `Reduce-U-Edges` (Section 7.2)

This file formalizes **Lemma 7.9** (`lem:potential for reduce`, Section 7.2,
`build-ufans.tex:246–252`) for both trivial-fan activation (`activateTrivialFan`) and every
`Update-Path` call (`updatePath`), and derives the compositional whole-run guarantees needed by
Claim 7.17 (Section 7.3) and Claim 7.12 (`ReduceTime.lean`):

* `lemma_7_9_trivial`, `lemma_7_9_updatePath`: each coloring modification removes at most 2
  `α`-primed u-edges from `E_α(U)` and either (1) extends `χ` to 1 more edge while removing at
  most 1 other u-component from `U`, or (2) adds a u-fan to `U`.
* `lemma_7_9_potential_step`: each Lemma 7.9 step preserves the Claim 7.17 potential
  `3 · (Ψ_f + 2 · Ψ_c) + Ψ_e`.
* `reduceUEdges_potential`, `reduceUEdges_uEdges_subset`, `reduceUEdges_uncolored_le`,
  `reduceUEdges_colorCount_le`: whole-run monotonicity, potential non-decrease, and per-color
  edge-count bound `m'_γ ≤ m_γ + 2 · Δc` for Section 7.3.
* `reduceLoop_delta` and `reduceUEdges_alpha_colorCount_le`: `m'_α + |ℱ'| ≤ m_α + λ_α`
  throughout `Reduce-U-Edges` (used by Claim 7.12).
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-! ### Lemma 7.9 step statement and proofs -/

/-- The per-step guarantee of **Lemma 7.9** (`lem:potential for reduce`, Section 7.2,
`build-ufans.tex:246–252`): each step either makes no changes to `χ` and `U`, or removes at most 2
u-edges from `E_α(U)` and either
1. extends `χ` to one more edge and removes at most one other u-component from `U`, or
2. adds one u-fan to `U` (removing only the 2 `α`-primed u-edges). -/
def Lemma7_9Step [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st st' : ReduceState V E) : Prop :=
  EdgeGraph.uEdges st'.U ⊆ EdgeGraph.uEdges st.U ∧
  (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card ≤ 2 ∧
  ((st'.χ = st.χ ∧ st'.U = st.U) ∨
   ((G.uncolored st'.χ).card + 1 = (G.uncolored st.χ).card ∧
      EdgeGraph.uFans st'.U ⊆ EdgeGraph.uFans st.U ∧
      (EdgeGraph.uFans st.U).card ≤ (EdgeGraph.uFans st'.U).card + 1 ∧
      (st.U \ st'.U).card ≤ (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor st'.U α).card + 1) ∨
   ((G.uncolored st'.χ).card = (G.uncolored st.χ).card ∧
      (EdgeGraph.uFans st'.U).card = (EdgeGraph.uFans st.U).card + 1 ∧
      (EdgeGraph.uEdges st.U).card ≤ (EdgeGraph.uEdges st'.U).card + 2 ∧
      (st.U \ st'.U).card = 2))

/-- **Lemma 7.9** (trivial-fan activation step, `build-ufans.tex:246–252`): activating a trivial
Vizing fan `F ∈ st.ℱ` removes `e_F` from `E_α(U)`, extends `χ` to one more edge, removes at most
one other u-component from `U`, increases `EdgeGraph.colorCount G · γ` by at most `1`, and does not
increase `EdgeGraph.colorCount G · α + |ℱ|`. -/
theorem lemma_7_9_trivial [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinp : ReduceInput G κ st.χ α st.U st.ℱ)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    let st' := (activateTrivialFan G κ st F).1
    Lemma7_9Step G α st st' ∧
    (∀ γ, EdgeGraph.colorCount G st'.χ γ ≤ EdgeGraph.colorCount G st.χ γ + 1) ∧
    EdgeGraph.colorCount G st'.χ α + st'.ℱ.card ≤ EdgeGraph.colorCount G st.χ α + st.ℱ.card := by
  have hpres := activateTrivialFan_preserves hinp hFmem htriv
  have hF := (hinp.uAvoiding F hFmem).1
  obtain ⟨eF, _, hFeF⟩ := hinp.matchesUEdges.1 F hFmem
  have hU₁_eq : eraseFanUEdge st.U F = st.U.erase (.edge eF) :=
    eraseFanUEdge_eq_of_isVizingFanOfUEdge hFeF
  have hcard_unc : (G.uncolored (G.vizing κ st.χ F).1).card + 1 = (G.uncolored st.χ).card :=
    card_uncolored_vizing hinp.isPartial hF
  have hcc : ∀ γ, EdgeGraph.colorCount G (G.vizing κ st.χ F).1 γ ≤ EdgeGraph.colorCount G st.χ γ + 1 := by
    intro γ
    have h := colorCount_vizing_le hinp.isPartial hF γ
    split_ifs at h <;> omega
  dsimp only [activateTrivialFan]
  set U₁ := eraseFanUEdge st.U F
  set q := G.vizingDamagedQuery κ st.χ F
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
  · exact le_trans hsdiff_U (le_of_eq (show 2 = (EdgeGraph.uEdgesOfColor st.U α \ EdgeGraph.uEdgesOfColor U₂ α).card + 1 by
      rw [hprim_sdiff]))
  · have hcard_er : (st.ℱ.erase F).card + 1 = st.ℱ.card := Finset.card_erase_add_one hFmem
    have hα := hcc α
    omega

/-- **Lemma 7.9** (`Update-Path` step, `build-ufans.tex:246–252`): each call to `updatePath`
satisfies `Lemma7_9Step`. -/
theorem lemma_7_9_updatePath [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    Lemma7_9Step G α st (updatePath G κ st F).1 := by
  have hspec := updatePath_spec hsimp hinv hFmem hL hPF_len hPF_min
  rcases hspec.keep_or_remove with hkeep | hrem
  · refine ⟨by rw [hkeep.2.2.2.1], by rw [hkeep.2.2.2.1]; simp,
      Or.inl ⟨hkeep.2.2.1, hkeep.2.2.2.1⟩⟩
  · refine ⟨hrem.2.2.2.1, by rw [hrem.2.2.2.2.1]; exact hrem.2.2.1, ?_⟩
    rcases hrem.2.2.2.2.2.2.2.2.2 with hopt1 | hopt2
    · exact Or.inr (Or.inl ⟨hopt1.1, hopt1.2.1, hopt1.2.2.1, hopt1.2.2.2.1⟩)
    · exact Or.inr (Or.inr ⟨hopt2.1, hopt2.2.1, hopt2.2.2.1, hopt2.2.2.2.1⟩)

/-- **Potential-function consequence of Lemma 7.9** (for Claim 7.17): any step satisfying
`Lemma7_9Step` does not increase the number of uncolored edges and does not decrease the
potential `3 · (Ψ_f + 2 · Ψ_c) + Ψ_e`. -/
theorem lemma_7_9_potential_step [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {α : ℕ} {st st' : ReduceState V E}
    (h : Lemma7_9Step G α st st') :
    (G.uncolored st'.χ).card ≤ (G.uncolored st.χ).card ∧
    3 * (EdgeGraph.uFans st.U).card + (EdgeGraph.uEdges st.U).card ≤
      3 * ((EdgeGraph.uFans st'.U).card + 2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)) +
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

/-! ### Compositional whole-run delta (`ReduceDelta`) -/

/-- Compositional whole-run accounting invariant across any sequence of `Reduce-U-Edges` steps:
monotonicity of `uEdges` and uncolored-edge count, Claim 7.17 potential non-decrease,
per-color edge-count bound `m'_γ ≤ m_γ + 2 · Δc`, and `m'_α + |ℱ'| ≤ m_α + |ℱ|`. -/
structure ReduceDelta [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st st' : ReduceState V E) : Prop where
  uEdges_sub : EdgeGraph.uEdges st'.U ⊆ EdgeGraph.uEdges st.U
  uncolored_le : (G.uncolored st'.χ).card ≤ (G.uncolored st.χ).card
  potential_le :
    3 * (EdgeGraph.uFans st.U).card + (EdgeGraph.uEdges st.U).card ≤
      3 * ((EdgeGraph.uFans st'.U).card + 2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)) +
        (EdgeGraph.uEdges st'.U).card
  colorCount_le : ∀ γ,
    EdgeGraph.colorCount G st'.χ γ ≤
      EdgeGraph.colorCount G st.χ γ + 2 * ((G.uncolored st.χ).card - (G.uncolored st'.χ).card)
  alpha_plus_fans_le :
    EdgeGraph.colorCount G st'.χ α + st'.ℱ.card ≤ EdgeGraph.colorCount G st.χ α + st.ℱ.card
  uncolored_sub_le_fans_sub :
    (G.uncolored st.χ).card + st'.ℱ.card ≤ (G.uncolored st'.χ).card + st.ℱ.card

theorem ReduceDelta.refl [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (α : ℕ) (st : ReduceState V E) :
    ReduceDelta G α st st :=
  ⟨Finset.Subset.refl _, le_rfl, by omega, fun _ => by omega, le_rfl, le_rfl⟩

theorem ReduceDelta.trans [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {α : ℕ} {st₁ st₂ st₃ : ReduceState V E}
    (h12 : ReduceDelta G α st₁ st₂) (h23 : ReduceDelta G α st₂ st₃) :
    ReduceDelta G α st₁ st₃ :=
  ⟨Finset.Subset.trans h23.uEdges_sub h12.uEdges_sub,
   le_trans h23.uncolored_le h12.uncolored_le,
   by have := h12.uncolored_le; have := h23.uncolored_le
      have := h12.potential_le; have := h23.potential_le; omega,
   fun γ => by
     have := h12.uncolored_le; have := h23.uncolored_le
     have := h12.colorCount_le γ; have := h23.colorCount_le γ; omega,
   le_trans h23.alpha_plus_fans_le h12.alpha_plus_fans_le,
   by have := h12.uncolored_sub_le_fans_sub; have := h23.uncolored_sub_le_fans_sub; omega⟩

/-- Single-step `ReduceDelta` for `activateTrivialFan`. -/
theorem activateTrivialFan_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {st : ReduceState V E}
    (hinp : ReduceInput G κ st.χ α st.U st.ℱ)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ) :
    ReduceDelta G α st (activateTrivialFan G κ st F).1 := by
  obtain ⟨h79, hcc, hα⟩ := lemma_7_9_trivial hinp hFmem htriv
  have hpot := lemma_7_9_potential_step h79
  have hunc : (G.uncolored (activateTrivialFan G κ st F).1.χ).card + 1 =
      (G.uncolored st.χ).card := card_uncolored_vizing hinp.isPartial (hinp.uAvoiding F hFmem).1
  have hcard_er : (st.ℱ.erase F).card + 1 = st.ℱ.card := Finset.card_erase_add_one hFmem
  refine ⟨h79.1, hpot.1, hpot.2, fun γ => ?_, hα, ?_⟩
  · have := hcc γ; omega
  · change (G.uncolored st.χ).card + (st.ℱ.erase F).card ≤
      (G.uncolored (activateTrivialFan G κ st F).1.χ).card + st.ℱ.card
    omega

/-- `ReduceDelta` across `activateTrivialFansList`. -/
theorem activateTrivialFansList_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} (l : List (VizingFan V E)) :
    ∀ {st : ReduceState V E},
      ReduceInput G κ st.χ α st.U st.ℱ →
      ReduceDelta G α st (activateTrivialFansList G κ st l).1 := by
  induction l with
  | nil => intro st _; exact ReduceDelta.refl G α st
  | cons F rest ih =>
    intro st hinp
    dsimp only [activateTrivialFansList]
    split_ifs with hcond
    · have h1 := activateTrivialFan_delta hinp hcond.1 hcond.2
      have hpres := activateTrivialFan_preserves hinp hcond.1 hcond.2
      exact h1.trans (ih hpres.1)
    · exact ih hinp

/-- Single-step `ReduceDelta` for `updatePath`. -/
theorem updatePath_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st)
    {F : VizingFan V E} (hFmem : F ∈ st.ℱ)
    (hL : 1 ≤ st.L)
    (hPF_len : (st.pref F).length = st.L - 1)
    (hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length) :
    ReduceDelta G α st (updatePath G κ st F).1 := by
  have hspec := updatePath_spec hsimp hinv hFmem hL hPF_len hPF_min
  have h79 := lemma_7_9_updatePath hsimp hinv hFmem hL hPF_len hPF_min
  have hpot := lemma_7_9_potential_step h79
  rcases hspec.keep_or_remove with hkeep | hrem
  · refine ⟨h79.1, hpot.1, hpot.2, fun γ => by rw [hkeep.2.2.1]; omega,
      by rw [hkeep.2.2.1, hkeep.2.1], by rw [hkeep.2.2.1, hkeep.2.1]⟩
  · have hcard_dec : (updatePath G κ st F).1.ℱ.card + 1 ≤ st.ℱ.card := by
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

/-- `ReduceDelta` across `reduceRoundList`. -/
theorem reduceRoundList_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} (rest : List (VizingFan V E)) :
    ∀ {st : ReduceState V E},
      rest.Nodup →
      ReduceInv G κ α st →
      RoundInv st rest →
      ReduceDelta G α st (reduceRoundList G κ st rest).1 := by
  induction rest with
  | nil => intro st _ _ _; exact ReduceDelta.refl G α st
  | cons F tl ih =>
    intro st hnodup hinv hrnd
    rw [List.nodup_cons] at hnodup
    dsimp only [reduceRoundList]
    split_ifs with hFmem
    · have hPF_len : (st.pref F).length = st.L - 1 := hrnd.2.1 F hFmem List.mem_cons_self
      have hPF_min : ∀ F' ∈ st.ℱ, (st.pref F).length ≤ (st.pref F').length := by
        intro F' hF'
        by_cases hmem : F' ∈ F :: tl
        · have := hrnd.2.1 F' hF' hmem; omega
        · have := hrnd.2.2 F' hF' hmem; omega
      have hstep := updatePath_spec hsimp hinv hFmem hrnd.1 hPF_len hPF_min
      have hdelta1 := updatePath_delta hsimp hinv hFmem hrnd.1 hPF_len hPF_min
      set st₁ := (updatePath G κ st F).1
      have hrnd₁ : RoundInv st₁ tl := by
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
    · have hrnd' : RoundInv st tl :=
        ⟨hrnd.1, fun F' hF' htl => hrnd.2.1 F' hF' (List.mem_cons_of_mem F htl),
         fun F' hF' hnot_tl => hrnd.2.2 F' hF' (fun hm =>
           (List.mem_cons.mp hm).elim (fun heq => hFmem (heq ▸ hF')) hnot_tl)⟩
      exact ih hnodup.2 hinv hrnd'

/-- `ReduceDelta` across `reduceRound`. -/
theorem reduceRound_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {st : ReduceState V E}
    (hinv : ReduceInv G κ α st) (h76 : Invariant7_6 st) :
    ReduceDelta G α st (reduceRound G κ st).1 := by
  dsimp only [reduceRound]
  set st_inc : ReduceState V E := { st with L := st.L + 1 }
  have hinv_inc : ReduceInv G κ α st_inc :=
    ⟨hinv.isPartial,
      ⟨hinv.inv75.pref_is_prefix, hinv.inv75.pref_edge_disjoint, hinv.inv75.S_eq_union,
        hinv.inv75.isSeparable, hinv.inv75.card_eq, hinv.inv75.uAvoiding, hinv.inv75.vertexDisjoint⟩,
      hinv.matchesUEdges, hinv.nonTrivial,
      hinv.centers_disjoint_prefs, fun F hF => by dsimp only [st_inc]; have := hinv.pref_le_L F hF; omega⟩
  have hrnd_inc : RoundInv st_inc st_inc.ℱ.toList :=
    ⟨by dsimp only [st_inc]; omega,
     fun F hF _ => by dsimp only [st_inc]; rw [h76 F hF]; omega,
     fun F hF hnot => absurd (Finset.mem_toList.mpr hF) hnot⟩
  have h := reduceRoundList_delta hsimp st_inc.ℱ.toList (Finset.nodup_toList _) hinv_inc hrnd_inc
  exact ⟨h.uEdges_sub, h.uncolored_le, h.potential_le, h.colorCount_le,
    h.alpha_plus_fans_le, h.uncolored_sub_le_fans_sub⟩

/-- `ReduceDelta` across `reduceLoop`. -/
theorem reduceLoop_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α lam0 : ℕ} (fuel : ℕ) :
    ∀ {st : ReduceState V E},
      ReduceInv G κ α st →
      Invariant7_6 st →
      ReduceDelta G α st (reduceLoop G κ lam0 st fuel).1 := by
  induction fuel with
  | zero => intro st _ _; exact ReduceDelta.refl G α st
  | succ fuel ih =>
    intro st hinv h76
    dsimp only [reduceLoop]
    split_ifs with hstop
    · exact ReduceDelta.refl G α st
    · have h1 := reduceRound_inv hsimp hinv h76
      exact (reduceRound_delta hsimp hinv h76).trans (ih h1.1 h1.2.1)

/-! ### Whole-run corollaries for `reduceUEdges` (interfaces for Section 7.3 and Claim 7.12) -/

/-- Whole-run `ReduceDelta` for `reduceUEdges`. -/
theorem reduceUEdges_delta [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    ReduceDelta G α (initReduceState χ U ℱ) (reduceUEdges G κ χ U ℱ).state := by
  dsimp only [reduceUEdges]
  have h1 := activateTrivialFans_inv hinp
  have hd1 := activateTrivialFansList_delta (st := initReduceState χ U ℱ)
    (initReduceState χ U ℱ).ℱ.toList hinp
  exact hd1.trans (reduceLoop_delta hsimp (lam0 := ℱ.card) (G.edges.card + 1) h1.1 h1.2.1)

/-- `reduceUEdges` does not increase the number of uncolored edges. -/
theorem reduceUEdges_uncolored_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    (G.uncolored (reduceUEdges G κ χ U ℱ).state.χ).card ≤ (G.uncolored χ).card :=
  (reduceUEdges_delta hsimp hinp).uncolored_le

/-- `reduceUEdges` only removes u-edges from `U` (never adds new u-edges). -/
theorem reduceUEdges_uEdges_subset [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    EdgeGraph.uEdges (reduceUEdges G κ χ U ℱ).state.U ⊆ EdgeGraph.uEdges U :=
  (reduceUEdges_delta hsimp hinp).uEdges_sub

/-- **Whole-run potential bound from Lemma 7.9** (for Claim 7.17 in Section 7.3):
`3 · Ψ_f + Ψ_e` does not decrease when accounting for newly colored edges via `2 · Δc`, i.e.,
`3 · |EdgeGraph.uFans U| + |EdgeGraph.uEdges U| ≤ 3 · (|EdgeGraph.uFans U'| + 2 · (|uncolored χ| - |uncolored χ'|)) + |EdgeGraph.uEdges U'|`. -/
theorem reduceUEdges_potential [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    3 * (EdgeGraph.uFans U).card + (EdgeGraph.uEdges U).card ≤
      3 * ((EdgeGraph.uFans res.state.U).card +
            2 * ((G.uncolored χ).card - (G.uncolored res.state.χ).card)) +
        (EdgeGraph.uEdges res.state.U).card :=
  (reduceUEdges_delta hsimp hinp).potential_le

/-- Per-color edge-count bound across `reduceUEdges` (for Section 7.3): for every color `γ`,
`EdgeGraph.colorCount G χ' γ ≤ EdgeGraph.colorCount G χ γ + 2 · (|uncolored χ| - |uncolored χ'|)`. -/
theorem reduceUEdges_colorCount_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) (γ : ℕ) :
    let res := reduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ γ ≤
      EdgeGraph.colorCount G χ γ + 2 * ((G.uncolored χ).card - (G.uncolored res.state.χ).card) :=
  (reduceUEdges_delta hsimp hinp).colorCount_le γ

/-- Alpha-colored edge count bound across `reduceUEdges`: `m'_α + |ℱ'| ≤ m_α + |ℱ|`. -/
theorem reduceUEdges_alpha_colorCount_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) :
    let res := reduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ α + res.state.ℱ.card ≤ EdgeGraph.colorCount G χ α + ℱ.card :=
  (reduceUEdges_delta hsimp hinp).alpha_plus_fans_le

/-- Per-color edge-count bound in terms of `λ_α = |E_α(U)|` (used in Claim 7.15):
for every color `γ`, `m'_γ ≤ m_γ + 2 · |E_α(U)|`. -/
theorem reduceUEdges_colorCount_le_primed [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (hinp : ReduceInput G κ χ α U ℱ) (γ : ℕ) :
    let res := reduceUEdges G κ χ U ℱ
    EdgeGraph.colorCount G res.state.χ γ ≤ EdgeGraph.colorCount G χ γ + 2 * (EdgeGraph.uEdgesOfColor U α).card := by
  have hd := reduceUEdges_delta hsimp hinp
  have h1 := hd.colorCount_le γ
  have h2 := hd.uncolored_sub_le_fans_sub
  have hcard : ℱ.card = (EdgeGraph.uEdgesOfColor U α).card :=
    hinp.matchesUEdges.card_eq hinp.vertexDisjoint
  dsimp only [initReduceState] at h1 h2
  omega

end Vizing
