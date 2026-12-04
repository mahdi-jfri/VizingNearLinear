module

public import Vizing.MultiConstruct.Prune
public import Vizing.MultiConstruct.ReduceTime
public import Vizing.ConstructUFans.Main
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multigraph Algorithm 4 (`Construct-U-Fans`), Claims 7.15 & 7.17, Lemma 7.16, and Lemma A.7 (Appendix A.3 / Section 7.3)

This file formalizes Algorithm 4 (`Construct-U-Fans`) on loopless multigraphs with multigraph
`Prune-Vizing-Fans` (including Step 0 for parallel `α`-primed u-edges) and multigraph
`Reduce-U-Edges` (including Strengthened Invariant 7.5 and the new parallel-edge Case 2') plugged
in directly, and proves the analysis of Appendix A.3 (`vizing-for-multi.tex:80–89, 125–153`) and
Section 7.3 (`build-ufans.tex:6–19, 326–368`) from S. Assadi, S. Behnezhad, S. Bhattacharya,
M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `multiConstructUFansStep` and `multiConstructUFans` (**Multigraph Algorithm 4**): reuses
  `ConstructState` and `initUEdgesFrom` (`Vizing/ConstructUFans/`) via `singleOfMultiOracle clrs`
  to build the initial separable collection of `λ = |U_in|` u-edges (Lemma 7.14), then for each
  `α ∈ [κ]` (`1, …, κ`) calls `multiPruneVizingFans` and `multiReduceUEdges`, charging `1` step
  per outer-loop iteration.
* **`multi_claim_7_17`** (Claim 7.17, `cl:potential`): the potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` is
  non-decreasing across every step of multigraph `Construct-U-Fans` (both `Prune-Vizing-Fans`
  with parallel-edge Step 0 via Lemma 7.3 and `Reduce-U-Edges` with Case 2' via Lemma 7.9).
* **`multi_claim_7_15`** (Claim 7.15, `cl:bounded colors`): throughout the entire run of multigraph
  `Construct-U-Fans` (at every prefix `k ≤ κ` of the color loop, and after `Prune-Vizing-Fans`
  before `Reduce-U-Edges`), every color `γ` appears on at most `m_γ + 3 · λ` edges.
* **`multi_lemma_7_16`** (Lemma 7.16): at termination, either `λ ≤ 18 · Ψ_c` (extends the coloring
  to at least `λ / 18` more edges) or `λ ≤ 18 · Ψ_f` (`U` contains at least `λ / 18` u-fans).
* **`lemma_A_7`** (Lemma A.7, `vizing-for-multi.tex:80–89`): full specification of multigraph
  Algorithm 4 for `κ = Δ + μ` (`Δ = G.maxDeg`, `μ = G.maxMult`) on any subset
  `U_in ⊆ G.uncolored χ₀` of `λ` uncolored edges, giving either `≥ λ / 18` newly colored edges or
  a separable collection of `≥ λ / 18` u-fans (`uFanCollection res.U`), in
  `res.steps + res.U.card ≤ 718 · (m + Δ · λ)` steps (`O(m + Δλ)` time, including extracting
  `uFanCollection res.U` from `res.U`).
* **`lemma_A_7_all`**: the special case `U_in = G.uncolored χ₀`.
* **`lemma_A_7_nonvacuous_multi`**: non-vacuity on a genuine loopless multigraph with parallel
  edges (`Fin 2`, two parallel edges `e : Bool`, `Δ = 2`, `μ = 2`, `κ = 4`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Multigraph Algorithm 4 (`Construct-U-Fans`) -/

/-- One iteration of the `for` loop of multigraph Algorithm 4 (`Construct-U-Fans`, Appendix A.3,
`vizing-for-multi.tex:125–153`, `build-ufans.tex:12–15`) for color `α`: runs multigraph
`Prune-Vizing-Fans(U, α)` (including Step 0 for parallel `α`-primed u-edges) and then multigraph
`Reduce-U-Edges(U, α, ℱ)` (including parallel-edge Case 2'), charging `1` step for the outer loop
iteration itself. -/
noncomputable def multiConstructUFansStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ μ : ℕ) (clrs : MultiMissingColorsOracle V E) (st : ConstructState V E) (α : ℕ) :
    ConstructState V E :=
  let pr := G.multiPruneVizingFans κ μ clrs st.χ st.U α
  let rd := multiReduceUEdges G κ pr.χ pr.U pr.fans
  ⟨rd.state.χ, rd.state.U, st.steps + pr.steps + rd.steps + 1⟩

/-- **Multigraph Algorithm 4 (`Construct-U-Fans`, Appendix A.3, `vizing-for-multi.tex:80–89,
125–153`):** builds the initial separable collection of `λ = |U_in|` u-edges from a subset `U_in`
of uncolored edges via Lemma 7.14 (`initUEdgesFrom (singleOfMultiOracle clrs)`), then for each
`α ∈ [κ]` (`1, …, κ`) calls `multiPruneVizingFans` and `multiReduceUEdges`. -/
noncomputable def multiConstructUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ μ : ℕ) (clrs : MultiMissingColorsOracle V E) (χ : E → Option ℕ) (U_in : Finset E) :
    ConstructState V E :=
  let init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ U_in
  (List.range' 1 κ).foldl (multiConstructUFansStep G κ μ clrs) ⟨χ, init.1, init.2⟩

/-! ### Multigraph Claim 7.17 (Potential monotonicity) -/

/-- **Multigraph Claim 7.17** (`cl:potential`, Appendix A.3 / Section 7.3):
the potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` is non-decreasing across every iteration of multigraph
Algorithm 4 (both `multiPruneVizingFans` via `multi_lemma_7_3` and `multiReduceUEdges` via
`multi_lemma_7_9_potential_step`). -/
theorem multi_claim_7_17 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {st : ConstructState V E}
    (hχ : G.IsPartialColoring κ st.χ) (hU : G.IsSeparable κ st.χ st.U)
    (huncol : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card) :
    let pr := G.multiPruneVizingFans κ μ clrs st.χ st.U α
    let st' := G.multiConstructUFansStep κ μ clrs st α
    G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ pr.χ pr.U ∧
    G.constructPotential χ₀ pr.χ pr.U ≤ G.constructPotential χ₀ st'.χ st'.U ∧
    G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ st'.χ st'.U := by
  have hpr := multiPruneVizingFans_spec (α := α) hμ hμ_le hclrs hχ hU
  set pr := G.multiPruneVizingFans κ μ clrs st.χ st.U α
  have hinp : MultiReduceInput G κ μ pr.χ α pr.U pr.fans := ⟨hpr.1, hpr.2.1, hpr.2.2.1⟩
  have hpot1 : G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ pr.χ pr.U :=
    constructPotential_mono huncol hpr.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1
  have hrd_uncol := multiReduceUEdges_uncolored_le hinp
  have hrd_pot := multiReduceUEdges_potential hinp
  have hpot2 : G.constructPotential χ₀ pr.χ pr.U ≤
      G.constructPotential χ₀ (multiReduceUEdges G κ pr.χ pr.U pr.fans).state.χ
        (multiReduceUEdges G κ pr.χ pr.U pr.fans).state.U :=
    constructPotential_mono (le_trans hpr.2.2.2.2.1 huncol) hrd_uncol hrd_pot
  exact ⟨hpot1, hpot2, le_trans hpot1 hpot2⟩

/-! ### Loop invariant of multigraph Algorithm 4 -/

/-- Loop invariant maintained by multigraph Algorithm 4 (`Construct-U-Fans`) after processing a
prefix `done` of `List.range' 1 κ`, starting from `(χ₀, U₀, initSteps)` with
`lam = (uEdges U₀).card`. -/
structure MultiConstructInv [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ)
    (χ₀ : E → Option ℕ) (U₀ : Finset (UComponent V E)) (lam initSteps : ℕ)
    (done : List ℕ) (st : ConstructState V E) : Prop where
  isPartial : G.IsPartialColoring κ st.χ
  sep : G.IsSeparable κ st.χ st.U
  uEdges_sub : uEdges st.U ⊆ uEdges U₀
  halved : ∀ α ∈ done, 2 * (uEdgesOfColor st.U α).card ≤ (uEdgesOfColor U₀ α).card
  uncol_le : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card
  pot_le : G.constructPotential χ₀ χ₀ U₀ ≤ G.constructPotential χ₀ st.χ st.U
  colorCount_le : ∀ γ, G.colorCount st.χ γ ≤
    G.colorCount χ₀ γ + 3 * ∑ α ∈ done.toFinset, (uEdgesOfColor U₀ α).card
  steps_le : st.steps ≤ initSteps +
    ∑ α ∈ done.toFinset,
      (25 * G.maxDeg * (uEdgesOfColor U₀ α).card +
       99 * (G.colorCount χ₀ α + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ α).card) + 1)

/-- One iteration `multiConstructUFansStep` preserves `MultiConstructInv` and satisfies the
intermediate Claim 7.15 bound (after `multiPruneVizingFans`, before `multiReduceUEdges`). -/
theorem multiConstructUFansStep_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} {lam initSteps : ℕ}
    (hU₀_col : ∀ e ∈ uEdges U₀, e.color ∈ Finset.Icc 1 κ)
    (hU₀_card : (uEdges U₀).card = lam)
    {done : List ℕ} {st : ConstructState V E} {α : ℕ}
    (hinv : MultiConstructInv G κ χ₀ U₀ lam initSteps done st)
    (hdone_sub : ∀ β ∈ done, β ∈ Finset.Icc 1 κ)
    (hα_mem : α ∈ Finset.Icc 1 κ) (hα_not : α ∉ done) :
    MultiConstructInv G κ χ₀ U₀ lam initSteps (done ++ [α])
      (G.multiConstructUFansStep κ μ clrs st α) ∧
    (∀ γ, G.colorCount (G.multiPruneVizingFans κ μ clrs st.χ st.U α).χ γ ≤
      G.colorCount χ₀ γ + 3 * lam) := by
  have hpr := multiPruneVizingFans_spec (α := α) hμ hμ_le hclrs hinv.isPartial hinv.sep
  have hpr_cc_primed := multiPruneVizingFans_colorCount_le_primed (α := α) hμ hμ_le hclrs
    hinv.isPartial hinv.sep
  set pr := G.multiPruneVizingFans κ μ clrs st.χ st.U α
  have hinp : MultiReduceInput G κ μ pr.χ α pr.U pr.fans := ⟨hpr.1, hpr.2.1, hpr.2.2.1⟩
  set rd := multiReduceUEdges G κ pr.χ pr.U pr.fans
  have h77 := multi_lemma_7_7 hinp
  have hrd_part : G.IsPartialColoring κ rd.state.χ := h77.2.isPartial
  have hrd_sep : G.IsSeparable κ rd.state.χ rd.state.U := h77.1.isSeparable
  have hrd_sub : uEdges rd.state.U ⊆ uEdges pr.U := multiReduceUEdges_uEdges_subset hinp
  have hrd_end : (uEdgesOfColor rd.state.U α).card ≤ (uEdgesOfColor pr.U α).card / 2 :=
    (multiReduceUEdges_end_cond hinp).2
  have hrd_uncol : (G.uncolored rd.state.χ).card ≤ (G.uncolored pr.χ).card :=
    multiReduceUEdges_uncolored_le hinp
  have hrd_cc : ∀ γ, G.colorCount rd.state.χ γ ≤
      G.colorCount pr.χ γ + 2 * (uEdgesOfColor pr.U α).card :=
    multiReduceUEdges_colorCount_le_primed hinp
  have hrd_steps : rd.steps ≤ 99 * (G.colorCount pr.χ α + G.maxDeg * (uEdgesOfColor pr.U α).card) :=
    (multi_lemma_7_13 hμ_le hinp).1
  have hpot := multi_claim_7_17 (α := α) hμ hμ_le hclrs hinv.isPartial hinv.sep hinv.uncol_le
  have hpr_sub_U₀ : uEdges pr.U ⊆ uEdges U₀ := Finset.Subset.trans hpr.2.2.2.1 hinv.uEdges_sub
  have hrd_sub_U₀ : uEdges rd.state.U ⊆ uEdges U₀ := Finset.Subset.trans hrd_sub hpr_sub_U₀
  have hto_ins : (done ++ [α]).toFinset = insert α done.toFinset := by
    ext β; simp
  have hα_not_fin : α ∉ done.toFinset := by simp [hα_not]
  have hins_sub : insert α done.toFinset ⊆ Finset.Icc 1 κ := by
    intro β hβ
    rw [Finset.mem_insert] at hβ
    rcases hβ with rfl | hβ
    · exact hα_mem
    · exact hdone_sub β (List.mem_toFinset.mp hβ)
  have hsum_ins_le : ∑ β ∈ insert α done.toFinset, (uEdgesOfColor U₀ β).card ≤ lam := by
    calc ∑ β ∈ insert α done.toFinset, (uEdgesOfColor U₀ β).card
        ≤ ∑ β ∈ Finset.Icc 1 κ, (uEdgesOfColor U₀ β).card :=
          Finset.sum_le_sum_of_subset hins_sub
      _ = (uEdges U₀).card := sum_card_uEdgesOfColor hU₀_col
      _ = lam := hU₀_card
  have hlam_st : (uEdgesOfColor st.U α).card ≤ (uEdgesOfColor U₀ α).card :=
    Finset.card_le_card (uEdgesOfColor_mono hinv.uEdges_sub)
  have hlam_pr : (uEdgesOfColor pr.U α).card ≤ (uEdgesOfColor U₀ α).card :=
    Finset.card_le_card (uEdgesOfColor_mono hpr_sub_U₀)
  have hpr_cc : ∀ γ, G.colorCount pr.χ γ ≤
      G.colorCount χ₀ γ + 3 * ∑ β ∈ done.toFinset, (uEdgesOfColor U₀ β).card +
        (uEdgesOfColor U₀ α).card := by
    intro γ
    have h1 := hinv.colorCount_le γ
    have h2 := hpr_cc_primed γ
    omega
  have hpr_cc_715 : ∀ γ, G.colorCount pr.χ γ ≤ G.colorCount χ₀ γ + 3 * lam := by
    intro γ
    have h1 := hpr_cc γ
    have h2 : ∑ β ∈ insert α done.toFinset, (uEdgesOfColor U₀ β).card =
        (uEdgesOfColor U₀ α).card + ∑ β ∈ done.toFinset, (uEdgesOfColor U₀ β).card :=
      Finset.sum_insert hα_not_fin
    omega
  refine ⟨⟨hrd_part, hrd_sep, hrd_sub_U₀, ?_,
    le_trans hrd_uncol (le_trans hpr.2.2.2.2.1 hinv.uncol_le),
    le_trans hinv.pot_le hpot.2.2, ?_, ?_⟩, hpr_cc_715⟩
  · intro β hβ
    show 2 * (uEdgesOfColor rd.state.U β).card ≤ (uEdgesOfColor U₀ β).card
    rw [List.mem_append, List.mem_singleton] at hβ
    rcases hβ with hβ_done | rfl
    · have hle : (uEdgesOfColor rd.state.U β).card ≤ (uEdgesOfColor st.U β).card :=
        Finset.card_le_card (uEdgesOfColor_mono (Finset.Subset.trans hrd_sub hpr.2.2.2.1))
      have hprev := hinv.halved β hβ_done
      omega
    · dsimp only [rd] at hrd_end ⊢; omega
  · intro γ
    show G.colorCount rd.state.χ γ ≤
      G.colorCount χ₀ γ + 3 * ∑ β ∈ (done ++ [α]).toFinset, (uEdgesOfColor U₀ β).card
    rw [hto_ins, Finset.sum_insert hα_not_fin, Nat.mul_add]
    have h1 := hrd_cc γ
    have h2 := hpr_cc γ
    dsimp only [rd] at h1 ⊢
    omega
  · show st.steps + pr.steps + rd.steps + 1 ≤ initSteps +
      ∑ β ∈ (done ++ [α]).toFinset,
        (25 * G.maxDeg * (uEdgesOfColor U₀ β).card +
         99 * (G.colorCount χ₀ β + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ β).card) + 1)
    rw [hto_ins, Finset.sum_insert hα_not_fin]
    have hst := hinv.steps_le
    have hpr_s : pr.steps ≤ 25 * G.maxDeg * (uEdgesOfColor U₀ α).card :=
      le_trans hpr.2.2.2.2.2.2.2.2 (Nat.mul_le_mul_left _ hlam_st)
    have hrd_s : rd.steps ≤ 99 *
        (G.colorCount χ₀ α + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ α).card) := by
      refine le_trans hrd_steps (Nat.mul_le_mul_left _ ?_)
      have hcc_α := hpr_cc_715 α
      have hdeg_α : G.maxDeg * (uEdgesOfColor pr.U α).card ≤
          G.maxDeg * (uEdgesOfColor U₀ α).card := Nat.mul_le_mul_left _ hlam_pr
      omega
    omega

private theorem multiConstructUFans_foldl_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} {lam initSteps : ℕ}
    (hU₀_col : ∀ e ∈ uEdges U₀, e.color ∈ Finset.Icc 1 κ)
    (hU₀_card : (uEdges U₀).card = lam) :
    ∀ (rem done : List ℕ) (st : ConstructState V E),
      MultiConstructInv G κ χ₀ U₀ lam initSteps done st →
      (done ++ rem).Nodup →
      (∀ α ∈ done ++ rem, α ∈ Finset.Icc 1 κ) →
      MultiConstructInv G κ χ₀ U₀ lam initSteps (done ++ rem)
        (rem.foldl (multiConstructUFansStep G κ μ clrs) st) := by
  intro rem
  induction rem with
  | nil => intro done st hinv _ _; simpa using hinv
  | cons α tl ih =>
    intro done st hinv hnodup hmem
    have hα_not : α ∉ done := fun h =>
      (List.nodup_append.mp hnodup).2.2 α h α (List.mem_cons_self ..) rfl
    have hdone_sub : ∀ β ∈ done, β ∈ Finset.Icc 1 κ := fun β hβ =>
      hmem β (List.mem_append_left _ hβ)
    have hα_mem : α ∈ Finset.Icc 1 κ := hmem α (List.mem_append_right _ (List.mem_cons_self ..))
    have hstep := (multiConstructUFansStep_inv hμ hμ_le hclrs hU₀_col hU₀_card hinv
      hdone_sub hα_mem hα_not).1
    have hnodup' : ((done ++ [α]) ++ tl).Nodup := by simpa [List.append_assoc] using hnodup
    have hmem' : ∀ β ∈ (done ++ [α]) ++ tl, β ∈ Finset.Icc 1 κ := by
      simpa [List.append_assoc] using hmem
    have hres := ih (done ++ [α]) (multiConstructUFansStep G κ μ clrs st α) hstep hnodup' hmem'
    simpa [List.foldl_cons, List.append_assoc] using hres

/-! ### Multigraph Claim 7.15, Lemma 7.16, and Lemma A.7 -/

/-- Full loop invariant for any prefix `k ≤ κ` of multigraph Algorithm 4's `for` loop on a subset
`U_in` of uncolored edges. -/
theorem multiConstructUFans_prefix_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) {k : ℕ} (hk : k ≤ κ) :
    let init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
    MultiConstructInv G κ χ₀ init.1 U_in.card init.2 (List.range' 1 k)
      ((List.range' 1 k).foldl (multiConstructUFansStep G κ μ clrs) ⟨χ₀, init.1, init.2⟩) := by
  have h14 := multi_lemma_7_14_subset hμ hclrs hχ₀ hU_in
  set init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
  have hinit : MultiConstructInv G κ χ₀ init.1 U_in.card init.2 [] ⟨χ₀, init.1, init.2⟩ :=
    ⟨hχ₀, h14.1, Finset.Subset.refl _, fun _ h => by simp at h, le_refl _, le_refl _,
     fun _ => by simp, by simp⟩
  have hmem : ∀ α ∈ [] ++ List.range' 1 k, α ∈ Finset.Icc 1 κ := by
    intro α hα
    simp only [List.nil_append, List.mem_range'_1] at hα
    rw [Finset.mem_Icc]; omega
  simpa using multiConstructUFans_foldl_inv hμ hμ_le hclrs h14.2.2.2.1 h14.2.2.1
    (List.range' 1 k) [] ⟨χ₀, init.1, init.2⟩ hinit (by simpa using List.nodup_range') hmem

/-- **Multigraph Claim 7.15** (`cl:bounded colors`, Appendix A.3 / Section 7.3):
For every color `γ`, throughout the entire run of multigraph Algorithm 4 (`Construct-U-Fans`) on
a set `U_in` of `λ = U_in.card` uncolored edges — after any prefix `k ≤ κ` of the color loop,
and also right after `multiPruneVizingFans` in iteration `k + 1` — at most `m_γ + 3 · λ` edges
have color `γ` (`m_γ + O(λ)`). -/
theorem multi_claim_7_15 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
    (∀ k ≤ κ, ∀ γ,
      let st := (List.range' 1 k).foldl (multiConstructUFansStep G κ μ clrs) ⟨χ₀, init.1, init.2⟩
      G.colorCount st.χ γ ≤ G.colorCount χ₀ γ + 3 * U_in.card) ∧
    (∀ k < κ, ∀ γ,
      let st := (List.range' 1 k).foldl (multiConstructUFansStep G κ μ clrs) ⟨χ₀, init.1, init.2⟩
      let pr := G.multiPruneVizingFans κ μ clrs st.χ st.U (k + 1)
      G.colorCount pr.χ γ ≤ G.colorCount χ₀ γ + 3 * U_in.card) := by
  have h14 := multi_lemma_7_14_subset hμ hclrs hχ₀ hU_in
  let init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
  refine ⟨?_, ?_⟩
  · intro k hk γ
    have hinv := multiConstructUFans_prefix_inv hμ hμ_le hclrs hχ₀ hU_in hk
    have hsub : (List.range' 1 k).toFinset ⊆ Finset.Icc 1 κ := by
      intro α hα
      rw [List.mem_toFinset, List.mem_range'_1] at hα
      rw [Finset.mem_Icc]; omega
    have hsum : ∑ α ∈ (List.range' 1 k).toFinset, (uEdgesOfColor init.1 α).card ≤ U_in.card := by
      calc ∑ α ∈ (List.range' 1 k).toFinset, (uEdgesOfColor init.1 α).card
          ≤ ∑ α ∈ Finset.Icc 1 κ, (uEdgesOfColor init.1 α).card :=
            Finset.sum_le_sum_of_subset hsub
        _ = (uEdges init.1).card := sum_card_uEdgesOfColor h14.2.2.2.1
        _ = U_in.card := h14.2.2.1
    have hcc := hinv.colorCount_le γ
    dsimp only [init] at hsum ⊢
    omega
  · intro k hk γ
    have hinv := multiConstructUFans_prefix_inv hμ hμ_le hclrs hχ₀ hU_in (le_of_lt hk)
    have hdone_sub : ∀ β ∈ List.range' 1 k, β ∈ Finset.Icc 1 κ := by
      intro β hβ; rw [List.mem_range'_1] at hβ; rw [Finset.mem_Icc]; omega
    have hα_mem : k + 1 ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    have hα_not : k + 1 ∉ List.range' 1 k := by rw [List.mem_range'_1]; omega
    exact (multiConstructUFansStep_inv hμ hμ_le hclrs h14.2.2.2.1 h14.2.2.1 hinv
      hdone_sub hα_mem hα_not).2 γ

/-- **Multigraph Lemma 7.16** (Appendix A.3 / Section 7.3):
Multigraph Algorithm 4 (`Construct-U-Fans`) on a set `U_in ⊆ G.uncolored χ₀` of `λ = U_in.card`
uncolored edges either extends `χ₀` to at least `λ / 18` more edges (`λ ≤ 18 · Ψ_c`) or returns
a separable collection `U` containing at least `λ / 18` u-fans (`λ ≤ 18 · Ψ_f`). -/
theorem multi_lemma_7_16 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ}
    (hμ : ∀ x y : V, G.mult x y ≤ μ) (hμ_le : μ ≤ G.maxDeg)
    {clrs : MultiMissingColorsOracle V E} (hclrs : G.IsMultiMissingColorsOracle κ μ clrs)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let res := G.multiConstructUFans κ μ clrs χ₀ U_in
    let lam := U_in.card
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ₀).card ∧
    (lam ≤ 18 * ((G.uncolored χ₀).card - (G.uncolored res.χ).card) ∨
     lam ≤ 18 * (uFans res.U).card) := by
  have h14 := multi_lemma_7_14_subset hμ hclrs hχ₀ hU_in
  have hinv := multiConstructUFans_prefix_inv hμ hμ_le hclrs hχ₀ hU_in (le_refl κ)
  set init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
  set res := G.multiConstructUFans κ μ clrs χ₀ U_in
  have hpot_init : G.constructPotential χ₀ χ₀ init.1 = U_in.card := by
    simp [constructPotential, h14.2.1, h14.2.2.1]
  have hpot_fin : U_in.card ≤ G.constructPotential χ₀ res.χ res.U := by
    rw [← hpot_init]; exact hinv.pot_le
  have hcol_res : ∀ e ∈ uEdges res.U, e.color ∈ Finset.Icc 1 κ := fun e he =>
    h14.2.2.2.1 e (hinv.uEdges_sub he)
  have hhalved_sum : 2 * (uEdges res.U).card ≤ U_in.card := by
    calc 2 * (uEdges res.U).card
        = 2 * ∑ α ∈ Finset.Icc 1 κ, (uEdgesOfColor res.U α).card := by
          rw [sum_card_uEdgesOfColor hcol_res]
      _ = ∑ α ∈ Finset.Icc 1 κ, 2 * (uEdgesOfColor res.U α).card := by
          rw [Finset.mul_sum]
      _ ≤ ∑ α ∈ Finset.Icc 1 κ, (uEdgesOfColor init.1 α).card := by
          refine Finset.sum_le_sum fun α hα => hinv.halved α ?_
          rw [List.mem_range'_1]; rw [Finset.mem_Icc] at hα; omega
      _ = (uEdges init.1).card := sum_card_uEdgesOfColor h14.2.2.2.1
      _ = U_in.card := h14.2.2.1
  refine ⟨hinv.isPartial, hinv.sep, hinv.uncol_le, ?_⟩
  unfold constructPotential at hpot_fin
  omega

/-- **Lemma A.7** (Appendix A.3, `vizing-for-multi.tex:80–89, 125–153`, multigraph analogue of
Lemma 6.2):
Given any loopless multigraph `G` with `m` edges, maximum degree `Δ = G.maxDeg`, and maximum
multiplicity `μ = G.maxMult`, a partial `(Δ + μ)`-edge coloring `χ₀`, a subset
`U_in ⊆ G.uncolored χ₀` of `λ = U_in.card` uncolored edges, and a `MultiMissingColorsOracle`
`clrs` (which always exists by `exists_multiMissingColorsOracle`), multigraph Algorithm 4
(`multiConstructUFans`) produces `(χ', U')` such that:
1. `χ'` is a proper partial `(Δ + μ)`-edge coloring with `|uncolored(χ')| ≤ |uncolored(χ₀)|`.
2. `U_fans := uFanCollection U'` is a separable collection of u-fans under `χ'`.
3. Either `χ'` extends `χ₀` to at least `λ / 18` more edges
   (`λ ≤ 18 · (|uncolored(χ₀)| - |uncolored(χ')|)`) or `U_fans` contains at least `λ / 18` u-fans
   (`λ ≤ 18 · |U_fans|`).
4. The total number of model steps — including `res.U.card` steps to extract `U_fans` from `U'` —
   is at most `718 · (m + Δ · λ)` (`O(m + Δλ)` time).

Note: `G`'s own `Δ = G.maxDeg` and `μ = G.maxMult` are used directly without any separate bound
parameters `(Δ̂, μ̂)`. All simple-graph repairs (`Prune-Vizing-Fans` Case 3 `β = α`, `Update-Path`
pre-maximal prefix path check, `Update-Path` Case 1 `m = 0` truncation via `multiVizingAt`,
Claim 7.11 surviving fans, Claim 7.12 additive `+ 7`) carry over here without changing Lemma A.7's
conclusion. See `corrections/paper.md`, "`Prune-Vizing-Fans`, Case 3", "`Update-Path`, a path that
is already maximal", "`Update-Path`, Case 1", "Claim 7.11", and "Claim 7.12". -/
theorem lemma_A_7 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    {clrs : MultiMissingColorsOracle V E}
    (hclrs : G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult clrs)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let κ := G.maxDeg + G.maxMult
    let res := G.multiConstructUFans κ G.maxMult clrs χ₀ U_in
    let lam := U_in.card
    let U_fans := uFanCollection res.U
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ U_fans ∧
    (∀ g ∈ U_fans, ∃ f, g = .fan f) ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ₀).card ∧
    (lam ≤ 18 * ((G.uncolored χ₀).card - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 718 * (G.edges.card + G.maxDeg * lam) := by
  let κ := G.maxDeg + G.maxMult
  have hμ : ∀ x y : V, G.mult x y ≤ G.maxMult := fun x y => G.mult_le_maxMult x y
  have hμ_le : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  have h14 := multi_lemma_7_14_subset hμ hclrs hχ₀ hU_in
  have h16 := multi_lemma_7_16 hμ hμ_le hclrs hχ₀ hU_in
  have hinv := multiConstructUFans_prefix_inv hμ hμ_le hclrs hχ₀ hU_in (le_refl κ)
  let init := G.initUEdgesFrom (singleOfMultiOracle clrs) χ₀ U_in
  let res := G.multiConstructUFans κ G.maxMult clrs χ₀ U_in
  let m := G.edges.card
  let Δ := G.maxDeg
  let lam := U_in.card
  refine ⟨h16.1, h16.2.1.subset (uFanCollection_subset res.U),
    fun g hg => (mem_uFanCollection.mp hg).2, h16.2.2.1, ?_, ?_⟩
  · rw [card_uFanCollection]; exact h16.2.2.2
  · have hrange_to : (List.range' 1 κ).toFinset = Finset.Icc 1 κ := by
      ext α; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc, κ]; omega
    have hsteps := hinv.steps_le
    rw [hrange_to] at hsteps
    have hsum_lam : ∑ α ∈ Finset.Icc 1 κ, (uEdgesOfColor init.1 α).card = lam := by
      rw [sum_card_uEdgesOfColor h14.2.2.2.1, h14.2.2.1]
    have hsum_m : ∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α ≤ m :=
      sum_colorCount_le_card_edges
    have hΔ_le_m : Δ ≤ m := G.maxDeg_le_card_edges
    have hκ_le : κ ≤ 2 * Δ := by dsimp only [κ, Δ]; omega
    have hcard_Icc : (Finset.Icc 1 κ).card = κ := by simp
    have hU_card : res.U.card ≤ m := hinv.sep.card_le_card_edges
    have hsum_split :
        ∑ α ∈ Finset.Icc 1 κ,
          (25 * Δ * (uEdgesOfColor init.1 α).card +
           99 * (G.colorCount χ₀ α + 3 * lam + Δ * (uEdgesOfColor init.1 α).card) + 1)
        = 25 * Δ * lam +
          99 * ((∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
            κ * (3 * lam) + Δ * lam) + κ := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam,
        ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard_Icc, Nat.mul_one]
      congr 2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, hcard_Icc, ← Finset.mul_sum, hsum_lam]
    have hinner : (∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
        κ * (3 * lam) + Δ * lam ≤ m + 7 * (Δ * lam) := by
      have h1 : κ * (3 * lam) ≤ (2 * Δ) * (3 * lam) := Nat.mul_le_mul_right _ hκ_le
      have h2 : (2 * Δ) * (3 * lam) = 6 * (Δ * lam) := by ring
      omega
    have h25 : 25 * Δ * lam = 25 * (Δ * lam) := Nat.mul_assoc 25 Δ lam
    have hi : init.2 ≤ 4 * m := h14.2.2.2.2
    have hbound1 : res.steps ≤ 4 * m + 25 * (Δ * lam) +
        99 * (m + 7 * (Δ * lam)) + 2 * m := by
      calc res.steps
          ≤ init.2 + ∑ α ∈ Finset.Icc 1 κ,
              (25 * Δ * (uEdgesOfColor init.1 α).card +
               99 * (G.colorCount χ₀ α + 3 * lam + Δ * (uEdgesOfColor init.1 α).card) + 1) :=
            hsteps
        _ = init.2 + (25 * Δ * lam +
              99 * ((∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
                κ * (3 * lam) + Δ * lam) + κ) := by
            rw [hsum_split]
        _ ≤ 4 * m + 25 * (Δ * lam) + 99 * (m + 7 * (Δ * lam)) + 2 * m := by
            have hm := Nat.mul_le_mul_left 99 hinner
            omega
    show res.steps + res.U.card ≤ 718 * (m + Δ * lam)
    omega

/-- **Lemma A.7 (all-uncolored-edges special case, `U_in = G.uncolored χ₀`):**
instantiation of `lemma_A_7` on the full set of uncolored edges of `χ₀`. -/
theorem lemma_A_7_all [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E}
    {clrs : MultiMissingColorsOracle V E}
    (hclrs : G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult clrs)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + G.maxMult) χ₀) :
    let κ := G.maxDeg + G.maxMult
    let res := G.multiConstructUFans κ G.maxMult clrs χ₀ (G.uncolored χ₀)
    let lam := (G.uncolored χ₀).card
    let U_fans := uFanCollection res.U
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ U_fans ∧
    (∀ g ∈ U_fans, ∃ f, g = .fan f) ∧
    (G.uncolored res.χ).card ≤ lam ∧
    (lam ≤ 18 * (lam - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 718 * (G.edges.card + G.maxDeg * lam) :=
  lemma_A_7 hclrs hχ₀ (Finset.Subset.refl _)

/-- Non-vacuity of `lemma_A_7`: on a genuine loopless multigraph with 2 parallel edges (`Fin 2`,
edges `Bool`, `Δ = 2`, `μ = 2`, `κ = 4`), all hypotheses of `lemma_A_7` hold simultaneously with
`λ = 2` uncolored edges. -/
theorem lemma_A_7_nonvacuous_multi :
    let G : EdgeGraph (Fin 2) Bool :=
      ⟨{false, true}, fun _ => s((0 : Fin 2), (1 : Fin 2)), fun _ _ => by decide⟩
    ¬ G.IsSimple ∧
    G.maxDeg = 2 ∧
    G.maxMult = 2 ∧
    G.IsPartialColoring (G.maxDeg + G.maxMult) (fun _ => none) ∧
    (G.uncolored (fun _ => none)).card = 2 ∧
    (∃ clrs, G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult clrs) := by
  let G : EdgeGraph (Fin 2) Bool :=
    ⟨{false, true}, fun _ => s((0 : Fin 2), (1 : Fin 2)), fun _ _ => by decide⟩
  have hnot_simp : ¬ G.IsSimple := fun h => by
    have := h false (by decide) true (by decide) rfl
    exact Bool.false_ne_true this
  have hdeg : ∀ x : Fin 2, G.deg x = 2 := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => show G.deg 0 = 2; decide
    | 1, _ => show G.deg 1 = 2; decide
  have hmax : G.maxDeg = 2 := by
    unfold maxDeg
    apply le_antisymm
    · exact Finset.sup_le fun x _ => by rw [hdeg x]
    · exact le_trans (by rw [hdeg 0]) (Finset.le_sup (f := G.deg) (Finset.mem_univ (0 : Fin 2)))
  have hmult : G.maxMult = 2 := by
    show G.maxMult = 2
    decide
  have hpart : G.IsPartialColoring (G.maxDeg + G.maxMult) (fun _ => none) :=
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ _ _ _ h => by simp at h⟩
  have huncol : (G.uncolored (fun _ => none)).card = 2 := by decide
  have hclrs : ∃ clrs, G.IsMultiMissingColorsOracle (G.maxDeg + G.maxMult) G.maxMult clrs :=
    exists_multiMissingColorsOracle fun x => by rw [hdeg x, hmax]
  exact ⟨hnot_simp, hmax, hmult, hpart, huncol, hclrs⟩

end EdgeGraph

end Vizing
