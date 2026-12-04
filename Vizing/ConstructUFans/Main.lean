module

public import Vizing.ConstructUFans.MainInit
public import Vizing.ConstructUFans.ReduceTime
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Algorithm 4 (`Construct-U-Fans`), Claims 7.15 & 7.17, and Lemmas 7.16 & 6.2 (Section 7.3)

This file formalizes Algorithm 4 (`Construct-U-Fans`) with `Reduce-U-Edges` (Section 7.2) plugged
in directly, and proves the analysis of Section 7.3 (`build-ufans.tex`, lines 6–19 and 326–368;
`alg.tex`, lines 14–20, Lemma 6.2) from S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `ConstructState`, `constructUFansStep`, and `constructUFans` (**Algorithm 4**): builds the
  initial separable collection of `λ` u-edges from a given subset `U_in ⊆ G.uncolored χ` via
  Lemma 7.14 (`initUEdgesFrom`), then for each `α ∈ [κ]` calls `pruneVizingFans` (Section 7.1)
  and `reduceUEdges` (Section 7.2), charging `1` step per outer-loop iteration.
* **`claim_7_17`** (Claim 7.17, `cl:potential`): the potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` is
  non-decreasing across every step of `Construct-U-Fans` (both `Prune-Vizing-Fans` and
  `Reduce-U-Edges`).
* **`claim_7_15`** (Claim 7.15, `cl:bounded colors`): throughout the entire run of
  `Construct-U-Fans` (at every prefix `k ≤ κ` of the color loop, and after `Prune-Vizing-Fans`
  before `Reduce-U-Edges`), every color `γ` appears on at most `m_γ + 3 · λ` edges.
* **`lemma_7_16`** (Lemma 7.16): at termination, either `λ ≤ 18 · Ψ_c` (extends the coloring to
  at least `λ / 18` edges) or `λ ≤ 18 · Ψ_f` (`U` contains at least `λ / 18` u-fans).
* **`lemma_6_2`** (Lemma 6.2, `lem:build u-fans`, `alg.tex:14–20`): full specification of
  Algorithm 4 for `κ = Δ + 1` on any subset `U_in ⊆ G.uncolored χ₀` of `λ` uncolored edges, giving
  either `≥ λ / 18` newly colored edges or a separable collection of `≥ λ / 18` u-fans
  (`uFanCollection res.U`), in `res.steps + res.U.card ≤ 390 · (m + Δλ + 1)` steps (`O(m + Δλ)`
  time, including extracting `uFanCollection res.U` from `res.U`).
* **`lemma_6_2_all`**: the special case `U_in = G.uncolored χ₀` (all uncolored edges of `χ₀`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Algorithm 4 (`Construct-U-Fans`) -/

/-- State during the `for` loop of Algorithm 4 (`Construct-U-Fans`) over colors `α ∈ [κ]`. -/
structure ConstructState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  steps : ℕ

/-- One iteration of the `for` loop of Algorithm 4 (`Construct-U-Fans`, `build-ufans.tex`
lines 12–15) for color `α`: runs `Prune-Vizing-Fans(U, α)` and then `Reduce-U-Edges(U, α, ℱ)`,
charging `1` step for the outer loop iteration itself. -/
noncomputable def constructUFansStep [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) (st : ConstructState V E) (α : ℕ) : ConstructState V E :=
  let pr := G.pruneVizingFans κ mc st.χ st.U α
  let rd := reduceUEdges G κ pr.χ pr.U pr.fans
  ⟨rd.state.χ, rd.state.U, st.steps + pr.steps + rd.steps + 1⟩

/-- **Algorithm 4 (`Construct-U-Fans`, Section 7, `alg.tex:14–20`, `build-ufans.tex:6–19`):**
Builds the initial separable collection of `λ = |U_in|` u-edges from a subset `U_in` of uncolored
edges via Lemma 7.14 (`initUEdgesFrom`), then for each `α ∈ [κ]` (`1, …, κ`) calls
`Prune-Vizing-Fans` and `Reduce-U-Edges`. -/
noncomputable def constructUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (mc : MissingColorOracle V E) (χ : E → Option ℕ) (U_in : Finset E) : ConstructState V E :=
  let init := G.initUEdgesFrom mc χ U_in
  (List.range' 1 κ).foldl (constructUFansStep G κ mc) ⟨χ, init.1, init.2⟩

/-! ### Counting helpers for partitioning u-edges by active color -/

/-- Partitioning `uEdges U` by active color `α ∈ [κ]` when all u-edges have colors in `[κ]`. -/
theorem sum_card_uEdgesOfColor [DecidableEq V] [DecidableEq E]
    {U : Finset (UComponent V E)} {κ : ℕ}
    (hcol : ∀ e ∈ uEdges U, e.color ∈ Finset.Icc 1 κ) :
    ∑ α ∈ Finset.Icc 1 κ, (uEdgesOfColor U α).card = (uEdges U).card := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Icc 1 κ) : Set ℕ) (uEdgesOfColor U) := by
    intro α₁ _ α₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    exact hne ((mem_uEdgesOfColor.mp h1).2.symm.trans (mem_uEdgesOfColor.mp h2).2)
  rw [← Finset.card_biUnion hdisj]
  congr 1
  ext e
  simp only [Finset.mem_biUnion, mem_uEdgesOfColor, mem_uEdges]
  constructor
  · rintro ⟨_, _, heU, _⟩; exact heU
  · intro heU
    exact ⟨e.color, hcol e (mem_uEdges.mpr heU), heU, rfl⟩

/-! ### Claim 7.17 (Potential monotonicity) -/

/-- **Claim 7.17** (Section 7.3, `cl:potential`):
The potential `3(Ψ_f + 2 Ψ_c) + Ψ_e` is non-decreasing across every iteration of Algorithm 4
(both the `Prune-Vizing-Fans` call via Lemma 7.3 and the `Reduce-U-Edges` call via Lemma 7.9). -/
theorem claim_7_17 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ α : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {st : ConstructState V E}
    (hχ : G.IsPartialColoring κ st.χ) (hU : G.IsSeparable κ st.χ st.U)
    (huncol : (G.uncolored st.χ).card ≤ (G.uncolored χ₀).card) :
    let pr := G.pruneVizingFans κ mc st.χ st.U α
    let st' := G.constructUFansStep κ mc st α
    G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ pr.χ pr.U ∧
    G.constructPotential χ₀ pr.χ pr.U ≤ G.constructPotential χ₀ st'.χ st'.U ∧
    G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ st'.χ st'.U := by
  have hpr := pruneVizingFans_spec (α := α) hsimp hmc hχ hU
  set pr := G.pruneVizingFans κ mc st.χ st.U α
  have hinp : ReduceInput G κ pr.χ α pr.U pr.fans := ⟨hpr.1, hpr.2.1, hpr.2.2.1⟩
  have hpot1 : G.constructPotential χ₀ st.χ st.U ≤ G.constructPotential χ₀ pr.χ pr.U :=
    constructPotential_mono huncol hpr.2.2.2.2.1 hpr.2.2.2.2.2.2.1
  have hrd_uncol := reduceUEdges_uncolored_le hsimp hinp
  have hrd_pot := reduceUEdges_potential hsimp hinp
  have hpot2 : G.constructPotential χ₀ pr.χ pr.U ≤
      G.constructPotential χ₀ (reduceUEdges G κ pr.χ pr.U pr.fans).state.χ
        (reduceUEdges G κ pr.χ pr.U pr.fans).state.U :=
    constructPotential_mono (le_trans hpr.2.2.2.2.1 huncol) hrd_uncol hrd_pot
  exact ⟨hpot1, hpot2, le_trans hpot1 hpot2⟩

/-! ### Loop invariant of Algorithm 4 -/

/-- Loop invariant maintained by Algorithm 4 (`Construct-U-Fans`) after processing a prefix `done`
of `List.range' 1 κ`, starting from `(χ₀, U₀, initSteps)` with `lam = |(uEdges U₀)|`. -/
structure ConstructInv [Fintype V] [DecidableEq V] [DecidableEq E]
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
      (18 * G.maxDeg * (uEdgesOfColor U₀ α).card +
       93 * (G.colorCount χ₀ α + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ α).card) + 1)

/-- One iteration `constructUFansStep` preserves `ConstructInv` and satisfies the intermediate
Claim 7.15 bound (after `Prune-Vizing-Fans`, before `Reduce-U-Edges`). -/
theorem constructUFansStep_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} {lam initSteps : ℕ}
    (hU₀_col : ∀ e ∈ uEdges U₀, e.color ∈ Finset.Icc 1 κ)
    (hU₀_card : (uEdges U₀).card = lam)
    {done : List ℕ} {st : ConstructState V E} {α : ℕ}
    (hinv : ConstructInv G κ χ₀ U₀ lam initSteps done st)
    (hdone_sub : ∀ β ∈ done, β ∈ Finset.Icc 1 κ)
    (hα_mem : α ∈ Finset.Icc 1 κ) (hα_not : α ∉ done) :
    ConstructInv G κ χ₀ U₀ lam initSteps (done ++ [α])
      (G.constructUFansStep κ mc st α) ∧
    (∀ γ, G.colorCount (G.pruneVizingFans κ mc st.χ st.U α).χ γ ≤
      G.colorCount χ₀ γ + 3 * lam) := by
  have hpr := pruneVizingFans_spec (α := α) hsimp hmc hinv.isPartial hinv.sep
  have hpr_cc_primed := pruneVizingFans_colorCount_le_primed (α := α) hsimp hmc hinv.isPartial
    hinv.sep
  set pr := G.pruneVizingFans κ mc st.χ st.U α
  have hinp : ReduceInput G κ pr.χ α pr.U pr.fans := ⟨hpr.1, hpr.2.1, hpr.2.2.1⟩
  set rd := reduceUEdges G κ pr.χ pr.U pr.fans
  have h77 := lemma_7_7 hsimp hinp
  have hrd_part : G.IsPartialColoring κ rd.state.χ := h77.2.isPartial
  have hrd_sep : G.IsSeparable κ rd.state.χ rd.state.U := h77.1.isSeparable
  have hrd_sub : uEdges rd.state.U ⊆ uEdges pr.U := reduceUEdges_uEdges_subset hsimp hinp
  have hrd_end : (uEdgesOfColor rd.state.U α).card ≤ (uEdgesOfColor pr.U α).card / 2 :=
    (reduceUEdges_end_cond hsimp hinp).2
  have hrd_uncol : (G.uncolored rd.state.χ).card ≤ (G.uncolored pr.χ).card :=
    reduceUEdges_uncolored_le hsimp hinp
  have hrd_cc : ∀ γ, G.colorCount rd.state.χ γ ≤
      G.colorCount pr.χ γ + 2 * (uEdgesOfColor pr.U α).card :=
    reduceUEdges_colorCount_le_primed hsimp hinp
  have hrd_steps : rd.steps ≤ 93 * (G.colorCount pr.χ α + G.maxDeg * (uEdgesOfColor pr.U α).card) :=
    (lemma_7_13 hsimp hinp).1
  have hpot := claim_7_17 (α := α) hsimp hmc hinv.isPartial hinv.sep hinv.uncol_le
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
  refine ⟨⟨hrd_part, hrd_sep, hrd_sub_U₀, ?_, le_trans hrd_uncol (le_trans hpr.2.2.2.2.1 hinv.uncol_le),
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
        (18 * G.maxDeg * (uEdgesOfColor U₀ β).card +
         93 * (G.colorCount χ₀ β + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ β).card) + 1)
    rw [hto_ins, Finset.sum_insert hα_not_fin]
    have hst := hinv.steps_le
    have hpr_s : pr.steps ≤ 18 * G.maxDeg * (uEdgesOfColor U₀ α).card :=
      le_trans hpr.2.2.2.2.2.2.2 (Nat.mul_le_mul_left _ hlam_st)
    have hrd_s : rd.steps ≤ 93 *
        (G.colorCount χ₀ α + 3 * lam + G.maxDeg * (uEdgesOfColor U₀ α).card) := by
      refine le_trans hrd_steps (Nat.mul_le_mul_left _ ?_)
      have hcc_α := hpr_cc_715 α
      have hdeg_α : G.maxDeg * (uEdgesOfColor pr.U α).card ≤
          G.maxDeg * (uEdgesOfColor U₀ α).card := Nat.mul_le_mul_left _ hlam_pr
      omega
    omega

private theorem constructUFans_foldl_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} {U₀ : Finset (UComponent V E)} {lam initSteps : ℕ}
    (hU₀_col : ∀ e ∈ uEdges U₀, e.color ∈ Finset.Icc 1 κ)
    (hU₀_card : (uEdges U₀).card = lam) :
    ∀ (rem done : List ℕ) (st : ConstructState V E),
      ConstructInv G κ χ₀ U₀ lam initSteps done st →
      (done ++ rem).Nodup →
      (∀ α ∈ done ++ rem, α ∈ Finset.Icc 1 κ) →
      ConstructInv G κ χ₀ U₀ lam initSteps (done ++ rem)
        (rem.foldl (constructUFansStep G κ mc) st) := by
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
    have hstep := (constructUFansStep_inv hsimp hmc hU₀_col hU₀_card hinv
      hdone_sub hα_mem hα_not).1
    have hnodup' : ((done ++ [α]) ++ tl).Nodup := by simpa [List.append_assoc] using hnodup
    have hmem' : ∀ β ∈ (done ++ [α]) ++ tl, β ∈ Finset.Icc 1 κ := by
      simpa [List.append_assoc] using hmem
    have hres := ih (done ++ [α]) (constructUFansStep G κ mc st α) hstep hnodup' hmem'
    simpa [List.foldl_cons, List.append_assoc] using hres

/-! ### Claim 7.15, Lemma 7.16, and Lemma 6.2 -/

/-- Full loop invariant for any prefix `k ≤ κ` of Algorithm 4's `for` loop on a subset `U_in` of
uncolored edges. -/
theorem constructUFans_prefix_inv [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) {k : ℕ} (hk : k ≤ κ) :
    let init := G.initUEdgesFrom mc χ₀ U_in
    ConstructInv G κ χ₀ init.1 U_in.card init.2 (List.range' 1 k)
      ((List.range' 1 k).foldl (constructUFansStep G κ mc) ⟨χ₀, init.1, init.2⟩) := by
  have h14 := lemma_7_14_subset hmc hχ₀ hU_in
  set init := G.initUEdgesFrom mc χ₀ U_in
  have hinit : ConstructInv G κ χ₀ init.1 U_in.card init.2 [] ⟨χ₀, init.1, init.2⟩ :=
    ⟨hχ₀, h14.1, Finset.Subset.refl _, fun _ h => by simp at h, le_refl _, le_refl _,
     fun _ => by simp, by simp⟩
  have hmem : ∀ α ∈ [] ++ List.range' 1 k, α ∈ Finset.Icc 1 κ := by
    intro α hα
    simp only [List.nil_append, List.mem_range'_1] at hα
    rw [Finset.mem_Icc]; omega
  simpa using constructUFans_foldl_inv hsimp hmc h14.2.2.2.1 h14.2.2.1
    (List.range' 1 k) [] ⟨χ₀, init.1, init.2⟩ hinit (by simpa using List.nodup_range') hmem

/-- **Claim 7.15** (Section 7.3, `cl:bounded colors`):
For every color `γ`, throughout the entire run of Algorithm 4 (`Construct-U-Fans`) on a set `U_in`
of `λ = U_in.card` uncolored edges — after any prefix `k ≤ κ` of the color loop, and also right
after `Prune-Vizing-Fans` in iteration `k + 1` — at most `m_γ + 3 · λ` edges have color `γ`
(`m_γ + O(λ)`).
Note: `build-ufans.tex`, line 335 states that each extension increases any color count by at most
`2` yet writes `≤ m_α + λ`; tracking the exact factor gives `m_γ + 3 · λ`, which is `m_γ + O(λ)`. -/
theorem claim_7_15 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let init := G.initUEdgesFrom mc χ₀ U_in
    (∀ k ≤ κ, ∀ γ,
      let st := (List.range' 1 k).foldl (constructUFansStep G κ mc) ⟨χ₀, init.1, init.2⟩
      G.colorCount st.χ γ ≤ G.colorCount χ₀ γ + 3 * U_in.card) ∧
    (∀ k < κ, ∀ γ,
      let st := (List.range' 1 k).foldl (constructUFansStep G κ mc) ⟨χ₀, init.1, init.2⟩
      let pr := G.pruneVizingFans κ mc st.χ st.U (k + 1)
      G.colorCount pr.χ γ ≤ G.colorCount χ₀ γ + 3 * U_in.card) := by
  have h14 := lemma_7_14_subset hmc hχ₀ hU_in
  let init := G.initUEdgesFrom mc χ₀ U_in
  refine ⟨?_, ?_⟩
  · intro k hk γ
    have hinv := constructUFans_prefix_inv hsimp hmc hχ₀ hU_in hk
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
    have hinv := constructUFans_prefix_inv hsimp hmc hχ₀ hU_in (le_of_lt hk)
    have hdone_sub : ∀ β ∈ List.range' 1 k, β ∈ Finset.Icc 1 κ := by
      intro β hβ; rw [List.mem_range'_1] at hβ; rw [Finset.mem_Icc]; omega
    have hα_mem : k + 1 ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr ⟨by omega, hk⟩
    have hα_not : k + 1 ∉ List.range' 1 k := by rw [List.mem_range'_1]; omega
    exact (constructUFansStep_inv hsimp hmc h14.2.2.2.1 h14.2.2.1 hinv
      hdone_sub hα_mem hα_not).2 γ

/-- **Lemma 7.16** (Section 7.3):
Algorithm 4 (`Construct-U-Fans`) on a set `U_in ⊆ G.uncolored χ₀` of `λ = U_in.card` uncolored
edges either extends the coloring `χ₀` to at least `λ / 18` more edges (`λ ≤ 18 · Ψ_c`) or returns
a separable collection `U` containing at least `λ / 18` u-fans (`λ ≤ 18 · Ψ_f`). -/
theorem lemma_7_16 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) {κ : ℕ}
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle κ mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring κ χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let res := G.constructUFans κ mc χ₀ U_in
    let lam := U_in.card
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ res.U ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ₀).card ∧
    (lam ≤ 18 * ((G.uncolored χ₀).card - (G.uncolored res.χ).card) ∨
     lam ≤ 18 * (uFans res.U).card) := by
  have h14 := lemma_7_14_subset hmc hχ₀ hU_in
  have hinv := constructUFans_prefix_inv hsimp hmc hχ₀ hU_in (le_refl κ)
  set init := G.initUEdgesFrom mc χ₀ U_in
  set res := G.constructUFans κ mc χ₀ U_in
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

/-- **Lemma 6.2** (Section 6, `lem:build u-fans`, `alg.tex:14–20`; proof concluded in Section 7.3):
Given a simple graph `G` with `m` edges and maximum degree `Δ`, a partial `(Δ + 1)`-edge coloring
`χ₀`, a set `U_in ⊆ G.uncolored χ₀` of `λ = U_in.card` uncolored edges, and a `Missing-Color_U`
oracle `mc` (which exists by Claim 5.5), Algorithm 4 (`constructUFans`, with `Prune-Vizing-Fans`
and `Reduce-U-Edges` plugged in) produces `(χ', U')` such that:
1. `χ'` is a proper partial `(Δ + 1)`-edge coloring with `|uncolored(χ')| ≤ |uncolored(χ₀)|`.
2. `U_fans := uFanCollection U'` is a separable collection of u-fans under `χ'`.
3. Either `χ'` extends `χ₀` to at least `λ / 18` more edges
   (`λ ≤ 18 · (|uncolored(χ₀)| - |uncolored(χ')|)`) or `U_fans` contains at least `λ / 18` u-fans
   (`λ ≤ 18 · |U_fans|`).
4. The total number of model steps — including `res.U.card` steps to extract `U_fans` from `U'` —
   is at most `390 · (m + Δ · λ + 1)` (`O(m + Δλ)` time). -/
theorem lemma_6_2 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀)
    {U_in : Finset E} (hU_in : U_in ⊆ G.uncolored χ₀) :
    let κ := G.maxDeg + 1
    let res := G.constructUFans κ mc χ₀ U_in
    let lam := U_in.card
    let U_fans := uFanCollection res.U
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ U_fans ∧
    (∀ g ∈ U_fans, ∃ f, g = .fan f) ∧
    (G.uncolored res.χ).card ≤ (G.uncolored χ₀).card ∧
    (lam ≤ 18 * ((G.uncolored χ₀).card - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 390 * (G.edges.card + G.maxDeg * lam + 1) := by
  let κ := G.maxDeg + 1
  have h14 := lemma_7_14_subset hmc hχ₀ hU_in
  have h16 := lemma_7_16 hsimp hmc hχ₀ hU_in
  have hinv := constructUFans_prefix_inv hsimp hmc hχ₀ hU_in (le_refl κ)
  let init := G.initUEdgesFrom mc χ₀ U_in
  let res := G.constructUFans κ mc χ₀ U_in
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
    have hlam_le_m : lam ≤ m :=
      le_trans (Finset.card_le_card hU_in) (Finset.card_le_card (Finset.filter_subset _ _))
    have hΔ_le_m : Δ ≤ m := G.maxDeg_le_card_edges
    have hcard_Icc : (Finset.Icc 1 κ).card = Δ + 1 := by simp [κ, Δ]
    have hU_card : res.U.card ≤ m := hinv.sep.card_le_card_edges
    have hsum_split :
        ∑ α ∈ Finset.Icc 1 κ,
          (18 * Δ * (uEdgesOfColor init.1 α).card +
           93 * (G.colorCount χ₀ α + 3 * lam + Δ * (uEdgesOfColor init.1 α).card) + 1)
        = 18 * Δ * lam +
          93 * ((∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
            (Δ + 1) * (3 * lam) + Δ * lam) + (Δ + 1) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_lam,
        ← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hcard_Icc, Nat.mul_one]
      congr 2
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_const, smul_eq_mul, hcard_Icc, ← Finset.mul_sum, hsum_lam]
    have hinner : (∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
        (Δ + 1) * (3 * lam) + Δ * lam ≤ 4 * m + 4 * (Δ * lam) := by
      have h1 : (Δ + 1) * (3 * lam) = 3 * (Δ * lam) + 3 * lam := by
        rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      omega
    have h18 : 18 * Δ * lam = 18 * (Δ * lam) := Nat.mul_assoc 18 Δ lam
    have hi : init.2 ≤ 4 * m := h14.2.2.2.2
    have hbound1 : res.steps ≤ 4 * m + 18 * (Δ * lam) +
        93 * (4 * m + 4 * (Δ * lam)) + (Δ + 1) := by
      calc res.steps
          ≤ init.2 + ∑ α ∈ Finset.Icc 1 κ,
              (18 * Δ * (uEdgesOfColor init.1 α).card +
               93 * (G.colorCount χ₀ α + 3 * lam + Δ * (uEdgesOfColor init.1 α).card) + 1) :=
            hsteps
        _ = init.2 + (18 * Δ * lam +
              93 * ((∑ α ∈ Finset.Icc 1 κ, G.colorCount χ₀ α) +
                (Δ + 1) * (3 * lam) + Δ * lam) + (Δ + 1)) := by
            rw [hsum_split]
        _ ≤ 4 * m + 18 * (Δ * lam) + 93 * (4 * m + 4 * (Δ * lam)) + (Δ + 1) := by
            have hm := Nat.mul_le_mul_left 93 hinner
            omega
    show res.steps + res.U.card ≤ 390 * (m + Δ * lam + 1)
    omega

/-- **Lemma 6.2 (all-uncolored-edges special case, `U_in = G.uncolored χ₀`):**
instantiation of `lemma_6_2` on the full set of uncolored edges of `χ₀` (`build-ufans.tex:3`). -/
theorem lemma_6_2_all [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {mc : MissingColorOracle V E} (hmc : G.IsMissingColorOracle (G.maxDeg + 1) mc)
    {χ₀ : E → Option ℕ} (hχ₀ : G.IsPartialColoring (G.maxDeg + 1) χ₀) :
    let κ := G.maxDeg + 1
    let res := G.constructUFans κ mc χ₀ (G.uncolored χ₀)
    let lam := (G.uncolored χ₀).card
    let U_fans := uFanCollection res.U
    G.IsPartialColoring κ res.χ ∧
    G.IsSeparable κ res.χ U_fans ∧
    (∀ g ∈ U_fans, ∃ f, g = .fan f) ∧
    (G.uncolored res.χ).card ≤ lam ∧
    (lam ≤ 18 * (lam - (G.uncolored res.χ).card) ∨ lam ≤ 18 * U_fans.card) ∧
    res.steps + res.U.card ≤ 390 * (G.edges.card + G.maxDeg * lam + 1) :=
  lemma_6_2 hsimp hmc hχ₀ (Finset.Subset.refl _)

/-- Non-vacuity of `lemma_6_2`: on the 1-edge simple graph `K₂` (`Fin 2` with one edge `Unit`),
all hypotheses of `lemma_6_2` are simultaneously satisfiable with `λ = 1` uncolored edge. -/
theorem constructUFans_nonvacuous_K2 :
    let G : EdgeGraph (Fin 2) Unit :=
      ⟨{()}, fun _ => s((0 : Fin 2), (1 : Fin 2)), fun _ _ => by decide⟩
    G.IsSimple ∧
    G.maxDeg = 1 ∧
    G.IsPartialColoring (G.maxDeg + 1) (fun _ => none) ∧
    (G.uncolored (fun _ => none)).card = 1 ∧
    (∃ mc, G.IsMissingColorOracle (G.maxDeg + 1) mc) := by
  let G : EdgeGraph (Fin 2) Unit :=
    ⟨{()}, fun _ => s((0 : Fin 2), (1 : Fin 2)), fun _ _ => by decide⟩
  have hsimp : G.IsSimple := fun _ _ _ _ _ => rfl
  have hdeg : ∀ x : Fin 2, G.deg x = 1 := by
    intro ⟨v, hv⟩
    match v, hv with
    | 0, _ => show G.deg 0 = 1; decide
    | 1, _ => show G.deg 1 = 1; decide
  have hmax : G.maxDeg = 1 := by
    unfold maxDeg
    apply le_antisymm
    · exact Finset.sup_le fun x _ => by rw [hdeg x]
    · exact le_trans (by rw [hdeg 0]) (Finset.le_sup (f := G.deg) (Finset.mem_univ (0 : Fin 2)))
  have hpart : G.IsPartialColoring (G.maxDeg + 1) (fun _ => none) :=
    ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ hne => absurd rfl hne⟩
  have huncol : (G.uncolored (fun _ => none)).card = 1 := by decide
  have hmc : ∃ mc, G.IsMissingColorOracle (G.maxDeg + 1) mc :=
    exists_missingColorOracle fun x => by rw [hdeg x, hmax]
  exact ⟨hsimp, hmax, hpart, huncol, hmc⟩

end EdgeGraph

end Vizing
