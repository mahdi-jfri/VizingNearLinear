module

public import Vizing.Coloring.UComponent
public import Vizing.Multi.MultiVizingFanBuild
public import Vizing.Multi.MultiVizingChain

/-!
# `U`-avoiding multigraph Vizing fans, Definition A.4, Lemmas A.5 and A.6 (Appendix A.1)

This file formalizes the separable-collection part of Appendix A.1 (`vizing-for-multi.tex`,
lines 53–75) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), using the shared `UComponent` /
`IsSeparable` definitions from `Vizing/Coloring/UComponent.lean`:

* **Multigraph Claim 5.5 (`multi_claim_5_5`)**: for any partial `κ`-edge coloring `χ` with
  `deg(x) + μ ≤ κ` and any separable collection `U`, `|miss_χ(x) \ C_U(x)| ≥ μ`. Also includes the
  linear-space restricted-palette bounds (`multi_claim_5_5_inter_two_deg` and
  `multi_claim_5_5_inter_deg_add_mu`), showing how `μ` avoiding missing colors at each leaf can be
  retrieved in `O(μ)` time using `O(m)` total palette space.
* **Definition A.4 (`IsMultiUAvoiding`)** and `IsMultiVizingFanOfUEdge`: a multigraph Vizing fan
  `F` whose leaf color sets satisfy `C_i ⊆ miss_χ(v_i) \ C_U(v_i)` for every leaf `v_i`.
* **`uAvoidingMultiVizingFan`**, `exists_multiMissingColors_fn`, and **`lemma_A_5`** (Lemma A.5):
  given a u-edge `e ∈ U`, there exists a `U`-avoiding multigraph Vizing fan `F` of `e`, computable
  in `≤ 8 · Δ` steps (`O(Δ)` time).
* **`multiVizingDamagedQuery`** and **`lemma_A_6`** (Lemma A.6):
  1. Rotating colors around a `U`-avoiding multigraph Vizing fan `F` of `e ∈ U` damages no
     u-component in `U \ {e}`.
  2. Calling `multiVizing` damages at most one u-component in `U \ {e}`, identified by a single
     `Find-Component_U` query (`O(1)` time).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Multigraph analogue of Claim 5.5 -/

/-- **Multigraph analogue of Claim 5.5** (needed for Lemma A.5):
For any partial `κ`-edge coloring `χ` with `deg(x) + μ ≤ κ` (in particular `κ = Δ + μ`,
`μ = G.maxMult`) and any separable collection `U`, `|miss_χ(x) \ C_U(x)| ≥ μ`. -/
theorem multi_claim_5_5 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {x : V} (hκ : G.deg x + μ ≤ κ) :
    μ ≤ (G.miss κ χ x \ assignedColors U x).card := by
  have h1 := card_assignedColors_le_uncoloredIncident hU x
  have h2 := card_miss_add_deg hχ x
  have h3 := Finset.le_card_sdiff (assignedColors U x) (G.miss κ χ x)
  omega

/-- Restricted-palette strengthening of `multi_claim_5_5` for `O(m)`-space implementations:
the set `(miss_χ(x) ∩ [min(2 deg(x), κ)]) \ C_U(x)` has size at least `min(deg(x), μ)`
whenever `deg(x) + μ ≤ κ` (summing `min(2 deg(x), κ) ≤ 2 deg(x)` over all `x` gives `≤ 4 m`). -/
theorem multi_claim_5_5_inter_two_deg [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {x : V} (hκ : G.deg x + μ ≤ κ) :
    min (G.deg x) μ ≤
      ((G.miss κ χ x ∩ Finset.Icc 1 (min (2 * G.deg x) κ)) \ assignedColors U x).card := by
  let B := min (2 * G.deg x) κ
  have hB_le : B ≤ κ := min_le_right _ _
  have hsub : Finset.Icc 1 B \ G.usedColors χ x ⊆ G.miss κ χ x ∩ Finset.Icc 1 B := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hc
    rw [Finset.mem_inter, miss_eq_sdiff_usedColors, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hc.1.1, le_trans hc.1.2 hB_le⟩, hc.2⟩, hc.1⟩
  have hcard1 : (Finset.Icc 1 B \ G.usedColors χ x).card ≤
      (G.miss κ χ x ∩ Finset.Icc 1 B).card := Finset.card_le_card hsub
  have hsdiff1 : (Finset.Icc 1 B).card - (G.usedColors χ x).card ≤
      (Finset.Icc 1 B \ G.usedColors χ x).card := Finset.le_card_sdiff _ _
  have hsdiff2 : (G.miss κ χ x ∩ Finset.Icc 1 B).card - (assignedColors U x).card ≤
      ((G.miss κ χ x ∩ Finset.Icc 1 B) \ assignedColors U x).card := Finset.le_card_sdiff _ _
  have hIcc : (Finset.Icc 1 B).card = B := by simp
  have hused := card_usedColors hχ x
  have hdeg := card_coloredIncident_add_uncoloredIncident G χ x
  have hCU := card_assignedColors_le_uncoloredIncident hU x
  change min (G.deg x) μ ≤ ((G.miss κ χ x ∩ Finset.Icc 1 B) \ assignedColors U x).card
  have hB_def : B = min (2 * G.deg x) κ := rfl
  omega

/-- Low-degree complement of `multi_claim_5_5_inter_two_deg`: for any `x` with `deg(x) + μ ≤ κ`,
scanning `[deg(x) + μ]` (at most `2 μ` colors when `deg(x) < μ`) already yields at least `μ`
colors in `miss_χ(x) \ C_U(x)`. -/
theorem multi_claim_5_5_inter_deg_add_mu [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ μ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {x : V} (hκ : G.deg x + μ ≤ κ) :
    μ ≤ ((G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + μ)) \ assignedColors U x).card := by
  have hsub : Finset.Icc 1 (G.deg x + μ) \ G.usedColors χ x ⊆
      G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + μ) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hc
    rw [Finset.mem_inter, miss_eq_sdiff_usedColors, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hc.1.1, le_trans hc.1.2 hκ⟩, hc.2⟩, hc.1⟩
  have hcard1 : (Finset.Icc 1 (G.deg x + μ) \ G.usedColors χ x).card ≤
      (G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + μ)).card := Finset.card_le_card hsub
  have hsdiff1 : (Finset.Icc 1 (G.deg x + μ)).card - (G.usedColors χ x).card ≤
      (Finset.Icc 1 (G.deg x + μ) \ G.usedColors χ x).card := Finset.le_card_sdiff _ _
  have hsdiff2 : (G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + μ)).card - (assignedColors U x).card ≤
      ((G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + μ)) \ assignedColors U x).card :=
    Finset.le_card_sdiff _ _
  have hIcc : (Finset.Icc 1 (G.deg x + μ)).card = G.deg x + μ := by simp
  have hused := card_usedColors hχ x
  have hdeg := card_coloredIncident_add_uncoloredIncident G χ x
  have hCU := card_assignedColors_le_uncoloredIncident hU x
  omega

/-! ### Definition A.4 (`U`-avoiding multigraph Vizing fan) -/

/-- **Definition A.4 (`U`-avoiding Vizing fan for multigraphs, Appendix A.1, `def:U-avoid:multi`).**
A multigraph Vizing fan `F = (u, α), (v₁, e₁, C₁), …, (v_k, e_k, C_k)` is `U`-avoiding if
`C_i ⊆ miss_χ(v_i) \ C_U(v_i)` for every leaf `v_i ∈ F`. -/
def IsMultiUAvoiding [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (F : MultiVizingFan V E) : Prop :=
  G.IsMultiVizingFan κ μ χ F ∧
  ∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ l.vertex \ assignedColors U l.vertex

/-- `F` is a **multigraph Vizing fan of the u-edge `e = (u, v, α)`** (Appendix A.1, footnote to
Lemma A.5): `F` is `α`-primed, has center `u`, and its first leaf is `v` along `e.edge`. -/
def IsMultiVizingFanOfUEdge (F : MultiVizingFan V E) (e : UEdge V E) : Prop :=
  F.center = e.center ∧ F.prime = e.color ∧
  ∃ h : F.leaves ≠ [], F.firstVertex h = e.leaf ∧ F.firstEdge h = e.edge

/-! ### Lemma A.5 (Computing a `U`-avoiding multigraph Vizing fan in `O(Δ)` time) -/

/-- Specification of returning `μ` missing colors at vertex `x` avoiding `C_U(x)` (multigraph
analogue of `IsMissingColorResult`). -/
def IsMultiMissingColorsResult [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (x : V) (C : Finset ℕ) : Prop :=
  C ⊆ G.miss κ χ x \ assignedColors U x ∧ C.card = μ

/-- Non-vacuity of `IsMultiMissingColorsResult` from `multi_claim_5_5`: whenever `deg(x) + μ ≤ κ`
for every vertex `x`, an oracle `clrs : V → Finset ℕ` returning `μ` avoiding missing colors at
every vertex always exists. -/
theorem exists_multiMissingColors_fn [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) (hκ : ∀ x : V, G.deg x + μ ≤ κ) :
    ∃ clrs : V → Finset ℕ, ∀ x : V, G.IsMultiMissingColorsResult κ μ χ U x (clrs x) := by
  have hall : ∀ x : V, ∃ C : Finset ℕ, G.IsMultiMissingColorsResult κ μ χ U x C := fun x =>
    Finset.exists_subset_card_eq (multi_claim_5_5 hχ hU (hκ x))
  exact ⟨fun x => (hall x).choose, fun x => (hall x).choose_spec⟩

/-- Algorithm model for Lemma A.5: compute a `U`-avoiding multigraph Vizing fan of the u-edge `e`
by calling `multiVizingFan` (Lemma A.3) with an avoiding missing-color-set oracle `clrs`. -/
noncomputable def uAvoidingMultiVizingFan [DecidableEq V] (G : EdgeGraph V E) (κ μ : ℕ)
    (χ : E → Option ℕ) (clrs : V → Finset ℕ) (e : UEdge V E) : MultiVizingFan V E × ℕ :=
  G.multiVizingFan κ μ χ clrs e.center e.leaf e.edge e.color

/-- Correctness and work bound of `uAvoidingMultiVizingFan`: given any avoiding missing-color-set
oracle `clrs`, `uAvoidingMultiVizingFan` computes a `U`-avoiding multigraph Vizing fan of `e ∈ U`
in at most `6 * G.deg e.center + 2 * μ` steps. -/
theorem uAvoidingMultiVizingFan_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hμ : ∀ x y : V, G.mult x y ≤ μ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {clrs : V → Finset ℕ} (hclrs : ∀ x : V, G.IsMultiMissingColorsResult κ μ χ U x (clrs x)) :
    let res := G.uAvoidingMultiVizingFan κ μ χ clrs e
    G.IsMultiUAvoiding κ μ χ U res.1 ∧
    IsMultiVizingFanOfUEdge res.1 e ∧
    res.2 ≤ 6 * G.deg e.center + 2 * μ := by
  have he : G.IsUEdge κ χ e := hU.1 (.edge e) heU
  have hclrs_miss : ∀ x, clrs x ⊆ G.miss κ χ x ∧ (clrs x).card = μ := fun x =>
    ⟨Finset.Subset.trans (hclrs x).1 Finset.sdiff_subset, (hclrs x).2⟩
  have hspec := multiVizingFan_spec hχ hμ hclrs_miss he.1 he.2.1 he.2.2.1 he.2.2.2
  dsimp only [uAvoidingMultiVizingFan]
  refine ⟨⟨hspec.1, fun l hl => ?_⟩,
    ⟨hspec.2.1, hspec.2.2.1, hspec.1.nonempty, hspec.2.2.2.1 hspec.1.nonempty⟩,
    hspec.2.2.2.2.2.2⟩
  rw [hspec.2.2.2.2.1 l hl]
  exact (hclrs l.vertex).1

/-- **Lemma A.5** (Appendix A.1, `lem:fast U-avoid fan:multi`):
Given a multigraph `G` with maximum degree `Δ` and maximum multiplicity `μ = G.maxMult`, a partial
`(Δ + μ)`-edge coloring `χ` (more generally `Δ + μ ≤ κ`), a separable collection `U`, and a u-edge
`e ∈ U`:
1. There exists a `U`-avoiding multigraph Vizing fan `F` of `e`.
2. Given any avoiding missing-color-set oracle `clrs`, `uAvoidingMultiVizingFan` computes a
   `U`-avoiding multigraph Vizing fan of `e` in `≤ 8 * Δ` steps (`O(Δ)` time). -/
theorem lemma_A_5 [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) (hκ : G.maxDeg + G.maxMult ≤ κ)
    {e : UEdge V E} (heU : UComponent.edge e ∈ U) :
    (∃ F, G.IsMultiUAvoiding κ G.maxMult χ U F ∧ IsMultiVizingFanOfUEdge F e) ∧
    (∀ clrs : V → Finset ℕ, (∀ x, G.IsMultiMissingColorsResult κ G.maxMult χ U x (clrs x)) →
      let res := G.uAvoidingMultiVizingFan κ G.maxMult χ clrs e
      G.IsMultiUAvoiding κ G.maxMult χ U res.1 ∧
      IsMultiVizingFanOfUEdge res.1 e ∧
      res.2 ≤ 8 * G.maxDeg) := by
  have hκx : ∀ x : V, G.deg x + G.maxMult ≤ κ := fun x =>
    le_trans (Nat.add_le_add_right (G.deg_le_maxDeg x) _) hκ
  have hμ : ∀ x y : V, G.mult x y ≤ G.maxMult := fun x y => G.mult_le_maxMult x y
  have hdeg_le : G.deg e.center ≤ G.maxDeg := G.deg_le_maxDeg e.center
  have hmult_le : G.maxMult ≤ G.maxDeg := G.maxMult_le_maxDeg
  refine ⟨?_, ?_⟩
  · obtain ⟨clrs, hclrs⟩ := exists_multiMissingColors_fn hχ hU hκx
    have h := uAvoidingMultiVizingFan_spec hχ hμ hU heU hclrs
    exact ⟨(G.uAvoidingMultiVizingFan κ G.maxMult χ clrs e).1, h.1, h.2.1⟩
  · intro clrs hclrs
    have h := uAvoidingMultiVizingFan_spec hχ hμ hU heU hclrs
    exact ⟨h.1, h.2.1, by have := h.2.2; omega⟩

/-! ### Lemma A.6 (Safety of rotating and activating `U`-avoiding multigraph Vizing fans) -/

/-- The single `(vertex, color)` query to `Find-Component_U` that identifies the unique possible
u-component in `U \ {e}` damaged by calling `multiVizing` (Lemma A.6, part 2). -/
noncomputable def multiVizingDamagedQuery [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : MultiVizingFan V E) : V × ℕ :=
  let c := G.multiVizingColor κ χ F
  if F.IsTrivial G κ χ then
    (F.center, c)
  else
    let y := G.multiVizingPathEnd κ χ F
    (y, if F.prime ∈ G.miss κ χ y then F.prime else c)

/-- **Lemma A.6** (Appendix A.1, `lem:Vfans are safe:multi`):
Let `χ` be a partial `κ`-edge coloring of a multigraph `G` (in particular `κ = Δ + μ`) and `U` a
separable collection. For any u-edge `e = (u, v, α) ∈ U` with a `U`-avoiding multigraph Vizing fan
`F` of `e`:
1. Rotating colors around `F` (to any index `i < F.leaves.length`) damages no u-component in
   `U \ {e}`.
2. Calling `multiVizing` damages at most one u-component in `U \ {e}`. Moreover, any
   `Find-Component_U` implementation identifies that u-component with a single query
   `q = G.multiVizingDamagedQuery κ χ F` (`O(1)` time): every `g ∈ U \ {e}` damaged by
   `multiVizing` satisfies `res = some g`. -/
theorem lemma_A_6 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : MultiVizingFan V E} (hFA : G.IsMultiUAvoiding κ μ χ U F)
    (hFe : IsMultiVizingFanOfUEdge F e) :
    (∀ (i : ℕ), i < F.leaves.length →
      G.damagedSet κ (rotateMultiFan χ F i) (U.erase (.edge e)) = ∅) ∧
    (let χ' := (G.multiVizing κ χ F).1
     (G.damagedSet κ χ' (U.erase (.edge e))).card ≤ 1 ∧
     ∀ (res : Option (UComponent V E)),
       let q := G.multiVizingDamagedQuery κ χ F
       IsFindComponentResult U q.1 q.2 res →
       ∀ g ∈ G.damagedSet κ χ' (U.erase (.edge e)), res = some g) := by
  have hF : G.IsMultiVizingFan κ μ χ F := hFA.1
  obtain ⟨hFc, hFp, _, _, hFedge⟩ := hFe
  have hfirst_e : F.firstEdge hF.nonempty = e.edge := hFedge
  have hnot_mem_e : ∀ g ∈ U.erase (.edge e), e.edge ∉ g.edges := by
    intro g hg
    rw [Finset.mem_erase] at hg
    have hdisj := hU.2.1 g hg.2 (.edge e) heU hg.1
    exact fun hmem => Finset.disjoint_left.mp hdisj hmem (by simp [UComponent.edges, UEdge.edges])
  have hnot_leaf : ∀ g ∈ U.erase (.edge e), ∀ l ∈ F.leaves, ∀ c ∈ l.colors,
      g.colorAt l.vertex ≠ some c := by
    intro g hg l hl c hcl hgc
    rw [Finset.mem_erase] at hg
    have havoid := (Finset.mem_sdiff.mp (hFA.2 l hl hcl)).2
    exact havoid (mem_assignedColors.mpr ⟨g, hg.2, hgc⟩)
  have hnot_prime : ∀ g ∈ U.erase (.edge e), g.colorAt F.center ≠ some F.prime := by
    intro g hg hgc
    rw [Finset.mem_erase] at hg
    have he_col : (UComponent.edge e).colorAt F.center = some F.prime := by
      simp [UComponent.colorAt, UEdge.colorAt, hFc, hFp]
    exact hg.1 (hU.2.2 F.center g hg.2 (.edge e) heU F.prime hgc he_col)
  refine ⟨?_, ?_⟩
  · -- Part 1: rotating colors around `F` damages no u-component in `U \ {e}`.
    intro i hi
    rw [Finset.eq_empty_iff_forall_notMem]
    intro g hg
    rw [damagedSet, Finset.mem_filter] at hg
    have hgU : g ∈ U := (Finset.mem_erase.mp hg.1).2
    have hval := hU.1 g hgU
    rw [isDamaged_iff_of_valid hval] at hg
    rcases hg.2 with ⟨e', he'g, hne'⟩ | ⟨z, c, hcz, hnot⟩
    · have he'_none : χ e' = none := by
        cases g with
        | fan f =>
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'g
          rcases he'g with rfl | rfl
          · exact hval.2.2.2.2.2.2.1
          · exact hval.2.2.2.2.2.2.2.2.2.1
        | edge e₀ =>
          simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'g
          subst he'g; exact hval.2.2.1
      have heq := hF.rotateMultiFan_newly_colored hi he'_none hne'
      rw [hfirst_e] at heq
      exact hnot_mem_e g hg.1 (heq ▸ he'g)
    · have hc_miss : c ∈ G.miss κ χ z := hval.colorAt_mem_miss hcz
      obtain ⟨r, _, hr, hzr, hcr⟩ := hF.mem_sdiff_miss_rotateMultiFan hi hc_miss hnot
      rw [hzr] at hcz
      exact hnot_leaf g hg.1 F.leaves[r] (List.getElem_mem hr) c hcr hcz
  · -- Part 2: calling `multiVizing` damages at most one u-component in `U \ {e}`,
    -- identified by `q = G.multiVizingDamagedQuery κ χ F`.
    dsimp only
    have hvspec := multiVizing_spec hχ hF
    let χ' := (G.multiVizing κ χ F).1
    let q := G.multiVizingDamagedQuery κ χ F
    have hdam_color : ∀ g ∈ G.damagedSet κ χ' (U.erase (.edge e)), g.colorAt q.1 = some q.2 := by
      intro g hg
      rw [damagedSet, Finset.mem_filter] at hg
      have hgU : g ∈ U := (Finset.mem_erase.mp hg.1).2
      have hval := hU.1 g hgU
      rw [isDamaged_iff_of_valid hval] at hg
      rcases hg.2 with ⟨e', he'g, hne'⟩ | ⟨z, d, hdz, hnot⟩
      · have he'_none : χ e' = none := by
          cases g with
          | fan f =>
            simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he'g
            rcases he'g with rfl | rfl
            · exact hval.2.2.2.2.2.2.1
            · exact hval.2.2.2.2.2.2.2.2.2.1
          | edge e₀ =>
            simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'g
            subst he'g; exact hval.2.2.1
        have heq := hvspec.2.2.1 e' he'_none hne'
        rw [hfirst_e] at heq
        exact absurd (heq ▸ he'g) (hnot_mem_e g hg.1)
      · have hd_miss : d ∈ G.miss κ χ z := hval.colorAt_mem_miss hdz
        rcases hvspec.2.2.2 z d hd_miss hnot with
          ⟨l, hl, rfl, hdl⟩ | ⟨htriv, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hnt, rfl, hnot_flip⟩
        · exact absurd hdz (hnot_leaf g hg.1 l hl d hdl)
        · have hq : q = (F.center, G.multiVizingColor κ χ F) := by
            simp only [q, multiVizingDamagedQuery, htriv, ↓reduceIte]
          rw [hq]; exact hdz
        · exact absurd hdz (hnot_prime g hg.1)
        · obtain ⟨hP_spec, hP_ne, _, hc_Icc, hα_Icc⟩ := multiVizingPath_spec hχ hF hnt
          obtain ⟨_, _, hd_ab⟩ :=
            hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hc_Icc hd_miss hnot_flip
          have hq : q = (G.multiVizingPathEnd κ χ F,
              if F.prime ∈ G.miss κ χ (G.multiVizingPathEnd κ χ F) then F.prime
              else G.multiVizingColor κ χ F) := by
            simp only [q, multiVizingDamagedQuery, hnt, ↓reduceIte]
          rw [hq]
          dsimp only
          by_cases hαy : F.prime ∈ G.miss κ χ (G.multiVizingPathEnd κ χ F)
          · simp only [hαy, ↓reduceIte]
            have hc_not_y : G.multiVizingColor κ χ F ∉ G.miss κ χ (G.multiVizingPathEnd κ χ F) :=
              (hP_spec.reverse.first_altColors_of_miss hαy (by simp [hP_ne])).2
            rcases hd_ab with rfl | rfl
            · exact hdz
            · exact absurd hd_miss hc_not_y
          · simp only [hαy, ↓reduceIte]
            rcases hd_ab with rfl | rfl
            · exact absurd hd_miss hαy
            · exact hdz
    refine ⟨?_, ?_⟩
    · rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      have hg₁U : g₁ ∈ U := (Finset.mem_erase.mp (Finset.mem_filter.mp hg₁).1).2
      have hg₂U : g₂ ∈ U := (Finset.mem_erase.mp (Finset.mem_filter.mp hg₂).1).2
      exact hU.2.2 q.1 g₁ hg₁U g₂ hg₂U q.2 (hdam_color g₁ hg₁) (hdam_color g₂ hg₂)
    · intro res hres g hg
      have hgU : g ∈ U := (Finset.mem_erase.mp (Finset.mem_filter.mp hg).1).2
      exact hres.eq_some_of_mem hU hgU (hdam_color g hg)

end EdgeGraph

end Vizing
