module

public import Vizing.Coloring.UComponent
public import Vizing.Coloring.VizingChain

/-!
# `U`-avoiding Vizing fans, Lemma 5.8, and Lemma 5.9 (Section 5.3)

This file formalizes Section 5.3 (`prelim.tex`, lines 215–253) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* **Definition 5.7 (`IsUAvoiding`)** and `IsVizingFanOfUEdge`: a Vizing fan `F` whose leaf colors
  avoid `C_U(v_i)` for every leaf `v_i`, and agreement with the simple-graph wording.
* **`uAvoidingVizingFan`** and **`lemma_5_8`** (Lemma 5.8): given a u-edge `e ∈ U`, there exists
  a `U`-avoiding Vizing fan `F` of `e`, and Algorithm 2 with `Missing-Color_U` computes one in
  `≤ 3 · deg(u) ≤ 3 · Δ` steps (`O(Δ)` time).
* **`vizingDamagedQuery`** and **`lemma_5_9`** (Lemma 5.9):
  1. Rotating colors around a `U`-avoiding Vizing fan `F` of `e ∈ U` damages no u-component in
     `U \ {e}`.
  2. Calling `Vizing(F)` damages at most one u-component in `U \ {e}`, and a single
     `Find-Component_U` query (`O(1)` time) returns that u-component whenever one is damaged.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- **Definition 5.7 (`U`-avoiding Vizing fan, Section 5.3).**
A Vizing fan `F = (u, α), (v₁, c₁), …, (v_k, c_k)` is `U`-avoiding if
`c_i ∈ miss_χ(v_i) \ C_U(v_i)` for every leaf `v_i ∈ F`. -/
def IsUAvoiding [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (F : VizingFan V E) : Prop :=
  G.IsVizingFan κ χ F ∧
  ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ l.vertex \ assignedColors U l.vertex

/-- `F` is a **Vizing fan of the u-edge `e = (u, v, α)`** (Section 5.3): `F` is `α`-primed, has
center `u`, and its first leaf is `v` (along `e.edge`). -/
def IsVizingFanOfUEdge (F : VizingFan V E) (e : UEdge V E) : Prop :=
  F.center = e.center ∧ F.prime = e.color ∧
  ∃ h : F.leaves ≠ [], F.firstVertex h = e.leaf ∧ F.firstEdge h = e.edge

/-- Agreement with the paper's simple-graph wording: in a simple graph, if `F` is a valid Vizing
fan with center `e.center`, prime `e.color`, and first leaf `e.leaf`, then its first edge is
automatically `e.edge`. -/
theorem isVizingFanOfUEdge_of_isSimple [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    {e : UEdge V E} (he : G.IsUEdge κ χ e)
    (hc : F.center = e.center) (hp : F.prime = e.color) (hv : F.firstVertex hF.nonempty = e.leaf) :
    IsVizingFanOfUEdge F e := by
  refine ⟨hc, hp, hF.nonempty, hv, ?_⟩
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hm := hF.leaf_edges_mem F.leaves[0] (List.getElem_mem hpos)
  rw [F.firstEdge_eq_getElem hF.nonempty]
  rw [F.firstVertex_eq_getElem hF.nonempty] at hv
  exact hsimp _ hm.1 _ he.1 (by rw [hm.2, he.2.1, hc, hv])

/-! ### Lemma 5.8 (Computing a `U`-avoiding Vizing fan in `O(Δ)` time) -/

/-- Existence of a `Missing-Color_U` function `clr : V → ℕ` from Claim 5.5 (showing that the
`Missing-Color_U` query hypothesis of `uAvoidingVizingFan_spec` always holds when
`∀ x, G.deg x + 1 ≤ κ`). -/
theorem exists_missingColor_fn [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) (hκ : ∀ x : V, G.deg x + 1 ≤ κ) :
    ∃ clr : V → ℕ, ∀ x : V, G.IsMissingColorResult κ χ U x (clr x) := by
  have hall : ∀ x : V, ∃ c, G.IsMissingColorResult κ χ U x c := fun x =>
    claim_5_5 hχ hU (hκ x)
  exact ⟨fun x => (hall x).choose, fun x => (hall x).choose_spec⟩

/-- Algorithm model for Lemma 5.8: compute a `U`-avoiding Vizing fan of the u-edge `e` by calling
Algorithm 2 (`vizingFan`) with the `Missing-Color_U` query oracle `clr`. Returns `(F, steps)`. -/
noncomputable def uAvoidingVizingFan [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (clr : V → ℕ) (e : UEdge V E) : VizingFan V E × ℕ :=
  G.vizingFan κ χ clr e.center e.leaf e.edge e.color

/-- Correctness and `O(Δ)` work bound of `uAvoidingVizingFan`: given any `Missing-Color_U`
implementation `clr`, `uAvoidingVizingFan` computes a `U`-avoiding Vizing fan of `e ∈ U` in at
most `3 · deg(e.center)` steps. -/
theorem uAvoidingVizingFan_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    (hsimp : G.IsSimple) {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {clr : V → ℕ} (hclr : ∀ x : V, G.IsMissingColorResult κ χ U x (clr x)) :
    let res := G.uAvoidingVizingFan κ χ clr e
    G.IsUAvoiding κ χ U res.1 ∧
    IsVizingFanOfUEdge res.1 e ∧
    res.2 ≤ 3 * G.deg e.center := by
  have he : G.IsUEdge κ χ e := hU.1 (.edge e) heU
  have hclr_miss : ∀ x, clr x ∈ G.miss κ χ x := fun x => (Finset.mem_sdiff.mp (hclr x)).1
  have hspec := vizingFan_spec hsimp hclr_miss he.1 he.2.1 he.2.2.1 he.2.2.2
  dsimp only [uAvoidingVizingFan]
  refine ⟨⟨hspec.1, fun l hl => ?_⟩, ⟨hspec.2.1, hspec.2.2.1, hspec.1.nonempty,
    hspec.2.2.2.1 hspec.1.nonempty⟩, hspec.2.2.2.2.2⟩
  rw [hspec.2.2.2.2.1 l hl]
  exact hclr l.vertex

/-- **Lemma 5.8** (Section 5.3, `lem:fast U-avoid fan`):
Given a simple graph `G`, a partial `κ`-edge coloring `χ` with `deg(x) + 1 ≤ κ` for all `x` (in
particular `κ = Δ + 1`), a separable collection `U`, and a u-edge `e ∈ U`:
1. There exists a `U`-avoiding Vizing fan `F` of `e`.
2. Given any `Missing-Color_U` oracle `clr`, `uAvoidingVizingFan` computes a `U`-avoiding Vizing
   fan of `e` in `≤ 3 · Δ` steps (`O(Δ)` time). -/
theorem lemma_5_8 [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    (hsimp : G.IsSimple) {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    (hκ : ∀ x : V, G.deg x + 1 ≤ κ) {e : UEdge V E} (heU : UComponent.edge e ∈ U) :
    (∃ F, G.IsUAvoiding κ χ U F ∧ IsVizingFanOfUEdge F e) ∧
    (∀ clr : V → ℕ, (∀ x, G.IsMissingColorResult κ χ U x (clr x)) →
      let res := G.uAvoidingVizingFan κ χ clr e
      G.IsUAvoiding κ χ U res.1 ∧ IsVizingFanOfUEdge res.1 e ∧ res.2 ≤ 3 * G.maxDeg) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨clr, hclr⟩ := exists_missingColor_fn hχ hU hκ
    have h := uAvoidingVizingFan_spec hsimp hU heU hclr
    exact ⟨(G.uAvoidingVizingFan κ χ clr e).1, h.1, h.2.1⟩
  · intro clr hclr
    have h := uAvoidingVizingFan_spec hsimp hU heU hclr
    exact ⟨h.1, h.2.1, le_trans h.2.2 (Nat.mul_le_mul_left 3 (G.deg_le_maxDeg e.center))⟩

/-! ### Lemma 5.9 (Safety of rotating and activating `U`-avoiding Vizing fans) -/

/-- The single `(vertex, color)` query to `Find-Component_U` that returns any u-component in
`U \ {e}` damaged by calling `Vizing(F)` (Lemma 5.9, part 2). -/
noncomputable def vizingDamagedQuery [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : VizingFan V E) : V × ℕ :=
  if F.IsTrivial G κ χ then
    (F.center, F.lastColor)
  else
    let y := G.vizingPathEnd κ χ F
    (y, if F.prime ∈ G.miss κ χ y then F.prime else F.lastColor)

/-- **Lemma 5.9** (Section 5.3, `lem:Vfans are safe`):
Let `χ` be a partial `κ`-edge coloring of `G` and `U` a separable collection. For any u-edge
`e = (u, v, α) ∈ U` with a `U`-avoiding Vizing fan `F` of `e`:
1. Rotating colors around `F` (to any index `i < F.leaves.length`) damages no u-component in
   `U \ {e}`.
2. Calling `Vizing(F)` damages at most one u-component in `U \ {e}`. Moreover, any
   `Find-Component_U` implementation identifies that u-component with a single query
   `q = G.vizingDamagedQuery κ χ F` (`O(1)` time): every `g ∈ U \ {e}` damaged by `Vizing(F)`
   satisfies `findComp q.1 q.2 = some g`. -/
theorem lemma_5_9 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {e : UEdge V E} (heU : UComponent.edge e ∈ U)
    {F : VizingFan V E} (hFA : G.IsUAvoiding κ χ U F) (hFe : IsVizingFanOfUEdge F e) :
    (∀ (i : ℕ), i < F.leaves.length →
      G.damagedSet κ (rotateFan χ F i) (U.erase (.edge e)) = ∅) ∧
    (let χ' := (G.vizing κ χ F).1
     (G.damagedSet κ χ' (U.erase (.edge e))).card ≤ 1 ∧
     ∀ (res : Option (UComponent V E)),
       let q := G.vizingDamagedQuery κ χ F
       IsFindComponentResult U q.1 q.2 res →
       ∀ g ∈ G.damagedSet κ χ' (U.erase (.edge e)), res = some g) := by
  have hF : G.IsVizingFan κ χ F := hFA.1
  obtain ⟨hFc, hFp, hne, _, hFedge⟩ := hFe
  have hfirst_e : F.firstEdge hF.nonempty = e.edge := hFedge
  -- Helper: no `g ∈ U.erase (.edge e)` can contain `e.edge` (by edge-disjointness of `U`).
  have hnot_mem_e : ∀ g ∈ U.erase (.edge e), e.edge ∉ g.edges := by
    intro g hg
    rw [Finset.mem_erase] at hg
    have hdisj := hU.2.1 g hg.2 (.edge e) heU hg.1
    exact fun hmem => Finset.disjoint_left.mp hdisj hmem (by simp [UComponent.edges, UEdge.edges])
  -- Helper: no `g ∈ U.erase (.edge e)` can assign `l.color` at `l.vertex` (since `F` is `U`-avoiding).
  have hnot_leaf : ∀ g ∈ U.erase (.edge e), ∀ l ∈ F.leaves, g.colorAt l.vertex ≠ some l.color := by
    intro g hg l hl hgc
    rw [Finset.mem_erase] at hg
    have havoid := (Finset.mem_sdiff.mp (hFA.2 l hl)).2
    exact havoid (mem_assignedColors.mpr ⟨g, hg.2, hgc⟩)
  -- Helper: no `g ∈ U.erase (.edge e)` can assign `F.prime` at `F.center` (since `e` assigns it).
  have hnot_prime : ∀ g ∈ U.erase (.edge e), g.colorAt F.center ≠ some F.prime := by
    intro g hg hgc
    rw [Finset.mem_erase] at hg
    have he_col : (UComponent.edge e).colorAt F.center = some F.prime := by
      simp [UComponent.colorAt, UEdge.colorAt, hFc, hFp]
    exact hg.1 (hU.2.2 F.center g hg.2 (.edge e) heU F.prime hgc he_col)
  refine ⟨?_, ?_⟩
  · -- Part 1: rotating colors around `F` damages no u-component in `U.erase (.edge e)`.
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
      have heq := hF.rotateFan_newly_colored he'_none hne'
      rw [hfirst_e] at heq
      exact hnot_mem_e g hg.1 (heq ▸ he'g)
    · have hc_miss : c ∈ G.miss κ χ z := hval.colorAt_mem_miss hcz
      obtain ⟨r, _, hr, hzr, hcr⟩ := hF.mem_sdiff_miss_rotateFan hi hc_miss hnot
      rw [hzr, hcr] at hcz
      exact hnot_leaf g hg.1 F.leaves[r] (List.getElem_mem hr) hcz
  · -- Part 2: calling `Vizing(F)` damages at most one u-component in `U.erase (.edge e)`,
    -- identified by `q = G.vizingDamagedQuery κ χ F`.
    dsimp only
    have hvspec := vizing_spec hχ hF
    set χ' := (G.vizing κ χ F).1
    set q := G.vizingDamagedQuery κ χ F
    -- Core claim: every `g ∈ G.damagedSet κ χ' (U.erase (.edge e))` satisfies `g.colorAt q.1 = some q.2`!
    have hdam_color : ∀ g ∈ G.damagedSet κ χ' (U.erase (.edge e)), g.colorAt q.1 = some q.2 := by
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
        have heq := hvspec.2.2.1 e' he'_none hne'
        rw [hfirst_e] at heq
        exact absurd (heq ▸ he'g) (hnot_mem_e g hg.1)
      · have hc_miss : c ∈ G.miss κ χ z := hval.colorAt_mem_miss hcz
        rcases hvspec.2.2.2 z c hc_miss hnot with
          ⟨l, hl, rfl, rfl⟩ | ⟨htriv, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ | ⟨hnt, rfl, hnot_flip⟩
        · exact absurd hcz (hnot_leaf g hg.1 l hl)
        · have hq : q = (F.center, F.lastColor) := by
            simp only [q, vizingDamagedQuery, htriv, ↓reduceIte]
          rw [hq]; exact hcz
        · exact absurd hcz (hnot_prime g hg.1)
        · obtain ⟨hj1, hcj⟩ := repeatIndex_spec hχ hF hnt
          have hα_Icc : F.prime ∈ Finset.Icc 1 κ :=
            Finset.mem_Icc.mpr (mem_miss.mp hF.prime_miss).1
          have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
            rw [← hcj]
            exact Finset.mem_Icc.mpr (mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem (by omega)))).1
          obtain ⟨hP_spec, hP_ne, _⟩ := vizingPath_spec hχ hF hnt
          obtain ⟨_, _, hc_ab⟩ :=
            hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc hc_miss hnot_flip
          have hq : q = (G.vizingPathEnd κ χ F,
              if F.prime ∈ G.miss κ χ (G.vizingPathEnd κ χ F) then F.prime else F.lastColor) := by
            simp only [q, vizingDamagedQuery, hnt, ↓reduceIte]
          rw [hq]
          dsimp only
          by_cases hαy : F.prime ∈ G.miss κ χ (G.vizingPathEnd κ χ F)
          · simp only [hαy, ↓reduceIte]
            have hck_not_y : F.lastColor ∉ G.miss κ χ (G.vizingPathEnd κ χ F) :=
              (hP_spec.reverse.first_altColors_of_miss hαy (by simp [hP_ne])).2
            rcases hc_ab with rfl | rfl
            · exact hcz
            · exact absurd hc_miss hck_not_y
          · simp only [hαy, ↓reduceIte]
            rcases hc_ab with rfl | rfl
            · exact absurd hc_miss hαy
            · exact hcz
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
