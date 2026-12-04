module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Vizing.Coloring.Flip

/-!
# Matchings, color counts, and unrelated-color invariance under path flips

This file defines the auxiliary graph and coloring notions used throughout Section 3
(`Vizing/Bipartite/`), extending `Vizing.Coloring.Graph`, `Vizing.Coloring.Basic`,
`Vizing.Coloring.AltPath`, and `Vizing.Coloring.Flip`:

* Matchings (`IsMatching`) and the vertex-count bound `2 * |U| ≤ |V|`.
* Color classes (`colorClass`), color counts (`colorCount`), and the two least common colors
  (`IsTwoLeastCommon`, Section 3 footnote 1), with `κ * (count α + count β) ≤ 2 * m`.
* Unrelated-color invariance lemmas for `flipPath` (`flipPath_eq_some_iff_of_ne`,
  `mem_miss_flipPath_of_ne`, `colorCount_flipPath_of_ne`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Degree and matching basics -/

/-- The maximum degree of a finite graph is at most its number of edges. -/
theorem maxDeg_le_card_edges [Fintype V] [DecidableEq V] (G : EdgeGraph V E) :
    G.maxDeg ≤ G.edges.card := by
  refine Finset.sup_le fun v _ => ?_
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- A subset `U ⊆ G.edges` is a **matching** if no two distinct edges of `U` share an endpoint. -/
def IsMatching (G : EdgeGraph V E) (U : Finset E) : Prop :=
  U ⊆ G.edges ∧ ∀ e₁ ∈ U, ∀ e₂ ∈ U, e₁ ≠ e₂ → ∀ v : V, v ∈ G.ends e₁ → v ∉ G.ends e₂

theorem IsMatching.subset {G : EdgeGraph V E} {U U' : Finset E}
    (hU : G.IsMatching U) (hsub : U' ⊆ U) : G.IsMatching U' :=
  ⟨hsub.trans hU.1, fun e₁ h1 e₂ h2 hne v hv1 => hU.2 e₁ (hsub h1) e₂ (hsub h2) hne v hv1⟩

theorem IsMatching.eq_of_mem_ends {G : EdgeGraph V E} {U : Finset E}
    (hU : G.IsMatching U) {e₁ e₂ : E} (h1 : e₁ ∈ U) (h2 : e₂ ∈ U) {v : V}
    (hv1 : v ∈ G.ends e₁) (hv2 : v ∈ G.ends e₂) : e₁ = e₂ := by
  by_contra hne
  exact hU.2 e₁ h1 e₂ h2 hne v hv1 hv2

theorem IsMatching.card_le_edges {G : EdgeGraph V E} {U : Finset E} (hU : G.IsMatching U) :
    U.card ≤ G.edges.card :=
  Finset.card_le_card hU.1

/-- Every matching `U` in a graph on vertex type `V` satisfies `2 * |U| ≤ |V|`. -/
theorem IsMatching.two_mul_card_le [Fintype V] [DecidableEq V] {G : EdgeGraph V E} {U : Finset E}
    (hU : G.IsMatching U) : 2 * U.card ≤ Fintype.card V := by
  have hdisj : (U : Set E).PairwiseDisjoint fun e => (G.ends e).toFinset := by
    intro e₁ h1 e₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro v hv1 hv2
    exact hU.2 e₁ h1 e₂ h2 hne v (Sym2.mem_toFinset.mp hv1) (Sym2.mem_toFinset.mp hv2)
  have hcard_pair : ∀ e ∈ U, (G.ends e).toFinset.card = 2 := by
    intro e he
    exact Sym2.card_toFinset_of_not_isDiag _ (G.loopless e (hU.1 he))
  calc 2 * U.card
      = ∑ _e ∈ U, 2 := by simp [Nat.mul_comm]
    _ = ∑ e ∈ U, (G.ends e).toFinset.card := Finset.sum_congr rfl fun e he => (hcard_pair e he).symm
    _ = (U.biUnion fun e => (G.ends e).toFinset).card := (Finset.card_biUnion hdisj).symm
    _ ≤ (Finset.univ : Finset V).card := Finset.card_le_card (Finset.subset_univ _)
    _ = Fintype.card V := Finset.card_univ

/-- Every color class of a partial coloring is a matching. -/
theorem IsPartialColoring.isMatching_filter_color {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (c : ℕ) :
    G.IsMatching (G.edges.filter fun e => χ e = some c) := by
  refine ⟨Finset.filter_subset _ _, fun e₁ h1 e₂ h2 hne v hv1 hv2 => ?_⟩
  rw [Finset.mem_filter] at h1 h2
  exact hχ.2 e₁ h1.1 e₂ h2.1 hne ⟨v, hv1, hv2⟩ c h1.2 h2.2

/-- If `e ∈ G.edges` is uncolored under a partial `κ`-coloring `χ` with `G.deg u ≤ κ` and
`u ∈ G.ends e`, then `miss_χ(u)` is nonempty. -/
theorem miss_nonempty_of_uncolored [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {e : E} {u : V}
    (he : e ∈ G.edges) (hu : u ∈ G.ends e) (hun : χ e = none) (hdeg : G.deg u ≤ κ) :
    (G.miss κ χ u).Nonempty := by
  have hmem : e ∈ G.uncoloredIncident χ u := mem_uncoloredIncident.mpr ⟨he, hu, hun⟩
  have hpos : 0 < (G.uncoloredIncident χ u).card := Finset.card_pos.mpr ⟨e, hmem⟩
  have hsum := card_miss_add_deg hχ u
  exact Finset.card_pos.mp (by omega)

/-! ### Color classes and the two least common colors -/

/-- The set of edges of `G` assigned color `c` under `χ`. -/
def colorClass (G : EdgeGraph V E) (χ : E → Option ℕ) (c : ℕ) : Finset E :=
  G.edges.filter fun e => χ e = some c

/-- The number of edges of `G` assigned color `c` under `χ`. -/
def colorCount (G : EdgeGraph V E) (χ : E → Option ℕ) (c : ℕ) : ℕ :=
  (G.colorClass χ c).card

@[simp]
theorem mem_colorClass {G : EdgeGraph V E} {χ : E → Option ℕ} {c : ℕ} {e : E} :
    e ∈ G.colorClass χ c ↔ e ∈ G.edges ∧ χ e = some c := by
  simp [colorClass]

theorem IsPartialColoring.isMatching_colorClass {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (c : ℕ) :
    G.IsMatching (G.colorClass χ c) :=
  hχ.isMatching_filter_color c

/-- The sum of color counts over `[κ]` is at most `|E|`. -/
theorem sum_colorCount_le (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) :
    ∑ c ∈ Finset.Icc 1 κ, G.colorCount χ c ≤ G.edges.card := by
  classical
  have hdisj : ((Finset.Icc 1 κ : Finset ℕ) : Set ℕ).PairwiseDisjoint (G.colorClass χ) := by
    intro c₁ _ c₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e h1 h2
    rw [mem_colorClass] at h1 h2
    exact hne (Option.some.inj (h1.2.symm.trans h2.2))
  have hsub : (Finset.Icc 1 κ).biUnion (G.colorClass χ) ⊆ G.edges := by
    intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨_, _, hmem⟩ := he
    exact (mem_colorClass.mp hmem).1
  calc ∑ c ∈ Finset.Icc 1 κ, G.colorCount χ c
      = ((Finset.Icc 1 κ).biUnion (G.colorClass χ)).card := (Finset.card_biUnion hdisj).symm
    _ ≤ G.edges.card := Finset.card_le_card hsub

/-- **Two least common colors** `α, β ∈ [κ]` in `χ` (Section 3, Lemma 3.2 footnote 1):
`α ≠ β` in `[κ]`, and for every `γ ∈ [κ] \ {α, β}`, both `count(α) ≤ count(γ)` and
`count(β) ≤ count(γ)`. -/
def IsTwoLeastCommon (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (α β : ℕ) : Prop :=
  α ∈ Finset.Icc 1 κ ∧ β ∈ Finset.Icc 1 κ ∧ α ≠ β ∧
  ∀ γ ∈ Finset.Icc 1 κ, γ ≠ α → γ ≠ β →
    G.colorCount χ α ≤ G.colorCount χ γ ∧ G.colorCount χ β ≤ G.colorCount χ γ

/-- Whenever `κ ≥ 2`, there exist two least common colors `α, β ∈ [κ]` in `χ`. -/
theorem exists_twoLeastCommon (G : EdgeGraph V E) {κ : ℕ} (hκ : 2 ≤ κ) (χ : E → Option ℕ) :
    ∃ α β, G.IsTwoLeastCommon κ χ α β := by
  have hne1 : (Finset.Icc 1 κ).Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  obtain ⟨α, hα, hα_min⟩ := Finset.exists_min_image (Finset.Icc 1 κ) (G.colorCount χ) hne1
  have hne2 : ((Finset.Icc 1 κ).erase α).Nonempty := by
    by_cases h1 : α = 1
    · exact ⟨2, Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨by omega, hκ⟩⟩⟩
    · exact ⟨1, Finset.mem_erase.mpr ⟨Ne.symm h1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩⟩
  obtain ⟨β, hβ_er, hβ_min⟩ :=
    Finset.exists_min_image ((Finset.Icc 1 κ).erase α) (G.colorCount χ) hne2
  obtain ⟨hβα, hβ⟩ := Finset.mem_erase.mp hβ_er
  refine ⟨α, β, hα, hβ, hβα.symm, fun γ hγ hγα hγβ => ⟨hα_min γ hγ, ?_⟩⟩
  exact hβ_min γ (Finset.mem_erase.mpr ⟨hγα, hγ⟩)

/-- If `α, β ∈ [κ]` are the two least common colors in `χ`, then
`κ * (count(α) + count(β)) ≤ 2 * m` (Section 3, Step 1 and Claim 3.3). -/
theorem IsTwoLeastCommon.mul_sum_le {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {α β : ℕ}
    (h : G.IsTwoLeastCommon κ χ α β) :
    κ * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card := by
  obtain ⟨hα, hβ, hne, hmin⟩ := h
  have hpair_sub : ({α, β} : Finset ℕ) ⊆ Finset.Icc 1 κ := by
    intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl <;> assumption
  have hrest := Finset.sum_sdiff hpair_sub (f := fun c => 2 * G.colorCount χ c)
  have hpair_sum : ∑ c ∈ ({α, β} : Finset ℕ), 2 * G.colorCount χ c =
      2 * (G.colorCount χ α + G.colorCount χ β) := by
    rw [Finset.sum_pair hne]; omega
  have hrest_ge : (Finset.Icc 1 κ \ {α, β}).card * (G.colorCount χ α + G.colorCount χ β) ≤
      ∑ c ∈ Finset.Icc 1 κ \ {α, β}, 2 * G.colorCount χ c := by
    calc (Finset.Icc 1 κ \ {α, β}).card * (G.colorCount χ α + G.colorCount χ β)
        = ∑ _c ∈ Finset.Icc 1 κ \ {α, β}, (G.colorCount χ α + G.colorCount χ β) := by simp
      _ ≤ ∑ c ∈ Finset.Icc 1 κ \ {α, β}, 2 * G.colorCount χ c := by
          refine Finset.sum_le_sum fun γ hγ => ?_
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hγ
          push Not at hγ
          have hle := hmin γ hγ.1 hγ.2.1 hγ.2.2
          omega
  have hcard_sdiff : (Finset.Icc 1 κ \ {α, β}).card + 2 = κ := by
    have h1 := Finset.card_sdiff_add_card_eq_card hpair_sub
    rw [Finset.card_pair hne, Nat.card_Icc] at h1
    omega
  have hsum_all : ∑ c ∈ Finset.Icc 1 κ, 2 * G.colorCount χ c ≤ 2 * G.edges.card := by
    rw [← Finset.mul_sum]
    exact Nat.mul_le_mul_left 2 (G.sum_colorCount_le κ χ)
  calc κ * (G.colorCount χ α + G.colorCount χ β)
      = ((Finset.Icc 1 κ \ {α, β}).card + 2) * (G.colorCount χ α + G.colorCount χ β) := by
        rw [hcard_sdiff]
    _ = (Finset.Icc 1 κ \ {α, β}).card * (G.colorCount χ α + G.colorCount χ β) +
          2 * (G.colorCount χ α + G.colorCount χ β) := Nat.add_mul _ _ _
    _ ≤ (∑ c ∈ Finset.Icc 1 κ \ {α, β}, 2 * G.colorCount χ c) +
          ∑ c ∈ ({α, β} : Finset ℕ), 2 * G.colorCount χ c := by
        rw [hpair_sum]; exact Nat.add_le_add_right hrest_ge _
    _ = ∑ c ∈ Finset.Icc 1 κ, 2 * G.colorCount χ c := hrest
    _ ≤ 2 * G.edges.card := hsum_all

/-- Updating a single edge `e₀` to `some c₀` increases `colorCount c` by at most `1`
(by `1` if `c = c₀`, and `0` otherwise). -/
theorem colorCount_update_some_le [DecidableEq E] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {e₀ : E} {c₀ c : ℕ} :
    G.colorCount (Function.update χ e₀ (some c₀)) c ≤
      G.colorCount χ c + if c = c₀ then 1 else 0 := by
  have hsub : G.colorClass (Function.update χ e₀ (some c₀)) c ⊆
      G.colorClass χ c ∪ (if c = c₀ then {e₀} else ∅) := by
    intro e he
    rw [mem_colorClass] at he
    by_cases h : e = e₀
    · subst h
      rw [Function.update_self, Option.some.injEq] at he
      rw [Finset.mem_union]
      right
      simp [he.2.symm]
    · rw [Function.update_of_ne h] at he
      exact Finset.mem_union_left _ (mem_colorClass.mpr he)
  have hle := Finset.card_le_card hsub
  have hunion := Finset.card_union_le (G.colorClass χ c) (if c = c₀ then {e₀} else ∅)
  have hcard : (if c = c₀ then ({e₀} : Finset E) else ∅).card = if c = c₀ then 1 else 0 := by
    split_ifs <;> simp
  rw [colorCount, colorCount]
  omega

/-! ### Unrelated-color invariance under `flipPath` -/

theorem flipPath_eq_some_iff_of_ne [DecidableEq E] (χ : E → Option ℕ) {α β c : ℕ}
    (h1 : c ≠ α) (h2 : c ≠ β) (P : List E) (e : E) :
    flipPath χ α β P e = some c ↔ χ e = some c := by
  simp only [flipPath]
  split_ifs
  · rw [swapColor_eq_some_iff, swapColor_some_of_ne h1 h2]
  · rfl

/-- Flipping an `{α, β}`-path leaves `c ∈ miss(w)` unchanged for every `c ∉ {α, β}` and every `w`. -/
theorem mem_miss_flipPath_of_ne [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α β c : ℕ} (h1 : c ≠ α) (h2 : c ≠ β) (P : List E) (w : V) :
    c ∈ G.miss κ (flipPath χ α β P) w ↔ c ∈ G.miss κ χ w := by
  simp only [mem_miss, ne_eq, flipPath_eq_some_iff_of_ne χ h1 h2 P]

/-- Flipping an `{α, β}`-path leaves `colorClass` unchanged for every `c ∉ {α, β}`. -/
theorem colorClass_flipPath_of_ne [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    {α β c : ℕ} (h1 : c ≠ α) (h2 : c ≠ β) (P : List E) :
    G.colorClass (flipPath χ α β P) c = G.colorClass χ c := by
  ext e
  simp [mem_colorClass, flipPath_eq_some_iff_of_ne χ h1 h2 P]

theorem colorCount_flipPath_of_ne [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    {α β c : ℕ} (h1 : c ≠ α) (h2 : c ≠ β) (P : List E) :
    G.colorCount (flipPath χ α β P) c = G.colorCount χ c := by
  simp [colorCount, colorClass_flipPath_of_ne G χ h1 h2 P]

/-- Any restriction of a bipartite graph is bipartite. -/
theorem IsBipartite.restrict {G : EdgeGraph V E} (hbip : G.toSimpleGraph.IsBipartite)
    (H : Finset E) (hH : H ⊆ G.edges) : (G.restrict H hH).toSimpleGraph.IsBipartite := by
  obtain ⟨col⟩ := hbip
  exact ⟨⟨col, fun {u v} ⟨e, he, hends⟩ => col.valid ⟨e, hH he, hends⟩⟩⟩

end EdgeGraph

end Vizing
