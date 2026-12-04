module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat
public import Vizing.Coloring.Graph
public import Vizing.Statement.Graph
public import Vizing.Statement.Multigraph

/-!
# Partial edge colorings, palettes, and extending colorings (Section 2)

This file formalizes the basic coloring notions of Section 2 (`notations.tex`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* Partial `κ`-edge colorings `χ : E → Option ℕ` (`IsPartialColoring`), where `none` is the
  paper's `⊥` and colors lie in `[κ] = {1, …, κ}` (`Finset.Icc 1 κ`).
* Uncolored edges (`uncolored`), palettes / missing colors `miss_χ(u)` (`miss`), and
  extending a partial coloring `χ` to a set of edges `U` (`ExtendsTo`, `ExtendsToEdge`).
* Bridges between full colorings (`IsFullColoring`) on `EdgeGraph.ofEdgeList` /
  `EdgeGraph.ofSimpleGraph` and `IsMultiEdgeColoring` / `IsEdgeColoring` of `Vizing/Statement/`.
* Basic palette cardinality bounds (`card_miss_add_deg`, `card_uncoloredIncident_lt_card_miss`)
  and single-edge coloring / uncoloring lemmas.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- **Partial `κ`-edge coloring** (Section 2). The map `χ : E → Option ℕ` assigns to each colored
edge `e ∈ G.edges` a color in `[κ] = {1, …, κ}` such that any two distinct edges of `G` sharing an
endpoint receive distinct colors. Edges with `χ e = none` are *uncolored* (`⊥` in the paper). -/
def IsPartialColoring (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) : Prop :=
  (∀ e ∈ G.edges, ∀ c, χ e = some c → 1 ≤ c ∧ c ≤ κ) ∧
  (∀ e₁ ∈ G.edges, ∀ e₂ ∈ G.edges, e₁ ≠ e₂ →
    (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → ∀ c, χ e₁ = some c → χ e₂ ≠ some c)

/-- The set of uncolored edges of `G` under `χ` (Section 2: `{e ∈ E | χ(e) = ⊥}`). -/
def uncolored (G : EdgeGraph V E) (χ : E → Option ℕ) : Finset E :=
  G.edges.filter fun e => χ e = none

/-- The set of uncolored edges incident to vertex `u`. -/
def uncoloredIncident [DecidableEq V] (G : EdgeGraph V E) (χ : E → Option ℕ) (u : V) : Finset E :=
  (G.incident u).filter fun e => χ e = none

/-- The set of colored edges incident to vertex `u`. -/
def coloredIncident [DecidableEq V] (G : EdgeGraph V E) (χ : E → Option ℕ) (u : V) : Finset E :=
  (G.incident u).filter fun e => χ e ≠ none

/-- A full `κ`-edge coloring of `G`: a partial `κ`-edge coloring with no uncolored edges. -/
def IsFullColoring (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) : Prop :=
  G.IsPartialColoring κ χ ∧ ∀ e ∈ G.edges, χ e ≠ none

/-- **Palette / missing colors** `miss_χ(u)` (Section 2): the set of colors in `[κ] = {1, …, κ}`
that are not assigned to any edge incident to `u`. -/
def miss [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (u : V) : Finset ℕ :=
  (Finset.Icc 1 κ).filter fun c => ∀ e ∈ G.incident u, χ e ≠ some c

/-- **Extending `χ` to `U`** (Section 2): `χ'` is a proper partial `κ`-edge coloring of `G` in
which every edge of `U` is colored and no previously colored edge of `G` becomes uncolored. -/
def ExtendsTo (G : EdgeGraph V E) (κ : ℕ) (χ χ' : E → Option ℕ) (U : Finset E) : Prop :=
  G.IsPartialColoring κ χ' ∧
  (∀ e ∈ U, χ' e ≠ none) ∧
  (∀ e ∈ G.edges, χ e ≠ none → χ' e ≠ none)

/-- **Extending `χ` to an edge `e`** (Section 2): extending `χ` to `{e}`. -/
def ExtendsToEdge (G : EdgeGraph V E) (κ : ℕ) (χ χ' : E → Option ℕ) (e : E) : Prop :=
  G.ExtendsTo κ χ χ' {e}

/-! ### Basic lemmas on partial colorings and uncolored edges -/

theorem IsPartialColoring.color_bounds {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {e : E} (he : e ∈ G.edges) {c : ℕ} (hc : χ e = some c) :
    1 ≤ c ∧ c ≤ κ :=
  hχ.1 e he c hc

theorem IsPartialColoring.color_mem_Icc {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {e : E} (he : e ∈ G.edges) {c : ℕ} (hc : χ e = some c) :
    c ∈ Finset.Icc 1 κ :=
  Finset.mem_Icc.mpr (hχ.1 e he c hc)

theorem IsPartialColoring.eq_of_mem_ends_color {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {u : V} {e₁ e₂ : E}
    (he₁ : e₁ ∈ G.edges) (he₂ : e₂ ∈ G.edges)
    (hu₁ : u ∈ G.ends e₁) (hu₂ : u ∈ G.ends e₂)
    {c : ℕ} (hc₁ : χ e₁ = some c) (hc₂ : χ e₂ = some c) : e₁ = e₂ := by
  by_contra hne
  exact hχ.2 e₁ he₁ e₂ he₂ hne ⟨u, hu₁, hu₂⟩ c hc₁ hc₂

theorem IsPartialColoring.restrict {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (H : Finset E) (hH : H ⊆ G.edges) :
    (G.restrict H hH).IsPartialColoring κ χ :=
  ⟨fun e he => hχ.1 e (hH he), fun e₁ he₁ e₂ he₂ => hχ.2 e₁ (hH he₁) e₂ (hH he₂)⟩

@[simp]
theorem mem_uncolored {G : EdgeGraph V E} {χ : E → Option ℕ} {e : E} :
    e ∈ G.uncolored χ ↔ e ∈ G.edges ∧ χ e = none := by
  simp [uncolored]

@[simp]
theorem mem_uncoloredIncident [DecidableEq V] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {u : V} {e : E} :
    e ∈ G.uncoloredIncident χ u ↔ e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e = none := by
  simp [uncoloredIncident, and_assoc]

@[simp]
theorem mem_coloredIncident [DecidableEq V] {G : EdgeGraph V E} {χ : E → Option ℕ}
    {u : V} {e : E} :
    e ∈ G.coloredIncident χ u ↔ e ∈ G.edges ∧ u ∈ G.ends e ∧ χ e ≠ none := by
  simp [coloredIncident, and_assoc]

theorem isFullColoring_iff_uncolored_empty {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} :
    G.IsFullColoring κ χ ↔ G.IsPartialColoring κ χ ∧ G.uncolored χ = ∅ := by
  simp [IsFullColoring, Finset.eq_empty_iff_forall_notMem]

theorem mem_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {c : ℕ} :
    c ∈ G.miss κ χ u ↔ (1 ≤ c ∧ c ≤ κ) ∧ ∀ e ∈ G.edges, u ∈ G.ends e → χ e ≠ some c := by
  simp [miss, Finset.mem_Icc]

theorem not_mem_miss_of_color [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {u : V} {e : E} {c : ℕ} (he : e ∈ G.edges) (hu : u ∈ G.ends e) (hc : χ e = some c) :
    c ∉ G.miss κ χ u := by
  rw [mem_miss]
  rintro ⟨_, h⟩
  exact h e he hu hc

theorem exists_edge_of_not_mem_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {u : V} {c : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hnot : c ∉ G.miss κ χ u) :
    ∃ e ∈ G.edges, u ∈ G.ends e ∧ χ e = some c := by
  rw [mem_miss] at hnot
  have h1 : 1 ≤ c ∧ c ≤ κ := Finset.mem_Icc.mp hc
  push Not at hnot
  exact hnot h1

theorem ExtendsTo.uncolored_subset [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {U : Finset E} (hext : G.ExtendsTo κ χ χ' U) :
    G.uncolored χ' ⊆ G.uncolored χ \ U := by
  intro e he
  rw [mem_uncolored] at he
  rw [Finset.mem_sdiff, mem_uncolored]
  refine ⟨⟨he.1, ?_⟩, ?_⟩
  · by_contra hne
    exact hext.2.2 e he.1 hne he.2
  · intro heU
    exact hext.2.1 e heU he.2

theorem ExtendsTo.trans {G : EdgeGraph V E} {κ : ℕ} {χ χ₁ χ₂ : E → Option ℕ}
    {U₁ U₂ : Finset E} [DecidableEq E] (hU₁ : U₁ ⊆ G.edges)
    (h1 : G.ExtendsTo κ χ χ₁ U₁) (h2 : G.ExtendsTo κ χ₁ χ₂ U₂) :
    G.ExtendsTo κ χ χ₂ (U₁ ∪ U₂) := by
  refine ⟨h2.1, ?_, fun e he hne => h2.2.2 e he (h1.2.2 e he hne)⟩
  intro e he
  rcases Finset.mem_union.mp he with he₁ | he₂
  · exact h2.2.2 e (hU₁ he₁) (h1.2.1 e he₁)
  · exact h2.2.1 e he₂

/-! ### Palette cardinality bounds -/

theorem card_coloredIncident_add_uncoloredIncident [DecidableEq V]
    (G : EdgeGraph V E) (χ : E → Option ℕ) (u : V) :
    (G.coloredIncident χ u).card + (G.uncoloredIncident χ u).card = G.deg u := by
  rw [coloredIncident, uncoloredIncident, deg]
  have h := Finset.card_filter_add_card_filter_not (s := G.incident u)
    (p := fun e => χ e ≠ none)
  simpa only [ne_eq, not_not] using h

/-- The set of colors used on edges incident to `u`. -/
def usedColors [DecidableEq V] (G : EdgeGraph V E) (χ : E → Option ℕ) (u : V) : Finset ℕ :=
  (G.coloredIncident χ u).biUnion fun e => (χ e).toFinset

theorem mem_usedColors [DecidableEq V] {G : EdgeGraph V E} {χ : E → Option ℕ} {u : V} {c : ℕ} :
    c ∈ G.usedColors χ u ↔ ∃ e ∈ G.edges, u ∈ G.ends e ∧ χ e = some c := by
  simp only [usedColors, Finset.mem_biUnion, mem_coloredIncident, Option.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he, hu, _⟩, hc⟩
    exact ⟨e, he, hu, hc⟩
  · rintro ⟨e, he, hu, hc⟩
    exact ⟨e, ⟨he, hu, by simp [hc]⟩, hc⟩

theorem card_usedColors [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (u : V) :
    (G.usedColors χ u).card = (G.coloredIncident χ u).card := by
  symm
  refine Finset.card_bij (fun e he => (χ e).get (Option.isSome_iff_ne_none.mpr (mem_coloredIncident.mp he).2.2))
    ?_ ?_ ?_
  · intro e he
    rw [mem_usedColors]
    have hmem := mem_coloredIncident.mp he
    exact ⟨e, hmem.1, hmem.2.1, (Option.some_get _).symm⟩
  · intro e₁ he₁ e₂ he₂ heq
    have h1 := mem_coloredIncident.mp he₁
    have h2 := mem_coloredIncident.mp he₂
    have hc1 : χ e₁ = some ((χ e₁).get (Option.isSome_iff_ne_none.mpr h1.2.2)) :=
      (Option.some_get _).symm
    have hc2 : χ e₂ = some ((χ e₁).get (Option.isSome_iff_ne_none.mpr h1.2.2)) := by
      rw [heq]; exact (Option.some_get _).symm
    exact hχ.eq_of_mem_ends_color h1.1 h2.1 h1.2.1 h2.2.1 hc1 hc2
  · intro c hc
    obtain ⟨e, he, hu, hce⟩ := mem_usedColors.mp hc
    refine ⟨e, mem_coloredIncident.mpr ⟨he, hu, by simp [hce]⟩, ?_⟩
    simp [hce]

theorem miss_eq_sdiff_usedColors [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (u : V) :
    G.miss κ χ u = Finset.Icc 1 κ \ G.usedColors χ u := by
  ext c
  simp only [mem_miss, Finset.mem_sdiff, Finset.mem_Icc, mem_usedColors, not_exists, not_and]

theorem usedColors_subset_Icc [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) (u : V) :
    G.usedColors χ u ⊆ Finset.Icc 1 κ := by
  intro c hc
  obtain ⟨e, he, _, hce⟩ := mem_usedColors.mp hc
  exact hχ.color_mem_Icc he hce

theorem card_miss_add_card_coloredIncident [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (u : V) :
    (G.miss κ χ u).card + (G.coloredIncident χ u).card = κ := by
  rw [miss_eq_sdiff_usedColors, ← card_usedColors hχ u,
    Finset.card_sdiff_add_card_eq_card (usedColors_subset_Icc hχ u)]
  simp

theorem card_miss_add_deg [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (u : V) :
    (G.miss κ χ u).card + G.deg u = κ + (G.uncoloredIncident χ u).card := by
  have h1 := card_miss_add_card_coloredIncident hχ u
  have h2 := card_coloredIncident_add_uncoloredIncident G χ u
  omega

/-- If `deg(u) + 1 ≤ κ` (in particular for `κ = Δ + 1`), then `|miss_χ(u)| ≥ d + 1`, where `d` is
the number of uncolored edges incident to `u` (used in Claim 5.5). -/
theorem card_uncoloredIncident_lt_card_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {u : V} (hκ : G.deg u + 1 ≤ κ) :
    (G.uncoloredIncident χ u).card + 1 ≤ (G.miss κ χ u).card := by
  have h := card_miss_add_deg hχ u
  omega

/-- The Section 9 restriction `miss_χ(u) ∩ [deg(u) + 1]` still has size at least `d + 1`,
where `d` is the number of uncolored edges incident to `u`. -/
theorem card_uncoloredIncident_lt_card_miss_inter_deg_succ [DecidableEq V] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {u : V} (hκ : G.deg u + 1 ≤ κ) :
    (G.uncoloredIncident χ u).card + 1 ≤
      (G.miss κ χ u ∩ Finset.Icc 1 (G.deg u + 1)).card := by
  have hsub : Finset.Icc 1 (G.deg u + 1) \ G.usedColors χ u ⊆
      G.miss κ χ u ∩ Finset.Icc 1 (G.deg u + 1) := by
    intro c hc
    rw [Finset.mem_sdiff, Finset.mem_Icc] at hc
    rw [Finset.mem_inter, miss_eq_sdiff_usedColors, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨⟨hc.1.1, le_trans hc.1.2 hκ⟩, hc.2⟩, hc.1⟩
  have hcard : (Finset.Icc 1 (G.deg u + 1) \ G.usedColors χ u).card ≤
      (G.miss κ χ u ∩ Finset.Icc 1 (G.deg u + 1)).card := Finset.card_le_card hsub
  have hsdiff : (Finset.Icc 1 (G.deg u + 1)).card - (G.usedColors χ u).card ≤
      (Finset.Icc 1 (G.deg u + 1) \ G.usedColors χ u).card := Finset.le_card_sdiff _ _
  have hIcc : (Finset.Icc 1 (G.deg u + 1)).card = G.deg u + 1 := by simp
  have hused := card_usedColors hχ u
  have hdeg := card_coloredIncident_add_uncoloredIncident G χ u
  omega

/-! ### Single-edge coloring and uncoloring -/

theorem IsPartialColoring.update_none [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) (e₀ : E) :
    G.IsPartialColoring κ (Function.update χ e₀ none) := by
  refine ⟨?_, ?_⟩
  · intro e he c hc
    by_cases h : e = e₀
    · subst h; simp at hc
    · rw [Function.update_of_ne h] at hc
      exact hχ.1 e he c hc
  · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
    by_cases h1 : e₁ = e₀
    · subst h1; simp at hc₁
    · by_cases h2 : e₂ = e₀
      · subst h2; simp at hc₂
      · rw [Function.update_of_ne h1] at hc₁
        rw [Function.update_of_ne h2] at hc₂
        exact hχ.2 e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂

theorem IsPartialColoring.update_some [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {e₀ : E} {u v : V} {c₀ : ℕ}
    (he₀ : e₀ ∈ G.edges) (hends : G.ends e₀ = s(u, v))
    (hu : c₀ ∈ G.miss κ χ u) (hv : c₀ ∈ G.miss κ χ v) :
    G.IsPartialColoring κ (Function.update χ e₀ (some c₀)) := by
  have hc₀_bounds : 1 ≤ c₀ ∧ c₀ ≤ κ := (mem_miss.mp hu).1
  refine ⟨?_, ?_⟩
  · intro e he c hc
    by_cases h : e = e₀
    · subst h
      simp only [Function.update_self, Option.some.injEq] at hc
      subst hc
      exact hc₀_bounds
    · rw [Function.update_of_ne h] at hc
      exact hχ.1 e he c hc
  · intro e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
    by_cases h1 : e₁ = e₀
    · subst h1
      simp only [Function.update_self, Option.some.injEq] at hc₁
      subst hc₁
      rw [Function.update_of_ne (Ne.symm hne)] at hc₂
      rw [hends, Sym2.mem_iff] at hw₁
      rcases hw₁ with rfl | rfl
      · exact (mem_miss.mp hu).2 e₂ he₂ hw₂ hc₂
      · exact (mem_miss.mp hv).2 e₂ he₂ hw₂ hc₂
    · by_cases h2 : e₂ = e₀
      · subst h2
        simp only [Function.update_self, Option.some.injEq] at hc₂
        subst hc₂
        rw [Function.update_of_ne h1] at hc₁
        rw [hends, Sym2.mem_iff] at hw₂
        rcases hw₂ with rfl | rfl
        · exact (mem_miss.mp hu).2 e₁ he₁ hw₁ hc₁
        · exact (mem_miss.mp hv).2 e₁ he₁ hw₁ hc₁
      · rw [Function.update_of_ne h1] at hc₁
        rw [Function.update_of_ne h2] at hc₂
        exact hχ.2 e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂

theorem miss_update_of_not_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {e₀ : E} {x : V} (hx : x ∉ G.ends e₀) (val : Option ℕ) :
    G.miss κ (Function.update χ e₀ val) x = G.miss κ χ x := by
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun hxe => ?_
  have hne : e ≠ e₀ := fun h => hx (h ▸ hxe)
  rw [Function.update_of_ne hne]

/-! ### Bridges to `IsMultiEdgeColoring` and `IsEdgeColoring` -/

/-- Bridge to `IsMultiEdgeColoring` (`Vizing/Statement/Multigraph.lean`): a full `κ`-edge coloring
of `ofEdgeList es hloop` corresponds directly to a `κ`-edge coloring of the multigraph `es`. -/
theorem isMultiEdgeColoring_of_isFullColoring {n κ : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {χ : Fin es.length → Option ℕ}
    (hfull : (ofEdgeList es hloop).IsFullColoring κ χ) :
    IsMultiEdgeColoring es κ (fun i => (χ i).getD 0) ∧
      ∀ i, χ i = some ((χ i).getD 0) := by
  have hsome : ∀ i, χ i = some ((χ i).getD 0) := by
    intro i
    rcases Option.eq_none_or_eq_some (χ i) with h | ⟨c, h⟩
    · exact absurd h (hfull.2 i (Finset.mem_univ i))
    · simp [h]
  refine ⟨⟨?_, ?_⟩, hsome⟩
  · intro i
    exact hfull.1.1 i (Finset.mem_univ i) ((χ i).getD 0) (hsome i)
  · intro i j hij hadj heq
    dsimp only at heq
    exact hfull.1.2 i (Finset.mem_univ i) j (Finset.mem_univ j) hij hadj
      ((χ i).getD 0) (hsome i) (by rw [heq]; exact hsome j)

theorem isFullColoring_of_isMultiEdgeColoring {n κ : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {χ : Fin es.length → ℕ}
    (hcol : IsMultiEdgeColoring es κ χ) :
    (ofEdgeList es hloop).IsFullColoring κ (fun i => some (χ i)) := by
  refine ⟨⟨?_, ?_⟩, fun _ _ => Option.some_ne_none _⟩
  · intro i _ c hc
    simp only [Option.some.injEq] at hc
    subst hc
    exact hcol.1 i
  · intro i _ j _ hij hadj c hc₁ hc₂
    simp only [Option.some.injEq] at hc₁ hc₂
    exact hcol.2 i j hij hadj (hc₁.trans hc₂.symm)

/-- Bridge to `IsEdgeColoring` (`Vizing/Statement/Graph.lean`): a full `κ`-edge coloring of
`ofSimpleGraph G es hes` yields a `κ`-edge coloring `χ_s : Sym2 (Fin n) → ℕ` of `G` agreeing with
`χ` on every edge of `es`. -/
theorem exists_isEdgeColoring_of_isFullColoring {n κ : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} {hes : IsEdgeList G es} {χ : Fin es.length → Option ℕ}
    (hfull : (ofSimpleGraph G es hes).IsFullColoring κ χ) :
    ∃ χ_s : Sym2 (Fin n) → ℕ, IsEdgeColoring G κ χ_s ∧
      ∀ i : Fin es.length, χ i = some (χ_s s((es.get i).1, (es.get i).2)) := by
  classical
  let χ_s : Sym2 (Fin n) → ℕ := fun e =>
    if h : ∃ i : Fin es.length, s((es.get i).1, (es.get i).2) = e then
      (χ h.choose).getD 0
    else 0
  have hagree : ∀ i : Fin es.length, χ_s s((es.get i).1, (es.get i).2) = (χ i).getD 0 := by
    intro i
    have hex : ∃ j : Fin es.length, s((es.get j).1, (es.get j).2) = s((es.get i).1, (es.get i).2) :=
      ⟨i, rfl⟩
    simp only [χ_s, hex, ↓reduceDIte]
    have huniq := isSimple_ofSimpleGraph hes hex.choose (Finset.mem_univ _) i (Finset.mem_univ _)
      hex.choose_spec
    rw [huniq]
  obtain ⟨hmulti, hsome⟩ := isMultiEdgeColoring_of_isFullColoring hfull
  refine ⟨χ_s, ⟨?_, ?_⟩, fun i => by rw [hagree i]; exact hsome i⟩
  · intro e he
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp ((hes.2 e).mp he)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    rw [← hpe, hagree i]
    exact hmulti.1 i
  · intro e₁ he₁ e₂ he₂ hne hadj
    obtain ⟨p₁, hp₁, hpe₁⟩ := List.mem_map.mp ((hes.2 e₁).mp he₁)
    obtain ⟨i₁, rfl⟩ := List.mem_iff_get.mp hp₁
    obtain ⟨p₂, hp₂, hpe₂⟩ := List.mem_map.mp ((hes.2 e₂).mp he₂)
    obtain ⟨i₂, rfl⟩ := List.mem_iff_get.mp hp₂
    have hi : i₁ ≠ i₂ := fun h => hne (by rw [← hpe₁, ← hpe₂, h])
    rw [← hpe₁, ← hpe₂, hagree i₁, hagree i₂]
    exact hmulti.2 i₁ i₂ hi (by rwa [hpe₁, hpe₂])

theorem isFullColoring_of_isEdgeColoring {n κ : ℕ} {G : SimpleGraph (Fin n)}
    {es : List (Fin n × Fin n)} {hes : IsEdgeList G es} {χ_s : Sym2 (Fin n) → ℕ}
    (hcol : IsEdgeColoring G κ χ_s) :
    (ofSimpleGraph G es hes).IsFullColoring κ (fun i => some (χ_s s((es.get i).1, (es.get i).2))) := by
  refine isFullColoring_of_isMultiEdgeColoring ⟨?_, ?_⟩
  · intro i
    have hmem : s((es.get i).1, (es.get i).2) ∈ G.edgeSet :=
      (hes.2 _).mpr (List.mem_map.mpr ⟨es.get i, List.get_mem es i, rfl⟩)
    exact hcol.1 _ hmem
  · intro i j hij hadj
    have hmem₁ : s((es.get i).1, (es.get i).2) ∈ G.edgeSet :=
      (hes.2 _).mpr (List.mem_map.mpr ⟨es.get i, List.get_mem es i, rfl⟩)
    have hmem₂ : s((es.get j).1, (es.get j).2) ∈ G.edgeSet :=
      (hes.2 _).mpr (List.mem_map.mpr ⟨es.get j, List.get_mem es j, rfl⟩)
    have hne : s((es.get i).1, (es.get i).2) ≠ s((es.get j).1, (es.get j).2) := fun h =>
      hij (isSimple_ofSimpleGraph hes i (Finset.mem_univ i) j (Finset.mem_univ j) h)
    exact hcol.2 _ hmem₁ _ hmem₂ hne hadj

end EdgeGraph

end Vizing
