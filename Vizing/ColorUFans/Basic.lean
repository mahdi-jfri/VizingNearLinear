module

public import Mathlib.Data.Finset.Card
public import Vizing.Bipartite.Basic
public import Vizing.Coloring.UComponent
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Shared foundations for `Color-U-Fans` (Section 8)

This file collects the definitions and elementary lemmas shared by the models and proofs of
Section 8 (`color-ufans.tex`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon
and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* Separable collections of u-fans `IsSeparableUFans` (bridged directly to `EdgeGraph.IsSeparable`
  from `Vizing/Coloring/UComponent.lean`), with basic size bounds (`2 * U.card ≤ G.edges.card`,
  `U.Nonempty → 2 ≤ G.maxDeg`), insertion/deletion lemmas, and vertex sets (`ufanVertices`).
* Color classes and counts (`colorClass`, `colorCount`), the two least common colors
  `IsTwoLeastCommon` (existence and the bound `κ * (m_α + m_β) ≤ 2 * m`), and monotonicity of
  `colorCount` under flipping maximal alternating paths.
* Disjointness and persistence lemmas for maximal alternating paths: color-disjoint flips,
  vertex-disjointness of distinct maximal `{α, β}`-paths, and endpoint symmetry
  (`maxAltPathEnd_eq_iff`).
* The color-orientation swap `primeColorPair` of Algorithm 7 (lines 44–47) and its disjointness
  properties (`{α', γ} ∩ {β', δ} = ∅`).
* The invariant `IsPrimedDisjoint` for the set `Φ ⊆ U` of vertex-disjoint `{α, β}`-primed u-fans.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Separable collections of u-fans -/

/-- Embed a finite set of u-fans into `Finset (UComponent V E)` via `UComponent.fan`. -/
def asUComponents [DecidableEq V] [DecidableEq E] (U : Finset (UFan V E)) :
    Finset (UComponent V E) :=
  U.image UComponent.fan

/-- A finite set `U` of u-fans is *separable* with respect to `χ` (Definition 5.3 restricted to
u-fans, used throughout Section 8) if its image under `UComponent.fan` satisfies `IsSeparable`. -/
def IsSeparableUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UFan V E)) : Prop :=
  G.IsSeparable κ χ (asUComponents U)

/-- The set of all vertices covered by a collection `Φ` of u-fans. -/
def ufanVertices [DecidableEq V] (Φ : Finset (UFan V E)) : Finset V :=
  Φ.biUnion UFan.vertices

/-- The set of all u-fans in `U` damaged with respect to a new coloring `χ'`. -/
def damagedUFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ' : E → Option ℕ) (U : Finset (UFan V E)) : Finset (UFan V E) :=
  U.filter fun f => ¬ G.IsUFan κ χ' f

/-- `Φ ⊆ U` consists of pairwise vertex-disjoint `{α, β}`-primed u-fans (Lemma 8.3). -/
def IsPrimedDisjoint [DecidableEq V] [DecidableEq E] (α β : ℕ)
    (U Φ : Finset (UFan V E)) : Prop :=
  Φ ⊆ U ∧
  (∀ f ∈ Φ, f.IsPrimed α β) ∧
  (∀ f₁ ∈ Φ, ∀ f₂ ∈ Φ, f₁ ≠ f₂ → Disjoint f₁.vertices f₂.vertices)

theorem ufan_injective : Function.Injective (UComponent.fan (V := V) (E := E)) := by
  intro f₁ f₂ h
  injection h

@[simp]
theorem mem_asUComponents [DecidableEq V] [DecidableEq E] {U : Finset (UFan V E)}
    {f : UFan V E} : UComponent.fan f ∈ asUComponents U ↔ f ∈ U := by
  simp [asUComponents]

theorem card_asUComponents [DecidableEq V] [DecidableEq E] (U : Finset (UFan V E)) :
    (asUComponents U).card = U.card :=
  Finset.card_image_of_injective U ufan_injective

theorem mem_ufanVertices [DecidableEq V] {Φ : Finset (UFan V E)} {x : V} :
    x ∈ ufanVertices Φ ↔ ∃ f ∈ Φ, x ∈ f.vertices := by
  simp [ufanVertices]

theorem IsSeparableUFans.isUFan [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {f : UFan V E} (hf : f ∈ U) : G.IsUFan κ χ f :=
  hU.1 (UComponent.fan f) (mem_asUComponents.mpr hf)

theorem IsSeparableUFans.disjoint_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {f₁ f₂ : UFan V E} (hf₁ : f₁ ∈ U) (hf₂ : f₂ ∈ U) (hne : f₁ ≠ f₂) :
    Disjoint f₁.edges f₂.edges :=
  hU.2.1 (.fan f₁) (mem_asUComponents.mpr hf₁) (.fan f₂) (mem_asUComponents.mpr hf₂)
    (fun h => hne (ufan_injective h))

theorem IsSeparableUFans.eq_of_colorAt [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {x : V} {f₁ f₂ : UFan V E} (hf₁ : f₁ ∈ U) (hf₂ : f₂ ∈ U) {c : ℕ}
    (hc₁ : f₁.colorAt x = some c) (hc₂ : f₂.colorAt x = some c) : f₁ = f₂ :=
  ufan_injective (hU.2.2 x (.fan f₁) (mem_asUComponents.mpr hf₁)
    (.fan f₂) (mem_asUComponents.mpr hf₂) c hc₁ hc₂)

theorem IsSeparableUFans.subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U₁ U₂ : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U₂)
    (hsub : U₁ ⊆ U₂) : G.IsSeparableUFans κ χ U₁ :=
  IsSeparable.subset hU (Finset.image_subset_image hsub)

theorem IsSeparableUFans.of_fields [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hval : ∀ f ∈ U, G.IsUFan κ χ f)
    (hdisj : ∀ f₁ ∈ U, ∀ f₂ ∈ U, f₁ ≠ f₂ → Disjoint f₁.edges f₂.edges)
    (hcol : ∀ x, ∀ f₁ ∈ U, ∀ f₂ ∈ U, ∀ c,
      f₁.colorAt x = some c → f₂.colorAt x = some c → f₁ = f₂) :
    G.IsSeparableUFans κ χ U := by
  refine ⟨?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hg
    exact hval f hf
  · intro g₁ hg₁ g₂ hg₂ hne
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    exact hdisj f₁ hf₁ f₂ hf₂ (fun h => hne (by rw [h]))
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    obtain ⟨f₁, hf₁, rfl⟩ := Finset.mem_image.mp hg₁
    obtain ⟨f₂, hf₂, rfl⟩ := Finset.mem_image.mp hg₂
    rw [hcol x f₁ hf₁ f₂ hf₂ c hc₁ hc₂]

theorem IsSeparableUFans.insert [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {f : UFan V E} (hf : G.IsUFan κ χ f)
    (hdisj : ∀ g ∈ U, g ≠ f → Disjoint f.edges g.edges)
    (hcol : ∀ x c, f.colorAt x = some c → ∀ g ∈ U, g ≠ f → g.colorAt x ≠ some c) :
    G.IsSeparableUFans κ χ (insert f U) := by
  refine IsSeparableUFans.of_fields ?_ ?_ ?_
  · intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hgU
    · exact hf
    · exact hU.isUFan hgU
  · intro g₁ hg₁ g₂ hg₂ hne
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁U <;>
    rcases Finset.mem_insert.mp hg₂ with rfl | hg₂U
    · exact absurd rfl hne
    · exact hdisj g₂ hg₂U hne.symm
    · exact (hdisj g₁ hg₁U hne).symm
    · exact hU.disjoint_edges hg₁U hg₂U hne
  · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
    rcases Finset.mem_insert.mp hg₁ with rfl | hg₁U <;>
    rcases Finset.mem_insert.mp hg₂ with rfl | hg₂U
    · rfl
    · by_contra hne
      exact hcol x c hc₁ g₂ hg₂U (Ne.symm hne) hc₂
    · by_contra hne
      exact hcol x c hc₂ g₁ hg₁U hne hc₁
    · exact hU.eq_of_colorAt hg₁U hg₂U hc₁ hc₂

theorem IsUFan.edge₁_ne_edge₂ [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) : f.edge₁ ≠ f.edge₂ := by
  intro heq
  have h1 := hf.2.2.2.2.2.1
  have h2 := hf.2.2.2.2.2.2.2.2.1
  rw [heq] at h1
  have hs := h1.symm.trans h2
  exact hf.2.2.1 (Sym2.congr_right.mp hs)

theorem IsUFan.card_edges [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) : f.edges.card = 2 := by
  simp [UFan.edges, hf.edge₁_ne_edge₂]

theorem IsUFan.card_vertices [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) : f.vertices.card = 3 := by
  simp [UFan.vertices, hf.1, hf.2.1, hf.2.2.1]

theorem IsUFan.edges_subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) : f.edges ⊆ G.edges := by
  intro e he
  simp only [UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl
  · exact hf.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.1

theorem IsUFan.colorAt_center [DecidableEq V] (f : UFan V E) :
    f.colorAt f.center = some f.alpha := by
  simp [UFan.colorAt]

theorem IsUFan.colorAt_leaf₁ [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) :
    f.colorAt f.leaf₁ = some f.beta := by
  simp [UFan.colorAt, hf.1.symm]

theorem IsUFan.colorAt_leaf₂ [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) :
    f.colorAt f.leaf₂ = some f.beta := by
  simp [UFan.colorAt, hf.2.1.symm]

theorem IsUFan.colorAt_some_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) {x : V} {c : ℕ} :
    f.colorAt x = some c ↔
      (x = f.center ∧ c = f.alpha) ∨ ((x = f.leaf₁ ∨ x = f.leaf₂) ∧ c = f.beta) := by
  unfold UFan.colorAt
  by_cases h1 : x = f.center
  · subst h1
    simp [hf.1, hf.2.1, eq_comm]
  · by_cases h2 : x = f.leaf₁ ∨ x = f.leaf₂
    · simp [h1, h2, eq_comm]
    · simp [h1, h2]

theorem IsUFan.mem_vertices_of_colorAt [DecidableEq V] {f : UFan V E} {x : V} {c : ℕ}
    (hc : f.colorAt x = some c) : x ∈ f.vertices := by
  unfold UFan.colorAt at hc
  split_ifs at hc with h1 h2
  · subst h1; simp [UFan.vertices]
  · rcases h2 with rfl | rfl <;> simp [UFan.vertices]

theorem IsUFan.two_le_deg_center [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {f : UFan V E} (hf : G.IsUFan κ χ f) : 2 ≤ G.deg f.center := by
  classical
  have hsub : ({f.edge₁, f.edge₂} : Finset E) ⊆ G.incident f.center := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rw [mem_incident]
    rcases he with rfl | rfl
    · exact ⟨hf.2.2.2.2.1, by rw [hf.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _⟩
    · exact ⟨hf.2.2.2.2.2.2.2.1, by rw [hf.2.2.2.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _⟩
  have hcard : ({f.edge₁, f.edge₂} : Finset E).card = 2 := by
    simp [hf.edge₁_ne_edge₂]
  rw [deg]
  calc 2 = ({f.edge₁, f.edge₂} : Finset E).card := hcard.symm
    _ ≤ (G.incident f.center).card := Finset.card_le_card hsub

/-- Every separable collection `U` of u-fans satisfies `2 * |U| ≤ |E(G)|` (Section 8). -/
theorem IsSeparableUFans.two_mul_card_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U) :
    2 * U.card ≤ G.edges.card := by
  have hbi : (U.biUnion UFan.edges).card = ∑ f ∈ U, f.edges.card :=
    Finset.card_biUnion fun f₁ hf₁ f₂ hf₂ hne => hU.disjoint_edges hf₁ hf₂ hne
  have hsum : ∑ f ∈ U, f.edges.card = 2 * U.card := by
    rw [Finset.sum_congr rfl fun f hf => (hU.isUFan hf).card_edges, Finset.sum_const, smul_eq_mul,
      Nat.mul_comm]
  have hsub : U.biUnion UFan.edges ⊆ G.edges := by
    intro e he
    obtain ⟨f, hf, hef⟩ := Finset.mem_biUnion.mp he
    exact (hU.isUFan hf).edges_subset hef
  rw [← hsum, ← hbi]
  exact Finset.card_le_card hsub

/-- If `G` admits a non-empty separable collection of u-fans, then `G.maxDeg ≥ 2`
(in particular, no u-fan can exist when `Δ ≤ 1`). -/
theorem IsSeparableUFans.two_le_maxDeg [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UFan V E)}
    (hU : G.IsSeparableUFans κ χ U) (hne : U.Nonempty) : 2 ≤ G.maxDeg := by
  obtain ⟨f, hf⟩ := hne
  exact le_trans (hU.isUFan hf).two_le_deg_center (G.deg_le_maxDeg f.center)

theorem card_damagedUFans_eq [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ' : E → Option ℕ} (U : Finset (UFan V E)) :
    (G.damagedUFans κ χ' U).card = (G.damagedSet κ χ' (asUComponents U)).card := by
  rw [← Finset.card_image_of_injective (G.damagedUFans κ χ' U) ufan_injective]
  congr 1
  ext g
  simp only [Finset.mem_image, damagedUFans, damagedSet, asUComponents, Finset.mem_filter,
    IsDamaged]
  constructor
  · rintro ⟨f, ⟨hfU, hnot⟩, rfl⟩
    exact ⟨⟨f, hfU, rfl⟩, hnot⟩
  · rintro ⟨⟨f, hfU, rfl⟩, hnot⟩
    exact ⟨f, ⟨hfU, hnot⟩, rfl⟩

/-- **Lemma 5.4** specialized to `Finset (UFan V E)`: flipping a maximal alternating path damages
at most `2` u-fans in a separable collection `U`. -/
theorem IsSeparableUFans.card_damaged_flipPath_le_two [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) :
    (G.damagedUFans κ (flipPath χ α β P) U).card ≤ 2 := by
  rw [card_damagedUFans_eq]
  exact lemma_5_4 hχ hU hα hβ hP

theorem card_ufanVertices_le [DecidableEq V] (Φ : Finset (UFan V E)) :
    (ufanVertices Φ).card ≤ 3 * Φ.card := by
  calc (ufanVertices Φ).card
      ≤ ∑ f ∈ Φ, f.vertices.card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ Φ, 3 := Finset.sum_le_sum fun f _ => by
        unfold UFan.vertices
        calc ({f.center, f.leaf₁, f.leaf₂} : Finset V).card
            ≤ ({f.leaf₁, f.leaf₂} : Finset V).card + 1 := Finset.card_insert_le _ _
          _ ≤ ({f.leaf₂} : Finset V).card + 1 + 1 := by
              have := Finset.card_insert_le f.leaf₁ ({f.leaf₂} : Finset V); omega
          _ = 3 := by simp
    _ = 3 * Φ.card := by simp [Nat.mul_comm]

/-! ### Two least common colors (reusing `colorClass`, `colorCount`, `IsTwoLeastCommon` from `Vizing.Bipartite.Basic`) -/

/-- Whenever `κ ≥ 2`, two least common colors `α, β ∈ [κ]` always exist. -/
theorem exists_isTwoLeastCommon (G : EdgeGraph V E) {κ : ℕ} (hκ : 2 ≤ κ) (χ : E → Option ℕ) :
    ∃ α β, G.IsTwoLeastCommon κ χ α β :=
  G.exists_twoLeastCommon hκ χ

/-- Canonical choice of two least common colors in `[κ]`. -/
noncomputable def twoLeastCommon (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) : ℕ × ℕ := by
  classical
  exact if h : ∃ α β, G.IsTwoLeastCommon κ χ α β then (h.choose, h.choose_spec.choose) else (1, 2)

theorem twoLeastCommon_spec (G : EdgeGraph V E) {κ : ℕ} (hκ : 2 ≤ κ) (χ : E → Option ℕ) :
    G.IsTwoLeastCommon κ χ (G.twoLeastCommon κ χ).1 (G.twoLeastCommon κ χ).2 := by
  have hex := G.exists_isTwoLeastCommon hκ χ
  simp only [twoLeastCommon, hex, ↓reduceDIte]
  exact hex.choose_spec.choose_spec

/-- If `α, β` are the two least common colors in `[κ]`, then
`κ * (m_α + m_β) ≤ 2 * |E(G)|` (initial bound of Claim 8.1). -/
theorem IsTwoLeastCommon.mul_add_le {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {α β : ℕ}
    (hlc : G.IsTwoLeastCommon κ χ α β) :
    κ * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card :=
  hlc.mul_sum_le

/-! ### Alternating path helpers: color counts, color-disjoint flips, and symmetry -/
/-! ### Algorithm 7 color orientation (lines 44–47) -/

/-- The oriented color pair `(α', β')` of Algorithm 7 (`Prime-U-Fans`, lines 44–47):
starts as `(α, β)` and swaps to `(β, α)` if `γ = β ∨ δ = α`. -/
def primeColorPair (α β γ δ : ℕ) : ℕ × ℕ :=
  if γ = β ∨ δ = α then (β, α) else (α, β)

theorem primeColorPair_cases (α β γ δ : ℕ) :
    ((primeColorPair α β γ δ).1 = α ∧ (primeColorPair α β γ δ).2 = β) ∨
    ((primeColorPair α β γ δ).1 = β ∧ (primeColorPair α β γ δ).2 = α) := by
  unfold primeColorPair
  split_ifs
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

theorem primeColorPair_ne {α β : ℕ} (hαβ : α ≠ β) (γ δ : ℕ) :
    (primeColorPair α β γ δ).1 ≠ (primeColorPair α β γ δ).2 := by
  rcases primeColorPair_cases α β γ δ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact hαβ
  · exact hαβ.symm

/-- Algorithm 7 lines 44–47 ensure `γ ≠ β'` and `δ ≠ α'`, so no `{α, β}`-alternating path is
ever considered and `{α', γ} ∩ {β', δ} = ∅` whenever `α ≠ β` and `γ ≠ δ`. -/
theorem primeColorPair_disjoint {α β γ δ : ℕ} (hαβ : α ≠ β) (hγδ : γ ≠ δ) :
    γ ≠ (primeColorPair α β γ δ).2 ∧
    δ ≠ (primeColorPair α β γ δ).1 ∧
    (primeColorPair α β γ δ).1 ≠ (primeColorPair α β γ δ).2 ∧
    (primeColorPair α β γ δ).1 ≠ δ ∧
    γ ≠ (primeColorPair α β γ δ).2 := by
  unfold primeColorPair
  split_ifs with h
  · rcases h with rfl | rfl
    · refine ⟨hαβ.symm, hγδ.symm, hαβ.symm, hγδ, hαβ.symm⟩
    · refine ⟨hγδ, hαβ, hαβ.symm, hαβ.symm, hγδ⟩
  · push Not at h
    exact ⟨h.1, h.2, hαβ, h.2.symm, h.1⟩

/-- If `γ ≠ α'` then `γ ∉ {α, β}`, and if `δ ≠ β'` then `δ ∉ {α, β}` (used in Claim 8.1 and
Claim 8.6). -/
theorem primeColorPair_not_mem_of_ne {α β γ δ : ℕ} (hαβ : α ≠ β) (hγδ : γ ≠ δ) :
    (γ ≠ (primeColorPair α β γ δ).1 → γ ≠ α ∧ γ ≠ β) ∧
    (δ ≠ (primeColorPair α β γ δ).2 → δ ≠ α ∧ δ ≠ β) := by
  have hd := primeColorPair_disjoint hαβ hγδ
  rcases primeColorPair_cases α β γ δ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hd ⊢
  · exact ⟨fun h => ⟨h, hd.1⟩, fun h => ⟨hd.2.1, h⟩⟩
  · exact ⟨fun h => ⟨hd.1, h⟩, fun h => ⟨h, hd.2.1⟩⟩

end EdgeGraph

end Vizing
