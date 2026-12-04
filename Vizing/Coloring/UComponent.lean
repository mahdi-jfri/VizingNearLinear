module

public import Mathlib.Data.Finset.Card
public import Vizing.Coloring.Flip

/-!
# U-fans, u-edges, separable collections, damage, and queries (Section 5)

This file formalizes Sections 5.1 and 5.2 (`prelim.tex`, lines 95–201) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3), in a form shared by both simple
graphs and multigraphs (Appendix A: "We define a separable collection of u-components `U` in a
multigraph in the exact same way as simple graphs"):

* **Definition 5.1 (`UFan`, `IsUFan`, `UFan.colorAt`)** and **Activating u-fans**
  (`IsUFan.at_most_one_path_ends_at_center`, `activateUFan`, `activateUFan_extends`).
* **Definition 5.2 (`UEdge`, `IsUEdge`, `UEdge.colorAt`)** and **u-components (`UComponent`)**.
* **Definition 5.3 (`IsSeparable`, `assignedColors` `C_U(x)`)** and **damaged u-components**
  (`IsDamaged`, `damagedSet`, `isDamaged_iff_of_valid`).
* **`lemma_5_4`** (Lemma 5.4: flipping a maximal alternating path damages at most 2 u-components
  in a separable collection).
* **`claim_5_5`** (Claim 5.5: `miss_χ(x) \ C_U(x)` is non-empty for every `x`, plus the Section 9
  strengthening `(miss_χ(x) ∩ [deg(x) + 1]) \ C_U(x)` is non-empty).
* Mathematical specifications of the Section 5.2 queries (`IsInsertResult`, `IsDeleteResult`,
  `IsFindComponentResult`, `IsMissingColorResult`, `IsInitializeResult`).
* Simple-graph agreement lemmas (`IsUFan.eq_of_isSimple`, `IsUEdge.eq_of_isSimple`).
-/

@[expose] public section

namespace Vizing

/-! ### Definition 5.1 (u-fan) and Definition 5.2 (u-edge) -/

/-- A u-fan tuple `f = (u, v, w, α, β)` (Definition 5.1, Section 5), carrying the identities of
the two uncolored edges `edge₁` (between `center` and `leaf₁`) and `edge₂` (between `center` and
`leaf₂`) so that the same structure serves both simple graphs and multigraphs (Appendix A). -/
structure UFan (V E : Type*) where
  center : V
  leaf₁ : V
  leaf₂ : V
  edge₁ : E
  edge₂ : E
  alpha : ℕ
  beta : ℕ
  deriving DecidableEq

/-- A u-edge tuple `e = (u, v, α)` (Definition 5.2, Section 5), carrying the edge identity `edge`
between `center` and `leaf` so that distinct parallel uncolored edges give distinct u-edges in
multigraphs (Appendix A). -/
structure UEdge (V E : Type*) where
  center : V
  leaf : V
  edge : E
  color : ℕ
  deriving DecidableEq

/-- A *u-component* `g` is either a u-fan or a u-edge (Section 5.1). -/
inductive UComponent (V E : Type*) where
  | fan (f : UFan V E)
  | edge (e : UEdge V E)
  deriving DecidableEq

namespace UFan

variable {V E : Type*}

/-- The available color `c_f(x)` that a u-fan `f = (u, v, w, α, β)` assigns to vertex `x`
(Section 5.1): `c_f(u) = α`, `c_f(v) = β`, `c_f(w) = β`, and `none` (`⊥`) outside `{u, v, w}`. -/
def colorAt [DecidableEq V] (f : UFan V E) (x : V) : Option ℕ :=
  if x = f.center then some f.alpha
  else if x = f.leaf₁ ∨ x = f.leaf₂ then some f.beta
  else none

/-- The two edges `{edge₁, edge₂}` of a u-fan `f`. -/
def edges [DecidableEq E] (f : UFan V E) : Finset E :=
  {f.edge₁, f.edge₂}

/-- The three vertices `{u, v, w}` of a u-fan `f`. -/
def vertices [DecidableEq V] (f : UFan V E) : Finset V :=
  {f.center, f.leaf₁, f.leaf₂}

/-- A u-fan `f` is *`{α, β}`-primed* if its two colors are `{α, β}` (Sections 5.1 and 8). -/
def IsPrimed (f : UFan V E) (α β : ℕ) : Prop :=
  (f.alpha = α ∧ f.beta = β) ∨ (f.alpha = β ∧ f.beta = α)

end UFan

namespace UEdge

variable {V E : Type*}

/-- The color `c_e(x)` that a u-edge `e = (u, v, α)` assigns to vertex `x` (Section 5.1):
`c_e(u) = α` and `c_e(x) = ⊥` (`none`) for `x ≠ u` (in particular `c_e(v) = ⊥`). -/
def colorAt [DecidableEq V] (e : UEdge V E) (x : V) : Option ℕ :=
  if x = e.center then some e.color else none

/-- The singleton edge set `{e.edge}` of a u-edge `e`. -/
def edges (e : UEdge V E) : Finset E :=
  {e.edge}

/-- The two vertices `{u, v}` of a u-edge `e`. -/
def vertices [DecidableEq V] (e : UEdge V E) : Finset V :=
  {e.center, e.leaf}

/-- A u-edge `e` is *`α`-primed* if its active color is `α` (Section 5.1). -/
def IsPrimed (e : UEdge V E) (α : ℕ) : Prop :=
  e.color = α

end UEdge

namespace UComponent

variable {V E : Type*}

/-- The color `c_g(x)` assigned by a u-component `g` to vertex `x` (`none` for `⊥`). -/
def colorAt [DecidableEq V] : UComponent V E → V → Option ℕ
  | .fan f, x => f.colorAt x
  | .edge e, x => e.colorAt x

/-- The set of edges of a u-component `g`. -/
def edges [DecidableEq E] : UComponent V E → Finset E
  | .fan f => f.edges
  | .edge e => e.edges

/-- The set of vertices of a u-component `g`. -/
def vertices [DecidableEq V] : UComponent V E → Finset V
  | .fan f => f.vertices
  | .edge e => e.vertices

end UComponent

/-- The set `C_U(x) := { c_g(x) | g ∈ U, x ∈ g }` of colors assigned to vertex `x` by the
u-components in `U` (Definition 5.3, Section 5.1). Only actual colors (`some c`, not `⊥`) are
included. -/
def assignedColors {V E : Type*} [DecidableEq V] (U : Finset (UComponent V E)) (x : V) :
    Finset ℕ :=
  U.biUnion fun g => (g.colorAt x).toFinset

theorem mem_assignedColors {V E : Type*} [DecidableEq V] {U : Finset (UComponent V E)}
    {x : V} {c : ℕ} : c ∈ assignedColors U x ↔ ∃ g ∈ U, g.colorAt x = some c := by
  simp [assignedColors]

namespace EdgeGraph

variable {V E : Type*}

/-- **Definition 5.1 (u-fan, Section 5.1).**
A u-fan `f = (u, v, w, α, β)` with respect to `χ` has distinct vertices `u, v, w` and distinct
colors `α ≠ β` such that:
1. `(u, v)` (`f.edge₁`) and `(u, w)` (`f.edge₂`) are uncolored edges of `G`.
2. `α ∈ miss_χ(u)` and `β ∈ miss_χ(v) ∩ miss_χ(w)`. -/
def IsUFan [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (f : UFan V E) : Prop :=
  f.center ≠ f.leaf₁ ∧ f.center ≠ f.leaf₂ ∧ f.leaf₁ ≠ f.leaf₂ ∧
  f.alpha ≠ f.beta ∧
  f.edge₁ ∈ G.edges ∧ G.ends f.edge₁ = s(f.center, f.leaf₁) ∧ χ f.edge₁ = none ∧
  f.edge₂ ∈ G.edges ∧ G.ends f.edge₂ = s(f.center, f.leaf₂) ∧ χ f.edge₂ = none ∧
  f.alpha ∈ G.miss κ χ f.center ∧ f.beta ∈ G.miss κ χ f.leaf₁ ∧ f.beta ∈ G.miss κ χ f.leaf₂

/-- **Definition 5.2 (u-edge, Section 5.1).**
A u-edge `e = (u, v, α)` with respect to `χ` consists of an uncolored edge `(u, v)` (`e.edge`)
of `G` and a color `α ∈ miss_χ(u)`. -/
def IsUEdge [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (e : UEdge V E) : Prop :=
  e.edge ∈ G.edges ∧ G.ends e.edge = s(e.center, e.leaf) ∧ χ e.edge = none ∧
  e.color ∈ G.miss κ χ e.center

/-- Validity of a u-component `g` with respect to `χ` (Section 5.1). -/
def IsUComponent [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) :
    UComponent V E → Prop
  | .fan f => G.IsUFan κ χ f
  | .edge e => G.IsUEdge κ χ e

instance instDecidableIsUFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (f : UFan V E) : Decidable (G.IsUFan κ χ f) := by
  unfold IsUFan; infer_instance

instance instDecidableIsUEdge [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (e : UEdge V E) : Decidable (G.IsUEdge κ χ e) := by
  unfold IsUEdge; infer_instance

instance instDecidableIsUComponent [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (g : UComponent V E) : Decidable (G.IsUComponent κ χ g) := by
  cases g with
  | fan f => exact instDecidableIsUFan G κ χ f
  | edge e => exact instDecidableIsUEdge G κ χ e

/-- **Definition 5.3 (Separable Collection, Section 5.1).**
A collection `U` of valid u-components with respect to `χ` is *separable* if:
1. All u-components in `U` are pairwise edge-disjoint.
2. For each `x ∈ V`, the colors in the multi-set `C_U(x) = {c_g(x) | g ∈ U, x ∈ g}` are distinct
   (i.e. distinct u-components in `U` cannot assign the same color `some c` to `x`). -/
def IsSeparable [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) : Prop :=
  (∀ g ∈ U, G.IsUComponent κ χ g) ∧
  (∀ g₁ ∈ U, ∀ g₂ ∈ U, g₁ ≠ g₂ → Disjoint g₁.edges g₂.edges) ∧
  (∀ x : V, ∀ g₁ ∈ U, ∀ g₂ ∈ U, ∀ c : ℕ,
    g₁.colorAt x = some c → g₂.colorAt x = some c → g₁ = g₂)

/-- **Damaged u-component** (Section 5.1): a u-component `g` is *damaged* with respect to a new
coloring `χ'` if it is no longer a valid u-component with respect to `χ'`. -/
def IsDamaged [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ' : E → Option ℕ)
    (g : UComponent V E) : Prop :=
  ¬ G.IsUComponent κ χ' g

instance instDecidableIsDamaged [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ' : E → Option ℕ) (g : UComponent V E) : Decidable (G.IsDamaged κ χ' g) :=
  inferInstanceAs (Decidable (¬ G.IsUComponent κ χ' g))

/-- The set of u-components in `U` that are damaged under the new coloring `χ'`. -/
def damagedSet [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ) (χ' : E → Option ℕ)
    (U : Finset (UComponent V E)) : Finset (UComponent V E) :=
  U.filter (G.IsDamaged κ χ')

/-! ### Simple-graph agreement lemmas for u-fans and u-edges -/

theorem IsUFan.eq_of_isSimple [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ} {f₁ f₂ : UFan V E}
    (hf₁ : G.IsUFan κ χ f₁) (hf₂ : G.IsUFan κ χ f₂)
    (hc : f₁.center = f₂.center) (hl₁ : f₁.leaf₁ = f₂.leaf₁) (hl₂ : f₁.leaf₂ = f₂.leaf₂)
    (hα : f₁.alpha = f₂.alpha) (hβ : f₁.beta = f₂.beta) : f₁ = f₂ := by
  have he₁ : f₁.edge₁ = f₂.edge₁ :=
    hsimp _ hf₁.2.2.2.2.1 _ hf₂.2.2.2.2.1 (by rw [hf₁.2.2.2.2.2.1, hf₂.2.2.2.2.2.1, hc, hl₁])
  have he₂ : f₁.edge₂ = f₂.edge₂ :=
    hsimp _ hf₁.2.2.2.2.2.2.2.1 _ hf₂.2.2.2.2.2.2.2.1
      (by rw [hf₁.2.2.2.2.2.2.2.2.1, hf₂.2.2.2.2.2.2.2.2.1, hc, hl₂])
  cases f₁; cases f₂
  simp only at hc hl₁ hl₂ hα hβ he₁ he₂
  subst hc; subst hl₁; subst hl₂; subst hα; subst hβ; subst he₁; subst he₂; rfl

theorem IsUEdge.eq_of_isSimple [DecidableEq V] {G : EdgeGraph V E} (hsimp : G.IsSimple)
    {κ : ℕ} {χ : E → Option ℕ} {e₁ e₂ : UEdge V E}
    (he₁ : G.IsUEdge κ χ e₁) (he₂ : G.IsUEdge κ χ e₂)
    (hc : e₁.center = e₂.center) (hl : e₁.leaf = e₂.leaf) (hcol : e₁.color = e₂.color) :
    e₁ = e₂ := by
  have hedge : e₁.edge = e₂.edge :=
    hsimp _ he₁.1 _ he₂.1 (by rw [he₁.2.1, he₂.2.1, hc, hl])
  cases e₁; cases e₂
  simp only at hc hl hcol hedge
  subst hc; subst hl; subst hcol; subst hedge; rfl

/-! ### Activating u-fans (Section 5.1, "Activating U-Fans") -/

/-- **Key property of u-fans** (Section 5.1, "Activating U-Fans"):
for an `{α, β}`-primed u-fan `f = (u, v, w, α, β)`, at most one of the maximal
`{α, β}`-alternating paths starting at `v` or `w` ends at the center `u`. -/
theorem IsUFan.at_most_one_path_ends_at_center [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {f : UFan V E} (hf : G.IsUFan κ χ f) :
    G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center ∨
    G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₂ ≠ f.center := by
  by_contra hboth
  push Not at hboth
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hP₁ := maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1)
  have hP₂ := maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.2)
  rw [hboth.1] at hP₁
  rw [hboth.2] at hP₂
  have huniq := IsMaxAltPathFrom.unique hχ hP₁.reverse hP₂.reverse
  exact hf.2.2.1 huniq.2

/-- **Activating a u-fan `f = (u, v, w, α, β)`** (Section 5.1):
choose a leaf (`v` or `w`) whose maximal `{α, β}`-alternating path does not end at `u`, flip that
path, and assign color `α` to the corresponding uncolored edge `(u, v)` or `(u, w)`. -/
noncomputable def activateUFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (f : UFan V E) : E → Option ℕ :=
  if G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center then
    let P := G.maxAltPath κ χ f.alpha f.beta f.leaf₁
    Function.update (flipPath χ f.alpha f.beta P) f.edge₁ (some f.alpha)
  else
    let P := G.maxAltPath κ χ f.alpha f.beta f.leaf₂
    Function.update (flipPath χ f.alpha f.beta P) f.edge₂ (some f.alpha)

/-- Activating a u-fan `f` extends `χ` to one of the two uncolored edges of `f` (Section 5.1). -/
theorem activateUFan_extends [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {f : UFan V E} (hf : G.IsUFan κ χ f) :
    (G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center ∧
      G.ExtendsToEdge κ χ (G.activateUFan κ χ f) f.edge₁) ∨
    (G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ = f.center ∧
      G.ExtendsToEdge κ χ (G.activateUFan κ χ f) f.edge₂) := by
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hbranch : ∀ {v : V} {e : E}, v ≠ f.center → e ∈ G.edges → G.ends e = s(f.center, v) →
      f.beta ∈ G.miss κ χ v → G.maxAltPathEnd κ χ f.alpha f.beta v ≠ f.center →
      G.ExtendsToEdge κ χ
        (Function.update (flipPath χ f.alpha f.beta (G.maxAltPath κ χ f.alpha f.beta v)) e (some f.alpha))
        e := by
    intro v e hvne he hends hβv hend_ne
    have hP := maxAltPath_spec hχ hα_Icc hβ_Icc (Or.inr hβv)
    have hχ₁ := hP.flipPath_isPartialColoring hχ hα_Icc hβ_Icc
    have hα_u : f.alpha ∈ G.miss κ (flipPath χ f.alpha f.beta (G.maxAltPath κ χ f.alpha f.beta v)) f.center := by
      rw [hP.miss_flipPath_of_ne hvne.symm hend_ne.symm]
      exact hf.2.2.2.2.2.2.2.2.2.2.1
    have hα_v : f.alpha ∈ G.miss κ (flipPath χ f.alpha f.beta (G.maxAltPath κ χ f.alpha f.beta v)) v :=
      hP.miss_flipPath_start_mem_left hχ hα_Icc hβv
    refine ⟨hχ₁.update_some he hends hα_u hα_v, ?_, ?_⟩
    · intro e' he'; rw [Finset.mem_singleton] at he'; subst he'; simp
    · intro e' _ hne
      by_cases h : e' = e
      · subst h; simp
      · rw [Function.update_of_ne h, ne_eq, flipPath_eq_none_iff]; exact hne
  by_cases h1 : G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center
  · left
    refine ⟨h1, ?_⟩
    have hact : G.activateUFan κ χ f =
        Function.update (flipPath χ f.alpha f.beta (G.maxAltPath κ χ f.alpha f.beta f.leaf₁))
          f.edge₁ (some f.alpha) := by
      dsimp only [activateUFan]
      exact ite_eq_left_iff.mpr fun h => absurd h1 h
    rw [hact]
    exact hbranch hf.1.symm hf.2.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.2.2.2.1 h1
  · right
    have h1eq : G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ = f.center := not_not.mp h1
    have h2 : G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₂ ≠ f.center :=
      (hf.at_most_one_path_ends_at_center hχ).resolve_left h1
    refine ⟨h1eq, ?_⟩
    have hact : G.activateUFan κ χ f =
        Function.update (flipPath χ f.alpha f.beta (G.maxAltPath κ χ f.alpha f.beta f.leaf₂))
          f.edge₂ (some f.alpha) := by
      dsimp only [activateUFan]
      exact ite_eq_right_iff.mpr fun h => absurd h h1
    rw [hact]
    exact hbranch hf.2.1.symm hf.2.2.2.2.2.2.2.1 hf.2.2.2.2.2.2.2.2.1
      hf.2.2.2.2.2.2.2.2.2.2.2.2 h2

/-! ### Basic properties of separable collections and damaged u-components -/

theorem IsSeparable.empty [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) : G.IsSeparable κ χ ∅ :=
  ⟨fun _ h => absurd h (Finset.notMem_empty _),
   fun _ h => absurd h (Finset.notMem_empty _),
   fun _ _ h => absurd h (Finset.notMem_empty _)⟩

theorem IsSeparable.subset [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U₁ U₂ : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U₂) (hsub : U₁ ⊆ U₂) : G.IsSeparable κ χ U₁ :=
  ⟨fun g hg => hU.1 g (hsub hg),
   fun g₁ hg₁ g₂ hg₂ => hU.2.1 g₁ (hsub hg₁) g₂ (hsub hg₂),
   fun x g₁ hg₁ g₂ hg₂ => hU.2.2 x g₁ (hsub hg₁) g₂ (hsub hg₂)⟩

theorem IsSeparable.sdiff_damagedSet [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) : G.IsSeparable κ χ' (U \ G.damagedSet κ χ' U) := by
  refine ⟨?_, fun g₁ hg₁ g₂ hg₂ => hU.2.1 g₁ (Finset.sdiff_subset hg₁) g₂ (Finset.sdiff_subset hg₂),
    fun x g₁ hg₁ g₂ hg₂ => hU.2.2 x g₁ (Finset.sdiff_subset hg₁) g₂ (Finset.sdiff_subset hg₂)⟩
  intro g hg
  rw [Finset.mem_sdiff, damagedSet, Finset.mem_filter] at hg
  by_contra hnot
  exact hg.2 ⟨hg.1, hnot⟩

/-- Two-reason characterization of damage (Section 5.1, "Damaged U-Components"):
if `g` was a valid u-component under `χ`, then `g` is damaged under `χ'` if and only if
(1) one of the uncolored edges in `g` is now colored under `χ'`, or
(2) some vertex `x ∈ g` has `c_g(x) ∉ miss_{χ'}(x)`. -/
theorem isDamaged_iff_of_valid [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ χ' : E → Option ℕ} {g : UComponent V E} (hg : G.IsUComponent κ χ g) :
    G.IsDamaged κ χ' g ↔
      (∃ e ∈ g.edges, χ' e ≠ none) ∨
      (∃ x c, g.colorAt x = some c ∧ c ∉ G.miss κ χ' x) := by
  cases g with
  | fan f =>
    obtain ⟨huv, huw, hvw, hαβ, he₁, hends₁, _, he₂, hends₂, _, _, _, _⟩ := hg
    simp only [IsDamaged, IsUComponent, IsUFan, UComponent.edges, UFan.edges, UComponent.colorAt,
      UFan.colorAt]
    constructor
    · intro hnot
      by_cases h1 : χ' f.edge₁ ≠ none
      · exact Or.inl ⟨f.edge₁, by simp, h1⟩
      · by_cases h2 : χ' f.edge₂ ≠ none
        · exact Or.inl ⟨f.edge₂, by simp, h2⟩
        · push Not at h1 h2
          right
          by_cases ha : f.alpha ∉ G.miss κ χ' f.center
          · exact ⟨f.center, f.alpha, by simp, ha⟩
          · by_cases hb1 : f.beta ∉ G.miss κ χ' f.leaf₁
            · exact ⟨f.leaf₁, f.beta, by simp [huv.symm], hb1⟩
            · by_cases hb2 : f.beta ∉ G.miss κ χ' f.leaf₂
              · exact ⟨f.leaf₂, f.beta, by simp [huw.symm], hb2⟩
              · push Not at ha hb1 hb2
                exact absurd ⟨huv, huw, hvw, hαβ, he₁, hends₁, h1, he₂, hends₂, h2, ha, hb1, hb2⟩ hnot
    · rintro (⟨e, he, hne⟩ | ⟨x, c, hcx, hnot⟩) hval
      · simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl
        · exact hne hval.2.2.2.2.2.2.1
        · exact hne hval.2.2.2.2.2.2.2.2.2.1
      · split_ifs at hcx with hx1 hx2
        · subst hx1; simp only [Option.some.injEq] at hcx; subst hcx
          exact hnot hval.2.2.2.2.2.2.2.2.2.2.1
        · simp only [Option.some.injEq] at hcx; subst hcx
          rcases hx2 with rfl | rfl
          · exact hnot hval.2.2.2.2.2.2.2.2.2.2.2.1
          · exact hnot hval.2.2.2.2.2.2.2.2.2.2.2.2
  | edge e =>
    obtain ⟨he, hends, _, _⟩ := hg
    simp only [IsDamaged, IsUComponent, IsUEdge, UComponent.edges, UEdge.edges, UComponent.colorAt,
      UEdge.colorAt]
    constructor
    · intro hnot
      by_cases h1 : χ' e.edge ≠ none
      · exact Or.inl ⟨e.edge, by simp, h1⟩
      · push Not at h1
        right
        by_cases hc : e.color ∉ G.miss κ χ' e.center
        · exact ⟨e.center, e.color, by simp, hc⟩
        · push Not at hc
          exact absurd ⟨he, hends, h1, hc⟩ hnot
    · rintro (⟨e', he', hne⟩ | ⟨x, c, hcx, hnot⟩) hval
      · simp only [Finset.mem_singleton] at he'; subst he'
        exact hne hval.2.2.1
      · split_ifs at hcx with hx
        · subst hx; simp only [Option.some.injEq] at hcx; subst hcx
          exact hnot hval.2.2.2

/-- Every color assigned by a valid u-component `g` at vertex `x` is in `miss_χ(x)`. -/
theorem IsUComponent.colorAt_mem_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {g : UComponent V E} (hg : G.IsUComponent κ χ g)
    {x : V} {c : ℕ} (hc : g.colorAt x = some c) : c ∈ G.miss κ χ x := by
  cases g with
  | fan f =>
    simp only [UComponent.colorAt, UFan.colorAt] at hc
    split_ifs at hc with h1 h2
    · subst h1; simp only [Option.some.injEq] at hc; subst hc; exact hg.2.2.2.2.2.2.2.2.2.2.1
    · simp only [Option.some.injEq] at hc; subst hc
      rcases h2 with rfl | rfl
      · exact hg.2.2.2.2.2.2.2.2.2.2.2.1
      · exact hg.2.2.2.2.2.2.2.2.2.2.2.2
  | edge e =>
    simp only [UComponent.colorAt, UEdge.colorAt] at hc
    split_ifs at hc with h1
    · subst h1; simp only [Option.some.injEq] at hc; subst hc; exact hg.2.2.2

/-- Every valid u-component `g` with `g.colorAt x = some c` contains an uncolored edge incident
to `x` (used in Claim 5.5). -/
theorem IsUComponent.exists_uncolored_incident_of_colorAt [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {g : UComponent V E}
    (hg : G.IsUComponent κ χ g) {x : V} {c : ℕ} (hc : g.colorAt x = some c) :
    ∃ e ∈ g.edges, e ∈ G.uncoloredIncident χ x := by
  cases g with
  | fan f =>
    simp only [UComponent.colorAt, UFan.colorAt] at hc
    split_ifs at hc with h1 h2
    · subst h1
      refine ⟨f.edge₁, by simp [UComponent.edges, UFan.edges], ?_⟩
      exact mem_uncoloredIncident.mpr ⟨hg.2.2.2.2.1,
        by rw [hg.2.2.2.2.2.1]; exact Sym2.mem_mk_left _ _, hg.2.2.2.2.2.2.1⟩
    · rcases h2 with rfl | rfl
      · refine ⟨f.edge₁, by simp [UComponent.edges, UFan.edges], ?_⟩
        exact mem_uncoloredIncident.mpr ⟨hg.2.2.2.2.1,
          by rw [hg.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _, hg.2.2.2.2.2.2.1⟩
      · refine ⟨f.edge₂, by simp [UComponent.edges, UFan.edges], ?_⟩
        exact mem_uncoloredIncident.mpr ⟨hg.2.2.2.2.2.2.2.1,
          by rw [hg.2.2.2.2.2.2.2.2.1]; exact Sym2.mem_mk_right _ _, hg.2.2.2.2.2.2.2.2.2.1⟩
  | edge e =>
    simp only [UComponent.colorAt, UEdge.colorAt] at hc
    split_ifs at hc with h1
    · subst h1
      refine ⟨e.edge, by simp [UComponent.edges, UEdge.edges], ?_⟩
      exact mem_uncoloredIncident.mpr ⟨hg.1,
        by rw [hg.2.1]; exact Sym2.mem_mk_left _ _, hg.2.2.1⟩

/-! ### Lemma 5.4 (Flipping a maximal alternating path damages at most 2 u-components) -/

/-- **Lemma 5.4** (Section 5.1, `lem:low damage flips`):
Let `χ` be a partial `κ`-edge coloring of `G`, `U` a separable collection, and `P` a maximal
`{α, β}`-alternating path in `χ` with endpoints `x` and `y`. Then flipping `P` damages at most
`2` u-components in `U` (at most one at `x` and at most one at `y`). -/
theorem lemma_5_4 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P) :
    (G.damagedSet κ (flipPath χ α β P) U).card ≤ 2 := by
  let χ' := flipPath χ α β P
  let Dx := U.filter fun g => ∃ c, g.colorAt x = some c ∧ c ∉ G.miss κ χ' x
  let Dy := U.filter fun g => ∃ c, g.colorAt y = some c ∧ c ∉ G.miss κ χ' y
  have hsub : G.damagedSet κ χ' U ⊆ Dx ∪ Dy := by
    intro g hg
    rw [damagedSet, Finset.mem_filter] at hg
    have hval := hU.1 g hg.1
    rw [isDamaged_iff_of_valid hval] at hg
    rcases hg.2 with ⟨e, he, hne⟩ | ⟨z, c, hcz, hnot⟩
    · -- No uncolored edge becomes colored when flipping `P`!
      have he_none : χ e = none := by
        cases g with
        | fan f =>
          simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at he
          rcases he with rfl | rfl
          · exact hval.2.2.2.2.2.2.1
          · exact hval.2.2.2.2.2.2.2.2.2.1
        | edge e₀ =>
          simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at he
          subst he; exact hval.2.2.1
      exact absurd ((flipPath_eq_none_iff χ α β P e).mpr he_none) hne
    · have hc_miss : c ∈ G.miss κ χ z := hval.colorAt_mem_miss hcz
      obtain ⟨_, hz, _⟩ := hP.mem_sdiff_miss_flipPath hχ hα hβ hc_miss hnot
      rw [Finset.mem_union]
      rcases hz with rfl | rfl
      · exact Or.inl (Finset.mem_filter.mpr ⟨hg.1, c, hcz, hnot⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨hg.1, c, hcz, hnot⟩)
  have hcard_end : ∀ z, (U.filter fun g => ∃ c, g.colorAt z = some c ∧ c ∉ G.miss κ χ' z).card ≤ 1 := by
    intro z
    rw [Finset.card_le_one]
    intro g₁ hg₁ g₂ hg₂
    rw [Finset.mem_filter] at hg₁ hg₂
    obtain ⟨c₁, hc₁, hnot₁⟩ := hg₁.2
    obtain ⟨c₂, hc₂, hnot₂⟩ := hg₂.2
    have hm₁ := (hU.1 g₁ hg₁.1).colorAt_mem_miss hc₁
    have hm₂ := (hU.1 g₂ hg₂.1).colorAt_mem_miss hc₂
    have hceq : c₁ = c₂ := hP.eq_of_removed_miss_flipPath hχ hα hβ hm₁ hnot₁ hm₂ hnot₂
    exact hU.2.2 z g₁ hg₁.1 g₂ hg₂.1 c₁ hc₁ (hceq ▸ hc₂)
  calc (G.damagedSet κ χ' U).card
      ≤ (Dx ∪ Dy).card := Finset.card_le_card hsub
    _ ≤ Dx.card + Dy.card := Finset.card_union_le Dx Dy
    _ ≤ 1 + 1 := Nat.add_le_add (hcard_end x) (hcard_end y)
    _ = 2 := rfl

/-! ### Claim 5.5 (`miss_χ(x) \ C_U(x)` is non-empty) -/

/-- For a separable collection `U`, the number of colors `|C_U(x)|` assigned at `x` is at most
the number `d` of uncolored edges incident to `x` (proof of Claim 5.5). -/
theorem card_assignedColors_le_uncoloredIncident [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) (x : V) :
    (assignedColors U x).card ≤ (G.uncoloredIncident χ x).card := by
  classical
  rcases (assignedColors U x).eq_empty_or_nonempty with hemp | ⟨c₀, hc₀⟩
  · simp [hemp]
  have hex : ∀ c ∈ assignedColors U x,
      ∃ e ∈ G.uncoloredIncident χ x, ∃ g ∈ U, g.colorAt x = some c ∧ e ∈ g.edges := by
    intro c hc
    obtain ⟨g, hgU, hgc⟩ := mem_assignedColors.mp hc
    obtain ⟨e, heg, heu⟩ := (hU.1 g hgU).exists_uncolored_incident_of_colorAt hgc
    exact ⟨e, heu, g, hgU, hgc, heg⟩
  let e₀ : E := (hex c₀ hc₀).choose
  let φ : ℕ → E := fun c => if hc : c ∈ assignedColors U x then (hex c hc).choose else e₀
  refine Finset.card_le_card_of_injOn φ ?_ ?_
  · intro c hc
    simp only [Finset.mem_coe] at hc ⊢
    simp only [φ, hc, ↓reduceDIte]
    exact (hex c hc).choose_spec.1
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe] at hc₁ hc₂
    simp only [φ, hc₁, hc₂, ↓reduceDIte] at heq
    obtain ⟨_, g₁, hg₁U, hg₁c, he₁g⟩ := (hex c₁ hc₁).choose_spec
    obtain ⟨_, g₂, hg₂U, hg₂c, he₂g⟩ := (hex c₂ hc₂).choose_spec
    have hg_eq : g₁ = g₂ := by
      by_contra hne
      have hdisj := hU.2.1 g₁ hg₁U g₂ hg₂U hne
      exact Finset.disjoint_left.mp hdisj he₁g (heq ▸ he₂g)
    subst hg_eq
    rw [hg₁c] at hg₂c
    exact Option.some.inj hg₂c

/-- **Claim 5.5** (Section 5.2, `claim:missing color`):
For any partial `κ`-edge coloring `χ` with `deg(x) + 1 ≤ κ` (in particular `κ = Δ + 1`) and any
separable collection `U`, the set `miss_χ(x) \ C_U(x)` is non-empty. -/
theorem claim_5_5 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {x : V} (hκ : G.deg x + 1 ≤ κ) :
    (G.miss κ χ x \ assignedColors U x).Nonempty := by
  have h1 := card_assignedColors_le_uncoloredIncident hU x
  have h2 := card_uncoloredIncident_lt_card_miss hχ hκ
  have hlt : (assignedColors U x).card < (G.miss κ χ x).card := by omega
  exact Finset.sdiff_nonempty.mpr fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hlt

/-- Section 9 strengthening of Claim 5.5: the set `(miss_χ(x) ∩ [deg(x) + 1]) \ C_U(x)`
(`overline{C}_U(x)` in Section 9) is also non-empty whenever `deg(x) + 1 ≤ κ`. -/
theorem claim_5_5_inter_deg_succ [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    (hU : G.IsSeparable κ χ U) {x : V} (hκ : G.deg x + 1 ≤ κ) :
    ((G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + 1)) \ assignedColors U x).Nonempty := by
  have h1 := card_assignedColors_le_uncoloredIncident hU x
  have h2 := card_uncoloredIncident_lt_card_miss_inter_deg_succ hχ hκ
  have hlt : (assignedColors U x).card < (G.miss κ χ x ∩ Finset.Icc 1 (G.deg x + 1)).card := by
    omega
  exact Finset.sdiff_nonempty.mpr fun hsub =>
    not_lt_of_ge (Finset.card_le_card hsub) hlt

/-! ### Mathematical specifications of Section 5.2 data-structure queries -/

/-- Specification of `Insert_U(g)` (Section 5.2): adds `g` to `U` if `U ∪ {g}` is separable,
and returns `none` (`fail`) otherwise. -/
def IsInsertResult [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UComponent V E)) (g : UComponent V E)
    (res : Option (Finset (UComponent V E))) : Prop :=
  (G.IsSeparable κ χ (insert g U) → res = some (insert g U)) ∧
  (¬ G.IsSeparable κ χ (insert g U) → res = none)

/-- Specification of `Delete_U(g)` (Section 5.2): removes `g` from `U` if `g ∈ U`,
and returns `none` (`fail`) otherwise. -/
def IsDeleteResult [DecidableEq V] [DecidableEq E] (U : Finset (UComponent V E))
    (g : UComponent V E) (res : Option (Finset (UComponent V E))) : Prop :=
  (g ∈ U → res = some (U.erase g)) ∧
  (g ∉ U → res = none)

/-- Specification of `Find-Component_U(x, c)` (Section 5.2): returns the unique u-component
`g ∈ U` with `c_g(x) = c` if one exists, and `none` (`fail`) otherwise. -/
def IsFindComponentResult [DecidableEq V] (U : Finset (UComponent V E)) (x : V) (c : ℕ)
    (res : Option (UComponent V E)) : Prop :=
  (∀ g, res = some g → g ∈ U ∧ g.colorAt x = some c) ∧
  (res = none → ∀ g ∈ U, g.colorAt x ≠ some c)

/-- Specification of `Missing-Color_U(x)` (Section 5.2): returns an arbitrary color from
`miss_χ(x) \ C_U(x)`. -/
def IsMissingColorResult [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (U : Finset (UComponent V E)) (x : V) (c : ℕ) : Prop :=
  c ∈ G.miss κ χ x \ assignedColors U x

/-- Specification of `Initialize(G, χ)` (Section 5.2): initializes an empty separable
collection `U = ∅`. -/
def IsInitializeResult (U : Finset (UComponent V E)) : Prop :=
  U = ∅

/-- Pure mathematical model of `Find-Component_U(x, c)`. -/
noncomputable def findComponent [DecidableEq V] (U : Finset (UComponent V E)) (x : V) (c : ℕ) :
    Option (UComponent V E) := by
  classical
  exact if h : ∃ g ∈ U, g.colorAt x = some c then some h.choose else none

theorem findComponent_spec [DecidableEq V] (U : Finset (UComponent V E)) (x : V) (c : ℕ) :
    IsFindComponentResult U x c (findComponent U x c) := by
  classical
  refine ⟨?_, ?_⟩
  · intro g hg
    by_cases hex : ∃ g' ∈ U, g'.colorAt x = some c
    · simp only [findComponent, hex, ↓reduceDIte, Option.some.injEq] at hg
      subst hg
      exact hex.choose_spec
    · simp only [findComponent, hex, ↓reduceDIte] at hg
      simp at hg
  · intro hnone g hgU hgc
    have hex : ∃ g' ∈ U, g'.colorAt x = some c := ⟨g, hgU, hgc⟩
    simp only [findComponent, hex, ↓reduceDIte] at hnone
    simp at hnone

/-- For a separable collection `U`, the result of `Find-Component_U(x, c)` is uniquely
determined. -/
theorem IsFindComponentResult.unique [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {x : V} {c : ℕ} {r₁ r₂ : Option (UComponent V E)}
    (h₁ : IsFindComponentResult U x c r₁) (h₂ : IsFindComponentResult U x c r₂) : r₁ = r₂ := by
  rcases Option.eq_none_or_eq_some r₁ with hr₁ | ⟨g₁, hr₁⟩
  · rcases Option.eq_none_or_eq_some r₂ with hr₂ | ⟨g₂, hr₂⟩
    · exact hr₁.trans hr₂.symm
    · obtain ⟨hg₂U, hg₂c⟩ := h₂.1 g₂ hr₂
      exact absurd hg₂c (h₁.2 hr₁ g₂ hg₂U)
  · rcases Option.eq_none_or_eq_some r₂ with hr₂ | ⟨g₂, hr₂⟩
    · obtain ⟨hg₁U, hg₁c⟩ := h₁.1 g₁ hr₁
      exact absurd hg₁c (h₂.2 hr₂ g₁ hg₁U)
    · obtain ⟨hg₁U, hg₁c⟩ := h₁.1 g₁ hr₁
      obtain ⟨hg₂U, hg₂c⟩ := h₂.1 g₂ hr₂
      rw [hr₁, hr₂, hU.2.2 x g₁ hg₁U g₂ hg₂U c hg₁c hg₂c]

theorem IsFindComponentResult.eq_some_of_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {U : Finset (UComponent V E)} (hU : G.IsSeparable κ χ U)
    {x : V} {c : ℕ} {r : Option (UComponent V E)} (hr : IsFindComponentResult U x c r)
    {g : UComponent V E} (hgU : g ∈ U) (hgc : g.colorAt x = some c) : r = some g := by
  rcases Option.eq_none_or_eq_some r with hnone | ⟨g', hsome⟩
  · exact absurd hgc (hr.2 hnone g hgU)
  · obtain ⟨hg'U, hg'c⟩ := hr.1 g' hsome
    rw [hsome, hU.2.2 x g' hg'U g hgU c hg'c hgc]

end EdgeGraph

end Vizing
