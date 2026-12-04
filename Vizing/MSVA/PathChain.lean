module

public import Vizing.Coloring.Flip
public import Vizing.MSVA.Chain

/-!
# Path chains, bicolored subgraphs, and hopeful / successful edges

This file formalizes Section 2.2 (`prelim.tex`) of A. Dhawan, *Edge-Coloring Algorithms for
Bounded Degree Multigraphs* (arXiv:2307.06579v3) and Section 3.2 of A. Bernshteyn and A. Dhawan,
*Fast algorithms for Vizing's theorem on bounded degree graphs* (arXiv:2303.05408v5):

* Path chains (`IsPathChain`), internal edges `EInt(P)` (`internalEdges`), and internal vertices
  `VInt(P)` (`internalVerts`) — Definitions 2.2 and 2.3 of [Dhawan24].
* Bicolored degrees `deg(x; φ, αβ)` (`bicolorDeg`), `(φ, αβ)`-reachability (`BicolorRelated`),
  and hopeful / successful edges (`IsHopefulEdge`, `IsSuccessfulEdge`) — Definition 2.4 of
  [Dhawan24].
* Maximal path chains `P(e; φ, αβ)` (`maxPathChain`) built on `EdgeGraph.maxAltPath`, and
  palette-update helpers for single-edge coloring / uncoloring.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Path chains and internal edges / vertices -/

/-- **Definition 2.2 of [Dhawan24] / Definition 3.2 of [BernshteynD23] (Path chains)**:
a chain `P = (e₀, …, eₖ₋₁)` with start vertex `x₀` and end vertex `xₖ` such that `e₀` has
endpoints `{x₀, x₁}` and `(e₁, …, eₖ₋₁)` is a simple path from `x₁` to `xₖ` in `G`. -/
def IsPathChain (G : EdgeGraph V E) (x₀ x_end : V) (P : List E) : Prop :=
  ∃ hC : IsChain G P, ∃ x₁ : V,
    G.ends (chainStart P hC.nonempty) = s(x₀, x₁) ∧ G.IsPathFrom x₁ x_end P.tail

/-- **Definition 2.3 of [Dhawan24] / Definition 3.3 of [BernshteynD23] (Internal edges `EInt(P)`)**:
all edges of `P` distinct from `Start(P)` and `End(P)`. -/
def internalEdges [DecidableEq E] (P : List E) : Finset E :=
  P.tail.dropLast.toFinset

/-- **Definition 2.3 of [Dhawan24] / Definition 3.3 of [BernshteynD23] (Internal vertices `VInt(P)`)**:
all vertices of `P` not incident to `Start(P)` or `End(P)`. -/
def internalVerts [DecidableEq V] (G : EdgeGraph V E) (P : List E) : Finset V :=
  match P with
  | [] => ∅
  | e₀ :: rest =>
    (chainVerts G (e₀ :: rest)).filter fun v =>
      v ∉ G.ends e₀ ∧ v ∉ G.ends ((e₀ :: rest).getLast (List.cons_ne_nil e₀ rest))

theorem mem_internalEdges_iff [DecidableEq E] {P : List E} (hnodup : P.Nodup) (hne : P ≠ [])
    {e : E} :
    e ∈ internalEdges P ↔ e ∈ P ∧ e ≠ chainStart P hne ∧ e ≠ chainEnd P hne := by
  cases P with
  | nil => exact absurd rfl hne
  | cons a t =>
    simp only [internalEdges, List.tail_cons, List.mem_toFinset, chainStart, List.head_cons]
    have ⟨ha_not, ht_nodup⟩ := List.nodup_cons.mp hnodup
    cases t with
    | nil =>
      simp only [List.dropLast_nil, List.not_mem_nil, false_iff, not_and]
      intro he hne_a
      exact absurd (List.mem_singleton.mp he) hne_a
    | cons b rest =>
      have htne : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlast : chainEnd (a :: b :: rest) hne = (b :: rest).getLast htne := by
        simp [chainEnd]
      rw [hlast]
      constructor
      · intro hmem
        have hmem_t : e ∈ b :: rest := List.dropLast_subset _ hmem
        have hne_a : e ≠ a := fun h => ha_not (h ▸ hmem_t)
        have hne_last : e ≠ (b :: rest).getLast htne := by
          intro heq
          have hsplit := List.dropLast_append_getLast htne
          have hnd : ((b :: rest).dropLast ++ [(b :: rest).getLast htne]).Nodup :=
            hsplit.symm ▸ ht_nodup
          rw [List.nodup_append] at hnd
          exact hnd.2.2 e hmem _ (List.mem_singleton_self _) heq
        exact ⟨List.mem_cons_of_mem a hmem_t, hne_a, hne_last⟩
      · rintro ⟨hmem, hne_a, hne_last⟩
        have hmem_t : e ∈ b :: rest := (List.mem_cons.mp hmem).resolve_left hne_a
        have hsplit := List.dropLast_append_getLast htne
        rw [← hsplit, List.mem_append, List.mem_singleton] at hmem_t
        exact hmem_t.resolve_right hne_last

theorem mem_internalVerts_iff [DecidableEq V] {G : EdgeGraph V E} {P : List E} (hne : P ≠ [])
    {v : V} :
    v ∈ internalVerts G P ↔
      v ∈ chainVerts G P ∧ v ∉ G.ends (chainStart P hne) ∧ v ∉ G.ends (chainEnd P hne) := by
  cases P with
  | nil => exact absurd rfl hne
  | cons a t => simp [internalVerts, chainStart, chainEnd]

theorem internalEdges_subset [DecidableEq E] (P : List E) :
    internalEdges P ⊆ chainEdges P := by
  intro e he
  simp only [internalEdges, chainEdges, List.mem_toFinset] at he ⊢
  exact List.mem_of_mem_tail (List.dropLast_subset _ he)

/-! ### Bicolored subgraph, degrees, reachability, and hopeful / successful edges -/

/-- Edges incident to `x` colored `α` or `β` under `φ`. -/
def bicolorIncident [DecidableEq V] (G : EdgeGraph V E) (φ : E → Option ℕ) (α β : ℕ) (x : V) :
    Finset E :=
  (G.incident x).filter fun e => φ e = some α ∨ φ e = some β

/-- Degree `deg(x; φ, αβ)` of `x` in `G(φ, αβ)` (Section 2.2 of [Dhawan24]). -/
def bicolorDeg [DecidableEq V] (G : EdgeGraph V E) (φ : E → Option ℕ) (α β : ℕ) (x : V) : ℕ :=
  (bicolorIncident G φ α β x).card

theorem mem_bicolorIncident [DecidableEq V] {G : EdgeGraph V E} {φ : E → Option ℕ}
    {α β : ℕ} {x : V} {e : E} :
    e ∈ bicolorIncident G φ α β x ↔
      e ∈ G.edges ∧ x ∈ G.ends e ∧ (φ e = some α ∨ φ e = some β) := by
  simp [bicolorIncident, and_assoc]

theorem bicolorDeg_symm [DecidableEq V] (G : EdgeGraph V E) (φ : E → Option ℕ) (α β : ℕ) (x : V) :
    bicolorDeg G φ α β x = bicolorDeg G φ β α x := by
  simp only [bicolorDeg, bicolorIncident]
  congr 1; ext e; simp [or_comm]

theorem bicolorDeg_le_two [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) (α β : ℕ) (x : V) :
    bicolorDeg G φ α β x ≤ 2 := by
  classical
  have hsub : bicolorIncident G φ α β x ⊆
      ((G.incident x).filter fun e => φ e = some α) ∪
      ((G.incident x).filter fun e => φ e = some β) := by
    intro e he
    rw [mem_bicolorIncident] at he
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, EdgeGraph.mem_incident]
    rcases he.2.2 with hα | hβ
    · exact Or.inl ⟨⟨he.1, he.2.1⟩, hα⟩
    · exact Or.inr ⟨⟨he.1, he.2.1⟩, hβ⟩
  have h1 : ∀ c, ((G.incident x).filter fun e => φ e = some c).card ≤ 1 := by
    intro c
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    rw [Finset.mem_filter, EdgeGraph.mem_incident] at h1 h2
    exact hφ.eq_of_mem_ends_color h1.1.1 h2.1.1 h1.1.2 h2.1.2 h1.2 h2.2
  calc bicolorDeg G φ α β x
      ≤ (((G.incident x).filter fun e => φ e = some α) ∪
         ((G.incident x).filter fun e => φ e = some β)).card := Finset.card_le_card hsub
    _ ≤ ((G.incident x).filter fun e => φ e = some α).card +
        ((G.incident x).filter fun e => φ e = some β).card := Finset.card_union_le _ _
    _ ≤ 1 + 1 := Nat.add_le_add (h1 α) (h1 β)

/-- Exact count of `deg(x; φ, αβ)` in terms of `miss_φ(x)` when `α ≠ β` and `α, β ∈ [κ]`. -/
theorem bicolorDeg_eq_count_not_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hne : α ≠ β) (x : V) :
    bicolorDeg G φ α β x =
      (if α ∈ G.miss κ φ x then 0 else 1) + (if β ∈ G.miss κ φ x then 0 else 1) := by
  classical
  let Sα := (G.incident x).filter fun e => φ e = some α
  let Sβ := (G.incident x).filter fun e => φ e = some β
  have hunion : bicolorIncident G φ α β x = Sα ∪ Sβ := by
    ext e
    simp only [bicolorIncident, Sα, Sβ, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint Sα Sβ := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hne (Option.some.inj (h1.2.symm.trans h2.2))
  have hcard : ∀ c, c ∈ Finset.Icc 1 κ →
      ((G.incident x).filter fun e => φ e = some c).card =
        if c ∈ G.miss κ φ x then 0 else 1 := by
    intro c hc
    split_ifs with hm
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e he
      rw [EdgeGraph.mem_incident] at he
      exact (EdgeGraph.mem_miss.mp hm).2 e he.1 he.2
    · obtain ⟨e₀, he₀, hx₀, hc₀⟩ := EdgeGraph.exists_edge_of_not_mem_miss hc hm
      have hsing : (G.incident x).filter (fun e => φ e = some c) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, EdgeGraph.mem_incident, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨he, hxe⟩, hce⟩
          exact hφ.eq_of_mem_ends_color he he₀ hxe hx₀ hce hc₀
        · rintro rfl
          exact ⟨⟨he₀, hx₀⟩, hc₀⟩
      simp [hsing]
  rw [bicolorDeg, hunion, Finset.card_union_of_disjoint hdisj, hcard α hα, hcard β hβ]

theorem bicolorDeg_lt_two_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hne : α ≠ β) (x : V) :
    bicolorDeg G φ α β x < 2 ↔ α ∈ G.miss κ φ x ∨ β ∈ G.miss κ φ x := by
  rw [bicolorDeg_eq_count_not_miss hφ hα hβ hne x]
  by_cases h1 : α ∈ G.miss κ φ x <;> by_cases h2 : β ∈ G.miss κ φ x <;> simp [h1, h2]

theorem bicolorDeg_eq_one_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hne : α ≠ β) (x : V) :
    bicolorDeg G φ α β x = 1 ↔
      (α ∈ G.miss κ φ x ∧ β ∉ G.miss κ φ x) ∨ (α ∉ G.miss κ φ x ∧ β ∈ G.miss κ φ x) := by
  rw [bicolorDeg_eq_count_not_miss hφ hα hβ hne x]
  by_cases h1 : α ∈ G.miss κ φ x <;> by_cases h2 : β ∈ G.miss κ φ x <;> simp [h1, h2]

theorem bicolorDeg_eq_zero_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hne : α ≠ β) (x : V) :
    bicolorDeg G φ α β x = 0 ↔ α ∈ G.miss κ φ x ∧ β ∈ G.miss κ φ x := by
  rw [bicolorDeg_eq_count_not_miss hφ hα hβ hne x]
  by_cases h1 : α ∈ G.miss κ φ x <;> by_cases h2 : β ∈ G.miss κ φ x <;> simp [h1, h2]

theorem bicolorDeg_eq_of_miss_eq [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ₁ φ₂ : E → Option ℕ} (h₁ : G.IsPartialColoring κ φ₁) (h₂ : G.IsPartialColoring κ φ₂)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hne : α ≠ β) {x : V}
    (hmiss : G.miss κ φ₁ x = G.miss κ φ₂ x) :
    bicolorDeg G φ₁ α β x = bicolorDeg G φ₂ α β x := by
  rw [bicolorDeg_eq_count_not_miss h₁ hα hβ hne x,
    bicolorDeg_eq_count_not_miss h₂ hα hβ hne x, hmiss]

/-- Vertices `x` and `y` are **`(φ, αβ)`-related** (Section 2.2 of [Dhawan24]): reachable from
each other by an `{α, β}`-alternating path in `G` under `φ`. -/
def BicolorRelated (G : EdgeGraph V E) (φ : E → Option ℕ) (α β : ℕ) (x y : V) : Prop :=
  ∃ Q : List E, G.IsAltPathFrom φ α β x y Q

theorem BicolorRelated.refl (G : EdgeGraph V E) (φ : E → Option ℕ) (α β : ℕ) (x : V) :
    BicolorRelated G φ α β x x :=
  ⟨[], EdgeGraph.IsPathFrom.nil x, Or.inl (EdgeGraph.AltColors.nil φ α β)⟩

theorem BicolorRelated.symm {G : EdgeGraph V E} {φ : E → Option ℕ} {α β : ℕ} {x y : V}
    (h : BicolorRelated G φ α β x y) : BicolorRelated G φ α β y x := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q.reverse, hQ.reverse⟩

theorem BicolorRelated.symm_colors {G : EdgeGraph V E} {φ : E → Option ℕ} {α β : ℕ} {x y : V}
    (h : BicolorRelated G φ α β x y) : BicolorRelated G φ β α x y := by
  obtain ⟨Q, hQ⟩ := h
  exact ⟨Q, hQ.symm⟩

/-- If `x` and `y` are distinct vertices both missing at least one of `α, β`, then `x` and `y` are
`(φ, αβ)`-related if and only if `y` is the other endpoint of `maxAltPath G κ φ α β x`. -/
theorem bicolorRelated_iff_eq_maxAltPathEnd [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} (hxy : x ≠ y)
    (hx : α ∈ G.miss κ φ x ∨ β ∈ G.miss κ φ x)
    (hy : α ∈ G.miss κ φ y ∨ β ∈ G.miss κ φ y) :
    BicolorRelated G φ α β x y ↔ y = G.maxAltPathEnd κ φ α β x := by
  constructor
  · rintro ⟨Q, hQ⟩
    have hQne : Q ≠ [] := by
      intro hnil; subst hnil; exact hxy hQ.1.eq_of_nil
    have hmax : G.IsMaxAltPathFrom κ φ α β x y Q :=
      ⟨hQ, fun hnil => absurd hnil hQne, fun _ => ⟨hx, hy⟩⟩
    exact (G.maxAltPath_eq_of_isMaxAltPathFrom hφ hmax).2.symm
  · rintro rfl
    exact ⟨G.maxAltPath κ φ α β x, (G.maxAltPath_spec hφ hα hβ hx).1⟩

/-- **Definition 2.4 of [Dhawan24] / Definition 3.4 of [BernshteynD23] (Hopeful edge)**:
an uncolored edge `e ∈ E_G(x, y)` with `deg(x; φ, αβ) < 2` and `deg(y; φ, αβ) < 2`. -/
def IsHopefulEdge [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (α β : ℕ) (e : E) : Prop :=
  e ∈ G.edges ∧ φ e = none ∧ α ∈ Finset.Icc 1 κ ∧ β ∈ Finset.Icc 1 κ ∧
    ∀ u ∈ G.ends e, bicolorDeg G φ α β u < 2

/-- **Definition 2.4 of [Dhawan24] / Definition 3.4 of [BernshteynD23] (Successful edge)**:
a `(φ, αβ)`-hopeful edge whose endpoints are not `(φ, αβ)`-related. -/
def IsSuccessfulEdge [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (α β : ℕ) (e : E) : Prop :=
  IsHopefulEdge G κ φ α β e ∧
    ∀ u v, G.ends e = s(u, v) → ¬ BicolorRelated G φ α β u v

/-! ### Maximal path chain `P(e; φ, αβ)` and palette-update helpers -/

/-- **Maximal path chain `P(e; φ, αβ)`** (Section 2.2 of [Dhawan24]) oriented with
`vStart(P) = x` (`x ∈ G.ends e`, `y = otherEnd(e, x)`): prepends `e` to the maximal
`{α, β}`-alternating path starting at `y`. -/
noncomputable def maxPathChain [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (α β : ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) : List E :=
  e :: G.maxAltPath κ φ α β (G.otherEnd hx)

theorem altColors_getElem_eq_or {φ : E → Option ℕ} {α β : ℕ} {Q : List E}
    (h : EdgeGraph.AltColors φ α β Q) {i : ℕ} (hi : i < Q.length) :
    φ Q[i] = some α ∨ φ Q[i] = some β := by
  have := h i hi
  split_ifs at this
  · exact Or.inl this
  · exact Or.inr this

theorem walkVertices_head {G : EdgeGraph V E} {Q : List E} {vs : List V}
    (hw : G.WalkVertices Q vs) {y : V} (hh : vs.head? = some y) :
    vs[0]'(by rw [hw.1]; omega) = y := by
  cases vs with
  | nil => simp at hh
  | cons a t => simpa using hh

theorem walkVertices_last {G : EdgeGraph V E} {Q : List E} {vs : List V}
    (hw : G.WalkVertices Q vs) {z : V} (hl : vs.getLast? = some z) :
    vs[Q.length]'(by rw [hw.1]; omega) = z := by
  have hne : vs ≠ [] := by intro h; simp [h] at hl
  have h1 := List.getLast?_eq_some_getLast hne
  rw [hl] at h1
  have h2 := Option.some.inj h1.symm
  rw [List.getLast_eq_getElem] at h2
  convert h2 using 2; have := hw.1; omega

/-- `maxPathChain` is a valid path chain from `x` to `maxAltPathEnd ... y`. -/
theorem isPathChain_maxPathChain [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {α β : ℕ}
    (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx)) :
    IsPathChain G x (G.maxAltPathEnd κ φ α β (G.otherEnd hx))
      (maxPathChain G κ φ α β e hx) := by
  let y := G.otherEnd hx
  let Q := G.maxAltPath κ φ α β y
  let z := G.maxAltPathEnd κ φ α β y
  have hmax : G.IsMaxAltPathFrom κ φ α β y z Q :=
    G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have he_not_Q : e ∉ Q := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    rcases hmax.1.2 with h1 | h2
    · rcases altColors_getElem_eq_or h1 hi with hc | hc <;> rw [heq, hnone] at hc <;> simp at hc
    · rcases altColors_getElem_eq_or h2 hi with hc | hc <;> rw [heq, hnone] at hc <;> simp at hc
  have hChain : IsChain G (e :: Q) := by
    obtain ⟨vs, hw, hh, _, hnodup⟩ := hmax.1.1
    have hvl := hw.1
    refine ⟨List.cons_ne_nil e Q, List.nodup_cons.mpr ⟨he_not_Q, hmax.1.1.nodup⟩, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | hmem
      · exact he
      · exact hmax.1.1.edges_mem hmem
    · intro i hi
      cases i with
      | zero =>
        have hQpos : 0 < Q.length := by simp only [List.length_cons] at hi; omega
        have hQne : Q ≠ [] := List.ne_nil_of_length_pos hQpos
        have halt := (hmax.symm.first_altColors_of_miss hβy hQne).1
        have hQ0_col : φ Q[0] = some α := by simpa using halt 0 hQpos
        have hQ0_spec := hw.2 0 hQpos
        have hv0 : vs[0]'(by omega) = y := walkVertices_head hw hh
        have hy_Q0 : y ∈ G.ends Q[0] := by rw [hQ0_spec.2, hv0]; exact Sym2.mem_mk_left _ _
        have hx_not_Q0 : x ∉ G.ends Q[0] := fun hxQ0 =>
          (EdgeGraph.mem_miss.mp hαx).2 Q[0] hQ0_spec.1 hxQ0 hQ0_col
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        rw [shareOneEnd_iff_exists_and_ends_ne he]
        refine ⟨⟨y, G.otherEnd_mem hx, hy_Q0⟩, ?_⟩
        intro heq
        exact hx_not_Q0 (heq ▸ hx)
      | succ j =>
        have hjlt : j + 1 < Q.length := by simp only [List.length_cons] at hi; omega
        simp only [List.getElem_cons_succ]
        have he1 := hw.2 j (by omega)
        have he2 := hw.2 (j + 1) hjlt
        rw [shareOneEnd_iff_exists_and_ends_ne he1.1]
        refine ⟨⟨vs[j + 1]'(by omega), by rw [he1.2]; exact Sym2.mem_mk_right _ _,
          by rw [he2.2]; exact Sym2.mem_mk_left _ _⟩, ?_⟩
        intro heq
        rw [he1.2, he2.2, Sym2.eq_iff] at heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        rcases heq with ⟨ha, _⟩ | ⟨ha, hb⟩
        · have h := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 1, by omega⟩) ha)
          dsimp at h; omega
        · have h := congrArg Fin.val (hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨j + 2, by omega⟩) ha)
          dsimp at h; omega
  exact ⟨hChain, y, (G.otherEnd_spec hx).symm, hmax.1.1⟩

/-- Uncoloring `e₀` (of color `c`) adds `c` to `miss(w)` whenever `w ∈ G.ends e₀`. -/
theorem miss_update_none_of_mem [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {e₀ : E} (he₀ : e₀ ∈ G.edges)
    {c : ℕ} (hc : φ e₀ = some c) {w : V} (hw : w ∈ G.ends e₀) :
    G.miss κ (Function.update φ e₀ none) w = insert c (G.miss κ φ w) := by
  ext c'
  simp only [EdgeGraph.mem_miss, Finset.mem_insert]
  by_cases hcc : c' = c
  · subst hcc
    simp only [true_or, iff_true]
    refine ⟨hφ.1 e₀ he₀ c' hc, fun e he hwe => ?_⟩
    by_cases hee : e = e₀
    · subst hee; simp
    · rw [Function.update_of_ne hee]
      exact hφ.2 e₀ he₀ e he (Ne.symm hee) ⟨w, hw, hwe⟩ c' hc
  · simp only [hcc, false_or]
    refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun _ => ?_
    by_cases hee : e = e₀
    · subst hee; simp [hc, Ne.symm hcc]
    · rw [Function.update_of_ne hee]

/-- Updating an uncolored edge `e₀` to `some c` removes `c` from `miss(w)` for `w ∈ G.ends e₀`. -/
theorem miss_update_some_of_none [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e₀ : E} (he₀ : e₀ ∈ G.edges) (hnone : φ e₀ = none)
    {c : ℕ} {w : V} (hw : w ∈ G.ends e₀) :
    G.miss κ (Function.update φ e₀ (some c)) w = (G.miss κ φ w).erase c := by
  ext c'
  simp only [EdgeGraph.mem_miss, Finset.mem_erase]
  by_cases hcc : c' = c
  · subst hcc
    simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_forall, not_not]
    intro _
    exact ⟨e₀, he₀, hw, by simp⟩
  · simp only [hcc, ne_eq, not_false_eq_true, true_and]
    refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun _ => ?_
    by_cases hee : e = e₀
    · subst hee; simp [hnone, Ne.symm hcc]
    · rw [Function.update_of_ne hee]

end Vizing.MSVA
