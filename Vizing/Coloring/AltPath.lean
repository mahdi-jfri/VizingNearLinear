module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.Nodup
public import Vizing.Coloring.Basic

/-!
# Alternating paths, maximal alternating paths, and path flipping (Section 2)

This file formalizes alternating paths from Section 2 (`notations.tex`) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* Simple paths `IsPathFrom G x y P` (lists of edges with distinct vertices), length `P.length`
  (`|P|`), and length-`i` prefix `P.take i` (`P_{≤ i}`).
* `{α, β}`-alternating paths (`IsAltPathFrom`, `IsAltPath`) and maximal `{α, β}`-alternating
  paths (`IsMaxAltPathFrom`, `IsMaxAltPath`).
* Existence and uniqueness of the maximal `{α, β}`-alternating path starting at a vertex `x`
  missing at least one of `α` or `β` (`exists_maxAltPathFrom`, `IsMaxAltPathFrom.unique`,
  `maxAltPath`, `maxAltPathEnd`).
* Flipping a path (`swapColor`, `flipPath`).
-/

@[expose] public section

namespace Vizing

/-- Swap colors `α` and `β` on an `Option ℕ`, leaving `none` and all other colors unchanged. -/
def swapColor (α β : ℕ) : Option ℕ → Option ℕ
  | some c => if c = α then some β else if c = β then some α else some c
  | none => none

/-- **Flipping a path** `P` with respect to colors `{α, β}` (Section 2): change the color of each
edge `e ∈ P` with color `α` (resp. `β`) to `β` (resp. `α`). -/
def flipPath {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ) (P : List E) (e : E) :
    Option ℕ :=
  if e ∈ P then swapColor α β (χ e) else χ e

namespace EdgeGraph

variable {V E : Type*}

/-- `vs` is the sequence of vertices visited by the edge list `P` in `G`: `vs` has length
`P.length + 1` and the `i`-th edge of `P` belongs to `G.edges` with endpoints `vs[i]` and
`vs[i + 1]`. -/
structure WalkVertices (G : EdgeGraph V E) (P : List E) (vs : List V) : Prop where
  length_eq : vs.length = P.length + 1
  step : ∀ (i : ℕ) (hi : i < P.length),
    P[i] ∈ G.edges ∧
    G.ends P[i] = s(vs[i]'(by rw [length_eq]; omega), vs[i + 1]'(by rw [length_eq]; omega))

/-- A path in `G` from `x` to `y` given as a list of edges `P`: there exists a duplicate-free
vertex sequence `vs` starting at `x` and ending at `y` whose consecutive pairs are the edges of
`P`. Its length `|P|` is `P.length` and its length-`i` prefix `P_{≤ i}` is `P.take i`. -/
def IsPathFrom (G : EdgeGraph V E) (x y : V) (P : List E) : Prop :=
  ∃ vs : List V, G.WalkVertices P vs ∧ vs.head? = some x ∧ vs.getLast? = some y ∧ vs.Nodup

/-- `P` is a path in `G` (between some pair of endpoints). -/
def IsPath (G : EdgeGraph V E) (P : List E) : Prop :=
  ∃ x y : V, G.IsPathFrom x y P

/-- The edges of `P` alternate in color starting with `c₁`, then `c₂`, etc.:
`χ(P[i]) = some c₁` for even 0-based `i` (odd 1-based) and `some c₂` for odd 0-based `i`. -/
def AltColors (χ : E → Option ℕ) (c₁ c₂ : ℕ) (P : List E) : Prop :=
  ∀ (i : ℕ) (hi : i < P.length), χ P[i] = some (if i % 2 = 0 then c₁ else c₂)

/-- **`{α, β}`-alternating path** from `x` to `y` (Section 2): a path `P` from `x` to `y` whose
edge colors alternate `α, β, α, …` or `β, α, β, …`. -/
def IsAltPathFrom (G : EdgeGraph V E) (χ : E → Option ℕ) (α β : ℕ) (x y : V) (P : List E) :
    Prop :=
  G.IsPathFrom x y P ∧ (AltColors χ α β P ∨ AltColors χ β α P)

/-- **`{α, β}`-alternating path** (Section 2). -/
def IsAltPath (G : EdgeGraph V E) (χ : E → Option ℕ) (α β : ℕ) (P : List E) : Prop :=
  ∃ x y : V, G.IsAltPathFrom χ α β x y P

/-- **Maximal `{α, β}`-alternating path** from `x` to `y` (Section 2): an `{α, β}`-alternating
path from `x` to `y` that cannot be extended at either endpoint. When `P ≠ []`, one of `α` or `β`
is missing at each of `x` and `y`; when `P = []`, both `α` and `β` are missing at `x`. -/
def IsMaxAltPathFrom [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (α β : ℕ) (x y : V) (P : List E) : Prop :=
  G.IsAltPathFrom χ α β x y P ∧
  (P = [] → α ∈ G.miss κ χ x ∧ β ∈ G.miss κ χ x) ∧
  (P ≠ [] → (α ∈ G.miss κ χ x ∨ β ∈ G.miss κ χ x) ∧
            (α ∈ G.miss κ χ y ∨ β ∈ G.miss κ χ y))

/-- **Maximal `{α, β}`-alternating path** (Section 2). -/
def IsMaxAltPath [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (α β : ℕ) (P : List E) : Prop :=
  ∃ x y : V, G.IsMaxAltPathFrom κ χ α β x y P

/-! ### Properties of `WalkVertices` and `IsPathFrom` -/

theorem WalkVertices.unique {G : EdgeGraph V E} {P : List E} {vs₁ vs₂ : List V}
    (h₁ : G.WalkVertices P vs₁) (h₂ : G.WalkVertices P vs₂)
    (hhead : vs₁.head? = vs₂.head?) : vs₁ = vs₂ := by
  have hlen : vs₁.length = vs₂.length := by rw [h₁.1, h₂.1]
  refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
  have h1l := h₁.1
  have h2l := h₂.1
  induction i with
  | zero =>
    have h0₁ : vs₁.head? = some vs₁[0] := List.head?_eq_some_iff.mpr ⟨vs₁.tail, by
      cases vs₁ with
      | nil => simp at hi₁
      | cons a t => rfl⟩
    have h0₂ : vs₂.head? = some vs₂[0] := List.head?_eq_some_iff.mpr ⟨vs₂.tail, by
      cases vs₂ with
      | nil => simp at hi₂
      | cons a t => rfl⟩
    rw [h0₁, h0₂] at hhead
    exact Option.some.inj hhead
  | succ j ih =>
    have hjP : j < P.length := by omega
    have hj₁ : j < vs₁.length := by omega
    have hj₂ : j < vs₂.length := by omega
    have hprev := ih hj₁ hj₂
    have he₁ := (h₁.2 j hjP).2
    have he₂ := (h₂.2 j hjP).2
    rw [he₁, hprev] at he₂
    exact Sym2.congr_right.mp he₂

theorem WalkVertices.nil {G : EdgeGraph V E} (x : V) : G.WalkVertices [] [x] :=
  ⟨rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

theorem WalkVertices.reverse {G : EdgeGraph V E} {P : List E} {vs : List V}
    (h : G.WalkVertices P vs) : G.WalkVertices P.reverse vs.reverse := by
  have hl := h.1
  refine ⟨by simp [hl], fun i hi => ?_⟩
  have hlen : P.reverse.length = P.length := List.length_reverse
  have hj : P.length - 1 - i < P.length := by omega
  have hP : P.reverse[i] = P[P.length - 1 - i] := List.getElem_reverse hi
  have h1 : vs.reverse[i]'(by simp [hl]; omega) = vs[P.length - i]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1; omega
  have h2 : vs.reverse[i + 1]'(by simp [hl]; omega) = vs[P.length - 1 - i]'(by omega) := by
    rw [List.getElem_reverse]
    congr 1; omega
  rw [hP, h1, h2]
  have hspec := h.2 (P.length - 1 - i) hj
  have hidx : P.length - 1 - i + 1 = P.length - i := by omega
  refine ⟨hspec.1, ?_⟩
  rw [hspec.2]
  simp only [hidx]
  exact Sym2.eq_swap

theorem WalkVertices.take {G : EdgeGraph V E} {P : List E} {vs : List V}
    (h : G.WalkVertices P vs) (k : ℕ) (hk : k ≤ P.length) :
    G.WalkVertices (P.take k) (vs.take (k + 1)) := by
  have hl := h.1
  refine ⟨by simp [hl, hk], fun i hi => ?_⟩
  have hik : i < k := by simp only [List.length_take] at hi; omega
  have hiP : i < P.length := by omega
  simp only [List.getElem_take]
  exact h.2 i hiP

theorem WalkVertices.append_singleton {G : EdgeGraph V E} {P : List E} {vs : List V}
    {e : E} {y z : V} (h : G.WalkVertices P vs) (hlast : vs.getLast? = some y)
    (he : e ∈ G.edges) (hends : G.ends e = s(y, z)) :
    G.WalkVertices (P ++ [e]) (vs ++ [z]) := by
  have hl := h.1
  refine ⟨by simp [hl], fun i hi => ?_⟩
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < P.length
  · have hP : (P ++ [e])[i] = P[i] := List.getElem_append_left hlt
    have hv1 : (vs ++ [z])[i]'(by simp [hl]; omega) = vs[i]'(by omega) :=
      List.getElem_append_left (by omega)
    have hv2 : (vs ++ [z])[i + 1]'(by simp [hl]; omega) = vs[i + 1]'(by omega) :=
      List.getElem_append_left (by omega)
    rw [hP, hv1, hv2]
    exact h.2 i hlt
  · have heq : i = P.length := by omega
    subst heq
    have hP : (P ++ [e])[P.length] = e := by simp
    have hvs_ne : vs ≠ [] := by intro hnil; simp [hnil] at hlast
    have hv1 : (vs ++ [z])[P.length]'(by simp [hl]) = y := by
      rw [List.getElem_append_left (by omega)]
      have hgl : vs.getLast hvs_ne = y := by
        rw [List.getLast?_eq_some_getLast hvs_ne] at hlast
        exact Option.some.inj hlast
      rw [← hgl, List.getLast_eq_getElem]
      congr 1; omega
    have hv2 : (vs ++ [z])[P.length + 1]'(by simp [hl]) = z := by
      rw [List.getElem_append_right (by omega)]
      simp [hl]
    rw [hP, hv1, hv2]
    exact ⟨he, hends⟩

theorem IsPathFrom.nil {G : EdgeGraph V E} (x : V) : G.IsPathFrom x x [] :=
  ⟨[x], WalkVertices.nil x, rfl, rfl, List.nodup_singleton x⟩

theorem IsPathFrom.eq_of_nil {G : EdgeGraph V E} {x y : V} (h : G.IsPathFrom x y []) : x = y := by
  obtain ⟨vs, hw, hhead, hlast, _⟩ := h
  have hlen : vs.length = 1 := hw.1
  cases vs with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil =>
      simp at hhead hlast
      exact hhead.symm.trans hlast
    | cons _ _ => simp at hlen

theorem IsPathFrom.endpoint_unique {G : EdgeGraph V E} {x y₁ y₂ : V} {P : List E}
    (h₁ : G.IsPathFrom x y₁ P) (h₂ : G.IsPathFrom x y₂ P) : y₁ = y₂ := by
  obtain ⟨vs₁, hw₁, hh₁, hl₁, _⟩ := h₁
  obtain ⟨vs₂, hw₂, hh₂, hl₂, _⟩ := h₂
  have heq := WalkVertices.unique hw₁ hw₂ (hh₁.trans hh₂.symm)
  rw [heq, hl₂] at hl₁
  exact Option.some.inj hl₁.symm

theorem IsPathFrom.edges_mem {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) {e : E} (he : e ∈ P) : e ∈ G.edges := by
  obtain ⟨vs, hw, _, _, _⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  exact (hw.2 i hi).1

theorem IsPathFrom.nodup {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) : P.Nodup := by
  obtain ⟨vs, hw, _, _, hnodup⟩ := h
  have hvl := hw.1
  rw [List.nodup_iff_injective_getElem]
  intro i j heq
  have h1 := (hw.2 i.1 i.2).2
  have h2 := (hw.2 j.1 j.2).2
  dsimp only at heq
  rw [heq] at h1
  have hs : s(vs[i.1]'(by omega), vs[i.1 + 1]'(by omega)) =
      s(vs[j.1]'(by omega), vs[j.1 + 1]'(by omega)) := h1.symm.trans h2
  rw [Sym2.eq_iff] at hs
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  rcases hs with ⟨ha, _⟩ | ⟨ha, hb⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) ha))
  · have hia : i.1 = j.1 + 1 :=
      congrArg Fin.val (hinj (a₁ := ⟨i.1, by omega⟩) (a₂ := ⟨j.1 + 1, by omega⟩) ha)
    have hib : i.1 + 1 = j.1 :=
      congrArg Fin.val (hinj (a₁ := ⟨i.1 + 1, by omega⟩) (a₂ := ⟨j.1, by omega⟩) hb)
    omega

theorem IsPathFrom.length_le_card_edges {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) : P.length ≤ G.edges.card := by
  classical
  have hsub : P.toFinset ⊆ G.edges := fun e he => h.edges_mem (List.mem_toFinset.mp he)
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup h.nodup).symm
    _ ≤ G.edges.card := Finset.card_le_card hsub

theorem IsPathFrom.reverse {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) : G.IsPathFrom y x P.reverse := by
  obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := h
  refine ⟨vs.reverse, hw.reverse, ?_, ?_, List.nodup_reverse.mpr hnodup⟩
  · rw [List.head?_reverse]; exact hlast
  · rw [List.getLast?_reverse]; exact hhead

theorem IsPathFrom.take {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) (k : ℕ) (hk : k ≤ P.length) :
    ∃ z : V, G.IsPathFrom x z (P.take k) := by
  obtain ⟨vs, hw, hhead, _, hnodup⟩ := h
  have hvl := hw.1
  have hklt : k < vs.length := by omega
  refine ⟨vs[k], vs.take (k + 1), hw.take k hk, ?_, ?_, hnodup.sublist (List.take_sublist _ _)⟩
  · cases vs with
    | nil => simp at hklt
    | cons a t => simpa using hhead
  · have hne : vs.take (k + 1) ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this
      omega
    rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
    congr 1
    simp only [List.getElem_take, List.length_take]
    congr 1; omega

theorem IsPathFrom.ne_of_ne_nil {G : EdgeGraph V E} {x y : V} {P : List E}
    (h : G.IsPathFrom x y P) (hne : P ≠ []) : x ≠ y := by
  obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := h
  have hvl := hw.1
  have hlenP : 0 < P.length := List.length_pos_iff.mpr hne
  have hvs_ne : vs ≠ [] := by intro hnil; simp [hnil] at hhead
  have hx : vs[0]'(by omega) = x := by
    cases vs with
    | nil => contradiction
    | cons a t => simpa using hhead
  have hy : vs[P.length]'(by omega) = y := by
    have hgl := List.getLast?_eq_some_getLast hvs_ne
    rw [hlast] at hgl
    have h1 := Option.some.inj hgl.symm
    rw [List.getLast_eq_getElem] at h1
    convert h1 using 2; omega
  intro hxy
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have h0k := hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨P.length, by omega⟩) (hx.trans (hxy.trans hy.symm))
  have hval := congrArg Fin.val h0k
  dsimp at hval
  omega

/-! ### Properties of `AltColors`, `IsAltPathFrom`, and `IsMaxAltPathFrom` -/

theorem AltColors.nil (χ : E → Option ℕ) (c₁ c₂ : ℕ) : AltColors χ c₁ c₂ [] :=
  fun _ hi => absurd hi (Nat.not_lt_zero _)

theorem AltColors.take {χ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E}
    (h : AltColors χ c₁ c₂ P) (k : ℕ) : AltColors χ c₁ c₂ (P.take k) := by
  intro i hi
  simp only [List.length_take] at hi
  simp only [List.getElem_take]
  exact h i (lt_of_lt_of_le hi (Nat.min_le_right _ _))

theorem AltColors.reverse {χ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E}
    (h : AltColors χ c₁ c₂ P) :
    AltColors χ c₁ c₂ P.reverse ∨ AltColors χ c₂ c₁ P.reverse := by
  by_cases hpar : P.length % 2 = 0
  · right
    intro i hi
    have hiP : i < P.length := by simpa using hi
    rw [List.getElem_reverse hi]
    have hj : P.length - 1 - i < P.length := by omega
    have hspec := h (P.length - 1 - i) hj
    rw [hspec]
    congr 1
    by_cases hi2 : i % 2 = 0
    · have h1 : (P.length - 1 - i) % 2 = 1 := by omega
      simp [hi2, h1]
    · have h1 : (P.length - 1 - i) % 2 = 0 := by omega
      simp [hi2, h1]
  · left
    intro i hi
    have hiP : i < P.length := by simpa using hi
    rw [List.getElem_reverse hi]
    have hj : P.length - 1 - i < P.length := by omega
    have hspec := h (P.length - 1 - i) hj
    rw [hspec]
    congr 1
    by_cases hi2 : i % 2 = 0
    · have h1 : (P.length - 1 - i) % 2 = 0 := by omega
      simp [hi2, h1]
    · have h1 : (P.length - 1 - i) % 2 = 1 := by omega
      simp [hi2, h1]

theorem AltColors.append_singleton {χ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E} {e : E}
    (h : AltColors χ c₁ c₂ P)
    (he : χ e = some (if P.length % 2 = 0 then c₁ else c₂)) :
    AltColors χ c₁ c₂ (P ++ [e]) := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hlt : i < P.length
  · rw [List.getElem_append_left hlt]; exact h i hlt
  · have hiP : i = P.length := by omega
    subst hiP
    simpa using he

theorem IsAltPathFrom.symm {G : EdgeGraph V E} {χ : E → Option ℕ} {α β : ℕ} {x y : V}
    {P : List E} (h : G.IsAltPathFrom χ α β x y P) : G.IsAltPathFrom χ β α x y P :=
  ⟨h.1, h.2.symm⟩

theorem IsAltPathFrom.reverse {G : EdgeGraph V E} {χ : E → Option ℕ} {α β : ℕ} {x y : V}
    {P : List E} (h : G.IsAltPathFrom χ α β x y P) : G.IsAltPathFrom χ α β y x P.reverse :=
  ⟨h.1.reverse, h.2.elim AltColors.reverse (fun h' => h'.reverse.symm)⟩

theorem IsAltPathFrom.take {G : EdgeGraph V E} {χ : E → Option ℕ} {α β : ℕ} {x y : V}
    {P : List E} (h : G.IsAltPathFrom χ α β x y P) (k : ℕ) (hk : k ≤ P.length) :
    ∃ z : V, G.IsAltPathFrom χ α β x z (P.take k) := by
  obtain ⟨z, hz⟩ := h.1.take k hk
  exact ⟨z, hz, h.2.elim (fun h1 => Or.inl (h1.take k)) (fun h2 => Or.inr (h2.take k))⟩

theorem IsMaxAltPathFrom.symm [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {α β : ℕ} {x y : V} {P : List E} (h : G.IsMaxAltPathFrom κ χ α β x y P) :
    G.IsMaxAltPathFrom κ χ β α x y P :=
  ⟨h.1.symm, fun hnil => (h.2.1 hnil).symm, fun hne => ⟨(h.2.2 hne).1.symm, (h.2.2 hne).2.symm⟩⟩

theorem IsMaxAltPathFrom.reverse [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {α β : ℕ} {x y : V} {P : List E} (h : G.IsMaxAltPathFrom κ χ α β x y P) :
    G.IsMaxAltPathFrom κ χ α β y x P.reverse := by
  refine ⟨h.1.reverse, ?_, ?_⟩
  · intro hnil
    have hP : P = [] := List.reverse_eq_nil_iff.mp hnil
    subst hP
    have hxy := h.1.1.eq_of_nil
    subst hxy
    exact h.2.1 rfl
  · intro hne
    have hP : P ≠ [] := fun h0 => hne (by simp [h0])
    exact ⟨(h.2.2 hP).2, (h.2.2 hP).1⟩

theorem IsMaxAltPathFrom.first_altColors_of_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α β : ℕ} {x y : V} {P : List E}
    (h : G.IsMaxAltPathFrom κ χ α β x y P) (hα : α ∈ G.miss κ χ x) (hne : P ≠ []) :
    AltColors χ β α P ∧ β ∉ G.miss κ χ x := by
  obtain ⟨vs, hw, hhead, _, _⟩ := h.1.1
  have hvl := hw.1
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hx0 : vs[0]'(by omega) = x := by
    cases vs with
    | nil => simp at hvl
    | cons a t => simpa using hhead
  have he0 := hw.2 0 hpos
  have hxmem : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
  rcases h.1.2 with halt | halt
  · have hcol : χ P[0] = some α := by simpa using halt 0 hpos
    exact absurd hcol ((mem_miss.mp hα).2 P[0] he0.1 hxmem)
  · have hcol : χ P[0] = some β := by simpa using halt 0 hpos
    exact ⟨halt, not_mem_miss_of_color he0.1 hxmem hcol⟩

theorem IsMaxAltPathFrom.ne_colors_of_ne_nil [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α β : ℕ} {x y : V} {P : List E}
    (h : G.IsMaxAltPathFrom κ χ α β x y P) (hne : P ≠ []) : α ≠ β := by
  rcases (h.2.2 hne).1 with hα | hβ
  · intro heq; subst heq
    exact (h.first_altColors_of_miss hα hne).2 hα
  · intro heq; subst heq
    exact (h.symm.first_altColors_of_miss hβ hne).2 hβ

/-! ### Uniqueness and existence of the maximal `{α, β}`-alternating path starting at `x` -/

/-- **Uniqueness of the maximal `{α, β}`-alternating path starting at `x`** (Section 2). -/
theorem IsMaxAltPathFrom.unique [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α β : ℕ} {x y₁ y₂ : V} {P₁ P₂ : List E}
    (h₁ : G.IsMaxAltPathFrom κ χ α β x y₁ P₁) (h₂ : G.IsMaxAltPathFrom κ χ α β x y₂ P₂) :
    P₁ = P₂ ∧ y₁ = y₂ := by
  -- First handle empty cases
  by_cases h1nil : P₁ = []
  · subst h1nil
    have hmiss := h₁.2.1 rfl
    have h2nil : P₂ = [] := by
      by_contra h2ne
      exact (h₂.first_altColors_of_miss hmiss.1 h2ne).2 hmiss.2
    subst h2nil
    exact ⟨rfl, h₁.1.1.eq_of_nil.symm.trans h₂.1.1.eq_of_nil⟩
  · have h2ne : P₂ ≠ [] := by
      intro h2nil; subst h2nil
      have hmiss := h₂.2.1 rfl
      exact (h₁.first_altColors_of_miss hmiss.1 h1nil).2 hmiss.2
    -- Both are non-empty; WLOG `α ∈ miss(x)` (if not, `β ∈ miss(x)` and apply `symm`).
    have hmain : ∀ {a b : ℕ}, G.IsMaxAltPathFrom κ χ a b x y₁ P₁ →
        G.IsMaxAltPathFrom κ χ a b x y₂ P₂ → a ∈ G.miss κ χ x → P₁ = P₂ ∧ y₁ = y₂ := by
      intro a b hm₁ hm₂ ha
      obtain ⟨halt₁, _⟩ := hm₁.first_altColors_of_miss ha h1nil
      obtain ⟨halt₂, _⟩ := hm₂.first_altColors_of_miss ha h2ne
      obtain ⟨vs₁, hw₁, hh₁, hl₁, _⟩ := hm₁.1.1
      obtain ⟨vs₂, hw₂, hh₂, hl₂, _⟩ := hm₂.1.1
      have hvl₁ := hw₁.1
      have hvl₂ := hw₂.1
      -- Show that `P₁[i] = P₂[i]` and `vs₁[i] = vs₂[i]` for all `i < min P₁.length P₂.length`
      have hprefix : ∀ (i : ℕ) (hi₁ : i < P₁.length) (hi₂ : i < P₂.length),
          P₁[i] = P₂[i] ∧ vs₁[i + 1]'(by omega) = vs₂[i + 1]'(by omega) := by
        intro i
        induction i with
        | zero =>
          intro h0₁ h0₂
          have hv1 : vs₁[0]'(by omega) = x := by
            cases vs₁ with
            | nil => simp at hvl₁
            | cons u t => simpa using hh₁
          have hv2 : vs₂[0]'(by omega) = x := by
            cases vs₂ with
            | nil => simp at hvl₂
            | cons u t => simpa using hh₂
          have he₁ := hw₁.2 0 h0₁
          have he₂ := hw₂.2 0 h0₂
          have hx₁ : x ∈ G.ends P₁[0] := by rw [he₁.2, hv1]; exact Sym2.mem_mk_left _ _
          have hx₂ : x ∈ G.ends P₂[0] := by rw [he₂.2, hv2]; exact Sym2.mem_mk_left _ _
          have hc₁ := halt₁ 0 h0₁
          have hc₂ := halt₂ 0 h0₂
          have hPeq : P₁[0] = P₂[0] := hχ.eq_of_mem_ends_color he₁.1 he₂.1 hx₁ hx₂ hc₁ hc₂
          refine ⟨hPeq, ?_⟩
          have hs : s(vs₁[0]'(by omega), vs₁[0 + 1]'(by omega)) =
              s(vs₂[0]'(by omega), vs₂[0 + 1]'(by omega)) := by
            rw [← he₁.2, hPeq, he₂.2]
          rw [hv1, hv2] at hs
          exact Sym2.congr_right.mp hs
        | succ j ih =>
          intro hj₁ hj₂
          have ⟨_, hvj⟩ := ih (by omega) (by omega)
          have he₁ := hw₁.2 (j + 1) hj₁
          have he₂ := hw₂.2 (j + 1) hj₂
          have hm1 : vs₁[j + 1]'(by omega) ∈ G.ends P₁[j + 1] := by
            rw [he₁.2]; exact Sym2.mem_mk_left _ _
          have hm2 : vs₁[j + 1]'(by omega) ∈ G.ends P₂[j + 1] := by
            rw [he₂.2, hvj]; exact Sym2.mem_mk_left _ _
          have hPeq : P₁[j + 1] = P₂[j + 1] :=
            hχ.eq_of_mem_ends_color he₁.1 he₂.1 hm1 hm2 (halt₁ (j + 1) hj₁) (halt₂ (j + 1) hj₂)
          refine ⟨hPeq, ?_⟩
          have hs : s(vs₁[j + 1]'(by omega), vs₁[j + 1 + 1]'(by omega)) =
              s(vs₂[j + 1]'(by omega), vs₂[j + 1 + 1]'(by omega)) := by
            rw [← he₁.2, hPeq, he₂.2]
          rw [hvj] at hs
          exact Sym2.congr_right.mp hs
      -- Lengths must be equal: otherwise the shorter path ends at an internal vertex of the longer
      -- path, which has both `a` and `b` incident to it, contradicting maximality.
      have hlen_le : ∀ {Q₁ Q₂ : List E} {z₁ : V} {ws₁ ws₂ : List V},
          (hwa : G.WalkVertices Q₁ ws₁) → (hwb : G.WalkVertices Q₂ ws₂) →
          ws₁.getLast? = some z₁ → Q₁ ≠ [] →
          AltColors χ b a Q₁ → AltColors χ b a Q₂ →
          (a ∈ G.miss κ χ z₁ ∨ b ∈ G.miss κ χ z₁) →
          (∀ (i : ℕ) (hi₁ : i < Q₁.length) (hi₂ : i < Q₂.length),
            Q₁[i] = Q₂[i] ∧
            ws₁[i + 1]'(by rw [hwa.1]; omega) = ws₂[i + 1]'(by rw [hwb.1]; omega)) →
          Q₁.length ≤ Q₂.length → Q₁.length = Q₂.length := by
        intro Q₁ Q₂ z₁ ws₁ ws₂ hwa hwb hlast1 hq1ne hal1 hal2 hmiss1 hpref hle
        have hwl1 := hwa.1
        have hwl2 := hwb.1
        by_contra hneq
        have hlt : Q₁.length < Q₂.length := lt_of_le_of_ne hle hneq
        have hpos : 0 < Q₁.length := List.length_pos_iff.mpr hq1ne
        have hprev := hpref (Q₁.length - 1) (by omega) (by omega)
        have hws1_ne : ws₁ ≠ [] := by intro hnil; simp [hnil] at hlast1
        have hz1 : ws₁[Q₁.length]'(by omega) = z₁ := by
          have hgl := List.getLast?_eq_some_getLast hws1_ne
          rw [hlast1] at hgl
          have h1 := Option.some.inj hgl.symm
          rw [List.getLast_eq_getElem] at h1
          convert h1 using 2; omega
        have hz2 : ws₂[Q₁.length]'(by omega) = z₁ := by
          have hidx : Q₁.length - 1 + 1 = Q₁.length := by omega
          have h2 := hprev.2
          simp only [hidx] at h2
          exact h2.symm.trans hz1
        -- Edge `Q₂[Q₁.length - 1]` and edge `Q₂[Q₁.length]` are both incident to `z₁`
        -- and have the two colors `a` and `b`.
        have he_prev := hwb.2 (Q₁.length - 1) (by omega)
        have he_next := hwb.2 Q₁.length hlt
        have hz_prev : z₁ ∈ G.ends Q₂[Q₁.length - 1] := by
          rw [he_prev.2]
          have hidx : Q₁.length - 1 + 1 = Q₁.length := by omega
          simp only [hidx, hz2]
          exact Sym2.mem_mk_right _ _
        have hz_next : z₁ ∈ G.ends Q₂[Q₁.length] := by
          rw [he_next.2, hz2]
          exact Sym2.mem_mk_left _ _
        have hc_prev := hal2 (Q₁.length - 1) (by omega)
        have hc_next := hal2 Q₁.length hlt
        by_cases hpar : Q₁.length % 2 = 0
        · have hp1 : (Q₁.length - 1) % 2 = 1 := by omega
          simp only [hp1] at hc_prev
          simp only [hpar, ↓reduceIte] at hc_next
          rcases hmiss1 with ha1 | hb1
          · exact not_mem_miss_of_color he_prev.1 hz_prev (by simpa using hc_prev) ha1
          · exact not_mem_miss_of_color he_next.1 hz_next hc_next hb1
        · have hp1 : (Q₁.length - 1) % 2 = 0 := by omega
          simp only [hp1, ↓reduceIte] at hc_prev
          simp only [hpar, ↓reduceIte] at hc_next
          rcases hmiss1 with ha1 | hb1
          · exact not_mem_miss_of_color he_next.1 hz_next hc_next ha1
          · exact not_mem_miss_of_color he_prev.1 hz_prev hc_prev hb1
      have hlen_eq : P₁.length = P₂.length := by
        rcases Nat.le_total P₁.length P₂.length with hle | hle
        · exact hlen_le hw₁ hw₂ hl₁ h1nil halt₁ halt₂ (hm₁.2.2 h1nil).2 hprefix hle
        · exact (hlen_le hw₂ hw₁ hl₂ h2ne halt₂ halt₁ (hm₂.2.2 h2ne).2
            (fun i hi₂ hi₁ => ⟨(hprefix i hi₁ hi₂).1.symm, (hprefix i hi₁ hi₂).2.symm⟩) hle).symm
      have hPeq : P₁ = P₂ := List.ext_getElem hlen_eq fun i hi₁ hi₂ => (hprefix i hi₁ hi₂).1
      subst hPeq
      exact ⟨rfl, hm₁.1.1.endpoint_unique hm₂.1.1⟩
    rcases (h₁.2.2 h1nil).1 with hα | hβ
    · exact hmain h₁ h₂ hα
    · exact hmain h₁.symm h₂.symm hβ

/-- **Existence of the maximal `{α, β}`-alternating path starting at `x`** (Section 2): whenever
`χ` is a proper partial `κ`-edge coloring, `α, β ∈ [κ]`, and at least one of `α, β` is missing at
`x`, there exists a maximal `{α, β}`-alternating path starting at `x`. -/
theorem exists_maxAltPathFrom [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x : V} (hx : α ∈ G.miss κ χ x ∨ β ∈ G.miss κ χ x) :
    ∃ y P, G.IsMaxAltPathFrom κ χ α β x y P := by
  classical
  -- Choose an `{α, β}`-alternating path starting at `x` of maximum possible length `≤ G.edges.card`.
  let S : Finset ℕ := (Finset.range (G.edges.card + 1)).filter fun k =>
    ∃ y P, G.IsAltPathFrom χ α β x y P ∧ P.length = k
  have h0S : 0 ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.zero_lt_succ _, x, [], ⟨IsPathFrom.nil x, Or.inl (AltColors.nil χ α β)⟩, rfl⟩
  let m := S.max' ⟨0, h0S⟩
  have hmS : m ∈ S := Finset.max'_mem S ⟨0, h0S⟩
  have hm_spec : ∃ y P, G.IsAltPathFrom χ α β x y P ∧ P.length = m :=
    (Finset.mem_filter.mp hmS).2
  obtain ⟨y, P, hP, hPlen⟩ := hm_spec
  have hmax : ∀ y' P', G.IsAltPathFrom χ α β x y' P' → P'.length ≤ P.length := by
    intro y' P' hP'
    have hmem : P'.length ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hP'.1.length_le_card_edges, y', P', hP', rfl⟩
    rw [hPlen]
    exact Finset.le_max' S _ hmem
  refine ⟨y, P, hP, ?_, ?_⟩
  · -- Case `P = []`: if either `α` or `β` were not missing at `x`, we could extend by 1 edge.
    intro hnil
    subst hnil
    have hxy := hP.1.eq_of_nil
    subst hxy
    have hmiss_of_max : ∀ c, c ∈ Finset.Icc 1 κ → (c = α ∨ c = β) → c ∈ G.miss κ χ x := by
      intro c hc hcab
      by_contra hnot
      obtain ⟨e, he, hxe, hce⟩ := exists_edge_of_not_mem_miss hc hnot
      let z := G.otherEnd hxe
      have hxz : G.ends e = s(x, z) := (G.otherEnd_spec hxe).symm
      have hne : z ≠ x := G.otherEnd_ne he hxe
      have hpath1 : G.IsPathFrom x z [e] := by
        refine ⟨[x, z], ⟨rfl, fun i hi => ?_⟩, rfl, rfl, ?_⟩
        · have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0
          exact ⟨he, hxz⟩
        · simp [hne.symm]
      have halt1 : AltColors χ α β [e] ∨ AltColors χ β α [e] := by
        rcases hcab with rfl | rfl
        · left; intro i hi
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using hce
        · right; intro i hi
          have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
          subst hi0; simpa using hce
      have hle := hmax z [e] ⟨hpath1, halt1⟩
      simp at hle
    exact ⟨hmiss_of_max α hα (Or.inl rfl), hmiss_of_max β hβ (Or.inr rfl)⟩
  · -- Case `P ≠ []`: `x` already misses one of `α, β`; show `y` misses the next alternating color.
    intro hne
    refine ⟨hx, ?_⟩
    -- Helper: given `AltColors χ c₁ c₂ P` with `c₁, c₂ ∈ {α, β}`, show `nextColor ∈ miss(y)`.
    have hstep : ∀ {c₁ c₂ : ℕ}, (c₁ = α ∧ c₂ = β ∨ c₁ = β ∧ c₂ = α) →
        AltColors χ c₁ c₂ P → (α ∈ G.miss κ χ y ∨ β ∈ G.miss κ χ y) := by
      intro c₁ c₂ hc12 halt
      obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := hP.1
      have hvl := hw.1
      have hpos : 0 < P.length := List.length_pos_iff.mpr hne
      have hx0 : vs[0]'(by omega) = x := by
        cases vs with
        | nil => simp at hvl
        | cons a t => simpa using hhead
      -- First edge at `x` has color `c₁`, so `c₁ ∉ miss(x)`, hence `c₂ ∈ miss(x)` and `c₁ ≠ c₂`.
      have he0 := hw.2 0 hpos
      have hx_e0 : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
      have hc1_not_miss : c₁ ∉ G.miss κ χ x :=
        not_mem_miss_of_color he0.1 hx_e0 (by simpa using halt 0 hpos)
      have hc2_miss_x : c₂ ∈ G.miss κ χ x := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hx.resolve_left hc1_not_miss
        · exact hx.resolve_right hc1_not_miss
      have hc12_ne : c₁ ≠ c₂ := fun heq => hc1_not_miss (heq ▸ hc2_miss_x)
      let c_next := if P.length % 2 = 0 then c₁ else c₂
      let c_last := if (P.length - 1) % 2 = 0 then c₁ else c₂
      have hc_next_ne_last : c_next ≠ c_last := by
        dsimp only [c_next, c_last]
        by_cases hp : P.length % 2 = 0
        · have hp' : (P.length - 1) % 2 = 1 := by omega
          simp [hp, hp', hc12_ne]
        · have hp' : (P.length - 1) % 2 = 0 := by omega
          simp [hp, hp', hc12_ne.symm]
      have hc_next_Icc : c_next ∈ Finset.Icc 1 κ := by
        dsimp only [c_next]
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> assumption
      have hc_next_miss : c_next ∈ G.miss κ χ y := by
        by_contra hnot
        obtain ⟨e, he, hye, hce⟩ := exists_edge_of_not_mem_miss hc_next_Icc hnot
        let z := G.otherEnd hye
        have hyz : G.ends e = s(y, z) := (G.otherEnd_spec hye).symm
        have hz_not_mem : z ∉ vs := by
          intro hmem
          obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hmem
          have hvs_ne : vs ≠ [] := by intro hnil; simp [hnil] at hhead
          have hy_last : vs[P.length]'(by omega) = y := by
            have hgl := List.getLast?_eq_some_getLast hvs_ne
            rw [hlast] at hgl
            have h1 := Option.some.inj hgl.symm
            rw [List.getLast_eq_getElem] at h1
            convert h1 using 2; omega
          by_cases hi0 : i = 0
          · -- `z = vs[0] = x`: then `e` is incident to `x` with color `c_next`.
            -- Since `c₂ ∈ miss(x)`, we must have `c_next = c₁`, so `e = P[0]`,
            -- hence `y = vs[1]`, so `P.length = 1`, contradicting `c_next = c₁`.
            subst hi0
            rw [hx0] at hvi
            have hxe : x ∈ G.ends e := by rw [hyz, hvi]; exact Sym2.mem_mk_right _ _
            have hcn_eq_c1 : c_next = c₁ := by
              dsimp only [c_next]
              split_ifs with hp
              · rfl
              · have hce2 : χ e = some c₂ := by
                  dsimp only [c_next] at hce
                  simp only [hp, ↓reduceIte] at hce
                  exact hce
                exact absurd hce2 ((mem_miss.mp hc2_miss_x).2 e he hxe)
            have he_eq_0 : e = P[0] :=
              hχ.eq_of_mem_ends_color he he0.1 hxe hx_e0 (hcn_eq_c1 ▸ hce) (by simpa using halt 0 hpos)
            have hs : s(y, x) = s(x, vs[1]'(by omega)) :=
              calc s(y, x) = s(y, z) := by rw [hvi]
                _ = G.ends e := hyz.symm
                _ = G.ends P[0] := by rw [he_eq_0]
                _ = s(vs[0]'(by omega), vs[1]'(by omega)) := he0.2
                _ = s(x, vs[1]'(by omega)) := by rw [hx0]
            have hynex : y ≠ x := hP.1.ne_of_ne_nil hne |>.symm
            have hy1 : y = vs[1]'(by omega) := by
              rw [Sym2.eq_swap] at hs
              exact Sym2.congr_right.mp hs
            have hlen1 : P.length = 1 := by
              have hinj := List.nodup_iff_injective_getElem.mp hnodup
              have hfin := hinj (a₁ := ⟨P.length, by omega⟩) (a₂ := ⟨1, by omega⟩) (hy_last.trans hy1)
              simpa using congrArg Fin.val hfin
            dsimp only [c_next] at hcn_eq_c1
            simp [hlen1] at hcn_eq_c1
            exact hc12_ne hcn_eq_c1.symm
          · by_cases hi_last : i = P.length
            · -- `z = y`, contradicts `G.loopless`.
              subst hi_last
              rw [hy_last] at hvi
              exact G.otherEnd_ne he hye hvi.symm
            · -- `0 < i < P.length`: `vs[i]` already has incident edges `P[i-1]` and `P[i]`
              -- of colors `c₁` and `c₂`, so `e` must equal one of them.
              have hi_lt : i < P.length := by omega
              have hze : z ∈ G.ends e := by rw [hyz]; exact Sym2.mem_mk_right _ _
              have he_prev := hw.2 (i - 1) (by omega)
              have he_curr := hw.2 i hi_lt
              have hz_prev : z ∈ G.ends P[i - 1] := by
                rw [he_prev.2]
                have hidx : i - 1 + 1 = i := by omega
                simp only [hidx, hvi]
                exact Sym2.mem_mk_right _ _
              have hz_curr : z ∈ G.ends P[i] := by
                rw [he_curr.2, hvi]
                exact Sym2.mem_mk_left _ _
              have hc_prev := halt (i - 1) (by omega)
              have hc_curr := halt i hi_lt
              have hcases : e = P[i - 1] ∨ e = P[i] := by
                by_cases hcn : c_next = c₁
                · by_cases hip : i % 2 = 0
                  · right
                    exact hχ.eq_of_mem_ends_color he he_curr.1 hze hz_curr
                      (hcn ▸ hce) (by simpa [hip] using hc_curr)
                  · left
                    have hp' : (i - 1) % 2 = 0 := by omega
                    exact hχ.eq_of_mem_ends_color he he_prev.1 hze hz_prev
                      (hcn ▸ hce) (by simpa [hp'] using hc_prev)
                · have hcn2 : c_next = c₂ := by
                    dsimp only [c_next] at hcn ⊢; split_ifs at hcn ⊢ <;> [contradiction; rfl]
                  by_cases hip : i % 2 = 0
                  · left
                    have hp' : (i - 1) % 2 = 1 := by omega
                    exact hχ.eq_of_mem_ends_color he he_prev.1 hze hz_prev
                      (hcn2 ▸ hce) (by simpa [hp'] using hc_prev)
                  · right
                    exact hχ.eq_of_mem_ends_color he he_curr.1 hze hz_curr
                      (hcn2 ▸ hce) (by simpa [hip] using hc_curr)
              rcases hcases with heq | heq
              · -- `e = P[i - 1]` gives `y = vs[i - 1]`, contradicting `vs.Nodup`
                have hs : s(y, z) = s(vs[i - 1]'(by omega), z) := by
                  rw [← hyz, heq, he_prev.2]
                  have hidx : i - 1 + 1 = i := by omega
                  simp only [hidx, hvi]
                have hy_eq : y = vs[i - 1]'(by omega) := Sym2.congr_left.mp hs
                have hinj := List.nodup_iff_injective_getElem.mp hnodup
                have hfin := hinj (a₁ := ⟨P.length, by omega⟩) (a₂ := ⟨i - 1, by omega⟩)
                  (hy_last.trans hy_eq)
                have hval := congrArg Fin.val hfin
                dsimp at hval; omega
              · -- `e = P[i]` gives `y = vs[i + 1]`, so `i = P.length - 1` and `e = P[P.length - 1]`,
                -- contradicting `c_next ≠ c_last`.
                have hs : s(y, z) = s(z, vs[i + 1]'(by omega)) := by
                  rw [← hyz, heq, he_curr.2, hvi]
                rw [Sym2.eq_swap] at hs
                have hy_eq : y = vs[i + 1]'(by omega) := Sym2.congr_right.mp hs
                have hinj := List.nodup_iff_injective_getElem.mp hnodup
                have hfin := hinj (a₁ := ⟨P.length, by omega⟩) (a₂ := ⟨i + 1, by omega⟩)
                  (hy_last.trans hy_eq)
                have hval := congrArg Fin.val hfin
                dsimp at hval
                have hi_eq : i = P.length - 1 := by omega
                subst hi_eq
                have hcl : χ e = some c_last := by
                  rw [heq]; exact halt (P.length - 1) (by omega)
                rw [hce] at hcl
                exact hc_next_ne_last (Option.some.inj hcl)
        -- Now `P ++ [e]` is a strictly longer `{α, β}`-alternating path starting at `x`!
        have hpath_ext : G.IsPathFrom x z (P ++ [e]) := by
          refine ⟨vs ++ [z], hw.append_singleton hlast he hyz, ?_, ?_, ?_⟩
          · cases vs with
            | nil => simp at hhead
            | cons a t => simpa using hhead
          · simp
          · exact List.nodup_append.mpr ⟨hnodup, List.nodup_singleton z,
              fun a ha b hb hab => by simp at hb; subst hb; subst hab; exact hz_not_mem ha⟩
        have halt_ext : AltColors χ c₁ c₂ (P ++ [e]) := halt.append_singleton hce
        have hP_ext : G.IsAltPathFrom χ α β x z (P ++ [e]) := by
          refine ⟨hpath_ext, ?_⟩
          rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl halt_ext
          · exact Or.inr halt_ext
        have hle := hmax z (P ++ [e]) hP_ext
        simp at hle
      dsimp only [c_next] at hc_next_miss
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at hc_next_miss
      · exact Or.inl hc_next_miss
      · exact Or.inr hc_next_miss
      · exact Or.inr hc_next_miss
      · exact Or.inl hc_next_miss
    rcases hP.2 with h1 | h2
    · exact hstep (Or.inl ⟨rfl, rfl⟩) h1
    · exact hstep (Or.inr ⟨rfl, rfl⟩) h2

/-- The maximal `{α, β}`-alternating path starting at `x` together with its ending vertex
(Section 2). Whenever `G.IsPartialColoring κ χ`, `α, β ∈ Finset.Icc 1 κ`, and one of `α, β` is
missing at `x`, this is the unique pair `(P, y)` satisfying `IsMaxAltPathFrom G κ χ α β x y P`. -/
noncomputable def maxAltPathWithEnd [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (α β : ℕ) (x : V) : List E × V := by
  classical
  exact if h : ∃ y P, G.IsMaxAltPathFrom κ χ α β x y P then
    (h.choose_spec.choose, h.choose)
  else ([], x)

/-- The maximal `{α, β}`-alternating path starting at `x` (Section 2). -/
noncomputable def maxAltPath [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (α β : ℕ) (x : V) : List E :=
  (G.maxAltPathWithEnd κ χ α β x).1

/-- The ending vertex of the maximal `{α, β}`-alternating path starting at `x` (Section 2). -/
noncomputable def maxAltPathEnd [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (α β : ℕ) (x : V) : V :=
  (G.maxAltPathWithEnd κ χ α β x).2

theorem maxAltPath_spec [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x : V} (hx : α ∈ G.miss κ χ x ∨ β ∈ G.miss κ χ x) :
    G.IsMaxAltPathFrom κ χ α β x (G.maxAltPathEnd κ χ α β x) (G.maxAltPath κ χ α β x) := by
  have hex : ∃ y P, G.IsMaxAltPathFrom κ χ α β x y P :=
    exists_maxAltPathFrom hχ hα hβ hx
  simp only [maxAltPath, maxAltPathEnd, maxAltPathWithEnd, hex, ↓reduceDIte]
  exact hex.choose_spec.choose_spec

theorem maxAltPath_eq_of_isMaxAltPathFrom [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) :
    G.maxAltPath κ χ α β x = P ∧ G.maxAltPathEnd κ χ α β x = y := by
  have hex : ∃ y' P', G.IsMaxAltPathFrom κ χ α β x y' P' := ⟨y, P, hP⟩
  simp only [maxAltPath, maxAltPathEnd, maxAltPathWithEnd, hex, ↓reduceDIte]
  exact IsMaxAltPathFrom.unique hχ hex.choose_spec.choose_spec hP

theorem maxAltPath_symm [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x : V} (hx : α ∈ G.miss κ χ x ∨ β ∈ G.miss κ χ x) :
    G.maxAltPath κ χ α β x = G.maxAltPath κ χ β α x ∧
    G.maxAltPathEnd κ χ α β x = G.maxAltPathEnd κ χ β α x := by
  have h1 := maxAltPath_spec hχ hα hβ hx
  exact (maxAltPath_eq_of_isMaxAltPathFrom hχ h1.symm).imp Eq.symm Eq.symm

end EdgeGraph

end Vizing
