module

public import Vizing.ColorUFans.Basic

/-!
# Alternating path lemmas for Section 8 (`Color-U-Fans`)

This file proves the alternating-path properties needed by `Prime-U-Fans` (Section 8.1) and
`Activate-U-Fans` (Section 8.2):

* Color-count preservation and non-increase under flipping maximal alternating paths
  (`colorCount_flipPath_of_ne`, `colorCount_add_flipPath`,
  `IsMaxAltPathFrom.colorCount_flipPath_le_of_miss_right`).
* Independence of color-disjoint flips (`mem_miss_flipPath_of_ne_colors`,
  `IsMaxAltPathFrom.flipPath_of_disjoint_colors`).
* Endpoint symmetry (`maxAltPathEnd_eq_iff`), internal-vertex palette exclusion
  (`IsMaxAltPathFrom.not_miss_of_internal`), and vertex/edge disjointness of distinct maximal
  `{α, β}`-alternating paths (`IsMaxAltPathFrom.disjoint_of_ne_endpoints`,
  `IsMaxAltPathFrom.flipPath_of_disjoint_path`).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Flipping a path preserves the sum `colorCount α + colorCount β` whenever `α ≠ β`. -/
theorem colorCount_add_flipPath [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ)
    {α β : ℕ} (hne : α ≠ β) (P : List E) :
    G.colorCount (flipPath χ α β P) α + G.colorCount (flipPath χ α β P) β =
      G.colorCount χ α + G.colorCount χ β := by
  have hunion : ∀ χ' : E → Option ℕ,
      G.colorCount χ' α + G.colorCount χ' β =
        (G.edges.filter fun e => χ' e = some α ∨ χ' e = some β).card := by
    intro χ'
    rw [colorCount, colorCount, ← Finset.card_union_of_disjoint]
    · congr 1; ext e; simp [mem_colorClass, and_or_left]
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [mem_colorClass] at he₁ he₂
      exact hne (Option.some.inj (he₁.2.symm.trans he₂.2))
  rw [hunion, hunion]
  congr 1; ext e
  simp only [Finset.mem_filter]
  refine and_congr_right fun _ => ?_
  dsimp [flipPath]
  split_ifs
  · rw [swapColor_eq_some_iff, swapColor_eq_some_iff, swapColor_some_left, swapColor_some_right]
    exact Or.comm
  · rfl

/-- Counting even vs odd indices in `Finset.range n`: there are at least as many even indices
as odd indices. -/
private theorem card_even_ge_odd (n : ℕ) :
    ((Finset.range n).filter fun i => i % 2 = 1).card ≤
      ((Finset.range n).filter fun i => i % 2 = 0).card := by
  refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
  · intro i hi
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
    omega
  · intro i hi j hj heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
    dsimp only at heq
    omega

/-- If `P` is a maximal `{c₁, c₂}`-alternating path starting at `x` with `c₂ ∈ miss_χ(x)`,
then flipping `P` never increases the number of `c₁`-colored edges (used in Claim 8.1). -/
theorem IsMaxAltPathFrom.colorCount_flipPath_le_of_miss_right [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c₁ c₂ : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c₁ c₂ x y P) (hc₂ : c₂ ∈ G.miss κ χ x) :
    G.colorCount (flipPath χ c₁ c₂ P) c₁ ≤ G.colorCount χ c₁ := by
  by_cases hnil : P = []
  · subst hnil; simp
  have hne : c₁ ≠ c₂ := hP.ne_colors_of_ne_nil hnil
  obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hc₂ hnil
  -- Partition `colorClass` into edges outside `P` (unchanged) and edges inside `P`.
  have hsplit : ∀ χ' : E → Option ℕ,
      G.colorCount χ' c₁ =
        ((G.colorClass χ' c₁).filter fun e => e ∉ P).card +
        ((G.colorClass χ' c₁).filter fun e => e ∈ P).card := fun χ' => by
    rw [colorCount, ← Finset.card_filter_add_card_filter_not (s := G.colorClass χ' c₁)
      (p := fun e => e ∉ P)]
    simp
  rw [hsplit (flipPath χ c₁ c₂ P), hsplit χ]
  have hout : ((G.colorClass (flipPath χ c₁ c₂ P) c₁).filter fun e => e ∉ P) =
      ((G.colorClass χ c₁).filter fun e => e ∉ P) := by
    ext e
    simp only [Finset.mem_filter, mem_colorClass]
    constructor <;> rintro ⟨⟨he, hc⟩, hnot⟩
    · exact ⟨⟨he, by rwa [flipPath_of_not_mem _ _ _ hnot] at hc⟩, hnot⟩
    · exact ⟨⟨he, by rw [flipPath_of_not_mem _ _ _ hnot]; exact hc⟩, hnot⟩
  rw [hout]
  refine Nat.add_le_add_left ?_ _
  -- Inside `P`, `χ` has `c₁` at even indices and `flipPath` has `c₁` at odd indices.
  have hbij_orig : ((G.colorClass χ c₁).filter fun e => e ∈ P).card =
      ((Finset.range P.length).filter fun i => i % 2 = 0).card := by
    symm
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hip := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, mem_colorClass]
      refine ⟨⟨hP.1.1.edges_mem (List.getElem_mem hir), ?_⟩, List.getElem_mem hir⟩
      simpa [hip] using halt i hir
    · intro i hi j hj heq
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
      exact congrArg Fin.val (hinj (a₁ := ⟨i, hir⟩) (a₂ := ⟨j, hjr⟩) heq)
    · intro e he
      simp only [Finset.mem_filter, mem_colorClass] at he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
      have hci := halt i hi
      rw [he.1.2] at hci
      by_contra hodd
      simp only [hodd, ↓reduceIte, Option.some.injEq] at hci
      exact hne hci
  have hbij_flip : ((G.colorClass (flipPath χ c₁ c₂ P) c₁).filter fun e => e ∈ P).card =
      ((Finset.range P.length).filter fun i => i % 2 = 1).card := by
    symm
    refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      ?_ ?_ ?_
    · intro i hi
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hip := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_filter, mem_colorClass]
      refine ⟨⟨hP.1.1.edges_mem (List.getElem_mem hir), ?_⟩, List.getElem_mem hir⟩
      rw [flipPath_of_mem _ _ _ (List.getElem_mem hir)]
      have hci := halt i hir
      have hnot0 : ¬ (i % 2 = 0) := by omega
      simp only [hnot0, ↓reduceIte] at hci
      rw [hci, swapColor_some_right]
    · intro i hi j hj heq
      have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
      exact congrArg Fin.val (hinj (a₁ := ⟨i, hir⟩) (a₂ := ⟨j, hjr⟩) heq)
    · intro e he
      simp only [Finset.mem_filter, mem_colorClass] at he
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.2
      refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
      have hci := halt i hi
      have hfl := he.1.2
      rw [flipPath_of_mem _ _ _ (List.getElem_mem hi), hci] at hfl
      by_cases hp : i % 2 = 0
      · simp only [hp, ↓reduceIte, swapColor_some_left, Option.some.injEq] at hfl
        exact absurd hfl.symm hne
      · omega
  rw [hbij_orig, hbij_flip]
  exact card_even_ge_odd P.length

/-- Flipping a path with colors `{c₁, c₂}` preserves membership of any color `d ∉ {c₁, c₂}` in
`miss(z)` at every vertex `z`. -/
theorem mem_miss_flipPath_of_ne_colors [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {c₁ c₂ d : ℕ} (hd₁ : d ≠ c₁) (hd₂ : d ≠ c₂) (P : List E) (z : V) :
    d ∈ G.miss κ (flipPath χ c₁ c₂ P) z ↔ d ∈ G.miss κ χ z := by
  simp only [mem_miss]
  refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun _ => ?_
  dsimp [flipPath]
  split_ifs
  · rw [swapColor_eq_some_iff, swapColor_some_of_ne hd₁ hd₂]
  · rfl

/-- Flipping a path with colors `{c₁, c₂}` preserves any maximal `{d₁, d₂}`-alternating path
whenever `{c₁, c₂}` and `{d₁, d₂}` are disjoint. -/
theorem IsMaxAltPathFrom.flipPath_of_disjoint_colors [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c₁ c₂ d₁ d₂ : ℕ}
    (h11 : d₁ ≠ c₁) (h12 : d₁ ≠ c₂) (h21 : d₂ ≠ c₁) (h22 : d₂ ≠ c₂)
    (Q : List E) {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ d₁ d₂ x y P) :
    G.IsMaxAltPathFrom κ (flipPath χ c₁ c₂ Q) d₁ d₂ x y P := by
  have hcol : ∀ a b, (a = d₁ ∧ b = d₂ ∨ a = d₂ ∧ b = d₁) → AltColors χ a b P →
      AltColors (flipPath χ c₁ c₂ Q) a b P := by
    intro a b hab halt i hi
    have hci := halt i hi
    by_cases hmem : P[i] ∈ Q
    · rw [flipPath_of_mem _ _ _ hmem, hci]
      by_cases hp : i % 2 = 0
      · simp only [hp, ↓reduceIte]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact swapColor_some_of_ne h11 h12
        · exact swapColor_some_of_ne h21 h22
      · simp only [hp, ↓reduceIte]
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact swapColor_some_of_ne h21 h22
        · exact swapColor_some_of_ne h11 h12
    · rw [flipPath_of_not_mem _ _ _ hmem]
      exact hci
  refine ⟨⟨hP.1.1, ?_⟩, ?_, ?_⟩
  · rcases hP.1.2 with ha | hb
    · exact Or.inl (hcol d₁ d₂ (Or.inl ⟨rfl, rfl⟩) ha)
    · exact Or.inr (hcol d₂ d₁ (Or.inr ⟨rfl, rfl⟩) hb)
  · intro hnil
    have h := hP.2.1 hnil
    exact ⟨(mem_miss_flipPath_of_ne_colors h11 h12 Q x).mpr h.1,
           (mem_miss_flipPath_of_ne_colors h21 h22 Q x).mpr h.2⟩
  · intro hne
    have h := hP.2.2 hne
    refine ⟨?_, ?_⟩
    · rcases h.1 with ha | hb
      · exact Or.inl ((mem_miss_flipPath_of_ne_colors h11 h12 Q x).mpr ha)
      · exact Or.inr ((mem_miss_flipPath_of_ne_colors h21 h22 Q x).mpr hb)
    · rcases h.2 with ha | hb
      · exact Or.inl ((mem_miss_flipPath_of_ne_colors h11 h12 Q y).mpr ha)
      · exact Or.inr ((mem_miss_flipPath_of_ne_colors h21 h22 Q y).mpr hb)

/-- Symmetry of endpoints of maximal `{α, β}`-alternating paths: for vertices `x, y` each missing
at least one of `α, β`, `maxAltPathEnd x = y ↔ maxAltPathEnd y = x`. -/
theorem maxAltPathEnd_eq_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} (hx : α ∈ G.miss κ χ x ∨ β ∈ G.miss κ χ x)
    (hy : α ∈ G.miss κ χ y ∨ β ∈ G.miss κ χ y) :
    G.maxAltPathEnd κ χ α β x = y ↔ G.maxAltPathEnd κ χ α β y = x := by
  constructor <;> intro heq
  · have hP := maxAltPath_spec hχ hα hβ hx
    rw [heq] at hP
    exact (maxAltPath_eq_of_isMaxAltPathFrom hχ hP.reverse).2
  · have hP := maxAltPath_spec hχ hα hβ hy
    rw [heq] at hP
    exact (maxAltPath_eq_of_isMaxAltPathFrom hχ hP.reverse).2

/-- If `P` is a maximal `{α, β}`-alternating path from `x` to `y` and `z` is an internal vertex of
`P` (meaning `z` lies on `P`'s vertex sequence and `z ≠ x`, `z ≠ y`), then neither `α` nor `β` is
missing at `z`. -/
theorem IsMaxAltPathFrom.not_miss_of_internal [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {α β : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) {vs : List V} (hw : G.WalkVertices P vs)
    (hhead : vs.head? = some x) (hlast : vs.getLast? = some y)
    {z : V} (hz : z ∈ vs) (hzx : z ≠ x) (hzy : z ≠ y) :
    α ∉ G.miss κ χ z ∧ β ∉ G.miss κ χ z := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  have hvl := hw.1
  have hi0 : 0 < i := by
    by_contra h0
    have hieq : i = 0 := by omega
    subst hieq
    cases vs with
    | nil => simp at hi
    | cons a t => simp at hhead; exact hzx hhead
  have hilt : i < P.length := by
    by_contra hge
    have hieq : i = P.length := by omega
    subst hieq
    have hvs_ne : vs ≠ [] := by intro hnil; simp [hnil] at hvl
    have hgl := List.getLast?_eq_some_getLast hvs_ne
    rw [hlast] at hgl
    have h1 := Option.some.inj hgl.symm
    rw [List.getLast_eq_getElem] at h1
    have h2 : vs[P.length]'(by omega) = y := by convert h1 using 2; omega
    exact hzy h2
  have he_prev := hw.2 (i - 1) (by omega)
  have he_curr := hw.2 i hilt
  have hz_prev : vs[i] ∈ G.ends P[i - 1] := by
    rw [he_prev.2]
    have hidx : i - 1 + 1 = i := by omega
    simp only [hidx]; exact Sym2.mem_mk_right _ _
  have hz_curr : vs[i] ∈ G.ends P[i] := by
    rw [he_curr.2]; exact Sym2.mem_mk_left _ _
  have hcheck : ∀ a b, AltColors χ a b P → a ∉ G.miss κ χ vs[i] ∧ b ∉ G.miss κ χ vs[i] := by
    intro a b hab
    have hcp := hab (i - 1) (by omega)
    have hcc := hab i hilt
    by_cases hp : i % 2 = 0
    · have hp' : (i - 1) % 2 = 1 := by omega
      simp only [hp, ↓reduceIte] at hcc
      simp only [hp'] at hcp
      exact ⟨not_mem_miss_of_color he_curr.1 hz_curr hcc,
             not_mem_miss_of_color he_prev.1 hz_prev (by simpa using hcp)⟩
    · have hp' : (i - 1) % 2 = 0 := by omega
      simp only [hp, ↓reduceIte] at hcc
      simp only [hp', ↓reduceIte] at hcp
      exact ⟨not_mem_miss_of_color he_prev.1 hz_prev hcp,
             not_mem_miss_of_color he_curr.1 hz_curr hcc⟩
  rcases hP.1.2 with ha | hb
  · exact hcheck α β ha
  · exact (hcheck β α hb).symm

/-- Two maximal `{α, β}`-alternating paths `P₁` (from `x₁` to `y₁`) and `P₂` (from `x₂` to `y₂`)
with `x₂ ≠ x₁` and `x₂ ≠ y₁` are completely vertex-disjoint and edge-disjoint, and `y₂ ∉ {x₁, y₁}`. -/
theorem IsMaxAltPathFrom.disjoint_of_ne_endpoints [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} {x₁ y₁ x₂ y₂ : V} {P₁ P₂ : List E}
    (hP₁ : G.IsMaxAltPathFrom κ χ α β x₁ y₁ P₁)
    (hP₂ : G.IsMaxAltPathFrom κ χ α β x₂ y₂ P₂)
    (hne₁ : x₂ ≠ x₁) (hne₂ : x₂ ≠ y₁) :
    (∀ vs₁ vs₂, G.WalkVertices P₁ vs₁ → vs₁.head? = some x₁ →
      G.WalkVertices P₂ vs₂ → vs₂.head? = some x₂ →
      ∀ z, z ∈ vs₁ → z ∉ vs₂) ∧
    (∀ e, e ∈ P₁ → e ∉ P₂) ∧
    y₂ ≠ x₁ ∧ y₂ ≠ y₁ := by
  have hx₂_miss : α ∈ G.miss κ χ x₂ ∨ β ∈ G.miss κ χ x₂ := by
    by_cases h : P₂ = []
    · exact Or.inl (hP₂.2.1 h).1
    · exact (hP₂.2.2 h).1
  have hvs_disj : ∀ vs₁ vs₂, G.WalkVertices P₁ vs₁ → vs₁.head? = some x₁ →
      G.WalkVertices P₂ vs₂ → vs₂.head? = some x₂ → ∀ z, z ∈ vs₁ → z ∉ vs₂ := by
    intro vs₁ vs₂ hw₁ hh₁ hw₂ hh₂
    obtain ⟨vs₁', hw₁', hh₁', hl₁', hnd₁'⟩ := hP₁.1.1
    obtain ⟨vs₂', hw₂', hh₂', hl₂', hnd₂'⟩ := hP₂.1.1
    have heq₁ : vs₁ = vs₁' := WalkVertices.unique hw₁ hw₁' (hh₁.trans hh₁'.symm)
    have heq₂ : vs₂ = vs₂' := WalkVertices.unique hw₂ hw₂' (hh₂.trans hh₂'.symm)
    subst heq₁; subst heq₂
    have hvl₁ := hw₁.1
    have hvl₂ := hw₂.1
    -- `x₂ ∉ vs₁`: otherwise `x₂` is internal to `P₁`, contradicting `hx₂_miss`.
    have hx₂_not : x₂ ∉ vs₁ := by
      intro hx₂_mem
      have hnot := hP₁.not_miss_of_internal hw₁ hh₁ hl₁' hx₂_mem hne₁ hne₂
      rcases hx₂_miss with ha | hb
      · exact hnot.1 ha
      · exact hnot.2 hb
    -- By induction on `j < vs₂.length`, `vs₂[j] ∉ vs₁`!
    have hind : ∀ j (hj : j < vs₂.length), vs₂[j] ∉ vs₁ := by
      intro j
      induction j with
      | zero =>
        intro hj
        have h0 : vs₂[0] = x₂ := by
          cases vs₂ with
          | nil => simp at hj
          | cons a t => simpa using hh₂
        rw [h0]; exact hx₂_not
      | succ k ih =>
        intro hk hmem
        have hkP : k < P₂.length := by omega
        have hk_not : vs₂[k] ∉ vs₁ := ih (by omega)
        -- Edge `P₂[k]` connects `vs₂[k] ∉ vs₁` and `vs₂[k+1] ∈ vs₁` with color `c ∈ {α, β}`.
        have hek := hw₂.2 k hkP
        have hne_ab : α ≠ β := hP₂.ne_colors_of_ne_nil (List.ne_nil_of_length_pos (by omega))
        have hc_ab : χ P₂[k] = some α ∨ χ P₂[k] = some β := by
          rcases hP₂.1.2 with ha | hb
          · have h := ha k hkP; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
          · have h := hb k hkP; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
        have hinc : vs₂[k + 1] ∈ G.ends P₂[k] := by
          rw [hek.2]; exact Sym2.mem_mk_right _ _
        -- `vs₂[k+1]` is in `vs₁`. Could it be internal to `P₁`?
        by_cases h1 : vs₂[k + 1] = x₁
        · -- `vs₂[k+1] = x₁`, so `P₂[k]` is incident to `x₁` with color `c ∈ {α, β}`.
          -- If `P₁ = []`, both `α, β ∈ miss(x₁)`, impossible!
          by_cases hP₁nil : P₁ = []
          · have hm := hP₁.2.1 hP₁nil
            rcases hc_ab with ha | hb
            · exact (mem_miss.mp hm.1).2 _ hek.1 (h1 ▸ hinc) ha
            · exact (mem_miss.mp hm.2).2 _ hek.1 (h1 ▸ hinc) hb
          · -- `P₁ ≠ []`: `P₁[0]` is the unique edge at `x₁` with color in `{α, β}`!
            have hP₁pos : 0 < P₁.length := List.length_pos_iff.mpr hP₁nil
            have he0 := hw₁.2 0 hP₁pos
            have hx₁0 : vs₁[0]'(by omega) = x₁ := by
              cases vs₁ with
              | nil => simp at hvl₁
              | cons a t => simpa using hh₁
            have hx₁_e0 : x₁ ∈ G.ends P₁[0] := by rw [he0.2, hx₁0]; exact Sym2.mem_mk_left _ _
            have hPeq : P₂[k] = P₁[0] := by
              rcases (hP₁.2.2 hP₁nil).1 with hαx | hβx
              · obtain ⟨halt, _⟩ := hP₁.first_altColors_of_miss hαx hP₁nil
                have hcβ : χ P₂[k] = some β := hc_ab.resolve_left fun ha =>
                  (mem_miss.mp hαx).2 _ hek.1 (h1 ▸ hinc) ha
                exact hχ.eq_of_mem_ends_color hek.1 he0.1 (h1 ▸ hinc) hx₁_e0 hcβ
                  (by simpa using halt 0 hP₁pos)
              · obtain ⟨halt, _⟩ := hP₁.symm.first_altColors_of_miss hβx hP₁nil
                have hcα : χ P₂[k] = some α := hc_ab.resolve_right fun hb =>
                  (mem_miss.mp hβx).2 _ hek.1 (h1 ▸ hinc) hb
                exact hχ.eq_of_mem_ends_color hek.1 he0.1 (h1 ▸ hinc) hx₁_e0 hcα
                  (by simpa using halt 0 hP₁pos)
            have hs : s(vs₂[k]'(by omega), x₁) = s(x₁, vs₁[1]'(by omega)) := by
              calc s(vs₂[k]'(by omega), x₁)
                  = s(vs₂[k]'(by omega), vs₂[k + 1]'(by omega)) := by rw [h1]
                _ = G.ends P₂[k] := hek.2.symm
                _ = G.ends P₁[0] := by rw [hPeq]
                _ = s(vs₁[0]'(by omega), vs₁[0 + 1]'(by omega)) := he0.2
                _ = s(x₁, vs₁[1]'(by omega)) := by rw [hx₁0]
            rw [Sym2.eq_swap] at hs
            have hv1 : vs₂[k]'(by omega) = vs₁[1]'(by omega) := Sym2.congr_right.mp hs
            exact hk_not (hv1 ▸ List.getElem_mem (by omega))
        · by_cases h2 : vs₂[k + 1] = y₁
          · -- Symmetric at `y₁` using `hP₁.reverse`!
            by_cases hP₁nil : P₁ = []
            · have hyx := (hP₁nil ▸ hP₁.1.1).eq_of_nil
              exact h1 (h2.trans hyx.symm)
            · have hP₁pos : 0 < P₁.length := List.length_pos_iff.mpr hP₁nil
              have heL := hw₁.2 (P₁.length - 1) (by omega)
              have hvs₁_ne : vs₁ ≠ [] := by intro hnil; simp [hnil] at hvl₁
              have hy₁L : vs₁[P₁.length]'(by omega) = y₁ := by
                have hgl := List.getLast?_eq_some_getLast hvs₁_ne
                rw [hl₁'] at hgl
                have htmp := Option.some.inj hgl.symm
                rw [List.getLast_eq_getElem] at htmp
                convert htmp using 2; omega
              have hidx : P₁.length - 1 + 1 = P₁.length := by omega
              have hy₁_eL : y₁ ∈ G.ends P₁[P₁.length - 1] := by
                rw [heL.2]; simp only [hidx, hy₁L]; exact Sym2.mem_mk_right _ _
              have hrev := hP₁.reverse
              have hrev_ne : P₁.reverse ≠ [] := by simp [hP₁nil]
              have hP0_rev : P₁.reverse[0]'(by simp; omega) = P₁[P₁.length - 1]'(by omega) := by
                simp [List.getElem_reverse]
              have hPeq : P₂[k] = P₁[P₁.length - 1] := by
                rcases (hP₁.2.2 hP₁nil).2 with hαy | hβy
                · obtain ⟨halt, _⟩ := hrev.first_altColors_of_miss hαy hrev_ne
                  have hcβ : χ P₂[k] = some β := hc_ab.resolve_left fun ha =>
                    (mem_miss.mp hαy).2 _ hek.1 (h2 ▸ hinc) ha
                  have hlastc : χ P₁[P₁.length - 1] = some β := by
                    have h0 := halt 0 (by simp; omega)
                    simp only [Nat.zero_mod, ↓reduceIte, hP0_rev] at h0
                    exact h0
                  exact hχ.eq_of_mem_ends_color hek.1 heL.1 (h2 ▸ hinc) hy₁_eL hcβ hlastc
                · obtain ⟨halt, _⟩ := hrev.symm.first_altColors_of_miss hβy hrev_ne
                  have hcα : χ P₂[k] = some α := hc_ab.resolve_right fun hb =>
                    (mem_miss.mp hβy).2 _ hek.1 (h2 ▸ hinc) hb
                  have hlastc : χ P₁[P₁.length - 1] = some α := by
                    have h0 := halt 0 (by simp; omega)
                    simp only [Nat.zero_mod, ↓reduceIte, hP0_rev] at h0
                    exact h0
                  exact hχ.eq_of_mem_ends_color hek.1 heL.1 (h2 ▸ hinc) hy₁_eL hcα hlastc
              have hs : s(vs₂[k]'(by omega), y₁) = s(vs₁[P₁.length - 1]'(by omega), y₁) := by
                calc s(vs₂[k]'(by omega), y₁)
                    = s(vs₂[k]'(by omega), vs₂[k + 1]'(by omega)) := by rw [h2]
                  _ = G.ends P₂[k] := hek.2.symm
                  _ = G.ends P₁[P₁.length - 1] := by rw [hPeq]
                  _ = s(vs₁[P₁.length - 1]'(by omega), vs₁[P₁.length - 1 + 1]'(by omega)) := heL.2
                  _ = s(vs₁[P₁.length - 1]'(by omega), y₁) := by simp only [hidx, hy₁L]
              have hvL : vs₂[k]'(by omega) = vs₁[P₁.length - 1]'(by omega) := Sym2.congr_left.mp hs
              exact hk_not (hvL ▸ List.getElem_mem (by omega))
          · -- Internal vertex of `P₁`: `P₂[k]` must match one of the two edges of `P₁` at `vs₁[i]`,
            -- forcing `vs₂[k] ∈ vs₁`, contradiction!
            obtain ⟨i, hi, hvi⟩ := List.getElem_of_mem hmem
            have hi0 : 0 < i := by
              by_contra h0
              have hieq : i = 0 := by omega
              cases vs₁ with
              | nil => simp at hi
              | cons a t =>
                simp at hh₁
                have hvi' : a = vs₂[k + 1] := by simpa [hieq] using hvi
                exact h1 (hvi'.symm.trans hh₁)
            have hilt : i < P₁.length := by
              by_contra hge
              have hieq : i = P₁.length := by omega
              have hvs₁_ne : vs₁ ≠ [] := by intro hnil; simp [hnil] at hvl₁
              have hgl := List.getLast?_eq_some_getLast hvs₁_ne
              rw [hl₁'] at hgl
              have htmp := Option.some.inj hgl.symm
              rw [List.getLast_eq_getElem] at htmp
              have hy₁L : vs₁[P₁.length]'(by omega) = y₁ := by convert htmp using 2; omega
              have hvi' : vs₁[P₁.length]'(by omega) = vs₂[k + 1] := by simpa [hieq] using hvi
              exact h2 (hvi'.symm.trans hy₁L)
            have he_prev := hw₁.2 (i - 1) (by omega)
            have he_curr := hw₁.2 i hilt
            have hidx : i - 1 + 1 = i := by omega
            have hz_prev : vs₁[i] ∈ G.ends P₁[i - 1] := by
              rw [he_prev.2]; simp only [hidx]; exact Sym2.mem_mk_right _ _
            have hz_curr : vs₁[i] ∈ G.ends P₁[i] := by
              rw [he_curr.2]; exact Sym2.mem_mk_left _ _
            have hmatch : P₂[k] = P₁[i - 1] ∨ P₂[k] = P₁[i] := by
              have hsub : ∀ a b, AltColors χ a b P₁ → (χ P₂[k] = some a ∨ χ P₂[k] = some b) →
                  P₂[k] = P₁[i - 1] ∨ P₂[k] = P₁[i] := by
                intro a b hab hcab
                have hcp := hab (i - 1) (by omega)
                have hcc := hab i hilt
                by_cases hp : i % 2 = 0
                · have hp' : (i - 1) % 2 = 1 := by omega
                  simp only [hp, ↓reduceIte] at hcc
                  simp only [hp'] at hcp
                  rcases hcab with ha | hb
                  · exact Or.inr (hχ.eq_of_mem_ends_color hek.1 he_curr.1 (hvi ▸ hinc) hz_curr ha hcc)
                  · exact Or.inl (hχ.eq_of_mem_ends_color hek.1 he_prev.1 (hvi ▸ hinc) hz_prev hb (by simpa using hcp))
                · have hp' : (i - 1) % 2 = 0 := by omega
                  simp only [hp, ↓reduceIte] at hcc
                  simp only [hp', ↓reduceIte] at hcp
                  rcases hcab with ha | hb
                  · exact Or.inl (hχ.eq_of_mem_ends_color hek.1 he_prev.1 (hvi ▸ hinc) hz_prev ha hcp)
                  · exact Or.inr (hχ.eq_of_mem_ends_color hek.1 he_curr.1 (hvi ▸ hinc) hz_curr hb hcc)
              rcases hP₁.1.2 with ha | hb
              · exact hsub α β ha hc_ab
              · exact hsub β α hb hc_ab.symm
            rcases hmatch with heq | heq
            · have hs : s(vs₂[k]'(by omega), vs₁[i]) = s(vs₁[i - 1]'(by omega), vs₁[i]) := by
                calc s(vs₂[k]'(by omega), vs₁[i])
                    = s(vs₂[k]'(by omega), vs₂[k + 1]'(by omega)) := by rw [hvi]
                  _ = G.ends P₂[k] := hek.2.symm
                  _ = G.ends P₁[i - 1] := by rw [heq]
                  _ = s(vs₁[i - 1]'(by omega), vs₁[i - 1 + 1]'(by omega)) := he_prev.2
                  _ = s(vs₁[i - 1]'(by omega), vs₁[i]) := by simp only [hidx]
              have hv := Sym2.congr_left.mp hs
              exact hk_not (hv ▸ List.getElem_mem (by omega))
            · have hs : s(vs₂[k]'(by omega), vs₁[i]) = s(vs₁[i], vs₁[i + 1]'(by omega)) := by
                calc s(vs₂[k]'(by omega), vs₁[i])
                    = s(vs₂[k]'(by omega), vs₂[k + 1]'(by omega)) := by rw [hvi]
                  _ = G.ends P₂[k] := hek.2.symm
                  _ = G.ends P₁[i] := by rw [heq]
                  _ = s(vs₁[i], vs₁[i + 1]'(by omega)) := he_curr.2
              rw [Sym2.eq_swap] at hs
              have hv := Sym2.congr_right.mp hs
              exact hk_not (hv ▸ List.getElem_mem (by omega))
    intro z hz₁ hz₂
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz₂
    exact hind j hj hz₁
  obtain ⟨vs₁, hw₁, hh₁, hl₁, _⟩ := hP₁.1.1
  obtain ⟨vs₂, hw₂, hh₂, hl₂, _⟩ := hP₂.1.1
  have hdisj := hvs_disj vs₁ vs₂ hw₁ hh₁ hw₂ hh₂
  have hx₁_mem : x₁ ∈ vs₁ := List.mem_of_head? hh₁
  have hy₁_mem : y₁ ∈ vs₁ := List.mem_of_getLast? hl₁
  have hy₂_mem : y₂ ∈ vs₂ := List.mem_of_getLast? hl₂
  refine ⟨hvs_disj, ?_, ?_, ?_⟩
  · intro e he₁ he₂
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₁
    obtain ⟨j, hj, heq⟩ := List.getElem_of_mem he₂
    have h1 := (hw₁.2 i hi).2
    have h2 := (hw₂.2 j hj).2
    rw [← heq] at h1
    have hmem : vs₁[i]'(by rw [hw₁.1]; omega) ∈ s(vs₂[j]'(by rw [hw₂.1]; omega),
        vs₂[j + 1]'(by rw [hw₂.1]; omega)) := by
      rw [← h2, h1]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hmem
    rcases hmem with h | h
    · exact hdisj _ (List.getElem_mem (by rw [hw₁.1]; omega))
        (h.symm ▸ List.getElem_mem (by rw [hw₂.1]; omega))
    · exact hdisj _ (List.getElem_mem (by rw [hw₁.1]; omega))
        (h.symm ▸ List.getElem_mem (by rw [hw₂.1]; omega))
  · intro h; exact hdisj x₁ hx₁_mem (h ▸ hy₂_mem)
  · intro h; exact hdisj y₁ hy₁_mem (h ▸ hy₂_mem)

/-- Flipping a maximal `{α, β}`-path `P₁` leaves any vertex-disjoint maximal `{α, β}`-path `P₂`
a maximal `{α, β}`-alternating path in the flipped coloring. -/
theorem IsMaxAltPathFrom.flipPath_of_disjoint_path [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} {x₁ y₁ x₂ y₂ : V} {P₁ P₂ : List E}
    (hP₁ : G.IsMaxAltPathFrom κ χ α β x₁ y₁ P₁)
    (hP₂ : G.IsMaxAltPathFrom κ χ α β x₂ y₂ P₂)
    (hne₁ : x₂ ≠ x₁) (hne₂ : x₂ ≠ y₁) :
    G.IsMaxAltPathFrom κ (flipPath χ α β P₁) α β x₂ y₂ P₂ := by
  obtain ⟨_, hed, hy₂x₁, hy₂y₁⟩ := hP₁.disjoint_of_ne_endpoints hχ hP₂ hne₁ hne₂
  have hmiss_x₂ : G.miss κ (flipPath χ α β P₁) x₂ = G.miss κ χ x₂ :=
    hP₁.miss_flipPath_of_ne hne₁ hne₂
  have hmiss_y₂ : G.miss κ (flipPath χ α β P₁) y₂ = G.miss κ χ y₂ :=
    hP₁.miss_flipPath_of_ne hy₂x₁ hy₂y₁
  have halt : ∀ a b, AltColors χ a b P₂ → AltColors (flipPath χ α β P₁) a b P₂ := by
    intro a b hab i hi
    have hnot : P₂[i] ∉ P₁ := fun hmem => hed _ hmem (List.getElem_mem hi)
    rw [flipPath_of_not_mem _ _ _ hnot]
    exact hab i hi
  refine ⟨⟨hP₂.1.1, ?_⟩, ?_, ?_⟩
  · rcases hP₂.1.2 with ha | hb
    · exact Or.inl (halt α β ha)
    · exact Or.inr (halt β α hb)
  · intro hnil
    rw [hmiss_x₂]; exact hP₂.2.1 hnil
  · intro hne
    rw [hmiss_x₂, hmiss_y₂]; exact hP₂.2.2 hne


end EdgeGraph

end Vizing
