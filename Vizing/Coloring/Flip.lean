module

public import Vizing.Coloring.AltPath

/-!
# Flipping maximal alternating paths and palette changes (Section 2)

This file proves the fundamental properties of flipping a maximal `{α, β}`-alternating path `P`
with endpoints `x` and `y` in a proper partial `κ`-edge coloring `χ`:

* `flipPath` keeps a proper partial `κ`-edge coloring (`IsMaxAltPathFrom.flipPath_isPartialColoring`)
  with the exact same set of uncolored edges (`uncolored_flipPath`).
* `flipPath` is an involution (`flipPath_invol`) and keeps `P` a maximal `{α, β}`-alternating path
  (`IsMaxAltPathFrom.flipPath_isMaxAltPathFrom`).
* `flipPath` leaves the palette `miss_χ(z)` unchanged for every `z ∉ {x, y}`
  (`IsMaxAltPathFrom.miss_flipPath_of_ne`), and swaps the missing color of `{α, β}` at `x` and
  at `y` when `P ≠ []` (`IsMaxAltPathFrom.miss_flipPath_start_of_miss_left`,
  `IsMaxAltPathFrom.miss_flipPath_end_of_miss_left`, `IsMaxAltPathFrom.mem_sdiff_miss_flipPath`).
-/

@[expose] public section

namespace Vizing

/-! ### Basic properties of `swapColor` and `flipPath` -/

@[simp]
theorem swapColor_none (α β : ℕ) : swapColor α β none = none := rfl

theorem swapColor_some_left (α β : ℕ) : swapColor α β (some α) = some β := by
  simp [swapColor]

theorem swapColor_some_right (α β : ℕ) : swapColor α β (some β) = some α := by
  by_cases h : β = α
  · subst h; simp [swapColor]
  · simp [swapColor, h]

theorem swapColor_some_of_ne {α β c : ℕ} (hα : c ≠ α) (hβ : c ≠ β) :
    swapColor α β (some c) = some c := by
  simp [swapColor, hα, hβ]

theorem swapColor_symm (α β : ℕ) (x : Option ℕ) : swapColor α β x = swapColor β α x := by
  cases x with
  | none => rfl
  | some c =>
    dsimp [swapColor]
    by_cases h1 : c = α <;> by_cases h2 : c = β <;> simp [h1, h2]
    · exact fun h => h.symm
    · exact fun h => h.symm

theorem swapColor_invol (α β : ℕ) (x : Option ℕ) : swapColor α β (swapColor α β x) = x := by
  cases x with
  | none => rfl
  | some c =>
    dsimp [swapColor]
    by_cases h1 : c = α
    · subst h1; by_cases h2 : β = c <;> simp [h2]
    · by_cases h2 : c = β
      · subst h2; simp [h1]
      · simp [h1, h2]

theorem swapColor_eq_none_iff (α β : ℕ) (x : Option ℕ) : swapColor α β x = none ↔ x = none := by
  cases x with
  | none => simp [swapColor]
  | some c => dsimp [swapColor]; split_ifs <;> simp

theorem swapColor_eq_some_iff {α β c : ℕ} {x : Option ℕ} :
    swapColor α β x = some c ↔ x = swapColor α β (some c) := by
  constructor
  · intro h; rw [← swapColor_invol α β x, h]
  · intro h; rw [h, swapColor_invol]

@[simp]
theorem flipPath_nil {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ) :
    flipPath χ α β [] = χ := by
  ext e; simp [flipPath]

theorem flipPath_of_not_mem {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ)
    {P : List E} {e : E} (he : e ∉ P) : flipPath χ α β P e = χ e := by
  simp [flipPath, he]

theorem flipPath_of_mem {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ)
    {P : List E} {e : E} (he : e ∈ P) : flipPath χ α β P e = swapColor α β (χ e) := by
  simp [flipPath, he]

theorem flipPath_symm {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ) (P : List E) :
    flipPath χ α β P = flipPath χ β α P := by
  funext e
  dsimp [flipPath]
  split_ifs
  · exact swapColor_symm α β (χ e)
  · rfl

theorem flipPath_reverse {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ) (P : List E) :
    flipPath χ α β P.reverse = flipPath χ α β P := by
  funext e
  simp [flipPath]

theorem flipPath_invol {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ) (P : List E) :
    flipPath (flipPath χ α β P) α β P = χ := by
  funext e
  dsimp [flipPath]
  split_ifs
  · exact swapColor_invol α β (χ e)
  · rfl

theorem flipPath_eq_none_iff {E : Type*} [DecidableEq E] (χ : E → Option ℕ) (α β : ℕ)
    (P : List E) (e : E) : flipPath χ α β P e = none ↔ χ e = none := by
  dsimp [flipPath]
  split_ifs
  · exact swapColor_eq_none_iff α β (χ e)
  · rfl

namespace EdgeGraph

variable {V E : Type*}

@[simp]
theorem uncolored_flipPath [DecidableEq E] (G : EdgeGraph V E) (χ : E → Option ℕ) (α β : ℕ)
    (P : List E) : G.uncolored (flipPath χ α β P) = G.uncolored χ := by
  ext e
  simp [mem_uncolored, flipPath_eq_none_iff]

/-! ### Path incidence helpers -/

private theorem vertex_index_of_mem_ends_path {G : EdgeGraph V E} {P : List E} {vs : List V}
    (hw : G.WalkVertices P vs) {j : ℕ} (hj : j < P.length) {z : V} (hz : z ∈ G.ends P[j]) :
    z = vs[j]'(by rw [hw.1]; omega) ∨ z = vs[j + 1]'(by rw [hw.1]; omega) := by
  rw [(hw.2 j hj).2, Sym2.mem_iff] at hz
  exact hz

private theorem path_edge_at_vertex {G : EdgeGraph V E} {P : List E} {vs : List V}
    (hw : G.WalkVertices P vs) (hnodup : vs.Nodup) {i : ℕ} (hi : i < vs.length)
    {e : E} (heP : e ∈ P) (hze : vs[i] ∈ G.ends e) :
    (∃ h0 : 0 < i, e = P[i - 1]'(by have := hw.1; omega)) ∨
    (∃ hilt : i < P.length, e = P[i]) := by
  have hvl := hw.1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heP
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  rcases vertex_index_of_mem_ends_path hw hj hze with h1 | h2
  · have hfin := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, by omega⟩) h1
    have hij : i = j := by simpa using congrArg Fin.val hfin
    right
    exact ⟨hij ▸ hj, by simp [hij]⟩
  · have hfin := hinj (a₁ := ⟨i, hi⟩) (a₂ := ⟨j + 1, by omega⟩) h2
    have hij : i = j + 1 := by simpa using congrArg Fin.val hfin
    left
    refine ⟨by omega, ?_⟩
    congr 1; omega

private theorem mem_walkVertices_of_mem_path {G : EdgeGraph V E} {P : List E} {vs : List V}
    (hw : G.WalkVertices P vs) {e : E} (heP : e ∈ P) {z : V} (hz : z ∈ G.ends e) : z ∈ vs := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heP
  rcases vertex_index_of_mem_ends_path hw hj hz with h1 | h2
  · rw [h1]; exact List.getElem_mem _
  · rw [h2]; exact List.getElem_mem _

private theorem head_eq_getElem_zero {vs : List V} {x : V} (h : vs.head? = some x)
    (h0 : 0 < vs.length) : vs[0] = x := by
  cases vs with
  | nil => simp at h0
  | cons a t => simpa using h

private theorem getLast_eq_getElem_len {vs : List V} {y : V} {k : ℕ}
    (hlen : vs.length = k + 1) (h : vs.getLast? = some y) : vs[k]'(by omega) = y := by
  have hne : vs ≠ [] := by intro hnil; simp [hnil] at hlen
  have hgl := List.getLast?_eq_some_getLast hne
  rw [h] at hgl
  have h1 := Option.some.inj hgl.symm
  rw [List.getLast_eq_getElem] at h1
  convert h1 using 2; omega

theorem AltColors.flipPath [DecidableEq E] {χ : E → Option ℕ} {c₁ c₂ : ℕ} {P : List E}
    (h : AltColors χ c₁ c₂ P) : AltColors (flipPath χ c₁ c₂ P) c₂ c₁ P := by
  intro i hi
  rw [flipPath_of_mem _ _ _ (List.getElem_mem hi), h i hi]
  by_cases hp : i % 2 = 0
  · simp [hp, swapColor_some_left]
  · simp [hp, swapColor_some_right]

/-! ### Flipping preserves proper partial colorings -/

/-- Flipping a maximal `{α, β}`-alternating path preserves `IsPartialColoring` (Section 2). -/
theorem IsMaxAltPathFrom.flipPath_isPartialColoring [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P) :
    G.IsPartialColoring κ (flipPath χ α β P) := by
  by_cases hnil : P = []
  · subst hnil; simpa using hχ
  obtain ⟨vs, hw, hhead, hlast, hnodup⟩ := hP.1.1
  have hvl := hw.1
  have hne_ab : α ≠ β := hP.ne_colors_of_ne_nil hnil
  have hpos : 0 < P.length := List.length_pos_iff.mpr hnil
  have hflip_alt : AltColors (flipPath χ α β P) α β P ∨ AltColors (flipPath χ α β P) β α P := by
    rcases hP.1.2 with ha | hb
    · exact Or.inr ha.flipPath
    · rw [flipPath_symm]; exact Or.inl hb.flipPath
  refine ⟨?_, ?_⟩
  · -- Part 1: every colored edge in `G.edges` still has color in `[κ]`.
    intro e he c hc
    by_cases heP : e ∈ P
    · rw [flipPath_of_mem _ _ _ heP] at hc
      rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c₀, h0⟩
      · rw [h0] at hc; simp at hc
      · rw [h0] at hc
        dsimp [swapColor] at hc
        split_ifs at hc with h1 h2
        · simp only [Option.some.injEq] at hc; subst hc; exact Finset.mem_Icc.mp hβ
        · simp only [Option.some.injEq] at hc; subst hc; exact Finset.mem_Icc.mp hα
        · simp only [Option.some.injEq] at hc; subst hc; exact hχ.1 e he c₀ h0
    · rw [flipPath_of_not_mem _ _ _ heP] at hc
      exact hχ.1 e he c hc
  · -- Part 2: distinct adjacent edges in `G.edges` have distinct colors.
    intro e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c hc₁ hc₂
    -- Helper: if `e_in ∈ P`, `e_out ∉ P`, both incident to `v`, they cannot share color `c` after flip.
    have hin_out : ∀ {e_in e_out : E}, e_in ∈ G.edges → e_out ∈ G.edges →
        e_in ∈ P → e_out ∉ P → v ∈ G.ends e_in → v ∈ G.ends e_out →
        flipPath χ α β P e_in = some c → flipPath χ α β P e_out = some c → False := by
      intro e_in e_out _ he_out hin hout hvin hvout hcin hcout
      rw [flipPath_of_not_mem _ _ _ hout] at hcout
      have hv_mem : v ∈ vs := mem_walkVertices_of_mem_path hw hin hvin
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv_mem
      -- Determine which color `c` can be (since `e_in ∈ P`, `c ∈ {α, β}`).
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hin
      have hc_ab : c = α ∨ c = β := by
        rcases hflip_alt with ha | hb
        · have h := ha j hj; rw [hcin] at h; have h' := Option.some.inj h
          split_ifs at h' <;> [exact Or.inl h'; exact Or.inr h']
        · have h := hb j hj; rw [hcin] at h; have h' := Option.some.inj h
          split_ifs at h' <;> [exact Or.inr h'; exact Or.inl h']
      by_cases hi0 : i = 0
      · -- `v = x`: `e_in` must be `P[0]`, and `c` was missing at `x` under `χ`!
        subst hi0
        have hx0 : vs[0]'(by omega) = x := head_eq_getElem_zero hhead hi
        rcases path_edge_at_vertex hw hnodup hi hin hvin with ⟨h0, _⟩ | ⟨_, hPe⟩
        · omega
        · -- `P[j] = P[0]`
          rw [hPe] at hcin
          rcases (hP.2.2 hnil).1 with hαx | hβx
          · obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hαx hnil
            have h0c : flipPath χ α β P P[0] = some α := by
              rw [flipPath_of_mem _ _ _ (List.getElem_mem hpos)]
              have := halt 0 hpos; simp only [Nat.zero_mod, ↓reduceIte] at this
              rw [this, swapColor_some_right]
            rw [h0c] at hcin
            have hcα : c = α := (Option.some.inj hcin).symm
            subst hcα
            exact (mem_miss.mp hαx).2 e_out he_out (hx0 ▸ hvout) hcout
          · obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hβx hnil
            have h0c : flipPath χ α β P P[0] = some β := by
              rw [flipPath_of_mem _ _ _ (List.getElem_mem hpos)]
              have := halt 0 hpos; simp only [Nat.zero_mod, ↓reduceIte] at this
              rw [this, swapColor_some_left]
            rw [h0c] at hcin
            have hcβ : c = β := (Option.some.inj hcin).symm
            subst hcβ
            exact (mem_miss.mp hβx).2 e_out he_out (hx0 ▸ hvout) hcout
      · by_cases hi_last : i = P.length
        · -- `v = y`: symmetric via `hP.reverse`!
          subst hi_last
          have hy_last : vs[P.length]'(by omega) = y := getLast_eq_getElem_len hvl hlast
          have hrev := hP.reverse
          have hrev_ne : P.reverse ≠ [] := by simp [hnil]
          -- `P[j] = P[P.length - 1]`
          rcases path_edge_at_vertex hw hnodup hi hin hvin with ⟨_, hPe⟩ | ⟨hlt, _⟩
          · rw [hPe] at hcin
            have hP0_rev : P.reverse[0]'(by simp; omega) = P[P.length - 1]'(by omega) := by
              simp [List.getElem_reverse]
            rcases (hP.2.2 hnil).2 with hαy | hβy
            · obtain ⟨halt, _⟩ := hrev.first_altColors_of_miss hαy hrev_ne
              have hlast_c : flipPath χ α β P P[P.length - 1] = some α := by
                rw [← flipPath_reverse, ← hP0_rev, flipPath_of_mem _ _ _ (List.getElem_mem (by simp; omega))]
                have := halt 0 (by simp; omega); simp only [Nat.zero_mod, ↓reduceIte] at this
                rw [this, swapColor_some_right]
              rw [hlast_c] at hcin
              have hcα : c = α := (Option.some.inj hcin).symm
              subst hcα
              exact (mem_miss.mp hαy).2 e_out he_out (hy_last ▸ hvout) hcout
            · obtain ⟨halt, _⟩ := hrev.symm.first_altColors_of_miss hβy hrev_ne
              have hlast_c : flipPath χ α β P P[P.length - 1] = some β := by
                rw [← flipPath_reverse, ← hP0_rev, flipPath_of_mem _ _ _ (List.getElem_mem (by simp; omega))]
                have := halt 0 (by simp; omega); simp only [Nat.zero_mod, ↓reduceIte] at this
                rw [this, swapColor_some_left]
              rw [hlast_c] at hcin
              have hcβ : c = β := (Option.some.inj hcin).symm
              subst hcβ
              exact (mem_miss.mp hβy).2 e_out he_out (hy_last ▸ hvout) hcout
          · omega
        · -- Internal vertex `0 < i < P.length`: `P[i-1]` and `P[i]` already use BOTH `α` and `β`
          -- under `χ`, so `e_out ∉ P` cannot have color `c ∈ {α, β}` under `χ`!
          have hi_lt : i < P.length := by omega
          have he_prev := hw.2 (i - 1) (by omega)
          have he_curr := hw.2 i hi_lt
          have hv_prev : vs[i] ∈ G.ends P[i - 1] := by
            rw [he_prev.2]
            have hidx : i - 1 + 1 = i := by omega
            simp only [hidx]; exact Sym2.mem_mk_right _ _
          have hv_curr : vs[i] ∈ G.ends P[i] := by
            rw [he_curr.2]; exact Sym2.mem_mk_left _ _
          have hne_prev : P[i - 1] ≠ e_out := fun heq => hout (heq ▸ List.getElem_mem (by omega))
          have hne_curr : P[i] ≠ e_out := fun heq => hout (heq ▸ List.getElem_mem hi_lt)
          have hcontra : ∀ a b, AltColors χ a b P → (c = a ∨ c = b) → False := by
            intro a b hab hcab
            have hcp := hab (i - 1) (by omega)
            have hcc := hab i hi_lt
            by_cases hp : i % 2 = 0
            · have hp' : (i - 1) % 2 = 1 := by omega
              simp only [hp, ↓reduceIte] at hcc
              simp only [hp'] at hcp
              have hcp' : χ P[i - 1] = some b := by simpa using hcp
              rcases hcab with rfl | rfl
              · exact hχ.2 _ he_curr.1 _ he_out hne_curr ⟨vs[i], hv_curr, hvout⟩ _ hcc hcout
              · exact hχ.2 _ he_prev.1 _ he_out hne_prev ⟨vs[i], hv_prev, hvout⟩ _ hcp' hcout
            · have hp' : (i - 1) % 2 = 0 := by omega
              simp only [hp, ↓reduceIte] at hcc
              simp only [hp', ↓reduceIte] at hcp
              rcases hcab with rfl | rfl
              · exact hχ.2 _ he_prev.1 _ he_out hne_prev ⟨vs[i], hv_prev, hvout⟩ _ hcp hcout
              · exact hχ.2 _ he_curr.1 _ he_out hne_curr ⟨vs[i], hv_curr, hvout⟩ _ hcc hcout
          rcases hP.1.2 with ha | hb
          · exact hcontra α β ha hc_ab
          · exact hcontra β α hb hc_ab.symm
    by_cases h1P : e₁ ∈ P <;> by_cases h2P : e₂ ∈ P
    · -- Both `e₁, e₂ ∈ P`: `swapColor α β` is injective, so `χ e₁ = χ e₂`, contradicting `hχ`.
      rw [flipPath_of_mem _ _ _ h1P] at hc₁
      rw [flipPath_of_mem _ _ _ h2P] at hc₂
      have hsame : χ e₁ = χ e₂ := by
        rw [← swapColor_invol α β (χ e₁), ← swapColor_invol α β (χ e₂), hc₁, hc₂]
      rcases Option.eq_none_or_eq_some (χ e₁) with h0 | ⟨c₀, h0⟩
      · rw [h0] at hc₁; simp at hc₁
      · exact hχ.2 e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c₀ h0 (hsame ▸ h0)
    · exact hin_out he₁ he₂ h1P h2P hv₁ hv₂ hc₁ hc₂
    · exact hin_out he₂ he₁ h2P h1P hv₂ hv₁ hc₂ hc₁
    · rw [flipPath_of_not_mem _ _ _ h1P] at hc₁
      rw [flipPath_of_not_mem _ _ _ h2P] at hc₂
      exact hχ.2 e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c hc₁ hc₂

/-! ### Exact palette changes under flipping -/

/-- Flipping a maximal `{α, β}`-alternating path leaves `miss` unchanged at every vertex other
than its two endpoints `x` and `y` (Section 2). -/
theorem IsMaxAltPathFrom.miss_flipPath_of_ne [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {α β : ℕ}
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    {z : V} (hzx : z ≠ x) (hzy : z ≠ y) :
    G.miss κ (flipPath χ α β P) z = G.miss κ χ z := by
  obtain ⟨vs, hw, hhead, hlast, _⟩ := hP.1.1
  have hvl := hw.1
  have hne_ab : ∀ c, c ≠ α → c ≠ β → ∀ e, flipPath χ α β P e = some c ↔ χ e = some c := by
    intro c hcα hcβ e
    dsimp [flipPath]
    split_ifs
    · rw [swapColor_eq_some_iff, swapColor_some_of_ne hcα hcβ]
    · rfl
  by_cases hz_mem : z ∈ vs
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz_mem
    have hi0 : 0 < i := by
      by_contra h0
      have hi_eq : i = 0 := by omega
      subst hi_eq
      exact hzx (head_eq_getElem_zero hhead hi)
    have hi_lt : i < P.length := by
      by_contra hge
      have hi_eq : i = P.length := by omega
      subst hi_eq
      exact hzy (getLast_eq_getElem_len hvl hlast)
    have he_prev := hw.2 (i - 1) (by omega)
    have he_curr := hw.2 i hi_lt
    have hz_prev : vs[i] ∈ G.ends P[i - 1] := by
      rw [he_prev.2]
      have hidx : i - 1 + 1 = i := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    have hz_curr : vs[i] ∈ G.ends P[i] := by
      rw [he_curr.2]; exact Sym2.mem_mk_left _ _
    have hboth : ∀ (χ' : E → Option ℕ), (AltColors χ' α β P ∨ AltColors χ' β α P) →
        α ∉ G.miss κ χ' vs[i] ∧ β ∉ G.miss κ χ' vs[i] := by
      intro χ' halt'
      have h1 : ∀ a b, AltColors χ' a b P → a ∉ G.miss κ χ' vs[i] ∧ b ∉ G.miss κ χ' vs[i] := by
        intro a b hab
        have hcp := hab (i - 1) (by omega)
        have hcc := hab i hi_lt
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
      rcases halt' with ha | hb
      · exact h1 α β ha
      · exact (h1 β α hb).symm
    have hbefore := hboth χ hP.1.2
    have hafter : α ∉ G.miss κ (flipPath χ α β P) vs[i] ∧
        β ∉ G.miss κ (flipPath χ α β P) vs[i] := by
      apply hboth
      rcases hP.1.2 with ha | hb
      · exact Or.inr ha.flipPath
      · rw [flipPath_symm]; exact Or.inl hb.flipPath
    ext c
    by_cases hcα : c = α
    · subst hcα; simp [hbefore.1, hafter.1]
    · by_cases hcβ : c = β
      · subst hcβ; simp [hbefore.2, hafter.2]
      · simp only [mem_miss, ne_eq, hne_ab c hcα hcβ]
  · ext c
    simp only [mem_miss]
    refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun hze => ?_
    have heP : e ∉ P := fun hmem => hz_mem (mem_walkVertices_of_mem_path hw hmem hze)
    rw [flipPath_of_not_mem _ _ _ heP]

/-- At the start vertex `x` of a non-empty maximal `{α, β}`-alternating path where `α ∈ miss_χ(x)`,
flipping replaces `α` with `β` in `miss(x)`. -/
theorem IsMaxAltPathFrom.miss_flipPath_start_of_miss_left [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hβ : β ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hne : P ≠ []) (hαx : α ∈ G.miss κ χ x) :
    G.miss κ (flipPath χ α β P) x = insert β ((G.miss κ χ x).erase α) := by
  obtain ⟨vs, hw, hhead, _, hnodup⟩ := hP.1.1
  have hvl := hw.1
  obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hαx hne
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hne_ab : α ≠ β := hP.ne_colors_of_ne_nil hne
  have hx0 : vs[0]'(by omega) = x := head_eq_getElem_zero hhead (by omega)
  have he0 := hw.2 0 hpos
  have hx_e0 : x ∈ G.ends P[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
  have hP0_orig : χ P[0] = some β := by simpa using halt 0 hpos
  have hP0_flip : flipPath χ α β P P[0] = some α := by
    rw [flipPath_of_mem _ _ _ (List.getElem_mem hpos), hP0_orig, swapColor_some_right]
  ext c
  simp only [Finset.mem_insert, Finset.mem_erase]
  by_cases hcβ : c = β
  · rw [hcβ]
    simp only [true_or, iff_true]
    rw [mem_miss]
    refine ⟨Finset.mem_Icc.mp hβ, fun e he hxe => ?_⟩
    by_cases heP : e ∈ P
    · rcases path_edge_at_vertex hw hnodup (i := 0) (by omega) heP (hx0.symm ▸ hxe) with
        ⟨h0, _⟩ | ⟨_, rfl⟩
      · omega
      · rw [hP0_flip]; simp [hne_ab]
    · rw [flipPath_of_not_mem _ _ _ heP]
      have hne0 : e ≠ P[0] := fun h => heP (h ▸ List.getElem_mem hpos)
      exact hχ.2 P[0] he0.1 e he hne0.symm ⟨x, hx_e0, hxe⟩ β hP0_orig
  · by_cases hcα : c = α
    · subst hcα
      simp only [hcβ, ne_eq, not_true_eq_false, false_and, or_false, iff_false]
      exact not_mem_miss_of_color he0.1 hx_e0 hP0_flip
    · simp only [hcβ, hcα, ne_eq, not_false_eq_true, true_and, false_or]
      simp only [mem_miss]
      refine and_congr_right fun _ => forall₂_congr fun e _ => imp_congr_right fun _ => ?_
      dsimp [flipPath]
      split_ifs
      · rw [swapColor_eq_some_iff, swapColor_some_of_ne hcα hcβ]
      · rfl

theorem IsMaxAltPathFrom.miss_flipPath_start_of_miss_right [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hne : P ≠ []) (hβx : β ∈ G.miss κ χ x) :
    G.miss κ (flipPath χ α β P) x = insert α ((G.miss κ χ x).erase β) := by
  rw [flipPath_symm]
  exact hP.symm.miss_flipPath_start_of_miss_left hχ hα hne hβx

theorem IsMaxAltPathFrom.miss_flipPath_end_of_miss_left [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hβ : β ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hne : P ≠ []) (hαy : α ∈ G.miss κ χ y) :
    G.miss κ (flipPath χ α β P) y = insert β ((G.miss κ χ y).erase α) := by
  rw [← flipPath_reverse]
  exact hP.reverse.miss_flipPath_start_of_miss_left hχ hβ (by simp [hne]) hαy

theorem IsMaxAltPathFrom.miss_flipPath_end_of_miss_right [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hne : P ≠ []) (hβy : β ∈ G.miss κ χ y) :
    G.miss κ (flipPath χ α β P) y = insert α ((G.miss κ χ y).erase β) := by
  rw [← flipPath_reverse]
  exact hP.reverse.miss_flipPath_start_of_miss_right hχ hα (by simp [hne]) hβy

/-- After flipping a maximal `{α, β}`-alternating path starting at `x`, if `β ∈ miss_χ(x)`
(even if `P = []`), then `α` is missing at `x` under the flipped coloring. -/
theorem IsMaxAltPathFrom.miss_flipPath_start_mem_left [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hβx : β ∈ G.miss κ χ x) :
    α ∈ G.miss κ (flipPath χ α β P) x := by
  by_cases hnil : P = []
  · subst hnil; simpa using (hP.2.1 rfl).1
  · rw [hP.miss_flipPath_start_of_miss_right hχ hα hnil hβx]
    exact Finset.mem_insert_self _ _

theorem IsMaxAltPathFrom.miss_flipPath_start_mem_right [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hβ : β ∈ Finset.Icc 1 κ) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ α β x y P) (hαx : α ∈ G.miss κ χ x) :
    β ∈ G.miss κ (flipPath χ α β P) x := by
  rw [flipPath_symm]
  exact hP.symm.miss_flipPath_start_mem_left hχ hβ hαx

/-- Flipping keeps `P` a maximal `{α, β}`-alternating path from `x` to `y`. -/
theorem IsMaxAltPathFrom.flipPath_isMaxAltPathFrom [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P) :
    G.IsMaxAltPathFrom κ (flipPath χ α β P) α β x y P := by
  refine ⟨⟨hP.1.1, ?_⟩, ?_, ?_⟩
  · rcases hP.1.2 with ha | hb
    · exact Or.inr ha.flipPath
    · rw [flipPath_symm]; exact Or.inl hb.flipPath
  · intro hnil
    subst hnil; simpa using hP.2.1 rfl
  · intro hne
    refine ⟨?_, ?_⟩
    · rcases (hP.2.2 hne).1 with hαx | hβx
      · exact Or.inr (hP.miss_flipPath_start_mem_right hχ hβ hαx)
      · exact Or.inl (hP.miss_flipPath_start_mem_left hχ hα hβx)
    · rcases (hP.2.2 hne).2 with hαy | hβy
      · right
        rw [← flipPath_reverse]
        exact hP.reverse.miss_flipPath_start_mem_right hχ hβ hαy
      · left
        rw [← flipPath_reverse]
        exact hP.reverse.miss_flipPath_start_mem_left hχ hα hβy

/-- For any vertex `z`, at most one color is removed from `miss(z)` by flipping a maximal
`{α, β}`-alternating path `P`, and a color is removed only when `P ≠ []` and `z ∈ {x, y}`:
specifically, the unique color in `{α, β} ∩ miss_χ(z)`. -/
theorem IsMaxAltPathFrom.card_sdiff_miss_flipPath_le_one [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P) (z : V) :
    (G.miss κ χ z \ G.miss κ (flipPath χ α β P) z).card ≤ 1 := by
  by_cases hnil : P = []
  · subst hnil; simp
  · by_cases hzx : z = x
    · subst hzx
      rcases (hP.2.2 hnil).1 with hαx | hβx
      · rw [hP.miss_flipPath_start_of_miss_left hχ hβ hnil hαx]
        have hsub : G.miss κ χ z \ insert β ((G.miss κ χ z).erase α) ⊆ {α} := by
          intro c hc
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hc
          rw [Finset.mem_singleton]
          by_contra hcα
          exact hc.2 (Or.inr ⟨hcα, hc.1⟩)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      · rw [hP.miss_flipPath_start_of_miss_right hχ hα hnil hβx]
        have hsub : G.miss κ χ z \ insert α ((G.miss κ χ z).erase β) ⊆ {β} := by
          intro c hc
          rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hc
          rw [Finset.mem_singleton]
          by_contra hcβ
          exact hc.2 (Or.inr ⟨hcβ, hc.1⟩)
        exact le_trans (Finset.card_le_card hsub) (by simp)
    · by_cases hzy : z = y
      · subst hzy
        rcases (hP.2.2 hnil).2 with hαy | hβy
        · rw [hP.miss_flipPath_end_of_miss_left hχ hβ hnil hαy]
          have hsub : G.miss κ χ z \ insert β ((G.miss κ χ z).erase α) ⊆ {α} := by
            intro c hc
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hc
            rw [Finset.mem_singleton]
            by_contra hcα
            exact hc.2 (Or.inr ⟨hcα, hc.1⟩)
          exact le_trans (Finset.card_le_card hsub) (by simp)
        · rw [hP.miss_flipPath_end_of_miss_right hχ hα hnil hβy]
          have hsub : G.miss κ χ z \ insert α ((G.miss κ χ z).erase β) ⊆ {β} := by
            intro c hc
            rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase] at hc
            rw [Finset.mem_singleton]
            by_contra hcβ
            exact hc.2 (Or.inr ⟨hcβ, hc.1⟩)
          exact le_trans (Finset.card_le_card hsub) (by simp)
      · rw [hP.miss_flipPath_of_ne hzx hzy]; simp

/-- If a color `c ∈ miss_χ(z)` is no longer missing at `z` after flipping a maximal
`{α, β}`-alternating path `P` from `x` to `y`, then `z = x ∨ z = y`, `P ≠ []`, and `c` is
either `α` or `β` (in fact the unique color removed from `miss_χ(z)`). -/
theorem IsMaxAltPathFrom.mem_sdiff_miss_flipPath [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    {z : V} {c : ℕ} (hc : c ∈ G.miss κ χ z) (hc' : c ∉ G.miss κ (flipPath χ α β P) z) :
    P ≠ [] ∧ (z = x ∨ z = y) ∧ (c = α ∨ c = β) := by
  have hne : P ≠ [] := by
    intro hnil; subst hnil; simp [hc] at hc'
  have hz : z = x ∨ z = y := by
    by_contra hnot
    push Not at hnot
    rw [hP.miss_flipPath_of_ne hnot.1 hnot.2] at hc'
    exact hc' hc
  refine ⟨hne, hz, ?_⟩
  rcases hz with rfl | rfl
  · rcases (hP.2.2 hne).1 with hαx | hβx
    · rw [hP.miss_flipPath_start_of_miss_left hχ hβ hne hαx] at hc'
      by_contra hnot; push Not at hnot
      exact hc' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot.1, hc⟩))
    · rw [hP.miss_flipPath_start_of_miss_right hχ hα hne hβx] at hc'
      by_contra hnot; push Not at hnot
      exact hc' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot.2, hc⟩))
  · rcases (hP.2.2 hne).2 with hαy | hβy
    · rw [hP.miss_flipPath_end_of_miss_left hχ hβ hne hαy] at hc'
      by_contra hnot; push Not at hnot
      exact hc' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot.1, hc⟩))
    · rw [hP.miss_flipPath_end_of_miss_right hχ hα hne hβy] at hc'
      by_contra hnot; push Not at hnot
      exact hc' (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot.2, hc⟩))

/-- The unique color removed from `miss_χ(z)` at an endpoint `z ∈ {x, y}` of a non-empty maximal
`{α, β}`-alternating path `P` (if `c₁, c₂` are both removed at the same `z`, then `c₁ = c₂`). -/
theorem IsMaxAltPathFrom.eq_of_removed_miss_flipPath [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {x y : V} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    {z : V} {c₁ c₂ : ℕ}
    (hc₁ : c₁ ∈ G.miss κ χ z) (hc₁' : c₁ ∉ G.miss κ (flipPath χ α β P) z)
    (hc₂ : c₂ ∈ G.miss κ χ z) (hc₂' : c₂ ∉ G.miss κ (flipPath χ α β P) z) : c₁ = c₂ := by
  have hcard := hP.card_sdiff_miss_flipPath_le_one hχ hα hβ z
  exact Finset.card_le_one.mp hcard c₁ (Finset.mem_sdiff.mpr ⟨hc₁, hc₁'⟩)
    c₂ (Finset.mem_sdiff.mpr ⟨hc₂, hc₂'⟩)

end EdgeGraph

end Vizing
