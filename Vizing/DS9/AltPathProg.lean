module

public import Vizing.DS9.ColoringSet
public import Vizing.Coloring.Flip

/-!
# Section 9 alternating-path traversal and in-place flipping

Implements and verifies alternating-path traversal and flipping on top of `ColoringDS`
(`ds.tex`, Section 9):

* Pure mathematical lemmas for the 1-pass zero-scratch hole invariant `altFlipState` and the
  2-pass buffered flip states `bufUncolState` / `bufRecolState` (reused by `UCompOps.lean` for
  `altPathFlipU` and `altPathFlipBufU`).
* `altPathTraverse (fEdgeOfColor fOtherEnd) (cH, x0, a, b, cap, buf, endOut)`: traverses up to
  `cap` edges of `G.maxAltPath cfg.κ χ a b x0` in `O(min(|P|, cap) + 1)` oracle time, writing
  visited edges to `buf` and the reached vertex to `endOut`.
* `altPathFlip (fEdgeOfColor fOtherEnd fColSet) (cH, x0, a, b, outBuf)`: flips
  `P = G.maxAltPath cfg.κ χ a b x0` in a single pass with zero scratch memory in `O(|P| + 1)`
  oracle time, maintaining `coloringDS` at every step and preserving non-`φ'` dictionary keys.
* `altPathFlipBuf (fGet fColSet) (cH, buf, len, a, b)`: flips a pre-traversed maximal
  `{a, b}`-alternating path `P` stored in `buf[0..len-1]` in `O(|P| + 1)` oracle time.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Pure alternating-path and 1-pass hole-invariant lemmas -/

/-- Length of a simple path in `G` with `G.edges = Finset.range m` is at most `m`. -/
theorem isPathFrom_length_le {G : EdgeGraph ℕ ℕ} {m x y : ℕ} {P : List ℕ}
    (hE : G.edges = Finset.range m) (hP : G.IsPathFrom x y P) : P.length ≤ m := by
  have hnd := hP.nodup
  obtain ⟨vs, hw, _, _, _⟩ := hP
  have hsub : P.toFinset ⊆ Finset.range m := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp he)
    exact hE ▸ (hw.step i hi).1
  calc P.length = P.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range m).card := Finset.card_le_card hsub
    _ = m := Finset.card_range m

/-- Extract the color pair `(c₁, c₂)` of a nonempty maximal `{a, b}`-alternating path `P` starting
at `x0`: `P` has `AltColors χ c₁ c₂ P`, `{c₁, c₂} = {a, b}`, and `c₂` is missing at `x0`. -/
theorem isMaxAltPathFrom_start_colors {G : EdgeGraph ℕ ℕ} {κ a b x0 y : ℕ}
    {χ : ℕ → Option ℕ} {P : List ℕ}
    (hP : G.IsMaxAltPathFrom κ χ a b x0 y P) (hne : P ≠ []) :
    ∃ c₁ c₂, ((c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a)) ∧
      EdgeGraph.AltColors χ c₁ c₂ P ∧ c₂ ∈ G.miss κ χ x0 := by
  obtain ⟨⟨⟨vs, hw, hhead, _, _⟩, halt⟩, _, hmiss⟩ := hP
  have h0 : 0 < P.length := List.length_pos_iff.mpr hne
  have hvs0 : vs[0]'(by rw [hw.length_eq]; omega) = x0 := by
    cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; exact hhead
  have hx0_inc : x0 ∈ G.ends P[0] := by
    have := (hw.step 0 h0).2; rw [hvs0] at this; exact this ▸ Sym2.mem_mk_left _ _
  have he0_G : P[0] ∈ G.edges := (hw.step 0 h0).1
  rcases halt with h1 | h2
  · refine ⟨a, b, Or.inl ⟨rfl, rfl⟩, h1, ?_⟩
    rcases (hmiss hne).1 with ha | hb
    · exfalso
      have := (EdgeGraph.mem_miss.mp ha).2 P[0] he0_G hx0_inc
      have hc0 := h1 0 h0; simp at hc0; exact this hc0
    · exact hb
  · refine ⟨b, a, Or.inr ⟨rfl, rfl⟩, h2, ?_⟩
    rcases (hmiss hne).1 with ha | hb
    · exact ha
    · exfalso
      have := (EdgeGraph.mem_miss.mp hb).2 P[0] he0_G hx0_inc
      have hc0 := h2 0 h0; simp at hc0; exact this hc0

/-- At step `k < P.length`, `P[k]` is the unique edge incident to `vs[k]` of color
`if k % 2 = 0 then c₁ else c₂`. -/
theorem altPath_edge_at_k {G : EdgeGraph ℕ ℕ} {κ c₁ c₂ : ℕ} {χ : ℕ → Option ℕ}
    {P vs : List ℕ} (hχ : G.IsPartialColoring κ χ) (hw : G.WalkVertices P vs)
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) {k : ℕ} (hk : k < P.length) :
    P[k] ∈ G.edges ∧ vs[k]'(by rw [hw.length_eq]; omega) ∈ G.ends P[k] ∧
      χ P[k] = some (if k % 2 = 0 then c₁ else c₂) ∧
      ∀ e ∈ G.edges, vs[k]'(by rw [hw.length_eq]; omega) ∈ G.ends e →
        χ e = some (if k % 2 = 0 then c₁ else c₂) → e = P[k] := by
  have hstep := hw.step k hk
  have hc := halt k hk
  refine ⟨hstep.1, hstep.2 ▸ Sym2.mem_mk_left _ _, hc, fun e he hxe hce =>
    hχ.eq_of_mem_ends_color he hstep.1 hxe (hstep.2 ▸ Sym2.mem_mk_left _ _) hce hc⟩

/-- Helper: the last vertex of `WalkVertices P vs` with `vs.getLast? = some y` is `vs[P.length] = y`. -/
theorem walkVertices_last {G : EdgeGraph ℕ ℕ} {P vs : List ℕ} {y : ℕ}
    (hw : G.WalkVertices P vs) (hlast : vs.getLast? = some y) :
    vs[P.length]'(by rw [hw.length_eq]; omega) = y := by
  have hne : vs ≠ [] := fun h0 => by have h1 := hw.length_eq; rw [h0] at h1; simp at h1
  have h1 := List.getLast?_eq_some_getLast hne
  rw [hlast] at h1
  have h2 := Option.some.inj h1
  rw [List.getLast_eq_getElem] at h2
  simpa [hw.length_eq] using h2.symm

/-- At the end `y = vs[P.length]` of a nonempty maximal `{a, b}`-alternating path `P`, the next
expected color `if P.length % 2 = 0 then c₁ else c₂` is missing at `y`. -/
theorem altPath_end_missing {G : EdgeGraph ℕ ℕ} {κ a b c₁ c₂ x0 y : ℕ} {χ : ℕ → Option ℕ}
    {P vs : List ℕ} (hP : G.IsMaxAltPathFrom κ χ a b x0 y P) (hne : P ≠ [])
    (hab : a ≠ b) (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (hw : G.WalkVertices P vs) (hlast : vs.getLast? = some y)
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) :
    (if P.length % 2 = 0 then c₁ else c₂) ∈ G.miss κ χ y := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hne
  have hy_eq : vs[P.length]'(by rw [hw.length_eq]; omega) = y := walkVertices_last hw hlast
  have hstep := hw.step (P.length - 1) (by omega)
  have hy_inc : y ∈ G.ends P[P.length - 1] := by
    have h2 := hstep.2
    have hidx : P.length - 1 + 1 = P.length := by omega
    simp only [hidx, hy_eq] at h2
    exact h2 ▸ Sym2.mem_mk_right _ _
  have hclast := halt (P.length - 1) (by omega)
  rcases (hP.2.2 hne).2 with ha | hb
  · rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hp : P.length % 2 = 0
      · simp [hp, ha]
      · exfalso
        have hp' : (P.length - 1) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp ha).2 _ hstep.1 hy_inc hclast
    · by_cases hp : P.length % 2 = 0
      · exfalso
        have hp' : (P.length - 1) % 2 = 1 := by omega
        simp only [hp', one_ne_zero, ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp ha).2 _ hstep.1 hy_inc hclast
      · simp [hp, ha]
  · rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · by_cases hp : P.length % 2 = 0
      · exfalso
        have hp' : (P.length - 1) % 2 = 1 := by omega
        simp only [hp', one_ne_zero, ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp hb).2 _ hstep.1 hy_inc hclast
      · simp [hp, hb]
    · by_cases hp : P.length % 2 = 0
      · simp [hp, hb]
      · exfalso
        have hp' : (P.length - 1) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hclast
        exact (EdgeGraph.mem_miss.mp hb).2 _ hstep.1 hy_inc hclast

/-- The 1-pass zero-scratch intermediate coloring at step `k` (`1 ≤ k ≤ P.length`):
edges `P[0 .. k - 2]` are flipped (`a ↔ b`), edge `P[k - 1]` is temporarily uncolored (`none`),
and all remaining edges retain their original color `χ`. -/
def altFlipState (χ : ℕ → Option ℕ) (a b : ℕ) (P : List ℕ) (k : ℕ) : ℕ → Option ℕ :=
  if hk : 1 ≤ k ∧ k ≤ P.length then
    Function.update (flipPath χ a b (P.take (k - 1))) (P[k - 1]'(by omega)) none
  else χ

theorem altFlipState_one {χ : ℕ → Option ℕ} {a b : ℕ} {P : List ℕ} (hpos : 1 ≤ P.length) :
    altFlipState χ a b P 1 = Function.update χ (P[0]'(by omega)) none := by
  simp [altFlipState, hpos]

/-- `altFlipState χ a b P k` is a proper partial `κ`-coloring for every `1 ≤ k ≤ P.length`. -/
theorem altFlipState_proper {G : EdgeGraph ℕ ℕ} {κ a b x0 y : ℕ} {χ : ℕ → Option ℕ}
    {P : List ℕ} (hχ : G.IsPartialColoring κ χ)
    (hP : G.IsMaxAltPathFrom κ χ a b x0 y P) (hab : a ≠ b)
    (ha : a ∈ Finset.Icc 1 κ) (hb : b ∈ Finset.Icc 1 κ)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ P.length) :
    G.IsPartialColoring κ (altFlipState χ a b P k) := by
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hnd : P.Nodup := hP.1.1.nodup
  have hflip : G.IsPartialColoring κ (flipPath χ a b P) := hP.flipPath_isPartialColoring hχ ha hb
  obtain ⟨vs, hw, hhead, _, hvs_nd⟩ := hP.1.1
  obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP hne
  have hvs0 : vs[0]'(by rw [hw.length_eq]; omega) = x0 := by
    cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; exact hhead
  have hk_cond : 1 ≤ k ∧ k ≤ P.length := ⟨hk1, hk2⟩
  -- Helper: characterize `altFlipState χ a b P k e`
  have he_val : ∀ e, altFlipState χ a b P k e =
      if e = P[k - 1]'(by omega) then none
      else if e ∈ P.take (k - 1) then flipPath χ a b P e
      else χ e := by
    intro e
    simp only [altFlipState, hk_cond, and_self, ↓reduceDIte]
    by_cases h1 : e = P[k - 1]'(by omega)
    · subst h1; simp
    · rw [Function.update_of_ne h1]
      by_cases h2 : e ∈ P.take (k - 1)
      · simp only [h1, h2, ↓reduceIte, flipPath, List.mem_of_mem_take h2]
      · simp only [h1, h2, ↓reduceIte, flipPath]
  refine ⟨?_, ?_⟩
  · -- Color bounds
    intro e he c hc
    rw [he_val e] at hc
    split_ifs at hc with h1 h2
    · exact hflip.color_bounds he hc
    · exact hχ.color_bounds he hc
  · -- Properness: no two distinct edges sharing a vertex `v` have the same color `c`
    intro e₁ he₁ e₂ he₂ hne_e ⟨v, hv₁, hv₂⟩ c hc₁ hc₂
    rw [he_val e₁] at hc₁; rw [he_val e₂] at hc₂
    -- Split by whether `e₁` and `e₂` lie in `P.take (k - 1)`
    by_cases h1 : e₁ = P[k - 1]'(by omega)
    · simp [h1] at hc₁
    by_cases h2 : e₂ = P[k - 1]'(by omega)
    · simp [h2] at hc₂
    simp only [h1, h2, ↓reduceIte] at hc₁ hc₂
    by_cases hm1 : e₁ ∈ P.take (k - 1) <;> by_cases hm2 : e₂ ∈ P.take (k - 1)
    · simp only [hm1, hm2, ↓reduceIte] at hc₁ hc₂
      exact hne_e (hflip.eq_of_mem_ends_color he₁ he₂ hv₁ hv₂ hc₁ hc₂)
    · -- `e₁ ∈ P.take (k - 1)`, `e₂ ∉ P.take k`
      simp only [hm1, hm2, ↓reduceIte] at hc₁ hc₂
      -- `e₁ = P[i]` for some `i < k - 1`, so `v = vs[j]` for some `j ≤ k - 1`
      obtain ⟨i, hi_take, hi_eq⟩ := List.getElem_of_mem hm1
      have hi_lt : i < k - 1 := by simp only [List.length_take] at hi_take; omega
      have he1_eq : P[i]'(by omega) = e₁ := by simpa [List.getElem_take] using hi_eq
      have hv_in : v = vs[i]'(by rw [hw.length_eq]; omega) ∨
          v = vs[i + 1]'(by rw [hw.length_eq]; omega) := by
        have hs := (hw.step i (by omega)).2
        rw [he1_eq] at hs; rwa [hs, Sym2.mem_iff] at hv₁
      have hc_eq_swap : some c = swapColor a b (some (if i % 2 = 0 then c₁ else c₂)) := by
        rw [← hc₁, flipPath_of_mem χ a b (List.mem_of_mem_take hm1), ← he1_eq, halt i (by omega)]
      have hc_in_ab : c = c₁ ∨ c = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · split_ifs at hc_eq_swap
          · rw [swapColor_some_left] at hc_eq_swap; exact Or.inr (Option.some.inj hc_eq_swap)
          · rw [swapColor_some_right] at hc_eq_swap; exact Or.inl (Option.some.inj hc_eq_swap)
        · split_ifs at hc_eq_swap
          · rw [swapColor_some_right] at hc_eq_swap; exact Or.inr (Option.some.inj hc_eq_swap)
          · rw [swapColor_some_left] at hc_eq_swap; exact Or.inl (Option.some.inj hc_eq_swap)
      -- Helper: if `v = vs[j]` with `1 ≤ j ≤ k - 1`, then `e₂` must be `P[j - 1]` or `P[j]`,
      -- both of which are in `P.take k`, contradicting `h2` and `hm2`!
      have hmid : ∀ (j : ℕ) (_ : 1 ≤ j) (hj2 : j ≤ k - 1), v = vs[j]'(by rw [hw.length_eq]; omega) → False := by
        intro j hj1 hj2 hvj
        have hprev := hw.step (j - 1) (by omega)
        have hcurr := hw.step j (by omega)
        have hv_prev : v ∈ G.ends P[j - 1] := by
          have hs := hprev.2; have hidx : j - 1 + 1 = j := by omega
          simp only [hidx] at hs
          have h1 : vs[j]'(by rw [hw.length_eq]; omega) ∈ G.ends P[j - 1] := hs ▸ Sym2.mem_mk_right _ _
          exact Eq.subst hvj.symm h1
        have hv_curr : v ∈ G.ends P[j] := by
          have h1 : vs[j]'(by rw [hw.length_eq]; omega) ∈ G.ends P[j] := hcurr.2 ▸ Sym2.mem_mk_left _ _
          exact Eq.subst hvj.symm h1
        have hc_prev := halt (j - 1) (by omega)
        have hc_curr := halt j (by omega)
        have he2_mem : e₂ = P[j - 1]'(by omega) ∨ e₂ = P[j]'(by omega) := by
          by_cases hjp : j % 2 = 0
          · have hjp' : (j - 1) % 2 = 1 := by omega
            simp only [hjp, ↓reduceIte] at hc_curr
            simp only [hjp', one_ne_zero, ↓reduceIte] at hc_prev
            rcases hc_in_ab with rfl | rfl
            · exact Or.inr (hχ.eq_of_mem_ends_color he₂ hcurr.1 hv₂ hv_curr hc₂ hc_curr)
            · exact Or.inl (hχ.eq_of_mem_ends_color he₂ hprev.1 hv₂ hv_prev hc₂ hc_prev)
          · have hjp' : (j - 1) % 2 = 0 := by omega
            simp only [hjp, ↓reduceIte] at hc_curr
            simp only [hjp', ↓reduceIte] at hc_prev
            rcases hc_in_ab with rfl | rfl
            · exact Or.inl (hχ.eq_of_mem_ends_color he₂ hprev.1 hv₂ hv_prev hc₂ hc_prev)
            · exact Or.inr (hχ.eq_of_mem_ends_color he₂ hcurr.1 hv₂ hv_curr hc₂ hc_curr)
        rcases he2_mem with rfl | rfl
        · apply hm2
          have : P[j - 1]'(by omega) = (P.take (k - 1))[j - 1]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        · by_cases hjk : j = k - 1
          · subst hjk; exact h2 rfl
          · apply hm2
            have : P[j]'(by omega) = (P.take (k - 1))[j]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
      rcases hv_in with hv0 | hv1'
      · by_cases hi0 : i = 0
        · subst hi0
          rw [hvs0] at hv0; subst hv0
          simp only [Nat.zero_mod, ↓reduceIte] at hc_eq_swap
          have hc_eq_c2 : c = c₂ := by
            rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [swapColor_some_left] at hc_eq_swap; exact Option.some.inj hc_eq_swap
            · rw [swapColor_some_right] at hc_eq_swap; exact Option.some.inj hc_eq_swap
          subst hc_eq_c2
          exact (EdgeGraph.mem_miss.mp hc2_miss).2 e₂ he₂ hv₂ hc₂
        · exact hmid i (by omega) (by omega) hv0
      · exact hmid (i + 1) (by omega) (by omega) hv1'
    · -- Symmetric: `e₂ ∈ P.take (k - 1)`, `e₁ ∉ P.take k`
      simp only [hm1, hm2, ↓reduceIte] at hc₁ hc₂
      obtain ⟨i, hi_take, hi_eq⟩ := List.getElem_of_mem hm2
      have hi_lt : i < k - 1 := by simp only [List.length_take] at hi_take; omega
      have he2_eq : P[i]'(by omega) = e₂ := by simpa [List.getElem_take] using hi_eq
      have hv_in : v = vs[i]'(by rw [hw.length_eq]; omega) ∨
          v = vs[i + 1]'(by rw [hw.length_eq]; omega) := by
        have hs := (hw.step i (by omega)).2
        rw [he2_eq] at hs; rwa [hs, Sym2.mem_iff] at hv₂
      have hc_eq_swap : some c = swapColor a b (some (if i % 2 = 0 then c₁ else c₂)) := by
        rw [← hc₂, flipPath_of_mem χ a b (List.mem_of_mem_take hm2), ← he2_eq, halt i (by omega)]
      have hc_in_ab : c = c₁ ∨ c = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · split_ifs at hc_eq_swap
          · rw [swapColor_some_left] at hc_eq_swap; exact Or.inr (Option.some.inj hc_eq_swap)
          · rw [swapColor_some_right] at hc_eq_swap; exact Or.inl (Option.some.inj hc_eq_swap)
        · split_ifs at hc_eq_swap
          · rw [swapColor_some_right] at hc_eq_swap; exact Or.inr (Option.some.inj hc_eq_swap)
          · rw [swapColor_some_left] at hc_eq_swap; exact Or.inl (Option.some.inj hc_eq_swap)
      have hmid : ∀ (j : ℕ) (_ : 1 ≤ j) (hj2 : j ≤ k - 1), v = vs[j]'(by rw [hw.length_eq]; omega) → False := by
        intro j hj1 hj2 hvj
        have hprev := hw.step (j - 1) (by omega)
        have hcurr := hw.step j (by omega)
        have hv_prev : v ∈ G.ends P[j - 1] := by
          have hs := hprev.2; have hidx : j - 1 + 1 = j := by omega
          simp only [hidx] at hs
          have h1 : vs[j]'(by rw [hw.length_eq]; omega) ∈ G.ends P[j - 1] := hs ▸ Sym2.mem_mk_right _ _
          exact Eq.subst hvj.symm h1
        have hv_curr : v ∈ G.ends P[j] := by
          have h1 : vs[j]'(by rw [hw.length_eq]; omega) ∈ G.ends P[j] := hcurr.2 ▸ Sym2.mem_mk_left _ _
          exact Eq.subst hvj.symm h1
        have hc_prev := halt (j - 1) (by omega)
        have hc_curr := halt j (by omega)
        have he1_mem : e₁ = P[j - 1]'(by omega) ∨ e₁ = P[j]'(by omega) := by
          by_cases hjp : j % 2 = 0
          · have hjp' : (j - 1) % 2 = 1 := by omega
            simp only [hjp, ↓reduceIte] at hc_curr
            simp only [hjp', one_ne_zero, ↓reduceIte] at hc_prev
            rcases hc_in_ab with rfl | rfl
            · exact Or.inr (hχ.eq_of_mem_ends_color he₁ hcurr.1 hv₁ hv_curr hc₁ hc_curr)
            · exact Or.inl (hχ.eq_of_mem_ends_color he₁ hprev.1 hv₁ hv_prev hc₁ hc_prev)
          · have hjp' : (j - 1) % 2 = 0 := by omega
            simp only [hjp, ↓reduceIte] at hc_curr
            simp only [hjp', ↓reduceIte] at hc_prev
            rcases hc_in_ab with rfl | rfl
            · exact Or.inl (hχ.eq_of_mem_ends_color he₁ hprev.1 hv₁ hv_prev hc₁ hc_prev)
            · exact Or.inr (hχ.eq_of_mem_ends_color he₁ hcurr.1 hv₁ hv_curr hc₁ hc_curr)
        rcases he1_mem with rfl | rfl
        · apply hm1
          have : P[j - 1]'(by omega) = (P.take (k - 1))[j - 1]'(by simp; omega) := by simp
          rw [this]; exact List.getElem_mem _
        · by_cases hjk : j = k - 1
          · subst hjk; exact h1 rfl
          · apply hm1
            have : P[j]'(by omega) = (P.take (k - 1))[j]'(by simp; omega) := by simp
            rw [this]; exact List.getElem_mem _
      rcases hv_in with hv0 | hv1'
      · by_cases hi0 : i = 0
        · subst hi0
          rw [hvs0] at hv0; subst hv0
          simp only [Nat.zero_mod, ↓reduceIte] at hc_eq_swap
          have hc_eq_c2 : c = c₂ := by
            rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [swapColor_some_left] at hc_eq_swap; exact Option.some.inj hc_eq_swap
            · rw [swapColor_some_right] at hc_eq_swap; exact Option.some.inj hc_eq_swap
          subst hc_eq_c2
          exact (EdgeGraph.mem_miss.mp hc2_miss).2 e₁ he₁ hv₁ hc₁
        · exact hmid i (by omega) (by omega) hv0
      · exact hmid (i + 1) (by omega) (by omega) hv1'
    · simp only [hm1, hm2, ↓reduceIte] at hc₁ hc₂
      exact hne_e (hχ.eq_of_mem_ends_color he₁ he₂ hv₁ hv₂ hc₁ hc₂)

/-- Advancing `altFlipState` from `k` to `k + 1` (`1 ≤ k < P.length`): uncolor `P[k]`, then
recolor `P[k - 1]` to `curCol`. -/
theorem altFlipState_step {χ : ℕ → Option ℕ} {a b c₁ c₂ : ℕ} {P : List ℕ}
    (hnd : P.Nodup) (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < P.length) :
    let curCol := if k % 2 = 0 then c₁ else c₂
    Function.update
      (Function.update (altFlipState χ a b P k) (P[k]'hk2) none)
      (P[k - 1]'(by omega)) (some curCol) =
    altFlipState χ a b P (k + 1) := by
  intro curCol
  have hne : P[k - 1]'(by omega) ≠ P[k]'hk2 := fun heq => by
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have := congrArg Fin.val (hinj (a₁ := ⟨k - 1, by omega⟩) (a₂ := ⟨k, hk2⟩) heq)
    dsimp at this; omega
  have hswap : swapColor a b (χ (P[k - 1]'(by omega))) = some curCol := by
    rw [halt (k - 1) (by omega)]
    dsimp only [curCol]
    rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hp : k % 2 = 0
    · have hp' : (k - 1) % 2 = 1 := by omega
      simp [hp, hp', swapColor_some_right]
    · have hp' : (k - 1) % 2 = 0 := by omega
      simp [hp, hp', swapColor_some_left]
    · have hp' : (k - 1) % 2 = 1 := by omega
      simp [hp, hp', swapColor_some_left]
    · have hp' : (k - 1) % 2 = 0 := by omega
      simp [hp, hp', swapColor_some_right]
  have htake : P.take k = P.take (k - 1) ++ [P[k - 1]'(by omega)] := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  funext e
  have hc_k : 1 ≤ k ∧ k ≤ P.length := ⟨hk1, by omega⟩
  have hc_k1 : 1 ≤ k + 1 ∧ k + 1 ≤ P.length := ⟨by omega, by omega⟩
  simp only [altFlipState, hc_k, hc_k1, and_self, ↓reduceDIte, Nat.add_sub_cancel]
  by_cases h1 : e = P[k - 1]'(by omega)
  · subst h1
    rw [Function.update_self, Function.update_of_ne hne]
    simp only [flipPath, htake, List.mem_append, List.mem_singleton, or_true, ↓reduceIte, hswap]
  · rw [Function.update_of_ne h1]
    by_cases h2 : e = P[k]'hk2
    · subst h2; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne h2, Function.update_of_ne h2, Function.update_of_ne h1]
      simp only [flipPath, htake, List.mem_append, List.mem_singleton, h1, or_false]

/-- Finishing `altFlipState` at `k = P.length`: recoloring `P[P.length - 1]` to `curCol` produces
`flipPath χ a b P`. -/
theorem altFlipState_finish {χ : ℕ → Option ℕ} {a b c₁ c₂ : ℕ} {P : List ℕ}
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) (hpos : 1 ≤ P.length) :
    let curCol := if P.length % 2 = 0 then c₁ else c₂
    Function.update (altFlipState χ a b P P.length) (P[P.length - 1]'(by omega)) (some curCol) =
      flipPath χ a b P := by
  intro curCol
  have hswap : swapColor a b (χ (P[P.length - 1]'(by omega))) = some curCol := by
    rw [halt (P.length - 1) (by omega)]
    dsimp only [curCol]
    rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hp : P.length % 2 = 0
    · have hp' : (P.length - 1) % 2 = 1 := by omega
      simp [hp, hp', swapColor_some_right]
    · have hp' : (P.length - 1) % 2 = 0 := by omega
      simp [hp, hp', swapColor_some_left]
    · have hp' : (P.length - 1) % 2 = 1 := by omega
      simp [hp, hp', swapColor_some_left]
    · have hp' : (P.length - 1) % 2 = 0 := by omega
      simp [hp, hp', swapColor_some_right]
  have htake : P = P.take (P.length - 1) ++ [P[P.length - 1]'(by omega)] := by
    conv_lhs => rw [← List.take_length (l := P), show P.length = (P.length - 1) + 1 by omega]
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
  funext e
  have hc_len : 1 ≤ P.length ∧ P.length ≤ P.length := ⟨hpos, le_rfl⟩
  simp only [altFlipState, hc_len, and_self, ↓reduceDIte]
  by_cases h1 : e = P[P.length - 1]'(by omega)
  · subst h1
    rw [Function.update_self]
    simp only [flipPath, List.getElem_mem, ↓reduceIte, hswap]
  · rw [Function.update_of_ne h1, Function.update_of_ne h1]
    conv_rhs => rw [flipPath, htake]
    simp only [flipPath, List.mem_append, List.mem_singleton, h1, or_false]

/-- If `Function.update χ e (some c)` is a proper partial `κ`-coloring and `χ e = none`, then `c`
is missing at both endpoints of `e` in `χ`. -/
theorem miss_of_update_some_proper {G : EdgeGraph ℕ ℕ} {κ e c : ℕ} {χ : ℕ → Option ℕ}
    (hproper : G.IsPartialColoring κ (Function.update χ e (some c)))
    (he : e ∈ G.edges) (hnone : χ e = none) :
    ∀ x ∈ G.ends e, c ∈ G.miss κ χ x := by
  intro x hx
  have hcb := hproper.color_bounds he (by rw [Function.update_self])
  rw [EdgeGraph.mem_miss]
  refine ⟨hcb, fun e' he' hxe' hce' => ?_⟩
  by_cases hee : e' = e
  · subst hee; rw [hnone] at hce'; cases hce'
  · exact hee (hproper.eq_of_mem_ends_color he' he hxe' hx
      (by rw [Function.update_of_ne hee]; exact hce') (by rw [Function.update_self]))

/-- In `altFlipState χ a b P k`, querying `curCol` at `vs[k]` finds `P[k]` (if `k < P.length`)
or reports `curCol` missing (if `k = P.length`). -/
theorem altFlipState_query_at_k {G : EdgeGraph ℕ ℕ} {κ a b c₁ c₂ x0 y : ℕ} {χ : ℕ → Option ℕ}
    {P vs : List ℕ} (_hχ : G.IsPartialColoring κ χ)
    (hP : G.IsMaxAltPathFrom κ χ a b x0 y P) (hab : a ≠ b)
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (hw : G.WalkVertices P vs) (hlast : vs.getLast? = some y) (hvs_nd : vs.Nodup)
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ P.length) :
    let curCol := if k % 2 = 0 then c₁ else c₂
    let χk := altFlipState χ a b P k
    (∀ hk : k < P.length, P[k] ∈ G.edges ∧ vs[k]'(by rw [hw.length_eq]; omega) ∈ G.ends P[k] ∧
      χk P[k] = some curCol) ∧
    (k = P.length → curCol ∈ G.miss κ χk (vs[k]'(by rw [hw.length_eq]; omega))) := by
  intro curCol χk
  have hnd : P.Nodup := hP.1.1.nodup
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hk_cond : 1 ≤ k ∧ k ≤ P.length := ⟨hk1, hk2⟩
  constructor
  · intro hk
    have hne_prev : P[k]'hk ≠ P[k - 1]'(by omega) := fun heq => by
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨k, hk⟩) (a₂ := ⟨k - 1, by omega⟩) heq)
      dsimp at this; omega
    have hnot_take : P[k]'hk ∉ P.take (k - 1) := by
      intro hm
      obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem hm
      have hj_lt : j < k - 1 := by simp only [List.length_take] at hj; omega
      have hjeq : P[j]'(by omega) = P[k]'hk := by simpa [List.getElem_take] using hj_eq
      have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨j, by omega⟩) (a₂ := ⟨k, hk⟩) hjeq)
      dsimp at this; omega
    refine ⟨(hw.step k hk).1, (hw.step k hk).2 ▸ Sym2.mem_mk_left _ _, ?_⟩
    simp only [χk, altFlipState, hk_cond, and_self, ↓reduceDIte]
    rw [Function.update_of_ne hne_prev, flipPath_of_not_mem _ _ _ hnot_take]
    exact halt k hk
  · intro hk_eq
    subst hk_eq
    have hy_eq : vs[P.length]'(by rw [hw.length_eq]; omega) = y := walkVertices_last hw hlast
    have hmiss_y := altPath_end_missing hP hne hab hc12 hw hlast halt
    rw [hy_eq, EdgeGraph.mem_miss]
    refine ⟨(EdgeGraph.mem_miss.mp hmiss_y).1, fun e he hye hce => ?_⟩
    simp only [χk, altFlipState, hk_cond, and_self, ↓reduceDIte] at hce
    by_cases h1 : e = P[P.length - 1]'(by omega)
    · rw [h1, Function.update_self] at hce; cases hce
    · rw [Function.update_of_ne h1] at hce
      by_cases h2 : e ∈ P.take (P.length - 1)
      · -- `e = P[i]` with `i < P.length - 1`, so `y ∈ {vs[i], vs[i+1]}`, contradicting `vs.Nodup`!
        obtain ⟨i, hi_take, hi_eq⟩ := List.getElem_of_mem h2
        have hi_lt : i < P.length - 1 := by simp only [List.length_take] at hi_take; omega
        have hei : P[i]'(by omega) = e := by simpa [List.getElem_take] using hi_eq
        have hs := (hw.step i (by omega)).2; rw [hei] at hs
        rw [hs, Sym2.mem_iff] at hye
        have hinj := List.nodup_iff_injective_getElem.mp hvs_nd
        rcases hye with hyi | hyi1
        · have := congrArg Fin.val (hinj (a₁ := ⟨P.length, by rw [hw.length_eq]; omega⟩)
            (a₂ := ⟨i, by rw [hw.length_eq]; omega⟩) (hy_eq.trans hyi))
          dsimp at this; omega
        · have := congrArg Fin.val (hinj (a₁ := ⟨P.length, by rw [hw.length_eq]; omega⟩)
            (a₂ := ⟨i + 1, by rw [hw.length_eq]; omega⟩) (hy_eq.trans hyi1))
          dsimp at this; omega
      · rw [flipPath_of_not_mem _ _ _ h2] at hce
        exact (EdgeGraph.mem_miss.mp hmiss_y).2 e he hye hce

/-! ### `altPathTraverse`: bounded traversal of `G.maxAltPath` -/

/-- Traverse up to `cap` edges of the maximal `{a, b}`-alternating path starting at `x0` in
`O(min(|P|, cap) + 1)` oracle time, writing the visited edges into `buf` and the reached vertex
into `mem[endOut]`, and returning the number of traversed edges `min(|P|, cap)`. -/
wram_def altPathTraverse (fEdgeOfColor fOtherEnd : ℕ) (cH, x0, a, b, cap, buf, endOut) {
  r := fEdgeOfColor(cH, x0, a)
  if 0 < r {
    curCol := a
    otherCol := b
  } else {
    r := fEdgeOfColor(cH, x0, b)
    curCol := b
    otherCol := a
  }
  if cap == 0 {
    r := 0
  }
  x := x0
  len := 0
  while 0 < r {
    e := r - 1
    mem[buf + len] := e
    x := fOtherEnd(cH, e, x)
    len := len + 1
    tmp := curCol
    curCol := otherCol
    otherCol := tmp
    if len < cap {
      r := fEdgeOfColor(cH, x, curCol)
    } else {
      r := 0
    }
  }
  mem[endOut] := x
  return len
}

/-- Specification of `altPathTraverse`: writes the first `min |P| cap` edges of
`P = G.maxAltPath cfg.κ χ a b x0` into `buf[0 .. len - 1]`, writes the reached vertex into
`mem[endOut]` (equal to `G.maxAltPathEnd cfg.κ χ a b x0` whenever `|P| ≤ cap`), and returns
`len = min |P| cap`, leaving `coloringDS` and `ds` unchanged. -/
def altPathTraverseSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b, cap, bufL, endVal) args ds =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ),
      ⌜args = [cH, x0, a, b, cap, buf, endOut] ∧
        x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.κ ∧ 1 ≤ b ∧ b ≤ cfg.κ ∧ a ≠ b ∧
        (a ∈ G.miss cfg.κ χ x0 ∨ b ∈ G.miss cfg.κ χ x0) ∧
        cap ≤ bufL.length ∧ cap < 2 ^ w⌝ *
      coloringDS w cH cfg G χ ds * Assn.list buf bufL * (endOut ↦ endVal)
  post := fun (cfg, G, χ, x0, a, b, cap, bufL, _) args ds len ds' =>
    ⨆ (cH : ℕ) (buf : ℕ) (endOut : ℕ) (bufL' : List ℕ) (endV : ℕ),
      let P := G.maxAltPath cfg.κ χ a b x0
      ⌜args = [cH, x0, a, b, cap, buf, endOut] ∧ ds' = ds ∧
        len = min P.length cap ∧
        bufL'.length = bufL.length ∧
        bufL'.take len = P.take len ∧
        (P.length ≤ cap → endV = G.maxAltPathEnd cfg.κ χ a b x0) ∧
        endV < cfg.n ∧
        G.IsPathFrom x0 endV (P.take len)⌝ *
      coloringDS w cH cfg G χ ds * Assn.list buf bufL' * (endOut ↦ endV)

private structure TraverseLoopInv (cfg : ColoringCfg) (P vs bufL : List ℕ)
    (L c₁ c₂ k : ℕ) (bL : List ℕ) (cur oth xv rv : ℕ) : Prop where
  k_le : k ≤ L
  len_eq : bL.length = bufL.length
  take_eq : bL.take k = P.take k
  xv_eq : xv = vs.getD k 0
  xv_lt : xv < cfg.n
  cur_eq : cur = if k % 2 = 0 then c₁ else c₂
  oth_eq : oth = if k % 2 = 0 then c₂ else c₁
  rv_eq : rv = if k < L then P.getD k 0 + 1 else 0

theorem altPathTraverse_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fOtherEnd : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathTraverse fEdgeOfColor fOtherEnd))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathTraverseSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, cap, _, _) := x
        160 * min (G.maxAltPath cfg.κ χ a b x0).length cap + 200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, x0, a, b, cap, bufL, endVal⟩ with
    hx0 ha1 ha2 hb1 hb2 hab hmiss hcap_buf hcap_w
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  set P := G.maxAltPath cfg.κ χ a b x0 with hP_def
  set y := G.maxAltPathEnd cfg.κ χ a b x0 with hy_def
  have hP_spec : G.IsMaxAltPathFrom cfg.κ χ a b x0 y P :=
    G.maxAltPath_spec hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩) hmiss
  obtain ⟨vs, hwalk, hhead, hlast, hvs_nd⟩ := hP_spec.1.1
  have hvs0 : vs[0]'(by rw [hwalk.length_eq]; omega) = x0 := by
    cases vs with
    | nil => simp at hhead
    | cons v t => simp at hhead; exact hhead
  have hP_len_le : P.length ≤ cfg.m := isPathFrom_length_le hE hP_spec.1.1
  have hm_lt : cfg.m < 2 ^ w := hW.m_lt
  set L := min P.length cap with hL_def
  -- First probe `colEdgeOfColor(cH, x0, a)`
  sep_step from (cfg, G, χ) with hr1_0 hr1_some
  -- Case split on `P = []` vs `P ≠ []`? Easier: unify via `c₁, c₂` after the first `if 0 < r`!
  -- Actually let's prove helper: `∃ c₁ c₂, ((c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a)) ∧ AltColors χ c₁ c₂ P ∧ ...`
  -- Step `if 0 < r`:
  have hstart_exec : ∀ (c₁ c₂ r0 : ℕ),
      ((c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a)) →
      EdgeGraph.AltColors χ c₁ c₂ P →
      (r0 = if h : 0 < P.length then P[0]'h + 1 else 0) →
      r0 < 2 ^ w → c₁ < 2 ^ w → c₂ < 2 ^ w →
      let curCol0 := c₁
      let otherCol0 := c₂
      -- Loop helper: from right before `if cap == 0`, we finish!
      True := fun _ _ _ _ _ _ _ _ _ => trivial
  clear hstart_exec
  -- Branch on `0 < r` (edge of color `a` at `x0` vs check `b`)
  sep_step
  · -- `0 < r`: so `P ≠ []` and `P[0]` has color `a` (`c₁ = a, c₂ = b`)
    have ha_not_miss : a ∉ G.miss cfg.κ χ x0 := fun hm => by have := hr1_0.mpr hm; omega
    have hP_ne : P ≠ [] := fun hnil => ha_not_miss (hP_spec.2.1 hnil).1
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_ne
    have hc1_a : c₁ = a ∧ c₂ = b := by
      rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd hc2_miss ha_not_miss
    rw [hc1_a.1, hc1_a.2] at halt
    have hr_eq : r = P[0]'hP_pos + 1 :=
      (hr1_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
        by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
        by simpa using halt 0 hP_pos⟩
    sep_step; sep_step; sep_step
    -- `if cap == 0`
    sep_step
    · -- `cap == 0`: loop runs 0 times
      sep_step; sep_step; sep_step
      sep_while (fun _ : Unit =>
        ⟨[cH, x0, a, b, cap, buf, endOut, 0, a, b, x0, 0, 0, 0], ds, True, 18,
          [coloringDS w cH cfg G χ ds, Assn.list buf bufL, endOut ↦ endVal]⟩)
        (fun _ => 0) from ()
      sep_run
      exact ⟨[x0], EdgeGraph.WalkVertices.nil x0, rfl, rfl, by simp⟩
    · -- `0 < cap`: `L = min P.length cap ≥ 1`, enter `while 0 < r`
      sep_step; sep_step; sep_step
      sep_while (fun (s : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let k := s.1; let bL := s.2.1; let cur := s.2.2.1; let oth := s.2.2.2.1
        let xv := s.2.2.2.2.1; let rv := s.2.2.2.2.2.1; let ev := s.2.2.2.2.2.2.1; let tv := s.2.2.2.2.2.2.2
        ⟨[cH, x0, a, b, cap, buf, endOut, rv, cur, oth, xv, k, ev, tv],
          ds,
          TraverseLoopInv cfg P vs bufL L a b k bL cur oth xv rv,
          160 * (L - k) + 18,
          [coloringDS w cH cfg G χ ds, Assn.list buf bL, endOut ↦ endVal]⟩)
        (fun s => L - s.1) from (0, bufL, a, b, x0, P[0]'hP_pos + 1, 0, 0)
        with ⟨k, bL, cur, oth, xv, rv, ev, tv⟩
      · -- While body: `0 < rv` implies `k < L`
        have hk_le := hinv.k_le
        have hbl := hinv.len_eq
        have hk_lt : k < L := by
          by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
        have hk_P : k < P.length := by omega
        have hk_cap : k < cap := by omega
        have hrv_eq : rv = P[k]'hk_P + 1 := by
          have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
          rwa [List.getD_eq_getElem P 0 hk_P] at this
        have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
          have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
        have hek_lt : P[k]'hk_P < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_P).1)
        have hxk_mem : xv ∈ G.ends P[k] := by
          rw [hxv_eq]; exact (hwalk.step k hk_P).2 ▸ Sym2.mem_mk_left _ _
        have hbtake : (bL.set k P[k]).take (k + 1) = P.take (k + 1) := by
          rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by simp [hbl]; omega),
            List.getElem?_eq_getElem hk_P, List.getElem_set_self, List.take_set_of_le (le_refl k),
            hinv.take_eq]
        sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
        sep_step
        sep_step from (cfg, G, χ, ds) with hend_k hx_next_lt hx_next_ne
        have hx_next_eq : x = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
          have hs := (hwalk.step k hk_P).2
          rw [hxv_eq] at hend_k; rw [hend_k] at hs
          exact Sym2.congr_right.mp hs
        have hx_next_getD : x = vs.getD (k + 1) 0 := by
          rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx_next_eq
        sep_step; sep_step; sep_step; sep_step
        sep_step
        · -- `k + 1 < cap`: probe next color at `vs[k + 1]`
          have hoth1 : 1 ≤ oth := by rw [hinv.oth_eq]; split_ifs <;> omega
          have hoth2 : oth ≤ cfg.κ := by rw [hinv.oth_eq]; split_ifs <;> omega
          sep_step from (cfg, G, χ)
          have hr'_0 : r_1 = 0 ↔ oth ∈ G.miss cfg.κ χ x := by assumption
          have hr'_some : ∀ e, r_1 = e + 1 ↔ e ∈ G.edges ∧ x ∈ G.ends e ∧ χ e = some oth := by assumption
          have hr'_eq : r_1 = (if k + 1 < L then P.getD (k + 1) 0 + 1 else 0) := by
            by_cases hk1 : k + 1 < L
            · simp only [hk1, ↓reduceIte]
              have hk1_P : k + 1 < P.length := by omega
              rw [List.getD_eq_getElem P 0 hk1_P]
              have hstep1 := altPath_edge_at_k hproper hwalk halt hk1_P
              have hoth_eq : oth = if (k + 1) % 2 = 0 then a else b := by
                rw [hinv.oth_eq]; by_cases hp : k % 2 = 0
                · have hp1 : (k + 1) % 2 = 1 := by omega
                  simp only [hp, hp1, one_ne_zero, ↓reduceIte]
                · have hp1 : (k + 1) % 2 = 0 := by omega
                  simp only [hp, hp1, ↓reduceIte]
              exact (hr'_some P[k + 1]).mpr ⟨hstep1.1, hx_next_eq ▸ hstep1.2.1, hoth_eq ▸ hstep1.2.2.1⟩
            · simp only [hk1, ↓reduceIte]
              have hk1_eq : k + 1 = P.length := by omega
              have hy_eq : vs[k + 1]'(by rw [hwalk.length_eq]; omega) = y := by
                have := walkVertices_last hwalk hlast; simpa [hk1_eq] using this
              have hmiss_end := altPath_end_missing hP_spec hP_ne hab (Or.inl ⟨rfl, rfl⟩) hwalk hlast halt
              have hoth_eq : oth = if P.length % 2 = 0 then a else b := by
                rw [hinv.oth_eq, ← hk1_eq]
                by_cases hp : k % 2 = 0
                · have hp1 : (k + 1) % 2 = 1 := by omega
                  simp only [hp, hp1, one_ne_zero, ↓reduceIte]
                · have hp1 : (k + 1) % 2 = 0 := by omega
                  simp only [hp, hp1, ↓reduceIte]
              exact hr'_0.mpr (by rw [hx_next_eq, hy_eq, hoth_eq]; exact hmiss_end)
          exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt,
            by rw [hinv.oth_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
            by rw [hinv.cur_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
            hr'_eq⟩
        · -- `k + 1 = cap`: set `r := 0`, so `k + 1 = L`
          have hk1_L : k + 1 = L := by omega
          sep_step
          exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt,
            by rw [hinv.oth_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
            by rw [hinv.cur_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
            by simp [hk1_L]⟩
      · -- After while: `rv = 0`, so `k = L`
        have hk_le := hinv.k_le
        have hk_L : k = L := by
          by_contra hneL; have hlt : k < L := by omega
          have := hinv.rv_eq; simp only [hlt, ↓reduceIte] at this; omega
        have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
          have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
        have hbl := hinv.len_eq; have hbt := hinv.take_eq; have hxlt := hinv.xv_lt
        have hend_imp : P.length ≤ cap → xv = y := fun hle => by
          have hkP : k = P.length := by omega
          have := walkVertices_last hwalk hlast
          rw [hxv_eq]; simpa [hkP] using this
        have hpath_k : G.IsPathFrom x0 xv (P.take k) := by
          refine ⟨vs.take (k + 1), hwalk.take k (by omega), ?_, ?_, hvs_nd.take⟩
          · cases vs with | nil => simp at hhead | cons v t => simpa using hhead
          · rw [List.getLast?_eq_some_getLast (h := by
                intro h0; have h1 := List.length_take (i := k + 1) (l := vs)
                rw [h0, hwalk.length_eq] at h1; simp at h1),
              List.getLast_eq_getElem]
            simp [hwalk.length_eq, show min (k + 1) (P.length + 1) = k + 1 by omega, hxv_eq]
        sep_run
      · -- Loop entry invariant at `k = 0`
        exact ⟨Nat.zero_le _, rfl, by simp,
          by rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hvs0.symm,
          hx0, rfl, rfl,
          by simp only [show 0 < L by omega, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]⟩
  · -- `r == 0`: `a` is missing at `x0`, so probe `b`
    have ha_miss : a ∈ G.miss cfg.κ χ x0 := hr1_0.mp (by omega)
    sep_step; sep_step from (cfg, G, χ) with hr2_0 hr2_some
    sep_step; sep_step; sep_step
    by_cases hP_nil : P = []
    · -- `P = []`: `b` is also missing at `x0`, so `r2 = 0`!
      have hb_miss : b ∈ G.miss cfg.κ χ x0 := (hP_spec.2.1 hP_nil).2
      have hr2_eq0 : r_1 = 0 := hr2_0.mpr hb_miss
      have hL0 : L = 0 := by simp [hL_def, hP_nil]
      have hy_eq_x0 : x0 = y := by
        have := hP_spec.1.1; rw [hP_nil] at this
        obtain ⟨vs', hw', hh', hl', _⟩ := this
        cases vs' with
        | nil => simp at hh'
        | cons v t =>
          cases t with
          | nil => simp at hh' hl'; exact hh'.symm.trans hl'
          | cons _ _ => have := hw'.length_eq; simp at this
      have hpath0 : G.IsPathFrom x0 x0 (P.take 0) := by
        simp [EdgeGraph.IsPathFrom]; exact ⟨[x0], EdgeGraph.WalkVertices.nil x0, rfl, rfl, by simp⟩
      sep_step
      · -- `cap == 0`
        sep_step; sep_step; sep_step
        sep_while (fun _ : Unit =>
          ⟨[cH, x0, a, b, cap, buf, endOut, 0, b, a, x0, 0, 0, 0], ds, True, 18,
            [coloringDS w cH cfg G χ ds, Assn.list buf bufL, endOut ↦ endVal]⟩)
          (fun _ => 0) from ()
        sep_run
      · -- `cap ≠ 0`: `r_1 = 0`, so `while` runs 0 times!
        rw [hr2_eq0]
        sep_step; sep_step; sep_step
        sep_while (fun _ : Unit =>
          ⟨[cH, x0, a, b, cap, buf, endOut, 0, b, a, x0, 0, 0, 0], ds, True, 18,
            [coloringDS w cH cfg G χ ds, Assn.list buf bufL, endOut ↦ endVal]⟩)
          (fun _ => 0) from ()
        sep_run
    · -- `P ≠ []` and `a ∈ G.miss`: so `c₁ = b, c₂ = a` and `r_1 = P[0] + 1`!
      have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_nil
      obtain ⟨c₁, c₂, hc12, halt, hc2_miss⟩ := isMaxAltPathFrom_start_colors hP_spec hP_nil
      have hc1_b : c₁ = b ∧ c₂ = a := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exfalso
          have h0 := halt 0 hP_pos; simp at h0
          exact (EdgeGraph.mem_miss.mp ha_miss).2 P[0] (hwalk.step 0 hP_pos).1
            (by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _) h0
        · exact ⟨rfl, rfl⟩
      rw [hc1_b.1, hc1_b.2] at halt
      have hr_eq : r_1 = P[0]'hP_pos + 1 :=
        (hr2_some P[0]).mpr ⟨(hwalk.step 0 hP_pos).1,
          by have hs := (hwalk.step 0 hP_pos).2; rw [hvs0] at hs; exact hs ▸ Sym2.mem_mk_left _ _,
          by simpa using halt 0 hP_pos⟩
      sep_step
      · -- `cap == 0`
        sep_step; sep_step; sep_step
        sep_while (fun _ : Unit =>
          ⟨[cH, x0, a, b, cap, buf, endOut, 0, b, a, x0, 0, 0, 0], ds, True, 18,
            [coloringDS w cH cfg G χ ds, Assn.list buf bufL, endOut ↦ endVal]⟩)
          (fun _ => 0) from ()
        sep_run
        exact ⟨[x0], EdgeGraph.WalkVertices.nil x0, rfl, rfl, by simp⟩
      · -- `0 < cap`: symmetric `while` loop with `c₁ = b, c₂ = a`
        sep_step; sep_step; sep_step
        sep_while (fun (s : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
          let k := s.1; let bL := s.2.1; let cur := s.2.2.1; let oth := s.2.2.2.1
          let xv := s.2.2.2.2.1; let rv := s.2.2.2.2.2.1; let ev := s.2.2.2.2.2.2.1; let tv := s.2.2.2.2.2.2.2
          ⟨[cH, x0, a, b, cap, buf, endOut, rv, cur, oth, xv, k, ev, tv],
            ds,
            TraverseLoopInv cfg P vs bufL L b a k bL cur oth xv rv,
            160 * (L - k) + 18,
            [coloringDS w cH cfg G χ ds, Assn.list buf bL, endOut ↦ endVal]⟩)
          (fun s => L - s.1) from (0, bufL, b, a, x0, P[0]'hP_pos + 1, 0, 0)
          with ⟨k, bL, cur, oth, xv, rv, ev, tv⟩
        · have hk_le := hinv.k_le
          have hbl := hinv.len_eq
          have hk_lt : k < L := by
            by_contra hge; have := hinv.rv_eq; simp only [hge, ↓reduceIte] at this; omega
          have hk_P : k < P.length := by omega
          have hrv_eq : rv = P[k]'hk_P + 1 := by
            have := hinv.rv_eq; simp only [hk_lt, ↓reduceIte] at this
            rwa [List.getD_eq_getElem P 0 hk_P] at this
          have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
            have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
          have hek_lt : P[k]'hk_P < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step k hk_P).1)
          have hxk_mem : xv ∈ G.ends P[k] := by
            rw [hxv_eq]; exact (hwalk.step k hk_P).2 ▸ Sym2.mem_mk_left _ _
          have hbtake : (bL.set k P[k]).take (k + 1) = P.take (k + 1) := by
            rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by simp [hbl]; omega),
              List.getElem?_eq_getElem hk_P, List.getElem_set_self, List.take_set_of_le (le_refl k),
              hinv.take_eq]
          sep_step; rw [hrv_eq]; simp only [Nat.add_sub_cancel]
          sep_step
          sep_step from (cfg, G, χ, ds) with hend_k hx_next_lt hx_next_ne
          have hx_next_eq : x = vs[k + 1]'(by rw [hwalk.length_eq]; omega) := by
            have hs := (hwalk.step k hk_P).2
            rw [hxv_eq] at hend_k; rw [hend_k] at hs
            exact Sym2.congr_right.mp hs
          have hx_next_getD : x = vs.getD (k + 1) 0 := by
            rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hx_next_eq
          sep_step; sep_step; sep_step; sep_step
          sep_step
          · have hoth1 : 1 ≤ oth := by rw [hinv.oth_eq]; split_ifs <;> omega
            have hoth2 : oth ≤ cfg.κ := by rw [hinv.oth_eq]; split_ifs <;> omega
            sep_step from (cfg, G, χ)
            have hr'_0 : r_2 = 0 ↔ oth ∈ G.miss cfg.κ χ x := by assumption
            have hr'_some : ∀ e, r_2 = e + 1 ↔ e ∈ G.edges ∧ x ∈ G.ends e ∧ χ e = some oth := by assumption
            have hr'_eq : r_2 = (if k + 1 < L then P.getD (k + 1) 0 + 1 else 0) := by
              by_cases hk1 : k + 1 < L
              · simp only [hk1, ↓reduceIte]
                have hk1_P : k + 1 < P.length := by omega
                rw [List.getD_eq_getElem P 0 hk1_P]
                have hstep1 := altPath_edge_at_k hproper hwalk halt hk1_P
                have hoth_eq : oth = if (k + 1) % 2 = 0 then b else a := by
                  rw [hinv.oth_eq]; by_cases hp : k % 2 = 0
                  · have hp1 : (k + 1) % 2 = 1 := by omega
                    simp only [hp, hp1, one_ne_zero, ↓reduceIte]
                  · have hp1 : (k + 1) % 2 = 0 := by omega
                    simp only [hp, hp1, ↓reduceIte]
                exact (hr'_some P[k + 1]).mpr ⟨hstep1.1, hx_next_eq ▸ hstep1.2.1, hoth_eq ▸ hstep1.2.2.1⟩
              · simp only [hk1, ↓reduceIte]
                have hk1_eq : k + 1 = P.length := by omega
                have hy_eq : vs[k + 1]'(by rw [hwalk.length_eq]; omega) = y := by
                  have := walkVertices_last hwalk hlast; simpa [hk1_eq] using this
                have hmiss_end := altPath_end_missing hP_spec hP_nil hab (Or.inr ⟨rfl, rfl⟩) hwalk hlast halt
                have hoth_eq : oth = if P.length % 2 = 0 then b else a := by
                  rw [hinv.oth_eq, ← hk1_eq]
                  by_cases hp : k % 2 = 0
                  · have hp1 : (k + 1) % 2 = 1 := by omega
                    simp only [hp, hp1, one_ne_zero, ↓reduceIte]
                  · have hp1 : (k + 1) % 2 = 0 := by omega
                    simp only [hp, hp1, ↓reduceIte]
                exact hr'_0.mpr (by rw [hx_next_eq, hy_eq, hoth_eq]; exact hmiss_end)
            exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt,
              by rw [hinv.oth_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
              by rw [hinv.cur_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
              hr'_eq⟩
          · have hk1_L : k + 1 = L := by omega
            sep_step
            exact ⟨by omega, by simp [hbl], hbtake, hx_next_getD, hx_next_lt,
              by rw [hinv.oth_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
              by rw [hinv.cur_eq]; by_cases hp : k % 2 = 0 <;> simp [hp, show (k + 1) % 2 = 0 ↔ k % 2 ≠ 0 by omega],
              by simp [hk1_L]⟩
        · have hk_le := hinv.k_le
          have hk_L : k = L := by
            by_contra hneL; have hlt : k < L := by omega
            have := hinv.rv_eq; simp only [hlt, ↓reduceIte] at this; omega
          have hxv_eq : xv = vs[k]'(by rw [hwalk.length_eq]; omega) := by
            have := hinv.xv_eq; rwa [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)] at this
          have hbl := hinv.len_eq; have hbt := hinv.take_eq; have hxlt := hinv.xv_lt
          have hend_imp : P.length ≤ cap → xv = y := fun hle => by
            have hkP : k = P.length := by omega
            have := walkVertices_last hwalk hlast
            rw [hxv_eq]; simpa [hkP] using this
          have hpath_k : G.IsPathFrom x0 xv (P.take k) := by
            refine ⟨vs.take (k + 1), hwalk.take k (by omega), ?_, ?_, hvs_nd.take⟩
            · cases vs with | nil => simp at hhead | cons v t => simpa using hhead
            · rw [List.getLast?_eq_some_getLast (h := by
                  intro h0; have h1 := List.length_take (i := k + 1) (l := vs)
                  rw [h0, hwalk.length_eq] at h1; simp at h1),
                List.getLast_eq_getElem]
              simp [hwalk.length_eq, show min (k + 1) (P.length + 1) = k + 1 by omega, hxv_eq]
          sep_run
        · exact ⟨Nat.zero_le _, rfl, by simp,
            by rw [List.getD_eq_getElem vs 0 (by rw [hwalk.length_eq]; omega)]; exact hvs0.symm,
            hx0, rfl, rfl,
            by simp only [show 0 < L by omega, ↓reduceIte, List.getD_eq_getElem P 0 hP_pos]⟩

/-! ### `altPathFlip`: 1-pass zero-scratch in-place flip of `G.maxAltPath` -/

/-- Flip the maximal `{a, b}`-alternating path `P` starting at `x0` in a single pass with zero
scratch memory in `O(|P| + 1)` oracle time.
Writes `(endV, |P|)` to `outBuf[0..1]` and returns `endV = G.maxAltPathEnd cfg.κ χ a b x0`. -/
wram_def altPathFlip (fEdgeOfColor fOtherEnd fColSet : ℕ) (cH, x0, a, b, outBuf) {
  r := fEdgeOfColor(cH, x0, a)
  if 0 < r {
    prevCol := a
    curCol := b
  } else {
    r := fEdgeOfColor(cH, x0, b)
    prevCol := b
    curCol := a
  }
  if r == 0 {
    mem[outBuf] := x0
    mem[outBuf + 1] := 0
    return x0
  }
  prevE := r - 1
  x := fOtherEnd(cH, prevE, x0)
  dummy := fColSet(cH, prevE, 0)
  len := 1
  r := fEdgeOfColor(cH, x, curCol)
  while 0 < r {
    eNext := r - 1
    xNext := fOtherEnd(cH, eNext, x)
    dummy := fColSet(cH, eNext, 0)
    dummy := fColSet(cH, prevE, curCol)
    prevE := eNext
    x := xNext
    tmp := prevCol
    prevCol := curCol
    curCol := tmp
    len := len + 1
    r := fEdgeOfColor(cH, x, curCol)
  }
  dummy := fColSet(cH, prevE, curCol)
  mem[outBuf] := x
  mem[outBuf + 1] := len
  return x
}

/-- Specification of `altPathFlip`: updates `coloringDS` from `χ` to `flipPath χ a b P`
(where `P = G.maxAltPath cfg.κ χ a b x0`), preserves non-`φ'` dictionary keys, writes
`(G.maxAltPathEnd cfg.κ χ a b x0, P.length)` into `outBuf[0..1]`, and returns
`G.maxAltPathEnd cfg.κ χ a b x0`, in `O(|P| + 1)` oracle time. -/
def altPathFlipSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, x0, a, b, v0, v1) args ds =>
    ⨆ (cH : ℕ) (outBuf : ℕ),
      ⌜args = [cH, x0, a, b, outBuf] ∧
        x0 < cfg.n ∧ 1 ≤ a ∧ a ≤ cfg.κ ∧ 1 ≤ b ∧ b ≤ cfg.κ ∧ a ≠ b ∧
        (a ∈ G.miss cfg.κ χ x0 ∨ b ∈ G.miss cfg.κ χ x0)⌝ *
      coloringDS w cH cfg G χ ds * (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (cfg, G, χ, x0, a, b, _, _) args ds endV ds' =>
    ⨆ (cH : ℕ) (outBuf : ℕ),
      let P := G.maxAltPath cfg.κ χ a b x0
      ⌜args = [cH, x0, a, b, outBuf] ∧
        endV = G.maxAltPathEnd cfg.κ χ a b x0 ∧
        DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G (flipPath χ a b P) ds' *
      (outBuf ↦ endV) * (outBuf + 1 ↦ P.length)

/-! ### `altPathFlipBuf`: 2-pass flip of a pre-traversed maximal alternating path -/

/-- Prefix-uncolored state for Pass 1 of `altPathFlipBuf`. -/
def bufUncolState (χ : ℕ → Option ℕ) (P : List ℕ) (i : ℕ) : ℕ → Option ℕ :=
  fun e => if e ∈ P.take i then none else χ e

/-- Prefix-recolored state for Pass 2 of `altPathFlipBuf`. -/
def bufRecolState (χ : ℕ → Option ℕ) (a b : ℕ) (P : List ℕ) (i : ℕ) : ℕ → Option ℕ :=
  fun e => if e ∈ P.take i then flipPath χ a b P e else if e ∈ P then none else χ e

theorem bufUncolState_step {χ : ℕ → Option ℕ} {P : List ℕ} {i : ℕ} (hi : i < P.length) :
    Function.update (bufUncolState χ P i) P[i] none = bufUncolState χ P (i + 1) := by
  have htake : P.take (i + 1) = P.take i ++ [P[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  funext e
  by_cases he : e = P[i]
  · subst he
    simp only [Function.update_self, bufUncolState, htake, List.mem_append, List.mem_singleton,
      or_true, ↓reduceIte]
  · rw [Function.update_of_ne he]
    simp only [bufUncolState, htake, List.mem_append, List.mem_singleton, he, or_false]

theorem bufRecolState_step {χ : ℕ → Option ℕ} {a b c₁ c₂ : ℕ} {P : List ℕ}
    (hc12 : (c₁ = a ∧ c₂ = b) ∨ (c₁ = b ∧ c₂ = a))
    (halt : EdgeGraph.AltColors χ c₁ c₂ P) {i : ℕ} (hi : i < P.length) :
    let cur := if i % 2 = 0 then c₂ else c₁
    Function.update (bufRecolState χ a b P i) P[i] (some cur) =
      bufRecolState χ a b P (i + 1) := by
  intro cur
  have hswap : flipPath χ a b P P[i] = some cur := by
    rw [flipPath_of_mem _ _ _ (List.getElem_mem hi), halt i hi]
    dsimp only [cur]
    rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> by_cases hp : i % 2 = 0 <;>
      simp [hp, swapColor_some_left, swapColor_some_right]
  have htake : P.take (i + 1) = P.take i ++ [P[i]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hi]; rfl
  funext e
  by_cases he : e = P[i]
  · subst he
    simp only [Function.update_self, bufRecolState, htake, List.mem_append, List.mem_singleton,
      or_true, ↓reduceIte, hswap]
  · rw [Function.update_of_ne he]
    simp only [bufRecolState, htake, List.mem_append, List.mem_singleton, he, or_false]

theorem bufRecolState_proper {G : EdgeGraph ℕ ℕ} {κ a b : ℕ} {χ : ℕ → Option ℕ} {P : List ℕ}
    (hflip : G.IsPartialColoring κ (flipPath χ a b P)) (i : ℕ) :
    G.IsPartialColoring κ (bufRecolState χ a b P i) := by
  have hsub : ∀ e c, bufRecolState χ a b P i e = some c → flipPath χ a b P e = some c := by
    intro e c hc
    dsimp only [bufRecolState] at hc
    split_ifs at hc with h1 h2
    · exact hc
    · rw [flipPath_of_not_mem _ _ _ h2]; exact hc
  exact ⟨fun e he c hc => hflip.color_bounds he (hsub e c hc),
    fun e₁ he₁ e₂ he₂ hne ⟨v, hv₁, hv₂⟩ c hc₁ hc₂ =>
      hne (hflip.eq_of_mem_ends_color he₁ he₂ hv₁ hv₂ (hsub e₁ c hc₁) (hsub e₂ c hc₂))⟩

/-- Flip a pre-traversed maximal `{a, b}`-alternating path `P` stored in `buf[0 .. len - 1]` in
two passes (uncolor all, then recolor with swapped colors) in `O(len + 1)` oracle time. -/
wram_def altPathFlipBuf (fGet fColSet : ℕ) (cH, buf, len, a, b) {
  if len == 0 {
    return 0
  }
  e0 := mem[buf]
  c0 := fGet(cH, e0)
  if c0 == a {
    c1 := b
  } else {
    c1 := a
  }
  for i in 0 .. len {
    e := mem[buf + i]
    r := fColSet(cH, e, 0)
  }
  cur := c1
  nxt := c0
  for j in 0 .. len {
    e := mem[buf + j]
    r := fColSet(cH, e, cur)
    tmp := cur
    cur := nxt
    nxt := tmp
  }
  return 0
}

/-- Specification of `altPathFlipBuf`: flips any maximal `{a, b}`-alternating path `P` stored in
`buf[0 .. len - 1]` (`len = P.length`) in `O(|P| + 1)` oracle time, preserving non-`φ'` keys. -/
def altPathFlipBufSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, bufL, P, a, b) args ds =>
    ⨆ (cH : ℕ) (buf : ℕ),
      ⌜args = [cH, buf, P.length, a, b] ∧
        1 ≤ a ∧ a ≤ cfg.κ ∧ 1 ≤ b ∧ b ≤ cfg.κ ∧ a ≠ b ∧
        G.IsMaxAltPath cfg.κ χ a b P ∧
        P.length ≤ bufL.length ∧ bufL.take P.length = P⌝ *
      coloringDS w cH cfg G χ ds * Assn.list buf bufL
  post := fun (cfg, G, χ, bufL, P, a, b) args ds v ds' =>
    ⨆ (cH : ℕ) (buf : ℕ),
      ⌜args = [cH, buf, P.length, a, b] ∧ v = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G (flipPath χ a b P) ds' * Assn.list buf bufL

theorem altPathFlipBuf_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fGet fColSet : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (altPathFlipBuf fGet fColSet))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((altPathFlipBufSpec w).withCost fun x _ => 3500 * x.2.2.2.2.1.length + 180) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, bufL, P, a, b⟩ with ha1 ha2 hb1 hb2 hab hP hlen_buf htake_buf
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  obtain ⟨x0, y, hP_from⟩ := hP
  have hnd : P.Nodup := hP_from.1.1.nodup
  obtain ⟨vs, hwalk, _, _, _⟩ := hP_from.1.1
  have hflip_proper : G.IsPartialColoring cfg.κ (flipPath χ a b P) :=
    hP_from.flipPath_isPartialColoring hproper (Finset.mem_Icc.mpr ⟨ha1, ha2⟩) (Finset.mem_Icc.mpr ⟨hb1, hb2⟩)
  have hbuf_eq : ∀ (k : ℕ) (hk : k < P.length), bufL[k]'(by omega) = P[k]'hk := by
    intro k hk
    have h1 : (bufL.take P.length)[k]'(by simp; omega) = P[k]'hk := by simp [htake_buf]
    simpa [List.getElem_take] using h1
  sep_step
  · -- `P.length == 0`
    have hnil : P = [] := List.eq_nil_of_length_eq_zero hcond
    rw [hnil, flipPath_nil]
    sep_run
  · -- `0 < P.length`
    have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hpos : 0 < P.length := by omega
    obtain ⟨c₁, c₂, hc12, halt, _⟩ := isMaxAltPathFrom_start_colors hP_from hne
    have he0_eq : ∀ h, bufL[0]'h = P[0]'hpos := fun _ => hbuf_eq 0 hpos
    have he0_lt : P[0]'hpos < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step 0 hpos).1)
    have hc0_eq : χ P[0] = some c₁ := by simpa using halt 0 hpos
    have hc1_bounds : 1 ≤ c₁ ∧ c₁ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hc2_bounds : 1 ≤ c₂ ∧ c₂ ≤ cfg.κ := by rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hc0_getD : (χ P[0]).getD 0 = c₁ := by simp [hc0_eq]
    sep_step; sep_step; simp only [he0_eq]
    sep_step from (cfg, G, χ, ds) with _ _ hc0_val
    rw [hc0_getD] at hc0_val
    rcases hc0_val.symm with rfl
    sep_step
    · -- `c₁ == a`, so `c₁ = a, c₂ = b`
      have hcb : b = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd hcond_1.symm hab
      sep_step; rw [hcb]
      have hbuf0 : χ = bufUncolState χ P 0 := by funext e; simp [bufUncolState]
      rw [hbuf0]
      sep_for (fun i (s : DictState × ℕ × ℕ) =>
        ⟨[cH, buf, P.length, a, b, P[0]'hpos, c₁, c₂, i, s.2.1, s.2.2, 0, 0, 0, 0],
          s.1,
          i ≤ P.length ∧ DictPreservesNonPhi ds s.1,
          1720 * (P.length - i) + 1740 * P.length + 40,
          [coloringDS w cH cfg G (bufUncolState χ P i) s.1, Assn.list buf bufL]⟩)
        with ⟨ds1, etmp, rtmp⟩
      · have hei_eq : ∀ h, bufL[i]'h = P[i]'hhi := fun _ => hbuf_eq i hhi
        have hei_lt : P[i]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step i hhi).1)
        sep_step; simp only [hei_eq]
        sep_step from (cfg, G, bufUncolState χ P i)
        simp only [↓reduceIte, bufUncolState_step hhi]
        exact hinv_1.trans (by assumption)
      · -- Pass 2: recolor `P[0 .. len - 1]`
        have hbridge : bufUncolState χ P P.length = bufRecolState χ a b P 0 := by
          funext e; simp [bufUncolState, bufRecolState]
        rw [hbridge]
        sep_step; sep_step
        sep_for (fun j (s : DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
          ⟨[cH, buf, P.length, a, b, P[0]'hpos, c₁, c₂, P.length, s.2.1, s.2.2.1,
              s.2.2.2.1, s.2.2.2.2.1, j, s.2.2.2.2.2],
            s.1,
            j ≤ P.length ∧ DictPreservesNonPhi ds s.1 ∧
              s.2.2.2.1 = (if j % 2 = 0 then c₂ else c₁) ∧
              s.2.2.2.2.1 = (if j % 2 = 0 then c₁ else c₂),
            1720 * (P.length - j) + 15,
            [coloringDS w cH cfg G (bufRecolState χ a b P j) s.1, Assn.list buf bufL]⟩)
          with ⟨ds2, etmp2, rtmp2, curV, nxtV, tmpV⟩
        · have hej_eq : ∀ h, bufL[j]'h = P[j]'hhi := fun _ => hbuf_eq j hhi
          have hej_lt : P[j]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step j hhi).1)
          have hdp2 : DictPreservesNonPhi ds ds2 := by assumption
          have hcur_eq : curV = (if j % 2 = 0 then c₂ else c₁) := by assumption
          have hnxt_eq : nxtV = (if j % 2 = 0 then c₁ else c₂) := by assumption
          have hcur1 : 1 ≤ curV := by rw [hcur_eq]; split_ifs <;> omega
          have hcur2 : curV ≤ cfg.κ := by rw [hcur_eq]; split_ifs <;> omega
          have hnone_j : bufRecolState χ a b P j P[j] = none := by
            have hnot_take : P[j]'hhi ∉ P.take j := by
              intro hm; obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hm
              have hl' : l < j := by simp only [List.length_take] at hl; omega
              have hle' : P[l]'(by omega) = P[j]'hhi := by simpa [List.getElem_take] using hleq
              have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨l, by omega⟩) (a₂ := ⟨j, hhi⟩) hle')
              dsimp at this; omega
            simp [bufRecolState, hnot_take, List.getElem_mem hhi]
          have hstep_j : Function.update (bufRecolState χ a b P j) P[j] (some curV) =
              bufRecolState χ a b P (j + 1) := by
            rw [hcur_eq]; exact bufRecolState_step hc12 halt hhi
          have hmiss_j : 1 ≤ curV → bufRecolState χ a b P j P[j] ≠ some curV →
              ∀ x ∈ G.ends P[j], curV ∈ G.miss cfg.κ (bufRecolState χ a b P j) x :=
            fun _ _ => miss_of_update_some_proper (hstep_j.symm ▸ bufRecolState_proper hflip_proper (j + 1))
              (hwalk.step j hhi).1 hnone_j
          sep_step; simp only [hej_eq]
          sep_step from (cfg, G, bufRecolState χ a b P j)
          simp only [show curV ≠ 0 by omega, ↓reduceIte, hstep_j]
          sep_run
          · rw [hnxt_eq]; by_cases hp : j % 2 = 0
            · have hp1 : (j + 1) % 2 = 1 := by omega
              simp only [hp, hp1, one_ne_zero, ↓reduceIte]
            · have hp1 : (j + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte]
          · rw [hcur_eq]; by_cases hp : j % 2 = 0
            · have hp1 : (j + 1) % 2 = 1 := by omega
              simp only [hp, hp1, one_ne_zero, ↓reduceIte]
            · have hp1 : (j + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte]
          · exact hdp2.trans (by assumption)
        · have hfull : bufRecolState χ a b P P.length = flipPath χ a b P := by
            funext e; simp only [bufRecolState, List.take_length]
            by_cases hm : e ∈ P <;> simp [hm, flipPath_of_not_mem]
          rw [hfull]
          sep_run
          rw [← hbuf0, ← hcb]
    · -- `c₁ ≠ a`, so `c₁ = b, c₂ = a`
      have hca : a = c₂ := by
        rcases hc12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact absurd rfl hcond_1
        · rfl
      sep_step; rw [hca]
      have hbuf0 : χ = bufUncolState χ P 0 := by funext e; simp [bufUncolState]
      rw [hbuf0]
      sep_for (fun i (s : DictState × ℕ × ℕ) =>
        ⟨[cH, buf, P.length, a, b, P[0]'hpos, c₁, c₂, i, s.2.1, s.2.2, 0, 0, 0, 0],
          s.1,
          i ≤ P.length ∧ DictPreservesNonPhi ds s.1,
          1720 * (P.length - i) + 1740 * P.length + 40,
          [coloringDS w cH cfg G (bufUncolState χ P i) s.1, Assn.list buf bufL]⟩)
        with ⟨ds1, etmp, rtmp⟩
      · have hei_eq : ∀ h, bufL[i]'h = P[i]'hhi := fun _ => hbuf_eq i hhi
        have hei_lt : P[i]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step i hhi).1)
        sep_step; simp only [hei_eq]
        sep_step from (cfg, G, bufUncolState χ P i)
        simp only [↓reduceIte, bufUncolState_step hhi]
        exact hinv_1.trans (by assumption)
      · have hbridge : bufUncolState χ P P.length = bufRecolState χ a b P 0 := by
          funext e; simp [bufUncolState, bufRecolState]
        rw [hbridge]
        sep_step; sep_step
        sep_for (fun j (s : DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
          ⟨[cH, buf, P.length, a, b, P[0]'hpos, c₁, c₂, P.length, s.2.1, s.2.2.1,
              s.2.2.2.1, s.2.2.2.2.1, j, s.2.2.2.2.2],
            s.1,
            j ≤ P.length ∧ DictPreservesNonPhi ds s.1 ∧
              s.2.2.2.1 = (if j % 2 = 0 then c₂ else c₁) ∧
              s.2.2.2.2.1 = (if j % 2 = 0 then c₁ else c₂),
            1720 * (P.length - j) + 15,
            [coloringDS w cH cfg G (bufRecolState χ a b P j) s.1, Assn.list buf bufL]⟩)
          with ⟨ds2, etmp2, rtmp2, curV, nxtV, tmpV⟩
        · have hej_eq : ∀ h, bufL[j]'h = P[j]'hhi := fun _ => hbuf_eq j hhi
          have hej_lt : P[j]'hhi < cfg.m := Finset.mem_range.mp (hE ▸ (hwalk.step j hhi).1)
          have hdp2 : DictPreservesNonPhi ds ds2 := by assumption
          have hcur_eq : curV = (if j % 2 = 0 then c₂ else c₁) := by assumption
          have hnxt_eq : nxtV = (if j % 2 = 0 then c₁ else c₂) := by assumption
          have hcur1 : 1 ≤ curV := by rw [hcur_eq]; split_ifs <;> omega
          have hcur2 : curV ≤ cfg.κ := by rw [hcur_eq]; split_ifs <;> omega
          have hnone_j : bufRecolState χ a b P j P[j] = none := by
            have hnot_take : P[j]'hhi ∉ P.take j := by
              intro hm; obtain ⟨l, hl, hleq⟩ := List.getElem_of_mem hm
              have hl' : l < j := by simp only [List.length_take] at hl; omega
              have hle' : P[l]'(by omega) = P[j]'hhi := by simpa [List.getElem_take] using hleq
              have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨l, by omega⟩) (a₂ := ⟨j, hhi⟩) hle')
              dsimp at this; omega
            simp [bufRecolState, hnot_take, List.getElem_mem hhi]
          have hstep_j : Function.update (bufRecolState χ a b P j) P[j] (some curV) =
              bufRecolState χ a b P (j + 1) := by
            rw [hcur_eq]; exact bufRecolState_step hc12 halt hhi
          have hmiss_j : 1 ≤ curV → bufRecolState χ a b P j P[j] ≠ some curV →
              ∀ x ∈ G.ends P[j], curV ∈ G.miss cfg.κ (bufRecolState χ a b P j) x :=
            fun _ _ => miss_of_update_some_proper (hstep_j.symm ▸ bufRecolState_proper hflip_proper (j + 1))
              (hwalk.step j hhi).1 hnone_j
          sep_step; simp only [hej_eq]
          sep_step from (cfg, G, bufRecolState χ a b P j)
          simp only [show curV ≠ 0 by omega, ↓reduceIte, hstep_j]
          sep_run
          · rw [hnxt_eq]; by_cases hp : j % 2 = 0
            · have hp1 : (j + 1) % 2 = 1 := by omega
              simp only [hp, hp1, one_ne_zero, ↓reduceIte]
            · have hp1 : (j + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte]
          · rw [hcur_eq]; by_cases hp : j % 2 = 0
            · have hp1 : (j + 1) % 2 = 1 := by omega
              simp only [hp, hp1, one_ne_zero, ↓reduceIte]
            · have hp1 : (j + 1) % 2 = 0 := by omega
              simp only [hp, hp1, ↓reduceIte]
          · exact hdp2.trans (by assumption)
        · have hfull : bufRecolState χ a b P P.length = flipPath χ a b P := by
            funext e; simp only [bufRecolState, List.take_length]
            by_cases hm : e ∈ P <;> simp [hm, flipPath_of_not_mem]
          rw [hfull]
          sep_run
          rw [← hbuf0, ← hca]

end Vizing.DS9