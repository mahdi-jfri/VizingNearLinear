module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Vizing.Bipartite.Basic
public import Vizing.Coloring.Flip

/-!
# Section 3 alternating-path lemmas: color counts, overlap uniqueness, and bipartite parity

Building on the general path-flipping lemmas of `Vizing.Coloring.Flip`
(`flipPath_isPartialColoring`, `miss_flipPath_of_ne`, `miss_flipPath_start_mem_right`), this file
proves the additional maximal-alternating-path facts needed by Section 3 (`Vizing/Bipartite/`):

* Disjoint-color path preservation (`IsMaxAltPathFrom.of_flipPath_disjoint_colors`).
* Incidence characterization (`IsMaxAltPathFrom.mem_iff_mem_walkVertices`).
* Edge-count and length bounds (`card_path_color`, `colorCount_flipPath_le`,
  `length_le_two_mul_colorCount`).
* Unique maximal-path overlap (`eq_or_reverse_of_mem`): two maximal `{α, β}`-alternating paths
  sharing an edge either coincide or are reverses of each other.
* Bipartite alternating-path parity (`end_ne_of_isBipartite`, Algorithm 1 Line 119): in a
  bipartite graph, the maximal `{α, β}`-alternating path starting at `u` for an edge `(u, v)`
  with `α ∈ miss_χ(u)` and `β ∈ miss_χ(v)` cannot end at `v`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

private theorem walkVertices_head_last {G : EdgeGraph V E} {P : List E} {vs : List V} {x y : V}
    (hw : G.WalkVertices P vs) (hhead : vs.head? = some x) (hlast : vs.getLast? = some y) :
    vs[0]'(by rw [hw.1]; omega) = x ∧ vs[P.length]'(by rw [hw.1]; omega) = y := by
  have hvl := hw.1
  have hvs_ne : vs ≠ [] := by intro h; simp [h] at hhead
  constructor
  · cases vs with
    | nil => contradiction
    | cons a t => simpa using hhead
  · have hgl := List.getLast?_eq_some_getLast hvs_ne
    rw [hlast] at hgl
    have h1 := Option.some.inj hgl.symm
    rw [List.getLast_eq_getElem] at h1
    convert h1 using 2; omega

private theorem altColors_internal_incident {G : EdgeGraph V E} {χ : E → Option ℕ} {c₁ c₂ : ℕ}
    {P : List E} {vs : List V} (hw : G.WalkVertices P vs) (halt : AltColors χ c₁ c₂ P)
    {j : ℕ} (hj0 : 0 < j) (hjlt : j < P.length) :
    (∃ e ∈ P, e ∈ G.edges ∧ vs[j]'(by rw [hw.1]; omega) ∈ G.ends e ∧ χ e = some c₁) ∧
    (∃ e ∈ P, e ∈ G.edges ∧ vs[j]'(by rw [hw.1]; omega) ∈ G.ends e ∧ χ e = some c₂) := by
  have hvl := hw.1
  have hp1 := hw.2 (j - 1) (by omega)
  have hp2 := hw.2 j hjlt
  have hmem1 : vs[j]'(by omega) ∈ G.ends P[j - 1] := by
    rw [hp1.2]
    have hidx : j - 1 + 1 = j := by omega
    simp only [hidx]
    exact Sym2.mem_mk_right _ _
  have hmem2 : vs[j]'(by omega) ∈ G.ends P[j] := by
    rw [hp2.2]
    exact Sym2.mem_mk_left _ _
  have hc1 := halt (j - 1) (by omega)
  have hc2 := halt j hjlt
  by_cases hpar : j % 2 = 0
  · have hpar' : (j - 1) % 2 = 1 := by omega
    simp only [hpar'] at hc1
    simp only [hpar, ↓reduceIte] at hc2
    exact ⟨⟨P[j], List.getElem_mem hjlt, hp2.1, hmem2, hc2⟩,
           ⟨P[j - 1], List.getElem_mem (by omega), hp1.1, hmem1, by simpa using hc1⟩⟩
  · have hpar' : (j - 1) % 2 = 0 := by omega
    simp only [hpar', ↓reduceIte] at hc1
    simp only [hpar, ↓reduceIte] at hc2
    exact ⟨⟨P[j - 1], List.getElem_mem (by omega), hp1.1, hmem1, hc1⟩,
           ⟨P[j], List.getElem_mem hjlt, hp2.1, hmem2, hc2⟩⟩

/-- Key incidence characterization for a maximal `{α, β}`-alternating path `P` with vertex sequence
`vs`: an `{α, β}`-colored edge `e ∈ G.edges` incident to a vertex `v` lies in `P` if and only if
`v ∈ vs`. -/
theorem IsMaxAltPathFrom.mem_iff_mem_walkVertices [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {α β : ℕ} {x y : V} {P : List E}
    {vs : List V} (hP : G.IsMaxAltPathFrom κ χ α β x y P)
    (hw : G.WalkVertices P vs) (hhead : vs.head? = some x) (hlast : vs.getLast? = some y)
    {e : E} (he : e ∈ G.edges) {v : V} (hv : v ∈ G.ends e) {c : ℕ}
    (hc : χ e = some c) (hcab : c = α ∨ c = β) :
    e ∈ P ↔ v ∈ vs := by
  have hvl := hw.1
  constructor
  · intro heP
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heP
    have hend := (hw.2 i hi).2
    rw [hend, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl <;> exact List.getElem_mem _
  · intro hv_mem
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_mem
    by_cases hnil : P = []
    · subst hnil
      have hmiss := hP.2.1 rfl
      have hj0 : j = 0 := by simp at hvl; omega
      subst hj0
      have hvx : vs[0]'(by omega) = x := (walkVertices_head_last hw hhead hlast).1
      rw [hvx] at hv
      rcases hcab with rfl | rfl
      · exact absurd hc ((mem_miss.mp hmiss.1).2 e he hv)
      · exact absurd hc ((mem_miss.mp hmiss.2).2 e he hv)
    · have hpos : 0 < P.length := List.length_pos_iff.mpr hnil
      by_cases hj0 : j = 0
      · subst hj0
        have hvx : vs[0]'(by omega) = x := (walkVertices_head_last hw hhead hlast).1
        rw [hvx] at hv
        have he0 := hw.2 0 hpos
        have hx0 : x ∈ G.ends P[0] := by rw [he0.2, hvx]; exact Sym2.mem_mk_left _ _
        rcases (hP.2.2 hnil).1 with hα | hβ
        · obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hα hnil
          have hcb : c = β := hcab.resolve_left (fun h => (mem_miss.mp hα).2 e he hv (h ▸ hc))
          have hP0 : χ P[0] = some β := by simpa using halt 0 hpos
          have heq : e = P[0] := hχ.eq_of_mem_ends_color he he0.1 hv hx0 (hcb ▸ hc) hP0
          rw [heq]; exact List.getElem_mem hpos
        · obtain ⟨halt, _⟩ := hP.symm.first_altColors_of_miss hβ hnil
          have hca : c = α := hcab.resolve_right (fun h => (mem_miss.mp hβ).2 e he hv (h ▸ hc))
          have hP0 : χ P[0] = some α := by simpa using halt 0 hpos
          have heq : e = P[0] := hχ.eq_of_mem_ends_color he he0.1 hv hx0 (hca ▸ hc) hP0
          rw [heq]; exact List.getElem_mem hpos
      · by_cases hjlast : j = P.length
        · subst hjlast
          have hvy : vs[P.length]'(by omega) = y := (walkVertices_head_last hw hhead hlast).2
          rw [hvy] at hv
          have hrev := hP.reverse
          have hrev_ne : P.reverse ≠ [] := by simp [hnil]
          have hw_rev := hw.reverse
          have hpos_rev : 0 < P.reverse.length := by simpa using hpos
          have he0 := hw_rev.2 0 hpos_rev
          have hy_rev0 : vs.reverse[0]'(by simp [hvl]) = y := by
            rw [List.getElem_reverse]
            convert hvy using 2; omega
          have hy0 : y ∈ G.ends P.reverse[0] := by
            rw [he0.2, hy_rev0]; exact Sym2.mem_mk_left _ _
          have he_mem_rev : e ∈ P.reverse := by
            rcases (hrev.2.2 hrev_ne).1 with hα | hβ
            · obtain ⟨halt, _⟩ := hrev.first_altColors_of_miss hα hrev_ne
              have hcb : c = β := hcab.resolve_left (fun h => (mem_miss.mp hα).2 e he hv (h ▸ hc))
              have hP0 : χ P.reverse[0] = some β := by simpa using halt 0 hpos_rev
              have heq : e = P.reverse[0] :=
                hχ.eq_of_mem_ends_color he he0.1 hv hy0 (hcb ▸ hc) hP0
              rw [heq]; exact List.getElem_mem hpos_rev
            · obtain ⟨halt, _⟩ := hrev.symm.first_altColors_of_miss hβ hrev_ne
              have hca : c = α := hcab.resolve_right (fun h => (mem_miss.mp hβ).2 e he hv (h ▸ hc))
              have hP0 : χ P.reverse[0] = some α := by simpa using halt 0 hpos_rev
              have heq : e = P.reverse[0] :=
                hχ.eq_of_mem_ends_color he he0.1 hv hy0 (hca ▸ hc) hP0
              rw [heq]; exact List.getElem_mem hpos_rev
          exact List.mem_reverse.mp he_mem_rev
        · have hj_pos : 0 < j := by omega
          have hj_lt : j < P.length := by omega
          have hboth : (∃ f ∈ P, f ∈ G.edges ∧ vs[j]'(by omega) ∈ G.ends f ∧ χ f = some α) ∧
                       (∃ f ∈ P, f ∈ G.edges ∧ vs[j]'(by omega) ∈ G.ends f ∧ χ f = some β) := by
            rcases hP.1.2 with halt | halt
            · exact altColors_internal_incident hw halt hj_pos hj_lt
            · exact (altColors_internal_incident hw halt hj_pos hj_lt).symm
          rcases hcab with rfl | rfl
          · obtain ⟨f, hfP, hfE, hfv, hfc⟩ := hboth.1
            have heq : e = f := hχ.eq_of_mem_ends_color he hfE hv hfv hc hfc
            rw [heq]; exact hfP
          · obtain ⟨f, hfP, hfE, hfv, hfc⟩ := hboth.2
            have heq : e = f := hχ.eq_of_mem_ends_color he hfE hv hfv hc hfc
            rw [heq]; exact hfP

/-- Flipping a path with colors `{a₁, b₁}` disjoint from `{a₂, b₂}` preserves maximal
`{a₂, b₂}`-alternating paths. -/
theorem IsMaxAltPathFrom.of_flipPath_disjoint_colors [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {a₁ b₁ a₂ b₂ : ℕ}
    (ha2_1 : a₂ ≠ a₁) (ha2_2 : a₂ ≠ b₁) (hb2_1 : b₂ ≠ a₁) (hb2_2 : b₂ ≠ b₁)
    (Q : List E) {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ a₂ b₂ x y P) :
    G.IsMaxAltPathFrom κ (flipPath χ a₁ b₁ Q) a₂ b₂ x y P := by
  have halt : ∀ {c₁ c₂ : ℕ}, (c₁ = a₂ ∧ c₂ = b₂ ∨ c₁ = b₂ ∧ c₂ = a₂) →
      AltColors χ c₁ c₂ P → AltColors (flipPath χ a₁ b₁ Q) c₁ c₂ P := by
    intro c₁ c₂ hc h i hi
    have hci := h i hi
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at hci ⊢
    · exact (flipPath_eq_some_iff_of_ne χ ha2_1 ha2_2 Q P[i]).mpr hci
    · exact (flipPath_eq_some_iff_of_ne χ hb2_1 hb2_2 Q P[i]).mpr hci
    · exact (flipPath_eq_some_iff_of_ne χ hb2_1 hb2_2 Q P[i]).mpr hci
    · exact (flipPath_eq_some_iff_of_ne χ ha2_1 ha2_2 Q P[i]).mpr hci
  refine ⟨⟨hP.1.1, hP.1.2.elim (fun h => Or.inl (halt (Or.inl ⟨rfl, rfl⟩) h))
      (fun h => Or.inr (halt (Or.inr ⟨rfl, rfl⟩) h))⟩, ?_, ?_⟩
  · intro hnil
    have h := hP.2.1 hnil
    exact ⟨(mem_miss_flipPath_of_ne ha2_1 ha2_2 Q x).mpr h.1,
           (mem_miss_flipPath_of_ne hb2_1 hb2_2 Q x).mpr h.2⟩
  · intro hne
    have h := hP.2.2 hne
    exact ⟨h.1.imp (mem_miss_flipPath_of_ne ha2_1 ha2_2 Q x).mpr
                   (mem_miss_flipPath_of_ne hb2_1 hb2_2 Q x).mpr,
           h.2.imp (mem_miss_flipPath_of_ne ha2_1 ha2_2 Q y).mpr
                   (mem_miss_flipPath_of_ne hb2_1 hb2_2 Q y).mpr⟩

/-! ### Edge counts and length bounds for alternating paths -/

private theorem card_even_lt (n : ℕ) :
    ((Finset.range n).filter fun i => i % 2 = 0).card = (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]; omega
    · rw [ih]; omega

private theorem card_odd_lt (n : ℕ) :
    ((Finset.range n).filter fun i => i % 2 ≠ 0).card = n / 2 := by
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range n) (p := fun i => i % 2 = 0)
  rw [card_even_lt, Finset.card_range] at h
  simp only [ne_eq]
  omega

/-- For a maximal `{c_x, γ}`-alternating path `P` starting at `x` with `c_x ∈ miss_χ(x)`,
the number of `γ`-colored edges in `P` is `(P.length + 1) / 2` and the number of `c_x`-colored
edges is `P.length / 2`. -/
theorem IsMaxAltPathFrom.card_path_color [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c_x γ : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c_x γ x y P) (hcx : c_x ∈ G.miss κ χ x) :
    (P.toFinset.filter fun e => χ e = some γ).card = (P.length + 1) / 2 ∧
    (P.toFinset.filter fun e => χ e = some c_x).card = P.length / 2 := by
  by_cases hnil : P = []
  · subst hnil; simp
  · have hne : c_x ≠ γ := hP.ne_colors_of_ne_nil hnil
    obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hcx hnil
    have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
    constructor
    · rw [← card_even_lt P.length]
      symm
      refine Finset.card_bij
        (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
      · intro i hi
        have hif := Finset.mem_filter.mp hi
        have hilt := Finset.mem_range.mp hif.1
        rw [Finset.mem_filter, List.mem_toFinset]
        refine ⟨List.getElem_mem hilt, ?_⟩
        simpa [hif.2] using halt i hilt
      · intro i hi j hj heq
        have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq)
      · intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
        have hci := halt i hi
        rw [he.2] at hci
        by_contra hodd
        simp only [hodd, ↓reduceIte, Option.some.injEq] at hci
        exact hne hci.symm
    · rw [← card_odd_lt P.length]
      symm
      refine Finset.card_bij
        (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1)) ?_ ?_ ?_
      · intro i hi
        have hif := Finset.mem_filter.mp hi
        have hilt := Finset.mem_range.mp hif.1
        rw [Finset.mem_filter, List.mem_toFinset]
        refine ⟨List.getElem_mem hilt, ?_⟩
        simpa [hif.2] using halt i hilt
      · intro i hi j hj heq
        have hi' := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hj' := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) heq)
      · intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
        have hci := halt i hi
        rw [he.2] at hci
        intro heven
        simp only [heven, ↓reduceIte, Option.some.injEq] at hci
        exact hne hci

/-- Flipping a maximal `{c_x, γ}`-alternating path starting at `x` with `c_x ∈ miss_χ(x)` does not
increase the number of `γ`-colored edges in `G`. -/
theorem IsMaxAltPathFrom.colorCount_flipPath_le [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c_x γ : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c_x γ x y P) (hcx : c_x ∈ G.miss κ χ x) :
    G.colorCount (flipPath χ c_x γ P) γ ≤ G.colorCount χ γ := by
  by_cases hnil : P = []
  · subst hnil; simp [flipPath_nil]
  · have hsplit_old : G.colorClass χ γ =
        (G.edges.filter fun e => e ∉ P ∧ χ e = some γ) ∪
        (P.toFinset.filter fun e => χ e = some γ) := by
      ext e
      simp only [mem_colorClass, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      by_cases heP : e ∈ P
      · exact ⟨fun h => Or.inr ⟨heP, h.2⟩, fun h => by
          rcases h with ⟨_, hnot, _⟩ | ⟨_, hcol⟩
          · exact absurd heP hnot
          · exact ⟨hP.1.1.edges_mem heP, hcol⟩⟩
      · exact ⟨fun h => Or.inl ⟨h.1, heP, h.2⟩, fun h => by
          rcases h with ⟨heE, _, hcol⟩ | ⟨heP', _⟩
          · exact ⟨heE, hcol⟩
          · exact absurd heP' heP⟩
    have hsplit_new : G.colorClass (flipPath χ c_x γ P) γ =
        (G.edges.filter fun e => e ∉ P ∧ χ e = some γ) ∪
        (P.toFinset.filter fun e => χ e = some c_x) := by
      ext e
      simp only [mem_colorClass, Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      by_cases heP : e ∈ P
      · rw [flipPath_of_mem χ c_x γ heP, swapColor_eq_some_iff, swapColor_some_right]
        exact ⟨fun h => Or.inr ⟨heP, h.2⟩, fun h => by
          rcases h with ⟨_, hnot, _⟩ | ⟨_, hcol⟩
          · exact absurd heP hnot
          · exact ⟨hP.1.1.edges_mem heP, hcol⟩⟩
      · rw [flipPath_of_not_mem χ c_x γ heP]
        exact ⟨fun h => Or.inl ⟨h.1, heP, h.2⟩, fun h => by
          rcases h with ⟨heE, _, hcol⟩ | ⟨heP', _⟩
          · exact ⟨heE, hcol⟩
          · exact absurd heP' heP⟩
    have hdisj_old : Disjoint (G.edges.filter fun e => e ∉ P ∧ χ e = some γ)
        (P.toFinset.filter fun e => χ e = some γ) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2.1 (List.mem_toFinset.mp h2.1)
    have hdisj_new : Disjoint (G.edges.filter fun e => e ∉ P ∧ χ e = some γ)
        (P.toFinset.filter fun e => χ e = some c_x) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      rw [Finset.mem_filter] at h1 h2
      exact h1.2.1 (List.mem_toFinset.mp h2.1)
    have hcards := hP.card_path_color hcx
    rw [colorCount, colorCount, hsplit_old, hsplit_new,
      Finset.card_union_of_disjoint hdisj_old, Finset.card_union_of_disjoint hdisj_new,
      hcards.1, hcards.2]
    omega

/-- The length of a maximal `{c_x, γ}`-alternating path starting at `x` with `c_x ∈ miss_χ(x)` is
at most twice the number of `γ`-colored edges in `G`. -/
theorem IsMaxAltPathFrom.length_le_two_mul_colorCount [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c_x γ : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c_x γ x y P) (hcx : c_x ∈ G.miss κ χ x) :
    P.length ≤ 2 * G.colorCount χ γ := by
  have hsub : P.toFinset.filter (fun e => χ e = some γ) ⊆ G.colorClass χ γ := by
    intro e he
    rw [Finset.mem_filter, List.mem_toFinset] at he
    exact mem_colorClass.mpr ⟨hP.1.1.edges_mem he.1, he.2⟩
  have hle : (P.toFinset.filter fun e => χ e = some γ).card ≤ G.colorCount χ γ :=
    Finset.card_le_card hsub
  have hcard := (hP.card_path_color hcx).1
  omega

/-- **Unique maximal-path overlap**: two maximal `{α, β}`-alternating paths that share an edge
either coincide or are reverses of each other. -/
theorem IsMaxAltPathFrom.eq_or_reverse_of_mem [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {α β : ℕ}
    {x₁ y₁ x₂ y₂ : V} {P₁ P₂ : List E}
    (h₁ : G.IsMaxAltPathFrom κ χ α β x₁ y₁ P₁) (h₂ : G.IsMaxAltPathFrom κ χ α β x₂ y₂ P₂)
    {e : E} (he₁ : e ∈ P₁) (he₂ : e ∈ P₂) :
    (x₂ = x₁ ∧ P₂ = P₁) ∨ (x₂ = y₁ ∧ P₂ = P₁.reverse) := by
  obtain ⟨vs₁, hw₁, hh₁, hl₁, _⟩ := h₁.1.1
  obtain ⟨vs₂, hw₂, hh₂, hl₂, _⟩ := h₂.1.1
  have hvl₁ := hw₁.1
  have hvl₂ := hw₂.1
  have h2ne : P₂ ≠ [] := fun h => by simp [h] at he₂
  have hcol₂ : ∀ (i : ℕ) (hi : i < P₂.length), χ P₂[i] = some α ∨ χ P₂[i] = some β := by
    intro i hi
    rcases h₂.1.2 with halt | halt
    · have h := halt i hi; split_ifs at h
      · exact Or.inl h
      · exact Or.inr h
    · have h := halt i hi; split_ifs at h
      · exact Or.inr h
      · exact Or.inl h
  have hback : ∀ (k : ℕ) (hk : k < P₂.length),
      vs₂[k + 1]'(by omega) ∈ vs₁ → vs₂[k]'(by omega) ∈ vs₁ := by
    intro k hk hmem
    have hek := hw₂.2 k hk
    have hv_end : vs₂[k + 1]'(by omega) ∈ G.ends P₂[k] := by
      rw [hek.2]; exact Sym2.mem_mk_right _ _
    have hP1 : P₂[k] ∈ P₁ := by
      rcases hcol₂ k hk with hc | hc
      · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hek.1 hv_end hc (Or.inl rfl)).mpr hmem
      · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hek.1 hv_end hc (Or.inr rfl)).mpr hmem
    have hv_start : vs₂[k]'(by omega) ∈ G.ends P₂[k] := by
      rw [hek.2]; exact Sym2.mem_mk_left _ _
    rcases hcol₂ k hk with hc | hc
    · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hek.1 hv_start hc (Or.inl rfl)).mp hP1
    · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hek.1 hv_start hc (Or.inr rfl)).mp hP1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he₂
  have hv_i : vs₂[i]'(by omega) ∈ vs₁ := by
    have hei := hw₂.2 i hi
    have hvi : vs₂[i]'(by omega) ∈ G.ends P₂[i] := by rw [hei.2]; exact Sym2.mem_mk_left _ _
    rcases hcol₂ i hi with hc | hc
    · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hei.1 hvi hc (Or.inl rfl)).mp he₁
    · exact (h₁.mem_iff_mem_walkVertices hχ hw₁ hh₁ hl₁ hei.1 hvi hc (Or.inr rfl)).mp he₁
  have hx₂_mem : x₂ ∈ vs₁ := by
    have hdown : ∀ (d k : ℕ) (hk : k + d = i), vs₂[k]'(by omega) ∈ vs₁ := by
      intro d
      induction d with
      | zero =>
        intro k hk
        have hki : k = i := by omega
        subst hki; exact hv_i
      | succ d ih =>
        intro k hk
        exact hback k (by omega) (ih (k + 1) (by omega))
    have h0 := (walkVertices_head_last hw₂ hh₂ hl₂).1
    rw [← h0]
    exact hdown i 0 (by omega)
  obtain ⟨j, hj, hvj⟩ := List.getElem_of_mem hx₂_mem
  have hhl₁ := walkVertices_head_last hw₁ hh₁ hl₁
  by_cases hj0 : j = 0
  · subst hj0
    have hxeq : x₂ = x₁ := hvj.symm.trans hhl₁.1
    subst hxeq
    exact Or.inl ⟨rfl, (IsMaxAltPathFrom.unique hχ h₂ h₁).1⟩
  · by_cases hjlast : j = P₁.length
    · subst hjlast
      have hxeq : x₂ = y₁ := hvj.symm.trans hhl₁.2
      subst hxeq
      exact Or.inr ⟨rfl, (IsMaxAltPathFrom.unique hχ h₂ h₁.reverse).1⟩
    · have hj_pos : 0 < j := by omega
      have hj_lt : j < P₁.length := by omega
      have hboth : (∃ f ∈ P₁, f ∈ G.edges ∧ x₂ ∈ G.ends f ∧ χ f = some α) ∧
                   (∃ f ∈ P₁, f ∈ G.edges ∧ x₂ ∈ G.ends f ∧ χ f = some β) := by
        rw [← hvj]
        rcases h₁.1.2 with halt | halt
        · exact altColors_internal_incident hw₁ halt hj_pos hj_lt
        · exact (altColors_internal_incident hw₁ halt hj_pos hj_lt).symm
      exfalso
      rcases (h₂.2.2 h2ne).1 with hα | hβ
      · obtain ⟨f, _, hfE, hfx, hfc⟩ := hboth.1
        exact not_mem_miss_of_color hfE hfx hfc hα
      · obtain ⟨f, _, hfE, hfx, hfc⟩ := hboth.2
        exact not_mem_miss_of_color hfE hfx hfc hβ

/-! ### Bipartite parity lemma (Algorithm 1, Line 119) -/

private theorem fin2_eq_of_ne_ne : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a = c := by decide

/-- **Bipartite alternating-path parity** (Algorithm 1, Line 119 and Lemma 3.7): in a bipartite
graph `G`, if `e ∈ G.edges` has endpoints `{u, v}` with `α ∈ miss_χ(u)` and `β ∈ miss_χ(v)`, then
the maximal `{α, β}`-alternating path `P` starting at `u` cannot end at `v`. -/
theorem IsMaxAltPathFrom.end_ne_of_isBipartite [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hbip : G.toSimpleGraph.IsBipartite)
    {e : E} (he : e ∈ G.edges) {u v z : V} (hends : G.ends e = s(u, v))
    {α β : ℕ} {P : List E} (hP : G.IsMaxAltPathFrom κ χ α β u z P)
    (hα : α ∈ G.miss κ χ u) (hβ : β ∈ G.miss κ χ v) :
    z ≠ v := by
  intro hzv
  rw [hzv] at hP
  have huv : u ≠ v := G.ne_of_ends_eq he hends
  have hPne : P ≠ [] := by
    intro hnil; subst hnil
    exact huv hP.1.1.eq_of_nil
  obtain ⟨vs, hw, hhead, hlast, _⟩ := hP.1.1
  have hvl := hw.1
  obtain ⟨col⟩ := hbip
  have hpar : ∀ (i : ℕ) (hi : i < vs.length),
      (i % 2 = 0 → col vs[i] = col u) ∧ (i % 2 = 1 → col vs[i] ≠ col u) := by
    intro i
    induction i with
    | zero =>
      intro h0
      have h0u := (walkVertices_head_last hw hhead hlast).1
      exact ⟨fun _ => by rw [h0u], fun h => by omega⟩
    | succ k ih =>
      intro hk1
      have hkp : k < P.length := by omega
      have hkv : k < vs.length := by omega
      have ihk := ih hkv
      have hek := hw.2 k hkp
      have hadj : G.toSimpleGraph.Adj (vs[k]'hkv) (vs[k + 1]'hk1) := ⟨P[k], hek.1, hek.2⟩
      have hne_step : col (vs[k]'hkv) ≠ col (vs[k + 1]'hk1) := col.valid hadj
      constructor
      · intro heven
        have hkodd : k % 2 = 1 := by omega
        exact (fin2_eq_of_ne_ne (col u) (col (vs[k]'hkv)) (col (vs[k + 1]'hk1))
          (ihk.2 hkodd).symm hne_step).symm
      · intro hodd
        have hkeven : k % 2 = 0 := by omega
        rw [ihk.1 hkeven] at hne_step
        exact hne_step.symm
  have hadj_uv : G.toSimpleGraph.Adj u v := ⟨e, he, hends⟩
  have hcol_uv : col u ≠ col v := col.valid hadj_uv
  have hlast_v : vs[P.length]'(by omega) = v := (walkVertices_head_last hw hhead hlast).2
  have hPlen_odd : P.length % 2 = 1 := by
    by_contra hnot
    have heven : P.length % 2 = 0 := by omega
    have hvu := (hpar P.length (by omega)).1 heven
    rw [hlast_v] at hvu
    exact hcol_uv hvu.symm
  obtain ⟨halt, _⟩ := hP.first_altColors_of_miss hα hPne
  have hpos : 0 < P.length := List.length_pos_iff.mpr hPne
  have hlast_idx_even : (P.length - 1) % 2 = 0 := by omega
  have hcol_last : χ P[P.length - 1] = some β := by
    have h := halt (P.length - 1) (by omega)
    simpa [hlast_idx_even] using h
  have he_last := hw.2 (P.length - 1) (by omega)
  have hv_last : v ∈ G.ends P[P.length - 1] := by
    rw [he_last.2]
    have hidx : P.length - 1 + 1 = P.length := by omega
    simp only [hidx, hlast_v]
    exact Sym2.mem_mk_right _ _
  exact not_mem_miss_of_color he_last.1 hv_last hcol_last hβ

end EdgeGraph

end Vizing
