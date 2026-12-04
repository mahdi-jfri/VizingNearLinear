module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.PathLemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Alternating-path counting for `Prime-U-Fans` (Claims 8.4 and 8.6)

This file formalizes the alternating-path counting arguments of Section 8.1 (`color-ufans.tex`,
lines 108–143) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `maxAltPathsOfPair`: the finite set of edge sets of all non-empty maximal `{c, c'}`-alternating
  paths in `χ`, proved to be pairwise edge-disjoint (`maxAltPathsOfPair_pairwiseDisjoint`).
* **`claim_8_4_kappa`** and **`claim_8_4`** (corrected Claim 8.4) and
  **`claim_8_4_two_colors_kappa`** / **`claim_8_4_two_colors`**: for any palette size `κ` and any
  color `c ∈ [κ]`, the total length of all non-empty maximal `{c, c'}`-alternating paths (indexed
  by `c' ∈ [κ] \ {c}`) is at most `(κ - 1) · m_c + 3 · (m - m_c)`. For two colors `α, β ∈ [κ]`
  with `κ · (m_α + m_β) ≤ 2 m` (Claim 8.1), `κ` cancels completely and the combined total length
  is at most `8 m` (for both simple graphs at `κ = Δ + 1` and loopless multigraphs at `κ = Δ + μ`).
* `primeUFanCost`: the cost `|P_u| + |P_v| + |P_w|` of a u-fan `f` in Algorithm 7.
* **`claim_8_6`** (Claim 8.6): every non-empty colored maximal `{α, ·}`- or `{β, ·}`-alternating
  path `(c, c', S)` is produced by at most `2` pairs `(f, i) ∈ U × Fin 3` (and hence by at most `2`
  u-fans in `U`).
* **`sum_primeUFanCost_le_kappa`** and **`sum_primeUFanCost_le`**:
  `∑ f ∈ U, primeUFanCost G κ χ α β f ≤ 16 * m`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Canonical edge sets of non-empty maximal `{c, c'}`-alternating paths -/

/-- The finite set of edge sets of all non-empty maximal `{c, c'}`-alternating paths in `χ`. -/
noncomputable def maxAltPathsOfPair [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (c c' : ℕ) : Finset (Finset E) :=
  ((Finset.univ.filter fun x : V => c ∈ G.miss κ χ x ∨ c' ∈ G.miss κ χ x).image
    fun x => (G.maxAltPath κ χ c c' x).toFinset).filter Finset.Nonempty

/-- Two maximal `{c, c'}`-alternating paths that share an edge must be equal or reverses of each
other. -/
theorem IsMaxAltPathFrom.eq_or_reverse_of_share_edge [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {c c' : ℕ} {x₁ y₁ x₂ y₂ : V} {P₁ P₂ : List E}
    (hP₁ : G.IsMaxAltPathFrom κ χ c c' x₁ y₁ P₁)
    (hP₂ : G.IsMaxAltPathFrom κ χ c c' x₂ y₂ P₂)
    {e : E} (he₁ : e ∈ P₁) (he₂ : e ∈ P₂) :
    (x₂ = x₁ ∧ y₂ = y₁ ∧ P₂ = P₁) ∨ (x₂ = y₁ ∧ y₂ = x₁ ∧ P₂ = P₁.reverse) := by
  by_cases h1 : x₂ = x₁
  · subst h1
    obtain ⟨hPeq, hyeq⟩ := IsMaxAltPathFrom.unique hχ hP₂ hP₁
    exact Or.inl ⟨rfl, hyeq, hPeq⟩
  · by_cases h2 : x₂ = y₁
    · subst h2
      obtain ⟨hPeq, hyeq⟩ := IsMaxAltPathFrom.unique hχ hP₂ hP₁.reverse
      exact Or.inr ⟨rfl, hyeq, hPeq⟩
    · exact absurd he₂ ((hP₁.disjoint_of_ne_endpoints hχ hP₂ h1 h2).2.1 e he₁)

/-- Every `S ∈ maxAltPathsOfPair G κ χ c c'` comes from a non-empty maximal `{c, c'}`-alternating
path `P` with `P.toFinset = S` and `S.card = P.length`. -/
theorem mem_maxAltPathsOfPair_iff [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {c c' : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hc' : c' ∈ Finset.Icc 1 κ) {S : Finset E} :
    S ∈ G.maxAltPathsOfPair κ χ c c' ↔
      ∃ x y P, G.IsMaxAltPathFrom κ χ c c' x y P ∧ P ≠ [] ∧ P.toFinset = S := by
  unfold maxAltPathsOfPair
  simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hne⟩
    have hP := maxAltPath_spec hχ hc hc' hx
    refine ⟨x, G.maxAltPathEnd κ χ c c' x, G.maxAltPath κ χ c c' x, hP, ?_, rfl⟩
    intro hnil
    rw [hnil] at hne
    simp at hne
  · rintro ⟨x, y, P, hP, hne, rfl⟩
    have hx : c ∈ G.miss κ χ x ∨ c' ∈ G.miss κ χ x := (hP.2.2 hne).1
    have hEq := (maxAltPath_eq_of_isMaxAltPathFrom hχ hP).1
    refine ⟨⟨x, hx, by rw [hEq]⟩, ?_⟩
    obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil P hne
    exact ⟨e, List.mem_toFinset.mpr he⟩

/-- Distinct elements of `maxAltPathsOfPair G κ χ c c'` are pairwise edge-disjoint. -/
theorem maxAltPathsOfPair_pairwiseDisjoint [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {c c' : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hc' : c' ∈ Finset.Icc 1 κ) :
    ((G.maxAltPathsOfPair κ χ c c') : Set (Finset E)).PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro e he₁ he₂
  obtain ⟨x₁, y₁, P₁, hP₁, _, rfl⟩ := (mem_maxAltPathsOfPair_iff hχ hc hc').mp hS₁
  obtain ⟨x₂, y₂, P₂, hP₂, _, rfl⟩ := (mem_maxAltPathsOfPair_iff hχ hc hc').mp hS₂
  have h1 : e ∈ P₁ := List.mem_toFinset.mp he₁
  have h2 : e ∈ P₂ := List.mem_toFinset.mp he₂
  rcases hP₁.eq_or_reverse_of_share_edge hχ hP₂ h1 h2 with ⟨_, _, hPeq⟩ | ⟨_, _, hPeq⟩
  · exact hne (by rw [hPeq])
  · exact hne (by rw [hPeq, List.toFinset_reverse])

/-- Even indices in `Finset.range n` outnumber odd indices by at most `1`. -/
private theorem card_even_le_odd_succ (n : ℕ) :
    ((Finset.range n).filter fun i => i % 2 = 0).card ≤
      ((Finset.range n).filter fun i => i % 2 = 1).card + 1 := by
  have hsub : ((Finset.range n).filter fun i => i % 2 = 0) ⊆
      insert 0 (((Finset.range n).filter fun i => i % 2 = 0 ∧ 0 < i)) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_range] at hi
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    by_cases h0 : i = 0
    · exact Or.inl h0
    · exact Or.inr ⟨hi.1, hi.2, by omega⟩
  have hinj : ((Finset.range n).filter fun i => i % 2 = 0 ∧ 0 < i).card ≤
      ((Finset.range n).filter fun i => i % 2 = 1).card := by
    refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i hi j hj heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
      dsimp only at heq
      omega
  calc ((Finset.range n).filter fun i => i % 2 = 0).card
      ≤ (insert 0 ((Finset.range n).filter fun i => i % 2 = 0 ∧ 0 < i)).card :=
        Finset.card_le_card hsub
    _ ≤ ((Finset.range n).filter fun i => i % 2 = 0 ∧ 0 < i).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ((Finset.range n).filter fun i => i % 2 = 1).card + 1 := Nat.add_le_add_right hinj 1

/-- In any non-empty maximal `{c, c'}`-alternating path `P`, the number of `c`-edges exceeds the
number of `c'`-edges by at most `1`, and every edge of `P` has color `c` or `c'`. -/
private theorem altPath_color_counts [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {c c' : ℕ} {x y : V} {P : List E}
    (hP : G.IsMaxAltPathFrom κ χ c c' x y P) (hne : P ≠ []) :
    let S := P.toFinset
    let a := (S.filter fun e => χ e = some c).card
    let b := (S.filter fun e => χ e = some c').card
    S.card = a + b ∧ a ≤ b + 1 ∧
    (S.filter fun e => χ e = some c) ⊆ G.colorClass χ c ∧
    (S.filter fun e => χ e = some c') ⊆ G.colorClass χ c' := by
  have hne_cc' : c ≠ c' := hP.ne_colors_of_ne_nil hne
  have hsub_c : (P.toFinset.filter fun e => χ e = some c) ⊆ G.colorClass χ c := by
    intro e he
    rw [Finset.mem_filter, List.mem_toFinset] at he
    exact mem_colorClass.mpr ⟨hP.1.1.edges_mem he.1, he.2⟩
  have hsub_c' : (P.toFinset.filter fun e => χ e = some c') ⊆ G.colorClass χ c' := by
    intro e he
    rw [Finset.mem_filter, List.mem_toFinset] at he
    exact mem_colorClass.mpr ⟨hP.1.1.edges_mem he.1, he.2⟩
  have hmem_col : ∀ e ∈ P, χ e = some c ∨ χ e = some c' := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    rcases hP.1.2 with ha | hb
    · have h := ha i hi; split_ifs at h <;> [exact Or.inl h; exact Or.inr h]
    · have h := hb i hi; split_ifs at h <;> [exact Or.inr h; exact Or.inl h]
  have hcard_sum : P.toFinset.card =
      (P.toFinset.filter fun e => χ e = some c).card +
      (P.toFinset.filter fun e => χ e = some c').card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext e
      simp only [Finset.mem_union, Finset.mem_filter, List.mem_toFinset]
      constructor
      · intro he; rcases hmem_col e he with h | h <;> [exact Or.inl ⟨he, h⟩; exact Or.inr ⟨he, h⟩]
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
    · rw [Finset.disjoint_left]
      intro e he₁ he₂
      rw [Finset.mem_filter] at he₁ he₂
      exact hne_cc' (Option.some.inj (he₁.2.symm.trans he₂.2))
  have hbij : ∀ (c₁ c₂ : ℕ), c₁ ≠ c₂ → AltColors χ c₁ c₂ P →
      (P.toFinset.filter fun e => χ e = some c₁).card =
        ((Finset.range P.length).filter fun i => i % 2 = 0).card ∧
      (P.toFinset.filter fun e => χ e = some c₂).card =
        ((Finset.range P.length).filter fun i => i % 2 = 1).card := by
    intro c₁ c₂ hne12 halt
    constructor
    · symm
      refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        ?_ ?_ ?_
      · intro i hi
        have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hip := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter, List.mem_toFinset]
        exact ⟨List.getElem_mem hir, by simpa [hip] using halt i hir⟩
      · intro i hi j hj heq
        have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hir⟩) (a₂ := ⟨j, hjr⟩) heq)
      · intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
        have hci := halt i hi; rw [he.2] at hci
        by_contra hodd
        simp only [hodd, ↓reduceIte, Option.some.injEq] at hci
        exact hne12 hci
    · symm
      refine Finset.card_bij (fun i hi => P[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
        ?_ ?_ ?_
      · intro i hi
        have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hip := (Finset.mem_filter.mp hi).2
        rw [Finset.mem_filter, List.mem_toFinset]
        have hnot0 : ¬ (i % 2 = 0) := by omega
        exact ⟨List.getElem_mem hir, by simpa [hnot0] using halt i hir⟩
      · intro i hi j hj heq
        have hir := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
        have hjr := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        have hinj := List.nodup_iff_injective_getElem.mp hP.1.1.nodup
        exact congrArg Fin.val (hinj (a₁ := ⟨i, hir⟩) (a₂ := ⟨j, hjr⟩) heq)
      · intro e he
        rw [Finset.mem_filter, List.mem_toFinset] at he
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he.1
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, rfl⟩
        have hci := halt i hi; rw [he.2] at hci
        by_cases hp : i % 2 = 0
        · simp only [hp, ↓reduceIte, Option.some.injEq] at hci
          exact absurd hci.symm hne12
        · omega
  have hab : (P.toFinset.filter fun e => χ e = some c).card ≤
      (P.toFinset.filter fun e => χ e = some c').card + 1 := by
    rcases hP.1.2 with ha | hb
    · obtain ⟨h1, h2⟩ := hbij c c' hne_cc' ha
      rw [h1, h2]; exact card_even_le_odd_succ P.length
    · obtain ⟨h1, h2⟩ := hbij c' c hne_cc'.symm hb
      rw [h1, h2]
      have := card_even_le_odd_succ P.length
      -- Odd indices ≤ even indices + 1 (in fact ≤ even indices)
      have hle : ((Finset.range P.length).filter fun i => i % 2 = 1).card ≤
          ((Finset.range P.length).filter fun i => i % 2 = 0).card := by
        refine Finset.card_le_card_of_injOn (fun i => i - 1) ?_ ?_
        · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
        · intro i hi j hj heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi hj
          dsimp only at heq; omega
      omega
  exact ⟨hcard_sum, hab, hsub_c, hsub_c'⟩

/-! ### Claim 8.4 (Corrected) -/

/-- For a fixed color pair `(c, c')`, the total length of all non-empty maximal `{c, c'}`-alternating
paths is at most `m_c + 3 * m_{c'}`. -/
theorem sum_card_maxAltPathsOfPair_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {c c' : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hc' : c' ∈ Finset.Icc 1 κ) :
    ∑ S ∈ G.maxAltPathsOfPair κ χ c c', S.card ≤
      G.colorCount χ c + 3 * G.colorCount χ c' := by
  let Ps := G.maxAltPathsOfPair κ χ c c'
  have hdisj := maxAltPathsOfPair_pairwiseDisjoint hχ hc hc'
  have hterm : ∀ S ∈ Ps,
      S.card ≤ (S.filter fun e => χ e = some c).card +
        3 * (S.filter fun e => χ e = some c').card := by
    intro S hS
    obtain ⟨x, y, P, hP, hne, rfl⟩ := (mem_maxAltPathsOfPair_iff hχ hc hc').mp hS
    obtain ⟨hsum, hle, _, _⟩ := altPath_color_counts hP hne
    omega
  have hsum_le : ∑ S ∈ Ps, S.card ≤
      ∑ S ∈ Ps, (S.filter fun e => χ e = some c).card +
      3 * ∑ S ∈ Ps, (S.filter fun e => χ e = some c').card := by
    calc ∑ S ∈ Ps, S.card
        ≤ ∑ S ∈ Ps, ((S.filter fun e => χ e = some c).card +
            3 * (S.filter fun e => χ e = some c').card) := Finset.sum_le_sum hterm
      _ = ∑ S ∈ Ps, (S.filter fun e => χ e = some c).card +
          3 * ∑ S ∈ Ps, (S.filter fun e => χ e = some c').card := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hbi_le : ∀ d ∈ ({c, c'} : Finset ℕ),
      ∑ S ∈ Ps, (S.filter fun e => χ e = some d).card ≤ G.colorCount χ d := by
    intro d _
    have hdisj_f : (Ps : Set (Finset E)).PairwiseDisjoint (fun S => S.filter fun e => χ e = some d) := by
      intro S₁ hS₁ S₂ hS₂ hne
      exact Finset.disjoint_filter_filter (hdisj hS₁ hS₂ hne)
    rw [show ∑ S ∈ Ps, (S.filter fun e => χ e = some d).card =
        (Ps.biUnion fun S => S.filter fun e => χ e = some d).card from
      (Finset.card_biUnion hdisj_f).symm]
    refine Finset.card_le_card fun e he => ?_
    obtain ⟨S, hS, hef⟩ := Finset.mem_biUnion.mp he
    obtain ⟨x, y, P, hP, _, rfl⟩ := (mem_maxAltPathsOfPair_iff hχ hc hc').mp hS
    rw [Finset.mem_filter, List.mem_toFinset] at hef
    exact mem_colorClass.mpr ⟨hP.1.1.edges_mem hef.1, hef.2⟩
  have h1 := hbi_le c (by simp)
  have h2 := hbi_le c' (by simp)
  change ∑ S ∈ Ps, S.card ≤ _
  omega

/-- **Claim 8.4 (Corrected, general palette `[κ]`)** (Section 8.1, `claim:total ap bound`;
Appendix A, Lemma A.8):
For any loopless multigraph `G`, any palette size `κ`, and any color `c ∈ [κ]`, the total length of
all non-empty maximal `{c, c'}`-alternating paths in `χ` (summed over all `c' ∈ [κ] \ {c}`) is at
most `(κ - 1) * m_c + 3 * (m - m_c)`. Because `χ` is a proper partial coloring, parallel edges
receive distinct colors, so every `{c, c'}`-component at a vertex missing `c` or `c'` is a simple
path and distinct maximal `{c, c'}`-paths are edge-disjoint as in simple graphs.

Departure from the paper: Claim 8.4 (`color-ufans.tex:108-116`) states an upper bound of `4m` for
an arbitrary color `c ∈ [Δ + 1]`. When paths are indexed by the color pair `(c, c')` (as required
by Claim 8.6), a single `c`-colored edge forms a length-1 maximal `{c, c'}`-path for up to `κ - 1`
choices of `c'`, giving total length up to `(κ - 1) * m_c` (which exceeds `4m`, e.g. on `K_{1,Δ}`
plus `Δ` isolated `c`-edges). The corrected bound `(κ - 1) * m_c + 3 * (m - m_c)` is exact and,
when combined with Claim 8.1 for the two least common colors `α, β ∈ [κ]`, causes `κ` to cancel
completely and recovers the exact `8m` total bound used in Lemma 8.5 (`claim_8_4_two_colors_kappa`).
See `corrections/paper.md`, "Claim 8.4". -/
theorem claim_8_4_kappa [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {c : ℕ} (hc : c ∈ Finset.Icc 1 κ) :
    ∑ c' ∈ (Finset.Icc 1 κ).erase c,
      ∑ S ∈ G.maxAltPathsOfPair κ χ c c', S.card ≤
      (κ - 1) * G.colorCount χ c + 3 * (G.edges.card - G.colorCount χ c) := by
  let rest := (Finset.Icc 1 κ).erase c
  have hrest_card : rest.card = κ - 1 := by
    rw [Finset.card_erase_of_mem hc]; simp
  have hsum_rest : ∑ c' ∈ rest, G.colorCount χ c' ≤ G.edges.card - G.colorCount χ c := by
    have htotal := G.sum_colorCount_le κ χ
    have hsplit : G.colorCount χ c + ∑ c' ∈ rest, G.colorCount χ c' =
        ∑ d ∈ Finset.Icc 1 κ, G.colorCount χ d :=
      Finset.add_sum_erase (Finset.Icc 1 κ) (G.colorCount χ) hc
    omega
  calc ∑ c' ∈ rest, ∑ S ∈ G.maxAltPathsOfPair κ χ c c', S.card
      ≤ ∑ c' ∈ rest, (G.colorCount χ c + 3 * G.colorCount χ c') :=
        Finset.sum_le_sum fun c' hc' =>
          sum_card_maxAltPathsOfPair_le hχ hc (Finset.mem_of_mem_erase hc')
    _ = rest.card * G.colorCount χ c + 3 * ∑ c' ∈ rest, G.colorCount χ c' := by
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.mul_sum]
    _ ≤ (κ - 1) * G.colorCount χ c + 3 * (G.edges.card - G.colorCount χ c) := by
        rw [hrest_card]; omega

/-- **Claim 8.4 (Corrected)** (Section 8.1, `claim:total ap bound`, simple-graph palette `Δ + 1`):
Specialization of `claim_8_4_kappa` to `κ = Δ + 1`.

Departure from the paper: Claim 8.4 (`color-ufans.tex:108-116`) claims an upper bound of `4m` for
any color `c ∈ [Δ + 1]`, which fails when paths are indexed by color pair `(c, c')` (e.g., `K_{1,Δ}`
plus `Δ` isolated `c`-edges gives total length `≥ Δ²`). The corrected bound
`Δ * m_c + 3 * (m - m_c)` is exact and still yields the `8m` combined bound for the two least
common colors `α, β` used in Lemma 8.5. See `corrections/paper.md`, "Claim 8.4". -/
theorem claim_8_4 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring (Δ + 1) χ)
    {c : ℕ} (hc : c ∈ Finset.Icc 1 (Δ + 1)) :
    ∑ c' ∈ (Finset.Icc 1 (Δ + 1)).erase c,
      ∑ S ∈ G.maxAltPathsOfPair (Δ + 1) χ c c', S.card ≤
      Δ * G.colorCount χ c + 3 * (G.edges.card - G.colorCount χ c) := by
  simpa only [Nat.add_sub_cancel] using claim_8_4_kappa hχ hc

/-- Corollary of corrected Claim 8.4 + Claim 8.1 for an arbitrary palette `[κ]`: for two colors
`α, β ∈ [κ]` satisfying `κ * (m_α + m_β) ≤ 2 * m`, the factor `κ - 1 ≤ κ` cancels `κ` completely,
so the combined total length of all non-empty maximal `{α, ·}`- and `{β, ·}`-alternating paths is
at most `8 * m` (matching `color-ufans.tex:142` for both `κ = Δ + 1` and `κ = Δ + μ`). -/
theorem claim_8_4_two_colors_kappa [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    (hsmall : κ * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card) :
    (∑ c' ∈ (Finset.Icc 1 κ).erase α,
      ∑ S ∈ G.maxAltPathsOfPair κ χ α c', S.card) +
    (∑ c' ∈ (Finset.Icc 1 κ).erase β,
      ∑ S ∈ G.maxAltPathsOfPair κ χ β c', S.card) ≤ 8 * G.edges.card := by
  have h1 := claim_8_4_kappa hχ hα
  have h2 := claim_8_4_kappa hχ hβ
  have hmul : (κ - 1) * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card :=
    le_trans (Nat.mul_le_mul_right _ (Nat.sub_le κ 1)) hsmall
  have hmul_add : (κ - 1) * G.colorCount χ α + (κ - 1) * G.colorCount χ β =
      (κ - 1) * (G.colorCount χ α + G.colorCount χ β) := (Nat.mul_add _ _ _).symm
  omega

/-- Corollary of corrected Claim 8.4 + Claim 8.1 at palette size `κ = Δ + 1`: for two colors
`α, β ∈ [Δ + 1]` satisfying `(Δ + 1) * (m_α + m_β) ≤ 2 * m`, the combined total length of all
non-empty maximal `{α, ·}`- and `{β, ·}`-alternating paths is at most `8 * m`. -/
theorem claim_8_4_two_colors [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring (Δ + 1) χ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 (Δ + 1)) (hβ : β ∈ Finset.Icc 1 (Δ + 1))
    (hsmall : (Δ + 1) * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card) :
    (∑ c' ∈ (Finset.Icc 1 (Δ + 1)).erase α,
      ∑ S ∈ G.maxAltPathsOfPair (Δ + 1) χ α c', S.card) +
    (∑ c' ∈ (Finset.Icc 1 (Δ + 1)).erase β,
      ∑ S ∈ G.maxAltPathsOfPair (Δ + 1) χ β c', S.card) ≤ 8 * G.edges.card :=
  claim_8_4_two_colors_kappa hχ hα hβ hsmall

/-! ### Claim 8.6 and the sum of u-fan costs -/

/-- The `i`-th vertex of a u-fan `f`: `0 ↦ f.center`, `1 ↦ f.leaf₁`, `2 ↦ f.leaf₂`. -/
def ufanVertex (f : UFan V E) : Fin 3 → V
  | ⟨0, _⟩ => f.center
  | ⟨1, _⟩ => f.leaf₁
  | ⟨2, _⟩ => f.leaf₂

/-- The target color in `{α, β}` for the `i`-th vertex of `f` under Algorithm 7's orientation
`(α', β') = primeColorPair α β f.alpha f.beta`. -/
def primeTargetColor (α β : ℕ) (f : UFan V E) : Fin 3 → ℕ
  | ⟨0, _⟩ => (primeColorPair α β f.alpha f.beta).1
  | ⟨1, _⟩ => (primeColorPair α β f.alpha f.beta).2
  | ⟨2, _⟩ => (primeColorPair α β f.alpha f.beta).2

/-- The missing color assigned by `f` to its `i`-th vertex (`f.alpha` at center, `f.beta` at
leaves). -/
def ufanSlotColor (f : UFan V E) : Fin 3 → ℕ
  | ⟨0, _⟩ => f.alpha
  | ⟨1, _⟩ => f.beta
  | ⟨2, _⟩ => f.beta

/-- The maximal alternating path `P_x(f)` considered by Algorithm 7 for the `i`-th vertex of `f`. -/
noncomputable def primeSlotPath [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (α β : ℕ) (f : UFan V E) (i : Fin 3) : List E :=
  G.maxAltPath κ χ (primeTargetColor α β f i) (ufanSlotColor f i) (ufanVertex f i)

/-- The far endpoint of `P_x(f)` considered by Algorithm 7 for the `i`-th vertex of `f`. -/
noncomputable def primeSlotEnd [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (α β : ℕ) (f : UFan V E) (i : Fin 3) : V :=
  G.maxAltPathEnd κ χ (primeTargetColor α β f i) (ufanSlotColor f i) (ufanVertex f i)

/-- The cost `cost(f) := |P_u| + |P_v| + |P_w|` of a u-fan `f` in Algorithm 7 (line 50). -/
noncomputable def primeUFanCost [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (α β : ℕ) (f : UFan V E) : ℕ :=
  (G.primeSlotPath κ χ α β f ⟨0, by omega⟩).length +
  (G.primeSlotPath κ χ α β f ⟨1, by omega⟩).length +
  (G.primeSlotPath κ χ α β f ⟨2, by omega⟩).length

theorem ufanVertex_inj {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} [DecidableEq V]
    {f : UFan V E} (hf : G.IsUFan κ χ f) : Function.Injective (ufanVertex f) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp only [ufanVertex] at hij ⊢
  · exact absurd hij hf.1
  · exact absurd hij hf.2.1
  · exact absurd hij.symm hf.1
  · exact absurd hij hf.2.2.1
  · exact absurd hij.symm hf.2.1
  · exact absurd hij.symm hf.2.2.1

theorem colorAt_ufanVertex [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {f : UFan V E} (hf : G.IsUFan κ χ f) (i : Fin 3) :
    f.colorAt (ufanVertex f i) = some (ufanSlotColor f i) := by
  fin_cases i
  · exact IsUFan.colorAt_center f
  · exact hf.colorAt_leaf₁
  · exact hf.colorAt_leaf₂

theorem ufanSlotColor_mem_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {f : UFan V E} (hf : G.IsUFan κ χ f) (i : Fin 3) :
    ufanSlotColor f i ∈ G.miss κ χ (ufanVertex f i) := by
  fin_cases i
  · exact hf.2.2.2.2.2.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.2.2.2.2.1
  · exact hf.2.2.2.2.2.2.2.2.2.2.2.2

theorem primeTargetColor_mem [DecidableEq V] (α β : ℕ) (f : UFan V E) (i : Fin 3) :
    primeTargetColor α β f i = α ∨ primeTargetColor α β f i = β := by
  have hc := primeColorPair_cases α β f.alpha f.beta
  fin_cases i <;> simp only [primeTargetColor] <;>
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [exact Or.inl h1; exact Or.inr h1;
      exact Or.inr h2; exact Or.inl h2; exact Or.inr h2; exact Or.inl h2]

/-- **Claim 8.6** (Section 8.1, `cl:1P2F`, pair form):
For any color `c ∈ {α, β}`, any `c' ∈ [κ] \ {α, β}`, and any non-empty maximal `{c, c'}`-alternating
path `S ∈ maxAltPathsOfPair G κ χ c c'`, there are at most `2` pairs `(f, i) ∈ U × Fin 3` whose
slot path in Algorithm 7 has target color `c`, missing color `c'`, and edge set `S`. -/
theorem claim_8_6 [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {α β c c' : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hc' : c' ∈ Finset.Icc 1 κ)
    {S : Finset E} (hS : S ∈ G.maxAltPathsOfPair κ χ c c') :
    ((U ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
      primeTargetColor α β p.1 p.2 = c ∧
      ufanSlotColor p.1 p.2 = c' ∧
      (G.primeSlotPath κ χ α β p.1 p.2).toFinset = S).card ≤ 2 := by
  obtain ⟨a, b, P₀, hP₀, hP₀ne, hP₀S⟩ := (mem_maxAltPathsOfPair_iff hχ hc hc').mp hS
  let fiber := (U ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    primeTargetColor α β p.1 p.2 = c ∧
    ufanSlotColor p.1 p.2 = c' ∧
    (G.primeSlotPath κ χ α β p.1 p.2).toFinset = S
  have hle : fiber.card ≤ ({a, b} : Finset V).card := by
    refine Finset.card_le_card_of_injOn (fun p => ufanVertex p.1 p.2) ?_ ?_
    · intro p hp
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp
      obtain ⟨hfU, htc, hsc, hpathS⟩ := hp
      have hf := hU.isUFan hfU
      have hPx : G.IsMaxAltPathFrom κ χ c c' (ufanVertex p.1 p.2)
          (G.primeSlotEnd κ χ α β p.1 p.2) (G.primeSlotPath κ χ α β p.1 p.2) := by
        unfold primeSlotPath primeSlotEnd
        rw [htc, hsc]
        exact maxAltPath_spec hχ hc hc' (Or.inr (hsc ▸ ufanSlotColor_mem_miss hf p.2))
      obtain ⟨e, he₀⟩ := List.exists_mem_of_ne_nil P₀ hP₀ne
      have heS : e ∈ S := hP₀S ▸ List.mem_toFinset.mpr he₀
      have hePx : e ∈ G.primeSlotPath κ χ α β p.1 p.2 := List.mem_toFinset.mp (hpathS.symm ▸ heS)
      rcases hP₀.eq_or_reverse_of_share_edge hχ hPx he₀ hePx with ⟨hx, _, _⟩ | ⟨hx, _, _⟩
      · simp [hx]
      · simp [hx]
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [fiber, Finset.mem_coe, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        and_true] at hp₁ hp₂
      have hf₁ := hU.isUFan hp₁.1
      have hf₂ := hU.isUFan hp₂.1
      have hc₁ : p₁.1.colorAt (ufanVertex p₁.1 p₁.2) = some c' := by
        rw [colorAt_ufanVertex hf₁ p₁.2, hp₁.2.2.1]
      dsimp only at heq
      have hc₂ : p₂.1.colorAt (ufanVertex p₁.1 p₁.2) = some c' := by
        rw [heq, colorAt_ufanVertex hf₂ p₂.2, hp₂.2.2.1]
      have hfeq : p₁.1 = p₂.1 := hU.eq_of_colorAt hp₁.1 hp₂.1 hc₁ hc₂
      cases p₁ with
      | mk f₁ i₁ =>
        cases p₂ with
        | mk f₂ i₂ =>
          dsimp only at hfeq heq
          subst hfeq
          have hieq : i₁ = i₂ := ufanVertex_inj hf₁ heq
          subst hieq
          rfl
  exact le_trans hle (by
    calc ({a, b} : Finset V).card ≤ ({b} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ = 2 := by simp)

/-- **Claim 8.6** (u-fan count form, `color-ufans.tex:129-132`):
At most `2` u-fans `f ∈ U` can cause Algorithm 7 to consider a given non-empty colored maximal
`{c, c'}`-alternating path `S`. -/
theorem claim_8_6_ufans [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {α β c c' : ℕ} (hc : c ∈ Finset.Icc 1 κ) (hc' : c' ∈ Finset.Icc 1 κ)
    {S : Finset E} (hS : S ∈ G.maxAltPathsOfPair κ χ c c') :
    (U.filter fun f => ∃ i : Fin 3,
      primeTargetColor α β f i = c ∧ ufanSlotColor f i = c' ∧
      (G.primeSlotPath κ χ α β f i).toFinset = S).card ≤ 2 := by
  classical
  let fiber := (U ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    primeTargetColor α β p.1 p.2 = c ∧ ufanSlotColor p.1 p.2 = c' ∧
    (G.primeSlotPath κ χ α β p.1 p.2).toFinset = S
  have hsub : (U.filter fun f => ∃ i : Fin 3,
      primeTargetColor α β f i = c ∧ ufanSlotColor f i = c' ∧
      (G.primeSlotPath κ χ α β f i).toFinset = S) ⊆ fiber.image Prod.fst := by
    intro f hf
    rw [Finset.mem_filter] at hf
    obtain ⟨hfU, i, h1, h2, h3⟩ := hf
    exact Finset.mem_image.mpr ⟨(f, i), by simp [fiber, hfU, h1, h2, h3], rfl⟩
  calc _ ≤ (fiber.image Prod.fst).card := Finset.card_le_card hsub
    _ ≤ fiber.card := Finset.card_image_le
    _ ≤ 2 := claim_8_6 hχ hU hc hc' hS

/-- Total cost bound for Lemma 8.5 (`color-ufans.tex:141`) over an arbitrary palette `[κ]`:
`∑ f ∈ U, cost(f) ≤ 16 * m` whenever `U` is separable and `κ * (m_α + m_β) ≤ 2 * m`. -/
theorem sum_primeUFanCost_le_kappa [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {U : Finset (UFan V E)} (hU : G.IsSeparableUFans κ χ U)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ) (hαβ : α ≠ β)
    (hsmall : κ * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card) :
    ∑ f ∈ U, G.primeUFanCost κ χ α β f ≤ 16 * G.edges.card := by
  classical
  -- Rewrite `∑ f ∈ U, cost(f)` as a sum over all non-empty slots `(f, i) ∈ U × Fin 3`.
  have hcost_eq : ∑ f ∈ U, G.primeUFanCost κ χ α β f =
      ∑ p ∈ U ×ˢ (Finset.univ : Finset (Fin 3)),
        (G.primeSlotPath κ χ α β p.1 p.2).length := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun f _ => ?_
    simp [primeUFanCost, Fin.sum_univ_three, Nat.add_assoc]
  rw [hcost_eq]
  -- Drop empty paths (length 0), and group non-empty slots by `(c, c', S)`.
  let slots := (U ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
    G.primeSlotPath κ χ α β p.1 p.2 ≠ []
  have hdrop : ∑ p ∈ U ×ˢ (Finset.univ : Finset (Fin 3)),
      (G.primeSlotPath κ χ α β p.1 p.2).length =
      ∑ p ∈ slots, (G.primeSlotPath κ χ α β p.1 p.2).toFinset.card := by
    rw [← Finset.sum_filter_ne_zero]
    refine Finset.sum_congr ?_ fun p hp => ?_
    · ext p
      simp only [slots, Finset.mem_filter, ne_eq, List.length_eq_zero_iff]
    · have hf := hU.isUFan (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      have htc_Icc : primeTargetColor α β p.1 p.2 ∈ Finset.Icc 1 κ := by
        rcases primeTargetColor_mem α β p.1 p.2 with h | h <;> rw [h] <;> assumption
      have hsc_Icc : ufanSlotColor p.1 p.2 ∈ Finset.Icc 1 κ :=
        Finset.mem_Icc.mpr (mem_miss.mp (ufanSlotColor_mem_miss hf p.2)).1
      have hP := maxAltPath_spec hχ htc_Icc hsc_Icc (Or.inr (ufanSlotColor_mem_miss hf p.2))
      exact (List.toFinset_card_of_nodup hP.1.1.nodup).symm
  rw [hdrop]
  -- Index set `Idx`: all triples `(c, c', S)` with `c ∈ {α, β}`, `c' ∈ [κ] \ {c}`, `S ∈ maxAltPathsOfPair`.
  let idxOf (c : ℕ) : Finset (ℕ × ℕ × Finset E) :=
    ((Finset.Icc 1 κ).erase c).biUnion fun c' =>
      (G.maxAltPathsOfPair κ χ c c').image fun S => (c, c', S)
  let Idx := idxOf α ∪ idxOf β
  let key : UFan V E × Fin 3 → ℕ × ℕ × Finset E := fun p =>
    (primeTargetColor α β p.1 p.2, ufanSlotColor p.1 p.2,
      (G.primeSlotPath κ χ α β p.1 p.2).toFinset)
  have hmaps : ∀ p ∈ slots, key p ∈ Idx := by
    intro p hp
    simp only [slots, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp
    have hf := hU.isUFan hp.1
    have htc_Icc : primeTargetColor α β p.1 p.2 ∈ Finset.Icc 1 κ := by
      rcases primeTargetColor_mem α β p.1 p.2 with h | h <;> rw [h] <;> assumption
    have hsc_Icc : ufanSlotColor p.1 p.2 ∈ Finset.Icc 1 κ :=
      Finset.mem_Icc.mpr (mem_miss.mp (ufanSlotColor_mem_miss hf p.2)).1
    have hP := maxAltPath_spec hχ htc_Icc hsc_Icc (Or.inr (ufanSlotColor_mem_miss hf p.2))
    have hne_cols : primeTargetColor α β p.1 p.2 ≠ ufanSlotColor p.1 p.2 :=
      hP.ne_colors_of_ne_nil hp.2
    have hSmem : (G.primeSlotPath κ χ α β p.1 p.2).toFinset ∈
        G.maxAltPathsOfPair κ χ (primeTargetColor α β p.1 p.2) (ufanSlotColor p.1 p.2) :=
      (mem_maxAltPathsOfPair_iff hχ htc_Icc hsc_Icc).mpr
        ⟨ufanVertex p.1 p.2, G.primeSlotEnd κ χ α β p.1 p.2,
          G.primeSlotPath κ χ α β p.1 p.2, hP, hp.2, rfl⟩
    have hmem_idx : key p ∈ idxOf (primeTargetColor α β p.1 p.2) := by
      simp only [idxOf, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image, key]
      exact ⟨ufanSlotColor p.1 p.2, ⟨hne_cols.symm, hsc_Icc⟩,
        (G.primeSlotPath κ χ α β p.1 p.2).toFinset, hSmem, rfl⟩
    rw [Finset.mem_union]
    rcases primeTargetColor_mem α β p.1 p.2 with h | h
    · left; rwa [h] at hmem_idx
    · right; rwa [h] at hmem_idx
  -- Fiberwise summation: each `t = (c, c', S) ∈ Idx` has at most 2 preimages in `slots` (Claim 8.6).
  have hfiber_sum : ∑ p ∈ slots, (key p).2.2.card ≤ ∑ t ∈ Idx, 2 * t.2.2.card := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_le_sum fun t ht => ?_
    calc ∑ p ∈ slots.filter (fun p => key p = t), (key p).2.2.card
        = ∑ _p ∈ slots.filter (fun p => key p = t), t.2.2.card :=
          Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
      _ = (slots.filter (fun p => key p = t)).card * t.2.2.card := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 2 * t.2.2.card := by
          refine Nat.mul_le_mul_right _ ?_
          -- Extract `t.1 ∈ {α, β}`, `t.2.1 ∈ Icc 1 κ`, `t.2.2 ∈ maxAltPathsOfPair`.
          have ht_spec : t.1 ∈ Finset.Icc 1 κ ∧ t.2.1 ∈ Finset.Icc 1 κ ∧
              t.2.2 ∈ G.maxAltPathsOfPair κ χ t.1 t.2.1 := by
            have hof : ∀ c ∈ Finset.Icc 1 κ, t ∈ idxOf c →
                t.1 ∈ Finset.Icc 1 κ ∧ t.2.1 ∈ Finset.Icc 1 κ ∧
                t.2.2 ∈ G.maxAltPathsOfPair κ χ t.1 t.2.1 := by
              intro c hc htc
              simp only [idxOf, Finset.mem_biUnion, Finset.mem_erase, Finset.mem_image] at htc
              obtain ⟨c', ⟨_, hc'⟩, S, hS, rfl⟩ := htc
              exact ⟨hc, hc', hS⟩
            rcases Finset.mem_union.mp ht with h | h
            · exact hof α hα h
            · exact hof β hβ h
          have hsub : slots.filter (fun p => key p = t) ⊆
              (U ×ˢ (Finset.univ : Finset (Fin 3))).filter fun p =>
                primeTargetColor α β p.1 p.2 = t.1 ∧
                ufanSlotColor p.1 p.2 = t.2.1 ∧
                (G.primeSlotPath κ χ α β p.1 p.2).toFinset = t.2.2 := by
            intro p hp
            rw [Finset.mem_filter] at hp
            have hps := Finset.mem_filter.mp hp.1
            have hkeq := hp.2
            refine Finset.mem_filter.mpr ⟨hps.1, ?_, ?_, ?_⟩
            · exact congrArg Prod.fst hkeq
            · exact congrArg (fun x => x.2.1) hkeq
            · exact congrArg (fun x => x.2.2) hkeq
          exact le_trans (Finset.card_le_card hsub)
            (claim_8_6 hχ hU ht_spec.1 ht_spec.2.1 ht_spec.2.2)
  -- Bound `∑ t ∈ Idx, t.2.2.card` using `claim_8_4_two_colors_kappa`.
  have hsum_idxOf : ∀ c, ∑ t ∈ idxOf c, t.2.2.card =
      ∑ c' ∈ (Finset.Icc 1 κ).erase c,
        ∑ S ∈ G.maxAltPathsOfPair κ χ c c', S.card := by
    intro c
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun c' _ => ?_
      rw [Finset.sum_image]
      intro S₁ _ S₂ _ h
      exact congrArg (fun x => x.2.2) h
    · intro c₁ _ c₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t ht₁ ht₂
      rw [Finset.mem_image] at ht₁ ht₂
      obtain ⟨S₁, _, rfl⟩ := ht₁
      obtain ⟨S₂, _, h⟩ := ht₂
      exact hne (congrArg (fun x => x.2.1) h).symm
  have hdisj_ab : Disjoint (idxOf α) (idxOf β) := by
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    simp only [idxOf, Finset.mem_biUnion, Finset.mem_image] at ht₁ ht₂
    obtain ⟨_, _, _, _, rfl⟩ := ht₁
    obtain ⟨_, _, _, _, h⟩ := ht₂
    exact hαβ (congrArg Prod.fst h).symm
  have hsum_Idx : ∑ t ∈ Idx, t.2.2.card ≤ 8 * G.edges.card := by
    rw [Finset.sum_union hdisj_ab, hsum_idxOf α, hsum_idxOf β]
    exact claim_8_4_two_colors_kappa hχ hα hβ hsmall
  calc ∑ p ∈ slots, (G.primeSlotPath κ χ α β p.1 p.2).toFinset.card
      = ∑ p ∈ slots, (key p).2.2.card := rfl
    _ ≤ ∑ t ∈ Idx, 2 * t.2.2.card := hfiber_sum
    _ = 2 * ∑ t ∈ Idx, t.2.2.card := (Finset.mul_sum _ _ _).symm
    _ ≤ 2 * (8 * G.edges.card) := Nat.mul_le_mul_left 2 hsum_Idx
    _ = 16 * G.edges.card := by omega

/-- Total cost bound for Lemma 8.5 (`color-ufans.tex:141`) at palette size `κ = Δ + 1`:
`∑ f ∈ U, cost(f) ≤ 16 * m` whenever `U` is separable and `(Δ + 1) * (m_α + m_β) ≤ 2 * m`. -/
theorem sum_primeUFanCost_le [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring (Δ + 1) χ)
    {U : Finset (UFan V E)} (hU : G.IsSeparableUFans (Δ + 1) χ U)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 (Δ + 1)) (hβ : β ∈ Finset.Icc 1 (Δ + 1)) (hαβ : α ≠ β)
    (hsmall : (Δ + 1) * (G.colorCount χ α + G.colorCount χ β) ≤ 2 * G.edges.card) :
    ∑ f ∈ U, G.primeUFanCost (Δ + 1) χ α β f ≤ 16 * G.edges.card :=
  sum_primeUFanCost_le_kappa hχ hU hα hβ hαβ hsmall

end EdgeGraph

end Vizing
