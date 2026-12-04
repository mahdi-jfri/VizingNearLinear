module

public import Vizing.Final.Interfaces
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Base-case greedy coloring and color-class uncoloring for `Euler-Color` (Lemma 10.4)

This file provides the two deterministic graph-coloring subroutines used by `Euler-Color`
(Lemma 10.4, `logn.tex:112-148`) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa,
S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `baseCaseColor` and `baseCaseColor_spec`: deterministic `O(m + 1)` greedy `(H.maxDeg + 1)`-edge
  coloring when `H.maxDeg ≤ 2` (which covers `H.edges = ∅` as well), leaving `0` uncolored edges.
* `combineColorings`, `pickSmallest`, `uncolorAndRelabel`, `combineColorings_spec`, and
  `uncolorAndRelabel_spec`: combining a `κ₁`-coloring on `E₁` and a `κ₂`-coloring on `E₂`
  (disjoint, `E₁ ∪ E₂ = H.edges`) into a `(κ₁ + κ₂)`-coloring, uncoloring the `s` smallest color
  classes (proving the pigeonhole bound `K · u_drop ≤ s · m`), and relabeling the remaining
  `K - s` colors to `[K - s]`.
-/

@[expose] public section

open Finset
open scoped BigOperators

namespace Vizing

/-! ### Base case (`H.maxDeg ≤ 2`): deterministic greedy coloring (general palette `κ`) -/

section BaseCase

variable {V E : Type*} [Fintype V] [DecidableEq V] [DecidableEq E]

omit [DecidableEq E] in
/-- When `H.maxDeg ≤ 2` and `H.maxDeg + 1 ≤ κ`, any uncolored edge `e = (u, v)` has at least one
color in `[κ]` missing at both `u` and `v`. -/
theorem exists_common_miss_of_le_two_kappa {H : EdgeGraph V E} {κ : ℕ} (hle2 : H.maxDeg ≤ 2)
    (hκ : H.maxDeg + 1 ≤ κ) {χ : E → Option ℕ} (hχ : H.IsPartialColoring κ χ)
    {e : E} (he : e ∈ H.edges) (hnone : χ e = none) {u v : V} (huv : H.ends e = s(u, v)) :
    (H.miss κ χ u ∩ H.miss κ χ v).Nonempty := by
  have hu_mem : u ∈ H.ends e := by rw [huv]; exact Sym2.mem_mk_left u v
  have hv_mem : v ∈ H.ends e := by rw [huv]; exact Sym2.mem_mk_right u v
  have heu_unc : e ∈ H.uncoloredIncident χ u := EdgeGraph.mem_uncoloredIncident.mpr ⟨he, hu_mem, hnone⟩
  have hev_unc : e ∈ H.uncoloredIncident χ v := EdgeGraph.mem_uncoloredIncident.mpr ⟨he, hv_mem, hnone⟩
  have hcu_pos : 1 ≤ (H.uncoloredIncident χ u).card := Finset.card_pos.mpr ⟨e, heu_unc⟩
  have hcv_pos : 1 ≤ (H.uncoloredIncident χ v).card := Finset.card_pos.mpr ⟨e, hev_unc⟩
  have hsum_u := H.card_coloredIncident_add_uncoloredIncident χ u
  have hsum_v := H.card_coloredIncident_add_uncoloredIncident χ v
  have hdu : H.deg u ≤ H.maxDeg := H.deg_le_maxDeg u
  have hdv : H.deg v ≤ H.maxDeg := H.deg_le_maxDeg v
  have hcol_u : (H.usedColors χ u).card ≤ H.maxDeg - 1 := by
    rw [H.card_usedColors hχ u]; omega
  have hcol_v : (H.usedColors χ v).card ≤ H.maxDeg - 1 := by
    rw [H.card_usedColors hχ v]; omega
  have hΔ_pos : 1 ≤ H.maxDeg := by omega
  have hunion_le : (H.usedColors χ u ∪ H.usedColors χ v).card ≤ 2 * (H.maxDeg - 1) :=
    le_trans (Finset.card_union_le _ _) (by omega)
  have hlt : (H.usedColors χ u ∪ H.usedColors χ v).card < (Finset.Icc 1 κ).card := by
    rw [Nat.card_Icc]; omega
  have hsdiff_ne : (Finset.Icc 1 κ \ (H.usedColors χ u ∪ H.usedColors χ v)).Nonempty := by
    refine Finset.card_pos.mp ?_
    have hsub : H.usedColors χ u ∪ H.usedColors χ v ⊆ Finset.Icc 1 κ :=
      Finset.union_subset (H.usedColors_subset_Icc hχ u) (H.usedColors_subset_Icc hχ v)
    rw [Finset.card_sdiff_of_subset hsub]
    omega
  obtain ⟨c, hc⟩ := hsdiff_ne
  rw [Finset.mem_sdiff, Finset.mem_union, not_or] at hc
  refine ⟨c, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [H.miss_eq_sdiff_usedColors]; exact Finset.mem_sdiff.mpr ⟨hc.1, hc.2.1⟩
  · rw [H.miss_eq_sdiff_usedColors]; exact Finset.mem_sdiff.mpr ⟨hc.1, hc.2.2⟩

omit [DecidableEq E] in
/-- When `H.maxDeg ≤ 2`, any uncolored edge `e = (u, v)` has at least one color in `[H.maxDeg + 1]`
missing at both `u` and `v`. -/
theorem exists_common_miss_of_le_two {H : EdgeGraph V E} (hle2 : H.maxDeg ≤ 2)
    {χ : E → Option ℕ} (hχ : H.IsPartialColoring (H.maxDeg + 1) χ)
    {e : E} (he : e ∈ H.edges) (hnone : χ e = none) {u v : V} (huv : H.ends e = s(u, v)) :
    (H.miss (H.maxDeg + 1) χ u ∩ H.miss (H.maxDeg + 1) χ v).Nonempty :=
  exists_common_miss_of_le_two_kappa hle2 le_rfl hχ he hnone huv

/-- One greedy coloring step for an edge `e` in the base case `H.maxDeg ≤ 2`, using palette `[κ]`. -/
noncomputable def baseCaseColorStepK (H : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (e : E) : (E → Option ℕ) × ℕ :=
  let u := (H.ends e).out.1
  let v := (H.ends e).out.2
  if h : (H.miss κ χ u ∩ H.miss κ χ v).Nonempty then
    (Function.update χ e (some h.choose), 10)
  else
    (χ, 10)

/-- Fold `baseCaseColorStepK` over a list of edges `es`. -/
noncomputable def baseCaseColorLoopK (H : EdgeGraph V E) (κ : ℕ) :
    List E → (E → Option ℕ) → (E → Option ℕ) × ℕ
  | [], χ => (χ, 0)
  | e :: es, χ =>
    let step := baseCaseColorStepK H κ χ e
    let rest := baseCaseColorLoopK H κ es step.1
    (rest.1, step.2 + rest.2)

/-- Deterministic base-case greedy `κ`-edge coloring for `H.maxDeg ≤ 2`. -/
noncomputable def baseCaseColorK (H : EdgeGraph V E) (κ : ℕ) : (E → Option ℕ) × ℕ :=
  let res := baseCaseColorLoopK H κ H.edges.toList (fun _ => none)
  (res.1, res.2 + 1)

private theorem baseCaseColorLoopK_spec {H : EdgeGraph V E} {κ : ℕ} (hle2 : H.maxDeg ≤ 2)
    (hκ : H.edges.Nonempty → H.maxDeg + 1 ≤ κ) :
    ∀ (es : List E) (χ : E → Option ℕ),
      es.Nodup →
      (∀ e ∈ es, e ∈ H.edges) →
      (∀ e ∈ es, χ e = none) →
      H.IsPartialColoring κ χ →
      let res := baseCaseColorLoopK H κ es χ
      H.IsPartialColoring κ res.1 ∧
      (∀ e ∈ es, res.1 e ≠ none) ∧
      (∀ e ∉ es, res.1 e = χ e) ∧
      res.2 = 10 * es.length := by
  intro es
  induction es with
  | nil =>
    intro χ _ _ _ hχ
    exact ⟨hχ, fun _ h => by simp at h, fun _ _ => rfl, rfl⟩
  | cons e es ih =>
    intro χ hnodup hmem hnone hχ
    rw [List.nodup_cons] at hnodup
    have he_mem : e ∈ H.edges := hmem e (List.mem_cons_self ..)
    have he_none : χ e = none := hnone e (List.mem_cons_self ..)
    let u := (H.ends e).out.1
    let v := (H.ends e).out.2
    have huv : H.ends e = s(u, v) := (Quot.out_eq (H.ends e)).symm
    have hne : (H.miss κ χ u ∩ H.miss κ χ v).Nonempty :=
      exists_common_miss_of_le_two_kappa hle2 (hκ ⟨e, he_mem⟩) hχ he_mem he_none huv
    have hstep_eq : baseCaseColorStepK H κ χ e = (Function.update χ e (some hne.choose), 10) := by
      unfold baseCaseColorStepK
      exact dite_eq_left_of_eq_true (eq_true hne)
    have hc_mem := Finset.mem_inter.mp hne.choose_spec
    have hχ1 : H.IsPartialColoring κ (Function.update χ e (some hne.choose)) :=
      hχ.update_some he_mem huv hc_mem.1 hc_mem.2
    have hnone1 : ∀ e' ∈ es, Function.update χ e (some hne.choose) e' = none := by
      intro e' he'
      have hne_e : e' ≠ e := fun h => hnodup.1 (h ▸ he')
      rw [Function.update_of_ne hne_e]
      exact hnone e' (List.mem_cons_of_mem _ he')
    have hih := ih (Function.update χ e (some hne.choose)) hnodup.2
      (fun e' he' => hmem e' (List.mem_cons_of_mem _ he')) hnone1 hχ1
    dsimp only [baseCaseColorLoopK]
    rw [hstep_eq]
    dsimp only
    refine ⟨hih.1, ?_, ?_, ?_⟩
    · intro e' he'
      rcases List.mem_cons.mp he' with rfl | he'
      · rw [hih.2.2.1 e' hnodup.1, Function.update_self]
        exact Option.some_ne_none _
      · exact hih.2.1 e' he'
    · intro e' he'
      have hne_e : e' ≠ e := fun h => he' (h ▸ List.mem_cons_self ..)
      have hnot_es : e' ∉ es := fun h => he' (List.mem_cons_of_mem _ h)
      rw [hih.2.2.1 e' hnot_es, Function.update_of_ne hne_e]
    · rw [hih.2.2.2, List.length_cons]
      omega

/-- **Specification of `baseCaseColorK` (general palette `κ`):** when `H.maxDeg ≤ 2` and
`H.edges.Nonempty → H.maxDeg + 1 ≤ κ` (covering both `κ = H.maxDeg + 1` and the multigraph palette
`κ = H.maxDeg + H.maxMult`), `baseCaseColorK H κ` returns a full `κ`-edge coloring (`0` uncolored
edges) in at most `10 * m + 1` steps. -/
theorem baseCaseColorK_spec {H : EdgeGraph V E} {κ : ℕ} (hle2 : H.maxDeg ≤ 2)
    (hκ : H.edges.Nonempty → H.maxDeg + 1 ≤ κ) :
    let res := baseCaseColorK H κ
    H.IsFullColoring κ res.1 ∧
    (H.uncolored res.1).card = 0 ∧
    res.2 ≤ 10 * H.edges.card + 1 := by
  have hχ0 : H.IsPartialColoring κ (fun _ => none) :=
    ⟨fun _ _ _ h => (by cases h), fun _ _ _ _ _ _ _ h => (by cases h)⟩
  have hloop := baseCaseColorLoopK_spec hle2 hκ H.edges.toList (fun _ => none)
    (Finset.nodup_toList H.edges) (fun e he => Finset.mem_toList.mp he) (fun _ _ => rfl) hχ0
  dsimp only [baseCaseColorK]
  have hfull : H.IsFullColoring κ
      (baseCaseColorLoopK H κ H.edges.toList (fun _ => none)).1 :=
    ⟨hloop.1, fun e he => hloop.2.1 e (Finset.mem_toList.mpr he)⟩
  have hunc0 : (H.uncolored (baseCaseColorLoopK H κ H.edges.toList (fun _ => none)).1).card = 0 := by
    have hempty := (EdgeGraph.isFullColoring_iff_uncolored_empty.mp hfull).2
    rw [hempty, Finset.card_empty]
  have hlen : H.edges.toList.length = H.edges.card := Finset.length_toList H.edges
  refine ⟨hfull, hunc0, ?_⟩
  omega

/-- One greedy coloring step for an edge `e` in the base case `H.maxDeg ≤ 2` (`κ = H.maxDeg + 1`). -/
noncomputable def baseCaseColorStep (H : EdgeGraph V E)
    (χ : E → Option ℕ) (e : E) : (E → Option ℕ) × ℕ :=
  baseCaseColorStepK H (H.maxDeg + 1) χ e

/-- Fold `baseCaseColorStep` over a list of edges `es`. -/
noncomputable def baseCaseColorLoop (H : EdgeGraph V E) :
    List E → (E → Option ℕ) → (E → Option ℕ) × ℕ :=
  baseCaseColorLoopK H (H.maxDeg + 1)

/-- Deterministic base-case greedy `(H.maxDeg + 1)`-edge coloring for `H.maxDeg ≤ 2`. -/
noncomputable def baseCaseColor (H : EdgeGraph V E) : (E → Option ℕ) × ℕ :=
  baseCaseColorK H (H.maxDeg + 1)

/-- **Specification of `baseCaseColor`:** when `H.maxDeg ≤ 2`, `baseCaseColor H` returns a full
`(H.maxDeg + 1)`-edge coloring (`0` uncolored edges) in at most `10 * m + 1` steps. -/
theorem baseCaseColor_spec {H : EdgeGraph V E} (hle2 : H.maxDeg ≤ 2) :
    let res := baseCaseColor H
    H.IsFullColoring (H.maxDeg + 1) res.1 ∧
    (H.uncolored res.1).card = 0 ∧
    res.2 ≤ 10 * H.edges.card + 1 :=
  baseCaseColorK_spec hle2 (fun _ => le_rfl)

end BaseCase

/-! ### Combining colorings and uncoloring the `s` smallest color classes -/

section CombineUncolor

variable {V E : Type*} [DecidableEq E]

/-- Combine a partial `κ₁`-coloring `χ₁` on `E₁` and a partial `κ₂`-coloring `χ₂` on `E₂` into a
partial `(κ₁ + κ₂)`-coloring on `H` by shifting `χ₂`'s colors by `κ₁`. -/
def combineColorings (E₁ : Finset E) (κ₁ : ℕ) (χ₁ χ₂ : E → Option ℕ) (e : E) : Option ℕ :=
  if e ∈ E₁ then χ₁ e else (χ₂ e).map (· + κ₁)

theorem combineColorings_spec {H : EdgeGraph V E} {E₁ E₂ : Finset E}
    (hdisj : Disjoint E₁ E₂) (hunion : E₁ ∪ E₂ = H.edges)
    {κ₁ κ₂ : ℕ} {χ₁ χ₂ : E → Option ℕ}
    (h₁ : E₁ ⊆ H.edges) (h₂ : E₂ ⊆ H.edges)
    (hχ₁ : (H.restrict E₁ h₁).IsPartialColoring κ₁ χ₁)
    (hχ₂ : (H.restrict E₂ h₂).IsPartialColoring κ₂ χ₂) :
    let χ := combineColorings E₁ κ₁ χ₁ χ₂
    H.IsPartialColoring (κ₁ + κ₂) χ ∧
    (H.uncolored χ).card =
      ((H.restrict E₁ h₁).uncolored χ₁).card + ((H.restrict E₂ h₂).uncolored χ₂).card := by
  set χ := combineColorings E₁ κ₁ χ₁ χ₂
  have hpart : H.IsPartialColoring (κ₁ + κ₂) χ := by
    constructor
    · intro e he c hc
      rw [← hunion, Finset.mem_union] at he
      unfold χ combineColorings at hc
      split_ifs at hc with he1
      · have hb := hχ₁.1 e he1 c hc
        omega
      · have he2 : e ∈ E₂ := by rcases he with h | h; exact absurd h he1; exact h
        cases h2e : χ₂ e with
        | none => rw [h2e] at hc; cases hc
        | some c₂ =>
          rw [h2e] at hc; simp only [Option.map_some, Option.some.injEq] at hc
          have hb := hχ₂.1 e he2 c₂ h2e
          omega
    · intro e₁ he₁ e₂ he₂ hne hadj c hc₁ hc₂
      rw [← hunion, Finset.mem_union] at he₁ he₂
      unfold χ combineColorings at hc₁ hc₂
      split_ifs at hc₁ hc₂ with h1e h2e h2e
      · exact hχ₁.2 e₁ h1e e₂ h2e hne hadj c hc₁ hc₂
      · have he2' : e₂ ∈ E₂ := by rcases he₂ with h | h; exact absurd h h2e; exact h
        have hb₁ := hχ₁.1 e₁ h1e c hc₁
        cases h2c : χ₂ e₂ with
        | none => rw [h2c] at hc₂; cases hc₂
        | some c₂ =>
          rw [h2c] at hc₂; simp only [Option.map_some, Option.some.injEq] at hc₂
          have hb₂ := hχ₂.1 e₂ he2' c₂ h2c
          omega
      · have he1' : e₁ ∈ E₂ := by rcases he₁ with h | h; exact absurd h h1e; exact h
        have hb₂ := hχ₁.1 e₂ h2e c hc₂
        cases h1c : χ₂ e₁ with
        | none => rw [h1c] at hc₁; cases hc₁
        | some c₁ =>
          rw [h1c] at hc₁; simp only [Option.map_some, Option.some.injEq] at hc₁
          have hb₁ := hχ₂.1 e₁ he1' c₁ h1c
          omega
      · have he1' : e₁ ∈ E₂ := by rcases he₁ with h | h; exact absurd h h1e; exact h
        have he2' : e₂ ∈ E₂ := by rcases he₂ with h | h; exact absurd h h2e; exact h
        cases h1c : χ₂ e₁ with
        | none => rw [h1c] at hc₁; cases hc₁
        | some c₁ =>
          cases h2c : χ₂ e₂ with
          | none => rw [h2c] at hc₂; cases hc₂
          | some c₂ =>
            rw [h1c] at hc₁; rw [h2c] at hc₂
            simp only [Option.map_some, Option.some.injEq] at hc₁ hc₂
            have hc_eq : c₁ = c₂ := by omega
            subst hc_eq
            exact hχ₂.2 e₁ he1' e₂ he2' hne hadj c₁ h1c h2c
  have hunc_eq : H.uncolored χ =
      (H.restrict E₁ h₁).uncolored χ₁ ∪ (H.restrict E₂ h₂).uncolored χ₂ := by
    ext e
    simp only [EdgeGraph.mem_uncolored, EdgeGraph.restrict, Finset.mem_union]
    rw [← hunion, Finset.mem_union]
    constructor
    · rintro ⟨he1 | he2, hnone⟩
      · left
        refine ⟨he1, ?_⟩
        unfold χ combineColorings at hnone
        simpa [he1] using hnone
      · right
        have hnot1 : e ∉ E₁ := Finset.disjoint_right.mp hdisj he2
        refine ⟨he2, ?_⟩
        unfold χ combineColorings at hnone
        simp only [hnot1, ↓reduceIte, Option.map_eq_none_iff] at hnone
        exact hnone
    · rintro (⟨he1, hnone⟩ | ⟨he2, hnone⟩)
      · refine ⟨Or.inl he1, ?_⟩
        unfold χ combineColorings
        simp [he1, hnone]
      · have hnot1 : e ∉ E₁ := Finset.disjoint_right.mp hdisj he2
        refine ⟨Or.inr he2, ?_⟩
        unfold χ combineColorings
        simp [hnot1, hnone]
  have hdisj_unc : Disjoint ((H.restrict E₁ h₁).uncolored χ₁) ((H.restrict E₂ h₂).uncolored χ₂) := by
    refine Finset.disjoint_left.mpr fun e he₁ he₂ => ?_
    rw [EdgeGraph.mem_uncolored] at he₁ he₂
    exact Finset.disjoint_left.mp hdisj he₁.1 he₂.1
  refine ⟨hpart, ?_⟩
  rw [hunc_eq, Finset.card_union_of_disjoint hdisj_unc]

/-- Pick `s` elements of `avail : Finset ℕ` minimizing `f : ℕ → ℕ` iteratively. -/
noncomputable def pickSmallest (f : ℕ → ℕ) : ℕ → Finset ℕ → Finset ℕ
  | 0, _ => ∅
  | s + 1, avail =>
    if h : avail.Nonempty then
      let c := (avail.exists_min_image f h).choose
      insert c (pickSmallest f s (avail.erase c))
    else
      ∅

private theorem pickSmallest_spec (f : ℕ → ℕ) :
    ∀ (s : ℕ) (avail : Finset ℕ), s ≤ avail.card →
      let D := pickSmallest f s avail
      D ⊆ avail ∧ D.card = s ∧
      ∀ c ∈ D, ∀ c' ∈ avail \ D, f c ≤ f c' := by
  intro s
  induction s with
  | zero =>
    intro avail _
    exact ⟨Finset.empty_subset _, rfl, fun _ h => by simp [pickSmallest] at h⟩
  | succ k ih =>
    intro avail hs
    have hne : avail.Nonempty := Finset.card_pos.mp (by omega)
    set c := (avail.exists_min_image f hne).choose
    have hc_spec := (avail.exists_min_image f hne).choose_spec
    have hc_mem : c ∈ avail := hc_spec.1
    have hc_min : ∀ y ∈ avail, f c ≤ f y := hc_spec.2
    have hcard_erase : k ≤ (avail.erase c).card := by
      rw [Finset.card_erase_of_mem hc_mem]; omega
    have hih := ih (avail.erase c) hcard_erase
    set rest := pickSmallest f k (avail.erase c)
    have hD_eq : pickSmallest f (k + 1) avail = insert c rest := by
      unfold pickSmallest
      exact dite_eq_left_of_eq_true (eq_true hne)
    rw [hD_eq]
    have hc_not_rest : c ∉ rest := fun h => (Finset.mem_erase.mp (hih.1 h)).1 rfl
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.insert_subset hc_mem (Finset.Subset.trans hih.1 (Finset.erase_subset c avail))
    · rw [Finset.card_insert_of_notMem hc_not_rest, hih.2.1]
    · intro x hx c' hc'
      rw [Finset.mem_sdiff, Finset.mem_insert, not_or] at hc'
      rcases Finset.mem_insert.mp hx with rfl | hx_rest
      · exact hc_min c' hc'.1
      · exact hih.2.2 x hx_rest c'
          (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hc'.2.1, hc'.1⟩, hc'.2.2⟩)

/-- **Pigeonhole bound for the `s` smallest color classes:**
if `D ⊆ Icc 1 K` has size `s ≤ K` and `∀ c ∈ D, ∀ c' ∈ Icc 1 K \ D, f c ≤ f c'`, then
`K * (∑ c ∈ D, f c) ≤ s * (∑ c ∈ Icc 1 K, f c)`. -/
theorem mul_sum_smallest_le {f : ℕ → ℕ} {K s : ℕ} (hs : s ≤ K) :
    let D := pickSmallest f s (Finset.Icc 1 K)
    K * (∑ c ∈ D, f c) ≤ s * (∑ c ∈ Finset.Icc 1 K, f c) := by
  have hcard_Icc : (Finset.Icc 1 K).card = K := by simp
  have hspec := pickSmallest_spec f s (Finset.Icc 1 K) (by omega)
  set D := pickSmallest f s (Finset.Icc 1 K)
  set R := Finset.Icc 1 K \ D
  have hR_card : R.card = K - s := by
    rw [Finset.card_sdiff_of_subset hspec.1, hcard_Icc, hspec.2.1]
  have hdouble : R.card * (∑ c ∈ D, f c) ≤ D.card * (∑ c' ∈ R, f c') := by
    have h1 : R.card * (∑ c ∈ D, f c) = ∑ c ∈ D, ∑ _c' ∈ R, f c := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by simp
    have h2 : D.card * (∑ c' ∈ R, f c') = ∑ c ∈ D, ∑ c' ∈ R, f c' := by
      simp
    rw [h1, h2]
    exact Finset.sum_le_sum fun c hc => Finset.sum_le_sum fun c' hc' => hspec.2.2 c hc c' hc'
  have hpart_sum : (∑ c ∈ D, f c) + (∑ c' ∈ R, f c') = ∑ c ∈ Finset.Icc 1 K, f c := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hspec.1]
  rw [hR_card, hspec.2.1] at hdouble
  have hK_eq : K * (∑ c ∈ D, f c) = (K - s) * (∑ c ∈ D, f c) + s * (∑ c ∈ D, f c) := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hs]
  have hs_eq : s * (∑ c ∈ Finset.Icc 1 K, f c) = s * (∑ c ∈ D, f c) + s * (∑ c' ∈ R, f c') := by
    rw [← hpart_sum, Nat.mul_add]
  omega

/-- Uncolor the `s` smallest color classes among `[K]` and relabel the remaining `K - s` colors
to `[K - s]`. -/
noncomputable def uncolorAndRelabel (H : EdgeGraph V E) (χ : E → Option ℕ) (K s : ℕ) :
    E → Option ℕ :=
  let D := pickSmallest (fun c => (H.colorClass χ c).card) s (Finset.Icc 1 K)
  let keepList := (Finset.Icc 1 K \ D).sort (· ≤ ·)
  fun e =>
    match χ e with
    | none => none
    | some c =>
      if c ∈ D then none
      else some (keepList.idxOf c + 1)

/-- **Specification of `uncolorAndRelabel`:**
given a partial `K`-edge coloring `χ` and `s ≤ K`:
1. `χ'` is a proper partial `(K - s)`-edge coloring;
2. `(H.uncolored χ').card = (H.uncolored χ).card + u_drop` where `K * u_drop ≤ s * H.edges.card`. -/
theorem uncolorAndRelabel_spec {H : EdgeGraph V E} {χ : E → Option ℕ} {K s : ℕ}
    (hχ : H.IsPartialColoring K χ) (hs : s ≤ K) :
    let χ' := uncolorAndRelabel H χ K s
    let D := pickSmallest (fun c => (H.colorClass χ c).card) s (Finset.Icc 1 K)
    let u_drop := ∑ c ∈ D, (H.colorClass χ c).card
    H.IsPartialColoring (K - s) χ' ∧
    (H.uncolored χ').card = (H.uncolored χ).card + u_drop ∧
    K * u_drop ≤ s * H.edges.card := by
  set f := fun c => (H.colorClass χ c).card
  set D := pickSmallest f s (Finset.Icc 1 K)
  set Keep := Finset.Icc 1 K \ D
  set keepList := Keep.sort (· ≤ ·)
  set χ' := uncolorAndRelabel H χ K s
  have hcard_Icc : (Finset.Icc 1 K).card = K := by simp
  have hD_spec := pickSmallest_spec f s (Finset.Icc 1 K) (by omega)
  have hKeep_card : Keep.card = K - s := by
    rw [Finset.card_sdiff_of_subset hD_spec.1, hcard_Icc, hD_spec.2.1]
  have hlen : keepList.length = K - s := by
    rw [Finset.length_sort, hKeep_card]
  have hmem_keep : ∀ c, c ∈ keepList ↔ c ∈ Keep := fun c => Finset.mem_sort (· ≤ ·)
  have hidx_inj : ∀ {c₁ c₂ : ℕ}, c₁ ∈ Keep → c₂ ∈ Keep →
      keepList.idxOf c₁ = keepList.idxOf c₂ → c₁ = c₂ := by
    intro c₁ c₂ h1 h2 heq
    have hm1 : c₁ ∈ keepList := (hmem_keep c₁).mpr h1
    have hm2 : c₂ ∈ keepList := (hmem_keep c₂).mpr h2
    have hlt1 : keepList.idxOf c₁ < keepList.length := List.idxOf_lt_length_iff.mpr hm1
    have hlt2 : keepList.idxOf c₂ < keepList.length := List.idxOf_lt_length_iff.mpr hm2
    have hg1 : keepList[keepList.idxOf c₁]'hlt1 = c₁ := List.getElem_idxOf hlt1
    have hg2 : keepList[keepList.idxOf c₂]'hlt2 = c₂ := List.getElem_idxOf hlt2
    rw [← hg1, ← hg2]
    congr 1
  have hpart : H.IsPartialColoring (K - s) χ' := by
    constructor
    · intro e he c' hc'
      unfold χ' uncolorAndRelabel at hc'
      cases hce : χ e with
      | none => rw [hce] at hc'; cases hc'
      | some c =>
        rw [hce] at hc'
        dsimp only at hc'
        split_ifs at hc' with hcD
        have hc'_eq : keepList.idxOf c + 1 = c' := Option.some.inj hc'
        have hc_Icc : c ∈ Finset.Icc 1 K := hχ.color_mem_Icc he hce
        have hc_keep : c ∈ Keep := Finset.mem_sdiff.mpr ⟨hc_Icc, hcD⟩
        have hlt : keepList.idxOf c < keepList.length :=
          List.idxOf_lt_length_iff.mpr ((hmem_keep c).mpr hc_keep)
        omega
    · intro e₁ he₁ e₂ he₂ hne hadj c' hc₁ hc₂
      unfold χ' uncolorAndRelabel at hc₁ hc₂
      cases h1 : χ e₁ with
      | none => rw [h1] at hc₁; cases hc₁
      | some c₁ =>
        cases h2 : χ e₂ with
        | none => rw [h2] at hc₂; cases hc₂
        | some c₂ =>
          rw [h1] at hc₁; rw [h2] at hc₂
          dsimp only at hc₁ hc₂
          split_ifs at hc₁ hc₂ with hd1 hd2
          have heq1 : keepList.idxOf c₁ + 1 = c' := Option.some.inj hc₁
          have heq2 : keepList.idxOf c₂ + 1 = c' := Option.some.inj hc₂
          have hk1 : c₁ ∈ Keep := Finset.mem_sdiff.mpr ⟨hχ.color_mem_Icc he₁ h1, hd1⟩
          have hk2 : c₂ ∈ Keep := Finset.mem_sdiff.mpr ⟨hχ.color_mem_Icc he₂ h2, hd2⟩
          have hc_eq : c₁ = c₂ := hidx_inj hk1 hk2 (by omega)
          subst hc_eq
          exact hχ.2 e₁ he₁ e₂ he₂ hne hadj c₁ h1 h2
  have hunc_eq : H.uncolored χ' = H.uncolored χ ∪ D.biUnion (H.colorClass χ) := by
    ext e
    simp only [EdgeGraph.mem_uncolored, Finset.mem_union, Finset.mem_biUnion,
      EdgeGraph.mem_colorClass]
    constructor
    · rintro ⟨he, hnone⟩
      unfold χ' uncolorAndRelabel at hnone
      cases hce : χ e with
      | none => exact Or.inl ⟨he, rfl⟩
      | some c =>
        rw [hce] at hnone
        dsimp only at hnone
        split_ifs at hnone with hcD
        exact Or.inr ⟨c, hcD, he, rfl⟩
    · rintro (⟨he, hce⟩ | ⟨c, hcD, he, hce⟩)
      · refine ⟨he, ?_⟩
        unfold χ' uncolorAndRelabel
        simp [hce]
      · refine ⟨he, ?_⟩
        unfold χ' uncolorAndRelabel
        simp only [hce]
        exact ite_eq_left_iff.mpr fun h => absurd hcD h
  have hdisj_unc : Disjoint (H.uncolored χ) (D.biUnion (H.colorClass χ)) := by
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rw [EdgeGraph.mem_uncolored] at h1
    rw [Finset.mem_biUnion] at h2
    obtain ⟨c, _, hc⟩ := h2
    have h2' := (EdgeGraph.mem_colorClass.mp hc).2
    rw [h1.2] at h2'
    cases h2'
  have hdisj_D : Set.PairwiseDisjoint (D : Set ℕ) (H.colorClass χ) := by
    intro c₁ _ c₂ _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    rw [EdgeGraph.mem_colorClass] at h1 h2
    exact hne (Option.some.inj (h1.2.symm.trans h2.2))
  have hcard_unc : (H.uncolored χ').card =
      (H.uncolored χ).card + ∑ c ∈ D, (H.colorClass χ c).card := by
    rw [hunc_eq, Finset.card_union_of_disjoint hdisj_unc, Finset.card_biUnion hdisj_D]
  have hpig : K * (∑ c ∈ D, (H.colorClass χ c).card) ≤ s * H.edges.card :=
    le_trans (mul_sum_smallest_le (f := f) hs)
      (Nat.mul_le_mul_left s (H.sum_colorCount_le K χ))
  exact ⟨hpart, hcard_unc, hpig⟩

end CombineUncolor

end Vizing
