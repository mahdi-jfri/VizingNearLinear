module

public import Vizing.MSVA.PathChain

/-!
# Shifting path chains and [Bernshteyn22, Facts 4.4 and 4.5]

This file proves the shiftability, happiness, and exact palette-change properties of maximal path
chains `P(e; φ, αβ)` and their prefixes `P | m` by decomposing `Shift(φ, P | m)` into:
1. uncoloring the last edge `Q[m - 2]`,
2. flipping the maximal `{α, β}`-alternating path `Q.take (m - 2)` via `Vizing.Coloring.Flip`,
3. coloring `e` with `α`.

Main results:
* `shift_maxPathChain_take_eq`: exact decomposition of `Shift(φ, P | m)`.
* `isShiftable_maxPathChain_take` and `fact_4_4_ber22` (**[Bernshteyn22, Fact 4.4]**): every
  prefix `P | m` (and in particular `P(e; φ, αβ)`) is `φ`-shiftable.
* `fact_4_5_ber22` (**[Bernshteyn22, Fact 4.5]**): if `e` is `(φ, αβ)`-successful, then
  `P(e; φ, αβ)` is `φ`-happy.
* `miss_shift_maxPathChain_take_of_ne` and `shift_maxPathChain_take_end_miss`: exact missing-color
  changes at internal vertices and endpoints of `P | m` (used in Lemmas 5.4, 5.5, and 5.7).
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-- Decomposition of `shift φ (P.take m)` for `2 ≤ m ≤ P.length`: uncolor `Q[m - 2]`, flip the
maximal `{α, β}`-alternating path `Q.take (m - 2)`, then assign `α` to `e`. -/
theorem shift_maxPathChain_take_eq [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : m ≤ (maxPathChain G κ φ α β e hx).length) :
    let Q := G.maxAltPath κ φ α β (G.otherEnd hx)
    have hlt : m - 2 < Q.length := by
      have hlen : (maxPathChain G κ φ α β e hx).length = Q.length + 1 := rfl
      omega
    shift φ ((maxPathChain G κ φ α β e hx).take m) =
      Function.update (flipPath (Function.update φ Q[m - 2] none) α β (Q.take (m - 2)))
        e (some α) := by
  intro Q hlt
  let y := G.otherEnd hx
  let z := G.maxAltPathEnd κ φ α β y
  let P := maxPathChain G κ φ α β e hx
  have hPlen : P.length = Q.length + 1 := rfl
  have hPC := isPathChain_maxPathChain hφ hα hβ he hnone hx hαx hβy
  have hChain_take : IsChain G (P.take m) := hPC.1.take (by omega)
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax : G.IsMaxAltPathFrom κ φ α β y z Q :=
    G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hQnodup : Q.Nodup := hmax.1.1.nodup
  have htake_eq : P.take m = e :: Q.take (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rfl
  have hlen_take : (P.take m).length = m := by
    rw [List.length_take]; omega
  funext e'
  by_cases he'e : e' = e
  · rw [he'e]
    have h0 : (P.take m)[0]'(by rw [hlen_take]; omega) = e := by simp [htake_eq]
    have h1 : (P.take m)[1]'(by rw [hlen_take]; omega) = Q[0]'(by omega) := by
      simp [htake_eq]
    change shift φ (P.take m) e = _
    rw [← h0, shift_getElem_of_lt hChain_take.nodup (by rw [hlen_take]; omega), h0, h1,
      Function.update_self]
    simpa using halt 0 (by omega)
  · rw [Function.update_of_ne he'e]
    by_cases hmem_take : e' ∈ Q.take (m - 1)
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hmem_take
      have hj_lt : j < m - 1 := by simp only [List.length_take] at hj; omega
      have hQj : (Q.take (m - 1))[j] = Q[j]'(by omega) := List.getElem_take
      rw [hQj]
      by_cases hj_last : j = m - 2
      · subst hj_last
        have hgl : (P.take m).getLast hChain_take.nonempty = Q[m - 2] := by
          rw [List.getLast_eq_getElem]
          have hsub : (P.take m).length - 1 = (m - 2) + 1 := by omega
          have h1 : (P.take m)[(m - 2) + 1]'(by omega) = (Q.take (m - 1))[m - 2]'(by rw [List.length_take]; omega) := by
            simp [htake_eq]
          simp only [hsub, h1, List.getElem_take]
        have hnot_Q2 : Q[m - 2] ∉ Q.take (m - 2) := by
          intro hmem
          obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hmem
          have hi_lt : i < m - 2 := by simp only [List.length_take] at hi; omega
          rw [List.getElem_take] at hi_eq
          have hinj := List.nodup_iff_injective_getElem.mp hQnodup
          have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m - 2, hlt⟩) hi_eq
          have := congrArg Fin.val hfin; dsimp at this; omega
        rw [← hgl, shift_getLast hChain_take.nodup hChain_take.nonempty, hgl,
          flipPath_of_not_mem _ _ _ hnot_Q2, Function.update_self]
      · have hj_lt2 : j < m - 2 := by omega
        have hmem_Q2 : Q[j]'(by omega) ∈ Q.take (m - 2) := by
          have hlen2 : j < (Q.take (m - 2)).length := by rw [List.length_take]; omega
          have heq2 : (Q.take (m - 2))[j]'hlen2 = Q[j]'(by omega) := List.getElem_take
          rw [← heq2]; exact List.getElem_mem hlen2
        have hne_last : Q[j]'(by omega) ≠ Q[m - 2] := by
          intro heq
          have hinj := List.nodup_iff_injective_getElem.mp hQnodup
          have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨m - 2, hlt⟩) heq
          have := congrArg Fin.val hfin; dsimp at this; omega
        have hj1 : (P.take m)[j + 1]'(by rw [hlen_take]; omega) = Q[j]'(by omega) := by
          simp [htake_eq]
        have hj2 : (P.take m)[j + 2]'(by rw [hlen_take]; omega) = Q[j + 1]'(by omega) := by
          simp [htake_eq]
        rw [← hj1, shift_getElem_of_lt hChain_take.nodup (by rw [hlen_take]; omega), hj1, hj2,
          flipPath_of_mem _ _ _ hmem_Q2, Function.update_of_ne hne_last,
          halt (j + 1) (by omega), halt j (by omega)]
        by_cases hpar : j % 2 = 0
        · have hpar1 : (j + 1) % 2 = 1 := by omega
          simp [hpar, hpar1, swapColor_some_left]
        · have hpar1 : (j + 1) % 2 = 0 := by omega
          simp [hpar, hpar1, swapColor_some_right]
    · have hnot_P : e' ∉ P.take m := by
        rw [htake_eq, List.mem_cons]; push Not; exact ⟨he'e, hmem_take⟩
      have hnot_Q2 : e' ∉ Q.take (m - 2) := fun hmem =>
        hmem_take ((List.take_sublist_take_left (by omega : m - 2 ≤ m - 1)).subset hmem)
      have hne_last : e' ≠ Q[m - 2] := by
        intro heq; subst heq
        have hlen1 : m - 2 < (Q.take (m - 1)).length := by rw [List.length_take]; omega
        have heq1 : (Q.take (m - 1))[m - 2]'hlen1 = Q[m - 2] := List.getElem_take
        exact hmem_take (heq1 ▸ List.getElem_mem hlen1)
      rw [shift_of_not_mem hnot_P, flipPath_of_not_mem _ _ _ hnot_Q2,
        Function.update_of_ne hne_last]

/-- `Q.take (m - 2)` is a maximal `{α, β}`-alternating path from `y` to `vs[m - 2]` under
`Function.update φ Q[m - 2] none`. -/
theorem isMaxAltPathFrom_take_update_none [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hβ : β ∈ Finset.Icc 1 κ)
    {y z : V} {Q : List E} (hmax : G.IsMaxAltPathFrom κ φ α β y z Q)
    (hβy : β ∈ G.miss κ φ y) {vs : List V} (hw : G.WalkVertices Q vs)
    (hh : vs.head? = some y) (hnodup : vs.Nodup)
    {m : ℕ} (hm2 : 2 ≤ m) (hlt : m - 2 < Q.length) :
    G.IsMaxAltPathFrom κ (Function.update φ Q[m - 2] none) α β y
      (vs[m - 2]'(by rw [hw.1]; omega)) (Q.take (m - 2)) := by
  have hvl := hw.1
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hQnodup : Q.Nodup := hmax.1.1.nodup
  let φ₁ := Function.update φ Q[m - 2] none
  have hpath : G.IsPathFrom y (vs[m - 2]'(by omega)) (Q.take (m - 2)) := by
    have hidx : m - 2 + 1 = m - 1 := by omega
    refine ⟨vs.take (m - 1), hidx ▸ hw.take (m - 2) (by omega), ?_, ?_,
      hnodup.sublist (List.take_sublist _ _)⟩
    · cases vs with
      | nil => simp at hvl
      | cons a t =>
        have hm1 : 1 ≤ m - 1 := by omega
        cases hm_eq : m - 1 with
        | zero => omega
        | succ r => simpa using hh
    · have hne : vs.take (m - 1) ≠ [] := by
        intro hnil
        have := congrArg List.length hnil
        simp only [List.length_take, List.length_nil] at this; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1
      simp only [List.getElem_take, List.length_take]
      congr 1; omega
  have halt1 : EdgeGraph.AltColors φ₁ α β (Q.take (m - 2)) := by
    intro i hi
    simp only [List.length_take] at hi
    have hilt : i < m - 2 := by omega
    simp only [List.getElem_take]
    have hne : Q[i]'(by omega) ≠ Q[m - 2] := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hQnodup
      have hfin := hinj (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m - 2, hlt⟩) heq
      have := congrArg Fin.val hfin; dsimp at this; omega
    dsimp only [φ₁]
    rw [Function.update_of_ne hne]
    exact halt i (by omega)
  have hβy1 : β ∈ G.miss κ φ₁ y := by
    rw [EdgeGraph.mem_miss]
    refine ⟨Finset.mem_Icc.mp hβ, fun e he hye => ?_⟩
    by_cases hee : e = Q[m - 2]
    · subst hee; simp [φ₁]
    · dsimp only [φ₁]; rw [Function.update_of_ne hee]
      exact (EdgeGraph.mem_miss.mp hβy).2 e he hye
  have hclast_col := halt (m - 2) hlt
  have hspec_last := hw.2 (m - 2) hlt
  have hvm2_mem : vs[m - 2]'(by omega) ∈ G.ends Q[m - 2] := by
    rw [hspec_last.2]; exact Sym2.mem_mk_left _ _
  have hclast_miss : (if (m - 2) % 2 = 0 then α else β) ∈
      G.miss κ φ₁ (vs[m - 2]'(by omega)) := by
    rw [miss_update_none_of_mem hφ hspec_last.1 hclast_col hvm2_mem]
    exact Finset.mem_insert_self _ _
  refine ⟨⟨hpath, Or.inl halt1⟩, ?_, ?_⟩
  · intro hnil
    have hm_eq : m = 2 := by
      have := congrArg List.length hnil
      simp only [List.length_take, List.length_nil] at this; omega
    subst hm_eq
    have hv0 : vs[0]'(by omega) = y := walkVertices_head hw hh
    simp only [Nat.sub_self, Nat.zero_mod, ↓reduceIte, hv0] at hclast_miss
    exact ⟨hclast_miss, hβy1⟩
  · intro _
    refine ⟨Or.inr hβy1, ?_⟩
    split_ifs at hclast_miss
    · exact Or.inl hclast_miss
    · exact Or.inr hclast_miss

/-- Every prefix `P | m` (`1 ≤ m ≤ length(P)`) of `P(e; φ, αβ)` is `φ`-shiftable. -/
theorem isShiftable_maxPathChain_take [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ (maxPathChain G κ φ α β e hx).length) :
    IsShiftable G κ φ ((maxPathChain G κ φ α β e hx).take m) := by
  let y := G.otherEnd hx
  let Q := G.maxAltPath κ φ α β y
  let z := G.maxAltPathEnd κ φ α β y
  let P := maxPathChain G κ φ α β e hx
  have hPlen : P.length = Q.length + 1 := rfl
  have hPC := isPathChain_maxPathChain hφ hα hβ he hnone hx hαx hβy
  have hChain_take : IsChain G (P.take m) := hPC.1.take hm1
  have hstart : φ (chainStart (P.take m) hChain_take.nonempty) = none := by
    have h0 : (P.take m)[0]'(List.length_pos_iff.mpr hChain_take.nonempty) = e := by
      simp [P, maxPathChain]
    simpa [chainStart_eq_getElem_zero, h0] using hnone
  refine ⟨hChain_take, hstart, ?_⟩
  by_cases hm_eq : m = 1
  · subst hm_eq
    have hsing : P.take 1 = [e] := by simp [P, maxPathChain]
    rw [hsing, shift_singleton_of_none hnone]
    exact hφ
  · have hm_ge2 : 2 ≤ m := by omega
    have hm2' : m ≤ P.length := hm2
    have hlt : m - 2 < Q.length := by omega
    have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hmax : G.IsMaxAltPathFrom κ φ α β y z Q :=
      G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
    obtain ⟨vs, hw, hh, _, hnodup⟩ := hmax.1.1
    have hvl := hw.1
    have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
    let φ₁ := Function.update φ Q[m - 2] none
    have hφ₁ : G.IsPartialColoring κ φ₁ := hφ.update_none Q[m - 2]
    have hmax1 : G.IsMaxAltPathFrom κ φ₁ α β y (vs[m - 2]'(by omega)) (Q.take (m - 2)) :=
      isMaxAltPathFrom_take_update_none hφ hβ hmax hβy hw hh hnodup hm_ge2 hlt
    have hφ₂ : G.IsPartialColoring κ (flipPath φ₁ α β (Q.take (m - 2))) :=
      hmax1.flipPath_isPartialColoring hφ₁ hα hβ
    have hβy1 : β ∈ G.miss κ φ₁ y := by
      rw [EdgeGraph.mem_miss]
      refine ⟨Finset.mem_Icc.mp hβ, fun e' he' hye' => ?_⟩
      by_cases hee : e' = Q[m - 2]
      · subst hee; simp [φ₁]
      · dsimp only [φ₁]; rw [Function.update_of_ne hee]
        exact (EdgeGraph.mem_miss.mp hβy).2 e' he' hye'
    have hαy2 : α ∈ G.miss κ (flipPath φ₁ α β (Q.take (m - 2))) y :=
      hmax1.miss_flipPath_start_mem_left hφ₁ hα hβy1
    have hαx1 : α ∈ G.miss κ φ₁ x := by
      rw [EdgeGraph.mem_miss]
      refine ⟨Finset.mem_Icc.mp hα, fun e' he' hxe' => ?_⟩
      by_cases hee : e' = Q[m - 2]
      · subst hee; simp [φ₁]
      · dsimp only [φ₁]; rw [Function.update_of_ne hee]
        exact (EdgeGraph.mem_miss.mp hαx).2 e' he' hxe'
    have hx_ne_y : x ≠ y := (G.otherEnd_ne he hx).symm
    have hx_ne_vm2 : x ≠ vs[m - 2]'(by omega) := by
      intro heq
      by_cases hm2_eq : m = 2
      · subst hm2_eq
        exact hx_ne_y (heq.trans (walkVertices_head hw hh))
      · have he_prev := hw.2 (m - 3) (by omega)
        have he_curr := hw.2 (m - 2) hlt
        have hx_prev : x ∈ G.ends Q[m - 3] := by
          rw [he_prev.2]
          have : m - 3 + 1 = m - 2 := by omega
          simp only [this, ← heq]; exact Sym2.mem_mk_right _ _
        have hx_curr : x ∈ G.ends Q[m - 2] := by
          rw [he_curr.2, ← heq]; exact Sym2.mem_mk_left _ _
        have hc_prev := halt (m - 3) (by omega)
        have hc_curr := halt (m - 2) hlt
        by_cases hp : (m - 2) % 2 = 0
        · simp only [hp, ↓reduceIte] at hc_curr
          exact (EdgeGraph.mem_miss.mp hαx).2 _ he_curr.1 hx_curr hc_curr
        · have hp' : (m - 3) % 2 = 0 := by omega
          simp only [hp', ↓reduceIte] at hc_prev
          exact (EdgeGraph.mem_miss.mp hαx).2 _ he_prev.1 hx_prev hc_prev
    have hαx2 : α ∈ G.miss κ (flipPath φ₁ α β (Q.take (m - 2))) x := by
      rw [hmax1.miss_flipPath_of_ne hx_ne_y hx_ne_vm2]
      exact hαx1
    rw [shift_maxPathChain_take_eq hφ hα hβ he hnone hx hαx hβy hm_ge2 hm2]
    exact hφ₂.update_some he (G.otherEnd_spec hx).symm hαx2 hαy2

/-- **[Bernshteyn22, Fact 4.4]** (multigraph form, Section 2.2 of [Dhawan24]):
`P(e; φ, αβ)` is `φ`-shiftable. -/
theorem fact_4_4_ber22 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx)) :
    IsShiftable G κ φ (maxPathChain G κ φ α β e hx) := by
  have hpos : 1 ≤ (maxPathChain G κ φ α β e hx).length := by simp [maxPathChain]
  simpa using isShiftable_maxPathChain_take hφ hα hβ he hnone hx hαx hβy hpos (le_refl _)

/-- **[Bernshteyn22, Fact 4.5]** (multigraph form, Section 2.2 of [Dhawan24]):
if `e` is `(φ, αβ)`-successful (with `α ∈ M(φ, x)` and `β ∈ M(φ, y)`), then `P(e; φ, αβ)` is
`φ`-happy. -/
theorem fact_4_5_ber22 [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    (hsucc : IsSuccessfulEdge G κ φ α β e) :
    IsHappyChain G κ φ (maxPathChain G κ φ α β e hx) := by
  let y := G.otherEnd hx
  let Q := G.maxAltPath κ φ α β y
  let z := G.maxAltPathEnd κ φ α β y
  let P := maxPathChain G κ φ α β e hx
  have hPlen : P.length = Q.length + 1 := rfl
  have hshift := fact_4_4_ber22 hφ hα hβ he hnone hx hαx hβy
  refine ⟨hshift, hshift.1.edges_mem _ (chainEnd_mem _), shift_chainEnd hshift.1.nodup _, ?_⟩
  have hmax : G.IsMaxAltPathFrom κ φ α β y z Q :=
    G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  by_cases hQnil : Q = []
  · have hαy : α ∈ G.miss κ φ y := (hmax.2.1 hQnil).1
    have hP_eq : P = [e] := by
      show e :: Q = [e]; rw [hQnil]
    have hshift_eq : shift φ P = φ := by rw [hP_eq, shift_singleton_of_none hnone]
    have hend : chainEnd P hshift.1.nonempty = e := by simp [chainEnd, hP_eq]
    refine ⟨x, y, ?_, α, ?_⟩
    · rw [hend]; exact (G.otherEnd_spec hx).symm
    · rw [hshift_eq]; exact Finset.mem_inter.mpr ⟨hαx, hαy⟩
  · have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQnil
    have hm_ge2 : 2 ≤ P.length := by omega
    have hlt : P.length - 2 < Q.length := by omega
    have hidx_last : P.length - 2 = Q.length - 1 := by omega
    obtain ⟨vs, hw, hh, hl, hnodup⟩ := hmax.1.1
    have hvl := hw.1
    have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQnil).1
    have hne_ab : α ≠ β := hmax.ne_colors_of_ne_nil hQnil
    have hzx : z ≠ x := by
      intro heq
      exact hsucc.2 x y (G.otherEnd_spec hx).symm (BicolorRelated.symm ⟨Q, heq ▸ hmax.1⟩)
    let u := vs[Q.length - 1]'(by omega)
    have hz_eq : vs[Q.length]'(by omega) = z := walkVertices_last hw hl
    have hEnd_eq : chainEnd P hshift.1.nonempty = Q[Q.length - 1]'(by omega) := by
      rw [chainEnd_eq_getElem_last]
      have hsub : P.length - 1 = (Q.length - 1) + 1 := by omega
      simp only [hsub]; rfl
    have hEnd_ends : G.ends (chainEnd P hshift.1.nonempty) = s(u, z) := by
      rw [hEnd_eq, (hw.2 (Q.length - 1) (by omega)).2]
      have h1 : Q.length - 1 + 1 = Q.length := by omega
      simp only [u, h1, hz_eq]
    let c_last := if (Q.length - 1) % 2 = 0 then α else β
    let c_other := if (Q.length - 1) % 2 = 0 then β else α
    have hc_last_col : φ Q[Q.length - 1] = some c_last := halt (Q.length - 1) (by omega)
    have hc_other_Icc : c_other ∈ Finset.Icc 1 κ := by
      dsimp only [c_other]; split_ifs <;> assumption
    have hc_other_miss_z : c_other ∈ G.miss κ φ z := by
      have hz_mem_last : z ∈ G.ends (Q[Q.length - 1]'(by omega)) := by
        rw [← hEnd_eq, hEnd_ends]; exact Sym2.mem_mk_right _ _
      have hc_last_not : c_last ∉ G.miss κ φ z :=
        EdgeGraph.not_mem_miss_of_color (hw.2 (Q.length - 1) (by omega)).1 hz_mem_last hc_last_col
      rcases (hmax.2.2 hQnil).2 with hαz | hβz
      · dsimp only [c_last, c_other] at hc_last_not ⊢
        split_ifs at hc_last_not ⊢
        · exact absurd hαz hc_last_not
        · exact hαz
      · dsimp only [c_last, c_other] at hc_last_not ⊢
        split_ifs at hc_last_not ⊢
        · exact hβz
        · exact absurd hβz hc_last_not
    have hdecomp := shift_maxPathChain_take_eq hφ hα hβ he hnone hx hαx hβy hm_ge2 (le_refl P.length)
    rw [List.take_length] at hdecomp
    simp only [hidx_last] at hdecomp
    let φ₁ := Function.update φ (Q[Q.length - 1]'(by omega)) none
    have hφ₁ : G.IsPartialColoring κ φ₁ := hφ.update_none _
    have hmax1 : G.IsMaxAltPathFrom κ φ₁ α β y u (Q.take (Q.length - 1)) := by
      have h0 := isMaxAltPathFrom_take_update_none hφ hβ hmax hβy hw hh hnodup hm_ge2 hlt
      simp only [hidx_last] at h0
      exact h0
    let φ₂ := flipPath φ₁ α β (Q.take (Q.length - 1))
    have hc_other_miss_z1 : c_other ∈ G.miss κ φ₁ z := by
      rw [EdgeGraph.mem_miss]
      refine ⟨Finset.mem_Icc.mp hc_other_Icc, fun e' he' hze' => ?_⟩
      by_cases hee : e' = Q[Q.length - 1]'(by omega)
      · subst hee; simp [φ₁]
      · dsimp only [φ₁]; rw [Function.update_of_ne hee]
        exact (EdgeGraph.mem_miss.mp hc_other_miss_z).2 e' he' hze'
    have hzy : z ≠ y := (hmax.1.1.ne_of_ne_nil hQnil).symm
    have hzu : z ≠ u := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin := hinj (a₁ := ⟨Q.length, by omega⟩) (a₂ := ⟨Q.length - 1, by omega⟩)
        (hz_eq.trans heq)
      have := congrArg Fin.val hfin; dsimp at this; omega
    have hc_other_miss_z2 : c_other ∈ G.miss κ φ₂ z := by
      rw [hmax1.miss_flipPath_of_ne hzy hzu]; exact hc_other_miss_z1
    have hz_not_e : z ∉ G.ends e := by
      rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff]; push Not; exact ⟨hzx, hzy⟩
    have hc_other_miss_z_final : c_other ∈ G.miss κ (shift φ P) z := by
      rw [hdecomp, EdgeGraph.miss_update_of_not_mem hz_not_e]
      exact hc_other_miss_z2
    have hu_mem_last : u ∈ G.ends (Q[Q.length - 1]'(by omega)) := by
      rw [← hEnd_eq, hEnd_ends]; exact Sym2.mem_mk_left _ _
    have hc_last_miss_u1 : c_last ∈ G.miss κ φ₁ u := by
      dsimp only [φ₁]
      rw [miss_update_none_of_mem hφ (hw.2 (Q.length - 1) (by omega)).1 hc_last_col hu_mem_last]
      exact Finset.mem_insert_self _ _
    have hc_other_miss_u2 : c_other ∈ G.miss κ φ₂ u := by
      by_cases hQ1 : Q.length = 1
      · have hnil : Q.take (Q.length - 1) = [] := by simp [hQ1]
        have huy : u = y := by
          have : Q.length - 1 = 0 := by omega
          simpa [u, this] using walkVertices_head hw hh
        have hco : c_other = β := by simp [c_other, hQ1]
        rw [show φ₂ = φ₁ by simp [φ₂, hnil], huy, hco]
        rw [EdgeGraph.mem_miss]
        refine ⟨Finset.mem_Icc.mp hβ, fun e' he' hye' => ?_⟩
        by_cases hee : e' = Q[Q.length - 1]'(by omega)
        · subst hee; simp [φ₁]
        · dsimp only [φ₁]; rw [Function.update_of_ne hee]
          exact (EdgeGraph.mem_miss.mp hβy).2 e' he' hye'
      · have hne_take : Q.take (Q.length - 1) ≠ [] := by
          intro hnil
          have := congrArg List.length hnil
          simp only [List.length_take, List.length_nil] at this; omega
        dsimp only [c_last, c_other] at hc_last_miss_u1 ⊢
        split_ifs at hc_last_miss_u1 ⊢
        · rw [hmax1.miss_flipPath_end_of_miss_left hφ₁ hβ hne_take hc_last_miss_u1]
          exact Finset.mem_insert_self _ _
        · rw [hmax1.miss_flipPath_end_of_miss_right hφ₁ hα hne_take hc_last_miss_u1]
          exact Finset.mem_insert_self _ _
    have hc_other_miss_u_final : c_other ∈ G.miss κ (shift φ P) u := by
      rw [hdecomp]
      by_cases hu_e : u ∈ G.ends e
      · have hQ1 : Q.length = 1 := by
          by_contra hne1
          rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hu_e
          rcases hu_e with hux | huy
          · have he_prev := hw.2 (Q.length - 2) (by omega)
            have he_curr := hw.2 (Q.length - 1) (by omega)
            have hx_prev : x ∈ G.ends Q[Q.length - 2] := by
              rw [he_prev.2]
              have : Q.length - 2 + 1 = Q.length - 1 := by omega
              simp only [this]; rw [show vs[Q.length - 1]'(by omega) = x from hux]
              exact Sym2.mem_mk_right _ _
            have hx_curr : x ∈ G.ends (Q[Q.length - 1]'(by omega)) :=
              Eq.mp (congrArg (· ∈ G.ends (Q[Q.length - 1]'(by omega))) hux) hu_mem_last
            have hc_prev := halt (Q.length - 2) (by omega)
            have hc_curr := halt (Q.length - 1) (by omega)
            by_cases hp : (Q.length - 1) % 2 = 0
            · simp only [hp, ↓reduceIte] at hc_curr
              exact (EdgeGraph.mem_miss.mp hαx).2 _ he_curr.1 hx_curr hc_curr
            · have hp' : (Q.length - 2) % 2 = 0 := by omega
              simp only [hp', ↓reduceIte] at hc_prev
              exact (EdgeGraph.mem_miss.mp hαx).2 _ he_prev.1 hx_prev hc_prev
          · have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hfin := hinj (a₁ := ⟨Q.length - 1, by omega⟩) (a₂ := ⟨0, by omega⟩)
              (huy.trans (walkVertices_head hw hh).symm)
            have := congrArg Fin.val hfin; dsimp at this; omega
        have hco_ne_α : c_other ≠ α := by simp [c_other, hQ1, hne_ab.symm]
        have he_none2 : φ₂ e = none := by
          have he_not_Q : e ∉ Q := (List.nodup_cons.mp hshift.1.nodup).1
          have he_not_t : e ∉ Q.take (Q.length - 1) := fun h => he_not_Q (List.mem_of_mem_take h)
          have he_ne_last : e ≠ Q[Q.length - 1]'(by omega) := fun h => he_not_Q (h ▸ List.getElem_mem _)
          dsimp only [φ₂, φ₁]
          rw [flipPath_of_not_mem _ _ _ he_not_t, Function.update_of_ne he_ne_last, hnone]
        change c_other ∈ G.miss κ (Function.update φ₂ e (some α)) u
        rw [miss_update_some_of_none he he_none2 hu_e]
        exact Finset.mem_erase.mpr ⟨hco_ne_α, hc_other_miss_u2⟩
      · rw [EdgeGraph.miss_update_of_not_mem hu_e]; exact hc_other_miss_u2
    exact ⟨u, z, hEnd_ends, c_other, Finset.mem_inter.mpr ⟨hc_other_miss_u_final, hc_other_miss_z_final⟩⟩

/-! ### Palette changes of shifting a truncated path chain `P | m` -/

/-- Shifting `P | m` (`2 ≤ m ≤ length(P)`) leaves `miss(w)` unchanged at every vertex `w`
distinct from `x`, `y`, `vs[m - 2]`, and `vs[m - 1]`. -/
theorem miss_shift_maxPathChain_take_of_ne [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    {m : ℕ} (hm2 : 2 ≤ m) (hm_le : m ≤ (maxPathChain G κ φ α β e hx).length)
    {vs : List V} (hw : G.WalkVertices (G.maxAltPath κ φ α β (G.otherEnd hx)) vs)
    (hh : vs.head? = some (G.otherEnd hx)) (hnodup : vs.Nodup)
    {w : V} (hwx : w ≠ x) (hwy : w ≠ G.otherEnd hx)
    (hw1 : w ≠ vs[m - 2]'(by rw [hw.1]; simp [maxPathChain] at hm_le; omega))
    (hw2 : w ≠ vs[m - 1]'(by rw [hw.1]; simp [maxPathChain] at hm_le; omega)) :
    G.miss κ (shift φ ((maxPathChain G κ φ α β e hx).take m)) w = G.miss κ φ w := by
  let y := G.otherEnd hx
  let Q := G.maxAltPath κ φ α β y
  let z := G.maxAltPathEnd κ φ α β y
  have hPlen : (maxPathChain G κ φ α β e hx).length = Q.length + 1 := rfl
  have hlt : m - 2 < Q.length := by omega
  have hmax : G.IsMaxAltPathFrom κ φ α β y z Q := G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have hdecomp := shift_maxPathChain_take_eq hφ hα hβ he hnone hx hαx hβy hm2 hm_le
  have hmax1 := isMaxAltPathFrom_take_update_none hφ hβ hmax hβy hw hh hnodup hm2 hlt
  have hw_not_e : w ∉ G.ends e := by
    rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff]; push Not; exact ⟨hwx, hwy⟩
  have hw_not_last : w ∉ G.ends (Q[m - 2]'hlt) := by
    rw [(hw.2 (m - 2) hlt).2, Sym2.mem_iff]; push Not
    have hidx : m - 2 + 1 = m - 1 := by omega
    simp only [hidx]
    exact ⟨hw1, hw2⟩
  rw [hdecomp, EdgeGraph.miss_update_of_not_mem hw_not_e,
    hmax1.miss_flipPath_of_ne hwy hw1, EdgeGraph.miss_update_of_not_mem hw_not_last]

/-- Exact endpoint missing colors after shifting `P | m` (`3 ≤ m < length(P)`):
letting `u = vs[m - 2]`, `v = vs[m - 1]`, `c_last = φ(Q[m - 2])`, and `c_other` be the other color
in `{α, β}`:
* `c_last ∈ miss(ψ, v)` and `c_other ∉ miss(ψ, v)`,
* `c_other ∈ miss(ψ, u)` and `c_last ∉ miss(ψ, u)`. -/
theorem shift_maxPathChain_take_end_miss [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    {m : ℕ} (hm3 : 3 ≤ m) (hm_lt : m < (maxPathChain G κ φ α β e hx).length)
    {vs : List V} (hw : G.WalkVertices (G.maxAltPath κ φ α β (G.otherEnd hx)) vs)
    (hh : vs.head? = some (G.otherEnd hx)) (hnodup : vs.Nodup) :
    let ψ := shift φ ((maxPathChain G κ φ α β e hx).take m)
    let u := vs[m - 2]'(by rw [hw.1]; simp [maxPathChain] at hm_lt; omega)
    let v := vs[m - 1]'(by rw [hw.1]; simp [maxPathChain] at hm_lt; omega)
    let c_last := if (m - 2) % 2 = 0 then α else β
    let c_other := if (m - 2) % 2 = 0 then β else α
    c_last ∈ G.miss κ ψ v ∧ c_other ∉ G.miss κ ψ v ∧
      c_other ∈ G.miss κ ψ u ∧ c_last ∉ G.miss κ ψ u := by
  intro ψ u v c_last c_other
  let y := G.otherEnd hx
  let Q := G.maxAltPath κ φ α β y
  let z := G.maxAltPathEnd κ φ α β y
  have hvl : vs.length = Q.length + 1 := hw.1
  have hPlen : (maxPathChain G κ φ α β e hx).length = Q.length + 1 := rfl
  have hlt1 : m - 1 < Q.length := by omega
  have hlt : m - 2 < Q.length := by omega
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hmax : G.IsMaxAltPathFrom κ φ α β y z Q := G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  have hne_ab : α ≠ β := hmax.ne_colors_of_ne_nil hQne
  have hdecomp := shift_maxPathChain_take_eq hφ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  let φ₁ := Function.update φ Q[m - 2] none
  have hφ₁ : G.IsPartialColoring κ φ₁ := hφ.update_none _
  have hmax1 : G.IsMaxAltPathFrom κ φ₁ α β y u (Q.take (m - 2)) :=
    isMaxAltPathFrom_take_update_none hφ hβ hmax hβy hw hh hnodup (by omega) hlt
  have hne_take : Q.take (m - 2) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp only [List.length_take, List.length_nil] at this; omega
  have hidx1 : m - 2 + 1 = m - 1 := by omega
  have hQ_m2 := hw.2 (m - 2) hlt
  have hu_mem : u ∈ G.ends Q[m - 2] := by rw [hQ_m2.2]; exact Sym2.mem_mk_left _ _
  have hv_mem : v ∈ G.ends Q[m - 2] := by
    rw [hQ_m2.2]; simp only [hidx1]; exact Sym2.mem_mk_right _ _
  have hnot_e : ∀ (k : ℕ) (hk0 : 0 < k) (hklt : k < Q.length), vs[k]'(by omega) ∉ G.ends e := by
    intro k hk0 hklt hmem
    rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hmem
    rcases hmem with hkx | hky
    · have hk1 : k - 1 < Q.length := by omega
      have he_prev := hw.2 (k - 1) hk1
      have he_curr := hw.2 k hklt
      have hx_prev : x ∈ G.ends (Q[k - 1]'hk1) := by
        rw [he_prev.2]
        have : k - 1 + 1 = k := by omega
        simp only [this, hkx]; exact Sym2.mem_mk_right _ _
      have hx_curr : x ∈ G.ends (Q[k]'hklt) := by
        rw [he_curr.2, hkx]; exact Sym2.mem_mk_left _ _
      have hc_prev := halt (k - 1) (by omega)
      have hc_curr := halt k hklt
      by_cases hp : k % 2 = 0
      · simp only [hp, ↓reduceIte] at hc_curr
        exact (EdgeGraph.mem_miss.mp hαx).2 _ he_curr.1 hx_curr hc_curr
      · have hp' : (k - 1) % 2 = 0 := by omega
        simp only [hp', ↓reduceIte] at hc_prev
        exact (EdgeGraph.mem_miss.mp hαx).2 _ he_prev.1 hx_prev hc_prev
    · have hinj := List.nodup_iff_injective_getElem.mp hnodup
      have hfin := hinj (a₁ := ⟨k, by omega⟩) (a₂ := ⟨0, by omega⟩)
        (hky.trans (walkVertices_head hw hh).symm)
      have := congrArg Fin.val hfin; dsimp at this; omega
  have hu_not_e : u ∉ G.ends e := hnot_e (m - 2) (by omega) hlt
  have hv_not_e : v ∉ G.ends e := hnot_e (m - 1) (by omega) hlt1
  have hvy : v ≠ y := fun h => hv_not_e (by rw [h]; exact G.otherEnd_mem hx)
  have hvu : v ≠ u := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hnodup
    have hfin := hinj (a₁ := ⟨m - 1, by omega⟩) (a₂ := ⟨m - 2, by omega⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hmiss_v : G.miss κ ψ v = insert c_last (G.miss κ φ v) := by
    change G.miss κ (shift φ ((maxPathChain G κ φ α β e hx).take m)) v = _
    rw [hdecomp, EdgeGraph.miss_update_of_not_mem hv_not_e,
      hmax1.miss_flipPath_of_ne hvy hvu,
      miss_update_none_of_mem hφ hQ_m2.1 (halt (m - 2) hlt) hv_mem]
  have hc_last_miss_u1 : c_last ∈ G.miss κ φ₁ u := by
    rw [miss_update_none_of_mem hφ hQ_m2.1 (halt (m - 2) hlt) hu_mem]
    exact Finset.mem_insert_self _ _
  have hmiss_u : G.miss κ ψ u = insert c_other ((G.miss κ φ₁ u).erase c_last) := by
    change G.miss κ (shift φ ((maxPathChain G κ φ α β e hx).take m)) u = _
    rw [hdecomp, EdgeGraph.miss_update_of_not_mem hu_not_e]
    dsimp only [c_last, c_other] at hc_last_miss_u1 ⊢
    split_ifs at hc_last_miss_u1 ⊢
    · exact hmax1.miss_flipPath_end_of_miss_left hφ₁ hβ hne_take hc_last_miss_u1
    · exact hmax1.miss_flipPath_end_of_miss_right hφ₁ hα hne_take hc_last_miss_u1
  have hco_ne_cl : c_other ≠ c_last := by
    dsimp only [c_last, c_other]; split_ifs <;> [exact hne_ab.symm; exact hne_ab]
  have hco_not_v : c_other ∉ G.miss κ φ v := by
    have hQ_m1 := hw.2 (m - 1) hlt1
    have hv_m1 : v ∈ G.ends Q[m - 1] := by rw [hQ_m1.2]; exact Sym2.mem_mk_left _ _
    have hcol_m1 : φ Q[m - 1] = some c_other := by
      have := halt (m - 1) hlt1
      dsimp only [c_other]
      by_cases hp : (m - 2) % 2 = 0
      · have hp1 : (m - 1) % 2 = 1 := by omega
        simp only [hp1] at this; simpa [hp] using this
      · have hp1 : (m - 1) % 2 = 0 := by omega
        simp only [hp1, ↓reduceIte] at this; simpa [hp] using this
    exact EdgeGraph.not_mem_miss_of_color hQ_m1.1 hv_m1 hcol_m1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmiss_v]; exact Finset.mem_insert_self _ _
  · rw [hmiss_v, Finset.mem_insert]; push Not; exact ⟨hco_ne_cl, hco_not_v⟩
  · rw [hmiss_u]; exact Finset.mem_insert_self _ _
  · rw [hmiss_u, Finset.mem_insert, Finset.mem_erase]; push Not
    exact ⟨hco_ne_cl.symm, fun h => absurd rfl h⟩

end Vizing.MSVA
