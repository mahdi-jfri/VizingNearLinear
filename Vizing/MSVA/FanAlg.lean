module

public import Vizing.MSVA.Fan

/-!
# Multigraph Vizing fan algorithms (Algorithms A.1 and A.2 of [Dhawan24]) and cursor equivalence

This file defines the set-based models of **Algorithm A.1** (`firstVizingFan`) and
**Algorithm A.2** (`nextVizingFan`) from Appendix A (`vizing.tex`) of A. Dhawan, *Edge-Coloring
Algorithms for Bounded Degree Multigraphs* (arXiv:2307.06579v3), together with:

* The cursor-based implementations `firstVizingFanCursor` and `nextVizingFanCursor`, and the exact
  equivalence theorems `firstVizingFanCursor_eq` and `nextVizingFanCursor_eq`.
* The core structural lemmas `isShiftable_of_fan_miss` (shiftability of a fan built from missing
  colors) and `fan_or_prefix_successful` (either `F` or `F|j` is `(φ, αβ)`-successful).

The loop invariants and **Lemmas A.1 and A.2** (plus [Bernshteyn22, Lemmas 4.8 and 4.9]) are
proved in `Vizing.MSVA.FanSpec`.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Output structure and color-neighbor lookup -/

/-- Output `(F, color, idx, steps)` of `FirstVizingFan` and `NextVizingFan`, where `steps` counts
the number of `while`-loop iterations executed. -/
structure FanOut (E : Type*) where
  fan : List E
  color : ℕ
  idx : ℕ
  steps : ℕ

/-- The unique edge incident to `x` colored `η` under `φ`, or `none` if `η ∈ M(φ, x)`. -/
noncomputable def nbrEdge [DecidableEq V] (G : EdgeGraph V E) (φ : E → Option ℕ)
    (x : V) (η : ℕ) : Option E := by
  classical
  exact if h : ∃ e ∈ G.incident x, φ e = some η then some h.choose else none

theorem nbrEdge_eq_some_of_not_miss [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {x : V} {η : ℕ}
    (hη : η ∈ Finset.Icc 1 κ) (hnot : η ∉ G.miss κ φ x) :
    ∃ e, nbrEdge G φ x η = some e ∧ e ∈ G.edges ∧ x ∈ G.ends e ∧ φ e = some η := by
  classical
  obtain ⟨e₀, he₀, hx₀, hc₀⟩ := EdgeGraph.exists_edge_of_not_mem_miss hη hnot
  have hex : ∃ e ∈ G.incident x, φ e = some η := ⟨e₀, EdgeGraph.mem_incident.mpr ⟨he₀, hx₀⟩, hc₀⟩
  refine ⟨hex.choose, ?_, (EdgeGraph.mem_incident.mp hex.choose_spec.1).1,
    (EdgeGraph.mem_incident.mp hex.choose_spec.1).2, hex.choose_spec.2⟩
  simp only [nbrEdge, hex, ↓reduceDIte]

/-! ### Set-based fan models (Algorithms A.1 and A.2) -/

/-- Shared `while`-loop body of Algorithms A.1 (`stopColor = none`) and A.2
(`stopColor = some β`) of [Dhawan24], maintaining the per-vertex sets `avail : V → Finset ℕ`
(`β(z)` / `δ(z)`) and counting loop steps. -/
noncomputable def vizingFanLoop [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (x : V) (stopColor : Option ℕ) :
    ℕ → List E → V → (V → Finset ℕ) → ℕ → FanOut E
  | 0, F, _, _, steps => ⟨F, 0, F.length, steps⟩
  | fuel + 1, F, yk, avail, steps =>
    if hne : (avail yk).Nonempty then
      let η := (avail yk).min' hne
      let avail' := Function.update avail yk ((avail yk).erase η)
      if η ∈ G.miss κ φ x then
        ⟨F, η, F.length, steps + 1⟩
      else if stopColor = some η then
        ⟨F, η, F.length, steps + 1⟩
      else
        match nbrEdge G φ x η with
        | none => ⟨F, η, F.length, steps + 1⟩
        | some eNext =>
          if eNext ∈ F then
            ⟨F, η, F.idxOf eNext, steps + 1⟩
          else if hxNext : x ∈ G.ends eNext then
            vizingFanLoop G κ φ x stopColor fuel (F ++ [eNext]) (G.otherEnd hxNext) avail' (steps + 1)
          else
            ⟨F, η, F.length, steps + 1⟩
    else
      ⟨F, 0, F.length, steps⟩

/-- **Algorithm A.1 of [Dhawan24] (`FirstVizingFan`)**:
starts with `F = [e]`, `β(z) = M(φ, z)` for all `z`, and iterates up to `deg_G(x)` steps. -/
noncomputable def firstVizingFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) : FanOut E :=
  vizingFanLoop G κ φ x none (G.deg x) [e] (G.otherEnd hx) (fun z => G.miss κ φ z) 0

/-- **Algorithm A.2 of [Dhawan24] (`NextVizingFan`)**:
starts with `F = [e]`, `δ(y) = M(φ, y) \ {β}` and `δ(z) = M(φ, z)` for `z ≠ y`, stopping if
`η ∈ M(φ, x)`, `η = β`, or `nbr(η)` is already in `F`. -/
noncomputable def nextVizingFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) (β : ℕ) : FanOut E :=
  let y := G.otherEnd hx
  let δ₀ := Function.update (fun z => G.miss κ φ z) y ((G.miss κ φ y).erase β)
  vizingFanLoop G κ φ x (some β) (G.deg x) [e] y δ₀ 0

/-! ### Cursor-based fan models and exact equivalence -/

/-- Cursor-based `while`-loop matching `vizingFanLoop`: instead of storing sets `avail z`, keeps
a monotone pointer `cursor : V → ℕ` and selects the least color in `base z` strictly above
`cursor z`. -/
noncomputable def vizingFanCursorLoop [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (x : V) (base : V → Finset ℕ) (stopColor : Option ℕ) :
    ℕ → List E → V → (V → ℕ) → ℕ → FanOut E
  | 0, F, _, _, steps => ⟨F, 0, F.length, steps⟩
  | fuel + 1, F, yk, cursor, steps =>
    let S := (base yk).filter (cursor yk < ·)
    if hne : S.Nonempty then
      let η := S.min' hne
      let cursor' := Function.update cursor yk η
      if η ∈ G.miss κ φ x then
        ⟨F, η, F.length, steps + 1⟩
      else if stopColor = some η then
        ⟨F, η, F.length, steps + 1⟩
      else
        match nbrEdge G φ x η with
        | none => ⟨F, η, F.length, steps + 1⟩
        | some eNext =>
          if eNext ∈ F then
            ⟨F, η, F.idxOf eNext, steps + 1⟩
          else if hxNext : x ∈ G.ends eNext then
            vizingFanCursorLoop G κ φ x base stopColor fuel (F ++ [eNext]) (G.otherEnd hxNext)
              cursor' (steps + 1)
          else
            ⟨F, η, F.length, steps + 1⟩
    else
      ⟨F, 0, F.length, steps⟩

/-- Cursor-based version of `FirstVizingFan`. -/
noncomputable def firstVizingFanCursor [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) : FanOut E :=
  vizingFanCursorLoop G κ φ x (fun z => G.miss κ φ z) none (G.deg x) [e] (G.otherEnd hx)
    (fun _ => 0) 0

/-- Cursor-based version of `NextVizingFan`. -/
noncomputable def nextVizingFanCursor [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) (β : ℕ) : FanOut E :=
  let y := G.otherEnd hx
  let base := Function.update (fun z => G.miss κ φ z) y ((G.miss κ φ y).erase β)
  vizingFanCursorLoop G κ φ x base (some β) (G.deg x) [e] y (fun _ => 0) 0

/-- Core cursor invariant: removing the minimum element `m` from `{a ∈ S | c < a}` leaves
`{a ∈ S | m < a}`. -/
theorem filter_gt_erase_min' {S : Finset ℕ} {c : ℕ} (h : (S.filter (c < ·)).Nonempty) :
    (S.filter (c < ·)).erase ((S.filter (c < ·)).min' h) =
      S.filter ((S.filter (c < ·)).min' h < ·) := by
  let m := (S.filter (c < ·)).min' h
  have hm_mem : m ∈ S.filter (c < ·) := Finset.min'_mem _ h
  have hcm : c < m := (Finset.mem_filter.mp hm_mem).2
  ext a
  simp only [Finset.mem_erase, Finset.mem_filter]
  constructor
  · rintro ⟨ham, haS, hca⟩
    have hle : m ≤ a := Finset.min'_le _ a (Finset.mem_filter.mpr ⟨haS, hca⟩)
    exact ⟨haS, lt_of_le_of_ne hle (Ne.symm ham)⟩
  · rintro ⟨haS, hma⟩
    exact ⟨ne_of_gt hma, haS, lt_trans hcm hma⟩

theorem vizingFanCursorLoop_eq [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (x : V) (base : V → Finset ℕ) (stopColor : Option ℕ) :
    ∀ (fuel : ℕ) (F : List E) (yk : V) (avail : V → Finset ℕ) (cursor : V → ℕ) (steps : ℕ),
      (∀ z, avail z = (base z).filter (cursor z < ·)) →
      vizingFanCursorLoop G κ φ x base stopColor fuel F yk cursor steps =
        vizingFanLoop G κ φ x stopColor fuel F yk avail steps
  | 0, _, _, _, _, _, _ => rfl
  | fuel + 1, F, yk, avail, cursor, steps, hinv => by
    unfold vizingFanCursorLoop vizingFanLoop
    have hyk : avail yk = (base yk).filter (cursor yk < ·) := hinv yk
    by_cases hne : ((base yk).filter (cursor yk < ·)).Nonempty
    · have hne' : (avail yk).Nonempty := hyk ▸ hne
      simp only [hne, hne', ↓reduceDIte]
      have hmin : ((base yk).filter (cursor yk < ·)).min' hne = (avail yk).min' hne' := by
        congr 1; exact hyk.symm
      simp only [hmin]
      split_ifs with h1 h2
      · rfl
      · rfl
      · cases hnbr : nbrEdge G φ x ((avail yk).min' hne') with
        | none => rfl
        | some eNext =>
          dsimp only
          split_ifs with h3 h4
          · rfl
          · apply vizingFanCursorLoop_eq
            intro z
            by_cases hzy : z = yk
            · subst hzy
              simp only [Function.update_self, ← hmin]
              rw [hyk, filter_gt_erase_min' hne]
            · simp only [Function.update_of_ne hzy]
              exact hinv z
          · rfl
    · have hne' : ¬ (avail yk).Nonempty := hyk ▸ hne
      simp only [hne, hne', ↓reduceDIte]

/-- Cursor equivalence for `FirstVizingFan`: using a monotone cursor produces the exact same
output as maintaining and erasing from the sets `β(z)`. -/
theorem firstVizingFanCursor_eq [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) :
    firstVizingFanCursor G κ φ e hx = firstVizingFan G κ φ e hx := by
  apply vizingFanCursorLoop_eq
  intro z
  ext c
  simp only [Finset.mem_filter, iff_self_and]
  intro hc
  have := (EdgeGraph.mem_miss.mp hc).1.1
  omega

/-- Cursor equivalence for `NextVizingFan`: using a monotone cursor (skipping `β` at `y`) produces
the exact same output as maintaining and erasing from the sets `δ(z)`. -/
theorem nextVizingFanCursor_eq [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) {x : V} (hx : x ∈ G.ends e) (β : ℕ) :
    nextVizingFanCursor G κ φ e hx β = nextVizingFan G κ φ e hx β := by
  apply vizingFanCursorLoop_eq
  intro z
  ext c
  simp only [Finset.mem_filter, iff_self_and]
  intro hc
  by_cases hzy : z = G.otherEnd hx
  · subst hzy
    simp only [Function.update_self, Finset.mem_erase] at hc
    have := (EdgeGraph.mem_miss.mp hc.2).1.1
    omega
  · simp only [Function.update_of_ne hzy] at hc
    have := (EdgeGraph.mem_miss.mp hc).1.1
    omega

/-! ### Core fan shiftability and fan-or-prefix success lemmas -/

/-- A fan `F = (e₀, …, eₖ₋₁)` with pivot `x`, `φ(e₀) = ⊥`, and `φ(eᵢ₊₁) ∈ M(φ, yᵢ)` for all
`0 ≤ i < k - 1` is `φ`-shiftable (first paragraph of Lemma A.1, `vizing.tex:76-78`). -/
theorem isShiftable_of_fan_miss [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {x : V} {F : List E} (hF : IsFan G x F)
    (hstart : φ (chainStart F hF.1.nonempty) = none)
    (hmiss : ∀ (i : ℕ) (hi : i + 1 < F.length),
      ∃ c, φ F[i + 1] = some c ∧
        c ∈ G.miss κ φ (G.otherEnd (hF.2 F[i] (List.getElem_mem (by omega))))) :
    IsShiftable G κ φ F := by
  refine ⟨hF.1, hstart, ?_, ?_⟩
  · intro e he c hc
    by_cases heF : e ∈ F
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
      by_cases hlt : i + 1 < F.length
      · rw [shift_getElem_of_lt hF.1.nodup hlt] at hc
        exact hφ.1 _ (hF.1.edges_mem _ (List.getElem_mem hlt)) c hc
      · have hi_last : i = F.length - 1 := by omega
        have hgl : F[i] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1
        rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hc; simp at hc
    · rw [shift_of_not_mem heF] at hc
      exact hφ.1 e he c hc
  · intro e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂
    by_cases hwx : w = x
    · rcases hwx with rfl
      have hpre : ∀ e, e ∈ G.edges → w ∈ G.ends e → shift φ F e = some c →
          ∃ e', e' ∈ G.edges ∧ w ∈ G.ends e' ∧ φ e' = some c ∧
            ((e ∉ F ∧ e' = e) ∨ ∃ (i : ℕ) (hi : i + 1 < F.length), e = F[i] ∧ e' = F[i + 1]) := by
        intro e he hxe hce
        by_cases heF : e ∈ F
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heF
          by_cases hlt : i + 1 < F.length
          · rw [shift_getElem_of_lt hF.1.nodup hlt] at hce
            exact ⟨F[i + 1], hF.1.edges_mem _ (List.getElem_mem hlt),
              hF.2 _ (List.getElem_mem hlt), hce, Or.inr ⟨i, hlt, rfl, rfl⟩⟩
          · have hi_last : i = F.length - 1 := by omega
            have hgl : F[i] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1
            rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hce; simp at hce
        · rw [shift_of_not_mem heF] at hce
          exact ⟨e, he, hxe, hce, Or.inl ⟨heF, rfl⟩⟩
      obtain ⟨e₁', he₁', hx₁', hc₁', hcase₁⟩ := hpre e₁ he₁ hw₁ hc₁
      obtain ⟨e₂', he₂', hx₂', hc₂', hcase₂⟩ := hpre e₂ he₂ hw₂ hc₂
      have heq' : e₁' = e₂' := hφ.eq_of_mem_ends_color he₁' he₂' hx₁' hx₂' hc₁' hc₂'
      subst heq'
      rcases hcase₁ with ⟨h1not, rfl⟩ | ⟨i₁, hi₁, rfl, rfl⟩
      · rcases hcase₂ with ⟨_, rfl⟩ | ⟨i₂, hi₂, rfl, heq⟩
        · exact hne rfl
        · exact h1not (heq ▸ List.getElem_mem hi₂)
      · rcases hcase₂ with ⟨h2not, heq⟩ | ⟨i₂, hi₂, rfl, heq⟩
        · exact h2not (heq ▸ List.getElem_mem hi₁)
        · have hinj := List.nodup_iff_injective_getElem.mp hF.1.nodup
          have hfin := hinj (a₁ := ⟨i₁ + 1, hi₁⟩) (a₂ := ⟨i₂ + 1, hi₂⟩) heq
          have hi_eq : i₁ = i₂ := by have := congrArg Fin.val hfin; dsimp at this; omega
          exact hne (by simp [hi_eq])
    · have hnot_in_and_out : ∀ {e_in e_out : E}, e_in ∈ F → e_out ∉ F →
          e_out ∈ G.edges → w ∈ G.ends e_in → w ∈ G.ends e_out →
          shift φ F e_in = some c → shift φ F e_out = some c → False := by
        intro e_in e_out hin hout he_out hwin hwout hcin hcout
        rw [shift_of_not_mem hout] at hcout
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hin
        by_cases hlt : i + 1 < F.length
        · rw [shift_getElem_of_lt hF.1.nodup hlt] at hcin
          obtain ⟨c', hc', hcmiss⟩ := hmiss i hlt
          rw [hc'] at hcin
          have hcc : c' = c := Option.some.inj hcin
          subst hcc
          have hx_in : x ∈ G.ends F[i] := hF.2 _ (List.getElem_mem hi)
          have hw_eq : G.otherEnd hx_in = w := by
            have hs := (G.otherEnd_spec hx_in).symm
            have hw' : w ∈ s(x, G.otherEnd hx_in) := hs ▸ hwin
            rw [Sym2.mem_iff] at hw'
            exact (hw'.resolve_left hwx).symm
          exact (EdgeGraph.mem_miss.mp (hw_eq ▸ hcmiss)).2 e_out he_out hwout hcout
        · have hi_last : i = F.length - 1 := by omega
          have hgl : F[i] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1
          rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hcin; simp at hcin
      by_cases h1F : e₁ ∈ F <;> by_cases h2F : e₂ ∈ F
      · obtain ⟨i₁, hi₁, rfl⟩ := List.getElem_of_mem h1F
        obtain ⟨i₂, hi₂, rfl⟩ := List.getElem_of_mem h2F
        have hlt₁ : i₁ + 1 < F.length := by
          by_contra hge
          have hgl : F[i₁] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hc₁; simp at hc₁
        have hlt₂ : i₂ + 1 < F.length := by
          by_contra hge
          have hgl : F[i₂] = F.getLast hF.1.nonempty := by rw [List.getLast_eq_getElem]; congr 1; omega
          rw [hgl, shift_getLast hF.1.nodup hF.1.nonempty] at hc₂; simp at hc₂
        rw [shift_getElem_of_lt hF.1.nodup hlt₁] at hc₁
        rw [shift_getElem_of_lt hF.1.nodup hlt₂] at hc₂
        have heq := hφ.eq_of_mem_ends_color
          (hF.1.edges_mem _ (List.getElem_mem hlt₁)) (hF.1.edges_mem _ (List.getElem_mem hlt₂))
          (hF.2 _ (List.getElem_mem hlt₁)) (hF.2 _ (List.getElem_mem hlt₂)) hc₁ hc₂
        have hinj := List.nodup_iff_injective_getElem.mp hF.1.nodup
        have hfin := hinj (a₁ := ⟨i₁ + 1, hlt₁⟩) (a₂ := ⟨i₂ + 1, hlt₂⟩) heq
        have hi_eq : i₁ = i₂ := by have := congrArg Fin.val hfin; dsimp at this; omega
        exact hne (by simp [hi_eq])
      · exact hnot_in_and_out h1F h2F he₂ hw₁ hw₂ hc₁ hc₂
      · exact hnot_in_and_out h2F h1F he₁ hw₂ hw₁ hc₂ hc₁
      · rw [shift_of_not_mem h1F] at hc₁
        rw [shift_of_not_mem h2F] at hc₂
        exact hφ.2 e₁ he₁ e₂ he₂ hne ⟨w, hw₁, hw₂⟩ c hc₁ hc₂

/-- Any nonempty prefix `F.take j` of a fan built from missing colors is also `φ`-shiftable. -/
theorem isShiftable_take_of_fan_miss [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {x : V} {F : List E} (hF : IsFan G x F)
    (hstart : φ (chainStart F hF.1.nonempty) = none)
    (hmiss : ∀ (i : ℕ) (hi : i + 1 < F.length),
      ∃ c, φ F[i + 1] = some c ∧
        c ∈ G.miss κ φ (G.otherEnd (hF.2 F[i] (List.getElem_mem (by omega)))))
    {j : ℕ} (hj1 : 1 ≤ j) (hjle : j ≤ F.length) :
    IsShiftable G κ φ (F.take j) := by
  have hFj := hF.take hj1
  have hlen : (F.take j).length = j := by rw [List.length_take]; omega
  refine isShiftable_of_fan_miss hφ hFj ?_ ?_
  · have h0 : (F.take j)[0]'(List.length_pos_iff.mpr hFj.1.nonempty) =
        F[0]'(List.length_pos_iff.mpr hF.1.nonempty) := List.getElem_take
    rw [chainStart_eq_getElem_zero, h0, ← chainStart_eq_getElem_zero]
    exact hstart
  · intro i hi
    have hiF : i + 1 < F.length := by omega
    obtain ⟨c, hc1, hc2⟩ := hmiss i hiF
    have h1 : (F.take j)[i]'(by omega) = F[i]'(by omega) := List.getElem_take
    have h2 : (F.take j)[i + 1]'hi = F[i + 1]'hiF := List.getElem_take
    refine ⟨c, by rwa [h2], ?_⟩
    have hs : G.ends ((F.take j)[i]'(by omega)) =
        s(x, G.otherEnd (hF.2 (F[i]'(by omega)) (List.getElem_mem (by omega)))) := by
      rw [h1]; exact (G.otherEnd_spec _).symm
    rwa [G.otherEnd_eq_of_ends_eq _ hs]

/-- Core dichotomy of Lemmas A.1 and A.2 (`vizing.tex:98-120`):
when `F` repeats `e_j` with `φ(e_j) = β`, `y_{j-1} ≠ y_{k-1}`, `β ∈ M(φ, y_{k-1}) ∩ M(φ, y_{j-1})`,
and `α ∈ M(φ, x)`, `β ∉ M(φ, x)`:
both `F` and `F' = F|j` are `(φ, αβ)`-hopeful with `β` missing at their respective ends after
shifting, and at least one of `F` or `F'` is `(φ, αβ)`-successful. -/
theorem fan_or_prefix_successful [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ) {x : V} {F : List E} (hF : IsFan G x F)
    (hsh : IsShiftable G κ φ F) {j : ℕ} (hj1 : 1 ≤ j) (hjlt : j < F.length)
    (hsh' : IsShiftable G κ φ (F.take j))
    {α β : ℕ} (hαx : α ∈ G.miss κ φ x) (hβx : β ∉ G.miss κ φ x)
    (hcol_j : φ F[j] = some β)
    (hβ_end : β ∈ G.miss κ φ (fanVEnd G x F hF))
    (hβ_end' : β ∈ G.miss κ φ (fanVEnd G x (F.take j) (hF.take hj1)))
    (hne_ends : fanVEnd G x (F.take j) (hF.take hj1) ≠ fanVEnd G x F hF) :
    let F' := F.take j
    let hF' := hF.take hj1
    IsHopefulFan G κ φ α β x F ∧ IsHopefulFan G κ φ α β x F' ∧
    β ∈ G.miss κ (shift φ F) (fanVEnd G x F hF) ∧
    β ∈ G.miss κ (shift φ F') (fanVEnd G x F' hF') ∧
    (IsSuccessfulFan G κ φ α β x F ∨ IsSuccessfulFan G κ φ α β x F') := by
  intro F' hF'
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαx).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_end).1
  have hne_ab : α ≠ β := fun h => hβx (h ▸ hαx)
  let yk := fanVEnd G x F hF
  let yj := fanVEnd G x F' hF'
  have hhopF : IsHopefulFan G κ φ α β x F :=
    ⟨hF, hsh, hαIcc, hβIcc,
      (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab x).mpr (Or.inl hαx),
      (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab yk).mpr (Or.inr hβ_end)⟩
  have hhopF' : IsHopefulFan G κ φ α β x F' :=
    ⟨hF', hsh', hαIcc, hβIcc,
      (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab x).mpr (Or.inl hαx),
      (bicolorDeg_lt_two_iff hφ hαIcc hβIcc hne_ab yj).mpr (Or.inr hβ_end')⟩
  have hF'_last : chainEnd F' hF'.1.nonempty = F[j - 1]'(by omega) := by
    rw [chainEnd_eq_getElem_last]
    have hlen : F'.length = j := by rw [List.length_take]; omega
    simp only [F', hlen, List.getElem_take]
  have hβ_miss_yk : β ∈ G.miss κ (shift φ F) yk := by
    refine (mem_miss_shift_fan_of_ne hφ hF hβIcc).mpr ⟨Or.inl hβ_end, fun i hi hzi hcol => ?_⟩
    have heq := hφ.eq_of_mem_ends_color
      (hF.1.edges_mem _ (List.getElem_mem hi)) (hF.1.edges_mem _ (List.getElem_mem hjlt))
      (hF.2 _ (List.getElem_mem hi)) (hF.2 _ (List.getElem_mem hjlt)) hcol hcol_j
    have hinj := List.nodup_iff_injective_getElem.mp hF.1.nodup
    have hfin := hinj (a₁ := ⟨i + 1, hi⟩) (a₂ := ⟨j, hjlt⟩) heq
    have hi_eq : i = j - 1 := by have := congrArg Fin.val hfin; dsimp at this; omega
    subst hi_eq
    have h1 : G.ends F[j - 1] = s(x, yj) := by rw [← hF'_last]; exact (G.otherEnd_spec _).symm
    rw [h1, Sym2.mem_iff] at hzi
    rcases hzi with hxe | hye
    · exact fanVEnd_ne_pivot hF hxe
    · exact hne_ends hye.symm
  have hno_β_F' : ∀ (i : ℕ) (hi : i + 1 < F'.length), φ F'[i + 1] ≠ some β := by
    intro i hi hcol
    have hlen : F'.length = j := by rw [List.length_take]; omega
    have hilt : i + 1 < j := by omega
    simp only [F', List.getElem_take] at hcol
    have heq := hφ.eq_of_mem_ends_color
      (hF.1.edges_mem _ (List.getElem_mem (by omega))) (hF.1.edges_mem _ (List.getElem_mem hjlt))
      (hF.2 _ (List.getElem_mem (by omega))) (hF.2 _ (List.getElem_mem hjlt)) hcol hcol_j
    have hinj := List.nodup_iff_injective_getElem.mp hF.1.nodup
    have hfin := hinj (a₁ := ⟨i + 1, by omega⟩) (a₂ := ⟨j, hjlt⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hβ_miss_yj' : β ∈ G.miss κ (shift φ F') yj :=
    (mem_miss_shift_fan_of_ne hφ hF' hβIcc).mpr ⟨Or.inl hβ_end', fun i hi _ => hno_β_F' i hi⟩
  have hβ_miss_yk' : β ∈ G.miss κ (shift φ F') yk :=
    (mem_miss_shift_fan_of_ne hφ hF' hβIcc).mpr ⟨Or.inl hβ_end, fun i hi _ => hno_β_F' i hi⟩
  refine ⟨hhopF, hhopF', hβ_miss_yk, hβ_miss_yj', ?_⟩
  by_cases hsuccF : ¬ BicolorRelated G (shift φ F) α β x yk
  · exact Or.inl ⟨hhopF, hsuccF⟩
  · right
    push Not at hsuccF
    refine ⟨hhopF', ?_⟩
    obtain ⟨Q, hQ⟩ := hsuccF
    have hx_ne_yk : x ≠ yk := (fanVEnd_ne_pivot hF).symm
    have hQne : Q ≠ [] := by intro hnil; subst hnil; exact hx_ne_yk hQ.1.eq_of_nil
    have hαx_ψ : α ∈ G.miss κ (shift φ F) x := by rwa [miss_shift_fan_pivot hF hsh]
    have hmaxQ : G.IsMaxAltPathFrom κ (shift φ F) α β x yk Q :=
      ⟨hQ, fun hnil => absurd hnil hQne, fun _ => ⟨Or.inl hαx_ψ, Or.inr hβ_miss_yk⟩⟩
    have haltQ : EdgeGraph.AltColors (shift φ F) β α Q :=
      (hmaxQ.first_altColors_of_miss hαx_ψ hQne).1
    obtain ⟨vs, hw, hh, hl, hnodup⟩ := hQ.1
    have hvl := hw.1
    have hQpos : 0 < Q.length := List.length_pos_iff.mpr hQne
    have hv0 : vs[0]'(by omega) = x := walkVertices_head hw hh
    have hQ0_col : shift φ F Q[0] = some β := by simpa using haltQ 0 hQpos
    have hQ0_ends := hw.2 0 hQpos
    have hx_Q0 : x ∈ G.ends Q[0] := by rw [hQ0_ends.2, hv0]; exact Sym2.mem_mk_left _ _
    have hFjm1_col : shift φ F (F[j - 1]'(by omega)) = some β := by
      have hidx : j - 1 + 1 = j := by omega
      rw [shift_getElem_of_lt hF.1.nodup (by omega)]
      simpa only [hidx] using hcol_j
    have hQ0_eq : Q[0] = F[j - 1]'(by omega) :=
      hsh.shift_proper.eq_of_mem_ends_color hQ0_ends.1 (hF.1.edges_mem _ (List.getElem_mem (by omega)))
        hx_Q0 (hF.2 _ (List.getElem_mem (by omega))) hQ0_col hFjm1_col
    have hv1 : vs[1]'(by omega) = yj := by
      have hs1 : s(x, vs[1]'(by omega)) = s(x, yj) := by
        calc s(x, vs[1]'(by omega)) = s(vs[0]'(by omega), vs[1]'(by omega)) := by rw [hv0]
          _ = G.ends Q[0] := hQ0_ends.2.symm
          _ = G.ends (F[j - 1]'(by omega)) := by rw [hQ0_eq]
          _ = G.ends (chainEnd F' hF'.1.nonempty) := by rw [hF'_last]
          _ = s(x, yj) := (G.otherEnd_spec _).symm
      exact Sym2.congr_right.mp hs1
    have hQtail_ne : Q.tail ≠ [] := by
      intro hnil
      have hlen1 : Q.length = 1 := by
        cases Q with
        | nil => exact absurd rfl hQne
        | cons a t => simp at hnil; simp [hnil]
      have hyk_eq : vs[1]'(by omega) = yk := by
        have := walkVertices_last hw hl
        simpa [hlen1] using this
      exact hne_ends (hv1.symm.trans hyk_eq)
    have hQtail_not_x : ∀ e' ∈ Q.tail, x ∉ G.ends e' := by
      intro e' he' hxe'
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'
      have hi1 : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
      have hQt : Q.tail[i] = Q[i + 1] := List.getElem_tail hi
      rw [hQt, (hw.2 (i + 1) hi1).2, Sym2.mem_iff] at hxe'
      have hinj := List.nodup_iff_injective_getElem.mp hnodup
      rcases hxe' with h1 | h2
      · have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨i + 1, by omega⟩) (hv0.trans h1))
        dsimp at this; omega
      · have := congrArg Fin.val (hinj (a₁ := ⟨0, by omega⟩) (a₂ := ⟨i + 2, by omega⟩) (hv0.trans h2))
        dsimp at this; omega
    have hQtail_path : G.IsPathFrom yj yk Q.tail := by
      refine ⟨vs.tail, ⟨by simp [hvl]; omega, fun i hi => ?_⟩, ?_, ?_,
        hnodup.sublist (List.tail_sublist vs)⟩
      · have hi1 : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
        simp only [List.getElem_tail]
        exact hw.2 (i + 1) hi1
      · cases vs with
        | nil => simp at hvl
        | cons v0 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at hvl; omega
          | cons v1 rest' =>
            simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hv1
            simp [hv1]
      · cases vs with
        | nil => simp at hvl
        | cons v0 rest =>
          cases rest with
          | nil => simp only [List.length_cons, List.length_nil] at hvl; omega
          | cons v1 rest' =>
            simpa using hl
    have hQtail_alt : EdgeGraph.AltColors (shift φ F') α β Q.tail := by
      intro i hi
      have hi1 : i + 1 < Q.length := by simp only [List.length_tail] at hi; omega
      have hQt : Q.tail[i] = Q[i + 1] := List.getElem_tail hi
      have hnot_x : x ∉ G.ends Q.tail[i] := hQtail_not_x _ (List.getElem_mem hi)
      have hnot_F : Q.tail[i] ∉ F := fun hm => hnot_x (hF.2 _ hm)
      have hnot_F' : Q.tail[i] ∉ F' := fun hm => hnot_x (hF'.2 _ hm)
      rw [shift_of_not_mem hnot_F', ← shift_of_not_mem (φ := φ) hnot_F, hQt]
      have h := haltQ (i + 1) hi1
      by_cases hp : i % 2 = 0
      · have hp1 : (i + 1) % 2 = 1 := by omega
        simp only [hp1] at h; simpa [hp] using h
      · have hp1 : (i + 1) % 2 = 0 := by omega
        simp only [hp1, ↓reduceIte] at h; simpa [hp] using h
    have hmax_tail : G.IsMaxAltPathFrom κ (shift φ F') α β yj yk Q.tail :=
      ⟨⟨hQtail_path, Or.inl hQtail_alt⟩, fun h => absurd h hQtail_ne,
        fun _ => ⟨Or.inr hβ_miss_yj', Or.inr hβ_miss_yk'⟩⟩
    have hαx_ψ' : α ∈ G.miss κ (shift φ F') x := by rwa [miss_shift_fan_pivot hF' hsh']
    intro hrel
    have hEnd := (G.maxAltPath_eq_of_isMaxAltPathFrom hsh'.shift_proper hmax_tail).2
    have hEq := (bicolorRelated_iff_eq_maxAltPathEnd hsh'.shift_proper hαIcc hβIcc
      (fanVEnd_ne_pivot hF') (Or.inr hβ_miss_yj') (Or.inl hαx_ψ')).mp hrel.symm
    rw [hEnd] at hEq
    exact hx_ne_yk hEq

end Vizing.MSVA
