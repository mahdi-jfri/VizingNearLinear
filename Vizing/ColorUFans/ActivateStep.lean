module

public import Mathlib.Data.Finset.Card
public import Vizing.ColorUFans.ActivateDefs

/-!
# Single-step specification for `Activate-U-Fans` (Section 8.2 & Appendix A)

This file proves agreement of `activateUFansStepK` with `EdgeGraph.activateUFan`
(`activateUFansStepK_coloring_eq_activateUFan`) and establishes the single-step invariant
`activateUFansStepK_spec` (including the untouched-components / dead-edge invariant
`IsDeadABEdges`) for any loopless multigraph and arbitrary palette `[κ]`, together with the
`κ = Δ + 1` simple-graph specializations `activateUFansStep_coloring_eq_activateUFan` and
`activateUFansStep_spec`. The multi-step loop and Lemmas 8.9, 8.10 and Claim 8.11 are in
`Vizing/ColorUFans/Activate.lean`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-! ### Agreement with `activateUFan` and single-step specification (general palette `[κ]`) -/

/-- The coloring produced by `activateUFansStepK` equals `G.activateUFan κ st.coloring f`. -/
theorem activateUFansStepK_coloring_eq_activateUFan [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring) {f : UFan V E}
    (hf : G.IsUFan κ st.coloring f) :
    (G.activateUFansStepK κ st f).1.coloring = G.activateUFan κ st.coloring f := by
  have hα_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hiff : G.maxAltPathEnd κ st.coloring f.alpha f.beta f.center ≠ f.leaf₁ ↔
      G.maxAltPathEnd κ st.coloring f.alpha f.beta f.leaf₁ ≠ f.center :=
    not_congr (maxAltPathEnd_eq_iff hχ hα_Icc hβ_Icc
      (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1) (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1))
  dsimp only [activateUFansStepK, activateUFan]
  by_cases h1 : G.maxAltPathEnd κ st.coloring f.alpha f.beta f.center ≠ f.leaf₁
  · have h2 : G.maxAltPathEnd κ st.coloring f.alpha f.beta f.leaf₁ ≠ f.center := hiff.mp h1
    rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h,
        ite_eq_left_iff.mpr fun h => absurd h2 h]
  · have h2 : ¬ (G.maxAltPathEnd κ st.coloring f.alpha f.beta f.leaf₁ ≠ f.center) :=
      fun h => h1 (hiff.mpr h)
    rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1,
        ite_eq_right_iff.mpr fun h => absurd h h2]

/-- Complete single-step specification for `activateUFansStepK` on any loopless multigraph and
arbitrary palette `[κ]` (proving the induction step of Lemmas 8.9, 8.10 and Claim 8.11
simultaneously). -/
theorem activateUFansStepK_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α β : ℕ}
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring κ st.coloring)
    (hU : G.IsSeparableUFans κ st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    {D : Finset E} (hD : G.IsDeadABEdges st.coloring α β st.primed D)
    {f : UFan V E} (hfΦ : f ∈ st.primed) :
    let r := G.activateUFansStepK κ st f
    G.ExtendsToEdge κ st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ∈ G.uncolored st.coloring ∧
    G.IsSeparableUFans κ r.1.coloring r.1.ufans ∧
    IsPrimedDisjoint α β r.1.ufans r.1.primed ∧
    st.ufans.card - 2 ≤ r.1.ufans.card ∧ r.1.ufans.card ≤ st.ufans.card ∧
    st.primed.card - 3 ≤ r.1.primed.card ∧ r.1.primed.card < st.primed.card ∧
    G.colorCount r.1.coloring α + G.colorCount r.1.coloring β =
      G.colorCount st.coloring α + G.colorCount st.coloring β + 1 ∧
    ∃ D' : Finset E, G.IsDeadABEdges r.1.coloring α β r.1.primed D' ∧
      D.card < D'.card ∧ r.2.2 ≤ 2 * (D'.card - D.card) + 12 := by
  classical
  have hfU : f ∈ st.ufans := hΦ.1 hfΦ
  have hf : G.IsUFan κ st.coloring f := hU.isUFan hfU
  have hfpr : f.IsPrimed α β := hΦ.2.1 f hfΦ
  set χ := st.coloring
  set Pu := G.maxAltPath κ χ f.alpha f.beta f.center
  set z := G.maxAltPathEnd κ χ f.alpha f.beta f.center
  set useLeaf1 := z ≠ f.leaf₁
  set chosen := if useLeaf1 then f.leaf₁ else f.leaf₂
  set eChosen := if useLeaf1 then f.edge₁ else f.edge₂
  set Pchosen := G.maxAltPath κ χ f.alpha f.beta chosen
  set y := G.maxAltPathEnd κ χ f.alpha f.beta chosen
  set χ₁ := flipPath χ f.alpha f.beta Pchosen
  set χ' := Function.update χ₁ eChosen (some f.alpha)
  set U' := st.ufans.filter fun g => g ≠ f ∧ G.IsUFan κ χ' g
  set Φ' := st.primed.filter fun g => g ≠ f ∧ G.IsUFan κ χ' g ∧ z ∉ g.vertices
  -- Color-pair bridge `{f.alpha, f.beta} = {α, β}`.
  have hα'_Icc : f.alpha ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.1).1
  have hβ'_Icc : f.beta ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (mem_miss.mp hf.2.2.2.2.2.2.2.2.2.2.2.1).1
  have hAB_iff : ∀ χ₀ e, G.IsABEdge χ₀ f.alpha f.beta e ↔ G.IsABEdge χ₀ α β e := by
    intro χ₀ e
    rcases hfpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; unfold IsABEdge; exact and_congr_right fun _ => Or.comm
  have hmiss_ab_iff : ∀ χ₀ v, (f.alpha ∈ G.miss κ χ₀ v ∨ f.beta ∈ G.miss κ χ₀ v) ↔
      (α ∈ G.miss κ χ₀ v ∨ β ∈ G.miss κ χ₀ v) := by
    intro χ₀ v
    rcases hfpr with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2]; exact Or.comm
  -- Properties of `chosen` and `eChosen`.
  have hchosen_props : chosen ∈ f.vertices ∧ chosen ≠ f.center ∧ chosen ≠ z ∧
      eChosen ∈ f.edges ∧ eChosen ∈ G.edges ∧ G.ends eChosen = s(f.center, chosen) ∧
      χ eChosen = none ∧ f.beta ∈ G.miss κ χ chosen ∧ f.colorAt chosen = some f.beta := by
    dsimp only [chosen, eChosen, useLeaf1]
    by_cases h1 : z ≠ f.leaf₁
    · rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h1 h]
      exact ⟨by simp [UFan.vertices], hf.1.symm, h1.symm, by simp [UFan.edges],
        hf.2.2.2.2.1, hf.2.2.2.2.2.1, hf.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.1, hf.colorAt_leaf₁⟩
    · have hz1 : z = f.leaf₁ := not_not.mp h1
      rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h h1]
      exact ⟨by simp [UFan.vertices], hf.2.1.symm, by rw [hz1]; exact hf.2.2.1.symm,
        by simp [UFan.edges], hf.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.1,
        hf.2.2.2.2.2.2.2.2.2.1, hf.2.2.2.2.2.2.2.2.2.2.2.2, hf.colorAt_leaf₂⟩
  obtain ⟨hch_v, hch_ne_u, hch_ne_z, hech_f, hech_G, hech_ends, hech_none, hβ_ch, hcol_ch⟩ :=
    hchosen_props
  -- Maximal path specs for `Pu` and `Pchosen`, and their disjointness!
  have hPu : G.IsMaxAltPathFrom κ χ f.alpha f.beta f.center z Pu :=
    maxAltPath_spec hχ hα'_Icc hβ'_Icc (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1)
  have hPc : G.IsMaxAltPathFrom κ χ f.alpha f.beta chosen y Pchosen :=
    maxAltPath_spec hχ hα'_Icc hβ'_Icc (Or.inr hβ_ch)
  have hdisj_uc := hPu.disjoint_of_ne_endpoints hχ hPc hch_ne_u hch_ne_z
  have hy_ne_u : y ≠ f.center := hdisj_uc.2.2.1
  have hy_ne_z : y ≠ z := hdisj_uc.2.2.2
  -- Coloring extension via `activateUFan_extends`!
  have hact_eq : χ' = G.activateUFan κ χ f :=
    activateUFansStepK_coloring_eq_activateUFan hχ hf
  have hext : G.ExtendsToEdge κ χ χ' eChosen := by
    rw [hact_eq]
    have hiff : z ≠ f.leaf₁ ↔ G.maxAltPathEnd κ χ f.alpha f.beta f.leaf₁ ≠ f.center :=
      not_congr (maxAltPathEnd_eq_iff hχ hα'_Icc hβ'_Icc
        (Or.inl hf.2.2.2.2.2.2.2.2.2.2.1) (Or.inr hf.2.2.2.2.2.2.2.2.2.2.2.1))
    rcases activateUFan_extends hχ hf with ⟨h1, hE⟩ | ⟨h1, hE⟩
    · have hz1 : z ≠ f.leaf₁ := hiff.mpr h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_left_iff.mpr fun h => absurd hz1 h]
      exact hE
    · have hz1 : ¬ (z ≠ f.leaf₁) := fun h => hiff.mp h h1
      dsimp only [eChosen, useLeaf1]
      rw [ite_eq_right_iff.mpr fun h => absurd h hz1]
      exact hE
  have hχ₁ : G.IsPartialColoring κ χ₁ := hPc.flipPath_isPartialColoring hχ hα'_Icc hβ'_Icc
  have hχ' : G.IsPartialColoring κ χ' := hext.1
  have hech_uncol : eChosen ∈ G.uncolored χ := mem_uncolored.mpr ⟨hech_G, hech_none⟩
  -- Separability of `U'` and `IsPrimedDisjoint` for `Φ'`.
  have hU'_sep : G.IsSeparableUFans κ χ' U' := by
    refine IsSeparableUFans.of_fields ?_ ?_ ?_
    · intro g hg; exact (Finset.mem_filter.mp hg).2.2
    · intro g₁ hg₁ g₂ hg₂ hne
      exact hU.disjoint_edges (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1 hne
    · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
      exact hU.eq_of_colorAt (Finset.mem_filter.mp hg₁).1 (Finset.mem_filter.mp hg₂).1 hc₁ hc₂
  have hΦ'_spec : IsPrimedDisjoint α β U' Φ' := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_filter] at hg
      exact Finset.mem_filter.mpr ⟨hΦ.1 hg.1, hg.2.1, hg.2.2.1⟩
    · intro g hg; exact hΦ.2.1 g (Finset.mem_filter.mp hg).1
    · intro g₁ hg₁ g₂ hg₂ hne
      exact hΦ.2.2 g₁ (Finset.mem_filter.mp hg₁).1 g₂ (Finset.mem_filter.mp hg₂).1 hne
  -- Count removed u-fans from `U` (`≤ 2`, Claim 8.11) and from `Φ` (`≤ 3`, Lemma 8.9).
  let Urest := st.ufans.erase f
  let damOther : Finset (UFan V E) :=
    if Pchosen = [] then Urest.filter fun g => g.colorAt chosen = some f.alpha
    else Urest.filter fun g => ∃ c, g.colorAt y = some c ∧ c ∉ G.miss κ χ₁ y
  have hdamOther_le : damOther.card ≤ 1 := by
    dsimp only [damOther]
    split_ifs with hnil
    · rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      rw [Finset.mem_filter] at hg₁ hg₂
      exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
        hg₁.2 hg₂.2
    · rw [Finset.card_le_one]
      intro g₁ hg₁ g₂ hg₂
      rw [Finset.mem_filter] at hg₁ hg₂
      obtain ⟨c₁, hc₁, hnot₁⟩ := hg₁.2
      obtain ⟨c₂, hc₂, hnot₂⟩ := hg₂.2
      have hm₁ := IsUComponent.colorAt_mem_miss (g := .fan g₁) (hU.isUFan (Finset.mem_of_mem_erase hg₁.1)) hc₁
      have hm₂ := IsUComponent.colorAt_mem_miss (g := .fan g₂) (hU.isUFan (Finset.mem_of_mem_erase hg₂.1)) hc₂
      have hceq := hPc.eq_of_removed_miss_flipPath hχ hα'_Icc hβ'_Icc hm₁ hnot₁ hm₂ hnot₂
      exact hU.eq_of_colorAt (Finset.mem_of_mem_erase hg₁.1) (Finset.mem_of_mem_erase hg₂.1)
        hc₁ (hceq ▸ hc₂)
  have hUrest_cover : Urest \ U' ⊆ damOther := by
    intro g hg
    rw [Finset.mem_sdiff] at hg
    obtain ⟨hgRest, hgNotU'⟩ := hg
    have hgne : g ≠ f := (Finset.mem_erase.mp hgRest).1
    have hgU : g ∈ st.ufans := (Finset.mem_erase.mp hgRest).2
    have hgv := hU.isUFan hgU
    have hdam : G.IsDamaged κ χ' (.fan g) := fun hval' =>
      hgNotU' (Finset.mem_filter.mpr ⟨hgU, hgne, hval'⟩)
    rw [isDamaged_iff_of_valid (g := .fan g) hgv] at hdam
    rcases hdam with ⟨e, heg, hne_none⟩ | ⟨x, c, hgx, hnot_miss'⟩
    · have hene : e ≠ eChosen := fun heq =>
        Finset.disjoint_left.mp (hU.disjoint_edges hgU hfU hgne) heg (heq ▸ hech_f)
      have he_none : χ e = none := by
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
        rcases heg with rfl | rfl
        · exact hgv.2.2.2.2.2.2.1
        · exact hgv.2.2.2.2.2.2.2.2.2.1
      have : χ' e = none := by
        dsimp only [χ', χ₁]
        rw [Function.update_of_ne hene, flipPath_eq_none_iff]
        exact he_none
      exact absurd this hne_none
    · have hc_miss : c ∈ G.miss κ χ x := IsUComponent.colorAt_mem_miss (g := .fan g) hgv hgx
      by_cases hPnil : Pchosen = []
      · have hχ₁_eq : χ₁ = χ := by simp [χ₁, hPnil]
        have hx_in : x ∈ G.ends eChosen := by
          by_contra hnot
          have hm := miss_update_of_not_mem (G := G) (κ := κ) (χ := χ₁) hnot (some f.alpha)
          exact hnot_miss' (by
            rw [show χ' = Function.update χ₁ eChosen (some f.alpha) from rfl, hm, hχ₁_eq]
            exact hc_miss)
        have hc_eq : c = f.alpha := by
          by_contra hne_c
          have hmem' : c ∈ G.miss κ χ' x := by
            rw [mem_miss]
            refine ⟨(mem_miss.mp hc_miss).1, fun e he hxe => ?_⟩
            dsimp only [χ']
            by_cases hee : e = eChosen
            · subst hee; simp [Ne.symm hne_c]
            · rw [Function.update_of_ne hee, hχ₁_eq]
              exact (mem_miss.mp hc_miss).2 e he hxe
          exact hnot_miss' hmem'
        rw [hech_ends, Sym2.mem_iff] at hx_in
        rcases hx_in with rfl | rfl
        · exact absurd (hU.eq_of_colorAt hgU hfU hgx (hc_eq ▸ IsUFan.colorAt_center f)) hgne
        · simp only [damOther, hPnil, ↓reduceIte, Finset.mem_filter]
          exact ⟨hgRest, hc_eq ▸ hgx⟩
      · have hα_not_ch : f.alpha ∉ G.miss κ χ chosen := by
          intro hα_ch
          obtain ⟨halt, _⟩ := hPc.first_altColors_of_miss hα_ch hPnil
          have hpos : 0 < Pchosen.length := List.length_pos_iff.mpr hPnil
          obtain ⟨vs, hw, hh, _, _⟩ := hPc.1.1
          have hx0 : vs[0]'(by rw [hw.1]; omega) = chosen := by
            cases vs with
            | nil => simp at hh
            | cons a t => simpa using hh
          have he0 := hw.2 0 hpos
          have hx_e0 : chosen ∈ G.ends Pchosen[0] := by rw [he0.2, hx0]; exact Sym2.mem_mk_left _ _
          exact (mem_miss.mp hβ_ch).2 _ he0.1 hx_e0 (by simpa using halt 0 hpos)
        by_cases hm1 : c ∉ G.miss κ χ₁ x
        · obtain ⟨_, hx, _⟩ := hPc.mem_sdiff_miss_flipPath hχ hα'_Icc hβ'_Icc hc_miss hm1
          rcases hx with rfl | rfl
          · have hrm := hPc.miss_flipPath_start_of_miss_right hχ hα'_Icc hPnil hβ_ch
            have hceq : c = f.beta := by
              by_contra hne_c
              exact hm1 (by rw [hrm]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_c, hc_miss⟩))
            exact absurd (hU.eq_of_colorAt hgU hfU hgx (hceq ▸ hcol_ch)) hgne
          · simp only [damOther, hPnil, ↓reduceIte, Finset.mem_filter]
            exact ⟨hgRest, c, hgx, hm1⟩
        · push Not at hm1
          have hx_in : x ∈ G.ends eChosen := by
            by_contra hnot
            have hm := miss_update_of_not_mem (G := G) (κ := κ) (χ := χ₁) hnot (some f.alpha)
            exact hnot_miss' (by rw [show χ' = Function.update χ₁ eChosen (some f.alpha) from rfl, hm]; exact hm1)
          have hc_eq : c = f.alpha := by
            by_contra hne_c
            have hmem' : c ∈ G.miss κ χ' x := by
              rw [mem_miss]
              refine ⟨(mem_miss.mp hm1).1, fun e he hxe => ?_⟩
              dsimp only [χ']
              by_cases hee : e = eChosen
              · subst hee; simp [Ne.symm hne_c]
              · rw [Function.update_of_ne hee]
                exact (mem_miss.mp hm1).2 e he hxe
            exact hnot_miss' hmem'
          rw [hech_ends, Sym2.mem_iff] at hx_in
          rcases hx_in with rfl | rfl
          · exact absurd (hU.eq_of_colorAt hgU hfU hgx (hc_eq ▸ IsUFan.colorAt_center f)) hgne
          · exact absurd (hc_eq ▸ hc_miss) hα_not_ch
  have hU'_sub_Urest : U' ⊆ Urest := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hg).2.1, (Finset.mem_filter.mp hg).1⟩
  have hU_drop : st.ufans.card - 2 ≤ U'.card ∧ U'.card ≤ st.ufans.card := by
    have h1 : (Urest \ U').card + U'.card = Urest.card :=
      Finset.card_sdiff_add_card_eq_card hU'_sub_Urest
    have h2 : Urest.card = st.ufans.card - 1 := Finset.card_erase_of_mem hfU
    have h3 : (Urest \ U').card ≤ 1 := le_trans (Finset.card_le_card hUrest_cover) hdamOther_le
    omega
  -- Count removed u-fans from `Φ` (`≤ 3`, Lemma 8.9).
  let Φrest := st.primed.erase f
  let zFans := Φrest.filter fun g => z ∈ g.vertices
  have hzFans_le : zFans.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro g₁ hg₁ g₂ hg₂
    rw [Finset.mem_filter] at hg₁ hg₂
    by_contra hne
    exact Finset.disjoint_left.mp
      (hΦ.2.2 g₁ (Finset.mem_of_mem_erase hg₁.1) g₂ (Finset.mem_of_mem_erase hg₂.1) hne)
      hg₁.2 hg₂.2
  have hΦrest_cover : Φrest \ Φ' ⊆ damOther ∪ zFans := by
    intro g hg
    rw [Finset.mem_sdiff] at hg
    obtain ⟨hgRest, hgNotΦ'⟩ := hg
    have hgne : g ≠ f := (Finset.mem_erase.mp hgRest).1
    have hgΦ : g ∈ st.primed := (Finset.mem_erase.mp hgRest).2
    rw [Finset.mem_union]
    by_cases hzg : z ∈ g.vertices
    · exact Or.inr (Finset.mem_filter.mpr ⟨hgRest, hzg⟩)
    · left
      have hgNotU' : g ∉ U' := fun h =>
        hgNotΦ' (Finset.mem_filter.mpr ⟨hgΦ, hgne, (Finset.mem_filter.mp h).2.2, hzg⟩)
      exact hUrest_cover (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hgne, hΦ.1 hgΦ⟩, hgNotU'⟩)
  have hΦ'_sub_Φrest : Φ' ⊆ Φrest := fun g hg =>
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hg).2.1, (Finset.mem_filter.mp hg).1⟩
  have hΦ_drop : st.primed.card - 3 ≤ Φ'.card ∧ Φ'.card < st.primed.card := by
    have h1 : (Φrest \ Φ').card + Φ'.card = Φrest.card :=
      Finset.card_sdiff_add_card_eq_card hΦ'_sub_Φrest
    have h2 : Φrest.card = st.primed.card - 1 := Finset.card_erase_of_mem hfΦ
    have h3 : (Φrest \ Φ').card ≤ 2 :=
      le_trans (Finset.card_le_card hΦrest_cover)
        (le_trans (Finset.card_union_le _ _) (Nat.add_le_add hdamOther_le hzFans_le))
    have hpos : 0 < st.primed.card := Finset.card_pos.mpr ⟨f, hfΦ⟩
    omega
  -- Exact color count update: `m_α' + m_β' = m_α + m_β + 1`.
  have hcnt_ab : G.colorCount χ' α + G.colorCount χ' β =
      G.colorCount χ α + G.colorCount χ β + 1 := by
    have h1 : G.colorCount χ₁ f.alpha + G.colorCount χ₁ f.beta =
        G.colorCount χ f.alpha + G.colorCount χ f.beta :=
      colorCount_add_flipPath G χ hf.2.2.2.1 Pchosen
    have hech_none₁ : χ₁ eChosen = none :=
      (flipPath_eq_none_iff χ f.alpha f.beta Pchosen eChosen).mpr hech_none
    have h2a : G.colorClass χ' f.alpha = insert eChosen (G.colorClass χ₁ f.alpha) := by
      ext e
      simp only [mem_colorClass, Finset.mem_insert]
      by_cases hee : e = eChosen
      · subst hee; simp [χ', hech_G]
      · simp [χ', hee]
    have h2b : G.colorClass χ' f.beta = G.colorClass χ₁ f.beta := by
      ext e
      simp only [mem_colorClass]
      by_cases hee : e = eChosen
      · subst hee; simp [χ', hf.2.2.2.1, hech_none₁]
      · simp [χ', hee]
    have hnot_in : eChosen ∉ G.colorClass χ₁ f.alpha := by
      simp [mem_colorClass, hech_none₁]
    have h3 : G.colorCount χ' f.alpha + G.colorCount χ' f.beta =
        G.colorCount χ f.alpha + G.colorCount χ f.beta + 1 := by
      rw [colorCount, colorCount, h2a, h2b, Finset.card_insert_of_notMem hnot_in]
      change G.colorCount χ₁ f.alpha + 1 + G.colorCount χ₁ f.beta = _
      omega
    rcases hfpr with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [← ha, ← hb]; exact h3
    · rw [← ha, ← hb]; omega
  -- Construct `D' := D ∪ insert eChosen (Pu.toFinset ∪ Pchosen.toFinset)` and prove `IsDeadABEdges`!
  let Q := insert eChosen (Pu.toFinset ∪ Pchosen.toFinset)
  let D' := D ∪ Q
  have hD_f : ∀ e ∈ D, e ∉ Pu.toFinset ∧ e ∉ Pchosen.toFinset ∧ e ≠ eChosen := by
    have hD_ab' : G.IsDeadABEdges χ f.alpha f.beta st.primed D :=
      ⟨fun e he => (hAB_iff χ e).mpr (hD.1 e he), hD.2.1,
       fun e₁ he₁ e₂ he₂ hsh => hD.2.2 e₁ he₁ e₂ ((hAB_iff χ e₂).mp he₂) hsh⟩
    have hPu_disj := hPu.disjoint_dead hD_ab' (mem_ufanVertices.mpr ⟨f, hfΦ, by simp [UFan.vertices]⟩)
    have hPc_disj := hPc.disjoint_dead hD_ab' (mem_ufanVertices.mpr ⟨f, hfΦ, hch_v⟩)
    intro e he
    refine ⟨fun h => hPu_disj e (List.mem_toFinset.mp h) he,
      fun h => hPc_disj e (List.mem_toFinset.mp h) he, ?_⟩
    intro heq; subst heq
    rcases (hD.1 eChosen he).2 with h | h <;> rw [hech_none] at h <;> simp at h
  have hech_not_Pu : eChosen ∉ Pu.toFinset := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
    rcases hPu.1.2 with ha | hb
    · have hc := ha i hi; rw [heq, hech_none] at hc; simp at hc
    · have hc := hb i hi; rw [heq, hech_none] at hc; simp at hc
  have hech_not_Pc : eChosen ∉ Pchosen.toFinset := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
    rcases hPc.1.2 with ha | hb
    · have hc := ha i hi; rw [heq, hech_none] at hc; simp at hc
    · have hc := hb i hi; rw [heq, hech_none] at hc; simp at hc
  have hdisj_Pu_Pc : Disjoint Pu.toFinset Pchosen.toFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact hdisj_uc.2.1 e (List.mem_toFinset.mp h1) (List.mem_toFinset.mp h2)
  have hdisj_D_Q : Disjoint D Q := by
    rw [Finset.disjoint_left]
    intro e heD heQ
    simp only [Q, Finset.mem_insert, Finset.mem_union] at heQ
    have h := hD_f e heD
    rcases heQ with rfl | h1 | h2
    · exact h.2.2 rfl
    · exact h.1 h1
    · exact h.2.1 h2
  have hD'_card : D'.card = D.card + Pu.length + Pchosen.length + 1 := by
    have hQcard : Q.card = Pu.length + Pchosen.length + 1 := by
      dsimp only [Q]
      rw [Finset.card_insert_of_notMem (by simp [hech_not_Pu, hech_not_Pc]),
        Finset.card_union_of_disjoint hdisj_Pu_Pc,
        List.toFinset_card_of_nodup hPu.1.1.nodup,
        List.toFinset_card_of_nodup hPc.1.1.nodup]
    dsimp only [D']
    rw [Finset.card_union_of_disjoint hdisj_D_Q, hQcard]
    omega
  -- Prove `IsDeadABEdges G χ' α β Φ' D'`.
  have hD'_spec : G.IsDeadABEdges χ' α β Φ' D' := by
    obtain ⟨vsu, hwu, hhu, hlu, _⟩ := hPu.1.1
    obtain ⟨vsc, hwc, hhc, hlc, _⟩ := hPc.1.1
    have hvs_disj := hdisj_uc.1 vsu vsc hwu hhu hwc hhc
    have hmem_vsu_of_Pu : ∀ {e v}, e ∈ Pu → v ∈ G.ends e → v ∈ vsu := by
      intro e v he hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      rw [(hwu.2 i hi).2, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact List.getElem_mem _
    have hmem_vsc_of_Pc : ∀ {e v}, e ∈ Pchosen → v ∈ G.ends e → v ∈ vsc := by
      intro e v he hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
      rw [(hwc.2 i hi).2, Sym2.mem_iff] at hv
      rcases hv with rfl | rfl <;> exact List.getElem_mem _
    -- Property (1): every edge in `D'` is an `{α, β}`-edge under `χ'`.
    have hprop1 : ∀ e ∈ D', G.IsABEdge χ' α β e := by
      intro e he
      rw [← hAB_iff]
      rcases Finset.mem_union.mp he with heD | heQ
      · have hf' := hD_f e heD
        have hab := (hAB_iff χ e).mpr (hD.1 e heD)
        refine ⟨hab.1, ?_⟩
        dsimp only [χ', χ₁]
        rw [Function.update_of_ne hf'.2.2, flipPath_of_not_mem _ _ _ (fun h => hf'.2.1 (List.mem_toFinset.mpr h))]
        exact hab.2
      · simp only [Q, Finset.mem_insert, Finset.mem_union] at heQ
        rcases heQ with rfl | heu | hec
        · exact ⟨hech_G, Or.inl (by simp [χ'])⟩
        · have heu' : e ∈ Pu := List.mem_toFinset.mp heu
          have hene : e ≠ eChosen := fun h => hech_not_Pu (h ▸ heu)
          have hnotc : e ∉ Pchosen := fun h => hdisj_uc.2.1 e heu' h
          refine ⟨hPu.1.1.edges_mem heu', ?_⟩
          dsimp only [χ', χ₁]
          rw [Function.update_of_ne hene, flipPath_of_not_mem _ _ _ hnotc]
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem heu'
          rcases hPu.1.2 with ha | hb
          · have hc := ha i hi; split_ifs at hc <;> [exact Or.inl hc; exact Or.inr hc]
          · have hc := hb i hi; split_ifs at hc <;> [exact Or.inr hc; exact Or.inl hc]
        · have hec' : e ∈ Pchosen := List.mem_toFinset.mp hec
          have hene : e ≠ eChosen := fun h => hech_not_Pc (h ▸ hec)
          refine ⟨hPc.1.1.edges_mem hec', ?_⟩
          dsimp only [χ', χ₁]
          rw [Function.update_of_ne hene, flipPath_of_mem _ _ _ hec']
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hec'
          rcases hPc.1.2 with ha | hb
          · have hc := ha i hi
            split_ifs at hc
            · rw [hc, swapColor_some_left]; exact Or.inr rfl
            · rw [hc, swapColor_some_right]; exact Or.inl rfl
          · have hc := hb i hi
            split_ifs at hc
            · rw [hc, swapColor_some_right]; exact Or.inl rfl
            · rw [hc, swapColor_some_left]; exact Or.inr rfl
    -- Property (2): no endpoint of any edge in `D'` belongs to `ufanVertices Φ'`.
    have hprop2 : ∀ e ∈ D', ∀ v ∈ G.ends e, v ∉ ufanVertices Φ' := by
      intro e he v hve hvΦ'
      obtain ⟨g, hgΦ', hvg⟩ := mem_ufanVertices.mp hvΦ'
      have hgf := Finset.mem_filter.mp hgΦ'
      have hgΦ : g ∈ st.primed := hgf.1
      have hgne : g ≠ f := hgf.2.1
      have hgval' : G.IsUFan κ χ' g := hgf.2.2.1
      have hzg : z ∉ g.vertices := hgf.2.2.2
      have hdisj_gf : Disjoint g.vertices f.vertices := hΦ.2.2 g hgΦ f hfΦ hgne
      have hv_not_f : v ∉ f.vertices := fun h => Finset.disjoint_left.mp hdisj_gf hvg h
      have hvu : v ≠ f.center := fun h => hv_not_f (h ▸ by simp [UFan.vertices])
      have hvch : v ≠ chosen := fun h => hv_not_f (h ▸ hch_v)
      have hvz : v ≠ z := fun h => hzg (h ▸ hvg)
      have hv_miss' : f.alpha ∈ G.miss κ χ' v ∨ f.beta ∈ G.miss κ χ' v := by
        rw [hmiss_ab_iff]
        have hgpr : g.IsPrimed α β := hΦ.2.1 g hgΦ
        simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hvg
        rcases hvg with rfl | rfl | rfl
        · have hm := hgval'.2.2.2.2.2.2.2.2.2.2.1
          rcases hgpr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl (h1 ▸ hm); exact Or.inr (h1 ▸ hm)]
        · have hm := hgval'.2.2.2.2.2.2.2.2.2.2.2.1
          rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hm); exact Or.inl (h2 ▸ hm)]
        · have hm := hgval'.2.2.2.2.2.2.2.2.2.2.2.2
          rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr (h2 ▸ hm); exact Or.inl (h2 ▸ hm)]
      have hmiss_upd : G.miss κ χ' v = G.miss κ χ₁ v :=
        miss_update_of_not_mem (by rw [hech_ends, Sym2.mem_iff]; push Not; exact ⟨hvu, hvch⟩) _
      rcases Finset.mem_union.mp he with heD | heQ
      · exact hD.2.1 e heD v hve (mem_ufanVertices.mpr ⟨g, hgΦ, hvg⟩)
      · simp only [Q, Finset.mem_insert, Finset.mem_union] at heQ
        rcases heQ with rfl | heu | hec
        · rw [hech_ends, Sym2.mem_iff] at hve
          rcases hve with rfl | rfl <;> [exact hvu rfl; exact hvch rfl]
        · have hv_vsu : v ∈ vsu := hmem_vsu_of_Pu (List.mem_toFinset.mp heu) hve
          have hnot := hPu.not_miss_of_internal hwu hhu hlu hv_vsu hvu hvz
          have hvy : v ≠ y := fun h => hvs_disj v hv_vsu (h ▸ List.mem_of_getLast? hlc)
          have hm1 : G.miss κ χ₁ v = G.miss κ χ v := hPc.miss_flipPath_of_ne hvch hvy
          rw [hmiss_upd, hm1] at hv_miss'
          rcases hv_miss' with ha | hb <;> [exact hnot.1 ha; exact hnot.2 hb]
        · have hec' : e ∈ Pchosen := List.mem_toFinset.mp hec
          have hv_vsc : v ∈ vsc := hmem_vsc_of_Pc hec' hve
          by_cases hvy : v = y
          · subst hvy
            have hPne : Pchosen ≠ [] := List.ne_nil_of_mem hec'
            have hgv := hU.isUFan (hΦ.1 hgΦ)
            have hgpr : g.IsPrimed α β := hΦ.2.1 g hgΦ
            have hcg : ∃ c, (c = f.alpha ∨ c = f.beta) ∧ g.colorAt y = some c := by
              simp only [UFan.vertices, Finset.mem_insert, Finset.mem_singleton] at hvg
              rcases hvg with h | h | h
              · refine ⟨g.alpha, ?_, by rw [h]; exact IsUFan.colorAt_center g⟩
                rcases hgpr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rcases hfpr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
              · refine ⟨g.beta, ?_, by rw [h]; exact hgv.colorAt_leaf₁⟩
                rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hfpr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
              · refine ⟨g.beta, ?_, by rw [h]; exact hgv.colorAt_leaf₂⟩
                rcases hgpr with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rcases hfpr with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
            obtain ⟨c, hcab, hgc⟩ := hcg
            have hm_old : c ∈ G.miss κ χ y := IsUComponent.colorAt_mem_miss (g := .fan g) hgv hgc
            have hm_new : c ∈ G.miss κ χ₁ y := by
              rw [← hmiss_upd]; exact IsUComponent.colorAt_mem_miss (g := .fan g) hgval' hgc
            rcases hcab with rfl | rfl
            · have hrm := hPc.miss_flipPath_end_of_miss_left hχ hβ'_Icc hPne hm_old
              rw [hrm, Finset.mem_insert, Finset.mem_erase] at hm_new
              rcases hm_new with h | ⟨hne, _⟩
              · exact hf.2.2.2.1 h
              · exact hne rfl
            · have hrm := hPc.miss_flipPath_end_of_miss_right hχ hα'_Icc hPne hm_old
              rw [hrm, Finset.mem_insert, Finset.mem_erase] at hm_new
              rcases hm_new with h | ⟨hne, _⟩
              · exact hf.2.2.2.1 h.symm
              · exact hne rfl
          · have hnot := hPc.not_miss_of_internal hwc hhc hlc hv_vsc hvch hvy
            have hm1 : G.miss κ χ₁ v = G.miss κ χ v := hPc.miss_flipPath_of_ne hvch hvy
            rw [hmiss_upd, hm1] at hv_miss'
            rcases hv_miss' with ha | hb <;> [exact hnot.1 ha; exact hnot.2 hb]
    -- Property (3): `D'` is closed under adjacent `{α, β}`-edges under `χ'`.
    have hprop3 : ∀ e₁ ∈ D', ∀ e₂, G.IsABEdge χ' α β e₂ →
        (∃ v, v ∈ G.ends e₁ ∧ v ∈ G.ends e₂) → e₂ ∈ D' := by
      intro e₁ he₁ e₂ he₂ ⟨v, hv₁, hv₂⟩
      have he₂_ab' : G.IsABEdge χ' f.alpha f.beta e₂ := (hAB_iff χ' e₂).mpr he₂
      rcases Finset.mem_union.mp he₁ with he₁D | he₁Q
      · have he₂_ne : e₂ ≠ eChosen := by
          intro heq; subst heq
          rw [hech_ends, Sym2.mem_iff] at hv₂
          rcases hv₂ with rfl | rfl
          · exact hD.2.1 e₁ he₁D f.center hv₁ (mem_ufanVertices.mpr ⟨f, hfΦ, by simp [UFan.vertices]⟩)
          · exact hD.2.1 e₁ he₁D chosen hv₁ (mem_ufanVertices.mpr ⟨f, hfΦ, hch_v⟩)
        have he₂_not_Pc : e₂ ∉ Pchosen := by
          intro hmem
          have he₂_ab_old : G.IsABEdge χ α β e₂ := by
            rw [← hAB_iff]
            refine ⟨he₂.1, ?_⟩
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
            rcases hPc.1.2 with ha | hb
            · have hc := ha i hi; split_ifs at hc <;> [exact Or.inl hc; exact Or.inr hc]
            · have hc := hb i hi; split_ifs at hc <;> [exact Or.inr hc; exact Or.inl hc]
          exact (hD_f e₂ (hD.2.2 e₁ he₁D e₂ he₂_ab_old ⟨v, hv₁, hv₂⟩)).2.1 (List.mem_toFinset.mpr hmem)
        have he₂_old : G.IsABEdge χ α β e₂ := by
          refine ⟨he₂.1, ?_⟩
          have heq : χ' e₂ = χ e₂ := by
            dsimp only [χ', χ₁]
            rw [Function.update_of_ne he₂_ne, flipPath_of_not_mem _ _ _ he₂_not_Pc]
          rw [← heq]
          exact he₂.2
        exact Finset.mem_union_left _ (hD.2.2 e₁ he₁D e₂ he₂_old ⟨v, hv₁, hv₂⟩)
      · have hv_mem : v ∈ vsu ∨ v ∈ vsc := by
          simp only [Q, Finset.mem_insert, Finset.mem_union] at he₁Q
          rcases he₁Q with rfl | heu | hec
          · rw [hech_ends, Sym2.mem_iff] at hv₁
            rcases hv₁ with rfl | rfl
            · exact Or.inl (List.mem_of_head? hhu)
            · exact Or.inr (List.mem_of_head? hhc)
          · exact Or.inl (hmem_vsu_of_Pu (List.mem_toFinset.mp heu) hv₁)
          · exact Or.inr (hmem_vsc_of_Pc (List.mem_toFinset.mp hec) hv₁)
        by_cases he₂_eq : e₂ = eChosen
        · subst he₂_eq
          exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        · have hχ₁_e₂ : χ₁ e₂ = χ' e₂ := by
            dsimp only [χ']; rw [Function.update_of_ne he₂_eq]
          have he₂_ab₁ : G.IsABEdge χ₁ f.alpha f.beta e₂ := ⟨he₂_ab'.1, hχ₁_e₂.symm ▸ he₂_ab'.2⟩
          rcases hv_mem with hv_u | hv_c
          · have he₂_not_Pc : e₂ ∉ Pchosen := fun hmem =>
              hvs_disj v hv_u (hmem_vsc_of_Pc hmem hv₂)
            have he₂_ab_old : G.IsABEdge χ f.alpha f.beta e₂ := by
              refine ⟨he₂_ab'.1, ?_⟩
              have : χ e₂ = χ₁ e₂ := (flipPath_of_not_mem χ f.alpha f.beta he₂_not_Pc).symm
              rw [this]; exact he₂_ab₁.2
            have hmemPu : e₂ ∈ Pu := hPu.mem_of_mem_walkVertices_ab hχ hwu hhu hlu hv_u he₂_ab_old hv₂
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (List.mem_toFinset.mpr hmemPu)))
          · have hPc₁ := hPc.flipPath_isMaxAltPathFrom hχ hα'_Icc hβ'_Icc
            have hmemPc : e₂ ∈ Pchosen := hPc₁.mem_of_mem_walkVertices_ab hχ₁ hwc hhc hlc hv_c he₂_ab₁ hv₂
            exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (List.mem_toFinset.mpr hmemPc)))
    exact ⟨hprop1, hprop2, hprop3⟩
  have hsteps_le : Pu.length + 2 * Pchosen.length + 14 ≤ 2 * (D'.card - D.card) + 12 := by
    omega
  exact ⟨hext, hech_uncol, hU'_sep, hΦ'_spec, hU_drop.1, hU_drop.2, hΦ_drop.1, hΦ_drop.2,
    hcnt_ab, D', hD'_spec, by omega, hsteps_le⟩

/-! ### Simple-graph (`κ = Δ + 1`) specializations -/

/-- The coloring produced by `activateUFansStep` equals `G.activateUFan (Δ + 1) st.coloring f`. -/
theorem activateUFansStep_coloring_eq_activateUFan [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ : ℕ} {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring) {f : UFan V E}
    (hf : G.IsUFan (Δ + 1) st.coloring f) :
    (G.activateUFansStep Δ st f).1.coloring = G.activateUFan (Δ + 1) st.coloring f :=
  activateUFansStepK_coloring_eq_activateUFan hχ hf

/-- Complete single-step specification for `activateUFansStep` at palette size `Δ + 1`
(specialization of `activateUFansStepK_spec`). -/
theorem activateUFansStep_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {Δ α β : ℕ}
    {st : PrimeState V E}
    (hχ : G.IsPartialColoring (Δ + 1) st.coloring)
    (hU : G.IsSeparableUFans (Δ + 1) st.coloring st.ufans)
    (hΦ : IsPrimedDisjoint α β st.ufans st.primed)
    {D : Finset E} (hD : G.IsDeadABEdges st.coloring α β st.primed D)
    {f : UFan V E} (hfΦ : f ∈ st.primed) :
    let r := G.activateUFansStep Δ st f
    G.ExtendsToEdge (Δ + 1) st.coloring r.1.coloring r.2.1 ∧
    r.2.1 ∈ G.uncolored st.coloring ∧
    G.IsSeparableUFans (Δ + 1) r.1.coloring r.1.ufans ∧
    IsPrimedDisjoint α β r.1.ufans r.1.primed ∧
    st.ufans.card - 2 ≤ r.1.ufans.card ∧ r.1.ufans.card ≤ st.ufans.card ∧
    st.primed.card - 3 ≤ r.1.primed.card ∧ r.1.primed.card < st.primed.card ∧
    G.colorCount r.1.coloring α + G.colorCount r.1.coloring β =
      G.colorCount st.coloring α + G.colorCount st.coloring β + 1 ∧
    ∃ D' : Finset E, G.IsDeadABEdges r.1.coloring α β r.1.primed D' ∧
      D.card < D'.card ∧ r.2.2 ≤ 2 * (D'.card - D.card) + 12 :=
  activateUFansStepK_spec hχ hU hΦ hD hfΦ

end EdgeGraph

end Vizing
