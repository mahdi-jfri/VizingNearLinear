module

public import Mathlib.Data.List.Nodup
public import Vizing.Coloring.Flip

/-!
# General chain rotation for Vizing fans

This file isolates the reusable chain-rotation mechanism (`rotateChain` and
`IsValidRotationChain`) shared by multigraph Vizing fan rotation (`Vizing/Multi/MultiVizingFan.lean`)
and the multigraph Vizing chain construction (`Vizing/Multi/MultiVizingChain.lean`):

Given a center vertex `u`, a list of distinct leaf vertices `ws = [w_0, …, w_{ℓ-1}]` not
containing `u`, and edges `es = [e_0, …, e_{ℓ-1}]` with `ends e_t = s(u, w_t)`, `χ(e_0) = ⊥`, and
each `χ(e_{t+1}) = some c` with `c ∈ miss_χ(w_t)`:
* `rotateChain χ es` shifts colors by setting `χ(e_t) ← χ(e_{t+1})` for `t < ℓ - 1` and
  `χ(e_{ℓ-1}) ← ⊥`.
* It preserves `IsPartialColoring`, keeps `miss(u)` unchanged, frees `e_{ℓ-1}`, newly colors only
  `e_0` (when `ℓ > 1`), and removes from palettes only `χ(e_{t+1})` at `w_t` (`t < ℓ - 1`).
* `IsValidRotationChain.update_rotateChain_spec` combines rotation with assigning a common missing
  color of `u` and `w_{ℓ-1}` to `e_{ℓ-1}`, extending `χ` to `e_0`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- Rotate colors along a sequence of edges `es = [e_0, e_1, …, e_{ℓ-1}]`: set
`χ(e_0) ← χ(e_1), …, χ(e_{ℓ-2}) ← χ(e_{ℓ-1}), χ(e_{ℓ-1}) ← ⊥`, leaving all edges outside `es`
unchanged. -/
def rotateChain [DecidableEq E] (χ : E → Option ℕ) (es : List E) (e : E) : Option ℕ :=
  match es.idxOf? e with
  | some t =>
    if ht : t + 1 < es.length then χ (es[t + 1]'ht)
    else none
  | none => χ e

/-- A valid rotation chain `(ws, es)` centered at `u`: distinct edges `es = [e_0, …, e_{ℓ-1}]`
between `u` and distinct vertices `ws = [w_0, …, w_{ℓ-1}]` (all `≠ u`), with `χ(e_0) = none` and
each `χ(e_{t+1}) = some c` for a color `c ∈ miss_χ(w_t)`. -/
structure IsValidRotationChain [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ)
    (u : V) (ws : List V) (es : List E) : Prop where
  nonempty : es ≠ []
  length_eq : ws.length = es.length
  center_not_mem : u ∉ ws
  ws_nodup : ws.Nodup
  edges_mem : ∀ (t : ℕ) (ht : t < es.length),
    es[t] ∈ G.edges ∧ G.ends es[t] = s(u, ws[t]'(by omega))
  first_uncolored : χ (es[0]'(List.length_pos_iff.mpr nonempty)) = none
  step_miss : ∀ (t : ℕ) (ht : t + 1 < es.length),
    ∃ c, χ es[t + 1] = some c ∧ c ∈ G.miss κ χ (ws[t]'(by omega))

theorem IsValidRotationChain.es_nodup [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) : es.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b heq
  dsimp only at heq
  have h1 := (hc.edges_mem a.1 a.2).2
  have h2 := (hc.edges_mem b.1 b.2).2
  rw [heq] at h1
  have hlen := hc.length_eq
  have hv : ws[a.1]'(by omega) = ws[b.1]'(by omega) := Sym2.congr_right.mp (h1.symm.trans h2)
  have hinj := List.nodup_iff_injective_getElem.mp hc.ws_nodup
  have hfin := hinj (a₁ := ⟨a.1, by omega⟩) (a₂ := ⟨b.1, by omega⟩) hv
  exact Fin.ext (by simpa using congrArg Fin.val hfin)

private theorem idxOf?_getElem_of_nodup' {α : Type*} [DecidableEq α] {l : List α}
    (hnodup : l.Nodup) {r : ℕ} (hr : r < l.length) : l.idxOf? l[r] = some r := by
  rw [List.idxOf?_eq_some_iff]
  refine ⟨hr, by simp, fun j hj heq => ?_⟩
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨r, hr⟩) heq
  have hval : j = r := by simpa using congrArg Fin.val hfin
  omega

theorem rotateChain_of_not_mem [DecidableEq E] (χ : E → Option ℕ) (es : List E) {e : E}
    (he : e ∉ es) : rotateChain χ es e = χ e := by
  have hnone : es.idxOf? e = none := List.idxOf?_eq_none_iff.mpr he
  simp [rotateChain, hnone]

theorem rotateChain_getElem_lt [DecidableEq E] (χ : E → Option ℕ) {es : List E}
    (hnodup : es.Nodup) {t : ℕ} (ht : t + 1 < es.length) :
    rotateChain χ es (es[t]'(by omega)) = χ es[t + 1] := by
  have hidx := idxOf?_getElem_of_nodup' hnodup (by omega : t < es.length)
  simp [rotateChain, hidx, ht]

theorem rotateChain_getElem_last [DecidableEq E] (χ : E → Option ℕ) {es : List E}
    (hnodup : es.Nodup) (hne : es ≠ []) :
    rotateChain χ es (es[es.length - 1]'(by have := List.length_pos_iff.mpr hne; omega)) = none := by
  have hpos : 0 < es.length := List.length_pos_iff.mpr hne
  have hidx := idxOf?_getElem_of_nodup' hnodup (by omega : es.length - 1 < es.length)
  have hnot : ¬ (es.length - 1 + 1 < es.length) := by omega
  simp [rotateChain, hidx, hnot]

theorem rotateChain_getLast [DecidableEq E] (χ : E → Option ℕ) {es : List E}
    (hnodup : es.Nodup) (hne : es ≠ []) :
    rotateChain χ es (es.getLast hne) = none := by
  rw [List.getLast_eq_getElem hne]
  exact rotateChain_getElem_last χ hnodup hne

theorem rotateChain_singleton [DecidableEq E] {χ : E → Option ℕ} {e₀ : E}
    (hnone : χ e₀ = none) : rotateChain χ [e₀] = χ := by
  funext e
  by_cases he : e = e₀
  · subst he; simp [rotateChain, hnone]
  · exact rotateChain_of_not_mem χ [e₀] (by simp [he])

theorem IsValidRotationChain.rotateChain_isPartialColoring [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {u : V} {ws : List V} {es : List E} (hc : G.IsValidRotationChain κ χ u ws es) :
    G.IsPartialColoring κ (rotateChain χ es) := by
  have hnodup := hc.es_nodup
  have hlen := hc.length_eq
  refine ⟨?_, ?_⟩
  · intro e he c hce
    by_cases hmem : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
      by_cases hlt : t + 1 < es.length
      · rw [rotateChain_getElem_lt χ hnodup hlt] at hce
        exact hχ.1 _ (hc.edges_mem (t + 1) hlt).1 c hce
      · have hteq : t = es.length - 1 := by omega
        subst hteq
        rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hce
        simp at hce
    · rw [rotateChain_of_not_mem _ _ hmem] at hce
      exact hχ.1 e he c hce
  · intro e₁ he₁ e₂ he₂ hne ⟨z, hz₁, hz₂⟩ c hc₁ hc₂
    have hchanged : ∀ {t : ℕ} (ht : t + 1 < es.length) {e' : E}
        (he' : e' ∈ G.edges) (hne' : es[t]'(by omega) ≠ e')
        (hz_t : z ∈ G.ends (es[t]'(by omega))) (hz' : z ∈ G.ends e') {col : ℕ},
        χ es[t + 1] = some col → rotateChain χ es e' = some col → False := by
      intro t ht e' he' hne' hz_t hz' col hct hc'
      have hmt := hc.edges_mem t (by omega)
      rw [hmt.2, Sym2.mem_iff] at hz_t
      rcases hz_t with hzu | hzw
      · subst hzu
        have hmt1 := hc.edges_mem (t + 1) ht
        have hu1 : z ∈ G.ends es[t + 1] := by rw [hmt1.2]; exact Sym2.mem_mk_left _ _
        by_cases hmem' : e' ∈ es
        · obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hmem'
          by_cases hslt : s + 1 < es.length
          · rw [rotateChain_getElem_lt χ hnodup hslt] at hc'
            have hms1 := hc.edges_mem (s + 1) hslt
            have hus1 : z ∈ G.ends es[s + 1] := by rw [hms1.2]; exact Sym2.mem_mk_left _ _
            have heq := hχ.eq_of_mem_ends_color hms1.1 hmt1.1 hus1 hu1 hc' hct
            have hinj := List.nodup_iff_injective_getElem.mp hnodup
            have hfin := hinj (a₁ := ⟨s + 1, hslt⟩) (a₂ := ⟨t + 1, ht⟩) heq
            have hval : s + 1 = t + 1 := by simpa using congrArg Fin.val hfin
            have hst : s = t := by omega
            subst hst; exact hne' rfl
          · have hseq : s = es.length - 1 := by omega
            subst hseq
            rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hc'
            simp at hc'
        · rw [rotateChain_of_not_mem _ _ hmem'] at hc'
          have hne_t1 : e' ≠ es[t + 1] := fun h => hmem' (h ▸ List.getElem_mem ht)
          exact hχ.2 e' he' _ hmt1.1 hne_t1 ⟨z, hz', hu1⟩ col hc' hct
      · subst hzw
        have hnot_mem' : e' ∉ es := by
          intro hmem'
          obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hmem'
          have hms := hc.edges_mem s hs
          rw [hms.2, Sym2.mem_iff] at hz'
          rcases hz' with hwu | hww
          · exact hc.center_not_mem (hwu ▸ List.getElem_mem (by omega))
          · have hinj := List.nodup_iff_injective_getElem.mp hc.ws_nodup
            have hfin := hinj (a₁ := ⟨t, by omega⟩) (a₂ := ⟨s, by omega⟩) hww
            have hts : t = s := by simpa using congrArg Fin.val hfin
            subst hts; exact hne' rfl
        rw [rotateChain_of_not_mem _ _ hnot_mem'] at hc'
        obtain ⟨c₀, hc₀, hmiss⟩ := hc.step_miss t ht
        rw [hct] at hc₀
        have hceq : col = c₀ := Option.some.inj hc₀
        subst hceq
        exact (mem_miss.mp hmiss).2 e' he' hz' hc'
    by_cases h1 : e₁ ∈ es
    · obtain ⟨t₁, ht₁, rfl⟩ := List.getElem_of_mem h1
      by_cases hlt1 : t₁ + 1 < es.length
      · rw [rotateChain_getElem_lt χ hnodup hlt1] at hc₁
        exact hchanged hlt1 he₂ hne hz₁ hz₂ hc₁ hc₂
      · have hteq1 : t₁ = es.length - 1 := by omega
        subst hteq1
        rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hc₁
        simp at hc₁
    · rw [rotateChain_of_not_mem _ _ h1] at hc₁
      by_cases h2 : e₂ ∈ es
      · obtain ⟨t₂, ht₂, rfl⟩ := List.getElem_of_mem h2
        by_cases hlt2 : t₂ + 1 < es.length
        · rw [rotateChain_getElem_lt χ hnodup hlt2] at hc₂
          exact hchanged hlt2 he₁ hne.symm hz₂ hz₁ hc₂
            (by rw [rotateChain_of_not_mem _ _ h1]; exact hc₁)
        · have hteq2 : t₂ = es.length - 1 := by omega
          subst hteq2
          rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hc₂
          simp at hc₂
      · rw [rotateChain_of_not_mem _ _ h2] at hc₂
        exact hχ.2 e₁ he₁ e₂ he₂ hne ⟨z, hz₁, hz₂⟩ c hc₁ hc₂

theorem IsValidRotationChain.miss_rotateChain_center [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) :
    G.miss κ (rotateChain χ es) u = G.miss κ χ u := by
  have hnodup := hc.es_nodup
  ext c
  simp only [mem_miss]
  refine and_congr_right fun _ => ⟨fun h e he hu hce => ?_, fun h e he hu hce => ?_⟩
  · by_cases hmem : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
      cases t with
      | zero => rw [hc.first_uncolored] at hce; simp at hce
      | succ s =>
        have hms := hc.edges_mem s (by omega)
        have hus : u ∈ G.ends (es[s]'(by omega)) := by rw [hms.2]; exact Sym2.mem_mk_left _ _
        exact h _ hms.1 hus (by rw [rotateChain_getElem_lt χ hnodup ht]; exact hce)
    · exact h e he hu (by rw [rotateChain_of_not_mem _ _ hmem]; exact hce)
  · by_cases hmem : e ∈ es
    · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
      by_cases hlt : t + 1 < es.length
      · rw [rotateChain_getElem_lt χ hnodup hlt] at hce
        have hmt1 := hc.edges_mem (t + 1) hlt
        have hu1 : u ∈ G.ends es[t + 1] := by rw [hmt1.2]; exact Sym2.mem_mk_left _ _
        exact h _ hmt1.1 hu1 hce
      · have hteq : t = es.length - 1 := by omega
        subst hteq
        rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hce
        simp at hce
    · rw [rotateChain_of_not_mem _ _ hmem] at hce
      exact h e he hu hce

theorem IsValidRotationChain.rotateChain_newly_colored [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) {e : E}
    (hnone : χ e = none) (hsome : rotateChain χ es e ≠ none) :
    e = es[0]'(List.length_pos_iff.mpr hc.nonempty) := by
  by_cases hmem : e ∈ es
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    cases t with
    | zero => rfl
    | succ s =>
      obtain ⟨c, hcs, _⟩ := hc.step_miss s ht
      rw [hnone] at hcs; simp at hcs
  · rw [rotateChain_of_not_mem _ _ hmem] at hsome
    exact absurd hnone hsome

theorem IsValidRotationChain.rotateChain_colored_preserved [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) {e : E}
    (hne : e ≠ es.getLast hc.nonempty) (hsome : χ e ≠ none) :
    rotateChain χ es e ≠ none := by
  have hnodup := hc.es_nodup
  by_cases hmem : e ∈ es
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
    by_cases hlt : t + 1 < es.length
    · rw [rotateChain_getElem_lt χ hnodup hlt]
      obtain ⟨c, hct, _⟩ := hc.step_miss t hlt
      rw [hct]; exact Option.some_ne_none _
    · have hteq : t = es.length - 1 := by omega
      subst hteq
      exact absurd (List.getLast_eq_getElem hc.nonempty).symm hne
  · rw [rotateChain_of_not_mem _ _ hmem]
    exact hsome

theorem IsValidRotationChain.mem_sdiff_miss_rotateChain [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) {z : V} {c : ℕ}
    (hmiss : c ∈ G.miss κ χ z) (hnot : c ∉ G.miss κ (rotateChain χ es) z) :
    ∃ (t : ℕ) (ht : t + 1 < es.length),
      z = ws[t]'(by have := hc.length_eq; omega) ∧ χ es[t + 1] = some c := by
  have hnodup := hc.es_nodup
  have hbounds := (mem_miss.mp hmiss).1
  obtain ⟨e, he, hze, hce⟩ := exists_edge_of_not_mem_miss (Finset.mem_Icc.mpr hbounds) hnot
  have hmem : e ∈ es := by
    by_contra hnot_mem
    rw [rotateChain_of_not_mem _ _ hnot_mem] at hce
    exact (mem_miss.mp hmiss).2 e he hze hce
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
  by_cases hlt : t + 1 < es.length
  · rw [rotateChain_getElem_lt χ hnodup hlt] at hce
    have hmt := hc.edges_mem t ht
    rw [hmt.2, Sym2.mem_iff] at hze
    rcases hze with rfl | rfl
    · rw [hc.miss_rotateChain_center] at hnot
      exact absurd hmiss hnot
    · exact ⟨t, hlt, rfl, hce⟩
  · have hteq : t = es.length - 1 := by omega
    subst hteq
    rw [rotateChain_getElem_last χ hnodup hc.nonempty] at hce
    simp at hce

theorem IsValidRotationChain.miss_subset_rotateChain_last [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} {u : V} {ws : List V} {es : List E}
    (hc : G.IsValidRotationChain κ χ u ws es) :
    G.miss κ χ (ws[ws.length - 1]'(by
      have := List.length_pos_iff.mpr hc.nonempty; have := hc.length_eq; omega)) ⊆
    G.miss κ (rotateChain χ es) (ws[ws.length - 1]'(by
      have := List.length_pos_iff.mpr hc.nonempty; have := hc.length_eq; omega)) := by
  intro c hmiss
  by_contra hnot
  obtain ⟨t, ht, hzw, _⟩ := hc.mem_sdiff_miss_rotateChain hmiss hnot
  have hinj := List.nodup_iff_injective_getElem.mp hc.ws_nodup
  have hpos : 0 < es.length := List.length_pos_iff.mpr hc.nonempty
  have hlen := hc.length_eq
  have hfin := hinj (a₁ := ⟨ws.length - 1, by omega⟩) (a₂ := ⟨t, by omega⟩) hzw
  have hval : ws.length - 1 = t := by simpa using congrArg Fin.val hfin
  omega

/-- Rotating a valid chain `(ws, es)` and assigning a common missing color `c` of `u` and
`ws.getLast` to `es.getLast` extends `χ` to `es[0]`, with exact edge and palette changes. -/
theorem IsValidRotationChain.update_rotateChain_spec [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {u : V} {ws : List V} {es : List E} (hc : G.IsValidRotationChain κ χ u ws es)
    {c : ℕ} (hcu : c ∈ G.miss κ χ u)
    (hcw : c ∈ G.miss κ χ (ws[ws.length - 1]'(by
      have := List.length_pos_iff.mpr hc.nonempty; have := hc.length_eq; omega))) :
    let χ' := Function.update (rotateChain χ es) (es.getLast hc.nonempty) (some c)
    G.ExtendsToEdge κ χ χ' (es[0]'(List.length_pos_iff.mpr hc.nonempty)) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = es[0]'(List.length_pos_iff.mpr hc.nonempty)) ∧
    (∀ z d, d ∈ G.miss κ χ z → d ∉ G.miss κ χ' z →
      (z = u ∧ d = c) ∨
      (z = ws[ws.length - 1]'(by
        have := List.length_pos_iff.mpr hc.nonempty; have := hc.length_eq; omega) ∧ d = c) ∨
      ∃ (t : ℕ) (ht : t + 1 < es.length),
        z = ws[t]'(by have := hc.length_eq; omega) ∧ χ es[t + 1] = some d) := by
  have hpos : 0 < es.length := List.length_pos_iff.mpr hc.nonempty
  have hlen := hc.length_eq
  have hnodup := hc.es_nodup
  let χrot := rotateChain χ es
  let elast := es.getLast hc.nonempty
  let wlast := ws[ws.length - 1]'(by omega)
  have hrot_col : G.IsPartialColoring κ χrot := hc.rotateChain_isPartialColoring hχ
  have hcu_rot : c ∈ G.miss κ χrot u := by
    dsimp only [χrot]; rw [hc.miss_rotateChain_center]; exact hcu
  have hcw_rot : c ∈ G.miss κ χrot wlast := hc.miss_subset_rotateChain_last hcw
  have hmlast : elast ∈ G.edges ∧ G.ends elast = s(u, wlast) := by
    have h1 := hc.edges_mem (es.length - 1) (by omega)
    have hge : elast = es[es.length - 1]'(by omega) := List.getLast_eq_getElem hc.nonempty
    have hgw : wlast = ws[es.length - 1]'(by omega) := by
      dsimp only [wlast]; congr 1; omega
    rw [hge, hgw]; exact h1
  have hχ'_col : G.IsPartialColoring κ (Function.update χrot elast (some c)) :=
    hrot_col.update_some hmlast.1 hmlast.2 hcu_rot hcw_rot
  refine ⟨⟨hχ'_col, ?_, ?_⟩, ?_, ?_⟩
  · intro e he
    rw [Finset.mem_singleton] at he; subst he
    by_cases hlen1 : es.length = 1
    · have h0last : (es[0]'hpos) = elast := by
        dsimp only [elast]; rw [List.getLast_eq_getElem hc.nonempty]; congr 1; omega
      rw [h0last]; simp [elast]
    · have hne : (es[0]'hpos) ≠ elast := by
        dsimp only [elast]; rw [List.getLast_eq_getElem hc.nonempty]
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnodup
        have hfin := hinj (a₁ := ⟨0, hpos⟩) (a₂ := ⟨es.length - 1, by omega⟩) heq
        have hval : 0 = es.length - 1 := by simpa using congrArg Fin.val hfin
        omega
      rw [Function.update_of_ne hne]
      change rotateChain χ es (es[0]'hpos) ≠ none
      rw [rotateChain_getElem_lt χ hnodup (by omega : 0 + 1 < es.length)]
      obtain ⟨c₁, hc₁, _⟩ := hc.step_miss 0 (by omega)
      rw [hc₁]; exact Option.some_ne_none _
  · intro e _ hne
    by_cases he : e = elast
    · subst he; simp [elast]
    · rw [Function.update_of_ne he]
      exact hc.rotateChain_colored_preserved he hne
  · intro e hnone hsome
    by_cases he : e = elast
    · subst he
      by_cases hlen1 : es.length = 1
      · dsimp only [elast]; rw [List.getLast_eq_getElem hc.nonempty]; congr 1; omega
      · have hge : elast = es[es.length - 1]'(by omega) := List.getLast_eq_getElem hc.nonempty
        have hlt : (es.length - 2) + 1 < es.length := by omega
        obtain ⟨c₁, hc₁, _⟩ := hc.step_miss (es.length - 2) hlt
        have hidx : es.length - 2 + 1 = es.length - 1 := by omega
        simp only [hidx] at hc₁
        rw [hge] at hnone
        rw [hnone] at hc₁; simp at hc₁
    · rw [Function.update_of_ne he] at hsome
      exact hc.rotateChain_newly_colored hnone hsome
  · intro z d hd hd'
    by_cases hd_rot : d ∈ G.miss κ χrot z
    · have hbounds := (mem_miss.mp hd_rot).1
      obtain ⟨e, he, hze, hde⟩ := exists_edge_of_not_mem_miss (Finset.mem_Icc.mpr hbounds) hd'
      have hee : e = elast := by
        by_contra hne
        rw [Function.update_of_ne hne] at hde
        exact (mem_miss.mp hd_rot).2 e he hze hde
      subst hee
      simp only [elast, Function.update_self, Option.some.injEq] at hde
      have hdeq : d = c := hde.symm
      rw [hmlast.2, Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact Or.inl ⟨rfl, hdeq⟩
      · exact Or.inr (Or.inl ⟨rfl, hdeq⟩)
    · exact Or.inr (Or.inr (hc.mem_sdiff_miss_rotateChain hd hd_rot))

end EdgeGraph

end Vizing
