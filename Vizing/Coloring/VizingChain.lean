module

public import Vizing.Coloring.VizingFan

/-!
# Vizing chains, Algorithm 3 (`Vizing`), and Lemma 4.2 (Section 4)

This file formalizes the second half of Section 4 (`prelim.tex`, lines 51–89) of
S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3):

* `vizingPath` and `vizingPathEnd`: the alternating path `Vizing-Path(F)` considered by
  Algorithm 3 (empty when `F` is trivial, otherwise the maximal `{α, c_k}`-alternating path
  starting at the center `u`).
* `vizing` (**Algorithm 3, `Vizing(F)`**): Lean model following the paper's listing and proof of
  Lemma 4.2, returning the extended coloring `χ'` and the model step count.
* **`lemma_4_2`** (Lemma 4.2): `vizing` extends `χ` to `(u, v₁)` in `≤ deg(u) + |P| + 1` steps
  (`O(Δ + |P|)`).
* Exact edge-change and palette-removal characterizations (`vizing_newly_colored`,
  `vizing_miss_removed`) used in Section 5 (Lemma 5.9).
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

/-- **`Vizing-Path(F)`** (Section 4): if `F` is trivial, the empty path `[]`; otherwise the
maximal `{α, c_k}`-alternating path starting at the center `u` of `F`. -/
noncomputable def vizingPath [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : VizingFan V E) : List E :=
  if F.IsTrivial G κ χ then []
  else G.maxAltPath κ χ F.prime F.lastColor F.center

/-- The ending vertex of `Vizing-Path(F)` (`F.center` when `F` is trivial). -/
noncomputable def vizingPathEnd [DecidableEq V] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : VizingFan V E) : V :=
  if F.IsTrivial G κ χ then F.center
  else G.maxAltPathEnd κ χ F.prime F.lastColor F.center

/-- Extend a coloring along a trivial Vizing fan `F`: rotate all `k` leaves and assign `c_k` to
the last edge `e_k`, i.e., `χ(u, v_i) ← c_i` for all `i ∈ [k]`. -/
def extendTrivialFan [DecidableEq E] (χ : E → Option ℕ) (F : VizingFan V E) (e : E) : Option ℕ :=
  match F.leafEdges.idxOf? e with
  | some r =>
    if hr : r < F.leaves.length then some F.leaves[r].color else χ e
  | none => χ e

/-- The first index `j < F.leaves.length - 1` whose color equals `F.lastColor` (`0` if none). -/
def repeatIndex (F : VizingFan V E) : ℕ :=
  (F.leaves.dropLast.map (·.color)).idxOf F.lastColor

/-- **Algorithm 3 (`Vizing(F)`, Section 4).**
Given a Vizing fan `F = (u, α), (v₁, c₁), …, (v_k, c_k)`, returns `(χ', steps)` where `χ'` extends
`χ` to `(u, v₁)` by flipping `P = Vizing-Path(F)` and rotating colors in `F` (as detailed in the
proof of Lemma 4.2), and `steps` counts the model steps (each edge recoloring / path step / check
counting as one step). -/
noncomputable def vizing [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : VizingFan V E) : (E → Option ℕ) × ℕ :=
  if F.IsTrivial G κ χ then
    (extendTrivialFan χ F, F.leaves.length + 1)
  else
    let P := G.vizingPath κ χ F
    let y := G.vizingPathEnd κ χ F
    let χ₁ := flipPath χ F.prime F.lastColor P
    let j := repeatIndex F
    if hj : j < F.leaves.length then
      if y ≠ F.leaves[j].vertex then
        -- Case 1: `P` does not end at `v_j`; flip `P` and set `χ(u, v_1) ← c_1, …, χ(u, v_j) ← c_j`.
        let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
        (extendTrivialFan χ₁ Fpref, P.length + (j + 1) + 1)
      else
        -- Case 2: `P` ends at `v_j`; flip `P`, rotate all `k` edges of `F` (with `e_{j+1}` now
        -- holding `α`), and set `χ(u, v_k) ← c_k`.
        let lj := F.leaves[j]
        let Fmod : VizingFan V E :=
          ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
        (extendTrivialFan χ₁ Fmod, P.length + F.leaves.length + 1)
    else
      (χ₁, P.length + 1)

/-! ### Helper lemmas for `extendTrivialFan` -/

theorem extendTrivialFan_eq_update_rotate [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {χ : E → Option ℕ} {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    extendTrivialFan χ F =
      Function.update (rotateFan χ F (F.leaves.length - 1))
        (F.leaves[F.leaves.length - 1]'(by
          have := List.length_pos_iff.mpr hF.nonempty; omega)).edge
        (some F.lastColor) := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  funext e
  by_cases hfe : e ∈ F.leafEdges
  · rw [VizingFan.leafEdges, List.mem_map] at hfe
    obtain ⟨l, hl, rfl⟩ := hfe
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hidx : F.leafEdges.idxOf? F.leaves[r].edge = some r := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simpa [VizingFan.leafEdges] using hr, by simp [VizingFan.leafEdges], fun j hj => ?_⟩
      simp only [VizingFan.leafEdges, List.getElem_map]
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
      have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using (by omega : j < F.leaves.length)⟩)
        (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hr⟩) (by simpa [VizingFan.leafEdges] using heq)
      have hval : j = r := by simpa using congrArg Fin.val hfin
      omega
    by_cases hrl : r = F.leaves.length - 1
    · subst hrl
      simp [extendTrivialFan, hidx, hr, F.lastColor_eq_getElem hF.nonempty]
    · have hne_e : F.leaves[r].edge ≠ (F.leaves[F.leaves.length - 1]'(by omega)).edge := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
        have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using hr⟩)
          (a₂ := ⟨F.leaves.length - 1, by simpa [VizingFan.leafEdges] using (by omega : F.leaves.length - 1 < F.leaves.length)⟩)
          (by simpa [VizingFan.leafEdges] using heq)
        have hval : r = F.leaves.length - 1 := by simpa using congrArg Fin.val hfin
        exact hrl hval
      rw [Function.update_of_ne hne_e, rotateFan_leafEdge_lt hF (by omega) hr]
      simp [extendTrivialFan, hidx, hr]
  · have hne_e : e ≠ (F.leaves[F.leaves.length - 1]'(by omega)).edge := fun heq =>
      hfe (heq ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
    have hnone : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr hfe
    rw [Function.update_of_ne hne_e, rotateFan_of_not_mem _ _ _ hfe]
    simp [extendTrivialFan, hnone]

/-- Extending a trivial Vizing fan produces a proper partial coloring extending `χ` to `e₁`,
colors no other previously uncolored edge, removes only `c_k` from `miss(u)`, and removes only
`c_r` at leaf `v_r`. -/
private theorem extendTrivialFan_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (htriv : F.IsTrivial G κ χ) :
    let χ' := extendTrivialFan χ F
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (G.miss κ χ' F.center = (G.miss κ χ F.center).erase F.lastColor) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∉ G.miss κ χ' z →
      (z = F.center ∧ c = F.lastColor) ∨ ∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  set k1 := F.leaves.length - 1
  have hk1 : k1 < F.leaves.length := by omega
  set χrot := rotateFan χ F k1
  set elast := F.leaves[k1].edge
  set vlast := F.leaves[k1].vertex
  have hrot_col : G.IsPartialColoring κ χrot := hF.rotateFan_isPartialColoring hχ hk1
  have hrot_u : F.lastColor ∈ G.miss κ χrot F.center := by
    rw [hF.miss_rotateFan_center hk1]; exact htriv
  have hlast_c : F.lastColor = F.leaves[k1].color := F.lastColor_eq_getElem hF.nonempty
  have hrot_v : F.lastColor ∈ G.miss κ χrot vlast := by
    have horig : F.lastColor ∈ G.miss κ χ vlast := by
      rw [hlast_c]; exact hF.leaf_color_miss F.leaves[k1] (List.getElem_mem hk1)
    by_contra hnot
    obtain ⟨r, hrk1, hr, hv_eq, _⟩ := hF.mem_sdiff_miss_rotateFan hk1 horig hnot
    have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
    have hfin := hinj (a₁ := ⟨k1, by simpa [VizingFan.leafVertices] using hk1⟩)
      (a₂ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
      (by simpa [VizingFan.leafVertices] using hv_eq)
    have hval : k1 = r := by simpa using congrArg Fin.val hfin
    omega
  have hmlast := hF.leaf_edges_mem F.leaves[k1] (List.getElem_mem hk1)
  have hχ'_eq : extendTrivialFan χ F = Function.update χrot elast (some F.lastColor) :=
    extendTrivialFan_eq_update_rotate hF
  have hχ'_col : G.IsPartialColoring κ (extendTrivialFan χ F) := by
    rw [hχ'_eq]
    exact hrot_col.update_some hmlast.1 hmlast.2 hrot_u hrot_v
  have hidx_get : ∀ (r : ℕ) (hr : r < F.leaves.length),
      extendTrivialFan χ F F.leaves[r].edge = some F.leaves[r].color := by
    intro r hr
    have hidx : F.leafEdges.idxOf? F.leaves[r].edge = some r := by
      rw [List.idxOf?_eq_some_iff]
      refine ⟨by simpa [VizingFan.leafEdges] using hr, by simp [VizingFan.leafEdges], fun j hj => ?_⟩
      simp only [VizingFan.leafEdges, List.getElem_map]
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
      have hfin := hinj (a₁ := ⟨j, by simpa [VizingFan.leafEdges] using (by omega : j < F.leaves.length)⟩)
        (a₂ := ⟨r, by simpa [VizingFan.leafEdges] using hr⟩)
        (by simpa [VizingFan.leafEdges] using heq)
      have hval : j = r := by simpa using congrArg Fin.val hfin
      omega
    simp [extendTrivialFan, hidx, hr]
  refine ⟨⟨hχ'_col, ?_, ?_⟩, ?_, ?_, ?_⟩
  · -- `e₁` is colored
    intro e he
    rw [Finset.mem_singleton] at he; subst he
    rw [F.firstEdge_eq_getElem hF.nonempty, hidx_get 0 hpos]
    exact Option.some_ne_none _
  · -- no previously colored edge becomes uncolored
    intro e _ hne
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      rw [hidx_get r hr]; exact Option.some_ne_none _
    · have hnone : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr hfe
      simp [extendTrivialFan, hnone, hne]
  · -- only `e₁` changes from uncolored to colored
    intro e hnone hsome
    by_cases hfe : e ∈ F.leafEdges
    · rw [VizingFan.leafEdges, List.mem_map] at hfe
      obtain ⟨l, hl, rfl⟩ := hfe
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      cases r with
      | zero => rw [F.firstEdge_eq_getElem hF.nonempty]
      | succ s =>
        have hcol := hF.chain_color s hr
        rw [hnone] at hcol; simp at hcol
    · have hnone_idx : F.leafEdges.idxOf? e = none := List.idxOf?_eq_none_iff.mpr hfe
      simp [extendTrivialFan, hnone_idx, hnone] at hsome
  · -- `miss` at `F.center` loses exactly `F.lastColor`
    rw [hχ'_eq]
    ext c
    rw [Finset.mem_erase, ← hF.miss_rotateFan_center hk1]
    simp only [mem_miss]
    constructor
    · rintro ⟨hb, h⟩
      refine ⟨?_, hb, fun e he hu hc => ?_⟩
      · intro heq; subst heq
        have hul : F.center ∈ G.ends elast := by rw [hmlast.2]; exact Sym2.mem_mk_left _ _
        exact h elast hmlast.1 hul (Function.update_self ..)
      · by_cases hee : e = elast
        · subst hee
          rw [rotateFan_leafEdge_eq hF hk1] at hc; simp at hc
        · exact h e he hu (by rw [Function.update_of_ne hee]; exact hc)
    · rintro ⟨hne, hb, h⟩
      refine ⟨hb, fun e he hu hc => ?_⟩
      by_cases hee : e = elast
      · subst hee
        simp only [Function.update_self, Option.some.injEq] at hc
        exact hne hc.symm
      · rw [Function.update_of_ne hee] at hc
        exact h e he hu hc
  · -- exact palette removals
    intro z c hc hc'
    rw [hχ'_eq] at hc'
    by_cases hrot_c : c ∈ G.miss κ χrot z
    · -- `c` was removed by updating `elast` to `some F.lastColor`
      have hbounds := (mem_miss.mp hrot_c).1
      obtain ⟨e, he, hze, hce⟩ := exists_edge_of_not_mem_miss (Finset.mem_Icc.mpr hbounds) hc'
      have hee : e = elast := by
        by_contra hne
        rw [Function.update_of_ne hne] at hce
        exact (mem_miss.mp hrot_c).2 e he hze hce
      subst hee
      simp only [Function.update_self, Option.some.injEq] at hce
      have hceq : c = F.lastColor := hce.symm
      rw [hmlast.2, Sym2.mem_iff] at hze
      rcases hze with rfl | rfl
      · exact Or.inl ⟨rfl, hceq⟩
      · exact Or.inr ⟨F.leaves[k1], List.getElem_mem hk1, rfl, hceq.trans hlast_c⟩
    · -- `c` was already removed by `rotateFan`
      obtain ⟨r, _, hr, hzr, hcr⟩ := hF.mem_sdiff_miss_rotateFan hk1 hc hrot_c
      exact Or.inr ⟨F.leaves[r], List.getElem_mem hr, hzr, hcr⟩

/-! ### Non-trivial Vizing fan path properties -/

theorem repeatIndex_spec [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    ∃ hlt : repeatIndex F + 1 < F.leaves.length,
      (F.leaves[repeatIndex F]'(by omega)).color = F.lastColor := by
  obtain ⟨j, hj, hcj, _⟩ := hF.exists_unique_repeat hχ hnt
  have hmem : F.lastColor ∈ F.leaves.dropLast.map (·.color) := by
    rw [List.mem_map]
    refine ⟨F.leaves[j]'(by omega), ?_, hcj⟩
    have hdl : j < F.leaves.dropLast.length := by simp; omega
    rw [← List.getElem_dropLast hdl]
    exact List.getElem_mem hdl
  have hlt : repeatIndex F < (F.leaves.dropLast.map (·.color)).length :=
    List.idxOf_lt_length_of_mem hmem
  have hlt' : repeatIndex F + 1 < F.leaves.length := by
    simp only [List.length_map, List.length_dropLast] at hlt; omega
  have hget : (F.leaves.dropLast.map (·.color))[repeatIndex F]'hlt = F.lastColor :=
    List.getElem_idxOf hlt
  simp only [List.getElem_map, List.getElem_dropLast] at hget
  exact ⟨hlt', hget⟩

theorem vizingPath_spec [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} (hF : G.IsVizingFan κ χ F)
    (hnt : ¬ F.IsTrivial G κ χ) :
    let P := G.vizingPath κ χ F
    let y := G.vizingPathEnd κ χ F
    G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P ∧
    ∃ hne : P ≠ [],
      P[0]'(List.length_pos_iff.mpr hne) =
        (F.leaves[repeatIndex F + 1]'(repeatIndex_spec hχ hF hnt).1).edge := by
  obtain ⟨j1, hj1⟩ := repeatIndex_spec hχ hF hnt
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hj1]
    exact Finset.mem_Icc.mpr (mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem (by omega)))).1
  have hP_spec : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center
      (G.vizingPathEnd κ χ F) (G.vizingPath κ χ F) := by
    simp only [vizingPath, vizingPathEnd, hnt, ↓reduceIte]
    exact maxAltPath_spec hχ hα_Icc hck_Icc (Or.inl hF.prime_miss)
  have hP_ne : G.vizingPath κ χ F ≠ [] := by
    intro hnil
    exact hnt (hP_spec.2.1 hnil).2
  have hpos : 0 < (G.vizingPath κ χ F).length := List.length_pos_iff.mpr hP_ne
  obtain ⟨halt, _⟩ := hP_spec.first_altColors_of_miss hF.prime_miss hP_ne
  obtain ⟨vs, hw, hhead, _, _⟩ := hP_spec.1.1
  have hvl := hw.1
  have hv0 : vs[0]'(by omega) = F.center := by
    cases vs with
    | nil => simp at hvl
    | cons a t => simpa using hhead
  have he0 := hw.2 0 hpos
  have hu0 : F.center ∈ G.ends (G.vizingPath κ χ F)[0] := by
    rw [he0.2, hv0]; exact Sym2.mem_mk_left _ _
  have hc0 : χ (G.vizingPath κ χ F)[0] = some F.lastColor := by simpa using halt 0 hpos
  have hm_j1 := hF.leaf_edges_mem F.leaves[repeatIndex F + 1] (List.getElem_mem j1)
  have hu_j1 : F.center ∈ G.ends F.leaves[repeatIndex F + 1].edge := by
    rw [hm_j1.2]; exact Sym2.mem_mk_left _ _
  have hc_j1 : χ F.leaves[repeatIndex F + 1].edge = some F.lastColor := by
    rw [hF.chain_color (repeatIndex F) j1, hj1]
  have heq0 : (G.vizingPath κ χ F)[0] = F.leaves[repeatIndex F + 1].edge :=
    hχ.eq_of_mem_ends_color he0.1 hm_j1.1 hu0 hu_j1 hc0 hc_j1
  exact ⟨hP_spec, hP_ne, heq0⟩

/-! ### Case 1 and Case 2 helpers for non-trivial Vizing fans -/

/-- Case 1 of Algorithm 3 (`Vizing(F)`): `P` does not end at `v_j`. -/
private theorem vizing_case1_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (htriv : ¬ F.IsTrivial G κ χ)
    {j : ℕ} (hj1 : j + 1 < F.leaves.length) (hcj : (F.leaves[j]'(by omega)).color = F.lastColor)
    {P : List E} {y : V} (hP_spec : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P)
    (hP_ne : P ≠ []) (hy : y ≠ (F.leaves[j]'(by omega)).vertex) :
    let χ₁ := flipPath χ F.prime F.lastColor P
    let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
    let χ' := extendTrivialFan χ₁ Fpref
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∉ G.miss κ χ' z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (z = F.center ∧ c = F.prime) ∨
      (z = y ∧ c ∉ G.miss κ χ₁ y)) := by
  have hj_lt : j < F.leaves.length := by omega
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hcj]
    exact Finset.mem_Icc.mpr (mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
  have hχ₁_col : G.IsPartialColoring κ (flipPath χ F.prime F.lastColor P) :=
    hP_spec.flipPath_isPartialColoring hχ hα_Icc hck_Icc
  have hmiss_u1 : G.miss κ (flipPath χ F.prime F.lastColor P) F.center =
      insert F.lastColor ((G.miss κ χ F.center).erase F.prime) :=
    hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss
  have hck_miss_u1 : F.lastColor ∈ G.miss κ (flipPath χ F.prime F.lastColor P) F.center := by
    rw [hmiss_u1]; exact Finset.mem_insert_self _ _
  have hfan_edge_not_in_P : ∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ j →
      F.leaves[r + 1].edge ∉ P := by
    intro r hr hrne hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hcr : χ F.leaves[r + 1].edge = some (F.leaves[r]'(by omega)).color :=
      hF.chain_color r hr
    have hcr_ne_α : (F.leaves[r]'(by omega)).color ≠ F.prime := hF.init_color_ne_prime hr
    have hcr_ne_ck : (F.leaves[r]'(by omega)).color ≠ F.lastColor := fun h =>
      hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP
      split_ifs at h
      · exact hcr_ne_α h
      · exact hcr_ne_ck h
    · have hcP := hb i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP
      split_ifs at h
      · exact hcr_ne_ck h
      · exact hcr_ne_α h
  have hfirst_not_in_P : (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have h0 := hF.first_uncolored
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, h0] at hcP; simp at hcP
    · have hcP := hb i hi; rw [heq, h0] at hcP; simp at hcP
  let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
  have hpref_len : Fpref.leaves.length = j + 1 := by
    simp [Fpref, Nat.min_eq_left (by omega : j + 1 ≤ F.leaves.length)]
  have hpref_ne : Fpref.leaves ≠ [] := by
    intro hnil; have := congrArg List.length hnil; rw [hpref_len] at this; simp at this
  have hpref_last : Fpref.lastColor = F.lastColor := by
    rw [Fpref.lastColor_eq_getElem hpref_ne]
    simp only [Fpref, hpref_len, Nat.add_sub_cancel, List.getElem_take]
    exact hcj
  have hFpref : G.IsVizingFan κ (flipPath χ F.prime F.lastColor P) Fpref := by
    refine ⟨hpref_ne, ?_, ?_, hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hpref_last ▸ hck_miss_u1)⟩
    · intro hmem
      exact hF.center_not_mem (List.Sublist.subset (List.Sublist.map _ (List.take_sublist _ _)) hmem)
    · exact hF.leaves_nodup.sublist (List.Sublist.map _ (List.take_sublist _ _))
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hr' : r ≤ j := by rw [hpref_len] at hr; omega
      simp only [Fpref, List.getElem_take]
      have horig := hF.leaf_color_miss F.leaves[r] (List.getElem_mem (by omega))
      by_contra hnot
      obtain ⟨_, hv_end, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc horig hnot
      rcases hv_end with hvc | hvy
      · exact hF.center_not_mem (hvc ▸ List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩)
      · by_cases hrj : r = j
        · subst hrj; exact hy hvy.symm
        · rcases hc_ab with hcα | hcck
          · exact hF.init_color_ne_prime (by omega : r + 1 < F.leaves.length) hcα
          · exact hrj (hF.init_color_inj hχ (by omega) hj1 (hcck.trans hcj.symm))
    · intro l hl
      exact hF.leaf_edges_mem l (List.mem_of_mem_take hl)
    · simp only [Fpref, List.getElem_take]
      rw [flipPath_of_not_mem _ _ _ hfirst_not_in_P]
      exact hF.first_uncolored
    · intro r hr
      rw [hpref_len] at hr
      simp only [Fpref, List.getElem_take]
      rw [flipPath_of_not_mem _ _ _ (hfan_edge_not_in_P r (by omega) (by omega))]
      exact hF.chain_color r (by omega)
  have htriv_pref : Fpref.IsTrivial G κ (flipPath χ F.prime F.lastColor P) := by
    rw [VizingFan.IsTrivial, hpref_last]; exact hck_miss_u1
  have hspec := extendTrivialFan_spec hχ₁_col hFpref htriv_pref
  have hfirst_eq : Fpref.firstEdge hFpref.nonempty = F.firstEdge hF.nonempty := by
    rw [Fpref.firstEdge_eq_getElem hFpref.nonempty, F.firstEdge_eq_getElem hF.nonempty]
    simp [Fpref]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hspec.1.1, ?_, fun e he hne => hspec.1.2.2 e he (by
      rw [ne_eq, flipPath_eq_none_iff]; exact hne)⟩
    rw [← hfirst_eq]; exact hspec.1.2.1
  · intro e hnone hsome
    have hnone1 : flipPath χ F.prime F.lastColor P e = none := (flipPath_eq_none_iff ..).mpr hnone
    rw [← hfirst_eq]
    exact hspec.2.1 e hnone1 hsome
  · intro z c hc hc'
    by_cases hc1 : c ∈ G.miss κ (flipPath χ F.prime F.lastColor P) z
    · rcases hspec.2.2.2 z c hc1 hc' with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
      · rw [hpref_last] at hc
        exact absurd hc htriv
      · exact Or.inl ⟨l, List.mem_of_mem_take hl, rfl, rfl⟩
    · obtain ⟨_, hz, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc hc hc1
      rcases hz with rfl | rfl
      · rcases hc_ab with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd hc htriv
      · exact Or.inr (Or.inr ⟨rfl, hc1⟩)

/-- Case 2 of Algorithm 3 (`Vizing(F)`): `P` ends at `v_j`. -/
private theorem vizing_case2_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (htriv : ¬ F.IsTrivial G κ χ)
    {j : ℕ} (hj1 : j + 1 < F.leaves.length) (hcj : (F.leaves[j]'(by omega)).color = F.lastColor)
    {P : List E} {y : V} (hP_spec : G.IsMaxAltPathFrom κ χ F.prime F.lastColor F.center y P)
    (hP_ne : P ≠ [])
    (hP0 : P[0]'(List.length_pos_iff.mpr hP_ne) = F.leaves[j + 1].edge)
    (hy : y = (F.leaves[j]'(by omega)).vertex) :
    let χ₁ := flipPath χ F.prime F.lastColor P
    let lj := F.leaves[j]'(by omega)
    let Fmod : VizingFan V E :=
      ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
    let χ' := extendTrivialFan χ₁ Fmod
    G.ExtendsToEdge κ χ χ' (F.firstEdge hF.nonempty) ∧
    (∀ e, χ e = none → χ' e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∉ G.miss κ χ' z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (z = F.center ∧ c = F.prime) ∨
      (z = y ∧ c ∉ G.miss κ χ₁ y)) := by
  have hj_lt : j < F.leaves.length := by omega
  have hα_Icc : F.prime ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (mem_miss.mp hF.prime_miss).1
  have hck_Icc : F.lastColor ∈ Finset.Icc 1 κ := by
    rw [← hcj]
    exact Finset.mem_Icc.mpr (mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hj_lt))).1
  have hχ₁_col : G.IsPartialColoring κ (flipPath χ F.prime F.lastColor P) :=
    hP_spec.flipPath_isPartialColoring hχ hα_Icc hck_Icc
  have hmiss_u1 : G.miss κ (flipPath χ F.prime F.lastColor P) F.center =
      insert F.lastColor ((G.miss κ χ F.center).erase F.prime) :=
    hP_spec.miss_flipPath_start_of_miss_left hχ hck_Icc hP_ne hF.prime_miss
  have hck_miss_u1 : F.lastColor ∈ G.miss κ (flipPath χ F.prime F.lastColor P) F.center := by
    rw [hmiss_u1]; exact Finset.mem_insert_self _ _
  have hfan_edge_not_in_P : ∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ j →
      F.leaves[r + 1].edge ∉ P := by
    intro r hr hrne hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have hcr : χ F.leaves[r + 1].edge = some (F.leaves[r]'(by omega)).color :=
      hF.chain_color r hr
    have hcr_ne_α : (F.leaves[r]'(by omega)).color ≠ F.prime := hF.init_color_ne_prime hr
    have hcr_ne_ck : (F.leaves[r]'(by omega)).color ≠ F.lastColor := fun h =>
      hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP
      split_ifs at h
      · exact hcr_ne_α h
      · exact hcr_ne_ck h
    · have hcP := hb i hi; rw [heq, hcr] at hcP
      have h := Option.some.inj hcP
      split_ifs at h
      · exact hcr_ne_ck h
      · exact hcr_ne_α h
  have hfirst_not_in_P : (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ∉ P := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    have h0 := hF.first_uncolored
    rcases hP_spec.1.2 with ha | hb
    · have hcP := ha i hi; rw [heq, h0] at hcP; simp at hcP
    · have hcP := hb i hi; rw [heq, h0] at hcP; simp at hcP
  have hej1_color1 : flipPath χ F.prime F.lastColor P F.leaves[j + 1].edge = some F.prime := by
    have hpos : 0 < P.length := List.length_pos_iff.mpr hP_ne
    have hmem : F.leaves[j + 1].edge ∈ P := hP0 ▸ List.getElem_mem hpos
    rw [flipPath_of_mem _ _ _ hmem, hF.chain_color j hj1, hcj, swapColor_some_right]
  let lj := F.leaves[j]'hj_lt
  let Fmod : VizingFan V E :=
    ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
  have hmod_len : Fmod.leaves.length = F.leaves.length := by simp [Fmod]
  have hmod_ne : Fmod.leaves ≠ [] := by
    intro hnil; have := congrArg List.length hnil; rw [hmod_len, List.length_nil] at this
    exact hF.nonempty (List.eq_nil_of_length_eq_zero this)
  have hmod_verts : Fmod.leafVertices = F.leafVertices := by
    refine List.ext_getElem (by simp [VizingFan.leafVertices, Fmod]) fun r hr1 hr2 => ?_
    simp only [VizingFan.leafVertices, List.getElem_map, Fmod]
    by_cases hrj : r = j
    · subst hrj; simp [lj]
    · simp [List.getElem_set_ne (Ne.symm hrj)]
  have hmod_edges : ∀ (s : ℕ) (hs : s < F.leaves.length),
      (Fmod.leaves[s]'(by rw [hmod_len]; exact hs)).edge = F.leaves[s].edge := by
    intro s hs
    simp only [Fmod]
    by_cases hsj : s = j
    · subst hsj; simp [lj]
    · rw [List.getElem_set_ne (Ne.symm hsj)]
  have hmod_last : Fmod.lastColor = F.lastColor := by
    rw [Fmod.lastColor_eq_getElem hmod_ne, F.lastColor_eq_getElem hF.nonempty]
    simp only [Fmod, hmod_len]
    have hne_jl : j ≠ F.leaves.length - 1 := by omega
    rw [List.getElem_set_ne hne_jl]
  have hα_miss_vj1 : F.prime ∈ G.miss κ (flipPath χ F.prime F.lastColor P) lj.vertex := by
    have hck_vj : F.lastColor ∈ G.miss κ χ lj.vertex :=
      hcj ▸ hF.leaf_color_miss F.leaves[j] (List.getElem_mem hj_lt)
    rw [← hy] at hck_vj ⊢
    rw [← flipPath_reverse]
    exact hP_spec.reverse.miss_flipPath_start_mem_left hχ hα_Icc hck_vj
  have hFmod : G.IsVizingFan κ (flipPath χ F.prime F.lastColor P) Fmod := by
    refine ⟨hmod_ne, hmod_verts ▸ hF.center_not_mem, hmod_verts ▸ hF.leaves_nodup,
      hck_miss_u1, ?_, ?_, ?_, ?_, Or.inl (hmod_last ▸ hck_miss_u1)⟩
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      rw [hmod_len] at hr
      simp only [Fmod]
      by_cases hrj : r = j
      · subst hrj; simp [hα_miss_vj1]
      · rw [List.getElem_set_ne (Ne.symm hrj)]
        have hv_ne_u : F.leaves[r].vertex ≠ F.center := fun h =>
          hF.center_not_mem (h ▸ List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩)
        have hv_ne_y : F.leaves[r].vertex ≠ y := by
          rw [hy]
          intro h
          have hinj := List.nodup_iff_injective_getElem.mp hF.leaves_nodup
          have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafVertices] using hr⟩)
            (a₂ := ⟨j, by simpa [VizingFan.leafVertices] using hj_lt⟩)
            (by simpa [VizingFan.leafVertices] using h)
          exact hrj (by simpa using congrArg Fin.val hfin)
        rw [hP_spec.miss_flipPath_of_ne hv_ne_u hv_ne_y]
        exact hF.leaf_color_miss F.leaves[r] (List.getElem_mem hr)
    · intro l hl
      obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
      have hrF : r < F.leaves.length := by rw [← hmod_len]; exact hr
      simp only [Fmod]
      by_cases hrj : r = j
      · subst hrj; simp [lj]; exact hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hrF)
      · rw [List.getElem_set_ne (Ne.symm hrj)]
        exact hF.leaf_edges_mem F.leaves[r] (List.getElem_mem hrF)
    · rw [hmod_edges 0 (List.length_pos_iff.mpr hF.nonempty),
        flipPath_of_not_mem _ _ _ hfirst_not_in_P]
      exact hF.first_uncolored
    · intro r hr
      rw [hmod_len] at hr
      rw [hmod_edges (r + 1) hr]
      by_cases hrj : r = j
      · subst hrj
        simp only [Fmod, List.getElem_set_self]
        exact hej1_color1
      · simp only [Fmod, List.getElem_set_ne (Ne.symm hrj)]
        rw [flipPath_of_not_mem _ _ _ (hfan_edge_not_in_P r hr hrj)]
        exact hF.chain_color r hr
  have htriv_mod : Fmod.IsTrivial G κ (flipPath χ F.prime F.lastColor P) := by
    rw [VizingFan.IsTrivial, hmod_last]; exact hck_miss_u1
  have hspec := extendTrivialFan_spec hχ₁_col hFmod htriv_mod
  have hfirst_eq : Fmod.firstEdge hFmod.nonempty = F.firstEdge hF.nonempty := by
    rw [Fmod.firstEdge_eq_getElem hFmod.nonempty, F.firstEdge_eq_getElem hF.nonempty]
    exact hmod_edges 0 (List.length_pos_iff.mpr hF.nonempty)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hspec.1.1, ?_, fun e he hne => hspec.1.2.2 e he (by
      rw [ne_eq, flipPath_eq_none_iff]; exact hne)⟩
    rw [← hfirst_eq]; exact hspec.1.2.1
  · intro e hnone hsome
    have hnone1 : flipPath χ F.prime F.lastColor P e = none := (flipPath_eq_none_iff ..).mpr hnone
    rw [← hfirst_eq]
    exact hspec.2.1 e hnone1 hsome
  · intro z c hc hc'
    by_cases hc1 : c ∈ G.miss κ (flipPath χ F.prime F.lastColor P) z
    · rcases hspec.2.2.2 z c hc1 hc' with ⟨rfl, rfl⟩ | ⟨l, hl, rfl, rfl⟩
      · rw [hmod_last] at hc; exact absurd hc htriv
      · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
        have hrF : r < F.leaves.length := by rw [← hmod_len]; exact hr
        by_cases hrj : r = j
        · subst hrj
          have hck_y : F.lastColor ∈ G.miss κ χ y := by
            rw [hy]; exact hcj ▸ hF.leaf_color_miss F.leaves[r] (List.getElem_mem hrF)
          have hα_not_y : F.prime ∉ G.miss κ χ y :=
            (hP_spec.reverse.symm.first_altColors_of_miss hck_y (by simp [hP_ne])).2
          simp only [Fmod, List.getElem_set_self] at hc
          rw [← hy] at hc
          exact absurd hc hα_not_y
        · have hget : (Fmod.leaves[r]'hr) = F.leaves[r] := by
            simp only [Fmod, List.getElem_set_ne (Ne.symm hrj)]
          rw [hget]
          exact Or.inl ⟨F.leaves[r], List.getElem_mem hrF, rfl, rfl⟩
    · obtain ⟨_, hz, hc_ab⟩ := hP_spec.mem_sdiff_miss_flipPath hχ hα_Icc hck_Icc hc hc1
      rcases hz with rfl | rfl
      · rcases hc_ab with rfl | rfl
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact absurd hc htriv
      · exact Or.inr (Or.inr ⟨rfl, hc1⟩)

/-! ### Lemma 4.2 and exact palette characterization of Algorithm 3 (`Vizing`) -/

/-- Full specification of Algorithm 3 (`Vizing(F)`), combining **Lemma 4.2** (extending `χ` to
`(u, v₁)` in `≤ deg(u) + |P| + 1` steps) with the exact edge and palette changes used by
Lemma 5.9. -/
theorem vizing_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    let res := G.vizing κ χ F
    let P := G.vizingPath κ χ F
    let y := G.vizingPathEnd κ χ F
    G.ExtendsToEdge κ χ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.deg F.center + P.length + 1 ∧
    (∀ e, χ e = none → res.1 e ≠ none → e = F.firstEdge hF.nonempty) ∧
    (∀ z c, c ∈ G.miss κ χ z → c ∉ G.miss κ res.1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ c = l.color) ∨
      (F.IsTrivial G κ χ ∧ z = F.center ∧ c = F.lastColor) ∨
      (¬ F.IsTrivial G κ χ ∧ z = F.center ∧ c = F.prime) ∨
      (¬ F.IsTrivial G κ χ ∧ z = y ∧ c ∉ G.miss κ (flipPath χ F.prime F.lastColor P) y)) := by
  have hlen_le := hF.length_le_deg
  by_cases htriv : F.IsTrivial G κ χ
  · have hv : G.vizing κ χ F = (extendTrivialFan χ F, F.leaves.length + 1) := by
      simp only [vizing, htriv, ↓reduceIte]
    dsimp only
    rw [hv]
    have hspec := extendTrivialFan_spec hχ hF htriv
    refine ⟨hspec.1, by omega, hspec.2.1, ?_⟩
    intro z c hc hc'
    rcases hspec.2.2.2 z c hc hc' with ⟨rfl, rfl⟩ | hleaf
    · exact Or.inr (Or.inl ⟨htriv, rfl, rfl⟩)
    · exact Or.inl hleaf
  · obtain ⟨hj1, hcj⟩ := repeatIndex_spec hχ hF htriv
    have hj_lt : repeatIndex F < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, hP0⟩ := vizingPath_spec hχ hF htriv
    by_cases hy : G.vizingPathEnd κ χ F ≠ F.leaves[repeatIndex F].vertex
    · have hv : G.vizing κ χ F =
          (extendTrivialFan (flipPath χ F.prime F.lastColor (G.vizingPath κ χ F))
            ⟨F.center, F.lastColor, F.leaves.take (repeatIndex F + 1)⟩,
          (G.vizingPath κ χ F).length + (repeatIndex F + 1) + 1) := by
        simp only [vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
        exact ite_eq_left_iff.mpr fun h => absurd hy h
      dsimp only
      rw [hv]
      have h1 := vizing_case1_spec hχ hF htriv hj1 hcj hP_spec hP_ne hy
      refine ⟨h1.1, by omega, h1.2.1, fun z c hc hc' => ?_⟩
      rcases h1.2.2 z c hc hc' with hl | ⟨rfl, rfl⟩ | ⟨rfl, hnot⟩
      · exact Or.inl hl
      · exact Or.inr (Or.inr (Or.inl ⟨htriv, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨htriv, rfl, hnot⟩))
    · push Not at hy
      have hv : G.vizing κ χ F =
          (extendTrivialFan (flipPath χ F.prime F.lastColor (G.vizingPath κ χ F))
            ⟨F.center, F.lastColor, F.leaves.set (repeatIndex F)
              ⟨F.leaves[repeatIndex F].vertex, F.leaves[repeatIndex F].edge, F.prime⟩⟩,
          (G.vizingPath κ χ F).length + F.leaves.length + 1) := by
        have hny : ¬ (G.vizingPathEnd κ χ F ≠ F.leaves[repeatIndex F].vertex) := not_not.mpr hy
        simp only [vizing, htriv, ↓reduceIte, hj_lt, ↓reduceDIte]
        exact ite_eq_right_iff.mpr fun h => absurd h hny
      dsimp only
      rw [hv]
      have h2 := vizing_case2_spec hχ hF htriv hj1 hcj hP_spec hP_ne hP0 hy
      refine ⟨h2.1, by omega, h2.2.1, fun z c hc hc' => ?_⟩
      rcases h2.2.2 z c hc hc' with hl | ⟨rfl, rfl⟩ | ⟨rfl, hnot⟩
      · exact Or.inl hl
      · exact Or.inr (Or.inr (Or.inl ⟨htriv, rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨htriv, rfl, hnot⟩))

/-- **Lemma 4.2** (Section 4, `lem:full vizing proof`):
Algorithm 3 (`vizing`) extends the coloring `χ` to the edge `(u, v₁)` in time `O(Δ + |P|)`
(specifically `≤ deg(u) + |P| + 1 ≤ Δ + |P| + 1` steps, where `P = Vizing-Path(F)`). -/
theorem lemma_4_2 [Fintype V] [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    let res := G.vizing κ χ F
    let P := G.vizingPath κ χ F
    G.ExtendsToEdge κ χ res.1 (F.firstEdge hF.nonempty) ∧
    res.2 ≤ G.maxDeg + P.length + 1 := by
  have h := vizing_spec hχ hF
  exact ⟨h.1, le_trans h.2.1 (Nat.add_le_add_right (Nat.add_le_add_right (G.deg_le_maxDeg F.center) _) _)⟩

end EdgeGraph

end Vizing
