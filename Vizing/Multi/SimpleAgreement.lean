module

public import Vizing.Multi.SimpleFanAgreement

/-!
# Agreement of multigraph Vizing chains and `U`-avoidance with simple graphs at `μ = 1`

Building on `Vizing/Multi/SimpleFanAgreement.lean`, this file proves that at `μ = 1`, the
multigraph Vizing chain (`multiVizing`), Definition A.4 (`IsMultiUAvoiding`),
`IsMultiVizingFanOfUEdge`, and the `O(1)` damaged-component query (`multiVizingDamagedQuery`)
agree exactly with Algorithm 3 (`vizing`), Definition 5.7 (`IsUAvoiding`), `IsVizingFanOfUEdge`,
and `vizingDamagedQuery` from `Vizing/Coloring/`:

* `isTrivial_toMulti_iff`, `multiVizingColor_toMulti`, `multiVizingRepeatIndex_toMulti`,
  `multiVizingPath_toMulti`, `multiVizingPathEnd_toMulti`.
* **`multiVizing_toMulti_eq_vizing`** and **`multiVizing_one_eq_vizing`**: exact pointwise
  equality of the extended colorings returned by `multiVizing` and Algorithm 3 (`vizing`).
* `isMultiUAvoiding_toMulti_iff`, `isMultiVizingFanOfUEdge_toMulti_iff`, and
  `multiVizingDamagedQuery_toMulti`.
-/

@[expose] public section

namespace Vizing

namespace EdgeGraph

variable {V E : Type*}

theorem isTrivial_toMulti_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    {F : VizingFan V E} (hne : F.leaves ≠ []) :
    F.toMulti.IsTrivial G κ χ ↔ F.IsTrivial G κ χ := by
  simp [MultiVizingFan.IsTrivial, VizingFan.IsTrivial, F.toMulti_lastColors hne, Finset.Nonempty]

theorem multiVizingColor_toMulti [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    G.multiVizingColor κ χ F.toMulti = F.lastColor := by
  have hM : G.IsMultiVizingFan κ 1 χ F.toMulti := (isMultiVizingFan_toMulti_iff hχ).mpr hF
  by_cases htriv : F.toMulti.IsTrivial G κ χ
  · have hmem := (multiVizingColor_trivial_spec htriv).1
    rw [F.toMulti_lastColors hF.nonempty, Finset.mem_singleton] at hmem
    exact hmem
  · have hmem := (multiVizingColor_nontrivial_spec hM htriv).1
    rw [F.toMulti_lastColors hF.nonempty, Finset.mem_singleton] at hmem
    exact hmem

theorem multiVizingRepeatIndex_toMulti [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ) :
    G.multiVizingRepeatIndex κ χ F.toMulti = repeatIndex F := by
  have hM : G.IsMultiVizingFan κ 1 χ F.toMulti := (isMultiVizingFan_toMulti_iff hχ).mpr hF
  have hntM : ¬ F.toMulti.IsTrivial G κ χ := fun h => hnt ((isTrivial_toMulti_iff hF.nonempty).mp h)
  obtain ⟨hj1_M, hcj_M⟩ := multiVizingRepeatIndex_spec hM hntM
  obtain ⟨hj1_S, hcj_S⟩ := repeatIndex_spec hχ hF hnt
  rw [multiVizingColor_toMulti hχ hF] at hcj_M
  have hlen := F.toMulti_leaves_length
  rw [F.toMulti_leaves_getElem (by omega : G.multiVizingRepeatIndex κ χ F.toMulti < F.leaves.length),
    Finset.mem_singleton] at hcj_M
  exact hF.init_color_inj hχ (by omega) hj1_S (hcj_M.symm.trans hcj_S.symm)

theorem multiVizingPath_toMulti [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    G.multiVizingPath κ χ F.toMulti = G.vizingPath κ χ F := by
  by_cases htriv : F.IsTrivial G κ χ
  · have htrivM : F.toMulti.IsTrivial G κ χ := (isTrivial_toMulti_iff hF.nonempty).mpr htriv
    simp [multiVizingPath, vizingPath, htriv, htrivM]
  · have hntM : ¬ F.toMulti.IsTrivial G κ χ := fun h => htriv ((isTrivial_toMulti_iff hF.nonempty).mp h)
    simp [multiVizingPath, vizingPath, htriv, hntM, multiVizingColor_toMulti hχ hF]

theorem multiVizingPathEnd_toMulti [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ} {χ : E → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E} (hF : G.IsVizingFan κ χ F) :
    G.multiVizingPathEnd κ χ F.toMulti = G.vizingPathEnd κ χ F := by
  by_cases htriv : F.IsTrivial G κ χ
  · have htrivM : F.toMulti.IsTrivial G κ χ := (isTrivial_toMulti_iff hF.nonempty).mpr htriv
    simp [multiVizingPathEnd, vizingPathEnd, htriv, htrivM]
  · have hntM : ¬ F.toMulti.IsTrivial G κ χ := fun h => htriv ((isTrivial_toMulti_iff hF.nonempty).mp h)
    simp [multiVizingPathEnd, vizingPathEnd, htriv, hntM, multiVizingColor_toMulti hχ hF]

/-- **Pointwise agreement of `Vizing(F)` at `μ = 1`**: on `F.toMulti`, the multigraph Vizing
chain produces the exact same extended coloring as Algorithm 3 (`vizing`). -/
theorem multiVizing_toMulti_eq_vizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    (G.multiVizing κ χ F.toMulti).1 = (G.vizing κ χ F).1 := by
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  have hlen := F.toMulti_leaves_length
  have hcol := multiVizingColor_toMulti hχ hF
  by_cases htriv : F.IsTrivial G κ χ
  · have htrivM : F.toMulti.IsTrivial G κ χ := (isTrivial_toMulti_iff hF.nonempty).mpr htriv
    have hk1' : F.toMulti.leaves.length - 1 < F.toMulti.leaves.length := by rw [hlen]; exact hk1
    have hmul : (G.multiVizing κ χ F.toMulti).1 =
        Function.update (rotateMultiFan χ F.toMulti (F.leaves.length - 1))
          (F.leaves[F.leaves.length - 1]'hk1).edge (some F.lastColor) := by
      simp only [multiVizing, htrivM, ↓reduceIte, hk1', ↓reduceDIte, hcol]
      simp only [hlen]
      rw [F.toMulti_leaves_getElem hk1]
    have hsim : (G.vizing κ χ F).1 = extendTrivialFan χ F := by
      simp only [vizing, htriv, ↓reduceIte]
    rw [hmul, hsim, rotateMultiFan_toMulti_eq_rotateFan hF hk1,
      extendTrivialFan_eq_update_rotate hF]
  · have hntM : ¬ F.toMulti.IsTrivial G κ χ := fun h => htriv ((isTrivial_toMulti_iff hF.nonempty).mp h)
    obtain ⟨hj1, hcj⟩ := repeatIndex_spec hχ hF htriv
    have hj : repeatIndex F < F.leaves.length := by omega
    have hj' : G.multiVizingRepeatIndex κ χ F.toMulti < F.toMulti.leaves.length := by
      rw [multiVizingRepeatIndex_toMulti hχ hF htriv, hlen]; exact hj
    have hrep := multiVizingRepeatIndex_toMulti hχ hF htriv
    have hP_eq := multiVizingPath_toMulti hχ hF
    have hy_eq := multiVizingPathEnd_toMulti hχ hF
    obtain ⟨hP_spec, hP_ne, hP0⟩ := vizingPath_spec hχ hF htriv
    let P := G.vizingPath κ χ F
    let χ₁ := flipPath χ F.prime F.lastColor P
    have hfan_not_P : ∀ (r : ℕ) (hr : r + 1 < F.leaves.length), r ≠ repeatIndex F →
        F.leaves[r + 1].edge ∉ P := by
      intro r hr hrne hmem
      obtain ⟨idx, hidx, heq⟩ := List.getElem_of_mem hmem
      have hcr := hF.chain_color r hr
      have hne_α := hF.init_color_ne_prime hr
      have hne_ck : (F.leaves[r]'(by omega)).color ≠ F.lastColor := fun h =>
        hrne (hF.init_color_inj hχ hr hj1 (h.trans hcj.symm))
      rcases hP_spec.1.2 with ha | hb
      · have hcP := ha idx hidx; rw [heq, hcr] at hcP
        have h := Option.some.inj hcP; split_ifs at h
        · exact hne_α h
        · exact hne_ck h
      · have hcP := hb idx hidx; rw [heq, hcr] at hcP
        have h := Option.some.inj hcP; split_ifs at h
        · exact hne_ck h
        · exact hne_α h
    by_cases hy : G.vizingPathEnd κ χ F ≠ F.leaves[repeatIndex F].vertex
    · have hyM : G.multiVizingPathEnd κ χ F.toMulti ≠
          (F.toMulti.leaves[G.multiVizingRepeatIndex κ χ F.toMulti]'hj').vertex := by
        simp only [hy_eq, hrep, F.toMulti_leaves_getElem hj]
        exact hy
      have hv_M : (G.multiVizing κ χ F.toMulti).1 =
          Function.update (rotateMultiFan χ₁ F.toMulti (repeatIndex F))
            (F.leaves[repeatIndex F]'hj).edge (some F.lastColor) := by
        simp only [multiVizing, hntM, ↓reduceIte, hj', ↓reduceDIte, hcol, hP_eq,
          VizingFan.toMulti_prime, χ₁, P]
        rw [ite_eq_left_iff.mpr fun h => absurd hyM h]
        dsimp only
        simp only [hrep]
        rw [F.toMulti_leaves_getElem hj]
      let j := repeatIndex F
      let Fpref : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.take (j + 1)⟩
      have hv_S : (G.vizing κ χ F).1 = extendTrivialFan χ₁ Fpref := by
        simp only [vizing, htriv, ↓reduceIte, hj, ↓reduceDIte, χ₁, P, Fpref, j]
        rw [ite_eq_left_iff.mpr fun h => absurd hy h]
      rw [hv_M, hv_S]
      have hch := F.toMulti_parentChainEdges hj
      have hnodup_take : (F.leafEdges.take (j + 1)).Nodup :=
        hF.leafEdges_nodup.sublist (List.take_sublist _ _)
      have htake_len : (F.leafEdges.take (j + 1)).length = j + 1 := by
        simp [VizingFan.leafEdges]; omega
      funext e
      change Function.update (rotateChain χ₁ (F.toMulti.parentChainEdges j))
        (F.leaves[j]'hj).edge (some F.lastColor) e = extendTrivialFan χ₁ Fpref e
      rw [hch]
      by_cases hmem : e ∈ F.leafEdges.take (j + 1)
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
        have ht_j : t ≤ j := by omega
        have hget_t : (F.leafEdges.take (j + 1))[t]'ht = (F.leaves[t]'(by omega)).edge := by
          simp [VizingFan.leafEdges]
        have hidx_pref : Fpref.leafEdges.idxOf? (F.leaves[t]'(by omega)).edge = some t := by
          have hle_eq : Fpref.leafEdges = F.leafEdges.take (j + 1) := by
            simp [Fpref, VizingFan.leafEdges, List.map_take]
          rw [hle_eq, ← hget_t, List.idxOf?_eq_some_iff]
          refine ⟨ht, rfl, fun s hs heq => ?_⟩
          have hinj := List.nodup_iff_injective_getElem.mp hnodup_take
          have hfin := hinj (a₁ := ⟨s, by omega⟩) (a₂ := ⟨t, ht⟩) heq
          have hval : s = t := by simpa using congrArg Fin.val hfin
          omega
        by_cases hlt : t < j
        · have hne_e : (F.leaves[t]'(by omega)).edge ≠ (F.leaves[j]'hj).edge := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
            have hfin := hinj (a₁ := ⟨t, by simpa [VizingFan.leafEdges] using (by omega : t < F.leaves.length)⟩)
              (a₂ := ⟨j, by simpa [VizingFan.leafEdges] using hj⟩)
              (by simpa [VizingFan.leafEdges] using heq)
            have hval : t = j := by simpa using congrArg Fin.val hfin
            omega
          rw [hget_t, Function.update_of_ne hne_e, ← hget_t,
            rotateChain_getElem_lt χ₁ hnodup_take (by omega : t + 1 < (F.leafEdges.take (j + 1)).length)]
          have hget_t1 : (F.leafEdges.take (j + 1))[t + 1]'(by omega) = (F.leaves[t + 1]'(by omega)).edge := by
            simp [VizingFan.leafEdges]
          rw [hget_t1, hget_t]
          dsimp only [χ₁]
          rw [flipPath_of_not_mem _ _ _ (hfan_not_P t (by omega) (by omega)), hF.chain_color t (by omega)]
          have hlt_take : t < Fpref.leaves.length := by simp [Fpref]; omega
          simp only [extendTrivialFan, hidx_pref, hlt_take, ↓reduceDIte]
          simp [Fpref]
        · have hteq : t = j := by omega
          subst hteq
          rw [hget_t, Function.update_self]
          have hlt_take : j < Fpref.leaves.length := by simp [Fpref]; omega
          simp only [extendTrivialFan, hidx_pref, hlt_take, ↓reduceDIte]
          simp [Fpref]
          exact hcj.symm
      · have hne_e : e ≠ (F.leaves[j]'hj).edge := fun heq => hmem (by
          rw [heq]
          have hj_take : j < (F.leafEdges.take (j + 1)).length := by omega
          have hget : (F.leafEdges.take (j + 1))[j]'hj_take = (F.leaves[j]'hj).edge := by
            simp [VizingFan.leafEdges]
          rw [← hget]; exact List.getElem_mem hj_take)
        have hle_eq : Fpref.leafEdges = F.leafEdges.take (j + 1) := by
          simp [Fpref, VizingFan.leafEdges, List.map_take]
        have hnone : Fpref.leafEdges.idxOf? e = none :=
          List.idxOf?_eq_none_iff.mpr (by rwa [hle_eq])
        rw [Function.update_of_ne hne_e, rotateChain_of_not_mem _ _ hmem]
        simp [extendTrivialFan, hnone]
    · push Not at hy
      have hyM : ¬ (G.multiVizingPathEnd κ χ F.toMulti ≠
          (F.toMulti.leaves[G.multiVizingRepeatIndex κ χ F.toMulti]'hj').vertex) := by
        simp only [hy_eq, hrep, F.toMulti_leaves_getElem hj, not_not]
        exact hy
      have hk1' : F.toMulti.leaves.length - 1 < F.toMulti.leaves.length := by rw [hlen]; exact hk1
      have hv_M : (G.multiVizing κ χ F.toMulti).1 =
          Function.update (rotateMultiFan χ₁ F.toMulti (F.leaves.length - 1))
            (F.leaves[F.leaves.length - 1]'hk1).edge (some F.lastColor) := by
        simp only [multiVizing, hntM, ↓reduceIte, hj', ↓reduceDIte, hyM, hk1', hcol, hP_eq,
          VizingFan.toMulti_prime, χ₁, P]
        simp only [hlen]
        rw [F.toMulti_leaves_getElem hk1]
      let j := repeatIndex F
      let lj := F.leaves[j]'hj
      let Fmod : VizingFan V E := ⟨F.center, F.lastColor, F.leaves.set j ⟨lj.vertex, lj.edge, F.prime⟩⟩
      have hv_S : (G.vizing κ χ F).1 = extendTrivialFan χ₁ Fmod := by
        have hny : ¬ (G.vizingPathEnd κ χ F ≠ F.leaves[j].vertex) := not_not.mpr hy
        simp only [vizing, htriv, ↓reduceIte, hj, ↓reduceDIte, hny, χ₁, P, Fmod, j, lj]
      rw [hv_M, hv_S]
      have hch : F.toMulti.parentChainEdges (F.leaves.length - 1) = F.leafEdges := by
        rw [F.toMulti_parentChainEdges hk1]
        have : F.leaves.length - 1 + 1 = F.leafEdges.length := by simp [VizingFan.leafEdges]; omega
        rw [this, List.take_length]
      have hmod_edges : Fmod.leafEdges = F.leafEdges := by
        refine List.ext_getElem (by simp [VizingFan.leafEdges, Fmod]) fun r hr₁ hr₂ => ?_
        simp only [VizingFan.leafEdges, Fmod, List.getElem_map]
        by_cases hrj : r = j
        · subst hrj; simp [lj]
        · rw [List.getElem_set_ne (Ne.symm hrj)]
      have hej1_col : χ₁ (F.leaves[j + 1]'hj1).edge = some F.prime := by
        have hmemP : (F.leaves[j + 1]'hj1).edge ∈ P := hP0 ▸ List.getElem_mem (List.length_pos_iff.mpr hP_ne)
        dsimp only [χ₁]
        rw [flipPath_of_mem _ _ _ hmemP, hF.chain_color j hj1, hcj, swapColor_some_right]
      funext e
      change Function.update (rotateChain χ₁ (F.toMulti.parentChainEdges (F.leaves.length - 1)))
        (F.leaves[F.leaves.length - 1]'hk1).edge (some F.lastColor) e = _
      rw [hch]
      by_cases hmem : e ∈ F.leafEdges
      · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hmem
        have ht_F : t < F.leaves.length := by simpa [VizingFan.leafEdges] using ht
        have hget_t : F.leafEdges[t]'ht = (F.leaves[t]'ht_F).edge := by simp [VizingFan.leafEdges]
        have hidx_mod : Fmod.leafEdges.idxOf? (F.leaves[t]'ht_F).edge = some t := by
          rw [hmod_edges, ← hget_t, List.idxOf?_eq_some_iff]
          refine ⟨ht, rfl, fun s hs heq => ?_⟩
          have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
          have hfin := hinj (a₁ := ⟨s, by omega⟩) (a₂ := ⟨t, ht⟩) heq
          have hval : s = t := by simpa using congrArg Fin.val hfin
          omega
        by_cases hlt : t + 1 < F.leaves.length
        · have hne_e : (F.leaves[t]'ht_F).edge ≠ (F.leaves[F.leaves.length - 1]'hk1).edge := by
            intro heq
            have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
            have hfin := hinj (a₁ := ⟨t, ht⟩)
              (a₂ := ⟨F.leaves.length - 1, by simpa [VizingFan.leafEdges] using hk1⟩)
              (by simpa [VizingFan.leafEdges] using heq)
            have hval : t = F.leaves.length - 1 := by simpa using congrArg Fin.val hfin
            omega
          rw [hget_t, Function.update_of_ne hne_e, ← hget_t,
            rotateChain_getElem_lt χ₁ hF.leafEdges_nodup (by simpa [VizingFan.leafEdges] using hlt)]
          have hget_t1 : F.leafEdges[t + 1]'(by simpa [VizingFan.leafEdges] using hlt) =
              (F.leaves[t + 1]'hlt).edge := by simp [VizingFan.leafEdges]
          rw [hget_t1, hget_t]
          by_cases htj : t = j
          · subst htj
            rw [hej1_col]
            have hj_mod : j < Fmod.leaves.length := by simp [Fmod]; exact hj
            simp only [extendTrivialFan, hidx_mod, hj_mod, ↓reduceDIte]
            simp [Fmod]
          · dsimp only [χ₁]
            rw [flipPath_of_not_mem _ _ _ (hfan_not_P t hlt htj), hF.chain_color t hlt]
            have ht_mod : t < Fmod.leaves.length := by simp [Fmod]; exact ht_F
            simp only [extendTrivialFan, hidx_mod, ht_mod, ↓reduceDIte]
            simp [Fmod, List.getElem_set_ne (Ne.symm htj)]
        · have hteq : t = F.leaves.length - 1 := by omega
          subst hteq
          have hne_jl : j ≠ F.leaves.length - 1 := by omega
          rw [hget_t, Function.update_self]
          have hk1_mod : F.leaves.length - 1 < Fmod.leaves.length := by simp [Fmod]; exact hpos
          simp only [extendTrivialFan, hidx_mod, hk1_mod, ↓reduceDIte]
          simp [Fmod, List.getElem_set_ne hne_jl, F.lastColor_eq_getElem hF.nonempty]
      · have hne_e : e ≠ (F.leaves[F.leaves.length - 1]'hk1).edge := fun heq => hmem (by
          rw [heq, VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hk1, rfl⟩)
        have hnone : Fmod.leafEdges.idxOf? e = none :=
          List.idxOf?_eq_none_iff.mpr (by rwa [hmod_edges])
        rw [Function.update_of_ne hne_e, rotateChain_of_not_mem _ _ hmem]
        simp [extendTrivialFan, hnone]

/-- Symmetric form for any multigraph Vizing fan `F` with `μ = 1`: `rotateMultiFan` agrees
pointwise with `rotateFan` on `F.toSimple`, and `multiVizing` produces the same coloring as
Algorithm 3 (`vizing`) on `F.toSimple`. -/
theorem multiVizing_one_eq_vizing [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ 1 χ F) :
    (∀ (i : ℕ), i < F.leaves.length → rotateMultiFan χ F i = rotateFan χ F.toSimple i) ∧
    (G.multiVizing κ χ F).1 = (G.vizing κ χ F.toSimple).1 := by
  have hS := hF.toSimple_isVizingFan hχ
  have hpar := hF.one_parent_eq hχ
  have hlen := F.toSimple_leaves_length
  have htoM_leaves : ∀ (r : ℕ) (hr : r < F.leaves.length),
      (F.toSimple.toMulti.leaves[r]'(by rw [F.toSimple.toMulti_leaves_length, hlen]; exact hr)).vertex =
        F.leaves[r].vertex ∧
      (F.toSimple.toMulti.leaves[r]'(by rw [F.toSimple.toMulti_leaves_length, hlen]; exact hr)).edge =
        F.leaves[r].edge ∧
      (F.toSimple.toMulti.leaves[r]'(by rw [F.toSimple.toMulti_leaves_length, hlen]; exact hr)).colors =
        F.leaves[r].colors := by
    intro r hr
    rw [F.toSimple.toMulti_leaves_getElem (by rw [hlen]; exact hr)]
    have hsing := singleton_of_card_one (hF.leaf_colors_card F.leaves[r] (List.getElem_mem hr))
    refine ⟨by simp [MultiVizingFan.toSimple], by simp [MultiVizingFan.toSimple], ?_⟩
    simpa [MultiVizingFan.toSimple] using hsing.symm
  have hche_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
      F.parentChainEdges i = F.toSimple.toMulti.parentChainEdges i := by
    intro i hi
    have hpF : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
      fun r hr hpos => hF.parent_lt hr hpos
    rw [F.toSimple.toMulti_parentChainEdges (by rw [hlen]; exact hi)]
    have hlen1 : (F.parentChainEdges i).length = i + 1 := by
      rw [MultiVizingFan.parentChainEdges_length hpF hi, MultiVizingFan.parentChain_of_pred hpar hi,
        List.length_range]
    have hlen2 : (F.toSimple.leafEdges.take (i + 1)).length = i + 1 := by
      simp [VizingFan.leafEdges, hlen]; omega
    refine List.ext_getElem (by omega) fun t ht₁ ht₂ => ?_
    rw [MultiVizingFan.parentChainEdges_getElem hpF hi ht₁]
    have ht_lt : t < i + 1 := by omega
    have hch_t : (F.parentChain i)[t]'(by rw [MultiVizingFan.parentChain_of_pred hpar hi, List.length_range]; exact ht_lt) = t := by
      simp [MultiVizingFan.parentChain_of_pred hpar hi]
    simp only [hch_t]
    simp [VizingFan.leafEdges, MultiVizingFan.toSimple]
  have hrot_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
      rotateMultiFan χ F i = rotateFan χ F.toSimple i := by
    intro i hi
    rw [← rotateMultiFan_toMulti_eq_rotateFan hS (by rw [hlen]; exact hi)]
    funext e
    simp only [rotateMultiFan, hche_eq i hi]
  refine ⟨hrot_eq, ?_⟩
  rw [← multiVizing_toMulti_eq_vizing hχ hS]
  have hlast_eq : F.lastColors = F.toSimple.toMulti.lastColors := by
    have hneS : F.toSimple.leaves ≠ [] := hS.nonempty
    have hneM : F.toSimple.toMulti.leaves ≠ [] := by
      intro h; apply hneS; simpa [VizingFan.toMulti] using h
    rw [F.lastColors_eq_getElem hF.nonempty, F.toSimple.toMulti.lastColors_eq_getElem hneM]
    have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hlenM : F.toSimple.toMulti.leaves.length = F.leaves.length := by
      rw [F.toSimple.toMulti_leaves_length, hlen]
    simp only [hlenM]
    exact (htoM_leaves (F.leaves.length - 1) (by omega)).2.2.symm
  have hinit_eq : F.initColorsUnion = F.toSimple.toMulti.initColorsUnion := by
    have hlenM : F.toSimple.toMulti.leaves.length = F.leaves.length := by
      rw [F.toSimple.toMulti_leaves_length, hlen]
    ext c
    simp only [MultiVizingFan.mem_initColorsUnion, hlenM]
    constructor
    · rintro ⟨i, hi, hci⟩
      exact ⟨i, hi, by rw [(htoM_leaves i (by omega)).2.2]; exact hci⟩
    · rintro ⟨i, hi, hci⟩
      rw [(htoM_leaves i (by omega)).2.2] at hci
      exact ⟨i, hi, hci⟩
  have hcol_eq : G.multiVizingColor κ χ F = G.multiVizingColor κ χ F.toSimple.toMulti := by
    simp only [multiVizingColor, hlast_eq, hinit_eq, VizingFan.toMulti_center,
      MultiVizingFan.toSimple_center]
    rfl
  have htriv_eq : F.IsTrivial G κ χ ↔ F.toSimple.toMulti.IsTrivial G κ χ := by
    simp [MultiVizingFan.IsTrivial, hlast_eq]
  have hlenM : F.toSimple.toMulti.leaves.length = F.leaves.length := by
    rw [F.toSimple.toMulti_leaves_length, hlen]
  have hpos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : F.leaves.length - 1 < F.leaves.length := by omega
  by_cases htriv : F.IsTrivial G κ χ
  · have htriv' := htriv_eq.mp htriv
    have hk1' : F.toSimple.toMulti.leaves.length - 1 < F.toSimple.toMulti.leaves.length := by
      rw [hlenM]; exact hk1
    simp only [multiVizing, htriv, htriv', ↓reduceIte, hk1, hk1', ↓reduceDIte, hcol_eq]
    have hrot0 : rotateMultiFan χ F (F.leaves.length - 1) =
        rotateMultiFan χ F.toSimple.toMulti (F.toSimple.toMulti.leaves.length - 1) := by
      funext e; simp only [rotateMultiFan, hlenM, hche_eq (F.leaves.length - 1) hk1]
    have hed0 : (F.leaves[F.leaves.length - 1]'hk1).edge =
        (F.toSimple.toMulti.leaves[F.toSimple.toMulti.leaves.length - 1]'hk1').edge := by
      simp only [hlenM]; exact (htoM_leaves (F.leaves.length - 1) hk1).2.1.symm
    rw [hrot0, hed0]
  · have hnt' : ¬ F.toSimple.toMulti.IsTrivial G κ χ := fun h => htriv (htriv_eq.mpr h)
    have hP_eq : G.multiVizingPath κ χ F = G.multiVizingPath κ χ F.toSimple.toMulti := by
      simp [multiVizingPath, htriv, hnt', hcol_eq]
    have hy_eq : G.multiVizingPathEnd κ χ F = G.multiVizingPathEnd κ χ F.toSimple.toMulti := by
      simp [multiVizingPathEnd, htriv, hnt', hcol_eq]
    have hM' : G.IsMultiVizingFan κ 1 χ F.toSimple.toMulti := (isMultiVizingFan_toMulti_iff hχ).mpr hS
    obtain ⟨hj1, hcj⟩ := multiVizingRepeatIndex_spec hF htriv
    obtain ⟨hj1', hcj'⟩ := multiVizingRepeatIndex_spec hM' hnt'
    have hrep_eq : G.multiVizingRepeatIndex κ χ F = G.multiVizingRepeatIndex κ χ F.toSimple.toMulti := by
      rw [← hcol_eq] at hcj'
      have hj'_F : G.multiVizingRepeatIndex κ χ F.toSimple.toMulti + 1 < F.leaves.length := by
        rwa [hlenM] at hj1'
      rw [(htoM_leaves _ (by omega)).2.2] at hcj'
      exact hF.init_index_unique hj1 hj'_F hcj hcj'
    have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
    have hj' : G.multiVizingRepeatIndex κ χ F.toSimple.toMulti < F.toSimple.toMulti.leaves.length := by
      rw [hlenM, ← hrep_eq]; exact hj
    have hv_eq : (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).vertex =
        (F.toSimple.toMulti.leaves[G.multiVizingRepeatIndex κ χ F.toSimple.toMulti]'hj').vertex := by
      simp only [← hrep_eq]
      exact (htoM_leaves _ hj).1.symm
    have he_eq : (F.leaves[G.multiVizingRepeatIndex κ χ F]'hj).edge =
        (F.toSimple.toMulti.leaves[G.multiVizingRepeatIndex κ χ F.toSimple.toMulti]'hj').edge := by
      simp only [← hrep_eq]
      exact (htoM_leaves _ hj).2.1.symm
    have hk1' : F.toSimple.toMulti.leaves.length - 1 < F.toSimple.toMulti.leaves.length := by
      rw [hlenM]; exact hk1
    simp only [multiVizing, htriv, hnt', ↓reduceIte, hj, hj', ↓reduceDIte, hy_eq, hv_eq, hcol_eq,
      hP_eq, VizingFan.toMulti_prime, MultiVizingFan.toSimple_prime]
    split_ifs with hy
    · have hrot1 : rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F.toSimple.toMulti)
          (G.multiVizingPath κ χ F.toSimple.toMulti)) F (G.multiVizingRepeatIndex κ χ F) =
        rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F.toSimple.toMulti)
          (G.multiVizingPath κ χ F.toSimple.toMulti)) F.toSimple.toMulti
          (G.multiVizingRepeatIndex κ χ F.toSimple.toMulti) := by
        funext e; simp only [rotateMultiFan, ← hrep_eq, hche_eq _ hj]
      rw [hrot1, he_eq]
    · have hrot2 : rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F.toSimple.toMulti)
          (G.multiVizingPath κ χ F.toSimple.toMulti)) F (F.leaves.length - 1) =
        rotateMultiFan (flipPath χ F.prime (G.multiVizingColor κ χ F.toSimple.toMulti)
          (G.multiVizingPath κ χ F.toSimple.toMulti)) F.toSimple.toMulti
          (F.toSimple.toMulti.leaves.length - 1) := by
        funext e; simp only [rotateMultiFan, hlenM, hche_eq (F.leaves.length - 1) hk1]
      have hed2 : (F.leaves[F.leaves.length - 1]'hk1).edge =
          (F.toSimple.toMulti.leaves[F.toSimple.toMulti.leaves.length - 1]'hk1').edge := by
        simp only [hlenM]; exact (htoM_leaves (F.leaves.length - 1) hk1).2.1.symm
      rw [hrot2, hed2]

/-- Agreement of Definition A.4 (`IsMultiUAvoiding`) and Definition 5.7 (`IsUAvoiding`) at `μ = 1`. -/
theorem isMultiUAvoiding_toMulti_iff [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {U : Finset (UComponent V E)}
    {F : VizingFan V E} :
    G.IsMultiUAvoiding κ 1 χ U F.toMulti ↔ G.IsUAvoiding κ χ U F := by
  rw [IsMultiUAvoiding, IsUAvoiding, isMultiVizingFan_toMulti_iff hχ]
  refine and_congr_right fun _ => ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < F.toMulti.leaves.length := by rw [F.toMulti_leaves_length]; exact hi
    have hsub := h (F.toMulti.leaves[i]'hi') (List.getElem_mem hi')
    rw [F.toMulti_leaves_getElem hi] at hsub
    exact Finset.singleton_subset_iff.mp hsub
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    have hi' : i < F.leaves.length := by rwa [F.toMulti_leaves_length] at hi
    rw [F.toMulti_leaves_getElem hi']
    exact Finset.singleton_subset_iff.mpr (h F.leaves[i] (List.getElem_mem hi'))

/-- Agreement of `IsMultiVizingFanOfUEdge` and `IsVizingFanOfUEdge` on `F.toMulti`. -/
theorem isMultiVizingFanOfUEdge_toMulti_iff {F : VizingFan V E} {e : UEdge V E} :
    IsMultiVizingFanOfUEdge F.toMulti e ↔ IsVizingFanOfUEdge F e := by
  simp only [IsMultiVizingFanOfUEdge, IsVizingFanOfUEdge, VizingFan.toMulti]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hM, hv, he⟩
    have hne : F.leaves ≠ [] := by intro h; apply hM; simp [h]
    refine ⟨hne, ?_, ?_⟩
    · rw [MultiVizingFan.firstVertex_eq_getElem hM] at hv
      rw [VizingFan.firstVertex_eq_getElem hne]
      simpa using hv
    · rw [MultiVizingFan.firstEdge_eq_getElem hM] at he
      rw [VizingFan.firstEdge_eq_getElem hne]
      simpa using he
  · rintro ⟨hne, hv, he⟩
    have hM : (F.leaves.mapIdx fun i l =>
        MultiFanLeaf.mk l.vertex l.edge {l.color} (i - 1)) ≠ [] := by
      intro h; apply hne; simpa using h
    refine ⟨hM, ?_, ?_⟩
    · rw [MultiVizingFan.firstVertex_eq_getElem hM]
      rw [VizingFan.firstVertex_eq_getElem hne] at hv
      simpa using hv
    · rw [MultiVizingFan.firstEdge_eq_getElem hM]
      rw [VizingFan.firstEdge_eq_getElem hne] at he
      simpa using he

/-- Agreement of the `O(1)` damaged-component query `multiVizingDamagedQuery` and
`vizingDamagedQuery` at `μ = 1`. -/
theorem multiVizingDamagedQuery_toMulti [DecidableEq V] {G : EdgeGraph V E} {κ : ℕ}
    {χ : E → Option ℕ} (hχ : G.IsPartialColoring κ χ) {F : VizingFan V E}
    (hF : G.IsVizingFan κ χ F) :
    G.multiVizingDamagedQuery κ χ F.toMulti = G.vizingDamagedQuery κ χ F := by
  by_cases htriv : F.IsTrivial G κ χ
  · have htrivM : F.toMulti.IsTrivial G κ χ := (isTrivial_toMulti_iff hF.nonempty).mpr htriv
    simp [multiVizingDamagedQuery, vizingDamagedQuery, htriv, htrivM,
      multiVizingColor_toMulti hχ hF]
  · have hntM : ¬ F.toMulti.IsTrivial G κ χ := fun h => htriv ((isTrivial_toMulti_iff hF.nonempty).mp h)
    simp [multiVizingDamagedQuery, vizingDamagedQuery, htriv, hntM,
      multiVizingColor_toMulti hχ hF, multiVizingPathEnd_toMulti hχ hF]

end EdgeGraph

end Vizing
