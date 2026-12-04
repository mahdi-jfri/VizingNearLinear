module

public import Vizing.MultiConstructProg.UpdatePathCase1Model
public import Vizing.MultiConstruct.UpdatePathCase2
public import Vizing.MultiConstruct.UpdatePathCase2Prime

/-!
# Case 2 and Case 2' Precondition Setup (`Vizing/MultiConstructProg/UpdatePathCase2Model.lean`)

Provides `[Fintype V]`-free Word-RAM precondition setup lemmas for:

* `multiUpdatePathCase2_setup`: Case 2 (opposite-orientation collision `e' = e_new`).
* `multiUpdatePathCase2Prime_setup`: **new Case 2'** (parallel-edge collision `e' ≠ e_new`,
  `G.ends e' = G.ends e_new`, Appendix A.3).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open Vizing Vizing.DS9 Vizing.EdgeGraph

/-! ### Case 2 setup (`e' = e_new`, opposite orientation) -/

/-- All Word-RAM preconditions and step bounds needed by `multiUpdatePathCase2Prog`. -/
theorem multiUpdatePathCase2_setup {G : EdgeGraph ℕ ℕ} {κ μ α degBound : ℕ}
    (hdeg : ∀ v, G.deg v ≤ degBound)
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    (he_in_PF' : (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hdiff : (walkVerticesFrom G F'.center (st.pref F'))[
        (st.pref F').idxOf ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)]? ≠
      some (pathEnd G F.center (st.pref F))) :
    let e_new := (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext
    let χ₁ := Function.update st.χ e_new none
    let r₁ := multiVizingAt G κ χ₁ F
    let r₂ := multiVizingAt G κ r₁.1 F'
    e_new ∈ G.edges ∧
    (multiRepeatColor F ∉ G.miss κ χ₁ F.center ∧
      G.IsMultiVizingFan κ μ χ₁ F ∧ ¬ F.IsTrivial G κ χ₁) ∧
    (multiRepeatColor F' ∉ G.miss κ r₁.1 F'.center ∧
      G.IsMultiVizingFan κ μ r₁.1 F' ∧ ¬ F'.IsTrivial G κ r₁.1) ∧
    r₁.2 ≤ 2 * degBound + μ + (st.pref F).length + 1 ∧
    r₂.2 ≤ 2 * degBound + μ + (st.pref F').length + 1 ∧
    F.leaves.length ≤ degBound ∧ F'.leaves.length ≤ degBound := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem
  have hF := hFA.1
  have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem
  have hF' := hFA'.1
  have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hF'_prime : F'.prime = α := hFeF'.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).2
  obtain ⟨hP_spec, hP_ne, hc_not_u, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, hc'_not_u', _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1
  have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hne_c'α : G.multiVizingColor κ st.χ F' ≠ α := hF'_prime ▸ multiVizingColor_ne_prime hF' hF'_nt
  set P := G.multiVizingPath κ st.χ F
  set P' := G.multiVizingPath κ st.χ F'
  set PF := st.pref F
  set PF' := st.pref F'
  set k := PF.length
  set e_new := P[k]'hnext
  set k' := PF'.idxOf e_new
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he_in_PF'
  have hk'_lt_P' : k' < P'.length := by omega
  have he_new_P' : P'[k']'hk'_lt_P' = e_new :=
    ((List.getElem_of_eq hPF'_eq hk'_lt_PF').trans List.getElem_take).symm.trans (List.getElem_idxOf hk'_lt_PF')
  have hx_eq : pathEnd G F.center PF = vsP[k]'(by rw [hwP.1]; omega) := by
    conv_lhs => rw [hPF_eq]; exact pathEnd_take hwP hhP hPF_le
  have hvs_eq : walkVerticesFrom G F.center PF = vsP.take (k + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center PF' = vsP'.take (PF'.length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  have hvs'_k'_ne : vsP'[k']'(by rw [hwP'.1]; omega) ≠ vsP[k]'(by rw [hwP.1]; omega) := by
    intro heq; apply hdiff
    rw [hvs'_eq, hx_eq, List.getElem?_eq_getElem (by rw [List.length_take, hwP'.1]; omega),
      List.getElem_take, heq]
  obtain ⟨hk_pos, hk'_pos, _, _⟩ := multi_case2_indices_pos hinv hFmem hF'mem hFF'
    hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime hne_c'α hnext hPF_min
    hk'_lt_PF' hk'_lt_P' he_new_P' hvs'_k'_ne
  have hk_pos' : 0 < k := hk_pos
  have hk'_pos' : 0 < k' := hk'_pos
  have he_new_step := hwP.2 k hnext
  have he_new_memG : e_new ∈ G.edges := he_new_step.1
  let χ₁ := Function.update st.χ e_new none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := hχ.update_none e_new
  have hmiss_χ_χ₁ : ∀ v c, c ∈ G.miss κ st.χ v → c ∈ G.miss κ χ₁ v := by
    intro v c hc; rw [mem_miss] at hc ⊢
    refine ⟨hc.1, fun e he hv hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · rw [show χ₁ e = st.χ e from Function.update_of_ne h1 _ _] at hupd; exact hc.2 e he hv hupd
  have he_new_not_F : e_new ∉ F.leafEdges :=
    path_getElem_not_mem_multiLeafEdges hF hwP hhP hnodupP hk_pos' hnext
  have he_new_not_F' : e_new ∉ F'.leafEdges := by
    rw [← he_new_P']; exact path_getElem_not_mem_multiLeafEdges hF' hwP' hhP' hnodupP' hk'_pos' hk'_lt_P'
  have hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu => Function.update_of_ne ?_ _ _
    intro h1; subst h1; exact center_not_mem_ends_of_pos hwP hhP hnodupP hk_pos' hnext hu
  have hF_valid₁ : G.IsMultiVizingFan κ μ χ₁ F :=
    isMultiVizingFan_of_agree_on_vertices hF
      (fun e he => Function.update_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he)) _ _)
      hmiss_u_eq (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd))
  have hF_nt₁ : ¬ F.IsTrivial G κ χ₁ := by simp only [MultiVizingFan.IsTrivial, hmiss_u_eq]; exact hF_nt
  have hc_not₁ : multiRepeatColor F ∉ G.miss κ χ₁ F.center := by
    rw [multiRepeatColor_eq hF_nt, hmiss_u_eq]; exact hc_not_u
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' := multiLeafEdges_disjoint_of_vertexDisjoint hF hF' hvd_FF'
  have hχ₁_Q : ∀ e ∈ P.take k, χ₁ e = st.χ e := fun e he =>
    Function.update_of_ne (fun h => by
      rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
      simp only [List.length_take, List.getElem_take] at hi heq
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
      have : i = k := by simpa using congrArg Fin.val hfin
      omega) _ _
  have hmiss_end : (if k % 2 = 0 then G.multiVizingColor κ st.χ F else F.prime) ∈
      G.miss κ χ₁ (vsP[k]'(by rw [hwP.1]; omega)) := by
    have hck := hAltP k hnext
    rw [mem_miss]
    refine ⟨hχ.color_bounds he_new_memG hck, fun e he hv hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · rw [show χ₁ e = st.χ e from Function.update_of_ne h1 _ _] at hupd
      exact h1 (hχ.eq_of_mem_ends_color he he_new_memG hv
        (by rw [he_new_step.2]; exact Sym2.mem_mk_left _ _) hupd hck)
  obtain ⟨_, _, _, _, _, _, _, _, hagree1, hmiss_old1, _, _⟩ :=
    multiVizingAt_case2_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
      hk_pos' hnext hχ₁_Q
      (fun e he => Function.update_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he)) _ _)
      hmiss_u_eq (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_end
  set χ₂ := (multiVizingAt G κ χ₁ F).1
  have hmiss_χ₂_F' : ∀ v ∈ F'.vertexSet, ∀ d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v hv d hd
    by_contra hnot
    rcases hmiss_old1 v d hd (hmiss_χ_χ₁ v d hd) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hvd_FF' (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) hv
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) hv
  have hmiss_u'_eq : G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    have he_not_F : e ∉ F.leafEdges := by
      intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
      rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hu'
      rcases hu' with hc | hc
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc]) (by simp : F'.center ∈ F'.vertexSet)
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
          (by simp : F'.center ∈ F'.vertexSet)
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'
    have he_not_PF : e ∉ PF := fun hmem =>
      edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' (hPF_eq ▸ hmem) hu'
    rw [hagree1 e he_not_F (fun h => he_not_PF (hPF_eq ▸ h))]
    refine Function.update_of_ne ?_ _ _
    intro h1; subst h1
    exact center_not_mem_ends_of_pos hwP' hhP' hnodupP' hk'_pos' hk'_lt_P' (he_new_P'.symm ▸ hu')
  have hF'_valid₂ : G.IsMultiVizingFan κ μ χ₂ F' := by
    refine isMultiVizingFan_of_agree_on_vertices hF' (fun e he => ?_) hmiss_u'_eq
      (fun l hl d hd => hmiss_χ₂_F' _ (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
        (hF'.leaf_colors_miss l hl hd))
    rw [hagree1 e (fun h => hF_disj_F' e h he) (fun h => hPF_disj_F' e (hPF_eq ▸ h) he)]
    exact Function.update_of_ne (fun h : e = e_new => he_new_not_F' (h ▸ he)) _ _
  have hF'_nt₂ : ¬ F'.IsTrivial G κ χ₂ := by simp only [MultiVizingFan.IsTrivial, hmiss_u'_eq]; exact hF'_nt
  have hc'_not₂ : multiRepeatColor F' ∉ G.miss κ χ₂ F'.center := by
    rw [multiRepeatColor_eq hF'_nt, hmiss_u'_eq]; exact hc'_not_u'
  obtain ⟨_, _, _, hr1_le, hr2_le⟩ :=
    multiUpdatePathCase2_preserves hinv hFmem hF'mem hFF' hnext hPF_min he_in_PF' hdiff
  exact ⟨he_new_memG, ⟨hc_not₁, hF_valid₁, hF_nt₁⟩, ⟨hc'_not₂, hF'_valid₂, hF'_nt₂⟩,
    le_trans hr1_le (by change 2 * G.deg F.center + μ + (st.pref F).length + 1 ≤ _; have := hdeg F.center; omega),
    le_trans hr2_le (by change 2 * G.deg F'.center + μ + PF'.length + 1 ≤ 2 * degBound + μ + PF'.length + 1; have := hdeg F'.center; omega),
    le_trans hF.length_le_deg (hdeg F.center),
    le_trans hF'.length_le_deg (hdeg F'.center)⟩

/-! ### Case 2' setup (`e' ≠ e_new`, parallel edge `G.ends e' = G.ends e_new`, Appendix A.3) -/

/-- All Word-RAM preconditions and step bounds needed by `multiUpdatePathCase2PrimeProg`. -/
theorem multiUpdatePathCase2Prime_setup {G : EdgeGraph ℕ ℕ} {κ μ α degBound : ℕ}
    (hdeg : ∀ v, G.deg v ≤ degBound)
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ)
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hPF_len : (st.pref F).length + 1 = st.L)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    {e' : ℕ} (he'_in_PF' : e' ∈ st.pref F')
    (he'_ne : e' ≠ (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)
    (he'_par : G.ends e' = G.ends ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)) :
    let e_new := (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext
    let χ₁ := Function.update (Function.update st.χ e_new none) e' none
    let r₁ := G.multiVizing κ χ₁ F
    let r₂ := G.multiVizing κ r₁.1 F'
    F ≠ F' ∧
    e_new ∈ G.edges ∧ e' ∈ G.edges ∧
    (multiRepeatColor F ∉ G.miss κ χ₁ F.center ∧
      multiVizingAt G κ χ₁ F = r₁ ∧
      G.IsMultiVizingFan κ μ χ₁ F ∧ ¬ F.IsTrivial G κ χ₁) ∧
    (multiRepeatColor F' ∉ G.miss κ r₁.1 F'.center ∧
      multiVizingAt G κ r₁.1 F' = r₂ ∧
      G.IsMultiVizingFan κ μ r₁.1 F' ∧ ¬ F'.IsTrivial G κ r₁.1) ∧
    r₂.1 e_new = none ∧
    1 ≤ F.prime ∧ F.prime ≤ κ ∧
    (∀ z ∈ G.ends e_new, F.prime ∈ G.miss κ r₂.1 z) ∧
    r₁.2 ≤ 2 * degBound + μ + (st.pref F).length + 1 ∧
    r₂.2 ≤ 2 * degBound + μ + (st.pref F').length + 1 ∧
    F.leaves.length ≤ degBound ∧ F'.leaves.length ≤ degBound := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem
  have hF := hFA.1
  have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem
  have hF' := hFA'.1
  have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hF'_prime : F'.prime = α := hFeF'.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).2
  obtain ⟨hP_spec, hP_ne, hc_not_u, _, hα_Icc⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, hc'_not_u', _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1
  have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  set P := G.multiVizingPath κ st.χ F
  set P' := G.multiVizingPath κ st.χ F'
  set PF := st.pref F
  set PF' := st.pref F'
  set k := PF.length
  set e_new := P[k]'hnext
  set k' := PF'.idxOf e'
  obtain ⟨hFF', _, _, hk_ge2, hk'_eq_k, _, ⟨hk'_lt_P', he'_P', hvs'_y, _⟩⟩ :=
    multi_case2'_props hinv hFmem hF'mem rfl rfl hnext hPF_len hPF_min he'_in_PF' he'_ne he'_par
      hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime
  have hk_ge2' : 2 ≤ k := hk_ge2
  have hk'_eq_k' : k' = k := hk'_eq_k
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he'_in_PF'
  have hk_pos : 0 < k := by omega
  have hk'_pos : 0 < k' := by omega
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hvs_eq : walkVerticesFrom G F.center PF = vsP.take (k + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center PF' = vsP'.take (PF'.length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  have he_new_step := hwP.2 k hnext
  have he'_step := hwP'.2 k' hk'_lt_P'
  rw [he'_P'] at he'_step
  have he_new_memG : e_new ∈ G.edges := he_new_step.1
  have he'_memG : e' ∈ G.edges := he'_step.1
  let χ₁ := Function.update (Function.update st.χ e_new none) e' none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := (hχ.update_none e_new).update_none e'
  have hχ₁_of_ne : ∀ {e : ℕ}, e ≠ e_new → e ≠ e' → χ₁ e = st.χ e := fun h1 h2 => by
    simp only [χ₁, Function.update_of_ne h2, Function.update_of_ne h1]
  have hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v := by
    intro v d hd; rw [mem_miss] at hd ⊢
    refine ⟨hd.1, fun e he hv hupd => ?_⟩
    by_cases h2 : e = e'
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e_new
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd; exact hd.2 e he hv hupd
  have he_new_not_F : e_new ∉ F.leafEdges :=
    path_getElem_not_mem_multiLeafEdges hF hwP hhP hnodupP hk_pos hnext
  have hPF'_disj_F : ∀ e ∈ PF', e ∉ F.leafEdges := by
    intro e hePF' hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    rw [hvs'_eq] at hnc; rw [hPF'_eq] at hePF'
    exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc hePF'
      (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' := multiLeafEdges_disjoint_of_vertexDisjoint hF hF' hvd_FF'
  have hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu => hχ₁_of_ne ?_ ?_
    · intro h1; subst h1; exact center_not_mem_ends_of_pos hwP hhP hnodupP hk_pos hnext hu
    · intro h2; subst h2
      have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
      rw [hvs'_eq] at hnc
      exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc
        (hPF'_eq ▸ he'_in_PF') hu
  have hF_valid₁ : G.IsMultiVizingFan κ μ χ₁ F :=
    isMultiVizingFan_of_agree_on_vertices hF
      (fun e he => hχ₁_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he))
        (fun h : e = e' => hPF'_disj_F e' he'_in_PF' (h ▸ he)))
      hmiss_u_eq (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd))
  have hF_nt₁ : ¬ F.IsTrivial G κ χ₁ := by simp only [MultiVizingFan.IsTrivial, hmiss_u_eq]; exact hF_nt
  have hc_not₁ : multiRepeatColor F ∉ G.miss κ χ₁ F.center := by
    rw [multiRepeatColor_eq hF_nt, hmiss_u_eq]; exact hc_not_u
  have hmv1_eq : multiVizingAt G κ χ₁ F = G.multiVizing κ χ₁ F := by
    simp only [multiVizingAt, hc_not₁, ↓reduceIte]
  have hχ₁_Q : ∀ e ∈ P.take k, χ₁ e = st.χ e := by
    intro e he; refine hχ₁_of_ne ?_ ?_
    · intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
      simp only [List.length_take, List.getElem_take] at hi heq
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
      have : i = k := by simpa using congrArg Fin.val hfin
      omega
    · intro h; subst h
      exact Finset.disjoint_left.mp (h75.pref_edge_disjoint hFmem hF'mem hFF')
        (List.mem_toFinset.mpr (by change e ∈ PF; rwa [hPF_eq])) (List.mem_toFinset.mpr he'_in_PF')
  have hmiss_end : (if k % 2 = 0 then G.multiVizingColor κ st.χ F else F.prime) ∈
      G.miss κ χ₁ (vsP[k]'(by rw [hwP.1]; omega)) := by
    have hck := hAltP k hnext
    rw [mem_miss]
    refine ⟨hχ.color_bounds he_new_memG hck, fun e he hv hupd => ?_⟩
    by_cases h2 : e = e'
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e_new
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he he_new_memG hv
          (by rw [he_new_step.2]; exact Sym2.mem_mk_left _ _) hupd hck)
  obtain ⟨_, _, _, _, _, hext1, _, _, hagree1, hmiss_old1, hmiss_new1, _⟩ :=
    multiVizingAt_case2_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
      hk_pos hnext hχ₁_Q
      (fun e he => hχ₁_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he))
        (fun h : e = e' => hPF'_disj_F e' he'_in_PF' (h ▸ he)))
      hmiss_u_eq (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_end
  rw [hmv1_eq] at hext1 hagree1 hmiss_old1 hmiss_new1
  set χ₂ := (G.multiVizing κ χ₁ F).1
  have hχ₂_col : G.IsPartialColoring κ χ₂ := hext1.1
  have hmiss_χ₂_F' : ∀ v ∈ F'.vertexSet, ∀ d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v hv d hd
    by_contra hnot
    rcases hmiss_old1 v d hd (hmiss_χ_χ₁ v d hd) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hvd_FF' (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) hv
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) hv
  have hu'_not_e' : F'.center ∉ G.ends e' :=
    he'_P' ▸ center_not_mem_ends_of_pos hwP' hhP' hnodupP' hk'_pos hk'_lt_P'
  have hmiss_u'_eq : G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    have he_not_F : e ∉ F.leafEdges := by
      intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
      rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hu'
      rcases hu' with hc | hc
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc]) (by simp : F'.center ∈ F'.vertexSet)
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
          (by simp : F'.center ∈ F'.vertexSet)
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'
    have he_not_PF : e ∉ PF := fun hmem =>
      edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' (hPF_eq ▸ hmem) hu'
    rw [hagree1 e he_not_F (fun h => he_not_PF (hPF_eq ▸ h))]
    exact hχ₁_of_ne (fun h1 => hu'_not_e' (he'_par ▸ h1 ▸ hu')) (fun h2 => hu'_not_e' (h2 ▸ hu'))
  have he'_not_F' : e' ∉ F'.leafEdges := by
    rw [← he'_P']; exact path_getElem_not_mem_multiLeafEdges hF' hwP' hhP' hnodupP' hk'_pos hk'_lt_P'
  have he_new_not_F' : e_new ∉ F'.leafEdges := by
    intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, heq⟩ := hmem
    exact hu'_not_e' (by rw [he'_par, ← heq, (hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF'_valid₂ : G.IsMultiVizingFan κ μ χ₂ F' := by
    refine isMultiVizingFan_of_agree_on_vertices hF' (fun e he => ?_) hmiss_u'_eq
      (fun l hl d hd => hmiss_χ₂_F' _ (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
        (hF'.leaf_colors_miss l hl hd))
    rw [hagree1 e (fun h => hF_disj_F' e h he) (fun h => hPF_disj_F' e (hPF_eq ▸ h) he)]
    exact hχ₁_of_ne (fun h : e = e_new => he_new_not_F' (h ▸ he)) (fun h : e = e' => he'_not_F' (h ▸ he))
  have hF'_nt₂ : ¬ F'.IsTrivial G κ χ₂ := by simp only [MultiVizingFan.IsTrivial, hmiss_u'_eq]; exact hF'_nt
  have hc'_not₂ : multiRepeatColor F' ∉ G.miss κ χ₂ F'.center := by
    rw [multiRepeatColor_eq hF'_nt, hmiss_u'_eq]; exact hc'_not_u'
  have hmv2_eq : multiVizingAt G κ χ₂ F' = G.multiVizing κ χ₂ F' := by
    simp only [multiVizingAt, hc'_not₂, ↓reduceIte]
  obtain ⟨_, hc2p_inv, _, _, hr1_le, hr2_le⟩ :=
    multiUpdatePathCase2'_preserves hinv hFmem hF'mem hnext hPF_len hPF_min he'_in_PF' he'_ne he'_par
  have hχ₄_proper : G.IsPartialColoring κ (Function.update (G.multiVizing κ χ₂ F').1 e_new (some F.prime)) :=
    hc2p_inv.isPartial
  have he_new_none₂ : χ₂ e_new = none := by
    rw [hagree1 e_new he_new_not_F (fun h => by
      obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
      simp only [List.length_take, List.getElem_take] at hi heq
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
      have : i = k := by simpa using congrArg Fin.val hfin
      omega)]
    simp only [χ₁, Function.update_of_ne he'_ne.symm, Function.update_self]
  have he_new_none₃ : (G.multiVizing κ χ₂ F').1 e_new = none := by
    have hP'_Q : ∀ e ∈ P'.take k', χ₂ e = st.χ e := by
      intro e he
      have hePF' : e ∈ PF' := by
        rw [hPF'_eq]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
        simp only [List.length_take] at hi
        exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp⟩
      have he_not_PF : e ∉ PF := fun hm =>
        Finset.disjoint_left.mp (h75.pref_edge_disjoint hFmem hF'mem hFF')
          (List.mem_toFinset.mpr hm) (List.mem_toFinset.mpr hePF')
      rw [hagree1 e (hPF'_disj_F e hePF') (fun h => he_not_PF (hPF_eq ▸ h))]
      refine hχ₁_of_ne (fun h1 => ?_) (fun h2 => ?_)
      · exact he'_ne (hinv.pref_ends_inj hF'mem he'_in_PF' (h1 ▸ hePF') he'_par)
      · rw [h2] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
        simp only [List.length_take, List.getElem_take] at hi heq
        have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k', hk'_lt_P'⟩) (heq.trans he'_P'.symm)
        have : i = k' := by simpa using congrArg Fin.val hfin
        omega
    have hmiss_end' : (if k' % 2 = 0 then G.multiVizingColor κ st.χ F' else F'.prime) ∈
        G.miss κ χ₂ (vsP'[k']'(by rw [hwP'.1]; omega)) := by
      have hck' := hAltP' k' hk'_lt_P'
      rw [he'_P'] at hck'
      have hm1 : (if k' % 2 = 0 then G.multiVizingColor κ st.χ F' else F'.prime) ∈
          G.miss κ χ₁ (vsP'[k']'(by rw [hwP'.1]; omega)) := by
        rw [mem_miss]; refine ⟨hχ.color_bounds he'_memG hck', fun e he hv hupd => ?_⟩
        by_cases h2 : e = e'
        · subst h2; simp [χ₁] at hupd
        · by_cases h1 : e = e_new
          · subst h1; simp [χ₁, h2] at hupd
          · rw [hχ₁_of_ne h1 h2] at hupd
            exact h2 (hχ.eq_of_mem_ends_color he he'_memG hv
              (by rw [he'_step.2]; exact Sym2.mem_mk_left _ _) hupd hck')
      by_contra hnot
      rcases hmiss_new1 _ _ hm1 hnot with ⟨l, hl, heq, hlcol⟩ | ⟨heq, _⟩ | heq
      · have hml := hF.leaf_colors_miss l hl hlcol
        rw [← heq] at hml
        exact (mem_miss.mp hml).2 e' he'_memG (by rw [he'_step.2]; exact Sym2.mem_mk_left _ _) hck'
      · have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
        rw [hvs'_eq] at hnc
        exact hnc (List.mem_iff_getElem.mpr ⟨k', by rw [List.length_take, hwP'.1]; omega,
          by rw [List.getElem_take]; exact heq⟩)
      · have hne := (List.nodup_iff_injective_getElem.mp hnodupP)
          (a₁ := ⟨k, by rw [hwP.1]; omega⟩) (a₂ := ⟨k + 1, by rw [hwP.1]; omega⟩) (heq.symm.trans hvs'_y)
        have : k = k + 1 := by simpa using congrArg Fin.val hne
        omega
    obtain ⟨_, _, _, _, _, _, _, _, hagree2, _, _, _⟩ :=
      multiVizingAt_case2_step hχ hχ₂_col hF' hF'_nt hP'_spec hwP' hhP' hnodupP' rfl
        hk'_pos hk'_lt_P' hP'_Q
        (fun e he => by
          rw [hagree1 e (fun h => hF_disj_F' e h he) (fun h => hPF_disj_F' e (hPF_eq ▸ h) he)]
          exact hχ₁_of_ne (fun h : e = e_new => he_new_not_F' (h ▸ he)) (fun h : e = e' => he'_not_F' (h ▸ he)))
        hmiss_u'_eq
        (fun l hl d hd => hmiss_χ₂_F' _ (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
          (hF'.leaf_colors_miss l hl hd))
        hmiss_end'
    rw [hmv2_eq] at hagree2
    rw [hagree2 e_new he_new_not_F' (fun h => by
      have hePF' : e_new ∈ PF' := by
        rw [hPF'_eq]; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem h
        simp only [List.length_take] at hi
        exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp [← heq]⟩
      exact he'_ne (hinv.pref_ends_inj hF'mem he'_in_PF' hePF' he'_par))]
    exact he_new_none₂
  have hmiss_α : ∀ z ∈ G.ends e_new, F.prime ∈ G.miss κ (G.multiVizing κ χ₂ F').1 z := by
    intro z hz
    rw [mem_miss]
    refine ⟨Finset.mem_Icc.mp hα_Icc, fun e he hze hcol => ?_⟩
    have hne : e ≠ e_new := fun h => by rw [h, he_new_none₃] at hcol; simp at hcol
    have h1 : Function.update (G.multiVizing κ χ₂ F').1 e_new (some F.prime) e = some F.prime := by
      rw [Function.update_of_ne hne]; exact hcol
    have h2 : Function.update (G.multiVizing κ χ₂ F').1 e_new (some F.prime) e_new = some F.prime :=
      Function.update_self _ _ _
    exact hne (hχ₄_proper.eq_of_mem_ends_color he he_new_memG hze hz h1 h2)
  exact ⟨hFF', he_new_memG, he'_memG,
    ⟨hc_not₁, hmv1_eq, hF_valid₁, hF_nt₁⟩,
    ⟨hc'_not₂, hmv2_eq, hF'_valid₂, hF'_nt₂⟩,
    he_new_none₃, (Finset.mem_Icc.mp hα_Icc).1, (Finset.mem_Icc.mp hα_Icc).2, hmiss_α,
    le_trans hr1_le (by change 2 * G.deg F.center + μ + (st.pref F).length + 1 ≤ _; have := hdeg F.center; omega),
    le_trans hr2_le (by change 2 * G.deg F'.center + μ + PF'.length + 1 ≤ 2 * degBound + μ + PF'.length + 1; have := hdeg F'.center; omega),
    le_trans hF.length_le_deg (hdeg F.center),
    le_trans hF'.length_le_deg (hdeg F'.center)⟩

end Vizing.MultiConstructProg
