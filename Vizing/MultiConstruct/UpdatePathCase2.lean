module

public import Vizing.MultiConstruct.UpdatePathCase1
import Vizing.ConstructUFans.UpdatePathCase1

/-!
# Case 2 preservation for multigraph Algorithm 5 (`Update-Path`)

This module proves that Case 2 of multigraph `Update-Path` (Appendix A.3 / Section 7.2,
`vizing-for-multi.tex:145`, `build-ufans.tex:162–168`) preserves `MultiReduceInv`, extends the
coloring to 1 more edge, increases `EdgeGraph.colorCount` by at most 2 per color, and satisfies the
`multiVizingAt` step bounds.

Case 2 occurs when the next edge `e_new = (x, y)` of `multiVizingPath(F)` already lies in
`P_{F'}` for some `F' ∈ ℱ \ {F}` in the **opposite** orientation (`y` precedes `x` on `P_{F'}`).
Uncoloring `e_new` truncates `multiVizingPath(F)` to `P_F` (length `k > 0`) and
`multiVizingPath(F')` to `P'_{< k'}` (length `k' > 0`), allowing `multiVizing(F)` and
`multiVizing(F')` to run sequentially without interfering.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- In Case 2 of multigraph `Update-Path` (where `e_new = P[k] = P'[k']` appears in opposite
orientations on `P_F` and `P_{F'}`, and `|P_F| ≤ |P_{F'}|`), both truncation indices `k` and `k'`
are strictly positive. -/
theorem multi_case2_indices_pos [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {vsP vsP' : List V}
    (hwP : G.WalkVertices (G.multiVizingPath κ st.χ F) vsP)
    (hhP : vsP.head? = some F.center)
    (hwP' : G.WalkVertices (G.multiVizingPath κ st.χ F') vsP')
    (hhP' : vsP'.head? = some F'.center)
    (hAltP : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F) F.prime
      (G.multiVizingPath κ st.χ F))
    (hAltP' : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F') F'.prime
      (G.multiVizingPath κ st.χ F'))
    (hF_prime : F.prime = α) (hF'_prime : F'.prime = α)
    (hne_c'α : G.multiVizingColor κ st.χ F' ≠ α)
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    {k' : ℕ} (hk'_lt_PF' : k' < (st.pref F').length)
    (hk'_lt_P' : k' < (G.multiVizingPath κ st.χ F').length)
    (he_new_P' : (G.multiVizingPath κ st.χ F')[k']'hk'_lt_P' =
      (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)
    (hvs'_k'_ne : vsP'[k']'(by rw [hwP'.1]; omega) ≠
      vsP[(st.pref F).length]'(by rw [hwP.1]; omega)) :
    0 < (st.pref F).length ∧ 0 < k' ∧
    vsP'[k']'(by rw [hwP'.1]; omega) = vsP[(st.pref F).length + 1]'(by rw [hwP.1]; omega) ∧
    vsP'[k' + 1]'(by rw [hwP'.1]; omega) = vsP[(st.pref F).length]'(by rw [hwP.1]; omega) := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1
  have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hstepP := hwP.2 (st.pref F).length hnext
  have hstepP' := hwP'.2 k' hk'_lt_P'
  have hends_eq : s(vsP'[k']'(by rw [hwP'.1]; omega), vsP'[k' + 1]'(by rw [hwP'.1]; omega)) =
      s(vsP[(st.pref F).length]'(by rw [hwP.1]; omega),
        vsP[(st.pref F).length + 1]'(by rw [hwP.1]; omega)) := by
    rw [← hstepP'.2, he_new_P', hstepP.2]
  rw [Sym2.eq_iff] at hends_eq
  have ⟨hvs'_y, hvs'_x⟩ :
      vsP'[k']'(by rw [hwP'.1]; omega) = vsP[(st.pref F).length + 1]'(by rw [hwP.1]; omega) ∧
      vsP'[k' + 1]'(by rw [hwP'.1]; omega) = vsP[(st.pref F).length]'(by rw [hwP.1]; omega) := by
    rcases hends_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hvs'_k'_ne
    · exact ⟨h1, h2⟩
  have hk_pos : 0 < (st.pref F).length := by
    by_contra hk0
    have hk_eq0 : (st.pref F).length = 0 := by omega
    have hx_u : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) = F.center := by
      cases vsP with
      | nil => exact absurd hwP.1 (by simp)
      | cons a t => simpa [hk_eq0] using hhP
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    have hvs'_eq : walkVerticesFrom G F'.center (st.pref F') =
        vsP'.take ((st.pref F').length + 1) := by
      conv_lhs => rw [hPF'_eq]
      exact walkVerticesFrom_take hwP' hhP' hPF'_le
    rw [hvs'_eq] at hnc
    apply hnc
    refine List.mem_iff_getElem.mpr ⟨k' + 1, by rw [List.length_take, hwP'.1]; omega, ?_⟩
    rw [List.getElem_take, hvs'_x, hx_u]
  have hk'_pos : 0 < k' := by
    by_contra hk'0
    have hk'_eq0 : k' = 0 := by omega
    have hcol_enew_c' :
        st.χ (G.multiVizingPath κ st.χ F)[(st.pref F).length] =
          some (G.multiVizingColor κ st.χ F') := by
      rw [← he_new_P']
      have := hAltP' k' hk'_lt_P'
      have hk'_mod : k' % 2 = 0 := by omega
      simp only [hk'_mod, ↓reduceIte] at this
      exact this
    have hk_even : (st.pref F).length % 2 = 0 := by
      by_contra hodd
      have := hAltP (st.pref F).length hnext
      simp only [hodd, ↓reduceIte, hF_prime] at this
      rw [hcol_enew_c', Option.some.injEq] at this
      exact hne_c'α this
    have hk_ge2 : 2 ≤ (st.pref F).length := by omega
    have h1_lt_PF' : 1 < (st.pref F').length := by omega
    have h1_lt_P' : 1 < (G.multiVizingPath κ st.χ F').length := by omega
    have hkm1_lt_P : (st.pref F).length - 1 < (G.multiVizingPath κ st.χ F).length := by omega
    have hstep_km1 := hwP.2 ((st.pref F).length - 1) hkm1_lt_P
    have hstep_1' := hwP'.2 1 h1_lt_P'
    have hcol_km1 : st.χ (G.multiVizingPath κ st.χ F)[(st.pref F).length - 1] = some α := by
      have := hAltP ((st.pref F).length - 1) hkm1_lt_P
      have hodd : ((st.pref F).length - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, hF_prime] at this; exact this
    have hcol_1' : st.χ (G.multiVizingPath κ st.χ F')[1] = some α := by
      have := hAltP' 1 h1_lt_P'
      simp only [Nat.one_mod, one_ne_zero, ↓reduceIte, hF'_prime] at this; exact this
    have hx_in_km1 : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) ∈
        G.ends (G.multiVizingPath κ st.χ F)[(st.pref F).length - 1] := by
      rw [hstep_km1.2]
      have hv : vsP[(st.pref F).length - 1 + 1]'(by rw [hwP.1]; omega) =
          vsP[(st.pref F).length]'(by rw [hwP.1]; omega) := by congr 1; omega
      rw [hv]; exact Sym2.mem_mk_right _ _
    have hx_in_1' : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) ∈
        G.ends (G.multiVizingPath κ st.χ F')[1] := by
      rw [hstep_1'.2]
      have hv : vsP'[1]'(by rw [hwP'.1]; omega) =
          vsP[(st.pref F).length]'(by rw [hwP.1]; omega) := by
        have h1eq : vsP'[1]'(by rw [hwP'.1]; omega) = vsP'[k' + 1]'(by rw [hwP'.1]; omega) := by
          congr 1; omega
        exact h1eq.trans hvs'_x
      rw [hv]; exact Sym2.mem_mk_left _ _
    have heq := hχ.eq_of_mem_ends_color hstep_km1.1 hstep_1'.1 hx_in_km1 hx_in_1' hcol_km1 hcol_1'
    have hmem1 : (G.multiVizingPath κ st.χ F)[(st.pref F).length - 1] ∈ st.pref F := by
      have hget : (st.pref F)[(st.pref F).length - 1]'(by omega) =
          (G.multiVizingPath κ st.χ F)[(st.pref F).length - 1] :=
        (List.getElem_of_eq hPF_eq (by omega)).trans List.getElem_take
      rw [← hget]; exact List.getElem_mem _
    have hmem2 : (G.multiVizingPath κ st.χ F')[1] ∈ st.pref F' := by
      rw [hPF'_eq]
      exact List.mem_iff_getElem.mpr ⟨1, by rw [List.length_take]; omega, by simp⟩
    exact Finset.disjoint_left.mp hdisj_PF
      (List.mem_toFinset.mpr hmem1) (List.mem_toFinset.mpr (heq ▸ hmem2))
  exact ⟨hk_pos, hk'_pos, hvs'_y, hvs'_x⟩

/-- Preservation of `MultiReduceInv`, uncolored-edge count, color count, and `multiVizingAt` step
bounds in Case 2 of multigraph Algorithm 5 (`Update-Path`, `vizing-for-multi.tex:145`,
`build-ufans.tex:166–172`). -/
theorem multiUpdatePathCase2_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    (he_in_PF' : (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hdiff : (walkVerticesFrom G F'.center (st.pref F'))[
        (st.pref F').idxOf ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)]? ≠
      some (pathEnd G F.center (st.pref F))) :
    let P := G.multiVizingPath κ st.χ F
    let PF := st.pref F
    let e_new := P[PF.length]'hnext
    let PF' := st.pref F'
    let χ₁ := Function.update st.χ e_new none
    let r₁ := multiVizingAt G κ χ₁ F
    let r₂ := multiVizingAt G κ r₁.1 F'
    let ℱ₁ := (st.ℱ.erase F).erase F'
    let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
    let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
    let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
    let st' : MultiReduceState V E := ⟨r₂.1, U₁, ℱ₁, st.L, st.pref, S₁, rem₁⟩
    MultiReduceInv G κ μ α st' ∧
    (G.uncolored r₂.1).card + 1 = (G.uncolored st.χ).card ∧
    (∀ γ, EdgeGraph.colorCount G r₂.1 γ ≤ EdgeGraph.colorCount G st.χ γ + 2) ∧
    r₁.2 ≤ 2 * G.deg F.center + μ + PF.length + 1 ∧
    r₂.2 ≤ 2 * G.deg F'.center + μ + PF'.length + 1 := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem; have hF' := hFA'.1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hF'_prime : F'.prime = α := hFeF'.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).2
  obtain ⟨hP_spec, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hne_c'α : G.multiVizingColor κ st.χ F' ≠ α :=
    hF'_prime ▸ multiVizingColor_ne_prime hF' hF'_nt
  set c := G.multiVizingColor κ st.χ F; set c' := G.multiVizingColor κ st.χ F'
  set P := G.multiVizingPath κ st.χ F; set P' := G.multiVizingPath κ st.χ F'
  set PF := st.pref F; set PF' := st.pref F'
  set k := PF.length; set e_new := P[k]'hnext; set k' := PF'.idxOf e_new
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he_in_PF'
  have hk'_lt_P' : k' < P'.length := by omega
  have he_new_P' : P'[k']'hk'_lt_P' = e_new := by
    have h1 := List.getElem_idxOf hk'_lt_PF'
    have h2 : PF'[k']'hk'_lt_PF' = P'[k']'hk'_lt_P' :=
      (List.getElem_of_eq hPF'_eq hk'_lt_PF').trans List.getElem_take
    exact h2.symm.trans h1
  have hx_eq : pathEnd G F.center PF = vsP[k]'(by rw [hwP.1]; omega) := by
    conv_lhs => rw [hPF_eq]; exact pathEnd_take hwP hhP hPF_le
  have hvs_eq : walkVerticesFrom G F.center PF = vsP.take (k + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center PF' = vsP'.take (PF'.length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  have hvs'_k'_ne : vsP'[k']'(by rw [hwP'.1]; omega) ≠ vsP[k]'(by rw [hwP.1]; omega) := by
    intro heq
    apply hdiff
    rw [hvs'_eq, hx_eq]
    have hlen : k' < (vsP'.take (PF'.length + 1)).length := by rw [List.length_take, hwP'.1]; omega
    rw [List.getElem?_eq_getElem hlen, List.getElem_take, heq]
  obtain ⟨hk_pos, hk'_pos, hvs'_y, hvs'_x⟩ := multi_case2_indices_pos hinv hFmem hF'mem hFF'
    hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime hne_c'α hnext hPF_min
    hk'_lt_PF' hk'_lt_P' he_new_P' hvs'_k'_ne
  have hk_pos' : 0 < k := hk_pos
  have he_new_step := hwP.2 k hnext
  let x := vsP[k]'(by rw [hwP.1]; omega)
  let y := vsP[k + 1]'(by rw [hwP.1]; omega)
  have hx_ne_y : x ≠ y := G.ne_of_ends_eq he_new_step.1 he_new_step.2
  have he_new_col_F : st.χ e_new = some (if k % 2 = 0 then c else F.prime) := hAltP k hnext
  have he_new_col_F' : st.χ e_new = some (if k' % 2 = 0 then c' else F'.prime) := by
    rw [← he_new_P']; exact hAltP' k' hk'_lt_P'
  -- Disjointness helpers
  have hQ'_sub_PF' : ∀ e ∈ P'.take k', e ∈ PF' := by
    intro e he; rw [hPF'_eq]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hi
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp⟩
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hPF'_disj_F : ∀ e ∈ PF', e ∉ F.leafEdges := by
    intro e hePF' hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    rw [hvs'_eq] at hnc; rw [hPF'_eq] at hePF'
    exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc hePF'
      (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' : ∀ e ∈ F.leafEdges, e ∉ F'.leafEdges := by
    intro e h1 h2; rw [MultiVizingFan.leafEdges, List.mem_map] at h1 h2
    obtain ⟨l, hl, rfl⟩ := h1; obtain ⟨l', hl', heq⟩ := h2
    have hm1 := (hF.leaf_edges_mem l hl).2; have hm2 := (hF'.leaf_edges_mem l' hl').2
    rw [heq] at hm2
    have hc_mem : F.center ∈ s(F'.center, l'.vertex) := by
      rw [← hm2, hm1]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hc_mem
    rcases hc_mem with hc | hc
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) (by simp [hc])
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet)
        (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
  have he_new_not_F' : e_new ∉ F'.leafEdges := by
    intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l', hl', heq⟩ := hmem
    have hu'_mem : F'.center ∈ G.ends e_new := by
      rw [← heq, (hF'.leaf_edges_mem l' hl').2]; exact Sym2.mem_mk_left _ _
    rw [← he_new_P', (hwP'.2 k' hk'_lt_P').2, Sym2.mem_iff] at hu'_mem
    have hu'_0 : vsP'[0]'(by rw [hwP'.1]; omega) = F'.center := by
      cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa using hhP'
    have hinj := List.nodup_iff_injective_getElem.mp hnodupP'
    rcases hu'_mem with h1 | h1
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k', by rw [hwP'.1]; omega⟩)
        (hu'_0.trans h1)
      have hval : 0 = k' := by simpa using congrArg Fin.val hfin
      omega
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k' + 1, by rw [hwP'.1]; omega⟩)
        (hu'_0.trans h1)
      have hval : 0 = k' + 1 := by simpa using congrArg Fin.val hfin
      omega
  -- Define `χ₁`, `χ₂`, `χ₃` and apply `multiVizingAt_case2_step` twice.
  let χ₁ := Function.update st.χ e_new none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := hχ.update_none e_new
  have hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v := by
    intro v d hd; rw [EdgeGraph.mem_miss] at hd ⊢
    refine ⟨hd.1, fun e he hv hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · dsimp only [χ₁] at hupd; rw [Function.update_of_ne h1] at hupd; exact hd.2 e he hv hupd
  have hχ₁_Q : ∀ e ∈ P.take k, χ₁ e = st.χ e := by
    intro e he
    refine Function.update_of_ne ?_ _ _
    intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
    have hval : i = k := by simpa using congrArg Fin.val hfin
    omega
  have hχ₁_F : ∀ e ∈ F.leafEdges, χ₁ e = st.χ e := fun e heF =>
    Function.update_of_ne (fun (h : e = e_new) => hPF'_disj_F e_new he_in_PF' (h ▸ heF)) _ _
  have hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu => Function.update_of_ne ?_ _ _
    intro h1; subst h1
    have hv0 : vsP[0]'(by rw [hwP.1]; omega) = F.center := by
      cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa using hhP
    rw [he_new_step.2, Sym2.mem_iff] at hu
    have hinj := List.nodup_iff_injective_getElem.mp hnodupP
    rcases hu with h | h
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨k, by rw [hwP.1]; omega⟩)
        (hv0.trans h)
      have hval : 0 = k := by simpa using congrArg Fin.val hfin
      omega
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨k + 1, by rw [hwP.1]; omega⟩)
        (hv0.trans h)
      have hval : 0 = k + 1 := by simpa using congrArg Fin.val hfin
      omega
  have hmiss_end_F : (if k % 2 = 0 then c else F.prime) ∈ G.miss κ χ₁ x := by
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds he_new_step.1 he_new_col_F, fun e he hx hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · dsimp only [χ₁] at hupd; rw [Function.update_of_ne h1] at hupd
      exact h1 (hχ.eq_of_mem_ends_color he he_new_step.1 hx
        (by rw [he_new_step.2]; exact Sym2.mem_mk_left _ _) hupd he_new_col_F)
  have hstepF := multiVizingAt_case2_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
    hk_pos' hnext hχ₁_Q hχ₁_F hmiss_u_eq
    (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_end_F
  let χ₂ := (multiVizingAt G κ χ₁ F).1
  have hχ₂_col : G.IsPartialColoring κ χ₂ := hstepF.2.2.2.2.2.1.1
  have hχ₂_Q' : ∀ e ∈ P'.take k', χ₂ e = st.χ e := by
    intro e he; have he_PF' := hQ'_sub_PF' e he
    dsimp only [χ₂]
    rw [hstepF.2.2.2.2.2.2.2.2.1 e (hPF'_disj_F e he_PF')
      (fun h => Finset.disjoint_left.mp hdisj_PF
        (List.mem_toFinset.mpr (hPF_eq.symm ▸ h)) (List.mem_toFinset.mpr he_PF'))]
    refine Function.update_of_ne ?_ _ _
    intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k', hk'_lt_P'⟩) (heq.trans he_new_P'.symm)
    have hval : i = k' := by simpa using congrArg Fin.val hfin
    omega
  have hχ₂_F' : ∀ e ∈ F'.leafEdges, χ₂ e = st.χ e := fun e heF' => by
    dsimp only [χ₂]
    rw [hstepF.2.2.2.2.2.2.2.2.1 e (fun h => hF_disj_F' e h heF')
      (fun h => hPF_disj_F' e (hPF_eq.symm ▸ h) heF')]
    exact Function.update_of_ne (fun (h : e = e_new) => he_new_not_F' (h ▸ heF')) _ _
  have hmiss_u'_eq : G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    dsimp only [χ₂]
    rw [hstepF.2.2.2.2.2.2.2.2.1 e
      (fun hmem => by
        rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
        rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hu'
        rcases hu' with h | h
        · exact Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet)
            (by simp [h])
        · exact Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet)
            (by simp [h, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
      (fun hmem => by
        have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
        rw [hvs_eq] at hnc'
        exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hmem hu')]
    refine Function.update_of_ne ?_ _ _
    intro h1; subst h1
    have hv0' : vsP'[0]'(by rw [hwP'.1]; omega) = F'.center := by
      cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa using hhP'
    rw [← he_new_P', (hwP'.2 k' hk'_lt_P').2, Sym2.mem_iff] at hu'
    have hinj := List.nodup_iff_injective_getElem.mp hnodupP'
    rcases hu' with h | h
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k', by rw [hwP'.1]; omega⟩)
        (hv0'.trans h)
      have hval : 0 = k' := by simpa using congrArg Fin.val hfin
      omega
    · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k' + 1, by rw [hwP'.1]; omega⟩)
        (hv0'.trans h)
      have hval : 0 = k' + 1 := by simpa using congrArg Fin.val hfin
      omega
  have hmiss_χ₂_disjF : ∀ v d, v ∉ F.vertexSet → d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v d hv hd; by_contra hnot
    rcases hstepF.2.2.2.2.2.2.2.2.2.1 v d hd (hmiss_χ_χ₁ v d hd) hnot with
      ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact hv (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · exact hv (by simp)
  have hmiss_end_F'_1 : (if k' % 2 = 0 then c' else F'.prime) ∈ G.miss κ χ₁ y := by
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds he_new_step.1 he_new_col_F', fun e he hy hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · dsimp only [χ₁] at hupd; rw [Function.update_of_ne h1] at hupd
      exact h1 (hχ.eq_of_mem_ends_color he he_new_step.1 hy
        (by rw [he_new_step.2]; exact Sym2.mem_mk_right _ _) hupd he_new_col_F')
  have hnot_miss_y : (if k' % 2 = 0 then c' else F'.prime) ∉ G.miss κ st.χ y :=
    EdgeGraph.not_mem_miss_of_color he_new_step.1
      (by rw [he_new_step.2]; exact Sym2.mem_mk_right _ _) he_new_col_F'
  have hmiss_end_F'_2 : (if k' % 2 = 0 then c' else F'.prime) ∈
      G.miss κ χ₂ (vsP'[k']'(by rw [hwP'.1]; omega)) := by
    rw [hvs'_y]
    by_contra hnot
    rcases hstepF.2.2.2.2.2.2.2.2.2.2.1 y _ hmiss_end_F'_1 hnot with
      ⟨l, hl, hyv, hcl⟩ | ⟨hyu, hca⟩ | hyx
    · rw [hyv] at hnot_miss_y; exact hnot_miss_y (hF.leaf_colors_miss l hl hcl)
    · rw [hyu, hca] at hnot_miss_y; exact hnot_miss_y hF.prime_miss
    · exact hx_ne_y hyx.symm
  have hstepF' := multiVizingAt_case2_step hχ hχ₂_col hF' hF'_nt hP'_spec hwP' hhP' hnodupP' rfl
    hk'_pos hk'_lt_P' hχ₂_Q' hχ₂_F' hmiss_u'_eq
    (fun l hl d hd => hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF'
      (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
      (hF'.leaf_colors_miss l hl hd))
    hmiss_end_F'_2
  let χ₃ := (multiVizingAt G κ χ₂ F').1
  have hχ₃_col : G.IsPartialColoring κ χ₃ := hstepF'.2.2.2.2.2.1.1
  -- Apply shared `twoMultiFan_cleanup_inv`!
  have hmiss_rem : ∀ v d, d ∈ G.miss κ st.χ v → d ∉ G.miss κ χ₃ v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F.center ∧ d = F.prime) ∨
      (∃ l ∈ F'.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F'.center ∧ d = F'.prime) := by
    intro v d hd hd3
    by_cases hd2 : d ∈ G.miss κ χ₂ v
    · rcases hstepF'.2.2.2.2.2.2.2.2.2.1 v d hd hd2 hd3 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hstepF.2.2.2.2.2.2.2.2.2.1 v d hd (hmiss_χ_χ₁ v d hd) hd2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hedges_unch : ∀ e, e ∉ F.leafEdges → e ∉ F'.leafEdges → e ∉ PF →
      (∀ e' ∈ PF', G.ends e ≠ G.ends e') → χ₃ e = st.χ e := by
    intro e hF1 hF2 hP1 hP2_par
    have hP2 : e ∉ PF' := fun h => hP2_par e h rfl
    dsimp only [χ₃]
    rw [hstepF'.2.2.2.2.2.2.2.2.1 e hF2 (fun h => hP2 (hQ'_sub_PF' e h))]
    dsimp only [χ₂]
    rw [hstepF.2.2.2.2.2.2.2.2.1 e hF1 (fun h => hP1 (hPF_eq.symm ▸ h))]
    exact Function.update_of_ne (fun (h : e = e_new) => hP2 (h ▸ he_in_PF')) _ _
  have hmemF_unc1 : F.firstEdge hF.nonempty ∈ G.uncolored χ₁ := by
    refine EdgeGraph.mem_uncolored.mpr ⟨by
      rw [F.firstEdge_eq_getElem hF.nonempty]
      exact (hF.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF.nonempty))).1, ?_⟩
    rw [F.firstEdge_eq_getElem hF.nonempty,
      hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)]
    exact hF.first_uncolored
  have hunc2_eq := uncolored_eq_erase_of_extends hstepF.2.2.2.2.2.1 hstepF.2.2.2.2.2.2.2.1 hmemF_unc1
  have hmemF'_unc2 : F'.firstEdge hF'.nonempty ∈ G.uncolored χ₂ := by
    refine EdgeGraph.mem_uncolored.mpr ⟨by
      rw [F'.firstEdge_eq_getElem hF'.nonempty]
      exact (hF'.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF'.nonempty))).1, ?_⟩
    rw [F'.firstEdge_eq_getElem hF'.nonempty,
      hχ₂_F' _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)]
    exact hF'.first_uncolored
  have hunc3_eq :=
    uncolored_eq_erase_of_extends hstepF'.2.2.2.2.2.1 hstepF'.2.2.2.2.2.2.2.1 hmemF'_unc2
  have hunc_only : ∀ e ∈ G.uncolored st.χ, χ₃ e ≠ none →
      e = F.firstEdge hF.nonempty ∨ e = F'.firstEdge hF'.nonempty := by
    intro e he hne
    have h1 := EdgeGraph.mem_uncolored.mp he
    have he_unc1 : e ∈ G.uncolored χ₁ := EdgeGraph.mem_uncolored.mpr ⟨h1.1, by
      dsimp only [χ₁]
      rw [Function.update_of_ne (fun h => by rw [h, he_new_col_F] at h1; simp at h1)]; exact h1.2⟩
    have hnot3 : e ∉ G.uncolored χ₃ := fun h => hne (EdgeGraph.mem_uncolored.mp h).2
    rw [hunc3_eq, hunc2_eq] at hnot3
    by_contra hboth; push Not at hboth
    exact hnot3 (Finset.mem_erase.mpr ⟨hboth.2, Finset.mem_erase.mpr ⟨hboth.1, he_unc1⟩⟩)
  have hclean := twoMultiFan_cleanup_inv hinv hFmem hF'mem hFF' hχ₃_col hunc_only hmiss_rem hedges_unch
  -- Uncolored-edge count and `EdgeGraph.colorCount`
  have hcard_unc : (G.uncolored χ₃).card + 1 = (G.uncolored st.χ).card := by
    have h1 : G.uncolored χ₁ = insert e_new (G.uncolored st.χ) := by
      ext e; simp only [EdgeGraph.mem_uncolored, Finset.mem_insert]
      by_cases h : e = e_new
      · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨he_new_step.1, by simp [χ₁]⟩⟩
      · simp [χ₁, h]
    have hnot1 : e_new ∉ G.uncolored st.χ := by
      rw [EdgeGraph.mem_uncolored]; intro h; rw [he_new_col_F] at h; simp at h
    have hc1 : (G.uncolored χ₁).card = (G.uncolored st.χ).card + 1 := by
      rw [h1, Finset.card_insert_of_notMem hnot1]
    have hsf : (G.uncolored χ₂).card + 1 = (G.uncolored χ₁).card := hstepF.2.2.2.2.2.2.2.1
    have hsf' : (G.uncolored χ₃).card + 1 = (G.uncolored χ₂).card := hstepF'.2.2.2.2.2.2.2.1
    omega
  have hcc : ∀ γ, EdgeGraph.colorCount G χ₃ γ ≤ EdgeGraph.colorCount G st.χ γ + 2 := by
    intro γ
    have h1 : EdgeGraph.colorCount G χ₁ γ ≤ EdgeGraph.colorCount G st.χ γ :=
      colorCount_update_none G st.χ e_new γ
    have h2 := hstepF.2.2.2.2.2.2.2.2.2.2.2 γ
    have h3 := hstepF'.2.2.2.2.2.2.2.2.2.2.2 γ
    change EdgeGraph.colorCount G χ₂ γ ≤ EdgeGraph.colorCount G χ₁ γ + _ at h2
    change EdgeGraph.colorCount G χ₃ γ ≤ EdgeGraph.colorCount G χ₂ γ + _ at h3
    split_ifs at h2 h3 <;> omega
  -- Final assembly
  dsimp only
  refine ⟨⟨hχ₃_col, ?_, hclean.2.1, fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').2.1, ?_, ?_⟩,
    hcard_unc, hcc, hstepF.2.2.2.2.2.2.1,
    le_trans hstepF'.2.2.2.2.2.2.1
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt hk'_lt_PF') _) _)⟩
  · refine ⟨fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').2.2,
      fun F₁ h1 F₂ h2 hne => h75.pref_not_parallel F₁
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
        F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne,
      hclean.2.2.2.1, hclean.1, hclean.2.1.card_eq hclean.2.2.1,
      fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').1, hclean.2.2.1⟩
  · intro F₁ h1 F₂ h2 hne
    exact hinv.centers_disjoint_prefs F₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
      F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne
  · intro F'' hF''
    exact hinv.pref_le_L F'' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF''))

end Vizing
