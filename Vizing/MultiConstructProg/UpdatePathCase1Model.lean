module

public import Vizing.MultiConstructProg.UpdatePathModel
public import Vizing.MultiConstruct.UpdatePathCase1

/-!
# Case 1 Precondition Setup (`Vizing/MultiConstructProg/UpdatePathCase1Model.lean`)

Provides `[Fintype V]`-free Word-RAM precondition setup lemmas for Case 1 (same-orientation
collision `e' = e_new`) of multigraph `Update-Path`:

* `center_not_mem_ends_of_pos`: a simple path's start vertex `u = vs[0]` is not an endpoint of
  `P[k]` for `0 < k < P.length`.
* `agree_hypotheses_of_even_uncolor`: builds the `MultiVizingAtFanPre` hypotheses when an
  even-indexed edge `P[m]` (`m = 0` or `m ≥ 2` even) of `multiVizingPath F` is uncolored.
* `multiUpdatePathCase1_setup`: all Word-RAM preconditions and step bounds for
  `multiUpdatePathCase1Prog`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open Vizing Vizing.DS9 Vizing.EdgeGraph

/-! ### Shared pure helpers -/

/-- On a simple path `P` starting at `u`, no edge `P[k]` with `0 < k < P.length` is incident
to `u`. -/
theorem center_not_mem_ends_of_pos {G : EdgeGraph ℕ ℕ} {P vs : List ℕ} {u : ℕ}
    (hw : G.WalkVertices P vs) (hh : vs.head? = some u) (hnodup : vs.Nodup)
    {k : ℕ} (hk0 : 0 < k) (hk : k < P.length) :
    u ∉ G.ends (P[k]'hk) := by
  intro hu
  have hv0 : vs[0]'(by rw [hw.1]; omega) = u := by
    cases vs with | nil => exact absurd hw.1 (by simp) | cons a t => simpa using hh
  rw [(hw.2 k hk).2, Sym2.mem_iff] at hu
  have hinj := List.nodup_iff_injective_getElem.mp hnodup
  rcases hu with h | h
  · have hfin := hinj (a₁ := ⟨0, by rw [hw.1]; omega⟩) (a₂ := ⟨k, by rw [hw.1]; omega⟩) (hv0.trans h)
    have : 0 = k := by simpa using congrArg Fin.val hfin
    omega
  · have hfin := hinj (a₁ := ⟨0, by rw [hw.1]; omega⟩) (a₂ := ⟨k + 1, by rw [hw.1]; omega⟩) (hv0.trans h)
    have : 0 = k + 1 := by simpa using congrArg Fin.val hfin
    omega

/-- Two vertex-disjoint multigraph Vizing fans have disjoint `leafEdges`. -/
theorem multiLeafEdges_disjoint_of_vertexDisjoint {G : EdgeGraph ℕ ℕ} {κ μ : ℕ}
    {χ : ℕ → Option ℕ} {F F' : MultiVizingFan ℕ ℕ}
    (hF : G.IsMultiVizingFan κ μ χ F) (hF' : G.IsMultiVizingFan κ μ χ F')
    (hvd : Disjoint F.vertexSet F'.vertexSet) :
    ∀ e ∈ F.leafEdges, e ∉ F'.leafEdges := by
  intro e h1 h2
  rw [MultiVizingFan.leafEdges, List.mem_map] at h1 h2
  obtain ⟨l, hl, rfl⟩ := h1
  obtain ⟨l', hl', heq⟩ := h2
  have hm1 := (hF.leaf_edges_mem l hl).2
  have hm2 := (hF'.leaf_edges_mem l' hl').2
  rw [heq] at hm2
  have hc_mem : F.center ∈ s(F'.center, l'.vertex) := by rw [← hm2, hm1]; exact Sym2.mem_mk_left _ _
  rw [Sym2.mem_iff] at hc_mem
  rcases hc_mem with hc | hc
  · exact Finset.disjoint_left.mp hvd (by simp : F.center ∈ F.vertexSet) (by simp [hc])
  · exact Finset.disjoint_left.mp hvd (by simp : F.center ∈ F.vertexSet)
      (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)

/-- When an even-indexed edge `P[m]` (`m = 0` or `m ≥ 2` even) of `P = G.multiVizingPath κ χ F`
has been uncolored in `χ₁` while keeping all other fan edges and missing colors intact, both
branches (`trunc_valid` and `normal_valid`) of `multiVizingAtFanPre_of_agree` hold. -/
theorem agree_hypotheses_of_even_uncolor {G : EdgeGraph ℕ ℕ} {κ μ : ℕ}
    {χ χ₁ : ℕ → Option ℕ} (hχ : G.IsPartialColoring κ χ)
    {F : MultiVizingFan ℕ ℕ} (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {P vs : List ℕ}
    (hw : G.WalkVertices P vs) (hh : vs.head? = some F.center) (hnodup : vs.Nodup)
    (hAlt : EdgeGraph.AltColors χ (G.multiVizingColor κ χ F) F.prime P)
    {m : ℕ} (hm : m < P.length) (hm_even : m % 2 = 0)
    (hχ₁_F : ∀ e ∈ F.leafEdges, e ≠ P[m] → χ₁ e = χ e)
    (hmiss_u_pos : 0 < m → G.miss κ χ₁ F.center = G.miss κ χ F.center)
    (hmiss_ck_z : G.multiVizingColor κ χ F ∈ G.miss κ χ₁ (vs[m]'(by rw [hw.1]; omega))) :
    (multiRepeatColor F ∈ G.miss κ χ₁ F.center →
      ∀ e ∈ F.parentChainEdges (multiRepeatIndex F), χ₁ e = χ e) ∧
    (multiRepeatColor F ∉ G.miss κ χ₁ F.center →
      (∀ e ∈ F.leafEdges, χ₁ e = χ e) ∧ G.miss κ χ₁ F.center = G.miss κ χ F.center) := by
  obtain ⟨hj1, hcj⟩ := G.multiVizingRepeatIndex_spec hF hnt
  obtain ⟨_, _, hc_not_u, _, _⟩ := G.multiVizingPath_spec hχ hF hnt
  have hrc : multiRepeatColor F = G.multiVizingColor κ χ F := multiRepeatColor_eq hnt
  have hri : multiRepeatIndex F = G.multiVizingRepeatIndex κ χ F := multiRepeatIndex_eq hnt
  have hj : G.multiVizingRepeatIndex κ χ F < F.leaves.length := by omega
  have hcol_m : χ P[m] = some (G.multiVizingColor κ χ F) := by
    have := hAlt m hm; simp only [hm_even, ↓reduceIte] at this; exact this
  have hvs0 : vs[0]'(by rw [hw.1]; omega) = F.center := by
    cases vs with | nil => exact absurd hw.1 (by simp) | cons a t => simpa using hh
  constructor
  · intro hc_miss e he
    have hm0 : m = 0 := by
      by_contra hne
      have hmeq := hmiss_u_pos (by omega)
      rw [hrc, hmeq] at hc_miss
      exact hc_not_u hc_miss
    rw [hri] at he
    obtain ⟨r, hrj, hr, rfl⟩ := hF.mem_parentChainEdges_exists hj he
    refine hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩) ?_
    intro heq
    cases r with
    | zero =>
      have h0 := hF.first_uncolored
      rw [heq, hcol_m] at h0; simp at h0
    | succ s =>
      obtain ⟨hp_lt, d, hd_mem, hd_eq⟩ := hF.parent_spec (s + 1) hr (by omega)
      rw [heq, hcol_m] at hd_eq
      have hdc : G.multiVizingColor κ χ F = d := Option.some.inj hd_eq
      subst hdc
      have hpeq := hF.init_index_unique (by omega) hj1 hd_mem hcj
      omega
  · intro hc_not
    have hmpos : 0 < m := by
      by_contra hle
      have hm0 : m = 0 := by omega
      subst hm0
      rw [hvs0] at hmiss_ck_z
      exact hc_not (hrc ▸ hmiss_ck_z)
    have hPm_not_F : P[m] ∉ F.leafEdges :=
      path_getElem_not_mem_multiLeafEdges hF hw hh hnodup hmpos hm
    exact ⟨fun e he => hχ₁_F e he (fun h => hPm_not_F (h ▸ he)), hmiss_u_pos hmpos⟩

/-! ### Case 1 setup (`e' = e_new`, same orientation) -/

/-- In Case 1 (same orientation), both `k = (st.pref F).length` and `k' = (st.pref F').idxOf e_new`
are odd (so `e_new` is `α`-colored and `m = k - 1`, `m' = k' - 1` are even). -/
private theorem case1_indices_odd {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {P P' vsP vsP' : List ℕ}
    (hP_eq : P = G.multiVizingPath κ st.χ F) (hP'_eq : P' = G.multiVizingPath κ st.χ F')
    (hwP : G.WalkVertices P vsP) (hhP : vsP.head? = some F.center)
    (hwP' : G.WalkVertices P' vsP') (hhP' : vsP'.head? = some F'.center)
    (hAltP : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F) F.prime P)
    (hAltP' : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F') F'.prime P')
    (hF_prime : F.prime = α) (hF'_prime : F'.prime = α)
    (hnext : (st.pref F).length < P.length)
    (hk'_lt_PF' : (st.pref F').idxOf (P[(st.pref F).length]'hnext) < (st.pref F').length)
    (hk'_lt_P' : (st.pref F').idxOf (P[(st.pref F).length]'hnext) < P'.length)
    (he_new_P' : P'[(st.pref F').idxOf (P[(st.pref F).length]'hnext)]'hk'_lt_P' = P[(st.pref F).length]'hnext)
    (hvs'_k' : vsP'[(st.pref F').idxOf (P[(st.pref F).length]'hnext)]'(by rw [hwP'.1]; omega) =
      vsP[(st.pref F).length]'(by rw [hwP.1]; omega)) :
    (st.pref F).length % 2 = 1 ∧ (st.pref F').idxOf (P[(st.pref F).length]'hnext) % 2 = 1 := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1
  have hF_nt := hinv.nonTrivial F hFmem
  have hF' := (h75.uAvoiding F' hF'mem).1
  have hF'_nt := hinv.nonTrivial F' hF'mem
  have hPF_eq : st.pref F = P.take (st.pref F).length := hP_eq ▸ (h75.pref_is_prefix F hFmem).2
  have hPF'_eq : st.pref F' = P'.take (st.pref F').length := hP'_eq ▸ (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hne_cα : G.multiVizingColor κ st.χ F ≠ α := hF_prime ▸ multiVizingColor_ne_prime hF hF_nt
  have hne_c'α : G.multiVizingColor κ st.χ F' ≠ α := hF'_prime ▸ multiVizingColor_ne_prime hF' hF'_nt
  set k := (st.pref F).length
  set e_new := P[k]'hnext
  set k' := (st.pref F').idxOf e_new
  have hcol_P : st.χ e_new = some (if k % 2 = 0 then G.multiVizingColor κ st.χ F else α) := by
    have := hAltP k hnext; rwa [hF_prime] at this
  have hcol_P' : st.χ e_new = some (if k' % 2 = 0 then G.multiVizingColor κ st.χ F' else α) := by
    have := hAltP' k' hk'_lt_P'; rwa [he_new_P', hF'_prime] at this
  have hk_odd : k % 2 = 1 := by
    by_contra hnot
    have hk_even : k % 2 = 0 := by omega
    simp only [hk_even, ↓reduceIte] at hcol_P
    have hk'_even : k' % 2 = 0 := by
      by_contra hnot'
      simp only [hnot', ↓reduceIte] at hcol_P'
      rw [hcol_P] at hcol_P'
      exact hne_cα (Option.some.inj hcol_P')
    by_cases hk0 : k = 0
    · have hx_u : vsP[k]'(by rw [hwP.1]; omega) = F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa [hk0] using hhP
      by_cases hk'0 : k' = 0
      · have hx_u' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
          cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hk'0] using hhP'
        exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet)
          (by simp [hx_u.symm.trans (hvs'_k'.symm.trans hx_u')])
      · have hstep' := hwP'.2 (k' - 1) (by omega)
        have hcol' := hAltP' (k' - 1) (by omega)
        have hodd' : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd', ↓reduceIte, hF'_prime] at hcol'
        have h2 := hstep'.2
        have hidx : vsP'[k' - 1 + 1]'(by rw [hwP'.1]; omega) = vsP'[k']'(by rw [hwP'.1]; omega) := by congr 1; omega
        rw [hidx] at h2
        exact (mem_miss.mp (hF_prime ▸ hF.prime_miss)).2 _ hstep'.1
          (by rw [← hx_u, ← hvs'_k', h2]; exact Sym2.mem_mk_right _ _) hcol'
    · by_cases hk'0 : k' = 0
      · have hx_u' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
          cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hk'0] using hhP'
        have hstep := hwP.2 (k - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        have h2 := hstep.2
        have hidx : vsP[k - 1 + 1]'(by rw [hwP.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by congr 1; omega
        rw [hidx] at h2
        exact (mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 _ hstep.1
          (by rw [← hx_u', hvs'_k', h2]; exact Sym2.mem_mk_right _ _) hcol
      · have hstep := hwP.2 (k - 1) (by omega)
        have hstep' := hwP'.2 (k' - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega)
        have hcol' := hAltP' (k' - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        have hodd' : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        simp only [hodd', ↓reduceIte, hF'_prime] at hcol'
        have h2 := hstep.2
        have hidx : vsP[k - 1 + 1]'(by rw [hwP.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by congr 1; omega
        rw [hidx] at h2
        have h2' := hstep'.2
        have hidx' : vsP'[k' - 1 + 1]'(by rw [hwP'.1]; omega) = vsP'[k']'(by rw [hwP'.1]; omega) := by congr 1; omega
        rw [hidx'] at h2'
        have heq_e := hχ.eq_of_mem_ends_color hstep.1 hstep'.1
          (by rw [h2]; exact Sym2.mem_mk_right _ _)
          (by rw [← hvs'_k', h2']; exact Sym2.mem_mk_right _ _) hcol hcol'
        have hm1 : P[k - 1]'(by omega) ∈ st.pref F := by
          rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨k - 1, by simp; omega, by simp⟩
        have hm2 : P'[k' - 1]'(by omega) ∈ st.pref F' := by
          rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨k' - 1, by simp; omega, by simp⟩
        exact Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr hm1)
          (List.mem_toFinset.mpr (heq_e ▸ hm2))
  have hk'_odd : k' % 2 = 1 := by
    by_contra hnot'
    have hk'_even : k' % 2 = 0 := by omega
    have hk_n0 : k % 2 ≠ 0 := by omega
    simp only [hk_n0, ↓reduceIte] at hcol_P
    simp only [hk'_even, ↓reduceIte] at hcol_P'
    rw [hcol_P] at hcol_P'
    exact hne_c'α (Option.some.inj hcol_P').symm
  exact ⟨hk_odd, hk'_odd⟩

private theorem case1_second_fan_agree {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {vsP vsP' : List ℕ}
    (hwP : G.WalkVertices (G.multiVizingPath κ st.χ F) vsP)
    (hwP' : G.WalkVertices (G.multiVizingPath κ st.χ F') vsP')
    (hhP' : vsP'.head? = some F'.center) (hnodupP' : vsP'.Nodup)
    (hAltP' : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F') F'.prime
      (G.multiVizingPath κ st.χ F'))
    {k k' m m' e₁ e₂ : ℕ}
    (hk_eq : k = (st.pref F).length)
    (hm_eq : m + 1 = k) (hm'_eq : m' + 1 = k')
    (hk_lt : k < (G.multiVizingPath κ st.χ F).length)
    (hm_lt : m < (G.multiVizingPath κ st.χ F).length)
    (hm'_lt : m' < (G.multiVizingPath κ st.χ F').length)
    (hk'_lt_PF' : k' < (st.pref F').length)
    (hm'_even : m' % 2 = 0)
    (hvs_eq : walkVerticesFrom G F.center (st.pref F) = vsP.take (k + 1))
    (hvs'_eq : walkVerticesFrom G F'.center (st.pref F') = vsP'.take ((st.pref F').length + 1))
    (hvs'_k' : vsP'[k']'(by rw [hwP'.1]; have := (hinv.inv75.pref_is_prefix F' hF'mem).1; omega) =
      vsP[k]'(by rw [hwP.1]; omega))
    (he₁_eq : e₁ = (G.multiVizingPath κ st.χ F)[m]'hm_lt)
    (he₂_eq : e₂ = (G.multiVizingPath κ st.χ F')[m']'hm'_lt)
    (he₂_col : st.χ e₂ = some (G.multiVizingColor κ st.χ F'))
    (he₁_in_PF : e₁ ∈ st.pref F) (he₂_in_PF' : e₂ ∈ st.pref F')
    (hQ_sub_PF : ∀ e ∈ (G.multiVizingPath κ st.χ F).take m, e ∈ st.pref F)
    (hPF_disj_F' : ∀ e ∈ st.pref F, e ∉ F'.leafEdges)
    (hF_disj_F' : ∀ e ∈ F.leafEdges, e ∉ F'.leafEdges)
    {χ₁ : ℕ → Option ℕ}
    (hχ₁_of_ne : ∀ {e : ℕ}, e ≠ e₁ → e ≠ e₂ → χ₁ e = st.χ e)
    (hχ₁_e₁ : χ₁ e₁ = none) (hχ₁_e₂ : χ₁ e₂ = none)
    (hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v)
    (hχ₂_agree : ∀ e, e ∉ F.leafEdges → e ∉ (G.multiVizingPath κ st.χ F).take m →
      (multiVizingAt G κ χ₁ F).1 e = χ₁ e)
    (hmiss_old1 : ∀ z d, d ∈ G.miss κ st.χ z → d ∈ G.miss κ χ₁ z →
      d ∉ G.miss κ (multiVizingAt G κ χ₁ F).1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
        (z = F.center ∧ d = F.prime))
    (hmiss_new1 : ∀ z d, d ∈ G.miss κ χ₁ z → d ∉ G.miss κ (multiVizingAt G κ χ₁ F).1 z →
      (∃ l ∈ F.leaves, z = l.vertex ∧ d ∈ l.colors) ∨
        (z = F.center ∧ (d = F.prime ∨ d = G.multiVizingColor κ st.χ F)) ∨
        z = vsP[m]'(by rw [hwP.1]; omega)) :
    let χ₂ := (multiVizingAt G κ χ₁ F).1
    (∀ l ∈ F'.leaves, l.colors ⊆ G.miss κ χ₂ l.vertex) ∧
    (multiRepeatColor F' ∈ G.miss κ χ₂ F'.center →
      ∀ e ∈ F'.parentChainEdges (multiRepeatIndex F'), χ₂ e = st.χ e) ∧
    (multiRepeatColor F' ∉ G.miss κ χ₂ F'.center →
      (∀ e ∈ F'.leafEdges, χ₂ e = st.χ e) ∧ G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center) := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1
  have hF' := (h75.uAvoiding F' hF'mem).1
  have hF'_nt := hinv.nonTrivial F' hF'mem
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have he₁_step := hwP.2 m hm_lt
  have he₂_step := hwP'.2 m' hm'_lt
  set χ₂ := (multiVizingAt G κ χ₁ F).1
  have hχ₂_F' : ∀ e ∈ F'.leafEdges, e ≠ (G.multiVizingPath κ st.χ F')[m']'hm'_lt → χ₂ e = st.χ e :=
    fun e heF' h2 => by
      rw [hχ₂_agree e (fun h => hF_disj_F' e h heF') (fun h => hPF_disj_F' e (hQ_sub_PF e h) heF')]
      exact hχ₁_of_ne (fun h1 => hPF_disj_F' _ he₁_in_PF (h1 ▸ heF')) (he₂_eq ▸ h2)
  have hmiss_χ₂_F' : ∀ v ∈ F'.vertexSet, ∀ d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v hv d hd
    by_contra hnot
    rcases hmiss_old1 v d hd (hmiss_χ_χ₁ v d hd) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hvd_FF' (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) hv
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) hv
  have hmiss_u'_pos : 0 < m' → G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    intro hm'pos; refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    have he_not_F : e ∉ F.leafEdges := by
      intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
      rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hu'
      rcases hu' with hc | hc
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc]) (by simp : F'.center ∈ F'.vertexSet)
      · exact Finset.disjoint_left.mp hvd_FF' (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
          (by simp : F'.center ∈ F'.vertexSet)
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'
    have he_not_PF : e ∉ st.pref F := fun hmem =>
      edge_not_incident_of_not_mem_walkVertices (hwP.take k (hk_eq ▸ hPF_le)) hnc'
        (by rw [hk_eq, ← hPF_eq]; exact hmem) hu'
    rw [hχ₂_agree e he_not_F (fun h => he_not_PF (hQ_sub_PF e h))]
    refine hχ₁_of_ne (fun h1 => he_not_PF (h1 ▸ he₁_in_PF)) ?_
    intro h2; subst h2; exact center_not_mem_ends_of_pos hwP' hhP' hnodupP' hm'pos hm'_lt (he₂_eq ▸ hu')
  have hmiss_c'_z' : G.multiVizingColor κ st.χ F' ∈ G.miss κ χ₂ (vsP'[m']'(by rw [hwP'.1]; omega)) := by
    have hm1 : G.multiVizingColor κ st.χ F' ∈ G.miss κ χ₁ (vsP'[m']'(by rw [hwP'.1]; omega)) := by
      rw [mem_miss]; refine ⟨hχ.color_bounds (he₂_eq ▸ he₂_step.1) he₂_col, fun e he hz' hupd => ?_⟩
      by_cases h2 : e = e₂
      · rw [h2, hχ₁_e₂] at hupd; simp at hupd
      · by_cases h1 : e = e₁
        · rw [h1, hχ₁_e₁] at hupd; simp at hupd
        · rw [hχ₁_of_ne h1 h2] at hupd
          exact h2 (hχ.eq_of_mem_ends_color he (he₂_eq ▸ he₂_step.1) hz'
            (by rw [he₂_eq, he₂_step.2]; exact Sym2.mem_mk_left _ _) hupd he₂_col)
    by_contra hnot
    rcases hmiss_new1 _ _ hm1 hnot with ⟨l, hl, heq, hlcol⟩ | ⟨heq, _⟩ | heq
    · have hml := hF.leaf_colors_miss l hl hlcol
      rw [← heq] at hml
      exact (mem_miss.mp hml).2 e₂ (he₂_eq ▸ he₂_step.1)
        (by rw [he₂_eq, he₂_step.2]; exact Sym2.mem_mk_left _ _) he₂_col
    · have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
      rw [hvs'_eq] at hnc
      exact hnc (List.mem_iff_getElem.mpr ⟨m', by rw [List.length_take, hwP'.1]; omega,
        by rw [List.getElem_take]; exact heq⟩)
    · have he₁_ends : G.ends e₁ = s(vsP[m]'(by rw [hwP.1]; omega), vsP[k]'(by rw [hwP.1]; omega)) := by
        rw [he₁_eq]; have h := he₁_step.2
        have hidx : vsP[m + 1]'(by rw [hwP.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by congr 1
        rw [hidx] at h; exact h
      have he₂_ends : G.ends e₂ = s(vsP'[m']'(by rw [hwP'.1]; omega), vsP[k]'(by rw [hwP.1]; omega)) := by
        rw [he₂_eq]; have h := he₂_step.2
        have hidx : vsP'[m' + 1]'(by rw [hwP'.1]; omega) = vsP'[k']'(by rw [hwP'.1]; omega) := by congr 1
        rw [hidx, hvs'_k'] at h; exact h
      exact h75.pref_not_parallel F hFmem F' hF'mem hFF' e₁ he₁_in_PF e₂ he₂_in_PF'
        (by rw [he₁_ends, he₂_ends, heq])
  have hag2 := agree_hypotheses_of_even_uncolor hχ hF' hF'_nt hwP' hhP' hnodupP' hAltP'
    hm'_lt hm'_even hχ₂_F' hmiss_u'_pos hmiss_c'_z'
  exact ⟨fun l hl d hd => hmiss_χ₂_F' _ (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
    (hF'.leaf_colors_miss l hl hd), hag2.1, hag2.2⟩

/-- All Word-RAM preconditions and step bounds needed by `multiUpdatePathCase1Prog`. -/
theorem multiUpdatePathCase1_setup {G : EdgeGraph ℕ ℕ} {κ μ α degBound : ℕ}
    (hdeg : ∀ v, G.deg v ≤ degBound)
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (he_in_PF' : (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hsame : (walkVerticesFrom G F'.center (st.pref F'))[(st.pref F').idxOf
      ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)]? =
      some (pathEnd G F.center (st.pref F))) :
    let P := G.multiVizingPath κ st.χ F
    let PF := st.pref F
    let e_new := P[PF.length]'hnext
    let x := pathEnd G F.center PF
    let PF' := st.pref F'
    let k' := PF'.idxOf e_new
    let e₁ := PF.getD (PF.length - 1) e_new
    let e₂ := PF'.getD (k' - 1) e_new
    let z := (walkVerticesFrom G F.center PF).getD (PF.length - 1) x
    let z' := (walkVerticesFrom G F'.center PF').getD (k' - 1) x
    let β := (st.χ e₁).getD 0
    let χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
    let r₁ := multiVizingAt G κ χ₁ F
    let r₂ := multiVizingAt G κ r₁.1 F'
    let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
    let f : UFan ℕ ℕ := ⟨x, z, z', e₁, e₂, β, F.prime⟩
    PF.getLast? = some e₁ ∧
    (0 < k' ∧ k' < PF'.length ∧ ∀ hk' : k' - 1 < PF'.length, PF'[k' - 1]'hk' = e₂) ∧
    (e₁ ∈ G.edges ∧ G.ends e₁ = s(x, z)) ∧
    (e₂ ∈ G.edges ∧ G.ends e₂ = s(x, z')) ∧
    (1 ≤ β ∧ β ≤ κ ∧ 1 ≤ F.prime ∧ F.prime ≤ κ) ∧
    ((∀ l ∈ F.leaves, l.colors ⊆ G.miss κ χ₁ l.vertex) ∧
     (multiRepeatColor F ∈ G.miss κ χ₁ F.center →
       ∀ e ∈ F.parentChainEdges (multiRepeatIndex F), χ₁ e = st.χ e) ∧
     (multiRepeatColor F ∉ G.miss κ χ₁ F.center →
       (∀ e ∈ F.leafEdges, χ₁ e = st.χ e) ∧ G.miss κ χ₁ F.center = G.miss κ st.χ F.center)) ∧
    ((∀ l ∈ F'.leaves, l.colors ⊆ G.miss κ r₁.1 l.vertex) ∧
     (multiRepeatColor F' ∈ G.miss κ r₁.1 F'.center →
       ∀ e ∈ F'.parentChainEdges (multiRepeatIndex F'), r₁.1 e = st.χ e) ∧
     (multiRepeatColor F' ∉ G.miss κ r₁.1 F'.center →
       (∀ e ∈ F'.leafEdges, r₁.1 e = st.χ e) ∧ G.miss κ r₁.1 F'.center = G.miss κ st.χ F'.center)) ∧
    G.IsSeparable κ r₂.1 U₁ ∧
    EdgeGraph.IsInsertResult G κ r₂.1 U₁ (.fan f) (some (insert (.fan f) U₁)) ∧
    r₁.2 ≤ 2 * degBound + μ + PF.length + 1 ∧
    r₂.2 ≤ 2 * degBound + μ + PF'.length + 1 ∧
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
  obtain ⟨hP_spec, hP_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1
  have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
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
  have hvs'_k' : vsP'[k']'(by rw [hwP'.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by
    rw [hvs'_eq, hx_eq] at hsame
    have hlen : k' < (vsP'.take (PF'.length + 1)).length := by rw [List.length_take, hwP'.1]; omega
    rw [List.getElem?_eq_getElem hlen, List.getElem_take] at hsame
    exact Option.some.inj hsame
  obtain ⟨hk_odd0, hk'_odd0⟩ := case1_indices_odd hinv hFmem hF'mem hFF' rfl rfl
    hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime hnext hk'_lt_PF' hk'_lt_P' he_new_P' hvs'_k'
  have hk_odd : k % 2 = 1 := hk_odd0
  have hk'_odd : k' % 2 = 1 := hk'_odd0
  set m := k - 1
  set m' := k' - 1
  have hm_lt : m < P.length := by omega
  have hm'_lt : m' < P'.length := by omega
  have hm_even : m % 2 = 0 := by omega
  have hm'_even : m' % 2 = 0 := by omega
  set e₁ := PF.getD m e_new
  set e₂ := PF'.getD m' e_new
  have he₁_eq : e₁ = P[m]'hm_lt := by
    dsimp only [e₁]
    rw [list_getD_eq_getElem PF (by omega : m < PF.length)]
    exact (List.getElem_of_eq hPF_eq _).trans List.getElem_take
  have he₂_eq : e₂ = P'[m']'hm'_lt := by
    dsimp only [e₂]
    rw [list_getD_eq_getElem PF' (by omega : m' < PF'.length)]
    exact (List.getElem_of_eq hPF'_eq _).trans List.getElem_take
  have hz_eq : (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF) =
      vsP[m]'(by rw [hwP.1]; omega) := by
    rw [hvs_eq, list_getD_eq_getElem _ (by rw [List.length_take, hwP.1]; omega)]; exact List.getElem_take
  have hz'_eq : (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF) =
      vsP'[m']'(by rw [hwP'.1]; omega) := by
    rw [hvs'_eq, list_getD_eq_getElem _ (by rw [List.length_take, hwP'.1]; omega)]; exact List.getElem_take
  have he₁_step := hwP.2 m hm_lt
  have he₂_step := hwP'.2 m' hm'_lt
  have he₁_col : st.χ e₁ = some (G.multiVizingColor κ st.χ F) := by
    rw [he₁_eq]; have := hAltP m hm_lt; simp only [hm_even, ↓reduceIte] at this; exact this
  have he₂_col : st.χ e₂ = some (G.multiVizingColor κ st.χ F') := by
    rw [he₂_eq]; have := hAltP' m' hm'_lt; simp only [hm'_even, ↓reduceIte] at this; exact this
  have he₁_in_PF : e₁ ∈ PF := by
    rw [he₁_eq, hPF_eq]; exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, by simp⟩
  have he₂_in_PF' : e₂ ∈ PF' := by
    rw [he₂_eq, hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨m', by rw [List.length_take]; omega, by simp⟩
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h =>
    Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr he₁_in_PF) (List.mem_toFinset.mpr (h ▸ he₂_in_PF'))
  have hQ_sub_PF : ∀ e ∈ P.take m, e ∈ PF := by
    intro e he; rw [hPF_eq]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hi
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp⟩
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hPF'_disj_F : ∀ e ∈ PF', e ∉ F.leafEdges := by
    intro e hePF' hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    rw [hvs'_eq] at hnc; rw [hPF'_eq] at hePF'
    exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc hePF'
      (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' := multiLeafEdges_disjoint_of_vertexDisjoint hF hF' hvd_FF'
  set χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := (hχ.update_none _).update_none _
  have hχ₁_of_ne : ∀ {e : ℕ}, e ≠ e₁ → e ≠ e₂ → χ₁ e = st.χ e := fun h1 h2 => by
    simp only [χ₁, Function.update_of_ne h2, Function.update_of_ne h1]
  have hχ₁_e₁ : χ₁ e₁ = none := by
    simp only [χ₁, Function.update_of_ne he₁_ne_e₂, Function.update_self]
  have hχ₁_e₂ : χ₁ e₂ = none := by
    simp only [χ₁, Function.update_self]
  have hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v := by
    intro v d hd; rw [mem_miss] at hd ⊢
    refine ⟨hd.1, fun e he hv hupd => ?_⟩
    by_cases h2 : e = e₂
    · rw [h2, hχ₁_e₂] at hupd; simp at hupd
    · by_cases h1 : e = e₁
      · rw [h1, hχ₁_e₁] at hupd; simp at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd; exact hd.2 e he hv hupd
  have hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = st.χ e := by
    intro e he; refine hχ₁_of_ne ?_ (fun h => Finset.disjoint_left.mp hdisj_PF
      (List.mem_toFinset.mpr (hQ_sub_PF e he)) (List.mem_toFinset.mpr (h ▸ he₂_in_PF')))
    intro h; rw [h, he₁_eq] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm_lt⟩) heq
    have : i = m := by simpa using congrArg Fin.val hfin
    omega
  have hχ₁_F : ∀ e ∈ F.leafEdges, e ≠ P[m]'hm_lt → χ₁ e = st.χ e := fun e heF h1 =>
    hχ₁_of_ne (he₁_eq ▸ h1) (fun h2 => hPF'_disj_F _ he₂_in_PF' (h2 ▸ heF))
  have hmiss_u_pos : 0 < m → G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    intro hmpos; refine miss_eq_of_eq_on_incident fun e _ hu => hχ₁_of_ne ?_ ?_
    · intro h1; subst h1; exact center_not_mem_ends_of_pos hwP hhP hnodupP hmpos hm_lt (he₁_eq ▸ hu)
    · intro h2; subst h2
      have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
      rw [hvs'_eq] at hnc
      exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc
        (hPF'_eq ▸ he₂_in_PF') hu
  have hmiss_ck_z : G.multiVizingColor κ st.χ F ∈ G.miss κ χ₁ (vsP[m]'(by rw [hwP.1]; omega)) := by
    rw [mem_miss]; refine ⟨hχ.color_bounds (he₁_eq ▸ he₁_step.1) he₁_col, fun e he hz hupd => ?_⟩
    by_cases h2 : e = e₂
    · rw [h2, hχ₁_e₂] at hupd; simp at hupd
    · by_cases h1 : e = e₁
      · rw [h1, hχ₁_e₁] at hupd; simp at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he (he₁_eq ▸ he₁_step.1) hz
          (by rw [he₁_eq, he₁_step.2]; exact Sym2.mem_mk_left _ _) hupd he₁_col)
  have hag1 := agree_hypotheses_of_even_uncolor hχ hF hF_nt hwP hhP hnodupP hAltP
    hm_lt hm_even hχ₁_F hmiss_u_pos hmiss_ck_z
  obtain ⟨_, _, _, hχ₂_agree, _, _, hmiss_old1, hmiss_new1, _⟩ :=
    multiVizingAt_case1_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
      hm_lt hm_even (he₁_eq ▸ hχ₁_e₁) hχ₁_Q hχ₁_F (hmiss_χ_χ₁ _ _ hF.prime_miss) hmiss_u_pos
      (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_ck_z
  set χ₂ := (multiVizingAt G κ χ₁ F).1
  have hF'_agree := case1_second_fan_agree hinv hFmem hF'mem hFF' hwP hwP' hhP' hnodupP' hAltP'
    rfl (Nat.sub_add_cancel (by omega : 1 ≤ k)) (Nat.sub_add_cancel (by omega : 1 ≤ k'))
    hnext hm_lt hm'_lt hk'_lt_PF'
    hm'_even hvs_eq hvs'_eq hvs'_k'
    he₁_eq he₂_eq he₂_col he₁_in_PF he₂_in_PF' hQ_sub_PF hPF_disj_F' hF_disj_F'
    hχ₁_of_ne hχ₁_e₁ hχ₁_e₂ hmiss_χ_χ₁ hχ₂_agree hmiss_old1 hmiss_new1
  obtain ⟨hc1_inv, _, _, _, hr1_le, hr2_le⟩ :=
    multiUpdatePathCase1_preserves hinv hFmem hF'mem hFF' hnext he_in_PF' hsame
  have hU₂_sep : G.IsSeparable κ (multiVizingAt G κ χ₂ F').1
      (insert (.fan ⟨pathEnd G F.center PF,
        (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF),
        (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF),
        e₁, e₂, (st.χ e₁).getD 0, F.prime⟩)
        (eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F')) := hc1_inv.inv75.isSeparable
  have hU₁_sep : G.IsSeparable κ (multiVizingAt G κ χ₂ F').1
      (eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F') :=
    hU₂_sep.subset (Finset.subset_insert _ _)
  have hins_res : EdgeGraph.IsInsertResult G κ (multiVizingAt G κ χ₂ F').1
      (eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F')
      (.fan ⟨pathEnd G F.center PF,
        (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF),
        (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF),
        e₁, e₂, (st.χ e₁).getD 0, F.prime⟩)
      (some (insert (.fan ⟨pathEnd G F.center PF,
        (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF),
        (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF),
        e₁, e₂, (st.χ e₁).getD 0, F.prime⟩)
        (eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'))) :=
    ⟨fun _ => rfl, fun hnot => absurd hU₂_sep hnot⟩
  have hr1_le' : (multiVizingAt G κ χ₁ F).2 ≤ 2 * degBound + μ + PF.length + 1 :=
    le_trans hr1_le (by change 2 * G.deg F.center + μ + PF.length + 1 ≤ _; have := hdeg F.center; omega)
  have hr2_le' : (multiVizingAt G κ χ₂ F').2 ≤ 2 * degBound + μ + PF'.length + 1 :=
    le_trans hr2_le (by change 2 * G.deg F'.center + μ + PF'.length + 1 ≤ _; have := hdeg F'.center; omega)
  have hgl_eq : PF.getLast? = some e₁ := by
    dsimp only [e₁]
    have hgl : PF.getLast? = PF[PF.length - 1]? := List.getLast?_eq_getElem?
    have hm_lt_PF : PF.length - 1 < PF.length := by change m < k; omega
    rw [hgl, List.getElem?_eq_getElem hm_lt_PF, list_getD_eq_getElem PF hm_lt_PF]
  have he1_ends : G.ends e₁ = s(pathEnd G F.center PF, (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF)) := by
    rw [he₁_eq, hz_eq, hx_eq]
    have h1 := he₁_step.2
    have hidx : vsP[m + 1]'(by rw [hwP.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by congr 1; omega
    rw [hidx] at h1
    exact h1.trans Sym2.eq_swap
  have he2_ends : G.ends e₂ = s(pathEnd G F.center PF, (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF)) := by
    rw [he₂_eq, hz'_eq, hx_eq]
    have h1 := he₂_step.2
    have hidx : vsP'[m' + 1]'(by rw [hwP'.1]; omega) = vsP'[k']'(by rw [hwP'.1]; omega) := by congr 1; omega
    rw [hidx, hvs'_k'] at h1
    exact h1.trans Sym2.eq_swap
  exact ⟨hgl_eq, ⟨by change 0 < k'; omega, hk'_lt_PF', fun hk' => (list_getD_eq_getElem PF' hk' e_new).symm⟩,
    ⟨by change e₁ ∈ G.edges; rw [he₁_eq]; exact he₁_step.1, he1_ends⟩,
    ⟨by change e₂ ∈ G.edges; rw [he₂_eq]; exact he₂_step.1, he2_ends⟩,
    ⟨by rw [he₁_col]; exact (hχ.color_bounds (he₁_eq ▸ he₁_step.1) he₁_col).1,
     by rw [he₁_col]; exact (hχ.color_bounds (he₁_eq ▸ he₁_step.1) he₁_col).2,
     (mem_miss.mp hF.prime_miss).1.1, (mem_miss.mp hF.prime_miss).1.2⟩,
    ⟨fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd), hag1.1, hag1.2⟩,
    hF'_agree,
    hU₁_sep, hins_res, hr1_le', hr2_le',
    le_trans hF.length_le_deg (hdeg F.center),
    le_trans hF'.length_le_deg (hdeg F'.center)⟩

end Vizing.MultiConstructProg
