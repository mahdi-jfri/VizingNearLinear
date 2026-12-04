module

public import Vizing.MultiConstruct.UpdatePathStep
import Vizing.ConstructUFans.UpdatePathCase1

/-!
# Preservation of invariants in Case 1 of multigraph `Update-Path` (Appendix A.3 / Section 7.2)

This file proves `multiUpdatePathCase1_preserves`: when the new edge `e_new = (x, y)` of `P_F`
appears in `P_{F'}` (`F' ∈ st.ℱ`) in the **same orientation** (`vizing-for-multi.tex:145`,
`build-ufans.tex:153–161`), uncoloring `e₁ = (z, x)` and `e₂ = (z', x)`, activating `F` and `F'`
via `multiVizingAt`, removing `F, F'` from `ℱ` and `e_F, e_{F'}` from `U`, adding the u-fan
`f = (x, z, z', β, α)` to `U`, and removing `P_F ∪ P_{F'}` from `S`:
* preserves `MultiReduceInv` (hence Strengthened Invariant 7.5),
* uses **Strengthened Invariant 7.5(2)** (`pref_not_parallel`) to guarantee `z ≠ z'` without
  assuming `G` is simple (`vizing-for-multi.tex:141–145`),
* adds a fresh u-fan `f ∉ U₁`,
* preserves `(G.uncolored χ).card`,
* never increases `EdgeGraph.colorCount G · γ` for any color `γ`, and
* bounds the two `multiVizingAt` step counts by `2 * deg(u) + μ + |P_F| + 1` and
  `2 * deg(u') + μ + |P_{F'}| + 1`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- Helper: in a non-trivial multigraph Vizing fan, `F.prime` never lies in any leaf's color set. -/
private theorem prime_not_mem_leaf_colors [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
    {χ : E → Option ℕ} {F : MultiVizingFan V E}
    (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {l : MultiFanLeaf V E} (hl : l ∈ F.leaves) :
    F.prime ∉ l.colors := by
  intro hmem
  obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
  by_cases hrl : r + 1 < F.leaves.length
  · exact Finset.disjoint_left.mp (hF.init_disjoint_miss r hrl) hmem hF.prime_miss
  · have hreq : r = F.leaves.length - 1 := by omega
    have hlc : F.lastColors = F.leaves[r].colors := by
      rw [F.lastColors_eq_getElem hF.nonempty]; subst hreq; rfl
    exact hnt ⟨F.prime, Finset.mem_inter.mpr ⟨hlc ▸ hmem, hF.prime_miss⟩⟩

/-- Helper: in Case 1 (same orientation), `k = |P_F|` and `k' = idxOf e_new P_{F'}` are both odd
(so `st.χ e_new = some α`, `k ≥ 1`, and `k' ≥ 1`). -/
private theorem multi_case1_indices_odd [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    {vsP vsP' : List V}
    (hwP : G.WalkVertices (G.multiVizingPath κ st.χ F) vsP) (hhP : vsP.head? = some F.center)
    (hwP' : G.WalkVertices (G.multiVizingPath κ st.χ F') vsP') (hhP' : vsP'.head? = some F'.center)
    (hAltP : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F) F.prime
      (G.multiVizingPath κ st.χ F))
    (hAltP' : EdgeGraph.AltColors st.χ (G.multiVizingColor κ st.χ F') F'.prime
      (G.multiVizingPath κ st.χ F'))
    (hF_prime : F.prime = α) (hF'_prime : F'.prime = α)
    (hne_cα : G.multiVizingColor κ st.χ F ≠ α)
    (hne_c'α : G.multiVizingColor κ st.χ F' ≠ α)
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    {k' : ℕ} (hk'_PF' : k' < (st.pref F').length)
    (hk'_P' : k' < (G.multiVizingPath κ st.χ F').length)
    (he_eq : (G.multiVizingPath κ st.χ F')[k']'hk'_P' =
      (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)
    (hvs'_k' : vsP'[k']'(by rw [hwP'.1]; omega) =
      vsP[(st.pref F).length]'(by rw [hwP.1]; omega)) :
    (st.pref F).length % 2 = 1 ∧ k' % 2 = 1 ∧
      st.χ ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext) = some α := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1
  have hF' := (h75.uAvoiding F' hF'mem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hvd := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  let k := (st.pref F).length
  let e_new := (G.multiVizingPath κ st.χ F)[k]'hnext
  have hcol_P : st.χ e_new = some (if k % 2 = 0 then G.multiVizingColor κ st.χ F else α) := by
    rw [← hF_prime]; exact hAltP k hnext
  have hcol_P' : st.χ e_new = some (if k' % 2 = 0 then G.multiVizingColor κ st.χ F' else α) := by
    change st.χ ((G.multiVizingPath κ st.χ F)[k]'hnext) = _
    rw [← hF'_prime, ← he_eq]; exact hAltP' k' hk'_P'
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
        cases vsP with
        | nil => exact absurd hwP.1 (by simp)
        | cons a t => simp only [hk0, List.getElem_cons_zero]; simpa using hhP
      by_cases hk'0 : k' = 0
      · have hx_u' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
          cases vsP' with
          | nil => exact absurd hwP'.1 (by simp)
          | cons a t => simp only [hk'0, List.getElem_cons_zero]; simpa using hhP'
        have hc : F.center = F'.center := hx_u.symm.trans (hvs'_k'.symm.trans hx_u')
        exact Finset.disjoint_left.mp hvd (by simp : F.center ∈ F.vertexSet) (by simp [hc])
      · have hstep' := hwP'.2 (k' - 1) (by omega)
        have hcol' := hAltP' (k' - 1) (by omega)
        have hodd' : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd', ↓reduceIte, hF'_prime] at hcol'
        have hx_mem : F.center ∈ G.ends ((G.multiVizingPath κ st.χ F')[k' - 1]'(by omega)) := by
          rw [← hx_u, ← hvs'_k', hstep'.2]
          have hidx : k' - 1 + 1 = k' := by omega
          simp only [hidx]; exact Sym2.mem_mk_right _ _
        exact (EdgeGraph.mem_miss.mp (hF_prime ▸ hF.prime_miss)).2 _ hstep'.1 hx_mem hcol'
    · by_cases hk'0 : k' = 0
      · have hx_u' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
          cases vsP' with
          | nil => exact absurd hwP'.1 (by simp)
          | cons a t => simp only [hk'0, List.getElem_cons_zero]; simpa using hhP'
        have hstep := hwP.2 (k - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        have hx_mem : F'.center ∈ G.ends ((G.multiVizingPath κ st.χ F)[k - 1]'(by omega)) := by
          rw [← hx_u', hvs'_k', hstep.2]
          have hidx : k - 1 + 1 = k := by omega
          simp only [hidx]; exact Sym2.mem_mk_right _ _
        exact (EdgeGraph.mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 _ hstep.1 hx_mem hcol
      · have hstep := hwP.2 (k - 1) (by omega)
        have hstep' := hwP'.2 (k' - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega)
        have hcol' := hAltP' (k' - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        have hodd' : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        simp only [hodd', ↓reduceIte, hF'_prime] at hcol'
        have hx1 : vsP[k]'(by rw [hwP.1]; omega) ∈
            G.ends ((G.multiVizingPath κ st.χ F)[k - 1]'(by omega)) := by
          rw [hstep.2]; have hidx : k - 1 + 1 = k := by omega
          simp only [hidx]; exact Sym2.mem_mk_right _ _
        have hx2 : vsP[k]'(by rw [hwP.1]; omega) ∈
            G.ends ((G.multiVizingPath κ st.χ F')[k' - 1]'(by omega)) := by
          rw [← hvs'_k', hstep'.2]; have hidx : k' - 1 + 1 = k' := by omega
          simp only [hidx]; exact Sym2.mem_mk_right _ _
        have heq := hχ.eq_of_mem_ends_color hstep.1 hstep'.1 hx1 hx2 hcol hcol'
        have hm1 : (G.multiVizingPath κ st.χ F)[k - 1]'(by omega) ∈ st.pref F := by
          rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨k - 1, by simp; omega, by simp⟩
        have hm2 : (G.multiVizingPath κ st.χ F')[k' - 1]'(by omega) ∈ st.pref F' := by
          rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨k' - 1, by simp; omega, by simp⟩
        exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hm1)
          (List.mem_toFinset.mpr (heq ▸ hm2))
  have hk'_odd : k' % 2 = 1 := by
    by_contra hnot'
    have hk'_even : k' % 2 = 0 := by omega
    have hk_n0 : k % 2 ≠ 0 := by omega
    simp only [hk_n0, ↓reduceIte] at hcol_P
    simp only [hk'_even, ↓reduceIte] at hcol_P'
    rw [hcol_P] at hcol_P'
    exact hne_c'α (Option.some.inj hcol_P').symm
  have hk_n0 : k % 2 ≠ 0 := by omega
  exact ⟨hk_odd, hk'_odd, by simpa [hk_n0] using hcol_P⟩

/-- **Case 1 of multigraph `Update-Path`** (`vizing-for-multi.tex:145`, `build-ufans.tex:153–161`):
preserves `MultiReduceInv`, adds a fresh u-fan `f = (x, z, z', β, α)`, preserves
`(G.uncolored χ).card`, never increases `EdgeGraph.colorCount G · γ`, and bounds both
`multiVizingAt` step counts. -/
theorem multiUpdatePathCase1_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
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
    let vs' := walkVerticesFrom G F'.center PF'
    let k' := PF'.idxOf e_new
    let k := PF.length
    let vs := walkVerticesFrom G F.center PF
    let e₁ := PF.getD (k - 1) e_new
    let e₂ := PF'.getD (k' - 1) e_new
    let z := vs.getD (k - 1) x
    let z' := vs'.getD (k' - 1) x
    let β := (st.χ e₁).getD 0
    let χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
    let r₁ := multiVizingAt G κ χ₁ F
    let r₂ := multiVizingAt G κ r₁.1 F'
    let ℱ₁ := (st.ℱ.erase F).erase F'
    let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
    let f : UFan V E := ⟨x, z, z', e₁, e₂, β, F.prime⟩
    let U₂ := insert (UComponent.fan f) U₁
    let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
    let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
    let st' : MultiReduceState V E := ⟨r₂.1, U₂, ℱ₁, st.L, st.pref, S₁, rem₁⟩
    MultiReduceInv G κ μ α st' ∧
    UComponent.fan f ∉ U₁ ∧
    (G.uncolored r₂.1).card = (G.uncolored st.χ).card ∧
    (∀ γ, EdgeGraph.colorCount G r₂.1 γ ≤ EdgeGraph.colorCount G st.χ γ) ∧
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
  have hprime_eq : F'.prime = F.prime := hF'_prime.trans hF_prime.symm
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
  have hne_cα : G.multiVizingColor κ st.χ F ≠ α :=
    hF_prime ▸ multiVizingColor_ne_prime hF hF_nt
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
  have hvs'_k' : vsP'[k']'(by rw [hwP'.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by
    rw [hvs'_eq, hx_eq] at hsame
    have hlen : k' < (vsP'.take (PF'.length + 1)).length := by rw [List.length_take, hwP'.1]; omega
    rw [List.getElem?_eq_getElem hlen, List.getElem_take] at hsame
    exact Option.some.inj hsame
  obtain ⟨hk_odd, hk'_odd, hcol_enew⟩ := multi_case1_indices_odd hinv hFmem hF'mem hFF'
    hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime hne_cα hne_c'α hnext hk'_lt_PF' hk'_lt_P'
    he_new_P' hvs'_k'
  have hk_odd' : k % 2 = 1 := hk_odd
  let x := vsP[k]'(by rw [hwP.1]; omega)
  set m := k - 1
  set m' := k' - 1
  have hm_even : m % 2 = 0 := by omega
  have hm'_even : m' % 2 = 0 := by omega
  have hm_lt : m < P.length := by omega
  have hm'_lt : m' < P'.length := by omega
  have he₁_eq : PF.getD m e_new = P[m]'hm_lt := by
    rw [list_getD_eq_getElem PF (by omega : m < PF.length)]
    exact (List.getElem_of_eq hPF_eq _).trans List.getElem_take
  have he₂_eq : PF'.getD m' e_new = P'[m']'hm'_lt := by
    rw [list_getD_eq_getElem PF' (by omega : m' < PF'.length)]
    exact (List.getElem_of_eq hPF'_eq _).trans List.getElem_take
  have hz_eq : (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF) =
      vsP[m]'(by rw [hwP.1]; omega) := by
    rw [hvs_eq, list_getD_eq_getElem _ (by rw [List.length_take, hwP.1]; omega)]; exact List.getElem_take
  have hz'_eq : (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF) =
      vsP'[m']'(by rw [hwP'.1]; omega) := by
    rw [hvs'_eq, list_getD_eq_getElem _ (by rw [List.length_take, hwP'.1]; omega)]; exact List.getElem_take
  let e₁ := P[m]'hm_lt; let e₂ := P'[m']'hm'_lt
  let z := vsP[m]'(by rw [hwP.1]; omega); let z' := vsP'[m']'(by rw [hwP'.1]; omega)
  have he₁_step := hwP.2 m hm_lt; have he₂_step := hwP'.2 m' hm'_lt
  have he₁_ends : G.ends e₁ = s(x, z) := by
    have h1 := he₁_step.2; have hidx : m + 1 = k := by omega
    simp only [hidx] at h1; exact h1.trans Sym2.eq_swap
  have he₂_ends : G.ends e₂ = s(x, z') := by
    have h1 := he₂_step.2; have hidx : m' + 1 = k' := by omega
    simp only [hidx] at h1; rw [hvs'_k'] at h1; exact h1.trans Sym2.eq_swap
  have he₁_col : st.χ e₁ = some c := by
    have := hAltP m hm_lt; simp only [hm_even, ↓reduceIte] at this; exact this
  have he₂_col : st.χ e₂ = some c' := by
    have := hAltP' m' hm'_lt; simp only [hm'_even, ↓reduceIte] at this; exact this
  have hβ_eq : (st.χ (PF.getD m e_new)).getD 0 = c := by rw [he₁_eq, he₁_col]; rfl
  have he₁_in_PF : e₁ ∈ PF := by
    rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, by simp [e₁]⟩
  have he₂_in_PF' : e₂ ∈ PF' := by
    rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨m', by rw [List.length_take]; omega, by simp [e₂]⟩
  have he₁_ne_e₂ : e₁ ≠ e₂ := fun h =>
    Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr he₁_in_PF)
      (List.mem_toFinset.mpr (h ▸ he₂_in_PF'))
  -- Strengthened Invariant 7.5(2) guarantees `e₁` and `e₂` are not parallel, so `z ≠ z'`!
  have hz_ne_z' : z ≠ z' := fun h =>
    h75.pref_not_parallel F hFmem F' hF'mem hFF' e₁ he₁_in_PF e₂ he₂_in_PF'
      (by rw [he₁_ends, he₂_ends, h])
  have hx_ne_z : x ≠ z := G.ne_of_ends_eq he₁_step.1 he₁_ends
  have hx_ne_z' : x ≠ z' := G.ne_of_ends_eq he₂_step.1 he₂_ends
  have hcc'_ne : c ≠ c' := fun heq =>
    he₁_ne_e₂ (hχ.eq_of_mem_ends_color he₁_step.1 he₂_step.1
      (by rw [he₁_ends]; exact Sym2.mem_mk_left _ _)
      (by rw [he₂_ends]; exact Sym2.mem_mk_left _ _) he₁_col (heq ▸ he₂_col))
  -- Disjointness helpers
  have hQ_sub_PF : ∀ e ∈ P.take m, e ∈ PF := by
    intro e he; rw [hPF_eq]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hi
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp⟩
  have hQ'_sub_PF' : ∀ e ∈ P'.take m', e ∈ PF' := by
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
  -- Define `χ₁`, `χ₂`, `χ₃` and apply `multiVizingAt_case1_step` twice.
  let χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := (hχ.update_none e₁).update_none e₂
  have hχ₁_of_ne : ∀ {e : E}, e ≠ e₁ → e ≠ e₂ → χ₁ e = st.χ e := fun h1 h2 => by
    simp only [χ₁, Function.update_of_ne h2, Function.update_of_ne h1]
  have hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v := by
    intro v d hd; rw [EdgeGraph.mem_miss] at hd ⊢
    refine ⟨hd.1, fun e he hv hupd => ?_⟩
    by_cases h2 : e = e₂
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e₁
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd; exact hd.2 e he hv hupd
  have hχ₁_e₁ : χ₁ e₁ = none := by
    simp only [χ₁, Function.update_of_ne he₁_ne_e₂, Function.update_self]
  have hχ₁_e₂ : χ₁ e₂ = none := by simp only [χ₁, Function.update_self]
  have hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = st.χ e := by
    intro e he; refine hχ₁_of_ne ?_ (fun h => Finset.disjoint_left.mp hdisj_PF
      (List.mem_toFinset.mpr (hQ_sub_PF e he)) (List.mem_toFinset.mpr (h ▸ he₂_in_PF')))
    intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm_lt⟩) heq
    have hval : i = m := by simpa using congrArg Fin.val hfin
    omega
  have hχ₁_F : ∀ e ∈ F.leafEdges, e ≠ e₁ → χ₁ e = st.χ e := fun e heF h1 =>
    hχ₁_of_ne h1 (fun h2 => hPF'_disj_F e₂ he₂_in_PF' (h2 ▸ heF))
  have hmiss_u_pos : 0 < m → G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    intro hmpos
    refine miss_eq_of_eq_on_incident fun e _ hu => hχ₁_of_ne ?_ ?_
    · intro h1; subst h1
      have hv0 : vsP[0]'(by rw [hwP.1]; omega) = F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa using hhP
      rw [he₁_step.2, Sym2.mem_iff] at hu
      have hinj := List.nodup_iff_injective_getElem.mp hnodupP
      rcases hu with h | h
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨m, by rw [hwP.1]; omega⟩)
          (hv0.trans h)
        have hval : 0 = m := by simpa using congrArg Fin.val hfin
        omega
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨m + 1, by rw [hwP.1]; omega⟩)
          (hv0.trans h)
        have hval : 0 = m + 1 := by simpa using congrArg Fin.val hfin
        omega
    · intro h2; subst h2
      have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
      rw [hvs'_eq] at hnc
      exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc
        (hPF'_eq ▸ he₂_in_PF') hu
  have hmiss_ck_z : c ∈ G.miss κ χ₁ z := by
    rw [EdgeGraph.mem_miss]; refine ⟨hχ.color_bounds he₁_step.1 he₁_col, fun e he hz hupd => ?_⟩
    by_cases h2 : e = e₂
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e₁
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he he₁_step.1 hz
          (by rw [he₁_ends]; exact Sym2.mem_mk_right _ _) hupd he₁_col)
  have hmiss_ck_x : c ∈ G.miss κ χ₁ x := by
    rw [EdgeGraph.mem_miss]; refine ⟨hχ.color_bounds he₁_step.1 he₁_col, fun e he hx hupd => ?_⟩
    by_cases h2 : e = e₂
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e₁
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he he₁_step.1 hx
          (by rw [he₁_ends]; exact Sym2.mem_mk_left _ _) hupd he₁_col)
  have hmiss_ck'_z' : c' ∈ G.miss κ χ₁ z' := by
    rw [EdgeGraph.mem_miss]; refine ⟨hχ.color_bounds he₂_step.1 he₂_col, fun e he hz' hupd => ?_⟩
    by_cases h2 : e = e₂
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e₁
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h2 (hχ.eq_of_mem_ends_color he he₂_step.1 hz'
          (by rw [he₂_ends]; exact Sym2.mem_mk_right _ _) hupd he₂_col)
  have hstepF := multiVizingAt_case1_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
    hm_lt hm_even hχ₁_e₁ hχ₁_Q hχ₁_F (hmiss_χ_χ₁ _ _ hF.prime_miss) hmiss_u_pos
    (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_ck_z
  let χ₂ := (multiVizingAt G κ χ₁ F).1
  have hχ₂_col : G.IsPartialColoring κ χ₂ := hstepF.1.1
  have hχ₂_e₂ : χ₂ e₂ = none := by
    dsimp only [χ₂]
    rw [hstepF.2.2.2.1 e₂ (hPF'_disj_F e₂ he₂_in_PF')
      (fun h => Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr (hQ_sub_PF e₂ h))
        (List.mem_toFinset.mpr he₂_in_PF')), hχ₁_e₂]
  have hχ₂_Q' : ∀ e ∈ P'.take m', χ₂ e = st.χ e := by
    intro e he; have he_PF' := hQ'_sub_PF' e he
    dsimp only [χ₂]
    rw [hstepF.2.2.2.1 e (hPF'_disj_F e he_PF')
      (fun h => Finset.disjoint_left.mp hdisj_PF
        (List.mem_toFinset.mpr (hQ_sub_PF e h)) (List.mem_toFinset.mpr he_PF'))]
    refine hχ₁_of_ne (fun h => Finset.disjoint_left.mp hdisj_PF
      (List.mem_toFinset.mpr (h ▸ he₁_in_PF)) (List.mem_toFinset.mpr he_PF')) ?_
    intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m', hm'_lt⟩) heq
    have hval : i = m' := by simpa using congrArg Fin.val hfin
    omega
  have hχ₂_F' : ∀ e ∈ F'.leafEdges, e ≠ e₂ → χ₂ e = st.χ e := fun e heF' h2 => by
    dsimp only [χ₂]
    rw [hstepF.2.2.2.1 e (fun h => hF_disj_F' e h heF')
      (fun h => hPF_disj_F' e (hQ_sub_PF e h) heF')]
    exact hχ₁_of_ne (fun h1 => hPF_disj_F' e₁ he₁_in_PF (h1 ▸ heF')) h2
  have hmiss_u'_pos : 0 < m' → G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    intro hm'pos
    refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    dsimp only [χ₂]
    rw [hstepF.2.2.2.1 e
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
        exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc'
          (hPF_eq ▸ hQ_sub_PF e hmem) hu')]
    refine hχ₁_of_ne ?_ ?_
    · intro h1; subst h1
      have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
      rw [hvs_eq] at hnc'
      exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc'
        (hPF_eq ▸ he₁_in_PF) hu'
    · intro h2; subst h2
      have hv0' : vsP'[0]'(by rw [hwP'.1]; omega) = F'.center := by
        cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa using hhP'
      rw [he₂_step.2, Sym2.mem_iff] at hu'
      have hinj := List.nodup_iff_injective_getElem.mp hnodupP'
      rcases hu' with h | h
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨m', by rw [hwP'.1]; omega⟩)
          (hv0'.trans h)
        have hval : 0 = m' := by simpa using congrArg Fin.val hfin
        omega
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩)
          (a₂ := ⟨m' + 1, by rw [hwP'.1]; omega⟩) (hv0'.trans h)
        have hval : 0 = m' + 1 := by simpa using congrArg Fin.val hfin
        omega
  have hmiss_χ₂_disjF : ∀ v d, v ∉ F.vertexSet → d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v d hv hd; by_contra hnot
    rcases hstepF.2.2.2.2.2.2.1 v d hd (hmiss_χ_χ₁ v d hd) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact hv (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · exact hv (by simp)
  have hnot_miss_z' : c' ∉ G.miss κ st.χ z' :=
    EdgeGraph.not_mem_miss_of_color he₂_step.1 (by rw [he₂_ends]; exact Sym2.mem_mk_right _ _) he₂_col
  have hmiss_ck'_z'_2 : c' ∈ G.miss κ χ₂ z' := by
    by_contra hnot
    rcases hstepF.2.2.2.2.2.2.2.1 z' c' hmiss_ck'_z' hnot with
      ⟨l, hl, hzv, hcl⟩ | ⟨_, hca | hcc⟩ | hz'z
    · rw [hzv] at hnot_miss_z'; exact hnot_miss_z' (hF.leaf_colors_miss l hl hcl)
    · exact hne_c'α (hca.trans hF_prime)
    · exact hcc'_ne hcc.symm
    · exact hz_ne_z' hz'z.symm
  have hstepF' := multiVizingAt_case1_step hχ hχ₂_col hF' hF'_nt hP'_spec hwP' hhP' hnodupP' rfl
    hm'_lt hm'_even hχ₂_e₂ hχ₂_Q' hχ₂_F'
    (hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet))
      hF'.prime_miss)
    hmiss_u'_pos
    (fun l hl d hd => hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF'
      (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
      (hF'.leaf_colors_miss l hl hd))
    hmiss_ck'_z'_2
  let χ₃ := (multiVizingAt G κ χ₂ F').1
  have hχ₃_col : G.IsPartialColoring κ χ₃ := hstepF'.1.1
  -- Apply shared `twoMultiFan_cleanup_inv`!
  have hmiss_rem : ∀ v d, d ∈ G.miss κ st.χ v → d ∉ G.miss κ χ₃ v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F.center ∧ d = F.prime) ∨
      (∃ l ∈ F'.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F'.center ∧ d = F'.prime) := by
    intro v d hd hd3
    by_cases hd2 : d ∈ G.miss κ χ₂ v
    · rcases hstepF'.2.2.2.2.2.2.1 v d hd hd2 hd3 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hstepF.2.2.2.2.2.2.1 v d hd (hmiss_χ_χ₁ v d hd) hd2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hedges_unch : ∀ e, e ∉ F.leafEdges → e ∉ F'.leafEdges → e ∉ PF →
      (∀ e' ∈ PF', G.ends e ≠ G.ends e') → χ₃ e = st.χ e := by
    intro e hF1 hF2 hP1 hP2_par
    have hP2 : e ∉ PF' := fun h => hP2_par e h rfl
    dsimp only [χ₃]
    rw [hstepF'.2.2.2.1 e hF2 (fun h => hP2 (hQ'_sub_PF' e h))]
    dsimp only [χ₂]
    rw [hstepF.2.2.2.1 e hF1 (fun h => hP1 (hQ_sub_PF e h))]
    exact hχ₁_of_ne (fun h => hP1 (h ▸ he₁_in_PF)) (fun h => hP2 (h ▸ he₂_in_PF'))
  have hmemF_unc1 : F.firstEdge hF.nonempty ∈ G.uncolored χ₁ := by
    refine EdgeGraph.mem_uncolored.mpr
      ⟨by rw [F.firstEdge_eq_getElem hF.nonempty]
          exact (hF.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF.nonempty))).1, ?_⟩
    rw [F.firstEdge_eq_getElem hF.nonempty]
    have hne1 : (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)).edge ≠ e₁ := fun h => by
      rw [← h, hF.first_uncolored] at he₁_col; simp at he₁_col
    rw [hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩) hne1]
    exact hF.first_uncolored
  have hunc2_eq := uncolored_eq_erase_of_extends hstepF.1 hstepF.2.2.1 hmemF_unc1
  have hmemF'_unc2 : F'.firstEdge hF'.nonempty ∈ G.uncolored χ₂ := by
    refine EdgeGraph.mem_uncolored.mpr
      ⟨by rw [F'.firstEdge_eq_getElem hF'.nonempty]
          exact (hF'.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF'.nonempty))).1, ?_⟩
    rw [F'.firstEdge_eq_getElem hF'.nonempty]
    have hne2 : (F'.leaves[0]'(List.length_pos_iff.mpr hF'.nonempty)).edge ≠ e₂ := fun h => by
      rw [← h, hF'.first_uncolored] at he₂_col; simp at he₂_col
    rw [hχ₂_F' _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩) hne2]
    exact hF'.first_uncolored
  have hunc3_eq := uncolored_eq_erase_of_extends hstepF'.1 hstepF'.2.2.1 hmemF'_unc2
  have hunc_only : ∀ e ∈ G.uncolored st.χ, χ₃ e ≠ none →
      e = F.firstEdge hF.nonempty ∨ e = F'.firstEdge hF'.nonempty := by
    intro e he hne
    have h1 := EdgeGraph.mem_uncolored.mp he
    have he_unc1 : e ∈ G.uncolored χ₁ := EdgeGraph.mem_uncolored.mpr ⟨h1.1, by
      rw [hχ₁_of_ne (fun h => by rw [h, he₁_col] at h1; simp at h1)
        (fun h => by rw [h, he₂_col] at h1; simp at h1)]; exact h1.2⟩
    have hnot3 : e ∉ G.uncolored χ₃ := fun h => hne (EdgeGraph.mem_uncolored.mp h).2
    rw [hunc3_eq, hunc2_eq] at hnot3
    by_contra hboth; push Not at hboth
    exact hnot3 (Finset.mem_erase.mpr ⟨hboth.2, Finset.mem_erase.mpr ⟨hboth.1, he_unc1⟩⟩)
  have hclean := twoMultiFan_cleanup_inv hinv hFmem hF'mem hFF' hχ₃_col hunc_only hmiss_rem hedges_unch
  -- Validity & separability of the new u-fan `f = (x, z, z', β, α)`!
  have hχ₃_e₁ : χ₃ e₁ = none := by
    dsimp only [χ₃]
    rw [hstepF'.2.2.2.1 e₁ (hPF_disj_F' e₁ he₁_in_PF)
      (fun h => Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr he₁_in_PF)
        (List.mem_toFinset.mpr (hQ'_sub_PF' e₁ h)))]
    exact hstepF.2.2.2.2.1
  have hx_ne_u : x ≠ F.center := fun h => by
    dsimp only [x] at h
    exact (EdgeGraph.mem_miss.mp (hF_prime ▸ hF.prime_miss)).2 e_new (hwP.2 k hnext).1
      (by rw [← h, (hwP.2 k hnext).2]; exact Sym2.mem_mk_left _ _) hcol_enew
  have hx_ne_u' : x ≠ F'.center := fun h => by
    dsimp only [x] at h
    exact (EdgeGraph.mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 e_new (hwP.2 k hnext).1
      (by rw [← h, (hwP.2 k hnext).2]; exact Sym2.mem_mk_left _ _) hcol_enew
  have hnot_miss_x : c ∉ G.miss κ st.χ x :=
    EdgeGraph.not_mem_miss_of_color he₁_step.1 (by rw [he₁_ends]; exact Sym2.mem_mk_left _ _) he₁_col
  have hβ_miss_x2 : c ∈ G.miss κ χ₂ x := by
    by_contra hnot
    rcases hstepF.2.2.2.2.2.2.2.1 x c hmiss_ck_x hnot with
      ⟨l, hl, hxv, hcl⟩ | ⟨hxu, _⟩ | hxz
    · rw [hxv] at hnot_miss_x; exact hnot_miss_x (hF.leaf_colors_miss l hl hcl)
    · exact hx_ne_u hxu
    · exact hx_ne_z hxz
  have hβ_miss_x3 : c ∈ G.miss κ χ₃ x := by
    by_contra hnot
    rcases hstepF'.2.2.2.2.2.2.2.1 x c hβ_miss_x2 hnot with
      ⟨l, hl, hxv, hcl⟩ | ⟨hxu', _⟩ | hxz'
    · rw [hxv] at hnot_miss_x; exact hnot_miss_x (hF'.leaf_colors_miss l hl hcl)
    · exact hx_ne_u' hxu'
    · exact hx_ne_z' hxz'
  have hα_miss_z3 : F.prime ∈ G.miss κ χ₃ z := by
    by_contra hnot
    rcases hstepF'.2.2.2.2.2.2.2.1 z F.prime hstepF.2.2.2.2.2.1 hnot with
      ⟨l, hl, _, hcl⟩ | ⟨hzu', _ | hcc⟩ | hzz'
    · exact prime_not_mem_leaf_colors hF' hF'_nt hl (hprime_eq.symm ▸ hcl)
    · have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
      rw [hvs_eq] at hnc'
      exact hnc' (hzu' ▸ List.mem_iff_getElem.mpr
        ⟨m, by rw [List.length_take, hwP.1]; omega, by simp [z]⟩)
    · exact hne_c'α (hcc.symm.trans hF_prime)
    · exact hz_ne_z' hzz'
  let f : UFan V E := ⟨x, z, z', e₁, e₂, c, F.prime⟩
  have hf_valid : G.IsUFan κ χ₃ f :=
    ⟨hx_ne_z, hx_ne_z', hz_ne_z', by dsimp only [f]; rw [hF_prime]; exact hne_cα,
     he₁_step.1, he₁_ends, hχ₃_e₁, he₂_step.1, he₂_ends, hstepF'.2.2.2.2.1,
     hβ_miss_x3, hα_miss_z3, by dsimp only [f]; rw [← hprime_eq]; exact hstepF'.2.2.2.2.2.1⟩
  let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
  have hU₁_eq : U₁ = (st.U.erase (.edge eF)).erase (.edge eF') := by
    simp only [U₁, eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF,
      eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF']
  have hU₁_sub : U₁ ⊆ st.U :=
    hU₁_eq ▸ Finset.Subset.trans (Finset.erase_subset _ _) (Finset.erase_subset _ _)
  have hf_not_U₁ : UComponent.fan f ∉ U₁ := fun hmem =>
    Option.some_ne_none _
      (he₁_col.symm.trans (h75.isSeparable.1 (.fan f) (hU₁_sub hmem)).2.2.2.2.2.2.1)
  have hf_disj_edges : ∀ g ∈ U₁, Disjoint (UComponent.fan f).edges g.edges := by
    intro g hg; rw [Finset.disjoint_left]; intro e hef heg
    have hval := h75.isSeparable.1 g (hU₁_sub hg)
    have he_none : st.χ e = none := by
      cases g with
      | fan g' =>
        simp only [UComponent.edges, UFan.edges, Finset.mem_insert, Finset.mem_singleton] at heg
        rcases heg with rfl | rfl; exact hval.2.2.2.2.2.2.1; exact hval.2.2.2.2.2.2.2.2.2.1
      | edge g' =>
        simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at heg
        subst heg; exact hval.2.2.1
    simp only [UComponent.edges, UFan.edges, f, Finset.mem_insert, Finset.mem_singleton] at hef
    rcases hef with rfl | rfl
    · rw [he₁_col] at he_none; simp at he_none
    · rw [he₂_col] at he_none; simp at he_none
  have hf_disj_color : ∀ v d, (UComponent.fan f).colorAt v = some d →
      ∀ g ∈ U₁, g.colorAt v ≠ some d := by
    intro v d hfc g hg hgc
    have hgU := hU₁_sub hg; have hd_miss := (h75.isSeparable.1 g hgU).colorAt_mem_miss hgc
    simp only [UComponent.colorAt, UFan.colorAt, f] at hfc
    split_ifs at hfc with hvx hvz
    · subst hvx; simp only [Option.some.injEq] at hfc; subst hfc; exact hnot_miss_x hd_miss
    · simp only [Option.some.injEq] at hfc; subst hfc
      rcases hvz with rfl | rfl
      · by_cases hm0 : m = 0
        · have hz_u : z = F.center := by
            cases vsP with
            | nil => exact absurd hwP.1 (by simp)
            | cons a t => simpa [z, hm0] using hhP
          rw [hz_u] at hgc
          have heq := h75.isSeparable.2.2 F.center g hgU (.edge eF)
            (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1 F.prime hgc
            (by simp [UComponent.colorAt, UEdge.colorAt, hFeF.1, hFeF.2.1])
          rw [hU₁_eq] at hg; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase hg)).1 heq
        · have hstep_prev := hwP.2 (m - 1) (by omega); have hcol_prev := hAltP (m - 1) (by omega)
          have hodd : (m - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte] at hcol_prev
          have hzm : vsP[m - 1 + 1]'(by rw [hwP.1]; omega) = z := by congr 1; omega
          exact (EdgeGraph.mem_miss.mp hd_miss).2 _ hstep_prev.1
            (by rw [hstep_prev.2, hzm]; exact Sym2.mem_mk_right _ _) hcol_prev
      · by_cases hm'0 : m' = 0
        · have hz'_u' : z' = F'.center := by
            cases vsP' with
            | nil => exact absurd hwP'.1 (by simp)
            | cons a t => simpa [z', hm'0] using hhP'
          rw [hz'_u'] at hgc
          have heq := h75.isSeparable.2.2 F'.center g hgU (.edge eF')
            (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1 F.prime hgc
            (by simp [UComponent.colorAt, UEdge.colorAt, hFeF'.1, hFeF'.2.1, ← hprime_eq])
          rw [hU₁_eq] at hg; exact (Finset.mem_erase.mp hg).1 heq
        · have hstep_prev := hwP'.2 (m' - 1) (by omega); have hcol_prev := hAltP' (m' - 1) (by omega)
          have hodd : (m' - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte, hprime_eq] at hcol_prev
          have hz'm' : vsP'[m' - 1 + 1]'(by rw [hwP'.1]; omega) = z' := by congr 1; omega
          exact (EdgeGraph.mem_miss.mp hd_miss).2 _ hstep_prev.1
            (by rw [hstep_prev.2, hz'm']; exact Sym2.mem_mk_right _ _) hcol_prev
  let U₂ := insert (UComponent.fan f) U₁
  have hU₂_sep : G.IsSeparable κ χ₃ U₂ := by
    refine ⟨fun g hg => ?_, fun g₁ h1 g₂ h2 hne => ?_, fun v g₁ h1 g₂ h2 d hd1 hd2 => ?_⟩
    · rcases Finset.mem_insert.mp hg with rfl | hg₁
      · exact hf_valid
      · exact hclean.1.1 g hg₁
    · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · exact absurd rfl hne
      · exact hf_disj_edges g₂ h2'
      · exact (hf_disj_edges g₁ h1').symm
      · exact hclean.1.2.1 g₁ h1' g₂ h2' hne
    · rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
      · rfl
      · exact absurd hd2 (hf_disj_color v d hd1 g₂ h2')
      · exact absurd hd1 (hf_disj_color v d hd2 g₁ h1')
      · exact hclean.1.2.2 v g₁ h1' g₂ h2' d hd1 hd2
  have hprim_eq : EdgeGraph.uEdgesOfColor U₂ α = EdgeGraph.uEdgesOfColor U₁ α := by
    ext e; simp [U₂]
  have hmatch' : MultiFansMatchUEdges U₂ α ((st.ℱ.erase F).erase F') := by
    rw [MultiFansMatchUEdges, hprim_eq]; exact hclean.2.1
  have huav' : ∀ F'' ∈ (st.ℱ.erase F).erase F', G.IsMultiUAvoiding κ μ χ₃ U₂ F'' := by
    intro F'' hF''
    have hFA''1 := (hclean.2.2.2.2 F'' hF'').1
    have hF''mem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF'')
    have hF''v := (h75.uAvoiding F'' hF''mem).1
    have hF''_nt := hinv.nonTrivial F'' hF''mem
    obtain ⟨e'', he''_prim, hFe''⟩ := hinv.matchesUEdges.1 F'' hF''mem
    have hF''_prime : F''.prime = α := hFe''.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp he''_prim).2
    refine ⟨hFA''1.1, fun l hl d hd =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hFA''1.2 l hl hd)).1, ?_⟩⟩
    intro hmem; obtain ⟨g, hg, hgc⟩ := mem_assignedColors.mp hmem
    rcases Finset.mem_insert.mp hg with rfl | hg₁
    · simp only [UComponent.colorAt, UFan.colorAt, f] at hgc
      split_ifs at hgc with hvx _
      · simp only [Option.some.injEq] at hgc
        rw [← hvx, hgc] at hnot_miss_x
        exact hnot_miss_x (hF''v.leaf_colors_miss l hl hd)
      · simp only [Option.some.injEq] at hgc
        have hd_eq : d = F''.prime := hgc.symm.trans (hF_prime.trans hF''_prime.symm)
        exact prime_not_mem_leaf_colors hF''v hF''_nt hl (hd_eq ▸ hd)
    · exact (Finset.mem_sdiff.mp (hFA''1.2 l hl hd)).2 (mem_assignedColors.mpr ⟨g, hg₁, hgc⟩)
  -- Uncolored-edge count and `EdgeGraph.colorCount`
  have hcard_unc : (G.uncolored χ₃).card = (G.uncolored st.χ).card := by
    have h1 : G.uncolored (Function.update st.χ e₁ none) = insert e₁ (G.uncolored st.χ) := by
      ext e; simp only [EdgeGraph.mem_uncolored, Finset.mem_insert]
      by_cases h : e = e₁
      · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨he₁_step.1, by simp⟩⟩
      · simp [h]
    have h2 : G.uncolored χ₁ = insert e₂ (G.uncolored (Function.update st.χ e₁ none)) := by
      ext e; simp only [EdgeGraph.mem_uncolored, Finset.mem_insert]
      by_cases h : e = e₂
      · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨he₂_step.1, by simp [χ₁]⟩⟩
      · simp [χ₁, h]
    have hnot1 : e₁ ∉ G.uncolored st.χ := by
      rw [EdgeGraph.mem_uncolored]; intro h; rw [he₁_col] at h; simp at h
    have hnot2 : e₂ ∉ G.uncolored (Function.update st.χ e₁ none) := by
      rw [h1, Finset.mem_insert, not_or]; refine ⟨he₁_ne_e₂.symm, ?_⟩
      rw [EdgeGraph.mem_uncolored]; intro h; rw [he₂_col] at h; simp at h
    have hc1 : (G.uncolored χ₁).card = (G.uncolored st.χ).card + 2 := by
      rw [h2, Finset.card_insert_of_notMem hnot2, h1, Finset.card_insert_of_notMem hnot1]
    have hsf : (G.uncolored χ₂).card + 1 = (G.uncolored χ₁).card := hstepF.2.2.1
    have hsf' : (G.uncolored χ₃).card + 1 = (G.uncolored χ₂).card := hstepF'.2.2.1
    omega
  have hcc : ∀ γ, EdgeGraph.colorCount G χ₃ γ ≤ EdgeGraph.colorCount G st.χ γ := by
    intro γ
    have h1 := colorCount_update_none_exact he₁_step.1 he₁_col γ
    have h2 : Function.update st.χ e₁ none e₂ = some c' := by
      rw [Function.update_of_ne he₁_ne_e₂.symm, he₂_col]
    have h3 : EdgeGraph.colorCount G χ₁ γ + (if γ = c' then 1 else 0) =
        EdgeGraph.colorCount G (Function.update st.χ e₁ none) γ :=
      colorCount_update_none_exact he₂_step.1 h2 γ
    have h4 : EdgeGraph.colorCount G χ₂ γ ≤ EdgeGraph.colorCount G χ₁ γ + if γ = c then 1 else 0 :=
      hstepF.2.2.2.2.2.2.2.2 γ
    have h5 : EdgeGraph.colorCount G χ₃ γ ≤ EdgeGraph.colorCount G χ₂ γ + if γ = c' then 1 else 0 :=
      hstepF'.2.2.2.2.2.2.2.2 γ
    calc EdgeGraph.colorCount G χ₃ γ
        ≤ EdgeGraph.colorCount G χ₂ γ + (if γ = c' then 1 else 0) := h5
      _ ≤ (EdgeGraph.colorCount G χ₁ γ + (if γ = c then 1 else 0)) +
            (if γ = c' then 1 else 0) := Nat.add_le_add_right h4 _
      _ = (EdgeGraph.colorCount G χ₁ γ + (if γ = c' then 1 else 0)) +
            (if γ = c then 1 else 0) := Nat.add_right_comm _ _ _
      _ = EdgeGraph.colorCount G (Function.update st.χ e₁ none) γ + (if γ = c then 1 else 0) := by
            rw [h3]
      _ = EdgeGraph.colorCount G st.χ γ := h1
  -- Final assembly
  dsimp only [m, m', k, k', e_new, PF, PF', P, P'] at hβ_eq he₁_eq he₂_eq hz_eq hz'_eq hx_eq ⊢
  rw [hβ_eq, hz_eq, hz'_eq, he₁_eq, he₂_eq, hx_eq]
  refine ⟨⟨hχ₃_col, ?_, hmatch', fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').2.1, ?_, ?_⟩,
    hf_not_U₁, hcard_unc, hcc,
    le_trans hstepF.2.1 (Nat.add_le_add_right (Nat.add_le_add_left (Nat.sub_le _ _) _) _),
    le_trans hstepF'.2.1 (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.le_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) hk'_lt_PF')) _) _)⟩
  · refine ⟨fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').2.2,
      fun F₁ h1 F₂ h2 hne => h75.pref_not_parallel F₁
        (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
        F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne,
      hclean.2.2.2.1, hU₂_sep, hmatch'.card_eq hclean.2.2.1, huav', hclean.2.2.1⟩
  · intro F₁ h1 F₂ h2 hne
    exact hinv.centers_disjoint_prefs F₁ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h1))
      F₂ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h2)) hne
  · intro F'' hF''
    exact hinv.pref_le_L F'' (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hF''))

end Vizing
