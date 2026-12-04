module

public import Vizing.MultiConstruct.UpdatePathCase2
import Vizing.ConstructUFans.UpdatePathCase1
import Vizing.ConstructUFans.PruneHelpers

/-!
# Case 2' preservation for multigraph Algorithm 5 (`Update-Path`, Appendix A.3)

This module formalizes the **new parallel-edge case** (Case 2') of multigraph `Update-Path`
described in Appendix A.3 (`vizing-for-multi.tex:145`): when the next edge `e_new = (x, y)` of
`multiVizingPath(F)` is **parallel** to a distinct edge `e' ∈ P_{F'}` (`e' ≠ e_new`,
`G.ends e' = G.ends e_new`) for some `F' ∈ ℱ`:

1. `multi_case2'_props`: proves `F ≠ F'`, both `k = |P_F|` and `k' = idxOf e' P_{F'}` are even,
   `c ≠ c'`, `e'` is traversed in the **opposite** orientation (`y → x`), `2 ≤ k`, and `k' = k`
   (using `centers_disjoint_prefs`, `pref_edge_disjoint`, and `pref_le_L` without requiring
   strict non-maximality of `P_{F'}`).
2. `multiUpdatePathCase2'_preserves`: uncoloring `e_new` and `e'`, running `G.multiVizing` on
   `F` and `F'`, and coloring `e_new ← α = F.prime`:
   * preserves `MultiReduceInv` (hence Strengthened Invariant 7.5),
   * extends the coloring to 1 more edge (`(G.uncolored χ₄).card + 1 = (G.uncolored st.χ).card`),
   * increases `EdgeGraph.colorCount G · γ` by at most `if γ = F.prime then 1 else 0`, and
   * bounds both `G.multiVizing` step counts by `2 * deg(u) + μ + |P_F| + 1` and
     `2 * deg(u') + μ + |P_{F'}| + 1`.
-/

@[expose] public section

namespace Vizing

variable {V E : Type*}

/-- Helper: in a non-trivial multigraph Vizing fan, `F.prime` never lies in any leaf's color set. -/
private theorem prime_not_mem_leaf_colors' [DecidableEq V] {G : EdgeGraph V E} {κ μ : ℕ}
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

/-- Structural properties of the new parallel-edge case (Case 2', `vizing-for-multi.tex:145`):
when `e' ∈ st.pref F'` is parallel to `e_new = P[k]` (`e' ≠ e_new`, `G.ends e' = G.ends e_new`),
we have `F ≠ F'`, `k % 2 = 0`, `k' % 2 = 0`, `c ≠ c'`, opposite orientations (`y → x` on `P_{F'}`),
`2 ≤ k`, and `k' = k` (hence `2 ≤ k'`). -/
theorem multi_case2'_props [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ)
    {P P' : List E} {c c' : ℕ}
    (hP_eq : P = G.multiVizingPath κ st.χ F)
    (hP'_eq : P' = G.multiVizingPath κ st.χ F')
    (hnext : (st.pref F).length < P.length)
    (hPF_len : (st.pref F).length + 1 = st.L)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    {e' : E} (he'_in_PF' : e' ∈ st.pref F')
    (he'_ne : e' ≠ P[(st.pref F).length]'hnext)
    (he'_par : G.ends e' = G.ends (P[(st.pref F).length]'hnext))
    {vsP vsP' : List V}
    (hwP : G.WalkVertices P vsP) (hhP : vsP.head? = some F.center)
    (hwP' : G.WalkVertices P' vsP') (hhP' : vsP'.head? = some F'.center)
    (hAltP : EdgeGraph.AltColors st.χ c F.prime P)
    (hAltP' : EdgeGraph.AltColors st.χ c' F'.prime P')
    (hF_prime : F.prime = α) (hF'_prime : F'.prime = α) :
    let k := (st.pref F).length
    let k' := (st.pref F').idxOf e'
    F ≠ F' ∧
    k % 2 = 0 ∧
    k' % 2 = 0 ∧
    2 ≤ k ∧
    k' = k ∧
    c ≠ c' ∧
    (∃ hk' : k' < P'.length,
      P'[k']'hk' = e' ∧
      vsP'[k']'(by rw [hwP'.1]; omega) = vsP[k + 1]'(by rw [hwP.1]; omega) ∧
      vsP'[k' + 1]'(by rw [hwP'.1]; omega) = vsP[k]'(by rw [hwP.1]; omega)) := by
  have hχ := hinv.isPartial
  have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1; have hF_nt := hinv.nonTrivial F hFmem
  have hF' := (h75.uAvoiding F' hF'mem).1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  have hPF_le : (st.pref F).length ≤ P.length := hP_eq ▸ (h75.pref_is_prefix F hFmem).1
  have hPF_eq : st.pref F = P.take (st.pref F).length := hP_eq ▸ (h75.pref_is_prefix F hFmem).2
  have hPF'_le : (st.pref F').length ≤ P'.length := hP'_eq ▸ (h75.pref_is_prefix F' hF'mem).1
  have hPF'_eq : st.pref F' = P'.take (st.pref F').length := hP'_eq ▸ (h75.pref_is_prefix F' hF'mem).2
  have hPF'_le_L : (st.pref F').length ≤ st.L := hinv.pref_le_L F' hF'mem
  have hP_path : G.IsPathFrom F.center (G.multiVizingPathEnd κ st.χ F) P := hP_eq ▸ hP_spec.1.1
  have hP'_path : G.IsPathFrom F'.center (G.multiVizingPathEnd κ st.χ F') P' := hP'_eq ▸ hP'_spec.1.1
  dsimp only
  set k := (st.pref F).length
  set e_new := P[k]'hnext
  set k' := (st.pref F').idxOf e'
  have hk'_lt_PF' : k' < (st.pref F').length := List.idxOf_lt_length_of_mem he'_in_PF'
  have hk'_lt_P' : k' < P'.length := by omega
  have he'_P' : P'[k']'hk'_lt_P' = e' := by
    have h1 := List.getElem_idxOf hk'_lt_PF'
    have h2 : (st.pref F')[k']'hk'_lt_PF' = P'[k']'hk'_lt_P' :=
      (List.getElem_of_eq hPF'_eq hk'_lt_PF').trans List.getElem_take
    exact h2.symm.trans h1
  -- Step 1: `F ≠ F'` (a simple path cannot contain two parallel edges).
  have hFF' : F ≠ F' := by
    intro heq; subst heq
    have h1 : e' ∈ P.take k := hPF_eq ▸ he'_in_PF'
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h1
    simp only [List.length_take, List.getElem_take] at hi hget
    have hiP : i < P.length := by omega
    have hpar_ik : G.ends (P[i]'hiP) = G.ends (P[k]'hnext) := by
      rw [hget]; exact he'_par
    have hik := hP_path.ends_inj hiP hnext hpar_ik
    omega
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hstepP := hwP.2 k hnext
  have hstepP' := hwP'.2 k' hk'_lt_P'
  have he'_mem : e' ∈ G.edges := he'_P' ▸ hstepP'.1
  have hx_in_enew : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends e_new := by
    rw [hstepP.2]; exact Sym2.mem_mk_left _ _
  have hx_in_e' : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends e' := he'_par ▸ hx_in_enew
  have hcol_ne : st.χ e_new ≠ st.χ e' := by
    intro hcol
    have h1 := hAltP k hnext
    have hcol' : st.χ e' = some (if k % 2 = 0 then c else F.prime) := hcol.symm.trans h1
    exact he'_ne (hχ.eq_of_mem_ends_color he'_mem hstepP.1 hx_in_e' hx_in_enew hcol' h1)
  -- Step 2: `k % 2 = 0` and `k' % 2 = 0`.
  have hk_even : k % 2 = 0 := by
    by_contra hk_odd
    have hcol_enew : st.χ e_new = some α := by
      have := hAltP k hnext; simp only [hk_odd, ↓reduceIte, hF_prime] at this; exact this
    have hk'_even : k' % 2 = 0 := by
      by_contra hk'_odd
      have hcol_e' : st.χ e' = some α := by
        rw [← he'_P']; have := hAltP' k' hk'_lt_P'
        simp only [hk'_odd, ↓reduceIte, hF'_prime] at this; exact this
      exact hcol_ne (hcol_enew.trans hcol_e'.symm)
    by_cases hk'0 : k' = 0
    · have hu' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
        cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hk'0] using hhP'
      have hu'_in : F'.center ∈ G.ends e_new := by
        rw [← he'_par, ← he'_P', hstepP'.2, hu']; exact Sym2.mem_mk_left _ _
      exact (EdgeGraph.mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 _ hstepP.1 hu'_in hcol_enew
    · have hkm1' : k' - 1 < P'.length := by omega
      have hstep_prev := hwP'.2 (k' - 1) hkm1'
      have hcol_prev : st.χ (P'[k' - 1]'hkm1') = some α := by
        have := hAltP' (k' - 1) hkm1'
        have hodd : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF'_prime] at this; exact this
      have hv_in_prev : vsP'[k']'(by rw [hwP'.1]; omega) ∈ G.ends (P'[k' - 1]'hkm1') := by
        rw [hstep_prev.2]
        have hidx : k' - 1 + 1 = k' := by omega
        simp only [hidx]; exact Sym2.mem_mk_right _ _
      have hv_in_P' : vsP'[k']'(by rw [hwP'.1]; omega) ∈ G.ends (P'[k']'hk'_lt_P') := by
        rw [hstepP'.2]; exact Sym2.mem_mk_left _ _
      have h1_ends : G.ends (P'[k']'hk'_lt_P') = G.ends e_new :=
        (congrArg G.ends he'_P').trans he'_par
      have hv_in_enew : vsP'[k']'(by rw [hwP'.1]; omega) ∈ G.ends e_new := h1_ends ▸ hv_in_P'
      have heq := hχ.eq_of_mem_ends_color hstep_prev.1 hstepP.1 hv_in_prev hv_in_enew
        hcol_prev hcol_enew
      have hpar_prev : G.ends (P'[k' - 1]'hkm1') = G.ends (P'[k']'hk'_lt_P') := by
        rw [heq, he'_P', he'_par]
      have := hP'_path.ends_inj hkm1' hk'_lt_P' hpar_prev
      omega
  have hk'_even : k' % 2 = 0 := by
    by_contra hk'_odd
    have hcol_e' : st.χ e' = some α := by
      rw [← he'_P']; have := hAltP' k' hk'_lt_P'
      simp only [hk'_odd, ↓reduceIte, hF'_prime] at this; exact this
    by_cases hk0 : k = 0
    · have hu : vsP[k]'(by rw [hwP.1]; omega) = F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa [hk0] using hhP
      have hu_in : F.center ∈ G.ends e' := by rw [← hu]; exact hx_in_e'
      exact (EdgeGraph.mem_miss.mp (hF_prime ▸ hF.prime_miss)).2 _ he'_mem hu_in hcol_e'
    · have hkm1 : k - 1 < P.length := by omega
      have hstep_prev := hwP.2 (k - 1) hkm1
      have hcol_prev : st.χ (P[k - 1]'hkm1) = some α := by
        have := hAltP (k - 1) hkm1
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at this; exact this
      have hv_in_prev : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends (P[k - 1]'hkm1) := by
        rw [hstep_prev.2]
        have hidx : k - 1 + 1 = k := by omega
        simp only [hidx]; exact Sym2.mem_mk_right _ _
      have heq := hχ.eq_of_mem_ends_color hstep_prev.1 he'_mem hv_in_prev hx_in_e'
        hcol_prev hcol_e'
      have hpar_prev : G.ends (P[k - 1]'hkm1) = G.ends (P[k]'hnext) := by
        rw [heq]; exact he'_par
      have := hP_path.ends_inj hkm1 hnext hpar_prev
      omega
  have hcc'_ne : c ≠ c' := by
    intro heq
    have h1 : st.χ e_new = some c := by
      have := hAltP k hnext; simp only [hk_even, ↓reduceIte] at this; exact this
    have h2 : st.χ e' = some c' := by
      rw [← he'_P']; have := hAltP' k' hk'_lt_P'; simp only [hk'_even, ↓reduceIte] at this; exact this
    exact hcol_ne (by rw [h1, h2, heq])
  -- Step 3: `0 < k` (hence `2 ≤ k`) via `centers_disjoint_prefs`.
  have hends_eq : s(vsP'[k']'(by rw [hwP'.1]; omega), vsP'[k' + 1]'(by rw [hwP'.1]; omega)) =
      s(vsP[k]'(by rw [hwP.1]; omega), vsP[k + 1]'(by rw [hwP.1]; omega)) := by
    rw [← hstepP'.2, he'_P', he'_par, hstepP.2]
  have hk_pos : 0 < k := by
    by_contra hk0
    have hk_eq0 : k = 0 := by omega
    have hx_u : vsP[k]'(by rw [hwP.1]; omega) = F.center := by
      cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa [hk_eq0] using hhP
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    have hvs'_eq : walkVerticesFrom G F'.center (st.pref F') =
        vsP'.take ((st.pref F').length + 1) := by
      conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
    rw [hvs'_eq] at hnc
    rw [Sym2.eq_iff] at hends_eq
    apply hnc
    rcases hends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact List.mem_iff_getElem.mpr ⟨k', by rw [List.length_take, hwP'.1]; omega,
        by rw [List.getElem_take, h1, hx_u]⟩
    · exact List.mem_iff_getElem.mpr ⟨k' + 1, by rw [List.length_take, hwP'.1]; omega,
        by rw [List.getElem_take, h2, hx_u]⟩
  have hk_ge2 : 2 ≤ k := by omega
  -- Helper: `P[k - 1] ∈ st.pref F` has color `α` and is incident to `vsP[k]`.
  have hkm1 : k - 1 < P.length := by omega
  have hstep_km1 := hwP.2 (k - 1) hkm1
  have hcol_km1 : st.χ (P[k - 1]'hkm1) = some α := by
    have := hAltP (k - 1) hkm1
    have hodd : (k - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte, hF_prime] at this; exact this
  have hx_in_km1 : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends (P[k - 1]'hkm1) := by
    rw [hstep_km1.2]; have hidx : k - 1 + 1 = k := by omega
    simp only [hidx]; exact Sym2.mem_mk_right _ _
  have hkm1_in_PF : P[k - 1]'hkm1 ∈ st.pref F := by
    rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨k - 1, by rw [List.length_take]; omega, by simp⟩
  -- Step 4: Opposite orientation (`vsP'[k'] = y`, `vsP'[k' + 1] = x`).
  have hvs'_ne_x : vsP'[k']'(by rw [hwP'.1]; omega) ≠ vsP[k]'(by rw [hwP.1]; omega) := by
    intro hsame
    by_cases hk'0 : k' = 0
    · have hu' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
        cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hk'0] using hhP'
      have hcu : F'.center = vsP[k]'(by rw [hwP.1]; omega) := hu'.symm.trans hsame
      have hu'_in : F'.center ∈ G.ends (P[k - 1]'hkm1) := by rw [hcu]; exact hx_in_km1
      exact (EdgeGraph.mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 _ hstep_km1.1 hu'_in hcol_km1
    · have hkm1' : k' - 1 < P'.length := by omega
      have hstep_km1' := hwP'.2 (k' - 1) hkm1'
      have hcol_km1' : st.χ (P'[k' - 1]'hkm1') = some α := by
        have := hAltP' (k' - 1) hkm1'
        have hodd : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF'_prime] at this; exact this
      have hx_in_km1' : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends (P'[k' - 1]'hkm1') := by
        rw [← hsame, hstep_km1'.2]; have hidx : k' - 1 + 1 = k' := by omega
        simp only [hidx]; exact Sym2.mem_mk_right _ _
      have heq := hχ.eq_of_mem_ends_color hstep_km1.1 hstep_km1'.1 hx_in_km1 hx_in_km1'
        hcol_km1 hcol_km1'
      have hmem2 : P'[k' - 1]'hkm1' ∈ st.pref F' := by
        rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨k' - 1, by rw [List.length_take]; omega, by simp⟩
      exact Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr hkm1_in_PF)
        (List.mem_toFinset.mpr (heq ▸ hmem2))
  have ⟨hvs'_y, hvs'_x⟩ :
      vsP'[k']'(by rw [hwP'.1]; omega) = vsP[k + 1]'(by rw [hwP.1]; omega) ∧
      vsP'[k' + 1]'(by rw [hwP'.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by
    rw [Sym2.eq_iff] at hends_eq
    rcases hends_eq with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact absurd h1 hvs'_ne_x
    · exact ⟨h1, h2⟩
  -- Step 5: `k' + 1 = (st.pref F').length`, hence `k' = k`!
  have hk'_last : k' + 1 = (st.pref F').length := by
    by_contra hlt
    have hk'1_lt_PF' : k' + 1 < (st.pref F').length := by omega
    have hk'1_lt_P' : k' + 1 < P'.length := by omega
    have hstep_next' := hwP'.2 (k' + 1) hk'1_lt_P'
    have hcol_next' : st.χ (P'[k' + 1]'hk'1_lt_P') = some α := by
      have := hAltP' (k' + 1) hk'1_lt_P'
      have hodd : (k' + 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, hF'_prime] at this; exact this
    have hx_in_next' : vsP[k]'(by rw [hwP.1]; omega) ∈ G.ends (P'[k' + 1]'hk'1_lt_P') := by
      rw [← hvs'_x, hstep_next'.2]; exact Sym2.mem_mk_left _ _
    have heq := hχ.eq_of_mem_ends_color hstep_km1.1 hstep_next'.1 hx_in_km1 hx_in_next'
      hcol_km1 hcol_next'
    have hmem2 : P'[k' + 1]'hk'1_lt_P' ∈ st.pref F' := by
      rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨k' + 1, by rw [List.length_take]; omega, by simp⟩
    exact Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr hkm1_in_PF)
      (List.mem_toFinset.mpr (heq ▸ hmem2))
  have hk'_eq_k : k' = k := by omega
  exact ⟨hFF', hk_even, hk'_even, hk_ge2, hk'_eq_k, hcc'_ne, ⟨hk'_lt_P', he'_P', hvs'_y, hvs'_x⟩⟩

/-- **New Case 2' of multigraph `Update-Path`** (`vizing-for-multi.tex:145`):
when `e' ∈ st.pref F'` is parallel to `e_new = P[k]` (`e' ≠ e_new`, `G.ends e' = G.ends e_new`),
uncoloring `e_new` and `e'`, running `G.multiVizing` on `F` and `F'`, coloring `e_new ← F.prime`,
and removing `F, F'`, `e_F, e_{F'}`, and `P_F ∪ P_{F'}`:
* preserves `MultiReduceInv`,
* colors 1 net new edge (`(G.uncolored χ₄).card + 1 = (G.uncolored st.χ).card`),
* increases `EdgeGraph.colorCount G · γ` by at most `if γ = F.prime then 1 else 0`, and
* bounds both `G.multiVizing` step counts by `2 * deg(u) + μ + |P_F| + 1` and
  `2 * deg(u') + μ + |P_{F'}| + 1`. -/
theorem multiUpdatePathCase2'_preserves [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {st : MultiReduceState V E}
    (hinv : MultiReduceInv G κ μ α st)
    {F F' : MultiVizingFan V E} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ)
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hPF_len : (st.pref F).length + 1 = st.L)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    {e' : E} (he'_in_PF' : e' ∈ st.pref F')
    (he'_ne : e' ≠ (G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)
    (he'_par : G.ends e' = G.ends ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext)) :
    let P := G.multiVizingPath κ st.χ F
    let PF := st.pref F
    let e_new := P[PF.length]'hnext
    let PF' := st.pref F'
    let χ₁ := Function.update (Function.update st.χ e_new none) e' none
    let r₁ := G.multiVizing κ χ₁ F
    let r₂ := G.multiVizing κ r₁.1 F'
    let χ₄ := Function.update r₂.1 e_new (some F.prime)
    let ℱ₁ := (st.ℱ.erase F).erase F'
    let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
    let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
    let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
    let st' : MultiReduceState V E := ⟨χ₄, U₁, ℱ₁, st.L, st.pref, S₁, rem₁⟩
    F ≠ F' ∧
    MultiReduceInv G κ μ α st' ∧
    (G.uncolored χ₄).card + 1 = (G.uncolored st.χ).card ∧
    (∀ γ, EdgeGraph.colorCount G χ₄ γ ≤
      EdgeGraph.colorCount G st.χ γ + if γ = F.prime then 1 else 0) ∧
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
  obtain ⟨hP_spec, hP_ne, _, _, hα_Icc⟩ := G.multiVizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, _, _, _⟩ := G.multiVizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  set c := G.multiVizingColor κ st.χ F; set c' := G.multiVizingColor κ st.χ F'
  set P := G.multiVizingPath κ st.χ F; set P' := G.multiVizingPath κ st.χ F'
  set PF := st.pref F; set PF' := st.pref F'
  set k := PF.length; set e_new := P[k]'hnext; set k' := PF'.idxOf e'
  obtain ⟨hFF', hk_even, hk'_even, hk_ge2, hk'_eq_k, hcc'_ne, ⟨hk'_lt_P', he'_P', hvs'_y, hvs'_x⟩⟩ :=
    multi_case2'_props hinv hFmem hF'mem rfl rfl hnext hPF_len hPF_min he'_in_PF' he'_ne he'_par
      hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime
  have hk_even' : k % 2 = 0 := hk_even
  have hk'_even' : k' % 2 = 0 := hk'_even
  have hk_ge2' : 2 ≤ k := hk_ge2
  have hk'_eq_k' : k' = k := hk'_eq_k
  have hk_pos : 0 < k := by omega
  have hk'_pos : 0 < k' := by omega
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he'_in_PF'
  have hdisj_PF := h75.pref_edge_disjoint hFmem hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  have hne_c'α : c' ≠ α := hF'_prime ▸ multiVizingColor_ne_prime hF' hF'_nt
  have hvs_eq : walkVerticesFrom G F.center PF = vsP.take (k + 1) := by
    conv_lhs => rw [hPF_eq]; exact walkVerticesFrom_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center PF' = vsP'.take (PF'.length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  have he_new_step := hwP.2 k hnext
  have he'_step := hwP'.2 k' hk'_lt_P'
  have he'_mem : e' ∈ G.edges := he'_P' ▸ he'_step.1
  let x := vsP[k]'(by rw [hwP.1]; omega)
  let y := vsP[k + 1]'(by rw [hwP.1]; omega)
  have hx_ne_y : x ≠ y := G.ne_of_ends_eq he_new_step.1 he_new_step.2
  have he_new_col : st.χ e_new = some c := by
    have := hAltP k hnext; simp only [hk_even', ↓reduceIte] at this; exact this
  have he'_col : st.χ e' = some c' := by
    rw [← he'_P']; have := hAltP' k' hk'_lt_P'; simp only [hk'_even', ↓reduceIte] at this; exact this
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
  have he_new_not_F : e_new ∉ F.leafEdges :=
    path_getElem_not_mem_multiLeafEdges hF hwP hhP hnodupP hk_pos hnext
  have he'_not_F : e' ∉ F.leafEdges := hPF'_disj_F e' he'_in_PF'
  have he'_not_F' : e' ∉ F'.leafEdges :=
    he'_P' ▸ path_getElem_not_mem_multiLeafEdges hF' hwP' hhP' hnodupP' hk'_pos hk'_lt_P'
  have he_new_not_F' : e_new ∉ F'.leafEdges := by
    intro hmem; rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l', hl', heq⟩ := hmem
    have hu'_mem : F'.center ∈ G.ends e' := by
      rw [he'_par, ← heq, (hF'.leaf_edges_mem l' hl').2]; exact Sym2.mem_mk_left _ _
    rw [← he'_P', he'_step.2, Sym2.mem_iff] at hu'_mem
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
  have he_new_not_Q : e_new ∉ P.take k := by
    intro hmem; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
    have hval : i = k := by simpa using congrArg Fin.val hfin
    omega
  have he_new_not_Q' : e_new ∉ P'.take k' := by
    intro hmem; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem hmem
    simp only [List.length_take, List.getElem_take] at hi heq
    have hiP' : i < P'.length := by omega
    have hpar_i : G.ends (P'[i]'hiP') = G.ends (P'[k']'hk'_lt_P') := by
      rw [heq, he'_P', he'_par]
    have hik' : i = k' := hP'_spec.1.1.ends_inj hiP' hk'_lt_P' hpar_i
    omega
  -- Define `χ₁`, `χ₂`, `χ₃`, `χ₄`.
  let χ₁ := Function.update (Function.update st.χ e_new none) e' none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := (hχ.update_none e_new).update_none e'
  have hχ₁_of_ne : ∀ {e : E}, e ≠ e_new → e ≠ e' → χ₁ e = st.χ e := fun h1 h2 => by
    simp only [χ₁, Function.update_of_ne h2, Function.update_of_ne h1]
  have hχ₁_enew : χ₁ e_new = none := by
    simp only [χ₁, Function.update_of_ne he'_ne.symm, Function.update_self]
  have hχ₁_e' : χ₁ e' = none := by simp only [χ₁, Function.update_self]
  have hmiss_χ_χ₁ : ∀ v d, d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₁ v := by
    intro v d hd; rw [EdgeGraph.mem_miss] at hd ⊢
    refine ⟨hd.1, fun e he hv hupd => ?_⟩
    by_cases h2 : e = e'
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e_new
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd; exact hd.2 e he hv hupd
  have hχ₁_Q : ∀ e ∈ P.take k, χ₁ e = st.χ e := fun e he =>
    hχ₁_of_ne (fun h => he_new_not_Q (h ▸ he))
      (fun h => Finset.disjoint_left.mp hdisj_PF
        (List.mem_toFinset.mpr (hPF_eq.symm ▸ he)) (List.mem_toFinset.mpr (h ▸ he'_in_PF')))
  have hχ₁_F : ∀ e ∈ F.leafEdges, χ₁ e = st.χ e := fun e heF =>
    hχ₁_of_ne (fun h => he_new_not_F (h ▸ heF)) (fun h => he'_not_F (h ▸ heF))
  have hmiss_u_eq : G.miss κ χ₁ F.center = G.miss κ st.χ F.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu => ?_
    have hu_not_enew : F.center ∉ G.ends e_new := by
      intro hmem
      have hv0 : vsP[0]'(by rw [hwP.1]; omega) = F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa using hhP
      rw [he_new_step.2, Sym2.mem_iff] at hmem
      have hinj := List.nodup_iff_injective_getElem.mp hnodupP
      rcases hmem with h | h
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨k, by rw [hwP.1]; omega⟩)
          (hv0.trans h)
        have hval : 0 = k := by simpa using congrArg Fin.val hfin
        omega
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP.1]; omega⟩) (a₂ := ⟨k + 1, by rw [hwP.1]; omega⟩)
          (hv0.trans h)
        have hval : 0 = k + 1 := by simpa using congrArg Fin.val hfin
        omega
    exact hχ₁_of_ne (fun h => hu_not_enew (h ▸ hu)) (fun h => hu_not_enew (he'_par ▸ h ▸ hu))
  have hmiss_c_x1 : c ∈ G.miss κ χ₁ x := by
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds he_new_step.1 he_new_col, fun e he hx hupd => ?_⟩
    by_cases h2 : e = e'
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e_new
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he he_new_step.1 hx
          (by rw [he_new_step.2]; exact Sym2.mem_mk_left _ _) hupd he_new_col)
  have hmiss_end_F : (if k % 2 = 0 then c else F.prime) ∈ G.miss κ χ₁ x := by
    simpa only [hk_even', ↓reduceIte] using hmiss_c_x1
  -- Apply both `multiVizingAt_case2_step` and `multiVizingAt_case1_step` on `F`.
  obtain ⟨hr1_eq, _, _, _, _, hextF, hstepsF, huncF, hagreeF, hmissF, hmissF_all, _⟩ :=
    multiVizingAt_case2_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
      hk_pos hnext hχ₁_Q hχ₁_F hmiss_u_eq
      (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_end_F
  obtain ⟨_, _, _, _, _, hα_x2_at, _, _, hccF⟩ :=
    multiVizingAt_case1_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
      hnext hk_even' hχ₁_enew hχ₁_Q (fun e he _ => hχ₁_F e he)
      (hmiss_χ_χ₁ _ _ hF.prime_miss) (fun _ => hmiss_u_eq)
      (fun l hl d hd => hmiss_χ_χ₁ _ _ (hF.leaf_colors_miss l hl hd)) hmiss_c_x1
  let χ₂ := (G.multiVizing κ χ₁ F).1
  have hχ₂_eq : χ₂ = (multiVizingAt G κ χ₁ F).1 := congrArg Prod.fst hr1_eq.symm
  have hχ₂_col : G.IsPartialColoring κ χ₂ := by rw [hχ₂_eq]; exact hextF.1
  have hχ₂_agree : ∀ e, e ∉ F.leafEdges → e ∉ P.take k → χ₂ e = χ₁ e := by
    rw [hχ₂_eq]; exact hagreeF
  have hχ₂_e' : χ₂ e' = none := by
    rw [hχ₂_agree e' he'_not_F (fun h => Finset.disjoint_left.mp hdisj_PF
      (List.mem_toFinset.mpr (show e' ∈ PF from hPF_eq.symm ▸ h))
      (List.mem_toFinset.mpr he'_in_PF')), hχ₁_e']
  have hχ₂_enew : χ₂ e_new = none := by rw [hχ₂_agree e_new he_new_not_F he_new_not_Q, hχ₁_enew]
  have hχ₂_Q' : ∀ e ∈ P'.take k', χ₂ e = st.χ e := by
    intro e he; have he_PF' := hQ'_sub_PF' e he
    rw [hχ₂_agree e (hPF'_disj_F e he_PF')
      (fun h => Finset.disjoint_left.mp hdisj_PF
        (List.mem_toFinset.mpr (show e ∈ PF from hPF_eq.symm ▸ h))
        (List.mem_toFinset.mpr he_PF'))]
    refine hχ₁_of_ne (fun h => he_new_not_Q' (h ▸ he)) ?_
    intro h; rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
    simp only [List.length_take, List.getElem_take] at hi heq
    have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
      (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k', hk'_lt_P'⟩) (heq.trans he'_P'.symm)
    have hval : i = k' := by simpa using congrArg Fin.val hfin
    omega
  have hχ₂_F' : ∀ e ∈ F'.leafEdges, χ₂ e = st.χ e := fun e heF' => by
    rw [hχ₂_agree e (fun h => hF_disj_F' e h heF')
      (fun h => hPF_disj_F' e (hPF_eq.symm ▸ h) heF')]
    exact hχ₁_of_ne (fun h => he_new_not_F' (h ▸ heF')) (fun h => he'_not_F' (h ▸ heF'))
  have hmiss_u'_eq : G.miss κ χ₂ F'.center = G.miss κ st.χ F'.center := by
    refine miss_eq_of_eq_on_incident fun e _ hu' => ?_
    rw [hχ₂_agree e
      (fun hmem => by
        rw [MultiVizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
        rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hu'
        rcases hu' with h | h
        · exact Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet) (by simp [h])
        · exact Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet)
            (by simp [h, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
      (fun hmem => by
        have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
        rw [hvs_eq] at hnc'
        exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hmem hu')]
    have hu'_not_e' : F'.center ∉ G.ends e' := by
      intro hmem
      have hv0' : vsP'[0]'(by rw [hwP'.1]; omega) = F'.center := by
        cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa using hhP'
      rw [← he'_P', he'_step.2, Sym2.mem_iff] at hmem
      have hinj := List.nodup_iff_injective_getElem.mp hnodupP'
      rcases hmem with h | h
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k', by rw [hwP'.1]; omega⟩)
          (hv0'.trans h)
        have hval : 0 = k' := by simpa using congrArg Fin.val hfin
        omega
      · have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k' + 1, by rw [hwP'.1]; omega⟩)
          (hv0'.trans h)
        have hval : 0 = k' + 1 := by simpa using congrArg Fin.val hfin
        omega
    exact hχ₁_of_ne (fun h => hu'_not_e' (he'_par.symm ▸ h ▸ hu')) (fun h => hu'_not_e' (h ▸ hu'))
  have hmiss_χ₂_disjF : ∀ v d, v ∉ F.vertexSet → d ∈ G.miss κ st.χ v → d ∈ G.miss κ χ₂ v := by
    intro v d hv hd; by_contra hnot
    rw [hχ₂_eq] at hnot
    rcases hmissF v d hd (hmiss_χ_χ₁ v d hd) hnot with
      ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact hv (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
    · exact hv (by simp)
  have hmiss_c'_y1 : c' ∈ G.miss κ χ₁ y := by
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds he'_mem he'_col, fun e he hy hupd => ?_⟩
    by_cases h2 : e = e'
    · subst h2; simp [χ₁] at hupd
    · by_cases h1 : e = e_new
      · subst h1; simp [χ₁, h2] at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h2 (hχ.eq_of_mem_ends_color he he'_mem hy
          (by rw [he'_par, he_new_step.2]; exact Sym2.mem_mk_right _ _) hupd he'_col)
  have hnot_miss_c'_y : c' ∉ G.miss κ st.χ y :=
    EdgeGraph.not_mem_miss_of_color he'_mem
      (by rw [he'_par, he_new_step.2]; exact Sym2.mem_mk_right _ _) he'_col
  have hmiss_c'_y2 : c' ∈ G.miss κ χ₂ (vsP'[k']'(by rw [hwP'.1]; omega)) := by
    rw [hvs'_y]; by_contra hnot
    rw [hχ₂_eq] at hnot
    rcases hmissF_all y c' hmiss_c'_y1 hnot with
      ⟨l, hl, hyv, hcl⟩ | ⟨_, hca⟩ | hyx
    · rw [hyv] at hnot_miss_c'_y; exact hnot_miss_c'_y (hF.leaf_colors_miss l hl hcl)
    · exact hne_c'α (hca.trans hF_prime)
    · exact hx_ne_y hyx.symm
  have hmiss_end_F' : (if k' % 2 = 0 then c' else F'.prime) ∈
      G.miss κ χ₂ (vsP'[k']'(by rw [hwP'.1]; omega)) := by
    simpa only [hk'_even', ↓reduceIte] using hmiss_c'_y2
  -- Apply both `multiVizingAt_case2_step` and `multiVizingAt_case1_step` on `F'`.
  obtain ⟨hr2_eq, _, _, _, _, hextF', hstepsF', huncF', hagreeF', hmissF', hmissF'_all, _⟩ :=
    multiVizingAt_case2_step hχ hχ₂_col hF' hF'_nt hP'_spec hwP' hhP' hnodupP' rfl
      hk'_pos hk'_lt_P' hχ₂_Q' hχ₂_F' hmiss_u'_eq
      (fun l hl d hd => hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF'
        (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
        (hF'.leaf_colors_miss l hl hd))
      hmiss_end_F'
  obtain ⟨_, _, _, _, _, hα_y3_at, _, _, hccF'⟩ :=
    multiVizingAt_case1_step hχ hχ₂_col hF' hF'_nt hP'_spec hwP' hhP' hnodupP' rfl
      hk'_lt_P' hk'_even' (by rw [he'_P']; exact hχ₂_e') hχ₂_Q' (fun e he _ => hχ₂_F' e he)
      (hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF' (by simp : F'.center ∈ F'.vertexSet))
        hF'.prime_miss)
      (fun _ => hmiss_u'_eq)
      (fun l hl d hd => hmiss_χ₂_disjF _ _ (Finset.disjoint_right.mp hvd_FF'
        (by simp [MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩))
        (hF'.leaf_colors_miss l hl hd))
      hmiss_c'_y2
  let χ₃ := (G.multiVizing κ χ₂ F').1
  have hχ₃_eq : χ₃ = (multiVizingAt G κ χ₂ F').1 := congrArg Prod.fst hr2_eq.symm
  have hχ₃_col : G.IsPartialColoring κ χ₃ := by rw [hχ₃_eq]; exact hextF'.1
  have hχ₃_agree : ∀ e, e ∉ F'.leafEdges → e ∉ P'.take k' → χ₃ e = χ₂ e := by
    rw [hχ₃_eq]; exact hagreeF'
  have hχ₃_enew : χ₃ e_new = none := by rw [hχ₃_agree e_new he_new_not_F' he_new_not_Q', hχ₂_enew]
  -- `F.prime = α` is missing at both `x` and `y` in `χ₃`!
  have hα_miss_x2 : F.prime ∈ G.miss κ χ₂ x := by rw [hχ₂_eq]; exact hα_x2_at
  have hα_miss_y3 : F.prime ∈ G.miss κ χ₃ y := by
    rw [hχ₃_eq, ← hprime_eq]
    have hy_eq : vsP'[k']'(by rw [hwP'.1]; omega) = y := hvs'_y
    rw [← hy_eq]; exact hα_y3_at
  have hα_miss_x3 : F.prime ∈ G.miss κ χ₃ x := by
    by_contra hnot; rw [hχ₃_eq] at hnot
    rcases hmissF'_all x F.prime hα_miss_x2 hnot with
      ⟨l, hl, _, hcl⟩ | ⟨hxu', _⟩ | hxy
    · exact prime_not_mem_leaf_colors' hF' hF'_nt hl (hprime_eq.symm ▸ hcl)
    · have hv0' : vsP'[0]'(by rw [hwP'.1]; omega) = F'.center := by
        cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa using hhP'
      have hinj := List.nodup_iff_injective_getElem.mp hnodupP'
      have hfin := hinj (a₁ := ⟨0, by rw [hwP'.1]; omega⟩) (a₂ := ⟨k' + 1, by rw [hwP'.1]; omega⟩)
        (hv0'.trans (hxu'.symm.trans hvs'_x.symm))
      have hval : 0 = k' + 1 := by simpa using congrArg Fin.val hfin
      omega
    · rw [hvs'_y] at hxy; exact hx_ne_y hxy
  -- Color `e_new` with `F.prime` (`χ₄`).
  let χ₄ := Function.update χ₃ e_new (some F.prime)
  have hχ₄_col : G.IsPartialColoring κ χ₄ :=
    hχ₃_col.update_some he_new_step.1 he_new_step.2 hα_miss_x3 hα_miss_y3
  -- Neither `x` nor `y` missed `F.prime` in `st.χ` (since `k ≥ 2` and `k' ≥ 2` are even)!
  have hα_not_miss_x : F.prime ∉ G.miss κ st.χ x := by
    have hkm1 : k - 1 < P.length := by omega
    have hstep_prev := hwP.2 (k - 1) hkm1
    have hcol_prev : st.χ (P[k - 1]'hkm1) = some F.prime := by
      have := hAltP (k - 1) hkm1; have hodd : (k - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte] at this; exact this
    have hx_in : x ∈ G.ends (P[k - 1]'hkm1) := by
      rw [hstep_prev.2]; have hidx : k - 1 + 1 = k := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    exact EdgeGraph.not_mem_miss_of_color hstep_prev.1 hx_in hcol_prev
  have hα_not_miss_y : F.prime ∉ G.miss κ st.χ y := by
    have hkm1' : k' - 1 < P'.length := by omega
    have hstep_prev := hwP'.2 (k' - 1) hkm1'
    have hcol_prev : st.χ (P'[k' - 1]'hkm1') = some F.prime := by
      have := hAltP' (k' - 1) hkm1'; have hodd : (k' - 1) % 2 ≠ 0 := by omega
      simp only [hodd, ↓reduceIte, hprime_eq] at this; exact this
    have hy_in : y ∈ G.ends (P'[k' - 1]'hkm1') := by
      have hy_eq : vsP'[k']'(by rw [hwP'.1]; omega) = y := hvs'_y
      rw [← hy_eq, hstep_prev.2]; have hidx : k' - 1 + 1 = k' := by omega
      simp only [hidx]; exact Sym2.mem_mk_right _ _
    exact EdgeGraph.not_mem_miss_of_color hstep_prev.1 hy_in hcol_prev
  -- Apply `twoMultiFan_cleanup_inv` to `χ₄`!
  have hmiss_rem : ∀ v d, d ∈ G.miss κ st.χ v → d ∉ G.miss κ χ₄ v →
      (∃ l ∈ F.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F.center ∧ d = F.prime) ∨
      (∃ l ∈ F'.leaves, v = l.vertex ∧ d ∈ l.colors) ∨ (v = F'.center ∧ d = F'.prime) := by
    intro v d hd hd4
    have hd3 : d ∉ G.miss κ χ₃ v := by
      intro hmem3; apply hd4; rw [EdgeGraph.mem_miss] at hmem3 ⊢
      refine ⟨hmem3.1, fun e he hv hupd => ?_⟩
      by_cases h1 : e = e_new
      · subst h1; simp only [χ₄, Function.update_self, Option.some.injEq] at hupd; subst hupd
        rw [he_new_step.2, Sym2.mem_iff] at hv
        rcases hv with rfl | rfl
        · exact hα_not_miss_x hd
        · exact hα_not_miss_y hd
      · simp only [χ₄, Function.update_of_ne h1] at hupd; exact hmem3.2 e he hv hupd
    by_cases hd2 : d ∈ G.miss κ χ₂ v
    · rw [hχ₃_eq] at hd3
      rcases hmissF' v d hd hd2 hd3 with h | h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rw [hχ₂_eq] at hd2
      rcases hmissF v d hd (hmiss_χ_χ₁ v d hd) hd2 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hedges_unch : ∀ e, e ∉ F.leafEdges → e ∉ F'.leafEdges → e ∉ PF →
      (∀ e'' ∈ PF', G.ends e ≠ G.ends e'') → χ₄ e = st.χ e := by
    intro e hF1 hF2 hP1 hP2_par
    have hP2 : e ∉ PF' := fun h => hP2_par e h rfl
    have hne_enew : e ≠ e_new := fun h => hP2_par e' he'_in_PF' (by rw [h, he'_par])
    have hne_e' : e ≠ e' := fun h => hP2 (h ▸ he'_in_PF')
    dsimp only [χ₄]
    rw [Function.update_of_ne hne_enew,
      hχ₃_agree e hF2 (fun h => hP2 (hQ'_sub_PF' e h)),
      hχ₂_agree e hF1 (fun h => hP1 (hPF_eq.symm ▸ h)),
      hχ₁_of_ne hne_enew hne_e']
  have hmemF_unc1 : F.firstEdge hF.nonempty ∈ G.uncolored χ₁ := by
    refine EdgeGraph.mem_uncolored.mpr ⟨by
      rw [F.firstEdge_eq_getElem hF.nonempty]
      exact (hF.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF.nonempty))).1, ?_⟩
    rw [F.firstEdge_eq_getElem hF.nonempty,
      hχ₁_F _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)]
    exact hF.first_uncolored
  have hunc2_eq : G.uncolored χ₂ = (G.uncolored χ₁).erase (F.firstEdge hF.nonempty) := by
    rw [hχ₂_eq]; exact uncolored_eq_erase_of_extends hextF huncF hmemF_unc1
  have hmemF'_unc2 : F'.firstEdge hF'.nonempty ∈ G.uncolored χ₂ := by
    refine EdgeGraph.mem_uncolored.mpr ⟨by
      rw [F'.firstEdge_eq_getElem hF'.nonempty]
      exact (hF'.leaf_edges_mem _ (List.getElem_mem (List.length_pos_iff.mpr hF'.nonempty))).1, ?_⟩
    rw [F'.firstEdge_eq_getElem hF'.nonempty,
      hχ₂_F' _ (by rw [MultiVizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩)]
    exact hF'.first_uncolored
  have hunc3_eq : G.uncolored χ₃ = (G.uncolored χ₂).erase (F'.firstEdge hF'.nonempty) := by
    rw [hχ₃_eq]; exact uncolored_eq_erase_of_extends hextF' huncF' hmemF'_unc2
  have hunc_only : ∀ e ∈ G.uncolored st.χ, χ₄ e ≠ none →
      e = F.firstEdge hF.nonempty ∨ e = F'.firstEdge hF'.nonempty := by
    intro e he hne
    have h1 := EdgeGraph.mem_uncolored.mp he
    have hne_enew : e ≠ e_new := fun h => by rw [h, he_new_col] at h1; simp at h1
    have hne_e' : e ≠ e' := fun h => by rw [h, he'_col] at h1; simp at h1
    have hne3 : χ₃ e ≠ none := by simpa only [χ₄, Function.update_of_ne hne_enew] using hne
    have he_unc1 : e ∈ G.uncolored χ₁ := EdgeGraph.mem_uncolored.mpr ⟨h1.1, by
      rw [hχ₁_of_ne hne_enew hne_e']; exact h1.2⟩
    have hnot3 : e ∉ G.uncolored χ₃ := fun h => hne3 (EdgeGraph.mem_uncolored.mp h).2
    rw [hunc3_eq, hunc2_eq] at hnot3
    by_contra hboth; push Not at hboth
    exact hnot3 (Finset.mem_erase.mpr ⟨hboth.2, Finset.mem_erase.mpr ⟨hboth.1, he_unc1⟩⟩)
  have hclean := twoMultiFan_cleanup_inv hinv hFmem hF'mem hFF' hχ₄_col hunc_only hmiss_rem hedges_unch
  -- Uncolored-edge count and `EdgeGraph.colorCount`
  have hcard_unc : (G.uncolored χ₄).card + 1 = (G.uncolored st.χ).card := by
    have h1 : G.uncolored (Function.update st.χ e_new none) = insert e_new (G.uncolored st.χ) := by
      ext e; simp only [EdgeGraph.mem_uncolored, Finset.mem_insert]
      by_cases h : e = e_new
      · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨he_new_step.1, by simp⟩⟩
      · simp [h]
    have h2 : G.uncolored χ₁ = insert e' (G.uncolored (Function.update st.χ e_new none)) := by
      ext e; simp only [EdgeGraph.mem_uncolored, Finset.mem_insert]
      by_cases h : e = e'
      · subst h; exact ⟨fun _ => Or.inl rfl, fun _ => ⟨he'_mem, by simp [χ₁]⟩⟩
      · simp [χ₁, h]
    have hnot1 : e_new ∉ G.uncolored st.χ := by
      rw [EdgeGraph.mem_uncolored]; intro h; rw [he_new_col] at h; simp at h
    have hnot2 : e' ∉ G.uncolored (Function.update st.χ e_new none) := by
      rw [h1, Finset.mem_insert, not_or]; refine ⟨he'_ne, ?_⟩
      rw [EdgeGraph.mem_uncolored]; intro h; rw [he'_col] at h; simp at h
    have hc1 : (G.uncolored χ₁).card = (G.uncolored st.χ).card + 2 := by
      rw [h2, Finset.card_insert_of_notMem hnot2, h1, Finset.card_insert_of_notMem hnot1]
    have hsf : (G.uncolored χ₂).card + 1 = (G.uncolored χ₁).card := by rw [hχ₂_eq]; exact huncF
    have hsf' : (G.uncolored χ₃).card + 1 = (G.uncolored χ₂).card := by rw [hχ₃_eq]; exact huncF'
    have hsf4 : (G.uncolored χ₄).card + 1 = (G.uncolored χ₃).card :=
      EdgeGraph.update_some_card_uncolored he_new_step.1 hχ₃_enew F.prime
    omega
  have hcc : ∀ γ, EdgeGraph.colorCount G χ₄ γ ≤
      EdgeGraph.colorCount G st.χ γ + if γ = F.prime then 1 else 0 := by
    intro γ
    have h1 := colorCount_update_none_exact he_new_step.1 he_new_col γ
    have h2 : Function.update st.χ e_new none e' = some c' := by
      rw [Function.update_of_ne he'_ne, he'_col]
    have h3 : EdgeGraph.colorCount G χ₁ γ + (if γ = c' then 1 else 0) =
        EdgeGraph.colorCount G (Function.update st.χ e_new none) γ :=
      colorCount_update_none_exact he'_mem h2 γ
    have h4 : EdgeGraph.colorCount G χ₂ γ ≤
        EdgeGraph.colorCount G χ₁ γ + if γ = c then 1 else 0 := by rw [hχ₂_eq]; exact hccF γ
    have h5 : EdgeGraph.colorCount G χ₃ γ ≤
        EdgeGraph.colorCount G χ₂ γ + if γ = c' then 1 else 0 := by rw [hχ₃_eq]; exact hccF' γ
    have h6 : EdgeGraph.colorCount G χ₄ γ ≤
        EdgeGraph.colorCount G χ₃ γ + if γ = F.prime then 1 else 0 :=
      colorCount_update_some G χ₃ e_new F.prime γ
    have h3_le : EdgeGraph.colorCount G χ₃ γ ≤ EdgeGraph.colorCount G st.χ γ :=
      calc EdgeGraph.colorCount G χ₃ γ
          ≤ EdgeGraph.colorCount G χ₂ γ + (if γ = c' then 1 else 0) := h5
        _ ≤ (EdgeGraph.colorCount G χ₁ γ + (if γ = c then 1 else 0)) +
              (if γ = c' then 1 else 0) := Nat.add_le_add_right h4 _
        _ = (EdgeGraph.colorCount G χ₁ γ + (if γ = c' then 1 else 0)) +
              (if γ = c then 1 else 0) := Nat.add_right_comm _ _ _
        _ = EdgeGraph.colorCount G (Function.update st.χ e_new none) γ +
              (if γ = c then 1 else 0) := by rw [h3]
        _ = EdgeGraph.colorCount G st.χ γ := h1
    omega
  -- Final assembly
  dsimp only
  refine ⟨hFF', ⟨hχ₄_col, ?_, hclean.2.1, fun F'' hF'' => (hclean.2.2.2.2 F'' hF'').2.1, ?_, ?_⟩,
    hcard_unc, hcc,
    by rw [← hr1_eq]; exact hstepsF,
    by rw [← hr2_eq]
       exact le_trans hstepsF'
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
