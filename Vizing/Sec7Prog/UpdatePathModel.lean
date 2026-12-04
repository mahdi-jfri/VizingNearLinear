module

public import Vizing.Sec7Prog.VizingAtProg
public import Vizing.ConstructUFans.ReduceTime

/-!
# Pure Model Bridges for Section 7.2 (`Vizing/Sec7Prog/UpdatePathModel.lean`)

Provides `[Fintype V]`-free combinatorial bridges between `Vizing/ConstructUFans/` and the
Word-RAM programs in `UpdatePathCasesProg.lean`, `UpdatePathProg.lean`, and `ReduceProg.lean`:

* `findComponent_eq_of_isFindComponentResult`: uniqueness of `EdgeGraph.findComponent` under
  `G.IsSeparable`.
* `nextEdge_spec_of_vizingPath`: exact characterization of `P[k]` vs maximality (`k = P.length`)
  via the unique incident edge of color `if k % 2 = 0 then F.lastColor else F.prime` at
  `x = pathEnd G F.center (P.take k)`.
* `vizingAtFan_isVizingFan_of_agree`, `case1_setup_valid`, `case2_setup_valid`: preconditions for
  `vizingAtFanProg`, `colOtherEnd`, `uColSet`, and `uInsertFan` in Cases 1 and 2 of `Update-Path`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open Vizing

/-! ### Uniqueness of `EdgeGraph.findComponent` under separability -/

theorem findComponent_eq_of_isFindComponentResult {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {y c : ℕ} {r : Option (UComponent ℕ ℕ)}
    (hsep : G.IsSeparable κ χ U)
    (hres : EdgeGraph.IsFindComponentResult U y c r) :
    EdgeGraph.findComponent U y c = r := by
  cases r with
  | none =>
    by_contra hne
    obtain ⟨g, hg⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨hgU, hgc⟩ := (EdgeGraph.findComponent_spec U y c).1 g hg
    exact hres.2 rfl g hgU hgc
  | some g =>
    obtain ⟨hgU, hgc⟩ := hres.1 g rfl
    exact (EdgeGraph.findComponent_spec U y c).eq_some_of_mem hsep hgU hgc

/-! ### Next edge vs maximality along a `Vizing-Path` prefix -/

/-- At vertex `x = pathEnd G F.center PF` where `PF = (G.vizingPath κ χ F).take k` (`k ≤ P.length`),
let `col = if k % 2 = 0 then F.lastColor else F.prime`. Then:
1. `1 ≤ col ∧ col ≤ κ`,
2. If no edge incident to `x` has color `col`, then `k = P.length` (so `PF = P`),
3. If `e` is an edge incident to `x` with color `col`, then `k < P.length` and `P[k] = e`. -/
theorem nextEdge_spec_of_vizingPath {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : VizingFan ℕ ℕ}
    (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {PF : List ℕ} (hle : PF.length ≤ (G.vizingPath κ χ F).length)
    (heq : PF = (G.vizingPath κ χ F).take PF.length) :
    let P := G.vizingPath κ χ F
    let x := pathEnd G F.center PF
    let col := if PF.length % 2 = 0 then F.lastColor else F.prime
    (1 ≤ col ∧ col ≤ κ) ∧
    ((∀ e ∈ G.edges, x ∈ G.ends e → χ e ≠ some col) → PF.length = P.length) ∧
    (∀ e ∈ G.edges, x ∈ G.ends e → χ e = some col →
      ∃ hlt : PF.length < P.length, P[PF.length]'hlt = e) := by
  obtain ⟨hP_spec, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF hnt
  obtain ⟨vsP, hwP, hhP, hlastP, _⟩ := hP_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  set P := G.vizingPath κ χ F
  set k := PF.length
  set x := pathEnd G F.center PF
  set col := if k % 2 = 0 then F.lastColor else F.prime
  have hx_eq : x = vsP[k]'(by rw [hwP.1]; omega) := by
    change pathEnd G F.center PF = _
    conv_lhs => rw [heq]; exact pathEnd_take hwP hhP hle
  have hcol_bounds : 1 ≤ col ∧ col ≤ κ := by
    dsimp only [col]
    split_ifs
    · have := EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem
        (by have := List.length_pos_iff.mpr hF.nonempty; omega : F.leaves.length - 1 < F.leaves.length)))
      rw [F.lastColor_eq_getElem hF.nonempty]; exact this.1
    · exact (EdgeGraph.mem_miss.mp hF.prime_miss).1
  refine ⟨hcol_bounds, ?_, ?_⟩
  · intro hnone
    by_contra hne
    have hlt : k < P.length := by omega
    have hstep := hwP.2 k hlt
    have hck := hAltP k hlt
    exact hnone P[k] hstep.1 (by rw [hx_eq, hstep.2]; exact Sym2.mem_mk_left _ _) hck
  · intro e he hx hce
    by_cases hlt : k < P.length
    · refine ⟨hlt, ?_⟩
      have hstep := hwP.2 k hlt
      have hck := hAltP k hlt
      exact hχ.eq_of_mem_ends_color hstep.1 he
        (by rw [hx_eq, hstep.2]; exact Sym2.mem_mk_left _ _) hx hck hce
    · exfalso
      have hk_eq : k = P.length := by omega
      have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
      have hmax : F.prime ∈ G.miss κ χ (G.vizingPathEnd κ χ F) ∨
          F.lastColor ∈ G.miss κ χ (G.vizingPathEnd κ χ F) := (hP_spec.2.2 hP_ne).2
      have hy_eq : x = G.vizingPathEnd κ χ F := by
        rw [hx_eq]
        have hlen_vs : vsP.length = P.length + 1 := hwP.1
        have hget : vsP[k]'(by omega) = vsP[vsP.length - 1]'(by omega) := by congr 1; omega
        rw [hget]
        have hgl : vsP.getLast? = vsP[vsP.length - 1]? := List.getLast?_eq_getElem?
        rw [List.getElem?_eq_getElem (by omega)] at hgl
        exact Option.some.inj (hgl.symm.trans hlastP)
      have hlast_step := hwP.2 (P.length - 1) (by omega)
      have hlast_col := hAltP (P.length - 1) (by omega)
      have hmiss_or : F.prime ∈ G.miss κ χ x ∨ F.lastColor ∈ G.miss κ χ x := by
        rw [hy_eq]; exact hmax
      have hx_in_last : x ∈ G.ends P[P.length - 1] := by
        have h2 := hlast_step.2
        have hidx : P.length - 1 + 1 = k := by omega
        simp only [hidx] at h2
        rw [hx_eq, h2]; exact Sym2.mem_mk_right _ _
      by_cases hk_even : k % 2 = 0
      · have hodd : (P.length - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte] at hlast_col
        simp only [col, hk_even, ↓reduceIte] at hce
        rcases hmiss_or with hαm | hcm
        · exact (EdgeGraph.mem_miss.mp hαm).2 _ hlast_step.1 hx_in_last hlast_col
        · exact (EdgeGraph.mem_miss.mp hcm).2 _ he hx hce
      · have heven : (P.length - 1) % 2 = 0 := by omega
        simp only [heven, ↓reduceIte] at hlast_col
        simp only [col, hk_even, ↓reduceIte] at hce
        rcases hmiss_or with hαm | hcm
        · exact (EdgeGraph.mem_miss.mp hαm).2 _ he hx hce
        · exact (EdgeGraph.mem_miss.mp hcm).2 _ hlast_step.1 hx_in_last hlast_col

/-! ### `vizingAtFan` validity lemma for Cases 1 and 2 -/

/-- If `F` is a non-trivial Vizing fan under `χ`, and `χ₁` is a proper coloring that agrees with
`χ` on `F.leafEdges` except possibly uncoloring `F.leaves[repeatIndex F + 1].edge` (in which case
`F.lastColor` becomes missing at `F.center`), while preserving the missing colors at `F.center` and
all leaves of `F`, then `vizingAtFan χ₁ F` is a valid Vizing fan under `χ₁`. -/
theorem vizingAtFan_isVizingFan_of_agree {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ χ₁ : ℕ → Option ℕ} (hχ : G.IsPartialColoring κ χ) (hχ₁ : G.IsPartialColoring κ χ₁)
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    (hF_agree : ∀ e ∈ F.leafEdges,
      e ≠ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge →
      χ₁ e = χ e)
    (hF_j1 : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge = none ∨
      χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge =
        χ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge)
    (hmiss_c : F.prime ∈ G.miss κ χ₁ F.center)
    (hmiss_l : ∀ l ∈ F.leaves, l.color ∈ G.miss κ χ₁ l.vertex)
    (hmiss_j1 : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'(EdgeGraph.repeatIndex_spec hχ hF hnt).1).edge = none →
      F.lastColor ∈ G.miss κ χ₁ F.center) :
    G.IsVizingFan κ χ₁ (vizingAtFan χ₁ F) := by
  obtain ⟨hj1, _⟩ := EdgeGraph.repeatIndex_spec hχ hF hnt
  dsimp only [vizingAtFan]
  simp only [hj1, ↓reduceDIte]
  by_cases hnone : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge = none
  · simp only [hnone, ↓reduceIte]
    have hagree_pref : ∀ r (hr : r ≤ EdgeGraph.repeatIndex F),
        χ₁ (F.leaves[r]'(by omega)).edge = χ (F.leaves[r]'(by omega)).edge := by
      intro r hr
      refine hF_agree _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩) ?_
      intro heq
      have hinj := List.nodup_iff_injective_getElem.mp hF.leafEdges_nodup
      have hfin := hinj (a₁ := ⟨r, by simpa [VizingFan.leafEdges] using (by omega : r < F.leaves.length)⟩)
        (a₂ := ⟨EdgeGraph.repeatIndex F + 1, by simpa [VizingFan.leafEdges] using hj1⟩)
        (by simpa [VizingFan.leafEdges] using heq)
      have hval : r = EdgeGraph.repeatIndex F + 1 := by simpa using congrArg Fin.val hfin
      omega
    exact (vizingAt_spec_truncZero hχ hχ₁ hF hnt hnone hagree_pref hmiss_l hmiss_c (hmiss_j1 hnone)).1
  · simp only [hnone, ↓reduceIte]
    have hj1_eq : χ₁ (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge =
        χ (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge :=
      hF_j1.resolve_left hnone
    have hall_agree : ∀ e ∈ F.leafEdges, χ₁ e = χ e := by
      intro e he
      by_cases heq : e = (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge
      · rw [heq, hj1_eq]
      · exact hF_agree e he heq
    exact isVizingFan_of_agree_on_vertices hF hall_agree hmiss_c hmiss_l (fun h => absurd h hnt)

/-! ### Case 1 & Case 2 Word-RAM setup lemmas -/

private theorem case1_indices_odd {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {st : ReduceState ℕ ℕ} (hinv : ReduceInv G κ α st)
    {F F' : VizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.vizingPath κ st.χ F).length)
    (he_in_PF' : (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hsame : (walkVerticesFrom G F'.center (st.pref F'))[(st.pref F').idxOf
      ((G.vizingPath κ st.χ F)[(st.pref F).length]'hnext)]? =
      some (pathEnd G F.center (st.pref F))) :
    (st.pref F).length % 2 = 1 ∧
      ((st.pref F').idxOf ((G.vizingPath κ st.χ F)[(st.pref F).length]'hnext)) % 2 = 1 := by
  have hχ := hinv.isPartial; have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1; have hF_nt := hinv.nonTrivial F hFmem
  have hF' := (h75.uAvoiding F' hF'mem).1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hF'_prime : F'.prime = α := hFeF'.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).2
  obtain ⟨hP_spec, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint F hFmem F' hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hF_nt
  obtain ⟨hj1', hcj'⟩ := EdgeGraph.repeatIndex_spec hχ hF' hF'_nt
  have hne_cα : F.lastColor ≠ α := hF_prime ▸ (hcj ▸ hF.init_color_ne_prime hj1)
  have hne_c'α : F'.lastColor ≠ α := hF'_prime ▸ (hcj' ▸ hF'.init_color_ne_prime hj1')
  set P := G.vizingPath κ st.χ F; set P' := G.vizingPath κ st.χ F'
  set PF := st.pref F; set PF' := st.pref F'
  set k := PF.length; set e_new := P[k]'hnext; set k' := PF'.idxOf e_new
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he_in_PF'
  have hk'_lt_P' : k' < P'.length := by omega
  have he_new_P' : P'[k']'hk'_lt_P' = e_new :=
    ((List.getElem_of_eq hPF'_eq hk'_lt_PF').trans List.getElem_take).symm.trans (List.getElem_idxOf hk'_lt_PF')
  have hx_eq : pathEnd G F.center PF = vsP[k]'(by rw [hwP.1]; omega) := by
    conv_lhs => rw [hPF_eq]; exact pathEnd_take hwP hhP hPF_le
  have hvs'_eq : walkVerticesFrom G F'.center PF' = vsP'.take (PF'.length + 1) := by
    conv_lhs => rw [hPF'_eq]; exact walkVerticesFrom_take hwP' hhP' hPF'_le
  have hvs'_k' : vsP'[k']'(by rw [hwP'.1]; omega) = vsP[k]'(by rw [hwP.1]; omega) := by
    rw [hvs'_eq, hx_eq] at hsame
    have hlen : k' < (vsP'.take (PF'.length + 1)).length := by rw [List.length_take, hwP'.1]; omega
    rw [List.getElem?_eq_getElem hlen, List.getElem_take] at hsame
    exact Option.some.inj hsame
  have hcol_P : st.χ e_new = some (if k % 2 = 0 then F.lastColor else α) := by
    have := hAltP k hnext; rwa [hF_prime] at this
  have hcol_P' : st.χ e_new = some (if k' % 2 = 0 then F'.lastColor else α) := by
    have := hAltP' k' hk'_lt_P'; rwa [he_new_P', hF'_prime] at this
  have hk_odd : k % 2 = 1 := by
    by_contra hnot
    have hk_even : k % 2 = 0 := by omega
    simp only [hk_even, ↓reduceIte] at hcol_P
    have hk'_even : k' % 2 = 0 := by
      by_contra hnot'; simp only [hnot', ↓reduceIte] at hcol_P'
      rw [hcol_P] at hcol_P'; exact hne_cα (Option.some.inj hcol_P')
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
        have h2 := hstep'.2; have hidx : k' - 1 + 1 = k' := by omega
        simp only [hidx] at h2
        exact (EdgeGraph.mem_miss.mp (hF_prime ▸ hF.prime_miss)).2 _ hstep'.1
          (by rw [← hx_u, ← hvs'_k', h2]; exact Sym2.mem_mk_right _ _) hcol'
    · by_cases hk'0 : k' = 0
      · have hx_u' : vsP'[k']'(by rw [hwP'.1]; omega) = F'.center := by
          cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hk'0] using hhP'
        have hstep := hwP.2 (k - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        have h2 := hstep.2; have hidx : k - 1 + 1 = k := by omega
        simp only [hidx] at h2
        exact (EdgeGraph.mem_miss.mp (hF'_prime ▸ hF'.prime_miss)).2 _ hstep.1
          (by rw [← hx_u', hvs'_k', h2]; exact Sym2.mem_mk_right _ _) hcol
      · have hstep := hwP.2 (k - 1) (by omega); have hstep' := hwP'.2 (k' - 1) (by omega)
        have hcol := hAltP (k - 1) (by omega); have hcol' := hAltP' (k' - 1) (by omega)
        have hodd : (k - 1) % 2 ≠ 0 := by omega
        have hodd' : (k' - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte, hF_prime] at hcol
        simp only [hodd', ↓reduceIte, hF'_prime] at hcol'
        have h2 := hstep.2
        have hidx : k - 1 + 1 = k := by omega
        simp only [hidx] at h2
        have h2' := hstep'.2
        have hidx' : k' - 1 + 1 = k' := by omega
        simp only [hidx'] at h2'
        have heq_e := hχ.eq_of_mem_ends_color hstep.1 hstep'.1
          (by rw [h2]; exact Sym2.mem_mk_right _ _)
          (by rw [← hvs'_k', h2']; exact Sym2.mem_mk_right _ _) hcol hcol'
        have hm1 : P[k - 1]'(by omega) ∈ PF := by
          rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨k - 1, by simp; omega, by simp⟩
        have hm2 : P'[k' - 1]'(by omega) ∈ PF' := by
          rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨k' - 1, by simp; omega, by simp⟩
        exact Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr hm1)
          (List.mem_toFinset.mpr (heq_e ▸ hm2))
  have hk'_odd : k' % 2 = 1 := by
    by_contra hnot'
    have hk'_even : k' % 2 = 0 := by omega
    have hk_n0 : k % 2 ≠ 0 := by omega
    simp only [hk_n0, ↓reduceIte] at hcol_P; simp only [hk'_even, ↓reduceIte] at hcol_P'
    rw [hcol_P] at hcol_P'; exact hne_c'α (Option.some.inj hcol_P').symm
  exact ⟨hk_odd, hk'_odd⟩

/-- All Word-RAM preconditions needed by `updatePathCase1Prog` for the same-orientation branch
of `Update-Path`. -/
theorem case1_setup_valid {G : EdgeGraph ℕ ℕ} (hsimp : G.IsSimple) {κ α : ℕ}
    {st : ReduceState ℕ ℕ} (hinv : ReduceInv G κ α st)
    {F F' : VizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.vizingPath κ st.χ F).length)
    (he_in_PF' : (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hsame : (walkVerticesFrom G F'.center (st.pref F'))[(st.pref F').idxOf
      ((G.vizingPath κ st.χ F)[(st.pref F).length]'hnext)]? =
      some (pathEnd G F.center (st.pref F))) :
    let P := G.vizingPath κ st.χ F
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
    let χ₂ := (vizingAt G κ χ₁ F).1
    let χ₃ := (vizingAt G κ χ₂ F').1
    let U₁ := eraseFanUEdge (eraseFanUEdge st.U F) F'
    let f : UFan ℕ ℕ := ⟨x, z, z', e₁, e₂, β, F.prime⟩
    PF.getLast? = some e₁ ∧
    (0 < k' ∧ k' < PF'.length ∧ ∀ hk' : k' - 1 < PF'.length, PF'[k' - 1]'hk' = e₂) ∧
    (e₁ ∈ G.edges ∧ G.ends e₁ = s(x, z)) ∧
    (e₂ ∈ G.edges ∧ G.ends e₂ = s(x, z')) ∧
    (1 ≤ β ∧ β ≤ κ ∧ 1 ≤ F.prime ∧ F.prime ≤ κ) ∧
    G.IsVizingFan κ χ₁ (vizingAtFan χ₁ F) ∧
    G.IsVizingFan κ χ₂ (vizingAtFan χ₂ F') ∧
    G.IsSeparable κ χ₃ U₁ ∧
    EdgeGraph.IsInsertResult G κ χ₃ U₁ (.fan f) (some (insert (.fan f) U₁)) := by
  have hχ := hinv.isPartial; have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem; have hF' := hFA'.1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨hP_spec, hP_ne, hP0⟩ := EdgeGraph.vizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, hP'0⟩ := EdgeGraph.vizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, hnodupP'⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hdisj_PF := h75.pref_edge_disjoint F hFmem F' hF'mem hFF'
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  obtain ⟨hj1, hcj⟩ := EdgeGraph.repeatIndex_spec hχ hF hF_nt
  obtain ⟨hj1', hcj'⟩ := EdgeGraph.repeatIndex_spec hχ hF' hF'_nt
  obtain ⟨hk_odd, hk'_odd⟩ := case1_indices_odd hinv hFmem hF'mem hFF' hnext he_in_PF' hsame
  set P := G.vizingPath κ st.χ F; set P' := G.vizingPath κ st.χ F'
  set PF := st.pref F; set PF' := st.pref F'
  set k := PF.length; set e_new := P[k]'hnext; set k' := PF'.idxOf e_new
  have hk'_lt_PF' : k' < PF'.length := List.idxOf_lt_length_of_mem he_in_PF'
  have hk'_lt_P' : k' < P'.length := by omega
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
  set m := k - 1; set m' := k' - 1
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
  have he₁_step := hwP.2 m hm_lt; have he₂_step := hwP'.2 m' hm'_lt
  have he₁_col : st.χ (P[m]'hm_lt) = some F.lastColor := by
    have := hAltP m hm_lt
    have hev : m % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at this
    exact this
  have he₂_col : st.χ (P'[m']'hm'_lt) = some F'.lastColor := by
    have := hAltP' m' hm'_lt
    have hev : m' % 2 = 0 := by omega
    simp only [hev, ↓reduceIte] at this
    exact this
  have he₁_in_PF : P[m]'hm_lt ∈ PF := by
    rw [hPF_eq]; exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, by simp⟩
  have he₂_in_PF' : P'[m']'hm'_lt ∈ PF' := by
    rw [hPF'_eq]; exact List.mem_iff_getElem.mpr ⟨m', by rw [List.length_take]; omega, by simp⟩
  have he₁_ne_e₂ : P[m]'hm_lt ≠ P'[m']'hm'_lt := fun h =>
    Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr he₁_in_PF) (List.mem_toFinset.mpr (h ▸ he₂_in_PF'))
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hPF'_disj_F : ∀ e ∈ PF', e ∉ F.leafEdges := by
    intro e hePF' hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    rw [hvs'_eq] at hnc; rw [hPF'_eq] at hePF'
    exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc hePF'
      (by rw [(hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' : ∀ e ∈ F.leafEdges, e ∉ F'.leafEdges := by
    intro e h1 h2; rw [VizingFan.leafEdges, List.mem_map] at h1 h2
    obtain ⟨l, hl, rfl⟩ := h1; obtain ⟨l', hl', heq⟩ := h2
    have hm1 := (hF.leaf_edges_mem l hl).2; have hm2 := (hF'.leaf_edges_mem l' hl').2; rw [heq] at hm2
    have hc_mem : F.center ∈ s(F'.center, l'.vertex) := by rw [← hm2, hm1]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hc_mem
    rcases hc_mem with hc | hc
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) (by simp [hc])
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet)
        (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
  let χ₁ := Function.update (Function.update st.χ (PF.getD m e_new) none) (PF'.getD m' e_new) none
  have hχ₁_eq : χ₁ = Function.update (Function.update st.χ (P[m]'hm_lt) none) (P'[m']'hm'_lt) none := by
    simp only [χ₁, he₁_eq, he₂_eq]
  have hχ₁_col : G.IsPartialColoring κ χ₁ := (hχ.update_none _).update_none _
  have hχ₁_e₁ : χ₁ (P[m]'hm_lt) = none := by
    rw [hχ₁_eq, Function.update_of_ne he₁_ne_e₂, Function.update_self]
  have hχ₁_e₂ : χ₁ (P'[m']'hm'_lt) = none := by
    rw [hχ₁_eq, Function.update_self]
  have hχ₁_of_ne : ∀ {e}, e ≠ P[m]'hm_lt → e ≠ P'[m']'hm'_lt → χ₁ e = st.χ e := fun h1 h2 => by
    rw [hχ₁_eq, Function.update_of_ne h2, Function.update_of_ne h1]
  have hmiss_χ_χ₁ : ∀ v c, c ∈ G.miss κ st.χ v → c ∈ G.miss κ χ₁ v := by
    intro v c hc; rw [EdgeGraph.mem_miss] at hc ⊢
    refine ⟨hc.1, fun e he hv hupd => ?_⟩
    by_cases h2 : e = P'[m']'hm'_lt
    · rw [h2, hχ₁_e₂] at hupd; simp at hupd
    · by_cases h1 : e = P[m]'hm_lt
      · rw [h1, hχ₁_e₁] at hupd; simp at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd; exact hc.2 e he hv hupd
  have hPm_not_F_of_pos : 0 < m → P[m]'hm_lt ∉ F.leafEdges := by
    intro hmpos hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, heq⟩ := hmem; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    cases r with
    | zero => rw [← heq, hF.first_uncolored] at he₁_col; simp at he₁_col
    | succ s =>
      rw [← heq, hF.chain_color s hr] at he₁_col
      have hsj := hF.init_color_inj hχ hr hj1 ((Option.some.inj he₁_col).trans hcj.symm)
      subst hsj
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨m, hm_lt⟩) (a₂ := ⟨0, by omega⟩) (heq.symm.trans hP0.symm)
      have : m = 0 := by simpa using congrArg Fin.val hfin
      omega
  have hPm'_not_F'_of_pos : 0 < m' → P'[m']'hm'_lt ∉ F'.leafEdges := by
    intro hm'pos hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, heq⟩ := hmem; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    cases r with
    | zero => rw [← heq, hF'.first_uncolored] at he₂_col; simp at he₂_col
    | succ s =>
      rw [← heq, hF'.chain_color s hr] at he₂_col
      have hsj := hF'.init_color_inj hχ hr hj1' ((Option.some.inj he₂_col).trans hcj'.symm)
      subst hsj
      have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
        (a₁ := ⟨m', hm'_lt⟩) (a₂ := ⟨0, by omega⟩) (heq.symm.trans hP'0.symm)
      have : m' = 0 := by simpa using congrArg Fin.val hfin
      omega
  have hmiss_c1_u : F.lastColor ∈ G.miss κ χ₁ (vsP[m]'(by rw [hwP.1]; omega)) := by
    rw [EdgeGraph.mem_miss]; refine ⟨hχ.color_bounds he₁_step.1 he₁_col, fun e he hz hupd => ?_⟩
    by_cases h2 : e = P'[m']'hm'_lt
    · rw [h2, hχ₁_e₂] at hupd; simp at hupd
    · by_cases h1 : e = P[m]'hm_lt
      · rw [h1, hχ₁_e₁] at hupd; simp at hupd
      · rw [hχ₁_of_ne h1 h2] at hupd
        exact h1 (hχ.eq_of_mem_ends_color he he₁_step.1 hz
          (by rw [he₁_step.2]; exact Sym2.mem_mk_left _ _) hupd he₁_col)
  have hvalid1 : G.IsVizingFan κ χ₁ (vizingAtFan χ₁ F) := by
    refine vizingAtFan_isVizingFan_of_agree hχ hχ₁_col hF hF_nt ?_ ?_
      (hmiss_χ_χ₁ _ _ hF.prime_miss) (fun l hl => hmiss_χ_χ₁ _ _ (hF.leaf_color_miss l hl)) ?_
    · intro e heF hne
      refine hχ₁_of_ne (fun he1 => ?_) (fun he2 => hPF'_disj_F _ he₂_in_PF' (he2 ▸ heF))
      by_cases hm0 : m = 0
      · have h0 : P[m]'hm_lt = P[0]'(by omega) := by congr 1
        exact hne (he1.trans (h0.trans hP0))
      · exact hPm_not_F_of_pos (by omega) (he1 ▸ heF)
    · by_cases h1 : (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge = P[m]'hm_lt
      · left; rw [h1, hχ₁_e₁]
      · right
        have h2 : (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge ≠ P'[m']'hm'_lt := fun heq =>
          hPF'_disj_F _ he₂_in_PF' (heq ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1, rfl⟩)
        exact hχ₁_of_ne h1 h2
    · intro hnone
      have hm0 : m = 0 := by
        by_contra hpos
        have hne1 : (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge ≠ P[m]'hm_lt := fun h =>
          hPm_not_F_of_pos (by omega) (h ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1, rfl⟩)
        have hne2 : (F.leaves[EdgeGraph.repeatIndex F + 1]'hj1).edge ≠ P'[m']'hm'_lt := fun h =>
          hPF'_disj_F _ he₂_in_PF' (h ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1, rfl⟩)
        rw [hχ₁_of_ne hne1 hne2, hF.chain_color _ hj1] at hnone; simp at hnone
      have hvs0 : vsP[m]'(by rw [hwP.1]; omega) = F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa [hm0] using hhP
      rwa [← hvs0]
  have hQ_sub_PF : ∀ e ∈ P.take m, e ∈ PF := fun e he => by
    rw [hPF_eq]; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    simp only [List.length_take] at hi
    exact List.mem_iff_getElem.mpr ⟨i, by rw [List.length_take]; omega, by simp⟩
  have hχ₁_Q : ∀ e ∈ P.take m, χ₁ e = st.χ e := fun e he =>
    hχ₁_of_ne (fun h => by
      rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
      simp only [List.length_take, List.getElem_take] at hi heq
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨m, hm_lt⟩) heq
      have : i = m := by simpa using congrArg Fin.val hfin
      omega)
      (fun h => Finset.disjoint_left.mp hdisj_PF (List.mem_toFinset.mpr (hQ_sub_PF e he))
        (List.mem_toFinset.mpr (h ▸ he₂_in_PF')))
  have hv1 := vizingAt_case1_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl hm_lt
    (by omega : m % 2 = 0)
    hχ₁_e₁ hχ₁_Q
    (fun e heF hne => hχ₁_of_ne hne (fun h2 => hPF'_disj_F _ he₂_in_PF' (h2 ▸ heF)))
    (hmiss_χ_χ₁ _ _ hF.prime_miss) (fun l hl => hmiss_χ_χ₁ _ _ (hF.leaf_color_miss l hl)) hmiss_c1_u
  set χ₂ := (vizingAt G κ χ₁ F).1
  have hχ₂_col : G.IsPartialColoring κ χ₂ := hv1.1.1
  have hχ₂_of_F' : ∀ e ∈ F'.leafEdges, χ₂ e = χ₁ e := fun e he =>
    hv1.2.2.2.1 e (fun h1 => hF_disj_F' e h1 he) (fun h2 => hPF_disj_F' e (hQ_sub_PF e h2) he)
  have hmiss_χ₁_χ₂_F' : ∀ v ∈ F'.vertexSet, ∀ c, c ∈ G.miss κ st.χ v → c ∈ G.miss κ χ₂ v := by
    intro v hv c hc
    by_contra hnot
    rcases hv1.2.2.2.2.2.2.1 v c hc (hmiss_χ_χ₁ v c hc) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hvd_FF' (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) hv
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) hv
  have hmiss_c'2_u' : χ₂ (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge = none →
      F'.lastColor ∈ G.miss κ χ₂ F'.center := by
    intro hnone
    have hnone₁ : χ₁ (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge = none := by
      rw [← hχ₂_of_F' _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1', rfl⟩)]
      exact hnone
    have hm'0 : m' = 0 := by
      by_contra hpos
      have hne1 : (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge ≠ P[m]'hm_lt := fun h =>
        hPF_disj_F' _ he₁_in_PF (h ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1', rfl⟩)
      have hne2 : (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge ≠ P'[m']'hm'_lt := fun h =>
        hPm'_not_F'_of_pos (by omega) (h ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1', rfl⟩)
      rw [hχ₁_of_ne hne1 hne2, hF'.chain_color _ hj1'] at hnone₁; simp at hnone₁
    have hvs'0 : vsP'[m']'(by rw [hwP'.1]; omega) = F'.center := by
      cases vsP' with | nil => exact absurd hwP'.1 (by simp) | cons a t => simpa [hm'0] using hhP'
    have hmiss₁ : F'.lastColor ∈ G.miss κ χ₁ F'.center := by
      rw [EdgeGraph.mem_miss]; refine ⟨hχ.color_bounds he₂_step.1 he₂_col, fun e he hz hupd => ?_⟩
      by_cases h2 : e = P'[m']'hm'_lt
      · rw [h2, hχ₁_e₂] at hupd; simp at hupd
      · by_cases h1 : e = P[m]'hm_lt
        · rw [h1, hχ₁_e₁] at hupd; simp at hupd
        · rw [hχ₁_of_ne h1 h2] at hupd
          exact h2 (hχ.eq_of_mem_ends_color he he₂_step.1 hz
            (by rw [← hvs'0, he₂_step.2]; exact Sym2.mem_mk_left _ _) hupd he₂_col)
    by_contra hnot
    rcases hv1.2.2.2.2.2.2.2.1 F'.center F'.lastColor hmiss₁ hnot with ⟨l, hl, heq_v, _⟩ | ⟨heq_v, _⟩ | heq_v
    · exact Finset.disjoint_left.mp hvd_FF' (by rw [heq_v]; simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
        (by simp : F'.center ∈ F'.vertexSet)
    · exact Finset.disjoint_left.mp hvd_FF' (by rw [heq_v]; simp) (by simp : F'.center ∈ F'.vertexSet)
    · have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
      rw [hvs_eq] at hnc'
      exact hnc' (List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take, hwP.1]; omega,
        by rw [List.getElem_take]; exact heq_v.symm⟩)
  have hvalid2 : G.IsVizingFan κ χ₂ (vizingAtFan χ₂ F') := by
    refine vizingAtFan_isVizingFan_of_agree hχ hχ₂_col hF' hF'_nt ?_ ?_
      (hmiss_χ₁_χ₂_F' _ (by simp) _ hF'.prime_miss)
      (fun l hl => hmiss_χ₁_χ₂_F' _ (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
        (hF'.leaf_color_miss l hl))
      hmiss_c'2_u'
    · intro e heF' hne
      rw [hχ₂_of_F' e heF']
      refine hχ₁_of_ne (fun he1 => hPF_disj_F' _ he₁_in_PF (he1 ▸ heF')) (fun he2 => ?_)
      by_cases hm'0 : m' = 0
      · have h0 : P'[m']'hm'_lt = P'[0]'(by omega) := by congr 1
        exact hne (he2.trans (h0.trans hP'0))
      · exact hPm'_not_F'_of_pos (by omega) (he2 ▸ heF')
    · rw [hχ₂_of_F' _ (by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1', rfl⟩)]
      by_cases h2 : (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge = P'[m']'hm'_lt
      · left; rw [h2, hχ₁_e₂]
      · right
        have h1 : (F'.leaves[EdgeGraph.repeatIndex F' + 1]'hj1').edge ≠ P[m]'hm_lt := fun heq =>
          hPF_disj_F' _ he₁_in_PF (heq ▸ by rw [VizingFan.leafEdges]; exact List.mem_map.mpr ⟨_, List.getElem_mem hj1', rfl⟩)
        exact hχ₁_of_ne h1 h2
  have hc1 := updatePathCase1_preserves hsimp hinv hFmem hF'mem hFF' hnext he_in_PF' hsame
  dsimp only at hc1
  have hU₂_sep := hc1.1.inv75.isSeparable
  have hU₁_sep : G.IsSeparable κ (vizingAt G κ χ₂ F').1 (eraseFanUEdge (eraseFanUEdge st.U F) F') :=
    hU₂_sep.subset (Finset.subset_insert _ _)
  have hins_res : EdgeGraph.IsInsertResult G κ (vizingAt G κ χ₂ F').1
      (eraseFanUEdge (eraseFanUEdge st.U F) F')
      (.fan ⟨pathEnd G F.center PF,
        (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF),
        (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF),
        PF.getD m e_new, PF'.getD m' e_new, (st.χ (PF.getD m e_new)).getD 0, F.prime⟩)
      (some (insert (.fan ⟨pathEnd G F.center PF,
        (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF),
        (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF),
        PF.getD m e_new, PF'.getD m' e_new, (st.χ (PF.getD m e_new)).getD 0, F.prime⟩)
        (eraseFanUEdge (eraseFanUEdge st.U F) F'))) :=
    ⟨fun _ => rfl, fun hnot => absurd hU₂_sep hnot⟩
  refine ⟨?_, ⟨by change 0 < k'; omega, hk'_lt_PF', fun hk' => ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    hvalid1, hvalid2, hU₁_sep, hins_res⟩
  · have hgl : PF.getLast? = PF[PF.length - 1]? := List.getLast?_eq_getElem?
    have hm_lt_PF : PF.length - 1 < PF.length := by change m < k; omega
    rw [hgl, List.getElem?_eq_getElem hm_lt_PF, list_getD_eq_getElem PF hm_lt_PF]
  · exact (list_getD_eq_getElem PF' hk' e_new).symm
  · change PF.getD m e_new ∈ G.edges
    rw [he₁_eq]; exact he₁_step.1
  · change G.ends (PF.getD m e_new) = s(pathEnd G F.center PF, (walkVerticesFrom G F.center PF).getD m (pathEnd G F.center PF))
    rw [he₁_eq, hz_eq, hx_eq]
    have h1 := he₁_step.2
    have hidx : m + 1 = k := by omega
    simp only [hidx] at h1
    exact h1.trans Sym2.eq_swap
  · change PF'.getD m' e_new ∈ G.edges
    rw [he₂_eq]; exact he₂_step.1
  · change G.ends (PF'.getD m' e_new) = s(pathEnd G F.center PF, (walkVerticesFrom G F'.center PF').getD m' (pathEnd G F.center PF))
    rw [he₂_eq, hz'_eq, hx_eq]
    have h1 := he₂_step.2
    have hidx : m' + 1 = k' := by omega
    simp only [hidx] at h1
    rw [hvs'_k'] at h1
    exact h1.trans Sym2.eq_swap
  · change 1 ≤ (st.χ (PF.getD m e_new)).getD 0
    rw [he₁_eq, he₁_col]; exact (hχ.color_bounds he₁_step.1 he₁_col).1
  · change (st.χ (PF.getD m e_new)).getD 0 ≤ κ
    rw [he₁_eq, he₁_col]; exact (hχ.color_bounds he₁_step.1 he₁_col).2
  · exact (EdgeGraph.mem_miss.mp hF.prime_miss).1.1
  · exact (EdgeGraph.mem_miss.mp hF.prime_miss).1.2

/-- All Word-RAM preconditions needed by `updatePathCase2Prog` for the opposite-orientation branch
of `Update-Path`. -/
theorem case2_setup_valid {G : EdgeGraph ℕ ℕ} {κ α : ℕ}
    {st : ReduceState ℕ ℕ} (hinv : ReduceInv G κ α st)
    {F F' : VizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hF'mem : F' ∈ st.ℱ) (hFF' : F ≠ F')
    (hnext : (st.pref F).length < (G.vizingPath κ st.χ F).length)
    (hPF_min : (st.pref F).length ≤ (st.pref F').length)
    (he_in_PF' : (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext ∈ st.pref F')
    (hdiff : (walkVerticesFrom G F'.center (st.pref F'))[
        (st.pref F').idxOf ((G.vizingPath κ st.χ F)[(st.pref F).length]'hnext)]? ≠
      some (pathEnd G F.center (st.pref F))) :
    let e_new := (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext
    let χ₁ := Function.update st.χ e_new none
    let χ₂ := (vizingAt G κ χ₁ F).1
    e_new ∈ G.edges ∧
    G.IsVizingFan κ χ₁ (vizingAtFan χ₁ F) ∧
    G.IsVizingFan κ χ₂ (vizingAtFan χ₂ F') := by
  have hχ := hinv.isPartial; have h75 := hinv.inv75
  have hFA := h75.uAvoiding F hFmem; have hF := hFA.1; have hF_nt := hinv.nonTrivial F hFmem
  have hFA' := h75.uAvoiding F' hF'mem; have hF' := hFA'.1; have hF'_nt := hinv.nonTrivial F' hF'mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 F hFmem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 F' hF'mem
  have hF_prime : F.prime = α := hFeF.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).2
  have hF'_prime : F'.prime = α := hFeF'.2.1.trans (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).2
  obtain ⟨hP_spec, hP_ne, _⟩ := EdgeGraph.vizingPath_spec hχ hF hF_nt
  obtain ⟨hP'_spec, hP'_ne, hP'0⟩ := EdgeGraph.vizingPath_spec hχ hF' hF'_nt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hAltP' := (hP'_spec.first_altColors_of_miss hF'.prime_miss hP'_ne).1
  have hPF_le := (h75.pref_is_prefix F hFmem).1; have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF'_le := (h75.pref_is_prefix F' hF'mem).1; have hPF'_eq := (h75.pref_is_prefix F' hF'mem).2
  have hvd_FF' := h75.vertexDisjoint.disjoint_vertexSet hFmem hF'mem hFF'
  obtain ⟨hj1', hcj'⟩ := EdgeGraph.repeatIndex_spec hχ hF' hF'_nt
  have hne_c'α : F'.lastColor ≠ α := hF'_prime ▸ (hcj' ▸ hF'.init_color_ne_prime hj1')
  set P := G.vizingPath κ st.χ F; set P' := G.vizingPath κ st.χ F'
  set PF := st.pref F; set PF' := st.pref F'
  set k := PF.length; set e_new := P[k]'hnext; set k' := PF'.idxOf e_new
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
  obtain ⟨hk_pos, hk'_pos, _, _⟩ := case2_indices_pos hinv hFmem hF'mem hFF'
    hwP hhP hwP' hhP' hAltP hAltP' hF_prime hF'_prime hne_c'α hnext hPF_min
    hk'_lt_PF' hk'_lt_P' he_new_P' hvs'_k'_ne
  have he_new_step := hwP.2 k hnext
  have he_new_memG : e_new ∈ G.edges := he_new_step.1
  let χ₁ := Function.update st.χ e_new none
  have hχ₁_col : G.IsPartialColoring κ χ₁ := hχ.update_none e_new
  have hmiss_χ_χ₁ : ∀ v c, c ∈ G.miss κ st.χ v → c ∈ G.miss κ χ₁ v := by
    intro v c hc; rw [EdgeGraph.mem_miss] at hc ⊢
    refine ⟨hc.1, fun e he hv hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · rw [show χ₁ e = st.χ e from Function.update_of_ne h1 _ _] at hupd; exact hc.2 e he hv hupd
  have he_new_not_F : e_new ∉ F.leafEdges := by
    intro hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, heq⟩ := hmem
    have hnc := hinv.centers_disjoint_prefs F' hF'mem F hFmem hFF'.symm
    rw [hvs'_eq] at hnc
    exact edge_not_incident_of_not_mem_walkVertices (hwP'.take PF'.length hPF'_le) hnc
      (hPF'_eq ▸ he_in_PF') (by rw [← heq, (hF.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have he_new_not_F' : e_new ∉ F'.leafEdges := by
    intro hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, heq⟩ := hmem; obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
    have hcol_e := hAltP' k' hk'_lt_P'
    rw [he_new_P'] at hcol_e
    cases r with
    | zero => rw [← heq, hF'.first_uncolored] at hcol_e; simp at hcol_e
    | succ s =>
      rw [← heq, hF'.chain_color s hr] at hcol_e
      by_cases hpar : k' % 2 = 0
      · simp only [hpar, ↓reduceIte] at hcol_e
        have hsj := hF'.init_color_inj hχ hr hj1' ((Option.some.inj hcol_e).trans hcj'.symm)
        subst hsj
        have hfin := (List.nodup_iff_injective_getElem.mp hP'_spec.1.1.nodup)
          (a₁ := ⟨k', hk'_lt_P'⟩) (a₂ := ⟨0, by omega⟩) (he_new_P'.trans (heq.symm.trans hP'0.symm))
        have : k' = 0 := by simpa using congrArg Fin.val hfin
        omega
      · simp only [hpar, ↓reduceIte] at hcol_e
        exact hF'.init_color_ne_prime hr (Option.some.inj hcol_e)
  have hF_valid₁ : G.IsVizingFan κ χ₁ F :=
    isVizingFan_of_agree_on_vertices hF
      (fun e he => Function.update_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he)) _ _)
      (hmiss_χ_χ₁ _ _ hF.prime_miss) (fun l hl => hmiss_χ_χ₁ _ _ (hF.leaf_color_miss l hl))
      (fun h => absurd h hF_nt)
  have hPF_disj_F' : ∀ e ∈ PF, e ∉ F'.leafEdges := by
    intro e hePF hmem; rw [VizingFan.leafEdges, List.mem_map] at hmem; obtain ⟨l, hl, rfl⟩ := hmem
    have hnc' := hinv.centers_disjoint_prefs F hFmem F' hF'mem hFF'
    rw [hvs_eq] at hnc'; rw [hPF_eq] at hePF
    exact edge_not_incident_of_not_mem_walkVertices (hwP.take k hPF_le) hnc' hePF
      (by rw [(hF'.leaf_edges_mem l hl).2]; exact Sym2.mem_mk_left _ _)
  have hF_disj_F' : ∀ e ∈ F.leafEdges, e ∉ F'.leafEdges := by
    intro e h1 h2; rw [VizingFan.leafEdges, List.mem_map] at h1 h2
    obtain ⟨l, hl, rfl⟩ := h1; obtain ⟨l', hl', heq⟩ := h2
    have hm1 := (hF.leaf_edges_mem l hl).2; have hm2 := (hF'.leaf_edges_mem l' hl').2; rw [heq] at hm2
    have hc_mem : F.center ∈ s(F'.center, l'.vertex) := by rw [← hm2, hm1]; exact Sym2.mem_mk_left _ _
    rw [Sym2.mem_iff] at hc_mem
    rcases hc_mem with hc | hc
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) (by simp [hc])
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet)
        (by simp [hc, VizingFan.leafVertices]; exact Or.inr ⟨l', hl', rfl⟩)
  have hχ₁_Q : ∀ e ∈ P.take k, χ₁ e = st.χ e := fun e he =>
    Function.update_of_ne (fun h => by
      rw [h] at he; obtain ⟨i, hi, heq⟩ := List.getElem_of_mem he
      simp only [List.length_take, List.getElem_take] at hi heq
      have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
        (a₁ := ⟨i, by omega⟩) (a₂ := ⟨k, hnext⟩) heq
      have : i = k := by simpa using congrArg Fin.val hfin
      omega) _ _
  have hmiss_end : (if k % 2 = 0 then F.lastColor else F.prime) ∈
      G.miss κ χ₁ (vsP[k]'(by rw [hwP.1]; omega)) := by
    have hck := hAltP k hnext
    rw [EdgeGraph.mem_miss]
    refine ⟨hχ.color_bounds he_new_memG hck, fun e he hv hupd => ?_⟩
    by_cases h1 : e = e_new
    · subst h1; simp [χ₁] at hupd
    · rw [show χ₁ e = st.χ e from Function.update_of_ne h1 _ _] at hupd
      exact h1 (hχ.eq_of_mem_ends_color he he_new_memG hv
        (by rw [he_new_step.2]; exact Sym2.mem_mk_left _ _) hupd hck)
  have hv1 := vizingAt_case2_step hχ hχ₁_col hF hF_nt hP_spec hwP hhP hnodupP rfl
    hk_pos hnext hχ₁_Q
    (fun e he => Function.update_of_ne (fun h : e = e_new => he_new_not_F (h ▸ he)) _ _)
    (hmiss_χ_χ₁ _ _ hF.prime_miss) (fun l hl => hmiss_χ_χ₁ _ _ (hF.leaf_color_miss l hl)) hmiss_end
  have hmiss_χ₂_F' : ∀ v ∈ F'.vertexSet, ∀ c, c ∈ G.miss κ st.χ v →
      c ∈ G.miss κ (vizingAt G κ χ₁ F).1 v := by
    intro v hv c hc
    by_contra hnot
    rcases hv1.2.2.2.2.1 v c hc (hmiss_χ_χ₁ v c hc) hnot with ⟨l, hl, rfl, _⟩ | ⟨rfl, _⟩
    · exact Finset.disjoint_left.mp hvd_FF' (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) hv
    · exact Finset.disjoint_left.mp hvd_FF' (by simp : F.center ∈ F.vertexSet) hv
  have hF'_valid₂ : G.IsVizingFan κ (vizingAt G κ χ₁ F).1 F' := by
    refine isVizingFan_of_agree_on_vertices hF' (fun e he => ?_)
      (hmiss_χ₂_F' _ (by simp) _ hF'.prime_miss)
      (fun l hl => hmiss_χ₂_F' _ (by simp [VizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩) _
        (hF'.leaf_color_miss l hl))
      (fun h => absurd h hF'_nt)
    rw [hv1.2.2.2.1 e (fun h => hF_disj_F' e h he) (fun h => hPF_disj_F' e (hPF_eq ▸ h) he)]
    exact Function.update_of_ne (fun h : e = e_new => he_new_not_F' (h ▸ he)) _ _
  exact ⟨he_new_memG,
    by rw [vizingAtFan_eq_self_of_isVizingFan hF_valid₁]; exact hF_valid₁,
    by rw [vizingAtFan_eq_self_of_isVizingFan hF'_valid₂]; exact hF'_valid₂⟩

end Vizing.Sec7Prog
