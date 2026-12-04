module

public import Vizing.MultiConstructProg.MultiVizingFanProg
public import Vizing.MultiConstructProg.InitUEdges
public import Vizing.MultiConstruct.ReduceTime
public import Vizing.Sec7Prog.UpdatePathModel

/-!
# Core Pure Model Bridges for Multigraph Section 7.2 / Appendix A.3 (`Vizing/MultiConstructProg/UpdatePathModel.lean`)

Provides `[Fintype V]`-free combinatorial bridges between `Vizing/MultiConstruct/` and the
Word-RAM programs in `UpdatePathCase1Prog.lean`, `UpdatePathCase2Prog.lean`,
`UpdatePathCase3Prog.lean`, `UpdatePathBranchProg.lean`, `UpdatePathProg.lean`, and
`ReduceProg.lean`:

* `parLookup_spec_of_multiReduceInv`: bridges `ParDictInv G st.S ds` (`keyPar x y`) with
  `findParallelInS G st.ℱ st.pref e_new`.
* `fanPoolLookupVert_spec_of_multiFans`: bridges vertex-fan lookup with `findMultiFanOfVertex`.
* `multiFanMeta_of_nonTrivial` & `multiFanMeta_activateTrivial_eq`: cached metadata preservation.
* `nextEdge_spec_of_multiVizingPath`: exact characterization of `P[k]` vs maximality via
  `colEdgeOfColor(x, if k % 2 = 0 then multiRepeatColor F else F.prime)`.
* `multiVizingAtFanPre_of_agree`: general builder of `MultiVizingAtFanPre`.
* `multiUpdatePathCase3_setup`: preconditions and bounds for `multiUpdatePathCase3Prog`.
* `multiReduceRound_L_bound`: `[Fintype V]`-free Claim 7.12 path-packing bound on `st.L` for
  the `while 2 * cur > initCnt` loop in `ReduceProg.lean`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open Vizing Vizing.DS9 Vizing.EdgeGraph Vizing.Sec7Prog

/-! ### `ParDictInv` ↔ `findParallelInS` and `findMultiFanOfVertex` bridges -/

/-- Under `MultiReduceInv` and `ParDictInv G st.S ds`, querying `ds (keyPar x y)` for an edge
`e_new ∈ G.edges` with `G.ends e_new = s(x, y)` implements `findParallelInS G st.ℱ st.pref e_new`. -/
theorem parLookup_spec_of_multiReduceInv {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {ds : DictState} (hpar : ParDictInv G st.S ds)
    {e_new x y : ℕ} (hends : G.ends e_new = s(x, y)) :
    (ds (keyPar x y) = none ↔ findParallelInS G st.ℱ st.pref e_new = none) ∧
    (∀ e', ds (keyPar x y) = some e' →
      e' ∈ st.S ∧
      ∃ F' ∈ st.ℱ, e' ∈ st.pref F' ∧ G.ends e' = G.ends e_new ∧
        findParallelInS G st.ℱ st.pref e_new = some (F', e')) := by
  have h75 := hinv.inv75
  refine ⟨?_, ?_⟩
  · rw [findParallelInS_eq_none_iff]
    constructor
    · intro hnone F' hF' e' he' hpeq
      have he'S : e' ∈ st.S := by
        rw [h75.S_eq_union, Finset.mem_biUnion]; exact ⟨F', hF', List.mem_toFinset.mpr he'⟩
      exact (hpar.1 x y).2 hnone e' he'S (hpeq.trans hends)
    · intro hno
      cases hval : ds (keyPar x y) with
      | none => rfl
      | some e' =>
        obtain ⟨he'S, hpeq⟩ := (hpar.1 x y).1 e' hval
        rw [h75.S_eq_union, Finset.mem_biUnion] at he'S
        obtain ⟨F', hF', he'⟩ := he'S
        exact absurd (hpeq.trans hends.symm) (hno F' hF' e' (List.mem_toFinset.mp he'))
  · intro e' hsome
    obtain ⟨he'S, hpeq⟩ := (hpar.1 x y).1 e' hsome
    have he'S_copy := he'S
    rw [h75.S_eq_union, Finset.mem_biUnion] at he'S
    obtain ⟨F', hF', he'⟩ := he'S
    have he'PF' : e' ∈ st.pref F' := List.mem_toFinset.mp he'
    have hpeq' : G.ends e' = G.ends e_new := hpeq.trans hends.symm
    refine ⟨he'S_copy, F', hF', he'PF', hpeq', ?_⟩
    exact (findParallelInS_eq_some_iff h75.pref_not_parallel
      (fun _ hF _ h1 _ h2 hp => hinv.pref_ends_inj hF h1 h2 hp)).mpr ⟨hF', he'PF', hpeq'⟩

/-- `ParDictInv G st.S ds` implies all edges in `st.S` have pairwise distinct endpoints (`G.ends`),
so deleting `st.pref F` from `st.S` corresponds to deleting `keyPar u v` for each `e ∈ st.pref F`. -/
theorem parDict_ends_disj_of_multiReduceInv {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    {e₁ e₂ : ℕ} (h1 : e₁ ∈ st.S) (h2 : e₂ ∈ st.S) (hne : e₁ ≠ e₂) :
    G.ends e₁ ≠ G.ends e₂ := by
  have h75 := hinv.inv75
  rw [h75.S_eq_union, Finset.mem_biUnion] at h1 h2
  obtain ⟨F₁, hF1, he1⟩ := h1
  obtain ⟨F₂, hF2, he2⟩ := h2
  intro hpeq
  by_cases hFF : F₁ = F₂
  · subst hFF
    exact hne (hinv.pref_ends_inj hF1 (List.mem_toFinset.mp he1) (List.mem_toFinset.mp he2) hpeq)
  · exact h75.pref_not_parallel F₁ hF1 F₂ hF2 hFF e₁ (List.mem_toFinset.mp he1) e₂
      (List.mem_toFinset.mp he2) hpeq

/-- Under `MultiFansVertexDisjoint ℱ`, vertex-to-fan lookup agrees with `findMultiFanOfVertex`. -/
theorem fanPoolLookupVert_spec_of_multiFans {ℱ : Finset (MultiVizingFan ℕ ℕ)}
    (hvd : MultiFansVertexDisjoint ℱ) (y : ℕ) :
    (∀ F' ∈ ℱ, y ∈ F'.vertexSet → findMultiFanOfVertex ℱ y = some F') ∧
    ((∀ F' ∈ ℱ, y ∉ F'.vertexSet) → findMultiFanOfVertex ℱ y = none) :=
  ⟨fun _ hF' hy => (findMultiFanOfVertex_eq_some_iff hvd).mpr ⟨hF', hy⟩,
   fun hno => findMultiFanOfVertex_eq_none_iff.mpr hno⟩

/-! ### Cached metadata preservation -/

/-- For any non-trivial multigraph fan `F`, `multiFanMeta G κ χ F` is independent of `χ` and equals
`(multiRepeatColor F, multiRepeatIndex F, 0)`. -/
theorem multiFanMeta_of_nonTrivial {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} (hnt : ¬ F.IsTrivial G κ χ) :
    multiFanMeta G κ χ F = (multiRepeatColor F, multiRepeatIndex F, 0) := by
  simp only [multiFanMeta, hnt, ↓reduceIte, multiRepeatColor_eq hnt, multiRepeatIndex_eq hnt]

/-- Activating a trivial fan `F ∈ st.ℱ` in Phase 0 preserves `multiFanMeta G κ · F'` for every
remaining fan `F' ∈ st.ℱ.erase F`. -/
theorem multiFanMeta_activateTrivial_eq {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinp : MultiReduceInput G κ μ st.χ α st.U st.ℱ)
    {F : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (htriv : F.IsTrivial G κ st.χ)
    {F' : MultiVizingFan ℕ ℕ} (hF'mem : F' ∈ st.ℱ.erase F) :
    multiFanMeta G κ (activateTrivialMultiFan G κ st F).1.χ F' = multiFanMeta G κ st.χ F' := by
  obtain ⟨hne', hF'_in⟩ := Finset.mem_erase.mp hF'mem
  have hF := (hinp.uAvoiding F hFmem).1
  have hvd := hinp.vertexDisjoint.disjoint_vertexSet hF'_in hFmem hne'
  have hc_not : F'.center ∉ F.vertexSet :=
    Finset.disjoint_left.mp hvd (by simp : F'.center ∈ F'.vertexSet)
  have hP_nil : G.multiVizingPath κ st.χ F = [] := by
    simp only [EdgeGraph.multiVizingPath, htriv, ↓reduceIte]
  have hmiss_eq : G.miss κ (G.multiVizing κ st.χ F).1 F'.center = G.miss κ st.χ F'.center := by
    refine miss_eq_of_eq_on_incident fun e _ hze => ?_
    refine multiVizing_eq_of_not_mem hF ?_ (by rw [hP_nil]; simp)
    intro hmem
    rw [MultiVizingFan.leafEdges, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    rw [(hF.leaf_edges_mem l hl).2, Sym2.mem_iff] at hze
    rcases hze with hc | hc
    · exact hc_not (by simp [hc])
    · exact hc_not (by simp [hc, MultiVizingFan.leafVertices]; exact Or.inr ⟨l, hl, rfl⟩)
  change multiFanMeta G κ (G.multiVizing κ st.χ F).1 F' = multiFanMeta G κ st.χ F'
  simp only [multiFanMeta, MultiVizingFan.IsTrivial, EdgeGraph.multiVizingColor, hmiss_eq]
  rfl

/-! ### Next edge vs maximality along a multigraph `Vizing-Path` prefix -/

/-- At vertex `x = pathEnd G F.center PF` where `PF = (G.multiVizingPath κ χ F).take k`
(`k ≤ P.length`), let `col = if k % 2 = 0 then multiRepeatColor F else F.prime`. Then:
1. `1 ≤ col ∧ col ≤ κ`,
2. `col ∈ G.miss κ χ x ↔ PF.length = P.length`,
3. If `e ∈ G.edges` is incident to `x` with `χ e = some col`, then `PF.length < P.length` and
   `P[PF.length] = e`. -/
theorem nextEdge_spec_of_multiVizingPath {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ}
    (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {PF : List ℕ} (hle : PF.length ≤ (G.multiVizingPath κ χ F).length)
    (heq : PF = (G.multiVizingPath κ χ F).take PF.length) :
    let P := G.multiVizingPath κ χ F
    let x := pathEnd G F.center PF
    let col := if PF.length % 2 = 0 then multiRepeatColor F else F.prime
    (1 ≤ col ∧ col ≤ κ) ∧
    (col ∈ G.miss κ χ x ↔ PF.length = P.length) ∧
    (∀ e ∈ G.edges, x ∈ G.ends e → χ e = some col →
      ∃ hlt : PF.length < P.length, P[PF.length]'hlt = e) := by
  obtain ⟨hP_spec, hP_ne, _, hc_Icc, hα_Icc⟩ := G.multiVizingPath_spec hχ hF hnt
  obtain ⟨vsP, hwP, hhP, hlastP, _⟩ := hP_spec.1.1
  have hAltP := (hP_spec.first_altColors_of_miss hF.prime_miss hP_ne).1
  have hrc : multiRepeatColor F = G.multiVizingColor κ χ F := multiRepeatColor_eq hnt
  set P := G.multiVizingPath κ χ F
  set k := PF.length
  set x := pathEnd G F.center PF
  set col := if k % 2 = 0 then multiRepeatColor F else F.prime
  have hx_eq : x = vsP[k]'(by rw [hwP.1]; omega) := by
    change pathEnd G F.center PF = _
    conv_lhs => rw [heq]; exact pathEnd_take hwP hhP hle
  have hcol_bounds : 1 ≤ col ∧ col ≤ κ := by
    dsimp only [col]; split_ifs
    · rw [hrc]; exact Finset.mem_Icc.mp hc_Icc
    · exact Finset.mem_Icc.mp hα_Icc
  have hnext_imp : ∀ e ∈ G.edges, x ∈ G.ends e → χ e = some col →
      ∃ hlt : k < P.length, P[k]'hlt = e := by
    intro e he hx hce
    by_cases hlt : k < P.length
    · refine ⟨hlt, ?_⟩
      have hstep := hwP.2 k hlt
      have hck := hAltP k hlt
      rw [← hrc] at hck
      exact hχ.eq_of_mem_ends_color hstep.1 he
        (by rw [hx_eq, hstep.2]; exact Sym2.mem_mk_left _ _) hx hck hce
    · exfalso
      have hk_eq : k = P.length := by omega
      have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
      have hmax := (hP_spec.2.2 hP_ne).2
      have hy_eq : x = G.multiVizingPathEnd κ χ F := by
        rw [hx_eq]
        have hlen_vs : vsP.length = P.length + 1 := hwP.1
        have hget : vsP[k]'(by omega) = vsP[vsP.length - 1]'(by omega) := by congr 1; omega
        rw [hget]
        have hgl : vsP.getLast? = vsP[vsP.length - 1]? := List.getLast?_eq_getElem?
        rw [List.getElem?_eq_getElem (by omega)] at hgl
        exact Option.some.inj (hgl.symm.trans hlastP)
      have hlast_step := hwP.2 (P.length - 1) (by omega)
      have hlast_col := hAltP (P.length - 1) (by omega)
      have hmiss_or : F.prime ∈ G.miss κ χ x ∨ G.multiVizingColor κ χ F ∈ G.miss κ χ x := by
        rw [hy_eq]; exact hmax
      have hx_in_last : x ∈ G.ends P[P.length - 1] := by
        have h2 := hlast_step.2
        have hidx : P.length - 1 + 1 = k := by omega
        simp only [hidx] at h2
        rw [hx_eq, h2]; exact Sym2.mem_mk_right _ _
      by_cases hk_even : k % 2 = 0
      · have hodd : (P.length - 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte] at hlast_col
        simp only [col, hk_even, ↓reduceIte, hrc] at hce
        rcases hmiss_or with hαm | hcm
        · exact (mem_miss.mp hαm).2 _ hlast_step.1 hx_in_last hlast_col
        · exact (mem_miss.mp hcm).2 _ he hx hce
      · have heven : (P.length - 1) % 2 = 0 := by omega
        simp only [heven, ↓reduceIte] at hlast_col
        simp only [col, hk_even, ↓reduceIte] at hce
        rcases hmiss_or with hαm | hcm
        · exact (mem_miss.mp hαm).2 _ he hx hce
        · exact (mem_miss.mp hcm).2 _ hlast_step.1 hx_in_last hlast_col
  refine ⟨hcol_bounds, ?_, hnext_imp⟩
  constructor
  · intro hmiss
    by_contra hne
    have hlt : k < P.length := by omega
    have hstep := hwP.2 k hlt
    have hck := hAltP k hlt
    rw [← hrc] at hck
    exact (mem_miss.mp hmiss).2 P[k] hstep.1
      (by rw [hx_eq, hstep.2]; exact Sym2.mem_mk_left _ _) hck
  · intro hk_eq
    rw [mem_miss]
    refine ⟨hcol_bounds, fun e he hx hce => ?_⟩
    obtain ⟨hlt, _⟩ := hnext_imp e he hx hce
    omega

/-! ### General builder for `MultiVizingAtFanPre` -/

/-- Build `MultiVizingAtFanPre` for a non-trivial fan `F` under a modified coloring `χ₁`, covering
both the truncated branch (`multiRepeatColor F ∈ miss(χ₁, F.center)`) and the normal branch
(`multiRepeatColor F ∉ miss(χ₁, F.center)`). -/
theorem multiVizingAtFanPre_of_agree {x : MultiVizingAtFanCtx} {χ₀ : ℕ → Option ℕ}
    (hχ₀ : x.G.IsPartialColoring x.cCfg.κ χ₀)
    (hF₀ : x.G.IsMultiVizingFan x.cCfg.κ x.μ χ₀ x.F) (hnt₀ : ¬ x.F.IsTrivial x.G x.cCfg.κ χ₀)
    (hfid_lt : x.fid < x.fpCfg.m) (hfid_some : x.fanMap x.fid = some x.F)
    (hmeta_nt : x.fMeta x.F = (multiRepeatColor x.F, multiRepeatIndex x.F, 0))
    (hu_lt : x.F.center < x.cCfg.n) (hlen_le : x.F.leaves.length ≤ x.cap)
    (hmiss_sub : ∀ l ∈ x.F.leaves, l.colors ⊆ x.G.miss x.cCfg.κ x.χ l.vertex)
    (hagree_chain : multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center →
      ∀ e ∈ x.F.parentChainEdges (multiRepeatIndex x.F), x.χ e = χ₀ e)
    (hagree_all : multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center →
      (∀ e ∈ x.F.leafEdges, x.χ e = χ₀ e) ∧
      x.G.miss x.cCfg.κ x.χ x.F.center = x.G.miss x.cCfg.κ χ₀ x.F.center) :
    MultiVizingAtFanPre x := by
  obtain ⟨hj1, hcj⟩ := x.G.multiVizingRepeatIndex_spec hF₀ hnt₀
  obtain ⟨_, _, _, hc_Icc, _⟩ := x.G.multiVizingPath_spec hχ₀ hF₀ hnt₀
  have hrc : multiRepeatColor x.F = x.G.multiVizingColor x.cCfg.κ χ₀ x.F := multiRepeatColor_eq hnt₀
  have hri : multiRepeatIndex x.F = x.G.multiVizingRepeatIndex x.cCfg.κ χ₀ x.F := multiRepeatIndex_eq hnt₀
  have hj_lt : multiRepeatIndex x.F < x.F.leaves.length := by rw [hri]; omega
  have hpar : ∀ (r : ℕ) (hr : r < x.F.leaves.length), 0 < r → x.F.leaves[r].parent < r :=
    fun _ hr hpos => hF₀.parent_lt hr hpos
  refine ⟨hfid_lt, hfid_some, hmeta_nt, hu_lt, by rw [hrc]; exact Finset.mem_Icc.mp hc_Icc,
    hj_lt, hpar, ?_, ?_, hlen_le⟩
  · intro hc_miss
    have hch := hagree_chain hc_miss
    have hvc0 := hF₀.parentChain_isValidRotationChain hj_lt
    have helen := x.F.parentChainEdges_length hpar hj_lt
    have hvlen := x.F.parentChainVertices_length hpar hj_lt
    have hspec_ch := x.F.parentChain_spec hpar hj_lt
    have hvc1 : x.G.IsValidRotationChain x.cCfg.κ x.χ x.F.center
        (x.F.parentChainVertices (multiRepeatIndex x.F))
        (x.F.parentChainEdges (multiRepeatIndex x.F)) := by
      refine ⟨hvc0.nonempty, hvc0.length_eq, hvc0.center_not_mem, hvc0.ws_nodup, hvc0.edges_mem, ?_, ?_⟩
      · rw [hch _ (List.getElem_mem _)]; exact hvc0.first_uncolored
      · intro t ht
        rw [hch _ (List.getElem_mem ht)]
        have ht' : t + 1 < (x.F.parentChain (multiRepeatIndex x.F)).length := by rwa [helen] at ht
        obtain ⟨hr1, hpos1, hpar_t⟩ := hspec_ch.2.2.2 t ht'
        rw [x.F.parentChainEdges_getElem hpar hj_lt ht,
          x.F.parentChainVertices_getElem hpar hj_lt (by omega)]
        obtain ⟨_, d, hd_mem, hd_eq⟩ := hF₀.parent_spec ((x.F.parentChain (multiRepeatIndex x.F))[t + 1]'ht') hr1 hpos1
        have hr0 : (x.F.parentChain (multiRepeatIndex x.F))[t]'(by omega) < x.F.leaves.length :=
          lt_of_le_of_lt (hspec_ch.2.1 _ (List.getElem_mem (by omega))) hj_lt
        exact ⟨d, hd_eq, hmiss_sub _ (List.getElem_mem hr0) (by simpa [hpar_t] using hd_mem)⟩
    refine ⟨hvc1, hmiss_sub _ (List.getElem_mem hj_lt) ?_⟩
    rw [hrc]; simpa [hri] using hcj
  · intro hc_not
    obtain ⟨hedges, hmiss_u⟩ := hagree_all hc_not
    have hF1 : x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F :=
      isMultiVizingFan_of_agree_on_vertices hF₀ hedges hmiss_u hmiss_sub
    have hnt1 : ¬ x.F.IsTrivial x.G x.cCfg.κ x.χ := by
      simp only [MultiVizingFan.IsTrivial, hmiss_u]; exact hnt₀
    exact ⟨hF1, hnt1⟩

/-! ### Case 3 setup lemma -/

/-- All preconditions and step bounds needed by `multiUpdatePathCase3Prog` (without requiring
`centers_disjoint_prefs`, so it applies both to pre-maximal `st` and post-extension `st_ext`). -/
theorem multiUpdatePathCase3_setup {G : EdgeGraph ℕ ℕ} {κ μ α degBound : ℕ}
    (hdeg : ∀ v, G.deg v ≤ degBound)
    {st : MultiReduceState ℕ ℕ}
    (hχ : G.IsPartialColoring κ st.χ)
    (h75 : MultiInvariant7_5 G κ μ α st)
    (hmatch : MultiFansMatchUEdges st.U α st.ℱ)
    (hnt_all : ∀ F' ∈ st.ℱ, ¬ F'.IsTrivial G κ st.χ)
    {F : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) (hmax : (st.pref F).length = (G.multiVizingPath κ st.χ F).length) :
    multiRepeatColor F ∉ G.miss κ st.χ F.center ∧
    multiVizingAt G κ st.χ F = G.multiVizing κ st.χ F ∧
    (multiVizingAt G κ st.χ F).2 ≤ 2 * degBound + μ + (st.pref F).length + 1 ∧
    F.leaves.length ≤ degBound ∧
    G.IsSeparable κ st.χ (eraseMultiFanUEdge st.U F) := by
  have hF := (h75.uAvoiding F hFmem).1
  have hnt := hnt_all F hFmem
  obtain ⟨_, _, hc_not, _, _⟩ := G.multiVizingPath_spec hχ hF hnt
  have hrc := multiRepeatColor_eq hnt
  have hc_not' : multiRepeatColor F ∉ G.miss κ st.χ F.center := by rwa [hrc]
  have hmv_eq : multiVizingAt G κ st.χ F = G.multiVizing κ st.χ F := by
    simp only [multiVizingAt, hc_not', ↓reduceIte]
  have hvspec := G.multiVizing_spec hχ hF
  have hsteps : (multiVizingAt G κ st.χ F).2 ≤ 2 * degBound + μ + (st.pref F).length + 1 := by
    rw [hmv_eq]
    have h1 := hvspec.2.1
    have h2 := hdeg F.center
    omega
  have hlen : F.leaves.length ≤ degBound :=
    le_trans (hF.length_le_deg) (hdeg F.center)
  obtain ⟨eF, heF_prim, hFeF⟩ := hmatch.1 F hFmem
  have herase : eraseMultiFanUEdge st.U F = st.U.erase (.edge eF) :=
    eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF
  have hsep : G.IsSeparable κ st.χ (eraseMultiFanUEdge st.U F) :=
    herase ▸ h75.isSeparable.subset (Finset.erase_subset _ _)
  exact ⟨hc_not', hmv_eq, hsteps, hlen, hsep⟩

/-! ### `[Fintype V]`-free Claim 7.12 path-packing bound for `ReduceProg` -/

/-- Whenever `2 * st.ℱ.card > initCnt` (`initCnt = st₀.ℱ.card > 0`) at the start of a round of
multigraph `Reduce-U-Edges`, Claim 7.12 path packing (`multi_path_packing_alpha_edges`) plus
`MultiReduceDelta.alpha_plus_fans_le` bounds the current round number `st.L ≤ 4 * m_α / initCnt + 5`
(note: the additive `+ 5` accounts for the `O(m_α / λ_α + 1)` rounding slip in Claim 7.12,
`build-ufans.tex:284–289`, which does not affect Lemma 7.13's `O(m_α + Δ · λ_α)` bound). -/
theorem multiReduceRound_L_bound {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ}
    {st₀ st : MultiReduceState ℕ ℕ}
    (hinv : MultiReduceInv G κ μ α st) (h76 : MultiInvariant7_6 st)
    (hdelta : MultiReduceDelta G α st₀ st)
    (hinit_pos : 0 < st₀.ℱ.card) (hloop : st₀.ℱ.card < 2 * st.ℱ.card) :
    st.L ≤ 4 * EdgeGraph.colorCount G st₀.χ α / st₀.ℱ.card + 5 := by
  have hpack := multi_path_packing_alpha_edges hinv h76
  have hcol := hdelta.alpha_plus_fans_le
  have h1 : st₀.ℱ.card * (st.L / 2) ≤ 2 * (st.ℱ.card * (st.L / 2)) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * (st.ℱ.card * (st.L / 2)) ≤ 2 * (EdgeGraph.colorCount G st₀.χ α + st₀.ℱ.card) := by
    omega
  have h3 : st₀.ℱ.card * st.L ≤ 4 * EdgeGraph.colorCount G st₀.χ α + 5 * st₀.ℱ.card := by
    have hL2 : st.L ≤ 2 * (st.L / 2) + 1 := by omega
    calc st₀.ℱ.card * st.L
        ≤ st₀.ℱ.card * (2 * (st.L / 2) + 1) := Nat.mul_le_mul_left _ hL2
      _ = 2 * (st₀.ℱ.card * (st.L / 2)) + st₀.ℱ.card := by ring
      _ ≤ 2 * (2 * (EdgeGraph.colorCount G st₀.χ α + st₀.ℱ.card)) + st₀.ℱ.card := by omega
      _ = 4 * EdgeGraph.colorCount G st₀.χ α + 5 * st₀.ℱ.card := by ring
  have h4 : st.L ≤ (4 * EdgeGraph.colorCount G st₀.χ α + 5 * st₀.ℱ.card) / st₀.ℱ.card := by
    exact (Nat.le_div_iff_mul_le hinit_pos).mpr (by rw [Nat.mul_comm]; exact h3)
  rw [Nat.add_mul_div_right _ _ hinit_pos] at h4
  exact h4

/-- Arithmetic helper: `initCnt * (4 * m_α / initCnt + 6) ≤ 4 * m_α + 6 * initCnt`. -/
theorem mul_L_bound_le (m_α initCnt : ℕ) :
    initCnt * (4 * m_α / initCnt + 6) ≤ 4 * m_α + 6 * initCnt := by
  rw [Nat.mul_add]
  have h := Nat.mul_div_le (4 * m_α) initCnt
  omega

/-- Arithmetic helper: when `0 < initCnt`, `4 * m_α / initCnt + 6 ≤ 4 * m_α + 6`. -/
theorem L_bound_le_linear (m_α initCnt : ℕ) :
    4 * m_α / initCnt + 6 ≤ 4 * m_α + 6 := by
  have h := Nat.div_le_self (4 * m_α) initCnt
  omega

end Vizing.MultiConstructProg
