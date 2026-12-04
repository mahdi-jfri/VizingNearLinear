module

public import Vizing.DS9.UCompInsert
public import Vizing.MultiConstructProg.UpdatePathCase2Prog
public import Vizing.MultiConstructProg.UpdatePathCase1Model

/-!
# Multigraph `Update-Path` Case 1 (`Vizing/MultiConstructProg/UpdatePathCase1Prog.lean`)

Implements and verifies Case 1 (same-orientation exact collision `e' = e_new`, creating a u-fan
via `uInsertFan`) of multigraph Algorithm 5 (`Update-Path`, Appendix A.3 / Section 7.2):

* `multiUpdatePathCase1Prog` (`OMeets`, `21300 * degBound + 10400 * μ + 10960 * st.L + 30600`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-- Case 1 of multigraph `Update-Path`: uncolor `e₁ = PF.last` and `e₂ = edgePrevE(eNew)`,
run `twoMultiFanActivateAndRemoveProg`, and insert the u-fan `⟨x, z, z', e₁, e₂, β, α⟩`. -/
wram_def multiUpdatePathCase1Prog
    (fReadField fEdgePrevE fOtherEnd fGetColor fUColSet fTwoFan fUInsertFan : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, xV, vBuf, eBuf, pBuf, outBuf) {
  e1p := fReadField(fpH, fid, 11)
  e1 := e1p - 1
  e2p := fEdgePrevE(fpH, eNew)
  e2 := e2p - 1
  z := fOtherEnd(cH, e1, xV)
  z2 := fOtherEnd(cH, e2, xV)
  beta := fGetColor(cH, e1)
  alpha := fReadField(fpH, fid, 2)
  d1 := fUColSet(cH, uH, e1, 0)
  d2 := fUColSet(cH, uH, e2, 0)
  d3 := fTwoFan(cH, uH, fpH, metaBuf, dictH, fid, fid2, vBuf, eBuf, pBuf, outBuf)
  d4 := fUInsertFan(cH, uH, xV, z, z2, e1, e2, beta, alpha)
  return 0
}

structure MultiUpdatePathCase1Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  st : MultiReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  prefDS : MultiVizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  fid2 : ℕ
  F : MultiVizingFan ℕ ℕ
  F' : MultiVizingFan ℕ ℕ
  eNew : ℕ
  xV : ℕ
  cap : ℕ

structure MultiUpdatePathCase1Pre (x : MultiUpdatePathCase1Ctx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α x.st
  pref_ag : ∀ G' ∈ x.st.ℱ, x.prefDS G' = x.st.pref G'
  meta_nt : ∀ G' ∈ x.st.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0)
  fid_lt : x.fid < x.fpCfg.m
  fid2_lt : x.fid2 < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fid2_some : x.fanMap x.fid2 = some x.F'
  F_mem : x.F ∈ x.st.ℱ
  F'_mem : x.F' ∈ x.st.ℱ
  F_ne : x.F ≠ x.F'
  hnext : (x.st.pref x.F).length < (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  xV_eq : x.xV = pathEnd x.G x.F.center (x.st.pref x.F)
  eNew_in_PF' : x.eNew ∈ x.st.pref x.F'
  same_orient : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[
      (x.st.pref x.F').idxOf x.eNew]? = some (pathEnd x.G x.F.center (x.st.pref x.F))

def multiUpdatePathCase1Spec (w : ℕ) : OSpec DictState MultiUpdatePathCase1Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, x.xV, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathCase1Pre x ∧ ParDictInv x.G x.st.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ))
      (prefDS' : MultiVizingFan ℕ ℕ → List ℕ),
      let st' := (multiUpdatePath x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, x.xV, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

theorem multiUpdatePathCase1Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fEdgePrevE fOtherEnd fGetColor fUColSet fTwoFan fUInsertFan : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiUpdatePathCase1Prog fReadField fEdgePrevE fOtherEnd fGetColor fUColSet fTwoFan fUInsertFan))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hEdgePrevE : OMeets (rdictOracle w dp isPriv) w p fEdgePrevE
      (((fanEdgePrevESpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hGetColor : OMeets (rdictOracle w dp isPriv) w p fGetColor
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hTwoFan : OMeets (rdictOracle w dp isPriv) w p fTwoFan
      ((twoMultiFanSpec w).withCost fun x _ =>
        let r₁ := multiVizingAt x.G x.cCfg.κ x.χ x.F
        let r₂ := multiVizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * (r₁.2 + r₂.2) + 250 * (x.F.leaves.length + x.F'.leaves.length) +
          280 * ((x.prefDS x.F).length + (x.prefDS x.F').length) + 12400))
    (hUInsertFan : OMeets (rdictOracle w dp isPriv) w p fUInsertFan
      ((uInsertFanSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathCase1Spec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 30600) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hinv := hPre.inv; have h75 := hinv.inv75
  have hF := (h75.uAvoiding x.F hPre.F_mem).1; have hF_nt := hinv.nonTrivial x.F hPre.F_mem
  have hF' := (h75.uAvoiding x.F' hPre.F'_mem).1; have hF'_nt := hinv.nonTrivial x.F' hPre.F'_mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hinv.matchesUEdges.1 x.F hPre.F_mem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hinv.matchesUEdges.1 x.F' hPre.F'_mem
  have heF_lt : eF.edge < x.cCfg.m := by
    have hmem := (h75.isSeparable.1 (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1).1
    rw [hE_eq, Finset.mem_range] at hmem; exact hmem
  have heF'_lt : eF'.edge < x.cCfg.m := by
    have hmem := (h75.isSeparable.1 (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1).1
    rw [hE_eq, Finset.mem_range] at hmem; exact hmem
  have hu_lt : x.F.center < x.cCfg.n := by
    have hp0 : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hm := hF.leaf_edges_mem (x.F.leaves[0]'hp0) (List.getElem_mem hp0)
    exact hends_lt _ hm.1 x.F.center (by rw [hm.2]; exact Sym2.mem_mk_left _ _)
  have hu'_lt : x.F'.center < x.cCfg.n := by
    have hp0 : 0 < x.F'.leaves.length := List.length_pos_iff.mpr hF'.nonempty
    have hm := hF'.leaf_edges_mem (x.F'.leaves[0]'hp0) (List.getElem_mem hp0)
    exact hends_lt _ hm.1 x.F'.center (by rw [hm.2]; exact Sym2.mem_mk_left _ _)
  have hfid_lt := hPre.fid_lt
  have hfid_ne : x.fid ≠ x.fid2 := by
    intro h; have h1 := hPre.fid_some; rw [h, hPre.fid2_some] at h1
    exact hPre.F_ne (Option.some.inj h1.symm)
  have heNew_in' : (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext ∈ x.st.pref x.F' :=
    hPre.eNew_eq ▸ hPre.eNew_in_PF'
  have hsame' : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[
      (x.st.pref x.F').idxOf ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext)]? =
      some (pathEnd x.G x.F.center (x.st.pref x.F)) := hPre.eNew_eq ▸ hPre.same_orient
  obtain ⟨hPF_last, ⟨hk'_pos, hk'_lt, he₂_get⟩, ⟨he₁_mem, he₁_ends⟩, ⟨he₂_mem, he₂_ends⟩,
    ⟨hβ1, hβ2, hα1, hα2⟩, ⟨hml1, hag1_t, hag1_n⟩, ⟨hml2, hag2_t, hag2_n⟩,
    hU₁_sep, hins_res, hr1_le, hr2_le, hF_len, hF'_len⟩ :=
    multiUpdatePathCase1_setup hPre.deg_le hinv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
      heNew_in' hsame'
  set e₁ := (x.st.pref x.F).getD ((x.st.pref x.F).length - 1)
    ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext)
  set e₂ := (x.st.pref x.F').getD
    ((x.st.pref x.F').idxOf ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) - 1)
    ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext)
  set zV := (walkVerticesFrom x.G x.F.center (x.st.pref x.F)).getD ((x.st.pref x.F).length - 1)
    (pathEnd x.G x.F.center (x.st.pref x.F))
  set z'V := (walkVerticesFrom x.G x.F'.center (x.st.pref x.F')).getD
    ((x.st.pref x.F').idxOf ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) - 1)
    (pathEnd x.G x.F.center (x.st.pref x.F))
  set χ₁ := Function.update (Function.update x.st.χ e₁ none) e₂ none
  have he₁_lt : e₁ < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ he₁_mem)
  have he₂_lt : e₂ < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ he₂_mem)
  have heNew_lt : x.eNew < x.fpCfg.m := by
    rw [hPre.fp_m, hPre.eNew_eq]
    obtain ⟨hP_spec, _, _, _, _⟩ := x.G.multiVizingPath_spec hinv.isPartial hF hF_nt
    exact Finset.mem_range.mp (hE_eq ▸ hP_spec.1.1.edges_mem (List.getElem_mem hPre.hnext))
  have hxV_lt : x.xV < x.cCfg.n := by
    rw [hPre.xV_eq]; exact hends_lt e₁ he₁_mem _ (by rw [he₁_ends]; exact Sym2.mem_mk_left _ _)
  have hzV_lt : zV < x.cCfg.n := hends_lt e₁ he₁_mem zV (by rw [he₁_ends]; exact Sym2.mem_mk_right _ _)
  have hz'V_lt : z'V < x.cCfg.n := hends_lt e₂ he₂_mem z'V (by rw [he₂_ends]; exact Sym2.mem_mk_right _ _)
  have hPF_eq := hPre.pref_ag x.F hPre.F_mem
  have hPF'_eq := hPre.pref_ag x.F' hPre.F'_mem
  have hPF_le_L : (x.st.pref x.F).length ≤ x.st.L := hinv.pref_le_L x.F hPre.F_mem
  have hPF'_le_L : (x.st.pref x.F').length ≤ x.st.L := hinv.pref_le_L x.F' hPre.F'_mem
  have hS_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
    intro a h1 b h2 hpeq; by_contra hne
    exact parDict_ends_disj_of_multiReduceInv hinv h1 h2 hne hpeq
  -- Step 1–4: read `e1, e2`, `z, z2`, `beta`, `alpha`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.st.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hPre.fid_some]
  have hpool_map2 : poolMap x.fanMap x.fid2 = some (toPoolFan x.F') := by simp [poolMap, hPre.fid2_some]
  have hp_eq1 : pPref (toPoolFan x.F) = x.st.pref x.F := (hM.pref_eq x.F hPre.F_mem).trans hPF_eq
  have hp_eq2 : pPref (toPoolFan x.F') = x.st.pref x.F' := (hM.pref_eq x.F' hPre.F'_mem).trans hPF'_eq
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr11
  have he1p_eq : e1p = e₁ + 1 := by
    have h1 := (hr11 (toPoolFan x.F) hpool_map).2.2.2.2.2.2.2.2.2.2 rfl
    rw [hp_eq1, hPF_last] at h1; exact h1
  subst he1p_eq
  sep_step
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hprev
  have he2p_eq : e2p = e₂ + 1 := by
    have h1 := hprev x.fid2 (toPoolFan x.F') hpool_map2
      ((x.st.pref x.F').idxOf ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext))
      (by rw [hp_eq2]; exact hk'_lt)
      (by simp only [hp_eq2, List.getElem_idxOf hk'_lt, hPre.eNew_eq])
    simp only [hk'_pos, ↓reduceDIte] at h1
    rw [h1]; congr 1
    have hget : (pPref (toPoolFan x.F'))[(x.st.pref x.F').idxOf
        ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) - 1]'(by rw [hp_eq2]; omega) =
        (x.st.pref x.F')[(x.st.pref x.F').idxOf
          ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) - 1]'(by omega) := by
      simp only [hp_eq2]
    rw [hget]; exact he₂_get (by omega)
  subst he2p_eq
  sep_step
  have hxV_in1 : x.xV ∈ x.G.ends e₁ := by rw [hPre.xV_eq, he₁_ends]; exact Sym2.mem_mk_left _ _
  have hxV_in2 : x.xV ∈ x.G.ends e₂ := by rw [hPre.xV_eq, he₂_ends]; exact Sym2.mem_mk_left _ _
  sep_step from (x.cCfg, x.G, x.st.χ, ds) with hend1 _ hne1
  have hz_eq : z = zV := by
    rw [hPre.xV_eq, he₁_ends, Sym2.eq_iff] at hend1
    rcases hend1 with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h.symm
    · exact absurd h1 (by rw [← hPre.xV_eq]; exact Ne.symm hne1)
  subst hz_eq
  sep_step from (x.cCfg, x.G, x.st.χ, ds) with hend2 _ hne2
  have hz2_eq : z2 = z'V := by
    rw [hPre.xV_eq, he₂_ends, Sym2.eq_iff] at hend2
    rcases hend2 with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h.symm
    · exact absurd h1 (by rw [← hPre.xV_eq]; exact Ne.symm hne2)
  subst hz2_eq
  sep_step from (x.cCfg, x.G, x.st.χ, ds) with _ _ hβ_eq
  subst hβ_eq
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := by
    simpa [toPoolFan] using (hr2 (toPoolFan x.F) hpool_map).2.2.1 rfl
  subst hα_eq
  sep_apply multiFanPoolDS_intro hM
  -- Step 5 & 6: uncolor `e1` and `e2`
  sep_step from (x.cCfg, x.uCfg, x.G, x.st.χ, x.st.U, x.idMap) with hpres1
  simp only [↓reduceIte]
  have hPar1 : ParDictInv x.G x.st.S ds_1 := ParDictInv.of_preservesNonPhi hpres1 hPar
  sep_step from (x.cCfg, x.uCfg, x.G, Function.update x.st.χ e₁ none, x.st.U, x.idMap) with hpres2
  simp only [↓reduceIte]
  have hPar2 : ParDictInv x.G x.st.S ds_2 := ParDictInv.of_preservesNonPhi hpres2 hPar1
  -- Step 7: `twoMultiFanActivateAndRemoveProg`
  let tCtx : TwoMultiFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.fid2, x.F, x.F', eF, eF', x.cap⟩
  have hvPre1 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
       x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.F, x.cap⟩ :=
    multiVizingAtFanPre_of_agree hinv.isPartial hF hF_nt hPre.fid_lt hPre.fid_some
      (hPre.meta_nt x.F hPre.F_mem) hu_lt (le_trans hF_len hPre.cap_ge) hml1 hag1_t hag1_n
  have hvPre2 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1, x.st.U, x.idMap,
       x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, x.fid2, x.F', x.cap⟩ :=
    multiVizingAtFanPre_of_agree hinv.isPartial hF' hF'_nt hPre.fid2_lt hPre.fid2_some
      (hPre.meta_nt x.F' hPre.F'_mem) hu'_lt (le_trans hF'_len hPre.cap_ge) hml2 hag2_t hag2_n
  have htPre : TwoMultiFanPre tCtx :=
    ⟨hPre.fp_m, hPre.F_ne, hfid_ne, hPre.fid_lt, hPre.fid2_lt, hPre.fid_some, hPre.fid2_some,
     hvPre1, hvPre2, hFeF, heF_lt, hFeF', heF'_lt,
     by dsimp only [tCtx]; rw [hPF_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F_mem,
     by dsimp only [tCtx]; rw [hPF'_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F'_mem,
     by dsimp only [tCtx]; rw [hPF_eq, hPF'_eq]; exact h75.pref_edge_disjoint hPre.F_mem hPre.F'_mem hPre.F_ne,
     hS_inj⟩
  sep_step from tCtx with hPar3
  dsimp only [tCtx] at hPar3 ⊢
  rw [hPF_eq, hPF'_eq] at hPar3 ⊢
  -- Step 8: `uInsertFan(cH, uH, xV, zV, z'V, e1, e2, beta, alpha)`
  sep_step from (x.cCfg, x.uCfg, x.G,
      (multiVizingAt x.G x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 x.F').1,
      eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F', idMap') with hins_ds _ hrpos hpres4
  have hPar4 : ParDictInv x.G (x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset)) ds_4 :=
    ParDictInv.of_preservesNonPsi hpres4 hPar3
  have hd4_pos : 0 < d4 := by
    by_contra hle
    have hd0 : d4 = 0 := by omega
    simp only [hd0, ↓reduceIte, hPre.xV_eq] at hins_ds
    have hsep_ins : x.G.IsSeparable x.cCfg.κ
        (multiVizingAt x.G x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 x.F').1
        (insert (.fan ⟨pathEnd x.G x.F.center (x.st.pref x.F), zV, z'V, e₁, e₂, (x.st.χ e₁).getD 0, x.F.prime⟩)
          (eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F')) := by
      by_contra hnot
      cases hins_res.2 hnot
    cases hins_ds.1 hsep_ins
  have hU'_eq : U' = insert (.fan ⟨pathEnd x.G x.F.center (x.st.pref x.F), zV, z'V, e₁, e₂,
      (x.st.χ e₁).getD 0, x.F.prime⟩) (eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F') := by
    rw [← hPre.xV_eq]; exact (hrpos hd4_pos).1
  rw [hU'_eq]
  have hfind : findParallelInS x.G x.st.ℱ x.st.pref
      ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) =
      some (x.F', (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) :=
    (findParallelInS_eq_some_iff h75.pref_not_parallel
      (fun _ hGm _ h1 _ h2 hp => hinv.pref_ends_inj hGm h1 h2 hp)).mpr ⟨hPre.F'_mem, heNew_in', rfl⟩
  have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 =
      ⟨(multiVizingAt x.G x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 x.F').1,
       insert (.fan ⟨pathEnd x.G x.F.center (x.st.pref x.F), zV, z'V, e₁, e₂,
         (x.st.χ e₁).getD 0, x.F.prime⟩) (eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F'),
       (x.st.ℱ.erase x.F).erase x.F', x.st.L, x.st.pref,
       x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset),
       Function.update (Function.update x.st.removedAt x.F (some x.st.L)) x.F' (some x.st.L)⟩ := by
    unfold multiUpdatePath
    simp only [hPre.hnext, ↓reduceDIte, hfind, ↓reduceIte, hsame', χ₁, e₁, e₂, zV, z'V]
  rw [hst'_eq]
  have hpref_fin : ∀ G' ∈ (x.st.ℱ.erase x.F).erase x.F',
      Function.update (Function.update x.prefDS x.F []) x.F' [] G' = x.st.pref G' := fun G' hG' => by
    obtain ⟨hne2, h1⟩ := Finset.mem_erase.mp hG'
    obtain ⟨hne1, h0⟩ := Finset.mem_erase.mp h1
    rw [Function.update_of_ne hne2, Function.update_of_ne hne1, hPre.pref_ag G' h0]
  have hmap_sub : ∀ fid G',
      Function.update (Function.update x.fanMap x.fid none) x.fid2 none fid = some G' →
      x.fanMap fid = some G' := by
    intro fid G' hm
    by_cases h2 : fid = x.fid2
    · subst h2; simp at hm
    · rw [Function.update_of_ne h2] at hm
      by_cases h1 : fid = x.fid
      · subst h1; simp at hm
      · rwa [Function.update_of_ne h1] at hm
  have hmap_keep : ∀ fid G', x.fanMap fid = some G' → G' ∈ (x.st.ℱ.erase x.F).erase x.F' →
      Function.update (Function.update x.fanMap x.fid none) x.fid2 none fid = some G' := by
    intro fid G' hm hmem
    obtain ⟨hne2, h1⟩ := Finset.mem_erase.mp hmem
    obtain ⟨hne1, _⟩ := Finset.mem_erase.mp h1
    have hf2 : fid ≠ x.fid2 := fun h => by
      subst h; rw [hPre.fid2_some] at hm; exact hne2 (Option.some.inj hm).symm
    have hf1 : fid ≠ x.fid := fun h => by
      subst h; rw [hPre.fid_some] at hm; exact hne1 (Option.some.inj hm).symm
    rw [Function.update_of_ne hf2, Function.update_of_ne hf1]; exact hm
  sep_step

end Vizing.MultiConstructProg
