module

public import Vizing.DS9.ColoringOps
public import Vizing.MultiConstructProg.UpdatePathCase1Prog

/-!
# Multigraph `Update-Path` Hit and Extend Branches (`Vizing/MultiConstructProg/UpdatePathBranchProg.lean`)

Implements and verifies the two inner branch procedures of multigraph Algorithm 5 (`Update-Path`,
Appendix A.3 / Section 7.2); the outer step dispatcher (`multiUpdatePathStepProg`) and entry
point (`multiUpdatePathProg`) live in `UpdatePathProg.lean`:

* `multiUpdatePathHitProg` (`OMeets`, `21300 * degBound + 10400 * μ + 10960 * st.L + 31300`):
  dispatches a parallel-edge collision `ePar ∈ S` into Case 1 (`ePar = eNew`, same orientation),
  Case 2 (`ePar = eNew`, opposite orientation), or **new Case 2'** (`ePar ≠ eNew`).
* `multiUpdatePathExtendProg` (`OMeets`, `if F ∈ st'.ℱ then 400 else 10775 * degBound +
  5200 * μ + 5760 * st.L + 16200`): extends `P_F` by `eNew` (updating `S` and `keyPar`) and runs
  Case 3 if the extended prefix is maximal.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### Helper lemmas for `UpdatePathProg` -/

theorem mem_edges_of_mem_S {G : EdgeGraph ℕ ℕ} {κ μ α : ℕ} {st : MultiReduceState ℕ ℕ}
    (hinv : MultiReduceInv G κ μ α st) {e : ℕ} (he : e ∈ st.S) : e ∈ G.edges := by
  have h75 := hinv.inv75
  rw [h75.S_eq_union, Finset.mem_biUnion] at he
  obtain ⟨F', hF', hePF'⟩ := he
  have hF'v := (h75.uAvoiding F' hF').1
  have hF'nt := hinv.nonTrivial F' hF'
  obtain ⟨hP'_spec, _, _, _, _⟩ := G.multiVizingPath_spec hinv.isPartial hF'v hF'nt
  have heP' : e ∈ G.multiVizingPath κ st.χ F' :=
    List.mem_of_mem_take ((h75.pref_is_prefix F' hF').2 ▸ List.mem_toFinset.mp hePF')
  exact hP'_spec.1.1.edges_mem heP'

theorem pathEnd_lt_n_of_multiInv {G : EdgeGraph ℕ ℕ} {κ μ α n : ℕ}
    {st : MultiReduceState ℕ ℕ} (hinv : MultiReduceInv G κ μ α st)
    (hends_lt : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    {F : MultiVizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ) :
    pathEnd G F.center (st.pref F) < n := by
  have h75 := hinv.inv75
  have hF := (h75.uAvoiding F hFmem).1
  have hnt := hinv.nonTrivial F hFmem
  obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hinv.isPartial hF hnt
  obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
  have hle := (h75.pref_is_prefix F hFmem).1
  have heq := (h75.pref_is_prefix F hFmem).2
  have hpe : pathEnd G F.center (st.pref F) = vsP[(st.pref F).length]'(by rw [hwP.1]; omega) := by
    conv_lhs => rw [heq]; exact pathEnd_take hwP hhP hle
  rw [hpe]
  by_cases hk0 : (st.pref F).length = 0
  · have h0 : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) = F.center := by
      have h1 : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) = vsP[0]'(by rw [hwP.1]; omega) := by
        congr 1
      rw [h1]
      have := hhP; rw [List.head?_eq_getElem?] at this
      rw [List.getElem?_eq_getElem (by rw [hwP.1]; omega)] at this
      exact Option.some.inj this
    rw [h0]
    have hp0 : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hm := hF.leaf_edges_mem (F.leaves[0]'hp0) (List.getElem_mem hp0)
    exact hends_lt _ hm.1 F.center (by rw [hm.2]; exact Sym2.mem_mk_left _ _)
  · have hj : (st.pref F).length - 1 < (G.multiVizingPath κ st.χ F).length := by omega
    have hstep := hwP.2 ((st.pref F).length - 1) hj
    have hidx : vsP[(st.pref F).length]'(by rw [hwP.1]; omega) =
        vsP[(st.pref F).length - 1 + 1]'(by rw [hwP.1]; omega) := by congr 1; omega
    rw [hidx]
    exact hends_lt _ hstep.1 _ (by rw [hstep.2]; exact Sym2.mem_mk_right _ _)

private theorem pathEnd_append_edge {G : EdgeGraph ℕ ℕ} {κ μ : ℕ} {χ : ℕ → Option ℕ}
    (hχ : G.IsPartialColoring κ χ) {F : MultiVizingFan ℕ ℕ}
    (hF : G.IsMultiVizingFan κ μ χ F) (hnt : ¬ F.IsTrivial G κ χ)
    {PF : List ℕ} (hnext : PF.length < (G.multiVizingPath κ χ F).length)
    (heq : PF = (G.multiVizingPath κ χ F).take PF.length)
    {y : ℕ} (hend : G.ends ((G.multiVizingPath κ χ F)[PF.length]'hnext) = s(pathEnd G F.center PF, y)) :
    pathEnd G F.center ((G.multiVizingPath κ χ F).take (PF.length + 1)) = y := by
  obtain ⟨hP_spec, _, _, _, _⟩ := G.multiVizingPath_spec hχ hF hnt
  obtain ⟨vsP, hwP, hhP, _, hnodupP⟩ := hP_spec.1.1
  have hx : pathEnd G F.center PF = vsP[PF.length]'(by rw [hwP.1]; omega) := by
    conv_lhs => rw [heq]; exact pathEnd_take hwP hhP (le_of_lt hnext)
  have hy_take : pathEnd G F.center ((G.multiVizingPath κ χ F).take (PF.length + 1)) =
      vsP[PF.length + 1]'(by rw [hwP.1]; omega) := pathEnd_take hwP hhP hnext
  rw [hy_take]
  have hstep := hwP.2 PF.length hnext
  have hne : vsP[PF.length]'(by rw [hwP.1]; omega) ≠ vsP[PF.length + 1]'(by rw [hwP.1]; omega) :=
    (List.Nodup.getElem_inj_iff hnodupP).ne.mpr (by omega)
  rw [hx, hstep.2, Sym2.eq_iff] at hend
  rcases hend with ⟨_, h⟩ | ⟨_, h2⟩
  · exact h
  · exact absurd h2.symm hne

theorem multiUpdatePath_F_not_mem_of_case3 {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {st : MultiReduceState ℕ ℕ} {F : MultiVizingFan ℕ ℕ} :
    F ∉ (multiUpdatePathCase3 G κ st F).1.ℱ := by
  unfold multiUpdatePathCase3
  dsimp only
  cases findMultiFanOfVertex (st.ℱ.erase F) (G.multiVizingPathEnd κ st.χ F) with
  | none => exact Finset.notMem_erase F st.ℱ
  | some F' => exact fun h => Finset.notMem_erase F st.ℱ (Finset.mem_of_mem_erase h)

theorem multiUpdatePath_F_not_mem_of_hit {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {st : MultiReduceState ℕ ℕ} {F F' : MultiVizingFan ℕ ℕ} {e' : ℕ}
    (hnext : (st.pref F).length < (G.multiVizingPath κ st.χ F).length)
    (hfind : findParallelInS G st.ℱ st.pref ((G.multiVizingPath κ st.χ F)[(st.pref F).length]'hnext) = some (F', e')) :
    F ∉ (multiUpdatePath G κ st F).1.ℱ := by
  unfold multiUpdatePath
  simp only [hnext, ↓reduceDIte, hfind]
  split_ifs <;> exact fun h => Finset.notMem_erase F st.ℱ (Finset.mem_of_mem_erase h)

/-! ### `multiUpdatePathHitProg`: parallel-edge collision dispatch (Cases 1, 2, 2') -/

/-- Dispatch a parallel-edge collision `ePar ∈ S` into Case 1, Case 2, or Case 2'. -/
wram_def multiUpdatePathHitProg
    (fEdgeFan fEdgeFromV fCase1 fCase2 fCase2Prime : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, eNew, ePar, xV, vBuf, eBuf, pBuf, outBuf) {
  fid2p := fEdgeFan(fpH, ePar)
  fid2 := fid2p - 1
  if ePar == eNew {
    fromV := fEdgeFromV(fpH, eNew)
    if fromV == xV {
      d := fCase1(cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, xV, vBuf, eBuf, pBuf, outBuf)
      return 0
    } else {
      d := fCase2(cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, vBuf, eBuf, pBuf, outBuf)
      return 0
    }
  } else {
    d := fCase2Prime(cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, ePar, vBuf, eBuf, pBuf, outBuf)
    return 0
  }
}

structure MultiUpdatePathHitCtx where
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
  F : MultiVizingFan ℕ ℕ
  eNew : ℕ
  ePar : ℕ
  xV : ℕ
  cap : ℕ

structure MultiUpdatePathHitPre (x : MultiUpdatePathHitCtx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α x.st
  pref_ag : ∀ G' ∈ x.st.ℱ, x.prefDS G' = x.st.pref G'
  meta_nt : ∀ G' ∈ x.st.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0)
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  PF_len : (x.st.pref x.F).length + 1 = x.st.L
  PF_min : ∀ G' ∈ x.st.ℱ, (x.st.pref x.F).length ≤ (x.st.pref G').length
  hnext : (x.st.pref x.F).length < (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  xV_eq : x.xV = pathEnd x.G x.F.center (x.st.pref x.F)
  ePar_in_S : x.ePar ∈ x.st.S
  ePar_par : x.G.ends x.ePar = x.G.ends x.eNew

def multiUpdatePathHitSpec (w : ℕ) : OSpec DictState MultiUpdatePathHitCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.eNew, x.ePar, x.xV, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathHitPre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.eNew, x.ePar, x.xV, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

theorem multiUpdatePathHitProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEdgeFan fEdgeFromV fCase1 fCase2 fCase2Prime : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathHitProg fEdgeFan fEdgeFromV fCase1 fCase2 fCase2Prime))
    (isPriv : ℕ → Bool)
    (hEdgeFan : OMeets (rdictOracle w dp isPriv) w p fEdgeFan
      (((fanEdgeFanSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdgeFromV : OMeets (rdictOracle w dp isPriv) w p fEdgeFromV
      (((fanEdgeFromVSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCase1 : OMeets (rdictOracle w dp isPriv) w p fCase1
      ((multiUpdatePathCase1Spec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 30600))
    (hCase2 : OMeets (rdictOracle w dp isPriv) w p fCase2
      ((multiUpdatePathCase2Spec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 26000))
    (hCase2Prime : OMeets (rdictOracle w dp isPriv) w p fCase2Prime
      ((multiUpdatePathCase2PrimeSpec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31100)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathHitSpec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31300) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  have hE_eq : x.G.edges = Finset.range x.fpCfg.m := by assumption
  have hePar_lt : x.ePar < x.fpCfg.m := Finset.mem_range.mp (hE_eq ▸ mem_edges_of_mem_S hPre.inv hPre.ePar_in_S)
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.st.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with h0 hpos
  have hfid2p_pos : 0 < fid2p := by
    by_contra hle; have hze : fid2p = 0 := by omega
    exact h0.mp hze hPre.ePar_in_S
  obtain ⟨pf2, hpf2_map, _, hePar_pPref, hfid2_lt⟩ := hpos hfid2p_pos
  have hfan2_ex : ∃ F', x.fanMap (fid2p - 1) = some F' ∧ pf2 = toPoolFan F' := by
    simp only [poolMap, Option.map_eq_some_iff] at hpf2_map
    obtain ⟨F', h1, h2⟩ := hpf2_map; exact ⟨F', h1, h2.symm⟩
  obtain ⟨F', hfid2_some, hpf2_eq⟩ := hfan2_ex
  have hF'_mem : F' ∈ x.st.ℱ := (hM.fan_mem_F (fid2p - 1) F' hfid2_some).1
  have hePar_PF' : x.ePar ∈ x.st.pref F' := by
    rw [← hPre.pref_ag F' hF'_mem, ← hM.pref_eq F' hF'_mem, ← hpf2_eq]; exact hePar_pPref
  sep_step
  sep_step
  · -- `ePar == eNew`: exact collision (Case 1 or Case 2)
    have heq_e : x.ePar = x.eNew := hcond
    have heNew_lt : x.eNew < x.fpCfg.m := heq_e ▸ hePar_lt
    have heNew_PF' : x.eNew ∈ x.st.pref F' := heq_e ▸ hePar_PF'
    have hF_ne : x.F ≠ F' := by
      intro hEq; subst hEq
      have h75 := hPre.inv.inv75
      have hF := (h75.uAvoiding x.F hPre.F_mem).1
      have hnt := hPre.inv.nonTrivial x.F hPre.F_mem
      obtain ⟨hP_spec, _, _, _, _⟩ := x.G.multiVizingPath_spec hPre.inv.isPartial hF hnt
      obtain ⟨vsP, hwP, _, _, hnodupP⟩ := hP_spec.1.1
      have htake_eq := (h75.pref_is_prefix x.F hPre.F_mem).2
      have hmem_take : (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext ∈
          (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).take (x.st.pref x.F).length := by
        rw [← htake_eq, ← hPre.eNew_eq]; exact heNew_PF'
      obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem hmem_take
      simp only [List.length_take, List.getElem_take] at hi heq_i
      have hnext' := hPre.hnext
      have hi_k : i < (x.st.pref x.F).length := lt_of_lt_of_le hi (Nat.min_le_left _ _)
      have hi_lt : i < (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length := by omega
      have hsi := (hwP.2 i hi_lt).2
      have hsk := (hwP.2 (x.st.pref x.F).length hnext').2
      rw [heq_i, hsk, Sym2.eq_iff] at hsi
      rcases hsi with ⟨_, h2⟩ | ⟨_, h2⟩
      · have := (List.Nodup.getElem_inj_iff hnodupP).mp h2; omega
      · have := (List.Nodup.getElem_inj_iff hnodupP).mp h2; omega
    sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hfrom
    sep_apply multiFanPoolDS_intro hM
    have hk'_lt : (x.st.pref F').idxOf x.eNew < (x.st.pref F').length := List.idxOf_lt_length_of_mem heNew_PF'
    have hhp2 : pPref (toPoolFan F') = x.st.pref F' := (hM.pref_eq F' hF'_mem).trans (hPre.pref_ag F' hF'_mem)
    have hfrom_eq : fromV = (walkVerticesFrom x.G F'.center (x.st.pref F')).getD ((x.st.pref F').idxOf x.eNew) 0 := by
      have h1 := hfrom (fid2p - 1) (toPoolFan F') (by simp [poolMap, hfid2_some])
        ((x.st.pref F').idxOf x.eNew) (by rw [hhp2]; exact hk'_lt)
        (by simp only [hhp2, List.getElem_idxOf hk'_lt])
      simpa [hhp2, toPoolFan_center] using h1
    have hwalk_len : (walkVerticesFrom x.G F'.center (x.st.pref F')).length = (x.st.pref F').length + 1 := by
      have h75 := hPre.inv.inv75
      have hF'v := (h75.uAvoiding F' hF'_mem).1
      have hF'nt := hPre.inv.nonTrivial F' hF'_mem
      obtain ⟨hP'_spec, _, _, _, _⟩ := x.G.multiVizingPath_spec hPre.inv.isPartial hF'v hF'nt
      obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
      have hle' := (h75.pref_is_prefix F' hF'_mem).1
      have heq' := (h75.pref_is_prefix F' hF'_mem).2
      have hws : walkVerticesFrom x.G F'.center (x.st.pref F') = vsP'.take ((x.st.pref F').length + 1) := by
        conv_lhs => rw [heq']; exact walkVerticesFrom_take hwP' hhP' hle'
      rw [hws, List.length_take, hwP'.1]; omega
    have hget?_eq : (walkVerticesFrom x.G F'.center (x.st.pref F'))[(x.st.pref F').idxOf x.eNew]? = some fromV := by
      rw [hfrom_eq, List.getElem?_eq_getElem (by omega), List.getD_eq_getElem _ _ (by omega)]
    sep_step
    · -- `fromV == xV`: Case 1
      have hsame : (walkVerticesFrom x.G F'.center (x.st.pref F'))[(x.st.pref F').idxOf x.eNew]? =
          some (pathEnd x.G x.F.center (x.st.pref x.F)) := by
        rw [hget?_eq, hcond_1, hPre.xV_eq]
      let c1Ctx : MultiUpdatePathCase1Ctx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
         x.prefDS, x.fb, x.lb, x.fid, fid2p - 1, x.F, F', x.eNew, x.xV, x.cap⟩
      have hc1Pre : MultiUpdatePathCase1Pre c1Ctx :=
        ⟨hPre.fp_m, hPre.deg_le, hPre.cap_ge, hPre.inv, hPre.pref_ag, hPre.meta_nt,
         hPre.fid_lt, hfid2_lt, hPre.fid_some, hfid2_some, hPre.F_mem, hF'_mem, hF_ne,
         hPre.hnext, hPre.eNew_eq, hPre.xV_eq, heNew_PF', hsame⟩
      sep_step from c1Ctx with hPar' hpref' hsub' hkeep'
      dsimp only [c1Ctx] at hPar' hpref' hsub' hkeep' ⊢
      sep_step
    · -- `fromV != xV`: Case 2
      have hdiff : (walkVerticesFrom x.G F'.center (x.st.pref F'))[(x.st.pref F').idxOf x.eNew]? ≠
          some (pathEnd x.G x.F.center (x.st.pref x.F)) := by
        rw [hget?_eq, ← hPre.xV_eq]; intro h; exact hcond_1 (Option.some.inj h)
      let c2Ctx : MultiUpdatePathCase2Ctx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
         x.prefDS, x.fb, x.lb, x.fid, fid2p - 1, x.F, F', x.eNew, x.cap⟩
      have hc2Pre : MultiUpdatePathCase2Pre c2Ctx :=
        ⟨hPre.fp_m, hPre.deg_le, hPre.cap_ge, hPre.inv, hPre.pref_ag, hPre.meta_nt,
         hPre.fid_lt, hfid2_lt, hPre.fid_some, hfid2_some, hPre.F_mem, hF'_mem, hF_ne,
         hPre.hnext, hPre.eNew_eq, hPre.PF_min F' hF'_mem, heNew_PF', hdiff⟩
      sep_step from c2Ctx with hPar' hpref' hsub' hkeep'
      dsimp only [c2Ctx] at hPar' hpref' hsub' hkeep' ⊢
      sep_step
  · -- `ePar != eNew`: Case 2' (parallel edge collision)
    sep_apply multiFanPoolDS_intro hM
    let c2pCtx : MultiUpdatePathCase2PrimeCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
       x.prefDS, x.fb, x.lb, x.fid, fid2p - 1, x.F, F', x.eNew, x.ePar, x.cap⟩
    have hc2pPre : MultiUpdatePathCase2PrimePre c2pCtx :=
      ⟨hPre.fp_m, hPre.deg_le, hPre.cap_ge, hPre.inv, hPre.pref_ag, hPre.meta_nt,
       hPre.fid_lt, hfid2_lt, hPre.fid_some, hfid2_some, hPre.F_mem, hF'_mem,
       hPre.hnext, hPre.eNew_eq, hPre.PF_len, hPre.PF_min F' hF'_mem,
       hePar_PF', hcond, hPre.ePar_par⟩
    sep_step from c2pCtx with hPar' hpref' hsub' hkeep'
    dsimp only [c2pCtx] at hPar' hpref' hsub' hkeep' ⊢
    sep_step

/-! ### `multiUpdatePathExtendProg`: extend `P_F` by `eNew` and run Case 3 if maximal -/

/-- No parallel edge in `S`: extend `P_F` by `eNew` and run Case 3 if `P_F` becomes maximal. -/
wram_def multiUpdatePathExtendProg
    (fPathExtFull fEdgeOfColor fCase3 : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, eNew, xV, yV, col2, vBuf, eBuf, pBuf, outBuf) {
  d1 := fPathExtFull(fpH, dictH, fid, eNew, xV, yV)
  r2 := fEdgeOfColor(cH, yV, col2)
  if r2 == 0 {
    d2 := fCase3(cH, uH, fpH, metaBuf, dictH, fid, vBuf, eBuf, pBuf, outBuf)
    return 0
  } else {
    return 0
  }
}

structure MultiUpdatePathExtendCtx where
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
  F : MultiVizingFan ℕ ℕ
  eNew : ℕ
  xV : ℕ
  yV : ℕ
  col2 : ℕ
  cap : ℕ

structure MultiUpdatePathExtendPre (x : MultiUpdatePathExtendCtx) : Prop where
  mode_multi : x.cCfg.mode = .multi
  fp_m : x.fpCfg.m = x.cCfg.m
  fp_n : x.fpCfg.n = x.cCfg.n
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : MultiReduceInv x.G x.cCfg.κ x.μ x.α x.st
  pref_ag : ∀ G' ∈ x.st.ℱ, x.prefDS G' = x.st.pref G'
  meta_nt : ∀ G' ∈ x.st.ℱ, x.fMeta G' = (multiRepeatColor G', multiRepeatIndex G', 0)
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  PF_len : (x.st.pref x.F).length + 1 = x.st.L
  hnext : (x.st.pref x.F).length < (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  xV_eq : x.xV = pathEnd x.G x.F.center (x.st.pref x.F)
  eNew_ends : x.G.ends x.eNew = s(x.xV, x.yV)
  col2_eq : x.col2 = if ((x.st.pref x.F).length + 1) % 2 = 0 then multiRepeatColor x.F else x.F.prime
  no_par : findParallelInS x.G x.st.ℱ x.st.pref x.eNew = none

def multiUpdatePathExtendSpec (w : ℕ) : OSpec DictState MultiUpdatePathExtendCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.eNew, x.xV, x.yV, x.col2, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathExtendPre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.eNew, x.xV, x.yV, x.col2, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

theorem multiUpdatePathExtendProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPathExtFull fEdgeOfColor fCase3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathExtendProg fPathExtFull fEdgeOfColor fCase3))
    (isPriv : ℕ → Bool)
    (hPathExtFull : OMeets (rdictOracle w dp isPriv) w p fPathExtFull
      ((multiPathExtendFullSpec w).withCost fun _ _ => 250))
    (hEdgeOfColor : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hCase3 : OMeets (rdictOracle w dp isPriv) w p fCase3
      ((multiUpdatePathCase3Spec w).withCost fun x _ =>
        10775 * x.degBound + 5200 * x.μ + 5760 * x.st.L + 15700)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathExtendSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 400
        else 10775 * x.degBound + 5200 * x.μ + 5760 * x.st.L + 16200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hWc : ColoringWordOk w x.cCfg := by assumption
  have hinv := hPre.inv; have h75 := hinv.inv75
  have hF := (h75.uAvoiding x.F hPre.F_mem).1; have hF_nt := hinv.nonTrivial x.F hPre.F_mem
  obtain ⟨hP_spec, _, _, _, _⟩ := x.G.multiVizingPath_spec hinv.isPartial hF hF_nt
  have heNew_mem : x.eNew ∈ x.G.edges := by
    rw [hPre.eNew_eq]; exact hP_spec.1.1.edges_mem (List.getElem_mem hPre.hnext)
  have heNew_lt : x.eNew < x.fpCfg.m := by rw [hPre.fp_m]; exact Finset.mem_range.mp (hE_eq ▸ heNew_mem)
  have hxV_lt : x.xV < x.cCfg.n := hends_lt x.eNew heNew_mem x.xV (by rw [hPre.eNew_ends]; exact Sym2.mem_mk_left _ _)
  have hyV_lt : x.yV < x.cCfg.n := hends_lt x.eNew heNew_mem x.yV (by rw [hPre.eNew_ends]; exact Sym2.mem_mk_right _ _)
  have hnone_spec : ∀ F₁ ∈ x.st.ℱ, ∀ e₁ ∈ x.st.pref F₁, x.G.ends e₁ ≠ x.G.ends x.eNew :=
    findParallelInS_eq_none_iff.mp hPre.no_par
  have heNew_not_S : x.eNew ∉ x.st.S := by
    intro hm; rw [h75.S_eq_union, Finset.mem_biUnion] at hm
    obtain ⟨F₁, hF₁, he₁⟩ := hm
    exact hnone_spec F₁ hF₁ x.eNew (List.mem_toFinset.mp he₁) rfl
  have hPF_eq := hPre.pref_ag x.F hPre.F_mem
  have hkey_lt : 4 * min x.xV x.yV + 2 < 2 ^ w := by
    have := hWc.key_lt; have := Nat.min_le_left x.xV x.yV; omega
  -- Step 1: extend `P_F` and insert `keyPar xV yV`
  let eCtx : MultiExtendFullCtx :=
    ⟨x.cCfg, x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb,
     metaBuf, x.F, x.eNew, x.xV, x.yV⟩
  have he_fid_lt : x.fid < eCtx.fpCfg.m := hPre.fid_lt
  have he_fid_some : eCtx.fanMap x.fid = some eCtx.F := hPre.fid_some
  have he_xV : eCtx.xV = pathEnd eCtx.G eCtx.F.center (eCtx.pref eCtx.F) := by
    dsimp only [eCtx]; rw [hPF_eq]; exact hPre.xV_eq
  have he_ends : eCtx.G.ends eCtx.eNew = s(eCtx.xV, eCtx.yV) := hPre.eNew_ends
  have he_cap_ge : 16 * eCtx.fpCfg.m ≤ eCtx.cCfg.dictK := by
    have : 16 * x.cCfg.m ≤ x.cCfg.dictK := by assumption
    dsimp only [eCtx]; rw [hPre.fp_m]; exact this
  have hfit_c : DictColorsFit x.cCfg.mode x.cCfg.κ ds := by assumption
  have he_cr : ColorInRange ds (max eCtx.xV eCtx.yV) :=
    (hPre.mode_multi ▸ hfit_c).colorInRange_of_multi _
  have hkfit_c : DictKeysFit x.cCfg.mode x.cCfg.n ds := by assumption
  have he_kr : KeyInRange ds (4 * min eCtx.xV eCtx.yV + 2) :=
    (hPre.mode_multi ▸ hkfit_c).keyInRange_of_multi _
  have he_S_sub : eCtx.S ⊆ Finset.range eCtx.fpCfg.m := fun e he => by
    dsimp only [eCtx] at he ⊢
    rw [hPre.fp_m, ← hE_eq]
    exact mem_edges_of_mem_S hinv he
  sep_step from eCtx with hpres1 hPar1
  dsimp only [eCtx] at hpres1 hPar1 ⊢
  sep_apply coloringDS_of_preservesNonPar_multi hpres1 hPre.mode_multi
  sep_apply uCompDS_of_preservesNonPar_multi hpres1 hPre.mode_multi
  -- Pure characterization of `PF_new` and `col2`
  set PF_new := (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).take ((x.st.pref x.F).length + 1)
  have hPF_new_eq : PF_new = x.st.pref x.F ++ [x.eNew] := by
    dsimp only [PF_new]; rw [List.take_succ_eq_append_getElem hPre.hnext, ← (h75.pref_is_prefix x.F hPre.F_mem).2, ← hPre.eNew_eq]
  have hPF_new_len : PF_new.length = (x.st.pref x.F).length + 1 := by simp [hPF_new_eq]
  have hpathEnd_new : pathEnd x.G x.F.center PF_new = x.yV :=
    pathEnd_append_edge hinv.isPartial hF hF_nt hPre.hnext (h75.pref_is_prefix x.F hPre.F_mem).2
      (by rw [← hPre.eNew_eq, hPre.eNew_ends, hPre.xV_eq])
  obtain ⟨⟨hc2_1, hc2_2⟩, hmiss_c2, _⟩ :=
    nextEdge_spec_of_multiVizingPath hinv.isPartial hF hF_nt (PF := PF_new)
      (by rw [hPF_new_len]; have := hPre.hnext; omega)
      (by simp [PF_new, hPF_new_len])
  rw [hPF_new_len, ← hPre.col2_eq] at hc2_1 hc2_2 hmiss_c2
  rw [hpathEnd_new] at hmiss_c2
  -- Step 2: probe `r2 := fEdgeOfColor(cH, yV, col2)`
  sep_step from (x.cCfg, x.G, x.st.χ) with hr2_0 _
  have hfind_none : findParallelInS x.G x.st.ℱ x.st.pref
      ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) = none :=
    hPre.eNew_eq ▸ hPre.no_par
  set st_ext : MultiReduceState ℕ ℕ :=
    { x.st with pref := Function.update x.st.pref x.F PF_new, S := insert x.eNew x.st.S }
  have hpref_ag_ext : ∀ G' ∈ st_ext.ℱ,
      Function.update x.prefDS x.F (x.prefDS x.F ++ [x.eNew]) G' = st_ext.pref G' := fun G' hG' => by
    dsimp only [st_ext]
    by_cases h : G' = x.F
    · subst h; simp [hPF_eq, hPF_new_eq]
    · rw [Function.update_of_ne h, Function.update_of_ne h]; exact hPre.pref_ag G' hG'
  sep_step
  · -- `r2 == 0`: `PF_new` is maximal → Case 3 on `st_ext`
    have hmax : (x.st.pref x.F).length + 1 = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length :=
      hmiss_c2.mp (hr2_0.mp hcond)
    have h75_ext : MultiInvariant7_5 x.G x.cCfg.κ x.μ x.α st_ext := by
      refine ⟨?_, ?_, ?_, h75.isSeparable, h75.card_eq, h75.uAvoiding, h75.vertexDisjoint⟩
      · intro F₁ hF₁
        by_cases h1 : F₁ = x.F
        · subst h1; simp only [st_ext, Function.update_self, hPF_new_len]; exact ⟨by omega, rfl⟩
        · simp only [st_ext, Function.update_of_ne h1]; exact h75.pref_is_prefix F₁ hF₁
      · intro F₁ h1 F₂ h2 hne e₁ he₁ e₂ he₂
        by_cases hF1 : F₁ = x.F
        · subst hF1; simp only [st_ext, Function.update_self, Function.update_of_ne hne.symm] at he₁ he₂
          rw [hPF_new_eq, List.mem_append, List.mem_singleton] at he₁
          rcases he₁ with h_old | rfl
          · exact h75.pref_not_parallel x.F h1 F₂ h2 hne e₁ h_old e₂ he₂
          · exact (hnone_spec F₂ h2 e₂ he₂).symm
        · by_cases hF2 : F₂ = x.F
          · subst hF2; simp only [st_ext, Function.update_of_ne hF1, Function.update_self] at he₁ he₂
            rw [hPF_new_eq, List.mem_append, List.mem_singleton] at he₂
            rcases he₂ with h_old | rfl
            · exact h75.pref_not_parallel F₁ h1 x.F h2 hne e₁ he₁ e₂ h_old
            · exact hnone_spec F₁ h1 e₁ he₁
          · simp only [st_ext, Function.update_of_ne hF1, Function.update_of_ne hF2] at he₁ he₂
            exact h75.pref_not_parallel F₁ h1 F₂ h2 hne e₁ he₁ e₂ he₂
      · ext e; simp only [st_ext, Finset.mem_insert, h75.S_eq_union, Finset.mem_biUnion]
        constructor
        · rintro (rfl | ⟨F₁, hF₁, he₁⟩)
          · exact ⟨x.F, hPre.F_mem, by rw [Function.update_self, hPF_new_eq]; simp⟩
          · by_cases h1 : F₁ = x.F
            · subst h1; exact ⟨x.F, hPre.F_mem, by rw [Function.update_self, hPF_new_eq]; simp [List.mem_toFinset.mp he₁]⟩
            · exact ⟨F₁, hF₁, by rw [Function.update_of_ne h1]; exact he₁⟩
        · rintro ⟨F₁, hF₁, he₁⟩
          by_cases h1 : F₁ = x.F
          · subst h1; rw [Function.update_self, hPF_new_eq] at he₁
            simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              Finset.mem_union, Finset.mem_singleton] at he₁
            rcases he₁ with h_old | rfl
            · exact Or.inr ⟨x.F, hPre.F_mem, h_old⟩
            · exact Or.inl rfl
          · rw [Function.update_of_ne h1] at he₁; exact Or.inr ⟨F₁, hF₁, he₁⟩
    have hpref_le_ext : ∀ F' ∈ st_ext.ℱ, (st_ext.pref F').length ≤ st_ext.L := fun F' hF' => by
      dsimp only [st_ext]
      by_cases h1 : F' = x.F
      · subst h1; rw [Function.update_self, hPF_new_len]; have := hPre.PF_len; omega
      · rw [Function.update_of_ne h1]; exact hinv.pref_le_L F' hF'
    have hS_inj_ext : ∀ e₁ ∈ st_ext.S, ∀ e₂ ∈ st_ext.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hpeq
      simp only [st_ext, Finset.mem_insert] at h1 h2
      rcases h1 with rfl | h1' <;> rcases h2 with rfl | h2'
      · rfl
      · rw [h75.S_eq_union, Finset.mem_biUnion] at h2'
        obtain ⟨F₁, hF₁, he₁⟩ := h2'
        exact absurd hpeq.symm (hnone_spec F₁ hF₁ e₂ (List.mem_toFinset.mp he₁))
      · rw [h75.S_eq_union, Finset.mem_biUnion] at h1'
        obtain ⟨F₁, hF₁, he₁⟩ := h1'
        exact absurd hpeq (hnone_spec F₁ hF₁ e₁ (List.mem_toFinset.mp he₁))
      · by_contra hne; exact parDict_ends_disj_of_multiReduceInv hinv h1' h2' hne hpeq
    let c3Ctx : MultiUpdatePathCase3Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, st_ext, x.idMap, x.fanMap, x.fMeta,
       Function.update x.prefDS x.F (x.prefDS x.F ++ [x.eNew]), x.fb, x.lb, x.fid, x.F, x.cap⟩
    have hc3Pre : MultiUpdatePathCase3Pre c3Ctx :=
      ⟨hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hinv.isPartial, h75_ext, hinv.matchesUEdges,
       hinv.nonTrivial, hpref_le_ext, hS_inj_ext, hpref_ag_ext, hPre.meta_nt,
       hPre.fid_lt, hPre.fid_some, hPre.F_mem, by dsimp only [c3Ctx, st_ext]; rw [Function.update_self, hPF_new_len]; exact hmax⟩
    sep_step from c3Ctx with hPar2 hpref2 hsub2 hkeep2
    dsimp only [c3Ctx] at hPar2 hpref2 hsub2 hkeep2 ⊢
    have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 =
        (multiUpdatePathCase3 x.G x.cCfg.κ st_ext x.F).1 := by
      unfold multiUpdatePath
      simp only [hPre.hnext, ↓reduceDIte, ← hPre.eNew_eq, hPre.no_par, hmax, ↓reduceIte, st_ext, PF_new]
    have hnot_mem : x.F ∉ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
      rw [hst'_eq]; exact multiUpdatePath_F_not_mem_of_case3
    have hst_ext_L : st_ext.L = x.st.L := rfl
    simp only [hnot_mem, ↓reduceIte]
    rw [hst'_eq]
    sep_step
  · -- `r2 != 0`: non-maximal extension, `F` remains in `st'.ℱ`
    have hnot_max : (x.st.pref x.F).length + 1 ≠ (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length :=
      fun hm => hcond (hr2_0.mpr (hmiss_c2.mpr hm))
    have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 = st_ext := by
      unfold multiUpdatePath
      simp only [hPre.hnext, ↓reduceDIte, ← hPre.eNew_eq, hPre.no_par, hnot_max, ↓reduceIte, st_ext, PF_new]
    have hmem_F : x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
      rw [hst'_eq]; exact hPre.F_mem
    simp only [hmem_F, ↓reduceIte]
    rw [hst'_eq]
    have hmap_sub : ∀ fid G', x.fanMap fid = some G' → x.fanMap fid = some G' := fun _ _ h => h
    have hmap_keep : ∀ fid G', x.fanMap fid = some G' → G' ∈ st_ext.ℱ → x.fanMap fid = some G' := fun _ _ h _ => h
    sep_step

end Vizing.MultiConstructProg
