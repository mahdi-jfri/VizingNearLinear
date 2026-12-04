module

public import Vizing.MultiConstructProg.UpdatePathBranchProg

/-!
# Multigraph `Update-Path` (`Vizing/MultiConstructProg/UpdatePathProg.lean`)

Implements and verifies the top-level dispatcher of multigraph Algorithm 5 (`Update-Path`,
Appendix A.3 / Section 7.2):

* `multiUpdatePathStepProg` (`OMeets`, `if F ∈ st'.ℱ then 600 else 21300 * degBound +
  10400 * μ + 10960 * st.L + 31600`): probes `colEdgeOfColor(xV, col)` and `parLookup(xV, yV)`,
  dispatching to Case 3 (pre-maximal), `multiUpdatePathExtendProg`, or `multiUpdatePathHitProg`.
* `multiUpdatePathProg` (`OMeets`, `if F ∈ st'.ℱ then 900 else 21300 * degBound +
  10400 * μ + 10960 * st.L + 32000`): reads `(k, xV, alpha, vCol)` from `multiFanPoolDS`,
  selects `(col, col2)` by `k % 2`, and calls `multiUpdatePathStepProg`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### `multiUpdatePathStepProg` and top-level `multiUpdatePathProg` -/

/-- Core dispatcher of `Update-Path` given `(xV, col, col2)`. -/
wram_def multiUpdatePathStepProg
    (fEdgeOfColor fOtherEnd fParLookup fCase3 fExtend fHit : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, xV, col, col2, vBuf, eBuf, pBuf, outBuf) {
  r := fEdgeOfColor(cH, xV, col)
  if r == 0 {
    d := fCase3(cH, uH, fpH, metaBuf, dictH, fid, vBuf, eBuf, pBuf, outBuf)
    return 0
  } else {
    eNew := r - 1
    yV := fOtherEnd(cH, eNew, xV)
    pr := fParLookup(dictH, xV, yV)
    if pr == 0 {
      d := fExtend(cH, uH, fpH, metaBuf, dictH, fid, eNew, xV, yV, col2, vBuf, eBuf, pBuf, outBuf)
      return 0
    } else {
      ePar := pr - 1
      d := fHit(cH, uH, fpH, metaBuf, dictH, fid, eNew, ePar, xV, vBuf, eBuf, pBuf, outBuf)
      return 0
    }
  }
}

structure MultiUpdatePathStepCtx where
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
  xV : ℕ
  col : ℕ
  col2 : ℕ
  cap : ℕ

structure MultiUpdatePathStepPre (x : MultiUpdatePathStepCtx) : Prop where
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
  PF_min : ∀ G' ∈ x.st.ℱ, (x.st.pref x.F).length ≤ (x.st.pref G').length
  xV_eq : x.xV = pathEnd x.G x.F.center (x.st.pref x.F)
  col_eq : x.col = if (x.st.pref x.F).length % 2 = 0 then multiRepeatColor x.F else x.F.prime
  col2_eq : x.col2 = if ((x.st.pref x.F).length + 1) % 2 = 0 then multiRepeatColor x.F else x.F.prime

def multiUpdatePathStepSpec (w : ℕ) : OSpec DictState MultiUpdatePathStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.xV, x.col, x.col2, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathStepPre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.xV, x.col, x.col2, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

/-- Step dispatcher for multigraph Algorithm 5 (`Update-Path`).

Departure from the paper: At entry to `Update-Path(F)`, `multiUpdatePathStepProg` queries
`colEdgeOfColor(xV, col)` and branches on `r == 0` directly into `multiUpdatePathCase3Prog` when
`P_F` is already maximal, instead of assuming `Vizing-Path(F)` always has an `L`-th edge. See
`corrections/paper.md`, "`Update-Path`, a path that is already maximal". -/
theorem multiUpdatePathStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEdgeOfColor fOtherEnd fParLookup fCase3 fExtend fHit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathStepProg fEdgeOfColor fOtherEnd fParLookup fCase3 fExtend fHit))
    (isPriv : ℕ → Bool)
    (hEdgeOfColor : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hParLookup : OMeets (rdictOracle w dp isPriv) w p fParLookup
      ((parLookupSpec w).withCost fun _ _ => 35))
    (hCase3 : OMeets (rdictOracle w dp isPriv) w p fCase3
      ((multiUpdatePathCase3Spec w).withCost fun x _ =>
        10775 * x.degBound + 5200 * x.μ + 5760 * x.st.L + 15700))
    (hExtend : OMeets (rdictOracle w dp isPriv) w p fExtend
      ((multiUpdatePathExtendSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 400
        else 10775 * x.degBound + 5200 * x.μ + 5760 * x.st.L + 16200))
    (hHit : OMeets (rdictOracle w dp isPriv) w p fHit
      ((multiUpdatePathHitSpec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31300)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathStepSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 600
        else 21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31600) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hWc : ColoringWordOk w x.cCfg := by assumption
  have hinv := hPre.inv; have h75 := hinv.inv75
  have hF := (h75.uAvoiding x.F hPre.F_mem).1; have hF_nt := hinv.nonTrivial x.F hPre.F_mem
  have hxV_lt : x.xV < x.cCfg.n := hPre.xV_eq ▸ pathEnd_lt_n_of_multiInv hinv hends_lt hPre.F_mem
  obtain ⟨⟨hcol1, hcol2⟩, hmiss_col, hnext_col⟩ :=
    nextEdge_spec_of_multiVizingPath hinv.isPartial hF hF_nt
      (h75.pref_is_prefix x.F hPre.F_mem).1 (h75.pref_is_prefix x.F hPre.F_mem).2
  rw [← hPre.col_eq] at hcol1 hcol2 hmiss_col hnext_col
  rw [← hPre.xV_eq] at hmiss_col hnext_col
  sep_step from (x.cCfg, x.G, x.st.χ) with hr0 hr1
  sep_step
  · -- `r == 0`: pre-maximal branch → Case 3
    have hmax : (x.st.pref x.F).length = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length :=
      hmiss_col.mp (hr0.mp hcond)
    have hS_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
      intro e₁ h1 e₂ h2 hpeq; by_contra hne
      exact parDict_ends_disj_of_multiReduceInv hinv h1 h2 hne hpeq
    let c3Ctx : MultiUpdatePathCase3Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
       x.prefDS, x.fb, x.lb, x.fid, x.F, x.cap⟩
    have hc3Pre : MultiUpdatePathCase3Pre c3Ctx :=
      ⟨hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hinv.isPartial, h75, hinv.matchesUEdges,
       hinv.nonTrivial, hinv.pref_le_L, hS_inj, hPre.pref_ag, hPre.meta_nt,
       hPre.fid_lt, hPre.fid_some, hPre.F_mem, hmax⟩
    sep_step from c3Ctx with hPar' hpref' hsub' hkeep'
    dsimp only [c3Ctx] at hPar' hpref' hsub' hkeep' ⊢
    have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 =
        (multiUpdatePathCase3 x.G x.cCfg.κ x.st x.F).1 := by
      unfold multiUpdatePath; simp only [hmax, lt_irrefl, ↓reduceDIte]
    have hnot_mem : x.F ∉ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
      rw [hst'_eq]; exact multiUpdatePath_F_not_mem_of_case3
    simp only [hnot_mem, ↓reduceIte]
    rw [hst'_eq]
    sep_step
  · -- `r != 0`: `eNew = r - 1`
    have hr_pos : 0 < r := by omega
    obtain ⟨heNew_mem, hxV_in, hcol_eNew⟩ := (hr1 (r - 1)).mp (by omega)
    obtain ⟨hnext, heNew_eq⟩ := hnext_col (r - 1) heNew_mem hxV_in hcol_eNew
    have heNew_lt : r - 1 < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ heNew_mem)
    sep_step
    sep_step from (x.cCfg, x.G, x.st.χ, ds) with hend_eNew hyV_lt _
    have hkey_lt : 4 * min x.xV yV + 2 < 2 ^ w := by
      have := hWc.key_lt; have := Nat.min_le_left x.xV yV; omega
    have hval_lt : ∀ val, ds (keyPar x.xV yV) = some val → val + 1 < 2 ^ w := by
      intro val hval
      have hmemS := (hPar.lookup_some hval).1
      have hlt : val < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ mem_edges_of_mem_S hinv hmemS)
      have := hWc.m_lt; omega
    sep_step from (x.xV, yV) with hpr0 hpr1
    obtain ⟨hpar_none_iff, hpar_some_imp⟩ := parLookup_spec_of_multiReduceInv hinv hPar hend_eNew
    sep_step
    · -- `pr == 0`: no parallel edge in `S` → `multiUpdatePathExtendProg`
      have hno_par : findParallelInS x.G x.st.ℱ x.st.pref (r - 1) = none :=
        hpar_none_iff.mp (hpr0.mp hcond_1)
      let extCtx : MultiUpdatePathExtendCtx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
         x.prefDS, x.fb, x.lb, x.fid, x.F, r - 1, x.xV, yV, x.col2, x.cap⟩
      have hextPre : MultiUpdatePathExtendPre extCtx :=
        ⟨hPre.mode_multi, hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hinv, hPre.pref_ag, hPre.meta_nt,
         hPre.fid_lt, hPre.fid_some, hPre.F_mem, hPre.PF_len, hnext, heNew_eq.symm,
         hPre.xV_eq, hend_eNew, hPre.col2_eq, hno_par⟩
      sep_step from extCtx with hPar' hpref' hsub' hkeep'
      dsimp only [extCtx] at hPar' hpref' hsub' hkeep' ⊢
      by_cases hmem : x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ <;>
        simp only [hmem, ↓reduceIte] <;> sep_step
    · -- `pr != 0`: parallel collision → `multiUpdatePathHitProg`
      have hpr_pos : 0 < pr := by omega
      have hds_some : ds (keyPar x.xV yV) = some (pr - 1) := (hpr1 (pr - 1)).mp (by omega)
      obtain ⟨hePar_S, F', _, _, hePar_par, hfind_some⟩ := hpar_some_imp (pr - 1) hds_some
      sep_step
      let hitCtx : MultiUpdatePathHitCtx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
         x.prefDS, x.fb, x.lb, x.fid, x.F, r - 1, pr - 1, x.xV, x.cap⟩
      have hhitPre : MultiUpdatePathHitPre hitCtx :=
        ⟨hPre.fp_m, hPre.deg_le, hPre.cap_ge, hinv, hPre.pref_ag, hPre.meta_nt,
         hPre.fid_lt, hPre.fid_some, hPre.F_mem, hPre.PF_len, hPre.PF_min,
         hnext, heNew_eq.symm, hPre.xV_eq, hePar_S, hePar_par⟩
      sep_step from hitCtx with hPar' hpref' hsub' hkeep'
      dsimp only [hitCtx] at hPar' hpref' hsub' hkeep' ⊢
      have hnot_mem : x.F ∉ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ :=
        multiUpdatePath_F_not_mem_of_hit hnext (heNew_eq ▸ hfind_some)
      simp only [hnot_mem, ↓reduceIte]
      sep_step

/-- **Multigraph Algorithm 5 (`Update-Path(F)`):** reads `(k, xV, alpha, vCol)` from
`multiFanPoolDS`, selects `(col, col2)` by `k % 2`, and dispatches via `multiUpdatePathStepProg`. -/
wram_def multiUpdatePathProg (fReadField fReadMeta fStep : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, vBuf, eBuf, pBuf, outBuf) {
  k := fReadField(fpH, fid, 8)
  xV := fReadField(fpH, fid, 9)
  alpha := fReadField(fpH, fid, 2)
  vCol := fReadMeta(metaBuf, fid, 0)
  par := k % 2
  if par == 0 {
    d := fStep(cH, uH, fpH, metaBuf, dictH, fid, xV, vCol, alpha, vBuf, eBuf, pBuf, outBuf)
    return 0
  } else {
    d := fStep(cH, uH, fpH, metaBuf, dictH, fid, xV, alpha, vCol, vBuf, eBuf, pBuf, outBuf)
    return 0
  }
}

structure MultiUpdatePathCtx where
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
  cap : ℕ

structure MultiUpdatePathPre (x : MultiUpdatePathCtx) : Prop where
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
  PF_min : ∀ G' ∈ x.st.ℱ, (x.st.pref x.F).length ≤ (x.st.pref G').length

def multiUpdatePathSpec (w : ℕ) : OSpec DictState MultiUpdatePathCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathPre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

/-- Top-level WordRAM wrapper for multigraph Algorithm 5 (`Update-Path`): reads fan metadata and
dispatches to `multiUpdatePathStepProg`.

Departure from the paper: Dispatches directly to Case 3 when `P_F` is already maximal at entry
rather than assuming `Vizing-Path(F)` always has an `L`-th edge, and runs the repaired
`multiVizingAt` truncation in Case 1. See `corrections/paper.md`, "`Update-Path`, a path that is
already maximal" and "`Update-Path`, Case 1". -/
theorem multiUpdatePathProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fReadMeta fStep : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathProg fReadField fReadMeta fStep))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hReadMeta : OMeets (rdictOracle w dp isPriv) w p fReadMeta
      (((multiFanReadMetaSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hStep : OMeets (rdictOracle w dp isPriv) w p fStep
      ((multiUpdatePathStepSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 600
        else 21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31600)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathSpec w).withCost fun x _ =>
        if x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 900
        else 21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 32000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  have hfid_lt := hPre.fid_lt
  have hPF_eq := hPre.pref_ag x.F hPre.F_mem
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.st.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hPre.fid_some]
  have hp_eq : pPref (toPoolFan x.F) = x.st.pref x.F := (hM.pref_eq x.F hPre.F_mem).trans hPF_eq
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr8
  have hk_eq : k = (x.st.pref x.F).length := by
    simpa [hp_eq] using (hr8 (toPoolFan x.F) hpool_map).2.2.2.2.2.2.2.1 rfl
  subst hk_eq
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr9
  have hxV_eq : xV = pathEnd x.G x.F.center (x.st.pref x.F) := by
    simpa [hp_eq, toPoolFan_center] using (hr9 (toPoolFan x.F) hpool_map).2.2.2.2.2.2.2.2.1 rfl
  subst hxV_eq
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := by
    simpa [toPoolFan] using (hr2 (toPoolFan x.F) hpool_map).2.2.1 rfl
  subst hα_eq
  sep_apply multiFanPoolDS_intro hM
  have hfid_some := hPre.fid_some
  sep_step from (fpH, x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, x.F, 0) with hmeta0
  have hvCol_eq : vCol = multiRepeatColor x.F := by
    simp only [↓reduceIte, hPre.meta_nt x.F hPre.F_mem] at hmeta0; exact hmeta0
  subst hvCol_eq
  sep_step; subst hpar
  sep_step
  · -- `(st.pref F).length % 2 == 0`
    have hev : (x.st.pref x.F).length % 2 = 0 := hcond
    have hodd : ((x.st.pref x.F).length + 1) % 2 ≠ 0 := by omega
    let sCtx : MultiUpdatePathStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
       x.prefDS, x.fb, x.lb, x.fid, x.F, pathEnd x.G x.F.center (x.st.pref x.F),
       multiRepeatColor x.F, x.F.prime, x.cap⟩
    have hsPre : MultiUpdatePathStepPre sCtx :=
      ⟨hPre.mode_multi, hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hPre.inv, hPre.pref_ag, hPre.meta_nt,
       hPre.fid_lt, hPre.fid_some, hPre.F_mem, hPre.PF_len, hPre.PF_min, rfl,
       by simp [sCtx, hev], by simp [sCtx, hodd]⟩
    sep_step from sCtx with hPar' hpref' hsub' hkeep'
    dsimp only [sCtx] at hPar' hpref' hsub' hkeep' ⊢
    by_cases hmem : x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ <;>
      simp only [hmem, ↓reduceIte] <;> sep_step
  · -- `(st.pref F).length % 2 != 0`
    have hodd : (x.st.pref x.F).length % 2 ≠ 0 := hcond
    have hev : ((x.st.pref x.F).length + 1) % 2 = 0 := by omega
    let sCtx : MultiUpdatePathStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, x.st, x.idMap, x.fanMap, x.fMeta,
       x.prefDS, x.fb, x.lb, x.fid, x.F, pathEnd x.G x.F.center (x.st.pref x.F),
       x.F.prime, multiRepeatColor x.F, x.cap⟩
    have hsPre : MultiUpdatePathStepPre sCtx :=
      ⟨hPre.mode_multi, hPre.fp_m, hPre.fp_n, hPre.deg_le, hPre.cap_ge, hPre.inv, hPre.pref_ag, hPre.meta_nt,
       hPre.fid_lt, hPre.fid_some, hPre.F_mem, hPre.PF_len, hPre.PF_min, rfl,
       by simp [sCtx, hodd], by simp [sCtx, hev]⟩
    sep_step from sCtx with hPar' hpref' hsub' hkeep'
    dsimp only [sCtx] at hPar' hpref' hsub' hkeep' ⊢
    by_cases hmem : x.F ∈ (multiUpdatePath x.G x.cCfg.κ x.st x.F).1.ℱ <;>
      simp only [hmem, ↓reduceIte] <;> sep_step

end Vizing.MultiConstructProg
