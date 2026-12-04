module

public import Vizing.DS9.UCompOps
public import Vizing.MultiConstructProg.UpdatePathCase3Prog
public import Vizing.MultiConstructProg.UpdatePathCase2Model

/-!
# Multigraph `Update-Path` Cases 2 and 2' (`Vizing/MultiConstructProg/UpdatePathCase2Prog.lean`)

Implements and verifies the shared two-fan activation/removal core and Cases 2 and 2' of
multigraph Algorithm 5 (`Update-Path`, Appendix A.3 / Section 7.2):

* `twoMultiFanActivateAndRemoveProg` (`OMeets`, `5200 * (r₁.2 + r₂.2) + 250 * (|F| + |F'|) +
  280 * (|pref F| + |pref F'|) + 12400`): shared 4-call core that activates `F` and `F'` via
  `multiVizingAtFanProg` (zeroing `outBuf[0]`) and removes both via `removeMultiFanFullProg`.
* `multiUpdatePathCase2Prog` (`OMeets`, `21300 * degBound + 10400 * μ + 10960 * st.L + 26000`):
  opposite-orientation exact collision (`e' = e_new`).
* `multiUpdatePathCase2PrimeProg` (`OMeets`, `21300 * degBound + 10400 * μ + 10960 * st.L + 31100`):
  **new multigraph Case 2'** (parallel-edge collision `e' ≠ e_new`, `G.ends e' = G.ends e_new`,
  Appendix A.3).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

private theorem assn_free_two_c2 (a : ℕ) :
    Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_one]

/-! ### `twoMultiFanActivateAndRemoveProg`: shared core for Cases 1, 2, 2' -/

/-- Activate `fid` and `fid2` via `multiVizingAtFanProg` (zeroing `outBuf[0]` after each call)
and remove both fans, their u-edges, and their prefix paths via `removeMultiFanFullProg`. -/
wram_def twoMultiFanActivateAndRemoveProg (fVizingAtFan fRemoveFull : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, fid2, vBuf, eBuf, pBuf, outBuf) {
  d1 := fVizingAtFan(cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf, outBuf)
  mem[outBuf] := 0
  d2 := fVizingAtFan(cH, uH, fpH, metaBuf, fid2, vBuf, eBuf, pBuf, outBuf)
  mem[outBuf] := 0
  d3 := fRemoveFull(cH, uH, fpH, metaBuf, dictH, fid)
  d4 := fRemoveFull(cH, uH, fpH, metaBuf, dictH, fid2)
  return 0
}

structure TwoMultiFanCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  prefDS : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  fid2 : ℕ
  F : MultiVizingFan ℕ ℕ
  F' : MultiVizingFan ℕ ℕ
  eF : UEdge ℕ ℕ
  eF' : UEdge ℕ ℕ
  cap : ℕ

structure TwoMultiFanPre (x : TwoMultiFanCtx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  F_ne : x.F ≠ x.F'
  fid_ne : x.fid ≠ x.fid2
  fid_lt : x.fid < x.fpCfg.m
  fid2_lt : x.fid2 < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fid2_some : x.fanMap x.fid2 = some x.F'
  vPre1 : MultiVizingAtFanPre
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.S, x.fb, x.lb, x.fid, x.F, x.cap⟩
  vPre2 : MultiVizingAtFanPre
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, (multiVizingAt x.G x.cCfg.κ x.χ x.F).1, x.U, x.idMap,
     x.ℱ, x.fanMap, x.fMeta, x.prefDS, x.S, x.fb, x.lb, x.fid2, x.F', x.cap⟩
  fan_edge1 : EdgeGraph.IsMultiVizingFanOfUEdge x.F x.eF
  eF_lt : x.eF.edge < x.cCfg.m
  fan_edge2 : EdgeGraph.IsMultiVizingFanOfUEdge x.F' x.eF'
  eF'_lt : x.eF'.edge < x.cCfg.m
  pref1_sub : (x.prefDS x.F).toFinset ⊆ x.S
  pref2_sub : (x.prefDS x.F').toFinset ⊆ x.S
  pref_disj : Disjoint (x.prefDS x.F).toFinset (x.prefDS x.F').toFinset
  ends_inj : ∀ e₁ ∈ x.S, ∀ e₂ ∈ x.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂

def twoMultiFanSpec (w : ℕ) : OSpec DictState TwoMultiFanCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, vBuf, eBuf, pBuf, outBuf] ∧
        TwoMultiFanPre x ∧ ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.prefDS x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let χ₂ := (multiVizingAt x.G x.cCfg.κ x.χ x.F).1
      let χ₃ := (multiVizingAt x.G x.cCfg.κ χ₂ x.F').1
      let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge x.U x.F) x.F'
      let ℱ₁ := (x.ℱ.erase x.F).erase x.F'
      let S₁ := x.S \ ((x.prefDS x.F).toFinset ∪ (x.prefDS x.F').toFinset)
      let fanMap' := Function.update (Function.update x.fanMap x.fid none) x.fid2 none
      let prefDS' := Function.update (Function.update x.prefDS x.F []) x.F' []
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G S₁ ds'⌝ *
      coloringDS w cH x.cCfg x.G χ₃ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ₃ U₁ idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱ₁ fanMap' x.fMeta prefDS' S₁ x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

private theorem finset_sdiff_sdiff {α : Type*} [DecidableEq α] (a b c : Finset α) :
    (a \ b) \ c = a \ (b ∪ c) := by
  ext e; simp [not_or, and_assoc]

theorem twoMultiFanActivateAndRemoveProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fVizingAtFan fRemoveFull : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (twoMultiFanActivateAndRemoveProg fVizingAtFan fRemoveFull))
    (isPriv : ℕ → Bool)
    (hVizingAtFan : OMeets (rdictOracle w dp isPriv) w p fVizingAtFan
      ((multiVizingAtFanSpec w).withCost fun x _ =>
        5200 * (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 + 125 * x.F.leaves.length + 3450))
    (hRemoveFull : OMeets (rdictOracle w dp isPriv) w p fRemoveFull
      ((removeMultiFanFullSpec w).withCost fun x _ =>
        125 * x.F.leaves.length + 280 * (x.prefDS x.F).length + 2650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((twoMultiFanSpec w).withCost fun x _ =>
        let r₁ := multiVizingAt x.G x.cCfg.κ x.χ x.F
        let r₂ := multiVizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * (r₁.2 + r₂.2) + 250 * (x.F.leaves.length + x.F'.leaves.length) +
          280 * ((x.prefDS x.F).length + (x.prefDS x.F').length) + 12400) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  set χ₁ := (multiVizingAt x.G x.cCfg.κ x.χ x.F).1
  set χ₂ := (multiVizingAt x.G x.cCfg.κ χ₁ x.F').1
  let vCtx1 : MultiVizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.S, x.fb, x.lb, x.fid, x.F, x.cap⟩
  have hvPre1 : MultiVizingAtFanPre vCtx1 := hPre.vPre1
  sep_step from vCtx1 with hpres1 _
  dsimp only [vCtx1] at hpres1 ⊢
  have hPar1 : ParDictInv x.G x.S ds_1 := ParDictInv.of_preservesNonPhi hpres1 hPar
  sep_step
  sep_apply (assn_free_two_c2 outBuf).symm
  let vCtx2 : MultiVizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.U, x.idMap,
     x.ℱ, x.fanMap, x.fMeta, x.prefDS, x.S, x.fb, x.lb, x.fid2, x.F', x.cap⟩
  have hvPre2 : MultiVizingAtFanPre vCtx2 := hPre.vPre2
  sep_step from vCtx2 with hpres2 _
  dsimp only [vCtx2] at hpres2 ⊢
  have hPar2 : ParDictInv x.G x.S ds_2 := ParDictInv.of_preservesNonPhi hpres2 hPar1
  sep_step
  sep_apply (assn_free_two_c2 outBuf).symm
  let rCtx1 : RemoveMultiFanFullCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₂,
     x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta, x.prefDS, x.S, x.fb, x.lb, x.fid, x.F, x.eF⟩
  have hrPre1 : RemoveMultiFanFullPre rCtx1 :=
    ⟨hPre.fp_m, hPre.fid_lt, hPre.fid_some, hPre.fan_edge1, hPre.eF_lt, hPre.pref1_sub, hPre.ends_inj⟩
  sep_step from rCtx1 with hPar3
  dsimp only [rCtx1] at hPar3 ⊢
  have hpref2_eq : Function.update x.prefDS x.F [] x.F' = x.prefDS x.F' :=
    Function.update_of_ne hPre.F_ne.symm _ _
  let rCtx2 : RemoveMultiFanFullCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₂,
     eraseMultiFanUEdge x.U x.F, idMap', x.ℱ.erase x.F, Function.update x.fanMap x.fid none,
     x.fMeta, Function.update x.prefDS x.F [], x.S \ (x.prefDS x.F).toFinset, x.fb, x.lb,
     x.fid2, x.F', x.eF'⟩
  have hrPre2 : RemoveMultiFanFullPre rCtx2 :=
    ⟨hPre.fp_m, hPre.fid2_lt,
     by dsimp only [rCtx2]; rw [Function.update_of_ne hPre.fid_ne.symm]; exact hPre.fid2_some,
     hPre.fan_edge2, hPre.eF'_lt,
     by dsimp only [rCtx2]; rw [hpref2_eq]
        exact fun e he => Finset.mem_sdiff.mpr ⟨hPre.pref2_sub he, Finset.disjoint_right.mp hPre.pref_disj he⟩,
     fun e₁ h1 e₂ h2 => hPre.ends_inj e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1⟩
  sep_step from rCtx2 with hPar4
  dsimp only [rCtx2] at hPar4 ⊢
  rw [hpref2_eq, finset_sdiff_sdiff] at hPar4 ⊢
  sep_step

/-! ### `multiUpdatePathCase2Prog`: opposite-orientation exact collision (`e' = e_new`) -/

/-- Case 2 of multigraph `Update-Path`: uncolor `eNew` and run `twoMultiFanActivateAndRemoveProg`. -/
wram_def multiUpdatePathCase2Prog (fUColSet fTwoFan : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, vBuf, eBuf, pBuf, outBuf) {
  d1 := fUColSet(cH, uH, eNew, 0)
  d2 := fTwoFan(cH, uH, fpH, metaBuf, dictH, fid, fid2, vBuf, eBuf, pBuf, outBuf)
  return 0
}

structure MultiUpdatePathCase2Ctx where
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
  cap : ℕ

structure MultiUpdatePathCase2Pre (x : MultiUpdatePathCase2Ctx) : Prop where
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
  PF_min : (x.st.pref x.F).length ≤ (x.st.pref x.F').length
  eNew_in_PF' : x.eNew ∈ x.st.pref x.F'
  diff_orient : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[
      (x.st.pref x.F').idxOf x.eNew]? ≠ some (pathEnd x.G x.F.center (x.st.pref x.F))

def multiUpdatePathCase2Spec (w : ℕ) : OSpec DictState MultiUpdatePathCase2Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathCase2Pre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

theorem multiUpdatePathCase2Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUColSet fTwoFan : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathCase2Prog fUColSet fTwoFan))
    (isPriv : ℕ → Bool)
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hTwoFan : OMeets (rdictOracle w dp isPriv) w p fTwoFan
      ((twoMultiFanSpec w).withCost fun x _ =>
        let r₁ := multiVizingAt x.G x.cCfg.κ x.χ x.F
        let r₂ := multiVizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * (r₁.2 + r₂.2) + 250 * (x.F.leaves.length + x.F'.leaves.length) +
          280 * ((x.prefDS x.F).length + (x.prefDS x.F').length) + 12400)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathCase2Spec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 26000) := by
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
  have hfid_ne : x.fid ≠ x.fid2 := by
    intro h; have h1 := hPre.fid_some; rw [h, hPre.fid2_some] at h1
    exact hPre.F_ne (Option.some.inj h1.symm)
  have heNew_in' : (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext ∈ x.st.pref x.F' :=
    hPre.eNew_eq ▸ hPre.eNew_in_PF'
  have hdiff' : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[
      (x.st.pref x.F').idxOf ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext)]? ≠
      some (pathEnd x.G x.F.center (x.st.pref x.F)) := hPre.eNew_eq ▸ hPre.diff_orient
  obtain ⟨heNew_mem, ⟨hc1_not, hF1, hF1_nt⟩, ⟨hc2_not, hF2, hF2_nt⟩, hr1_le, hr2_le, hF_len, hF'_len⟩ :=
    multiUpdatePathCase2_setup hPre.deg_le hinv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
      hPre.PF_min heNew_in' hdiff'
  have heNew_mem' : x.eNew ∈ x.G.edges := hPre.eNew_eq.symm ▸ heNew_mem
  have heNew_lt : x.eNew < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ heNew_mem')
  have hPF_eq := hPre.pref_ag x.F hPre.F_mem
  have hPF'_eq := hPre.pref_ag x.F' hPre.F'_mem
  have hPF_le_L : (x.st.pref x.F).length ≤ x.st.L := hinv.pref_le_L x.F hPre.F_mem
  have hPF'_le_L : (x.st.pref x.F').length ≤ x.st.L := hinv.pref_le_L x.F' hPre.F'_mem
  have hS_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hpeq; by_contra hne
    exact parDict_ends_disj_of_multiReduceInv hinv h1 h2 hne hpeq
  set χ₁ := Function.update x.st.χ ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) none
  -- Step 1: `uColSet(cH, uH, eNew, 0)`
  sep_step from (x.cCfg, x.uCfg, x.G, x.st.χ, x.st.U, x.idMap) with hpres1
  simp only [↓reduceIte, hPre.eNew_eq]
  have hPar1 : ParDictInv x.G x.st.S ds_1 := ParDictInv.of_preservesNonPhi hpres1 hPar
  -- Step 2: `twoMultiFanActivateAndRemoveProg`
  let tCtx : TwoMultiFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.fid2, x.F, x.F', eF, eF', x.cap⟩
  have hχ₁_col : x.G.IsPartialColoring x.cCfg.κ χ₁ := hinv.isPartial.update_none _
  have hvPre1 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
       x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.F, x.cap⟩ :=
    multiVizingAtFanPre_of_agree hχ₁_col hF1 hF1_nt hPre.fid_lt hPre.fid_some
      (hPre.meta_nt x.F hPre.F_mem) hu_lt (le_trans hF_len hPre.cap_ge)
      (fun l hl => hF1.leaf_colors_miss l hl) (fun h => absurd h hc1_not) (fun _ => ⟨fun _ _ => rfl, rfl⟩)
  have hχ₂_col : x.G.IsPartialColoring x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 := by
    have hmv : multiVizingAt x.G x.cCfg.κ χ₁ x.F = x.G.multiVizing x.cCfg.κ χ₁ x.F := by
      simp only [multiVizingAt, hc1_not, ↓reduceIte]
    rw [hmv]; exact (x.G.multiVizing_spec hχ₁_col hF1).1.1
  have hvPre2 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1, x.st.U, x.idMap,
       x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, x.fid2, x.F', x.cap⟩ :=
    multiVizingAtFanPre_of_agree hχ₂_col hF2 hF2_nt hPre.fid2_lt hPre.fid2_some
      (hPre.meta_nt x.F' hPre.F'_mem) hu'_lt (le_trans hF'_len hPre.cap_ge)
      (fun l hl => hF2.leaf_colors_miss l hl) (fun h => absurd h hc2_not) (fun _ => ⟨fun _ _ => rfl, rfl⟩)
  have htPre : TwoMultiFanPre tCtx :=
    ⟨hPre.fp_m, hPre.F_ne, hfid_ne, hPre.fid_lt, hPre.fid2_lt, hPre.fid_some, hPre.fid2_some,
     hvPre1, hvPre2, hFeF, heF_lt, hFeF', heF'_lt,
     by dsimp only [tCtx]; rw [hPF_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F_mem,
     by dsimp only [tCtx]; rw [hPF'_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F'_mem,
     by dsimp only [tCtx]; rw [hPF_eq, hPF'_eq]; exact h75.pref_edge_disjoint hPre.F_mem hPre.F'_mem hPre.F_ne,
     hS_inj⟩
  sep_step from tCtx with hPar2
  dsimp only [tCtx] at hPar2 ⊢
  rw [hPF_eq, hPF'_eq] at hPar2 ⊢
  have hfind : findParallelInS x.G x.st.ℱ x.st.pref
      ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) =
      some (x.F', (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) :=
    (findParallelInS_eq_some_iff h75.pref_not_parallel
      (fun _ hGm _ h1 _ h2 hp => hinv.pref_ends_inj hGm h1 h2 hp)).mpr ⟨hPre.F'_mem, heNew_in', rfl⟩
  have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 =
      ⟨(multiVizingAt x.G x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 x.F').1,
       eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F',
       (x.st.ℱ.erase x.F).erase x.F', x.st.L, x.st.pref,
       x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset),
       Function.update (Function.update x.st.removedAt x.F (some x.st.L)) x.F' (some x.st.L)⟩ := by
    unfold multiUpdatePath
    simp only [hPre.hnext, ↓reduceDIte, hfind, ↓reduceIte, hdiff', χ₁]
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

/-! ### `multiUpdatePathCase2PrimeProg`: new parallel-edge Case 2' (Appendix A.3) -/

/-- **New Case 2'** of multigraph `Update-Path` (Appendix A.3, `vizing-for-multi.tex:145`):
when `ePar ∈ P_{F'}` is parallel to `eNew` (`ePar ≠ eNew`, `G.ends ePar = G.ends eNew`), uncolor
`eNew` and `ePar`, run `twoMultiFanActivateAndRemoveProg`, and color `eNew ← α`. -/
wram_def multiUpdatePathCase2PrimeProg (fReadField fUColSet fTwoFan : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, fid2, eNew, ePar, vBuf, eBuf, pBuf, outBuf) {
  alpha := fReadField(fpH, fid, 2)
  d1 := fUColSet(cH, uH, eNew, 0)
  d2 := fUColSet(cH, uH, ePar, 0)
  d3 := fTwoFan(cH, uH, fpH, metaBuf, dictH, fid, fid2, vBuf, eBuf, pBuf, outBuf)
  d4 := fUColSet(cH, uH, eNew, alpha)
  return 0
}

structure MultiUpdatePathCase2PrimeCtx where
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
  ePar : ℕ
  cap : ℕ

structure MultiUpdatePathCase2PrimePre (x : MultiUpdatePathCase2PrimeCtx) : Prop where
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
  hnext : (x.st.pref x.F).length < (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  PF_len : (x.st.pref x.F).length + 1 = x.st.L
  PF_min : (x.st.pref x.F).length ≤ (x.st.pref x.F').length
  ePar_in_PF' : x.ePar ∈ x.st.pref x.F'
  ePar_ne : x.ePar ≠ x.eNew
  ePar_par : x.G.ends x.ePar = x.G.ends x.eNew

def multiUpdatePathCase2PrimeSpec (w : ℕ) : OSpec DictState MultiUpdatePathCase2PrimeCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, x.ePar, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathCase2PrimePre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, x.fid2, x.eNew, x.ePar, vBuf, eBuf, pBuf, outBuf] ∧
        r = 0 ∧ ParDictInv x.G st'.S ds' ∧
        (∀ G' ∈ st'.ℱ, prefDS' G' = st'.pref G') ∧
        (∀ fid G', fanMap' fid = some G' → x.fanMap fid = some G') ∧
        (∀ fid G', x.fanMap fid = some G' → G' ∈ st'.ℱ → fanMap' fid = some G')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

theorem multiUpdatePathCase2PrimeProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fUColSet fTwoFan : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiUpdatePathCase2PrimeProg fReadField fUColSet fTwoFan))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hUColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hTwoFan : OMeets (rdictOracle w dp isPriv) w p fTwoFan
      ((twoMultiFanSpec w).withCost fun x _ =>
        let r₁ := multiVizingAt x.G x.cCfg.κ x.χ x.F
        let r₂ := multiVizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * (r₁.2 + r₂.2) + 250 * (x.F.leaves.length + x.F'.leaves.length) +
          280 * ((x.prefDS x.F).length + (x.prefDS x.F').length) + 12400)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathCase2PrimeSpec w).withCost fun x _ =>
        21300 * x.degBound + 10400 * x.μ + 10960 * x.st.L + 31100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hinv := hPre.inv; have h75 := hinv.inv75
  have hF := (h75.uAvoiding x.F hPre.F_mem).1; have hF' := (h75.uAvoiding x.F' hPre.F'_mem).1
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
  have hePar_ne' : x.ePar ≠ (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext :=
    hPre.eNew_eq ▸ hPre.ePar_ne
  have hePar_par' : x.G.ends x.ePar =
      x.G.ends ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) :=
    hPre.eNew_eq ▸ hPre.ePar_par
  obtain ⟨hF_ne, heNew_mem, hePar_mem, ⟨hc1_not, hmv1_eq, hF1, hF1_nt⟩,
    ⟨hc2_not, hmv2_eq, hF2, hF2_nt⟩, heNew_none3, hα1, hα2, hmiss_α, hr1_le, hr2_le, hF_len, hF'_len⟩ :=
    multiUpdatePathCase2Prime_setup hPre.deg_le hinv hPre.F_mem hPre.F'_mem hPre.hnext
      hPre.PF_len hPre.PF_min hPre.ePar_in_PF' hePar_ne' hePar_par'
  have hfid_lt := hPre.fid_lt
  have hfid_ne : x.fid ≠ x.fid2 := by
    intro h; have h1 := hPre.fid_some; rw [h, hPre.fid2_some] at h1
    exact hF_ne (Option.some.inj h1.symm)
  have heNew_mem' : x.eNew ∈ x.G.edges := hPre.eNew_eq.symm ▸ heNew_mem
  have heNew_lt : x.eNew < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ heNew_mem')
  have hePar_lt : x.ePar < x.cCfg.m := Finset.mem_range.mp (hE_eq ▸ hePar_mem)
  have hPF_eq := hPre.pref_ag x.F hPre.F_mem
  have hPF'_eq := hPre.pref_ag x.F' hPre.F'_mem
  have hPF_le_L : (x.st.pref x.F).length ≤ x.st.L := hinv.pref_le_L x.F hPre.F_mem
  have hPF'_le_L : (x.st.pref x.F').length ≤ x.st.L := hinv.pref_le_L x.F' hPre.F'_mem
  have hS_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := by
    intro e₁ h1 e₂ h2 hpeq; by_contra hne
    exact parDict_ends_disj_of_multiReduceInv hinv h1 h2 hne hpeq
  set χ₁ := Function.update
    (Function.update x.st.χ ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) none)
    x.ePar none
  -- Step 1: read `alpha := fReadField(fpH, fid, 2)`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta x.prefDS x.st.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.st.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap x.fid = some (toPoolFan x.F) := by simp [poolMap, hPre.fid_some]
  sep_step from (x.fpCfg, x.G, poolSet x.st.ℱ, poolMap x.fanMap, pPref, x.st.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := by
    simpa [toPoolFan] using (hr2 (toPoolFan x.F) hpool_map).2.2.1 rfl
  subst hα_eq
  sep_apply multiFanPoolDS_intro hM
  -- Step 2 & 3: uncolor `eNew` and `ePar`
  sep_step from (x.cCfg, x.uCfg, x.G, x.st.χ, x.st.U, x.idMap) with hpres1
  simp only [↓reduceIte, hPre.eNew_eq]
  have hPar1 : ParDictInv x.G x.st.S ds_1 := ParDictInv.of_preservesNonPhi hpres1 hPar
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update x.st.χ ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) none,
      x.st.U, x.idMap) with hpres2
  simp only [↓reduceIte]
  have hPar2 : ParDictInv x.G x.st.S ds_2 := ParDictInv.of_preservesNonPhi hpres2 hPar1
  -- Step 4: `twoMultiFanActivateAndRemoveProg`
  have hχ₁_col : x.G.IsPartialColoring x.cCfg.κ χ₁ := (hinv.isPartial.update_none _).update_none _
  have hχ₂_col : x.G.IsPartialColoring x.cCfg.κ (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1 := by
    rw [hmv1_eq]; exact (x.G.multiVizing_spec hχ₁_col hF1).1.1
  let tCtx : TwoMultiFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.fid2, x.F, x.F', eF, eF', x.cap⟩
  have hvPre1 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, χ₁, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
       x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.F, x.cap⟩ :=
    multiVizingAtFanPre_of_agree hχ₁_col hF1 hF1_nt hPre.fid_lt hPre.fid_some
      (hPre.meta_nt x.F hPre.F_mem) hu_lt (le_trans hF_len hPre.cap_ge)
      (fun l hl => hF1.leaf_colors_miss l hl) (fun h => absurd h hc1_not) (fun _ => ⟨fun _ _ => rfl, rfl⟩)
  have hvPre2 : MultiVizingAtFanPre
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, (multiVizingAt x.G x.cCfg.κ χ₁ x.F).1, x.st.U, x.idMap,
       x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, x.fid2, x.F', x.cap⟩ :=
    multiVizingAtFanPre_of_agree hχ₂_col (hmv1_eq ▸ hF2) (hmv1_eq ▸ hF2_nt) hPre.fid2_lt hPre.fid2_some
      (hPre.meta_nt x.F' hPre.F'_mem) hu'_lt (le_trans hF'_len hPre.cap_ge)
      (fun l hl => (hmv1_eq ▸ hF2).leaf_colors_miss l hl) (fun h => absurd h (hmv1_eq ▸ hc2_not))
      (fun _ => ⟨fun _ _ => rfl, rfl⟩)
  have htPre : TwoMultiFanPre tCtx :=
    ⟨hPre.fp_m, hF_ne, hfid_ne, hPre.fid_lt, hPre.fid2_lt, hPre.fid_some, hPre.fid2_some,
     hvPre1, hvPre2, hFeF, heF_lt, hFeF', heF'_lt,
     by dsimp only [tCtx]; rw [hPF_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F_mem,
     by dsimp only [tCtx]; rw [hPF'_eq, h75.S_eq_union]
        exact Finset.subset_biUnion_of_mem (fun G' => (x.st.pref G').toFinset) hPre.F'_mem,
     by dsimp only [tCtx]; rw [hPF_eq, hPF'_eq]; exact h75.pref_edge_disjoint hPre.F_mem hPre.F'_mem hF_ne,
     hS_inj⟩
  sep_step from tCtx with hPar3
  dsimp only [tCtx] at hPar3 ⊢
  rw [hPF_eq, hPF'_eq] at hPar3 ⊢
  rw [hmv1_eq, hmv2_eq]
  -- Step 5: `uColSet(cH, uH, eNew, alpha)`
  have hα_ne0 : x.F.prime ≠ 0 := by omega
  have hmiss_α' : 1 ≤ x.F.prime →
      (x.G.multiVizing x.cCfg.κ (x.G.multiVizing x.cCfg.κ χ₁ x.F).1 x.F').1
        ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) ≠ some x.F.prime →
      ∀ z ∈ x.G.ends ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext),
        x.F.prime ∈ x.G.miss x.cCfg.κ
          (x.G.multiVizing x.cCfg.κ (x.G.multiVizing x.cCfg.κ χ₁ x.F).1 x.F').1 z :=
    fun _ _ => hmiss_α
  sep_step from (x.cCfg, x.uCfg, x.G,
      (x.G.multiVizing x.cCfg.κ (x.G.multiVizing x.cCfg.κ χ₁ x.F).1 x.F').1,
      eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F', idMap') with hpres4
  simp only [hα_ne0, ↓reduceIte]
  have hPar4 : ParDictInv x.G (x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset)) ds_4 :=
    ParDictInv.of_preservesNonPhi hpres4 hPar3
  have hfind : findParallelInS x.G x.st.ℱ x.st.pref
      ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) =
      some (x.F', x.ePar) :=
    (findParallelInS_eq_some_iff h75.pref_not_parallel
      (fun _ hGm _ h1 _ h2 hp => hinv.pref_ends_inj hGm h1 h2 hp)).mpr ⟨hPre.F'_mem, hPre.ePar_in_PF', hePar_par'⟩
  have hst'_eq : (multiUpdatePath x.G x.cCfg.κ x.st x.F).1 =
      ⟨Function.update (x.G.multiVizing x.cCfg.κ (x.G.multiVizing x.cCfg.κ χ₁ x.F).1 x.F').1
        ((x.G.multiVizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hPre.hnext) (some x.F.prime),
       eraseMultiFanUEdge (eraseMultiFanUEdge x.st.U x.F) x.F',
       (x.st.ℱ.erase x.F).erase x.F', x.st.L, x.st.pref,
       x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset),
       Function.update (Function.update x.st.removedAt x.F (some x.st.L)) x.F' (some x.st.L)⟩ := by
    unfold multiUpdatePath
    simp only [hPre.hnext, ↓reduceDIte, hfind, hePar_ne', ↓reduceIte, χ₁]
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
