module

public import Vizing.MultiConstructProg.PruneCase12Prog
public import Vizing.MultiConstructProg.UpdatePathProg

/-!
# Phase 0 of Multigraph `Reduce-U-Edges` (`Vizing/MultiConstructProg/ReduceTrivProg.lean`)

Implements and verifies Phase 0 (trivial-fan activation) of multigraph `Reduce-U-Edges`
(Appendix A.3 / Section 7.2 / Lemma A.6):

* `activateTrivialOneProg` (`OMeets`, `2815 * degBound + 4350`): deletes `e_F` via
  `deleteMultiFanUEdgeProg`, activates the trivial fan `fid` via `multiVizingTrivFanProg`,
  deletes any damaged component `dam` via `maybeDelByIdProg`, and deletes `fid` from
  `multiFanPoolDS` via `multiFanPoolDeleteProg`.
* `activateTrivialMultiFansProg` (`OMeets`, `(2815 * degBound + 4650) * ℱ₀.card + 300`):
  snapshots all live fan IDs into `snapBuf`, activates every trivial fan (`metaBuf[3*fid+2] = 1`),
  and zeroes `snapBuf`, establishing `MultiReduceInv`, `MultiInvariant7_6` (`L = 0`),
  `MultiReduceDelta`, and non-trivial cached metadata `(multiRepeatColor F, multiRepeatIndex F, 0)`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### `activateTrivialOneProg`: activate and remove one trivial multigraph fan -/

/-- Delete `e_F`, activate trivial fan `fid`, delete any damaged component `dam`, and delete `fid`
from `multiFanPoolDS`. -/
wram_def activateTrivialOneProg (fDelUEdge fVizingTrivFan fMaybeDelById fFanDel : ℕ)
    (cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf) {
  d1 := fDelUEdge(cH, uH, fpH, fid)
  dam := fVizingTrivFan(cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf)
  d2 := fMaybeDelById(cH, uH, dam)
  d3 := fFanDel(fpH, metaBuf, fid)
  return 0
}

structure ActivateTrivOneCtx where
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
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : MultiVizingFan ℕ ℕ
  cap : ℕ

structure ActivateTrivOnePre (x : ActivateTrivOneCtx) : Prop where
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : MultiReduceInput x.G x.cCfg.κ x.μ x.st.χ x.α x.st.U x.st.ℱ
  pref_empty : x.st.pref = fun _ => []
  S_empty : x.st.S = ∅
  meta_ag : ∀ F' ∈ x.st.ℱ, x.fMeta F' = multiFanMeta x.G x.cCfg.κ x.st.χ F'
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  triv : x.F.IsTrivial x.G x.cCfg.κ x.st.χ

def activateTrivOneSpec (w : ℕ) : OSpec DictState ActivateTrivOneCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf] ∧
        ActivateTrivOnePre x ∧ ParDictClean ds⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.st.ℱ x.fanMap x.fMeta (fun _ => []) ∅ x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let st' := (activateTrivialMultiFan x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, metaBuf, x.fid, vBuf, eBuf, pBuf] ∧ r = 0 ∧
        ParDictClean ds'⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ
        (Function.update x.fanMap x.fid none) x.fMeta (fun _ => []) ∅ x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap

theorem activateTrivialOneProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelUEdge fVizingTrivFan fMaybeDelById fFanDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateTrivialOneProg fDelUEdge fVizingTrivFan fMaybeDelById fFanDel))
    (isPriv : ℕ → Bool)
    (hDelUEdge : OMeets (rdictOracle w dp isPriv) w p fDelUEdge
      ((deleteMultiFanUEdgeSpec w).withCost fun _ _ => 1740))
    (hVizingTrivFan : OMeets (rdictOracle w dp isPriv) w p fVizingTrivFan
      ((multiVizingTrivFanSpec w).withCost fun x _ =>
        2565 * (x.F.parentChain (x.F.leaves.length - 1)).length + 125 * x.F.leaves.length + 460))
    (hMaybeDel : OMeets (rdictOracle w dp isPriv) w p fMaybeDelById
      ((maybeDelByIdSpec w).withCost fun _ _ => 1580))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateTrivOneSpec w).withCost fun x _ => 2815 * x.degBound + 4350) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hClean
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hinp := hPre.inp
  have hF := (hinp.uAvoiding x.F hPre.F_mem).1
  obtain ⟨eF, heF_prim, hFeF⟩ := hinp.matchesUEdges.1 x.F hPre.F_mem
  have heF_lt : eF.edge < x.cCfg.m := by
    have hmem := (hinp.isSeparable.1 (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1).1
    rw [hE_eq, Finset.mem_range] at hmem; exact hmem
  have hu_lt : x.F.center < x.cCfg.n := by
    have hp0 : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hm := hF.leaf_edges_mem (x.F.leaves[0]'hp0) (List.getElem_mem hp0)
    exact hends_lt _ hm.1 x.F.center (by rw [hm.2]; exact Sym2.mem_mk_left _ _)
  have hF_len : x.F.leaves.length ≤ x.degBound := le_trans hF.length_le_deg (hPre.deg_le x.F.center)
  have hch_len : (x.F.parentChain (x.F.leaves.length - 1)).length ≤ x.F.leaves.length := by
    have hpos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    exact parentChain_length_le_leaves (fun _ hr hp => hF.parent_lt hr hp) (by omega)
  have hU₁_sep : x.G.IsSeparable x.cCfg.κ x.st.χ (eraseMultiFanUEdge x.st.U x.F) := by
    rw [eraseMultiFanUEdge_eq_of_isMultiVizingFanOfUEdge hFeF]
    exact hinp.isSeparable.subset (Finset.erase_subset _ _)
  -- Step 1: delete `e_F` from `uCompDS`
  let dCtx : DeleteMultiFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.st.χ, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
     fun _ => [], ∅, x.fb, x.lb, metaBuf, x.fid, x.F, eF⟩
  have hdPre : DeleteMultiFanUEdgePre dCtx := ⟨hPre.fid_lt, hPre.fid_some, hFeF, heF_lt⟩
  sep_step from dCtx with _ hpres1
  dsimp only [dCtx] at hpres1 ⊢
  have hClean1 : ParDictClean ds_1 := hClean.of_preservesNonPsi hpres1
  -- Step 2: run `multiVizingTrivFanProg`
  let tCtx : MultiVizingTrivFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.st.χ, eraseMultiFanUEdge x.st.U x.F, idMap',
     x.st.ℱ, x.fanMap, x.fMeta, fun _ => [], ∅, x.fb, x.lb, x.fid, x.F, x.cap⟩
  have htPre : MultiVizingTrivFanPre tCtx :=
    ⟨hPre.fid_lt, hPre.fid_some, hF, hPre.triv, hPre.meta_ag x.F hPre.F_mem, hu_lt,
     le_trans hF_len hPre.cap_ge⟩
  sep_step from tCtx with hpres2 hfind_res hdam_pos _ hdam_eq
  dsimp only [tCtx] at hpres2 hfind_res hdam_pos hdam_eq ⊢
  subst hdam_eq
  have hClean2 : ParDictClean ds_2 := hClean1.of_preservesNonPhi hpres2
  have hPar2 : ParDictInv x.G ∅ ds_2 := (parDictInv_empty_iff x.G ds_2).mpr hClean2
  -- Step 3: delete damaged component `dam` via `maybeDelByIdProg`
  let mCtx : MaybeDelByIdCtx :=
    ⟨x.cCfg, x.uCfg, x.G, (x.G.multiVizing x.cCfg.κ x.st.χ x.F).1,
     eraseMultiFanUEdge x.st.U x.F, idMap',
     (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1,
     (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2,
     (ds_2 (keyPsi (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
       (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2)).elim 0 (· + 1), ∅⟩
  have hmPre : MaybeDelByIdPre mCtx := ⟨⟨x.st.χ, hU₁_sep⟩, hfind_res, hdam_pos⟩
  sep_step from mCtx with hPar3
  dsimp only [mCtx] at hPar3 ⊢
  have hClean3 : ParDictClean ds_3 := (parDictInv_empty_iff x.G ds_3).mp hPar3
  -- Step 4: delete `F` from `multiFanPoolDS`
  have hfid_lt := hPre.fid_lt
  have hfid_some := hPre.fid_some
  have hpref_empty : (fun _ : MultiVizingFan ℕ ℕ => ([] : List ℕ)) x.F = [] := rfl
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.fMeta, (fun _ => []), ∅, x.fb, x.lb, x.F)
  have hst'_eq : (activateTrivialMultiFan x.G x.cCfg.κ x.st x.F).1 =
      ⟨(x.G.multiVizing x.cCfg.κ x.st.χ x.F).1,
       match EdgeGraph.findComponent (eraseMultiFanUEdge x.st.U x.F)
           (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
           (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 with
         | some g => (eraseMultiFanUEdge x.st.U x.F).erase g
         | none => eraseMultiFanUEdge x.st.U x.F,
       x.st.ℱ.erase x.F, x.st.L, x.st.pref, x.st.S,
       Function.update x.st.removedAt x.F (some x.st.L)⟩ := by
    unfold activateTrivialMultiFan; dsimp only; congr 1
    cases EdgeGraph.findComponent (eraseMultiFanUEdge x.st.U x.F)
      (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
      (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
  rw [hst'_eq]
  sep_step

/-! ### `activateTrivialMultiFansProg`: Phase 0 loop over all fans -/

/-- Phase 0 of multigraph `Reduce-U-Edges`: copy all live fan IDs into `snapBuf`, activate every
trivial fan (`metaBuf[3*fid + 2] = 1`), and zero `snapBuf[0..cnt-1]`. -/
wram_def activateTrivialMultiFansProg (fCopyIds fReadMeta fActivateOne fZeroBuf1 : ℕ)
    (cH, uH, fpH, metaBuf, snapBuf, vBuf, eBuf, pBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    isTriv := fReadMeta(metaBuf, fid, 2)
    if isTriv == 1 {
      d := fActivateOne(cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf)
    } else {
      skip
    }
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  return 0
}

structure ActivateTrivAllCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  degBound : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ₀ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  fb : ℕ
  lb : ℕ
  cap : ℕ

structure ActivateTrivAllPre (x : ActivateTrivAllCtx) : Prop where
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inp : MultiReduceInput x.G x.cCfg.κ x.μ x.χ x.α x.U x.ℱ₀
  meta_ag : ∀ F' ∈ x.ℱ₀, x.fMeta F' = multiFanMeta x.G x.cCfg.κ x.χ F'

def activateTrivialMultiFansSpec (w : ℕ) : OSpec DictState ActivateTrivAllCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, snapBuf, vBuf, eBuf, pBuf] ∧
        ActivateTrivAllPre x ∧ ParDictClean ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ₀ x.fanMap x.fMeta (fun _ => []) ∅ x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (st₁ : MultiReduceState ℕ ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, snapBuf, vBuf, eBuf, pBuf] ∧ r = 0 ∧
        MultiReduceInv x.G x.cCfg.κ x.μ x.α st₁ ∧
        MultiInvariant7_6 st₁ ∧
        st₁.L = 0 ∧ st₁.S = ∅ ∧ st₁.pref = (fun _ => []) ∧ st₁.ℱ ⊆ x.ℱ₀ ∧
        MultiReduceDelta x.G x.α (initMultiReduceState x.χ x.U x.ℱ₀) st₁ ∧
        ParDictInv x.G st₁.S ds' ∧
        (∀ F' ∈ st₁.ℱ, x.fMeta F' = (multiRepeatColor F', multiRepeatIndex F', 0))⌝ *
      coloringDS w cH x.cCfg x.G st₁.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st₁.χ st₁.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st₁.ℱ fanMap' x.fMeta (fun _ => []) st₁.S x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap

private structure Phase0LoopInv (x : ActivateTrivAllCtx) (ls : List ℕ) (t : ℕ)
    (stC : MultiReduceState ℕ ℕ) (fanMapC : ℕ → Option (MultiVizingFan ℕ ℕ))
    (dsC : DictState) : Prop where
  t_le : t ≤ ls.length
  inp : MultiReduceInput x.G x.cCfg.κ x.μ stC.χ x.α stC.U stC.ℱ
  L_zero : stC.L = 0
  pref_empty : stC.pref = fun _ => []
  S_empty : stC.S = ∅
  F_sub : stC.ℱ ⊆ x.ℱ₀
  delta : MultiReduceDelta x.G x.α (initMultiReduceState x.χ x.U x.ℱ₀) stC
  clean : ParDictClean dsC
  meta_ag : ∀ F' ∈ stC.ℱ, x.fMeta F' = multiFanMeta x.G x.cCfg.κ stC.χ F'
  rem_live : ∀ (j : ℕ) (hj : j < ls.length), t ≤ j → fanMapC (ls[j]'hj) = x.fanMap (ls[j]'hj)
  done_nt : ∀ (j : ℕ) (hj : j < t), ∀ F', x.fanMap (ls[j]'(lt_of_lt_of_le hj t_le)) = some F' → F' ∈ stC.ℱ →
    ¬ F'.IsTrivial x.G x.cCfg.κ stC.χ

theorem activateTrivialMultiFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fReadMeta fActivateOne fZeroBuf1 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateTrivialMultiFansProg fCopyIds fReadMeta fActivateOne fZeroBuf1))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hReadMeta : OMeets (rdictOracle w dp isPriv) w p fReadMeta
      (((multiFanReadMetaSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hActivateOne : OMeets (rdictOracle w dp isPriv) w p fActivateOne
      ((activateTrivOneSpec w).withCost fun x _ => 2815 * x.degBound + 4350))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateTrivialMultiFansSpec w).withCost fun x _ =>
        (2815 * x.degBound + 4650) * x.ℱ₀.card + 300) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hClean
  sep_words
  -- Copy live fan IDs into `snapBuf`
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ₀ x.fanMap x.fMeta (fun _ => []) ∅ x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ₀ x.fanMap x.fMeta (fun _ => []) pPref metaL := by assumption
  sep_apply fanPoolDS_eq w fpH x.fpCfg x.G (poolSet x.ℱ₀) (poolMap x.fanMap) pPref ∅ x.fb x.lb
  have hI : FanPoolInv x.fpCfg x.G (poolSet x.ℱ₀) (poolMap x.fanMap) pPref ∅
      fanFresh fanFreeTop leafFresh leafFreeTop fanRecL fanFreeL leafPoolL leafFreeL
      vFanIdL vFanPosL edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w x.fpCfg := by assumption
  have hfB : fanFresh ≤ x.fb := by assumption
  have hlB : leafFresh ≤ x.lb := by assumption
  have hcard_le_m : (poolSet x.ℱ₀).card ≤ x.fpCfg.m := by
    have h1 := hI.card_liveFanIds_eq
    have hsub : liveFanIds x.fpCfg.m (poolMap x.fanMap) ⊆ Finset.range x.fpCfg.m :=
      Finset.filter_subset _ _
    have h2 := Finset.card_le_card hsub
    rw [Finset.card_range] at h2; omega
  sep_apply fanPoolDS_intro hI hW hfB hlB
  have hfree_eq : Assn.free snapBuf x.fpCfg.m = Assn.list snapBuf (List.replicate x.fpCfg.m 0) := rfl
  sep_apply hfree_eq
  have hrep_len : (poolSet x.ℱ₀).card ≤ (List.replicate x.fpCfg.m 0).length := by simp [hcard_le_m]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ₀, poolMap x.fanMap, pPref, ∅, x.fb, x.lb,
      List.replicate x.fpCfg.m 0)
  have hls_len : ls.length = (poolSet x.ℱ₀).card := by assumption
  have hls_nodup : ls.Nodup := by assumption
  have hls_set : ls.toFinset = liveFanIds x.fpCfg.m (poolMap x.fanMap) := by assumption
  sep_apply multiFanPoolDS_intro hM
  have hpool_card : (poolSet x.ℱ₀).card = x.ℱ₀.card := poolSet_card_eq hM.fans_disj
  have hls_card : ls.length = x.ℱ₀.card := hls_len.trans hpool_card
  have hbuf_len : (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).length = x.fpCfg.m := by
    simp; omega
  -- Helper: every `ls[j]` is a live slot in `x.fanMap`
  have hls_live : ∀ (j : ℕ) (hj : j < ls.length),
      ls[j]'hj < x.fpCfg.m ∧ ∃ F', x.fanMap (ls[j]'hj) = some F' ∧ F' ∈ x.ℱ₀ := by
    intro j hj
    have hmem : ls[j]'hj ∈ liveFanIds x.fpCfg.m (poolMap x.fanMap) := by
      rw [← hls_set, List.mem_toFinset]; exact List.getElem_mem hj
    rw [mem_liveFanIds] at hmem
    obtain ⟨hlt, pf, hpf⟩ := hmem
    simp only [poolMap, Option.map_eq_some_iff] at hpf
    obtain ⟨F', hF'_map, _⟩ := hpf
    exact ⟨hlt, F', hF'_map, (hM.fan_mem_F _ F' hF'_map).1⟩
  have hinit_inv : Phase0LoopInv x ls 0 (initMultiReduceState x.χ x.U x.ℱ₀) x.fanMap ds :=
    ⟨Nat.zero_le _, hPre.inp, rfl, rfl, rfl, Finset.Subset.refl _,
     MultiReduceDelta.refl x.G x.α _, hClean, hPre.meta_ag, fun _ _ _ => rfl, fun _ hj => by omega⟩
  have hinit_ex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = x.χ ∧ stC.U = x.U ∧ stC.ℱ = x.ℱ₀ ∧
      Phase0LoopInv x ls 0 stC x.fanMap ds :=
    ⟨initMultiReduceState x.χ x.U x.ℱ₀, rfl, rfl, rfl, hinit_inv⟩
  rw [← hls_card]
  sep_for (fun t (s : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × Finset (MultiVizingFan ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × (ℕ → Option (MultiVizingFan ℕ ℕ)) × DictState × ℕ × ℕ × ℕ) =>
    let χC := s.1; let UC := s.2.1; let ℱC := s.2.2.1
    let idMapC := s.2.2.2.1; let fanMapC := s.2.2.2.2.1; let dsC := s.2.2.2.2.2.1
    let fidT := s.2.2.2.2.2.2.1; let trT := s.2.2.2.2.2.2.2.1; let dT := s.2.2.2.2.2.2.2.2
    ⟨[cH, uH, fpH, metaBuf, snapBuf, vBuf, eBuf, pBuf, ls.length, t, fidT, trT, dT, 0],
      dsC,
      ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧
        Phase0LoopInv x ls t stC fanMapC dsC,
      (2815 * x.degBound + 4550) * (ls.length - t) + 25 * ls.length + 150,
      [coloringDS w cH x.cCfg x.G χC dsC,
       uCompDS w uH x.cCfg x.uCfg x.G χC UC idMapC dsC,
       multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱC fanMapC x.fMeta (fun _ => []) ∅ x.fb x.lb,
       Assn.list snapBuf (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length),
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free pBuf x.cap]⟩)
    with ⟨χC, UC, ℱC, idMapC, fanMapC, dsC, fidT, trT, dT⟩
  · -- Loop body at index `t < ls.length`
    sep_words
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧
        Phase0LoopInv x ls t stC fanMapC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hLInv⟩ := hex
    subst hχC; subst hUC; subst hℱC
    have ht_lt : t < ls.length := by assumption
    obtain ⟨hfid_lt, F, hF_orig, _⟩ := hls_live t ht_lt
    have hfid_some : fanMapC (ls[t]'ht_lt) = some F := (hLInv.rem_live t ht_lt le_rfl).trans hF_orig
    have hF_mem : F ∈ stC.ℱ := by
      have : ∀ fid G', fanMapC fid = some G' → G' ∈ stC.ℱ ∧ fid < x.fpCfg.m := by assumption
      exact (this _ F hfid_some).1
    have hbuf_get : (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length)[t]'(by omega) = ls[t]'ht_lt :=
      List.getElem_append_left ht_lt
    sep_step
    rw [hbuf_get] at hfid; subst hfid
    sep_step from (fpH, x.fpCfg, x.G, stC.ℱ, fanMapC, x.fMeta, (fun _ => []), ∅, x.fb, x.lb, F, 2) with htriv_eq
    have htriv_val : isTriv = (if F.IsTrivial x.G x.cCfg.κ stC.χ then 1 else 0) := by
      simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte,
        hLInv.meta_ag F hF_mem, multiFanMeta] at htriv_eq
      split_ifs at htriv_eq ⊢ <;> exact htriv_eq
    sep_step
    · -- `isTriv == 1`: `F` is trivial → call `activateTrivialOneProg`
      have htriv : F.IsTrivial x.G x.cCfg.κ stC.χ := by
        by_contra hnt; simp only [hnt, ↓reduceIte] at htriv_val; omega
      let aCtx : ActivateTrivOneCtx :=
        ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.α, x.degBound, stC, idMapC, fanMapC, x.fMeta,
         x.fb, x.lb, ls[t]'ht_lt, F, x.cap⟩
      have haPre : ActivateTrivOnePre aCtx :=
        ⟨hPre.deg_le, hPre.cap_ge, hLInv.inp, hLInv.pref_empty, hLInv.S_empty,
         hLInv.meta_ag, hfid_lt, hfid_some, hF_mem, htriv⟩
      have hCleanC := hLInv.clean
      sep_step from aCtx
      · dsimp only [aCtx]
        have hstep_ring : (2815 * (x.degBound : ℤ) + 4550) * ((ls.length : ℤ) - (t : ℤ)) =
            (2815 * (x.degBound : ℤ) + 4550) * ((ls.length : ℤ) - ((t + 1 : ℕ) : ℤ)) +
              (2815 * (x.degBound : ℤ) + 4550) := by push_cast; ring
        omega
      · have hClean' : ParDictClean ds_1 := by assumption
        have hpres := activateTrivialMultiFan_preserves hLInv.inp hF_mem htriv
        have hdelt := activateTrivialMultiFan_delta hLInv.inp hF_mem htriv
        set stN := (activateTrivialMultiFan x.G x.cCfg.κ stC F).1
        refine ⟨stN, rfl, rfl, rfl, ⟨by omega, hpres.1, hpres.2.2.2.1.trans hLInv.L_zero,
          hpres.2.2.2.2.1.trans hLInv.pref_empty, hpres.2.2.2.2.2.1.trans hLInv.S_empty,
          Finset.Subset.trans (hpres.2.1 ▸ Finset.erase_subset _ _) hLInv.F_sub,
          hLInv.delta.trans hdelt, hClean', ?_, ?_, ?_⟩⟩
        · intro F' hF'
          have hF'_er : F' ∈ stC.ℱ.erase F := hpres.2.1 ▸ hF'
          rw [multiFanMeta_activateTrivial_eq hLInv.inp hF_mem htriv hF'_er]
          exact hLInv.meta_ag F' (Finset.mem_of_mem_erase hF'_er)
        · intro j hj2 hj1
          have hne_id : ls[j]'hj2 ≠ ls[t]'ht_lt := (List.Nodup.getElem_inj_iff hls_nodup).ne.mpr (by omega)
          rw [Function.update_of_ne hne_id]
          exact hLInv.rem_live j hj2 (by omega)
        · intro j hj F' hF'orig hF'mem
          have hF'_er : F' ∈ stC.ℱ.erase F := hpres.2.1 ▸ hF'mem
          by_cases hjt : j = t
          · subst hjt; rw [hF_orig] at hF'orig
            exact absurd (Option.some.inj hF'orig).symm (Finset.mem_erase.mp hF'_er).1
          · rw [hpres.2.2.2.2.2.2 F' hF'mem]
            exact hLInv.done_nt j (by omega) F' hF'orig (Finset.mem_of_mem_erase hF'_er)
    · -- `isTriv != 1`: `F` is already non-trivial → skip
      have hnt : ¬ F.IsTrivial x.G x.cCfg.κ stC.χ := by
        intro ht; simp only [ht, ↓reduceIte] at htriv_val; exact hcond htriv_val
      sep_step
      refine ⟨stC, rfl, rfl, rfl, ⟨by omega, hLInv.inp, hLInv.L_zero, hLInv.pref_empty, hLInv.S_empty, hLInv.F_sub,
        hLInv.delta, hLInv.clean, hLInv.meta_ag, fun j hj2 hj1 => hLInv.rem_live j hj2 (by omega), ?_⟩⟩
      intro j hj F' hF'orig hF'mem
      by_cases hjt : j = t
      · subst hjt; rw [hF_orig] at hF'orig
        rw [← Option.some.inj hF'orig]; exact hnt
      · exact hLInv.done_nt j (by omega) F' hF'orig hF'mem
  · -- Loop exit (`t = ls.length`): zero `snapBuf[0..cnt-1]` and build `MultiReduceInv`
    have hex : ∃ stC : MultiReduceState ℕ ℕ, stC.χ = χC ∧ stC.U = UC ∧ stC.ℱ = ℱC ∧
        Phase0LoopInv x ls ls.length stC fanMapC dsC := by assumption
    obtain ⟨stC, hχC, hUC, hℱC, hLInv⟩ := hex
    subst hχC; subst hUC; subst hℱC
    have htail_z : ∀ j, ls.length ≤ j → j < (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).length →
        (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length).getD j 0 = 0 := by
      intro j hj1 hj2
      rw [List.getD_eq_getElem _ _ hj2, List.getElem_append_right (by omega), List.getElem_drop,
        List.getElem_replicate]
    sep_step from (ls ++ (List.replicate x.fpCfg.m 0).drop ls.length, ls.length)
    rw [hbuf_len]
    -- Every surviving fan `F' ∈ stC.ℱ` is non-trivial
    have hnt_all : ∀ F' ∈ stC.ℱ, ¬ F'.IsTrivial x.G x.cCfg.κ stC.χ := by
      intro F' hF'
      have hF'0 : F' ∈ x.ℱ₀ := hLInv.F_sub hF'
      obtain ⟨fid, hfid_lt, hfid_m⟩ := hM.F_mem_fan F' hF'0
      have hfid_live : fid ∈ liveFanIds x.fpCfg.m (poolMap x.fanMap) := by
        rw [mem_liveFanIds]; exact ⟨hfid_lt, toPoolFan F', by simp [poolMap, hfid_m]⟩
      rw [← hls_set, List.mem_toFinset] at hfid_live
      obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hfid_live
      exact hLInv.done_nt j hj F' (by rw [hjeq]; exact hfid_m) hF'
    have hinv_fin : MultiReduceInv x.G x.cCfg.κ x.μ x.α stC := by
      refine ⟨hLInv.inp.isPartial, ?_, hLInv.inp.matchesUEdges, hnt_all, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, hLInv.inp.isSeparable,
          hLInv.inp.matchesUEdges.card_eq hLInv.inp.vertexDisjoint,
          hLInv.inp.uAvoiding, hLInv.inp.vertexDisjoint⟩
        · intro F' _; simp [hLInv.pref_empty]
        · intro F₁ _ F₂ _ _ e₁ he₁; simp [hLInv.pref_empty] at he₁
        · ext e; simp [hLInv.S_empty, hLInv.pref_empty]
      · intro F₁ h1 F₂ h2 hne
        simp only [hLInv.pref_empty, walkVerticesFrom, List.mem_singleton]
        intro heq
        exact Finset.disjoint_left.mp (hLInv.inp.vertexDisjoint.disjoint_vertexSet h1 h2 hne)
          (by simp : F₁.center ∈ F₁.vertexSet) (by simp [heq])
      · intro F' _; simp [hLInv.pref_empty]
    have h76_fin : MultiInvariant7_6 stC := fun F' _ => by simp [hLInv.pref_empty, hLInv.L_zero]
    have hpar_fin : ParDictInv x.G stC.S dsC := by
      rw [hLInv.S_empty]
      exact (parDictInv_empty_iff x.G dsC).mpr hLInv.clean
    have hmeta_fin : ∀ F' ∈ stC.ℱ, x.fMeta F' = (multiRepeatColor F', multiRepeatIndex F', 0) :=
      fun F' hF' => (hLInv.meta_ag F' hF').trans (multiFanMeta_of_nonTrivial (hnt_all F' hF'))
    have hL0 := hLInv.L_zero; have hS0 := hLInv.S_empty
    have hP0 := hLInv.pref_empty; have hF0 := hLInv.F_sub; have hD0 := hLInv.delta
    rw [← hLInv.S_empty]
    sep_step

end Vizing.MultiConstructProg
