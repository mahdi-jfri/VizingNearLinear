module

public import Vizing.Sec7Prog.UpdatePathCase3Prog
public import Vizing.DS9.UCompInsert
public import Vizing.DS9.UCompOps

/-!
# Cases 1 and 2 of Algorithm 5 (`Update-Path`) (`Vizing/Sec7Prog/UpdatePathCase12Prog.lean`)

Implements and verifies:
* `updatePathBothFinishProg` (`OMeets`): shared 6-call core of Cases 1 and 2.
* `updatePathCase2Prog` (`OMeets`, `11000 * degBound + 10600 * st.L + 19000`): Case 2.
* `updatePathCase1Prog` (`OMeets`, `11000 * degBound + 10600 * st.L + 23500`): Case 1.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### `updatePathBothFinishProg`: shared 6-call core of Cases 1 and 2 -/

/-- Activate `F` and `F'` via `vizingAtFanProg`, delete `e_F` and `e_{F'}` from `U`, and clear
and delete `F` and `F'` from `FanPool`. Shared between Case 1 and Case 2 of `Update-Path`. -/
wram_def updatePathBothFinishProg (fVizingAtFan fDelFanUEdge fClearDel : ℕ)
    (cH, uH, fpH, fid, fid2, vBuf, eBuf, cBuf, outBuf) {
  d1 := fVizingAtFan(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
  d2 := fVizingAtFan(cH, uH, fpH, fid2, vBuf, eBuf, cBuf, outBuf)
  d3 := fDelFanUEdge(cH, uH, fpH, fid)
  d4 := fDelFanUEdge(cH, uH, fpH, fid2)
  d5 := fClearDel(fpH, fid)
  d6 := fClearDel(fpH, fid2)
  return 0
}

structure BothFinishCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ₁ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  fid2 : ℕ
  F : VizingFan ℕ ℕ
  F' : VizingFan ℕ ℕ
  eF : UEdge ℕ ℕ
  eF' : UEdge ℕ ℕ
  cap : ℕ

structure BothFinishPre (x : BothFinishCtx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  fid_lt : x.fid < x.fpCfg.m
  fid2_lt : x.fid2 < x.fpCfg.m
  fid_ne : x.fid ≠ x.fid2
  fid_some : x.fanMap x.fid = some x.F
  fid2_some : x.fanMap x.fid2 = some x.F'
  F_ne : x.F ≠ x.F'
  F_ne_nil : x.F.leaves ≠ []
  F'_ne_nil : x.F'.leaves ≠ []
  valid1 : x.G.IsVizingFan x.cCfg.κ x.χ₁ (vizingAtFan x.χ₁ x.F)
  valid2 : x.G.IsVizingFan x.cCfg.κ (vizingAt x.G x.cCfg.κ x.χ₁ x.F).1
    (vizingAtFan (vizingAt x.G x.cCfg.κ x.χ₁ x.F).1 x.F')
  edges1_lt : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m
  edges2_lt : ∀ l ∈ x.F'.leaves, l.edge < x.cCfg.m
  fe1 : EdgeGraph.IsVizingFanOfUEdge x.F x.eF
  fe2 : EdgeGraph.IsVizingFanOfUEdge x.F' x.eF'
  eF_lt : x.eF.edge < x.cCfg.m
  eF'_lt : x.eF'.edge < x.cCfg.m
  len1_le : x.F.leaves.length ≤ x.cap
  len2_le : x.F'.leaves.length ≤ x.cap

def updatePathBothFinishSpec (w : ℕ) : OSpec DictState BothFinishCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, vBuf, eBuf, cBuf, outBuf] ∧ BothFinishPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ₁ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ₁ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let χ₂ := (vizingAt x.G x.cCfg.κ x.χ₁ x.F).1
      let χ₃ := (vizingAt x.G x.cCfg.κ χ₂ x.F').1
      let U₁ := eraseFanUEdge (eraseFanUEdge x.U x.F) x.F'
      let ℱ₁ := (x.ℱ.erase x.F).erase x.F'
      let fanMap₁ := Function.update (Function.update x.fanMap x.fid none) x.fid2 none
      let pref₁ := Function.update (Function.update x.pref x.F []) x.F' []
      let S₁ := x.S \ ((x.pref x.F).toFinset ∪ (x.pref x.F').toFinset)
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, vBuf, eBuf, cBuf, outBuf] ∧ r = 0⌝ *
      coloringDS w cH x.cCfg x.G χ₃ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ₃ U₁ idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G ℱ₁ fanMap₁ pref₁ S₁ x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem updatePathBothFinishProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fVizingAtFan fDelFanUEdge fClearDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (updatePathBothFinishProg fVizingAtFan fDelFanUEdge fClearDel))
    (isPriv : ℕ → Bool)
    (hVizFan : OMeets (rdictOracle w dp isPriv) w p fVizingAtFan
      ((vizingAtFanSpec w).withCost fun x _ =>
        5200 * (vizingAt x.G x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 380))
    (hDelUE : OMeets (rdictOracle w dp isPriv) w p fDelFanUEdge
      ((deleteFanUEdgeSpec w).withCost fun _ _ => 1740))
    (hClearDel : OMeets (rdictOracle w dp isPriv) w p fClearDel
      (((clearAndDeleteFanSpec w).withCost fun x _ =>
        85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length +
        125 * x.2.2.2.2.2.2.2.2.leaves.length + 650).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathBothFinishSpec w).withCost fun x _ =>
        let r₁ := vizingAt x.G x.cCfg.κ x.χ₁ x.F
        let r₂ := vizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * r₁.2 + 5200 * r₂.2 +
        285 * (x.F.leaves.length + x.F'.leaves.length) +
        85 * ((x.pref x.F).length + (x.pref x.F').length) + 5650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  let vf1Ctx : VizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.χ₁, x.U, x.idMap, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb,
     x.fid, x.F, x.cap⟩
  have hvf1Pre : VizingAtFanPre vf1Ctx :=
    ⟨hPre.m_eq, hPre.fid_lt, hPre.fid_some, hPre.F_ne_nil, hPre.valid1, hPre.edges1_lt, hPre.len1_le⟩
  sep_step from vf1Ctx
  dsimp only [vf1Ctx] at *
  set χ₂ := (vizingAt x.G x.cCfg.κ x.χ₁ x.F).1
  let vf2Ctx : VizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₂, x.U, x.idMap, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb,
     x.fid2, x.F', x.cap⟩
  have hvf2Pre : VizingAtFanPre vf2Ctx :=
    ⟨hPre.m_eq, hPre.fid2_lt, hPre.fid2_some, hPre.F'_ne_nil, hPre.valid2, hPre.edges2_lt, hPre.len2_le⟩
  sep_step from vf2Ctx
  dsimp only [vf2Ctx] at *
  set χ₃ := (vizingAt x.G x.cCfg.κ χ₂ x.F').1
  let del1Ctx : DeleteFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₃, x.U, x.idMap, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb,
     x.fid, x.F, x.eF⟩
  have hdel1Pre : DeleteFanUEdgePre del1Ctx := ⟨hPre.fid_lt, hPre.fid_some, hPre.fe1, hPre.eF_lt⟩
  sep_step from del1Ctx
  dsimp only [del1Ctx] at *
  let del2Ctx : DeleteFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₃, eraseFanUEdge x.U x.F, idMap', x.ℱ, x.fanMap, x.pref, x.S,
     x.fb, x.lb, x.fid2, x.F', x.eF'⟩
  have hdel2Pre : DeleteFanUEdgePre del2Ctx := ⟨hPre.fid2_lt, hPre.fid2_some, hPre.fe2, hPre.eF'_lt⟩
  sep_step from del2Ctx
  dsimp only [del2Ctx] at *
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F)
  have hfid2_lt := hPre.fid2_lt
  have hfid2_some' : Function.update x.fanMap x.fid none x.fid2 = some x.F' := by
    rw [Function.update_of_ne hPre.fid_ne.symm]; exact hPre.fid2_some
  have hpref_F' : Function.update x.pref x.F [] x.F' = x.pref x.F' :=
    Function.update_of_ne hPre.F_ne.symm _ _
  sep_step from (x.fpCfg, x.G, x.ℱ.erase x.F, Function.update x.fanMap x.fid none,
      Function.update x.pref x.F [], x.S \ (x.pref x.F).toFinset, x.fb, x.lb, x.F')
  rw [hpref_F', sdiff_sdiff_eq_sdiff_union']
  sep_step

/-! ### `updatePathCase2Prog`: Case 2 (opposite orientation) -/

/-- Case 2 of Algorithm 5 (`Update-Path`): uncolor `eNew` and run `updatePathBothFinishProg`. -/
wram_def updatePathCase2Prog (fUColSet fBothFinish : ℕ)
    (cH, uH, fpH, fid, fid2, eNew, vBuf, eBuf, cBuf, outBuf) {
  d0 := fUColSet(cH, uH, eNew, 0)
  d1 := fBothFinish(cH, uH, fpH, fid, fid2, vBuf, eBuf, cBuf, outBuf)
  return 0
}

structure UpdatePathCase2Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  st : ReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  fid : ℕ
  fid2 : ℕ
  F : VizingFan ℕ ℕ
  F' : VizingFan ℕ ℕ
  eNew : ℕ
  cap : ℕ

structure UpdatePathCase2Pre (x : UpdatePathCase2Ctx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : ReduceInv x.G x.cCfg.κ x.α x.st
  fid_lt : x.fid < x.fpCfg.m
  fid2_lt : x.fid2 < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fid2_some : x.fanMap x.fid2 = some x.F'
  F_mem : x.F ∈ x.st.ℱ
  F'_mem : x.F' ∈ x.st.ℱ
  F_ne : x.F ≠ x.F'
  hnext : (x.st.pref x.F).length < (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.vizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  hPF_min : (x.st.pref x.F).length ≤ (x.st.pref x.F').length
  he_in_PF' : x.eNew ∈ x.st.pref x.F'
  hdiff : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[(x.st.pref x.F').idxOf x.eNew]? ≠
    some (pathEnd x.G x.F.center (x.st.pref x.F))

def updatePathCase2Spec (w : ℕ) : OSpec DictState UpdatePathCase2Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, x.eNew, vBuf, eBuf, cBuf, outBuf] ∧
        UpdatePathCase2Pre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ),
      let st' := (updatePath x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, x.eNew, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        (∀ F'' ∈ st'.ℱ, pref' F'' = st'.pref F'') ∧
        (∀ j F'', fanMap' j = some F'' → x.fanMap j = some F'')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' pref' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem updatePathCase2Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUColSet fBothFinish : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (updatePathCase2Prog fUColSet fBothFinish))
    (isPriv : ℕ → Bool)
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hBoth : OMeets (rdictOracle w dp isPriv) w p fBothFinish
      ((updatePathBothFinishSpec w).withCost fun x _ =>
        let r₁ := vizingAt x.G x.cCfg.κ x.χ₁ x.F
        let r₂ := vizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * r₁.2 + 5200 * r₂.2 +
        285 * (x.F.leaves.length + x.F'.leaves.length) +
        85 * ((x.pref x.F).length + (x.pref x.F').length) + 5650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathCase2Spec w).withCost fun x _ =>
        11000 * x.degBound + 10600 * x.st.L + 19000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hF_valid := (hPre.inv.inv75.uAvoiding x.F hPre.F_mem).1
  have hF'_valid := (hPre.inv.inv75.uAvoiding x.F' hPre.F'_mem).1
  have ⟨hdeg1, hlen1⟩ := fan_deg_le_of_valid hF_valid hPre.ends_lt hPre.deg_le
  have ⟨hdeg2, hlen2⟩ := fan_deg_le_of_valid hF'_valid hPre.ends_lt hPre.deg_le
  have hPF1_le := hPre.inv.pref_le_L x.F hPre.F_mem
  have hPF2_le := hPre.inv.pref_le_L x.F' hPre.F'_mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hPre.inv.matchesUEdges.1 x.F hPre.F_mem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hPre.inv.matchesUEdges.1 x.F' hPre.F'_mem
  have heF_lt : eF.edge < x.cCfg.m := by
    have hmem := (hPre.inv.inv75.isSeparable.1 (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1).1
    rw [hE, Finset.mem_range] at hmem; exact hmem
  have heF'_lt : eF'.edge < x.cCfg.m := by
    have hmem := (hPre.inv.inv75.isSeparable.1 (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1).1
    rw [hE, Finset.mem_range] at hmem; exact hmem
  have hsetup := case2_setup_valid hPre.inv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
    hPre.hPF_min (hPre.eNew_eq ▸ hPre.he_in_PF') (hPre.eNew_eq ▸ hPre.hdiff)
  have hc2 := updatePathCase2_preserves hPre.inv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
    hPre.hPF_min (hPre.eNew_eq ▸ hPre.he_in_PF') (hPre.eNew_eq ▸ hPre.hdiff)
  dsimp only at hsetup hc2
  have heNew_memG : x.eNew ∈ x.G.edges := hPre.eNew_eq ▸ hsetup.1
  have h0_le_κ : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_vac : 1 ≤ 0 → x.st.χ x.eNew ≠ some 0 → ∀ y ∈ x.G.ends x.eNew, 0 ∈ x.G.miss x.cCfg.κ x.st.χ y :=
    fun h => by omega
  sep_step from (x.cCfg, x.uCfg, x.G, x.st.χ, x.st.U, x.idMap)
  simp only [↓reduceIte]
  have hfid_ne : x.fid ≠ x.fid2 := fun h => by
    have h1 := hPre.fid_some; rw [h, hPre.fid2_some] at h1
    exact hPre.F_ne (Option.some.inj h1.symm)
  have hed1 : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m := fun l hl => by
    have hm := (hF_valid.leaf_edges_mem l hl).1; rw [hE, Finset.mem_range] at hm; exact hm
  have hed2 : ∀ l ∈ x.F'.leaves, l.edge < x.cCfg.m := fun l hl => by
    have hm := (hF'_valid.leaf_edges_mem l hl).1; rw [hE, Finset.mem_range] at hm; exact hm
  let bfCtx : BothFinishCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, Function.update x.st.χ x.eNew none, x.st.U, x.idMap,
     x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb, x.fid, x.fid2, x.F, x.F', eF, eF', x.cap⟩
  have hbfPre : BothFinishPre bfCtx :=
    ⟨hPre.m_eq, hPre.fid_lt, hPre.fid2_lt, hfid_ne, hPre.fid_some, hPre.fid2_some, hPre.F_ne,
     hF_valid.nonempty, hF'_valid.nonempty,
     by dsimp only [bfCtx]; rw [hPre.eNew_eq]; exact hsetup.2.1,
     by dsimp only [bfCtx]; rw [hPre.eNew_eq]; exact hsetup.2.2,
     hed1, hed2, hFeF, hFeF', heF_lt, heF'_lt, le_trans hlen1 hPre.cap_ge, le_trans hlen2 hPre.cap_ge⟩
  sep_step from bfCtx
  dsimp only [bfCtx] at *
  have heS : x.eNew ∈ x.st.S := by
    rw [hPre.inv.inv75.S_eq_union, Finset.mem_biUnion]
    exact ⟨x.F', hPre.F'_mem, List.mem_toFinset.mpr hPre.he_in_PF'⟩
  have hfind_e : findFanOfEdge x.st.ℱ x.st.pref x.eNew = some x.F' := by
    rw [findFanOfEdge_eq_some_iff hPre.inv.inv75.pref_edge_disjoint]
    exact ⟨hPre.F'_mem, hPre.he_in_PF'⟩
  have hst'_eq : (updatePath x.G x.cCfg.κ x.st x.F).1 =
      ⟨(vizingAt x.G x.cCfg.κ (vizingAt x.G x.cCfg.κ (Function.update x.st.χ x.eNew none) x.F).1 x.F').1,
       eraseFanUEdge (eraseFanUEdge x.st.U x.F) x.F',
       (x.st.ℱ.erase x.F).erase x.F', x.st.L, x.st.pref,
       x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset),
       Function.update (Function.update x.st.removedAt x.F (some x.st.L)) x.F' (some x.st.L)⟩ := by
    dsimp only [updatePath]
    simp only [hPre.hnext, ↓reduceDIte, ← hPre.eNew_eq, heS, ↓reduceIte, hfind_e, hPre.hdiff]
  have hpref_eq : ∀ F'' ∈ (x.st.ℱ.erase x.F).erase x.F',
      Function.update (Function.update x.st.pref x.F []) x.F' [] F'' = x.st.pref F'' := by
    intro F'' hF''
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hF''
    rw [Function.update_of_ne h1, Function.update_of_ne (Finset.mem_erase.mp h2).1]
  have hfm_mono : ∀ j F'',
      Function.update (Function.update x.fanMap x.fid none) x.fid2 none j = some F'' →
      x.fanMap j = some F'' := by
    intro j F'' h
    by_cases h1 : j = x.fid2
    · subst h1; simp at h
    · rw [Function.update_of_ne h1] at h
      by_cases h2 : j = x.fid
      · subst h2; simp at h
      · rwa [Function.update_of_ne h2] at h
  have hv1_le : (vizingAt x.G x.cCfg.κ (Function.update x.st.χ x.eNew none) x.F).2 ≤
      x.degBound + x.st.L + 1 := by
    rw [hPre.eNew_eq]; have := hc2.2.2.2.1; omega
  have hv2_le : (vizingAt x.G x.cCfg.κ
      (vizingAt x.G x.cCfg.κ (Function.update x.st.χ x.eNew none) x.F).1 x.F').2 ≤
      x.degBound + x.st.L + 1 := by
    rw [hPre.eNew_eq]; have := hc2.2.2.2.2; omega
  rw [hst'_eq]; dsimp only
  sep_step

/-! ### `updatePathCase1Prog`: Case 1 (same orientation) -/

/-- Case 1 of Algorithm 5 (`Update-Path`): uncolor `e₁ = (z, x)` and `e₂ = (z', x)`, run
`updatePathBothFinishProg`, and insert the new u-fan `f = (x, z, z', e₁, e₂, β, α)` into `U`. -/
wram_def updatePathCase1Prog (fReadField fEdgePrevE fOtherEnd fUColSet fBothFinish fInsertFan : ℕ)
    (cH, uH, fpH, fid, fid2, eNew, xv, alpha, vBuf, eBuf, cBuf, outBuf) {
  e1p1 := fReadField(fpH, fid, 11)
  e1 := e1p1 - 1
  e2p1 := fEdgePrevE(fpH, eNew)
  e2 := e2p1 - 1
  z1 := fOtherEnd(cH, e1, xv)
  z2 := fOtherEnd(cH, e2, xv)
  beta := fUColSet(cH, uH, e1, 0)
  d0 := fUColSet(cH, uH, e2, 0)
  d1 := fBothFinish(cH, uH, fpH, fid, fid2, vBuf, eBuf, cBuf, outBuf)
  d2 := fInsertFan(cH, uH, xv, z1, z2, e1, e2, beta, alpha)
  return 0
}

structure UpdatePathCase1Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  st : ReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  fid : ℕ
  fid2 : ℕ
  F : VizingFan ℕ ℕ
  F' : VizingFan ℕ ℕ
  eNew : ℕ
  cap : ℕ

structure UpdatePathCase1Pre (x : UpdatePathCase1Ctx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : ReduceInv x.G x.cCfg.κ x.α x.st
  fid_lt : x.fid < x.fpCfg.m
  fid2_lt : x.fid2 < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fid2_some : x.fanMap x.fid2 = some x.F'
  F_mem : x.F ∈ x.st.ℱ
  F'_mem : x.F' ∈ x.st.ℱ
  F_ne : x.F ≠ x.F'
  hnext : (x.st.pref x.F).length < (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length
  eNew_eq : x.eNew = (x.G.vizingPath x.cCfg.κ x.st.χ x.F)[(x.st.pref x.F).length]'hnext
  he_in_PF' : x.eNew ∈ x.st.pref x.F'
  hsame : (walkVerticesFrom x.G x.F'.center (x.st.pref x.F'))[(x.st.pref x.F').idxOf x.eNew]? =
    some (pathEnd x.G x.F.center (x.st.pref x.F))

def updatePathCase1Spec (w : ℕ) : OSpec DictState UpdatePathCase1Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, x.eNew, pathEnd x.G x.F.center (x.st.pref x.F),
        x.F.prime, vBuf, eBuf, cBuf, outBuf] ∧ UpdatePathCase1Pre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ),
      let st' := (updatePath x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, x.fid, x.fid2, x.eNew, pathEnd x.G x.F.center (x.st.pref x.F),
        x.F.prime, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        (∀ F'' ∈ st'.ℱ, pref' F'' = st'.pref F'') ∧
        (∀ j F'', fanMap' j = some F'' → x.fanMap j = some F'')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' pref' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem updatePathCase1Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fEdgePrevE fOtherEnd fUColSet fBothFinish fInsertFan : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (updatePathCase1Prog fReadField fEdgePrevE fOtherEnd fUColSet fBothFinish fInsertFan))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hEdgePrevE : OMeets (rdictOracle w dp isPriv) w p fEdgePrevE
      (((fanEdgePrevESpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hBoth : OMeets (rdictOracle w dp isPriv) w p fBothFinish
      ((updatePathBothFinishSpec w).withCost fun x _ =>
        let r₁ := vizingAt x.G x.cCfg.κ x.χ₁ x.F
        let r₂ := vizingAt x.G x.cCfg.κ r₁.1 x.F'
        5200 * r₁.2 + 5200 * r₂.2 +
        285 * (x.F.leaves.length + x.F'.leaves.length) +
        85 * ((x.pref x.F).length + (x.pref x.F').length) + 5650))
    (hInsFan : OMeets (rdictOracle w dp isPriv) w p fInsertFan
      ((uInsertFanSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathCase1Spec w).withCost fun x _ =>
        11000 * x.degBound + 10600 * x.st.L + 23500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hF_valid := (hPre.inv.inv75.uAvoiding x.F hPre.F_mem).1
  have hF'_valid := (hPre.inv.inv75.uAvoiding x.F' hPre.F'_mem).1
  have ⟨hdeg1, hlen1⟩ := fan_deg_le_of_valid hF_valid hPre.ends_lt hPre.deg_le
  have ⟨hdeg2, hlen2⟩ := fan_deg_le_of_valid hF'_valid hPre.ends_lt hPre.deg_le
  have hPF1_le := hPre.inv.pref_le_L x.F hPre.F_mem
  have hPF2_le := hPre.inv.pref_le_L x.F' hPre.F'_mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hPre.inv.matchesUEdges.1 x.F hPre.F_mem
  obtain ⟨eF', heF'_prim, hFeF'⟩ := hPre.inv.matchesUEdges.1 x.F' hPre.F'_mem
  have heF_lt : eF.edge < x.cCfg.m := by
    have hmem := (hPre.inv.inv75.isSeparable.1 (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1).1
    rw [hE, Finset.mem_range] at hmem; exact hmem
  have heF'_lt : eF'.edge < x.cCfg.m := by
    have hmem := (hPre.inv.inv75.isSeparable.1 (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1).1
    rw [hE, Finset.mem_range] at hmem; exact hmem
  have hsetup := case1_setup_valid hPre.simp hPre.inv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
    (hPre.eNew_eq ▸ hPre.he_in_PF') (hPre.eNew_eq ▸ hPre.hsame)
  have hc1 := updatePathCase1_preserves hPre.simp hPre.inv hPre.F_mem hPre.F'_mem hPre.F_ne hPre.hnext
    (hPre.eNew_eq ▸ hPre.he_in_PF') (hPre.eNew_eq ▸ hPre.hsame)
  dsimp only at hsetup hc1
  set xv := pathEnd x.G x.F.center (x.st.pref x.F)
  set k' := (x.st.pref x.F').idxOf x.eNew
  set e1_val := (x.st.pref x.F).getD ((x.st.pref x.F).length - 1) x.eNew
  set e2_val := (x.st.pref x.F').getD (k' - 1) x.eNew
  set z1_val := (walkVerticesFrom x.G x.F.center (x.st.pref x.F)).getD ((x.st.pref x.F).length - 1) xv
  set z2_val := (walkVerticesFrom x.G x.F'.center (x.st.pref x.F')).getD (k' - 1) xv
  have hgetLast : (x.st.pref x.F).getLast? = some e1_val := by
    simpa [e1_val, hPre.eNew_eq] using hsetup.1
  have hk'_pos : 0 < k' := by simpa [k', hPre.eNew_eq] using hsetup.2.1.1
  have hk'_lt : k' < (x.st.pref x.F').length := by simpa [k', hPre.eNew_eq] using hsetup.2.1.2.1
  have he2_idx : (x.st.pref x.F')[k' - 1]'(by omega) = e2_val := by
    simpa [e2_val, k', hPre.eNew_eq] using hsetup.2.1.2.2 (by omega)
  have he1_memG : e1_val ∈ x.G.edges := by simpa [e1_val, hPre.eNew_eq] using hsetup.2.2.1.1
  have he1_ends : x.G.ends e1_val = s(xv, z1_val) := by
    simpa [e1_val, z1_val, xv, hPre.eNew_eq] using hsetup.2.2.1.2
  have he2_memG : e2_val ∈ x.G.edges := by simpa [e2_val, k', hPre.eNew_eq] using hsetup.2.2.2.1.1
  have he2_ends : x.G.ends e2_val = s(xv, z2_val) := by
    simpa [e2_val, z2_val, xv, k', hPre.eNew_eq] using hsetup.2.2.2.1.2
  have he1_lt_m : e1_val < x.cCfg.m := by rw [hE, Finset.mem_range] at he1_memG; exact he1_memG
  have he2_lt_m : e2_val < x.cCfg.m := by rw [hE, Finset.mem_range] at he2_memG; exact he2_memG
  have heNew_lt_fp : x.eNew < x.fpCfg.m := by
    have hP_spec := (x.G.vizingPath_spec hPre.inv.isPartial hF_valid (hPre.inv.nonTrivial x.F hPre.F_mem)).1
    have hmem := hP_spec.1.1.edges_mem (hPre.eNew_eq ▸ List.getElem_mem hPre.hnext)
    rw [hE, Finset.mem_range] at hmem; rw [hPre.m_eq]; exact hmem
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr11
  have he1p1_eq : e1p1 = e1_val + 1 := by
    have := (hr11 x.F hfid_some).2.2.2.2.2.2.2.2.2.2 rfl; rw [hgetLast] at this; exact this
  subst he1p1_eq
  sep_step
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hprev
  have he2p1_eq : e2p1 = e2_val + 1 := by
    have hget_k' : (x.st.pref x.F')[k']'hk'_lt = x.eNew := List.getElem_idxOf hk'_lt
    have := hprev x.fid2 x.F' hPre.fid2_some k' hk'_lt hget_k'
    simp only [hk'_pos, ↓reduceDIte, he2_idx] at this; exact this
  subst he2p1_eq
  sep_step
  have hxv_in_e1 : xv ∈ x.G.ends e1_val := by rw [he1_ends]; exact Sym2.mem_mk_left _ _
  have hxv_in_e2 : xv ∈ x.G.ends e2_val := by rw [he2_ends]; exact Sym2.mem_mk_left _ _
  sep_step from (x.cCfg, x.G, x.st.χ, ds) with hends1 hz1_lt _
  have hz1_eq : z1 = z1_val := by
    have := he1_ends.symm.trans hends1
    rw [Sym2.eq_iff] at this
    rcases this with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h.symm
    · exact absurd h2.symm (x.G.ne_of_ends_eq he1_memG he1_ends)
  subst hz1_eq
  sep_step from (x.cCfg, x.G, x.st.χ, ds) with hends2 hz2_lt _
  have hz2_eq : z2 = z2_val := by
    have := he2_ends.symm.trans hends2
    rw [Sym2.eq_iff] at this
    rcases this with ⟨_, h⟩ | ⟨_, h2⟩
    · exact h.symm
    · exact absurd h2.symm (x.G.ne_of_ends_eq he2_memG he2_ends)
  subst hz2_eq
  have h0_le_κ : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_vac1 : 1 ≤ 0 → x.st.χ e1_val ≠ some 0 → ∀ y ∈ x.G.ends e1_val, 0 ∈ x.G.miss x.cCfg.κ x.st.χ y :=
    fun h => by omega
  sep_step from (x.cCfg, x.uCfg, x.G, x.st.χ, x.st.U, x.idMap) with _ hbeta_eq
  simp only [↓reduceIte]
  have h0_vac2 : 1 ≤ 0 → Function.update x.st.χ e1_val none e2_val ≠ some 0 →
      ∀ y ∈ x.G.ends e2_val, 0 ∈ x.G.miss x.cCfg.κ (Function.update x.st.χ e1_val none) y :=
    fun h => by omega
  sep_step from (x.cCfg, x.uCfg, x.G, Function.update x.st.χ e1_val none, x.st.U, x.idMap)
  simp only [↓reduceIte]
  set χ₁ := Function.update (Function.update x.st.χ e1_val none) e2_val none
  have hfid_ne : x.fid ≠ x.fid2 := fun h => by
    have h1 := hPre.fid_some; rw [h, hPre.fid2_some] at h1
    exact hPre.F_ne (Option.some.inj h1.symm)
  have hed1 : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m := fun l hl => by
    have hm := (hF_valid.leaf_edges_mem l hl).1; rw [hE, Finset.mem_range] at hm; exact hm
  have hed2 : ∀ l ∈ x.F'.leaves, l.edge < x.cCfg.m := fun l hl => by
    have hm := (hF'_valid.leaf_edges_mem l hl).1; rw [hE, Finset.mem_range] at hm; exact hm
  let bfCtx : BothFinishCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, χ₁, x.st.U, x.idMap,
     x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb, x.fid, x.fid2, x.F, x.F', eF, eF', x.cap⟩
  have hbfPre : BothFinishPre bfCtx :=
    ⟨hPre.m_eq, hPre.fid_lt, hPre.fid2_lt, hfid_ne, hPre.fid_some, hPre.fid2_some, hPre.F_ne,
     hF_valid.nonempty, hF'_valid.nonempty,
     by simpa [bfCtx, χ₁, e1_val, e2_val, k', hPre.eNew_eq] using hsetup.2.2.2.2.2.1,
     by simpa [bfCtx, χ₁, e1_val, e2_val, k', hPre.eNew_eq] using hsetup.2.2.2.2.2.2.1,
     hed1, hed2, hFeF, hFeF', heF_lt, heF'_lt, le_trans hlen1 hPre.cap_ge, le_trans hlen2 hPre.cap_ge⟩
  sep_step from bfCtx
  dsimp only [bfCtx] at *
  set χ₂ := (vizingAt x.G x.cCfg.κ χ₁ x.F).1
  set χ₃ := (vizingAt x.G x.cCfg.κ χ₂ x.F').1
  set U₁ := eraseFanUEdge (eraseFanUEdge x.st.U x.F) x.F'
  have hxv_lt : xv < x.cCfg.n := hPre.ends_lt e1_val he1_memG xv hxv_in_e1
  have hβ_bounds : 1 ≤ beta ∧ beta ≤ x.cCfg.κ := by
    rw [hbeta_eq]; exact ⟨by simpa [e1_val, hPre.eNew_eq] using hsetup.2.2.2.2.1.1,
      by simpa [e1_val, hPre.eNew_eq] using hsetup.2.2.2.2.1.2.1⟩
  have hα_bounds : 1 ≤ x.F.prime ∧ x.F.prime ≤ x.cCfg.κ :=
    ⟨hsetup.2.2.2.2.1.2.2.1, hsetup.2.2.2.2.1.2.2.2⟩
  have hU₁_sep : x.G.IsSeparable x.cCfg.κ χ₃ U₁ := by
    simpa [χ₃, χ₂, χ₁, U₁, e1_val, e2_val, k', hPre.eNew_eq] using hsetup.2.2.2.2.2.2.2.1
  sep_step from (x.cCfg, x.uCfg, x.G, χ₃, U₁, idMap') with hins _ hins_pos _
  have hins_ok : EdgeGraph.IsInsertResult x.G x.cCfg.κ χ₃ U₁
      (.fan ⟨xv, z1_val, z2_val, e1_val, e2_val, beta, x.F.prime⟩)
      (some (insert (.fan ⟨xv, z1_val, z2_val, e1_val, e2_val, beta, x.F.prime⟩) U₁)) := by
    rw [hbeta_eq]
    simpa [χ₃, χ₂, χ₁, U₁, xv, z1_val, z2_val, e1_val, e2_val, k', hPre.eNew_eq] using
      hsetup.2.2.2.2.2.2.2.2
  have hd2_pos : 0 < d2 := by
    by_contra h0
    have hd2_0 : d2 = 0 := by omega
    simp only [hd2_0, ↓reduceIte] at hins
    have hsep_new : x.G.IsSeparable x.cCfg.κ χ₃
        (insert (.fan ⟨xv, z1_val, z2_val, e1_val, e2_val, beta, x.F.prime⟩) U₁) := by
      rw [hbeta_eq]
      simpa [χ₃, χ₂, χ₁, U₁, xv, z1_val, z2_val, e1_val, e2_val, k', hPre.eNew_eq] using
        hc1.1.inv75.isSeparable
    cases hins.1 hsep_new
  have hU'_eq : U' = insert (.fan ⟨xv, z1_val, z2_val, e1_val, e2_val, beta, x.F.prime⟩) U₁ :=
    (hins_pos hd2_pos).1
  have heS : x.eNew ∈ x.st.S := by
    rw [hPre.inv.inv75.S_eq_union, Finset.mem_biUnion]
    exact ⟨x.F', hPre.F'_mem, List.mem_toFinset.mpr hPre.he_in_PF'⟩
  have hfind_e : findFanOfEdge x.st.ℱ x.st.pref x.eNew = some x.F' := by
    rw [findFanOfEdge_eq_some_iff hPre.inv.inv75.pref_edge_disjoint]
    exact ⟨hPre.F'_mem, hPre.he_in_PF'⟩
  have hst'_eq : (updatePath x.G x.cCfg.κ x.st x.F).1 =
      ⟨χ₃, insert (.fan ⟨xv, z1_val, z2_val, e1_val, e2_val, beta, x.F.prime⟩) U₁,
       (x.st.ℱ.erase x.F).erase x.F', x.st.L, x.st.pref,
       x.st.S \ ((x.st.pref x.F).toFinset ∪ (x.st.pref x.F').toFinset),
       Function.update (Function.update x.st.removedAt x.F (some x.st.L)) x.F' (some x.st.L)⟩ := by
    dsimp only [updatePath]
    simp only [hPre.hnext, ↓reduceDIte, ← hPre.eNew_eq, heS, ↓reduceIte, hfind_e, hPre.hsame,
      hbeta_eq, χ₃, χ₂, χ₁, U₁, xv, z1_val, z2_val, e1_val, e2_val, k']
  have hpref_eq : ∀ F'' ∈ (x.st.ℱ.erase x.F).erase x.F',
      Function.update (Function.update x.st.pref x.F []) x.F' [] F'' = x.st.pref F'' := by
    intro F'' hF''
    obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hF''
    rw [Function.update_of_ne h1, Function.update_of_ne (Finset.mem_erase.mp h2).1]
  have hfm_mono : ∀ j F'',
      Function.update (Function.update x.fanMap x.fid none) x.fid2 none j = some F'' →
      x.fanMap j = some F'' := by
    intro j F'' h
    by_cases h1 : j = x.fid2
    · subst h1; simp at h
    · rw [Function.update_of_ne h1] at h
      by_cases h2 : j = x.fid
      · subst h2; simp at h
      · rwa [Function.update_of_ne h2] at h
  have hv1_le : (vizingAt x.G x.cCfg.κ χ₁ x.F).2 ≤ x.degBound + x.st.L + 1 := by
    have : (vizingAt x.G x.cCfg.κ χ₁ x.F).2 ≤ x.G.deg x.F.center + (x.st.pref x.F).length + 1 := by
      simpa [χ₁, e1_val, e2_val, k', hPre.eNew_eq] using hc1.2.2.2.2.1
    omega
  have hv2_le : (vizingAt x.G x.cCfg.κ χ₂ x.F').2 ≤ x.degBound + x.st.L + 1 := by
    have : (vizingAt x.G x.cCfg.κ χ₂ x.F').2 ≤ x.G.deg x.F'.center + (x.st.pref x.F').length + 1 := by
      simpa [χ₂, χ₁, e1_val, e2_val, k', hPre.eNew_eq] using hc1.2.2.2.2.2
    omega
  rw [hU'_eq, hst'_eq]; dsimp only
  sep_step

end Vizing.Sec7Prog
