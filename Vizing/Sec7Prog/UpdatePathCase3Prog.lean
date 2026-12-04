module

public import Vizing.Sec7Prog.UpdatePathModel
public import Vizing.Sec7Prog.FanPoolPath
public import Vizing.DS9.UCompInsert
public import Vizing.DS9.UCompOps

/-!
# Case 3 and Shared Helpers for Algorithm 5 (`Update-Path`) (`Vizing/Sec7Prog/UpdatePathCase3Prog.lean`)

Implements and verifies the factored helper and case procedures for Section 7.2 (`Update-Path`
and `activateTrivialFan`) on `(ColoringDS, UCompDS, FanPool)`:

* `activateFanAndDelDamProg` (`OMeets`, `5200 * (G.vizing κ χ F).2 + 160 * |F| + 3550`): deletes
  `e_F` from `U`, runs `vizingAtFanProg` (i.e. `Vizing(F)` + Lemma 5.9 query), and deletes any
  damaged u-component `g ∈ U \ {e_F}`. Shared by `activateTrivialFanProg` and `updatePathCase3Prog`.
* `clearAndDeleteFanProg` (`MeetsPriv`, `85 * |pref F| + 125 * |F| + 650`): clears `pref F` from
  `S` and deletes `F` from `FanPool`.
* `updatePathCase3Prog` (`OMeets`, `5650 * degBound + 5400 * st.L + 12500`): exact Word-RAM
  implementation of `updatePathCase3`.
* `updatePathBothFinishProg` (`OMeets`): shared 6-call core of Cases 1 and 2 (runs `vizingAtFan`
  on `F` and `F'`, deletes `e_F` and `e_{F'}`, clears and deletes `F` and `F'`).
* `updatePathCase2Prog` (`OMeets`, `11000 * degBound + 10600 * st.L + 19000`): Case 2 (opposite
  orientation).
* `updatePathCase1Prog` (`OMeets`, `11000 * degBound + 10600 * st.L + 23500`): Case 1 (same
  orientation, inserting the new u-fan `f = (x, z, z', β, α)`).
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Pure `FanPool` / `ReduceState` helper -/

/-- `degBound` helper for any active fan `F` whose center is active in `G`. -/
theorem fan_deg_le_of_valid {G : EdgeGraph ℕ ℕ} {κ n degBound : ℕ} {χ : ℕ → Option ℕ}
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F)
    (hends : ∀ e ∈ G.edges, ∀ v ∈ G.ends e, v < n)
    (hdeg : ∀ v ∈ activeVerts G n, G.deg v ≤ degBound) :
    G.deg F.center ≤ degBound ∧ F.leaves.length ≤ degBound := by
  have h0 := hF.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hF.nonempty)) (List.getElem_mem _)
  have hc_lt : F.center < n := hends _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
  have hc_act : F.center ∈ activeVerts G n :=
    mem_activeVerts.mpr ⟨hc_lt, Finset.card_pos.mpr ⟨_,
      Finset.mem_filter.mpr ⟨h0.1, h0.2 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
  have hd : G.deg F.center ≤ degBound := hdeg _ hc_act
  exact ⟨hd, le_trans hF.length_le_deg hd⟩

/-- `S \ A \ B = S \ (A ∪ B)`. -/
theorem sdiff_sdiff_eq_sdiff_union' {α : Type*} [DecidableEq α] (S A B : Finset α) :
    (S \ A) \ B = S \ (A ∪ B) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-! ### `activateFanAndDelDamProg`: shared core of `activateTrivialFan` and `updatePathCase3` -/

/-- Delete `e_F` from `U`, run `vizingAtFanProg` (`Vizing(F)` + Lemma 5.9 query), and delete any
damaged u-component `g` from `U₁ = eraseFanUEdge U F`. -/
wram_def activateFanAndDelDamProg (fDelFanUEdge fVizingAtFan fDelById : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  d1 := fDelFanUEdge(cH, uH, fpH, fid)
  dam := fVizingAtFan(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
  if 0 < dam {
    did := dam - 1
    d2 := fDelById(cH, uH, did)
    return 0
  } else {
    return 0
  }
}

structure ActivateFanDamCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : VizingFan ℕ ℕ
  eF : UEdge ℕ ℕ
  cap : ℕ

structure ActivateFanDamPre (x : ActivateFanDamCtx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  sep : x.G.IsSeparable x.cCfg.κ x.χ x.U
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fan_valid : x.G.IsVizingFan x.cCfg.κ x.χ x.F
  fan_edge : EdgeGraph.IsVizingFanOfUEdge x.F x.eF
  eF_mem : UComponent.edge x.eF ∈ x.U
  len_le : x.F.leaves.length ≤ x.cap

def activateFanDamSpec (w : ℕ) : OSpec DictState ActivateFanDamCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ ActivateFanDamPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let U₁ := eraseFanUEdge x.U x.F
      let q := x.G.vizingDamagedQuery x.cCfg.κ x.χ x.F
      let U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with | some g => U₁.erase g | none => U₁
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ r = 0⌝ *
      coloringDS w cH x.cCfg x.G (x.G.vizing x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (x.G.vizing x.cCfg.κ x.χ x.F).1 U₂ idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem activateFanAndDelDamProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelFanUEdge fVizingAtFan fDelById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (activateFanAndDelDamProg fDelFanUEdge fVizingAtFan fDelById))
    (isPriv : ℕ → Bool)
    (hDelUE : OMeets (rdictOracle w dp isPriv) w p fDelFanUEdge
      ((deleteFanUEdgeSpec w).withCost fun _ _ => 1740))
    (hVizFan : OMeets (rdictOracle w dp isPriv) w p fVizingAtFan
      ((vizingAtFanSpec w).withCost fun x _ =>
        5200 * (vizingAt x.G x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 380))
    (hDelById : OMeets (rdictOracle w dp isPriv) w p fDelById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((activateFanDamSpec w).withCost fun x _ =>
        5200 * (x.G.vizing x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 3550) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hF_valid := hPre.fan_valid
  have hU₁_eq : eraseFanUEdge x.U x.F = x.U.erase (.edge x.eF) :=
    eraseFanUEdge_eq_of_isVizingFanOfUEdge hPre.fan_edge
  have hU₁_sep : x.G.IsSeparable x.cCfg.κ x.χ (eraseFanUEdge x.U x.F) :=
    hPre.sep.subset (hU₁_eq ▸ Finset.erase_subset _ _)
  let delCtx : DeleteFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb,
     x.fid, x.F, x.eF⟩
  have hdelPre : DeleteFanUEdgePre delCtx := ⟨hPre.fid_lt, hPre.fid_some, hPre.fan_edge, by
    have hmem := (hPre.sep.1 (.edge x.eF) hPre.eF_mem).1
    rw [hE, Finset.mem_range] at hmem; exact hmem⟩
  sep_step from delCtx
  dsimp only [delCtx] at *
  have hedges_lt : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m := fun l hl => by
    have hmem := (hF_valid.leaf_edges_mem l hl).1
    rw [hE, Finset.mem_range] at hmem; exact hmem
  have hvaf_eq : vizingAtFan x.χ x.F = x.F := vizingAtFan_eq_self_of_isVizingFan hF_valid
  have hva_eq : vizingAt x.G x.cCfg.κ x.χ x.F = x.G.vizing x.cCfg.κ x.χ x.F :=
    vizingAt_eq_vizing_of_isVizingFan hF_valid
  let vfCtx : VizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.χ, eraseFanUEdge x.U x.F, idMap', x.ℱ, x.fanMap, x.pref, x.S,
     x.fb, x.lb, x.fid, x.F, x.cap⟩
  have hvfPre : VizingAtFanPre vfCtx :=
    ⟨hPre.m_eq, hPre.fid_lt, hPre.fid_some, hF_valid.nonempty,
     by rw [hvaf_eq]; exact hF_valid, hedges_lt, hPre.len_le⟩
  sep_step from vfCtx with _ hfind hpos hzero hdam_eq
  dsimp only [vfCtx] at *
  rw [hvaf_eq] at hfind hpos hzero hdam_eq
  rw [hva_eq]
  have hfc := findComponent_eq_of_isFindComponentResult hU₁_sep hfind
  sep_step
  · -- `0 < dam`
    have hdam_pos : 0 < dam := by wr_omega
    rw [hdam_eq] at hdam_pos
    obtain ⟨g, hmap_g, _, _, hdid_lt⟩ := hpos hdam_pos
    rw [← hdam_eq] at hmap_g hdid_lt
    have hfc_some : EdgeGraph.findComponent (eraseFanUEdge x.U x.F)
        (x.G.vizingDamagedQuery x.cCfg.κ x.χ x.F).1 (x.G.vizingDamagedQuery x.cCfg.κ x.χ x.F).2 =
        some g := by
      rw [hfc, ← hdam_eq, ite_eq_right (fun h => absurd h (by wr_omega : dam ≠ 0)), hmap_g]
    sep_step
    sep_step from (x.cCfg, x.uCfg, x.G, (x.G.vizing x.cCfg.κ x.χ x.F).1,
        eraseFanUEdge x.U x.F, idMap')
    rw [hmap_g, hfc_some]; dsimp only
    sep_step
  · -- `dam = 0`
    have hdam_0 : dam = 0 := by wr_omega
    have hfc_none : EdgeGraph.findComponent (eraseFanUEdge x.U x.F)
        (x.G.vizingDamagedQuery x.cCfg.κ x.χ x.F).1 (x.G.vizingDamagedQuery x.cCfg.κ x.χ x.F).2 =
        none := by
      rw [hfc, ← hdam_eq, hdam_0]; rfl
    rw [hfc_none]; dsimp only
    sep_step

/-! ### `clearAndDeleteFanProg`: clear `pref F` and delete `F` from `FanPool` -/

/-- Clear `pref F` from `S` and delete `F` from `FanPool`. -/
wram_def clearAndDeleteFanProg (fPathClear fFanDel : ℕ) (fpH, fid) {
  d1 := fPathClear(fpH, fid)
  d2 := fFanDel(fpH, fid)
  return 0
}

def clearAndDeleteFanSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ fid < cfg.m ∧ fanMap fid = some F⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args r =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ r = 0⌝ *
      fanPoolDS w fpH cfg G (ℱ.erase F) (Function.update fanMap fid none)
        (Function.update pref F []) (S \ (pref F).toFinset) fb lb

theorem clearAndDeleteFanProg_meetsPriv {w : ℕ} {p : Program} {f fPathClear fFanDel : ℕ}
    (hp : p.procs[f]? = some (clearAndDeleteFanProg fPathClear fFanDel))
    (hPathClear : MeetsPriv w p fPathClear ((fanPathClearSpec w).withCost fun x _ =>
      85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length + 145))
    (hFanDel : MeetsPriv w p fFanDel ((fanPoolDeleteSpec w).withCost fun x _ =>
      125 * x.2.2.2.2.2.2.2.2.leaves.length + 450)) :
    MeetsPriv w p f ((clearAndDeleteFanSpec w).withCost fun x _ =>
      85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length +
      125 * x.2.2.2.2.2.2.2.2.leaves.length + 650) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hPC' := hPathClear isPriv
  have hFD' := hFanDel isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F⟩ with hfid_lt hfid_some
  sep_words
  sep_step from (cfg, G, ℱ, fanMap, pref, S, fb, lb, F)
  have hupd_empty : Function.update pref F [] F = [] := Function.update_self F [] pref
  sep_step from (cfg, G, ℱ, fanMap, Function.update pref F [], S \ (pref F).toFinset, fb, lb, F)
  sep_step

/-! ### `updatePathCase3Prog`: Case 3 & pre-maximal branch of `Update-Path` -/

/-- Exact Word-RAM implementation of `updatePathCase3`. -/
wram_def updatePathCase3Prog (fReadField fActDam fClearDel fLookupVert fDelFanUEdge : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  y := fReadField(fpH, fid, 9)
  d1 := fActDam(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
  d2 := fClearDel(fpH, fid)
  id2 := fLookupVert(fpH, y)
  if 0 < id2 {
    fid2 := id2 - 1
    d3 := fDelFanUEdge(cH, uH, fpH, fid2)
    d4 := fClearDel(fpH, fid2)
    return 0
  } else {
    return 0
  }
}

structure UpdatePathCase3Ctx where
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
  F : VizingFan ℕ ℕ
  cap : ℕ

structure UpdatePathCase3Pre (x : UpdatePathCase3Ctx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  isPartial : x.G.IsPartialColoring x.cCfg.κ x.st.χ
  inv75 : Invariant7_5 x.G x.cCfg.κ x.α x.st
  matchesUEdges : FansMatchUEdges x.st.U x.α x.st.ℱ
  nonTrivial : ∀ F' ∈ x.st.ℱ, ¬ F'.IsTrivial x.G x.cCfg.κ x.st.χ
  pref_le_L : ∀ F' ∈ x.st.ℱ, (x.st.pref F').length ≤ x.st.L
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  max_pref : x.st.pref x.F = x.G.vizingPath x.cCfg.κ x.st.χ x.F

def updatePathCase3Spec (w : ℕ) : OSpec DictState UpdatePathCase3Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ UpdatePathCase3Pre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ),
      let st' := (updatePathCase3 x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        (∀ F'' ∈ st'.ℱ, pref' F'' = st'.pref F'') ∧
        (∀ j F'', fanMap' j = some F'' → x.fanMap j = some F'')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' pref' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem updatePathCase3Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fActDam fClearDel fLookupVert fDelFanUEdge : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (updatePathCase3Prog fReadField fActDam fClearDel fLookupVert fDelFanUEdge))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hActDam : OMeets (rdictOracle w dp isPriv) w p fActDam
      ((activateFanDamSpec w).withCost fun x _ =>
        5200 * (x.G.vizing x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 3550))
    (hClearDel : OMeets (rdictOracle w dp isPriv) w p fClearDel
      (((clearAndDeleteFanSpec w).withCost fun x _ =>
        85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length +
        125 * x.2.2.2.2.2.2.2.2.leaves.length + 650).toOSpec DictState))
    (hLookupVert : OMeets (rdictOracle w dp isPriv) w p fLookupVert
      (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hDelUE : OMeets (rdictOracle w dp isPriv) w p fDelFanUEdge
      ((deleteFanUEdgeSpec w).withCost fun _ _ => 1740)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathCase3Spec w).withCost fun x _ =>
        5650 * x.degBound + 5400 * x.st.L + 12500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hFA := hPre.inv75.uAvoiding x.F hPre.F_mem
  have hF_valid := hFA.1
  have hF_nt := hPre.nonTrivial x.F hPre.F_mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hPre.matchesUEdges.1 x.F hPre.F_mem
  have heF_U : UComponent.edge eF ∈ x.st.U := (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1
  have ⟨hdegF, hlenF⟩ := fan_deg_le_of_valid hF_valid hPre.ends_lt hPre.deg_le
  have hPF_le : (x.st.pref x.F).length ≤ x.st.L := hPre.pref_le_L x.F hPre.F_mem
  have hv_steps : (x.G.vizing x.cCfg.κ x.st.χ x.F).2 ≤ x.degBound + x.st.L + 1 := by
    have h1 := (x.G.vizing_spec hPre.isPartial hF_valid).2.1
    rw [← hPre.max_pref] at h1; omega
  have hy_eq_end : pathEnd x.G x.F.center (x.st.pref x.F) = x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F := by
    rw [hPre.max_pref]
    exact pathEnd_eq_of_isPathFrom (x.G.vizingPath_spec hPre.isPartial hF_valid hF_nt).1.1.1
  have hy_lt_n : x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F < x.fpCfg.n := by
    rw [hPre.n_eq]
    exact vizingPathEnd_lt_n hPre.isPartial hPre.ends_lt hF_valid hF_nt
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr9
  have hy_val : y = x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F :=
    ((hr9 x.F hfid_some).2.2.2.2.2.2.2.2.1 rfl).trans hy_eq_end
  subst hy_val
  let actCtx : ActivateFanDamCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.st.χ, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.st.pref, x.st.S,
     x.fb, x.lb, x.fid, x.F, eF, x.cap⟩
  have hactPre : ActivateFanDamPre actCtx :=
    ⟨hPre.m_eq, hPre.inv75.isSeparable, hPre.fid_lt, hPre.fid_some, hF_valid, hFeF, heF_U,
     le_trans hlenF hPre.cap_ge⟩
  sep_step from actCtx
  dsimp only [actCtx] at *
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb, x.F)
  sep_step from (x.fpCfg, x.G, x.st.ℱ.erase x.F, Function.update x.fanMap x.fid none,
      Function.update x.st.pref x.F [], x.st.S \ (x.st.pref x.F).toFinset, x.fb, x.lb) with
    hid2_0 hid2_pos
  have hvd1 : FansVertexDisjoint (x.st.ℱ.erase x.F) := fun F₁ h1 F₂ h2 hne =>
    hPre.inv75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
  set U₁ := eraseFanUEdge x.st.U x.F
  set q := x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F
  set U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with | some g => U₁.erase g | none => U₁
  sep_step
  · -- `0 < id2`: some `F' ∈ ℱ \ {F}` contains `y`
    have hid2_gt0 : 0 < id2 := by wr_omega
    obtain ⟨F', hmapF', hF'_er, hy_in_F', hfid2_lt⟩ := hid2_pos hid2_gt0
    have hF'_ne : F' ≠ x.F := (Finset.mem_erase.mp hF'_er).1
    have hF'_mem : F' ∈ x.st.ℱ := (Finset.mem_erase.mp hF'_er).2
    have hfind_some : findFanOfVertex (x.st.ℱ.erase x.F) (x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F) =
        some F' := by
      rw [findFanOfVertex_eq_some_iff hvd1]
      exact ⟨hF'_er, List.mem_toFinset.mpr hy_in_F'⟩
    have hF'_valid := (hPre.inv75.uAvoiding F' hF'_mem).1
    have ⟨_, hlenF'⟩ := fan_deg_le_of_valid hF'_valid hPre.ends_lt hPre.deg_le
    have hPF'_le : (x.st.pref F').length ≤ x.st.L := hPre.pref_le_L F' hF'_mem
    obtain ⟨eF', heF'_prim, hFeF'⟩ := hPre.matchesUEdges.1 F' hF'_mem
    have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
    have heF'_lt : eF'.edge < x.cCfg.m := by
      have hmem := (hPre.inv75.isSeparable.1 (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1).1
      rw [hE, Finset.mem_range] at hmem; exact hmem
    sep_step
    let del2Ctx : DeleteFanUEdgeCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, (x.G.vizing x.cCfg.κ x.st.χ x.F).1, U₂, idMap',
       x.st.ℱ.erase x.F, Function.update x.fanMap x.fid none, Function.update x.st.pref x.F [],
       x.st.S \ (x.st.pref x.F).toFinset, x.fb, x.lb, id2 - 1, F', eF'⟩
    have hdel2Pre : DeleteFanUEdgePre del2Ctx := ⟨hfid2_lt, hmapF', hFeF', heF'_lt⟩
    sep_step from del2Ctx
    dsimp only [del2Ctx] at *
    have hpref_F'_eq : Function.update x.st.pref x.F [] F' = x.st.pref F' :=
      Function.update_of_ne hF'_ne _ _
    sep_step from (x.fpCfg, x.G, x.st.ℱ.erase x.F, Function.update x.fanMap x.fid none,
        Function.update x.st.pref x.F [], x.st.S \ (x.st.pref x.F).toFinset, x.fb, x.lb, F')
    rw [hpref_F'_eq]
    have hres_eq : (updatePathCase3 x.G x.cCfg.κ x.st x.F).1 =
        ⟨(x.G.vizing x.cCfg.κ x.st.χ x.F).1, eraseFanUEdge U₂ F',
          (x.st.ℱ.erase x.F).erase F', x.st.L, x.st.pref,
          (x.st.S \ (x.st.pref x.F).toFinset) \ (x.st.pref F').toFinset,
          Function.update (Function.update x.st.removedAt x.F (some x.st.L)) F' (some x.st.L)⟩ := by
      dsimp only [updatePathCase3]; rw [hfind_some]; dsimp only [U₂, U₁, q]
      congr 1
      cases EdgeGraph.findComponent (eraseFanUEdge x.st.U x.F)
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
    have hpref_eq : ∀ F'' ∈ (x.st.ℱ.erase x.F).erase F',
        Function.update (Function.update x.st.pref x.F []) F' [] F'' = x.st.pref F'' := by
      intro F'' hF''
      obtain ⟨h1, h2⟩ := Finset.mem_erase.mp hF''
      rw [Function.update_of_ne h1, Function.update_of_ne (Finset.mem_erase.mp h2).1]
    have hfm_mono : ∀ j F'',
        Function.update (Function.update x.fanMap x.fid none) (id2 - 1) none j = some F'' →
        x.fanMap j = some F'' := by
      intro j F'' h
      by_cases h1 : j = id2 - 1
      · subst h1; simp at h
      · rw [Function.update_of_ne h1] at h
        by_cases h2 : j = x.fid
        · subst h2; simp at h
        · rwa [Function.update_of_ne h2] at h
    rw [hres_eq]; dsimp only
    sep_step
  · -- `id2 = 0`: no `F' ∈ ℱ \ {F}` contains `y`
    have hid2_eq0 : id2 = 0 := by wr_omega
    have hfind_none : findFanOfVertex (x.st.ℱ.erase x.F) (x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F) =
        none := by
      rw [findFanOfVertex_eq_none_iff]
      intro F' hF' hm
      exact hid2_0.mp hid2_eq0 F' hF' (List.mem_toFinset.mp hm)
    have hres_eq : (updatePathCase3 x.G x.cCfg.κ x.st x.F).1 =
        ⟨(x.G.vizing x.cCfg.κ x.st.χ x.F).1, U₂, x.st.ℱ.erase x.F, x.st.L, x.st.pref,
          x.st.S \ (x.st.pref x.F).toFinset, Function.update x.st.removedAt x.F (some x.st.L)⟩ := by
      dsimp only [updatePathCase3]; rw [hfind_none]; dsimp only [U₂, U₁, q]
      congr 1
      cases EdgeGraph.findComponent (eraseFanUEdge x.st.U x.F)
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
        (x.G.vizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
    have hpref_eq : ∀ F'' ∈ x.st.ℱ.erase x.F, Function.update x.st.pref x.F [] F'' = x.st.pref F'' := by
      intro F'' hF''; rw [Function.update_of_ne (Finset.mem_erase.mp hF'').1]
    have hfm_mono : ∀ j F'',
        Function.update x.fanMap x.fid none j = some F'' → x.fanMap j = some F'' := by
      intro j F'' h
      by_cases h2 : j = x.fid
      · subst h2; simp at h
      · rwa [Function.update_of_ne h2] at h
    rw [hres_eq]; dsimp only
    sep_step


end Vizing.Sec7Prog
