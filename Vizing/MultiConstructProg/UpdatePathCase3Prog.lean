module

public import Vizing.DS9.UCompDelete
public import Vizing.MultiConstructProg.MultiFanPoolPath
public import Vizing.MultiConstructProg.UpdatePathModel
public import Vizing.MultiConstruct.UpdatePathCase3

/-!
# Multigraph `Update-Path` Case 3 and Shared Fan-Removal Subroutines (`Vizing/MultiConstructProg/UpdatePathCase3Prog.lean`)

Implements and verifies:
* `removeMultiFanFullProg` (`OMeets`, `125 * |F| + 280 * |pref F| + 2650`): deletes `e_F` from
  `UCompDS`, clears `P_F` from `FanPool` and `keyPar` from dictionary `D`, and deletes `F` from
  `multiFanPoolDS`. Reused across Case 1, Case 2, Case 2', and Case 3.
* `maybeDelByIdProg` (`OMeets`, `1580`): deletes damaged component `dam - 1` from `UCompDS` when
  `0 < dam`.
* `maybeRemoveAtYProg` (`OMeets`): looks up `y` in `multiFanPoolDS` via `fanPoolLookupVert` and
  calls `removeMultiFanFullProg` on `fid2 = idY - 1` when `0 < idY`.
* `multiUpdatePathCase3Prog` (`OMeets`, `10775 * degBound + 5200 * μ + 5760 * st.L + 15700`):
  implements `multiUpdatePathCase3 G κ st F`, maintaining `MultiReduceInv`, `MultiReduceDelta`,
  `ParDictInv`, and `MultiFanPoolDS` (with `prefDS` agreeing with `st'.pref` on all `F' ∈ st'.ℱ`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

private theorem mem_toPoolFan_vertices_iff (F : MultiVizingFan ℕ ℕ) (y : ℕ) :
    y ∈ (toPoolFan F).vertices ↔ y ∈ F.vertexSet := by
  simp [toPoolFan, VizingFan.vertices, VizingFan.leafVertices, MultiVizingFan.vertexSet,
    MultiVizingFan.vertices, MultiVizingFan.leafVertices]

/-! ### `removeMultiFanFullProg`: delete `e_F`, clear `P_F` + `keyPar`, delete `F` -/

/-- Delete `e_F` from `UCompDS`, clear `P_F` from `FanPool` and `keyPar` from dict `D`, and delete
`F` from `multiFanPoolDS`. -/
wram_def removeMultiFanFullProg (fDelUEdge fPathClearFull fFanDel : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid) {
  d1 := fDelUEdge(cH, uH, fpH, fid)
  d2 := fPathClearFull(cH, fpH, dictH, fid)
  d3 := fFanDel(fpH, metaBuf, fid)
  return 0
}

structure RemoveMultiFanFullCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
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
  F : MultiVizingFan ℕ ℕ
  eF : UEdge ℕ ℕ

structure RemoveMultiFanFullPre (x : RemoveMultiFanFullCtx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fan_edge : EdgeGraph.IsMultiVizingFanOfUEdge x.F x.eF
  eF_lt : x.eF.edge < x.cCfg.m
  pref_sub : (x.prefDS x.F).toFinset ⊆ x.S
  ends_inj : ∀ e₁ ∈ x.S, ∀ e₂ ∈ x.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂

def removeMultiFanFullSpec (w : ℕ) : OSpec DictState RemoveMultiFanFullCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid] ∧
        RemoveMultiFanFullPre x ∧ ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.prefDS x.S x.fb x.lb
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid] ∧ r = 0 ∧
        ParDictInv x.G (x.S \ (x.prefDS x.F).toFinset) ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ (eraseMultiFanUEdge x.U x.F) idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (x.ℱ.erase x.F)
        (Function.update x.fanMap x.fid none) x.fMeta
        (Function.update x.prefDS x.F []) (x.S \ (x.prefDS x.F).toFinset) x.fb x.lb

theorem removeMultiFanFullProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelUEdge fPathClearFull fFanDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (removeMultiFanFullProg fDelUEdge fPathClearFull fFanDel))
    (isPriv : ℕ → Bool)
    (hDelUEdge : OMeets (rdictOracle w dp isPriv) w p fDelUEdge
      ((deleteMultiFanUEdgeSpec w).withCost fun _ _ => 1740))
    (hPathClear : OMeets (rdictOracle w dp isPriv) w p fPathClearFull
      ((multiPathClearFullSpec w).withCost fun x _ => 280 * (x.pref x.F).length + 300))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((removeMultiFanFullSpec w).withCost fun x _ =>
        125 * x.F.leaves.length + 280 * (x.prefDS x.F).length + 2650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  let dCtx : DeleteMultiFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.S, x.fb, x.lb, metaBuf, x.fid, x.F, x.eF⟩
  have hdPre : DeleteMultiFanUEdgePre dCtx :=
    ⟨hPre.fid_lt, hPre.fid_some, hPre.fan_edge, hPre.eF_lt⟩
  sep_step from dCtx with _ hpres1
  dsimp only [dCtx] at hpres1 ⊢
  have hPar1 : ParDictInv x.G x.S ds_1 := ParDictInv.of_preservesNonPsi hpres1 hPar
  let cCtx : MultiClearFullCtx :=
    ⟨x.cCfg, x.fpCfg, x.G, x.χ, x.ℱ, x.fanMap, x.fMeta, x.prefDS, x.S, x.fb, x.lb, metaBuf, x.F⟩
  have hc_m : cCtx.fpCfg.m = cCtx.cCfg.m := hPre.fp_m
  have hc_fid : x.fid < cCtx.fpCfg.m := hPre.fid_lt
  have hc_some : cCtx.fanMap x.fid = some cCtx.F := hPre.fid_some
  have hc_sub : (cCtx.pref cCtx.F).toFinset ⊆ cCtx.S := hPre.pref_sub
  have hc_inj : ∀ e₁ ∈ cCtx.S, ∀ e₂ ∈ cCtx.S, cCtx.G.ends e₁ = cCtx.G.ends e₂ → e₁ = e₂ := hPre.ends_inj
  sep_step from cCtx with hpres2 hPar2
  dsimp only [cCtx] at hpres2 hPar2 ⊢
  sep_words
  sep_apply uCompDS_of_preservesNonPar hpres2 (by assumption)
  have hpref_empty : Function.update x.prefDS x.F [] x.F = [] := Function.update_self _ _ _
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, Function.update x.prefDS x.F [],
      x.S \ (x.prefDS x.F).toFinset, x.fb, x.lb, x.F)
  sep_step

/-! ### `maybeDelByIdProg`: conditionally delete damaged component `dam - 1` -/

/-- If `0 < dam`, delete component `dam - 1` from `UCompDS`; otherwise no-op. -/
wram_def maybeDelByIdProg (fDelById : ℕ) (cH, uH, dam) {
  if 0 < dam {
    id := dam - 1
    d := fDelById(cH, uH, id)
    return 0
  } else {
    return 0
  }
}

structure MaybeDelByIdCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  q1 : ℕ
  q2 : ℕ
  dam : ℕ
  S : Finset ℕ

structure MaybeDelByIdPre (x : MaybeDelByIdCtx) : Prop where
  sep : ∃ χ₀, x.G.IsSeparable x.cCfg.κ χ₀ x.U
  find_res : EdgeGraph.IsFindComponentResult x.U x.q1 x.q2
    (if x.dam = 0 then none else x.idMap (x.dam - 1))
  pos_spec : 0 < x.dam →
    ∃ g, x.idMap (x.dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt x.q1 = some x.q2 ∧ x.dam - 1 < x.cCfg.m

def maybeDelByIdSpec (w : ℕ) : OSpec DictState MaybeDelByIdCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, x.dam] ∧ MaybeDelByIdPre x ∧ ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      let U' := match EdgeGraph.findComponent x.U x.q1 x.q2 with
        | some g => x.U.erase g
        | none => x.U
      ⌜args = [cH, uH, x.dam] ∧ r = 0 ∧ ParDictInv x.G x.S ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ U' idMap' ds'

theorem maybeDelByIdProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fDelById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (maybeDelByIdProg fDelById))
    (isPriv : ℕ → Bool)
    (hDelById : OMeets (rdictOracle w dp isPriv) w p fDelById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((maybeDelByIdSpec w).withCost fun _ _ => 1580) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  obtain ⟨χ₀, hsep0⟩ := hPre.sep
  have hfc := findComponent_eq_of_isFindComponentResult hsep0 hPre.find_res
  sep_step
  · -- `0 < dam`
    have hdam_ne0 : x.dam ≠ 0 := by omega
    obtain ⟨g, hmap_g, _, _, hid_lt⟩ := hPre.pos_spec hcond
    have hfc_g : EdgeGraph.findComponent x.U x.q1 x.q2 = some g := by
      rw [hfc]; simp only [hdam_ne0, ↓reduceIte]; exact hmap_g
    sep_step; subst hid
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap) with _ hpres _
    have hPar' : ParDictInv x.G x.S ds_1 := ParDictInv.of_preservesNonPsi hpres hPar
    simp only [hmap_g, hfc_g]
    sep_step
  · -- `dam = 0`
    have hdam0 : x.dam = 0 := by omega
    have hfc_none : EdgeGraph.findComponent x.U x.q1 x.q2 = none := by
      rw [hfc]; simp only [hdam0, ↓reduceIte]
    simp only [hfc_none]
    sep_step

/-! ### `maybeRemoveAtYProg`: lookup `y` in `multiFanPoolDS` and remove `F'` if present -/

/-- Look up vertex `y` in `multiFanPoolDS` and, if some fan `F'` contains `y`, remove `F'` via
`removeMultiFanFullProg`. -/
wram_def maybeRemoveAtYProg (fLookupVert fRemoveFull : ℕ)
    (cH, uH, fpH, metaBuf, dictH, y) {
  idY := fLookupVert(fpH, y)
  if 0 < idY {
    fid2 := idY - 1
    d := fRemoveFull(cH, uH, fpH, metaBuf, dictH, fid2)
    return 0
  } else {
    return 0
  }
}

structure MaybeRemoveAtYCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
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
  y : ℕ
  degBound : ℕ
  L : ℕ

structure MaybeRemoveAtYPre (x : MaybeRemoveAtYCtx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  fp_n : x.fpCfg.n = x.cCfg.n
  y_lt : x.y < x.cCfg.n
  vd : MultiFansVertexDisjoint x.ℱ
  pref_sub : ∀ F' ∈ x.ℱ, (x.prefDS F').toFinset ⊆ x.S
  ends_inj : ∀ e₁ ∈ x.S, ∀ e₂ ∈ x.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂
  fan_bounds : ∀ F' ∈ x.ℱ,
    (∃ eF', EdgeGraph.IsMultiVizingFanOfUEdge F' eF' ∧ eF'.edge < x.cCfg.m) ∧
    F'.leaves.length ≤ x.degBound ∧ (x.prefDS F').length ≤ x.L

def maybeRemoveAtYSpec (w : ℕ) : OSpec DictState MaybeRemoveAtYCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.y] ∧
        MaybeRemoveAtYPre x ∧ ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.prefDS x.S x.fb x.lb
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (fanMap' : ℕ → Option (MultiVizingFan ℕ ℕ)) (prefDS' : MultiVizingFan ℕ ℕ → List ℕ),
      let U' := match findMultiFanOfVertex x.ℱ x.y with
        | some F' => eraseMultiFanUEdge x.U F'
        | none => x.U
      let ℱ' := match findMultiFanOfVertex x.ℱ x.y with
        | some F' => x.ℱ.erase F'
        | none => x.ℱ
      let S' := match findMultiFanOfVertex x.ℱ x.y with
        | some F' => x.S \ (x.prefDS F').toFinset
        | none => x.S
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.y] ∧ r = 0 ∧
        ParDictInv x.G S' ds' ∧
        (∀ F'' ∈ ℱ', prefDS' F'' = x.prefDS F'') ∧
        (∀ fid F'', fanMap' fid = some F'' → x.fanMap fid = some F'') ∧
        (∀ fid F'', x.fanMap fid = some F'' → F'' ∈ ℱ' → fanMap' fid = some F'')⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G ℱ' fanMap' x.fMeta prefDS' S' x.fb x.lb

theorem maybeRemoveAtYProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fLookupVert fRemoveFull : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (maybeRemoveAtYProg fLookupVert fRemoveFull))
    (isPriv : ℕ → Bool)
    (hLookupVert : OMeets (rdictOracle w dp isPriv) w p fLookupVert
      (((fanPoolLookupVertSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hRemoveFull : OMeets (rdictOracle w dp isPriv) w p fRemoveFull
      ((removeMultiFanFullSpec w).withCost fun x _ =>
        125 * x.F.leaves.length + 280 * (x.prefDS x.F).length + 2650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((maybeRemoveAtYSpec w).withCost fun x _ =>
        125 * x.degBound + 280 * x.L + 2750) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  have hy_lt : x.y < x.fpCfg.n := by rw [hPre.fp_n]; exact hPre.y_lt
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.prefDS x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.prefDS pPref metaL := by assumption
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hr0 hrpos
  sep_apply multiFanPoolDS_intro hM
  sep_step
  · -- `0 < idY`
    obtain ⟨Fp, hpmap, hFp_mem, hy_Fp, hfid2_lt⟩ := hrpos hcond
    have hmap_some : ∃ F', x.fanMap (idY - 1) = some F' ∧ toPoolFan F' = Fp := by
      cases hm : x.fanMap (idY - 1) with
      | none => simp [poolMap, hm] at hpmap
      | some F' => simp [poolMap, hm] at hpmap; exact ⟨F', rfl, hpmap⟩
    obtain ⟨F', hF'map, hFp_eq⟩ := hmap_some
    have hF'mem : F' ∈ x.ℱ := (hM.fan_mem_F (idY - 1) F' hF'map).1
    have hy_in_F' : x.y ∈ F'.vertexSet := by
      rw [← hFp_eq, mem_toPoolFan_vertices_iff] at hy_Fp; exact hy_Fp
    have hfind_eq : findMultiFanOfVertex x.ℱ x.y = some F' :=
      (fanPoolLookupVert_spec_of_multiFans hPre.vd x.y).1 F' hF'mem hy_in_F'
    obtain ⟨⟨eF', hFeF', heF'_lt⟩, hF'_len, hPF'_len⟩ := hPre.fan_bounds F' hF'mem
    sep_step
    let rCtx : RemoveMultiFanFullCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.χ, x.U, x.idMap, x.ℱ, x.fanMap, x.fMeta,
       x.prefDS, x.S, x.fb, x.lb, idY - 1, F', eF'⟩
    have hrPre : RemoveMultiFanFullPre rCtx :=
      ⟨hPre.fp_m, hfid2_lt, hF'map, hFeF', heF'_lt, hPre.pref_sub F' hF'mem, hPre.ends_inj⟩
    sep_step from rCtx with hPar'
    dsimp only [rCtx] at hPar' ⊢
    simp only [hfind_eq]
    have hpref_ag : ∀ F'' ∈ x.ℱ.erase F', Function.update x.prefDS F' [] F'' = x.prefDS F'' :=
      fun F'' hF'' => Function.update_of_ne (Finset.mem_erase.mp hF'').1 _ _
    have hmap_sub : ∀ fid F'', Function.update x.fanMap (idY - 1) none fid = some F'' → x.fanMap fid = some F'' := by
      intro fid F'' hm
      by_cases h : fid = idY - 1
      · subst h; simp at hm
      · rwa [Function.update_of_ne h] at hm
    have hmap_keep : ∀ fid F'', x.fanMap fid = some F'' → F'' ∈ x.ℱ.erase F' →
        Function.update x.fanMap (idY - 1) none fid = some F'' := by
      intro fid F'' hm hmem
      have hne : fid ≠ idY - 1 := by
        intro h; subst h; rw [hF'map] at hm
        exact (Finset.mem_erase.mp hmem).1 (Option.some.inj hm).symm
      rw [Function.update_of_ne hne]; exact hm
    sep_step
  · -- `idY = 0`
    have hno : ∀ F' ∈ x.ℱ, x.y ∉ F'.vertexSet := by
      intro F' hF' hy
      have hmem : toPoolFan F' ∈ poolSet x.ℱ := Finset.mem_image_of_mem _ hF'
      have hy' : x.y ∈ (toPoolFan F').vertices := (mem_toPoolFan_vertices_iff F' x.y).mpr hy
      exact (hr0.mp (by omega)) (toPoolFan F') hmem hy'
    have hfind_none : findMultiFanOfVertex x.ℱ x.y = none :=
      (fanPoolLookupVert_spec_of_multiFans hPre.vd x.y).2 hno
    simp only [hfind_none]
    sep_step

/-! ### `multiUpdatePathCase3Prog`: complete Case 3 implementation -/

/-- Execute Case 3 of multigraph `Update-Path` (`multiUpdatePathCase3 G κ st F`): delete `e_F`,
run `multiVizingAtFanProg`, delete damaged component `dam`, clear `P_F` + `keyPar`, delete `F`,
and remove any fan `F'` containing `y`. -/
wram_def multiUpdatePathCase3Prog
    (fDelUEdge fVizingAtFan fMaybeDelById fPathClearFull fFanDel fMaybeRemoveAtY : ℕ)
    (cH, uH, fpH, metaBuf, dictH, fid, vBuf, eBuf, pBuf, outBuf) {
  d1 := fDelUEdge(cH, uH, fpH, fid)
  dam := fVizingAtFan(cH, uH, fpH, metaBuf, fid, vBuf, eBuf, pBuf, outBuf)
  y := mem[outBuf]
  mem[outBuf] := 0
  d2 := fMaybeDelById(cH, uH, dam)
  d3 := fPathClearFull(cH, fpH, dictH, fid)
  d4 := fFanDel(fpH, metaBuf, fid)
  d5 := fMaybeRemoveAtY(cH, uH, fpH, metaBuf, dictH, y)
  return 0
}

structure MultiUpdatePathCase3Ctx where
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

structure MultiUpdatePathCase3Pre (x : MultiUpdatePathCase3Ctx) : Prop where
  fp_m : x.fpCfg.m = x.cCfg.m
  fp_n : x.fpCfg.n = x.cCfg.n
  deg_le : ∀ v, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  isPartial : x.G.IsPartialColoring x.cCfg.κ x.st.χ
  inv75 : MultiInvariant7_5 x.G x.cCfg.κ x.μ x.α x.st
  matchesUEdges : MultiFansMatchUEdges x.st.U x.α x.st.ℱ
  nonTrivial : ∀ F' ∈ x.st.ℱ, ¬ F'.IsTrivial x.G x.cCfg.κ x.st.χ
  pref_le_L : ∀ F' ∈ x.st.ℱ, (x.st.pref F').length ≤ x.st.L
  S_ends_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂
  pref_ag : ∀ F' ∈ x.st.ℱ, x.prefDS F' = x.st.pref F'
  meta_nt : ∀ F' ∈ x.st.ℱ, x.fMeta F' = (multiRepeatColor F', multiRepeatIndex F', 0)
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  is_max : (x.st.pref x.F).length = (x.G.multiVizingPath x.cCfg.κ x.st.χ x.F).length

def multiUpdatePathCase3Spec (w : ℕ) : OSpec DictState MultiUpdatePathCase3Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, vBuf, eBuf, pBuf, outBuf] ∧
        MultiUpdatePathCase3Pre x ∧ ParDictInv x.G x.st.S ds⌝ *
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
      let st' := (multiUpdatePathCase3 x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, metaBuf, x.cCfg.dictH, x.fid, vBuf, eBuf, pBuf, outBuf] ∧ r = 0 ∧
        ParDictInv x.G st'.S ds' ∧
        (∀ F' ∈ st'.ℱ, prefDS' F' = st'.pref F') ∧
        (∀ fid F', fanMap' fid = some F' → x.fanMap fid = some F') ∧
        (∀ fid F', x.fanMap fid = some F' → F' ∈ st'.ℱ → fanMap' fid = some F')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G st'.ℱ fanMap' x.fMeta prefDS' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap *
      Assn.free outBuf 2

private theorem assn_free_two_c3 (a : ℕ) :
    Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_one]

theorem multiUpdatePathCase3Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelUEdge fVizingAtFan fMaybeDelById fPathClearFull fFanDel fMaybeRemoveAtY : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiUpdatePathCase3Prog fDelUEdge fVizingAtFan fMaybeDelById fPathClearFull fFanDel fMaybeRemoveAtY))
    (isPriv : ℕ → Bool)
    (hDelUEdge : OMeets (rdictOracle w dp isPriv) w p fDelUEdge
      ((deleteMultiFanUEdgeSpec w).withCost fun _ _ => 1740))
    (hVizingAtFan : OMeets (rdictOracle w dp isPriv) w p fVizingAtFan
      ((multiVizingAtFanSpec w).withCost fun x _ =>
        5200 * (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 + 125 * x.F.leaves.length + 3450))
    (hMaybeDel : OMeets (rdictOracle w dp isPriv) w p fMaybeDelById
      ((maybeDelByIdSpec w).withCost fun _ _ => 1580))
    (hPathClear : OMeets (rdictOracle w dp isPriv) w p fPathClearFull
      ((multiPathClearFullSpec w).withCost fun x _ => 280 * (x.pref x.F).length + 300))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState))
    (hMaybeRemY : OMeets (rdictOracle w dp isPriv) w p fMaybeRemoveAtY
      ((maybeRemoveAtYSpec w).withCost fun x _ =>
        125 * x.degBound + 280 * x.L + 2750)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiUpdatePathCase3Spec w).withCost fun x _ =>
        10775 * x.degBound + 5200 * x.μ + 5760 * x.st.L + 15700) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre hPar
  sep_words
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.st.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have hE_eq : x.G.edges = Finset.range x.cCfg.m := by assumption
  have h75 := hPre.inv75
  have hF := (h75.uAvoiding x.F hPre.F_mem).1
  have hF_nt := hPre.nonTrivial x.F hPre.F_mem
  obtain ⟨eF, heF_prim, hFeF⟩ := hPre.matchesUEdges.1 x.F hPre.F_mem
  have heF_lt : eF.edge < x.cCfg.m := by
    have hmem := (h75.isSeparable.1 (.edge eF) (EdgeGraph.mem_uEdgesOfColor.mp heF_prim).1).1
    rw [hE_eq, Finset.mem_range] at hmem; exact hmem
  have hu_lt : x.F.center < x.cCfg.n := by
    have hpos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hm := hF.leaf_edges_mem (x.F.leaves[0]'hpos) (List.getElem_mem hpos)
    exact hends_lt _ hm.1 x.F.center (by rw [hm.2]; exact Sym2.mem_mk_left _ _)
  obtain ⟨hc_not, hmv_eq, hsteps_le, hF_len_le, hU₁_sep⟩ :=
    multiUpdatePathCase3_setup hPre.deg_le hPre.isPartial h75 hPre.matchesUEdges hPre.nonTrivial
      hPre.F_mem hPre.is_max
  rw [hmv_eq] at hsteps_le
  have hy_lt : x.G.multiVizingPathEnd x.cCfg.κ x.st.χ x.F < x.cCfg.n :=
    multiVizingPathEnd_lt_n hPre.isPartial hends_lt hF hF_nt
  have hPF_eq : x.prefDS x.F = x.st.pref x.F := hPre.pref_ag x.F hPre.F_mem
  have hPF_le_L : (x.st.pref x.F).length ≤ x.st.L := hPre.pref_le_L x.F hPre.F_mem
  have hS_inj : ∀ e₁ ∈ x.st.S, ∀ e₂ ∈ x.st.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ := hPre.S_ends_inj
  have hPF_sub : (x.prefDS x.F).toFinset ⊆ x.st.S := by
    rw [hPF_eq, h75.S_eq_union]
    exact Finset.subset_biUnion_of_mem (fun F => (x.st.pref F).toFinset) hPre.F_mem
  -- Step 1: delete `e_F` from `UCompDS`
  let dCtx : DeleteMultiFanUEdgeCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.st.χ, x.st.U, x.idMap, x.st.ℱ, x.fanMap, x.fMeta,
     x.prefDS, x.st.S, x.fb, x.lb, metaBuf, x.fid, x.F, eF⟩
  have hdPre : DeleteMultiFanUEdgePre dCtx := ⟨hPre.fid_lt, hPre.fid_some, hFeF, heF_lt⟩
  sep_step from dCtx with _ hpres1
  dsimp only [dCtx] at hpres1 ⊢
  have hPar1 : ParDictInv x.G x.st.S ds_1 := ParDictInv.of_preservesNonPsi hpres1 hPar
  -- Step 2: run `multiVizingAtFanProg` on `F`
  let vCtx : MultiVizingAtFanCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.μ, x.st.χ, eraseMultiFanUEdge x.st.U x.F, idMap',
     x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, x.fid, x.F, x.cap⟩
  have hvPre : MultiVizingAtFanPre vCtx :=
    multiVizingAtFanPre_of_agree hPre.isPartial hF hF_nt hPre.fid_lt hPre.fid_some
      (hPre.meta_nt x.F hPre.F_mem) hu_lt (le_trans hF_len_le hPre.cap_ge)
      (fun l hl => hF.leaf_colors_miss l hl)
      (fun h => absurd h hc_not) (fun _ => ⟨fun _ _ => rfl, rfl⟩)
  sep_step from vCtx with hpres2 hdam_imp
  dsimp only [vCtx] at hpres2 hdam_imp ⊢
  have hPar2 : ParDictInv x.G x.st.S ds_2 := ParDictInv.of_preservesNonPhi hpres2 hPar1
  obtain ⟨_, hfind_res, hdam_pos, _⟩ := hdam_imp hc_not
  have hy_ite : (if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.st.χ x.F.center
      then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.st.χ x.F) =
      x.G.multiVizingPathEnd x.cCfg.κ x.st.χ x.F := by simp [hc_not]
  rw [hy_ite, hmv_eq]
  -- Step 3: read `y := mem[outBuf]; mem[outBuf] := 0` and restore `Assn.free outBuf 2`
  sep_step; subst hy
  sep_step
  sep_apply (assn_free_two_c3 outBuf).symm
  -- Step 4: delete damaged component `dam` via `maybeDelByIdProg`
  let mCtx : MaybeDelByIdCtx :=
    ⟨x.cCfg, x.uCfg, x.G, (x.G.multiVizing x.cCfg.κ x.st.χ x.F).1,
     eraseMultiFanUEdge x.st.U x.F, idMap',
     (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1,
     (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2, dam, x.st.S⟩
  have hmPre : MaybeDelByIdPre mCtx := ⟨⟨x.st.χ, hU₁_sep⟩, hfind_res, hdam_pos⟩
  sep_step from mCtx with hPar3
  dsimp only [mCtx] at hPar3 ⊢
  -- Step 5: clear `P_F` + `keyPar` via `multiPathClearFullProg`
  let cCtx : MultiClearFullCtx :=
    ⟨x.cCfg, x.fpCfg, x.G, (x.G.multiVizing x.cCfg.κ x.st.χ x.F).1,
     x.st.ℱ, x.fanMap, x.fMeta, x.prefDS, x.st.S, x.fb, x.lb, metaBuf, x.F⟩
  have hc_m : cCtx.fpCfg.m = cCtx.cCfg.m := hPre.fp_m
  have hc_fid : x.fid < cCtx.fpCfg.m := hPre.fid_lt
  have hc_some : cCtx.fanMap x.fid = some cCtx.F := hPre.fid_some
  have hc_sub : (cCtx.pref cCtx.F).toFinset ⊆ cCtx.S := hPF_sub
  have hc_inj : ∀ e₁ ∈ cCtx.S, ∀ e₂ ∈ cCtx.S, cCtx.G.ends e₁ = cCtx.G.ends e₂ → e₁ = e₂ := hS_inj
  sep_step from cCtx with hpres4 hPar4
  dsimp only [cCtx] at hpres4 hPar4 ⊢
  sep_words
  sep_apply uCompDS_of_preservesNonPar hpres4 (by assumption)
  rw [hPF_eq] at hPar4 ⊢
  -- Step 6: delete `F` from `multiFanPoolDS` via `multiFanPoolDeleteProg`
  have hpref_empty : Function.update x.prefDS x.F [] x.F = [] := Function.update_self _ _ _
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.fMeta, Function.update x.prefDS x.F [],
      x.st.S \ (x.st.pref x.F).toFinset, x.fb, x.lb, x.F)
  -- Step 7: lookup `y` and remove `F'` if present via `maybeRemoveAtYProg`
  let U₂ := match EdgeGraph.findComponent (eraseMultiFanUEdge x.st.U x.F)
      (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
      (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 with
    | some g => (eraseMultiFanUEdge x.st.U x.F).erase g
    | none => eraseMultiFanUEdge x.st.U x.F
  let yCtx : MaybeRemoveAtYCtx :=
    ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, (x.G.multiVizing x.cCfg.κ x.st.χ x.F).1, U₂, idMap'_1,
     x.st.ℱ.erase x.F, Function.update x.fanMap x.fid none, x.fMeta,
     Function.update x.prefDS x.F [], x.st.S \ (x.st.pref x.F).toFinset, x.fb, x.lb,
     x.G.multiVizingPathEnd x.cCfg.κ x.st.χ x.F, x.degBound, x.st.L⟩
  have hyPre : MaybeRemoveAtYPre yCtx := by
    refine ⟨hPre.fp_m, hPre.fp_n, hy_lt,
      fun F₁ h1 F₂ h2 hne => h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne,
      fun F' hF' => ?_,
      fun e₁ h1 e₂ h2 => hS_inj e₁ (Finset.mem_sdiff.mp h1).1 e₂ (Finset.mem_sdiff.mp h2).1,
      fun F' hF' => ?_⟩
    · obtain ⟨hne', hF'in⟩ := Finset.mem_erase.mp hF'
      dsimp only [yCtx]
      rw [Function.update_of_ne hne', hPre.pref_ag F' hF'in]
      intro e he
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [h75.S_eq_union, Finset.mem_biUnion]; exact ⟨F', hF'in, he⟩
      · exact Finset.disjoint_left.mp (h75.pref_edge_disjoint hF'in hPre.F_mem hne') he
    · obtain ⟨hne', hF'in⟩ := Finset.mem_erase.mp hF'
      obtain ⟨eF', heF'_prim, hFeF'⟩ := hPre.matchesUEdges.1 F' hF'in
      have heF'_lt : eF'.edge < x.cCfg.m := by
        have hmem := (h75.isSeparable.1 (.edge eF') (EdgeGraph.mem_uEdgesOfColor.mp heF'_prim).1).1
        rw [hE_eq, Finset.mem_range] at hmem; exact hmem
      have hF'v := (h75.uAvoiding F' hF'in).1
      dsimp only [yCtx]
      rw [Function.update_of_ne hne', hPre.pref_ag F' hF'in]
      exact ⟨⟨eF', hFeF', heF'_lt⟩, le_trans hF'v.length_le_deg (hPre.deg_le F'.center),
        hPre.pref_le_L F' hF'in⟩
  sep_step from yCtx with hPar5 hpref5 hmap5_sub hmap5_keep
  dsimp only [yCtx, U₂] at hPar5 hpref5 hmap5_sub hmap5_keep ⊢
  -- Match `multiUpdatePathCase3 x.G x.cCfg.κ x.st x.F`
  have hst'_eq : ∀ F' ∈ x.st.ℱ.erase x.F,
      Function.update x.prefDS x.F [] F' = x.st.pref F' := fun F' hF' => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hF').1, hPre.pref_ag F' (Finset.mem_of_mem_erase hF')]
  cases hfy : findMultiFanOfVertex (x.st.ℱ.erase x.F) (x.G.multiVizingPathEnd x.cCfg.κ x.st.χ x.F) with
  | none =>
    simp only [hfy] at hPar5 hpref5 hmap5_sub hmap5_keep ⊢
    have hst_n : (multiUpdatePathCase3 x.G x.cCfg.κ x.st x.F).1 =
        ⟨(x.G.multiVizing x.cCfg.κ x.st.χ x.F).1, U₂, x.st.ℱ.erase x.F, x.st.L, x.st.pref,
         x.st.S \ (x.st.pref x.F).toFinset, Function.update x.st.removedAt x.F (some x.st.L)⟩ := by
      unfold multiUpdatePathCase3; simp only [U₂, hfy]; congr 1
      cases EdgeGraph.findComponent (eraseMultiFanUEdge x.st.U x.F)
        (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
        (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
    rw [hst_n]
    have hpref_fin : ∀ F' ∈ x.st.ℱ.erase x.F, prefDS' F' = x.st.pref F' := fun F' hF' =>
      (hpref5 F' hF').trans (hst'_eq F' hF')
    have hmap_sub_fin : ∀ fid F', fanMap' fid = some F' → x.fanMap fid = some F' := by
      intro fid F' hm
      have h1 := hmap5_sub fid F' hm
      by_cases h : fid = x.fid
      · subst h; simp at h1
      · rwa [Function.update_of_ne h] at h1
    have hmap_keep_fin : ∀ fid F', x.fanMap fid = some F' → F' ∈ x.st.ℱ.erase x.F → fanMap' fid = some F' := by
      intro fid F' hm hmem
      have hne : fid ≠ x.fid := by
        intro h; subst h; rw [hPre.fid_some] at hm
        exact (Finset.mem_erase.mp hmem).1 (Option.some.inj hm).symm
      exact hmap5_keep fid F' (by rw [Function.update_of_ne hne]; exact hm) hmem
    sep_step
  | some F' =>
    have hF'mem : F' ∈ x.st.ℱ.erase x.F := by
      have hvd1 : MultiFansVertexDisjoint (x.st.ℱ.erase x.F) :=
        fun F₁ h1 F₂ h2 hne => h75.vertexDisjoint F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      exact ((findMultiFanOfVertex_eq_some_iff hvd1).mp hfy).1
    have hPF'_eq : Function.update x.prefDS x.F [] F' = x.st.pref F' := hst'_eq F' hF'mem
    simp only [hfy, hPF'_eq] at hPar5 hpref5 hmap5_sub hmap5_keep ⊢
    have hst_s : (multiUpdatePathCase3 x.G x.cCfg.κ x.st x.F).1 =
        ⟨(x.G.multiVizing x.cCfg.κ x.st.χ x.F).1, eraseMultiFanUEdge U₂ F',
         (x.st.ℱ.erase x.F).erase F', x.st.L, x.st.pref,
         (x.st.S \ (x.st.pref x.F).toFinset) \ (x.st.pref F').toFinset,
         Function.update (Function.update x.st.removedAt x.F (some x.st.L)) F' (some x.st.L)⟩ := by
      unfold multiUpdatePathCase3; simp only [U₂, hfy]; congr 1
      cases EdgeGraph.findComponent (eraseMultiFanUEdge x.st.U x.F)
        (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).1
        (x.G.multiVizingDamagedQuery x.cCfg.κ x.st.χ x.F).2 <;> rfl
    rw [hst_s]
    have hpref_fin : ∀ F'' ∈ (x.st.ℱ.erase x.F).erase F', prefDS' F'' = x.st.pref F'' := fun F'' hF'' =>
      (hpref5 F'' hF'').trans (hst'_eq F'' (Finset.mem_of_mem_erase hF''))
    have hmap_sub_fin : ∀ fid F'', fanMap' fid = some F'' → x.fanMap fid = some F'' := by
      intro fid F'' hm
      have h1 := hmap5_sub fid F'' hm
      by_cases h : fid = x.fid
      · subst h; simp at h1
      · rwa [Function.update_of_ne h] at h1
    have hmap_keep_fin : ∀ fid F'', x.fanMap fid = some F'' → F'' ∈ (x.st.ℱ.erase x.F).erase F' →
        fanMap' fid = some F'' := by
      intro fid F'' hm hmem
      have hmem1 : F'' ∈ x.st.ℱ.erase x.F := Finset.mem_of_mem_erase hmem
      have hne : fid ≠ x.fid := by
        intro h; subst h; rw [hPre.fid_some] at hm
        exact (Finset.mem_erase.mp hmem1).1 (Option.some.inj hm).symm
      exact hmap5_keep fid F'' (by rw [Function.update_of_ne hne]; exact hm) hmem
    sep_step

end Vizing.MultiConstructProg
