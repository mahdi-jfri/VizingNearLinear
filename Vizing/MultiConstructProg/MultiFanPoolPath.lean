module

public import Vizing.MultiConstructProg.InitUEdges
public import Vizing.MultiConstructProg.MultiFanPoolDef
public import Vizing.Sec7Prog.FanPoolPath
public import WordRAM.Syntax

/-!
# Multigraph `FanPool` Prefix-Path and Teardown Operations (`Vizing/MultiConstructProg/MultiFanPoolPath.lean`)

Extends `Vizing.Sec7Prog.FanPoolPath` with the `tag = 2` (`keyPar`) parallel-edge dictionary
maintenance required by Appendix A.3 (`vizing-for-multi.tex:145–153`):

* `fanEdgeNextEProg` (`MeetsPriv`, `30`): `O(1)` read of `edgeNextE[e]` on `fanPoolDS`.
* `multiPathClearParProg` (`OMeets`, `195 * |pref F| + 110`): walks `pref F` via `pFirst` and
  `edgeNextE`, deleting `keyPar u v` for every edge of `pref F` while preserving all `φ'`/`ψ` keys.
* `multiPathClearFullProg` (`OMeets`, `280 * |pref F| + 300`): clears `pref F` from both
  `ParDictInv` (`ds`) and `multiFanPoolDS`.
* `multiPathExtendFullProg` (`OMeets`, `260`): appends `eNew` to `pref F` in both
  `multiFanPoolDS` and `ParDictInv` (`ds`).
* `multiFanPoolClearAllProg` (`OMeets`, `285 * |S| + 150 * lb + 910 * fb + 900`): deletes all
  remaining `tag = 2` parallel-edge keys, zeroes `metaBuf`, and tears down `FanPool`, restoring
  `multiFanPoolFree * Assn.free snapBuf cfg.m` and `ParDictClean ds'`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.Sec7Prog

namespace Vizing.MultiConstructProg

/-! ### `fanEdgeNextEProg`: `O(1)` read of `edgeNextE[e]` on `fanPoolDS` -/

/-- Read `edgeNextE[e]` from `FanPool`: `0` if `e` is the last edge of its prefix path (or not in
`S`), else `eNext + 1`. -/
wram_def fanEdgeNextEProg (fpH, e) {
  en := mem[fpH + 16]
  r := mem[en + e]
  return r
}

/-- Specification of `fanEdgeNextEProg`. -/
def fanEdgeNextESpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × ℕ × VizingFan ℕ ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, fid, F, k) args =>
    ⨆ (fpH : ℕ) (e : ℕ),
      ⌜args = [fpH, e] ∧
        fid < cfg.m ∧ fanMap fid = some F ∧
        ∃ hk : k < (pref F).length, (pref F)[k]'hk = e⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, _fid, F, k) args r =>
    ⨆ (fpH : ℕ) (e : ℕ),
      ⌜args = [fpH, e] ∧
        r = (if hk1 : k + 1 < (pref F).length then (pref F)[k + 1]'hk1 + 1 else 0)⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb

theorem fanEdgeNextEProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanEdgeNextEProg) :
    MeetsPriv w p f ((fanEdgeNextESpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, fid, F, k⟩ with hfid_lt hFmap hk_ex
  rcases hk_ex with ⟨hk, he_eq⟩
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have h16_lt : 16 < 2 ^ w := by have := hW.hdr_lt; omega
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hFmap
  have he_lt : e < cfg.m := he_eq ▸ hI.pref_edges F hF_mem _ (List.getElem_mem hk)
  have hlen_en : edgeNextEL.length = cfg.m := hI.edgeNextEL_len
  have hlive := (hI.edge_live fid hfid_lt F hFmap k hk).2.2.2
  rw [he_eq, List.getD_eq_getElem edgeNextEL 0 (by omega)] at hlive
  sep_step; dsimp [FanPoolCfg.header] at hen; subst hen
  sep_step
  rw [hlive]
  sep_apply fanPoolDS_intro hI hW hfB hlB
  sep_step

/-! ### `multiPathClearParProg`: delete `tag = 2` keys along `pref F` -/

/-- Pure helper: `DictPreservesNonPar` is transitive. -/
theorem DictPreservesNonPar.trans {ds₁ ds₂ ds₃ : DictState}
    (h₁ : DictPreservesNonPar ds₁ ds₂) (h₂ : DictPreservesNonPar ds₂ ds₃) :
    DictPreservesNonPar ds₁ ds₃ :=
  fun k hk => (h₂ k hk).trans (h₁ k hk)

/-- Pure helper: erasing `P[t]` from `S \ (P.take t).toFinset` equals `S \ (P.take (t + 1)).toFinset`. -/
private theorem sdiff_take_succ {S : Finset ℕ} {P : List ℕ} {t : ℕ} (ht : t < P.length) :
    (S \ (P.take t).toFinset).erase (P[t]'ht) = S \ (P.take (t + 1)).toFinset := by
  ext e
  simp only [Finset.mem_erase, Finset.mem_sdiff, List.mem_toFinset]
  rw [List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, List.mem_append,
    List.mem_singleton]
  tauto

/-- Walk `pref F` via `pFirst` and `edgeNextE`, calling `parDelete` on every edge of `pref F`. -/
wram_def multiPathClearParProg (fReadField fFirstEnd fOtherEnd fParDel fEdgeNext : ℕ)
    (cH, fpH, D, fid) {
  cur := fReadField(fpH, fid, 10)
  while 0 < cur {
    e := cur - 1
    u := fFirstEnd(cH, e)
    v := fOtherEnd(cH, e, u)
    d := fParDel(D, u, v)
    nxt := fEdgeNext(fpH, e)
    cur := nxt
  }
  return 0
}

/-- Context for `multiPathClearParSpec`. -/
structure MultiClearParCtx where
  cCfg : ColoringCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  Scur : Finset ℕ
  fb : ℕ
  lb : ℕ
  F : VizingFan ℕ ℕ

/-- Specification of `multiPathClearParProg`: removes `(pref F).toFinset` from `ParDictInv G Scur ds`
while preserving `coloringDS`, `fanPoolDS`, and all non-`tag = 2` keys (`DictPreservesNonPar`). -/
def multiPathClearParSpec (w : ℕ) : OSpec DictState MultiClearParCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (fpH : ℕ) (fid : ℕ),
      ⌜args = [cH, fpH, x.cCfg.dictH, fid] ∧
        x.fpCfg.m = x.cCfg.m ∧
        fid < x.fpCfg.m ∧ x.fanMap fid = some x.F ∧
        (x.pref x.F).toFinset ⊆ x.Scur ∧
        (∀ e₁ ∈ x.Scur, ∀ e₂ ∈ x.Scur, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂) ∧
        ParDictInv x.G x.Scur ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (fpH : ℕ) (fid : ℕ),
      ⌜args = [cH, fpH, x.cCfg.dictH, fid] ∧ r = 0 ∧
        DictPreservesNonPar ds ds' ∧
        ParDictInv x.G (x.Scur \ (x.pref x.F).toFinset) ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb

theorem multiPathClearParProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fFirstEnd fOtherEnd fParDel fEdgeNext : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPathClearParProg fReadField fFirstEnd fOtherEnd fParDel fEdgeNext))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hFirstEnd : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hParDel : OMeets (rdictOracle w dp isPriv) w p fParDel
      ((parDeleteSpec w).withCost fun _ _ => 35))
    (hEdgeNext : OMeets (rdictOracle w dp isPriv) w p fEdgeNext
      (((fanEdgeNextESpec w).withCost fun _ _ => 30).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPathClearParSpec w).withCost fun x _ => 195 * (x.pref x.F).length + 110) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hm_eq hfid_lt hFmap hsub huniq hpar
  sep_words
  have hWc : ColoringWordOk w x.cCfg := by assumption
  have hWfp : FanPoolWordOk w x.fpCfg := by assumption
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hF_mem : x.F ∈ x.ℱ := (by assumption : ∀ fid F, x.fanMap fid = some F → F ∈ x.ℱ ∧ fid < x.fpCfg.m) fid x.F hFmap |>.1
  have h10_lt : 10 < 2 ^ w := by have := hWfp.hdr_lt; omega
  have h1_lt : 1 < 2 ^ w := hWc.one_lt
  set P := x.pref x.F with hP_def
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb)
  have hcur_all : ∀ F, x.fanMap fid = some F →
      (10 = 0 → cur = 1) ∧ (10 = 1 → cur = F.center) ∧ (10 = 2 → cur = F.prime) ∧
      (10 = 3 → cur = F.leaves.length) ∧
      (10 = 5 → cur = match F.leaves with | [] => 0 | l :: _ => l.vertex) ∧
      (10 = 6 → cur = match F.leaves with | [] => 0 | l :: _ => l.edge) ∧
      (10 = 7 → cur = F.lastColor) ∧ (10 = 8 → cur = (x.pref F).length) ∧
      (10 = 9 → cur = pathEnd x.G F.center (x.pref F)) ∧
      (10 = 10 → cur = match (x.pref F).head? with | none => 0 | some e => e + 1) ∧
      (10 = 11 → cur = match (x.pref F).getLast? with | none => 0 | some e => e + 1) := by
    assumption
  have hcur0 : cur = (if h0 : 0 < P.length then P[0]'h0 + 1 else 0) := by
    have h1 := (hcur_all x.F hFmap).2.2.2.2.2.2.2.2.2.1 rfl
    rw [← hP_def] at h1
    rw [h1]
    cases hP : P with
    | nil => simp
    | cons a rest => simp
  have hScur0 : x.Scur = x.Scur \ (P.take 0).toFinset := by simp
  have hpar0 : ParDictInv x.G (x.Scur \ (P.take 0).toFinset) ds := by rwa [← hScur0]
  have hpres0 : DictPreservesNonPar ds ds := DictPreservesNonPar.refl ds
  sep_while (fun (st : ℕ × ℕ × DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let t := st.1; let curV := st.2.1; let dsC := st.2.2.1
    let eT := st.2.2.2.1; let uT := st.2.2.2.2.1; let vT := st.2.2.2.2.2.1
    let dT := st.2.2.2.2.2.2.1; let nT := st.2.2.2.2.2.2.2
    ⟨[cH, fpH, x.cCfg.dictH, fid, curV, eT, uT, vT, dT, nT],
      dsC,
      t ≤ P.length ∧ curV = (if ht : t < P.length then P[t]'ht + 1 else 0) ∧
        DictPreservesNonPar ds dsC ∧
        ParDictInv x.G (x.Scur \ (P.take t).toFinset) dsC,
      195 * (P.length - t) + 15,
      [coloringDS w cH x.cCfg x.G x.χ dsC,
       fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb]⟩)
    (fun st => P.length - st.1)
    from (0, cur, ds, 0, 0, 0, 0, 0)
    with ⟨t, curV, dsC, eT, uT, vT, dT, nT⟩
  · -- Loop body: `0 < curV`
    have ht_le : t ≤ P.length := by assumption
    have hcur_eq : curV = (if ht : t < P.length then P[t]'ht + 1 else 0) := by assumption
    have hpres_c : DictPreservesNonPar ds dsC := by assumption
    have hpar_c : ParDictInv x.G (x.Scur \ (P.take t).toFinset) dsC := by assumption
    have ht_lt : t < P.length := by
      by_contra hge
      rw [dite_eq_right_of_eq_false (eq_false hge)] at hcur_eq
      omega
    have hcur_val : curV = P[t]'ht_lt + 1 := by
      rwa [dite_eq_left_of_eq_true (eq_true ht_lt)] at hcur_eq
    have he_mem_Scur : P[t]'ht_lt ∈ x.Scur := hsub (List.mem_toFinset.mpr (List.getElem_mem ht_lt))
    -- Extract `P[t] < cCfg.m` from `fanPoolDS`? Better: from `S` via `edge_live`, or `fanPoolDS_eq`?
    -- We have `P[t] ∈ P` and `fanPoolDS` has `P[t] < fpCfg.m`: extract via `fanPoolDS_eq`!
    sep_apply fanPoolDS_eq w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb
    have hI : FanPoolInv x.fpCfg x.G x.ℱ x.fanMap x.pref x.S fanFresh fanFreeTop leafFresh
        leafFreeTop fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
        edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
    have hWfp' : FanPoolWordOk w x.fpCfg := by assumption
    have hfB : fanFresh ≤ x.fb := by assumption
    have hlB : leafFresh ≤ x.lb := by assumption
    have he_lt_fp : P[t]'ht_lt < x.fpCfg.m := hI.pref_edges x.F hF_mem _ (List.getElem_mem ht_lt)
    have he_lt_c : P[t]'ht_lt < x.cCfg.m := by omega
    have he_G : P[t]'ht_lt ∈ x.G.edges := by rw [hE]; exact Finset.mem_range.mpr he_lt_c
    sep_apply fanPoolDS_intro hI hWfp' hfB hlB
    sep_step
    have he_eq : curV - 1 = P[t]'ht_lt := by omega
    rw [he_eq]
    sep_step from (x.cCfg, x.G, x.χ, dsC) with hu_mem hu_lt
    sep_step from (x.cCfg, x.G, x.χ, dsC) with hend hv_lt huv_ne
    have hkey_lt : 4 * min u v + 2 < 2 ^ w := by
      have := hWc.key_lt
      have hmin : min u v < x.cCfg.n := lt_of_le_of_lt (Nat.min_le_left u v) hu_lt
      omega
    sep_words
    have htag2C : SimpleTag2Empty x.cCfg.mode dsC := by assumption
    sep_step from (u, v) with hpres_step
    sep_apply coloringDS_of_preservesNonPar hpres_step (fun hsimp k hk => by
      by_cases heq : k = keyPar u v
      · rw [heq, Function.update_self]
      · rw [Function.update_of_ne heq]; exact htag2C hsimp k hk)
    have hex_hk : ∃ hk : t < (x.pref x.F).length, (x.pref x.F)[t]'hk = P[t]'ht_lt := ⟨ht_lt, rfl⟩
    sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, fid, x.F, t)
    sep_step
    sep_exists (t + 1, nxt, Function.update dsC (keyPar u v) none, P[t]'ht_lt, u, v, 0, nxt)
    · exact DictPreservesNonPar.trans hpres_c hpres_step
    · have huniq_cur : ∀ e' ∈ x.Scur \ (P.take t).toFinset, x.G.ends e' = s(u, v) → e' = P[t]'ht_lt :=
        fun e' he' hEq => huniq e' (Finset.mem_sdiff.mp he').1 (P[t]'ht_lt) he_mem_Scur (hEq.trans hend.symm)
      have her := hpar_c.erase_edge hend huniq_cur
      rwa [sdiff_take_succ ht_lt] at her
  · -- Loop exit: `curV = 0`
    have ht_le : t ≤ P.length := by assumption
    have hcur_eq : curV = (if ht : t < P.length then P[t]'ht + 1 else 0) := by assumption
    have hpres_c : DictPreservesNonPar ds dsC := by assumption
    have hpar_c : ParDictInv x.G (x.Scur \ (P.take t).toFinset) dsC := by assumption
    have ht_eq : t = P.length := by
      by_contra hne
      have hlt : t < P.length := by omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hcur_eq
      omega
    rw [ht_eq, List.take_length] at hpar_c
    sep_step

/-! ### `multiPathClearFullProg`: clear `pref F` from both `ParDictInv` and `multiFanPoolDS` -/

/-- Clear `pref F` from both `tag = 2` (`keyPar`) and `multiFanPoolDS`. -/
wram_def multiPathClearFullProg (fClearPar fPathClear : ℕ) (cH, fpH, D, fid) {
  d1 := fClearPar(cH, fpH, D, fid)
  d2 := fPathClear(fpH, fid)
  return 0
}

/-- Context for `multiPathClearFullSpec`. -/
structure MultiClearFullCtx where
  cCfg : ColoringCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  metaBuf : ℕ
  F : MultiVizingFan ℕ ℕ

/-- Specification of `multiPathClearFullProg`. -/
def multiPathClearFullSpec (w : ℕ) : OSpec DictState MultiClearFullCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (fpH : ℕ) (fid : ℕ),
      ⌜args = [cH, fpH, x.cCfg.dictH, fid] ∧
        x.fpCfg.m = x.cCfg.m ∧
        fid < x.fpCfg.m ∧ x.fanMap fid = some x.F ∧
        (x.pref x.F).toFinset ⊆ x.S ∧
        (∀ e₁ ∈ x.S, ∀ e₂ ∈ x.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂) ∧
        ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      multiFanPoolDS w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (fpH : ℕ) (fid : ℕ),
      ⌜args = [cH, fpH, x.cCfg.dictH, fid] ∧ r = 0 ∧
        DictPreservesNonPar ds ds' ∧
        ParDictInv x.G (x.S \ (x.pref x.F).toFinset) ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      multiFanPoolDS w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta
        (Function.update x.pref x.F []) (x.S \ (x.pref x.F).toFinset) x.fb x.lb

theorem multiPathClearFullProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fClearPar fPathClear : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPathClearFullProg fClearPar fPathClear))
    (isPriv : ℕ → Bool)
    (hClearPar : OMeets (rdictOracle w dp isPriv) w p fClearPar
      ((multiPathClearParSpec w).withCost fun x _ => 195 * (x.pref x.F).length + 110))
    (hPathClear : OMeets (rdictOracle w dp isPriv) w p fPathClear
      (((fanPathClearSpec w).withCost fun x _ =>
        85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length + 145).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPathClearFullSpec w).withCost fun x _ => 280 * (x.pref x.F).length + 300) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hm_eq hfid_lt hFmap hsub huniq hpar
  sep_words
  sep_apply multiFanPoolDS_eq w fpH x.metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hF_mem : x.F ∈ x.ℱ := (hM.fan_mem_F fid x.F hFmap).1
  have hp_eq : pPref (toPoolFan x.F) = x.pref x.F := hM.pref_eq x.F hF_mem
  have hpool_map : poolMap x.fanMap fid = some (toPoolFan x.F) := by simp [poolMap, hFmap]
  let parCtx : MultiClearParCtx :=
    ⟨x.cCfg, x.fpCfg, x.G, x.χ, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.S, x.fb, x.lb,
     toPoolFan x.F⟩
  have hsub_p : (parCtx.pref parCtx.F).toFinset ⊆ parCtx.Scur := by
    dsimp only [parCtx]; rwa [hp_eq]
  sep_step from parCtx with hpres_par hpar'
  dsimp only [parCtx] at hpar' ⊢
  rw [hp_eq] at hpar'
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb, toPoolFan x.F)
  have hM' : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta (Function.update x.pref x.F [])
      (Function.update pPref (toPoolFan x.F) []) metaL :=
    { hM with
      pref_eq := fun F' hF' => by
        by_cases h : F' = x.F
        · subst h; simp
        · have hne : toPoolFan F' ≠ toPoolFan x.F := fun he =>
            h (toPoolFan_inj_of_disj hM.fans_disj hF' hF_mem he)
          rw [Function.update_of_ne hne, Function.update_of_ne h]
          exact hM.pref_eq F' hF' }
  rw [hp_eq]
  sep_apply multiFanPoolDS_intro hM'
  sep_step

/-! ### `multiPathExtendFullProg`: append `eNew` to `pref F` and insert `keyPar` -/

/-- Append `eNew` to `pref F` in `FanPool` and insert `keyPar x y ↦ eNew` into `D`. -/
wram_def multiPathExtendFullProg (fPathExt fParIns : ℕ) (fpH, D, fid, eNew, x, y) {
  d1 := fPathExt(fpH, fid, eNew, x, y)
  d2 := fParIns(D, x, y, eNew)
  return 0
}

/-- Context for `multiPathExtendFullSpec`. -/
structure MultiExtendFullCtx where
  cCfg : ColoringCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  metaBuf : ℕ
  F : MultiVizingFan ℕ ℕ
  eNew : ℕ
  xV : ℕ
  yV : ℕ

/-- Specification of `multiPathExtendFullProg`. -/
def multiPathExtendFullSpec (w : ℕ) : OSpec DictState MultiExtendFullCtx where
  pre := fun c args ds =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, c.cCfg.dictH, fid, c.eNew, c.xV, c.yV] ∧
        fid < c.fpCfg.m ∧ c.fanMap fid = some c.F ∧
        c.eNew < c.fpCfg.m ∧ c.eNew ∉ c.S ∧
        c.xV = pathEnd c.G c.F.center (c.pref c.F) ∧
        c.G.ends c.eNew = s(c.xV, c.yV) ∧
        4 * min c.xV c.yV + 2 < 2 ^ w ∧
        ds (3, 0) = some c.cCfg.dictH ∧
        ds (3, 1) = some c.cCfg.dictK ∧
        16 * c.fpCfg.m ≤ c.cCfg.dictK ∧
        ColorInRange ds (max c.xV c.yV) ∧
        KeyInRange ds (4 * min c.xV c.yV + 2) ∧
        c.S ⊆ Finset.range c.fpCfg.m ∧
        ParDictInv c.G c.S ds⌝ *
      multiFanPoolDS w fpH c.metaBuf c.fpCfg c.G c.ℱ c.fanMap c.fMeta c.pref c.S c.fb c.lb
  post := fun c args ds r ds' =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, c.cCfg.dictH, fid, c.eNew, c.xV, c.yV] ∧ r = 0 ∧
        DictPreservesNonPar ds ds' ∧
        ParDictInv c.G (insert c.eNew c.S) ds'⌝ *
      multiFanPoolDS w fpH c.metaBuf c.fpCfg c.G c.ℱ c.fanMap c.fMeta
        (Function.update c.pref c.F (c.pref c.F ++ [c.eNew])) (insert c.eNew c.S) c.fb c.lb

theorem multiPathExtendFullProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fPathExt fParIns : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPathExtendFullProg fPathExt fParIns))
    (isPriv : ℕ → Bool)
    (hPathExt : OMeets (rdictOracle w dp isPriv) w p fPathExt
      (((fanPathExtendSpec w).withCost fun _ _ => 170).toOSpec DictState))
    (hParIns : OMeets (rdictOracle w dp isPriv) w p fParIns
      ((parInsertSpec w).withCost fun _ _ => 35)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPathExtendFullSpec w).withCost fun _ _ => 250) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter c with hfid_lt hFmap he_lt he_not hx hend hkey hopen hcap hcap_ge hcr hkr hS_sub hpar
  sep_words
  have hWfp : FanPoolWordOk w c.fpCfg := by assumption
  sep_apply multiFanPoolDS_eq w fpH c.metaBuf c.fpCfg c.G c.ℱ c.fanMap c.fMeta c.pref c.S c.fb c.lb
  have hM : MultiMetaInv c.fpCfg c.ℱ c.fanMap c.fMeta c.pref pPref metaL := by assumption
  have hF_mem : c.F ∈ c.ℱ := (hM.fan_mem_F fid c.F hFmap).1
  have hp_eq : pPref (toPoolFan c.F) = c.pref c.F := hM.pref_eq c.F hF_mem
  have hpool_map : poolMap c.fanMap fid = some (toPoolFan c.F) := by simp [poolMap, hFmap]
  have hx' : c.xV = pathEnd c.G (toPoolFan c.F).center (pPref (toPoolFan c.F)) := by
    rw [toPoolFan_center, hp_eq]; exact hx
  sep_step from (c.fpCfg, c.G, poolSet c.ℱ, poolMap c.fanMap, pPref, c.S, c.fb, c.lb, toPoolFan c.F)
  have hlive : ∃ K, ds (3, 1) = some K ∧
      LiveTagCardLe (Function.update ds (keyPar c.xV c.yV) (some c.eNew)) 2 (K / 8) :=
    ⟨c.cCfg.dictK, hcap, hpar.liveTagCardLe_insert_cap hS_sub hWfp.m_pos hcap_ge⟩
  sep_step from (c.xV, c.yV, c.eNew) with hpres_par
  have hpar' : ParDictInv c.G (insert c.eNew c.S) (Function.update ds (keyPar c.xV c.yV) (some c.eNew)) :=
    hpar.insert_edge hend
  have hM' : MultiMetaInv c.fpCfg c.ℱ c.fanMap c.fMeta
      (Function.update c.pref c.F (c.pref c.F ++ [c.eNew]))
      (Function.update pPref (toPoolFan c.F) (pPref (toPoolFan c.F) ++ [c.eNew])) metaL :=
    { hM with
      pref_eq := fun F' hF' => by
        by_cases h : F' = c.F
        · subst h; simp [hp_eq]
        · have hne : toPoolFan F' ≠ toPoolFan c.F := fun he =>
            h (toPoolFan_inj_of_disj hM.fans_disj hF' hF_mem he)
          rw [Function.update_of_ne hne, Function.update_of_ne h]
          exact hM.pref_eq F' hF' }
  sep_apply multiFanPoolDS_intro hM'
  sep_step

/-! ### `multiFanPoolClearAllProg`: full teardown returning `multiFanPoolFree` and `ParDictClean` -/

/-- Tear down `multiFanPoolDS`: remove all remaining `keyPar` entries, zero `metaBuf` for all
live fan slots, and call `fanPoolClearAllProg`. -/
wram_def multiFanPoolClearAllProg (fCopyIds fClearPar fZeroBuf1 fClearAll : ℕ)
    (cH, fpH, metaBuf, D, snapBuf) {
  cnt := fCopyIds(fpH, snapBuf)
  for t in 0 .. cnt {
    fid := mem[snapBuf + t]
    d1 := fClearPar(cH, fpH, D, fid)
    off := 3 * fid
    mem[metaBuf + off] := 0
    mem[metaBuf + off + 1] := 0
    mem[metaBuf + off + 2] := 0
  }
  d2 := fZeroBuf1(snapBuf, cnt)
  d3 := fClearAll(fpH, snapBuf)
  return 0
}

/-- Context for `multiFanPoolClearAllSpec`. -/
structure MultiClearAllCtx where
  cCfg : ColoringCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ

/-- Specification of `multiFanPoolClearAllProg`. -/
def multiFanPoolClearAllSpec (w : ℕ) : OSpec DictState MultiClearAllCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ),
      ⌜args = [cH, fpH, metaBuf, x.cCfg.dictH, snapBuf] ∧
        x.fpCfg.m = x.cCfg.m ∧
        (∀ e₁ ∈ x.S, ∀ e₂ ∈ x.S, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂) ∧
        ParDictInv x.G x.S ds⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free snapBuf x.fpCfg.m
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (snapBuf : ℕ),
      ⌜args = [cH, fpH, metaBuf, x.cCfg.dictH, snapBuf] ∧ r = 0 ∧
        DictPreservesNonPar ds ds' ∧
        ParDictClean ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      multiFanPoolFree fpH metaBuf x.fpCfg *
      Assn.free snapBuf x.fpCfg.m

private theorem set_meta_zero_step {m : ℕ} {xs : List ℕ} {fid : ℕ}
    (hlen : xs.length = 3 * m) (hfid : fid < m) :
    let xs' := ((xs.set (3 * fid) 0).set (3 * fid + 1) 0).set (3 * fid + 2) 0
    xs'.length = 3 * m ∧
    (∀ f' < m,
      xs'.getD (3 * f') 0 = (if f' = fid then 0 else xs.getD (3 * f') 0) ∧
      xs'.getD (3 * f' + 1) 0 = (if f' = fid then 0 else xs.getD (3 * f' + 1) 0) ∧
      xs'.getD (3 * f' + 2) 0 = (if f' = fid then 0 else xs.getD (3 * f' + 2) 0)) := by
  refine ⟨by simp [hlen], fun f' hf' => ?_⟩
  have hlen' : (((xs.set (3 * fid) 0).set (3 * fid + 1) 0).set (3 * fid + 2) 0).length = 3 * m := by
    simp [hlen]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_ne (by omega), List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]
  · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem xs 0 (by omega)]
    by_cases h : f' = fid
    · subst h; rw [List.getElem_set_self]; simp
    · simp only [h, ↓reduceIte]
      rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
        List.getElem_set_ne (by omega)]

private theorem metaL_zero_of_all_cleared {m : ℕ} {metaL : List ℕ}
    (hlen : metaL.length = 3 * m)
    (hz : ∀ fid < m, metaL.getD (3 * fid) 0 = 0 ∧ metaL.getD (3 * fid + 1) 0 = 0 ∧
      metaL.getD (3 * fid + 2) 0 = 0) :
    metaL = List.replicate (3 * m) 0 := by
  refine list_eq_replicate_zero hlen fun i hi => ?_
  have hq : i / 3 < m := by omega
  have hr : i % 3 < 3 := Nat.mod_lt i (by omega)
  have hdiv : 3 * (i / 3) + i % 3 = i := by omega
  have hzf := hz (i / 3) hq
  rcases (by omega : i % 3 = 0 ∨ i % 3 = 1 ∨ i % 3 = 2) with h | h | h
  · have hi_eq : i = 3 * (i / 3) := by omega
    rw [hi_eq]; exact hzf.1
  · have hi_eq : i = 3 * (i / 3) + 1 := by omega
    rw [hi_eq]; exact hzf.2.1
  · have hi_eq : i = 3 * (i / 3) + 2 := by omega
    rw [hi_eq]; exact hzf.2.2

/-- Loop invariant during the `parDelete` + `metaBuf`-zeroing pass of `multiFanPoolClearAllProg`. -/
structure MultiClearAllLoopInv (cfg : FanPoolCfg) (G : EdgeGraph ℕ ℕ)
    (ids : List ℕ) (fanMap : ℕ → Option (VizingFan ℕ ℕ)) (pPref : VizingFan ℕ ℕ → List ℕ)
    (S0 : Finset ℕ) (t : ℕ) (Scur : Finset ℕ) (metaL : List ℕ) (ds0 dsC : DictState) : Prop where
  t_le : t ≤ ids.length
  Scur_eq : Scur = (ids.drop t).toFinset.biUnion fun fid =>
    match fanMap fid with | none => ∅ | some F => (pPref F).toFinset
  Scur_card : Scur.card = ((ids.drop t).map fun fid =>
    match fanMap fid with | none => 0 | some F => (pPref F).length).sum
  Scur_sub : Scur ⊆ S0
  pres : DictPreservesNonPar ds0 dsC
  par : ParDictInv G Scur dsC
  metaL_len : metaL.length = 3 * cfg.m
  meta_zero : ∀ fid < cfg.m, (fid ∈ ids.take t ∨ fanMap fid = none) →
    metaL.getD (3 * fid) 0 = 0 ∧ metaL.getD (3 * fid + 1) 0 = 0 ∧ metaL.getD (3 * fid + 2) 0 = 0

private theorem biUnion_drop_cons {ids : List ℕ} {t : ℕ} (ht : t < ids.length)
    (f : ℕ → Finset ℕ) :
    (ids.drop t).toFinset.biUnion f = f (ids[t]'ht) ∪ (ids.drop (t + 1)).toFinset.biUnion f := by
  rw [List.drop_eq_getElem_cons ht, List.toFinset_cons, Finset.biUnion_insert]

theorem multiFanPoolClearAllProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIds fClearPar fZeroBuf1 fClearAll : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiFanPoolClearAllProg fCopyIds fClearPar fZeroBuf1 fClearAll))
    (isPriv : ℕ → Bool)
    (hCopyIds : OMeets (rdictOracle w dp isPriv) w p fCopyIds
      (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState))
    (hClearPar : OMeets (rdictOracle w dp isPriv) w p fClearPar
      ((multiPathClearParSpec w).withCost fun x _ => 195 * (x.pref x.F).length + 110))
    (hZeroBuf1 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf1
      ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState))
    (hClearAll : OMeets (rdictOracle w dp isPriv) w p fClearAll
      (((fanPoolClearAllSpec w).withCost fun x _ =>
        85 * x.2.2.2.2.2.1.card + 150 * x.2.2.2.2.2.2.2 + 720 * x.2.2.2.2.2.2.1 + 760).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiFanPoolClearAllSpec w).withCost fun x _ =>
        285 * x.S.card + 150 * x.lb + 980 * x.fb + 940) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hm_eq huniq hpar
  sep_words
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  -- Extract key `FanPoolInv` bounds (`ℱ.card ≤ fb`, `S = biUnion`, disjointness of `pPref`).
  sep_apply fanPoolDS_eq w fpH x.fpCfg x.G (poolSet x.ℱ) (poolMap x.fanMap) pPref x.S x.fb x.lb
  have hI : FanPoolInv x.fpCfg x.G (poolSet x.ℱ) (poolMap x.fanMap) pPref x.S
      fanFresh fanFreeTop leafFresh leafFreeTop fanRecL fanFreeL leafPoolL leafFreeL
      vFanIdL vFanPosL edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w x.fpCfg := by assumption
  have hfB : fanFresh ≤ x.fb := by assumption
  have hlB : leafFresh ≤ x.lb := by assumption
  have hcard_le_fb : (poolSet x.ℱ).card ≤ x.fb := by
    have h1 := hI.card_liveFanIds_eq
    have hsub : liveFanIds x.fpCfg.m (poolMap x.fanMap) ⊆ Finset.range fanFresh := by
      intro fid hfid
      rw [mem_liveFanIds] at hfid
      rw [Finset.mem_range]
      by_contra hge
      have := hI.fan_ge_fresh fid (by omega)
      rcases hfid.2 with ⟨F', hF'⟩
      rw [this] at hF'; cases hF'
    have h2 := Finset.card_le_card hsub; rw [Finset.card_range] at h2; omega
  have hcard_le_m : (poolSet x.ℱ).card ≤ x.fpCfg.m := by
    have h1 := hI.card_liveFanIds_eq
    have hsub : liveFanIds x.fpCfg.m (poolMap x.fanMap) ⊆ Finset.range x.fpCfg.m :=
      Finset.filter_subset _ _
    have h2 := Finset.card_le_card hsub; rw [Finset.card_range] at h2; omega
  sep_apply fanPoolDS_intro hI hW hfB hlB
  have h3_lt : 3 < 2 ^ w := by have := hW.hdr_lt; omega
  unfold Assn.free
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb,
      List.replicate x.fpCfg.m 0)
  have hids_len : ls.length = (poolSet x.ℱ).card := by assumption
  have hids_nd : ls.Nodup := by assumption
  have hids_fin : ls.toFinset = liveFanIds x.fpCfg.m (poolMap x.fanMap) := by assumption
  rw [List.drop_replicate]
  let Srem : ℕ → Finset ℕ := fun t =>
    (ls.drop t).toFinset.biUnion fun fid =>
      match poolMap x.fanMap fid with | none => ∅ | some F => (pPref F).toFinset
  have hids_mem : ∀ fid ∈ ls, fid < x.fpCfg.m ∧ ∃ F, poolMap x.fanMap fid = some F := by
    intro fid hfid
    have hm : fid ∈ liveFanIds x.fpCfg.m (poolMap x.fanMap) := hids_fin ▸ List.mem_toFinset.mpr hfid
    exact mem_liveFanIds.mp hm
  have hS_biU : x.S = Srem 0 := by
    dsimp only [Srem]
    rw [List.drop_zero, hI.S_eq, hids_fin]
    ext e
    simp only [Finset.mem_biUnion, mem_liveFanIds]
    constructor
    · rintro ⟨F, hF, he⟩
      obtain ⟨fid, hfid, hfm⟩ := hI.F_mem_fan F hF
      exact ⟨fid, ⟨by have := hI.fanFresh_le; omega, F, hfm⟩, by simpa [hfm] using he⟩
    · rintro ⟨fid, ⟨_, F, hfm⟩, he⟩
      simp only [hfm] at he
      exact ⟨F, hI.fan_mem_F fid F hfm, he⟩
  have hS_sum : ∀ l : List ℕ, l.Nodup → (∀ fid ∈ l, fid ∈ ls) →
      (l.toFinset.biUnion fun fid =>
        match poolMap x.fanMap fid with | none => ∅ | some F => (pPref F).toFinset).card =
      (l.map fun fid =>
        match poolMap x.fanMap fid with | none => 0 | some F => (pPref F).length).sum := by
    intro l
    induction l with
    | nil => intros; simp
    | cons hd tl ih =>
      intro hnd hsub_ids
      rw [List.nodup_cons] at hnd
      obtain ⟨_, Fhd, hFhd⟩ := hids_mem hd (hsub_ids hd (List.mem_cons_self ..))
      have hFhd_mem : Fhd ∈ poolSet x.ℱ := hI.fan_mem_F hd Fhd hFhd
      have hdisj : Disjoint (pPref Fhd).toFinset
          (tl.toFinset.biUnion fun fid =>
            match poolMap x.fanMap fid with | none => ∅ | some F => (pPref F).toFinset) := by
        rw [Finset.disjoint_right]
        intro e he
        simp only [Finset.mem_biUnion, List.mem_toFinset] at he
        obtain ⟨fid', hfid'_tl, he'⟩ := he
        obtain ⟨_, F', hF'⟩ := hids_mem fid' (hsub_ids fid' (List.mem_cons_of_mem _ hfid'_tl))
        simp only [hF'] at he'
        have hne_id : hd ≠ fid' := fun h => hnd.1 (h ▸ hfid'_tl)
        have hne_F : Fhd ≠ F' := fun h => hne_id (hI.fan_inj hd fid' Fhd hFhd (h ▸ hF'))
        exact Finset.disjoint_right.mp (hI.pref_disj Fhd hFhd_mem F' (hI.fan_mem_F fid' F' hF') hne_F) he'
      rw [List.toFinset_cons, Finset.biUnion_insert, hFhd, Finset.card_union_of_disjoint hdisj,
        List.toFinset_card_of_nodup (hI.pref_nodup Fhd hFhd_mem),
        ih hnd.2 (fun f hf => hsub_ids f (List.mem_cons_of_mem _ hf))]
      simp [hFhd]
  have hSrem0_card : (Srem 0).card = x.S.card := by rw [← hS_biU]
  have hinit_inv : MultiClearAllLoopInv x.fpCfg x.G ls (poolMap x.fanMap) pPref x.S
      0 (Srem 0) metaL ds ds := by
    refine ⟨Nat.zero_le _, rfl, ?_, by rw [← hS_biU],
      DictPreservesNonPar.refl ds, by rwa [← hS_biU], hM.metaL_len, fun fid hfid h => ?_⟩
    · dsimp only [Srem]; rw [List.drop_zero]; exact hS_sum ls hids_nd (fun _ h => h)
    · rcases h with hmem | hnone
      · simp at hmem
      · have hfn : x.fanMap fid = none := by
          cases hf' : x.fanMap fid with
          | none => rfl
          | some F' => simp [poolMap, hf'] at hnone
        exact hM.meta_zero fid hfid hfn
  sep_for (fun t (st : List ℕ × DictState × ℕ × ℕ × ℕ) =>
    let mL := st.1; let dsC := st.2.1
    let fidT := st.2.2.1; let d1T := st.2.2.2.1; let offT := st.2.2.2.2
    ⟨[cH, fpH, metaBuf, x.cCfg.dictH, snapBuf, ls.length, t, fidT, d1T, offT, 0, 0],
      dsC,
      MultiClearAllLoopInv x.fpCfg x.G ls (poolMap x.fanMap) pPref x.S t (Srem t) mL ds dsC,
      195 * (Srem t).card + 185 * (ls.length - t) +
        (85 * x.S.card + 150 * x.lb + 720 * x.fb + 25 * ls.length + 820),
      [coloringDS w cH x.cCfg x.G x.χ dsC,
       fanPoolDS w fpH x.fpCfg x.G (poolSet x.ℱ) (poolMap x.fanMap) pPref x.S x.fb x.lb,
       Assn.list metaBuf mL,
       Assn.list snapBuf (ls ++ List.replicate (x.fpCfg.m - ls.length) 0)]⟩)
    with ⟨mL, dsC, fidT, d1T, offT⟩
  · -- Loop body: `t < ls.length`
    have hinv : MultiClearAllLoopInv x.fpCfg x.G ls (poolMap x.fanMap) pPref x.S t (Srem t) mL ds dsC := by
      assumption
    have ht_lt : t < ls.length := by omega
    have hsnap_len : (ls ++ List.replicate (x.fpCfg.m - ls.length) 0).length = x.fpCfg.m := by
      simp; omega
    have hfid_get : (ls ++ List.replicate (x.fpCfg.m - ls.length) 0)[t]'(by omega) = ls[t]'ht_lt :=
      List.getElem_append_left ht_lt
    obtain ⟨hfid_lt, Fcur, hFcur⟩ := hids_mem (ls[t]'ht_lt) (List.getElem_mem ht_lt)
    have hFcur_mem : Fcur ∈ poolSet x.ℱ := hI.fan_mem_F _ Fcur hFcur
    have hScur_split : Srem t = (pPref Fcur).toFinset ∪ Srem (t + 1) := by
      dsimp only [Srem]; rw [biUnion_drop_cons ht_lt, hFcur]
    have hdisj_cur : Disjoint (pPref Fcur).toFinset (Srem (t + 1)) := by
      rw [Finset.disjoint_right]
      intro e he
      dsimp only [Srem] at he
      simp only [Finset.mem_biUnion, List.mem_toFinset] at he
      obtain ⟨fid', hfid'_drop, he'⟩ := he
      have hfid'_in : fid' ∈ ls := List.mem_of_mem_drop hfid'_drop
      obtain ⟨_, F', hF'⟩ := hids_mem fid' hfid'_in
      simp only [hF'] at he'
      have hne_id : ls[t]'ht_lt ≠ fid' := by
        intro hEq
        have hnd_drop : (ls.drop t).Nodup := hids_nd.drop
        rw [List.drop_eq_getElem_cons ht_lt, List.nodup_cons] at hnd_drop
        exact hnd_drop.1 (hEq ▸ hfid'_drop)
      have hne_F : Fcur ≠ F' := fun h => hne_id (hI.fan_inj _ fid' Fcur hFcur (h ▸ hF'))
      exact Finset.disjoint_right.mp (hI.pref_disj Fcur hFcur_mem F' (hI.fan_mem_F fid' F' hF') hne_F) he'
    have hsub_cur : (pPref Fcur).toFinset ⊆ Srem t := by
      rw [hScur_split]; exact Finset.subset_union_left
    have hScur_next : Srem t \ (pPref Fcur).toFinset = Srem (t + 1) := by
      rw [hScur_split, Finset.union_sdiff_cancel_left hdisj_cur]
    have hScur_card_next : (Srem (t + 1)).card =
        ((ls.drop (t + 1)).map fun fid =>
          match poolMap x.fanMap fid with | none => 0 | some F => (pPref F).length).sum :=
      hS_sum (ls.drop (t + 1)) hids_nd.drop (fun _ h => List.mem_of_mem_drop h)
    have hScur_card_drop : (Srem t).card = (pPref Fcur).length + (Srem (t + 1)).card := by
      rw [hinv.Scur_card, List.drop_eq_getElem_cons ht_lt, List.map_cons, List.sum_cons, hFcur,
        hScur_card_next]
    have huniq_cur : ∀ e₁ ∈ Srem t, ∀ e₂ ∈ Srem t, x.G.ends e₁ = x.G.ends e₂ → e₁ = e₂ :=
      fun e₁ h1 e₂ h2 => huniq e₁ (hinv.Scur_sub h1) e₂ (hinv.Scur_sub h2)
    sep_step; rw [hfid_get] at hfid; subst hfid
    let parCtx : MultiClearParCtx :=
      ⟨x.cCfg, x.fpCfg, x.G, x.χ, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, Srem t, x.fb, x.lb, Fcur⟩
    have hpar_c : ParDictInv parCtx.G parCtx.Scur dsC := hinv.par
    sep_step from parCtx with hpres_step hpar_next
    dsimp only [parCtx] at hpar_next ⊢
    rw [hScur_next] at hpar_next
    have hmL_len : mL.length = 3 * x.fpCfg.m := hinv.metaL_len
    have hoff_lt : 3 * ls[t]'ht_lt < 2 ^ w := by have := hW.rec_lt; omega
    sep_step; subst hoff
    sep_step
    sep_step
    sep_step
    refine ⟨by omega, rfl, hScur_card_next,
        hScur_next ▸ Finset.Subset.trans Finset.sdiff_subset hinv.Scur_sub,
        DictPreservesNonPar.trans hinv.pres hpres_step, hpar_next, by simp [hmL_len], fun fid' hfid'_lt hcond => ?_⟩
    have hset := set_meta_zero_step hmL_len hfid_lt
    have hsf := hset.2 fid' hfid'_lt
    by_cases heq : fid' = ls[t]'ht_lt
    · subst heq; simpa using hsf
    · simp only [heq, ↓reduceIte] at hsf
      rw [hsf.1, hsf.2.1, hsf.2.2]
      apply hinv.meta_zero fid' hfid'_lt
      rcases hcond with htake | hnone
      · rw [List.take_add_one, List.getElem?_eq_getElem ht_lt, Option.toList_some,
          List.mem_append, List.mem_singleton] at htake
        exact Or.inl (htake.resolve_right heq)
      · exact Or.inr hnone
  · -- After loop: `t = ls.length`
    have hinv : MultiClearAllLoopInv x.fpCfg x.G ls (poolMap x.fanMap) pPref x.S
        ls.length (Srem ls.length) mL ds dsC := by assumption
    have hdrop_nil : ls.drop ls.length = [] := List.drop_eq_nil_of_le le_rfl
    have hScur_empty : Srem ls.length = ∅ := by dsimp only [Srem]; rw [hdrop_nil]; simp
    have hclean : ParDictClean dsC := (parDictInv_empty_iff x.G dsC).mp (hScur_empty ▸ hinv.par)
    have hpres_end : DictPreservesNonPar ds dsC := hinv.pres
    have htake_all : ls.take ls.length = ls := List.take_of_length_le le_rfl
    have hmL_zero : mL = List.replicate (3 * x.fpCfg.m) 0 := by
      refine metaL_zero_of_all_cleared hinv.metaL_len fun fid hfid => ?_
      apply hinv.meta_zero fid hfid
      cases hf' : poolMap x.fanMap fid with
      | none => exact Or.inr rfl
      | some F' =>
        left; rw [htake_all, ← List.mem_toFinset, hids_fin, mem_liveFanIds]
        exact ⟨hfid, F', hf'⟩
    have hsnap_len : (ls ++ List.replicate (x.fpCfg.m - ls.length) 0).length = x.fpCfg.m := by
      simp; omega
    have hsnap_tail : ∀ j, ls.length ≤ j → j < (ls ++ List.replicate (x.fpCfg.m - ls.length) 0).length →
        (ls ++ List.replicate (x.fpCfg.m - ls.length) 0).getD j 0 = 0 := by
      intro j hj1 hj2
      rw [List.getD_eq_getElem _ _ hj2, List.getElem_append_right (by omega), List.getElem_replicate]
    sep_step from (ls ++ List.replicate (x.fpCfg.m - ls.length) 0, ls.length)
    rw [hsnap_len]
    sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb)
    rw [hmL_zero]
    unfold multiFanPoolFree Assn.free
    sep_step

end Vizing.MultiConstructProg
