module

public import Vizing.DS9.ColoringOps
public import WordRAM.Syntax

/-!
# Section 9 `ColoringDS` edge-recoloring operations (`colUncolorEdge`, `colColorEdge`, `colSet`)

Implements and verifies `O(1)`-oracle-time edge coloring updates on `ColoringDS`
(`ds.tex`, Section 9):

* `DictPreservesNonPhi ds ds'`: all non-`φ'` keys in `D` (`keyPsi` for `ψ` and `keyPar` for
  multigraph parallel edges) are untouched by `ColoringDS` updates.
* `colUncolorEdge`: uncolors a currently colored edge `e` (`χ e = some cOld`) in `O(1)` oracle
  time, updating `phiArr`, `dllBuckets`, `colorCount`, `D` (`φ'`), and `missSet`.
* `colColorEdge`: colors an uncolored edge `e` (`χ e = none`) with `cNew ∈ miss_χ(u) ∩ miss_χ(v)`
  in `O(1)` oracle time.
* `colSet`: general color transition `χ(e) ← cNew` (`0` = uncolor, `1..κ` = color) in `O(1)`
  oracle time, returning the previous color `(χ e).getD 0`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### Preservation of non-`φ'` dictionary keys (`tag ≠ 0`) -/

/-- Two dictionary states agree on every key outside `tag = 0` (`φ'`), hence in particular on all
`ψ` keys (`keyPsi`) and multigraph parallel-edge keys (`keyPar`). -/
def DictPreservesNonPhi (ds ds' : DictState) : Prop :=
  ∀ k : ℕ × ℕ, k.1 % 4 ≠ 0 → ds' k = ds k

theorem DictPreservesNonPhi.refl (ds : DictState) : DictPreservesNonPhi ds ds :=
  fun _ _ => rfl

theorem DictPreservesNonPhi.trans {ds₁ ds₂ ds₃ : DictState}
    (h1 : DictPreservesNonPhi ds₁ ds₂) (h2 : DictPreservesNonPhi ds₂ ds₃) :
    DictPreservesNonPhi ds₁ ds₃ :=
  fun k hk => (h2 k hk).trans (h1 k hk)

theorem DictPreservesNonPhi.update_keyPhi (ds : DictState) (u c : ℕ) (val : Option ℕ) :
    DictPreservesNonPhi ds (Function.update ds (keyPhi u c) val) := by
  intro k hk
  have hne : k ≠ keyPhi u c := by
    intro heq; subst heq; simp [keyPhi] at hk
  exact Function.update_of_ne hne val ds

theorem DictPreservesNonPhi.eq_keyPsi {ds ds' : DictState} (h : DictPreservesNonPhi ds ds')
    (u c : ℕ) : ds' (keyPsi u c) = ds (keyPsi u c) :=
  h (keyPsi u c) (by simp [keyPsi])

theorem DictPreservesNonPhi.eq_keyPar {ds ds' : DictState} (h : DictPreservesNonPhi ds ds')
    (u v : ℕ) : ds' (keyPar u v) = ds (keyPar u v) :=
  h (keyPar u v) (by simp [keyPar])

theorem DictPreservesNonPhi.eq_dictHandle {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') :
    ds' (3, 0) = ds (3, 0) :=
  h (3, 0) (by decide)

theorem DictPreservesNonPhi.eq_dictCap {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') :
    ds' (3, 1) = ds (3, 1) :=
  h (3, 1) (by decide)

theorem DictPreservesNonPhi.eq_dictColors {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') :
    ds' keyDictColors = ds keyDictColors :=
  h keyDictColors (by decide)

theorem DictPreservesNonPhi.preserves_dictColorsFit {mode : PaletteMode} {κ : ℕ}
    {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') (hfit : DictColorsFit mode κ ds) :
    DictColorsFit mode κ ds' :=
  hfit.of_eq_colors h.eq_dictColors

theorem DictPreservesNonPhi.eq_dictKeys {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') :
    ds' keyDictKeys = ds keyDictKeys :=
  h keyDictKeys (by decide)

theorem DictPreservesNonPhi.preserves_dictKeysFit {mode : PaletteMode} {n : ℕ}
    {ds ds' : DictState} (h : DictPreservesNonPhi ds ds') (hfit : DictKeysFit mode n ds) :
    DictKeysFit mode n ds' :=
  hfit.of_eq_keys h.eq_dictKeys

theorem DictPreservesNonPhi.preserves_tag2_empty {ds ds' : DictState} {P : Prop}
    (h : DictPreservesNonPhi ds ds') (htag2 : P → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds k = none) :
    P → ∀ k : ℕ × ℕ, k.1 % 4 = 2 → ds' k = none :=
  fun hp k hk => (h k (by omega)).trans (htag2 hp k hk)

/-! ### `colUncolorEdge`: uncolor a colored edge in `O(1)` oracle time -/

/-- Uncolor edge `e` (precondition: `χ e = some cOld`) in `O(1)` oracle time. -/
wram_def colUncolorEdge (fUnlink fPrepend fCCDec fDictDel fVsetsIns : ℕ) (cH, e) {
  phiArr := mem[cH + 9]
  cOld := mem[phiArr + e]
  mem[phiArr + e] := 0
  ccHead := mem[cH + 10]
  ccPrev := mem[cH + 11]
  ccNext := mem[cH + 12]
  r := fUnlink(ccHead, ccPrev, ccNext, cOld, e)
  r := fPrepend(ccHead, ccPrev, ccNext, 0, e)
  ccBase := mem[cH + 13]
  r := fCCDec(ccBase, cOld - 1)
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  u := mem[uArr + e]
  v := mem[vArr + e]
  D := mem[cH + 15]
  r := fDictDel(D, 4 * u, cOld)
  r := fDictDel(D, 4 * v, cOld)
  missH := mem[cH + 14]
  r := fVsetsIns(missH, u, cOld)
  r := fVsetsIns(missH, v, cOld)
  return cOld
}

/-- Specification of `colUncolorEdge`: uncolors a currently colored edge `e` (`χ e ≠ none`),
preserving `coloringDS` and all non-`φ'` dictionary keys, and returning the old color `cOld`. -/
def colUncolorEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ e < cfg.m ∧ χ e ≠ none⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ r = (χ e).getD 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    coloringDS w cH cfg G (Function.update χ e none) ds'

theorem colUncolorEdge_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fUnlink fPrepend fCCDec fVsetsIns : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colUncolorEdge fUnlink fPrepend fCCDec dp.fDelete fVsetsIns))
    (isPriv : ℕ → Bool)
    (hUnlink : OMeets (rdictOracle w dp isPriv) w p fUnlink
      ((dllUnlinkSpec.withCost fun _ _ => 95).toOSpec DictState))
    (hPrepend : OMeets (rdictOracle w dp isPriv) w p fPrepend
      (((dllPrependSpec w).withCost fun _ _ => 65).toOSpec DictState))
    (hDec : OMeets (rdictOracle w dp isPriv) w p fCCDec
      ((colorCountDecSpec.withCost fun _ _ => 140).toOSpec DictState))
    (hVIns : OMeets (rdictOracle w dp isPriv) w p fVsetsIns
      ((vsetsInsertSpec.withCost fun _ _ => 130).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colUncolorEdgeSpec w).withCost fun _ _ => 750) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hDel := rdictDelete_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with he hne
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨cOld, hce⟩
  · exact absurd h0 hne
  have heE : e ∈ G.edges := h.edges_eq ▸ Finset.mem_range.mpr he
  have ⟨hcOld1, hcOld2⟩ := h_1.proper.color_bounds heE hce
  have hpl := h_1.phiL_len; have hul := h.uL_len; have hvl := h.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := h.ends_eq e he
  have hpe : phiL[e]'(by wr_omega) = cOld := by
    have := h_1.phiL_eq e he; rw [List.getD_eq_getElem _ _ (by wr_omega), hce] at this; exact this
  have hcb : colBucket cfg.m χ e = some cOld := by simp [colBucket, he, hce]
  have hcnt_pos : 0 < colCountFn G χ (cOld - 1) := by
    simp only [colCountFn, show cOld - 1 + 1 = cOld by omega, EdgeGraph.colorCount]
    exact Finset.card_pos.mpr ⟨e, EdgeGraph.mem_colorClass.mpr ⟨heE, hce⟩⟩
  have h4u : 4 * uL[e]'(by wr_omega) < 2 ^ w := by
    have := h_2.key_lt
    rw [← List.getD_eq_getElem uL 0 (by wr_omega)]
    wr_omega
  have h4v : 4 * vL[e]'(by wr_omega) < 2 ^ w := by
    have := h_2.key_lt
    rw [← List.getD_eq_getElem vL 0 (by wr_omega)]
    wr_omega
  have hu_lt' : uL[e]'(by wr_omega) < cfg.missVSetCfg.n := by
    rwa [← List.getD_eq_getElem uL 0 (by wr_omega)]
  have hv_lt' : vL[e]'(by wr_omega) < cfg.missVSetCfg.n := by
    rwa [← List.getD_eq_getElem vL 0 (by wr_omega)]
  have hm_lt : cfg.m < 2 ^ w := h_2.m_lt
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem uL 0 (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem vL 0 (by wr_omega)).symm
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step; rw [hpe]
  sep_step
  sep_step; dsimp [ColoringCfg.header] at hccHead; subst hccHead
  sep_step; dsimp [ColoringCfg.header] at hccPrev; subst hccPrev
  sep_step; dsimp [ColoringCfg.header] at hccNext; subst hccNext
  sep_step from (cfg.κ + 1, cfg.m, colBucket cfg.m χ)
  sep_step from (cfg.κ + 1, cfg.m, Function.update (colBucket cfg.m χ) e none)
  sep_step; dsimp [ColoringCfg.header] at hccBase; subst hccBase
  sep_step from (cfg.κ, cfg.m, colCountFn G χ)
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; sep_step
  have hopen1 : ds (3, 0) = some cfg.dictH := h_1.dictOpen
  have htag_u : (4 * uL[e]'(by wr_omega)) % 4 < 3 := by omega
  have htag_v : (4 * vL[e]'(by wr_omega)) % 4 < 3 := by omega
  have hpres_u := DictPreservesNonPhi.update_keyPhi ds (uL[e]'(by wr_omega)) cOld none
  have hopen2 : Function.update ds (4 * uL[e]'(by wr_omega), cOld) none (3, 0) = some cfg.dictH := by
    simpa [keyPhi] using hpres_u.eq_dictHandle.trans hopen1
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  sep_step from (cfg.dictH, 4 * uL[e]'(by wr_omega), cOld)
  sep_step from (cfg.dictH, 4 * vL[e]'(by wr_omega), cOld)
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cfg.missVSetCfg, missVSetState cfg G χ)
  sep_step from (cfg.missVSetCfg, vsetsInsertState (missVSetState cfg G χ) (uL[e]'(by wr_omega)) cOld)
  -- Reassemble `coloringDS` for `Function.update χ e none`:
  have hcb_eq : Function.update (Function.update (colBucket cfg.m χ) e none) e (some 0) =
      colBucket cfg.m (Function.update χ e none) := by
    rw [Function.update_idem, colBucket_update cfg.m χ he none]; rfl
  have hcc_eq : Function.update (colCountFn G χ) (cOld - 1) (colCountFn G χ (cOld - 1) - 1) =
      colCountFn G (Function.update χ e none) := (colCountFn_update_none h_1.proper heE hce).symm
  have hvs_eq : vsetsInsertState (vsetsInsertState (missVSetState cfg G χ) (uL[e]'(by wr_omega)) cOld)
      (vL[e]'(by wr_omega)) cOld =
      missVSetState cfg G (Function.update χ e none) := by
    rw [hue, hve]; exact (missVSetState_update_none h_1.proper heE hends hce hu_lt hv_lt).symm
  have hds_eq : Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cOld) none)
      (4 * vL[e]'(by wr_omega), cOld) none =
      Function.update (Function.update ds (keyPhi (uL.getD e 0) cOld) none)
        (keyPhi (vL.getD e 0) cOld) none := by rw [hue, hve]; rfl
  have hpres_all : DictPreservesNonPhi ds
      (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cOld) none)
        (4 * vL[e]'(by wr_omega), cOld) none) :=
    hpres_u.trans (DictPreservesNonPhi.update_keyPhi _ (vL[e]'(by wr_omega)) cOld none)
  have hS' : ColoringStateInv cfg G (Function.update χ e none) (phiL.set e 0)
      (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cOld) none)
        (4 * vL[e]'(by wr_omega), cOld) none) := by
    refine ⟨h_1.proper.update_none e, by simp [hpl], ?_, ?_, ?_, ?_, h_1.dictCap_ge, ?_, ?_, ?_⟩
    · intro e' he'
      rw [getD_set_eq]
      by_cases hee : e' = e
      · subst hee; simp [hpl, he]
      · simp only [hee, false_and, ↓reduceIte, Function.update_of_ne hee]
        exact h_1.phiL_eq e' he'
    · rw [hds_eq]
      exact h_1.phiDict.update_none h_1.proper heE hends hce
    · exact hpres_all.eq_dictHandle.trans h_1.dictOpen
    · exact hpres_all.eq_dictCap.trans h_1.dictCap
    · exact hpres_all.preserves_tag2_empty h_1.tag2_empty
    · exact hpres_all.preserves_dictColorsFit h_1.dictColorsFit
    · exact hpres_all.preserves_dictKeysFit h_1.dictKeysFit
  rw [hcb_eq, hcc_eq, hvs_eq]
  sep_apply coloringDS_intro h hS' h_2
  sep_run

/-! ### `colColorEdge`: color an uncolored edge in `O(1)` oracle time -/

/-- Color an uncolored edge `e` (`χ e = none`) with `cNew ∈ miss_χ(u) ∩ miss_χ(v)` in `O(1)`
oracle time. -/
wram_def colColorEdge (fUnlink fPrepend fCCInc fDictIns fVsetsDel : ℕ) (cH, e, cNew) {
  phiArr := mem[cH + 9]
  mem[phiArr + e] := cNew
  ccHead := mem[cH + 10]
  ccPrev := mem[cH + 11]
  ccNext := mem[cH + 12]
  r := fUnlink(ccHead, ccPrev, ccNext, 0, e)
  r := fPrepend(ccHead, ccPrev, ccNext, cNew, e)
  ccBase := mem[cH + 13]
  r := fCCInc(ccBase, cNew - 1)
  uArr := mem[cH + 5]
  vArr := mem[cH + 6]
  u := mem[uArr + e]
  v := mem[vArr + e]
  D := mem[cH + 15]
  r := fDictIns(D, 4 * u, cNew, e)
  r := fDictIns(D, 4 * v, cNew, e)
  missH := mem[cH + 14]
  r := fVsetsDel(missH, u, cNew)
  r := fVsetsDel(missH, v, cNew)
  return 0
}

/-- Specification of `colColorEdge`: colors an uncolored edge `e` with `cNew ∈ miss_χ(u) ∩ miss_χ(v)`,
preserving `coloringDS` and all non-`φ'` dictionary keys. -/
def colColorEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ e < cfg.m ∧ χ e = none ∧ 1 ≤ cNew ∧ cNew ≤ cfg.κ ∧
      ∀ x ∈ G.ends e, cNew ∈ G.miss cfg.κ χ x⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    coloringDS w cH cfg G (Function.update χ e (some cNew)) ds'

theorem colColorEdge_omeets {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {p : Program} {f fUnlink fPrepend fCCInc fVsetsDel : ℕ}
    (hw : 15 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colColorEdge fUnlink fPrepend fCCInc dp.fInsert fVsetsDel))
    (isPriv : ℕ → Bool)
    (hUnlink : OMeets (rdictOracle w dp isPriv) w p fUnlink
      ((dllUnlinkSpec.withCost fun _ _ => 95).toOSpec DictState))
    (hPrepend : OMeets (rdictOracle w dp isPriv) w p fPrepend
      (((dllPrependSpec w).withCost fun _ _ => 65).toOSpec DictState))
    (hInc : OMeets (rdictOracle w dp isPriv) w p fCCInc
      ((colorCountIncSpec.withCost fun _ _ => 140).toOSpec DictState))
    (hVDel : OMeets (rdictOracle w dp isPriv) w p fVsetsDel
      ((vsetsDeleteSpec.withCost fun _ _ => 160).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colColorEdgeSpec w).withCost fun _ _ => 810) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hIns := rdictInsert_omeets (w := w) hdp (p := p) isPriv
  sep_enter ⟨cfg, G, χ⟩ with he hnone hc1 hc2 hmiss
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have heE : e ∈ G.edges := h.edges_eq ▸ Finset.mem_range.mpr he
  have hpl := h_1.phiL_len; have hul := h.uL_len; have hvl := h.vL_len
  obtain ⟨hu_lt, hv_lt, hends⟩ := h.ends_eq e he
  have hcb : colBucket cfg.m χ e = some 0 := by simp [colBucket, he, hnone]
  have hcnt_lt : colCountFn G χ (cNew - 1) < cfg.m := by
    simp only [colCountFn, show cNew - 1 + 1 = cNew by omega, EdgeGraph.colorCount]
    have hss : G.colorClass χ cNew ⊂ G.edges := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
      have hm : e ∈ G.colorClass χ cNew := heq ▸ heE
      have hce := (EdgeGraph.mem_colorClass.mp hm).2
      rw [hnone] at hce; cases hce
    calc (G.colorClass χ cNew).card < G.edges.card := Finset.card_lt_card hss
      _ = cfg.m := by rw [h.edges_eq, Finset.card_range]
  have h4u : 4 * uL[e]'(by wr_omega) < 2 ^ w := by
    have := h_2.key_lt
    rw [← List.getD_eq_getElem uL 0 (by wr_omega)]
    wr_omega
  have h4v : 4 * vL[e]'(by wr_omega) < 2 ^ w := by
    have := h_2.key_lt
    rw [← List.getD_eq_getElem vL 0 (by wr_omega)]
    wr_omega
  have hu_lt' : uL[e]'(by wr_omega) < cfg.missVSetCfg.n := by
    rwa [← List.getD_eq_getElem uL 0 (by wr_omega)]
  have hv_lt' : vL[e]'(by wr_omega) < cfg.missVSetCfg.n := by
    rwa [← List.getD_eq_getElem vL 0 (by wr_omega)]
  have hm_lt : cfg.m < 2 ^ w := h_2.m_lt
  have hue : uL[e]'(by wr_omega) = uL.getD e 0 := (List.getD_eq_getElem uL 0 (by wr_omega)).symm
  have hve : vL[e]'(by wr_omega) = vL.getD e 0 := (List.getD_eq_getElem vL 0 (by wr_omega)).symm
  sep_step; dsimp [ColoringCfg.header] at hphiArr; subst hphiArr
  sep_step
  sep_step; dsimp [ColoringCfg.header] at hccHead; subst hccHead
  sep_step; dsimp [ColoringCfg.header] at hccPrev; subst hccPrev
  sep_step; dsimp [ColoringCfg.header] at hccNext; subst hccNext
  sep_step from (cfg.κ + 1, cfg.m, colBucket cfg.m χ)
  sep_step from (cfg.κ + 1, cfg.m, Function.update (colBucket cfg.m χ) e none)
  sep_step; dsimp [ColoringCfg.header] at hccBase; subst hccBase
  sep_step from (cfg.κ, cfg.m, colCountFn G χ)
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step; dsimp [ColoringCfg.header] at hvArr; subst hvArr
  sep_step; sep_step
  have hopen1 : ds (3, 0) = some cfg.dictH := h_1.dictOpen
  have hK1 : ds (3, 1) = some cfg.dictK := h_1.dictCap
  have hKm : 16 * cfg.m ≤ cfg.dictK := h_1.dictCap_ge
  have htag_u : (4 * uL[e]'(by wr_omega)) % 4 < 3 := by omega
  have htag_v : (4 * vL[e]'(by wr_omega)) % 4 < 3 := by omega
  have hpres_u := DictPreservesNonPhi.update_keyPhi ds (uL[e]'(by wr_omega)) cNew (some e)
  have hopen2 : Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e) (3, 0) = some cfg.dictH := by
    simpa [keyPhi] using hpres_u.eq_dictHandle.trans hopen1
  have hK2 : Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e) (3, 1) = some cfg.dictK := by
    simpa [keyPhi] using hpres_u.eq_dictCap.trans hK1
  have hcr1 : ColorInRange ds cNew := h_1.dictColorsFit.colorInRange_of_le hc2
  have hcr2 : ColorInRange (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e)) cNew :=
    colorInRange_of_eq_colors (by simpa [keyPhi] using hpres_u.eq_dictColors) hcr1
  have hkr1 : KeyInRange ds (4 * uL[e]'(by wr_omega)) :=
    h_1.dictKeysFit.keyInRange_four_mul hu_lt'
  have hkr2 : KeyInRange (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
      (4 * vL[e]'(by wr_omega)) :=
    keyInRange_of_eq_keys (by simpa [keyPhi] using hpres_u.eq_dictKeys)
      (h_1.dictKeysFit.keyInRange_four_mul hv_lt')
  have hlive1 : LiveTagCardLe (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
      ((4 * uL[e]'(by wr_omega)) % 4) (cfg.dictK / 8) := by
    have h2m : 2 * cfg.m ≤ cfg.dictK / 8 := by omega
    rw [show (4 * uL[e]'(by wr_omega)) % 4 = 0 by omega]
    refine liveTagCardLe_mono h2m (liveTagCardLe_tag0_of_edges (G := G) (uL := uL) (vL := vL)
      (χ := Function.update χ e (some cNew)) (fun e' he' => (h.ends_eq e' he').2.2) fun u' c' hne => ?_)
    by_cases hk : keyPhi u' c' = (4 * uL[e]'(by wr_omega), cNew)
    · have hk' : keyPhi u' c' = keyPhi (uL.getD e 0) cNew := by rwa [← hue]
      obtain ⟨rfl, rfl⟩ := keyPhi_inj hk'
      exact ⟨e, he, hends ▸ Sym2.mem_mk_left _ _, by simp⟩
    · rw [Function.update_of_ne hk] at hne
      rcases Option.eq_none_or_eq_some (ds (keyPhi u' c')) with h0 | ⟨e', he'⟩
      · exact absurd h0 hne
      · obtain ⟨he'E, hu'e', hce'⟩ := (h_1.phiDict u' c').1 e' he'
        have he'ne : e' ≠ e := fun hEq => by subst hEq; rw [hnone] at hce'; cases hce'
        exact ⟨e', Finset.mem_range.mp (h.edges_eq ▸ he'E), hu'e', by rw [Function.update_of_ne he'ne]; exact hce'⟩
  have hlive2 : LiveTagCardLe
      (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
        (4 * vL[e]'(by wr_omega), cNew) (some e))
      ((4 * vL[e]'(by wr_omega)) % 4) (cfg.dictK / 8) := by
    have h2m : 2 * cfg.m ≤ cfg.dictK / 8 := by omega
    rw [show (4 * vL[e]'(by wr_omega)) % 4 = 0 by omega]
    refine liveTagCardLe_mono h2m (liveTagCardLe_tag0_of_edges (G := G) (uL := uL) (vL := vL)
      (χ := Function.update χ e (some cNew)) (fun e' he' => (h.ends_eq e' he').2.2) fun u' c' hne => ?_)
    by_cases hkv : keyPhi u' c' = (4 * vL[e]'(by wr_omega), cNew)
    · have hk' : keyPhi u' c' = keyPhi (vL.getD e 0) cNew := by rwa [← hve]
      obtain ⟨rfl, rfl⟩ := keyPhi_inj hk'
      exact ⟨e, he, hends ▸ Sym2.mem_mk_right _ _, by simp⟩
    · rw [Function.update_of_ne hkv] at hne
      by_cases hku : keyPhi u' c' = (4 * uL[e]'(by wr_omega), cNew)
      · have hk' : keyPhi u' c' = keyPhi (uL.getD e 0) cNew := by rwa [← hue]
        obtain ⟨rfl, rfl⟩ := keyPhi_inj hk'
        exact ⟨e, he, hends ▸ Sym2.mem_mk_left _ _, by simp⟩
      · rw [Function.update_of_ne hku] at hne
        rcases Option.eq_none_or_eq_some (ds (keyPhi u' c')) with h0 | ⟨e', he'⟩
        · exact absurd h0 hne
        · obtain ⟨he'E, hu'e', hce'⟩ := (h_1.phiDict u' c').1 e' he'
          have he'ne : e' ≠ e := fun hEq => by subst hEq; rw [hnone] at hce'; cases hce'
          exact ⟨e', Finset.mem_range.mp (h.edges_eq ▸ he'E), hu'e', by rw [Function.update_of_ne he'ne]; exact hce'⟩
  have hcap_ins1 : ∃ K', ds (3, 1) = some K' ∧
      LiveTagCardLe (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
        ((4 * uL[e]'(by wr_omega)) % 4) (K' / 8) := ⟨cfg.dictK, hK1, hlive1⟩
  have hcap_ins2 : ∃ K', Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e) (3, 1) = some K' ∧
      LiveTagCardLe
        (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
          (4 * vL[e]'(by wr_omega), cNew) (some e))
        ((4 * vL[e]'(by wr_omega)) % 4) (K' / 8) := ⟨cfg.dictK, hK2, hlive2⟩
  sep_step; dsimp [ColoringCfg.header] at hD; subst hD
  sep_step from (cfg.dictH, 4 * uL[e]'(by wr_omega), cNew, e)
  sep_step from (cfg.dictH, 4 * vL[e]'(by wr_omega), cNew, e)
  sep_step; dsimp [ColoringCfg.header] at hmissH; subst hmissH
  sep_step from (cfg.missVSetCfg, missVSetState cfg G χ)
  sep_step from (cfg.missVSetCfg, vsetsDeleteState (missVSetState cfg G χ) (uL[e]'(by wr_omega)) cNew)
  have hcb_eq : Function.update (Function.update (colBucket cfg.m χ) e none) e (some cNew) =
      colBucket cfg.m (Function.update χ e (some cNew)) := by
    rw [Function.update_idem, colBucket_update cfg.m χ he (some cNew)]; rfl
  have hcc_eq : Function.update (colCountFn G χ) (cNew - 1) (colCountFn G χ (cNew - 1) + 1) =
      colCountFn G (Function.update χ e (some cNew)) := (colCountFn_update_some heE hnone hc1).symm
  have hvs_eq : vsetsDeleteState (vsetsDeleteState (missVSetState cfg G χ) (uL[e]'(by wr_omega)) cNew)
      (vL[e]'(by wr_omega)) cNew =
      missVSetState cfg G (Function.update χ e (some cNew)) := by
    rw [hue, hve]; exact (missVSetState_update_some heE hends hnone hu_lt hv_lt).symm
  have hds_eq : Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
      (4 * vL[e]'(by wr_omega), cNew) (some e) =
      Function.update (Function.update ds (keyPhi (uL.getD e 0) cNew) (some e))
        (keyPhi (vL.getD e 0) cNew) (some e) := by rw [hue, hve]; rfl
  have hu_miss : cNew ∈ G.miss cfg.κ χ (uL.getD e 0) :=
    hmiss _ (hends ▸ Sym2.mem_mk_left _ _)
  have hv_miss : cNew ∈ G.miss cfg.κ χ (vL.getD e 0) :=
    hmiss _ (hends ▸ Sym2.mem_mk_right _ _)
  have hpres_all : DictPreservesNonPhi ds
      (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
        (4 * vL[e]'(by wr_omega), cNew) (some e)) :=
    hpres_u.trans (DictPreservesNonPhi.update_keyPhi _ (vL[e]'(by wr_omega)) cNew (some e))
  have hS' : ColoringStateInv cfg G (Function.update χ e (some cNew)) (phiL.set e cNew)
      (Function.update (Function.update ds (4 * uL[e]'(by wr_omega), cNew) (some e))
        (4 * vL[e]'(by wr_omega), cNew) (some e)) := by
    refine ⟨h_1.proper.update_some heE hends hu_miss hv_miss, by simp [hpl], ?_, ?_, ?_, ?_, hKm, ?_, ?_, ?_⟩
    · intro e' he'
      rw [getD_set_eq]
      by_cases hee : e' = e
      · subst hee; simp [hpl, he]
      · simp only [hee, false_and, ↓reduceIte, Function.update_of_ne hee]
        exact h_1.phiL_eq e' he'
    · rw [hds_eq]
      exact h_1.phiDict.update_some heE hends hnone
    · exact hpres_all.eq_dictHandle.trans h_1.dictOpen
    · exact hpres_all.eq_dictCap.trans hK1
    · exact hpres_all.preserves_tag2_empty h_1.tag2_empty
    · exact hpres_all.preserves_dictColorsFit h_1.dictColorsFit
    · exact hpres_all.preserves_dictKeysFit h_1.dictKeysFit
  rw [hcb_eq, hcc_eq, hvs_eq]
  sep_apply coloringDS_intro h hS' h_2
  sep_run

/-! ### `colSet`: general color update `χ(e) ← cNew` in `O(1)` oracle time -/

/-- Set edge `e` to color `cNew` (`0` = uncolor, `1..κ` = color) in `O(1)` oracle time, returning
the previous color `(χ e).getD 0`. -/
wram_def colSet (fGet fUncolor fColor : ℕ) (cH, e, cNew) {
  cOld := fGet(cH, e)
  if cOld == cNew {
    return cOld
  }
  if 0 < cOld {
    r := fUncolor(cH, e)
  }
  if 0 < cNew {
    r := fColor(cH, e, cNew)
  }
  return cOld
}

/-- Specification of `colSet`: updates `χ e` to `if cNew = 0 then none else some cNew`, returning
the previous color `(χ e).getD 0` and preserving all non-`φ'` dictionary keys. -/
def colSetSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ e < cfg.m ∧ cNew ≤ cfg.κ ∧
      (1 ≤ cNew → χ e ≠ some cNew → ∀ x ∈ G.ends e, cNew ∈ G.miss cfg.κ χ x)⌝ *
    coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' => ⨆ (cH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, e, cNew] ∧ r = (χ e).getD 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    coloringDS w cH cfg G (Function.update χ e (if cNew = 0 then none else some cNew)) ds'

theorem colSet_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fGet fUncolor fColor : ℕ}
    (hw : 1 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (colSet fGet fUncolor fColor))
    (isPriv : ℕ → Bool)
    (hGet : OMeets (rdictOracle w dp isPriv) w p fGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hUncolor : OMeets (rdictOracle w dp isPriv) w p fUncolor
      ((colUncolorEdgeSpec w).withCost fun _ _ => 750))
    (hColor : OMeets (rdictOracle w dp isPriv) w p fColor
      ((colColorEdgeSpec w).withCost fun _ _ => 810)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((colSetSpec w).withCost fun _ _ => 1650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ⟩ with he hc2 hmiss
  sep_words
  sep_step from (cfg, G, χ, ds) with hcOld0 hcOld_some hcOld_eq
  sep_step
  · -- `cOld == cNew`: no-op!
    have hupd : Function.update χ e (if cNew = 0 then none else some cNew) = χ := by
      funext e'
      by_cases hee : e' = e
      · subst hee; rw [Function.update_self]
        by_cases h0 : cNew = 0
        · subst h0; simp only [↓reduceIte]; exact (hcOld0.mp (hcOld_eq.symm.trans hcond)).symm
        · simp only [h0, ↓reduceIte]
          exact ((hcOld_some cNew (by omega)).mp (hcOld_eq.symm.trans hcond)).symm
      · exact Function.update_of_ne hee _ χ
    rw [← hupd]
    sep_run
    rw [hupd]; exact hcOld_eq
  · -- `cOld ≠ cNew` (step past `.nop` of the `if` without `else`)
    sep_step; sep_step
    · -- `0 < cOld`: uncolor first
      have hne_none : χ e ≠ none := fun h0 => by have := hcOld0.mpr h0; omega
      sep_step from (cfg, G, χ) with hpres1
      sep_step
      · -- `0 < cNew`: color with `cNew`
        have hmiss_upd : ∀ x ∈ G.ends e, cNew ∈ G.miss cfg.κ (Function.update χ e none) x := by
          intro x hx
          have hne_cNew : χ e ≠ some cNew := fun hc =>
            hcond (hcOld_eq.trans ((hcOld_some cNew (by omega)).mpr hc))
          have hm := hmiss (by omega) hne_cNew x hx
          rcases Option.eq_none_or_eq_some (χ e) with h0 | ⟨c0, hc0⟩
          · exact absurd h0 hne_none
          · have heE : e ∈ G.edges := hwords_3 ▸ Finset.mem_range.mpr he
            rw [miss_update_none_of_mem hwords heE hx hc0]
            exact Finset.mem_insert_of_mem hm
        sep_step from (cfg, G, Function.update χ e none) with hpres2
        have hupd : Function.update (Function.update χ e none) e (some cNew) =
            Function.update χ e (if cNew = 0 then none else some cNew) := by
          rw [Function.update_idem, ite_eq_right_iff.mpr (by omega)]
        rw [hupd]
        sep_run
        exact hpres1.trans hpres2
      · -- `cNew = 0`: stay uncolored
        have hc0 : cNew = 0 := by omega
        subst hc0
        sep_run
    · -- `cOld = 0`: already uncolored, so `cNew > 0`
      have hc0 : (χ e).getD 0 = 0 := by omega
      have hnone : χ e = none := hcOld0.mp hc0
      have hcNew_pos : 0 < cNew := by omega
      have hmiss' : ∀ x ∈ G.ends e, cNew ∈ G.miss cfg.κ χ x :=
        hmiss (by omega) (by rw [hnone]; simp)
      sep_step; sep_step
      sep_step from (cfg, G, χ) with hpres
      have hite : (if cNew = 0 then none else some cNew) = some cNew := by
        simp [show cNew ≠ 0 by omega]
      rw [← hite]
      sep_run

end Vizing.DS9
