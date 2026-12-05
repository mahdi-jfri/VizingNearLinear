module

public import Vizing.ExtendProg.CalleeSpecs
public import Vizing.ExtendProg.SetupHelpers
public import Vizing.DS9.IntrusiveDLL

/-!
# Setup and teardown procedures for `Extend-To` (`extendSetup` and `extendTeardown`)

Composes the `SetupHelpers` and `Vizing/DS9/` initialization/teardown procedures into
two `OMeets` procedures under `rdictOracle w dp isPriv`, shared verbatim between simple-graph
`Extend-To` (`PaletteMode.simple`, `κ = ΔH + 1`) and multigraph `Extend-To`
(`PaletteMode.multi`, `κ = ΔH + μH`):

* `extendSetup`: extracts local subgraph arrays (`extendCopyIn`), writes the `ColoringDS` and
  `UCompDS` headers (`extendWriteColHdr`, `extendWriteUHdr`) using the shared open dictionary
  handle `dictH` (without calling `rdictInit`), runs `ds9Init`, and re-zeroes the 4
  temporary local arrays via `arrZero(locU, 4 * m')` (`≤ 3600 * m' + 2200` steps).
* `extendTeardown`: copies the final coloring from `ColoringDS` back into `cP` along `sP`
  (`extendCopyOut`), tears down `ColoringDS` and `UCompDS` via `ds9Clear` (no `rdictClear`,
  restoring `dictCleanInv dictH K ds'`), and reassembles all scratch blocks into contiguous
  `Assn.free` regions (`≤ 2300 * m' + 2000` steps).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9

namespace Vizing.ExtendProg

/-! ### 1. Scratch layout helpers for `DS9` inside `Extend-To` -/

/-- `ColoringCfg` placed at `eScrP` using `vScrP` (`degArr`) and `vScrP + n` (`addrMiss`). -/
def extendColCfg (n m' κ : ℕ) (mode : PaletteMode) (vScrP eScrP dictH dictK : ℕ) : ColoringCfg :=
  ColoringCfg.ofScratch eScrP n m' κ mode vScrP (vScrP + n) dictH dictK

/-- `UCompCfg` placed at `eScrP + coloringScratchWords m' κ` using `vScrP + 2 * n`. -/
def extendUCfg (n m' κ vScrP eScrP dictH dictK : ℕ) : UCompCfg :=
  UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * n) dictH dictK

/-- Total edge-indexed scratch words used by `DS9` (`ColoringDS` + `UCompDS`). -/
def ds9TotalWords (m' κ : ℕ) : ℕ :=
  coloringScratchWords m' κ + ucompScratchWords m' κ

/-- Total edge-indexed scratch words used by `extendSetup` (`DS9` + `cntBuf[κ]` + `4 * m'`). -/
def setupEdgeWords (m' κ : ℕ) : ℕ :=
  ds9TotalWords m' κ + κ + 4 * m'

theorem free_split_vert3 (vScrP n : ℕ) :
    Assn.free vScrP (3 * n) =
      Assn.free vScrP n * Assn.free (vScrP + n) n * Assn.free (vScrP + 2 * n) n := by
  have h1 : 3 * n = n + (n + n) := by omega
  rw [h1, Assn.free_add', Assn.free_add', mul_assoc]
  have ha : vScrP + n + n = vScrP + 2 * n := by omega
  rw [ha]

theorem free_split_setupEdge (eScrP m' κ : ℕ) :
    let uH := eScrP + coloringScratchWords m' κ
    let cntBuf := uH + ucompScratchWords m' κ
    let locU := cntBuf + κ
    Assn.free eScrP (setupEdgeWords m' κ) =
      Assn.free eScrP (coloringScratchWords m' κ) *
      Assn.free uH (ucompScratchWords m' κ) *
      Assn.free cntBuf κ *
      Assn.free locU m' *
      Assn.free (locU + m') m' *
      Assn.free (locU + 2 * m') m' *
      Assn.free (locU + 3 * m') m' := by
  intro uH cntBuf locU
  dsimp only [setupEdgeWords, ds9TotalWords, uH, cntBuf, locU]
  have h1 : coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 4 * m' =
      coloringScratchWords m' κ + (ucompScratchWords m' κ + (κ + (m' + (m' + (m' + m'))))) := by
    omega
  rw [h1]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]
  have ha1 : eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + m' + m' =
      eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' := by omega
  have ha2 : eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' + m' =
      eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 3 * m' := by omega
  rw [ha1, ha2]

theorem list_merge_four {m' : ℕ} (locU : ℕ) (a b c d : List ℕ) (ha : a.length = m')
    (hb : b.length = m') (hc : c.length = m') :
    Assn.list locU a * Assn.list (locU + m') b *
      Assn.list (locU + 2 * m') c * Assn.list (locU + 3 * m') d =
      Assn.list locU (a ++ b ++ c ++ d) := by
  rw [Assn.list_append, Assn.list_append, Assn.list_append]
  simp only [List.length_append, ha, hb, hc]
  have h1 : locU + (m' + m') = locU + 2 * m' := by omega
  have h2 : locU + (m' + m' + m') = locU + 3 * m' := by omega
  rw [h1, h2]

theorem free_split_ds9 (eScrP m' κ : ℕ) :
    Assn.free eScrP (ds9TotalWords m' κ) =
      Assn.free eScrP (coloringScratchWords m' κ) *
      Assn.free (eScrP + coloringScratchWords m' κ) (ucompScratchWords m' κ) := by
  unfold ds9TotalWords
  exact Assn.free_add' eScrP (coloringScratchWords m' κ) (ucompScratchWords m' κ)

/-! ### 2. `extendSetup`: build `ColoringDS` and `UCompDS` from `ExtendToInput` -/

/-- Initialize `ColoringDS` and empty `UCompDS` from `(eP, sP, cP)` using the shared open
dictionary handle `dictH` in `O(m')` oracle time, re-zeroing the temporary local edge arrays before
returning. Shared verbatim between simple and multigraph `Extend-To`. -/
wram_def extendSetup (fCopyIn fColHdr fUHdr fDs9Init fArrZero : ℕ)
    (eP, n, m, sP, m', κ, modeNat, cP, vScrP, eScrP, dictH) {
  cH := eScrP
  uH := cH + 22 * m' + 4 * κ + 26
  cntBuf := uH + 28 * m' + κ + 21
  locU := cntBuf + κ
  locV := locU + m'
  locSub := locV + m'
  locCol := locSub + m'
  degArr := vScrP
  addrMiss := vScrP + n
  addrCbar := addrMiss + n
  dummy := fCopyIn(eP, sP, m', cP, locU, locV, locSub, locCol)
  dummy := fColHdr(cH, n, m', κ, modeNat, degArr, addrMiss, dictH)
  dummy := fUHdr(uH, m', κ, addrCbar, dictH)
  dummy := fDs9Init(cH, uH, locU, locV, locSub, locCol, cntBuf)
  dummy := fArrZero(locU, 4 * m')
  return 0
}

/-- Specification of `extendSetup` indexed by `(⟨x, hsub⟩, κ, mode, K)`. -/
def extendSetupOSpec (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) ×
      ℕ × PaletteMode × ℕ) where
  pre := fun (⟨x, ⟨hsub⟩⟩, κ, mode, K) args ds =>
    let H := x.graph
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, mode.toNat, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        x.col.length = x.es.length ∧
        3 ≤ x.sub.length ∧
        1 ≤ κ ∧
        κ ≤ 2 * x.sub.length ∧
        H.IsPartialColoring κ (colOfList x.es.length x.col) ∧
        (mode = .simple → ∀ v < x.n, (localSubGraph x hsub).deg v + 1 ≤ κ) ∧
        4 * x.n + 2 < 2 ^ w ∧
        72 * x.sub.length + 200 < 2 ^ w ∧
        2 * x.es.length + 1 < 2 ^ w ∧
        vScrP + 3 * x.n ≤ 2 ^ w ∧
        eScrP + setupEdgeWords x.sub.length κ ≤ 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.free vScrP (3 * x.n) *
      Assn.free eScrP (setupEdgeWords x.sub.length κ)
  post := fun (⟨x, ⟨hsub⟩⟩, κ, mode, K) args _ v ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      let cCfg := extendColCfg x.n x.sub.length κ mode vScrP eScrP dictH K
      let uCfg := extendUCfg x.n x.sub.length κ vScrP eScrP dictH K
      let G := localSubGraph x hsub
      let χ := localCol x hsub x.col
      let uH := eScrP + coloringScratchWords x.sub.length κ
      let cntBuf := uH + ucompScratchWords x.sub.length κ
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, mode.toNat, cP, vScrP, eScrP, dictH] ∧
        v = 0 ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      coloringDS w eScrP cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds' *
      Assn.free cntBuf (κ + 4 * x.sub.length)

theorem extendSetup_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIn fColHdr fUHdr fDs9Init fArrZero : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendSetup fCopyIn fColHdr fUHdr fDs9Init fArrZero))
    (isPriv : ℕ → Bool)
    (hCopyIn : OMeets (rdictOracle w dp isPriv) w p fCopyIn
      (((extendCopyInSpec w).withCost fun x _ => 80 * x.sub.length + 30).toOSpec DictState))
    (hColHdr : OMeets (rdictOracle w dp isPriv) w p fColHdr
      (((extendWriteColHdrSpec w).withCost fun _ _ => 320).toOSpec DictState))
    (hUHdr : OMeets (rdictOracle w dp isPriv) w p fUHdr
      (((extendWriteUHdrSpec w).withCost fun _ _ => 280).toOSpec DictState))
    (hDs9Init : OMeets (rdictOracle w dp isPriv) w p fDs9Init
      ((ds9InitSpec w).withCost fun x _ => 2750 * x.1.m + 190 * x.1.κ + 900))
    (hArrZero : OMeets (rdictOracle w dp isPriv) w p fArrZero
      ((arrZeroSpec.withCost fun xs _ => 18 * xs.length + 14).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendSetupOSpec w).withCost fun x _ => 3600 * x.1.1.sub.length + 2200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, κ, mode, K⟩ with
    hclean hcapK hnd hcol hm'3 hκ1 hκ2m hproper hsimpCap h4n h72m h2m hvScr_fit heScr_fit
  sep_words
  set m' := x.sub.length
  set cCfg := extendColCfg x.n m' κ mode vScrP eScrP dictH K
  set uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  set G := localSubGraph x hsub
  set χ := localCol x hsub x.col
  have huH_eq : eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ := by
    unfold coloringScratchWords; omega
  have hcnt_eq : eScrP + coloringScratchWords m' κ + 28 * m' + κ + 21 =
      eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ := by
    unfold ucompScratchWords; omega
  have hfit_c : eScrP + coloringScratchWords m' κ ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords at heScr_fit; omega
  have hfit_u : eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords at heScr_fit; omega
  have heScr_exp : eScrP + 54 * m' + 6 * κ + 47 ≤ 2 ^ w := by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords at heScr_fit
    omega
  have hvScr_exp : vScrP + 3 * x.n ≤ 2 ^ w := hvScr_fit
  have hcol_sub : ColoringWordOk w cCfg := {
    key_lt := h4n,
    m_lt := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch]; wr_omega,
    κ_lt := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch]; wr_omega,
    one_lt := by wr_omega,
    pool_pos := by simp [cCfg, extendColCfg, ColoringCfg.ofScratch] }
  have hu_sub : UCompWordOk w cCfg uCfg := {
    key_lt := h4n, rec_lt := by simp [uCfg, extendUCfg, UCompCfg.ofScratch]; wr_omega,
    κ_lt := by simp [uCfg, extendUCfg, UCompCfg.ofScratch]; wr_omega,
    pool_pos := by simp [uCfg, extendUCfg, UCompCfg.ofScratch] }
  have hG_proper : G.IsPartialColoring κ χ := localSubGraph_isPartialColoring hnd hsub hproper
  have hcap_le : ∀ u ∈ activeVerts G cCfg.n, cCfg.mode.cap cCfg.κ (G.deg u) ≤ cCfg.κ := by
    intro u hu
    have hu_lt : u < x.n := (mem_activeVerts.mp hu).1
    cases mode with
    | simple =>
      simp only [cCfg, extendColCfg, ColoringCfg.ofScratch, PaletteMode.cap]
      exact hsimpCap rfl u hu_lt
    | multi =>
      simp only [cCfg, extendColCfg, ColoringCfg.ofScratch, PaletteMode.cap]
      exact Nat.min_le_right _ _
  have hends_ok : ∀ e < m',
      (List.range m').getD e 0 < (locUList x).length ∧
      (locUList x).getD ((List.range m').getD e 0) 0 < x.n ∧
      (locVList x).getD ((List.range m').getD e 0) 0 < x.n ∧
      G.ends e = s((locUList x).getD ((List.range m').getD e 0) 0,
                   (locVList x).getD ((List.range m').getD e 0) 0) ∧
      (locColList x).getD e 0 = (χ e).getD 0 := by
    intro e he
    have hr : (List.range m').getD e 0 = e := by
      rw [List.getD_eq_getElem _ _ (by simp [he]), List.getElem_range]
    rw [hr]
    refine ⟨by rw [locUList_length]; exact he, ?_, ?_, ?_, locColList_getD he⟩
    · rw [locUList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [locVList_getD (hsub := hsub) he]; exact Fin.isLt _
    · rw [localSubGraph_ends he, locUList_getD (hsub := hsub) he, locVList_getD (hsub := hsub) he]
  have hsplit_col_cfg :
      Assn.free eScrP (coloringScratchWords m' κ) =
      Assn.free eScrP 16 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.activeArr (2 * cCfg.m) * Assn.free cCfg.phiArr cCfg.m *
      Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
      Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).missH 5 *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).touchedMiss (2 * m') *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).poolMiss (12 * m') :=
    free_split_coloring eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K
  have hsplit_u_cfg :
      Assn.free (eScrP + coloringScratchWords m' κ) (ucompScratchWords m' κ) =
      Assn.free (eScrP + coloringScratchWords m' κ) 13 *
      Assn.free uCfg.compRec (8 * uCfg.m) *
      Assn.free uCfg.freeId uCfg.m *
      Assn.free uCfg.edgeOwner uCfg.m *
      Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
      Assn.free uCfg.ueHead (uCfg.κ + 1) *
      Assn.free uCfg.uePrev uCfg.m *
      Assn.free uCfg.ueNext uCfg.m *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarH 5 *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).touchedCbar (2 * m') *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).poolCbar (12 * m') :=
    free_split_ucomp (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K
  sep_apply free_split_vert3 vScrP x.n
  sep_apply free_split_setupEdge eScrP m' κ
  sep_apply hsplit_col_cfg
  sep_apply hsplit_u_cfg
  -- Step through the address arithmetic
  sep_step
  sep_step; rw [show eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ from huH_eq] at huH; subst huH
  sep_step; rw [show eScrP + coloringScratchWords m' κ + 28 * m' + κ + 21 =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ from hcnt_eq] at hcntBuf; subst hcntBuf
  sep_step; subst hlocU
  sep_step; subst hlocV
  sep_step; rw [show eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + m' + m' =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' by omega] at hlocSub; subst hlocSub
  sep_step; rw [show eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 2 * m' + m' =
    eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ + 3 * m' by omega] at hlocCol; subst hlocCol
  sep_step
  sep_step; subst haddrMiss
  sep_step; rw [show vScrP + x.n + x.n = vScrP + 2 * x.n by omega] at haddrCbar; subst haddrCbar
  -- Call 1: `extendCopyIn`
  sep_step from x
  have hfree_vert_cfg :
      Assn.free vScrP x.n * Assn.free (vScrP + x.n) x.n * Assn.free (vScrP + 2 * x.n) x.n =
      Assn.free cCfg.degArr cCfg.n *
      Assn.free (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).addrMiss x.n *
      Assn.free (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).addrCbar x.n := rfl
  sep_apply hfree_vert_cfg
  -- Call 2: `extendWriteColHdr`
  sep_step from (x.n, m', κ, mode, vScrP, vScrP + x.n, dictH, K)
  -- Call 3: `extendWriteUHdr`
  sep_step from (x.n, m', κ, vScrP + 2 * x.n, dictH, K)
  -- Re-fold `ofScratch` atoms to `cCfg`/`uCfg` for `ds9Init`
  have hfold_ds9 :
      Assn.list eScrP ((ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).header 0) *
      vsets (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).missH
        (ColoringCfg.ofScratch eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).missVSetCfg VSetState.empty *
      Assn.list (eScrP + coloringScratchWords m' κ)
        ((UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).header 0 0) *
      vsets (UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarH
        ((UCompCfg.ofScratch (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).cbarVSetCfg x.n)
        VSetState.empty *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) κ =
      Assn.list eScrP (cCfg.header 0) *
      vsets cCfg.missH cCfg.missVSetCfg VSetState.empty *
      Assn.list (eScrP + coloringScratchWords m' κ) (uCfg.header 0 0) *
      vsets uCfg.cbarH (uCfg.cbarVSetCfg cCfg.n) VSetState.empty *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) cCfg.κ := rfl
  sep_apply hfold_ds9
  -- Call 4: `ds9Init` (7 args, using the already-open shared dictionary)
  have hsub_len_c : (List.range m').length = cCfg.m := List.length_range
  have huv_len_c : (locUList x).length = (locVList x).length := by simp [locUList_length, locVList_length]
  have hcol_len_c : (locColList x).length = cCfg.m := locColList_length x
  have h1m_c : 1 ≤ cCfg.m := by change 1 ≤ m'; omega
  have h1κ_c : 1 ≤ cCfg.κ := hκ1
  have hready_ds : dictReadyState cCfg.mode cCfg.dictH cCfg.dictK ds :=
    dictReadyState_of_clean hclean
  have hfit_ds : DictColorsFit cCfg.mode cCfg.κ ds :=
    dictColorsFit_of_clean hclean
  have hkfit_ds : DictKeysFit cCfg.mode cCfg.n ds :=
    dictKeysFit_of_clean hclean
  have hcapK_c : 16 * cCfg.m ≤ cCfg.dictK := hcapK
  sep_step from (cCfg, uCfg, G, χ, locUList x, locVList x, List.range m', locColList x) with _ hpresPhi
  -- Merge the 4 temporary local arrays and zero them in one `arrZero` call
  sep_apply list_merge_four (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ)
    (locUList x) (locVList x) (List.range m') (locColList x)
    (locUList_length x) (locVList_length x) List.length_range
  have h4len : (locUList x ++ locVList x ++ List.range m' ++ locColList x).length = 4 * m' := by
    simp [locUList_length, locVList_length, locColList_length]; omega
  sep_step from (locUList x ++ locVList x ++ List.range m' ++ locColList x)
  rw [h4len]
  have hmerge_free :
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) cCfg.κ *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ + κ) (4 * m') =
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) (κ + 4 * m') :=
    (Assn.free_add' _ κ (4 * m')).symm
  sep_apply hmerge_free
  have htag2' : Tag2EmptyIfMulti mode ds_1 :=
    tag2EmptyIfMulti_of_preservesNonPhi (tag2EmptyIfMulti_of_clean hclean) hpresPhi
  sep_step
  have hcm : cCfg.m = m' := rfl
  have hcκ : cCfg.κ = κ := rfl
  wr_omega

/-! ### 3. `extendTeardown`: copy coloring back and clear `DS9` in `O(m')` oracle time -/

/-- Copy updated local colors from `ColoringDS` back into `cP` along `sP` and tear down `DS9`
(deleting tags `0` and `1` while keeping the shared dictionary open with `dictCleanInv dictH K`,
and zeroing every scratch array) in `O(m')` time. Shared verbatim between simple and multigraph
`Extend-To`. -/
wram_def extendTeardown (fCopyOut fDs9Clear : ℕ) (sP, m', κ, cP, eScrP) {
  cH := eScrP
  uH := cH + 22 * m' + 4 * κ + 26
  dummy := fCopyOut(cH, sP, m', cP)
  dummy := fDs9Clear(cH, uH)
  return 0
}

/-- Specification of `extendTeardown`. -/
def extendTeardownOSpec (w : ℕ) :
    OSpec DictState ((Σ x : ExtendToInput, PLift (∀ e ∈ x.sub, e < x.es.length)) ×
      ℕ × PaletteMode × ℕ × ℕ × (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (⟨x, ⟨hsub⟩⟩, κ, mode, dictH, K, χ', U, idMap, vScrP, eScrP) args ds =>
    let cCfg := extendColCfg x.n x.sub.length κ mode vScrP eScrP dictH K
    let uCfg := extendUCfg x.n x.sub.length κ vScrP eScrP dictH K
    let uH := eScrP + coloringScratchWords x.sub.length κ
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, κ, cP, eScrP] ∧
        x.col.length = x.es.length ∧
        3 ≤ x.sub.length ∧
        1 ≤ κ ∧
        κ ≤ 2 * x.sub.length ∧
        Tag2EmptyIfMulti mode ds ∧
        eScrP + ds9TotalWords x.sub.length κ ≤ 2 ^ w ∧
        72 * x.sub.length + 200 < 2 ^ w⌝ *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      coloringDS w eScrP cCfg (localSubGraph x hsub) χ' ds *
      uCompDS w uH cCfg uCfg (localSubGraph x hsub) χ' U idMap ds
  post := fun (⟨x, _⟩, κ, _, dictH, K, χ', _, _, vScrP, eScrP) args _ v ds' =>
    ⨆ (sP : ℕ) (cP : ℕ),
      ⌜args = [sP, x.sub.length, κ, cP, eScrP] ∧ v = 0 ∧ dictCleanInv dictH K ds'⌝ *
      Assn.list sP x.sub *
      Assn.list cP (writeBackPrefix x.sub χ' x.col x.sub.length) *
      Assn.free vScrP (3 * x.n) *
      Assn.free eScrP (ds9TotalWords x.sub.length κ)

theorem extendTeardown_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fDs9Clear : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendTeardown fCopyOut fDs9Clear))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((extendCopyOutSpec w).withCost fun x _ => 70 * x.1.m + 30).toOSpec DictState))
    (hDs9Clear : OMeets (rdictOracle w dp isPriv) w p fDs9Clear
      ((ds9ClearSpec w).withCost fun x _ => 1860 * x.1.m + 130 * x.1.κ + 1630)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendTeardownOSpec w).withCost fun x _ => 2300 * x.1.1.sub.length + 2000) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨⟨x, ⟨hsub⟩⟩, κ, mode, dictH, K, χ', U, idMap, vScrP, eScrP⟩ with
    hcol hm'3 hκ1 hκ2m htag2 hfit h72m
  sep_words
  set m' := x.sub.length
  set cCfg := extendColCfg x.n m' κ mode vScrP eScrP dictH K
  set uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  set G := localSubGraph x hsub
  have huH_eq : eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ := by
    unfold coloringScratchWords; omega
  have hfit_c : eScrP + coloringScratchWords m' κ ≤ 2 ^ w := by
    unfold ds9TotalWords at hfit; omega
  have hfit_exp : eScrP + 50 * m' + 5 * κ + 47 ≤ 2 ^ w := by
    unfold ds9TotalWords coloringScratchWords ucompScratchWords at hfit; omega
  have hsub_col : ∀ e ∈ x.sub, e < x.col.length := fun e he => hcol.symm ▸ hsub e he
  sep_step
  sep_step; rw [show eScrP + 22 * m' + 4 * κ + 26 = eScrP + coloringScratchWords m' κ from huH_eq] at huH; subst huH
  sep_step from (cCfg, G, χ', ds, x.sub, x.col)
  sep_step from (cCfg, uCfg, G, χ', U, idMap) with hreadyClear hcleanSimple hpresClear
  have hclean' : dictCleanInv dictH K ds_1 := by
    cases mode with
    | simple => exact hcleanSimple rfl htag2.2.1 htag2.2.2
    | multi =>
      exact dictCleanState_of_dictReadyState_multi hreadyClear
        (fun k hk => (hpresClear k (by omega) (by omega)).trans (htag2.1 rfl k hk))
        ((hpresClear keyDictColors (by decide) (by decide)).trans htag2.2.1)
        ((hpresClear keyDictKeys (by decide) (by decide)).trans htag2.2.2)
  have hmerge_col :
      Assn.free eScrP 16 *
      Assn.free cCfg.uArr cCfg.m * Assn.free cCfg.vArr cCfg.m *
      Assn.free cCfg.activeArr (2 * cCfg.m) * Assn.free cCfg.phiArr cCfg.m *
      Assn.free cCfg.ccHead (cCfg.κ + 1) * Assn.free cCfg.ccPrev cCfg.m * Assn.free cCfg.ccNext cCfg.m *
      Assn.free cCfg.ccBase (3 * cCfg.κ + cCfg.m + 4) *
      Assn.free cCfg.missH 5 * Assn.free cCfg.touchedMiss (2 * cCfg.m) * Assn.free cCfg.poolMiss (12 * cCfg.m) =
      Assn.free eScrP (coloringScratchWords m' κ) :=
    (free_split_coloring eScrP x.n m' κ mode vScrP (vScrP + x.n) dictH K).symm
  have hmerge_u :
      Assn.free (eScrP + coloringScratchWords m' κ) 13 *
      Assn.free uCfg.compRec (8 * uCfg.m) *
      Assn.free uCfg.freeId uCfg.m *
      Assn.free uCfg.edgeOwner uCfg.m *
      Assn.free uCfg.activeFans (2 * uCfg.m + 2) *
      Assn.free uCfg.ueHead (uCfg.κ + 1) *
      Assn.free uCfg.uePrev uCfg.m *
      Assn.free uCfg.ueNext uCfg.m *
      Assn.free uCfg.cbarH 5 *
      Assn.free uCfg.touchedCbar (2 * uCfg.m) *
      Assn.free uCfg.poolCbar (12 * uCfg.m) =
      Assn.free (eScrP + coloringScratchWords m' κ) (ucompScratchWords m' κ) :=
    (free_split_ucomp (eScrP + coloringScratchWords m' κ) m' κ (vScrP + 2 * x.n) dictH K).symm
  have hmerge_v :
      Assn.free cCfg.degArr cCfg.n * Assn.free cCfg.addrMiss cCfg.n * Assn.free uCfg.addrCbar cCfg.n =
      Assn.free vScrP (3 * x.n) := (free_split_vert3 vScrP x.n).symm
  have hmerge_ds9 := (free_split_ds9 eScrP m' κ).symm
  sep_apply hmerge_col
  sep_apply hmerge_u
  sep_apply hmerge_v
  sep_apply hmerge_ds9
  sep_step
  have hcm : cCfg.m = m' := rfl
  have hcκ : cCfg.κ = κ := rfl
  wr_omega

end Vizing.ExtendProg
