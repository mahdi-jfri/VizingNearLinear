module

public import Vizing.BatchProg.SetupHelpers
public import Vizing.DS9.ColoringInit
public import WordRAM.Syntax

/-!
# Shared `ColoringDS` setup and teardown procedures for batch Vizing extension

Composes `Vizing/BatchProg/SetupHelpers.lean` with `Vizing/DS9/ColoringInit.lean` (`colInit` and
`colClear`) under `rdictOracle w dp isPriv`, parameterized by `PaletteMode` so both
`vizingBatchProg` (simple graphs) and `multiVizingBatchProg` (multigraphs) reuse them verbatim:

* `batchSetup`: splits `Assn.free eScr (batchSetupScratchWords m κ)`, unpacks edges, initializes
  the `ColoringDS` header and `missSet`, and runs `colInit` against the already-open shared
  dictionary, in `1670 * m + 190 * κ + 1100` oracle steps.
* `batchTeardown`: writes `writeBackList m χ` into `cP`, calls `colClear` (removing all tag-0
  keys while preserving tags `1`, `2`, `3`), zeroes `locU`/`locV`/`locSub`, and reassembles
  `Assn.free degArr n * Assn.free addrMiss n * Assn.free eScr (batchSetupScratchWords m κ)`,
  in `990 * m + 100 * κ + 1050` oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9

namespace Vizing.BatchProg

/-! ### 1. `batchSetup`: build `ColoringDS` from flat edge/color lists -/

/-- Set up `ColoringDS` from the flat edge array `eP` and partial color array `cP` in
`O(m + κ + 1)` oracle steps, returning the header pointer `cH = eScr + 3 * m + κ`. -/
wram_def batchSetup (fCopyIn fWriteHdr fColInit : ℕ)
    (eP, n, m, κ, mode, cP, degArr, addrMiss, eScr, dictH) {
  r := fCopyIn(eP, m, eScr, eScr + m, eScr + 2 * m)
  cH := eScr + 3 * m + κ
  r := fWriteHdr(cH, n, m, κ, mode, degArr, addrMiss, dictH)
  r := fColInit(cH, eScr, eScr + m, eScr + 2 * m, cP, eScr + 3 * m)
  return cH
}

/-- Specification of `batchSetup`: builds `coloringDS` for `batchGraph x.es x.hloop` and
`batchCol m x.col` from `Assn.free eScr (batchSetupScratchWords m κ)`, preserving all non-tag-0
dictionary keys (`DictPreservesNonPhi ds ds'`). -/
def batchSetupSpec (w : ℕ) :
    OSpec DictState (BatchInput × ℕ × PaletteMode × ℕ) where
  pre := fun (x, κ, mode, K) args ds =>
    let m := x.es.length
    let G := batchGraph x.es x.hloop
    ⨆ (eP : ℕ) (cP : ℕ) (degArr : ℕ) (addrMiss : ℕ) (eScr : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, κ, mode.toNat, cP, degArr, addrMiss, eScr, dictH] ∧
        1 ≤ m ∧ 1 ≤ κ ∧
        x.col.length = m ∧
        (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring κ (colOfList m x.col) ∧
        (∀ u ∈ activeVerts G x.n, mode.cap κ (G.deg u) ≤ κ) ∧
        4 * x.n + 2 < 2 ^ w ∧
        2 * m + 1 < 2 ^ w ∧
        κ + 1 < 2 ^ w ∧
        26 < 2 ^ w ∧
        BatchDictCleanInv dictH K ds ∧
        16 * m ≤ K⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.free degArr x.n *
      Assn.free addrMiss x.n *
      Assn.free eScr (batchSetupScratchWords m κ)
  post := fun (x, κ, mode, K) args ds r ds' =>
    let m := x.es.length
    let G := batchGraph x.es x.hloop
    let χ := batchCol m x.col
    ⨆ (eP : ℕ) (cP : ℕ) (degArr : ℕ) (addrMiss : ℕ) (eScr : ℕ) (dictH : ℕ),
      let cH := eScr + 3 * m + κ
      let cfg := ColoringCfg.ofScratch cH x.n m κ mode degArr addrMiss dictH K
      ⌜args = [eP, x.n, m, κ, mode.toNat, cP, degArr, addrMiss, eScr, dictH] ∧
        r = cH ∧ DictPreservesNonPhi ds ds'⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list eScr (batchUList x.es) *
      Assn.list (eScr + m) (batchVList x.es) *
      Assn.list (eScr + 2 * m) (List.range m) *
      Assn.free (eScr + 3 * m) κ *
      coloringDS w cH cfg G χ ds'

private lemma free_split_colInit (base n m κ : ℕ) (mode : PaletteMode)
    (degArr addrMiss dictH dictK : ℕ) :
    let cfg := ColoringCfg.ofScratch base n m κ mode degArr addrMiss dictH dictK
    Assn.free base (coloringScratchWords m κ) * Assn.free degArr n =
      Assn.free base 16 *
      Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
      Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m) *
      Assn.free cfg.phiArr cfg.m *
      Assn.free cfg.ccHead (cfg.κ + 1) * Assn.free cfg.ccPrev cfg.m * Assn.free cfg.ccNext cfg.m *
      Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4) *
      Assn.free cfg.missH 5 * Assn.free cfg.touchedMiss (2 * m) * Assn.free cfg.poolMiss (12 * m) := by
  intro cfg
  rw [free_split_coloring base n m κ mode degArr addrMiss dictH dictK]
  dsimp only [cfg, ColoringCfg.ofScratch]
  ac_rfl

theorem batchSetup_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyIn fWriteHdr fColInit : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (batchSetup fCopyIn fWriteHdr fColInit))
    (isPriv : ℕ → Bool)
    (hCopyIn : OMeets (rdictOracle w dp isPriv) w p fCopyIn
      (((batchCopyInSpec w).withCost fun x _ => 70 * x.es.length + 30).toOSpec DictState))
    (hWriteHdr : OMeets (rdictOracle w dp isPriv) w p fWriteHdr
      (((batchWriteColHdrSpec w).withCost fun _ _ => 320).toOSpec DictState))
    (hColInit : OMeets (rdictOracle w dp isPriv) w p fColInit
      ((colInitSpec w).withCost fun x _ => 1600 * x.1.m + 190 * x.1.κ + 660)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((batchSetupSpec w).withCost fun (x, κ, _, _) _ => 1670 * x.es.length + 190 * κ + 1100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨x, κ, mode, K⟩ with hm1 hκ1 hcolLen hpartF hcap h4n h2m hκ1w h26 hclean hK
  sep_words
  set m := x.es.length with hm_def
  set G := batchGraph x.es x.hloop with hG_def
  set χ := batchCol m x.col with hχ_def
  sep_apply (show Assn.free eScr (batchSetupScratchWords m κ) =
      Assn.list eScr (List.replicate (batchSetupScratchWords m κ) 0) from rfl)
  sep_words
  have hspan_tot : eScr + batchSetupScratchWords m κ ≤ 2 ^ w := by
    have hpos : 0 < batchSetupScratchWords m κ := by unfold batchSetupScratchWords; omega
    have hne : List.replicate (batchSetupScratchWords m κ) 0 ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hle : List.replicate (batchSetupScratchWords m κ) 0 ≠ [] →
        eScr + (List.replicate (batchSetupScratchWords m κ) 0).length ≤ 2 ^ w := by assumption
    simpa [List.length_replicate] using hle hne
  sep_apply (show Assn.list eScr (List.replicate (batchSetupScratchWords m κ) 0) =
      Assn.free eScr (batchSetupScratchWords m κ) from rfl)
  have hpartN : G.IsPartialColoring κ χ := batchGraph_isPartialColoring_of_fin hpartF
  -- Split `eScr` into `locU`, `locV`, `locSub`, `cntBuf`, and `ColoringDS` scratch.
  have hlt1 : eScr + m < 2 ^ w := by unfold batchSetupScratchWords at hspan_tot; wr_omega
  have hlt2 : eScr + 2 * m < 2 ^ w := by unfold batchSetupScratchWords at hspan_tot; wr_omega
  have hlt3 : eScr + 3 * m < 2 ^ w := by unfold batchSetupScratchWords at hspan_tot; wr_omega
  have hlt4 : eScr + 3 * m + κ < 2 ^ w := by unfold batchSetupScratchWords at hspan_tot; wr_omega
  sep_apply free_split_batchSetup eScr m κ
  sep_apply free_split_colInit (eScr + 3 * m + κ) x.n m κ mode degArr addrMiss dictH K
  -- Step 1: `batchCopyIn`.
  sep_step from x
  -- Step 2: `cH := eScr + 3 * m + κ`, then `batchWriteColHdr`.
  sep_step; subst hcH
  have hcH_span : eScr + 3 * m + κ + coloringScratchWords m κ ≤ 2 ^ w := by
    unfold batchSetupScratchWords at hspan_tot
    unfold coloringScratchWords
    wr_omega
  sep_step from (x.n, m, κ, mode, K)
  -- Step 3: `colInit`.
  let cfg := ColoringCfg.ofScratch (eScr + 3 * m + κ) x.n m κ mode degArr addrMiss dictH K
  have hW : ColoringWordOk w cfg := by
    refine ⟨h4n, by dsimp [cfg, ColoringCfg.ofScratch]; wr_omega, hκ1w, by wr_omega, ?_⟩
    dsimp [cfg, ColoringCfg.ofScratch]; wr_omega
  have hends_init : ∀ e < cfg.m,
      (List.range m).getD e 0 < (batchUList x.es).length ∧
      (batchUList x.es).getD ((List.range m).getD e 0) 0 < cfg.n ∧
      (batchVList x.es).getD ((List.range m).getD e 0) 0 < cfg.n ∧
      G.ends e = s((batchUList x.es).getD ((List.range m).getD e 0) 0,
                   (batchVList x.es).getD ((List.range m).getD e 0) 0) ∧
      x.col.getD e 0 = (χ e).getD 0 := by
    intro e he
    have he' : e < x.es.length := he
    have hrg : (List.range m).getD e 0 = e := by
      rw [List.getD_eq_getElem _ _ (by simp [hm_def, he']), List.getElem_range]
    rw [hrg, batchUList_getD x.es he', batchVList_getD x.es he', batchGraph_ends x.es x.hloop he',
      batchCol_getD he']
    exact ⟨by simp [he'], (x.es[e]'he').1.isLt, (x.es[e]'he').2.isLt, rfl, rfl⟩
  have hm1_cfg : 1 ≤ cfg.m := hm1
  have hκ1_cfg : 1 ≤ cfg.κ := hκ1
  have hE_cfg : G.edges = Finset.range cfg.m := rfl
  have hpart_cfg : G.IsPartialColoring cfg.κ χ := hpartN
  have hcap_cfg : ∀ u ∈ activeVerts G cfg.n, cfg.mode.cap cfg.κ (G.deg u) ≤ cfg.κ := hcap
  have hcapK : 16 * cfg.m ≤ cfg.dictK := hK
  have hready : colReadyState cfg.mode cfg.dictH cfg.dictK ds :=
    ⟨hclean.open_eq, hclean.cap_eq, fun k hk => hclean.caller_empty k (by omega),
      fun _ k hk => hclean.caller_empty k (by omega)⟩
  have hfit : DictColorsFit cfg.mode cfg.κ ds := dictColorsFit_of_none hclean.colors_none
  have hkfit : DictKeysFit cfg.mode cfg.n ds := dictKeysFit_of_none hclean.keys_none
  have hcol_cfg : x.col.length = cfg.m := hcolLen
  have hrg_cfg : (List.range m).length = cfg.m := List.length_range
  have hcnt_eq : Assn.free (eScr + 3 * m) κ = Assn.free (eScr + 3 * m) cfg.κ := rfl
  sep_apply hcnt_eq
  sep_step from (cfg, G, χ, batchUList x.es, batchVList x.es, List.range m, x.col) with hpres
  have hcnt_back : Assn.free (eScr + 3 * m) cfg.κ = Assn.free (eScr + 3 * m) κ := rfl
  sep_apply hcnt_back
  dsimp only [cfg]
  sep_run
  dsimp only [ColoringCfg.ofScratch]; wr_omega

/-! ### 2. `batchTeardown`: write back colors, clear `ColoringDS`, and zero input buffers -/

/-- Write colors from `ColoringDS` back to `cP`, clear `ColoringDS` (deleting all tag-0 keys),
and zero `locU`, `locV`, `locSub` back to `Assn.free`, in `O(m + κ + 1)` oracle steps. -/
wram_def batchTeardown (fWriteBack fColClear fZeroIn : ℕ) (cH, m, cP, eScr) {
  r := fWriteBack(cH, m, cP)
  r := fColClear(cH)
  r := fZeroIn(eScr, eScr + m, eScr + 2 * m, m)
  return 0
}

/-- Specification of `batchTeardown`: updates `cP` to `writeBackList m χ`, removes all tag-0
dictionary keys while preserving tags `1`, `2`, `3`, and restores `degArr`, `addrMiss`, and
`eScr` (`batchSetupScratchWords m κ` words) completely zeroed (`Assn.free`). -/
def batchTeardownSpec (w : ℕ) :
    OSpec DictState (ℕ × ℕ × ℕ × PaletteMode × ℕ × ℕ × ℕ × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (n, m, κ, mode, degArr, addrMiss, dictK, G, χ, col, uL, vL, sL) args ds =>
    ⨆ (cP : ℕ) (eScr : ℕ) (dictH : ℕ),
      let cH := eScr + 3 * m + κ
      let cfg := ColoringCfg.ofScratch cH n m κ mode degArr addrMiss dictH dictK
      ⌜args = [cH, m, cP, eScr] ∧
        col.length = m ∧ uL.length = m ∧ vL.length = m ∧ sL.length = m ∧
        eScr + 2 * m < 2 ^ w⌝ *
      Assn.list cP col *
      Assn.list eScr uL *
      Assn.list (eScr + m) vL *
      Assn.list (eScr + 2 * m) sL *
      Assn.free (eScr + 3 * m) κ *
      coloringDS w cH cfg G χ ds
  post := fun (n, m, κ, _mode, degArr, addrMiss, _dictK, _G, χ, _col, _uL, _vL, _sL) args ds r ds' =>
    ⨆ (cP : ℕ) (eScr : ℕ) (_dictH : ℕ),
      let cH := eScr + 3 * m + κ
      ⌜args = [cH, m, cP, eScr] ∧ r = 0 ∧
        DictPreservesNonPhi ds ds' ∧ (∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds' k = none)⌝ *
      Assn.list cP (writeBackList m χ) *
      Assn.free degArr n *
      Assn.free addrMiss n *
      Assn.free eScr (batchSetupScratchWords m κ)

private lemma free_reassemble_colClear (base n m κ : ℕ) (mode : PaletteMode)
    (degArr addrMiss dictH dictK : ℕ) :
    let cfg := ColoringCfg.ofScratch base n m κ mode degArr addrMiss dictH dictK
    Assn.free base 16 *
    Assn.free cfg.uArr cfg.m * Assn.free cfg.vArr cfg.m *
    Assn.free cfg.degArr cfg.n * Assn.free cfg.activeArr (2 * cfg.m) *
    Assn.free cfg.phiArr cfg.m *
    Assn.free cfg.ccHead (cfg.κ + 1) * Assn.free cfg.ccPrev cfg.m * Assn.free cfg.ccNext cfg.m *
    Assn.free cfg.ccBase (3 * cfg.κ + cfg.m + 4) *
    Assn.free cfg.missH 5 * Assn.free cfg.addrMiss cfg.n *
    Assn.free cfg.touchedMiss (2 * cfg.m) * Assn.free cfg.poolMiss (12 * cfg.m) =
    Assn.free degArr n * Assn.free addrMiss n * Assn.free base (coloringScratchWords m κ) := by
  intro cfg
  rw [free_split_coloring base n m κ mode degArr addrMiss dictH dictK]
  dsimp only [cfg, ColoringCfg.ofScratch]
  ac_rfl

theorem batchTeardown_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fWriteBack fColClear fZeroIn : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (batchTeardown fWriteBack fColClear fZeroIn))
    (isPriv : ℕ → Bool)
    (hWriteBack : OMeets (rdictOracle w dp isPriv) w p fWriteBack
      (((batchWriteBackSpec w).withCost fun x _ => 65 * x.1.m + 30).toOSpec DictState))
    (hColClear : OMeets (rdictOracle w dp isPriv) w p fColClear
      ((colClearSpec w).withCost fun x _ => 865 * x.1.m + 100 * x.1.κ + 870))
    (hZeroIn : OMeets (rdictOracle w dp isPriv) w p fZeroIn
      ((batchZeroInSpec.withCost fun x _ => 60 * x.1.length + 75).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((batchTeardownSpec w).withCost fun (_, m, κ, _, _, _, _, _, _, _, _, _, _) _ =>
        990 * m + 100 * κ + 1050) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨n, m, κ, mode, degArr, addrMiss, dictK, G, χ, col, uL, vL, sL⟩ with hcolLen huL hvL hsL he2m
  sep_words
  let cfg := ColoringCfg.ofScratch (eScr + 3 * m + κ) n m κ mode degArr addrMiss dictH dictK
  -- Step 1: `batchWriteBack`.
  have hcol_cfg : col.length = cfg.m := hcolLen
  sep_step from (cfg, G, χ, ds, col)
  -- Step 2: `colClear`.
  sep_step from (cfg, G, χ) with hpres hready
  have hclr0 : ∀ k : ℕ × ℕ, k.1 % 4 = 0 → ds_1 k = none := hready.2.2.1
  -- Step 3: `batchZeroIn`.
  sep_step from (uL, vL, sL)
  -- Reassemble `Assn.free eScr (batchSetupScratchWords m κ)` from `colClear` and `batchZeroIn`.
  rw [huL]
  sep_apply free_reassemble_colClear (eScr + 3 * m + κ) n m κ mode degArr addrMiss dictH dictK
  sep_apply (free_split_batchSetup eScr m κ).symm
  sep_step
  dsimp only [cfg, ColoringCfg.ofScratch]
  sep_exists cP, eScr, dictH

end Vizing.BatchProg
