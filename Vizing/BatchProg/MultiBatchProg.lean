module

public import Vizing.BatchProg.SetupTeardown
public import Vizing.FanProg.MultiVizingProg
public import WordRAM.Syntax

/-!
# Multigraph batch Vizing-chain extension (`multiVizingBatchProg`, Lemma A.3 and Vizing chains in multigraphs, `vizing-for-multi.tex:41-50`)

Implements and verifies the single-session multigraph batch Vizing-chain program
(`vizing-for-multi.tex`, `small-delta.tex:109-123`), reusing
the shared `batchSetup` and `batchTeardown` procedures (`Vizing/BatchProg/SetupTeardown.lean`)
with `PaletteMode.multi` and `κ = Δ + μ`:

* `multiVizingBatchLoop`: scans edges `e = 0 .. m - 1` on an initialized `.multi`-mode
  `ColoringDS`; for each uncolored edge (`colGet(cH, e) = 0`), invokes
  `Vizing.FanProg.multiVizingExtendEdgeProg` in `3000 * vCap + 600 * cCap + 3500 * min m n + 3500`
  oracle steps, charging every call to the strict drop
  `(G.uncolored χ').card + 1 ≤ (G.uncolored χ).card`.
* `multiVizingBatchProg (eP, n, m, Delta, mu, cP, vScr, eScr, dictH)`:
  1. Exits in `O(1)` if `m = 0`.
  2. Builds `.multi`-mode `ColoringDS` once via `batchSetup` against the already-open shared dictionary.
  3. Colors all `λ` uncolored edges via `multiVizingBatchLoop`.
  4. Writes the full `(Δ + μ)`-edge coloring back to `cP` and clears `ColoringDS` (deleting all
     tag-0 keys and returning all scratch arrays zeroed) via `batchTeardown`.
* `multiVizingBatchProg_omeets`: proves correctness, `BatchDictCleanInv dictH K`
  preservation, linear space (`3 * n` vertex scratch, `44 * m + 29` edge scratch), and
  deterministic oracle time at most `3400 * (m + 1) + λ * (4200 * (Δ + min m n + 1))` under
  `rdictOracle w dp isPriv` for every private region `isPriv`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.FanProg

namespace Vizing.BatchProg

/-! ### Constants for multigraph `multiVizingBatchProg` -/

/-- Number of reusable vertex-indexed scratch arrays for `multiVizingBatchProg`: `3 * n` words. -/
def multiBatchVertArrays : ℕ := 3

/-- Linear slope of edge-indexed scratch for `multiVizingBatchProg`: `44 * m + 29` words. -/
def multiBatchEdgeSlope : ℕ := 44

/-- Constant offset of edge-indexed scratch for `multiVizingBatchProg`: `44 * m + 29` words. -/
def multiBatchEdgeConst : ℕ := 29

/-- Additive dictionary capacity headroom required by `multiVizingBatchProg`: `16 * m + 0 ≤ K`. -/
def multiBatchDictCapConst : ℕ := 0

/-- One-time setup/scan/write-back/teardown constant `C_init` for `multiVizingBatchProg`. -/
def multiBatchCInit : ℕ := 3400

/-- Per-uncolored-edge multigraph Vizing-chain constant `C_edge` for `multiVizingBatchProg`. -/
def multiBatchCEdge : ℕ := 4200

/-- Word-size headroom bound for `multiVizingBatchProg`: `5 * n + 46 * m + 64 < 2 ^ w`. -/
def multiBatchWordBound (n m : ℕ) : ℕ := 5 * n + 46 * m + 64

/-- Explicit deterministic oracle step bound of `multiVizingBatchProg`:
`3400 * (m + 1) + lam * (4200 * (Δ + min m n + 1))`. -/
def multiBatchCost (n m Δ lam : ℕ) : ℕ :=
  multiBatchCInit * (m + 1) + lam * (multiBatchCEdge * (Δ + min m n + 1))

/-! ### 1. `multiVizingBatchLoop`: scan all `m` edges and extend each uncolored edge -/

/-- Scan edges `e = 0 .. m - 1` in `.multi`-mode `ColoringDS`; whenever edge `e` is uncolored
(`c == 0`), call `fMultiExtendEdge` (`multiVizingExtendEdgeProg`) to extend the coloring to `e`. -/
wram_def multiVizingBatchLoop (fColGet fMultiExtendEdge : ℕ)
    (cH, m, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf) {
  for e in 0 .. m {
    c := fColGet(cH, e)
    if c == 0 {
      r := fMultiExtendEdge(cH, e, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
                            seenVertex, seenColor, qCol, qPar, outBuf)
    }
  }
  return 0
}

/-- Specification of `multiVizingBatchLoop`: extends any partial coloring `χ₀` of a loopless
multigraph `G` in `.multi`-mode `ColoringDS` to a full coloring `χ'`, returning all nine scratch
buffers zeroed and preserving non-tag-0 dictionary entries. -/
def multiVizingBatchLoopSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ₀, mu, vCap, cCap, qCap) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
      ⌜args = [cH, cfg.m, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        cfg.mode = .multi ∧
        (∀ x y : ℕ, G.mult x y ≤ mu) ∧
        (∀ x < cfg.n, G.deg x + mu ≤ cfg.κ) ∧
        (∀ e ∈ G.edges, ∀ x ∈ G.ends e,
          G.deg x ≤ vCap ∧ G.deg x + mu ≤ cCap ∧ G.deg x ≤ qCap)⌝ *
      coloringDS w cH cfg G χ₀ ds *
      Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
      Assn.free cBuf cCap *
      Assn.free seenVertex cfg.n * Assn.free seenColor (cfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap * Assn.free outBuf 2
  post := fun (cfg, G, _χ₀, mu, vCap, cCap, qCap) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH, cfg.m, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
          seenVertex, seenColor, qCol, qPar, outBuf] ∧
        r = 0 ∧ G.IsFullColoring cfg.κ χ' ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G χ' ds' *
      Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
      Assn.free cBuf cCap *
      Assn.free seenVertex cfg.n * Assn.free seenColor (cfg.κ + 1) *
      Assn.free qCol qCap * Assn.free qPar qCap * Assn.free outBuf 2

theorem multiVizingBatchLoop_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fColGet fMultiExtendEdge : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingBatchLoop fColGet fMultiExtendEdge))
    (isPriv : ℕ → Bool)
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hExtend : OMeets (rdictOracle w dp isPriv) w p fMultiExtendEdge
      ((multiVizingExtendEdgeSpec w).withCost fun (cCfg, _, _, _, _, vCap, cCap, _) _ =>
        3000 * vCap + 600 * cCap + 3500 * min cCfg.m cCfg.n + 3500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingBatchLoopSpec w).withCost fun (cfg, G, χ₀, _, vCap, cCap, _) _ =>
        70 * cfg.m + (G.uncolored χ₀).card * (3000 * vCap + 600 * cCap + 3500 * min cfg.m cfg.n + 3540) + 30) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  unfold multiVizingExtendEdgeSpec multiVizingExtendEdgePreBody multiVizingExtendEdgePostWitness at hExtend
  sep_enter ⟨cfg, G, χ₀, mu, vCap, cCap, qCap⟩ with hmode hμ hdegκ hcaps
  sep_words
  have hproper0 : G.IsPartialColoring cfg.κ χ₀ := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  let eCost : ℕ := 3000 * vCap + 600 * cCap + 3500 * min cfg.m cfg.n + 3540
  sep_for (fun e (s : (ℕ → Option ℕ) × DictState × ℕ × ℕ) =>
    (⟨[cH, cfg.m, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
        seenVertex, seenColor, qCol, qPar, outBuf, e, s.2.2.1, s.2.2.2],
      s.2.1,
      e ≤ cfg.m ∧ G.IsPartialColoring cfg.κ s.1 ∧
        (∀ e' < e, s.1 e' ≠ none) ∧ DictPreservesNonPhi ds s.2.1,
      60 * (cfg.m - e) + (G.uncolored s.1).card * eCost + 15,
      [coloringDS w cH cfg G s.1 s.2.1,
       Assn.free vBuf vCap, Assn.free eBuf vCap, Assn.free pBuf vCap,
       Assn.free cBuf cCap,
       Assn.free seenVertex cfg.n, Assn.free seenColor (cfg.κ + 1),
       Assn.free qCol qCap, Assn.free qPar qCap, Assn.free outBuf 2]⟩ : OSInv DictState))
    with ⟨χc, dsc, c0, r0⟩
  · -- Loop body for edge `e < cfg.m`.
    have hpart_c : G.IsPartialColoring cfg.κ χc := hinv_1
    have hprev_c : ∀ e' < e, χc e' ≠ none := hinv_2
    have hpres_c : DictPreservesNonPhi ds dsc := hinv_3
    have heE : e ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
    sep_step from (cfg, G, χc, dsc) with hc_zero _
    sep_step
    · -- Branch `c == 0`: edge `e` is uncolored; call `multiVizingExtendEdgeProg`.
      have hnone : χc e = none := hc_zero.mp (hc.symm.trans hcond)
      have hcaps_e : ∀ x ∈ G.ends e, G.deg x ≤ vCap ∧ G.deg x + mu ≤ cCap ∧ G.deg x ≤ qCap :=
        hcaps e heE
      sep_step from (cfg, G, χc, e, mu, vCap, cCap, qCap)
      · have hcr_step : (G.uncolored (G.multiVizing cfg.κ χc F).1).card * eCost + eCost ≤
            (G.uncolored χc).card * eCost := by
          calc (G.uncolored (G.multiVizing cfg.κ χc F).1).card * eCost + eCost
              = ((G.uncolored (G.multiVizing cfg.κ χc F).1).card + 1) * eCost := by
                  rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (G.uncolored χc).card * eCost := Nat.mul_le_mul_right eCost h_5
        dsimp only [eCost] at hcr_step ⊢; wr_omega
      · exact h_4.1
      · intro e' he'
        by_cases heq : e' = e
        · rw [heq]; exact h_4.2.1 e (Finset.mem_singleton_self e)
        · exact h_4.2.2 e' (hE ▸ Finset.mem_range.mpr (by omega)) (hprev_c e' (by omega))
      · exact hpres_c.trans h_7
    · -- Branch `c ≠ 0`: edge `e` is already colored.
      have hne_none : χc e ≠ none := fun h => hcond (hc.trans (hc_zero.mpr h))
      have hprev' : ∀ e' < e + 1, χc e' ≠ none := by
        intro e' he'
        by_cases heq : e' = e
        · rw [heq]; exact hne_none
        · exact hprev_c e' (by omega)
      sep_step
  · -- Loop exit (`e = cfg.m`).
    have hfull : G.IsFullColoring cfg.κ χc :=
      ⟨hinv_1, fun e he => hinv_2 e (Finset.mem_range.mp (hE ▸ he))⟩
    sep_step
  · -- Loop entry credit check.
    dsimp only [eCost]; wr_omega

/-! ### 2. `multiVizingBatchProg`: end-to-end multigraph batch Vizing-chain procedure (Lemma A.3 and Vizing chains in multigraphs, `vizing-for-multi.tex:41-50`) -/

/-- **Multigraph batch Vizing-chain procedure (`multiVizingBatchProg`)**:
given `(eP, n, m, Delta, mu, cP, vScr, eScr, dictH)` with a proper partial `(Delta + mu)`-edge
coloring of a loopless multigraph in `cP`, initializes `.multi`-mode `ColoringDS` once, extends
every uncolored edge via `multiVizingExtendEdgeProg`, writes the full coloring back to `cP`, and
clears `ColoringDS` (restoring `BatchDictCleanInv dictH K` and returning all scratch zeroed). -/
wram_def multiVizingBatchProg (fSetup fMultiLoop fTeardown : ℕ)
    (eP, n, m, Delta, mu, cP, vScr, eScr, dictH) {
  if m == 0 {
    return 0
  }
  κ := Delta + mu
  cH := fSetup(eP, n, m, κ, 1, cP, vScr, vScr + n, eScr, dictH)
  bufBase := eScr + 25 * m + 5 * κ + 26
  r := fMultiLoop(cH, m, mu, Delta, κ,
                  bufBase, bufBase + Delta, bufBase + 2 * Delta, bufBase + 3 * Delta,
                  vScr + 2 * n, bufBase + 3 * Delta + κ,
                  bufBase + 3 * Delta + 2 * κ + 1, bufBase + 4 * Delta + 2 * κ + 1,
                  bufBase + 5 * Delta + 2 * κ + 1)
  r := fTeardown(cH, m, cP, eScr)
  return 0
}

/-- Separation-logic `OSpec` for `multiVizingBatchProg`: extends any partial `(Δ + μ)`-edge
coloring of a loopless multigraph to a full `(Δ + μ)`-edge coloring preserving the static
shared-dictionary invariant `BatchDictCleanInv dictH K`, returning `r = 0` and all scratch zeroed. -/
def multiVizingBatchOSpec (K w : ℕ) : OSpec DictState BatchInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        BatchDictCleanInv dictH K ds ∧
        16 * x.es.length ≤ K ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length x.col) ∧
        multiBatchWordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (multiBatchEdgeScratch x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        BatchDictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + μ) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (multiBatchEdgeScratch x.es.length) 0)

/-- **Main multigraph batch Vizing-chain theorem (`multiVizingBatchProg_omeets`)**:
extends any partial `(Δ + μ)`-edge coloring of a loopless multigraph with `λ` uncolored edges to
a full `(Δ + μ)`-edge coloring deterministically in at most
`3400 * (m + 1) + λ * (4200 * (Δ + min m n + 1))` oracle steps under `rdictOracle w dp isPriv`
for every private region `isPriv`, preserving `BatchDictCleanInv dictH K` and returning all
scratch arrays zeroed. -/
theorem multiVizingBatchProg_omeets {w K : ℕ} {dp : RDictProcs} {p : Program}
    {f fSetup fMultiLoop fTeardown : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingBatchProg fSetup fMultiLoop fTeardown))
    (isPriv : ℕ → Bool)
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((batchSetupSpec w).withCost fun (x, κ, _, _) _ => 1670 * x.es.length + 190 * κ + 1100))
    (hLoop : OMeets (rdictOracle w dp isPriv) w p fMultiLoop
      ((multiVizingBatchLoopSpec w).withCost fun (cfg, G, χ₀, _, vCap, cCap, _) _ =>
        70 * cfg.m + (G.uncolored χ₀).card * (3000 * vCap + 600 * cCap + 3500 * min cfg.m cfg.n + 3540) + 30))
    (hTeardown : OMeets (rdictOracle w dp isPriv) w p fTeardown
      ((batchTeardownSpec w).withCost fun (_, m, κ, _, _, _, _, _, _, _, _, _, _) _ =>
        990 * m + 100 * κ + 1050)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingBatchOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        multiBatchCost x.n x.es.length G.maxDeg
          (G.uncolored (colOfList x.es.length x.col)).card) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hK hcolLen hpartF hwb
  sep_words
  set m := x.es.length with hm_def
  set Gf := EdgeGraph.ofEdgeList x.es x.hloop with hGf_def
  set Δ := Gf.maxDeg with hΔ_def
  set μ := Gf.maxMult with hμ_def
  have hwb' : 5 * x.n + 46 * m + 64 < 2 ^ w := hwb
  have h1w : 1 < 2 ^ w := by wr_omega
  sep_step
  · -- Branch `m == 0`: graph has no edges; coloring is already full.
    have hm0 : x.es.length = 0 := hcond
    have hfull0 : Gf.IsFullColoring (Δ + μ) (colOfList x.es.length x.col) :=
      isFullColoring_of_empty hm0
    sep_step
    unfold multiBatchCost multiBatchCInit; wr_omega
  · -- Branch `m ≠ 0`: build `.multi` `ColoringDS`, run `multiVizingBatchLoop`, write back & clear.
    have hm1 : 1 ≤ m := by omega
    have hΔ_le_m : Δ ≤ m := maxDeg_ofEdgeList_le_length x.es x.hloop
    have hμ_le_Δ : μ ≤ Δ := maxMult_ofEdgeList_le_maxDeg x.es x.hloop
    have hΔ_pos : 1 ≤ Δ := one_le_maxDeg_of_pos hm1
    have hμ_pos : 1 ≤ μ := one_le_maxMult_of_pos hm1
    have hn2 : 2 ≤ x.n := two_le_n_of_pos (hloop := x.hloop) hm1
    have hvScr_end : vScrP + 3 * x.n ≤ 2 ^ w := by
      have hne : List.replicate (multiBatchVertArrays * x.n) 0 ≠ [] := by
        intro h; have := congrArg List.length h
        simp [multiBatchVertArrays] at this; omega
      have := hwords_3 hne
      simpa [multiBatchVertArrays] using this
    have heScr_end : eScrP + multiBatchEdgeScratch m ≤ 2 ^ w := by
      have hne : List.replicate (multiBatchEdgeScratch m) 0 ≠ [] := by
        intro h; have := congrArg List.length h
        simp [multiBatchEdgeScratch] at this
      have := hwords_4 hne
      simpa [multiBatchEdgeScratch] using this
    sep_apply (show Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) =
        Assn.free vScrP (3 * x.n) from rfl)
    sep_apply (show Assn.list eScrP (List.replicate (multiBatchEdgeScratch m) 0) =
        Assn.free eScrP (multiBatchEdgeScratch m) from rfl)
    sep_apply free_split_vScr3 vScrP x.n
    sep_apply free_split_multiBatch eScrP m Δ μ hμ_le_Δ hΔ_le_m
    -- Step 1: step past `.nop`, `κ := Delta + mu`, then `cH := fSetup(...)`.
    have hκ_lt : Δ + μ < 2 ^ w := by wr_omega
    have hvScr_n_lt : vScrP + x.n < 2 ^ w := by wr_omega
    sep_step -- `.nop`
    sep_step -- `κ := Delta + mu`
    set G := batchGraph x.es x.hloop with hG_def
    have hcap_multi : ∀ u ∈ activeVerts G x.n, PaletteMode.multi.cap (Δ + μ) (G.deg u) ≤ Δ + μ := by
      intro u _; simp only [PaletteMode.cap]; exact min_le_right _ _
    sep_step from (x, Δ + μ, PaletteMode.multi, K) with _ hpres1
    -- Step 2: compute `bufBase` and run `multiVizingBatchLoop`.
    set bufBaseVal := eScrP + batchSetupScratchWords m (Δ + μ) with hbufBase_def
    have hbb_eq : eScrP + 25 * m + 5 * (Δ + μ) + 26 = bufBaseVal := by
      dsimp [bufBaseVal, batchSetupScratchWords]; wr_omega
    have hbb_lt : eScrP + 25 * m + 5 * (Δ + μ) + 26 < 2 ^ w := by
      dsimp [multiBatchEdgeScratch] at heScr_end; wr_omega
    have hseenV_lt : vScrP + 2 * x.n < 2 ^ w := by wr_omega
    have harg_lt1 : bufBaseVal + Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt2 : bufBaseVal + 2 * Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt3 : bufBaseVal + 3 * Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt4 : bufBaseVal + 3 * Δ + (Δ + μ) < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt5 : bufBaseVal + 3 * Δ + 2 * (Δ + μ) + 1 < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt6 : bufBaseVal + 4 * Δ + 2 * (Δ + μ) + 1 < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have harg_lt7 : bufBaseVal + 5 * Δ + 2 * (Δ + μ) + 1 < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, multiBatchEdgeScratch] at heScr_end ⊢; wr_omega
    sep_step
    rw [hbb_eq] at hbufBase; subst hbufBase
    let cfg := ColoringCfg.ofScratch (eScrP + 3 * m + (Δ + μ)) x.n m (Δ + μ)
      .multi vScrP (vScrP + x.n) dictH K
    have hμN : ∀ u v : ℕ, G.mult u v ≤ μ := fun u v =>
      batchGraph_mult_le_maxMult (es := x.es) (hloop := x.hloop) u v
    have hdegκ : ∀ u < cfg.n, G.deg u + μ ≤ cfg.κ := by
      intro u _
      have hle : G.deg u ≤ Δ := batchGraph_deg_le_maxDeg (es := x.es) (hloop := x.hloop) u
      dsimp [cfg, ColoringCfg.ofScratch]; omega
    have hcaps : ∀ e ∈ G.edges, ∀ u ∈ G.ends e, G.deg u ≤ Δ ∧ G.deg u + μ ≤ Δ + μ ∧ G.deg u ≤ Δ := by
      intro e _ u _
      have hle : G.deg u ≤ Δ := batchGraph_deg_le_maxDeg (es := x.es) (hloop := x.hloop) u
      exact ⟨hle, by omega, hle⟩
    have hseenV_free : Assn.free (vScrP + 2 * x.n) x.n = Assn.free (vScrP + 2 * x.n) cfg.n := rfl
    have hseenC_free : Assn.free (bufBaseVal + 3 * Δ + (Δ + μ)) (Δ + μ + 1) =
        Assn.free (bufBaseVal + 3 * Δ + (Δ + μ)) (cfg.κ + 1) := rfl
    sep_apply hseenV_free
    sep_apply hseenC_free
    sep_step from (cfg, G, batchCol m x.col, μ, Δ, Δ + μ, Δ) with _ hfullN hpres2
    -- Step 3: `batchTeardown`.
    have he2m_lt : eScrP + 2 * m < 2 ^ w := by
      dsimp [multiBatchEdgeScratch] at heScr_end; wr_omega
    sep_step from (x.n, m, Δ + μ, PaletteMode.multi, vScrP, vScrP + x.n, K, G, χ', x.col,
        batchUList x.es, batchVList x.es, List.range m) with _ hpres3 hclr0
    -- Reassemble scratch arrays and conclude.
    have hseenV_back : Assn.free (vScrP + 2 * x.n) cfg.n = Assn.free (vScrP + 2 * x.n) x.n := rfl
    have hseenC_back : Assn.free (bufBaseVal + 3 * Δ + (Δ + μ)) (cfg.κ + 1) =
        Assn.free (bufBaseVal + 3 * Δ + (Δ + μ)) (Δ + μ + 1) := rfl
    sep_apply hseenV_back
    sep_apply hseenC_back
    sep_apply (free_split_multiBatch eScrP m Δ μ hμ_le_Δ hΔ_le_m).symm
    sep_apply (free_split_vScr3 vScrP x.n).symm
    have hclean' : BatchDictCleanInv dictH K ds_3 :=
      BatchDictCleanInv.of_preservesNonPhi_and_clear hclean
        (hpres1.trans (hpres2.trans hpres3)) hclr0
    have hfullF : Gf.IsFullColoring (Δ + μ) (colOfList m (writeBackList m χ')) :=
      isFullColoring_of_batchGraph hfullN
    have huncol_eq : (G.uncolored (batchCol m x.col)).card =
        (Gf.uncolored (colOfList m x.col)).card := batchGraph_uncolored_card
    sep_apply (show Assn.free vScrP (3 * x.n) =
        Assn.list vScrP (List.replicate (multiBatchVertArrays * x.n) 0) from rfl)
    sep_apply (show Assn.free eScrP (multiBatchEdgeScratch m) =
        Assn.list eScrP (List.replicate (multiBatchEdgeScratch m) 0) from rfl)
    sep_step
    -- Final credit inequality.
    rw [huncol_eq]
    dsimp only [cfg, ColoringCfg.ofScratch, multiBatchCost, multiBatchCInit, multiBatchCEdge]
    have hper : 3000 * Δ + 600 * (Δ + μ) + 3500 * min x.es.length x.n + 3540 ≤
        4200 * (Δ + min x.es.length x.n + 1) := by wr_omega
    have hmul := Nat.mul_le_mul_left (Gf.uncolored (colOfList x.es.length x.col)).card hper
    dsimp only [m] at *
    wr_omega

end Vizing.BatchProg
