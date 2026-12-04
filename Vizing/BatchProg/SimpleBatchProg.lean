module

public import Vizing.BatchProg.SetupTeardown
public import Vizing.FanProg.Lemma42Prog
public import WordRAM.Syntax

/-!
# Simple-graph batch Vizing-chain extension (`vizingBatchProg`, Lemma 4.2 for many edges)

Implements and verifies the single-session simple-graph batch Lemma 4.2 program
(`prelim.tex:72-74`, `logn.tex:165`, `small-delta.tex:60-62`):

* `vizingBatchLoop`: scans edges `e = 0 .. m - 1` on an initialized `ColoringDS`; for each
  uncolored edge (`colGet(cH, e) = 0`), invokes `vizingExtendEdgeProg` (Lemma 4.2) in
  `4000 * degBound + 3500 * min m n + 4200` oracle steps, charging every call to the strict drop
  `(G.uncolored χ').card + 1 ≤ (G.uncolored χ).card`.
* `vizingBatchProg (eP, n, m, Delta, cP, vScr, eScr, dictH)`:
  1. Exits in `O(1)` if `m = 0`.
  2. Builds `ColoringDS` once via `batchSetup` against the already-open shared dictionary.
  3. Colors all `λ` uncolored edges via `vizingBatchLoop`.
  4. Writes the full `(Δ + 1)`-edge coloring back to `cP` and clears `ColoringDS` (deleting all
     tag-0 keys and returning all scratch arrays zeroed) via `batchTeardown`.
* `vizingBatchProg_omeets`: proves correctness, `BatchDictCleanInv dictH K` preservation,
  linear space (`2 * n` vertex scratch, `34 * m + 35` edge scratch), and deterministic oracle time
  at most `3100 * (m + 1) + λ * (4230 * (Δ + min m n + 1))` under `rdictOracle w dp isPriv` for
  every private region `isPriv`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.FanProg

namespace Vizing.BatchProg

/-! ### Constants for simple-graph `vizingBatchProg` -/

/-- Number of reusable vertex-indexed scratch arrays for `vizingBatchProg`: `2 * n` words. -/
def simpleBatchVertArrays : ℕ := 2

/-- Linear slope of edge-indexed scratch for `vizingBatchProg`: `34 * m + 35` words. -/
def simpleBatchEdgeSlope : ℕ := 34

/-- Constant offset of edge-indexed scratch for `vizingBatchProg`: `34 * m + 35` words. -/
def simpleBatchEdgeConst : ℕ := 35

/-- Additive dictionary capacity headroom required by `vizingBatchProg`: `16 * m + 0 ≤ K`. -/
def simpleBatchDictCapConst : ℕ := 0

/-- One-time setup/scan/write-back/teardown constant `C_init` for `vizingBatchProg`. -/
def simpleBatchCInit : ℕ := 3100

/-- Per-uncolored-edge Lemma 4.2 constant `C_edge` for `vizingBatchProg`. -/
def simpleBatchCEdge : ℕ := 4230

/-- Word-size headroom bound for `vizingBatchProg`: `5 * n + 36 * m + 64 < 2 ^ w`. -/
def simpleBatchWordBound (n m : ℕ) : ℕ := 5 * n + 36 * m + 64

/-- Explicit deterministic oracle step bound of `vizingBatchProg`:
`3100 * (m + 1) + lam * (4230 * (Δ + min m n + 1))`. -/
def simpleBatchCost (n m Δ lam : ℕ) : ℕ :=
  simpleBatchCInit * (m + 1) + lam * (simpleBatchCEdge * (Δ + min m n + 1))

/-! ### 1. `vizingBatchLoop`: scan all `m` edges and extend each uncolored edge via Lemma 4.2 -/

/-- Scan edges `e = 0 .. m - 1` in `ColoringDS`; whenever edge `e` is uncolored (`c == 0`),
call `fExtendEdge` (`vizingExtendEdgeProg`) to extend the coloring to `e`. -/
wram_def vizingBatchLoop (fColGet fExtendEdge : ℕ)
    (cH, m, vBuf, eBuf, cBuf, seenColor, outBuf) {
  for e in 0 .. m {
    c := fColGet(cH, e)
    if c == 0 {
      r := fExtendEdge(cH, e, vBuf, eBuf, cBuf, seenColor, outBuf)
    }
  }
  return 0
}

/-- Specification of `vizingBatchLoop`: extends any partial coloring `χ₀` of a simple graph `G`
in `ColoringDS` to a full coloring `χ'`, returning all five scratch buffers zeroed and preserving
non-tag-0 dictionary entries. -/
def vizingBatchLoopSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ) where
  pre := fun (cfg, G, χ₀, cap, degBound) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, cfg.m, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        G.IsSimple ∧
        (∀ x ∈ activeVerts G cfg.n, G.deg x + 1 ≤ cfg.κ) ∧
        (∀ e ∈ G.edges, ∀ x ∈ G.ends e, G.deg x ≤ cap ∧ G.deg x ≤ degBound)⌝ *
      coloringDS w cH cfg G χ₀ ds *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
      Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2
  post := fun (cfg, G, _χ₀, cap, _degBound) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH, cfg.m, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
        r = 0 ∧ G.IsFullColoring cfg.κ χ' ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G χ' ds' *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
      Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2

theorem vizingBatchLoop_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fColGet fExtendEdge : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingBatchLoop fColGet fExtendEdge))
    (isPriv : ℕ → Bool)
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hExtend : OMeets (rdictOracle w dp isPriv) w p fExtendEdge
      ((vizingExtendEdgeSpec w).withCost fun x _ =>
        let (cfg, _, _, _, _, degBound) := x
        4000 * degBound + 3500 * min cfg.m cfg.n + 4200)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingBatchLoopSpec w).withCost fun (cfg, G, χ₀, _, degBound) _ =>
        70 * cfg.m + (G.uncolored χ₀).card * (4000 * degBound + 3500 * min cfg.m cfg.n + 4230) + 30) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  unfold vizingExtendEdgeSpec vizingExtendEdgePreBody vizingExtendEdgePostWitness at hExtend
  sep_enter ⟨cfg, G, χ₀, cap, degBound⟩ with hsimp hdegκ hdegB
  sep_words
  have hproper0 : G.IsPartialColoring cfg.κ χ₀ := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  let eCost : ℕ := 4000 * degBound + 3500 * min cfg.m cfg.n + 4230
  have heCost_ge : 4000 * degBound + 3500 * min cfg.m cfg.n + 4200 + 30 ≤ eCost := by
    dsimp [eCost]; omega
  sep_for (fun e (s : (ℕ → Option ℕ) × DictState × ℕ × ℕ) =>
    (⟨[cH, cfg.m, vBuf, eBuf, cBuf, seenColor, outBuf, e, s.2.2.1, s.2.2.2],
      s.2.1,
      e ≤ cfg.m ∧ G.IsPartialColoring cfg.κ s.1 ∧
        (∀ e' < e, s.1 e' ≠ none) ∧ DictPreservesNonPhi ds s.2.1,
      60 * (cfg.m - e) + (G.uncolored s.1).card * eCost + 15,
      [coloringDS w cH cfg G s.1 s.2.1,
       Assn.free vBuf cap, Assn.free eBuf cap, Assn.free cBuf cap,
       Assn.free seenColor (cfg.κ + 1), Assn.free outBuf 2]⟩ : OSInv DictState))
    with ⟨χc, dsc, c0, r0⟩
  · -- Loop body for edge `e < cfg.m`.
    have hpart_c : G.IsPartialColoring cfg.κ χc := hinv_1
    have hprev_c : ∀ e' < e, χc e' ≠ none := hinv_2
    have hpres_c : DictPreservesNonPhi ds dsc := hinv_3
    have heE : e ∈ G.edges := hE ▸ Finset.mem_range.mpr hhi
    sep_step from (cfg, G, χc, dsc) with hc_zero _
    sep_step
    · -- Branch `c == 0`: edge `e` is uncolored; call `vizingExtendEdgeProg`.
      have hnone : χc e = none := hc_zero.mp (hc.symm.trans hcond)
      have hcap_e : ∀ x ∈ G.ends e, G.deg x ≤ cap := fun x hx => (hdegB e heE x hx).1
      have hdegB_e : ∀ x ∈ G.ends e, G.deg x ≤ degBound := fun x hx => (hdegB e heE x hx).2
      sep_step from (cfg, G, χc, e, cap, degBound)
      · have hcr_step : (G.uncolored (G.vizing cfg.κ χc
            (G.vizingFan cfg.κ χc clr u v e α).1).1).card * eCost + eCost ≤
            (G.uncolored χc).card * eCost := by
          calc (G.uncolored (G.vizing cfg.κ χc
                  (G.vizingFan cfg.κ χc clr u v e α).1).1).card * eCost + eCost
              = ((G.uncolored (G.vizing cfg.κ χc
                  (G.vizingFan cfg.κ χc clr u v e α).1).1).card + 1) * eCost := by
                  rw [Nat.add_mul, Nat.one_mul]
            _ ≤ (G.uncolored χc).card * eCost := Nat.mul_le_mul_right eCost h_7
        dsimp only [eCost] at hcr_step ⊢; wr_omega
      · exact h_6.1
      · intro e' he'
        by_cases heq : e' = e
        · rw [heq]; exact h_6.2.1 e (Finset.mem_singleton_self e)
        · exact h_6.2.2 e' (hE ▸ Finset.mem_range.mpr (by omega)) (hprev_c e' (by omega))
      · exact hpres_c.trans h_9
    · -- Branch `c ≠ 0`: edge `e` is already colored.
      have hne_none : χc e ≠ none := fun h => hcond (hc.trans (hc_zero.mpr h))
      have hprev' : ∀ e' < e + 1, χc e' ≠ none := by
        intro e' he'
        by_cases heq : e' = e
        · subst heq; exact hne_none
        · exact hprev_c e' (by omega)
      sep_step
  · -- Loop exit (`e = cfg.m`): all edges `< cfg.m` are colored, giving `IsFullColoring`.
    have hfull : G.IsFullColoring cfg.κ χc :=
      ⟨hinv_1, fun e he => hinv_2 e (Finset.mem_range.mp (hE ▸ he))⟩
    sep_step
  · -- Loop entry credit check.
    dsimp only [eCost]; wr_omega

/-! ### 2. `vizingBatchProg`: end-to-end simple-graph batch Lemma 4.2 procedure -/

/-- **Simple-graph batch Lemma 4.2 procedure (`vizingBatchProg`)**:
given `(eP, n, m, Delta, cP, vScr, eScr, dictH)` with a proper partial `(Delta + 1)`-edge
coloring of a simple graph in `cP`, initializes `ColoringDS` once, runs Lemma 4.2 on every
uncolored edge, writes the full coloring back to `cP`, and clears `ColoringDS` (restoring
`BatchDictCleanInv dictH K` and returning all scratch arrays zeroed). -/
wram_def vizingBatchProg (fSetup fLoop fTeardown : ℕ)
    (eP, n, m, Delta, cP, vScr, eScr, dictH) {
  if m == 0 {
    return 0
  }
  κ := Delta + 1
  cH := fSetup(eP, n, m, κ, 0, cP, vScr, vScr + n, eScr, dictH)
  bufBase := eScr + 25 * m + 5 * κ + 26
  r := fLoop(cH, m, bufBase, bufBase + Delta, bufBase + 2 * Delta,
             bufBase + 3 * Delta, bufBase + 3 * Delta + κ + 1)
  r := fTeardown(cH, m, cP, eScr)
  return 0
}

/-- Separation-logic `OSpec` for `vizingBatchProg`: extends any partial `(Δ + 1)`-edge coloring
of a simple graph to a full `(Δ + 1)`-edge coloring preserving the static shared-dictionary
invariant `BatchDictCleanInv dictH K`, returning `r = 0` and all scratch zeroed. -/
def vizingBatchOSpec (K w : ℕ) : OSpec DictState BatchInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        BatchDictCleanInv dictH K ds ∧
        16 * x.es.length ≤ K ∧
        G.IsSimple ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + 1) (colOfList x.es.length x.col) ∧
        simpleBatchWordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (simpleBatchEdgeScratch x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        BatchDictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) *
      Assn.list eScrP (List.replicate (simpleBatchEdgeScratch x.es.length) 0)

/-- **Main simple-graph batch Lemma 4.2 theorem (`vizingBatchProg_omeets`)**:
extends any partial `(Δ + 1)`-edge coloring of a simple graph with `λ` uncolored edges to a full
`(Δ + 1)`-edge coloring deterministically in at most
`3100 * (m + 1) + λ * (4230 * (Δ + min m n + 1))` oracle steps under `rdictOracle w dp isPriv`
for every private region `isPriv`, preserving `BatchDictCleanInv dictH K` and returning all
scratch arrays zeroed. -/
theorem vizingBatchProg_omeets {w K : ℕ} {dp : RDictProcs} {p : Program}
    {f fSetup fLoop fTeardown : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingBatchProg fSetup fLoop fTeardown))
    (isPriv : ℕ → Bool)
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((batchSetupSpec w).withCost fun (x, κ, _, _) _ => 1670 * x.es.length + 190 * κ + 1100))
    (hLoop : OMeets (rdictOracle w dp isPriv) w p fLoop
      ((vizingBatchLoopSpec w).withCost fun (cfg, G, χ₀, _, degBound) _ =>
        70 * cfg.m + (G.uncolored χ₀).card * (4000 * degBound + 3500 * min cfg.m cfg.n + 4230) + 30))
    (hTeardown : OMeets (rdictOracle w dp isPriv) w p fTeardown
      ((batchTeardownSpec w).withCost fun (_, m, κ, _, _, _, _, _, _, _, _, _, _) _ =>
        990 * m + 100 * κ + 1050)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingBatchOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        simpleBatchCost x.n x.es.length G.maxDeg
          (G.uncolored (colOfList x.es.length x.col)).card) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hK hsimp hcolLen hpartF hwb
  sep_words
  set m := x.es.length with hm_def
  set Gf := EdgeGraph.ofEdgeList x.es x.hloop with hGf_def
  set Δ := Gf.maxDeg with hΔ_def
  have hwb' : 5 * x.n + 36 * m + 64 < 2 ^ w := hwb
  have h1w : 1 < 2 ^ w := by wr_omega
  sep_step
  · -- Branch `m == 0`: graph has no edges; coloring is already full.
    have hm0 : x.es.length = 0 := hcond
    have hfull0 : Gf.IsFullColoring (Δ + 1) (colOfList x.es.length x.col) :=
      isFullColoring_of_empty hm0
    sep_step
    unfold simpleBatchCost simpleBatchCInit; wr_omega
  · -- Branch `m ≠ 0`: build `ColoringDS`, run `vizingBatchLoop`, write back and clear.
    have hm1 : 1 ≤ m := by omega
    have hΔ_le_m : Δ ≤ m := maxDeg_ofEdgeList_le_length x.es x.hloop
    have hn2 : 2 ≤ x.n := two_le_n_of_pos (hloop := x.hloop) hm1
    have hvScr_end : vScrP + 2 * x.n ≤ 2 ^ w := by
      have hne : List.replicate (simpleBatchVertArrays * x.n) 0 ≠ [] := by
        intro h; have := congrArg List.length h
        simp [simpleBatchVertArrays] at this; omega
      have := hwords_3 hne
      simpa [simpleBatchVertArrays] using this
    have heScr_end : eScrP + simpleBatchEdgeScratch m ≤ 2 ^ w := by
      have hne : List.replicate (simpleBatchEdgeScratch m) 0 ≠ [] := by
        intro h; have := congrArg List.length h
        simp [simpleBatchEdgeScratch] at this
      have := hwords_4 hne
      simpa [simpleBatchEdgeScratch] using this
    -- Rewrite `Assn.list ... (List.replicate ... 0)` to `Assn.free` and split scratch regions.
    sep_apply (show Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) =
        Assn.free vScrP (2 * x.n) from rfl)
    sep_apply (show Assn.list eScrP (List.replicate (simpleBatchEdgeScratch m) 0) =
        Assn.free eScrP (simpleBatchEdgeScratch m) from rfl)
    sep_apply free_split_vScr2 vScrP x.n
    sep_apply free_split_simpleBatch eScrP m Δ hΔ_le_m
    -- Step 1: step past `.nop`, `κ := Delta + 1`, then `cH := fSetup(...)`.
    have hκ_lt : Δ + 1 < 2 ^ w := by wr_omega
    have hvScr_n_lt : vScrP + x.n < 2 ^ w := by wr_omega
    sep_step -- `.nop`
    sep_step -- `κ := Delta + 1`
    set G := batchGraph x.es x.hloop with hG_def
    have hcap_simple : ∀ u ∈ activeVerts G x.n, PaletteMode.simple.cap (Δ + 1) (G.deg u) ≤ Δ + 1 := by
      intro u _
      simp only [PaletteMode.cap]
      have hle : G.deg u ≤ Δ := batchGraph_deg_le_maxDeg (es := x.es) (hloop := x.hloop) u
      omega
    sep_step from (x, Δ + 1, PaletteMode.simple, K) with _ hpres1
    -- Step 2: compute buffer pointers and run `vizingBatchLoop`.
    set bufBaseVal := eScrP + batchSetupScratchWords m (Δ + 1) with hbufBase_def
    have hbb_eq : eScrP + 25 * m + 5 * (Δ + 1) + 26 = bufBaseVal := by
      dsimp [bufBaseVal, batchSetupScratchWords]; wr_omega
    have hbb_lt : eScrP + 25 * m + 5 * (Δ + 1) + 26 < 2 ^ w := by
      dsimp [simpleBatchEdgeScratch] at heScr_end; wr_omega
    have heBuf_lt : bufBaseVal + Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, simpleBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have hcBuf_lt : bufBaseVal + 2 * Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, simpleBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have hseen_lt : bufBaseVal + 3 * Δ < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, simpleBatchEdgeScratch] at heScr_end ⊢; wr_omega
    have hout_lt : bufBaseVal + 3 * Δ + (Δ + 1 + 1) < 2 ^ w := by
      dsimp [bufBaseVal, batchSetupScratchWords, simpleBatchEdgeScratch] at heScr_end ⊢; wr_omega
    sep_step
    rw [hbb_eq] at hbufBase; subst hbufBase
    let cfg := ColoringCfg.ofScratch (eScrP + 3 * m + (Δ + 1)) x.n m (Δ + 1)
      .simple vScrP (vScrP + x.n) dictH K
    have hsimpN : G.IsSimple := batchGraph_isSimple hsimp
    have hdegκ : ∀ u ∈ activeVerts G cfg.n, G.deg u + 1 ≤ cfg.κ := by
      intro u _
      have hle : G.deg u ≤ Δ := batchGraph_deg_le_maxDeg (es := x.es) (hloop := x.hloop) u
      dsimp [cfg, ColoringCfg.ofScratch]; omega
    have hdegB : ∀ e ∈ G.edges, ∀ u ∈ G.ends e, G.deg u ≤ Δ ∧ G.deg u ≤ Δ := by
      intro e _ u _
      have hle : G.deg u ≤ Δ := batchGraph_deg_le_maxDeg (es := x.es) (hloop := x.hloop) u
      exact ⟨hle, hle⟩
    have hseen_free : Assn.free (bufBaseVal + 3 * Δ) (Δ + 1 + 1) =
        Assn.free (bufBaseVal + 3 * Δ) (cfg.κ + 1) := rfl
    have hout_eq_arg : bufBaseVal + 3 * Δ + (Δ + 1) + 1 = bufBaseVal + 3 * Δ + (Δ + 1 + 1) := by
      wr_omega
    sep_apply hseen_free
    sep_apply (show Assn.free (bufBaseVal + 3 * Δ + (Δ + 1 + 1)) 2 =
        Assn.free (bufBaseVal + 3 * Δ + (Δ + 1) + 1) 2 by rw [hout_eq_arg])
    sep_step from (cfg, G, batchCol m x.col, Δ, Δ) with _ hfullN hpres2
    -- Step 3: `batchTeardown`.
    have he2m_lt : eScrP + 2 * m < 2 ^ w := by
      dsimp [simpleBatchEdgeScratch] at heScr_end; wr_omega
    sep_step from (x.n, m, Δ + 1, PaletteMode.simple, vScrP, vScrP + x.n, K, G, χ', x.col,
        batchUList x.es, batchVList x.es, List.range m) with _ hpres3 hclr0
    -- Reassemble scratch arrays and conclude.
    have hseen_back : Assn.free (bufBaseVal + 3 * Δ) (cfg.κ + 1) =
        Assn.free (bufBaseVal + 3 * Δ) (Δ + 1 + 1) := rfl
    sep_apply hseen_back
    sep_apply (show Assn.free (bufBaseVal + 3 * Δ + (Δ + 1) + 1) 2 =
        Assn.free (bufBaseVal + 3 * Δ + (Δ + 1 + 1)) 2 by rw [hout_eq_arg])
    sep_apply (free_split_simpleBatch eScrP m Δ hΔ_le_m).symm
    sep_apply (free_split_vScr2 vScrP x.n).symm
    have hclean' : BatchDictCleanInv dictH K ds_3 :=
      BatchDictCleanInv.of_preservesNonPhi_and_clear hclean
        (hpres1.trans (hpres2.trans hpres3)) hclr0
    have hfullF : Gf.IsFullColoring (Δ + 1) (colOfList m (writeBackList m χ')) :=
      isFullColoring_of_batchGraph hfullN
    have huncol_eq : (G.uncolored (batchCol m x.col)).card =
        (Gf.uncolored (colOfList m x.col)).card := batchGraph_uncolored_card
    sep_apply (show Assn.free vScrP (2 * x.n) =
        Assn.list vScrP (List.replicate (simpleBatchVertArrays * x.n) 0) from rfl)
    sep_apply (show Assn.free eScrP (simpleBatchEdgeScratch m) =
        Assn.list eScrP (List.replicate (simpleBatchEdgeScratch m) 0) from rfl)
    sep_step
    -- Final credit inequality.
    rw [huncol_eq]
    dsimp only [cfg, ColoringCfg.ofScratch, simpleBatchCost, simpleBatchCInit, simpleBatchCEdge]
    have hper : 4000 * Δ + 3500 * min x.es.length x.n + 4230 ≤
        4230 * (Δ + min x.es.length x.n + 1) := by wr_omega
    have hmul := Nat.mul_le_mul_left (Gf.uncolored (colOfList x.es.length x.col)).card hper
    dsimp only [m] at *
    wr_omega

end Vizing.BatchProg
