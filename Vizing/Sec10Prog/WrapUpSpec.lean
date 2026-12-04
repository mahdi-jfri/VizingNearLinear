module

public import Vizing.Sec10Prog.ExtendToSpec
public import Vizing.Final.WrapUp
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Callee specifications for `Wrap-Up` (Lemma 10.5) and Theorem 1.1

Defines the exact WordRAM callee specifications consumed by `Wrap-Up`
(`Vizing/Sec10Prog/WrapUpProg.lean`) and the top-level Theorem 1.1 assembly
(`Vizing/Sec10Prog/MainProg.lean`, `Vizing/Sec10Prog/Theorem11.lean`):

1. **General `Extend-To` (Lemma 10.2, `logn.tex:64-91`) — interface for `Vizing/ExtendProg/`:**
   - `ExtendToGenCfg`: constant-parameter configuration `(scratchSlope, scratchConst, vertArrays,
     dictCapConst, D_dec, constCuf, constUf, wordN, wordM, wordConst)` with `.toExtendToCfg` setting
     `C4 := eulerConstC4 D_dec constCuf constUf`.
   - `extendToGenOSpec` and `ExtendToGenMeetsTail`: the 11-argument procedure
     `extP(edges, n, m, sub, m', DeltaH, lam0, col, vScr, eScr, dictH)` extending any partial
     `(DeltaH + 1)`-edge coloring on a simple subgraph `H` from `lam > lam0` uncolored edges
     down to at most `lam0` uncolored edges with Lemma 10.2's exponential tail
     `Pr[costOfO ≥ (1 + δ) · 2 T₀] ≤ exp(-δ · lam0 / 200)`, where
     `T₀ = extendToT0 D_dec constCuf constUf m' DeltaH lam lam0`, preserving the static
     shared-dictionary invariant `dictCleanInv dictH K`.
   - `ExtendToGenMeetsTail.toEulerExtendTo`: specializes `ExtendToGenMeetsTail` to
     `ExtendToMeetsTail` via `euler_two_T0_le_alpha`, so one `Extend-To` procedure serves both
     `Euler-Color` (Lemma 10.4) and `Wrap-Up` Phase 1 (Lemma 10.5).

2. **Batch many-edge Vizing-chain extension (Lemma 4.2, `prelim.tex`) — interface for
   `Vizing/BatchProg/SimpleBundle.lean` (wrapping `Vizing/FanProg/`):**
   - `VizingColorRemainingCfg`, `VizingColorRemainingInput`, `vizingColorRemainingOSpec`,
     `VizingColorRemainingMeets`: deterministic oracle-parametric specification of
     `vizingRemP(edges, n, m, Delta, col, vScr, eScr, dictH)`, which initializes `ColoringDS` once,
     runs the Lemma 4.2 Vizing chain on every uncolored edge of `col`, writes back the colors, and
     clears `ColoringDS` in `Cinit * (m + 1) + lam * (C42 * (Δ + min m n + 1))` steps
     (`O(m + λ · (Δ + min(m, n)) + 1)`), preserving `dictCleanInv dictH K` and returning all
     scratch zeroed.
   - Serves both `Wrap-Up` Phase 2 (`λ = O(log n)`) and Corollary C.1 Lemma C.4 Case 1
     (`λ = O(m log n / n)`), discharged by `vizingBatchMod_omeets` in
     `Vizing/BatchProg/SimpleBundle.lean`.

3. **Computable Wrap-Up threshold `wrapUpProgThreshold`:**
   - `wrapUpProgThreshold n := 70 * (Nat.log 2 (max n 2) + 1)`, computable in `O(log n)`
     WordRAM steps with zero memory, proved to satisfy
     `wrapUpThreshold n ≤ wrapUpProgThreshold n ≤ 140 * Nat.log 2 (max n 2)` so every
     arithmetic bound of `lemma_10_5_whp_arith_gen` and `theorem_1_1_tail_to_whp_arith_gen`
     applies directly.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### General `Extend-To` configuration and specification (Lemma 10.2) -/

/-- Constant-parameter footprint and Lemma 10.2 tail constants for a general `Extend-To`
implementation (`Vizing/ExtendProg/`). All fields are fixed constants independent of
`n`, `m`, `Δ`, `d`. -/
structure ExtendToGenCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive capacity headroom for the shared dictionary: `16 * m' + dictCapConst ≤ K`. -/
  dictCapConst : ℕ
  /-- Per-iteration uncolored-edge decay denominator `D_dec ≥ 2` (`Extend-To`, Lemma 10.2). -/
  D_dec : ℕ
  hD : 2 ≤ D_dec
  /-- `Construct-U-Fans` deterministic constant `constCuf` (Lemma 6.2). -/
  constCuf : ℕ
  /-- `Color-U-Fans` expected-time constant `constUf ≥ 1` (Lemma 10.1). -/
  constUf : ℕ
  hcu : 1 ≤ constUf
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

/-- Induced `ExtendToCfg` for `Euler-Color` (Lemma 10.4), with
`C4 := eulerConstC4 D_dec constCuf constUf`. -/
def ExtendToGenCfg.toExtendToCfg (cfg : ExtendToGenCfg) : ExtendToCfg where
  scratchSlope := cfg.scratchSlope
  scratchConst := cfg.scratchConst
  vertArrays := cfg.vertArrays
  dictCapConst := cfg.dictCapConst
  C4 := eulerConstC4 cfg.D_dec cfg.constCuf cfg.constUf
  hC4 := eulerConstC4_pos cfg.hD
  wordN := cfg.wordN
  wordM := cfg.wordM
  wordConst := cfg.wordConst

/-- General separation-logic `OSpec` for simple-graph `Extend-To` (Lemma 10.2, `logn.tex:64-91`)
with an arbitrary uncolored-edge target `1 ≤ lam0 < (H.uncolored χ).card`, parameterized by the
shared dictionary handle `dictH` and capacity `K`. -/
def extendToGenOSpec (cfg : ExtendToGenCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState (ExtendToInput × ℕ) where
  pre := fun ⟨x, lam0⟩ args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        3 ≤ ΔH ∧
        1 ≤ lam0 ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        lam0 < (H.uncolored (colOfList x.es.length x.col)).card ∧
        cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)
  post := fun ⟨x, lam0⟩ args _ _ ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)

/-- Full **Lemma 10.2** specification required of a simple-graph `Extend-To` callee `extP`:
exponential tail
`Pr[costOfO ≥ (1 + δ) · (2 · extendToT0 D_dec constCuf constUf m' ΔH lam lam0)] ≤ exp(-δ · lam0 / 200)`
under oracle `O : Oracle DS9.DictState`. -/
def ExtendToGenMeetsTail (cfg : ExtendToGenCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (extP : ℕ) : Prop :=
  OMeetsTail O w p extP (extendToGenOSpec cfg K w)
    (fun ⟨x, lam0⟩ _ _ =>
      2 * extendToT0 cfg.D_dec cfg.constCuf cfg.constUf x.sub.length x.graph.maxDeg
        (x.graph.uncolored (colOfList x.es.length x.col)).card lam0)
    (fun ⟨_, lam0⟩ _ _ => (lam0 : ℝ) / 200)

/-- Any procedure meeting general Lemma 10.2 (`ExtendToGenMeetsTail`) automatically meets
`Euler-Color`'s specialized `ExtendToMeetsTail` at `lam0 = ceilDiv m' ΔH` and
`C4 = eulerConstC4 D_dec constCuf constUf` (via `euler_two_T0_le_alpha`). -/
theorem ExtendToGenMeetsTail.toEulerExtendTo {cfg : ExtendToGenCfg}
    {K : ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {extP : ℕ}
    (hgen : ExtendToGenMeetsTail cfg K O w p extP) :
    ExtendToMeetsTail cfg.toExtendToCfg K O w p extP := by
  unfold ExtendToGenMeetsTail OMeetsTail at hgen
  unfold ExtendToMeetsTail OMeetsTail
  cases hcall : O.call extP with
  | some fn =>
    simp only [hcall] at hgen ⊢
    intro x args ds h hf c hc hpre hd hok mem hin hmem hargs
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨⟨hargs', hDs, hKcap, hnd, hsub, hcol, hsimp, hΔ3, hpart, hlam_gt, hlam_le, hwb⟩, hheap⟩ :=
      Assn.pure_mul_apply.mp h6
    have hΔm : x.graph.maxDeg ≤ x.sub.length := by
      have hcard : x.graph.edges.card = x.sub.length := subEdgeGraph_edges_card hnd hsub
      simpa [hcard] using x.graph.maxDeg_le_card_edges
    have hlam0_pos : 1 ≤ ceilDiv x.sub.length x.graph.maxDeg := by
      have hm_pos : 1 ≤ x.sub.length := le_trans (by omega : 1 ≤ x.graph.maxDeg) hΔm
      have hmul := le_mul_ceilDiv (a := x.sub.length) (by omega : 1 ≤ x.graph.maxDeg)
      by_contra h0
      have h0' : ceilDiv x.sub.length x.graph.maxDeg = 0 := by omega
      rw [h0', mul_zero] at hmul
      omega
    have hpre_gen : (extendToGenOSpec cfg K w).pre (x, ceilDiv x.sub.length x.graph.maxDeg) args ds h c := by
      dsimp only [extendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      exact Assn.pure_mul_apply.mpr
        ⟨⟨hargs', hDs, hKcap, hnd, hsub, hcol, hsimp, hΔ3, hlam0_pos, hpart, hlam_gt, hwb⟩, hheap⟩
    obtain ⟨_, rest⟩ := hgen (x, ceilDiv x.sub.length x.graph.maxDeg) args ds h hf c hc
      hpre_gen hd hok mem hin hmem hargs
    exact ⟨by unfold eulerAlpha; positivity, rest⟩
  | none =>
    simp only [hcall] at hgen ⊢
    obtain ⟨body, hproc, htri⟩ := hgen
    refine ⟨body, hproc, fun x args ds₀ st ds h hf c hc hpre hd hin hok hw δ hδ => ?_⟩
    set H := x.graph
    set ΔH := H.maxDeg
    set lam0 := ceilDiv x.sub.length ΔH
    set lam := (H.uncolored (colOfList x.es.length x.col)).card
    -- Extract the pure facts from `extendToOSpec.pre` to derive `1 ≤ lam0` and `2 T₀ ≤ eulerAlpha`.
    obtain ⟨⟨hρ, hds⟩, hspec_pre⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hspec_pre
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨hpure, hheap⟩ := Assn.pure_mul_apply.mp h6
    rcases hpure with ⟨hargs, hDs, hKcap, hnd, hsub, hcol, hsimp, hΔ3, hpart, hlam_gt, hlam_le, hwb⟩
    have hΔ3' : 3 ≤ ΔH := hΔ3
    have hΔm : ΔH ≤ x.sub.length := by
      have hcard : H.edges.card = x.sub.length := subEdgeGraph_edges_card hnd hsub
      simpa [hcard] using H.maxDeg_le_card_edges
    have hlam0_pos : 1 ≤ lam0 := by
      have hm_pos : 1 ≤ x.sub.length := le_trans (by omega : 1 ≤ ΔH) hΔm
      have hmul := le_mul_ceilDiv (a := x.sub.length) (by omega : 1 ≤ ΔH)
      by_contra h0
      have h0' : ceilDiv x.sub.length ΔH = 0 := by omega
      rw [h0', mul_zero] at hmul
      omega
    have hpre_gen : (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
        (extendToGenOSpec cfg K w).pre (x, lam0) args ds₀) h c := by
      refine Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, ?_⟩
      dsimp only [extendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      exact Assn.pure_mul_apply.mpr
        ⟨⟨hargs, hDs, hKcap, hnd, hsub, hcol, hsimp, hΔ3, hlam0_pos, hpart, hlam_gt, hwb⟩, hheap⟩
    have htail := htri (x, lam0) args ds₀ st ds h hf c hc hpre_gen hd hin hok hw δ hδ
    have hT0_le : 2 * extendToT0 cfg.D_dec cfg.constCuf cfg.constUf x.sub.length ΔH lam lam0 ≤
        eulerAlpha cfg.toExtendToCfg.C4 x.sub.length :=
      euler_two_T0_le_alpha cfg.hD (by omega : 1 ≤ ΔH) hΔm hlam_gt.le hlam_le
    have hbeta_eq : (lam0 : ℝ) / 200 = eulerBeta x.sub.length ΔH := rfl
    rw [hbeta_eq] at htail
    refine le_trans (measure_mono fun ω hω => ?_) htail
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : ENNReal.ofReal ((1 + δ) *
        (2 * extendToT0 cfg.D_dec cfg.constCuf cfg.constUf x.sub.length ΔH lam lam0)) ≤
        ENNReal.ofReal ((1 + δ) * eulerAlpha cfg.toExtendToCfg.C4 x.sub.length) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT0_le (by linarith))
    have hcost_eq : costOfO O w p body
          (fun o _ ds' => (extendToGenOSpec cfg K w).post (x, lam0) args ds₀ o.value ds')
          st ds hf ω =
        costOfO O w p body
          (fun o _ ds' => (extendToOSpec cfg.toExtendToCfg K w).post x args ds₀ o.value ds')
          st ds hf ω := by
      congr 1
    rw [hcost_eq]
    exact le_trans h1 hω

/-! ### Batch many-edge Vizing-chain callee specification (Lemma 4.2, `Vizing/BatchProg/`) -/

/-- Constant-parameter footprint and deterministic step constants for the batch many-edge
Vizing-chain callee (Lemma 4.2, `prelim.tex`).
Builds `ColoringDS` once (`Cinit * (m + 1)`), runs Lemma 4.2 on each of the `λ` uncolored edges
(`λ * C42 * (Δ + min m n + 1)`), writes back the colors, and clears `ColoringDS`.
Serves both `Wrap-Up` Phase 2 and Corollary C.1 Lemma C.4 Case 1 (discharged by
`vizingBatchMod_omeets` in `Vizing/BatchProg/SimpleBundle.lean`). -/
structure VizingColorRemainingCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive capacity headroom for the shared dictionary: `16 * m + dictCapConst ≤ K`. -/
  dictCapConst : ℕ
  /-- One-time setup/scan/writeback/teardown constant `Cinit ≥ 1`: covers `O(m + 1)`. -/
  Cinit : ℕ
  hCinit : 1 ≤ Cinit
  /-- Per-uncolored-edge Lemma 4.2 constant `C42 ≥ 1`: covers `O(Δ + min m n + 1)` per edge. -/
  C42 : ℕ
  hC42 : 1 ≤ C42
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

def VizingColorRemainingCfg.edgeScratchSize (cfg : VizingColorRemainingCfg) (m : ℕ) : ℕ :=
  cfg.scratchSlope * m + cfg.scratchConst

def VizingColorRemainingCfg.vertScratchSize (cfg : VizingColorRemainingCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

def VizingColorRemainingCfg.wordBound (cfg : VizingColorRemainingCfg) (n m : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m + cfg.wordConst

/-- Explicit deterministic step bound `Cinit * (m + 1) + lam * (C42 * (Δ + min m n + 1))`
for coloring `lam` remaining uncolored edges via Lemma 4.2. -/
def VizingColorRemainingCfg.cost (cfg : VizingColorRemainingCfg) (n m Δ lam : ℕ) : ℕ :=
  cfg.Cinit * (m + 1) + lam * (cfg.C42 * (Δ + min m n + 1))

theorem VizingColorRemainingCfg.cost_mono_lam (cfg : VizingColorRemainingCfg)
    {n m Δ lam₁ lam₂ : ℕ} (h : lam₁ ≤ lam₂) :
    cfg.cost n m Δ lam₁ ≤ cfg.cost n m Δ lam₂ := by
  unfold VizingColorRemainingCfg.cost
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

/-- Logical input bundle for a batch many-edge Vizing extension call on the full graph `es`
with partial color array `col`. -/
structure VizingColorRemainingInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ

/-- Separation-logic `OSpec` for the batch many-edge Vizing-chain callee (Lemma 4.2):
`vizingRemP(edges, n, m, Delta, col, vScr, eScr, dictH)` builds `ColoringDS` once, extends `col`
to a full `(Delta + 1)`-edge coloring of `G` via Lemma 4.2 on each uncolored edge, clears
`ColoringDS` (restoring `dictCleanInv dictH K`), and returns all scratch zeroed.

Discharged by `vizingBatchMod_omeets` (`Vizing/BatchProg/SimpleBundle.lean`) and shared by
`Wrap-Up` Phase 2 and Corollary C.1 Lemma C.4 Case 1. -/
def vizingColorRemainingOSpec (cfg : VizingColorRemainingCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState VizingColorRemainingInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + 1) (colOfList x.es.length x.col) ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)
  post := fun x args _ _ ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)

/-- Deterministic oracle specification for the batch many-edge Lemma 4.2 callee `vizingRemP`
(discharged by `vizingBatchMod_omeets` in `Vizing/BatchProg/SimpleBundle.lean`): colors all
`λ := (G.uncolored χ).card` uncolored edges in at most
`cfg.cost n m Δ λ = Cinit * (m + 1) + λ * (C42 * (Δ + min m n + 1))` oracle steps, preserving
`dictCleanInv dictH K`. -/
def VizingColorRemainingMeets (cfg : VizingColorRemainingCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (vizingRemP : ℕ) : Prop :=
  OMeets O w p vizingRemP
    ((vizingColorRemainingOSpec cfg K w).withCost fun x _ =>
      let G := EdgeGraph.ofEdgeList x.es x.hloop
      cfg.cost x.n x.es.length G.maxDeg
        (G.uncolored (colOfList x.es.length x.col)).card)

/-! ### Computable Wrap-Up threshold `wrapUpProgThreshold` -/

/-- Computable WordRAM threshold `λ₀_prog(n) := 70 * (Nat.log 2 (max n 2) + 1)` for `Wrap-Up`
Phase 1 (`logn.tex:158`). Satisfies `wrapUpThreshold n ≤ wrapUpProgThreshold n ≤ 140 * log₂(max n 2)`. -/
def wrapUpProgThreshold (n : ℕ) : ℕ :=
  70 * (Nat.log 2 (max n 2) + 1)

theorem wrapUpThreshold_le_progThreshold (n : ℕ) :
    wrapUpThreshold n ≤ wrapUpProgThreshold n := by
  have hm2 : 2 ≤ max n 2 := le_max_right n 2
  have hlog_le : Real.log ((max n 2 : ℕ) : ℝ) ≤
      Real.log 2 * ((Nat.log 2 (max n 2) : ℝ) + 1) :=
    real_log_le_log_two_mul_nat_log_succ (by omega)
  have hlog2_lt : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hpos : (0 : ℝ) < (Nat.log 2 (max n 2) : ℝ) + 1 := by positivity
  have hbound : 100 * Real.log ((max n 2 : ℕ) : ℝ) ≤
      ((wrapUpProgThreshold n : ℕ) : ℝ) := by
    unfold wrapUpProgThreshold
    have h1 : Real.log ((max n 2 : ℕ) : ℝ) ≤ 0.7 * ((Nat.log 2 (max n 2) : ℝ) + 1) := by
      nlinarith
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    linarith
  exact Nat.ceil_le.mpr hbound

theorem wrapUpProgThreshold_le_nat_log (n : ℕ) :
    wrapUpProgThreshold n ≤ 140 * Nat.log 2 (max n 2) := by
  have hlog_pos : 1 ≤ Nat.log 2 (max n 2) := by
    have : 2 ^ 1 ≤ max n 2 := by have := le_max_right n 2; omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  unfold wrapUpProgThreshold
  omega

theorem wrapUpProgThreshold_pos (n : ℕ) : 1 ≤ wrapUpProgThreshold n := by
  unfold wrapUpProgThreshold; omega

/-- `extendToMaxIters` is antitone in the target `lam0`: a larger target `lam0₂ ≥ lam0₁ ≥ 1`
needs no more iterations. -/
theorem extendToMaxIters_antitone_lam0 {D_dec lam lam0₁ lam0₂ : ℕ}
    (hD : 2 ≤ D_dec) (h1 : 1 ≤ lam0₁) (hle : lam0₁ ≤ lam0₂) :
    extendToMaxIters D_dec lam lam0₂ ≤ extendToMaxIters D_dec lam lam0₁ := by
  by_cases hstop2 : lam ≤ lam0₂
  · rw [extendToMaxIters_eq_zero_of_le hstop2]; exact Nat.zero_le _
  · have hstop1 : ¬ (lam ≤ lam0₁) := by omega
    have hn1 : ¬ (lam ≤ lam0₁ ∨ lam0₁ = 0 ∨ D_dec < 2) := by omega
    have hn2 : ¬ (lam ≤ lam0₂ ∨ lam0₂ = 0 ∨ D_dec < 2) := by omega
    simp only [extendToMaxIters, hn1, hn2, ↓reduceIte]
    have hden_pos : 0 < Real.log (extendGamma D_dec) :=
      Real.log_pos (extendGamma_gt_one hD)
    have hpos1 : (0 : ℝ) < (lam0₁ : ℝ) := by exact_mod_cast (by omega : 0 < lam0₁)
    have hpos2 : (0 : ℝ) < (lam0₂ : ℝ) := by exact_mod_cast (by omega : 0 < lam0₂)
    have hlam_pos : (0 : ℝ) < (lam : ℝ) := by exact_mod_cast (by omega : 0 < lam)
    have hdiv_le : (lam : ℝ) / (lam0₂ : ℝ) ≤ (lam : ℝ) / (lam0₁ : ℝ) :=
      div_le_div_of_nonneg_left hlam_pos.le hpos1 (by exact_mod_cast hle)
    have hlog_le : Real.log ((lam : ℝ) / (lam0₂ : ℝ)) ≤ Real.log ((lam : ℝ) / (lam0₁ : ℝ)) :=
      Real.log_le_log (div_pos hlam_pos hpos2) hdiv_le
    exact Nat.ceil_mono (div_le_div_of_nonneg_right hlog_le hden_pos.le)

/-- `extendToT0` is antitone in `lam0` for `2 ≤ D_dec` and `1 ≤ lam0₁ ≤ lam0₂`. -/
theorem extendToT0_antitone_lam0 {D_dec constCuf constUf m Δ lam lam0₁ lam0₂ : ℕ}
    (hD : 2 ≤ D_dec) (h1 : 1 ≤ lam0₁) (hle : lam0₁ ≤ lam0₂) :
    extendToT0 D_dec constCuf constUf m Δ lam lam0₂ ≤
      extendToT0 D_dec constCuf constUf m Δ lam lam0₁ := by
  have hL : (extendToMaxIters D_dec lam lam0₂ : ℝ) ≤ (extendToMaxIters D_dec lam lam0₁ : ℝ) := by
    exact_mod_cast extendToMaxIters_antitone_lam0 hD h1 hle
  unfold extendToT0 extendToT0Gen extendToDetBound
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have h1 : (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0₂ : ℝ) * (m : ℝ) ≤
      (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0₁ : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hm
  have h2 : (extendToScaleConstGen 18 D_dec : ℝ) * (extendToMaxIters D_dec lam lam0₂ : ℝ) *
        ((constUf : ℝ) * (m : ℝ)) ≤
      (extendToScaleConstGen 18 D_dec : ℝ) * (extendToMaxIters D_dec lam lam0₁ : ℝ) *
        ((constUf : ℝ) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)
  linarith

end Vizing
