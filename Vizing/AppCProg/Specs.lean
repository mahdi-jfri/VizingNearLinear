module

public import Vizing.Sec10Prog.WrapUpSpec
public import Vizing.Sec10Prog.ExtendToSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Callee specifications for Corollary C.1 on WordRAM programs

Defines the WordRAM callee interfaces consumed by the Corollary C.1 programs in `Vizing/AppCProg/`
under the single shared dynamic dictionary (`Vizing/DS9/DictOracle.lean`,
`dictCleanInv dictH K` in `Vizing/Sec10Prog/ExtendToSpec.lean`):

1. **General multigraph `Extend-To` (Lemma A.9, `vizing-for-multi.tex:96-105`) — interface for
   `Vizing/ExtendProg/`:**
   - `MultiExtendToGenCfg`: constant-parameter configuration `(scratchSlope, scratchConst,
     vertArrays, dictCapConst, cufDenom, D_dec, constCuf, constUf, wordN, wordM, wordConst)` with
     `.toExtendToCfg` setting `C4 := eulerConstC4Gen cufDenom D_dec constCuf constUf`.
   - `multiExtendToGenOSpec` and `MultiExtendToGenMeetsTail`: the 12-argument procedure
     `multiExtP(edges, n, m, sub, m', DeltaH, muH, lam0, col, vScr, eScr, dictH)` extending any
     partial `(DeltaH + muH)`-edge coloring on a loopless multigraph subgraph `H` from `lam > lam0`
     uncolored edges down to at most `lam0` uncolored edges with Lemma A.9's exponential tail
     `Pr[costOfO ≥ (1 + δ) · 2 T₀] ≤ exp(-δ · lam0 / 200)`, where
     `T₀ = extendToT0Gen cufDenom D_dec constCuf constUf m' DeltaH lam lam0`, preserving
     `dictCleanInv dictH K` under `16 * m' + cfg.dictCapConst ≤ K`.
   - `MultiExtendToGenMeetsTail.toMultiEulerExtendTo`: specializes `MultiExtendToGenMeetsTail` to
     `MultiExtendToMeetsTail` at `lam0 = ceilDiv m' DeltaH` via `euler_two_T0_le_alpha_gen`, so
     one multigraph `Extend-To` procedure serves both `multiEulerColorProg` (Lemma A.10) and
     multigraph Lemma C.2.
   - `extendToT0Gen_antitone_lam0`: antitonicity of `extendToT0Gen` in `lam0`.

2. **Batch Vizing-chain extension callees for Lemma C.4 Case 1 and the multigraph `n ≤ Δ` bypass —
   interface for `Vizing/BatchProg/`:**
   - `VizingBatchExtendCfg`: constant-parameter configuration `(scratchSlope, scratchConst,
     vertArrays, dictCapConst, C_init, C_edge, wordN, wordM, wordConst)`.
   - `VizingBatchExtendInput`, `vizingBatchExtendOSpec`, `VizingBatchExtendMeets` (simple graphs,
     Lemma 4.2): `vizingBatchP(edges, n, m, Delta, col, vScr, eScr, dictH)` extends any partial
     `(Delta + 1)`-coloring with at most `rem` uncolored edges to a full `(Delta + 1)`-coloring in
     `C_init * (m + 1) + rem * (C_edge * (Delta + n + 1))` oracle steps, returning all scratch
     zeroed and preserving `dictCleanInv dictH K` under `16 * m + cfg.dictCapConst ≤ K`.
   - `multiVizingBatchExtendOSpec`, `MultiVizingBatchExtendMeets` (multigraphs, Lemma A.3 and
     Vizing chains in multigraphs, `vizing-for-multi.tex:41-50`):
     `multiVizingBatchP(edges, n, m, Delta, mu, col, vScr, eScr, dictH)` extends any partial
     `(Delta + mu)`-coloring with at most `rem` uncolored edges to a full `(Delta + mu)`-coloring
     in `C_init * (m + 1) + rem * (C_edge * (Delta + n + 1))` oracle steps, returning all scratch
     zeroed and preserving `dictCleanInv dictH K` under `16 * m + cfg.dictCapConst ≤ K`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. General multigraph `Extend-To` specification (Lemma A.9) -/

/-- Constant-parameter footprint, dictionary capacity slack, and Lemma A.9 tail constants for a
general multigraph `Extend-To` implementation (`Vizing/ExtendProg/`). All fields are fixed constants
independent of `n`, `m`, `Δ`, `μ`, `d`. -/
structure MultiExtendToGenCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive capacity headroom for the shared dictionary: `16 * m' + dictCapConst ≤ K`. -/
  dictCapConst : ℕ
  /-- `Construct-U-Fans` denominator `cufDenom ≥ 1` (Lemma A.7; `18` for multigraph `Construct-U-Fans`). -/
  cufDenom : ℕ
  hcuf : 1 ≤ cufDenom
  /-- Per-iteration uncolored-edge decay denominator `D_dec ≥ 2` (Lemma A.9). -/
  D_dec : ℕ
  hD : 2 ≤ D_dec
  /-- `Construct-U-Fans` deterministic constant `constCuf` (Lemma A.7). -/
  constCuf : ℕ
  /-- `Color-U-Fans` expected-time constant `constUf ≥ 1` (multigraph Lemma 10.1). -/
  constUf : ℕ
  hcu : 1 ≤ constUf
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

/-- Induced `ExtendToCfg` for multigraph `Euler-Color` (Lemma A.10), with
`C4 := eulerConstC4Gen cufDenom D_dec constCuf constUf`. -/
def MultiExtendToGenCfg.toExtendToCfg (cfg : MultiExtendToGenCfg) : ExtendToCfg where
  scratchSlope := cfg.scratchSlope
  scratchConst := cfg.scratchConst
  vertArrays := cfg.vertArrays
  dictCapConst := cfg.dictCapConst
  C4 := eulerConstC4Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf
  hC4 := eulerConstC4Gen_pos cfg.hD
  wordN := cfg.wordN
  wordM := cfg.wordM
  wordConst := cfg.wordConst

/-- General separation-logic `OSpec` for multigraph `Extend-To` (Lemma A.9,
`vizing-for-multi.tex:96-105`) with an arbitrary uncolored-edge target
`1 ≤ lam0 < (H.uncolored χ).card`, parameterized by the shared dictionary handle `dictH` and
capacity `K`. -/
def multiExtendToGenOSpec (cfg : MultiExtendToGenCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState (ExtendToInput × ℕ) where
  pre := fun ⟨x, lam0⟩ args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    let μH := H.maxMult
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, μH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        3 ≤ ΔH ∧
        1 ≤ lam0 ∧
        H.IsPartialColoring (ΔH + μH) (colOfList x.es.length x.col) ∧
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
    let μH := H.maxMult
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, μH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring (ΔH + μH) (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)

/-- Full **Lemma A.9** specification required of a multigraph `Extend-To` callee `multiExtP`
(`Vizing/ExtendProg/`): exponential tail
`Pr[costOfO ≥ (1 + δ) · (2 · extendToT0Gen cufDenom D_dec constCuf constUf m' ΔH lam lam0)] ≤ exp(-δ · lam0 / 200)`
under oracle `O : Oracle DS9.DictState` and shared-dictionary capacity `K`. -/
def MultiExtendToGenMeetsTail (cfg : MultiExtendToGenCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (multiExtP : ℕ) : Prop :=
  OMeetsTail O w p multiExtP (multiExtendToGenOSpec cfg K w)
    (fun ⟨x, lam0⟩ _ _ =>
      2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf x.sub.length x.graph.maxDeg
        (x.graph.uncolored (colOfList x.es.length x.col)).card lam0)
    (fun ⟨_, lam0⟩ _ _ => (lam0 : ℝ) / 200)

/-- Any procedure meeting general multigraph Lemma A.9 (`MultiExtendToGenMeetsTail`) automatically
meets multigraph `Euler-Color`'s specialized `MultiExtendToMeetsTail` at `lam0 = ceilDiv m' ΔH`
and `C4 = eulerConstC4Gen cufDenom D_dec constCuf constUf` (via `euler_two_T0_le_alpha_gen`). -/
theorem MultiExtendToGenMeetsTail.toMultiEulerExtendTo {cfg : MultiExtendToGenCfg}
    {K : ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {multiExtP : ℕ}
    (hgen : MultiExtendToGenMeetsTail cfg K O w p multiExtP) :
    MultiExtendToMeetsTail cfg.toExtendToCfg K O w p multiExtP := by
  unfold MultiExtendToGenMeetsTail OMeetsTail at hgen
  unfold MultiExtendToMeetsTail OMeetsTail
  cases hcall : O.call multiExtP with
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
    obtain ⟨⟨hargs', hDs, hKcap, hnd, hsub, hcol, hΔ3, hpart, hlam_gt, hlam_le, hwb⟩, hheap⟩ :=
      Assn.pure_mul_apply.mp h6
    have hΔm : x.graph.maxDeg ≤ x.sub.length := by
      have hcard : x.graph.edges.card = x.sub.length := subEdgeGraph_edges_card hnd hsub
      simpa [hcard] using x.graph.maxDeg_le_card_edges
    have hlam0_pos : 1 ≤ ceilDiv x.sub.length x.graph.maxDeg :=
      ceilDiv_pos (le_trans (by omega) hΔm) (by omega)
    have hpre_gen : (multiExtendToGenOSpec cfg K w).pre
        (x, ceilDiv x.sub.length x.graph.maxDeg) args ds h c := by
      dsimp only [multiExtendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      exact Assn.pure_mul_apply.mpr
        ⟨⟨hargs', hDs, hKcap, hnd, hsub, hcol, hΔ3, hlam0_pos, hpart, hlam_gt, hwb⟩, hheap⟩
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
    obtain ⟨⟨hρ, hds⟩, hspec_pre⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hspec_pre
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨hpure, hheap⟩ := Assn.pure_mul_apply.mp h6
    rcases hpure with ⟨hargs, hDs, hKcap, hnd, hsub, hcol, hΔ3, hpart, hlam_gt, hlam_le, hwb⟩
    have hΔ3' : 3 ≤ ΔH := hΔ3
    have hΔm : ΔH ≤ x.sub.length := by
      have hcard : H.edges.card = x.sub.length := subEdgeGraph_edges_card hnd hsub
      simpa [hcard] using H.maxDeg_le_card_edges
    have hlam0_pos : 1 ≤ lam0 := ceilDiv_pos (le_trans (by omega) hΔm) (by omega)
    have hpre_gen : (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
        (multiExtendToGenOSpec cfg K w).pre (x, lam0) args ds₀) h c := by
      refine Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, ?_⟩
      dsimp only [multiExtendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      exact Assn.pure_mul_apply.mpr
        ⟨⟨hargs, hDs, hKcap, hnd, hsub, hcol, hΔ3, hlam0_pos, hpart, hlam_gt, hwb⟩, hheap⟩
    have htail := htri (x, lam0) args ds₀ st ds h hf c hc hpre_gen hd hin hok hw δ hδ
    have hT0_le :
        2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf x.sub.length ΔH lam lam0 ≤
          eulerAlpha cfg.toExtendToCfg.C4 x.sub.length :=
      euler_two_T0_le_alpha_gen cfg.hD (by omega : 1 ≤ ΔH) hΔm hlam_gt.le hlam_le
    have hbeta_eq : (lam0 : ℝ) / 200 = eulerBeta x.sub.length ΔH := rfl
    rw [hbeta_eq] at htail
    refine le_trans (measure_mono fun ω hω => ?_) htail
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : ENNReal.ofReal ((1 + δ) *
        (2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf
          x.sub.length ΔH lam lam0)) ≤
        ENNReal.ofReal ((1 + δ) * eulerAlpha cfg.toExtendToCfg.C4 x.sub.length) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hT0_le (by linarith))
    have hcost_eq : costOfO O w p body
          (fun o _ ds' => (multiExtendToGenOSpec cfg K w).post (x, lam0) args ds₀ o.value ds')
          st ds hf ω =
        costOfO O w p body
          (fun o _ ds' => (multiExtendToOSpec cfg.toExtendToCfg K w).post x args ds₀ o.value ds')
          st ds hf ω := by
      congr 1
    rw [hcost_eq]
    exact le_trans h1 hω

/-- `extendToT0Gen` is antitone in the target `lam0` for `2 ≤ D_dec` and `1 ≤ lam0₁ ≤ lam0₂`. -/
theorem extendToT0Gen_antitone_lam0 {cufDenom D_dec constCuf constUf m Δ lam lam0₁ lam0₂ : ℕ}
    (hD : 2 ≤ D_dec) (h1 : 1 ≤ lam0₁) (hle : lam0₁ ≤ lam0₂) :
    extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0₂ ≤
      extendToT0Gen cufDenom D_dec constCuf constUf m Δ lam lam0₁ := by
  have hL : (extendToMaxIters D_dec lam lam0₂ : ℝ) ≤ (extendToMaxIters D_dec lam lam0₁ : ℝ) := by
    exact_mod_cast extendToMaxIters_antitone_lam0 hD h1 hle
  unfold extendToT0Gen extendToDetBound
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have h1' : (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0₂ : ℝ) * (m : ℝ) ≤
      (2 * (constCuf : ℝ) + 3) * (extendToMaxIters D_dec lam lam0₁ : ℝ) * (m : ℝ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) hm
  have h2' : (extendToScaleConstGen cufDenom D_dec : ℝ) * (extendToMaxIters D_dec lam lam0₂ : ℝ) *
        ((constUf : ℝ) * (m : ℝ)) ≤
      (extendToScaleConstGen cufDenom D_dec : ℝ) * (extendToMaxIters D_dec lam lam0₁ : ℝ) *
        ((constUf : ℝ) * (m : ℝ)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by positivity)) (by positivity)
  linarith

/-! ### 2. Batch Vizing-chain callees (Lemma 4.2, and Lemma A.3 / Vizing chains in multigraphs, `Vizing/BatchProg/`) -/

/-- Constant-parameter footprint, dictionary capacity slack, and deterministic oracle step
constants for a batch Vizing-chain extension callee (`Vizing/BatchProg/`: `colInit`/`colClear` once in
`O(m)` plus a loop of `vizingExtendEdgeProg` or `multiVizingExtendEdgeProg` in `O(Δ + n)` per
uncolored edge). All fields are fixed constants independent of `n`, `m`, `Δ`, `μ`, `d`. -/
structure VizingBatchExtendCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive capacity headroom for the shared dictionary: `16 * m + dictCapConst ≤ K`. -/
  dictCapConst : ℕ
  /-- One-time setup/teardown cost constant `C_init ≥ 1` (`C_init * (m + 1)`). -/
  C_init : ℕ
  hC_init : 1 ≤ C_init
  /-- Per-uncolored-edge Vizing-chain constant `C_edge ≥ 1` (`C_edge * (Δ + n + 1)`). -/
  C_edge : ℕ
  hC_edge : 1 ≤ C_edge
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

def VizingBatchExtendCfg.edgeScratchSize (cfg : VizingBatchExtendCfg) (m : ℕ) : ℕ :=
  cfg.scratchSlope * m + cfg.scratchConst

def VizingBatchExtendCfg.vertScratchSize (cfg : VizingBatchExtendCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

def VizingBatchExtendCfg.wordBound (cfg : VizingBatchExtendCfg) (n m : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m + cfg.wordConst

/-- Logical input bundle for a batch Vizing extension call on the full graph `(n, es)` with
color array `col` and upper bound `rem` on the number of uncolored edges. -/
structure VizingBatchExtendInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ
  rem : ℕ

/-- Deterministic oracle step cost of a batch Vizing extension call:
`C_init * (m + 1) + rem * (C_edge * (Δ + n + 1))`. -/
def vizingBatchExtendCost (cfg : VizingBatchExtendCfg) (n m Δ rem : ℕ) : ℕ :=
  cfg.C_init * (m + 1) + rem * (cfg.C_edge * (Δ + n + 1))

/-- Separation-logic `OSpec` for simple-graph batch Vizing extension (Lemma C.4 Case 1,
`small-delta.tex:60-62`): `vizingBatchP(edges, n, m, Delta, col, vScr, eScr, dictH)` extends any
partial `(Delta + 1)`-edge coloring with at most `rem` uncolored edges to a full `(Delta + 1)`-edge
coloring, returning all scratch zeroed and preserving `dictCleanInv dictH K`.

Discharged by `Vizing/BatchProg/` (`colInit`/`colGet`/`colClear` + `vizingExtendEdgeProg`). -/
def vizingBatchExtendOSpec (cfg : VizingBatchExtendCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState VizingBatchExtendInput where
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
        (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + 1) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)

/-- Deterministic oracle specification for the simple-graph batch Lemma 4.2 callee `vizingBatchP`
(`Vizing/BatchProg/`): costs `C_init * (m + 1) + rem * (C_edge * (Δ + n + 1))` oracle steps, preserving
`dictCleanInv dictH K`. -/
def VizingBatchExtendMeets (cfg : VizingBatchExtendCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (vizingBatchP : ℕ) : Prop :=
  OMeets O w p vizingBatchP
    ((vizingBatchExtendOSpec cfg K w).withCost fun x _ =>
      vizingBatchExtendCost cfg x.n x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg x.rem)

/-- Separation-logic `OSpec` for multigraph batch Vizing extension (multigraph Lemma C.4 Case 1
and the `n ≤ Δ` bypass, `small-delta.tex:109-123`):
`multiVizingBatchP(edges, n, m, Delta, mu, col, vScr, eScr, dictH)` extends any partial
`(Delta + mu)`-edge coloring of a loopless multigraph with at most `rem` uncolored edges to a full
`(Delta + mu)`-edge coloring, returning all scratch zeroed and preserving `dictCleanInv dictH K`.

Discharged by `Vizing/BatchProg/` (`colInit`/`colGet`/`colClear` in `.multi` mode +
`multiVizingExtendEdgeProg`). -/
def multiVizingBatchExtendOSpec (cfg : VizingBatchExtendCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState VizingBatchExtendInput where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length + cfg.dictCapConst ≤ K ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length x.col) ∧
        (G.uncolored (colOfList x.es.length x.col)).card ≤ x.rem ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsFullColoring (Δ + μ) (colOfList x.es.length col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0)

/-- Deterministic oracle specification for the multigraph batch Vizing-chain callee
(Lemma A.3 and Vizing chains in multigraphs, `vizing-for-multi.tex:41-50`)
`multiVizingBatchP` (`Vizing/BatchProg/`): costs `C_init * (m + 1) + rem * (C_edge * (Δ + n + 1))` oracle
steps, preserving `dictCleanInv dictH K`. -/
def MultiVizingBatchExtendMeets (cfg : VizingBatchExtendCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (multiVizingBatchP : ℕ) : Prop :=
  OMeets O w p multiVizingBatchP
    ((multiVizingBatchExtendOSpec cfg K w).withCost fun x _ =>
      vizingBatchExtendCost cfg x.n x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg x.rem)

end Vizing.AppCProg
