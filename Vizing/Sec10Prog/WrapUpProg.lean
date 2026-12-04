module

public import Vizing.Sec10Prog.WrapUpHelpers
public import Vizing.Final.ProgramCompositions
public import WordRAM.Module
public import WordRAM.Sep.OracleProbSpec
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `Wrap-Up` WordRAM program and Lemma 10.5 (`wrapUpProg`)

Formalizes `Wrap-Up(G, χ)` (Lemma 10.5, `logn.tex:153-167`) as a WordRAM procedure `wrapUpProg`
preserving the static shared-dictionary invariant (`dictCleanInv dictH K`), following the model
`wrapUp` (`Vizing/Final/WrapUp.lean`):

1. If `m = 0`: return `0` immediately (`O(1)` time).
2. Count uncolored edges `lam := countUncolProg(col, m)`. If `lam = 0`: return `0` (`O(m)` time).
3. Compute `lam0 := wrapThresholdProg(n) = 70 * (Nat.log 2 (max n 2) + 1)`.
4. **Phase 1:** if `lam0 < lam`, invoke the `Extend-To` callee (`ExtendToGenMeetsTail`, Lemma 10.2)
   with target `lam0` and shared dictionary handle `dictH`, reducing the uncolored edges to at
   most `lam0`.
5. **Phase 2:** invoke the batch many-edge Lemma 4.2 callee `vizingRemP`
   (`VizingColorRemainingMeets`) once with handle `dictH` to
   color all remaining `≤ lam0` uncolored edges in `O(m + lam0 * (Δ + min m n) + 1) ≤ O(m log n)`
   deterministic oracle steps.

Main exports:
* `WrapUpCfg`, `WrapUpInput`, `wrapUpProg`, `wrapUpOSpec`.
* `wrapUpPhase2Const`, `wrapUpWhpConst`, `wrapUpWhpBudget`.
* `wrapUpProg_det_otri`: deterministic `OTri` bound when `lam ≤ wrapUpProgThreshold n`.
* `wrapUpProg_tail_otriTail`: exponential tail bound `OTriTail` when `wrapUpProgThreshold n < lam`
  (matching `lemma_10_5_whp_arith_gen`).
* `wrapUpProg_omeetsP`: unified `OMeetsP` high-probability specification for every `d : ℕ`
  with failure probability `≤ ((max n 2) ^ (d + 2))⁻¹` (and `0` when `lam ≤ wrapUpProgThreshold n`)
  within `wrapUpWhpConst cfg d * (m * Nat.log 2 (max n 2) + 1)` oracle steps.
* `wrapUpDetMod`, `wrapUpMod`: WordRAM modules for linking.

Departure from the paper: In Phase 2, the paper (`logn.tex:158-166`) colors the remaining
`O(log n)` edges in `O(n)` time each (`O(n log n)` total), which exceeds `O(m log n)` when
`m ≪ n`. Instead, `wrapUpProg` invokes the batch Lemma 4.2 callee `vizingRemP` with per-edge cost
`O(Δ + |P|) ≤ O(Δ + min m n + 1) ≤ O(m)`, keeping the total Phase 2 cost `O(m log n)` for all `m`.
See `corrections/paper.md`, "Lemma 10.5, the last edges".
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Configuration, input, program, and specification -/

/-- Combined configuration for `Wrap-Up` (Phase 1 `Extend-To` + Phase 2 batch Lemma 4.2). -/
structure WrapUpCfg where
  extCfg : ExtendToGenCfg
  vCfg : VizingColorRemainingCfg

def WrapUpCfg.vertArrays (cfg : WrapUpCfg) : ℕ :=
  max cfg.extCfg.vertArrays cfg.vCfg.vertArrays

def WrapUpCfg.vertScratchSize (cfg : WrapUpCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

def WrapUpCfg.edgeScratchSize (cfg : WrapUpCfg) (m : ℕ) : ℕ :=
  max (cfg.extCfg.toExtendToCfg.edgeScratchSize m) (cfg.vCfg.edgeScratchSize m)

def WrapUpCfg.dictCapConst (cfg : WrapUpCfg) : ℕ :=
  max cfg.extCfg.dictCapConst cfg.vCfg.dictCapConst

def WrapUpCfg.wordBound (cfg : WrapUpCfg) (n m : ℕ) : ℕ :=
  max (cfg.extCfg.toExtendToCfg.wordBound n m)
    (max (cfg.vCfg.wordBound n m) (max (wrapUpProgThreshold n) (m + 80)))

/-- Logical input bundle for `wrapUpProg` on the full graph `es` (`sub = List.range m`). -/
structure WrapUpInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  col : List ℕ

/-- **`Wrap-Up(G, χ)` (Lemma 10.5, `logn.tex:153-167`)** as a WordRAM procedure, threading the
shared dictionary handle `dictH` to Phase 1 (`extP`) and Phase 2 (`vizingRemP`). -/
wram_def wrapUpProg (countP threshP extP vizingRemP : ℕ)
    (edges, n, m, sub, Delta, col, vScr, eScr, dictH) {
  if m == 0 {
    return 0
  }
  lam := countP(col, m)
  if lam == 0 {
    return 0
  }
  lam0 := threshP(n)
  if lam0 < lam {
    r1 := extP(edges, n, m, sub, m, Delta, lam0, col, vScr, eScr, dictH)
  }
  r2 := vizingRemP(edges, n, m, Delta, col, vScr, eScr, dictH)
  return 0
}

/-- Separation-logic `OSpec` for `wrapUpProg` (Lemma 10.5) preserving the static shared-dictionary
invariant `dictCleanInv dictH K`. -/
def wrapUpOSpec (cfg : WrapUpCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState WrapUpInput where
  pre x args ds :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let χ := colOfList m x.col
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * m + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧
        x.col.length = m ∧
        G.IsPartialColoring (Δ + 1) χ ∧
        (G.uncolored χ).card ≤ ceilDiv m Δ ∧
        (wrapUpProgThreshold x.n < (G.uncolored χ).card → 3 ≤ Δ) ∧
        cfg.wordBound x.n m < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)
  post x args _ r ds' :=
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = m ∧
        G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)

/-! ### Explicit cost constants -/

/-- Deterministic Phase 2 + overhead constant `constP2` for `wrapUpProg`: covers `countUncol`,
`wrapThreshold`, one batch call to `vizingRemP` on at most `140 * log₂(max n 2)` uncolored edges,
and glue. -/
def wrapUpPhase2Const (vCfg : VizingColorRemainingCfg) : ℕ :=
  2 * vCfg.Cinit + 420 * vCfg.C42 + 400

/-- High-probability budget constant for `wrapUpProg` at confidence parameter `d`. -/
def wrapUpWhpConst (cfg : WrapUpCfg) (d : ℕ) : ℕ :=
  (72 * extendToConst cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf +
    5 * wrapUpPhase2Const cfg.vCfg + 6) * (d + 2)

/-- High-probability step budget for `wrapUpProg` at confidence parameter `d`. -/
def wrapUpWhpBudget (cfg : WrapUpCfg) (d n m : ℕ) : ℕ :=
  wrapUpWhpConst cfg d * (m * Nat.log 2 (max n 2) + 1)

theorem wrapUpDet_le_const (vCfg : VizingColorRemainingCfg) {n m Δ : ℕ}
    (hm : 1 ≤ m) (hΔm : Δ ≤ m) :
    countUncolCost m + wrapThresholdCost n +
      vCfg.cost n m Δ (wrapUpProgThreshold n) + 120 ≤
      wrapUpPhase2Const vCfg * (m * Nat.log 2 (max n 2) + 1) := by
  have hlog1 : 1 ≤ Nat.log 2 (max n 2) := by
    have : 2 ^ 1 ≤ max n 2 := by have := le_max_right n 2; omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr this
  have hthr := wrapUpProgThreshold_le_nat_log n
  have hmlog : m ≤ m * Nat.log 2 (max n 2) := Nat.le_mul_of_pos_right m (by omega)
  have hlogm : Nat.log 2 (max n 2) ≤ m * Nat.log 2 (max n 2) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hinit : vCfg.Cinit * (m + 1) ≤ 2 * vCfg.Cinit * (m * Nat.log 2 (max n 2)) := by
    have h1 : m + 1 ≤ 2 * (m * Nat.log 2 (max n 2)) := by omega
    have h2 := Nat.mul_le_mul_left vCfg.Cinit h1
    have hEq : vCfg.Cinit * (2 * (m * Nat.log 2 (max n 2))) =
        2 * vCfg.Cinit * (m * Nat.log 2 (max n 2)) := by ring
    omega
  have hrem : wrapUpProgThreshold n * (vCfg.C42 * (Δ + min m n + 1)) ≤
      420 * vCfg.C42 * (m * Nat.log 2 (max n 2)) := by
    have hmin : min m n ≤ m := min_le_left m n
    have h3m : Δ + min m n + 1 ≤ 3 * m := by omega
    have hstep1 : vCfg.C42 * (Δ + min m n + 1) ≤ vCfg.C42 * (3 * m) :=
      Nat.mul_le_mul_left _ h3m
    have hstep2 : wrapUpProgThreshold n * (vCfg.C42 * (Δ + min m n + 1)) ≤
        (140 * Nat.log 2 (max n 2)) * (vCfg.C42 * (3 * m)) :=
      Nat.mul_le_mul hthr hstep1
    have hEq : (140 * Nat.log 2 (max n 2)) * (vCfg.C42 * (3 * m)) =
        420 * vCfg.C42 * (m * Nat.log 2 (max n 2)) := by ring
    omega
  unfold countUncolCost wrapThresholdCost VizingColorRemainingCfg.cost wrapUpPhase2Const
  have hlin : (2 * vCfg.Cinit + 420 * vCfg.C42 + 400) * (m * Nat.log 2 (max n 2) + 1) =
      2 * vCfg.Cinit * (m * Nat.log 2 (max n 2)) +
      420 * vCfg.C42 * (m * Nat.log 2 (max n 2)) +
      400 * (m * Nat.log 2 (max n 2)) +
      2 * vCfg.Cinit + 420 * vCfg.C42 + 400 := by ring
  omega

/-! ### Private `ZeroCredit` and graph helpers -/

private theorem zeroCredit_wrapUpPre (cfg : WrapUpCfg) (K w : ℕ)
    (x : WrapUpInput) (args : List ℕ) (ds : DS9.DictState) :
    Assn.ZeroCredit ((wrapUpOSpec cfg K w).pre x args ds) := by
  dsimp only [wrapUpOSpec]
  refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)

private theorem zeroCredit_wrapUpPost (cfg : WrapUpCfg) (K w : ℕ)
    (x : WrapUpInput) (args : List ℕ) (ds₀ : DS9.DictState) (v : ℕ) (ds' : DS9.DictState) :
    Assn.ZeroCredit ((wrapUpOSpec cfg K w).post x args ds₀ v ds') := by
  dsimp only [wrapUpOSpec]
  refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => ?_
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)

private theorem isFullColoring_of_card_uncolored_zero {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {κ : ℕ} {χ : Fin es.length → Option ℕ}
    (hpart : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ χ)
    (h0 : ((EdgeGraph.ofEdgeList es hloop).uncolored χ).card = 0) :
    (EdgeGraph.ofEdgeList es hloop).IsFullColoring κ χ := by
  refine ⟨hpart, fun e he hnone => ?_⟩
  have hmem : e ∈ (EdgeGraph.ofEdgeList es hloop).uncolored χ :=
    EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩
  have hpos : 0 < ((EdgeGraph.ofEdgeList es hloop).uncolored χ).card :=
    Finset.card_pos.mpr ⟨e, hmem⟩
  omega

private theorem subEdgeGraph_range_eq {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    subEdgeGraph es hloop (List.range es.length) = EdgeGraph.ofEdgeList es hloop := by
  have hfin : subFinset es (List.range es.length) = Finset.univ := by
    ext e; simp [mem_subFinset_iff, e.isLt]
  dsimp only [subEdgeGraph, EdgeGraph.restrict, EdgeGraph.ofEdgeList]
  congr 1

private theorem maxDeg_le_length_wrap {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es) :
    (EdgeGraph.ofEdgeList es hloop).maxDeg ≤ es.length := by
  refine Finset.sup_le fun v _ => ?_
  calc (EdgeGraph.ofEdgeList es hloop).deg v
      = ((EdgeGraph.ofEdgeList es hloop).incident v).card := rfl
    _ ≤ (EdgeGraph.ofEdgeList es hloop).edges.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = es.length := by simp [EdgeGraph.ofEdgeList]

private theorem vScr_split_ext (cfg : WrapUpCfg) (vScrP n : ℕ) :
    Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) =
      Assn.list vScrP (List.replicate (cfg.extCfg.toExtendToCfg.vertScratchSize n) 0) *
      Assn.list (vScrP + cfg.extCfg.toExtendToCfg.vertScratchSize n)
        (List.replicate (cfg.vertScratchSize n - cfg.extCfg.toExtendToCfg.vertScratchSize n) 0) :=
  list_replicate_split_le_eq vScrP (Nat.mul_le_mul_right n (le_max_left _ _))

private theorem vScr_split_v (cfg : WrapUpCfg) (vScrP n : ℕ) :
    Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) =
      Assn.list vScrP (List.replicate (cfg.vCfg.vertScratchSize n) 0) *
      Assn.list (vScrP + cfg.vCfg.vertScratchSize n)
        (List.replicate (cfg.vertScratchSize n - cfg.vCfg.vertScratchSize n) 0) :=
  list_replicate_split_le_eq vScrP (Nat.mul_le_mul_right n (le_max_right _ _))

private theorem eScr_split_ext (cfg : WrapUpCfg) (eScrP m : ℕ) :
    Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0) =
      Assn.list eScrP (List.replicate (cfg.extCfg.toExtendToCfg.edgeScratchSize m) 0) *
      Assn.list (eScrP + cfg.extCfg.toExtendToCfg.edgeScratchSize m)
        (List.replicate (cfg.edgeScratchSize m - cfg.extCfg.toExtendToCfg.edgeScratchSize m) 0) :=
  list_replicate_split_le_eq eScrP (le_max_left _ _)

private theorem eScr_split_v (cfg : WrapUpCfg) (eScrP m : ℕ) :
    Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0) =
      Assn.list eScrP (List.replicate (cfg.vCfg.edgeScratchSize m) 0) *
      Assn.list (eScrP + cfg.vCfg.edgeScratchSize m)
        (List.replicate (cfg.edgeScratchSize m - cfg.vCfg.edgeScratchSize m) 0) :=
  list_replicate_split_le_eq eScrP (le_max_right _ _)

/-! ### Deterministic case (`lam ≤ wrapUpProgThreshold n`) -/

private def wrapUpDetOSpec (cfg : WrapUpCfg) (K w : ℕ) :
    OSpec DS9.DictState WrapUpInput where
  pre x args ds :=
    ⌜((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
        wrapUpProgThreshold x.n⌝ *
      (wrapUpOSpec cfg K w).pre x args ds
  post := (wrapUpOSpec cfg K w).post

private theorem wrapUpProg_det_omeets {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f countP threshP extP vizingRemP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (wrapUpProg countP threshP extP vizingRemP))
    (hcnt : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hcnt_no : p.NoOracle O countP)
    (hthr : MeetsPriv w p threshP ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n))
    (hthr_no : p.NoOracle O threshP)
    (hviz : VizingColorRemainingMeets cfg.vCfg K O w p vizingRemP) :
    OMeets O w p f ((wrapUpDetOSpec cfg K w).withCost fun x _ =>
      wrapUpPhase2Const cfg.vCfg * (x.es.length * Nat.log 2 (max x.n 2) + 1)) := by
  have hcntO := hcnt.toOracle hcnt_no
  have hthrO := hthr.toOracle hthr_no
  unfold VizingColorRemainingMeets at hviz
  sep_enter x with hle hDs hKcap hsimp hcol_len hpart hlam_hi hΔ3_imp hwb
  set m := x.es.length
  set G := EdgeGraph.ofEdgeList x.es x.hloop
  set Δ := G.maxDeg
  have hΔm : Δ ≤ m := maxDeg_le_length_wrap x.es x.hloop
  have hKcap_v : 16 * m + cfg.vCfg.dictCapConst ≤ K :=
    le_trans (Nat.add_le_add_left (le_max_right _ _) _) hKcap
  have hwb_v : cfg.vCfg.wordBound x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hwb
  have hwb_thr : wrapUpProgThreshold x.n < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  have hwb_m80 : m + 80 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  sep_step
  · -- `m = 0`: graph has no edges, return `0`
    have hm0 : m = 0 := hcond
    have hfull : G.IsFullColoring (Δ + 1) (colOfList m x.col) := by
      refine ⟨hpart, fun e _ => ?_⟩
      exact absurd e.isLt (by omega)
    sep_run
    have h400 : 400 ≤ wrapUpPhase2Const cfg.vCfg * (x.es.length * Nat.log 2 (max x.n 2) + 1) := by
      have h1 : 400 ≤ wrapUpPhase2Const cfg.vCfg := by unfold wrapUpPhase2Const; omega
      exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
    omega
  · -- `1 ≤ m`
    have hm1 : 1 ≤ m := by omega
    have hdet_le := wrapUpDet_le_const cfg.vCfg (n := x.n) hm1 hΔm
    have hcnt_eq : x.col.count 0 = (G.uncolored (colOfList m x.col)).card :=
      (card_uncolored_ofEdgeList_eq_count_zero hcol_len).symm
    sep_step
    sep_step from x.col with hlam_eq
    sep_step
    · -- `lam = 0`: already fully colored, return `0`
      have hcard0 : (G.uncolored (colOfList m x.col)).card = 0 := by omega
      have hfull := isFullColoring_of_card_uncolored_zero hpart hcard0
      sep_run
      dsimp only [m] at hdet_le
      unfold countUncolCost wrapUpPhase2Const at hdet_le ⊢
      omega
    · -- `1 ≤ lam ≤ lam0`
      sep_step
      sep_step from x.n with hlam0_eq
      sep_step
      · -- `lam0 < lam`: impossible since `lam ≤ lam0`
        exfalso
        have : (G.uncolored (colOfList m x.col)).card ≤ wrapUpProgThreshold x.n := hle
        omega
      · -- `lam ≤ lam0`: skip `extP`, run `vizingRemP` once
        sep_step
        sep_apply (vScr_split_v cfg vScrP x.n)
        sep_apply (eScr_split_v cfg eScrP m)
        sep_step from (⟨x.n, x.es, x.hloop, x.col⟩ : VizingColorRemainingInput)
        sep_apply (vScr_split_v cfg vScrP x.n).symm
        sep_apply (eScr_split_v cfg eScrP m).symm
        sep_run
        have hcost_mono : cfg.vCfg.cost x.n m Δ (G.uncolored (colOfList m x.col)).card ≤
            cfg.vCfg.cost x.n m Δ (wrapUpProgThreshold x.n) :=
          cfg.vCfg.cost_mono_lam hle
        rw [hcol_len]
        dsimp only [m, Δ, G] at hdet_le hcost_mono ⊢
        omega

/-- Deterministic `OTri` bound for `wrapUpProg` when `lam ≤ wrapUpProgThreshold x.n`. -/
theorem wrapUpProg_det_otri {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f countP threshP extP vizingRemP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (wrapUpProg countP threshP extP vizingRemP))
    (hcnt : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hcnt_no : p.NoOracle O countP)
    (hthr : MeetsPriv w p threshP ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n))
    (hthr_no : p.NoOracle O threshP)
    (hviz : VizingColorRemainingMeets cfg.vCfg K O w p vizingRemP)
    (x : WrapUpInput) (args : List ℕ) (ds₀ : DS9.DictState)
    (hle : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
      wrapUpProgThreshold x.n) :
    OTri O w p
      (fun ρ ds =>
        ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
          $ ((wrapUpPhase2Const cfg.vCfg * (x.es.length * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) *
          (wrapUpOSpec cfg K w).pre x args ds₀)
      (wrapUpProg countP threshP extP vizingRemP)
      (fun o _ ds' => (wrapUpOSpec cfg K w).post x args ds₀ o.value ds') := by
  have hm := wrapUpProg_det_omeets (cfg := cfg) (K := K)
    hOf hp hcnt hcnt_no hthr hthr_no hviz
  unfold OMeets at hm
  rw [hOf] at hm
  obtain ⟨body, hproc, ht⟩ := hm
  rw [hp] at hproc; cases hproc
  refine (ht x args ds₀).mono_pre fun ρ ds => ?_
  dsimp only [OSpec.withCost, wrapUpDetOSpec]
  rw [mul_assoc]
  refine Assn.mul_le_mul_of_le le_rfl ?_
  rw [mul_comm ($ _), mul_assoc]
  exact Assn.le_pure_mul hle le_rfl

/-! ### Probabilistic case (`wrapUpProgThreshold n < lam`): `OTriTail` (Lemma 10.5) -/

/-- Helper: `OTri` for the deterministic Phase-2 suffix `r2 := vizingRemP(...); return 0`. -/
private theorem wrapUp_suffix_otri {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {vizingRemP : ℕ}
    (hviz : VizingColorRemainingMeets cfg.vCfg K O w p vizingRemP)
    (x : WrapUpInput) (args : List ℕ) (ds₀ : DS9.DictState)
    {eP sP cP vScrP eScrP dictH lam r1 : ℕ}
    (hargs : args = [eP, x.n, x.es.length, sP, (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg,
      cP, vScrP, eScrP, dictH])
    (hKcap : 16 * x.es.length + cfg.dictCapConst ≤ K)
    (hsimp : (EdgeGraph.ofEdgeList x.es x.hloop).IsSimple)
    (hwb : cfg.wordBound x.n x.es.length < 2 ^ w) :
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let lam0 := wrapUpProgThreshold x.n
    let ρ_after := [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, r1, 0]
    OTri O w p
      (fun ρ ds =>
        $ ((cfg.vCfg.cost x.n m Δ lam0 + 25 : ℕ) : ℤ) *
          (⨆ col' : List ℕ,
            ⌜ρ = argRegs ρ_after ∧ dictCleanInv dictH K ds ∧ col'.length = m ∧
              G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
              (G.uncolored (colOfList m col')).card ≤ lam0⌝ *
            Assn.list eP (edgeCells (toNatEdges x.es)) *
            Assn.list sP (List.range m) *
            Assn.list cP col' *
            Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
            Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)))
      (Stmt.seq (.call 12 vizingRemP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8])
        (.ret (.const 0)))
      (fun o _ ds' => (wrapUpOSpec cfg K w).post x args ds₀ o.value ds') := by
  intro m G Δ lam0 ρ_after
  subst hargs
  unfold VizingColorRemainingMeets at hviz
  have hKcap_v : 16 * m + cfg.vCfg.dictCapConst ≤ K :=
    le_trans (Nat.add_le_add_left (le_max_right _ _) _) hKcap
  have hwb_v : cfg.vCfg.wordBound x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hwb
  have hwb_m80 : m + 80 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  refine (OTri.exists_pre fun col' => OTri.of_oracle fun ds_cur =>
    (OTri.pure_pre
      (φ := dictCleanInv dictH K ds_cur ∧ col'.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
        (G.uncolored (colOfList m col')).card ≤ lam0)
      (P := fun ρ ds => ⌜ρ = argRegs ρ_after ∧ ds = ds_cur⌝ *
        $ ((cfg.vCfg.cost x.n m Δ lam0 + 25 : ℕ) : ℤ) *
        [Assn.list eP (edgeCells (toNatEdges x.es)),
         Assn.list sP (List.range m),
         Assn.list cP col',
         Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0),
         Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)].prod)
      fun ⟨hDs_cur, hlen_cur, hpart_cur, hcard_cur⟩ => ?_).mono_pre
      (P' := fun ρ ds => ⌜ds = ds_cur⌝ *
        (⌜ρ = argRegs ρ_after ∧ dictCleanInv dictH K ds ∧ col'.length = m ∧
            G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
            (G.uncolored (colOfList m col')).card ≤ lam0⌝ *
          $ ((cfg.vCfg.cost x.n m Δ lam0 + 25 : ℕ) : ℤ) *
          [Assn.list eP (edgeCells (toNatEdges x.es)),
           Assn.list sP (List.range m),
           Assn.list cP col',
           Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0),
           Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)].prod))
      fun ρ ds => by
        simp only [mul_assoc]
        exact Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun ⟨hρ, hrest⟩ => by
          subst hds
          exact Assn.le_pure_mul hrest (Assn.le_pure_mul ⟨hρ, rfl⟩ le_rfl)).mono_pre fun ρ ds => ?_
  · change OSE O w p [] ρ_after ds_cur ((cfg.vCfg.cost x.n m Δ lam0 + 25 : ℕ) : ℤ)
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP (List.range m),
       Assn.list cP col',
       Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0),
       Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)]
      _ _
    sep_apply (vScr_split_v cfg vScrP x.n)
    sep_apply (eScr_split_v cfg eScrP m)
    sep_step from (⟨x.n, x.es, x.hloop, col'⟩ : VizingColorRemainingInput)
    sep_apply (vScr_split_v cfg vScrP x.n).symm
    sep_apply (eScr_split_v cfg eScrP m).symm
    sep_run
    have hcost_mono : cfg.vCfg.cost x.n m Δ (G.uncolored (colOfList m col')).card ≤
        cfg.vCfg.cost x.n m Δ lam0 :=
      cfg.vCfg.cost_mono_lam hcard_cur
    dsimp only [m, Δ, G] at hcost_mono ⊢; omega
  · rw [Assn.mul_iSup]
    refine iSup_le fun col'' => Assn.le_iSup_of col'' ?_
    simp only [mul_assoc, mul_left_comm ($ _)]
    refine Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h ?_
    simp only [List.prod_cons, List.prod_nil, mul_one]
    exact le_of_eq (by ac_rfl)

/-- Helper: `OTri` for the four deterministic prefix steps of `wrapUpProg` when `lam0 < lam`. -/
private theorem wrapUp_prefix_otri {cfg : WrapUpCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {countP threshP : ℕ}
    (hcnt : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hcnt_no : p.NoOracle O countP)
    (hthr : MeetsPriv w p threshP ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n))
    (hthr_no : p.NoOracle O threshP)
    (x : WrapUpInput) {eP sP cP vScrP eScrP dictH : ℕ} (ds₀ : DS9.DictState)
    (hcol_len : x.col.length = x.es.length)
    (hgt : wrapUpProgThreshold x.n <
      ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card)
    (hwb : cfg.wordBound x.n x.es.length < 2 ^ w) :
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let lam := (G.uncolored (colOfList m x.col)).card
    let lam0 := wrapUpProgThreshold x.n
    let H := Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)
    let args := [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH]
    let ρ₁ := argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, 0, 0, 0]
    let ρ₂ := argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, 0, 0]
    OTri O w p
      (fun ρ ds => $ (10 : ℤ) * (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H))
      (.cond (.bin .eq (.reg 2) (.const 0)) (.ret (.const 0)) .nop)
      (fun o ρ ds => ⌜o = .normal ∧ ρ = argRegs args ∧ ds = ds₀⌝ * H) ∧
    OTri O w p
      (fun ρ ds => $ ((countUncolCost m + 15 : ℕ) : ℤ) * (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H))
      (.call 9 countP [.reg 5, .reg 2])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * H) ∧
    OTri O w p
      (fun ρ ds => $ (10 : ℤ) * (⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H))
      (.cond (.bin .eq (.reg 9) (.const 0)) (.ret (.const 0)) .nop)
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * H) ∧
    OTri O w p
      (fun ρ ds => $ ((wrapThresholdCost x.n + 15 : ℕ) : ℤ) * (⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H))
      (.call 10 threshP [.reg 1])
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₂ ∧ ds = ds₀⌝ * H) := by
  intro m G Δ lam lam0 H args ρ₁ ρ₂
  have hcntO := hcnt.toOracle hcnt_no
  have hthrO := hthr.toOracle hthr_no
  have hlam0_pos : 1 ≤ lam0 := wrapUpProgThreshold_pos x.n
  have hgt' : lam0 < lam := hgt
  have hlam_pos : 1 ≤ lam := by omega
  have hm_pos : 1 ≤ m := by
    have hcard : lam ≤ m := by
      have : (G.uncolored (colOfList m x.col)).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_univ _
      simpa [Fintype.card_fin, lam] using this
    omega
  have hwb_thr : lam0 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  have hwb_m80 : m + 80 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  have hcnt_eq : x.col.count 0 = lam := (card_uncolored_ofEdgeList_eq_count_zero hcol_len).symm
  have harg_pad : argRegs args = argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, 0, 0, 0, 0] := by
    funext r
    simp only [argRegs, args]
    rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> rfl
  let atoms : List Assn :=
    [Assn.list eP (edgeCells (toNatEdges x.es)), Assn.list sP (List.range m),
     Assn.list cP x.col, Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0),
     Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)]
  have hatoms_eq : atoms.prod = H := by
    simp only [atoms, H, List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Step 1: `if m == 0 { return 0 }`
    have hev1 : EvalsToO O.isPriv w (argRegs args) H (.bin .eq (.reg 2) (.const 0)) 0 := by
      have hm_ne : m ≠ 0 := by omega
      have := EvalsToO.eq (EvalsToO.reg_eq (isPriv := O.isPriv) (w := w) (ρ := argRegs args) (H := H)
        (r := 2) (v := m) (by simp [args, argRegs]))
        (EvalsToO.const (by omega : 0 < 2 ^ w)) (by omega : 1 < 2 ^ w)
      simpa [hm_ne] using this
    have hnop : OTri O w p (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
          $ ((5 : ℤ) - (↑(Expr.bin .eq (.reg 2) (.const 0)).size + 1)) * H)
        .nop (fun o ρ ds => ⌜o = .normal ∧ ρ = argRegs args ∧ ds = ds₀⌝ * H) := by
      refine (OTri.nop (O := O) (w := w) (p := p) (ρ := argRegs args) (ds := ds₀)
        (c := (5 : ℤ) - (↑(Expr.bin .eq (.reg 2) (.const 0)).size + 1)) (H := H)).mono_post fun o ρ ds => ?_
      have h0 : (5 : ℤ) - (↑(Expr.bin .eq (.reg 2) (.const 0)).size + 1) - 1 = 0 := by
        simp only [Expr.size]; norm_num
      rw [h0, Assn.credits_zero, mul_one]
    have h1 := (OTri.cond (O := O) (w := w) (p := p) (c := (5 : ℤ)) (s := .ret (.const 0)) hev1
      (fun h => absurd rfl h) (fun _ => hnop)).gc_pre
    exact h1.mono_pre fun ρ ds => by
      have h10 : ($ (10 : ℤ) : Assn) ≤ $ (5 : ℤ) * Assn.gc := by
        rw [show (10 : ℤ) = 5 + 5 by norm_num, Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by norm_num))
      calc $ (10 : ℤ) * (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H)
          ≤ ($ (5 : ℤ) * Assn.gc) * (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H) :=
            Assn.mul_le_mul_of_le h10 le_rfl
        _ = ⌜ρ = argRegs args ∧ ds = ds₀⌝ * $ (5 : ℤ) * H * Assn.gc := by ac_rfl
  · -- Step 2: `lam := countP(col, m)`
    have h2 : OSE O w p [] [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, 0, 0, 0, 0] ds₀
        ((countUncolCost m + 15 : ℕ) : ℤ) atoms
        (.call 9 countP [.reg 5, .reg 2])
        (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * H) := by
      sep_step from x.col
      · rw [show (Assn.list eP (edgeCells (toNatEdges x.es)) *
            (Assn.list sP (List.range x.es.length) *
              (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                (Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.es.length) 0) *
                  Assn.list cP x.col))) : Assn) = H by dsimp only [H, m]; ac_rfl, mul_comm]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by rw [hcol_len]; dsimp only [m]; omega))
      · simp_all [ρ₁]
    exact h2.mono_pre fun ρ ds => by
      rw [harg_pad, hatoms_eq, mul_assoc, mul_left_comm ($ _), ← mul_assoc]
  · -- Step 3: `if lam == 0 { return 0 }`
    have hev3 : EvalsToO O.isPriv w ρ₁ H (.bin .eq (.reg 9) (.const 0)) 0 := by
      have hlam_ne : lam ≠ 0 := by omega
      have := EvalsToO.eq (EvalsToO.reg_eq (isPriv := O.isPriv) (w := w) (ρ := ρ₁) (H := H)
        (r := 9) (v := lam) (by simp [ρ₁, argRegs]))
        (EvalsToO.const (by omega : 0 < 2 ^ w)) (by omega : 1 < 2 ^ w)
      simpa [hlam_ne] using this
    have hnop : OTri O w p (fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ *
          $ ((5 : ℤ) - (↑(Expr.bin .eq (.reg 9) (.const 0)).size + 1)) * H)
        .nop (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₁ ∧ ds = ds₀⌝ * H) := by
      refine (OTri.nop (O := O) (w := w) (p := p) (ρ := ρ₁) (ds := ds₀)
        (c := (5 : ℤ) - (↑(Expr.bin .eq (.reg 9) (.const 0)).size + 1)) (H := H)).mono_post fun o ρ ds => ?_
      have h0 : (5 : ℤ) - (↑(Expr.bin .eq (.reg 9) (.const 0)).size + 1) - 1 = 0 := by
        simp only [Expr.size]; norm_num
      rw [h0, Assn.credits_zero, mul_one]
    have h3 := (OTri.cond (O := O) (w := w) (p := p) (c := (5 : ℤ)) (s := .ret (.const 0)) hev3
      (fun h => absurd rfl h) (fun _ => hnop)).gc_pre
    exact h3.mono_pre fun ρ ds => by
      have h10 : ($ (10 : ℤ) : Assn) ≤ $ (5 : ℤ) * Assn.gc := by
        rw [show (10 : ℤ) = 5 + 5 by norm_num, Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by norm_num))
      calc $ (10 : ℤ) * (⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H)
          ≤ ($ (5 : ℤ) * Assn.gc) * (⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H) :=
            Assn.mul_le_mul_of_le h10 le_rfl
        _ = ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * $ (5 : ℤ) * H * Assn.gc := by ac_rfl
  · -- Step 4: `lam0 := threshP(n)`
    have h4 : OSE O w p [] [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, 0, 0, 0] ds₀
        ((wrapThresholdCost x.n + 15 : ℕ) : ℤ) atoms
        (.call 10 threshP [.reg 1])
        (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₂ ∧ ds = ds₀⌝ * H) := by
      sep_step from x.n
      · rw [show (Assn.list eP (edgeCells (toNatEdges x.es)) *
            (Assn.list sP (List.range m) *
              (Assn.list cP x.col *
                (Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
                  Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)))) : Assn) = H by
            dsimp only [H]; ac_rfl, mul_comm]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by norm_num))
      · simp_all [ρ₂, lam0]
    exact h4.mono_pre fun ρ ds => by
      rw [hatoms_eq, mul_assoc, mul_left_comm ($ _), ← mul_assoc]

/-- Helper: Step 5 (`if lam0 < lam { r1 := extP(...) }`) `OTriTail` for `wrapUpProg`. -/
private theorem wrapUp_phase1_otriTail {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {extP : ℕ}
    (hext : ExtendToGenMeetsTail cfg.extCfg K O w p extP)
    (x : WrapUpInput) (ds₀ : DS9.DictState)
    {eP sP cP vScrP eScrP dictH : ℕ}
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * x.es.length + cfg.dictCapConst ≤ K)
    (hsimp : (EdgeGraph.ofEdgeList x.es x.hloop).IsSimple)
    (hcol_len : x.col.length = x.es.length)
    (hpart : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) (colOfList x.es.length x.col))
    (hΔ3 : 3 ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hgt : wrapUpProgThreshold x.n <
      ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card)
    (hwb : cfg.wordBound x.n x.es.length < 2 ^ w) :
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let lam := (G.uncolored (colOfList m x.col)).card
    let lam0 := wrapUpProgThreshold x.n
    let H := Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)
    let ρ₂ := argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, 0, 0]
    OTriTail O w p (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H)
      (.cond (.bin .lt (.reg 10) (.reg 9))
        (.call 11 extP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 10,
          .reg 5, .reg 6, .reg 7, .reg 8])
        .nop)
      (fun o ρ ds =>
        ⨆ r1 : ℕ, ⨆ col' : List ℕ,
          ⌜o = .normal ∧ ρ = argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, r1, 0] ∧
            dictCleanInv dictH K ds ∧ col'.length = m ∧
            G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
            (G.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP (List.range m) *
          Assn.list cP col' *
          Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
          Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0))
      (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 + 20)
      ((lam0 : ℝ) / 200) := by
  intro m G Δ lam lam0 H ρ₂
  have hlam0_pos : 1 ≤ lam0 := wrapUpProgThreshold_pos x.n
  have hgt' : lam0 < lam := hgt
  have hKcap_ext : 16 * m + cfg.extCfg.dictCapConst ≤ K :=
    le_trans (Nat.add_le_add_left (le_max_left _ _) _) hKcap
  have hwb_ext : cfg.extCfg.toExtendToCfg.wordBound x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_max_left _ _) hwb
  have hwb_m80 : m + 80 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hwb
  set xExt : ExtendToInput := ⟨x.n, x.es, x.hloop, List.range m, x.col⟩
  have hxG : xExt.graph = G := subEdgeGraph_range_eq x.es x.hloop
  set F_ext : Assn :=
    Assn.list (vScrP + cfg.extCfg.toExtendToCfg.vertScratchSize x.n)
      (List.replicate (cfg.vertScratchSize x.n - cfg.extCfg.toExtendToCfg.vertScratchSize x.n) 0) *
    Assn.list (eScrP + cfg.extCfg.toExtendToCfg.edgeScratchSize m)
      (List.replicate (cfg.edgeScratchSize m - cfg.extCfg.toExtendToCfg.edgeScratchSize m) 0)
  have hF_zc : Assn.ZeroCredit F_ext :=
    Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)
  set extArgs := [eP, x.n, m, sP, m, Δ, lam0, cP, vScrP, eScrP, dictH]
  have hH_le_ext : H ≤ (extendToGenOSpec cfg.extCfg K w).pre (xExt, lam0) extArgs ds₀ * F_ext := by
    dsimp only [extendToGenOSpec]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
      (Assn.le_iSup_of cP (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
        (Assn.le_iSup_of dictH le_rfl)))))) le_rfl)
    have hpure : extArgs = [eP, xExt.n, xExt.es.length, sP, xExt.sub.length, xExt.graph.maxDeg,
        lam0, cP, vScrP, eScrP, dictH] ∧ dictCleanInv dictH K ds₀ ∧
        16 * xExt.sub.length + cfg.extCfg.dictCapConst ≤ K ∧ xExt.sub.Nodup ∧
        (∀ e ∈ xExt.sub, e < xExt.es.length) ∧ xExt.col.length = xExt.es.length ∧
        xExt.graph.IsSimple ∧ 3 ≤ xExt.graph.maxDeg ∧ 1 ≤ lam0 ∧
        xExt.graph.IsPartialColoring (xExt.graph.maxDeg + 1) (colOfList xExt.es.length xExt.col) ∧
        lam0 < (xExt.graph.uncolored (colOfList xExt.es.length xExt.col)).card ∧
        cfg.extCfg.toExtendToCfg.wordBound xExt.n xExt.es.length < 2 ^ w :=
      ⟨by simp [extArgs, xExt, hxG, Δ, m], hDs, by simpa [xExt, m] using hKcap_ext, List.nodup_range,
        fun e he => List.mem_range.1 he, hcol_len, hxG ▸ hsimp, hxG ▸ hΔ3, hlam0_pos,
        hxG ▸ hpart, hxG ▸ hgt, hwb_ext⟩
    have hsplit : H =
        (Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
          Assn.list cP x.col *
          Assn.list vScrP (List.replicate (cfg.extCfg.toExtendToCfg.vertScratchSize x.n) 0) *
          Assn.list eScrP (List.replicate (cfg.extCfg.toExtendToCfg.edgeScratchSize m) 0)) * F_ext := by
      dsimp only [H, F_ext]
      rw [vScr_split_ext cfg vScrP x.n, eScr_split_ext cfg eScrP m]
      ac_rfl
    rw [hsplit]
    refine Assn.mul_le_mul_of_le ?_ le_rfl
    simp only [mul_assoc]
    exact Assn.le_pure_mul hpure (by dsimp only [xExt]; rw [List.length_range])
  have hev_ext : EvalsArgsO O.isPriv w ρ₂
      ((extendToGenOSpec cfg.extCfg K w).pre (xExt, lam0) extArgs ds₀ * F_ext)
      [.reg 0, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 10, .reg 5, .reg 6, .reg 7, .reg 8]
      extArgs :=
    EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
    (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, argRegs]))
      EvalsArgsO.nil))))))))))
  have hcall_ext := (OTriTail.call (r := 11) hext hF_zc hev_ext).mono_pre
    (P' := fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H) fun ρ ds =>
      Assn.mul_le_mul_of_le le_rfl hH_le_ext
  have hev_lt : ∀ ρ ds, EvalsToO O.isPriv w ρ (⌜ρ = ρ₂ ∧ ds = ds₀⌝ * H)
      (.bin .lt (.reg 10) (.reg 9)) 1 := fun ρ ds => by
    intro st h c hρ hH _ _
    obtain ⟨_, _, _, _, _, rfl, rfl, ⟨_, _, _, _, _, rfl, rfl, ⟨⟨hρ2, _⟩, _, _⟩, _⟩, _⟩ := hH
    have hw1 : 1 < 2 ^ w := by omega
    simp only [Expr.evalOut, BinOp.eval, hρ, hρ2, ρ₂, argRegs, List.getD, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.getD_some, hgt', hw1, ↓reduceIte]
  have hcond_ext := OTriTail.cond (s₂ := .nop) hev_lt (fun _ => hcall_ext) (fun h => absurd h (by norm_num))
  refine (hcond_ext.mono_post fun o ρ ds => iSup_le fun r1 => ?_).mono_bound ?_ le_rfl
  · dsimp only [extendToGenOSpec]
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun eP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun sP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun cP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun vScrP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun eScrP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun dictH' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun col' => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => Assn.pure_mul_le.mpr fun hpost => ?_
    rcases hpost with ⟨hextA, hDs', hAgr, hpart', hcard'⟩
    have hptr : eP' = eP ∧ sP' = sP ∧ cP' = cP ∧ vScrP' = vScrP ∧ eScrP' = eScrP ∧ dictH' = dictH := by
      simp only [extArgs, xExt, List.cons.injEq, and_true] at hextA
      exact ⟨hextA.1.symm, hextA.2.2.2.1.symm, hextA.2.2.2.2.2.2.2.1.symm,
        hextA.2.2.2.2.2.2.2.2.1.symm, hextA.2.2.2.2.2.2.2.2.2.1.symm,
        hextA.2.2.2.2.2.2.2.2.2.2.symm⟩
    rcases hptr with ⟨heP', hsP', hcP', hvScrP', heScrP', hdictH'⟩
    rw [hdictH'] at hDs'
    rw [heP', hsP', hcP', hvScrP', heScrP']
    have hupd : Function.update ρ₂ 11 r1 =
        argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, r1, 0] := by
      funext r
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
        simp [ρ₂, argRegs, Function.update]
    have hcol'_len : col'.length = m := hAgr.1.symm.trans hcol_len
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.le_iSup_of r1 (Assn.le_iSup_of col' ?_)
    have hrejoin : Assn.list eP (edgeCells (toNatEdges x.es)) *
        (Assn.list sP (List.range m) * (Assn.list cP col' *
          (Assn.list vScrP (List.replicate (cfg.extCfg.toExtendToCfg.vertScratchSize x.n) 0) *
            (Assn.list eScrP (List.replicate (cfg.extCfg.toExtendToCfg.edgeScratchSize m) 0) *
              F_ext)))) =
        Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
        Assn.list cP col' * Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
        Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0) := by
      dsimp only [F_ext]
      rw [vScr_split_ext cfg vScrP x.n, eScr_split_ext cfg eScrP m]
      ac_rfl
    dsimp only [xExt] at hrejoin ⊢
    rw [List.length_range, hrejoin]
    simp only [mul_assoc]
    have hpart'' : G.IsPartialColoring (Δ + 1) (colOfList m col') := by
      dsimp only [Δ]; rw [← hxG]; exact hpart'
    have hcard'' : (G.uncolored (colOfList m col')).card ≤ lam0 := by
      rw [← hxG]; exact hcard'
    exact Assn.le_pure_mul ⟨ho, hρ.trans hupd, hDs', hcol'_len, hpart'', hcard''⟩ le_rfl
  · have hα_eq : extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf
        xExt.sub.length xExt.graph.maxDeg
        (xExt.graph.uncolored (colOfList xExt.es.length xExt.col)).card lam0 =
        extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 := by
      simp [xExt, hxG, Δ, lam, m]
    dsimp only [argsSize, Expr.size]
    rw [hα_eq]
    push_cast; linarith

/-- **Lemma 10.5 (`Wrap-Up`, `logn.tex:153-167`) exponential tail bound (`OTriTail`)** when
`wrapUpProgThreshold x.n < lam`:
for every `δ > 0`,
`Pr[costOfO ≥ (1 + δ) * (2 * extendToT0 ... lam lam0 + wrapUpPhase2Const cfg.vCfg * (m * log₂(max n 2) + 1))] ≤ exp(-δ * lam0 / 200)`. -/
theorem wrapUpProg_tail_otriTail {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {countP threshP extP vizingRemP : ℕ}
    (hcnt : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hcnt_no : p.NoOracle O countP)
    (hthr : MeetsPriv w p threshP ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n))
    (hthr_no : p.NoOracle O threshP)
    (hext : ExtendToGenMeetsTail cfg.extCfg K O w p extP)
    (hviz : VizingColorRemainingMeets cfg.vCfg K O w p vizingRemP)
    (x : WrapUpInput) (args : List ℕ) (ds₀ : DS9.DictState)
    (hgt : wrapUpProgThreshold x.n <
      ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card) :
    let m := x.es.length
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let lam := (G.uncolored (colOfList m x.col)).card
    let lam0 := wrapUpProgThreshold x.n
    OTriTail O w p
      (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ * (wrapUpOSpec cfg K w).pre x args ds₀)
      (wrapUpProg countP threshP extP vizingRemP)
      (fun o _ ds' => (wrapUpOSpec cfg K w).post x args ds₀ o.value ds')
      (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 +
        ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℝ))
      ((lam0 : ℝ) / 200) := by
  intro m G Δ lam lam0
  refine (OTriTail.exists_pre fun eP => OTriTail.exists_pre fun sP =>
    OTriTail.exists_pre fun cP => OTriTail.exists_pre fun vScrP =>
    OTriTail.exists_pre fun eScrP => OTriTail.exists_pre fun dictH =>
    OTriTail.pure_pre
      (φ := args = [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m + cfg.dictCapConst ≤ K ∧
        G.IsSimple ∧ x.col.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ ceilDiv m Δ ∧
        (wrapUpProgThreshold x.n < (G.uncolored (colOfList m x.col)).card → 3 ≤ Δ) ∧
        cfg.wordBound x.n m < 2 ^ w)
      (P := fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
         Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)))
      fun ⟨hargs, hDs, hKcap, hsimp, hcol_len, hpart, hlam_hi, hΔ3_imp, hwb⟩ => ?_).mono_pre
      fun ρ ds => by
    dsimp only [wrapUpOSpec]
    rw [Assn.mul_iSup]; refine iSup_le fun eP => Assn.le_iSup_of eP ?_
    rw [Assn.mul_iSup]; refine iSup_le fun sP => Assn.le_iSup_of sP ?_
    rw [Assn.mul_iSup]; refine iSup_le fun cP => Assn.le_iSup_of cP ?_
    rw [Assn.mul_iSup]; refine iSup_le fun vScrP => Assn.le_iSup_of vScrP ?_
    rw [Assn.mul_iSup]; refine iSup_le fun eScrP => Assn.le_iSup_of eScrP ?_
    rw [Assn.mul_iSup]; refine iSup_le fun dictH => Assn.le_iSup_of dictH ?_
    simp only [mul_assoc]
    rw [mul_left_comm (⌜ρ = argRegs args ∧ ds = ds₀⌝)]
  set H : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP (List.range m) *
    Assn.list cP x.col *
    Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
    Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)
  have hH_zc : Assn.ZeroCredit H :=
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hΔ3 : 3 ≤ Δ := hΔ3_imp hgt
  have hΔm : Δ ≤ m := maxDeg_le_length_wrap x.es x.hloop
  have hlam0_pos : 1 ≤ lam0 := wrapUpProgThreshold_pos x.n
  have hm_pos : 1 ≤ m := by
    have hcard : lam ≤ m := by
      have : (G.uncolored (colOfList m x.col)).card ≤ (Finset.univ : Finset (Fin m)).card :=
        Finset.card_le_univ _
      simpa [Fintype.card_fin, lam] using this
    have hgt' : lam0 < lam := hgt
    omega
  obtain ⟨hs1, hs2, hs3, hs4⟩ :=
    wrapUp_prefix_otri (cfg := cfg) (dictH := dictH) hcnt hcnt_no hthr hthr_no x ds₀ hcol_len hgt hwb
  set ρ₁ := argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, 0, 0, 0]
  set ρ₂ := argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, 0, 0]
  have hcond_ext' := wrapUp_phase1_otriTail (cfg := cfg) (K := K)
    (eP := eP) (sP := sP) (cP := cP) (vScrP := vScrP) (eScrP := eScrP) (dictH := dictH)
    hext x ds₀ hDs hKcap hsimp hcol_len hpart hΔ3 hgt hwb
  set R_mid : Outcome → Regs → DS9.DictState → Assn := fun o ρ ds =>
    ⨆ r1 : ℕ, ⨆ col' : List ℕ,
      ⌜o = .normal ∧ ρ = argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH, lam, lam0, r1, 0] ∧
        dictCleanInv dictH K ds ∧ col'.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m col') ∧
        (G.uncolored (colOfList m col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize m) 0)
  have hsuf : OTri O w p
      (fun ρ ds => $ ((cfg.vCfg.cost x.n m Δ lam0 + 25 : ℕ) : ℤ) * R_mid .normal ρ ds)
      (Stmt.seq (.call 12 vizingRemP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 8])
        (.ret (.const 0)))
      (fun o _ ds' => (wrapUpOSpec cfg K w).post x args ds₀ o.value ds') := by
    refine (OTri.exists_pre fun r1 =>
      wrapUp_suffix_otri (cfg := cfg) (K := K) hviz x args ds₀ hargs hKcap hsimp hwb
        (lam := lam) (r1 := r1)).mono_pre fun ρ ds => ?_
    dsimp only [R_mid]
    rw [Assn.mul_iSup]
    refine iSup_le fun r1 => Assn.le_iSup_of r1 ?_
    rw [Assn.mul_iSup, Assn.mul_iSup]
    refine iSup_le fun col' => Assn.le_iSup_of col' ?_
    simp only [mul_assoc, mul_left_comm ($ _)]
    exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul ⟨h.2.1, h.2.2⟩ le_rfl
  have hT0_nn : 0 ≤ 2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 := by
    unfold extendToT0 extendToT0Gen extendToDetBound; positivity
  have h56 := OTriTail.seq_det_right (by linarith) hcond_ext' hsuf
    (fun o _ ds' => zeroCredit_wrapUpPost cfg K w x args ds₀ o.value ds')
    (fun v ρ ds => by
      refine iSup_le fun r1 => iSup_le fun col' => ?_
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp))
  have hzc_norm : ∀ (ρ_t : Regs) (o : Outcome) (ρ : Regs) (ds : DS9.DictState),
      Assn.ZeroCredit (⌜o = .normal ∧ ρ = ρ_t ∧ ds = ds₀⌝ * H) :=
    fun _ _ _ _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) hH_zc
  have hret_abs : ∀ (ρ_t : Regs) (v : ℕ) (ρ : Regs) (ds : DS9.DictState),
      ⌜Outcome.returned v = .normal ∧ ρ = ρ_t ∧ ds = ds₀⌝ * H ≤
        (wrapUpOSpec cfg K w).post x args ds₀ (Outcome.returned v).value ds * Assn.gc :=
    fun _ _ _ _ => Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
  have h456 := OTriTail.seq_det_left (by positivity) hs4 (hzc_norm ρ₂)
    (h56.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
    (hret_abs ρ₂)
  have h3456 := OTriTail.seq_det_left (by positivity) hs3 (hzc_norm ρ₁)
    (h456.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
    (hret_abs ρ₁)
  have h23456 := OTriTail.seq_det_left (by positivity) hs2 (hzc_norm ρ₁)
    (h3456.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
    (hret_abs ρ₁)
  have h123456 := OTriTail.seq_det_left (by positivity) hs1
    (hzc_norm (argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH]))
    (h23456.mono_pre fun ρ ds => Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
    (hret_abs (argRegs [eP, x.n, m, sP, Δ, cP, vScrP, eScrP, dictH]))
  refine (h123456.mono_pre fun ρ ds => by rw [hargs]).mono_bound ?_ le_rfl
  have hdet_le : ((countUncolCost m + wrapThresholdCost x.n +
      cfg.vCfg.cost x.n m Δ lam0 + 120 : ℕ) : ℝ) ≤
      ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℝ) := by
    exact_mod_cast wrapUpDet_le_const cfg.vCfg (n := x.n) hm_pos hΔm
  push_cast at hdet_le ⊢
  linarith

/-! ### Unified `OMeetsP` high-probability specification (Lemma 10.5) -/

/-- **Lemma 10.5 (`Wrap-Up`, `logn.tex:153-167`) unified `OMeetsP` specification:**
for every confidence parameter `d : ℕ`, `wrapUpProg` extends any partial `(Δ + 1)`-edge coloring
with `lam ≤ ceilDiv m Δ` uncolored edges to a full `(Δ + 1)`-edge coloring within
`wrapUpWhpBudget cfg d n m = wrapUpWhpConst cfg d * (m * Nat.log 2 (max n 2) + 1)` oracle steps,
failing with probability at most `(((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹` (and `0` whenever
`lam ≤ wrapUpProgThreshold n`, in particular whenever `Δ ≤ 2`).

Departure from the paper: Phase 2 uses Lemma 4.2's `O(Δ + |P|) ≤ O(Δ + min m n + 1)` per-edge
bound instead of the paper's `O(n)` per edge, yielding `O(m log n)` total time even when `m ≪ n`.
See `corrections/paper.md`, "Lemma 10.5, the last edges". -/
theorem wrapUpProg_omeetsP {cfg : WrapUpCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f countP threshP extP vizingRemP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (wrapUpProg countP threshP extP vizingRemP))
    (hcnt : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hcnt_no : p.NoOracle O countP)
    (hthr : MeetsPriv w p threshP ((wrapThresholdSpec w).withCost fun n _ => wrapThresholdCost n))
    (hthr_no : p.NoOracle O threshP)
    (hext : ExtendToGenMeetsTail cfg.extCfg K O w p extP)
    (hviz : VizingColorRemainingMeets cfg.vCfg K O w p vizingRemP)
    (d : ℕ) :
    OMeetsP O w p f
      ((wrapUpOSpec cfg K w).withCost fun x _ => wrapUpWhpBudget cfg d x.n x.es.length)
      (fun x _ _ =>
        if ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
            wrapUpProgThreshold x.n then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := by
  refine OMeetsP.of_body hOf hp fun x args ds₀ => ?_
  set m := x.es.length
  set G := EdgeGraph.ofEdgeList x.es x.hloop
  set Δ := G.maxDeg
  set lam := (G.uncolored (colOfList m x.col)).card
  set lam0 := wrapUpProgThreshold x.n
  by_cases hle : lam ≤ lam0
  · simp only [hle, ↓reduceIte]
    have hdet := wrapUpProg_det_otri (cfg := cfg) (K := K)
      hOf hp hcnt hcnt_no hthr hthr_no hviz x args ds₀ hle
    refine (OTriP.of_otri hdet).gc_pre.mono_pre fun ρ ds => ?_
    dsimp only [OSpec.withCost]
    have hB_le : wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) ≤
        wrapUpWhpBudget cfg d x.n m := by
      unfold wrapUpWhpBudget wrapUpWhpConst
      have : wrapUpPhase2Const cfg.vCfg ≤
          (72 * extendToConst cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf +
            5 * wrapUpPhase2Const cfg.vCfg + 6) * (d + 2) := by
        have : 5 * wrapUpPhase2Const cfg.vCfg * 2 ≤
            (72 * extendToConst cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf +
              5 * wrapUpPhase2Const cfg.vCfg + 6) * (d + 2) :=
          Nat.mul_le_mul (by omega) (by omega)
        omega
      exact Nat.mul_le_mul_right _ this
    have hcred : ($ ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ) : Assn) ≤
        $ ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * Assn.gc := by
      rw [show ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ) =
          ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) +
          ((wrapUpWhpBudget cfg d x.n m -
            wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) by omega,
        Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    calc ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
          ((wrapUpOSpec cfg K w).pre x args ds₀ * $ ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ))
        ≤ ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
          ((wrapUpOSpec cfg K w).pre x args ds₀ *
            ($ ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * Assn.gc)) :=
          Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le le_rfl hcred)
      _ = ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
            $ ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) *
            (wrapUpOSpec cfg K w).pre x args ds₀ * Assn.gc := by ac_rfl
  · simp only [hle, ↓reduceIte]
    have hgt : lam0 < lam := by omega
    have htail := wrapUpProg_tail_otriTail (cfg := cfg) (K := K)
      hcnt hcnt_no hthr hthr_no hext hviz x args ds₀ hgt
    refine (OTriP.pure_pre
      (φ := G.IsSimple ∧ 3 ≤ Δ ∧ lam ≤ ceilDiv m Δ)
      (P := fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        ((wrapUpOSpec cfg K w).withCost fun x _ => wrapUpWhpBudget cfg d x.n x.es.length).pre x args ds₀)
      fun ⟨hsimp, hΔ3, hlam_hi⟩ => ?_).mono_pre fun ρ ds => ?_
    · have hΔm : Δ ≤ m := maxDeg_le_length_wrap x.es x.hloop
      have hmn : m ≤ x.n * x.n := by
        have hinj : Function.Injective (fun e : Fin m => x.es[e.1]) := fun e₁ e₂ heq => by
          apply hsimp e₁ (by simp [G, EdgeGraph.ofEdgeList]) e₂ (by simp [G, EdgeGraph.ofEdgeList])
          simp [G, EdgeGraph.ofEdgeList, heq]
        have hle_card := Fintype.card_le_of_injective _ hinj
        simpa [Fintype.card_fin, Fintype.card_prod] using hle_card
      have hthr_le : wrapUpThreshold x.n ≤ lam0 := wrapUpThreshold_le_progThreshold x.n
      have hlam_gt_model : wrapUpThreshold x.n < lam := lt_of_le_of_lt hthr_le hgt
      have harith := lemma_10_5_whp_arith_gen
        (D_dec := cfg.extCfg.D_dec) (constCuf := cfg.extCfg.constCuf)
        (constUf := cfg.extCfg.constUf) (constP2 := wrapUpPhase2Const cfg.vCfg)
        (d := d) cfg.extCfg.hD (by omega : 1 ≤ Δ) hΔm hmn hlam_hi hlam_gt_model
      set δ : ℝ := 2 * ((d + 2 : ℕ) : ℝ)
      have hT0_anti :
          extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 ≤
          extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam (wrapUpThreshold x.n) :=
        extendToT0_antitone_lam0 cfg.extCfg.hD (wrapUpThreshold_pos x.n) hthr_le
      have hbudget_le : (1 + δ) *
          (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0 +
            ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℝ)) ≤
          ((wrapUpWhpBudget cfg d x.n m + 1 : ℕ) : ℝ) := by
        set M : ℝ := ((m * Nat.log 2 (max x.n 2) + 1 : ℕ) : ℝ)
        set P2 : ℝ := ((wrapUpPhase2Const cfg.vCfg : ℕ) : ℝ)
        set Cext : ℝ := ((extendToConst cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf : ℕ) : ℝ)
        set D : ℝ := ((d + 2 : ℕ) : ℝ)
        have hM_ge1 : (1 : ℝ) ≤ M := by
          dsimp only [M]; exact_mod_cast (by omega : 1 ≤ m * Nat.log 2 (max x.n 2) + 1)
        have hP2_nn : (0 : ℝ) ≤ P2 := Nat.cast_nonneg _
        have hD_ge2 : (2 : ℝ) ≤ D := by
          dsimp only [D]; exact_mod_cast (by omega : 2 ≤ d + 2)
        have h1 : (1 + δ) * (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam lam0) ≤
            (1 + δ) * (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam (wrapUpThreshold x.n)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT0_anti (by norm_num)) (by positivity)
        have h2 : (1 + δ) * (2 * extendToT0 cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf m Δ lam (wrapUpThreshold x.n)) ≤
            (72 * Cext * D + P2 + 1) * M := by
          have hraw := harith.2.2
          have hP2M_eq : ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℝ) = P2 * M := by
            dsimp only [P2, M]; push_cast; rfl
          have hRHS_eq : ((72 * extendToConst cfg.extCfg.D_dec cfg.extCfg.constCuf cfg.extCfg.constUf * (d + 2) +
              wrapUpPhase2Const cfg.vCfg + 1 : ℕ) : ℝ) = 72 * Cext * D + P2 + 1 := by
            dsimp only [Cext, D, P2]; push_cast; rfl
          rw [hP2M_eq, hRHS_eq] at hraw
          have hP2M_nn : (0 : ℝ) ≤ P2 * M := mul_nonneg hP2_nn (by linarith)
          linarith
        have hδ_le : 1 + δ ≤ 3 * D := by dsimp only [δ, D]; linarith
        have h3 : (1 + δ) * (P2 * M) ≤ 3 * D * (P2 * M) :=
          mul_le_mul_of_nonneg_right hδ_le (mul_nonneg hP2_nn (by linarith))
        have hcoef : (72 * Cext * D + P2 + 1) + 3 * D * P2 ≤ (72 * Cext + 5 * P2 + 6) * D := by
          nlinarith
        have h4 : ((72 * Cext * D + P2 + 1) + 3 * D * P2) * M ≤ ((72 * Cext + 5 * P2 + 6) * D) * M :=
          mul_le_mul_of_nonneg_right hcoef (by linarith)
        have hLHS_eq : ((wrapUpPhase2Const cfg.vCfg * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℝ) = P2 * M := by
          dsimp only [P2, M]; push_cast; rfl
        have hGoal_eq : ((wrapUpWhpBudget cfg d x.n m + 1 : ℕ) : ℝ) =
            ((72 * Cext + 5 * P2 + 6) * D) * M + 1 := by
          unfold wrapUpWhpBudget wrapUpWhpConst
          dsimp only [Cext, P2, D, M]
          push_cast; ring
        rw [hLHS_eq, hGoal_eq]
        nlinarith
      have hprob_le : ENNReal.ofReal (Real.exp (-δ * ((lam0 : ℝ) / 200))) ≤
          (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
        have hexp_le : Real.exp (-δ * ((lam0 : ℝ) / 200)) ≤
            Real.exp (-(δ * (wrapUpThreshold x.n : ℝ) / 200)) := by
          apply Real.exp_le_exp.mpr
          have hthr_R : (wrapUpThreshold x.n : ℝ) ≤ (lam0 : ℝ) := by exact_mod_cast hthr_le
          have hδ_pos : 0 < δ := harith.1
          nlinarith
        have hreal := hexp_le.trans harith.2.1
        have hpos : (0 : ℝ) < ((max x.n 2 : ℕ) : ℝ) ^ (d + 2) :=
          pow_pos (Nat.cast_pos.mpr (by omega)) (d + 2)
        have hcast : ENNReal.ofReal ((((max x.n 2 : ℕ) : ℝ) ^ (d + 2))⁻¹) =
            (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
        rw [← hcast]
        exact ENNReal.ofReal_le_ofReal hreal
      have hotriP := htail.to_otriP
        (fun ρ ds => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_wrapUpPre cfg K w x args ds₀))
        harith.1 hbudget_le
      exact (hotriP.mono_bound hprob_le).mono_pre fun ρ ds => by
        dsimp only [OSpec.withCost]
        exact le_of_eq (by ac_rfl)
    · dsimp only [OSpec.withCost]
      conv_lhs => dsimp only [wrapUpOSpec]
      rw [mul_comm (⨆ eP, _) ($ ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ)), ← mul_assoc]
      rw [Assn.mul_iSup]; refine iSup_le fun eP => ?_
      rw [Assn.mul_iSup]; refine iSup_le fun sP => ?_
      rw [Assn.mul_iSup]; refine iSup_le fun cP => ?_
      rw [Assn.mul_iSup]; refine iSup_le fun vScrP => ?_
      rw [Assn.mul_iSup]; refine iSup_le fun eScrP => ?_
      rw [Assn.mul_iSup]; refine iSup_le fun dictH => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hρds => ?_
      rw [mul_left_comm ($ ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ))]
      refine Assn.pure_mul_le.mpr fun hpure => ?_
      refine Assn.le_pure_mul ⟨hpure.2.2.2.1, hpure.2.2.2.2.2.2.2.1 hgt, hpure.2.2.2.2.2.2.1⟩ ?_
      refine Assn.le_pure_mul hρds ?_
      rw [mul_comm ($ ((wrapUpWhpBudget cfg d x.n m : ℕ) : ℤ))]
      refine Assn.mul_le_mul_of_le ?_ le_rfl
      dsimp only [wrapUpOSpec]
      refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
      simp only [mul_assoc]
      exact Assn.le_pure_mul hpure le_rfl

/-! ### WordRAM modules for `Wrap-Up` -/

/-- Deterministic leaf helper module for `Wrap-Up` (`countUncol`, `wrapThreshold`). -/
def wrapUpDetMod : Module String := ⟨[
  ("countUncol", fun _ => countUncolProg),
  ("wrapThreshold", fun _ => wrapThresholdProg)
]⟩

theorem wrapUpDetMod_noRand : wrapUpDetMod.NoRand := by wram_no_rand

/-- `Wrap-Up` module (`wrapUp`), parameterized by the callee names `extName` (`Extend-To`) and
`vizingRemName` (batch many-edge Lemma 4.2 extension). -/
def wrapUpMod (extName vizingRemName : String) : Module String := ⟨[
  ("wrapUp", fun idx =>
    wrapUpProg (idx "countUncol") (idx "wrapThreshold") (idx extName) (idx vizingRemName))
]⟩

end Vizing
