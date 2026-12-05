module

public import Vizing.Sec10Prog.SubgraphColor
public import Vizing.DS9.DictOracle
public import Vizing.Prob.OTail
public import Vizing.Prob.OTailSeq
public import Vizing.Final.ProgramCompositions
public import WordRAM.Std.Adjacency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Specification of `Extend-To` for `Euler-Color` (Lemmas 10.2 & A.9)

This file defines the interface between `Euler-Color` (`Vizing/Sec10Prog/EulerColorProg.lean`,
`Vizing/Sec10Prog/MultiEulerColorProg.lean`) and the `Extend-To` callee under the single shared
dynamic dictionary (`Vizing/DS9/DictOracle.lean`).

## Shared-dictionary invariant

The main procedure opens one dynamic dictionary of capacity `K ≥ 16 m + c` once and threads its
handle `dictH` as an argument to `Euler-Color`, `Wrap-Up`, `Extend-To`, and the Lemma 4.2 batch
callee. Every callee maintains the static invariant `dictCleanInv dictH K`:
* the dictionary is open with handle `dictH` (`ds (3, 0) = some dictH`),
* its capacity is `K` (`ds (3, 1) = some K`), with `16 * m' + cfg.dictCapConst ≤ K`, and
* no caller key (`k1 % 4 < 3`) is live before or after the call.

## What `Extend-To` must prove

Pick one fixed configuration `cfg : ExtendToCfg` (all fields are absolute constants independent
of `n`, `m`, `Δ`, `μ`):

1. **Simple-graph `Extend-To` (Lemma 10.2, `logn.tex:64-91`):**
   A procedure `extP` meeting `ExtendToMeetsTail cfg K O w p extP`:
   * **Calling convention (11 arguments):**
     `extP(edges, n, m, sub, m', DeltaH, lam0, col, vScr, eScr, dictH)`
     where:
     - `edges` points to the flat read-only edge array `edgeCells (toNatEdges es)` (`2 m` words),
     - `n` is the vertex count and `m = es.length` is the global edge count,
     - `sub` points to the read-only subgraph edge-ID list (`m'` distinct indices `< m`),
     - `DeltaH = H.maxDeg ≥ 3` (with `H := subEdgeGraph es hloop sub` simple),
     - `lam0 = ceilDiv m' DeltaH` is the uncolored-edge target,
     - `col` points to the global color array of length `m` (`0` = uncolored, `1 .. DeltaH + 1` =
       colored), representing a proper partial `(DeltaH + 1)`-edge coloring of `H` with
       `lam0 < |uncolored(H, χ)| ≤ 7 * lam0`,
     - `vScr` points to `cfg.vertArrays * n` zeroed vertex-indexed scratch words,
     - `eScr` points to `cfg.scratchSlope * m' + cfg.scratchConst` zeroed edge-indexed scratch words,
     - `dictH` is the open dictionary handle with `dictCleanInv dictH K ds` and
       `16 * m' + cfg.dictCapConst ≤ K`, and `cfg.wordBound n m < 2 ^ w`.
   * **Postcondition:** `edges` and `sub` are unchanged; `vScr` and `eScr` are restored to all
     zeros; `dictCleanInv dictH K ds'` holds; `col` is updated to `col'` agreeing with `col`
     outside `sub` (`AgreeOutsideSub sub col col'`); and `colOfList m col'` is a proper partial
     `(DeltaH + 1)`-edge coloring of `H` with at most `lam0` uncolored edges.
   * **Tail bound:** for every `δ > 0`,
     `Pr[costOfO ≥ (1 + δ) · eulerAlpha cfg.C4 m'] ≤ exp(-δ · eulerBeta m' DeltaH)`,
     where `eulerAlpha C4 m' = C4 · m'` and `eulerBeta m' DeltaH = (ceilDiv m' DeltaH) / 200`.

2. **Multigraph `Extend-To` (Lemma A.9, `vizing-for-multi.tex:96-105`):**
   A procedure `multiExtP` meeting `MultiExtendToMeetsTail cfg K O w p multiExtP`:
   * **Calling convention (12 arguments):**
     `multiExtP(edges, n, m, sub, m', DeltaH, muH, lam0, col, vScr, eScr, dictH)`
     (same as above, plus `muH = H.maxMult`, without requiring `H.IsSimple`, and with palette
     `DeltaH + muH` instead of `DeltaH + 1`).
   * Same postcondition (with palette `DeltaH + muH`) and the same exponential tail bound
     `(eulerAlpha cfg.C4 m', eulerBeta m' DeltaH)`.

This file also provides reusable `OTriStages` composition helpers (`seq_det_left`, `seq_det_right`),
`ExtendToMeetsTail → OMeetsStages` lifts, and the `OStageWitness` bridges to
`Vizing.lemma_10_4_tail_ennreal`, `Vizing.lemma_A_10_tail_ennreal`, and
`Vizing.lemma_A_10_whp_ennreal_cost`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Static shared-dictionary invariant -/

/-- Static shared-dictionary invariant:
the single dynamic dictionary for the run is open with handle `dictH` (`ds (3, 0) = some dictH`)
and capacity `K` (`ds (3, 1) = some K`), holds no live caller keys (`k1 % 4 < 3`), and has no
active color bound (`ds DS9.keyDictColors = none`) or key bound (`ds DS9.keyDictKeys = none`).
Unfolds identically to `DS9.dictCleanState`. -/
def dictCleanInv (dictH K : ℕ) (ds : DS9.DictState) : Prop :=
  ds (3, 0) = some dictH ∧
  ds (3, 1) = some K ∧
  (∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none) ∧
  ds DS9.keyDictColors = none ∧
  ds DS9.keyDictKeys = none

theorem dictCleanInv.open_eq {dictH K : ℕ} {ds : DS9.DictState} (h : dictCleanInv dictH K ds) :
    ds (3, 0) = some dictH := h.1

theorem dictCleanInv.cap_eq {dictH K : ℕ} {ds : DS9.DictState} (h : dictCleanInv dictH K ds) :
    ds (3, 1) = some K := h.2.1

theorem dictCleanInv.caller_empty {dictH K : ℕ} {ds : DS9.DictState} (h : dictCleanInv dictH K ds) :
    ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k = none := h.2.2.1

theorem dictCleanInv.colors_none {dictH K : ℕ} {ds : DS9.DictState} (h : dictCleanInv dictH K ds) :
    ds DS9.keyDictColors = none := h.2.2.2.1

theorem dictCleanInv.keys_none {dictH K : ℕ} {ds : DS9.DictState} (h : dictCleanInv dictH K ds) :
    ds DS9.keyDictKeys = none := h.2.2.2.2

/-- Immediately after `rdictInit(D, K, bWord)` (unseeded), the open state satisfies
`dictCleanInv D K`. -/
theorem dictCleanInv_of_dictOpenState (D K bWord : ℕ) :
    dictCleanInv D K (DS9.dictOpenState D K bWord) :=
  ⟨DS9.dictOpenState_handle D K bWord, DS9.dictOpenState_cap D K bWord,
    fun _ hk => DS9.dictOpenState_of_tag_lt_three D K bWord hk,
    DS9.dictOpenState_colors D K bWord, DS9.dictOpenState_keys D K bWord⟩

/-! ### Configuration and input bundle for `Extend-To` -/

/-- Constant-parameter footprint, dictionary capacity slack, and tail constant for an `Extend-To`
implementation. -/
structure ExtendToCfg where
  /-- Linear slope of edge-indexed zeroed scratch: `scratchSlope * m' + scratchConst` words. -/
  scratchSlope : ℕ
  /-- Constant term of edge-indexed zeroed scratch. -/
  scratchConst : ℕ
  /-- Number of reusable vertex-indexed zeroed scratch arrays (`vertArrays * n` words). -/
  vertArrays : ℕ
  /-- Additive dictionary capacity slack `c` required by `16 * m' + c ≤ K`. -/
  dictCapConst : ℕ
  /-- Uniform linear-time tail constant `C₄ ≥ 1` (`α = C₄ · m'`, Lemma 10.2 / A.9). -/
  C4 : ℕ
  hC4 : 1 ≤ C4
  /-- Word-size headroom constants (`wordN * n + wordM * m + wordConst < 2 ^ w`). -/
  wordN : ℕ
  wordM : ℕ
  wordConst : ℕ

/-- Edge-indexed scratch words required by `Extend-To` on a subgraph with `m'` edges. -/
def ExtendToCfg.edgeScratchSize (cfg : ExtendToCfg) (m' : ℕ) : ℕ :=
  cfg.scratchSlope * m' + cfg.scratchConst

/-- Vertex-indexed scratch words required by `Extend-To` on an `n`-vertex graph. -/
def ExtendToCfg.vertScratchSize (cfg : ExtendToCfg) (n : ℕ) : ℕ :=
  cfg.vertArrays * n

/-- Word-size lower bound required by `Extend-To`. -/
def ExtendToCfg.wordBound (cfg : ExtendToCfg) (n m : ℕ) : ℕ :=
  cfg.wordN * n + cfg.wordM * m + cfg.wordConst

/-- Logical input bundle for an `Extend-To` call on subgraph `sub` of `es` with global color array `col`. -/
structure ExtendToInput where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  sub : List ℕ
  col : List ℕ

/-- The `EdgeGraph` induced by an `ExtendToInput`. -/
def ExtendToInput.graph (x : ExtendToInput) : EdgeGraph (Fin x.n) (Fin x.es.length) :=
  subEdgeGraph x.es x.hloop x.sub

/-! ### Simple-graph `Extend-To` specification (Lemma 10.2) -/

/-- Separation-logic `OSpec` for simple-graph `Extend-To` (Lemma 10.2) on the global-coloring
representation passed by `Euler-Color`, under the static shared-dictionary invariant
`dictCleanInv dictH K`. -/
def extendToOSpec (cfg : ExtendToCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState ExtendToInput where
  pre := fun x args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    let lam0 := ceilDiv x.sub.length ΔH
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        H.IsSimple ∧
        3 ≤ ΔH ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length x.col) ∧
        lam0 < (H.uncolored (colOfList x.es.length x.col)).card ∧
        (H.uncolored (colOfList x.es.length x.col)).card ≤ 7 * lam0 ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)
  post := fun x args _ _ ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    let lam0 := ceilDiv x.sub.length ΔH
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring (ΔH + 1) (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)

/-- Full specification required of a simple-graph `Extend-To` procedure `extP` (Lemma 10.2):
exponential tail `(eulerAlpha cfg.C4 m', eulerBeta m' ΔH)` under oracle `O` and shared-dictionary
capacity `K`. -/
def ExtendToMeetsTail (cfg : ExtendToCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (extP : ℕ) : Prop :=
  OMeetsTail O w p extP (extendToOSpec cfg K w)
    (fun x _ _ => eulerAlpha cfg.C4 x.sub.length)
    (fun x _ _ => eulerBeta x.sub.length x.graph.maxDeg)

/-! ### Multigraph `Extend-To` specification (Lemma A.9) -/

/-- Separation-logic `OSpec` for multigraph `Extend-To` (Lemma A.9) on the global-coloring
representation passed by multigraph `Euler-Color`, under the static shared-dictionary invariant
`dictCleanInv dictH K`. -/
def multiExtendToOSpec (cfg : ExtendToCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState ExtendToInput where
  pre := fun x args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    let μH := H.maxMult
    let lam0 := ceilDiv x.sub.length ΔH
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, μH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length + cfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        3 ≤ ΔH ∧
        H.IsPartialColoring (ΔH + μH) (colOfList x.es.length x.col) ∧
        lam0 < (H.uncolored (colOfList x.es.length x.col)).card ∧
        (H.uncolored (colOfList x.es.length x.col)).card ≤ 7 * lam0 ∧
        cfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)
  post := fun x args _ _ ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    let μH := H.maxMult
    let lam0 := ceilDiv x.sub.length ΔH
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, ΔH, μH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring (ΔH + μH) (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.edgeScratchSize x.sub.length) 0)

/-- Full specification required of a multigraph `Extend-To` procedure `multiExtP` (Lemma A.9):
exponential tail `(eulerAlpha cfg.C4 m', eulerBeta m' ΔH)` under oracle `O` and shared-dictionary
capacity `K`. -/
def MultiExtendToMeetsTail (cfg : ExtendToCfg) (K : ℕ)
    (O : Oracle DS9.DictState) (w : ℕ) (p : Program) (multiExtP : ℕ) : Prop :=
  OMeetsTail O w p multiExtP (multiExtendToOSpec cfg K w)
    (fun x _ _ => eulerAlpha cfg.C4 x.sub.length)
    (fun x _ _ => eulerBeta x.sub.length x.graph.maxDeg)

/-! ### Lifting `ExtendToMeetsTail` / `MultiExtendToMeetsTail` to 1-stage `OMeetsStages` -/

private theorem eulerAlpha_pos' {C4 m : ℕ} (hC4 : 1 ≤ C4) (hm : 1 ≤ m) :
    0 < eulerAlpha C4 m := by
  unfold eulerAlpha
  have h1 : (0 : ℝ) < (C4 : ℝ) := by exact_mod_cast (by omega : 0 < C4)
  have h2 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  positivity

private theorem eulerBeta_pos' {m Δ : ℕ} (hm : 1 ≤ m) (hΔ : 1 ≤ Δ) :
    0 < eulerBeta m Δ := by
  unfold eulerBeta
  have h1 : (0 : ℝ) < (ceilDiv m Δ : ℝ) := by exact_mod_cast ceilDiv_pos hm hΔ
  linarith

private theorem sub_length_ge_maxDeg {x : ExtendToInput}
    (hnd : x.sub.Nodup) (hsub : ∀ e ∈ x.sub, e < x.es.length) :
    x.graph.maxDeg ≤ x.sub.length := by
  rw [← subEdgeGraph_edges_card (hloop := x.hloop) hnd hsub]
  unfold EdgeGraph.maxDeg
  refine Finset.sup_le fun v _ => ?_
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem extendToMeetsTail_to_stages {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {extP : ℕ}
    (hext : ExtendToMeetsTail cfg K O w p extP) :
    OMeetsStages O w p extP (extendToOSpec cfg K w)
      (fun _ _ _ => 1)
      (fun x _ _ _ => eulerAlpha cfg.C4 x.sub.length)
      (fun x _ _ _ => eulerBeta x.sub.length x.graph.maxDeg)
      (fun _ _ _ => 0) := by
  unfold ExtendToMeetsTail OMeetsTail at hext
  unfold OMeetsStages
  cases hOf : O.call extP with
  | some fn =>
      rw [hOf] at hext
      intro x args ds h hf c hc hpre hd hok mem hin hmem hlt
      obtain ⟨_, hrest⟩ := hext x args ds h hf c hc hpre hd hok mem hin hmem hlt
      -- Extract `3 ≤ x.graph.maxDeg ≤ x.sub.length` from `hpre`.
      have hpos : 0 < eulerAlpha cfg.C4 x.sub.length := by
        dsimp only [extendToOSpec] at hpre
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨sP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨cP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨vScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨dictH, hpre⟩
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hpre
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, hnd, hsub, _, _, hΔ3, _⟩ := hP.1
        have hm_ge := sub_length_ge_maxDeg hnd hsub
        exact eulerAlpha_pos' cfg.hC4 (by omega)
      exact ⟨fun _ => hpos, hrest⟩
  | none =>
      rw [hOf] at hext
      obtain ⟨body, hproc, hbody⟩ := hext
      refine ⟨body, hproc, fun x args ds₀ => ?_⟩
      intro st ds h hf c hc hP hd hin hok hw
      have hpre := (Assn.pure_mul_apply.mp hP).2
      have hparams : 0 < eulerAlpha cfg.C4 x.sub.length ∧
          0 < eulerBeta x.sub.length x.graph.maxDeg := by
        dsimp only [extendToOSpec] at hpre
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨sP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨cP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨vScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨dictH, hpre⟩
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hpre
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, hnd, hsub, _, _, hΔ3, _⟩ := hP'.1
        have hm_ge := sub_length_ge_maxDeg hnd hsub
        exact ⟨eulerAlpha_pos' cfg.hC4 (by omega), eulerBeta_pos' (by omega) (by omega)⟩
      exact OTriStages.of_otriTail hparams.1 hparams.2 (hbody x args ds₀)
        st ds h hf c hc hP hd hin hok hw

theorem multiExtendToMeetsTail_to_stages {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {multiExtP : ℕ}
    (hext : MultiExtendToMeetsTail cfg K O w p multiExtP) :
    OMeetsStages O w p multiExtP (multiExtendToOSpec cfg K w)
      (fun _ _ _ => 1)
      (fun x _ _ _ => eulerAlpha cfg.C4 x.sub.length)
      (fun x _ _ _ => eulerBeta x.sub.length x.graph.maxDeg)
      (fun _ _ _ => 0) := by
  unfold MultiExtendToMeetsTail OMeetsTail at hext
  unfold OMeetsStages
  cases hOf : O.call multiExtP with
  | some fn =>
      rw [hOf] at hext
      intro x args ds h hf c hc hpre hd hok mem hin hmem hlt
      obtain ⟨_, hrest⟩ := hext x args ds h hf c hc hpre hd hok mem hin hmem hlt
      have hpos : 0 < eulerAlpha cfg.C4 x.sub.length := by
        dsimp only [multiExtendToOSpec] at hpre
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨sP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨cP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨vScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨dictH, hpre⟩
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hpre
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, _, _, _, _, hP, _⟩ := hP
        obtain ⟨_, _, _, hnd, hsub, _, hΔ3, _⟩ := hP.1
        have hm_ge := sub_length_ge_maxDeg hnd hsub
        exact eulerAlpha_pos' cfg.hC4 (by omega)
      exact ⟨fun _ => hpos, hrest⟩
  | none =>
      rw [hOf] at hext
      obtain ⟨body, hproc, hbody⟩ := hext
      refine ⟨body, hproc, fun x args ds₀ => ?_⟩
      intro st ds h hf c hc hP hd hin hok hw
      have hpre := (Assn.pure_mul_apply.mp hP).2
      have hparams : 0 < eulerAlpha cfg.C4 x.sub.length ∧
          0 < eulerBeta x.sub.length x.graph.maxDeg := by
        dsimp only [multiExtendToOSpec] at hpre
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨sP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨cP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨vScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨eScrP, hpre⟩
        rw [Assn.iSup_apply] at hpre; rcases hpre with ⟨dictH, hpre⟩
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hpre
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, _, _, _, _, hP', _⟩ := hP'
        obtain ⟨_, _, _, hnd, hsub, _, hΔ3, _⟩ := hP'.1
        have hm_ge := sub_length_ge_maxDeg hnd hsub
        exact ⟨eulerAlpha_pos' cfg.hC4 (by omega), eulerBeta_pos' (by omega) (by omega)⟩
      exact OTriStages.of_otriTail hparams.1 hparams.2 (hbody x args ds₀)
        st ds h hf c hc hP hd hin hok hw

/-! ### Reusable `ZeroCredit` and `OTriStages` deterministic-stitching helpers -/

theorem zeroCredit_pure (P : Prop) : Assn.ZeroCredit ⌜P⌝ :=
  fun _ _ h => h.2.2

theorem zeroCredit_mul {A B : Assn} (hA : Assn.ZeroCredit A) (hB : Assn.ZeroCredit B) :
    Assn.ZeroCredit (A * B) := by
  intro h c ⟨h₁, h₂, c₁, c₂, _, _, hcsum, H₁, H₂⟩
  rw [hcsum, hA h₁ c₁ H₁, hB h₂ c₂ H₂]; rfl

theorem zeroCredit_iSup {ι : Sort*} {F : ι → Assn} (hF : ∀ i, Assn.ZeroCredit (F i)) :
    Assn.ZeroCredit (⨆ i, F i) := by
  intro h c H
  rw [Assn.iSup_apply] at H
  rcases H with ⟨i, Hi⟩
  exact hF i h c Hi

/-- Compose a deterministic `OTri` (cost `C`) on the left with an `OTriStages` on the right,
keeping the stage count and `(α, β)` unchanged while adding `C + 1` to `D`. -/
theorem OTriStages.seq_det_left {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {C k D : ℕ} {α β : Fin k → ℝ}
    (hα : ∀ i, 0 < α i)
    (hs : OTri O w p (fun ρ ds => $ (C : ℤ) * P ρ ds) s R)
    (hR : ∀ o ρ ds, Assn.ZeroCredit (R o ρ ds))
    (ht : OTriStages O w p (R .normal) t Q k α β D)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriStages O w p P (.seq s t) Q k α β (C + D + 1) := by
  have h1 := OTriStages.of_otri hs hR
  have hseq := OTriStages.seq hα h1 ht hret
  refine hseq.cast (Nat.zero_add k) ?_ ?_ rfl
  · intro i
    have hi : i.cast (Nat.zero_add k).symm = Fin.natAdd 0 i := by ext; simp
    rw [hi, Fin.append_right]
  · intro i
    have hi : i.cast (Nat.zero_add k).symm = Fin.natAdd 0 i := by ext; simp
    rw [hi, Fin.append_right]

/-- Compose an `OTriStages` on the left with a deterministic `OTri` (cost `C`) on the right,
keeping the stage count and `(α, β)` unchanged while adding `C + 1` to `D`. -/
theorem OTriStages.seq_det_right {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {C k D : ℕ} {α β : Fin k → ℝ}
    (hs : OTriStages O w p P s R k α β D)
    (ht : OTri O w p (fun ρ ds => $ (C : ℤ) * R .normal ρ ds) t Q)
    (hQ : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds))
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriStages O w p P (.seq s t) Q k α β (D + C + 1) := by
  have h2 := OTriStages.of_otri ht hQ
  have hseq := OTriStages.seq (fun j => Fin.elim0 j) hs h2 hret
  refine hseq.cast (Nat.add_zero k) ?_ ?_ rfl
  · intro i
    have hi : i.cast (Nat.add_zero k).symm = Fin.castAdd 0 i := by ext; simp
    rw [hi, Fin.append_left]
  · intro i
    have hi : i.cast (Nat.add_zero k).symm = Fin.castAdd 0 i := by ext; simp
    rw [hi, Fin.append_left]

/-! ### `OStageWitness` bridges to `lemma_10_4_tail_ennreal` & `lemma_A_10_tail_ennreal` -/

/-- **Lemma 10.4 tail bound on an `OStageWitness`** (routed through stochastic domination and
Proposition 10.3 via `Vizing.lemma_10_4_tail_ennreal` → `Vizing.lemma_10_4_tail` →
`Vizing.proposition_10_3_of_condTail`). -/
theorem OStageWitness.lemma_10_4_tail_ennreal {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {k : ℕ} [NeZero k] {α β : Fin k → ℝ} {D C4 m Δ : ℕ}
    (W : OStageWitness O w p s Q st ds hf k α β D)
    (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    {δ : ℝ} (hδ : 0 < δ) :
    let Sα := ∑ i, α i
    let Sratio := 2 * ∑ i, α i / β i
    let T₀ := eulerT0 C4 m Δ (D : ℝ) Sα Sratio
    coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p s Q st ds hf ω} ≤
      Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ)))) := by
  intro Sα Sratio T₀
  let ℱ := stoppedFiltration W.pos W.pos_mono
  let X_enn : Fin k → (ℕ → Bool) → ℝ≥0∞ := fun i ω => ENNReal.ofReal (W.X i ω)
  have hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X_enn i) := fun i =>
    (W.X_meas i).ennreal_ofReal
  have htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      coins.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X_enn i ω}) ≤
        coins.real A * Real.exp (-δ' * β i) := fun i δ' hδ' A hA => by
    have hset : {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X_enn i ω} =
        {ω | (1 + δ') * α i ≤ W.X i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X_enn]
      exact ENNReal.ofReal_le_ofReal_iff (W.X_nonneg i ω)
    rw [hset]
    exact W.X_tail i δ' hδ' A hA
  have h104 := Vizing.lemma_10_4_tail_ennreal (μ := coins) (m := m) ℱ hC4 hΔ (Nat.cast_nonneg D)
    hX_meas hα hβ hratio htail hδ
  have hsub : {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p s Q st ds hf ω} ⊆
      {ω | W.pos k ω = none} ∪
        {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω} := by
    intro ω hω
    cases hq : W.pos k ω with
    | none => exact Or.inl hq
    | some q =>
        right
        obtain ⟨o, st', ds', cost, h', hrun, -, hpost, hd', hin', hok', hcost_le⟩ := W.end_ok ω q hq
        have hend : OEndsAt O w p ω s Q st ds hf cost :=
          ⟨o, st', ds', h', hrun, hpost, hd', hin', hok'⟩
        rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast] at hω
        have hsum_eq : ENNReal.ofReal ((∑ i, W.X i ω) + (D : ℝ)) =
            ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => W.X_nonneg i ω) (Nat.cast_nonneg D),
            add_comm, ENNReal.ofReal_sum_of_nonneg (fun i _ => W.X_nonneg i ω)]
        exact le_trans hω (hsum_eq ▸ ENNReal.ofReal_le_ofReal hcost_le)
  have hmeas_le : coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p s Q st ds hf ω} ≤
      coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω} := by
    calc coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p s Q st ds hf ω}
        ≤ coins ({ω | W.pos k ω = none} ∪
            {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω}) :=
          measure_mono hsub
      _ ≤ coins {ω | W.pos k ω = none} +
            coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω} :=
          measure_union_le _ _
      _ = coins {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω} := by
          rw [W.end_ae, zero_add]
  have hreal_le : coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ costOfO O w p s Q st ds hf ω} ≤
      coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤ ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω} :=
    ENNReal.toReal_mono (measure_ne_top coins _) hmeas_le
  exact hreal_le.trans h104

/-- **Lemma A.10 high-probability bound on an `OStageWitness`** (for loopless multigraphs without
isolated vertices, `n ≤ 2 m`, routed through `Vizing.lemma_A_10_whp_ennreal_cost`). -/
theorem OStageWitness.lemma_A_10_whp_ennreal {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {k : ℕ} [NeZero k] {α β : Fin k → ℝ} {D C_eul C4 n m Δ d : ℕ}
    (W : OStageWitness O w p s Q st ds hf k α β D)
    (hC4 : 1 ≤ C4) (hΔ : 3 ≤ Δ) (hΔm : Δ ≤ m) (hnm : n ≤ 2 * m)
    (hα : ∀ i, 0 < α i) (hβ : ∀ i, 0 < β i)
    (hratio : ∀ i, 1 / (400 * (C4 : ℝ) * (Δ : ℝ)) ≤ β i / (2 * α i))
    (hT₀ : eulerT0 C4 m Δ (D : ℝ) (∑ i, α i) (2 * ∑ i, α i / β i) ≤
      (C_eul : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1)) :
    1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
      coins {ω | costOfO O w p s Q st ds hf ω ≤
        ENNReal.ofReal (((3204 * C_eul * (d + 2) : ℕ) : ℝ) *
          ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))} := by
  let ℱ := stoppedFiltration W.pos W.pos_mono
  let X_enn : Fin k → (ℕ → Bool) → ℝ≥0∞ := fun i ω => ENNReal.ofReal (W.X i ω)
  have hX_meas : ∀ i : Fin k, Measurable[ℱ (i.val + 1)] (X_enn i) := fun i =>
    (W.X_meas i).ennreal_ofReal
  have htail : ∀ i : Fin k, ∀ δ' > 0, ∀ A, MeasurableSet[ℱ i.val] A →
      coins.real (A ∩ {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X_enn i ω}) ≤
        coins.real A * Real.exp (-δ' * β i) := fun i δ' hδ' A hA => by
    have hset : {ω | ENNReal.ofReal ((1 + δ') * α i) ≤ X_enn i ω} =
        {ω | (1 + δ') * α i ≤ W.X i ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X_enn]
      exact ENNReal.ofReal_le_ofReal_iff (W.X_nonneg i ω)
    rw [hset]
    exact W.X_tail i δ' hδ' A hA
  have hwhp := Vizing.lemma_A_10_whp_ennreal_cost (μ := coins) (d := d) ℱ hC4 hΔ hΔm hnm
    (Nat.cast_nonneg D) hX_meas hα hβ hratio htail hT₀
  set B := ENNReal.ofReal (((3204 * C_eul * (d + 2) : ℕ) : ℝ) *
    ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))
  have hsub : {ω | ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω ≤ B} ⊆
      {ω | W.pos k ω = none} ∪ {ω | costOfO O w p s Q st ds hf ω ≤ B} := by
    intro ω hω
    cases hq : W.pos k ω with
    | none => exact Or.inl hq
    | some q =>
        right
        obtain ⟨o, st', ds', cost, h', hrun, -, hpost, hd', hin', hok', hcost_le⟩ := W.end_ok ω q hq
        have hend : OEndsAt O w p ω s Q st ds hf cost :=
          ⟨o, st', ds', h', hrun, hpost, hd', hin', hok'⟩
        rw [Set.mem_ofPred_eq, costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast]
        have hsum_eq : ENNReal.ofReal ((∑ i, W.X i ω) + (D : ℝ)) =
            ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω := by
          rw [ENNReal.ofReal_add (Finset.sum_nonneg fun i _ => W.X_nonneg i ω) (Nat.cast_nonneg D),
            add_comm, ENNReal.ofReal_sum_of_nonneg (fun i _ => W.X_nonneg i ω)]
        exact le_trans (hsum_eq ▸ ENNReal.ofReal_le_ofReal hcost_le) hω
  have hle : coins {ω | ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω ≤ B} ≤
      coins {ω | costOfO O w p s Q st ds hf ω ≤ B} := by
    calc coins {ω | ENNReal.ofReal (D : ℝ) + ∑ i, X_enn i ω ≤ B}
        ≤ coins ({ω | W.pos k ω = none} ∪ {ω | costOfO O w p s Q st ds hf ω ≤ B}) :=
          measure_mono hsub
      _ ≤ coins {ω | W.pos k ω = none} + coins {ω | costOfO O w p s Q st ds hf ω ≤ B} :=
          measure_union_le _ _
      _ = coins {ω | costOfO O w p s Q st ds hf ω ≤ B} := by rw [W.end_ae, zero_add]
  exact hwhp.trans hle

/-- Compose a `0`-stage `OTriStages` on the left with a `k`-stage `OTriStages` on the right. -/
theorem OTriStages.seq_det0_left {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {D₁ k D₂ : ℕ} {α β : Fin k → ℝ}
    (hα : ∀ i, 0 < α i)
    (hs : OTriStages O w p P s R 0 Fin.elim0 Fin.elim0 D₁)
    (ht : OTriStages O w p (R .normal) t Q k α β D₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriStages O w p P (.seq s t) Q k α β (D₁ + D₂ + 1) := by
  have hseq := OTriStages.seq hα hs ht hret
  refine hseq.cast (Nat.zero_add k) ?_ ?_ rfl
  · intro i
    have hi : i.cast (Nat.zero_add k).symm = Fin.natAdd 0 i := by ext; simp
    rw [hi, Fin.append_right]
  · intro i
    have hi : i.cast (Nat.zero_add k).symm = Fin.natAdd 0 i := by ext; simp
    rw [hi, Fin.append_right]

/-- Compose a `k`-stage `OTriStages` on the left with a `0`-stage `OTriStages` on the right. -/
theorem OTriStages.seq_det0_right {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t : Stmt} {P : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {k D₁ D₂ : ℕ} {α β : Fin k → ℝ}
    (hs : OTriStages O w p P s R k α β D₁)
    (ht : OTriStages O w p (R .normal) t Q 0 Fin.elim0 Fin.elim0 D₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriStages O w p P (.seq s t) Q k α β (D₁ + D₂ + 1) := by
  have hseq := OTriStages.seq (fun j => Fin.elim0 j) hs ht hret
  refine hseq.cast (Nat.add_zero k) ?_ ?_ rfl
  · intro i
    have hi : i.cast (Nat.add_zero k).symm = Fin.castAdd 0 i := by ext; simp
    rw [hi, Fin.append_left]
  · intro i
    have hi : i.cast (Nat.add_zero k).symm = Fin.castAdd 0 i := by ext; simp
    rw [hi, Fin.append_left]

/-- Deterministic `assign` as a `0`-stage `OTriStages`. -/
theorem OTriStages.assign_det {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {r : ℕ} {e : Expr} {v : ℕ} {ρ : Regs} {ds₀ : σ} {H : Assn}
    (hH : Assn.ZeroCredit H) (hev : EvalsToO O.isPriv w ρ H e v) :
    OTriStages O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.assign r e)
      (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = Function.update ρ r v ∧ ds' = ds₀⌝ * H)
      0 Fin.elim0 Fin.elim0 (e.size + 1) := by
  refine OTriStages.of_otri ?_ (fun o ρ' ds' => zeroCredit_mul (zeroCredit_pure _) hH)
  have ht := OTri.assign (O := O) (w := w) (p := p) (r := r) (ds := ds₀) (c := ((e.size + 1 : ℕ) : ℤ)) hev
  refine ht.conseq (fun ρ' ds' => ?_) (fun o ρ' ds' => ?_)
  · rw [mul_left_comm, ← mul_assoc]; exact Assn.le_mul_gc _
  · have h0 : (((e.size + 1 : ℕ) : ℤ) - (e.size + 1)) = 0 := by omega
    rw [h0, Assn.credits_zero, mul_one]; exact Assn.le_mul_gc _

/-- Deterministic `ret` as a `0`-stage `OTriStages`. -/
theorem OTriStages.ret_det {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {e : Expr} {v : ℕ} {ρ : Regs} {ds₀ : σ} {H : Assn}
    (hH : Assn.ZeroCredit H) (hev : EvalsToO O.isPriv w ρ H e v) :
    OTriStages O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.ret e)
      (fun o _ ds' => ⌜o = .returned v ∧ ds' = ds₀⌝ * H)
      0 Fin.elim0 Fin.elim0 (e.size + 1) := by
  refine OTriStages.of_otri ?_ (fun o _ ds' => zeroCredit_mul (zeroCredit_pure _) hH)
  have ht := OTri.ret (O := O) (w := w) (p := p) (ds := ds₀) (c := ((e.size + 1 : ℕ) : ℤ)) hev
  refine ht.conseq (fun ρ' ds' => ?_) (fun o ρ' ds' => ?_)
  · rw [mul_left_comm, ← mul_assoc]; exact Assn.le_mul_gc _
  · have h0 : (((e.size + 1 : ℕ) : ℤ) - (e.size + 1)) = 0 := by omega
    rw [h0, Assn.credits_zero, mul_one]
    exact Assn.pure_mul_le.mpr fun ⟨h1, _, h3⟩ =>
      by rw [mul_assoc]; exact Assn.le_pure_mul (And.intro h1 h3) (Assn.le_mul_gc _)

/-- Deterministic `nop` as a `0`-stage `OTriStages`. -/
theorem OTriStages.nop_det {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ρ : Regs} {ds₀ : σ} {H : Assn} (hH : Assn.ZeroCredit H) :
    OTriStages O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) .nop
      (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = ρ ∧ ds' = ds₀⌝ * H)
      0 Fin.elim0 Fin.elim0 1 := by
  refine OTriStages.of_otri ?_ (fun o ρ' ds' => zeroCredit_mul (zeroCredit_pure _) hH)
  have ht := OTri.nop (O := O) (w := w) (p := p) (ρ := ρ) (ds := ds₀) (c := (1 : ℤ)) (H := H)
  refine ht.conseq (fun ρ' ds' => ?_) (fun o ρ' ds' => ?_)
  · rw [mul_left_comm, ← mul_assoc]; exact Assn.le_mul_gc _
  · simp only [sub_self, Assn.credits_zero, mul_one]; exact Assn.le_mul_gc _

/-- Deterministic `Spec`-level call (`OMeets` on `(S.withCost T).toOSpec σ`) as a `0`-stage
`OTriStages`. -/
theorem OTriStages.call_det {σ : Type} {ι : Type*} {O : Oracle σ} {w : ℕ} {p : Program}
    {S : Spec ι} {T : ι → List ℕ → ℕ}
    {f r : ℕ} {es : List Expr} {x : ι} {vs : List ℕ} {ρ : Regs} {ds₀ : σ} {H F : Assn}
    (hS : OMeets O w p f ((S.withCost T).toOSpec σ))
    (hpost : ∀ u, Assn.ZeroCredit (S.post x vs u)) (hF : Assn.ZeroCredit F)
    (hev : EvalsArgsO O.isPriv w ρ H es vs)
    (hle : H ≤ S.pre x vs * F) :
    OTriStages O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds₀⌝ * H) (.call r f es)
      (fun o ρ' ds' =>
        ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ r v ∧ ds' = ds₀⌝ * (S.post x vs v * F))
      0 Fin.elim0 Fin.elim0 (T x vs + argsSize es + 1) := by
  refine OTriStages.of_otri ?_ (fun o ρ' ds' =>
    zeroCredit_iSup fun v => zeroCredit_mul (zeroCredit_pure _) (zeroCredit_mul (hpost v) hF))
  have hle' : $ (T x vs : ℤ) * H ≤
      ((S.withCost T).toOSpec σ).pre x vs ds₀ * F * Assn.gc := by
    simp only [Spec.toOSpec, Spec.withCost]
    calc $ (T x vs : ℤ) * H
        ≤ $ (T x vs : ℤ) * (S.pre x vs * F) := Assn.mul_le_mul_of_le le_rfl hle
      _ = S.pre x vs * $ (T x vs : ℤ) * F := by rw [mul_left_comm, mul_assoc]
      _ ≤ S.pre x vs * $ (T x vs : ℤ) * F * Assn.gc := Assn.le_mul_gc _
  have hev' : EvalsArgsO O.isPriv w ρ ($ (T x vs : ℤ) * H) es vs :=
    hev.of_le (by rw [mul_comm]; exact Assn.mul_le_mul_of_le le_rfl le_top)
  have ht := OTri.call_of_le hS (r := r) (ds := ds₀) (c := ((argsSize es + 1 : ℕ) : ℤ)) hev' hle'
  refine ht.conseq (fun ρ' ds' => ?_) (fun o ρ' ds' => ?_)
  · have hsplit : $ ((T x vs + argsSize es + 1 : ℕ) : ℤ) =
        $ ((argsSize es + 1 : ℕ) : ℤ) * $ (T x vs : ℤ) := by
      rw [← Assn.credits_add]; congr 1; push_cast; ring
    rw [hsplit]
    calc $ ((argsSize es + 1 : ℕ) : ℤ) * $ (T x vs : ℤ) * (⌜ρ' = ρ ∧ ds' = ds₀⌝ * H)
        = ⌜ρ' = ρ ∧ ds' = ds₀⌝ * $ ((argsSize es + 1 : ℕ) : ℤ) * ($ (T x vs : ℤ) * H) := by ac_rfl
      _ ≤ _ * Assn.gc := Assn.le_mul_gc _
  · refine iSup_le fun v => ?_
    have h0 : (((argsSize es + 1 : ℕ) : ℤ) - (argsSize es + 1)) = 0 := by omega
    rw [h0, Assn.credits_zero, mul_one]
    simp only [Spec.toOSpec, Spec.withCost]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of v le_rfl) le_rfl)
    calc ⌜o = .normal ∧ ρ' = Function.update ρ r v⌝ * (⌜ds' = ds₀⌝ * S.post x vs v * F)
        = ⌜o = .normal ∧ ρ' = Function.update ρ r v ∧ ds' = ds₀⌝ * (S.post x vs v * F) := by
            rw [mul_assoc (⌜ds' = ds₀⌝), ← mul_assoc (⌜o = .normal ∧ _⌝), ← Assn.pure_and,
              and_assoc]
      _ ≤ _ * Assn.gc := Assn.le_mul_gc _

/-- Helper: `ZeroCredit` for `Assn.list`. -/
theorem zeroCredit_list_helper (p : ℕ) (xs : List ℕ) : Assn.ZeroCredit (Assn.list p xs) :=
  Assn.zeroCredit_list p xs

end Vizing
