module

public import Vizing.Sec10Prog.MainProg
public import Vizing.Sec10Prog.DerecExplicit
public import Vizing.DictWrap.OneSession
public import Vizing.SmallDelta.Compose
public import Vizing.Statement.Main
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Conditional end-to-end proof of Theorem 1.1 (`EdgeColoringStatement`)

Assembles the full chain from the three modular callee interfaces to `EdgeColoringStatement`
(`Vizing/Statement/Main.lean`) verbatim using one shared dynamic dictionary opened once for the
entire run:

1. **Callee 1 (`Extend-To`, Lemma 10.2 — `Vizing/ExtendProg/` & `Vizing/Sec8Prog/`)**:
   `ExtendToGenMeetsTail layout.mCfg.extCfg K (DS9.rdictOracle w dp isPriv) w p (idx extName)`.
   Serves both `Euler-Color` (via `ExtendToGenMeetsTail.toEulerExtendTo`) and `Wrap-Up` Phase 1.
2. **Callee 2 (Batch Lemma 4.2 — `Vizing/BatchProg/SimpleBundle.lean`, wrapping `Vizing/FanProg/`)**:
   `VizingColorRemainingMeets layout.mCfg.vCfg K (DS9.rdictOracle w dp isPriv) w p (idx vizingRemName)`.
   Serves `Wrap-Up` Phase 2 directly in `O(m + λ · (Δ + min(m, n)) + 1)` time.
3. **Callee 3 (Dictionary backend — `Vizing/Dict/` & `Vizing/DictWrap/OneSession.lean`)**:
   `DictWrap.RDictPlaced w p dp` (with uniform per-attempt cost bound `K_att`) and
   `DictWrap.DictProp56Hyp w p ...` (with `8 * C_fail ≤ dp.kMin ^ 7`). Both accepted-log validity
   (`modelAccepts_rdictModel_validOps_of_noClear`) and the one-session `ExecDictSeq` bound
   (`rdict_multi_theorem_1_1`) are discharged directly inside `theorem_1_1_of_callees` via
   `DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1`.

The proof (`theorem_1_1_of_callees`):
* Certifies `C.layout.p.IsGuarded` via `vizingMainProg_isGuarded` and removes recursion via
  `derec_linear_explicit` at the explicit word-size constant `c = L.cProg ≥ derecMinC L.p`,
  producing the non-recursive host program `H := WordRAM.Derec.compileHost L.p` at
  `linearWordSize (L.cProg + 1) (encodeGraph n es)`.
* Applies `vizingMainProg_omeetsP_entry` on procedure `0` directly under the unlogged call-checking
  oracle `DS9.rdictOracle (linearWordSize L.cProg x.enc) L.dp (L.mCfg.mainIsPriv n m)`, which
  opens the single shared dictionary once (skipped when `m = 0`) and never calls `rdictClear`.
* Applies `DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1` at confidence `d + 2`
  and `K = L.mCfg.effDictCap m` (`0` when `m = 0`, `L.mCfg.dictCap m` when `m ≥ 1`), giving
  unconditional single-tape `RunsTo` with failure `≤ 2 * (max n 2)^{-(d+2)} + (max n 2)^{-(d+2)}/2`
  `≤ 3 * (max n 2)^{-(d+2)} ≤ (max n 2)^{-d}` via `three_mul_inv_pow_max_two_le`.
* Transports the `RunsTo` probability lower bound through `derec_linear_explicit` into
  `ColorsWithin (linearWordSize (L.cProg + 1) (encodeGraph n es)) H G es (G.maxDegree + 1) (K * (m * log₂ n + 1))`.

Main exports:
* `theorem11NonDictNames`: non-dictionary procedure names excluded from `dp.isHash`.
* `Theorem11Layout`, `Theorem11Guarded`, `Theorem11Callees`: modular callee interfaces.
* `theorem_1_1_of_callees`: `Theorem11Callees → EdgeColoringStatement`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Modular callee interfaces for Theorem 1.1 -/

/-- Procedure names belonging to the Section-10 / `Wrap-Up` / main algorithm modules (none of
which is intercepted by `dp.isHash`). -/
def theorem11NonDictNames : List String :=
  ["vizingMain", "log2Word", "initRange", "eulerColor", "wrapUp",
   "countUncol", "wrapThreshold", "writeOutput"] ++ sec10DetNames

/-- Static program layout for Theorem 1.1: one fixed WordRAM program `p` placing
`vizingMainMod` at index `0` together with `log2WordMod`, `initRangeMod`, `eulerColorMod`,
`wrapUpMod`, `wrapUpDetMod`, `writeOutputMod`, `sec10BaseMod`, `graphMod`, `arrayMod`, and
the five restarting-dictionary entry points `dp : DS9.RDictProcs`. -/
structure Theorem11Layout where
  /-- Scratch, dictionary-capacity, and word-size configuration. -/
  mCfg : MainCfg
  /-- Fixed linear-word-size constant compiled into `vizingMainProg` for computing `bWord = w / 2`. -/
  cProg : ℕ
  /-- One fixed WordRAM program (independent of `d, n, G, es`). -/
  p : Program
  /-- Module placement map assigning procedure names to indices in `p`. -/
  idx : String → ℕ
  /-- Restarting-dictionary procedure indices and metadata (`rdictInit`, `rdictLookup`, ...). -/
  dp : DS9.RDictProcs
  /-- Procedure name of `rdictInit` inside `idx`. -/
  rdictInitName : String := "rdictInit"
  /-- Procedure name of the `Extend-To` (Lemma 10.2) callee. -/
  extName : String
  /-- Procedure name of the batch Lemma 4.2 callee (`VizingColorRemainingMeets`). -/
  vizingRemName : String
  /-- Entry procedure `"vizingMain"` is placed at index `0`. -/
  hidx0 : idx "vizingMain" = 0
  /-- `rdictInitName` resolves to `dp.fInit`. -/
  hrdictInit : idx rdictInitName = dp.fInit
  /-- Module placements inside `p`. -/
  hmainMod : (vizingMainMod mCfg cProg rdictInitName).Placed p idx
  hlog2Mod : log2WordMod.Placed p idx
  hinitMod : initRangeMod.Placed p idx
  heulerMod : (eulerColorMod extName).Placed p idx
  hwrapMod : (wrapUpMod extName vizingRemName).Placed p idx
  hwrapDetMod : wrapUpDetMod.Placed p idx
  hwoMod : writeOutputMod.Placed p idx
  hsec10Mod : sec10BaseMod.Placed p idx
  hgraphMod : graphMod.Placed p idx
  harrayMod : arrayMod.Placed p idx
  /-- Dictionary private memory formula matches `DictWrap.rdictMemSize`. -/
  hdp_mem : dp.memSize = DictWrap.rdictMemSize
  /-- Hash-table mode: no color bound is set on dictionary inserts. -/
  hdp_cb : dp.colorBound = none
  /-- Hash-table mode: no key bound is set on dictionary inserts. -/
  hdp_kb : dp.keyBound = none
  /-- Dictionary minimum capacity matches `mCfg.dpKMin`. -/
  hdp_kMin : dp.kMin = mCfg.dpKMin
  /-- None of `theorem11NonDictNames` is intercepted by `dp.isHash`. -/
  hhash_nonDict : ∀ name ∈ theorem11NonDictNames, dp.isHash (idx name) = false
  /-- `vizingMain` and all reachable callees never call `dp.fClear` (the single shared dictionary
  stays open for the entire run). -/
  hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear
  /-- `cProg` covers both the algorithm/dictionary linear word bound and `derecMinC p`. -/
  hcProg_lin : mCfg.mainLinearWordC ≤ cProg
  hcProg_derec : derecMinC p ≤ cProg

/-- Top-down call-order certificate ensuring `L.p.IsGuarded` via `vizingMainProg_isGuarded`
(every procedure other than `eulerColor` calls strictly higher indices; `eulerColor` only recurses
on itself while strictly decreasing its depth parameter `d`, and calls strictly higher indices
otherwise). -/
structure Theorem11Guarded (L : Theorem11Layout) : Prop where
  h0_log2 : 0 < L.idx "log2Word"
  h0_rinit : 0 < L.dp.fInit
  h0_init : 0 < L.idx "initRange"
  h0_eul : 0 < L.idx "eulerColor"
  h0_wrap : 0 < L.idx "wrapUp"
  h0_wo : 0 < L.idx "writeOutput"
  heul_deg : L.idx "eulerColor" < L.idx "subMaxDeg"
  heul_base : L.idx "eulerColor" < L.idx "baseCaseColor"
  heul_prep : L.idx "eulerColor" < L.idx "eulerPrepPart"
  heul_post : L.idx "eulerColor" < L.idx "eulerPostComb"
  heul_ext : L.idx "eulerColor" < L.idx L.extName
  hother_nonrec : ∀ f s, f ≠ 0 → f ≠ L.idx "eulerColor" →
    L.p.procs[f]? = some s → ∀ g, s.Calls g → f < g

/-- Complete callee bundle for Theorem 1.1 (`EdgeColoringStatement`):
1. `layout` + `guarded`: one fixed guarded WordRAM program `p` with Section-10, `Wrap-Up`, and
   `vizingMain` modules placed.
2. **Callee 1 (`Extend-To`, Lemma 10.2 — `Vizing/ExtendProg/` & `Vizing/Sec8Prog/`)**:
   `ExtendToGenMeetsTail` directly under `DS9.rdictOracle`.
3. **Callee 2 (Batch Lemma 4.2 — `Vizing/BatchProg/SimpleBundle.lean`)**:
   `VizingColorRemainingMeets` directly under `DS9.rdictOracle`.
4. **Callee 3 (Dictionary backend — `Vizing/Dict/` & `Vizing/DictWrap/`)**:
   `DictWrap.RDictPlaced` (uniform attempt cost `≤ K_att`) and `DictWrap.DictProp56Hyp`
   (`8 * C_fail ≤ dp.kMin ^ 7`). -/
structure Theorem11Callees where
  layout : Theorem11Layout
  guarded : Theorem11Guarded layout
  /-- Uniform upper bound on `DictWrap.rdictAttemptCostK (hRDict x).B` (independent of `x`). -/
  K_att : ℕ
  /-- **Callee 1 (`Extend-To`, Lemma 10.2 — `Vizing/ExtendProg/` & `Vizing/Sec8Prog/`)**. -/
  hExtendTo : ∀ (x : SimpleGraphInput) (K : ℕ),
    ExtendToGenMeetsTail layout.mCfg.extCfg K
      (DS9.rdictOracle (linearWordSize layout.cProg x.enc) layout.dp
        (layout.mCfg.mainIsPriv x.n x.es.length))
      (linearWordSize layout.cProg x.enc) layout.p (layout.idx layout.extName)
  /-- **Callee 2 (Batch Lemma 4.2 — `Vizing/BatchProg/SimpleBundle.lean`)**. -/
  hVizingRem : ∀ (x : SimpleGraphInput) (K : ℕ),
    VizingColorRemainingMeets layout.mCfg.vCfg K
      (DS9.rdictOracle (linearWordSize layout.cProg x.enc) layout.dp
        (layout.mCfg.mainIsPriv x.n x.es.length))
      (linearWordSize layout.cProg x.enc) layout.p (layout.idx layout.vizingRemName)
  /-- **Callee 3a (Restarting dictionary placement + `DictBackendPriv` — `Vizing/DictWrap/`)**. -/
  hRDict : ∀ (x : SimpleGraphInput),
    DictWrap.RDictPlaced (linearWordSize layout.cProg x.enc) layout.p layout.dp
  hRDict_cost : ∀ (x : SimpleGraphInput), DictWrap.rdictAttemptCostK (hRDict x).B ≤ K_att
  /-- **Callee 3b (Proposition 5.6 dictionary failure bound — `Vizing/Dict/`)**. -/
  hProp56 : ∀ (x : SimpleGraphInput),
    DictWrap.DictProp56Hyp (linearWordSize layout.cProg x.enc) layout.p
      (hRDict x).fCreate (hRDict x).fLookup (hRDict x).fDelete (hRDict x).fInsert
  hProp56_kMin : ∀ (x : SimpleGraphInput), 8 * (hProp56 x).C_fail ≤ layout.dp.kMin ^ 7

/-! ### Private leaf `NoOracle`, guardedness, `PrivCapLe`, and entry-spec helpers -/

private theorem log2WordProg_noCalls (g : ℕ) : ¬ log2WordProg.DirectCalls g := by
  unfold log2WordProg; simp [Stmt.DirectCalls]

private theorem initRangeProg_noCalls (g : ℕ) : ¬ initRangeProg.DirectCalls g := by
  unfold initRangeProg; simp [Stmt.DirectCalls, forRange, forUp]

private theorem countUncolProg_noCalls (g : ℕ) : ¬ countUncolProg.DirectCalls g := by
  unfold countUncolProg; simp [Stmt.DirectCalls, forRange, forUp]

private theorem wrapThresholdProg_noCalls (g : ℕ) : ¬ wrapThresholdProg.DirectCalls g := by
  unfold wrapThresholdProg; simp [Stmt.DirectCalls]

private theorem writeOutput_noCalls (g : ℕ) : ¬ writeOutput.DirectCalls g := by
  unfold writeOutput; simp [Stmt.DirectCalls, forRange, forUp]

private theorem layout_call_none {L : Theorem11Layout} {w : ℕ} {isPriv : ℕ → Bool}
    (name : String) (hmem : name ∈ theorem11NonDictNames) :
    (DS9.rdictOracle w L.dp isPriv).call (L.idx name) = none := by
  simp [DS9.rdictOracle, Oracle.ofModel, L.hhash_nonDict name hmem]

private theorem callees_isGuarded (C : Theorem11Callees) : C.layout.p.IsGuarded := by
  let L := C.layout
  let G := C.guarded
  have hp0 : L.p.procs[0]? = some (vizingMainProg L.mCfg.vertArrays L.mCfg.poolSlope
      L.mCfg.poolConst L.mCfg.dictCapConst L.mCfg.dpKMin L.cProg (L.idx "log2Word") L.dp.fInit
      (L.idx "initRange") (L.idx "eulerColor") (L.idx "wrapUp") (L.idx "writeOutput")) := by
    rw [← L.hidx0, ← L.hrdictInit]
    exact L.hmainMod.get (n := "vizingMain") (by simp [vizingMainMod]; rfl)
  have heul : L.p.procs[L.idx "eulerColor"]? = some (eulerColorProg (L.idx "subMaxDeg")
      (L.idx "baseCaseColor") (L.idx "eulerPrepPart") (L.idx "eulerPostComb")
      (L.idx L.extName) (L.idx "eulerColor")) :=
    L.heulerMod.get (n := "eulerColor") (by simp [eulerColorMod]; rfl)
  exact vizingMainProg_isGuarded hp0 G.h0_log2 G.h0_rinit G.h0_init G.h0_eul G.h0_wrap G.h0_wo
    heul G.heul_deg G.heul_base G.heul_prep G.heul_post G.heul_ext G.hother_nonrec

private theorem mainIsPriv_privCapLe (mCfg : MainCfg) (n m : ℕ) :
    DictWrap.PrivCapLe (mCfg.mainIsPriv n m) DictWrap.rdictMemSize (mCfg.effDictCap m) := by
  unfold MainCfg.mainIsPriv MainCfg.effDictCap
  by_cases hm0 : m = 0
  · simp [hm0, DictWrap.privCapLe_false]
  · simp only [hm0, ↓reduceIte]
    have hmem : mCfg.dictMemSize m = DictWrap.rdictMemSize (mCfg.dictCap m) := by
      unfold MainCfg.dictMemSize; exact (DictWrap.rdictMemSize_eq (mCfg.dictCap m)).symm
    rw [hmem]
    exact DictWrap.privCapLe_interval (mCfg.algSpace n m) (mCfg.dictCap m)

/-- Entry-level `OMeetsP` for `C.layout.p` procedure `0` directly under unlogged
`DS9.rdictOracle w L.dp isPriv`, formatted for
`DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1`. -/
private theorem callees_main_omeetsP (C : Theorem11Callees) (x : SimpleGraphInput) (d : ℕ) :
    let L := C.layout
    let w := linearWordSize L.cProg x.enc
    let isPriv := L.mCfg.mainIsPriv x.n x.es.length
    OMeetsP (DS9.rdictOracle w L.dp isPriv) w L.p 0
      (entryOSpecFor (DS9.rdictOracle w L.dp isPriv) w SimpleGraphInput.enc
        (fun y ds =>
          ds (3, 0) = none ∧
          w = linearWordSize L.cProg y.enc ∧
          L.mCfg.wordBound y.n y.es.length < 2 ^ w ∧
          (∀ a < L.mCfg.algSpace y.n y.es.length, isPriv a = false) ∧
          (1 ≤ y.es.length →
            L.dp.kMin = L.mCfg.dpKMin ∧
            L.dp.memSize (L.mCfg.dictCap y.es.length) = L.mCfg.dictMemSize y.es.length ∧
            L.dp.colorBound = none ∧
            L.dp.keyBound = none ∧
            ∀ a, L.mCfg.algSpace y.n y.es.length ≤ a →
              a < L.mCfg.algSpace y.n y.es.length + L.mCfg.dictMemSize y.es.length → isPriv a = true))
        (fun y => mainAlgConst L.mCfg d * (y.es.length * Nat.log 2 y.n + 1))
        (fun y _ out _ => y.IsValidColoring out))
      (fun y _ _ => 2 * (((max y.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := by
  intro L w isPriv
  set O := DS9.rdictOracle w L.dp isPriv
  have hO0 : O.call 0 = none := by
    rw [← L.hidx0]; exact layout_call_none "vizingMain" (by simp [theorem11NonDictNames])
  have hp0 : L.p.procs[0]? = some (vizingMainProg L.mCfg.vertArrays L.mCfg.poolSlope
      L.mCfg.poolConst L.mCfg.dictCapConst L.mCfg.dpKMin L.cProg (L.idx "log2Word") L.dp.fInit
      (L.idx "initRange") (L.idx "eulerColor") (L.idx "wrapUp") (L.idx "writeOutput")) := by
    rw [← L.hidx0, ← L.hrdictInit]
    exact L.hmainMod.get (n := "vizingMain") (by simp [vizingMainMod]; rfl)
  have hp_log2 : L.p.procs[L.idx "log2Word"]? = some log2WordProg :=
    L.hlog2Mod.get (n := "log2Word") (by simp [log2WordMod]; rfl)
  have hp_init : L.p.procs[L.idx "initRange"]? = some initRangeProg :=
    L.hinitMod.get (n := "initRange") (by simp [initRangeMod]; rfl)
  have hp_eul : L.p.procs[L.idx "eulerColor"]? = some (eulerColorProg (L.idx "subMaxDeg")
      (L.idx "baseCaseColor") (L.idx "eulerPrepPart") (L.idx "eulerPostComb")
      (L.idx L.extName) (L.idx "eulerColor")) :=
    L.heulerMod.get (n := "eulerColor") (by simp [eulerColorMod]; rfl)
  have hp_wrap : L.p.procs[L.idx "wrapUp"]? = some (wrapUpProg (L.idx "countUncol")
      (L.idx "wrapThreshold") (L.idx L.extName) (L.idx L.vizingRemName)) :=
    L.hwrapMod.get (n := "wrapUp") (by simp [wrapUpMod]; rfl)
  have hp_cnt : L.p.procs[L.idx "countUncol"]? = some countUncolProg :=
    L.hwrapDetMod.get (n := "countUncol") (by simp [wrapUpDetMod]; rfl)
  have hp_thr : L.p.procs[L.idx "wrapThreshold"]? = some wrapThresholdProg :=
    L.hwrapDetMod.get (n := "wrapThreshold") (by simp [wrapUpDetMod]; rfl)
  have hp_wo : L.p.procs[L.idx "writeOutput"]? = some writeOutput :=
    L.hwoMod.get (n := "writeOutput") (by simp [writeOutputMod]; rfl)
  have hlog2_mp := log2WordProg_meetsPriv (w := w) hp_log2
  have hlog2_no : L.p.NoOracle O (L.idx "log2Word") :=
    noOracle_of_noCalls (layout_call_none "log2Word" (by simp [theorem11NonDictNames]))
      hp_log2 log2WordProg_noCalls
  have hinit_mp := initRangeProg_meetsPriv (w := w) hp_init
  have hinit_no : L.p.NoOracle O (L.idx "initRange") :=
    noOracle_of_noCalls (layout_call_none "initRange" (by simp [theorem11NonDictNames]))
      hp_init initRangeProg_noCalls
  have hcnt_mp := countUncolProg_meetsPriv (w := w) hp_cnt
  have hcnt_no : L.p.NoOracle O (L.idx "countUncol") :=
    noOracle_of_noCalls (layout_call_none "countUncol" (by simp [theorem11NonDictNames]))
      hp_cnt countUncolProg_noCalls
  have hthr_mp := wrapThresholdProg_meetsPriv (w := w) hp_thr
  have hthr_no : L.p.NoOracle O (L.idx "wrapThreshold") :=
    noOracle_of_noCalls (layout_call_none "wrapThreshold" (by simp [theorem11NonDictNames]))
      hp_thr wrapThresholdProg_noCalls
  have hwo_mp := writeOutput_meetsPriv (w := w) hp_wo
  have hwo_no : L.p.NoOracle O (L.idx "writeOutput") :=
    noOracle_of_noCalls (layout_call_none "writeOutput" (by simp [theorem11NonDictNames]))
      hp_wo writeOutput_noCalls
  have hsec10_mp := sec10BaseMod_meetsPriv (w := w) L.hsec10Mod L.hgraphMod L.harrayMod
  have hsec10_no := sec10BaseMod_noOracle (O := O) L.hsec10Mod L.hgraphMod L.harrayMod
    (fun name hmem => layout_call_none name (by simp [theorem11NonDictNames, hmem]))
  have heuler : ∀ K, OMeetsP O w L.p (L.idx "eulerColor")
      ((eulerTopOSpec L.mCfg.extCfg.toExtendToCfg K w).withCost fun y _ =>
        eulerWhpConst L.mCfg.extCfg.toExtendToCfg d * (y.es.length * Nat.log 2 (max y.n 2) + 1))
      (fun y _ _ =>
        if (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg ≤ 2 then 0
        else (((max y.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := fun K =>
    eulerColorProg_top_omeetsP (cfg := L.mCfg.extCfg.toExtendToCfg) (K := K)
      (layout_call_none "eulerColor" (by simp [theorem11NonDictNames])) hp_eul
      hsec10_mp.1 hsec10_no.1 hsec10_mp.2.2.1 hsec10_no.2.2.1
      hsec10_mp.2.2.2.1 hsec10_no.2.2.2.1 hsec10_mp.2.2.2.2 hsec10_no.2.2.2.2
      (C.hExtendTo x K).toEulerExtendTo d
  have hwrap : ∀ K, OMeetsP O w L.p (L.idx "wrapUp")
      ((wrapUpOSpec L.mCfg.wrapCfg K w).withCost fun y _ =>
        wrapUpWhpBudget L.mCfg.wrapCfg d y.n y.es.length)
      (fun y _ _ =>
        if ((EdgeGraph.ofEdgeList y.es y.hloop).uncolored (colOfList y.es.length y.col)).card ≤
            wrapUpProgThreshold y.n then 0
        else (((max y.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := fun K =>
    wrapUpProg_omeetsP (cfg := L.mCfg.wrapCfg) (K := K)
      (layout_call_none "wrapUp" (by simp [theorem11NonDictNames])) hp_wrap
      hcnt_mp hcnt_no hthr_mp hthr_no (C.hExtendTo x K) (C.hVizingRem x K) d
  exact vizingMainProg_omeetsP_entry (mCfg := L.mCfg) hO0 hp0
    hlog2_mp hlog2_no hinit_mp hinit_no hwo_mp hwo_no d heuler hwrap

/-! ### Conditional Theorem 1.1 (`EdgeColoringStatement`) -/

/-- **Theorem 1.1 (`EdgeColoringStatement`) from the three callee interfaces:**
given `Theorem11Callees` (general `Extend-To` Lemma 10.2 from `Vizing/ExtendProg/`, batch Lemma
4.2 from `Vizing/BatchProg/SimpleBundle.lean`, and `RDictPlaced` + `DictProp56Hyp` from
`Vizing/Dict/` and `Vizing/DictWrap/`),
`EdgeColoringStatement` holds verbatim: the single non-recursive program
`H := WordRAM.Derec.compileHost C.layout.p` at `linearWordSize (C.layout.cProg + 1)` finds a
`(Δ + 1)`-edge coloring of every simple graph `G` in `O(m log₂ n + 1)` time with probability at
least `1 - (max n 2)^{-d}`. -/
theorem theorem_1_1_of_callees (C : Theorem11Callees) : EdgeColoringStatement := by
  let L := C.layout
  -- Step 1: Compile `L.p` to `H := compileHost L.p` via `derec_linear_explicit` at `c = L.cProg`.
  obtain ⟨A, B, C_d, hderec⟩ := derec_linear_explicit L.p (callees_isGuarded C)
  refine ⟨L.cProg + 1, WordRAM.Derec.compileHost L.p,
    WordRAM.Derec.compileHost_isNonRecursive L.p, fun d => ?_⟩
  -- Step 2: Choose the time constant `K` for confidence parameter `d`.
  set C_cap : ℕ := 16 + L.mCfg.dictCapConst + L.mCfg.dpKMin
  set K_dict : ℕ := C.K_att * (8 * mainAlgConst L.mCfg d + 16 + (16 * (d + 2) + 28) * C_cap)
  set K_pre : ℕ := mainAlgConst L.mCfg d + 2 + K_dict
  set K : ℕ := A * K_pre + 5 * B + C_d
  refine ⟨K, fun n G hdec es hes => ?_⟩
  set x : SimpleGraphInput := ⟨n, G, hdec, es, hes⟩
  set w : ℕ := linearWordSize L.cProg x.enc
  set m : ℕ := es.length
  set isPriv : ℕ → Bool := L.mCfg.mainIsPriv n m
  set K_eff : ℕ := L.mCfg.effDictCap m
  have hm_card : G.edgeFinset.card = m := by
    have h1 := EdgeGraph.card_edges_ofSimpleGraph hes
    have h2 : (EdgeGraph.ofSimpleGraph G es hes).edges.card = m := by
      simp [EdgeGraph.ofSimpleGraph, EdgeGraph.ofEdgeList, m]
    omega
  -- Step 3: Entry `OMeetsP` under unlogged `DS9.rdictOracle` +
  -- `DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1`.
  set T_A : SimpleGraphInput → ℕ := fun y => mainAlgConst L.mCfg d * (y.es.length * Nat.log 2 y.n + 1)
  have hmain := callees_main_omeetsP C x d
  have hhash0 : L.dp.isHash 0 = false := by
    rw [← L.hidx0]; exact L.hhash_nonDict "vizingMain" (by simp [theorem11NonDictNames])
  have hwb_x : L.mCfg.wordBound n m < 2 ^ w := L.mCfg.mainLinearWordC_bounds L.hcProg_lin n es
  have hlen_x : x.enc.length < 2 ^ w := length_lt_two_pow_linearWordSize L.cProg x.enc
  have hwords_x : ∀ v ∈ x.enc, v < 2 ^ w :=
    fun _ hv => lt_two_pow_linearWordSize_of_mem L.cProg hv
  have hpriv_alg : ∀ a < L.mCfg.algSpace n m, isPriv a = false := L.mCfg.mainIsPriv_alg n m
  have hpriv_in : ∀ a < x.enc.length, isPriv a = false := fun a ha => by
    have hlen : x.enc.length = 2 * m + 2 := length_encodeGraph n es
    have hle : 2 * m + 2 ≤ L.mCfg.algSpace n m := by unfold MainCfg.algSpace; omega
    exact hpriv_alg a (by omega)
  have hvalid_x :
      DS9.DictState.empty (3, 0) = none ∧
      w = linearWordSize L.cProg x.enc ∧
      L.mCfg.wordBound x.n x.es.length < 2 ^ w ∧
      (∀ a < L.mCfg.algSpace x.n x.es.length, isPriv a = false) ∧
      (1 ≤ x.es.length →
        L.dp.kMin = L.mCfg.dpKMin ∧
        L.dp.memSize (L.mCfg.dictCap x.es.length) = L.mCfg.dictMemSize x.es.length ∧
        L.dp.colorBound = none ∧
        L.dp.keyBound = none ∧
        ∀ a, L.mCfg.algSpace x.n x.es.length ≤ a →
          a < L.mCfg.algSpace x.n x.es.length + L.mCfg.dictMemSize x.es.length → isPriv a = true) := by
    refine ⟨rfl, rfl, hwb_x, hpriv_alg, fun hm1 => ⟨L.hdp_kMin, ?_, L.hdp_cb, L.hdp_kb, L.mCfg.mainIsPriv_dict hm1⟩⟩
    rw [L.hdp_mem]; exact DictWrap.rdictMemSize_eq (L.mCfg.dictCap m)
  have hcomb := DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1
    (C.hRDict x) (C.hProp56 x) L.hdp_mem L.hdp_cb L.hdp_kb (C.hProp56_kMin x)
    (mainIsPriv_privCapLe L.mCfg n m) hhash0 L.hNoClear hmain
    hvalid_x rfl hlen_x hwords_x hpriv_in (fun _ _ h => h) n (d + 2)
  -- Step 4: Bound dictionary + algorithm failure by `(max n 2)^{-d}` and time by `K_pre * (m log n + 1)`.
  have hprob_ge : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
      1 - (2 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ +
        ((max (n : ℝ≥0∞) 2)⁻¹ ^ (d + 2)) / 2) := by
    have hmax_cast : (max (n : ℝ≥0∞) 2) = ((max n 2 : ℕ) : ℝ≥0∞) := by
      rcases le_total n 2 with h | h
      · have h' : (n : ℝ≥0∞) ≤ 2 := by exact_mod_cast h
        rw [max_eq_right h, max_eq_right h']; norm_num
      · have h' : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast h
        rw [max_eq_left h, max_eq_left h']
    have hhalf_le : ((max (n : ℝ≥0∞) 2)⁻¹ ^ (d + 2)) / 2 ≤
        (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
      rw [hmax_cast, ← ENNReal.inv_pow]
      refine ENNReal.div_le_of_le_mul ?_
      calc (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹
          = (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ * 2 := mul_le_mul' le_rfl (by norm_num)
    have h3 : 2 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ +
        ((max (n : ℝ≥0∞) 2)⁻¹ ^ (d + 2)) / 2 ≤
        (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
      have hsum : 2 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ +
          ((max (n : ℝ≥0∞) 2)⁻¹ ^ (d + 2)) / 2 ≤
          3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
        have h3eq : (3 : ℝ≥0∞) * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ =
            2 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ + (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
          ring
        rw [h3eq]
        exact add_le_add le_rfl hhalf_le
      exact le_trans hsum (three_mul_inv_pow_max_two_le n d)
    exact tsub_le_tsub_left h3 1
  have hdict_time_le :
      DictWrap.rdictTimeOneThm11 (DictWrap.rdictAttemptCostK (C.hRDict x).B) n (d + 2) (T_A x) K_eff ≤
        K_dict * (m * Nat.log 2 n + 1) := by
    by_cases hm0 : m = 0
    · have hK0 : K_eff = 0 := by dsimp only [K_eff, MainCfg.effDictCap]; simp [hm0]
      rw [hK0, DictWrap.rdictTimeOneThm11_zero]
      exact Nat.zero_le _
    · have hm1 : 1 ≤ m := by omega
      have hn2 : 2 ≤ n := two_le_n_of_edges_pos x hm1
      have hmax_n : max n 2 = n := Nat.max_eq_left hn2
      have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      have hK_le : K_eff ≤ C_cap * m := by
        have h1 : K_eff = L.mCfg.dictCap m := by
          dsimp only [K_eff, MainCfg.effDictCap]; simp [hm0]
        rw [h1]; unfold MainCfg.dictCap
        have hconst_m : L.mCfg.dictCapConst + L.mCfg.dpKMin ≤
            (L.mCfg.dictCapConst + L.mCfg.dpKMin) * m := Nat.le_mul_of_pos_right _ hm1
        have hdist : C_cap * m = 16 * m + (L.mCfg.dictCapConst + L.mCfg.dpKMin) * m := by
          dsimp only [C_cap]; ring
        omega
      have hterm1 : 8 * (T_A x + 2) ≤ (8 * mainAlgConst L.mCfg d + 16) * (m * Nat.log 2 n + 1) := by
        dsimp only [T_A, x, m]
        have hdist : (8 * mainAlgConst L.mCfg d + 16) * (es.length * Nat.log 2 n + 1) =
            8 * (mainAlgConst L.mCfg d * (es.length * Nat.log 2 n + 1)) +
            16 * (es.length * Nat.log 2 n + 1) := by ring
        have h1 : 1 ≤ es.length * Nat.log 2 n + 1 := by omega
        omega
      have hterm2 : (8 * (d + 2) * (Nat.log 2 (max n 2) + 1) + 28) * K_eff ≤
          ((16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n + 1) := by
        rw [hmax_n]
        have hcoef : 8 * (d + 2) * (Nat.log 2 n + 1) + 28 ≤ (16 * (d + 2) + 28) * Nat.log 2 n := by
          have h1 : 8 * (d + 2) * (Nat.log 2 n + 1) ≤ 16 * (d + 2) * Nat.log 2 n := by
            have : Nat.log 2 n + 1 ≤ 2 * Nat.log 2 n := by omega
            have hmul := Nat.mul_le_mul_left (8 * (d + 2)) this
            have hr : 8 * (d + 2) * (2 * Nat.log 2 n) = 16 * (d + 2) * Nat.log 2 n := by ring
            omega
          have h2 : 28 ≤ 28 * Nat.log 2 n := Nat.le_mul_of_pos_right 28 hlog1
          have hdist : (16 * (d + 2) + 28) * Nat.log 2 n =
              16 * (d + 2) * Nat.log 2 n + 28 * Nat.log 2 n := by ring
          omega
        calc (8 * (d + 2) * (Nat.log 2 n + 1) + 28) * K_eff
            ≤ ((16 * (d + 2) + 28) * Nat.log 2 n) * (C_cap * m) := Nat.mul_le_mul hcoef hK_le
          _ = ((16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n) := by ring
          _ ≤ ((16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n + 1) :=
              Nat.mul_le_mul_left _ (by omega)
      have hinner : 8 * (T_A x + 2) + (8 * (d + 2) * (Nat.log 2 (max n 2) + 1) + 28) * K_eff ≤
          (8 * mainAlgConst L.mCfg d + 16 + (16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n + 1) := by
        have hdist : (8 * mainAlgConst L.mCfg d + 16 + (16 * (d + 2) + 28) * C_cap) *
              (m * Nat.log 2 n + 1) =
            (8 * mainAlgConst L.mCfg d + 16) * (m * Nat.log 2 n + 1) +
            ((16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n + 1) := by ring
        omega
      calc DictWrap.rdictTimeOneThm11 (DictWrap.rdictAttemptCostK (C.hRDict x).B) n (d + 2) (T_A x) K_eff
          ≤ DictWrap.rdictAttemptCostK (C.hRDict x).B *
              (8 * (T_A x + 2) + (8 * (d + 2) * (Nat.log 2 (max n 2) + 1) + 28) * K_eff) :=
            DictWrap.rdictTimeOneThm11_le _ _ _ _ _
        _ ≤ C.K_att *
              ((8 * mainAlgConst L.mCfg d + 16 + (16 * (d + 2) + 28) * C_cap) * (m * Nat.log 2 n + 1)) :=
            Nat.mul_le_mul (C.hRDict_cost x) hinner
        _ = K_dict * (m * Nat.log 2 n + 1) := by dsimp only [K_dict]; ring
  -- Step 5: Transport through `derec_linear_explicit` into `ColorsWithin`.
  have hderec_x := hderec L.cProg L.hcProg_derec x.enc
    (fun out k => x.IsValidColoring out ∧
      k ≤ (T_A x + 2) +
        DictWrap.rdictTimeOneThm11 (DictWrap.rdictAttemptCostK (C.hRDict x).B) n (d + 2) (T_A x) K_eff)
  have hmono : coins {ω | ∃ y k cost,
        RunsTo (linearWordSize (L.cProg + 1) x.enc) (WordRAM.Derec.compileHost L.p) x.enc ω y cost ∧
        (x.IsValidColoring y ∧
          k ≤ (T_A x + 2) +
            DictWrap.rdictTimeOneThm11 (DictWrap.rdictAttemptCostK (C.hRDict x).B) n (d + 2) (T_A x) K_eff) ∧
        cost ≤ A * k + B * (x.enc.length + y.length) + C_d} ≤
      coins (ColorsWithin (linearWordSize (L.cProg + 1) (encodeGraph n es))
        (WordRAM.Derec.compileHost L.p) G es (G.maxDegree + 1)
        (K * (G.edgeFinset.card * Nat.log 2 n + 1))) := by
    refine measure_mono fun ω ⟨y, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩ => ?_
    refine ⟨y, cost, hrun, hcol, ?_⟩
    rw [hm_card]
    have hylen : y.length = m := by
      obtain ⟨χ, _, rfl⟩ := hcol; simp [x, m]
    have hxy_le : x.enc.length + y.length ≤ 5 * (m * Nat.log 2 n + 1) := by
      have hxlen : x.enc.length = 2 * m + 2 := length_encodeGraph n es
      by_cases hm0 : m = 0
      · omega
      · have hn2 : 2 ≤ n := two_le_n_of_edges_pos x (by dsimp only [x, m]; omega)
        have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
        have hm_le : m ≤ m * Nat.log 2 n := Nat.le_mul_of_pos_right m (by omega)
        omega
    have hk_le : k ≤ K_pre * (m * Nat.log 2 n + 1) := by
      have h1 : 1 ≤ m * Nat.log 2 n + 1 := by omega
      have h2 : 2 ≤ 2 * (m * Nat.log 2 n + 1) := by omega
      dsimp only [K_pre, T_A, x, m] at hk hdict_time_le ⊢
      have hdist : (mainAlgConst L.mCfg d + 2 + K_dict) * (es.length * Nat.log 2 n + 1) =
          mainAlgConst L.mCfg d * (es.length * Nat.log 2 n + 1) +
          2 * (es.length * Nat.log 2 n + 1) +
          K_dict * (es.length * Nat.log 2 n + 1) := by ring
      omega
    have hcost_le : A * k + B * (x.enc.length + y.length) + C_d ≤ K * (m * Nat.log 2 n + 1) := by
      have h1 : A * k ≤ A * (K_pre * (m * Nat.log 2 n + 1)) := Nat.mul_le_mul_left A hk_le
      have h2 : B * (x.enc.length + y.length) ≤ B * (5 * (m * Nat.log 2 n + 1)) :=
        Nat.mul_le_mul_left B hxy_le
      have h3 : C_d ≤ C_d * (m * Nat.log 2 n + 1) := Nat.le_mul_of_pos_right C_d (by omega)
      have hdist : K * (m * Nat.log 2 n + 1) =
          A * (K_pre * (m * Nat.log 2 n + 1)) + B * (5 * (m * Nat.log 2 n + 1)) +
          C_d * (m * Nat.log 2 n + 1) := by dsimp only [K]; ring
      omega
    exact le_trans hcost hcost_le
  exact le_trans hprob_ge (le_trans hcomb (le_trans hderec_x hmono))

end Vizing
