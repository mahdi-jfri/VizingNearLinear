module

public import WordRAM.Module
public import WordRAM.Space
public import WordRAM.Sep.Layout
public import WordRAM.Entry
public import WordRAM.Wide.Pos
public import Vizing.Statement.Main
public import Vizing.Graph.Module
public import Vizing.DS.IdxSet
public import Vizing.Prob.UniformRules
public import Vizing.MSVAProg.LemmaC4Prog
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bundled WordRAM module, native non-recursion, and `O(n + m)` space for MSVA

Bundles all 47 MSVA WordRAM procedures of `Vizing/MSVAProg/` into a single `Module String`
(`msvaMod`), ordered strictly top-down (every caller precedes all its callees), depending only on
four leaf procedures (`"idxSetGet"`, `"idxSetDelete"`, `"nextPow2Mask"`, `"bitLength"`).

Main exports:
- `msvaMod : Module String`, `msvaLeafMod : Module String`,
  `msvaProg : Program := link [msvaMod, msvaLeafMod]`.
- `msvaMod_names_nodup`, `msvaProg_names_nodup`.
- `msvaProg_isNonRecursive : msvaProg.IsNonRecursive` — proved **natively** without `derec` via
  the decidable `stmtCallsAbove` check (`Vizing/Graph/Module.lean`).
- `msvaIterCutoff_keepsPos`: `WordRAM.Wide.KeepsPos w p (idx "msvaIterCutoff")` for any program
  placing `msvaMod` and `"bitLength"` (via `WordRAM.Wide.keepsPos_of_closed`).
- Placed specifications for any program placing `msvaMod` and the four leaf procedures (and
  specialized to `msvaProg`), proved once parametrically over every private memory region
  `isPriv : ℕ → Bool` (see `README.md`, "The dictionaries") and liftable to any oracle via
  `MeetsPriv.toOracle`, `MeetsPPriv.toOracle`, `OMeetsTail.of_priv`,
  `msvaMod_lemmaC4Case2_tailOracle`, and `msvaMod_noOracle`:
  - `bitLength_meetsPriv`, `msvaAllNames`, `msvaMod_noOracle`,
  - `msvaMod_det_meetsPriv` / `msvaMod_det_meets` (deterministic worst-case `MeetsPriv`/`Meets`),
  - `msvaMod_proposition_C_5_priv` / `msvaMod_proposition_C_5` (`MeetsPPriv`/`MeetsP`, failure `≤ 1 / 2`, loopless multigraphs),
  - `msvaMod_proposition_C_3_priv` / `msvaMod_proposition_C_3` (`MeetsPPriv`/`MeetsP`, failure `≤ 1 / 2`, simple graphs),
  - `msvaMod_colorOneEdge_omeetsTailPriv` / `msvaMod_colorOneEdge_omeetsTail` /
    `msvaMod_colorOneEdge_meetsTail` (`OMeetsTail`/`MeetsTail` for `msvaColorOneEdge`),
  - `msvaMod_lemmaC4Case2_tailPriv` / `msvaMod_lemmaC4Case2_tailOracle` / `msvaMod_lemmaC4Case2_tail`
    (`O(m)` time with `1 - n^{-d}` tail for Lemma C.4, Case 2, with all scratch returned zeroed).
- `msvaScratchSize`, `msvaScratchAssn`, `msvaScratch_eq_list_zero`, `msvaScratch_le_free`:
  contiguous zeroed scratch layout and split/recombine lemmas.
- `msvaScratchSize_linear_bound` & `msvaTotalMem_lt_two_pow_linearWordSize`: `O(n + m)` space
  bound under Lemma C.4 Case 2 (`Δ ^ 34 ≤ n / log n`), fitting inside
  `linearWordSize 24 (encodeGraph n es)`.
- `lemmaC4Case2_pre_satisfiable` & `lemmaC4Case2_hypotheses_nonvacuous`: general linear-space
  precondition satisfiability and a concrete matching witness showing all hypotheses of
  `lemmaC4Case2Prog_tail` and `lemmaC4Case2Prog_tail_simple` hold simultaneously.
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.MSVA MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. The `msvaMod` and `msvaLeafMod` modules -/

/-- All 47 MSVA procedures in strict top-down caller-before-callee order. Every procedure name is
prefixed with `"msva"` to avoid collisions when linked alongside `graphMod`, `dsMods`,
`uniformMod`, and `bitsMod`. Depends only on the four leaf procedures `"idxSetGet"`,
`"idxSetDelete"`, `"nextPow2Mask"`, and `"bitLength"`. -/
def msvaMod : Module String := ⟨[
  ("msvaLemmaC4Case2", fun idx =>
    lemmaC4Case2Prog (idx "msvaPow2Param") (idx "nextPow2Mask") (idx "msvaColorOneEdge")),
  ("msvaColorOneEdge", fun idx =>
    colorOneEdgeProg (idx "msvaAttempt")),
  ("msvaAttempt", fun idx =>
    msvaAttemptProg (idx "msvaIterCutoff") (idx "msvaFillRandShift")
      (idx "msvaAttemptDet") (idx "msvaZeroSlice")),
  ("msvaAttemptDet", fun idx =>
    msvaAttemptDetProg (idx "msvaPickSample2") (idx "idxSetGet")
      (idx "idxSetDelete") (idx "msvaRunCutoff")),
  ("msvaFillRandShift", fun _ => fillRandShiftProg),
  ("msvaPickSample2", fun _ => pickSample2Prog),
  ("msvaIterCutoff", fun idx =>
    msvaIterCutoffProg (idx "bitLength")),
  ("msvaPow2Param", fun idx =>
    msvaPow2ParamProg (idx "nextPow2Mask")),
  ("msvaRunCutoff", fun idx =>
    msvaRunCutoffProg (idx "msvaFirstChain") (idx "msvaStep") (idx "msvaAugment")
      (idx "msvaRollbackAll") (idx "msvaZeroSlice") (idx "msvaZeroSmall12")),
  ("msvaZeroSmall12", fun _ => zeroSmall12Prog),
  ("msvaStep", fun idx =>
    msvaStepProg (idx "msvaCommitCand") (idx "msvaNextChain") (idx "msvaScanIntersection")
      (idx "msvaZeroSlice") (idx "msvaRollbackTo")),
  ("msvaCommitCand", fun idx =>
    msvaCommitCandProg (idx "msvaShiftChain") (idx "msvaMarkFanVerts")
      (idx "msvaMarkPathIntEdges") (idx "msvaWalkPathVertex") (idx "msvaPushFrame")),
  ("msvaAugment", fun idx =>
    msvaAugmentProg (idx "msvaShiftChain") (idx "msvaFindCommonMissing")
      (idx "msvaZeroSlice") (idx "msvaCleanAllFrames")),
  ("msvaCleanAllFrames", fun idx =>
    cleanAllFramesProg (idx "msvaPopFrameCleanOnly")),
  ("msvaRollbackAll", fun idx =>
    rollbackAllProg (idx "msvaPopFrameUnshift")),
  ("msvaRollbackTo", fun idx =>
    rollbackToProg (idx "msvaPopFrameUnshift") (idx "msvaPopFrameRestore")),
  ("msvaPopFrameCleanOnly", fun idx =>
    popFrameCleanOnlyProg (idx "msvaMarkFanVerts") (idx "msvaMarkPathIntEdges")
      (idx "msvaZeroSlice")),
  ("msvaPopFrameRestore", fun idx =>
    popFrameRestoreProg (idx "msvaUnshiftChain") (idx "msvaMarkFanVerts")
      (idx "msvaMarkPathIntEdges") (idx "msvaCopySlice") (idx "msvaZeroSlice")),
  ("msvaPopFrameUnshift", fun idx =>
    popFrameUnshiftProg (idx "msvaUnshiftChain") (idx "msvaMarkFanVerts")
      (idx "msvaMarkPathIntEdges") (idx "msvaZeroSlice")),
  ("msvaPushFrame", fun idx =>
    pushFrameProg (idx "msvaCopySlice") (idx "msvaZeroSlice")),
  ("msvaCopySlice", fun _ => copySliceProg),
  ("msvaScanIntersection", fun idx =>
    scanIntersectionProg (idx "msvaScanFanVerts") (idx "msvaScanFanEdges")
      (idx "msvaScanPathTail")),
  ("msvaScanPathTail", fun idx =>
    scanPathTailProg (idx "msvaOtherEnd")),
  ("msvaScanFanEdges", fun _ => scanFanEdgesProg),
  ("msvaScanFanVerts", fun idx =>
    scanFanVertsProg (idx "msvaOtherEnd")),
  ("msvaWalkPathVertex", fun idx =>
    walkPathVertexProg (idx "msvaOtherEnd")),
  ("msvaMarkPathIntEdges", fun _ => markPathIntEdgesProg),
  ("msvaMarkFanVerts", fun idx =>
    markFanVertsProg (idx "msvaOtherEnd")),
  ("msvaNextChain", fun idx =>
    nextChainProg (idx "msvaNextVizingFan") (idx "msvaFindColorEdge")
      (idx "msvaNextMissingColor") (idx "msvaTraceFanMaxPath") (idx "msvaSelectFanPath")),
  ("msvaFirstChain", fun idx =>
    firstChainProg (idx "msvaFirstVizingFan") (idx "msvaFindColorEdge")
      (idx "msvaNextMissingColor") (idx "msvaSelectFanPath")),
  ("msvaSelectFanPath", fun idx =>
    selectFanPathProg (idx "msvaTraceFanMaxPath") (idx "msvaZeroSlice")
      (idx "msvaIsGoodPath")),
  ("msvaIsGoodPath", fun _ => isGoodPathProg),
  ("msvaTraceFanMaxPath", fun idx =>
    traceFanMaxPathProg (idx "msvaOtherEnd") (idx "msvaFindColorEdge")
      (idx "msvaShiftChain") (idx "msvaUnshiftChain") (idx "msvaProbeHasMore")),
  ("msvaProbeHasMore", fun idx =>
    probeHasMoreProg (idx "msvaFindColorEdge")),
  ("msvaZeroSlice", fun _ => zeroSliceProg),
  ("msvaNextVizingFan", fun idx =>
    nextVizingFanProg (idx "msvaVizingFan")),
  ("msvaFirstVizingFan", fun idx =>
    firstVizingFanProg (idx "msvaVizingFan")),
  ("msvaVizingFan", fun idx =>
    vizingFanProg (idx "msvaOtherEnd") (idx "msvaFindColorEdge") (idx "msvaNextMissingColor")
      (idx "msvaIteEq") (idx "msvaVizingFanClean")),
  ("msvaVizingFanClean", fun idx =>
    vizingFanClean (idx "msvaOtherEnd")),
  ("msvaIteEq", fun _ => iteEqProg),
  ("msvaFindCommonMissing", fun idx =>
    findCommonMissing (idx "msvaSetUsedInc")),
  ("msvaNextMissingColor", fun idx =>
    nextMissingColor (idx "msvaSetUsedInc")),
  ("msvaSetUsedInc", fun _ => setUsedInc),
  ("msvaUnshiftChain", fun _ => unshiftChainProg),
  ("msvaShiftChain", fun _ => shiftChainProg),
  ("msvaFindColorEdge", fun _ => findColorEdge),
  ("msvaOtherEnd", fun _ => otherEndProg)
]⟩

/-- The four pure leaf procedures (with zero outgoing calls) that `msvaMod` depends on. -/
def msvaLeafMod : Module String := ⟨[
  ("idxSetGet", fun _ => idxSetGet),
  ("idxSetDelete", fun _ => idxSetDelete),
  ("nextPow2Mask", fun _ => nextPow2Mask),
  ("bitLength", fun _ => bitLength)
]⟩

/-- Standalone linked MSVA WordRAM program (`msvaMod` + its 4 leaf procedures). -/
def msvaProg : Program := link [msvaMod, msvaLeafMod]

/-- Procedure-name index table for `msvaProg`. -/
def msvaIdx : String → ℕ := linkIndex [msvaMod, msvaLeafMod]

theorem msvaMod_names_nodup : msvaMod.names.Nodup :=
  nodup_of_check (by decide)

theorem msvaProg_names_nodup : (linkNames [msvaMod, msvaLeafMod]).Nodup :=
  nodup_of_check (by decide)

theorem msvaMod_placed_msvaProg : msvaMod.Placed msvaProg msvaIdx :=
  link_placed msvaProg_names_nodup (by simp)

theorem msvaLeafMod_placed_msvaProg : msvaLeafMod.Placed msvaProg msvaIdx :=
  link_placed msvaProg_names_nodup (by simp)

/-! ### 2. Native non-recursion (`Program.IsNonRecursive`, without `derec`) -/

/-- `msvaProg = link [msvaMod, msvaLeafMod]` is natively non-recursive (`Program.IsNonRecursive`):
every procedure at index `i` only calls procedures at indices `j > i`, verified directly without
`derec`. -/
theorem msvaProg_isNonRecursive : msvaProg.IsNonRecursive := by
  have hall : msvaProg.procs.zipIdx.all (fun q => stmtCallsAbove q.2 q.1) = true := by decide
  intro i s hs j hj
  have hmem : (s, i) ∈ msvaProg.procs.zipIdx := by
    rw [List.mem_iff_getElem]
    have hi : i < msvaProg.procs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs
      cases hs
    refine ⟨i, by rw [List.length_zipIdx]; exact hi, ?_⟩
    rw [List.getElem_zipIdx]
    simp only [Nat.zero_add]
    rw [List.getElem?_eq_getElem hi] at hs
    exact Prod.ext (Option.some.inj hs) rfl
  exact stmtCallsAbove_sound (List.all_eq_true.mp hall (s, i) hmem) j hj

/-! ### 3. `KeepsPos` for `msvaIterCutoff` and placed MSVA specifications -/

private theorem msvaMod_get {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx) (name : String) (b : Body String)
    (h : (name, b) ∈ msvaMod.procs) : p.procs[idx name]? = some (b idx) :=
  hm.get h

/-- `msvaIterCutoff` and `bitLength` use no `rand` and only call `bitLength`, so `msvaIterCutoff`
preserves the random-tape position `st.pos` (`WordRAM.Wide.KeepsPos`). -/
theorem msvaIterCutoff_keepsPos {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hbl : p.procs[idx "bitLength"]? = some bitLength) :
    WordRAM.Wide.KeepsPos w p (idx "msvaIterCutoff") := by
  have hcut_p : p.procs[idx "msvaIterCutoff"]? = some (msvaIterCutoffProg (idx "bitLength")) :=
    msvaMod_get hm "msvaIterCutoff" (fun idx => msvaIterCutoffProg (idx "bitLength")) (by simp [msvaMod])
  let S : Set ℕ := {idx "msvaIterCutoff", idx "bitLength"}
  have hS : ∀ f ∈ S, ∃ body, p.procs[f]? = some body ∧ body.NoRand ∧ body.CallsIn (S ∪ ∅) := by
    intro f hf
    rcases hf with rfl | rfl
    · refine ⟨msvaIterCutoffProg (idx "bitLength"), hcut_p, ?_, ?_⟩
      · simp [msvaIterCutoffProg, Stmt.NoRand]
      · simp [msvaIterCutoffProg, Stmt.CallsIn, S]
    · refine ⟨bitLength, hbl, ?_, ?_⟩
      · simp [bitLength, Stmt.NoRand]
      · simp [bitLength, Stmt.CallsIn]
  exact WordRAM.Wide.keepsPos_of_closed hS (fun _ h => absurd h (Set.notMem_empty _))
    (idx "msvaIterCutoff") (Or.inl rfl)

/-- Private-region-parametric `MeetsPriv` specification for `WordRAM.Std.bitLength`. -/
theorem bitLength_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some bitLength) :
    MeetsPriv w p f ((bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10) := by
  intro isPriv
  sep_enter x
  sep_words
  have hsw : Nat.size x ≤ w := Nat.size_le.2 hwords
  have hw : w < 2 ^ w := Nat.lt_two_pow_self
  sep_run
  sep_while (fun q : ℕ × ℕ => (⟨[q.1, q.2], (), q.2 + Nat.size q.1 = Nat.size x,
      12 * Nat.size q.1 + 5, []⟩ : OSInv Unit)) (fun q => q.1) from (x, 0) with ⟨y, k⟩
  · have hy := size_shiftRight_one (Nat.pos_of_ne_zero hcond)
    sep_run
  · simp only [Nat.size_zero, Nat.add_zero] at hinv
    sep_run

/-- All 51 procedure names reachable from `msvaMod` (the 47 procedures of `msvaMod` plus the four
pure leaf procedures `"idxSetGet"`, `"idxSetDelete"`, `"nextPow2Mask"`, `"bitLength"`). -/
def msvaAllNames : List String :=
  msvaMod.names ++ ["idxSetGet", "idxSetDelete", "nextPow2Mask", "bitLength"]

/-- Every procedure of `msvaMod` (and its four pure leaf procedures) never reaches an oracle index
of `O` whenever none of the 51 names in `msvaAllNames` is an oracle index of `O`. -/
theorem msvaMod_noOracle {σ : Type} {O : Oracle σ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    (hO : ∀ name ∈ msvaAllNames, O.call (idx name) = none)
    {name : String} (hname : name ∈ msvaAllNames) :
    p.NoOracle O (idx name) := by
  let S : ℕ → Prop := fun g => ∃ nm ∈ msvaAllNames, g = idx nm
  refine noOracle_of_closed S (fun g ⟨nm, hnm, hg⟩ => hg ▸ hO nm hnm) ?_ ⟨name, hname, rfl⟩
  intro g body h ⟨nm, hnm, hg⟩ hproc hdir
  subst hg
  have hmem : ∀ s : String, s ∈ msvaAllNames → S (idx s) := fun s hs => ⟨s, hs, rfl⟩
  revert h hdir
  rcases List.mem_append.mp hnm with hnm | hnm
  · obtain ⟨⟨nm', b⟩, hpair, hnm_eq⟩ := List.mem_map.mp hnm
    dsimp only at hnm_eq; subst hnm_eq
    rw [hm.get hpair] at hproc; cases hproc
    simp only [msvaMod, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp [forRange, forUp, Stmt.DirectCalls, or_imp, forall_and,
      lemmaC4Case2Prog, colorOneEdgeProg, msvaAttemptProg, msvaAttemptDetProg,
      fillRandShiftProg, pickSample2Prog, msvaIterCutoffProg, msvaPow2ParamProg,
      msvaRunCutoffProg, zeroSmall12Prog, msvaStepProg, msvaCommitCandProg,
      msvaAugmentProg, cleanAllFramesProg, rollbackAllProg, rollbackToProg,
      popFrameCleanOnlyProg, popFrameRestoreProg, popFrameUnshiftProg, pushFrameProg,
      copySliceProg, scanIntersectionProg, scanPathTailProg, scanFanEdgesProg,
      scanFanVertsProg, walkPathVertexProg, markPathIntEdgesProg, markFanVertsProg,
      nextChainProg, firstChainProg, selectFanPathProg, isGoodPathProg,
      traceFanMaxPathProg, probeHasMoreProg, zeroSliceProg, nextVizingFanProg,
      firstVizingFanProg, vizingFanProg, vizingFanClean, iteEqProg,
      findCommonMissing, nextMissingColor, setUsedInc, unshiftChainProg,
      shiftChainProg, findColorEdge, otherEndProg]
    all_goals repeat' apply And.intro
    all_goals (apply hmem; decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnm
    rcases hnm with rfl | rfl | rfl | rfl
    · rw [hget_p] at hproc; cases hproc; simp [idxSetGet, Stmt.DirectCalls]
    · rw [hdel_p] at hproc; cases hproc; simp [idxSetDelete, Stmt.DirectCalls]
    · rw [hmask_p] at hproc; cases hproc; simp [nextPow2Mask, Stmt.DirectCalls]
    · rw [hbl_p] at hproc; cases hproc; simp [bitLength, Stmt.DirectCalls]

/-- Private-region-parametric deterministic worst-case `MeetsPriv` specification for `msvaAttempt`
(plus the helper specs `msvaIterCutoff`, `msvaPow2Param`, `msvaAttemptDet`) in any program placing
`msvaMod` and its four leaf procedures. Liftable to any oracle via `MeetsPriv.toOracle` and
`msvaMod_noOracle`. -/
theorem msvaMod_det_meetsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsPriv w p (idx "msvaPow2Param")
      ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120) ∧
    MeetsPriv w p (idx "msvaIterCutoff")
      ((msvaIterCutoffSpec w).withCost fun a _ => 12 * Nat.size ((2 * a.1) / a.2) + 60) ∧
    MeetsPriv w p (idx "msvaAttemptDet")
      ((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) ∧
    MeetsPriv w p (idx "msvaAttempt")
      ((msvaAttemptSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card) := by
  -- Leaves
  have hget := idxSetGet_meetsListPriv (w := w) hget_p
  have hdel := idxSetDelete_meetsPriv (w := w) hdel_p
  have hmask := nextPow2Mask_meetsPriv (w := w) hmask_p
  have hbl := bitLength_meetsPriv (w := w) hbl_p
  have hother := otherEndProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaOtherEnd" (fun _ => otherEndProg) (by simp [msvaMod]))
  have hfindE := findColorEdge_meetsPriv (w := w)
    (msvaMod_get hm "msvaFindColorEdge" (fun _ => findColorEdge) (by simp [msvaMod]))
  have hshift := shiftChainProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaShiftChain" (fun _ => shiftChainProg) (by simp [msvaMod]))
  have hunshift := unshiftChainProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaUnshiftChain" (fun _ => unshiftChainProg) (by simp [msvaMod]))
  have hsetU := setUsedInc_meetsPriv (w := w)
    (msvaMod_get hm "msvaSetUsedInc" (fun _ => setUsedInc) (by simp [msvaMod]))
  have hnextM := nextMissingColor_meetsPriv
    (msvaMod_get hm "msvaNextMissingColor" (fun idx => nextMissingColor (idx "msvaSetUsedInc"))
      (by simp [msvaMod])) hsetU
  have hfindC := findCommonMissing_meetsPriv
    (msvaMod_get hm "msvaFindCommonMissing" (fun idx => findCommonMissing (idx "msvaSetUsedInc"))
      (by simp [msvaMod])) hsetU
  have hiteEq := iteEqProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaIteEq" (fun _ => iteEqProg) (by simp [msvaMod]))
  have hvClean := vizingFanClean_meetsPriv
    (msvaMod_get hm "msvaVizingFanClean" (fun idx => vizingFanClean (idx "msvaOtherEnd"))
      (by simp [msvaMod])) hother
  have hvFan := vizingFanProg_meetsPriv
    (msvaMod_get hm "msvaVizingFan"
      (fun idx => vizingFanProg (idx "msvaOtherEnd") (idx "msvaFindColorEdge")
        (idx "msvaNextMissingColor") (idx "msvaIteEq") (idx "msvaVizingFanClean"))
      (by simp [msvaMod])) hother hfindE hnextM hiteEq hvClean
  have hfirstFan := firstVizingFanProg_meetsPriv
    (msvaMod_get hm "msvaFirstVizingFan" (fun idx => firstVizingFanProg (idx "msvaVizingFan"))
      (by simp [msvaMod])) hvFan
  have hnextFan := nextVizingFanProg_meetsPriv
    (msvaMod_get hm "msvaNextVizingFan" (fun idx => nextVizingFanProg (idx "msvaVizingFan"))
      (by simp [msvaMod])) hvFan
  have hzero := zeroSliceProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaZeroSlice" (fun _ => zeroSliceProg) (by simp [msvaMod]))
  have hprobe := probeHasMoreProg_meetsPriv
    (msvaMod_get hm "msvaProbeHasMore" (fun idx => probeHasMoreProg (idx "msvaFindColorEdge"))
      (by simp [msvaMod])) hfindE
  have htrace := traceFanMaxPathProg_meetsPriv
    (msvaMod_get hm "msvaTraceFanMaxPath"
      (fun idx => traceFanMaxPathProg (idx "msvaOtherEnd") (idx "msvaFindColorEdge")
        (idx "msvaShiftChain") (idx "msvaUnshiftChain") (idx "msvaProbeHasMore"))
      (by simp [msvaMod])) hother hfindE hshift hunshift hprobe
  have hgood := isGoodPathProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaIsGoodPath" (fun _ => isGoodPathProg) (by simp [msvaMod]))
  have hselect := selectFanPathProg_meetsPriv
    (msvaMod_get hm "msvaSelectFanPath"
      (fun idx => selectFanPathProg (idx "msvaTraceFanMaxPath") (idx "msvaZeroSlice")
        (idx "msvaIsGoodPath"))
      (by simp [msvaMod])) htrace hzero hgood
  have hfirstC := firstChainProg_meetsPriv
    (msvaMod_get hm "msvaFirstChain"
      (fun idx => firstChainProg (idx "msvaFirstVizingFan") (idx "msvaFindColorEdge")
        (idx "msvaNextMissingColor") (idx "msvaSelectFanPath"))
      (by simp [msvaMod])) hfirstFan hfindE hnextM hselect
  have hnextC := nextChainProg_meetsPriv
    (msvaMod_get hm "msvaNextChain"
      (fun idx => nextChainProg (idx "msvaNextVizingFan") (idx "msvaFindColorEdge")
        (idx "msvaNextMissingColor") (idx "msvaTraceFanMaxPath") (idx "msvaSelectFanPath"))
      (by simp [msvaMod])) hnextFan hfindE hnextM htrace hselect
  have hmarkFV := markFanVertsProg_meetsPriv
    (msvaMod_get hm "msvaMarkFanVerts" (fun idx => markFanVertsProg (idx "msvaOtherEnd"))
      (by simp [msvaMod])) hother
  have hmarkPE := markPathIntEdgesProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaMarkPathIntEdges" (fun _ => markPathIntEdgesProg) (by simp [msvaMod]))
  have hwalkV := walkPathVertexProg_meetsPriv
    (msvaMod_get hm "msvaWalkPathVertex" (fun idx => walkPathVertexProg (idx "msvaOtherEnd"))
      (by simp [msvaMod])) hother
  have hscanFV := scanFanVertsProg_meetsPriv
    (msvaMod_get hm "msvaScanFanVerts" (fun idx => scanFanVertsProg (idx "msvaOtherEnd"))
      (by simp [msvaMod])) hother
  have hscanFE := scanFanEdgesProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaScanFanEdges" (fun _ => scanFanEdgesProg) (by simp [msvaMod]))
  have hscanPT := scanPathTailProg_meetsPriv
    (msvaMod_get hm "msvaScanPathTail" (fun idx => scanPathTailProg (idx "msvaOtherEnd"))
      (by simp [msvaMod])) hother
  have hscan := scanIntersectionProg_meetsPriv
    (msvaMod_get hm "msvaScanIntersection"
      (fun idx => scanIntersectionProg (idx "msvaScanFanVerts") (idx "msvaScanFanEdges")
        (idx "msvaScanPathTail"))
      (by simp [msvaMod])) hscanFV hscanFE hscanPT
  have hcopy := copySliceProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaCopySlice" (fun _ => copySliceProg) (by simp [msvaMod]))
  have hpush := pushFrameProg_meetsPriv
    (msvaMod_get hm "msvaPushFrame"
      (fun idx => pushFrameProg (idx "msvaCopySlice") (idx "msvaZeroSlice"))
      (by simp [msvaMod])) hcopy hzero
  have hpopU := popFrameUnshiftProg_meetsPriv
    (msvaMod_get hm "msvaPopFrameUnshift"
      (fun idx => popFrameUnshiftProg (idx "msvaUnshiftChain") (idx "msvaMarkFanVerts")
        (idx "msvaMarkPathIntEdges") (idx "msvaZeroSlice"))
      (by simp [msvaMod])) hunshift hmarkFV hmarkPE hzero
  have hpopR := popFrameRestoreProg_meetsPriv
    (msvaMod_get hm "msvaPopFrameRestore"
      (fun idx => popFrameRestoreProg (idx "msvaUnshiftChain") (idx "msvaMarkFanVerts")
        (idx "msvaMarkPathIntEdges") (idx "msvaCopySlice") (idx "msvaZeroSlice"))
      (by simp [msvaMod])) hunshift hmarkFV hmarkPE hcopy hzero
  have hpopC := popFrameCleanOnlyProg_meetsPriv
    (msvaMod_get hm "msvaPopFrameCleanOnly"
      (fun idx => popFrameCleanOnlyProg (idx "msvaMarkFanVerts") (idx "msvaMarkPathIntEdges")
        (idx "msvaZeroSlice"))
      (by simp [msvaMod])) hmarkFV hmarkPE hzero
  have hrbTo := rollbackToProg_meetsPriv
    (msvaMod_get hm "msvaRollbackTo"
      (fun idx => rollbackToProg (idx "msvaPopFrameUnshift") (idx "msvaPopFrameRestore"))
      (by simp [msvaMod])) hpopU hpopR
  have hrbAll := rollbackAllProg_meetsPriv
    (msvaMod_get hm "msvaRollbackAll" (fun idx => rollbackAllProg (idx "msvaPopFrameUnshift"))
      (by simp [msvaMod])) hpopU
  have hcleanAll := cleanAllFramesProg_meetsPriv
    (msvaMod_get hm "msvaCleanAllFrames"
      (fun idx => cleanAllFramesProg (idx "msvaPopFrameCleanOnly"))
      (by simp [msvaMod])) hpopC
  have haug := msvaAugmentProg_meetsPriv
    (msvaMod_get hm "msvaAugment"
      (fun idx => msvaAugmentProg (idx "msvaShiftChain") (idx "msvaFindCommonMissing")
        (idx "msvaZeroSlice") (idx "msvaCleanAllFrames"))
      (by simp [msvaMod])) hshift hfindC hzero hcleanAll
  have hcommit := msvaCommitCandProg_meetsPriv
    (msvaMod_get hm "msvaCommitCand"
      (fun idx => msvaCommitCandProg (idx "msvaShiftChain") (idx "msvaMarkFanVerts")
        (idx "msvaMarkPathIntEdges") (idx "msvaWalkPathVertex") (idx "msvaPushFrame"))
      (by simp [msvaMod])) hshift hmarkFV hmarkPE hwalkV hpush
  have hstep := msvaStepProg_meetsPriv
    (msvaMod_get hm "msvaStep"
      (fun idx => msvaStepProg (idx "msvaCommitCand") (idx "msvaNextChain")
        (idx "msvaScanIntersection") (idx "msvaZeroSlice") (idx "msvaRollbackTo"))
      (by simp [msvaMod])) hcommit hnextC hscan hzero hrbTo
  have hzero12 := zeroSmall12Prog_meetsPriv (w := w)
    (msvaMod_get hm "msvaZeroSmall12" (fun _ => zeroSmall12Prog) (by simp [msvaMod]))
  have hrun := msvaRunCutoffProg_meetsPriv
    (msvaMod_get hm "msvaRunCutoff"
      (fun idx => msvaRunCutoffProg (idx "msvaFirstChain") (idx "msvaStep") (idx "msvaAugment")
        (idx "msvaRollbackAll") (idx "msvaZeroSlice") (idx "msvaZeroSmall12"))
      (by simp [msvaMod])) hfirstC hstep haug hrbAll hzero hzero12
  have hpow2 := msvaPow2ParamProg_meetsPriv
    (msvaMod_get hm "msvaPow2Param" (fun idx => msvaPow2ParamProg (idx "nextPow2Mask"))
      (by simp [msvaMod])) hmask
  have hcut := msvaIterCutoffProg_meetsPriv
    (msvaMod_get hm "msvaIterCutoff" (fun idx => msvaIterCutoffProg (idx "bitLength"))
      (by simp [msvaMod])) hbl
  have hpick2 := pickSample2Prog_meetsPriv (w := w)
    (msvaMod_get hm "msvaPickSample2" (fun _ => pickSample2Prog) (by simp [msvaMod]))
  have hfill := fillRandShiftProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaFillRandShift" (fun _ => fillRandShiftProg) (by simp [msvaMod]))
  have hdet := msvaAttemptDetProg_meetsPriv
    (msvaMod_get hm "msvaAttemptDet"
      (fun idx => msvaAttemptDetProg (idx "msvaPickSample2") (idx "idxSetGet")
        (idx "idxSetDelete") (idx "msvaRunCutoff"))
      (by simp [msvaMod])) hpick2 hget hdel hrun
  have hatt := msvaAttemptProg_meetsPriv
    (msvaMod_get hm "msvaAttempt"
      (fun idx => msvaAttemptProg (idx "msvaIterCutoff") (idx "msvaFillRandShift")
        (idx "msvaAttemptDet") (idx "msvaZeroSlice"))
      (by simp [msvaMod])) hcut hfill hdet hzero
  exact ⟨hpow2, hcut, hdet, hatt⟩

/-- Deterministic worst-case `Meets` specification for `msvaAttempt` (plus the helper specs
`msvaIterCutoff`, `msvaPow2Param`, `msvaAttemptDet`) in any program placing `msvaMod` and its four
leaf procedures. -/
theorem msvaMod_det_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    Meets w p (idx "msvaPow2Param")
      ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120) ∧
    Meets w p (idx "msvaIterCutoff")
      ((msvaIterCutoffSpec w).withCost fun a _ => 12 * Nat.size ((2 * a.1) / a.2) + 60) ∧
    Meets w p (idx "msvaAttemptDet")
      ((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) ∧
    Meets w p (idx "msvaAttempt")
      ((msvaAttemptSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card) := by
  obtain ⟨hpow2, hcut, hdet, hatt⟩ := msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  exact ⟨hpow2.meets, hcut.meets, hdet.meets, hatt.meets⟩

/-- **Private-region-parametric placed Proposition C.5** (`MeetsPPriv` with failure `≤ 1 / 2` for
loopless multigraphs) in any program placing `msvaMod` and the four leaf procedures. Liftable to
any dictionary oracle via `MeetsPPriv.toOracle` and `msvaMod_noOracle`. -/
theorem msvaMod_proposition_C_5_priv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsPPriv w p (idx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) := by
  obtain ⟨_, hcut, hdet, _⟩ := msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hzero := zeroSliceProg_meetsPriv (w := w)
    (msvaMod_get hm "msvaZeroSlice" (fun _ => zeroSliceProg) (by simp [msvaMod]))
  exact msvaAttemptProg_proposition_C_5_priv
    (msvaMod_get hm "msvaAttempt"
      (fun idx => msvaAttemptProg (idx "msvaIterCutoff") (idx "msvaFillRandShift")
        (idx "msvaAttemptDet") (idx "msvaZeroSlice"))
      (by simp [msvaMod]))
    hcut (msvaIterCutoff_keepsPos hm hbl_p)
    (msvaMod_get hm "msvaFillRandShift" (fun _ => fillRandShiftProg) (by simp [msvaMod]))
    hdet hzero

/-- **Placed Proposition C.5** (`MeetsP` with failure `≤ 1 / 2` for loopless multigraphs) in any
program placing `msvaMod` and the four leaf procedures. -/
theorem msvaMod_proposition_C_5 {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsP w p (idx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  (msvaMod_proposition_C_5_priv hm hget_p hdel_p hmask_p hbl_p).meetsP

/-- **Private-region-parametric placed Proposition C.3** (simple-graph specialization of
`msvaMod_proposition_C_5_priv`). -/
theorem msvaMod_proposition_C_3_priv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsPPriv w p (idx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaMod_proposition_C_5_priv hm hget_p hdel_p hmask_p hbl_p

/-- **Placed Proposition C.3** (simple-graph specialization of `msvaMod_proposition_C_5`). -/
theorem msvaMod_proposition_C_3 {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsP w p (idx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaMod_proposition_C_5 hm hget_p hdel_p hmask_p hbl_p

/-- **Private-region-parametric placed `OMeetsTail` for `msvaColorOneEdge`** in any program placing
`msvaMod` and the four leaf procedures. -/
theorem msvaMod_colorOneEdge_omeetsTailPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    ∀ isPriv, OMeetsTail (Oracle.priv isPriv) w p (idx "msvaColorOneEdge")
      ((colorOneEdgeSpec w).toOSpec Unit)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1) := by
  obtain ⟨_, _, _, hatt_det⟩ := msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hatt_prob := msvaMod_proposition_C_5_priv (w := w) hm hget_p hdel_p hmask_p hbl_p
  exact colorOneEdgeProg_omeetsTailPriv
    (msvaMod_get hm "msvaColorOneEdge" (fun idx => colorOneEdgeProg (idx "msvaAttempt"))
      (by simp [msvaMod]))
    hatt_det hatt_prob

/-- **Arbitrary-oracle placed `OMeetsTail` for `msvaColorOneEdge`**, lifted via `OMeetsTail.of_priv`
for any oracle `O : Oracle σ` with `p.NoOracle O (idx "msvaColorOneEdge")`. -/
theorem msvaMod_colorOneEdge_omeetsTail {σ : Type} {O : Oracle σ}
    {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    (hno : p.NoOracle O (idx "msvaColorOneEdge")) :
    OMeetsTail O w p (idx "msvaColorOneEdge")
      ((colorOneEdgeSpec w).toOSpec σ)
      (fun a _ _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ _ => 1) :=
  OMeetsTail.of_priv hno
    (msvaMod_colorOneEdge_omeetsTailPriv hm hget_p hdel_p hmask_p hbl_p O.isPriv)

/-- **Placed `MeetsTail` for `msvaColorOneEdge`** in any program placing `msvaMod` and the four
leaf procedures. -/
theorem msvaMod_colorOneEdge_meetsTail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength) :
    MeetsTail w p (idx "msvaColorOneEdge") (colorOneEdgeSpec w)
      (fun a _ => 4 * (colorOneEdgeWeight a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap
        a.es.length ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ))
      (fun _ _ => 1) := by
  obtain ⟨_, _, _, hatt_det⟩ := msvaMod_det_meets (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hatt_prob := msvaMod_proposition_C_5 (w := w) hm hget_p hdel_p hmask_p hbl_p
  exact colorOneEdgeProg_meetsTail
    (msvaMod_get hm "msvaColorOneEdge" (fun idx => colorOneEdgeProg (idx "msvaAttempt"))
      (by simp [msvaMod]))
    hatt_det hatt_prob

/-- **Private-region-parametric placed Lemma C.4 (Case 2) on WordRAM programs (loopless
multigraphs)** in any program placing `msvaMod` and the four leaf procedures, under
`Oracle.priv isPriv` for every `isPriv : ℕ → Bool`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem msvaMod_lemmaC4Case2_tailPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    ∃ body, p.procs[idx "msvaLemmaC4Case2"]? = some body ∧
      coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
          costOfO (Oracle.priv isPriv) w p body
            (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
        ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  obtain ⟨hpow2, _, _, _⟩ := msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hmask := nextPow2Mask_meetsPriv (w := w) hmask_p
  have hcol1 := msvaMod_colorOneEdge_omeetsTailPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  refine ⟨lemmaC4Case2Prog (idx "msvaPow2Param") (idx "nextPow2Mask") (idx "msvaColorOneEdge"),
    msvaMod_get hm "msvaLemmaC4Case2"
      (fun idx => lemmaC4Case2Prog (idx "msvaPow2Param") (idx "nextPow2Mask")
        (idx "msvaColorOneEdge"))
      (by simp [msvaMod]), ?_⟩
  exact lemmaC4Case2Prog_tailPriv hpow2 hmask hcol1 isPriv hn hnm hhand hΔ2 hC h2l hl_le
    hLam_le_n hcase2 hc hPre hd hin hok hw

/-- **Arbitrary-oracle placed Lemma C.4 (Case 2) on WordRAM programs (loopless multigraphs)** in
any program placing `msvaMod` and the four leaf procedures, for any oracle `O : Oracle σ` with
`p.NoOracle O (idx "msvaLemmaC4Case2")` (supplied e.g. by `msvaMod_noOracle`). Preserves the oracle
state `ds' = ds`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem msvaMod_lemmaC4Case2_tailOracle {σ : Type} {O : Oracle σ}
    {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    (hno : p.NoOracle O (idx "msvaLemmaC4Case2"))
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {ds : σ} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    ∃ body, p.procs[idx "msvaLemmaC4Case2"]? = some body ∧
      coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
          costOfO O w p body
            (fun o _ ds' => ⌜ds' = ds⌝ * (lemmaC4Case2Spec w).post a args o.value) st ds hf ω} ≤
        ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  obtain ⟨hpow2, _, _, _⟩ := msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hmask := nextPow2Mask_meetsPriv (w := w) hmask_p
  have hcol1 := msvaMod_colorOneEdge_omeetsTailPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hproc : p.procs[idx "msvaLemmaC4Case2"]? =
      some (lemmaC4Case2Prog (idx "msvaPow2Param") (idx "nextPow2Mask") (idx "msvaColorOneEdge")) :=
    msvaMod_get hm "msvaLemmaC4Case2"
      (fun idx => lemmaC4Case2Prog (idx "msvaPow2Param") (idx "nextPow2Mask")
        (idx "msvaColorOneEdge"))
      (by simp [msvaMod])
  refine ⟨_, hproc, ?_⟩
  exact lemmaC4Case2Prog_tailOracle hpow2 hmask hcol1 (hno.body_allCalls hproc)
    hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin hok hw

/-- **Placed Lemma C.4 (Case 2) on WordRAM programs (loopless multigraphs)** in any program placing
`msvaMod` and the four leaf procedures.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem msvaMod_lemmaC4Case2_tail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hm : msvaMod.Placed p idx)
    (hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet)
    (hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete)
    (hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask)
    (hbl_p : p.procs[idx "bitLength"]? = some bitLength)
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    ∃ body, p.procs[idx "msvaLemmaC4Case2"]? = some body ∧
      coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
          costOf w p body (fun o _ => (lemmaC4Case2Spec w).post a args o.value) st hf ω} ≤
        ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) := by
  obtain ⟨body, hproc, htail⟩ := msvaMod_lemmaC4Case2_tailPriv (d := d) hm hget_p hdel_p hmask_p hbl_p
    (fun _ => false) hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin
    (fun x v hx => ⟨hok x v hx, rfl⟩) hw
  exact ⟨body, hproc, by simpa only [oracle_priv_false, costOfO_none] using htail⟩

/-- **Standalone `msvaProg` Proposition C.5 (private-region-parametric `MeetsPPriv`)**. -/
theorem msvaProg_proposition_C_5_priv (w : ℕ) :
    MeetsPPriv w msvaProg (msvaIdx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaMod_proposition_C_5_priv msvaMod_placed_msvaProg
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetGet") (b := fun _ => idxSetGet) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "nextPow2Mask") (b := fun _ => nextPow2Mask) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "bitLength") (b := fun _ => bitLength) (by simp [msvaLeafMod]))

/-- **Standalone `msvaProg` Proposition C.5** (non-recursive program, `≤ 1 / 2` failure). -/
theorem msvaProg_proposition_C_5 (w : ℕ) :
    MeetsP w msvaProg (msvaIdx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  (msvaProg_proposition_C_5_priv w).meetsP

/-- **Standalone `msvaProg` Proposition C.3 (private-region-parametric `MeetsPPriv`)**. -/
theorem msvaProg_proposition_C_3_priv (w : ℕ) :
    MeetsPPriv w msvaProg (msvaIdx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaProg_proposition_C_5_priv w

/-- **Standalone `msvaProg` Proposition C.3** (simple-graph specialization). -/
theorem msvaProg_proposition_C_3 (w : ℕ) :
    MeetsP w msvaProg (msvaIdx "msvaAttempt")
      ((msvaAttemptSuccSpec w).withCost fun a _ =>
        msvaAttemptCost a.Δ a.κ (msvaPow2Param a.Δ) a.fanCap a.pathCap a.es.length
          ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card)
      (fun _ _ => (1 / 2 : ENNReal)) :=
  msvaProg_proposition_C_5 w

/-- **Standalone `msvaProg` Lemma C.4 (Case 2, private-region-parametric)** on the natively
non-recursive program `msvaProg`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem msvaProg_lemmaC4Case2_tailPriv {w : ℕ} (isPriv : ℕ → Bool)
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    ∃ body, msvaProg.procs[msvaIdx "msvaLemmaC4Case2"]? = some body ∧
      coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
          costOfO (Oracle.priv isPriv) w msvaProg body
            (fun o _ _ => (lemmaC4Case2Spec w).post a args o.value) st () hf ω} ≤
        ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) :=
  msvaMod_lemmaC4Case2_tailPriv msvaMod_placed_msvaProg
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetGet") (b := fun _ => idxSetGet) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "nextPow2Mask") (b := fun _ => nextPow2Mask) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "bitLength") (b := fun _ => bitLength) (by simp [msvaLeafMod]))
    isPriv hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin hok hw

/-- **Standalone `msvaProg` Lemma C.4 (Case 2)** on the natively non-recursive program `msvaProg`.

Departure from the paper: Uses the repaired per-edge cost weight `X_i = ℓ_i · W_edge` with
`α_i = 4 W_edge` (rather than `X_i = ℓ_i · α_i` in `small-delta.tex:68, 89`) and assumes no
isolated vertices (`n ≤ 2 m`) instead of `m ≥ n` (`small-delta.tex:83`). See
`corrections/paper.md`, "Lemma C.4, Case 2, the definition of `X_i`" and "Corollary C.1, isolated
vertices". -/
theorem msvaProg_lemmaC4Case2_tail {w : ℕ}
    {a : MSVAAttemptArg} {args : List ℕ} {d : ℕ} {C_lam : ℝ}
    (hn : 2 ≤ a.n) (hnm : a.n ≤ 2 * a.es.length) (hhand : 2 * a.es.length ≤ a.n * a.Δ)
    (hΔ2 : 2 ≤ a.Δ) (hC : 1 ≤ C_lam)
    (h2l : 2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n)
    (hl_le : (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp))
    (hLam_le_n : C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ))
    (hcase2 : (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ))
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hPre : (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hw : WordsOk w st) :
    ∃ body, msvaProg.procs[msvaIdx "msvaLemmaC4Case2"]? = some body ∧
      coins {ω | ENNReal.ofReal (lemmaC4TimeConst d C_lam * (a.es.length : ℝ)) ≤
          costOf w msvaProg body (fun o _ => (lemmaC4Case2Spec w).post a args o.value) st hf ω} ≤
        ENNReal.ofReal (((a.n : ℝ) ^ d)⁻¹) :=
  msvaMod_lemmaC4Case2_tail msvaMod_placed_msvaProg
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetGet") (b := fun _ => idxSetGet) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "nextPow2Mask") (b := fun _ => nextPow2Mask) (by simp [msvaLeafMod]))
    (msvaLeafMod_placed_msvaProg.get (n := "bitLength") (b := fun _ => bitLength) (by simp [msvaLeafMod]))
    hn hnm hhand hΔ2 hC h2l hl_le hLam_le_n hcase2 hc hPre hd hin hok hw

/-! ### 4. Contiguous zeroed scratch layout and `O(n + m)` linear-space bound -/

/-- Total scratch words required by `msvaAttemptProg` / `lemmaC4Case2Prog` (all 14 zeroed regions
including `randBufP` and the 12 scalar cells). -/
def msvaScratchSize (n m κ fanCap pathCap maxCap : ℕ) : ℕ :=
  (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap +
  fanCap + pathCap + 5 + 3 + 4 + maxCap

/-- Contiguous layout of all 14 zeroed scratch regions starting at `scratchP`. -/
def msvaScratchAssn (n m κ fanCap pathCap maxCap scratchP : ℕ) : Assn :=
  let usedP := scratchP
  let curP := usedP + (κ + 1)
  let inFanP := curP + n
  let visVP := inFanP + m
  let visEP := visVP + n
  let stkMetaP := visEP + m
  let stkFanP := stkMetaP + 6 * maxCap
  let stkPathP := stkFanP + fanCap * maxCap
  let candFP := stkPathP + pathCap * maxCap
  let candPP := candFP + fanCap
  let state5P := candPP + pathCap
  let tmp3P := state5P + 5
  let out4P := tmp3P + 3
  let randBufP := out4P + 4
  Assn.list usedP (List.replicate (κ + 1) 0) *
  Assn.list curP (List.replicate n 0) *
  Assn.list inFanP (List.replicate m 0) *
  Assn.list visVP (List.replicate n 0) *
  Assn.list visEP (List.replicate m 0) *
  msvaStackAssn (n := n) (m := m) stkMetaP stkFanP stkPathP fanCap pathCap maxCap [] *
  Assn.list candFP (List.replicate fanCap 0) *
  Assn.list candPP (List.replicate pathCap 0) *
  (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
  (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
  (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) *
  Assn.list randBufP (List.replicate maxCap 0)

/-- Splitting/recombining a contiguous zeroed block of `msvaScratchSize` words into the exact 14
zeroed scratch regions of `msvaAttemptCore` + `randBufP`. -/
theorem msvaScratch_eq_list_zero (n m κ fanCap pathCap maxCap scratchP : ℕ) :
    Assn.list scratchP (List.replicate (msvaScratchSize n m κ fanCap pathCap maxCap) 0) =
    msvaScratchAssn n m κ fanCap pathCap maxCap scratchP := by
  unfold msvaScratchSize msvaScratchAssn
  dsimp only
  rw [msvaStackAssn_nil]
  have h5 : ∀ p : ℕ, Assn.list p (List.replicate 5 0) =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) * ((p + 4) ↦ 0) := fun p => by
    simp only [List.replicate, Assn.list, mul_one, Nat.add_assoc]; ac_rfl
  have h3 : ∀ p : ℕ, Assn.list p (List.replicate 3 0) =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) := fun p => by
    simp only [List.replicate, Assn.list, mul_one, Nat.add_assoc]; ac_rfl
  have h4 : ∀ p : ℕ, Assn.list p (List.replicate 4 0) =
      (p ↦ 0) * ((p + 1) ↦ 0) * ((p + 2) ↦ 0) * ((p + 3) ↦ 0) := fun p => by
    simp only [List.replicate, Assn.list, mul_one, Nat.add_assoc]; ac_rfl
  set k1 := κ + 1
  simp only [List.replicate_add, Assn.list_append, List.length_replicate,
    h5, h3, h4, mul_assoc, Nat.add_assoc]

/-- Returning all MSVA scratch zeroed implies `Assn.free scratchP (msvaScratchSize ...)`. -/
theorem msvaScratch_le_free (n m κ fanCap pathCap maxCap scratchP : ℕ) :
    msvaScratchAssn n m κ fanCap pathCap maxCap scratchP ≤
    Assn.free scratchP (msvaScratchSize n m κ fanCap pathCap maxCap) := by
  rw [← msvaScratch_eq_list_zero]
  exact le_rfl

/-- **`O(n + m)` scratch space bound under Lemma C.4, Case 2**:
under `2 ≤ n`, `2 * m ≤ n * Δ`, `2 ≤ Δ`, `κ ≤ 2 * Δ`, and `Δ ^ 34 ≤ n / Real.log n`,
the full MSVA scratch size (including the `maxCap × pathCap` stack array) is at most
`4200000 * n + 2 * m = O(n + m)`. -/
theorem msvaScratchSize_linear_bound {n m Δ κ : ℕ}
    (hn : 2 ≤ n) (hnm : n ≤ 2 * m) (hhand : 2 * m ≤ n * Δ)
    (hΔ2 : 2 ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    msvaScratchSize n m κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff m 1) ≤
      4200000 * n + 2 * m := by
  have hlog_ge : 1 ≤ Real.log (n : ℝ) := by
    have := (case2_lambda_gt_one hn hnm hΔ2 (by unfold lemmaC4Exp; omega) hcase2).1
    linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hcase2_mul : (Δ : ℝ) ^ (2 * lemmaC4Exp) * Real.log (n : ℝ) ≤ (n : ℝ) :=
    (le_div_iff₀ hlog_pos).mp hcase2
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hΔ_le_pow34 : (Δ : ℝ) ≤ (Δ : ℝ) ^ (2 * lemmaC4Exp) :=
    le_self_pow₀ hΔ_ge1 (by unfold lemmaC4Exp; omega)
  have hΔ15_le_pow34 : (Δ : ℝ) ^ 15 ≤ (Δ : ℝ) ^ (2 * lemmaC4Exp) :=
    pow_le_pow_right₀ hΔ_ge1 (by unfold lemmaC4Exp; omega)
  have hΔ_le_n : Δ ≤ n := by
    have h1 : (Δ : ℝ) ≤ (n : ℝ) :=
      le_trans (by nlinarith : (Δ : ℝ) ≤ (Δ : ℝ) ^ (2 * lemmaC4Exp) * Real.log (n : ℝ)) hcase2_mul
    exact_mod_cast h1
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))
    linarith
  -- Bound `maxCap = msvaIterCutoff m 1 ≤ 28 * Real.log n`.
  have hmax_le : (msvaIterCutoff m 1 : ℝ) ≤ 28 * Real.log (n : ℝ) := by
    unfold msvaIterCutoff msvaIterBound
    have h2m_pos : 0 < (2 * m) / 1 := by omega
    have hsz : Nat.size ((2 * m) / 1) = Nat.log 2 ((2 * m) / 1) + 1 :=
      Nat.le_antisymm
        (Nat.size_le.mpr (Nat.lt_pow_succ_log_self (by norm_num) _))
        (Nat.lt_size.mpr (Nat.pow_log_le_self 2 h2m_pos.ne'))
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have h2m_le_n2 : ((2 * m) / 1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : (2 * m) / 1 ≤ n * n := by
        have : (2 * m) / 1 = 2 * m := Nat.div_one (2 * m)
        nlinarith
      have h2 : (((2 * m) / 1 : ℕ) : ℝ) ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast h1
      have hdiv : ((2 * m) / 1 : ℝ) = (((2 * m) / 1 : ℕ) : ℝ) := by simp
      rw [hdiv]; push_cast at h2; nlinarith
    have hnatlog : (Nat.log 2 ((2 * m) / 1) : ℝ) ≤ 4 * Real.log (n : ℝ) := by
      have h1 := log_two_mul_nat_log_le_real_log h2m_pos
      have h2 : Real.log (((2 * m) / 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) := by
        refine Real.log_le_log (Nat.cast_pos.mpr h2m_pos) ?_
        simpa using h2m_le_n2
      rw [Real.log_pow] at h2
      push_cast at h2
      nlinarith
    rw [hsz]
    push_cast
    nlinarith
  -- Bound `ℓ = msvaPow2Param Δ ≤ 71680 * Δ ^ 15`.
  have hℓ_le : (msvaPow2Param Δ : ℝ) ≤ 71680 * (Δ : ℝ) ^ 15 := by
    have hlt := msvaPow2Param_lt_two_mul Δ
    have hpar : msvaParam Δ = 35840 * Δ ^ 15 := by
      unfold msvaParam
      have h1 : 1 ≤ Δ ^ 15 := Nat.one_le_pow 15 Δ (by omega)
      omega
    have hnat : msvaPow2Param Δ ≤ 71680 * Δ ^ 15 := by omega
    exact_mod_cast hnat
  -- Combine all 14 scratch terms on `ℝ` and cast back to `ℕ`.
  have hpathCap_le : ((2 * msvaPow2Param Δ : ℕ) : ℝ) ≤ 143360 * (Δ : ℝ) ^ 15 := by
    push_cast; linarith
  have hprod_path : ((2 * msvaPow2Param Δ * msvaIterCutoff m 1 : ℕ) : ℝ) ≤ 4014080 * (n : ℝ) := by
    push_cast
    calc (2 * (msvaPow2Param Δ : ℝ)) * (msvaIterCutoff m 1 : ℝ)
        ≤ (143360 * (Δ : ℝ) ^ 15) * (28 * Real.log (n : ℝ)) :=
          mul_le_mul (by linarith) hmax_le (Nat.cast_nonneg _) (by positivity)
      _ = 4014080 * ((Δ : ℝ) ^ 15 * Real.log (n : ℝ)) := by ring
      _ ≤ 4014080 * ((Δ : ℝ) ^ (2 * lemmaC4Exp) * Real.log (n : ℝ)) := by
          gcongr
      _ ≤ 4014080 * (n : ℝ) := by linarith
  have hprod_fan : ((Δ * msvaIterCutoff m 1 : ℕ) : ℝ) ≤ 28 * (n : ℝ) := by
    push_cast
    calc (Δ : ℝ) * (msvaIterCutoff m 1 : ℝ)
        ≤ (Δ : ℝ) * (28 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hmax_le (Nat.cast_nonneg _)
      _ = 28 * ((Δ : ℝ) * Real.log (n : ℝ)) := by ring
      _ ≤ 28 * ((Δ : ℝ) ^ (2 * lemmaC4Exp) * Real.log (n : ℝ)) := by gcongr
      _ ≤ 28 * (n : ℝ) := by linarith
  have hpath_le_n : ((2 * msvaPow2Param Δ : ℕ) : ℝ) ≤ 143360 * (n : ℝ) := by
    calc ((2 * msvaPow2Param Δ : ℕ) : ℝ) ≤ 143360 * (Δ : ℝ) ^ 15 := hpathCap_le
      _ ≤ 143360 * (Δ : ℝ) ^ (2 * lemmaC4Exp) := by gcongr
      _ ≤ 143360 * ((Δ : ℝ) ^ (2 * lemmaC4Exp) * Real.log (n : ℝ)) := by nlinarith
      _ ≤ 143360 * (n : ℝ) := by linarith
  have hreal : (msvaScratchSize n m κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff m 1) : ℝ) ≤
      (4200000 * n + 2 * m : ℝ) := by
    unfold msvaScratchSize
    push_cast
    have hκR : (κ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (show κ ≤ 2 * n by omega)
    have hΔR : (Δ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hΔ_le_n
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hprod_path' : (2 * (msvaPow2Param Δ : ℝ)) * (msvaIterCutoff m 1 : ℝ) ≤ 4014080 * (n : ℝ) := by
      simpa using hprod_path
    have hprod_fan' : (Δ : ℝ) * (msvaIterCutoff m 1 : ℝ) ≤ 28 * (n : ℝ) := by
      simpa using hprod_fan
    have hpath' : 2 * (msvaPow2Param Δ : ℝ) ≤ 143360 * (n : ℝ) := by
      simpa using hpath_le_n
    linarith
  exact_mod_cast hreal

/-- Under Lemma C.4 Case 2, the entire MSVA memory footprint (edges `2m`, incidence arrays `n + 2m`,
color array `m`, uncolored `idxSet` `2m + 2`, and all 14 scratch arrays) fits strictly below
`2 ^ (linearWordSize 24 (encodeGraph n es))`. -/
theorem msvaTotalMem_lt_two_pow_linearWordSize {n Δ κ : ℕ} (es : List (Fin n × Fin n))
    (hn : 2 ≤ n) (hnm : n ≤ 2 * es.length) (hhand : 2 * es.length ≤ n * Δ)
    (hΔ2 : 2 ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    2 * es.length + n + 2 * es.length + es.length + (2 * es.length + 2) +
      msvaScratchSize n es.length κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff es.length 1) <
      2 ^ linearWordSize 24 (encodeGraph n es) := by
  have hscr := msvaScratchSize_linear_bound hn hnm hhand hΔ2 hκ_le hcase2
  have hw := two_pow_linearWordSize_encodeGraph 24 n es
  have h24 : 2 ^ 24 = 16777216 := by decide
  rw [h24] at hw
  omega

/-! ### 5. Non-vacuity and linear-space satisfiability of `lemmaC4Case2Spec` -/

/-- Helper: given any subset `S ⊆ Finset.range N`, build concrete `(l, elems, pos)` satisfying
`IdxSetInv N l elems pos` with `l.toFinset = S` and all entries `< max N (N + 1) = N + 1`. -/
private theorem exists_idxSetInv_of_subset {N : ℕ} {S : Finset ℕ} (hS : ∀ x ∈ S, x < N) :
    ∃ (l elems pos : List ℕ),
      IdxSetInv N l elems pos ∧ l.toFinset = S ∧
      (∀ v ∈ elems, v < N + 1) ∧ (∀ v ∈ pos, v < N + 1) := by
  classical
  let l : List ℕ := S.toList
  have hnd : l.Nodup := Finset.nodup_toList S
  have hfin : l.toFinset = S := by ext x; simp [l]
  have hlt : ∀ x ∈ l, x < N := fun x hx => hS x (Finset.mem_toList.mp hx)
  have hlen_le : l.length ≤ N := by
    calc l.length = S.card := Finset.length_toList S
      _ ≤ (Finset.range N).card := Finset.card_le_card fun x hx => Finset.mem_range.mpr (hS x hx)
      _ = N := Finset.card_range N
  let elems : List ℕ := l ++ List.replicate (N - l.length) 0
  let pos : List ℕ := List.ofFn fun x : Fin N =>
    match l.idxOf? x.val with
    | some i => i + 1
    | none => 0
  have hI : IdxSetInv N l elems pos := by
    refine ⟨hnd, hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [elems]; omega
    · simp [pos]
    · intro i hi
      have hiN : i < elems.length := by simp [elems]; omega
      rw [List.getD_eq_getElem _ _ hiN]
      simp [elems, List.getElem_append_left hi]
    · intro i hlo hhi
      have hiN : i < elems.length := by simp [elems]; omega
      rw [List.getD_eq_getElem _ _ hiN]
      simp [elems, List.getElem_append_right hlo]
    · intro x hx hnot
      have hxP : x < pos.length := by simp [pos, hx]
      rw [List.getD_eq_getElem _ _ hxP]
      simp [pos, List.idxOf?_eq_none_iff.mpr hnot]
    · intro i hi
      have hli_lt : l[i] < N := hlt l[i] (List.getElem_mem hi)
      have hliP : l[i] < pos.length := by simp [pos, hli_lt]
      rw [List.getD_eq_getElem _ _ hliP]
      have hidx : l.idxOf? l[i] = some i := by
        rw [List.idxOf?_eq_some_iff]
        refine ⟨hi, rfl, fun j hj heq => ?_⟩
        have := (List.Nodup.getElem_inj_iff hnd).mp heq
        omega
      simp [pos, hidx]
  refine ⟨l, elems, pos, hI, hfin, ?_, ?_⟩
  · intro v hv
    simp only [elems, List.mem_append, List.mem_replicate] at hv
    rcases hv with hv | ⟨_, rfl⟩
    · have := hlt v hv; omega
    · omega
  · intro v hv
    simp only [pos, List.mem_ofFn] at hv
    obtain ⟨x, rfl⟩ := hv
    cases hidx : l.idxOf? x.val with
    | none => dsimp only; omega
    | some i =>
      have hi : i < l.length := ((List.idxOf?_eq_some_iff).mp hidx).1
      dsimp only; omega

/-- **General linear-space satisfiability of `lemmaC4Case2Spec`**:
for every loopless multigraph `(n, es)` with incidence arrays `(head, next)` (`GraphInc es head next`)
and partial `κ`-coloring `φ` satisfying the Case 2 conditions, at word size
`w = linearWordSize 24 (encodeGraph n es)` there exist non-overlapping contiguous heap addresses
and a word-bounded heap `h` satisfying `(lemmaC4Case2Spec w).pre a args h 0`. -/
theorem lemmaC4Case2_pre_satisfiable {n Δ μ κ : ℕ} {es : List (Fin n × Fin n)}
    {head next : List ℕ} {φ : Fin es.length → Option ℕ}
    (hloop : IsLoopless es) (hinc : GraphInc es head next)
    (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hdeg : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z ≤ Δ)
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hn : 2 ≤ n) (hnm : n ≤ 2 * es.length) (hhand : 2 * es.length ≤ n * Δ)
    (hΔ2 : 2 ≤ Δ) (hκ_le : κ ≤ 2 * Δ)
    (hcase2 : (Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ)) :
    let w := linearWordSize 24 (encodeGraph n es)
    let fanCap := Δ
    let pathCap := 2 * msvaPow2Param Δ
    let maxCap := msvaIterCutoff es.length 1
    let a : MSVAAttemptArg := ⟨n, es, hloop, head, next, Δ, μ, κ, φ, fanCap, pathCap, maxCap⟩
    ∃ (eP headP nextP colP uncolP usedP curP inFanP visVP visEP
       stkMetaP stkFanP stkPathP candFP candPP state5P tmp3P out4P randBufP : ℕ) (h : Heap),
      let args := [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
         stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
         candFP, candPP, state5P, tmp3P, out4P, κ, Δ, randBufP, es.length]
      (lemmaC4Case2Spec w).pre a args h 0 ∧
      Heap.AddrOk w h ∧
      (∀ addr v, h addr = some v → v < 2 ^ w) ∧
      (∀ v ∈ args, v < 2 ^ w) := by
  let w := linearWordSize 24 (encodeGraph n es)
  let m := es.length
  let fanCap := Δ
  let pathCap := 2 * msvaPow2Param Δ
  let maxCap := msvaIterCutoff m 1
  let G := EdgeGraph.ofEdgeList es hloop
  let S := (G.uncolored φ).image Fin.val
  have hS_lt : ∀ x ∈ S, x < m := by
    intro x hx
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hx
    exact e.isLt
  obtain ⟨l, elems, pos, hI, hl_fin, helems_lt, hpos_lt⟩ := exists_idxSetInv_of_subset hS_lt
  have htot := msvaTotalMem_lt_two_pow_linearWordSize es hn hnm hhand hΔ2 hκ_le hcase2
  have hw_ge : 16777216 * (n + 2 * m + 5) ≤ 2 ^ w := by
    simpa [w, m] using two_pow_linearWordSize_encodeGraph 24 n es
  -- Concatenate all arrays contiguously starting at address 0.
  let L_e := edgeCells (toNatEdges es)
  let L_col := colList φ
  let L_uncol := [l.length, m] ++ elems ++ pos
  let L_scr := List.replicate (msvaScratchSize n m κ fanCap pathCap maxCap) 0
  let L := L_e ++ head ++ next ++ L_col ++ L_uncol ++ L_scr
  have hLe_len : L_e.length = 2 * m := by simp [L_e, edgeCells_toNatEdges, m]; omega
  have hLcol_len : L_col.length = m := by simp [L_col, colList, m]
  have hLun_len : L_uncol.length = 2 * m + 2 := by
    simp [L_uncol, hI.elems_len, hI.pos_len]; omega
  have hL_len : L.length = 2 * m + n + 2 * m + m + (2 * m + 2) +
      msvaScratchSize n m κ fanCap pathCap maxCap := by
    simp only [L, L_scr, List.length_append, hLe_len, hinc.head_len, hinc.next_len, hLcol_len,
      hLun_len, List.length_replicate, m]
  have hL_lt : L.length < 2 ^ w := by rw [hL_len]; exact htot
  have hL_words : ∀ x ∈ L, x < 2 ^ w := by
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with ((((hx | hx) | hx) | hx) | hx) | hx
    · have hlt : x < n := by
        simp only [L_e, edgeCells, toNatEdges, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨e, _, rfl⟩, hx'⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact e.1.isLt
        · exact e.2.isLt
      omega
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < n := by rw [← hinc.head_len]; exact hi
      have hle := hinc.head_le i hi'
      rw [List.getD_eq_getElem _ _ hi] at hle
      omega
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      have hi' : i < 2 * m := by rw [← hinc.next_len]; exact hi
      have hle := hinc.next_dec i hi'
      rw [List.getD_eq_getElem _ _ hi] at hle
      omega
    · simp only [L_col, colList, List.mem_ofFn] at hx
      obtain ⟨e, rfl⟩ := hx
      cases hφe : φ e with
      | none => simp
      | some c =>
        have hc := hφ.1 e (Finset.mem_univ e) c hφe
        have hscr_ge : κ + 1 ≤ msvaScratchSize n m κ fanCap pathCap maxCap := by
          unfold msvaScratchSize; omega
        simp; omega
    · simp only [L_uncol, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with ((rfl | rfl) | hx) | hx
      · have := hI.length_le; omega
      · omega
      · have := helems_lt x hx; omega
      · have := hpos_lt x hx; omega
    · simp only [L_scr, List.mem_replicate] at hx; rw [hx.2]; omega
  obtain ⟨h, hlL, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) (listAt_initMem L) (by omega)
  have hval_ok : ∀ addr v, h addr = some v → v < 2 ^ w := by
    intro addr v hav
    have hmem := hin addr v hav
    by_cases ha_lt : addr < L.length
    · have hv_eq : v = L[addr] := by
        rw [← hmem, initMem, List.getD_eq_getElem _ _ ha_lt]
      exact hv_eq ▸ hL_words _ (List.getElem_mem ha_lt)
    · have hv_eq : v = 0 := by
        rw [← hmem, initMem, List.getD_eq_default _ _ (Nat.le_of_not_lt ha_lt)]
      exact hv_eq ▸ Nat.two_pow_pos w
  -- Assign contiguous addresses to all 19 pointers.
  set eP := 0
  set headP := eP + 2 * m
  set nextP := headP + n
  set colP := nextP + 2 * m
  set uncolP := colP + m
  set scratchP := uncolP + (2 * m + 2)
  set usedP := scratchP
  set curP := usedP + (κ + 1)
  set inFanP := curP + n
  set visVP := inFanP + m
  set visEP := visVP + n
  set stkMetaP := visEP + m
  set stkFanP := stkMetaP + 6 * maxCap
  set stkPathP := stkFanP + fanCap * maxCap
  set candFP := stkPathP + pathCap * maxCap
  set candPP := candFP + fanCap
  set state5P := candPP + pathCap
  set tmp3P := state5P + 5
  set out4P := tmp3P + 3
  set randBufP := out4P + 4
  -- Rewrite `Assn.list 0 L` into `(msvaAttemptCore * idxSet) * Assn.list randBufP`.
  have hsplit_top : Assn.list 0 L =
      Assn.list eP L_e * Assn.list headP head * Assn.list nextP next *
      Assn.list colP L_col * Assn.list uncolP L_uncol * Assn.list scratchP L_scr := by
    simp only [L, eP, headP, nextP, colP, uncolP, scratchP, Assn.list_append, List.length_append,
      hLe_len, hinc.head_len, hinc.next_len, hLcol_len, hLun_len, Nat.add_assoc, m]
  rw [hsplit_top] at hlL
  have huncol_le : Assn.list uncolP L_uncol ≤ idxSet uncolP m S := by
    have hlu : Assn.list uncolP L_uncol =
        (uncolP ↦ l.length) * ((uncolP + 1) ↦ m) *
        Assn.list (uncolP + 2) elems * Assn.list (uncolP + 2 + m) pos := by
      simp only [L_uncol, Assn.list_append, Assn.list, List.length_cons, List.length_nil,
        List.length_append, hI.elems_len, mul_one, Nat.add_assoc]
      ac_rfl
    intro hU cU hlu'
    rw [hlu] at hlu'
    rw [idxSet_eq, Assn.iSup_apply]
    refine ⟨l, Assn.pure_mul_apply.mpr ⟨hl_fin, ?_⟩⟩
    rw [idxSetList_eq, Assn.iSup_apply]
    refine ⟨elems, (Assn.iSup_apply _ _ _).mpr ⟨pos, ?_⟩⟩
    rw [mul_assoc, mul_assoc, mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hI, by simpa only [mul_assoc] using hlu'⟩
  have hscr_eq := msvaScratch_eq_list_zero n m κ fanCap pathCap maxCap scratchP
  rw [hscr_eq] at hlL
  have hheap : ((msvaAttemptCore es head next κ fanCap pathCap maxCap φ
        eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
        candFP candPP state5P tmp3P out4P *
      idxSet uncolP m S) *
      Assn.list randBufP (List.replicate maxCap 0)) h 0 := by
    have hle : Assn.list eP L_e * Assn.list headP head * Assn.list nextP next *
        Assn.list colP L_col * Assn.list uncolP L_uncol *
        msvaScratchAssn n m κ fanCap pathCap maxCap scratchP ≤
        (msvaAttemptCore es head next κ fanCap pathCap maxCap φ
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P *
        idxSet uncolP m S) *
        Assn.list randBufP (List.replicate maxCap 0) := by
      unfold msvaAttemptCore msvaScratchAssn
      dsimp only [L_e, L_col, usedP, curP, inFanP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
        candFP, candPP, state5P, tmp3P, out4P, randBufP]
      have hrearr1 :
          Assn.list eP (edgeCells (toNatEdges es)) * Assn.list headP head * Assn.list nextP next *
          Assn.list colP (colList φ) * Assn.list uncolP L_uncol *
          (Assn.list scratchP (List.replicate (κ + 1) 0) *
            Assn.list (scratchP + (κ + 1)) (List.replicate n 0) *
            Assn.list (scratchP + (κ + 1) + n) (List.replicate m 0) *
            Assn.list (scratchP + (κ + 1) + n + m) (List.replicate n 0) *
            Assn.list (scratchP + (κ + 1) + n + m + n) (List.replicate m 0) *
            msvaStackAssn (n := n) (m := m) (scratchP + (κ + 1) + n + m + n + m)
              (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap)
              (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap)
              fanCap pathCap maxCap [] *
            Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap)
              (List.replicate fanCap 0) *
            Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap)
              (List.replicate pathCap 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 3) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 4) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 3) ↦ 0) *
            Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 4)
              (List.replicate maxCap 0)) =
          (Assn.list eP (edgeCells (toNatEdges es)) * Assn.list headP head * Assn.list nextP next *
            Assn.list colP (colList φ) *
            Assn.list scratchP (List.replicate (κ + 1) 0) *
            Assn.list (scratchP + (κ + 1)) (List.replicate n 0) *
            Assn.list (scratchP + (κ + 1) + n) (List.replicate m 0) *
            Assn.list (scratchP + (κ + 1) + n + m) (List.replicate n 0) *
            Assn.list (scratchP + (κ + 1) + n + m + n) (List.replicate m 0) *
            msvaStackAssn (n := n) (m := m) (scratchP + (κ + 1) + n + m + n + m)
              (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap)
              (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap)
              fanCap pathCap maxCap [] *
            Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap)
              (List.replicate fanCap 0) *
            Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap)
              (List.replicate pathCap 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 3) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 4) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 1) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 2) ↦ 0) *
            ((scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 3) ↦ 0) *
            Assn.list uncolP L_uncol) *
          Assn.list (scratchP + (κ + 1) + n + m + n + m + 6 * maxCap + fanCap * maxCap + pathCap * maxCap + fanCap + pathCap + 5 + 3 + 4)
            (List.replicate maxCap 0) := by ac_rfl
      rw [hrearr1]
      exact Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl huncol_le) le_rfl
    exact hle h 0 hlL
  -- Verify all pure word-size bounds in `(lemmaC4Case2Spec w).pre`.
  have hscr_ge : (κ + 1) + fanCap + pathCap + maxCap + 1 ≤
      msvaScratchSize n m κ fanCap pathCap maxCap := by
    unfold msvaScratchSize; omega
  have h2par_lt : 2 * msvaParam Δ < 2 ^ w := by
    have := msvaParam_le_msvaPow2Param Δ
    omega
  have hbell_w : msvaPow2Log Δ ≤ w := by
    have hlt : 2 ^ msvaPow2Log Δ < 2 ^ w := by
      have : 2 ^ msvaPow2Log Δ = msvaPow2Param Δ := rfl
      omega
    exact ((Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp hlt).le
  have hrb_end : randBufP + maxCap ≤ 2 ^ w := by
    have : randBufP + maxCap = L.length := by
      rw [hL_len]; unfold msvaScratchSize
      simp only [randBufP, out4P, tmp3P, state5P, candPP, candFP, stkPathP, stkFanP, stkMetaP,
        visEP, visVP, inFanP, curP, usedP, scratchP, uncolP, colP, nextP, headP, eP]
      omega
    omega
  have hargs_lt : ∀ v ∈ [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
      candFP, candPP, state5P, tmp3P, out4P, κ, Δ, randBufP, es.length], v < 2 ^ w := by
    have hmax_pos : 1 ≤ maxCap := by unfold maxCap msvaIterCutoff msvaIterBound; omega
    have hrb_lt : randBufP < 2 ^ w := by omega
    have hout4_lt : out4P < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hrb_lt
    have htmp3_lt : tmp3P < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hout4_lt
    have hst5_lt : state5P < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) htmp3_lt
    have hcP_lt : candPP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hst5_lt
    have hcF_lt : candFP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hcP_lt
    have hsP_lt : stkPathP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hcF_lt
    have hsF_lt : stkFanP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hsP_lt
    have hsM_lt : stkMetaP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hsF_lt
    have hvE_lt : visEP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hsM_lt
    have hvV_lt : visVP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hvE_lt
    have hiF_lt : inFanP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hvV_lt
    have hcur_lt : curP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hiF_lt
    have hused_lt : usedP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hcur_lt
    have hun_lt : uncolP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hused_lt
    have hcol_lt : colP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hun_lt
    have hnxt_lt : nextP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hcol_lt
    have hhd_lt : headP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hnxt_lt
    have he_lt : eP < 2 ^ w := lt_of_le_of_lt (Nat.le_add_right _ _) hhd_lt
    have hfc_lt : fanCap < 2 ^ w := by dsimp only [w, m, fanCap, pathCap, maxCap] at hscr_ge htot ⊢; omega
    have hpc_lt : pathCap < 2 ^ w := by dsimp only [w, m, fanCap, pathCap, maxCap] at hscr_ge htot ⊢; omega
    have hκ_lt : κ < 2 ^ w := by dsimp only [w, m, fanCap, pathCap, maxCap] at hscr_ge htot ⊢; omega
    have hΔ_lt : Δ < 2 ^ w := hfc_lt
    have hm_lt : es.length < 2 ^ w := by dsimp only [w] at htot ⊢; omega
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he_lt
    · exact hhd_lt
    · exact hnxt_lt
    · exact hcol_lt
    · exact hun_lt
    · exact hused_lt
    · exact hcur_lt
    · exact hiF_lt
    · exact hvV_lt
    · exact hvE_lt
    · exact hsM_lt
    · exact hsF_lt
    · exact hsP_lt
    · exact hfc_lt
    · exact hpc_lt
    · exact hcF_lt
    · exact hcP_lt
    · exact hst5_lt
    · exact htmp3_lt
    · exact hout4_lt
    · exact hκ_lt
    · exact hΔ_lt
    · exact hrb_lt
    · exact hm_lt
  refine ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, h, ?_, hok, hval_ok, hargs_lt⟩
  unfold lemmaC4Case2Spec
  dsimp only
  simp only [Assn.iSup_apply]
  refine ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP, ?_⟩
  obtain ⟨h1, h2, c1, c2, hd12, rfl, hcs12, h1_cu, h2_rb⟩ := hheap
  have hscr_ge' : (κ + 1) + Δ + 2 * msvaPow2Param Δ + msvaIterCutoff es.length 1 + 1 ≤
      msvaScratchSize n es.length κ Δ (2 * msvaPow2Param Δ) (msvaIterCutoff es.length 1) := hscr_ge
  have hw_ge' : 16777216 * (n + 2 * es.length + 5) ≤ 2 ^ linearWordSize 24 (encodeGraph n es) := hw_ge
  exact ⟨h1, h2, c1, c2, hd12, rfl, hcs12,
    Assn.pure_mul_apply.mpr ⟨⟨rfl, hinc, hφ, hdeg, hκ, hμ, hκ_le, by omega, trivial,
      trivial, le_rfl,
      by omega, by omega, by omega, by omega, by omega,
      h2par_lt, by omega, by omega, by omega,
      hbell_w, hrb_end⟩, h1_cu⟩, h2_rb⟩

private theorem lemmaC4Case2_matching_nonvacuous (m : ℕ) (hm : m = 2 ^ 44) :
    ∃ (a : MSVAAttemptArg) (args : List ℕ) (C_lam : ℝ) (st : State) (h : Heap),
      let w := linearWordSize 24 (encodeGraph a.n a.es)
      2 ≤ a.n ∧ a.n ≤ 2 * a.es.length ∧ 2 * a.es.length ≤ a.n * a.Δ ∧
      2 ≤ a.Δ ∧ 1 ≤ C_lam ∧
      2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n ∧
      (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
        C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ∧
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) ∧
      (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ) ∧
      (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h 0 ∧
      h.In st.mem ∧ h.AddrOk w ∧ WordsOk w st := by
  have hm_pos : 1 ≤ m := by rw [hm]; exact Nat.one_le_two_pow
  let n : ℕ := 2 * m
  let es : List (Fin n × Fin n) := List.ofFn fun i : Fin m =>
    (⟨2 * i.val, by omega⟩, ⟨2 * i.val + 1, by omega⟩)
  have hes_len : es.length = m := List.length_ofFn
  have hloop : IsLoopless es := by
    intro e he
    simp only [es, List.mem_ofFn] at he
    obtain ⟨i, rfl⟩ := he
    intro heq
    have := congrArg Fin.val heq
    dsimp only at this; omega
  let G := EdgeGraph.ofEdgeList es hloop
  -- Forward-star arrays for a perfect matching: each vertex `u` has exactly one incident half-edge
  -- `u`, so `head[u] = u + 1` and `next = List.replicate (2 * m) 0`.
  let head : List ℕ := List.ofFn fun u : Fin n => u.val + 1
  let next : List ℕ := List.replicate (2 * es.length) 0
  have hinc : GraphInc es head next := by
    refine ⟨by simp [head], by simp [next], ?_, ?_, ?_⟩
    · intro u hu
      have hu' : u < head.length := by simp [head, hu]
      rw [List.getD_eq_getElem _ _ hu']
      simp [head, hes_len, n]; omega
    · intro j hj
      have hj' : j < next.length := by simp [next, hj]
      rw [List.getD_eq_getElem _ _ hj']
      simp [next]
    · intro u hu
      have hu' : u < head.length := by simp [head, hu]
      rw [List.getD_eq_getElem _ _ hu']
      have hhead_u : head[u]'hu' = u + 1 := by simp [head]
      rw [hhead_u]
      have hdec : ∀ j < 2 * es.length, next.getD j 0 ≤ j := fun j hj => by
        have hj' : j < next.length := by simp [next, hj]
        rw [List.getD_eq_getElem _ _ hj']; simp [next]
      have hu_lt : u < 2 * es.length := by rw [hes_len]; omega
      rw [ppChain_unfold hdec (by omega) (by omega)]
      have hnext_u : next.getD u 0 = 0 := by
        have huN : u < next.length := by simp [next, hu_lt]
        rw [List.getD_eq_getElem _ _ huN]; simp [next]
      rw [show u + 1 - 1 = u by omega, hnext_u, ppChain_zero]
      -- Show `halfBucket es (List.range es.length) (2 * es.length) u = [u]`.
      have hhe : ∀ h < 2 * es.length, halfEnd es (List.range es.length) h = h := fun h hh => by
        rw [halfEnd_range_eq es hh]
        simp only [es, List.getElem_ofFn]
        split_ifs <;> omega
      have hfilt : (List.range (2 * es.length)).filter
          (fun h => decide (halfEnd es (List.range es.length) h = u)) = [u] := by
        have hsub : ∀ h ∈ List.range (2 * es.length),
            decide (halfEnd es (List.range es.length) h = u) = decide (h = u) := fun h hh => by
          rw [hhe h (List.mem_range.mp hh)]
        rw [List.filter_congr hsub]
        have hperm : ((List.range (2 * es.length)).filter fun h => decide (h = u)).Nodup :=
          List.nodup_range.filter _
        have hmem_iff : ∀ x, x ∈ (List.range (2 * es.length)).filter (fun h => decide (h = u)) ↔
            x = u := fun x => by
          simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨h ▸ hu_lt, h⟩⟩
        cases hf : (List.range (2 * es.length)).filter (fun h => decide (h = u)) with
        | nil => exfalso; exact absurd ((hmem_iff u).mpr rfl) (by simp [hf])
        | cons a tl =>
          have ha : a = u := (hmem_iff a).mp (by simp [hf])
          cases tl with
          | nil => rw [ha]
          | cons b tl' =>
            exfalso
            have hb : b = u := (hmem_iff b).mp (by simp [hf])
            rw [hf, ha, hb, List.nodup_cons] at hperm
            exact hperm.1 (by simp)
      simp only [halfBucket, hfilt, List.reverse_singleton]
  -- Color every edge except edge `0` with 1-based color `1` (`λ = 1`, `κ = 3`, `Δ = 2`, `μ = 1`).
  let φ : Fin es.length → Option ℕ := fun e => if e.val = 0 then none else some 1
  have hinc_card : ∀ z : Fin n, (G.incident z).card = 1 := fun z => by
    have hmem : ∀ e : Fin es.length, e ∈ G.incident z ↔ e.val = z.val / 2 := fun e => by
      simp only [G, EdgeGraph.incident, EdgeGraph.ofEdgeList, Finset.mem_filter, Finset.mem_univ,
        true_and, Sym2.mem_iff, List.get_eq_getElem, es, List.getElem_ofFn, Fin.ext_iff]
      omega
    rw [Finset.card_eq_one]
    refine ⟨⟨z.val / 2, by rw [hes_len]; omega⟩, Finset.ext fun e => ?_⟩
    simp only [hmem, Finset.mem_singleton, Fin.ext_iff]
  have hdeg : ∀ z : Fin n, G.deg z ≤ 2 := fun z => by
    have : G.deg z = 1 := hinc_card z
    omega
  have hμ : ∀ u v : Fin n, G.mult u v ≤ 1 := fun u v => by
    calc G.mult u v ≤ G.deg u := by
          unfold EdgeGraph.mult EdgeGraph.deg EdgeGraph.incident
          refine Finset.card_le_card fun e he => ?_
          simp only [Finset.mem_filter] at he ⊢
          refine ⟨he.1, ?_⟩
          rw [he.2]; simp
      _ = 1 := hinc_card u
  have hκ : ∀ z : Fin n, G.deg z + 1 ≤ 3 := fun z => by
    have : G.deg z = 1 := hinc_card z
    omega
  have hφ : G.IsPartialColoring 3 φ := by
    refine ⟨fun e _ c hc => ?_, fun e₁ _ e₂ _ hne ⟨v, hv₁, hv₂⟩ c _ _ => ?_⟩
    · dsimp only [φ] at hc
      split_ifs at hc with h0
      cases hc; exact ⟨le_rfl, by decide⟩
    · simp only [G, EdgeGraph.ofEdgeList, Sym2.mem_iff, List.get_eq_getElem, es,
        List.getElem_ofFn, Fin.ext_iff] at hv₁ hv₂
      exact hne (Fin.ext (by omega))
  have hunc : G.uncolored φ = {⟨0, by rw [hes_len]; omega⟩} := by
    ext e
    simp only [EdgeGraph.mem_uncolored, G, EdgeGraph.ofEdgeList, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, φ]
    split_ifs with h0
    · exact ⟨fun _ => h0, fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => absurd h h0⟩
  have hcard1 : (G.uncolored φ).card = 1 := by rw [hunc]; simp
  have hn_val : n = 2 ^ 45 := by dsimp only [n]; rw [hm]; decide
  have hcase2 : ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    have hlog_eq : Real.log (n : ℝ) = 45 * Real.log 2 := by
      have hn_eq : (n : ℝ) = (2 : ℝ) ^ (45 : ℕ) := by rw [hn_val]; norm_num
      rw [hn_eq, Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log (n : ℝ) := by
      rw [hlog_eq]; have := Real.log_two_gt_d9; linarith
    rw [le_div_iff₀ hlog_pos, hlog_eq]
    have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have h1 : ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) * (45 * Real.log 2) <
        ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) * 45 := by
      have hpos : (0 : ℝ) < ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) := by positivity
      nlinarith
    have h2 : ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) * 45 ≤ (n : ℝ) := by
      rw [hn_val]; norm_num [lemmaC4Exp]
    linarith
  obtain ⟨eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, candFP, candPP, state5P, tmp3P, out4P, randBufP,
    h, hpre, hok, hval, hargs_lt⟩ :=
    lemmaC4Case2_pre_satisfiable (Δ := 2) (μ := 1) (κ := 3) hloop hinc hφ hdeg hκ hμ
      (by omega) (by rw [hes_len]) (by rw [hes_len]; omega) (by omega) (by omega) hcase2
  let w := linearWordSize 24 (encodeGraph n es)
  let fanCap := 2
  let pathCap := 2 * msvaPow2Param 2
  let maxCap := msvaIterCutoff es.length 1
  let a : MSVAAttemptArg := ⟨n, es, hloop, head, next, 2, 1, 3, φ, fanCap, pathCap, maxCap⟩
  let args : List ℕ := [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
    candFP, candPP, state5P, tmp3P, out4P, 3, 2, randBufP, es.length]
  let mem : ℕ → ℕ := fun addr => (h addr).getD 0
  let st : State := startState args mem 0
  have hin : h.In st.mem := fun addr v hav => by simp [st, startState, mem, hav]
  have hmem_ok : ∀ addr, st.mem addr < 2 ^ w := fun addr => by
    dsimp only [st, startState, mem]
    cases hav : h addr with
    | none => exact Nat.two_pow_pos w
    | some v => exact hval addr v hav
  refine ⟨a, args, 1, st, h, by dsimp only [a]; omega, by dsimp only [a]; rw [hes_len],
    by dsimp only [a]; rw [hes_len]; omega,
    by dsimp only [a]; omega, le_rfl, ?_, ?_, ?_, hcase2, Assn.pure_mul_apply.mpr ⟨rfl, hpre⟩, hin, hok,
    wordsOk_startState hargs_lt hmem_ok⟩
  · show 2 * (G.uncolored φ).card ≤ n; rw [hcard1]; omega
  · show ((G.uncolored φ).card : ℝ) ≤ 1 * (es.length : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp)
    rw [hcard1, hes_len, hm]; norm_num [lemmaC4Exp]
  · show 1 * (es.length : ℝ) / ((2 : ℕ) : ℝ) ^ (2 * lemmaC4Exp) ≤ (n : ℝ)
    rw [hes_len, hm, hn_val]; norm_num [lemmaC4Exp]

/-- **Concrete non-vacuity witness**: all hypotheses of `msvaProg_lemmaC4Case2_tail` (both
multigraph and simple-graph versions) hold simultaneously at `w = linearWordSize 24 (encodeGraph a.n a.es)`
on a matching of `m = 2 ^ 44` disjoint edges on `n = 2 ^ 45` vertices with `Δ = 2`, `μ = 1`,
`κ = 3`, `C_lam = 1`, and `λ = 1` uncolored edge. -/
theorem lemmaC4Case2_hypotheses_nonvacuous :
    ∃ (a : MSVAAttemptArg) (args : List ℕ) (C_lam : ℝ) (st : State) (h : Heap),
      let w := linearWordSize 24 (encodeGraph a.n a.es)
      2 ≤ a.n ∧ a.n ≤ 2 * a.es.length ∧ 2 * a.es.length ≤ a.n * a.Δ ∧
      2 ≤ a.Δ ∧ 1 ≤ C_lam ∧
      2 * ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card ≤ a.n ∧
      (((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).card : ℝ) ≤
        C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ∧
      C_lam * (a.es.length : ℝ) / (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) ∧
      (a.Δ : ℝ) ^ (2 * lemmaC4Exp) ≤ (a.n : ℝ) / Real.log (a.n : ℝ) ∧
      (⌜st.regs = argRegs args⌝ * (lemmaC4Case2Spec w).pre a args) h 0 ∧
      h.In st.mem ∧ h.AddrOk w ∧ WordsOk w st :=
  lemmaC4Case2_matching_nonvacuous (2 ^ 44) rfl

end Vizing.MSVAProg
