module

public import Vizing.AppCProg.MultiMainProg
public import Vizing.Sec10Prog.DerecExplicit

/-!
# End-to-End Conditional Assembly of Corollary C.1 (Parts 1 and 2)

This file packages all WordRAM modules of `Vizing/AppCProg/` and assembles the two top-level
formal targets of Corollary C.1 (`small-delta.tex`, `Vizing/Statement/Main.lean`) using a
single shared dynamic dictionary opened once per run:

* **`corollary_C_1_1_of_callees : CorC1SimpleCallees → SmallDegreeEdgeColoringStatement`**
  (simple graphs without isolated vertices, `Δ + 1` colors, `O(m log Δ)` time, `linearWordSize`,
  `IsNonRecursive`).
* **`corollary_C_1_2_of_callees : CorC1MultiCallees → SmallDegreeMultigraphEdgeColoringStatement`**
  (loopless multigraphs without isolated vertices, `Δ + μ` colors, `O(m log Δ)` time,
  `linearWordSize`, `IsNonRecursive`).

## Callee interfaces and module discharge map
Each part takes one fixed guarded WordRAM program `p` (independent of `d, n, G, es`) placing our
modules alongside three external callee families, all verified directly under
`DS9.rdictOracle w L.dp isPriv` (no log) with a single shared dictionary handle `dictH` opened
once by `appCOpenDictProg` when `m ≥ 1` and never cleared (`hNoClear`):

1. **`Extend-To` callee (`Vizing/ExtendProg/Bundle.lean`)**:
   - Simple graphs: `ExtendToGenMeetsTail L.cfg K (DS9.rdictOracle w L.dp isPriv) w L.p (L.idx L.extName)`
     — discharged by `Vizing.extendToMod_lemma_10_2`, serving both Stage 1
     `eulerColorMod` (`Vizing/Sec10Prog/Module.lean`, via `ExtendToGenMeetsTail.toEulerExtendTo`)
     and Stage 2 `lemmaC2Prog`.
   - Multigraphs: `MultiExtendToGenMeetsTail L.cfg K (DS9.rdictOracle w L.dp isPriv) w L.p (L.idx L.multiExtName)`
     — discharged by `Vizing.multiExtendToMod_lemma_A_9`, serving both Stage 1
     `multiEulerColorMod` (`Vizing/Sec10Prog/Module.lean`, via
     `MultiExtendToGenMeetsTail.toMultiEulerExtendTo`) and Stage 2 `multiLemmaC2Prog`.
2. **Batch Vizing-extension callee (`Vizing/BatchProg/`)**:
   - Simple graphs: `VizingBatchExtendMeets L.vCfg K (DS9.rdictOracle w L.dp isPriv) w L.p (L.idx L.vizingBatchName)`
     (Lemma C.4 Case 1).
   - Multigraphs: `MultiVizingBatchExtendMeets L.vCfg K (DS9.rdictOracle w L.dp isPriv) w L.p (L.idx L.multiVizingBatchName)`
     (Lemma C.4 Case 1 and the deterministic `n ≤ Δ` bypass).
3. **Dictionary realization (`CorC1DictHyp`, `Vizing/Dict/` and `Vizing/DictWrap/`)**:
   - `R`: `DictWrap.RDictPlaced w L.p L.dp` with a `w`-independent attempt-cost bound `K_att` —
     discharged by `DictWrap.rdictModules_placed_uniform` (`Vizing/DictWrap/BackendPriv.lean`)
     with `K_att = DictWrap.K_rdictAttempt`.
   - `H56`: `DictWrap.DictProp56Hyp w L.p ...` with a `w`-independent failure constant `C_fail` —
     discharged by `Vizing/Dict/` (`DictProp56Hyp` with `C_fail = C_dictFail`).
   - Combined via `DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1`
     (`Vizing/DictWrap/OneSession.lean`), using `hNoClear : ∀ g, L.p.Reaches 0 g → g ≠ L.dp.fClear`
     (proved here for all `AppCProg` + `Sec10Prog` + `MSVAProg` procedures from callee non-reachability).

## Breaking `cProg` circularity
The compile-time word-size constant `L.cProg` is embedded in `appCOpenDictProg` to compute
`bWord = linearWordSize L.cProg (encodeGraph n es) / 2`. We remove recursion via
`Vizing.derec_linear_explicit` (`Vizing/Sec10Prog/DerecExplicit.lean`), which needs only the
explicit AST-level threshold `derecMinC L.p ≤ L.cProg`. Because `derecMinC` depends only on
AST structure and not on `.const` literal values, the non-vacuity section proves
`derecMinC (sampleProg cProg) = derecMinC (sampleProg 0)` directly, so `CorC1SimpleLayout` and
`CorC1MultiLayout` are non-circular and satisfiable.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MeasureTheory
open scoped ENNReal

namespace Vizing.AppCProg

/-! ### 1. Bundled WordRAM modules -/

/-- Shared helper procedures for Corollary C.1 (simple and multigraph), ordered strictly top-down. -/
def appCHelpersMod : Module String := ⟨[
  ("lemmaC2Check", fun idx =>
    lemmaC2CheckProg (idx "countUncol") (idx "smallDeltaLam0")),
  ("lemmaC4Check", fun idx =>
    lemmaC4CheckProg (idx "countUncol") (idx "smallDeltaIsCase2")),
  ("smallDeltaLam0", fun idx =>
    smallDeltaLam0Prog (idx "smallDeltaLog")),
  ("smallDeltaIsCase2", fun idx =>
    smallDeltaIsCase2Prog (idx "smallDeltaLog")),
  ("smallDeltaLog", fun _ => smallDeltaLogProg),
  ("countUncol", fun _ => countUncolProg),
  ("msvaCase2Wrap", fun idx =>
    msvaCase2WrapProg (idx "msvaCase2Setup") (idx "msvaPow2Param")
      (idx "msvaIterCutoff") (idx "msvaCase2Call")),
  ("msvaCase2Setup", fun idx =>
    msvaCase2SetupProg (idx "incBuild") (idx "buildUncolIdxSet")),
  ("buildUncolIdxSet", fun idx =>
    buildUncolIdxSetProg (idx "idxSetInit") (idx "idxSetInsert")),
  ("msvaCase2Call", fun idx =>
    msvaCase2CallProg (idx "msvaLemmaC4Case2")),
  ("appCInitRange", fun _ => appCInitRangeProg),
  ("writeOutput", fun _ => writeOutput),
  ("log2Word", fun _ => log2WordProg)
]⟩

/-- Single-session dictionary opener module (`appCOpenDictProg`). -/
def appCOpenDictMod (cProg : ℕ) (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (dpKMin : ℕ) (rdictInitName : String) : Module String := ⟨[
  ("appCOpenDict", fun idx =>
    appCOpenDictProg cProg
      (appCArenaSlopeN extCfg vCfg) (appCArenaSlopeM extCfg vCfg) (appCArenaConst extCfg vCfg)
      (appCDictCapConst extCfg vCfg) dpKMin
      (idx "log2Word") (idx rdictInitName))
]⟩

/-- Leaf `idxSet` procedures (`idxSetInit`, `idxSetInsert`) needed alongside `msvaLeafMod`. -/
def appCIdxSetLeafMod : Module String := ⟨[
  ("idxSetInit", fun _ => idxSetInit),
  ("idxSetInsert", fun _ => idxSetInsert)
]⟩

/-- Stage 2 & Stage 3 procedures for simple-graph Corollary C.1. -/
def appCSimpleStageMod (vVertArrays : ℕ) (extName vizingBatchName : String) : Module String := ⟨[
  ("lemmaC2", fun idx => lemmaC2Prog (idx "lemmaC2Check") (idx extName)),
  ("lemmaC4", fun idx => lemmaC4Prog vVertArrays (idx "lemmaC4Check")
    (idx vizingBatchName) (idx "msvaCase2Wrap"))
]⟩

/-- Stage 2 & Stage 3 procedures for multigraph Corollary C.1. -/
def appCMultiStageMod (vVertArrays : ℕ) (multiExtName multiVizingBatchName : String) :
    Module String := ⟨[
  ("multiLemmaC2", fun idx => multiLemmaC2Prog (idx "lemmaC2Check") (idx multiExtName)),
  ("multiLemmaC4", fun idx => multiLemmaC4Prog vVertArrays (idx "lemmaC4Check")
    (idx multiVizingBatchName) (idx "msvaCase2Wrap"))
]⟩

/-- Entry procedure module for simple-graph Corollary C.1 (placed at index `0`). -/
def appCSimpleEntryMod (eVertArrays : ℕ) : Module String := ⟨[
  ("corC1SimpleMain", fun idx =>
    corC1SimpleMainProg eVertArrays (idx "appCInitRange") (idx "appCOpenDict")
      (idx "eulerColor") (idx "lemmaC2") (idx "lemmaC4") (idx "writeOutput"))
]⟩

/-- Entry procedure module for multigraph Corollary C.1 (placed at index `0`). -/
def appCMultiEntryMod (eVertArrays vVertArrays : ℕ) (multiVizingBatchName : String) :
    Module String := ⟨[
  ("corC1MultiMain", fun idx =>
    corC1MultiMainProg eVertArrays vVertArrays (idx "appCInitRange") (idx "appCOpenDict")
      (idx "multiEulerColor") (idx "subMaxDeg") (idx "multiLemmaC2") (idx "multiLemmaC4")
      (idx multiVizingBatchName) (idx "writeOutput"))
]⟩

/-! ### 2. `Program.NoOracle` closure and `hNoClear` reachability helpers -/

/-- The 15 deterministic helper procedures reachable from `appCHelpersMod` (excluding MSVA). -/
def appCHelperDetNames : List String :=
  ["lemmaC2Check", "lemmaC4Check", "smallDeltaLam0", "smallDeltaIsCase2",
   "smallDeltaLog", "countUncol", "msvaCase2Setup", "buildUncolIdxSet",
   "appCInitRange", "writeOutput", "log2Word", "idxSetInit", "idxSetInsert",
   "incBuild", "incAddHalf"]

/-- All non-dictionary procedure names for simple-graph Corollary C.1. -/
def corC1SimpleNonDictNames : List String :=
  ["corC1SimpleMain", "appCOpenDict", "eulerColor", "lemmaC2", "lemmaC4",
   "msvaCase2Wrap", "msvaCase2Call"] ++
  appCHelperDetNames ++ sec10DetNames ++ MSVAProg.msvaAllNames

/-- All non-dictionary procedure names for multigraph Corollary C.1. -/
def corC1MultiNonDictNames : List String :=
  ["corC1MultiMain", "appCOpenDict", "multiEulerColor", "multiLemmaC2", "multiLemmaC4",
   "msvaCase2Wrap", "msvaCase2Call"] ++
  appCHelperDetNames ++ sec10DetNames ++ MSVAProg.msvaAllNames

private theorem noOracle_of_closed {σ : Type} {O : Oracle σ} {p : Program} {S : ℕ → Prop}
    (hcall : ∀ f, S f → O.call f = none)
    (hclosed : ∀ f, S f → ∀ body, p.procs[f]? = some body → ∀ g, body.DirectCalls g → S g)
    {f : ℕ} (hf : S f) : p.NoOracle O f := by
  intro g hfg
  have hSg : S g := by
    induction hfg with
    | refl => exact hf
    | step _ hproc hdc ih => exact hclosed _ ih _ hproc _ hdc
  exact hcall g hSg

/-- General non-reachability induction: if `S` avoids `bad`, every callee in `T` cannot reach
`bad`, and every direct call from `S` stays in `S ∪ T`, then nothing in `S` reaches `bad`. -/
private theorem reaches_ne_of_closed {p : Program} {S T : ℕ → Prop} {bad : ℕ}
    (hS_ne : ∀ f, S f → f ≠ bad)
    (hT : ∀ f, T f → ∀ g, p.Reaches f g → g ≠ bad)
    (hclosed : ∀ f, S f → ∀ body, p.procs[f]? = some body → ∀ g, body.DirectCalls g → S g ∨ T g)
    {f g : ℕ} (hf : S f) (hfg : p.Reaches f g) : g ≠ bad := by
  have hst : S g ∨ ∃ t, T t ∧ p.Reaches t g := by
    induction hfg with
    | refl => exact Or.inl hf
    | step _ hproc hdc ih =>
      rcases ih with hSa | ⟨t, hTt, hta⟩
      · rcases hclosed _ hSa _ hproc _ hdc with hSb | hTb
        · exact Or.inl hSb
        · exact Or.inr ⟨_, hTb, .refl⟩
      · exact Or.inr ⟨t, hTt, .step hta hproc hdc⟩
  rcases hst with hSg | ⟨t, hTt, htg⟩
  · exact hS_ne g hSg
  · exact hT t hTt g htg

/-- Any procedure satisfying `p.NoOracle (DS9.rdictOracle 13 dp (fun _ => false)) f` cannot
reach `dp.fClear`. -/
private theorem noClear_of_noOracle {p : Program} {dp : DS9.RDictProcs} {f : ℕ}
    (hno : p.NoOracle (DS9.rdictOracle 13 dp (fun _ => false)) f) :
    ∀ g, p.Reaches f g → g ≠ dp.fClear := by
  intro g hfg hEq
  subst hEq
  have hnone := hno dp.fClear hfg
  have hhash : dp.isHash dp.fClear = true := by
    rw [DS9.RDictProcs.isHash_eq_true_iff]; right; right; right; right; rfl
  simp [DS9.rdictOracle, Oracle.ofModel, hhash] at hnone

/-- Every deterministic helper in `appCHelperDetNames` satisfies `Program.NoOracle O` whenever
`O` does not intercept any name in `appCHelperDetNames`. -/
theorem appCHelpers_noOracle {σ : Type} {O : Oracle σ} {p : Program} {idx : String → ℕ}
    (hh : appCHelpersMod.Placed p idx) (hg : graphMod.Placed p idx)
    (hinit : p.procs[idx "idxSetInit"]? = some idxSetInit)
    (hins : p.procs[idx "idxSetInsert"]? = some idxSetInsert)
    (hO : ∀ name ∈ appCHelperDetNames, O.call (idx name) = none)
    {name : String} (hname : name ∈ appCHelperDetNames) :
    p.NoOracle O (idx name) := by
  let S : ℕ → Prop := fun f => ∃ nm ∈ appCHelperDetNames, idx nm = f
  have hcall : ∀ f, S f → O.call f = none := by rintro f ⟨nm, hm, rfl⟩; exact hO nm hm
  have hmemS : ∀ nm, nm ∈ appCHelperDetNames → S (idx nm) := fun nm h => ⟨nm, h, rfl⟩
  have hclosed : ∀ f, S f → ∀ body, p.procs[f]? = some body → ∀ g, body.DirectCalls g → S g := by
    rintro f ⟨nm, hmem, rfl⟩ body hproc g hdc
    have hbody_eq : ∀ s : Stmt, p.procs[idx nm]? = some s → body = s := by
      intro s hs; rw [hs] at hproc; exact (Option.some.inj hproc).symm
    simp only [appCHelperDetNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl
    · have hb := hbody_eq _ (hh.get (n := "lemmaC2Check") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [lemmaC2CheckProg, Stmt.DirectCalls, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "countUncol" (by decide)
      · exact hmemS "smallDeltaLam0" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "lemmaC4Check") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [lemmaC4CheckProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "countUncol" (by decide)
      · exact hmemS "smallDeltaIsCase2" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "smallDeltaLam0") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [smallDeltaLam0Prog, forRange, forUp, Stmt.DirectCalls, or_false] at hdc
      subst hdc; exact hmemS "smallDeltaLog" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "smallDeltaIsCase2") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [smallDeltaIsCase2Prog, forRange, forUp, Stmt.DirectCalls, or_false] at hdc
      subst hdc; exact hmemS "smallDeltaLog" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "smallDeltaLog") (by simp [appCHelpersMod]; rfl))
      subst hb; simp [smallDeltaLogProg, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ (hh.get (n := "countUncol") (by simp [appCHelpersMod]; rfl))
      subst hb; simp [countUncolProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ (hh.get (n := "msvaCase2Setup") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [msvaCase2SetupProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "incBuild" (by decide)
      · exact hmemS "buildUncolIdxSet" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "buildUncolIdxSet") (by simp [appCHelpersMod]; rfl))
      subst hb; simp only [buildUncolIdxSetProg, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "idxSetInit" (by decide)
      · exact hmemS "idxSetInsert" (by decide)
    · have hb := hbody_eq _ (hh.get (n := "appCInitRange") (by simp [appCHelpersMod]; rfl))
      subst hb; simp [appCInitRangeProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ (hh.get (n := "writeOutput") (by simp [appCHelpersMod]; rfl))
      subst hb; simp [writeOutput, forRange, forUp, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ (hh.get (n := "log2Word") (by simp [appCHelpersMod]; rfl))
      subst hb; simp [log2WordProg, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ hinit
      subst hb; simp [idxSetInit, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ hins
      subst hb; simp [idxSetInsert, Stmt.DirectCalls] at hdc
    · have hb := hbody_eq _ (hg.get (n := "incBuild") (by simp [graphMod]; rfl))
      subst hb; simp only [incBuild, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl <;> exact hmemS "incAddHalf" (by decide)
    · have hb := hbody_eq _ (hg.get (n := "incAddHalf") (by simp [graphMod]; rfl))
      subst hb; simp [incAddHalfProg, Stmt.DirectCalls] at hdc
  exact noOracle_of_closed hcall hclosed (hmemS name hname)

/-- `msvaCase2Wrap` (and `msvaCase2Call`) never reach `dp.fClear` since all their callees are
deterministic `appCHelpers` or `msvaMod` procedures. -/
private theorem msvaCase2Wrap_noClear {p : Program} {dp : DS9.RDictProcs} {idx : String → ℕ}
    (hh : appCHelpersMod.Placed p idx) (hg : graphMod.Placed p idx)
    (hm : MSVAProg.msvaMod.Placed p idx) (hml : MSVAProg.msvaLeafMod.Placed p idx)
    (hinit : p.procs[idx "idxSetInit"]? = some idxSetInit)
    (hins : p.procs[idx "idxSetInsert"]? = some idxSetInsert)
    (hNotHash_det : ∀ nm ∈ appCHelperDetNames, dp.isHash (idx nm) = false)
    (hNotHash_msva : ∀ nm ∈ MSVAProg.msvaAllNames, dp.isHash (idx nm) = false)
    (hNotHash_wrap : dp.isHash (idx "msvaCase2Wrap") = false)
    (hNotHash_call : dp.isHash (idx "msvaCase2Call") = false) :
    ∀ g, p.Reaches (idx "msvaCase2Wrap") g → g ≠ dp.fClear := by
  let O := DS9.rdictOracle 13 dp (fun _ => false)
  have hO_det : ∀ nm ∈ appCHelperDetNames, O.call (idx nm) = none :=
    fun nm h => DS9.rdictOracle_call_of_not_isHash (hNotHash_det nm h)
  have hO_msva : ∀ nm ∈ MSVAProg.msvaAllNames, O.call (idx nm) = none :=
    fun nm h => DS9.rdictOracle_call_of_not_isHash (hNotHash_msva nm h)
  have hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet :=
    hml.get (n := "idxSetGet") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete :=
    hml.get (n := "idxSetDelete") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask :=
    hml.get (n := "nextPow2Mask") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hbl_p : p.procs[idx "bitLength"]? = some bitLength :=
    hml.get (n := "bitLength") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hno_msva : ∀ {nm : String}, nm ∈ MSVAProg.msvaAllNames → p.NoOracle O (idx nm) :=
    fun h => MSVAProg.msvaMod_noOracle hm hget_p hdel_p hmask_p hbl_p hO_msva h
  have hno_det : ∀ {nm : String}, nm ∈ appCHelperDetNames → p.NoOracle O (idx nm) :=
    fun h => appCHelpers_noOracle hh hg hinit hins hO_det h
  have hne_of_nh : ∀ f, dp.isHash f = false → f ≠ dp.fClear := fun f hf =>
    ((DS9.RDictProcs.isHash_eq_false_iff dp f).mp hf).2.2.2.2
  let S : ℕ → Prop := fun f => f = idx "msvaCase2Wrap" ∨ f = idx "msvaCase2Call"
  let T : ℕ → Prop := fun f => p.NoOracle O f
  intro g hfg
  refine reaches_ne_of_closed (S := S) (T := T) (bad := dp.fClear) ?_
    (fun _ hT => noClear_of_noOracle hT) ?_ (Or.inl rfl) hfg
  · rintro f (rfl | rfl)
    · exact hne_of_nh _ hNotHash_wrap
    · exact hne_of_nh _ hNotHash_call
  · rintro f (rfl | rfl) body hproc k hdc
    · have hp := hh.get (n := "msvaCase2Wrap") (by simp [appCHelpersMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [msvaCase2WrapProg, Stmt.DirectCalls, or_false] at hdc
      rcases hdc with rfl | rfl | rfl | rfl
      · exact Or.inr (hno_det (nm := "msvaCase2Setup") (by decide))
      · exact Or.inr (hno_msva (nm := "msvaPow2Param") (by decide))
      · exact Or.inr (hno_msva (nm := "msvaIterCutoff") (by decide))
      · exact Or.inl (Or.inr rfl)
    · have hp := hh.get (n := "msvaCase2Call") (by simp [appCHelpersMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [msvaCase2CallProg, msvaCase2PtrPrefix, Stmt.DirectCalls, false_or, or_false] at hdc
      subst hdc
      exact Or.inr (hno_msva (nm := "msvaLemmaC4Case2") (by decide))

/-! ### 3. Placed helper specifications (shared by simple and multigraph) -/

/-- Bundles all `MeetsPriv` and `OMeetsP` specifications for `appCHelpersMod` in any program
placing `appCHelpersMod`, `graphMod`, `arrayMod`, `msvaMod`, `msvaLeafMod`, `idxSetInit`, and
`idxSetInsert`. -/
theorem appCHelpers_specs {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {idx : String → ℕ}
    (hh : appCHelpersMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hm : MSVAProg.msvaMod.Placed p idx) (hml : MSVAProg.msvaLeafMod.Placed p idx)
    (hinit : p.procs[idx "idxSetInit"]? = some idxSetInit)
    (hins : p.procs[idx "idxSetInsert"]? = some idxSetInsert)
    (hO_det : ∀ name ∈ appCHelperDetNames, O.call (idx name) = none)
    (hO_msva : ∀ name ∈ MSVAProg.msvaAllNames, O.call (idx name) = none)
    (hO_wrap : O.call (idx "msvaCase2Wrap") = none)
    (hO_call : O.call (idx "msvaCase2Call") = none)
    (d : ℕ) :
    MeetsPriv w p (idx "appCInitRange")
      ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length) ∧
    MeetsPriv w p (idx "writeOutput")
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12) ∧
    MeetsPriv w p (idx "log2Word")
      ((log2WordSpec w).withCost fun n _ => log2WordCost n) ∧
    MeetsPriv w p (idx "lemmaC2Check")
      ((lemmaC2CheckSpec w).withCost fun x _ => lemmaC2CheckCost x.1 x.2.1) ∧
    MeetsPriv w p (idx "lemmaC4Check")
      ((lemmaC4CheckSpec w).withCost fun a _ => lemmaC4CheckCost a.1 a.2.2.length) ∧
    OMeetsP O w p (idx "msvaCase2Wrap")
      ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  have hlog := smallDeltaLogProg_meetsPriv (w := w)
    (hh.get (n := "smallDeltaLog") (by simp [appCHelpersMod]; rfl))
  have hlam0 := smallDeltaLam0Prog_meetsPriv
    (hh.get (n := "smallDeltaLam0") (by simp [appCHelpersMod]; rfl)) hlog
  have his2 := smallDeltaIsCase2Prog_meetsPriv
    (hh.get (n := "smallDeltaIsCase2") (by simp [appCHelpersMod]; rfl)) hlog
  have hcnt := countUncolProg_meetsPriv (w := w)
    (hh.get (n := "countUncol") (by simp [appCHelpersMod]; rfl))
  have hc2chk := lemmaC2CheckProg_meetsPriv
    (hh.get (n := "lemmaC2Check") (by simp [appCHelpersMod]; rfl)) hcnt hlam0
  have hc4chk := lemmaC4CheckProg_meetsPriv
    (hh.get (n := "lemmaC4Check") (by simp [appCHelpersMod]; rfl)) hcnt his2
  have hinitR := appCInitRangeProg_meetsPriv (w := w)
    (hh.get (n := "appCInitRange") (by simp [appCHelpersMod]; rfl))
  have hwo := writeOutput_meetsPriv (w := w)
    (hh.get (n := "writeOutput") (by simp [appCHelpersMod]; rfl))
  have hlog2 := log2WordProg_meetsPriv (w := w)
    (hh.get (n := "log2Word") (by simp [appCHelpersMod]; rfl))
  have hinc := (graphMod_meetsPriv (w := w) hg ha).1
  have hbui := buildUncolIdxSetProg_meetsPriv (w := w)
    (hh.get (n := "buildUncolIdxSet") (by simp [appCHelpersMod]; rfl))
    (idxSetInit_meetsPriv (w := w) hinit) (idxSetInsert_meetsPriv (w := w) hins)
  have hsetup := msvaCase2SetupProg_meetsPriv
    (hh.get (n := "msvaCase2Setup") (by simp [appCHelpersMod]; rfl)) hinc hbui
  have hget_p : p.procs[idx "idxSetGet"]? = some idxSetGet :=
    hml.get (n := "idxSetGet") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hdel_p : p.procs[idx "idxSetDelete"]? = some idxSetDelete :=
    hml.get (n := "idxSetDelete") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hmask_p : p.procs[idx "nextPow2Mask"]? = some nextPow2Mask :=
    hml.get (n := "nextPow2Mask") (by simp [MSVAProg.msvaLeafMod]; rfl)
  have hbl_p : p.procs[idx "bitLength"]? = some bitLength :=
    hml.get (n := "bitLength") (by simp [MSVAProg.msvaLeafMod]; rfl)
  obtain ⟨hpow2, hcut, -, -⟩ := MSVAProg.msvaMod_det_meetsPriv (w := w) hm hget_p hdel_p hmask_p hbl_p
  have hno_msva : ∀ {name : String}, name ∈ MSVAProg.msvaAllNames → p.NoOracle O (idx name) :=
    fun h => MSVAProg.msvaMod_noOracle hm hget_p hdel_p hmask_p hbl_p hO_msva h
  have hno_setup := appCHelpers_noOracle hh hg hinit hins hO_det (name := "msvaCase2Setup") (by decide)
  have hcall := msvaCase2CallProg_omeetsP (w := w) hO_call
    (hh.get (n := "msvaCase2Call") (by simp [appCHelpersMod]; rfl))
    hm hget_p hdel_p hmask_p hbl_p (hno_msva (by decide)) d
  have hwrap := msvaCase2WrapProg_omeetsP hO_wrap
    (hh.get (n := "msvaCase2Wrap") (by simp [appCHelpersMod]; rfl))
    hsetup hno_setup hpow2 (hno_msva (by decide)) hcut (hno_msva (by decide)) d hcall
  exact ⟨hinitR, hwo, hlog2, hc2chk, hc4chk, hwrap⟩

/-! ### 4. Call-set helpers and dictionary realization hypothesis bundle -/

/-- Every procedure called directly by `corC1SimpleMainProg` is one of its six callees. -/
theorem corC1SimpleMainProg_calls_mem (eVertArrays initRangeP openDictP eulerP c2P c4P writeOutP g : ℕ)
    (h : (corC1SimpleMainProg eVertArrays initRangeP openDictP eulerP c2P c4P writeOutP).Calls g) :
    g = initRangeP ∨ g = openDictP ∨ g = eulerP ∨ g = c2P ∨ g = c4P ∨ g = writeOutP := by
  simp only [corC1SimpleMainProg, simpleSetupOpenStmt, simpleSetupStmt, simpleStage23OutStmt,
    Stmt.Calls, false_or, or_false] at h
  rcases h with (rfl | rfl) | rfl | rfl | rfl | rfl <;> tauto

/-- Every procedure called directly by `corC1MultiMainProg` is one of its eight callees. -/
theorem corC1MultiMainProg_calls_mem (eVertArrays vVertArrays initRangeP openDictP multiEulerP
    subMaxDegP multiC2P multiC4P multiVizBatchP writeOutP g : ℕ)
    (h : (corC1MultiMainProg eVertArrays vVertArrays initRangeP openDictP multiEulerP subMaxDegP
      multiC2P multiC4P multiVizBatchP writeOutP).Calls g) :
    g = initRangeP ∨ g = openDictP ∨ g = multiEulerP ∨ g = subMaxDegP ∨ g = multiC2P ∨
      g = multiC4P ∨ g = multiVizBatchP ∨ g = writeOutP := by
  simp only [corC1MultiMainProg, simpleSetupOpenStmt, simpleSetupStmt, multiPostEulerStmt,
    multiStage23OutStmt, multiBypassOutStmt, Stmt.Calls, false_or, or_false] at h
  rcases h with (rfl | rfl) | rfl | rfl | (rfl | rfl | rfl) | (rfl | rfl) <;> tauto

/-- Dictionary realization hypotheses for a fixed WordRAM program `p` with dictionary
entry procedures `dp`:
- `R`: `DictWrap.RDictPlaced w p dp` for every word size `w` with `4096 < 2 ^ w`, with a uniform
  `w`-independent attempt-cost bound `K_att` (discharged by
  `DictWrap.rdictModules_placed_uniform` in `Vizing/DictWrap/BackendPriv.lean` with
  `K_att = DictWrap.K_rdictAttempt`).
- `H56`: `DictWrap.DictProp56Hyp w p (R w hw).fCreate ...` with a uniform `w`-independent failure
  constant `C_fail` (discharged by `Vizing/Dict/` with `C_fail = C_dictFail`).
- `hmem`, `hdpKMin`, `hKmin`: capacity / memory-size constraints satisfied by
  `dp = DictWrap.rdictProcsOf idx` (`dp.kMin = DictWrap.rdictKMin`).
- `hNoClear_init`: `dp.fInit` never reaches `dp.fClear` in `p` (discharged by `rdictModules`,
  where `rdictInit` calls only `rdictInitSetup` and `rdictTryCreate`). -/
structure CorC1DictHyp (p : Program) (dp : DS9.RDictProcs) where
  K_att : ℕ
  C_fail : ℕ
  hmem : dp.memSize = DictWrap.rdictMemSize
  hcb : dp.colorBound = none
  hkb : dp.keyBound = none
  hdpKMin : 2 ≤ dp.kMin
  hKmin : 8 * C_fail ≤ dp.kMin ^ 7
  R : ∀ w, 4096 < 2 ^ w → DictWrap.RDictPlaced w p dp
  hK_att : ∀ w (hw : 4096 < 2 ^ w), DictWrap.rdictAttemptCostK (R w hw).B ≤ K_att
  H56 : ∀ w (hw : 4096 < 2 ^ w),
    DictWrap.DictProp56Hyp w p (R w hw).fCreate (R w hw).fLookup (R w hw).fDelete (R w hw).fInsert
  hC_fail : ∀ w (hw : 4096 < 2 ^ w), (H56 w hw).C_fail = C_fail
  hNoClear_init : ∀ g, p.Reaches dp.fInit g → g ≠ dp.fClear

/-- Shared `ENNReal` probability helper: `((max n 2 : ℕ)^d)⁻¹ / 2 + ((max n 2 : ℝ≥0∞)⁻¹^d) / 2 =
((max n 2 : ℕ)^d)⁻¹`. -/
private theorem corC1_add_halves_prob (n d : ℕ) :
    (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2 + ((max (n : ℝ≥0∞) 2)⁻¹ ^ d) / 2 =
      (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
  have hcast : ((max (n : ℝ≥0∞) 2)⁻¹ ^ d) = (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ := by
    rw [ENNReal.inv_pow]; congr 1
    rcases le_total n 2 with h | h
    · have h' : (n : ℝ≥0∞) ≤ 2 := by exact_mod_cast h
      rw [max_eq_right h, max_eq_right h']; norm_num
    · have h' : (2 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast h
      rw [max_eq_left h, max_eq_left h']
  rw [hcast, ENNReal.add_halves]

/-- Shared step-budget helper combining the algorithm budget `T_A = C_alg * M` and the
one-session Corollary C.1 dictionary bound `rdictTimeOneCorC1 ... K_sess` into `K_pre * M`
(with no `log n` factor). -/
private theorem corC1_pre_cost_le {K_att K_att_w C_fail d C_alg C_cap M K_sess : ℕ}
    (hKatt : K_att_w ≤ K_att) (hM : 1 ≤ M) (hK_le : K_sess ≤ C_cap * M) :
    (C_alg * M + 2) + DictWrap.rdictTimeOneCorC1 K_att_w C_fail d (C_alg * M) K_sess ≤
      ((C_alg + 2) + K_att * (8 * (C_alg + 2) +
        (8 * d * (Nat.log 2 (DictWrap.corC1Thresh C_fail) + 2) + 28) * C_cap)) * M := by
  set C_dict := 8 * d * (Nat.log 2 (DictWrap.corC1Thresh C_fail) + 2) + 28
  have h1 : DictWrap.rdictTimeOneCorC1 K_att_w C_fail d (C_alg * M) K_sess ≤
      K_att * (8 * (C_alg * M + 2) + C_dict * K_sess) :=
    le_trans (DictWrap.rdictTimeOneCorC1_le K_att_w C_fail d (C_alg * M) K_sess)
      (Nat.mul_le_mul_right _ hKatt)
  have h2 : C_alg * M + 2 ≤ (C_alg + 2) * M := by
    have : (C_alg + 2) * M = C_alg * M + 2 * M := by ring
    omega
  have h3 : C_dict * K_sess ≤ C_dict * C_cap * M := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C_dict hK_le
  have h4 : K_att * (8 * (C_alg * M + 2) + C_dict * K_sess) ≤
      K_att * (8 * (C_alg + 2) + C_dict * C_cap) * M := by
    have h4a : 8 * (C_alg * M + 2) + C_dict * K_sess ≤ (8 * (C_alg + 2) + C_dict * C_cap) * M := by
      have hexp : (8 * (C_alg + 2) + C_dict * C_cap) * M =
          8 * ((C_alg + 2) * M) + C_dict * C_cap * M := by ring
      omega
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left K_att h4a
  have hdist : ((C_alg + 2) + K_att * (8 * (C_alg + 2) + C_dict * C_cap)) * M =
      (C_alg + 2) * M + K_att * (8 * (C_alg + 2) + C_dict * C_cap) * M := by ring
  omega

/-- Shared effective dictionary capacity bound: `appCEffDictCap extCfg vCfg dpKMin m ≤
(16 + appCDictCapConst extCfg vCfg + dpKMin) * m` for all `m : ℕ`. -/
private theorem appCEffDictCap_le_mul (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (dpKMin m : ℕ) :
    appCEffDictCap extCfg vCfg dpKMin m ≤ (16 + appCDictCapConst extCfg vCfg + dpKMin) * m := by
  unfold appCEffDictCap appCDictCap
  split_ifs with hm0
  · omega
  · have hm1 : 1 ≤ m := by omega
    have h1 : appCDictCapConst extCfg vCfg ≤ appCDictCapConst extCfg vCfg * m :=
      Nat.le_mul_of_pos_right _ hm1
    have h2 : dpKMin ≤ dpKMin * m := Nat.le_mul_of_pos_right _ hm1
    have hdist : (16 + appCDictCapConst extCfg vCfg + dpKMin) * m =
        16 * m + appCDictCapConst extCfg vCfg * m + dpKMin * m := by ring
    omega

/-- Shared `hnK : n ≤ 2 * appCEffDictCap extCfg vCfg dpKMin m` from `n ≤ 2 * m`. -/
private theorem n_le_two_mul_appCEffDictCap (extCfg : ExtendToCfg) (vCfg : VizingBatchExtendCfg)
    (dpKMin : ℕ) {n m : ℕ} (hnm : n ≤ 2 * m) :
    n ≤ 2 * appCEffDictCap extCfg vCfg dpKMin m := by
  unfold appCEffDictCap appCDictCap
  split_ifs with hm0
  · omega
  · omega

/-! ### 5. Part 1: Simple-graph Corollary C.1 (`SmallDegreeEdgeColoringStatement`) -/

/-- Static program layout for Corollary C.1 part 1 (simple graphs): one fixed
WordRAM program `p` placing `appCSimpleEntryMod` at index `0` alongside `appCOpenDictMod`,
`eulerColorMod`, `appCSimpleStageMod`, `appCHelpersMod`, `sec10BaseMod`, `graphMod`, `arrayMod`,
`msvaMod`, `msvaLeafMod`, and `idxSetInit`/`idxSetInsert`. -/
structure CorC1SimpleLayout where
  cfg : ExtendToGenCfg
  vCfg : VizingBatchExtendCfg
  cProg : ℕ
  dp : DS9.RDictProcs
  p : Program
  idx : String → ℕ
  extName : String
  vizingBatchName : String
  rdictInitName : String
  hidx0 : idx "corC1SimpleMain" = 0
  hrdictInit : idx rdictInitName = dp.fInit
  hcProg_space : appCLinearWordC cfg.toExtendToCfg vCfg dp.kMin ≤ cProg
  hcProg_derec : derecMinC p ≤ cProg
  hentryMod : (appCSimpleEntryMod cfg.toExtendToCfg.vertArrays).Placed p idx
  hopenMod : (appCOpenDictMod cProg cfg.toExtendToCfg vCfg dp.kMin rdictInitName).Placed p idx
  heulerMod : (eulerColorMod extName).Placed p idx
  hstageMod : (appCSimpleStageMod vCfg.vertArrays extName vizingBatchName).Placed p idx
  hhelpersMod : appCHelpersMod.Placed p idx
  hsec10Mod : sec10BaseMod.Placed p idx
  hgraphMod : graphMod.Placed p idx
  harrayMod : arrayMod.Placed p idx
  hmsvaMod : MSVAProg.msvaMod.Placed p idx
  hmsvaLeafMod : MSVAProg.msvaLeafMod.Placed p idx
  hidxInit : p.procs[idx "idxSetInit"]? = some idxSetInit
  hidxInsert : p.procs[idx "idxSetInsert"]? = some idxSetInsert
  hNotHash : ∀ name ∈ corC1SimpleNonDictNames, dp.isHash (idx name) = false

/-- Top-down call-order certificate ensuring `L.p.IsGuarded` via `eulerColor_isGuarded`. -/
structure CorC1SimpleGuarded (L : CorC1SimpleLayout) : Prop where
  h0_init : 0 < L.idx "appCInitRange"
  h0_open : 0 < L.idx "appCOpenDict"
  h0_eul : 0 < L.idx "eulerColor"
  h0_c2 : 0 < L.idx "lemmaC2"
  h0_c4 : 0 < L.idx "lemmaC4"
  h0_wo : 0 < L.idx "writeOutput"
  heul_deg : L.idx "eulerColor" < L.idx "subMaxDeg"
  heul_base : L.idx "eulerColor" < L.idx "baseCaseColor"
  heul_prep : L.idx "eulerColor" < L.idx "eulerPrepPart"
  heul_post : L.idx "eulerColor" < L.idx "eulerPostComb"
  heul_ext : L.idx "eulerColor" < L.idx L.extName
  hother_nonrec : ∀ f s, f ≠ 0 → f ≠ L.idx "eulerColor" →
    L.p.procs[f]? = some s → ∀ g, s.Calls g → f < g

theorem corC1Simple_isGuarded {L : CorC1SimpleLayout} (G : CorC1SimpleGuarded L) :
    L.p.IsGuarded := by
  have heul_p : L.p.procs[L.idx "eulerColor"]? = some (eulerColorProg
      (L.idx "subMaxDeg") (L.idx "baseCaseColor") (L.idx "eulerPrepPart")
      (L.idx "eulerPostComb") (L.idx L.extName) (L.idx "eulerColor")) :=
    L.heulerMod.get (n := "eulerColor") (by simp [eulerColorMod]; rfl)
  refine eulerColor_isGuarded heul_p G.heul_deg G.heul_base G.heul_prep G.heul_post G.heul_ext ?_
  intro f s hf_ne hs g hg
  by_cases hf0 : f = 0
  · subst hf0
    have h0 := L.hentryMod.get (n := "corC1SimpleMain") (by simp [appCSimpleEntryMod]; rfl)
    rw [L.hidx0] at h0
    rw [h0] at hs
    have hseq : s = corC1SimpleMainProg L.cfg.toExtendToCfg.vertArrays (L.idx "appCInitRange")
        (L.idx "appCOpenDict") (L.idx "eulerColor") (L.idx "lemmaC2") (L.idx "lemmaC4")
        (L.idx "writeOutput") :=
      (Option.some.inj hs).symm
    subst hseq
    rcases corC1SimpleMainProg_calls_mem _ _ _ _ _ _ _ g hg with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact G.h0_init
    · exact G.h0_open
    · exact G.h0_eul
    · exact G.h0_c2
    · exact G.h0_c4
    · exact G.h0_wo
  · exact G.hother_nonrec f s hf0 hf_ne hs g hg

/-- **No-clear reachability certificate for simple-graph Corollary C.1**: procedure `0` never
reaches `L.dp.fClear`, proved for all `AppCProg` + `Sec10Prog` + `MSVAProg` procedures given
callee non-reachability for `rdictInit`, `extName`, and `vizingBatchName`. -/
theorem corC1Simple_noClear (L : CorC1SimpleLayout)
    (hNoClear_init : ∀ g, L.p.Reaches L.dp.fInit g → g ≠ L.dp.fClear)
    (hNoClear_ext : ∀ g, L.p.Reaches (L.idx L.extName) g → g ≠ L.dp.fClear)
    (hNoClear_vbatch : ∀ g, L.p.Reaches (L.idx L.vizingBatchName) g → g ≠ L.dp.fClear) :
    ∀ g, L.p.Reaches 0 g → g ≠ L.dp.fClear := by
  let O := DS9.rdictOracle 13 L.dp (fun _ => false)
  have hO_call : ∀ nm ∈ corC1SimpleNonDictNames, O.call (L.idx nm) = none :=
    fun nm h => DS9.rdictOracle_call_of_not_isHash (L.hNotHash nm h)
  have hO_det : ∀ nm ∈ appCHelperDetNames, O.call (L.idx nm) = none :=
    fun nm h => hO_call nm (by simp [corC1SimpleNonDictNames, h])
  have hO_sec10 : ∀ nm ∈ sec10DetNames, O.call (L.idx nm) = none :=
    fun nm h => hO_call nm (by simp [corC1SimpleNonDictNames, h])
  have hno_det : ∀ {nm : String}, nm ∈ appCHelperDetNames → L.p.NoOracle O (L.idx nm) :=
    fun h => appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det h
  have hno_sec10 := sec10BaseMod_noOracle L.hsec10Mod L.hgraphMod L.harrayMod hO_sec10
  have hnc_msva := msvaCase2Wrap_noClear L.hhelpersMod L.hgraphMod L.hmsvaMod L.hmsvaLeafMod
    L.hidxInit L.hidxInsert
    (fun nm h => L.hNotHash nm (by simp [corC1SimpleNonDictNames, h]))
    (fun nm h => L.hNotHash nm (by simp [corC1SimpleNonDictNames, h]))
    (L.hNotHash "msvaCase2Wrap" (by simp [corC1SimpleNonDictNames]))
    (L.hNotHash "msvaCase2Call" (by simp [corC1SimpleNonDictNames]))
  have hne_of_mem : ∀ nm ∈ corC1SimpleNonDictNames, L.idx nm ≠ L.dp.fClear := fun nm h =>
    ((DS9.RDictProcs.isHash_eq_false_iff L.dp (L.idx nm)).mp (L.hNotHash nm h)).2.2.2.2
  let S : ℕ → Prop := fun f =>
    f = 0 ∨ f = L.idx "appCOpenDict" ∨ f = L.idx "eulerColor" ∨
    f = L.idx "lemmaC2" ∨ f = L.idx "lemmaC4"
  let T : ℕ → Prop := fun f => ∀ g, L.p.Reaches f g → g ≠ L.dp.fClear
  intro g hfg
  refine reaches_ne_of_closed (S := S) (T := T) (bad := L.dp.fClear) ?_ (fun _ hT => hT) ?_
    (Or.inl rfl) hfg
  · rintro f (rfl | rfl | rfl | rfl | rfl)
    · rw [← L.hidx0]; exact hne_of_mem "corC1SimpleMain" (by simp [corC1SimpleNonDictNames])
    · exact hne_of_mem "appCOpenDict" (by simp [corC1SimpleNonDictNames])
    · exact hne_of_mem "eulerColor" (by simp [corC1SimpleNonDictNames])
    · exact hne_of_mem "lemmaC2" (by simp [corC1SimpleNonDictNames])
    · exact hne_of_mem "lemmaC4" (by simp [corC1SimpleNonDictNames])
  · rintro f (rfl | rfl | rfl | rfl | rfl) body hproc k hdc
    · have hp := L.hentryMod.get (n := "corC1SimpleMain") (by simp [appCSimpleEntryMod]; rfl)
      rw [L.hidx0] at hp; rw [hp] at hproc
      have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [corC1SimpleMainProg, simpleSetupOpenStmt, simpleSetupStmt, simpleStage23OutStmt,
        Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with (rfl | rfl) | rfl | rfl | rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "appCInitRange") (by decide)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "writeOutput") (by decide)))
    · have hp := L.hopenMod.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [appCOpenDictProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "log2Word") (by decide)))
      · rw [L.hrdictInit]; exact Or.inr hNoClear_init
    · have hp := L.heulerMod.get (n := "eulerColor") (by simp [eulerColorMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [eulerColorProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (noClear_of_noOracle hno_sec10.1)
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.1)
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.2.1)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.2.2)
      · exact Or.inr hNoClear_ext
    · have hp := L.hstageMod.get (n := "lemmaC2") (by simp [appCSimpleStageMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [lemmaC2Prog, Stmt.DirectCalls, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "lemmaC2Check") (by decide)))
      · exact Or.inr hNoClear_ext
    · have hp := L.hstageMod.get (n := "lemmaC4") (by simp [appCSimpleStageMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [lemmaC4Prog, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "lemmaC4Check") (by decide)))
      · exact Or.inr hNoClear_vbatch
      · exact Or.inr hnc_msva

/-- Complete callee bundle for Corollary C.1 part 1 (`SmallDegreeEdgeColoringStatement`).
- `hExtendTo`: discharged by `Vizing.extendToMod_lemma_10_2` (`Vizing/ExtendProg/Bundle.lean`).
- `hVizingBatch`: discharged by `Vizing/BatchProg/`.
- `dict`: discharged by `Vizing/Dict/` (`DictProp56Hyp`) and `Vizing/DictWrap/BackendPriv.lean`
  (`DictWrap.rdictModules_placed_uniform`, `K_att = DictWrap.K_rdictAttempt`). -/
structure CorC1SimpleCallees where
  layout : CorC1SimpleLayout
  guarded : CorC1SimpleGuarded layout
  /-- **Dictionary realization (`Vizing/Dict/` and `Vizing/DictWrap/`)**. -/
  dict : CorC1DictHyp layout.p layout.dp
  /-- **Callee 1 (`Extend-To`, Lemma 10.2 — `Vizing/ExtendProg/Bundle.lean`)**. -/
  hExtendTo : ∀ w K isPriv, 4096 < 2 ^ w →
    ExtendToGenMeetsTail layout.cfg K (DS9.rdictOracle w layout.dp isPriv) w layout.p
      (layout.idx layout.extName)
  /-- **Callee 2 (Batch Lemma 4.2 Vizing extension — `Vizing/BatchProg/`)**. -/
  hVizingBatch : ∀ w K isPriv, 4096 < 2 ^ w →
    VizingBatchExtendMeets layout.vCfg K (DS9.rdictOracle w layout.dp isPriv) w layout.p
      (layout.idx layout.vizingBatchName)
  /-- `Extend-To` never calls `rdictClear` (`Vizing/ExtendProg/`). -/
  hNoClear_ext : ∀ g, layout.p.Reaches (layout.idx layout.extName) g → g ≠ layout.dp.fClear
  /-- Batch Vizing extension never calls `rdictClear` (`Vizing/BatchProg/`). -/
  hNoClear_vbatch : ∀ g, layout.p.Reaches (layout.idx layout.vizingBatchName) g → g ≠ layout.dp.fClear

/-- Instantiates `corC1SimpleMainProg_omeetsP` for a fixed callee bundle `C`,
word size `w` (`4096 < 2 ^ w`), private-memory indicator `isPriv`, and confidence `d`. -/
private theorem corC1Simple_main_omeetsP (C : CorC1SimpleCallees)
    (w : ℕ) (isPriv : ℕ → Bool) (h4096 : 4096 < 2 ^ w) (d : ℕ) :
    let L := C.layout
    let O := DS9.rdictOracle w L.dp isPriv
    OMeetsP O w L.p 0
      (entryOSpecFor O w AppCSimpleInput.enc
        (CorC1SimpleValid L.cfg L.vCfg L.cProg L.dp isPriv w)
        (fun x => corC1SimpleTimeConst L.cfg L.vCfg d *
          (x.es.length * (Nat.log 2 x.G.maxDegree + 1) + 1))
        (fun x _ out _ => x.IsValidColoring out))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) := by
  intro L O
  have hO_call : ∀ name ∈ corC1SimpleNonDictNames, O.call (L.idx name) = none :=
    fun name hmem => DS9.rdictOracle_call_of_not_isHash (L.hNotHash name hmem)
  have hO_det : ∀ name ∈ appCHelperDetNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1SimpleNonDictNames, hm])
  have hO_sec10 : ∀ name ∈ sec10DetNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1SimpleNonDictNames, hm])
  have hO_msva : ∀ name ∈ MSVAProg.msvaAllNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1SimpleNonDictNames, hm])
  have hO0 : O.call 0 = none := by
    rw [← L.hidx0]; exact hO_call "corC1SimpleMain" (by simp [corC1SimpleNonDictNames])
  have hp0 : L.p.procs[0]? = some (corC1SimpleMainProg L.cfg.toExtendToCfg.vertArrays
      (L.idx "appCInitRange") (L.idx "appCOpenDict") (L.idx "eulerColor")
      (L.idx "lemmaC2") (L.idx "lemmaC4") (L.idx "writeOutput")) := by
    rw [← L.hidx0]
    exact L.hentryMod.get (n := "corC1SimpleMain") (by simp [appCSimpleEntryMod]; rfl)
  obtain ⟨hinitR, hwo, hlog2, hc2chk, hc4chk, hwrap⟩ := appCHelpers_specs (O := O) (w := w)
    L.hhelpersMod L.hgraphMod L.harrayMod L.hmsvaMod L.hmsvaLeafMod L.hidxInit L.hidxInsert
    hO_det hO_msva (hO_call "msvaCase2Wrap" (by simp [corC1SimpleNonDictNames]))
    (hO_call "msvaCase2Call" (by simp [corC1SimpleNonDictNames])) d
  have hno_init := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "appCInitRange") (by decide)
  have hno_wo := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "writeOutput") (by decide)
  have hno_log2 := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "log2Word") (by decide)
  have hno_c2chk := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "lemmaC2Check") (by decide)
  have hno_c4chk := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "lemmaC4Check") (by decide)
  have hp_open : L.p.procs[L.idx "appCOpenDict"]? = some (appCOpenDictProg L.cProg
      (appCArenaSlopeN L.cfg.toExtendToCfg L.vCfg) (appCArenaSlopeM L.cfg.toExtendToCfg L.vCfg)
      (appCArenaConst L.cfg.toExtendToCfg L.vCfg) (appCDictCapConst L.cfg.toExtendToCfg L.vCfg)
      L.dp.kMin (L.idx "log2Word") L.dp.fInit) := by
    rw [← L.hrdictInit]
    exact L.hopenMod.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
  have hopen := appCOpenDictProg_omeets (extCfg := L.cfg.toExtendToCfg) (vCfg := L.vCfg)
    (cProg := L.cProg) (dp := L.dp) (isPriv := isPriv) (w := w)
    (hO_call "appCOpenDict" (by simp [corC1SimpleNonDictNames])) hp_open hlog2 hno_log2
  have heuler : ∀ K, OMeetsP O w L.p (L.idx "eulerColor")
      ((eulerAppCTopOSpec L.cfg.toExtendToCfg K w).withCost fun x _ =>
        eulerAppCWhpConst L.cfg.toExtendToCfg d *
          (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    eulerColorMod_appC_omeetsP L.heulerMod L.hsec10Mod L.hgraphMod L.harrayMod
      (hO_call "eulerColor" (by simp [corC1SimpleNonDictNames])) hO_sec10
      (C.hExtendTo w K isPriv h4096).toEulerExtendTo d
  have hc2 : ∀ K, OMeetsP O w L.p (L.idx "lemmaC2")
      ((lemmaC2OSpec L.cfg K w).withCost fun x _ =>
        lemmaC2ProgBudget L.cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    lemmaC2Prog_omeetsP (hO_call "lemmaC2" (by simp [corC1SimpleNonDictNames]))
      (L.hstageMod.get (n := "lemmaC2") (by simp [appCSimpleStageMod]; rfl))
      hc2chk hno_c2chk (C.hExtendTo w K isPriv h4096) d
  have hc4 : ∀ K, OMeetsP O w L.p (L.idx "lemmaC4")
      ((lemmaC4OSpec L.vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget L.vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    lemmaC4Prog_omeetsP (hO_call "lemmaC4" (by simp [corC1SimpleNonDictNames]))
      (L.hstageMod.get (n := "lemmaC4") (by simp [appCSimpleStageMod]; rfl))
      hc4chk hno_c4chk (C.hVizingBatch w K isPriv h4096) d hwrap
  exact corC1SimpleMainProg_omeetsP hO0 hp0 hinitR hno_init hopen hwo hno_wo d heuler hc2 hc4

/-- **Corollary C.1, part 1 (`SmallDegreeEdgeColoringStatement`)** from the callee interfaces
(`Vizing/ExtendProg/`, `Vizing/BatchProg/`, `Vizing/Dict/`, `Vizing/DictWrap/`).

Departure from the paper: `SmallDegreeEdgeColoringStatement` assumes every vertex is incident to
at least one edge (`n ≤ 2 m`), because the `O(m log Δ)` time bound with failure probability
`n ^ (-d)` of Corollary C.1 is not proved when `n` is much larger than `m`. See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_1_of_callees (C : CorC1SimpleCallees) :
    SmallDegreeEdgeColoringStatement := by
  let L := C.layout
  have hGuarded : L.p.IsGuarded := corC1Simple_isGuarded C.guarded
  have hNoClear : ∀ g, L.p.Reaches 0 g → g ≠ L.dp.fClear :=
    corC1Simple_noClear L C.dict.hNoClear_init C.hNoClear_ext C.hNoClear_vbatch
  obtain ⟨A, B_d, C_d, hderec⟩ := derec_linear_explicit L.p hGuarded
  refine ⟨L.cProg + 1, WordRAM.Derec.compileHost L.p,
    WordRAM.Derec.compileHost_isNonRecursive L.p, fun d => ?_⟩
  let C_alg := corC1SimpleTimeConst L.cfg L.vCfg d
  let C_cap := 16 + appCDictCapConst L.cfg.toExtendToCfg L.vCfg + L.dp.kMin
  let C_dict := 8 * d * (Nat.log 2 (DictWrap.corC1Thresh C.dict.C_fail) + 2) + 28
  let K_pre := (C_alg + 2) + C.dict.K_att * (8 * (C_alg + 2) + C_dict * C_cap)
  let K_tot := A * K_pre + 5 * B_d + C_d
  refine ⟨K_tot, fun n G hdec es hnoiso hes => ?_⟩
  let x : AppCSimpleInput := ⟨n, G, hdec, es, hnoiso, hes⟩
  let m := es.length
  let w := linearWordSize L.cProg x.enc
  let isPriv := appCIsPriv L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m
  let K_sess := appCEffDictCap L.cfg.toExtendToCfg L.vCfg L.dp.kMin m
  have hwb := appCLinearWordC_bounds L.cfg.toExtendToCfg L.vCfg L.dp.kMin L.hcProg_space n es
  have h4096 : 4096 < 2 ^ w := hwb.2.2.2.2.2
  have hvalid : CorC1SimpleValid L.cfg L.vCfg L.cProg L.dp isPriv w x DS9.DictState.empty :=
    ⟨rfl, C.dict.hdpKMin, C.dict.hmem, C.dict.hcb, C.dict.hkb, rfl, hwb.1, hwb.2.2.1, hwb.2.2.2.1, hwb.2.2.2.2.1, h4096,
      appCIsPriv_alg L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m,
      fun hm => appCIsPriv_dict L.cfg.toExtendToCfg L.vCfg L.dp.kMin hm⟩
  have hPrivCap : DictWrap.PrivCapLe isPriv DictWrap.rdictMemSize K_sess :=
    appCIsPriv_privCapLe L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m
  have hhash0 : L.dp.isHash 0 = false := by
    rw [← L.hidx0]; exact L.hNotHash "corC1SimpleMain" (by simp [corC1SimpleNonDictNames])
  have hlen_x : x.enc.length < 2 ^ w := length_lt_two_pow_linearWordSize L.cProg x.enc
  have hwords_x : ∀ v ∈ x.enc, v < 2 ^ w := fun _ hv => lt_two_pow_linearWordSize_of_mem L.cProg hv
  have hpriv_in : ∀ a < x.enc.length, isPriv a = false := fun a ha => by
    have hlen : x.enc.length = 2 + 2 * m := encodeGraph_length_eq' es
    exact appCIsPriv_alg L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m a (by unfold appCAlgSpace; omega)
  have hnK : n ≤ 2 * K_sess :=
    n_le_two_mul_appCEffDictCap L.cfg.toExtendToCfg L.vCfg L.dp.kMin (appCSimple_n_le_two_mul_m x)
  have hmain := corC1Simple_main_omeetsP C w isPriv h4096 d
  have hcomb := DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1
    (C.dict.R w h4096) (C.dict.H56 w h4096) C.dict.hmem C.dict.hcb C.dict.hkb
    (by rw [C.dict.hC_fail w h4096]; exact C.dict.hKmin)
    hPrivCap hhash0 hNoClear hmain hvalid rfl hlen_x hwords_x hpriv_in (fun _ _ h => h) hnK d
  rw [corC1_add_halves_prob n d] at hcomb
  set M := G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1
  have hlen_es : m = G.edgeFinset.card := by
    have h1 := EdgeGraph.card_edges_ofSimpleGraph hes
    have h2 : (EdgeGraph.ofSimpleGraph G es hes).edges.card = m := by
      simp [EdgeGraph.ofSimpleGraph, EdgeGraph.ofEdgeList, m]
    omega
  have hM_ge : 1 ≤ M := by omega
  have hcomb_pre : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
      coins {ω | ∃ y k, RunsTo w L.p x.enc ω y k ∧ x.IsValidColoring y ∧ k ≤ K_pre * M} := by
    refine le_trans hcomb (measure_mono ?_)
    rintro ω ⟨out, k, hrun, hcol, hk⟩
    refine ⟨out, k, hrun, hcol, ?_⟩
    have hTA_eq : corC1SimpleTimeConst L.cfg L.vCfg d *
        (x.es.length * (Nat.log 2 x.G.maxDegree + 1) + 1) = C_alg * M := by
      dsimp only [C_alg, M, x]; rw [← hlen_es]
    rw [hTA_eq, C.dict.hC_fail w h4096] at hk
    have hK_le : K_sess ≤ C_cap * M := by
      have hmM : m ≤ M := by
        have := Nat.le_mul_of_pos_right G.edgeFinset.card (by omega : 0 < Nat.log 2 G.maxDegree + 1)
        dsimp only [M]; omega
      exact le_trans (appCEffDictCap_le_mul L.cfg.toExtendToCfg L.vCfg L.dp.kMin m)
        (Nat.mul_le_mul_left C_cap hmM)
    exact le_trans hk (corC1_pre_cost_le (C.dict.hK_att w h4096) hM_ge hK_le)
  have hderec_x := hderec L.cProg L.hcProg_derec x.enc
    (fun out k => x.IsValidColoring out ∧ k ≤ K_pre * M)
  refine le_trans hcomb_pre (le_trans hderec_x (measure_mono ?_))
  rintro ω ⟨y, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩
  refine ⟨y, cost, hrun, hcol, ?_⟩
  have hylen : y.length = m := by obtain ⟨χ, _, rfl⟩ := hcol; simp [x, m]
  have hxlen : x.enc.length = 2 + 2 * m := encodeGraph_length_eq' es
  have hmM : m ≤ M := by
    have := Nat.le_mul_of_pos_right G.edgeFinset.card (by omega : 0 < Nat.log 2 G.maxDegree + 1)
    dsimp only [M]; omega
  have hxy_le : x.enc.length + y.length ≤ 5 * M := by omega
  have h1 : A * k ≤ A * (K_pre * M) := Nat.mul_le_mul_left A hk
  have h2 : B_d * (x.enc.length + y.length) ≤ B_d * (5 * M) := Nat.mul_le_mul_left B_d hxy_le
  have h3 : C_d ≤ C_d * M := Nat.le_mul_of_pos_right C_d hM_ge
  have hK_eq : K_tot * M = A * (K_pre * M) + B_d * (5 * M) + C_d * M := by dsimp only [K_tot]; ring
  omega

/-! ### 6. Part 2: Multigraph Corollary C.1 (`SmallDegreeMultigraphEdgeColoringStatement`) -/

/-- Static program layout for Corollary C.1 part 2 (loopless multigraphs): one fixed
WordRAM program `p` placing `appCMultiEntryMod` at index `0` alongside `appCOpenDictMod`,
`multiEulerColorMod`, `appCMultiStageMod`, `appCHelpersMod`, `sec10BaseMod`, `graphMod`,
`arrayMod`, `msvaMod`, `msvaLeafMod`, and `idxSetInit`/`idxSetInsert`. -/
structure CorC1MultiLayout where
  cfg : MultiExtendToGenCfg
  vCfg : VizingBatchExtendCfg
  cProg : ℕ
  dp : DS9.RDictProcs
  p : Program
  idx : String → ℕ
  multiExtName : String
  multiVizingBatchName : String
  rdictInitName : String
  hidx0 : idx "corC1MultiMain" = 0
  hrdictInit : idx rdictInitName = dp.fInit
  hcProg_space : appCLinearWordC cfg.toExtendToCfg vCfg dp.kMin ≤ cProg
  hcProg_derec : derecMinC p ≤ cProg
  hentryMod : (appCMultiEntryMod cfg.toExtendToCfg.vertArrays vCfg.vertArrays
    multiVizingBatchName).Placed p idx
  hopenMod : (appCOpenDictMod cProg cfg.toExtendToCfg vCfg dp.kMin rdictInitName).Placed p idx
  heulerMod : (multiEulerColorMod multiExtName).Placed p idx
  hstageMod : (appCMultiStageMod vCfg.vertArrays multiExtName multiVizingBatchName).Placed p idx
  hhelpersMod : appCHelpersMod.Placed p idx
  hsec10Mod : sec10BaseMod.Placed p idx
  hgraphMod : graphMod.Placed p idx
  harrayMod : arrayMod.Placed p idx
  hmsvaMod : MSVAProg.msvaMod.Placed p idx
  hmsvaLeafMod : MSVAProg.msvaLeafMod.Placed p idx
  hidxInit : p.procs[idx "idxSetInit"]? = some idxSetInit
  hidxInsert : p.procs[idx "idxSetInsert"]? = some idxSetInsert
  hNotHash : ∀ name ∈ corC1MultiNonDictNames, dp.isHash (idx name) = false

/-- Top-down call-order certificate ensuring `L.p.IsGuarded` via `multiEulerColor_isGuarded`. -/
structure CorC1MultiGuarded (L : CorC1MultiLayout) : Prop where
  h0_init : 0 < L.idx "appCInitRange"
  h0_open : 0 < L.idx "appCOpenDict"
  h0_eul : 0 < L.idx "multiEulerColor"
  h0_deg : 0 < L.idx "subMaxDeg"
  h0_c2 : 0 < L.idx "multiLemmaC2"
  h0_c4 : 0 < L.idx "multiLemmaC4"
  h0_vb : 0 < L.idx L.multiVizingBatchName
  h0_wo : 0 < L.idx "writeOutput"
  heul_deg : L.idx "multiEulerColor" < L.idx "subMaxDeg"
  heul_mult : L.idx "multiEulerColor" < L.idx "subMaxMult"
  heul_base : L.idx "multiEulerColor" < L.idx "baseCaseColor"
  heul_prep : L.idx "multiEulerColor" < L.idx "eulerPrepPart"
  heul_post : L.idx "multiEulerColor" < L.idx "eulerPostComb"
  heul_ext : L.idx "multiEulerColor" < L.idx L.multiExtName
  hother_nonrec : ∀ f s, f ≠ 0 → f ≠ L.idx "multiEulerColor" →
    L.p.procs[f]? = some s → ∀ g, s.Calls g → f < g

theorem corC1Multi_isGuarded {L : CorC1MultiLayout} (G : CorC1MultiGuarded L) :
    L.p.IsGuarded := by
  have heul_p : L.p.procs[L.idx "multiEulerColor"]? = some (multiEulerColorProg
      (L.idx "subMaxDeg") (L.idx "subMaxMult") (L.idx "baseCaseColor") (L.idx "eulerPrepPart")
      (L.idx "eulerPostComb") (L.idx L.multiExtName) (L.idx "multiEulerColor")) :=
    L.heulerMod.get (n := "multiEulerColor") (by simp [multiEulerColorMod]; rfl)
  refine multiEulerColor_isGuarded heul_p G.heul_deg G.heul_mult G.heul_base G.heul_prep
    G.heul_post G.heul_ext ?_
  intro f s hf_ne hs g hg
  by_cases hf0 : f = 0
  · subst hf0
    have h0 := L.hentryMod.get (n := "corC1MultiMain") (by simp [appCMultiEntryMod]; rfl)
    rw [L.hidx0] at h0
    rw [h0] at hs
    have hseq : s = corC1MultiMainProg L.cfg.toExtendToCfg.vertArrays L.vCfg.vertArrays
        (L.idx "appCInitRange") (L.idx "appCOpenDict") (L.idx "multiEulerColor")
        (L.idx "subMaxDeg") (L.idx "multiLemmaC2") (L.idx "multiLemmaC4")
        (L.idx L.multiVizingBatchName) (L.idx "writeOutput") :=
      (Option.some.inj hs).symm
    subst hseq
    rcases corC1MultiMainProg_calls_mem _ _ _ _ _ _ _ _ _ _ g hg with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact G.h0_init
    · exact G.h0_open
    · exact G.h0_eul
    · exact G.h0_deg
    · exact G.h0_c2
    · exact G.h0_c4
    · exact G.h0_vb
    · exact G.h0_wo
  · exact G.hother_nonrec f s hf0 hf_ne hs g hg

/-- **No-clear reachability certificate for multigraph Corollary C.1**: procedure `0` never
reaches `L.dp.fClear`, proved for all `AppCProg` + `Sec10Prog` + `MSVAProg` procedures given
callee non-reachability for `rdictInit`, `multiExtName`, and `multiVizingBatchName`. -/
theorem corC1Multi_noClear (L : CorC1MultiLayout)
    (hNoClear_init : ∀ g, L.p.Reaches L.dp.fInit g → g ≠ L.dp.fClear)
    (hNoClear_ext : ∀ g, L.p.Reaches (L.idx L.multiExtName) g → g ≠ L.dp.fClear)
    (hNoClear_vbatch : ∀ g, L.p.Reaches (L.idx L.multiVizingBatchName) g → g ≠ L.dp.fClear) :
    ∀ g, L.p.Reaches 0 g → g ≠ L.dp.fClear := by
  let O := DS9.rdictOracle 13 L.dp (fun _ => false)
  have hO_call : ∀ nm ∈ corC1MultiNonDictNames, O.call (L.idx nm) = none :=
    fun nm h => DS9.rdictOracle_call_of_not_isHash (L.hNotHash nm h)
  have hO_det : ∀ nm ∈ appCHelperDetNames, O.call (L.idx nm) = none :=
    fun nm h => hO_call nm (by simp [corC1MultiNonDictNames, h])
  have hO_sec10 : ∀ nm ∈ sec10DetNames, O.call (L.idx nm) = none :=
    fun nm h => hO_call nm (by simp [corC1MultiNonDictNames, h])
  have hno_det : ∀ {nm : String}, nm ∈ appCHelperDetNames → L.p.NoOracle O (L.idx nm) :=
    fun h => appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det h
  have hno_sec10 := sec10BaseMod_noOracle L.hsec10Mod L.hgraphMod L.harrayMod hO_sec10
  have hnc_msva := msvaCase2Wrap_noClear L.hhelpersMod L.hgraphMod L.hmsvaMod L.hmsvaLeafMod
    L.hidxInit L.hidxInsert
    (fun nm h => L.hNotHash nm (by simp [corC1MultiNonDictNames, h]))
    (fun nm h => L.hNotHash nm (by simp [corC1MultiNonDictNames, h]))
    (L.hNotHash "msvaCase2Wrap" (by simp [corC1MultiNonDictNames]))
    (L.hNotHash "msvaCase2Call" (by simp [corC1MultiNonDictNames]))
  have hne_of_mem : ∀ nm ∈ corC1MultiNonDictNames, L.idx nm ≠ L.dp.fClear := fun nm h =>
    ((DS9.RDictProcs.isHash_eq_false_iff L.dp (L.idx nm)).mp (L.hNotHash nm h)).2.2.2.2
  let S : ℕ → Prop := fun f =>
    f = 0 ∨ f = L.idx "appCOpenDict" ∨ f = L.idx "multiEulerColor" ∨
    f = L.idx "multiLemmaC2" ∨ f = L.idx "multiLemmaC4"
  let T : ℕ → Prop := fun f => ∀ g, L.p.Reaches f g → g ≠ L.dp.fClear
  intro g hfg
  refine reaches_ne_of_closed (S := S) (T := T) (bad := L.dp.fClear) ?_ (fun _ hT => hT) ?_
    (Or.inl rfl) hfg
  · rintro f (rfl | rfl | rfl | rfl | rfl)
    · rw [← L.hidx0]; exact hne_of_mem "corC1MultiMain" (by simp [corC1MultiNonDictNames])
    · exact hne_of_mem "appCOpenDict" (by simp [corC1MultiNonDictNames])
    · exact hne_of_mem "multiEulerColor" (by simp [corC1MultiNonDictNames])
    · exact hne_of_mem "multiLemmaC2" (by simp [corC1MultiNonDictNames])
    · exact hne_of_mem "multiLemmaC4" (by simp [corC1MultiNonDictNames])
  · rintro f (rfl | rfl | rfl | rfl | rfl) body hproc k hdc
    · have hp := L.hentryMod.get (n := "corC1MultiMain") (by simp [appCMultiEntryMod]; rfl)
      rw [L.hidx0] at hp; rw [hp] at hproc
      have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [corC1MultiMainProg, simpleSetupOpenStmt, simpleSetupStmt, multiPostEulerStmt,
        multiStage23OutStmt, multiBypassOutStmt, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with (rfl | rfl) | rfl | rfl | (rfl | rfl | rfl) | (rfl | rfl)
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "appCInitRange") (by decide)))
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (noClear_of_noOracle hno_sec10.1)
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "writeOutput") (by decide)))
      · exact Or.inr hNoClear_vbatch
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "writeOutput") (by decide)))
    · have hp := L.hopenMod.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [appCOpenDictProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "log2Word") (by decide)))
      · rw [L.hrdictInit]; exact Or.inr hNoClear_init
    · have hp := L.heulerMod.get (n := "multiEulerColor") (by simp [multiEulerColorMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [multiEulerColorProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inr (noClear_of_noOracle hno_sec10.1)
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.1)
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.1)
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.2.1)
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (noClear_of_noOracle hno_sec10.2.2.2.2)
      · exact Or.inr hNoClear_ext
    · have hp := L.hstageMod.get (n := "multiLemmaC2") (by simp [appCMultiStageMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [multiLemmaC2Prog, Stmt.DirectCalls, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "lemmaC2Check") (by decide)))
      · exact Or.inr hNoClear_ext
    · have hp := L.hstageMod.get (n := "multiLemmaC4") (by simp [appCMultiStageMod]; rfl)
      rw [hp] at hproc; have hb : body = _ := (Option.some.inj hproc).symm; subst hb
      simp only [multiLemmaC4Prog, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl
      · exact Or.inr (noClear_of_noOracle (hno_det (nm := "lemmaC4Check") (by decide)))
      · exact Or.inr hNoClear_vbatch
      · exact Or.inr hnc_msva

/-- Complete callee bundle for Corollary C.1 part 2
(`SmallDegreeMultigraphEdgeColoringStatement`).
- `hMultiExtendTo`: discharged by `Vizing.multiExtendToMod_lemma_A_9`
  (`Vizing/ExtendProg/Bundle.lean`).
- `hMultiVizingBatch`: discharged by `Vizing/BatchProg/`.
- `dict`: discharged by `Vizing/Dict/` (`DictProp56Hyp`) and `Vizing/DictWrap/BackendPriv.lean`
  (`DictWrap.rdictModules_placed_uniform`, `K_att = DictWrap.K_rdictAttempt`). -/
structure CorC1MultiCallees where
  layout : CorC1MultiLayout
  guarded : CorC1MultiGuarded layout
  /-- **Dictionary realization (`Vizing/Dict/` and `Vizing/DictWrap/`)**. -/
  dict : CorC1DictHyp layout.p layout.dp
  /-- **Callee 1 (Multigraph `Extend-To`, Lemma A.9 — `Vizing/ExtendProg/Bundle.lean`)**. -/
  hMultiExtendTo : ∀ w K isPriv, 4096 < 2 ^ w →
    MultiExtendToGenMeetsTail layout.cfg K (DS9.rdictOracle w layout.dp isPriv) w layout.p
      (layout.idx layout.multiExtName)
  /-- **Callee 2 (Multigraph batch Vizing extension: Lemma A.3 and Vizing chains in multigraphs, `vizing-for-multi.tex:41-50` — `Vizing/BatchProg/`)**. -/
  hMultiVizingBatch : ∀ w K isPriv, 4096 < 2 ^ w →
    MultiVizingBatchExtendMeets layout.vCfg K (DS9.rdictOracle w layout.dp isPriv) w layout.p
      (layout.idx layout.multiVizingBatchName)
  /-- Multigraph `Extend-To` never calls `rdictClear` (`Vizing/ExtendProg/`). -/
  hNoClear_ext : ∀ g, layout.p.Reaches (layout.idx layout.multiExtName) g → g ≠ layout.dp.fClear
  /-- Multigraph batch Vizing extension never calls `rdictClear` (`Vizing/BatchProg/`). -/
  hNoClear_vbatch : ∀ g, layout.p.Reaches (layout.idx layout.multiVizingBatchName) g →
    g ≠ layout.dp.fClear

/-- Instantiates `corC1MultiMainProg_omeetsP` for a fixed callee bundle `C`,
word size `w` (`4096 < 2 ^ w`), private-memory indicator `isPriv`, and confidence `d`. -/
private theorem corC1Multi_main_omeetsP (C : CorC1MultiCallees)
    (w : ℕ) (isPriv : ℕ → Bool) (h4096 : 4096 < 2 ^ w) (d : ℕ) :
    let L := C.layout
    let O := DS9.rdictOracle w L.dp isPriv
    OMeetsP O w L.p 0
      (entryOSpecFor O w AppCMultiInput.enc
        (CorC1MultiValid L.cfg L.vCfg L.cProg L.dp isPriv w)
        (fun x => corC1MultiTimeConst L.cfg L.vCfg d *
          (x.es.length * (Nat.log 2 (multiMaxDegree x.es) + 1) + 1))
        (fun x _ out _ => x.IsValidColoring out))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) := by
  intro L O
  have hO_call : ∀ name ∈ corC1MultiNonDictNames, O.call (L.idx name) = none :=
    fun name hmem => DS9.rdictOracle_call_of_not_isHash (L.hNotHash name hmem)
  have hO_det : ∀ name ∈ appCHelperDetNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1MultiNonDictNames, hm])
  have hO_sec10 : ∀ name ∈ sec10DetNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1MultiNonDictNames, hm])
  have hO_msva : ∀ name ∈ MSVAProg.msvaAllNames, O.call (L.idx name) = none :=
    fun name hm => hO_call name (by simp [corC1MultiNonDictNames, hm])
  have hO0 : O.call 0 = none := by
    rw [← L.hidx0]; exact hO_call "corC1MultiMain" (by simp [corC1MultiNonDictNames])
  have hp0 : L.p.procs[0]? = some (corC1MultiMainProg L.cfg.toExtendToCfg.vertArrays
      L.vCfg.vertArrays (L.idx "appCInitRange") (L.idx "appCOpenDict")
      (L.idx "multiEulerColor") (L.idx "subMaxDeg") (L.idx "multiLemmaC2")
      (L.idx "multiLemmaC4") (L.idx L.multiVizingBatchName) (L.idx "writeOutput")) := by
    rw [← L.hidx0]
    exact L.hentryMod.get (n := "corC1MultiMain") (by simp [appCMultiEntryMod]; rfl)
  obtain ⟨hinitR, hwo, hlog2, hc2chk, hc4chk, hwrap⟩ := appCHelpers_specs (O := O) (w := w)
    L.hhelpersMod L.hgraphMod L.harrayMod L.hmsvaMod L.hmsvaLeafMod L.hidxInit L.hidxInsert
    hO_det hO_msva (hO_call "msvaCase2Wrap" (by simp [corC1MultiNonDictNames]))
    (hO_call "msvaCase2Call" (by simp [corC1MultiNonDictNames])) d
  have hdeg := (sec10BaseMod_meetsPriv (w := w) L.hsec10Mod L.hgraphMod L.harrayMod).1
  have hno_deg := (sec10BaseMod_noOracle L.hsec10Mod L.hgraphMod L.harrayMod hO_sec10).1
  have hno_init := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "appCInitRange") (by decide)
  have hno_wo := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "writeOutput") (by decide)
  have hno_log2 := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "log2Word") (by decide)
  have hno_c2chk := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "lemmaC2Check") (by decide)
  have hno_c4chk := appCHelpers_noOracle L.hhelpersMod L.hgraphMod L.hidxInit L.hidxInsert hO_det
    (name := "lemmaC4Check") (by decide)
  have hp_open : L.p.procs[L.idx "appCOpenDict"]? = some (appCOpenDictProg L.cProg
      (appCArenaSlopeN L.cfg.toExtendToCfg L.vCfg) (appCArenaSlopeM L.cfg.toExtendToCfg L.vCfg)
      (appCArenaConst L.cfg.toExtendToCfg L.vCfg) (appCDictCapConst L.cfg.toExtendToCfg L.vCfg)
      L.dp.kMin (L.idx "log2Word") L.dp.fInit) := by
    rw [← L.hrdictInit]
    exact L.hopenMod.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
  have hopen := appCOpenDictProg_omeets (extCfg := L.cfg.toExtendToCfg) (vCfg := L.vCfg)
    (cProg := L.cProg) (dp := L.dp) (isPriv := isPriv) (w := w)
    (hO_call "appCOpenDict" (by simp [corC1MultiNonDictNames])) hp_open hlog2 hno_log2
  have heuler : ∀ K, OMeetsP O w L.p (L.idx "multiEulerColor")
      ((multiEulerAppCTopOSpec L.cfg.toExtendToCfg K w).withCost fun x _ =>
        eulerAppCWhpConst L.cfg.toExtendToCfg d *
          (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    multiEulerColorMod_appC_omeetsP L.heulerMod L.hsec10Mod L.hgraphMod L.harrayMod
      (hO_call "multiEulerColor" (by simp [corC1MultiNonDictNames])) hO_sec10
      (C.hMultiExtendTo w K isPriv h4096).toMultiEulerExtendTo d
  have hc2 : ∀ K, OMeetsP O w L.p (L.idx "multiLemmaC2")
      ((multiLemmaC2OSpec L.cfg K w).withCost fun x _ =>
        multiLemmaC2ProgBudget L.cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    multiLemmaC2Prog_omeetsP (hO_call "multiLemmaC2" (by simp [corC1MultiNonDictNames]))
      (L.hstageMod.get (n := "multiLemmaC2") (by simp [appCMultiStageMod]; rfl))
      hc2chk hno_c2chk (C.hMultiExtendTo w K isPriv h4096) d
  have hc4 : ∀ K, OMeetsP O w L.p (L.idx "multiLemmaC4")
      ((multiLemmaC4OSpec L.vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget L.vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := fun K =>
    multiLemmaC4Prog_omeetsP (hO_call "multiLemmaC4" (by simp [corC1MultiNonDictNames]))
      (L.hstageMod.get (n := "multiLemmaC4") (by simp [appCMultiStageMod]; rfl))
      hc4chk hno_c4chk (C.hMultiVizingBatch w K isPriv h4096) d hwrap
  exact corC1MultiMainProg_omeetsP hO0 hp0 hinitR hno_init hopen hdeg hno_deg hwo hno_wo d
    heuler hc2 hc4 (fun K => C.hMultiVizingBatch w K isPriv h4096)

/-- **Corollary C.1, part 2 (`SmallDegreeMultigraphEdgeColoringStatement`)** from the callee
interfaces (`Vizing/ExtendProg/`, `Vizing/BatchProg/`, `Vizing/Dict/`, `Vizing/DictWrap/`).

Departure from the paper: When `n ≤ Δ`, the entry procedure `corC1MultiMainProg` bypasses
Stage 2 and colors the at most `⌈m / Δ⌉` edges left by Stage 1 directly via `multiVizingBatchP` in
`O(m)` steps (since the multigraph cost `O(λ₀ (Δ + n))` in Case 1 of Lemma C.4 exceeds
`O(m log Δ)` when `Δ ≫ n`). The statement `SmallDegreeMultigraphEdgeColoringStatement` also assumes
every vertex is incident to at least one edge (`n ≤ 2 m`). See `corrections/paper.md`, "Lemma C.4,
Case 1 in multigraphs" and "Corollary C.1, isolated vertices". -/
theorem corollary_C_1_2_of_callees (C : CorC1MultiCallees) :
    SmallDegreeMultigraphEdgeColoringStatement := by
  let L := C.layout
  have hGuarded : L.p.IsGuarded := corC1Multi_isGuarded C.guarded
  have hNoClear : ∀ g, L.p.Reaches 0 g → g ≠ L.dp.fClear :=
    corC1Multi_noClear L C.dict.hNoClear_init C.hNoClear_ext C.hNoClear_vbatch
  obtain ⟨A, B_d, C_d, hderec⟩ := derec_linear_explicit L.p hGuarded
  refine ⟨L.cProg + 1, WordRAM.Derec.compileHost L.p,
    WordRAM.Derec.compileHost_isNonRecursive L.p, fun d => ?_⟩
  let C_alg := corC1MultiTimeConst L.cfg L.vCfg d
  let C_cap := 16 + appCDictCapConst L.cfg.toExtendToCfg L.vCfg + L.dp.kMin
  let C_dict := 8 * d * (Nat.log 2 (DictWrap.corC1Thresh C.dict.C_fail) + 2) + 28
  let K_pre := (C_alg + 2) + C.dict.K_att * (8 * (C_alg + 2) + C_dict * C_cap)
  let K_tot := A * K_pre + 5 * B_d + C_d
  refine ⟨K_tot, fun n es hloop hnoiso => ?_⟩
  let x : AppCMultiInput := ⟨n, es, hloop, hnoiso⟩
  let m := es.length
  let w := linearWordSize L.cProg x.enc
  let isPriv := appCIsPriv L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m
  let K_sess := appCEffDictCap L.cfg.toExtendToCfg L.vCfg L.dp.kMin m
  have hwb := appCLinearWordC_bounds L.cfg.toExtendToCfg L.vCfg L.dp.kMin L.hcProg_space n es
  have h4096 : 4096 < 2 ^ w := hwb.2.2.2.2.2
  have hvalid : CorC1MultiValid L.cfg L.vCfg L.cProg L.dp isPriv w x DS9.DictState.empty :=
    ⟨rfl, C.dict.hdpKMin, C.dict.hmem, C.dict.hcb, C.dict.hkb, rfl, hwb.1, hwb.2.2.1, hwb.2.2.2.1, hwb.2.2.2.2.1, h4096,
      appCIsPriv_alg L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m,
      fun hm => appCIsPriv_dict L.cfg.toExtendToCfg L.vCfg L.dp.kMin hm⟩
  have hPrivCap : DictWrap.PrivCapLe isPriv DictWrap.rdictMemSize K_sess :=
    appCIsPriv_privCapLe L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m
  have hhash0 : L.dp.isHash 0 = false := by
    rw [← L.hidx0]; exact L.hNotHash "corC1MultiMain" (by simp [corC1MultiNonDictNames])
  have hlen_x : x.enc.length < 2 ^ w := length_lt_two_pow_linearWordSize L.cProg x.enc
  have hwords_x : ∀ v ∈ x.enc, v < 2 ^ w := fun _ hv => lt_two_pow_linearWordSize_of_mem L.cProg hv
  have hpriv_in : ∀ a < x.enc.length, isPriv a = false := fun a ha => by
    have hlen : x.enc.length = 2 + 2 * m := encodeGraph_length_eq' es
    exact appCIsPriv_alg L.cfg.toExtendToCfg L.vCfg L.dp.kMin n m a (by unfold appCAlgSpace; omega)
  have hnK : n ≤ 2 * K_sess :=
    n_le_two_mul_appCEffDictCap L.cfg.toExtendToCfg L.vCfg L.dp.kMin (appCMulti_n_le_two_mul_m x)
  have hmain := corC1Multi_main_omeetsP C w isPriv h4096 d
  have hcomb := DictWrap.rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1
    (C.dict.R w h4096) (C.dict.H56 w h4096) C.dict.hmem C.dict.hcb C.dict.hkb
    (by rw [C.dict.hC_fail w h4096]; exact C.dict.hKmin)
    hPrivCap hhash0 hNoClear hmain hvalid rfl hlen_x hwords_x hpriv_in (fun _ _ h => h) hnK d
  rw [corC1_add_halves_prob n d] at hcomb
  set M := es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1
  have hM_ge : 1 ≤ M := by omega
  have hcomb_pre : 1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ ≤
      coins {ω | ∃ y k, RunsTo w L.p x.enc ω y k ∧ x.IsValidColoring y ∧ k ≤ K_pre * M} := by
    refine le_trans hcomb (measure_mono ?_)
    rintro ω ⟨out, k, hrun, hcol, hk⟩
    refine ⟨out, k, hrun, hcol, ?_⟩
    rw [C.dict.hC_fail w h4096] at hk
    have hK_le : K_sess ≤ C_cap * M := by
      have hmM : m ≤ M := by
        have := Nat.le_mul_of_pos_right es.length (by omega : 0 < Nat.log 2 (multiMaxDegree es) + 1)
        dsimp only [M, m]; omega
      exact le_trans (appCEffDictCap_le_mul L.cfg.toExtendToCfg L.vCfg L.dp.kMin m)
        (Nat.mul_le_mul_left C_cap hmM)
    exact le_trans hk (corC1_pre_cost_le (C.dict.hK_att w h4096) hM_ge hK_le)
  have hderec_x := hderec L.cProg L.hcProg_derec x.enc
    (fun out k => x.IsValidColoring out ∧ k ≤ K_pre * M)
  refine le_trans hcomb_pre (le_trans hderec_x (measure_mono ?_))
  rintro ω ⟨y, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩
  refine ⟨y, cost, hrun, hcol, ?_⟩
  have hylen : y.length = m := by obtain ⟨χ, _, rfl⟩ := hcol; simp [x, m]
  have hxlen : x.enc.length = 2 + 2 * m := encodeGraph_length_eq' es
  have hmM : m ≤ M := by
    have := Nat.le_mul_of_pos_right es.length (by omega : 0 < Nat.log 2 (multiMaxDegree es) + 1)
    dsimp only [M, m]; omega
  have hxy_le : x.enc.length + y.length ≤ 5 * M := by omega
  have h1 : A * k ≤ A * (K_pre * M) := Nat.mul_le_mul_left A hk
  have h2 : B_d * (x.enc.length + y.length) ≤ B_d * (5 * M) := Nat.mul_le_mul_left B_d hxy_le
  have h3 : C_d ≤ C_d * M := Nat.le_mul_of_pos_right C_d hM_ge
  have hK_eq : K_tot * M = A * (K_pre * M) + B_d * (5 * M) + C_d * M := by dsimp only [K_tot]; ring
  omega

/-! ### 7. Non-vacuity: layouts, guardedness, non-circular `cProg`, and preconditions are satisfiable -/

/-- Trivial callee module (each procedure returns `0`) for verifying concrete name distinctness and
top-down call order. -/
def appCStubCalleeMod (extName vizingBatchName rdictInitName : String) : Module String := ⟨[
  (extName, fun _ => .ret (.const 0)),
  (vizingBatchName, fun _ => .ret (.const 0)),
  (rdictInitName, fun _ => .ret (.const 0))
]⟩

/-- Sample minimal configs for non-vacuity checks. -/
def sampleExtGenCfg : ExtendToGenCfg :=
  { scratchSlope := 1, scratchConst := 1, vertArrays := 1, dictCapConst := 1,
    D_dec := 2, hD := by omega, constCuf := 1, constUf := 1, hcu := by omega,
    wordN := 1, wordM := 1, wordConst := 1 }

def sampleMultiExtGenCfg : MultiExtendToGenCfg :=
  { scratchSlope := 1, scratchConst := 1, vertArrays := 1, dictCapConst := 1,
    cufDenom := 2, hcuf := by omega, D_dec := 2, hD := by omega,
    constCuf := 1, constUf := 1, hcu := by omega,
    wordN := 1, wordM := 1, wordConst := 1 }

def sampleVCfg : VizingBatchExtendCfg :=
  { scratchSlope := 1, scratchConst := 1, vertArrays := 1, dictCapConst := 1,
    C_init := 1, hC_init := by omega, C_edge := 1, hC_edge := by omega,
    wordN := 1, wordM := 1, wordConst := 1 }

/-- Front block of concrete modules for simple-graph Corollary C.1 (parameterized by `cProg`). -/
def corC1SimpleFrontMods (cProg : ℕ) : List (Module String) :=
  [ appCSimpleEntryMod 1,
    eulerColorMod "extendTo",
    appCOpenDictMod cProg sampleExtGenCfg.toExtendToCfg sampleVCfg 2 "rdictInit",
    appCSimpleStageMod 1 "extendTo" "vizingBatch",
    appCStubCalleeMod "extendTo" "vizingBatch" "rdictInit",
    appCHelpersMod,
    appCIdxSetLeafMod ]

/-- Front block of concrete modules for multigraph Corollary C.1 (parameterized by `cProg`). -/
def corC1MultiFrontMods (cProg : ℕ) : List (Module String) :=
  [ appCMultiEntryMod 1 1 "multiVizingBatch",
    multiEulerColorMod "multiExtendTo",
    appCOpenDictMod cProg sampleMultiExtGenCfg.toExtendToCfg sampleVCfg 2 "rdictInit",
    appCMultiStageMod 1 "multiExtendTo" "multiVizingBatch",
    appCStubCalleeMod "multiExtendTo" "multiVizingBatch" "rdictInit",
    appCHelpersMod,
    appCIdxSetLeafMod ]

/-- Middle block (`sec10BaseMod`, `graphMod`, `arrayMod`). -/
def appCSec10BlockMods : List (Module String) :=
  [ sec10BaseMod, graphMod, arrayMod ]

/-- Tail block (`msvaMod`, `msvaLeafMod`). -/
def appCMSVABlockMods : List (Module String) :=
  [ MSVAProg.msvaMod, MSVAProg.msvaLeafMod ]

/-- Concrete top-down module list for simple-graph Corollary C.1 (with trivial leaf callees). -/
def corC1SimpleConcreteMods (cProg : ℕ) : List (Module String) :=
  corC1SimpleFrontMods cProg ++ appCSec10BlockMods ++ appCMSVABlockMods

/-- Concrete top-down module list for multigraph Corollary C.1 (with trivial leaf callees). -/
def corC1MultiConcreteMods (cProg : ℕ) : List (Module String) :=
  corC1MultiFrontMods cProg ++ appCSec10BlockMods ++ appCMSVABlockMods

/-- Fast 3-block index lookup function (at most 51 `idxOf` steps on any name). -/
def appCFastIdx (b1 b2 b3 : List (Module String)) (s : String) : ℕ :=
  let n1 := linkNames b1
  let n2 := linkNames b2
  if (s.toList.take 4 == ['m', 's', 'v', 'a'] &&
        !(s.toList.take 9 == ['m', 's', 'v', 'a', 'C', 'a', 's', 'e', '2'])) ||
      s == "idxSetGet" || s == "idxSetDelete" || s == "nextPow2Mask" || s == "bitLength" then
    n1.length + n2.length + (linkNames b3).idxOf s
  else
    let i1 := n1.idxOf s
    if i1 < n1.length then i1
    else n1.length + n2.idxOf s

/-- Program built from 3 blocks using `appCFastIdx`. -/
def appCFastProg (b1 b2 b3 : List (Module String)) : Program :=
  ⟨(linkProcs (b1 ++ b2 ++ b3)).map fun q => q.2 (appCFastIdx b1 b2 b3)⟩

private theorem appCFastProg_placed {b1 b2 b3 : List (Module String)}
    (h1 : (linkNames b1).zipIdx.all (fun q => appCFastIdx b1 b2 b3 q.1 == q.2) = true)
    (h2 : (linkNames b2).zipIdx.all
      (fun q => appCFastIdx b1 b2 b3 q.1 == (linkNames b1).length + q.2) = true)
    (h3 : (linkNames b3).zipIdx.all
      (fun q => appCFastIdx b1 b2 b3 q.1 == (linkNames b1).length + (linkNames b2).length + q.2) = true)
    {m : Module String} (hm : m ∈ b1 ++ b2 ++ b3) :
    m.Placed (appCFastProg b1 b2 b3) (appCFastIdx b1 b2 b3) := by
  set ps1 := linkProcs b1
  set ps2 := linkProcs b2
  set ps3 := linkProcs b3
  set idx := appCFastIdx b1 b2 b3
  have hlen1 : (linkNames b1).length = ps1.length := by simp [linkNames, ps1]
  have hlen2 : (linkNames b2).length = ps2.length := by simp [linkNames, ps2]
  have hlen3 : (linkNames b3).length = ps3.length := by simp [linkNames, ps3]
  have hall_idx : ∀ j (hj : j < (ps1 ++ ps2 ++ ps3).length),
      idx (ps1 ++ ps2 ++ ps3)[j].1 = j := by
    intro j hj
    by_cases hj1 : j < ps1.length
    · have hj1' : j < (linkNames b1).length := hlen1 ▸ hj1
      have hmem : ((linkNames b1)[j], j) ∈ (linkNames b1).zipIdx := by
        rw [List.mem_iff_getElem]
        exact ⟨j, by simpa using hj1', by simp⟩
      have heq := beq_iff_eq.mp (List.all_eq_true.mp h1 _ hmem)
      have hget : (ps1 ++ ps2 ++ ps3)[j] = ps1[j] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hj1]
      rw [hget]
      simpa [linkNames, ps1] using heq
    · by_cases hj2 : j < ps1.length + ps2.length
      · set k := j - ps1.length
        have hk : k < ps2.length := by omega
        have hk' : k < (linkNames b2).length := hlen2 ▸ hk
        have hmem : ((linkNames b2)[k], k) ∈ (linkNames b2).zipIdx := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simpa using hk', by simp⟩
        have heq := beq_iff_eq.mp (List.all_eq_true.mp h2 _ hmem)
        have hget : (ps1 ++ ps2 ++ ps3)[j] = ps2[k] := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
        rw [hget]
        have hidx_k : idx ps2[k].1 = (linkNames b1).length + k := by
          simpa [linkNames, ps2] using heq
        omega
      · set k := j - (ps1.length + ps2.length)
        have hk : k < ps3.length := by simp at hj; omega
        have hk' : k < (linkNames b3).length := hlen3 ▸ hk
        have hmem : ((linkNames b3)[k], k) ∈ (linkNames b3).zipIdx := by
          rw [List.mem_iff_getElem]
          exact ⟨k, by simpa using hk', by simp⟩
        have heq := beq_iff_eq.mp (List.all_eq_true.mp h3 _ hmem)
        have hget : (ps1 ++ ps2 ++ ps3)[j] = ps3[k] := by
          rw [List.getElem_append_right (by simp; omega)]
          simp [k]
        rw [hget]
        have hidx_k : idx ps3[k].1 = (linkNames b1).length + (linkNames b2).length + k := by
          simpa [linkNames, ps3] using heq
        omega
  intro nm b hnb
  have hmem : (nm, b) ∈ ps1 ++ ps2 ++ ps3 := by
    have := List.mem_flatMap.mpr ⟨m, hm, hnb⟩
    simpa [ps1, ps2, ps3, linkProcs, linkProcs_append] using this
  obtain ⟨j, hj, hjq⟩ := List.getElem_of_mem hmem
  have hidx_nm : idx nm = j := by
    have := hall_idx j hj
    rw [hjq] at this
    exact this
  rw [hidx_nm]
  dsimp only [appCFastProg]
  have hlp : linkProcs (b1 ++ b2 ++ b3) = ps1 ++ ps2 ++ ps3 := by
    simp [ps1, ps2, ps3, linkProcs_append]
  rw [hlp, List.getElem?_map, List.getElem?_eq_getElem hj, hjq]
  rfl

private theorem appCFastProg_callsAbove {b1 b2 b3 : List (Module String)}
    (h1 : (linkProcs b1).zipIdx.all
      (fun q => q.2 == 0 || q.2 == 1 || stmtCallsAbove q.2 (q.1.2 (appCFastIdx b1 b2 b3))) = true)
    (h2 : (linkProcs b2).zipIdx.all
      (fun q => stmtCallsAbove ((linkProcs b1).length + q.2) (q.1.2 (appCFastIdx b1 b2 b3))) = true)
    (h3 : (linkProcs b3).zipIdx.all
      (fun q => stmtCallsAbove ((linkProcs b1).length + (linkProcs b2).length + q.2)
        (q.1.2 (appCFastIdx b1 b2 b3))) = true) :
    ∀ f s, f ≠ 0 → f ≠ 1 → (appCFastProg b1 b2 b3).procs[f]? = some s → ∀ g, s.Calls g → f < g := by
  set ps1 := linkProcs b1
  set ps2 := linkProcs b2
  set ps3 := linkProcs b3
  set idx := appCFastIdx b1 b2 b3
  intro f s hf0 hf1 hs g hg
  have hlp : linkProcs (b1 ++ b2 ++ b3) = ps1 ++ ps2 ++ ps3 := by
    simp [ps1, ps2, ps3, linkProcs_append]
  dsimp only [appCFastProg] at hs
  rw [hlp, List.getElem?_map] at hs
  have hf : f < (ps1 ++ ps2 ++ ps3).length := by
    by_contra hge
    rw [List.getElem?_eq_none (by omega)] at hs
    simp at hs
  rw [List.getElem?_eq_getElem hf] at hs
  have hseq : s = (ps1 ++ ps2 ++ ps3)[f].2 idx := (Option.some.inj hs).symm
  subst hseq
  by_cases hf_1 : f < ps1.length
  · have hget : (ps1 ++ ps2 ++ ps3)[f] = ps1[f] := by
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hf_1]
    rw [hget] at hg
    have hmem : (ps1[f], f) ∈ ps1.zipIdx := by
      rw [List.mem_iff_getElem]; exact ⟨f, by simpa using hf_1, by simp⟩
    have hq := List.all_eq_true.mp h1 _ hmem
    simp only [Bool.or_eq_true, beq_iff_eq] at hq
    rcases hq with (h0 | h1') | habove
    · exact absurd h0 hf0
    · exact absurd h1' hf1
    · exact stmtCallsAbove_sound habove g hg
  · by_cases hf_2 : f < ps1.length + ps2.length
    · set k := f - ps1.length
      have hk : k < ps2.length := by omega
      have hget : (ps1 ++ ps2 ++ ps3)[f] = ps2[k] := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
      rw [hget] at hg
      have hmem : (ps2[k], k) ∈ ps2.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, by simp⟩
      have habove := List.all_eq_true.mp h2 _ hmem
      have hlt := stmtCallsAbove_sound habove g hg
      omega
    · set k := f - (ps1.length + ps2.length)
      have hk : k < ps3.length := by simp at hf; omega
      have hget : (ps1 ++ ps2 ++ ps3)[f] = ps3[k] := by
        rw [List.getElem_append_right (by simp; omega)]; simp [k]
      rw [hget] at hg
      have hmem : (ps3[k], k) ∈ ps3.zipIdx := by
        rw [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, by simp⟩
      have habove := List.all_eq_true.mp h3 _ hmem
      have hlt := stmtCallsAbove_sound habove g hg
      omega

/-- `derecMinC` depends only on procedure count, `procLen`, and `stmtRegBound` — never on
`.const` literal values. -/
private theorem derecMinC_eq_of_map_eq {Q₁ Q₂ : Program}
    (hlen : Q₁.procs.length = Q₂.procs.length)
    (hplen : Q₁.procs.map WordRAM.Derec.procLen = Q₂.procs.map WordRAM.Derec.procLen)
    (hrb : Q₁.procs.map WordRAM.Derec.stmtRegBound = Q₂.procs.map WordRAM.Derec.stmtRegBound) :
    derecMinC Q₁ = derecMinC Q₂ := by
  have hcp : (WordRAM.Derec.compileProg Q₁).length = (WordRAM.Derec.compileProg Q₂).length := by
    simp only [WordRAM.Derec.compileProg, WordRAM.Derec.compileProcsAux_length, hplen]
  have hprb : WordRAM.Derec.progRegBound Q₁ = WordRAM.Derec.progRegBound Q₂ := by
    simp only [WordRAM.Derec.progRegBound]
    have hfold : ∀ (l : List Stmt),
        l.foldr (fun s acc => max (WordRAM.Derec.stmtRegBound s) acc) 0 =
        (l.map WordRAM.Derec.stmtRegBound).foldr max 0 := by
      intro l; induction l <;> simp [*]
    rw [hfold, hfold, hrb]
  simp only [derecMinC, hcp, hprb, hlen]

private theorem linkNames_corC1SimpleFrontMods (cProg : ℕ) :
    linkNames (corC1SimpleFrontMods cProg) = linkNames (corC1SimpleFrontMods 0) := by
  simp [corC1SimpleFrontMods, linkNames, appCOpenDictMod]

private theorem linkNames_corC1MultiFrontMods (cProg : ℕ) :
    linkNames (corC1MultiFrontMods cProg) = linkNames (corC1MultiFrontMods 0) := by
  simp [corC1MultiFrontMods, linkNames, appCOpenDictMod]

private theorem appCFastIdx_corC1Simple_eq (cProg : ℕ) :
    appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods =
      appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods := by
  funext s; simp only [appCFastIdx, linkNames_corC1SimpleFrontMods]

private theorem appCFastIdx_corC1Multi_eq (cProg : ℕ) :
    appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods =
      appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods := by
  funext s; simp only [appCFastIdx, linkNames_corC1MultiFrontMods]

private theorem derecMinC_corC1Simple_indep (cProg : ℕ) :
    derecMinC (appCFastProg (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods) =
      derecMinC (appCFastProg (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods) := by
  have hidx := appCFastIdx_corC1Simple_eq cProg
  refine derecMinC_eq_of_map_eq ?_ ?_ ?_
  · simp only [appCFastProg, List.length_map, linkProcs_append, List.length_append]
    simp [corC1SimpleFrontMods, linkProcs, appCOpenDictMod]
  · simp only [appCFastProg, List.map_map, linkProcs_append, List.map_append, hidx]
    congr 1
  · simp only [appCFastProg, List.map_map, linkProcs_append, List.map_append, hidx]
    congr 1

private theorem derecMinC_corC1Multi_indep (cProg : ℕ) :
    derecMinC (appCFastProg (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods) =
      derecMinC (appCFastProg (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods) := by
  have hidx := appCFastIdx_corC1Multi_eq cProg
  refine derecMinC_eq_of_map_eq ?_ ?_ ?_
  · simp only [appCFastProg, List.length_map, linkProcs_append, List.length_append]
    simp [corC1MultiFrontMods, linkProcs, appCOpenDictMod]
  · simp only [appCFastProg, List.map_map, linkProcs_append, List.map_append, hidx]
    congr 1
  · simp only [appCFastProg, List.map_map, linkProcs_append, List.map_append, hidx]
    congr 1

theorem corC1SimpleConcreteMods_nodup (cProg : ℕ) :
    (linkNames (corC1SimpleConcreteMods cProg)).Nodup := by
  have hEq : linkNames (corC1SimpleConcreteMods cProg) =
      linkNames (corC1SimpleConcreteMods 0) := by
    unfold corC1SimpleConcreteMods
    simp only [linkNames, linkProcs_append, List.map_append]
    congr 1
  rw [hEq]
  exact nodup_of_check (by decide)

theorem corC1MultiConcreteMods_nodup (cProg : ℕ) :
    (linkNames (corC1MultiConcreteMods cProg)).Nodup := by
  have hEq : linkNames (corC1MultiConcreteMods cProg) =
      linkNames (corC1MultiConcreteMods 0) := by
    unfold corC1MultiConcreteMods
    simp only [linkNames, linkProcs_append, List.map_append]
    congr 1
  rw [hEq]
  exact nodup_of_check (by decide)

private theorem list_all_of_take_drop {α : Type*} (l : List α) (k : ℕ) (p : α → Bool)
    (h1 : (l.take k).all p = true) (h2 : (l.drop k).all p = true) : l.all p = true := by
  rw [← List.take_append_drop k l, List.all_append, h1, h2]; rfl

private theorem stmtCallsAbove_appCOpenDictProg (k cProg a b c d e logP initP : ℕ) :
    stmtCallsAbove k (appCOpenDictProg cProg a b c d e logP initP) =
      stmtCallsAbove k (appCOpenDictProg 0 a b c d e logP initP) := by
  simp [appCOpenDictProg, stmtCallsAbove]

private theorem corC1Simple_hc1_zero :
    (linkProcs (corC1SimpleFrontMods 0)).zipIdx.all
      (fun q => q.2 == 0 || q.2 == 1 ||
        stmtCallsAbove q.2 (q.1.2 (appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Simple_hc1 (cProg : ℕ) :
    (linkProcs (corC1SimpleFrontMods cProg)).zipIdx.all
      (fun q => q.2 == 0 || q.2 == 1 ||
        stmtCallsAbove q.2 (q.1.2 (appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods))) = true := by
  have hidx := appCFastIdx_corC1Simple_eq cProg
  have h0 := corC1Simple_hc1_zero
  simp only [hidx]
  simp only [corC1SimpleFrontMods, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    appCSimpleEntryMod, eulerColorMod, appCOpenDictMod, appCSimpleStageMod, appCStubCalleeMod,
    appCHelpersMod, appCIdxSetLeafMod, List.cons_append, List.nil_append, List.zipIdx_cons,
    List.zipIdx_nil, List.all_cons, List.all_nil, stmtCallsAbove_appCOpenDictProg] at h0 ⊢
  exact h0

private theorem corC1Simple_hc2 :
    (linkProcs appCSec10BlockMods).zipIdx.all
      (fun q => stmtCallsAbove ((linkProcs (corC1SimpleFrontMods 0)).length + q.2)
        (q.1.2 (appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Simple_hc3_lo :
    (((linkProcs appCMSVABlockMods).zipIdx).take 25).all
      (fun q => stmtCallsAbove ((linkProcs (corC1SimpleFrontMods 0)).length + (linkProcs appCSec10BlockMods).length + q.2)
        (q.1.2 (appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Simple_hc3_hi :
    (((linkProcs appCMSVABlockMods).zipIdx).drop 25).all
      (fun q => stmtCallsAbove ((linkProcs (corC1SimpleFrontMods 0)).length + (linkProcs appCSec10BlockMods).length + q.2)
        (q.1.2 (appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Multi_hc1_zero :
    (linkProcs (corC1MultiFrontMods 0)).zipIdx.all
      (fun q => q.2 == 0 || q.2 == 1 ||
        stmtCallsAbove q.2 (q.1.2 (appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Multi_hc1 (cProg : ℕ) :
    (linkProcs (corC1MultiFrontMods cProg)).zipIdx.all
      (fun q => q.2 == 0 || q.2 == 1 ||
        stmtCallsAbove q.2 (q.1.2 (appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods))) = true := by
  have hidx := appCFastIdx_corC1Multi_eq cProg
  have h0 := corC1Multi_hc1_zero
  simp only [hidx]
  simp only [corC1MultiFrontMods, linkProcs, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    appCMultiEntryMod, multiEulerColorMod, appCOpenDictMod, appCMultiStageMod, appCStubCalleeMod,
    appCHelpersMod, appCIdxSetLeafMod, List.cons_append, List.nil_append, List.zipIdx_cons,
    List.zipIdx_nil, List.all_cons, List.all_nil, stmtCallsAbove_appCOpenDictProg] at h0 ⊢
  exact h0

private theorem corC1Multi_hc2 :
    (linkProcs appCSec10BlockMods).zipIdx.all
      (fun q => stmtCallsAbove ((linkProcs (corC1MultiFrontMods 0)).length + q.2)
        (q.1.2 (appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Multi_hc3_lo :
    (((linkProcs appCMSVABlockMods).zipIdx).take 25).all
      (fun q => stmtCallsAbove ((linkProcs (corC1MultiFrontMods 0)).length + (linkProcs appCSec10BlockMods).length + q.2)
        (q.1.2 (appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Multi_hc3_hi :
    (((linkProcs appCMSVABlockMods).zipIdx).drop 25).all
      (fun q => stmtCallsAbove ((linkProcs (corC1MultiFrontMods 0)).length + (linkProcs appCSec10BlockMods).length + q.2)
        (q.1.2 (appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods))) = true := by
  decide

private theorem corC1Simple_hi1 :
    (linkNames (corC1SimpleFrontMods 0)).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 == q.2) = true := by
  decide

private theorem corC1Simple_hi2 :
    (linkNames appCSec10BlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1SimpleFrontMods 0)).length + q.2) = true := by
  decide

private theorem corC1Simple_hi3 :
    (linkNames appCMSVABlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1SimpleFrontMods 0)).length + (linkNames appCSec10BlockMods).length + q.2) = true := by
  decide

private theorem corC1Multi_hi1 :
    (linkNames (corC1MultiFrontMods 0)).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 == q.2) = true := by
  decide

private theorem corC1Multi_hi2 :
    (linkNames appCSec10BlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1MultiFrontMods 0)).length + q.2) = true := by
  decide

private theorem corC1Multi_hi3 :
    (linkNames appCMSVABlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1MultiFrontMods 0)).length + (linkNames appCSec10BlockMods).length + q.2) = true := by
  decide

private theorem msvaAllNames_subset_block3 :
    MSVAProg.msvaAllNames.all (fun nm => (linkNames appCMSVABlockMods).contains nm) = true := by
  decide

private def sampleDp : DS9.RDictProcs :=
  { fInit := 7, fLookup := 1000, fInsert := 1001, fDelete := 1002, fClear := 1003,
    kMin := 2, memSize := DictWrap.rdictMemSize }

private theorem corC1Simple_notHash_head :
    (["corC1SimpleMain", "appCOpenDict", "eulerColor", "lemmaC2", "lemmaC4",
      "msvaCase2Wrap", "msvaCase2Call"] ++ appCHelperDetNames ++ sec10DetNames).all
      (fun nm => !sampleDp.isHash (appCFastIdx (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods nm)) = true := by
  decide

private theorem corC1Multi_notHash_head :
    (["corC1MultiMain", "appCOpenDict", "multiEulerColor", "multiLemmaC2", "multiLemmaC4",
      "msvaCase2Wrap", "msvaCase2Call"] ++ appCHelperDetNames ++ sec10DetNames).all
      (fun nm => !sampleDp.isHash (appCFastIdx (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods nm)) = true := by
  decide

private theorem notHash_of_zipIdx {f : String → ℕ} {l3 : List String} {n12 : ℕ}
    (hi3 : l3.zipIdx.all (fun q => f q.1 == n12 + q.2) = true)
    (hlo : 7 < n12) (hhi : n12 + l3.length < 1000)
    {nm : String} (hmem : nm ∈ l3) :
    sampleDp.isHash (f nm) = false := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hmem
  have hz : (nm, k) ∈ l3.zipIdx := by
    rw [List.mem_iff_getElem]; exact ⟨k, by simpa using hk, by simp [hget]⟩
  have hidx_k : f nm = n12 + k := beq_iff_eq.mp (List.all_eq_true.mp hi3 _ hz)
  have hlt1 : 7 < f nm := by rw [hidx_k]; omega
  have hlt2 : f nm < 1000 := by rw [hidx_k]; omega
  rw [DS9.RDictProcs.isHash_eq_false_iff]
  dsimp only [sampleDp]
  omega

/-- **Non-vacuity of `CorC1SimpleLayout` and `CorC1SimpleGuarded`**: there exist
a concrete non-circular `cProg`, layout `L`, and guardedness certificate `G` for simple-graph
Corollary C.1 (so `L.p.IsGuarded` and `derec_linear_explicit L.p` apply non-vacuously). -/
theorem corC1Simple_layout_guarded_satisfiable :
    ∃ (L : CorC1SimpleLayout), CorC1SimpleGuarded L := by
  let cProg := max (appCLinearWordC sampleExtGenCfg.toExtendToCfg sampleVCfg 2)
    (derecMinC (appCFastProg (corC1SimpleFrontMods 0) appCSec10BlockMods appCMSVABlockMods))
  have hln := linkNames_corC1SimpleFrontMods cProg
  have hidx_eq := appCFastIdx_corC1Simple_eq cProg
  have hi1 : (linkNames (corC1SimpleFrontMods cProg)).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 == q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Simple_hi1
  have hi2 : (linkNames appCSec10BlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1SimpleFrontMods cProg)).length + q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Simple_hi2
  have hi3 : (linkNames appCMSVABlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1SimpleFrontMods cProg)).length + (linkNames appCSec10BlockMods).length + q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Simple_hi3
  have hplaced := fun m hm => appCFastProg_placed hi1 hi2 hi3 (m := m) hm
  have hleaf := hplaced appCIdxSetLeafMod (by simp [corC1SimpleFrontMods])
  let L : CorC1SimpleLayout :=
    { cfg := sampleExtGenCfg, vCfg := sampleVCfg, cProg := cProg, dp := sampleDp,
      p := appCFastProg (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods,
      idx := appCFastIdx (corC1SimpleFrontMods cProg) appCSec10BlockMods appCMSVABlockMods,
      extName := "extendTo", vizingBatchName := "vizingBatch", rdictInitName := "rdictInit",
      hidx0 := by rw [hidx_eq]; decide,
      hrdictInit := by rw [hidx_eq]; decide,
      hcProg_space := le_max_left _ _,
      hcProg_derec := by rw [derecMinC_corC1Simple_indep cProg]; exact le_max_right _ _,
      hentryMod := hplaced _ (by simp [corC1SimpleFrontMods, sampleExtGenCfg, ExtendToGenCfg.toExtendToCfg]),
      hopenMod := hplaced _ (by simp [corC1SimpleFrontMods, sampleDp]),
      heulerMod := hplaced _ (by simp [corC1SimpleFrontMods]),
      hstageMod := hplaced _ (by simp [corC1SimpleFrontMods, sampleVCfg]),
      hhelpersMod := hplaced _ (by simp [corC1SimpleFrontMods]),
      hsec10Mod := hplaced _ (by simp [appCSec10BlockMods]),
      hgraphMod := hplaced _ (by simp [appCSec10BlockMods]),
      harrayMod := hplaced _ (by simp [appCSec10BlockMods]),
      hmsvaMod := hplaced _ (by simp [appCMSVABlockMods]),
      hmsvaLeafMod := hplaced _ (by simp [appCMSVABlockMods]),
      hidxInit := hleaf.get (n := "idxSetInit") (by simp [appCIdxSetLeafMod]; rfl),
      hidxInsert := hleaf.get (n := "idxSetInsert") (by simp [appCIdxSetLeafMod]; rfl),
      hNotHash := fun nm hmem => by
        rw [hidx_eq]
        unfold corC1SimpleNonDictNames at hmem
        rcases List.mem_append.mp hmem with hhead | hmsva
        · have := List.all_eq_true.mp corC1Simple_notHash_head nm hhead
          simpa [Bool.not_eq_true'] using this
        · exact notHash_of_zipIdx corC1Simple_hi3 (by decide) (by decide)
            (List.contains_iff_mem.mp (List.all_eq_true.mp msvaAllNames_subset_block3 nm hmsva)) }
  refine ⟨L, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · have heul_idx : L.idx "eulerColor" = 1 := by
      dsimp only [L]; rw [hidx_eq]; decide
    have hlen_p : (linkProcs (corC1SimpleFrontMods cProg)).length =
        (linkProcs (corC1SimpleFrontMods 0)).length := by
      simp [corC1SimpleFrontMods, linkProcs, appCOpenDictMod]
    rw [heul_idx]
    exact appCFastProg_callsAbove (corC1Simple_hc1 cProg)
      (by rw [hlen_p, hidx_eq]; exact corC1Simple_hc2)
      (by rw [hlen_p, hidx_eq]; exact list_all_of_take_drop _ 25 _ corC1Simple_hc3_lo corC1Simple_hc3_hi)

/-- **Non-vacuity of `CorC1MultiLayout` and `CorC1MultiGuarded`**: there exist
a concrete non-circular `cProg`, layout `L`, and guardedness certificate `G` for multigraph
Corollary C.1 (so `L.p.IsGuarded` and `derec_linear_explicit L.p` apply non-vacuously). -/
theorem corC1Multi_layout_guarded_satisfiable :
    ∃ (L : CorC1MultiLayout), CorC1MultiGuarded L := by
  let cProg := max (appCLinearWordC sampleMultiExtGenCfg.toExtendToCfg sampleVCfg 2)
    (derecMinC (appCFastProg (corC1MultiFrontMods 0) appCSec10BlockMods appCMSVABlockMods))
  have hln := linkNames_corC1MultiFrontMods cProg
  have hidx_eq := appCFastIdx_corC1Multi_eq cProg
  have hi1 : (linkNames (corC1MultiFrontMods cProg)).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 == q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Multi_hi1
  have hi2 : (linkNames appCSec10BlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1MultiFrontMods cProg)).length + q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Multi_hi2
  have hi3 : (linkNames appCMSVABlockMods).zipIdx.all
      (fun q => appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods q.1 ==
        (linkNames (corC1MultiFrontMods cProg)).length + (linkNames appCSec10BlockMods).length + q.2) = true := by
    rw [hln, hidx_eq]; exact corC1Multi_hi3
  have hplaced := fun m hm => appCFastProg_placed hi1 hi2 hi3 (m := m) hm
  have hleaf := hplaced appCIdxSetLeafMod (by simp [corC1MultiFrontMods])
  let L : CorC1MultiLayout :=
    { cfg := sampleMultiExtGenCfg, vCfg := sampleVCfg, cProg := cProg, dp := sampleDp,
      p := appCFastProg (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods,
      idx := appCFastIdx (corC1MultiFrontMods cProg) appCSec10BlockMods appCMSVABlockMods,
      multiExtName := "multiExtendTo", multiVizingBatchName := "multiVizingBatch",
      rdictInitName := "rdictInit",
      hidx0 := by rw [hidx_eq]; decide,
      hrdictInit := by rw [hidx_eq]; decide,
      hcProg_space := le_max_left _ _,
      hcProg_derec := by rw [derecMinC_corC1Multi_indep cProg]; exact le_max_right _ _,
      hentryMod := hplaced _ (by simp [corC1MultiFrontMods, sampleMultiExtGenCfg, sampleVCfg,
        MultiExtendToGenCfg.toExtendToCfg]),
      hopenMod := hplaced _ (by simp [corC1MultiFrontMods, sampleDp]),
      heulerMod := hplaced _ (by simp [corC1MultiFrontMods]),
      hstageMod := hplaced _ (by simp [corC1MultiFrontMods, sampleVCfg]),
      hhelpersMod := hplaced _ (by simp [corC1MultiFrontMods]),
      hsec10Mod := hplaced _ (by simp [appCSec10BlockMods]),
      hgraphMod := hplaced _ (by simp [appCSec10BlockMods]),
      harrayMod := hplaced _ (by simp [appCSec10BlockMods]),
      hmsvaMod := hplaced _ (by simp [appCMSVABlockMods]),
      hmsvaLeafMod := hplaced _ (by simp [appCMSVABlockMods]),
      hidxInit := hleaf.get (n := "idxSetInit") (by simp [appCIdxSetLeafMod]; rfl),
      hidxInsert := hleaf.get (n := "idxSetInsert") (by simp [appCIdxSetLeafMod]; rfl),
      hNotHash := fun nm hmem => by
        rw [hidx_eq]
        unfold corC1MultiNonDictNames at hmem
        rcases List.mem_append.mp hmem with hhead | hmsva
        · have := List.all_eq_true.mp corC1Multi_notHash_head nm hhead
          simpa [Bool.not_eq_true'] using this
        · exact notHash_of_zipIdx corC1Multi_hi3 (by decide) (by decide)
            (List.contains_iff_mem.mp (List.all_eq_true.mp msvaAllNames_subset_block3 nm hmsva)) }
  refine ⟨L, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · dsimp only [L]; rw [hidx_eq]; decide
  · have heul_idx : L.idx "multiEulerColor" = 1 := by
      dsimp only [L]; rw [hidx_eq]; decide
    have hlen_p : (linkProcs (corC1MultiFrontMods cProg)).length =
        (linkProcs (corC1MultiFrontMods 0)).length := by
      simp [corC1MultiFrontMods, linkProcs, appCOpenDictMod]
    rw [heul_idx]
    exact appCFastProg_callsAbove (corC1Multi_hc1 cProg)
      (by rw [hlen_p, hidx_eq]; exact corC1Multi_hc2)
      (by rw [hlen_p, hidx_eq]; exact list_all_of_take_drop _ 25 _ corC1Multi_hc3_lo corC1Multi_hc3_hi)

/-- **Non-vacuity of `CorC1SimpleValid` and `CorC1MultiValid`**: at
`linearWordSize c` for any `c ≥ appCLinearWordC extCfg vCfg dp.kMin`, with `dp.kMin ≥ 2`,
`dp.memSize = rdictMemSize`, and `isPriv = appCIsPriv ...`, all space, word-size, and
private-memory preconditions hold simultaneously for every valid input graph. -/
theorem appC_valid_satisfiable (extCfg : ExtendToGenCfg) (mCfg : MultiExtendToGenCfg)
    (vCfg : VizingBatchExtendCfg) (dp : DS9.RDictProcs)
    (hKmin2 : 2 ≤ dp.kMin) (hmem : dp.memSize = DictWrap.rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none) :
    (∀ (x : AppCSimpleInput) (c : ℕ), appCLinearWordC extCfg.toExtendToCfg vCfg dp.kMin ≤ c →
      CorC1SimpleValid extCfg vCfg c dp
        (appCIsPriv extCfg.toExtendToCfg vCfg dp.kMin x.n x.es.length)
        (linearWordSize c x.enc) x DS9.DictState.empty) ∧
    (∀ (x : AppCMultiInput) (c : ℕ), appCLinearWordC mCfg.toExtendToCfg vCfg dp.kMin ≤ c →
      CorC1MultiValid mCfg vCfg c dp
        (appCIsPriv mCfg.toExtendToCfg vCfg dp.kMin x.n x.es.length)
        (linearWordSize c x.enc) x DS9.DictState.empty) := by
  constructor
  · intro x c hc
    have hb := appCLinearWordC_bounds extCfg.toExtendToCfg vCfg dp.kMin hc x.n x.es
    exact ⟨rfl, hKmin2, hmem, hcb, hkb, rfl, hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      appCIsPriv_alg extCfg.toExtendToCfg vCfg dp.kMin x.n x.es.length,
      fun hm => appCIsPriv_dict extCfg.toExtendToCfg vCfg dp.kMin hm⟩
  · intro x c hc
    have hb := appCLinearWordC_bounds mCfg.toExtendToCfg vCfg dp.kMin hc x.n x.es
    exact ⟨rfl, hKmin2, hmem, hcb, hkb, rfl, hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2,
      appCIsPriv_alg mCfg.toExtendToCfg vCfg dp.kMin x.n x.es.length,
      fun hm => appCIsPriv_dict mCfg.toExtendToCfg vCfg dp.kMin hm⟩

end Vizing.AppCProg
