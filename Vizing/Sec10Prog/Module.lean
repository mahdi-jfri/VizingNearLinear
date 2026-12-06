module

public import Vizing.Graph.Module
public import Vizing.Sec10Prog.EulerColorProg
public import Vizing.Sec10Prog.MultiEulerColorProg
public import WordRAM.Derec.Guard
public import WordRAM.Derec.Main

/-!
# Bundled WordRAM modules and linear-space non-vacuity for Section 10 (`Euler-Color`)

Bundles all deterministic Section-10 helper procedures into `sec10BaseMod : Module String`,
and wraps the guarded recursive procedures `eulerColorProg` (Lemma 10.4) and
`multiEulerColorProg` (Lemma A.10) into `eulerColorMod` and `multiEulerColorMod`.

Main exports:
- `sec10BaseMod : Module String`: all 15 deterministic Section-10 procedures ordered top-down
  (depends only on `graphMod` and `arrayMod`).
- `sec10BaseMod_noRand`, `sec10BaseMod_names_nodup`, `sec10Base_graph_array_nodup`,
  `sec10Base_graph_array_nonRecursive`: determinism, distinct names, and strict non-recursion
  for `link [sec10BaseMod, graphMod, arrayMod]`.
- `sec10BaseMod_meetsPriv`, `sec10BaseMod_noOracle`: `MeetsPriv` and `Program.NoOracle` for all
  five top-level deterministic callees (`subMaxDeg`, `subMaxMult`, `baseCaseColor`,
  `eulerPrepPart`, `eulerPostComb`) in any program placing `sec10BaseMod`, `graphMod`, and
  `arrayMod`.
- `eulerColorMod`, `multiEulerColorMod`: one-procedure guarded recursive modules parameterized
  by the callee name of `Extend-To` / multigraph `Extend-To`.
- `program_isGuarded_of_single_guarded`, `eulerColor_isGuarded`, `multiEulerColor_isGuarded`:
  `Program.IsGuarded` theorems ready for `WordRAM.derec_linear`.
- `eulerColorMod_lemma_10_4`, `multiEulerColorMod_lemma_A_10`: bundled Lemma 10.4 and
  Lemma A.10 theorems on any program placing the modules.
- `eulerLinearWordC`, `eulerColor_space_linear`, `eulerColor_pre_satisfiable`: non-vacuity and
  linear-space precondition satisfiability at `linearWordSize (eulerLinearWordC cfg) (encodeGraph n es)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### The deterministic `sec10BaseMod` module -/

/-- All 15 deterministic Section-10 helper procedures, ordered top-down (every caller precedes
all its callees). Depends only on `"eulerPartition"` and `"ppBucket"` from `graphMod` and
`"fill"` from `arrayMod`. -/
def sec10BaseMod : Module String := ⟨[
  ("eulerPrepPart", fun idx =>
    eulerPrepPartProg (idx "eulerPartition")),
  ("eulerPostComb", fun idx =>
    eulerPostCombProg (idx "combineUncolorRelabel") (idx "fill")),
  ("combineUncolorRelabel", fun idx =>
    combineUncolorRelabelProg (idx "shiftSub2") (idx "countClasses")
      (idx "pickDropRelabel") (idx "applyRemap") (idx "fill")),
  ("shiftSub2", fun _ => shiftSub2Prog),
  ("countClasses", fun _ => countClassesProg),
  ("pickDropRelabel", fun idx =>
    pickDropRelabelProg (idx "findMinClass")),
  ("findMinClass", fun _ => findMinClassProg),
  ("applyRemap", fun _ => applyRemapProg),
  ("baseCaseColor", fun idx =>
    baseCaseColorProg (idx "pickBaseColor")),
  ("pickBaseColor", fun _ => pickBaseColorProg),
  ("subMaxDeg", fun _ => subMaxDegProg),
  ("subMaxMult", fun idx =>
    subMaxMultProg (idx "ppBucket") (idx "subMaxMultScan") (idx "fill")),
  ("subMaxMultScan", fun idx =>
    subMaxMultScan (idx "subMaxMultPass1") (idx "subMaxMultPass2")),
  ("subMaxMultPass1", fun _ => subMaxMultPass1),
  ("subMaxMultPass2", fun _ => subMaxMultPass2)
]⟩

/-- Every procedure in `sec10BaseMod` is deterministic (uses no `rand`). -/
theorem sec10BaseMod_noRand : sec10BaseMod.NoRand := by
  wram_no_rand

/-- The procedure names of `sec10BaseMod` are distinct. -/
theorem sec10BaseMod_names_nodup : sec10BaseMod.names.Nodup :=
  nodup_of_check (by decide)

/-- The combined procedure names of `sec10BaseMod`, `graphMod`, and `arrayMod` are distinct. -/
theorem sec10Base_graph_array_nodup :
    (linkNames [sec10BaseMod, graphMod, arrayMod]).Nodup :=
  nodup_of_check (by decide)

/-- `link [sec10BaseMod, graphMod, arrayMod]` is strictly non-recursive
(`Program.IsNonRecursive`). -/
theorem sec10Base_graph_array_nonRecursive :
    (link [sec10BaseMod, graphMod, arrayMod]).IsNonRecursive := by
  have hall : (link [sec10BaseMod, graphMod, arrayMod]).procs.zipIdx.all
      (fun q => stmtCallsAbove q.2 q.1) = true := by decide
  intro i s hs j hj
  have hmem : (s, i) ∈ (link [sec10BaseMod, graphMod, arrayMod]).procs.zipIdx := by
    rw [List.mem_iff_getElem]
    have hi : i < (link [sec10BaseMod, graphMod, arrayMod]).procs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs
      cases hs
    refine ⟨i, by rw [List.length_zipIdx]; exact hi, ?_⟩
    rw [List.getElem_zipIdx]
    simp only [Nat.zero_add]
    rw [List.getElem?_eq_getElem hi] at hs
    exact Prod.ext (Option.some.inj hs) rfl
  exact stmtCallsAbove_sound (List.all_eq_true.mp hall (s, i) hmem) j hj

/-! ### `MeetsPriv` specifications for placed `sec10BaseMod` -/

private theorem sec10BaseMod_get {p : Program} {idx : String → ℕ}
    (hs : sec10BaseMod.Placed p idx) (name : String) (b : Body String)
    (h : (name, b) ∈ sec10BaseMod.procs) : p.procs[idx name]? = some (b idx) :=
  hs.get h

/-- Explicit-cost `MeetsPriv` specifications for all five top-level deterministic callees of
`Euler-Color` and multigraph `Euler-Color` in any program placing `sec10BaseMod`, `graphMod`,
and `arrayMod`. -/
theorem sec10BaseMod_meetsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx)
    (ha : arrayMod.Placed p idx) :
    MeetsPriv w p (idx "subMaxDeg")
      ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length) ∧
    MeetsPriv w p (idx "subMaxMult")
      ((subMaxMultSpec w).withCost fun x _ => subMaxMultCost x.2.2.length) ∧
    MeetsPriv w p (idx "baseCaseColor")
      ((baseCaseColorSpec w).withCost fun x _ => baseCaseColorCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "eulerPrepPart")
      ((eulerPrepPartSpec w).withCost fun x _ => eulerPrepPartCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "eulerPostComb")
      ((eulerPostCombSpec w).withCost fun x _ =>
        eulerPostCombCost x.1.length x.2.2.1.length (x.2.2.2.1 + x.2.2.2.2.1)
          (x.2.2.2.1 + x.2.2.2.2.1 - x.2.2.2.2.2.1)) := by
  have hfill_p : p.procs[idx "fill"]? = some fill :=
    arrayMod_get ha (by simp [arrayMod])
  have hfill := fill_meetsPriv (w := w) hfill_p
  have hgraph := graphMod_meetsPriv (w := w) hg ha
  have heulerPart := hgraph.2.2.2.2.2
  have hbucket := ppBucket_meetsPriv (w := w)
    (hg.get (n := "ppBucket") (b := fun _ => ppBucket) (by simp [graphMod]))
  have hdeg := subMaxDegProg_meetsPriv (w := w)
    (sec10BaseMod_get hs "subMaxDeg" (fun _ => subMaxDegProg) (by simp [sec10BaseMod]))
  have hmp1 := subMaxMultPass1_meetsPriv (w := w)
    (sec10BaseMod_get hs "subMaxMultPass1" (fun _ => subMaxMultPass1) (by simp [sec10BaseMod]))
  have hmp2 := subMaxMultPass2_meetsPriv (w := w)
    (sec10BaseMod_get hs "subMaxMultPass2" (fun _ => subMaxMultPass2) (by simp [sec10BaseMod]))
  have hmscan := subMaxMultScan_meetsPriv
    (sec10BaseMod_get hs "subMaxMultScan"
      (fun idx => subMaxMultScan (idx "subMaxMultPass1") (idx "subMaxMultPass2"))
      (by simp [sec10BaseMod]))
    hmp1 hmp2
  have hmult := subMaxMultProg_meetsPriv
    (sec10BaseMod_get hs "subMaxMult"
      (fun idx => subMaxMultProg (idx "ppBucket") (idx "subMaxMultScan") (idx "fill"))
      (by simp [sec10BaseMod]))
    hbucket hmscan hfill
  have hpick := pickBaseColorProg_meetsPriv (w := w)
    (sec10BaseMod_get hs "pickBaseColor" (fun _ => pickBaseColorProg) (by simp [sec10BaseMod]))
  have hbase := baseCaseColorProg_meetsPriv
    (sec10BaseMod_get hs "baseCaseColor"
      (fun idx => baseCaseColorProg (idx "pickBaseColor")) (by simp [sec10BaseMod]))
    hpick
  have hshift := shiftSub2Prog_meetsPriv (w := w)
    (sec10BaseMod_get hs "shiftSub2" (fun _ => shiftSub2Prog) (by simp [sec10BaseMod]))
  have hcount := countClassesProg_meetsPriv (w := w)
    (sec10BaseMod_get hs "countClasses" (fun _ => countClassesProg) (by simp [sec10BaseMod]))
  have hfindMin := findMinClassProg_meetsPriv (w := w)
    (sec10BaseMod_get hs "findMinClass" (fun _ => findMinClassProg) (by simp [sec10BaseMod]))
  have hpickDrop := pickDropRelabelProg_meetsPriv
    (sec10BaseMod_get hs "pickDropRelabel"
      (fun idx => pickDropRelabelProg (idx "findMinClass")) (by simp [sec10BaseMod]))
    hfindMin
  have happly := applyRemapProg_meetsPriv (w := w)
    (sec10BaseMod_get hs "applyRemap" (fun _ => applyRemapProg) (by simp [sec10BaseMod]))
  have hcomb := combineUncolorRelabelProg_meetsPriv
    (sec10BaseMod_get hs "combineUncolorRelabel"
      (fun idx => combineUncolorRelabelProg (idx "shiftSub2") (idx "countClasses")
        (idx "pickDropRelabel") (idx "applyRemap") (idx "fill"))
      (by simp [sec10BaseMod]))
    hshift hcount hpickDrop happly hfill
  have hprep := eulerPrepPartProg_meetsPriv
    (sec10BaseMod_get hs "eulerPrepPart"
      (fun idx => eulerPrepPartProg (idx "eulerPartition")) (by simp [sec10BaseMod]))
    heulerPart
  have hpost := eulerPostCombProg_meetsPriv
    (sec10BaseMod_get hs "eulerPostComb"
      (fun idx => eulerPostCombProg (idx "combineUncolorRelabel") (idx "fill"))
      (by simp [sec10BaseMod]))
    hcomb hfill
  exact ⟨hdeg, hmult, hbase, hprep, hpost⟩

/-! ### `Program.NoOracle` for deterministic callees in `sec10BaseMod` -/

/-- All procedure names reachable from `sec10BaseMod` (its own names, `graphMod`, and `"fill"`). -/
def sec10DetNames : List String :=
  sec10BaseMod.names ++ graphMod.names ++ ["fill"]

private theorem sec10_noOracle_of_closed {σ : Type} {O : Oracle σ} {p : Program} {S : ℕ → Prop}
    (hcall : ∀ f, S f → O.call f = none)
    (hclosed : ∀ f, S f → ∀ body, p.procs[f]? = some body → ∀ g, body.DirectCalls g → S g)
    {f : ℕ} (hf : S f) : p.NoOracle O f := by
  intro g hfg
  have hSg : S g := by
    induction hfg with
    | refl => exact hf
    | step _ hproc hdc ih => exact hclosed _ ih _ hproc _ hdc
  exact hcall g hSg

/-- If an oracle `O` does not intercept any procedure in `sec10DetNames` (for example, `O =
Oracle.none`, or a DS9 oracle that intercepts only DS9 procedure indices), then every
deterministic callee of `Euler-Color` and multigraph `Euler-Color` satisfies `Program.NoOracle O`. -/
theorem sec10BaseMod_noOracle {σ : Type} {O : Oracle σ} {p : Program} {idx : String → ℕ}
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hO : ∀ name ∈ sec10DetNames, O.call (idx name) = none) :
    p.NoOracle O (idx "subMaxDeg") ∧
    p.NoOracle O (idx "subMaxMult") ∧
    p.NoOracle O (idx "baseCaseColor") ∧
    p.NoOracle O (idx "eulerPrepPart") ∧
    p.NoOracle O (idx "eulerPostComb") := by
  let S : ℕ → Prop := fun f => ∃ name ∈ sec10DetNames, idx name = f
  have hcall : ∀ f, S f → O.call f = none := by
    rintro f ⟨name, hmem, rfl⟩
    exact hO name hmem
  have hmemS : ∀ name, name ∈ sec10DetNames → S (idx name) := fun name h => ⟨name, h, rfl⟩
  have hclosed : ∀ f, S f → ∀ body, p.procs[f]? = some body → ∀ g, body.DirectCalls g → S g := by
    rintro f ⟨name, hmem, rfl⟩ body hproc g hdc
    have hbody_eq : ∀ b : Body String, p.procs[idx name]? = some (b idx) → body = b idx := by
      intro b hb
      rw [hb] at hproc
      exact (Option.some.inj hproc).symm
    simp only [sec10DetNames, sec10BaseMod, graphMod, Module.names, List.map_cons, List.map_nil,
      List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · -- eulerPrepPart
      have hb := hbody_eq _ (hs.get (n := "eulerPrepPart") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [eulerPrepPartProg, Stmt.DirectCalls, false_or, or_false] at hdc
      subst hdc; exact hmemS "eulerPartition" (by decide)
    · -- eulerPostComb
      have hb := hbody_eq _ (hs.get (n := "eulerPostComb") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [eulerPostCombProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "combineUncolorRelabel" (by decide)
      · exact hmemS "fill" (by decide)
    · -- combineUncolorRelabel
      have hb := hbody_eq _ (hs.get (n := "combineUncolorRelabel") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [combineUncolorRelabelProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl | rfl | rfl
      · exact hmemS "shiftSub2" (by decide)
      · exact hmemS "countClasses" (by decide)
      · exact hmemS "pickDropRelabel" (by decide)
      · exact hmemS "applyRemap" (by decide)
      · exact hmemS "fill" (by decide)
    · -- shiftSub2
      have hb := hbody_eq _ (hs.get (n := "shiftSub2") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [shiftSub2Prog, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- countClasses
      have hb := hbody_eq _ (hs.get (n := "countClasses") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [countClassesProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- pickDropRelabel
      have hb := hbody_eq _ (hs.get (n := "pickDropRelabel") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [pickDropRelabelProg, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      subst hdc; exact hmemS "findMinClass" (by decide)
    · -- findMinClass
      have hb := hbody_eq _ (hs.get (n := "findMinClass") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [findMinClassProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- applyRemap
      have hb := hbody_eq _ (hs.get (n := "applyRemap") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [applyRemapProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- baseCaseColor
      have hb := hbody_eq _ (hs.get (n := "baseCaseColor") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [baseCaseColorProg, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      subst hdc; exact hmemS "pickBaseColor" (by decide)
    · -- pickBaseColor
      have hb := hbody_eq _ (hs.get (n := "pickBaseColor") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [pickBaseColorProg, Stmt.DirectCalls] at hdc
    · -- subMaxDeg
      have hb := hbody_eq _ (hs.get (n := "subMaxDeg") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [subMaxDegProg, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- subMaxMult
      have hb := hbody_eq _ (hs.get (n := "subMaxMult") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [subMaxMultProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl
      · exact hmemS "ppBucket" (by decide)
      · exact hmemS "subMaxMultScan" (by decide)
      · exact hmemS "fill" (by decide)
    · -- subMaxMultScan
      have hb := hbody_eq _ (hs.get (n := "subMaxMultScan") (by simp [sec10BaseMod]; rfl))
      subst hb; simp only [subMaxMultScan, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "subMaxMultPass1" (by decide)
      · exact hmemS "subMaxMultPass2" (by decide)
    · -- subMaxMultPass1
      have hb := hbody_eq _ (hs.get (n := "subMaxMultPass1") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [subMaxMultPass1, Stmt.DirectCalls] at hdc
    · -- subMaxMultPass2
      have hb := hbody_eq _ (hs.get (n := "subMaxMultPass2") (by simp [sec10BaseMod]; rfl))
      subst hb; simp [subMaxMultPass2, Stmt.DirectCalls] at hdc
    · -- eulerPartition
      have hb := hbody_eq _ (hg.get (n := "eulerPartition") (by simp [graphMod]; rfl))
      subst hb; simp only [eulerPartition, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl
      · exact hmemS "parallelPair" (by decide)
      · exact hmemS "simpleEulerPartition" (by decide)
      · exact hmemS "fill" (by decide)
    · -- simpleEulerPartition
      have hb := hbody_eq _ (hg.get (n := "simpleEulerPartition") (by simp [graphMod]; rfl))
      subst hb; simp only [simpleEulerPartition, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hmemS "incBuild" (by decide)
      · exact hmemS "eulerAddDummies" (by decide)
      · exact hmemS "eulerWalkAll" (by decide)
      · exact hmemS "incClearVerts" (by decide)
      · exact hmemS "fill" (by decide)
      · exact hmemS "fill" (by decide)
      · exact hmemS "fill" (by decide)
    · -- eulerWalkAll
      have hb := hbody_eq _ (hg.get (n := "eulerWalkAll") (by simp [graphMod]; rfl))
      subst hb; simp only [eulerWalkAllProg, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "hierholzerTour" (by decide)
      · exact hmemS "eulerWalkActive" (by decide)
    · -- eulerWalkActive
      have hb := hbody_eq _ (hg.get (n := "eulerWalkActive") (by simp [graphMod]; rfl))
      subst hb; simp only [eulerWalkActive, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      subst hdc; exact hmemS "hierholzerTour" (by decide)
    · -- hierholzerTour
      have hb := hbody_eq _ (hg.get (n := "hierholzerTour") (by simp [graphMod]; rfl))
      subst hb; simp only [hierholzerTour, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "hierEmit" (by decide)
      · exact hmemS "hierOtherEnd" (by decide)
    · -- hierEmit
      have hb := hbody_eq _ (hg.get (n := "hierEmit") (by simp [graphMod]; rfl))
      subst hb; simp [hierEmit, Stmt.DirectCalls] at hdc
    · -- hierOtherEnd
      have hb := hbody_eq _ (hg.get (n := "hierOtherEnd") (by simp [graphMod]; rfl))
      subst hb; simp [hierOtherEnd, Stmt.DirectCalls] at hdc
    · -- eulerAddDummies
      have hb := hbody_eq _ (hg.get (n := "eulerAddDummies") (by simp [graphMod]; rfl))
      subst hb; simp [eulerAddDummies, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- parallelPair
      have hb := hbody_eq _ (hg.get (n := "parallelPair") (by simp [graphMod]; rfl))
      subst hb; simp only [parallelPair, Stmt.DirectCalls, or_false] at hdc
      rcases hdc with rfl | rfl | rfl
      · exact hmemS "ppBucket" (by decide)
      · exact hmemS "ppScanAll" (by decide)
      · exact hmemS "fill" (by decide)
    · -- ppScanAll
      have hb := hbody_eq _ (hg.get (n := "ppScanAll") (by simp [graphMod]; rfl))
      subst hb; simp only [ppScanAll, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "ppPass1" (by decide)
      · exact hmemS "ppPass2" (by decide)
    · -- ppBucket
      have hb := hbody_eq _ (hg.get (n := "ppBucket") (by simp [graphMod]; rfl))
      subst hb; simp [ppBucket, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- ppPass1
      have hb := hbody_eq _ (hg.get (n := "ppPass1") (by simp [graphMod]; rfl))
      subst hb; simp [ppPass1, Stmt.DirectCalls] at hdc
    · -- ppPass2
      have hb := hbody_eq _ (hg.get (n := "ppPass2") (by simp [graphMod]; rfl))
      subst hb; simp [ppPass2, Stmt.DirectCalls] at hdc
    · -- incBuild
      have hb := hbody_eq _ (hg.get (n := "incBuild") (by simp [graphMod]; rfl))
      subst hb; simp only [incBuild, forRange, forUp, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl <;> exact hmemS "incAddHalf" (by decide)
    · -- incAddHalf
      have hb := hbody_eq _ (hg.get (n := "incAddHalf") (by simp [graphMod]; rfl))
      subst hb; simp [incAddHalfProg, Stmt.DirectCalls] at hdc
    · -- incClear
      have hb := hbody_eq _ (hg.get (n := "incClear") (by simp [graphMod]; rfl))
      subst hb; simp only [incClear, Stmt.DirectCalls, false_or, or_false] at hdc
      rcases hdc with rfl | rfl
      · exact hmemS "incClearVerts" (by decide)
      · exact hmemS "fill" (by decide)
    · -- incClearVerts
      have hb := hbody_eq _ (hg.get (n := "incClearVerts") (by simp [graphMod]; rfl))
      subst hb; simp [incClearVerts, forRange, forUp, Stmt.DirectCalls] at hdc
    · -- fill
      have hb := hbody_eq (fun _ => fill) (arrayMod_get ha (by simp [arrayMod]))
      subst hb; simp [fill, forRange, forUp, Stmt.DirectCalls] at hdc
  exact ⟨
    sec10_noOracle_of_closed hcall hclosed (hmemS "subMaxDeg" (by decide)),
    sec10_noOracle_of_closed hcall hclosed (hmemS "subMaxMult" (by decide)),
    sec10_noOracle_of_closed hcall hclosed (hmemS "baseCaseColor" (by decide)),
    sec10_noOracle_of_closed hcall hclosed (hmemS "eulerPrepPart" (by decide)),
    sec10_noOracle_of_closed hcall hclosed (hmemS "eulerPostComb" (by decide))⟩

/-! ### Guarded recursive modules `eulerColorMod` and `multiEulerColorMod` -/

/-- One-procedure guarded recursive module for simple-graph `Euler-Color` (Lemma 10.4),
parameterized by the module name `extName` of its `Extend-To` callee. -/
def eulerColorMod (extName : String) : Module String := ⟨[
  ("eulerColor", fun idx =>
    eulerColorProg (idx "subMaxDeg") (idx "baseCaseColor") (idx "eulerPrepPart")
      (idx "eulerPostComb") (idx extName) (idx "eulerColor"))
]⟩

/-- One-procedure guarded recursive module for multigraph `Euler-Color` (Lemma A.10),
parameterized by the module name `multiExtName` of its multigraph `Extend-To` callee. -/
def multiEulerColorMod (multiExtName : String) : Module String := ⟨[
  ("multiEulerColor", fun idx =>
    multiEulerColorProg (idx "subMaxDeg") (idx "subMaxMult") (idx "baseCaseColor")
      (idx "eulerPrepPart") (idx "eulerPostComb") (idx multiExtName) (idx "multiEulerColor"))
]⟩

/-! ### `Program.IsGuarded` theorems for `WordRAM.derec_linear` -/

/-- General `Program.IsGuarded` criterion for a program with one guarded self-recursive procedure
at index `self` and all other procedures non-recursive (`f < g`). -/
theorem program_isGuarded_of_single_guarded {p : Program} {self i : ℕ} {rest : Stmt}
    (hself : p.procs[self]? = some (WordRAM.guarded i rest))
    (hnw : ¬ rest.Writes i)
    (hhalves : rest.HalvesAt self i)
    (hself_calls : ∀ g, (WordRAM.guarded i rest).Calls g → self < g ∨ g = self)
    (hother : ∀ f s, f ≠ self → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  refine ⟨fun f => p.procs.length - f, fun f => if f = self then some i else none,
    fun f s hs => ?_⟩
  have hf : f < p.procs.length := (List.getElem?_eq_some_iff.mp hs).1
  by_cases hfeq : f = self
  · subst hfeq
    rw [hself] at hs
    have hseq : s = WordRAM.guarded i rest := (Option.some.inj hs).symm
    subst hseq
    refine ⟨fun g hg => ?_, fun j hj => ?_⟩
    · rcases hself_calls g hg with hlt | rfl
      · exact Or.inl (by dsimp only; omega)
      · exact Or.inr ⟨rfl, by simp⟩
    · simp only [↓reduceIte, Option.some.injEq] at hj
      subst hj
      exact ⟨rest, rfl, hnw, hhalves⟩
  · refine ⟨fun g hg => Or.inl ?_, fun j hj => ?_⟩
    · have hfg := hother f s hfeq hs g hg
      dsimp only
      omega
    · simp [hfeq] at hj

/-- Every procedure called directly inside `eulerColorProg` is one of its five callees or `self`. -/
theorem eulerColorProg_calls_mem (degP baseP prepP postP extP self g : ℕ)
    (h : (eulerColorProg degP baseP prepP postP extP self).Calls g) :
    g = degP ∨ g = baseP ∨ g = prepP ∨ g = postP ∨ g = extP ∨ g = self := by
  simp only [eulerColorProg, Stmt.Calls, false_or, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Every procedure called directly inside `multiEulerColorProg` is one of its six callees or
`self`. -/
theorem multiEulerColorProg_calls_mem (degP multP baseP prepP postP multiExtP self g : ℕ)
    (h : (multiEulerColorProg degP multP baseP prepP postP multiExtP self).Calls g) :
    g = degP ∨ g = multP ∨ g = baseP ∨ g = prepP ∨ g = postP ∨ g = multiExtP ∨ g = self := by
  simp only [multiEulerColorProg, Stmt.Calls, false_or, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

/-- Any program placing `eulerColorProg` at `self` with all five callees at indices `> self` and
all other procedures strictly non-recursive satisfies `Program.IsGuarded` (ready for
`WordRAM.derec_linear`). -/
theorem eulerColor_isGuarded {p : Program} {degP baseP prepP postP extP self : ℕ}
    (hself : p.procs[self]? = some (eulerColorProg degP baseP prepP postP extP self))
    (hdeg : self < degP) (hbase : self < baseP) (hprep : self < prepP)
    (hpost : self < postP) (hext : self < extP)
    (hother : ∀ f s, f ≠ self → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  obtain ⟨rest, hbody, hnw, hhalves⟩ :=
    eulerColorProg_isGuarded (degP := degP) (baseP := baseP) (prepP := prepP)
      (postP := postP) (extP := extP) (self := self)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  refine program_isGuarded_of_single_guarded (hbody ▸ hself) hnw hhalves (fun g hg => ?_) hother
  rw [← hbody] at hg
  rcases eulerColorProg_calls_mem degP baseP prepP postP extP self g hg with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hdeg
  · exact Or.inl hbase
  · exact Or.inl hprep
  · exact Or.inl hpost
  · exact Or.inl hext
  · exact Or.inr rfl

/-- Any program placing `multiEulerColorProg` at `self` with all six callees at indices `> self`
and all other procedures strictly non-recursive satisfies `Program.IsGuarded` (ready for
`WordRAM.derec_linear`). -/
theorem multiEulerColor_isGuarded {p : Program} {degP multP baseP prepP postP multiExtP self : ℕ}
    (hself : p.procs[self]? =
      some (multiEulerColorProg degP multP baseP prepP postP multiExtP self))
    (hdeg : self < degP) (hmult : self < multP) (hbase : self < baseP)
    (hprep : self < prepP) (hpost : self < postP) (hext : self < multiExtP)
    (hother : ∀ f s, f ≠ self → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  obtain ⟨rest, hbody, hnw, hhalves⟩ :=
    multiEulerColorProg_isGuarded (degP := degP) (multP := multP) (baseP := baseP)
      (prepP := prepP) (postP := postP) (multiExtP := multiExtP) (self := self)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  refine program_isGuarded_of_single_guarded (hbody ▸ hself) hnw hhalves (fun g hg => ?_) hother
  rw [← hbody] at hg
  rcases multiEulerColorProg_calls_mem degP multP baseP prepP postP multiExtP self g hg with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl hdeg
  · exact Or.inl hmult
  · exact Or.inl hbase
  · exact Or.inl hprep
  · exact Or.inl hpost
  · exact Or.inl hext
  · exact Or.inr rfl

/-! ### Bundled Lemma 10.4 and Lemma A.10 theorems on placed modules -/

/-- **Bundled Lemma 10.4** for any program `p` placing `eulerColorMod extName`, `sec10BaseMod`,
`graphMod`, and `arrayMod` with an `Extend-To` implementation at `idx extName`.

Departure from the paper: `eulerColorProg` stops at `Δ(H) ≤ 2` and uncolors the `s ≤ 3` smallest
classes rather than two, states the `3 ≤ Δ` case with its explicit exponential tail rather than
`1/poly(n)`, and proves it via conditional-tail domination and Proposition 10.3 rather than
assuming independent subproblems. See `corrections/paper.md`, "The Euler partition, the degree
bound", "Lemma 10.4, small `m`", and "Lemma 10.4, independence". -/
theorem eulerColorMod_lemma_10_4 {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {idx : String → ℕ} {extName : String}
    (heul : (eulerColorMod extName).Placed p idx)
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hOself : O.call (idx "eulerColor") = none)
    (hOdet : ∀ name ∈ sec10DetNames, O.call (idx name) = none)
    (hext : ExtendToMeetsTail cfg K O w p (idx extName))
    {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    (hsimp : (EdgeGraph.ofEdgeList es hloop).IsSimple)
    {eP sP cP headP degP_ptr vScrP poolP dictH : ℕ} {ds₀ : DS9.DictState}
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * es.length + cfg.dictCapConst ≤ K)
    (hwb : eulerWordBound cfg n es.length < 2 ^ w)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hregs : st.regs = argRegs [2 * es.length + 1, eP, n, es.length, sP, es.length,
      cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hheap : (Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP (List.range es.length) *
      Assn.list cP (List.replicate es.length 0) *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP_ptr (List.replicate n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg)
        es.length (eulerExactDepth (EdgeGraph.ofEdgeList es hloop).maxDeg)) 0)) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem)
    (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    let m := es.length
    let G := EdgeGraph.ofEdgeList es hloop
    let Δ := G.maxDeg
    let sub := List.range m
    let x : EulerColorInput := ⟨n, es, hloop, sub, List.replicate m 0, Δ⟩
    let args := [2 * m + 1, eP, n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH]
    let Q := fun o (_ : Regs) ds' => (eulerColorOSpec cfg K w).post x args ds₀ o.value ds'
    let D := eulerDetBound eulerDetCnode m Δ
    let Sα := ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i
    let Sratio := 2 * ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i /
        eulerTreeBeta (eulerTreeNodes es hloop sub) i
    let T₀ := eulerT0 cfg.C4 m Δ (D : ℝ) Sα Sratio
    let body := eulerColorProg (idx "subMaxDeg") (idx "baseCaseColor") (idx "eulerPrepPart")
      (idx "eulerPostComb") (idx extName) (idx "eulerColor")
    (Δ ≤ 2 → ∀ ω, costOfO O w p body Q st ds₀ hf ω ≤ (eulerDetCnode * (m + 1) : ℕ)) ∧
    (3 ≤ Δ →
      T₀ ≤ (eulerProgCeul cfg : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      ∀ δ : ℝ, 0 < δ →
        coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
          costOfO O w p body Q st ds₀ hf ω} ≤
        Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ))))) :=
  let hmp := sec10BaseMod_meetsPriv (w := w) hs hg ha
  let hno := sec10BaseMod_noOracle hs hg ha hOdet
  eulerColorProg_lemma_10_4 (cfg := cfg) (K := K)
    hOself
    (heul.get (n := "eulerColor") (by simp [eulerColorMod]; rfl))
    hmp.1 hno.1 hmp.2.2.1 hno.2.2.1 hmp.2.2.2.1 hno.2.2.2.1 hmp.2.2.2.2 hno.2.2.2.2
    hext es hloop hsimp hDs hKcap hwb hc hregs hheap hd hin hok hw

/-- **Bundled Lemma A.10** for any program `p` placing `multiEulerColorMod multiExtName`,
`sec10BaseMod`, `graphMod`, and `arrayMod` with a multigraph `Extend-To` implementation at
`idx multiExtName`.

Departure from the paper: `multiEulerColorProg` uses parallel-edge pairing plus Euler partition,
stops at `Δ(H) ≤ 2`, uncolors the `s ≤ 3` smallest classes rather than two, states the `3 ≤ Δ`
case with its explicit exponential tail rather than `1/poly(n)`, and proves it via
conditional-tail domination and Proposition 10.3 rather than assuming independent subproblems.
See `corrections/paper.md`, "The Euler partition, the degree bound", "The Euler partition of a
multigraph", "Lemma 10.4, small `m`", and "Lemma 10.4, independence". -/
theorem multiEulerColorMod_lemma_A_10 {cfg : ExtendToCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {idx : String → ℕ} {multiExtName : String}
    (heul : (multiEulerColorMod multiExtName).Placed p idx)
    (hs : sec10BaseMod.Placed p idx) (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx)
    (hOself : O.call (idx "multiEulerColor") = none)
    (hOdet : ∀ name ∈ sec10DetNames, O.call (idx name) = none)
    (hext : MultiExtendToMeetsTail cfg K O w p (idx multiExtName))
    {n : ℕ} (es : List (Fin n × Fin n)) (hloop : IsLoopless es)
    {eP sP cP headP degP_ptr vScrP poolP dictH : ℕ} {ds₀ : DS9.DictState}
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * es.length + cfg.dictCapConst ≤ K)
    (hwb : eulerWordBound cfg n es.length < 2 ^ w)
    {st : State} {h hf : Heap} {c : ℤ} (hc : c ≤ 0)
    (hregs : st.regs = argRegs [2 * es.length + 1, eP, n, es.length, sP, es.length,
      cP, headP, degP_ptr, vScrP, poolP, dictH])
    (hheap : (Assn.list eP (edgeCells (toNatEdges es)) *
      Assn.list sP (List.range es.length) *
      Assn.list cP (List.replicate es.length 0) *
      Assn.list headP (List.replicate (n + 1) 0) *
      Assn.list degP_ptr (List.replicate n 0) *
      Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
      Assn.list poolP (List.replicate (eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg)
        es.length (eulerExactDepth (EdgeGraph.ofEdgeList es hloop).maxDeg)) 0)) h c)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem)
    (hok : h.AddrOkO O.isPriv w) (hw : WordsOk w st) :
    let m := es.length
    let G := EdgeGraph.ofEdgeList es hloop
    let Δ := G.maxDeg
    let sub := List.range m
    let x : EulerColorInput := ⟨n, es, hloop, sub, List.replicate m 0, Δ⟩
    let args := [2 * m + 1, eP, n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH]
    let Q := fun o (_ : Regs) ds' => (multiEulerColorOSpec cfg K w).post x args ds₀ o.value ds'
    let D := eulerDetBound eulerDetCnode m Δ
    let Sα := ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i
    let Sratio := 2 * ∑ i : Fin (eulerTreeNodes es hloop sub).length,
      eulerTreeAlpha cfg.C4 (eulerTreeNodes es hloop sub) i /
        eulerTreeBeta (eulerTreeNodes es hloop sub) i
    let T₀ := eulerT0 cfg.C4 m Δ (D : ℝ) Sα Sratio
    let body := multiEulerColorProg (idx "subMaxDeg") (idx "subMaxMult") (idx "baseCaseColor")
      (idx "eulerPrepPart") (idx "eulerPostComb") (idx multiExtName) (idx "multiEulerColor")
    (Δ ≤ 2 → ∀ ω, costOfO O w p body Q st ds₀ hf ω ≤ (eulerDetCnode * (m + 1) : ℕ)) ∧
    (3 ≤ Δ →
      T₀ ≤ (eulerProgCeul cfg : ℝ) * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2 + 1) ∧
      (∀ δ : ℝ, 0 < δ →
        coins.real {ω | ENNReal.ofReal ((1 + δ) * (2 * T₀)) ≤
          costOfO O w p body Q st ds₀ hf ω} ≤
        Real.exp (-(δ * (m : ℝ) * (Real.log (Δ : ℝ) / Real.log 2) / (200 * (Δ : ℝ))))) ∧
      (n ≤ 2 * m → ∀ d : ℕ,
        1 - (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ ≤
          coins {ω | costOfO O w p body Q st ds₀ hf ω ≤
            ENNReal.ofReal (((3204 * eulerProgCeul cfg * (d + 2) : ℕ) : ℝ) *
              ((m * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ))})) :=
  let hmp := sec10BaseMod_meetsPriv (w := w) hs hg ha
  let hno := sec10BaseMod_noOracle hs hg ha hOdet
  multiEulerColorProg_lemma_A_10 (cfg := cfg) (K := K)
    hOself
    (heul.get (n := "multiEulerColor") (by simp [multiEulerColorMod]; rfl))
    hmp.1 hno.1 hmp.2.1 hno.2.1 hmp.2.2.1 hno.2.2.1 hmp.2.2.2.1 hno.2.2.2.1
    hmp.2.2.2.2 hno.2.2.2.2
    hext es hloop hDs hKcap hwb hc hregs hheap hd hin hok hw

/-! ### Linear-space layout and precondition satisfiability (non-vacuity) -/

/-- Fixed word-size constant `c` (depending only on `cfg`, independent of `n` and `es`) so that
`linearWordSize (eulerLinearWordC cfg) (encodeGraph n es)` accommodates both
`eulerWordBound cfg n es.length` and the entire contiguous `O(n + m)` heap of `Euler-Color`
and multigraph `Euler-Color`. -/
def eulerLinearWordC (cfg : ExtendToCfg) : ℕ :=
  let K := max (cfg.vertArrays + 2 + cfg.wordN)
    (max (3 * eulerPoolB cfg + 6 + cfg.wordM) (eulerPoolC0 cfg + cfg.wordConst + 25))
  Nat.log 2 (K + 1) + 1

private theorem eulerExactDepth_le_self : ∀ B : ℕ, eulerExactDepth B ≤ B := by
  intro B
  induction B using Nat.strong_induction_on with
  | ind B ih =>
    by_cases h2 : B ≤ 2
    · rw [eulerExactDepth_of_le_two h2]; omega
    · have h3 : 3 ≤ B := by omega
      rw [← eulerExactDepth_step h3]
      have hih := ih (B / 2 + 1) (by omega)
      omega

private theorem two_pow_eulerLinearWordC_ge (cfg : ExtendToCfg) :
    max (cfg.vertArrays + 2 + cfg.wordN)
      (max (3 * eulerPoolB cfg + 6 + cfg.wordM) (eulerPoolC0 cfg + cfg.wordConst + 25)) + 1 ≤
      2 ^ eulerLinearWordC cfg := by
  unfold eulerLinearWordC
  exact Nat.le_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

/-- The word bound `eulerWordBound cfg n es.length` fits strictly below
`2 ^ linearWordSize (eulerLinearWordC cfg) (encodeGraph n es)` for every graph `(n, es)`. -/
theorem eulerWordBound_lt_linearWordSize (cfg : ExtendToCfg) (n : ℕ) (es : List (Fin n × Fin n)) :
    eulerWordBound cfg n es.length <
      2 ^ linearWordSize (eulerLinearWordC cfg) (encodeGraph n es) := by
  set m := es.length
  set K := max (cfg.vertArrays + 2 + cfg.wordN)
    (max (3 * eulerPoolB cfg + 6 + cfg.wordM) (eulerPoolC0 cfg + cfg.wordConst + 25))
  have hK1 : cfg.wordN ≤ K := le_trans (by omega) (le_max_left _ _)
  have hK2 : max (cfg.wordM) 6 ≤ K := by
    have : 3 * eulerPoolB cfg + 6 + cfg.wordM ≤ K :=
      le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hK3 : max cfg.wordConst 20 ≤ K := by
    have : eulerPoolC0 cfg + cfg.wordConst + 25 ≤ K :=
      le_trans (le_max_right _ _) (le_max_right _ _)
    omega
  have h2c : K + 1 ≤ 2 ^ eulerLinearWordC cfg := two_pow_eulerLinearWordC_ge cfg
  have hlin := two_pow_linearWordSize_encodeGraph (eulerLinearWordC cfg) n es
  have hprod : (K + 1) * (n + 2 * m + 5) ≤
      2 ^ linearWordSize (eulerLinearWordC cfg) (encodeGraph n es) :=
    le_trans (Nat.mul_le_mul_right _ h2c) hlin
  have hwb_le : eulerWordBound cfg n m ≤ K * n + K * m + K := by
    unfold eulerWordBound ExtendToCfg.wordBound
    have h1 : cfg.wordN * n ≤ K * n := Nat.mul_le_mul_right n hK1
    have h2 : cfg.wordM * m ≤ K * m := Nat.mul_le_mul_right m (le_trans (le_max_left _ _) hK2)
    have h3 : 6 * m ≤ K * m := Nat.mul_le_mul_right m (le_trans (le_max_right _ _) hK2)
    have h4 : cfg.wordConst ≤ K := le_trans (le_max_left _ _) hK3
    have h5 : 20 ≤ K := le_trans (le_max_right _ _) hK3
    omega
  have hstrict : K * n + K * m + K < (K + 1) * (n + 2 * m + 5) := by
    have : (K + 1) * (n + 2 * m + 5) =
        K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
    omega
  omega

/-- **Linear-space precondition satisfiability (non-vacuity)** for both `eulerColorProg_lemma_10_4`
and `multiEulerColorProg_lemma_A_10`: for every configuration `cfg : ExtendToCfg` and every
loopless graph `(n, es)`, at word size `w := linearWordSize (eulerLinearWordC cfg) (encodeGraph n es)`
there exist contiguous non-overlapping heap addresses `(eP, sP, cP, headP, degP_ptr, vScrP, poolP)`,
a machine state `st`, and a heap `h` of size at most
`(cfg.vertArrays + 2) * n + (3 * eulerPoolB cfg + 4) * es.length + (eulerPoolC0 cfg + 1) < 2 ^ w`
satisfying every precondition of `eulerColorProg_lemma_10_4` and `multiEulerColorProg_lemma_A_10`
(for any oracle `O` with `O.isPriv = fun _ => false`, `hf = Heap.empty`, and `c = 0`). -/
theorem eulerColor_pre_satisfiable (cfg : ExtendToCfg) {n : ℕ} (es : List (Fin n × Fin n))
    (hloop : IsLoopless es) :
    let w := linearWordSize (eulerLinearWordC cfg) (encodeGraph n es)
    let m := es.length
    let poolLen := eulerPoolSize (eulerPoolB cfg) (eulerPoolC0 cfg) m
      (eulerExactDepth (EdgeGraph.ofEdgeList es hloop).maxDeg)
    eulerWordBound cfg n m < 2 ^ w ∧
    ∃ (eP sP cP headP degP_ptr vScrP poolP dictH : ℕ) (st : State) (h : Heap),
      poolP + poolLen ≤ (cfg.vertArrays + 2) * n + (3 * eulerPoolB cfg + 4) * m +
        (eulerPoolC0 cfg + 1) ∧
      poolP + poolLen < 2 ^ w ∧
      st.regs = argRegs [2 * m + 1, eP, n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH] ∧
      (Assn.list eP (edgeCells (toNatEdges es)) *
        Assn.list sP (List.range m) *
        Assn.list cP (List.replicate m 0) *
        Assn.list headP (List.replicate (n + 1) 0) *
        Assn.list degP_ptr (List.replicate n 0) *
        Assn.list vScrP (List.replicate (cfg.vertScratchSize n) 0) *
        Assn.list poolP (List.replicate poolLen 0)) h 0 ∧
      h.Disjoint Heap.empty ∧
      (h.union Heap.empty).In st.mem ∧
      Heap.AddrOk w h ∧
      WordsOk w st := by
  intro w m poolLen
  have hwb : eulerWordBound cfg n m < 2 ^ w := eulerWordBound_lt_linearWordSize cfg n es
  refine ⟨hwb, ?_⟩
  set G := EdgeGraph.ofEdgeList es hloop
  set Δ := G.maxDeg
  have hΔ_le_m : Δ ≤ m := by
    have hdeg_le : ∀ v : Fin n, G.deg v ≤ m := fun v => by
      have hcard : (G.incident v).card ≤ Fintype.card (Fin es.length) :=
        Finset.card_le_univ _
      simpa [EdgeGraph.deg, Fintype.card_fin, m] using hcard
    unfold Δ EdgeGraph.maxDeg
    exact Finset.sup_le fun v _ => hdeg_le v
  have hdepth_le_m : eulerExactDepth Δ ≤ m :=
    le_trans (eulerExactDepth_le_self Δ) hΔ_le_m
  have hpool_le : poolLen ≤ 3 * eulerPoolB cfg * m + eulerPoolC0 cfg :=
    eulerPoolSize_linear_le hdepth_le_m
  set L1 := edgeCells (toNatEdges es)
  set L2 := List.range m
  set L3 := List.replicate m 0
  set L4 := List.replicate (n + 1) 0
  set L5 := List.replicate n 0
  set L6 := List.replicate (cfg.vertScratchSize n) 0
  set L7 := List.replicate poolLen 0
  set L := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7
  have hL1_len : L1.length = 2 * m := by simp [L1, edgeCells_toNatEdges, m]; omega
  have hL_len_eq : L.length =
      2 * m + m + m + (n + 1) + n + cfg.vertArrays * n + poolLen := by
    simp [L, L1, L2, L3, L4, L5, L6, L7, hL1_len, ExtendToCfg.vertScratchSize]; omega
  have hL_lin : L.length ≤
      (cfg.vertArrays + 2) * n + (3 * eulerPoolB cfg + 4) * m + (eulerPoolC0 cfg + 1) := by
    have h1 : (cfg.vertArrays + 2) * n = cfg.vertArrays * n + 2 * n := by ring
    have h2 : (3 * eulerPoolB cfg + 4) * m = 3 * eulerPoolB cfg * m + 4 * m := by ring
    omega
  set K := max (cfg.vertArrays + 2 + cfg.wordN)
    (max (3 * eulerPoolB cfg + 6 + cfg.wordM) (eulerPoolC0 cfg + cfg.wordConst + 25))
  have h2c : K + 1 ≤ 2 ^ eulerLinearWordC cfg := two_pow_eulerLinearWordC_ge cfg
  have hprod : (K + 1) * (n + 2 * m + 5) ≤ 2 ^ w :=
    le_trans (Nat.mul_le_mul_right _ h2c) (two_pow_linearWordSize_encodeGraph (eulerLinearWordC cfg) n es)
  have hK_n : cfg.vertArrays + 2 ≤ K := le_trans (by omega) (le_max_left _ _)
  have hK_m : 3 * eulerPoolB cfg + 4 ≤ K :=
    le_trans (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hK_c : eulerPoolC0 cfg + 1 ≤ K :=
    le_trans (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hL_lt_w : L.length < 2 ^ w := by
    have h1 : (cfg.vertArrays + 2) * n ≤ K * n := Nat.mul_le_mul_right n hK_n
    have h2 : (3 * eulerPoolB cfg + 4) * m ≤ K * m := Nat.mul_le_mul_right m hK_m
    have h3 : (K + 1) * (n + 2 * m + 5) = K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
    omega
  have hn_lt_w : n < 2 ^ w := by
    have h3 : (K + 1) * (n + 2 * m + 5) = K * n + 2 * (K * m) + 5 * K + n + 2 * m + 5 := by ring
    omega
  have hm_lt_w : 2 * m + 1 < 2 ^ w := by
    have h6 : 6 * m + 20 < 2 ^ w := lt_of_le_of_lt (le_max_right _ _) hwb
    omega
  have hL_words : ∀ x ∈ L, x < 2 ^ w := by
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
    · have hlt : x < n := by
        simp only [L1, edgeCells, toNatEdges, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨e, _, rfl⟩, hx'⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact e.1.isLt
        · exact e.2.isLt
      omega
    · have : x < m := List.mem_range.1 hx; omega
    · simp only [L3, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L4, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L5, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L6, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L7, List.mem_replicate] at hx; rw [hx.2]; omega
  obtain ⟨h, hlL, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) (listAt_initMem L) (by omega)
  set eP := 0
  set sP := eP + L1.length
  set cP := sP + L2.length
  set headP := cP + L3.length
  set degP_ptr := headP + L4.length
  set vScrP := degP_ptr + L5.length
  set poolP := vScrP + L6.length
  have hsplit : Assn.list 0 L =
      Assn.list eP L1 * Assn.list sP L2 * Assn.list cP L3 * Assn.list headP L4 *
      Assn.list degP_ptr L5 * Assn.list vScrP L6 * Assn.list poolP L7 := by
    simp only [L, eP, sP, cP, headP, degP_ptr, vScrP, poolP,
      Assn.list_append, List.length_append, Nat.add_assoc]
  rw [hsplit] at hlL
  have hpoolEnd : poolP + poolLen = L.length := by
    simp only [poolP, vScrP, degP_ptr, headP, cP, sP, eP, L1, L2, L3, L4, L5, L6,
      hL1_len, List.length_range, List.length_replicate, ExtendToCfg.vertScratchSize]
    omega
  let dictH := poolP + poolLen
  set args := [2 * m + 1, eP, n, m, sP, m, cP, headP, degP_ptr, vScrP, poolP, dictH]
  set st : State := { mem := initMem L, regs := argRegs args, pos := 0 }
  have hargs_lt : ∀ a ∈ args, a < 2 ^ w := by
    intro a ha
    simp only [args, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [dictH, poolP, vScrP, degP_ptr, headP, cP, sP, eP, L1, L2, L3, L4, L5, L6,
        hL1_len, List.length_range, List.length_replicate, ExtendToCfg.vertScratchSize] at * <;>
      omega
  have hwords : WordsOk w st := by
    refine ⟨fun r => ?_, fun a => ?_⟩
    · dsimp only [st, argRegs]
      by_cases hr : r < args.length
      · rw [List.getD_eq_getElem _ _ hr]; exact hargs_lt _ (List.getElem_mem hr)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]; exact Nat.two_pow_pos w
    · dsimp only [st, initMem]
      by_cases ha : a < L.length
      · rw [List.getD_eq_getElem _ _ ha]; exact hL_words _ (List.getElem_mem ha)
      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)]; exact Nat.two_pow_pos w
  refine ⟨eP, sP, cP, headP, degP_ptr, vScrP, poolP, dictH, st, h,
    hpoolEnd ▸ hL_lin, hpoolEnd ▸ hL_lt_w, rfl, hlL, Heap.disjoint_empty_right h, ?_, hok, hwords⟩
  intro a v hv
  exact hin a v (by simpa [Heap.union, Heap.empty] using hv)

end Vizing
