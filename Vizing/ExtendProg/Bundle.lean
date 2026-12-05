module

public import Vizing.DS9.Bundle
public import Vizing.ExtendProg.ExtendToProg

/-!
# Bundled placement and one-call Lemma 10.2 / A.9 theorems (`extendToMod`, `multiExtendToMod`)

Composes `extendCommonMod`, `extendToMod`, and `multiExtendToMod`
(`Vizing/ExtendProg/ExtendToProg.lean`) with `DS9Placed` / `ds9_placed_specs`
(`Vizing/DS9/Bundle.lean`) under the shared dictionary oracle
`rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv`:

* **Simple-graph `Extend-To` (Lemma 10.2):** given `ExtendToPlaced cfg cufName colName p idx`,
  `ConstructUFansProgMeets` (Lemma 6.2), and `ColorUFansProgMeetsTail` (Lemma 10.1),
  `extendToMod_lemma_10_2` and `extendToMod_euler` (`ExtendToMeetsTail`,
  `Vizing/Sec10Prog/ExtendToSpec.lean`) discharge all `DS9` and internal helpers automatically.
* **Multigraph `Extend-To` (Lemma A.9):** given `MultiExtendToPlaced cfg multiCufName multiColName p idx`,
  `MultiConstructUFansProgMeets` (Lemma A.7), and `MultiColorUFansProgMeetsTail`
  (Lemma A.8 / multigraph Lemma 10.1), `multiExtendToMod_lemma_A_9` and
  `multiExtendToMod_euler` (`MultiExtendToMeetsTail`, `Vizing/Sec10Prog/ExtendToSpec.lean`)
  discharge all `DS9` and internal helpers automatically.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9

namespace Vizing.ExtendProg

/-! ### 1. Non-vacuity witness for `ExtendToProgCfg` -/

/-- Concrete inhabited instance of `ExtendToProgCfg`, witnessing that all configuration side
conditions (`hConstCuf`, `hColorDenom`, `hConstUf`) are simultaneously satisfiable. -/
def ExtendToProgCfg.sample : ExtendToProgCfg where
  cuf := {
    scratchSlope := 16, scratchConst := 16, vertArrays := 4,
    constCuf := 1000, hConstCuf := by omega,
    wordN := 16, wordM := 64, wordConst := 256 }
  col := {
    scratchSlope := 16, scratchConst := 16, vertArrays := 4,
    colorDenom := 32, hColorDenom := by omega,
    constUf := 1000, hConstUf := by omega,
    wordN := 16, wordM := 64, wordConst := 256 }

/-! ### 2. Placement predicates and shared `extendCommonMod` specs -/

/-- Placement of the 9 shared `extendCommonMod` procedures together with `DS9Placed` inside `p`,
with none of the 9 shared procedures colliding with the 5 dictionary oracle slots. -/
structure ExtendCommonPlaced (p : Program) (idx : String → ℕ) : Prop where
  ds9 : DS9Placed p idx
  common : extendCommonMod.Placed p idx
  notHashCommon : ∀ nm b, (nm, b) ∈ extendCommonMod.procs →
    (rdictProcsOfIdx idx).isHash (idx nm) = false

/-- Placement of simple-graph `extendToMod cfg cufName colName` together with `DS9Placed` inside
a linked program `p`, with none of the 15 procedures colliding with the 5 dictionary oracle slots. -/
structure ExtendToPlaced (cfg : ExtendToProgCfg) (cufName colName : String)
    (p : Program) (idx : String → ℕ) : Prop where
  ds9 : DS9Placed p idx
  ext : (extendToMod cfg cufName colName).Placed p idx
  notHash : ∀ nm b, (nm, b) ∈ (extendToMod cfg cufName colName).procs →
    (rdictProcsOfIdx idx).isHash (idx nm) = false

/-- Placement of multigraph `multiExtendToMod cfg multiCufName multiColName` together with
`DS9Placed` inside a linked program `p`, with none of the 15 procedures colliding with the 5
dictionary oracle slots. -/
structure MultiExtendToPlaced (cfg : ExtendToProgCfg) (multiCufName multiColName : String)
    (p : Program) (idx : String → ℕ) : Prop where
  ds9 : DS9Placed p idx
  ext : (multiExtendToMod cfg multiCufName multiColName).Placed p idx
  notHash : ∀ nm b, (nm, b) ∈ (multiExtendToMod cfg multiCufName multiColName).procs →
    (rdictProcsOfIdx idx).isHash (idx nm) = false

private theorem ExtendToPlaced.toCommon {cfg : ExtendToProgCfg} {cufName colName : String}
    {p : Program} {idx : String → ℕ} (hP : ExtendToPlaced cfg cufName colName p idx) :
    ExtendCommonPlaced p idx where
  ds9 := hP.ds9
  common nm b hmem := hP.ext nm b (List.mem_append_right _ hmem)
  notHashCommon nm b hmem := hP.notHash nm b (List.mem_append_right _ hmem)

private theorem MultiExtendToPlaced.toCommon {cfg : ExtendToProgCfg}
    {multiCufName multiColName : String} {p : Program} {idx : String → ℕ}
    (hP : MultiExtendToPlaced cfg multiCufName multiColName p idx) :
    ExtendCommonPlaced p idx where
  ds9 := hP.ds9
  common nm b hmem := hP.ext nm b (List.mem_append_right _ hmem)
  notHashCommon nm b hmem := hP.notHash nm b (List.mem_append_right _ hmem)

private theorem ExtendCommonPlaced.both {p : Program} {idx : String → ℕ}
    (hP : ExtendCommonPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ extendCommonMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨hP.notHashCommon nm b hmem, hP.common nm b hmem⟩

private theorem ExtendToPlaced.both {cfg : ExtendToProgCfg} {cufName colName : String}
    {p : Program} {idx : String → ℕ} (hP : ExtendToPlaced cfg cufName colName p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ (extendToMod cfg cufName colName).procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨hP.notHash nm b hmem, hP.ext nm b hmem⟩

private theorem MultiExtendToPlaced.both {cfg : ExtendToProgCfg}
    {multiCufName multiColName : String} {p : Program} {idx : String → ℕ}
    (hP : MultiExtendToPlaced cfg multiCufName multiColName p idx)
    (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ (multiExtendToMod cfg multiCufName multiColName).procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨hP.notHash nm b hmem, hP.ext nm b hmem⟩

private def extPureNames : List String :=
  ["extendCopyIn", "extendCopyOut", "extendWriteColHdr", "extendWriteUHdr",
   "extendCountUncol", "colGet", "vsetsInit", "ds9ArrZero"]

/-- All 5 pure `MeetsPriv` helpers of `extendCommonMod` plus `"colGet"`, `"vsetsInit"`,
`"ds9ArrZero"` form a closed oracle-free set under
`rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv`. -/
private theorem ExtendCommonPlaced.noOracle_pure {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : ExtendCommonPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    {nm : String} (hnm : nm ∈ extPureNames) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx nm) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  let S : ℕ → Prop := fun f => ∃ name ∈ extPureNames, f = idx name
  have hS_none : ∀ g, S g → (rdictOracle w dp isPriv).call g = none := by
    rintro g ⟨name, hmem, rfl⟩
    apply rdictOracle_call_of_not_isHash
    simp only [extPureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hP.both "extendCopyIn" _ (by simp [extendCommonMod]; rfl) memSize kMin).1
    · exact (hP.both "extendCopyOut" _ (by simp [extendCommonMod]; rfl) memSize kMin).1
    · exact (hP.both "extendWriteColHdr" _ (by simp [extendCommonMod]; rfl) memSize kMin).1
    · exact (hP.both "extendWriteUHdr" _ (by simp [extendCommonMod]; rfl) memSize kMin).1
    · exact (hP.both "extendCountUncol" _ (by simp [extendCommonMod]; rfl) memSize kMin).1
    · exact hP.ds9.notHash "colGet" (by decide)
    · exact hP.ds9.notHash "vsetsInit" (by decide)
    · exact hP.ds9.notHash "ds9ArrZero" (by decide)
  have hS_closed : ∀ f s g, S f → p.procs[f]? = some s → s.DirectCalls g → S g := by
    rintro f s g ⟨name, hmem, rfl⟩ hproc hd
    have hproc_eq : ∀ {M : Module String} {b : Body String},
        M.Placed p idx → (name, b) ∈ M.procs → (b idx).DirectCalls g := by
      intro M b hM hbm
      have h1 := hM name b hbm
      rw [hproc] at h1
      exact (Option.some.inj h1).symm ▸ hd
    simp only [extPureNames, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h := hproc_eq hP.common (by simp [extendCommonMod]; rfl)
      simp [extendCopyIn, forRange, forUp, Stmt.DirectCalls] at h
    · have h := hproc_eq hP.common (by simp [extendCommonMod]; rfl)
      simp only [extendCopyOut, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at h
      subst h; exact ⟨"colGet", by simp [extPureNames], rfl⟩
    · have h := hproc_eq hP.common (by simp [extendCommonMod]; rfl)
      simp only [extendWriteColHdr, Stmt.DirectCalls, or_false, false_or] at h
      subst h; exact ⟨"vsetsInit", by simp [extPureNames], rfl⟩
    · have h := hproc_eq hP.common (by simp [extendCommonMod]; rfl)
      simp only [extendWriteUHdr, Stmt.DirectCalls, or_false, false_or] at h
      subst h; exact ⟨"vsetsInit", by simp [extPureNames], rfl⟩
    · have h := hproc_eq hP.common (by simp [extendCommonMod]; rfl)
      simp only [extendCountUncol, forRange, forUp, Stmt.DirectCalls, or_false, false_or] at h
      subst h; exact ⟨"colGet", by simp [extPureNames], rfl⟩
    · have h := hproc_eq hP.ds9.det (by simp [ds9DetMod]; rfl)
      simp [colGet, Stmt.DirectCalls] at h
    · have h := hproc_eq hP.ds9.vsets (by simp [vsetsMod]; rfl)
      simp [vsetsInit, Stmt.DirectCalls] at h
    · have h := hproc_eq hP.ds9.dll (by simp [dllMod]; rfl)
      simp [arrZero, forRange, forUp, Stmt.DirectCalls] at h
  exact noOracle_of_closed S hS_none hS_closed ⟨nm, hnm, rfl⟩

/-- Bundled specifications of the 4 common procedures called by simple and multigraph `Extend-To`. -/
private structure ExtendCommonSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    Prop where
  cnt : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendCountUncol")
    (((extendCountUncolSpec w).withCost fun x _ => 60 * x.1.m + 30).toOSpec DictState)
  iterPost : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendToIterPost")
    ((extendToIterPostOSpec w).withCost fun x _ => 1440 * x.1.m + 100)
  setup : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendSetup")
    ((extendSetupOSpec w).withCost fun x _ => 3600 * x.1.1.sub.length + 2200)
  teardown : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendTeardown")
    ((extendTeardownOSpec w).withCost fun x _ => 2300 * x.1.1.sub.length + 2000)

private theorem extendCommon_specs {w : ℕ} (hw : 16 < 2 ^ w) {p : Program} {idx : String → ℕ}
    (hP : ExtendCommonPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    ExtendCommonSpecs w p idx isPriv memSize kMin := by
  have hS := ds9_placed_specs hw hP.ds9 isPriv memSize kMin
  have hVsetsInit := vsetsInit_meetsPriv (w := w)
    (hP.ds9.vsets "vsetsInit" _ (by simp [vsetsMod]; rfl))
  have hArrZero := arrZero_meetsPriv (w := w) (by omega)
    (hP.ds9.dll "ds9ArrZero" _ (by simp [dllMod]; rfl))
  have hCopyIn := (extendCopyIn_meetsPriv (w := w)
    (hP.common "extendCopyIn" _ (by simp [extendCommonMod]; rfl))).toOracle
    (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames]))
  have hCopyOut := (extendCopyOut_meetsPriv (w := w)
    (hP.common "extendCopyOut" _ (by simp [extendCommonMod]; rfl)) hS.colGet).toOracle
    (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames]))
  have hColHdr := (extendWriteColHdr_meetsPriv (w := w)
    (hP.common "extendWriteColHdr" _ (by simp [extendCommonMod]; rfl)) hVsetsInit).toOracle
    (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames]))
  have hUHdr := (extendWriteUHdr_meetsPriv (w := w)
    (hP.common "extendWriteUHdr" _ (by simp [extendCommonMod]; rfl)) hVsetsInit).toOracle
    (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames]))
  have hCnt := (extendCountUncol_meetsPriv (w := w)
    (hP.common "extendCountUncol" _ (by simp [extendCommonMod]; rfl)) hS.colGet).toOracle
    (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames]))
  have hClrB := hP.both "uClearAll" _ (by simp [extendCommonMod]; rfl) memSize kMin
  have hClr := uClearAll_omeets (w := w) hClrB.1 hClrB.2 isPriv hS.uDeleteById
  have hPostB := hP.both "extendToIterPost" _ (by simp [extendCommonMod]; rfl) memSize kMin
  have hPost := extendToIterPost_omeets (w := w) hPostB.1 hPostB.2 isPriv hClr hCnt
  have hSetupB := hP.both "extendSetup" _ (by simp [extendCommonMod]; rfl) memSize kMin
  have hSetup := extendSetup_omeets (w := w) hSetupB.1 hSetupB.2 isPriv
    hCopyIn hColHdr hUHdr hS.ds9Init
    (hArrZero.toOracle (hP.noOracle_pure (w := w) isPriv memSize kMin (by simp [extPureNames])))
  have hTdB := hP.both "extendTeardown" _ (by simp [extendCommonMod]; rfl) memSize kMin
  have hTd := extendTeardown_omeets (w := w) hTdB.1 hTdB.2 isPriv hCopyOut hS.ds9Clear
  exact ⟨hCnt, hPost, hSetup, hTd⟩

/-! ### 3. One-call simple-graph Lemma 10.2 theorems (`extendToMod`) -/

/-- **One-call Lemma 10.2 (`ExtendToGenMeetsTail`, `Vizing/Sec10Prog/WrapUpSpec.lean`)**
for a program placing `extendToMod` and `DS9`: takes only `ConstructUFansProgMeets` (Lemma 6.2)
and `ColorUFansProgMeetsTail` (Lemma 10.1), discharging all `DS9` and internal helpers under
`rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv`. -/
theorem extendToMod_lemma_10_2 {cfg : ExtendToProgCfg} {cufName colName : String}
    {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : ExtendToPlaced cfg cufName colName p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (hCuf : ConstructUFansProgMeets cfg.cuf (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx cufName))
    (hCol : ColorUFansProgMeetsTail cfg.col (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx colName)) :
    ExtendToGenMeetsTail cfg.toExtendToGenCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendTo") := by
  have hTopB := hP.both "extendTo" _ (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl)
    memSize kMin
  by_cases hw : 16 < 2 ^ w
  · have hC := extendCommon_specs hw hP.toCommon isPriv memSize kMin
    have hPreB := hP.both "extendToIterPre" _
      (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl) memSize kMin
    have hPre := extendToIterPre_omeets (mode := .simple) (cufCfg := cfg.cuf) (w := w)
      hPreB.1 hPreB.2 isPriv (hCuf.toMode rfl rfl) hC.cnt
    have hIterB := hP.both "extendToIter" _
      (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl) memSize kMin
    have hIter := extendToIter_omeetsTail (mode := .simple) (cufCfg := cfg.cuf) (colCfg := cfg.col)
      (w := w) hIterB.1 hIterB.2 isPriv hPre hCol.toMode hC.iterPost
    have hLoopB := hP.both "extendToLoop" _
      (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl) memSize kMin
    have hLoop := extendToLoopProg_omeetsTail (mode := .simple) (cufCfg := cfg.cuf) (colCfg := cfg.col)
      (w := w) hLoopB.1 hLoopB.2 isPriv hC.cnt hIter
    have hRunB := hP.both "extendToRunLoop" _
      (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl) memSize kMin
    have hRun := extendToRunLoop_omeetsTail (mode := .simple) (cfg := cfg) (w := w)
      hRunB.1 hRunB.2 isPriv hLoop
    have hCoreB := hP.both "extendCore" _
      (by simp [extendToMod, extendSimpleTopMod]; exact Or.inl rfl) memSize kMin
    have hCore := extendCoreProg_omeetsTail (mode := .simple) (cfg := cfg) (K := K) (w := w)
      hCoreB.1 hCoreB.2 isPriv hC.setup hRun hC.teardown
    exact extendToProg_lemma_10_2 (cfg := cfg) (K := K) hTopB.1 hTopB.2 isPriv hCore
  · -- When `¬ (16 < 2 ^ w)`, `cfg.toExtendToGenCfg.toExtendToCfg.wordBound ≥ 200 < 2 ^ w` is vacuous.
    refine OMeetsTail.of_body (rdictOracle_call_of_not_isHash hTopB.1) hTopB.2 fun ⟨x, lam0⟩ args ds => ?_
    intro st ds' h hf c _ hPre
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [extendToGenOSpec] at hPre
    obtain ⟨eP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨sP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨cP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨dictH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h200 : 200 ≤ cfg.toExtendToGenCfg.toExtendToCfg.wordBound x.n x.es.length := by
      simp only [ExtendToProgCfg.toExtendToGenCfg, ExtendToGenCfg.toExtendToCfg, ExtendToCfg.wordBound]
      omega
    omega

/-- **One-call `Euler-Color` Lemma 10.2 (`ExtendToMeetsTail`)** for `extendToMod`. -/
theorem extendToMod_euler {cfg : ExtendToProgCfg} {cufName colName : String}
    {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : ExtendToPlaced cfg cufName colName p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (hCuf : ConstructUFansProgMeets cfg.cuf (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx cufName))
    (hCol : ColorUFansProgMeetsTail cfg.col (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx colName)) :
    ExtendToMeetsTail cfg.toExtendToCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "extendTo") :=
  (extendToMod_lemma_10_2 hP isPriv memSize kMin hCuf hCol).toEulerExtendTo

/-! ### 4. One-call multigraph Lemma A.9 theorems (`multiExtendToMod`) -/

/-- **One-call multigraph Lemma A.9 (`AppCProg.MultiExtendToGenMeetsTail`,
`Vizing/AppCProg/Specs.lean`)** for a program placing `multiExtendToMod` and `DS9`:
takes only `MultiConstructUFansProgMeets` (Lemma A.7) and `MultiColorUFansProgMeetsTail`
(Lemma A.8 / multigraph Lemma 10.1), discharging all `DS9` and internal helpers automatically
under `rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv`. -/
theorem multiExtendToMod_lemma_A_9 {cfg : ExtendToProgCfg} {multiCufName multiColName : String}
    {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiExtendToPlaced cfg multiCufName multiColName p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (hCuf : MultiConstructUFansProgMeets cfg.cuf (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx multiCufName))
    (hCol : MultiColorUFansProgMeetsTail cfg.col (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx multiColName)) :
    AppCProg.MultiExtendToGenMeetsTail cfg.toMultiExtendToGenCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiExtendTo") := by
  have hTopB := hP.both "multiExtendTo" _
    (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
  by_cases hw : 16 < 2 ^ w
  · have hC := extendCommon_specs hw hP.toCommon isPriv memSize kMin
    have hPreB := hP.both "multiExtendToIterPre" _
      (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
    have hPre := extendToIterPre_omeets (mode := .multi) (cufCfg := cfg.cuf) (w := w)
      hPreB.1 hPreB.2 isPriv (hCuf.toMode rfl rfl) hC.cnt
    have hIterB := hP.both "multiExtendToIter" _
      (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
    have hIter := extendToIter_omeetsTail (mode := .multi) (cufCfg := cfg.cuf) (colCfg := cfg.col)
      (w := w) hIterB.1 hIterB.2 isPriv hPre hCol.toMode hC.iterPost
    have hLoopB := hP.both "multiExtendToLoop" _
      (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
    have hLoop := extendToLoopProg_omeetsTail (mode := .multi) (cufCfg := cfg.cuf) (colCfg := cfg.col)
      (w := w) hLoopB.1 hLoopB.2 isPriv hC.cnt hIter
    have hRunB := hP.both "multiExtendToRunLoop" _
      (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
    have hRun := extendToRunLoop_omeetsTail (mode := .multi) (cfg := cfg) (w := w)
      hRunB.1 hRunB.2 isPriv hLoop
    have hCoreB := hP.both "multiExtendCore" _
      (by simp [multiExtendToMod, multiExtendTopMod]; exact Or.inl rfl) memSize kMin
    have hCore := extendCoreProg_omeetsTail (mode := .multi) (cfg := cfg) (K := K) (w := w)
      hCoreB.1 hCoreB.2 isPriv hC.setup hRun hC.teardown
    exact multiExtendToProg_lemma_A_9 (cfg := cfg) (K := K) hTopB.1 hTopB.2 isPriv hCore
  · -- When `¬ (16 < 2 ^ w)`, `cfg.toMultiExtendToGenCfg.toExtendToCfg.wordBound ≥ 200 < 2 ^ w` is vacuous.
    refine OMeetsTail.of_body (rdictOracle_call_of_not_isHash hTopB.1) hTopB.2 fun ⟨x, lam0⟩ args ds => ?_
    intro st ds' h hf c _ hPre
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [AppCProg.multiExtendToGenOSpec] at hPre
    obtain ⟨eP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨sP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨cP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨dictH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h200 : 200 ≤ cfg.toMultiExtendToGenCfg.toExtendToCfg.wordBound x.n x.es.length := by
      simp only [ExtendToProgCfg.toMultiExtendToGenCfg, AppCProg.MultiExtendToGenCfg.toExtendToCfg,
        ExtendToCfg.wordBound]
      omega
    omega

/-- **One-call multigraph `Euler-Color` Lemma A.9 (`MultiExtendToMeetsTail`)** for
`multiExtendToMod`. -/
theorem multiExtendToMod_euler {cfg : ExtendToProgCfg} {multiCufName multiColName : String}
    {K w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiExtendToPlaced cfg multiCufName multiColName p idx)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (hCuf : MultiConstructUFansProgMeets cfg.cuf (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx multiCufName))
    (hCol : MultiColorUFansProgMeetsTail cfg.col (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx multiColName)) :
    MultiExtendToMeetsTail cfg.toExtendToCfg K
      (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "multiExtendTo") :=
  (multiExtendToMod_lemma_A_9 hP isPriv memSize kMin hCuf hCol).toMultiEulerExtendTo

end Vizing.ExtendProg
