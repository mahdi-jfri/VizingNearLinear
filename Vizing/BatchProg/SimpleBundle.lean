module

public import Vizing.BatchProg.SimpleBatchProg
public import Vizing.DS9.Bundle
public import WordRAM.Module

/-!
# Bundled modules and placed specification for simple-graph batch Lemma 4.2 (`vizingBatchMod`)

Packages the shared setup/teardown procedures (`batchSharedMod`) and the simple-graph batch
Lemma 4.2 procedures (`vizingBatchMod`) as non-recursive deterministic `Module String`s, and
proves `vizingBatchMod_omeets` for any program `p` placing `vizingBatchMod`, `batchSharedMod`,
`fanProgMod`, and `DS9Placed`:

* `batchSharedMod` (6 procedures, caller-before-callee): `batchSetup`, `batchTeardown`,
  `batchCopyIn`, `batchWriteColHdr`, `batchWriteBack`, `batchZeroIn`.
* `vizingBatchMod` (2 procedures, caller-before-callee): `vizingBatch`, `vizingBatchLoop`.
* `BatchSharedPlaced` and `batchShared_placed_specs`: discharges `batchSetup` and `batchTeardown`
  from `DS9Placed` (reused by `Vizing/BatchProg/MultiBundle.lean`).
* `fanProgMod_vizingExtendEdge_omeets`: discharges `vizingExtendEdge` from `DS9Placed` and
  `fanProgMod.Placed`.
* `VizingBatchPlaced` and **`vizingBatchMod_omeets`**: proves `vizingBatchOSpec K w` with cost
  `simpleBatchCost n m Δ λ = 3100 * (m + 1) + λ * (4230 * (Δ + min m n + 1))` for all `w`, `K`,
  and `isPriv` (without requiring an external `16 < 2 ^ w` hypothesis).
* Non-vacuity and native non-recursion check: `vizingBatchStandaloneProg` (`Program.IsNonRecursive`
  and `VizingBatchPlaced`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Vizing.FanProg

namespace Vizing.BatchProg

/-! ### 1. Shared setup/teardown module (`batchSharedMod`) -/

/-- Shared non-recursive `Module String` for `ColoringDS` setup and teardown (reused by both
simple-graph `vizingBatchMod` and multigraph `multiVizingBatchMod`). -/
def batchSharedMod : Module String :=
  ⟨[("batchSetup", fun idx =>
      batchSetup (idx "batchCopyIn") (idx "batchWriteColHdr") (idx "colInit")),
    ("batchTeardown", fun idx =>
      batchTeardown (idx "batchWriteBack") (idx "colClear") (idx "batchZeroIn")),
    ("batchCopyIn", fun _ =>
      batchCopyIn),
    ("batchWriteColHdr", fun idx =>
      batchWriteColHdr (idx "vsetsInit")),
    ("batchWriteBack", fun idx =>
      batchWriteBack (idx "colGet")),
    ("batchZeroIn", fun idx =>
      batchZeroIn (idx "ds9ArrZero"))]⟩

theorem batchSharedMod_noRand : batchSharedMod.NoRand := by
  unfold batchSharedMod batchSetup batchTeardown batchCopyIn batchWriteColHdr
    batchWriteBack batchZeroIn
  wram_no_rand

/-! ### 2. Simple-graph batch Lemma 4.2 module (`vizingBatchMod`) -/

/-- Non-recursive `Module String` for simple-graph batch Lemma 4.2 (`vizingBatch`,
`vizingBatchLoop`), calling `batchSharedMod`, `fanProgMod`, and `DS9` by name. -/
def vizingBatchMod : Module String :=
  ⟨[("vizingBatch", fun idx =>
      vizingBatchProg (idx "batchSetup") (idx "vizingBatchLoop") (idx "batchTeardown")),
    ("vizingBatchLoop", fun idx =>
      vizingBatchLoop (idx "colGet") (idx "vizingExtendEdge"))]⟩

theorem vizingBatchMod_noRand : vizingBatchMod.NoRand := by
  unfold vizingBatchMod vizingBatchProg vizingBatchLoop
  wram_no_rand

/-! ### 3. Shared `NoOracle` helpers for `DS9` leaf procedures -/

theorem noOracle_colGet {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colGet") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colGet") = false :=
    hP.notHash "colGet" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "colGet" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colGet, Stmt.DirectCalls] at hd)

theorem noOracle_colFirstEnd {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colFirstEnd") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colFirstEnd") = false :=
    hP.notHash "colFirstEnd" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "colFirstEnd" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colFirstEnd, Stmt.DirectCalls] at hd)

theorem noOracle_colOtherEnd {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colOtherEnd") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colOtherEnd") = false :=
    hP.notHash "colOtherEnd" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.det "colOtherEnd" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colOtherEnd, Stmt.DirectCalls] at hd)

theorem noOracle_vsetsInit {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "vsetsInit") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "vsetsInit") = false :=
    hP.notHash "vsetsInit" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.vsets "vsetsInit" _ (by simp [vsetsMod]; rfl))
    (fun h hd => by simp [vsetsInit, Stmt.DirectCalls] at hd)

theorem noOracle_ds9ArrZero {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "ds9ArrZero") := by
  have hnh : (rdictProcsOfIdx idx memSize kMin).isHash (idx "ds9ArrZero") = false :=
    hP.notHash "ds9ArrZero" (by decide)
  exact noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnh)
    (hP.dll "ds9ArrZero" _ (by simp [dllMod]; rfl))
    (fun h hd => by simp [arrZero, forRange, forUp, Stmt.DirectCalls] at hd)

theorem noOracle_colMissing {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colMissing") := by
  have hnhGet : (rdictProcsOfIdx idx memSize kMin).isHash (idx "idxSetGet") = false :=
    hP.notHash "idxSetGet" (by decide)
  have hnoGet : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetGet") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash hnhGet)
      (hP.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
      (fun h hd => by simp [idxSetGet, Stmt.DirectCalls] at hd)
  have hnhAny : (rdictProcsOfIdx idx memSize kMin).isHash (idx "vsetsAny") = false :=
    hP.notHash "vsetsAny" (by decide)
  have hnoAny : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "vsetsAny") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hnhAny)
      (hP.vsets "vsetsAny" _ (by simp [vsetsMod]; rfl))
      (fun h hd => by simp [vsetsAny, Stmt.DirectCalls] at hd; subst hd; exact hnoGet)
  have hnhMiss : (rdictProcsOfIdx idx memSize kMin).isHash (idx "colMissing") = false :=
    hP.notHash "colMissing" (by decide)
  exact noOracle_of_directCalls (rdictOracle_call_of_not_isHash hnhMiss)
    (hP.det "colMissing" _ (by simp [ds9DetMod]; rfl))
    (fun h hd => by simp [colMissing, Stmt.DirectCalls] at hd; subst hd; exact hnoAny)

/-! ### 4. Placement and verification of `batchSharedMod` -/

/-- Placement bundle for `batchSharedMod` together with `DS9Placed`. -/
structure BatchSharedPlaced (p : Program) (idx : String → ℕ) : Prop where
  shared : batchSharedMod.Placed p idx
  ds9 : DS9Placed p idx
  notHash : ∀ name ∈ batchSharedMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false

/-- Verified specifications of `batchSetup` and `batchTeardown` from `BatchSharedPlaced`. -/
structure BatchSharedSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) : Prop where
  setup : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "batchSetup")
    ((batchSetupSpec w).withCost fun (x, κ, _, _) _ => 1670 * x.es.length + 190 * κ + 1100)
  teardown : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "batchTeardown")
    ((batchTeardownSpec w).withCost fun (_, m, κ, _, _, _, _, _, _, _, _, _, _) _ =>
      990 * m + 100 * κ + 1050)

theorem batchShared_placed_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : BatchSharedPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    BatchSharedSpecs w p idx isPriv memSize kMin := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have hS := ds9_placed_specs hw hP.ds9 isPriv memSize kMin
  have hnh : ∀ nm ∈ batchSharedMod.names, dp.isHash (idx nm) = false := hP.notHash
  have hCopyIn_mp := batchCopyIn_meetsPriv (w := w)
    (hP.shared "batchCopyIn" _ (by simp [batchSharedMod]; rfl))
  have hCopyIn_no : p.NoOracle (rdictOracle w dp isPriv) (idx "batchCopyIn") :=
    noOracle_of_noCalls (rdictOracle_call_of_not_isHash (hnh "batchCopyIn" (by decide)))
      (hP.shared "batchCopyIn" _ (by simp [batchSharedMod]; rfl))
      (fun h hd => by simp [batchCopyIn, forRange, forUp, Stmt.DirectCalls] at hd)
  have hVSetInit_mp := vsetsInit_meetsPriv (w := w)
    (hP.ds9.vsets "vsetsInit" _ (by simp [vsetsMod]; rfl))
  have hWriteHdr_mp := batchWriteColHdr_meetsPriv (w := w)
    (hP.shared "batchWriteColHdr" _ (by simp [batchSharedMod]; rfl)) hVSetInit_mp
  have hWriteHdr_no : p.NoOracle (rdictOracle w dp isPriv) (idx "batchWriteColHdr") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hnh "batchWriteColHdr" (by decide)))
      (hP.shared "batchWriteColHdr" _ (by simp [batchSharedMod]; rfl))
      (fun h hd => by
        simp [batchWriteColHdr, Stmt.DirectCalls] at hd
        subst hd; exact noOracle_vsetsInit hP.ds9 isPriv memSize kMin)
  have hWriteBack_mp := batchWriteBack_meetsPriv (w := w)
    (hP.shared "batchWriteBack" _ (by simp [batchSharedMod]; rfl)) hS.colGet
  have hWriteBack_no : p.NoOracle (rdictOracle w dp isPriv) (idx "batchWriteBack") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hnh "batchWriteBack" (by decide)))
      (hP.shared "batchWriteBack" _ (by simp [batchSharedMod]; rfl))
      (fun h hd => by
        simp [batchWriteBack, forRange, forUp, Stmt.DirectCalls] at hd
        subst hd; exact noOracle_colGet hP.ds9 isPriv memSize kMin)
  have hZero_mp := arrZero_meetsPriv (w := w) (by omega)
    (hP.ds9.dll "ds9ArrZero" _ (by simp [dllMod]; rfl))
  have hZeroIn_mp := batchZeroIn_meetsPriv (w := w)
    (hP.shared "batchZeroIn" _ (by simp [batchSharedMod]; rfl)) hZero_mp
  have hZeroIn_no : p.NoOracle (rdictOracle w dp isPriv) (idx "batchZeroIn") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash (hnh "batchZeroIn" (by decide)))
      (hP.shared "batchZeroIn" _ (by simp [batchSharedMod]; rfl))
      (fun h hd => by
        simp [batchZeroIn, Stmt.DirectCalls] at hd
        subst hd; exact noOracle_ds9ArrZero hP.ds9 isPriv memSize kMin)
  refine ⟨?_, ?_⟩
  · exact batchSetup_omeets (dp := dp) (hnh "batchSetup" (by decide))
      (hP.shared "batchSetup" _ (by simp [batchSharedMod]; rfl)) isPriv
      (hCopyIn_mp.toOracle hCopyIn_no)
      (hWriteHdr_mp.toOracle hWriteHdr_no)
      hS.colInit
  · exact batchTeardown_omeets (dp := dp) (hnh "batchTeardown" (by decide))
      (hP.shared "batchTeardown" _ (by simp [batchSharedMod]; rfl)) isPriv
      (hWriteBack_mp.toOracle hWriteBack_no)
      hS.colClear
      (hZeroIn_mp.toOracle hZeroIn_no)

/-! ### 5. Placement and verification of `fanProgMod` + `vizingBatchMod` -/

/-- Instantiates `vizingExtendEdgeProg_omeets` from `DS9Placed` and `fanProgMod.Placed`. -/
theorem fanProgMod_vizingExtendEdge_omeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hDS9 : DS9Placed p idx) (hFan : fanProgMod.Placed p idx)
    (hNotHash : ∀ name ∈ fanProgMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false)
    (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingExtendEdge")
      ((vizingExtendEdgeSpec w).withCost fun x _ =>
        let (cfg, _, _, _, _, degBound) := x
        4000 * degBound + 3500 * min cfg.m cfg.n + 4200) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have hS := ds9_placed_specs hw hDS9 isPriv memSize kMin
  have hFirst := hS.colFirstEnd.toOracle (noOracle_colFirstEnd (w := w) hDS9 isPriv memSize kMin)
  have hOther := hS.colOtherEnd.toOracle (noOracle_colOtherEnd (w := w) hDS9 isPriv memSize kMin)
  have hMiss := hS.colMissing.toOracle (noOracle_colMissing (w := w) hDS9 isPriv memSize kMin)
  have hRot := rotateTrivialFanProg_omeets (w := w) (dp := dp)
    (hNotHash "rotateTrivialFan" (by decide))
    (hFan "rotateTrivialFan" _ (by simp [fanProgMod]; rfl)) isPriv hS.colSet
  have hVFan := vizingFanProg_omeets (w := w) (dp := dp)
    (hNotHash "vizingFan" (by decide))
    (hFan "vizingFan" _ (by simp [fanProgMod]; rfl)) isPriv hMiss hS.colEdgeOfColor hOther
  have hViz := vizingProg_omeets_deg_path (w := w) (dp := dp)
    (hNotHash "vizing" (by decide))
    (hFan "vizing" _ (by simp [fanProgMod]; rfl)) isPriv hS.colEdgeOfColor hS.altPathFlip hRot
  exact vizingExtendEdgeProg_omeets (w := w) (dp := dp)
    (hNotHash "vizingExtendEdge" (by decide))
    (hFan "vizingExtendEdge" _ (by simp [fanProgMod]; rfl)) isPriv
    hFirst hOther hMiss hVFan hViz

/-- Full placement bundle for simple-graph batch Lemma 4.2 (`vizingBatchMod`, `batchSharedMod`,
`fanProgMod`, and `DS9Placed`). -/
structure VizingBatchPlaced (p : Program) (idx : String → ℕ) : Prop where
  batch : vizingBatchMod.Placed p idx
  fan : fanProgMod.Placed p idx
  shared : BatchSharedPlaced p idx
  notHashBatch : ∀ name ∈ vizingBatchMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false
  notHashFan : ∀ name ∈ fanProgMod.names, (rdictProcsOfIdx idx).isHash (idx name) = false

/-- **Placed simple-graph batch Lemma 4.2 theorem (`vizingBatchMod_omeets`)**:
for any program `p` placing `vizingBatchMod`, `batchSharedMod`, `fanProgMod`, and `DS9Placed`,
any word size `w`, dictionary capacity `K`, and private region `isPriv`, `idx "vizingBatch"`
meets `vizingBatchOSpec K w` with cost
`simpleBatchCost n m Δ λ = 3100 * (m + 1) + λ * (4230 * (Δ + min m n + 1))`. -/
theorem vizingBatchMod_omeets {w K : ℕ} {p : Program} {idx : String → ℕ}
    (hP : VizingBatchPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "vizingBatch")
      ((vizingBatchOSpec K w).withCost fun x _ =>
        let G := EdgeGraph.ofEdgeList x.es x.hloop
        simpleBatchCost x.n x.es.length G.maxDeg
          (G.uncolored (colOfList x.es.length x.col)).card) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  by_cases hw : 16 < 2 ^ w
  · have hShared := batchShared_placed_specs hw hP.shared isPriv memSize kMin
    have hS := ds9_placed_specs hw hP.shared.ds9 isPriv memSize kMin
    have hExt := fanProgMod_vizingExtendEdge_omeets hw hP.shared.ds9 hP.fan hP.notHashFan
      isPriv memSize kMin
    have hLoop := vizingBatchLoop_omeets (dp := dp)
      (hP.notHashBatch "vizingBatchLoop" (by decide))
      (hP.batch "vizingBatchLoop" _ (by simp [vizingBatchMod]; rfl)) isPriv
      (hS.colGet.toOracle (noOracle_colGet (w := w) hP.shared.ds9 isPriv memSize kMin))
      hExt
    exact vizingBatchProg_omeets (dp := dp)
      (hP.notHashBatch "vizingBatch" (by decide))
      (hP.batch "vizingBatch" _ (by simp [vizingBatchMod]; rfl)) isPriv
      hShared.setup hLoop hShared.teardown
  · -- When `2 ^ w ≤ 16`, `simpleBatchWordBound ≥ 64 < 2 ^ w` is vacuous.
    have hO : (rdictOracle w dp isPriv).call (idx "vizingBatch") = none :=
      rdictOracle_call_of_not_isHash (hP.notHashBatch "vizingBatch" (by decide))
    unfold OMeets
    rw [hO]
    refine ⟨_, hP.batch "vizingBatch" _ (by simp [vizingBatchMod]; rfl), fun x args ds => ?_⟩
    intro st ds0 ω h hf c hpre
    obtain ⟨_, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨h1, _, c1, _, _, _, _, hbody, _⟩ := hpre'
    simp only [vizingBatchOSpec, Assn.iSup_apply] at hbody
    obtain ⟨_, _, _, _, _, hbody'⟩ := hbody
    simp only [mul_assoc] at hbody'
    obtain ⟨⟨_, _, _, _, _, _, hwb⟩, _⟩ := Assn.pure_mul_apply.mp hbody'
    unfold simpleBatchWordBound at hwb
    omega

/-! ### 6. Standalone linked program: non-vacuity and native non-recursion -/

/-- Standalone list of modules for simple-graph batch Lemma 4.2. -/
def vizingBatchStandaloneMods : List (Module String) :=
  [vizingBatchMod, batchSharedMod, fanProgMod] ++ ds9Mods

/-- Standalone linked program placing `vizingBatchMod`, `batchSharedMod`, `fanProgMod`, and `ds9Mods`. -/
def vizingBatchStandaloneProg : Program := link vizingBatchStandaloneMods

/-- Index map of `vizingBatchStandaloneProg`. -/
def vizingBatchStandaloneIdx : String → ℕ := linkIndex vizingBatchStandaloneMods

private lemma batch_linkNames_append {ι : Type} (ms₁ ms₂ : List (Module ι)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  induction ms₁ with
  | nil => rfl
  | cons m rest ih =>
    simp only [List.cons_append, linkNames, linkProcs_cons, List.map_append] at ih ⊢
    rw [List.append_assoc]
    exact congrArg (m.names ++ ·) ih

theorem vizingBatchStandaloneMods_nodup : (linkNames vizingBatchStandaloneMods).Nodup := by
  rw [vizingBatchStandaloneMods, batch_linkNames_append, List.nodup_append]
  refine ⟨nodup_of_check (by decide), ds9Mods_nodup, ?_⟩
  intro x hx y hy hxy
  subst hxy
  have hall : (linkNames [vizingBatchMod, batchSharedMod, fanProgMod]).all
      (fun s => decide (s ∉ linkNames ds9Mods)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hall x hx) hy

private lemma batch_linkIndex_ne_of_ne {ι : Type} [DecidableEq ι] {ms : List (Module ι)}
    {a b : ι} (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  dsimp only [linkIndex] at heq
  apply hne
  have h1 : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = a :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have h2 : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = b :=
    List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  rw [← h1, ← h2]
  simp only [heq]

theorem vizingBatchStandalone_placed :
    VizingBatchPlaced vizingBatchStandaloneProg vizingBatchStandaloneIdx := by
  have hnd := vizingBatchStandaloneMods_nodup
  have hrew : vizingBatchStandaloneMods =
      ([vizingBatchMod, batchSharedMod, fanProgMod] ++ ds9CoreMods) ++ [rdictStubMod] := by
    simp [vizingBatchStandaloneMods, ds9Mods]
  have hnd_split : (linkNames ([vizingBatchMod, batchSharedMod, fanProgMod] ++ ds9CoreMods) ++
      linkNames [rdictStubMod]).Nodup := by
    rwa [hrew, batch_linkNames_append] at hnd
  have hdisj := (List.nodup_append.mp hnd_split).2.2
  have hmem_of_core : ∀ nm ∈ linkNames ([vizingBatchMod, batchSharedMod, fanProgMod] ++ ds9CoreMods),
      nm ∈ linkNames vizingBatchStandaloneMods := by
    intro nm hnm
    rw [hrew, batch_linkNames_append, List.mem_append]; exact Or.inl hnm
  have hr_mem : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      r ∈ linkNames vizingBatchStandaloneMods := by
    intro r hr
    rw [hrew, batch_linkNames_append, List.mem_append]
    right; simpa [linkNames, linkProcs, rdictStubMod] using hr
  have hnotHash_core : ∀ nm ∈ linkNames ([vizingBatchMod, batchSharedMod, fanProgMod] ++ ds9CoreMods),
      (rdictProcsOfIdx vizingBatchStandaloneIdx).isHash (vizingBatchStandaloneIdx nm) = false := by
    intro nm hnm
    have hne : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
        vizingBatchStandaloneIdx nm ≠ vizingBatchStandaloneIdx r := by
      intro r hr
      refine batch_linkIndex_ne_of_ne (ms := vizingBatchStandaloneMods) (hmem_of_core nm hnm) (hr_mem r hr) ?_
      intro heq; subst heq
      exact hdisj nm hnm nm (by simpa [linkNames, linkProcs, rdictStubMod] using hr) rfl
    simp only [RDictProcs.isHash, rdictProcsOfIdx, Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    exact ⟨⟨⟨⟨hne "rdictInit" (by simp), hne "rdictLookup" (by simp)⟩,
      hne "rdictInsert" (by simp)⟩, hne "rdictDelete" (by simp)⟩, hne "rdictClear" (by simp)⟩
  have hDS9 : DS9Placed vizingBatchStandaloneProg vizingBatchStandaloneIdx := by
    refine ⟨
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      link_placed hnd (by simp [vizingBatchStandaloneMods, ds9Mods, ds9CoreMods]),
      ?_, ?_⟩
    · have hne : ∀ a b, a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
          b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] → a ≠ b →
          vizingBatchStandaloneIdx a ≠ vizingBatchStandaloneIdx b :=
        fun a b ha hb hab => batch_linkIndex_ne_of_ne (ms := vizingBatchStandaloneMods) (hr_mem a ha) (hr_mem b hb) hab
      dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
      exact ⟨hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide),
        hne _ _ (by simp) (by simp) (by decide), hne _ _ (by simp) (by simp) (by decide)⟩
    · intro nm hnm
      exact hnotHash_core nm (by rw [batch_linkNames_append, List.mem_append]; exact Or.inr hnm)
  have hmem_head : ∀ {m : Module String} {ms : List (Module String)} {nm : String},
      nm ∈ m.names → nm ∈ linkNames (m :: ms) := fun h => by
    rw [linkNames, linkProcs_cons, List.map_append, List.mem_append]; exact Or.inl h
  have hmem_tail : ∀ {m : Module String} {ms : List (Module String)} {nm : String},
      nm ∈ linkNames ms → nm ∈ linkNames (m :: ms) := fun h => by
    rw [linkNames, linkProcs_cons, List.map_append, List.mem_append]; exact Or.inr h
  refine ⟨
    link_placed hnd (by simp [vizingBatchStandaloneMods]),
    link_placed hnd (by simp [vizingBatchStandaloneMods]),
    ⟨link_placed hnd (by simp [vizingBatchStandaloneMods]), hDS9, fun nm hnm =>
      hnotHash_core nm (hmem_tail (hmem_head hnm))⟩,
    fun nm hnm => hnotHash_core nm (hmem_head hnm),
    fun nm hnm => hnotHash_core nm (hmem_tail (hmem_tail (hmem_head hnm)))⟩

end Vizing.BatchProg
