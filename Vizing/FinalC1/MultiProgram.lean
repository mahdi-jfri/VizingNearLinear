module

public import Vizing.FinalC1.CommonMods
public import Vizing.FinalC1.BatchBridges
public import Vizing.FinalC1.ExtendBridges

/-!
# Linked WordRAM Program for Corollary C.1, Part 2 (`Vizing/FinalC1/MultiProgram.lean`)

Assembles one fixed 459-procedure WordRAM program `corC1MultiProg` (procedure `0` =
`"corC1MultiMain"`, sole guarded recursive procedure `"multiEulerColor"` at index `2`) for
Corollary C.1, part 2 (`SmallDegreeMultigraphEdgeColoringStatement`, loopless multigraphs without
isolated vertices, `Δ + μ` colors, `O(m log Δ)` time, `linearWordSize`), organized into four
balanced topological blocks (each ≤ 128 procedures):

1. **Block 0 (`corC1MultiHeadMods c`, 112 procedures):**
   `appCMultiEntryMod` (0), `appCOpenDictMod c` (1), `multiEulerColorMod "multiExtendTo"` (2),
   `appCMultiStageMod`, `appCHelpersMod`, `sec10BaseMod`, `graphMod`,
   `multiExtendToMod corC1MultiExtProgCfg "multiConstructUFans" "colorUFansExtend"`, and
   `MSVAProg.msvaMod`.
2. **Block 1 (`corC1MultiBatchFanMods`, 112 procedures):**
   `multiConstructAllMods` (78 multigraph `Construct-U-Fans` procedures: `multiConstructProgMod`
   and `multiConstructSec7DepsMod`), `multiVizingBatchMod`, `batchSharedMod`, `multiFanProgMod`,
   `multiFanProgUMod`, `multiFanCommonMod`, and `fanCommonMod`.
3. **Block 2 (`sec8CoreMods`, 128 procedures):** `sec8Mod`, `ds9CoreMods`, `sec8Pow2LeafMod`.
4. **Block 3 (`corC1TailMods`, 107 procedures):** `bitLengthLeafMod` and `rdictModules`.

Certifies `corC1MultiLayout : CorC1MultiLayout`, `corC1MultiGuarded : CorC1MultiGuarded`,
`corC1Multi_extendToPlaced`, `corC1Multi_multiConstructPlaced`, `corC1Multi_sec8Placed`,
`corC1Multi_vizingBatchPlaced`, `corC1Multi_rdictModules_placed`, `corC1Multi_noClear_*`, and
`corC1Multi_noInit_ext`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std WordRAM.Derec
open Vizing Vizing.DS9 Vizing.FanProg Vizing.BatchProg Vizing.Sec8Prog Vizing.MultiConstructProg
open Vizing.ExtendProg Vizing.DictWrap Vizing.AppCProg Vizing.Final11

namespace Vizing.FinalC1

/-! ### 1. Four-block module layout and `corC1MultiProg` -/

/-- Fixed multigraph `Extend-To` configuration for Corollary C.1 part 2. -/
abbrev corC1MultiExtCfg : MultiExtendToGenCfg :=
  corC1MultiExtProgCfg.toMultiExtendToGenCfg

/-- Block 0 tail modules after `corC1MultiMain` (0), `appCOpenDict` (1), and
`multiEulerColor` (2). -/
def corC1MultiHeadTopMods : List (Module String) :=
  [appCMultiStageMod multiBatchAppCCfg.vertArrays "multiExtendTo" "multiVizingBatch",
   appCHelpersMod,
   sec10BaseMod,
   graphMod,
   multiExtendToMod corC1MultiExtProgCfg "multiConstructUFans" "colorUFansExtend",
   MSVAProg.msvaMod]

/-- Block 0: entry, dictionary opener, Multi-Euler-Color, Stages 2–3, helpers, multigraph
`Extend-To`, MSVA (112 procs). -/
def corC1MultiHeadMods (c : ℕ) : List (Module String) :=
  appCMultiEntryMod corC1MultiExtCfg.toExtendToCfg.vertArrays multiBatchAppCCfg.vertArrays
    "multiVizingBatch" ::
  appCOpenDictMod c corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg rdictKMin "rdictInit" ::
  multiEulerColorMod "multiExtendTo" ::
  corC1MultiHeadTopMods

/-- Block 1: multigraph `Construct-U-Fans` (`multiConstructAllMods`, 78 procs), batch Vizing, and
multigraph fan modules (112 procs total). -/
def corC1MultiBatchFanMods : List (Module String) :=
  multiConstructAllMods ++
  [multiVizingBatchMod,
   batchSharedMod,
   multiFanProgMod,
   multiFanProgUMod,
   multiFanCommonMod,
   fanCommonMod]

/-- Full four-block module list for multigraph Corollary C.1 (459 procedures). -/
def corC1MultiMods (c : ℕ) : List (Module String) :=
  corC1FullMods4 (corC1MultiHeadMods c) corC1MultiBatchFanMods

/-- Linked multigraph Corollary C.1 program at compile-time word-size constant `c`. -/
def corC1MultiProgAt (c : ℕ) : Program :=
  link (corC1MultiMods c)

/-- Procedure-name index map of `corC1MultiMods c` (independent of `c`). -/
def corC1MultiIdx : String → ℕ :=
  linkIndex (corC1MultiMods 0)

theorem linkNames_corC1MultiHeadMods (c : ℕ) :
    linkNames (corC1MultiHeadMods c) = linkNames (corC1MultiHeadMods 0) := rfl

theorem linkNames_corC1MultiMods (c : ℕ) :
    linkNames (corC1MultiMods c) = linkNames (corC1MultiMods 0) := rfl

theorem linkIndex_corC1MultiMods (c : ℕ) :
    linkIndex (corC1MultiMods c) = corC1MultiIdx := rfl

/-- Dictionary entry-point descriptor for `corC1MultiProg` (`memSize = rdictMemSize`,
`kMin = rdictKMin = 2 ^ 69`). -/
def corC1MultiDP : RDictProcs :=
  rdictProcsOf corC1MultiIdx

private theorem rdictProcsOf_fInit_eq' (idx : String → ℕ) : (rdictProcsOf idx).fInit = idx "rdictInit" := rfl
private theorem rdictProcsOf_fClear_eq' (idx : String → ℕ) : (rdictProcsOf idx).fClear = idx "rdictClear" := rfl
private theorem rdictProcsOf_kMin_eq' (idx : String → ℕ) : (rdictProcsOf idx).kMin = rdictKMin := rfl

theorem corC1MultiDP_fInit : corC1MultiDP.fInit = corC1MultiIdx "rdictInit" :=
  rdictProcsOf_fInit_eq' corC1MultiIdx

theorem corC1MultiDP_fClear : corC1MultiDP.fClear = corC1MultiIdx "rdictClear" :=
  rdictProcsOf_fClear_eq' corC1MultiIdx

theorem corC1MultiDP_kMin : corC1MultiDP.kMin = rdictKMin :=
  rdictProcsOf_kMin_eq' corC1MultiIdx

/-! ### 2. Breaking the `derecMinC` / `cProg` circularity -/

private theorem appCOpenDictProg_stmtLen_eq' (c₁ c₂ sN sM sC dC kMin log2P initP : ℕ) :
    stmtLen (appCOpenDictProg c₁ sN sM sC dC kMin log2P initP) =
    stmtLen (appCOpenDictProg c₂ sN sM sC dC kMin log2P initP) := rfl

private theorem appCOpenDictProg_stmtRegBound_eq' (c₁ c₂ sN sM sC dC kMin log2P initP : ℕ) :
    stmtRegBound (appCOpenDictProg c₁ sN sM sC dC kMin log2P initP) =
    stmtRegBound (appCOpenDictProg c₂ sN sM sC dC kMin log2P initP) := rfl

/-- `derecMinC (corC1MultiProgAt c)` is independent of the `.const` literal `c` embedded in
`appCOpenDictProg`, breaking any circularity when choosing `corC1MultiCProg`. -/
theorem derecMinC_corC1MultiProgAt (c : ℕ) :
    derecMinC (corC1MultiProgAt c) = derecMinC (corC1MultiProgAt 0) := by
  let tailMods : List (Module String) :=
    multiEulerColorMod "multiExtendTo" :: corC1MultiHeadTopMods ++ corC1MultiBatchFanMods ++
      sec8CoreMods ++ corC1TailMods
  have hprocs : ∀ k, (corC1MultiProgAt k).procs =
      corC1MultiMainProg corC1MultiExtCfg.toExtendToCfg.vertArrays multiBatchAppCCfg.vertArrays
        (corC1MultiIdx "appCInitRange") (corC1MultiIdx "appCOpenDict")
        (corC1MultiIdx "multiEulerColor") (corC1MultiIdx "subMaxDeg")
        (corC1MultiIdx "multiLemmaC2") (corC1MultiIdx "multiLemmaC4")
        (corC1MultiIdx "multiVizingBatch") (corC1MultiIdx "writeOutput") ::
      appCOpenDictProg k
        (appCArenaSlopeN corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCArenaSlopeM corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCArenaConst corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCDictCapConst corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        rdictKMin (corC1MultiIdx "log2Word") (corC1MultiIdx "rdictInit") ::
      (linkProcs tailMods).map (fun nb => nb.2 corC1MultiIdx) := by
    intro k
    change (linkProcs (corC1MultiMods k)).map (fun nb => nb.2 (linkIndex (corC1MultiMods k))) = _
    rw [linkIndex_corC1MultiMods k]
    rfl
  have hlen : (corC1MultiProgAt c).procs.length = (corC1MultiProgAt 0).procs.length := by
    rw [hprocs c, hprocs 0]; rfl
  have hcomp : (compileProg (corC1MultiProgAt c)).length =
      (compileProg (corC1MultiProgAt 0)).length := by
    simp only [compileProg, compileProcsAux_length]
    rw [hprocs c, hprocs 0]
    simp only [List.map_cons, List.sum_cons, procLen]
    rw [appCOpenDictProg_stmtLen_eq' (c₁ := c) (c₂ := 0)]
  have hreg : progRegBound (corC1MultiProgAt c) = progRegBound (corC1MultiProgAt 0) := by
    unfold progRegBound
    rw [hprocs c, hprocs 0]
    -- `rw`, not `simp only`: `simp only` would leave `List.foldr_cons` to the kernel's
    -- definitional unfolding, and some kernels then evaluate the whole program.
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons]
    rw [appCOpenDictProg_stmtRegBound_eq' (c₁ := c) (c₂ := 0)]
  unfold derecMinC
  rw [hlen, hcomp, hreg]

/-- Fixed linear-word-size constant compiled into `corC1MultiProg`, covering both
`appCLinearWordC` and `derecMinC corC1MultiProg`. -/
def corC1MultiCProg : ℕ :=
  max (appCLinearWordC corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg rdictKMin)
      (derecMinC (corC1MultiProgAt 0))

/-- The linked WordRAM program for Corollary C.1 part 2 (procedure `0` = `corC1MultiMain`). -/
def corC1MultiProg : Program :=
  corC1MultiProgAt corC1MultiCProg

theorem corC1MultiCProg_ge_space :
    appCLinearWordC corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg rdictKMin ≤
      corC1MultiCProg :=
  le_max_left _ _

theorem corC1MultiCProg_ge_derec : derecMinC corC1MultiProg ≤ corC1MultiCProg := by
  unfold corC1MultiProg
  rw [derecMinC_corC1MultiProgAt]
  exact le_max_right _ _

/-! ### 3. Distinct procedure names and module placement -/

theorem corC1MultiHeadMods0_nodup : (linkNames (corC1MultiHeadMods 0)).Nodup :=
  nodup_of_check16 (by decide)

theorem corC1MultiBatchFanMods_nodup : (linkNames corC1MultiBatchFanMods).Nodup :=
  nodup_of_check16 (by decide)

private theorem disjoint_mHead_mBatch :
    ∀ a ∈ linkNames (corC1MultiHeadMods 0), ∀ b ∈ linkNames corC1MultiBatchFanMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_mHead_sec8 :
    ∀ a ∈ linkNames (corC1MultiHeadMods 0), ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_mBatch_sec8 :
    ∀ a ∈ linkNames corC1MultiBatchFanMods, ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_mHead_tail :
    ∀ a ∈ linkNames (corC1MultiHeadMods 0), ∀ b ∈ linkNames corC1TailMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_mBatch_tail :
    ∀ a ∈ linkNames corC1MultiBatchFanMods, ∀ b ∈ linkNames corC1TailMods, a ≠ b :=
  disjoint_of_check16 (by decide)

theorem corC1MultiMods0_nodup : (linkNames (corC1MultiMods 0)).Nodup :=
  corC1_nodup4 corC1MultiHeadMods0_nodup corC1MultiBatchFanMods_nodup
    disjoint_mHead_mBatch disjoint_mHead_sec8 disjoint_mBatch_sec8
    disjoint_mHead_tail disjoint_mBatch_tail

theorem corC1MultiMods_nodup : (linkNames (corC1MultiMods corC1MultiCProg)).Nodup := by
  rw [linkNames_corC1MultiMods]
  exact corC1MultiMods0_nodup

theorem corC1Multi_placed_of_mem {M : Module String}
    (hM : M ∈ corC1MultiMods corC1MultiCProg) :
    M.Placed corC1MultiProg corC1MultiIdx := by
  have h := link_placed corC1MultiMods_nodup hM
  rw [linkIndex_corC1MultiMods] at h
  exact h

theorem corC1Multi_placed_of_headTop {M : Module String} (hM : M ∈ corC1MultiHeadTopMods) :
    M.Placed corC1MultiProg corC1MultiIdx :=
  corC1Multi_placed_of_mem (by
    simp only [corC1MultiMods, corC1FullMods4, corC1MultiHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hM))))))

theorem corC1Multi_placed_of_batchFan {M : Module String} (hM : M ∈ corC1MultiBatchFanMods) :
    M.Placed corC1MultiProg corC1MultiIdx :=
  corC1Multi_placed_of_mem (by
    simp only [corC1MultiMods, corC1FullMods4, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hM)))

theorem corC1Multi_rdictModules_placed :
    ∀ m ∈ rdictModules, m.Placed corC1MultiProg corC1MultiIdx := by
  have h := corC1_rdictModules_placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
    (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
    corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
  exact h

/-! ### 4. Placed callee bundles (`DS9Placed`, `Sec8Placed`, `MultiConstructPlaced`,
`MultiExtendToPlaced`, `MultiVizingBatchPlaced`, `CorC1MultiLayout`) -/

private theorem multi_notHash_b0 {s : String} (hs : s ∈ linkNames (corC1MultiHeadMods 0)) :
    (rdictProcsOfIdx corC1MultiIdx).isHash (corC1MultiIdx s) = false :=
  corC1_notHash4_of_mem_b0 disjoint_mHead_tail hs

private theorem multi_notHash_b1 {s : String} (hs : s ∈ linkNames corC1MultiBatchFanMods) :
    (rdictProcsOfIdx corC1MultiIdx).isHash (corC1MultiIdx s) = false :=
  corC1_notHash4_of_mem_b1 disjoint_mBatch_tail hs

theorem corC1Multi_ds9Placed : DS9Placed corC1MultiProg corC1MultiIdx := by
  have h := corC1_ds9Placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
    (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
    corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
  exact h

theorem corC1Multi_sec8Placed : Sec8Placed corC1MultiProg corC1MultiIdx := by
  have h := corC1_sec8Placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
    (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
    corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
  exact h

theorem corC1Multi_extendToPlaced :
    MultiExtendToPlaced corC1MultiExtProgCfg "multiConstructUFans" "colorUFansExtend"
      corC1MultiProg corC1MultiIdx := by
  have hsub : (multiExtendToMod corC1MultiExtProgCfg "multiConstructUFans" "colorUFansExtend").names.all
      (fun s => decide (s ∈ linkNames (corC1MultiHeadMods 0))) = true := by decide
  exact {
    ds9 := corC1Multi_ds9Placed
    ext := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
    notHash := fun nm b hmem =>
      multi_notHash_b0 (of_decide_eq_true (List.all_eq_true.mp hsub nm
        (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩)))
  }

theorem corC1Multi_multiConstructPlaced :
    MultiConstructPlaced corC1MultiProg corC1MultiIdx := by
  have hmc : multiConstructProgMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hs7 : multiConstructSec7DepsMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hfu : multiFanProgUMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hfmc : multiFanCommonMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hfc : fanCommonMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  exact {
    mc := corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    s7 := corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    fanMultiU := corC1Multi_placed_of_batchFan
      (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    fanMultiCommon := corC1Multi_placed_of_batchFan
      (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    fanCommon := corC1Multi_placed_of_batchFan
      (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    ds9 := corC1Multi_ds9Placed
    notHashMC := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hmc nm hm))
    notHashS7 := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hs7 nm hm))
    notHashFanMultiU := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfu nm hm))
    notHashFanMultiCommon := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfmc nm hm))
    notHashFanCommon := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfc nm hm))
  }

theorem corC1Multi_vizingBatchPlaced :
    MultiVizingBatchPlaced corC1MultiProg corC1MultiIdx := by
  have hvb : multiVizingBatchMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hbs : batchSharedMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hmf : multiFanProgMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hmc : multiFanCommonMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  have hfc : fanCommonMod.names.all
      (fun s => decide (s ∈ linkNames corC1MultiBatchFanMods)) = true := by decide
  exact {
    batch := corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
    fan := MultiFanProcsPlaced.of_multiFanProgMod
      (corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods]))
      (corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods]))
      (corC1Multi_placed_of_batchFan (by simp [corC1MultiBatchFanMods, multiConstructAllMods]))
      (fun nm hm => multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hmf nm hm)))
      (fun nm hm => multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hmc nm hm)))
      (fun nm hm => multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfc nm hm)))
    shared := {
      shared := corC1Multi_placed_of_batchFan
        (by simp [corC1MultiBatchFanMods, multiConstructAllMods])
      ds9 := corC1Multi_ds9Placed
      notHash := fun nm hm =>
        multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hbs nm hm))
    }
    notHashBatch := fun nm hm =>
      multi_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hvb nm hm))
  }

theorem corC1Multi_hNotHash :
    ∀ name ∈ corC1MultiNonDictNames, corC1MultiDP.isHash (corC1MultiIdx name) = false := by
  have hall : corC1MultiNonDictNames.all (fun s =>
      decide (s ∈ linkNames (corC1MultiHeadMods 0)) ||
      decide (s ∈ linkNames sec8CoreMods) ||
      decide (s = "fill") ||
      decide (s = "bitLength")) = true := by decide
  intro name hm
  change (rdictProcsOfIdx corC1MultiIdx rdictMemSize rdictKMin).isHash (corC1MultiIdx name) = false
  have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall name hm)
  rcases hor with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact corC1_notHash4_of_mem_b0 disjoint_mHead_tail (of_decide_eq_true h1)
          rdictMemSize rdictKMin
      · exact corC1_notHash4_of_mem_sec8 (of_decide_eq_true h2) rdictMemSize rdictKMin
    · have heq : name = "fill" := of_decide_eq_true h3
      subst heq
      exact corC1_notHash4_fill rdictMemSize rdictKMin
  · have heq : name = "bitLength" := of_decide_eq_true h4
    subst heq
    exact corC1_notHash4_bitLength rdictMemSize rdictKMin

/-- Complete `CorC1MultiLayout` for `corC1MultiProg`. -/
def corC1MultiLayout : CorC1MultiLayout where
  cfg := corC1MultiExtCfg
  vCfg := multiBatchAppCCfg
  cProg := corC1MultiCProg
  dp := corC1MultiDP
  p := corC1MultiProg
  idx := corC1MultiIdx
  multiExtName := "multiExtendTo"
  multiVizingBatchName := "multiVizingBatch"
  rdictInitName := "rdictInit"
  hidx0 := rfl
  hrdictInit := corC1MultiDP_fInit.symm
  hcProg_space := corC1MultiCProg_ge_space
  hcProg_derec := corC1MultiCProg_ge_derec
  hentryMod := corC1Multi_placed_of_mem (by
    simp only [corC1MultiMods, corC1FullMods4, corC1MultiHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inl trivial))))
  hopenMod := by
    rw [corC1MultiDP_kMin]
    exact corC1Multi_placed_of_mem (by
      simp only [corC1MultiMods, corC1FullMods4, corC1MultiHeadMods, List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial)))))
  heulerMod := corC1Multi_placed_of_mem (by
    simp only [corC1MultiMods, corC1FullMods4, corC1MultiHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl trivial))))))
  hstageMod := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
  hhelpersMod := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
  hsec10Mod := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
  hgraphMod := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
  harrayMod := by
    have h := corC1_arrayMod_placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
      (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
      corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
    exact h
  hmsvaMod := corC1Multi_placed_of_headTop (by simp [corC1MultiHeadTopMods])
  hmsvaLeafMod := by
    have h := corC1_msvaLeafMod_placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
      (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
      corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
    exact h
  hidxInit := by
    have h := corC1_idxSetInit_placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
      (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
      corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
    exact h
  hidxInsert := by
    have h := corC1_idxSetInsert_placed4 (ms0 := corC1MultiHeadMods corC1MultiCProg)
      (ms1 := corC1MultiBatchFanMods) corC1MultiMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1MultiHeadMods corC1MultiCProg) corC1MultiBatchFanMods) =
      corC1MultiIdx from linkIndex_corC1MultiMods corC1MultiCProg] at h
    exact h
  hNotHash := corC1Multi_hNotHash

/-! ### 5. Single-pass static call-graph certificates (`CorC1MultiGuarded`, `hNoClear`, `hNoInit`) -/

private def mb0Names : List String := linkNames (corC1MultiHeadMods 0)
private def mb1Names : List String := linkNames corC1MultiBatchFanMods
private def mb2Names : List String := linkNames sec8CoreMods
private def mb3Names : List String := linkNames corC1TailMods

private theorem mb0Names_len : mb0Names.length = 112 := by
  simp only [mb0Names, corC1MultiHeadMods, corC1MultiHeadTopMods, linkNames_cons_len]
  decide

private theorem mb1Names_len : mb1Names.length = 112 := by
  simp only [mb1Names, corC1MultiBatchFanMods, multiConstructAllMods, List.cons_append,
    List.nil_append, linkNames_cons_len]
  decide

private theorem mb2Names_len : mb2Names.length = 128 := sec8CoreMods_names_len
private theorem mb3Names_len : mb3Names.length = 107 := corC1TailMods_names_len

private theorem linkNames_mMods0_eq :
    linkNames (corC1MultiMods 0) = mb0Names ++ mb1Names ++ mb2Names ++ mb3Names := by
  simp [corC1MultiMods, corC1FullMods4, mb0Names, mb1Names, mb2Names, mb3Names, linkNames_append_mod]

private theorem mIdx_eq_fast4 :
    corC1MultiIdx =
      fastLookup4 (buildIdxBucketsAux 0 mb0Names) (buildIdxBucketsAux 112 mb1Names)
        (buildIdxBucketsAux 224 mb2Names) (buildIdxBucketsAux 352 mb3Names) 459 := by
  have hnd : (mb0Names ++ mb1Names ++ mb2Names ++ mb3Names).Nodup :=
    linkNames_mMods0_eq ▸ corC1MultiMods0_nodup
  have h := fastLookup4_eq_idxOf hnd
  rw [mb0Names_len, mb1Names_len, mb2Names_len] at h
  have htot : (mb0Names ++ mb1Names ++ mb2Names ++ mb3Names).length = 459 := by
    simp [List.length_append, mb0Names_len, mb1Names_len, mb2Names_len, mb3Names_len]
  rw [htot, ← linkNames_mMods0_eq] at h
  exact h.symm

/-- Single batched lookup of all key procedure indices for `MultiProgram.lean`. -/
private theorem mIdx_key_eqs :
    corC1MultiIdx "appCOpenDict" = 1 ∧
    corC1MultiIdx "multiEulerColor" = 2 ∧
    corC1MultiIdx "rdictInit" = 353 ∧
    corC1MultiIdx "rdictClear" = 357 ∧
    1 < corC1MultiIdx "log2Word" ∧
    0 < corC1MultiIdx "appCInitRange" ∧
    0 < corC1MultiIdx "multiLemmaC2" ∧
    0 < corC1MultiIdx "multiLemmaC4" ∧
    0 < corC1MultiIdx "writeOutput" ∧
    2 < corC1MultiIdx "subMaxDeg" ∧
    2 < corC1MultiIdx "subMaxMult" ∧
    2 < corC1MultiIdx "baseCaseColor" ∧
    2 < corC1MultiIdx "eulerPrepPart" ∧
    2 < corC1MultiIdx "eulerPostComb" ∧
    3 ≤ corC1MultiIdx "multiExtendTo" ∧ corC1MultiIdx "multiExtendTo" < 353 ∧
    3 ≤ corC1MultiIdx "multiVizingBatch" ∧ corC1MultiIdx "multiVizingBatch" < 353 := by
  rw [mIdx_eq_fast4]; decide

private def mCheckSliceGuard (off : ℕ) (ps : List (String × Body String)) : Bool :=
  let bk0 := buildIdxBucketsAux 0 mb0Names
  let bk1 := buildIdxBucketsAux 112 mb1Names
  let bk2 := buildIdxBucketsAux 224 mb2Names
  let bk3 := buildIdxBucketsAux 352 mb3Names
  checkProcsGuard (fastLookup4 bk0 bk1 bk2 bk3 459) 353 357 off ps

private theorem mCheckSliceGuard_sound {off : ℕ} {ps : List (String × Body String)}
    (h : mCheckSliceGuard off ps = true) :
    ∀ k (hk : k < ps.length),
      (∀ g, (ps[k].2 corC1MultiIdx).Calls g → off + k < g) ∧
      (∀ g, (ps[k].2 corC1MultiIdx).DirectCalls g → g ≠ 353 ∧ g ≠ 357) := by
  rw [mCheckSliceGuard, ← mIdx_eq_fast4] at h
  exact checkProcsGuard_sound h

private theorem mSlice_cover {ps : List (String × Body String)} {base lo len : ℕ}
    (h : mCheckSliceGuard (base + lo) ((ps.drop lo).take len) = true)
    {k : ℕ} (hk : k < ps.length) (hlo : lo ≤ k) (hhi : k < lo + len) :
    (∀ g, (ps[k].2 corC1MultiIdx).Calls g → base + k < g) ∧
    (∀ g, (ps[k].2 corC1MultiIdx).DirectCalls g → g ≠ 353 ∧ g ≠ 357) := by
  have hsub_len : k - lo < ((ps.drop lo).take len).length := by
    simp [List.length_take, List.length_drop]; omega
  have hget : ((ps.drop lo).take len)[k - lo]'hsub_len = ps[k]'hk := by
    simp [List.getElem_take, List.getElem_drop, show lo + (k - lo) = k by omega]
  have hs := mCheckSliceGuard_sound h (k - lo) hsub_len
  rw [hget] at hs
  exact ⟨fun g hg => by have := hs.1 g hg; omega, hs.2⟩

private def mb0Procs : List (String × Body String) := linkProcs (corC1MultiHeadMods 0)
private def mb1Procs : List (String × Body String) := linkProcs corC1MultiBatchFanMods
private def mb2Procs : List (String × Body String) := linkProcs sec8CoreMods
private def mb3Procs : List (String × Body String) := linkProcs corC1TailMods

private theorem mb0Procs_len : mb0Procs.length = 112 := (List.length_map _).symm.trans mb0Names_len
private theorem mb1Procs_len : mb1Procs.length = 112 := (List.length_map _).symm.trans mb1Names_len
private theorem mb2Procs_len : mb2Procs.length = 128 := (List.length_map _).symm.trans mb2Names_len
private theorem mb3Procs_len : mb3Procs.length = 107 := (List.length_map _).symm.trans mb3Names_len

-- Block 0 (`corC1MultiHeadMods 0`, indices 3..111)
private theorem mGuard_b0_3_30 : mCheckSliceGuard 3 ((mb0Procs.drop 3).take 27) = true := by decide
private theorem mGuard_b0_30_65 : mCheckSliceGuard 30 ((mb0Procs.drop 30).take 35) = true := by decide
private theorem mGuard_b0_65_90 : mCheckSliceGuard 65 ((mb0Procs.drop 65).take 25) = true := by decide
private theorem mGuard_b0_90_112 : mCheckSliceGuard 90 ((mb0Procs.drop 90).take 22) = true := by decide

-- Block 1 (`corC1MultiBatchFanMods`, indices 112..223)
private theorem mGuard_b1_0_18 : mCheckSliceGuard 112 ((mb1Procs.drop 0).take 18) = true := by decide
private theorem mGuard_b1_18_36 : mCheckSliceGuard 130 ((mb1Procs.drop 18).take 18) = true := by decide
private theorem mGuard_b1_36_54 : mCheckSliceGuard 148 ((mb1Procs.drop 36).take 18) = true := by decide
private theorem mGuard_b1_54_72 : mCheckSliceGuard 166 ((mb1Procs.drop 54).take 18) = true := by decide
private theorem mGuard_b1_72_92 : mCheckSliceGuard 184 ((mb1Procs.drop 72).take 20) = true := by decide
private theorem mGuard_b1_92_112 : mCheckSliceGuard 204 ((mb1Procs.drop 92).take 20) = true := by decide

-- Block 2 (`sec8CoreMods`, indices 224..351)
private theorem mGuard_b2_0_44 : mCheckSliceGuard 224 ((mb2Procs.drop 0).take 44) = true := by decide
private theorem mGuard_b2_44_88 : mCheckSliceGuard 268 ((mb2Procs.drop 44).take 44) = true := by decide
private theorem mGuard_b2_88_128 : mCheckSliceGuard 312 ((mb2Procs.drop 88).take 40) = true := by decide

-- Block 3 (`corC1TailMods`, indices 352..458)
private theorem mGuard_b3_0_54 : mCheckSliceGuard 352 ((mb3Procs.drop 0).take 54) = true := by decide
private theorem mGuard_b3_54_107 : mCheckSliceGuard 406 ((mb3Procs.drop 54).take 53) = true := by decide

private theorem corC1MultiProg_procs_eq_of_ge3 {f : ℕ} {s : Stmt}
    (hf : 3 ≤ f) (hs : corC1MultiProg.procs[f]? = some s) :
    (corC1MultiProgAt 0).procs[f]? = some s := by
  let tailMods : List (Module String) :=
    multiEulerColorMod "multiExtendTo" :: corC1MultiHeadTopMods ++ corC1MultiBatchFanMods ++
      sec8CoreMods ++ corC1TailMods
  have hprocs : ∀ k, (corC1MultiProgAt k).procs =
      corC1MultiMainProg corC1MultiExtCfg.toExtendToCfg.vertArrays multiBatchAppCCfg.vertArrays
        (corC1MultiIdx "appCInitRange") (corC1MultiIdx "appCOpenDict")
        (corC1MultiIdx "multiEulerColor") (corC1MultiIdx "subMaxDeg")
        (corC1MultiIdx "multiLemmaC2") (corC1MultiIdx "multiLemmaC4")
        (corC1MultiIdx "multiVizingBatch") (corC1MultiIdx "writeOutput") ::
      appCOpenDictProg k
        (appCArenaSlopeN corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCArenaSlopeM corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCArenaConst corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        (appCDictCapConst corC1MultiExtCfg.toExtendToCfg multiBatchAppCCfg)
        rdictKMin (corC1MultiIdx "log2Word") (corC1MultiIdx "rdictInit") ::
      (linkProcs tailMods).map (fun nb => nb.2 corC1MultiIdx) := by
    intro k
    change (linkProcs (corC1MultiMods k)).map (fun nb => nb.2 (linkIndex (corC1MultiMods k))) = _
    rw [linkIndex_corC1MultiMods k]
    rfl
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 2 := ⟨f - 2, by omega⟩
  have h1 : corC1MultiProg.procs[j + 2]? =
      ((linkProcs tailMods).map (fun nb => nb.2 corC1MultiIdx))[j]? := by
    change (corC1MultiProgAt corC1MultiCProg).procs[j + 2]? = _
    rw [hprocs corC1MultiCProg]; rfl
  have h2 : (corC1MultiProgAt 0).procs[j + 2]? =
      ((linkProcs tailMods).map (fun nb => nb.2 corC1MultiIdx))[j]? := by
    rw [hprocs 0]; rfl
  rw [h2, ← h1]
  exact hs

private theorem corC1MultiProg_guard_ge3 {f : ℕ} {s : Stmt}
    (hf3 : 3 ≤ f) (hs : corC1MultiProg.procs[f]? = some s) :
    (∀ g, s.Calls g → f < g) ∧ (∀ g, s.DirectCalls g → g ≠ 353 ∧ g ≠ 357) := by
  have hs0 := corC1MultiProg_procs_eq_of_ge3 hf3 hs
  have hall : (corC1MultiProgAt 0).procs =
      (mb0Procs ++ mb1Procs ++ mb2Procs ++ mb3Procs).map (fun nb => nb.2 corC1MultiIdx) := by
    change (linkProcs (corC1MultiMods 0)).map (fun nb => nb.2 corC1MultiIdx) = _
    simp [corC1MultiMods, corC1FullMods4, mb0Procs, mb1Procs, mb2Procs, mb3Procs, linkProcs_append]
  rw [hall, List.getElem?_map, Option.map_eq_some_iff] at hs0
  obtain ⟨nb, hnb, rfl⟩ := hs0
  obtain ⟨hf_lt, rfl⟩ := List.getElem?_eq_some_iff.mp hnb
  refine guard_append4 (P := fun p =>
      (∀ g, (p.2 corC1MultiIdx).Calls g → f < g) ∧
      (∀ g, (p.2 corC1MultiIdx).DirectCalls g → g ≠ 353 ∧ g ≠ 357))
    hf_lt ?_ ?_ ?_ ?_
  · intro k hk hfk; subst f
    have hk112 : k < 112 := mb0Procs_len ▸ hk
    by_cases h1 : k < 30
    · simpa using mSlice_cover (base := 0) (lo := 3) (len := 27) mGuard_b0_3_30 hk (by omega) (by omega)
    · by_cases h2 : k < 65
      · simpa using mSlice_cover (base := 0) (lo := 30) (len := 35) mGuard_b0_30_65 hk (by omega) (by omega)
      · by_cases h3 : k < 90
        · simpa using mSlice_cover (base := 0) (lo := 65) (len := 25) mGuard_b0_65_90 hk (by omega) (by omega)
        · simpa using mSlice_cover (base := 0) (lo := 90) (len := 22) mGuard_b0_90_112 hk (by omega) (by omega)
  · intro k hk hfk
    rw [mb0Procs_len] at hfk; subst hfk
    have hk112 : k < 112 := mb1Procs_len ▸ hk
    by_cases h1 : k < 18
    · exact mSlice_cover (base := 112) (lo := 0) (len := 18) mGuard_b1_0_18 hk (by omega) (by omega)
    · by_cases h2 : k < 36
      · exact mSlice_cover (base := 112) (lo := 18) (len := 18) mGuard_b1_18_36 hk (by omega) (by omega)
      · by_cases h3 : k < 54
        · exact mSlice_cover (base := 112) (lo := 36) (len := 18) mGuard_b1_36_54 hk (by omega) (by omega)
        · by_cases h4 : k < 72
          · exact mSlice_cover (base := 112) (lo := 54) (len := 18) mGuard_b1_54_72 hk (by omega) (by omega)
          · by_cases h5 : k < 92
            · exact mSlice_cover (base := 112) (lo := 72) (len := 20) mGuard_b1_72_92 hk (by omega) (by omega)
            · exact mSlice_cover (base := 112) (lo := 92) (len := 20) mGuard_b1_92_112 hk (by omega) (by omega)
  · intro k hk hfk
    rw [mb0Procs_len, mb1Procs_len] at hfk; subst hfk
    have hk128 : k < 128 := mb2Procs_len ▸ hk
    by_cases h1 : k < 44
    · exact mSlice_cover (base := 224) (lo := 0) (len := 44) mGuard_b2_0_44 hk (by omega) (by omega)
    · by_cases h2 : k < 88
      · exact mSlice_cover (base := 224) (lo := 44) (len := 44) mGuard_b2_44_88 hk (by omega) (by omega)
      · exact mSlice_cover (base := 224) (lo := 88) (len := 40) mGuard_b2_88_128 hk (by omega) (by omega)
  · intro k hk hfk
    rw [mb0Procs_len, mb1Procs_len, mb2Procs_len] at hfk; subst hfk
    have hk107 : k < 107 := mb3Procs_len ▸ hk
    by_cases h1 : k < 54
    · exact mSlice_cover (base := 352) (lo := 0) (len := 54) mGuard_b3_0_54 hk (by omega) (by omega)
    · exact mSlice_cover (base := 352) (lo := 54) (len := 53) mGuard_b3_54_107 hk (by omega) (by omega)

theorem corC1Multi_other_nonrec :
    ∀ f s, f ≠ 0 → f ≠ corC1MultiIdx "multiEulerColor" →
      corC1MultiProg.procs[f]? = some s → ∀ g, s.Calls g → f < g := by
  rw [mIdx_key_eqs.2.1]
  intro f s hf0 hf2 hs g hg
  by_cases hf1 : f = 1
  · subst hf1
    have hopen : (appCOpenDictMod corC1MultiCProg corC1MultiExtCfg.toExtendToCfg
        multiBatchAppCCfg rdictKMin "rdictInit").Placed corC1MultiProg corC1MultiIdx :=
      corC1Multi_placed_of_mem (by
        simp only [corC1MultiMods, corC1FullMods4, corC1MultiHeadMods, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial)))))
    have h1 := hopen.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
    rw [mIdx_key_eqs.1] at h1; rw [h1] at hs
    have hseq : s = _ := (Option.some.inj hs).symm; subst hseq
    simp only [appCOpenDictProg, Stmt.Calls, false_or, or_false] at hg
    rcases hg with rfl | rfl
    · exact mIdx_key_eqs.2.2.2.2.1
    · rw [mIdx_key_eqs.2.2.1]; omega
  · exact (corC1MultiProg_guard_ge3 (by omega) hs).1 g hg

/-- Complete `CorC1MultiGuarded` certificate for `corC1MultiProg`. -/
theorem corC1MultiGuarded : CorC1MultiGuarded corC1MultiLayout where
  h0_init := mIdx_key_eqs.2.2.2.2.2.1
  h0_open := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.1]; omega
  h0_eul := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; omega
  h0_deg := by dsimp only [corC1MultiLayout]; have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.1; omega
  h0_c2 := mIdx_key_eqs.2.2.2.2.2.2.1
  h0_c4 := mIdx_key_eqs.2.2.2.2.2.2.2.1
  h0_vb := by dsimp only [corC1MultiLayout]; have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  h0_wo := mIdx_key_eqs.2.2.2.2.2.2.2.2.1
  heul_deg := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; exact mIdx_key_eqs.2.2.2.2.2.2.2.2.2.1
  heul_mult := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; exact mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.1
  heul_base := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; exact mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.1
  heul_prep := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; exact mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1
  heul_post := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; exact mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  heul_ext := by dsimp only [corC1MultiLayout]; rw [mIdx_key_eqs.2.1]; have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  hother_nonrec := corC1Multi_other_nonrec

private theorem corC1Multi_noClear_of_ge3 {start : ℕ} (h3 : 3 ≤ start) (hne : start ≠ 357) :
    ∀ g, corC1MultiProg.Reaches start g → g ≠ corC1MultiDP.fClear := by
  rw [corC1MultiDP_fClear, mIdx_key_eqs.2.2.2.1]
  exact not_reaches_from_of_noDirectCall_ge hne
    (fun f s hf hs g hg => (corC1MultiProg_guard_ge3 (by omega) hs).1 g hg)
    (fun f s hf hs g hg => ((corC1MultiProg_guard_ge3 (by omega) hs).2 g hg).2)

theorem corC1Multi_noClear_init :
    ∀ g, corC1MultiProg.Reaches corC1MultiDP.fInit g → g ≠ corC1MultiDP.fClear := by
  rw [corC1MultiDP_fInit, mIdx_key_eqs.2.2.1]
  exact corC1Multi_noClear_of_ge3 (by omega) (by omega)

theorem corC1Multi_noClear_ext :
    ∀ g, corC1MultiProg.Reaches (corC1MultiIdx "multiExtendTo") g → g ≠ corC1MultiDP.fClear :=
  corC1Multi_noClear_of_ge3 mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)

theorem corC1Multi_noClear_vbatch :
    ∀ g, corC1MultiProg.Reaches (corC1MultiIdx "multiVizingBatch") g → g ≠ corC1MultiDP.fClear :=
  corC1Multi_noClear_of_ge3 mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)

theorem corC1Multi_noInit_ext :
    ∀ g, corC1MultiProg.Reaches (corC1MultiIdx "multiExtendTo") g → g ≠ corC1MultiIdx "rdictInit" := by
  rw [mIdx_key_eqs.2.2.1]
  exact not_reaches_from_of_noDirectCall_ge
    (by have := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (fun f s hf hs g hg =>
      have hge3 := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (corC1MultiProg_guard_ge3 (by omega) hs).1 g hg)
    (fun f s hf hs g hg =>
      have hge3 := mIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((corC1MultiProg_guard_ge3 (by omega) hs).2 g hg).1)

end Vizing.FinalC1
