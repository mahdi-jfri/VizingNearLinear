module

public import Vizing.FinalC1.CommonMods
public import Vizing.FinalC1.BatchBridges
public import Vizing.FinalC1.ExtendBridges

/-!
# Linked WordRAM Program for Corollary C.1, Part 1 (`Vizing/FinalC1/SimpleProgram.lean`)

Assembles one fixed 427-procedure WordRAM program `corC1SimpleProg` (procedure `0` =
`"corC1SimpleMain"`, sole guarded recursive procedure `"eulerColor"` at index `2`) for Corollary
C.1, part 1 (`SmallDegreeEdgeColoringStatement`, simple graphs without isolated vertices, `Δ + 1`
colors, `O(m log Δ)` time, `linearWordSize`), organized into four balanced topological blocks
(each ≤ 128 procedures):

1. **Block 0 (`corC1SimpleHeadMods c`, 112 procedures):**
   `appCSimpleEntryMod` (0), `appCOpenDictMod c` (1), `eulerColorMod "extendTo"` (2),
   `appCSimpleStageMod`, `appCHelpersMod`, `sec10BaseMod`, `graphMod`,
   `extendToMod corC1SimpleExtProgCfg "constructUFansExtend" "colorUFansExtend"`, and `MSVAProg.msvaMod`.
2. **Block 1 (`corC1SimpleSec7FanMods`, 80 procedures):**
   `sec7ProgMod` (62 Section-7 `Construct-U-Fans` procedures), `vizingBatchMod`,
   `batchSharedMod`, `fanProgMod`, `fanProgUMod`, and `fanCommonMod`.
3. **Block 2 (`sec8CoreMods`, 128 procedures):** `sec8Mod`, `ds9CoreMods`, `sec8Pow2LeafMod`.
4. **Block 3 (`corC1TailMods`, 107 procedures):** `bitLengthLeafMod` and `rdictModules`.

Certifies `corC1SimpleLayout : CorC1SimpleLayout`, `corC1SimpleGuarded : CorC1SimpleGuarded`,
`corC1Simple_extendToPlaced`, `corC1Simple_sec7Placed`, `corC1Simple_sec8Placed`,
`corC1Simple_vizingBatchPlaced`, `corC1Simple_rdictModules_placed`, `corC1Simple_noClear_*`, and
`corC1Simple_noInit_ext`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std WordRAM.Derec
open Vizing Vizing.DS9 Vizing.FanProg Vizing.BatchProg Vizing.Sec7Prog Vizing.Sec8Prog
open Vizing.ExtendProg Vizing.DictWrap Vizing.AppCProg Vizing.Final11

namespace Vizing.FinalC1

/-! ### 1. Four-block module layout and `corC1SimpleProg` -/

/-- Fixed `Extend-To` configuration for Corollary C.1 part 1 (pairing `sec7ConstructUFansProgCfg`
with `sec8ColorUFansProgCfg`). -/
abbrev corC1SimpleExtCfg : ExtendToGenCfg :=
  corC1SimpleExtProgCfg.toExtendToGenCfg

/-- Block 0 tail modules after `corC1SimpleMain` (0), `appCOpenDict` (1), and `eulerColor` (2). -/
def corC1SimpleHeadTopMods : List (Module String) :=
  [appCSimpleStageMod simpleBatchAppCCfg.vertArrays "extendTo" "vizingBatch",
   appCHelpersMod,
   sec10BaseMod,
   graphMod,
   extendToMod corC1SimpleExtProgCfg "constructUFansExtend" "colorUFansExtend",
   MSVAProg.msvaMod]

/-- Block 0: entry, dictionary opener, Euler-Color, Stages 2–3, helpers, `Extend-To`, MSVA (112 procs). -/
def corC1SimpleHeadMods (c : ℕ) : List (Module String) :=
  appCSimpleEntryMod corC1SimpleExtCfg.toExtendToCfg.vertArrays ::
  appCOpenDictMod c corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg rdictKMin "rdictInit" ::
  eulerColorMod "extendTo" ::
  corC1SimpleHeadTopMods

/-- Block 1: Section-7 `Construct-U-Fans`, batch Lemma 4.2, and Section-5.3 fan modules (80 procs). -/
def corC1SimpleSec7FanMods : List (Module String) :=
  [sec7ProgMod,
   vizingBatchMod,
   batchSharedMod,
   fanProgMod,
   fanProgUMod,
   fanCommonMod]

/-- Full four-block module list for simple-graph Corollary C.1 (427 procedures). -/
def corC1SimpleMods (c : ℕ) : List (Module String) :=
  corC1FullMods4 (corC1SimpleHeadMods c) corC1SimpleSec7FanMods

/-- Linked simple-graph Corollary C.1 program at compile-time word-size constant `c`. -/
def corC1SimpleProgAt (c : ℕ) : Program :=
  link (corC1SimpleMods c)

/-- Procedure-name index map of `corC1SimpleMods c` (independent of `c`). -/
def corC1SimpleIdx : String → ℕ :=
  linkIndex (corC1SimpleMods 0)

theorem linkNames_corC1SimpleHeadMods (c : ℕ) :
    linkNames (corC1SimpleHeadMods c) = linkNames (corC1SimpleHeadMods 0) := rfl

theorem linkNames_corC1SimpleMods (c : ℕ) :
    linkNames (corC1SimpleMods c) = linkNames (corC1SimpleMods 0) := rfl

theorem linkIndex_corC1SimpleMods (c : ℕ) :
    linkIndex (corC1SimpleMods c) = corC1SimpleIdx := rfl

/-- Dictionary entry-point descriptor for `corC1SimpleProg` (`memSize = rdictMemSize`,
`kMin = rdictKMin = 2 ^ 69`). -/
def corC1SimpleDP : RDictProcs :=
  rdictProcsOf corC1SimpleIdx

private theorem rdictProcsOf_fInit_eq (idx : String → ℕ) : (rdictProcsOf idx).fInit = idx "rdictInit" := rfl
private theorem rdictProcsOf_fClear_eq (idx : String → ℕ) : (rdictProcsOf idx).fClear = idx "rdictClear" := rfl
private theorem rdictProcsOf_kMin_eq (idx : String → ℕ) : (rdictProcsOf idx).kMin = rdictKMin := rfl

theorem corC1SimpleDP_fInit : corC1SimpleDP.fInit = corC1SimpleIdx "rdictInit" :=
  rdictProcsOf_fInit_eq corC1SimpleIdx

theorem corC1SimpleDP_fClear : corC1SimpleDP.fClear = corC1SimpleIdx "rdictClear" :=
  rdictProcsOf_fClear_eq corC1SimpleIdx

theorem corC1SimpleDP_kMin : corC1SimpleDP.kMin = rdictKMin :=
  rdictProcsOf_kMin_eq corC1SimpleIdx

/-! ### 2. Breaking the `derecMinC` / `cProg` circularity -/

private theorem appCOpenDictProg_stmtLen_eq (c₁ c₂ sN sM sC dC kMin log2P initP : ℕ) :
    stmtLen (appCOpenDictProg c₁ sN sM sC dC kMin log2P initP) =
    stmtLen (appCOpenDictProg c₂ sN sM sC dC kMin log2P initP) := rfl

private theorem appCOpenDictProg_stmtRegBound_eq (c₁ c₂ sN sM sC dC kMin log2P initP : ℕ) :
    stmtRegBound (appCOpenDictProg c₁ sN sM sC dC kMin log2P initP) =
    stmtRegBound (appCOpenDictProg c₂ sN sM sC dC kMin log2P initP) := rfl

/-- `derecMinC (corC1SimpleProgAt c)` is independent of the `.const` literal `c` embedded in
`appCOpenDictProg`, breaking any circularity when choosing `corC1SimpleCProg`. -/
theorem derecMinC_corC1SimpleProgAt (c : ℕ) :
    derecMinC (corC1SimpleProgAt c) = derecMinC (corC1SimpleProgAt 0) := by
  let tailMods : List (Module String) :=
    eulerColorMod "extendTo" :: corC1SimpleHeadTopMods ++ corC1SimpleSec7FanMods ++
      sec8CoreMods ++ corC1TailMods
  have hprocs : ∀ k, (corC1SimpleProgAt k).procs =
      corC1SimpleMainProg corC1SimpleExtCfg.toExtendToCfg.vertArrays
        (corC1SimpleIdx "appCInitRange") (corC1SimpleIdx "appCOpenDict")
        (corC1SimpleIdx "eulerColor") (corC1SimpleIdx "lemmaC2")
        (corC1SimpleIdx "lemmaC4") (corC1SimpleIdx "writeOutput") ::
      appCOpenDictProg k
        (appCArenaSlopeN corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCArenaSlopeM corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCArenaConst corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCDictCapConst corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        rdictKMin (corC1SimpleIdx "log2Word") (corC1SimpleIdx "rdictInit") ::
      (linkProcs tailMods).map (fun nb => nb.2 corC1SimpleIdx) := by
    intro k
    change (linkProcs (corC1SimpleMods k)).map (fun nb => nb.2 (linkIndex (corC1SimpleMods k))) = _
    rw [linkIndex_corC1SimpleMods k]
    rfl
  have hlen : (corC1SimpleProgAt c).procs.length = (corC1SimpleProgAt 0).procs.length := by
    rw [hprocs c, hprocs 0]; rfl
  have hcomp : (compileProg (corC1SimpleProgAt c)).length =
      (compileProg (corC1SimpleProgAt 0)).length := by
    simp only [compileProg, compileProcsAux_length]
    rw [hprocs c, hprocs 0]
    simp only [List.map_cons, List.sum_cons, procLen]
    rw [appCOpenDictProg_stmtLen_eq (c₁ := c) (c₂ := 0)]
  have hreg : progRegBound (corC1SimpleProgAt c) = progRegBound (corC1SimpleProgAt 0) := by
    unfold progRegBound
    rw [hprocs c, hprocs 0]
    -- `rw`, not `simp only`: `simp only` would leave `List.foldr_cons` to the kernel's
    -- definitional unfolding, and some kernels then evaluate the whole program.
    rw [List.foldr_cons, List.foldr_cons, List.foldr_cons, List.foldr_cons]
    rw [appCOpenDictProg_stmtRegBound_eq (c₁ := c) (c₂ := 0)]
  unfold derecMinC
  rw [hlen, hcomp, hreg]

/-- Fixed linear-word-size constant compiled into `corC1SimpleProg`, covering both
`appCLinearWordC` and `derecMinC corC1SimpleProg`. -/
def corC1SimpleCProg : ℕ :=
  max (appCLinearWordC corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg rdictKMin)
      (derecMinC (corC1SimpleProgAt 0))

/-- The linked WordRAM program for Corollary C.1 part 1 (procedure `0` = `corC1SimpleMain`). -/
def corC1SimpleProg : Program :=
  corC1SimpleProgAt corC1SimpleCProg

theorem corC1SimpleCProg_ge_space :
    appCLinearWordC corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg rdictKMin ≤
      corC1SimpleCProg :=
  le_max_left _ _

theorem corC1SimpleCProg_ge_derec : derecMinC corC1SimpleProg ≤ corC1SimpleCProg := by
  unfold corC1SimpleProg
  rw [derecMinC_corC1SimpleProgAt]
  exact le_max_right _ _

/-! ### 3. Distinct procedure names and module placement -/

theorem corC1SimpleHeadMods0_nodup : (linkNames (corC1SimpleHeadMods 0)).Nodup :=
  nodup_of_check16 (by decide)

theorem corC1SimpleSec7FanMods_nodup : (linkNames corC1SimpleSec7FanMods).Nodup :=
  nodup_of_check16 (by decide)

private theorem disjoint_sHead_sSec7 :
    ∀ a ∈ linkNames (corC1SimpleHeadMods 0), ∀ b ∈ linkNames corC1SimpleSec7FanMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sHead_sec8 :
    ∀ a ∈ linkNames (corC1SimpleHeadMods 0), ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sSec7_sec8 :
    ∀ a ∈ linkNames corC1SimpleSec7FanMods, ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sHead_tail :
    ∀ a ∈ linkNames (corC1SimpleHeadMods 0), ∀ b ∈ linkNames corC1TailMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sSec7_tail :
    ∀ a ∈ linkNames corC1SimpleSec7FanMods, ∀ b ∈ linkNames corC1TailMods, a ≠ b :=
  disjoint_of_check16 (by decide)

theorem corC1SimpleMods0_nodup : (linkNames (corC1SimpleMods 0)).Nodup :=
  corC1_nodup4 corC1SimpleHeadMods0_nodup corC1SimpleSec7FanMods_nodup
    disjoint_sHead_sSec7 disjoint_sHead_sec8 disjoint_sSec7_sec8
    disjoint_sHead_tail disjoint_sSec7_tail

theorem corC1SimpleMods_nodup : (linkNames (corC1SimpleMods corC1SimpleCProg)).Nodup := by
  rw [linkNames_corC1SimpleMods]
  exact corC1SimpleMods0_nodup

theorem corC1Simple_placed_of_mem {M : Module String}
    (hM : M ∈ corC1SimpleMods corC1SimpleCProg) :
    M.Placed corC1SimpleProg corC1SimpleIdx := by
  have h := link_placed corC1SimpleMods_nodup hM
  rw [linkIndex_corC1SimpleMods] at h
  exact h

theorem corC1Simple_placed_of_headTop {M : Module String} (hM : M ∈ corC1SimpleHeadTopMods) :
    M.Placed corC1SimpleProg corC1SimpleIdx :=
  corC1Simple_placed_of_mem (by
    simp only [corC1SimpleMods, corC1FullMods4, corC1SimpleHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hM))))))

theorem corC1Simple_placed_of_sec7Fan {M : Module String} (hM : M ∈ corC1SimpleSec7FanMods) :
    M.Placed corC1SimpleProg corC1SimpleIdx :=
  corC1Simple_placed_of_mem (by
    simp only [corC1SimpleMods, corC1FullMods4, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hM)))

theorem corC1Simple_rdictModules_placed :
    ∀ m ∈ rdictModules, m.Placed corC1SimpleProg corC1SimpleIdx := by
  have h := corC1_rdictModules_placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
    (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
    corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
  exact h

/-! ### 4. Placed callee bundles (`DS9Placed`, `Sec8Placed`, `Sec7Placed`, `ExtendToPlaced`,
`VizingBatchPlaced`, `CorC1SimpleLayout`) -/

private theorem simple_notHash_b0 {s : String} (hs : s ∈ linkNames (corC1SimpleHeadMods 0)) :
    (rdictProcsOfIdx corC1SimpleIdx).isHash (corC1SimpleIdx s) = false :=
  corC1_notHash4_of_mem_b0 disjoint_sHead_tail hs

private theorem simple_notHash_b1 {s : String} (hs : s ∈ linkNames corC1SimpleSec7FanMods) :
    (rdictProcsOfIdx corC1SimpleIdx).isHash (corC1SimpleIdx s) = false :=
  corC1_notHash4_of_mem_b1 disjoint_sSec7_tail hs

theorem corC1Simple_ds9Placed : DS9Placed corC1SimpleProg corC1SimpleIdx := by
  have h := corC1_ds9Placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
    (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
    corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
  exact h

theorem corC1Simple_sec8Placed : Sec8Placed corC1SimpleProg corC1SimpleIdx := by
  have h := corC1_sec8Placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
    (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
  rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
    corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
  exact h

theorem corC1Simple_sec7Placed : Sec7Placed corC1SimpleProg corC1SimpleIdx := by
  have hsec7 : sec7ProgMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  have hfanU : fanProgUMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  have hfanC : fanCommonMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  exact {
    sec7 := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
    fanU := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
    fanCommon := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
    ds9 := corC1Simple_ds9Placed
    notHashSec7 := fun nm hm =>
      simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hsec7 nm hm))
    notHashFanU := fun nm hm =>
      simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfanU nm hm))
    notHashFanCommon := fun nm hm =>
      simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfanC nm hm))
  }

theorem corC1Simple_extendToPlaced :
    ExtendToPlaced corC1SimpleExtProgCfg "constructUFansExtend" "colorUFansExtend"
      corC1SimpleProg corC1SimpleIdx := by
  have hsub : (extendToMod corC1SimpleExtProgCfg "constructUFansExtend" "colorUFansExtend").names.all
      (fun s => decide (s ∈ linkNames (corC1SimpleHeadMods 0))) = true := by decide
  exact {
    ds9 := corC1Simple_ds9Placed
    ext := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
    notHash := fun nm b hmem =>
      simple_notHash_b0 (of_decide_eq_true (List.all_eq_true.mp hsub nm
        (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩)))
  }

theorem corC1Simple_vizingBatchPlaced :
    VizingBatchPlaced corC1SimpleProg corC1SimpleIdx := by
  have hvb : vizingBatchMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  have hbs : batchSharedMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  have hfan : fanProgMod.names.all
      (fun s => decide (s ∈ linkNames corC1SimpleSec7FanMods)) = true := by decide
  exact {
    batch := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
    fan := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
    shared := {
      shared := corC1Simple_placed_of_sec7Fan (by simp [corC1SimpleSec7FanMods])
      ds9 := corC1Simple_ds9Placed
      notHash := fun nm hm =>
        simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hbs nm hm))
    }
    notHashBatch := fun nm hm =>
      simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hvb nm hm))
    notHashFan := fun nm hm =>
      simple_notHash_b1 (of_decide_eq_true (List.all_eq_true.mp hfan nm hm))
  }

theorem corC1Simple_hNotHash :
    ∀ name ∈ corC1SimpleNonDictNames, corC1SimpleDP.isHash (corC1SimpleIdx name) = false := by
  have hall : corC1SimpleNonDictNames.all (fun s =>
      decide (s ∈ linkNames (corC1SimpleHeadMods 0)) ||
      decide (s ∈ linkNames sec8CoreMods) ||
      decide (s = "fill") ||
      decide (s = "bitLength")) = true := by decide
  intro name hm
  change (rdictProcsOfIdx corC1SimpleIdx rdictMemSize rdictKMin).isHash (corC1SimpleIdx name) = false
  have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hall name hm)
  rcases hor with h123 | h4
  · rcases Bool.or_eq_true_iff.mp h123 with h12 | h3
    · rcases Bool.or_eq_true_iff.mp h12 with h1 | h2
      · exact corC1_notHash4_of_mem_b0 disjoint_sHead_tail (of_decide_eq_true h1)
          rdictMemSize rdictKMin
      · exact corC1_notHash4_of_mem_sec8 (of_decide_eq_true h2) rdictMemSize rdictKMin
    · have heq : name = "fill" := of_decide_eq_true h3
      subst heq
      exact corC1_notHash4_fill rdictMemSize rdictKMin
  · have heq : name = "bitLength" := of_decide_eq_true h4
    subst heq
    exact corC1_notHash4_bitLength rdictMemSize rdictKMin

/-- Complete `CorC1SimpleLayout` for `corC1SimpleProg`. -/
def corC1SimpleLayout : CorC1SimpleLayout where
  cfg := corC1SimpleExtCfg
  vCfg := simpleBatchAppCCfg
  cProg := corC1SimpleCProg
  dp := corC1SimpleDP
  p := corC1SimpleProg
  idx := corC1SimpleIdx
  extName := "extendTo"
  vizingBatchName := "vizingBatch"
  rdictInitName := "rdictInit"
  hidx0 := rfl
  hrdictInit := corC1SimpleDP_fInit.symm
  hcProg_space := corC1SimpleCProg_ge_space
  hcProg_derec := corC1SimpleCProg_ge_derec
  hentryMod := corC1Simple_placed_of_mem (by
    simp only [corC1SimpleMods, corC1FullMods4, corC1SimpleHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inl trivial))))
  hopenMod := by
    rw [corC1SimpleDP_kMin]
    exact corC1Simple_placed_of_mem (by
      simp only [corC1SimpleMods, corC1FullMods4, corC1SimpleHeadMods, List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial)))))
  heulerMod := corC1Simple_placed_of_mem (by
    simp only [corC1SimpleMods, corC1FullMods4, corC1SimpleHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl trivial))))))
  hstageMod := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
  hhelpersMod := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
  hsec10Mod := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
  hgraphMod := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
  harrayMod := by
    have h := corC1_arrayMod_placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
      (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
      corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
    exact h
  hmsvaMod := corC1Simple_placed_of_headTop (by simp [corC1SimpleHeadTopMods])
  hmsvaLeafMod := by
    have h := corC1_msvaLeafMod_placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
      (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
      corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
    exact h
  hidxInit := by
    have h := corC1_idxSetInit_placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
      (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
      corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
    exact h
  hidxInsert := by
    have h := corC1_idxSetInsert_placed4 (ms0 := corC1SimpleHeadMods corC1SimpleCProg)
      (ms1 := corC1SimpleSec7FanMods) corC1SimpleMods_nodup
    rw [show linkIndex (corC1FullMods4 (corC1SimpleHeadMods corC1SimpleCProg) corC1SimpleSec7FanMods) =
      corC1SimpleIdx from linkIndex_corC1SimpleMods corC1SimpleCProg] at h
    exact h
  hNotHash := corC1Simple_hNotHash

/-! ### 5. Single-pass static call-graph certificates (`CorC1SimpleGuarded`, `hNoClear`, `hNoInit`) -/

private def sb0Names : List String := linkNames (corC1SimpleHeadMods 0)
private def sb1Names : List String := linkNames corC1SimpleSec7FanMods
private def sb2Names : List String := linkNames sec8CoreMods
private def sb3Names : List String := linkNames corC1TailMods

private theorem sb0Names_len : sb0Names.length = 112 := by
  simp only [sb0Names, corC1SimpleHeadMods, corC1SimpleHeadTopMods, linkNames_cons_len]
  decide

private theorem sb1Names_len : sb1Names.length = 80 := by
  simp only [sb1Names, corC1SimpleSec7FanMods, linkNames_cons_len]
  decide

private theorem sb2Names_len : sb2Names.length = 128 := sec8CoreMods_names_len
private theorem sb3Names_len : sb3Names.length = 107 := corC1TailMods_names_len

private theorem linkNames_sMods0_eq :
    linkNames (corC1SimpleMods 0) = sb0Names ++ sb1Names ++ sb2Names ++ sb3Names := by
  simp [corC1SimpleMods, corC1FullMods4, sb0Names, sb1Names, sb2Names, sb3Names, linkNames_append_mod]

private theorem sIdx_eq_fast4 :
    corC1SimpleIdx =
      fastLookup4 (buildIdxBucketsAux 0 sb0Names) (buildIdxBucketsAux 112 sb1Names)
        (buildIdxBucketsAux 192 sb2Names) (buildIdxBucketsAux 320 sb3Names) 427 := by
  have hnd : (sb0Names ++ sb1Names ++ sb2Names ++ sb3Names).Nodup :=
    linkNames_sMods0_eq ▸ corC1SimpleMods0_nodup
  have h := fastLookup4_eq_idxOf hnd
  rw [sb0Names_len, sb1Names_len, sb2Names_len] at h
  have htot : (sb0Names ++ sb1Names ++ sb2Names ++ sb3Names).length = 427 := by
    simp [List.length_append, sb0Names_len, sb1Names_len, sb2Names_len, sb3Names_len]
  rw [htot, ← linkNames_sMods0_eq] at h
  exact h.symm

/-- Single batched lookup of all key procedure indices for `SimpleProgram.lean`. -/
private theorem sIdx_key_eqs :
    corC1SimpleIdx "appCOpenDict" = 1 ∧
    corC1SimpleIdx "eulerColor" = 2 ∧
    corC1SimpleIdx "rdictInit" = 321 ∧
    corC1SimpleIdx "rdictClear" = 325 ∧
    1 < corC1SimpleIdx "log2Word" ∧
    0 < corC1SimpleIdx "appCInitRange" ∧
    0 < corC1SimpleIdx "lemmaC2" ∧
    0 < corC1SimpleIdx "lemmaC4" ∧
    0 < corC1SimpleIdx "writeOutput" ∧
    2 < corC1SimpleIdx "subMaxDeg" ∧
    2 < corC1SimpleIdx "baseCaseColor" ∧
    2 < corC1SimpleIdx "eulerPrepPart" ∧
    2 < corC1SimpleIdx "eulerPostComb" ∧
    3 ≤ corC1SimpleIdx "extendTo" ∧ corC1SimpleIdx "extendTo" < 321 ∧
    3 ≤ corC1SimpleIdx "vizingBatch" ∧ corC1SimpleIdx "vizingBatch" < 321 := by
  rw [sIdx_eq_fast4]; decide

private def sCheckSliceGuard (off : ℕ) (ps : List (String × Body String)) : Bool :=
  let bk0 := buildIdxBucketsAux 0 sb0Names
  let bk1 := buildIdxBucketsAux 112 sb1Names
  let bk2 := buildIdxBucketsAux 192 sb2Names
  let bk3 := buildIdxBucketsAux 320 sb3Names
  checkProcsGuard (fastLookup4 bk0 bk1 bk2 bk3 427) 321 325 off ps

private theorem sCheckSliceGuard_sound {off : ℕ} {ps : List (String × Body String)}
    (h : sCheckSliceGuard off ps = true) :
    ∀ k (hk : k < ps.length),
      (∀ g, (ps[k].2 corC1SimpleIdx).Calls g → off + k < g) ∧
      (∀ g, (ps[k].2 corC1SimpleIdx).DirectCalls g → g ≠ 321 ∧ g ≠ 325) := by
  rw [sCheckSliceGuard, ← sIdx_eq_fast4] at h
  exact checkProcsGuard_sound h

private theorem sSlice_cover {ps : List (String × Body String)} {base lo len : ℕ}
    (h : sCheckSliceGuard (base + lo) ((ps.drop lo).take len) = true)
    {k : ℕ} (hk : k < ps.length) (hlo : lo ≤ k) (hhi : k < lo + len) :
    (∀ g, (ps[k].2 corC1SimpleIdx).Calls g → base + k < g) ∧
    (∀ g, (ps[k].2 corC1SimpleIdx).DirectCalls g → g ≠ 321 ∧ g ≠ 325) := by
  have hsub_len : k - lo < ((ps.drop lo).take len).length := by
    simp [List.length_take, List.length_drop]; omega
  have hget : ((ps.drop lo).take len)[k - lo]'hsub_len = ps[k]'hk := by
    simp [List.getElem_take, List.getElem_drop, show lo + (k - lo) = k by omega]
  have hs := sCheckSliceGuard_sound h (k - lo) hsub_len
  rw [hget] at hs
  exact ⟨fun g hg => by have := hs.1 g hg; omega, hs.2⟩

private def sb0Procs : List (String × Body String) := linkProcs (corC1SimpleHeadMods 0)
private def sb1Procs : List (String × Body String) := linkProcs corC1SimpleSec7FanMods
private def sb2Procs : List (String × Body String) := linkProcs sec8CoreMods
private def sb3Procs : List (String × Body String) := linkProcs corC1TailMods

private theorem sb0Procs_len : sb0Procs.length = 112 := (List.length_map _).symm.trans sb0Names_len
private theorem sb1Procs_len : sb1Procs.length = 80 := (List.length_map _).symm.trans sb1Names_len
private theorem sb2Procs_len : sb2Procs.length = 128 := (List.length_map _).symm.trans sec8CoreMods_names_len
private theorem sb3Procs_len : sb3Procs.length = 107 := (List.length_map _).symm.trans corC1TailMods_names_len

-- Block 0 (`corC1SimpleHeadMods 0`, indices 3..111)
private theorem sGuard_b0_3_30 : sCheckSliceGuard 3 ((sb0Procs.drop 3).take 27) = true := by decide
private theorem sGuard_b0_30_65 : sCheckSliceGuard 30 ((sb0Procs.drop 30).take 35) = true := by decide
private theorem sGuard_b0_65_90 : sCheckSliceGuard 65 ((sb0Procs.drop 65).take 25) = true := by decide
private theorem sGuard_b0_90_112 : sCheckSliceGuard 90 ((sb0Procs.drop 90).take 22) = true := by decide

-- Block 1 (`corC1SimpleSec7FanMods`, indices 112..191)
private theorem sGuard_b1_0_20 : sCheckSliceGuard 112 ((sb1Procs.drop 0).take 20) = true := by decide
private theorem sGuard_b1_20_40 : sCheckSliceGuard 132 ((sb1Procs.drop 20).take 20) = true := by decide
private theorem sGuard_b1_40_60 : sCheckSliceGuard 152 ((sb1Procs.drop 40).take 20) = true := by decide
private theorem sGuard_b1_60_80 : sCheckSliceGuard 172 ((sb1Procs.drop 60).take 20) = true := by decide

-- Block 2 (`sec8CoreMods`, indices 192..319)
private theorem sGuard_b2_0_44 : sCheckSliceGuard 192 ((sb2Procs.drop 0).take 44) = true := by decide
private theorem sGuard_b2_44_88 : sCheckSliceGuard 236 ((sb2Procs.drop 44).take 44) = true := by decide
private theorem sGuard_b2_88_128 : sCheckSliceGuard 280 ((sb2Procs.drop 88).take 40) = true := by decide

-- Block 3 (`corC1TailMods`, indices 320..426)
private theorem sGuard_b3_0_54 : sCheckSliceGuard 320 ((sb3Procs.drop 0).take 54) = true := by decide
private theorem sGuard_b3_54_107 : sCheckSliceGuard 374 ((sb3Procs.drop 54).take 53) = true := by decide

private theorem corC1SimpleProg_procs_eq_of_ge3 {f : ℕ} {s : Stmt}
    (hf : 3 ≤ f) (hs : corC1SimpleProg.procs[f]? = some s) :
    (corC1SimpleProgAt 0).procs[f]? = some s := by
  let tailMods : List (Module String) :=
    eulerColorMod "extendTo" :: corC1SimpleHeadTopMods ++ corC1SimpleSec7FanMods ++
      sec8CoreMods ++ corC1TailMods
  have hprocs : ∀ k, (corC1SimpleProgAt k).procs =
      corC1SimpleMainProg corC1SimpleExtCfg.toExtendToCfg.vertArrays
        (corC1SimpleIdx "appCInitRange") (corC1SimpleIdx "appCOpenDict")
        (corC1SimpleIdx "eulerColor") (corC1SimpleIdx "lemmaC2")
        (corC1SimpleIdx "lemmaC4") (corC1SimpleIdx "writeOutput") ::
      appCOpenDictProg k
        (appCArenaSlopeN corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCArenaSlopeM corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCArenaConst corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        (appCDictCapConst corC1SimpleExtCfg.toExtendToCfg simpleBatchAppCCfg)
        rdictKMin (corC1SimpleIdx "log2Word") (corC1SimpleIdx "rdictInit") ::
      (linkProcs tailMods).map (fun nb => nb.2 corC1SimpleIdx) := by
    intro k
    change (linkProcs (corC1SimpleMods k)).map (fun nb => nb.2 (linkIndex (corC1SimpleMods k))) = _
    rw [linkIndex_corC1SimpleMods k]
    rfl
  obtain ⟨j, rfl⟩ : ∃ j, f = j + 2 := ⟨f - 2, by omega⟩
  have h1 : corC1SimpleProg.procs[j + 2]? =
      ((linkProcs tailMods).map (fun nb => nb.2 corC1SimpleIdx))[j]? := by
    change (corC1SimpleProgAt corC1SimpleCProg).procs[j + 2]? = _
    rw [hprocs corC1SimpleCProg]; rfl
  have h2 : (corC1SimpleProgAt 0).procs[j + 2]? =
      ((linkProcs tailMods).map (fun nb => nb.2 corC1SimpleIdx))[j]? := by
    rw [hprocs 0]; rfl
  rw [h2, ← h1]
  exact hs

private theorem corC1SimpleProg_guard_ge3 {f : ℕ} {s : Stmt}
    (hf3 : 3 ≤ f) (hs : corC1SimpleProg.procs[f]? = some s) :
    (∀ g, s.Calls g → f < g) ∧ (∀ g, s.DirectCalls g → g ≠ 321 ∧ g ≠ 325) := by
  have hs0 := corC1SimpleProg_procs_eq_of_ge3 hf3 hs
  have hall : (corC1SimpleProgAt 0).procs =
      (sb0Procs ++ sb1Procs ++ sb2Procs ++ sb3Procs).map (fun nb => nb.2 corC1SimpleIdx) := by
    change (linkProcs (corC1SimpleMods 0)).map (fun nb => nb.2 corC1SimpleIdx) = _
    simp [corC1SimpleMods, corC1FullMods4, sb0Procs, sb1Procs, sb2Procs, sb3Procs, linkProcs_append]
  rw [hall, List.getElem?_map, Option.map_eq_some_iff] at hs0
  obtain ⟨nb, hnb, rfl⟩ := hs0
  obtain ⟨hf_lt, rfl⟩ := List.getElem?_eq_some_iff.mp hnb
  refine guard_append4 (P := fun p =>
      (∀ g, (p.2 corC1SimpleIdx).Calls g → f < g) ∧
      (∀ g, (p.2 corC1SimpleIdx).DirectCalls g → g ≠ 321 ∧ g ≠ 325))
    hf_lt ?_ ?_ ?_ ?_
  · intro k hk hfk; subst f
    have hk112 : k < 112 := sb0Procs_len ▸ hk
    by_cases h1 : k < 30
    · simpa using sSlice_cover (base := 0) (lo := 3) (len := 27) sGuard_b0_3_30 hk (by omega) (by omega)
    · by_cases h2 : k < 65
      · simpa using sSlice_cover (base := 0) (lo := 30) (len := 35) sGuard_b0_30_65 hk (by omega) (by omega)
      · by_cases h3 : k < 90
        · simpa using sSlice_cover (base := 0) (lo := 65) (len := 25) sGuard_b0_65_90 hk (by omega) (by omega)
        · simpa using sSlice_cover (base := 0) (lo := 90) (len := 22) sGuard_b0_90_112 hk (by omega) (by omega)
  · intro k hk hfk
    rw [sb0Procs_len] at hfk; subst hfk
    have hk80 : k < 80 := sb1Procs_len ▸ hk
    by_cases h1 : k < 20
    · exact sSlice_cover (base := 112) (lo := 0) (len := 20) sGuard_b1_0_20 hk (by omega) (by omega)
    · by_cases h2 : k < 40
      · exact sSlice_cover (base := 112) (lo := 20) (len := 20) sGuard_b1_20_40 hk (by omega) (by omega)
      · by_cases h3 : k < 60
        · exact sSlice_cover (base := 112) (lo := 40) (len := 20) sGuard_b1_40_60 hk (by omega) (by omega)
        · exact sSlice_cover (base := 112) (lo := 60) (len := 20) sGuard_b1_60_80 hk (by omega) (by omega)
  · intro k hk hfk
    rw [sb0Procs_len, sb1Procs_len] at hfk; subst hfk
    have hk128 : k < 128 := sb2Procs_len ▸ hk
    by_cases h1 : k < 44
    · exact sSlice_cover (base := 192) (lo := 0) (len := 44) sGuard_b2_0_44 hk (by omega) (by omega)
    · by_cases h2 : k < 88
      · exact sSlice_cover (base := 192) (lo := 44) (len := 44) sGuard_b2_44_88 hk (by omega) (by omega)
      · exact sSlice_cover (base := 192) (lo := 88) (len := 40) sGuard_b2_88_128 hk (by omega) (by omega)
  · intro k hk hfk
    rw [sb0Procs_len, sb1Procs_len, sb2Procs_len] at hfk; subst hfk
    have hk107 : k < 107 := sb3Procs_len ▸ hk
    by_cases h1 : k < 54
    · exact sSlice_cover (base := 320) (lo := 0) (len := 54) sGuard_b3_0_54 hk (by omega) (by omega)
    · exact sSlice_cover (base := 320) (lo := 54) (len := 53) sGuard_b3_54_107 hk (by omega) (by omega)

theorem corC1Simple_other_nonrec :
    ∀ f s, f ≠ 0 → f ≠ corC1SimpleIdx "eulerColor" →
      corC1SimpleProg.procs[f]? = some s → ∀ g, s.Calls g → f < g := by
  rw [sIdx_key_eqs.2.1]
  intro f s hf0 hf2 hs g hg
  by_cases hf1 : f = 1
  · subst hf1
    have hopen : (appCOpenDictMod corC1SimpleCProg corC1SimpleExtCfg.toExtendToCfg
        simpleBatchAppCCfg rdictKMin "rdictInit").Placed corC1SimpleProg corC1SimpleIdx :=
      corC1Simple_placed_of_mem (by
        simp only [corC1SimpleMods, corC1FullMods4, corC1SimpleHeadMods, List.mem_append, List.mem_cons]
        exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inl trivial)))))
    have h1 := hopen.get (n := "appCOpenDict") (by simp [appCOpenDictMod]; rfl)
    rw [sIdx_key_eqs.1] at h1; rw [h1] at hs
    have hseq : s = _ := (Option.some.inj hs).symm; subst hseq
    simp only [appCOpenDictProg, Stmt.Calls, false_or, or_false] at hg
    rcases hg with rfl | rfl
    · exact sIdx_key_eqs.2.2.2.2.1
    · rw [sIdx_key_eqs.2.2.1]; omega
  · exact (corC1SimpleProg_guard_ge3 (by omega) hs).1 g hg

/-- Complete `CorC1SimpleGuarded` certificate for `corC1SimpleProg`. -/
theorem corC1SimpleGuarded : CorC1SimpleGuarded corC1SimpleLayout where
  h0_init := sIdx_key_eqs.2.2.2.2.2.1
  h0_open := by change 0 < corC1SimpleIdx "appCOpenDict"; rw [sIdx_key_eqs.1]; omega
  h0_eul := by change 0 < corC1SimpleIdx "eulerColor"; rw [sIdx_key_eqs.2.1]; omega
  h0_c2 := sIdx_key_eqs.2.2.2.2.2.2.1
  h0_c4 := sIdx_key_eqs.2.2.2.2.2.2.2.1
  h0_wo := sIdx_key_eqs.2.2.2.2.2.2.2.2.1
  heul_deg := by change corC1SimpleIdx "eulerColor" < corC1SimpleIdx "subMaxDeg"; rw [sIdx_key_eqs.2.1]; exact sIdx_key_eqs.2.2.2.2.2.2.2.2.2.1
  heul_base := by change corC1SimpleIdx "eulerColor" < corC1SimpleIdx "baseCaseColor"; rw [sIdx_key_eqs.2.1]; exact sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.1
  heul_prep := by change corC1SimpleIdx "eulerColor" < corC1SimpleIdx "eulerPrepPart"; rw [sIdx_key_eqs.2.1]; exact sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.1
  heul_post := by change corC1SimpleIdx "eulerColor" < corC1SimpleIdx "eulerPostComb"; rw [sIdx_key_eqs.2.1]; exact sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.1
  heul_ext := by dsimp only [corC1SimpleLayout]; rw [sIdx_key_eqs.2.1]; have := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
  hother_nonrec := corC1Simple_other_nonrec

private theorem corC1Simple_noClear_of_ge3 {start : ℕ} (h3 : 3 ≤ start) (hne : start ≠ 325) :
    ∀ g, corC1SimpleProg.Reaches start g → g ≠ corC1SimpleDP.fClear := by
  rw [corC1SimpleDP_fClear, sIdx_key_eqs.2.2.2.1]
  exact not_reaches_from_of_noDirectCall_ge hne
    (fun f s hf hs g hg => (corC1SimpleProg_guard_ge3 (by omega) hs).1 g hg)
    (fun f s hf hs g hg => ((corC1SimpleProg_guard_ge3 (by omega) hs).2 g hg).2)

theorem corC1Simple_noClear_init :
    ∀ g, corC1SimpleProg.Reaches corC1SimpleDP.fInit g → g ≠ corC1SimpleDP.fClear := by
  rw [corC1SimpleDP_fInit, sIdx_key_eqs.2.2.1]
  exact corC1Simple_noClear_of_ge3 (by omega) (by omega)

theorem corC1Simple_noClear_ext :
    ∀ g, corC1SimpleProg.Reaches (corC1SimpleIdx "extendTo") g → g ≠ corC1SimpleDP.fClear :=
  corC1Simple_noClear_of_ge3 sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)

theorem corC1Simple_noClear_vbatch :
    ∀ g, corC1SimpleProg.Reaches (corC1SimpleIdx "vizingBatch") g → g ≠ corC1SimpleDP.fClear :=
  corC1Simple_noClear_of_ge3 sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by have := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2; omega)

theorem corC1Simple_noInit_ext :
    ∀ g, corC1SimpleProg.Reaches (corC1SimpleIdx "extendTo") g → g ≠ corC1SimpleIdx "rdictInit" := by
  rw [sIdx_key_eqs.2.2.1]
  exact not_reaches_from_of_noDirectCall_ge
    (by have := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega)
    (fun f s hf hs g hg =>
      have hge3 := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (corC1SimpleProg_guard_ge3 (by omega) hs).1 g hg)
    (fun f s hf hs g hg =>
      have hge3 := sIdx_key_eqs.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      ((corC1SimpleProg_guard_ge3 (by omega) hs).2 g hg).1)

end Vizing.FinalC1
