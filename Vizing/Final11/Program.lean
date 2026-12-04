module

public import Vizing.Final11.BatchBridge
public import Vizing.Final11.LinkTools
public import Vizing.Sec10Prog.Theorem11
public import Vizing.ExtendProg.Bundle
public import Vizing.Sec7Prog.ExtendBridge
public import Vizing.Sec8Prog.ExtendBridge
public import Vizing.DictWrap.BackendPriv
public import Vizing.FanProg.VizingUProg

/-!
# The unified Theorem 1.1 WordRAM program (`Vizing/Final11/Program.lean`)

Assembles a single WordRAM program `vizingProgram` (procedure `0` = `vizingMain`) linking every
module executed by Theorem 1.1 (`EdgeColoringStatement`) in four clean topological blocks
(`vizingHeadMods c ++ vizingSec7FanMods ++ sec8CoreMods ++ rdictModules`, with `"eulerColor"` the
sole recursive guarded procedure):

1. **Block 0 (`vizingHeadMods c` — main, Section 10, `Wrap-Up`, `Extend-To`):**
   `vizingMainMod`, `log2WordMod`, `initRangeMod`, `eulerColorMod`, `wrapUpMod`, `wrapUpDetMod`,
   `writeOutputMod`, `sec10BaseMod`, `graphMod`, and `extendToMod` (the 15 `Extend-To`
   procedures from `Vizing/ExtendProg/`).
2. **Block 1 (`vizingSec7FanMods` — Section 7 `Construct-U-Fans`, batch Lemma 4.2, Section 5.3):**
   `sec7ProgMod` (the 62 `Construct-U-Fans` procedures from `Vizing/Sec7Prog/`),
   `vizingBatchMod` (2 procedures) and `batchSharedMod` (6 procedures) from
   `Vizing/BatchProg/SimpleBundle.lean`, `fanProgMod` (4 procedures), `fanProgUMod`
   (4 procedures), and `fanCommonMod` (2 procedures).
3. **Block 2 (`sec8CoreMods` — Section 8 `Color-U-Fans` + Section 9 DS):**
   `sec8Mod`, `ds9CoreMods` (`ds9DetMod`, `ds9SampleMod`, `dllMod`, `vsetsMod`, `idxSetMod`,
   `colorCountMod`, `ds9RandLeafMod`), and `sec8Pow2LeafMod` (`"nextPow2Mask"`).
4. **Block 3 (`rdictModules` — restarting dictionary + `WordRAM.Std`):**
   `rdictMod` and `dictModules` (Proposition 5.6 backend, `limbs*`, and `arrayMod` at the very
   end, shared by `sec10BaseMod`, `graphMod`, and `dictModules`).

## Breaking the `cProg` / `derecMinC` circularity
`vizingMainProg` embeds the compile-time linear-word-size constant `cProg` as a `.const` literal
for computing `bWord = w / 2`. Because `WordRAM.Derec.stmtLen` and `WordRAM.Derec.stmtRegBound`
depend only on AST shape and not on `.const` values, `derecMinC (vizingProgramAt c)` is invariant
in `c` (`derecMinC_vizingProgramAt`). Setting
`vizingCProg := max vizingMainCfg.mainLinearWordC (derecMinC (vizingProgramAt 0))` and
`vizingProgram := vizingProgramAt vizingCProg` satisfies both
`vizingMainCfg.mainLinearWordC ≤ vizingCProg` and `derecMinC vizingProgram ≤ vizingCProg` with no
circularity.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std WordRAM.Derec
open Vizing Vizing.DS9 Vizing.FanProg Vizing.BatchProg Vizing.Sec7Prog Vizing.Sec8Prog
open Vizing.ExtendProg Vizing.DictWrap

namespace Vizing.Final11

/-! ### 1. Fixed Theorem 1.1 configuration (`vizingMainCfg`) -/

/-- `Construct-U-Fans` configuration constants realized by `Vizing/Sec7Prog/SplitConstructProg.lean`
(`2 * n` vertex scratch, `37 * m' + 34` edge scratch, `constCuf = 430100`). -/
abbrev vizingCufCfg : ConstructUFansProgCfg := sec7ConstructUFansProgCfg

/-- Combined `Extend-To` configuration pairing `sec7ConstructUFansProgCfg` with
`sec8ColorUFansProgCfg`. -/
def vizingExtProgCfg : ExtendToProgCfg where
  cuf := vizingCufCfg
  col := sec8ColorUFansProgCfg

/-- Fixed top-level configuration for Theorem 1.1: `vizingExtProgCfg.toExtendToGenCfg` (`Extend-To`),
`vizingBatchCfg` (batch Lemma 4.2), and `rdictKMin = 2 ^ 69` (dictionary minimum capacity). -/
def vizingMainCfg : MainCfg where
  extCfg := vizingExtProgCfg.toExtendToGenCfg
  vCfg := vizingBatchCfg
  dpKMin := rdictKMin
  hdpKMin := rdictKMin_ge_two

/-! ### 2. Four-block module layout and `vizingProgram` -/

/-- Top-level Theorem 1.1 modules after `vizingMain` and before `sec7ProgMod`. -/
def vizingHeadTopMods : List (Module String) :=
  [log2WordMod,
   initRangeMod,
   eulerColorMod "extendTo",
   wrapUpMod "extendTo" "vizingBatch",
   wrapUpDetMod,
   writeOutputMod,
   sec10BaseMod,
   graphMod,
   extendToMod vizingExtProgCfg "constructUFansExtend" "colorUFansExtend"]

/-- Block 0: `vizingMain` followed by `vizingHeadTopMods`. -/
def vizingHeadMods (c : ℕ) : List (Module String) :=
  vizingMainMod vizingMainCfg c "rdictInit" :: vizingHeadTopMods

/-- Block 1: Section 7 `Construct-U-Fans`, batch Lemma 4.2, and Section 5.3 fan modules. -/
def vizingSec7FanMods : List (Module String) :=
  [sec7ProgMod,
   vizingBatchMod,
   batchSharedMod,
   fanProgMod,
   fanProgUMod,
   fanCommonMod]

/-- Full module list for Theorem 1.1 in four topological blocks:
`vizingHeadMods c ++ vizingSec7FanMods ++ sec8CoreMods ++ rdictModules`. -/
def vizingMods (c : ℕ) : List (Module String) :=
  vizingHeadMods c ++ vizingSec7FanMods ++ sec8CoreMods ++ rdictModules

/-- Linked Theorem 1.1 program at compile-time word-size constant `c`. -/
def vizingProgramAt (c : ℕ) : Program :=
  link (vizingMods c)

/-- Procedure-name index map of `vizingMods c` (independent of `c`). -/
def vizingIdx : String → ℕ :=
  linkIndex (vizingMods 0)

theorem linkNames_vizingHeadMods (c : ℕ) :
    linkNames (vizingHeadMods c) = linkNames (vizingHeadMods 0) := rfl

theorem linkNames_vizingMods (c : ℕ) :
    linkNames (vizingMods c) = linkNames (vizingMods 0) := rfl

theorem linkIndex_vizingMods (c : ℕ) :
    linkIndex (vizingMods c) = vizingIdx := rfl

/-- Dictionary entry-point descriptor for `vizingProgram` (`memSize = rdictMemSize`,
`kMin = rdictKMin = 2 ^ 69`). -/
def vizingDP : RDictProcs :=
  rdictProcsOf vizingIdx

/-! ### 3. Breaking the `derecMinC` / `cProg` circularity -/

private theorem vizingMainProg_stmtLen_eq (vArrays pSlope pConst capConst kMin c₁ c₂
    log2P rdictInitP initRangeP eulerP wrapUpP writeOutP : ℕ) :
    stmtLen (vizingMainProg vArrays pSlope pConst capConst kMin c₁
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP) =
    stmtLen (vizingMainProg vArrays pSlope pConst capConst kMin c₂
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP) := rfl

private theorem vizingMainProg_stmtRegBound_eq (vArrays pSlope pConst capConst kMin c₁ c₂
    log2P rdictInitP initRangeP eulerP wrapUpP writeOutP : ℕ) :
    stmtRegBound (vizingMainProg vArrays pSlope pConst capConst kMin c₁
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP) =
    stmtRegBound (vizingMainProg vArrays pSlope pConst capConst kMin c₂
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP) := rfl

/-- `derecMinC (vizingProgramAt c)` is invariant in `c` because `c` only enters `.const c`
inside procedure `0` (`vizingMainProg`), which affects neither `stmtLen` nor `stmtRegBound`. -/
theorem derecMinC_vizingProgramAt (c : ℕ) :
    derecMinC (vizingProgramAt c) = derecMinC (vizingProgramAt 0) := by
  let tailMods : List (Module String) :=
    vizingHeadTopMods ++ vizingSec7FanMods ++ sec8CoreMods ++ rdictModules
  have hprocs : ∀ k, (vizingProgramAt k).procs =
      vizingMainProg vizingMainCfg.vertArrays vizingMainCfg.poolSlope vizingMainCfg.poolConst
        vizingMainCfg.dictCapConst vizingMainCfg.dpKMin k
        (vizingIdx "log2Word") (vizingIdx "rdictInit") (vizingIdx "initRange")
        (vizingIdx "eulerColor") (vizingIdx "wrapUp") (vizingIdx "writeOutput") ::
      (linkProcs tailMods).map (fun nb => nb.2 vizingIdx) := by
    intro k
    change ((linkProcs (vizingMods k)).map (fun nb => nb.2 (linkIndex (vizingMods k)))) = _
    rw [linkIndex_vizingMods k]
    rfl
  have hlen : (vizingProgramAt c).procs.length = (vizingProgramAt 0).procs.length := by
    rw [hprocs c, hprocs 0]; rfl
  have hcomp : (compileProg (vizingProgramAt c)).length =
      (compileProg (vizingProgramAt 0)).length := by
    simp only [compileProg, compileProcsAux_length]
    rw [hprocs c, hprocs 0]
    simp only [List.map_cons, List.sum_cons, procLen]
    rw [vizingMainProg_stmtLen_eq (c₁ := c) (c₂ := 0)]
  have hreg : progRegBound (vizingProgramAt c) = progRegBound (vizingProgramAt 0) := by
    unfold progRegBound
    rw [hprocs c, hprocs 0]
    -- `rw`, not `simp only`: `simp only` would leave `List.foldr_cons` to the kernel's
    -- definitional unfolding, and some kernels then evaluate the whole program.
    rw [List.foldr_cons, List.foldr_cons]
    rw [vizingMainProg_stmtRegBound_eq (c₁ := c) (c₂ := 0)]
  unfold derecMinC
  rw [hlen, hcomp, hreg]

/-- Fixed compile-time linear-word-size constant for Theorem 1.1:
`max vizingMainCfg.mainLinearWordC (derecMinC (vizingProgramAt 0))`. -/
def vizingCProg : ℕ :=
  max vizingMainCfg.mainLinearWordC (derecMinC (vizingProgramAt 0))

/-- The unified Theorem 1.1 WordRAM program (`procedure 0 = vizingMain`). -/
def vizingProgram : Program :=
  vizingProgramAt vizingCProg

theorem vizingCProg_ge_lin : vizingMainCfg.mainLinearWordC ≤ vizingCProg :=
  le_max_left _ _

theorem vizingCProg_ge_derec : derecMinC vizingProgram ≤ vizingCProg := by
  unfold vizingProgram
  rw [derecMinC_vizingProgramAt]
  exact le_max_right _ _

/-! ### 4. Distinct procedure names and module placement -/

private theorem linkNames_append' (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

theorem vizingHeadMods0_nodup : (linkNames (vizingHeadMods 0)).Nodup :=
  nodup_of_check16 (by decide)

theorem vizingSec7FanMods_nodup : (linkNames vizingSec7FanMods).Nodup :=
  nodup_of_check16 (by decide)

private theorem disjoint_head_sec7Fan :
    ∀ a ∈ linkNames (vizingHeadMods 0), ∀ b ∈ linkNames vizingSec7FanMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_head_sec8 :
    ∀ a ∈ linkNames (vizingHeadMods 0), ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_head_rdict :
    ∀ a ∈ linkNames (vizingHeadMods 0), ∀ b ∈ linkNames rdictModules, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sec7Fan_sec8 :
    ∀ a ∈ linkNames vizingSec7FanMods, ∀ b ∈ linkNames sec8CoreMods, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sec7Fan_rdict :
    ∀ a ∈ linkNames vizingSec7FanMods, ∀ b ∈ linkNames rdictModules, a ≠ b :=
  disjoint_of_check16 (by decide)

private theorem disjoint_sec8_rdict :
    ∀ a ∈ linkNames sec8CoreMods, ∀ b ∈ linkNames rdictModules, a ≠ b :=
  disjoint_of_check16 (by decide)

/-- All procedure names across all modules of `vizingProgramAt 0` are pairwise distinct. -/
theorem vizingMods0_nodup : (linkNames (vizingMods 0)).Nodup := by
  rw [vizingMods, linkNames_append', linkNames_append', linkNames_append']
  have h01 : (linkNames (vizingHeadMods 0) ++ linkNames vizingSec7FanMods).Nodup :=
    List.nodup_append.mpr ⟨vizingHeadMods0_nodup, vizingSec7FanMods_nodup, disjoint_head_sec7Fan⟩
  have h012 :
      ((linkNames (vizingHeadMods 0) ++ linkNames vizingSec7FanMods) ++
        linkNames sec8CoreMods).Nodup := by
    refine List.nodup_append.mpr ⟨h01, sec8CoreMods_nodup, ?_⟩
    intro a ha b hb
    rcases List.mem_append.mp ha with h0 | h1
    · exact disjoint_head_sec8 a h0 b hb
    · exact disjoint_sec7Fan_sec8 a h1 b hb
  refine List.nodup_append.mpr ⟨h012, rdictModules_nodup, ?_⟩
  intro a ha b hb
  rcases List.mem_append.mp ha with h01' | h2
  · rcases List.mem_append.mp h01' with h0 | h1
    · exact disjoint_head_rdict a h0 b hb
    · exact disjoint_sec7Fan_rdict a h1 b hb
  · exact disjoint_sec8_rdict a h2 b hb

/-- All procedure names across all modules of `vizingProgram` are pairwise distinct. -/
theorem vizingMods_nodup : (linkNames (vizingMods vizingCProg)).Nodup := by
  rw [linkNames_vizingMods]
  exact vizingMods0_nodup

theorem vizingIdx_main : vizingIdx "vizingMain" = 0 := rfl

theorem vizing_placed_of_mem {M : Module String} (hM : M ∈ vizingMods vizingCProg) :
    M.Placed vizingProgram vizingIdx := by
  have h := link_placed vizingMods_nodup hM
  rw [linkIndex_vizingMods] at h
  exact h

theorem vizing_placed_of_headTop {M : Module String} (hM : M ∈ vizingHeadTopMods) :
    M.Placed vizingProgram vizingIdx :=
  vizing_placed_of_mem (by
    simp only [vizingMods, vizingHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inr hM))))

theorem vizing_placed_of_sec7Fan {M : Module String} (hM : M ∈ vizingSec7FanMods) :
    M.Placed vizingProgram vizingIdx :=
  vizing_placed_of_mem (by
    simp only [vizingMods, List.mem_append]
    exact Or.inl (Or.inl (Or.inr hM)))

theorem vizing_placed_of_sec8Core {M : Module String} (hM : M ∈ sec8CoreMods) :
    M.Placed vizingProgram vizingIdx :=
  vizing_placed_of_mem (by
    simp only [vizingMods, List.mem_append]
    exact Or.inl (Or.inr hM))

theorem vizing_rdictModules_mem : ∀ m ∈ rdictModules, m ∈ vizingMods vizingCProg := by
  intro m hm
  simp only [vizingMods, List.mem_append]
  exact Or.inr hm

/-- Every module of `Vizing.Dict.dictModules` is placed in `vizingProgram` at `vizingIdx`,
derived from `vizing_placed_of_mem` and `vizing_rdictModules_mem`. -/
theorem vizing_dictModules_placed :
    ∀ m ∈ Vizing.Dict.dictModules, m.Placed vizingProgram vizingIdx :=
  fun m hm => vizing_placed_of_mem (vizing_rdictModules_mem m (List.mem_cons_of_mem _ hm))

theorem vizing_placed_main :
    (vizingMainMod vizingMainCfg vizingCProg "rdictInit").Placed vizingProgram vizingIdx :=
  vizing_placed_of_mem (by
    simp only [vizingMods, vizingHeadMods, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inl (Or.inl (Or.inl trivial))))

theorem vizing_placed_log2 : log2WordMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_init : initRangeMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_euler : (eulerColorMod "extendTo").Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_wrap :
    (wrapUpMod "extendTo" "vizingBatch").Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_wrapDet : wrapUpDetMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_wo : writeOutputMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_sec10 : sec10BaseMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_graph : graphMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_extendTo :
    (extendToMod vizingExtProgCfg "constructUFansExtend" "colorUFansExtend").Placed
      vizingProgram vizingIdx :=
  vizing_placed_of_headTop (by simp [vizingHeadTopMods])

theorem vizing_placed_sec7 : sec7ProgMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_vizingBatch : vizingBatchMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_batchShared : batchSharedMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_fan : fanProgMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_fanU : fanProgUMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_fanCommon : fanCommonMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec7Fan (by simp [vizingSec7FanMods])

theorem vizing_placed_sec8 : sec8Mod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec8Core (by simp [sec8CoreMods])

theorem vizing_placed_pow2 : sec8Pow2LeafMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_sec8Core (by simp [sec8CoreMods])

theorem vizing_placed_array : arrayMod.Placed vizingProgram vizingIdx :=
  vizing_placed_of_mem (vizing_rdictModules_mem arrayMod (by simp [rdictModules, Dict.dictModules]))

/-! ### 5. Non-hashness, `DS9Placed`, `Sec8Placed`, `BatchSimplePlaced`, and `ExtendToPlaced` -/

private def rdictEntryNames : List String :=
  ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"]

private theorem mem_rdictModules_of_rdictEntry {r : String} (hr : r ∈ rdictEntryNames) :
    r ∈ linkNames rdictModules := by
  have h : rdictEntryNames.all (fun s => decide (s ∈ linkNames rdictModules)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp h r hr)

private theorem mem_vizingMods0_of_rdictModules {s : String} (hs : s ∈ linkNames rdictModules) :
    s ∈ linkNames (vizingMods 0) := by
  rw [vizingMods, linkNames_append']
  exact List.mem_append_right _ hs

private theorem notHash_of_ne_rdictEntry {s : String} (hs : s ∈ linkNames (vizingMods 0))
    (hne : ∀ r ∈ rdictEntryNames, s ≠ r) :
    (rdictProcsOfIdx vizingIdx).isHash (vizingIdx s) = false := by
  rw [RDictProcs.isHash_eq_false_iff]
  dsimp only [rdictProcsOfIdx, vizingIdx]
  have h1 : ∀ r ∈ rdictEntryNames, linkIndex (vizingMods 0) s ≠ linkIndex (vizingMods 0) r :=
    fun r hr => linkIndex_ne_of_ne hs (mem_vizingMods0_of_rdictModules (mem_rdictModules_of_rdictEntry hr))
      (hne r hr)
  exact ⟨h1 "rdictInit" (by simp [rdictEntryNames]),
    h1 "rdictLookup" (by simp [rdictEntryNames]),
    h1 "rdictInsert" (by simp [rdictEntryNames]),
    h1 "rdictDelete" (by simp [rdictEntryNames]),
    h1 "rdictClear" (by simp [rdictEntryNames])⟩

private theorem notHash_of_mem_head {s : String} (hs : s ∈ linkNames (vizingHeadMods 0)) :
    (rdictProcsOfIdx vizingIdx).isHash (vizingIdx s) = false :=
  notHash_of_ne_rdictEntry
    (by
      rw [vizingMods, linkNames_append', linkNames_append', linkNames_append']
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hs)))
    (fun r hr => disjoint_head_rdict s hs r (mem_rdictModules_of_rdictEntry hr))

theorem notHash_of_mem_sec7Fan {s : String} (hs : s ∈ linkNames vizingSec7FanMods) :
    (rdictProcsOfIdx vizingIdx).isHash (vizingIdx s) = false :=
  notHash_of_ne_rdictEntry
    (by
      rw [vizingMods, linkNames_append', linkNames_append', linkNames_append']
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hs)))
    (fun r hr => disjoint_sec7Fan_rdict s hs r (mem_rdictModules_of_rdictEntry hr))

private theorem notHash_of_mem_sec8Core {s : String} (hs : s ∈ linkNames sec8CoreMods) :
    (rdictProcsOfIdx vizingIdx).isHash (vizingIdx s) = false :=
  notHash_of_ne_rdictEntry
    (by
      rw [vizingMods, linkNames_append', linkNames_append']
      exact List.mem_append_left _ (List.mem_append_right _ hs))
    (fun r hr => disjoint_sec8_rdict s hs r (mem_rdictModules_of_rdictEntry hr))

theorem vizing_rdictDistinct : (rdictProcsOfIdx vizingIdx).Distinct := by
  have hne : ∀ a b, a ∈ rdictEntryNames → b ∈ rdictEntryNames → a ≠ b →
      vizingIdx a ≠ vizingIdx b := fun a b ha hb hab =>
    linkIndex_ne_of_ne
      (mem_vizingMods0_of_rdictModules (mem_rdictModules_of_rdictEntry ha))
      (mem_vizingMods0_of_rdictModules (mem_rdictModules_of_rdictEntry hb)) hab
  dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
  exact ⟨hne "rdictInit" "rdictLookup" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictInsert" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInit" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictInsert" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictLookup" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInsert" "rdictDelete" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictInsert" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide),
    hne "rdictDelete" "rdictClear" (by simp [rdictEntryNames]) (by simp [rdictEntryNames]) (by decide)⟩

theorem vizing_hhash_nonDict :
    ∀ name ∈ theorem11NonDictNames, vizingDP.isHash (vizingIdx name) = false := by
  have hhead : theorem11NonDictNames.all (fun s =>
      decide (s ∈ linkNames (vizingHeadMods 0)) || decide (s = "fill")) = true := by decide
  have hfill_mem : "fill" ∈ linkNames rdictModules := by decide
  intro name hm
  change (rdictProcsOfIdx vizingIdx).isHash (vizingIdx name) = false
  have hor := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hhead name hm)
  rcases hor with h1 | h2
  · exact notHash_of_mem_head (of_decide_eq_true h1)
  · have hfeq : name = "fill" := of_decide_eq_true h2
    subst hfeq
    exact notHash_of_ne_rdictEntry (mem_vizingMods0_of_rdictModules hfill_mem)
      (fun r hr => by
        simp only [rdictEntryNames, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl <;> decide)

theorem vizing_ds9Placed : DS9Placed vizingProgram vizingIdx := by
  have hds9 : ∀ m ∈ ds9CoreMods, m ∈ sec8CoreMods := by
    intro m hm
    simp only [sec8CoreMods, List.mem_append]
    exact Or.inl (Or.inr hm)
  exact {
    det := vizing_placed_of_sec8Core (hds9 ds9DetMod (by simp [ds9CoreMods]))
    sample := vizing_placed_of_sec8Core (hds9 ds9SampleMod (by simp [ds9CoreMods]))
    dll := vizing_placed_of_sec8Core (hds9 dllMod (by simp [ds9CoreMods]))
    vsets := vizing_placed_of_sec8Core (hds9 vsetsMod (by simp [ds9CoreMods]))
    idxSet := vizing_placed_of_sec8Core (hds9 idxSetMod (by simp [ds9CoreMods]))
    cc := vizing_placed_of_sec8Core (hds9 colorCountMod (by simp [ds9CoreMods]))
    randLeaf := vizing_placed_of_sec8Core (hds9 ds9RandLeafMod (by simp [ds9CoreMods]))
    rdictDistinct := vizing_rdictDistinct
    notHash := fun name hmem => notHash_of_mem_sec8Core (by
      rw [sec8CoreMods, linkNames_append', linkNames_append']
      exact List.mem_append_left _ (List.mem_append_right _ hmem))
  }

theorem vizing_sec8Placed : Sec8Placed vizingProgram vizingIdx :=
  { sec8 := vizing_placed_sec8
    ds9 := vizing_ds9Placed
    pow2 := vizing_placed_pow2 "nextPow2Mask" _ (by simp [sec8Pow2LeafMod]; rfl)
    notHashSec8 := fun name hmem => notHash_of_mem_sec8Core (by
      rw [sec8CoreMods, linkNames_append', linkNames_append']
      refine List.mem_append_left _ (List.mem_append_left _ ?_)
      simpa [linkNames, linkProcs, Module.names] using hmem)
    notHashPow2 := notHash_of_mem_sec8Core (by
      rw [sec8CoreMods, linkNames_append']
      exact List.mem_append_right _ (by simp [linkNames, linkProcs, sec8Pow2LeafMod])) }

theorem vizing_batchSimplePlaced : BatchSimplePlaced vizingProgram vizingIdx := by
  have hbatch_sub : vizingBatchMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  have hshared_sub : batchSharedMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  have hfan_sub : fanProgMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  exact {
    batch := vizing_placed_vizingBatch
    fan := vizing_placed_fan
    shared := {
      shared := vizing_placed_batchShared
      ds9 := vizing_ds9Placed
      notHash := fun nm hm =>
        notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hshared_sub nm hm))
    }
    notHashBatch := fun nm hm =>
      notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hbatch_sub nm hm))
    notHashFan := fun nm hm =>
      notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hfan_sub nm hm))
  }

theorem vizing_extendToPlaced :
    ExtendToPlaced vizingExtProgCfg "constructUFansExtend" "colorUFansExtend"
      vizingProgram vizingIdx := by
  have hext_sub :
      (extendToMod vizingExtProgCfg "constructUFansExtend" "colorUFansExtend").names.all
      (fun s => decide (s ∈ linkNames (vizingHeadMods 0))) = true := by decide
  exact {
    ds9 := vizing_ds9Placed
    ext := vizing_placed_extendTo
    notHash := fun nm b hmem =>
      notHash_of_mem_head (of_decide_eq_true (List.all_eq_true.mp hext_sub nm
        (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩)))
  }

theorem vizing_sec7Placed : Sec7Placed vizingProgram vizingIdx := by
  have hsec7_sub : sec7ProgMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  have hfanU_sub : fanProgUMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  have hfanC_sub : fanCommonMod.names.all
      (fun s => decide (s ∈ linkNames vizingSec7FanMods)) = true := by decide
  exact {
    sec7 := vizing_placed_sec7
    fanU := vizing_placed_fanU
    fanCommon := vizing_placed_fanCommon
    ds9 := vizing_ds9Placed
    notHashSec7 := fun nm hm =>
      notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hsec7_sub nm hm))
    notHashFanU := fun nm hm =>
      notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hfanU_sub nm hm))
    notHashFanCommon := fun nm hm =>
      notHash_of_mem_sec7Fan (of_decide_eq_true (List.all_eq_true.mp hfanC_sub nm hm))
  }

end Vizing.Final11
