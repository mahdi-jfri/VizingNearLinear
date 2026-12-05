module

public import Vizing.Sec7Prog.Module
public import Vizing.ExtendProg.CalleeSpecs

/-!
# Placed Section 7 specifications and `Extend-To` callee bridge (`Vizing/Sec7Prog/ExtendBridge.lean`)

Discharges `Vizing.ExtendProg.ConstructUFansProgMeets` (`Vizing/ExtendProg/CalleeSpecs.lean`,
Lemma 6.2) for any program `p` that places `sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, and
`ds9CoreMods` (`Sec7Placed p idx`) — and concretely for the standalone natively non-recursive
program `sec7Prog` (`sec7Prog_placed`, `sec7Prog_extend_specs`):

* `Sec7Placed p idx`: placement predicate bundling `sec7ProgMod.Placed p idx`,
  `fanProgUMod.Placed p idx`, `fanCommonMod.Placed p idx`, `DS9Placed p idx`, and non-collision
  with the 5 dictionary oracle slots.
* `sec7_placed_constructUFansSplit_omeets` and `sec7_placed_constructUFans_omeets`: placed
  Lemma 6.2 theorems for `idx "constructUFansSplit"` and `idx "constructUFans"`.
* **`sec7_placed_constructUFansProgMeets`**: discharges
  `ConstructUFansProgMeets sec7ConstructUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p
  (idx "constructUFansExtend")` for every word size `w`, every private dictionary predicate
  `isPriv : ℕ → Bool`, and any dictionary parameters `(memSize, kMin)` (defaulting to
  `703 * k + 716`, `2`).
* `Sec7ExtendSpecs`, `sec7_placed_extend_specs`, `sec7Prog_placed`, `sec7Prog_extend_specs`:
  `O(1)`-`whnf` wrapper structure and non-vacuous concrete instantiation on `sec7Prog`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.FanProg Vizing.ExtendProg

/-! ### 1. Placement predicate `Sec7Placed` and helper accessors -/

/-- Placement of `sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, and `ds9CoreMods` inside a linked
program `p` at index map `idx`, with none of their procedures colliding with the 5 dictionary
oracle slots. -/
structure Sec7Placed (p : Program) (idx : String → ℕ) : Prop where
  sec7 : sec7ProgMod.Placed p idx
  fanU : fanProgUMod.Placed p idx
  fanCommon : fanCommonMod.Placed p idx
  ds9 : DS9Placed p idx
  notHashSec7 : ∀ nm ∈ sec7ProgMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanU : ∀ nm ∈ fanProgUMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanCommon : ∀ nm ∈ fanCommonMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false

private theorem isHash_rdictProcsOfIdx_eq (idx : String → ℕ)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ) (keyBound : Option ℕ) (f : ℕ) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash f = (rdictProcsOfIdx idx).isHash f := rfl

private theorem Sec7Placed.sec7_both {p : Program} {idx : String → ℕ} (hP : Sec7Placed p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ sec7ProgMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHashSec7 nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.sec7 nm b hmem⟩

private theorem Sec7Placed.fanU_both {p : Program} {idx : String → ℕ} (hP : Sec7Placed p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ fanProgUMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHashFanU nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.fanU nm b hmem⟩

private theorem Sec7Placed.fanCommon_both {p : Program} {idx : String → ℕ} (hP : Sec7Placed p idx)
    (nm : String) (b : Body String) (hmem : (nm, b) ∈ fanCommonMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHashFanCommon nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.fanCommon nm b hmem⟩

private theorem noOracle_leaf {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hno : ∀ g, ¬ body.DirectCalls g) : p.NoOracle O f :=
  noOracle_of_directCalls hO hproc fun g hg => absurd hg (hno g)

/-- `NoOracle` witnesses for the 13 oracle-free DS9/`idxSet` procedures called by Section 7 and
`fanProgUMod`. -/
private structure Sec7DS9NoOracle (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  idxInit : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetInit")
  idxSize : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetSize")
  idxMem : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetMem")
  idxCopy : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetCopy")
  idxIns : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetInsert")
  idxDel : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetDelete")
  idxClr : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "idxSetClear")
  colGet : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "colGet")
  colFirstEnd : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "colFirstEnd")
  colOtherEnd : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "colOtherEnd")
  uMissingColor : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "uMissingColor")
  uReadComp : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "uReadComp")
  uEdgesOfColorCopy : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) (idx "uEdgesOfColorCopy")

private theorem sec7_ds9_noOracle {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec7DS9NoOracle w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  let O := rdictOracle w dp isPriv
  have hcall : ∀ nm ∈ linkNames ds9CoreMods, O.call (idx nm) = none := fun nm hnm =>
    rdictOracle_call_of_not_isHash (by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHash nm hnm)
  have hIdxGet : p.NoOracle O (idx "idxSetGet") :=
    noOracle_leaf (hcall "idxSetGet" (by decide))
      (hP.idxSet "idxSetGet" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetGet, Stmt.DirectCalls] at h
  have hVAny : p.NoOracle O (idx "vsetsAny") :=
    noOracle_of_directCalls (hcall "vsetsAny" (by decide))
      (hP.vsets "vsetsAny" _ (by simp [vsetsMod]; rfl))
      fun _ h => by simp only [vsetsAny, Stmt.DirectCalls, or_false, false_or] at h; subst h; exact hIdxGet
  have hDllCopy : p.NoOracle O (idx "ds9DllCopy") :=
    noOracle_leaf (hcall "ds9DllCopy" (by decide))
      (hP.dll "ds9DllCopy" _ (by simp [dllMod]; rfl))
      fun _ h => by simp [dllCopy, Stmt.DirectCalls] at h
  exact {
    idxInit := noOracle_leaf (hcall "idxSetInit" (by decide))
      (hP.idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetInit, Stmt.DirectCalls] at h
    idxSize := noOracle_leaf (hcall "idxSetSize" (by decide))
      (hP.idxSet "idxSetSize" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetSize, Stmt.DirectCalls] at h
    idxMem := noOracle_leaf (hcall "idxSetMem" (by decide))
      (hP.idxSet "idxSetMem" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetMem, Stmt.DirectCalls] at h
    idxCopy := noOracle_leaf (hcall "idxSetCopy" (by decide))
      (hP.idxSet "idxSetCopy" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetCopy, forRange, forUp, Stmt.DirectCalls] at h
    idxIns := noOracle_leaf (hcall "idxSetInsert" (by decide))
      (hP.idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetInsert, Stmt.DirectCalls] at h
    idxDel := noOracle_leaf (hcall "idxSetDelete" (by decide))
      (hP.idxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetDelete, Stmt.DirectCalls] at h
    idxClr := noOracle_leaf (hcall "idxSetClear" (by decide))
      (hP.idxSet "idxSetClear" _ (by simp [idxSetMod]; rfl))
      fun _ h => by simp [idxSetClear, forRange, forUp, Stmt.DirectCalls] at h
    colGet := noOracle_leaf (hcall "colGet" (by decide))
      (hP.det "colGet" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp [colGet, Stmt.DirectCalls] at h
    colFirstEnd := noOracle_leaf (hcall "colFirstEnd" (by decide))
      (hP.det "colFirstEnd" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp [colFirstEnd, Stmt.DirectCalls] at h
    colOtherEnd := noOracle_leaf (hcall "colOtherEnd" (by decide))
      (hP.det "colOtherEnd" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp [colOtherEnd, Stmt.DirectCalls] at h
    uMissingColor := noOracle_of_directCalls (hcall "uMissingColor" (by decide))
      (hP.det "uMissingColor" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp only [uMissingColor, Stmt.DirectCalls, or_false, false_or] at h; subst h; exact hVAny
    uReadComp := noOracle_leaf (hcall "uReadComp" (by decide))
      (hP.det "uReadComp" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp [uReadComp, Stmt.DirectCalls] at h
    uEdgesOfColorCopy := noOracle_of_directCalls (hcall "uEdgesOfColorCopy" (by decide))
      (hP.det "uEdgesOfColorCopy" _ (by simp [ds9DetMod]; rfl))
      fun _ h => by simp only [uEdgesOfColorCopy, Stmt.DirectCalls, or_false, false_or] at h; subst h; exact hDllCopy
  }

/-! ### 2. `FanPool`, `zeroBuf`, and `MeetsPriv` helper bundle -/

private structure Sec7FanPoolSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  zeroBuf1P : MeetsPriv w p (idx "zeroBuf1") (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20)
  zeroBuf1O : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "zeroBuf1")
    ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)
  zeroBuf3O : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "zeroBuf3")
    ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)
  clearSeenO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "clearSeenColors")
    ((clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25).toOSpec DictState)
  lookupVertP : MeetsPriv w p (idx "fanPoolLookupVert")
    ((fanPoolLookupVertSpec w).withCost fun _ _ => 30)
  lookupVertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolLookupVert")
    (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState)
  lookupPosO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolLookupPos")
    (((fanPoolLookupPosSpec w).withCost fun _ _ => 30).toOSpec DictState)
  readFieldO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolReadField")
    (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState)
  copyOutO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolCopyOut")
    (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState)
  edgeFanO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanEdgeFan")
    (((fanEdgeFanSpec w).withCost fun _ _ => 30).toOSpec DictState)
  edgeFromVO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanEdgeFromV")
    (((fanEdgeFromVSpec w).withCost fun _ _ => 30).toOSpec DictState)
  edgePrevEO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanEdgePrevE")
    (((fanEdgePrevESpec w).withCost fun _ _ => 30).toOSpec DictState)
  pathExtendO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPathExtend")
    (((fanPathExtendSpec w).withCost fun _ _ => 170).toOSpec DictState)
  vizingRepeatIdxO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "vizingRepeatIdx")
    ((vizingRepeatIdxSpec.withCost fun x _ => 35 * x.1.leaves.length + 35).toOSpec DictState)
  initSplitO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolInitSplit")
    (((fanPoolInitSplitSpec w).withCost fun _ _ => 300).toOSpec DictState)
  initScratchO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolInitScratch")
    (((fanPoolInitScratchSpec w).withCost fun _ _ => 300).toOSpec DictState)
  sizeO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "fanPoolSize")
    (((fanPoolSizeSpec w).withCost fun _ _ => 35).toOSpec DictState)
  isLiveO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolIsLive")
    (((fanPoolIsLiveSpec w).withCost fun _ _ => 55).toOSpec DictState)
  copyIdsO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolCopyIds")
    (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState)
  insertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolInsert")
    (((fanPoolInsertSpec w).withCost fun x _ => 195 * x.2.2.2.2.2.2.2.2.1.leaves.length + 470).toOSpec DictState)
  deleteO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolDelete")
    (((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450).toOSpec DictState)
  clearAllO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "fanPoolClearAll")
    (((fanPoolClearAllSpec w).withCost fun x _ =>
      85 * x.2.2.2.2.2.1.card + 150 * x.2.2.2.2.2.2.2 + 720 * x.2.2.2.2.2.2.1 + 760).toOSpec DictState)
  pruneFindHitO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "pruneFindHit")
    (((pruneFindHitSpec w).withCost fun x _ => 65 * x.Fi.leaves.length + 35).toOSpec DictState)
  clearAndDelO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "clearAndDeleteFan")
    (((clearAndDeleteFanSpec w).withCost fun x _ =>
      85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length +
      125 * x.2.2.2.2.2.2.2.2.leaves.length + 650).toOSpec DictState)

private theorem sec7_placed_fanPool {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    (N : Sec7DS9NoOracle w p idx isPriv memSize kMin colorBound keyBound) :
    Sec7FanPoolSpecs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  let O := rdictOracle w dp isPriv
  -- `idxSet` `MeetsPriv` specs
  have hIdxInit := idxSetInit_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetInit" _ (by simp [idxSetMod]; rfl))
  have hIdxSize := idxSetSize_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetSize" _ (by simp [idxSetMod]; rfl))
  have hIdxMem := idxSetMem_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetMem" _ (by simp [idxSetMod]; rfl))
  have hIdxCopy := idxSetCopy_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetCopy" _ (by simp [idxSetMod]; rfl))
  have hIdxIns := idxSetInsert_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetInsert" _ (by simp [idxSetMod]; rfl))
  have hIdxDel := idxSetDelete_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetDelete" _ (by simp [idxSetMod]; rfl))
  have hIdxClr := idxSetClear_meetsPriv (w := w)
    (hP.ds9.idxSet "idxSetClear" _ (by simp [idxSetMod]; rfl))
  -- Leaf procedures (`MeetsPriv` + `NoOracle`)
  have hZB1 := hP.sec7_both "zeroBuf1" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hZB1_P := zeroBuf1Prog_meetsPriv (w := w) (by omega) hZB1.2
  have hZB1_noO : p.NoOracle O (idx "zeroBuf1") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hZB1.1) hZB1.2
      fun _ h => by simp [zeroBuf1Prog, forRange, forUp, Stmt.DirectCalls] at h
  have hZB3 := hP.sec7_both "zeroBuf3" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hZB3_P := zeroBuf3Prog_meetsPriv (w := w) (by omega) hZB3.2
  have hZB3_noO : p.NoOracle O (idx "zeroBuf3") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hZB3.1) hZB3.2
      fun _ h => by simp [zeroBuf3Prog, forRange, forUp, Stmt.DirectCalls] at h
  have hCSC := hP.fanCommon_both "clearSeenColors" _ (by simp [fanCommonMod]; rfl) memSize kMin colorBound keyBound
  have hCSC_P := clearSeenColorsProg_meetsPriv (w := w) (by omega) hCSC.2
  have hCSC_noO : p.NoOracle O (idx "clearSeenColors") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCSC.1) hCSC.2
      fun _ h => by simp [clearSeenColorsProg, forRange, forUp, Stmt.DirectCalls] at h
  have hLV := hP.sec7_both "fanPoolLookupVert" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hLV_P := fanPoolLookupVert_meetsPriv (w := w) hLV.2
  have hLV_noO : p.NoOracle O (idx "fanPoolLookupVert") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hLV.1) hLV.2
      fun _ h => by simp [fanPoolLookupVert, Stmt.DirectCalls] at h
  have hLP := hP.sec7_both "fanPoolLookupPos" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hLP_P := fanPoolLookupPos_meetsPriv (w := w) hLP.2
  have hLP_noO : p.NoOracle O (idx "fanPoolLookupPos") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hLP.1) hLP.2
      fun _ h => by simp [fanPoolLookupPos, Stmt.DirectCalls] at h
  have hRF := hP.sec7_both "fanPoolReadField" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hRF_P := fanPoolReadField_meetsPriv (w := w) hRF.2
  have hRF_noO : p.NoOracle O (idx "fanPoolReadField") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hRF.1) hRF.2
      fun _ h => by simp [fanPoolReadField, Stmt.DirectCalls] at h
  have hCO := hP.sec7_both "fanPoolCopyOut" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hCO_P := fanPoolCopyOutProg_meetsPriv (w := w) hCO.2
  have hCO_noO : p.NoOracle O (idx "fanPoolCopyOut") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCO.1) hCO.2
      fun _ h => by simp [fanPoolCopyOutProg, forRange, forUp, Stmt.DirectCalls] at h
  have hAS := hP.sec7_both "fpAllocSlot" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hAS_P := fpAllocSlotProg_meetsPriv (w := w) hAS.2
  have hAS_noO : p.NoOracle O (idx "fpAllocSlot") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hAS.1) hAS.2
      fun _ h => by simp [fpAllocSlotProg, Stmt.DirectCalls] at h
  have hAL := hP.sec7_both "fpAllocLeaf" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hAL_P := fpAllocLeafProg_meetsPriv (w := w) hAL.2
  have hAL_noO : p.NoOracle O (idx "fpAllocLeaf") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hAL.1) hAL.2
      fun _ h => by simp [fpAllocLeafProg, Stmt.DirectCalls] at h
  have hWR := hP.sec7_both "fpWriteRec" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hWR_P := fpWriteRecProg_meetsPriv (w := w) (by omega) hWR.2
  have hWR_noO : p.NoOracle O (idx "fpWriteRec") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hWR.1) hWR.2
      fun _ h => by simp [fpWriteRecProg, Stmt.DirectCalls] at h
  have hCR := hP.sec7_both "fpClearRec" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hCR_P := fpClearRecProg_meetsPriv (w := w) (by omega) hCR.2
  have hCR_noO : p.NoOracle O (idx "fpClearRec") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCR.1) hCR.2
      fun _ h => by simp [fpClearRecProg, Stmt.DirectCalls] at h
  have hFL := hP.sec7_both "fpFreeLeaves" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFL_P := fpFreeLeavesProg_meetsPriv (w := w) hFL.2
  have hFL_noO : p.NoOracle O (idx "fpFreeLeaves") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hFL.1) hFL.2
      fun _ h => by simp [fpFreeLeavesProg, forRange, forUp, Stmt.DirectCalls] at h
  have hEF := hP.sec7_both "fanEdgeFan" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hEF_P := fanEdgeFan_meetsPriv (w := w) hEF.2
  have hEF_noO : p.NoOracle O (idx "fanEdgeFan") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEF.1) hEF.2
      fun _ h => by simp [fanEdgeFan, Stmt.DirectCalls] at h
  have hEFV := hP.sec7_both "fanEdgeFromV" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hEFV_P := fanEdgeFromV_meetsPriv (w := w) hEFV.2
  have hEFV_noO : p.NoOracle O (idx "fanEdgeFromV") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEFV.1) hEFV.2
      fun _ h => by simp [fanEdgeFromV, Stmt.DirectCalls] at h
  have hEPE := hP.sec7_both "fanEdgePrevE" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hEPE_P := fanEdgePrevE_meetsPriv (w := w) hEPE.2
  have hEPE_noO : p.NoOracle O (idx "fanEdgePrevE") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEPE.1) hEPE.2
      fun _ h => by simp [fanEdgePrevE, Stmt.DirectCalls] at h
  have hPE := hP.sec7_both "fanPathExtend" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hPE_P := fanPathExtendProg_meetsPriv (w := w) hPE.2
  have hPE_noO : p.NoOracle O (idx "fanPathExtend") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hPE.1) hPE.2
      fun _ h => by simp [fanPathExtendProg, Stmt.DirectCalls] at h
  have hPC := hP.sec7_both "fanPathClear" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hPC_P := fanPathClearProg_meetsPriv (w := w) hPC.2
  have hPC_noO : p.NoOracle O (idx "fanPathClear") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hPC.1) hPC.2
      fun _ h => by simp [fanPathClearProg, forRange, forUp, Stmt.DirectCalls] at h
  have hVR := hP.sec7_both "vizingRepeatIdx" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hVR_P := vizingRepeatIdxProg_meetsPriv (w := w) (by omega) hVR.2
  have hVR_noO : p.NoOracle O (idx "vizingRepeatIdx") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hVR.1) hVR.2
      fun _ h => by simp [vizingRepeatIdxProg, Stmt.DirectCalls] at h
  -- Composed `MeetsPriv` + `NoOracle`
  have hFPI := hP.sec7_both "fanPoolInit" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPI_P := fanPoolInitProg_meetsPriv (w := w) hFPI.2 hIdxInit
  have hFPI_noO : p.NoOracle O (idx "fanPoolInit") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPI.1) hFPI.2 fun g hg => by
      simp [fanPoolInitProg, Stmt.DirectCalls] at hg; subst hg; exact N.idxInit
  have hFPIS := hP.sec7_both "fanPoolInitSplit" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPIS_P := fanPoolInitSplitProg_meetsPriv (w := w) hFPIS.2 hFPI_P
  have hFPIS_noO : p.NoOracle O (idx "fanPoolInitSplit") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIS.1) hFPIS.2 fun g hg => by
      simp [fanPoolInitSplitProg, Stmt.DirectCalls] at hg; subst hg; exact hFPI_noO
  have hFPIScr := hP.sec7_both "fanPoolInitScratch" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPIScr_P := fanPoolInitScratchProg_meetsPriv (w := w) hFPIScr.2 hFPI_P
  have hFPIScr_noO : p.NoOracle O (idx "fanPoolInitScratch") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIScr.1) hFPIScr.2 fun g hg => by
      simp [fanPoolInitScratchProg, Stmt.DirectCalls] at hg; subst hg; exact hFPI_noO
  have hFPS := hP.sec7_both "fanPoolSize" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPS_P := fanPoolSize_meetsPriv (w := w) hFPS.2 hIdxSize
  have hFPS_noO : p.NoOracle O (idx "fanPoolSize") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPS.1) hFPS.2 fun g hg => by
      simp [fanPoolSize, Stmt.DirectCalls] at hg; subst hg; exact N.idxSize
  have hFPIL := hP.sec7_both "fanPoolIsLive" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPIL_P := fanPoolIsLive_meetsPriv (w := w) hFPIL.2 hIdxMem
  have hFPIL_noO : p.NoOracle O (idx "fanPoolIsLive") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIL.1) hFPIL.2 fun g hg => by
      simp [fanPoolIsLive, Stmt.DirectCalls] at hg; subst hg; exact N.idxMem
  have hFPCI := hP.sec7_both "fanPoolCopyIds" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPCI_P := fanPoolCopyIds_meetsPriv (w := w) hFPCI.2 hIdxCopy
  have hFPCI_noO : p.NoOracle O (idx "fanPoolCopyIds") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPCI.1) hFPCI.2 fun g hg => by
      simp [fanPoolCopyIds, Stmt.DirectCalls] at hg; subst hg; exact N.idxCopy
  have hIL := hP.sec7_both "fpInsertLeaves" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hIL_P := fpInsertLeavesProg_meetsPriv (w := w) hIL.2 hAL_P
  have hIL_noO : p.NoOracle O (idx "fpInsertLeaves") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hIL.1) hIL.2 fun g hg => by
      simp [fpInsertLeavesProg, forRange, forUp, Stmt.DirectCalls] at hg; subst hg; exact hAL_noO
  have hFPIns := hP.sec7_both "fanPoolInsert" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPIns_P := fanPoolInsertProg_meetsPriv (w := w) hFPIns.2 hAS_P hIL_P hWR_P hIdxIns
  have hFPIns_noO : p.NoOracle O (idx "fanPoolInsert") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIns.1) hFPIns.2 fun g hg => by
      simp [fanPoolInsertProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact hAS_noO
      · exact hIL_noO
      · exact hWR_noO
      · exact N.idxIns
  have hFPDel := hP.sec7_both "fanPoolDelete" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPDel_P := fanPoolDeleteProg_meetsPriv (w := w) hFPDel.2 hFL_P hCR_P hIdxDel
  have hFPDel_noO : p.NoOracle O (idx "fanPoolDelete") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPDel.1) hFPDel.2 fun g hg => by
      simp [fanPoolDeleteProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact hFL_noO
      · exact hCR_noO
      · exact N.idxDel
  have hFPCE := hP.sec7_both "fanPoolClearEmpty" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPCE_P := fanPoolClearEmptyProg_meetsPriv (w := w) hFPCE.2 hIdxClr hZB1_P
  have hFPCE_noO : p.NoOracle O (idx "fanPoolClearEmpty") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPCE.1) hFPCE.2 fun g hg => by
      simp [fanPoolClearEmptyProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact hZB1_noO
      · exact N.idxClr
      · exact hZB1_noO
  have hFPCA := hP.sec7_both "fanPoolClearAll" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hFPCA_P := fanPoolClearAllProg_meetsPriv (w := w) hFPCA.2 hFPCI_P hPC_P hFPDel_P hFPCE_P hZB1_P
  have hFPCA_noO : p.NoOracle O (idx "fanPoolClearAll") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPCA.1) hFPCA.2 fun g hg => by
      simp only [fanPoolClearAllProg, forRange, forUp, Stmt.DirectCalls, or_false, false_or, or_assoc] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl
      · exact hFPCI_noO
      · exact hPC_noO
      · exact hFPDel_noO
      · exact hZB1_noO
      · exact hFPCE_noO
  have hPFH := hP.sec7_both "pruneFindHit" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hPFH_P := pruneFindHitProg_meetsPriv (w := w) hPFH.2 hLV_P
  have hPFH_noO : p.NoOracle O (idx "pruneFindHit") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hPFH.1) hPFH.2 fun g hg => by
      simp [pruneFindHitProg, forRange, forUp, Stmt.DirectCalls] at hg; subst hg; exact hLV_noO
  have hCAD := hP.sec7_both "clearAndDeleteFan" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hCAD_P := clearAndDeleteFanProg_meetsPriv (w := w) hCAD.2 hPC_P hFPDel_P
  have hCAD_noO : p.NoOracle O (idx "clearAndDeleteFan") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hCAD.1) hCAD.2 fun g hg => by
      simp [clearAndDeleteFanProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl
      · exact hPC_noO
      · exact hFPDel_noO
  exact {
    zeroBuf1P := hZB1_P
    zeroBuf1O := hZB1_P.toOracle hZB1_noO
    zeroBuf3O := hZB3_P.toOracle hZB3_noO
    clearSeenO := hCSC_P.toOracle hCSC_noO
    lookupVertP := hLV_P
    lookupVertO := hLV_P.toOracle hLV_noO
    lookupPosO := hLP_P.toOracle hLP_noO
    readFieldO := hRF_P.toOracle hRF_noO
    copyOutO := hCO_P.toOracle hCO_noO
    edgeFanO := hEF_P.toOracle hEF_noO
    edgeFromVO := hEFV_P.toOracle hEFV_noO
    edgePrevEO := hEPE_P.toOracle hEPE_noO
    pathExtendO := hPE_P.toOracle hPE_noO
    vizingRepeatIdxO := hVR_P.toOracle hVR_noO
    initSplitO := hFPIS_P.toOracle hFPIS_noO
    initScratchO := hFPIScr_P.toOracle hFPIScr_noO
    sizeO := hFPS_P.toOracle hFPS_noO
    isLiveO := hFPIL_P.toOracle hFPIL_noO
    copyIdsO := hFPCI_P.toOracle hFPCI_noO
    insertO := hFPIns_P.toOracle hFPIns_noO
    deleteO := hFPDel_P.toOracle hFPDel_noO
    clearAllO := hFPCA_P.toOracle hFPCA_noO
    pruneFindHitO := hPFH_P.toOracle hPFH_noO
    clearAndDelO := hCAD_P.toOracle hCAD_noO
  }

/-! ### 3. Section 5.3 (`fanProgUMod` + `fanCommonMod`) bundle -/

private structure Sec7FanUSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  rotateFanU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "rotateFanU")
    ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580)
  uAvoidingVizingFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "uAvoidingVizingFan")
    ((uAvoidingVizingFanSpec w).withCost fun x _ =>
      400 * x.2.2.1.deg x.2.2.2.2.2.2.1.center + 320)
  vizingDamagedQuery : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "vizingDamagedQuery")
    ((vizingDamagedQuerySpec w).withCost fun x _ =>
      5200 * (x.2.2.1.vizing x.1.κ x.2.2.2.1 x.2.2.2.2.2.2.1).2)

private theorem sec7_placed_fanU {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    (N : Sec7DS9NoOracle w p idx isPriv memSize kMin colorBound keyBound)
    (D : DS9Specs w p idx isPriv memSize kMin colorBound keyBound)
    (FP : Sec7FanPoolSpecs w p idx isPriv memSize kMin colorBound keyBound) :
    Sec7FanUSpecs w p idx isPriv memSize kMin colorBound keyBound := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have hVQC := hP.fanCommon_both "vizingQueryColor" _ (by simp [fanCommonMod]; rfl) memSize kMin colorBound keyBound
  have hVQC_O := vizingQueryColorProg_omeets (w := w) (dp := dp) (by omega) hVQC.1 hVQC.2 isPriv
    D.uFindComponent
  have hRTU := hP.fanU_both "rotateTrivialFanU" _ (by simp [fanProgUMod]; rfl) memSize kMin colorBound keyBound
  have hRTU_O := rotateTrivialFanUProg_omeets (w := w) (dp := dp) hRTU.1 hRTU.2 isPriv D.uColSet
  have hRFU := hP.fanU_both "rotateFanU" _ (by simp [fanProgUMod]; rfl) memSize kMin colorBound keyBound
  have hRFU_O := rotateFanUProg_omeets (w := w) (dp := dp) hRFU.1 hRFU.2 isPriv D.uColSet hRTU_O
  have hUAV := hP.fanU_both "uAvoidingVizingFan" _ (by simp [fanProgUMod]; rfl) memSize kMin colorBound keyBound
  have hUAV_O := uAvoidingVizingFanProg_omeets (w := w) (dp := dp) hUAV.1 hUAV.2 isPriv
    (D.uMissingColor.toOracle N.uMissingColor)
    D.colEdgeOfColor
    (D.colOtherEnd.toOracle N.colOtherEnd)
    FP.clearSeenO
  have hVDQ := hP.fanU_both "vizingDamagedQuery" _ (by simp [fanProgUMod]; rfl) memSize kMin colorBound keyBound
  have hVDQ_O := vizingDamagedQueryProg_omeets (w := w) (dp := dp) hVDQ.1 hVDQ.2 isPriv
    D.colEdgeOfColor D.altPathFlipU hRTU_O D.uFindComponent hVQC_O
  exact ⟨hRFU_O, hUAV_O, hVDQ_O⟩

/-! ### 4. Section 7.1 (`pruneVizingFans`) and 7.2 (`reduceUEdges`) bundles -/

private theorem sec7_placed_prune {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec7Placed p idx) (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    (N : Sec7DS9NoOracle w p idx isPriv memSize kMin colorBound keyBound)
    (D : DS9Specs w p idx isPriv memSize kMin colorBound keyBound)
    (FP : Sec7FanPoolSpecs w p idx isPriv memSize kMin colorBound keyBound)
    (FU : Sec7FanUSpecs w p idx isPriv memSize kMin colorBound keyBound) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "pruneVizingFans")
      ((pruneVizingFansSpec w).withCost fun x _ =>
        (5950 * x.degBound + 12800) * (EdgeGraph.uEdgesOfColor x.U x.α).card + 500) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  let O := rdictOracle w dp isPriv
  have hZB1 := hP.sec7_both "zeroBuf1" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hZB1_noO : p.NoOracle O (idx "zeroBuf1") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hZB1.1) hZB1.2
      fun _ h => by simp [zeroBuf1Prog, forRange, forUp, Stmt.DirectCalls] at h
  have hCopy := hP.sec7_both "copyUEdgesOfColor" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hCopy_P := copyUEdgesOfColorProg_meetsPriv (w := w) hCopy.2
    D.uEdgesOfColorCopy D.uReadComp FP.zeroBuf1P
  have hCopy_noO : p.NoOracle O (idx "copyUEdgesOfColor") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hCopy.1) hCopy.2 fun g hg => by
      simp [copyUEdgesOfColorProg, forRange, forUp, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact N.uEdgesOfColorCopy
      · exact N.uReadComp
      · exact hZB1_noO
  have hC1 := hP.sec7_both "pruneCase1" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC1_O := pruneCase1Prog_omeets (w := w) (dp := dp) hC1.1 hC1.2 isPriv
    FP.copyOutO FU.rotateFanU D.uColSet FP.readFieldO D.uDeleteEdge FP.deleteO FP.zeroBuf3O
  have hC2 := hP.sec7_both "pruneCase2" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC2_O := pruneCase2Prog_omeets (w := w) (dp := dp) hC2.1 hC2.2 isPriv
    FU.rotateFanU D.uColSet FP.readFieldO D.uDeleteEdge FP.deleteO FP.zeroBuf3O
  have hC3F := hP.sec7_both "pruneCase3Finish" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC3F_O := pruneCase3FinishProg_omeets (w := w) (dp := dp) hC3F.1 hC3F.2 isPriv
    (D.uMissingColor.toOracle N.uMissingColor) D.uInsertFan D.uColSet
  have hC3D := hP.sec7_both "pruneCase3DelBoth" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC3D_O := pruneCase3DelBothProg_omeets (w := w) (dp := dp) hC3D.1 hC3D.2 isPriv
    D.uDeleteEdge hC3F_O
  have hC3R := hP.sec7_both "pruneCase3RotJ" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC3R_O := pruneCase3RotJProg_omeets (w := w) (dp := dp) hC3R.1 hC3R.2 isPriv
    FP.copyOutO FU.rotateFanU FP.readFieldO hC3D_O FP.deleteO FP.zeroBuf3O
  have hC3 := hP.sec7_both "pruneCase3" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hC3_O := pruneCase3Prog_omeets (w := w) (dp := dp) hC3.1 hC3.2 isPriv
    FU.rotateFanU FP.zeroBuf3O hC3R_O
  have hStep := hP.sec7_both "pruneStep" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hStep_O := pruneStepProg_omeets (w := w) (dp := dp) hStep.1 hStep.2 isPriv
    FP.lookupVertO FP.lookupPosO hC1_O FU.uAvoidingVizingFan FP.pruneFindHitO FP.insertO
    FP.zeroBuf3O hC2_O hC3_O
  have hPrune := hP.sec7_both "pruneVizingFans" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  exact pruneVizingFansProg_omeets (w := w) (dp := dp) hPrune.1 hPrune.2 isPriv
    (hCopy_P.toOracle hCopy_noO) hStep_O FP.zeroBuf3O

private theorem sec7_placed_reduce {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none)
    (N : Sec7DS9NoOracle w p idx isPriv memSize kMin colorBound keyBound)
    (D : DS9Specs w p idx isPriv memSize kMin colorBound keyBound)
    (FP : Sec7FanPoolSpecs w p idx isPriv memSize kMin colorBound keyBound)
    (FU : Sec7FanUSpecs w p idx isPriv memSize kMin colorBound keyBound) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "reduceUEdges")
      ((reduceUEdgesSpec w).withCost fun x _ =>
        72000 * x.G.colorCount x.χ x.α +
        (16500 * x.degBound + 118000) * x.ℱ.card +
        150 * x.lb + 720 * x.fb + 1500) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have hColGetO := D.colGet.toOracle N.colGet
  have hColOtherO := D.colOtherEnd.toOracle N.colOtherEnd
  have hVA := hP.sec7_both "vizingAt" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hVA_O := vizingAtProg_omeets (w := w) (dp := dp) hVA.1 hVA.2 isPriv
    FP.vizingRepeatIdxO hColGetO FU.vizingDamagedQuery
  have hVAF := hP.sec7_both "vizingAtFan" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hVAF_O := vizingAtFanProg_omeets (w := w) (dp := dp) (by omega) hVAF.1 hVAF.2 isPriv
    FP.readFieldO FP.copyOutO hVA_O FP.zeroBuf3O
  have hDFUE := hP.sec7_both "deleteFanUEdge" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hDFUE_O := deleteFanUEdgeProg_omeets (w := w) (dp := dp) (by omega) hDFUE.1 hDFUE.2 isPriv
    FP.readFieldO D.uDeleteEdge
  have hAFD := hP.sec7_both "activateFanAndDelDam" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hAFD_O := activateFanAndDelDamProg_omeets (w := w) (dp := dp) hAFD.1 hAFD.2 isPriv
    hDFUE_O hVAF_O D.uDeleteById
  have hUC3 := hP.sec7_both "updatePathCase3" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUC3_O := updatePathCase3Prog_omeets (w := w) (dp := dp) (by omega) hUC3.1 hUC3.2 isPriv
    FP.readFieldO hAFD_O FP.clearAndDelO FP.lookupVertO hDFUE_O
  have hUBF := hP.sec7_both "updatePathBothFinish" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUBF_O := updatePathBothFinishProg_omeets (w := w) (dp := dp) hUBF.1 hUBF.2 isPriv
    hVAF_O hDFUE_O FP.clearAndDelO
  have hUC2 := hP.sec7_both "updatePathCase2" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUC2_O := updatePathCase2Prog_omeets (w := w) (dp := dp) hUC2.1 hUC2.2 isPriv
    D.uColSet hUBF_O
  have hUC1 := hP.sec7_both "updatePathCase1" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUC1_O := updatePathCase1Prog_omeets (w := w) (dp := dp) (by omega) hUC1.1 hUC1.2 isPriv
    FP.readFieldO FP.edgePrevEO hColOtherO D.uColSet hUBF_O D.uInsertFan
  have hUNE := hP.sec7_both "updatePathNextEdge" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUNE_O := updatePathNextEdgeProg_omeets (w := w) (dp := dp) (by omega) hUNE.1 hUNE.2 isPriv
    D.colEdgeOfColor
  have hUP := hP.sec7_both "updatePath" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hUP_O := updatePathProg_omeets (w := w) (dp := dp) (by omega) hUP.1 hUP.2 isPriv
    FP.readFieldO hUNE_O FP.edgeFanO FP.edgeFromVO hUC1_O hUC2_O hColOtherO FP.pathExtendO hUC3_O
  have hATS := hP.sec7_both "activateTrivialFanStep" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hATS_O := activateTrivialFanStepProg_omeets (w := w) (dp := dp) (by omega) hATS.1 hATS.2 isPriv
    FP.readFieldO D.colEdgeOfColor hAFD_O FP.deleteO
  have hATF := hP.sec7_both "activateTrivialFans" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hATF_O := activateTrivialFansProg_omeets (w := w) (dp := dp) hATF.1 hATF.2 isPriv
    FP.copyIdsO hATS_O FP.zeroBuf1O
  have hRRS := hP.sec7_both "reduceRoundStep" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hRRS_O := reduceRoundStepProg_omeets (w := w) (dp := dp) (by omega) hRRS.1 hRRS.2 isPriv
    FP.isLiveO hUP_O
  have hRR := hP.sec7_both "reduceRound" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hRR_O := reduceRoundProg_omeets (w := w) (dp := dp) hRR.1 hRR.2 isPriv
    FP.copyIdsO hRRS_O FP.zeroBuf1O
  have hRed := hP.sec7_both "reduceUEdges" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  exact reduceUEdgesProg_omeets (w := w) (dp := dp) (by omega) hRed.1 hRed.2 isPriv
    hATF_O FP.sizeO hRR_O FP.clearAllO

/-! ### 5. Top-level placed Section 7 theorems and `ConstructUFansProgMeets` -/

/-- Placed **Lemma 6.2** (`constructUFansSplitProg`) for any program satisfying `Sec7Placed p idx`
at word size `17 < 2 ^ w`. -/
theorem sec7_placed_constructUFansSplit_omeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p
      (idx "constructUFansSplit")
      ((constructUFansSplitSpec w).withCost fun x _ =>
        430000 * (x.cCfg.m + x.degBound * (x.G.uncolored x.χ).card + 1)) := by
  let dp := rdictProcsOfIdx idx memSize kMin colorBound keyBound
  have N := sec7_ds9_noOracle (w := w) hP.ds9 isPriv memSize kMin colorBound keyBound
  have D := ds9_placed_specs (w := w) (by omega) hP.ds9 isPriv memSize kMin colorBound keyBound
  have FP := sec7_placed_fanPool hw hP isPriv memSize kMin colorBound keyBound N
  have FU := sec7_placed_fanU hw hP isPriv memSize kMin colorBound keyBound N D FP
  have hPrune := sec7_placed_prune hP isPriv memSize kMin colorBound keyBound N D FP FU
  have hReduce := sec7_placed_reduce hw hP isPriv memSize kMin colorBound keyBound N D FP FU
  have hInit := hP.sec7_both "initUEdges" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hInit_O := initUEdgesProg_omeets (w := w) (dp := dp) hInit.1 hInit.2 isPriv
    (D.colGet.toOracle N.colGet)
    (D.colFirstEnd.toOracle N.colFirstEnd)
    (D.colOtherEnd.toOracle N.colOtherEnd)
    (D.uMissingColor.toOracle N.uMissingColor)
    D.uInsertEdge
  have hSC := hP.sec7_both "uStripUEdgesColor" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hSC_O := uStripUEdgesColorProg_omeets (w := w) (dp := dp) hSC.1 hSC.2 isPriv
    (D.uEdgesOfColorCopy.toOracle N.uEdgesOfColorCopy)
    D.uDeleteById FP.zeroBuf1O
  have hStrip := hP.sec7_both "uStripUEdges" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hStrip_O := uStripUEdgesProg_omeets (w := w) (dp := dp) hStrip.1 hStrip.2 isPriv hSC_O
  have hCS := hP.sec7_both "constructUFansSplitColor" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  have hCS_O := constructUFansSplitColorProg_omeets (w := w) (dp := dp) hCS.1 hCS.2 isPriv
    FP.initSplitO hPrune hReduce
  have hTop := hP.sec7_both "constructUFansSplit" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  exact constructUFansSplitProg_omeets (w := w) (dp := dp) hTop.1 hTop.2 isPriv
    hInit_O hCS_O hStrip_O

/-- **Discharge `Extend-To`'s `ConstructUFansProgMeets` hypothesis (Lemma 6.2)** for any program
`p` placing `sec7ProgMod`, `fanProgUMod`, `fanCommonMod`, and `ds9CoreMods` (`Sec7Placed p idx`),
for every word size `w`, every private-address predicate `isPriv : ℕ → Bool`, and any dictionary
parameters `(memSize, kMin)`. -/
theorem sec7_placed_constructUFansProgMeets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    ConstructUFansProgMeets sec7ConstructUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound)
      isPriv w p (idx "constructUFansExtend") := by
  have hExt := hP.sec7_both "constructUFansExtend" _ (by simp [sec7ProgMod]; rfl) memSize kMin colorBound keyBound
  by_cases hw : 17 < 2 ^ w
  · have hSplit := sec7_placed_constructUFansSplit_omeets hw hP isPriv memSize kMin colorBound keyBound
    exact constructUFansExtendProg_omeets hExt.1 hExt.2 isPriv hSplit
  · -- When `¬ (17 < 2 ^ w)`, `sec7ConstructUFansProgCfg.wordBound n m ≥ 20` makes `pre` vacuous
    unfold ConstructUFansProgMeets
    refine OMeets.of_body (rdictOracle_call_of_not_isHash hExt.1) hExt.2 fun x args ds => ?_
    rcases x with ⟨cCfg, uCfg, G, χ, idMap, Δ⟩
    intro st ds' ω h hf c hPre _ _ _ _
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [OSpec.withCost, constructUFansProgOSpec] at hPre
    obtain ⟨_, _, _, _, _, _, _, hPre, _⟩ := hPre
    obtain ⟨cH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨uH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h20 : 20 ≤ sec7ConstructUFansProgCfg.wordBound cCfg.n cCfg.m := by
      simp [sec7ConstructUFansProgCfg, ConstructUFansProgCfg.wordBound]
    omega

/-- Wrapper structure holding `Extend-To`'s `ConstructUFansProgMeets` hypothesis for a placed
Section 7 module (keeps `whnf` `O(1)` when instantiated at concrete `sec7Prog` / `sec7Idx`). -/
structure Sec7ExtendSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  constructUFans : ConstructUFansProgMeets sec7ConstructUFansProgCfg
    (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p (idx "constructUFansExtend")

/-- Placed wrapper bundle discharging `Extend-To`'s `ConstructUFansProgMeets`. -/
theorem sec7_placed_extend_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec7Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec7ExtendSpecs w p idx isPriv memSize kMin colorBound keyBound :=
  ⟨sec7_placed_constructUFansProgMeets hP isPriv memSize kMin colorBound keyBound⟩

/-! ### 6. Concrete non-vacuous placement on `sec7Prog` -/

private theorem linkIndex_ne_of_ne' {ms : List (Module String)}
    {a b : String} (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  have ha' : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
    List.getElem_idxOf _
  have hb' : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_of_mem hb) = b :=
    List.getElem_idxOf _
  have heq' : (linkNames ms).idxOf a = (linkNames ms).idxOf b := heq
  exact hne (ha'.symm.trans (by simp only [heq']; exact hb'))

private theorem sec7Core_not_rdict (name : String) (hmem : name ∈ linkNames sec7CoreMods) :
    (rdictProcsOfIdx sec7Idx).isHash (sec7Idx name) = false := by
  have hdisj : (linkNames sec7CoreMods).all
      (fun s => decide (s ∉ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"])) =
      true := by decide
  have hnot : name ∉ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] :=
    of_decide_eq_true (List.all_eq_true.mp hdisj name hmem)
  have hmem_all : name ∈ linkNames sec7Mods := by
    rw [sec7Mods, linkNames, linkProcs_append, List.map_append, List.mem_append]
    exact Or.inl hmem
  have hne_rdict : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      sec7Idx name ≠ sec7Idx r := fun r hr => by
    have hr_mem : r ∈ linkNames sec7Mods := by
      rw [sec7Mods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      right; simpa [linkProcs, rdictStubMod] using hr
    exact linkIndex_ne_of_ne' hmem_all hr_mem fun heq => hnot (heq ▸ hr)
  dsimp only [RDictProcs.isHash, rdictProcsOfIdx]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨hne_rdict "rdictInit" (by simp), hne_rdict "rdictLookup" (by simp)⟩,
    hne_rdict "rdictInsert" (by simp)⟩, hne_rdict "rdictDelete" (by simp)⟩,
    hne_rdict "rdictClear" (by simp)⟩

/-- The standalone linked program `sec7Prog` satisfies `Sec7Placed sec7Prog sec7Idx`. -/
theorem sec7Prog_placed : Sec7Placed sec7Prog sec7Idx := by
  have hmem_rdict : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      s ∈ linkNames sec7Mods := by
    intro s hs
    rw [sec7Mods, linkNames, linkProcs_append, List.map_append, List.mem_append]; right
    simpa [linkProcs, rdictStubMod] using hs
  have hne_rdict : ∀ a b, a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      a ≠ b → sec7Idx a ≠ sec7Idx b :=
    fun a b ha hb hab => linkIndex_ne_of_ne' (hmem_rdict a ha) (hmem_rdict b hb) hab
  exact {
    sec7 := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods])
    fanU := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods])
    fanCommon := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods])
    ds9 := {
      det := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      sample := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      dll := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      vsets := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      idxSet := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      cc := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      randLeaf := link_placed sec7Mods_nodup (by simp [sec7Mods, sec7CoreMods, ds9CoreMods])
      rdictDistinct := by
        dsimp only [RDictProcs.Distinct, rdictProcsOfIdx]
        exact ⟨hne_rdict "rdictInit" "rdictLookup" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictInsert" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictInit" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictInsert" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictLookup" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictInsert" "rdictDelete" (by simp) (by simp) (by decide),
          hne_rdict "rdictInsert" "rdictClear" (by simp) (by simp) (by decide),
          hne_rdict "rdictDelete" "rdictClear" (by simp) (by simp) (by decide)⟩
      notHash := fun nm hmem => sec7Core_not_rdict nm (by
        rw [sec7CoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
        exact Or.inr hmem)
    }
    notHashSec7 := fun nm hmem => sec7Core_not_rdict nm (by
      rw [sec7CoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [linkProcs_cons, List.map_append, List.mem_append]
      exact Or.inl (by simpa [Module.names] using hmem))
    notHashFanU := fun nm hmem => sec7Core_not_rdict nm (by
      rw [sec7CoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [linkProcs_cons, List.map_append, List.mem_append]
      exact Or.inr (Or.inl (by simpa [Module.names] using hmem)))
    notHashFanCommon := fun nm hmem => sec7Core_not_rdict nm (by
      rw [sec7CoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [linkProcs_cons, linkProcs_nil, List.append_nil, List.map_append, List.mem_append]
      exact Or.inr (Or.inr (by simpa [Module.names] using hmem)))
  }

/-- Concrete non-vacuous discharge of `Extend-To`'s `ConstructUFansProgMeets` hypothesis on the
standalone natively non-recursive program `sec7Prog`. -/
theorem sec7Prog_extend_specs {w : ℕ} (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec7ExtendSpecs w sec7Prog sec7Idx isPriv memSize kMin colorBound keyBound :=
  sec7_placed_extend_specs sec7Prog_placed isPriv memSize kMin colorBound keyBound

end Vizing.Sec7Prog
