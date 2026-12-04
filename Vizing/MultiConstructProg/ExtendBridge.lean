module

public import Vizing.MultiConstructProg.Module
public import Vizing.ExtendProg.CalleeSpecs

/-!
# Placed Multigraph `Construct-U-Fans` Specs and `Extend-To` Bridge (`Vizing/MultiConstructProg/ExtendBridge.lean`)

Discharges `Vizing.ExtendProg.MultiConstructUFansProgMeets` (`Vizing/ExtendProg/CalleeSpecs.lean`,
Appendix A.3 Lemma A.7) for any program `p` that places `multiConstructProgMod`,
`multiConstructSec7DepsMod`, `multiFanProgUMod`, `multiFanCommonMod`, `fanCommonMod`, and
`ds9CoreMods` (`MultiConstructPlaced p idx`) — and concretely for the standalone natively
non-recursive program `multiConstructProg` (`multiConstructProg_placed`,
`multiConstructProg_extend_specs`):

* `MultiConstructPlaced p idx`: placement predicate bundling `multiConstructProgMod.Placed p idx`,
  `multiConstructSec7DepsMod.Placed p idx`, `multiFanProgUMod.Placed p idx`,
  `multiFanCommonMod.Placed p idx`, `fanCommonMod.Placed p idx`, `DS9Placed p idx`, and
  non-collision with the 5 dictionary oracle slots.
* `multiConstruct_placed_lemma_A_7_prog`: placed Lemma A.7 theorem for `idx "multiConstructUFansRaw"`.
* **`multiConstruct_placed_multiConstructUFansProgMeets`**: discharges
  `MultiConstructUFansProgMeets multiConstructUFansProgCfg (rdictProcsOfIdx idx memSize kMin)
  isPriv w p (idx "multiConstructUFans")` for every word size `w`, every private-address predicate
  `isPriv : ℕ → Bool`, and any dictionary parameters `(memSize, kMin)` (defaulting to
  `703 * k + 716`, `2`).
* `MultiConstructExtendSpecs`, `multiConstruct_placed_extend_specs`, `multiConstructProg_placed`,
  `multiConstructProg_extend_specs`: `O(1)`-`whnf` wrapper structure and non-vacuous concrete
  instantiation on `multiConstructProg`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.DS9 Vizing.FanProg Vizing.Sec7Prog
open Vizing.ExtendProg

/-! ### 1. Placement predicate `MultiConstructPlaced` and helper accessors -/

/-- Placement of `multiConstructProgMod`, `multiConstructSec7DepsMod`, `multiFanProgUMod`,
`multiFanCommonMod`, `fanCommonMod`, and `ds9CoreMods` inside a linked program `p` at index map
`idx`, with none of their procedures colliding with the 5 dictionary oracle slots. -/
structure MultiConstructPlaced (p : Program) (idx : String → ℕ) : Prop where
  mc : multiConstructProgMod.Placed p idx
  s7 : multiConstructSec7DepsMod.Placed p idx
  fanMultiU : multiFanProgUMod.Placed p idx
  fanMultiCommon : multiFanCommonMod.Placed p idx
  fanCommon : fanCommonMod.Placed p idx
  ds9 : DS9Placed p idx
  notHashMC : ∀ nm ∈ multiConstructProgMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashS7 : ∀ nm ∈ multiConstructSec7DepsMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanMultiU : ∀ nm ∈ multiFanProgUMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanMultiCommon :
    ∀ nm ∈ multiFanCommonMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false
  notHashFanCommon : ∀ nm ∈ fanCommonMod.names, (rdictProcsOfIdx idx).isHash (idx nm) = false

private theorem isHash_rdictProcsOfIdx_eq (idx : String → ℕ)
    (memSize : ℕ → ℕ) (kMin : ℕ) (f : ℕ) :
    (rdictProcsOfIdx idx memSize kMin).isHash f = (rdictProcsOfIdx idx).isHash f := rfl

private theorem MultiConstructPlaced.mc_both {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ multiConstructProgMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHashMC nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.mc nm b hmem⟩

private theorem MultiConstructPlaced.s7_both {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ multiConstructSec7DepsMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]; exact hP.notHashS7 nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.s7 nm b hmem⟩

private theorem MultiConstructPlaced.fanMultiU_both {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ multiFanProgUMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]
      exact hP.notHashFanMultiU nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.fanMultiU nm b hmem⟩

private theorem MultiConstructPlaced.fanMultiCommon_both {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ multiFanCommonMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]
      exact hP.notHashFanMultiCommon nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.fanMultiCommon nm b hmem⟩

private theorem MultiConstructPlaced.fanCommon_both {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (nm : String) (b : Body String)
    (hmem : (nm, b) ∈ fanCommonMod.procs)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    (rdictProcsOfIdx idx memSize kMin).isHash (idx nm) = false ∧ p.procs[idx nm]? = some (b idx) :=
  ⟨by rw [isHash_rdictProcsOfIdx_eq]
      exact hP.notHashFanCommon nm (List.mem_map.mpr ⟨(nm, b), hmem, rfl⟩),
   hP.fanCommon nm b hmem⟩

private theorem noOracle_leaf {σ : Type} {O : Oracle σ} {p : Program} {f : ℕ} {body : Stmt}
    (hO : O.call f = none) (hproc : p.procs[f]? = some body)
    (hno : ∀ g, ¬ body.DirectCalls g) : p.NoOracle O f :=
  noOracle_of_directCalls hO hproc fun g hg => absurd hg (hno g)

private theorem credits_le_mul_gc {a b : ℕ} (h : a ≤ b) :
    ($(b : ℤ) : Assn) ≤ $(a : ℤ) * Assn.gc := by
  have hdiff : (0 : ℤ) ≤ (b : ℤ) - (a : ℤ) := by omega
  rw [show (b : ℤ) = (a : ℤ) + ((b : ℤ) - (a : ℤ)) by omega, Assn.credits_add]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)

private theorem omeets_weaken_cost {σ α : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : OSpec σ α} {c₁ c₂ : α → List ℕ → ℕ}
    (h : OMeets O w p f (S.withCost c₁)) (hle : ∀ x args, c₁ x args ≤ c₂ x args) :
    OMeets O w p f (S.withCost c₂) :=
  h.conseq (fun x args ds => by
    simp only [OSpec.withCost]
    rw [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (credits_le_mul_gc (hle x args)))
    (fun _ _ _ _ _ => Assn.le_mul_gc _)

private theorem omeets_toOSpec_weaken_cost {σ α : Type} {O : Oracle σ} {w : ℕ} {p : Program} {f : ℕ}
    {S : Spec α} {c₁ c₂ : α → List ℕ → ℕ}
    (h : OMeets O w p f ((S.withCost c₁).toOSpec σ)) (hle : ∀ x args, c₁ x args ≤ c₂ x args) :
    OMeets O w p f ((S.withCost c₂).toOSpec σ) :=
  h.conseq (fun x args ds => by
    simp only [Spec.toOSpec, Spec.withCost]
    rw [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (credits_le_mul_gc (hle x args)))
    (fun _ _ _ _ _ => Assn.le_mul_gc _)

/-- `NoOracle` witnesses for the 13 oracle-free DS9/`idxSet` procedures called by multigraph
`Construct-U-Fans` and `multiFanProgUMod`. -/
private structure MultiDS9NoOracle (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ) : Prop where
  idxInit : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetInit")
  idxSize : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetSize")
  idxMem : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetMem")
  idxCopy : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetCopy")
  idxIns : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetInsert")
  idxDel : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetDelete")
  idxClr : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "idxSetClear")
  colGet : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colGet")
  colFirstEnd : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colFirstEnd")
  colOtherEnd : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "colOtherEnd")
  uMissingColor :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "uMissingColor")
  uReadComp : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "uReadComp")
  uEdgesOfColorCopy :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "uEdgesOfColorCopy")

private theorem multi_ds9_noOracle {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : DS9Placed p idx) (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ) :
    MultiDS9NoOracle w p idx isPriv memSize kMin := by
  let dp := rdictProcsOfIdx idx memSize kMin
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

/-! ### 2. Reused `FanPool` and `MultiFanPool` specs -/

private structure MultiBasePoolSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ) : Prop where
  zeroBuf1P : MeetsPriv w p (idx "zeroBuf1") (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20)
  zeroBuf1O : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "zeroBuf1")
    ((zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20).toOSpec DictState)
  zeroBuf1NoO : p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "zeroBuf1")
  zeroBuf3O : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "zeroBuf3")
    ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)
  clearSeenP : MeetsPriv w p (idx "clearSeenColors")
    (clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25)
  clearSeenNoO :
    p.NoOracle (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) (idx "clearSeenColors")
  lookupVertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolLookupVert")
    (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState)
  lookupPosO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolLookupPos")
    (((fanPoolLookupPosSpec w).withCost fun _ _ => 30).toOSpec DictState)
  readFieldO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolReadField")
    (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState)
  copyOutO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolCopyOut")
    (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState)
  edgeFanO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanEdgeFan")
    (((fanEdgeFanSpec w).withCost fun _ _ => 30).toOSpec DictState)
  edgeFromVO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanEdgeFromV")
    (((fanEdgeFromVSpec w).withCost fun _ _ => 30).toOSpec DictState)
  edgePrevEO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanEdgePrevE")
    (((fanEdgePrevESpec w).withCost fun _ _ => 30).toOSpec DictState)
  edgeNextEO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFanEdgeNextE")
    (((fanEdgeNextESpec w).withCost fun _ _ => 30).toOSpec DictState)
  pathExtendO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPathExtend")
    (((fanPathExtendSpec w).withCost fun _ _ => 170).toOSpec DictState)
  pathClearO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPathClear")
    (((fanPathClearSpec w).withCost fun x _ => 85 * (x.2.2.2.2.1 x.2.2.2.2.2.2.2.2).length + 145).toOSpec DictState)
  initO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "fanPoolInit")
    (((fanPoolInitSpec w).withCost fun _ _ => 170).toOSpec DictState)
  sizeO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p (idx "fanPoolSize")
    (((fanPoolSizeSpec w).withCost fun _ _ => 35).toOSpec DictState)
  isLiveO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolIsLive")
    (((fanPoolIsLiveSpec w).withCost fun _ _ => 55).toOSpec DictState)
  copyIdsO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolCopyIds")
    (((fanPoolCopyIdsSpec w).withCost fun x _ => 30 * x.2.2.1.card + 55).toOSpec DictState)
  clearAllBaseO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "fanPoolClearAll")
    (((fanPoolClearAllSpec w).withCost fun x _ =>
      85 * x.2.2.2.2.2.1.card + 150 * x.2.2.2.2.2.2.2 + 720 * x.2.2.2.2.2.2.1 + 760).toOSpec DictState)
  pruneFindHitO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "pruneFindHit")
    (((pruneFindHitSpec w).withCost fun x _ => 65 * x.Fi.leaves.length + 35).toOSpec DictState)
  mInsertO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFanPoolInsert")
    (((multiFanPoolInsertSpec w).withCost fun x _ => 195 * x.F.leaves.length + 540).toOSpec DictState)
  mDeleteO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFanPoolDelete")
    (((multiFanPoolDeleteSpec w).withCost fun x _ =>
      125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState)
  mReadMetaO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFanReadMeta")
    (((multiFanReadMetaSpec w).withCost fun _ _ => 30).toOSpec DictState)

private theorem multi_placed_basePool {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (N : MultiDS9NoOracle w p idx isPriv memSize kMin) :
    MultiBasePoolSpecs w p idx isPriv memSize kMin := by
  let dp := rdictProcsOfIdx idx memSize kMin
  let O := rdictOracle w dp isPriv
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
  have hZB1 := hP.s7_both "zeroBuf1" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hZB1_P := zeroBuf1Prog_meetsPriv (w := w) (by omega) hZB1.2
  have hZB1_noO : p.NoOracle O (idx "zeroBuf1") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hZB1.1) hZB1.2
      fun _ h => by simp [zeroBuf1Prog, forRange, forUp, Stmt.DirectCalls] at h
  have hZB3 := hP.s7_both "zeroBuf3" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hZB3_P := zeroBuf3Prog_meetsPriv (w := w) (by omega) hZB3.2
  have hZB3_noO : p.NoOracle O (idx "zeroBuf3") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hZB3.1) hZB3.2
      fun _ h => by simp [zeroBuf3Prog, forRange, forUp, Stmt.DirectCalls] at h
  have hCSC := hP.fanCommon_both "clearSeenColors" _ (by simp [fanCommonMod]; rfl) memSize kMin
  have hCSC_P := clearSeenColorsProg_meetsPriv (w := w) (by omega) hCSC.2
  have hCSC_noO : p.NoOracle O (idx "clearSeenColors") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCSC.1) hCSC.2
      fun _ h => by simp [clearSeenColorsProg, forRange, forUp, Stmt.DirectCalls] at h
  have hLV := hP.s7_both "fanPoolLookupVert" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hLV_P := fanPoolLookupVert_meetsPriv (w := w) hLV.2
  have hLV_noO : p.NoOracle O (idx "fanPoolLookupVert") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hLV.1) hLV.2
      fun _ h => by simp [fanPoolLookupVert, Stmt.DirectCalls] at h
  have hLP := hP.s7_both "fanPoolLookupPos" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hLP_P := fanPoolLookupPos_meetsPriv (w := w) hLP.2
  have hLP_noO : p.NoOracle O (idx "fanPoolLookupPos") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hLP.1) hLP.2
      fun _ h => by simp [fanPoolLookupPos, Stmt.DirectCalls] at h
  have hRF := hP.s7_both "fanPoolReadField" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hRF_P := fanPoolReadField_meetsPriv (w := w) hRF.2
  have hRF_noO : p.NoOracle O (idx "fanPoolReadField") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hRF.1) hRF.2
      fun _ h => by simp [fanPoolReadField, Stmt.DirectCalls] at h
  have hCO := hP.s7_both "fanPoolCopyOut" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hCO_P := fanPoolCopyOutProg_meetsPriv (w := w) hCO.2
  have hCO_noO : p.NoOracle O (idx "fanPoolCopyOut") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCO.1) hCO.2
      fun _ h => by simp [fanPoolCopyOutProg, forRange, forUp, Stmt.DirectCalls] at h
  have hAS := hP.s7_both "fpAllocSlot" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hAS_P := fpAllocSlotProg_meetsPriv (w := w) hAS.2
  have hAS_noO : p.NoOracle O (idx "fpAllocSlot") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hAS.1) hAS.2
      fun _ h => by simp [fpAllocSlotProg, Stmt.DirectCalls] at h
  have hAL := hP.s7_both "fpAllocLeaf" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hAL_P := fpAllocLeafProg_meetsPriv (w := w) hAL.2
  have hAL_noO : p.NoOracle O (idx "fpAllocLeaf") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hAL.1) hAL.2
      fun _ h => by simp [fpAllocLeafProg, Stmt.DirectCalls] at h
  have hWR := hP.s7_both "fpWriteRec" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hWR_P := fpWriteRecProg_meetsPriv (w := w) (by omega) hWR.2
  have hWR_noO : p.NoOracle O (idx "fpWriteRec") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hWR.1) hWR.2
      fun _ h => by simp [fpWriteRecProg, Stmt.DirectCalls] at h
  have hCR := hP.s7_both "fpClearRec" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hCR_P := fpClearRecProg_meetsPriv (w := w) (by omega) hCR.2
  have hCR_noO : p.NoOracle O (idx "fpClearRec") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCR.1) hCR.2
      fun _ h => by simp [fpClearRecProg, Stmt.DirectCalls] at h
  have hFL := hP.s7_both "fpFreeLeaves" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFL_P := fpFreeLeavesProg_meetsPriv (w := w) hFL.2
  have hFL_noO : p.NoOracle O (idx "fpFreeLeaves") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hFL.1) hFL.2
      fun _ h => by simp [fpFreeLeavesProg, forRange, forUp, Stmt.DirectCalls] at h
  have hEF := hP.s7_both "fanEdgeFan" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hEF_P := fanEdgeFan_meetsPriv (w := w) hEF.2
  have hEF_noO : p.NoOracle O (idx "fanEdgeFan") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEF.1) hEF.2
      fun _ h => by simp [fanEdgeFan, Stmt.DirectCalls] at h
  have hEFV := hP.s7_both "fanEdgeFromV" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hEFV_P := fanEdgeFromV_meetsPriv (w := w) hEFV.2
  have hEFV_noO : p.NoOracle O (idx "fanEdgeFromV") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEFV.1) hEFV.2
      fun _ h => by simp [fanEdgeFromV, Stmt.DirectCalls] at h
  have hEPE := hP.s7_both "fanEdgePrevE" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hEPE_P := fanEdgePrevE_meetsPriv (w := w) hEPE.2
  have hEPE_noO : p.NoOracle O (idx "fanEdgePrevE") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEPE.1) hEPE.2
      fun _ h => by simp [fanEdgePrevE, Stmt.DirectCalls] at h
  have hENE := hP.mc_both "multiFanEdgeNextE" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hENE_P := fanEdgeNextEProg_meetsPriv (w := w) hENE.2
  have hENE_noO : p.NoOracle O (idx "multiFanEdgeNextE") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hENE.1) hENE.2
      fun _ h => by simp [fanEdgeNextEProg, Stmt.DirectCalls] at h
  have hPE := hP.s7_both "fanPathExtend" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hPE_P := fanPathExtendProg_meetsPriv (w := w) hPE.2
  have hPE_noO : p.NoOracle O (idx "fanPathExtend") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hPE.1) hPE.2
      fun _ h => by simp [fanPathExtendProg, Stmt.DirectCalls] at h
  have hPC := hP.s7_both "fanPathClear" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hPC_P := fanPathClearProg_meetsPriv (w := w) hPC.2
  have hPC_noO : p.NoOracle O (idx "fanPathClear") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hPC.1) hPC.2
      fun _ h => by simp [fanPathClearProg, forRange, forUp, Stmt.DirectCalls] at h
  have hRM := hP.mc_both "multiFanReadMeta" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hRM_P := multiFanReadMetaProg_meetsPriv (w := w) hRM.2
  have hRM_noO : p.NoOracle O (idx "multiFanReadMeta") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hRM.1) hRM.2
      fun _ h => by simp [multiFanReadMetaProg, Stmt.DirectCalls] at h
  -- Composed `MeetsPriv` + `NoOracle`
  have hFPI := hP.s7_both "fanPoolInit" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPI_P := fanPoolInitProg_meetsPriv (w := w) hFPI.2 hIdxInit
  have hFPI_noO : p.NoOracle O (idx "fanPoolInit") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPI.1) hFPI.2 fun g hg => by
      simp [fanPoolInitProg, Stmt.DirectCalls] at hg; subst hg; exact N.idxInit
  have hFPS := hP.s7_both "fanPoolSize" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPS_P := fanPoolSize_meetsPriv (w := w) hFPS.2 hIdxSize
  have hFPS_noO : p.NoOracle O (idx "fanPoolSize") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPS.1) hFPS.2 fun g hg => by
      simp [fanPoolSize, Stmt.DirectCalls] at hg; subst hg; exact N.idxSize
  have hFPIL := hP.s7_both "fanPoolIsLive" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPIL_P := fanPoolIsLive_meetsPriv (w := w) hFPIL.2 hIdxMem
  have hFPIL_noO : p.NoOracle O (idx "fanPoolIsLive") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIL.1) hFPIL.2 fun g hg => by
      simp [fanPoolIsLive, Stmt.DirectCalls] at hg; subst hg; exact N.idxMem
  have hFPCI := hP.s7_both "fanPoolCopyIds" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPCI_P := fanPoolCopyIds_meetsPriv (w := w) hFPCI.2 hIdxCopy
  have hFPCI_noO : p.NoOracle O (idx "fanPoolCopyIds") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPCI.1) hFPCI.2 fun g hg => by
      simp [fanPoolCopyIds, Stmt.DirectCalls] at hg; subst hg; exact N.idxCopy
  have hIL := hP.s7_both "fpInsertLeaves" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hIL_P := fpInsertLeavesProg_meetsPriv (w := w) hIL.2 hAL_P
  have hIL_noO : p.NoOracle O (idx "fpInsertLeaves") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hIL.1) hIL.2 fun g hg => by
      simp [fpInsertLeavesProg, forRange, forUp, Stmt.DirectCalls] at hg; subst hg; exact hAL_noO
  have hFPIns := hP.s7_both "fanPoolInsert" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPIns_P := fanPoolInsertProg_meetsPriv (w := w) hFPIns.2 hAS_P hIL_P hWR_P hIdxIns
  have hFPIns_noO : p.NoOracle O (idx "fanPoolInsert") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPIns.1) hFPIns.2 fun g hg => by
      simp [fanPoolInsertProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl | rfl
      · exact hAS_noO
      · exact hIL_noO
      · exact hWR_noO
      · exact N.idxIns
  have hFPDel := hP.s7_both "fanPoolDelete" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPDel_P := fanPoolDeleteProg_meetsPriv (w := w) hFPDel.2 hFL_P hCR_P hIdxDel
  have hFPDel_noO : p.NoOracle O (idx "fanPoolDelete") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPDel.1) hFPDel.2 fun g hg => by
      simp [fanPoolDeleteProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact hFL_noO
      · exact hCR_noO
      · exact N.idxDel
  have hFPCE := hP.s7_both "fanPoolClearEmpty" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hFPCE_P := fanPoolClearEmptyProg_meetsPriv (w := w) hFPCE.2 hIdxClr hZB1_P
  have hFPCE_noO : p.NoOracle O (idx "fanPoolClearEmpty") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hFPCE.1) hFPCE.2 fun g hg => by
      simp [fanPoolClearEmptyProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact hZB1_noO
      · exact N.idxClr
      · exact hZB1_noO
  have hFPCA := hP.s7_both "fanPoolClearAll" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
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
  have hPFH := hP.s7_both "pruneFindHit" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hPFH_P := pruneFindHitProg_meetsPriv (w := w) hPFH.2 hLV_P
  have hPFH_noO : p.NoOracle O (idx "pruneFindHit") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hPFH.1) hPFH.2 fun g hg => by
      simp [pruneFindHitProg, forRange, forUp, Stmt.DirectCalls] at hg; subst hg; exact hLV_noO
  have hMIns := hP.mc_both "multiFanPoolInsert" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMIns_P := multiFanPoolInsertProg_meetsPriv (w := w) hMIns.2 hFPIns_P
  have hMIns_noO : p.NoOracle O (idx "multiFanPoolInsert") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hMIns.1) hMIns.2 fun g hg => by
      simp [multiFanPoolInsertProg, Stmt.DirectCalls] at hg; subst hg; exact hFPIns_noO
  have hMDel := hP.mc_both "multiFanPoolDelete" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMDel_P := multiFanPoolDeleteProg_meetsPriv (w := w) hMDel.2 hFPDel_P
  have hMDel_noO : p.NoOracle O (idx "multiFanPoolDelete") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hMDel.1) hMDel.2 fun g hg => by
      simp [multiFanPoolDeleteProg, Stmt.DirectCalls] at hg; subst hg; exact hFPDel_noO
  exact {
    zeroBuf1P := hZB1_P
    zeroBuf1O := hZB1_P.toOracle hZB1_noO
    zeroBuf1NoO := hZB1_noO
    zeroBuf3O := hZB3_P.toOracle hZB3_noO
    clearSeenP := hCSC_P
    clearSeenNoO := hCSC_noO
    lookupVertO := hLV_P.toOracle hLV_noO
    lookupPosO := hLP_P.toOracle hLP_noO
    readFieldO := hRF_P.toOracle hRF_noO
    copyOutO := hCO_P.toOracle hCO_noO
    edgeFanO := hEF_P.toOracle hEF_noO
    edgeFromVO := hEFV_P.toOracle hEFV_noO
    edgePrevEO := hEPE_P.toOracle hEPE_noO
    edgeNextEO := hENE_P.toOracle hENE_noO
    pathExtendO := hPE_P.toOracle hPE_noO
    pathClearO := hPC_P.toOracle hPC_noO
    initO := hFPI_P.toOracle hFPI_noO
    sizeO := hFPS_P.toOracle hFPS_noO
    isLiveO := hFPIL_P.toOracle hFPIL_noO
    copyIdsO := hFPCI_P.toOracle hFPCI_noO
    clearAllBaseO := hFPCA_P.toOracle hFPCA_noO
    pruneFindHitO := hPFH_P.toOracle hPFH_noO
    mInsertO := hMIns_P.toOracle hMIns_noO
    mDeleteO := hMDel_P.toOracle hMDel_noO
    mReadMetaO := hRM_P.toOracle hRM_noO
  }

/-! ### 3. `MultiFanPoolPath` and `FanProg` multigraph specs -/

private structure MultiPathAndFanSpecs (w : ℕ) (p : Program) (idx : String → ℕ)
    (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (kMin : ℕ) : Prop where
  copyUEdgesO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "copyUEdgesOfColor")
    (((copyUEdgesOfColorSpec w).withCost fun x _ =>
      220 * (EdgeGraph.uEdgesOfColor x.U x.α).card + 340).toOSpec DictState)
  pathClearFullO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiPathClearFull")
    ((multiPathClearFullSpec w).withCost fun x _ => 280 * (x.pref x.F).length + 300)
  pathExtendFullO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiPathExtendFull")
    ((multiPathExtendFullSpec w).withCost fun _ _ => 250)
  mClearAllO : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFanPoolClearAll")
    ((multiFanPoolClearAllSpec w).withCost fun x _ =>
      285 * x.S.card + 150 * x.lb + 980 * x.fb + 940)
  rotateMultiChainU : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "rotateMultiChainU")
    ((rotateMultiChainUSpec w).withCost fun x _ =>
      2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45)
  findTriv : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFindTrivialColor")
    ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35)
  findRepeat : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiFindRepeat")
    (((multiFindRepeatSpec w).withCost fun x _ =>
      95 * (x.1 * x.2.1) + 70 * x.2.1 + 120).toOSpec DictState)
  uAvoidMultiFan : OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "uAvoidingMultiVizingFan")
    ((uAvoidingMultiVizingFanSpec w).withCost fun (_, _, G, _, _, _, uEdge, mu, _, _, _) _ =>
      1090 * G.deg uEdge.center + 420 * mu + 960)

private theorem multi_placed_pathAndFan {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (N : MultiDS9NoOracle w p idx isPriv memSize kMin)
    (D : DS9Specs w p idx isPriv memSize kMin)
    (FP : MultiBasePoolSpecs w p idx isPriv memSize kMin) :
    MultiPathAndFanSpecs w p idx isPriv memSize kMin := by
  let dp := rdictProcsOfIdx idx memSize kMin
  let O := rdictOracle w dp isPriv
  -- `copyUEdgesOfColor`
  have hCopyUE := hP.s7_both "copyUEdgesOfColor" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hCopyUE_P := copyUEdgesOfColorProg_meetsPriv (w := w) hCopyUE.2
    D.uEdgesOfColorCopy D.uReadComp FP.zeroBuf1P
  have hCopyUE_noO : p.NoOracle O (idx "copyUEdgesOfColor") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hCopyUE.1) hCopyUE.2 fun g hg => by
      simp [copyUEdgesOfColorProg, forRange, forUp, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact N.uEdgesOfColorCopy
      · exact N.uReadComp
      · exact FP.zeroBuf1NoO
  -- `MultiFanPoolPath`
  have hPCP := hP.mc_both "multiPathClearPar" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hPCP_O := multiPathClearParProg_omeets (w := w) (dp := dp) hPCP.1 hPCP.2 isPriv
    FP.readFieldO (D.colFirstEnd.toOracle N.colFirstEnd) (D.colOtherEnd.toOracle N.colOtherEnd)
    D.parDelete FP.edgeNextEO
  have hPCF := hP.mc_both "multiPathClearFull" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hPCF_O := multiPathClearFullProg_omeets (w := w) (dp := dp) hPCF.1 hPCF.2 isPriv
    hPCP_O FP.pathClearO
  have hPEF := hP.mc_both "multiPathExtendFull" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hPEF_O := multiPathExtendFullProg_omeets (w := w) (dp := dp) hPEF.1 hPEF.2 isPriv
    FP.pathExtendO D.parInsert
  have hMCA := hP.mc_both "multiFanPoolClearAll" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMCA_O := multiFanPoolClearAllProg_omeets (w := w) (dp := dp) hMCA.1 hMCA.2 isPriv
    FP.copyIdsO hPCP_O FP.zeroBuf1O FP.clearAllBaseO
  -- `FanProg` multigraph helpers & `uAvoidingMultiVizingFan`
  have hRot := hP.fanMultiU_both "rotateMultiChainU" _ (by simp [multiFanProgUMod]; rfl) memSize kMin
  have hRot_O := rotateMultiChainUProg_omeets (w := w) (dp := dp) hRot.1 hRot.2 isPriv D.uColSet
  have hTriv := hP.fanMultiCommon_both "multiFindTrivialColor" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hTriv_O := multiFindTrivialColorProg_omeets (w := w) (dp := dp) hTriv.1 hTriv.2 isPriv
    D.colEdgeOfColor
  have hMark := hP.fanMultiCommon_both "multiMarkInitColors" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hMark_P := multiMarkInitColorsProg_meetsPriv (w := w) (by omega) hMark.2
  have hMark_noO : p.NoOracle O (idx "multiMarkInitColors") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hMark.1) hMark.2
      fun _ h => by simp [multiMarkInitColorsProg, Stmt.DirectCalls] at h
  have hScan := hP.fanMultiCommon_both "multiScanRepeat" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hScan_P := multiScanRepeatProg_meetsPriv (w := w) (by omega) hScan.2
  have hScan_noO : p.NoOracle O (idx "multiScanRepeat") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hScan.1) hScan.2
      fun _ h => by simp [multiScanRepeatProg, forRange, forUp, Stmt.DirectCalls] at h
  have hRep := hP.fanMultiCommon_both "multiFindRepeat" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hRep_P := multiFindRepeatProg_meetsPriv (w := w) hRep.2 hMark_P hScan_P FP.clearSeenP
  have hRep_noO : p.NoOracle O (idx "multiFindRepeat") :=
    noOracle_of_directCalls (rdictOracle_call_of_not_isHash hRep.1) hRep.2 fun g hg => by
      simp [multiFindRepeatProg, Stmt.DirectCalls] at hg
      rcases hg with rfl | rfl | rfl
      · exact hMark_noO
      · exact hScan_noO
      · exact FP.clearSeenNoO
  have hChk := hP.fanMultiCommon_both "multiCheckLeafColors" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hChk_O := multiCheckLeafColorsProg_omeets (w := w) (dp := dp) hChk.1 hChk.2 isPriv
    D.colEdgeOfColor
  have hEnq := hP.fanMultiCommon_both "multiEnqueueColors" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hEnq_P := multiEnqueueColorsProg_meetsPriv (w := w) (by omega) hEnq.2
  have hEnq_noO : p.NoOracle O (idx "multiEnqueueColors") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hEnq.1) hEnq.2
      fun _ h => by simp [multiEnqueueColorsProg, forRange, forUp, Stmt.DirectCalls] at h
  have hCln := hP.fanMultiCommon_both "multiFanCleanup" _
    (by simp [multiFanCommonMod]; rfl) memSize kMin
  have hCln_P := multiFanCleanupProg_meetsPriv (w := w) (by omega) hCln.2
  have hCln_noO : p.NoOracle O (idx "multiFanCleanup") :=
    noOracle_leaf (rdictOracle_call_of_not_isHash hCln.1) hCln.2
      fun _ h => by simp [multiFanCleanupProg, forRange, forUp, Stmt.DirectCalls] at h
  have hAdd := hP.fanMultiU_both "uMultiFanAddLeaf" _ (by simp [multiFanProgUMod]; rfl) memSize kMin
  have hAdd_O := uMultiFanAddLeafProg_omeets (w := w) (dp := dp) hAdd.1 hAdd.2 isPriv
    D.uMultiMissingColors hChk_O (hEnq_P.toOracle hEnq_noO)
  have hStp := hP.fanMultiU_both "uMultiFanStep" _ (by simp [multiFanProgUMod]; rfl) memSize kMin
  have hStp_O := uMultiFanStepProg_omeets (w := w) (dp := dp) hStp.1 hStp.2 isPriv
    D.colEdgeOfColor (D.colOtherEnd.toOracle N.colOtherEnd) hAdd_O
  have hLp := hP.fanMultiU_both "uAvoidingMultiVizingFanLoop" _
    (by simp [multiFanProgUMod]; rfl) memSize kMin
  have hLp_O := uAvoidingMultiVizingFanLoopProg_omeets (w := w) (dp := dp) hLp.1 hLp.2 isPriv hStp_O
  have hFan := hP.fanMultiU_both "uAvoidingMultiVizingFan" _
    (by simp [multiFanProgUMod]; rfl) memSize kMin
  have hFan_O := uAvoidingMultiVizingFanProg_omeets (w := w) (dp := dp) hFan.1 hFan.2 isPriv
    hAdd_O hLp_O (hCln_P.toOracle hCln_noO)
  exact {
    copyUEdgesO := hCopyUE_P.toOracle hCopyUE_noO
    pathClearFullO := hPCF_O
    pathExtendFullO := hPEF_O
    mClearAllO := hMCA_O
    rotateMultiChainU := hRot_O
    findTriv := hTriv_O
    findRepeat := hRep_P.toOracle hRep_noO
    uAvoidMultiFan := hFan_O
  }

/-! ### 4. Placed `multiPruneVizingFans` and `multiReduceUEdges` -/

private theorem multi_placed_prune {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (N : MultiDS9NoOracle w p idx isPriv memSize kMin)
    (D : DS9Specs w p idx isPriv memSize kMin)
    (FP : MultiBasePoolSpecs w p idx isPriv memSize kMin)
    (MF : MultiPathAndFanSpecs w p idx isPriv memSize kMin) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiPruneVizingFans")
      ((multiPruneVizingFansSpec w).withCost fun x _ =>
        (5500 * x.degBound + 620 * x.μ + 1100 * x.vCap + 25 * x.cCap + 14450) *
          (EdgeGraph.uEdgesOfColor x.U x.α).card + 600) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have hPair := hP.mc_both "multiPrunePrePair" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hPair_O := multiPrunePrePairProg_omeets (w := w) (dp := dp) hPair.1 hPair.2 isPriv
    D.parDelete D.uDeleteEdge D.uColSet
  have hScan := hP.mc_both "multiPrunePreScan" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hScan_O := multiPrunePreScanProg_omeets (w := w) (dp := dp) hScan.1 hScan.2 isPriv
    D.parLookup D.parInsert hPair_O
  have hComp := hP.mc_both "multiPrunePreCompact" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hComp_O := multiPrunePreCompactProg_omeets (w := w) (dp := dp) (by omega) hComp.1 hComp.2 isPriv
    D.parDelete
  have hPre := hP.mc_both "multiPrunePre" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hPre_O := multiPrunePreProg_omeets (w := w) (dp := dp) hPre.1 hPre.2 isPriv
    MF.copyUEdgesO hScan_O hComp_O
  have hC1 := hP.mc_both "multiPruneCase1" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC1_O := multiPruneCase1Prog_omeets (w := w) (dp := dp) hC1.1 hC1.2 isPriv
    FP.copyOutO MF.rotateMultiChainU D.uColSet FP.readFieldO D.uDeleteEdge FP.mDeleteO FP.zeroBuf3O
  have hC2 := hP.mc_both "multiPruneCase2" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC2_O := multiPruneCase2Prog_omeets (w := w) (dp := dp) hC2.1 hC2.2 isPriv
    MF.rotateMultiChainU D.uColSet FP.readFieldO D.uDeleteEdge FP.mDeleteO FP.zeroBuf3O
  have hC3F := hP.mc_both "multiPruneCase3Finish" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC3F_O := multiPruneCase3FinishProg_omeets (w := w) (dp := dp) hC3F.1 hC3F.2 isPriv
    (D.uMissingColor.toOracle N.uMissingColor) D.uInsertFan D.uColSet
  have hC3D := hP.mc_both "multiPruneCase3DelBoth" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC3D_O := multiPruneCase3DelBothProg_omeets (w := w) (dp := dp) hC3D.1 hC3D.2 isPriv
    D.uDeleteEdge hC3F_O
  have hC3R := hP.mc_both "multiPruneCase3RotJ" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC3R_O := multiPruneCase3RotJProg_omeets (w := w) (dp := dp) hC3R.1 hC3R.2 isPriv
    FP.copyOutO MF.rotateMultiChainU FP.readFieldO hC3D_O FP.mDeleteO FP.zeroBuf3O
  have hC3 := hP.mc_both "multiPruneCase3" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hC3_O := multiPruneCase3Prog_omeets (w := w) (dp := dp) hC3.1 hC3.2 isPriv
    MF.rotateMultiChainU FP.zeroBuf3O hC3R_O
  have hMeta := hP.mc_both "multiComputeMeta" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMeta_O := multiComputeMetaProg_omeets (w := w) (dp := dp) hMeta.1 hMeta.2 isPriv
    MF.findTriv MF.findRepeat
  have hIns := hP.mc_both "multiPruneInsertDisjoint" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hIns_O := multiPruneInsertDisjointProg_omeets (w := w) (dp := dp) hIns.1 hIns.2 isPriv
    hMeta_O FP.mInsertO FP.zeroBuf3O FP.zeroBuf1O
  have hHit := hP.mc_both "multiPruneHitDispatch" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hHit_O := multiPruneHitDispatchProg_omeets (w := w) (dp := dp) hHit.1 hHit.2 isPriv
    FP.zeroBuf1O FP.lookupVertO FP.lookupPosO hC2_O hC3_O
  have hStep := hP.mc_both "multiPruneStep" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hStep_O := multiPruneStepProg_omeets (w := w) (dp := dp) hStep.1 hStep.2 isPriv
    FP.lookupVertO FP.lookupPosO hC1_O MF.uAvoidMultiFan FP.pruneFindHitO hIns_O hHit_O
  have hPrune := hP.mc_both "multiPruneVizingFans" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  exact multiPruneVizingFansProg_omeets (w := w) (dp := dp) hPrune.1 hPrune.2 isPriv
    hPre_O hStep_O FP.zeroBuf3O

private theorem multi_placed_reduce {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ) (kMin : ℕ)
    (N : MultiDS9NoOracle w p idx isPriv memSize kMin)
    (D : DS9Specs w p idx isPriv memSize kMin)
    (FP : MultiBasePoolSpecs w p idx isPriv memSize kMin)
    (MF : MultiPathAndFanSpecs w p idx isPriv memSize kMin) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiReduceUEdges")
      ((multiReduceUEdgesSpec w).withCost fun x _ =>
        51000 * EdgeGraph.colorCount x.G x.χ x.α +
          (24200 * x.degBound + 10400 * x.μ + 111000) * x.ℱ₀.card +
          150 * x.lb + 980 * x.fb + 4500) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  -- Activation and fan-removal helpers
  have hVT := hP.mc_both "multiVizingTriv" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hVT_O := multiVizingTrivProg_omeets (w := w) (dp := dp) hVT.1 hVT.2 isPriv
    MF.rotateMultiChainU D.uFindComponent
  have hVRT := hP.mc_both "multiVizingRotTarget" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hVRT_O := multiVizingRotTargetProg_omeets (w := w) (dp := dp) hVRT.1 hVRT.2 isPriv
    MF.rotateMultiChainU
  have hVNT := hP.mc_both "multiVizingNonTriv" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hVNT_O := multiVizingNonTrivProg_omeets (w := w) (dp := dp) hVNT.1 hVNT.2 isPriv
    D.colEdgeOfColor MF.rotateMultiChainU D.altPathFlipU hVRT_O D.uFindComponent
  have hVTF := hP.mc_both "multiVizingTrivFan" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hVTF_O := multiVizingTrivFanProg_omeets (w := w) (dp := dp) (by omega) hVTF.1 hVTF.2 isPriv
    FP.readFieldO FP.mReadMetaO FP.copyOutO hVT_O FP.zeroBuf3O
  have hVAF := hP.mc_both "multiVizingAtFan" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hVAF_O := multiVizingAtFanProg_omeets (w := w) (dp := dp) (by omega) hVAF.1 hVAF.2 isPriv
    FP.readFieldO FP.mReadMetaO FP.copyOutO hVNT_O FP.zeroBuf3O
  have hDelUE := hP.mc_both "multiDeleteFanUEdge" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hDelUE_O := deleteMultiFanUEdgeProg_omeets (w := w) (dp := dp) (by omega) hDelUE.1 hDelUE.2 isPriv
    FP.readFieldO D.uDeleteEdge
  have hMDB := hP.mc_both "multiMaybeDelById" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMDB_O := maybeDelByIdProg_omeets (w := w) (dp := dp) hMDB.1 hMDB.2 isPriv
    (omeets_weaken_cost D.uDeleteById fun _ _ => by omega)
  have hRemF := hP.mc_both "multiRemoveFanFull" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hRemF_O := removeMultiFanFullProg_omeets (w := w) (dp := dp) hRemF.1 hRemF.2 isPriv
    hDelUE_O MF.pathClearFullO FP.mDeleteO
  have hMRY := hP.mc_both "multiMaybeRemoveAtY" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hMRY_O := maybeRemoveAtYProg_omeets (w := w) (dp := dp) hMRY.1 hMRY.2 isPriv
    (omeets_toOSpec_weaken_cost FP.lookupVertO fun _ _ => by omega) hRemF_O
  have hTwo := hP.mc_both "multiTwoFanActivateAndRemove" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hTwo_O := twoMultiFanActivateAndRemoveProg_omeets (w := w) (dp := dp) hTwo.1 hTwo.2 isPriv
    hVAF_O hRemF_O
  -- `Update-Path` cases and loop
  have hUC3 := hP.mc_both "multiUpdatePathCase3" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUC3_O := multiUpdatePathCase3Prog_omeets (w := w) (dp := dp) hUC3.1 hUC3.2 isPriv
    hDelUE_O hVAF_O hMDB_O MF.pathClearFullO FP.mDeleteO hMRY_O
  have hUC2 := hP.mc_both "multiUpdatePathCase2" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUC2_O := multiUpdatePathCase2Prog_omeets (w := w) (dp := dp) hUC2.1 hUC2.2 isPriv
    D.uColSet hTwo_O
  have hUC2p := hP.mc_both "multiUpdatePathCase2Prime" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUC2p_O := multiUpdatePathCase2PrimeProg_omeets (w := w) (dp := dp) (by omega)
    hUC2p.1 hUC2p.2 isPriv FP.readFieldO D.uColSet hTwo_O
  have hUC1 := hP.mc_both "multiUpdatePathCase1" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUC1_O := multiUpdatePathCase1Prog_omeets (w := w) (dp := dp) (by omega)
    hUC1.1 hUC1.2 isPriv FP.readFieldO FP.edgePrevEO (D.colOtherEnd.toOracle N.colOtherEnd)
    (D.colGet.toOracle N.colGet) D.uColSet hTwo_O D.uInsertFan
  have hUHit := hP.mc_both "multiUpdatePathHit" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUHit_O := multiUpdatePathHitProg_omeets (w := w) (dp := dp) hUHit.1 hUHit.2 isPriv
    FP.edgeFanO FP.edgeFromVO hUC1_O hUC2_O hUC2p_O
  have hUExt := hP.mc_both "multiUpdatePathExtend" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUExt_O := multiUpdatePathExtendProg_omeets (w := w) (dp := dp) hUExt.1 hUExt.2 isPriv
    MF.pathExtendFullO D.colEdgeOfColor hUC3_O
  have hUStep := hP.mc_both "multiUpdatePathStep" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUStep_O := multiUpdatePathStepProg_omeets (w := w) (dp := dp) hUStep.1 hUStep.2 isPriv
    D.colEdgeOfColor (D.colOtherEnd.toOracle N.colOtherEnd) D.parLookup hUC3_O hUExt_O hUHit_O
  have hUP := hP.mc_both "multiUpdatePath" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hUP_O := multiUpdatePathProg_omeets (w := w) (dp := dp) (by omega) hUP.1 hUP.2 isPriv
    FP.readFieldO FP.mReadMetaO hUStep_O
  -- Trivial activation + `Reduce-U-Edges` round and loop
  have hATO := hP.mc_both "multiActivateTrivialOne" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hATO_O := activateTrivialOneProg_omeets (w := w) (dp := dp) hATO.1 hATO.2 isPriv
    hDelUE_O hVTF_O hMDB_O FP.mDeleteO
  have hATF := hP.mc_both "multiActivateTrivialFans" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hATF_O := activateTrivialMultiFansProg_omeets (w := w) (dp := dp) hATF.1 hATF.2 isPriv
    FP.copyIdsO FP.mReadMetaO hATO_O FP.zeroBuf1O
  have hRR := hP.mc_both "multiReduceRound" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hRR_O := multiReduceRoundProg_omeets (w := w) (dp := dp) hRR.1 hRR.2 isPriv
    FP.copyIdsO FP.isLiveO hUP_O FP.zeroBuf1O
  have hRed := hP.mc_both "multiReduceUEdges" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  exact multiReduceUEdgesProg_omeets (w := w) (dp := dp) hRed.1 hRed.2 isPriv
    FP.sizeO hATF_O hRR_O MF.mClearAllO

/-! ### 5. Top-level placed Lemma A.7 and `MultiConstructUFansProgMeets` -/

/-- Placed **Lemma A.7** (`multiConstructUFansRaw`) for any program satisfying
`MultiConstructPlaced p idx` at word size `17 < 2 ^ w`. -/
theorem multiConstruct_placed_lemma_A_7_prog {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 17 < 2 ^ w) (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    OMeets (rdictOracle w (rdictProcsOfIdx idx memSize kMin) isPriv) w p
      (idx "multiConstructUFansRaw")
      ((multiConstructUFansSpec w).withCost fun x _ =>
        65000 * x.cCfg.m + 480000 * x.degBound * (x.G.uncolored x.χ).card) := by
  let dp := rdictProcsOfIdx idx memSize kMin
  have N := multi_ds9_noOracle (w := w) hP.ds9 isPriv memSize kMin
  have D := ds9_placed_specs (w := w) (by omega) hP.ds9 isPriv memSize kMin
  have FP := multi_placed_basePool hw hP isPriv memSize kMin N
  have MF := multi_placed_pathAndFan hw hP isPriv memSize kMin N D FP
  have hPrune := multi_placed_prune hw hP isPriv memSize kMin N D FP MF
  have hReduce := multi_placed_reduce hw hP isPriv memSize kMin N D FP MF
  have hInit := hP.s7_both "initUEdges" _ (by simp [multiConstructSec7DepsMod]; rfl) memSize kMin
  have hInit_O := multiInitUEdgesProg_omeets (w := w) (dp := dp) hInit.1 hInit.2 isPriv
    (D.colGet.toOracle N.colGet)
    (D.colFirstEnd.toOracle N.colFirstEnd)
    (D.colOtherEnd.toOracle N.colOtherEnd)
    (D.uMissingColor.toOracle N.uMissingColor)
    D.uInsertEdge
  have hDelCol := hP.mc_both "multiDeleteUEdgesOfColor" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hDelCol_O := deleteUEdgesOfColorProg_omeets (w := w) (dp := dp) hDelCol.1 hDelCol.2 isPriv
    (D.uEdgesOfColorCopy.toOracle N.uEdgesOfColorCopy)
    D.uDeleteById FP.zeroBuf1O
  have hExt := hP.mc_both "multiExtractUFans" _ (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hExt_O := extractUFansProg_omeets (w := w) (dp := dp) hExt.1 hExt.2 isPriv hDelCol_O
  have hStep := hP.mc_both "multiConstructUFansStep" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  have hStep_O := multiConstructUFansStepProg_omeets (w := w) (dp := dp) hStep.1 hStep.2 isPriv
    FP.initO hPrune hReduce
  have hRaw := hP.mc_both "multiConstructUFansRaw" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  exact lemma_A_7_prog (w := w) (dp := dp) hRaw.1 hRaw.2 isPriv hInit_O hStep_O hExt_O

/-- **Discharge multigraph `Extend-To`'s `MultiConstructUFansProgMeets` hypothesis (Lemma A.7)**
for any program `p` placing `multiConstructProgMod`, `multiConstructSec7DepsMod`,
`multiFanProgUMod`, `multiFanCommonMod`, `fanCommonMod`, and `ds9CoreMods`
(`MultiConstructPlaced p idx`), for every word size `w`, every private-address predicate
`isPriv : ℕ → Bool`, and any dictionary parameters `(memSize, kMin)`. -/
theorem multiConstruct_placed_multiConstructUFansProgMeets {w : ℕ} {p : Program}
    {idx : String → ℕ} (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    MultiConstructUFansProgMeets multiConstructUFansProgCfg (rdictProcsOfIdx idx memSize kMin)
      isPriv w p (idx "multiConstructUFans") := by
  have hTop := hP.mc_both "multiConstructUFans" _
    (by simp [multiConstructProgMod]; rfl) memSize kMin
  by_cases hw : 17 < 2 ^ w
  · have hRaw := multiConstruct_placed_lemma_A_7_prog hw hP isPriv memSize kMin
    exact multiConstructUFansExtendProg_omeets hTop.1 hTop.2 isPriv hRaw
  · -- When `¬ (17 < 2 ^ w)`, `multiConstructUFansProgCfg.wordBound n m ≥ 20` makes `pre` vacuous
    unfold MultiConstructUFansProgMeets
    refine OMeets.of_body (rdictOracle_call_of_not_isHash hTop.1) hTop.2 fun x args ds => ?_
    rcases x with ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩
    intro st ds' ω h hf c hPre _ _ _ _
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [OSpec.withCost, multiConstructUFansProgOSpec] at hPre
    obtain ⟨_, _, _, _, _, _, _, hPre, _⟩ := hPre
    obtain ⟨cH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨uH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h20 : 20 ≤ multiConstructUFansProgCfg.wordBound cCfg.n cCfg.m := by
      simp [multiConstructUFansProgCfg, ConstructUFansProgCfg.wordBound]
    omega

/-- Wrapper structure holding multigraph `Extend-To`'s `MultiConstructUFansProgMeets` hypothesis
for a placed multigraph `Construct-U-Fans` module (keeps `whnf` `O(1)` when instantiated at
concrete `multiConstructProg` / `multiConstructIdx`). -/
structure MultiConstructExtendSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) : Prop where
  multiConstructUFans : MultiConstructUFansProgMeets multiConstructUFansProgCfg
    (rdictProcsOfIdx idx memSize kMin) isPriv w p (idx "multiConstructUFans")

/-- Placed wrapper bundle discharging multigraph `Extend-To`'s `MultiConstructUFansProgMeets`. -/
theorem multiConstruct_placed_extend_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : MultiConstructPlaced p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    MultiConstructExtendSpecs w p idx isPriv memSize kMin :=
  ⟨multiConstruct_placed_multiConstructUFansProgMeets hP isPriv memSize kMin⟩

/-! ### 6. Concrete non-vacuous placement on `multiConstructProg` -/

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

private theorem multiConstructCore_not_rdict (name : String)
    (hmem : name ∈ linkNames multiConstructCoreMods) :
    (rdictProcsOfIdx multiConstructIdx).isHash (multiConstructIdx name) = false := by
  have hdisj : (linkNames multiConstructCoreMods).all
      (fun s => decide (s ∉ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"])) =
      true := by decide
  have hnot : name ∉ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] :=
    of_decide_eq_true (List.all_eq_true.mp hdisj name hmem)
  have hmem_all : name ∈ linkNames multiConstructMods := by
    rw [multiConstructMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
    exact Or.inl hmem
  have hne_rdict : ∀ r ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      multiConstructIdx name ≠ multiConstructIdx r := fun r hr => by
    have hr_mem : r ∈ linkNames multiConstructMods := by
      rw [multiConstructMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      right; simpa [linkProcs, rdictStubMod] using hr
    exact linkIndex_ne_of_ne' hmem_all hr_mem fun heq => hnot (heq ▸ hr)
  dsimp only [RDictProcs.isHash, rdictProcsOfIdx]
  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
  exact ⟨⟨⟨⟨hne_rdict "rdictInit" (by simp), hne_rdict "rdictLookup" (by simp)⟩,
    hne_rdict "rdictInsert" (by simp)⟩, hne_rdict "rdictDelete" (by simp)⟩,
    hne_rdict "rdictClear" (by simp)⟩

/-- The standalone linked program `multiConstructProg` satisfies
`MultiConstructPlaced multiConstructProg multiConstructIdx`. -/
theorem multiConstructProg_placed :
    MultiConstructPlaced multiConstructProg multiConstructIdx := by
  have hmem_rdict : ∀ s ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"],
      s ∈ linkNames multiConstructMods := by
    intro s hs
    rw [multiConstructMods, linkNames, linkProcs_append, List.map_append, List.mem_append]; right
    simpa [linkProcs, rdictStubMod] using hs
  have hne_rdict : ∀ a b,
      a ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      b ∈ ["rdictInit", "rdictLookup", "rdictInsert", "rdictDelete", "rdictClear"] →
      a ≠ b → multiConstructIdx a ≠ multiConstructIdx b :=
    fun a b ha hb hab => linkIndex_ne_of_ne' (hmem_rdict a ha) (hmem_rdict b hb) hab
  exact {
    mc := link_placed multiConstructMods_nodup
      (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods])
    s7 := link_placed multiConstructMods_nodup
      (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods])
    fanMultiU := link_placed multiConstructMods_nodup
      (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods])
    fanMultiCommon := link_placed multiConstructMods_nodup
      (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods])
    fanCommon := link_placed multiConstructMods_nodup
      (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods])
    ds9 := {
      det := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      sample := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      dll := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      vsets := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      idxSet := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      cc := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
      randLeaf := link_placed multiConstructMods_nodup
        (by simp [multiConstructMods, multiConstructCoreMods, multiConstructAllMods, ds9CoreMods])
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
      notHash := fun nm hmem => multiConstructCore_not_rdict nm (by
        rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
        exact Or.inr hmem)
    }
    notHashMC := fun nm hmem => multiConstructCore_not_rdict nm (by
      rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons,
        List.map_append, List.mem_append]
      exact Or.inl (Or.inl (by simpa [Module.names] using hmem)))
    notHashS7 := fun nm hmem => multiConstructCore_not_rdict nm (by
      rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons, linkProcs_nil,
        List.append_nil, List.map_append, List.mem_append]
      exact Or.inl (Or.inr (by simpa [Module.names] using hmem)))
    notHashFanMultiU := fun nm hmem => multiConstructCore_not_rdict nm (by
      rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons, linkProcs_nil,
        List.append_nil, List.map_append, List.mem_append]
      exact Or.inr (Or.inl (by simpa [Module.names] using hmem)))
    notHashFanMultiCommon := fun nm hmem => multiConstructCore_not_rdict nm (by
      rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons, linkProcs_nil,
        List.append_nil, List.map_append, List.mem_append]
      exact Or.inr (Or.inr (Or.inl (by simpa [Module.names] using hmem))))
    notHashFanCommon := fun nm hmem => multiConstructCore_not_rdict nm (by
      rw [multiConstructCoreMods, linkNames, linkProcs_append, List.map_append, List.mem_append]
      left; simp only [multiConstructAllMods, linkProcs_append, linkProcs_cons, linkProcs_nil,
        List.append_nil, List.map_append, List.mem_append]
      exact Or.inr (Or.inr (Or.inr (by simpa [Module.names] using hmem))))
  }

/-- Concrete non-vacuous discharge of multigraph `Extend-To`'s `MultiConstructUFansProgMeets`
hypothesis on the standalone natively non-recursive program `multiConstructProg`. -/
theorem multiConstructProg_extend_specs {w : ℕ} (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2) :
    MultiConstructExtendSpecs w multiConstructProg multiConstructIdx isPriv memSize kMin :=
  multiConstruct_placed_extend_specs multiConstructProg_placed isPriv memSize kMin

end Vizing.MultiConstructProg
