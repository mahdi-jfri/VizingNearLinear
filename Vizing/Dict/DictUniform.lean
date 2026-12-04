module

public import Vizing.Dict.ProgDriver
import Mathlib.Tactic

/-!
# Uniform `w`-independent cost constants for `dictProgram` (`DictUniform`)

Instantiates every procedure in `dictProgram` using the explicit `*_meets` bounds so that all
constants (`K_dictCreate`, `K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`,
`K_dictInsertNewFast`, `C_dictOp`, `C_dictTotal`) are fixed natural numbers completely independent
of the word size `w`, capacity `k`, and operation sequence `ops`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-- Weaken the cost bound of a `Meets` specification pointwise. -/
theorem meets_weaken_cost {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {c₁ c₂ : α → List ℕ → ℕ} (h : Meets w p f (S.withCost c₁))
    (hle : ∀ x a, c₁ x a ≤ c₂ x a) : Meets w p f (S.withCost c₂) :=
  h.conseq
    (fun x a => by
      dsimp only [Spec.withCost]
      have hcr : ($(c₂ x a : ℤ) : Assn) ≤ $(c₁ x a : ℤ) * Assn.gc := by
        rw [show (c₂ x a : ℤ) = (c₁ x a : ℤ) + ((c₂ x a : ℤ) - c₁ x a) by ring, Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by have := hle x a; omega))
      calc S.pre x a * $(c₂ x a : ℤ)
          ≤ S.pre x a * ($(c₁ x a : ℤ) * Assn.gc) := Assn.mul_le_mul_of_le le_rfl hcr
        _ = (S.pre x a * $(c₁ x a : ℤ)) * Assn.gc := by ac_rfl)
    (fun _ _ _ => Assn.le_mul_gc _)

/-! ### Fixed `w`-independent cost constants for `dictProgram` -/

def uK_copy : ℕ := 20
def uK_fill : ℕ := 20
def uK_add : ℕ := 60
def uK_sub : ℕ := 60
def uK_cmp : ℕ := 40
def uK_isZ : ℕ := 30
def uK_eq : ℕ := 30
def uK_shr : ℕ := 65
def uK_shl1 : ℕ := 50
def uK_mul : ℕ := 60
def uK_div : ℕ := uK_isZ + uK_shl1 + uK_sub + uK_copy + 120
def uK_rl : ℕ := 30
def uK_rb : ℕ := uK_rl + 40
def uK_is1 : ℕ := 40
def uK_modW : ℕ := 50
def uK_reb : ℕ := 130
def uK_mu : ℕ := 9 * uK_fill + 4 * uK_copy + 16 * uK_div + 120
def uK_w2l : ℕ := 30
def uK_csub : ℕ := uK_cmp + uK_sub + uK_copy + 40
def uK_brem0 : ℕ := 8 * uK_fill + 10 * uK_mul + 4 * uK_sub + 150
def uK_bred : ℕ := uK_brem0 + 4 * uK_fill + 4 * uK_copy + 8 * uK_csub + 200
def uK_mmul : ℕ := 4 * uK_fill + 4 * uK_mul + uK_bred + 80
def uK_horn : ℕ := 8 * uK_fill + 4 * uK_copy + 4 * uK_mul + 4 * uK_add + uK_bred + 120
def uK_emsp : ℕ := 8 * uK_fill + 8 * uK_mul + 4 * uK_add + 4 * uK_shr + 120
def uK_poly : ℕ := uK_fill + uK_horn + 60
def uK_mpow : ℕ := uK_fill + 6 * uK_copy + 4 * uK_mmul + 120
def uK_dec : ℕ := uK_copy + uK_shr + 60
def uK_mrc : ℕ := 4 * uK_copy + 3 * uK_eq + uK_is1 + uK_mpow + 2 * uK_mmul + 160
def uK_mrt : ℕ := uK_isZ + uK_cmp + uK_mrc + 60
def uK_pscan : ℕ := 60
def uK_qlook : ℕ := 1800
def uK_qins : ℕ := 1400
def uK_qdel : ℕ := 1200
def uK_ekz : ℕ := 50 * uK_w2l + 580 * uK_emsp + 25 * uK_reb + 25 * uK_copy + 200
def uK_lmods : ℕ := 60
def uK_epb : ℕ := uK_poly + uK_lmods + 40
def uK_esec : ℕ := 2 * uK_copy + uK_horn + 2 * uK_modW + 60
def uK_pick : ℕ := 6 * uK_rb + 2 * uK_bred + 80
def uK_tpc : ℕ := 2 * uK_mu + uK_dec + uK_rb + uK_mrt + 120
def uK_tryp : ℕ := 51 * uK_copy + 14000 * uK_tpc + 80
def uK_findp : ℕ := 25 * uK_rb + uK_tryp + 260
def uK_spc1 : ℕ := uK_rb + uK_cmp + uK_copy + 80
def uK_spc : ℕ := uK_spc1 + 60
def uK_initm : ℕ := 240
def uK_secl : ℕ := uK_esec + 120
def uK_bgidle : ℕ := 160
def uK_bgalloc : ℕ := 180
def uK_bgcopy : ℕ := uK_bgalloc + 120
def uK_eps : ℕ := uK_ekz + 577 * uK_esec + 140
def uK_eqb : ℕ := uK_ekz + 12117 * uK_epb + 140
def uK_bgpick : ℕ := 577 * uK_pick + 120
def uK_bgie : ℕ := uK_eps + 120
def uK_bginst : ℕ := 100 * uK_copy + 220
def uK_bgins : ℕ := uK_bgie + uK_bginst + 80
def uK_bgclr : ℕ := uK_eps + 120
def uK_bgqdel : ℕ := uK_eqb + uK_qdel + 100
def uK_bgoclr : ℕ := uK_eps + 120
def uK_bgfin : ℕ := 120
def uK_bgcom : ℕ := uK_bgqdel + uK_bgoclr + uK_bgfin + 90
def uK_ekb : ℕ := uK_ekz + 52000 * uK_epb + 200
def uK_bgstep : ℕ := uK_bgidle + uK_bgcopy + uK_bgpick + uK_bgins + uK_bgclr + uK_bgcom + 260
def uK_da12 : ℕ := 100 * uK_rb + 100
def uK_crbig : ℕ := uK_initm + uK_da12 + 8500000000 * uK_findp + 200000 * uK_spc + 500
def uK_ff0 : ℕ := uK_ekz + 52000 * uK_epb + 577 * uK_secl + uK_qlook + 220

/-- Uniform `w`-independent creation constant (`dictCreate` takes `≤ K_dictCreate * (k + 1)`). -/
def K_dictCreate : ℕ := uK_crbig + 80
/-- Uniform `w`-independent clear constant (`dictClear` takes `≤ K_dictClear * (k + 1)`). -/
def K_dictClear : ℕ := 701 * uK_fill + 40
/-- Uniform `w`-independent fallback pool-scan constant. -/
def K_dictPoolScan : ℕ := uK_pscan + 100
/-- Uniform `w`-independent fast lookup/find constant. -/
def K_dictFindFast : ℕ := uK_ff0 + 100
/-- Uniform `w`-independent fast new-insertion constant. -/
def K_dictInsertNewFast : ℕ := uK_ekb + uK_qins + 512 * (uK_bgstep + 60) + 280

/-- Uniform `w`-independent `O(1)` per-operation worst-case time constant on good tapes
(covers both small `k < K0` flat-array mode and large `k ≥ K0` fast mode). -/
def C_dictOp : ℕ := max (K_dictPoolScan * K0 + 160) (K_dictFindFast + K_dictInsertNewFast + 160)

/-- Uniform `w`-independent `O(k)` total batch time constant for `dictRunOps` on good tapes. -/
def C_dictTotal : ℕ := K_dictCreate + K_dictClear + C_dictOp + 300

private theorem dictModules_placed' {m : Module String} (hm : m ∈ dictModules) :
    m.Placed dictProgram dictIdx :=
  link_placed dictModules_nodup hm

/-- Stage 1: uniform specs for low-level arithmetic, hashing, prime-finding, and table helpers. -/
private structure UniformBaseSpecs (w : ℕ) where
  hCopy : Meets w dictProgram (dictIdx "copy") ((copySpec w).withCost fun x _ => uK_copy * (x.1.length + 1))
  hFill : Meets w dictProgram (dictIdx "fill") ((fillSpec w).withCost fun x _ => uK_fill * (x.1.length + 1))
  hRB : Meets w dictProgram (dictIdx "randBits") ((randBitsSpec w).withCost fun x _ => uK_rb * (x.2.2.length + 1))
  hClr : Meets w dictProgram (dictIdx "dictClear") ((dictClearSpec w).withCost fun x _ => K_dictClear * (x.1 + 1))
  hPScan : Meets w dictProgram (dictIdx "poolScan") ((poolScanSpec w).withCost fun x _ => uK_pscan * (x.2.1 + 1))
  hQLook : Meets w dictProgram (dictIdx "qTabLookup") ((qTabLookupSpec w).withCost fun _ _ => uK_qlook)
  hQIns : Meets w dictProgram (dictIdx "qTabInsert") ((qTabInsertSpec w).withCost fun _ _ => uK_qins)
  hQDel : Meets w dictProgram (dictIdx "qTabDelete") ((qTabDeleteSpec w).withCost fun _ _ => uK_qdel)
  hEKZ : Meets w dictProgram (dictIdx "evalKeyZ") ((evalKeyZSpec w).withCost fun _ _ => uK_ekz)
  hEPB : Meets w dictProgram (dictIdx "evalPolyBucket") ((evalPolyBucketSpec w).withCost fun x _ =>
    uK_epb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))
  hESec : Meets w dictProgram (dictIdx "evalSecSlot") ((evalSecSlotSpec w).withCost fun x _ =>
    uK_esec * (x.2.2.2.2.2.1.length ^ 2 + 1))
  hPick : Meets w dictProgram (dictIdx "pickSecParams") ((pickSecParamsSpec w).withCost fun x _ =>
    uK_pick * (x.2.2.2.2.1.length ^ 2 + 1))
  hFindP : Meets w dictProgram (dictIdx "findPrime") ((findPrimeSpec w).withCost fun x _ =>
    uK_findp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1))))
  hSPC : Meets w dictProgram (dictIdx "samplePolyCoeffs") ((samplePolyCoeffsSpec w).withCost fun x _ =>
    uK_spc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))))

private theorem uniformBaseSpecs {w : ℕ} (hw : 2 < 2 ^ w) : Nonempty (UniformBaseSpecs w) := by
  have pArr : arrayMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pLim : limbsMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pBits : limbsBitsMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pMul : limbsMulMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pDiv : dictLimbsDivMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pRand : dictRandMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pUtil : dictUtilMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pArith : dictArithMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pHash : dictHashMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pPrime : dictPrimeMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pMR : dictMRMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pTab : dictTableMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pReh : dictRehashMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pCr : dictCreateMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have hCopy := meets_weaken_cost
    (copy_meets (w := w) (pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod])))
    (c₂ := fun x _ => uK_copy * (x.1.length + 1)) (fun x _ => by unfold uK_copy; omega)
  have hFill := meets_weaken_cost
    (fill_meets (w := w) (pArr.get (n := "fill") (b := fun _ => fill) (by simp [arrayMod])))
    (c₂ := fun x _ => uK_fill * (x.1.length + 1)) (fun x _ => by unfold uK_fill; omega)
  have hAdd := meets_weaken_cost
    (limbsAdd_meets (w := w) (pLim.get (n := "limbsAdd") (b := fun _ => limbsAdd) (by simp [limbsMod])))
    (c₂ := fun x _ => uK_add * (x.2.1.length + 1)) (fun x _ => by unfold uK_add; omega)
  have hSub := meets_weaken_cost
    (limbsSub_meets (w := w) (pLim.get (n := "limbsSub") (b := fun _ => limbsSub) (by simp [limbsMod])))
    (c₂ := fun x _ => uK_sub * (x.2.1.length + 1)) (fun x _ => by unfold uK_sub; omega)
  have hCmp := meets_weaken_cost
    (limbsCmp_meets hw (pLim.get (n := "limbsCmp") (b := fun _ => limbsCmp) (by simp [limbsMod])))
    (c₂ := fun x _ => uK_cmp * (x.2.1.length + 1)) (fun x _ => by unfold uK_cmp; omega)
  have hIsZ := meets_weaken_cost
    (limbsIsZero_meets (w := w) (pBits.get (n := "limbsIsZero") (b := fun _ => limbsIsZero) (by simp [limbsBitsMod])))
    (c₂ := fun x _ => uK_isZ * (x.2.length + 1)) (fun x _ => by unfold uK_isZ; omega)
  have hEq := meets_weaken_cost
    (limbsEq_meets (w := w) (pBits.get (n := "limbsEq") (b := fun _ => limbsEq) (by simp [limbsBitsMod])))
    (c₂ := fun x _ => uK_eq * (x.2.1.length + 1)) (fun x _ => by unfold uK_eq; omega)
  have hShr := meets_weaken_cost
    (limbsShr_meets (w := w) (pBits.get (n := "limbsShr") (b := fun _ => limbsShr) (by simp [limbsBitsMod])))
    (c₂ := fun x _ => uK_shr * (x.2.1.length + 1)) (fun x _ => by unfold uK_shr; omega)
  have hMul := meets_weaken_cost
    (limbsMul_meets (w := w) (pMul.get (n := "limbsMul") (b := fun _ => limbsMul) (by simp [limbsMulMod])))
    (c₂ := fun x _ => uK_mul * ((x.2.1.length + 1) * x.2.2.length + 1)) (fun x _ => by
      unfold limbsMulCost uK_mul; nlinarith)
  have hShl1 := meets_weaken_cost
    (limbsShl1_meets (w := w) (pDiv.get (n := "limbsShl1") (b := fun _ => limbsShl1) (by simp [dictLimbsDivMod])))
    (c₂ := fun x _ => uK_shl1 * (x.2.1.length + 1)) (fun x _ => by unfold uK_shl1; omega)
  have hDiv := meets_weaken_cost
    (limbsDivMod_meets
      (pDiv.get (n := "limbsDivMod") (b := fun idx => limbsDivMod (idx "limbsIsZero")
        (idx "limbsShl1") (idx "limbsSub") (idx "copy")) (by simp [dictLimbsDivMod]))
      hIsZ hShl1 hSub hCopy)
    (c₂ := fun x _ => uK_div * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))
    (fun x _ => by
      unfold limbsDivModCost uK_div
      generalize x.2.1.length = k; generalize x.1 = b
      have hA : b * k ≤ b * k * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hrew : b * k * ((uK_shl1 + uK_sub + uK_copy) * (k + 1) + 80) =
          (uK_shl1 + uK_sub + uK_copy) * (b * k * (k + 1)) + 80 * (b * k) := by ring
      rw [hrew]; generalize b * k * (k + 1) = A at *; generalize b * k = B at *; nlinarith)
  have hRL := meets_weaken_cost
    (randLimbs_meets (w := w) (pRand.get (n := "randLimbs") (b := fun _ => randLimbs) (by simp [dictRandMod])))
    (c₂ := fun x _ => uK_rl * (x.2.length + 1)) (fun x _ => by unfold uK_rl; omega)
  have hRB : Meets w dictProgram (dictIdx "randBits")
      ((randBitsSpec w).withCost fun x _ => uK_rb * (x.2.2.length + 1)) :=
    randBits_meets
      (pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])) hRL
  have hIs1 := meets_weaken_cost
    (limbsIsOne_meets (w := w) (pUtil.get (n := "limbsIsOne") (b := fun _ => limbsIsOne) (by simp [dictUtilMod])))
    (c₂ := fun x _ => uK_is1 * (x.2.length + 1)) (fun x _ => by unfold uK_is1; omega)
  have hModW := meets_weaken_cost
    (limbsModWord_meets (w := w) (pUtil.get (n := "limbsModWord") (b := fun _ => limbsModWord) (by simp [dictUtilMod])))
    (c₂ := fun x _ => uK_modW * (x.2.2.length + 1)) (fun x _ => by unfold uK_modW; omega)
  have hReb := meets_weaken_cost
    (rebaseLimbs_meets (w := w) (pUtil.get (n := "rebaseLimbs") (b := fun _ => rebaseLimbs) (by simp [dictUtilMod])))
    (c₂ := fun x _ => uK_reb * (x.2.2.2.length + 1)) (fun x _ => by unfold uK_reb; omega)
  have hMu : Meets w dictProgram (dictIdx "computeBarrettMu")
      ((computeBarrettMuSpec w).withCost fun x _ =>
        uK_mu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)) :=
    computeBarrettMu_meets
      (pUtil.get (n := "computeBarrettMu") (b := fun idx => computeBarrettMu (idx "fill")
        (idx "copy") (idx "limbsDivMod")) (by simp [dictUtilMod])) hFill hCopy hDiv
  have hW2L := meets_weaken_cost
    (wordToLimbs_meets (w := w) (pArith.get (n := "wordToLimbs") (b := fun _ => wordToLimbs) (by simp [dictArithMod])))
    (c₂ := fun x _ => uK_w2l * (x.2.2.length + 1)) (fun x _ => by unfold uK_w2l; omega)
  have hCSub : Meets w dictProgram (dictIdx "limbsCondSub")
      ((limbsCondSubSpec w).withCost fun x _ => uK_csub * (x.2.1.length + 1)) :=
    limbsCondSub_meets
      (pArith.get (n := "limbsCondSub") (b := fun idx => limbsCondSub (idx "limbsCmp")
        (idx "limbsSub") (idx "copy")) (by simp [dictArithMod])) hCmp hSub hCopy
  have hBRem0 : Meets w dictProgram (dictIdx "barrettRem0")
      ((barrettRem0Spec w).withCost fun x _ => uK_brem0 * (x.2.2.1.length ^ 2 + 1)) :=
    barrettRem0_meets
      (pArith.get (n := "barrettRem0") (b := fun idx => barrettRem0 (idx "fill")
        (idx "limbsMul") (idx "limbsSub")) (by simp [dictArithMod])) hFill hMul hSub
  have hBRed : Meets w dictProgram (dictIdx "barrettReduce")
      ((barrettReduceSpec w).withCost fun x _ => uK_bred * (x.2.2.1.length ^ 2 + 1)) :=
    barrettReduce_meets
      (pArith.get (n := "barrettReduce") (b := fun idx => barrettReduce (idx "barrettRem0")
        (idx "fill") (idx "copy") (idx "limbsCondSub")) (by simp [dictArithMod]))
      hBRem0 hFill hCopy hCSub
  have hMulMod : Meets w dictProgram (dictIdx "mulModBarrett")
      ((mulModBarrettSpec w).withCost fun x _ => uK_mmul * (x.2.2.2.1.length ^ 2 + 1)) :=
    mulModBarrett_meets
      (pHash.get (n := "mulModBarrett") (b := fun idx => mulModBarrett (idx "fill")
        (idx "limbsMul") (idx "barrettReduce")) (by simp [dictHashMod])) hFill hMul hBRed
  have hHorn : Meets w dictProgram (dictIdx "hornerStepClean")
      ((hornerStepSpec w).withCost fun x _ => uK_horn * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    hornerStepClean_meets
      (pHash.get (n := "hornerStepClean") (b := fun idx => hornerStepClean (idx "fill")
        (idx "copy") (idx "limbsMul") (idx "limbsAdd") (idx "barrettReduce")) (by simp [dictHashMod]))
      hFill hCopy hMul hAdd hBRed
  have hEMSP : Meets w dictProgram (dictIdx "evalMulShiftPair")
      ((evalMulShiftPairSpec w).withCost fun x _ => uK_emsp * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    evalMulShiftPair_meets
      (pHash.get (n := "evalMulShiftPair") (b := fun idx => evalMulShiftPair (idx "fill")
        (idx "limbsMul") (idx "limbsAdd") (idx "limbsShr")) (by simp [dictHashMod]))
      hFill hMul hAdd hShr
  have hPoly : Meets w dictProgram (dictIdx "polyEvalMod")
      ((polyEvalModSpec w).withCost fun x _ =>
        uK_poly * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
    polyEvalMod_meets
      (pPrime.get (n := "polyEvalMod") (b := fun idx => polyEvalMod (idx "fill")
        (idx "hornerStepClean")) (by simp [dictPrimeMod])) hFill hHorn
  have hModPow : Meets w dictProgram (dictIdx "modPowBarrett")
      ((modPowBarrettSpec w).withCost fun x _ =>
        uK_mpow * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
    modPowBarrett_meets
      (pPrime.get (n := "modPowBarrett") (b := fun idx => modPowBarrett (idx "fill")
        (idx "copy") (idx "mulModBarrett")) (by simp [dictPrimeMod])) hFill hCopy hMulMod
  have hDecomp : Meets w dictProgram (dictIdx "limbsDecompMR")
      ((limbsDecompMRSpec w).withCost fun x _ =>
        uK_dec * (x.1 * x.2.1.length + x.2.1.length + 1)) :=
    limbsDecompMR_meets
      (pMR.get (n := "limbsDecompMR") (b := fun idx => limbsDecompMR (idx "copy")
        (idx "limbsShr")) (by simp [dictMRMod])) hCopy hShr
  have hMRCore : Meets w dictProgram (dictIdx "mrWitnessCore")
      ((mrWitnessCoreSpec w).withCost fun x _ =>
        uK_mrc * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
    mrWitnessCore_meets
      (pMR.get (n := "mrWitnessCore") (b := fun idx => mrWitnessCore (idx "copy") (idx "limbsEq")
        (idx "limbsIsOne") (idx "modPowBarrett") (idx "mulModBarrett")) (by simp [dictMRMod]))
      hCopy hEq hIs1 hModPow hMulMod
  have hMRTest : Meets w dictProgram (dictIdx "mrWitnessTest")
      ((mrWitnessTestSpec w).withCost fun x _ =>
        uK_mrt * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
    mrWitnessTest_meets
      (pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
        (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod]))
      hIsZ hCmp hMRCore
  have hClr : Meets w dictProgram (dictIdx "dictClear")
      ((dictClearSpec w).withCost fun x _ => K_dictClear * (x.1 + 1)) :=
    dictClear_meets
      (pTab.get (n := "dictClear") (b := fun idx => dictClear (idx "fill")) (by simp [dictTableMod])) hFill
  have hPScan := meets_weaken_cost
    (poolScan_meets (w := w) (pTab.get (n := "poolScan") (b := fun _ => poolScan) (by simp [dictTableMod])))
    (c₂ := fun x _ => uK_pscan * (x.2.1 + 1)) (fun x _ => by unfold uK_pscan; omega)
  have hQLook := meets_weaken_cost
    (qTabLookup_meets (w := w) (pTab.get (n := "qTabLookup") (b := fun _ => qTabLookup) (by simp [dictTableMod])))
    (c₂ := fun _ _ => uK_qlook) (fun _ _ => by unfold uK_qlook; omega)
  have hQIns := meets_weaken_cost
    (qTabInsert_meets (w := w) (pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod])))
    (c₂ := fun _ _ => uK_qins) (fun _ _ => by unfold uK_qins; omega)
  have hQDel := meets_weaken_cost
    (qTabDelete_meets (w := w) (pTab.get (n := "qTabDelete") (b := fun _ => qTabDelete) (by simp [dictTableMod])))
    (c₂ := fun _ _ => uK_qdel) (fun _ _ => by unfold uK_qdel; omega)
  have hEKZ : Meets w dictProgram (dictIdx "evalKeyZ") ((evalKeyZSpec w).withCost fun _ _ => uK_ekz) :=
    evalKeyZ_meets
      (pReh.get (n := "evalKeyZ") (b := fun idx => evalKeyZ (idx "wordToLimbs")
        (idx "evalMulShiftPair") (idx "rebaseLimbs") (idx "copy")) (by simp [dictRehashMod]))
      hW2L hEMSP hReb hCopy
  have hLModS := meets_weaken_cost
    (limbsModS_meets (w := w) (pReh.get (n := "limbsModS") (b := fun _ => limbsModS) (by simp [dictRehashMod])))
    (c₂ := fun _ _ => uK_lmods) (fun _ _ => by unfold uK_lmods; omega)
  have hEPB := meets_weaken_cost
    (evalPolyBucket_meets
      (pReh.get (n := "evalPolyBucket") (b := fun idx => evalPolyBucket (idx "polyEvalMod")
        (idx "limbsModS")) (by simp [dictRehashMod])) hPoly hLModS)
    (c₂ := fun x _ => uK_epb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))
    (fun x _ => by unfold uK_epb; nlinarith)
  have hESec : Meets w dictProgram (dictIdx "evalSecSlot")
      ((evalSecSlotSpec w).withCost fun x _ => uK_esec * (x.2.2.2.2.2.1.length ^ 2 + 1)) :=
    evalSecSlot_meets
      (pReh.get (n := "evalSecSlot") (b := fun idx => evalSecSlot (idx "copy")
        (idx "hornerStepClean") (idx "limbsModWord")) (by simp [dictRehashMod]))
      hCopy hHorn hModW
  have hPick : Meets w dictProgram (dictIdx "pickSecParams")
      ((pickSecParamsSpec w).withCost fun x _ => uK_pick * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    pickSecParams_meets
      (pReh.get (n := "pickSecParams") (b := fun idx => pickSecParams (idx "randBits")
        (idx "barrettReduce")) (by simp [dictRehashMod])) hRB hBRed
  have hTPC : Meets w dictProgram (dictIdx "testPrimeCand")
      ((testPrimeCandSpec w).withCost fun x _ =>
        uK_tpc * ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))) :=
    testPrimeCand_meets
      (pCr.get (n := "testPrimeCand") (b := fun idx => testPrimeCand (idx "computeBarrettMu")
        (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) (by simp [dictCreateMod]))
      hMu hDecomp hRB hMRTest
  have hTryP : Meets w dictProgram (dictIdx "tryPrimeCand")
      ((tryPrimeCandSpec w).withCost fun x _ => uK_tryp * ((x.2.2.1 + 1) * (x.1 + 1))) :=
    tryPrimeCand_meets
      (pCr.get (n := "tryPrimeCand") (b := fun idx => tryPrimeCand (idx "copy")
        (idx "testPrimeCand")) (by simp [dictCreateMod])) hCopy hTPC
  have hFindP : Meets w dictProgram (dictIdx "findPrime")
      ((findPrimeSpec w).withCost fun x _ => uK_findp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))) :=
    findPrime_meets
      (pCr.get (n := "findPrime") (b := fun idx => findPrime (idx "randBits")
        (idx "tryPrimeCand")) (by simp [dictCreateMod])) hRB hTryP
  have hSPC1 : Meets w dictProgram (dictIdx "samplePolyCoeff")
      ((samplePolyCoeffSpec w).withCost fun x _ => uK_spc1 * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))) :=
    samplePolyCoeff_meets
      (pCr.get (n := "samplePolyCoeff") (b := fun idx => samplePolyCoeff (idx "randBits")
        (idx "limbsCmp") (idx "copy")) (by simp [dictCreateMod])) hRB hCmp hCopy
  have hSPC : Meets w dictProgram (dictIdx "samplePolyCoeffs")
      ((samplePolyCoeffsSpec w).withCost fun x _ =>
        uK_spc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))) :=
    samplePolyCoeffs_meets
      (pCr.get (n := "samplePolyCoeffs") (b := fun idx => samplePolyCoeffs
        (idx "samplePolyCoeff")) (by simp [dictCreateMod])) hSPC1
  exact ⟨⟨hCopy, hFill, hRB, hClr, hPScan, hQLook, hQIns, hQDel,
    hEKZ, hEPB, hESec, hPick, hFindP, hSPC⟩⟩

/-- Uniform `w`-independent `DictProgramSpecs w` whose constants are the fixed natural numbers
`K_dictCreate`, `K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`, `K_dictInsertNewFast`. -/
theorem dictProgram_specs_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    ∃ S : DictProgramSpecs w,
      S.K_cr = K_dictCreate ∧ S.K_clr = K_dictClear ∧ S.K_ps = K_dictPoolScan ∧
      S.K_ff = K_dictFindFast ∧ S.K_inf = K_dictInsertNewFast := by
  obtain ⟨B⟩ := uniformBaseSpecs hw
  have pBg1 : dictBg1Mod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pBg2 : dictBg2Mod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pBgS : dictBgStepMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pOps1 : dictOps1Mod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pDrv : dictDriverMod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  -- Bg1
  have hInitM : Meets w dictProgram (dictIdx "initMathParams")
      ((initMathParamsSpec w).withCost fun x _ => uK_initm * (x.1 + 1)) :=
    initMathParams_meets (w := w)
      (pBg1.get (n := "initMathParams") (b := fun _ => initMathParams) (by simp [dictBg1Mod]))
  have hSecL : Meets w dictProgram (dictIdx "secLookup")
      ((secLookupSpec w).withCost fun x _ => uK_secl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)) :=
    secLookup_meets
      (pBg1.get (n := "secLookup") (b := fun idx => secLookup (idx "evalSecSlot")) (by simp [dictBg1Mod]))
      B.hESec
  have hBgIdle : Meets w dictProgram (dictIdx "bgStepIdle") ((bgStepIdleSpec w).withCost fun _ _ => uK_bgidle) :=
    bgStepIdle_meets (w := w) (pBg1.get (n := "bgStepIdle") (b := fun _ => bgStepIdle) (by simp [dictBg1Mod]))
  have hBgAlloc : Meets w dictProgram (dictIdx "bgCopyAlloc") ((bgCopyAllocSpec w).withCost fun _ _ => uK_bgalloc) :=
    bgCopyAlloc_meets (w := w) (pBg1.get (n := "bgCopyAlloc") (b := fun _ => bgCopyAlloc) (by simp [dictBg1Mod]))
  have hBgCopy : Meets w dictProgram (dictIdx "bgStepCopy") ((bgStepCopySpec w).withCost fun _ _ => uK_bgcopy) :=
    bgStepCopy_meets
      (pBg1.get (n := "bgStepCopy") (b := fun idx => bgStepCopy (idx "bgCopyAlloc")) (by simp [dictBg1Mod]))
      hBgAlloc
  -- Bg2
  have hEPS : Meets w dictProgram (dictIdx "evalPoolEntrySecSlot")
      ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => uK_eps) :=
    evalPoolEntrySecSlot_meets
      (pBg2.get (n := "evalPoolEntrySecSlot") (b := fun idx => evalPoolEntrySecSlot
        (idx "evalKeyZ") (idx "evalSecSlot")) (by simp [dictBg2Mod])) B.hEKZ B.hESec
  have hEQB : Meets w dictProgram (dictIdx "evalPoolEntryQBucket")
      ((evalPoolEntryQBucketSpec w).withCost fun _ _ => uK_eqb) :=
    evalPoolEntryQBucket_meets
      (pBg2.get (n := "evalPoolEntryQBucket") (b := fun idx => evalPoolEntryQBucket
        (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBg2Mod])) B.hEKZ B.hEPB
  have hBgPick : Meets w dictProgram (dictIdx "bgStepPick") ((bgStepPickSpec w).withCost fun _ _ => uK_bgpick) :=
    bgStepPick_meets
      (pBg2.get (n := "bgStepPick") (b := fun idx => bgStepPick (idx "pickSecParams")) (by simp [dictBg2Mod]))
      B.hPick
  have hBgIE : Meets w dictProgram (dictIdx "bgStepInsertElem")
      ((bgStepInsertElemSpec w).withCost fun _ _ => uK_bgie) :=
    bgStepInsertElem_meets
      (pBg2.get (n := "bgStepInsertElem") (b := fun idx => bgStepInsertElem
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgInst : Meets w dictProgram (dictIdx "bgInstallBucket")
      ((bgInstallBucketSpec w).withCost fun _ _ => uK_bginst) :=
    bgInstallBucket_meets
      (pBg2.get (n := "bgInstallBucket") (b := fun idx => bgInstallBucket (idx "copy")) (by simp [dictBg2Mod]))
      B.hCopy
  have hBgIns : Meets w dictProgram (dictIdx "bgStepInsert") ((bgStepInsertSpec w).withCost fun _ _ => uK_bgins) :=
    bgStepInsert_meets
      (pBg2.get (n := "bgStepInsert") (b := fun idx => bgStepInsert
        (idx "bgStepInsertElem") (idx "bgInstallBucket")) (by simp [dictBg2Mod])) hBgIE hBgInst
  have hBgClr : Meets w dictProgram (dictIdx "bgStepClear") ((bgStepClearSpec w).withCost fun _ _ => uK_bgclr) :=
    bgStepClear_meets
      (pBg2.get (n := "bgStepClear") (b := fun idx => bgStepClear
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgQDel : Meets w dictProgram (dictIdx "bgCommitQDel") ((bgCommitQDelSpec w).withCost fun _ _ => uK_bgqdel) :=
    bgCommitQDel_meets
      (pBg2.get (n := "bgCommitQDel") (b := fun idx => bgCommitQDel
        (idx "evalPoolEntryQBucket") (idx "qTabDelete")) (by simp [dictBg2Mod])) hEQB B.hQDel
  have hBgOClr : Meets w dictProgram (dictIdx "bgCommitOldClr")
      ((bgCommitOldClrSpec w).withCost fun _ _ => uK_bgoclr) :=
    bgCommitOldClr_meets
      (pBg2.get (n := "bgCommitOldClr") (b := fun idx => bgCommitOldClr
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgFin : Meets w dictProgram (dictIdx "bgCommitFinish")
      ((bgCommitFinishSpec w).withCost fun _ _ => uK_bgfin) :=
    bgCommitFinish_meets (w := w)
      (pBg2.get (n := "bgCommitFinish") (b := fun _ => bgCommitFinish) (by simp [dictBg2Mod]))
  have hBgCom : Meets w dictProgram (dictIdx "bgStepCommit") ((bgStepCommitSpec w).withCost fun _ _ => uK_bgcom) :=
    bgStepCommit_meets
      (pBg2.get (n := "bgStepCommit") (b := fun idx => bgStepCommit
        (idx "bgCommitQDel") (idx "bgCommitOldClr") (idx "bgCommitFinish")) (by simp [dictBg2Mod]))
      hBgQDel hBgOClr hBgFin
  -- BgStep
  have hEKB : Meets w dictProgram (dictIdx "evalKeyBuckets") ((evalKeyBucketsSpec w).withCost fun _ _ => uK_ekb) :=
    evalKeyBuckets_meets
      (pBgS.get (n := "evalKeyBuckets") (b := fun idx => evalKeyBuckets
        (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBgStepMod])) B.hEKZ B.hEPB
  have hBgStep : Meets w dictProgram (dictIdx "bgStep") ((bgStepSpec w).withCost fun _ _ => uK_bgstep) :=
    bgStep_meets
      (pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
        (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
        (by simp [dictBgStepMod])) hBgIdle hBgCopy hBgPick hBgIns hBgClr hBgCom
  -- Ops1
  have hDA12 : Meets w dictProgram (dictIdx "dictDrawA1A2") ((dictDrawA1A2Spec w).withCost fun _ _ => uK_da12) :=
    dictDrawA1A2_meets
      (pOps1.get (n := "dictDrawA1A2") (b := fun idx => dictDrawA1A2 (idx "randBits")) (by simp [dictOps1Mod]))
      B.hRB
  have hCrBig : Meets w dictProgram (dictIdx "dictCreateBig")
      ((dictCreateBigSpec w).withCost fun x _ => uK_crbig * (x.1 + 1)) :=
    dictCreateBig_meets
      (pOps1.get (n := "dictCreateBig") (b := fun idx => dictCreateBig (idx "initMathParams")
        (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) (by simp [dictOps1Mod]))
      hInitM hDA12 B.hFindP B.hSPC
  have hCr : Meets w dictProgram (dictIdx "dictCreate")
      ((dictCreateSpec w).withCost fun x _ => K_dictCreate * (x.1 + 1)) :=
    dictCreate_meets
      (pOps1.get (n := "dictCreate") (b := fun idx => dictCreate (idx "dictCreateBig")) (by simp [dictOps1Mod]))
      hCrBig
  have hFF : Meets w dictProgram (dictIdx "dictFindFast") ((dictFindFastSpec w).withCost fun _ _ => uK_ff0) :=
    dictFindFast_meets
      (pOps1.get (n := "dictFindFast") (b := fun idx => dictFindFast (idx "evalKeyZ")
        (idx "evalPolyBucket") (idx "secLookup") (idx "qTabLookup")) (by simp [dictOps1Mod]))
      B.hEKZ B.hEPB hSecL B.hQLook
  -- Driver
  have hInf : Meets w dictProgram (dictIdx "dictInsertNewFast")
      ((dictInsertNewFastSpec w).withCost fun _ _ => K_dictInsertNewFast) :=
    dictInsertNewFast_meets
      (pDrv.get (n := "dictInsertNewFast") (b := fun idx => dictInsertNewFast (idx "evalKeyBuckets")
        (idx "qTabInsert") (idx "bgStep")) (by simp [dictDriverMod])) hEKB B.hQIns hBgStep
  have hFE0 := dictFindEntry_meets
    (pOps1.get (n := "dictFindEntry") (b := fun idx => dictFindEntry (idx "poolScan")
      (idx "dictFindFast")) (by simp [dictOps1Mod])) B.hPScan hFF
  have hFE := meets_weaken_cost hFE0
    (c₂ := fun x _ => if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))
    (fun x _ => by
      split_ifs
      · unfold K_dictFindFast; exact le_rfl
      · unfold K_dictPoolScan; nlinarith)
  have hLk := dictLookup_meets
    (pOps1.get (n := "dictLookup") (b := fun idx => dictLookup (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hDel := dictDelete_meets
    (pOps1.get (n := "dictDelete") (b := fun idx => dictDelete (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hIns := dictInsert_meets
    (pDrv.get (n := "dictInsert") (b := fun idx => dictInsert (idx "dictFindEntry")
      (idx "dictInsertNewFast")) (by simp [dictDriverMod])) hFE hInf
  have hEn := dictEnum_meets (w := w)
    (pDrv.get (n := "dictEnum") (b := fun _ => dictEnum) (by simp [dictDriverMod]))
  exact ⟨⟨K_dictCreate, K_dictClear, K_dictPoolScan, K_dictFindFast, K_dictInsertNewFast,
    hCr, B.hClr, hLk, hDel, hIns, hEn⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Uniform `w`-independent specification for `dictFindEntry` on `dictProgram`. -/
theorem dictFindEntry_meets_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    Meets w dictProgram (dictIdx "dictFindEntry")
      ((dictFindEntrySpec w).withCost fun x _ =>
        if x.2.1.isFast then K_dictFindFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) := by
  obtain ⟨B⟩ := uniformBaseSpecs hw
  have pBg1 : dictBg1Mod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have pOps1 : dictOps1Mod.Placed dictProgram dictIdx := dictModules_placed' (by simp [dictModules])
  have hSecL : Meets w dictProgram (dictIdx "secLookup")
      ((secLookupSpec w).withCost fun x _ => uK_secl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)) :=
    secLookup_meets
      (pBg1.get (n := "secLookup") (b := fun idx => secLookup (idx "evalSecSlot")) (by simp [dictBg1Mod]))
      B.hESec
  have hFF : Meets w dictProgram (dictIdx "dictFindFast") ((dictFindFastSpec w).withCost fun _ _ => uK_ff0) :=
    dictFindFast_meets
      (pOps1.get (n := "dictFindFast") (b := fun idx => dictFindFast (idx "evalKeyZ")
        (idx "evalPolyBucket") (idx "secLookup") (idx "qTabLookup")) (by simp [dictOps1Mod]))
      B.hEKZ B.hEPB hSecL B.hQLook
  have hFE0 := dictFindEntry_meets
    (pOps1.get (n := "dictFindEntry") (b := fun idx => dictFindEntry (idx "poolScan")
      (idx "dictFindFast")) (by simp [dictOps1Mod])) B.hPScan hFF
  exact meets_weaken_cost hFE0
    (c₂ := fun x _ => if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))
    (fun x _ => by
      split_ifs
      · unfold K_dictFindFast; exact le_rfl
      · unfold K_dictPoolScan; nlinarith)

end Vizing.Dict
