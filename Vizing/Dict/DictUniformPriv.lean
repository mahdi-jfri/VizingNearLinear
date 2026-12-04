module

public import Vizing.Dict.DictUniform
import Vizing.Dict.StdPriv
import Mathlib.Tactic

/-!
# Uniform `w`-independent `MeetsPriv` specifications for any program placing `dictModules`

Instantiates every procedure in `dictModules` using the explicit `*_meetsPriv` bounds so that all
cost constants (`K_dictCreate`, `K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`,
`K_dictInsertNewFast`, defined in `Vizing/Dict/DictUniform.lean`) are fixed natural numbers
independent of the word size `w`, the enclosing program `p`, and the linker index map `idx`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing

namespace Vizing.Dict

/-- Stage 1: uniform `MeetsPriv` specs for `WordRAM.Std` and low-level arithmetic/random helpers. -/
private structure UniformStdArithSpecsPriv (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  hCopy : MeetsPriv w p (idx "copy") ((copySpec w).withCost fun x _ => uK_copy * (x.1.length + 1))
  hFill : MeetsPriv w p (idx "fill") ((fillSpec w).withCost fun x _ => uK_fill * (x.1.length + 1))
  hAdd : MeetsPriv w p (idx "limbsAdd") ((limbsAddSpec w).withCost fun x _ => uK_add * (x.2.1.length + 1))
  hSub : MeetsPriv w p (idx "limbsSub") ((limbsSubSpec w).withCost fun x _ => uK_sub * (x.2.1.length + 1))
  hCmp : MeetsPriv w p (idx "limbsCmp") (limbsCmpSpec.withCost fun x _ => uK_cmp * (x.2.1.length + 1))
  hIsZ : MeetsPriv w p (idx "limbsIsZero") ((limbsIsZeroSpec w).withCost fun x _ => uK_isZ * (x.2.length + 1))
  hEq : MeetsPriv w p (idx "limbsEq") ((limbsEqSpec w).withCost fun x _ => uK_eq * (x.2.1.length + 1))
  hShr : MeetsPriv w p (idx "limbsShr") ((limbsShrSpec w).withCost fun x _ => uK_shr * (x.2.1.length + 1))
  hMul : MeetsPriv w p (idx "limbsMul") ((limbsMulSpec w).withCost fun x _ =>
    uK_mul * ((x.2.1.length + 1) * x.2.2.length + 1))
  hRB : MeetsPriv w p (idx "randBits") ((randBitsSpec w).withCost fun x _ => uK_rb * (x.2.2.length + 1))
  hIs1 : MeetsPriv w p (idx "limbsIsOne") ((limbsIsOneSpec w).withCost fun x _ => uK_is1 * (x.2.length + 1))
  hModW : MeetsPriv w p (idx "limbsModWord") ((limbsModWordSpec w).withCost fun x _ => uK_modW * (x.2.2.length + 1))
  hReb : MeetsPriv w p (idx "rebaseLimbs") ((rebaseLimbsSpec w).withCost fun x _ => uK_reb * (x.2.2.2.length + 1))
  hMu : MeetsPriv w p (idx "computeBarrettMu") ((computeBarrettMuSpec w).withCost fun x _ =>
    uK_mu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))
  hW2L : MeetsPriv w p (idx "wordToLimbs") ((wordToLimbsSpec w).withCost fun x _ => uK_w2l * (x.2.2.length + 1))
  hBRed : MeetsPriv w p (idx "barrettReduce") ((barrettReduceSpec w).withCost fun x _ =>
    uK_bred * (x.2.2.1.length ^ 2 + 1))

private theorem uniformStdArithSpecsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    UniformStdArithSpecsPriv w p idx := by
  have pArr : arrayMod.Placed p idx := hplaced arrayMod (by simp [dictModules])
  have pLim : limbsMod.Placed p idx := hplaced limbsMod (by simp [dictModules])
  have pBits : limbsBitsMod.Placed p idx := hplaced limbsBitsMod (by simp [dictModules])
  have pMul : limbsMulMod.Placed p idx := hplaced limbsMulMod (by simp [dictModules])
  have pDiv : dictLimbsDivMod.Placed p idx := hplaced dictLimbsDivMod (by simp [dictModules])
  have pRand : dictRandMod.Placed p idx := hplaced dictRandMod (by simp [dictModules])
  have pUtil : dictUtilMod.Placed p idx := hplaced dictUtilMod (by simp [dictModules])
  have pArith : dictArithMod.Placed p idx := hplaced dictArithMod (by simp [dictModules])
  have hCopy := (copy_meetsPriv (w := w)
    (pArr.get (n := "copy") (b := fun _ => copy) (by simp [arrayMod]))).withCost_mono
    (T' := fun x _ => uK_copy * (x.1.length + 1)) (fun x _ => by unfold uK_copy; omega)
  have hFill := (fill_meetsPriv (w := w)
    (pArr.get (n := "fill") (b := fun _ => fill) (by simp [arrayMod]))).withCost_mono
    (T' := fun x _ => uK_fill * (x.1.length + 1)) (fun x _ => by unfold uK_fill; omega)
  have hAdd := (limbsAdd_meetsPriv (w := w)
    (pLim.get (n := "limbsAdd") (b := fun _ => limbsAdd) (by simp [limbsMod]))).withCost_mono
    (T' := fun x _ => uK_add * (x.2.1.length + 1)) (fun x _ => by unfold uK_add; omega)
  have hSub := (limbsSub_meetsPriv (w := w)
    (pLim.get (n := "limbsSub") (b := fun _ => limbsSub) (by simp [limbsMod]))).withCost_mono
    (T' := fun x _ => uK_sub * (x.2.1.length + 1)) (fun x _ => by unfold uK_sub; omega)
  have hCmp := (limbsCmp_meetsPriv hw
    (pLim.get (n := "limbsCmp") (b := fun _ => limbsCmp) (by simp [limbsMod]))).withCost_mono
    (T' := fun x _ => uK_cmp * (x.2.1.length + 1)) (fun x _ => by unfold uK_cmp; omega)
  have hIsZ := (limbsIsZero_meetsPriv (w := w)
    (pBits.get (n := "limbsIsZero") (b := fun _ => limbsIsZero) (by simp [limbsBitsMod]))).withCost_mono
    (T' := fun x _ => uK_isZ * (x.2.length + 1)) (fun x _ => by unfold uK_isZ; omega)
  have hEq := (limbsEq_meetsPriv (w := w)
    (pBits.get (n := "limbsEq") (b := fun _ => limbsEq) (by simp [limbsBitsMod]))).withCost_mono
    (T' := fun x _ => uK_eq * (x.2.1.length + 1)) (fun x _ => by unfold uK_eq; omega)
  have hShr := (limbsShr_meetsPriv (w := w)
    (pBits.get (n := "limbsShr") (b := fun _ => limbsShr) (by simp [limbsBitsMod]))).withCost_mono
    (T' := fun x _ => uK_shr * (x.2.1.length + 1)) (fun x _ => by unfold uK_shr; omega)
  have hMul := (limbsMul_meetsPriv (w := w)
    (pMul.get (n := "limbsMul") (b := fun _ => limbsMul) (by simp [limbsMulMod]))).withCost_mono
    (T' := fun x _ => uK_mul * ((x.2.1.length + 1) * x.2.2.length + 1)) (fun x _ => by
      unfold limbsMulCost uK_mul; nlinarith)
  have hShl1 := (limbsShl1_meetsPriv (w := w)
    (pDiv.get (n := "limbsShl1") (b := fun _ => limbsShl1) (by simp [dictLimbsDivMod]))).withCost_mono
    (T' := fun x _ => uK_shl1 * (x.2.1.length + 1)) (fun x _ => by unfold uK_shl1; omega)
  have hDiv := (limbsDivMod_meetsPriv
    (pDiv.get (n := "limbsDivMod") (b := fun idx => limbsDivMod (idx "limbsIsZero")
      (idx "limbsShl1") (idx "limbsSub") (idx "copy")) (by simp [dictLimbsDivMod]))
    hIsZ hShl1 hSub hCopy).withCost_mono
    (T' := fun x _ => uK_div * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))
    (fun x _ => by
      unfold limbsDivModCost uK_div
      generalize x.2.1.length = k; generalize x.1 = b
      have hA : b * k ≤ b * k * (k + 1) := Nat.le_mul_of_pos_right _ (by omega)
      have hrew : b * k * ((uK_shl1 + uK_sub + uK_copy) * (k + 1) + 80) =
          (uK_shl1 + uK_sub + uK_copy) * (b * k * (k + 1)) + 80 * (b * k) := by ring
      rw [hrew]; generalize b * k * (k + 1) = A at *; generalize b * k = B at *; nlinarith)
  have hRL := (randLimbs_meetsPriv (w := w)
    (pRand.get (n := "randLimbs") (b := fun _ => randLimbs) (by simp [dictRandMod]))).withCost_mono
    (T' := fun x _ => uK_rl * (x.2.length + 1)) (fun x _ => by unfold uK_rl; omega)
  have hRB : MeetsPriv w p (idx "randBits")
      ((randBitsSpec w).withCost fun x _ => uK_rb * (x.2.2.length + 1)) :=
    randBits_meetsPriv
      (pRand.get (n := "randBits") (b := fun idx => randBits (idx "randLimbs")) (by simp [dictRandMod])) hRL
  have hIs1 := (limbsIsOne_meetsPriv (w := w)
    (pUtil.get (n := "limbsIsOne") (b := fun _ => limbsIsOne) (by simp [dictUtilMod]))).withCost_mono
    (T' := fun x _ => uK_is1 * (x.2.length + 1)) (fun x _ => by unfold uK_is1; omega)
  have hModW := (limbsModWord_meetsPriv (w := w)
    (pUtil.get (n := "limbsModWord") (b := fun _ => limbsModWord) (by simp [dictUtilMod]))).withCost_mono
    (T' := fun x _ => uK_modW * (x.2.2.length + 1)) (fun x _ => by unfold uK_modW; omega)
  have hReb := (rebaseLimbs_meetsPriv (w := w)
    (pUtil.get (n := "rebaseLimbs") (b := fun _ => rebaseLimbs) (by simp [dictUtilMod]))).withCost_mono
    (T' := fun x _ => uK_reb * (x.2.2.2.length + 1)) (fun x _ => by unfold uK_reb; omega)
  have hMu : MeetsPriv w p (idx "computeBarrettMu")
      ((computeBarrettMuSpec w).withCost fun x _ =>
        uK_mu * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)) :=
    computeBarrettMu_meetsPriv
      (pUtil.get (n := "computeBarrettMu") (b := fun idx => computeBarrettMu (idx "fill")
        (idx "copy") (idx "limbsDivMod")) (by simp [dictUtilMod])) hFill hCopy hDiv
  have hW2L := (wordToLimbs_meetsPriv (w := w)
    (pArith.get (n := "wordToLimbs") (b := fun _ => wordToLimbs) (by simp [dictArithMod]))).withCost_mono
    (T' := fun x _ => uK_w2l * (x.2.2.length + 1)) (fun x _ => by unfold uK_w2l; omega)
  have hCSub : MeetsPriv w p (idx "limbsCondSub")
      ((limbsCondSubSpec w).withCost fun x _ => uK_csub * (x.2.1.length + 1)) :=
    limbsCondSub_meetsPriv
      (pArith.get (n := "limbsCondSub") (b := fun idx => limbsCondSub (idx "limbsCmp")
        (idx "limbsSub") (idx "copy")) (by simp [dictArithMod])) hCmp hSub hCopy
  have hBRem0 : MeetsPriv w p (idx "barrettRem0")
      ((barrettRem0Spec w).withCost fun x _ => uK_brem0 * (x.2.2.1.length ^ 2 + 1)) :=
    barrettRem0_meetsPriv
      (pArith.get (n := "barrettRem0") (b := fun idx => barrettRem0 (idx "fill")
        (idx "limbsMul") (idx "limbsSub")) (by simp [dictArithMod])) hFill hMul hSub
  have hBRed : MeetsPriv w p (idx "barrettReduce")
      ((barrettReduceSpec w).withCost fun x _ => uK_bred * (x.2.2.1.length ^ 2 + 1)) :=
    barrettReduce_meetsPriv
      (pArith.get (n := "barrettReduce") (b := fun idx => barrettReduce (idx "barrettRem0")
        (idx "fill") (idx "copy") (idx "limbsCondSub")) (by simp [dictArithMod]))
      hBRem0 hFill hCopy hCSub
  exact ⟨hCopy, hFill, hAdd, hSub, hCmp, hIsZ, hEq, hShr, hMul,
    hRB, hIs1, hModW, hReb, hMu, hW2L, hBRed⟩

/-- Stage 2: uniform `MeetsPriv` specs for hashing, Miller-Rabin, prime-finding, and table helpers. -/
private structure UniformBaseSpecsPriv (w : ℕ) (p : Program) (idx : String → ℕ) : Prop where
  hCopy : MeetsPriv w p (idx "copy") ((copySpec w).withCost fun x _ => uK_copy * (x.1.length + 1))
  hRB : MeetsPriv w p (idx "randBits") ((randBitsSpec w).withCost fun x _ => uK_rb * (x.2.2.length + 1))
  hClr : MeetsPriv w p (idx "dictClear") ((dictClearSpec w).withCost fun x _ => K_dictClear * (x.1 + 1))
  hPScan : MeetsPriv w p (idx "poolScan") ((poolScanSpec w).withCost fun x _ => uK_pscan * (x.2.1 + 1))
  hQLook : MeetsPriv w p (idx "qTabLookup") ((qTabLookupSpec w).withCost fun _ _ => uK_qlook)
  hQIns : MeetsPriv w p (idx "qTabInsert") ((qTabInsertSpec w).withCost fun _ _ => uK_qins)
  hQDel : MeetsPriv w p (idx "qTabDelete") ((qTabDeleteSpec w).withCost fun _ _ => uK_qdel)
  hEKZ : MeetsPriv w p (idx "evalKeyZ") ((evalKeyZSpec w).withCost fun _ _ => uK_ekz)
  hEPB : MeetsPriv w p (idx "evalPolyBucket") ((evalPolyBucketSpec w).withCost fun x _ =>
    uK_epb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))
  hESec : MeetsPriv w p (idx "evalSecSlot") ((evalSecSlotSpec w).withCost fun x _ =>
    uK_esec * (x.2.2.2.2.2.1.length ^ 2 + 1))
  hPick : MeetsPriv w p (idx "pickSecParams") ((pickSecParamsSpec w).withCost fun x _ =>
    uK_pick * (x.2.2.2.2.1.length ^ 2 + 1))
  hFindP : MeetsPriv w p (idx "findPrime") ((findPrimeSpec w).withCost fun x _ =>
    uK_findp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1))))
  hSPC : MeetsPriv w p (idx "samplePolyCoeffs") ((samplePolyCoeffsSpec w).withCost fun x _ =>
    uK_spc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1))))

private theorem uniformBaseSpecsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    UniformBaseSpecsPriv w p idx := by
  have A := uniformStdArithSpecsPriv hw hplaced
  have pHash : dictHashMod.Placed p idx := hplaced dictHashMod (by simp [dictModules])
  have pPrime : dictPrimeMod.Placed p idx := hplaced dictPrimeMod (by simp [dictModules])
  have pMR : dictMRMod.Placed p idx := hplaced dictMRMod (by simp [dictModules])
  have pTab : dictTableMod.Placed p idx := hplaced dictTableMod (by simp [dictModules])
  have pReh : dictRehashMod.Placed p idx := hplaced dictRehashMod (by simp [dictModules])
  have pCr : dictCreateMod.Placed p idx := hplaced dictCreateMod (by simp [dictModules])
  have hMulMod : MeetsPriv w p (idx "mulModBarrett")
      ((mulModBarrettSpec w).withCost fun x _ => uK_mmul * (x.2.2.2.1.length ^ 2 + 1)) :=
    mulModBarrett_meetsPriv
      (pHash.get (n := "mulModBarrett") (b := fun idx => mulModBarrett (idx "fill")
        (idx "limbsMul") (idx "barrettReduce")) (by simp [dictHashMod])) A.hFill A.hMul A.hBRed
  have hHorn : MeetsPriv w p (idx "hornerStepClean")
      ((hornerStepSpec w).withCost fun x _ => uK_horn * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    hornerStepClean_meetsPriv
      (pHash.get (n := "hornerStepClean") (b := fun idx => hornerStepClean (idx "fill")
        (idx "copy") (idx "limbsMul") (idx "limbsAdd") (idx "barrettReduce")) (by simp [dictHashMod]))
      A.hFill A.hCopy A.hMul A.hAdd A.hBRed
  have hEMSP : MeetsPriv w p (idx "evalMulShiftPair")
      ((evalMulShiftPairSpec w).withCost fun x _ => uK_emsp * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    evalMulShiftPair_meetsPriv
      (pHash.get (n := "evalMulShiftPair") (b := fun idx => evalMulShiftPair (idx "fill")
        (idx "limbsMul") (idx "limbsAdd") (idx "limbsShr")) (by simp [dictHashMod]))
      A.hFill A.hMul A.hAdd A.hShr
  have hPoly : MeetsPriv w p (idx "polyEvalMod")
      ((polyEvalModSpec w).withCost fun x _ =>
        uK_poly * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
    polyEvalMod_meetsPriv
      (pPrime.get (n := "polyEvalMod") (b := fun idx => polyEvalMod (idx "fill")
        (idx "hornerStepClean")) (by simp [dictPrimeMod])) A.hFill hHorn
  have hModPow : MeetsPriv w p (idx "modPowBarrett")
      ((modPowBarrettSpec w).withCost fun x _ =>
        uK_mpow * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))) :=
    modPowBarrett_meetsPriv
      (pPrime.get (n := "modPowBarrett") (b := fun idx => modPowBarrett (idx "fill")
        (idx "copy") (idx "mulModBarrett")) (by simp [dictPrimeMod])) A.hFill A.hCopy hMulMod
  have hDecomp : MeetsPriv w p (idx "limbsDecompMR")
      ((limbsDecompMRSpec w).withCost fun x _ =>
        uK_dec * (x.1 * x.2.1.length + x.2.1.length + 1)) :=
    limbsDecompMR_meetsPriv
      (pMR.get (n := "limbsDecompMR") (b := fun idx => limbsDecompMR (idx "copy")
        (idx "limbsShr")) (by simp [dictMRMod])) A.hCopy A.hShr
  have hMRCore : MeetsPriv w p (idx "mrWitnessCore")
      ((mrWitnessCoreSpec w).withCost fun x _ =>
        uK_mrc * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
    mrWitnessCore_meetsPriv
      (pMR.get (n := "mrWitnessCore") (b := fun idx => mrWitnessCore (idx "copy") (idx "limbsEq")
        (idx "limbsIsOne") (idx "modPowBarrett") (idx "mulModBarrett")) (by simp [dictMRMod]))
      A.hCopy A.hEq A.hIs1 hModPow hMulMod
  have hMRTest : MeetsPriv w p (idx "mrWitnessTest")
      ((mrWitnessTestSpec w).withCost fun x _ =>
        uK_mrt * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
    mrWitnessTest_meetsPriv
      (pMR.get (n := "mrWitnessTest") (b := fun idx => mrWitnessTest (idx "limbsIsZero")
        (idx "limbsCmp") (idx "mrWitnessCore")) (by simp [dictMRMod]))
      A.hIsZ A.hCmp hMRCore
  have hClr : MeetsPriv w p (idx "dictClear")
      ((dictClearSpec w).withCost fun x _ => K_dictClear * (x.1 + 1)) :=
    dictClear_meetsPriv
      (pTab.get (n := "dictClear") (b := fun idx => dictClear (idx "fill")) (by simp [dictTableMod])) A.hFill
  have hPScan := (poolScan_meetsPriv (w := w)
    (pTab.get (n := "poolScan") (b := fun _ => poolScan) (by simp [dictTableMod]))).withCost_mono
    (T' := fun x _ => uK_pscan * (x.2.1 + 1)) (fun x _ => by unfold uK_pscan; omega)
  have hQLook := (qTabLookup_meetsPriv (w := w)
    (pTab.get (n := "qTabLookup") (b := fun _ => qTabLookup) (by simp [dictTableMod]))).withCost_mono
    (T' := fun _ _ => uK_qlook) (fun _ _ => by unfold uK_qlook; omega)
  have hQIns := (qTabInsert_meetsPriv (w := w)
    (pTab.get (n := "qTabInsert") (b := fun _ => qTabInsert) (by simp [dictTableMod]))).withCost_mono
    (T' := fun _ _ => uK_qins) (fun _ _ => by unfold uK_qins; omega)
  have hQDel := (qTabDelete_meetsPriv (w := w)
    (pTab.get (n := "qTabDelete") (b := fun _ => qTabDelete) (by simp [dictTableMod]))).withCost_mono
    (T' := fun _ _ => uK_qdel) (fun _ _ => by unfold uK_qdel; omega)
  have hEKZ : MeetsPriv w p (idx "evalKeyZ") ((evalKeyZSpec w).withCost fun _ _ => uK_ekz) :=
    evalKeyZ_meetsPriv
      (pReh.get (n := "evalKeyZ") (b := fun idx => evalKeyZ (idx "wordToLimbs")
        (idx "evalMulShiftPair") (idx "rebaseLimbs") (idx "copy")) (by simp [dictRehashMod]))
      A.hW2L hEMSP A.hReb A.hCopy
  have hLModS := (limbsModS_meetsPriv (w := w)
    (pReh.get (n := "limbsModS") (b := fun _ => limbsModS) (by simp [dictRehashMod]))).withCost_mono
    (T' := fun _ _ => uK_lmods) (fun _ _ => by unfold uK_lmods; omega)
  have hEPB := (evalPolyBucket_meetsPriv
    (pReh.get (n := "evalPolyBucket") (b := fun idx => evalPolyBucket (idx "polyEvalMod")
      (idx "limbsModS")) (by simp [dictRehashMod])) hPoly hLModS).withCost_mono
    (T' := fun x _ => uK_epb * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1)))
    (fun x _ => by unfold uK_epb; nlinarith)
  have hESec : MeetsPriv w p (idx "evalSecSlot")
      ((evalSecSlotSpec w).withCost fun x _ => uK_esec * (x.2.2.2.2.2.1.length ^ 2 + 1)) :=
    evalSecSlot_meetsPriv
      (pReh.get (n := "evalSecSlot") (b := fun idx => evalSecSlot (idx "copy")
        (idx "hornerStepClean") (idx "limbsModWord")) (by simp [dictRehashMod]))
      A.hCopy hHorn A.hModW
  have hPick : MeetsPriv w p (idx "pickSecParams")
      ((pickSecParamsSpec w).withCost fun x _ => uK_pick * (x.2.2.2.2.1.length ^ 2 + 1)) :=
    pickSecParams_meetsPriv
      (pReh.get (n := "pickSecParams") (b := fun idx => pickSecParams (idx "randBits")
        (idx "barrettReduce")) (by simp [dictRehashMod])) A.hRB A.hBRed
  have hTPC : MeetsPriv w p (idx "testPrimeCand")
      ((testPrimeCandSpec w).withCost fun x _ =>
        uK_tpc * ((x.2.2.1 + 1) * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1)))) :=
    testPrimeCand_meetsPriv
      (pCr.get (n := "testPrimeCand") (b := fun idx => testPrimeCand (idx "computeBarrettMu")
        (idx "limbsDecompMR") (idx "randBits") (idx "mrWitnessTest")) (by simp [dictCreateMod]))
      A.hMu hDecomp A.hRB hMRTest
  have hTryP : MeetsPriv w p (idx "tryPrimeCand")
      ((tryPrimeCandSpec w).withCost fun x _ => uK_tryp * ((x.2.2.1 + 1) * (x.1 + 1))) :=
    tryPrimeCand_meetsPriv
      (pCr.get (n := "tryPrimeCand") (b := fun idx => tryPrimeCand (idx "copy")
        (idx "testPrimeCand")) (by simp [dictCreateMod])) A.hCopy hTPC
  have hFindP : MeetsPriv w p (idx "findPrime")
      ((findPrimeSpec w).withCost fun x _ => uK_findp * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.1 + 1)))) :=
    findPrime_meetsPriv
      (pCr.get (n := "findPrime") (b := fun idx => findPrime (idx "randBits")
        (idx "tryPrimeCand")) (by simp [dictCreateMod])) A.hRB hTryP
  have hSPC1 : MeetsPriv w p (idx "samplePolyCoeff")
      ((samplePolyCoeffSpec w).withCost fun x _ => uK_spc1 * ((x.2.2.1 + 1) * (x.2.2.2.1.length + 1))) :=
    samplePolyCoeff_meetsPriv
      (pCr.get (n := "samplePolyCoeff") (b := fun idx => samplePolyCoeff (idx "randBits")
        (idx "limbsCmp") (idx "copy")) (by simp [dictCreateMod])) A.hRB A.hCmp A.hCopy
  have hSPC : MeetsPriv w p (idx "samplePolyCoeffs")
      ((samplePolyCoeffsSpec w).withCost fun x _ =>
        uK_spc * ((x.2.2.1 + 1) * ((x.2.2.2.1 + 1) * (x.2.2.2.2.1.length + 1)))) :=
    samplePolyCoeffs_meetsPriv
      (pCr.get (n := "samplePolyCoeffs") (b := fun idx => samplePolyCoeffs
        (idx "samplePolyCoeff")) (by simp [dictCreateMod])) hSPC1
  exact ⟨A.hCopy, A.hRB, hClr, hPScan, hQLook, hQIns, hQDel,
    hEKZ, hEPB, hESec, hPick, hFindP, hSPC⟩

/-- Stage 3: uniform `MeetsPriv` specifications for the six top-level dictionary entry points in
any program `p` placing `dictModules`, with fixed `w`-independent constants `K_dictCreate`,
`K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`, `K_dictInsertNewFast`. -/
theorem dictModules_specsPriv_uniform_proofs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    MeetsPriv w p (idx "dictCreate") ((dictCreateSpec w).withCost fun x _ => K_dictCreate * (x.1 + 1)) ∧
    MeetsPriv w p (idx "dictClear") ((dictClearSpec w).withCost fun x _ => K_dictClear * (x.1 + 1)) ∧
    MeetsPriv w p (idx "dictLookup") ((dictLookupSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 100) ∧
    MeetsPriv w p (idx "dictDelete") ((dictDeleteSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 90) ∧
    MeetsPriv w p (idx "dictInsert") ((dictInsertSpec w).withCost fun x _ =>
      (if x.2.1.isFast then K_dictFindFast + K_dictInsertNewFast
        else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) + 160) ∧
    MeetsPriv w p (idx "dictEnum") ((dictEnumSpec w).withCost fun x _ =>
      90 * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1)) := by
  have B := uniformBaseSpecsPriv hw hplaced
  have pBg1 : dictBg1Mod.Placed p idx := hplaced dictBg1Mod (by simp [dictModules])
  have pBg2 : dictBg2Mod.Placed p idx := hplaced dictBg2Mod (by simp [dictModules])
  have pBgS : dictBgStepMod.Placed p idx := hplaced dictBgStepMod (by simp [dictModules])
  have pOps1 : dictOps1Mod.Placed p idx := hplaced dictOps1Mod (by simp [dictModules])
  have pDrv : dictDriverMod.Placed p idx := hplaced dictDriverMod (by simp [dictModules])
  -- Bg1
  have hInitM : MeetsPriv w p (idx "initMathParams")
      ((initMathParamsSpec w).withCost fun x _ => uK_initm * (x.1 + 1)) :=
    initMathParams_meetsPriv (w := w)
      (pBg1.get (n := "initMathParams") (b := fun _ => initMathParams) (by simp [dictBg1Mod]))
  have hSecL : MeetsPriv w p (idx "secLookup")
      ((secLookupSpec w).withCost fun x _ => uK_secl * (x.2.2.2.2.2.2.1.length ^ 2 + 1)) :=
    secLookup_meetsPriv
      (pBg1.get (n := "secLookup") (b := fun idx => secLookup (idx "evalSecSlot")) (by simp [dictBg1Mod]))
      B.hESec
  have hBgIdle : MeetsPriv w p (idx "bgStepIdle") ((bgStepIdleSpec w).withCost fun _ _ => uK_bgidle) :=
    bgStepIdle_meetsPriv (w := w)
      (pBg1.get (n := "bgStepIdle") (b := fun _ => bgStepIdle) (by simp [dictBg1Mod]))
  have hBgAlloc : MeetsPriv w p (idx "bgCopyAlloc") ((bgCopyAllocSpec w).withCost fun _ _ => uK_bgalloc) :=
    bgCopyAlloc_meetsPriv (w := w)
      (pBg1.get (n := "bgCopyAlloc") (b := fun _ => bgCopyAlloc) (by simp [dictBg1Mod]))
  have hBgCopy : MeetsPriv w p (idx "bgStepCopy") ((bgStepCopySpec w).withCost fun _ _ => uK_bgcopy) :=
    bgStepCopy_meetsPriv
      (pBg1.get (n := "bgStepCopy") (b := fun idx => bgStepCopy (idx "bgCopyAlloc")) (by simp [dictBg1Mod]))
      hBgAlloc
  -- Bg2
  have hEPS : MeetsPriv w p (idx "evalPoolEntrySecSlot")
      ((evalPoolEntrySecSlotSpec w).withCost fun _ _ => uK_eps) :=
    evalPoolEntrySecSlot_meetsPriv
      (pBg2.get (n := "evalPoolEntrySecSlot") (b := fun idx => evalPoolEntrySecSlot
        (idx "evalKeyZ") (idx "evalSecSlot")) (by simp [dictBg2Mod])) B.hEKZ B.hESec
  have hEQB : MeetsPriv w p (idx "evalPoolEntryQBucket")
      ((evalPoolEntryQBucketSpec w).withCost fun _ _ => uK_eqb) :=
    evalPoolEntryQBucket_meetsPriv
      (pBg2.get (n := "evalPoolEntryQBucket") (b := fun idx => evalPoolEntryQBucket
        (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBg2Mod])) B.hEKZ B.hEPB
  have hBgPick : MeetsPriv w p (idx "bgStepPick") ((bgStepPickSpec w).withCost fun _ _ => uK_bgpick) :=
    bgStepPick_meetsPriv
      (pBg2.get (n := "bgStepPick") (b := fun idx => bgStepPick (idx "pickSecParams")) (by simp [dictBg2Mod]))
      B.hPick
  have hBgIE : MeetsPriv w p (idx "bgStepInsertElem")
      ((bgStepInsertElemSpec w).withCost fun _ _ => uK_bgie) :=
    bgStepInsertElem_meetsPriv
      (pBg2.get (n := "bgStepInsertElem") (b := fun idx => bgStepInsertElem
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgInst : MeetsPriv w p (idx "bgInstallBucket")
      ((bgInstallBucketSpec w).withCost fun _ _ => uK_bginst) :=
    bgInstallBucket_meetsPriv
      (pBg2.get (n := "bgInstallBucket") (b := fun idx => bgInstallBucket (idx "copy")) (by simp [dictBg2Mod]))
      B.hCopy
  have hBgIns : MeetsPriv w p (idx "bgStepInsert") ((bgStepInsertSpec w).withCost fun _ _ => uK_bgins) :=
    bgStepInsert_meetsPriv
      (pBg2.get (n := "bgStepInsert") (b := fun idx => bgStepInsert
        (idx "bgStepInsertElem") (idx "bgInstallBucket")) (by simp [dictBg2Mod])) hBgIE hBgInst
  have hBgClr : MeetsPriv w p (idx "bgStepClear") ((bgStepClearSpec w).withCost fun _ _ => uK_bgclr) :=
    bgStepClear_meetsPriv
      (pBg2.get (n := "bgStepClear") (b := fun idx => bgStepClear
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgQDel : MeetsPriv w p (idx "bgCommitQDel") ((bgCommitQDelSpec w).withCost fun _ _ => uK_bgqdel) :=
    bgCommitQDel_meetsPriv
      (pBg2.get (n := "bgCommitQDel") (b := fun idx => bgCommitQDel
        (idx "evalPoolEntryQBucket") (idx "qTabDelete")) (by simp [dictBg2Mod])) hEQB B.hQDel
  have hBgOClr : MeetsPriv w p (idx "bgCommitOldClr")
      ((bgCommitOldClrSpec w).withCost fun _ _ => uK_bgoclr) :=
    bgCommitOldClr_meetsPriv
      (pBg2.get (n := "bgCommitOldClr") (b := fun idx => bgCommitOldClr
        (idx "evalPoolEntrySecSlot")) (by simp [dictBg2Mod])) hEPS
  have hBgFin : MeetsPriv w p (idx "bgCommitFinish")
      ((bgCommitFinishSpec w).withCost fun _ _ => uK_bgfin) :=
    bgCommitFinish_meetsPriv (w := w)
      (pBg2.get (n := "bgCommitFinish") (b := fun _ => bgCommitFinish) (by simp [dictBg2Mod]))
  have hBgCom : MeetsPriv w p (idx "bgStepCommit") ((bgStepCommitSpec w).withCost fun _ _ => uK_bgcom) :=
    bgStepCommit_meetsPriv
      (pBg2.get (n := "bgStepCommit") (b := fun idx => bgStepCommit
        (idx "bgCommitQDel") (idx "bgCommitOldClr") (idx "bgCommitFinish")) (by simp [dictBg2Mod]))
      hBgQDel hBgOClr hBgFin
  -- BgStep
  have hEKB : MeetsPriv w p (idx "evalKeyBuckets") ((evalKeyBucketsSpec w).withCost fun _ _ => uK_ekb) :=
    evalKeyBuckets_meetsPriv
      (pBgS.get (n := "evalKeyBuckets") (b := fun idx => evalKeyBuckets
        (idx "evalKeyZ") (idx "evalPolyBucket")) (by simp [dictBgStepMod])) B.hEKZ B.hEPB
  have hBgStep : MeetsPriv w p (idx "bgStep") ((bgStepSpec w).withCost fun _ _ => uK_bgstep) :=
    bgStep_meetsPriv
      (pBgS.get (n := "bgStep") (b := fun idx => bgStep (idx "bgStepIdle") (idx "bgStepCopy")
        (idx "bgStepPick") (idx "bgStepInsert") (idx "bgStepClear") (idx "bgStepCommit"))
        (by simp [dictBgStepMod])) hBgIdle hBgCopy hBgPick hBgIns hBgClr hBgCom
  -- Ops1
  have hDA12 : MeetsPriv w p (idx "dictDrawA1A2") ((dictDrawA1A2Spec w).withCost fun _ _ => uK_da12) :=
    dictDrawA1A2_meetsPriv
      (pOps1.get (n := "dictDrawA1A2") (b := fun idx => dictDrawA1A2 (idx "randBits")) (by simp [dictOps1Mod]))
      B.hRB
  have hCrBig : MeetsPriv w p (idx "dictCreateBig")
      ((dictCreateBigSpec w).withCost fun x _ => uK_crbig * (x.1 + 1)) :=
    dictCreateBig_meetsPriv
      (pOps1.get (n := "dictCreateBig") (b := fun idx => dictCreateBig (idx "initMathParams")
        (idx "dictDrawA1A2") (idx "findPrime") (idx "samplePolyCoeffs")) (by simp [dictOps1Mod]))
      hInitM hDA12 B.hFindP B.hSPC
  have hCr : MeetsPriv w p (idx "dictCreate")
      ((dictCreateSpec w).withCost fun x _ => K_dictCreate * (x.1 + 1)) :=
    dictCreate_meetsPriv
      (pOps1.get (n := "dictCreate") (b := fun idx => dictCreate (idx "dictCreateBig")) (by simp [dictOps1Mod]))
      hCrBig
  have hFF : MeetsPriv w p (idx "dictFindFast") ((dictFindFastSpec w).withCost fun _ _ => uK_ff0) :=
    dictFindFast_meetsPriv
      (pOps1.get (n := "dictFindFast") (b := fun idx => dictFindFast (idx "evalKeyZ")
        (idx "evalPolyBucket") (idx "secLookup") (idx "qTabLookup")) (by simp [dictOps1Mod]))
      B.hEKZ B.hEPB hSecL B.hQLook
  -- Driver
  have hInf : MeetsPriv w p (idx "dictInsertNewFast")
      ((dictInsertNewFastSpec w).withCost fun _ _ => K_dictInsertNewFast) :=
    dictInsertNewFast_meetsPriv
      (pDrv.get (n := "dictInsertNewFast") (b := fun idx => dictInsertNewFast (idx "evalKeyBuckets")
        (idx "qTabInsert") (idx "bgStep")) (by simp [dictDriverMod])) hEKB B.hQIns hBgStep
  have hFE0 := dictFindEntry_meetsPriv
    (pOps1.get (n := "dictFindEntry") (b := fun idx => dictFindEntry (idx "poolScan")
      (idx "dictFindFast")) (by simp [dictOps1Mod])) B.hPScan hFF
  have hFE := hFE0.withCost_mono
    (T' := fun x _ => if x.2.1.isFast then K_dictFindFast else K_dictPoolScan * (x.2.1.hdr.getD HDR_POOLLEN 0 + 1))
    (fun x _ => by
      split_ifs
      · unfold K_dictFindFast; exact le_rfl
      · unfold K_dictPoolScan; nlinarith)
  have hLk := dictLookup_meetsPriv
    (pOps1.get (n := "dictLookup") (b := fun idx => dictLookup (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hDel := dictDelete_meetsPriv
    (pOps1.get (n := "dictDelete") (b := fun idx => dictDelete (idx "dictFindEntry")) (by simp [dictOps1Mod]))
    hFE
  have hIns := dictInsert_meetsPriv
    (pDrv.get (n := "dictInsert") (b := fun idx => dictInsert (idx "dictFindEntry")
      (idx "dictInsertNewFast")) (by simp [dictDriverMod])) hFE hInf
  have hEn := dictEnum_meetsPriv (w := w)
    (pDrv.get (n := "dictEnum") (b := fun _ => dictEnum) (by simp [dictDriverMod]))
  exact ⟨hCr, B.hClr, hLk, hDel, hIns, hEn⟩

/-- Uniform `w`-independent `DictProgramSpecsPriv` for any program `p` placing `dictModules` at
`idx`, with fixed constants `K_dictCreate`, `K_dictClear`, `K_dictPoolScan`, `K_dictFindFast`,
`K_dictInsertNewFast`. -/
def dictModules_specsPriv_uniform {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    DictProgramSpecsPriv w p idx where
  K_cr := K_dictCreate
  K_clr := K_dictClear
  K_ps := K_dictPoolScan
  K_ff := K_dictFindFast
  K_inf := K_dictInsertNewFast
  hCreate := (dictModules_specsPriv_uniform_proofs hw hplaced).1
  hClear := (dictModules_specsPriv_uniform_proofs hw hplaced).2.1
  hLookup := (dictModules_specsPriv_uniform_proofs hw hplaced).2.2.1
  hDelete := (dictModules_specsPriv_uniform_proofs hw hplaced).2.2.2.1
  hInsert := (dictModules_specsPriv_uniform_proofs hw hplaced).2.2.2.2.1
  hEnum := (dictModules_specsPriv_uniform_proofs hw hplaced).2.2.2.2.2

@[simp] theorem dictModules_specsPriv_uniform_K_cr {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_specsPriv_uniform hw hplaced).K_cr = K_dictCreate := rfl

@[simp] theorem dictModules_specsPriv_uniform_K_clr {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_specsPriv_uniform hw hplaced).K_clr = K_dictClear := rfl

@[simp] theorem dictModules_specsPriv_uniform_K_ps {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_specsPriv_uniform hw hplaced).K_ps = K_dictPoolScan := rfl

@[simp] theorem dictModules_specsPriv_uniform_K_ff {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_specsPriv_uniform hw hplaced).K_ff = K_dictFindFast := rfl

@[simp] theorem dictModules_specsPriv_uniform_K_inf {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 2 < 2 ^ w) (hplaced : ∀ m ∈ dictModules, m.Placed p idx) :
    (dictModules_specsPriv_uniform hw hplaced).K_inf = K_dictInsertNewFast := rfl

/-- Uniform `w`-independent `DictProgramSpecsPriv` for the standalone `dictProgram`. -/
def dictProgram_specsPriv_uniform {w : ℕ} (hw : 2 < 2 ^ w) :
    DictProgramSpecsPriv w dictProgram dictIdx :=
  dictModules_specsPriv_uniform hw fun _ hm => link_placed dictModules_nodup hm

end Vizing.Dict
