module

public import Vizing.DS.ColorCountOps
public import Vizing.DS.ColorCountInit
public import WordRAM.Module

/-!
# Counts of colors, least common first: initialization and module

Combines the four counting-sort phases (`Vizing/DS/ColorCountInit.lean`) into `colorCountInit`
(initializing from given counts in `O(M + total + 1)` time) and bundles all color-count procedures
(`Vizing/DS/ColorCountOps.lean`, `Vizing/DS/ColorCountInit.lean`) into `colorCountMod` with
`colorCountMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Initialization from given counts -/

wram_def colorCountInit (fFreq fSuf fPlc fShf : ℕ) (a, M, maxC, cntSrc) {
  mem[a] := M
  mem[a + 1] := maxC
  mx := fFreq(a, M, cntSrc)
  r := fSuf(a, M, mx)
  r := fPlc(a, M)
  r := fShf(a, M, mx)
  return 0
}

/-- Initialize a `colorCount` at `a` from given counts `srcL` at `cntSrc` (all `≤ maxC`) in
`O(srcL.length + totalCount srcL.length (fun c => srcL.getD c 0) + 1)` time. -/
def colorCountInitSpec : Spec (ℕ × List ℕ) where
  pre := fun (maxC, srcL) args => ⨆ (a : ℕ) (cntSrc : ℕ),
    ⌜args = [a, srcL.length, maxC, cntSrc] ∧ (∀ c < srcL.length, srcL.getD c 0 ≤ maxC)⌝ *
    Assn.free a (3 * srcL.length + maxC + 4) * Assn.list cntSrc srcL
  post := fun (maxC, srcL) args v => ⨆ (a : ℕ) (cntSrc : ℕ),
    ⌜args = [a, srcL.length, maxC, cntSrc] ∧ v = 0⌝ *
    colorCount a srcL.length maxC (fun c => srcL.getD c 0) * Assn.list cntSrc srcL

private theorem colorCountInit_omeets {w : ℕ} {p : Program} {f fFreq fSuf fPlc fShf : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (colorCountInit fFreq fSuf fPlc fShf))
    (hFreq : OMeets (Oracle.priv isPriv) w p fFreq
      ((ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30).toOSpec Unit))
    (hSuf : OMeets (Oracle.priv isPriv) w p fSuf
      ((ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75).toOSpec Unit))
    (hPlc : OMeets (Oracle.priv isPriv) w p fPlc
      ((ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30).toOSpec Unit))
    (hShf : OMeets (Oracle.priv isPriv) w p fShf
      ((ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      ((colorCountInitSpec.withCost fun x _ =>
        160 * x.2.length + 95 * maxCount x.2.length (fun c => x.2.getD c 0) + 230).toOSpec Unit) := by
  sep_enter ⟨maxC, srcL⟩ with hle
  sep_apply free_split_colorCount a srcL.length maxC
  sep_words
  sep_step; sep_step
  sep_step from (maxC, srcL)
  sep_step from (srcL.length, maxC, fun c => srcL.getD c 0)
  sep_step from (srcL.length, maxC, srcL)
  rw [ccShiftList_of_placeInv h_2]
  sep_step from (srcL.length, maxC, fun c => srcL.getD c 0)
  sep_run
  sep_apply colorCount_intro (colorCountInv_of_placeInv rfl hle h_2)
  sep_entail

theorem colorCountInit_meetsPriv {w : ℕ} {p : Program} {f fFreq fSuf fPlc fShf : ℕ}
    (hp : p.procs[f]? = some (colorCountInit fFreq fSuf fPlc fShf))
    (hFreq : MeetsPriv w p fFreq (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30))
    (hSuf : MeetsPriv w p fSuf (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75))
    (hPlc : MeetsPriv w p fPlc (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30))
    (hShf : MeetsPriv w p fShf (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40)) :
    MeetsPriv w p f (colorCountInitSpec.withCost fun x _ =>
      160 * x.2.length + 95 * maxCount x.2.length (fun c => x.2.getD c 0) + 230) :=
  fun isPriv => colorCountInit_omeets isPriv hp (hFreq isPriv) (hSuf isPriv) (hPlc isPriv) (hShf isPriv)

theorem colorCountInit_meets {w : ℕ} {p : Program} {f fFreq fSuf fPlc fShf : ℕ}
    (hp : p.procs[f]? = some (colorCountInit fFreq fSuf fPlc fShf))
    (hFreq : Meets w p fFreq (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30))
    (hSuf : Meets w p fSuf (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75))
    (hPlc : Meets w p fPlc (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30))
    (hShf : Meets w p fShf (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40)) :
    Meets w p f (colorCountInitSpec.withCost fun x _ =>
      160 * x.2.length + 95 * maxCount x.2.length (fun c => x.2.getD c 0) + 230) :=
  meets_iff_omeets_none.mpr
    (colorCountInit_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hFreq) (meets_iff_omeets_none.mp hSuf)
      (meets_iff_omeets_none.mp hPlc) (meets_iff_omeets_none.mp hShf))

theorem colorCountInit_meetsPrivO {w : ℕ} {p : Program} {f fFreq fSuf fPlc fShf : ℕ}
    (hp : p.procs[f]? = some (colorCountInit fFreq fSuf fPlc fShf))
    (hFreq : MeetsPriv w p fFreq (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30))
    (hSuf : MeetsPriv w p fSuf (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75))
    (hPlc : MeetsPriv w p fPlc (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30))
    (hShf : MeetsPriv w p fShf (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40)) :
    MeetsPrivO w p f colorCountInitSpec fun x _ =>
      x.2.length + totalCount x.2.length (fun c => x.2.getD c 0) + 1 := by
  refine MeetsPrivO.of_meetsPriv (colorCountInit_meetsPriv hp hFreq hSuf hPlc hShf) ⟨230, fun x => ?_⟩
  have hle := maxCount_le_totalCount x.1.2.length (fun c => x.1.2.getD c 0)
  dsimp only; wr_omega

theorem colorCountInit_meetsO {w : ℕ} {p : Program} {f fFreq fSuf fPlc fShf : ℕ}
    (hp : p.procs[f]? = some (colorCountInit fFreq fSuf fPlc fShf))
    (hFreq : Meets w p fFreq (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30))
    (hSuf : Meets w p fSuf (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75))
    (hPlc : Meets w p fPlc (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30))
    (hShf : Meets w p fShf (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40)) :
    MeetsO w p f colorCountInitSpec fun x _ =>
      x.2.length + totalCount x.2.length (fun c => x.2.getD c 0) + 1 := by
  refine MeetsO.of_meets (colorCountInit_meets hp hFreq hSuf hPlc hShf) ⟨230, fun x => ?_⟩
  have hle := maxCount_le_totalCount x.1.2.length (fun c => x.1.2.getD c 0)
  dsimp only; wr_omega

/-! ### The module -/

/-- All color-count procedures, by name (self-contained; callers precede callees so the module is
non-recursive). -/
def colorCountMod : Module String :=
  ⟨[("colorCountGet", fun _ => colorCountGet),
    ("colorCountMin", fun _ => colorCountMin),
    ("colorCountLeast", fun _ => colorCountLeast),
    ("colorCountInc", fun _ => colorCountInc),
    ("colorCountDec", fun _ => colorCountDec),
    ("colorCountInitZero", fun _ => colorCountInitZero),
    ("colorCountClear", fun _ => colorCountClear),
    ("colorCountInit", fun idx =>
      colorCountInit (idx "ccInitFreq") (idx "ccInitSuffix")
        (idx "ccInitPlace") (idx "ccInitShift")),
    ("ccInitFreq", fun _ => ccInitFreq),
    ("ccInitSuffix", fun _ => ccInitSuffix),
    ("ccInitPlace", fun _ => ccInitPlace),
    ("ccInitShift", fun _ => ccInitShift)]⟩

theorem colorCountMod_noRand : colorCountMod.NoRand := by
  unfold colorCountMod; wram_no_rand

/-- Every procedure of `colorCountMod` meets its `MeetsPrivO` specification in any program that
places the module. -/
theorem colorCountMod_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : colorCountMod.Placed p idx) :
    MeetsPrivO w p (idx "colorCountGet") colorCountGetSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "colorCountMin") colorCountMinSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "colorCountLeast") colorCountLeastSpec (fun x _ => x.2.2.2.length + 1) ∧
    MeetsPrivO w p (idx "colorCountInc") colorCountIncSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "colorCountDec") colorCountDecSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "colorCountInitZero") colorCountInitZeroSpec (fun x _ => x.1 + 1) ∧
    MeetsPrivO w p (idx "colorCountClear") colorCountClearSpec
      (fun x _ => x.1 + totalCount x.1 x.2.2 + 1) ∧
    MeetsPrivO w p (idx "colorCountInit") colorCountInitSpec
      (fun x _ => x.2.length + totalCount x.2.length (fun c => x.2.getD c 0) + 1) := by
  have hFreq := ccInitFreq_meetsPriv (w := w)
    (hp.get (n := "ccInitFreq") (b := fun _ => ccInitFreq) (by simp [colorCountMod]))
  have hSuf := ccInitSuffix_meetsPriv (w := w)
    (hp.get (n := "ccInitSuffix") (b := fun _ => ccInitSuffix) (by simp [colorCountMod]))
  have hPlc := ccInitPlace_meetsPriv (w := w)
    (hp.get (n := "ccInitPlace") (b := fun _ => ccInitPlace) (by simp [colorCountMod]))
  have hShf := ccInitShift_meetsPriv (w := w)
    (hp.get (n := "ccInitShift") (b := fun _ => ccInitShift) (by simp [colorCountMod]))
  exact
    ⟨colorCountGet_meetsPrivO (hp.get (n := "colorCountGet") (b := fun _ => colorCountGet) (by simp [colorCountMod])),
     colorCountMin_meetsPrivO (hp.get (n := "colorCountMin") (b := fun _ => colorCountMin) (by simp [colorCountMod])),
     colorCountLeast_meetsPrivO (hp.get (n := "colorCountLeast") (b := fun _ => colorCountLeast) (by simp [colorCountMod])),
     colorCountInc_meetsPrivO (hp.get (n := "colorCountInc") (b := fun _ => colorCountInc) (by simp [colorCountMod])),
     colorCountDec_meetsPrivO (hp.get (n := "colorCountDec") (b := fun _ => colorCountDec) (by simp [colorCountMod])),
     colorCountInitZero_meetsPrivO (hp.get (n := "colorCountInitZero") (b := fun _ => colorCountInitZero) (by simp [colorCountMod])),
     colorCountClear_meetsPrivO (hp.get (n := "colorCountClear") (b := fun _ => colorCountClear) (by simp [colorCountMod])),
     colorCountInit_meetsPrivO (hp.get (n := "colorCountInit")
       (b := fun idx => colorCountInit (idx "ccInitFreq") (idx "ccInitSuffix")
         (idx "ccInitPlace") (idx "ccInitShift")) (by simp [colorCountMod]))
       hFreq hSuf hPlc hShf⟩

/-- Every procedure of `colorCountMod` meets its `O`-specification in any program that places the
module. -/
theorem colorCountMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : colorCountMod.Placed p idx) :
    MeetsO w p (idx "colorCountGet") colorCountGetSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "colorCountMin") colorCountMinSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "colorCountLeast") colorCountLeastSpec (fun x _ => x.2.2.2.length + 1) ∧
    MeetsO w p (idx "colorCountInc") colorCountIncSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "colorCountDec") colorCountDecSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "colorCountInitZero") colorCountInitZeroSpec (fun x _ => x.1 + 1) ∧
    MeetsO w p (idx "colorCountClear") colorCountClearSpec
      (fun x _ => x.1 + totalCount x.1 x.2.2 + 1) ∧
    MeetsO w p (idx "colorCountInit") colorCountInitSpec
      (fun x _ => x.2.length + totalCount x.2.length (fun c => x.2.getD c 0) + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := colorCountMod_meetsPrivO (w := w) hp
  exact ⟨h1.meetsO, h2.meetsO, h3.meetsO, h4.meetsO, h5.meetsO, h6.meetsO, h7.meetsO, h8.meetsO⟩

end Vizing
