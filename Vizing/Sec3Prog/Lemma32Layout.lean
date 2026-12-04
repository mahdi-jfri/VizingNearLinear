module

public import Vizing.Sec3Prog.Lemma32LayoutDefs

/-!
# Batch preparation for parallel Lemma 3.2 (`Lemma32Layout`)

Re-exports `Lemma32LayoutDefs` (batch parameters, scratch layout, arithmetic helpers, and
`copySlots` assertions) and implements the batch preparation procedures (`lemma32ParInitSlots`,
`lemma32ParPrepAB`, `lemma32ParWriteHdr`, `lemma32ParPrep`):

* `lemma32ParPrep`: queries the two least-common colors `(α, β)` via `bipBaseTwoLeastCommon`,
  copies `χ₀`'s `α` and `β` color classes once into shared `baseAB` (`BaseABSpec`), writes the
  20-word batch header (whose first 5 words `[α, β, baseAB, kBaseA, kBaseAB]` serve directly as
  `abInfo` for `alg1ForViewSetup`), freezes `bipBase`, initializes all `r` parallel `bipView`s via
  `bipViewsInitAll`, and initializes all `r` copy headers and control records in
  `O(r + m / Δ + 1)` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### 4. `lemma32ParInitSlots` and `lemma32ParPrep`: batch setup from `bipBase` and `Assn.free` -/

/-- Initialize all `r` copy control records (`ctrl_j`) and `alg1CopyHdr`s from the batch header
`hdr` and zeroed `ctrlBase` + `copyBase` memory in `O(r + 1)` steps. -/
wram_def lemma32ParInitSlots (fInitHdr : ℕ) (hdr) {
  n := mem[hdr + 5]
  m := mem[hdr + 6]
  r := mem[hdr + 8]
  B := mem[hdr + 9]
  maxDraws := mem[hdr + 10]
  ctrlBase := mem[hdr + 14]
  copyBase := mem[hdr + 15]
  copyStride := mem[hdr + 16]
  for j in 0 .. r {
    ctrl := ctrlBase + 8 * j
    mem[ctrl + 1] := 1
    mem[ctrl + 2] := j * maxDraws
    cb := copyBase + j * copyStride
    vInPhi := cb + 12
    inPhiC := vInPhi + n
    phiArr := inPhiC + m
    cArr := phiArr + B
    bufU := phiArr + 2 * B
    bufV := phiArr + 3 * B
    tmp4 := phiArr + 4 * B
    r0 := fInitHdr(cb, vInPhi, inPhiC, phiArr, cArr, bufU, bufV, tmp4, B)
  }
  return 0
}

/-- Input data for `lemma32ParInitSlots`. -/
structure Lemma32ParInitSlotsData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  G : EdgeGraph (Fin n) (Fin m)
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  kBaseAB : ℕ

def lemma32ParInitSlotsSpec : Spec Lemma32ParInitSlotsData where
  pre D args := ⨆ (hdr : ℕ),
    ⌜args = [hdr]⌝ *
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    Assn.free (parCtrlBase hdr D.n D.m D.Δ) (8 * parCopies D.n) *
    Assn.free (parCopyBase hdr D.n D.m D.Δ) (parCopies D.n * copyBlockStride D.n D.m D.Δ)
  post D args ret := ⨆ (hdr : ℕ),
    ⌜args = [hdr] ∧ ret = 0⌝ *
    Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    copySlots (parCtrlBase hdr D.n D.m D.Δ) (parCopyBase hdr D.n D.m D.Δ) D.n D.m D.Δ
      (fun j => CopySlotState.init D.G D.Δ D.α D.β j) (parCopies D.n)

theorem lemma32ParInitSlots_meets {w : ℕ} {p : Program} {f fInitHdr KIH : ℕ}
    (hw : 20 < 2 ^ w)
    (hp : p.procs[f]? = some (lemma32ParInitSlots fInitHdr))
    (hIH : Meets w p fInitHdr (alg1InitCopyHdrSpec.withCost fun _ _ => KIH)) :
    Meets w p f (lemma32ParInitSlotsSpec.withCost fun D _ =>
      (KIH + 140) * (parCopies D.n + 1) + 120) := by
  sep_enter D
  set r := parCopies D.n
  set B := parBudget D.m D.Δ
  set maxDraws := parMaxDraws D.m D.Δ
  set ctrlBase := parCtrlBase hdr D.n D.m D.Δ
  set copyBase := parCopyBase hdr D.n D.m D.Δ
  set stride := copyBlockStride D.n D.m D.Δ
  set initSlots : ℕ → CopySlotState D.G D.Δ D.α D.β := fun j => CopySlotState.init D.G D.Δ D.α D.β j
  have hctrl_list : Assn.free ctrlBase (8 * r) = Assn.list ctrlBase (List.replicate (8 * r) 0) := rfl
  have hcopy_list : Assn.free copyBase (r * stride) = Assn.list copyBase (List.replicate (r * stride) 0) := rfl
  sep_apply hctrl_list.le
  sep_apply hcopy_list.le
  sep_words
  have hr_ge : 6 ≤ r := parCopies_ge_six D.n
  have hctrl_end : ctrlBase + 8 * r ≤ 2 ^ w := by
    have hne : List.replicate (8 * r) 0 ≠ [] := by simp; omega
    simpa only [List.length_replicate] using
      ‹List.replicate (8 * r) 0 ≠ [] → ctrlBase + (List.replicate (8 * r) 0).length ≤ 2 ^ w› hne
  have hcopy_end : copyBase + r * stride ≤ 2 ^ w := by
    have hstr_pos : 0 < stride := by simp only [stride, copyBlockStride]; omega
    have hne : List.replicate (r * stride) 0 ≠ [] := by
      simp; exact ⟨by omega, by omega⟩
    simpa only [List.length_replicate] using
      ‹List.replicate (r * stride) 0 ≠ [] → copyBase + (List.replicate (r * stride) 0).length ≤ 2 ^ w› hne
  sep_apply hctrl_list.symm.le
  sep_apply hcopy_list.symm.le
  have hhdr_len : (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB).length = 20 := rfl
  -- Read the 8 header fields
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hr_1 hB_1 hmaxDraws_1 hctrlBase_1 hcopyBase_1 hcopyStride
  subst hn hm hr_1 hB_1 hmaxDraws_1 hctrlBase_1 hcopyBase_1 hcopyStride
  sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[hdr, D.n, D.m, r, B, maxDraws, ctrlBase, copyBase, stride,
      j, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1,
      t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2.2.2],
     j ≤ r,
     (r - j) * (KIH + 115) + 30,
     [Assn.list hdr (parBatchHdr hdr D.n D.m D.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB),
      copySlots ctrlBase copyBase D.n D.m D.Δ initSlots j,
      Assn.free (ctrlBase + 8 * j) (8 * (r - j)),
      Assn.free (copyBase + j * stride) ((r - j) * stride)]⟩)
    with ⟨ctrlC, cbC, vInPhiC, inPhiCC, phiArrC, cArrC, bufUC, bufVC, tmp4C, r0C⟩
  · have hctrl_split : Assn.free (ctrlBase + 8 * j) (8 * (r - j)) =
        ((ctrlBase + 8 * j ↦ 0) * (ctrlBase + 8 * j + 1 ↦ 0) * (ctrlBase + 8 * j + 2 ↦ 0) *
         Assn.free (ctrlBase + 8 * j + 3) 5) *
        Assn.free (ctrlBase + 8 * (j + 1)) (8 * (r - (j + 1))) := by
      rw [show 8 * (r - j) = 8 + 8 * (r - (j + 1)) by omega, Assn.free_add',
        show ctrlBase + 8 * j + 8 = ctrlBase + 8 * (j + 1) by omega]
      congr 1
      have h3 := free_split (a := ctrlBase + 8 * j) (k := 3) (n := 8) (by omega)
      have h3' : Assn.free (ctrlBase + 8 * j) 3 =
          (ctrlBase + 8 * j ↦ 0) * (ctrlBase + 8 * j + 1 ↦ 0) * (ctrlBase + 8 * j + 2 ↦ 0) := by
        simp [Assn.free, Assn.list_cons, Assn.list_nil, mul_assoc]
      rw [h3'] at h3; simpa using h3
    have hcopy_split : Assn.free (copyBase + j * stride) ((r - j) * stride) =
        Assn.free (copyBase + j * stride) stride *
        Assn.free (copyBase + (j + 1) * stride) ((r - (j + 1)) * stride) := by
      have h1 : (r - j) * stride = stride + (r - (j + 1)) * stride := by
        rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
      rw [h1, Assn.free_add']
      congr 1
      rw [Nat.add_assoc, show j * stride + stride = (j + 1) * stride by rw [Nat.add_mul, Nat.one_mul]]
    sep_apply hctrl_split.le
    sep_apply hcopy_split.le
    set cb := copyBlockAddr copyBase D.n D.m D.Δ j
    have hcb_def : copyBase + j * stride = cb := rfl
    rw [hcb_def]
    sep_apply (free_copyBlock_split cb D.n D.m D.Δ).le
    have hjm_lt : j * maxDraws < 2 ^ w := by
      have h1 : j * maxDraws ≤ r * maxDraws := Nat.mul_le_mul_right _ (by omega)
      have h2 : parCtrlBase hdr D.n D.m D.Δ < 2 ^ w := by omega
      unfold parCtrlBase parTapeBase at h2
      change j * maxDraws ≤ parCopies D.n * parMaxDraws D.m D.Δ at h1
      omega
    have hcb_end : cb + stride ≤ 2 ^ w := by
      have h1 : (j + 1) * stride ≤ r * stride := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      change copyBase + j * stride + stride ≤ 2 ^ w
      omega
    have hcb_bounds : cb + 12 + D.n + D.m + 4 * B + 4 ≤ 2 ^ w := by
      have hstr_eq : stride = 2 * D.n + 28 * D.m + 4 * B + 20 := rfl
      omega
    sep_step; subst hctrl
    sep_step; sep_step
    sep_step
    have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
    sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
    subst hinPhiC hphiArr hbufU hbufV htmp4
    sep_step from (⟨D.n, D.m, copyBlockCfg cb D.n D.m D.Δ, D.G, B⟩ : Alg1InitHdrData)
    have hctrl_fold :
        (ctrlBase + 8 * j ↦ 0) * (ctrlBase + 8 * j + 1 ↦ 1) *
        (ctrlBase + 8 * j + 2 ↦ j * maxDraws) * Assn.free (ctrlBase + 8 * j + 3) 5 =
        Assn.list (ctrlBase + 8 * j) [0, 1, j * maxDraws, 0, 0, 0, 0, 0] := by
      simp [Assn.free, Assn.list_cons, Assn.list_nil, mul_assoc, Nat.add_assoc]
    have hslot_j :
        Assn.list (ctrlBase + 8 * j) [0, 1, j * maxDraws, 0, 0, 0, 0, 0] *
        alg1CopyMem cb (copyBlockCfg cb D.n D.m D.Δ) D.G [] [] B 0 *
        Assn.free (copyBlockVNode cb D.n D.m D.Δ) D.n *
        Assn.free (copyBlockForScr cb D.n D.m D.Δ) (alg1ForScratchSize D.m) =
        copySlotMem ctrlBase copyBase D.n D.m D.Δ j (initSlots j) := by
      unfold copySlotMem copySlotCtrlList copySlotForMem initSlots CopySlotState.init CopyPhase.code
      simp only [mul_assoc]; rfl
    have hsnoc : copySlots ctrlBase copyBase D.n D.m D.Δ initSlots j *
        copySlotMem ctrlBase copyBase D.n D.m D.Δ j (initSlots j) =
        copySlots ctrlBase copyBase D.n D.m D.Δ initSlots (j + 1) := by
      unfold copySlots
      simpa [Nat.zero_add] using
        (copySlotsRange_snoc ctrlBase copyBase D.n D.m D.Δ initSlots 0 j).symm
    rw [← hsnoc, ← hslot_j, ← hctrl_fold]
    sep_entail
  · have hzero1 : Assn.free (ctrlBase + 8 * r) (8 * (r - r)) = 1 := by simp [Assn.free]
    have hzero2 : Assn.free (copyBase + r * stride) ((r - r) * stride) = 1 := by simp [Assn.free]
    sep_apply hzero1.le
    sep_apply hzero2.le
    sep_run
  · simp only [Nat.zero_mul, Nat.add_zero, Nat.sub_zero, copySlots, copySlotsRange]
    sep_entail

/-- Query two least-common colors `(α, β)` via `fTwoLeast`, copy their base color classes into
`parBaseAB scrPtr = scrPtr + 20`, and write `scrPtr[0..4] = [α, β, baseAB, kBaseA, kBaseAB]`.
Here `bipBaseTwoLeastCommon` uses `colorCount` (`ds.tex:18`, footnote, `O(1)` per update) in place
of the balanced search tree of `bipartite.tex:35` (see `README.md`, "Cited results"). -/
wram_def lemma32ParPrepAB (fTwoLeast fCCCopy : ℕ) (bh, scrPtr) {
  r0 := fTwoLeast(bh, scrPtr)
  α := mem[scrPtr]
  β := mem[scrPtr + 1]
  baseAB := scrPtr + 20
  kBaseA := fCCCopy(bh, α, baseAB)
  kBaseB := fCCCopy(bh, β, baseAB + kBaseA)
  mem[scrPtr + 2] := baseAB
  mem[scrPtr + 3] := kBaseA
  mem[scrPtr + 4] := kBaseA + kBaseB
  return 0
}

/-- Input data for `lemma32ParPrepAB`. -/
structure Lemma32ParPrepABData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ

def lemma32ParPrepABSpec (w : ℕ) : Spec Lemma32ParPrepABData where
  pre D args := ⨆ (bh : ℕ) (scrPtr : ℕ),
    ⌜args = [bh, scrPtr] ∧ 2 ≤ D.cfg.Δ ∧ D.cfg.Δ ≤ D.cfg.m ∧
      scrPtr + 20 + D.cfg.m < 2 ^ w ∧ 20 < 2 ^ w⌝ *
    bipBase bh D.cfg D.G D.χ_base *
    Assn.free scrPtr 5 *
    Assn.free (parBaseAB scrPtr) D.cfg.m
  post D args ret := ⨆ (bh : ℕ) (scrPtr : ℕ) (α : ℕ) (β : ℕ) (kBaseA : ℕ) (baseABL : List ℕ),
    ⌜args = [bh, scrPtr] ∧ ret = 0 ∧
      D.G.IsTwoLeastCommon D.cfg.Δ D.χ_base α β ∧
      BaseABSpec D.G D.χ_base α β kBaseA baseABL ∧
      baseABL.length ≤ 2 * D.cfg.m / D.cfg.Δ ∧
      baseABL.length ≤ D.cfg.m⌝ *
    bipBase bh D.cfg D.G D.χ_base *
    Assn.list scrPtr [α, β, parBaseAB scrPtr, kBaseA, baseABL.length] *
    Assn.list (parBaseAB scrPtr) baseABL *
    Assn.free (parBaseAB scrPtr + baseABL.length) (D.cfg.m - baseABL.length)

/-- Compute batch layout parameters and write header words `scrPtr[5..19]`. -/
wram_def lemma32ParWriteHdr (fLog2 fMask : ℕ) (n, m, Δ, lenU, scrPtr) {
  lg := fLog2(n)
  r := 3 * lg
  B := 68 * m / Δ + 1
  maxDraws := 8 * (B + 1)
  cap := 32 * B
  mask := fMask(lenU)
  tapeBase := scrPtr + 20 + m
  ctrlBase := tapeBase + r * maxDraws
  copyBase := ctrlBase + 8 * r
  copyStride := 2 * n + 28 * m + 4 * B + 20
  baseV := copyBase + r * copyStride
  viewStride := n * Δ + 2 * n + m + 13 * cap + 18
  mem[scrPtr + 5] := n
  mem[scrPtr + 6] := m
  mem[scrPtr + 7] := Δ
  mem[scrPtr + 8] := r
  mem[scrPtr + 9] := B
  mem[scrPtr + 10] := maxDraws
  mem[scrPtr + 11] := lenU
  mem[scrPtr + 12] := mask
  mem[scrPtr + 13] := tapeBase
  mem[scrPtr + 14] := ctrlBase
  mem[scrPtr + 15] := copyBase
  mem[scrPtr + 16] := copyStride
  mem[scrPtr + 17] := baseV
  mem[scrPtr + 18] := viewStride
  mem[scrPtr + 19] := cap
  return 0
}

structure Lemma32ParWriteHdrData where
  n : ℕ
  m : ℕ
  Δ : ℕ
  lenU : ℕ

def lemma32ParWriteHdrSpec (w : ℕ) : Spec Lemma32ParWriteHdrData where
  pre D args := ⨆ (scrPtr : ℕ),
    ⌜args = [D.n, D.m, D.Δ, D.lenU, scrPtr] ∧
      2 ≤ D.Δ ∧ D.Δ ≤ D.m ∧ 1 ≤ D.lenU ∧ D.lenU ≤ D.m ∧
      lemma32ParWordBound D.n D.m D.Δ < 2 ^ w ∧
      scrPtr + lemma32ParScratchSize D.n D.m D.Δ ≤ 2 ^ w⌝ *
    Assn.free (scrPtr + 5) 15
  post D args ret := ⨆ (scrPtr : ℕ),
    ⌜args = [D.n, D.m, D.Δ, D.lenU, scrPtr] ∧ ret = 0⌝ *
    Assn.list (scrPtr + 5)
      [D.n, D.m, D.Δ, parCopies D.n, parBudget D.m D.Δ,
       parMaxDraws D.m D.Δ, D.lenU, 2 ^ ceilLog2 D.lenU - 1,
       parTapeBase scrPtr D.m, parCtrlBase scrPtr D.n D.m D.Δ,
       parCopyBase scrPtr D.n D.m D.Δ, copyBlockStride D.n D.m D.Δ,
       parBaseV scrPtr D.n D.m D.Δ,
       bipViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ), parViewCap D.m D.Δ]

/-- Prepare one parallel batch of Lemma 3.2:
1. Extract two least-common colors `(α, β)` and copy base color classes (`fPrepAB`).
2. Compute batch parameters and write header words `scrPtr[5..19]` (`fWriteHdr`).
3. Freeze `bipBase`, initialize all `r` parallel `bipView`s (`fViewsInit`), and initialize all
   `r` copy slots (`fInitSlots`). -/
wram_def lemma32ParPrep (fPrepAB fWriteHdr fViewsInit fInitSlots : ℕ) (bh, lenU, scrPtr) {
  n := mem[bh]
  m := mem[bh + 1]
  Δ := mem[bh + 2]
  r0 := fPrepAB(bh, scrPtr)
  r0 := fWriteHdr(n, m, Δ, lenU, scrPtr)
  r := mem[scrPtr + 8]
  baseV := mem[scrPtr + 17]
  cap := mem[scrPtr + 19]
  r0 := fViewsInit(baseV, r, n, m, Δ, cap)
  r0 := fInitSlots(scrPtr)
  return 0
}

/-- Input data for `lemma32ParPrep`. -/
structure Lemma32ParPrepData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  lenU : ℕ

/-- Specification of `lemma32ParPrep`: initializes header, `baseAB`, frozen `bipBase`, `r` views,
and `r` copy slots, keeping `tape` free for `fillRandTape`, in `O(r + m / Δ + 1)` steps. -/
def lemma32ParPrepSpec (w : ℕ) : Spec Lemma32ParPrepData where
  pre D args := ⨆ (bh : ℕ) (scrPtr : ℕ),
    ⌜args = [bh, D.lenU, scrPtr] ∧
      2 ≤ D.cfg.Δ ∧ D.cfg.Δ ≤ D.cfg.m ∧
      1 ≤ D.lenU ∧ D.lenU ≤ D.cfg.m ∧
      lemma32ParWordBound D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w⌝ *
    bipBase bh D.cfg D.G D.χ_base *
    Assn.free scrPtr (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ)
  post D args ret := ⨆ (bh : ℕ) (scrPtr : ℕ) (α : ℕ) (β : ℕ)
      (kBaseA : ℕ) (baseABL : List ℕ) (missL0 : ℕ → List ℕ),
    ⌜args = [bh, D.lenU, scrPtr] ∧ ret = 0 ∧
      D.G.IsTwoLeastCommon D.cfg.Δ D.χ_base α β ∧
      BaseABSpec D.G D.χ_base α β kBaseA baseABL ∧
      baseABL.length ≤ 2 * D.cfg.m / D.cfg.Δ ∧
      baseABL.length ≤ D.cfg.m⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base missL0 *
    Assn.list scrPtr (parBatchHdr scrPtr D.cfg.n D.cfg.m D.cfg.Δ D.lenU
      (2 ^ ceilLog2 D.lenU - 1) α β kBaseA baseABL.length) *
    Assn.list (parBaseAB scrPtr) baseABL *
    Assn.free (parBaseAB scrPtr + baseABL.length) (D.cfg.m - baseABL.length) *
    Assn.free (parTapeBase scrPtr D.cfg.m) (parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ) *
    copySlots (parCtrlBase scrPtr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase scrPtr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ
      (fun j => CopySlotState.init D.G D.cfg.Δ α β j) (parCopies D.cfg.n) *
    bipViews (parBaseV scrPtr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base missL0 (fun _ => D.χ_base) (fun _ => 0) (parCopies D.cfg.n)

private theorem twoLeastCommon_sum_le {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    {χ : Fin m → Option ℕ} (huniv : G.edges = Finset.univ)
    (h2lc : G.IsTwoLeastCommon Δ χ α β) :
    G.colorCount χ α + G.colorCount χ β ≤ 2 * m / Δ ∧
    G.colorCount χ α + G.colorCount χ β ≤ m := by
  have h1 := h2lc.mul_sum_le
  have hed : G.edges.card = m := by rw [huniv, Finset.card_univ, Fintype.card_fin]
  rw [hed] at h1
  have hΔ2 : 2 ≤ Δ := by
    have hsub : ({α, β} : Finset ℕ) ⊆ Finset.Icc 1 Δ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> [exact h2lc.1; exact h2lc.2.1]
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair h2lc.2.2.1] at hc
    simp at hc; exact hc
  have hdiv : G.colorCount χ α + G.colorCount χ β ≤ 2 * m / Δ :=
    (Nat.le_div_iff_mul_le (by omega)).mpr (by rw [Nat.mul_comm]; exact h1)
  have hle_m : 2 * m / Δ ≤ m := by
    have : 2 * m / Δ ≤ 2 * m / 2 := Nat.div_le_div_left hΔ2 (by omega)
    omega
  exact ⟨hdiv, le_trans hdiv hle_m⟩

private theorem free5_split_cells (a : ℕ) :
    Assn.free a 5 = (a ↦ 0) * (a + 1 ↦ 0) * (a + 2 ↦ 0) * (a + 3 ↦ 0) * (a + 4 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, mul_assoc, Nat.add_assoc]

private theorem cells5_eq_list (a v0 v1 v2 v3 v4 : ℕ) :
    (a ↦ v0) * (a + 1 ↦ v1) * (a + 2 ↦ v2) * (a + 3 ↦ v3) * (a + 4 ↦ v4) =
    Assn.list a [v0, v1, v2, v3, v4] := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]

private theorem free15_split_cells (a : ℕ) :
    Assn.free (a + 5) 15 =
      (a + 5 ↦ 0) * (a + 6 ↦ 0) * (a + 7 ↦ 0) * (a + 8 ↦ 0) * (a + 9 ↦ 0) *
      (a + 10 ↦ 0) * (a + 11 ↦ 0) * (a + 12 ↦ 0) * (a + 13 ↦ 0) * (a + 14 ↦ 0) *
      (a + 15 ↦ 0) * (a + 16 ↦ 0) * (a + 17 ↦ 0) * (a + 18 ↦ 0) * (a + 19 ↦ 0) := by
  simp only [Assn.free, List.replicate_succ, List.replicate_zero, Assn.list_cons, Assn.list_nil,
    mul_one, mul_assoc, Nat.add_assoc]

private theorem cells15_eq_list (a v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 : ℕ) :
    (a + 5 ↦ v5) * (a + 6 ↦ v6) * (a + 7 ↦ v7) * (a + 8 ↦ v8) * (a + 9 ↦ v9) *
    (a + 10 ↦ v10) * (a + 11 ↦ v11) * (a + 12 ↦ v12) * (a + 13 ↦ v13) * (a + 14 ↦ v14) *
    (a + 15 ↦ v15) * (a + 16 ↦ v16) * (a + 17 ↦ v17) * (a + 18 ↦ v18) * (a + 19 ↦ v19) =
    Assn.list (a + 5) [v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19] := by
  simp only [Assn.list_cons, Assn.list_nil, mul_one, mul_assoc, Nat.add_assoc]

theorem lemma32ParPrepAB_meets {w : ℕ} {p : Program} {f fTwoLeast fCCCopy K2L KCC : ℕ}
    (hp : p.procs[f]? = some (lemma32ParPrepAB fTwoLeast fCCCopy))
    (h2L : Meets w p fTwoLeast (bipBaseTwoLeastCommonSpec.withCost fun _ _ => K2L))
    (hCC : Meets w p fCCCopy (bipBaseColorClassCopySpec.withCost fun x _ =>
      KCC * (x.2.1.colorCount x.2.2.1 x.2.2.2.1 + 1))) :
    Meets w p f ((lemma32ParPrepABSpec w).withCost fun D _ =>
      4 * KCC * (D.cfg.m / D.cfg.Δ + 1) + K2L + 120) := by
  sep_enter D with hΔ2 hΔm hscr_ab h20w
  sep_words
  have huniv : D.G.edges = Finset.univ := ‹D.G.edges = Finset.univ›
  sep_apply (free5_split_cells scrPtr).le
  sep_step from (⟨D.cfg, D.G, D.χ_base, 0, 0⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × ℕ)
    with h2lc
  have hα_in : α ∈ Finset.Icc 1 D.cfg.Δ := h2lc.1
  have hβ_in : β ∈ Finset.Icc 1 D.cfg.Δ := h2lc.2.1
  have hαβ : α ≠ β := h2lc.2.2.1
  obtain ⟨hcc_div, hcc_le_m⟩ := twoLeastCommon_sum_le huniv h2lc
  sep_step; sep_step; sep_step
  have hbaseAB_list : Assn.free (parBaseAB scrPtr) D.cfg.m =
      Assn.list (scrPtr + 20) (List.replicate D.cfg.m 0) := rfl
  sep_apply hbaseAB_list.le
  sep_step from (⟨D.cfg, D.G, D.χ_base, α, List.replicate D.cfg.m 0⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × List ℕ)
    with hesANd hesAMem hesASurj hesAL hkAL
  have hdropA : Assn.list (scrPtr + 20) (es ++ (List.replicate D.cfg.m 0).drop kBaseA) =
      Assn.list (parBaseAB scrPtr) es *
      Assn.list (scrPtr + 20 + kBaseA) (List.replicate (D.cfg.m - kBaseA) 0) := by
    rw [Assn.list_append, hesAL, hkAL, List.drop_replicate]; rfl
  sep_apply hdropA.le
  sep_step from (⟨D.cfg, D.G, D.χ_base, β, List.replicate (D.cfg.m - kBaseA) 0⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) × ℕ × List ℕ)
    with hesBNd hesBMem hesBSurj hesBL hkBL
  have hdropB : Assn.list (parBaseAB scrPtr) es *
      Assn.list (scrPtr + 20 + kBaseA) (es_1 ++ (List.replicate (D.cfg.m - kBaseA) 0).drop kBaseB) =
      Assn.list (parBaseAB scrPtr) (es ++ es_1) *
      Assn.free (parBaseAB scrPtr + (es ++ es_1).length) (D.cfg.m - (es ++ es_1).length) := by
    change Assn.list (parBaseAB scrPtr) es *
      Assn.list (parBaseAB scrPtr + kBaseA) (es_1 ++ (List.replicate (D.cfg.m - kBaseA) 0).drop kBaseB) = _
    rw [Assn.list_append, List.drop_replicate, ← mul_assoc, hkAL, ← hesAL, ← Assn.list_append]
    simp only [Assn.free, List.length_append, hesAL, hesBL, hkBL, Nat.add_assoc, Nat.sub_sub]
  sep_apply hdropB.le
  set baseABL := es ++ es_1
  have hbaseABL_len : baseABL.length = kBaseA + kBaseB := by
    simp [baseABL, hesAL, hesBL, hkAL, hkBL]
  have hBaseAB : BaseABSpec D.G D.χ_base α β kBaseA baseABL := by
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩
    · refine List.nodup_append.mpr ⟨hesANd, hesBNd, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨he1, h1⟩ := hesAMem x hx
      obtain ⟨he2, h2⟩ := hesBMem x hy
      have hfin : (⟨x, he1⟩ : Fin D.cfg.m) = ⟨x, he2⟩ := rfl
      rw [hfin, h2] at h1
      exact hαβ (Option.some.inj h1).symm
    · intro i hi
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
      exact hesAMem _ (List.getElem_mem _)
    · intro i hi1 hi2
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
      exact hesBMem _ (List.getElem_mem _)
    · intro e hαe
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp (hesASurj e hαe)
      refine ⟨i, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by omega)]
      exact hget
    · intro e hβe
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp (hesBSurj e hβe)
      refine ⟨kBaseA + j, by omega, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_right (by omega)]
      simpa [hesAL, hkAL] using hget
  sep_step; sep_step; sep_step
  have hfold : (scrPtr ↦ α) * (scrPtr + 1 ↦ β) * (scrPtr + 2 ↦ scrPtr + 20) *
      (scrPtr + 3 ↦ kBaseA) * (scrPtr + 4 ↦ kBaseA + kBaseB) =
      Assn.list scrPtr [α, β, parBaseAB scrPtr, kBaseA, baseABL.length] := by
    rw [hbaseABL_len]; exact cells5_eq_list scrPtr ..
  sep_apply hfold.le
  sep_run
  have hKCC_bound : KCC * (D.G.colorCount D.χ_base α + 1) + KCC * (D.G.colorCount D.χ_base β + 1) ≤
      4 * KCC * (D.cfg.m / D.cfg.Δ + 1) := by
    have h1 : D.G.colorCount D.χ_base α + D.G.colorCount D.χ_base β ≤ 2 * (D.cfg.m / D.cfg.Δ + 1) := by
      have hdiv_le : 2 * D.cfg.m / D.cfg.Δ ≤ 2 * (D.cfg.m / D.cfg.Δ) + 1 := by
        have := Nat.div_add_mod D.cfg.m D.cfg.Δ
        have hmod := Nat.mod_lt D.cfg.m (by omega : 0 < D.cfg.Δ)
        have hmul : 2 * D.cfg.m < D.cfg.Δ * (2 * (D.cfg.m / D.cfg.Δ) + 2) := by nlinarith
        exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith))
      omega
    calc KCC * (D.G.colorCount D.χ_base α + 1) + KCC * (D.G.colorCount D.χ_base β + 1)
        = KCC * (D.G.colorCount D.χ_base α + D.G.colorCount D.χ_base β + 2) := by ring
      _ ≤ KCC * (4 * (D.cfg.m / D.cfg.Δ + 1)) := Nat.mul_le_mul_left KCC (by linarith [h1, Nat.zero_le (D.cfg.m / D.cfg.Δ)])
      _ = 4 * KCC * (D.cfg.m / D.cfg.Δ + 1) := by ring
  push_cast at hKCC_bound ⊢
  linarith only [hKCC_bound]

theorem lemma32ParWriteHdr_meets {w : ℕ} {p : Program} {f fLog2 fMask : ℕ}
    (hp : p.procs[f]? = some (lemma32ParWriteHdr fLog2 fMask))
    (hLog : Meets w p fLog2 ((parLog2Max2Plus1Spec w).withCost fun n _ =>
      25 * (Nat.log 2 (max n 2) + 1) + 40))
    (hMask : Meets w p fMask ((parCeilPow2MaskSpec w).withCost fun k _ =>
      25 * (ceilLog2 k + 1) + 30)) :
    Meets w p f ((lemma32ParWriteHdrSpec w).withCost fun D _ =>
      10 * parCopies D.n + 25 * (ceilLog2 D.lenU + 1) + 270) := by
  sep_enter D with hΔ2 hΔm hlenU1 hlenUm hwb hscr_end
  sep_words
  have h256 : 256 < 2 ^ w := by unfold lemma32ParWordBound at hwb; omega
  have h2lenU : 2 * D.lenU < 2 ^ w := by unfold lemma32ParWordBound at hwb; nlinarith
  have h68m : 68 * D.m < 2 ^ w := by unfold lemma32ParWordBound at hwb; nlinarith
  have hr_ge : 6 ≤ parCopies D.n := parCopies_ge_six D.n
  have hscr_end' : scrPtr + (20 + D.m +
      parCopies D.n * parMaxDraws D.m D.Δ + 8 * parCopies D.n +
      parCopies D.n * copyBlockStride D.n D.m D.Δ +
      bipMultiViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) (parCopies D.n)) ≤ 2 ^ w := hscr_end
  have hmv_pos : 1 ≤ bipMultiViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) (parCopies D.n) := by
    unfold bipMultiViewSpace bipViewSpace
    have h1 := Nat.mul_le_mul hr_ge (show 18 ≤ D.n * D.Δ + 2 * D.n + D.m +
      13 * parViewCap D.m D.Δ + 18 by omega)
    omega
  have hcopyStride_lt : copyBlockStride D.n D.m D.Δ < 2 ^ w := by
    have h1 : 1 * copyBlockStride D.n D.m D.Δ ≤ parCopies D.n * copyBlockStride D.n D.m D.Δ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hviewStride_lt : bipViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) < 2 ^ w := by
    have h1 : 1 * bipViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) ≤
        bipMultiViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) (parCopies D.n) := by
      unfold bipMultiViewSpace; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hmaxDraws_lt : parMaxDraws D.m D.Δ < 2 ^ w := by
    have h1 : 1 * parMaxDraws D.m D.Δ ≤ parCopies D.n * parMaxDraws D.m D.Δ :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hcap_lt : parViewCap D.m D.Δ < 2 ^ w := by unfold bipViewSpace at hviewStride_lt; omega
  have hB_lt : parBudget D.m D.Δ < 2 ^ w := by unfold parViewCap at hcap_lt; omega
  have hr_lt : parCopies D.n < 2 ^ w := by omega
  have htapeBase_lt : parTapeBase scrPtr D.m < 2 ^ w := by unfold parTapeBase; omega
  have hctrlBase_lt : parCtrlBase scrPtr D.n D.m D.Δ < 2 ^ w := by unfold parCtrlBase parTapeBase; omega
  have hcopyBase_lt : parCopyBase scrPtr D.n D.m D.Δ < 2 ^ w := by unfold parCopyBase parCtrlBase parTapeBase; omega
  have hbaseV_lt : parBaseV scrPtr D.n D.m D.Δ < 2 ^ w := by unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
  have h3lg_lt : 3 * (Nat.log 2 (max D.n 2) + 1) < 2 ^ w := hr_lt
  have h68div_lt : 68 * D.m / D.Δ + 1 < 2 ^ w := hB_lt
  have h8B1_lt : 8 * (parBudget D.m D.Δ + 1) < 2 ^ w := hmaxDraws_lt
  have h32B_lt : 32 * parBudget D.m D.Δ < 2 ^ w := hcap_lt
  have hscr20m_lt : scrPtr + 20 + D.m < 2 ^ w := htapeBase_lt
  have hctrl_w : parTapeBase scrPtr D.m + parCopies D.n * parMaxDraws D.m D.Δ < 2 ^ w := hctrlBase_lt
  have hcopy_w : parCtrlBase scrPtr D.n D.m D.Δ + 8 * parCopies D.n < 2 ^ w := hcopyBase_lt
  have hcs_w : 2 * D.n + 28 * D.m + 4 * parBudget D.m D.Δ + 20 < 2 ^ w := hcopyStride_lt
  have hbv_w : parCopyBase scrPtr D.n D.m D.Δ + parCopies D.n * copyBlockStride D.n D.m D.Δ < 2 ^ w := hbaseV_lt
  have hvs_w : D.n * D.Δ + 2 * D.n + D.m + 13 * parViewCap D.m D.Δ + 18 < 2 ^ w := hviewStride_lt
  sep_apply (free15_split_cells scrPtr).le
  sep_step from D.n with hlg; subst hlg
  sep_step; have hr_eq : r = parCopies D.n := hr; clear hr; subst hr_eq
  sep_step; have hB_eq : B = parBudget D.m D.Δ := hB; clear hB; subst hB_eq
  sep_step; have hmd_eq : maxDraws = parMaxDraws D.m D.Δ := hmaxDraws; clear hmaxDraws; subst hmd_eq
  sep_step; have hcap_eq : cap = parViewCap D.m D.Δ := hcap; clear hcap; subst hcap_eq
  sep_step from D.lenU with hmask_eq; subst hmask_eq
  sep_step; have htb_eq : tapeBase = parTapeBase scrPtr D.m := htapeBase; clear htapeBase; subst htb_eq
  sep_step; have hcb_eq : ctrlBase = parCtrlBase scrPtr D.n D.m D.Δ := hctrlBase; clear hctrlBase; subst hcb_eq
  sep_step; have hcp_eq : copyBase = parCopyBase scrPtr D.n D.m D.Δ := hcopyBase; clear hcopyBase; subst hcp_eq
  sep_step; have hcs_eq : copyStride = copyBlockStride D.n D.m D.Δ := hcopyStride; clear hcopyStride; subst hcs_eq
  sep_step; have hbv_eq : baseV = parBaseV scrPtr D.n D.m D.Δ := hbaseV; clear hbaseV; subst hbv_eq
  sep_step; have hvs_eq : viewStride = bipViewSpace D.n D.m D.Δ (parViewCap D.m D.Δ) := hviewStride
  clear hviewStride; subst hvs_eq
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_apply (cells15_eq_list scrPtr ..).le
  sep_run
  have hlog_le : 25 * (Nat.log 2 (max D.n 2) + 1) ≤ 10 * parCopies D.n := by unfold parCopies; omega
  push_cast at hlog_le ⊢
  linarith only [hlog_le]

theorem lemma32ParPrep_meets {w : ℕ} {p : Program}
    {f fPrepAB fWriteHdr fViewsInit fInitSlots KAB KVI KIS : ℕ}
    (hp : p.procs[f]? = some (lemma32ParPrep fPrepAB fWriteHdr fViewsInit fInitSlots))
    (hAB : Meets w p fPrepAB ((lemma32ParPrepABSpec w).withCost fun D _ =>
      KAB * (D.cfg.m / D.cfg.Δ + 1)))
    (hWH : Meets w p fWriteHdr ((lemma32ParWriteHdrSpec w).withCost fun D _ =>
      10 * parCopies D.n + 25 * (ceilLog2 D.lenU + 1) + 270))
    (hVI : Meets w p fViewsInit (bipViewsInitAllSpec.withCost fun x _ =>
      KVI * (x.2.2.2.2.2 + 1)))
    (hIS : Meets w p fInitSlots (lemma32ParInitSlotsSpec.withCost fun D _ =>
      KIS * (parCopies D.n + 1))) :
    Meets w p f ((lemma32ParPrepSpec w).withCost fun D _ =>
      (KVI + KIS + 10) * (parCopies D.cfg.n + 1) +
      KAB * (D.cfg.m / D.cfg.Δ + 1) +
      25 * (ceilLog2 D.lenU + 1) + 400) := by
  sep_enter D with hΔ2 hΔm hlenU1 hlenUm hwb
  have hscr_list : Assn.free scrPtr (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ) =
      Assn.list scrPtr (List.replicate (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ) 0) := rfl
  sep_apply hscr_list.le
  sep_words
  have hscr_end : scrPtr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w := by
    have hne : List.replicate (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ) 0 ≠ [] := by
      simp [lemma32ParScratchSize]
    have := ‹List.replicate (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ) 0 ≠ [] →
      scrPtr + (List.replicate (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ) 0).length ≤ 2 ^ w› hne
    simpa only [List.length_replicate] using this
  sep_apply hscr_list.symm.le
  have h256 : 256 < 2 ^ w := by unfold lemma32ParWordBound at hwb; omega
  have hr_ge : 6 ≤ parCopies D.cfg.n := parCopies_ge_six D.cfg.n
  have hscr_ab : scrPtr + 20 + D.cfg.m < 2 ^ w := by
    unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end; omega
  have hcap_pos : 1 ≤ parViewCap D.cfg.m D.cfg.Δ := parViewCap_pos D.cfg.m D.cfg.Δ
  have hbaseV_pos : 0 < parBaseV scrPtr D.cfg.n D.cfg.m D.cfg.Δ :=
    parBaseV_pos scrPtr D.cfg.n D.cfg.m D.cfg.Δ
  -- Read `n, m, Δ` from `bipBase`
  sep_apply (bipBase_eq bh D.cfg D.G D.χ_base).le
  have hBinv := ‹BipBaseInv D.cfg D.G D.χ_base _ _ _ _ _ _ _ _›
  sep_step; sep_step; sep_step
  subst hn hm hΔ
  sep_apply (bipBase_intro (h := bh) hBinv)
  -- Split scratch into 6 regions and `scrPtr[0..19]` into `5 + 15`
  sep_apply (lemma32ParScratch_split scrPtr D.cfg.n D.cfg.m D.cfg.Δ).le
  have h20_split : Assn.free scrPtr 20 = Assn.free scrPtr 5 * Assn.free (scrPtr + 5) 15 := by
    simpa using free_split (a := scrPtr) (k := 5) (n := 20) (by omega)
  sep_apply h20_split.le
  -- Call `fPrepAB` and `fWriteHdr`, then rejoin `parBatchHdr`!
  sep_step from (⟨D.cfg, D.G, D.χ_base⟩ : Lemma32ParPrepABData)
    with h2lc hBaseAB hlen_div hlen_m
  sep_step from (⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.lenU⟩ : Lemma32ParWriteHdrData)
  sep_apply (parBatchHdr_split_abInfo scrPtr D.cfg.n D.cfg.m D.cfg.Δ D.lenU
    (2 ^ ceilLog2 D.lenU - 1) α β kBaseA baseABL.length).symm.le
  have hhdr_len : (parBatchHdr scrPtr D.cfg.n D.cfg.m D.cfg.Δ D.lenU
      (2 ^ ceilLog2 D.lenU - 1) α β kBaseA baseABL.length).length = 20 := rfl
  -- Read `r, baseV, cap` from `scrPtr`
  sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hr hbaseV hcap
  subst hr hbaseV hcap
  -- Ghost-freeze `bipBase`, initialize views and copy slots!
  sep_apply (bipBase_freeze bh D.cfg D.G D.χ_base)
  sep_step from (⟨D.cfg, D.G, D.χ_base, missL0, parViewCap D.cfg.m D.cfg.Δ, parCopies D.cfg.n⟩ :
      Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
        (ℕ → List ℕ) × ℕ × ℕ)
  sep_step from (⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.G, D.lenU, 2 ^ ceilLog2 D.lenU - 1,
      α, β, kBaseA, baseABL.length⟩ : Lemma32ParInitSlotsData)
  sep_run

end Sec3

end Vizing
