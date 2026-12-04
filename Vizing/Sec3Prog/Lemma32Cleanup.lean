module

public import Vizing.Sec3Prog.Lemma32Layout
public import Vizing.Sec3Prog.Alg1ForViewFinish

/-!
# Parallel Lemma 3.2 batch cleanup (`Lemma32Cleanup`)

Clean teardown after the interleaved parallel batch scheduler returns `win ≤ r`:

1. `lemma32ParWriteWinner`: if `win < r`, runs `alg1ForViewWriteBack` on copy `win` to transfer its
   final `PathUF` coloring `L_win.fSt.χ` into view `win` (`numSets' ≤ numSets + 4 * K ≤ 32 * B`).
2. `lemma32ParFreeCopies`: while `bipBaseFrozen` is still frozen, iterates `j = 0 .. r - 1`,
   calling `alg1ForViewClear` on any copy in `.forPhase`, then `alg1ClearCopyState`,
   `alg1FreeCopyHdr`, and `alg1ZeroPrefix` on `ctrl_j`, restoring
   `Assn.free ctrlBase (8 * r) * Assn.free copyBase (r * copyStride)`.
3. `lemma32ParTeardown`: commits view `win` via `bipViewsCommitWinner` (if `win < r`) or unfreezes
   `bipBase` and discards all `r` views via `bipViewsDiscardRange` (if `win = r`), then zeroes
   `baseAB`, `tapeBase`, and the 20-word batch header via `alg1ZeroPrefix`, rejoining the entire
   scratch buffer `Assn.free hdr (lemma32ParScratchSize n m Δ)`.
4. `lemma32ParCleanup`: sequences the three steps above in `O(r * (m / Δ + 1))` total steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

/-! ### 1. Structural validity predicate for cleanup across all `r` slots -/

theorem copySlotCtrlList_zero {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (S : CopySlotState G Δ α β) :
    (copySlotCtrlList S)[0]'(by rw [length_copySlotCtrlList]; omega) = S.phase.code := by
  rcases S with ⟨ph, cl, dp, phiL, cL, rc, tr, td, fl⟩
  cases fl <;> rfl

/-- Structural invariants needed on copy `j` to clean up its `PathUF`, `alg1CopyMem`, and `bipView`. -/
structure CopySlotCleanValid {n m Δ α β : ℕ} {G : EdgeGraph (Fin n) (Fin m)}
    (U : Finset (Fin m)) (S : CopySlotState G Δ α β) (ns : ℕ) : Prop where
  phi_sub_U : ∀ e ∈ S.phiL, e ∈ U
  pc_le : S.phiL.length + S.cL.length ≤ parBudget m Δ
  ns_le : ns ≤ parViewCap m Δ
  for_iff : match S.phase, S.forLive with
    | .forPhase, some L => ForViewClearValid L ∧ L.M.K ≤ 6 * parBudget m Δ
    | .forPhase, none => False
    | _, some _ => False
    | _, none => True

theorem bipViewsRange_congr {baseV : ℕ} {cfg : BipBaseCfg} {cap : ℕ}
    {G : EdgeGraph (Fin cfg.n) (Fin cfg.m)} {χ_base : Fin cfg.m → Option ℕ}
    {missL0 : ℕ → List ℕ} {χs χs' : ℕ → Fin cfg.m → Option ℕ} {ns ns' : ℕ → ℕ}
    {lo len : ℕ}
    (hχ : ∀ j, lo ≤ j → j < lo + len → χs j = χs' j)
    (hns : ∀ j, lo ≤ j → j < lo + len → ns j = ns' j) :
    bipViewsRange baseV cfg cap G χ_base missL0 χs ns lo len =
      bipViewsRange baseV cfg cap G χ_base missL0 χs' ns' lo len := by
  induction len generalizing lo with
  | zero => rfl
  | succ k ih =>
    simp only [bipViewsRange]
    rw [hχ lo le_rfl (by omega), hns lo le_rfl (by omega)]
    congr 1
    exact ih (fun j h1 h2 => hχ j (by omega) (by omega))
      (fun j h1 h2 => hns j (by omega) (by omega))

theorem sumViewChanges_le_mul {ns : ℕ → ℕ} {lo len bound : ℕ}
    (hb : ∀ j, lo ≤ j → j < lo + len → ns j ≤ bound) :
    sumViewChanges ns lo len ≤ len * bound := by
  unfold sumViewChanges
  calc ∑ i ∈ Finset.range len, ns (lo + i)
      ≤ ∑ _i ∈ Finset.range len, bound :=
        Finset.sum_le_sum fun i hi => hb (lo + i) (by omega) (by rw [Finset.mem_range] at hi; omega)
    _ = len * bound := by simp

/-! ### 2. `lemma32ParWriteWinner`: write back winning copy's `PathUF` coloring into its `bipView` -/

/-- If `win < r`, decode and write back copy `win`'s `PathUF` coloring into `bipView` `win`. -/
wram_def lemma32ParWriteWinner (fForWriteBack : ℕ) (bh, hdr, win) {
  r := mem[hdr + 8]
  if win < r {
    α := mem[hdr]
    β := mem[hdr + 1]
    n := mem[hdr + 5]
    m := mem[hdr + 6]
    B := mem[hdr + 9]
    ctrlBase := mem[hdr + 14]
    copyBase := mem[hdr + 15]
    copyStride := mem[hdr + 16]
    baseV := mem[hdr + 17]
    viewStride := mem[hdr + 18]
    ctrl := ctrlBase + 8 * win
    kAB := mem[ctrl + 3]
    kPhi := mem[ctrl + 4]
    cb := copyBase + win * copyStride
    forScr := cb + 16 + 2 * n + m + 4 * B
    vh := baseV + win * viewStride
    r0 := fForWriteBack(bh, vh, m, α, β, kAB, kPhi, forScr)
    return 0
  } else {
    return 0
  }
}

/-- Input data for `lemma32ParWriteWinner`. -/
structure Lemma32ParWriteWinData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  kBaseAB : ℕ
  slots : ℕ → CopySlotState G cfg.Δ α β
  χs : ℕ → Fin cfg.m → Option ℕ
  numSets : ℕ → ℕ
  win : ℕ
  winLive : Option (ForViewLiveState G cfg.Δ α β)

/-- Target coloring for view `j` after `lemma32ParWriteWinner`: updated at `win` when `win < r`. -/
def postWinChi (D : Lemma32ParWriteWinData) : ℕ → Fin D.cfg.m → Option ℕ :=
  match D.winLive with
  | some L => if D.win < parCopies D.cfg.n then Function.update D.χs D.win L.fSt.χ else D.χs
  | none => D.χs

def lemma32ParWriteWinnerSpec (w : ℕ) : Spec Lemma32ParWriteWinData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.win] ∧
      D.win ≤ parCopies D.cfg.n ∧
      hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w ∧
      (∀ j < parCopies D.cfg.n, CopySlotCleanValid D.U (D.slots j) (D.numSets j)) ∧
      (D.win < parCopies D.cfg.n →
        ∃ L, D.winLive = some L ∧
          (D.slots D.win).phase = .forPhase ∧
          (D.slots D.win).forLive = some L ∧
          D.numSets D.win + 4 * L.M.K ≤ parViewCap D.cfg.m D.cfg.Δ ∧
          ForViewLiveInv D.G D.cfg.Δ D.α D.β (D.slots D.win).phiL.toFinset (D.χs D.win) L)⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    copySlots (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.slots (parCopies D.cfg.n) *
    bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 D.χs D.numSets (parCopies D.cfg.n)
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ)
      (slots' : ℕ → CopySlotState D.G D.cfg.Δ D.α D.β) (numSets' : ℕ → ℕ),
    ⌜args = [bh, hdr, D.win] ∧ ret = 0 ∧
      (∀ j < parCopies D.cfg.n, CopySlotCleanValid D.U (slots' j) (numSets' j))⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    copySlots (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ slots' (parCopies D.cfg.n) *
    bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 (postWinChi D) numSets' (parCopies D.cfg.n)

theorem lemma32ParWriteWinner_meets {w : ℕ} {p : Program} {f fForWriteBack KWB : ℕ}
    (hw : 20 < 2 ^ w)
    (hp : p.procs[f]? = some (lemma32ParWriteWinner fForWriteBack))
    (hWB : Meets w p fForWriteBack (alg1ForViewWriteBackSpec.withCost fun D _ =>
      KWB * ((D.L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)))) :
    Meets w p f ((lemma32ParWriteWinnerSpec w).withCost fun D _ =>
      KWB * ((6 * parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) + 200) := by
  sep_enter D with hwin_le hscr_end hvalid hwin_inv
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set cap := parViewCap D.cfg.m D.cfg.Δ
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyStride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
  set baseV := parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ
  set viewStride := bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap
  sep_words
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB).length = 20 := rfl
  sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hr_1
  subst hr_1
  sep_step
  · -- `D.win < r`
    obtain ⟨L, hwinL, hph, hlive, hns_cap, hFLI⟩ := hwin_inv hcond
    have hcv_win := hvalid D.win hcond
    have hK_le : L.M.K ≤ 6 * B := by
      have hf := hcv_win.for_iff
      rw [hph, hlive] at hf
      exact hf.2
    -- Focus slot `D.win` and view `D.win`
    sep_apply (copySlots_split ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots hcond).le
    sep_apply (bipViews_split baseV D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets hcond).le
    set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ D.win
    set vh := bipViewAddr baseV D.cfg.n D.cfg.m D.cfg.Δ cap D.win
    have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.win (D.slots D.win) =
        Assn.list (ctrlBase + 8 * D.win) (copySlotCtrlList (D.slots D.win)) *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G
          (D.slots D.win).phiL (D.slots D.win).cL (D.slots D.win).remCap (D.slots D.win).trunc *
        alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L := by
      unfold copySlotMem copySlotForMem; rw [hlive]
    sep_apply hslot_unfold.le
    have hctrl_len : (copySlotCtrlList (D.slots D.win)).length = 8 :=
      length_copySlotCtrlList (D.slots D.win)
    have hctrl_w : ctrlBase + 8 * D.win + 8 ≤ 2 ^ w := by
      have h1 : 8 * (D.win + 1) ≤ 8 * r := Nat.mul_le_mul_left 8 hcond
      unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end
      unfold ctrlBase parCtrlBase parTapeBase; omega
    have hcb_end : cb + copyStride ≤ 2 ^ w := by
      have h1 : D.win * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
          parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
        have hle : (D.win + 1) * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
            parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ :=
          Nat.mul_le_mul_right _ hcond
        simpa only [Nat.add_mul, Nat.one_mul] using hle
      unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end
      change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
        D.win * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
      unfold parCopyBase parCtrlBase parTapeBase; omega
    have hforScr_w : cb + 16 + 2 * D.cfg.n + D.cfg.m + 4 * B < 2 ^ w := by
      have hcs : copyStride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl
      omega
    have hvh_w : baseV + D.win * viewStride < 2 ^ w := by
      have h1 : D.win * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) +
          bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
          parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
        have hle : (D.win + 1) * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) ≤
            parCopies D.cfg.n * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) :=
          Nat.mul_le_mul_right _ hcond
        simpa only [Nat.add_mul, Nat.one_mul] using hle
      have hvs_pos : 0 < bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) := by
        unfold bipViewSpace; omega
      have hscr' := hscr_end
      unfold lemma32ParScratchSize bipMultiViewSpace at hscr'; dsimp only at hscr'
      change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
        D.win * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
      unfold parBaseV parCopyBase parCtrlBase parTapeBase; omega
    have hwin_cs_w : D.win * copyStride < 2 ^ w := by
      have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
        unfold copyBlockStride; dsimp only; omega
      change D.win * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
      unfold cb copyBlockAddr at hcb_end; omega
    have hcb_w : parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ + D.win * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w := by
      have hpos : 0 < copyStride := by unfold copyStride copyBlockStride; dsimp only; omega
      change cb < 2 ^ w; omega
    have hwin_vs_w : D.win * viewStride < 2 ^ w := by
      change D.win * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w
      change parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ +
        D.win * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ (parViewCap D.cfg.m D.cfg.Δ) < 2 ^ w at hvh_w
      omega
    -- Read header and slot fields
    sep_step; sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step; sep_step
    simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hα hβ hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
    subst hα hβ hn hm hB_1 hctrlBase_1 hcopyBase_1 hcopyStride_1 hbaseV_1 hviewStride_1
    sep_step; subst hctrl
    sep_step; sep_step
    simp only [copySlotCtrlList, hlive, List.getElem_cons_zero, List.getElem_cons_succ] at hkAB hkPhi
    subst hkAB hkPhi
    sep_step
    have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
    sep_step
    have hfs_eq : forScr = copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ := hforScr; clear hforScr; subst hfs_eq
    sep_step
    have hvh_eq : vh_1 = vh := hvh_1; clear hvh_1; subst hvh_eq
    -- Call `fForWriteBack` on view `D.win`!
    have hwd_eq : (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ =
        BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap := rfl
    have hbv_pre :
        bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap)
          D.G D.χ_base (D.χs D.win) D.missL0 (D.numSets D.win) =
        bipView vh ((BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ)
          D.G D.χ_base (D.χs D.win) D.missL0 (D.numSets D.win) := rfl
    sep_apply hbv_pre.le
    have hns_cap' : D.numSets D.win + 4 * L.M.K ≤
        (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).cap := hns_cap
    sep_step from (⟨D.cfg, BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap,
        D.G, D.χ_base, D.χs D.win, D.missL0, D.numSets D.win, D.α, D.β,
        (D.slots D.win).phiL.toFinset, copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ, L⟩ :
        Alg1ForViewWBData)
      with hns'_le hLM' hkAB' hkPhi' hforIdx' hFLI'
    -- Repack updated `slots'` and `bipViews` at `D.win`!
    set S_win' : CopySlotState D.G D.cfg.Δ D.α D.β :=
      { D.slots D.win with forLive := some L' }
    set slots' := Function.update D.slots D.win S_win'
    set numSets' := Function.update D.numSets D.win numSets'
    have hctrl_same : copySlotCtrlList S_win' = copySlotCtrlList (D.slots D.win) := by
      unfold copySlotCtrlList S_win'
      dsimp only
      rw [hlive, hkAB', hkPhi', hforIdx']
    have hslot_repack :
        Assn.list (ctrlBase + 8 * D.win) (copySlotCtrlList (D.slots D.win)) *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G
          (D.slots D.win).phiL (D.slots D.win).cL (D.slots D.win).remCap (D.slots D.win).trunc *
        alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L' =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.win (slots' D.win) := by
      unfold copySlotMem copySlotForMem slots'
      rw [Function.update_self, hctrl_same]
    have hslots_left :
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots 0 D.win =
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ slots' 0 D.win :=
      copySlotsRange_congr _ _ _ _ _ fun j _ hj => (Function.update_of_ne (by omega) _ _).symm
    have hslots_right :
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots (D.win + 1) (r - D.win - 1) =
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ slots' (D.win + 1) (r - D.win - 1) :=
      copySlotsRange_congr _ _ _ _ _ fun j hj _ => (Function.update_of_ne (by omega) _ _).symm
    have hslots_fold :
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots 0 D.win *
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.win (slots' D.win) *
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots (D.win + 1) (r - D.win - 1) =
        copySlots ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ slots' r := by
      rw [hslots_left, hslots_right]
      exact (copySlots_split ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ slots' hcond).symm
    have hpostChi_eq : postWinChi D = Function.update D.χs D.win L.fSt.χ := by
      unfold postWinChi; rw [hwinL]; simp [show D.win < parCopies D.cfg.n from hcond]
    have hviews_left :
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets 0 D.win =
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 (postWinChi D) numSets' 0 D.win := by
      rw [hpostChi_eq]
      exact bipViewsRange_congr
        (fun j _ hj => (Function.update_of_ne (by omega) _ _).symm)
        (fun j _ hj => (Function.update_of_ne (by omega) _ _).symm)
    have hviews_right :
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets (D.win + 1) (r - D.win - 1) =
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 (postWinChi D) numSets' (D.win + 1) (r - D.win - 1) := by
      rw [hpostChi_eq]
      exact bipViewsRange_congr
        (fun j hj _ => (Function.update_of_ne (by omega) _ _).symm)
        (fun j hj _ => (Function.update_of_ne (by omega) _ _).symm)
    have hviews_fold :
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets 0 D.win *
        bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap) D.G D.χ_base L.fSt.χ D.missL0 (numSets' D.win) *
        bipViewsRange baseV D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets (D.win + 1) (r - D.win - 1) =
        bipViews baseV D.cfg cap D.G D.χ_base D.missL0 (postWinChi D) numSets' r := by
      rw [hviews_left, hviews_right]
      have hmid : postWinChi D D.win = L.fSt.χ := by rw [hpostChi_eq, Function.update_self]
      rw [← hmid]
      exact (bipViews_split baseV D.cfg cap D.G D.χ_base D.missL0 (postWinChi D) numSets' hcond).symm
    have hns'_win : numSets' D.win = ‹ℕ› := Function.update_self D.win _ D.numSets
    sep_apply hslot_repack.le
    sep_apply hslots_fold.le
    have hbv_upd :
        bipView vh ((BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap).withDims D.cfg.n D.cfg.m D.cfg.Δ)
          D.G D.χ_base L.fSt.χ D.missL0 ‹ℕ› =
        bipView vh (BipViewCfg.sequential vh D.cfg.n D.cfg.m D.cfg.Δ cap)
          D.G D.χ_base L.fSt.χ D.missL0 (numSets' D.win) := by
      rw [hns'_win]; rfl
    sep_apply hbv_upd.le
    sep_apply hviews_fold.le
    have hvalid' : ∀ j < r, CopySlotCleanValid D.U (slots' j) (numSets' j) := by
      intro j hj
      by_cases hjw : j = D.win
      · subst hjw
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [slots', S_win'] using hcv_win.phi_sub_U
        · simpa [slots', S_win'] using hcv_win.pc_le
        · rw [hns'_win]; omega
        · simp only [slots', Function.update_self, S_win', hph]
          exact ⟨hFLI'.toClearValid, by rw [hLM']; exact hK_le⟩
      · simpa [slots', numSets', Function.update_of_ne hjw] using hvalid j hj
    sep_run
    have hcost_le : KWB * ((L.M.K + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) ≤
        KWB * ((6 * B + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) :=
      Nat.mul_le_mul_left KWB (Nat.mul_le_mul_right _ (by omega))
    push_cast at hcost_le ⊢
    linarith only [hcost_le]
  · -- `D.win = r`: no winner, no-op!
    have hpost_same : postWinChi D = D.χs := by
      unfold postWinChi
      cases D.winLive with
      | none => rfl
      | some _ => simp [show ¬ D.win < parCopies D.cfg.n by omega]
    rw [← hpost_same]
    sep_run

/-! ### 3. `lemma32ParFreeCopies`: clear all `r` copy slots while `bipBaseFrozen` is frozen -/

/-- Free all `r` copy slots (live `PathUF` if in `.forPhase`, `alg1CopyMem`, copy header, and
8-word control slot) while `bipBaseFrozen` is frozen. -/
wram_def lemma32ParFreeCopies (fForClear fClearCopy fFreeHdr fZeroPrefix : ℕ) (bh, hdr) {
  n := mem[hdr + 5]
  m := mem[hdr + 6]
  r := mem[hdr + 8]
  B := mem[hdr + 9]
  ctrlBase := mem[hdr + 14]
  copyBase := mem[hdr + 15]
  copyStride := mem[hdr + 16]
  for j in 0 .. r {
    ctrl := ctrlBase + 8 * j
    cb := copyBase + j * copyStride
    ph := mem[ctrl]
    if ph == 2 {
      kAB := mem[ctrl + 3]
      kPhi := mem[ctrl + 4]
      vNode := cb + 16 + n + m + 4 * B
      forScr := vNode + n
      r0 := fForClear(m, kAB, kPhi, vNode, forScr)
    }
    r0 := fClearCopy(bh, cb)
    r0 := fFreeHdr(cb)
    r0 := fZeroPrefix(ctrl, 8)
  }
  return 0
}

/-- Input data for `lemma32ParFreeCopies`. -/
structure Lemma32ParFreeCopiesData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  kBaseAB : ℕ
  slots : ℕ → CopySlotState G cfg.Δ α β
  numSets : ℕ → ℕ

def lemma32ParFreeCopiesSpec (w : ℕ) : Spec Lemma32ParFreeCopiesData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr] ∧
      D.G.IsMatching D.U ∧
      hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w ∧
      (∀ j < parCopies D.cfg.n, CopySlotCleanValid D.U (D.slots j) (D.numSets j))⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    copySlots (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.slots (parCopies D.cfg.n)
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr] ∧ ret = 0⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB) *
    Assn.free (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ) (8 * parCopies D.cfg.n) *
    Assn.free (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ)

private theorem free_copyBlock_rejoin_step (copyBase n m Δ j : ℕ) :
    let stride := copyBlockStride n m Δ
    let cb := copyBlockAddr copyBase n m Δ j
    Assn.free copyBase (j * stride) *
      (Assn.free cb 12 *
       Assn.free (copyBlockCfg cb n m Δ).vInPhi n *
       Assn.free (copyBlockCfg cb n m Δ).inPhiC m *
       Assn.free (copyBlockCfg cb n m Δ).phiArr (copyBlockCfg cb n m Δ).capPC *
       Assn.free (copyBlockCfg cb n m Δ).cArr (copyBlockCfg cb n m Δ).capPC *
       Assn.free (copyBlockCfg cb n m Δ).bufU (copyBlockCfg cb n m Δ).bufCap *
       Assn.free (copyBlockCfg cb n m Δ).bufV (copyBlockCfg cb n m Δ).bufCap *
       Assn.free (copyBlockCfg cb n m Δ).tmp4 4 *
       Assn.free (copyBlockVNode cb n m Δ) n *
       Assn.free (copyBlockForScr cb n m Δ) (alg1ForScratchSize m)) =
    Assn.free copyBase ((j + 1) * stride) := by
  intro stride cb
  rw [← free_copyBlock_split cb n m Δ]
  change Assn.free copyBase (j * stride) * Assn.free (copyBase + j * stride) stride = _
  rw [← Assn.free_add', show j * stride + stride = (j + 1) * stride by rw [Nat.add_mul, Nat.one_mul]]

theorem lemma32ParFreeCopies_meets {w : ℕ} {p : Program}
    {f fForClear fClearCopy fFreeHdr fZeroPrefix KFC KCC KFH KZP : ℕ}
    (hw : 20 < 2 ^ w)
    (hp : p.procs[f]? = some (lemma32ParFreeCopies fForClear fClearCopy fFreeHdr fZeroPrefix))
    (hFC : Meets w p fForClear (alg1ForViewClearSpec.withCost fun D _ => KFC * (D.L.M.K + 1)))
    (hCC : Meets w p fClearCopy (alg1ClearCopyStateSpec.withCost fun D _ =>
      KCC * (D.phiL.length + D.cL.length + 1)))
    (hFH : Meets w p fFreeHdr (alg1FreeCopyHdrSpec.withCost fun _ _ => KFH))
    (hZP : Meets w p fZeroPrefix (alg1ZeroPrefixSpec.withCost fun x _ => KZP * (x.1.length + 1))) :
    Meets w p f ((lemma32ParFreeCopiesSpec w).withCost fun D _ =>
      (6 * KFC + KCC + KFH + 9 * KZP + 220) * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) + 260) := by
  sep_enter D with hU hscr_end hvalid
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set ctrlBase := parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set copyBase := parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ
  set stride := copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ
  set perCopy : ℕ := (6 * KFC + KCC + KFH + 9 * KZP + 210) * (B + 1)
  sep_words
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB).length = 20 := rfl
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hn hm hr_1 hB_1 hctrlBase_1 hcopyBase_1 hcopyStride
  subst hn hm hr_1 hB_1 hctrlBase_1 hcopyBase_1 hcopyStride
  sep_for (fun j (t : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[bh, hdr, D.cfg.n, D.cfg.m, r, B, ctrlBase, copyBase, stride,
      j, t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2.1, t.2.2.2.2.2.1, t.2.2.2.2.2.2.1, t.2.2.2.2.2.2.2],
     j ≤ r,
     (r - j) * perCopy + 30,
     [bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0,
      Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.kBaseAB),
      Assn.free ctrlBase (8 * j),
      Assn.free copyBase (j * stride),
      copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots j (r - j)]⟩)
    with ⟨ctrlC, cbC, phC, kABC, kPhiC, vNodeC, forScrC, r0C⟩
  · -- Loop body for copy `j < r`
    have hcv := hvalid j hhi
    have hphi_sub := hcv.phi_sub_U
    have hrem : r - j = 1 + (r - (j + 1)) := by omega
    have hpop : copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots j (r - j) =
        copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ j (D.slots j) *
        copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots (j + 1) (r - (j + 1)) := by
      rw [hrem, show 1 + (r - (j + 1)) = (r - (j + 1)) + 1 by omega]; rfl
    sep_apply hpop.le
    set cb := copyBlockAddr copyBase D.cfg.n D.cfg.m D.cfg.Δ j
    have hslot_unfold : copySlotMem ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ j (D.slots j) =
        Assn.list (ctrlBase + 8 * j) (copySlotCtrlList (D.slots j)) *
        alg1CopyMem cb (copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ) D.G
          (D.slots j).phiL (D.slots j).cL (D.slots j).remCap (D.slots j).trunc *
        copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m (D.slots j).forLive := rfl
    sep_apply hslot_unfold.le
    have hctrl_len : (copySlotCtrlList (D.slots j)).length = 8 :=
      length_copySlotCtrlList (D.slots j)
    have hctrl_w : ctrlBase + 8 * j + 8 ≤ 2 ^ w := by
      have h1 : 8 * (j + 1) ≤ 8 * r := Nat.mul_le_mul_left 8 hhi
      unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end
      unfold ctrlBase parCtrlBase parTapeBase; omega
    have hcb_end : cb + stride ≤ 2 ^ w := by
      have h1 : j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
          parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
        have hle : (j + 1) * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤
            parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ :=
          Nat.mul_le_mul_right _ hhi
        simpa only [Nat.add_mul, Nat.one_mul] using hle
      unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end
      change parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ +
        j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ + copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w
      unfold parCopyBase parCtrlBase parTapeBase; omega
    have hjs_w : j * stride < 2 ^ w := by
      have hpos : 0 < copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ := by
        unfold copyBlockStride; dsimp only; omega
      change j * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ < 2 ^ w
      unfold cb copyBlockAddr at hcb_end; omega
    have hcb_w : copyBase + j * stride < 2 ^ w := by
      have hpos : 0 < stride := by unfold stride copyBlockStride; dsimp only; omega
      change cb < 2 ^ w; omega
    have hvNode_w : cb + 16 + D.cfg.n + D.cfg.m + 4 * B < 2 ^ w := by
      have hcs : stride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl
      omega
    have hforScr_w : copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ + D.cfg.n < 2 ^ w := by
      have hcs : stride = 2 * D.cfg.n + 28 * D.cfg.m + 4 * B + 20 := rfl
      unfold copyBlockVNode; omega
    sep_step; subst hctrl
    sep_step; have hcb_eq : cb_1 = cb := hcb_1; clear hcb_1; subst hcb_eq
    sep_step
    rw [copySlotCtrlList_zero] at hph
    subst hph
    -- Case split on `(D.slots j).phase.code == 2`!
    sep_step
    · -- `ph == 2`: `(D.slots j).phase = .forPhase`, so `forLive = some L`!
      have hph_for : (D.slots j).phase = .forPhase := by
        cases h : (D.slots j).phase <;> simp [h, CopyPhase.code] at hcond
        rfl
      have hfl_ex : ∃ L, (D.slots j).forLive = some L ∧ ForViewClearValid L ∧ L.M.K ≤ 6 * B := by
        have hf := hcv.for_iff
        rw [hph_for] at hf
        cases hfl : (D.slots j).forLive with
        | none => rw [hfl] at hf; exact False.elim hf
        | some L => rw [hfl] at hf; exact ⟨L, rfl, hf.1, hf.2⟩
      obtain ⟨L, hfl, hFCV, hKL⟩ := hfl_ex
      have hfm_eq : copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m (D.slots j).forLive =
          alg1ForViewLiveMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
            (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m L := by
        unfold copySlotForMem; rw [hfl]
      sep_apply hfm_eq.le
      sep_step; sep_step; sep_step; sep_step
      simp only [copySlotCtrlList, hfl, List.getElem_cons_zero, List.getElem_cons_succ] at hkAB hkPhi
      subst hkAB hkPhi
      sep_step; sep_step
      have hvN_eq : vNode = copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ := hvNode; clear hvNode; subst hvN_eq
      sep_step; sep_step
      have hfS_eq : forScr = copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ := by
        rw [hforScr]; unfold copyBlockForScr copyBlockVNode; omega
      clear hforScr; subst hfS_eq
      sep_step from (⟨D.cfg.n, D.cfg.m, D.cfg.Δ, D.α, D.β, D.G, L⟩ : Alg1ForViewClearData)
      sep_step from (⟨D.cfg, copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, D.χ_base, D.missL0,
          D.U, (D.slots j).phiL, (D.slots j).cL, (D.slots j).remCap, (D.slots j).trunc⟩ : Alg1ClearData)
      sep_step from (⟨D.cfg.n, D.cfg.m, copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, 0⟩ : Alg1InitHdrData)
      have hctrl_tail : Assn.list (ctrlBase + 8 * j) (copySlotCtrlList (D.slots j)) =
          Assn.list (ctrlBase + 8 * j) (copySlotCtrlList (D.slots j) ++ List.replicate 0 0) := by simp
      sep_apply hctrl_tail.le
      sep_step from (copySlotCtrlList (D.slots j), 0)
      have hrejoin_ctrl : Assn.free ctrlBase (8 * j) * Assn.free (ctrlBase + 8 * j) 8 =
          Assn.free ctrlBase (8 * (j + 1)) := by
        rw [← Assn.free_add', show 8 * j + 8 = 8 * (j + 1) by omega]
      have hrejoin_cb := free_copyBlock_rejoin_step copyBase D.cfg.n D.cfg.m D.cfg.Δ j
      have hcost_fc : KFC * (L.M.K + 1) ≤ 6 * KFC * (B + 1) := by
        have : L.M.K + 1 ≤ 6 * (B + 1) := by omega
        calc KFC * (L.M.K + 1) ≤ KFC * (6 * (B + 1)) := Nat.mul_le_mul_left KFC this
          _ = 6 * KFC * (B + 1) := by ring
      have hcost_cc : KCC * ((D.slots j).phiL.length + (D.slots j).cL.length + 1) ≤ KCC * (B + 1) :=
        Nat.mul_le_mul_left KCC (by have := hcv.pc_le; omega)
      have hcost_per : 6 * KFC * (B + 1) + KCC * (B + 1) + KFH + KZP * 9 + 200 ≤ perCopy := by
        have hB1 : 1 ≤ B + 1 := by omega
        dsimp only [perCopy]
        nlinarith only [hB1]
      have hr_step : (r - j) * perCopy = perCopy + (r - (j + 1)) * perCopy := by
        rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
      rw [← hrejoin_ctrl, ← hrejoin_cb]
      simp only [hctrl_len, Nat.add_zero]
      sep_entail
      push_cast at hcost_fc hcost_cc hcost_per hr_step ⊢
      linarith only [hcost_fc, hcost_cc, hcost_per, hr_step]
    · -- `ph ≠ 2`: `(D.slots j).forLive = none`, so `vNode` & `forScr` are ALREADY free!
      have hfl : (D.slots j).forLive = none := by
        have hf := hcv.for_iff
        cases hpj : (D.slots j).phase <;> cases hfl' : (D.slots j).forLive
        all_goals simp_all [CopyPhase.code]
      have hfm_eq : copySlotForMem (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ)
          (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m (D.slots j).forLive =
          Assn.free (copyBlockVNode cb D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n *
          Assn.free (copyBlockForScr cb D.cfg.n D.cfg.m D.cfg.Δ) (alg1ForScratchSize D.cfg.m) := by
        unfold copySlotForMem; rw [hfl]
      sep_apply hfm_eq.le
      sep_step
      sep_step from (⟨D.cfg, copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, D.χ_base, D.missL0,
          D.U, (D.slots j).phiL, (D.slots j).cL, (D.slots j).remCap, (D.slots j).trunc⟩ : Alg1ClearData)
      sep_step from (⟨D.cfg.n, D.cfg.m, copyBlockCfg cb D.cfg.n D.cfg.m D.cfg.Δ, D.G, 0⟩ : Alg1InitHdrData)
      have hctrl_tail : Assn.list (ctrlBase + 8 * j) (copySlotCtrlList (D.slots j)) =
          Assn.list (ctrlBase + 8 * j) (copySlotCtrlList (D.slots j) ++ List.replicate 0 0) := by simp
      sep_apply hctrl_tail.le
      sep_step from (copySlotCtrlList (D.slots j), 0)
      have hrejoin_ctrl : Assn.free ctrlBase (8 * j) * Assn.free (ctrlBase + 8 * j) 8 =
          Assn.free ctrlBase (8 * (j + 1)) := by
        rw [← Assn.free_add', show 8 * j + 8 = 8 * (j + 1) by omega]
      have hrejoin_cb := free_copyBlock_rejoin_step copyBase D.cfg.n D.cfg.m D.cfg.Δ j
      have hcost_cc : KCC * ((D.slots j).phiL.length + (D.slots j).cL.length + 1) ≤ KCC * (B + 1) :=
        Nat.mul_le_mul_left KCC (by have := hcv.pc_le; omega)
      have hcost_per : KCC * (B + 1) + KFH + KZP * 9 + 200 ≤ perCopy := by
        have hB1 : 1 ≤ B + 1 := by omega
        dsimp only [perCopy]
        nlinarith only [hB1]
      have hr_step : (r - j) * perCopy = perCopy + (r - (j + 1)) * perCopy := by
        rw [show r - j = 1 + (r - (j + 1)) by omega, Nat.add_mul, Nat.one_mul]
      rw [← hrejoin_ctrl, ← hrejoin_cb]
      simp only [hctrl_len, Nat.add_zero]
      sep_entail
      push_cast at hcost_cc hcost_per hr_step ⊢
      linarith only [hcost_cc, hcost_per, hr_step]
  · -- Loop exit (`j = r`)
    have hrem0 : copySlotsRange ctrlBase copyBase D.cfg.n D.cfg.m D.cfg.Δ D.slots r (r - r) = 1 := by
      simp [copySlotsRange]
    sep_apply hrem0.le
    sep_run
  · -- Loop entry
    have hmul : r * perCopy + 9 * r ≤
        (6 * KFC + KCC + KFH + 9 * KZP + 220) * (r * (B + 1)) := by
      have h1 : 9 * r ≤ 10 * (r * (B + 1)) := by
        have : r ≤ r * (B + 1) := Nat.le_mul_of_pos_right r (by omega)
        omega
      have hexp : (6 * KFC + KCC + KFH + 9 * KZP + 220) * (r * (B + 1)) =
          r * perCopy + 10 * (r * (B + 1)) := by dsimp only [perCopy]; ring
      omega
    simp only [Nat.mul_zero, Nat.zero_mul, Nat.sub_zero, Assn.free_zero, copySlots]
    sep_entail
    push_cast at hmul ⊢
    linarith only [hmul]

/-! ### 4. `lemma32ParTeardown`: commit or discard views and zero remaining scratch regions -/

/-- Commit the winning view (or discard all views if `win = r`) and zero `baseAB`, `tape`, and the
20-word batch header, returning `Assn.free hdr (lemma32ParScratchSize n m Δ)`. -/
wram_def lemma32ParTeardown (fCommitWinner fDiscardRange fZeroPrefix : ℕ) (bh, hdr, win) {
  baseAB := mem[hdr + 2]
  kBaseAB := mem[hdr + 4]
  n := mem[hdr + 5]
  m := mem[hdr + 6]
  Δ := mem[hdr + 7]
  r := mem[hdr + 8]
  maxDraws := mem[hdr + 10]
  tapeBase := mem[hdr + 13]
  baseV := mem[hdr + 17]
  cap := mem[hdr + 19]
  if win < r {
    r0 := fCommitWinner(bh, baseV, r, win, n, m, Δ, cap)
  } else {
    r0 := fDiscardRange(baseV, 0, r, n, m, Δ, cap)
  }
  r0 := fZeroPrefix(baseAB, kBaseAB)
  r0 := fZeroPrefix(tapeBase, r * maxDraws)
  r0 := fZeroPrefix(hdr, 20)
  return 0
}

/-- Input data for `lemma32ParTeardown`. -/
structure Lemma32ParTeardownData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  xs : List ℕ
  χs : ℕ → Fin cfg.m → Option ℕ
  numSets : ℕ → ℕ
  win : ℕ

def lemma32ParTeardownSpec (w : ℕ) : Spec Lemma32ParTeardownData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.win] ∧
      D.win ≤ parCopies D.cfg.n ∧
      D.baseABL.length ≤ parBudget D.cfg.m D.cfg.Δ ∧
      D.baseABL.length ≤ D.cfg.m ∧
      D.xs.length = parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ ∧
      (∀ j < parCopies D.cfg.n, D.numSets j ≤ parViewCap D.cfg.m D.cfg.Δ) ∧
      hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.free (parBaseAB hdr + D.baseABL.length) (D.cfg.m - D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    Assn.free (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ) (8 * parCopies D.cfg.n) *
    Assn.free (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopies D.cfg.n * copyBlockStride D.cfg.n D.cfg.m D.cfg.Δ) *
    bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 D.χs D.numSets (parCopies D.cfg.n)
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.win] ∧ ret = 0⌝ *
    bipBase bh D.cfg D.G (if D.win < parCopies D.cfg.n then D.χs D.win else D.χ_base) *
    Assn.free hdr (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ)

theorem lemma32ParTeardown_meets {w : ℕ} {p : Program}
    {f fCommitWinner fDiscardRange fZeroPrefix KCW KDR KZP : ℕ}
    (hw : 20 < 2 ^ w)
    (hp : p.procs[f]? = some (lemma32ParTeardown fCommitWinner fDiscardRange fZeroPrefix))
    (hCW : Meets w p fCommitWinner (bipViewsCommitWinnerSpec.withCost fun x _ =>
      KCW * (x.2.2.2.2.2.2.2.1 + sumViewChanges x.2.2.2.2.2.1 0 x.2.2.2.2.2.2.2.1 + 1)))
    (hDR : Meets w p fDiscardRange (bipViewsDiscardRangeSpec.withCost fun x _ =>
      KDR * (x.2.2.2.2.2.2.2.2 + sumViewChanges x.2.2.2.2.2.1 x.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2 + 1)))
    (hZP : Meets w p fZeroPrefix (alg1ZeroPrefixSpec.withCost fun x _ => KZP * (x.1.length + 1))) :
    Meets w p f ((lemma32ParTeardownSpec w).withCost fun D _ =>
      (34 * (KCW + KDR) + 12 * KZP + 50) * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) +
      25 * KZP + 240) := by
  sep_enter D with hwin_le hbase_B hbase_m hxs_len hns_le hscr_end
  set r := parCopies D.cfg.n
  set B := parBudget D.cfg.m D.cfg.Δ
  set cap := parViewCap D.cfg.m D.cfg.Δ
  set maxDraws := parMaxDraws D.cfg.m D.cfg.Δ
  sep_words
  have hhdr_len : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length = 20 := rfl
  have hxs_len' : parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ = D.xs.length := hxs_len.symm
  have hr_ge : 6 ≤ r := parCopies_ge_six D.cfg.n
  have hcap_pos : 1 ≤ cap := parViewCap_pos D.cfg.m D.cfg.Δ
  have hbaseV_pos : 0 < parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ := parBaseV_pos hdr D.cfg.n D.cfg.m D.cfg.Δ
  have hrmd_w : r * maxDraws < 2 ^ w := by
    change parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ < 2 ^ w
    unfold lemma32ParScratchSize at hscr_end; dsimp only at hscr_end; omega
  have hsum_le : sumViewChanges D.numSets 0 r ≤ r * cap :=
    sumViewChanges_le_mul (fun j _ hj => hns_le j (by omega))
  have hview_cost : r + sumViewChanges D.numSets 0 r + 1 ≤ 34 * (r * (B + 1)) := by
    have hcap_eq : cap = 32 * B := rfl
    have hB0 : 0 ≤ B := Nat.zero_le B
    have hrB : r ≤ r * (B + 1) := Nat.le_mul_of_pos_right r (by omega)
    have h1 : r * cap ≤ 32 * (r * (B + 1)) := by
      rw [hcap_eq, show r * (32 * B) = 32 * (r * B) by ring]
      exact Nat.mul_le_mul_left 32 (Nat.mul_le_mul_left r (by omega))
    omega
  have hbaseAB_comb : Assn.list (parBaseAB hdr) D.baseABL *
      Assn.free (parBaseAB hdr + D.baseABL.length) (D.cfg.m - D.baseABL.length) =
      Assn.list (parBaseAB hdr) (D.baseABL ++ List.replicate (D.cfg.m - D.baseABL.length) 0) := by
    rw [Assn.list_append]; rfl
  have hxs_tail : Assn.list (parTapeBase hdr D.cfg.m) D.xs =
      Assn.list (parTapeBase hdr D.cfg.m) (D.xs ++ List.replicate 0 0) := by simp
  have hhdr_tail : Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length) =
      Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length ++
        List.replicate 0 0) := by simp
  -- Read the 10 header words
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step
  simp only [parBatchHdr, List.getElem_cons_zero, List.getElem_cons_succ] at hbaseAB hkBaseAB hn hm hΔ hr_1 hmaxDraws_1 htapeBase hbaseV hcap_1
  subst hbaseAB hkBaseAB hn hm hΔ hr_1 hmaxDraws_1 htapeBase hbaseV hcap_1
  sep_step
  · -- `D.win < r`: commit winning view
    sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, D.χs, D.numSets, cap, r, D.win⟩ :
        Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
          (ℕ → List ℕ) × (ℕ → Fin cfg.m → Option ℕ) × (ℕ → ℕ) × ℕ × ℕ × ℕ)
    sep_apply hbaseAB_comb.le
    sep_step from (D.baseABL, D.cfg.m - D.baseABL.length)
    sep_apply hxs_tail.le
    sep_step from (D.xs, 0)
    sep_apply hhdr_tail.le
    sep_step from (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length, 0)
    have hAB_len : D.baseABL.length + (D.cfg.m - D.baseABL.length) = D.cfg.m := by omega
    have hxs_add : D.xs.length + 0 = r * maxDraws := by omega
    have hhdr_add : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 0 = 20 := rfl
    rw [hAB_len, hxs_add, hhdr_add]
    sep_apply (lemma32ParScratch_split hdr D.cfg.n D.cfg.m D.cfg.Δ).symm.le
    have hite : (if D.win < parCopies D.cfg.n then D.χs D.win else D.χ_base) = D.χs D.win := by
      simp only [hcond, ↓reduceIte]
    rw [hite]
    sep_run
    have hcw : KCW * (r + sumViewChanges D.numSets 0 r + 1) ≤ 34 * KCW * (r * (B + 1)) := by
      calc KCW * (r + sumViewChanges D.numSets 0 r + 1)
          ≤ KCW * (34 * (r * (B + 1))) := Nat.mul_le_mul_left KCW hview_cost
        _ = 34 * KCW * (r * (B + 1)) := by ring
    have hzp1 : KZP * (D.baseABL.length + 1) ≤ KZP * (r * (B + 1)) := by
      have h1 : D.baseABL.length + 1 ≤ 1 * (B + 1) := by omega
      have h2 : 1 * (B + 1) ≤ r * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.mul_le_mul_left KZP (le_trans h1 h2)
    have hzp2 : KZP * (D.xs.length + 1) ≤ 9 * KZP * (r * (B + 1)) := by
      have hmd : maxDraws = 8 * (B + 1) := rfl
      have h1 : 1 ≤ r * (B + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : D.xs.length + 1 ≤ 9 * (r * (B + 1)) := by
        rw [hxs_len, show parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ = 8 * (r * (B + 1)) by
          change r * maxDraws = _; rw [hmd]; ring]
        omega
      calc KZP * (D.xs.length + 1) ≤ KZP * (9 * (r * (B + 1))) := Nat.mul_le_mul_left KZP h2
        _ = 9 * KZP * (r * (B + 1)) := by ring
    have hzp3 : KZP * ((parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 1) =
        21 * KZP := by rw [hhdr_len]; ring
    have htot : KCW * (r + sumViewChanges D.numSets 0 r + 1) +
        KZP * (D.baseABL.length + 1) + KZP * (D.xs.length + 1) +
        KZP * ((parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 1) + 120 ≤
        (34 * (KCW + KDR) + 12 * KZP + 50) * (r * (B + 1)) + 25 * KZP + 240 := by
      have hexp : (34 * (KCW + KDR) + 12 * KZP + 50) * (r * (B + 1)) =
          34 * KCW * (r * (B + 1)) + 34 * KDR * (r * (B + 1)) +
          KZP * (r * (B + 1)) + 9 * KZP * (r * (B + 1)) + 2 * KZP * (r * (B + 1)) + 50 * (r * (B + 1)) := by ring
      omega
    push_cast at htot ⊢
    linarith only [htot]
  · -- `D.win = r`: unfreeze `bipBaseFrozen` and discard all `r` views
    sep_apply (bipBase_unfreeze bh D.cfg D.G D.χ_base D.missL0)
    have hviews_eq : bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets r =
        bipViewsRange (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg cap D.G D.χ_base D.missL0 D.χs D.numSets 0 r := rfl
    sep_apply hviews_eq.le
    sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, D.χs, D.numSets, cap, 0, r⟩ :
        Σ cfg : BipBaseCfg, EdgeGraph (Fin cfg.n) (Fin cfg.m) × (Fin cfg.m → Option ℕ) ×
          (ℕ → List ℕ) × (ℕ → Fin cfg.m → Option ℕ) × (ℕ → ℕ) × ℕ × ℕ × ℕ)
    have hbv_free : Assn.free (bipViewAddr (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ cap 0)
        (r * bipViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap) =
        Assn.free (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) (bipMultiViewSpace D.cfg.n D.cfg.m D.cfg.Δ cap r) := by
      simp [bipViewAddr, bipMultiViewSpace]
    sep_apply hbv_free.le
    sep_apply hbaseAB_comb.le
    sep_step from (D.baseABL, D.cfg.m - D.baseABL.length)
    sep_apply hxs_tail.le
    sep_step from (D.xs, 0)
    sep_apply hhdr_tail.le
    sep_step from (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length, 0)
    have hAB_len : D.baseABL.length + (D.cfg.m - D.baseABL.length) = D.cfg.m := by omega
    have hxs_add : D.xs.length + 0 = r * maxDraws := by omega
    have hhdr_add : (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 0 = 20 := rfl
    rw [hAB_len, hxs_add, hhdr_add]
    sep_apply (lemma32ParScratch_split hdr D.cfg.n D.cfg.m D.cfg.Δ).symm.le
    have hite : (if D.win < parCopies D.cfg.n then D.χs D.win else D.χ_base) = D.χ_base := by
      simp only [show ¬ D.win < parCopies D.cfg.n by omega, ↓reduceIte]
    rw [hite]
    sep_run
    have hdr_c : KDR * (r + sumViewChanges D.numSets 0 r + 1) ≤ 34 * KDR * (r * (B + 1)) := by
      calc KDR * (r + sumViewChanges D.numSets 0 r + 1)
          ≤ KDR * (34 * (r * (B + 1))) := Nat.mul_le_mul_left KDR hview_cost
        _ = 34 * KDR * (r * (B + 1)) := by ring
    have hzp1 : KZP * (D.baseABL.length + 1) ≤ KZP * (r * (B + 1)) := by
      have h1 : D.baseABL.length + 1 ≤ 1 * (B + 1) := by omega
      have h2 : 1 * (B + 1) ≤ r * (B + 1) := Nat.mul_le_mul_right _ (by omega)
      exact Nat.mul_le_mul_left KZP (le_trans h1 h2)
    have hzp2 : KZP * (D.xs.length + 1) ≤ 9 * KZP * (r * (B + 1)) := by
      have hmd : maxDraws = 8 * (B + 1) := rfl
      have h1 : 1 ≤ r * (B + 1) := Nat.mul_pos (by omega) (by omega)
      have h2 : D.xs.length + 1 ≤ 9 * (r * (B + 1)) := by
        rw [hxs_len, show parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ = 8 * (r * (B + 1)) by
          change r * maxDraws = _; rw [hmd]; ring]
        omega
      calc KZP * (D.xs.length + 1) ≤ KZP * (9 * (r * (B + 1))) := Nat.mul_le_mul_left KZP h2
        _ = 9 * KZP * (r * (B + 1)) := by ring
    have hzp3 : KZP * ((parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 1) =
        21 * KZP := by rw [hhdr_len]; ring
    have htot : KDR * (r + sumViewChanges D.numSets 0 r + 1) +
        KZP * (D.baseABL.length + 1) + KZP * (D.xs.length + 1) +
        KZP * ((parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length).length + 1) + 120 ≤
        (34 * (KCW + KDR) + 12 * KZP + 50) * (r * (B + 1)) + 25 * KZP + 240 := by
      have hexp : (34 * (KCW + KDR) + 12 * KZP + 50) * (r * (B + 1)) =
          34 * KCW * (r * (B + 1)) + 34 * KDR * (r * (B + 1)) +
          KZP * (r * (B + 1)) + 9 * KZP * (r * (B + 1)) + 2 * KZP * (r * (B + 1)) + 50 * (r * (B + 1)) := by ring
      omega
    push_cast at htot ⊢
    linarith only [htot]

/-! ### 5. `lemma32ParCleanup`: full batch cleanup in `O(r * (m / Δ + 1))` steps -/

/-- Complete parallel-batch cleanup: write back winning `PathUF` coloring (if `win < r`), clear
all `r` copy slots, commit/discard views, and zero all batch scratch back to `Assn.free`. -/
wram_def lemma32ParCleanup (fWriteWin fFreeCopies fTeardown : ℕ) (bh, hdr, win) {
  r0 := fWriteWin(bh, hdr, win)
  r0 := fFreeCopies(bh, hdr)
  r0 := fTeardown(bh, hdr, win)
  return 0
}

/-- Input data for `lemma32ParCleanup`. -/
structure Lemma32ParCleanupData where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ_base : Fin cfg.m → Option ℕ
  missL0 : ℕ → List ℕ
  U : Finset (Fin cfg.m)
  lenU : ℕ
  mask : ℕ
  α : ℕ
  β : ℕ
  kBaseA : ℕ
  baseABL : List ℕ
  xs : List ℕ
  slots : ℕ → CopySlotState G cfg.Δ α β
  χs : ℕ → Fin cfg.m → Option ℕ
  numSets : ℕ → ℕ
  win : ℕ
  winLive : Option (ForViewLiveState G cfg.Δ α β)

/-- Final coloring committed to `bipBase` by `lemma32ParCleanup`. -/
def cleanupOutChi (D : Lemma32ParCleanupData) : Fin D.cfg.m → Option ℕ :=
  match D.winLive with
  | some L => if D.win < parCopies D.cfg.n then L.fSt.χ else D.χ_base
  | none => D.χ_base

def lemma32ParCleanupSpec (w : ℕ) : Spec Lemma32ParCleanupData where
  pre D args := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.win] ∧
      D.G.IsMatching D.U ∧
      D.win ≤ parCopies D.cfg.n ∧
      D.baseABL.length ≤ parBudget D.cfg.m D.cfg.Δ ∧
      D.baseABL.length ≤ D.cfg.m ∧
      D.xs.length = parCopies D.cfg.n * parMaxDraws D.cfg.m D.cfg.Δ ∧
      hdr + lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ ≤ 2 ^ w ∧
      (∀ j < parCopies D.cfg.n, CopySlotCleanValid D.U (D.slots j) (D.numSets j)) ∧
      (D.win < parCopies D.cfg.n →
        ∃ L, D.winLive = some L ∧
          (D.slots D.win).phase = .forPhase ∧
          (D.slots D.win).forLive = some L ∧
          D.numSets D.win + 4 * L.M.K ≤ parViewCap D.cfg.m D.cfg.Δ ∧
          ForViewLiveInv D.G D.cfg.Δ D.α D.β (D.slots D.win).phiL.toFinset (D.χs D.win) L)⌝ *
    bipBaseFrozen bh D.cfg D.G D.χ_base D.missL0 *
    Assn.list hdr (parBatchHdr hdr D.cfg.n D.cfg.m D.cfg.Δ D.lenU D.mask D.α D.β D.kBaseA D.baseABL.length) *
    Assn.list (parBaseAB hdr) D.baseABL *
    Assn.free (parBaseAB hdr + D.baseABL.length) (D.cfg.m - D.baseABL.length) *
    Assn.list (parTapeBase hdr D.cfg.m) D.xs *
    copySlots (parCtrlBase hdr D.cfg.n D.cfg.m D.cfg.Δ)
      (parCopyBase hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg.n D.cfg.m D.cfg.Δ D.slots (parCopies D.cfg.n) *
    bipViews (parBaseV hdr D.cfg.n D.cfg.m D.cfg.Δ) D.cfg (parViewCap D.cfg.m D.cfg.Δ)
      D.G D.χ_base D.missL0 D.χs D.numSets (parCopies D.cfg.n)
  post D args ret := ⨆ (bh : ℕ) (hdr : ℕ),
    ⌜args = [bh, hdr, D.win] ∧ ret = 0⌝ *
    bipBase bh D.cfg D.G (cleanupOutChi D) *
    Assn.free hdr (lemma32ParScratchSize D.cfg.n D.cfg.m D.cfg.Δ)

theorem lemma32ParCleanup_meets {w : ℕ} {p : Program}
    {f fWriteWin fFreeCopies fTeardown KWW KFC KTD : ℕ}
    (hp : p.procs[f]? = some (lemma32ParCleanup fWriteWin fFreeCopies fTeardown))
    (hWW : Meets w p fWriteWin ((lemma32ParWriteWinnerSpec w).withCost fun D _ =>
      KWW * ((parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1))))
    (hFC : Meets w p fFreeCopies ((lemma32ParFreeCopiesSpec w).withCost fun D _ =>
      KFC * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1))))
    (hTD : Meets w p fTeardown ((lemma32ParTeardownSpec w).withCost fun D _ =>
      KTD * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)))) :
    Meets w p f ((lemma32ParCleanupSpec w).withCost fun D _ =>
      (KWW + KFC + KTD + 1) * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) + 80) := by
  sep_enter D with hU hwin_le hbase_B hbase_m hxs_len hscr_end hvalid hwin_inv
  sep_words
  set WW : Lemma32ParWriteWinData :=
    ⟨D.cfg, D.G, D.χ_base, D.missL0, D.U, D.lenU, D.mask, D.α, D.β, D.kBaseA, D.baseABL.length,
     D.slots, D.χs, D.numSets, D.win, D.winLive⟩
  sep_step from WW with hvalid'
  have hns'_le : ∀ j < parCopies D.cfg.n, numSets' j ≤ parViewCap D.cfg.m D.cfg.Δ :=
    fun j hj => (hvalid' j hj).ns_le
  sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, D.U, D.lenU, D.mask, D.α, D.β, D.kBaseA,
      D.baseABL.length, slots', numSets'⟩ : Lemma32ParFreeCopiesData)
  sep_step from (⟨D.cfg, D.G, D.χ_base, D.missL0, D.lenU, D.mask, D.α, D.β, D.kBaseA,
      D.baseABL, D.xs, postWinChi WW, numSets', D.win⟩ : Lemma32ParTeardownData)
  have hout_eq : (if D.win < parCopies D.cfg.n then postWinChi WW D.win else D.χ_base) =
      cleanupOutChi D := by
    unfold postWinChi cleanupOutChi WW
    dsimp only
    by_cases hw_lt : D.win < parCopies D.cfg.n
    · cases hwl : D.winLive with
      | none =>
        obtain ⟨L, hL, _⟩ := hwin_inv hw_lt
        rw [hwl] at hL; simp at hL
      | some L =>
        simp [hw_lt]
    · cases D.winLive <;> simp [hw_lt]
  rw [hout_eq]
  sep_run
  have hlog_le : Nat.log 2 (max D.cfg.n 2) + 1 ≤ parCopies D.cfg.n := by
    unfold parCopies; omega
  have hww_le : KWW * ((parBudget D.cfg.m D.cfg.Δ + 1) * (Nat.log 2 (max D.cfg.n 2) + 1)) ≤
      KWW * (parCopies D.cfg.n * (parBudget D.cfg.m D.cfg.Δ + 1)) := by
    rw [Nat.mul_comm (parCopies D.cfg.n)]
    exact Nat.mul_le_mul_left KWW (Nat.mul_le_mul_left _ hlog_le)
  push_cast at hww_le ⊢
  nlinarith only [hww_le]

end Sec3

end Vizing
