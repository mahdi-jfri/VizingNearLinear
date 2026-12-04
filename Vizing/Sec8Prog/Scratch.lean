module

public import Vizing.Sec8Prog.PrimeStepProg
public import Vizing.DS.IdxSet

/-!
# Contiguous linear-space scratch initialization and teardown for Section 8

Provides the contiguous `5 * m + 26`-word scratch layout for `Color-U-Fans` (`Sec8Cfg.ofScratch`)
together with `O(1)` initialization (`sec8ScratchInit`) and `O(m)` zeroed teardown
(`sec8ScratchClear`), never scanning the `O(n)` reusable vertex array `inPhi`:

* `sec8ScratchWords m = 5 * m + 26`: total edge-indexed scratch words (8-word header `sH`,
  `recBuf[8]`, `metaOut[6]`, `colBuf[2]`, `phiH[2 * m + 2]`, `bufU[m]`, `bufV[m]`, `bufW[m]`).
* `sec8ScratchInit`: initializes `sec8Scratch` for `Φ = ∅` from
  `Assn.free scratch (5 * m + 26) * Assn.free inPhi n` in `≤ 160` steps (`MeetsPriv`, `O(1)`).
* `sec8ScratchClear`: tears down `sec8Scratch` (when `Φ = ∅`) back to
  `Assn.free scratch (5 * m + 26) * Assn.free inPhi n` in `≤ 60 * m + 650` steps (`MeetsPriv`),
  using `phiDS_empty_to_free` (`O(1)` on `inPhi`), `idxSetClear` (`45` steps on `∅`), and two
  contiguous `zeroArray` calls (`24` words and `3 * m` words).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.EdgeGraph

namespace Vizing.Sec8Prog

/-! ### Contiguous scratch layout -/

/-- Total edge-indexed scratch words required by `Color-U-Fans`: `5 * m + 26`. -/
def sec8ScratchWords (m : ℕ) : ℕ := 5 * m + 26

/-- Standard contiguous layout of `Sec8Cfg` starting at `scratch` (with `sH = scratch`),
using `sec8ScratchWords m` edge-indexed words plus the reusable `n`-word zeroed array `inPhi`. -/
def Sec8Cfg.ofScratch (scratch inPhi m : ℕ) : Sec8Cfg where
  phiH := scratch + 24
  inPhi := inPhi
  bufU := scratch + 26 + 2 * m
  bufV := scratch + 26 + 3 * m
  bufW := scratch + 26 + 4 * m
  recBuf := scratch + 8
  metaOut := scratch + 16
  colBuf := scratch + 22

/-- Split `Assn.free scratch (sec8ScratchWords m)` into the 8 contiguous regions of
`Sec8Cfg.ofScratch scratch inPhi m`. -/
theorem free_split_sec8 (scratch inPhi m : ℕ) :
    let sCfg := Sec8Cfg.ofScratch scratch inPhi m
    Assn.free scratch (sec8ScratchWords m) =
      Assn.free scratch 8 *
      Assn.free sCfg.recBuf 8 *
      Assn.free sCfg.metaOut 6 *
      Assn.free sCfg.colBuf 2 *
      Assn.free sCfg.phiH (2 * m + 2) *
      Assn.free sCfg.bufU m *
      Assn.free sCfg.bufV m *
      Assn.free sCfg.bufW m := by
  intro sCfg
  dsimp only [sCfg, Sec8Cfg.ofScratch, sec8ScratchWords]
  have h1 : 5 * m + 26 = 8 + (8 + (6 + (2 + ((2 * m + 2) + (m + (m + m)))))) := by omega
  rw [h1]
  repeat rw [Assn.free_add']
  simp only [mul_assoc]
  have ha1 : scratch + 8 + 8 = scratch + 16 := by omega
  have ha2 : scratch + 16 + 6 = scratch + 22 := by omega
  have ha3 : scratch + 22 + 2 = scratch + 24 := by omega
  have ha4 : scratch + 24 + (2 * m + 2) = scratch + 26 + 2 * m := by omega
  have ha5 : scratch + 26 + 2 * m + m = scratch + 26 + 3 * m := by omega
  have ha6 : scratch + 26 + 3 * m + m = scratch + 26 + 4 * m := by omega
  rw [ha1, ha2, ha3, ha4, ha5, ha6]

/-- Reassemble `Assn.free scratch 24`, `Assn.free (scratch + 24) (2 * m + 2)`, and
`Assn.free (scratch + 26 + 2 * m) (3 * m)` back into `Assn.free scratch (sec8ScratchWords m)`. -/
theorem free_join_sec8_blocks (scratch m : ℕ) :
    Assn.free scratch 24 *
      Assn.free (scratch + 24) (2 * m + 2) *
      Assn.free (scratch + 26 + 2 * m) (3 * m) ≤
    Assn.free scratch (sec8ScratchWords m) * Assn.gc := by
  have h1 : sec8ScratchWords m = 24 + ((2 * m + 2) + 3 * m) := by
    unfold sec8ScratchWords; omega
  have h2 : Assn.free scratch (sec8ScratchWords m) =
      Assn.free scratch 24 *
      Assn.free (scratch + 24) (2 * m + 2) *
      Assn.free (scratch + 26 + 2 * m) (3 * m) := by
    rw [h1, Assn.free_add', Assn.free_add', ← mul_assoc]
    have ha : scratch + 24 + (2 * m + 2) = scratch + 26 + 2 * m := by omega
    rw [ha]
  rw [h2]; exact Assn.le_mul_gc _

/-! ### `sec8ScratchInit`: `O(1)` initialization of `sec8Scratch` -/

/-- Initialize the Section 8 scratch header and empty `Φ` indexed set (`O(1)` time, never
scanning `inPhi`). -/
wram_def sec8ScratchInit (fIdxInit : ℕ) (scratch, inPhi, m) {
  phiH := scratch + 24
  bufU := scratch + 26 + 2 * m
  bufV := bufU + m
  bufW := bufV + m
  mem[scratch] := phiH
  mem[scratch + 1] := inPhi
  mem[scratch + 2] := bufU
  mem[scratch + 3] := bufV
  mem[scratch + 4] := bufW
  mem[scratch + 5] := scratch + 8
  mem[scratch + 6] := scratch + 16
  mem[scratch + 7] := scratch + 22
  d := fIdxInit(phiH, m)
  return 0
}

/-- Specification of `sec8ScratchInit`. -/
def sec8ScratchInitSpec (w : ℕ) :
    Spec (ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (m, n, _) args => ⨆ (scratch : ℕ) (inPhi : ℕ),
    ⌜args = [scratch, inPhi, m] ∧ 1 ≤ m ∧ scratch + sec8ScratchWords m ≤ 2 ^ w⌝ *
    Assn.free scratch (sec8ScratchWords m) *
    Assn.free inPhi n
  post := fun (m, n, idMap) args v => ⨆ (scratch : ℕ) (inPhi : ℕ),
    ⌜args = [scratch, inPhi, m] ∧ v = 0⌝ *
    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi m) m n idMap ∅

theorem sec8ScratchInit_meetsPriv {w : ℕ} {p : Program} {f fIdxInit : ℕ}
    (hp : p.procs[f]? = some (sec8ScratchInit fIdxInit))
    (hIdxInit : MeetsPriv w p fIdxInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsPriv w p f ((sec8ScratchInitSpec w).withCost fun _ _ => 160) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxInit' := hIdxInit isPriv
  sep_enter ⟨m, n, idMap⟩ with hm1 hscr_end
  sep_words
  unfold sec8ScratchWords at hscr_end
  have hm_lt : m < 2 ^ w := by omega
  have h26_lt : 26 < 2 ^ w := by omega
  have h2m_lt : 2 * m < 2 ^ w := by omega
  have hbufU_lt : scratch + 26 + 2 * m < 2 ^ w := by omega
  have hbufV_lt : scratch + 26 + 2 * m + m < 2 ^ w := by omega
  have hbufW_lt : scratch + 26 + 2 * m + m + m < 2 ^ w := by omega
  have hphiH_lt : scratch + 24 < 2 ^ w := by omega
  have hrec_lt : scratch + 8 < 2 ^ w := by omega
  have hmeta_lt : scratch + 16 < 2 ^ w := by omega
  have hcol_lt : scratch + 22 < 2 ^ w := by omega
  sep_apply (show Assn.free scratch (sec8ScratchWords m) ≤
      Assn.list scratch (List.replicate 8 0) *
      Assn.list (scratch + 8) (List.replicate 8 0) *
      Assn.list (scratch + 16) (List.replicate 6 0) *
      Assn.list (scratch + 22) (List.replicate 2 0) *
      Assn.free (scratch + 24) (2 * m + 2) *
      Assn.list (scratch + 26 + 2 * m) (List.replicate m 0) *
      Assn.list (scratch + 26 + 3 * m) (List.replicate m 0) *
      Assn.list (scratch + 26 + 4 * m) (List.replicate m 0) * Assn.gc from by
    rw [free_split_sec8 scratch inPhi m]
    simp only [Sec8Cfg.ofScratch, Assn.free]
    exact Assn.le_mul_gc _)
  sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step from m
  sep_apply phiDS_empty_of_free (w := w) (phiH := scratch + 24) (inPhi := inPhi) (m := m) (n := n)
    (idMap := idMap) hm_lt
  have hhdr_eq :
      [scratch + 24, inPhi, scratch + 26 + 2 * m,
       scratch + 26 + 2 * m + m, scratch + 26 + 2 * m + m + m,
       scratch + 8, scratch + 16, scratch + 22] =
      (Sec8Cfg.ofScratch scratch inPhi m).header := by
    simp only [Sec8Cfg.header, Sec8Cfg.ofScratch]
    congr 1; congr 1; congr 1; congr 1
    · omega
    · congr 1; omega
  simp only [List.replicate_succ, List.replicate_zero, List.set_cons_zero, List.set_cons_succ]
  subst bufU; subst bufW
  rw [hhdr_eq]
  have hintro := sec8Scratch_intro (w := w) (sH := scratch) (sCfg := Sec8Cfg.ofScratch scratch inPhi m)
    (m := m) (n := n) (idMap := idMap) (Φ := ∅)
    (bU := List.replicate m 0) (bV := List.replicate m 0) (bW := List.replicate m 0)
    (rL := [0, 0, 0, 0, 0, 0, 0, 0]) (mL := [0, 0, 0, 0, 0, 0]) (cL := [0, 0])
    List.length_replicate List.length_replicate List.length_replicate rfl rfl rfl
  dsimp only [Sec8Cfg.ofScratch] at hintro
  sep_apply hintro
  sep_run

/-! ### `sec8ScratchClear`: `O(m)` zeroed teardown of `sec8Scratch` -/

/-- Tear down `sec8Scratch` (when `Φ = ∅`) back to `Assn.free scratch (5 * m + 26) * Assn.free inPhi n`
in `O(m)` time without scanning `inPhi`. -/
wram_def sec8ScratchClear (fIdxClear fZero : ℕ) (scratch, m) {
  phiH := scratch + 24
  bufU := scratch + 26 + 2 * m
  d := fIdxClear(phiH)
  d := fZero(scratch, 24)
  d := fZero(bufU, 3 * m)
  return 0
}

/-- Specification of `sec8ScratchClear`. -/
def sec8ScratchClearSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (inPhi, m, n, idMap) args => ⨆ (scratch : ℕ),
    ⌜args = [scratch, m] ∧ 1 ≤ m ∧ scratch + sec8ScratchWords m ≤ 2 ^ w⌝ *
    sec8Scratch w scratch (Sec8Cfg.ofScratch scratch inPhi m) m n idMap ∅
  post := fun (inPhi, m, n, _) args v => ⨆ (scratch : ℕ),
    ⌜args = [scratch, m] ∧ v = 0⌝ *
    Assn.free scratch (sec8ScratchWords m) *
    Assn.free inPhi n

theorem sec8ScratchClear_meetsPriv {w : ℕ} {p : Program} {f fIdxClear fZero : ℕ}
    (hp : p.procs[f]? = some (sec8ScratchClear fIdxClear fZero))
    (hIdxClear : MeetsPriv w p fIdxClear (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45))
    (hZero : MeetsPriv w p fZero (zeroArraySpec.withCost fun xs _ => 20 * xs.length + 18)) :
    MeetsPriv w p f ((sec8ScratchClearSpec w).withCost fun x _ => 60 * x.2.1 + 650) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxClear' := hIdxClear isPriv
  have hZero' := hZero isPriv
  sep_enter ⟨inPhi, m, n, idMap⟩ with hm1 hscr_end
  sep_words
  unfold sec8ScratchWords at hscr_end
  have h26_lt : 26 < 2 ^ w := by omega
  have h2m_lt : 2 * m < 2 ^ w := by omega
  have h3m_lt : 3 * m < 2 ^ w := by omega
  have hphiH_lt : scratch + 24 < 2 ^ w := by omega
  have hbufU_lt : scratch + 26 + 2 * m < 2 ^ w := by omega
  sep_apply sec8Scratch_eq w scratch (Sec8Cfg.ofScratch scratch inPhi m) m n idMap ∅
  have hbU : bU.length = m := by assumption
  have hbV : bV.length = m := by assumption
  have hbW : bW.length = m := by assumption
  have hrL : rL.length = 8 := by assumption
  have hmL : mL.length = 6 := by assumption
  have hcL : cL.length = 2 := by assumption
  dsimp only [Sec8Cfg.ofScratch]
  sep_apply phiDS_empty_to_free (w := w) (phiH := scratch + 24) (inPhi := inPhi) (m := m) (n := n)
    (idMap := idMap)
  -- Join `[header, rL, mL, cL]` into one 24-word list at `scratch`, and `[bU, bV, bW]` into `3 * m` words at `bufU`
  let preL : List ℕ := (Sec8Cfg.ofScratch scratch inPhi m).header ++ rL ++ mL ++ cL
  let bufL : List ℕ := bU ++ bV ++ bW
  have hpreL_len : preL.length = 24 := by
    simp only [preL, List.length_append, Sec8Cfg.header_length, hrL, hmL, hcL]
  have hbufL_len : bufL.length = 3 * m := by
    simp only [bufL, List.length_append, hbU, hbV, hbW]; omega
  sep_apply (show Assn.list scratch (Sec8Cfg.ofScratch scratch inPhi m).header *
      Assn.list (scratch + 8) rL *
      Assn.list (scratch + 16) mL *
      Assn.list (scratch + 22) cL ≤ Assn.list scratch preL * Assn.gc from by
    simp only [preL, Assn.list_append, Sec8Cfg.header_length, hrL, hmL, List.length_append]
    have ha1 : scratch + 8 + 8 = scratch + 16 := by omega
    have ha2 : scratch + (8 + 8) + 6 = scratch + 22 := by omega
    have ha3 : scratch + (8 + 8) = scratch + 16 := by omega
    rw [ha3, ha2]
    exact Assn.le_mul_gc _)
  sep_apply (show Assn.list (scratch + 26 + 2 * m) bU *
      Assn.list (scratch + 26 + 3 * m) bV *
      Assn.list (scratch + 26 + 4 * m) bW ≤
      Assn.list (scratch + 26 + 2 * m) bufL * Assn.gc from by
    simp only [bufL, Assn.list_append, hbU, hbV, List.length_append]
    have ha1 : scratch + 26 + 2 * m + m = scratch + 26 + 3 * m := by omega
    have ha2 : scratch + 26 + 2 * m + (m + m) = scratch + 26 + 4 * m := by omega
    rw [ha1, ha2]
    exact Assn.le_mul_gc _)
  sep_step; sep_step
  sep_step from (m, (∅ : Finset ℕ))
  sep_step from preL
  sep_step from bufL
  rw [hpreL_len, hbufL_len]
  sep_apply free_join_sec8_blocks scratch m
  simp only [Finset.card_empty]
  sep_run

end Vizing.Sec8Prog
