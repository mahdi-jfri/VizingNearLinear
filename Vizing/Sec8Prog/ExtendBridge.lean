module

public import Vizing.Sec8Prog.Module
public import Vizing.ExtendProg.CalleeSpecs

/-!
# Bridge discharging `Extend-To`'s `ColorUFansProgMeetsTail` (`Vizing/ExtendProg/CalleeSpecs.lean`)

Discharges `Vizing.ExtendProg.ColorUFansProgMeetsTail` for any program placing `sec8Mod`,
`ds9CoreMods`, and `nextPow2Mask` (`Sec8Placed p idx`) — and concretely for the standalone
natively non-recursive program `sec8Prog` — using `idx "colorUFansExtend"` (`colorUFansExtendAdapter`
calling `colorUFansProg`).

## Argument-order adapter

`Vizing.ExtendProg.colorUFansProgOSpec` passes `[cH, uH, Δ, vScrP, eScrP]`, whereas
`colorUFansProg` expects `[cH, uH, scratch, inPhi, Δ]` (`[cH, uH, eScrP, vScrP, Δ]`).
`colorUFansExtendAdapter` simply reorders the arguments and passes `Δ` directly to
`colorUFansProg` (using the `Δ ≤ cCfg.m` precondition of `colorUFansProgOSpec`).

Main declarations:
* `sec8ColorUFansProgCfg`: concrete `ColorUFansProgCfg` (`5 * m + 26` edge scratch, `1 * n` vertex
  scratch, `colorDenom = 864`, `constUf = 44168775`, `wordBound = 225 * m + 20`).
* `sec8_placed_colorUFansProgMeetsTail`: proves `ColorUFansProgMeetsTail` for any `Sec8Placed p idx`.
* `sec8Prog_colorUFansProgMeetsTail`: concrete instance for `sec8Prog`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.ExtendProg

namespace Vizing.Sec8Prog

/-- Concrete `ColorUFansProgCfg` realized by `idx "colorUFansExtend"` in `sec8Mod` (with concrete
DS9 deletion cost `cDel = 1350`). -/
def sec8ColorUFansProgCfg : ColorUFansProgCfg where
  scratchSlope := 5
  scratchConst := 26
  vertArrays := 1
  colorDenom := 864
  hColorDenom := by omega
  constUf := colorUFansExtendConstUf 1350
  hConstUf := by unfold colorUFansExtendConstUf colorUFansTimeConst; omega
  wordN := 0
  wordM := 225
  wordConst := 20

/-- **Discharge `Extend-To`'s `ColorUFansProgMeetsTail` hypothesis** for any program `p` placing
`sec8Mod`, `ds9CoreMods`, and `nextPow2Mask` (`Sec8Placed p idx`), for every word size `w`,
every private-address predicate `isPriv : ℕ → Bool`, and any dictionary parameters `memSize`,
`kMin`. -/
theorem sec8_placed_colorUFansProgMeetsTail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    ColorUFansProgMeetsTail sec8ColorUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p
      (idx "colorUFansExtend") := by
  unfold ColorUFansProgMeetsTail
  by_cases hw : 16 < 2 ^ w
  · have hbase := sec8_placed_colorUFansExtend_tail hw hP isPriv memSize kMin colorBound keyBound
    refine hbase.conseq (fun x args ds => ?_) (fun x args ds v ds' => ?_)
      (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    · rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ⟩
      dsimp only [colorUFansProgOSpec, colorUFansExtendOSpec]
      refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
        Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, _, _, hκ, hΔ3, hΔm, hdeg, hsep, hfans, hUpos, hwb⟩ => ?_
      have hwb' : 225 * cCfg.m + 20 < 2 ^ w := by
        simpa [sec8ColorUFansProgCfg, ColorUFansProgCfg.wordBound] using hwb
      have hv : sec8ColorUFansProgCfg.vertScratchSize cCfg.n = cCfg.n := by
        simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.vertScratchSize]
      have he : sec8ColorUFansProgCfg.edgeScratchSize cCfg.m = sec8ScratchWords cCfg.m := rfl
      rw [hv, he]
      exact Assn.le_pure_mul ⟨hargs, by omega, by omega, by omega, by omega, hdeg, hsep, hfans, hUpos, hwb'⟩ le_rfl
    · rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ⟩
      dsimp only [colorUFansProgOSpec, colorUFansExtendOSpec]
      refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
        Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
        Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun U' =>
        Assn.iSup_le_iff'.mpr fun idMap' => ?_
      refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
        (Assn.le_iSup_of χ' (Assn.le_iSup_of U' (Assn.le_iSup_of idMap' ?_))))))
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, _, hExt, _, _, hpres⟩ => ?_
      have hv : sec8ColorUFansProgCfg.vertScratchSize cCfg.n = cCfg.n := by
        simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.vertScratchSize]
      have he : sec8ColorUFansProgCfg.edgeScratchSize cCfg.m = sec8ScratchWords cCfg.m := rfl
      rw [hv, he]
      exact Assn.le_pure_mul ⟨hargs, hExt, hpres⟩ le_rfl
  · -- When `¬ (16 < 2 ^ w)`, `sec8ColorUFansProgCfg.wordBound cCfg.n cCfg.m < 2 ^ w` is vacuous
    have hmem : ("colorUFansExtend", fun idx => colorUFansExtendAdapter (idx "colorUFans")) ∈
        sec8Mod.procs := by simp [sec8Mod]
    have hnotH : (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx "colorUFansExtend") = false :=
      hP.notHashSec8 "colorUFansExtend" (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hproc : p.procs[idx "colorUFansExtend"]? =
        some (colorUFansExtendAdapter (idx "colorUFans")) :=
      hP.sec8 "colorUFansExtend" _ hmem
    refine OMeetsTail.of_body (rdictOracle_call_of_not_isHash hnotH) hproc fun x args ds => ?_
    rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ⟩
    intro st ds' h hf c _ hPre
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [colorUFansProgOSpec] at hPre
    obtain ⟨cH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨uH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h20 : 20 ≤ sec8ColorUFansProgCfg.wordBound cCfg.n cCfg.m := by
      simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.wordBound]
    omega

/-- Wrapper structure holding `Extend-To`'s `ColorUFansProgMeetsTail` hypothesis for a placed
Section 8 module (keeps `whnf` `O(1)` when instantiated at concrete `sec8Prog` / `sec8Idx`). -/
structure Sec8ExtendSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  colorUFans : ColorUFansProgMeetsTail sec8ColorUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound)
    isPriv w p (idx "colorUFansExtend")

/-- Placed wrapper bundle discharging `Extend-To`'s `ColorUFansProgMeetsTail`. -/
theorem sec8_placed_extend_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8ExtendSpecs w p idx isPriv memSize kMin colorBound keyBound :=
  ⟨sec8_placed_colorUFansProgMeetsTail hP isPriv memSize kMin colorBound keyBound⟩

/-- Concrete non-vacuous discharge of `Extend-To`'s `ColorUFansProgMeetsTail` hypothesis on the
standalone natively non-recursive program `sec8Prog`. -/
theorem sec8Prog_extend_specs {w : ℕ} (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8ExtendSpecs w sec8Prog sec8Idx isPriv memSize kMin colorBound keyBound :=
  sec8_placed_extend_specs sec8Prog_placed isPriv memSize kMin colorBound keyBound

end Vizing.Sec8Prog
