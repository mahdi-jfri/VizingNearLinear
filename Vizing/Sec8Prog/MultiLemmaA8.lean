module

public import Vizing.Sec8Prog.ExtendBridge
public import WordRAM.Sep.OracleProbSpec
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph `Color-U-Fans` (Lemma A.8 and Multigraph Lemma 10.1) on the WordRAM program

Formalizes **Lemma A.8** (`vizing-for-multi.tex:91-93`) and the multigraph form of **Lemma 10.1**
(`logn.tex:29-55`, `Vizing/ColorUFans/MultiLemma10_1.lean`) on the WordRAM procedures of
`Vizing/Sec8Prog/`, operating on `ColoringDS` in `PaletteMode.multi` (`cap(u) = min(2 deg(u), κ)`)
with palette size `κ = Δ + μ` (`μ ≤ Δ`, `2 ≤ Δ`):

1. **Multigraph Lemma 10.1 on `colorUFansProg` directly (`idx "colorUFans"`):**
   - `multiColorUFansDirectOSpec`, `colorUFansProg_lemma_10_1_multi_tail`, and
     `sec8_placed_colorUFans_lemma_10_1_multi_tail`: proves `OMeetsTail` under
     `rdictOracle w dp isPriv` with `α = colorUFansTimeConst cDel * m = O(m)` and
     `β = |U| / 100` for any loopless multigraph in `PaletteMode.multi` with `κ = Δ + μ`.
2. **Discharge of `Vizing.ExtendProg.MultiColorUFansProgMeetsTail` (`idx "colorUFansExtend"`):**
   - `sec8_placed_multiColorUFansProgMeetsTail`: discharges
     `Vizing.ExtendProg.MultiColorUFansProgMeetsTail` (`Vizing/ExtendProg/CalleeSpecs.lean`,
     with `Δ ≤ cCfg.m` and `dictPreservesTag23`) for any program `p` satisfying `Sec8Placed p idx`,
     for every `w` and every `isPriv : ℕ → Bool`.
3. **Lemma A.8 (`vizing-for-multi.tex:91-93`) on the WordRAM program (`OMeetsP`):**
   - `lemmaA8Budget`: `2 * constUf * (100 * d + 1) * m * (Nat.log 2 (max n 2) + 1) = O(m log n)`.
   - `sec8_placed_lemma_A_8_prog`: for every constant `d : ℕ`, with failure probability at most
     `((max cCfg.n 2 : ℝ≥0∞) ^ d)⁻¹`, `idx "colorUFansExtend"` halts within
     `lemmaA8Budget sec8ColorUFansProgCfg.constUf d cCfg.n m` oracle steps and extends `χ` to at
     least `⌈|U| / 864⌉` newly colored edges, returning all scratch zeroed.
   - `Sec8MultiSpecs`, `sec8_placed_multi_specs`, and concrete non-vacuous `sec8Prog_multi_specs`
     on the standalone natively non-recursive program `sec8Prog`, plus
     `multiColorUFans_pure_satisfiable` on a loopless multigraph with parallel edges (`Δ = 3, μ = 2`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.ExtendProg Real
open scoped ENNReal

namespace Vizing.Sec8Prog

/-! ### 1. Multigraph Lemma 10.1 directly on `colorUFansProg` (`idx "colorUFans"`) -/

/-- Direct multigraph `OSpec` for `colorUFansProg(cH, uH, scratch, inPhi, Δ)` in
`PaletteMode.multi` with palette `κ = Δ + μ` (`μ ≤ Δ`, `2 ≤ Δ ≤ 2 * m`). -/
def multiColorUFansDirectOSpec (w : ℕ) :
    OSpec DictState (ColorUFansCallData × ℕ) where
  pre := fun (d, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (scratch : ℕ) (inPhi : ℕ),
      ⌜args = [cH, uH, scratch, inPhi, d.Δ] ∧
        d.cCfg.mode = .multi ∧
        d.cCfg.κ = d.Δ + μ ∧
        2 ≤ d.Δ ∧ μ ≤ d.Δ ∧ d.Δ ≤ 2 * d.cCfg.m ∧
        (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧
        1 ≤ d.U₀.card ∧
        d.G.IsPartialColoring d.cCfg.κ d.χ₀ ∧
        d.G.IsSeparableUFans d.cCfg.κ d.χ₀ d.U₀ ∧
        scratch + sec8ScratchWords d.cCfg.m ≤ 2 ^ w ∧
        128 * d.cCfg.m + 48 * d.Δ < 2 ^ w ∧ 15 < 2 ^ w⌝ *
      coloringDS w cH d.cCfg d.G d.χ₀ ds *
      uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
      Assn.free scratch (sec8ScratchWords d.cCfg.m) *
      Assn.free inPhi d.cCfg.n
  post := fun (d, _) args ds₀ v ds' => colorUFansPost w d args ds₀ v ds'

/-- **Multigraph Lemma 10.1 (`logn.tex:29-55`; Appendix A, Lemma A.8) on `colorUFansProg`**:
specializes `colorUFansProg_lemma_10_1_tail` to `PaletteMode.multi` with `κ = Δ + μ` (`μ ≤ Δ`),
preserving the linear time threshold `colorUFansTimeConst cDel * m` and tail exponent `|U₀| / 100`.

Departure from the paper: Inherits the repaired `colorUFansProg` (the `2 * curLam < lam0` guard in
Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in Algorithm 7, and the merge-blocking
repair in Algorithm 8 with `⌈μ / 3⌉` in Lemma 8.9). The `O(m)` threshold and `exp(-δ · |U₀| / 100)`
tail of Lemma 10.1 stand unchanged. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8",
"`Prime-U-Fans`", and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem colorUFansProg_lemma_10_1_multi_tail {w : ℕ} {dp : RDictProcs} {p : Program}
    {f cDel : ℕ} (isPriv : ℕ → Bool)
    (hBase : OMeetsTail (rdictOracle w dp isPriv) w p f (colorUFansSpec w)
      (fun d _ _ => ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ))
      (fun d _ _ => (d.U₀.card : ℝ) / 100)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (multiColorUFansDirectOSpec w)
      (fun (d, _) _ _ => ((colorUFansTimeConst cDel * d.cCfg.m : ℕ) : ℝ))
      (fun (d, _) _ _ => (d.U₀.card : ℝ) / 100) := by
  unfold OMeetsTail at hBase ⊢
  cases hO : (rdictOracle w dp isPriv).call f with
  | some fn =>
    rw [hO] at hBase
    intro ⟨d, μ⟩ args ds h hf c hc hPre hd hok mem hin hmem hargs
    have hPre' : (colorUFansSpec w).pre d args ds h c := by
      dsimp only [multiColorUFansDirectOSpec] at hPre
      dsimp only [colorUFansSpec, colorUFansPre]
      obtain ⟨cH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
      obtain ⟨uH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
      obtain ⟨scr, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
      obtain ⟨inP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
      obtain ⟨⟨ha, _, hκ, hΔ2, hμΔ, hΔ2m, hdeg, hU1, hpart, hsep, hscr, h128, hw15⟩, hmem'⟩ :=
        Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
      refine (Assn.iSup_apply _ _ _).mpr ⟨cH, (Assn.iSup_apply _ _ _).mpr ⟨uH,
        (Assn.iSup_apply _ _ _).mpr ⟨scr, (Assn.iSup_apply _ _ _).mpr ⟨inP, ?_⟩⟩⟩⟩
      have h1 : (⌜args = [cH, uH, scr, inP, d.Δ] ∧
          2 ≤ d.Δ ∧ d.Δ ≤ d.cCfg.κ ∧ d.cCfg.κ ≤ 2 * d.Δ ∧
          d.Δ ≤ 2 * d.cCfg.m ∧ (∀ v < d.cCfg.n, d.G.deg v ≤ d.Δ) ∧ 1 ≤ d.U₀.card ∧
          d.G.IsPartialColoring d.cCfg.κ d.χ₀ ∧ d.G.IsSeparableUFans d.cCfg.κ d.χ₀ d.U₀ ∧
          scr + sec8ScratchWords d.cCfg.m ≤ 2 ^ w ∧
          128 * d.cCfg.m + 48 * d.Δ < 2 ^ w ∧ 15 < 2 ^ w⌝ *
          (coloringDS w cH d.cCfg d.G d.χ₀ ds *
            (uCompDS w uH d.cCfg d.uCfg d.G d.χ₀ (d.U₀.image UComponent.fan) d.idMap₀ ds *
              (Assn.free scr (sec8ScratchWords d.cCfg.m) * Assn.free inP d.cCfg.n)))) h c :=
        Assn.pure_mul_apply.mpr ⟨⟨ha, hΔ2, by omega, by omega, hΔ2m, hdeg,
          hU1, hpart, hsep, hscr, h128, hw15⟩, hmem'⟩
      simpa only [mul_assoc] using h1
    exact hBase d args ds h hf c hc hPre' hd hok mem hin hmem hargs
  | none =>
    rw [hO] at hBase
    obtain ⟨body, hproc, hspec⟩ := hBase
    refine ⟨body, hproc, fun ⟨d, μ⟩ args ds₀ => ?_⟩
    refine (hspec d args ds₀).mono_pre fun ρ ds => ?_
    dsimp only [multiColorUFansDirectOSpec, colorUFansSpec, colorUFansPre]
    simp only [Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
      Assn.iSup_le_iff'.mpr fun scr => Assn.iSup_le_iff'.mpr fun inP => ?_
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of scr (Assn.le_iSup_of inP ?_)))
    refine Assn.pure_mul_le.mpr fun hρds => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ha, _, hκ, hΔ2, hμΔ, hΔ2m, hdeg, hU1, hpart, hsep, hscr,
        h128, hw15⟩ => ?_
    exact Assn.le_pure_mul hρds
      (Assn.le_pure_mul ⟨ha, hΔ2, by omega, by omega, hΔ2m, hdeg, hU1, hpart, hsep,
        hscr, h128, hw15⟩ le_rfl)

/-- Placed multigraph Lemma 10.1 directly on `idx "colorUFans"` whenever `Sec8Placed p idx`. -/
theorem sec8_placed_colorUFans_lemma_10_1_multi_tail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hw : 16 < 2 ^ w) (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFans")
      (multiColorUFansDirectOSpec w)
      (fun (d, _) _ _ => ((colorUFansTimeConst 1350 * d.cCfg.m : ℕ) : ℝ))
      (fun (d, _) _ _ => (d.U₀.card : ℝ) / 100) :=
  colorUFansProg_lemma_10_1_multi_tail isPriv
    (sec8_placed_colorUFans_lemma_10_1_tail hw hP isPriv memSize kMin colorBound keyBound)

/-! ### 3. Discharge of `MultiColorUFansProgMeetsTail` for `idx "colorUFansExtend"` -/

/-- **Discharge multigraph `Extend-To`'s `MultiColorUFansProgMeetsTail` hypothesis** for any program
`p` placing `sec8Mod`, `ds9CoreMods`, and `nextPow2Mask` (`Sec8Placed p idx`), for every word size
`w`, every private-address predicate `isPriv : ℕ → Bool`, and any dictionary parameters `memSize`,
`kMin`. -/
theorem sec8_placed_multiColorUFansProgMeetsTail {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    MultiColorUFansProgMeetsTail sec8ColorUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p
      (idx "colorUFansExtend") := by
  unfold MultiColorUFansProgMeetsTail
  by_cases hw : 16 < 2 ^ w
  · have hbase := sec8_placed_colorUFansExtend_tail hw hP isPriv memSize kMin colorBound keyBound
    unfold OMeetsTail at hbase ⊢
    have hmem : ("colorUFansExtend", fun idx => colorUFansExtendAdapter (idx "colorUFans")) ∈
        sec8Mod.procs := by simp [sec8Mod]
    have hnotH : (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx "colorUFansExtend") = false :=
      hP.notHashSec8 "colorUFansExtend" (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    rw [rdictOracle_call_of_not_isHash hnotH] at hbase ⊢
    obtain ⟨body, hproc, hspec⟩ := hbase
    refine ⟨body, hproc, fun ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩ args ds₀ => ?_⟩
    refine (hspec (cCfg, uCfg, G, χ, U, idMap, Δ) args ds₀).conseq
      (fun ρ ds => ?_) (fun o _ ds' => ?_) le_rfl le_rfl
    · refine le_trans ?_ (Assn.le_mul_gc _)
      dsimp only [multiColorUFansProgOSpec, colorUFansExtendOSpec]
      simp only [Assn.mul_iSup]
      refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
        Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP => ?_
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP ?_)))
      refine Assn.pure_mul_le.mpr fun hρds => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, _, hκ, hΔ2, hΔm, hμΔ, hdeg, hsep, hfans, hUpos, hwb⟩ => ?_
      have hwb' : 225 * cCfg.m + 20 < 2 ^ w := by
        simpa [sec8ColorUFansProgCfg, ColorUFansProgCfg.wordBound] using hwb
      have hv : sec8ColorUFansProgCfg.vertScratchSize cCfg.n = cCfg.n := by
        simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.vertScratchSize]
      have he : sec8ColorUFansProgCfg.edgeScratchSize cCfg.m = sec8ScratchWords cCfg.m := rfl
      rw [hv, he]
      exact Assn.le_pure_mul hρds
        (Assn.le_pure_mul ⟨hargs, hΔ2, by omega, by omega, by omega, hdeg, hsep, hfans, hUpos, hwb'⟩ le_rfl)
    · refine le_trans ?_ (Assn.le_mul_gc _)
      dsimp only [multiColorUFansProgOSpec, colorUFansExtendOSpec]
      refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
        Assn.iSup_le_iff'.mpr fun vScrP => Assn.iSup_le_iff'.mpr fun eScrP =>
        Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun U' =>
        Assn.iSup_le_iff'.mpr fun idMap' => ?_
      refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
        (Assn.le_iSup_of χ' (Assn.le_iSup_of U' (Assn.le_iSup_of idMap' ?_))))))
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hargs, _, hExt, _, _, hpres⟩ => ?_
      have hv : sec8ColorUFansProgCfg.vertScratchSize cCfg.n = cCfg.n := by
        simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.vertScratchSize]
      have he : sec8ColorUFansProgCfg.edgeScratchSize cCfg.m = sec8ScratchWords cCfg.m := rfl
      rw [hv, he]
      exact Assn.le_pure_mul ⟨hargs, hExt, hpres⟩ le_rfl
  · have hmem : ("colorUFansExtend", fun idx => colorUFansExtendAdapter (idx "colorUFans")) ∈
        sec8Mod.procs := by simp [sec8Mod]
    have hnotH : (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx "colorUFansExtend") = false :=
      hP.notHashSec8 "colorUFansExtend" (List.mem_map.mpr ⟨_, hmem, rfl⟩)
    have hproc : p.procs[idx "colorUFansExtend"]? =
        some (colorUFansExtendAdapter (idx "colorUFans")) :=
      hP.sec8 "colorUFansExtend" _ hmem
    refine OMeetsTail.of_body (rdictOracle_call_of_not_isHash hnotH) hproc fun x args ds => ?_
    rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩
    intro st ds' h hf c _ hPre
    obtain ⟨_, hPre⟩ := Assn.pure_mul_apply.mp hPre
    dsimp only [multiColorUFansProgOSpec] at hPre
    obtain ⟨cH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨uH, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨vScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨eScrP, hPre⟩ := (Assn.iSup_apply _ _ _).mp hPre
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _, hwb⟩, _⟩ :=
      Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hPre)
    have h20 : 20 ≤ sec8ColorUFansProgCfg.wordBound cCfg.n cCfg.m := by
      simp [sec8ColorUFansProgCfg, ColorUFansProgCfg.wordBound]
    omega

/-! ### 4. **Lemma A.8 (`vizing-for-multi.tex:91-93`)** on the WordRAM program (`OMeetsP`) -/

/-- Explicit `O(m log n)` oracle-step budget for Lemma A.8 (`vizing-for-multi.tex:91-93`) at high-
probability exponent `d : ℕ`: `2 * constUf * (100 * d + 1) * m * (log₂ (max n 2) + 1)`. -/
def lemmaA8Budget (constUf d n m : ℕ) : ℕ :=
  2 * constUf * (100 * d + 1) * m * (Nat.log 2 (max n 2) + 1)

private theorem zeroCredit_multiColorUFansPre (cfg : ColorUFansProgCfg) (w : ℕ)
    (x : ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ)
    (args : List ℕ) (ds : DictState) :
    Assn.ZeroCredit ((multiColorUFansProgOSpec cfg w).pre x args ds) := by
  rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩
  dsimp only [multiColorUFansProgOSpec]
  exact Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
    Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
            (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _)

private theorem lemmaA8_real_bounds {constUf d n m uCard : ℕ} (hd : 1 ≤ d) (hU : 1 ≤ uCard) :
    let n2 := max n 2
    let δ : ℝ := 100 * (d : ℝ) * Real.log (n2 : ℝ)
    0 < δ ∧
    (1 + δ) * (2 * ((constUf : ℝ) * (m : ℝ))) ≤ ((lemmaA8Budget constUf d n m + 1 : ℕ) : ℝ) ∧
    ENNReal.ofReal (Real.exp (-δ * ((uCard : ℝ) / 100))) ≤ ((n2 : ℝ≥0∞) ^ d)⁻¹ := by
  intro n2 δ
  have hn2_ge2 : 2 ≤ n2 := le_max_right _ _
  have hn2_gt1 : (1 : ℝ) < (n2 : ℝ) := by exact_mod_cast (by omega : 1 < n2)
  have hlog_pos : 0 < Real.log (n2 : ℝ) := Real.log_pos hn2_gt1
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hδ_pos : 0 < δ := by positivity
  have hlog_le : Real.log (n2 : ℝ) ≤ (Nat.log 2 n2 + 1 : ℝ) := by
    have hpow : (n2 : ℝ) < (2 : ℝ) ^ (Nat.log 2 n2 + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) n2
    have h1 : Real.log (n2 : ℝ) ≤ ((Nat.log 2 n2 + 1 : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by linarith) hpow.le
      rwa [Real.log_pow] at h
    have hlog2 : Real.log 2 ≤ 1 := le_trans Real.log_two_lt_d9.le (by norm_num)
    push_cast at h1
    nlinarith
  have hbud_ge : (1 + δ) * (2 * ((constUf : ℝ) * (m : ℝ))) ≤
      ((lemmaA8Budget constUf d n m + 1 : ℕ) : ℝ) := by
    have h1 : 1 + δ ≤ (100 * (d : ℝ) + 1) * (Nat.log 2 n2 + 1 : ℝ) := by
      dsimp only [δ]
      have hl_ge1 : (1 : ℝ) ≤ (Nat.log 2 n2 + 1 : ℝ) := by
        linarith [Nat.cast_nonneg (α := ℝ) (Nat.log 2 n2)]
      nlinarith
    have h2 : (lemmaA8Budget constUf d n m : ℝ) =
        2 * (constUf : ℝ) * ((100 * (d : ℝ) + 1) * (Nat.log 2 n2 + 1 : ℝ)) * (m : ℝ) := by
      dsimp only [lemmaA8Budget, n2]; push_cast; ring
    have hcm_nn : 0 ≤ 2 * ((constUf : ℝ) * (m : ℝ)) := by positivity
    push_cast
    nlinarith
  have hexp_le : ENNReal.ofReal (Real.exp (-δ * ((uCard : ℝ) / 100))) ≤ ((n2 : ℝ≥0∞) ^ d)⁻¹ := by
    have hU1 : (1 : ℝ) ≤ (uCard : ℝ) := by exact_mod_cast hU
    have harg : -δ * ((uCard : ℝ) / 100) ≤ -((d : ℝ) * Real.log (n2 : ℝ)) := by
      dsimp only [δ]
      have hpos : 0 ≤ (d : ℝ) * Real.log (n2 : ℝ) := by positivity
      nlinarith
    have hreal : Real.exp (-δ * ((uCard : ℝ) / 100)) ≤ ((n2 : ℝ) ^ d)⁻¹ := by
      calc Real.exp (-δ * ((uCard : ℝ) / 100))
          ≤ Real.exp (-((d : ℝ) * Real.log (n2 : ℝ))) := Real.exp_le_exp.mpr harg
        _ = (Real.exp ((d : ℝ) * Real.log (n2 : ℝ)))⁻¹ := Real.exp_neg _
        _ = ((n2 : ℝ) ^ d)⁻¹ := by
            rw [← Real.log_pow, Real.exp_log (by positivity)]
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_natCast]
  exact ⟨hδ_pos, hbud_ge, hexp_le⟩

/-- **Lemma A.8 (`vizing-for-multi.tex:91-93`) on the WordRAM program (`OMeetsP`)**:
for any program `p` with `Sec8Placed p idx`, any word size `w`, any private-address predicate
`isPriv`, and any high-probability exponent `d : ℕ`, `idx "colorUFansExtend"` operates on any
loopless multigraph in `PaletteMode.multi` with palette `κ = Δ + μ` (`2 ≤ Δ`, `μ ≤ Δ`) and
extends `χ` to at least `⌈|U| / 864⌉ = Ω(|U|)` newly colored edges within
`lemmaA8Budget sec8ColorUFansProgCfg.constUf d cCfg.n m = O(m log n)` oracle steps, with failure
probability at most `((max cCfg.n 2 : ℝ≥0∞) ^ d)⁻¹`, returning all scratch zeroed.

Departure from the paper: Inherits the repaired `colorUFansProg` (the `2 * curLam < lam0` guard in
Algorithm 6, the `P_v = P_w` and empty-path conflict repairs in Algorithm 7, and the merge-blocking
repair in Algorithm 8 with `⌈μ / 3⌉` in Lemma 8.9). The `O(m log n)` high-probability statement of
Lemma A.8 stands unchanged. See `corrections/paper.md`, "Claim 8.2 and Lemma 8.8",
"`Prime-U-Fans`", and "`Activate-U-Fans`, Lemmas 8.9 and 8.10". -/
theorem sec8_placed_lemma_A_8_prog {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed p idx) (isPriv : ℕ → Bool) (d : ℕ)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    OMeetsP (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFansExtend")
      ((multiColorUFansProgOSpec sec8ColorUFansProgCfg w).withCost fun x _ =>
        lemmaA8Budget sec8ColorUFansProgCfg.constUf d x.1.n x.2.2.1.edges.card)
      (fun x _ _ => (((max x.1.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹) := by
  have hTail := sec8_placed_multiColorUFansProgMeetsTail (w := w) hP isPriv memSize kMin colorBound keyBound
  unfold MultiColorUFansProgMeetsTail OMeetsTail at hTail
  have hmem : ("colorUFansExtend", fun idx => colorUFansExtendAdapter (idx "colorUFans")) ∈
      sec8Mod.procs := by simp [sec8Mod]
  have hnotH : (rdictProcsOfIdx idx memSize kMin colorBound keyBound).isHash (idx "colorUFansExtend") = false :=
    hP.notHashSec8 "colorUFansExtend" (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  rw [rdictOracle_call_of_not_isHash hnotH] at hTail
  obtain ⟨body, hproc, hspec⟩ := hTail
  refine OMeetsP.of_body (rdictOracle_call_of_not_isHash hnotH) hproc fun x args ds₀ => ?_
  rcases x with ⟨cCfg, uCfg, G, χ, U, idMap, Δ, μ⟩
  by_cases hd0 : d = 0
  · subst hd0
    intro st ds h hf c _ _ _ _ _
    simp only [pow_zero, inv_one]
    exact MeasureTheory.prob_le_one
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    intro st ds h hf c hpre hd hin hok hw
    -- Extract `1 ≤ U.card` from `multiColorUFansProgOSpec.pre`
    have hUpos : 1 ≤ U.card := by
      obtain ⟨_, hpre'⟩ := Assn.pure_mul_apply.mp hpre
      simp only [OSpec.withCost] at hpre'
      rw [mul_comm] at hpre'
      have hpre'' := Assn.credits_mul_apply.mp hpre'
      dsimp only [multiColorUFansProgOSpec] at hpre''
      obtain ⟨cH, hpre''⟩ := (Assn.iSup_apply _ _ _).mp hpre''
      obtain ⟨uH, hpre''⟩ := (Assn.iSup_apply _ _ _).mp hpre''
      obtain ⟨vScrP, hpre''⟩ := (Assn.iSup_apply _ _ _).mp hpre''
      obtain ⟨eScrP, hpre''⟩ := (Assn.iSup_apply _ _ _).mp hpre''
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, hU1, _⟩, _⟩ :=
        Assn.pure_mul_apply.mp (by simpa only [mul_assoc] using hpre'')
      exact hU1
    obtain ⟨hδ_pos, hbud, hexp⟩ := lemmaA8_real_bounds
      (constUf := sec8ColorUFansProgCfg.constUf) (n := cCfg.n) (m := G.edges.card) hd1 hUpos
    have hP0 : ∀ ρ ds', Assn.ZeroCredit
        (⌜ρ = argRegs args ∧ ds' = ds₀⌝ *
          (multiColorUFansProgOSpec sec8ColorUFansProgCfg w).pre
            (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds₀) := fun _ _ =>
      Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (zeroCredit_multiColorUFansPre sec8ColorUFansProgCfg w _ args ds₀)
    have htp := (hspec (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds₀).to_otriP hP0 hδ_pos hbud
    have hpre_shift :
        ($ (lemmaA8Budget sec8ColorUFansProgCfg.constUf d cCfg.n G.edges.card : ℤ) *
          (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
            (multiColorUFansProgOSpec sec8ColorUFansProgCfg w).pre
              (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds₀)) h c := by
      simp only [OSpec.withCost] at hpre
      have hcomm :
          (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
            ((multiColorUFansProgOSpec sec8ColorUFansProgCfg w).pre
              (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds₀ *
              $ (lemmaA8Budget sec8ColorUFansProgCfg.constUf d cCfg.n G.edges.card : ℤ))) =
          ($ (lemmaA8Budget sec8ColorUFansProgCfg.constUf d cCfg.n G.edges.card : ℤ) *
            (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
              (multiColorUFansProgOSpec sec8ColorUFansProgCfg w).pre
                (cCfg, uCfg, G, χ, U, idMap, Δ, μ) args ds₀)) := by ac_rfl
      rw [← hcomm]
      exact hpre
    exact le_trans (htp st ds h hf c hpre_shift hd hin hok hw) hexp

/-! ### 5. Bundled multigraph specs (`Sec8MultiSpecs`) and concrete `sec8Prog` instantiation -/

/-- Bundle of multigraph Section 8 specifications for a placed module:
1. `multiColorUFans_direct`: multigraph Lemma 10.1 directly on `idx "colorUFans"`.
2. `multiColorUFans_extend`: `MultiColorUFansProgMeetsTail` on `idx "colorUFansExtend"` (callee of
   multigraph `Extend-To`, Lemma A.9).
3. `lemma_A_8_prog`: full `O(m log n)` w.h.p. Lemma A.8 (`OMeetsP`) for every `d : ℕ`. -/
structure Sec8MultiSpecs (w : ℕ) (p : Program) (idx : String → ℕ) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) : Prop where
  multiColorUFans_direct : 16 < 2 ^ w →
    OMeetsTail (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFans")
      (multiColorUFansDirectOSpec w)
      (fun (d, _) _ _ => ((colorUFansTimeConst 1350 * d.cCfg.m : ℕ) : ℝ))
      (fun (d, _) _ _ => (d.U₀.card : ℝ) / 100)
  multiColorUFans_extend :
    MultiColorUFansProgMeetsTail sec8ColorUFansProgCfg (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv w p
      (idx "colorUFansExtend")
  lemma_A_8_prog : ∀ d : ℕ,
    OMeetsP (rdictOracle w (rdictProcsOfIdx idx memSize kMin colorBound keyBound) isPriv) w p (idx "colorUFansExtend")
      ((multiColorUFansProgOSpec sec8ColorUFansProgCfg w).withCost fun x _ =>
        lemmaA8Budget sec8ColorUFansProgCfg.constUf d x.1.n x.2.2.1.edges.card)
      (fun x _ _ => (((max x.1.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹)

/-- Master placed multigraph Section 8 specification bundle (Lemma A.8 and multigraph Lemma 10.1). -/
theorem sec8_placed_multi_specs {w : ℕ} {p : Program} {idx : String → ℕ}
    (hP : Sec8Placed p idx) (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8MultiSpecs w p idx isPriv memSize kMin colorBound keyBound :=
  ⟨fun hw => sec8_placed_colorUFans_lemma_10_1_multi_tail hw hP isPriv memSize kMin colorBound keyBound,
   sec8_placed_multiColorUFansProgMeetsTail hP isPriv memSize kMin colorBound keyBound,
   fun d => sec8_placed_lemma_A_8_prog hP isPriv d memSize kMin colorBound keyBound⟩

/-- Concrete non-vacuous multigraph Section 8 specification bundle (including Lemma A.8 and
`MultiColorUFansProgMeetsTail`) on the standalone natively non-recursive program `sec8Prog`. -/
theorem sec8Prog_multi_specs {w : ℕ} (isPriv : ℕ → Bool)
    (memSize : ℕ → ℕ := fun k => 703 * k + 716) (kMin : ℕ := 2)
    (colorBound : Option ℕ := none) (keyBound : Option ℕ := none) :
    Sec8MultiSpecs w sec8Prog sec8Idx isPriv memSize kMin colorBound keyBound :=
  sec8_placed_multi_specs sec8Prog_placed isPriv memSize kMin colorBound keyBound

/-! ### 6. Non-vacuity of the multigraph pure preconditions (`Δ = 3, μ = 2, κ = 5`) -/

/-- Witness verifying that the pure graph/palette preconditions of `multiColorUFansProgOSpec`
hold simultaneously on a genuine loopless multigraph with parallel edges (`n = 3`, `m = 3`,
`Δ = 3`, `μ = 2`, `κ = 5`, `PaletteMode.multi`, `¬ G.IsSimple`). -/
theorem multiColorUFans_pure_satisfiable :
    ∃ (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (U : Finset (UComponent ℕ ℕ)),
      G.edges = Finset.range 3 ∧
      ¬ G.IsSimple ∧
      (∀ v < 3, G.deg v ≤ 3) ∧
      G.IsPartialColoring (3 + 2) χ ∧
      G.IsSeparable (3 + 2) χ U ∧
      IsUFanOnly U ∧
      1 ≤ U.card := by
  let G : EdgeGraph ℕ ℕ :=
    { edges := Finset.range 3
      ends := fun i => if i = 1 then s(0, 2) else s(0, 1)
      loopless := fun i hi => by
        have hlt : i < 3 := Finset.mem_range.mp hi
        interval_cases i <;> decide }
  let χ : ℕ → Option ℕ := fun i => if i = 2 then some 5 else none
  let f : UFan ℕ ℕ := ⟨0, 1, 2, 0, 1, 1, 2⟩
  refine ⟨G, χ, {.fan f}, rfl, ?_, ?_, ?_, ?_, ?_, by simp⟩
  · intro hsimp
    have h02 := hsimp (e₁ := 0) (e₂ := 2) (by decide) (by decide) (by decide)
    exact absurd h02 (by decide)
  · intro v hv
    have hle : G.deg v ≤ G.edges.card := deg_le_edges_card G v
    simpa [G] using hle
  · refine ⟨?_, ?_⟩
    · intro e he c hc
      have hlt : e < 3 := Finset.mem_range.mp he
      interval_cases e <;> simp [χ] at hc
      omega
    · intro e₁ he₁ e₂ he₂ hne _ c hc₁ hc₂
      have h1 : e₁ < 3 := Finset.mem_range.mp he₁
      have h2 : e₂ < 3 := Finset.mem_range.mp he₂
      interval_cases e₁ <;> interval_cases e₂ <;> simp [χ] at hc₁ hc₂
      exact hne rfl
  · refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rw [Finset.mem_singleton] at hg; subst hg
      refine ⟨by decide, by decide, by decide, by decide,
        by decide, rfl, rfl, by decide, rfl, rfl, ?_, ?_, ?_⟩
      · exact EdgeGraph.mem_miss.mpr ⟨by decide, fun e he _ h => by
          have hlt : e < 3 := Finset.mem_range.mp he
          interval_cases e <;> simp [χ, f] at h⟩
      · exact EdgeGraph.mem_miss.mpr ⟨by decide, fun e he _ h => by
          have hlt : e < 3 := Finset.mem_range.mp he
          interval_cases e <;> simp [χ, f] at h⟩
      · exact EdgeGraph.mem_miss.mpr ⟨by decide, fun e he _ h => by
          have hlt : e < 3 := Finset.mem_range.mp he
          interval_cases e <;> simp [χ, f] at h⟩
    · intro g₁ hg₁ g₂ hg₂ hne
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact absurd (hg₁.trans hg₂.symm) hne
    · intro _ g₁ hg₁ g₂ hg₂ _ _ _
      rw [Finset.mem_singleton] at hg₁ hg₂
      exact hg₁.trans hg₂.symm
  · intro g hg
    rw [Finset.mem_singleton] at hg
    exact ⟨f, hg⟩

end Vizing.Sec8Prog
