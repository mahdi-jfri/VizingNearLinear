module

public import Vizing.Dict.DictTape
import Mathlib.Tactic

/-!
# Exact-tape theorem for `dictCreateBig`

Separates `dictCreateBig_tape` from `DictTape.lean` for modular compilation.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-- Helper for the two `samplePolyCoeffs` calls at the end of `dictCreateBig`. -/
private theorem dictCreateBig_coeffs_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {mem1 : ℕ → ℕ} {regs1 : ℕ → ℕ} {pos1 : ℕ} {st' : State} {o : Outcome}
    {cost buf bk logp P M trials : ℕ}
    (hmem1_w : ∀ a, mem1 a < 2 ^ w)
    (h1w : 1 < 2 ^ w) (h2w : 2 < 2 ^ w)
    (hfixed_w : buf + OFF_FIXED ≤ 2 ^ w)
    (hbk1 : 1 ≤ bk) (hbk_lt_w : bk < w) (hM1 : 1 ≤ M) (hM24 : M ≤ 24)
    (hlp1_le : logp + 1 ≤ bk * M) (hbkM_w : bk * M < 2 ^ w) (hlp_w : logp < 2 ^ w)
    (htr_lt : trials < 2 ^ w)
    (hP_mem1 : Nat.ofDigits (2 ^ bk) (memSlice mem1 (buf + 128) M) = P ∧
      Limbs bk (memSlice mem1 (buf + 128) M))
    (hr0 : regs1 0 = buf) (hr8 : regs1 8 = bk) (hr12 : regs1 12 = logp)
    (hr13 : regs1 13 = M) (hr14 : regs1 14 = trials)
    (r21 : Runs w dictProgram ω
      (.seq (.call 15 (dictIdx "samplePolyCoeffs")
        [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 177),
         .bin .add (.reg 0) (.const 2385), .const 68, .reg 13, .reg 8, .reg 12, .reg 14])
        (.seq (.cond (.bin .eq (.reg 15) (.const 0))
          (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0))) .nop)
          (.seq (.call 16 (dictIdx "samplePolyCoeffs")
            [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 1809),
             .bin .add (.reg 0) (.const 2385), .const 20, .reg 13, .reg 8, .reg 12, .reg 14])
            (.seq (.cond (.bin .eq (.reg 16) (.const 0))
              (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) .nop)
              (.ret (.const 0))))))
      { mem := mem1, regs := regs1, pos := pos1 } o st' cost) :
    let hR := samplePolyCoeffsPure ω pos1 w bk logp M P trials dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w bk logp M P trials dictDQ
    o = .returned 0 ∧
    st'.pos = (if !hR.1 then hR.2.2 else hqR.2.2) ∧
    (hR.1 = true → hqR.1 = true →
      (listChunks (memSlice st'.mem (buf + 177) (dictD * M)) dictD M).map (Nat.ofDigits (2 ^ bk)) = hR.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * M)) dictDQ M).map (Nat.ofDigits (2 ^ bk)) = hqR.2.1 ∧
      ∀ a, a < buf + 177 → st'.mem a = mem1 a) := by
  have pCr : dictCreateMod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hspc_proc : dictProgram.procs[dictIdx "samplePolyCoeffs"]? =
      some (samplePolyCoeffs (dictIdx "samplePolyCoeff")) :=
    pCr.get (n := "samplePolyCoeffs") (b := fun idx => samplePolyCoeffs (idx "samplePolyCoeff"))
      (by simp [dictCreateMod])
  obtain ⟨s22, _, _, hc_h, r22, _⟩ := runs_seq_of_noRet rfl r21
  obtain ⟨vs_h, body_h, o_h, sb_h, k_h, ha_h, hp_h, hbod_h, _, rfl, _⟩ := runs_call_iff.mp hc_h
  rw [hspc_proc, Option.some.injEq] at hp_h; subst hp_h
  have hvs_h : vs_h = [buf + 128, buf + 177, buf + 2385, dictD, M, bk, logp, trials] := by
    have h128w : 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have h177w : 177 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have h2385w : 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have h68w : 68 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have ha128 : buf + 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have ha177 : buf + 177 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have ha2385 : buf + 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    simp only [evalArgs, Expr.eval, BinOp.eval, hr0, hr8, hr12, hr13, hr14,
      h128w, h177w, h2385w, h68w, ha128, ha177, ha2385, ↓reduceIte, Option.some.injEq] at ha_h
    unfold dictD; exact ha_h.symm
  subst hvs_h
  have hbk_w : bk < 2 ^ w := by
    have : bk * 1 ≤ bk * M := Nat.mul_le_mul_left bk hM1; omega
  have hw_sth : WordsOk w (startState [buf + 128, buf + 177, buf + 2385, dictD, M, bk, logp, trials] mem1 pos1) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> unfold OFF_FIXED dictD at * <;> omega,
     hmem1_w⟩
  have hspc_h := samplePolyCoeffs_tape D (st := startState [buf + 128, buf + 177, buf + 2385, dictD, M,
      bk, logp, trials] mem1 pos1) rfl hw_sth hM1 hbk1 hbk_lt_w
    hlp1_le hbkM_w h2w htr_lt (by unfold OFF_FIXED dictD at *; omega) hP_mem1.2
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by unfold dictD; omega)⟩
    ⟨by unfold OFF_FIXED at hfixed_w; omega, by unfold OFF_FIXED dictD at *; omega,
     by unfold OFF_FIXED at hfixed_w; omega⟩ hbod_h
  dsimp only [startState] at hspc_h
  rw [hP_mem1.1] at hspc_h
  have hw_sbh : WordsOk w sb_h := (Runs.wordsOk hbod_h hw_sth).1
  set hR := samplePolyCoeffsPure ω pos1 w bk logp M P trials dictD
  have hoh_val : o_h.value = if hR.1 then 1 else 0 := by rw [hspc_h.1]; rfl
  cases hokH : hR.1 with
  | false =>
    simp only [hokH, Bool.not_false, ↓reduceIte]
    rcases runs_seq_iff.mp r22 with ⟨_, _, hc_if, ho_if, _⟩ | ⟨_, _, _, hc_if, _, _⟩
    · obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc1 : vc = 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hoh_val, hokH, Bool.false_eq_true,
          ↓reduceIte, Nat.two_pow_pos w, h1w, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc1
      obtain ⟨_, _, _, hst3, hret0, _⟩ := runs_seq_of_noRet rfl hbr
      obtain ⟨_, _, _, _, _, rfl, _⟩ := runs_store_iff.mp hst3
      obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret0
      have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
      subst hvr0
      refine ⟨by rw [ho_if, ho], by rw [hst_eq]; exact hspc_h.2.1, fun h => by cases h⟩
    · exfalso
      obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc1 : vc = 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hoh_val, hokH, Bool.false_eq_true,
          ↓reduceIte, Nat.two_pow_pos w, h1w, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc1
      obtain ⟨_, _, _, _, hret0, _⟩ := runs_seq_of_noRet rfl hbr
      obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hret0; cases hno
  | true =>
    simp only [hokH, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rcases runs_seq_iff.mp r22 with ⟨_, _, hc_if, _, _⟩ | ⟨sa_h, _, _, hc_if, r23, _⟩
    · exfalso
      obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc0 : vc = 0 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hoh_val, hokH, ↓reduceIte,
          one_ne_zero, Nat.two_pow_pos w, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc0; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
    have hvc0 : vc = 0 := by
      simp only [Expr.eval, BinOp.eval, Function.update_self, hoh_val, hokH, ↓reduceIte,
        one_ne_zero, Nat.two_pow_pos w, Option.some.injEq] at hvc; exact hvc.symm
    subst hvc0
    obtain ⟨_, hsa_h, _⟩ := runs_nop_iff.mp hbr
    rw [hsa_h] at r23
    obtain ⟨s24, _, _, hc_hq, r24, _⟩ := runs_seq_of_noRet rfl r23
    obtain ⟨vs_hq, body_hq, o_hq, sb_hq, k_hq, ha_hq, hp_hq, hbod_hq, _, rfl, _⟩ := runs_call_iff.mp hc_hq
    rw [hspc_proc, Option.some.injEq] at hp_hq; subst hp_hq
    have hvs_hq : vs_hq = [buf + 128, buf + 1809, buf + 2385, dictDQ, M, bk, logp, trials] := by
      have h128w : 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have h1809w : 1809 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have h2385w : 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have h20w : 20 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have ha128 : buf + 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have ha1809 : buf + 1809 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have ha2385 : buf + 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      simp only [evalArgs, Expr.eval, BinOp.eval,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (12 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (13 : ℕ) ≠ 15),
        Function.update_of_ne (by decide : (14 : ℕ) ≠ 15),
        hr0, hr8, hr12, hr13, hr14, h128w, h1809w, h2385w, h20w, ha128, ha1809, ha2385,
        ↓reduceIte, Option.some.injEq] at ha_hq
      unfold dictDQ; exact ha_hq.symm
    subst hvs_hq
    have hps_sbh : memSlice sb_h.mem (buf + 128) M = memSlice mem1 (buf + 128) M :=
      memSlice_congr fun x hx1 hx2 => hspc_h.2.2.2 x (Or.inl (by omega)) (Or.inl (by omega))
    have hw_sthq : WordsOk w (startState [buf + 128, buf + 1809, buf + 2385, dictDQ, M, bk, logp, trials]
        sb_h.mem sb_h.pos) :=
      ⟨fun r => by
        simp only [startState]
        rcases r with _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp <;> unfold OFF_FIXED dictDQ at * <;> omega,
       hw_sbh.2⟩
    have hspc_hq := samplePolyCoeffs_tape D (st := startState [buf + 128, buf + 1809, buf + 2385, dictDQ, M,
        bk, logp, trials] sb_h.mem sb_h.pos) rfl hw_sthq hM1 hbk1 hbk_lt_w
      hlp1_le hbkM_w h2w htr_lt (by unfold OFF_FIXED dictDQ at *; omega)
      (by dsimp only [startState]; rw [hps_sbh]; exact hP_mem1.2)
      ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by unfold dictDQ; omega)⟩
      ⟨by unfold OFF_FIXED at hfixed_w; omega, by unfold OFF_FIXED dictDQ at *; omega,
       by unfold OFF_FIXED at hfixed_w; omega⟩ hbod_hq
    dsimp only [startState] at hspc_hq
    rw [hps_sbh, hP_mem1.1, hspc_h.2.1] at hspc_hq
    set hqR := samplePolyCoeffsPure ω hR.2.2 w bk logp M P trials dictDQ
    have hohq_val : o_hq.value = if hqR.1 then 1 else 0 := by rw [hspc_hq.1]; rfl
    obtain ⟨s25, _, _, hif_hq, hret0, _⟩ := runs_seq_of_noRet rfl r24
    obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret0
    have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
    subst hvr0
    obtain ⟨vcq, _, hvcq, hbr_hq, _⟩ := runs_cond_iff.mp hif_hq
    cases hokHQ : hqR.1 with
    | false =>
      have hvcq1 : vcq = 1 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hohq_val, hokHQ, Bool.false_eq_true,
          ↓reduceIte, Nat.two_pow_pos w, h1w, Option.some.injEq] at hvcq; exact hvcq.symm
      subst hvcq1
      obtain ⟨_, _, _, _, _, hs25_eq, _⟩ := runs_store_iff.mp hbr_hq
      refine ⟨ho, by rw [hst_eq, hs25_eq]; exact hspc_hq.2.1, fun _ h => by cases h⟩
    | true =>
      have hvcq0 : vcq = 0 := by
        simp only [Expr.eval, BinOp.eval, Function.update_self, hohq_val, hokHQ, ↓reduceIte,
          one_ne_zero, Nat.two_pow_pos w, Option.some.injEq] at hvcq; exact hvcq.symm
      subst hvcq0
      obtain ⟨_, hs25_eq, _⟩ := runs_nop_iff.mp hbr_hq
      rw [hst_eq, hs25_eq]
      refine ⟨ho, hspc_hq.2.1, fun _ _ => ⟨?_, hspc_hq.2.2.1 hokHQ, fun a ha => ?_⟩⟩
      · dsimp only
        rw [memSlice_congr (mem₂ := sb_h.mem) fun x hx1 hx2 =>
          hspc_hq.2.2.2 x (Or.inl (by unfold dictD at hx2; omega)) (Or.inl (by unfold dictD at hx2; omega))]
        exact hspc_h.2.2.1 hokH
      · dsimp only
        rw [hspc_hq.2.2.2 a (Or.inl (by omega)) (Or.inl (by omega)),
            hspc_h.2.2.2 a (Or.inl (by omega)) (Or.inl (by omega))]

private theorem createBigPure_eq_of_ne_zero {ω pos w k bWord da1 da2 daPos fpLogp fpP fpPos}
    (hda : drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) =
      (da1, da2, daPos))
    (hfp : findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) =
      (fpLogp, fpP, fpPos))
    (hfp0 : fpLogp ≠ 0) :
    let hR := samplePolyCoeffsPure ω fpPos w (dictBk k) fpLogp (fpLogp / dictBk k + 1) fpP (dictCoeffTrials k) dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fpLogp (fpLogp / dictBk k + 1) fpP (dictCoeffTrials k) dictDQ
    createBigPure ω pos w k bWord =
      if !hR.1 then (false, da1, da2, fpLogp, fpP, hR.2.1, [], hR.2.2)
      else (hqR.1, da1, da2, fpLogp, fpP, hR.2.1, hqR.2.1, hqR.2.2) := by
  unfold createBigPure
  generalize drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da at hda ⊢
  subst hda; dsimp only
  generalize findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp at hfp ⊢
  subst hfp; dsimp only
  rw [ite_eq_right hfp0]

private theorem createBigPure_eq_of_zero {ω pos w k bWord da1 da2 daPos fpLogp fpP fpPos}
    (hda : drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) =
      (da1, da2, daPos))
    (hfp : findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) =
      (fpLogp, fpP, fpPos))
    (hfp0 : fpLogp = 0) :
    createBigPure ω pos w k bWord = (false, da1, da2, 0, 0, [], [], fpPos) := by
  unfold createBigPure
  generalize drawA1A2Pure ω pos w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da at hda ⊢
  subst hda; dsimp only
  generalize findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp at hfp ⊢
  subst hfp; dsimp only
  rw [ite_eq_left hfp0]

private theorem dictCreateBig_tail_finish {o : Outcome} {st' : State} {buf k : ℕ}
    {mem1 : ℕ → ℕ} {da1 da2 : List ℕ} {fpLogp fpP : ℕ}
    {r : Bool × List ℕ × List ℕ × ℕ × ℕ × List ℕ × List ℕ × ℕ}
    (hR hqR : Bool × List ℕ × ℕ)
    (hr_eq : r = if !hR.1 then (false, da1, da2, fpLogp, fpP, hR.2.1, [], hR.2.2)
                 else (hqR.1, da1, da2, fpLogp, fpP, hR.2.1, hqR.2.1, hqR.2.2))
    (hcoeff : o = .returned 0 ∧ st'.pos = (if !hR.1 then hR.2.2 else hqR.2.2) ∧
      (hR.1 = true → hqR.1 = true →
        (listChunks (memSlice st'.mem (buf + 177) (dictD * (fpLogp / dictBk k + 1))) dictD
          (fpLogp / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = hR.2.1 ∧
        (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (fpLogp / dictBk k + 1))) dictDQ
          (fpLogp / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = hqR.2.1 ∧
        ∀ a, a < buf + 177 → st'.mem a = mem1 a))
    (hpre : mem1 (buf + 3) = 0 ∧ memSlice mem1 (buf + 32) 48 = da1 ∧
      memSlice mem1 (buf + 80) 48 = da2 ∧ mem1 (buf + 30) = fpLogp ∧
      mem1 (buf + 9) = fpLogp / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice mem1 (buf + 128) (fpLogp / dictBk k + 1)) = fpP)
    (hM24 : fpLogp / dictBk k + 1 ≤ 24) :
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧ memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧ st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  subst hr_eq
  rcases hR with ⟨hOk, hVals, hPos⟩
  rcases hqR with ⟨hqOk, hqVals, hqPos⟩
  cases hOk with
  | false =>
    simp only [Bool.not_false, ↓reduceIte] at hcoeff ⊢
    exact ⟨hcoeff.1, hcoeff.2.1, fun h => by cases h⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hcoeff ⊢
    cases hqOk with
    | false => exact ⟨hcoeff.1, hcoeff.2.1, fun h => by cases h⟩
    | true =>
      obtain ⟨hch_h, hch_hq, hpres⟩ := hcoeff.2.2 trivial rfl
      refine ⟨hcoeff.1, hcoeff.2.1, fun _ => ⟨?_, ?_, ?_, ?_, ?_, ?_, hch_h, hch_hq⟩⟩
      · rw [hpres (buf + 3) (by omega)]; exact hpre.1
      · rw [memSlice_congr (mem₂ := mem1) fun x hx1 hx2 => hpres x (by omega)]; exact hpre.2.1
      · rw [memSlice_congr (mem₂ := mem1) fun x hx1 hx2 => hpres x (by omega)]; exact hpre.2.2.1
      · rw [hpres (buf + 30) (by omega)]; exact hpre.2.2.2.1
      · rw [hpres (buf + 9) (by omega)]; exact hpre.2.2.2.2.1
      · rw [memSlice_congr (mem₂ := mem1) fun x hx1 hx2 => hpres x (by omega)]; exact hpre.2.2.2.2.2

/-- Post-`findPrime` tail of `dictCreateBig`: checks `logp == 0`, writes `logp` and `M`,
and runs both `samplePolyCoeffs` calls. -/
private theorem dictCreateBig_after_findPrime_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {sb_da sb_fp st' : State} {o : Outcome} {cost buf k bWord pos0 daPos fpLogp fpP fpPos : ℕ}
    {da1 da2 : List ℕ} {regs_fp : ℕ → ℕ}
    (hw_sbfp : WordsOk w sb_fp)
    (hk : K0 ≤ k) (h1w : 1 < 2 ^ w) (h2w : 2 < 2 ^ w)
    (hfixed_w : buf + OFF_FIXED ≤ 2 ^ w)
    (hbk6 : 6 ≤ dictBk k) (hbk_lt_w : dictBk k < w) (h48bk_w : 48 * dictBk k < 2 ^ w)
    (hq3 : dictQ k + 3 < 24 * dictBk k) (hlk_le : dictLogK k ≤ k) (h700 : 700 * (k + 1) < 2 ^ w)
    (hr0 : regs_fp 0 = buf) (hr7 : regs_fp 7 = dictLogK k) (hr8 : regs_fp 8 = dictBk k)
    (hr12 : regs_fp 12 = fpLogp)
    (hsbi_3 : sb_da.mem (buf + 3) = 0)
    (hda1 : memSlice sb_da.mem (buf + 32) 48 = da1)
    (hda2 : memSlice sb_da.mem (buf + 80) 48 = da2)
    (hda_eq : drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) =
      (da1, da2, daPos))
    (hfp_eq : findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) =
      (fpLogp, fpP, fpPos))
    (hfp_pos : sb_fp.pos = fpPos)
    (hfp_P : fpLogp ≠ 0 →
      Nat.ofDigits (2 ^ dictBk k) (memSlice sb_fp.mem (buf + 128) (fpLogp / dictBk k + 1)) = fpP ∧
      Limbs (dictBk k) (memSlice sb_fp.mem (buf + 128) (fpLogp / dictBk k + 1)))
    (hfp_pres : ∀ a,
      (a < buf + 128 ∨ buf + 128 + 24 ≤ a) →
      (a < buf + 152 ∨ buf + 152 + 25 ≤ a) →
      (a < buf + 2385 ∨ buf + 2385 + 421 ≤ a) →
      sb_fp.mem a = sb_da.mem a)
    (r16 : Runs w dictProgram ω
      (.seq (.cond (.bin .eq (.reg 12) (.const 0))
        (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0))) .nop)
        (.seq (.store (.bin .add (.reg 0) (.const 30)) (.reg 12))
          (.seq (.assign 13 (.bin .add (.bin .div (.reg 12) (.reg 8)) (.const 1)))
            (.seq (.store (.bin .add (.reg 0) (.const 9)) (.reg 13))
              (.seq (.assign 14 (.bin .mul (.const 80) (.bin .add (.reg 7) (.const 1))))
                (.seq (.call 15 (dictIdx "samplePolyCoeffs")
                  [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 177),
                   .bin .add (.reg 0) (.const 2385), .const 68, .reg 13, .reg 8, .reg 12, .reg 14])
                  (.seq (.cond (.bin .eq (.reg 15) (.const 0))
                    (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0))) .nop)
                    (.seq (.call 16 (dictIdx "samplePolyCoeffs")
                      [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 1809),
                       .bin .add (.reg 0) (.const 2385), .const 20, .reg 13, .reg 8, .reg 12, .reg 14])
                      (.seq (.cond (.bin .eq (.reg 16) (.const 0))
                        (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) .nop)
                        (.ret (.const 0)))))))))))
      { mem := sb_fp.mem, regs := regs_fp, pos := sb_fp.pos } o st' cost) :
    let r := createBigPure ω pos0 w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  by_cases hlp0 : fpLogp = 0
  · dsimp only
    rw [createBigPure_eq_of_zero hda_eq hfp_eq hlp0]
    rcases runs_seq_iff.mp r16 with ⟨_, _, hc_if, ho_if, _⟩ | ⟨_, _, _, hc_if, _, _⟩
    · obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc1 : vc = 1 := by
        simp only [Expr.eval, BinOp.eval, hr12, hlp0, Nat.two_pow_pos w,
          ↓reduceIte, h1w, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc1
      obtain ⟨_, _, _, hst3, hret0, _⟩ := runs_seq_of_noRet rfl hbr
      obtain ⟨_, _, _, _, _, rfl, _⟩ := runs_store_iff.mp hst3
      obtain ⟨vr, hvr, ho, hst_eq, _⟩ := runs_ret_iff.mp hret0
      have hvr0 : vr = 0 := by simp [Expr.eval, Nat.two_pow_pos w] at hvr; exact hvr.symm
      subst hvr0
      refine ⟨by rw [ho_if, ho], by rw [hst_eq]; exact hfp_pos, fun h => by cases h⟩
    · exfalso
      obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc1 : vc = 1 := by
        simp only [Expr.eval, BinOp.eval, hr12, hlp0, Nat.two_pow_pos w,
          ↓reduceIte, h1w, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc1
      obtain ⟨_, _, _, _, hret0, _⟩ := runs_seq_of_noRet rfl hbr
      obtain ⟨_, _, hno, _, _⟩ := runs_ret_iff.mp hret0; cases hno
  · rcases runs_seq_iff.mp r16 with ⟨_, _, hc_if, _, _⟩ | ⟨sa_if, _, _, hc_if, r17, _⟩
    · exfalso
      obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
      have hvc0 : vc = 0 := by
        simp only [Expr.eval, BinOp.eval, hr12, hlp0, Nat.two_pow_pos w,
          ↓reduceIte, Option.some.injEq] at hvc; exact hvc.symm
      subst hvc0; obtain ⟨hno, _, _⟩ := runs_nop_iff.mp hbr; cases hno
    obtain ⟨vc, _, hvc, hbr, _⟩ := runs_cond_iff.mp hc_if
    have hvc0 : vc = 0 := by
      simp only [Expr.eval, BinOp.eval, hr12, hlp0, Nat.two_pow_pos w,
        ↓reduceIte, Option.some.injEq] at hvc; exact hvc.symm
    subst hvc0
    obtain ⟨_, hsa_if, _⟩ := runs_nop_iff.mp hbr
    rw [hsa_if] at r17
    have hfp_bnds := findPrimePure_bounds ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k)
      (dictMRRounds k)
    rw [hfp_eq] at hfp_bnds
    obtain ⟨hlp_lo, hlp_hi, hP_lo⟩ := hfp_bnds hlp0
    have hM24 : fpLogp / dictBk k + 1 ≤ 24 := by
      have : fpLogp / dictBk k < 24 := (Nat.div_lt_iff_lt_mul (by omega : 0 < dictBk k)).mpr (by omega)
      omega
    have hM1 : 1 ≤ fpLogp / dictBk k + 1 := Nat.succ_pos _
    have hlp1_le : fpLogp + 1 ≤ dictBk k * (fpLogp / dictBk k + 1) := by
      have := Nat.lt_mul_div_succ fpLogp (show 0 < dictBk k by omega); omega
    have hbkM_w : dictBk k * (fpLogp / dictBk k + 1) < 2 ^ w := by
      have : dictBk k * (fpLogp / dictBk k + 1) ≤ dictBk k * 24 := Nat.mul_le_mul_left _ hM24
      omega
    have htr_lt : dictCoeffTrials k < 2 ^ w := by unfold dictCoeffTrials; omega
    obtain ⟨s18, _, _, hst30, r18, _⟩ := runs_seq_of_noRet rfl r17
    obtain ⟨x30, v30, hx30, hv30, _, rfl, _⟩ := runs_store_iff.mp hst30
    have hx30_eq : x30 = buf + 30 := by
      have h30w : 30 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have hb30w : buf + 30 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      simp only [Expr.eval, BinOp.eval, hr0, h30w, hb30w, ↓reduceIte, Option.some.injEq] at hx30
      exact hx30.symm
    have hv30_eq : v30 = fpLogp := by simp only [Expr.eval, hr12, Option.some.injEq] at hv30; exact hv30.symm
    subst x30; subst v30
    obtain ⟨s19, _, _, ha_M, r19, _⟩ := runs_seq_of_noRet rfl r18
    obtain ⟨vM, hvM, _, rfl, _⟩ := runs_assign_iff.mp ha_M
    have hvM_eq : vM = fpLogp / dictBk k + 1 := by
      have hdiv_w : fpLogp / dictBk k < 2 ^ w := by omega
      have hMw : fpLogp / dictBk k + 1 < 2 ^ w := by omega
      simp only [Expr.eval, BinOp.eval, hr12, hr8, hdiv_w, h1w, hMw, ↓reduceIte, Option.some.injEq] at hvM
      exact hvM.symm
    subst vM
    obtain ⟨s20, _, _, hst9, r20, _⟩ := runs_seq_of_noRet rfl r19
    obtain ⟨x9, v9, hx9, hv9, _, rfl, _⟩ := runs_store_iff.mp hst9
    have hx9_eq : x9 = buf + 9 := by
      have h9w : 9 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have hb9w : buf + 9 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 13),
        hr0, h9w, hb9w, ↓reduceIte, Option.some.injEq] at hx9
      exact hx9.symm
    have hv9_eq : v9 = fpLogp / dictBk k + 1 := by
      simp only [Expr.eval, Function.update_self, Option.some.injEq] at hv9; exact hv9.symm
    subst x9; subst v9
    obtain ⟨s21, _, _, ha_tr, r21, _⟩ := runs_seq_of_noRet rfl r20
    obtain ⟨vtr, hvtr, _, rfl, _⟩ := runs_assign_iff.mp ha_tr
    have hvtr_eq : vtr = dictCoeffTrials k := by
      have h80w : 80 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
      have hlk1w : dictLogK k + 1 < 2 ^ w := by omega
      have h80lk : 80 * (dictLogK k + 1) < 2 ^ w := htr_lt
      simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 13),
        hr7, h80w, h1w, hlk1w, h80lk, ↓reduceIte, Option.some.injEq] at hvtr
      exact hvtr.symm
    subst vtr
    set mem1 := Function.update (Function.update sb_fp.mem (buf + 30) fpLogp) (buf + 9) (fpLogp / dictBk k + 1)
    have hmem1_w : ∀ a, mem1 a < 2 ^ w := fun a => by
      dsimp only [mem1]
      by_cases h9 : a = buf + 9; · subst h9; simp only [Function.update_self]; omega
      · rw [Function.update_of_ne h9]
        by_cases h30 : a = buf + 30; · subst h30; simp only [Function.update_self]; unfold dictQ at hlp_hi; omega
        · rw [Function.update_of_ne h30]; exact hw_sbfp.2 a
    have hps_mem1 : memSlice mem1 (buf + 128) (fpLogp / dictBk k + 1) =
        memSlice sb_fp.mem (buf + 128) (fpLogp / dictBk k + 1) :=
      memSlice_congr fun x hx1 hx2 => by
        dsimp only [mem1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    have hP_mem1 : Nat.ofDigits (2 ^ dictBk k) (memSlice mem1 (buf + 128) (fpLogp / dictBk k + 1)) = fpP ∧
        Limbs (dictBk k) (memSlice mem1 (buf + 128) (fpLogp / dictBk k + 1)) := by
      rw [hps_mem1]; exact hfp_P hlp0
    have hcoeff := dictCreateBig_coeffs_tape D hmem1_w h1w h2w hfixed_w (by omega) hbk_lt_w hM1 hM24
      hlp1_le hbkM_w (by unfold dictQ at hlp_hi; omega) htr_lt hP_mem1
      (by simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 13), hr0])
      (by simp only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (8 : ℕ) ≠ 13), hr8])
      (by simp only [Function.update_of_ne (by decide : (12 : ℕ) ≠ 14),
        Function.update_of_ne (by decide : (12 : ℕ) ≠ 13), hr12])
      (by simp only [Function.update_of_ne (by decide : (13 : ℕ) ≠ 14), Function.update_self])
      (by simp only [Function.update_self]) r21
    dsimp only at hcoeff
    rw [hfp_pos] at hcoeff
    have hpre1 : mem1 (buf + 3) = 0 ∧ memSlice mem1 (buf + 32) 48 = da1 ∧
        memSlice mem1 (buf + 80) 48 = da2 ∧ mem1 (buf + 30) = fpLogp ∧
        mem1 (buf + 9) = fpLogp / dictBk k + 1 ∧
        Nat.ofDigits (2 ^ dictBk k) (memSlice mem1 (buf + 128) (fpLogp / dictBk k + 1)) = fpP := by
      refine ⟨?_, ?_, ?_, ?_, ?_, hP_mem1.1⟩
      · dsimp only [mem1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            hfp_pres (buf + 3) (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]
        exact hsbi_3
      · rw [memSlice_congr (mem₂ := sb_da.mem) fun x hx1 hx2 => by
          dsimp only [mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hfp_pres x (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]]
        exact hda1
      · rw [memSlice_congr (mem₂ := sb_da.mem) fun x hx1 hx2 => by
          dsimp only [mem1]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              hfp_pres x (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))]]
        exact hda2
      · dsimp only [mem1]; rw [Function.update_of_ne (by omega), Function.update_self]
      · dsimp only [mem1]; rw [Function.update_self]
    exact dictCreateBig_tail_finish
      (samplePolyCoeffsPure ω fpPos w (dictBk k) fpLogp (fpLogp / dictBk k + 1) fpP (dictCoeffTrials k) dictD)
      (samplePolyCoeffsPure ω (samplePolyCoeffsPure ω fpPos w (dictBk k) fpLogp (fpLogp / dictBk k + 1)
        fpP (dictCoeffTrials k) dictD).2.2
        w (dictBk k) fpLogp (fpLogp / dictBk k + 1) fpP (dictCoeffTrials k) dictDQ)
      (createBigPure_eq_of_ne_zero hda_eq hfp_eq hlp0) hcoeff hpre1 hM24

private theorem dictLogK_add_one_sq_le {k : ℕ} (hk : K0 ≤ k) : (dictLogK k + 1) ^ 2 ≤ k := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge hk
  have hge12 : ∀ t ≥ 12, (t + 1) ^ 2 ≤ 2 ^ t := fun t ht => by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      calc (n + 1 + 1) ^ 2 = (n + 1) ^ 2 + 2 * (n + 1) + 1 := by ring
        _ ≤ (n + 1) ^ 2 + (n + 1) ^ 2 := by
          have h1 : 2 * (n + 1) + 1 ≤ (n + 1) * (n + 1) :=
            le_trans (by omega : 2 * (n + 1) + 1 ≤ 3 * (n + 1))
              (Nat.mul_le_mul_right (n + 1) (by omega : 3 ≤ n + 1))
          rw [sq]; exact Nat.add_le_add_left h1 _
        _ = 2 * (n + 1) ^ 2 := by ring
        _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (n + 1) := by rw [pow_succ']
  exact le_trans (hge12 _ hlog12) (Nat.pow_log_le_self 2 (by omega))

/-- Second-half helper for `dictCreateBig_tape`: from `dictDrawA1A2` through `findPrime` and
both `samplePolyCoeffs` calls. -/
private theorem dictCreateBig_tail_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool}
    {sb_i st' : State} {o : Outcome} {cost buf k bWord pos0 : ℕ} {regs0 : ℕ → ℕ}
    (hw_sbi : WordsOk w sb_i)
    (hpos_i : sb_i.pos = pos0)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hr0 : regs0 0 = buf) (hr2 : regs0 2 = bWord) (hr7 : regs0 7 = dictLogK k)
    (hr8 : regs0 8 = dictBk k) (hr9 : regs0 9 = dictQ k)
    (hsbi_3 : sb_i.mem (buf + 3) = 0)
    (hsbi_mid : ∀ a, buf + 32 ≤ a → a < buf + OFF_FIXED → sb_i.mem a = 0)
    (hr12 : Runs w dictProgram ω
      (.seq (.call 6 (dictIdx "dictDrawA1A2") [.reg 0, .reg 2, .reg 8, .reg 9])
        (.seq (.assign 10 (.bin .mul (.bin .mul (.const 40) (.reg 9)) (.bin .add (.reg 7) (.const 1))))
          (.seq (.assign 11 (.bin .mul (.const 320) (.bin .add (.reg 7) (.const 1))))
            (.seq (.call 12 (dictIdx "findPrime")
              [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 152),
               .bin .add (.reg 0) (.const 2385), .reg 8, .reg 9, .reg 10, .reg 11])
              (.seq (.cond (.bin .eq (.reg 12) (.const 0))
                (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0))) .nop)
                (.seq (.store (.bin .add (.reg 0) (.const 30)) (.reg 12))
                  (.seq (.assign 13 (.bin .add (.bin .div (.reg 12) (.reg 8)) (.const 1)))
                    (.seq (.store (.bin .add (.reg 0) (.const 9)) (.reg 13))
                      (.seq (.assign 14 (.bin .mul (.const 80) (.bin .add (.reg 7) (.const 1))))
                        (.seq (.call 15 (dictIdx "samplePolyCoeffs")
                          [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 177),
                           .bin .add (.reg 0) (.const 2385), .const 68, .reg 13, .reg 8, .reg 12, .reg 14])
                          (.seq (.cond (.bin .eq (.reg 15) (.const 0))
                            (.seq (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) (.ret (.const 0))) .nop)
                            (.seq (.call 16 (dictIdx "samplePolyCoeffs")
                              [.bin .add (.reg 0) (.const 128), .bin .add (.reg 0) (.const 1809),
                               .bin .add (.reg 0) (.const 2385), .const 20, .reg 13, .reg 8, .reg 12, .reg 14])
                              (.seq (.cond (.bin .eq (.reg 16) (.const 0))
                                (.store (.bin .add (.reg 0) (.const 3)) (.const 1)) .nop)
                                (.ret (.const 0)))))))))))))))
      { mem := sb_i.mem, regs := regs0, pos := sb_i.pos } o st' cost) :
    let r := createBigPure ω pos0 w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  have pOps : dictOps1Mod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have pCr : dictCreateMod.Placed dictProgram dictIdx :=
    link_placed dictModules_nodup (by unfold dictModules; wram_module_mem)
  have hda_proc : dictProgram.procs[dictIdx "dictDrawA1A2"]? = some (dictDrawA1A2 (dictIdx "randBits")) :=
    pOps.get (n := "dictDrawA1A2") (b := fun idx => dictDrawA1A2 (idx "randBits")) (by simp [dictOps1Mod])
  have hfp_proc : dictProgram.procs[dictIdx "findPrime"]? =
      some (findPrime (dictIdx "randBits") (dictIdx "tryPrimeCand")) :=
    pCr.get (n := "findPrime") (b := fun idx => findPrime (idx "randBits") (idx "tryPrimeCand"))
      (by simp [dictCreateMod])
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hlog12 : 12 ≤ dictLogK k := dictLogK_ge hk
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
  have h700 : 700 * (k + 1) < 2 ^ w := hmem_w
  have h1w : 1 < 2 ^ w := by unfold K0 at hk; omega
  have h2w : 2 < 2 ^ w := by unfold K0 at hk; omega
  have h3200 : 3200 ≤ dictMemSize k := by unfold K0 at hk; unfold dictMemSize; omega
  have hfixed_w : buf + OFF_FIXED ≤ 2 ^ w := by unfold OFF_FIXED; omega
  have hlk_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have hlk_sq : (dictLogK k + 1) ^ 2 ≤ k := dictLogK_add_one_sq_le hk
  have h48bk_w : 48 * dictBk k < 2 ^ w := by
    have : dictBk k ≤ dictLogK k + 1 := by unfold dictBk; omega
    omega
  have h49bk : 49 * dictBk k < 2 ^ w := by
    have : dictBk k ≤ dictLogK k + 1 := by unfold dictBk; omega
    omega
  have hcands_lt : dictPrimeCands k < 2 ^ w := by
    have : dictPrimeCands k = 400 * (dictLogK k + 1) ^ 2 := by
      unfold dictPrimeCands dictQ; ring
    omega
  have hmr_lt : dictMRRounds k < 2 ^ w := by unfold dictMRRounds; omega
  have h40q_lt : 40 * dictQ k < 2 ^ w := by unfold dictQ; omega
  -- 1. `u := dictDrawA1A2(buf, bWord, bk, q)`
  obtain ⟨s13, _, _, hc_da, r13, _⟩ := runs_seq_of_noRet rfl hr12
  obtain ⟨vs_da, body_da, o_da, sb_da, k_da, ha_da, hp_da, hbod_da, _, rfl, _⟩ := runs_call_iff.mp hc_da
  rw [hda_proc, Option.some.injEq] at hp_da; subst hp_da
  have hvs_da : vs_da = [buf, bWord, dictBk k, dictQ k] := by
    simp only [evalArgs, Expr.eval, hr0, hr2, hr8, hr9, Option.some.injEq] at ha_da
    exact ha_da.symm
  subst hvs_da
  have hda := dictDrawA1A2_tape (st := startState [buf, bWord, dictBk k, dictQ k] sb_i.mem sb_i.pos)
    rfl (by omega) (by omega) hbw1 (by omega) h48bk_w h6bw hfixed_w hbod_da
  dsimp only [startState] at hda
  have ha1_zero : memSlice sb_i.mem (buf + 32) 48 = List.replicate 48 0 := by
    refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
    have hi : i < 48 := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate]
    exact hsbi_mid (buf + 32 + i) (by omega) (by unfold OFF_FIXED; omega)
  have ha2_zero : memSlice sb_i.mem (buf + 80) 48 = List.replicate 48 0 := by
    refine List.ext_getElem (by simp [memSlice]) fun i hi1 _ => ?_
    have hi : i < 48 := by simp [memSlice] at hi1; exact hi1
    simp only [memSlice, List.getElem_ofFn, List.getElem_replicate]
    exact hsbi_mid (buf + 80 + i) (by omega) (by unfold OFF_FIXED; omega)
  rw [ha1_zero, ha2_zero, hpos_i] at hda
  have hbuf_w : buf < 2 ^ w := by unfold OFF_FIXED at hfixed_w; wr_omega
  have hbw_w : bWord < 2 ^ w := by wr_omega
  have hbk_w : dictBk k < 2 ^ w := by wr_omega
  have hq_w : dictQ k < 2 ^ w := by unfold dictQ; wr_omega
  have hw_sbda : WordsOk w sb_da := by
    have hw_stda : WordsOk w (startState [buf, bWord, dictBk k, dictQ k] sb_i.mem sb_i.pos) :=
      ⟨fun r => by
        simp only [startState]
        rcases r with _ | _ | _ | _ | r
        · exact hbuf_w
        · exact hbw_w
        · exact hbk_w
        · exact hq_w
        · exact Nat.two_pow_pos w,
       hw_sbi.2⟩
    exact (Runs.wordsOk hbod_da hw_stda).1
  -- 2. `cands := 40 * q * (logk + 1); mrRounds := 320 * (logk + 1); logp := fp(...)`
  obtain ⟨s14, _, _, ha_ca, r14, _⟩ := runs_seq_of_noRet rfl r13
  obtain ⟨vca, hvca, _, rfl, _⟩ := runs_assign_iff.mp ha_ca
  have hvca_eq : vca = dictPrimeCands k := by
    have h40w : 40 < 2 ^ w := by omega
    have hlk1w : dictLogK k + 1 < 2 ^ w := by omega
    have h40q_lk : 40 * dictQ k * (dictLogK k + 1) < 2 ^ w := hcands_lt
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (9 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 6), hr9, hr7,
      h40w, h40q_lt, h1w, hlk1w, h40q_lk, ↓reduceIte, Option.some.injEq] at hvca
    exact hvca.symm
  subst vca
  obtain ⟨s15, _, _, ha_mr, r15, _⟩ := runs_seq_of_noRet rfl r14
  obtain ⟨vmr, hvmr, _, rfl, _⟩ := runs_assign_iff.mp ha_mr
  have hvmr_eq : vmr = dictMRRounds k := by
    have h320w : 320 < 2 ^ w := by omega
    have hlk1w : dictLogK k + 1 < 2 ^ w := by omega
    have h320lk : 320 * (dictLogK k + 1) < 2 ^ w := hmr_lt
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 6), hr7,
      h320w, h1w, hlk1w, h320lk, ↓reduceIte, Option.some.injEq] at hvmr
    exact hvmr.symm
  subst vmr
  obtain ⟨s16, _, _, hc_fp, r16, _⟩ := runs_seq_of_noRet rfl r15
  obtain ⟨vs_fp, body_fp, o_fp, sb_fp, k_fp, ha_fp, hp_fp, hbod_fp, _, rfl, _⟩ := runs_call_iff.mp hc_fp
  rw [hfp_proc, Option.some.injEq] at hp_fp; subst hp_fp
  have hvs_fp : vs_fp = [buf + 128, buf + 152, buf + 2385, dictBk k, dictQ k, dictPrimeCands k, dictMRRounds k] := by
    have h128w : 128 < 2 ^ w := by omega
    have h152w : 152 < 2 ^ w := by omega
    have h2385w : 2385 < 2 ^ w := by omega
    have ha128 : buf + 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have ha152 : buf + 152 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    have ha2385 : buf + 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; omega
    simp only [evalArgs, Expr.eval, BinOp.eval,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 11), Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 11), Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 11), Function.update_of_ne (by decide : (9 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (9 : ℕ) ≠ 6), Function.update_of_ne (by decide : (10 : ℕ) ≠ 11),
      Function.update_self, hr0, hr8, hr9, h128w, h152w, h2385w, ha128, ha152, ha2385, ↓reduceIte,
      Option.some.injEq] at ha_fp
    exact ha_fp.symm
  subst hvs_fp
  have ha128_w : buf + 128 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; wr_omega
  have ha152_w : buf + 152 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; wr_omega
  have ha2385_w : buf + 2385 < 2 ^ w := by unfold OFF_FIXED at hfixed_w; wr_omega
  have hw_stfp : WordsOk w (startState [buf + 128, buf + 152, buf + 2385, dictBk k, dictQ k,
      dictPrimeCands k, dictMRRounds k] sb_da.mem sb_da.pos) :=
    ⟨fun r => by
      simp only [startState]
      rcases r with _ | _ | _ | _ | _ | _ | _ | r
      · exact ha128_w
      · exact ha152_w
      · exact ha2385_w
      · exact hbk_w
      · exact hq_w
      · exact hcands_lt
      · exact hmr_lt
      · exact Nat.two_pow_pos w,
     hw_sbda.2⟩
  have hfp := findPrime_tape D (st := startState [buf + 128, buf + 152, buf + 2385, dictBk k, dictQ k,
      dictPrimeCands k, dictMRRounds k] sb_da.mem sb_da.pos) rfl hw_stfp (by omega) (by omega)
    (by unfold dictQ; omega) hq3 h49bk hcands_lt hmr_lt
    ⟨Or.inl (by omega), Or.inl (by omega), Or.inl (by omega)⟩
    ⟨by unfold OFF_FIXED at hfixed_w; omega, by unfold OFF_FIXED at hfixed_w; omega,
     by unfold OFF_FIXED at hfixed_w; omega⟩ hbod_fp
  dsimp only [startState] at hfp
  rw [hda.2.1] at hfp
  have hw_sbfp : WordsOk w sb_fp := (Runs.wordsOk hbod_fp hw_stfp).1
  obtain ⟨⟨da1, da2, daPos⟩, hda_eq⟩ : ∃ x,
      drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = x :=
    ⟨_, rfl⟩
  rw [hda_eq] at hda hfp
  dsimp only at hda hfp
  obtain ⟨⟨fpLogp, fpP, fpPos⟩, hfp_eq⟩ : ∃ x,
      findPrimePure ω daPos w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = x :=
    ⟨_, rfl⟩
  rw [hfp_eq] at hfp
  dsimp only at hfp
  have hofp_val : o_fp.value = fpLogp := by rw [hfp.1]; rfl
  have hsda_3 : sb_da.mem (buf + 3) = 0 := by
    rw [hda.2.2.2.2.2 (buf + 3) (by omega) (Or.inl (by omega))]; exact hsbi_3
  exact dictCreateBig_after_findPrime_tape D hw_sbfp hk h1w h2w hfixed_w hbk6 (by omega) h48bk_w
    hq3 hlk_le h700
    (by simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 12),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 11), Function.update_of_ne (by decide : (0 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 6), hr0])
    (by simp only [Function.update_of_ne (by decide : (7 : ℕ) ≠ 12),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 11), Function.update_of_ne (by decide : (7 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (7 : ℕ) ≠ 6), hr7])
    (by simp only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 12),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 11), Function.update_of_ne (by decide : (8 : ℕ) ≠ 10),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 6), hr8])
    (by simp only [Function.update_self, hofp_val])
    hsda_3 hda.2.2.2.1 hda.2.2.2.2.1 hda_eq hfp_eq hfp.2.1 hfp.2.2.1 hfp.2.2.2 r16

/-- Helper for the `while 1 < t0` log-power loop in `dictCreateBig`. -/
private theorem dictCreateBig_log_loop {w : ℕ} {ω : ℕ → Bool} {buf k bWord : ℕ}
    (hk1 : 1 ≤ k) (h1w : 1 < 2 ^ w) (h2w : 2 < 2 ^ w) (h700 : 700 * (k + 1) < 2 ^ w) :
    ∀ (t s : ℕ) (sa sb : State) (c : ℕ),
      1 ≤ t → s * 2 ^ Nat.log 2 t = 2 ^ dictLogK k →
      sa.regs 0 = buf → sa.regs 1 = k → sa.regs 2 = bWord → sa.regs 3 = s → sa.regs 4 = t →
      Runs w dictProgram ω (.loop (.bin .lt (.const 1) (.reg 4))
        (.seq (.assign 4 (.bin .div (.reg 4) (.const 2))) (.assign 3 (.bin .add (.reg 3) (.reg 3)))))
        sa .normal sb c →
      sb.mem = sa.mem ∧ sb.pos = sa.pos ∧ sb.regs 0 = buf ∧ sb.regs 1 = k ∧ sb.regs 2 = bWord ∧
      sb.regs 3 = 2 ^ dictLogK k := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro s sa sb c ht1 hinv q0 q1 q2 q3 q4 hlr
    rcases runs_loop_iff.mp hlr with ⟨hev, _, rfl, _⟩ | ⟨_, _, _, _, _, _, hno, _⟩ | ⟨_, s1', _, _, hev, hv, hbody, htail, _⟩
    · have ht_le1 : ¬ 1 < t := by
        intro hgt; simp only [Expr.eval, BinOp.eval, h1w, q4, hgt, ↓reduceIte, Option.some.injEq] at hev; omega
      have ht_eq1 : t = 1 := by omega
      subst ht_eq1; simp only [Nat.log_one_right, pow_zero, mul_one] at hinv
      exact ⟨rfl, rfl, q0, q1, q2, q3.trans hinv⟩
    · cases hno
    · have ht_gt1 : 1 < t := by
        by_contra hle; simp only [Expr.eval, BinOp.eval, h1w, q4, hle, ↓reduceIte,
          Nat.two_pow_pos w, Option.some.injEq] at hev; exact hv hev.symm
      obtain ⟨sa1, _, _, ha_t, ha_s, _⟩ := runs_seq_of_noRet rfl hbody
      obtain ⟨vt', hvt', _, rfl, _⟩ := runs_assign_iff.mp ha_t
      have hvt'_eq : vt' = t / 2 := by
        have ht2w : t / 2 < 2 ^ w := by
          have : t / 2 < t := Nat.div_lt_self (by omega) (by norm_num)
          have htw : t < 2 ^ w := by
            have h2 : t < 2 ^ (Nat.log 2 t + 1) := Nat.lt_pow_succ_log_self (by norm_num) t
            have : 2 ^ Nat.log 2 t ≤ 2 ^ dictLogK k := by
              have hs1 : 1 ≤ s := by
                by_contra hs0
                have hs_eq0 : s = 0 := by omega
                rw [hs_eq0, zero_mul] at hinv
                exact (Nat.two_pow_pos _).ne' hinv.symm
              exact le_trans (Nat.le_mul_of_pos_left _ hs1) hinv.le
            have : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (by omega)
            rw [pow_succ'] at h2; omega
          omega
        simp only [Expr.eval, BinOp.eval, q4, h2w, ht2w, ↓reduceIte, Option.some.injEq] at hvt'
        exact hvt'.symm
      subst hvt'_eq
      obtain ⟨vs', hvs', _, hs1'_eq, _⟩ := runs_assign_iff.mp ha_s
      have hinv_next : (s + s) * 2 ^ Nat.log 2 (t / 2) = 2 ^ dictLogK k := by
        have hlog_step : Nat.log 2 t = Nat.log 2 (t / 2) + 1 := by
          have := Nat.log_div_base 2 t
          have h1 : 1 ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
          omega
        rw [hlog_step, pow_succ'] at hinv; linarith
      have hvs'_eq : vs' = s + s := by
        have hss_w : s + s < 2 ^ w := by
          have h1 : (s + s) * 1 ≤ (s + s) * 2 ^ Nat.log 2 (t / 2) := Nat.mul_le_mul_left _ (Nat.one_le_two_pow)
          have h2 : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (by omega)
          omega
        simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
          q3, hss_w, ↓reduceIte, Option.some.injEq] at hvs'
        exact hvs'.symm
      subst hvs'_eq
      let sa_next : State :=
        { mem := sa.mem,
          regs := Function.update (Function.update sa.regs 4 (t / 2)) 3 (s + s),
          pos := sa.pos }
      have hs1'_eq' : s1' = sa_next := hs1'_eq
      rw [hs1'_eq'] at htail
      exact ih (t / 2) (Nat.div_lt_self (by omega) (by norm_num)) (s + s) sa_next sb _
        (by omega) hinv_next
        (by simp only [sa_next, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 4)]; exact q0)
        (by simp only [sa_next, Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
          Function.update_of_ne (by decide : (1 : ℕ) ≠ 4)]; exact q1)
        (by simp only [sa_next, Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
          Function.update_of_ne (by decide : (2 : ℕ) ≠ 4)]; exact q2)
        (by simp only [sa_next, Function.update_self])
        (by simp only [sa_next, Function.update_of_ne (by decide : (4 : ℕ) ≠ 3),
          Function.update_self]) htail

/-- Exact-tape characterization of `dictCreateBig` starting from an all-zero buffer. -/
theorem dictCreateBig_tape {w : ℕ} (D : DictDetSpecs w) {ω : ℕ → Bool} {st st' : State}
    {o : Outcome} {cost buf k bWord : ℕ}
    (hregs : st.regs = argRegs [buf, k, bWord])
    (hw : WordsOk w st)
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w) (hbuf : buf + dictMemSize k ≤ 2 ^ w)
    (hbw1 : 1 ≤ bWord) (h2bw : 2 * bWord ≤ w) (_hw3bw : w ≤ 3 * bWord)
    (hbkbw : dictBk k ≤ bWord) (h6bw : 6 * bWord < 2 ^ w)
    (hzero : memSlice st.mem buf (dictMemSize k) = List.replicate (dictMemSize k) 0)
    (hrun : Runs w dictProgram ω (dictCreateBig (dictIdx "initMathParams")
      (dictIdx "dictDrawA1A2") (dictIdx "findPrime") (dictIdx "samplePolyCoeffs")) st o st' cost) :
    let r := createBigPure ω st.pos w k bWord
    o = .returned 0 ∧ st'.pos = r.2.2.2.2.2.2.2 ∧
    (r.1 = true →
      st'.mem (buf + 3) = 0 ∧
      memSlice st'.mem (buf + 32) 48 = r.2.1 ∧
      memSlice st'.mem (buf + 80) 48 = r.2.2.1 ∧
      st'.mem (buf + 30) = r.2.2.2.1 ∧
      st'.mem (buf + 9) = r.2.2.2.1 / dictBk k + 1 ∧
      Nat.ofDigits (2 ^ dictBk k) (memSlice st'.mem (buf + 128) (r.2.2.2.1 / dictBk k + 1)) = r.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 177) (dictD * (r.2.2.2.1 / dictBk k + 1))) dictD
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.1 ∧
      (listChunks (memSlice st'.mem (buf + 1809) (dictDQ * (r.2.2.2.1 / dictBk k + 1))) dictDQ
        (r.2.2.2.1 / dictBk k + 1)).map (Nat.ofDigits (2 ^ dictBk k)) = r.2.2.2.2.2.2.1) := by
  have pBg1 : dictBg1Mod.Placed dictProgram dictIdx := link_placed dictModules_nodup (by simp [dictModules])
  have hinit_proc : dictProgram.procs[dictIdx "initMathParams"]? = some initMathParams :=
    pBg1.get (n := "initMathParams") (b := fun _ => initMathParams) (by simp [dictBg1Mod])
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs_le : dictS k ≤ 2 * k := dictS_le hk1
  have h700 : 700 * (k + 1) < 2 ^ w := hmem_w
  have h1w : 1 < 2 ^ w := by unfold K0 at hk; omega
  have h2w : 2 < 2 ^ w := by unfold K0 at hk; omega
  have h3200 : 3200 ≤ dictMemSize k := by unfold K0 at hk; unfold dictMemSize; omega
  have hfixed_w : buf + OFF_FIXED ≤ 2 ^ w := by unfold OFF_FIXED; omega
  have hpow2_end : offPow2 k + (k + 1) ≤ dictMemSize k := by
    have := offArena_add_max_le hk; unfold offArena offPow2 at *; omega
  have hpow2_ge : OFF_FIXED ≤ offPow2 k := by unfold offPow2; omega
  have hzero_at : ∀ x, buf ≤ x → x < buf + dictMemSize k → st.mem x = 0 := fun x hx1 hx2 => by
    have h1 := congrArg (fun l => l.getD (x - buf) 0) hzero
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega),
        List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_replicate] at h1
    simp only [memSlice, List.getElem_ofFn, show buf + (x - buf) = x by omega] at h1
    exact h1
  unfold dictCreateBig at hrun
  -- 1. First 3 stores: `mem[buf] := k; mem[buf+1] := bWord; mem[buf+2] := 1`
  obtain ⟨s1, _, _, hst0, r1, _⟩ := runs_seq_of_noRet rfl hrun
  obtain ⟨x0, v0, hx0, hv0, _, rfl, _⟩ := runs_store_iff.mp hst0
  have hx0_eq : x0 = buf := by simp [Expr.eval, hregs, argRegs] at hx0; exact hx0.symm
  have hv0_eq : v0 = k := by simp [Expr.eval, hregs, argRegs] at hv0; exact hv0.symm
  subst x0; subst v0
  obtain ⟨s2, _, _, hst1, r2, _⟩ := runs_seq_of_noRet rfl r1
  obtain ⟨x1, v1, hx1, hv1, _, rfl, _⟩ := runs_store_iff.mp hst1
  have hx1_eq : x1 = buf + 1 := by
    have hb1w : buf + 1 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hregs, argRegs, h1w, hb1w] at hx1; exact hx1.symm
  have hv1_eq : v1 = bWord := by simp [Expr.eval, hregs, argRegs] at hv1; exact hv1.symm
  subst x1; subst v1
  obtain ⟨s3, _, _, hst2, r3, _⟩ := runs_seq_of_noRet rfl r2
  obtain ⟨x2, v2, hx2, hv2, _, rfl, _⟩ := runs_store_iff.mp hst2
  have hx2_eq : x2 = buf + 2 := by
    have hb2w : buf + 2 < 2 ^ w := by omega
    simp [Expr.eval, BinOp.eval, hregs, argRegs, h2w, hb2w] at hx2; exact hx2.symm
  have hv2_eq : v2 = 1 := by simp [Expr.eval, h1w] at hv2; exact hv2.symm
  subst x2; subst v2
  set mem0 := Function.update (Function.update (Function.update st.mem buf k) (buf + 1) bWord) (buf + 2) 1
  -- 2. `s0 := 1; t0 := k; while 1 < t0 { t0 := t0 / 2; s0 := s0 + s0 }; s0 := s0 + s0`
  obtain ⟨s4, _, _, ha_s0, r4, _⟩ := runs_seq_of_noRet rfl r3
  obtain ⟨vs0, hvs0, _, rfl, _⟩ := runs_assign_iff.mp ha_s0
  have hvs0_1 : vs0 = 1 := by simp [Expr.eval, h1w] at hvs0; exact hvs0.symm
  subst vs0
  obtain ⟨s5, _, _, ha_t0, r5, _⟩ := runs_seq_of_noRet rfl r4
  obtain ⟨vt0, hvt0, _, rfl, _⟩ := runs_assign_iff.mp ha_t0
  have hvt0_k : vt0 = k := by simp [Expr.eval, hregs, argRegs] at hvt0; exact hvt0.symm
  subst vt0
  obtain ⟨s6, _, _, hlog_loop, r6, _⟩ := runs_seq_of_noRet rfl r5
  have hlog := dictCreateBig_log_loop (buf := buf) (k := k) (bWord := bWord) hk1 h1w h2w h700
    k 1 _ s6 _ hk1 (by simp [dictLogK])
    (by simp [hregs, argRegs]) (by simp [hregs, argRegs]) (by simp [hregs, argRegs])
    (by simp) (by simp) hlog_loop
  obtain ⟨hs6_m, hs6_p, hs6_0, hs6_1, hs6_2, hs6_3⟩ := hlog
  -- `s0 := s0 + s0; pPow2 := ...`
  obtain ⟨s7, _, _, ha_s2, r7, _⟩ := runs_seq_of_noRet rfl r6
  obtain ⟨vs2, hvs2, _, rfl, _⟩ := runs_assign_iff.mp ha_s2
  have hvs2_eq : vs2 = dictS k := by
    have hsw : 2 ^ dictLogK k + 2 ^ dictLogK k < 2 ^ w := by
      have : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (by omega); omega
    simp only [Expr.eval, BinOp.eval, hs6_3, hsw, ↓reduceIte, Option.some.injEq] at hvs2
    rw [← hvs2]; unfold dictS; rw [pow_succ']; ring
  subst vs2
  obtain ⟨s8, _, _, ha_pp, r8, _⟩ := runs_seq_of_noRet rfl r7
  obtain ⟨vpp, hvpp, _, rfl, _⟩ := runs_assign_iff.mp ha_pp
  have hvpp_eq : vpp = buf + offPow2 k := by
    have hpow2_eq : buf + 3200 + 5 * k + 64 * dictS k + 2 * k + 1 + 20 * dictS k + k = buf + offPow2 k := by
      unfold offPow2 OFF_FIXED META_STRIDE dictBQ; omega
    have hpow2_w : buf + offPow2 k < 2 ^ w := by omega
    have h3200w : 3200 < 2 ^ w := by omega
    have h5w : 5 < 2 ^ w := by omega
    have h64w : 64 < 2 ^ w := by omega
    have h20w : 20 < 2 ^ w := by omega
    have h5kw : 5 * k < 2 ^ w := by omega
    have h64sw : 64 * dictS k < 2 ^ w := by omega
    have h2kw : 2 * k < 2 ^ w := by omega
    have h20sw : 20 * dictS k < 2 ^ w := by omega
    have ha1 : buf + 3200 < 2 ^ w := by omega
    have ha2 : buf + 3200 + 5 * k < 2 ^ w := by omega
    have ha3 : buf + 3200 + 5 * k + 64 * dictS k < 2 ^ w := by omega
    have ha4 : buf + 3200 + 5 * k + 64 * dictS k + 2 * k < 2 ^ w := by omega
    have ha5 : buf + 3200 + 5 * k + 64 * dictS k + 2 * k + 1 < 2 ^ w := by omega
    have ha6 : buf + 3200 + 5 * k + 64 * dictS k + 2 * k + 1 + 20 * dictS k < 2 ^ w := by omega
    have ha7 : buf + 3200 + 5 * k + 64 * dictS k + 2 * k + 1 + 20 * dictS k + k < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3), Function.update_self,
      hs6_0, hs6_1, h3200w, h5w, h64w, h2w, h1w, h20w, h5kw, h64sw, h2kw, h20sw,
      ha1, ha2, ha3, ha4, ha5, ha6, ha7, ↓reduceIte, Option.some.injEq] at hvpp
    rw [← hvpp]; exact hpow2_eq
  subst vpp
  -- 3. `u := initMathParams(buf, k, buf + offPow2 k)`
  obtain ⟨s9, _, _, hc_init, r9, _⟩ := runs_seq_of_noRet rfl r8
  obtain ⟨vs_i, body_i, o_i, sb_i, k_i, ha_i, hp_i, hbod_i, _, rfl, _⟩ := runs_call_iff.mp hc_init
  rw [hinit_proc, Option.some.injEq] at hp_i; subst hp_i
  have hvs_i : vs_i = [buf, k, buf + offPow2 k] := by
    simp only [evalArgs, Expr.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3), Function.update_self, hs6_0, hs6_1,
      Option.some.injEq] at ha_i
    exact ha_i.symm
  subst hvs_i
  have hpos_i : sb_i.pos = st.pos := by
    have := dictProgram_det_pos_eq isDictDet_initMathParams hinit_proc hbod_i
    simpa [startState, hs6_p] using this
  have hmem0_w : ∀ a, mem0 a < 2 ^ w := fun a => by
    dsimp only [mem0]
    by_cases h2 : a = buf + 2; · subst h2; simp [h1w]
    · rw [Function.update_of_ne h2]
      by_cases h1 : a = buf + 1; · subst h1; simp; omega
      · rw [Function.update_of_ne h1]
        by_cases h0 : a = buf; · subst h0; simp; omega
        · rw [Function.update_of_ne h0]; exact hw.2 a
  set hdr0 := memSlice mem0 buf 32
  set pow0 := memSlice mem0 (buf + offPow2 k) (k + 1)
  have hd_init : (heapOfList buf hdr0).Disjoint (heapOfList (buf + offPow2 k) pow0) :=
    heapOfList_disjoint (by simp [hdr0, pow0, memSlice_length]; unfold OFF_FIXED at hpow2_ge; omega)
  have hinit_pre : ((initMathParamsSpec w).withCost fun x _ => D.K_init * (x.1 + 1)).pre
      (k, hdr0, pow0) [buf, k, buf + offPow2 k]
      ((heapOfList buf hdr0).union (heapOfList (buf + offPow2 k) pow0))
      ((D.K_init * (k + 1) : ℕ) : ℤ) := by
    simp only [Spec.withCost, initMathParamsSpec]
    refine ⟨_, Heap.empty, 0, _, Heap.disjoint_empty_right _, (Heap.union_empty _).symm,
      (zero_add _).symm, ?_, ⟨rfl, rfl⟩⟩
    simp only [Assn.iSup_apply]; refine ⟨buf, buf + offPow2 k, ?_⟩
    have hmul : (⌜[buf, k, buf + offPow2 k] = [buf, k, buf + offPow2 k] ∧ K0 ≤ k ∧
        hdr0.length = HDR_SIZE ∧ pow0.length = k + 1 ∧ dictMemSize k < 2 ^ w⌝ *
        (Assn.list buf hdr0 * Assn.list (buf + offPow2 k) pow0))
        ((heapOfList buf hdr0).union (heapOfList (buf + offPow2 k) pow0)) 0 :=
      Assn.pure_mul_apply.mpr ⟨⟨rfl, hk, by simp [hdr0, memSlice_length, HDR_SIZE],
        by simp [pow0, memSlice_length], hmem_w⟩,
        ⟨_, _, 0, 0, hd_init, rfl, rfl, assn_list_heapOfList buf hdr0, assn_list_heapOfList (buf + offPow2 k) pow0⟩⟩
    simpa only [mul_assoc] using hmul
  have hw_sti : WordsOk w (startState [buf, k, buf + offPow2 k] s6.mem s6.pos) :=
    ⟨fun r => by simp only [startState]; rcases r with _ | _ | _ | r <;> simp <;> omega,
     by rw [hs6_m]; exact hmem0_w⟩
  obtain ⟨⟨hi', ci', hqi', hini', _, _, hsame_i⟩, hw_sbi⟩ :=
    Meets.apply_runs D.hInit hinit_proc (st := startState [buf, k, buf + offPow2 k] s6.mem s6.pos)
      rfl hinit_pre
      (by rw [hs6_m]; exact (Heap.in_union hd_init).mpr ⟨heapOfList_in_self mem0 buf 32,
        heapOfList_in_self mem0 (buf + offPow2 k) (k + 1)⟩)
      (Heap.addrOk_union.mpr ⟨heapOfList_addrOk (by simp [hdr0, memSlice_length]; omega),
        heapOfList_addrOk (by simp [pow0, memSlice_length]; omega)⟩) hw_sti hbod_i
  obtain ⟨hia, _, cia, _, _, rfl, _, hposti, _⟩ := hqi'
  simp only [Spec.withCost, initMathParamsSpec, Assn.iSup_apply] at hposti
  obtain ⟨ib1, ib2, pow1, hposti⟩ := hposti
  simp only [mul_assoc] at hposti
  obtain ⟨⟨hargs_i, _, _, _⟩, hlist_i⟩ := Assn.pure_mul_apply.mp hposti
  simp only [List.cons.injEq] at hargs_i
  rw [← hargs_i.1, ← hargs_i.2.2.1] at hlist_i
  have hhdr_i := memSlice_of_assn_list_mul hlist_i hini'.of_union_left
  simp only [List.length_set, hdr0, memSlice_length] at hhdr_i
  have hsbi_hdr_at : ∀ j < 32, sb_i.mem (buf + j) =
      ((((((hdr0.set HDR_LOGK (dictLogK k)).set HDR_S (dictS k)).set HDR_BK (dictBk k)).set
        HDR_Q (dictQ k)).set HDR_MAXBKT (dictMaxBucket k)).set HDR_ARENAMAX (dictArenaMax k)).getD j 0 := by
    intro j hj
    have h1 := congrArg (fun l => l.getD j 0) hhdr_i
    rw [List.getD_eq_getElem _ 0 (by simp [memSlice]; omega)] at h1
    simp only [memSlice, List.getElem_ofFn] at h1
    exact h1
  have hsbi_3 : sb_i.mem (buf + 3) = 0 := by
    rw [hsbi_hdr_at 3 (by omega)]
    repeat rw [inv_getD_set_ne (by decide)]
    have h1 : hdr0.getD 3 0 = mem0 (buf + 3) := by
      dsimp only [hdr0]
      rw [List.getD_eq_getElem _ 0 (by simp [memSlice])]
      simp only [memSlice, List.getElem_ofFn]
    rw [h1]; dsimp only [mem0]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hzero_at (buf + 3) (by omega) (by omega)
  have hsbi_5 : sb_i.mem (buf + 5) = dictLogK k := by
    rw [hsbi_hdr_at 5 (by omega)]
    repeat rw [inv_getD_set_ne (by decide)]
    exact inv_getD_set_self (by simp [hdr0, memSlice_length, HDR_LOGK])
  have hsbi_7 : sb_i.mem (buf + 7) = dictBk k := by
    rw [hsbi_hdr_at 7 (by omega)]
    repeat rw [inv_getD_set_ne (by decide)]
    exact inv_getD_set_self (by simp [hdr0, memSlice_length, HDR_BK])
  have hsbi_8 : sb_i.mem (buf + 8) = dictQ k := by
    rw [hsbi_hdr_at 8 (by omega)]
    repeat rw [inv_getD_set_ne (by decide)]
    exact inv_getD_set_self (by simp [hdr0, memSlice_length, HDR_Q])
  have hsbi_mid : ∀ a, buf + 32 ≤ a → a < buf + OFF_FIXED → sb_i.mem a = 0 := fun a ha1 ha2 => by
    have hsame := hsame_i a (by
      simp only [Heap.union_eq_none]
      exact ⟨heapOfList_apply_none (by simp [hdr0, memSlice_length]; omega),
        heapOfList_apply_none (by simp [pow0, memSlice_length]; unfold OFF_FIXED at *; omega)⟩)
    dsimp only [startState] at hsame
    rw [hsame, hs6_m]
    dsimp only [mem0]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hzero_at a (by omega) (by unfold OFF_FIXED at *; omega)
  -- 4. `logk := mem[buf+5]; bk := mem[buf+7]; q := mem[buf+8]`
  obtain ⟨s10, _, _, ha_lk, r10, _⟩ := runs_seq_of_noRet rfl r9
  obtain ⟨vlk, hvlk, _, rfl, _⟩ := runs_assign_iff.mp ha_lk
  have hvlk_eq : vlk = dictLogK k := by
    have h5w : 5 < 2 ^ w := by omega
    have hb5w : buf + 5 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      hs6_0, h5w, hb5w, ↓reduceIte, Option.map_some, hsbi_5, Option.some.injEq] at hvlk
    exact hvlk.symm
  subst vlk
  obtain ⟨s11, _, _, ha_bk, r11, _⟩ := runs_seq_of_noRet rfl r10
  obtain ⟨vbk, hvbk, _, rfl, _⟩ := runs_assign_iff.mp ha_bk
  have hvbk_eq : vbk = dictBk k := by
    have h7w : 7 < 2 ^ w := by omega
    have hb7w : buf + 7 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 7),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 6), Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), hs6_0, h7w, hb7w, ↓reduceIte,
      Option.map_some, hsbi_7, Option.some.injEq] at hvbk
    exact hvbk.symm
  subst vbk
  obtain ⟨s12, _, _, ha_q, r12, _⟩ := runs_seq_of_noRet rfl r11
  obtain ⟨vq, hvq, _, rfl, _⟩ := runs_assign_iff.mp ha_q
  have hvq_eq : vq = dictQ k := by
    have h8w : 8 < 2 ^ w := by omega
    have hb8w : buf + 8 < 2 ^ w := by omega
    simp only [Expr.eval, BinOp.eval, Function.update_of_ne (by decide : (0 : ℕ) ≠ 8),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 7), Function.update_of_ne (by decide : (0 : ℕ) ≠ 6),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 5), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      hs6_0, h8w, hb8w, ↓reduceIte, Option.map_some, hsbi_8, Option.some.injEq] at hvq
    exact hvq.symm
  subst vq
  exact dictCreateBig_tail_tape D hw_sbi hpos_i hk hmem_w hbuf hbw1 h2bw hbkbw h6bw
    (by simp [hs6_0]) (by simp [hs6_2]) (by simp) (by simp) (by simp) hsbi_3 hsbi_mid r12

end Vizing.Dict
