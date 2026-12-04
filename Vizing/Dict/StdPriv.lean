module

public import Vizing.Prob.OracleGlue
public import WordRAM.Std.Array
public import WordRAM.Std.Limbs
public import WordRAM.Std.LimbsBits
public import WordRAM.Std.LimbsMul
public import WordRAM.Std.LimbsShift
public import WordRAM.Std.LimbsDiv
import WordRAM.Sep.Tactic

/-!
# Private-region-parametric specs (`MeetsPriv`) for `WordRAM.Std` procedures used by the dictionary

Proves `MeetsPriv` and `MeetsPrivO` for the `WordRAM.Std` procedures called by the dictionary of
Proposition 5.6 (`Vizing/Dict/Prog*.lean`): `copy`, `limbsAdd`, `limbsSub`, `limbsCmp`,
`limbsIsZero`, `limbsEq`, `limbsMul`, `limbsShr`, `limbsShl1`, and `limbsDivMod` (`fill` is already
in `Vizing/Prob/OracleGlue.lean`).
-/

public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing

namespace Vizing.Dict

/-! ### `copy` -/

theorem copy_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copy) :
    MeetsPriv w p f ((copySpec w).withCost fun x _ => 17 * x.1.length + 10) := by
  intro isPriv
  sep_enter ⟨xs, ys⟩
  sep_for fun i => ⟨[s, d, xs.length, i], (), i ≤ xs.length, 8 * (xs.length - i) + 2,
    [Assn.list s xs, Assn.list d (xs.take i ++ ys.drop i)]⟩
  · sep_run
    exact set_take_append_drop hhi h.ge rfl
  · sep_run

theorem copy_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some copy) :
    MeetsPrivO w p f (copySpec w) fun x _ => x.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (copy_meetsPriv hp) (by wram_dominated)

/-! ### `limbsAdd`, `limbsSub`, `limbsCmp` -/

theorem limbsAdd_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsAdd) :
    MeetsPriv w p f ((limbsAddSpec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  intro isPriv
  sep_enter ⟨b, xs, ys, zs⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hrun := addRun_spec h_4 h_2 h_3 h
  sep_step
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[pa, pb, pc, xs.length, b, 2 ^ b, (carryRun (addStep b xs ys) i).2,
    i, t], (), i ≤ xs.length, 40 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc ((carryRun (addStep b xs ys) i).1 ++ zs.drop i)]⟩) with t
  · obtain ⟨_, hc, hL⟩ := hrun i (by wr_omega)
    have hxi : xs[i]'(by wr_omega) = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hyi : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hxl := h_2.getD_lt i
    have hyl := h_3.getD_lt i
    have hlen := length_append_drop (zs := zs) (length_carryRun (addStep b xs ys) i) (by wr_omega)
    sep_run
    · rw [hs, hxi, hyi, set_append_drop (length_carryRun _ i) (by wr_omega)]; rfl
    · rw [hs, hxi, hyi]; rfl
  · obtain ⟨hv, hc, hL⟩ := hrun xs.length le_rfl
    rw [List.take_length, List.take_of_length_le (by wr_omega)] at hv
    change Nat.ofDigits (2 ^ b) (addLimbs b xs ys) + _ = _ at hv
    have hrun' : (carryRun (addStep b xs ys) xs.length).1 ++ zs.drop xs.length = addLimbs b xs ys := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil]; rfl
    rw [hrun']
    sep_run

theorem limbsAdd_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsAdd) :
    MeetsPrivO w p f (limbsAddSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsAdd_meetsPriv hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

theorem limbsSub_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsSub) :
    MeetsPriv w p f ((limbsSubSpec w).withCost fun x _ => 60 * x.2.1.length + 30) := by
  intro isPriv
  sep_enter ⟨b, xs, ys, zs⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hrun := subRun_spec h_4 h_2 h_3 h
  sep_step
  sep_step
  sep_for fun i => ⟨[pa, pb, pc, xs.length, b, 2 ^ b, (carryRun (subStep b xs ys) i).2, i], (),
    i ≤ xs.length, 50 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pb ys,
      Assn.list pc ((carryRun (subStep b xs ys) i).1 ++ zs.drop i)]⟩
  · obtain ⟨_, hc, hL⟩ := hrun i (by wr_omega)
    have hxi : xs[i]'(by wr_omega) = xs.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hyi : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hxl := h_2.getD_lt i
    have hyl := h_3.getD_lt i
    have hlen := length_append_drop (zs := zs) (length_carryRun (subStep b xs ys) i) (by wr_omega)
    sep_run
    · rw [hxi, hyi, set_append_drop (length_carryRun _ i) (by wr_omega)]; rfl
    · rw [hxi, hyi]; rfl
  · obtain ⟨hv, hc, hL⟩ := hrun xs.length le_rfl
    rw [List.take_length, List.take_of_length_le (by wr_omega)] at hv
    change Nat.ofDigits (2 ^ b) (subLimbs b xs ys) + _ = _ at hv
    have hrun' : (carryRun (subStep b xs ys) xs.length).1 ++ zs.drop xs.length = subLimbs b xs ys := by
      rw [List.drop_of_length_le (by wr_omega), List.append_nil]; rfl
    rw [hrun']
    sep_run

theorem limbsSub_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsSub) :
    MeetsPrivO w p f (limbsSubSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsSub_meetsPriv hp) ⟨60, fun _ => by dsimp only; wr_omega⟩

theorem limbsCmp_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some limbsCmp) :
    MeetsPriv w p f (limbsCmpSpec.withCost fun x _ => 40 * x.2.1.length + 20) := by
  intro isPriv
  sep_enter ⟨b, xs, ys⟩
  sep_run
  sep_while (fun (x : ℕ × ℕ) => (⟨[pa, pb, xs.length, x.1, x.2], (), x.1 ≤ xs.length ∧
      ((x.2 = 1 ∧ xs.drop x.1 = ys.drop x.1) ∨ (x.1 = 0 ∧
        x.2 = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys))),
      35 * x.1 + 10, [Assn.list pa xs, Assn.list pb ys]⟩ : OSInv Unit))
    (fun x => x.1) from (xs.length, 1) with ⟨i, r⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by wr_omega⟩
    obtain ⟨rfl, hdrop⟩ := hinv_1.resolve_right (by wr_omega)
    have hj : j < xs.length := by wr_omega
    sep_step
    have hxj : xs[j]'hj = xs.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    have hyj : ys[j]'(by wr_omega) = ys.getD j 0 := (List.getD_eq_getElem _ _ _).symm
    sep_step
    · have hlt : Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys :=
        ofDigits_lt_of_top h_3 h_1 h hj hdrop (by rw [← hxj, ← hyj]; exact hcond_1)
      sep_run
      right; exact ⟨rfl, by simp [cmpCode, hlt]⟩
    · sep_step
      · have hlt : Nat.ofDigits (2 ^ b) ys < Nat.ofDigits (2 ^ b) xs :=
          ofDigits_lt_of_top h_3 h_2 h.symm (by wr_omega) hdrop.symm
            (by rw [← hxj, ← hyj]; exact hcond_2)
        have hcode : 2 = cmpCode (Nat.ofDigits (2 ^ b) xs) (Nat.ofDigits (2 ^ b) ys) := by
          simp only [cmpCode, show ¬ Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys by wr_omega,
            show Nat.ofDigits (2 ^ b) xs ≠ Nat.ofDigits (2 ^ b) ys by wr_omega, ↓reduceIte]
        sep_run
      · have heq : xs.getD j 0 = ys.getD j 0 := by rw [← hxj, ← hyj]; wr_omega
        sep_run
        left; exact ⟨rfl, drop_eq_of_getD h hj hdrop heq⟩
  · rcases hinv_1 with ⟨rfl, hdrop⟩ | ⟨-, rfl⟩
    · simp only [List.drop_zero] at hdrop
      subst hdrop
      sep_run
      simp [cmpCode]
    · sep_run
  · left; exact ⟨rfl, by rw [List.drop_of_length_le le_rfl, List.drop_of_length_le (by wr_omega)]⟩

theorem limbsCmp_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hw : 2 < 2 ^ w)
    (hp : p.procs[f]? = some limbsCmp) :
    MeetsPrivO w p f limbsCmpSpec fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsCmp_meetsPriv hw hp) ⟨40, fun _ => by dsimp only; wr_omega⟩

/-! ### `limbsIsZero`, `limbsEq` -/

theorem limbsIsZero_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsIsZero) :
    MeetsPriv w p f ((limbsIsZeroSpec w).withCost fun x _ => 30 * x.2.length + 20) := by
  intro isPriv
  sep_enter ⟨b, xs⟩
  sep_step
  sep_for fun i => ⟨[pa, xs.length,
      if Nat.ofDigits (2 ^ b) (xs.take i) = 0 then 1 else 0, i], (), i ≤ xs.length,
    20 * (xs.length - i) + 5, [Assn.list pa xs]⟩
  · have hz := ofDigits_take_succ_eq_zero b hhi
    sep_run
  · sep_run

theorem limbsIsZero_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsIsZero) :
    MeetsPrivO w p f (limbsIsZeroSpec w) fun x _ => x.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsIsZero_meetsPriv hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

theorem limbsEq_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsEq) :
    MeetsPriv w p f ((limbsEqSpec w).withCost fun x _ => 30 * x.2.1.length + 20) := by
  intro isPriv
  sep_enter ⟨b, xs, ys⟩
  sep_step
  sep_for fun i => ⟨[pa, pb, xs.length, if xs.take i = ys.take i then 1 else 0, i], (),
    i ≤ xs.length, 20 * (xs.length - i) + 5, [Assn.list pa xs, Assn.list pb ys]⟩
  · have hz := take_succ_eq_iff hhi h
    sep_run
    · have hne : xs[i] ≠ ys[i] := fun e => hcond (xor_eq_zero_iff.2 e)
      simp [hz, hne]
    · simp [hz, xor_eq_zero_iff.1 hcond]
  · have he := ofDigits_eq_iff h_1 h_2 h
    rw [List.take_of_length_le le_rfl, List.take_of_length_le (by wr_omega)]
    sep_run

theorem limbsEq_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsEq) :
    MeetsPrivO w p f (limbsEqSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsEq_meetsPriv hp) ⟨30, fun _ => by dsimp only; wr_omega⟩

/-! ### `limbsMul` -/

theorem limbsMul_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsMul) :
    MeetsPriv w p f ((limbsMulSpec w).withCost fun x _ => limbsMulCost x.2.1.length x.2.2.length) := by
  intro isPriv
  sep_enter ⟨b, xs, ys⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  have hacc := mulAcc_spec h_2 h h_1
  sep_step
  sep_for (fun i (t : ℕ × ℕ × ℕ) => ⟨[pa, pb, pc, xs.length, ys.length, b, 2 ^ b, i, t.1,
      t.2.1, t.2.2], (), i ≤ ys.length,
    (ys.length - i) * (50 * xs.length + 50) + 5,
    [Assn.list pa xs, Assn.list pb ys, Assn.list pc (mulAcc b xs ys i)]⟩) with ⟨c₀, j₀, s₀⟩
  · obtain ⟨hlen, hlim, hzero, -⟩ := hacc i (by wr_omega)
    have hyi := h_1.getD_lt i
    have hyi' : ys[i]'(by wr_omega) = ys.getD i 0 := (List.getD_eq_getElem _ _ _).symm
    have hrun := rowRun_spec h_2 h hlim (i := i) hyi
    sep_apply (congrArg (Assn.list pc) (show mulAcc b xs ys i =
      ((mulAcc b xs ys i).take i ++ (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) 0).1) ++
        (mulAcc b xs ys i).drop (i + 0) by simp [carryRun]))
    sep_step
    sep_for (fun j (t : ℕ) => ⟨[pa, pb, pc, xs.length, ys.length, b, 2 ^ b, i,
        (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).2, j, t], (), j ≤ xs.length,
      40 * (xs.length - j) + ((ys.length - (i + 1)) * (50 * xs.length + 50) + 25),
      [Assn.list pa xs, Assn.list pb ys,
        Assn.list pc (((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1) ++
          (mulAcc b xs ys i).drop (i + j))]⟩) with t₀
    · obtain ⟨-, hc, hL⟩ := hrun j (by wr_omega)
      have hPl : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1).length = i + j := by
        simp [length_carryRun]; wr_omega
      have hll := length_append_drop (zs := mulAcc b xs ys i) hPl (by wr_omega)
      have ha := getElem_append_drop (A := mulAcc b xs ys i) hPl (by wr_omega) (by wr_omega)
      have hxj : xs[j]'(by wr_omega) = xs.getD j 0 := (List.getD_eq_getElem _ _ _).symm
      have hxl := h.getD_lt j
      have hal := hlim.getD_lt (i + j)
      have hword := limb_bound h_3 hxl hyi hc hal
      have hprod : xs[j]'(by wr_omega) * ys[i]'(by wr_omega) < 2 ^ w := by rw [hxj, hyi']; wr_omega
      clear hacc hrun hzero
      have hs1 : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1 ++
          (mulAcc b xs ys i).drop (i + j))[i + j]'(by wr_omega) + xs[j]'(by wr_omega) * ys[i]'(by wr_omega)
          < 2 ^ w := by rw [ha, hxj, hyi']; wr_omega
      have hs2 : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).1 ++
          (mulAcc b xs ys i).drop (i + j))[i + j]'(by wr_omega) + xs[j]'(by wr_omega) * ys[i]'(by wr_omega) +
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) j).2 < 2 ^ w := by
        rw [ha, hxj, hyi']; wr_omega
      sep_run
      all_goals first
        | (rw [hs, ha, hxj, hyi']; rfl)
        | (rw [set_append_drop hPl (by wr_omega), hs, ha, hxj, hyi']
           simp only [carryRun, rowStep, List.append_assoc]; try rfl)
    · obtain ⟨-, hc, hL⟩ := hrun xs.length le_rfl
      have hPl : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).1).length =
          i + xs.length := by
        simp [length_carryRun]; wr_omega
      have hll := length_append_drop (zs := mulAcc b xs ys i) hPl (by wr_omega)
      have hnext : ((mulAcc b xs ys i).take i ++
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).1 ++
          (mulAcc b xs ys i).drop (i + xs.length)).set (i + xs.length)
          (carryRun (rowStep b xs (mulAcc b xs ys i) i (ys.getD i 0)) xs.length).2 =
          mulAcc b xs ys (i + 1) := by
        rw [set_append_drop hPl (by wr_omega)]; rfl
      clear hacc hrun hzero
      sep_run
  · obtain ⟨-, hlim, -, hval⟩ := hacc ys.length le_rfl
    rw [List.take_length] at hval
    rw [show mulAcc b xs ys ys.length = mulLimbsAll b xs ys from rfl] at hlim hval ⊢
    sep_run
  · simp only [limbsMulCost, Nat.sub_zero]; push_cast; ring_nf; wr_omega

theorem limbsMul_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsMul) :
    MeetsPrivO w p f (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsMul_meetsPriv hp) ⟨60, fun _ => by simp only [limbsMulCost]; wr_nlinarith⟩

/-! ### `limbsShr` -/

theorem limbsShr_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShr) :
    MeetsPriv w p f ((limbsShrSpec w).withCost fun x _ => 65 * x.2.1.length + 40) := by
  intro isPriv
  sep_enter ⟨b, xs, n, zs⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  sep_step
  sep_step
  sep_step
  sep_for (fun i (t : ℕ × ℕ) => ⟨[pa, pc, xs.length, n, b, 2 ^ b, n / b, n % b, i, t.1, t.2], (),
    i ≤ xs.length, 55 * (xs.length - i) + 5,
    [Assn.list pa xs, Assn.list pc (toLimbs b i (Nat.ofDigits (2 ^ b) xs >>> n) ++ zs.drop i)]⟩)
    with ⟨t₁, t₂⟩
  · have hs := set_toLimbs (b := b) (V := Nat.ofDigits (2 ^ b) xs >>> n) (zs := zs) (i := i)
      (by wr_omega)
    rw [limb_shr _ _ _ _ (by wr_omega), ← getD_eq_limb h_1, ← getD_eq_limb h_1] at hs
    by_cases c₁ : n / b < xs.length - i
    · rw [List.getD_eq_getElem xs 0 (show i + n / b < xs.length by wr_omega)] at hs
      by_cases c₂ : n / b < xs.length - i - 1
      · rw [List.getD_eq_getElem xs 0 (show i + n / b + 1 < xs.length by wr_omega)] at hs
        have hw := shl_lt (h_1 _ (List.getElem_mem (show i + n / b + 1 < xs.length by wr_omega)))
          (Nat.sub_le b (n % b)) h_3
        sep_run
      · rw [List.getD_eq_default xs 0 (show xs.length ≤ i + n / b + 1 by wr_omega)] at hs
        sep_run
    · rw [List.getD_eq_default xs 0 (show xs.length ≤ i + n / b by wr_omega),
        List.getD_eq_default xs 0 (show xs.length ≤ i + n / b + 1 by wr_omega)] at hs
      sep_run
  · have hl := toLimbs_append_drop (b := b) (V := Nat.ofDigits (2 ^ b) xs >>> n) (zs := zs) h
    have hv := ofDigits_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)
    rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le _ _) (ofDigits_lt_pow h_1))] at hv
    have hL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs >>> n)
    sep_run

theorem limbsShr_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShr) :
    MeetsPrivO w p f (limbsShrSpec w) fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsShr_meetsPriv hp) ⟨65, fun _ => by dsimp only; wr_omega⟩

/-! ### `limbsShl1` and `limbsDivMod` -/

theorem limbsShl1_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShl1) :
    MeetsPriv w p f ((limbsShl1Spec w).withCost fun x _ => 50 * x.2.1.length + 30) := by
  intro isPriv
  sep_enter ⟨b, xs, c⟩
  have h2b := two_le_pow h_2
  have h2bw := pow_lt_pow_w h_2 h_3
  sep_step
  sep_for (fun i (t : ℕ) => ⟨[pa, xs.length,
      (2 * Nat.ofDigits (2 ^ b) (xs.take i) + c) / 2 ^ (b * i), b, 2 ^ b, i, t], (),
    i ≤ xs.length, 40 * (xs.length - i) + 5,
    [Assn.list pa (toLimbs b i (2 * Nat.ofDigits (2 ^ b) xs + c) ++ xs.drop i)]⟩) with t
  · obtain ⟨hmod, hdiv, hlt⟩ := shl1_step h_1 h hhi
    have hs := set_toLimbs (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) (zs := xs) hhi
    have hx := getElem_toLimbs_append_drop (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) hhi
      (by simp [length_toLimbs]; wr_omega)
    sep_run
    rw [hx]
    have := Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hlt
    wr_omega
  · have hl := toLimbs_append_drop (b := b) (V := 2 * Nat.ofDigits (2 ^ b) xs + c) (zs := xs) rfl
    have hv := ofDigits_toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)
    have hL := limbs_toLimbs b xs.length (2 * Nat.ofDigits (2 ^ b) xs + c)
    have hcr := shl1_carry_le h_1 h le_rfl
    rw [List.take_of_length_le le_rfl] at hcr ⊢
    sep_run

theorem limbsShl1_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some limbsShl1) :
    MeetsPrivO w p f (limbsShl1Spec w) fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsShl1_meetsPriv hp) ⟨50, fun _ => by dsimp only; wr_omega⟩

theorem limbsDivMod_meetsPriv {w : ℕ} {p : Program} {f isz shl sub cp Kz Kh Ks Kc : ℕ}
    (hp : p.procs[f]? = some (limbsDivMod isz shl sub cp))
    (hz : MeetsPriv w p isz ((limbsIsZeroSpec w).withCost fun x _ => Kz * (x.2.length + 1)))
    (hh : MeetsPriv w p shl ((limbsShl1Spec w).withCost fun x _ => Kh * (x.2.1.length + 1)))
    (hs : MeetsPriv w p sub ((limbsSubSpec w).withCost fun x _ => Ks * (x.2.1.length + 1)))
    (hc : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kc * (x.1.length + 1))) :
    MeetsPriv w p f ((limbsDivModSpec w).withCost fun x _ =>
      limbsDivModCost Kz Kh Ks Kc x.2.1.length x.1) := by
  intro isPriv
  have hz' := hz isPriv
  have hh' := hh isPriv
  have hs' := hs isPriv
  have hc' := hc isPriv
  sep_enter ⟨b, xs, ys, ts⟩
  have h2b := two_le_pow h_4
  have h2bw := pow_lt_pow_w h_4 h_5
  have hw : 1 < 2 ^ w := by wr_omega
  have hXM := ofDigits_lt_pow h_2
  have hYM := ofDigits_lt_pow h_3
  rw [h] at hYM
  have hrep : Limbs b (List.replicate xs.length 0) := fun x hx => by
    rw [(List.mem_replicate.1 hx).2]; exact Nat.two_pow_pos b
  have hrv : Nat.ofDigits (2 ^ b) (List.replicate xs.length 0) = 0 :=
    ofDigits_eq_zero fun x hx => (List.mem_replicate.1 hx).2
  have hX0 : Nat.ofDigits (2 ^ b) xs / 2 ^ (b * xs.length) = 0 := Nat.div_eq_of_lt hXM
  sep_step from (b, _)
  sep_step
  subst hz_1 ht
  sep_while (fun (x : ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) => (⟨[px, py, pq, pr, pt,
      xs.length, b, if Nat.ofDigits (2 ^ b) ys = 0 then 1 else 0, x.1, x.2.2.2.2.1,
      x.2.2.2.2.2.1, x.2.2.2.2.2.2], (),
    x.1 ≤ b * xs.length ∧ x.2.1.length = xs.length ∧ Limbs b x.2.1 ∧
      Nat.ofDigits (2 ^ b) x.2.1 = Nat.ofDigits (2 ^ b) xs / 2 ^ x.1 % Nat.ofDigits (2 ^ b) ys ∧
      x.2.2.1.length = xs.length ∧ Limbs b x.2.2.1 ∧
      Nat.ofDigits (2 ^ b) x.2.2.1 =
        Nat.ofDigits (2 ^ b) xs / 2 ^ x.1 / Nat.ofDigits (2 ^ b) ys * 2 ^ x.1 ∧
      x.2.2.2.1.length = xs.length,
    x.1 * ((Kh + Ks + Kc) * (xs.length + 1) + 80) + 20,
    [Assn.list px xs, Assn.list py ys, Assn.list pq x.2.2.1, Assn.list pr x.2.1,
      Assn.list pt x.2.2.2.1]⟩ : OSInv Unit))
    (fun x => x.1) from (b * xs.length, List.replicate xs.length 0, List.replicate xs.length 0,
      ts, 0, 0, 0) with ⟨t, rs, qs, ts', d, c, u⟩
  · obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by wr_omega⟩
    have htb : t / b < xs.length := (Nat.div_lt_iff_lt_mul (by wr_omega)).2 (by rw [Nat.mul_comm]; wr_omega)
    have hbit := bit_of_limb (by wr_omega) h_2 htb
    have hd1 : (xs[t / b] >>> (t % b)) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    sep_step
    sep_step
    sep_step
    sep_step
    have hLlen : (toLimbs b rs.length (2 * Nat.ofDigits (2 ^ b) rs + d_1)).length = xs.length := by
      rw [length_toLimbs, hinv_1]
    have h_shl_le : (2 * Nat.ofDigits (2 ^ b) rs + d_1) / 2 ^ (b * rs.length) ≤ 1 := by
      assumption
    have h_shl_val :
        Nat.ofDigits (2 ^ b) (toLimbs b rs.length (2 * Nat.ofDigits (2 ^ b) rs + d_1)) =
        (2 * Nat.ofDigits (2 ^ b) rs + d_1) % 2 ^ (b * rs.length) := by
      assumption
    generalize toLimbs b rs.length (2 * Nat.ofDigits (2 ^ b) rs + d_1) = L at *
    have hlenT : (subLimbs b L ys).length = xs.length := by
      simp [subLimbs, length_carryRun, hLlen]
    have h_sub_le : subBorrow b L ys ≤ 1 := by assumption
    have h_sub_lim : Limbs b (subLimbs b L ys) := by assumption
    have h_sub_val :
        Nat.ofDigits (2 ^ b) (subLimbs b L ys) + Nat.ofDigits (2 ^ b) ys =
        Nat.ofDigits (2 ^ b) L + subBorrow b L ys * (2 ^ b) ^ L.length := by
      assumption
    generalize subLimbs b L ys = T at *
    rw [← hu_1] at h_sub_le h_sub_val
    rw [h_shl_val, hLlen, ← pow_mul, ← hinv_1, hinv_3, hinv_1] at h_sub_val
    have hc2 : c_1 + 1 < 2 ^ w := by have := hc_1 ▸ h_shl_le; wr_omega
    rw [hinv_3, hinv_1] at hc_1
    have hTM := ofDigits_lt_pow h_sub_lim
    rw [hlenT] at hTM
    have hH' := div_pow_eq_bit (Nat.ofDigits (2 ^ b) xs) t
    rw [← hbit, ← hd_1] at hH'
    have hHM : 2 * (Nat.ofDigits (2 ^ b) xs / 2 ^ (t + 1)) + d_1 < 2 ^ (b * xs.length) := by
      rw [← hH']; exact lt_of_le_of_lt (Nat.div_le_self _ _) hXM
    have hd2 : d_1 ≤ 1 := by rw [hd_1]; exact hd1
    simp only [hinv_1, hLlen]
    sep_step
    · have hY0 : Nat.ofDigits (2 ^ b) ys ≠ 0 := by simpa using hcond_1
      sep_step
      · obtain ⟨e₁, e₂⟩ := divStep_sub hY0 hd2 hYM h_sub_val h_sub_le (by rw [← hc_1]; exact hcond_2)
        obtain ⟨hqb, hql, hqv⟩ := quot_set_bit (by wr_omega) hinv_5 (by wr_omega) hinv_6
        have hqw : qs[t / b] + 2 ^ (t % b) < 2 ^ w := by wr_omega
        have hsw : 2 ^ (t % b) < 2 ^ w := by wr_omega
        have hsw' : 1 <<< (t % b) < 2 ^ w := by rw [Nat.one_shiftLeft]; wr_omega
        have hTv : Nat.ofDigits (2 ^ b) T = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
          rw [hH']; exact e₁
        have hqv' : Nat.ofDigits (2 ^ b) (qs.set (t / b) (qs[t / b] + 2 ^ (t % b))) =
            Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
          rw [hqv, hH', e₂]; ring
        rw [← Nat.one_shiftLeft (t % b)] at hql hqv'
        sep_step
        simp only [hlenT]
        sep_run
      · obtain ⟨k₁, k₂⟩ := divStep_keep hYM hHM h_sub_val hTM (Or.inr (by rw [← hc_1]; wr_omega))
        have hLv : Nat.ofDigits (2 ^ b) L = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
          rw [h_shl_val, hinv_3, hinv_1, hH']; exact k₁
        have hqv : Nat.ofDigits (2 ^ b) qs =
            Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
          rw [hinv_6, hH', k₂]; ring
        sep_run
    · have hY : Nat.ofDigits (2 ^ b) ys = 0 := by
        by_contra hne; simp [hne] at hcond_1
      obtain ⟨k₁, k₂⟩ := divStep_keep hYM hHM h_sub_val hTM (Or.inl hY)
      have hLv : Nat.ofDigits (2 ^ b) L = Nat.ofDigits (2 ^ b) xs / 2 ^ t % Nat.ofDigits (2 ^ b) ys := by
        rw [h_shl_val, hinv_3, hinv_1, hH']; exact k₁
      have hqv : Nat.ofDigits (2 ^ b) qs =
          Nat.ofDigits (2 ^ b) xs / 2 ^ t / Nat.ofDigits (2 ^ b) ys * 2 ^ t := by
        rw [hinv_6, hH', k₂]; ring
      sep_run
  · simp only [pow_zero, Nat.div_one, Nat.mul_one] at hinv_3 hinv_6
    have hq : qs = toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys) := by
      rw [← toLimbs_ofDigits hinv_5, hinv_6, hinv_4]
    have hr : rs = toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys) := by
      rw [← toLimbs_ofDigits hinv_2, hinv_3, hinv_1]
    subst hq hr
    have hqL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs / Nat.ofDigits (2 ^ b) ys)
    have hrL := limbs_toLimbs b xs.length (Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ys)
    sep_run
  · simp only [limbsDivModCost, h]; push_cast; ring_nf; wr_omega
  · rw [hrv, hX0]; simp
  · rw [hrv, hX0]; simp

theorem limbsDivMod_meetsPrivO {w : ℕ} {p : Program} {f isz shl sub cp : ℕ}
    (hp : p.procs[f]? = some (limbsDivMod isz shl sub cp))
    (hz : MeetsPrivO w p isz (limbsIsZeroSpec w) fun x _ => x.2.length + 1)
    (hh : MeetsPrivO w p shl (limbsShl1Spec w) fun x _ => x.2.1.length + 1)
    (hs : MeetsPrivO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1)
    (hc : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (limbsDivModSpec w)
      fun x _ => x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1 := by
  obtain ⟨Kz, hKz⟩ := hz
  obtain ⟨Kh, hKh⟩ := hh
  obtain ⟨Ks, hKs⟩ := hs
  obtain ⟨Kc, hKc⟩ := hc
  refine MeetsPrivO.of_meetsPriv (limbsDivMod_meetsPriv hp hKz hKh hKs hKc)
    ⟨Kz + Kh + Ks + Kc + 120, fun xa => ?_⟩
  unfold limbsDivModCost
  dsimp only
  generalize xa.1.2.1.length = k
  generalize xa.1.1 = b
  have hA : b * k ≤ b * k * (k + 1) := Nat.le_mul_of_pos_right _ (by wr_omega)
  rw [show b * k * ((Kh + Ks + Kc) * (k + 1) + 80) = (Kh + Ks + Kc) * (b * k * (k + 1)) + 80 * (b * k)
    by ring]
  generalize b * k * (k + 1) = A at *
  generalize b * k = B at *
  wr_nlinarith

end Vizing.Dict
