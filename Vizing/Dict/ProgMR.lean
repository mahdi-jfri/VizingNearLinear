module

public import WordRAM.Std.LimbsShift
public import Vizing.Dict.ProgPrime
public import Vizing.Dict.ProgUtil
import Mathlib.Tactic

/-!
# WordRAM Miller–Rabin witness test (`ProgMR`)

Non-recursive WordRAM procedures implementing the Miller–Rabin strong pseudoprime test:
1. `limbsDecompMR`: given odd `n ≥ 3`, computes `n - 1`, `mrD n`, and returns `mrS n` in `O(b * M)`
   steps.
2. `mrWitnessCore`: given `1 ≤ a < n`, computes `a^(mrD n) % n` and tests `mrPass n a` via
   `modPowBarrett` and `mrS n - 1` squarings in `O((b * M + 1) * (M^2 + 1))` steps.
3. `mrWitnessTest`: returns `1` iff `a = 0 ∨ n ≤ a ∨ mrPass n a` (matching `card_mrNonWitness_range_le`
   in `Vizing.Dict.PrimeMath`), in `O((b * M + 1) * (M^2 + 1))` steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### Helper lemmas connecting `Nat` modular arithmetic and `mrPass` -/

private lemma zmod_natCast_pow_eq_one_iff {n a e : ℕ} (hn : 2 ≤ n) :
    (a : ZMod n) ^ e = 1 ↔ a ^ e % n = 1 := by
  have : NeZero n := ⟨by omega⟩
  rw [← Nat.cast_pow, ← ZMod.natCast_mod (a ^ e) n]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one'' (by omega)] at hval
    exact hval
  · intro h; rw [h]; simp

private lemma zmod_natCast_pow_eq_neg_one_iff {n a e : ℕ} (hn : 2 ≤ n) :
    (a : ZMod n) ^ e = -1 ↔ a ^ e % n = n - 1 := by
  have : NeZero n := ⟨by omega⟩
  have hneg : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    have hsum : ((n - 1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega), ZMod.natCast_self]
    rw [Nat.cast_one] at hsum
    exact (eq_neg_of_add_eq_zero_left hsum).symm
  rw [hneg, ← Nat.cast_pow, ← ZMod.natCast_mod (a ^ e) n]
  constructor
  · intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)),
      ZMod.val_natCast_of_lt (by omega : n - 1 < n)] at hval
    exact hval
  · intro h; rw [h]

private lemma odd_ofDigits_head_pos {b : ℕ} {ps : List ℕ} (hb : 1 ≤ b) (hM : 1 ≤ ps.length)
    (hodd : Odd (Nat.ofDigits (2 ^ b) ps)) :
    1 ≤ ps[0]'(by omega) ∧
      Nat.ofDigits (2 ^ b) (ps.set 0 (ps[0]'(by omega) - 1)) = Nat.ofDigits (2 ^ b) ps - 1 := by
  cases ps with
  | nil => simp at hM
  | cons p0 rest =>
    simp only [Nat.ofDigits_cons, List.getElem_cons_zero, List.set_cons_zero] at hodd ⊢
    obtain ⟨c, hc⟩ := dvd_pow_self 2 (show b ≠ 0 by omega)
    obtain ⟨k, hk⟩ := hodd
    have hp0 : 1 ≤ p0 := by
      by_contra h0
      have hp0z : p0 = 0 := by omega
      rw [hp0z, zero_add, hc] at hk
      have hev : 2 * (c * Nat.ofDigits (2 * c) rest) = 2 * k + 1 := by
        calc 2 * (c * Nat.ofDigits (2 * c) rest) = 2 * c * Nat.ofDigits (2 * c) rest := by ring
          _ = 2 * k + 1 := hk
      omega
    exact ⟨hp0, by omega⟩

private lemma mr_bit_of_limb {b : ℕ} {es : List ℕ} (hb : 0 < b) (hes : Limbs b es)
    {t : ℕ} (ht : t / b < es.length) :
    (es[t / b] >>> (t % b)) % 2 = (Nat.ofDigits (2 ^ b) es / 2 ^ t) % 2 := by
  have h1 : t = b * (t / b) + t % b := (Nat.div_add_mod t b).symm
  have h2 : Nat.ofDigits (2 ^ b) es / 2 ^ t =
      Nat.ofDigits (2 ^ b) (es.drop (t / b)) / 2 ^ (t % b) := by
    conv_lhs => rw [h1, pow_add, pow_mul, ← Nat.div_div_eq_div_mul, ← ofDigits_drop_eq_div hes (t / b)]
  rw [h2, List.drop_eq_getElem_cons ht, Nat.ofDigits_cons]
  have hlt : t % b < b := Nat.mod_lt t hb
  have hdvd : 2 ^ (t % b + 1) ∣ 2 ^ b := Nat.pow_dvd_pow 2 (by omega)
  obtain ⟨c, hc⟩ := hdvd
  have hpow : 2 ^ b = 2 ^ (t % b) * (2 * c) := by rw [hc, pow_succ]; ring
  set R := Nat.ofDigits (2 ^ b) (es.drop (t / b + 1))
  rw [hpow, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.shiftRight_eq_div_pow, show 2 * c * R = 2 * (c * R) by ring,
    Nat.add_mul_mod_self_left]

private lemma mrS_lt_mul {n b M : ℕ} (hn3 : 3 ≤ n) (hlt : n < (2 ^ b) ^ M) :
    mrS n < b * M := by
  have h1 : 2 ^ mrS n ≤ n - 1 := by
    have hmul := mrS_mul_mrD n
    have hd_pos : 1 ≤ mrD n := by
      have := mrD_odd (by omega : 2 ≤ n)
      obtain ⟨k, hk⟩ := this; omega
    nlinarith
  have h2 : 2 ^ mrS n < 2 ^ (b * M) := by
    rw [pow_mul]; omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2

private lemma mrS_bit_eq_zero {n j : ℕ} (hj : j < mrS n) :
    ((n - 1) / 2 ^ j) % 2 = 0 := by
  have hmul := mrS_mul_mrD n
  obtain ⟨k, hk⟩ : ∃ k, mrS n = j + 1 + k := ⟨mrS n - j - 1, by omega⟩
  have hdiv : (n - 1) / 2 ^ j = 2 * (2 ^ k * mrD n) := by
    rw [← hmul, hk, pow_add, pow_add, pow_one]
    have hre : 2 ^ j * 2 * 2 ^ k * mrD n = 2 ^ j * (2 * (2 ^ k * mrD n)) := by ring
    rw [hre, Nat.mul_div_cancel_left _ (Nat.two_pow_pos j)]
  rw [hdiv]; omega

private lemma mrS_bit_eq_one {n : ℕ} (hn : 2 ≤ n) :
    ((n - 1) / 2 ^ mrS n) % 2 = 1 := by
  change mrD n % 2 = 1
  exact Nat.odd_iff.mp (mrD_odd hn)

/-! ### 1. `limbsDecompMR`: compute `n - 1`, `mrD n`, and `mrS n` -/

/-- Given odd `n ≥ 3` (`M` limbs at `pp`), write `n - 1` into `pnm1`, write `mrD n` into `pd`,
and return `mrS n`. Runs in `O(b * M)` steps. -/
wram_def limbsDecompMR (cp shr : ℕ) (pp, pnm1, pd, M, b) {
  u := cp(pp, pnm1, M)
  mem[pnm1] := mem[pnm1] - 1
  s := 0
  bit := mem[pnm1] % 2
  while bit == 0 {
    s := s + 1
    bit := (mem[pnm1 + s / b] >>> (s % b)) % 2
  }
  u := shr(pnm1, pd, M, s, b)
  return s
}

def limbsDecompMRSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, ps, nm1s, ds) args =>
    ⨆ (pp : ℕ) (pnm1 : ℕ) (pd : ℕ),
      ⌜args = [pp, pnm1, pd, ps.length, b] ∧
        1 ≤ ps.length ∧ nm1s.length = ps.length ∧ ds.length = ps.length ∧
        Limbs b ps ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * ps.length < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) ps ∧ Odd (Nat.ofDigits (2 ^ b) ps)⌝ *
      Assn.list pp ps * Assn.list pnm1 nm1s * Assn.list pd ds
  post := fun (b, ps, _, _) args v =>
    ⨆ (pp : ℕ) (pnm1 : ℕ) (pd : ℕ) (nm1s' : List ℕ) (ds' : List ℕ),
      ⌜args = [pp, pnm1, pd, ps.length, b] ∧ v = mrS (Nat.ofDigits (2 ^ b) ps) ∧
        nm1s'.length = ps.length ∧ ds'.length = ps.length ∧
        Limbs b nm1s' ∧ Limbs b ds' ∧
        Nat.ofDigits (2 ^ b) nm1s' = Nat.ofDigits (2 ^ b) ps - 1 ∧
        Nat.ofDigits (2 ^ b) ds' = mrD (Nat.ofDigits (2 ^ b) ps)⌝ *
      Assn.list pp ps * Assn.list pnm1 nm1s' * Assn.list pd ds'

private theorem limbsDecompMR_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f cp shr Kcp Kshr : ℕ}
    (hp : p.procs[f]? = some (limbsDecompMR cp shr))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hshr : OMeets (Oracle.priv isPriv) w p shr
      (((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((limbsDecompMRSpec w).withCost fun x _ =>
        (Kcp + Kshr + 60) * (x.1 * x.2.1.length + x.2.1.length + 1)).toOSpec Unit) := by
  sep_enter ⟨b, ps, nm1s, ds⟩
  set M := ps.length
  set N := Nat.ofDigits (2 ^ b) ps
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2w : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hN_lt : N < (2 ^ b) ^ M := by rw [← pow_mul]; exact ofDigits_lt_pow h_3
  have hmrS_lt : mrS N < b * M := mrS_lt_mul h_7 hN_lt
  obtain ⟨hp0_pos, hnm1_val⟩ := odd_ofDigits_head_pos h_4 h h_8
  set nm1 := ps.set 0 (ps[0] - 1)
  have hnm1_len : nm1.length = M := by simp [nm1, M]
  have hnm1_lim : Limbs b nm1 := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hj0 : j = 0
    · subst hj0; rw [List.getElem_set_self]
      have := h_3 ps[0] (List.getElem_mem (by omega)); omega
    · rw [List.getElem_set_ne (Ne.symm hj0)]
      exact h_3 _ (List.getElem_mem (by simp [nm1] at hj; omega))
  sep_step -- cp(pp, pnm1, M)
  sep_step -- mem[pnm1] := mem[pnm1] - 1
  sep_step -- s := 0
  sep_step -- bit := mem[pnm1] % 2
  have hbit0 : nm1[0]'(by omega) % 2 = ((N - 1) / 2 ^ 0) % 2 := by
    have h0 := mr_bit_of_limb (by omega : 0 < b) hnm1_lim (t := 0) (by simp [hnm1_len]; omega)
    simp only [Nat.zero_div, Nat.zero_mod, Nat.shiftRight_zero, pow_zero, Nat.div_one] at h0
    rw [h0, hnm1_val]; simp [N]
  sep_while (fun q : ℕ × ℕ =>
    (⟨[pp, pnm1, pd, M, b, 0, q.1, q.2], (),
      q.1 ≤ mrS N ∧ q.2 = ((N - 1) / 2 ^ q.1) % 2,
      Kshr * (M + 1) + 40 * (mrS N - q.1) + 40,
      [Assn.list pp ps, Assn.list pnm1 nm1, Assn.list pd ds]⟩ : OSInv Unit))
    (fun q => mrS N - q.1) from (0, ((N - 1) / 2 ^ 0) % 2) with ⟨sv, bitv⟩
  · have hsv_lt : sv < mrS N := by
      by_contra hge
      have heq : sv = mrS N := by omega
      rw [heq, mrS_bit_eq_one (by omega : 2 ≤ N)] at hinv_1
      omega
    have hsv1_lt : sv + 1 < b * M := by omega
    have htb : (sv + 1) / b < nm1.length := by
      rw [hnm1_len]; exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; omega)
    have hbit_next : (nm1[(sv + 1) / b] >>> ((sv + 1) % b)) % 2 =
        ((N - 1) / 2 ^ (sv + 1)) % 2 := by
      rw [mr_bit_of_limb (by omega) hnm1_lim htb, hnm1_val]
    sep_run
  · have hsv_eq : sv = mrS N := by
      by_contra hne
      have hlt : sv < mrS N := by omega
      rw [mrS_bit_eq_zero hlt] at hinv_1
      omega
    subst hsv_eq
    sep_step -- shr(pnm1, pd, M, s, b)
    have hshr_val :
        Nat.ofDigits (2 ^ b) (toLimbs b nm1.length (Nat.ofDigits (2 ^ b) nm1 >>> mrS N)) =
        Nat.ofDigits (2 ^ b) nm1 >>> mrS N := by assumption
    sep_run
    · rw [hnm1_len]; push_cast; omega
    · unfold mrD
      rw [hshr_val, Nat.shiftRight_eq_div_pow, hnm1_val]
  · have hM_eq : ps.length = M := rfl
    have hmrS_le : mrS N ≤ b * M := le_of_lt hmrS_lt
    clear * - h hmrS_le h_4
    push_cast; nlinarith

theorem limbsDecompMR_meetsPriv {w : ℕ} {p : Program} {f cp shr Kcp Kshr : ℕ}
    (hp : p.procs[f]? = some (limbsDecompMR cp shr))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hshr : MeetsPriv w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    MeetsPriv w p f ((limbsDecompMRSpec w).withCost fun x _ =>
      (Kcp + Kshr + 60) * (x.1 * x.2.1.length + x.2.1.length + 1)) :=
  fun isPriv => limbsDecompMR_omeets isPriv hp (hcp isPriv) (hshr isPriv)

theorem limbsDecompMR_meets {w : ℕ} {p : Program} {f cp shr Kcp Kshr : ℕ}
    (hp : p.procs[f]? = some (limbsDecompMR cp shr))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hshr : Meets w p shr ((limbsShrSpec w).withCost fun x _ => Kshr * (x.2.1.length + 1))) :
    Meets w p f ((limbsDecompMRSpec w).withCost fun x _ =>
      (Kcp + Kshr + 60) * (x.1 * x.2.1.length + x.2.1.length + 1)) :=
  meets_iff_omeets_none.mpr <|
    limbsDecompMR_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcp)
      (meets_iff_omeets_none.mp hshr)

theorem limbsDecompMR_meetsPrivO {w : ℕ} {p : Program} {f cp shr : ℕ}
    (hp : p.procs[f]? = some (limbsDecompMR cp shr))
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hshr : MeetsPrivO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsPrivO w p f (limbsDecompMRSpec w) fun x _ =>
      x.1 * x.2.1.length + x.2.1.length + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsPrivO.of_meetsPriv (limbsDecompMR_meetsPriv hp hKcp hKshr) ⟨Kcp + Kshr + 60, fun _ => le_rfl⟩

theorem limbsDecompMR_meetsO {w : ℕ} {p : Program} {f cp shr : ℕ}
    (hp : p.procs[f]? = some (limbsDecompMR cp shr))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hshr : MeetsO w p shr (limbsShrSpec w) fun x _ => x.2.1.length + 1) :
    MeetsO w p f (limbsDecompMRSpec w) fun x _ =>
      x.1 * x.2.1.length + x.2.1.length + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kshr, hKshr⟩ := hshr
  exact MeetsO.of_meets (limbsDecompMR_meets hp hKcp hKshr) ⟨Kcp + Kshr + 60, fun _ => le_rfl⟩

/-! ### 2. `mrWitnessCore`: Miller–Rabin check for `1 ≤ a < n` -/

/-- Run a single Miller–Rabin test for witness `1 ≤ a < n` (`a` at `pa`, odd `n ≥ 3` at `pp`,
`μ` at `pmu`, `n - 1` at `pnm1`, `mrD n` at `pd`, `s = mrS n`, `12 * M + 4` scratch words at `ptmp`).
Returns `1` iff `mrPass n a`, else `0`. -/
wram_def mrWitnessCore (cp eq is1 mpw mmul : ℕ) (pa, pp, pmu, pnm1, pd, ptmp, s, M, b) {
  u := mpw(pa, pd, pp, pmu, ptmp, ptmp + 2 * M, M, b)
  r1 := is1(ptmp, M)
  if r1 {
    return 1
  }
  r2 := eq(ptmp, pnm1, M)
  if r2 {
    return 1
  }
  ok := 0
  r := 1
  while r < s {
    u := cp(ptmp, ptmp + M, M)
    u := mmul(ptmp, ptmp + M, pp, pmu, ptmp + 2 * M, ptmp + 3 * M, M, b)
    u := cp(ptmp + 2 * M, ptmp, M)
    e := eq(ptmp, pnm1, M)
    if e {
      ok := 1
    }
    r := r + 1
  }
  return ok
}

def mrWitnessCoreSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, as, ps, mus, nm1s, ds, tmps) args =>
    ⨆ (pa : ℕ) (pp : ℕ) (pmu : ℕ) (pnm1 : ℕ) (pd : ℕ) (ptmp : ℕ),
      ⌜args = [pa, pp, pmu, pnm1, pd, ptmp, mrS (Nat.ofDigits (2 ^ b) ps), ps.length, b] ∧
        1 ≤ ps.length ∧ as.length = ps.length ∧ mus.length = ps.length + 1 ∧
        nm1s.length = ps.length ∧ ds.length = ps.length ∧ tmps.length = 12 * ps.length + 4 ∧
        Limbs b as ∧ Limbs b ps ∧ Limbs b mus ∧ Limbs b nm1s ∧ Limbs b ds ∧
        1 ≤ b ∧ 2 * b ≤ w ∧ b * ps.length < 2 ^ w ∧
        3 ≤ Nat.ofDigits (2 ^ b) ps ∧ Odd (Nat.ofDigits (2 ^ b) ps) ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) nm1s = Nat.ofDigits (2 ^ b) ps - 1 ∧
        Nat.ofDigits (2 ^ b) ds = mrD (Nat.ofDigits (2 ^ b) ps)⌝ *
      Assn.list pa as * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pnm1 nm1s * Assn.list pd ds * Assn.list ptmp tmps
  post := fun (b, as, ps, mus, nm1s, ds, _) args v =>
    ⨆ (pa : ℕ) (pp : ℕ) (pmu : ℕ) (pnm1 : ℕ) (pd : ℕ) (ptmp : ℕ) (tmps' : List ℕ),
      ⌜args = [pa, pp, pmu, pnm1, pd, ptmp, mrS (Nat.ofDigits (2 ^ b) ps), ps.length, b] ∧
        tmps'.length = 12 * ps.length + 4 ∧
        v = (if mrPass (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) as) then 1 else 0)⌝ *
      Assn.list pa as * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pnm1 nm1s * Assn.list pd ds * Assn.list ptmp tmps'

private lemma mr_sq_pow_eq (a d n r : ℕ) :
    (a ^ (2 ^ r * d) % n) * (a ^ (2 ^ r * d) % n) % n = a ^ (2 ^ (r + 1) * d) % n := by
  rw [← Nat.mul_mod, ← pow_add, show 2 ^ r * d + 2 ^ r * d = 2 ^ (r + 1) * d by
    rw [pow_succ]; ring]

private lemma mrWitnessCore_cost (Kcp Keq Kis1 Kmpw Kmm M b s : ℕ) (hM : 1 ≤ M) (hs : s ≤ b * M) :
    (0 : ℤ) ≤
      (((4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160) * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) -
      ((Kmpw * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) -
      ((Kis1 * (M + 1) : ℕ) : ℤ) -
      ((Keq * (M + 1) : ℕ) : ℤ) -
      ((s : ℤ) * (2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) +
        (Keq : ℤ) * ((M : ℤ) + 1) + 100) + 60) := by
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  set A : ℕ := M ^ 2 + 1
  set T : ℕ := b * M
  set TA : ℕ := T * A
  have hA : 2 ≤ A := by simp only [A]; nlinarith
  have hM1 : M + 1 ≤ A := by simp only [A]; omega
  have hEqA : (M : ℤ) ^ 2 + 1 = (A : ℤ) := by simp [A]
  have hs_le : (s : ℤ) ≤ (T : ℤ) := by exact_mod_cast hs
  have hT_le_TA : (T : ℤ) ≤ (TA : ℤ) := by
    have : T * 1 ≤ T * A := Nat.mul_le_mul_left T (by omega)
    simp only [mul_one] at this; exact_mod_cast this
  have h1 : (Kis1 : ℤ) * ((M : ℤ) + 1) ≤ (Kis1 : ℤ) * (A : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (Nat.cast_nonneg _)
  have h2 : (Keq : ℤ) * ((M : ℤ) + 1) ≤ (Keq : ℤ) * (A : ℤ) :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hM1) (Nat.cast_nonneg _)
  have hloop_step :
      2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * (A : ℤ) + (Keq : ℤ) * ((M : ℤ) + 1) + 100 ≤
        (2 * (Kcp : ℤ) + (Kmm : ℤ) + (Keq : ℤ) + 100) * (A : ℤ) := by
    have hM1' : (M : ℤ) + 1 ≤ (A : ℤ) := by exact_mod_cast hM1
    nlinarith
  have hloop :
      (s : ℤ) * (2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * (A : ℤ) +
        (Keq : ℤ) * ((M : ℤ) + 1) + 100) ≤
      (2 * (Kcp : ℤ) + (Kmm : ℤ) + (Keq : ℤ) + 100) * (TA : ℤ) := by
    have hstep1 := mul_le_mul_of_nonneg_left hloop_step (Nat.cast_nonneg s)
    have hstep2 := mul_le_mul_of_nonneg_right hs_le
      (show (0 : ℤ) ≤ (2 * (Kcp : ℤ) + (Kmm : ℤ) + (Keq : ℤ) + 100) * (A : ℤ) by positivity)
    have hTA : (T : ℤ) * ((2 * (Kcp : ℤ) + (Kmm : ℤ) + (Keq : ℤ) + 100) * (A : ℤ)) =
        (2 * (Kcp : ℤ) + (Kmm : ℤ) + (Keq : ℤ) + 100) * (TA : ℤ) := by
      simp only [TA, Nat.cast_mul]; ring
    linarith
  have hLHS : ((4 * (Kcp : ℤ) + 3 * (Keq : ℤ) + (Kis1 : ℤ) + (Kmpw : ℤ) + 2 * (Kmm : ℤ) + 160) *
      (((T : ℤ) + 1) * (A : ℤ))) =
      (4 * (Kcp : ℤ) + 3 * (Keq : ℤ) + (Kis1 : ℤ) + (Kmpw : ℤ) + 2 * (Kmm : ℤ) + 160) *
        ((TA : ℤ) + (A : ℤ)) := by
    simp only [TA, Nat.cast_mul]; ring
  have hMPW : (Kmpw : ℤ) * (((T : ℤ) + 1) * (A : ℤ)) = (Kmpw : ℤ) * ((TA : ℤ) + (A : ℤ)) := by
    simp only [TA, Nat.cast_mul]; ring
  push_cast
  rw [hEqA, hLHS, hMPW]
  nlinarith

private lemma mrWitnessCore_pass_one {N A d res : ℕ}
    (hN3 : 3 ≤ N) (hd : d = mrD N) (hres : res = A ^ d % N)
    (hr1 : (if res = 1 then 1 else 0) ≠ 0) :
    mrPass N A := by
  left
  rw [zmod_natCast_pow_eq_one_iff (by omega), ← hd, ← hres]
  by_contra hne
  simp [hne] at hr1

private lemma mrWitnessCore_not_one {N A d res : ℕ}
    (hN3 : 3 ≤ N) (hd : d = mrD N) (hres : res = A ^ d % N)
    (hr1 : (if res = 1 then 1 else 0) = 0) :
    (A : ZMod N) ^ mrD N ≠ 1 := by
  intro h1
  rw [zmod_natCast_pow_eq_one_iff (by omega), ← hd, ← hres] at h1
  simp [h1] at hr1

private lemma mrWitnessCore_pass_nm1 {N A nm1 d res : ℕ}
    (hN3 : 3 ≤ N) (hs_pos : 1 ≤ mrS N) (hnm1 : nm1 = N - 1)
    (hd : d = mrD N) (hres : res = A ^ d % N)
    (hr2 : (if res = nm1 then 1 else 0) ≠ 0) :
    mrPass N A := by
  right; refine ⟨0, hs_pos, ?_⟩
  rw [pow_zero, one_mul, zmod_natCast_pow_eq_neg_one_iff (by omega), ← hd, ← hnm1, ← hres]
  by_contra hne
  simp [hne] at hr2

private lemma mrWitnessCore_not_nm1 {N A nm1 d res : ℕ}
    (hN3 : 3 ≤ N) (hnm1 : nm1 = N - 1) (hd : d = mrD N) (hres : res = A ^ d % N)
    (hr2 : (if res = nm1 then 1 else 0) = 0) :
    (A : ZMod N) ^ (2 ^ 0 * mrD N) ≠ -1 := by
  intro hneg
  rw [pow_zero, one_mul, zmod_natCast_pow_eq_neg_one_iff (by omega), ← hd, ← hnm1, ← hres] at hneg
  simp [hneg] at hr2

private lemma mrWitnessCore_step_hit {N A rv x nm1 : ℕ} (hN3 : 3 ≤ N)
    (hnm1 : nm1 = N - 1) (hx : x = A ^ (2 ^ rv * mrD N) % N)
    (he : (if x = nm1 then 1 else 0) ≠ 0) :
    (A : ZMod N) ^ (2 ^ rv * mrD N) = -1 := by
  rw [zmod_natCast_pow_eq_neg_one_iff (by omega), ← hx, ← hnm1]
  by_contra hne; simp [hne] at he

private lemma mrWitnessCore_step_miss {N A rv x nm1 : ℕ} (hN3 : 3 ≤ N)
    (hnm1 : nm1 = N - 1) (hx : x = A ^ (2 ^ rv * mrD N) % N)
    (he : (if x = nm1 then 1 else 0) = 0) :
    (A : ZMod N) ^ (2 ^ rv * mrD N) ≠ -1 := by
  intro hneg
  rw [zmod_natCast_pow_eq_neg_one_iff (by omega), ← hx, ← hnm1] at hneg
  simp [hneg] at he

private lemma mrWitnessCore_hex_step_miss {N A rv : ℕ}
    (hmiss : (A : ZMod N) ^ (2 ^ rv * mrD N) ≠ -1) :
    (∃ j, 1 ≤ j ∧ j < rv + 1 ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1) ↔
    (∃ j, 1 ≤ j ∧ j < rv ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1) := by
  constructor
  · rintro ⟨j, hj1, hjlt, hj⟩
    by_cases hjr : j = rv
    · subst hjr; exact absurd hj hmiss
    · exact ⟨j, hj1, by omega, hj⟩
  · rintro ⟨j, hj1, hjlt, hj⟩; exact ⟨j, hj1, by omega, hj⟩

private lemma mrWitnessCore_pass_iff {N A : ℕ}
    (hnot1 : (A : ZMod N) ^ mrD N ≠ 1)
    (hnot0 : (A : ZMod N) ^ (2 ^ 0 * mrD N) ≠ -1) :
    mrPass N A ↔ ∃ j, 1 ≤ j ∧ j < mrS N ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1 := by
  unfold mrPass
  constructor
  · rintro (h1 | ⟨j, hjlt, hj⟩)
    · exact absurd h1 hnot1
    · by_cases hj0 : j = 0
      · subst hj0; exact absurd hj hnot0
      · exact ⟨j, by omega, hjlt, hj⟩
  · rintro ⟨j, _, hjlt, hj⟩; exact Or.inr ⟨j, hjlt, hj⟩

private lemma mr_list_split2 (p M : ℕ) (xs : List ℕ) (h : 2 * M ≤ xs.length) :
    Assn.list p xs =
      Assn.list p (xs.take M) *
      Assn.list (p + M) ((xs.drop M).take M) *
      Assn.list (p + M + M) ((xs.drop M).drop M) := by
  rw [dict_list_split p (xs := xs) (h := M) (by omega),
    dict_list_split (p + M) (xs := xs.drop M) (h := M) (by simp; omega)]
  ac_rfl

private lemma mr_list_join2 (p M : ℕ) (a b c : List ℕ) (ha : a.length = M) (hb : b.length = M) :
    Assn.list p a * Assn.list (p + M) b * Assn.list (p + M + M) c =
      Assn.list p (a ++ (b ++ c)) := by
  rw [mul_assoc, dict_list_join (p + M) hb, dict_list_join p ha]

private lemma mr_ts_split (ptmp M : ℕ) (xs : List ℕ) (h : 9 * M + 4 ≤ xs.length) :
    Assn.list (ptmp + M + M) xs =
      Assn.list (ptmp + 2 * M) (xs.take M) *
      Assn.list (ptmp + 3 * M) ((xs.drop M).take (8 * M + 4)) *
      Assn.list (ptmp + 3 * M + (8 * M + 4)) ((xs.drop M).drop (8 * M + 4)) := by
  have h2 : ptmp + M + M = ptmp + 2 * M := by omega
  have h3 : ptmp + 2 * M + M = ptmp + 3 * M := by omega
  rw [h2, dict_list_split (ptmp + 2 * M) (xs := xs) (h := M) (by omega), h3,
    dict_list_split (ptmp + 3 * M) (xs := xs.drop M) (h := 8 * M + 4) (by simp; omega)]
  ac_rfl

private lemma mr_ts_join (ptmp M : ℕ) (a b c : List ℕ) (ha : a.length = M) (hb : b.length = 8 * M + 4) :
    Assn.list (ptmp + 2 * M) a * Assn.list (ptmp + 3 * M) b * Assn.list (ptmp + 3 * M + (8 * M + 4)) c =
      Assn.list (ptmp + M + M) (a ++ (b ++ c)) := by
  have h2 : ptmp + M + M = ptmp + 2 * M := by omega
  have h3 : ptmp + 2 * M + M = ptmp + 3 * M := by omega
  rw [h2, mul_assoc, dict_list_join (ptmp + 3 * M) hb, ← h3, dict_list_join (ptmp + 2 * M) ha]

private lemma mrWitnessCore_step_cost (Kcp Kmm Keq M s rv : ℕ) (_hrv : rv < s) :
    ((s : ℤ) - ((rv + 1 : ℕ) : ℤ)) *
      (2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) +
        (Keq : ℤ) * ((M : ℤ) + 1) + 100) + 20 ≤
    ((s : ℤ) - (rv : ℤ)) *
      (2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) +
        (Keq : ℤ) * ((M : ℤ) + 1) + 100) + 20 -
      ((Kcp * (M + 1) : ℕ) : ℤ) - ((Kmm * (M ^ 2 + 1) : ℕ) : ℤ) -
      ((Kcp * (M + 1) : ℕ) : ℤ) - ((Keq * (M + 1) : ℕ) : ℤ) - 60 := by
  push_cast; ring_nf; linarith

private def mrWitnessCoreLoop (cp eq mmul : ℕ) : Stmt :=
  .seq (.loop (.bin .lt (.reg 13) (.reg 6))
    (.seq (.call 9 cp [.reg 5, .bin .add (.reg 5) (.reg 7), .reg 7])
      (.seq (.call 9 mmul [.reg 5, .bin .add (.reg 5) (.reg 7), .reg 1, .reg 2,
          .bin .add (.reg 5) (.bin .mul (.const 2) (.reg 7)),
          .bin .add (.reg 5) (.bin .mul (.const 3) (.reg 7)), .reg 7, .reg 8])
        (.seq (.call 9 cp [.bin .add (.reg 5) (.bin .mul (.const 2) (.reg 7)), .reg 5, .reg 7])
          (.seq (.call 14 eq [.reg 5, .reg 3, .reg 7])
            (.seq (.cond (.reg 14) (.assign 12 (.const 1)) .nop)
              (.assign 13 (.bin .add (.reg 13) (.const 1)))))))))
  (.ret (.reg 12))

private theorem mrWitnessCore_loop_ose (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {names : List String}
    {cp eq mmul Kcp Keq Kmm pa pp pmu pnm1 pd ptmp b r1 r2 : ℕ}
    {as ps mus nm1s ds res y0 tmps' : List ℕ} {c_in : ℤ}
    {Q : Outcome → Regs → Unit → Assn}
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (heq : OMeets (Oracle.priv isPriv) w p eq
      (((limbsEqSpec w).withCost fun x _ => Keq * (x.2.1.length + 1)).toOSpec Unit))
    (hmm : OMeets (Oracle.priv isPriv) w p mmul
      (((mulModBarrettSpec w).withCost fun x _ => Kmm * (x.2.2.2.1.length ^ 2 + 1)).toOSpec Unit))
    (hM1 : 1 ≤ ps.length)
    (hmus_len : mus.length = ps.length + 1)
    (hnm1_len : nm1s.length = ps.length)
    (hres_len : res.length = ps.length) (hres_lim : Limbs b res)
    (hy0_len : y0.length = ps.length) (htmps'_len : tmps'.length = 10 * ps.length + 4)
    (hps_lim : Limbs b ps) (hmus_lim : Limbs b mus) (hnm1_lim : Limbs b nm1s)
    (hb1 : 1 ≤ b) (h2bw : 2 * b ≤ w) (h1w : 1 < 2 ^ w)
    (hN3 : 3 ≤ Nat.ofDigits (2 ^ b) ps)
    (hP_lo : (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps)
    (hmu_val : Nat.ofDigits (2 ^ b) mus =
      (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps)
    (hnm1_val : Nat.ofDigits (2 ^ b) nm1s = Nat.ofDigits (2 ^ b) ps - 1)
    (hs_pos : 1 ≤ mrS (Nat.ofDigits (2 ^ b) ps))
    (hres_val : Nat.ofDigits (2 ^ b) res =
      Nat.ofDigits (2 ^ b) as ^ (2 ^ 0 * mrD (Nat.ofDigits (2 ^ b) ps)) %
        Nat.ofDigits (2 ^ b) ps)
    (hnot1 : ((Nat.ofDigits (2 ^ b) as : ℕ) : ZMod (Nat.ofDigits (2 ^ b) ps)) ^
      mrD (Nat.ofDigits (2 ^ b) ps) ≠ 1)
    (hnot0 : ((Nat.ofDigits (2 ^ b) as : ℕ) : ZMod (Nat.ofDigits (2 ^ b) ps)) ^
      (2 ^ 0 * mrD (Nat.ofDigits (2 ^ b) ps)) ≠ -1)
    (htmps_w : ptmp + (12 * ps.length + 4) ≤ 2 ^ w)
    (hcin : ((mrS (Nat.ofDigits (2 ^ b) ps) : ℤ) - 1) *
      (2 * (Kcp : ℤ) * ((ps.length : ℤ) + 1) + (Kmm : ℤ) * ((ps.length : ℤ) ^ 2 + 1) +
        (Keq : ℤ) * ((ps.length : ℤ) + 1) + 100) + 21 ≤ c_in)
    (hpost : ∀ (okv ev : ℕ) (tmpsOut : List ℕ) (c_out : ℤ),
      tmpsOut.length = 12 * ps.length + 4 →
      okv = (if mrPass (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) as) then 1 else 0) →
      0 ≤ c_out →
      Assn.credits c_out *
        (Assn.list pa as * (Assn.list pp ps *
          (Assn.list pmu mus * (Assn.list pnm1 nm1s * (Assn.list pd ds * Assn.list ptmp tmpsOut))))) ≤
      Q (Outcome.returned okv) (argRegs [pa, pp, pmu, pnm1, pd, ptmp,
        mrS (Nat.ofDigits (2 ^ b) ps), ps.length, b, 0, r1, r2, okv,
        mrS (Nat.ofDigits (2 ^ b) ps), ev]) () * Assn.gc) :
    OSE (Oracle.priv isPriv) w p names
      [pa, pp, pmu, pnm1, pd, ptmp, mrS (Nat.ofDigits (2 ^ b) ps), ps.length, b,
        0, r1, r2, 0, 1, 0] () c_in
      [Assn.list (ptmp + ps.length) y0, Assn.list pa as, Assn.list pd ds, Assn.list pp ps,
        Assn.list pmu mus, Assn.list (ptmp + 2 * ps.length) tmps', Assn.list ptmp res,
        Assn.list pnm1 nm1s]
      (mrWitnessCoreLoop cp eq mmul) Q := by
  classical
  unfold mrWitnessCoreLoop
  set M := ps.length
  set N := Nat.ofDigits (2 ^ b) ps
  set A := Nat.ofDigits (2 ^ b) as
  set s := mrS N
  have h2M_eq : ptmp + 2 * M = ptmp + M + M := by omega
  rw [h2M_eq]
  sep_while (fun q : ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ =>
    (⟨[pa, pp, pmu, pnm1, pd, ptmp, s, M, b, 0, r1, r2, q.2.1, q.1, q.2.2.2.2.2], (),
      1 ≤ q.1 ∧ q.1 ≤ s ∧ q.2.2.1.length = M ∧ Limbs b q.2.2.1 ∧
        q.2.2.2.1.length = M ∧ q.2.2.2.2.1.length = 10 * M + 4 ∧
        Nat.ofDigits (2 ^ b) q.2.2.1 = A ^ (2 ^ (q.1 - 1) * mrD N) % N ∧
        q.2.1 = (if ∃ j, 1 ≤ j ∧ j < q.1 ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1 then 1 else 0),
      (s - q.1) * (2 * Kcp * (M + 1) + Kmm * (M ^ 2 + 1) + Keq * (M + 1) + 100) + 20,
      [Assn.list pa as, Assn.list pp ps, Assn.list pmu mus, Assn.list pnm1 nm1s, Assn.list pd ds,
        Assn.list ptmp q.2.2.1, Assn.list (ptmp + M) q.2.2.2.1,
        Assn.list (ptmp + M + M) q.2.2.2.2.1]⟩ : OSInv Unit))
    (fun q => s - q.1)
    from (1, 0, res, y0, tmps', 0)
    with ⟨rv, okv, xs_cur, ys_cur, ts_cur, ev⟩
  · have hrv_lt : rv < s := by omega
    sep_apply mr_ts_split ptmp M ts_cur (by omega)
    sep_step -- cp(ptmp, ptmp + M, M)
    sep_step -- mmul(ptmp, ptmp + M, pp, pmu, ptmp + 2 * M, ptmp + 3 * M, M, b)
    have hres1_len : res_1.length = M := by assumption
    have htmps1_len : tmps'_1.length = 8 * M + 4 := by assumption
    have hres1_val : Nat.ofDigits (2 ^ b) res_1 =
        (Nat.ofDigits (2 ^ b) xs_cur * Nat.ofDigits (2 ^ b) xs_cur) % Nat.ofDigits (2 ^ b) ps := by
      assumption
    sep_step -- cp(ptmp + 2 * M, ptmp, M)
    sep_step -- e := eq(ptmp, pnm1, M)
    have hsq_val : Nat.ofDigits (2 ^ b) res_1 = A ^ (2 ^ rv * mrD N) % N := by
      rw [hres1_val, hinv_6, mr_sq_pow_eq, show rv - 1 + 1 = rv by omega]
    sep_apply mr_ts_join ptmp M res_1 tmps'_1 ((ts_cur.drop M).drop (8 * M + 4))
      hres1_len htmps1_len
    sep_step -- if e
    · have hhit : (A : ZMod N) ^ (2 ^ rv * mrD N) = -1 :=
        mrWitnessCore_step_hit hN3 hnm1_val hsq_val (by omega)
      have hex : ∃ j, 1 ≤ j ∧ j < rv + 1 ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1 :=
        ⟨rv, hinv, by omega, hhit⟩
      sep_run
      · have hM_eq : ps.length = M := rfl
        rw [hinv_2, hres1_len, hM_eq]
        have hsc := mrWitnessCore_step_cost Kcp Kmm Keq M s rv hrv_lt
        clear * - hsc; linarith
      · exact hsq_val
      · exact (ite_eq_left_iff.mpr fun hn => absurd hex hn).symm
    · have hmiss : (A : ZMod N) ^ (2 ^ rv * mrD N) ≠ -1 :=
        mrWitnessCore_step_miss hN3 hnm1_val hsq_val (by omega)
      have hex_iff := mrWitnessCore_hex_step_miss hmiss
      sep_run
      · have hM_eq : ps.length = M := rfl
        rw [hinv_2, hres1_len, hM_eq]
        have hsc := mrWitnessCore_step_cost Kcp Kmm Keq M s rv hrv_lt
        clear * - hsc; linarith
      · exact hsq_val
      · rw [hinv_7]; exact ite_congr (propext hex_iff.symm) (fun _ => rfl) (fun _ => rfl)
  · have hrv_eq : rv = s := by omega
    subst hrv_eq
    have hpass_iff : mrPass N A ↔
        ∃ j, 1 ≤ j ∧ j < s ∧ (A : ZMod N) ^ (2 ^ j * mrD N) = -1 :=
      mrWitnessCore_pass_iff hnot1 hnot0
    have hok_eq : okv = (if mrPass N A then 1 else 0) := by
      rw [hinv_7]; exact ite_congr (propext hpass_iff.symm) (fun _ => rfl) (fun _ => rfl)
    sep_apply mr_list_join2 ptmp M xs_cur ys_cur ts_cur hinv_2 hinv_4
    sep_step -- return ok
    refine hpost okv ev (xs_cur ++ (ys_cur ++ ts_cur)) _
      (by simp [hinv_2, hinv_4, hinv_5]; omega) hok_eq ?_
    omega
  · clear * - hcin; push_cast at hcin ⊢; linarith

private theorem mrWitnessCore_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f cp eq is1 mpw mmul Kcp Keq Kis1 Kmpw Kmm : ℕ}
    (hp : p.procs[f]? = some (mrWitnessCore cp eq is1 mpw mmul))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (heq : OMeets (Oracle.priv isPriv) w p eq
      (((limbsEqSpec w).withCost fun x _ => Keq * (x.2.1.length + 1)).toOSpec Unit))
    (his1 : OMeets (Oracle.priv isPriv) w p is1
      (((limbsIsOneSpec w).withCost fun x _ => Kis1 * (x.2.length + 1)).toOSpec Unit))
    (hmpw : OMeets (Oracle.priv isPriv) w p mpw
      (((modPowBarrettSpec w).withCost fun x _ =>
        Kmpw * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))).toOSpec Unit))
    (hmm : OMeets (Oracle.priv isPriv) w p mmul
      (((mulModBarrettSpec w).withCost fun x _ =>
        Kmm * (x.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((mrWitnessCoreSpec w).withCost fun x _ =>
        (4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160) *
          ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))).toOSpec Unit) := by
  classical
  sep_enter ⟨b, as, ps, mus, nm1s, ds, tmps⟩
  set M := ps.length
  set N := Nat.ofDigits (2 ^ b) ps
  set A := Nat.ofDigits (2 ^ b) as
  set s := mrS N
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hN_lt : N < (2 ^ b) ^ M := by rw [← pow_mul]; exact ofDigits_lt_pow h_7
  have hs_pos : 1 ≤ s := mrS_pos_of_odd h_14 h_15
  have hs_lt : s < b * M := mrS_lt_mul h_14 hN_lt
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w :=
    hwords_6 (List.ne_nil_of_length_pos (by omega))
  have hcost := mrWitnessCore_cost Kcp Keq Kis1 Kmpw Kmm M b s h (le_of_lt hs_lt)
  sep_apply mr_list_split2 ptmp M tmps (by omega)
  have h2M_eq : ptmp + 2 * M = ptmp + M + M := by omega
  have hdrop2_len : ((tmps.drop M).drop M).length = 10 * M + 4 := by simp; omega
  sep_step -- mpw(pa, pd, pp, pmu, ptmp, ptmp + 2 * M, M, b)
  have hres_len : res.length = M := by assumption
  have hres_val : Nat.ofDigits (2 ^ b) res =
      Nat.ofDigits (2 ^ b) as ^ Nat.ofDigits (2 ^ b) ds % Nat.ofDigits (2 ^ b) ps := by assumption
  sep_step -- r1 := is1(ptmp, M)
  sep_step -- if r1
  · -- x_0 = 1 => mrPass N A holds!
    have hpass : mrPass N A := mrWitnessCore_pass_one h_14 h_19 hres_val (by omega)
    sep_apply mr_list_join2 ptmp M res ((tmps.drop M).take M) tmps' hres_len (by simp; omega)
    sep_run
    · have hM_eq : ps.length = M := rfl
      rw [hres_len, hM_eq]
      have hs_nn : (0 : ℤ) ≤ (s : ℤ) * (2 * (Kcp : ℤ) * ((M : ℤ) + 1) +
        (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) + (Keq : ℤ) * ((M : ℤ) + 1) + 100) := by positivity
      have hkeq_nn : (0 : ℤ) ≤ ((Keq * (M + 1) : ℕ) : ℤ) := Nat.cast_nonneg _
      clear * - hcost hs_nn hkeq_nn
      linarith
    · exact (ite_eq_left_iff.mpr fun hn => absurd hpass hn).symm
  · -- x_0 ≠ 1
    have hnot1 : (A : ZMod N) ^ mrD N ≠ 1 := mrWitnessCore_not_one h_14 h_19 hres_val (by omega)
    sep_step -- skip nop
    sep_step -- r2 := eq(ptmp, pnm1, M)
    sep_step -- if r2
    · -- x_0 = N - 1 => mrPass N A holds (with r = 0 < s)!
      have hpass : mrPass N A := mrWitnessCore_pass_nm1 h_14 hs_pos h_18 h_19 hres_val (by omega)
      sep_apply mr_list_join2 ptmp M res ((tmps.drop M).take M) tmps' hres_len (by simp; omega)
      sep_run
      · have hM_eq : ps.length = M := rfl
        rw [hres_len, hM_eq]
        have hs_nn : (0 : ℤ) ≤ (s : ℤ) * (2 * (Kcp : ℤ) * ((M : ℤ) + 1) +
          (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) + (Keq : ℤ) * ((M : ℤ) + 1) + 100) := by positivity
        clear * - hcost hs_nn
        linarith
      · exact (ite_eq_left_iff.mpr fun hn => absurd hpass hn).symm
    · -- x_0 ≠ N - 1
      have hnot0 : (A : ZMod N) ^ (2 ^ 0 * mrD N) ≠ -1 :=
        mrWitnessCore_not_nm1 h_14 h_18 h_19 hres_val (by omega)
      sep_step -- skip nop
      sep_step -- ok := 0
      sep_step -- r := 1
      cases ds_1
      have hcost_in : ((s : ℤ) - 1) *
          (2 * (Kcp : ℤ) * ((M : ℤ) + 1) + (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) +
            (Keq : ℤ) * ((M : ℤ) + 1) + 100) + 21 ≤
          (((4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160) *
              ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) -
            ((Kmpw * ((b * M + 1) * (M ^ 2 + 1)) : ℕ) : ℤ) -
            ((Kis1 * (M + 1) : ℕ) : ℤ) -
            ((Keq * (M + 1) : ℕ) : ℤ) - 37 := by
        set W : ℤ := 2 * (Kcp : ℤ) * ((M : ℤ) + 1) +
            (Kmm : ℤ) * ((M : ℤ) ^ 2 + 1) + (Keq : ℤ) * ((M : ℤ) + 1) + 100
        have hW_nn : 0 ≤ W := by simp only [W]; positivity
        have hsub_le : ((s : ℤ) - 1) * W ≤ (s : ℤ) * W := by linarith
        clear * - hcost hsub_le
        linarith
      refine mrWitnessCore_loop_ose isPriv hcp heq hmm h h_2 h_3 hres_len
        (by assumption) ?_ (by assumption) h_7 h_8 h_9 h_11 h_12 h1w h_14
        h_16 h_17 h_18 hs_pos (by simp [hres_val, h_19, N]) hnot1 hnot0 ?_ ?_ ?_
      · simp; omega
      · omega
      · rw [hres_len]; clear * - hcost_in; linarith
      · intro okv ev tmpsOut c_out htout hok_eq hc_nn
        refine le_trans (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc_nn) le_rfl) ?_
        rw [mul_comm]
        refine Assn.mul_le_mul_of_le ?_ le_rfl
        refine Assn.le_pure_mul rfl ?_
        refine Assn.le_iSup_of pa <| Assn.le_iSup_of pp <| Assn.le_iSup_of pmu <|
          Assn.le_iSup_of pnm1 <| Assn.le_iSup_of pd <| Assn.le_iSup_of ptmp <|
          Assn.le_iSup_of tmpsOut ?_
        simp only [mul_assoc]
        refine Assn.le_pure_mul ⟨rfl, htout, hok_eq⟩ le_rfl

theorem mrWitnessCore_meetsPriv {w : ℕ} {p : Program}
    {f cp eq is1 mpw mmul Kcp Keq Kis1 Kmpw Kmm : ℕ}
    (hp : p.procs[f]? = some (mrWitnessCore cp eq is1 mpw mmul))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (heq : MeetsPriv w p eq ((limbsEqSpec w).withCost fun x _ => Keq * (x.2.1.length + 1)))
    (his1 : MeetsPriv w p is1 ((limbsIsOneSpec w).withCost fun x _ => Kis1 * (x.2.length + 1)))
    (hmpw : MeetsPriv w p mpw ((modPowBarrettSpec w).withCost fun x _ =>
      Kmpw * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))
    (hmm : MeetsPriv w p mmul ((mulModBarrettSpec w).withCost fun x _ =>
      Kmm * (x.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((mrWitnessCoreSpec w).withCost fun x _ =>
      (4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160) *
        ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
  fun isPriv => mrWitnessCore_omeets isPriv hp (hcp isPriv) (heq isPriv) (his1 isPriv)
    (hmpw isPriv) (hmm isPriv)

theorem mrWitnessCore_meets {w : ℕ} {p : Program}
    {f cp eq is1 mpw mmul Kcp Keq Kis1 Kmpw Kmm : ℕ}
    (hp : p.procs[f]? = some (mrWitnessCore cp eq is1 mpw mmul))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (heq : Meets w p eq ((limbsEqSpec w).withCost fun x _ => Keq * (x.2.1.length + 1)))
    (his1 : Meets w p is1 ((limbsIsOneSpec w).withCost fun x _ => Kis1 * (x.2.length + 1)))
    (hmpw : Meets w p mpw ((modPowBarrettSpec w).withCost fun x _ =>
      Kmpw * ((x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))
    (hmm : Meets w p mmul ((mulModBarrettSpec w).withCost fun x _ =>
      Kmm * (x.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((mrWitnessCoreSpec w).withCost fun x _ =>
      (4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160) *
        ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
  meets_iff_omeets_none.mpr <|
    mrWitnessCore_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcp)
      (meets_iff_omeets_none.mp heq) (meets_iff_omeets_none.mp his1)
      (meets_iff_omeets_none.mp hmpw) (meets_iff_omeets_none.mp hmm)

theorem mrWitnessCore_meetsPrivO {w : ℕ} {p : Program} {f cp eq is1 mpw mmul : ℕ}
    (hp : p.procs[f]? = some (mrWitnessCore cp eq is1 mpw mmul))
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (heq : MeetsPrivO w p eq (limbsEqSpec w) fun x _ => x.2.1.length + 1)
    (his1 : MeetsPrivO w p is1 (limbsIsOneSpec w) fun x _ => x.2.length + 1)
    (hmpw : MeetsPrivO w p mpw (modPowBarrettSpec w) fun x _ =>
      (x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))
    (hmm : MeetsPrivO w p mmul (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (mrWitnessCoreSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Keq, hKeq⟩ := heq
  obtain ⟨Kis1, hKis1⟩ := his1
  obtain ⟨Kmpw, hKmpw⟩ := hmpw
  obtain ⟨Kmm, hKmm⟩ := hmm
  exact MeetsPrivO.of_meetsPriv (mrWitnessCore_meetsPriv hp hKcp hKeq hKis1 hKmpw hKmm)
    ⟨4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160, fun _ => le_rfl⟩

theorem mrWitnessCore_meetsO {w : ℕ} {p : Program} {f cp eq is1 mpw mmul : ℕ}
    (hp : p.procs[f]? = some (mrWitnessCore cp eq is1 mpw mmul))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (heq : MeetsO w p eq (limbsEqSpec w) fun x _ => x.2.1.length + 1)
    (his1 : MeetsO w p is1 (limbsIsOneSpec w) fun x _ => x.2.length + 1)
    (hmpw : MeetsO w p mpw (modPowBarrettSpec w) fun x _ =>
      (x.1 * x.2.2.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))
    (hmm : MeetsO w p mmul (mulModBarrettSpec w) fun x _ => x.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (mrWitnessCoreSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Keq, hKeq⟩ := heq
  obtain ⟨Kis1, hKis1⟩ := his1
  obtain ⟨Kmpw, hKmpw⟩ := hmpw
  obtain ⟨Kmm, hKmm⟩ := hmm
  exact MeetsO.of_meets (mrWitnessCore_meets hp hKcp hKeq hKis1 hKmpw hKmm)
    ⟨4 * Kcp + 3 * Keq + Kis1 + Kmpw + 2 * Kmm + 160, fun _ => le_rfl⟩

/-! ### 3. `mrWitnessTest`: full witness test matching `card_mrNonWitness_range_le` -/

/-- Return `1` iff `a = 0 ∨ n ≤ a ∨ mrPass n a` (i.e., `a` does NOT witness that `n` is composite),
else `0`. -/
wram_def mrWitnessTest (isz cmp core : ℕ) (pa, pp, pmu, pnm1, pd, ptmp, s, M, b) {
  z := isz(pa, M)
  if z {
    return 1
  }
  c := cmp(pa, pp, M)
  if c {
    return 1
  }
  r := core(pa, pp, pmu, pnm1, pd, ptmp, s, M, b)
  return r
}

def mrWitnessTestSpec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := (mrWitnessCoreSpec w).pre
  post := fun (b, as, ps, mus, nm1s, ds, _) args v =>
    ⨆ (pa : ℕ) (pp : ℕ) (pmu : ℕ) (pnm1 : ℕ) (pd : ℕ) (ptmp : ℕ) (tmps' : List ℕ),
      ⌜args = [pa, pp, pmu, pnm1, pd, ptmp, mrS (Nat.ofDigits (2 ^ b) ps), ps.length, b] ∧
        tmps'.length = 12 * ps.length + 4 ∧
        v = (if Nat.ofDigits (2 ^ b) as = 0 ∨
            Nat.ofDigits (2 ^ b) ps ≤ Nat.ofDigits (2 ^ b) as ∨
            mrPass (Nat.ofDigits (2 ^ b) ps) (Nat.ofDigits (2 ^ b) as)
          then 1 else 0)⌝ *
      Assn.list pa as * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pnm1 nm1s * Assn.list pd ds * Assn.list ptmp tmps'

private theorem mrWitnessTest_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f isz cmp core Kz Kc Kco : ℕ}
    (hp : p.procs[f]? = some (mrWitnessTest isz cmp core))
    (hisz : OMeets (Oracle.priv isPriv) w p isz
      (((limbsIsZeroSpec w).withCost fun x _ => Kz * (x.2.length + 1)).toOSpec Unit))
    (hcmp : OMeets (Oracle.priv isPriv) w p cmp
      ((limbsCmpSpec.withCost fun x _ => Kc * (x.2.1.length + 1)).toOSpec Unit))
    (hcore : OMeets (Oracle.priv isPriv) w p core
      (((mrWitnessCoreSpec w).withCost fun x _ =>
        Kco * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((mrWitnessTestSpec w).withCost fun x _ =>
        (Kz + Kc + Kco + 60) * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))).toOSpec Unit) := by
  classical
  sep_enter ⟨b, as, ps, mus, nm1s, ds, tmps⟩
  set M := ps.length
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hM1_le : M + 1 ≤ (b * M + 1) * (M ^ 2 + 1) := by
    have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
    have : 1 * (M ^ 2 + 1) ≤ (b * M + 1) * (M ^ 2 + 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  sep_step from (b, as) -- z := isz(pa, M)
  sep_step -- if z
  · -- a = 0
    have ha0 : Nat.ofDigits (2 ^ b) as = 0 := by
      by_contra hne; simp [hne] at hz; omega
    sep_run
    rw [h_1]
    set X : ℕ := (b * M + 1) * (M ^ 2 + 1)
    have h1 : (Kz : ℤ) * ((M : ℤ) + 1) ≤ (Kz : ℤ) * (X : ℤ) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le) (Nat.cast_nonneg _)
    have hpos : (2 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 2 ≤ X by omega)
    clear * - h1 hpos
    push_cast; nlinarith
  · -- a ≠ 0
    have ha_ne0 : Nat.ofDigits (2 ^ b) as ≠ 0 := by
      intro h0; simp [h0] at hz; omega
    sep_step -- skip nop
    sep_step from (b, as, ps) -- c := cmp(pa, pp, M)
    sep_step -- if c
    · -- cmpCode A N ≠ 0 => N ≤ A
      have hle : Nat.ofDigits (2 ^ b) ps ≤ Nat.ofDigits (2 ^ b) as := by
        rw [hc] at hcond_1
        unfold cmpCode at hcond_1
        split_ifs at hcond_1 <;> omega
      sep_run
      rw [h_1]
      set X : ℕ := (b * M + 1) * (M ^ 2 + 1)
      have h1 : (Kz : ℤ) * ((M : ℤ) + 1) ≤ (Kz : ℤ) * (X : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le) (Nat.cast_nonneg _)
      have h2 : (Kc : ℤ) * ((M : ℤ) + 1) ≤ (Kc : ℤ) * (X : ℤ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le) (Nat.cast_nonneg _)
      have hpos : (2 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 2 ≤ X by omega)
      clear * - h1 h2 hpos
      push_cast; nlinarith
    · -- cmpCode A N = 0 => A < N
      have hlt : Nat.ofDigits (2 ^ b) as < Nat.ofDigits (2 ^ b) ps := by
        rw [hc] at hcond_1
        by_contra hge
        unfold cmpCode at hcond_1
        simp only [hge, ↓reduceIte] at hcond_1
        split_ifs at hcond_1
      sep_step -- skip nop
      sep_step -- r := core(...)
      sep_run
      · rw [h_1]
        have hM_eq : ps.length = M := rfl
        rw [hM_eq]
        set X : ℕ := (b * M + 1) * (M ^ 2 + 1)
        have h1 : (Kz : ℤ) * ((M : ℤ) + 1) ≤ (Kz : ℤ) * (X : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le) (Nat.cast_nonneg _)
        have h2 : (Kc : ℤ) * ((M : ℤ) + 1) ≤ (Kc : ℤ) * (X : ℤ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast hM1_le) (Nat.cast_nonneg _)
        have hpos : (2 : ℤ) ≤ (X : ℤ) := by exact_mod_cast (show 2 ≤ X by omega)
        clear * - h1 h2 hpos
        push_cast; nlinarith
      · have hnotle : ¬ (Nat.ofDigits (2 ^ b) ps ≤ Nat.ofDigits (2 ^ b) as) := by omega
        simp [hr, ha_ne0, hnotle]

theorem mrWitnessTest_meetsPriv {w : ℕ} {p : Program} {f isz cmp core Kz Kc Kco : ℕ}
    (hp : p.procs[f]? = some (mrWitnessTest isz cmp core))
    (hisz : MeetsPriv w p isz ((limbsIsZeroSpec w).withCost fun x _ => Kz * (x.2.length + 1)))
    (hcmp : MeetsPriv w p cmp (limbsCmpSpec.withCost fun x _ => Kc * (x.2.1.length + 1)))
    (hcore : MeetsPriv w p core ((mrWitnessCoreSpec w).withCost fun x _ =>
      Kco * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)))) :
    MeetsPriv w p f ((mrWitnessTestSpec w).withCost fun x _ =>
      (Kz + Kc + Kco + 60) * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
  fun isPriv => mrWitnessTest_omeets isPriv hp (hisz isPriv) (hcmp isPriv) (hcore isPriv)

theorem mrWitnessTest_meets {w : ℕ} {p : Program} {f isz cmp core Kz Kc Kco : ℕ}
    (hp : p.procs[f]? = some (mrWitnessTest isz cmp core))
    (hisz : Meets w p isz ((limbsIsZeroSpec w).withCost fun x _ => Kz * (x.2.length + 1)))
    (hcmp : Meets w p cmp (limbsCmpSpec.withCost fun x _ => Kc * (x.2.1.length + 1)))
    (hcore : Meets w p core ((mrWitnessCoreSpec w).withCost fun x _ =>
      Kco * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)))) :
    Meets w p f ((mrWitnessTestSpec w).withCost fun x _ =>
      (Kz + Kc + Kco + 60) * ((x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1))) :=
  meets_iff_omeets_none.mpr <|
    mrWitnessTest_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hisz)
      (meets_iff_omeets_none.mp hcmp) (meets_iff_omeets_none.mp hcore)

theorem mrWitnessTest_meetsPrivO {w : ℕ} {p : Program} {f isz cmp core : ℕ}
    (hp : p.procs[f]? = some (mrWitnessTest isz cmp core))
    (hisz : MeetsPrivO w p isz (limbsIsZeroSpec w) fun x _ => x.2.length + 1)
    (hcmp : MeetsPrivO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hcore : MeetsPrivO w p core (mrWitnessCoreSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)) :
    MeetsPrivO w p f (mrWitnessTestSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kz, hKz⟩ := hisz
  obtain ⟨Kc, hKc⟩ := hcmp
  obtain ⟨Kco, hKco⟩ := hcore
  exact MeetsPrivO.of_meetsPriv (mrWitnessTest_meetsPriv hp hKz hKc hKco)
    ⟨Kz + Kc + Kco + 60, fun _ => le_rfl⟩

theorem mrWitnessTest_meetsO {w : ℕ} {p : Program} {f isz cmp core : ℕ}
    (hp : p.procs[f]? = some (mrWitnessTest isz cmp core))
    (hisz : MeetsO w p isz (limbsIsZeroSpec w) fun x _ => x.2.length + 1)
    (hcmp : MeetsO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hcore : MeetsO w p core (mrWitnessCoreSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1)) :
    MeetsO w p f (mrWitnessTestSpec w) fun x _ =>
      (x.1 * x.2.2.1.length + 1) * (x.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kz, hKz⟩ := hisz
  obtain ⟨Kc, hKc⟩ := hcmp
  obtain ⟨Kco, hKco⟩ := hcore
  exact MeetsO.of_meets (mrWitnessTest_meets hp hKz hKc hKco)
    ⟨Kz + Kc + Kco + 60, fun _ => le_rfl⟩

/-- Module packaging Miller–Rabin decomposition and witness test (callers before callees). -/
def dictMRMod : Module String :=
  ⟨[("mrWitnessTest", fun idx => mrWitnessTest (idx "limbsIsZero") (idx "limbsCmp")
      (idx "mrWitnessCore")),
    ("mrWitnessCore", fun idx => mrWitnessCore (idx "copy") (idx "limbsEq")
      (idx "limbsIsOne") (idx "modPowBarrett") (idx "mulModBarrett")),
    ("limbsDecompMR", fun idx => limbsDecompMR (idx "copy") (idx "limbsShr"))]⟩

end Vizing.Dict
