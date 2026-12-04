module

public import WordRAM.Std.LimbsMul
public import WordRAM.Std.LimbsShift
public import Vizing.Dict.HashMath
public import Vizing.Prob.OracleGlue
import Mathlib.Tactic

/-!
# WordRAM multi-precision arithmetic for hashing (`ProgArith`)

Deterministic multi-precision procedures used by the dynamic dictionary (Proposition 5.6):
1. `wordToLimbs (x, dst, n, b)`: unpacks word `x` into `n` base-`2^b` limbs `toLimbs b n x`.
2. `limbsToWord (src, n, b)`: packs `n` base-`2^b` limbs into a single word `Nat.ofDigits (2^b) xs`.
3. `limbsCondSub (pa, pb, ptmp, n, b)`: in-place conditional subtraction `if A ≥ B then A := A - B`.
4. `barrettReduce (px, pp, pmu, pdst, ptmp, M, b)`: exact `O(M^2)` Barrett modular reduction
   `X % p` (zero division), backed by `Vizing.Dict.barrett_eq_mod`.

All procedures are non-recursive and packaged in `dictArithMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### List-splitting helpers for `sep_apply` -/

theorem dict_list_split (a : ℕ) {xs : List ℕ} {h : ℕ} (hh : h ≤ xs.length) :
    Assn.list a xs = Assn.list a (xs.take h) * Assn.list (a + h) (xs.drop h) := by
  conv_lhs => rw [← List.take_append_drop h xs]
  rw [Assn.list_append, List.length_take, Nat.min_eq_left hh]

theorem dict_list_join (a : ℕ) {xs ys : List ℕ} {h : ℕ} (hh : xs.length = h) :
    Assn.list a xs * Assn.list (a + h) ys = Assn.list a (xs ++ ys) := by
  rw [Assn.list_append, hh]

/-- Value of `xs.drop k` in base `2^b` is `Nat.ofDigits (2^b) xs / (2^b)^k` when `Limbs b xs`. -/
theorem ofDigits_drop_eq_div {b : ℕ} {xs : List ℕ} (hxs : Limbs b xs) (k : ℕ) :
    Nat.ofDigits (2 ^ b) (xs.drop k) = Nat.ofDigits (2 ^ b) xs / (2 ^ b) ^ k := by
  by_cases hk : k ≤ xs.length
  · conv_rhs => rw [← List.take_append_drop k xs]
    rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left hk]
    have hlt : Nat.ofDigits (2 ^ b) (xs.take k) < (2 ^ b) ^ k := by
      have h1 := ofDigits_lt_pow (b := b) (xs := xs.take k)
        (fun x hx => hxs x (List.mem_of_mem_take hx))
      rw [List.length_take, Nat.min_eq_left hk, pow_mul] at h1
      exact h1
    rw [Nat.add_mul_div_left _ _ (pow_pos (Nat.two_pow_pos b) k), Nat.div_eq_of_lt hlt, zero_add]
  · rw [List.drop_of_length_le (by omega), Nat.ofDigits_nil]
    have hlt : Nat.ofDigits (2 ^ b) xs < (2 ^ b) ^ k := by
      have h1 := ofDigits_lt_pow hxs
      rw [pow_mul] at h1
      exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (Nat.one_le_pow _ _ (by norm_num)) (by omega))
    exact (Nat.div_eq_of_lt hlt).symm

/-- If `Nat.ofDigits (2^b) xs < (2^b)^k` and `k ≤ xs.length`, then
`Nat.ofDigits (2^b) (xs.take k) = Nat.ofDigits (2^b) xs`. -/
theorem ofDigits_take_eq_of_lt {b k : ℕ} {xs : List ℕ} (hk : k ≤ xs.length)
    (hlt : Nat.ofDigits (2 ^ b) xs < (2 ^ b) ^ k) :
    Nat.ofDigits (2 ^ b) (xs.take k) = Nat.ofDigits (2 ^ b) xs := by
  have hsplit : Nat.ofDigits (2 ^ b) xs =
      Nat.ofDigits (2 ^ b) (xs.take k) + (2 ^ b) ^ k * Nat.ofDigits (2 ^ b) (xs.drop k) := by
    conv_lhs => rw [← List.take_append_drop k xs]
    rw [Nat.ofDigits_append, List.length_take, Nat.min_eq_left hk]
  have hdrop0 : Nat.ofDigits (2 ^ b) (xs.drop k) = 0 := by
    by_contra hne
    have h1 : 1 ≤ Nat.ofDigits (2 ^ b) (xs.drop k) := Nat.pos_of_ne_zero hne
    have h2 : (2 ^ b) ^ k ≤ (2 ^ b) ^ k * Nat.ofDigits (2 ^ b) (xs.drop k) :=
      Nat.le_mul_of_pos_right _ h1
    omega
  rw [hdrop0, mul_zero, add_zero] at hsplit
  exact hsplit.symm

theorem ofDigits_append_zeros (B : ℕ) (xs : List ℕ) (m : ℕ) :
    Nat.ofDigits B (xs ++ List.replicate m 0) = Nat.ofDigits B xs := by
  rw [Nat.ofDigits_append, ofDigits_eq_zero (fun x hx => (List.mem_replicate.mp hx).2),
    mul_zero, add_zero]

/-! ### 1. `wordToLimbs` and `limbsToWord` -/

/-- Unpack a word `x` into `n` limbs in base `2^b` (`toLimbs b n x`) at `mem[dst .. dst + n - 1]`. -/
wram_def wordToLimbs (x, dst, n, b) {
  mask := (1 <<< b) - 1
  i := 0
  cur := x
  while i < n {
    mem[dst + i] := cur &&& mask
    cur := cur >>> b
    i := i + 1
  }
  return 0
}

/-- Specification of `wordToLimbs`: overwrites `n` cells at `dst` with `toLimbs b n x`. -/
def wordToLimbsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (b, x, ys) args => ⨆ dst : ℕ,
    ⌜args = [x, dst, ys.length, b] ∧ 1 ≤ b ∧ b < w⌝ * Assn.list dst ys
  post := fun (b, x, ys) args v => ⨆ dst : ℕ,
    ⌜args = [x, dst, ys.length, b] ∧ v = 0 ∧ Limbs b (toLimbs b ys.length x) ∧
      (x < 2 ^ (b * ys.length) → Nat.ofDigits (2 ^ b) (toLimbs b ys.length x) = x)⌝ *
    Assn.list dst (toLimbs b ys.length x)

theorem wordToLimbs_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wordToLimbs) :
    MeetsPriv w p f ((wordToLimbsSpec w).withCost fun x _ => 30 * x.2.2.length + 30) := by
  intro isPriv
  sep_enter ⟨b, x, ys⟩
  have h2b_lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) h_1
  have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1_lt : 1 < 2 ^ w := lt_of_le_of_lt (by omega) h2b_lt
  sep_run
  sep_while (fun q : ℕ × ℕ × List ℕ =>
    (⟨[x, dst, ys.length, b, 2 ^ b - 1, q.1, q.2.1], (),
      q.1 ≤ ys.length ∧ q.2.1 = x / 2 ^ (b * q.1) ∧ q.2.2.length = ys.length ∧
        ∀ j < q.1, q.2.2.getD j 0 = x / 2 ^ (b * j) % 2 ^ b,
      28 * (ys.length - q.1) + 6,
      [Assn.list dst q.2.2]⟩ : OSInv Unit))
    (fun q => ys.length - q.1) from (0, x, ys) with ⟨i, cur, L⟩
  · sep_run
    · rw [Nat.shiftRight_eq_div_pow, hinv_1, Nat.div_div_eq_div_mul, ← pow_add,
        show b * i + b = b * (i + 1) by ring]
    · intro j hj
      by_cases hji : j = i
      · subst hji
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self,
          Nat.and_two_pow_sub_one_eq_mod, hinv_1]
      · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_ne (Ne.symm hji)]
        rw [← List.getD_eq_getElem _ 0 (by omega)]
        exact hinv_3 j (by omega)
  · have hEq : L = toLimbs b ys.length x := by
      refine List.ext_getElem (by rw [hinv_2, length_toLimbs]) fun j hj1 hj2 => ?_
      have h1 := hinv_3 j (by omega)
      rw [List.getD_eq_getElem _ _ hj1] at h1
      rw [h1, getElem_toLimbs]
    subst hEq
    have hlim := limbs_toLimbs b ys.length x
    have hval : x < 2 ^ (b * ys.length) → Nat.ofDigits (2 ^ b) (toLimbs b ys.length x) = x :=
      fun hx => by rw [ofDigits_toLimbs, Nat.mod_eq_of_lt hx]
    sep_run

theorem wordToLimbs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wordToLimbs) :
    Meets w p f ((wordToLimbsSpec w).withCost fun x _ => 30 * x.2.2.length + 30) :=
  (wordToLimbs_meetsPriv hp).meets

theorem wordToLimbs_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wordToLimbs) :
    MeetsPrivO w p f (wordToLimbsSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (wordToLimbs_meetsPriv hp) (by wram_dominated)

theorem wordToLimbs_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some wordToLimbs) :
    MeetsO w p f (wordToLimbsSpec w) fun x _ => x.2.2.length + 1 :=
  (wordToLimbs_meetsPrivO hp).meetsO

/-- Pack `n` base-`2^b` limbs at `src` into a single word `Nat.ofDigits (2^b) xs`
(assuming `Nat.ofDigits (2^b) xs < 2^w`). -/
wram_def limbsToWord (src, n, b) {
  acc := 0
  i := n
  while i {
    i := i - 1
    acc := (acc <<< b) + mem[src + i]
  }
  return acc
}

/-- Specification of `limbsToWord`: returns `Nat.ofDigits (2^b) xs` when it fits in a word. -/
def limbsToWordSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (b, xs) args => ⨆ src : ℕ,
    ⌜args = [src, xs.length, b] ∧ Limbs b xs ∧ 1 ≤ b ∧ b < w ∧
      Nat.ofDigits (2 ^ b) xs < 2 ^ w⌝ * Assn.list src xs
  post := fun (b, xs) args v => ⨆ src : ℕ,
    ⌜args = [src, xs.length, b] ∧ v = Nat.ofDigits (2 ^ b) xs⌝ * Assn.list src xs

private theorem ofDigits_drop_succ {B : ℕ} {xs : List ℕ} {j : ℕ} (hj : j < xs.length) :
    Nat.ofDigits B (xs.drop j) = xs[j] + B * Nat.ofDigits B (xs.drop (j + 1)) := by
  rw [List.drop_eq_getElem_cons hj, Nat.ofDigits_cons]

private theorem ofDigits_drop_le {B : ℕ} {xs : List ℕ} (hB : 1 ≤ B) (i : ℕ) :
    Nat.ofDigits B (xs.drop i) ≤ Nat.ofDigits B xs := by
  conv_rhs => rw [← List.take_append_drop i xs]
  rw [Nat.ofDigits_append]
  have hpow : 1 ≤ B ^ (xs.take i).length := Nat.one_le_pow _ _ hB
  have hmul : Nat.ofDigits B (xs.drop i) ≤ B ^ (xs.take i).length * Nat.ofDigits B (xs.drop i) :=
    Nat.le_mul_of_pos_left _ hpow
  omega

theorem limbsToWord_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsToWord) :
    MeetsPriv w p f ((limbsToWordSpec w).withCost fun x _ => 25 * x.2.length + 25) := by
  intro isPriv
  sep_enter ⟨b, xs⟩
  have h2b_pos : 1 ≤ 2 ^ b := Nat.one_le_pow _ _ (by norm_num)
  sep_run
  sep_while (fun q : ℕ × ℕ =>
    (⟨[src, xs.length, b, q.2, q.1], (),
      q.1 ≤ xs.length ∧ q.2 = Nat.ofDigits (2 ^ b) (xs.drop q.1),
      22 * q.1 + 5,
      [Assn.list src xs]⟩ : OSInv Unit))
    (fun q => q.1) from (xs.length, 0) with ⟨i, acc⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < xs.length := by omega
    have hstep : (acc <<< b) + xs[j] = Nat.ofDigits (2 ^ b) (xs.drop j) := by
      rw [Nat.shiftLeft_eq, hinv_1, ofDigits_drop_succ hj]; ring
    have hlt_all : Nat.ofDigits (2 ^ b) (xs.drop j) < 2 ^ w :=
      lt_of_le_of_lt (ofDigits_drop_le h2b_pos j) h_3
    have hshl_lt : acc <<< b < 2 ^ w := by omega
    sep_run
  · sep_run

theorem limbsToWord_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsToWord) :
    Meets w p f ((limbsToWordSpec w).withCost fun x _ => 25 * x.2.length + 25) :=
  (limbsToWord_meetsPriv hp).meets

theorem limbsToWord_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsToWord) :
    MeetsPrivO w p f (limbsToWordSpec w) fun x _ => x.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsToWord_meetsPriv hp) (by wram_dominated)

theorem limbsToWord_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsToWord) :
    MeetsO w p f (limbsToWordSpec w) fun x _ => x.2.length + 1 :=
  (limbsToWord_meetsPrivO hp).meetsO

/-! ### 2. `limbsCondSub`: in-place conditional subtraction `if A ≥ B then A := A - B` -/

/-- If `A ≥ B` (both `n` limbs in base `2^b`), replace `A` by `A - B` using `n`-word scratch `ptmp`. -/
wram_def limbsCondSub (cmp sub cp : ℕ) (pa, pb, ptmp, n, b) {
  c := cmp(pa, pb, n)
  if c {
    u := sub(pa, pb, ptmp, n, b)
    u := cp(ptmp, pa, n)
  }
  return 0
}

/-- Specification of `limbsCondSub`: replaces `xs` at `pa` by `xs - ys` when `ys ≤ xs`, else
leaves `xs` unchanged. -/
def limbsCondSubSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ys, ts) args => ⨆ (pa : ℕ) (pb : ℕ) (ptmp : ℕ),
    ⌜args = [pa, pb, ptmp, xs.length, b] ∧ ys.length = xs.length ∧ ts.length = xs.length ∧
      Limbs b xs ∧ Limbs b ys ∧ 1 ≤ b ∧ 2 * b ≤ w⌝ *
    Assn.list pa xs * Assn.list pb ys * Assn.list ptmp ts
  post := fun (b, xs, ys, _) args v => ⨆ (pa : ℕ) (pb : ℕ) (ptmp : ℕ) (res : List ℕ) (ts' : List ℕ),
    ⌜args = [pa, pb, ptmp, xs.length, b] ∧ v = 0 ∧ res.length = xs.length ∧ ts'.length = xs.length ∧
      Limbs b res ∧
      Nat.ofDigits (2 ^ b) res =
        if Nat.ofDigits (2 ^ b) ys ≤ Nat.ofDigits (2 ^ b) xs
        then Nat.ofDigits (2 ^ b) xs - Nat.ofDigits (2 ^ b) ys
        else Nat.ofDigits (2 ^ b) xs⌝ *
    Assn.list pa res * Assn.list pb ys * Assn.list ptmp ts'

/-- When `ys ≤ xs` (as base-`2^b` limb lists of equal length), `subBorrow b xs ys = 0` and
`subLimbs b xs ys` represents `xs - ys` exactly. -/
theorem subBorrow_eq_zero_of_le {b : ℕ} {xs ys : List ℕ} (_hxs : Limbs b xs)
    (hsub : Limbs b (subLimbs b xs ys)) (hlen : (subLimbs b xs ys).length = xs.length)
    (heq : Nat.ofDigits (2 ^ b) (subLimbs b xs ys) + Nat.ofDigits (2 ^ b) ys =
      Nat.ofDigits (2 ^ b) xs + subBorrow b xs ys * (2 ^ b) ^ xs.length)
    (hle : Nat.ofDigits (2 ^ b) ys ≤ Nat.ofDigits (2 ^ b) xs) :
    subBorrow b xs ys = 0 ∧
      Nat.ofDigits (2 ^ b) (subLimbs b xs ys) =
        Nat.ofDigits (2 ^ b) xs - Nat.ofDigits (2 ^ b) ys := by
  have hlt_sub : Nat.ofDigits (2 ^ b) (subLimbs b xs ys) < (2 ^ b) ^ xs.length := by
    have h1 := ofDigits_lt_pow hsub; rwa [hlen, pow_mul] at h1
  have hbor0 : subBorrow b xs ys = 0 := by
    by_contra hne
    have h1 : 1 ≤ subBorrow b xs ys := Nat.pos_of_ne_zero hne
    have hmul : (2 ^ b) ^ xs.length ≤ subBorrow b xs ys * (2 ^ b) ^ xs.length :=
      Nat.le_mul_of_pos_left _ h1
    omega
  rw [hbor0, zero_mul, add_zero] at heq
  exact ⟨hbor0, by omega⟩

private theorem limbsCondSub_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f cmp sub cp Kcmp Ksub Kcp : ℕ}
    (hp : p.procs[f]? = some (limbsCondSub cmp sub cp))
    (hcmp : OMeets (Oracle.priv isPriv) w p cmp
      ((limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)).toOSpec Unit))
    (hsub : OMeets (Oracle.priv isPriv) w p sub
      (((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((limbsCondSubSpec w).withCost fun x _ =>
        (Kcmp + Ksub + Kcp + 40) * (x.2.1.length + 1)).toOSpec Unit) := by
  sep_enter ⟨b, xs, ys, ts⟩
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  sep_step
  sep_step
  · have hge : Nat.ofDigits (2 ^ b) ys ≤ Nat.ofDigits (2 ^ b) xs := by
      rw [hc] at hcond; unfold cmpCode at hcond; split_ifs at hcond with hlt <;> omega
    sep_step
    have hlen_sub : (subLimbs b xs ys).length = xs.length := by
      simp [subLimbs, length_carryRun]
    sep_step
    have hsub_lim : Limbs b (subLimbs b xs ys) := by assumption
    have hsub_val : Nat.ofDigits (2 ^ b) (subLimbs b xs ys) + Nat.ofDigits (2 ^ b) ys =
        Nat.ofDigits (2 ^ b) xs + subBorrow b xs ys * (2 ^ b) ^ xs.length := by assumption
    obtain ⟨_, hval_sub⟩ := subBorrow_eq_zero_of_le h_2 hsub_lim hlen_sub hsub_val hge
    sep_run
    rw [hlen_sub]; push_cast; ring_nf; wr_omega
  · have hlt : Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys := by
      rw [hc] at hcond; unfold cmpCode at hcond
      by_cases h1 : Nat.ofDigits (2 ^ b) xs < Nat.ofDigits (2 ^ b) ys
      · exact h1
      · simp [h1] at hcond; split_ifs at hcond
    sep_run

theorem limbsCondSub_meetsPriv {w : ℕ} {p : Program} {f cmp sub cp Kcmp Ksub Kcp : ℕ}
    (hp : p.procs[f]? = some (limbsCondSub cmp sub cp))
    (hcmp : MeetsPriv w p cmp (limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)))
    (hsub : MeetsPriv w p sub ((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    MeetsPriv w p f ((limbsCondSubSpec w).withCost fun x _ =>
      (Kcmp + Ksub + Kcp + 40) * (x.2.1.length + 1)) :=
  fun isPriv => limbsCondSub_omeets isPriv hp (hcmp isPriv) (hsub isPriv) (hcp isPriv)

theorem limbsCondSub_meets {w : ℕ} {p : Program} {f cmp sub cp Kcmp Ksub Kcp : ℕ}
    (hp : p.procs[f]? = some (limbsCondSub cmp sub cp))
    (hcmp : Meets w p cmp (limbsCmpSpec.withCost fun x _ => Kcmp * (x.2.1.length + 1)))
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets w p f ((limbsCondSubSpec w).withCost fun x _ =>
      (Kcmp + Ksub + Kcp + 40) * (x.2.1.length + 1)) :=
  meets_iff_omeets_none.mpr <|
    limbsCondSub_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcmp)
      (meets_iff_omeets_none.mp hsub) (meets_iff_omeets_none.mp hcp)

theorem limbsCondSub_meetsPrivO {w : ℕ} {p : Program} {f cmp sub cp : ℕ}
    (hp : p.procs[f]? = some (limbsCondSub cmp sub cp))
    (hcmp : MeetsPrivO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hsub : MeetsPrivO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (limbsCondSubSpec w) fun x _ => x.2.1.length + 1 := by
  obtain ⟨Kcmp, hKcmp⟩ := hcmp
  obtain ⟨Ksub, hKsub⟩ := hsub
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsPrivO.of_meetsPriv (limbsCondSub_meetsPriv hp hKcmp hKsub hKcp)
    ⟨Kcmp + Ksub + Kcp + 40, fun _ => le_rfl⟩

theorem limbsCondSub_meetsO {w : ℕ} {p : Program} {f cmp sub cp : ℕ}
    (hp : p.procs[f]? = some (limbsCondSub cmp sub cp))
    (hcmp : MeetsO w p cmp limbsCmpSpec fun x _ => x.2.1.length + 1)
    (hsub : MeetsO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (limbsCondSubSpec w) fun x _ => x.2.1.length + 1 := by
  obtain ⟨Kcmp, hKcmp⟩ := hcmp
  obtain ⟨Ksub, hKsub⟩ := hsub
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsO.of_meets (limbsCondSub_meets hp hKcmp hKsub hKcp)
    ⟨Kcmp + Ksub + Kcp + 40, fun _ => le_rfl⟩

/-! ### 3. `barrettRem0` and `barrettReduce`: exact `O(M^2)` modular reduction `X % p` -/

/-- First half of Barrett reduction: computes `r0 = X - q3 * p` (`2 * M` limbs) into `pt3`,
using scratch `pt1` (`2 * M + 2` words) and `pt2` (`2 * M + 1` words). -/
wram_def barrettRem0 (fl mul sub : ℕ) (px, pp, pmu, pt1, pt2, pt3, M, b) {
  m1 := M + 1
  m2 := M + M
  u := fl(pt1, m2 + 2, 0)
  u := mul(px + M - 1, pmu, pt1, m1, m1, b)
  u := fl(pt2, m2 + 1, 0)
  u := mul(pt1 + m1, pp, pt2, m1, M, b)
  u := sub(px, pt2, pt3, m2, b)
  return 0
}

/-- Specification of `barrettRem0`. -/
def barrettRem0Spec (w : ℕ) :
    Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ps, mus, t1s, t2s, t3s) args =>
    ⨆ (px : ℕ) (pp : ℕ) (pmu : ℕ) (pt1 : ℕ) (pt2 : ℕ) (pt3 : ℕ),
      ⌜args = [px, pp, pmu, pt1, pt2, pt3, ps.length, b] ∧
        1 ≤ ps.length ∧ 2 * ps.length + 2 < 2 ^ w ∧ xs.length = 2 * ps.length ∧ mus.length = ps.length + 1 ∧
        t1s.length = 2 * ps.length + 2 ∧ t2s.length = 2 * ps.length + 1 ∧
        t3s.length = 2 * ps.length ∧
        Limbs b xs ∧ Limbs b ps ∧ Limbs b mus ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list px xs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pt1 t1s * Assn.list pt2 t2s * Assn.list pt3 t3s
  post := fun (b, xs, ps, mus, _, _, _) args v =>
    ⨆ (px : ℕ) (pp : ℕ) (pmu : ℕ) (pt1 : ℕ) (pt2 : ℕ) (pt3 : ℕ)
      (t1s' : List ℕ) (t2s' : List ℕ) (r0s : List ℕ),
      ⌜args = [px, pp, pmu, pt1, pt2, pt3, ps.length, b] ∧ v = 0 ∧
        t1s'.length = 2 * ps.length + 2 ∧ t2s'.length = 2 * ps.length + 1 ∧
        r0s.length = 2 * ps.length ∧ Limbs b r0s ∧
        Nat.ofDigits (2 ^ b) r0s =
          Nat.ofDigits (2 ^ b) xs -
            ((Nat.ofDigits (2 ^ b) xs / (2 ^ b) ^ (ps.length - 1) * Nat.ofDigits (2 ^ b) mus) /
              (2 ^ b) ^ (ps.length + 1)) * Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list px xs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pt1 t1s' * Assn.list pt2 t2s' * Assn.list pt3 r0s

private theorem barrettRem0_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl mul sub Kfl Kmul Ksub : ℕ}
    (hp : p.procs[f]? = some (barrettRem0 fl mul sub))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hmul : OMeets (Oracle.priv isPriv) w p mul
      (((limbsMulSpec w).withCost fun x _ =>
        Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)).toOSpec Unit))
    (hsub : OMeets (Oracle.priv isPriv) w p sub
      (((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((barrettRem0Spec w).withCost fun x _ =>
        (8 * Kfl + 10 * Kmul + 4 * Ksub + 150) * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, xs, ps, mus, t1s, t2s, t3s⟩
  set M := ps.length
  set B := 2 ^ b
  have hB2 : 2 ≤ B := two_le_pow h_10
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hX_lt : Nat.ofDigits B xs < B ^ (2 * M) := by
    have := ofDigits_lt_pow h_7; rwa [h_2, pow_mul] at this
  have hbar := barrett_eq_mod hB2 h h_12 hX_lt
  rw [← h_13] at hbar
  obtain ⟨hq3_le, _, _⟩ := hbar
  sep_step; sep_step -- m1, m2
  sep_step -- fl(pt1, m2+2, 0)
  sep_apply dict_list_split px (xs := xs) (h := M - 1) (by omega)
  have hq1_len : (xs.drop (M - 1)).length = M + 1 := by simp; omega
  have hq1_lim : Limbs b (xs.drop (M - 1)) := fun x hx => h_7 x (List.mem_of_mem_drop hx)
  have hq1_val : Nat.ofDigits B (xs.drop (M - 1)) = Nat.ofDigits B xs / B ^ (M - 1) :=
    ofDigits_drop_eq_div h_7 (M - 1)
  sep_step -- mul(px + M - 1, pmu, pt1, m1, m1, b)
  sep_apply dict_list_join px (xs := xs.take (M - 1)) (ys := xs.drop (M - 1)) (h := M - 1) (by simp; omega)
  sep_apply congrArg (Assn.list px) (List.take_append_drop (M - 1) xs)
  set prod1 := mulLimbsAll b (xs.drop (M - 1)) mus
  have hprod1_lim : Limbs b prod1 := by assumption
  have hprod1_val : Nat.ofDigits B prod1 =
      Nat.ofDigits B (xs.drop (M - 1)) * Nat.ofDigits B mus := by assumption
  have hprod1_len : prod1.length = 2 * M + 2 := by
    simp only [prod1, mulLimbsAll, (mulAcc_spec h_10 hq1_lim h_9 mus.length le_rfl).1]; omega
  sep_apply dict_list_split pt1 (xs := prod1) (h := M + 1) (by omega)
  have hq3_len : (prod1.drop (M + 1)).length = M + 1 := by simp; omega
  have hq3_lim : Limbs b (prod1.drop (M + 1)) := fun x hx => hprod1_lim x (List.mem_of_mem_drop hx)
  have hq3_val : Nat.ofDigits B (prod1.drop (M + 1)) =
      (Nat.ofDigits B xs / B ^ (M - 1) * Nat.ofDigits B mus) / B ^ (M + 1) := by
    rw [ofDigits_drop_eq_div hprod1_lim (M + 1), hprod1_val, hq1_val]
  sep_step -- fl(pt2, m2+1, 0)
  sep_step -- mul(pt1 + m1, pp, pt2, m1, M, b)
  set prod2 := mulLimbsAll b (prod1.drop (M + 1)) ps
  have hprod2_lim : Limbs b prod2 := by assumption
  have hprod2_val : Nat.ofDigits B prod2 =
      Nat.ofDigits B (prod1.drop (M + 1)) * Nat.ofDigits B ps := by assumption
  have hprod2_len : prod2.length = 2 * M + 1 := by
    simp only [prod2, mulLimbsAll, (mulAcc_spec h_10 hq3_lim h_8 ps.length le_rfl).1]; omega
  sep_apply dict_list_split pt2 (xs := prod2) (h := 2 * M) (by omega)
  have hqp_len : (prod2.take (2 * M)).length = 2 * M := by simp; omega
  have hqp_lim : Limbs b (prod2.take (2 * M)) := fun x hx => hprod2_lim x (List.mem_of_mem_take hx)
  have hqp_val : Nat.ofDigits B (prod2.take (2 * M)) =
      ((Nat.ofDigits B xs / B ^ (M - 1) * Nat.ofDigits B mus) / B ^ (M + 1)) * Nat.ofDigits B ps := by
    rw [ofDigits_take_eq_of_lt (by omega) (by rw [hprod2_val, hq3_val]; exact lt_of_le_of_lt hq3_le hX_lt),
      hprod2_val, hq3_val]
  sep_step -- sub(px, pt2, pt3, m2, b)
  set r0L := subLimbs b xs (prod2.take (2 * M))
  have hr0_lim : Limbs b r0L := by assumption
  have hr0_eq : Nat.ofDigits (2 ^ b) r0L + Nat.ofDigits (2 ^ b) (prod2.take (2 * M)) =
      Nat.ofDigits (2 ^ b) xs + subBorrow b xs (prod2.take (2 * M)) * (2 ^ b) ^ xs.length := by
    assumption
  have hr0_len : r0L.length = xs.length := by simp [r0L, subLimbs, length_carryRun]
  have hle_qp : Nat.ofDigits (2 ^ b) (prod2.take (2 * M)) ≤ Nat.ofDigits (2 ^ b) xs := by
    change Nat.ofDigits B (prod2.take (2 * M)) ≤ Nat.ofDigits B xs
    rw [hqp_val]; exact hq3_le
  obtain ⟨_, hr0_val0⟩ := subBorrow_eq_zero_of_le h_7 hr0_lim hr0_len hr0_eq hle_qp
  have hr0_val : Nat.ofDigits (2 ^ b) r0L =
      Nat.ofDigits (2 ^ b) xs - ((Nat.ofDigits (2 ^ b) xs / (2 ^ b) ^ (M - 1) * Nat.ofDigits (2 ^ b) mus) / (2 ^ b) ^ (M + 1)) *
        Nat.ofDigits (2 ^ b) ps := by
    rw [hr0_val0]; change Nat.ofDigits B xs - Nat.ofDigits B (prod2.take (2 * M)) = _; rw [hqp_val]
  sep_apply dict_list_join pt1 (xs := prod1.take (M + 1)) (ys := prod1.drop (M + 1)) (h := M + 1) (by simp; omega)
  sep_apply dict_list_join pt2 (xs := prod2.take (2 * M)) (ys := prod2.drop (2 * M)) (h := 2 * M) (by simp; omega)
  sep_run
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  simp only [h_4, h_5, hq1_len, h_3, hq3_len, h_2]
  clear * - h hM2
  push_cast; nlinarith

theorem barrettRem0_meetsPriv {w : ℕ} {p : Program} {f fl mul sub Kfl Kmul Ksub : ℕ}
    (hp : p.procs[f]? = some (barrettRem0 fl mul sub))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : MeetsPriv w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hsub : MeetsPriv w p sub ((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1))) :
    MeetsPriv w p f ((barrettRem0Spec w).withCost fun x _ =>
      (8 * Kfl + 10 * Kmul + 4 * Ksub + 150) * (x.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => barrettRem0_omeets isPriv hp (hfl isPriv) (hmul isPriv) (hsub isPriv)

theorem barrettRem0_meets {w : ℕ} {p : Program} {f fl mul sub Kfl Kmul Ksub : ℕ}
    (hp : p.procs[f]? = some (barrettRem0 fl mul sub))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hmul : Meets w p mul ((limbsMulSpec w).withCost fun x _ =>
      Kmul * ((x.2.1.length + 1) * x.2.2.length + 1)))
    (hsub : Meets w p sub ((limbsSubSpec w).withCost fun x _ => Ksub * (x.2.1.length + 1))) :
    Meets w p f ((barrettRem0Spec w).withCost fun x _ =>
      (8 * Kfl + 10 * Kmul + 4 * Ksub + 150) * (x.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    barrettRem0_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hmul) (meets_iff_omeets_none.mp hsub)

theorem barrettRem0_meetsPrivO {w : ℕ} {p : Program} {f fl mul sub : ℕ}
    (hp : p.procs[f]? = some (barrettRem0 fl mul sub))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsPrivO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hsub : MeetsPrivO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1) :
    MeetsPrivO w p f (barrettRem0Spec w) fun x _ => x.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Ksub, hKsub⟩ := hsub
  exact MeetsPrivO.of_meetsPriv (barrettRem0_meetsPriv hp hKfl hKmul hKsub)
    ⟨8 * Kfl + 10 * Kmul + 4 * Ksub + 150, fun _ => le_rfl⟩

theorem barrettRem0_meetsO {w : ℕ} {p : Program} {f fl mul sub : ℕ}
    (hp : p.procs[f]? = some (barrettRem0 fl mul sub))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hmul : MeetsO w p mul (limbsMulSpec w) fun x _ => (x.2.1.length + 1) * x.2.2.length + 1)
    (hsub : MeetsO w p sub (limbsSubSpec w) fun x _ => x.2.1.length + 1) :
    MeetsO w p f (barrettRem0Spec w) fun x _ => x.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kmul, hKmul⟩ := hmul
  obtain ⟨Ksub, hKsub⟩ := hsub
  exact MeetsO.of_meets (barrettRem0_meets hp hKfl hKmul hKsub)
    ⟨8 * Kfl + 10 * Kmul + 4 * Ksub + 150, fun _ => le_rfl⟩

/-- Exact Barrett modular reduction `X % p` in base `B = 2^b` (`6` calls, `O(M^2 + 1)` time). -/
wram_def barrettReduce (rem0 fl cp csub : ℕ) (px, pp, pmu, pdst, ptmp, M, b) {
  m2 := M + M
  t1 := ptmp
  t2 := ptmp + m2 + 2
  t3 := ptmp + m2 + m2 + 3
  u := rem0(px, pp, pmu, t1, t2, t3, M, b)
  u := fl(t1, m2, 0)
  u := cp(pp, t1, M)
  u := csub(t3, t1, t2, m2, b)
  u := csub(t3, t1, t2, m2, b)
  u := cp(t3, pdst, M)
  return 0
}

/-- Specification of `barrettReduce`: computes `X % p` in `M` limbs in `O(M^2 + 1)` steps. -/
def barrettReduceSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, xs, ps, mus, dsts, tmps) args =>
    ⨆ (px : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ),
      ⌜args = [px, pp, pmu, pdst, ptmp, ps.length, b] ∧
        1 ≤ ps.length ∧ xs.length = 2 * ps.length ∧ mus.length = ps.length + 1 ∧
        dsts.length = ps.length ∧ tmps.length = 6 * ps.length + 4 ∧
        Limbs b xs ∧ Limbs b ps ∧ Limbs b mus ∧ 1 ≤ b ∧ 2 * b ≤ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps ∧
        Nat.ofDigits (2 ^ b) mus = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list px xs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst dsts * Assn.list ptmp tmps
  post := fun (b, xs, ps, mus, _, _) args v =>
    ⨆ (px : ℕ) (pp : ℕ) (pmu : ℕ) (pdst : ℕ) (ptmp : ℕ) (res : List ℕ) (tmps' : List ℕ),
      ⌜args = [px, pp, pmu, pdst, ptmp, ps.length, b] ∧ v = 0 ∧
        res.length = ps.length ∧ tmps'.length = 6 * ps.length + 4 ∧
        Limbs b res ∧
        Nat.ofDigits (2 ^ b) res =
          Nat.ofDigits (2 ^ b) xs % Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list px xs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pdst res * Assn.list ptmp tmps'

private theorem barrettReduce_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f rem0 fl cp csub Krem Kfl Kcp Kcsub : ℕ}
    (hp : p.procs[f]? = some (barrettReduce rem0 fl cp csub))
    (hrem : OMeets (Oracle.priv isPriv) w p rem0
      (((barrettRem0Spec w).withCost fun x _ => Krem * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hcsub : OMeets (Oracle.priv isPriv) w p csub
      (((limbsCondSubSpec w).withCost fun x _ => Kcsub * (x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((barrettReduceSpec w).withCost fun x _ =>
        (Krem + 4 * Kfl + 4 * Kcp + 8 * Kcsub + 200) * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨b, xs, ps, mus, dsts, tmps⟩
  set M := ps.length
  set B := 2 ^ b
  have hB2 : 2 ≤ B := two_le_pow h_8
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have hX_lt : Nat.ofDigits B xs < B ^ (2 * M) := by
    have := ofDigits_lt_pow h_5; rwa [h_1, pow_mul] at this
  have hP_lt : Nat.ofDigits B ps < B ^ M := by
    have := ofDigits_lt_pow h_6; rwa [pow_mul] at this
  have hbar := barrett_eq_mod hB2 h h_10 hX_lt
  rw [← h_11] at hbar
  obtain ⟨_, _, hbar_eq⟩ := hbar
  sep_step; sep_step; sep_step; sep_step -- m2, t1, t2, t3 (uses `ptmp + 6*M + 4 ≤ 2^w`)
  sep_apply dict_list_split ptmp (xs := tmps) (h := 2 * M + 2) (by omega)
  sep_apply dict_list_split (ptmp + (2 * M + 2)) (xs := tmps.drop (2 * M + 2)) (h := 2 * M + 1) (by simp; omega)
  sep_apply dict_list_split (ptmp + (2 * M + 2) + (2 * M + 1))
    (xs := (tmps.drop (2 * M + 2)).drop (2 * M + 1)) (h := 2 * M) (by simp; omega)
  sep_step -- rem0
  have hr0s_len : r0s.length = 2 * M := by assumption
  have hr0s_val : Nat.ofDigits B r0s =
      Nat.ofDigits B xs -
        ((Nat.ofDigits B xs / B ^ (M - 1) * Nat.ofDigits B mus) / B ^ (M + 1)) *
          Nat.ofDigits B ps := by assumption
  -- Split `t1s'` (`2*M + 2`) at `2*M`, `t2s'` (`2*M + 1`) at `2*M`.
  sep_apply dict_list_split ptmp (xs := t1s') (h := 2 * M) (by omega)
  sep_apply dict_list_split (ptmp + (2 * M + 2)) (xs := t2s') (h := 2 * M) (by omega)
  sep_step -- fl(t1, m2, 0)
  sep_apply dict_list_split ptmp (xs := List.replicate (2 * M) 0) (h := M) (by simp; omega)
  sep_step -- cp(pp, t1, M)
  sep_apply dict_list_join ptmp (xs := ps) (ys := (List.replicate (2 * M) 0).drop M) (h := M) rfl
  have hpad_eq : ps ++ (List.replicate (2 * M) 0).drop M = ps ++ List.replicate M 0 := by
    rw [List.drop_replicate]; congr 2; omega
  sep_apply congrArg (Assn.list ptmp) hpad_eq
  have hpad_len : (ps ++ List.replicate M 0).length = 2 * M := by simp; omega
  have hpad_lim : Limbs b (ps ++ List.replicate M 0) := by
    intro x hx
    rcases List.mem_append.mp hx with h1 | h2
    · exact h_6 x h1
    · rw [(List.mem_replicate.mp h2).2]; exact Nat.two_pow_pos b
  have hpad_val : Nat.ofDigits B (ps ++ List.replicate M 0) = Nat.ofDigits B ps :=
    ofDigits_append_zeros B ps M
  sep_step -- csub 1
  have hres0_val : Nat.ofDigits B res =
      if Nat.ofDigits B (ps ++ List.replicate M 0) ≤ Nat.ofDigits B r0s
      then Nat.ofDigits B r0s - Nat.ofDigits B (ps ++ List.replicate M 0)
      else Nat.ofDigits B r0s := by assumption
  sep_step -- csub 2
  have hres1_lim : Limbs b res_1 := by assumption
  have hres1_val : Nat.ofDigits B res_1 =
      if Nat.ofDigits B (ps ++ List.replicate M 0) ≤ Nat.ofDigits B res
      then Nat.ofDigits B res - Nat.ofDigits B (ps ++ List.replicate M 0)
      else Nat.ofDigits B res := by assumption
  have hres_eq : Nat.ofDigits B res_1 = Nat.ofDigits B xs % Nat.ofDigits B ps := by
    rw [← hbar_eq]
    unfold barrettStep
    dsimp only
    rw [hres1_val, hres0_val, hr0s_val, hpad_val]
  sep_apply dict_list_split (ptmp + (2 * M + 2) + (2 * M + 1)) (xs := res_1) (h := M) (by omega)
  sep_step -- cp(t3, pdst, M)
  sep_apply dict_list_join (ptmp + (2 * M + 2) + (2 * M + 1))
    (xs := res_1.take M) (ys := res_1.drop M) (h := M) (by simp; omega)
  sep_apply dict_list_join (ptmp + (2 * M + 2) + (2 * M + 1))
    (xs := res_1.take M ++ res_1.drop M)
    (ys := ((tmps.drop (2 * M + 2)).drop (2 * M + 1)).drop (2 * M))
    (h := 2 * M) (by simp; omega)
  sep_apply dict_list_join (ptmp + (2 * M + 2)) (xs := ts'_1) (ys := t2s'.drop (2 * M)) (h := 2 * M) (by omega)
  sep_apply dict_list_join ptmp (xs := ps ++ List.replicate M 0) (ys := t1s'.drop (2 * M)) (h := 2 * M) (by omega)
  sep_apply dict_list_join ptmp
    (xs := (ps ++ List.replicate M 0) ++ t1s'.drop (2 * M))
    (ys := ts'_1 ++ t2s'.drop (2 * M)) (h := 2 * M + 2) (by simp; omega)
  sep_apply dict_list_join ptmp
    (xs := ((ps ++ List.replicate M 0) ++ t1s'.drop (2 * M)) ++ (ts'_1 ++ t2s'.drop (2 * M)))
    (ys := (res_1.take M ++ res_1.drop M) ++ ((tmps.drop (2 * M + 2)).drop (2 * M + 1)).drop (2 * M))
    (h := 4 * M + 3) (by simp; omega)
  have hfinal_lim : Limbs b (res_1.take M) := fun x hx => hres1_lim x (List.mem_of_mem_take hx)
  have hfinal_val : Nat.ofDigits B (res_1.take M) = Nat.ofDigits B xs % Nat.ofDigits B ps := by
    have hlt_mod : Nat.ofDigits B res_1 < B ^ M := by
      rw [hres_eq]
      exact lt_trans (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) h_10)) hP_lt
    rw [ofDigits_take_eq_of_lt (by omega) hlt_mod, hres_eq]
  sep_run
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
  have hlen1 : r0s.length = 2 * M := hr0s_len
  have hlen2 : res.length = 2 * M := by omega
  have hlen3 : (t1s'.take (2 * M)).length = 2 * M := by simp; omega
  have hlen4 : (res_1.take M).length = M := by simp; omega
  have hlenM : ps.length = M := rfl
  rw [hlen1, hlen2, hlen3, hlen4, hlenM]
  clear * - h hM2
  push_cast; nlinarith

theorem barrettReduce_meetsPriv {w : ℕ} {p : Program}
    {f rem0 fl cp csub Krem Kfl Kcp Kcsub : ℕ}
    (hp : p.procs[f]? = some (barrettReduce rem0 fl cp csub))
    (hrem : MeetsPriv w p rem0 ((barrettRem0Spec w).withCost fun x _ =>
      Krem * (x.2.2.1.length ^ 2 + 1)))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hcsub : MeetsPriv w p csub ((limbsCondSubSpec w).withCost fun x _ => Kcsub * (x.2.1.length + 1))) :
    MeetsPriv w p f ((barrettReduceSpec w).withCost fun x _ =>
      (Krem + 4 * Kfl + 4 * Kcp + 8 * Kcsub + 200) * (x.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => barrettReduce_omeets isPriv hp (hrem isPriv) (hfl isPriv) (hcp isPriv) (hcsub isPriv)

theorem barrettReduce_meets {w : ℕ} {p : Program}
    {f rem0 fl cp csub Krem Kfl Kcp Kcsub : ℕ}
    (hp : p.procs[f]? = some (barrettReduce rem0 fl cp csub))
    (hrem : Meets w p rem0 ((barrettRem0Spec w).withCost fun x _ =>
      Krem * (x.2.2.1.length ^ 2 + 1)))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hcsub : Meets w p csub ((limbsCondSubSpec w).withCost fun x _ => Kcsub * (x.2.1.length + 1))) :
    Meets w p f ((barrettReduceSpec w).withCost fun x _ =>
      (Krem + 4 * Kfl + 4 * Kcp + 8 * Kcsub + 200) * (x.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    barrettReduce_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hrem)
      (meets_iff_omeets_none.mp hfl) (meets_iff_omeets_none.mp hcp)
      (meets_iff_omeets_none.mp hcsub)

theorem barrettReduce_meetsPrivO {w : ℕ} {p : Program} {f rem0 fl cp csub : ℕ}
    (hp : p.procs[f]? = some (barrettReduce rem0 fl cp csub))
    (hrem : MeetsPrivO w p rem0 (barrettRem0Spec w) fun x _ => x.2.2.1.length ^ 2 + 1)
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hcsub : MeetsPrivO w p csub (limbsCondSubSpec w) fun x _ => x.2.1.length + 1) :
    MeetsPrivO w p f (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Krem, hKrem⟩ := hrem
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kcsub, hKcsub⟩ := hcsub
  exact MeetsPrivO.of_meetsPriv (barrettReduce_meetsPriv hp hKrem hKfl hKcp hKcsub)
    ⟨Krem + 4 * Kfl + 4 * Kcp + 8 * Kcsub + 200, fun _ => le_rfl⟩

theorem barrettReduce_meetsO {w : ℕ} {p : Program} {f rem0 fl cp csub : ℕ}
    (hp : p.procs[f]? = some (barrettReduce rem0 fl cp csub))
    (hrem : MeetsO w p rem0 (barrettRem0Spec w) fun x _ => x.2.2.1.length ^ 2 + 1)
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hcsub : MeetsO w p csub (limbsCondSubSpec w) fun x _ => x.2.1.length + 1) :
    MeetsO w p f (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Krem, hKrem⟩ := hrem
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kcsub, hKcsub⟩ := hcsub
  exact MeetsO.of_meets (barrettReduce_meets hp hKrem hKfl hKcp hKcsub)
    ⟨Krem + 4 * Kfl + 4 * Kcp + 8 * Kcsub + 200, fun _ => le_rfl⟩

/-- Module packaging the arithmetic primitives (callers before callees for `IsNonRecursive`). -/
def dictArithMod : Module String :=
  ⟨[("barrettReduce", fun idx => barrettReduce (idx "barrettRem0") (idx "fill") (idx "copy")
      (idx "limbsCondSub")),
    ("barrettRem0", fun idx => barrettRem0 (idx "fill") (idx "limbsMul") (idx "limbsSub")),
    ("limbsCondSub", fun idx => limbsCondSub (idx "limbsCmp") (idx "limbsSub") (idx "copy")),
    ("wordToLimbs", fun _ => wordToLimbs),
    ("limbsToWord", fun _ => limbsToWord)]⟩

end Vizing.Dict
