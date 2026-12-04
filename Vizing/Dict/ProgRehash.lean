module

public import Vizing.Dict.ProgRand
public import Vizing.Dict.ProgHash
public import Vizing.Dict.ProgPrime
public import Vizing.Dict.ProgUtil
public import Vizing.Dict.ProgTable
public import Vizing.Dict.HashMath
import Mathlib.Tactic

/-!
# WordRAM hash-evaluation and secondary-rehashing kernels (`ProgRehash`)

Non-recursive `O(1)`-time WordRAM procedures for key hashing and secondary-table operations:
1. `evalKeyZ`: computes the universe-reduced key `z(k1, k2) < 2^q` in `M` base-`2^{b_k}` limbs
   using `evalMulShiftPair` (Case 1: `q ≤ 3 * bWord`, `mL = 3`, plus `rebaseLimbs`;
   Case 2: `3 * bWord < q`, `mL = 24`, base `2^{b_k}`).
2. `limbsModS`: extracts `Nat.ofDigits (2^{b_k}) xs % 2^{logk + 1}` from the low 3 limbs (`O(1)`).
3. `evalPolyBucket`: computes `hornerVal p z cs % 2^{logk + 1}` via `polyEvalMod` + `limbsModS`.
4. `evalSecSlot`: computes `((g1 * z + g2) % p) % (4 * cap^2)` via `copy`, `hornerStepClean`,
   and `limbsModWord` (`O(M^2 + 1)`), together with the no-overflow lemma
   `limbsModWord_sec_no_overflow` for all `k ≥ K0` and `cap ≤ 2 * dictMaxBucket k`.
5. `pickSecParams`: draws two `(q + 6)`-bit random values via `randBits` and reduces each modulo
   `p` via `barrettReduce` (`O(M^2 + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. `evalKeyZ`: two-regime universe reduction `(k1, k2) ↦ z < 2^q` -/

/-- Pure value computed by `evalKeyZ` for both word-size regimes (`isCase2 = 0` vs `1`). -/
def evalKeyZVal (bWord bk q isCase2 : ℕ) (a1s a2s : List ℕ) (k1 k2 : ℕ) : ℕ :=
  if isCase2 = 0 then
    mulShiftPair (3 * bWord) q
      (Nat.ofDigits (2 ^ bWord) (a1s.take 6))
      (Nat.ofDigits (2 ^ bWord) (a2s.take 6)) k1 k2
  else
    mulShiftPair (24 * bk) q
      (Nat.ofDigits (2 ^ bk) a1s)
      (Nat.ofDigits (2 ^ bk) a2s) k1 k2

theorem evalKeyZVal_lt {bWord bk q isCase2 : ℕ} {a1s a2s : List ℕ} {k1 k2 : ℕ}
    (hq1 : isCase2 = 0 → q ≤ 3 * bWord) (hq2 : isCase2 ≠ 0 → q ≤ 24 * bk) :
    evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 < 2 ^ q := by
  unfold evalKeyZVal mulShiftPair
  split_ifs with h
  · have hq := hq1 h
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show q + (2 * (3 * bWord) - q) = 2 * (3 * bWord) by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · have hq := hq2 h
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show q + (2 * (24 * bk) - q) = 2 * (24 * bk) by omega]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

/-- Compute `z(k1, k2) = evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2` into `M` base-`2^bk` limbs
at `pz`, using `288`-word scratch `ptmp`. Runs in `O(1)` time (`M ≤ 24`). -/
wram_def evalKeyZ (w2l emsp reb cp : ℕ) (pa1, pa2, pz, ptmp, k1, k2, bWord, bk, q, M, isCase2) {
  if isCase2 == 0 {
    u := w2l(k1, ptmp, 3, bWord)
    u := w2l(k2, ptmp + 3, 3, bWord)
    sh := 6 * bWord - q
    u := emsp(pa1, pa2, ptmp, ptmp + 3, ptmp + 6, ptmp + 12, 3, sh, bWord)
    u := reb(ptmp + 6, pz, 6, bWord, M, bk)
  } else {
    u := w2l(k1, ptmp, 24, bk)
    u := w2l(k2, ptmp + 24, 24, bk)
    sh := 48 * bk - q
    u := emsp(pa1, pa2, ptmp, ptmp + 24, ptmp + 48, ptmp + 96, 24, sh, bk)
    u := cp(ptmp + 48, pz, M)
  }
  return 0
}

def evalKeyZSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bWord, bk, q, isCase2, k1, k2, a1s, a2s, zs, tmps) args =>
    ⨆ (pa1 : ℕ) (pa2 : ℕ) (pz : ℕ) (ptmp : ℕ),
      ⌜args = [pa1, pa2, pz, ptmp, k1, k2, bWord, bk, q, zs.length, isCase2] ∧
        1 ≤ zs.length ∧ zs.length ≤ 24 ∧ a1s.length = 48 ∧ a2s.length = 48 ∧
        tmps.length = 288 ∧
        1 ≤ bk ∧ 2 * bk ≤ w ∧ 1 ≤ bWord ∧ 2 * bWord ≤ w ∧ bk ≤ bWord ∧
        w ≤ 3 * bWord ∧ q ≤ bk * zs.length ∧ q < 24 * bk ∧
        48 * bk < 2 ^ w ∧ 6 * bWord < 2 ^ w ∧ 288 < 2 ^ w ∧
        (isCase2 = 0 ∨ isCase2 = 1) ∧
        (isCase2 = 0 → q ≤ 3 * bWord ∧ Limbs bWord (a1s.take 6) ∧ Limbs bWord (a2s.take 6)) ∧
        (isCase2 = 1 → 3 * bWord < q ∧ Limbs bk a1s ∧ Limbs bk a2s)⌝ *
      Assn.list pa1 a1s * Assn.list pa2 a2s * Assn.list pz zs * Assn.list ptmp tmps
  post := fun (bWord, bk, q, isCase2, k1, k2, a1s, a2s, zs, _) args v =>
    ⨆ (pa1 : ℕ) (pa2 : ℕ) (pz : ℕ) (ptmp : ℕ) (zs' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pa1, pa2, pz, ptmp, k1, k2, bWord, bk, q, zs.length, isCase2] ∧ v = 0 ∧
        zs'.length = zs.length ∧ tmps'.length = 288 ∧ Limbs bk zs' ∧
        Nat.ofDigits (2 ^ bk) zs' = evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 ∧
        Nat.ofDigits (2 ^ bk) zs' < 2 ^ q⌝ *
      Assn.list pa1 a1s * Assn.list pa2 a2s * Assn.list pz zs' * Assn.list ptmp tmps'

private theorem evalKeyZ_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f w2l emsp reb cp Kw2l Kemsp Kreb Kcp : ℕ}
    (hp : p.procs[f]? = some (evalKeyZ w2l emsp reb cp))
    (hw2l : OMeets (Oracle.priv isPriv) w p w2l
      (((wordToLimbsSpec w).withCost fun x _ => Kw2l * (x.2.2.length + 1)).toOSpec Unit))
    (hemsp : OMeets (Oracle.priv isPriv) w p emsp
      (((evalMulShiftPairSpec w).withCost fun x _ =>
        Kemsp * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit))
    (hreb : OMeets (Oracle.priv isPriv) w p reb
      (((rebaseLimbsSpec w).withCost fun x _ => Kreb * (x.2.2.2.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalKeyZSpec w).withCost fun _ _ =>
        50 * Kw2l + 580 * Kemsp + 25 * Kreb + 25 * Kcp + 200).toOSpec Unit) := by
  sep_enter ⟨bWord, bk, q, isCase2, k1, k2, a1s, a2s, zs, tmps⟩
  set M := zs.length
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w := hwords_4 (List.ne_nil_of_length_pos (by omega))
  have ha1_w : pa1 + a1s.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have ha2_w : pa2 + a2s.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  have hbw_lt : bWord < w := by omega
  have hbk_lt : bk < w := by omega
  have hk1_lt_3bw : k1 < 2 ^ (3 * bWord) := lt_of_lt_of_le hwords_9 (Nat.pow_le_pow_right (by norm_num) h_10)
  have hk2_lt_3bw : k2 < 2 ^ (3 * bWord) := lt_of_lt_of_le hwords_10 (Nat.pow_le_pow_right (by norm_num) h_10)
  sep_step -- if isCase2 == 0
  · -- Case 1: `isCase2 = 0`
    obtain ⟨hq_le, ha1_lim, ha2_lim⟩ := h_17 hcond
    sep_apply dict_list_split pa1 (xs := a1s) (h := 6) (by omega)
    sep_apply dict_list_split pa2 (xs := a2s) (h := 6) (by omega)
    sep_apply dict_list_split ptmp (xs := tmps) (h := 3) (by omega)
    sep_apply dict_list_split (ptmp + 3) (xs := tmps.drop 3) (h := 3) (by simp; omega)
    sep_apply dict_list_split (ptmp + 3 + 3) (xs := (tmps.drop 3).drop 3) (h := 6) (by simp; omega)
    sep_apply dict_list_split (ptmp + 3 + 3 + 6) (xs := ((tmps.drop 3).drop 3).drop 6) (h := 24) (by simp; omega)
    have h6 : ptmp + 3 + 3 = ptmp + 6 := by omega
    have h12 : ptmp + 3 + 3 + 6 = ptmp + 12 := by omega
    rw [h6, h12]
    set t_rest := (((tmps.drop 3).drop 3).drop 6).drop 24
    have ht_rest_len : t_rest.length = 252 := by simp [t_rest]; omega
    sep_step; sep_step -- reassoc; w2l(k1, ptmp, 3, bWord)
    have hk1_w2l : k1 < 2 ^ (bWord * (tmps.take 3).length) →
        Nat.ofDigits (2 ^ bWord) (toLimbs bWord (tmps.take 3).length k1) = k1 := by assumption
    sep_step; sep_step -- reassoc; w2l(k2, ptmp + 3, 3, bWord)
    have hk2_w2l : k2 < 2 ^ (bWord * ((tmps.drop 3).take 3).length) →
        Nat.ofDigits (2 ^ bWord) (toLimbs bWord ((tmps.drop 3).take 3).length k2) = k2 := by assumption
    sep_step; sep_step -- reassoc; sh := 6 * bWord - q
    subst hsh
    have hsh_le : 6 * bWord - q ≤ 2 * (toLimbs bWord (tmps.take 3).length k1).length * bWord := by
      simp [length_toLimbs, h_4]
    sep_step; sep_step -- reassoc; emsp(...)
    have hres_len0 : res.length = 2 * (toLimbs bWord (tmps.take 3).length k1).length := by assumption
    have htmps'_len0 : tmps'.length = 8 * (toLimbs bWord (tmps.take 3).length k1).length := by assumption
    have hres_val0 : Nat.ofDigits (2 ^ bWord) res =
        ((Nat.ofDigits (2 ^ bWord) (a1s.take 6) *
            Nat.ofDigits (2 ^ bWord) (toLimbs bWord (tmps.take 3).length k1) +
          Nat.ofDigits (2 ^ bWord) (a2s.take 6) *
            Nat.ofDigits (2 ^ bWord) (toLimbs bWord ((tmps.drop 3).take 3).length k2)) %
            2 ^ (2 * ((toLimbs bWord (tmps.take 3).length k1).length * bWord))) /
          2 ^ (6 * bWord - q) := by assumption
    have hMbk_lt : M * bk < 2 ^ w := by
      have : M * bk ≤ 48 * bk := Nat.mul_le_mul_right bk (by omega)
      omega
    sep_step -- reb(ptmp + 6, pz, 6, bWord, M, bk)
    have hres_len : res.length = 6 := by simp [hres_len0, length_toLimbs, h_4]
    have htmps'_len : tmps'.length = 24 := by simp [htmps'_len0, length_toLimbs, h_4]
    have hres_val : Nat.ofDigits (2 ^ bWord) res = evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 := by
      rw [hres_val0]
      have hk1_len : (toLimbs bWord (tmps.take 3).length k1).length = 3 := by simp [length_toLimbs, h_4]
      have hk1_val : Nat.ofDigits (2 ^ bWord) (toLimbs bWord (tmps.take 3).length k1) = k1 := by
        apply hk1_w2l; simp [h_4]; exact lt_of_lt_of_le hk1_lt_3bw (by rw [mul_comm])
      have hk2_val : Nat.ofDigits (2 ^ bWord) (toLimbs bWord ((tmps.drop 3).take 3).length k2) = k2 := by
        apply hk2_w2l; simp [h_4]; exact lt_of_lt_of_le hk2_lt_3bw (by rw [mul_comm])
      rw [hk1_len, hk1_val, hk2_val]
      simp only [evalKeyZVal, hcond, ↓reduceIte, mulShiftPair]
      congr 2; omega
    have hz_lt : evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 < 2 ^ q :=
      evalKeyZVal_lt (fun _ => hq_le) (fun h => absurd hcond h)
    have hz_lt_bm : Nat.ofDigits (2 ^ bWord) res < 2 ^ (bk * M) :=
      lt_of_lt_of_le (by rw [hres_val]; exact hz_lt) (Nat.pow_le_pow_right (by norm_num) h_11)
    have hout_val : Nat.ofDigits (2 ^ bk) (toLimbs bk M (Nat.ofDigits (2 ^ bWord) res)) =
        evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 := by
      rw [ofDigits_toLimbs, Nat.mod_eq_of_lt hz_lt_bm, hres_val]
    sep_apply dict_list_join pa1 (xs := a1s.take 6) (ys := a1s.drop 6) (h := 6) (by simp; omega)
    sep_apply dict_list_join pa2 (xs := a2s.take 6) (ys := a2s.drop 6) (h := 6) (by simp; omega)
    rw [List.take_append_drop, List.take_append_drop]
    sep_apply dict_list_join (ptmp + 12) (xs := tmps') (ys := t_rest) (h := 24) htmps'_len
    sep_apply dict_list_join (ptmp + 6) (xs := res) (ys := tmps' ++ t_rest) (h := 6) hres_len
    sep_apply dict_list_join (ptmp + 3) (xs := toLimbs bWord ((tmps.drop 3).take 3).length k2)
      (ys := res ++ (tmps' ++ t_rest)) (h := 3) (by simp [length_toLimbs, h_4])
    sep_apply dict_list_join ptmp (xs := toLimbs bWord (tmps.take 3).length k1)
      (ys := toLimbs bWord ((tmps.drop 3).take 3).length k2 ++ (res ++ (tmps' ++ t_rest)))
      (h := 3) (by simp [length_toLimbs, h_4])
    sep_run
    · have h1 : (tmps.take 3).length = 3 := by simp [h_4]
      have h2 : ((tmps.drop 3).take 3).length = 3 := by simp [h_4]
      have hMz : zs.length = M := rfl
      rw [h1, h2, length_toLimbs, hMz]
      clear * - h h_1
      push_cast; nlinarith
    · rw [hout_val]; exact hz_lt
  · -- Case 2: `isCase2 = 1`
    have hcase1 : isCase2 = 1 := by omega
    obtain ⟨hq_gt, ha1_lim, ha2_lim⟩ := h_18 hcase1
    have hk1_lt_24bk : k1 < 2 ^ (24 * bk) :=
      lt_trans hk1_lt_3bw (Nat.pow_lt_pow_right (by norm_num) (by omega))
    have hk2_lt_24bk : k2 < 2 ^ (24 * bk) :=
      lt_trans hk2_lt_3bw (Nat.pow_lt_pow_right (by norm_num) (by omega))
    sep_apply dict_list_split ptmp (xs := tmps) (h := 24) (by omega)
    sep_apply dict_list_split (ptmp + 24) (xs := tmps.drop 24) (h := 24) (by simp; omega)
    sep_apply dict_list_split (ptmp + 24 + 24) (xs := (tmps.drop 24).drop 24) (h := 48) (by simp; omega)
    have h48 : ptmp + 24 + 24 = ptmp + 48 := by omega
    have h96 : ptmp + 24 + 24 + 48 = ptmp + 96 := by omega
    rw [h48, h96]
    sep_step; sep_step -- reassoc; w2l(k1, ptmp, 24, bk)
    have hk1_w2l : k1 < 2 ^ (bk * (tmps.take 24).length) →
        Nat.ofDigits (2 ^ bk) (toLimbs bk (tmps.take 24).length k1) = k1 := by assumption
    sep_step; sep_step -- reassoc; w2l(k2, ptmp + 24, 24, bk)
    have hk2_w2l : k2 < 2 ^ (bk * ((tmps.drop 24).take 24).length) →
        Nat.ofDigits (2 ^ bk) (toLimbs bk ((tmps.drop 24).take 24).length k2) = k2 := by assumption
    sep_step; sep_step -- reassoc; sh := 48 * bk - q
    subst hsh
    have hsh_le : 48 * bk - q ≤ 2 * (toLimbs bk (tmps.take 24).length k1).length * bk := by
      simp [length_toLimbs, h_4]
    sep_step; sep_step -- reassoc; emsp(...)
    have hres_len0 : res.length = 2 * (toLimbs bk (tmps.take 24).length k1).length := by assumption
    have htmps'_len0 : tmps'.length = 8 * (toLimbs bk (tmps.take 24).length k1).length := by assumption
    have hres_lim0 : Limbs bk res := by assumption
    have hres_val0 : Nat.ofDigits (2 ^ bk) res =
        ((Nat.ofDigits (2 ^ bk) a1s *
            Nat.ofDigits (2 ^ bk) (toLimbs bk (tmps.take 24).length k1) +
          Nat.ofDigits (2 ^ bk) a2s *
            Nat.ofDigits (2 ^ bk) (toLimbs bk ((tmps.drop 24).take 24).length k2)) %
            2 ^ (2 * ((toLimbs bk (tmps.take 24).length k1).length * bk))) /
          2 ^ (48 * bk - q) := by assumption
    have hres_len : res.length = 48 := by simp [hres_len0, length_toLimbs, h_4]
    have htmps'_len : tmps'.length = 192 := by simp [htmps'_len0, length_toLimbs, h_4]
    sep_apply dict_list_split (ptmp + 48) (xs := res) (h := M) (by omega)
    sep_step -- cp(ptmp + 48, pz, M)
    have hres_val : Nat.ofDigits (2 ^ bk) res = evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 := by
      rw [hres_val0]
      have hk1_len : (toLimbs bk (tmps.take 24).length k1).length = 24 := by simp [length_toLimbs, h_4]
      have hk1_val : Nat.ofDigits (2 ^ bk) (toLimbs bk (tmps.take 24).length k1) = k1 := by
        apply hk1_w2l; simp [h_4]; exact lt_of_lt_of_le hk1_lt_24bk (by rw [mul_comm])
      have hk2_val : Nat.ofDigits (2 ^ bk) (toLimbs bk ((tmps.drop 24).take 24).length k2) = k2 := by
        apply hk2_w2l; simp [h_4]; exact lt_of_lt_of_le hk2_lt_24bk (by rw [mul_comm])
      rw [hk1_len, hk1_val, hk2_val]
      simp only [evalKeyZVal, hcase1, one_ne_zero, ↓reduceIte, mulShiftPair]
      congr 2; omega
    have hz_lt : evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 < 2 ^ q :=
      evalKeyZVal_lt (fun h => absurd h (by omega)) (fun _ => by omega)
    have htakeM_val : Nat.ofDigits (2 ^ bk) (res.take M) = evalKeyZVal bWord bk q isCase2 a1s a2s k1 k2 := by
      have hlt_pow : Nat.ofDigits (2 ^ bk) res < (2 ^ bk) ^ M := by
        rw [hres_val, ← pow_mul]
        exact lt_of_lt_of_le hz_lt (Nat.pow_le_pow_right (by norm_num) h_11)
      rw [ofDigits_take_eq_of_lt (by omega) hlt_pow, hres_val]
    have htakeM_lim : Limbs bk (res.take M) := fun x hx => hres_lim0 x (List.mem_of_mem_take hx)
    sep_apply dict_list_join (ptmp + 48) (xs := res.take M) (ys := res.drop M) (h := M) (by simp; omega)
    rw [List.take_append_drop]
    sep_apply dict_list_join (ptmp + 48) (xs := res) (ys := tmps') (h := 48) hres_len
    sep_apply dict_list_join (ptmp + 24) (xs := toLimbs bk ((tmps.drop 24).take 24).length k2)
      (ys := res ++ tmps') (h := 24) (by simp [length_toLimbs, h_4])
    sep_apply dict_list_join ptmp (xs := toLimbs bk (tmps.take 24).length k1)
      (ys := toLimbs bk ((tmps.drop 24).take 24).length k2 ++ (res ++ tmps'))
      (h := 24) (by simp [length_toLimbs, h_4])
    sep_run
    have h1 : (tmps.take 24).length = 24 := by simp [h_4]
    have h2 : ((tmps.drop 24).take 24).length = 24 := by simp [h_4]
    have h4 : (res.take M).length = M := by simp; omega
    rw [h1, h2, length_toLimbs, h4]
    clear * - h h_1
    push_cast; nlinarith

theorem evalKeyZ_meetsPriv {w : ℕ} {p : Program} {f w2l emsp reb cp Kw2l Kemsp Kreb Kcp : ℕ}
    (hp : p.procs[f]? = some (evalKeyZ w2l emsp reb cp))
    (hw2l : MeetsPriv w p w2l ((wordToLimbsSpec w).withCost fun x _ => Kw2l * (x.2.2.length + 1)))
    (hemsp : MeetsPriv w p emsp ((evalMulShiftPairSpec w).withCost fun x _ =>
      Kemsp * (x.2.2.2.2.1.length ^ 2 + 1)))
    (hreb : MeetsPriv w p reb ((rebaseLimbsSpec w).withCost fun x _ => Kreb * (x.2.2.2.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    MeetsPriv w p f ((evalKeyZSpec w).withCost fun _ _ =>
      50 * Kw2l + 580 * Kemsp + 25 * Kreb + 25 * Kcp + 200) :=
  fun isPriv => evalKeyZ_omeets isPriv hp (hw2l isPriv) (hemsp isPriv) (hreb isPriv) (hcp isPriv)

theorem evalKeyZ_meets {w : ℕ} {p : Program} {f w2l emsp reb cp Kw2l Kemsp Kreb Kcp : ℕ}
    (hp : p.procs[f]? = some (evalKeyZ w2l emsp reb cp))
    (hw2l : Meets w p w2l ((wordToLimbsSpec w).withCost fun x _ => Kw2l * (x.2.2.length + 1)))
    (hemsp : Meets w p emsp ((evalMulShiftPairSpec w).withCost fun x _ =>
      Kemsp * (x.2.2.2.2.1.length ^ 2 + 1)))
    (hreb : Meets w p reb ((rebaseLimbsSpec w).withCost fun x _ => Kreb * (x.2.2.2.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1))) :
    Meets w p f ((evalKeyZSpec w).withCost fun _ _ =>
      50 * Kw2l + 580 * Kemsp + 25 * Kreb + 25 * Kcp + 200) :=
  meets_iff_omeets_none.mpr <|
    evalKeyZ_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hw2l)
      (meets_iff_omeets_none.mp hemsp) (meets_iff_omeets_none.mp hreb)
      (meets_iff_omeets_none.mp hcp)

theorem evalKeyZ_meetsPrivO {w : ℕ} {p : Program} {f w2l emsp reb cp : ℕ}
    (hp : p.procs[f]? = some (evalKeyZ w2l emsp reb cp))
    (hw2l : MeetsPrivO w p w2l (wordToLimbsSpec w) fun x _ => x.2.2.length + 1)
    (hemsp : MeetsPrivO w p emsp (evalMulShiftPairSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1)
    (hreb : MeetsPrivO w p reb (rebaseLimbsSpec w) fun x _ => x.2.2.2.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (evalKeyZSpec w) fun _ _ => 1 := by
  obtain ⟨Kw2l, hKw2l⟩ := hw2l
  obtain ⟨Kemsp, hKemsp⟩ := hemsp
  obtain ⟨Kreb, hKreb⟩ := hreb
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsPrivO.of_meetsPriv (evalKeyZ_meetsPriv hp hKw2l hKemsp hKreb hKcp)
    ⟨50 * Kw2l + 580 * Kemsp + 25 * Kreb + 25 * Kcp + 200, fun _ => by dsimp only; omega⟩

theorem evalKeyZ_meetsO {w : ℕ} {p : Program} {f w2l emsp reb cp : ℕ}
    (hp : p.procs[f]? = some (evalKeyZ w2l emsp reb cp))
    (hw2l : MeetsO w p w2l (wordToLimbsSpec w) fun x _ => x.2.2.length + 1)
    (hemsp : MeetsO w p emsp (evalMulShiftPairSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1)
    (hreb : MeetsO w p reb (rebaseLimbsSpec w) fun x _ => x.2.2.2.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (evalKeyZSpec w) fun _ _ => 1 := by
  obtain ⟨Kw2l, hKw2l⟩ := hw2l
  obtain ⟨Kemsp, hKemsp⟩ := hemsp
  obtain ⟨Kreb, hKreb⟩ := hreb
  obtain ⟨Kcp, hKcp⟩ := hcp
  exact MeetsO.of_meets (evalKeyZ_meets hp hKw2l hKemsp hKreb hKcp)
    ⟨50 * Kw2l + 580 * Kemsp + 25 * Kreb + 25 * Kcp + 200, fun _ => by dsimp only; omega⟩

/-! ### 2. `limbsModS` and `evalPolyBucket`: top-level bucket extraction (`O(1)`) -/

/-- Extract `Nat.ofDigits (2^bk) xs % 2^(logk + 1)` from the low 3 limbs of `xs`, assuming
`3 ≤ xs.length`, `1 ≤ bk`, and `2 * bk < logk + 1 < 3 * bk`. Runs in `O(1)` time. -/
wram_def limbsModS (px, bk, logk) {
  x0 := mem[px]
  x1 := mem[px + 1]
  x2 := mem[px + 2]
  r := logk + 1 - 2 * bk
  top := x2 % (1 <<< r)
  return x0 + (x1 <<< bk) + (top <<< (2 * bk))
}

def limbsModSSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (bk, logk, xs) args =>
    ⨆ (px : ℕ),
      ⌜args = [px, bk, logk] ∧ 3 ≤ xs.length ∧ Limbs bk xs ∧
        1 ≤ bk ∧ 2 * bk < logk + 1 ∧ logk + 1 < 3 * bk ∧ 2 ^ (logk + 1) < 2 ^ w⌝ *
      Assn.list px xs
  post := fun (bk, logk, xs) args v =>
    ⨆ (px : ℕ),
      ⌜args = [px, bk, logk] ∧ v = Nat.ofDigits (2 ^ bk) xs % 2 ^ (logk + 1)⌝ *
      Assn.list px xs

theorem limbsModS_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModS) :
    MeetsPriv w p f ((limbsModSSpec w).withCost fun _ _ => 60) := by
  intro isPriv
  sep_enter ⟨bk, logk, xs⟩
  sep_words
  have hxs_w : px + xs.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have hlogk1_lt_w : logk + 1 < w := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h_5
  have hlogk1_lt_2w : logk + 1 < 2 ^ w := lt_trans hlogk1_lt_w Nat.lt_two_pow_self
  have hr_pos : 1 ≤ logk + 1 - 2 * bk := by omega
  have hr_lt_bk : logk + 1 - 2 * bk < bk := by omega
  have h1w : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_two_pow) (by omega)
  have h2w : 2 < 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ (logk + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have h2bk_lt_w : 2 * bk < w := by omega
  have h2bk_pow : 2 ^ (2 * bk) < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) h2bk_lt_w
  have h2r_lt : 2 ^ (logk + 1 - 2 * bk) < 2 ^ w :=
    Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hx0 : xs[0]'(by omega) < 2 ^ bk := h_1 _ (List.getElem_mem (by omega))
  have hx1 : xs[1]'(by omega) < 2 ^ bk := h_1 _ (List.getElem_mem (by omega))
  have hx2 : xs[2]'(by omega) < 2 ^ bk := h_1 _ (List.getElem_mem (by omega))
  have htop_lt : xs[2]'(by omega) % 2 ^ (logk + 1 - 2 * bk) < 2 ^ (logk + 1 - 2 * bk) :=
    Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum1_lt : xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk < 2 ^ (2 * bk) := by
    have h1 : (xs[1]'(by omega) + 1) * 2 ^ bk ≤ 2 ^ bk * 2 ^ bk := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul, ← pow_add, show bk + bk = 2 * bk by ring] at h1
    omega
  have hsum2_lt : xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk +
      (xs[2]'(by omega) % 2 ^ (logk + 1 - 2 * bk)) * 2 ^ (2 * bk) < 2 ^ (logk + 1) := by
    have h1 : (xs[2]'(by omega) % 2 ^ (logk + 1 - 2 * bk) + 1) * 2 ^ (2 * bk) ≤
        2 ^ (logk + 1 - 2 * bk) * 2 ^ (2 * bk) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul, ← pow_add, show logk + 1 - 2 * bk + 2 * bk = logk + 1 by omega] at h1
    omega
  have hval_eq : xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk +
      (xs[2]'(by omega) % 2 ^ (logk + 1 - 2 * bk)) * 2 ^ (2 * bk) =
      Nat.ofDigits (2 ^ bk) xs % 2 ^ (logk + 1) := by
    have hxs3 : xs = xs[0]'(by omega) :: xs[1]'(by omega) :: xs[2]'(by omega) :: xs.drop 3 := by
      have h0 : xs = xs[0]'(by omega) :: xs.drop 1 := by
        simpa using List.drop_eq_getElem_cons (i := 0) (l := xs) (by omega)
      have h1 : xs.drop 1 = xs[1]'(by omega) :: xs.drop 2 :=
        List.drop_eq_getElem_cons (i := 1) (l := xs) (by omega)
      have h2 : xs.drop 2 = xs[2]'(by omega) :: xs.drop 3 :=
        List.drop_eq_getElem_cons (i := 2) (l := xs) (by omega)
      exact h0.trans (congrArg (xs[0]'(by omega) :: ·) (h1.trans (congrArg (xs[1]'(by omega) :: ·) h2)))
    set r := logk + 1 - 2 * bk
    have hpow_bk : 2 ^ bk = 2 ^ r * 2 ^ (bk - r) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
    have hpow_s : 2 ^ (logk + 1) = 2 ^ (2 * bk) * 2 ^ r := by
      rw [← pow_add]; congr 1; omega
    have hx2_div : xs[2]'(by omega) = 2 ^ r * (xs[2]'(by omega) / 2 ^ r) + xs[2]'(by omega) % 2 ^ r :=
      (Nat.div_add_mod _ _).symm
    set R := Nat.ofDigits (2 ^ bk) (xs.drop 3)
    have hdecomp : Nat.ofDigits (2 ^ bk) xs =
        (xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk + (xs[2]'(by omega) % 2 ^ r) * 2 ^ (2 * bk)) +
        2 ^ (logk + 1) * (xs[2]'(by omega) / 2 ^ r + 2 ^ (bk - r) * R) := by
      conv_lhs => rw [hxs3, Nat.ofDigits_cons, Nat.ofDigits_cons, Nat.ofDigits_cons]
      have h2b2 : 2 ^ bk * 2 ^ bk = 2 ^ (2 * bk) := by rw [← pow_add]; congr 1; ring
      have hinner : xs[2]'(by omega) + 2 ^ bk * R =
          (2 ^ r * (xs[2]'(by omega) / 2 ^ r) + xs[2]'(by omega) % 2 ^ r) +
          2 ^ r * 2 ^ (bk - r) * R := by
        rw [← hx2_div, ← hpow_bk]
      calc xs[0]'(by omega) + 2 ^ bk * (xs[1]'(by omega) + 2 ^ bk * (xs[2]'(by omega) + 2 ^ bk * R))
          = xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk +
              2 ^ (2 * bk) * (xs[2]'(by omega) + 2 ^ bk * R) := by
              rw [← h2b2]; ring
        _ = xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk +
              2 ^ (2 * bk) * ((2 ^ r * (xs[2]'(by omega) / 2 ^ r) + xs[2]'(by omega) % 2 ^ r) +
                2 ^ r * 2 ^ (bk - r) * R) := by rw [hinner]
        _ = (xs[0]'(by omega) + xs[1]'(by omega) * 2 ^ bk + (xs[2]'(by omega) % 2 ^ r) * 2 ^ (2 * bk)) +
              (2 ^ (2 * bk) * 2 ^ r) * (xs[2]'(by omega) / 2 ^ r + 2 ^ (bk - r) * R) := by
              ring
        _ = _ := by rw [← hpow_s]
    rw [hdecomp, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum2_lt]
  sep_run
  all_goals
    try (rw [htop, hr]; simp only [Nat.shiftLeft_eq, one_mul])
    try omega

theorem limbsModS_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModS) :
    Meets w p f ((limbsModSSpec w).withCost fun _ _ => 60) :=
  (limbsModS_meetsPriv hp).meets

theorem limbsModS_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModS) :
    MeetsPrivO w p f (limbsModSSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (limbsModS_meetsPriv hp) ⟨60, fun _ => by dsimp only; omega⟩

theorem limbsModS_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModS) :
    MeetsO w p f (limbsModSSpec w) fun _ _ => 1 :=
  (limbsModS_meetsPrivO hp).meetsO

/-- Evaluate a degree-`< d` polynomial mod `p` at `z` and reduce mod `s = 2^(logk + 1)`.
Returns `hornerVal p z (cs.map ofDigits) % 2^(logk + 1)` in `O(d * (M^2 + 1))` time. -/
wram_def evalPolyBucket (peval lmods : ℕ) (pcoeffs, pz, pp, pmu, pout, ptmp, d, M, bk, logk) {
  u := peval(pcoeffs, pz, pp, pmu, pout, ptmp, d, M, bk)
  bkt := lmods(pout, bk, logk)
  return bkt
}

def evalPolyBucketSpec (w : ℕ) :
    Spec (ℕ × ℕ × List (List ℕ) × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bk, logk, cs, zs, ps, mus, outs, tmps) args =>
    ⨆ (pcoeffs : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pout : ℕ) (ptmp : ℕ),
      ⌜args = [pcoeffs, pz, pp, pmu, pout, ptmp, cs.length, ps.length, bk, logk] ∧
        3 ≤ ps.length ∧ zs.length = ps.length ∧ mus.length = ps.length + 1 ∧
        outs.length = ps.length ∧ tmps.length = 8 * ps.length + 4 ∧
        (∀ c ∈ cs, c.length = ps.length ∧ Limbs bk c ∧
          Nat.ofDigits (2 ^ bk) c < Nat.ofDigits (2 ^ bk) ps) ∧
        Limbs bk zs ∧ Limbs bk ps ∧ Limbs bk mus ∧
        1 ≤ bk ∧ 2 * bk ≤ w ∧ 2 * bk < logk + 1 ∧ logk + 1 < 3 * bk ∧
        2 ^ (logk + 1) < 2 ^ w ∧
        (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) zs < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps⌝ *
      Assn.list pcoeffs (coeffTable cs) * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pout outs * Assn.list ptmp tmps
  post := fun (bk, logk, cs, zs, ps, mus, _, _) args v =>
    ⨆ (pcoeffs : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pout : ℕ) (ptmp : ℕ)
      (outs' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pcoeffs, pz, pp, pmu, pout, ptmp, cs.length, ps.length, bk, logk] ∧
        outs'.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧
        v = hornerVal (Nat.ofDigits (2 ^ bk) ps) (Nat.ofDigits (2 ^ bk) zs)
              (cs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)⌝ *
      Assn.list pcoeffs (coeffTable cs) * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pout outs' * Assn.list ptmp tmps'

private theorem evalPolyBucket_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f peval lmods Kpeval Klmods : ℕ}
    (hp : p.procs[f]? = some (evalPolyBucket peval lmods))
    (hpeval : OMeets (Oracle.priv isPriv) w p peval
      (((polyEvalModSpec w).withCost fun x _ =>
        Kpeval * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))).toOSpec Unit))
    (hlmods : OMeets (Oracle.priv isPriv) w p lmods
      (((limbsModSSpec w).withCost fun _ _ => Klmods).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalPolyBucketSpec w).withCost fun x _ =>
        (Kpeval + Klmods + 40) * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))).toOSpec Unit) := by
  sep_enter ⟨bk, logk, cs, zs, ps, mus, outs, tmps⟩
  sep_step -- peval(...)
  sep_step -- lmods(...)
  sep_run

theorem evalPolyBucket_meetsPriv {w : ℕ} {p : Program} {f peval lmods Kpeval Klmods : ℕ}
    (hp : p.procs[f]? = some (evalPolyBucket peval lmods))
    (hpeval : MeetsPriv w p peval ((polyEvalModSpec w).withCost fun x _ =>
      Kpeval * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))
    (hlmods : MeetsPriv w p lmods ((limbsModSSpec w).withCost fun _ _ => Klmods)) :
    MeetsPriv w p f ((evalPolyBucketSpec w).withCost fun x _ =>
      (Kpeval + Klmods + 40) * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))) :=
  fun isPriv => evalPolyBucket_omeets isPriv hp (hpeval isPriv) (hlmods isPriv)

theorem evalPolyBucket_meets {w : ℕ} {p : Program} {f peval lmods Kpeval Klmods : ℕ}
    (hp : p.procs[f]? = some (evalPolyBucket peval lmods))
    (hpeval : Meets w p peval ((polyEvalModSpec w).withCost fun x _ =>
      Kpeval * ((x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))))
    (hlmods : Meets w p lmods ((limbsModSSpec w).withCost fun _ _ => Klmods)) :
    Meets w p f ((evalPolyBucketSpec w).withCost fun x _ =>
      (Kpeval + Klmods + 40) * ((x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1))) :=
  meets_iff_omeets_none.mpr <|
    evalPolyBucket_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hpeval)
      (meets_iff_omeets_none.mp hlmods)

theorem evalPolyBucket_meetsPrivO {w : ℕ} {p : Program} {f peval lmods : ℕ}
    (hp : p.procs[f]? = some (evalPolyBucket peval lmods))
    (hpeval : MeetsPrivO w p peval (polyEvalModSpec w) fun x _ =>
      (x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))
    (hlmods : MeetsPrivO w p lmods (limbsModSSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kpeval, hKpeval⟩ := hpeval
  obtain ⟨Klmods, hKlmods⟩ := hlmods
  exact MeetsPrivO.of_meetsPriv (evalPolyBucket_meetsPriv hp hKpeval hKlmods)
    ⟨Kpeval + Klmods + 40, fun _ => by dsimp only; nlinarith⟩

theorem evalPolyBucket_meetsO {w : ℕ} {p : Program} {f peval lmods : ℕ}
    (hp : p.procs[f]? = some (evalPolyBucket peval lmods))
    (hpeval : MeetsO w p peval (polyEvalModSpec w) fun x _ =>
      (x.2.1.length + 1) * (x.2.2.2.1.length ^ 2 + 1))
    (hlmods : MeetsO w p lmods (limbsModSSpec w) fun _ _ => 1) :
    MeetsO w p f (evalPolyBucketSpec w) fun x _ =>
      (x.2.2.1.length + 1) * (x.2.2.2.2.1.length ^ 2 + 1) := by
  obtain ⟨Kpeval, hKpeval⟩ := hpeval
  obtain ⟨Klmods, hKlmods⟩ := hlmods
  exact MeetsO.of_meets (evalPolyBucket_meets hp hKpeval hKlmods)
    ⟨Kpeval + Klmods + 40, fun _ => by dsimp only; nlinarith⟩

/-! ### 3. `evalSecSlot` and overflow-freedom for secondary tables -/

/-- For every `k ≥ K0 = 4096` and secondary-table capacity `cap ≤ 2 * dictMaxBucket k`,
`(4 * cap^2) * 2^(bk - bk / 2) < dictMemSize k`, guaranteeing `limbsModWord` never overflows
whenever `dictMemSize k < 2 ^ w`. -/
theorem limbsModWord_sec_no_overflow {k cap : ℕ} (hk : K0 ≤ k)
    (hcap : cap ≤ 2 * dictMaxBucket k) :
    (4 * cap ^ 2) * 2 ^ (dictBk k - dictBk k / 2) < dictMemSize k := by
  set r := Nat.sqrt (Nat.sqrt k)
  have hr8 : 8 ≤ r := dictSqrt4_ge hk
  have hr4 : r ^ 4 ≤ k := by
    have h1 : r ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt k)
    have h2 : (Nat.sqrt k) ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ k := h2
  have hcap_le : cap ≤ 20 * (r + 1) := by
    unfold dictMaxBucket at hcap; omega
  have h8r : 8 * (r + 1) ≤ 9 * r := by omega
  have hsz_le : 4 * cap ^ 2 ≤ 2025 * r ^ 2 := by
    have h1 : 4 * cap ^ 2 ≤ 1600 * (r + 1) ^ 2 := by nlinarith
    have h2 : 64 * (r + 1) ^ 2 ≤ 81 * r ^ 2 := by nlinarith
    omega
  set bHi := dictBk k - dictBk k / 2
  have hbHi4 : 4 * bHi ≤ dictLogK k + 2 := by
    unfold bHi dictBk; omega
  have h2bHi4 : (2 ^ bHi) ^ 4 ≤ 4 * k := by
    rw [← pow_mul, mul_comm]
    calc 2 ^ (4 * bHi) ≤ 2 ^ (dictLogK k + 2) := Nat.pow_le_pow_right (by norm_num) hbHi4
      _ = 4 * 2 ^ dictLogK k := by rw [pow_add]; ring
      _ ≤ 4 * k := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 (by unfold K0 at hk; omega))
  -- Compare 4th powers: `((4 * cap^2) * 2^bHi)^4 ≤ 4 * 2025^4 * k^3 < (700 * k)^4`.
  have hpow4 : ((4 * cap ^ 2) * 2 ^ bHi) ^ 4 < (dictMemSize k) ^ 4 := by
    have hA : (4 * cap ^ 2) ^ 4 ≤ 2025 ^ 4 * k ^ 2 := by
      calc (4 * cap ^ 2) ^ 4 ≤ (2025 * r ^ 2) ^ 4 := Nat.pow_le_pow_left hsz_le 4
        _ = 2025 ^ 4 * (r ^ 4) ^ 2 := by ring
        _ ≤ 2025 ^ 4 * k ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr4 2)
    have hB : ((4 * cap ^ 2) * 2 ^ bHi) ^ 4 ≤ 4 * 2025 ^ 4 * k ^ 3 := by
      rw [mul_pow]
      calc (4 * cap ^ 2) ^ 4 * (2 ^ bHi) ^ 4
          ≤ (2025 ^ 4 * k ^ 2) * (4 * k) := Nat.mul_le_mul hA h2bHi4
        _ = 4 * 2025 ^ 4 * k ^ 3 := by ring
    have hC : 4 * 2025 ^ 4 * k ^ 3 < (700 * k) ^ 4 := by
      have hk4096 : 4096 ≤ k := hk
      have hconst : 4 * 2025 ^ 4 < 700 ^ 4 * 4096 := by norm_num
      have hk3_pos : 0 < k ^ 3 := by positivity
      calc 4 * 2025 ^ 4 * k ^ 3
          < (700 ^ 4 * 4096) * k ^ 3 := Nat.mul_lt_mul_of_pos_right hconst hk3_pos
        _ ≤ (700 ^ 4 * k) * k ^ 3 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hk4096)
        _ = (700 * k) ^ 4 := by ring
    have hD : (700 * k) ^ 4 ≤ (dictMemSize k) ^ 4 :=
      Nat.pow_le_pow_left (by unfold dictMemSize; omega) 4
    omega
  by_contra hge
  have := Nat.pow_le_pow_left (not_lt.mp hge) 4
  omega

/-- Pure secondary-table slot function `((g1 * z + g2) % p) % (4 * cap^2)`. -/
def secSlotVal (p g1 g2 z cap : ℕ) : ℕ :=
  ((g1 * z + g2) % p) % (4 * cap ^ 2)

/-- Compute `secSlotVal p g1 g2 z cap = ((g1 * z + g2) % p) % (4 * cap^2)` into return value,
leaving `pg1, pg2, pz, pp, pmu` untouched. Runs in `O(M^2 + 1)` time. -/
wram_def evalSecSlot (cp hstep lmodw : ℕ) (pg1, pg2, pz, pp, pmu, pout, ptmp, M, bk, cap) {
  u := cp(pg1, pout, M)
  u := hstep(pout, pz, pg2, pp, pmu, ptmp, M, bk)
  sz := 4 * cap * cap
  slot := lmodw(pout, M, bk, sz)
  return slot
}

def evalSecSlotSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bk, cap, g1s, g2s, zs, ps, mus, outs, tmps) args =>
    ⨆ (pg1 : ℕ) (pg2 : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pout : ℕ) (ptmp : ℕ),
      ⌜args = [pg1, pg2, pz, pp, pmu, pout, ptmp, ps.length, bk, cap] ∧
        1 ≤ ps.length ∧ g1s.length = ps.length ∧ g2s.length = ps.length ∧
        zs.length = ps.length ∧ mus.length = ps.length + 1 ∧ outs.length = ps.length ∧
        tmps.length = 8 * ps.length + 4 ∧
        Limbs bk g1s ∧ Limbs bk g2s ∧ Limbs bk zs ∧ Limbs bk ps ∧ Limbs bk mus ∧
        1 ≤ bk ∧ 2 * bk ≤ w ∧ 1 ≤ cap ∧
        (4 * cap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
        (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) g1s < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) g2s < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) zs < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps⌝ *
      Assn.list pg1 g1s * Assn.list pg2 g2s * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pout outs * Assn.list ptmp tmps
  post := fun (bk, cap, g1s, g2s, zs, ps, mus, _, _) args v =>
    ⨆ (pg1 : ℕ) (pg2 : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pout : ℕ) (ptmp : ℕ)
      (outs' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pg1, pg2, pz, pp, pmu, pout, ptmp, ps.length, bk, cap] ∧
        outs'.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧
        v = secSlotVal (Nat.ofDigits (2 ^ bk) ps) (Nat.ofDigits (2 ^ bk) g1s)
              (Nat.ofDigits (2 ^ bk) g2s) (Nat.ofDigits (2 ^ bk) zs) cap⌝ *
      Assn.list pg1 g1s * Assn.list pg2 g2s * Assn.list pz zs * Assn.list pp ps *
      Assn.list pmu mus * Assn.list pout outs' * Assn.list ptmp tmps'

private theorem evalSecSlot_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f cp hstep lmodw Kcp Khs Klmod : ℕ}
    (hp : p.procs[f]? = some (evalSecSlot cp hstep lmodw))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hhs : OMeets (Oracle.priv isPriv) w p hstep
      (((hornerStepSpec w).withCost fun x _ =>
        Khs * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit))
    (hlm : OMeets (Oracle.priv isPriv) w p lmodw
      (((limbsModWordSpec w).withCost fun x _ => Klmod * (x.2.2.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((evalSecSlotSpec w).withCost fun x _ =>
        (2 * Kcp + Khs + 2 * Klmod + 60) * (x.2.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨bk, cap, g1s, g2s, zs, ps, mus, outs, tmps⟩
  set M := ps.length
  have h2bHi_pos : 1 ≤ 2 ^ (bk - bk / 2) := Nat.one_le_two_pow
  have h4cap2_lt : 4 * cap ^ 2 < 2 ^ w := by
    have : (4 * cap ^ 2) * 1 ≤ (4 * cap ^ 2) * 2 ^ (bk - bk / 2) := Nat.mul_le_mul_left _ h2bHi_pos
    omega
  have h4cap_lt : 4 * cap < 2 ^ w := by
    have : 4 * cap ≤ 4 * cap ^ 2 := by nlinarith
    omega
  have h4_lt : 4 < 2 ^ w := by omega
  have hsz_eq : 4 * cap * cap = 4 * cap ^ 2 := by ring
  have h4cap2_pos : 1 ≤ 4 * cap ^ 2 := by nlinarith
  sep_step -- cp(pg1, pout, M)
  sep_step -- hstep(pout, pz, pg2, pp, pmu, ptmp, M, bk)
  have hacc'_len : acc'.length = M := by assumption
  have hacc'_val : Nat.ofDigits (2 ^ bk) acc' =
      (Nat.ofDigits (2 ^ bk) g1s * Nat.ofDigits (2 ^ bk) zs + Nat.ofDigits (2 ^ bk) g2s) %
        Nat.ofDigits (2 ^ bk) ps := by assumption
  sep_step -- sz := 4 * cap * cap
  rw [hsz_eq] at hsz
  subst hsz
  sep_step -- slot := lmodw(pout, M, bk, sz)
  sep_run
  · have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
    have hM_eq : ps.length = M := rfl
    rw [h_1, hacc'_len, hM_eq]
    clear * - h hM2
    push_cast; nlinarith
  · rw [hslot, hacc'_val]; rfl

theorem evalSecSlot_meetsPriv {w : ℕ} {p : Program} {f cp hstep lmodw Kcp Khs Klmod : ℕ}
    (hp : p.procs[f]? = some (evalSecSlot cp hstep lmodw))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hhs : MeetsPriv w p hstep ((hornerStepSpec w).withCost fun x _ =>
      Khs * (x.2.2.2.2.1.length ^ 2 + 1)))
    (hlm : MeetsPriv w p lmodw ((limbsModWordSpec w).withCost fun x _ => Klmod * (x.2.2.length + 1))) :
    MeetsPriv w p f ((evalSecSlotSpec w).withCost fun x _ =>
      (2 * Kcp + Khs + 2 * Klmod + 60) * (x.2.2.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => evalSecSlot_omeets isPriv hp (hcp isPriv) (hhs isPriv) (hlm isPriv)

theorem evalSecSlot_meets {w : ℕ} {p : Program} {f cp hstep lmodw Kcp Khs Klmod : ℕ}
    (hp : p.procs[f]? = some (evalSecSlot cp hstep lmodw))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hhs : Meets w p hstep ((hornerStepSpec w).withCost fun x _ =>
      Khs * (x.2.2.2.2.1.length ^ 2 + 1)))
    (hlm : Meets w p lmodw ((limbsModWordSpec w).withCost fun x _ => Klmod * (x.2.2.length + 1))) :
    Meets w p f ((evalSecSlotSpec w).withCost fun x _ =>
      (2 * Kcp + Khs + 2 * Klmod + 60) * (x.2.2.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    evalSecSlot_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcp)
      (meets_iff_omeets_none.mp hhs) (meets_iff_omeets_none.mp hlm)

theorem evalSecSlot_meetsPrivO {w : ℕ} {p : Program} {f cp hstep lmodw : ℕ}
    (hp : p.procs[f]? = some (evalSecSlot cp hstep lmodw))
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hhs : MeetsPrivO w p hstep (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1)
    (hlm : MeetsPrivO w p lmodw (limbsModWordSpec w) fun x _ => x.2.2.length + 1) :
    MeetsPrivO w p f (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Khs, hKhs⟩ := hhs
  obtain ⟨Klmod, hKlmod⟩ := hlm
  exact MeetsPrivO.of_meetsPriv (evalSecSlot_meetsPriv hp hKcp hKhs hKlmod)
    ⟨2 * Kcp + Khs + 2 * Klmod + 60, fun _ => le_rfl⟩

theorem evalSecSlot_meetsO {w : ℕ} {p : Program} {f cp hstep lmodw : ℕ}
    (hp : p.procs[f]? = some (evalSecSlot cp hstep lmodw))
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hhs : MeetsO w p hstep (hornerStepSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1)
    (hlm : MeetsO w p lmodw (limbsModWordSpec w) fun x _ => x.2.2.length + 1) :
    MeetsO w p f (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Khs, hKhs⟩ := hhs
  obtain ⟨Klmod, hKlmod⟩ := hlm
  exact MeetsO.of_meets (evalSecSlot_meets hp hKcp hKhs hKlmod)
    ⟨2 * Kcp + Khs + 2 * Klmod + 60, fun _ => le_rfl⟩

/-! ### 4. `pickSecParams`: draw `(g1, g2)` in `PICK_G` (`O(M^2 + 1)`) -/

/-- Draw two `(q + 6)`-bit random values via `randBits` and reduce each modulo `p` via
`barrettReduce` into `pg1` and `pg2` (`M` limbs each), using `(8 * M + 4)`-word scratch `ptmp`.
Runs in `O(M^2 + 1)` time. -/
wram_def pickSecParams (rl bar : ℕ) (pg1, pg2, pp, pmu, ptmp, M, bk, q) {
  m2 := M + M
  tbar := ptmp + m2
  u := rl(ptmp, m2, bk, q + 6)
  u := bar(ptmp, pp, pmu, pg1, tbar, M, bk)
  u := rl(ptmp, m2, bk, q + 6)
  u := bar(ptmp, pp, pmu, pg2, tbar, M, bk)
  return 0
}

def pickSecParamsSpec (w : ℕ) :
    Spec (ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bk, q, g1s, g2s, ps, mus, tmps) args =>
    ⨆ (pg1 : ℕ) (pg2 : ℕ) (pp : ℕ) (pmu : ℕ) (ptmp : ℕ),
      ⌜args = [pg1, pg2, pp, pmu, ptmp, ps.length, bk, q] ∧
        1 ≤ ps.length ∧ g1s.length = ps.length ∧ g2s.length = ps.length ∧
        mus.length = ps.length + 1 ∧ tmps.length = 8 * ps.length + 4 ∧
        Limbs bk ps ∧ Limbs bk mus ∧ 1 ≤ bk ∧ 2 * bk ≤ w ∧
        q + 6 ≤ bk * (2 * ps.length) ∧ bk * (2 * ps.length) < 2 ^ w ∧
        (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps⌝ *
      Assn.list pg1 g1s * Assn.list pg2 g2s * Assn.list pp ps * Assn.list pmu mus *
      Assn.list ptmp tmps
  post := fun (bk, q, _, _, ps, mus, _) args v =>
    ⨆ (pg1 : ℕ) (pg2 : ℕ) (pp : ℕ) (pmu : ℕ) (ptmp : ℕ)
      (g1s' : List ℕ) (g2s' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pg1, pg2, pp, pmu, ptmp, ps.length, bk, q] ∧ v = 0 ∧
        g1s'.length = ps.length ∧ g2s'.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧
        Limbs bk g1s' ∧ Limbs bk g2s' ∧
        Nat.ofDigits (2 ^ bk) g1s' < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) g2s' < Nat.ofDigits (2 ^ bk) ps⌝ *
      Assn.list pg1 g1s' * Assn.list pg2 g2s' * Assn.list pp ps * Assn.list pmu mus *
      Assn.list ptmp tmps'

private theorem pickSecParams_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f rl bar Krl Kbar : ℕ}
    (hp : p.procs[f]? = some (pickSecParams rl bar))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)).toOSpec Unit))
    (hbar : OMeets (Oracle.priv isPriv) w p bar
      (((barrettReduceSpec w).withCost fun x _ =>
        Kbar * (x.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((pickSecParamsSpec w).withCost fun x _ =>
        (6 * Krl + 2 * Kbar + 80) * (x.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨bk, q, g1s, g2s, ps, mus, tmps⟩
  set M := ps.length
  have hbw : bk < w := by omega
  have hq6_lt : q + 6 < 2 ^ w := by omega
  have hP_pos : 0 < Nat.ofDigits (2 ^ bk) ps := lt_of_le_of_lt (Nat.zero_le _) h_11
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w := hwords_5 (List.ne_nil_of_length_pos (by omega))
  sep_step -- m2 := M + M
  sep_step -- tbar := ptmp + m2
  sep_apply dict_list_split ptmp (xs := tmps) (h := 2 * M) (by omega)
  have ht1_len : (tmps.take (2 * M)).length = 2 * M := by simp; omega
  have hq6_bm : q + 6 ≤ bk * (tmps.take (2 * M)).length := by rw [ht1_len]; exact h_9
  have hbm_lt : bk * (tmps.take (2 * M)).length < 2 ^ w := by rw [ht1_len]; exact h_10
  sep_step -- rl(ptmp, m2, bk, q + 6)
  have hxs_len0 : xs.length = (tmps.take (2 * M)).length := by assumption
  sep_step -- bar(ptmp, pp, pmu, pg1, tbar, M, bk)
  have hres_val : Nat.ofDigits (2 ^ bk) res = Nat.ofDigits (2 ^ bk) xs % Nat.ofDigits (2 ^ bk) ps := by assumption
  have hxs_len : xs.length = 2 * M := by rw [hxs_len0, ht1_len]
  have hq6_bm2 : q + 6 ≤ bk * xs.length := by rw [hxs_len]; exact h_9
  have hbm_lt2 : bk * xs.length < 2 ^ w := by rw [hxs_len]; exact h_10
  sep_step -- rl(ptmp, m2, bk, q + 6)
  have hxs1_len0 : xs_1.length = xs.length := by assumption
  sep_step -- bar(ptmp, pp, pmu, pg2, tbar, M, bk)
  have hres1_val : Nat.ofDigits (2 ^ bk) res_1 = Nat.ofDigits (2 ^ bk) xs_1 % Nat.ofDigits (2 ^ bk) ps := by assumption
  have hxs1_len : xs_1.length = 2 * M := by rw [hxs1_len0, hxs_len]
  sep_apply dict_list_join ptmp (xs := xs_1) (ys := tmps'_1) (h := 2 * M) hxs1_len
  sep_run
  · have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by norm_num) M
    have hM_eq : ps.length = M := rfl
    rw [ht1_len, hxs_len, hM_eq]
    clear * - h hM2
    push_cast; nlinarith
  · rw [hres_val]; exact Nat.mod_lt _ hP_pos
  · rw [hres1_val]; exact Nat.mod_lt _ hP_pos

theorem pickSecParams_meetsPriv {w : ℕ} {p : Program} {f rl bar Krl Kbar : ℕ}
    (hp : p.procs[f]? = some (pickSecParams rl bar))
    (hrl : MeetsPriv w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hbar : MeetsPriv w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((pickSecParamsSpec w).withCost fun x _ =>
      (6 * Krl + 2 * Kbar + 80) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => pickSecParams_omeets isPriv hp (hrl isPriv) (hbar isPriv)

theorem pickSecParams_meets {w : ℕ} {p : Program} {f rl bar Krl Kbar : ℕ}
    (hp : p.procs[f]? = some (pickSecParams rl bar))
    (hrl : Meets w p rl ((randBitsSpec w).withCost fun x _ => Krl * (x.2.2.length + 1)))
    (hbar : Meets w p bar ((barrettReduceSpec w).withCost fun x _ =>
      Kbar * (x.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((pickSecParamsSpec w).withCost fun x _ =>
      (6 * Krl + 2 * Kbar + 80) * (x.2.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <|
    pickSecParams_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hrl)
      (meets_iff_omeets_none.mp hbar)

theorem pickSecParams_meetsPrivO {w : ℕ} {p : Program} {f rl bar : ℕ}
    (hp : p.procs[f]? = some (pickSecParams rl bar))
    (hrl : MeetsPrivO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hbar : MeetsPrivO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (pickSecParamsSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsPrivO.of_meetsPriv (pickSecParams_meetsPriv hp hKrl hKbar)
    ⟨6 * Krl + 2 * Kbar + 80, fun _ => le_rfl⟩

theorem pickSecParams_meetsO {w : ℕ} {p : Program} {f rl bar : ℕ}
    (hp : p.procs[f]? = some (pickSecParams rl bar))
    (hrl : MeetsO w p rl (randBitsSpec w) fun x _ => x.2.2.length + 1)
    (hbar : MeetsO w p bar (barrettReduceSpec w) fun x _ => x.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (pickSecParamsSpec w) fun x _ => x.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  obtain ⟨Kbar, hKbar⟩ := hbar
  exact MeetsO.of_meets (pickSecParams_meets hp hKrl hKbar)
    ⟨6 * Krl + 2 * Kbar + 80, fun _ => le_rfl⟩

/-- Module packaging hash-evaluation and secondary-rehashing kernels (callers before callees). -/
def dictRehashMod : Module String :=
  ⟨[("evalKeyZ", fun idx => evalKeyZ (idx "wordToLimbs") (idx "evalMulShiftPair")
      (idx "rebaseLimbs") (idx "copy")),
    ("evalPolyBucket", fun idx => evalPolyBucket (idx "polyEvalMod") (idx "limbsModS")),
    ("limbsModS", fun _ => limbsModS),
    ("evalSecSlot", fun idx => evalSecSlot (idx "copy") (idx "hornerStepClean")
      (idx "limbsModWord")),
    ("pickSecParams", fun idx => pickSecParams (idx "randBits") (idx "barrettReduce"))]⟩

end Vizing.Dict
