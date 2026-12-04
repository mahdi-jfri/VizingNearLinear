module

public import WordRAM.Std.LimbsDiv
public import Vizing.Dict.ProgArith
import Mathlib.Tactic

/-!
# WordRAM multi-precision utility procedures for the dynamic dictionary

Non-recursive WordRAM procedures used by prime finding, hashing, and secondary tables:
1. `limbsIsOne`: test whether an `M`-limb number equals `1` (`O(M)`).
2. `limbsModWord`: compute `ofDigits (2 ^ b) xs % cap` using two half-limbs per limb (`O(M)`).
3. `rebaseLimbs`: convert `mSrc` limbs of `bSrc` bits to `mDst` limbs of `bDst ≤ bSrc` bits
   in `O(mDst)` time (at most two source limbs per output limb).
4. `computeBarrettMu`: compute `μ = (2 ^ b) ^ (2 * M) / p` into `M + 1` limbs via `limbsDivMod`
   in `O(b * M^2)` time.
-/

@[expose] public section

namespace Vizing.Dict

open WordRAM WordRAM.Sep WordRAM.Std

/-! ### 1. `limbsIsOne`: test equality with `1` -/

/-- Return `1` iff the `M`-limb number at `pa` (`M ≥ 1`) represents `1`, else `0`. -/
wram_def limbsIsOne (pa, M) {
  r := 1
  x := mem[pa]
  if x == 1 {
    u := 0
  } else {
    r := 0
  }
  i := 1
  while i < M {
    if mem[pa + i] {
      r := 0
    }
    i := i + 1
  }
  return r
}

def limbsIsOneSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (b, xs) args =>
    ⨆ (pa : ℕ),
      ⌜args = [pa, xs.length] ∧ 1 ≤ xs.length ∧ Limbs b xs ∧ 1 ≤ b ∧ 1 < 2 ^ w⌝ *
      Assn.list pa xs
  post := fun (b, xs) args v =>
    ⨆ (pa : ℕ),
      ⌜args = [pa, xs.length] ∧ v = if Nat.ofDigits (2 ^ b) xs = 1 then 1 else 0⌝ *
      Assn.list pa xs

private lemma ofDigits_take_eq_one_iff {b : ℕ} {xs : List ℕ} (hb : 1 ≤ b) (_hxs : Limbs b xs)
    {i : ℕ} (hi1 : 1 ≤ i) (hi : i ≤ xs.length) :
    Nat.ofDigits (2 ^ b) (xs.take i) = 1 ↔
      xs[0]'(by omega) = 1 ∧ ∀ j (hj : j < i), 1 ≤ j → xs[j]'(lt_of_lt_of_le hj hi) = 0 := by
  induction i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk
      have htake : xs.take 1 = [xs[0]'(by omega)] := by
        cases xs with
        | nil => simp at hi
        | cons x rest => simp
      rw [htake, Nat.ofDigits_singleton]
      constructor
      · intro h; exact ⟨h, fun j hj hj1 => by omega⟩
      · intro ⟨h0, _⟩; exact h0
    · have hk1 : 1 ≤ k := by omega
      have hkt : k < xs.length := by omega
      rw [ofDigits_take_succ (2 ^ b) hkt, List.getD_eq_getElem xs 0 hkt]
      have h2b : 2 ≤ 2 ^ b := two_le_pow hb
      have hpow : 2 ≤ (2 ^ b) ^ k :=
        le_trans h2b (Nat.le_self_pow (by omega) (2 ^ b))
      constructor
      · intro heq
        have hxk : xs[k]'hkt = 0 := by
          by_contra hne
          have h1 : 1 ≤ xs[k]'hkt := by omega
          have h2 : 2 ≤ (2 ^ b) ^ k * xs[k]'hkt := by nlinarith
          omega
        rw [hxk, mul_zero, add_zero] at heq
        obtain ⟨h0, hall⟩ := (ih hk1 (by omega)).mp heq
        refine ⟨h0, fun j hj hj1 => ?_⟩
        by_cases hjk : j = k
        · subst hjk; exact hxk
        · exact hall j (by omega) hj1
      · rintro ⟨h0, hall⟩
        have hxk : xs[k]'hkt = 0 := hall k (by omega) hk1
        rw [hxk, mul_zero, add_zero]
        exact (ih hk1 (by omega)).mpr ⟨h0, fun j hj hj1 => hall j (by omega) hj1⟩

theorem limbsIsOne_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsIsOne) :
    MeetsPriv w p f ((limbsIsOneSpec w).withCost fun x _ => 40 * x.2.length + 40) := by
  intro isPriv
  sep_enter ⟨b, xs⟩
  have h1w : 1 < 2 ^ w := h_3
  sep_step -- r := 1
  sep_step -- x := mem[pa]
  sep_step -- if x == 1
  · -- xs[0] = 1
    sep_step -- u := 0
    sep_step -- i := 1
    sep_while (fun q : ℕ × ℕ =>
      (⟨[pa, xs.length, q.2, xs[0], 0, q.1], (),
        1 ≤ q.1 ∧ q.1 ≤ xs.length ∧
          q.2 = (if Nat.ofDigits (2 ^ b) (xs.take q.1) = 1 then 1 else 0),
        35 * (xs.length - q.1) + 10,
        [Assn.list pa xs]⟩ : OSInv Unit))
      (fun q => xs.length - q.1) from (1, 1) with ⟨i, rv⟩
    · have hi : i < xs.length := by omega
      have hsucc := ofDigits_take_eq_one_iff h_2 h_1 (i := i + 1) (by omega) (by omega)
      have hcur := ofDigits_take_eq_one_iff h_2 h_1 (i := i) hinv (by omega)
      sep_step -- if mem[pa + i]
      · -- mem[pa + i] ≠ 0
        have hneq1 : Nat.ofDigits (2 ^ b) (xs.take (i + 1)) ≠ 1 := by
          intro h1
          have := (hsucc.mp h1).2 i (by omega) hinv
          omega
        sep_run
        simp [hneq1]
      · -- mem[pa + i] = 0
        have heq_iff : Nat.ofDigits (2 ^ b) (xs.take (i + 1)) = 1 ↔
            Nat.ofDigits (2 ^ b) (xs.take i) = 1 := by
          rw [hsucc, hcur]
          constructor
          · rintro ⟨h0, hall⟩; exact ⟨h0, fun j hj hj1 => hall j (by omega) hj1⟩
          · rintro ⟨h0, hall⟩
            refine ⟨h0, fun j hj hj1 => ?_⟩
            by_cases hji : j = i
            · subst hji; exact hcond_2
            · exact hall j (by omega) hj1
        sep_run
        simp [hinv_2, heq_iff]
    · have hi_eq : i = xs.length := by omega
      rw [hi_eq, List.take_length] at hinv_2
      sep_run
    · have h1 := (ofDigits_take_eq_one_iff h_2 h_1 (i := 1) le_rfl h).mpr
        ⟨hcond, fun j hj hj1 => by omega⟩
      simp [h1]
  · -- xs[0] ≠ 1
    sep_step -- r := 0
    sep_step -- i := 1
    sep_while (fun q : ℕ × ℕ =>
      (⟨[pa, xs.length, q.2, xs[0], 0, q.1], (),
        1 ≤ q.1 ∧ q.1 ≤ xs.length ∧ q.2 = 0,
        35 * (xs.length - q.1) + 10,
        [Assn.list pa xs]⟩ : OSInv Unit))
      (fun q => xs.length - q.1) from (1, 0) with ⟨i, rv⟩
    · sep_step -- if mem[pa + i]
      · sep_run
      · sep_run
    · have hneq1 : Nat.ofDigits (2 ^ b) xs ≠ 1 := by
        intro h1
        rw [← List.take_length (l := xs)] at h1
        have := ((ofDigits_take_eq_one_iff h_2 h_1 (i := xs.length) h le_rfl).mp h1).1
        exact hcond this
      sep_run

theorem limbsIsOne_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsIsOne) :
    Meets w p f ((limbsIsOneSpec w).withCost fun x _ => 40 * x.2.length + 40) :=
  (limbsIsOne_meetsPriv hp).meets

theorem limbsIsOne_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsIsOne) :
    MeetsPrivO w p f (limbsIsOneSpec w) fun x _ => x.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsIsOne_meetsPriv hp) ⟨40, fun _ => by dsimp only; omega⟩

theorem limbsIsOne_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsIsOne) :
    MeetsO w p f (limbsIsOneSpec w) fun x _ => x.2.length + 1 :=
  (limbsIsOne_meetsPrivO hp).meetsO

/-! ### 2. `limbsModWord`: remainder of an `M`-limb number modulo a single word `cap` -/

/-- Compute `ofDigits (2 ^ b) xs % cap` in `O(M)` time by processing each `b`-bit limb
as two half-limbs (`bHi = b - b/2` high bits and `bLo = b/2` low bits), avoiding word overflow
whenever `cap * 2 ^ (b - b / 2) < 2 ^ w`. -/
wram_def limbsModWord (px, M, b, cap) {
  bLo := b / 2
  bHi := b - bLo
  BHi := 1 <<< bHi
  BLo := 1 <<< bLo
  r := 0
  i := M
  while i {
    i := i - 1
    x := mem[px + i]
    r := (r * BHi + (x >>> bLo)) % cap
    r := (r * BLo + (x % BLo)) % cap
  }
  return r
}

def limbsModWordSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (b, cap, xs) args =>
    ⨆ (px : ℕ),
      ⌜args = [px, xs.length, b, cap] ∧
        Limbs b xs ∧ 1 ≤ b ∧ 1 ≤ cap ∧ cap * 2 ^ (b - b / 2) < 2 ^ w⌝ *
      Assn.list px xs
  post := fun (b, cap, xs) args v =>
    ⨆ (px : ℕ),
      ⌜args = [px, xs.length, b, cap] ∧ v = Nat.ofDigits (2 ^ b) xs % cap⌝ *
      Assn.list px xs

private lemma modWord_step_eq (r x b cap : ℕ) :
    ((r * 2 ^ (b - b / 2) + x / 2 ^ (b / 2)) % cap * 2 ^ (b / 2) + x % 2 ^ (b / 2)) % cap =
      (r * 2 ^ b + x) % cap := by
  have hsplit : x / 2 ^ (b / 2) * 2 ^ (b / 2) + x % 2 ^ (b / 2) = x := by
    have := Nat.div_add_mod x (2 ^ (b / 2))
    linarith
  have hpow : 2 ^ (b - b / 2) * 2 ^ (b / 2) = 2 ^ b := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.div_le_self b 2)]
  calc ((r * 2 ^ (b - b / 2) + x / 2 ^ (b / 2)) % cap * 2 ^ (b / 2) + x % 2 ^ (b / 2)) % cap
      = ((r * 2 ^ (b - b / 2) + x / 2 ^ (b / 2)) * 2 ^ (b / 2) + x % 2 ^ (b / 2)) % cap := by
          rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    _ = (r * (2 ^ (b - b / 2) * 2 ^ (b / 2)) +
          (x / 2 ^ (b / 2) * 2 ^ (b / 2) + x % 2 ^ (b / 2))) % cap := by ring_nf
    _ = (r * 2 ^ b + x) % cap := by rw [hpow, hsplit]

private lemma ofDigits_drop_succ_mod (B cap : ℕ) (xs : List ℕ) {j : ℕ} (hj : j < xs.length) :
    (Nat.ofDigits B (xs.drop (j + 1)) % cap * B + xs[j]) % cap =
      Nat.ofDigits B (xs.drop j) % cap := by
  rw [List.drop_eq_getElem_cons hj, Nat.ofDigits_cons]
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  ring_nf

theorem limbsModWord_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModWord) :
    MeetsPriv w p f ((limbsModWordSpec w).withCost fun x _ => 50 * x.2.2.length + 40) := by
  intro isPriv
  sep_enter ⟨b, cap, xs⟩
  set bLo := b / 2
  set bHi := b - bLo
  have hbLo_le : bLo ≤ bHi := by omega
  have hBHi_lt : 2 ^ bHi < 2 ^ w := by
    have : 1 * 2 ^ bHi ≤ cap * 2 ^ bHi := Nat.mul_le_mul_right _ h_2
    omega
  have hBLo_le : 2 ^ bLo ≤ 2 ^ bHi := Nat.pow_le_pow_right (by norm_num) hbLo_le
  have hBLo_lt : 2 ^ bLo < 2 ^ w := lt_of_le_of_lt hBLo_le hBHi_lt
  have h2w : 2 < 2 ^ w := by
    have : 2 ≤ 2 ^ bHi := two_le_pow (by omega)
    omega
  have h1w : 1 < 2 ^ w := by omega
  have hbHi_lt_w : bHi < w := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hBHi_lt
  have hbLo_lt_w : bLo < w := lt_of_le_of_lt hbLo_le hbHi_lt_w
  have hshl_hi : 1 <<< bHi = 2 ^ bHi := by simp [Nat.shiftLeft_eq]
  have hshl_lo : 1 <<< bLo = 2 ^ bLo := by simp [Nat.shiftLeft_eq]
  sep_step -- bLo
  sep_step -- bHi
  sep_step -- BHi
  sep_step -- BLo
  sep_step -- r := 0
  sep_step -- i := M
  sep_while (fun q : ℕ × ℕ × ℕ =>
    (⟨[px, xs.length, b, cap, bLo, bHi, 2 ^ bHi, 2 ^ bLo, q.2.1, q.1, q.2.2], (),
      q.1 ≤ xs.length ∧ q.2.1 = Nat.ofDigits (2 ^ b) (xs.drop q.1) % cap,
      45 * q.1 + 10,
      [Assn.list px xs]⟩ : OSInv Unit))
    (fun q => q.1) from (xs.length, 0, 0) with ⟨i, rv, xv⟩
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    have hj : j < xs.length := by omega
    have hxj : xs[j] < 2 ^ b := h xs[j] (List.getElem_mem hj)
    have hrv_lt : rv < cap := by rw [hinv_1]; exact Nat.mod_lt _ (by omega)
    have hxj_hi : xs[j] / 2 ^ bLo < 2 ^ bHi := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
      rwa [← pow_add, show bHi + bLo = b by omega]
    have hstep1_lt : rv * 2 ^ bHi + xs[j] / 2 ^ bLo < 2 ^ w := by
      have : (rv + 1) * 2 ^ bHi ≤ cap * 2 ^ bHi := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    have hmid_lt : (rv * 2 ^ bHi + xs[j] / 2 ^ bLo) % cap < cap := Nat.mod_lt _ (by omega)
    have hstep2_lt : (rv * 2 ^ bHi + xs[j] / 2 ^ bLo) % cap * 2 ^ bLo + xs[j] % 2 ^ bLo < 2 ^ w := by
      have h1 : ((rv * 2 ^ bHi + xs[j] / 2 ^ bLo) % cap + 1) * 2 ^ bLo ≤ cap * 2 ^ bHi :=
        Nat.mul_le_mul (by omega) hBLo_le
      rw [Nat.add_mul, one_mul] at h1
      have h2 : xs[j] % 2 ^ bLo < 2 ^ bLo := Nat.mod_lt _ (Nat.two_pow_pos _)
      omega
    have hupd : ((rv * 2 ^ bHi + xs[j] / 2 ^ bLo) % cap * 2 ^ bLo + xs[j] % 2 ^ bLo) % cap =
        Nat.ofDigits (2 ^ b) (xs.drop j) % cap := by
      rw [modWord_step_eq rv xs[j] b cap, hinv_1]
      exact ofDigits_drop_succ_mod (2 ^ b) cap xs hj
    sep_run
    · rw [hr, Nat.shiftRight_eq_div_pow]; omega
    · rw [hr, Nat.shiftRight_eq_div_pow]; exact hstep2_lt
    · rw [hr, Nat.shiftRight_eq_div_pow]; exact hupd
  · simp only [List.drop_zero] at hinv_1
    sep_run
  · simp [Nat.shiftLeft_eq]; exact hBLo_lt
  · simp [hbHi_1, Nat.shiftLeft_eq]; exact hBHi_lt

theorem limbsModWord_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModWord) :
    Meets w p f ((limbsModWordSpec w).withCost fun x _ => 50 * x.2.2.length + 40) :=
  (limbsModWord_meetsPriv hp).meets

theorem limbsModWord_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModWord) :
    MeetsPrivO w p f (limbsModWordSpec w) fun x _ => x.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (limbsModWord_meetsPriv hp) ⟨50, fun _ => by dsimp only; omega⟩

theorem limbsModWord_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some limbsModWord) :
    MeetsO w p f (limbsModWordSpec w) fun x _ => x.2.2.length + 1 :=
  (limbsModWord_meetsPrivO hp).meetsO

/-! ### 3. `rebaseLimbs`: `O(mDst)` base conversion `bSrc → bDst` (`bDst ≤ bSrc`) -/

/-- Convert an `mSrc`-limb base-`2^bSrc` number at `psrc` into `mDst` limbs of base `2^bDst`
at `pdst`, assuming `1 ≤ bDst ≤ bSrc < w`. Each output limb spans at most two source limbs,
so the running time is `O(mDst)`. -/
wram_def rebaseLimbs (psrc, pdst, mSrc, bSrc, mDst, bDst) {
  BDst := 1 <<< bDst
  j := 0
  while j < mDst {
    pos := j * bDst
    idx := pos / bSrc
    off := pos % bSrc
    rem := bSrc - off
    v0 := 0
    if idx < mSrc {
      v0 := mem[psrc + idx]
    }
    lo := v0 >>> off
    if rem < bDst {
      v1 := 0
      if idx + 1 < mSrc {
        v1 := mem[psrc + idx + 1]
      }
      need := bDst - rem
      hi := (v1 % (1 <<< need)) <<< rem
      mem[pdst + j] := lo + hi
    } else {
      mem[pdst + j] := lo % BDst
    }
    j := j + 1
  }
  return 0
}

def rebaseLimbsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (bSrc, bDst, xs, dsts) args =>
    ⨆ (psrc : ℕ) (pdst : ℕ),
      ⌜args = [psrc, pdst, xs.length, bSrc, dsts.length, bDst] ∧
        Limbs bSrc xs ∧ 1 ≤ bDst ∧ bDst ≤ bSrc ∧ bSrc < w ∧
        dsts.length * bDst < 2 ^ w⌝ *
      Assn.list psrc xs * Assn.list pdst dsts
  post := fun (bSrc, bDst, xs, dsts) args v =>
    ⨆ (psrc : ℕ) (pdst : ℕ),
      ⌜args = [psrc, pdst, xs.length, bSrc, dsts.length, bDst] ∧ v = 0 ∧
        Limbs bDst (toLimbs bDst dsts.length (Nat.ofDigits (2 ^ bSrc) xs))⌝ *
      Assn.list psrc xs *
      Assn.list pdst (toLimbs bDst dsts.length (Nat.ofDigits (2 ^ bSrc) xs))

private lemma rebase_window_eq {bSrc bDst : ℕ} {xs : List ℕ} (hxs : Limbs bSrc xs)
    (hb1 : 1 ≤ bDst) (hb : bDst ≤ bSrc) (pos : ℕ) :
    let idx := pos / bSrc
    let off := pos % bSrc
    let rem := bSrc - off
    let v0 := xs.getD idx 0
    let v1 := xs.getD (idx + 1) 0
    (Nat.ofDigits (2 ^ bSrc) xs / 2 ^ pos) % 2 ^ bDst =
      if rem < bDst then
        v0 / 2 ^ off + (v1 % 2 ^ (bDst - rem)) * 2 ^ rem
      else
        (v0 / 2 ^ off) % 2 ^ bDst := by
  intro idx off rem v0 v1
  have hbSrc_pos : 0 < bSrc := by omega
  have hoff_lt : off < bSrc := Nat.mod_lt pos hbSrc_pos
  have hpos : pos = bSrc * idx + off := (Nat.div_add_mod pos bSrc).symm
  have hdiv_pos : Nat.ofDigits (2 ^ bSrc) xs / 2 ^ pos =
      Nat.ofDigits (2 ^ bSrc) (xs.drop idx) / 2 ^ off := by
    rw [hpos, pow_add, pow_mul, ← Nat.div_div_eq_div_mul, ofDigits_drop_eq_div hxs idx]
  have hdrop : Nat.ofDigits (2 ^ bSrc) (xs.drop idx) =
      v0 + 2 ^ bSrc * (v1 + 2 ^ bSrc * Nat.ofDigits (2 ^ bSrc) (xs.drop (idx + 2))) := by
    by_cases h1 : idx < xs.length
    · have hv0 : v0 = xs[idx] := List.getD_eq_getElem xs 0 h1
      rw [List.drop_eq_getElem_cons h1, Nat.ofDigits_cons, hv0]
      by_cases h2 : idx + 1 < xs.length
      · have hv1 : v1 = xs[idx + 1] := List.getD_eq_getElem xs 0 h2
        rw [List.drop_eq_getElem_cons h2, Nat.ofDigits_cons, hv1]
      · have hv1 : v1 = 0 := List.getD_eq_default xs 0 (by omega)
        rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), hv1]
        simp [Nat.ofDigits]
    · have hv0 : v0 = 0 := List.getD_eq_default xs 0 (by omega)
      have hv1 : v1 = 0 := List.getD_eq_default xs 0 (by omega)
      rw [List.drop_of_length_le (by omega), List.drop_of_length_le (by omega), hv0, hv1]
      simp [Nat.ofDigits]
  have hpow_split : 2 ^ bSrc = 2 ^ off * 2 ^ rem := by
    rw [← pow_add, Nat.add_sub_of_le (le_of_lt hoff_lt)]
  have hdiv_eq : Nat.ofDigits (2 ^ bSrc) xs / 2 ^ pos =
      v0 / 2 ^ off + 2 ^ rem * (v1 + 2 ^ bSrc * Nat.ofDigits (2 ^ bSrc) (xs.drop (idx + 2))) := by
    rw [hdiv_pos, hdrop, hpow_split, mul_assoc,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos off)]
  have hv0_lt : v0 < 2 ^ bSrc := by
    by_cases h1 : idx < xs.length
    · rw [show v0 = xs[idx] from List.getD_eq_getElem xs 0 h1]
      exact hxs _ (List.getElem_mem h1)
    · rw [show v0 = 0 from List.getD_eq_default xs 0 (by omega)]
      exact Nat.two_pow_pos _
  have hlo_lt : v0 / 2 ^ off < 2 ^ rem := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos off), ← pow_add,
      show rem + off = bSrc by omega]
    exact hv0_lt
  rw [hdiv_eq]
  split_ifs with hlt
  · set need := bDst - rem
    have hpow_dst : 2 ^ bDst = 2 ^ rem * 2 ^ need := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
    have hneed_le : need ≤ bSrc := by omega
    have hdvd_src : 2 ^ need ∣ 2 ^ bSrc := Nat.pow_dvd_pow 2 hneed_le
    obtain ⟨c, hc⟩ := hdvd_src
    have hdecomp : v0 / 2 ^ off + 2 ^ rem * (v1 + 2 ^ bSrc * Nat.ofDigits (2 ^ bSrc) (xs.drop (idx + 2))) =
        (v0 / 2 ^ off + (v1 % 2 ^ need) * 2 ^ rem) +
          2 ^ bDst * (v1 / 2 ^ need + c * Nat.ofDigits (2 ^ bSrc) (xs.drop (idx + 2))) := by
      have hv1_eq : v1 = 2 ^ need * (v1 / 2 ^ need) + v1 % 2 ^ need :=
        (Nat.div_add_mod v1 (2 ^ need)).symm
      set R := Nat.ofDigits (2 ^ bSrc) (xs.drop (idx + 2))
      rw [hpow_dst, hc]
      calc v0 / 2 ^ off + 2 ^ rem * (v1 + 2 ^ need * c * R)
          = v0 / 2 ^ off + 2 ^ rem * (2 ^ need * (v1 / 2 ^ need) + v1 % 2 ^ need +
              2 ^ need * c * R) := by
              conv_lhs => rw [hv1_eq]
        _ = (v0 / 2 ^ off + (v1 % 2 ^ need) * 2 ^ rem) +
              2 ^ rem * 2 ^ need * (v1 / 2 ^ need + c * R) := by
              ring
    rw [hdecomp, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    have hmod_lt : v1 % 2 ^ need < 2 ^ need := Nat.mod_lt _ (Nat.two_pow_pos _)
    have hmul_le : (v1 % 2 ^ need + 1) * 2 ^ rem ≤ 2 ^ need * 2 ^ rem :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, one_mul, mul_comm (2 ^ need), ← hpow_dst] at hmul_le
    omega
  · have hdst_le : bDst ≤ rem := by omega
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hdst_le
    rw [hc, mul_assoc, Nat.add_mul_mod_self_left]

theorem rebaseLimbs_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rebaseLimbs) :
    MeetsPriv w p f ((rebaseLimbsSpec w).withCost fun x _ => 130 * x.2.2.2.length + 30) := by
  intro isPriv
  sep_enter ⟨bSrc, bDst, xs, dsts⟩
  have hBDst_lt : 2 ^ bDst < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hBSrc_lt : 2 ^ bSrc < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h1w : 1 < 2 ^ w := lt_of_le_of_lt (Nat.one_le_two_pow (n := bDst)) (by
    have : 2 ≤ 2 ^ bDst := two_le_pow h_1; omega)
  sep_step -- BDst := 1 <<< bDst
  sep_step -- j := 0
  sep_while (fun q : ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[psrc, pdst, xs.length, bSrc, dsts.length, bDst, 2 ^ bDst, q.1,
        q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.1, q.2.2.2.2.2.2.2.2.2.1,
        q.2.2.2.2.2.2.2.2.2.2], (),
      q.1 ≤ dsts.length ∧ q.2.1.length = dsts.length ∧
        q.2.1.take q.1 = toLimbs bDst q.1 (Nat.ofDigits (2 ^ bSrc) xs),
      120 * (dsts.length - q.1) + 10,
      [Assn.list psrc xs, Assn.list pdst q.2.1]⟩ : OSInv Unit))
    (fun q => dsts.length - q.1)
    from (0, dsts, 0, 0, 0, 0, 0, 0, 0, 0, 0)
    with ⟨j, ds, r_pos, r_idx, r_off, r_rem, r_v0, r_lo, r_v1, r_need, r_hi⟩
  · have hj : j < dsts.length := by omega
    have hpos_lt : j * bDst < 2 ^ w := by
      have : j * bDst ≤ dsts.length * bDst := Nat.mul_le_mul_right bDst (le_of_lt hj)
      omega
    have hidx1_lt : j * bDst / bSrc + 1 < 2 ^ w := by
      have h1 : j * bDst / bSrc ≤ j * bDst := Nat.div_le_self _ _
      have h2 : (j + 1) * bDst ≤ dsts.length * bDst := Nat.mul_le_mul_right bDst hj
      rw [Nat.add_mul, one_mul] at h2
      omega
    have hwin := rebase_window_eq h h_1 h_2 (j * bDst)
    dsimp only at hwin
    have hlimb_j : (Nat.ofDigits (2 ^ bSrc) xs / 2 ^ (j * bDst)) % 2 ^ bDst =
        Nat.ofDigits (2 ^ bSrc) xs / (2 ^ bDst) ^ j % 2 ^ bDst := by
      rw [← pow_mul, mul_comm]
    have htake_set : ∀ val,
        val = Nat.ofDigits (2 ^ bSrc) xs / (2 ^ bDst) ^ j % 2 ^ bDst →
        (ds.set j val).take (j + 1) = toLimbs bDst (j + 1) (Nat.ofDigits (2 ^ bSrc) xs) := by
      intro val hval
      rw [List.take_succ_eq_append_getElem (by simp; omega), List.take_set_of_le (le_refl j),
        hinv_2, List.getElem_set_self, hval]
      simp [toLimbs, List.range_succ, pow_mul]
    have hrem_pos : 0 < bSrc - j * bDst % bSrc := by
      have := Nat.mod_lt (j * bDst) (show 0 < bSrc by omega)
      omega
    sep_step -- pos
    sep_step -- idx
    sep_step -- off
    subst hidx; subst hoff
    sep_step -- rem
    subst hrem
    sep_step -- v0 := 0
    sep_step -- if idx < mSrc
    · -- idx < mSrc
      have hv0_eq : xs[j * bDst / bSrc] = xs.getD (j * bDst / bSrc) 0 :=
        (List.getD_eq_getElem xs 0 hcond_1).symm
      sep_step -- v0 := mem[psrc + idx]
      subst hv0
      sep_step -- lo := v0 >>> off
      subst hlo
      sep_step -- if rem < bDst
      · -- rem < bDst
        simp only [hcond_2, ↓reduceIte, ← hv0_eq] at hwin
        have h2need_lt : 2 ^ (bDst - (bSrc - j * bDst % bSrc)) < 2 ^ w :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hBDst_lt
        by_cases hidx1 : j * bDst / bSrc + 1 < xs.length
        · have hv1_eq : xs[j * bDst / bSrc + 1] = xs.getD (j * bDst / bSrc + 1) 0 :=
            (List.getD_eq_getElem xs 0 hidx1).symm
          rw [← hv1_eq] at hwin
          have hhi_lt : (xs[j * bDst / bSrc + 1] % 2 ^ (bDst - (bSrc - j * bDst % bSrc))) *
              2 ^ (bSrc - j * bDst % bSrc) < 2 ^ bDst := by
            have h1 := Nat.mod_lt xs[j * bDst / bSrc + 1] (Nat.two_pow_pos (bDst - (bSrc - j * bDst % bSrc)))
            have h2 := Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos (bSrc - j * bDst % bSrc))
            rwa [← pow_add, show bDst - (bSrc - j * bDst % bSrc) + (bSrc - j * bDst % bSrc) = bDst by omega] at h2
          have hsum_lt : xs[j * bDst / bSrc] / 2 ^ (j * bDst % bSrc) +
              (xs[j * bDst / bSrc + 1] % 2 ^ (bDst - (bSrc - j * bDst % bSrc))) *
              2 ^ (bSrc - j * bDst % bSrc) < 2 ^ w := by
            have : xs[j * bDst / bSrc] / 2 ^ (j * bDst % bSrc) +
                (xs[j * bDst / bSrc + 1] % 2 ^ (bDst - (bSrc - j * bDst % bSrc))) *
                2 ^ (bSrc - j * bDst % bSrc) < 2 ^ bDst := by
              rw [← hwin]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            omega
          sep_run
          all_goals
            try simp only [hhi] at *
            try simp only [hneed] at *
            try simp only [hv1] at *
            try simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul] at *
            try omega
            try exact htake_set _ (by rw [← hwin, hlimb_j])
        · have hv1_eq : xs.getD (j * bDst / bSrc + 1) 0 = 0 := List.getD_eq_default xs 0 (by omega)
          rw [hv1_eq, Nat.zero_mod, zero_mul, add_zero] at hwin
          have hlo_lt : xs[j * bDst / bSrc] / 2 ^ (j * bDst % bSrc) < 2 ^ w := by
            have : xs[j * bDst / bSrc] / 2 ^ (j * bDst % bSrc) < 2 ^ bDst := by
              rw [← hwin]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
            omega
          sep_run
          all_goals
            try simp only [hhi] at *
            try simp only [hneed] at *
            try simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
              Nat.zero_mod, zero_mul, add_zero] at *
            try omega
            try exact htake_set _ (by rw [← hwin, hlimb_j])
      · -- rem ≥ bDst
        have hnot : ¬ (bSrc - j * bDst % bSrc < bDst) := by omega
        simp only [hnot, ↓reduceIte, ← hv0_eq] at hwin
        sep_run
        exact htake_set _ (by
          simp only [Nat.shiftRight_eq_div_pow]
          rw [← hwin, hlimb_j])
    · -- idx ≥ mSrc
      have hv0_eq : xs.getD (j * bDst / bSrc) 0 = 0 := List.getD_eq_default xs 0 (by omega)
      have hv1_eq : xs.getD (j * bDst / bSrc + 1) 0 = 0 := List.getD_eq_default xs 0 (by omega)
      rw [hv0_eq, hv1_eq] at hwin
      simp only [Nat.zero_div, Nat.zero_mod, zero_mul, add_zero, ite_self] at hwin
      have h2need_lt : 2 ^ (bDst - (bSrc - j * bDst % bSrc)) < 2 ^ w :=
        lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hBDst_lt
      sep_run
      all_goals
        try simp only [hhi] at *
        try simp only [hneed] at *
        try simp only [hlo] at *
        try simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, one_mul,
          Nat.zero_div, Nat.zero_mod, zero_mul, add_zero] at *
        try omega
        try exact htake_set _ (by rw [← hwin, hlimb_j])
  · have hj_eq : j = dsts.length := by omega
    rw [hj_eq, show ds.take dsts.length = ds from List.take_of_length_le (by omega)] at hinv_2
    rw [hinv_2]
    sep_run
    intro x hx
    simp only [toLimbs, List.mem_map] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem rebaseLimbs_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rebaseLimbs) :
    Meets w p f ((rebaseLimbsSpec w).withCost fun x _ => 130 * x.2.2.2.length + 30) :=
  (rebaseLimbs_meetsPriv hp).meets

theorem rebaseLimbs_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rebaseLimbs) :
    MeetsPrivO w p f (rebaseLimbsSpec w) fun x _ => x.2.2.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (rebaseLimbs_meetsPriv hp) ⟨130, fun _ => by dsimp only; omega⟩

theorem rebaseLimbs_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rebaseLimbs) :
    MeetsO w p f (rebaseLimbsSpec w) fun x _ => x.2.2.2.length + 1 :=
  (rebaseLimbs_meetsPrivO hp).meetsO

/-! ### 4. `computeBarrettMu`: `μ = (2 ^ b) ^ (2 * M) / p` via `limbsDivMod` -/

/-- Compute the Barrett reciprocal `μ = (2 ^ b) ^ (2 * M) / p` (`M + 1` limbs at `pmu`) for an
`M`-limb modulus `p` at `pp` satisfying `(2 ^ b) ^ (M - 1) < p`, using `10 * M + 5` scratch words
at `ptmp` (`5` blocks of `K = 2 * M + 1` words for `limbsDivMod`). -/
wram_def computeBarrettMu (fl cp divm : ℕ) (pp, pmu, ptmp, M, b) {
  K := 2 * M + 1
  u := fl(ptmp, 4 * K, 0)
  mem[ptmp + 2 * M] := 1
  u := cp(pp, ptmp + K, M)
  u := divm(ptmp, ptmp + K, ptmp + 2 * K, ptmp + 3 * K, ptmp + 4 * K, K, b)
  u := cp(ptmp + 2 * K, pmu, M + 1)
  return 0
}

def computeBarrettMuSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (b, ps, mus, tmps) args =>
    ⨆ (pp : ℕ) (pmu : ℕ) (ptmp : ℕ),
      ⌜args = [pp, pmu, ptmp, ps.length, b] ∧
        1 ≤ ps.length ∧ mus.length = ps.length + 1 ∧ tmps.length = 10 * ps.length + 5 ∧
        Limbs b ps ∧ 1 ≤ b ∧ 2 * b ≤ w ∧ b * (2 * ps.length + 1) < 2 ^ w ∧
        (2 ^ b) ^ (ps.length - 1) < Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pp ps * Assn.list pmu mus * Assn.list ptmp tmps
  post := fun (b, ps, _, _) args v =>
    ⨆ (pp : ℕ) (pmu : ℕ) (ptmp : ℕ) (mus' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pp, pmu, ptmp, ps.length, b] ∧ v = 0 ∧
        mus'.length = ps.length + 1 ∧ tmps'.length = 10 * ps.length + 5 ∧
        Limbs b mus' ∧
        Nat.ofDigits (2 ^ b) mus' = (2 ^ b) ^ (2 * ps.length) / Nat.ofDigits (2 ^ b) ps⌝ *
      Assn.list pp ps * Assn.list pmu mus' * Assn.list ptmp tmps'

private lemma ofDigits_pow_unit (B k : ℕ) :
    Nat.ofDigits B ((List.replicate (k + 1) 0).set k 1) = B ^ k := by
  have hset : (List.replicate (k + 1) 0).set k 1 = List.replicate k 0 ++ [1] := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      by_cases hik : i = k
      · subst hik; simp
      · have hilt : i < k := by simp at hi1; omega
        rw [List.getElem_set_ne (Ne.symm hik), List.getElem_replicate,
          List.getElem_append_left (by simp; omega), List.getElem_replicate]
  rw [hset, Nat.ofDigits_append, ofDigits_eq_zero (fun x hx => (List.mem_replicate.mp hx).2),
    zero_add, List.length_replicate, Nat.ofDigits_singleton]
  ring

private lemma computeBarrettMu_cost (Kfl Kcp Kdv M b : ℕ) (hM : 1 ≤ M) :
    (0 : ℤ) ≤
      (((9 * Kfl + 4 * Kcp + 16 * Kdv + 120) * (b * M * (M + 1) + M + 1) : ℕ) : ℤ) -
      ((Kfl * (4 * (2 * M + 1) + 1) : ℕ) : ℤ) -
      ((Kcp * (M + 1) : ℕ) : ℤ) -
      ((Kdv * (b * (2 * M + 1) * (2 * M + 1 + 1) + (2 * M + 1) + 1) : ℕ) : ℤ) -
      ((Kcp * (M + 1 + 1) : ℕ) : ℤ) - 100 := by
  set T : ℕ := b * M * (M + 1)
  have hM1 : M + 1 ≤ 2 * M := by omega
  have h2M1 : 2 * M + 1 ≤ 3 * M := by omega
  have h2M2 : 2 * M + 2 ≤ 4 * M := by omega
  have hdiv_le : b * (2 * M + 1) * (2 * M + 1 + 1) ≤ 12 * T := by
    have h1 : (2 * M + 1) * (2 * M + 1 + 1) ≤ (3 * M) * (4 * (M + 1)) :=
      Nat.mul_le_mul h2M1 (by omega)
    have h2 := Nat.mul_le_mul_left b h1
    have h3 : b * (3 * M * (4 * (M + 1))) = 12 * T := by simp only [T]; ring
    rw [mul_assoc]; exact h2.trans_eq h3
  have hfl_le : 4 * (2 * M + 1) + 1 ≤ 9 * (M + 1) := by omega
  have hcp_le : M + 1 + (M + 1 + 1) ≤ 4 * (M + 1) := by omega
  have hdv_lin : (2 * M + 1) + 1 ≤ 4 * (M + 1) := by omega
  have h1 : (Kfl : ℤ) * (4 * (2 * (M : ℤ) + 1) + 1) ≤ 9 * (Kfl : ℤ) * ((M : ℤ) + 1) := by
    have : 4 * (2 * (M : ℤ) + 1) + 1 ≤ 9 * ((M : ℤ) + 1) := by exact_mod_cast hfl_le
    nlinarith
  have h2 : (Kcp : ℤ) * ((M : ℤ) + 1) + (Kcp : ℤ) * ((M : ℤ) + 1 + 1) ≤
      4 * (Kcp : ℤ) * ((M : ℤ) + 1) := by
    have : ((M : ℤ) + 1) + ((M : ℤ) + 1 + 1) ≤ 4 * ((M : ℤ) + 1) := by exact_mod_cast hcp_le
    nlinarith
  have h3 : (Kdv : ℤ) * ((b : ℤ) * (2 * (M : ℤ) + 1) * (2 * (M : ℤ) + 1 + 1) + (2 * (M : ℤ) + 1) + 1) ≤
      16 * (Kdv : ℤ) * ((T : ℤ) + ((M : ℤ) + 1)) := by
    have ha : (b : ℤ) * (2 * (M : ℤ) + 1) * (2 * (M : ℤ) + 1 + 1) ≤ 12 * (T : ℤ) := by
      exact_mod_cast hdiv_le
    have hb : (2 * (M : ℤ) + 1) + 1 ≤ 4 * ((M : ℤ) + 1) := by exact_mod_cast hdv_lin
    have hTnn : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg _
    nlinarith
  push_cast
  have hTnn : (0 : ℤ) ≤ (T : ℤ) := Nat.cast_nonneg _
  nlinarith

private theorem computeBarrettMu_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f fl cp divm Kfl Kcp Kdv : ℕ}
    (hp : p.procs[f]? = some (computeBarrettMu fl cp divm))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit))
    (hcp : OMeets (Oracle.priv isPriv) w p cp
      (((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)).toOSpec Unit))
    (hdiv : OMeets (Oracle.priv isPriv) w p divm
      (((limbsDivModSpec w).withCost fun x _ =>
        Kdv * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((computeBarrettMuSpec w).withCost fun x _ =>
        (9 * Kfl + 4 * Kcp + 16 * Kdv + 120) *
          (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)).toOSpec Unit) := by
  sep_enter ⟨b, ps, mus, tmps⟩
  set M := ps.length
  set K := 2 * M + 1
  have h1w : 1 < 2 ^ w := Nat.one_lt_two_pow (by omega)
  have h2b : 2 ≤ 2 ^ b := two_le_pow h_4
  have hK_lt : K < 2 ^ w := by
    have : 1 * K ≤ b * K := Nat.mul_le_mul_right K h_4
    omega
  sep_step -- K := 2 * M + 1
  sep_words
  have htmps_w : ptmp + tmps.length ≤ 2 ^ w :=
    hwords_3 (List.ne_nil_of_length_pos (by omega))
  have h4K_lt : 4 * K < 2 ^ w := by omega
  sep_apply dict_list_split ptmp (xs := tmps) (h := 4 * K) (by omega)
  sep_step -- fl(ptmp, 4 * K, 0)
  have h4K_len : (List.replicate (tmps.take (4 * K)).length 0).length = 4 * K := by simp; omega
  have hrep4K : List.replicate (tmps.take (4 * K)).length 0 = List.replicate (4 * K) 0 := by
    rw [List.length_take, Nat.min_eq_left (by omega)]
  rw [hrep4K]
  sep_apply dict_list_split ptmp (xs := List.replicate (4 * K) 0) (h := K) (by simp; omega)
  sep_apply dict_list_split (ptmp + K) (xs := (List.replicate (4 * K) 0).drop K) (h := K) (by simp; omega)
  sep_apply dict_list_split (ptmp + K + K) (xs := ((List.replicate (4 * K) 0).drop K).drop K)
    (h := K) (by simp; omega)
  have hrepK1 : (List.replicate (4 * K) 0).take K = List.replicate K 0 := by
    rw [List.take_replicate, Nat.min_eq_left (by omega)]
  have hrepK2 : ((List.replicate (4 * K) 0).drop K).take K = List.replicate K 0 := by
    rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hrepK3 : (((List.replicate (4 * K) 0).drop K).drop K).take K = List.replicate K 0 := by
    rw [List.drop_replicate, List.drop_replicate, List.take_replicate, Nat.min_eq_left (by omega)]
  have hrepK4 : (((List.replicate (4 * K) 0).drop K).drop K).drop K = List.replicate K 0 := by
    rw [List.drop_replicate, List.drop_replicate, List.drop_replicate]; congr 1; omega
  rw [hrepK1, hrepK2, hrepK3, hrepK4]
  sep_step -- mem[ptmp + 2 * M] := 1
  sep_apply dict_list_split (ptmp + K) (xs := List.replicate K 0) (h := M) (by simp; omega)
  sep_step -- cp(pp, ptmp + K, M)
  sep_apply dict_list_join (ptmp + K) (xs := ps) (ys := (List.replicate K 0).drop M) (h := M) rfl
  have hxs_lim : Limbs b ((List.replicate K 0).set (2 * M) 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    by_cases hjm : j = 2 * M
    · subst hjm; rw [List.getElem_set_self]; exact h2b
    · rw [List.getElem_set_ne (Ne.symm hjm), List.getElem_replicate]; exact Nat.two_pow_pos b
  have hys_lim : Limbs b (ps ++ (List.replicate K 0).drop M) := by
    intro x hx
    rcases List.mem_append.mp hx with hp_mem | hr_mem
    · exact h_3 x hp_mem
    · rw [List.drop_replicate] at hr_mem
      rw [(List.mem_replicate.mp hr_mem).2]; exact Nat.two_pow_pos b
  have hxs_val : Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) = (2 ^ b) ^ (2 * M) :=
    ofDigits_pow_unit (2 ^ b) (2 * M)
  have hys_val : Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M) =
      Nat.ofDigits (2 ^ b) ps := by
    rw [List.drop_replicate, ofDigits_append_zeros]
  have h2K_eq : ptmp + 2 * K = ptmp + K + K := by omega
  have h3K_eq : ptmp + 3 * K = ptmp + K + K + K := by omega
  have h4K_eq : ptmp + 4 * K = ptmp + 4 * K := rfl
  sep_step -- divm
  set Q := (2 ^ b) ^ (2 * M) / Nat.ofDigits (2 ^ b) ps
  have hQ_lt : Q < (2 ^ b) ^ (M + 1) := by
    rw [Nat.div_lt_iff_lt_mul (lt_of_le_of_lt (Nat.zero_le _) h_7)]
    calc (2 ^ b) ^ (2 * M)
        = (2 ^ b) ^ (M + 1) * (2 ^ b) ^ (M - 1) := by
            rw [← pow_add]; congr 1; omega
      _ < (2 ^ b) ^ (M + 1) * Nat.ofDigits (2 ^ b) ps :=
            Nat.mul_lt_mul_of_pos_left h_7 (pow_pos (Nat.two_pow_pos b) (M + 1))
  set qs := toLimbs b ((List.replicate K 0).set (2 * M) 1).length
    (Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) /
      Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M))
  have hqs_lim : Limbs b qs := by assumption
  have hqs_val0 : Nat.ofDigits (2 ^ b) qs =
      Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) /
        Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M) := by assumption
  have hqs_len : qs.length = K := by simp [qs, toLimbs, K]
  have hqs_val : Nat.ofDigits (2 ^ b) qs = Q := by
    rw [hqs_val0, hxs_val, hys_val]
  sep_apply dict_list_split (ptmp + K + K) (xs := qs) (h := M + 1) (by omega)
  sep_step -- cp(ptmp + 2 * K, pmu, M + 1)
  sep_apply dict_list_join (ptmp + K + K) (xs := qs.take (M + 1)) (ys := qs.drop (M + 1))
    (h := M + 1) (by simp; omega)
  rw [List.take_append_drop]
  sep_apply dict_list_join (ptmp + K + K) (xs := qs)
    (ys := toLimbs b ((List.replicate K 0).set (2 * M) 1).length
      (Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) %
        Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M)))
    (h := K) hqs_len
  sep_apply dict_list_join (ptmp + K) (xs := ps ++ (List.replicate K 0).drop M)
    (ys := qs ++ toLimbs b ((List.replicate K 0).set (2 * M) 1).length
      (Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) %
        Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M)))
    (h := K) (by simp; omega)
  sep_apply dict_list_join ptmp (xs := (List.replicate K 0).set (2 * M) 1)
    (ys := (ps ++ (List.replicate K 0).drop M) ++ (qs ++ toLimbs b ((List.replicate K 0).set (2 * M) 1).length
      (Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) %
        Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M))))
    (h := K) (by simp [K])
  sep_apply dict_list_join ptmp
    (xs := (List.replicate K 0).set (2 * M) 1 ++
      ((ps ++ (List.replicate K 0).drop M) ++ (qs ++ toLimbs b ((List.replicate K 0).set (2 * M) 1).length
        (Nat.ofDigits (2 ^ b) ((List.replicate K 0).set (2 * M) 1) %
          Nat.ofDigits (2 ^ b) (ps ++ (List.replicate K 0).drop M)))))
    (ys := ts)
    (h := 4 * K) (by simp [toLimbs, K]; omega)
  sep_run
  · have hM_eq : ps.length = M := rfl
    have hK_len : (tmps.take (4 * K)).length = 4 * (2 * M + 1) := by simp [K]; omega
    have hset_len : ((List.replicate K 0).set (2 * M) 1).length = 2 * M + 1 := by simp [K]
    have htake_len : (qs.take (M + 1)).length = M + 1 := by simp [hqs_len]; omega
    rw [hK_len, hset_len, htake_len, hM_eq]
    exact le_trans (computeBarrettMu_cost Kfl Kcp Kdv M b h) (by omega)
  · intro x hx; exact hqs_lim x (List.mem_of_mem_take hx)
  · exact (ofDigits_take_eq_of_lt (by omega) (by rwa [hqs_val])).trans hqs_val

theorem computeBarrettMu_meetsPriv {w : ℕ} {p : Program} {f fl cp divm Kfl Kcp Kdv : ℕ}
    (hp : p.procs[f]? = some (computeBarrettMu fl cp divm))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : MeetsPriv w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hdiv : MeetsPriv w p divm ((limbsDivModSpec w).withCost fun x _ =>
      Kdv * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))) :
    MeetsPriv w p f ((computeBarrettMuSpec w).withCost fun x _ =>
      (9 * Kfl + 4 * Kcp + 16 * Kdv + 120) *
        (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)) :=
  fun isPriv => computeBarrettMu_omeets isPriv hp (hfl isPriv) (hcp isPriv) (hdiv isPriv)

theorem computeBarrettMu_meets {w : ℕ} {p : Program} {f fl cp divm Kfl Kcp Kdv : ℕ}
    (hp : p.procs[f]? = some (computeBarrettMu fl cp divm))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)))
    (hcp : Meets w p cp ((copySpec w).withCost fun x _ => Kcp * (x.1.length + 1)))
    (hdiv : Meets w p divm ((limbsDivModSpec w).withCost fun x _ =>
      Kdv * (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1))) :
    Meets w p f ((computeBarrettMuSpec w).withCost fun x _ =>
      (9 * Kfl + 4 * Kcp + 16 * Kdv + 120) *
        (x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1)) :=
  meets_iff_omeets_none.mpr <|
    computeBarrettMu_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)
      (meets_iff_omeets_none.mp hcp) (meets_iff_omeets_none.mp hdiv)

theorem computeBarrettMu_meetsPrivO {w : ℕ} {p : Program} {f fl cp divm : ℕ}
    (hp : p.procs[f]? = some (computeBarrettMu fl cp divm))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsPrivO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hdiv : MeetsPrivO w p divm (limbsDivModSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1) :
    MeetsPrivO w p f (computeBarrettMuSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kdv, hKdv⟩ := hdiv
  exact MeetsPrivO.of_meetsPriv (computeBarrettMu_meetsPriv hp hKfl hKcp hKdv)
    ⟨9 * Kfl + 4 * Kcp + 16 * Kdv + 120, fun _ => le_rfl⟩

theorem computeBarrettMu_meetsO {w : ℕ} {p : Program} {f fl cp divm : ℕ}
    (hp : p.procs[f]? = some (computeBarrettMu fl cp divm))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1)
    (hcp : MeetsO w p cp (copySpec w) fun x _ => x.1.length + 1)
    (hdiv : MeetsO w p divm (limbsDivModSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1) :
    MeetsO w p f (computeBarrettMuSpec w) fun x _ =>
      x.1 * x.2.1.length * (x.2.1.length + 1) + x.2.1.length + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  obtain ⟨Kcp, hKcp⟩ := hcp
  obtain ⟨Kdv, hKdv⟩ := hdiv
  exact MeetsO.of_meets (computeBarrettMu_meets hp hKfl hKcp hKdv)
    ⟨9 * Kfl + 4 * Kcp + 16 * Kdv + 120, fun _ => le_rfl⟩

/-- Module packaging multi-precision utility procedures (callers before callees). -/
def dictUtilMod : Module String :=
  ⟨[("computeBarrettMu", fun idx => computeBarrettMu (idx "fill") (idx "copy") (idx "limbsDivMod")),
    ("rebaseLimbs", fun _ => rebaseLimbs),
    ("limbsModWord", fun _ => limbsModWord),
    ("limbsIsOne", fun _ => limbsIsOne)]⟩

end Vizing.Dict
