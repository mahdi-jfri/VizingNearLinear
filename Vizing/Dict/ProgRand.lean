module

public import WordRAM.Std.Limbs
public import WordRAM.Coins
public import Vizing.Prob.OracleGlue
import Mathlib.Tactic

/-!
# Random multi-precision limb sampling (`randLimbs`)

Draws `n` independent uniform `b`-bit limbs into memory (`O(n)` steps), using `rand()` masked by
`(1 <<< b) - 1`. Proves both:
1. Deterministic `Meets` / `MeetsO` specification (`randLimbs_meets`, `randLimbs_meetsO`): writes
   some valid `Limbs b xs` of length `n` in `O(n)` time.
2. Exact uniformity under `WordRAM.coins` (`randLimbsVal_eq_readWord_subBits`,
   `coins_randLimbsVal_eq`): the packed `n * b`-bit integer is exactly uniform on `[0, 2^(n * b))`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory

namespace Vizing.Dict

/-- Draw `n` random `b`-bit limbs into `mem[dst .. dst + n - 1]`. -/
wram_def randLimbs (dst, n, b) {
  mask := (1 <<< b) - 1
  i := 0
  r := 0
  while i < n {
    r := rand()
    mem[dst + i] := r &&& mask
    r := 0
    i := i + 1
  }
  return 0
}

/-- Specification of `randLimbs`: overwrites `n` cells at `dst` with valid `b`-bit limbs. -/
def randLimbsSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (b, ys) args => ⨆ dst : ℕ,
    ⌜args = [dst, ys.length, b] ∧ 1 ≤ b ∧ b < w⌝ * Assn.list dst ys
  post := fun (b, ys) args v => ⨆ (dst : ℕ) (xs : List ℕ),
    ⌜args = [dst, ys.length, b] ∧ v = 0 ∧ xs.length = ys.length ∧ Limbs b xs⌝ * Assn.list dst xs

private theorem land_two_pow_sub_one_lt {r b : ℕ} : r &&& (2 ^ b - 1) < 2 ^ b := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt r (Nat.two_pow_pos b)

/-- `randLimbs` writes valid `b`-bit limbs in `≤ 30 * n + 30` steps (for any private region). -/
theorem randLimbs_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some randLimbs) :
    MeetsPriv w p f ((randLimbsSpec w).withCost fun x _ => 30 * x.2.length + 30) := by
  intro isPriv
  sep_enter ⟨b, ys⟩
  have h2b_lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) h_1
  have h2b_pos : 0 < 2 ^ b := Nat.two_pow_pos b
  have h1_lt : 1 < 2 ^ w := lt_of_le_of_lt (by omega) h2b_lt
  sep_run
  sep_while (fun q : ℕ × List ℕ =>
    (⟨[dst, ys.length, b, 2 ^ b - 1, q.1, 0], (),
      q.1 ≤ ys.length ∧ q.2.length = ys.length ∧ ∀ j < q.1, q.2.getD j 0 < 2 ^ b,
      28 * (ys.length - q.1) + 6,
      [Assn.list dst q.2]⟩ : OSInv Unit))
    (fun q => ys.length - q.1) from (0, ys) with ⟨i, L⟩
  · sep_run
    intro j hj
    by_cases hji : j = i
    · subst hji
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
      exact land_two_pow_sub_one_lt
    · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_ne (Ne.symm hji)]
      rw [← List.getD_eq_getElem _ 0 (by omega)]
      exact hinv_2 j (by omega)
  · have hlim : Limbs b L := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [← List.getD_eq_getElem _ 0 hj]
      exact hinv_2 j (by omega)
    sep_run

/-- `randLimbs` writes valid `b`-bit limbs in `≤ 30 * n + 30` steps. -/
theorem randLimbs_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some randLimbs) :
    Meets w p f ((randLimbsSpec w).withCost fun x _ => 30 * x.2.length + 30) :=
  (randLimbs_meetsPriv hp).meets

theorem randLimbs_meetsPrivO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some randLimbs) :
    MeetsPrivO w p f (randLimbsSpec w) fun x _ => x.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (randLimbs_meetsPriv hp) (by wram_dominated)

theorem randLimbs_meetsO {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some randLimbs) :
    MeetsO w p f (randLimbsSpec w) fun x _ => x.2.length + 1 :=
  (randLimbs_meetsPrivO hp).meetsO

/-- Draw `n` random `b`-bit limbs via `randLimbs` and mask to the low `totalBits` bits
(`totalBits ≤ n * b`), producing a value strictly `< 2 ^ totalBits`. Always consumes `n * w`
bits from the random tape and runs in `O(n + 1)` time. -/
wram_def randBits (rl : ℕ) (dst, n, b, totalBits) {
  u := rl(dst, n, b)
  full := totalBits / b
  rem := totalBits % b
  if full < n {
    mem[dst + full] := mem[dst + full] % (1 <<< rem)
    j := full + 1
    while j < n {
      mem[dst + j] := 0
      j := j + 1
    }
  }
  return 0
}

def randBitsSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (b, totalBits, ys) args => ⨆ dst : ℕ,
    ⌜args = [dst, ys.length, b, totalBits] ∧ 1 ≤ b ∧ b < w ∧ totalBits ≤ b * ys.length⌝ *
    Assn.list dst ys
  post := fun (b, totalBits, ys) args v => ⨆ (dst : ℕ) (xs : List ℕ),
    ⌜args = [dst, ys.length, b, totalBits] ∧ v = 0 ∧ xs.length = ys.length ∧
      Limbs b xs ∧ Nat.ofDigits (2 ^ b) xs < 2 ^ totalBits⌝ * Assn.list dst xs

private lemma ofDigits_masked_lt {b full rem : ℕ} {xs : List ℕ} (hb : 1 ≤ b) (hxs : Limbs b xs)
    (hfull : full < xs.length) (_hrem : rem < b)
    (hcur : xs[full] < 2 ^ rem)
    (hhi : ∀ j (hj : j < xs.length), full < j → xs[j] = 0) :
    Nat.ofDigits (2 ^ b) xs < 2 ^ (b * full + rem) := by
  have htake : Nat.ofDigits (2 ^ b) xs = Nat.ofDigits (2 ^ b) (xs.take (full + 1)) := by
    have hsplit := List.take_append_drop (full + 1) xs
    conv_lhs => rw [← hsplit]
    rw [Nat.ofDigits_append]
    have hzero : ∀ L : List ℕ, (∀ x ∈ L, x = 0) → Nat.ofDigits (2 ^ b) L = 0 := by
      intro L hL; induction L with
      | nil => rfl
      | cons a t ih =>
        rw [Nat.ofDigits_cons, hL a (by simp), ih (fun x hx => hL x (by simp [hx]))]; simp
    have hdrop0 : Nat.ofDigits (2 ^ b) (xs.drop (full + 1)) = 0 := by
      apply hzero
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      exact hhi (full + 1 + j) (by simp at hj; omega) (by omega)
    rw [hdrop0, mul_zero, add_zero]
  rw [htake, ofDigits_take_succ (2 ^ b) hfull, List.getD_eq_getElem xs 0 hfull]
  have hlo_lim : Limbs b (xs.take full) := fun x hx => hxs x (List.mem_of_mem_take hx)
  have hlo_lt : Nat.ofDigits (2 ^ b) (xs.take full) < (2 ^ b) ^ full := by
    have h1 := Nat.ofDigits_lt_base_pow_length (b := 2 ^ b) (l := xs.take full)
      (lt_of_lt_of_le (by omega) (two_le_pow hb)) (fun x hx => hlo_lim x hx)
    rwa [List.length_take, Nat.min_eq_left (by omega)] at h1
  have hmul : (xs[full] + 1) * (2 ^ b) ^ full ≤ 2 ^ rem * (2 ^ b) ^ full :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  have hpow : 2 ^ rem * (2 ^ b) ^ full = 2 ^ (b * full + rem) := by
    rw [← pow_mul, ← pow_add, add_comm]
  linarith

private theorem randBits_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (randBits rl))
    (hrl : OMeets (Oracle.priv isPriv) w p rl
      (((randLimbsSpec w).withCost fun x _ => Krl * (x.2.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((randBitsSpec w).withCost fun x _ => (Krl + 40) * (x.2.2.length + 1)).toOSpec Unit) := by
  sep_enter ⟨b, totalBits, ys⟩
  have h2b_lt : 2 ^ b < 2 ^ w := Nat.pow_lt_pow_right (by norm_num) h_1
  have h1w : 1 < 2 ^ w := lt_of_le_of_lt (by omega : 1 ≤ 2) (lt_of_le_of_lt (two_le_pow h) h2b_lt)
  sep_step -- rl(dst, n, b)
  have hxs_len : xs.length = ys.length := by assumption
  have hxs_lim : Limbs b xs := by assumption
  sep_step -- full := totalBits / b
  sep_step -- rem := totalBits % b
  sep_step -- if full < n
  · -- full < ys.length
    have hfull_lt : totalBits / b < xs.length := by rw [hxs_len]; exact hcond
    have hrem_lt : totalBits % b < b := Nat.mod_lt totalBits (by omega)
    have h2rem_lt : 2 ^ (totalBits % b) < 2 ^ w :=
      lt_trans (Nat.pow_lt_pow_right (by norm_num) hrem_lt) h2b_lt
    have hshl_rem : 1 <<< (totalBits % b) = 2 ^ (totalBits % b) := by simp [Nat.shiftLeft_eq]
    have hshl_lt : 1 <<< (totalBits % b) < 2 ^ w := by rw [hshl_rem]; exact h2rem_lt
    sep_words
    sep_run -- mem[dst + full] := ...; j := full + 1
    set xs1 := xs.set (totalBits / b) (xs[totalBits / b] % 2 ^ (totalBits % b))
    have hxs1_len : xs1.length = ys.length := by simp [xs1, hxs_len]
    have hxs1_lim : Limbs b xs1 := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      by_cases hif : i = totalBits / b
      · subst hif; rw [List.getElem_set_self]
        exact lt_trans (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_lt_pow_right (by norm_num) hrem_lt)
      · rw [List.getElem_set_ne (Ne.symm hif)]
        exact hxs_lim _ (List.getElem_mem (by simp [xs1] at hi; omega))
    have hxs1_cur : xs1[totalBits / b]'(by omega) < 2 ^ (totalBits % b) := by
      simp only [xs1, List.getElem_set_self]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    sep_while (fun st : ℕ × List ℕ =>
      (⟨[dst, ys.length, b, totalBits, 0, totalBits / b, totalBits % b, st.1], (),
        totalBits / b + 1 ≤ st.1 ∧ st.1 ≤ ys.length ∧ st.2.length = ys.length ∧
          Limbs b st.2 ∧ st.2.getD (totalBits / b) 0 < 2 ^ (totalBits % b) ∧
          (∀ i, i < st.1 → totalBits / b < i → st.2.getD i 0 = 0),
        25 * (ys.length - st.1) + 10,
        [Assn.list dst st.2]⟩ : OSInv Unit))
      (fun st => ys.length - st.1) from (totalBits / b + 1, xs1) with ⟨j, L⟩
    · have hj : j < L.length := by omega
      sep_run
      · intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
        by_cases hij : i = j
        · subst hij; rw [List.getElem_set_self]; exact Nat.two_pow_pos b
        · rw [List.getElem_set_ne (Ne.symm hij)]
          exact hinv_3 _ (List.getElem_mem (by simp at hi; omega))
      · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne (by omega),
          ← List.getD_eq_getElem _ 0 (by omega)]
        exact hinv_4
      · intro i hi hgt
        rw [List.getD_eq_getElem _ 0 (by simp; omega)]
        by_cases hij : i = j
        · subst hij; rw [List.getElem_set_self]
        · rw [List.getElem_set_ne (Ne.symm hij), ← List.getD_eq_getElem _ 0 (by omega)]
          exact hinv_5 i (by omega) hgt
    · have hj_eq : j = ys.length := by omega
      have hlt_tot : Nat.ofDigits (2 ^ b) L < 2 ^ totalBits := by
        have hdiv_add : b * (totalBits / b) + totalBits % b = totalBits := Nat.div_add_mod totalBits b
        rw [← hdiv_add]
        have hcur : L[totalBits / b]'(by omega) < 2 ^ (totalBits % b) := by
          rw [← List.getD_eq_getElem _ 0 (by omega)]; exact hinv_4
        exact ofDigits_masked_lt h hinv_3 (by omega) hrem_lt hcur
          (fun i hi hgt => by rw [← List.getD_eq_getElem _ 0 hi]; exact hinv_5 i (by omega) hgt)
      sep_run
    · simp only [hshl_rem]; rfl
  · -- totalBits / b ≥ ys.length => totalBits = b * ys.length
    have hlt_tot : Nat.ofDigits (2 ^ b) xs < 2 ^ totalBits := by
      have h1 : b * xs.length ≤ totalBits := by
        rw [hxs_len]
        have := Nat.mul_le_mul_left b hcond
        have := Nat.mul_div_le totalBits b
        omega
      calc Nat.ofDigits (2 ^ b) xs < (2 ^ b) ^ xs.length :=
            Nat.ofDigits_lt_base_pow_length (lt_of_lt_of_le (by omega) (two_le_pow h)) hxs_lim
        _ = 2 ^ (b * xs.length) := by rw [← pow_mul]
        _ ≤ 2 ^ totalBits := Nat.pow_le_pow_right (by norm_num) h1
    sep_run

theorem randBits_meetsPriv {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (randBits rl))
    (hrl : MeetsPriv w p rl ((randLimbsSpec w).withCost fun x _ => Krl * (x.2.length + 1))) :
    MeetsPriv w p f ((randBitsSpec w).withCost fun x _ => (Krl + 40) * (x.2.2.length + 1)) :=
  fun isPriv => randBits_omeets isPriv hp (hrl isPriv)

theorem randBits_meets {w : ℕ} {p : Program} {f rl Krl : ℕ}
    (hp : p.procs[f]? = some (randBits rl))
    (hrl : Meets w p rl ((randLimbsSpec w).withCost fun x _ => Krl * (x.2.length + 1))) :
    Meets w p f ((randBitsSpec w).withCost fun x _ => (Krl + 40) * (x.2.2.length + 1)) :=
  meets_iff_omeets_none.mpr <|
    randBits_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hrl)

theorem randBits_meetsPrivO {w : ℕ} {p : Program} {f rl : ℕ}
    (hp : p.procs[f]? = some (randBits rl))
    (hrl : MeetsPrivO w p rl (randLimbsSpec w) fun x _ => x.2.length + 1) :
    MeetsPrivO w p f (randBitsSpec w) fun x _ => x.2.2.length + 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  exact MeetsPrivO.of_meetsPriv (randBits_meetsPriv hp hKrl) ⟨Krl + 40, fun _ => le_rfl⟩

theorem randBits_meetsO {w : ℕ} {p : Program} {f rl : ℕ}
    (hp : p.procs[f]? = some (randBits rl))
    (hrl : MeetsO w p rl (randLimbsSpec w) fun x _ => x.2.length + 1) :
    MeetsO w p f (randBitsSpec w) fun x _ => x.2.2.length + 1 := by
  obtain ⟨Krl, hKrl⟩ := hrl
  exact MeetsO.of_meets (randBits_meets hp hKrl) ⟨Krl + 40, fun _ => le_rfl⟩

/-- Module packaging `randBits` and `randLimbs` (caller before callee). -/
def dictRandMod : Module String :=
  ⟨[("randBits", fun idx => randBits (idx "randLimbs")),
    ("randLimbs", fun _ => randLimbs)]⟩

theorem dictRandMod_meetsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : dictRandMod.Placed p idx) :
    MeetsPrivO w p (idx "randLimbs") (randLimbsSpec w) fun x _ => x.2.length + 1 :=
  randLimbs_meetsPrivO (hp.get (n := "randLimbs") (b := fun _ => randLimbs) (by simp [dictRandMod]))

theorem dictRandMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : dictRandMod.Placed p idx) :
    MeetsO w p (idx "randLimbs") (randLimbsSpec w) fun x _ => x.2.length + 1 :=
  (dictRandMod_meetsPriv hp).meetsO

/-! ### Exact uniformity of `randLimbs` under `WordRAM.coins` -/

/-- Exact list of `n` limbs read by `randLimbs` from tape `ω` starting at `pos` with word size `w`
and limb width `b`. -/
def randLimbsList (ω : ℕ → Bool) (pos w b n : ℕ) : List ℕ :=
  List.ofFn fun i : Fin n => readWord ω (pos + i.1 * w) b

/-- Packed `n * b`-bit integer formed by `randLimbsList ω pos w b n`. -/
def randLimbsVal (ω : ℕ → Bool) (pos w b n : ℕ) : ℕ :=
  Nat.ofDigits (2 ^ b) (randLimbsList ω pos w b n)

theorem randLimbsList_limbs (ω : ℕ → Bool) (pos w b n : ℕ) :
    Limbs b (randLimbsList ω pos w b n) := by
  intro x hx
  simp only [randLimbsList, List.mem_ofFn] at hx
  obtain ⟨i, rfl⟩ := hx
  exact readWord_lt ω (pos + i.1 * w) b

/-- `randLimbsVal ω pos w b n` equals `readWord (subBits w b pos ω) 0 (n * b)`. -/
theorem randLimbsVal_eq_readWord_subBits (ω : ℕ → Bool) (pos w b : ℕ) :
    ∀ n, randLimbsVal ω pos w b n = readWord (subBits w b pos ω) 0 (n * b)
  | 0 => by simp [randLimbsVal, randLimbsList]
  | n + 1 => by
    unfold randLimbsVal randLimbsList
    rw [List.ofFn_succ', List.concat_eq_append, Nat.ofDigits_append, Nat.ofDigits_singleton,
      List.length_ofFn]
    simp only [Fin.val_castSucc, Fin.val_last]
    have ih := randLimbsVal_eq_readWord_subBits ω pos w b n
    unfold randLimbsVal randLimbsList at ih
    rw [ih, ← pow_mul, mul_comm b n, Nat.succ_mul, readWord_add, zero_add]
    congr 2
    exact (readWord_subBits ω w b pos n).symm

/-- `randLimbsVal · pos w b n` depends only on coordinates in `[pos, pos + n * w)`. -/
theorem dependsOn_randLimbsVal (pos w b n : ℕ) (hb : b ≤ w) :
    DependsOn (fun ω => randLimbsVal ω pos w b n) (Set.Ico pos (pos + n * w)) := by
  intro ω₁ ω₂ h
  unfold randLimbsVal randLimbsList
  apply congrArg (Nat.ofDigits (2 ^ b))
  refine List.ofFn_inj.mpr ?_
  funext i
  refine readWord_congr fun j hj1 hj2 => h j ⟨by omega, ?_⟩
  have hi : i.1 + 1 ≤ n := i.2
  have hmul : (i.1 + 1) * w ≤ n * w := Nat.mul_le_mul_right w hi
  rw [Nat.add_mul, one_mul] at hmul
  omega

/-- Under `WordRAM.coins`, `randLimbsVal · pos w b n` is exactly uniform on `[0, 2^(n * b))`. -/
theorem coins_randLimbsVal_eq {pos w b n v : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w)
    (hv : v < 2 ^ (n * b)) :
    coins {ω | randLimbsVal ω pos w b n = v} = (2 ^ (n * b) : ENNReal)⁻¹ := by
  have hmeas_set : MeasurableSet {ω : ℕ → Bool | readWord ω 0 (n * b) = v} :=
    measurableSet_of_dependsOn_finite (Set.finite_Ico 0 (0 + n * b)) fun ω₁ ω₂ h => by
      have hrw : readWord ω₁ 0 (n * b) = readWord ω₂ 0 (n * b) := dependsOn_readWord 0 (n * b) h
      change (readWord ω₁ 0 (n * b) = v) = (readWord ω₂ 0 (n * b) = v)
      rw [hrw]
  have hpre : {ω | randLimbsVal ω pos w b n = v} =
      subBits w b pos ⁻¹' {ω | readWord ω 0 (n * b) = v} := by
    ext ω; simp [randLimbsVal_eq_readWord_subBits]
  have hmeas_sub : Measurable (subBits w b pos) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [hpre]
  have hmap := coins_map_subBits pos (by omega) hbw
  have happ : (coins.map (subBits w b pos)) {ω | readWord ω 0 (n * b) = v} =
      coins (subBits w b pos ⁻¹' {ω | readWord ω 0 (n * b) = v}) :=
    Measure.map_apply hmeas_sub hmeas_set
  rw [← happ, hmap]
  exact coins_readWord_eq 0 (n * b) v hv

/-- Under `WordRAM.coins`, the probability that `randLimbsVal` lands in any subset `S ⊆ [0, 2^(n * b))`
is `S.card / 2^(n * b)`. -/
theorem coins_randLimbsVal_mem {pos w b n : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w)
    (S : Finset ℕ) (hS : ∀ v ∈ S, v < 2 ^ (n * b)) :
    coins {ω | randLimbsVal ω pos w b n ∈ S} = (S.card : ENNReal) * (2 ^ (n * b) : ENNReal)⁻¹ := by
  have hunion : {ω | randLimbsVal ω pos w b n ∈ S} =
      ⋃ v ∈ S, {ω | randLimbsVal ω pos w b n = v} := by
    ext ω; simp
  rw [hunion, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun v hv => coins_randLimbsVal_eq hb hbw (hS v hv),
      Finset.sum_const, nsmul_eq_mul]
  · intro u _ v _ huv
    change Disjoint {ω | randLimbsVal ω pos w b n = u} {ω | randLimbsVal ω pos w b n = v}
    rw [Set.disjoint_left]
    intro ω hu hv; exact huv (hu.symm.trans hv)
  · intro v _
    exact measurableSet_of_dependsOn_finite (Set.finite_Ico pos (pos + n * w)) fun ω₁ ω₂ h => by
      have hrw : randLimbsVal ω₁ pos w b n = randLimbsVal ω₂ pos w b n :=
        dependsOn_randLimbsVal pos w b n hbw h
      change (randLimbsVal ω₁ pos w b n = v) = (randLimbsVal ω₂ pos w b n = v)
      rw [hrw]

/-- Packed `totalBits`-bit integer read by `randBits` from tape `ω` starting at `pos`. -/
def randBitsVal (ω : ℕ → Bool) (pos w b n totalBits : ℕ) : ℕ :=
  randLimbsVal ω pos w b n % 2 ^ totalBits

private theorem readWord_mod_two_pow (ω : ℕ → Bool) (pos : ℕ) {m k : ℕ} (hmk : m ≤ k) :
    readWord ω pos k % 2 ^ m = readWord ω pos m := by
  obtain ⟨d, rfl⟩ : ∃ d, k = m + d := ⟨k - m, by omega⟩
  rw [readWord_add, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (readWord_lt ω pos m)

theorem randBitsVal_eq_readWord_subBits (ω : ℕ → Bool) (pos w b n totalBits : ℕ)
    (htot : totalBits ≤ n * b) :
    randBitsVal ω pos w b n totalBits = readWord (subBits w b pos ω) 0 totalBits := by
  unfold randBitsVal
  rw [randLimbsVal_eq_readWord_subBits, readWord_mod_two_pow _ _ htot]

theorem dependsOn_randBitsVal (pos w b n totalBits : ℕ) (hb : b ≤ w) :
    DependsOn (fun ω => randBitsVal ω pos w b n totalBits) (Set.Ico pos (pos + n * w)) := by
  intro ω₁ ω₂ h
  dsimp only [randBitsVal]
  have h1 : randLimbsVal ω₁ pos w b n = randLimbsVal ω₂ pos w b n :=
    dependsOn_randLimbsVal pos w b n hb h
  rw [h1]

/-- Under `WordRAM.coins`, `randBitsVal · pos w b n totalBits` is exactly uniform on
`[0, 2^totalBits)` whenever `totalBits ≤ n * b`. -/
theorem coins_randBitsVal_eq {pos w b n totalBits v : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w)
    (htot : totalBits ≤ n * b) (hv : v < 2 ^ totalBits) :
    coins {ω | randBitsVal ω pos w b n totalBits = v} = (2 ^ totalBits : ENNReal)⁻¹ := by
  have hmeas_set : MeasurableSet {ω : ℕ → Bool | readWord ω 0 totalBits = v} :=
    measurableSet_of_dependsOn_finite (Set.finite_Ico 0 (0 + totalBits)) fun ω₁ ω₂ h => by
      have hrw : readWord ω₁ 0 totalBits = readWord ω₂ 0 totalBits := dependsOn_readWord 0 totalBits h
      change (readWord ω₁ 0 totalBits = v) = (readWord ω₂ 0 totalBits = v)
      rw [hrw]
  have hpre : {ω | randBitsVal ω pos w b n totalBits = v} =
      subBits w b pos ⁻¹' {ω | readWord ω 0 totalBits = v} := by
    ext ω; simp [randBitsVal_eq_readWord_subBits _ _ _ _ _ _ htot]
  have hmeas_sub : Measurable (subBits w b pos) :=
    Measurable.of_eval fun i => measurable_pi_apply _
  rw [hpre]
  have hmap := coins_map_subBits pos (by omega) hbw
  have happ : (coins.map (subBits w b pos)) {ω | readWord ω 0 totalBits = v} =
      coins (subBits w b pos ⁻¹' {ω | readWord ω 0 totalBits = v}) :=
    Measure.map_apply hmeas_sub hmeas_set
  rw [← happ, hmap]
  exact coins_readWord_eq 0 totalBits v hv

theorem coins_randBitsVal_mem {pos w b n totalBits : ℕ} (hb : 1 ≤ b) (hbw : b ≤ w)
    (htot : totalBits ≤ n * b) (S : Finset ℕ) (hS : ∀ v ∈ S, v < 2 ^ totalBits) :
    coins {ω | randBitsVal ω pos w b n totalBits ∈ S} =
      (S.card : ENNReal) * (2 ^ totalBits : ENNReal)⁻¹ := by
  have hunion : {ω | randBitsVal ω pos w b n totalBits ∈ S} =
      ⋃ v ∈ S, {ω | randBitsVal ω pos w b n totalBits = v} := by
    ext ω; simp
  rw [hunion, measure_biUnion_finset]
  · rw [Finset.sum_congr rfl fun v hv => coins_randBitsVal_eq hb hbw htot (hS v hv),
      Finset.sum_const, nsmul_eq_mul]
  · intro u _ v _ huv
    change Disjoint {ω | randBitsVal ω pos w b n totalBits = u}
      {ω | randBitsVal ω pos w b n totalBits = v}
    rw [Set.disjoint_left]
    intro ω hu hv; exact huv (hu.symm.trans hv)
  · intro v _
    exact measurableSet_of_dependsOn_finite (Set.finite_Ico pos (pos + n * w)) fun ω₁ ω₂ h => by
      have hrw : randBitsVal ω₁ pos w b n totalBits = randBitsVal ω₂ pos w b n totalBits :=
        dependsOn_randBitsVal pos w b n totalBits hbw h
      change (randBitsVal ω₁ pos w b n totalBits = v) = (randBitsVal ω₂ pos w b n totalBits = v)
      rw [hrw]

end Vizing.Dict
