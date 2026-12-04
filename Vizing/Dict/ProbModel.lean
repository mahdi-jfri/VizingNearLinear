module

public import Vizing.Dict.HashMath
public import Vizing.Dict.PrimeMath
public import Vizing.Dict.MomentMath
public import Vizing.Dict.GeomMath
public import Vizing.Dict.ModelBounds
import Mathlib.Tactic

/-!
# Combined `O(1 / k^7)` failure probability bounds for the dictionary model

Combines the seven bad-event bounds for `k ≥ K0 = 4096`:
1. `card_badZ_le` (`Bad_z`): multiply-shift universe-reduction collisions (`≤ 1 / k^8`).
2. `primeFind_fail_prob_le` & `coeffSample_fail_prob_le` (`Bad_p`): prime finding and bounded
   rejection sampling of polynomial coefficients (`≤ 401 / k^8` and `≤ 88 / k^8`).
3. `card_badSpace_le` (`Bad_space`): `∑ B_i^2 > 10 * k` via padded `r = 8` moment (`≤ C_space / k^8`).
4. `card_badMax_le` (`Bad_max`): `∃ c < s, B_c ≥ dictMaxBucket k` (`≤ 2 / k^9`).
5. `card_badBlocks_le` (`Bad_blocks`): `∃` block `J` of length `b = ⌊√k/2⌋` with
   `∑_{x ∈ J} B_{h(x)} ≥ 7 * b` (`≤ C_blocks / k^8`).
6. `fin_adaptive_geom_tail_le` & `badQueue_interval_prob_le` (`Bad_queue`): finite-horizon
   adaptive geometric supermartingale on `Fin N → Fin D` (`≤ C_queue / k^8` after union bound).
7. `card_badQ_le` (`Bad_Q`): capacity-20 overflow buffer `Q_tab` (`≤ 4 / k^8`).
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-! ### 1. `Bad_z`: Universe-reduction collisions -/

/-- For any finite set `K` of key pairs in `[0, 2^m)^2` with `K.card ≤ k` and `q = dictQ k ≤ m`,
the number of `(a1, a2) ∈ [0, 2^(2m))^2` for which `mulShiftPair m q a1 a2` is not injective on `K`
satisfies `#{bad} * k^8 ≤ (2^(2m))^2`. -/
theorem card_badZ_le {k m : ℕ} (hk : 1 ≤ k) (hqm : dictQ k ≤ m)
    {K : Finset (ℕ × ℕ)} (hK_card : K.card ≤ k)
    (hK_lt : ∀ x ∈ K, x.1 < 2 ^ m ∧ x.2 < 2 ^ m) :
    (((Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))).filter fun a =>
      ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m (dictQ k) a.1 a.2 x.1 x.2 =
        mulShiftPair m (dictQ k) a.1 a.2 y.1 y.2).card * k ^ 8 ≤
      2 ^ (2 * m) * 2 ^ (2 * m) := by
  set q := dictQ k
  set R := (Finset.range (2 ^ (2 * m))) ×ˢ (Finset.range (2 ^ (2 * m)))
  -- Each colliding unordered pair appears twice in `K ×ˢ K`; bound directly via `K ×ˢ K` with
  -- `x ≠ y` or even simpler: use a `≤`-order to avoid factor of 2, or just `K.offDiag`.
  -- Actually `K.offDiag` has `card ≤ k^2`, and each ordered pair `(x, y)` with `x < y` (lex)
  -- counts at most `k^2 / 2` pairs!
  let pairs := (K ×ˢ K).filter fun p => p.1.1 < p.2.1 ∨ (p.1.1 = p.2.1 ∧ p.1.2 < p.2.2)
  have hpairs_card : 2 * pairs.card ≤ K.card * K.card := by
    let rev : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p => (p.2, p.1)
    have hdisj : Disjoint pairs (pairs.image rev) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [pairs, rev, mem_filter, mem_image, mem_product] at hp1 hp2
      rcases hp2 with ⟨⟨a, b⟩, ⟨⟨_, _⟩, hab⟩, hrev⟩
      subst hrev; simp only at hp1 hab; omega
    have hsub : pairs ∪ pairs.image rev ⊆ K ×ˢ K := by
      intro p hp
      rcases mem_union.mp hp with h1 | h2
      · exact (mem_filter.mp h1).1
      · rcases mem_image.mp h2 with ⟨⟨a, b⟩, hab, rfl⟩
        have hmem := mem_product.mp (mem_filter.mp hab).1
        exact mem_product.mpr ⟨hmem.2, hmem.1⟩
    have himg : (pairs.image rev).card = pairs.card :=
      Finset.card_image_of_injective _ fun ⟨a, b⟩ ⟨c, d⟩ h => by
        simp only [rev, Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, himg, Finset.card_product] at hle
    omega
  have hsub_bad :
      (R.filter fun a => ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m q a.1 a.2 x.1 x.2 = mulShiftPair m q a.1 a.2 y.1 y.2) ⊆
      pairs.biUnion fun p => R.filter fun a =>
        mulShiftPair m q a.1 a.2 p.1.1 p.1.2 = mulShiftPair m q a.1 a.2 p.2.1 p.2.2 := by
    intro a ha
    simp only [mem_filter, mem_biUnion] at ha ⊢
    obtain ⟨haR, x, hx, y, hy, hne, hcol⟩ := ha
    rcases lt_trichotomy x.1 y.1 with hlt | heq | hgt
    · exact ⟨(x, y), by simp [pairs, hx, hy, hlt], haR, hcol⟩
    · rcases lt_trichotomy x.2 y.2 with hlt2 | heq2 | hgt2
      · exact ⟨(x, y), by simp [pairs, hx, hy, heq, hlt2], haR, hcol⟩
      · exact absurd (Prod.ext heq heq2) hne
      · exact ⟨(y, x), by simp [pairs, hx, hy, heq.symm, hgt2], haR, hcol.symm⟩
    · exact ⟨(y, x), by simp [pairs, hx, hy, hgt], haR, hcol.symm⟩
  have hbad_le :
      (R.filter fun a => ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m q a.1 a.2 x.1 x.2 = mulShiftPair m q a.1 a.2 y.1 y.2).card ≤
      pairs.card * (2 * 2 ^ (2 * m) * 2 ^ (2 * m - q)) := by
    calc _ ≤ (pairs.biUnion fun p => R.filter fun a =>
            mulShiftPair m q a.1 a.2 p.1.1 p.1.2 = mulShiftPair m q a.1 a.2 p.2.1 p.2.2).card :=
          Finset.card_le_card hsub_bad
      _ ≤ ∑ p ∈ pairs, (R.filter fun a =>
            mulShiftPair m q a.1 a.2 p.1.1 p.1.2 = mulShiftPair m q a.1 a.2 p.2.1 p.2.2).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (2 * 2 ^ (2 * m) * 2 ^ (2 * m - q)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [pairs, mem_filter, mem_product] at hp
          have h1 := hK_lt p.1 hp.1.1
          have h2 := hK_lt p.2 hp.1.2
          have hne : p.1 ≠ p.2 := by
            intro h; rcases hp.2 with hlt | ⟨_, hlt⟩ <;> rw [h] at hlt <;> omega
          exact mulShiftPair_collision_card hqm h1.1 h1.2 h2.1 h2.2 hne
      _ = pairs.card * (2 * 2 ^ (2 * m) * 2 ^ (2 * m - q)) := by simp
  have h2q : k ^ 10 ≤ 2 ^ q := le_of_lt (dictTwoPowQ_gt hk)
  have hpow_mul : 2 ^ (2 * m - q) * 2 ^ q = 2 ^ (2 * m) := by
    rw [← pow_add]; congr 1; omega
  have hkk : K.card * K.card ≤ k ^ 2 := by
    rw [sq]; exact Nat.mul_le_mul hK_card hK_card
  -- Multiply by `2^q`: `bad * k^8 * 2^q ≤ 2 * pairs * 2^(2m) * 2^(2m) * k^8 ≤ k^10 * 2^(2m)^2 ≤ 2^q * 2^(2m)^2`.
  have hmul :
      (R.filter fun a => ∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
        mulShiftPair m q a.1 a.2 x.1 x.2 = mulShiftPair m q a.1 a.2 y.1 y.2).card *
        k ^ 8 * 2 ^ q ≤
      2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ q := by
    calc _ ≤ (pairs.card * (2 * 2 ^ (2 * m) * 2 ^ (2 * m - q))) * k ^ 8 * 2 ^ q := by
            gcongr
      _ = (2 * pairs.card) * k ^ 8 * 2 ^ (2 * m) * (2 ^ (2 * m - q) * 2 ^ q) := by ring
      _ = (2 * pairs.card) * k ^ 8 * 2 ^ (2 * m) * 2 ^ (2 * m) := by rw [hpow_mul]
      _ ≤ (k ^ 2) * k ^ 8 * 2 ^ (2 * m) * 2 ^ (2 * m) := by gcongr; omega
      _ = 2 ^ (2 * m) * 2 ^ (2 * m) * k ^ 10 := by ring
      _ ≤ 2 ^ (2 * m) * 2 ^ (2 * m) * 2 ^ q := by gcongr
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos q)

/-! ### 2. `Bad_p`: Prime finding and coefficient rejection sampling -/

/-- Elementary inequality `(1 - x)^N ≤ exp(-N * x)` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_le_exp {x : ℝ} (_hx : 0 ≤ x) (hx1 : x ≤ 1) (N : ℕ) :
    (1 - x) ^ N ≤ Real.exp (-(N : ℝ) * x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 : (1 - x) ^ N ≤ (Real.exp (-x)) ^ N :=
    pow_le_pow_left₀ (by linarith) h1 N
  rw [← Real.exp_nat_mul] at h2
  convert h2 using 2; ring

/-- For `k ≥ 1`, `exp(-10 * (log₂ k + 1)) ≤ 1 / k^10`. -/
theorem exp_neg_ten_logk_le {k : ℕ} (hk : 1 ≤ k) :
    Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ)) ≤ 1 / ((k : ℝ) ^ 10) := by
  have h2 : (k : ℝ) < (2 : ℝ) ^ (dictLogK k + 1) := by
    exact_mod_cast dictS_gt hk
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlog : Real.log (k : ℝ) ≤ ((dictLogK k + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (k : ℝ) ≤ Real.log ((2 : ℝ) ^ (dictLogK k + 1)) :=
      Real.log_le_log hkpos h2.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    nlinarith
  have hmul : -10 * ((dictLogK k + 1 : ℕ) : ℝ) ≤ -10 * Real.log (k : ℝ) := by linarith
  calc Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ))
      ≤ Real.exp (-10 * Real.log (k : ℝ)) := Real.exp_le_exp.mpr hmul
    _ = Real.exp (Real.log (((k : ℝ) ^ 10)⁻¹)) := by
        congr 1; rw [Real.log_inv, Real.log_pow]; ring
    _ = 1 / ((k : ℝ) ^ 10) := by
        rw [Real.exp_log (by positivity), one_div]

/-- Failure bound for prime finding (`T_cand = dictPrimeCands k`, `R_mr = dictMRRounds k`):
1. Probability no prime is sampled in `T_cand` independent draws from the odd integers in
   `[2^q, 2^(q + 3))` is `≤ 1 / k^10`.
2. Probability a fixed odd composite passes `R_mr` independent Miller–Rabin witnesses from
   `[0, 2^(q + 3))` is `≤ 1 / k^10`.
3. Combined union bound over all `T_cand` candidates is `≤ 401 / k^8`. -/
theorem primeFind_fail_prob_le {k : ℕ} (hk : K0 ≤ k) :
    (1 - 1 / (4 * (dictQ k : ℝ))) ^ dictPrimeCands k +
      (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k ≤
    401 / ((k : ℝ) ^ 8) := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hq : 130 ≤ dictQ k := dictQ_ge hk
  have hq_pos : (0 : ℝ) < (dictQ k : ℝ) := by exact_mod_cast (by omega : 0 < dictQ k)
  have hq_r : (130 : ℝ) ≤ (dictQ k : ℝ) := by exact_mod_cast hq
  have h1 : (1 - 1 / (4 * (dictQ k : ℝ))) ^ dictPrimeCands k ≤ 1 / ((k : ℝ) ^ 10) := by
    calc (1 - 1 / (4 * (dictQ k : ℝ))) ^ dictPrimeCands k
        ≤ Real.exp (-(dictPrimeCands k : ℝ) * (1 / (4 * (dictQ k : ℝ)))) :=
          one_sub_pow_le_exp (by positivity) (by
            rw [div_le_one (by positivity)]; linarith) _
      _ = Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
          congr 1; simp only [dictPrimeCands]; push_cast; field_simp; ring
      _ ≤ 1 / ((k : ℝ) ^ 10) := exp_neg_ten_logk_le hk1
  have h2 : (31 / 32 : ℝ) ^ dictMRRounds k ≤ 1 / ((k : ℝ) ^ 10) := by
    calc (31 / 32 : ℝ) ^ dictMRRounds k
        = (1 - 1 / 32 : ℝ) ^ dictMRRounds k := by norm_num
      _ ≤ Real.exp (-(dictMRRounds k : ℝ) * (1 / 32 : ℝ)) :=
          one_sub_pow_le_exp (by norm_num) (by norm_num) _
      _ = Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
          congr 1; simp only [dictMRRounds]; push_cast; ring
      _ ≤ 1 / ((k : ℝ) ^ 10) := exp_neg_ten_logk_le hk1
  -- Bound `dictPrimeCands k = 400 * (logk + 1)^2 ≤ 400 * k^2` (since `logk + 1 ≤ k`).
  have hlog_le : dictLogK k + 1 ≤ k := by
    have hpow : 2 ^ dictLogK k ≤ k := Nat.pow_log_le_self 2 (show k ≠ 0 by omega)
    have hlin : ∀ n, n + 1 ≤ 2 ^ n := fun n => by
      induction n with
      | zero => norm_num
      | succ n ih => rw [pow_succ]; omega
    exact le_trans (hlin (dictLogK k)) hpow
  have htc_le : (dictPrimeCands k : ℝ) ≤ 400 * (k : ℝ) ^ 2 := by
    have hnat : dictPrimeCands k ≤ 400 * k ^ 2 := by
      unfold dictPrimeCands dictQ
      have hsq : (dictLogK k + 1) * (dictLogK k + 1) ≤ k * k :=
        Nat.mul_le_mul hlog_le hlog_le
      calc 40 * (10 * (dictLogK k + 1)) * (dictLogK k + 1)
          = 400 * ((dictLogK k + 1) * (dictLogK k + 1)) := by ring
        _ ≤ 400 * (k * k) := Nat.mul_le_mul_left 400 hsq
        _ = 400 * k ^ 2 := by ring
    exact_mod_cast hnat
  have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk8 : (0 : ℝ) < (k : ℝ) ^ 8 := by positivity
  have hk2_ge : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ hk_r
  have hk8_le_10 : (k : ℝ) ^ 8 ≤ (k : ℝ) ^ 10 := by
    calc (k : ℝ) ^ 8 = (k : ℝ) ^ 8 * 1 := by ring
      _ ≤ (k : ℝ) ^ 8 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hk2_ge hk8.le
      _ = (k : ℝ) ^ 10 := by ring
  have h1a : 1 / (k : ℝ) ^ 10 ≤ 1 / (k : ℝ) ^ 8 := one_div_le_one_div_of_le hk8 hk8_le_10
  have h2a : (400 * (k : ℝ) ^ 2) * (1 / (k : ℝ) ^ 10) = 400 / (k : ℝ) ^ 8 := by
    have hk2_ne : (k : ℝ) ^ 2 ≠ 0 := by positivity
    rw [show (k : ℝ) ^ 10 = (k : ℝ) ^ 2 * (k : ℝ) ^ 8 by ring]
    field_simp
  calc (1 - 1 / (4 * (dictQ k : ℝ))) ^ dictPrimeCands k +
        (dictPrimeCands k : ℝ) * (31 / 32 : ℝ) ^ dictMRRounds k
      ≤ 1 / (k : ℝ) ^ 10 + (400 * (k : ℝ) ^ 2) * (1 / (k : ℝ) ^ 10) := by gcongr
    _ ≤ 1 / (k : ℝ) ^ 8 + 400 / (k : ℝ) ^ 8 := by linarith
    _ = 401 / (k : ℝ) ^ 8 := by ring

/-- Failure bound for bounded rejection sampling of `d` polynomial coefficients from `[0, 2^(q+3))`
modulo `p ≥ 2^q` (`dictCoeffTrials k = 80 * (logk + 1)` trials per coefficient):
`d * (7 / 8)^{dictCoeffTrials k} ≤ d / k^10`. -/
theorem coeffSample_fail_prob_le {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    (d : ℝ) * (7 / 8 : ℝ) ^ dictCoeffTrials k ≤ (d : ℝ) / ((k : ℝ) ^ 10) := by
  have h1 : (7 / 8 : ℝ) ^ dictCoeffTrials k ≤ 1 / ((k : ℝ) ^ 10) := by
    calc (7 / 8 : ℝ) ^ dictCoeffTrials k
        = (1 - 1 / 8 : ℝ) ^ dictCoeffTrials k := by norm_num
      _ ≤ Real.exp (-(dictCoeffTrials k : ℝ) * (1 / 8 : ℝ)) :=
          one_sub_pow_le_exp (by norm_num) (by norm_num) _
      _ = Real.exp (-10 * ((dictLogK k + 1 : ℕ) : ℝ)) := by
          congr 1; simp only [dictCoeffTrials]; push_cast; ring
      _ ≤ 1 / ((k : ℝ) ^ 10) := exp_neg_ten_logk_le hk
  calc (d : ℝ) * (7 / 8 : ℝ) ^ dictCoeffTrials k
      ≤ (d : ℝ) * (1 / ((k : ℝ) ^ 10)) := by gcongr
    _ = (d : ℝ) / ((k : ℝ) ^ 10) := by ring

/-! ### 3. `Bad_space`: `∑ B_i^2 > 10 * k` via padded `r = 8` moment -/

/-- Constant for `Bad_space`. -/
def C_badSpace : ℕ := 16 ^ 32 * 64 ^ 8

/-- **Sum of squared bucket loads equals sum of loads over keys**:
`∑ c ∈ range s, (bucketLoad s K a c)^2 = ∑ x ∈ K, bucketLoad s K a (polyHash s a x)`. -/
theorem sum_bucketLoad_sq_eq {p d s : ℕ} (hs : 0 < s) (K : Finset (ZMod p))
    (a : Fin d → ZMod p) :
    ∑ c ∈ Finset.range s, bucketLoad s K a c ^ 2 =
      ∑ x ∈ K, bucketLoad s K a (polyHash s a x) := by
  have hpart : ∀ x ∈ K, polyHash s a x ∈ Finset.range s := fun x _ =>
    Finset.mem_range.mpr (Nat.mod_lt _ hs)
  rw [← Finset.sum_fiberwise_of_maps_to hpart (f := fun x => bucketLoad s K a (polyHash s a x))]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hcongr : ∑ x ∈ K.filter (fun x => polyHash s a x = c), bucketLoad s K a (polyHash s a x) =
      ∑ _x ∈ K.filter (fun x => polyHash s a x = c), bucketLoad s K a c :=
    Finset.sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
  rw [hcongr, Finset.sum_const, smul_eq_mul, sq]; rfl

/-- **`Bad_space` bound**: for `k ≥ K0`, prime `p ≥ 2^(dictQ k)`, `s = dictS k`, `d = dictD = 68`,
and ANY `K : Finset (ZMod p)` with `K.card ≤ k`:
`#{a | 10 * k < ∑ c < s, (bucketLoad s K a c)^2} * k^8 ≤ p^d * C_badSpace`. -/
theorem card_badSpace_le {k p : ℕ} [Fact p.Prime] (hk : K0 ≤ k) (hp : 2 ^ dictQ k ≤ p)
    (K : Finset (ZMod p)) (hK : K.card ≤ k) :
    ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
      10 * k < ∑ c ∈ Finset.range (dictS k), bucketLoad (dictS k) K a c ^ 2).card * k ^ 8 ≤
      p ^ dictD * C_badSpace := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs_pos : 0 < dictS k := by have := dictS_gt hk1; omega
  have hsp : dictS k ≤ p := by
    have h1 := dictS_le hk1
    have h2 := dictTwoPowQ_gt hk1
    have h3 : 2 * k ≤ k ^ 10 := by
      have : 2 ≤ k := by unfold K0 at hk; omega
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := by ring
        _ ≤ k ^ 10 := Nat.pow_le_pow_right hk1 (by norm_num)
    omega
  -- Pad `K` to a superset `K' ⊇ K` of exact cardinality `k` (possible since `k ≤ p = card (ZMod p)`).
  have hkp : k ≤ (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    have := dictS_gt hk1; omega
  obtain ⟨K', hKK', hK'_card⟩ : ∃ K' : Finset (ZMod p), K ⊆ K' ∧ K'.card = k := by
    have hdiff_card : k - K.card ≤ ((Finset.univ : Finset (ZMod p)) \ K).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ K)]
      omega
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hdiff_card
    refine ⟨K ∪ T, Finset.subset_union_left, ?_⟩
    have hdisj : Disjoint K T :=
      Finset.disjoint_left.mpr fun x hx hTx => (Finset.mem_sdiff.mp (hTsub hTx)).2 hx
    rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega
  have hK'_le_s : K'.card ≤ dictS k := by rw [hK'_card]; exact le_of_lt (dictS_gt hk1)
  have hsub :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        10 * k < ∑ c ∈ Finset.range (dictS k), bucketLoad (dictS k) K a c ^ 2) ⊆
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        7 * K'.card ≤ ∑ x ∈ K', bucketLoad (dictS k) K' a (polyHash (dictS k) a x)) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha ⊢
    rw [← sum_bucketLoad_sq_eq hs_pos K' a, hK'_card]
    have hmono : ∑ c ∈ Finset.range (dictS k), bucketLoad (dictS k) K a c ^ 2 ≤
        ∑ c ∈ Finset.range (dictS k), bucketLoad (dictS k) K' a c ^ 2 := by
      refine Finset.sum_le_sum fun c _ => Nat.pow_le_pow_left ?_ 2
      exact Finset.card_le_card (Finset.filter_subset_filter _ hKK')
    omega
  have hbound := card_blockLoad_ge_le (p := p) (d := dictD) (s := dictS k) (r := 8)
    hs_pos hsp (by norm_num) (by unfold dictD; omega) (I := K') (K := K')
    (Finset.Subset.refl _) (by rw [hK'_card]; exact hk1) hK'_le_s
  rw [hK'_card] at hbound
  calc _ ≤ ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
            7 * K'.card ≤ ∑ x ∈ K', bucketLoad (dictS k) K' a (polyHash (dictS k) a x)).card * k ^ 8 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ p ^ dictD * (2 * 8) ^ (4 * 8) * 64 ^ 8 := by rwa [hK'_card]
    _ = p ^ dictD * C_badSpace := by unfold C_badSpace; ring

/-! ### 4. `Bad_max`: Max bucket load `≥ 10 * (⌊k^{1/4}⌋ + 1)` -/

/-- **`Bad_max` bound**: for `k ≥ K0`, prime `p ≥ 2^(dictQ k)`, `s = dictS k`, `d = dictD = 68`,
and `K : Finset (ZMod p)` with `K.card ≤ k`:
`#{a | ∃ c < s, dictMaxBucket k ≤ bucketLoad s K a c} * k^9 ≤ 2 * p^d`. -/
theorem card_badMax_le {k p : ℕ} [Fact p.Prime] (hk : K0 ≤ k) (hp : 2 ^ dictQ k ≤ p)
    (K : Finset (ZMod p)) (hK : K.card ≤ k) :
    ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
      ∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) K a c).card * k ^ 9 ≤
      2 * p ^ dictD := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs_pos : 0 < dictS k := by have := dictS_gt hk1; omega
  have hsp : dictS k ≤ p := by
    have h1 := dictS_le hk1
    have h2 := dictTwoPowQ_gt hk1
    have h3 : 2 * k ≤ k ^ 10 := by
      have : 2 ≤ k := by unfold K0 at hk; omega
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := by ring
        _ ≤ k ^ 10 := Nat.pow_le_pow_right hk1 (by norm_num)
    omega
  set s := dictS k
  set B := dictMaxBucket k
  -- Lower-bound `(B - 40)^40 ≥ 5^40 * k^10 ≥ 2^40 * k^10`.
  have hr4 : 8 ≤ Nat.sqrt (Nat.sqrt k) := dictSqrt4_ge hk
  have hB_sub : 5 * (Nat.sqrt (Nat.sqrt k) + 1) ≤ B - 40 := by unfold B dictMaxBucket; omega
  have hk_lt_r4 : k < (Nat.sqrt (Nat.sqrt k) + 1) ^ 4 := by
    have h1 : k < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
    have h2 : Nat.sqrt k < (Nat.sqrt (Nat.sqrt k) + 1) ^ 2 := by
      rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt k)
    calc k < (Nat.sqrt k + 1) ^ 2 := h1
      _ ≤ ((Nat.sqrt (Nat.sqrt k) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (Nat.sqrt (Nat.sqrt k) + 1) ^ 4 := by ring
  have hB40_ge : 2 ^ 40 * k ^ 10 ≤ (B - 40) ^ 40 := by
    calc 2 ^ 40 * k ^ 10
        ≤ 5 ^ 40 * ((Nat.sqrt (Nat.sqrt k) + 1) ^ 4) ^ 10 :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (by norm_num) 40)
            (Nat.pow_le_pow_left (le_of_lt hk_lt_r4) 10)
      _ = (5 * (Nat.sqrt (Nat.sqrt k) + 1)) ^ 40 := by ring
      _ ≤ (B - 40) ^ 40 := Nat.pow_le_pow_left hB_sub 40
  -- Per-bucket bound: `#{a | B ≤ load(c)} * k^10 ≤ p^d`.
  have hper : ∀ c ∈ Finset.range s,
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        B ≤ bucketLoad s K a c).card * k ^ 10 ≤ p ^ dictD := by
    intro c _
    have hKs : K.card ≤ s := le_trans hK (le_of_lt (dictS_gt hk1))
    have h1 := card_bucketLoad_ge_le (p := p) (d := dictD) (t := 40) (s := s) (M := B)
      hs_pos hsp (by unfold dictD; omega) hKs c
    have hmul : ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        B ≤ bucketLoad s K a c).card * k ^ 10 * 2 ^ 40 ≤ p ^ dictD * 2 ^ 40 := by
      calc _ = ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              B ≤ bucketLoad s K a c).card * (2 ^ 40 * k ^ 10) := by ring
        _ ≤ ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              B ≤ bucketLoad s K a c).card * (B - 40) ^ 40 := by gcongr
        _ ≤ 2 ^ 40 * p ^ dictD := h1
        _ = p ^ dictD * 2 ^ 40 := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  -- Union bound over `c ∈ range s`, using `s ≤ 2 * k`.
  have hsub :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        ∃ c < s, B ≤ bucketLoad s K a c) ⊆
      (Finset.range s).biUnion fun c =>
        (Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a => B ≤ bucketLoad s K a c := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_range] at ha ⊢
    exact ha
  have hunion :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        ∃ c < s, B ≤ bucketLoad s K a c).card * k ^ 10 ≤ s * p ^ dictD := by
    calc _ ≤ ((Finset.range s).biUnion fun c =>
            (Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              B ≤ bucketLoad s K a c).card * k ^ 10 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ c ∈ Finset.range s,
            ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              B ≤ bucketLoad s K a c).card) * k ^ 10 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ c ∈ Finset.range s,
            ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              B ≤ bucketLoad s K a c).card * k ^ 10 := Finset.sum_mul _ _ _
      _ ≤ ∑ _c ∈ Finset.range s, p ^ dictD := Finset.sum_le_sum hper
      _ = s * p ^ dictD := by simp
  have hs_le : s ≤ 2 * k := dictS_le hk1
  have hmul : ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
      ∃ c < s, B ≤ bucketLoad s K a c).card * k ^ 9 * k ≤ (2 * p ^ dictD) * k := by
    calc _ = ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
            ∃ c < s, B ≤ bucketLoad s K a c).card * k ^ 10 := by ring
      _ ≤ s * p ^ dictD := hunion
      _ ≤ (2 * k) * p ^ dictD := Nat.mul_le_mul_right _ hs_le
      _ = (2 * p ^ dictD) * k := by ring
  exact Nat.le_of_mul_le_mul_right hmul hk1

/-! ### 5. `Bad_blocks`: Aligned blocks of length `b = ⌊√k / 2⌋` -/

/-- Constant for `Bad_blocks`. -/
def C_badBlocks : ℕ := 9 * 9 ^ 8 * 34 ^ 68 * 64 ^ 17

/-- **`Bad_blocks` bound**: for `k ≥ K0`, prime `p ≥ 2^(dictQ k)`, `s = dictS k`, `d = dictD = 68`,
`K : Finset (ZMod p)` with `K.card ≤ k`, and any family `blocks` of at most `3 * Nat.sqrt k`
subsets of `K`, each of exact cardinality `dictBlockLen k`:
`#{a | ∃ J ∈ blocks, 7 * b ≤ ∑ x ∈ J, B_{h(x)}} * k^8 ≤ p^d * C_badBlocks`. -/
theorem card_badBlocks_le {k p : ℕ} [Fact p.Prime] (hk : K0 ≤ k) (hp : 2 ^ dictQ k ≤ p)
    (K : Finset (ZMod p)) (hK : K.card ≤ k)
    (blocks : Finset (Finset (ZMod p)))
    (hblocks_card : blocks.card ≤ 3 * Nat.sqrt k)
    (hblocks_sub : ∀ J ∈ blocks, J ⊆ K ∧ J.card = dictBlockLen k) :
    ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
      ∃ J ∈ blocks, 7 * dictBlockLen k ≤
        ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * k ^ 8 ≤
      p ^ dictD * C_badBlocks := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs_pos : 0 < dictS k := by have := dictS_gt hk1; omega
  have hsp : dictS k ≤ p := by
    have h1 := dictS_le hk1
    have h2 := dictTwoPowQ_gt hk1
    have h3 : 2 * k ≤ k ^ 10 := by
      have : 2 ≤ k := by unfold K0 at hk; omega
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := by ring
        _ ≤ k ^ 10 := Nat.pow_le_pow_right hk1 (by norm_num)
    omega
  set b := dictBlockLen k
  have hb_ge : 32 ≤ b := dictBlockLen_ge hk
  have h3b_gt_sqrt : Nat.sqrt k < 3 * b := by
    unfold b dictBlockLen; have := dictSqrt_ge hk; omega
  have h9b2_gt_k : k < 9 * b ^ 2 := by
    have h1 : k < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
    have h2 : Nat.sqrt k + 1 ≤ 3 * b := h3b_gt_sqrt
    calc k < (Nat.sqrt k + 1) ^ 2 := h1
      _ ≤ (3 * b) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = 9 * b ^ 2 := by ring
  -- `k^8 * Nat.sqrt k ≤ 3 * 9^8 * b^17`.
  have hb17 : k ^ 8 * Nat.sqrt k ≤ 3 * 9 ^ 8 * b ^ 17 := by
    calc k ^ 8 * Nat.sqrt k
        ≤ (9 * b ^ 2) ^ 8 * (3 * b) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_lt h9b2_gt_k) 8) (le_of_lt h3b_gt_sqrt)
      _ = 3 * 9 ^ 8 * b ^ 17 := by ring
  have hK_le_s : K.card ≤ dictS k := le_trans hK (le_of_lt (dictS_gt hk1))
  have hper : ∀ J ∈ blocks,
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        7 * b ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * b ^ 17 ≤
      p ^ dictD * (34 ^ 68 * 64 ^ 17) := by
    intro J hJ
    obtain ⟨hJK, hJcard⟩ := hblocks_sub J hJ
    have h := card_blockLoad_ge_le (p := p) (d := dictD) (s := dictS k) (r := 17)
      hs_pos hsp (by norm_num) (by unfold dictD; omega) hJK (by rw [hJcard]; omega) hK_le_s
    rw [hJcard] at h
    simpa only [mul_assoc] using h
  have hsub :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        ∃ J ∈ blocks, 7 * b ≤
          ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)) ⊆
      blocks.biUnion fun J =>
        (Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
          7 * b ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_biUnion] at ha ⊢
    exact ha
  have hunion :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        ∃ J ∈ blocks, 7 * b ≤
          ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * b ^ 17 ≤
      blocks.card * (p ^ dictD * (34 ^ 68 * 64 ^ 17)) := by
    calc _ ≤ (blocks.biUnion fun J =>
            (Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              7 * b ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * b ^ 17 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ J ∈ blocks,
            ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              7 * b ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card) * b ^ 17 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ J ∈ blocks,
            ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              7 * b ≤ ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * b ^ 17 :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ _J ∈ blocks, (p ^ dictD * (34 ^ 68 * 64 ^ 17)) := Finset.sum_le_sum hper
      _ = blocks.card * (p ^ dictD * (34 ^ 68 * 64 ^ 17)) := by simp
  have hsqrt_pos : 0 < Nat.sqrt k := by have := dictSqrt_ge hk; omega
  have hb17_pos : 0 < b ^ 17 := by positivity
  have hmul :
      ((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
        ∃ J ∈ blocks, 7 * b ≤
          ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card *
        k ^ 8 * (Nat.sqrt k * b ^ 17) ≤
      (p ^ dictD * C_badBlocks) * (Nat.sqrt k * b ^ 17) := by
    calc _ = (((Finset.univ : Finset (Fin dictD → ZMod p)).filter fun a =>
              ∃ J ∈ blocks, 7 * b ≤
                ∑ x ∈ J, bucketLoad (dictS k) K a (polyHash (dictS k) a x)).card * b ^ 17) *
              (k ^ 8 * Nat.sqrt k) := by ring
      _ ≤ (blocks.card * (p ^ dictD * (34 ^ 68 * 64 ^ 17))) * (3 * 9 ^ 8 * b ^ 17) :=
            Nat.mul_le_mul hunion hb17
      _ ≤ ((3 * Nat.sqrt k) * (p ^ dictD * (34 ^ 68 * 64 ^ 17))) * (3 * 9 ^ 8 * b ^ 17) := by
            gcongr
      _ = (p ^ dictD * C_badBlocks) * (Nat.sqrt k * b ^ 17) := by
            unfold C_badBlocks; ring
  exact Nat.le_of_mul_le_mul_right hmul (Nat.mul_pos hsqrt_pos hb17_pos)

/-! ### 6. `Bad_queue`: Finite-horizon adaptive geometric supermartingale -/

/-- One-step supermartingale inequality: for `0 ≤ t ≤ 1/2` and `0 ≤ p ≤ 1/4`,
`p * exp(t) + (1 - p) * exp(-t) ≤ 1`. -/
theorem step_supermart_le {t p : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (_hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 4) :
    p * Real.exp t + (1 - p) * Real.exp (-t) ≤ 1 := by
  have het_ge1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have het_lt3 : Real.exp t < 3 := (geom_mgf_ratio_le ht0 ht1).1
  have het_pos : 0 < Real.exp t := Real.exp_pos t
  have hexp_ge : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
  have h1 : p * Real.exp t + (1 - p) * Real.exp (-t) ≤
      (1 / 4 : ℝ) * Real.exp t + (3 / 4 : ℝ) * Real.exp (-t) := by
    nlinarith
  have h2 : (1 / 4 : ℝ) * Real.exp t + (3 / 4 : ℝ) * Real.exp (-t) ≤ 1 := by
    rw [Real.exp_neg]
    have hpoly : (Real.exp t - 1) * (Real.exp t - 3) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hmul : ((1 / 4 : ℝ) * Real.exp t + (3 / 4 : ℝ) * (Real.exp t)⁻¹) * Real.exp t ≤
        1 * Real.exp t := by
      have hinv : (Real.exp t)⁻¹ * Real.exp t = 1 := inv_mul_cancel₀ het_pos.ne'
      calc ((1 / 4 : ℝ) * Real.exp t + (3 / 4 : ℝ) * (Real.exp t)⁻¹) * Real.exp t
          = (1 / 4 : ℝ) * (Real.exp t) ^ 2 + (3 / 4 : ℝ) * ((Real.exp t)⁻¹ * Real.exp t) := by ring
        _ = (1 / 4 : ℝ) * (Real.exp t) ^ 2 + 3 / 4 := by rw [hinv, mul_one]
        _ = Real.exp t + (1 / 4 : ℝ) * ((Real.exp t - 1) * (Real.exp t - 3)) := by ring
        _ ≤ Real.exp t := by linarith
        _ = 1 * Real.exp t := by ring
    exact le_of_mul_le_mul_right hmul het_pos
  exact h1.trans h2

/-- Finite-horizon adaptive work process over `N` sequential draws from `Fin D`:
at each step, given current state `st : α`:
- `wt st` is the weight of the current trial (`0` if finished / stopped),
- `fail st g` tells whether draw `g : Fin D` failed (`true`) or succeeded (`false`),
- `next st g` advances the state deterministically. -/
def finAdaptiveWork {α : Type*} {D : ℕ} (wt : α → ℕ) (next : α → Fin D → α) :
    (N : ℕ) → α → (Fin N → Fin D) → ℕ
  | 0, _, _ => 0
  | N + 1, st, g =>
    wt st + finAdaptiveWork wt next N (next st (g 0)) (fun i => g i.succ)

/-- **Finite-horizon adaptive MGF bound**:
Suppose `budget : α → ℕ` records remaining uncommitted weight such that for every reachable state `st`:
- `wt st ≤ M` and `wt st ≤ budget st`,
- `4 * #{g : Fin D | fail st g} ≤ D`,
- if `fail st g = true` then `budget (next st g) ≤ budget st`,
- if `fail st g = false` then `budget (next st g) + wt st ≤ budget st`.
Then for `lam = 1 / (2 * M)`:
`∑_{g : Fin N → Fin D} exp(lam * finAdaptiveWork wt next N st g) ≤ D^N * exp(2 * lam * budget st)`. -/
theorem fin_adaptive_mgf_le {α : Type*} {D M : ℕ} (hD : 0 < D) (hM : 0 < M)
    (wt : α → ℕ) (fail : α → Fin D → Bool) (next : α → Fin D → α) (budget : α → ℕ)
    (hwt_M : ∀ st, wt st ≤ M)
    (_hwt_B : ∀ st, wt st ≤ budget st)
    (hfail_le : ∀ st, 4 * ((Finset.univ : Finset (Fin D)).filter fun g => fail st g = true).card ≤ D)
    (hbud_fail : ∀ st g, fail st g = true → budget (next st g) ≤ budget st)
    (hbud_ok : ∀ st g, fail st g = false → budget (next st g) + wt st ≤ budget st) :
    ∀ (N : ℕ) (st : α),
      ∑ g : Fin N → Fin D,
        Real.exp ((1 / (2 * (M : ℝ))) * (finAdaptiveWork wt next N st g : ℝ)) ≤
      ((D : ℝ) ^ N) * Real.exp (2 * (1 / (2 * (M : ℝ))) * (budget st : ℝ)) := by
  set lam : ℝ := 1 / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  have hlam_nn : 0 ≤ lam := by positivity
  intro N
  induction N with
  | zero =>
    intro st
    simp only [finAdaptiveWork, Nat.cast_zero, mul_zero, Real.exp_zero, pow_zero, one_mul,
      Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul,
      mul_one, Nat.cast_one]
    exact Real.one_le_exp (by positivity)
  | succ N ih =>
    intro st
    -- Split `Fin (N + 1) → Fin D` into `(g0 : Fin D) × (rest : Fin N → Fin D)` via `Fin.cons`.
    let e : (Fin D × (Fin N → Fin D)) ≃ (Fin (N + 1) → Fin D) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨g0, rest⟩ => by ext <;> simp
        right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hinner : ∀ g0 : Fin D,
        ∑ rest : Fin N → Fin D,
          Real.exp (lam * (finAdaptiveWork wt next (N + 1) st (e (g0, rest)) : ℝ)) ≤
        ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) *
          (if fail st g0 = true then Real.exp (lam * (wt st : ℝ))
           else Real.exp (-(lam * (wt st : ℝ)))) := by
      intro g0
      have hrew : ∀ rest : Fin N → Fin D,
          Real.exp (lam * (finAdaptiveWork wt next (N + 1) st (e (g0, rest)) : ℝ)) =
          Real.exp (lam * (wt st : ℝ)) *
            Real.exp (lam * (finAdaptiveWork wt next N (next st g0) rest : ℝ)) := by
        intro rest
        simp only [e, Equiv.coe_fn_mk, finAdaptiveWork, Fin.cons_zero, Fin.cons_succ,
          Nat.cast_add, mul_add, Real.exp_add]
      simp_rw [hrew, ← Finset.mul_sum]
      have hih := ih (next st g0)
      have hstep : Real.exp (lam * (wt st : ℝ)) *
            (((D : ℝ) ^ N) * Real.exp (2 * lam * (budget (next st g0) : ℝ))) ≤
          ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) *
            (if fail st g0 = true then Real.exp (lam * (wt st : ℝ))
             else Real.exp (-(lam * (wt st : ℝ)))) := by
        cases hf : fail st g0 with
        | true =>
          simp only [↓reduceIte]
          have hb : (budget (next st g0) : ℝ) ≤ (budget st : ℝ) := by
            exact_mod_cast hbud_fail st g0 hf
          have hexp : Real.exp (2 * lam * (budget (next st g0) : ℝ)) ≤
              Real.exp (2 * lam * (budget st : ℝ)) :=
            Real.exp_le_exp.mpr (by nlinarith)
          have : Real.exp (lam * (wt st : ℝ)) *
                ((D : ℝ) ^ N * Real.exp (2 * lam * (budget (next st g0) : ℝ))) ≤
              Real.exp (lam * (wt st : ℝ)) *
                ((D : ℝ) ^ N * Real.exp (2 * lam * (budget st : ℝ))) := by gcongr
          linarith
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hb : (budget (next st g0) : ℝ) + (wt st : ℝ) ≤ (budget st : ℝ) := by
            exact_mod_cast hbud_ok st g0 hf
          have hcomb : lam * (wt st : ℝ) + 2 * lam * (budget (next st g0) : ℝ) ≤
              2 * lam * (budget st : ℝ) + -(lam * (wt st : ℝ)) := by nlinarith
          have hexp : Real.exp (lam * (wt st : ℝ)) *
                Real.exp (2 * lam * (budget (next st g0) : ℝ)) ≤
              Real.exp (2 * lam * (budget st : ℝ)) * Real.exp (-(lam * (wt st : ℝ))) := by
            rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr hcomb
          calc Real.exp (lam * (wt st : ℝ)) *
                ((D : ℝ) ^ N * Real.exp (2 * lam * (budget (next st g0) : ℝ)))
              = (D : ℝ) ^ N * (Real.exp (lam * (wt st : ℝ)) *
                  Real.exp (2 * lam * (budget (next st g0) : ℝ))) := by ring
            _ ≤ (D : ℝ) ^ N * (Real.exp (2 * lam * (budget st : ℝ)) *
                  Real.exp (-(lam * (wt st : ℝ)))) := by gcongr
            _ = (D : ℝ) ^ N * Real.exp (2 * lam * (budget st : ℝ)) *
                  Real.exp (-(lam * (wt st : ℝ))) := by ring
      exact (mul_le_mul_of_nonneg_left hih (Real.exp_pos _).le).trans hstep
    -- Sum `hinner` over `g0 : Fin D` and apply `step_supermart_le`.
    set t : ℝ := lam * (wt st : ℝ)
    have ht0 : 0 ≤ t := by positivity
    have ht1 : t ≤ 1 / 2 := by
      have hwM : (wt st : ℝ) ≤ (M : ℝ) := by exact_mod_cast hwt_M st
      simp only [t, lam]; rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    set badCnt : ℕ := ((Finset.univ : Finset (Fin D)).filter fun g => fail st g = true).card
    have hbad_le : badCnt ≤ D := by
      have := Finset.card_filter_le (Finset.univ : Finset (Fin D)) (fun g => fail st g = true)
      simpa using this
    set p_fail : ℝ := (badCnt : ℝ) / (D : ℝ)
    have hp0 : 0 ≤ p_fail := by positivity
    have hp1 : p_fail ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hD_pos (by norm_num)]
      have : (4 * badCnt : ℝ) ≤ (D : ℝ) := by exact_mod_cast hfail_le st
      linarith
    have hsum_ite :
        ∑ g0 : Fin D, (if fail st g0 = true then Real.exp t else Real.exp (-t)) =
        (D : ℝ) * (p_fail * Real.exp t + (1 - p_fail) * Real.exp (-t)) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hcomp : ((Finset.univ : Finset (Fin D)).filter fun g => ¬ fail st g = true).card =
          D - badCnt := by
        have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin D)))
          (p := fun g => fail st g = true)
        simp only [Finset.card_univ, Fintype.card_fin] at hsum
        omega
      rw [hcomp, Nat.cast_sub hbad_le]
      simp only [p_fail]; field_simp; ring
    calc ∑ g0 : Fin D, ∑ rest : Fin N → Fin D,
            Real.exp (lam * (finAdaptiveWork wt next (N + 1) st (e (g0, rest)) : ℝ))
        ≤ ∑ g0 : Fin D, ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) *
            (if fail st g0 = true then Real.exp t else Real.exp (-t)) :=
          Finset.sum_le_sum fun g0 _ => hinner g0
      _ = ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) *
            ∑ g0 : Fin D, (if fail st g0 = true then Real.exp t else Real.exp (-t)) := by
          rw [← Finset.mul_sum]
      _ = ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) *
            ((D : ℝ) * (p_fail * Real.exp t + (1 - p_fail) * Real.exp (-t))) := by
          rw [hsum_ite]
      _ ≤ ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) * ((D : ℝ) * 1) := by
          gcongr; exact step_supermart_le ht0 ht1 hp0 hp1
      _ = (D : ℝ) ^ (N + 1) * Real.exp (2 * lam * (budget st : ℝ)) := by
          rw [pow_succ]; ring

/-- **Finite-horizon adaptive tail bound**: under the hypotheses of `fin_adaptive_mgf_le`,
if `W ≥ budget st`, then
`#{g : Fin N → Fin D | 4 * W ≤ finAdaptiveWork wt next N st g} ≤ D^N * exp(-W / M)`. -/
theorem fin_adaptive_geom_tail_le {α : Type*} {D M N W : ℕ} (hD : 0 < D) (hM : 0 < M)
    (wt : α → ℕ) (fail : α → Fin D → Bool) (next : α → Fin D → α) (budget : α → ℕ)
    (hwt_M : ∀ st, wt st ≤ M)
    (_hwt_B : ∀ st, wt st ≤ budget st)
    (hfail_le : ∀ st, 4 * ((Finset.univ : Finset (Fin D)).filter fun g => fail st g = true).card ≤ D)
    (hbud_fail : ∀ st g, fail st g = true → budget (next st g) ≤ budget st)
    (hbud_ok : ∀ st g, fail st g = false → budget (next st g) + wt st ≤ budget st)
    (st : α) (hW : budget st ≤ W) :
    (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
      4 * W ≤ finAdaptiveWork wt next N st g).card : ℝ) ≤
    ((D : ℝ) ^ N) * Real.exp (-(W : ℝ) / (M : ℝ)) := by
  set lam : ℝ := 1 / (2 * (M : ℝ))
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hmgf := fin_adaptive_mgf_le hD hM wt fail next budget hwt_M _hwt_B hfail_le
    hbud_fail hbud_ok N st
  have hbud_r : (budget st : ℝ) ≤ (W : ℝ) := by exact_mod_cast hW
  have hlam_nn : 0 ≤ lam := by positivity
  have hmarkov :
      Real.exp (4 * lam * (W : ℝ)) *
        (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
          4 * W ≤ finAdaptiveWork wt next N st g).card : ℝ) ≤
      ∑ g : Fin N → Fin D, Real.exp (lam * (finAdaptiveWork wt next N st g : ℝ)) := by
    calc Real.exp (4 * lam * (W : ℝ)) *
          (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
            4 * W ≤ finAdaptiveWork wt next N st g).card : ℝ)
        = ∑ _g ∈ (Finset.univ : Finset (Fin N → Fin D)).filter
            (fun g => 4 * W ≤ finAdaptiveWork wt next N st g),
            Real.exp (4 * lam * (W : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ g ∈ (Finset.univ : Finset (Fin N → Fin D)).filter
            (fun g => 4 * W ≤ finAdaptiveWork wt next N st g),
            Real.exp (lam * (finAdaptiveWork wt next N st g : ℝ)) := by
          refine Finset.sum_le_sum fun g hg => Real.exp_le_exp.mpr ?_
          have hge : (4 * (W : ℝ)) ≤ (finAdaptiveWork wt next N st g : ℝ) := by
            exact_mod_cast (mem_filter.mp hg).2
          nlinarith
      _ ≤ ∑ g : Fin N → Fin D, Real.exp (lam * (finAdaptiveWork wt next N st g : ℝ)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hcomb :
      Real.exp (4 * lam * (W : ℝ)) *
        (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
          4 * W ≤ finAdaptiveWork wt next N st g).card : ℝ) ≤
      ((D : ℝ) ^ N) * Real.exp (2 * lam * (W : ℝ)) := by
    calc _ ≤ ((D : ℝ) ^ N) * Real.exp (2 * lam * (budget st : ℝ)) := hmarkov.trans hmgf
      _ ≤ ((D : ℝ) ^ N) * Real.exp (2 * lam * (W : ℝ)) := by gcongr
  have hpos : 0 < Real.exp (4 * lam * (W : ℝ)) := Real.exp_pos _
  have hdiv :
      (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
        4 * W ≤ finAdaptiveWork wt next N st g).card : ℝ) ≤
      ((D : ℝ) ^ N) * Real.exp (2 * lam * (W : ℝ)) / Real.exp (4 * lam * (W : ℝ)) := by
    rw [le_div_iff₀ hpos, mul_comm]; exact hcomb
  calc _ ≤ ((D : ℝ) ^ N) * Real.exp (2 * lam * (W : ℝ)) / Real.exp (4 * lam * (W : ℝ)) := hdiv
    _ = ((D : ℝ) ^ N) * Real.exp (2 * lam * (W : ℝ) - 4 * lam * (W : ℝ)) := by
        rw [mul_div_assoc, Real.exp_sub]
    _ = ((D : ℝ) ^ N) * Real.exp (-(W : ℝ) / (M : ℝ)) := by
        congr 2; simp only [lam]; field_simp; ring

/-- Constant for `Bad_queue` (`40! * 16^10`). -/
def C_badQueue : ℕ := Nat.factorial 40 * 16 ^ 10

/-- For `k ≥ K0` and `L ≥ Nat.sqrt k`, with `W = 14 * L` and `M = dictMaxBucket k`,
`exp(-W / M) ≤ C_badQueue / k^10`. -/
theorem exp_badQueue_interval_le {k L : ℕ} (hk : K0 ≤ k) (hL : Nat.sqrt k ≤ L) :
    Real.exp (-((14 * L : ℕ) : ℝ) / (dictMaxBucket k : ℝ)) ≤
      (C_badQueue : ℝ) / ((k : ℝ) ^ 10) := by
  set r4 := Nat.sqrt (Nat.sqrt k)
  have hr4_ge : 8 ≤ r4 := dictSqrt4_ge hk
  have hr4_sq : r4 ^ 2 ≤ Nat.sqrt k := by
    rw [sq]; exact Nat.sqrt_le (Nat.sqrt k)
  -- Show `r4 ≤ 14 * L / M`.
  have hM_pos : (0 : ℝ) < (dictMaxBucket k : ℝ) := by
    unfold dictMaxBucket; positivity
  have hr4_le : (r4 : ℝ) ≤ ((14 * L : ℕ) : ℝ) / (dictMaxBucket k : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have hnat : r4 * dictMaxBucket k ≤ 14 * L := by
      unfold dictMaxBucket
      have h1 : r4 * (10 * (r4 + 1)) ≤ 14 * r4 ^ 2 := by nlinarith
      have h2 : 14 * r4 ^ 2 ≤ 14 * L := Nat.mul_le_mul_left 14 (le_trans hr4_sq hL)
      exact le_trans h1 h2
    exact_mod_cast hnat
  have hexp1 : Real.exp (-((14 * L : ℕ) : ℝ) / (dictMaxBucket k : ℝ)) ≤ Real.exp (-(r4 : ℝ)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_div]; linarith
  have hexp2 : Real.exp (-(r4 : ℝ)) ≤ ((Nat.factorial 40 : ℕ) : ℝ) / (r4 : ℝ) ^ 40 :=
    exp_neg_le_factorial_div_pow (by positivity) 40
  -- `k < (r4 + 1)^4 ≤ (2 * r4)^4 = 16 * r4^4`, so `k^10 ≤ 16^10 * r4^40`.
  have hk_lt : k < (r4 + 1) ^ 4 := by
    have h1 : k < (Nat.sqrt k + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt k
    have h2 : Nat.sqrt k < (r4 + 1) ^ 2 := by rw [sq]; exact Nat.lt_succ_sqrt (Nat.sqrt k)
    calc k < (Nat.sqrt k + 1) ^ 2 := h1
      _ ≤ ((r4 + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = (r4 + 1) ^ 4 := by ring
  have hk10 : (k : ℝ) ^ 10 ≤ (16 : ℝ) ^ 10 * (r4 : ℝ) ^ 40 := by
    have hnat : k ^ 10 ≤ 16 ^ 10 * r4 ^ 40 := by
      have h2r : r4 + 1 ≤ 2 * r4 := by omega
      have hk16 : k ≤ 16 * r4 ^ 4 := by
        calc k ≤ (r4 + 1) ^ 4 := le_of_lt hk_lt
          _ ≤ (2 * r4) ^ 4 := Nat.pow_le_pow_left h2r 4
          _ = 16 * r4 ^ 4 := by ring
      calc k ^ 10 ≤ (16 * r4 ^ 4) ^ 10 := Nat.pow_le_pow_left hk16 10
        _ = 16 ^ 10 * r4 ^ 40 := by ring
    exact_mod_cast hnat
  have hr4_pos : (0 : ℝ) < (r4 : ℝ) ^ 40 :=
    pow_pos (by exact_mod_cast (by omega : 0 < r4)) 40
  have hk10_pos : (0 : ℝ) < (k : ℝ) ^ 10 :=
    pow_pos (by exact_mod_cast (by unfold K0 at hk; omega : 0 < k)) 10
  have hC : (C_badQueue : ℝ) = ((Nat.factorial 40 : ℕ) : ℝ) * (16 : ℝ) ^ 10 := by
    unfold C_badQueue; push_cast; norm_num
  calc Real.exp (-((14 * L : ℕ) : ℝ) / (dictMaxBucket k : ℝ))
      ≤ ((Nat.factorial 40 : ℕ) : ℝ) / (r4 : ℝ) ^ 40 := hexp1.trans hexp2
    _ ≤ (C_badQueue : ℝ) / (k : ℝ) ^ 10 := by
        rw [div_le_div_iff₀ hr4_pos hk10_pos, hC]
        calc ((Nat.factorial 40 : ℕ) : ℝ) * (k : ℝ) ^ 10
            ≤ ((Nat.factorial 40 : ℕ) : ℝ) * ((16 : ℝ) ^ 10 * (r4 : ℝ) ^ 40) :=
              mul_le_mul_of_nonneg_left hk10 (Nat.cast_nonneg _)
          _ = ((Nat.factorial 40 : ℕ) : ℝ) * (16 : ℝ) ^ 10 * (r4 : ℝ) ^ 40 := by ring

/-! ### 7. `Bad_Q`: Overflow buffer `Q_tab` (capacity 20) -/

/-- **`Bad_Q` bound**: for `k ≥ K0`, prime `p ≥ 2^(dictQ k)`, `s = dictS k`, `d_Q = dictDQ = 20`,
and any list of at most `k + 1` buffer snapshots `Qs`, each of size `≤ Nat.sqrt k`:
`#{a : Fin 20 → ZMod p | ∃ Q ∈ Qs, ∃ c < s, 20 ≤ bucketLoad s Q a c} * k^8 ≤ 4 * p^20`. -/
theorem card_badQ_le {k p : ℕ} [Fact p.Prime] (hk : K0 ≤ k) (hp : 2 ^ dictQ k ≤ p)
    (Qs : Finset (Finset (ZMod p))) (hQs_card : Qs.card ≤ k + 1)
    (hQs_sz : ∀ Q ∈ Qs, Q.card ≤ Nat.sqrt k) :
    ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
      ∃ Q ∈ Qs, ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) Q a c).card * k ^ 8 ≤
      4 * p ^ dictDQ := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs_pos : 0 < dictS k := by have := dictS_gt hk1; omega
  have hsp : dictS k ≤ p := by
    have h1 := dictS_le hk1
    have h2 := dictTwoPowQ_gt hk1
    have h3 : 2 * k ≤ k ^ 10 := by
      have : 2 ≤ k := by unfold K0 at hk; omega
      calc 2 * k ≤ k * k := Nat.mul_le_mul_right k this
        _ = k ^ 2 := by ring
        _ ≤ k ^ 10 := Nat.pow_le_pow_right hk1 (by norm_num)
    omega
  set s := dictS k
  have h2_le_fact : 2 ^ 20 ≤ Nat.factorial 20 := by
    have h10 : Nat.factorial 10 = 3628800 := by simp [Nat.factorial_succ, Nat.factorial_zero]
    have h20 : 2 ^ 20 ≤ Nat.factorial 10 := by rw [h10]; norm_num
    exact le_trans h20 (Nat.factorial_le (by omega))
  -- For each `(Q, c)`: `#{a | 20 ≤ load} * k^10 ≤ p^20`.
  have hper : ∀ Q ∈ Qs, ∀ c ∈ Finset.range s,
      ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
        dictBQ ≤ bucketLoad s Q a c).card * k ^ 10 ≤ p ^ dictDQ := by
    intro Q hQ c _
    have hbuf := card_bufferOverflow_le (p := p) (d := dictDQ) (B := dictBQ) (s := s)
      (W := Nat.sqrt k) hsp (by unfold dictBQ dictDQ; omega) (hQs_sz Q hQ) c
    have hQ20 : (Nat.sqrt k) ^ 20 ≤ k ^ 10 := by
      have hsq : (Nat.sqrt k) ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
      calc (Nat.sqrt k) ^ 20 = ((Nat.sqrt k) ^ 2) ^ 10 := by ring
        _ ≤ k ^ 10 := Nat.pow_le_pow_left hsq 10
    have hk_le_s : k ≤ s := le_of_lt (dictS_gt hk1)
    have hmul : ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
        dictBQ ≤ bucketLoad s Q a c).card * k ^ 10 * (k ^ 10 * 2 ^ 20) ≤
        p ^ dictDQ * (k ^ 10 * 2 ^ 20) := by
      calc _ = ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
              dictBQ ≤ bucketLoad s Q a c).card * 2 ^ 20 * k ^ 20 := by ring
        _ ≤ ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
              dictBQ ≤ bucketLoad s Q a c).card * Nat.factorial 20 * s ^ 20 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ h2_le_fact) (Nat.pow_le_pow_left hk_le_s 20)
        _ ≤ (Nat.sqrt k) ^ 20 * 2 ^ 20 * p ^ dictDQ := hbuf
        _ ≤ k ^ 10 * 2 ^ 20 * p ^ dictDQ := by gcongr
        _ = p ^ dictDQ * (k ^ 10 * 2 ^ 20) := by ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  have hsub :
      ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
        ∃ Q ∈ Qs, ∃ c < s, dictBQ ≤ bucketLoad s Q a c) ⊆
      (Qs ×ˢ Finset.range s).biUnion fun qc =>
        (Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
          dictBQ ≤ bucketLoad s qc.1 a qc.2 := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product, mem_range] at ha ⊢
    obtain ⟨Q, hQ, c, hc, hload⟩ := ha
    exact ⟨(Q, c), ⟨hQ, hc⟩, hload⟩
  have hunion :
      ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
        ∃ Q ∈ Qs, ∃ c < s, dictBQ ≤ bucketLoad s Q a c).card * k ^ 10 ≤
      (Qs.card * s) * p ^ dictDQ := by
    calc _ ≤ ((Qs ×ˢ Finset.range s).biUnion fun qc =>
            (Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
              dictBQ ≤ bucketLoad s qc.1 a qc.2).card * k ^ 10 :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ qc ∈ Qs ×ˢ Finset.range s,
            ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
              dictBQ ≤ bucketLoad s qc.1 a qc.2).card) * k ^ 10 :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ qc ∈ Qs ×ˢ Finset.range s,
            ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
              dictBQ ≤ bucketLoad s qc.1 a qc.2).card * k ^ 10 := Finset.sum_mul _ _ _
      _ ≤ ∑ _qc ∈ Qs ×ˢ Finset.range s, p ^ dictDQ :=
          Finset.sum_le_sum fun qc hqc => by
            obtain ⟨h1, h2⟩ := mem_product.mp hqc; exact hper qc.1 h1 qc.2 h2
      _ = (Qs.card * s) * p ^ dictDQ := by simp [Finset.card_product]
  have hs_le : s ≤ 2 * k := dictS_le hk1
  have hQs2 : Qs.card ≤ 2 * k := by omega
  have hmul : ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
      ∃ Q ∈ Qs, ∃ c < s, dictBQ ≤ bucketLoad s Q a c).card * k ^ 8 * k ^ 2 ≤
      (4 * p ^ dictDQ) * k ^ 2 := by
    calc _ = ((Finset.univ : Finset (Fin dictDQ → ZMod p)).filter fun a =>
            ∃ Q ∈ Qs, ∃ c < s, dictBQ ≤ bucketLoad s Q a c).card * k ^ 10 := by ring
      _ ≤ (Qs.card * s) * p ^ dictDQ := hunion
      _ ≤ ((2 * k) * (2 * k)) * p ^ dictDQ := by gcongr
      _ = (4 * p ^ dictDQ) * k ^ 2 := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### 8. Combined failure constant -/

/-- Total constant `C_dictFail` for the combined `C_dictFail / k^7` failure probability bound of
Proposition 5.6 (summing all seven bad-event constants). -/
def C_dictFail : ℕ :=
  1 + 401 + 88 + C_badSpace + 2 + C_badBlocks + C_badQueue + 4

end Vizing.Dict
