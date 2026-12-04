module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Tactic

/-!
# Prime density and Miller–Rabin primality testing

This file proves the number-theoretic bounds used by `dictCreate` to find a random prime
`p ∈ [2^q, 2^(q + 3))`:

1. **Prime density in `[2^q, 2^(q + 3))`** (`card_primes_Ico_pow_two`):
   From Mathlib's explicit Chebyshev bounds (`Chebyshev.pi_ge` and `Chebyshev.pi_le_log4_mul_div`),
   for every `q ≥ 12` there are at least `2^q / q` primes in `[2^q, 2^(q + 3))`. Thus a uniform
   random odd integer in `[0, 2^(q + 3))` is a prime `≥ 2^q` with probability at least `1 / (4*q)`.
2. **Miller–Rabin completeness** (`mrPass_of_prime`):
   Every odd prime `p` passes the strong pseudoprime test for every base `a ∈ [1, p)`.
3. **Miller–Rabin soundness** (`card_mrLiars_le`, `card_mrNonWitness_range_le`):
   For every odd composite `n > 2`, at most `(n - 1) / 2` bases in `[1, n)` pass the test
   (proved via Lagrange's theorem on `(ZMod n)ˣ` and `ZMod.chineseRemainder`). Consequently, for
   composite odd `n ∈ [2^q, 2^(q + 3))` (`q ≥ 2`), at most `31 / 32` of bases in `[0, 2^(q + 3))`
   fail to witness compositeness.
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-! ### 1. Prime density in `[2^q, 2^(q + 3))` -/

/-- The finite set of primes in `[2^q, 2^(q + 3))`. -/
def primesInBand (q : ℕ) : Finset ℕ :=
  (Finset.Ico (2 ^ q) (2 ^ (q + 3))).filter Nat.Prime

/-- For `q ≥ 12`, `4 * q^2 ≤ 2^q`. -/
private lemma four_sq_le_two_pow {q : ℕ} (hq : 12 ≤ q) : 4 * q * q ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ']
    have hstep : 4 * (m + 1) * (m + 1) ≤ 2 * (4 * m * m) := by nlinarith
    exact hstep.trans (Nat.mul_le_mul_left 2 ih)

/-- Upper bound `π(2^q - 1) ≤ 4 * 2^q / q + 2^q / (2 * q)` for `q ≥ 12`. -/
private lemma pi_band_lo_bound {q : ℕ} (hq : 12 ≤ q) :
    (Nat.primeCounting (2 ^ q - 1) : ℝ) ≤
      4 * ((2 ^ q : ℕ) : ℝ) / (q : ℝ) + ((2 ^ q : ℕ) : ℝ) / (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < q := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := 2 ^ q
  have hN_ge : 4096 ≤ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hpi_lo : (Nat.primeCounting (N - 1) : ℝ) ≤
      Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) + Real.sqrt (N : ℝ) := by
    have hmono : (Nat.primeCounting (N - 1) : ℝ) ≤ (Nat.primeCounting N : ℝ) := by
      exact_mod_cast Nat.monotone_primeCounting (Nat.sub_le N 1)
    have hle := Chebyshev.pi_le_log4_mul_div (x := (N : ℝ)) (by norm_cast; omega)
    rw [Nat.floor_natCast] at hle
    exact hmono.trans hle
  have hlogN : Real.log (N : ℝ) = (q : ℝ) * Real.log 2 := by simp [N, Real.log_pow]
  have hlog_sqrtN : Real.log (Real.sqrt (N : ℝ)) = (q : ℝ) / 2 * Real.log 2 := by
    rw [Real.log_sqrt hN_pos.le, hlogN]; ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4Nq : Real.log 4 * (N : ℝ) / Real.log (Real.sqrt (N : ℝ)) = 4 * (N : ℝ) / (q : ℝ) := by
    rw [hlog4, hlog_sqrtN]; field_simp; ring
  have hsqrtN_le : Real.sqrt (N : ℝ) ≤ (N : ℝ) / (2 * (q : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    have hsq : (Real.sqrt (N : ℝ) * (2 * (q : ℝ))) ^ 2 ≤ (N : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hN_pos.le]
      have h4q2_r : (4 * (q : ℝ) * (q : ℝ)) ≤ (N : ℝ) := by exact_mod_cast four_sq_le_two_pow hq
      nlinarith
    exact le_of_sq_le_sq hsq hN_pos.le
  rw [h4Nq] at hpi_lo
  linarith

/-- Lower bound `7 * 2^q / (q + 3) ≤ π(2^(q + 3) - 1)` for `q ≥ 12`. -/
private lemma pi_band_hi_bound {q : ℕ} (hq : 12 ≤ q) :
    (7 : ℝ) * ((2 ^ q : ℕ) : ℝ) / ((q + 3 : ℕ) : ℝ) ≤
      (Nat.primeCounting (2 ^ (q + 3) - 1) : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set N : ℕ := 2 ^ q
  have hN_ge : 4096 ≤ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hq)
  have h8N_eq : 2 ^ (q + 3) = 8 * N := by simp [N, pow_add]; ring
  rw [h8N_eq]
  have hpi_hi := Chebyshev.pi_ge (8 * N - 1)
  have hlog8N : Real.log ((8 * N : ℕ) : ℝ) = ((q + 3 : ℕ) : ℝ) * Real.log 2 := by
    rw [← h8N_eq]; simp [Real.log_pow]
  have h8Nm1_cast : ((8 * N - 1 : ℕ) : ℝ) = 8 * (N : ℝ) - 1 := by
    have : 1 ≤ 8 * N := by omega
    rw [Nat.cast_sub this]; push_cast; ring
  have hN4096 : (4096 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge
  have h8Nm1_pos : (0 : ℝ) < ((8 * N - 1 : ℕ) : ℝ) := by rw [h8Nm1_cast]; linarith
  have hlog8Nm1_pos : (0 : ℝ) < Real.log ((8 * N - 1 : ℕ) : ℝ) := by
    apply Real.log_pos; rw [h8Nm1_cast]; linarith
  have hlog8Nm1_le : Real.log ((8 * N - 1 : ℕ) : ℝ) ≤ ((q + 3 : ℕ) : ℝ) * Real.log 2 := by
    rw [← hlog8N]
    exact Real.log_le_log h8Nm1_pos (by rw [h8Nm1_cast]; push_cast; linarith)
  have hq3_pos : (0 : ℝ) < ((q + 3 : ℕ) : ℝ) := by positivity
  have hq_le_N : ((q + 3 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
    have : q + 4 ≤ N := le_trans (by nlinarith) (four_sq_le_two_pow hq)
    push_cast; exact_mod_cast this
  have hnum_pos : 0 ≤ (8 * (N : ℝ) - 1) * Real.log 2 - ((q + 3 : ℕ) : ℝ) * Real.log 2 := by
    have : ((q + 3 : ℕ) : ℝ) ≤ 8 * (N : ℝ) - 1 := by linarith
    nlinarith
  have hnum_ge : (7 : ℝ) * (N : ℝ) / ((q + 3 : ℕ) : ℝ) ≤
      (((8 * N - 1 : ℕ) : ℝ) * Real.log 2 - Real.log ((8 * N - 1 : ℕ) + 1)) /
        Real.log ((8 * N - 1 : ℕ) : ℝ) := by
    rw [h8Nm1_cast, show 8 * (N : ℝ) - 1 + 1 = ((8 * N : ℕ) : ℝ) by push_cast; ring, hlog8N]
    calc (7 : ℝ) * (N : ℝ) / ((q + 3 : ℕ) : ℝ)
        = (7 * (N : ℝ) * Real.log 2) / (((q + 3 : ℕ) : ℝ) * Real.log 2) := by field_simp
      _ ≤ ((8 * (N : ℝ) - 1) * Real.log 2 - ((q + 3 : ℕ) : ℝ) * Real.log 2) /
            (((q + 3 : ℕ) : ℝ) * Real.log 2) :=
            div_le_div_of_nonneg_right (by nlinarith) (by positivity)
      _ ≤ ((8 * (N : ℝ) - 1) * Real.log 2 - ((q + 3 : ℕ) : ℝ) * Real.log 2) /
            Real.log ((8 * N - 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left hnum_pos hlog8Nm1_pos hlog8Nm1_le
      _ = ((8 * (N : ℝ) - 1) * Real.log 2 - ((q + 3 : ℕ) : ℝ) * Real.log 2) /
            Real.log (8 * (N : ℝ) - 1) := by rw [h8Nm1_cast]
  exact hnum_ge.trans hpi_hi

/-- Auxiliary real-number inequality for `q ≥ 12`:
`log 2` bounds `0.69 < log 2 < 0.70`, used to turn Chebyshev's bounds into a clean count. -/
private theorem pi_band_real_bound {q : ℕ} (hq : 12 ≤ q) :
    ((2 ^ q : ℕ) : ℝ) / (q : ℝ) ≤
      (Nat.primeCounting (2 ^ (q + 3) - 1) : ℝ) - (Nat.primeCounting (2 ^ q - 1) : ℝ) := by
  have hpi_hi := pi_band_hi_bound hq
  have hpi_lo := pi_band_lo_bound hq
  set N : ℕ := 2 ^ q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hq_r : (12 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hq3_pos : (0 : ℝ) < ((q + 3 : ℕ) : ℝ) := by positivity
  have hcomb : (N : ℝ) / (q : ℝ) ≤
      7 * (N : ℝ) / ((q + 3 : ℕ) : ℝ) - (4 * (N : ℝ) / (q : ℝ) + (N : ℝ) / (2 * (q : ℝ))) := by
    push_cast
    rw [le_sub_iff_add_le]
    have hlhs : (N : ℝ) / (q : ℝ) + (4 * (N : ℝ) / (q : ℝ) + (N : ℝ) / (2 * (q : ℝ))) =
        (11 : ℝ) * (N : ℝ) / (2 * (q : ℝ)) := by field_simp; ring
    rw [hlhs, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  linarith

/-- **Prime density in `[2^q, 2^(q + 3))`**: for every `q ≥ 12`, there are at least `2^q / q`
primes in `[2^q, 2^(q + 3))`. -/
theorem card_primesInBand_ge {q : ℕ} (hq : 12 ≤ q) :
    2 ^ q / q ≤ (primesInBand q).card := by
  have hcard_eq : (primesInBand q).card =
      Nat.primeCounting (2 ^ (q + 3) - 1) - Nat.primeCounting (2 ^ q - 1) := by
    unfold primesInBand
    simp only [Nat.primeCounting, Nat.primeCounting']
    have h1 : 2 ^ (q + 3) - 1 + 1 = 2 ^ (q + 3) := Nat.sub_add_cancel (Nat.one_le_two_pow)
    have h2 : 2 ^ q - 1 + 1 = 2 ^ q := Nat.sub_add_cancel (Nat.one_le_two_pow)
    rw [h1, h2, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    have hsub : (Finset.range (2 ^ q)).filter Nat.Prime ⊆
        (Finset.range (2 ^ (q + 3))).filter Nat.Prime :=
      Finset.filter_subset_filter _ (Finset.range_mono (Nat.pow_le_pow_right (by norm_num) (by omega)))
    have hsdiff :
        ((Finset.range (2 ^ (q + 3))).filter Nat.Prime) \ ((Finset.range (2 ^ q)).filter Nat.Prime) =
        (Finset.Ico (2 ^ q) (2 ^ (q + 3))).filter Nat.Prime := by
      ext x; simp only [mem_sdiff, mem_filter, mem_range, mem_Ico]
      by_cases hp : x.Prime
      · simp [hp]; omega
      · simp [hp]
    rw [← hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
  have hreal := pi_band_real_bound hq
  have hmono : Nat.primeCounting (2 ^ q - 1) ≤ Nat.primeCounting (2 ^ (q + 3) - 1) :=
    Nat.monotone_primeCounting (Nat.sub_le_sub_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1)
  rw [hcard_eq]
  have hcast : ((Nat.primeCounting (2 ^ (q + 3) - 1) - Nat.primeCounting (2 ^ q - 1) : ℕ) : ℝ) =
      (Nat.primeCounting (2 ^ (q + 3) - 1) : ℝ) - (Nat.primeCounting (2 ^ q - 1) : ℝ) :=
    Nat.cast_sub hmono
  have hdiv : ((2 ^ q / q : ℕ) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) / (q : ℝ) := Nat.cast_div_le
  exact_mod_cast hdiv.trans (hreal.trans hcast.symm.le)

/-- Every prime in `primesInBand q` (for `q ≥ 2`) is odd. -/
theorem odd_of_mem_primesInBand {q p : ℕ} (hq : 2 ≤ q) (hp : p ∈ primesInBand q) : Odd p := by
  simp only [primesInBand, mem_filter, mem_Ico] at hp
  have hge : 4 ≤ p := le_trans (show 4 ≤ 2 ^ q by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq) hp.1.1
  exact hp.2.odd_of_ne_two (by omega)

/-! ### 2. Miller–Rabin completeness and soundness -/

/-- The exponent `s` in `n - 1 = 2^s * d` (`d` odd). -/
def mrS (n : ℕ) : ℕ := (n - 1).factorization 2

/-- The odd part `d` in `n - 1 = 2^s * d`. -/
def mrD (n : ℕ) : ℕ := (n - 1) / 2 ^ mrS n

theorem mrS_mul_mrD (n : ℕ) : 2 ^ mrS n * mrD n = n - 1 :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd (n - 1) 2)

theorem mrD_odd {n : ℕ} (hn : 2 ≤ n) : Odd (mrD n) := by
  rw [Nat.odd_iff]
  by_contra h
  have h2 : 2 ∣ mrD n := Nat.dvd_of_mod_eq_zero (by omega)
  have hpow : 2 ^ (mrS n + 1) ∣ n - 1 := by
    rw [pow_succ, ← mrS_mul_mrD n]
    exact mul_dvd_mul_left (2 ^ mrS n) h2
  have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hpow
  have : mrS n + 1 ≤ mrS n := hle
  omega

theorem mrS_pos_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) : 1 ≤ mrS n := by
  have heven : 2 ∣ n - 1 := by obtain ⟨k, hk⟩ := hodd; exact ⟨k, by omega⟩
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp (by simpa using heven)

/-- The Miller–Rabin strong pseudoprime predicate for base `a` modulo `n`:
`a^d ≡ 1 (mod n)` or `∃ r < s, a^(2^r * d) ≡ -1 (mod n)`. -/
def mrPass (n a : ℕ) : Prop :=
  (a : ZMod n) ^ mrD n = 1 ∨ ∃ r < mrS n, (a : ZMod n) ^ (2 ^ r * mrD n) = -1

noncomputable instance decidableMrPass (n a : ℕ) : Decidable (mrPass n a) := by
  unfold mrPass; exact Classical.propDecidable _

/-- If `a` passes Miller–Rabin for `n`, then `a^(n - 1) = 1` in `ZMod n`. -/
theorem pow_sub_one_eq_one_of_mrPass {n a : ℕ} (h : mrPass n a) :
    (a : ZMod n) ^ (n - 1) = 1 := by
  rw [← mrS_mul_mrD n]
  rcases h with hd | ⟨r, hr, hneg⟩
  · rw [mul_comm, pow_mul, hd, one_pow]
  · obtain ⟨k, hk⟩ : ∃ k, mrS n = r + 1 + k := ⟨mrS n - r - 1, by omega⟩
    have hexp : 2 ^ mrS n * mrD n = (2 ^ r * mrD n) * 2 * 2 ^ k := by
      rw [hk, pow_add, pow_add, pow_one]; ring
    rw [hexp, pow_mul, pow_mul, hneg, neg_one_sq, one_pow]

/-- **Miller–Rabin completeness**: every odd prime `p` passes for every `a ∈ [1, p)`. -/
theorem mrPass_of_prime {p a : ℕ} (hp : p.Prime) (_hodd : Odd p) (ha1 : 1 ≤ a) (hap : a < p) :
    mrPass p a := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ a := (ZMod.natCast_eq_zero_iff a p).mp h0
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hfermat : (a : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one ha0
  rw [← mrS_mul_mrD p] at hfermat
  -- Consider the least `j ≤ mrS p` such that `a ^ (2^j * d) = 1`.
  have hex : ∃ j, j ≤ mrS p ∧ (a : ZMod p) ^ (2 ^ j * mrD p) = 1 := ⟨mrS p, le_rfl, hfermat⟩
  let j := Nat.find hex
  have hj_spec : j ≤ mrS p ∧ (a : ZMod p) ^ (2 ^ j * mrD p) = 1 := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos j with hj0 | hj_pos
  · left; simpa [hj0] using hj_spec.2
  · right
    refine ⟨j - 1, by omega, ?_⟩
    have hne1 : (a : ZMod p) ^ (2 ^ (j - 1) * mrD p) ≠ 1 := by
      intro heq
      have hle := Nat.find_min' hex (m := j - 1) ⟨by omega, heq⟩
      omega
    have hsq : ((a : ZMod p) ^ (2 ^ (j - 1) * mrD p)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 ^ (j - 1) * mrD p * 2 = 2 ^ j * mrD p by
        conv_rhs => rw [show j = (j - 1) + 1 by omega, pow_succ]
        ring]
      exact hj_spec.2
    rcases sq_eq_one_iff.mp hsq with h1 | hm1
    · exact absurd h1 hne1
    · exact hm1

/-- Helper: in `ZMod n` for odd `n > 2`, `-1 ≠ 1`. -/
private theorem neg_one_ne_one_zmod {n : ℕ} (hn : 3 ≤ n) : (-1 : ZMod n) ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by
    have : (1 : ZMod n) + 1 = 0 := by
      calc (1 : ZMod n) + 1 = (-1 : ZMod n) + 1 := congrArg (· + 1) h.symm
        _ = 0 := neg_add_cancel 1
    simpa [one_add_one_eq_two] using this
  have hdvd : n ∣ 2 := (ZMod.natCast_eq_zero_iff 2 n).mp h2
  have := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Helper: if `p^2 ∣ n` for a prime `p`, then `∃ u : (ZMod n)ˣ, u ^ (n - 1) ≠ 1`. -/
private theorem exists_unit_pow_ne_one_of_sq_dvd {n p : ℕ} (hp : p.Prime) (hdvd : p ^ 2 ∣ n)
    (hn : 0 < n) : ∃ u : (ZMod n)ˣ, u ^ (n - 1) ≠ 1 := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨q, hq⟩ := hdvd
  set m := p * q
  have hnm : n = p * m := by rw [hq, sq, mul_assoc]
  have hm_pos : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · rw [h0, mul_zero] at hnm; omega
    · exact hpos
  have hm_lt : m < n := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hm_ne : (m : ZMod n) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd hm_pos ((ZMod.natCast_eq_zero_iff m n).mp h0)
    omega
  have hm_sq : (m : ZMod n) * (m : ZMod n) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    refine ⟨q, ?_⟩
    rw [hq]; simp only [m, sq]; ring
  -- Define the unit `u = 1 + m` with inverse `1 - m`.
  let u : (ZMod n)ˣ :=
    ⟨1 + (m : ZMod n), 1 - (m : ZMod n),
     by ring_nf; rw [sq, hm_sq, sub_zero],
     by ring_nf; rw [sq, hm_sq, sub_zero]⟩
  have hpow : ∀ k : ℕ, ((u : ZMod n)) ^ k = 1 + (k : ZMod n) * (m : ZMod n) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      show (1 + (k : ZMod n) * (m : ZMod n)) * (1 + (m : ZMod n)) =
        1 + ((k + 1 : ℕ) : ZMod n) * (m : ZMod n)
      push_cast
      calc (1 + (k : ZMod n) * (m : ZMod n)) * (1 + (m : ZMod n))
          = 1 + ((k : ZMod n) + 1) * (m : ZMod n) + (k : ZMod n) * ((m : ZMod n) * (m : ZMod n)) := by
              ring
        _ = 1 + ((k : ZMod n) + 1) * (m : ZMod n) := by rw [hm_sq, mul_zero, add_zero]
  refine ⟨u, fun h => ?_⟩
  have h1 : ((u : ZMod n)) ^ (n - 1) = 1 := congrArg Units.val h
  rw [hpow (n - 1)] at h1
  have h2 : ((n - 1 : ℕ) : ZMod n) * (m : ZMod n) = 0 := by
    have := sub_eq_zero.mpr h1
    simpa using this
  have hnm1 : ((n - 1 : ℕ) : ZMod n) = -1 := by
    have : ((n - 1 : ℕ) : ZMod n) + (1 : ZMod n) = 0 := by
      rw [← Nat.cast_one (R := ZMod n), ← Nat.cast_add, Nat.sub_add_cancel hn,
        ZMod.natCast_self]
    exact eq_neg_of_add_eq_zero_left this
  rw [hnm1, neg_one_mul, neg_eq_zero] at h2
  exact hm_ne h2

/-- **Miller–Rabin soundness**: for every odd composite `n ≥ 3`, at most `(n - 1) / 2` bases in
`[1, n)` pass the Miller–Rabin test. -/
theorem card_mrLiars_le {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    2 * ((Finset.Ico 1 n).filter fun a => mrPass n a).card ≤ n - 1 := by
  have : NeZero n := ⟨by omega⟩
  -- Construct a proper subgroup `H` of `(ZMod n)ˣ` containing every unit that passes Miller–Rabin.
  have hsub : ∃ H : Subgroup (ZMod n)ˣ,
      (∀ u : (ZMod n)ˣ, (u : ZMod n) ^ mrD n = 1 ∨
        (∃ r < mrS n, (u : ZMod n) ^ (2 ^ r * mrD n) = -1) → u ∈ H) ∧
      H ≠ ⊤ := by
    by_cases hferm : ∃ u : (ZMod n)ˣ, u ^ (n - 1) ≠ 1
    · obtain ⟨u₀, hu₀⟩ := hferm
      let φ : (ZMod n)ˣ →* (ZMod n)ˣ := powMonoidHom (n - 1)
      refine ⟨φ.ker, fun u hu => ?_, fun htop => hu₀ ?_⟩
      · change u ^ (n - 1) = 1
        apply Units.ext
        push_cast
        rw [← mrS_mul_mrD n]
        rcases hu with hd | ⟨r, hr, hneg⟩
        · rw [mul_comm, pow_mul, hd, one_pow]
        · obtain ⟨k, hk⟩ : ∃ k, mrS n = r + 1 + k := ⟨mrS n - r - 1, by omega⟩
          have hexp : 2 ^ mrS n * mrD n = (2 ^ r * mrD n) * 2 * 2 ^ k := by
            rw [hk, pow_add, pow_add, pow_one]; ring
          rw [hexp, pow_mul, pow_mul, hneg, neg_one_sq, one_pow]
      · have : u₀ ∈ φ.ker := by rw [htop]; trivial
        exact this
    · push Not at hferm
      -- `n` must be squarefree, else `exists_unit_pow_ne_one_of_sq_dvd` contradicts `hferm`.
      let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hp_dvd : p ∣ n := Nat.minFac_dvd n
      have hnot_sq : ¬ p ^ 2 ∣ n := fun hsq => by
        obtain ⟨u, hu⟩ := exists_unit_pow_ne_one_of_sq_dvd hp hsq (by omega)
        exact hu (hferm u)
      set m := n / p
      have hnm : p * m = n := Nat.mul_div_cancel' hp_dvd
      have hp_ge3 : 3 ≤ p := by
        have h2 := hp.two_le
        have hne2 : p ≠ 2 := by
          intro hp2
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨j, hj⟩ := hp_dvd
          rw [hp2] at hj
          omega
        omega
      have hm_ge3 : 3 ≤ m := by
        have hm_ne1 : m ≠ 1 := by
          intro hm1; rw [hm1, mul_one] at hnm; exact hcomp (hnm ▸ hp)
        have hm_odd : Odd m := by
          by_contra hnot
          have h2m : 2 ∣ m := Nat.dvd_of_mod_eq_zero (by rw [Nat.odd_iff] at hnot; omega)
          have h2n : 2 ∣ n := hnm ▸ dvd_mul_of_dvd_right h2m p
          obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := h2n; omega
        have hm_pos : 0 < m := by
          rcases Nat.eq_zero_or_pos m with h0 | hpos
          · rw [h0, mul_zero] at hnm; omega
          · exact hpos
        obtain ⟨k, hk⟩ := hm_odd; omega
      have hcop : Nat.Coprime p m := by
        refine (hp.coprime_iff_not_dvd).2 fun hpm => hnot_sq ?_
        rw [sq, ← hnm]
        exact mul_dvd_mul_left p hpm
      -- Pick the largest `r < mrS n` for which `∃ u : (ZMod n)ˣ, u ^ (2^r * d) = -1`.
      have hs_pos : 1 ≤ mrS n := mrS_pos_of_odd hn hodd
      have h0_mem : 0 ∈ (Finset.range (mrS n)).filter fun r =>
          ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ (2 ^ r * mrD n) = -1 := by
        rw [mem_filter, mem_range]
        refine ⟨by omega, ⟨-1, ?_⟩⟩
        simp only [pow_zero, one_mul, Units.val_neg, Units.val_one]
        exact (mrD_odd (by omega)).neg_one_pow
      set Rset := (Finset.range (mrS n)).filter fun r =>
        ∃ u : (ZMod n)ˣ, (u : ZMod n) ^ (2 ^ r * mrD n) = -1
      have hR_ne : Rset.Nonempty := ⟨0, h0_mem⟩
      let r := Rset.max' hR_ne
      have hr_mem : r ∈ Rset := Finset.max'_mem Rset hR_ne
      have hr_lt : r < mrS n := mem_range.mp (mem_filter.mp hr_mem).1
      obtain ⟨u₀, hu₀⟩ := (mem_filter.mp hr_mem).2
      have hr_max : ∀ r' < mrS n, (∃ u : (ZMod n)ˣ, (u : ZMod n) ^ (2 ^ r' * mrD n) = -1) →
          r' ≤ r := fun r' hr' hex =>
        Finset.le_max' Rset r' (mem_filter.mpr ⟨mem_range.mpr hr', hex⟩)
      -- Define `H = {u : (ZMod n)ˣ | (u : ZMod n)^(2^r * d) ∈ {1, -1}}`.
      let e := 2 ^ r * mrD n
      let H : Subgroup (ZMod n)ˣ :=
        { carrier := {u | (u : ZMod n) ^ e = 1 ∨ (u : ZMod n) ^ e = -1}
          one_mem' := Or.inl (by simp)
          mul_mem' := fun {a b} ha hb => by
            simp only [Set.mem_ofPred_eq, Units.val_mul, mul_pow] at ha hb ⊢
            rcases ha with ha | ha <;> rcases hb with hb | hb <;>
              simp [ha, hb]
          inv_mem' := fun {a} ha => by
            simp only [Set.mem_ofPred_eq] at ha ⊢
            have hinv : ((a⁻¹ : (ZMod n)ˣ) : ZMod n) ^ e * (a : ZMod n) ^ e = 1 := by
              rw [← mul_pow, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_pow]
            rcases ha with ha | ha
            · left; rw [ha, mul_one] at hinv; exact hinv
            · right; rw [ha, mul_neg_one, neg_eq_iff_eq_neg] at hinv; exact hinv }
      refine ⟨H, fun u hu => ?_, ?_⟩
      · show (u : ZMod n) ^ e = 1 ∨ (u : ZMod n) ^ e = -1
        rcases hu with hd | ⟨r', hr', hneg⟩
        · left; change (u : ZMod n) ^ (2 ^ r * mrD n) = 1
          rw [mul_comm, pow_mul, hd, one_pow]
        · have hle : r' ≤ r := hr_max r' hr' ⟨u, hneg⟩
          rcases hle.eq_or_lt with rfl | hlt
          · right; exact hneg
          · left
            obtain ⟨k, hk⟩ : ∃ k, r = r' + 1 + k := ⟨r - r' - 1, by omega⟩
            have hexp : 2 ^ r * mrD n = (2 ^ r' * mrD n) * 2 * 2 ^ k := by
              rw [hk, pow_add, pow_add, pow_one]; ring
            change (u : ZMod n) ^ (2 ^ r * mrD n) = 1
            rw [hexp, pow_mul, pow_mul, hneg, neg_one_sq, one_pow]
      · -- Use CRT `ZMod n ≃+* ZMod p × ZMod m` to build `y ∈ (ZMod n)ˣ \ H`.
        have : NeZero p := ⟨by omega⟩
        have : NeZero m := ⟨by omega⟩
        let crt : ZMod n ≃+* ZMod p × ZMod m :=
          (ZMod.ringEquivCongr hnm.symm).trans (ZMod.chineseRemainder hcop)
        let crtU : (ZMod n)ˣ ≃* (ZMod p)ˣ × (ZMod m)ˣ :=
          (Units.mapEquiv crt.toMulEquiv).trans MulEquiv.prodUnits
        let u₀p : (ZMod p)ˣ := (crtU u₀).1
        let y : (ZMod n)ˣ := crtU.symm (u₀p, 1)
        intro htop
        have hy_mem : y ∈ H := by rw [htop]; trivial
        have hy_crt : crt (y : ZMod n) = ((u₀p : ZMod p), (1 : ZMod m)) := by
          have h1 : crtU y = (u₀p, 1) := crtU.apply_symm_apply (u₀p, 1)
          have hf := congrArg Prod.fst h1
          have hs := congrArg Prod.snd h1
          apply Prod.ext
          · exact congrArg Units.val hf
          · exact congrArg Units.val hs
        have hu₀_crt1 : (crt (u₀ : ZMod n)).1 = (u₀p : ZMod p) := rfl
        have hy_pow : crt ((y : ZMod n) ^ e) = (-1, 1) := by
          rw [map_pow, hy_crt]
          have h1 : ((u₀p : ZMod p)) ^ e = -1 := by
            have hc : (crt ((u₀ : ZMod n) ^ e)).1 = (-1 : ZMod p) := by
              rw [hu₀, map_neg, map_one]; rfl
            rw [map_pow] at hc
            simpa [hu₀_crt1] using hc
          apply Prod.ext
          · simpa using h1
          · simp
        rcases hy_mem with h1 | hm1
        · have hpair := hy_pow.symm.trans (by rw [h1, map_one]; rfl : crt ((y : ZMod n) ^ e) = (1, 1))
          exact neg_one_ne_one_zmod hp_ge3 (congrArg Prod.fst hpair)
        · have hpair := hy_pow.symm.trans (by rw [hm1, map_neg, map_one]; rfl : crt ((y : ZMod n) ^ e) = (-1, -1))
          exact neg_one_ne_one_zmod hm_ge3 (congrArg Prod.snd hpair).symm
  classical
  obtain ⟨H, hH_mem, hH_ne⟩ := hsub
  -- Bound `card H` via Lagrange's theorem: `2 * card H ≤ card (ZMod n)ˣ = φ(n) ≤ n - 1`.
  have hdvd : Fintype.card H ∣ Fintype.card (ZMod n)ˣ := by
    simpa only [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H
  have hlt : Fintype.card H < Fintype.card (ZMod n)ˣ := by
    have hle : Fintype.card H ≤ Fintype.card (ZMod n)ˣ := by
      simpa only [Nat.card_eq_fintype_card] using Subgroup.card_le_card_group H
    refine lt_of_le_of_ne hle fun heq => hH_ne ?_
    have hfin : (H : Set (ZMod n)ˣ).toFinset = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa using heq)
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hx : x ∈ (H : Set (ZMod n)ˣ).toFinset := by rw [hfin]; exact mem_univ x
      simpa using hx
  obtain ⟨q, hq⟩ := hdvd
  have hq_ge2 : 2 ≤ q := by
    rcases q with _ | _ | q'
    · simp only [mul_zero] at hq
      exact absurd hq (Fintype.card_pos (α := (ZMod n)ˣ)).ne'
    · simp only [Nat.zero_add, mul_one] at hq; omega
    · omega
  have hcard_H : 2 * Fintype.card H ≤ n - 1 := by
    have hphi : Fintype.card (ZMod n)ˣ = Nat.totient n := ZMod.card_units_eq_totient n
    have hphi_le : Nat.totient n ≤ n - 1 := by
      have : Nat.totient n < n := Nat.totient_lt n (by omega)
      omega
    nlinarith
  -- Inject `{a ∈ Ico 1 n | mrPass n a}` into `H`.
  have hinj_card : ((Finset.Ico 1 n).filter fun a => mrPass n a).card ≤ Fintype.card H := by
    have hmap : ∀ a ∈ (Finset.Ico 1 n).filter fun a => mrPass n a,
        ∃ u : H, (u.1 : ZMod n) = (a : ZMod n) := by
      intro a ha
      have hmr : mrPass n a := (mem_filter.mp ha).2
      have hpow1 : (a : ZMod n) ^ (n - 1) = 1 := pow_sub_one_eq_one_of_mrPass hmr
      let u : (ZMod n)ˣ :=
        ⟨(a : ZMod n), (a : ZMod n) ^ (n - 2),
         by rw [← pow_succ', show n - 2 + 1 = n - 1 by omega]; exact hpow1,
         by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]; exact hpow1⟩
      refine ⟨⟨u, hH_mem u ?_⟩, rfl⟩
      exact hmr
    choose f hf using hmap
    have hcard := Finset.card_le_card_of_injOn
      (fun a => if ha : a ∈ (Finset.Ico 1 n).filter (mrPass n) then f a ha else 1)
      (s := (Finset.Ico 1 n).filter fun a => mrPass n a)
      (t := (Finset.univ : Finset H))
      (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
      (fun a₁ ha₁ a₂ ha₂ heq => by
        have hm1 : a₁ ∈ (Finset.Ico 1 n).filter (mrPass n) := Finset.mem_coe.mp ha₁
        have hm2 : a₂ ∈ (Finset.Ico 1 n).filter (mrPass n) := Finset.mem_coe.mp ha₂
        dsimp only at heq
        rw [dite_eq_left_of_eq_true (eq_true hm1), dite_eq_left_of_eq_true (eq_true hm2)] at heq
        have hcast : (a₁ : ZMod n) = (a₂ : ZMod n) := by
          rw [← hf a₁ hm1, ← hf a₂ hm2, heq]
        have hlt1 : a₁ < n := (mem_Ico.mp (mem_filter.mp hm1).1).2
        have hlt2 : a₂ < n := (mem_Ico.mp (mem_filter.mp hm2).1).2
        rw [← ZMod.val_natCast_of_lt hlt1, ← ZMod.val_natCast_of_lt hlt2, hcast])
    simpa using hcard
  omega

/-- **Miller–Rabin rejection bound over `[0, 2^(q + 3))`**:
for any odd composite `n ∈ [2^q, 2^(q + 3))` (`q ≥ 2`), at most `31 * 2^(q - 2)` bases
`a ∈ [0, 2^(q + 3))` fail to witness compositeness (i.e., have `a = 0 ∨ n ≤ a ∨ mrPass n a`).
Equivalently, at least `1 / 32` of `[0, 2^(q + 3))` are Miller–Rabin witnesses! -/
theorem card_mrNonWitness_range_le {q n : ℕ} (hq : 2 ≤ q) (hn_lo : 2 ^ q ≤ n)
    (hn_hi : n < 2 ^ (q + 3)) (hodd : Odd n) (hcomp : ¬ n.Prime) :
    32 * ((Finset.range (2 ^ (q + 3))).filter fun a => a = 0 ∨ n ≤ a ∨ mrPass n a).card ≤
      31 * 2 ^ (q + 3) := by
  have hn3 : 3 ≤ n := by
    have : 4 ≤ 2 ^ q := calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
    omega
  -- Count witnesses in `[1, n)`: there are `(n - 1) - #liars ≥ (n - 1) / 2 ≥ 2^q / 4` of them.
  set W := (Finset.Ico 1 n).filter fun a => ¬ mrPass n a
  set L := (Finset.Ico 1 n).filter fun a => mrPass n a
  have hWL : W.card + L.card = n - 1 := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.Ico 1 n) (p := mrPass n)
    simpa [W, L, add_comm] using hpart
  have hliar : 2 * L.card ≤ n - 1 := card_mrLiars_le hn3 hodd hcomp
  have hW_ge : 2 * W.card ≥ n - 1 := by omega
  -- Every `a ∈ W` lies in `range (2^(q+3))` and does NOT satisfy `a = 0 ∨ n ≤ a ∨ mrPass n a`.
  set Bad := (Finset.range (2 ^ (q + 3))).filter fun a => a = 0 ∨ n ≤ a ∨ mrPass n a
  have hdisj : Disjoint W Bad := by
    rw [Finset.disjoint_left]
    intro a haW haBad
    simp only [W, Bad, mem_filter, mem_Ico, mem_range] at haW haBad
    rcases haBad.2 with rfl | hle | hpass
    · omega
    · omega
    · exact haW.2 hpass
  have hunion_sub : W ∪ Bad ⊆ Finset.range (2 ^ (q + 3)) := by
    intro a ha
    rcases mem_union.mp ha with haW | haBad
    · simp only [W, mem_filter, mem_Ico] at haW
      exact mem_range.mpr (lt_trans haW.1.2 hn_hi)
    · exact (mem_filter.mp haBad).1
  have hcard_le : W.card + Bad.card ≤ 2 ^ (q + 3) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans (by simp)
  have hpow : 2 ^ (q + 3) = 8 * 2 ^ q := by rw [pow_add]; ring
  -- Since `n` is odd and `n ≥ 2^q` (even), `n ≥ 2^q + 1`, so `n - 1 ≥ 2^q`.
  have hW_ge_pow : 2 * W.card ≥ 2 ^ q := by
    have h2dvd : 2 ∣ 2 ^ q := dvd_pow_self 2 (by omega)
    have hne : n ≠ 2 ^ q := by
      intro heq; rw [heq] at hodd
      obtain ⟨k, hk⟩ := hodd; obtain ⟨j, hj⟩ := h2dvd; omega
    omega
  omega

end Vizing.Dict
