module

public import WordRAM.CoinsFresh
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# Restart scheme tail bounds for Proposition 5.6

Formalizes the dictionary restart scheme (see `README.md`, "The dictionaries"), turning a per-phase
dictionary failure probability `p` into a `1 - n^{-d}` high-probability bound for both Theorem 1.1
(`O(m log n)`) and Corollary C.1 (`O(m log Δ)`):

1. `restart_attempts_prob`: for `R` adaptive prefix-determined attempts on `WordRAM.coins`, each
   failing with conditional probability at most `p`, the probability of incurring at least `F`
   failures (equivalently, completing fewer than `P = R - F + 1` phases) is at most
   `Nat.choose R F * p ^ F`.
2. `restart_choose_mul_pow_le`: whenever `R ≤ 2 * F`, `Nat.choose R F * p ^ F ≤ (4 * p) ^ F`.
3. `restart_theorem_1_1`: when `p ≤ 1 / 8` and `R = 2 * P + 2 * d * (Nat.log 2 n + 1)`, the
   probability of failing to complete `P` phases within `R` attempts is at most `(n : ENNReal)⁻¹ ^ d`.
4. `restart_corollary_C_1`: when `n ≤ 2 * k` and `p ≤ min (1 / 8) (C_fail / k ^ 7)`, with
   `R_extra = restartExtraC1 C_fail d` (a constant depending only on `C_fail` and `d`, independent
   of `n` and `P`) and `R = 2 * P + R_extra` attempts, the probability of failing to complete `P`
   phases is at most `(n : ENNReal)⁻¹ ^ d`.
-/

@[expose] public section

namespace Vizing.Dict

open WordRAM MeasureTheory

/-! ### 1. Adaptive sequential attempts on `WordRAM.coins` -/

/-- A sequence of adaptive terminating attempts on `WordRAM.coins` parameterized by state `α`:
from state `s` on the remaining random tape `ω`, `step s ω = (q, ok, s')` reads only bits `< q`
(`prefix_det`), returns `ok : Bool` (`true` = phase succeeded, `false` = attempt failed and
must be retried), and advances to state `s'`. -/
structure AdaptiveAttempts (α : Type*) where
  step : α → (ℕ → Bool) → ℕ × Bool × α
  prefix_det : ∀ s, PrefixDetermined (fun ω => some (step s ω))

/-- Run `R` sequential attempts from state `s` on tape `ω`, returning `(bitsRead, failCount)`. -/
def AdaptiveAttempts.run {α : Type*} (A : AdaptiveAttempts α) :
    ℕ → α → (ℕ → Bool) → ℕ × ℕ
  | 0, _, _ => (0, 0)
  | R + 1, s, ω =>
    let (q, ok, s') := A.step s ω
    let (q', fails) := A.run R s' (fun i => ω (q + i))
    (q + q', fails + if ok then 0 else 1)

/-- Number of successes achieved in `R` attempts (`R - failCount`). -/
def AdaptiveAttempts.successes {α : Type*} (A : AdaptiveAttempts α)
    (R : ℕ) (s : α) (ω : ℕ → Bool) : ℕ :=
  R - (A.run R s ω).2

theorem AdaptiveAttempts.run_fails_le {α : Type*} (A : AdaptiveAttempts α) :
    ∀ R s ω, (A.run R s ω).2 ≤ R
  | 0, _, _ => le_rfl
  | R + 1, s, ω => by
    simp only [AdaptiveAttempts.run]
    have ih := A.run_fails_le R (A.step s ω).2.2 (fun i => ω ((A.step s ω).1 + i))
    change (A.run R (A.step s ω).2.2 fun i => ω ((A.step s ω).1 + i)).2 +
      (if (A.step s ω).2.1 = true then 0 else 1) ≤ R + 1
    split_ifs <;> omega

/-- **Negative-binomial / binomial tail bound for adaptive attempts (`restart_attempts_prob`)**:
if every attempt from every state `s` fails (`ok = false`) with probability at most `p`, then
over `R` attempts the probability of incurring at least `F` failures is at most
`Nat.choose R F * p ^ F`. -/
theorem restart_attempts_prob {α : Type*} (A : AdaptiveAttempts α) {p : ENNReal}
    (hp : ∀ s, coins {ω | (A.step s ω).2.1 = false} ≤ p) :
    ∀ (R F : ℕ) (s : α),
      coins {ω | F ≤ (A.run R s ω).2} ≤ (Nat.choose R F : ENNReal) * p ^ F := by
  intro R
  induction R with
  | zero =>
    intro F s
    cases F with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      exact prob_le_one
    | succ F =>
      have hempty : {ω | F + 1 ≤ (A.run 0 s ω).2} = ∅ := by
        ext ω; simp [AdaptiveAttempts.run]
      rw [hempty, measure_empty]; exact bot_le
  | succ R ih =>
    intro F s
    cases F with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one]
      exact prob_le_one
    | succ F =>
      let τ_fail : (ℕ → Bool) → Option (ℕ × α) := fun ω =>
        let (q, ok, s') := A.step s ω
        if ok = false then some (q, s') else none
      let τ_ok : (ℕ → Bool) → Option (ℕ × α) := fun ω =>
        let (q, ok, s') := A.step s ω
        if ok = true then some (q, s') else none
      have hτ_fail_det : PrefixDetermined τ_fail := by
        intro ω ω' q s' hω heq
        simp only [τ_fail] at hω ⊢
        split_ifs at hω with hok
        · injection hω with hpair
          have hq : (A.step s ω).1 = q := congrArg Prod.fst hpair
          have hs' : (A.step s ω).2.2 = s' := congrArg Prod.snd hpair
          have hstep_eq : some (A.step s ω') = some (A.step s ω) := by
            apply A.prefix_det s (q := (A.step s ω).1) (x := (A.step s ω).2)
            · rfl
            · intro i hi; exact heq i (hq ▸ hi)
          injection hstep_eq with heq_step
          change (if (A.step s ω').2.1 = false then some ((A.step s ω').1, (A.step s ω').2.2)
            else none) = some (q, s')
          simp [heq_step, hok, hq, hs']
      have hτ_ok_det : PrefixDetermined τ_ok := by
        intro ω ω' q s' hω heq
        simp only [τ_ok] at hω ⊢
        split_ifs at hω with hok
        · injection hω with hpair
          have hq : (A.step s ω).1 = q := congrArg Prod.fst hpair
          have hs' : (A.step s ω).2.2 = s' := congrArg Prod.snd hpair
          have hstep_eq : some (A.step s ω') = some (A.step s ω) := by
            apply A.prefix_det s (q := (A.step s ω).1) (x := (A.step s ω).2)
            · rfl
            · intro i hi; exact heq i (hq ▸ hi)
          injection hstep_eq with heq_step
          change (if (A.step s ω').2.1 = true then some ((A.step s ω').1, (A.step s ω').2.2)
            else none) = some (q, s')
          simp [heq_step, hok, hq, hs']
      let E1 : Set (ℕ → Bool) :=
        {ω | ∃ q s', τ_fail ω = some (q, s') ∧ F ≤ (A.run R s' (fun i => ω (q + i))).2}
      let E2 : Set (ℕ → Bool) :=
        {ω | ∃ q s', τ_ok ω = some (q, s') ∧ F + 1 ≤ (A.run R s' (fun i => ω (q + i))).2}
      have hsub : {ω | F + 1 ≤ (A.run (R + 1) s ω).2} ⊆ E1 ∪ E2 := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, AdaptiveAttempts.run] at hω
        change F + 1 ≤ (A.run R (A.step s ω).2.2 fun i => ω ((A.step s ω).1 + i)).2 +
          (if (A.step s ω).2.1 = true then 0 else 1) at hω
        cases hok : (A.step s ω).2.1 with
        | false =>
          left
          refine ⟨(A.step s ω).1, (A.step s ω).2.2, ?_, ?_⟩
          · simp [τ_fail, hok]
          · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hω; omega
        | true =>
          right
          refine ⟨(A.step s ω).1, (A.step s ω).2.2, ?_, ?_⟩
          · simp [τ_ok, hok]
          · simp only [hok, ↓reduceIte, add_zero] at hω; exact hω
      have hE1 : coins E1 ≤ p * ((Nat.choose R F : ENNReal) * p ^ F) := by
        have h1 := coins_fresh_bits_shift_mul τ_fail hτ_fail_det
          (fun _ s' => {ω | F ≤ (A.run R s' ω).2})
          (fun _ _ s' _ => ih F s')
        have h2 : coins {ω | (τ_fail ω).isSome} ≤ p := by
          have heq : {ω | (τ_fail ω).isSome} = {ω | (A.step s ω).2.1 = false} := by
            ext ω; simp only [Set.mem_ofPred_eq, τ_fail]
            cases (A.step s ω).2.1 <;> simp
          rw [heq]; exact hp s
        exact h1.trans (mul_le_mul_left h2 _)
      have hE2 : coins E2 ≤ (Nat.choose R (F + 1) : ENNReal) * p ^ (F + 1) :=
        coins_fresh_bits_shift τ_ok hτ_ok_det
          (fun _ s' => {ω | F + 1 ≤ (A.run R s' ω).2})
          (fun _ _ s' _ => ih (F + 1) s')
      calc coins {ω | F + 1 ≤ (A.run (R + 1) s ω).2}
          ≤ coins (E1 ∪ E2) := measure_mono hsub
        _ ≤ coins E1 + coins E2 := measure_union_le E1 E2
        _ ≤ p * ((Nat.choose R F : ENNReal) * p ^ F) +
              (Nat.choose R (F + 1) : ENNReal) * p ^ (F + 1) := add_le_add hE1 hE2
        _ = ((Nat.choose R F : ENNReal) + (Nat.choose R (F + 1) : ENNReal)) * p ^ (F + 1) := by
            rw [pow_succ]; ring
        _ = (Nat.choose (R + 1) (F + 1) : ENNReal) * p ^ (F + 1) := by
            rw [Nat.choose_succ_succ, Nat.cast_add]

/-- Corollary in terms of phases completed: failing to achieve `P` successes in `R` attempts
(`P ≤ R`) requires at least `R - P + 1` failures, hence has probability at most
`Nat.choose R (R - P + 1) * p ^ (R - P + 1)`. -/
theorem restart_phases_prob {α : Type*} (A : AdaptiveAttempts α) {p : ENNReal}
    (hp : ∀ s, coins {ω | (A.step s ω).2.1 = false} ≤ p)
    {R P : ℕ} (hPR : P ≤ R) (s : α) :
    coins {ω | A.successes R s ω < P} ≤
      (Nat.choose R (R - P + 1) : ENNReal) * p ^ (R - P + 1) := by
  have hsub : {ω | A.successes R s ω < P} ⊆ {ω | R - P + 1 ≤ (A.run R s ω).2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, AdaptiveAttempts.successes] at hω ⊢
    omega
  exact (measure_mono hsub).trans (restart_attempts_prob A hp R (R - P + 1) s)

/-! ### 2. Numeric tail bounds for Theorem 1.1 and Corollary C.1 -/

/-- Whenever `R ≤ 2 * F`, `Nat.choose R F * p ^ F ≤ (4 * p) ^ F` in `ENNReal`. -/
theorem restart_choose_mul_pow_le {R F : ℕ} (hRF : R ≤ 2 * F) (p : ENNReal) :
    (Nat.choose R F : ENNReal) * p ^ F ≤ (4 * p) ^ F := by
  have hch_nat : Nat.choose R F ≤ 4 ^ F := by
    have h1 : Nat.choose R F ≤ 2 ^ R := by
      have hsum := Nat.sum_range_choose R
      by_cases hFR : F ≤ R
      · have hmem : F ∈ Finset.range (R + 1) := Finset.mem_range.mpr (by omega)
        calc Nat.choose R F
            ≤ ∑ i ∈ Finset.range (R + 1), Nat.choose R i :=
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem
          _ = 2 ^ R := hsum
      · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    calc Nat.choose R F ≤ 2 ^ R := h1
      _ ≤ 2 ^ (2 * F) := Nat.pow_le_pow_right (by norm_num) hRF
      _ = 4 ^ F := by rw [pow_mul]; norm_num
  have hch : (Nat.choose R F : ENNReal) ≤ (4 : ENNReal) ^ F := by exact_mod_cast hch_nat
  rw [mul_pow]
  exact mul_le_mul_left hch _

private theorem ennreal_pow_le_pow_of_le_one {x : ENNReal} (hx : x ≤ 1) {a b : ℕ} (h : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc x ^ a * x ^ k ≤ x ^ a * 1 := mul_le_mul_right (pow_le_one' hx k) _
    _ = x ^ a := mul_one _

/-- Helper: for `n ≥ 1`, `((2 : ENNReal)⁻¹) ^ (Nat.log 2 n + 1) ≤ (n : ENNReal)⁻¹`. -/
theorem inv_two_pow_log_le_inv {n : ℕ} (_hn : 1 ≤ n) :
    ((2 : ENNReal)⁻¹) ^ (Nat.log 2 n + 1) ≤ (n : ENNReal)⁻¹ := by
  rw [← ENNReal.inv_pow]
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hle : (n : ENNReal) ≤ (2 : ENNReal) ^ (Nat.log 2 n + 1) := by exact_mod_cast hlt.le
  exact ENNReal.inv_le_inv.mpr hle

/-- **Restart scheme for Theorem 1.1 (`O(m log n)` time)**:
When each dictionary attempt fails with probability `p ≤ 1 / 8`, allocating
`R = 2 * P + 2 * d * (Nat.log 2 n + 1)` total attempts to complete `P` phases yields failure
probability at most `(n : ENNReal)⁻¹ ^ d` for every `n ≥ 1` and `d ≥ 1`. -/
theorem restart_theorem_1_1 {α : Type*} (A : AdaptiveAttempts α) {p : ENNReal}
    (hp : ∀ s, coins {ω | (A.step s ω).2.1 = false} ≤ p)
    (hp8 : p ≤ (8 : ENNReal)⁻¹) {n d P : ℕ} (hn : 1 ≤ n) (s : α) :
    let R := 2 * P + 2 * d * (Nat.log 2 n + 1)
    coins {ω | A.successes R s ω < P} ≤ (n : ENNReal)⁻¹ ^ d := by
  intro R
  set F := R - P + 1
  have hPR : P ≤ R := by omega
  have hRF : R ≤ 2 * F := by omega
  have hF_ge : d * (Nat.log 2 n + 1) ≤ F := by
    have h1 : d * (Nat.log 2 n + 1) ≤ 2 * d * (Nat.log 2 n + 1) := by nlinarith
    omega
  have h4p : 4 * p ≤ (2 : ENNReal)⁻¹ := by
    calc 4 * p ≤ 4 * (8 : ENNReal)⁻¹ := mul_le_mul_right hp8 4
      _ = (2 : ENNReal)⁻¹ := by
          rw [show (8 : ENNReal) = 4 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
            (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
            one_mul]
  have hhalf_le1 : (2 : ENNReal)⁻¹ ≤ 1 := by
    rw [ENNReal.inv_le_one]; norm_num
  calc coins {ω | A.successes R s ω < P}
      ≤ (Nat.choose R F : ENNReal) * p ^ F := restart_phases_prob A hp hPR s
    _ ≤ (4 * p) ^ F := restart_choose_mul_pow_le hRF p
    _ ≤ ((2 : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p F
    _ ≤ ((2 : ENNReal)⁻¹) ^ (d * (Nat.log 2 n + 1)) := ennreal_pow_le_pow_of_le_one hhalf_le1 hF_ge
    _ = (((2 : ENNReal)⁻¹) ^ (Nat.log 2 n + 1)) ^ d := by rw [mul_comm, pow_mul]
    _ ≤ (n : ENNReal)⁻¹ ^ d := pow_le_pow_left' (inv_two_pow_log_le_inv hn) d

/-- Extra attempt budget `R_extra(C_fail, d)` for Corollary C.1 (a constant independent of `n`
and the number of phases `P`). -/
def restartExtraC1 (C_fail d : ℕ) : ℕ :=
  d * (Nat.log 2 (max 2 (512 * C_fail)) + 1)

/-- **Restart scheme for Corollary C.1 (`O(m log Δ)` time)**:
When `k ≥ n / 2` (specifically `n ≤ 2 * k`) and each dictionary attempt fails with probability
`p ≤ min (1 / 8) (C_fail / k ^ 7)`, allocating only `R = 2 * P + restartExtraC1 C_fail d`
attempts (adding a constant `R_extra(d)` independent of `n` and `P`!) achieves failure
probability at most `(n : ENNReal)⁻¹ ^ d` for every `n ≥ 1`, `d ≥ 0`, and `P ≥ 0`. -/
theorem restart_corollary_C_1 {α : Type*} (A : AdaptiveAttempts α) {p : ENNReal}
    (hp : ∀ s, coins {ω | (A.step s ω).2.1 = false} ≤ p)
    {C_fail k n d P : ℕ} (hn : 1 ≤ n) (hk : n ≤ 2 * k)
    (hp8 : p ≤ (8 : ENNReal)⁻¹)
    (hp7 : p ≤ (C_fail : ENNReal) / (k : ENNReal) ^ 7) (s : α) :
    let R := 2 * P + restartExtraC1 C_fail d
    coins {ω | A.successes R s ω < P} ≤ (n : ENNReal)⁻¹ ^ d := by
  intro R
  set N0 := max 2 (512 * C_fail)
  set F := R - P + 1
  have hPR : P ≤ R := by omega
  have hRF : R ≤ 2 * F := by omega
  have hN0_ge2 : 2 ≤ N0 := le_max_left 2 _
  have hF_ge_extra : restartExtraC1 C_fail d ≤ F := by omega
  have hF_ge_d : d ≤ F := by
    have hlog : 1 ≤ Nat.log 2 N0 + 1 := by omega
    calc d = d * 1 := (mul_one d).symm
      _ ≤ d * (Nat.log 2 N0 + 1) := Nat.mul_le_mul_left d hlog
      _ = restartExtraC1 C_fail d := rfl
      _ ≤ F := hF_ge_extra
  have hbase : coins {ω | A.successes R s ω < P} ≤ (4 * p) ^ F :=
    (restart_phases_prob A hp hPR s).trans (restart_choose_mul_pow_le hRF p)
  by_cases hsmall : n ≤ N0
  · -- Small `n ≤ N0`: use `4 * p ≤ 1 / 2` and `F ≥ d * (Nat.log 2 N0 + 1)`.
    have h4p : 4 * p ≤ (2 : ENNReal)⁻¹ := by
      calc 4 * p ≤ 4 * (8 : ENNReal)⁻¹ := mul_le_mul_right hp8 4
        _ = (2 : ENNReal)⁻¹ := by
            rw [show (8 : ENNReal) = 4 * 2 by norm_num, ENNReal.mul_inv (Or.inl (by norm_num))
              (Or.inl (by norm_num)), ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
              one_mul]
    have hhalf_le1 : (2 : ENNReal)⁻¹ ≤ 1 := by rw [ENNReal.inv_le_one]; norm_num
    have hN0_inv : (N0 : ENNReal)⁻¹ ≤ (n : ENNReal)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast hsmall)
    calc coins {ω | A.successes R s ω < P}
        ≤ (4 * p) ^ F := hbase
      _ ≤ ((2 : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p F
      _ ≤ ((2 : ENNReal)⁻¹) ^ (d * (Nat.log 2 N0 + 1)) :=
          ennreal_pow_le_pow_of_le_one hhalf_le1 hF_ge_extra
      _ = (((2 : ENNReal)⁻¹) ^ (Nat.log 2 N0 + 1)) ^ d := by rw [mul_comm, pow_mul]
      _ ≤ (N0 : ENNReal)⁻¹ ^ d := pow_le_pow_left' (inv_two_pow_log_le_inv (by omega)) d
      _ ≤ (n : ENNReal)⁻¹ ^ d := pow_le_pow_left' hN0_inv d
  · -- Large `n > N0 ≥ 512 * C_fail`: show `4 * p ≤ 1 / n` using `n ≤ 2 * k`.
    have hn_gt : N0 < n := by omega
    have h512 : 512 * C_fail ≤ n := le_trans (le_max_right 2 _) hn_gt.le
    have hk_pos : 0 < k := by omega
    have hnat : 4 * C_fail * n ≤ k ^ 7 := by
      have hn7 : n ^ 7 ≤ 128 * k ^ 7 := by
        calc n ^ 7 ≤ (2 * k) ^ 7 := Nat.pow_le_pow_left hk 7
          _ = 128 * k ^ 7 := by ring
      have hn6 : n ≤ n ^ 6 := Nat.le_self_pow (by norm_num) n
      have hmul : (4 * C_fail * n) * 128 ≤ k ^ 7 * 128 := by
        calc (4 * C_fail * n) * 128 = (512 * C_fail) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n h512
          _ ≤ n ^ 6 * n := Nat.mul_le_mul_right n hn6
          _ = n ^ 7 := by ring
          _ ≤ 128 * k ^ 7 := hn7
          _ = k ^ 7 * 128 := by ring
      exact Nat.le_of_mul_le_mul_right hmul (by norm_num)
    have h4p_le_inv : 4 * p ≤ (n : ENNReal)⁻¹ := by
      have hk7_ne0 : (k : ENNReal) ^ 7 ≠ 0 := pow_ne_zero 7 (Nat.cast_ne_zero.mpr (by omega))
      have hk7_netop : (k : ENNReal) ^ 7 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
      have hn_ne0 : (n : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hn_netop : (n : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top n
      calc 4 * p ≤ 4 * ((C_fail : ENNReal) / (k : ENNReal) ^ 7) := mul_le_mul_right hp7 4
        _ = (4 * (C_fail : ENNReal)) / (k : ENNReal) ^ 7 := by rw [mul_div_assoc]
        _ ≤ (n : ENNReal)⁻¹ := by
            rw [ENNReal.div_le_iff_le_mul (Or.inl hk7_ne0) (Or.inl hk7_netop),
              mul_comm (n : ENNReal)⁻¹, ← div_eq_mul_inv,
              ENNReal.le_div_iff_mul_le (Or.inl hn_ne0) (Or.inl hn_netop)]
            exact_mod_cast hnat
    have hinv_le1 : (n : ENNReal)⁻¹ ≤ 1 := by
      rw [ENNReal.inv_le_one]; exact_mod_cast hn
    calc coins {ω | A.successes R s ω < P}
        ≤ (4 * p) ^ F := hbase
      _ ≤ ((n : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p_le_inv F
      _ ≤ ((n : ENNReal)⁻¹) ^ d := ennreal_pow_le_pow_of_le_one hinv_le1 hF_ge_d

/-- Non-vacuity witness: `AdaptiveAttempts` can be inhabited (e.g. a trivial always-succeeding
attempt that reads `0` bits). -/
example : Nonempty (AdaptiveAttempts Unit) :=
  ⟨{ step := fun _ _ => (0, true, ())
     prefix_det := fun _ _ _ _ _ h _ => h }⟩

end Vizing.Dict
