module

public import Vizing.DictWrap.DyadicBuckets
public import Vizing.Prob.OFinal

/-!
# Multi-session `hDict` bounds for Theorem 1.1 and Corollary C.1 (`MultiSession.lean`)

Combines the dyadic-bucket multi-session machine (`Vizing/DictWrap/DyadicBuckets.lean`) with
the restart-scheme tail lemmas (`Vizing/Dict/Restart.lean`) to prove the `hDict` bounds consumed by
`HashCond.combine_omeets*_entryFor` (`Vizing/Prob/OFinal.lean`):

* `rdict_multi_theorem_1_1` — for Theorem 1.1: allocates dyadic attempt budgets
  `B j = 2 * P_j + 2 * (d * (⌊log₂ (max n 2)⌋ + 1) + (J - j) + 2)`, achieving total dictionary
  work `O(T_A + K_cap + (d · log n + 1) · K_max)` (which is `O((d + 1) · (m log n + 1) + T_A)`
  when `K_cap = O(m log n)` and `K_max = O(m)`) and failure probability at most
  `((max n 2 : ENNReal)⁻¹ ^ d) / 2`.
* `rdict_multi_corollary_C_1` — for Corollary C.1 (when `n ≤ 2 * m`): splits buckets at
  threshold `2 ^ j ≤ m / (⌊log₂ (max n 2)⌋ + 1)`: small buckets get the `d · log n` additive term
  (whose total work cancels `log n` to `O(d · m)`), while large buckets exploit the `C_fail / k^7`
  single-attempt bound (`4 * C_fail * N ≤ (2^j)^7`) to get `4 * p_j ≤ 1 / N` with only `O(d)` extra
  attempts! Total dictionary work is `O(T_A + K_cap + (d + 1) · (m + K_max))` (which is
  `O((d + 1) · (m (log Δ + 1) + 1) + T_A)` when `K_cap = O(m (log Δ + 1))` and `K_max = O(m)`,
  with NO `log n` factor!) and failure probability at most `((max n 2 : ENNReal)⁻¹ ^ d) / 2`.
* `rdict_combine_omeetsP_theorem_1_1` and `rdict_combine_omeetsP_corollary_C_1` — direct
  compatibility corollaries plugging into `HashCond.combine_omeetsP_entryFor`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9 MeasureTheory

namespace Vizing.DictWrap

/-! ### 1. Initial memory and encoded-session length helpers -/

/-- Total dictionary operations across `sessions` is at most the length of the encoded call log. -/
theorem totalOps_le_encodeSessions_length (dp : RDictProcs) (sessions : List RDictSession) :
    totalOps sessions ≤ (encodeSessions dp sessions).length := by
  induction sessions with
  | nil => simp [totalOps, encodeSessions]
  | cons s rest ih =>
    simp only [totalOps, encodeSessions, List.foldl_cons, List.flatMap_cons, List.length_append]
    have hfold : ∀ (l : List RDictSession) (a : ℕ),
        l.foldl (fun acc x => acc + x.ops.length) a =
          a + l.foldl (fun acc x => acc + x.ops.length) 0 := by
      intro l
      induction l with
      | nil => intro a; simp
      | cons x xs ihx =>
        intro a
        simp only [List.foldl_cons, zero_add]
        rw [ihx (a + x.ops.length), ihx x.ops.length]
        omega
    rw [hfold rest (0 + s.ops.length)]
    have hs_len : s.ops.length ≤ (s.encodeOps dp).length := by
      simp only [RDictSession.encodeOps, List.length_append, List.length_cons, List.length_map]
      omega
    unfold totalOps encodeSessions at ih
    omega

/-- Every word in `initMem input` is `< 2 ^ w` whenever every input word is `< 2 ^ w`. -/
theorem initMem_lt_two_pow {w : ℕ} {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w) :
    ∀ a, initMem input a < 2 ^ w := by
  intro a
  unfold initMem
  by_cases ha : a < input.length
  · rw [List.getD_eq_getElem _ _ ha]
    exact hwords _ (List.getElem_mem ha)
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt ha)]
    exact Nat.two_pow_pos w

/-- Every private region of a valid session is initially zero in `initMem input` whenever
`isPriv a = false` for all input addresses `a < input.length`. -/
theorem rdictZeroIn_initMem {w : ℕ} {isPriv : ℕ → Bool} {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {s : RDictSession} (hV : s.Valid w isPriv) :
    RDictZeroIn w s.D s.k isPriv (initMem input) := by
  refine ⟨hV.hBound, hV.hPriv, ?_, initMem_lt_two_pow hwords⟩
  intro a ha1 ha2
  have hpriv_a : isPriv a = true := hV.hPriv a ha1 ha2
  have hge : input.length ≤ a := by
    by_contra hlt
    have hfalse := hpriv_in a (Nat.lt_of_not_ge hlt)
    rw [hpriv_a] at hfalse; cases hfalse
  exact List.getD_eq_default _ _ hge

/-! ### 2. Dyadic budgets and closed-form cost bounds -/

/-- Dyadic attempt budget for Theorem 1.1:
`B j = 2 * P_j + 2 * (d * (⌊log₂ N⌋ + 1) + (J - j) + 2)`. -/
def budgetThm11 (J N d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  2 * P j + 2 * (d * (Nat.log 2 N + 1) + (J - j) + 2)

/-- Threshold `N₀ = max 32 (512 * C_fail)` for the small/large `N` split in Corollary C.1. -/
def corC1Thresh (C_fail : ℕ) : ℕ :=
  max 32 (512 * C_fail)

/-- Dyadic attempt budget for Corollary C.1:
* When `N ≤ N₀`: same as `budgetThm11` with constant `⌊log₂ N₀⌋ + 1`.
* When `N > N₀` and `2 ^ j ≤ m / (⌊log₂ N⌋ + 1)` (small buckets): `2 * P_j + 2 * (d * L + (J - j) + 2)`.
* When `N > N₀` and `m / (⌊log₂ N⌋ + 1) < 2 ^ j` (large buckets): `2 * P_j + 2 * (d + (J - j) + 2)`. -/
def budgetCorC1 (C_fail J N m d : ℕ) (P : ℕ → ℕ) (j : ℕ) : ℕ :=
  if N ≤ corC1Thresh C_fail then
    2 * P j + 2 * (d * (Nat.log 2 (corC1Thresh C_fail) + 1) + (J - j) + 2)
  else if 2 ^ j ≤ m / (Nat.log 2 N + 1) then
    2 * P j + 2 * (d * (Nat.log 2 N + 1) + (J - j) + 2)
  else
    2 * P j + 2 * (d + (J - j) + 2)

/-- Closed-form step bound `T_H` for Theorem 1.1 (with per-attempt cost constant `K_att =
`rdictAttemptCostK R.B`): `0` when `K_max = 0` (the empty-log `m = 0` case), and otherwise
`K_att * (8 * (T_A + 2) + 4 * K_cap + (8 * d * (⌊log₂ (max n 2)⌋ + 1) + 24) * K_max)`. -/
def rdictTimeThm11 (K_att n d T_A K_cap K_max : ℕ) : ℕ :=
  if K_max = 0 then 0
  else K_att *
    (8 * (T_A + 2) + 4 * K_cap + (8 * d * (Nat.log 2 (max n 2) + 1) + 24) * K_max)

/-- Closed-form step bound `T_H` for Corollary C.1 (NO `log n` factor!, with `K_att =
`rdictAttemptCostK R.B`): `0` when `K_max = 0` (the empty-log `m = 0` case), and otherwise
`K_att * (8 * (T_A + 2) + 4 * K_cap + 8 * d * m + (8 * d * L₀ + 24) * K_max)`. -/
def rdictTimeCorC1 (K_att C_fail m d T_A K_cap K_max : ℕ) : ℕ :=
  if K_max = 0 then 0
  else K_att *
    (8 * (T_A + 2) + 4 * K_cap + 8 * d * m +
      (8 * d * (Nat.log 2 (corC1Thresh C_fail) + 1) + 24) * K_max)

/-- Cost sum bound for `budgetThm11`:
`∑_{j=0}^J budgetThm11 J N d (bucketPhases sessions) j * 2^(j+1) ≤
  8 * totalOps + 4 * totalCap + (8 * d * (⌊log₂ N⌋ + 1) + 24) * 2^J`. -/
theorem cost_thm11_le {w C_fail J : ℕ} {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (N d : ℕ) :
    ∑ j ∈ Finset.range (J + 1), budgetThm11 J N d (bucketPhases sessions) j * 2 ^ (j + 1) ≤
      8 * totalOps sessions + 4 * totalCap sessions +
        (8 * d * (Nat.log 2 N + 1) + 24) * 2 ^ J := by
  set L := Nat.log 2 N + 1
  have hsplit :
      ∑ j ∈ Finset.range (J + 1), budgetThm11 J N d (bucketPhases sessions) j * 2 ^ (j + 1) =
        2 * (∑ j ∈ Finset.range (J + 1), bucketPhases sessions j * 2 ^ (j + 1)) +
        (4 * d * L) * (∑ j ∈ Finset.range (J + 1), 2 ^ j) +
        4 * (∑ j ∈ Finset.range (J + 1), (J - j + 2) * 2 ^ j) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold budgetThm11
    have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    rw [hpow]
    ring
  rw [hsplit]
  have h1 := sum_bucketPhases_mul_le hSV
  have h2 : ∑ j ∈ Finset.range (J + 1), 2 ^ j ≤ 2 * 2 ^ J := by
    have := sum_two_pow_lt J; rw [pow_succ] at this; omega
  have h3 := sum_weighted_two_pow_le J
  have hm2 : (4 * d * L) * (∑ j ∈ Finset.range (J + 1), 2 ^ j) ≤
      (4 * d * L) * (2 * 2 ^ J) := Nat.mul_le_mul_left _ h2
  have hlin : (4 * d * L) * (2 * 2 ^ J) + 4 * (6 * 2 ^ J) = (8 * d * L + 24) * 2 ^ J := by
    ring
  omega

/-- Cost sum bound for `budgetCorC1`:
`∑_{j=0}^J budgetCorC1 C_fail J N m d (bucketPhases sessions) j * 2^(j+1) ≤
  8 * totalOps + 4 * totalCap + 8 * d * m + (8 * d * (⌊log₂ (corC1Thresh C_fail)⌋ + 1) + 24) * 2^J`. -/
theorem cost_corC1_le {w C_fail J : ℕ} {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (N m d : ℕ) :
    ∑ j ∈ Finset.range (J + 1), budgetCorC1 C_fail J N m d (bucketPhases sessions) j * 2 ^ (j + 1) ≤
      8 * totalOps sessions + 4 * totalCap sessions + 8 * d * m +
        (8 * d * (Nat.log 2 (corC1Thresh C_fail) + 1) + 24) * 2 ^ J := by
  by_cases hsmallN : N ≤ corC1Thresh C_fail
  · have hsum_eq :
        ∑ j ∈ Finset.range (J + 1),
            budgetCorC1 C_fail J N m d (bucketPhases sessions) j * 2 ^ (j + 1) =
          ∑ j ∈ Finset.range (J + 1),
            budgetThm11 J (corC1Thresh C_fail) d (bucketPhases sessions) j * 2 ^ (j + 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [budgetCorC1, budgetThm11, hsmallN]
    rw [hsum_eq]
    have h := cost_thm11_le hSV (corC1Thresh C_fail) d
    omega
  · set L := Nat.log 2 N + 1
    set L₀ := Nat.log 2 (corC1Thresh C_fail) + 1
    have hpoint : ∀ j ∈ Finset.range (J + 1),
        budgetCorC1 C_fail J N m d (bucketPhases sessions) j * 2 ^ (j + 1) ≤
          2 * (bucketPhases sessions j * 2 ^ (j + 1)) +
          (4 * d) * 2 ^ j +
          4 * ((J - j + 2) * 2 ^ j) +
          (2 * d * L) * (if 2 ^ j ≤ m / L then 2 ^ (j + 1) else 0) := by
      intro j _
      unfold budgetCorC1
      simp only [hsmallN, ↓reduceIte]
      have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      by_cases hsm : 2 ^ j ≤ m / (Nat.log 2 N + 1)
      · dsimp only [L]
        simp only [hsm, ↓reduceIte]
        rw [hpow]
        have hstep :
            (2 * bucketPhases sessions j + 2 * (d * (Nat.log 2 N + 1) + (J - j) + 2)) * (2 * 2 ^ j) +
              4 * d * 2 ^ j =
              2 * (bucketPhases sessions j * (2 * 2 ^ j)) +
              (4 * d) * 2 ^ j +
              4 * ((J - j + 2) * 2 ^ j) +
              (2 * d * (Nat.log 2 N + 1)) * (2 * 2 ^ j) := by ring
        omega
      · dsimp only [L]
        simp only [hsm, ↓reduceIte, mul_zero, add_zero]
        rw [hpow]
        have hstep :
            (2 * bucketPhases sessions j + 2 * (d + (J - j) + 2)) * (2 * 2 ^ j) =
              2 * (bucketPhases sessions j * (2 * 2 ^ j)) +
              (4 * d) * 2 ^ j +
              4 * ((J - j + 2) * 2 ^ j) := by ring
        omega
    have hsum_le := Finset.sum_le_sum hpoint
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    have h1 := sum_bucketPhases_mul_le hSV
    have h2 : ∑ j ∈ Finset.range (J + 1), 2 ^ j ≤ 2 * 2 ^ J := by
      have := sum_two_pow_lt J; rw [pow_succ] at this; omega
    have h3 := sum_weighted_two_pow_le J
    have h4 : ∑ j ∈ Finset.range (J + 1), (if 2 ^ j ≤ m / L then 2 ^ (j + 1) else 0) ≤
        4 * (m / L) := by
      rw [← Finset.sum_filter]
      exact sum_small_buckets_two_pow_le J (m / L)
    have hm2 : (4 * d) * (∑ j ∈ Finset.range (J + 1), 2 ^ j) ≤
        (4 * d) * (2 * 2 ^ J) := Nat.mul_le_mul_left _ h2
    have hm4 : (2 * d * L) *
        (∑ j ∈ Finset.range (J + 1), (if 2 ^ j ≤ m / L then 2 ^ (j + 1) else 0)) ≤
        8 * d * m := by
      calc (2 * d * L) * (∑ j ∈ Finset.range (J + 1), (if 2 ^ j ≤ m / L then 2 ^ (j + 1) else 0))
          ≤ (2 * d * L) * (4 * (m / L)) := Nat.mul_le_mul_left _ h4
        _ = 8 * d * (L * (m / L)) := by ring
        _ ≤ 8 * d * m := Nat.mul_le_mul_left _ (Nat.mul_div_le m L)
    have hL0_ge1 : 1 ≤ L₀ := by omega
    have h8d_le : (8 * d + 24) * 2 ^ J ≤ (8 * d * L₀ + 24) * 2 ^ J := by
      refine Nat.mul_le_mul_right _ ?_
      have : 8 * d * 1 ≤ 8 * d * L₀ := Nat.mul_le_mul_left _ hL0_ge1
      omega
    have hlin : (4 * d) * (2 * 2 ^ J) + 4 * (6 * 2 ^ J) = (8 * d + 24) * 2 ^ J := by ring
    omega

/-! ### 3. Per-bucket failure probability bounds -/

private theorem four_mul_inv_eight : (4 : ENNReal) * (8 : ENNReal)⁻¹ = (2 : ENNReal)⁻¹ := by
  rw [show (8 : ENNReal) = 4 * 2 by norm_num,
    ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

private theorem inv_two_le_one : (2 : ENNReal)⁻¹ ≤ 1 := by
  rw [ENNReal.inv_le_one]; norm_num

private theorem nat_cast_max_two (n : ℕ) :
    ((max n 2 : ℕ) : ENNReal) = max (n : ENNReal) 2 := by
  cases le_total n 2 with
  | inl h =>
    have h' : (n : ENNReal) ≤ 2 := by exact_mod_cast h
    simp [Nat.max_eq_right h, max_eq_right h']
  | inr h =>
    have h' : (2 : ENNReal) ≤ n := by exact_mod_cast h
    simp [Nat.max_eq_left h, max_eq_left h']

/-- Per-bucket failure probability bound for `budgetThm11`:
each bucket `j ≤ J` fails with probability at most `(max n 2)⁻¹^d * (1/2)^(J - j + 2)`. -/
theorem bucket_prob_thm11 {w J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w H56.C_fail J isPriv sessions)
    {n d j : ℕ} (_hj : j ≤ J) (st₀ : ValidMultiState w isPriv sessions) :
    let B := budgetThm11 J (max n 2) d (bucketPhases sessions)
    coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} ≤
      (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
  intro B
  set N := max n 2
  set L := Nat.log 2 N + 1
  set P := bucketPhases sessions j
  set p_j : ENNReal := min ((8 : ENNReal)⁻¹) ((H56.C_fail : ENNReal) / (2 ^ j : ENNReal) ^ 7)
  set F := B j - P + 1
  have hPR : P ≤ B j := by unfold B budgetThm11; omega
  have hRF : B j ≤ 2 * F := by unfold F B budgetThm11; omega
  have hF_ge : d * L + (J - j + 2) ≤ F := by
    unfold F B budgetThm11; dsimp only [P, L, N]; omega
  have hstep_prob := bucketMachine_fail_prob R H56 hSV B j
  have h4p : 4 * p_j ≤ (2 : ENNReal)⁻¹ := by
    calc 4 * p_j ≤ 4 * (8 : ENNReal)⁻¹ := mul_le_mul_right (min_le_left _ _) 4
      _ = (2 : ENNReal)⁻¹ := four_mul_inv_eight
  have hN_pos : 1 ≤ N := by omega
  have hN_cast : (N : ENNReal) = (max n 2 : ENNReal) := nat_cast_max_two n
  calc coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < P}
      ≤ (Nat.choose (B j) F : ENNReal) * p_j ^ F :=
        restart_phases_prob (bucketMachine R hSV B j) hstep_prob hPR st₀
    _ ≤ (4 * p_j) ^ F := restart_choose_mul_pow_le hRF p_j
    _ ≤ ((2 : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p F
    _ ≤ ((2 : ENNReal)⁻¹) ^ (d * L + (J - j + 2)) := ennreal_pow_anti inv_two_le_one hF_ge
    _ = (((2 : ENNReal)⁻¹) ^ L) ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
        rw [pow_add, mul_comm d L, pow_mul]
    _ ≤ (N : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) :=
        mul_le_mul_left (pow_le_pow_left' (inv_two_pow_log_le_inv hN_pos) d) _
    _ = (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by rw [hN_cast]

/-- Key Corollary C.1 arithmetic inequality for large buckets:
when `max 32 (512 * C_fail) < N`, `N ≤ 2 * m`, and `m / (⌊log₂ N⌋ + 1) < 2 ^ j`, we have
`4 * C_fail * N ≤ (2 ^ j) ^ 7`. -/
theorem corC1_large_bucket_arith {C_fail N m j : ℕ}
    (hN_gt : corC1Thresh C_fail < N)
    (hNm : N ≤ 2 * m)
    (hbig : m / (Nat.log 2 N + 1) < 2 ^ j) :
    4 * C_fail * N ≤ (2 ^ j) ^ 7 := by
  set L := Nat.log 2 N + 1
  have hN_gt32 : 32 < N := lt_of_le_of_lt (le_max_left 32 _) hN_gt
  have h512 : 512 * C_fail ≤ N := le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN_gt)
  have hlog_ge5 : 5 ≤ Nat.log 2 N := by
    have h32 : 2 ^ 5 ≤ N := by omega
    calc 5 = Nat.log 2 (2 ^ 5) := (Nat.log_pow (by norm_num) 5).symm
      _ ≤ Nat.log 2 N := Nat.log_mono_right h32
  have hL_ge6 : 6 ≤ L := by omega
  have hL7 : L ^ 7 ≤ N ^ 5 := by
    have h1 := pow7_le_two_pow_five_pred L hL_ge6
    have h2 : 2 ^ (Nat.log 2 N) ≤ N := Nat.pow_log_le_self 2 (by omega)
    have h3 : (2 ^ (Nat.log 2 N)) ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left h2 5
    have h4 : 2 ^ (5 * (L - 1)) = (2 ^ (Nat.log 2 N)) ^ 5 := by
      have : L - 1 = Nat.log 2 N := by omega
      rw [this, mul_comm, pow_mul]
    omega
  have hm_lt : m < L * 2 ^ j := by
    have hL_pos : 0 < L := by omega
    have hdiv := Nat.div_add_mod m L
    have hmod := Nat.mod_lt m hL_pos
    have hle1 : m / L + 1 ≤ 2 ^ j := by omega
    have hmul : L * (m / L + 1) ≤ L * 2 ^ j := Nat.mul_le_mul_left L hle1
    nlinarith
  have hN_le : N ≤ 2 * L * 2 ^ j := by nlinarith
  have hN7 : N ^ 7 ≤ (128 * N ^ 5) * (2 ^ j) ^ 7 := by
    calc N ^ 7
        ≤ (2 * L * 2 ^ j) ^ 7 := Nat.pow_le_pow_left hN_le 7
      _ = 128 * L ^ 7 * (2 ^ j) ^ 7 := by ring
      _ ≤ 128 * N ^ 5 * (2 ^ j) ^ 7 := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 128 hL7)
  have hLHS : (128 * N ^ 5) * (4 * C_fail * N) ≤ N ^ 7 := by
    calc (128 * N ^ 5) * (4 * C_fail * N)
        = (512 * C_fail) * N ^ 6 := by ring
      _ ≤ N * N ^ 6 := Nat.mul_le_mul_right _ h512
      _ = N ^ 7 := by ring
  have hpos : 0 < 128 * N ^ 5 := Nat.mul_pos (by norm_num) (Nat.pow_pos (by omega))
  exact Nat.le_of_mul_le_mul_left (hLHS.trans hN7) hpos

/-- Per-bucket failure probability bound for `budgetCorC1` under `n ≤ 2 * m`:
each bucket `j ≤ J` fails with probability at most `(max n 2)⁻¹^d * (1/2)^(J - j + 2)`. -/
theorem bucket_prob_corC1 {w J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w H56.C_fail J isPriv sessions)
    {n m d j : ℕ} (hnm : n ≤ 2 * m) (_hj : j ≤ J) (st₀ : ValidMultiState w isPriv sessions) :
    let B := budgetCorC1 H56.C_fail J (max n 2) m d (bucketPhases sessions)
    coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} ≤
      (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
  intro B
  set N := max n 2
  set L := Nat.log 2 N + 1
  set N₀ := corC1Thresh H56.C_fail
  set L₀ := Nat.log 2 N₀ + 1
  set P := bucketPhases sessions j
  set p_j : ENNReal := min ((8 : ENNReal)⁻¹) ((H56.C_fail : ENNReal) / (2 ^ j : ENNReal) ^ 7)
  set F := B j - P + 1
  have hstep_prob := bucketMachine_fail_prob R H56 hSV B j
  have h4p_half : 4 * p_j ≤ (2 : ENNReal)⁻¹ := by
    calc 4 * p_j ≤ 4 * (8 : ENNReal)⁻¹ := mul_le_mul_right (min_le_left _ _) 4
      _ = (2 : ENNReal)⁻¹ := four_mul_inv_eight
  have hN_cast : (N : ENNReal) = (max n 2 : ENNReal) := nat_cast_max_two n
  have hPR : P ≤ B j := by
    unfold B budgetCorC1; split_ifs <;> omega
  have hRF : B j ≤ 2 * F := by
    unfold F B budgetCorC1; split_ifs <;> omega
  have hbase : coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < P} ≤ (4 * p_j) ^ F :=
    (restart_phases_prob (bucketMachine R hSV B j) hstep_prob hPR st₀).trans
      (restart_choose_mul_pow_le hRF p_j)
  by_cases hsmallN : max n 2 ≤ corC1Thresh H56.C_fail
  · -- Small `N ≤ N₀`: `F ≥ d * L₀ + (J - j + 2)`, and `(1/2)^L₀ ≤ N₀⁻¹ ≤ N⁻¹`.
    have hF_ge : d * L₀ + (J - j + 2) ≤ F := by
      unfold F B budgetCorC1; simp only [hsmallN, ↓reduceIte]; dsimp only [P, L₀, N₀]; omega
    have hN0_pos : 1 ≤ N₀ := by
      have : 32 ≤ N₀ := le_max_left 32 _; omega
    have hN0_inv : (N₀ : ENNReal)⁻¹ ≤ (N : ENNReal)⁻¹ :=
      ENNReal.inv_le_inv.mpr (by exact_mod_cast hsmallN)
    calc coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < P}
        ≤ (4 * p_j) ^ F := hbase
      _ ≤ ((2 : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p_half F
      _ ≤ ((2 : ENNReal)⁻¹) ^ (d * L₀ + (J - j + 2)) := ennreal_pow_anti inv_two_le_one hF_ge
      _ = (((2 : ENNReal)⁻¹) ^ L₀) ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
          rw [pow_add, mul_comm d L₀, pow_mul]
      _ ≤ (N₀ : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) :=
          mul_le_mul_left (pow_le_pow_left' (inv_two_pow_log_le_inv hN0_pos) d) _
      _ ≤ (N : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) :=
          mul_le_mul_left (pow_le_pow_left' hN0_inv d) _
      _ = (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by rw [hN_cast]
  · by_cases hsmB : 2 ^ j ≤ m / (Nat.log 2 (max n 2) + 1)
    · -- Small bucket `2 ^ j ≤ m / L`: `F ≥ d * L + (J - j + 2)`, `(1/2)^L ≤ N⁻¹`.
      have hF_ge : d * L + (J - j + 2) ≤ F := by
        unfold F B budgetCorC1; simp only [hsmallN, hsmB, ↓reduceIte]; dsimp only [P, L, N]; omega
      have hN_pos : 1 ≤ N := by omega
      calc coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < P}
          ≤ (4 * p_j) ^ F := hbase
        _ ≤ ((2 : ENNReal)⁻¹) ^ F := pow_le_pow_left' h4p_half F
        _ ≤ ((2 : ENNReal)⁻¹) ^ (d * L + (J - j + 2)) := ennreal_pow_anti inv_two_le_one hF_ge
        _ = (((2 : ENNReal)⁻¹) ^ L) ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
            rw [pow_add, mul_comm d L, pow_mul]
        _ ≤ (N : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) :=
            mul_le_mul_left (pow_le_pow_left' (inv_two_pow_log_le_inv hN_pos) d) _
        _ = (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by rw [hN_cast]
    · -- Large bucket `m / L < 2 ^ j` and `N > N₀`: `4 * p_j ≤ N⁻¹` AND `4 * p_j ≤ 2⁻¹`!
      have hF_ge : d + (J - j + 2) ≤ F := by
        unfold F B budgetCorC1; simp only [hsmallN, hsmB, ↓reduceIte]; dsimp only [P]; omega
      have hN_gt : N₀ < N := Nat.lt_of_not_ge hsmallN
      have hN_gt32 : 32 < N := lt_of_le_of_lt (le_max_left 32 _) hN_gt
      have hNm : N ≤ 2 * m := by
        have hN_eq : N = n := by omega
        omega
      have h4CN : 4 * H56.C_fail * N ≤ (2 ^ j) ^ 7 :=
        corC1_large_bucket_arith hN_gt hNm (Nat.lt_of_not_ge hsmB)
      have h4p_N : 4 * p_j ≤ (N : ENNReal)⁻¹ := by
        have h1 : 4 * p_j ≤ 4 * ((H56.C_fail : ENNReal) / (2 ^ j : ENNReal) ^ 7) :=
          mul_le_mul_right (min_le_right _ _) 4
        have hden_ne0 : ((2 ^ j : ENNReal) ^ 7) ≠ 0 :=
          pow_ne_zero 7 (pow_ne_zero j (by norm_num))
        have hden_top : ((2 ^ j : ENNReal) ^ 7) ≠ ⊤ :=
          ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num))
        have hN_ne0 : (N : ENNReal) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hN_top : (N : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top N
        have h2 : 4 * ((H56.C_fail : ENNReal) / (2 ^ j : ENNReal) ^ 7) ≤ (N : ENNReal)⁻¹ := by
          rw [← mul_div_assoc 4, ENNReal.div_le_iff hden_ne0 hden_top]
          have hcast : ((4 * H56.C_fail : ℕ) : ENNReal) * (N : ENNReal) ≤
              ((2 ^ j : ENNReal) ^ 7) := by
            have hcast' : ((4 * H56.C_fail * N : ℕ) : ENNReal) ≤ (((2 ^ j) ^ 7 : ℕ) : ENNReal) := by
              exact_mod_cast h4CN
            simpa [Nat.cast_mul, Nat.cast_pow] using hcast'
          calc 4 * (H56.C_fail : ENNReal)
              = (N : ENNReal)⁻¹ * (((4 * H56.C_fail : ℕ) : ENNReal) * (N : ENNReal)) := by
                push_cast
                rw [mul_comm _ (N : ENNReal), ← mul_assoc, ← mul_assoc,
                  ENNReal.inv_mul_cancel hN_ne0 hN_top, one_mul]
            _ ≤ (N : ENNReal)⁻¹ * ((2 ^ j : ENNReal) ^ 7) :=
                mul_le_mul_right hcast _
        exact h1.trans h2
      have h4p_le1 : 4 * p_j ≤ 1 := h4p_half.trans inv_two_le_one
      calc coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < P}
          ≤ (4 * p_j) ^ F := hbase
        _ ≤ (4 * p_j) ^ (d + (J - j + 2)) := ennreal_pow_anti h4p_le1 hF_ge
        _ = (4 * p_j) ^ d * (4 * p_j) ^ (J - j + 2) := pow_add _ _ _
        _ ≤ (N : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) :=
            mul_le_mul' (pow_le_pow_left' h4p_N d) (pow_le_pow_left' h4p_half _)
        _ = (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by rw [hN_cast]

/-- Summing `(max n 2)⁻¹^d * (1/2)^(J - j + 2)` over `j ∈ range (J + 1)` gives at most
`((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
private theorem sum_bucket_tail_le_half (n d J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) ≤
      ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rw [← Finset.mul_sum, div_eq_mul_inv]
  exact mul_le_mul_right (sum_inv_two_pow_le_half J) _

/-! ### 4. Valid session-log predicate and main `hDict` theorems -/

/-- Valid dictionary operation trace for the restarting dictionary wrapper `rdict`:
either `ops = []` (the empty log, e.g. when `m = 0` and the dictionary is skipped, costing `0`
steps even with `K_cap = K_max = 0`), or `ops` is the encoded call sequence of a list of valid
sessions (`SessionsValid`) with total capacity `totalCap sessions ≤ K_cap` and maximum bucket
`2 ^ J ≤ K_max`. -/
def RDictValidOps (w C_fail : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool)
    (K_cap K_max : ℕ) (ops : List (ℕ × List ℕ)) : Prop :=
  ops = [] ∨
  ∃ (J : ℕ) (sessions : List RDictSession),
    ops = encodeSessions dp sessions ∧
    SessionsValid w C_fail J isPriv sessions ∧
    totalCap sessions ≤ K_cap ∧
    2 ^ J ≤ K_max

/-- **Empty-log bound (`m = 0`)**: executing the empty dictionary call log `ops = []` costs `0`
steps with failure probability `0`, for any abstract dictionary model `M` and any step budget `T`. -/
theorem rdict_empty_ops {σ : Type} {w : ℕ} {p : Program} {isPriv : ℕ → Bool}
    (M : DictModel σ) (ds₀ : σ) (input : List ℕ) (T : ℕ) :
    coins {ωH | ¬ ∃ memH' posH' cH,
      ExecDictSeq w p isPriv M ωH ds₀ [] (initMem input) 0 memH' posH' cH ∧ cH ≤ T} = 0 := by
  have hemp :
      {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv M ωH ds₀ [] (initMem input) 0 memH' posH' cH ∧ cH ≤ T} = ∅ := by
    ext ωH
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
    exact ⟨initMem input, 0, 0, ExecDictSeq.nil ds₀ (initMem input) 0, Nat.zero_le T⟩
  rw [hemp, measure_empty]

/-- **Multi-session `hDict` bound for Theorem 1.1 (`rdict_plain_multi_theorem_1_1`)**: in the
exact shape required by `HashCond.combine_omeets*_entryFor` (`Vizing/Prob/OFinal.lean`).

Given any valid trace `ops` (`RDictValidOps`) with `ops.length ≤ T_A + 2`, total capacity
`≤ K_cap`, and maximum bucket `2 ^ J ≤ K_max` (or `ops = []` with `K_max = 0`), the probability
over the dictionary tape `ωH` that `rdict` fails to execute `ops` within
`rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max` steps is at most
`((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_plain_multi_theorem_1_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.Dict.DictState)
    {n d T_A K_cap K_max : ℕ} :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops → ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops (rfl | ⟨J, sessions, rfl, hSV, hCap, hMax⟩) hlen
  · rw [rdict_empty_ops]; exact zero_le
  have hKmax_ne : K_max ≠ 0 := by
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega
  have hZ0 : ∀ i (hi : i < sessions.length),
      RDictZeroIn w sessions[i].D sessions[i].k isPriv (initMem input) :=
    fun i hi => rdictZeroIn_initMem hwords hpriv_in (hSV.hValid i hi)
  have hmem0 : ∀ a, initMem input a < 2 ^ w := initMem_lt_two_pow hwords
  set B := budgetThm11 J (max n 2) d (bucketPhases sessions)
  set st₀ := initMultiState R hSV hZ0 hmem0
  set B_tot := ∑ j ∈ Finset.range (J + 1), B j
  have hcost_le : rdictAttemptCostK R.B * (∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1)) ≤
      rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max := by
    unfold rdictTimeThm11
    simp only [hKmax_ne, ↓reduceIte]
    refine Nat.mul_le_mul_left _ ?_
    have h1 := cost_thm11_le hSV (max n 2) d
    have hops_le : totalOps sessions ≤ T_A + 2 :=
      (totalOps_le_encodeSessions_length dp sessions).trans hlen
    have hmul_max : (8 * d * (Nat.log 2 (max n 2) + 1) + 24) * 2 ^ J ≤
        (8 * d * (Nat.log 2 (max n 2) + 1) + 24) * K_max := Nat.mul_le_mul_left _ hMax
    dsimp only [B]
    omega
  have hsub :
      {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (encodeSessions dp sessions)
          (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max} ⊆
      {ωH | (multiBudgeted R hSV B B_tot st₀ ωH).2.1.cur ≠ sessions.length} := by
    intro ωH hnot hdone
    obtain ⟨memH', posH', cH, hex, hcH⟩ :=
      multiBudgeted_to_execDictSeq R hSV B hZ0 hmem0 ds₀ ωH hdone
    exact hnot ⟨memH', posH', cH, hex, hcH.trans hcost_le⟩
  calc coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (encodeSessions dp sessions)
            (initMem input) 0 memH' posH' cH ∧
            cH ≤ rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max}
      ≤ coins {ωH | (multiBudgeted R hSV B B_tot st₀ ωH).2.1.cur ≠ sessions.length} :=
        measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} :=
        multiBudgeted_fail_prob_le R hSV B hZ0 hmem0
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact bucket_prob_thm11 R H56 hSV (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) st₀
    _ ≤ ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := sum_bucket_tail_le_half n d J

/-- **Multi-session `hDict` bound for Corollary C.1 (`rdict_plain_multi_corollary_C_1`)**:
(`n ≤ 2 * m`, with no `log n` factor in the time bound) in the exact shape required by
`HashCond.combine_omeets*_entryFor` (`Vizing/Prob/OFinal.lean`).

Given any valid trace `ops` (`RDictValidOps`) with `ops.length ≤ T_A + 2`, total capacity
`≤ K_cap`, and maximum bucket `2 ^ J ≤ K_max` (or `ops = []` with `K_max = 0`), the probability
over the dictionary tape `ωH` that `rdict` fails to execute `ops` within
`rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max` steps is at most
`((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_plain_multi_corollary_C_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.Dict.DictState)
    {n m d T_A K_cap K_max : ℕ} (hnm : n ≤ 2 * m) :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops → ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops (rfl | ⟨J, sessions, rfl, hSV, hCap, hMax⟩) hlen
  · rw [rdict_empty_ops]; exact zero_le
  have hKmax_ne : K_max ≠ 0 := by
    have : 1 ≤ 2 ^ J := Nat.one_le_two_pow; omega
  have hZ0 : ∀ i (hi : i < sessions.length),
      RDictZeroIn w sessions[i].D sessions[i].k isPriv (initMem input) :=
    fun i hi => rdictZeroIn_initMem hwords hpriv_in (hSV.hValid i hi)
  have hmem0 : ∀ a, initMem input a < 2 ^ w := initMem_lt_two_pow hwords
  set B := budgetCorC1 H56.C_fail J (max n 2) m d (bucketPhases sessions)
  set st₀ := initMultiState R hSV hZ0 hmem0
  set B_tot := ∑ j ∈ Finset.range (J + 1), B j
  have hcost_le : rdictAttemptCostK R.B * (∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1)) ≤
      rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max := by
    unfold rdictTimeCorC1
    simp only [hKmax_ne, ↓reduceIte]
    refine Nat.mul_le_mul_left _ ?_
    have h1 := cost_corC1_le hSV (max n 2) m d
    have hops_le : totalOps sessions ≤ T_A + 2 :=
      (totalOps_le_encodeSessions_length dp sessions).trans hlen
    have hmul_max : (8 * d * (Nat.log 2 (corC1Thresh H56.C_fail) + 1) + 24) * 2 ^ J ≤
        (8 * d * (Nat.log 2 (corC1Thresh H56.C_fail) + 1) + 24) * K_max :=
      Nat.mul_le_mul_left _ hMax
    dsimp only [B]
    omega
  have hsub :
      {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (encodeSessions dp sessions)
          (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max} ⊆
      {ωH | (multiBudgeted R hSV B B_tot st₀ ωH).2.1.cur ≠ sessions.length} := by
    intro ωH hnot hdone
    obtain ⟨memH', posH', cH, hex, hcH⟩ :=
      multiBudgeted_to_execDictSeq R hSV B hZ0 hmem0 ds₀ ωH hdone
    exact hnot ⟨memH', posH', cH, hex, hcH.trans hcost_le⟩
  calc coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₀ (encodeSessions dp sessions)
            (initMem input) 0 memH' posH' cH ∧
            cH ≤ rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max}
      ≤ coins {ωH | (multiBudgeted R hSV B B_tot st₀ ωH).2.1.cur ≠ sessions.length} :=
        measure_mono hsub
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} :=
        multiBudgeted_fail_prob_le R hSV B hZ0 hmem0
    _ ≤ ∑ j ∈ Finset.range (J + 1),
          (max n 2 : ENNReal)⁻¹ ^ d * ((2 : ENNReal)⁻¹) ^ (J - j + 2) := by
        refine Finset.sum_le_sum fun j hj => ?_
        exact bucket_prob_corC1 R H56 hSV hnm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) st₀
    _ ≤ ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := sum_bucket_tail_le_half n d J

/-! ### 5. Instantiation and non-vacuity witnesses -/

theorem rdictMod_get {p : Program} {idx : String → ℕ}
    (hp : rdictMod.Placed p idx) (i : ℕ) (hi : i < rdictMod.procs.length) :
    p.procs[idx rdictMod.procs[i].1]? = some (rdictMod.procs[i].2 idx) :=
  hp.get (List.getElem_mem hi)

/-- Pairwise distinctness of the five `rdict*` entry points in any program `p` that places
`rdictMod` (follows directly from syntactic distinctness of the five entry-point bodies). -/
theorem rdictProcsOfWith_distinct_of_placed {p : Program} {idx : String → ℕ} (kMin : ℕ)
    (hp : rdictMod.Placed p idx) : (rdictProcsOfWith idx kMin).Distinct := by
  have hInit : p.procs[idx "rdictInit"]? =
      some (rdictInit (idx "rdictInitSetup") (idx "rdictTryCreate")) :=
    rdictMod_get hp 0 (by decide)
  have hLookup : p.procs[idx "rdictLookup"]? =
      some (rdictLookup (idx "rdictEnsureFast") (idx "rdictLookupCore")) :=
    rdictMod_get hp 1 (by decide)
  have hInsert : p.procs[idx "rdictInsert"]? =
      some (rdictInsert (idx "rdictEnsureFast") (idx "rdictInsertCore")) :=
    rdictMod_get hp 2 (by decide)
  have hDelete : p.procs[idx "rdictDelete"]? =
      some (rdictDelete (idx "rdictEnsureFast") (idx "rdictDeleteCore")) :=
    rdictMod_get hp 3 (by decide)
  have hClear : p.procs[idx "rdictClear"]? = some rdictClear :=
    rdictMod_get hp 4 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    dsimp only [rdictProcsOfWith] at h
  · rw [h, hLookup] at hInit; simp [rdictInit, rdictLookup] at hInit
  · rw [h, hInsert] at hInit; simp [rdictInit, rdictInsert] at hInit
  · rw [h, hDelete] at hInit; simp [rdictInit, rdictDelete] at hInit
  · rw [h, hClear] at hInit; simp [rdictInit, rdictClear] at hInit
  · rw [h, hInsert] at hLookup; simp [rdictLookup, rdictInsert] at hLookup
  · rw [h, hDelete] at hLookup; simp [rdictLookup, rdictDelete] at hLookup
  · rw [h, hClear] at hLookup; simp [rdictLookup, rdictClear] at hLookup
  · rw [h, hDelete] at hInsert; simp [rdictInsert, rdictDelete] at hInsert
  · rw [h, hClear] at hInsert; simp [rdictInsert, rdictClear] at hInsert
  · rw [h, hClear] at hDelete; simp [rdictDelete, rdictClear] at hDelete

/-- Pairwise distinctness of the five `rdict*` entry points in any program `p` that places
`rdictMod`, at the canonical `rdictKMin` threshold. -/
theorem rdictProcsOf_distinct_of_placed {p : Program} {idx : String → ℕ}
    (hp : rdictMod.Placed p idx) : (rdictProcsOf idx).Distinct :=
  rdictProcsOfWith_distinct_of_placed rdictKMin hp

/-- Placing `rdictMod` inside any program `p` with a custom minimum capacity `kMin` together with a
verified backend `DictBackendPriv` yields `RDictPlaced w p (rdictProcsOfWith idx kMin)`. -/
def rdictPlaced_of_placed_with {w : ℕ} {p : Program} {idx : String → ℕ} (kMin : ℕ)
    (hp : rdictMod.Placed p idx)
    (B : DictBackendPriv w p (idx "dictCreate") (idx "dictClear")
      (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") (idx "dictEnum")) :
    RDictPlaced w p (rdictProcsOfWith idx kMin) where
  fEnsureFast := idx "rdictEnsureFast"
  fRebuild := idx "rdictRebuild"
  fInitSetup := idx "rdictInitSetup"
  fNeedRebuild := idx "rdictNeedRebuild"
  fEnumStep := idx "rdictEnumStep"
  fResetOp := idx "rdictResetOpCount"
  fLookupCore := idx "rdictLookupCore"
  fDeleteCore := idx "rdictDeleteCore"
  fInsertCore := idx "rdictInsertCore"
  fTryCreate := idx "rdictTryCreate"
  fTryRebuild := idx "rdictTryRebuild"
  fCreate := idx "dictCreate"
  fClear := idx "dictClear"
  fLookup := idx "dictLookup"
  fDelete := idx "dictDelete"
  fInsert := idx "dictInsert"
  fEnum := idx "dictEnum"
  hDistinct := rdictProcsOfWith_distinct_of_placed kMin hp
  hInit := rdictMod_get hp 0 (by decide)
  hLookup := rdictMod_get hp 1 (by decide)
  hInsert := rdictMod_get hp 2 (by decide)
  hDelete := rdictMod_get hp 3 (by decide)
  hClear := rdictMod_get hp 4 (by decide)
  hEnsureFast := rdictMod_get hp 5 (by decide)
  hRebuild := rdictMod_get hp 6 (by decide)
  hInitSetup := rdictMod_get hp 7 (by decide)
  hNeedRebuild := rdictMod_get hp 8 (by decide)
  hEnumStep := rdictMod_get hp 9 (by decide)
  hResetOp := rdictMod_get hp 10 (by decide)
  hLookupCore := rdictMod_get hp 11 (by decide)
  hDeleteCore := rdictMod_get hp 12 (by decide)
  hInsertCore := rdictMod_get hp 13 (by decide)
  hTryCreate := rdictMod_get hp 14 (by decide)
  hTryRebuild := rdictMod_get hp 15 (by decide)
  B := B

/-- Placing `rdictMod` inside any program `p` (via `rdictMod.Placed p idx`) together with a
verified backend `DictBackendPriv` yields `RDictPlaced w p (rdictProcsOf idx)` (with
`memSize = rdictMemSize` and `kMin = rdictKMin`). -/
def rdictPlaced_of_placed {w : ℕ} {p : Program} {idx : String → ℕ}
    (hp : rdictMod.Placed p idx)
    (B : DictBackendPriv w p (idx "dictCreate") (idx "dictClear")
      (idx "dictLookup") (idx "dictDelete") (idx "dictInsert") (idx "dictEnum")) :
    RDictPlaced w p (rdictProcsOf idx) :=
  rdictPlaced_of_placed_with rdictKMin hp B

/-- Placing `rdictMod` inside any linked program `link ms` whose names are duplicate-free,
with a custom minimum capacity `kMin`. -/
def rdictPlaced_of_link_with {w : ℕ} {ms : List (Module String)} (kMin : ℕ)
    (hnd : (linkNames ms).Nodup) (hmem : rdictMod ∈ ms)
    (B : DictBackendPriv w (link ms) (linkIndex ms "dictCreate") (linkIndex ms "dictClear")
      (linkIndex ms "dictLookup") (linkIndex ms "dictDelete") (linkIndex ms "dictInsert")
      (linkIndex ms "dictEnum")) :
    RDictPlaced w (link ms) (rdictProcsOfWith (linkIndex ms) kMin) :=
  rdictPlaced_of_placed_with kMin (link_placed hnd hmem) B

/-- Placing `rdictMod` inside any linked program `link ms` whose names are duplicate-free. -/
def rdictPlaced_of_link {w : ℕ} {ms : List (Module String)}
    (hnd : (linkNames ms).Nodup) (hmem : rdictMod ∈ ms)
    (B : DictBackendPriv w (link ms) (linkIndex ms "dictCreate") (linkIndex ms "dictClear")
      (linkIndex ms "dictLookup") (linkIndex ms "dictDelete") (linkIndex ms "dictInsert")
      (linkIndex ms "dictEnum")) :
    RDictPlaced w (link ms) (rdictProcsOf (linkIndex ms)) :=
  rdictPlaced_of_placed (link_placed hnd hmem) B

/-- Placing `rdictMod` inside `rdictProgram`. -/
def rdictPlaced_of_rdictProgram {w : ℕ}
    (B : DictBackendPriv w rdictProgram (rdictIdx "dictCreate") (rdictIdx "dictClear")
      (rdictIdx "dictLookup") (rdictIdx "dictDelete") (rdictIdx "dictInsert")
      (rdictIdx "dictEnum")) :
    RDictPlaced w rdictProgram (rdictProcsOf rdictIdx) :=
  rdictPlaced_of_link rdictModules_nodup (List.mem_cons_self ..) B

/-- Non-vacuity of `RDictValidOps`: the empty operation trace satisfies `RDictValidOps` for every
`K_cap` and `K_max` (including `K_cap = K_max = 0`). -/
theorem rdictValidOps_empty {w C_fail K_cap K_max : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool} :
    RDictValidOps w C_fail dp isPriv K_cap K_max [] :=
  Or.inl rfl

/-- Non-vacuity of `RDictValidOps` for a concrete non-empty session (insert, lookup, delete, clear)
in small mode (`k = 2 < K0`), showing that `SessionsValid` and `RDictValidOps` hold together with
`hpriv_in` on realistic parameters (`w ≥ 13`, `D + rdictMemSize 2 ≤ 2 ^ w`). -/
theorem rdictValidOps_singleton_example {w C_fail D : ℕ} {dp : RDictProcs}
    (h4096 : 4096 < 2 ^ w) (hbd : D + rdictMemSize 2 ≤ 2 ^ w) :
    let isPriv : ℕ → Bool := fun a => decide (D ≤ a ∧ a < D + rdictMemSize 2)
    let s : RDictSession :=
      { D := D, k := 2, bWord := w / 2,
        ops := [.insert 1 2 3, .lookup 1 2, .delete 1 2], hasClear := true }
    (∀ a < D, isPriv a = false) ∧
    RDictValidOps w C_fail dp isPriv 2 2 (encodeSessions dp [s]) := by
  intro isPriv s
  refine ⟨fun a ha => by simp [isPriv]; omega, Or.inr ⟨1, [s], rfl, ?_, by simp [totalCap, s], by norm_num⟩⟩
  have hmem2 : rdictMemSize 2 < 4096 := by
    unfold rdictMemSize dictMemSize RDICT_HDR_SIZE; norm_num
  have hparams : RDictParamsOk w 2 (w / 2) := rdictParamsOk_halfWord (by norm_num) h4096 (by omega)
  have hbw_lt : w / 2 < 2 ^ w := by
    have h1 : w / 2 < 2 ^ (w / 2) := Nat.lt_two_pow_self
    have h2 : 2 ^ (w / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) (Nat.div_le_self w 2)
    omega
  have hV : s.Valid w isPriv := by
    refine ⟨hparams, hbw_lt, hbd, fun a h1 h2 => by simpa [isPriv, s] using And.intro h1 h2, ?_⟩
    intro i hi
    have hi3 : i < 3 := hi
    interval_cases i
    · refine ⟨by omega, by omega, by omega, ?_⟩
      refine ⟨[(1, 2)], by simp, by simp [s], fun key hkey => ?_⟩
      simp only [dictEvalPrefix, List.take_zero, List.mem_singleton] at hkey ⊢
      by_cases h : key = (1, 2)
      · exact h
      · simp [Function.update_of_ne h, Vizing.Dict.DictState.empty] at hkey
    · refine ⟨by omega, by omega, ?_⟩
      intro v hv
      simp only [dictEvalPrefix, s, List.take_succ_cons, List.take_zero, dictOpReturnVal,
        Function.update_self] at hv
      injection hv with hv'; omega
    · exact ⟨by omega, by omega⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi; have hi0 : i = 0 := by simpa using hi
    subst hi0; exact hV
  · intro i hi; have hi0 : i = 0 := by simpa using hi
    subst hi0; left; unfold K0 s; norm_num
  · intro i hi; have hi0 : i = 0 := by simpa using hi
    subst hi0; dsimp [s]; decide
  · intro i j hi hj hij; simp at hi hj; omega

end Vizing.DictWrap
