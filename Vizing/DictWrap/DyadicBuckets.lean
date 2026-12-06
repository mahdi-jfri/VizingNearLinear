module

public import Vizing.DictWrap.SessionStitch
import Mathlib.Tactic

/-!
# Dyadic bucketing and multi-session restart bounds

Implements the dyadic-bucket multi-session restart analysis on top of
`Vizing/Dict/Restart.lean`, `Vizing/DictWrap/AttemptAnalysis.lean`, and
`Vizing/DictWrap/SessionStitch.lean`.

## Main definitions and results

* `SessionsValid`: sequential validity of a list of `RDictSession`s (per-session validity,
  `k < K0 ∨ 8 * C_fail ≤ k ^ 7`, bucket bound `Nat.log 2 s.k ≤ J`, and disjointness between any
  uncleared session and all subsequent sessions).
* `MultiState`, `MultiInv`, `multiSingleStep`, `multiBudgeted`: budgeted sequential execution of
  all sessions with per-bucket attempt budgets `R : ℕ → ℕ`.
* `bucketMachine`: per-bucket `AdaptiveAttempts` machine advancing non-`j` buckets via
  `advanceNonJ`, proved `PrefixDetermined` with conditional failure probability `≤ p_j` via
  `coins_fresh_bits_shift`.
* `multiBudgeted_fail_prob_le`: failure probability of `multiBudgeted` is at most
  `∑ j ∈ Finset.range (J + 1), coins {ω | (bucketMachine j).successes (R j) st₀ ω < P j}`.
* `multiBudgeted_to_execDictSeq`: whenever `multiBudgeted` finishes, stitches every session's
  `AttemptTrace` into a single `ExecDictSeq` with cost at most
  `rdictAttemptCostK R.B * ∑ j ∈ Finset.range (J + 1), R j * 2 ^ (j + 1)`.
* `budgetThm11` / `dyadic_theorem_1_1_bound` and `budgetCorC1` / `dyadic_corollary_C_1_bound`:
  concrete dyadic attempt budgets achieving failure probability `≤ ((max n 2 : ENNReal)⁻¹ ^ d) / 2`
  for every `J : ℕ` (multigraph-safe) with total cost `O(L_tot + K_tot + (d + 1) * (log n + 1) * 2^J)`
  and `O(L_tot + K_tot + (d + 1) * (m + 2^J))` respectively.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9 MeasureTheory
open scoped ENNReal

namespace Vizing.DictWrap

/-! ### 1. Elementary arithmetic and geometric-sum inequalities -/

/-- `L ^ 7 ≤ 2 ^ (5 * (L - 1))` for all `L ≥ 6`. -/
theorem pow7_le_two_pow_five_pred : ∀ L : ℕ, 6 ≤ L → L ^ 7 ≤ 2 ^ (5 * (L - 1)) := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hstep : (k + 1) ^ 7 ≤ 32 * k ^ 7 := by
      have h23 : 2 * (k + 1) ≤ 3 * k := by omega
      have hpow : (2 * (k + 1)) ^ 7 ≤ (3 * k) ^ 7 := Nat.pow_le_pow_left h23 7
      have hl : (2 * (k + 1)) ^ 7 = 128 * (k + 1) ^ 7 := by ring
      have hr : (3 * k) ^ 7 = 2187 * k ^ 7 := by ring
      have hmul : 128 * (k + 1) ^ 7 ≤ 128 * (32 * k ^ 7) := by omega
      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
    have hexp : 5 * (k + 1 - 1) = 5 * (k - 1) + 5 := by omega
    rw [hexp, pow_add, show (2 : ℕ) ^ 5 = 32 by norm_num, mul_comm _ 32]
    exact hstep.trans (Nat.mul_le_mul_left 32 ih)

/-- `∑ j ∈ range (J + 1), 2 ^ j < 2 ^ (J + 1)`. -/
theorem sum_two_pow_lt (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), 2 ^ j < 2 ^ (J + 1) := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ, pow_succ]
    omega

/-- `∑ j ∈ range (J + 1), (J - j + 2) * 2 ^ j ≤ 6 * 2 ^ J`. -/
theorem sum_weighted_two_pow_le (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), (J - j + 2) * 2 ^ j ≤ 6 * 2 ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range (J + 1), (J + 1 - j + 2) * 2 ^ j =
        (∑ j ∈ Finset.range (J + 1), (J - j + 2) * 2 ^ j) +
        (∑ j ∈ Finset.range (J + 1), 2 ^ j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hsub : J + 1 - j + 2 = (J - j + 2) + 1 := by omega
      rw [hsub, add_mul, one_mul]
    rw [hsplit]
    have hlt := sum_two_pow_lt J
    simp only [Nat.sub_self, zero_add]
    rw [pow_succ] at hlt ⊢
    omega

/-- `∑ j ∈ range (J + 1), ((2 : ENNReal)⁻¹) ^ (J - j + 2) ≤ (2 : ENNReal)⁻¹`. -/
theorem sum_inv_two_pow_le_half (J : ℕ) :
    ∑ j ∈ Finset.range (J + 1), ((2 : ENNReal)⁻¹) ^ (J - j + 2) ≤ (2 : ENNReal)⁻¹ := by
  have haux : ∀ k : ℕ,
      ∑ i ∈ Finset.range (k + 1), ((2 : ENNReal)⁻¹) ^ (i + 2) + ((2 : ENNReal)⁻¹) ^ (k + 2) =
        (2 : ENNReal)⁻¹ := by
    intro k
    induction k with
    | zero =>
      simp only [Finset.sum_range_one, zero_add]
      rw [show ((2 : ENNReal)⁻¹) ^ 2 + ((2 : ENNReal)⁻¹) ^ 2 = 2 * ((2 : ENNReal)⁻¹) ^ 2 by ring,
        sq, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hdouble : ((2 : ENNReal)⁻¹) ^ (k + 1 + 2) + ((2 : ENNReal)⁻¹) ^ (k + 1 + 2) =
          ((2 : ENNReal)⁻¹) ^ (k + 2) := by
        rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ]
        calc ((2 : ENNReal)⁻¹) ^ (k + 2) * (2 : ENNReal)⁻¹ +
              ((2 : ENNReal)⁻¹) ^ (k + 2) * (2 : ENNReal)⁻¹
            = ((2 : ENNReal)⁻¹) ^ (k + 2) * (2 * (2 : ENNReal)⁻¹) := by ring
          _ = ((2 : ENNReal)⁻¹) ^ (k + 2) * 1 := by
              rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
          _ = ((2 : ENNReal)⁻¹) ^ (k + 2) := mul_one _
      rw [hdouble, ih]
  have hrev : ∑ j ∈ Finset.range (J + 1), ((2 : ENNReal)⁻¹) ^ (J - j + 2) =
      ∑ i ∈ Finset.range (J + 1), ((2 : ENNReal)⁻¹) ^ (i + 2) := by
    refine Finset.sum_nbij (fun j => J - j)
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h => by
        dsimp only at h
        have h1 := Finset.mem_range.mp hj₁; have h2 := Finset.mem_range.mp hj₂; omega)
      (fun i hi => ⟨J - i, Finset.mem_range.mpr (by have := Finset.mem_range.mp hi; omega),
        by dsimp only; have := Finset.mem_range.mp hi; omega⟩)
      (fun _ _ => rfl)
  rw [hrev]
  calc ∑ i ∈ Finset.range (J + 1), ((2 : ENNReal)⁻¹) ^ (i + 2)
      ≤ ∑ i ∈ Finset.range (J + 1), ((2 : ENNReal)⁻¹) ^ (i + 2) + ((2 : ENNReal)⁻¹) ^ (J + 2) :=
        le_self_add
    _ = (2 : ENNReal)⁻¹ := haux J

/-- Helper: if `x ≤ 1` in `ENNReal` and `a ≤ b`, then `x ^ b ≤ x ^ a`. -/
theorem ennreal_pow_anti {x : ENNReal} (hx : x ≤ 1) {a b : ℕ} (h : a ≤ b) :
    x ^ b ≤ x ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  calc x ^ a * x ^ k ≤ x ^ a * 1 := mul_le_mul_right (pow_le_one' hx k) _
    _ = x ^ a := mul_one _

/-- Sum of `2 ^ (j + 1)` over all `j ≤ J` with `2 ^ j ≤ B` is at most `4 * B`. -/
theorem sum_small_buckets_two_pow_le (J B : ℕ) :
    ∑ j ∈ (Finset.range (J + 1)).filter (fun j => 2 ^ j ≤ B), 2 ^ (j + 1) ≤ 4 * B := by
  by_cases hB : B = 0
  · subst hB
    have hemp : (Finset.range (J + 1)).filter (fun j => 2 ^ j ≤ 0) = ∅ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false, not_and]
      intro _; have : 1 ≤ 2 ^ j := Nat.one_le_two_pow; omega
    rw [hemp, Finset.sum_empty]; exact Nat.zero_le _
  · have hsub : (Finset.range (J + 1)).filter (fun j => 2 ^ j ≤ B) ⊆
        Finset.range (Nat.log 2 B + 1) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
      have hle : j ≤ Nat.log 2 B := (Nat.le_log_iff_pow_le (by norm_num) hB).mpr hj.2
      omega
    calc ∑ j ∈ (Finset.range (J + 1)).filter (fun j => 2 ^ j ≤ B), 2 ^ (j + 1)
        ≤ ∑ j ∈ Finset.range (Nat.log 2 B + 1), 2 ^ (j + 1) :=
          Finset.sum_le_sum_of_subset hsub
      _ = 2 * ∑ j ∈ Finset.range (Nat.log 2 B + 1), 2 ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']
      _ ≤ 2 * 2 ^ (Nat.log 2 B + 1) :=
          Nat.mul_le_mul_left 2 (sum_two_pow_lt (Nat.log 2 B)).le
      _ = 4 * 2 ^ (Nat.log 2 B) := by rw [pow_succ']; ring
      _ ≤ 4 * B := Nat.mul_le_mul_left 4 (Nat.pow_log_le_self 2 hB)

/-! ### 2. Multi-session validity, encoding, and bucket phase counts -/

/-- Encoded oracle call sequence for a list of sequential dictionary sessions. -/
def encodeSessions (dp : RDictProcs) (sessions : List RDictSession) : List (ℕ × List ℕ) :=
  sessions.flatMap (RDictSession.encodeOps dp)

/-- Disjointness of two sessions' private regions. -/
def SessionsDisjoint (s₁ s₂ : RDictSession) : Prop :=
  s₁.D + rdictMemSize s₁.k ≤ s₂.D ∨ s₂.D + rdictMemSize s₂.k ≤ s₁.D

/-- Sequential validity of `sessions` inside `isPriv` at word size `w`, with maximum bucket `J`
and failure constant `C_fail`. -/
structure SessionsValid (w C_fail J : ℕ) (isPriv : ℕ → Bool) (sessions : List RDictSession) : Prop where
  hValid : ∀ i (hi : i < sessions.length), sessions[i].Valid w isPriv
  hKmin : ∀ i (hi : i < sessions.length),
    sessions[i].k < K0 ∨ 8 * C_fail ≤ sessions[i].k ^ 7
  hBucket : ∀ i (hi : i < sessions.length), Nat.log 2 sessions[i].k ≤ J
  hDisj : ∀ i₁ i₂ (h₁ : i₁ < sessions.length) (h₂ : i₂ < sessions.length),
    i₁ < i₂ → sessions[i₁].hasClear = false → SessionsDisjoint sessions[i₁] sessions[i₂]

/-- Total number of phases across all sessions in `sessions` belonging to bucket `j`. -/
def bucketPhases (sessions : List RDictSession) (j : ℕ) : ℕ :=
  (sessions.filter fun s => Nat.log 2 s.k == j).foldl (fun acc s => acc + s.phases) 0

/-- Total operation count across all sessions. -/
def totalOps (sessions : List RDictSession) : ℕ :=
  sessions.foldl (fun acc s => acc + s.ops.length) 0

/-- Total capacity sum across all sessions. -/
def totalCap (sessions : List RDictSession) : ℕ :=
  sessions.foldl (fun acc s => acc + s.k) 0

/-- Phase-cost sum over all dyadic buckets:
`∑ j ∈ range (J + 1), bucketPhases sessions j * 2 ^ (j + 1) ≤ 4 * totalOps + 2 * totalCap`. -/
theorem sum_bucketPhases_mul_le {w C_fail J : ℕ} {isPriv : ℕ → Bool}
    {sessions : List RDictSession} (hSV : SessionsValid w C_fail J isPriv sessions) :
    ∑ j ∈ Finset.range (J + 1), bucketPhases sessions j * 2 ^ (j + 1) ≤
      4 * totalOps sessions + 2 * totalCap sessions := by
  have hfold_add : ∀ (l : List RDictSession) (f : RDictSession → ℕ) (init : ℕ),
      l.foldl (fun acc s => acc + f s) init = init + l.foldl (fun acc s => acc + f s) 0 := by
    intro l f
    induction l with
    | nil => intro init; simp
    | cons a l ih =>
      intro init
      simp only [List.foldl_cons, zero_add]
      rw [ih (init + f a), ih (f a)]; omega
  have hmain : ∀ (l : List RDictSession),
      (∀ s ∈ l, 2 ≤ s.k ∧ Nat.log 2 s.k ≤ J) →
      ∑ j ∈ Finset.range (J + 1), bucketPhases l j * 2 ^ (j + 1) ≤
        4 * totalOps l + 2 * totalCap l := by
    intro l
    induction l with
    | nil => intro _; simp [bucketPhases, totalOps, totalCap]
    | cons s l ih =>
      intro hall
      obtain ⟨hk2, hbJ⟩ := hall s List.mem_cons_self
      have hih := ih fun s' hs' => hall s' (List.mem_cons_of_mem s hs')
      have hstep_sum : ∑ j ∈ Finset.range (J + 1), bucketPhases (s :: l) j * 2 ^ (j + 1) =
          s.phases * 2 ^ (Nat.log 2 s.k + 1) +
            ∑ j ∈ Finset.range (J + 1), bucketPhases l j * 2 ^ (j + 1) := by
        have hpt : ∀ j, bucketPhases (s :: l) j * 2 ^ (j + 1) =
            (if Nat.log 2 s.k = j then s.phases * 2 ^ (j + 1) else 0) +
              bucketPhases l j * 2 ^ (j + 1) := by
          intro j
          unfold bucketPhases
          by_cases heq : Nat.log 2 s.k = j
          · simp only [List.filter_cons, beq_iff_eq, heq, ↓reduceIte, List.foldl_cons, zero_add]
            rw [hfold_add]; ring
          · simp [beq_iff_eq, heq]
        simp_rw [hpt, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq]; simp [Finset.mem_range, Nat.lt_succ_iff.mpr hbJ]
      have hpow_le : 2 ^ (Nat.log 2 s.k + 1) ≤ 4 * (s.k / 2) := by
        have hlog1 : 1 ≤ Nat.log 2 s.k :=
          (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by simpa using hk2)
        have hle_k : 2 ^ Nat.log 2 s.k ≤ s.k := Nat.pow_log_le_self 2 (by omega)
        have heven : 2 ^ Nat.log 2 s.k = 2 * 2 ^ (Nat.log 2 s.k - 1) := by
          conv_lhs => rw [show Nat.log 2 s.k = (Nat.log 2 s.k - 1) + 1 by omega, pow_succ']
        have hdiv : 2 ^ (Nat.log 2 s.k - 1) ≤ s.k / 2 := by omega
        rw [pow_succ', heven]; omega
      have hph_s : s.phases * 2 ^ (Nat.log 2 s.k + 1) ≤ 4 * s.ops.length + 2 * s.k := by
        have h1 : s.phases * 2 ^ (Nat.log 2 s.k + 1) ≤ 4 * (s.phases * (s.k / 2)) := by
          calc s.phases * 2 ^ (Nat.log 2 s.k + 1)
              ≤ s.phases * (4 * (s.k / 2)) := Nat.mul_le_mul_left _ hpow_le
            _ = 4 * (s.phases * (s.k / 2)) := by ring
        have h2 := s.phases_mul_le hk2
        omega
      have hops_cons : totalOps (s :: l) = s.ops.length + totalOps l := by
        unfold totalOps; simp only [List.foldl_cons, zero_add]; exact hfold_add l _ _
      have hcap_cons : totalCap (s :: l) = s.k + totalCap l := by
        unfold totalCap; simp only [List.foldl_cons, zero_add]; exact hfold_add l _ _
      rw [hstep_sum, hops_cons, hcap_cons]; omega
  refine hmain sessions fun s hs => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  exact ⟨(hSV.hValid i hi).hParams.1, hSV.hBucket i hi⟩

/-! ### 3. Multi-session state machine, budgeted runner, and per-bucket `AdaptiveAttempts` -/

/-- State of the sequential multi-session execution across `sessions`. -/
structure MultiState where
  cur : ℕ
  mode : SessMode
  mem : ℕ → ℕ
  used : ℕ → ℕ

/-- Invariant maintained by `MultiState` across all sessions. -/
def MultiInv (w : ℕ) (isPriv : ℕ → Bool) (sessions : List RDictSession)
    (st : MultiState) : Prop :=
  st.cur ≤ sessions.length ∧
  (∀ hlt : st.cur < sessions.length,
    st.mode ≠ .done ∧ SessInv w isPriv sessions[st.cur] (st.mode, st.mem)) ∧
  (st.cur = sessions.length → st.mode = .done) ∧
  (∀ i (hi : i < sessions.length) (hlt : st.cur < i) (a : ℕ),
    sessions[i].D ≤ a → a < sessions[i].D + rdictMemSize sessions[i].k →
    (a < sessions[st.cur].D ∨ sessions[st.cur].D + rdictMemSize sessions[st.cur].k ≤ a) →
    st.mem a = 0) ∧
  (∀ a, st.mem a < 2 ^ w)

/-- Valid multi-session state bundling `MultiInv`. -/
abbrev ValidMultiState (w : ℕ) (isPriv : ℕ → Bool) (sessions : List RDictSession) :=
  {st : MultiState // MultiInv w isPriv sessions st}

/-- Remaining phases in bucket `j` from state `st` (active session if in bucket `j`, plus all
future sessions `i > st.cur` in bucket `j`). -/
def remPhasesInBucket (sessions : List RDictSession) (j : ℕ) (st : MultiState) : ℕ :=
  (if h : st.cur < sessions.length then
      if Nat.log 2 sessions[st.cur].k = j then remPhases sessions[st.cur] st.mode else 0
    else 0) +
  bucketPhases (sessions.drop (st.cur + 1)) j

theorem bucketPhases_cons (s : RDictSession) (l : List RDictSession) (j : ℕ) :
    bucketPhases (s :: l) j = (if Nat.log 2 s.k = j then s.phases else 0) + bucketPhases l j := by
  have hfold_add : ∀ (xs : List RDictSession) (init : ℕ),
      xs.foldl (fun acc x => acc + x.phases) init =
        init + xs.foldl (fun acc x => acc + x.phases) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons a xs ih =>
      intro init; simp only [List.foldl_cons, zero_add]; rw [ih (init + a.phases), ih a.phases]; omega
  unfold bucketPhases
  by_cases heq : Nat.log 2 s.k = j
  · simp only [List.filter_cons, beq_iff_eq, heq, ↓reduceIte, List.foldl_cons, zero_add]
    exact hfold_add _ _
  · simp [beq_iff_eq, heq]

theorem remPhasesInBucket_init {sessions : List RDictSession} {j : ℕ} {st : MultiState}
    (h0 : st.cur = 0) (hm : 0 < sessions.length → st.mode = .initWait) :
    remPhasesInBucket sessions j st = bucketPhases sessions j := by
  unfold remPhasesInBucket
  rw [h0]
  cases sessions with
  | nil => simp [bucketPhases]
  | cons s l =>
    have hpos : 0 < (s :: l).length := by simp
    simp only [hpos, ↓reduceDIte, List.getElem_cons_zero, hm hpos, remPhases,
      List.drop_succ_cons, List.drop_zero]
    exact (bucketPhases_cons s l j).symm

theorem remPhasesInBucket_pos_of_active {w : ℕ} {isPriv : ℕ → Bool} {sessions : List RDictSession}
    {j : ℕ} {st : MultiState} (hInv : MultiInv w isPriv sessions st)
    (hlt : st.cur < sessions.length) (hk2 : 2 ≤ sessions[st.cur].k)
    (hb : Nat.log 2 sessions[st.cur].k = j) :
    1 ≤ remPhasesInBucket sessions j st := by
  unfold remPhasesInBucket
  simp only [hlt, ↓reduceDIte, hb, ↓reduceIte]
  obtain ⟨hneq, hSInv⟩ := hInv.2.1 hlt
  have h1 : 1 ≤ remPhases sessions[st.cur] st.mode := by
    cases hm : st.mode with
    | done => exact absurd hm hneq
    | initWait => exact sessions[st.cur].phases_pos hk2
    | rebuildWait idx cnt =>
      rw [hm] at hSInv
      have hi : idx < sessions[st.cur].ops.length := hSInv.1
      simp only [remPhases]
      have hh : 1 ≤ sessions[st.cur].k / 2 := by omega
      exact Nat.div_pos (by omega) (by omega)
  omega

/-- Deterministic `rdictInitSetup` memory update for session `s` starting from `RDictZeroIn`. -/
noncomputable def setupSessionMem {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv)
    {mem : ℕ → ℕ} (hZ : RDictZeroIn w s.D s.k isPriv mem) :
    {memS : ℕ → ℕ //
      InitWaitInv w s memS ∧
      (∀ (pos : ℕ) (ω : ℕ → Bool), ∃ oS stS cS,
        RunsO (Oracle.priv fun a => !isPriv a) w p ω rdictInitSetup
          (startState [s.D, s.k, s.bWord] mem pos) () oS stS () cS ∧
        stS.mem = memS ∧ stS.pos = pos) ∧
      (∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → memS a = mem a)} := by
  have hex := rdictInitSetup_runsO R hV.hParams hV.hb_lt hZ 0 (fun _ => false)
  let oS0 := Classical.choose hex
  let h1 := Classical.choose_spec hex
  let stS0 := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let cS0 := Classical.choose h2
  have hspec := Classical.choose_spec h2
  refine ⟨stS0.mem, ⟨hspec.2.2.2.2.1, hspec.2.2.2.2.2.1, hspec.2.2.2.2.2.2.1,
    hspec.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.1, hspec.2.2.2.2.2.2.2.2.2.2⟩, ?_,
    hspec.2.2.2.2.2.2.2.2.2.1⟩
  intro pos ω
  have hcongr : RunsO (Oracle.priv fun a => !isPriv a) w p (fun i => ω (pos + i)) rdictInitSetup
      (startState [s.D, s.k, s.bWord] mem 0) () oS0 stS0 () cS0 :=
    hspec.1.congr_bits fun i h1' h2' => by
      have : stS0.pos = 0 := hspec.2.2.1
      omega
  have hshift := runsO_shift_pos pos hcongr
  refine ⟨oS0, { stS0 with pos := pos + stS0.pos }, cS0, ?_, rfl, by
    dsimp only; have : stS0.pos = 0 := hspec.2.2.1; omega⟩
  simpa [startState] using hshift

/-- `setupSessionMem` depends only on `mem` (uniqueness via `RunsO.det`). -/
theorem setupSessionMem_unique {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {s : RDictSession} (hV : s.Valid w isPriv)
    {mem : ℕ → ℕ} (hZ₁ hZ₂ : RDictZeroIn w s.D s.k isPriv mem) :
    (setupSessionMem R hV hZ₁).1 = (setupSessionMem R hV hZ₂).1 :=
  rfl

/-- Build the initial `ValidMultiState` for `sessions` starting from `mem₀` zeroed on every
session's region. -/
noncomputable def initMultiState {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) {mem₀ : ℕ → ℕ}
    (hZ0 : ∀ i (hi : i < sessions.length), RDictZeroIn w sessions[i].D sessions[i].k isPriv mem₀)
    (hmem0 : ∀ a, mem₀ a < 2 ^ w) :
    ValidMultiState w isPriv sessions :=
  if h0 : 0 < sessions.length then
    let res := setupSessionMem R (hSV.hValid 0 h0) (hZ0 0 h0)
    ⟨⟨0, .initWait, res.1, fun _ => 0⟩, by
      dsimp only [MultiInv]
      refine ⟨by omega, fun _ => ⟨by decide, res.2.1⟩, fun h => by omega, ?_, res.2.1.2.2.2.2.2⟩
      intro i hi hgt a ha1 ha2 hout
      rw [res.2.2.2 a hout]
      exact (hZ0 i hi).hZero a ha1 ha2⟩
  else
    ⟨⟨sessions.length, .done, mem₀, fun _ => 0⟩,
      ⟨le_rfl, fun hlt => absurd hlt (by omega), fun _ => rfl,
       fun i hi hgt => by omega, hmem0⟩⟩

/-- When session `st.cur` finishes at `mem'`, every future session `i > st.cur` has its region
completely zeroed in `mem'`. -/
theorem future_zeroIn_after_done {w C_fail J : ℕ} {isPriv : ℕ → Bool}
    {sessions : List RDictSession} (hSV : SessionsValid w C_fail J isPriv sessions)
    {st : MultiState} (hInv : MultiInv w isPriv sessions st) (hlt : st.cur < sessions.length)
    {mem' : ℕ → ℕ} (hDone : DoneInv w isPriv sessions[st.cur] mem')
    (hpres : ∀ a, (a < sessions[st.cur].D ∨
      sessions[st.cur].D + rdictMemSize sessions[st.cur].k ≤ a) → mem' a = st.mem a) :
    ∀ i (hi : i < sessions.length), st.cur < i →
      RDictZeroIn w sessions[i].D sessions[i].k isPriv mem' := by
  intro i hi hgt
  have hVi := hSV.hValid i hi
  refine ⟨hVi.hBound, hVi.hPriv, fun a ha1 ha2 => ?_, hDone.2⟩
  by_cases hin : sessions[st.cur].D ≤ a ∧ a < sessions[st.cur].D + rdictMemSize sessions[st.cur].k
  · cases hclr : sessions[st.cur].hasClear with
    | true => exact (hDone.1 hclr).hZero a hin.1 hin.2
    | false =>
      rcases hSV.hDisj st.cur i hlt hi hgt hclr with h1 | h2 <;> omega
  · have hout : a < sessions[st.cur].D ∨ sessions[st.cur].D + rdictMemSize sessions[st.cur].k ≤ a := by
      omega
    rw [hpres a hout]
    exact hInv.2.2.2.1 i hi hgt a ha1 ha2 hout

/-- Execute a single dictionary attempt in `sessions[st.cur]` on fresh tape `ω` (at `pos = 0`),
advancing `st.cur` and running deterministic `rdictInitSetup` for the next session when the
active session finishes. -/
noncomputable def multiSingleStep {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions)
    (st : ValidMultiState w isPriv sessions) (ω : ℕ → Bool) :
    ℕ × Bool × ValidMultiState w isPriv sessions :=
  if hlt : st.1.cur < sessions.length then
    let s := sessions[st.1.cur]
    let hV := hSV.hValid st.1.cur hlt
    let stS : ValidSessState w isPriv s := ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩
    let res := rdictAttemptStep R hV stS ω
    let q := res.1
    let ok := res.2.1
    let stS' := res.2.2
    let b := Nat.log 2 s.k
    let used' := Function.update st.1.used b (st.1.used b + 1)
    if hdone : stS'.1.1 = .done then
      have hDone : DoneInv w isPriv s stS'.1.2 := by
        have hsi := stS'.2
        have hpair : stS'.1 = (.done, stS'.1.2) := Prod.ext hdone rfl
        rw [hpair] at hsi; exact hsi
      if hnxt : st.1.cur + 1 < sessions.length then
        have hpres : ∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → stS'.1.2 a = st.1.mem a := by
          obtain ⟨_, _, _, _, _, hp⟩ := rdictAttemptStep_spec R hV stS ω
          exact hp
        have hZall := future_zeroIn_after_done hSV st.2 hlt hDone hpres
        let setupRes := setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) (hZall (st.1.cur + 1) hnxt (by omega))
        (q, ok, ⟨⟨st.1.cur + 1, .initWait, setupRes.1, used'⟩, by
          dsimp only [MultiInv]
          refine ⟨by omega, fun _ => ⟨by decide, setupRes.2.1⟩, fun h => by omega, ?_,
            setupRes.2.1.2.2.2.2.2⟩
          intro i hi hgt a ha1 ha2 hout
          rw [setupRes.2.2.2 a hout]
          exact (hZall i hi (by omega)).hZero a ha1 ha2⟩)
      else
        (q, ok, ⟨⟨sessions.length, .done, stS'.1.2, used'⟩, by
          dsimp only [MultiInv]
          exact ⟨le_rfl, fun h => absurd h (Nat.lt_irrefl _), fun _ => rfl,
            fun i hi hgt => by omega, hDone.2⟩⟩)
    else
      have hpres : ∀ a, (a < s.D ∨ s.D + rdictMemSize s.k ≤ a) → stS'.1.2 a = st.1.mem a := by
        obtain ⟨_, _, _, _, _, hp⟩ := rdictAttemptStep_spec R hV stS ω
        exact hp
      have hmem_w : ∀ a, stS'.1.2 a < 2 ^ w := by
        have hsi := stS'.2
        cases hm : stS'.1.1 with
        | done => exact absurd hm hdone
        | initWait =>
          have hpair : stS'.1 = (.initWait, stS'.1.2) := Prod.ext hm rfl
          rw [hpair] at hsi; exact hsi.2.2.2.2.2
        | rebuildWait idx cnt =>
          have hpair : stS'.1 = (.rebuildWait idx cnt, stS'.1.2) := Prod.ext hm rfl
          rw [hpair] at hsi
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hw⟩ := hsi
          exact hw
      (q, ok, ⟨⟨st.1.cur, stS'.1.1, stS'.1.2, used'⟩, by
        dsimp only [MultiInv]
        refine ⟨st.2.1, fun _ => ⟨hdone, stS'.2⟩, fun h => by omega, ?_, hmem_w⟩
        intro i hi hgt a ha1 ha2 hout
        rw [hpres a hout]
        exact st.2.2.2.2.1 i hi hgt a ha1 ha2 hout⟩)
  else
    (0, true, st)

theorem multiSingleStep_prefix_det {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions)
    (st : ValidMultiState w isPriv sessions) :
    PrefixDetermined (fun ω => some (multiSingleStep R hSV st ω)) := by
  intro ω ω' q res hω heq
  injection hω with hstep
  by_cases hlt : st.1.cur < sessions.length
  · let s := sessions[st.1.cur]
    let hV := hSV.hValid st.1.cur hlt
    let stS : ValidSessState w isPriv s := ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩
    have hq_eq : (rdictAttemptStep R hV stS ω).1 = q := by
      have h1 := congrArg Prod.fst hstep
      simp only [multiSingleStep, hlt, ↓reduceDIte] at h1
      split_ifs at h1 <;> exact h1
    have hdet := (rdictAdaptiveAttempts R hV).prefix_det stS (ω := ω) (ω' := ω')
      (q := (rdictAttemptStep R hV stS ω).1) (x := (rdictAttemptStep R hV stS ω).2) rfl
      (fun i hi => heq i (hq_eq ▸ hi))
    injection hdet with hstepS
    have hq' : (rdictAttemptStep R hV stS ω').1 = (rdictAttemptStep R hV stS ω).1 :=
      congrArg Prod.fst hstepS
    have hok' : (rdictAttemptStep R hV stS ω').2.1 = (rdictAttemptStep R hV stS ω).2.1 :=
      congrArg (fun x => x.2.1) hstepS
    have hstS' : (rdictAttemptStep R hV stS ω').2.2 = (rdictAttemptStep R hV stS ω).2.2 :=
      congrArg (fun x => x.2.2) hstepS
    have hms_eq : multiSingleStep R hSV st ω' = multiSingleStep R hSV st ω := by
      unfold multiSingleStep
      simp only [hlt, ↓reduceDIte]
      by_cases hdone : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
          ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω).2.2.1.1 = .done
      · have hdone' : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω').2.2.1.1 = .done := by
          rw [hstS']; exact hdone
        simp only [hdone, hdone', ↓reduceDIte]
        by_cases hnxt : st.1.cur + 1 < sessions.length
        · simp only [hnxt, ↓reduceDIte]
          refine Prod.ext hq' (Prod.ext hok' (Subtype.ext ?_))
          dsimp only
          have hmem_eq : (rdictAttemptStep R hV stS ω').2.2.1.2 =
              (rdictAttemptStep R hV stS ω).2.2.1.2 := congrArg (fun x => x.1.2) hstS'
          congr 1
          have hsetup_eq : ∀ {m₁ m₂ : ℕ → ℕ} (hm : m₁ = m₂)
              (hZ₁ : RDictZeroIn w sessions[st.1.cur + 1].D sessions[st.1.cur + 1].k isPriv m₁)
              (hZ₂ : RDictZeroIn w sessions[st.1.cur + 1].D sessions[st.1.cur + 1].k isPriv m₂),
              (setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) hZ₁).1 =
              (setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) hZ₂).1 := by
            intro m₁ m₂ hm hZ₁ hZ₂; subst hm; rfl
          exact hsetup_eq hmem_eq _ _
        · simp only [hnxt, ↓reduceDIte]
          refine Prod.ext hq' (Prod.ext hok' (Subtype.ext ?_))
          dsimp only; rw [hstS']
      · have hdone' : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω').2.2.1.1 ≠ .done := by
          rw [hstS']; exact hdone
        simp only [hdone, hdone', ↓reduceDIte]
        refine Prod.ext hq' (Prod.ext hok' (Subtype.ext ?_))
        dsimp only; rw [hstS']
    show some (multiSingleStep R hSV st ω') = some (q, res)
    rw [hms_eq, hstep]
  · show some (multiSingleStep R hSV st ω') = some (q, res)
    simp only [multiSingleStep, hlt, ↓reduceDIte] at hstep ⊢
    rw [hstep]

/-- Phase-progress and `used`-counter properties of `multiSingleStep`. -/
theorem multiSingleStep_props {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions)
    (st : ValidMultiState w isPriv sessions) (hlt : st.1.cur < sessions.length) (ω : ℕ → Bool) :
    let res := multiSingleStep R hSV st ω
    let b := Nat.log 2 sessions[st.1.cur].k
    res.2.2.1.used = Function.update st.1.used b (st.1.used b + 1) ∧
    (∀ j, j ≠ b → remPhasesInBucket sessions j res.2.2.1 = remPhasesInBucket sessions j st.1) ∧
    (res.2.1 = true → remPhasesInBucket sessions b res.2.2.1 + 1 ≤ remPhasesInBucket sessions b st.1) ∧
    remPhasesInBucket sessions b res.2.2.1 ≤ remPhasesInBucket sessions b st.1 := by
  dsimp only
  let s := sessions[st.1.cur]
  let hV := hSV.hValid st.1.cur hlt
  let stS : ValidSessState w isPriv s := ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩
  obtain ⟨c0, hrun0, hc0, hdec, hmono, hpres⟩ := rdictAttemptStep_spec R hV stS ω
  have hmode_ne : st.1.mode ≠ .done := (st.2.2.1 hlt).1
  unfold multiSingleStep
  simp only [hlt, ↓reduceDIte]
  by_cases hdone : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
      ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω).2.2.1.1 = .done
  · simp only [hdone, ↓reduceDIte]
    have hrem_pos : 1 ≤ remPhases sessions[st.1.cur] st.1.mode := by
      cases hm : st.1.mode with
      | done => exact absurd hm hmode_ne
      | initWait => exact sessions[st.1.cur].phases_pos (hSV.hValid st.1.cur hlt).hParams.1
      | rebuildWait idx cnt =>
        have hsi := (st.2.2.1 hlt).2; rw [hm] at hsi
        have hlt_ops : idx < sessions[st.1.cur].ops.length := hsi.1
        have hk2 : 2 ≤ sessions[st.1.cur].k := (hSV.hValid st.1.cur hlt).hParams.1
        have hh : 1 ≤ sessions[st.1.cur].k / 2 := by omega
        exact Nat.div_pos (by omega) (by omega)
    by_cases hnxt : st.1.cur + 1 < sessions.length
    · simp only [hnxt, ↓reduceDIte]
      have hdrop_eq : sessions.drop (st.1.cur + 1) =
          sessions[st.1.cur + 1] :: sessions.drop (st.1.cur + 2) :=
        List.drop_eq_getElem_cons hnxt
      have hrem_eq : ∀ j m u, remPhasesInBucket sessions j
          ⟨st.1.cur + 1, .initWait, m, u⟩ = bucketPhases (sessions.drop (st.1.cur + 1)) j := by
        intro j m u
        unfold remPhasesInBucket
        simp only [hnxt, ↓reduceDIte, remPhases]
        rw [hdrop_eq, bucketPhases_cons]
      refine ⟨trivial, fun j hne => ?_, fun _ => ?_, ?_⟩
      · rw [hrem_eq]; unfold remPhasesInBucket
        simp only [hlt, ↓reduceDIte, Ne.symm hne, ↓reduceIte, zero_add]
      · rw [hrem_eq]; unfold remPhasesInBucket
        simp only [hlt, ↓reduceDIte, ↓reduceIte]; omega
      · rw [hrem_eq]; unfold remPhasesInBucket
        simp only [hlt, ↓reduceDIte, ↓reduceIte]; omega
    · simp only [hnxt, ↓reduceDIte]
      have hdrop_nil : sessions.drop (st.1.cur + 1) = [] := List.drop_eq_nil_of_le (by omega)
      have hrem_zero : ∀ j m u, remPhasesInBucket sessions j ⟨sessions.length, .done, m, u⟩ = 0 := by
        intro j m u; unfold remPhasesInBucket; simp [List.drop_eq_nil_of_le, bucketPhases]
      refine ⟨trivial, fun j hne => ?_, fun _ => ?_, ?_⟩
      · rw [hrem_zero]; unfold remPhasesInBucket
        simp only [hlt, ↓reduceDIte, Ne.symm hne, ↓reduceIte, zero_add, hdrop_nil, bucketPhases]
        rfl
      · rw [hrem_zero]; unfold remPhasesInBucket
        simp only [hlt, ↓reduceDIte, ↓reduceIte]; omega
      · rw [hrem_zero]; omega
  · simp only [hdone, ↓reduceDIte]
    refine ⟨trivial, fun j hne => ?_, fun hok => ?_, ?_⟩
    · unfold remPhasesInBucket
      simp only [hlt, ↓reduceDIte, Ne.symm hne, ↓reduceIte]
    · unfold remPhasesInBucket
      simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have h1 : remPhases sessions[st.1.cur]
          (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω).2.2.1.1 + 1 ≤
          remPhases sessions[st.1.cur] st.1.mode := hdec hok hmode_ne
      omega
    · unfold remPhasesInBucket
      simp only [hlt, ↓reduceDIte, ↓reduceIte]
      have h1 : remPhases sessions[st.1.cur]
          (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ ω).2.2.1.1 ≤
          remPhases sessions[st.1.cur] st.1.mode := hmono
      omega

/-- Conditional failure probability of `multiSingleStep` when the active session is in bucket `j`. -/
theorem multiSingleStep_fail_prob {w J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w H56.C_fail J isPriv sessions)
    (st : ValidMultiState w isPriv sessions) (hlt : st.1.cur < sessions.length) {j : ℕ}
    (hb : Nat.log 2 sessions[st.1.cur].k = j) :
    coins {ω | (multiSingleStep R hSV st ω).2.1 = false} ≤
      min ((8 : ENNReal)⁻¹) ((H56.C_fail : ENNReal) / ((2 : ENNReal) ^ j) ^ 7) := by
  let s := sessions[st.1.cur]
  let hV := hSV.hValid st.1.cur hlt
  let stS : ValidSessState w isPriv s := ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩
  have heq : {ω | (multiSingleStep R hSV st ω).2.1 = false} =
      {ω | ((rdictAdaptiveAttempts R hV).step stS ω).2.1 = false} := by
    ext ω; simp only [Set.mem_ofPred_eq, multiSingleStep, hlt, ↓reduceDIte]
    split_ifs <;> rfl
  rw [heq]
  have h1 := rdict_one_attempt_min_bound R H56 hV (hSV.hKmin st.1.cur hlt) stS
  have hk_ge : 2 ^ j ≤ s.k := by
    rw [← hb]; exact Nat.pow_log_le_self 2 (by have := hV.hParams.1; omega)
  have hpow_le : ((2 : ENNReal) ^ j) ^ 7 ≤ (s.k : ENNReal) ^ 7 := by
    exact_mod_cast Nat.pow_le_pow_left hk_ge 7
  have hdiv_le : (H56.C_fail : ENNReal) / (s.k : ENNReal) ^ 7 ≤
      (H56.C_fail : ENNReal) / ((2 : ENNReal) ^ j) ^ 7 :=
    ENNReal.div_le_div_left hpow_le _
  exact h1.trans (min_le_min le_rfl hdiv_le)

/-! ### 4. Budgeted multi-session runner and per-bucket `AdaptiveAttempts` -/

/-- Remaining total attempt budget across all buckets `0 .. J`. -/
def remBudget (J : ℕ) (B : ℕ → ℕ) (used : ℕ → ℕ) : ℕ :=
  ∑ j ∈ Finset.range (J + 1), (B j - used j)

theorem remBudget_update_lt {J : ℕ} {B used : ℕ → ℕ} {b : ℕ}
    (hbJ : b ≤ J) (hblt : used b < B b) :
    remBudget J B (Function.update used b (used b + 1)) + 1 = remBudget J B used := by
  unfold remBudget
  have hmem : b ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
  have hrest : ∑ x ∈ (Finset.range (J + 1)).erase b,
        (B x - Function.update used b (used b + 1) x) =
      ∑ x ∈ (Finset.range (J + 1)).erase b, (B x - used x) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [hrest, Function.update_self]
  omega

/-- Run `multiSingleStep` sequentially for at most `fuel` steps, stopping when all sessions finish
(`cur = sessions.length`) or when the active bucket reaches its budget `B b`. -/
noncomputable def multiBudgeted {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) :
    ℕ → ValidMultiState w isPriv sessions → (ℕ → Bool) → ℕ × ValidMultiState w isPriv sessions
  | 0, st, _ => (0, st)
  | fuel + 1, st, ω =>
    if hlt : st.1.cur < sessions.length then
      let b := Nat.log 2 sessions[st.1.cur].k
      if st.1.used b < B b then
        let (q, _, st') := multiSingleStep R hSV st ω
        let (q', st_end) := multiBudgeted R hSV B fuel st' (fun i => ω (q + i))
        (q + q', st_end)
      else (0, st)
    else (0, st)

/-- `multiBudgeted` preserves `∀ j ≤ J, used j ≤ B j` and, when `fuel ≥ remBudget`, stops only
at `cur = sessions.length` or at a bucket `b ≤ J` with `used b = B b`. -/
theorem multiBudgeted_stop {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) :
    ∀ (fuel : ℕ) (st : ValidMultiState w isPriv sessions) (ω : ℕ → Bool),
      (∀ j ≤ J, st.1.used j ≤ B j) →
      remBudget J B st.1.used ≤ fuel →
      let st_end := (multiBudgeted R hSV B fuel st ω).2
      (∀ j ≤ J, st_end.1.used j ≤ B j) ∧
      (st_end.1.cur = sessions.length ∨
        ∃ hlt : st_end.1.cur < sessions.length,
          st_end.1.used (Nat.log 2 sessions[st_end.1.cur].k) =
            B (Nat.log 2 sessions[st_end.1.cur].k)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st ω hle hrem
    dsimp only [multiBudgeted]
    refine ⟨hle, ?_⟩
    by_cases hlt : st.1.cur < sessions.length
    · right
      refine ⟨hlt, ?_⟩
      have hbJ := hSV.hBucket st.1.cur hlt
      have h0 : B (Nat.log 2 sessions[st.1.cur].k) - st.1.used (Nat.log 2 sessions[st.1.cur].k) = 0 := by
        have hmem : Nat.log 2 sessions[st.1.cur].k ∈ Finset.range (J + 1) :=
          Finset.mem_range.mpr (by omega)
        have hle_sum := Finset.single_le_sum (f := fun j => B j - st.1.used j)
          (fun _ _ => Nat.zero_le _) hmem
        unfold remBudget at hrem; omega
      have := hle _ hbJ; omega
    · left; have := st.2.1; omega
  | succ fuel ih =>
    intro st ω hle hrem
    simp only [multiBudgeted]
    by_cases hlt : st.1.cur < sessions.length
    · simp only [hlt, ↓reduceDIte]
      by_cases hblt : st.1.used (Nat.log 2 sessions[st.1.cur].k) <
          B (Nat.log 2 sessions[st.1.cur].k)
      · simp only [hblt, ↓reduceIte]
        have hprops := multiSingleStep_props R hSV st hlt ω
        set st' := (multiSingleStep R hSV st ω).2.2
        have hbJ := hSV.hBucket st.1.cur hlt
        have hle' : ∀ j ≤ J, st'.1.used j ≤ B j := by
          intro j hj
          rw [hprops.1]
          by_cases hjb : j = Nat.log 2 sessions[st.1.cur].k
          · subst hjb; rw [Function.update_self]; omega
          · rw [Function.update_of_ne hjb]; exact hle j hj
        have hrem' : remBudget J B st'.1.used ≤ fuel := by
          rw [hprops.1]
          have := remBudget_update_lt (B := B) (used := st.1.used) hbJ hblt
          omega
        exact ih st' (fun i => ω ((multiSingleStep R hSV st ω).1 + i)) hle' hrem'
      · simp only [hblt, ↓reduceIte]
        refine ⟨hle, Or.inr ⟨hlt, ?_⟩⟩
        have := hle (Nat.log 2 sessions[st.1.cur].k) (hSV.hBucket st.1.cur hlt); omega
    · simp only [hlt, ↓reduceDIte]
      exact ⟨hle, Or.inl (by have := st.2.1; omega)⟩

/-- Advance all non-`j` buckets until reaching bucket `j`, finishing all sessions, or hitting
another bucket's budget `B b`. -/
noncomputable def advanceNonJ {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ) :
    ℕ → ValidMultiState w isPriv sessions → (ℕ → Bool) → ℕ × ValidMultiState w isPriv sessions
  | 0, st, _ => (0, st)
  | fuel + 1, st, ω =>
    if hlt : st.1.cur < sessions.length then
      let b := Nat.log 2 sessions[st.1.cur].k
      if b ≠ j ∧ st.1.used b < B b then
        let (q, _, st') := multiSingleStep R hSV st ω
        let (q', st_end) := advanceNonJ R hSV B j fuel st' (fun i => ω (q + i))
        (q + q', st_end)
      else (0, st)
    else (0, st)

theorem advanceNonJ_prefix_det {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ) :
    ∀ fuel st, PrefixDetermined (fun ω => some (advanceNonJ R hSV B j fuel st ω)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st ω ω' q res hω _; exact hω
  | succ fuel ih =>
    intro st ω ω' q res hω heq
    injection hω with hstep
    simp only [advanceNonJ] at hstep ⊢
    by_cases hlt : st.1.cur < sessions.length
    · simp only [hlt, ↓reduceDIte] at hstep ⊢
      by_cases hcond : Nat.log 2 sessions[st.1.cur].k ≠ j ∧
          st.1.used (Nat.log 2 sessions[st.1.cur].k) < B (Nat.log 2 sessions[st.1.cur].k)
      · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at hstep ⊢
        set s1 := multiSingleStep R hSV st ω
        set s2 := advanceNonJ R hSV B j fuel s1.2.2 (fun i => ω (s1.1 + i))
        have hq : s1.1 + s2.1 = q := congrArg Prod.fst hstep
        have hres : s2.2 = res := congrArg Prod.snd hstep
        have h1 := multiSingleStep_prefix_det R hSV st (ω := ω) (ω' := ω')
          (q := s1.1) (x := s1.2) rfl (fun i hi => heq i (by omega))
        injection h1 with h1eq
        have hq1 : (multiSingleStep R hSV st ω').1 = s1.1 := congrArg Prod.fst h1eq
        have hst1 : (multiSingleStep R hSV st ω').2.2 = s1.2.2 := congrArg (fun x => x.2.2) h1eq
        have h2 := ih s1.2.2 (ω := fun i => ω (s1.1 + i)) (ω' := fun i => ω' (s1.1 + i))
          (q := s2.1) (x := s2.2) rfl (fun i hi => heq (s1.1 + i) (by omega))
        injection h2 with h2eq
        apply congrArg some
        rw [hq1, hst1, h2eq]
        exact Prod.ext hq hres
      · simp only [hcond, ↓reduceIte] at hstep ⊢; rw [hstep]
    · simp only [hlt, ↓reduceDIte] at hstep ⊢; rw [hstep]

/-- `advanceNonJ` is independent of `fuel` once `fuel ≥ remBudget J B st.1.used`. -/
theorem advanceNonJ_eq_of_ge {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ) :
    ∀ (f₁ f₂ : ℕ) (st : ValidMultiState w isPriv sessions) (ω : ℕ → Bool),
      remBudget J B st.1.used ≤ f₁ → remBudget J B st.1.used ≤ f₂ →
      advanceNonJ R hSV B j f₁ st ω = advanceNonJ R hSV B j f₂ st ω := by
  intro f₁
  induction f₁ with
  | zero =>
    intro f₂ st ω hf1 _
    cases f₂ with
    | zero => rfl
    | succ f₂ =>
      simp only [advanceNonJ]
      by_cases hlt : st.1.cur < sessions.length
      · simp only [hlt, ↓reduceDIte]
        have hnot : ¬ (Nat.log 2 sessions[st.1.cur].k ≠ j ∧
            st.1.used (Nat.log 2 sessions[st.1.cur].k) < B (Nat.log 2 sessions[st.1.cur].k)) := by
          intro ⟨_, hblt⟩
          have hbJ := hSV.hBucket st.1.cur hlt
          have hmem : Nat.log 2 sessions[st.1.cur].k ∈ Finset.range (J + 1) :=
            Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun x => B x - st.1.used x)
            (fun _ _ => Nat.zero_le _) hmem
          unfold remBudget at hf1; omega
        simp [hnot]
      · simp only [hlt, ↓reduceDIte]
  | succ f₁ ih =>
    intro f₂ st ω hf1 hf2
    cases f₂ with
    | zero =>
      simp only [advanceNonJ]
      by_cases hlt : st.1.cur < sessions.length
      · simp only [hlt, ↓reduceDIte]
        have hnot : ¬ (Nat.log 2 sessions[st.1.cur].k ≠ j ∧
            st.1.used (Nat.log 2 sessions[st.1.cur].k) < B (Nat.log 2 sessions[st.1.cur].k)) := by
          intro ⟨_, hblt⟩
          have hbJ := hSV.hBucket st.1.cur hlt
          have hmem : Nat.log 2 sessions[st.1.cur].k ∈ Finset.range (J + 1) :=
            Finset.mem_range.mpr (by omega)
          have := Finset.single_le_sum (f := fun x => B x - st.1.used x)
            (fun _ _ => Nat.zero_le _) hmem
          unfold remBudget at hf2; omega
        simp [hnot]
      · simp only [hlt, ↓reduceDIte]
    | succ f₂ =>
      simp only [advanceNonJ]
      by_cases hlt : st.1.cur < sessions.length
      · simp only [hlt, ↓reduceDIte]
        by_cases hcond : Nat.log 2 sessions[st.1.cur].k ≠ j ∧
            st.1.used (Nat.log 2 sessions[st.1.cur].k) < B (Nat.log 2 sessions[st.1.cur].k)
        · simp only [hcond.1, hcond.2, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
          have hprops := multiSingleStep_props R hSV st hlt ω
          have hrem' := remBudget_update_lt (B := B) (used := st.1.used)
            (hSV.hBucket st.1.cur hlt) hcond.2
          set st' := (multiSingleStep R hSV st ω).2.2
          have hrem'' : remBudget J B st'.1.used + 1 = remBudget J B st.1.used := by
            rw [hprops.1]; exact hrem'
          rw [ih f₂ st' (fun i => ω ((multiSingleStep R hSV st ω).1 + i)) (by omega) (by omega)]
        · simp only [hcond, ↓reduceIte]
      · simp only [hlt, ↓reduceDIte]

/-- Per-bucket `AdaptiveAttempts` machine (`Vizing/Dict/Restart.lean`) for bucket `j`: advances
non-`j` buckets via `advanceNonJ`, then performs one bucket-`j` attempt (or a dummy always-succeeding
step if bucket `j` is not active or already at budget). -/
noncomputable def bucketMachine {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ) :
    AdaptiveAttempts (ValidMultiState w isPriv sessions) where
  step := fun st ω =>
    let B_tot := ∑ b ∈ Finset.range (J + 1), B b
    let (q₁, st₁) := advanceNonJ R hSV B j B_tot st ω
    if hlt : st₁.1.cur < sessions.length then
      if Nat.log 2 sessions[st₁.1.cur].k = j ∧ st₁.1.used j < B j then
        let (q₂, ok, st₂) := multiSingleStep R hSV st₁ (fun i => ω (q₁ + i))
        (q₁ + q₂, ok, st₂)
      else (q₁, true, st₁)
    else (q₁, true, st₁)
  prefix_det := by
    intro st ω ω' q res hω heq
    injection hω with hstep
    set B_tot := ∑ b ∈ Finset.range (J + 1), B b
    set a₁ := advanceNonJ R hSV B j B_tot st ω
    have hq₁_le : a₁.1 ≤ q := by
      have hfst := congrArg Prod.fst hstep
      dsimp only at hfst
      change (if hlt : a₁.2.1.cur < sessions.length then
        if Nat.log 2 sessions[a₁.2.1.cur].k = j ∧ a₁.2.1.used j < B j then
          (a₁.1 + (multiSingleStep R hSV a₁.2 (fun i => ω (a₁.1 + i))).1,
            (multiSingleStep R hSV a₁.2 (fun i => ω (a₁.1 + i))).2)
        else (a₁.1, true, a₁.2)
      else (a₁.1, true, a₁.2)).1 = q at hfst
      split_ifs at hfst <;> simp only at hfst <;> omega
    have hdet₁ := advanceNonJ_prefix_det R hSV B j B_tot st (ω := ω) (ω' := ω')
      (q := a₁.1) (x := a₁.2) rfl (fun i hi => heq i (by omega))
    injection hdet₁ with ha₁_eq
    have ha1_q : (advanceNonJ R hSV B j B_tot st ω').1 = a₁.1 := congrArg Prod.fst ha₁_eq
    have ha1_st : (advanceNonJ R hSV B j B_tot st ω').2 = a₁.2 := congrArg Prod.snd ha₁_eq
    by_cases hlt : a₁.2.1.cur < sessions.length
    · by_cases hcond : Nat.log 2 sessions[a₁.2.1.cur].k = j ∧ a₁.2.1.used j < B j
      · dsimp only at hstep
        have ha1_def : advanceNonJ R hSV B j B_tot st ω = a₁ := rfl
        rw [ha1_def] at hstep
        simp only [hlt, ↓reduceDIte, hcond.1, hcond.2, and_self, ↓reduceIte] at hstep
        set m := multiSingleStep R hSV a₁.2 (fun i => ω (a₁.1 + i))
        have hq_sum : a₁.1 + m.1 = q := congrArg Prod.fst hstep
        have hdet₂ := multiSingleStep_prefix_det R hSV a₁.2
          (ω := fun i => ω (a₁.1 + i)) (ω' := fun i => ω' (a₁.1 + i))
          (q := m.1) (x := m.2) rfl (fun i hi => heq (a₁.1 + i) (by omega))
        injection hdet₂ with hm_eq
        apply congrArg some
        dsimp only
        rw [ha1_q, ha1_st]
        simp only [hlt, ↓reduceDIte, hcond.1, hcond.2, and_self, ↓reduceIte, hm_eq]
        exact hstep
      · dsimp only at hstep
        have ha1_def : advanceNonJ R hSV B j B_tot st ω = a₁ := rfl
        rw [ha1_def] at hstep
        simp only [hlt, ↓reduceDIte, hcond, ↓reduceIte] at hstep
        apply congrArg some
        dsimp only
        rw [ha1_q, ha1_st]
        simp only [hlt, ↓reduceDIte, hcond, ↓reduceIte]
        exact hstep
    · dsimp only at hstep
      have ha1_def : advanceNonJ R hSV B j B_tot st ω = a₁ := rfl
      rw [ha1_def] at hstep
      simp only [hlt, ↓reduceDIte] at hstep
      apply congrArg some
      dsimp only
      rw [ha1_q, ha1_st]
      simp only [hlt, ↓reduceDIte]
      exact hstep

/-- Every step of `bucketMachine j` fails with probability at most
`min (1 / 8) (H56.C_fail / (2 ^ j) ^ 7)` by `coins_fresh_bits_shift`. -/
theorem bucketMachine_fail_prob {w J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w H56.C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ)
    (st : ValidMultiState w isPriv sessions) :
    coins {ω | ((bucketMachine R hSV B j).step st ω).2.1 = false} ≤
      min ((8 : ENNReal)⁻¹) ((H56.C_fail : ENNReal) / ((2 : ENNReal) ^ j) ^ 7) := by
  set B_tot := ∑ b ∈ Finset.range (J + 1), B b
  let τ : (ℕ → Bool) → Option (ℕ × ValidMultiState w isPriv sessions) :=
    fun ω => some (advanceNonJ R hSV B j B_tot st ω)
  have hτ : PrefixDetermined τ := advanceNonJ_prefix_det R hSV B j B_tot st
  let F : ℕ → ValidMultiState w isPriv sessions → Set (ℕ → Bool) := fun _ st₁ =>
    if hlt : st₁.1.cur < sessions.length then
      if Nat.log 2 sessions[st₁.1.cur].k = j ∧ st₁.1.used j < B j then
        {ω' | (multiSingleStep R hSV st₁ ω').2.1 = false}
      else ∅
    else ∅
  have hsub : {ω | ((bucketMachine R hSV B j).step st ω).2.1 = false} ⊆
      {ω | ∃ q st₁, τ ω = some (q, st₁) ∧ (fun i => ω (q + i)) ∈ F q st₁} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, bucketMachine] at hω
    refine ⟨(advanceNonJ R hSV B j B_tot st ω).1, (advanceNonJ R hSV B j B_tot st ω).2, rfl, ?_⟩
    dsimp only [F]
    split_ifs at hω ⊢ with hlt hcond
    · exact hω
  refine (measure_mono hsub).trans (coins_fresh_bits_shift τ hτ F ?_)
  intro ω q st₁ _
  dsimp only [F]
  split_ifs with hlt hcond
  · exact multiSingleStep_fail_prob R H56 hSV st₁ hlt hcond.1
  · rw [measure_empty]; exact bot_le
  · rw [measure_empty]; exact bot_le

/-- Coupling between `multiBudgeted` and `bucketMachine j`: whenever `multiBudgeted` stops because
bucket `j` exhausted its budget `B j`, `(bucketMachine j).successes (B j - st.1.used j) st ω` is
strictly less than `remPhasesInBucket sessions j st.1`. -/
theorem bucketMachine_tracks_multiBudgeted {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) (j : ℕ) :
    ∀ (rem : ℕ) (st : ValidMultiState w isPriv sessions) (ω : ℕ → Bool),
      remBudget J B st.1.used = rem →
      (∀ b ≤ J, st.1.used b ≤ B b) →
      ∀ (fuel : ℕ), rem ≤ fuel →
        (h_end : (multiBudgeted R hSV B fuel st ω).2.1.cur < sessions.length) →
        Nat.log 2 sessions[(multiBudgeted R hSV B fuel st ω).2.1.cur].k = j →
        (multiBudgeted R hSV B fuel st ω).2.1.used j = B j →
        (bucketMachine R hSV B j).successes (B j - st.1.used j) st ω <
          remPhasesInBucket sessions j st.1 := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | ind rem ih =>
    intro st ω hrem hle fuel hfuel h_end hb_end hused_end
    set B_tot := ∑ b ∈ Finset.range (J + 1), B b
    have hrem_le_Btot : remBudget J B st.1.used ≤ B_tot :=
      Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    -- Case split on whether `st` is active and in bucket `j` or not.
    by_cases hlt : st.1.cur < sessions.length
    · have hbJ := hSV.hBucket st.1.cur hlt
      by_cases hbj : Nat.log 2 sessions[st.1.cur].k = j
      · -- Active session is already in bucket `j`!
        by_cases hblt : st.1.used j < B j
        · -- Both `multiBudgeted` and `bucketMachine j` take one step in bucket `j`.
          have hjJ : j ≤ J := by rw [← hbj]; exact hbJ
          have hfuel_pos : 1 ≤ fuel := by
            have hmem : j ∈ Finset.range (J + 1) := Finset.mem_range.mpr (by omega)
            have := Finset.single_le_sum (f := fun x => B x - st.1.used x)
              (fun _ _ => Nat.zero_le _) hmem
            unfold remBudget at hrem; omega
          cases fuel with
          | zero => omega
          | succ fuel' =>
          have hmb_eq : (multiBudgeted R hSV B (fuel' + 1) st ω).2 =
              (multiBudgeted R hSV B fuel' (multiSingleStep R hSV st ω).2.2
                (fun i => ω ((multiSingleStep R hSV st ω).1 + i))).2 := by
            simp only [multiBudgeted, hlt, ↓reduceDIte, hbj, hblt, ↓reduceIte]
          have hadv0 : advanceNonJ R hSV B j B_tot st ω = (0, st) := by
            cases hB : B_tot with
            | zero => rfl
            | succ B' =>
              simp only [advanceNonJ, hlt, ↓reduceDIte]
              have hnot : ¬ (Nat.log 2 sessions[st.1.cur].k ≠ j ∧
                  st.1.used (Nat.log 2 sessions[st.1.cur].k) <
                    B (Nat.log 2 sessions[st.1.cur].k)) := fun ⟨hne, _⟩ => hne hbj
              simp [hnot]
          have hstep_eq : (bucketMachine R hSV B j).step st ω = multiSingleStep R hSV st ω := by
            dsimp only [bucketMachine]
            rw [hadv0]; dsimp only
            simp only [hlt, ↓reduceDIte, hbj, hblt, and_self, ↓reduceIte, zero_add]
          have hprops := multiSingleStep_props R hSV st hlt ω
          set m := multiSingleStep R hSV st ω
          set st' := m.2.2
          have hused_j' : st'.1.used j = st.1.used j + 1 := by
            rw [hprops.1, hbj, Function.update_self]
          have hrem' : remBudget J B st'.1.used + 1 = rem := by
            rw [hprops.1, ← hrem]
            exact remBudget_update_lt (B := B) (used := st.1.used) hbJ (hbj ▸ hblt)
          have hle' : ∀ x ≤ J, st'.1.used x ≤ B x := by
            intro x hx; rw [hprops.1]
            by_cases hxb : x = Nat.log 2 sessions[st.1.cur].k
            · subst hxb; simp only [Function.update_self]; rw [hbj]; omega
            · rw [Function.update_of_ne hxb]; exact hle x hx
          have h_end' : (multiBudgeted R hSV B fuel' st' (fun i => ω (m.1 + i))).2.1.cur <
              sessions.length := by rw [← hmb_eq]; exact h_end
          have hb_end' : Nat.log 2 sessions[(multiBudgeted R hSV B fuel' st'
              (fun i => ω (m.1 + i))).2.1.cur].k = j := by
            have hcur_eq : (multiBudgeted R hSV B (fuel' + 1) st ω).2.1.cur =
                (multiBudgeted R hSV B fuel' st' (fun i => ω (m.1 + i))).2.1.cur :=
              congrArg (fun x => x.1.cur) hmb_eq
            simpa [hcur_eq] using hb_end
          have hused_end' : (multiBudgeted R hSV B fuel' st'
              (fun i => ω (m.1 + i))).2.1.used j = B j := by rw [← hmb_eq]; exact hused_end
          have hih := ih (remBudget J B st'.1.used) (by omega) st' (fun i => ω (m.1 + i)) rfl hle'
            fuel' (by omega) h_end' hb_end' hused_end'
          have hsucc_eq : B j - st.1.used j = (B j - st'.1.used j) + 1 := by omega
          unfold AdaptiveAttempts.successes at hih ⊢
          rw [hsucc_eq, AdaptiveAttempts.run, hstep_eq]
          change (B j - st'.1.used j + 1) -
            (((bucketMachine R hSV B j).run (B j - st'.1.used j) st' (fun i => ω (m.1 + i))).2 +
              if m.2.1 = true then 0 else 1) < remPhasesInBucket sessions j st.1
          have hfle := (bucketMachine R hSV B j).run_fails_le (B j - st'.1.used j) st'
            (fun i => ω (m.1 + i))
          cases hok : m.2.1 with
          | true =>
            have hdec : remPhasesInBucket sessions j st'.1 + 1 ≤
                remPhasesInBucket sessions j st.1 := by
              have h1 := hprops.2.2.1 hok; rw [hbj] at h1; exact h1
            simp only [↓reduceIte, add_zero]; omega
          | false =>
            have hmono : remPhasesInBucket sessions j st'.1 ≤
                remPhasesInBucket sessions j st.1 := by
              have h1 := hprops.2.2.2; rw [hbj] at h1; exact h1
            simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · -- `st.1.used j = B j`, so `B j - st.1.used j = 0` and `remPhasesInBucket ≥ 1`.
          have h0 : B j - st.1.used j = 0 := by omega
          rw [h0]
          simp only [AdaptiveAttempts.successes, AdaptiveAttempts.run, Nat.sub_zero]
          exact Nat.lt_of_lt_of_le Nat.zero_lt_one
            (remPhasesInBucket_pos_of_active st.2 hlt (hSV.hValid st.1.cur hlt).hParams.1 hbj)
      · -- Active session is in bucket `b ≠ j`!
        by_cases hblt : st.1.used (Nat.log 2 sessions[st.1.cur].k) <
            B (Nat.log 2 sessions[st.1.cur].k)
        · -- Both `multiBudgeted` and `advanceNonJ` take the same non-`j` step!
          have hrem_pos : 1 ≤ remBudget J B st.1.used := by
            have hmem : Nat.log 2 sessions[st.1.cur].k ∈ Finset.range (J + 1) :=
              Finset.mem_range.mpr (by omega)
            have := Finset.single_le_sum (f := fun x => B x - st.1.used x)
              (fun _ _ => Nat.zero_le _) hmem
            unfold remBudget; omega
          have hfuel_pos : 1 ≤ fuel := by omega
          cases fuel with
          | zero => omega
          | succ fuel' =>
          have hBtot_pos : 1 ≤ B_tot := by omega
          obtain ⟨B', hB'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : B_tot ≠ 0)
          have hmb_eq : (multiBudgeted R hSV B (fuel' + 1) st ω).2 =
              (multiBudgeted R hSV B fuel' (multiSingleStep R hSV st ω).2.2
                (fun i => ω ((multiSingleStep R hSV st ω).1 + i))).2 := by
            simp only [multiBudgeted, hlt, ↓reduceDIte, hblt, ↓reduceIte]
          have hprops := multiSingleStep_props R hSV st hlt ω
          set m := multiSingleStep R hSV st ω
          set st' := m.2.2
          have hrem' : remBudget J B st'.1.used + 1 = rem := by
            rw [hprops.1, ← hrem]
            exact remBudget_update_lt (B := B) (used := st.1.used) hbJ hblt
          have hused_j' : st'.1.used j = st.1.used j := by
            rw [hprops.1, Function.update_of_ne (Ne.symm hbj)]
          have hrem_ph' : remPhasesInBucket sessions j st'.1 = remPhasesInBucket sessions j st.1 :=
            hprops.2.1 j (Ne.symm hbj)
          have hle' : ∀ x ≤ J, st'.1.used x ≤ B x := by
            intro x hx; rw [hprops.1]
            by_cases hxb : x = Nat.log 2 sessions[st.1.cur].k
            · subst hxb; simp only [Function.update_self]; omega
            · rw [Function.update_of_ne hxb]; exact hle x hx
          have hadv_step : advanceNonJ R hSV B j B_tot st ω =
              let (q', st_a) := advanceNonJ R hSV B j B_tot st' (fun i => ω (m.1 + i))
              (m.1 + q', st_a) := by
            conv_lhs => rw [hB', advanceNonJ]
            simp only [hlt, ↓reduceDIte, hbj, hblt, ne_eq, not_false_eq_true, and_self, ↓reduceIte]
            have heq_f := advanceNonJ_eq_of_ge R hSV B j B' B_tot st' (fun i => ω (m.1 + i))
              (by omega) (by omega)
            rw [heq_f]
          have h_end' : (multiBudgeted R hSV B fuel' st' (fun i => ω (m.1 + i))).2.1.cur <
              sessions.length := by rw [← hmb_eq]; exact h_end
          have hb_end' : Nat.log 2 sessions[(multiBudgeted R hSV B fuel' st'
              (fun i => ω (m.1 + i))).2.1.cur].k = j := by
            have hcur_eq : (multiBudgeted R hSV B (fuel' + 1) st ω).2.1.cur =
                (multiBudgeted R hSV B fuel' st' (fun i => ω (m.1 + i))).2.1.cur :=
              congrArg (fun x => x.1.cur) hmb_eq
            simpa [hcur_eq] using hb_end
          have hused_end' : (multiBudgeted R hSV B fuel' st'
              (fun i => ω (m.1 + i))).2.1.used j = B j := by rw [← hmb_eq]; exact hused_end
          have hih := ih (remBudget J B st'.1.used) (by omega) st' (fun i => ω (m.1 + i)) rfl hle'
            fuel' (by omega) h_end' hb_end' hused_end'
          rw [hused_j', hrem_ph'] at hih
          -- Show `(bucketMachine j).run (B j - st.1.used j) st ω` has the same fail count as from `st'`.
          by_cases hr0 : B j - st.1.used j = 0
          · rw [hr0] at hih ⊢; exact hih
          · obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero hr0
            rw [hr'] at hih ⊢
            unfold AdaptiveAttempts.successes at hih ⊢
            -- First step of `bucketMachine j` from `st` = first step from `st'` with `m.1` prepended!
            have hstep_rel :
                (bucketMachine R hSV B j).step st ω =
                  let (q2, ok2, st2) := (bucketMachine R hSV B j).step st' (fun i => ω (m.1 + i))
                  (m.1 + q2, ok2, st2) := by
              dsimp only [bucketMachine]
              rw [hadv_step]; dsimp only
              split_ifs with h1 h2
              · have hsh2 : (fun i => ω (m.1 + (advanceNonJ R hSV B j B_tot st'
                    (fun i => ω (m.1 + i))).1 + i)) =
                    (fun i => ω (m.1 + ((advanceNonJ R hSV B j B_tot st'
                      (fun i => ω (m.1 + i))).1 + i))) := by ext i; congr 1; omega
                rw [hsh2, Nat.add_assoc]
              · rfl
              · rfl
            have hrun_eq : ((bucketMachine R hSV B j).run (r' + 1) st ω).2 =
                ((bucketMachine R hSV B j).run (r' + 1) st' (fun i => ω (m.1 + i))).2 := by
              simp only [AdaptiveAttempts.run, hstep_rel]
              congr 1
              have hshift : (fun i => ω (m.1 + ((bucketMachine R hSV B j).step st'
                  (fun k => ω (m.1 + k))).1 + i)) =
                  (fun i => ω (m.1 + (((bucketMachine R hSV B j).step st'
                    (fun k => ω (m.1 + k))).1 + i))) := by
                ext i; congr 1; omega
              rw [hshift]
            rw [hrun_eq]; exact hih
        · -- `st.1.used b ≥ B b`: `multiBudgeted` stopped at `st`, contradicting `b ≠ j`!
          have hmb_stop : (multiBudgeted R hSV B fuel st ω).2 = st := by
            cases fuel with
            | zero => rfl
            | succ fuel' =>
              simp only [multiBudgeted, hlt, ↓reduceDIte, hblt, ↓reduceIte]
          have : Nat.log 2 sessions[st.1.cur].k = j := by
            generalize hres : (multiBudgeted R hSV B fuel st ω).2 = stE at h_end hb_end hmb_stop
            subst hmb_stop; exact hb_end
          exact absurd this hbj
    · -- `st.1.cur = sessions.length`: `multiBudgeted` stopped at `st`, contradicting `h_end`!
      have hmb_stop : (multiBudgeted R hSV B fuel st ω).2 = st := by
        cases fuel with
        | zero => rfl
        | succ fuel' => simp only [multiBudgeted, hlt, ↓reduceDIte]
      rw [hmb_stop] at h_end
      exact absurd h_end hlt

/-- **Multi-session failure probability union bound**: the probability that `multiBudgeted` fails to
finish all sessions within per-bucket budgets `B` is bounded by the sum over buckets `0 .. J` of
`coins {ω | (bucketMachine j).successes (B j) st₀ ω < bucketPhases sessions j}`. -/
theorem multiBudgeted_fail_prob_le {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ)
    {mem₀ : ℕ → ℕ}
    (hZ0 : ∀ i (hi : i < sessions.length), RDictZeroIn w sessions[i].D sessions[i].k isPriv mem₀)
    (hmem0 : ∀ a, mem₀ a < 2 ^ w) :
    let st₀ := initMultiState R hSV hZ0 hmem0
    let B_tot := ∑ j ∈ Finset.range (J + 1), B j
    coins {ω | (multiBudgeted R hSV B B_tot st₀ ω).2.1.cur ≠ sessions.length} ≤
      ∑ j ∈ Finset.range (J + 1),
        coins {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} := by
  intro st₀ B_tot
  have hst0_used : ∀ j, st₀.1.used j = 0 := by
    intro j; unfold st₀ initMultiState; split_ifs <;> rfl
  have hrem0 : remBudget J B st₀.1.used = B_tot := by
    unfold remBudget B_tot
    refine Finset.sum_congr rfl fun j _ => by rw [hst0_used j, Nat.sub_zero]
  have hph0 : ∀ j, remPhasesInBucket sessions j st₀.1 = bucketPhases sessions j := by
    intro j
    unfold st₀ initMultiState
    by_cases h0 : 0 < sessions.length
    · simp only [h0, ↓reduceDIte]
      exact remPhasesInBucket_init rfl (fun _ => rfl)
    · simp only [h0, ↓reduceDIte]
      have hnil : sessions = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp [remPhasesInBucket, bucketPhases]
  have hsub : {ω | (multiBudgeted R hSV B B_tot st₀ ω).2.1.cur ≠ sessions.length} ⊆
      ⋃ j ∈ Finset.range (J + 1),
        {ω | (bucketMachine R hSV B j).successes (B j) st₀ ω < bucketPhases sessions j} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω
    have hstop := multiBudgeted_stop R hSV B B_tot st₀ ω
      (fun j _ => by rw [hst0_used j]; exact Nat.zero_le _) hrem0.le
    rcases hstop.2 with hdone | ⟨hlt, hused_eq⟩
    · exact absurd hdone hω
    · set j := Nat.log 2 sessions[(multiBudgeted R hSV B B_tot st₀ ω).2.1.cur].k
      have hjJ : j ≤ J := hSV.hBucket _ hlt
      refine Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_succ_of_le hjJ)) ?_
      simp only [Set.mem_ofPred_eq]
      have htrk := bucketMachine_tracks_multiBudgeted R hSV B j B_tot st₀ ω hrem0
        (fun b _ => by rw [hst0_used b]; exact Nat.zero_le _) B_tot le_rfl hlt rfl hused_eq
      rwa [hst0_used j, Nat.sub_zero, hph0 j] at htrk
  exact (measure_mono hsub).trans (measure_biUnion_finset_le _ _)

/-! ### 5. Stitching a completed `multiBudgeted` run into `ExecDictSeq` -/

/-- Helper: whenever `multiBudgeted` finishes (`st_end.cur = sessions.length`), it yields an
`AttemptTrace` for the active session `st.cur` plus an `ExecDictSeq` for all subsequent sessions
`sessions.drop (st.cur + 1)`, with combined cost bounded by the bucket budget actually consumed. -/
private theorem multiBudgeted_stitch_aux {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ) :
    ∀ (fuel : ℕ) (st : ValidMultiState w isPriv sessions) (pos : ℕ) (ω : ℕ → Bool),
      (multiBudgeted R hSV B fuel st (fun i => ω (pos + i))).2.1.cur = sessions.length →
      (∀ j ≤ J, st.1.used j ≤ (multiBudgeted R hSV B fuel st (fun i => ω (pos + i))).2.1.used j) ∧
      (∀ (hlt : st.1.cur < sessions.length) (ds_next : Vizing.Dict.DictState),
        ∃ (n : ℕ) (mem_cur : ℕ → ℕ) (pos_cur c_cur c_rest : ℕ),
          AttemptTrace R isPriv sessions[st.1.cur] ω n st.1.mode st.1.mem pos
            mem_cur pos_cur c_cur ∧
          ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds_next
            (encodeSessions dp (sessions.drop (st.1.cur + 1)))
            mem_cur pos_cur
            (multiBudgeted R hSV B fuel st (fun i => ω (pos + i))).2.1.mem
            (pos + (multiBudgeted R hSV B fuel st (fun i => ω (pos + i))).1) c_rest ∧
          c_cur + c_rest ≤ rdictAttemptCostK R.B *
            ∑ j ∈ Finset.range (J + 1),
              ((multiBudgeted R hSV B fuel st (fun i => ω (pos + i))).2.1.used j - st.1.used j) *
                2 ^ (j + 1)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro st pos ω hdone
    dsimp only [multiBudgeted] at hdone ⊢
    exact ⟨fun _ _ => le_rfl, fun hlt _ => absurd hdone (by omega)⟩
  | succ fuel ih =>
    intro st pos ω hdone
    by_cases hlt : st.1.cur < sessions.length
    · have hbJ : Nat.log 2 sessions[st.1.cur].k ≤ J := hSV.hBucket st.1.cur hlt
      by_cases hblt : st.1.used (Nat.log 2 sessions[st.1.cur].k) <
          B (Nat.log 2 sessions[st.1.cur].k)
      · have hmb_unfold : multiBudgeted R hSV B (fuel + 1) st (fun i => ω (pos + i)) =
            let m := multiSingleStep R hSV st (fun i => ω (pos + i))
            let r := multiBudgeted R hSV B fuel m.2.2 (fun i => ω ((pos + m.1) + i))
            (m.1 + r.1, r.2) := by
          simp only [multiBudgeted, hlt, ↓reduceDIte, hblt, ↓reduceIte]
          have hsh : (fun i => ω (pos + ((multiSingleStep R hSV st (fun i => ω (pos + i))).1 + i))) =
              (fun i => ω (pos + (multiSingleStep R hSV st (fun i => ω (pos + i))).1 + i)) := by
            ext i; congr 1; omega
          rw [hsh]
        rw [hmb_unfold] at hdone ⊢
        dsimp only at hdone ⊢
        set m := multiSingleStep R hSV st (fun i => ω (pos + i))
        set st₁ := m.2.2
        set r := multiBudgeted R hSV B fuel st₁ (fun i => ω ((pos + m.1) + i))
        have hprops := multiSingleStep_props R hSV st hlt (fun i => ω (pos + i))
        obtain ⟨hused_ih, hstitch_ih⟩ := ih st₁ (pos + m.1) ω hdone
        have hused_le : ∀ j ≤ J, st.1.used j ≤ r.2.1.used j := by
          intro j hj
          have h1 : st₁.1.used j ≤ r.2.1.used j := hused_ih j hj
          rw [hprops.1] at h1
          by_cases hjb : j = Nat.log 2 sessions[st.1.cur].k
          · subst hjb; rw [Function.update_self] at h1; omega
          · rw [Function.update_of_ne hjb] at h1; exact h1
        -- Show bucket-cost increment from `st` to `st₁` is `2 ^ (b + 1)`.
        have hsum_step :
            2 ^ (Nat.log 2 sessions[st.1.cur].k + 1) +
              ∑ j ∈ Finset.range (J + 1), (r.2.1.used j - st₁.1.used j) * 2 ^ (j + 1) =
            ∑ j ∈ Finset.range (J + 1), (r.2.1.used j - st.1.used j) * 2 ^ (j + 1) := by
          have hmem : Nat.log 2 sessions[st.1.cur].k ∈ Finset.range (J + 1) :=
            Finset.mem_range.mpr (by omega)
          rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
          have hrest : ∑ x ∈ (Finset.range (J + 1)).erase (Nat.log 2 sessions[st.1.cur].k),
                (r.2.1.used x - st₁.1.used x) * 2 ^ (x + 1) =
              ∑ x ∈ (Finset.range (J + 1)).erase (Nat.log 2 sessions[st.1.cur].k),
                (r.2.1.used x - st.1.used x) * 2 ^ (x + 1) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [hprops.1, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          rw [hrest]
          have hbu : st₁.1.used (Nat.log 2 sessions[st.1.cur].k) =
              st.1.used (Nat.log 2 sessions[st.1.cur].k) + 1 := by
            rw [hprops.1, Function.update_self]
          have hbu_le : st₁.1.used (Nat.log 2 sessions[st.1.cur].k) ≤
              r.2.1.used (Nat.log 2 sessions[st.1.cur].k) := hused_ih _ hbJ
          have hdiff : r.2.1.used (Nat.log 2 sessions[st.1.cur].k) -
              st.1.used (Nat.log 2 sessions[st.1.cur].k) =
              1 + (r.2.1.used (Nat.log 2 sessions[st.1.cur].k) -
                st₁.1.used (Nat.log 2 sessions[st.1.cur].k)) := by omega
          rw [hdiff, add_mul, one_mul]; ring
        let stS : ValidSessState w isPriv sessions[st.1.cur] :=
          ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩
        obtain ⟨c1, hrun1, hc1, _, _, hpres1⟩ :=
          rdictAttemptStep_spec R (hSV.hValid st.1.cur hlt) stS (fun i => ω (pos + i))
        have hrun1_sh : RAttemptRun R isPriv sessions[st.1.cur] ω st.1.mode st.1.mem pos
            (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
              ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.1
            (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
              ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.1
            (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
              ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.2
            (pos + (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
              ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).1) c1 :=
          hrun1.shift_pos (shift := pos)
        have hk_lt_pow : sessions[st.1.cur].k + 1 ≤ 2 ^ (Nat.log 2 sessions[st.1.cur].k + 1) :=
          Nat.lt_pow_succ_log_self (by norm_num) sessions[st.1.cur].k
        have hc1_pow : c1 ≤ rdictAttemptCostK R.B * 2 ^ (Nat.log 2 sessions[st.1.cur].k + 1) :=
          hc1.trans (Nat.mul_le_mul_left _ hk_lt_pow)
        refine ⟨hused_le, fun _ ds_next => ?_⟩
        -- Case split on whether `rdictAttemptStep` reached `.done` or stayed in session `st.cur`.
        by_cases hdoneS : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.1 = .done
        · have hm1 : m.1 = (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
              ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).1 := by
            dsimp only [m]; unfold multiSingleStep; simp only [hlt, ↓reduceDIte, hdoneS]
            split_ifs <;> rfl
          rw [← hm1] at hrun1_sh
          set mem_after := (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
            ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.2
          have htr1 : AttemptTrace R isPriv sessions[st.1.cur] ω 1 st.1.mode st.1.mem pos
              mem_after (pos + m.1) c1 := by
            rw [hdoneS] at hrun1_sh
            simpa using AttemptTrace.step hrun1_sh AttemptTrace.done
          by_cases hnxt : st.1.cur + 1 < sessions.length
          · -- Next session `st.cur + 1` was initialized via `setupSessionMem`!
            have hst1_eq : st₁.1.cur = st.1.cur + 1 ∧ st₁.1.mode = .initWait := by
              dsimp only [st₁, m]; unfold multiSingleStep
              simp only [hlt, ↓reduceDIte, hdoneS, hnxt, and_self]
            have hDoneS : DoneInv w isPriv sessions[st.1.cur] mem_after := by
              have hsi := (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
                ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.2
              have hpair : (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
                  ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1 =
                  (.done, mem_after) := Prod.ext hdoneS rfl
              rw [hpair] at hsi; exact hsi
            have hZall := future_zeroIn_after_done hSV st.2 hlt hDoneS hpres1
            have hZnxt := hZall (st.1.cur + 1) hnxt (by omega)
            have hst1_mem : st₁.1.mem = (setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) hZnxt).1 := by
              dsimp only [st₁, m]; unfold multiSingleStep
              simp only [hlt, ↓reduceDIte, hdoneS, hnxt]
            obtain ⟨oS, stS_setup, cS_setup, hsetup, hmemS, _⟩ :=
              (setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) hZnxt).2.2.1 (pos + m.1) ω
            have hlt1 : st₁.1.cur < sessions.length := by omega
            let ds_after_nxt := if sessions[st.1.cur + 1].hasClear then Vizing.Dict.DictState.empty
              else dictEvalPrefix Vizing.Dict.DictState.empty sessions[st.1.cur + 1].ops
            obtain ⟨n_nxt, mem_nxt, pos_nxt, c_nxt, c_tail, htr_nxt, hex_tail, hcost_ih⟩ :=
              hstitch_ih hlt1 ds_after_nxt
            have htr_nxt' : AttemptTrace R isPriv sessions[st.1.cur + 1] ω n_nxt
                .initWait (setupSessionMem R (hSV.hValid (st.1.cur + 1) hnxt) hZnxt).1
                (pos + m.1) mem_nxt pos_nxt c_nxt := by
              rcases hst1_eq with ⟨hcur1, hmode1⟩
              have htr_c : AttemptTrace R isPriv sessions[st.1.cur + 1] ω n_nxt
                  st₁.1.mode st₁.1.mem (pos + m.1) mem_nxt pos_nxt c_nxt := by
                simpa [hcur1] using htr_nxt
              rwa [hmode1, hst1_mem] at htr_c
            obtain ⟨cReal_nxt, hex_nxt, hcReal_nxt⟩ :=
              stitchSession_execDictSeq R (hSV.hValid (st.1.cur + 1) hnxt)
                (ds₀ := ds_next) hZnxt hsetup hmemS htr_nxt'
            have hex_drop : ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds_next
                (encodeSessions dp (sessions.drop (st.1.cur + 1)))
                mem_after (pos + m.1) r.2.1.mem (pos + (m.1 + r.1)) (cReal_nxt + c_tail) := by
              have hdrop_eq : encodeSessions dp (sessions.drop (st.1.cur + 1)) =
                  sessions[st.1.cur + 1].encodeOps dp ++
                    encodeSessions dp (sessions.drop (st.1.cur + 2)) := by
                unfold encodeSessions
                rw [List.drop_eq_getElem_cons hnxt, List.flatMap_cons]
              rw [hdrop_eq, ← Nat.add_assoc]
              have hrunSeq := rdictPlainModel_session_runSeq R.hDistinct
                (hSV.hValid (st.1.cur + 1) hnxt).hOps ds_next
              refine execDictSeq_append hex_nxt hrunSeq ?_
              rcases hst1_eq with ⟨hcur1, _⟩
              simpa [hcur1, ds_after_nxt] using hex_tail
            refine ⟨1, mem_after, pos + m.1, c1, cReal_nxt + c_tail, htr1, hex_drop, ?_⟩
            change c_nxt + c_tail ≤ rdictAttemptCostK R.B *
              ∑ j ∈ Finset.range (J + 1), (r.2.1.used j - st₁.1.used j) * 2 ^ (j + 1) at hcost_ih
            rw [← hsum_step, mul_add]
            omega
          · -- `st.cur + 1 = sessions.length`: no more sessions!
            have hst1_done : st₁.1.cur = sessions.length ∧ st₁.1.mem = mem_after := by
              dsimp only [st₁, m]; unfold multiSingleStep
              simp only [hlt, ↓reduceDIte, hdoneS, hnxt]; exact ⟨trivial, rfl⟩
            have hr_zero : r = (0, st₁) := by
              dsimp only [r]
              cases fuel with
              | zero => rfl
              | succ f' => simp [multiBudgeted, hst1_done.1]
            have hdrop_nil : encodeSessions dp (sessions.drop (st.1.cur + 1)) = [] := by
              unfold encodeSessions; rw [List.drop_eq_nil_of_le (by omega)]; rfl
            have hr1 : r.1 = 0 := congrArg Prod.fst hr_zero
            have hrm : r.2.1.mem = mem_after := by
              rw [show r.2 = st₁ from congrArg Prod.snd hr_zero, hst1_done.2]
            rw [hdrop_nil, hr1, hrm, Nat.add_zero]
            refine ⟨1, mem_after, pos + m.1, c1, 0, htr1, .nil _ _ _, ?_⟩
            rw [← hsum_step, mul_add]; omega
        · -- `rdictAttemptStep` did not reach `.done`: `st₁.cur = st.cur`!
          have hst1_eq : m.1 = (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
                ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).1 ∧
              st₁.1.cur = st.1.cur ∧
              st₁.1.mode = (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
                ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.1 ∧
              st₁.1.mem = (rdictAttemptStep R (hSV.hValid st.1.cur hlt)
                ⟨(st.1.mode, st.1.mem), (st.2.2.1 hlt).2⟩ (fun i => ω (pos + i))).2.2.1.2 := by
            dsimp only [st₁, m]; unfold multiSingleStep
            simp only [hlt, ↓reduceDIte, hdoneS, and_self]
          rcases hst1_eq with ⟨hm1, hcur1, hmode1, hmem1⟩
          rw [← hm1, ← hmode1, ← hmem1] at hrun1_sh
          obtain ⟨n', mem_cur, pos_cur, c_cur', c_rest, htr', hex', hcost_ih⟩ :=
            hstitch_ih (hcur1.symm ▸ hlt) ds_next
          have htr_cast : AttemptTrace R isPriv sessions[st.1.cur] ω n' st₁.1.mode st₁.1.mem
              (pos + m.1) mem_cur pos_cur c_cur' := by simpa [hcur1] using htr'
          have hex_cast : ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds_next
              (encodeSessions dp (sessions.drop (st.1.cur + 1)))
              mem_cur pos_cur r.2.1.mem (pos + (m.1 + r.1)) c_rest := by
            rw [← Nat.add_assoc]; simpa [hcur1] using hex'
          refine ⟨n' + 1, mem_cur, pos_cur, c1 + c_cur', c_rest,
            AttemptTrace.step hrun1_sh htr_cast, hex_cast, ?_⟩
          change c_cur' + c_rest ≤ rdictAttemptCostK R.B *
            ∑ j ∈ Finset.range (J + 1), (r.2.1.used j - st₁.1.used j) * 2 ^ (j + 1) at hcost_ih
          rw [← hsum_step, mul_add]; omega
      · -- `st.1.used b ≥ B b`: stopped at `st`, contradicting `hdone`!
        simp only [multiBudgeted, hlt, ↓reduceDIte, hblt, ↓reduceIte] at hdone
        exact absurd hdone (by omega)
    · -- Already done (`st.1.cur = sessions.length`).
      simp only [multiBudgeted, hlt, ↓reduceDIte]
      exact ⟨fun _ _ => le_rfl, fun hlt' _ => False.elim hlt'⟩

/-- **Complete multi-session stitching theorem (`multiBudgeted_to_execDictSeq`)**:
Whenever `multiBudgeted R hSV B B_tot st₀ ω` finishes all sessions (`cur = sessions.length`),
there exist `(mem', pos', cReal)` satisfying `ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds₀
(encodeSessions dp sessions) mem₀ 0 mem' pos' cReal` with
`cReal ≤ rdictAttemptCostK R.B * ∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1)`. -/
theorem multiBudgeted_to_execDictSeq {w C_fail J : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp) {isPriv : ℕ → Bool} {sessions : List RDictSession}
    (hSV : SessionsValid w C_fail J isPriv sessions) (B : ℕ → ℕ)
    {mem₀ : ℕ → ℕ}
    (hZ0 : ∀ i (hi : i < sessions.length), RDictZeroIn w sessions[i].D sessions[i].k isPriv mem₀)
    (hmem0 : ∀ a, mem₀ a < 2 ^ w) (ds₀ : Vizing.Dict.DictState) (ω : ℕ → Bool)
    (hdone : (multiBudgeted R hSV B (∑ j ∈ Finset.range (J + 1), B j)
      (initMultiState R hSV hZ0 hmem0) ω).2.1.cur = sessions.length) :
    ∃ mem' pos' cReal,
      ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds₀ (encodeSessions dp sessions)
        mem₀ 0 mem' pos' cReal ∧
      cReal ≤ rdictAttemptCostK R.B * ∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1) := by
  set B_tot := ∑ j ∈ Finset.range (J + 1), B j
  set st₀ := initMultiState R hSV hZ0 hmem0
  by_cases h0 : 0 < sessions.length
  · have hst0_eq : st₀.1.cur = 0 ∧ st₀.1.mode = .initWait ∧
        st₀.1.mem = (setupSessionMem R (hSV.hValid 0 h0) (hZ0 0 h0)).1 ∧
        st₀.1.used = fun _ => 0 := by
      simp [st₀, initMultiState, h0]
    have hrem0 : remBudget J B st₀.1.used = B_tot := by
      unfold remBudget B_tot; rw [hst0_eq.2.2.2]; simp
    have hstop := multiBudgeted_stop R hSV B B_tot st₀ ω
      (fun j _ => by rw [hst0_eq.2.2.2]; exact Nat.zero_le _) hrem0.le
    obtain ⟨_, hstitch⟩ := multiBudgeted_stitch_aux R hSV B B_tot st₀ 0 ω (by simpa using hdone)
    let ds₁ := if sessions[0].hasClear then Vizing.Dict.DictState.empty
      else dictEvalPrefix Vizing.Dict.DictState.empty sessions[0].ops
    obtain ⟨n0, mem_cur, pos_cur, c_cur, c_rest, htr0, hex_rest, hcost⟩ :=
      hstitch (by rw [hst0_eq.1]; exact h0) ds₁
    obtain ⟨oS, stS, cS, hsetup, hmemS, _⟩ :=
      (setupSessionMem R (hSV.hValid 0 h0) (hZ0 0 h0)).2.2.1 0 ω
    have htr0' : AttemptTrace R isPriv sessions[0] ω n0 .initWait
        (setupSessionMem R (hSV.hValid 0 h0) (hZ0 0 h0)).1 0 mem_cur pos_cur c_cur := by
      have htr0_c : AttemptTrace R isPriv sessions[0] ω n0 st₀.1.mode st₀.1.mem 0 mem_cur pos_cur c_cur := by
        simpa [hst0_eq.1] using htr0
      rwa [hst0_eq.2.1, hst0_eq.2.2.1] at htr0_c
    obtain ⟨cReal0, hex0, hcReal0⟩ :=
      stitchSession_execDictSeq R (hSV.hValid 0 h0) (ds₀ := ds₀) (hZ0 0 h0) hsetup hmemS htr0'
    have hrun0 := rdictPlainModel_session_runSeq R.hDistinct (hSV.hValid 0 h0).hOps ds₀
    have henc_split : encodeSessions dp sessions =
        sessions[0].encodeOps dp ++ encodeSessions dp (sessions.drop 1) := by
      unfold encodeSessions
      conv_lhs => rw [← List.drop_zero (l := sessions), List.drop_eq_getElem_cons h0, List.flatMap_cons]
    rw [henc_split]
    have hex_rest' : ExecDictSeq w p isPriv (rdictPlainModel w dp) ω ds₁
        (encodeSessions dp (sessions.drop 1)) mem_cur pos_cur
        (multiBudgeted R hSV B B_tot st₀ ω).2.1.mem (multiBudgeted R hSV B B_tot st₀ ω).1 c_rest := by
      simpa [hst0_eq.1] using hex_rest
    refine ⟨_, _, cReal0 + c_rest, execDictSeq_append hex0 hrun0 hex_rest', ?_⟩
    have h0sh : (fun i => ω (0 + i)) = ω := by ext i; simp
    rw [h0sh] at hcost
    have hsum_le : ∑ j ∈ Finset.range (J + 1),
          ((multiBudgeted R hSV B B_tot st₀ ω).2.1.used j - st₀.1.used j) * 2 ^ (j + 1) ≤
        ∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hjJ : j ≤ J := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [hst0_eq.2.2.2, Nat.sub_zero]
      exact Nat.mul_le_mul_right _ (hstop.1 j hjJ)
    have hcost' : c_cur + c_rest ≤ rdictAttemptCostK R.B *
        ∑ j ∈ Finset.range (J + 1), B j * 2 ^ (j + 1) :=
      hcost.trans (Nat.mul_le_mul_left _ hsum_le)
    omega
  · have hnil : sessions = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    exact ⟨mem₀, 0, 0, .nil _ _ _, Nat.zero_le _⟩

end Vizing.DictWrap
