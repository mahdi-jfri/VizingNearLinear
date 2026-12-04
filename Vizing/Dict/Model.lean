module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic

/-!
# Abstract model of the dynamic dictionary (Proposition 5.6)

Defines the public dictionary interface (`DictOp`, `DictState`, `DictOp.eval`, `evalOps`,
`dictEvalOps`), the concrete dictionary parameters for `k ≥ K0 = 4096`, and the idealized
de-amortized two-level hashing state machine together with its deterministic invariants:

1. **Arena space bound**: total memory allocated across all bucket doublings is at most
   `44 * ∑_{i < s} B_i^2`.
2. **Idle-implies-empty-queue**: whenever the background worker is `idle` and the rehash queue `W`
   is empty, the overflow buffer `Q` is empty (`qSet = []`).
3. **Last-idle-time work lower bound**: if `|Q| > Nat.sqrt k` at some new-key insertion `t₂`,
   then there is a previous idle point `t₁ < t₂` with `L = t₂ - t₁ > Nat.sqrt k` such that all
   `dictCbg * L` background steps in `(t₁, t₂]` are busy, the total weight of `PICK_G` trials in
   `(t₁, t₂]` satisfies `56 * L ≤ work`, and the total weight of succeeding trials is at most
   `∑_{x ∈ I(t₁, t₂)} B_{h(x)}`.

## Departures from [DietzfelbingerH90]

* **Hash family and buffer (`dictD = 68`, `dictDQ = 20`, `dictBQ = 20`):** Uses `d`-wise
  independent polynomials over `ZMod P` and a fixed-capacity-20 table `Q_tab` in place of
  [DietzfelbingerH90]'s table-based hash class `R(m, r, d)` (§2, pp. 8–10) and auxiliary queue
  dictionary (§5, pp. 14–17).
* **WordRAM-forced adaptations:** Multi-limb multiply-shift universe reduction `(k1, k2) ↦ z ∈ [2^q]`,
  runtime random prime search in `[2^q, 2^(q+3))` via Miller–Rabin, Barrett reduction for `O(1)`
  exact `mod p`, alternating secondary buffers `S_i`/`S_alt_i` (`≤ 500 * k` no-free arena), and
  linear-scan `HDR_FALLBACK = 1` fallback for unconditional exactness and restart detection. See
  `Vizing/Dict/Prop56.lean` for details.
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-! ### 1. Public operations and exact map semantics -/

/-- Operations supported by the dynamic dictionary. Keys are word pairs `(k1, k2) : ℕ × ℕ`
and values are words `val : ℕ`. -/
inductive DictOp where
  | insert (k1 k2 val : ℕ)
  | delete (k1 k2 : ℕ)
  | lookup (k1 k2 : ℕ)
  deriving DecidableEq, Repr

/-- Mathematical state of a dynamic dictionary: a partial map from key pairs to values. -/
abbrev DictState := (ℕ × ℕ) → Option ℕ

/-- The empty dictionary state. -/
def DictState.empty : DictState := fun _ => none

/-- Evaluate a single dictionary operation on a `DictState`, returning the updated state and
(for `lookup`) the looked-up value. -/
def DictOp.eval (st : DictState) : DictOp → DictState × Option ℕ
  | .insert k1 k2 val => (fun k => if k = (k1, k2) then some val else st k, none)
  | .delete k1 k2 => (fun k => if k = (k1, k2) then none else st k, none)
  | .lookup k1 k2 => (st, st (k1, k2))

/-- Evaluate a sequence of operations, collecting lookup answers (one per `lookup` op, in order). -/
def evalOps (st : DictState) : List DictOp → DictState × List (Option ℕ)
  | [] => (st, [])
  | op :: rest =>
    let (st', ans) := op.eval st
    let (st'', anss) := evalOps st' rest
    match op with
    | .lookup _ _ => (st'', ans :: anss)
    | _ => (st'', anss)

/-- Exact lookup answers for a sequence of operations starting from the empty dictionary. -/
def dictEvalOps (ops : List DictOp) : List (Option ℕ) :=
  (evalOps DictState.empty ops).2

/-- Evaluate a sequence of operations returning one `Option ℕ` per operation (`none` for
insert/delete, `st (k1, k2)` for lookup). -/
def evalOpsAll (st : DictState) : List DictOp → DictState × List (Option ℕ)
  | [] => (st, [])
  | op :: rest =>
    let (st', ans) := op.eval st
    let (st'', anss) := evalOpsAll st' rest
    (st'', ans :: anss)

/-- Distinct keys inserted by a sequence of operations, in order of first insertion. -/
def distinctInserted (seen : List (ℕ × ℕ)) : List DictOp → List (ℕ × ℕ)
  | [] => []
  | .insert k1 k2 _ :: rest =>
    if (k1, k2) ∈ seen then distinctInserted seen rest
    else (k1, k2) :: distinctInserted ((k1, k2) :: seen) rest
  | .delete _ _ :: rest => distinctInserted seen rest
  | .lookup _ _ :: rest => distinctInserted seen rest

/-- Ordered list of all distinct keys inserted by `ops`. -/
def insertedKeyList (ops : List DictOp) : List (ℕ × ℕ) :=
  distinctInserted [] ops

/-- Finset of all distinct keys inserted by `ops`. -/
def insertedKeys (ops : List DictOp) : Finset (ℕ × ℕ) :=
  (insertedKeyList ops).toFinset

theorem distinctInserted_nodup (seen : List (ℕ × ℕ)) (ops : List DictOp) :
    (distinctInserted seen ops).Nodup ∧ ∀ x ∈ distinctInserted seen ops, x ∉ seen := by
  induction ops generalizing seen with
  | nil => simp [distinctInserted]
  | cons op rest ih =>
    cases op with
    | insert k1 k2 val =>
      simp only [distinctInserted]
      split_ifs with hmem
      · exact ih seen
      · obtain ⟨hnodup, hnot⟩ := ih ((k1, k2) :: seen)
        refine ⟨List.nodup_cons.mpr ⟨fun h => hnot _ h (by simp), hnodup⟩, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hmem
        · exact fun h => hnot x hx' (List.mem_cons_of_mem _ h)
    | delete k1 k2 => exact ih seen
    | lookup k1 k2 => exact ih seen

theorem insertedKeyList_nodup (ops : List DictOp) : (insertedKeyList ops).Nodup :=
  (distinctInserted_nodup [] ops).1

theorem distinctInserted_length_le (seen : List (ℕ × ℕ)) (ops : List DictOp) :
    (distinctInserted seen ops).length ≤ ops.length := by
  induction ops generalizing seen with
  | nil => simp [distinctInserted]
  | cons op rest ih =>
    cases op with
    | insert k1 k2 val =>
      simp only [distinctInserted, List.length_cons]
      split_ifs
      · exact Nat.le_succ_of_le (ih seen)
      · exact Nat.succ_le_succ (ih _)
    | delete _ _ => exact Nat.le_succ_of_le (ih seen)
    | lookup _ _ => exact Nat.le_succ_of_le (ih seen)

theorem insertedKeyList_length_le (ops : List DictOp) :
    (insertedKeyList ops).length ≤ ops.length :=
  distinctInserted_length_le [] ops

theorem insertedKeys_card_le (ops : List DictOp) : (insertedKeys ops).card ≤ ops.length := by
  calc (insertedKeys ops).card
      ≤ (insertedKeyList ops).length := List.toFinset_card_le _
    _ ≤ ops.length := insertedKeyList_length_le ops

/-! ### 2. Concrete dictionary parameters for `k ≥ K0 = 4096` -/

/-- Threshold below which the dictionary uses a flat array and linear scan. -/
def K0 : ℕ := 4096

/-- `⌊log₂ k⌋`. -/
def dictLogK (k : ℕ) : ℕ := Nat.log 2 k

/-- Number of top-level buckets `s = 2^(⌊log₂ k⌋ + 1) ∈ (k, 2k]`. -/
def dictS (k : ℕ) : ℕ := 2 ^ (dictLogK k + 1)

/-- Limb bit-width `b_k = ⌊log₂ k / 2⌋` for base-`2^{b_k}` multi-precision arithmetic. -/
def dictBk (k : ℕ) : ℕ := dictLogK k / 2

/-- Universe-reduction bit length `q = 10 * (⌊log₂ k⌋ + 1)`. -/
def dictQ (k : ℕ) : ℕ := 10 * (dictLogK k + 1)

/-- Number of base-`2^{b_k}` limbs used to represent `z < 2^q` and `p < 2^(q + 3)`. -/
def dictL : ℕ := 24

/-- Degree+1 of the top-level polynomial hash `h`. -/
def dictD : ℕ := 68

/-- Degree+1 of the overflow-buffer polynomial hash `h_Q`. -/
def dictDQ : ℕ := 20

/-- Fixed capacity per bucket in the overflow buffer `Q_tab`. -/
def dictBQ : ℕ := 20

/-- Number of background worker steps executed per new-key insertion. -/
def dictCbg : ℕ := 512

/-- Secondary-table scratch arena budget (in words) for `k ≥ K0`. -/
def dictArenaMax (k : ℕ) : ℕ := 500 * k

/-- Max-bucket threshold `M = 10 * (⌊k^{1/4}⌋ + 1)`. -/
def dictMaxBucket (k : ℕ) : ℕ := 10 * (Nat.sqrt (Nat.sqrt k) + 1)

/-- Block size `b = ⌊√k / 2⌋` used in the block-load union bound. -/
def dictBlockLen (k : ℕ) : ℕ := Nat.sqrt k / 2

/-- Number of random candidates tested in prime finding. -/
def dictPrimeCands (k : ℕ) : ℕ := 40 * dictQ k * (dictLogK k + 1)

/-- Number of Miller–Rabin rounds per candidate. -/
def dictMRRounds (k : ℕ) : ℕ := 320 * (dictLogK k + 1)

/-- Number of rejection-sampling trials per polynomial coefficient. -/
def dictCoeffTrials (k : ℕ) : ℕ := 80 * (dictLogK k + 1)

theorem dictLogK_ge {k : ℕ} (hk : K0 ≤ k) : 12 ≤ dictLogK k := by
  unfold dictLogK K0 at *
  have h1 : 2 ^ 12 ≤ k := by omega
  exact (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr h1

theorem dictBk_ge {k : ℕ} (hk : K0 ≤ k) : 6 ≤ dictBk k := by
  unfold dictBk; have := dictLogK_ge hk; omega

theorem dictS_gt {k : ℕ} (_hk : 1 ≤ k) : k < dictS k :=
  Nat.lt_pow_succ_log_self (by norm_num) k

theorem dictS_le {k : ℕ} (hk : 1 ≤ k) : dictS k ≤ 2 * k := by
  unfold dictS dictLogK
  rw [pow_succ']
  exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))

theorem dictQ_ge {k : ℕ} (hk : K0 ≤ k) : 130 ≤ dictQ k := by
  unfold dictQ; have := dictLogK_ge hk; omega

theorem dictQ_add_three_lt {k : ℕ} (hk : K0 ≤ k) : dictQ k + 3 < dictL * dictBk k := by
  unfold dictQ dictL dictBk
  have hlog := dictLogK_ge hk
  omega

theorem dictTwoPowQ_gt {k : ℕ} (hk : 1 ≤ k) : k ^ 10 < 2 ^ dictQ k := by
  unfold dictQ
  rw [show 10 * (dictLogK k + 1) = (dictLogK k + 1) * 10 by ring, pow_mul]
  exact Nat.pow_lt_pow_left (dictS_gt hk) (by norm_num)

theorem dictSqrt_ge {k : ℕ} (hk : K0 ≤ k) : 64 ≤ Nat.sqrt k := by
  rw [Nat.le_sqrt]; unfold K0 at hk; omega

theorem dictSqrt4_ge {k : ℕ} (hk : K0 ≤ k) : 8 ≤ Nat.sqrt (Nat.sqrt k) := by
  rw [Nat.le_sqrt]; exact dictSqrt_ge hk

theorem dictBlockLen_ge {k : ℕ} (hk : K0 ≤ k) : 32 ≤ dictBlockLen k := by
  unfold dictBlockLen; have := dictSqrt_ge hk; omega

/-! ### 3. Idealized de-amortized background worker model -/

/-- Smallest power of 2 at least `n` (returning `1` for `n ≤ 1`). -/
def nextPow2 (n : ℕ) : ℕ :=
  if n ≤ 1 then 1 else 2 ^ (Nat.log 2 (n - 1) + 1)

theorem nextPow2_ge (n : ℕ) : n ≤ nextPow2 n := by
  unfold nextPow2
  split_ifs with h
  · omega
  · have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (n - 1)
    omega

theorem nextPow2_lt_two_mul {n : ℕ} (hn : 1 ≤ n) : nextPow2 n < 2 * n := by
  unfold nextPow2
  split_ifs with h
  · omega
  · rw [pow_succ']
    have hle := Nat.pow_log_le_self 2 (show n - 1 ≠ 0 by omega)
    omega

theorem nextPow2_pos (n : ℕ) : 0 < nextPow2 n := by
  unfold nextPow2; split_ifs <;> positivity

theorem nextPow2_is_pow2 (n : ℕ) : ∃ e : ℕ, nextPow2 n = 2 ^ e := by
  unfold nextPow2
  split_ifs
  · exact ⟨0, rfl⟩
  · exact ⟨Nat.log 2 (n - 1) + 1, rfl⟩

/-- Sum of `4 * (2^j)^2` for `j ≤ e` is `< 6 * (2^e)^2` (actually `(4 * 4^(e+1) - 4) / 3`). -/
theorem sum_pow4_le (e : ℕ) :
    3 * ∑ j ∈ Finset.range (e + 1), (2 ^ j) ^ 2 ≤ 4 * (2 ^ e) ^ 2 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (2 ^ (e + 1)) ^ 2 = 4 * (2 ^ e) ^ 2 := by ring
    omega

/-- Total arena cells allocated by a single bucket whose capacities are a strictly increasing
sequence of powers of 2 ending at `≤ c_max` (at most 2 tables of size `4 * c^2` per capacity `c`)
is at most `11 * c_max^2`. -/
theorem bucket_arena_le_of_cap {e : ℕ} :
    ∑ j ∈ Finset.range (e + 1), 2 * (4 * (2 ^ j) ^ 2) ≤ 11 * (2 ^ e) ^ 2 := by
  have h := sum_pow4_le e
  have hrew : ∑ j ∈ Finset.range (e + 1), 2 * (4 * (2 ^ j) ^ 2) =
      8 * ∑ j ∈ Finset.range (e + 1), (2 ^ j) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  omega

/-- Combined with `c_max = nextPow2 n < 2 * n` (for `n ≤ B`), total arena cells for one bucket
with at most `B` distinct keys is at most `44 * B^2`. -/
theorem bucket_arena_le {B e : ℕ} (hc : 2 ^ e ≤ 2 * B) :
    ∑ j ∈ Finset.range (e + 1), 2 * (4 * (2 ^ j) ^ 2) ≤ 44 * B ^ 2 := by
  have h1 : (2 ^ e) ^ 2 ≤ 4 * B ^ 2 := by
    calc (2 ^ e) ^ 2 ≤ (2 * B) ^ 2 := Nat.pow_le_pow_left hc 2
      _ = 4 * B ^ 2 := by ring
  have h2 := bucket_arena_le_of_cap (e := e)
  omega

/-- State of one bucket in the idealized de-amortized worker. -/
structure IdealBucket where
  /-- Number of keys currently installed in `S_i`. -/
  installed : ℕ := 0
  /-- Current capacity exponent (or `none` if never allocated yet, i.e. `c_i = 0`). -/
  capExp : Option ℕ := none
  /-- Whether two tables of the current capacity have been allocated. -/
  hasAlt : Bool := false
  /-- Pending keys waiting in `Q` for this bucket (count). -/
  pending : ℕ := 0
  /-- Whether this bucket is currently queued in `W` or being rehashed. -/
  inQueue : Bool := false
  deriving DecidableEq, Repr

/-- Phase of the background rehash worker in the idealized model.
`pickG` is the ONLY phase that consumes a random trial (1 bit: succeed/fail). -/
inductive IdealPhase where
  | idle
  | copy (bkt : ℕ) (batchSz : ℕ) (oldInstalled : ℕ) (rem : ℕ)
  | pickG (bkt : ℕ) (batchSz : ℕ) (oldInstalled : ℕ) (newInstalled : ℕ) (trialsDone : ℕ)
  | insertG (bkt : ℕ) (batchSz : ℕ) (oldInstalled : ℕ) (newInstalled : ℕ) (trialsDone : ℕ)
      (rem : ℕ) (failed : Bool)
  | clearG (bkt : ℕ) (batchSz : ℕ) (oldInstalled : ℕ) (newInstalled : ℕ) (trialsDone : ℕ)
      (rem : ℕ)
  | commit (bkt : ℕ) (batchSz : ℕ) (rem : ℕ)
  deriving DecidableEq, Repr

/-- Idealized state of the background rehash worker across a sequence of new-key insertions.
Note this state depends ONLY on the bucket assignments `h(x)` of newly inserted keys and the
stream of secondary-hash trial outcomes — it does NOT depend on `h_Q`! -/
structure IdealWorker where
  buckets : ℕ → IdealBucket
  queue : List ℕ
  qSize : ℕ
  phase : IdealPhase
  arenaUsed : ℕ
  /-- Total `PICK_G` work `∑ B_{i_m}` accumulated so far (weighted by `bucketSize`). -/
  trialWork : ℕ
  /-- Total `PICK_G` calls made so far. -/
  trialsCount : ℕ

/-- Initial empty worker state. -/
def IdealWorker.empty : IdealWorker where
  buckets := fun _ => {}
  queue := []
  qSize := 0
  phase := .idle
  arenaUsed := 0
  trialWork := 0
  trialsCount := 0

/-- Helper: arena allocation when installing `newInstalled` elements into bucket `b`. -/
def allocArena (b : IdealBucket) (newInstalled : ℕ) : ℕ × Option ℕ × Bool :=
  let newExp := if newInstalled ≤ 1 then 0 else Nat.log 2 (newInstalled - 1) + 1
  let sz := 4 * (2 ^ newExp) ^ 2
  match b.capExp with
  | none => (sz, some newExp, false)
  | some oldExp =>
    if oldExp < newExp then (sz, some newExp, false)
    else if b.hasAlt then (0, some oldExp, true)
    else (sz, some oldExp, true)

/-- Arrival of one new key mapped to bucket `i`: increments `pending` and `qSize`, and enqueues
`i` if not already in queue. -/
def IdealWorker.arrive (st : IdealWorker) (i : ℕ) : IdealWorker :=
  let b := st.buckets i
  let b' := { b with pending := b.pending + 1, inQueue := true }
  let q' := if b.inQueue then st.queue else st.queue ++ [i]
  { st with
    buckets := Function.update st.buckets i b'
    queue := q'
    qSize := st.qSize + 1 }

/-- One background step of the idealized worker.
- `bucketWeight i` is the total bucket size `B_i` (used only for accounting `trialWork`).
- `oracle st` is invoked ONLY when `st.phase = .pickG ...`, returning `(succeeded, collSteps)`
  where `succeeded : Bool` says whether the drawn `g` was collision-free and `collSteps ≤ newInstalled`
  is the number of slots written before collision (ignored if `succeeded = true`).
Returns `(st', wasBusy, usedTrial)`. -/
def IdealWorker.bgStep (bucketWeight : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (st : IdealWorker) : IdealWorker × Bool × Bool :=
  match st.phase with
  | .idle =>
    match st.queue with
    | [] => (st, false, false)
    | i :: rest =>
      let b := st.buckets i
      let batchSz := b.pending
      let b' := { b with pending := 0 }
      let st' := { st with
        buckets := Function.update st.buckets i b'
        queue := rest
        phase := .copy i batchSz b.installed (b.installed + batchSz) }
      (st', true, false)
  | .copy i batchSz oldInst rem =>
    match rem with
    | 0 =>
      let newInst := oldInst + batchSz
      let b := st.buckets i
      let (alloc, _, _) := allocArena b newInst
      let st' := { st with
        arenaUsed := st.arenaUsed + alloc
        phase := .pickG i batchSz oldInst newInst 0 }
      (st', true, false)
    | r + 1 =>
      ({ st with phase := .copy i batchSz oldInst r }, true, false)
  | .pickG i batchSz oldInst newInst td =>
    let (ok, collIdx) := oracle st
    let steps := if ok then newInst else min collIdx newInst
    let st' := { st with
      phase := .insertG i batchSz oldInst newInst (td + 1) steps (!ok)
      trialWork := st.trialWork + bucketWeight i
      trialsCount := st.trialsCount + 1 }
    (st', true, true)
  | .insertG i batchSz oldInst newInst td rem failed =>
    match rem with
    | 0 =>
      if failed then
        ({ st with phase := .clearG i batchSz oldInst newInst td newInst }, true, false)
      else
        let b := st.buckets i
        let (_, newExp, newAlt) := allocArena b newInst
        let b' := { b with installed := newInst, capExp := newExp, hasAlt := newAlt }
        let st' := { st with
          buckets := Function.update st.buckets i b'
          phase := .commit i batchSz (oldInst + batchSz) }
        (st', true, false)
    | r + 1 =>
      ({ st with phase := .insertG i batchSz oldInst newInst td r failed }, true, false)
  | .clearG i batchSz oldInst newInst td rem =>
    match rem with
    | 0 =>
      ({ st with phase := .pickG i batchSz oldInst newInst td }, true, false)
    | r + 1 =>
      ({ st with phase := .clearG i batchSz oldInst newInst td r }, true, false)
  | .commit i batchSz rem =>
    match rem with
    | 0 =>
      let b := st.buckets i
      let (b', q') :=
        if b.pending = 0 then ({ b with inQueue := false }, st.queue)
        else (b, st.queue ++ [i])
      let st' := { st with
        buckets := Function.update st.buckets i b'
        queue := q'
        qSize := st.qSize - batchSz
        phase := .idle }
      (st', true, false)
    | r + 1 =>
      ({ st with phase := .commit i batchSz r }, true, false)

/-! ### 4. Deterministic invariants of `IdealWorker` -/

/-- The active bucket of `phase`, if not `idle`. -/
def IdealPhase.activeBucket : IdealPhase → Option ℕ
  | .idle => none
  | .copy b _ _ _ => some b
  | .pickG b _ _ _ _ => some b
  | .insertG b _ _ _ _ _ _ => some b
  | .clearG b _ _ _ _ _ => some b
  | .commit b _ _ => some b

/-- The batch size currently being processed by `phase` (`0` if `idle`). -/
def IdealPhase.activeBatch : IdealPhase → ℕ
  | .idle => 0
  | .copy _ bs _ _ => bs
  | .pickG _ bs _ _ _ => bs
  | .insertG _ bs _ _ _ _ _ => bs
  | .clearG _ bs _ _ _ _ => bs
  | .commit _ bs _ => bs

/-- Whether the worker is completely idle (`phase = idle` and `queue = []`). -/
def IdealWorker.isIdle (st : IdealWorker) : Prop :=
  st.phase = .idle ∧ st.queue = []

instance (st : IdealWorker) : Decidable st.isIdle := by
  unfold IdealWorker.isIdle; infer_instance

/-- Structural well-formedness invariant of `IdealWorker` over `s` buckets (`0 ≤ i < s`):
- `queue` has no duplicates, every entry is `< s` with `inQueue = true`, and is disjoint from
  `phase.activeBucket`.
- Every bucket `i` with `pending > 0` has `inQueue = true`.
- Every bucket `i` with `inQueue = true` is either `phase.activeBucket` or in `queue`.
- Every bucket `i ∈ queue` has `pending > 0`.
- Whenever `phase ≠ idle`, `activeBucket = some i` has `i < s`, `inQueue = true`, and `activeBatch ≥ 1`.
- `qSize = phase.activeBatch + ∑ i ∈ Finset.range s, (buckets i).pending`. -/
structure WorkerInv (s : ℕ) (st : IdealWorker) : Prop where
  queue_nodup : st.queue.Nodup
  queue_lt : ∀ i ∈ st.queue, i < s
  queue_inQ : ∀ i ∈ st.queue, (st.buckets i).inQueue = true
  queue_pos : ∀ i ∈ st.queue, 0 < (st.buckets i).pending
  pending_inQ : ∀ i, 0 < (st.buckets i).pending → (st.buckets i).inQueue = true
  inQ_iff : ∀ i, (st.buckets i).inQueue = true →
    st.phase.activeBucket = some i ∨ i ∈ st.queue
  active_wf : ∀ i, st.phase.activeBucket = some i →
    i < s ∧ (st.buckets i).inQueue = true ∧ i ∉ st.queue ∧ 0 < st.phase.activeBatch
  qSize_eq : st.qSize = st.phase.activeBatch + ∑ i ∈ Finset.range s, (st.buckets i).pending

theorem WorkerInv.empty (s : ℕ) : WorkerInv s IdealWorker.empty where
  queue_nodup := List.nodup_nil
  queue_lt := by simp [IdealWorker.empty]
  queue_inQ := by simp [IdealWorker.empty]
  queue_pos := by simp [IdealWorker.empty]
  pending_inQ := by simp [IdealWorker.empty]
  inQ_iff := by simp [IdealWorker.empty]
  active_wf := by simp [IdealWorker.empty, IdealPhase.activeBucket]
  qSize_eq := by simp [IdealWorker.empty, IdealPhase.activeBatch]

/-- **Idle implies empty queue**: under `WorkerInv s st`, if `st.isIdle` then `st.qSize = 0`
and every bucket has `pending = 0` and `inQueue = false`. -/
theorem WorkerInv.qSize_eq_zero_of_isIdle {s : ℕ} {st : IdealWorker} (hinv : WorkerInv s st)
    (hidle : st.isIdle) :
    st.qSize = 0 ∧ (∀ i, (st.buckets i).pending = 0) ∧ (∀ i, (st.buckets i).inQueue = false) := by
  obtain ⟨hph, hq⟩ := hidle
  have hinQ : ∀ i, (st.buckets i).inQueue = false := by
    intro i
    by_contra h
    have ht : (st.buckets i).inQueue = true := by cases hb : (st.buckets i).inQueue <;> simp_all
    rcases hinv.inQ_iff i ht with ha | hmem
    · simp [hph, IdealPhase.activeBucket] at ha
    · simp [hq] at hmem
  have hpend : ∀ i, (st.buckets i).pending = 0 := by
    intro i
    by_contra h
    have := hinv.pending_inQ i (Nat.pos_of_ne_zero h)
    rw [hinQ i] at this; cases this
  have hq0 : st.qSize = 0 := by
    rw [hinv.qSize_eq, hph, IdealPhase.activeBatch]
    simp [hpend]
  exact ⟨hq0, hpend, hinQ⟩

/-- Helper for updating one term in `∑ i ∈ Finset.range s, f i`. -/
private theorem sum_range_update {s i : ℕ} (hi : i < s) (f : ℕ → ℕ) (v : ℕ) :
    ∑ j ∈ Finset.range s, Function.update f i v j + f i =
      ∑ j ∈ Finset.range s, f j + v := by
  have hmem : i ∈ Finset.range s := Finset.mem_range.mpr hi
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ f hmem]
  simp only [Function.update_self]
  have hcongr : ∑ j ∈ (Finset.range s).erase i, Function.update f i v j =
      ∑ j ∈ (Finset.range s).erase i, f j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  rw [hcongr]; ring

/-- `arrive` preserves `WorkerInv`. -/
theorem WorkerInv.arrive {s i : ℕ} (hi : i < s) {st : IdealWorker} (hinv : WorkerInv s st) :
    WorkerInv s (st.arrive i) := by
  have hsum : ∑ j ∈ Finset.range s, ((st.arrive i).buckets j).pending =
      (∑ j ∈ Finset.range s, (st.buckets j).pending) + 1 := by
    have h1 := sum_range_update hi (fun j => (st.buckets j).pending) ((st.buckets i).pending + 1)
    have h2 : ∑ j ∈ Finset.range s, ((st.arrive i).buckets j).pending =
        ∑ j ∈ Finset.range s,
          Function.update (fun j => (st.buckets j).pending) i ((st.buckets i).pending + 1) j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [IdealWorker.arrive]
      · simp [IdealWorker.arrive, Function.update_of_ne hj]
    omega
  constructor
  · -- queue_nodup
    simp only [IdealWorker.arrive]
    split_ifs with hinQ
    · exact hinv.queue_nodup
    · refine List.nodup_append.mpr ⟨hinv.queue_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      intro hEq; subst hEq
      have := hinv.queue_inQ x hx; simp [this] at hinQ
  · -- queue_lt
    intro j hj
    simp only [IdealWorker.arrive] at hj
    split_ifs at hj
    · exact hinv.queue_lt j hj
    · rcases List.mem_append.mp hj with h1 | h2
      · exact hinv.queue_lt j h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hi
  · -- queue_inQ
    intro j hj
    simp only [IdealWorker.arrive] at hj ⊢
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      split_ifs at hj
      · exact hinv.queue_inQ j hj
      · rcases List.mem_append.mp hj with h1 | h2
        · exact hinv.queue_inQ j h1
        · simp [hji] at h2
  · -- queue_pos
    intro j hj
    simp only [IdealWorker.arrive] at hj ⊢
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji]
      split_ifs at hj
      · exact hinv.queue_pos j hj
      · rcases List.mem_append.mp hj with h1 | h2
        · exact hinv.queue_pos j h1
        · simp [hji] at h2
  · -- pending_inQ
    intro j hj
    simp only [IdealWorker.arrive] at hj ⊢
    by_cases hji : j = i
    · subst hji; simp
    · simp only [Function.update_of_ne hji] at hj ⊢
      exact hinv.pending_inQ j hj
  · -- inQ_iff
    intro j hj
    simp only [IdealWorker.arrive] at hj ⊢
    by_cases hji : j = i
    · subst hji
      split_ifs with hwas
      · exact hinv.inQ_iff j hwas
      · right; exact List.mem_append_right _ (List.mem_singleton_self _)
    · simp only [Function.update_of_ne hji] at hj
      rcases hinv.inQ_iff j hj with ha | hm
      · exact Or.inl ha
      · right; split_ifs
        · exact hm
        · exact List.mem_append_left _ hm
  · -- active_wf
    intro j hj
    simp only [IdealWorker.arrive] at hj ⊢
    obtain ⟨hj_lt, hj_inQ, hj_notq, hj_pos⟩ := hinv.active_wf j hj
    refine ⟨hj_lt, ?_, ?_, hj_pos⟩
    · by_cases hji : j = i
      · subst hji; simp
      · simp [Function.update_of_ne hji, hj_inQ]
    · split_ifs with hinQ
      · exact hj_notq
      · intro hmem
        rcases List.mem_append.mp hmem with h1 | h2
        · exact hj_notq h1
        · simp only [List.mem_singleton] at h2; subst h2
          simp [hj_inQ] at hinQ
  · -- qSize_eq
    simp only [IdealWorker.arrive] at hsum ⊢
    rw [hsum, hinv.qSize_eq]; ring

/-- Helper: if `st'` keeps the same `queue`, `qSize`, `activeBucket`, `activeBatch`, and for
every bucket keeps the same `pending` and `inQueue`, then `WorkerInv s st` transfers to `st'`. -/
private theorem WorkerInv.of_same {s : ℕ} {st st' : IdealWorker} (hinv : WorkerInv s st)
    (hq : st'.queue = st.queue) (hsz : st'.qSize = st.qSize)
    (hab : st'.phase.activeBucket = st.phase.activeBucket)
    (hba : st'.phase.activeBatch = st.phase.activeBatch)
    (hpend : ∀ j, (st'.buckets j).pending = (st.buckets j).pending)
    (hinQ : ∀ j, (st'.buckets j).inQueue = (st.buckets j).inQueue) :
    WorkerInv s st' where
  queue_nodup := hq ▸ hinv.queue_nodup
  queue_lt := hq ▸ hinv.queue_lt
  queue_inQ := fun j hj => by rw [hinQ]; exact hinv.queue_inQ j (hq ▸ hj)
  queue_pos := fun j hj => by rw [hpend]; exact hinv.queue_pos j (hq ▸ hj)
  pending_inQ := fun j hj => by rw [hinQ]; rw [hpend] at hj; exact hinv.pending_inQ j hj
  inQ_iff := fun j hj => by rw [hinQ] at hj; rw [hab, hq]; exact hinv.inQ_iff j hj
  active_wf := fun j hj => by
    rw [hab] at hj; rw [hinQ, hq, hba]; exact hinv.active_wf j hj
  qSize_eq := by simp only [hsz, hba, hpend]; exact hinv.qSize_eq

/-- `bgStep` preserves `WorkerInv`. -/
theorem WorkerInv.bgStep {s : ℕ} (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    {st : IdealWorker} (hinv : WorkerInv s st) :
    WorkerInv s (st.bgStep bw oracle).1 := by
  unfold IdealWorker.bgStep
  cases hph : st.phase with
  | idle =>
    cases hq : st.queue with
    | nil => simpa [hph, hq] using hinv
    | cons i rest =>
      dsimp only
      let bi := st.buckets i
      have hi_lt : i < s := hinv.queue_lt i (by simp [hq])
      have hi_inQ : bi.inQueue = true := hinv.queue_inQ i (by simp [hq])
      have hi_pos : 0 < bi.pending := hinv.queue_pos i (by simp [hq])
      have hnd := List.nodup_cons.mp (hq ▸ hinv.queue_nodup)
      have hsum : ∑ j ∈ Finset.range s,
          (Function.update st.buckets i { (st.buckets i) with pending := 0 } j).pending +
          (st.buckets i).pending = ∑ j ∈ Finset.range s, (st.buckets j).pending := by
        have h1 := sum_range_update hi_lt (fun j => (st.buckets j).pending) 0
        have h2 : ∑ j ∈ Finset.range s,
            (Function.update st.buckets i { (st.buckets i) with pending := 0 } j).pending =
            ∑ j ∈ Finset.range s, Function.update (fun j => (st.buckets j).pending) i 0 j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hj : j = i
          · subst hj; simp
          · simp [Function.update_of_ne hj]
        rw [h2]; omega
      refine ⟨hnd.2, fun j hj => hinv.queue_lt j (by simp [hq, hj]), ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
        simpa [Function.update_of_ne hne] using hinv.queue_inQ j (by simp [hq, hj])
      · intro j hj
        have hne : j ≠ i := fun h => hnd.1 (h ▸ hj)
        simpa [Function.update_of_ne hne] using hinv.queue_pos j (by simp [hq, hj])
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp at hj
        · simp only [Function.update_of_ne hji] at hj ⊢
          exact hinv.pending_inQ j hj
      · intro j hj
        by_cases hji : j = i
        · subst hji; left; simp [IdealPhase.activeBucket]
        · simp only [Function.update_of_ne hji] at hj
          rcases hinv.inQ_iff j hj with ha | hm
          · simp [hph, IdealPhase.activeBucket] at ha
          · simp only [hq, List.mem_cons] at hm
            rcases hm with rfl | hr
            · exact (hji rfl).elim
            · exact Or.inr hr
      · intro j hj
        simp only [IdealPhase.activeBucket, Option.some.injEq] at hj; subst hj
        exact ⟨hi_lt, by simpa using hi_inQ, hnd.1, by simpa [IdealPhase.activeBatch] using hi_pos⟩
      · simp only [IdealPhase.activeBatch]
        have hqsz := hinv.qSize_eq
        simp only [hph, IdealPhase.activeBatch, zero_add] at hqsz
        rw [hqsz, ← hsum]; ring
  | copy i bs oi rem =>
    cases rem <;> exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
      (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)
  | pickG i bs oi ni td =>
    exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
      (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)
  | insertG i bs oi ni td rem failed =>
    cases rem with
    | zero =>
      dsimp only
      split_ifs
      · exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
          (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)
      · exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
          (by simp [hph, IdealPhase.activeBatch])
          (fun j => by by_cases h : j = i <;> simp [h])
          (fun j => by by_cases h : j = i <;> simp [h])
    | succ r =>
      exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
        (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)
  | clearG i bs oi ni td rem =>
    cases rem <;> exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
      (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)
  | commit i bs rem =>
    cases rem with
    | zero =>
      dsimp only
      obtain ⟨hi_lt, hi_inQ, hi_notq, hi_pos⟩ :=
        hinv.active_wf i (by simp [hph, IdealPhase.activeBucket])
      have hqsz := hinv.qSize_eq
      simp only [hph, IdealPhase.activeBatch] at hqsz
      split_ifs with hp0
      · have hpend_eq : ∀ j,
            (Function.update st.buckets i { st.buckets i with inQueue := false } j).pending =
            (st.buckets j).pending := fun j => by by_cases h : j = i <;> simp [h]
        refine ⟨hinv.queue_nodup, hinv.queue_lt, ?_, fun j hj => by rw [hpend_eq]; exact hinv.queue_pos j hj,
          ?_, ?_, by simp [IdealPhase.activeBucket], ?_⟩
        · intro j hj
          have hne : j ≠ i := fun h => hi_notq (h ▸ hj)
          simpa [Function.update_of_ne hne] using hinv.queue_inQ j hj
        · intro j hj
          rw [hpend_eq] at hj
          have hne : j ≠ i := fun h => by subst h; exact absurd hp0 (Nat.ne_of_gt hj)
          simpa [Function.update_of_ne hne] using hinv.pending_inQ j hj
        · intro j hj
          by_cases hji : j = i
          · subst hji; simp at hj
          · simp only [Function.update_of_ne hji] at hj
            rcases hinv.inQ_iff j hj with ha | hm
            · simp only [hph, IdealPhase.activeBucket, Option.some.injEq] at ha
              exact (hji ha.symm).elim
            · exact Or.inr hm
        · simp only [IdealPhase.activeBatch, zero_add, hpend_eq]; omega
      · have hupd : Function.update st.buckets i (st.buckets i) = st.buckets :=
          Function.update_eq_self i st.buckets
        rw [hupd]
        refine ⟨List.nodup_append.mpr ⟨hinv.queue_nodup, List.nodup_singleton _, fun x hx y hy => by
            simp only [List.mem_singleton] at hy; subst hy; exact fun h => hi_notq (h ▸ hx)⟩,
          fun j hj => by
            rcases List.mem_append.mp hj with h1 | h2
            · exact hinv.queue_lt j h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hi_lt,
          fun j hj => by
            rcases List.mem_append.mp hj with h1 | h2
            · exact hinv.queue_inQ j h1
            · simp only [List.mem_singleton] at h2; subst h2; exact hi_inQ,
          fun j hj => by
            rcases List.mem_append.mp hj with h1 | h2
            · exact hinv.queue_pos j h1
            · simp only [List.mem_singleton] at h2; subst h2; exact Nat.pos_of_ne_zero hp0,
          hinv.pending_inQ,
          fun j hj => by
            rcases hinv.inQ_iff j hj with ha | hm
            · simp only [hph, IdealPhase.activeBucket, Option.some.injEq] at ha
              subst ha; exact Or.inr (List.mem_append_right _ (List.mem_singleton_self _))
            · exact Or.inr (List.mem_append_left _ hm),
          by simp [IdealPhase.activeBucket],
          by simp only [IdealPhase.activeBatch, zero_add]; omega⟩
    | succ r =>
      exact hinv.of_same rfl rfl (by simp [hph, IdealPhase.activeBucket])
        (by simp [hph, IdealPhase.activeBatch]) (fun _ => rfl) (fun _ => rfl)

end Vizing.Dict
