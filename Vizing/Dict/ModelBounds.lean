module

public import Vizing.Dict.Model
import Mathlib.Tactic

/-!
# Deterministic arena, work, and last-idle-time bounds for `IdealWorker`

Proves the three deterministic bounds connecting the idealized de-amortized background worker
(`Vizing.Dict.Model`) to the probabilistic bad events (`Vizing.Dict.ProbModel`):

1. **Arena space bound (`arenaUsed_le`)**: total arena memory allocated across all buckets is
   at most `44 * ∑_{i < s} B_i^2`.
2. **Busy-step work potential (`stepSlack_inv`)**: whenever `busySteps` busy background steps
   run starting from an idle state with all bucket sizes `≤ M`,
   `busySteps ≤ 9 * trialWork + 3 * M`.
3. **Pending-weight conservation (`pendingWeight_inv`)**: starting from an idle state, the sum
   of weights of succeeding rehashes plus uncommitted pending weight equals at most the sum of
   bucket weights of arrivals since that idle state.
4. **Last-idle-time extraction (`exists_last_idle_interval`)**: if `qSize > Nat.sqrt k` at some
   step `t₂`, there is a previous idle point `t₁ < t₂` with `L = t₂ - t₁ > Nat.sqrt k` during
   which every background step is busy.
-/

@[expose] public section

namespace Vizing.Dict

open Finset

/-! ### 1. Bucket size tracking and arena space bound -/

/-- Total number of keys currently accounted for in bucket `i` (installed + pending + active batch
before `insertG` completes). -/
def bucketAccounted (st : IdealWorker) (i : ℕ) : ℕ :=
  (st.buckets i).installed + (st.buckets i).pending +
    match st.phase with
    | .copy b bs _ _ => if b = i then bs else 0
    | .pickG b bs _ _ _ => if b = i then bs else 0
    | .insertG b bs _ _ _ _ _ => if b = i then bs else 0
    | .clearG b bs _ _ _ _ => if b = i then bs else 0
    | .idle | .commit _ _ _ => 0

/-- Potential upper-bounding the total arena cells ever allocated to bucket `b`. -/
def bucketArenaPot (b : IdealBucket) : ℕ :=
  match b.capExp with
  | none => 0
  | some e =>
    (∑ j ∈ Finset.range e, 2 * (4 * (2 ^ j) ^ 2)) +
      (if b.hasAlt then 2 else 1) * (4 * (2 ^ e) ^ 2)

/-- Arena cells already added to `arenaUsed` at the end of `copy`, awaiting installation at the
end of `insertG`. -/
def pendingAlloc (st : IdealWorker) : ℕ :=
  match st.phase with
  | .pickG b _ _ ni _ => (allocArena (st.buckets b) ni).1
  | .insertG b _ _ ni _ _ _ => (allocArena (st.buckets b) ni).1
  | .clearG b _ _ ni _ _ => (allocArena (st.buckets b) ni).1
  | .idle | .copy _ _ _ _ | .commit _ _ _ => 0

/-- Bucket-level size, capacity, and arena invariant. -/
structure SizeArenaInv (s : ℕ) (B : ℕ → ℕ) (st : IdealWorker) : Prop where
  acct_le : ∀ i < s, bucketAccounted st i ≤ B i
  cap_le : ∀ i < s, ∀ e, (st.buckets i).capExp = some e → 2 ^ e ≤ 2 * B i
  phase_wf : match st.phase with
    | .idle => True
    | .copy i bs oi rem =>
      i < s ∧ oi = (st.buckets i).installed ∧ 1 ≤ bs ∧ rem ≤ oi + bs
    | .pickG i bs oi ni _ =>
      i < s ∧ oi = (st.buckets i).installed ∧ 1 ≤ bs ∧ ni = oi + bs
    | .insertG i bs oi ni _ rem _ =>
      i < s ∧ oi = (st.buckets i).installed ∧ 1 ≤ bs ∧ ni = oi + bs ∧ rem ≤ ni
    | .clearG i bs oi ni _ rem =>
      i < s ∧ oi = (st.buckets i).installed ∧ 1 ≤ bs ∧ ni = oi + bs ∧ rem ≤ ni
    | .commit i bs rem =>
      i < s ∧ 1 ≤ bs ∧ rem ≤ B i
  arena_le : st.arenaUsed ≤
    pendingAlloc st + ∑ i ∈ Finset.range s, bucketArenaPot (st.buckets i)

theorem SizeArenaInv.empty (s : ℕ) (B : ℕ → ℕ) : SizeArenaInv s B IdealWorker.empty where
  acct_le := fun _ _ => by simp [bucketAccounted, IdealWorker.empty]
  cap_le := fun _ _ _ h => by simp [IdealWorker.empty] at h
  phase_wf := trivial
  arena_le := by simp [IdealWorker.empty]

private theorem allocArena_pot_le (b : IdealBucket) (ni : ℕ) :
    let (alloc, newExp, newAlt) := allocArena b ni
    bucketArenaPot b + alloc ≤
      bucketArenaPot { b with installed := ni, capExp := newExp, hasAlt := newAlt } := by
  unfold allocArena
  dsimp only
  set newExp := if ni ≤ 1 then 0 else Nat.log 2 (ni - 1) + 1
  cases hcap : b.capExp with
  | none =>
    simp [bucketArenaPot, hcap]
  | some oldExp =>
    dsimp only
    split_ifs with hlt halt
    · -- oldExp < newExp: old pot ≤ ∑_{j ≤ oldExp} 8*4^j ≤ ∑_{j < newExp} 8*4^j
      simp only [bucketArenaPot, hcap, Bool.false_eq_true, ↓reduceIte, one_mul]
      have h1 : (∑ j ∈ Finset.range oldExp, 2 * (4 * (2 ^ j) ^ 2)) +
          (if b.hasAlt = true then 2 else 1) * (4 * (2 ^ oldExp) ^ 2) ≤
          ∑ j ∈ Finset.range (oldExp + 1), 2 * (4 * (2 ^ j) ^ 2) := by
        rw [Finset.sum_range_succ]
        split_ifs <;> omega
      have h2 : ∑ j ∈ Finset.range (oldExp + 1), 2 * (4 * (2 ^ j) ^ 2) ≤
          ∑ j ∈ Finset.range newExp, 2 * (4 * (2 ^ j) ^ 2) :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hlt)
      omega
    · -- newExp ≤ oldExp, hasAlt = true
      simp [bucketArenaPot, hcap, halt]
    · -- newExp ≤ oldExp, hasAlt = false
      simp only [bucketArenaPot, hcap, halt, Bool.false_eq_true, ↓reduceIte, one_mul]
      have hle : (2 ^ newExp) ^ 2 ≤ (2 ^ oldExp) ^ 2 :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_right (by norm_num) (by omega)) 2
      omega

private theorem allocArena_cap_le {B ni : ℕ} (b : IdealBucket) (hni_pos : 1 ≤ ni) (hni : ni ≤ B)
    (hold : ∀ e, b.capExp = some e → 2 ^ e ≤ 2 * B) :
    ∀ e, (allocArena b ni).2.1 = some e → 2 ^ e ≤ 2 * B := by
  intro e he
  unfold allocArena at he
  dsimp only at he
  set newExp := if ni ≤ 1 then 0 else Nat.log 2 (ni - 1) + 1
  have hnew_eq : 2 ^ newExp = nextPow2 ni := by
    unfold nextPow2; simp only [newExp]; split_ifs <;> rfl
  have hnew_le : 2 ^ newExp ≤ 2 * B := by
    rw [hnew_eq]
    exact le_trans (le_of_lt (nextPow2_lt_two_mul hni_pos)) (by omega)
  cases hcap : b.capExp with
  | none =>
    simp only [hcap, Option.some.injEq] at he; subst he; exact hnew_le
  | some oldExp =>
    simp only [hcap] at he
    split_ifs at he with hlt halt
    · simp only [Option.some.injEq] at he; subst he; exact hnew_le
    · simp only [Option.some.injEq] at he; subst he; exact hold oldExp hcap
    · simp only [Option.some.injEq] at he; subst he; exact hold oldExp hcap

private theorem bucketArenaPot_le {B : ℕ} {b : IdealBucket}
    (hcap : ∀ e, b.capExp = some e → 2 ^ e ≤ 2 * B) :
    bucketArenaPot b ≤ 44 * B ^ 2 := by
  unfold bucketArenaPot
  cases h : b.capExp with
  | none => simp
  | some e =>
    have he := hcap e h
    have h1 : (∑ j ∈ Finset.range e, 2 * (4 * (2 ^ j) ^ 2)) +
        (if b.hasAlt = true then 2 else 1) * (4 * (2 ^ e) ^ 2) ≤
        ∑ j ∈ Finset.range (e + 1), 2 * (4 * (2 ^ j) ^ 2) := by
      rw [Finset.sum_range_succ]; split_ifs <;> omega
    exact le_trans h1 (bucket_arena_le he)

/-- **Arena space bound**: whenever `SizeArenaInv s B st` holds (with `B i` the bucket size),
`st.arenaUsed ≤ 44 * ∑ i ∈ Finset.range s, (B i) ^ 2` (when idle or after committing, and in
general `≤ 44 * ∑ (B i)^2` ALWAYS since `pendingAlloc + pot ≤ pot' ≤ 44 * (B i)^2`). -/
theorem SizeArenaInv.arenaUsed_le {s : ℕ} {B : ℕ → ℕ} {st : IdealWorker}
    (h : SizeArenaInv s B st) :
    st.arenaUsed ≤ 44 * ∑ i ∈ Finset.range s, (B i) ^ 2 := by
  have hterm : ∀ i ∈ Finset.range s, bucketArenaPot (st.buckets i) ≤ 44 * (B i) ^ 2 :=
    fun i hi => bucketArenaPot_le (h.cap_le i (Finset.mem_range.mp hi))
  have hsum_all : ∑ i ∈ Finset.range s, bucketArenaPot (st.buckets i) ≤
      44 * ∑ i ∈ Finset.range s, (B i) ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
  have hwith_pending : ∀ b ni, b < s → 1 ≤ ni → ni ≤ B b →
      (allocArena (st.buckets b) ni).1 + ∑ i ∈ Finset.range s, bucketArenaPot (st.buckets i) ≤
        44 * ∑ i ∈ Finset.range s, (B i) ^ 2 := by
    intro b ni hb hni_pos hni
    have hmem : b ∈ Finset.range s := Finset.mem_range.mpr hb
    rw [← Finset.add_sum_erase _ _ hmem, Finset.mul_sum, ← Finset.add_sum_erase _ _ hmem]
    let bb := st.buckets b
    have hpot := allocArena_pot_le bb ni
    dsimp only at hpot
    have hcap' := allocArena_cap_le bb hni_pos hni (h.cap_le b hb)
    have hbound_b : bucketArenaPot { bb with
        installed := ni,
        capExp := (allocArena bb ni).2.1,
        hasAlt := (allocArena bb ni).2.2 } ≤ 44 * (B b) ^ 2 :=
      bucketArenaPot_le hcap'
    have hrest : ∑ i ∈ (Finset.range s).erase b, bucketArenaPot (st.buckets i) ≤
        ∑ i ∈ (Finset.range s).erase b, 44 * (B i) ^ 2 :=
      Finset.sum_le_sum fun i hi => hterm i (Finset.mem_of_mem_erase hi)
    have hcomb : (allocArena bb ni).1 + bucketArenaPot bb ≤ 44 * (B b) ^ 2 := by
      have h1 : (allocArena bb ni).1 + bucketArenaPot bb ≤
          bucketArenaPot { bb with
            installed := ni,
            capExp := (allocArena bb ni).2.1,
            hasAlt := (allocArena bb ni).2.2 } := by rw [add_comm]; exact hpot
      exact le_trans h1 hbound_b
    rw [← add_assoc]
    exact Nat.add_le_add hcomb hrest
  refine le_trans h.arena_le ?_
  have hwf := h.phase_wf
  cases hph : st.phase with
  | idle => simpa [pendingAlloc, hph] using hsum_all
  | copy _ _ _ _ => simpa [pendingAlloc, hph] using hsum_all
  | commit _ _ _ => simpa [pendingAlloc, hph] using hsum_all
  | pickG b bs oi ni td =>
    simp only [hph] at hwf
    have hni : ni ≤ B b := by
      have hac := h.acct_le b hwf.1
      simp only [bucketAccounted, hph, ↓reduceIte] at hac
      omega
    simpa [pendingAlloc, hph] using hwith_pending b ni hwf.1 (by omega) hni
  | insertG b bs oi ni td rem failed =>
    simp only [hph] at hwf
    have hni : ni ≤ B b := by
      have hac := h.acct_le b hwf.1
      simp only [bucketAccounted, hph, ↓reduceIte] at hac
      omega
    simpa [pendingAlloc, hph] using hwith_pending b ni hwf.1 (by omega) hni
  | clearG b bs oi ni td rem =>
    simp only [hph] at hwf
    have hni : ni ≤ B b := by
      have hac := h.acct_le b hwf.1
      simp only [bucketAccounted, hph, ↓reduceIte] at hac
      omega
    simpa [pendingAlloc, hph] using hwith_pending b ni hwf.1 (by omega) hni

/-- `arrive i` preserves `SizeArenaInv` when `bucketAccounted st i + 1 ≤ B i`. -/
theorem SizeArenaInv.arrive {s i : ℕ} {B : ℕ → ℕ} {st : IdealWorker}
    (h : SizeArenaInv s B st) (hi : bucketAccounted st i + 1 ≤ B i) :
    SizeArenaInv s B (st.arrive i) := by
  have hpot_eq : ∀ j, bucketArenaPot ((st.arrive i).buckets j) = bucketArenaPot (st.buckets j) := by
    intro j; by_cases hji : j = i
    · subst hji; simp [IdealWorker.arrive, bucketArenaPot]
    · simp [IdealWorker.arrive, Function.update_of_ne hji]
  have halloc_eq : ∀ j ni, allocArena ((st.arrive i).buckets j) ni = allocArena (st.buckets j) ni := by
    intro j ni; by_cases hji : j = i
    · subst hji; simp [IdealWorker.arrive, allocArena]
    · simp [IdealWorker.arrive, Function.update_of_ne hji]
  have hinst_eq : ∀ j, ((st.arrive i).buckets j).installed = (st.buckets j).installed := by
    intro j; by_cases hji : j = i
    · subst hji; simp [IdealWorker.arrive]
    · simp [IdealWorker.arrive, Function.update_of_ne hji]
  have hcap_eq : ∀ j, ((st.arrive i).buckets j).capExp = (st.buckets j).capExp := by
    intro j; by_cases hji : j = i
    · subst hji; simp [IdealWorker.arrive]
    · simp [IdealWorker.arrive, Function.update_of_ne hji]
  refine ⟨?_, fun j hj e he => h.cap_le j hj e (by rwa [hcap_eq] at he), ?_, ?_⟩
  · intro j hj
    by_cases hji : j = i
    · subst hji
      have : bucketAccounted (st.arrive j) j = bucketAccounted st j + 1 := by
        simp only [bucketAccounted, IdealWorker.arrive, Function.update_self]; omega
      omega
    · have : bucketAccounted (st.arrive i) j = bucketAccounted st j := by
        simp [bucketAccounted, IdealWorker.arrive, Function.update_of_ne hji]
      rw [this]; exact h.acct_le j hj
  · have hwf := h.phase_wf
    have hph_eq : (st.arrive i).phase = st.phase := rfl
    rw [hph_eq]
    cases hph : st.phase <;> simp only [hph, hinst_eq] at hwf ⊢ <;> exact hwf
  · have hpa : pendingAlloc (st.arrive i) = pendingAlloc st := by
      unfold pendingAlloc
      change (match st.phase with
        | .pickG b _ _ ni _ => (allocArena ((st.arrive i).buckets b) ni).1
        | .insertG b _ _ ni _ _ _ => (allocArena ((st.arrive i).buckets b) ni).1
        | .clearG b _ _ ni _ _ => (allocArena ((st.arrive i).buckets b) ni).1
        | .idle | .copy _ _ _ _ | .commit _ _ _ => 0) = _
      cases st.phase <;> simp [halloc_eq]
    have harena_eq : (st.arrive i).arenaUsed = st.arenaUsed := rfl
    rw [harena_eq, hpa]
    simpa only [hpot_eq] using h.arena_le

/-- `bgStep` preserves `SizeArenaInv` (given `WorkerInv`). -/
theorem SizeArenaInv.bgStep {s : ℕ} {B : ℕ → ℕ} (bw : ℕ → ℕ)
    (oracle : IdealWorker → Bool × ℕ) {st : IdealWorker}
    (hinv : WorkerInv s st) (h : SizeArenaInv s B st) :
    SizeArenaInv s B (st.bgStep bw oracle).1 := by
  have hwf := h.phase_wf
  unfold IdealWorker.bgStep
  cases hph : st.phase with
  | idle =>
    cases hq : st.queue with
    | nil => simpa [hph, hq] using h
    | cons i rest =>
      dsimp only
      have hi_lt := hinv.queue_lt i (by simp [hq])
      have hi_pos := hinv.queue_pos i (by simp [hq])
      refine ⟨?_, ?_, ⟨hi_lt, by simp, hi_pos, le_refl _⟩, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji
          have := h.acct_le j hj
          simp only [bucketAccounted, hph, Function.update_self, ↓reduceIte] at this ⊢
          omega
        · have := h.acct_le j hj
          have hne : i ≠ j := Ne.symm hji
          simp only [bucketAccounted, hph, Function.update_of_ne hji, hne, ↓reduceIte] at this ⊢
          exact this
      · intro j hj e he
        by_cases hji : j = i
        · subst hji; simp only [Function.update_self] at he; exact h.cap_le j hj e he
        · simp only [Function.update_of_ne hji] at he; exact h.cap_le j hj e he
      · have hpot : ∀ j, bucketArenaPot
            (Function.update st.buckets i { (st.buckets i) with pending := 0 } j) =
            bucketArenaPot (st.buckets j) := fun j => by
          by_cases hji : j = i
          · subst hji; simp [bucketArenaPot]
          · simp [Function.update_of_ne hji]
        simpa [pendingAlloc, hph, hpot] using h.arena_le
  | copy i bs oi rem =>
    simp only [hph] at hwf
    cases rem with
    | zero =>
      dsimp only
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, rfl⟩, ?_⟩
      have ha := h.arena_le
      simp only [pendingAlloc, hph, zero_add] at ha ⊢
      omega
    | succ r =>
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, by omega⟩, by simpa [pendingAlloc, hph] using h.arena_le⟩
  | pickG i bs oi ni td =>
    simp only [hph] at hwf
    refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
      ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2, by split_ifs <;> omega⟩,
      by simpa [pendingAlloc, hph] using h.arena_le⟩
  | insertG i bs oi ni td rem failed =>
    simp only [hph] at hwf
    cases rem with
    | zero =>
      dsimp only
      split_ifs
      · refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
          ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, le_refl _⟩,
          by simpa [pendingAlloc, hph] using h.arena_le⟩
      · have hni_le : ni ≤ B i := by
          have := h.acct_le i hwf.1
          simp only [bucketAccounted, hph, ↓reduceIte] at this
          omega
        let bi := st.buckets i
        let bi' : IdealBucket :=
          { bi with
            installed := ni,
            capExp := (allocArena bi ni).2.1,
            hasAlt := (allocArena bi ni).2.2 }
        refine ⟨?_, ?_, ⟨hwf.1, hwf.2.2.1, by omega⟩, ?_⟩
        · intro j hj
          by_cases hji : j = i
          · subst hji
            have := h.acct_le j hj
            simp only [bucketAccounted, hph, Function.update_self, ↓reduceIte] at this ⊢
            omega
          · have := h.acct_le j hj
            have hne : i ≠ j := Ne.symm hji
            simp only [bucketAccounted, hph, hne, ↓reduceIte, add_zero] at this
            simp only [bucketAccounted, Function.update_of_ne hji, add_zero]
            exact this
        · intro j hj e he
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self] at he
            exact allocArena_cap_le bi (by omega) hni_le (h.cap_le j hj) e he
          · simp only [Function.update_of_ne hji] at he
            exact h.cap_le j hj e he
        · have hmem : i ∈ Finset.range s := Finset.mem_range.mpr hwf.1
          have ha := h.arena_le
          simp only [pendingAlloc, hph, zero_add] at ha ⊢
          rw [← Finset.add_sum_erase _ _ hmem] at ha ⊢
          have hcongr : ∑ x ∈ (Finset.range s).erase i,
              bucketArenaPot (Function.update st.buckets i bi' x) =
              ∑ x ∈ (Finset.range s).erase i, bucketArenaPot (st.buckets x) :=
            Finset.sum_congr rfl fun x hx => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
          change st.arenaUsed ≤
            bucketArenaPot (Function.update st.buckets i bi' i) +
              ∑ x ∈ (Finset.range s).erase i, bucketArenaPot (Function.update st.buckets i bi' x)
          rw [Function.update_self, hcongr]
          have hpot := allocArena_pot_le bi ni
          dsimp only at hpot
          have h1 : (allocArena bi ni).1 + bucketArenaPot bi ≤ bucketArenaPot bi' := by
            rw [add_comm]; exact hpot
          calc st.arenaUsed
              ≤ (allocArena bi ni).1 + (bucketArenaPot bi +
                  ∑ x ∈ (Finset.range s).erase i, bucketArenaPot (st.buckets x)) := ha
            _ = ((allocArena bi ni).1 + bucketArenaPot bi) +
                  ∑ x ∈ (Finset.range s).erase i, bucketArenaPot (st.buckets x) := by rw [add_assoc]
            _ ≤ bucketArenaPot bi' +
                  ∑ x ∈ (Finset.range s).erase i, bucketArenaPot (st.buckets x) :=
                Nat.add_le_add_right h1 _
    | succ r =>
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, by omega⟩,
        by simpa [pendingAlloc, hph] using h.arena_le⟩
  | clearG i bs oi ni td rem =>
    simp only [hph] at hwf
    cases rem with
    | zero =>
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1⟩,
        by simpa [pendingAlloc, hph] using h.arena_le⟩
    | succ r =>
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, by omega⟩,
        by simpa [pendingAlloc, hph] using h.arena_le⟩
  | commit i bs rem =>
    simp only [hph] at hwf
    cases rem with
    | zero =>
      dsimp only
      split_ifs
      · refine ⟨fun j hj => by
          by_cases hji : j = i
          · subst hji; simpa [bucketAccounted, hph] using h.acct_le j hj
          · simpa [bucketAccounted, hph, Function.update_of_ne hji] using h.acct_le j hj,
          fun j hj e he => by
            by_cases hji : j = i
            · subst hji; simp only [Function.update_self] at he; exact h.cap_le j hj e he
            · simp only [Function.update_of_ne hji] at he; exact h.cap_le j hj e he,
          trivial, ?_⟩
        have hpot : ∀ j, bucketArenaPot
            (Function.update st.buckets i { (st.buckets i) with inQueue := false } j) =
            bucketArenaPot (st.buckets j) := fun j => by
          by_cases hji : j = i
          · subst hji; simp [bucketArenaPot]
          · simp [Function.update_of_ne hji]
        simpa [pendingAlloc, hph, hpot] using h.arena_le
      · rw [Function.update_eq_self]
        exact ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj,
          h.cap_le, trivial, by simpa [pendingAlloc, hph] using h.arena_le⟩
    | succ r =>
      refine ⟨fun j hj => by simpa [bucketAccounted, hph] using h.acct_le j hj, h.cap_le,
        ⟨hwf.1, hwf.2.1, by omega⟩, by simpa [pendingAlloc, hph] using h.arena_le⟩

/-! ### 2. Amortized busy-step potential and pending-weight conservation -/

/-- Potential slack `stepSlack M ph` verifying `busySteps + stepSlack M ph ≤ 9 * trialWork + 3 * M`. -/
def stepSlack (M : ℕ) : IdealPhase → ℕ
  | .idle => 3 * M
  | .copy _ bs oi rem => 3 * M - (oi + bs + 1 - rem)
  | .pickG _ _ _ ni td => if td = 0 then 3 * M - (ni + 2) else 3 * M
  | .insertG _ _ _ ni _ rem _ => 3 * M + rem + 2 * ni + 2
  | .clearG _ _ _ _ _ rem => 3 * M + rem + 1
  | .commit _ _ rem => 3 * M + rem + 1

/-- Single busy `bgStep` potential inequality:
`1 + stepSlack M st'.phase ≤ stepSlack M st.phase + 9 * (st'.trialWork - st.trialWork)`. -/
theorem stepSlack_bgStep {s M : ℕ} {B : ℕ → ℕ} (oracle : IdealWorker → Bool × ℕ)
    {st : IdealWorker} (hM : 1 ≤ M) (hBM : ∀ i < s, B i ≤ M)
    (hinv : WorkerInv s st) (hsa : SizeArenaInv s B st)
    (hbusy : (st.bgStep B oracle).2.1 = true) :
    1 + stepSlack M (st.bgStep B oracle).1.phase ≤
      stepSlack M st.phase + 9 * ((st.bgStep B oracle).1.trialWork - st.trialWork) := by
  have hwf := hsa.phase_wf
  unfold IdealWorker.bgStep at hbusy ⊢
  cases hph : st.phase with
  | idle =>
    cases hq : st.queue with
    | nil => simp [hph, hq] at hbusy
    | cons i rest =>
      have hi_lt := hinv.queue_lt i (by simp [hq])
      have hi_acct := hsa.acct_le i hi_lt
      simp only [bucketAccounted, hph, add_zero] at hi_acct
      have hiM := hBM i hi_lt
      simp only [stepSlack, Nat.sub_self, mul_zero, add_zero]
      omega
  | copy i bs oi rem =>
    simp only [hph] at hwf
    have hi_acct := hsa.acct_le i hwf.1
    simp only [bucketAccounted, hph, ↓reduceIte] at hi_acct
    have hiM := hBM i hwf.1
    cases rem with
    | zero =>
      simp only [stepSlack, ↓reduceIte, Nat.sub_self, mul_zero, add_zero]
      omega
    | succ r =>
      simp only [stepSlack, Nat.sub_self, mul_zero, add_zero]
      omega
  | pickG i bs oi ni td =>
    simp only [hph] at hwf
    have hi_acct := hsa.acct_le i hwf.1
    simp only [bucketAccounted, hph, ↓reduceIte] at hi_acct
    have hiM := hBM i hwf.1
    have hni_le_Bi : ni ≤ B i := by omega
    have hni_pos : 1 ≤ ni := by omega
    simp only [stepSlack, Nat.add_sub_cancel_left]
    split_ifs <;> omega
  | insertG i bs oi ni td rem failed =>
    simp only [hph] at hwf
    have hi_acct := hsa.acct_le i hwf.1
    simp only [bucketAccounted, hph, ↓reduceIte] at hi_acct
    have hiM := hBM i hwf.1
    cases rem with
    | zero =>
      cases failed <;> simp only [stepSlack, Bool.false_eq_true, ↓reduceIte,
        Nat.sub_self, mul_zero, add_zero] <;> omega
    | succ r =>
      simp only [stepSlack, Nat.sub_self, mul_zero, add_zero]; omega
  | clearG i bs oi ni td rem =>
    simp only [hph] at hwf
    cases rem with
    | zero =>
      dsimp only [stepSlack]
      simp only [Nat.sub_self, mul_zero, add_zero]
      split_ifs <;> omega
    | succ r =>
      dsimp only [stepSlack]; simp only [Nat.sub_self, mul_zero, add_zero]; omega
  | commit i bs rem =>
    cases rem with
    | zero =>
      dsimp only
      simp only [stepSlack, Nat.sub_self, mul_zero, add_zero]; omega
    | succ r =>
      simp only [stepSlack, Nat.sub_self, mul_zero, add_zero]; omega

/-- Uncommitted pending weight: sum of `B i` over all pending keys and any currently active
uncommitted batch (i.e. before `insertG` finishes with `failed = false`). -/
def pendingWeight (B : ℕ → ℕ) (s : ℕ) (st : IdealWorker) : ℕ :=
  (match st.phase with
    | .copy i bs _ _ => bs * B i
    | .pickG i bs _ _ _ => bs * B i
    | .insertG i bs _ _ _ _ _ => bs * B i
    | .clearG i bs _ _ _ _ => bs * B i
    | .idle | .commit _ _ _ => 0) +
  ∑ i ∈ Finset.range s, (st.buckets i).pending * B i

theorem pendingWeight_eq_zero_of_isIdle {B : ℕ → ℕ} {s : ℕ} {st : IdealWorker}
    (hinv : WorkerInv s st) (hidle : st.isIdle) : pendingWeight B s st = 0 := by
  obtain ⟨_, hpend, _⟩ := hinv.qSize_eq_zero_of_isIdle hidle
  simp [pendingWeight, hidle.1, hpend]

theorem pendingWeight_arrive {B : ℕ → ℕ} {s i : ℕ} (hi : i < s) (st : IdealWorker) :
    pendingWeight B s (st.arrive i) = pendingWeight B s st + B i := by
  unfold pendingWeight
  have hmem : i ∈ Finset.range s := Finset.mem_range.mpr hi
  have hsum : ∑ j ∈ Finset.range s, ((st.arrive i).buckets j).pending * B j =
      (∑ j ∈ Finset.range s, (st.buckets j).pending * B j) + B i := by
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
    have hcongr : ∑ j ∈ (Finset.range s).erase i, ((st.arrive i).buckets j).pending * B j =
        ∑ j ∈ (Finset.range s).erase i, (st.buckets j).pending * B j :=
      Finset.sum_congr rfl fun j hj => by
        simp [IdealWorker.arrive, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hcongr]
    simp only [IdealWorker.arrive, Function.update_self]
    ring
  simp only [IdealWorker.arrive] at hsum ⊢
  omega

/-- Indicator of a succeeding rehash completion (transition `insertG 0 false → commit`), weighted
by `B i`. -/
def commitWeight (B : ℕ → ℕ) (st : IdealWorker) : ℕ :=
  match st.phase with
  | .insertG i _ _ _ _ 0 false => B i
  | _ => 0

theorem pendingWeight_bgStep {B : ℕ → ℕ} {s : ℕ} (oracle : IdealWorker → Bool × ℕ)
    {st : IdealWorker} (hinv : WorkerInv s st) :
    pendingWeight B s (st.bgStep B oracle).1 + commitWeight B st ≤ pendingWeight B s st := by
  unfold IdealWorker.bgStep pendingWeight commitWeight
  cases hph : st.phase with
  | idle =>
    cases hq : st.queue with
    | nil => simp [hph]
    | cons i rest =>
      dsimp only
      have hi_lt := hinv.queue_lt i (by simp [hq])
      have hmem : i ∈ Finset.range s := Finset.mem_range.mpr hi_lt
      rw [← Finset.add_sum_erase _ _ hmem]
      conv_rhs => rw [← Finset.add_sum_erase _ _ hmem]
      have hcongr : ∑ j ∈ (Finset.range s).erase i,
          (Function.update st.buckets i { (st.buckets i) with pending := 0 } j).pending * B j =
          ∑ j ∈ (Finset.range s).erase i, (st.buckets j).pending * B j :=
        Finset.sum_congr rfl fun j hj => by
          simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      simp only [Function.update_self, zero_mul, zero_add, hcongr]; omega
  | copy i bs oi rem => cases rem <;> simp
  | pickG i bs oi ni td => simp
  | insertG i bs oi ni td rem failed =>
    cases rem with
    | zero =>
      cases failed with
      | true => simp
      | false =>
        dsimp only
        have ⟨_, _, _, hbs⟩ := hinv.active_wf i (by simp [hph, IdealPhase.activeBucket])
        simp only [hph, IdealPhase.activeBatch] at hbs
        let bi := st.buckets i
        let bi' : IdealBucket :=
          { bi with
            installed := ni,
            capExp := (allocArena bi ni).2.1,
            hasAlt := (allocArena bi ni).2.2 }
        have hpend_eq : ∀ j, (Function.update st.buckets i bi' j).pending = (st.buckets j).pending :=
          fun j => by by_cases h : j = i <;> simp [h, bi', bi]
        change (0 + ∑ j ∈ Finset.range s, (Function.update st.buckets i bi' j).pending * B j) + B i ≤
          bs * B i + ∑ j ∈ Finset.range s, (st.buckets j).pending * B j
        simp only [hpend_eq, zero_add]
        have hle : B i ≤ bs * B i := Nat.le_mul_of_pos_left _ hbs
        omega
    | succ r => simp
  | clearG i bs oi ni td rem => cases rem <;> simp
  | commit i bs rem =>
    cases rem with
    | zero =>
      dsimp only
      split_ifs
      · have hpend_eq : ∀ j,
            (Function.update st.buckets i { (st.buckets i) with inQueue := false } j).pending =
            (st.buckets j).pending := fun j => by by_cases h : j = i <;> simp [h]
        simp [hpend_eq]
      · rw [Function.update_eq_self]; simp
    | succ r => simp

/-! ### 3. Running `C` background steps and last-idle-time extraction -/

/-- Run `n` background steps, returning `(finalState, allBusy)`. -/
def runBgSteps (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ) :
    ℕ → IdealWorker → IdealWorker × Bool
  | 0, st => (st, true)
  | n + 1, st =>
    let (st1, busy1, _) := st.bgStep bw oracle
    let (st2, busy2) := runBgSteps bw oracle n st1
    (st2, busy1 && busy2)

/-- Once the worker is idle, `bgStep` leaves it idle with `wasBusy = false`. -/
theorem bgStep_of_isIdle (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ) {st : IdealWorker}
    (hidle : st.isIdle) : st.bgStep bw oracle = (st, false, false) := by
  simp [IdealWorker.bgStep, hidle.1, hidle.2]

/-- If `runBgSteps` has `allBusy = false`, then the final state is idle (once idle, it stays
idle because no arrivals occur during `runBgSteps`). -/
theorem runBgSteps_idle_of_not_allBusy (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ) :
    ∀ n st, (runBgSteps bw oracle n st).2 = false → (runBgSteps bw oracle n st).1.isIdle
  | 0, _, h => by simp [runBgSteps] at h
  | n + 1, st, h => by
    simp only [runBgSteps] at h ⊢
    rcases h1 : st.bgStep bw oracle with ⟨st1, busy1, u1⟩
    simp only [h1] at h ⊢
    cases busy1 with
    | false =>
      have hidle1 : st1.isIdle := by
        unfold IdealWorker.bgStep at h1
        cases hph : st.phase <;> simp only [hph] at h1
        · cases hq : st.queue <;> simp only [hq] at h1
          · injection h1 with hst _; subst hst; exact ⟨hph, hq⟩
          · simp at h1
        · cases ‹ℕ› <;> simp at h1
        · simp at h1
        · cases ‹ℕ› <;> simp at h1; split_ifs at h1 <;> simp at h1
        · cases ‹ℕ› <;> simp at h1
        · cases ‹ℕ› <;> simp at h1
      -- Since `st1` is idle, every subsequent `bgStep` keeps it idle.
      have hstay : ∀ m s', s'.isIdle → (runBgSteps bw oracle m s').1.isIdle := by
        intro m
        induction m with
        | zero => intro s' hs'; exact hs'
        | succ m ih =>
          intro s' hs'
          simp only [runBgSteps, bgStep_of_isIdle bw oracle hs']
          exact ih s' hs'
      exact hstay n st1 hidle1
    | true =>
      simp only [Bool.true_and] at h
      exact runBgSteps_idle_of_not_allBusy bw oracle n st1 h

/-- Clean recursive trace of states after each arrival `0, 1, ..., arrs.length`:
`workerTrace bw oracle arrs t` is `(stateAfter t arrivals, allBusyDuringStep t)` where `t = 0`
gives `(IdealWorker.empty, false)`. -/
def workerTrace (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ) (arrs : List ℕ) :
    ℕ → IdealWorker × Bool
  | 0 => (IdealWorker.empty, false)
  | t + 1 =>
    let stPrev := (workerTrace bw oracle arrs t).1
    match arrs[t]? with
    | none => (stPrev, false)
    | some b => runBgSteps bw oracle dictCbg (stPrev.arrive b)

theorem workerTrace_qSize_le_succ (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (arrs : List ℕ) (t : ℕ) :
    (workerTrace bw oracle arrs (t + 1)).1.qSize ≤ (workerTrace bw oracle arrs t).1.qSize + 1 := by
  have hbg : ∀ n st, (runBgSteps bw oracle n st).1.qSize ≤ st.qSize := by
    intro n
    induction n with
    | zero => intro st; exact le_refl _
    | succ n ih =>
      intro st
      simp only [runBgSteps]
      refine le_trans (ih _) ?_
      unfold IdealWorker.bgStep
      cases st.phase with
      | idle => cases st.queue <;> simp
      | copy _ _ _ rem => cases rem <;> simp
      | pickG _ _ _ _ _ => simp
      | insertG _ _ _ _ _ rem _ => cases rem <;> simp; split_ifs <;> simp
      | clearG _ _ _ _ _ rem => cases rem <;> simp
      | commit _ _ rem => cases rem with | zero => dsimp only; omega | succ _ => simp
  simp only [workerTrace]
  cases arrs[t]? with
  | none => dsimp only; omega
  | some b => dsimp only; exact le_trans (hbg _ _) (by simp [IdealWorker.arrive])

/-- **Last-idle-time extraction**: if `qSize > W` at time `t₂ ≤ arrs.length`, then there exists
`t₁ < t₂` such that:
1. `(workerTrace bw oracle arrs t₁).1.isIdle` (hence `qSize = 0`),
2. `W < t₂ - t₁`, and
3. for every `t` with `t₁ < t ≤ t₂`, `(workerTrace bw oracle arrs t).2 = true` (all `dictCbg`
   background steps in step `t` were busy). -/
theorem exists_last_idle_interval {s W : ℕ} (bw : ℕ → ℕ) (oracle : IdealWorker → Bool × ℕ)
    (arrs : List ℕ) (harrs : ∀ b ∈ arrs, b < s) {t₂ : ℕ} (ht₂ : t₂ ≤ arrs.length)
    (hq : W < (workerTrace bw oracle arrs t₂).1.qSize) :
    ∃ t₁ < t₂,
      (workerTrace bw oracle arrs t₁).1.isIdle ∧
      W < t₂ - t₁ ∧
      ∀ t, t₁ < t → t ≤ t₂ → (workerTrace bw oracle arrs t).2 = true := by
  -- Every `t` maintains `WorkerInv s`.
  have hinv_all : ∀ t, WorkerInv s (workerTrace bw oracle arrs t).1 := by
    have hbg : ∀ n st, WorkerInv s st → WorkerInv s (runBgSteps bw oracle n st).1 := by
      intro n
      induction n with
      | zero => intro st h; exact h
      | succ n ih => intro st h; exact ih _ (h.bgStep bw oracle)
    intro t
    induction t with
    | zero => exact WorkerInv.empty s
    | succ t ih =>
      simp only [workerTrace]
      cases hget : arrs[t]? with
      | none => exact ih
      | some b => exact hbg _ _ (ih.arrive (harrs b (List.mem_of_getElem? hget)))
  -- Set of times `≤ t₂` where `allBusy = false` (always contains `0`).
  let S := (Finset.range (t₂ + 1)).filter fun t => (workerTrace bw oracle arrs t).2 = false
  have h0_mem : 0 ∈ S := by simp [S, workerTrace]
  let t₁ := S.max' ⟨0, h0_mem⟩
  have ht₁_mem : t₁ ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at ht₁_mem
  have ht₁_le : t₁ ≤ t₂ := by omega
  have ht₁_idle : (workerTrace bw oracle arrs t₁).1.isIdle := by
    rcases Nat.eq_zero_or_pos t₁ with h0 | hpos
    · rw [h0]; exact ⟨rfl, rfl⟩
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hfalse : (workerTrace bw oracle arrs u.succ).2 = false := by
        rw [← hu]; exact ht₁_mem.2
      rw [hu]
      simp only [workerTrace] at hfalse ⊢
      have hu_lt : u < arrs.length := by omega
      rw [List.getElem?_eq_getElem hu_lt] at hfalse ⊢
      exact runBgSteps_idle_of_not_allBusy bw oracle dictCbg _ hfalse
  have hq_t₁ : (workerTrace bw oracle arrs t₁).1.qSize = 0 :=
    ((hinv_all t₁).qSize_eq_zero_of_isIdle ht₁_idle).1
  have ht₁_lt : t₁ < t₂ := by
    by_contra hge
    have heq : t₁ = t₂ := by omega
    rw [heq] at hq_t₁; omega
  have hdiff : (workerTrace bw oracle arrs t₂).1.qSize ≤
      (workerTrace bw oracle arrs t₁).1.qSize + (t₂ - t₁) := by
    have hstep : ∀ d, (workerTrace bw oracle arrs (t₁ + d)).1.qSize ≤
        (workerTrace bw oracle arrs t₁).1.qSize + d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 := workerTrace_qSize_le_succ bw oracle arrs (t₁ + d)
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
        omega
    simpa [Nat.add_sub_cancel' ht₁_le] using hstep (t₂ - t₁)
  refine ⟨t₁, ht₁_lt, ht₁_idle, by omega, ?_⟩
  intro t hgt hle
  by_contra hnb
  have hfalse : (workerTrace bw oracle arrs t).2 = false := by
    cases h : (workerTrace bw oracle arrs t).2 <;> simp_all
  have ht_mem : t ∈ S := by simp [S, hfalse]; omega
  have : t ≤ t₁ := Finset.le_max' S t ht_mem
  omega

end Vizing.Dict
