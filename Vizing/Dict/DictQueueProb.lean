module

public import Vizing.Dict.DictProb
public import Vizing.Dict.ModelBounds
import Mathlib.Tactic

/-!
# Queue, overflow-table, and combined bad-event bounds over `WordRAM.coins`

Completes the tape-level probabilistic analysis of `dictCreateBig` + `dictRunOps` over
`WordRAM.coins`:

1. Pure tape-fed ideal worker simulation (`simIdealTrace`, `simActiveQSuper`, `simQSet`)
   matching `DictBigState` lockstep under `BigFastInv`, with locality, shift equivariance,
   `WorkerInv`, `SizeArenaInv`, and last-idle-time extraction.
2. Interval arrival-weight bound from `¬ Bad_blocks` and busy-step `trialWork` lower bound
   from `ModelBounds.stepSlack_bgStep`.
3. `Bad_queue` bound over `WordRAM.coins` (`coins_simIdealTrace_badQueue_le`:
   `≤ C_badQueue / k^8`) via `ProbModel.fin_adaptive_geom_tail_le` and
   `ProbModel.exp_badQueue_interval_le`.
4. `Bad_hq_Q` bound over `WordRAM.coins` via `swapBlocks` + `coins_samplePolyCoeffs_subuniform`
   + `ProbModel.card_badQ_le` (`≤ (dictDQ + 4) / k^8`), and the combined `DictBadEvent`
   bound `coins_dictBadEvent_le` (`≤ C_dictFail / k^7`).
-/

@[expose] public section

open WordRAM MeasureTheory Finset

namespace Vizing.Dict

/-! ### 1. Pure tape-fed ideal simulation (`simIdealTrace`) -/

/-- Pure bucket entries of bucket `b` after `t` arrivals `arrs`, in strictly decreasing
1-based pool order (matching `DictInv.bucketEntries`). -/
def simBucketEntries (arrs : List ℕ) (t b : ℕ) : List ℕ :=
  ((List.range t).reverse.map (· + 1)).filter fun e => decide (arrs.getD (e - 1) 0 = b)

/-- Active snapshot of bucket `b` after `t` arrivals (matching `DictInv.activeSnap`). -/
def simActiveSnap (arrs : List ℕ) (t : ℕ) (iw : IdealWorker) (b : ℕ) : List ℕ :=
  (simBucketEntries arrs t b).drop (iw.buckets b).pending

/-- Pure oracle outcome for `.pickG` on `simIdealTrace`, matching `DictSim.pickOracleRes`. -/
def simPickOracle (zVals arrs : List ℕ) (P t g1 g2 : ℕ) (iw : IdealWorker) : Bool × ℕ :=
  match iw.phase with
  | .pickG b _ _ ni _ =>
    let snap := simActiveSnap arrs t iw b
    let ncap := nextPow2 ni
    match firstCollIdx (fun r => secSlotVal P g1 g2 (zVals.getD (snap.getD r 0 - 1) 0) ncap) ni with
    | none => (true, ni)
    | some c => (false, c)
  | _ => (true, 0)

/-- One pure tape-fed background step: reads `4 * M * w` random bits iff `iw.phase` is `.pickG`. -/
def simBgStep (zVals arrs : List ℕ) (bw : ℕ → ℕ) (w bk q M P t : ℕ)
    (ω : ℕ → Bool) (iw : IdealWorker) (pos : ℕ) : IdealWorker × Bool × ℕ :=
  match iw.phase with
  | .pickG _ _ _ _ _ =>
    let r := pickSecParamsPure ω pos w bk q M P
    let step := iw.bgStep bw (fun _ => simPickOracle zVals arrs P t r.1 r.2.1 iw)
    (step.1, step.2.1, r.2.2)
  | _ =>
    let step := iw.bgStep bw (fun _ => (true, 0))
    (step.1, step.2.1, pos)

/-- Run `n` pure tape-fed background steps, tracking `(iw', allBusy, pos')`. -/
def simRunBgSteps (zVals arrs : List ℕ) (bw : ℕ → ℕ) (w bk q M P t : ℕ) (ω : ℕ → Bool) :
    ℕ → IdealWorker → ℕ → IdealWorker × Bool × ℕ
  | 0, iw, pos => (iw, true, pos)
  | n + 1, iw, pos =>
    let s1 := simBgStep zVals arrs bw w bk q M P t ω iw pos
    let s2 := simRunBgSteps zVals arrs bw w bk q M P t ω n s1.1 s1.2.2
    (s2.1, s1.2.1 && s2.2.1, s2.2.2)

/-- Pure tape-fed ideal worker trace after `t` arrivals (`0 ≤ t ≤ arrs.length`),
returning `(iw, allBusyDuringStep_t, pos)`. -/
def simIdealTrace (zVals arrs : List ℕ) (bw : ℕ → ℕ) (w bk q M P : ℕ)
    (ω : ℕ → Bool) (pos0 : ℕ) : ℕ → IdealWorker × Bool × ℕ
  | 0 => (IdealWorker.empty, false, pos0)
  | t + 1 =>
    let prev := simIdealTrace zVals arrs bw w bk q M P ω pos0 t
    match arrs[t]? with
    | none => (prev.1, false, prev.2.2)
    | some b => simRunBgSteps zVals arrs bw w bk q M P (t + 1) ω dictCbg (prev.1.arrive b) prev.2.2

/-- Superset of `activeQEntries` computed purely from `(arrs, t, iw)` (independent of `h_Q`). -/
def simActiveQSuper (arrs : List ℕ) (t : ℕ) (iw : IdealWorker) : Finset ℕ :=
  (Finset.Icc 1 t).filter fun e =>
    let b := arrs.getD (e - 1) 0
    let pend := (iw.buckets b).pending
    let bEntries := simBucketEntries arrs t b
    e ∈ bEntries.take pend ∨
      (iw.phase.activeBucket = some b ∧
        e ∈ (bEntries.drop pend).take iw.phase.activeBatch)

/-- `ZMod P` image of `simActiveQSuper` at time `t`. -/
def simQSet {P : ℕ} (zSeq : List (ZMod P)) (arrs : List ℕ) (t : ℕ) (iw : IdealWorker) :
    Finset (ZMod P) :=
  (simActiveQSuper arrs t iw).image fun e => zSeq.getD (e - 1) 0

theorem randLimbsList_congr {ω₁ ω₂ : ℕ → Bool} {pos w b n : ℕ} (hbkw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + n * w → ω₁ i = ω₂ i) :
    randLimbsList ω₁ pos w b n = randLimbsList ω₂ pos w b n := by
  unfold randLimbsList
  congr 1; funext i
  apply readWord_congr; intro j hj1 hj2
  have hi := i.2
  exact h j (by omega) (by nlinarith)

theorem randBitsList_congr {ω₁ ω₂ : ℕ → Bool} {pos w b n bits : ℕ} (hbkw : b ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + n * w → ω₁ i = ω₂ i) :
    randBitsList ω₁ pos w b n bits = randBitsList ω₂ pos w b n bits := by
  unfold randBitsList
  rw [randLimbsList_congr hbkw h]

theorem findPrimePure_congr {ω₁ ω₂ : ℕ → Bool} {pos w b q cands mrRounds : ℕ} (hbw : b ≤ w)
    (h : ∀ i, i < (findPrimePure ω₁ pos w b q cands mrRounds).2.2 → ω₂ i = ω₁ i) :
    findPrimePure ω₁ pos w b q cands mrRounds = findPrimePure ω₂ pos w b q cands mrRounds := by
  have hdet := findPrimePure_prefixDet pos w b q cands mrRounds hbw rfl h
  simp only [Option.some.injEq, Prod.mk.injEq] at hdet
  rcases h1 : findPrimePure ω₁ pos w b q cands mrRounds with ⟨a1, b1, c1⟩
  rcases h2 : findPrimePure ω₂ pos w b q cands mrRounds with ⟨a2, b2, c2⟩
  rw [h1, h2] at hdet
  obtain ⟨hc, ha, hb⟩ := hdet
  dsimp only at hc ha hb
  rw [ha, hb, hc]

theorem samplePolyCoeffsPure_shift_zero (ω : ℕ → Bool) (s w b logp M P trials d : ℕ) :
    let r0 := samplePolyCoeffsPure (fun i => ω (s + i)) 0 w b logp M P trials d
    let rs := samplePolyCoeffsPure ω s w b logp M P trials d
    rs.1 = r0.1 ∧ rs.2.1 = r0.2.1 ∧ rs.2.2 = s + r0.2.2 := by
  have hsh := samplePolyCoeffsPure_shift ω s 0 w b logp M P trials d
  rw [add_zero] at hsh
  have hp0 := samplePolyCoeffsPure_pos (fun i => ω (s + i)) 0 w b logp M P trials d
  have hps := samplePolyCoeffsPure_pos ω s w b logp M P trials d
  refine ⟨(congrArg Prod.fst hsh).symm, (congrArg (fun x => x.2.1) hsh).symm, ?_⟩
  omega

theorem drawA1A2Pure_congr {ω₁ ω₂ : ℕ → Bool} {pos w bWord bk q : ℕ} {a10 a20 : List ℕ}
    (hbkw : bk ≤ w) (hbww : bWord ≤ w)
    (h : ∀ i, pos ≤ i → i < (drawA1A2Pure ω₁ pos w bWord bk q a10 a20).2.2 → ω₁ i = ω₂ i) :
    drawA1A2Pure ω₁ pos w bWord bk q a10 a20 = drawA1A2Pure ω₂ pos w bWord bk q a10 a20 := by
  unfold drawA1A2Pure at h ⊢
  split_ifs with hlt
  · simp only [hlt, ↓reduceIte] at h
    have h1 := randBitsList_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := bk)
      (n := 48) (bits := 48 * bk) hbkw fun i hi1 hi2 => h i hi1 (by omega)
    have h2 := randBitsList_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + 48 * w) (w := w) (b := bk)
      (n := 48) (bits := 48 * bk) hbkw fun i hi1 hi2 => h i (by omega) (by omega)
    rw [h1, h2]
  · simp only [hlt, ↓reduceIte] at h
    have h1 := randBitsList_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := bWord)
      (n := 6) (bits := 6 * bWord) hbww fun i hi1 hi2 => h i hi1 (by omega)
    have h2 := randBitsList_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + 6 * w) (w := w) (b := bWord)
      (n := 6) (bits := 6 * bWord) hbww fun i hi1 hi2 => h i (by omega) (by omega)
    rw [h1, h2]

theorem pickSecParamsPure_congr {ω₁ ω₂ : ℕ → Bool} {pos w bk q M P : ℕ} (hbkw : bk ≤ w)
    (h : ∀ i, pos ≤ i → i < pos + 4 * M * w → ω₁ i = ω₂ i) :
    pickSecParamsPure ω₁ pos w bk q M P = pickSecParamsPure ω₂ pos w bk q M P := by
  unfold pickSecParamsPure
  have h4 : 2 * M * w + 2 * M * w = 4 * M * w := by ring
  have h1 : randBitsVal ω₁ pos w bk (2 * M) (q + 6) = randBitsVal ω₂ pos w bk (2 * M) (q + 6) :=
    randBitsVal_congr hbkw fun i hi1 hi2 => h i hi1 (by omega)
  have h2 : randBitsVal ω₁ (pos + 2 * M * w) w bk (2 * M) (q + 6) =
      randBitsVal ω₂ (pos + 2 * M * w) w bk (2 * M) (q + 6) :=
    randBitsVal_congr hbkw fun i hi1 hi2 => h i (by omega) (by omega)
  rw [h1, h2]

theorem pickSecParamsPure_shift (ω : ℕ → Bool) (s pos w bk q M P : ℕ) :
    let r := pickSecParamsPure (fun i => ω (s + i)) pos w bk q M P
    pickSecParamsPure ω (s + pos) w bk q M P = (r.1, r.2.1, s + r.2.2) := by
  simp only [pickSecParamsPure, randBitsVal_shift, add_assoc]

theorem simBgStep_pos_bounds {zVals arrs bw w bk q M P t ω iw pos} :
    pos ≤ (simBgStep zVals arrs bw w bk q M P t ω iw pos).2.2 ∧
    (simBgStep zVals arrs bw w bk q M P t ω iw pos).2.2 ≤ pos + 4 * M * w := by
  unfold simBgStep
  cases iw.phase <;> simp [pickSecParamsPure]

theorem simBgStep_congr {zVals arrs bw w bk q M P t ω₁ ω₂ iw pos} (hbkw : bk ≤ w)
    (h : ∀ i, pos ≤ i → i < (simBgStep zVals arrs bw w bk q M P t ω₁ iw pos).2.2 → ω₁ i = ω₂ i) :
    simBgStep zVals arrs bw w bk q M P t ω₁ iw pos =
      simBgStep zVals arrs bw w bk q M P t ω₂ iw pos := by
  unfold simBgStep at h ⊢
  cases hph : iw.phase with
  | pickG b bs oi ni td =>
    simp only [hph] at h ⊢
    have hr := pickSecParamsPure_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) hbkw (by simpa [pickSecParamsPure] using h)
    rw [hr]
  | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rfl

theorem simBgStep_shift (zVals arrs bw w bk q M P t ω s iw pos) :
    let r := simBgStep zVals arrs bw w bk q M P t (fun i => ω (s + i)) iw pos
    simBgStep zVals arrs bw w bk q M P t ω iw (s + pos) = (r.1, r.2.1, s + r.2.2) := by
  unfold simBgStep
  cases iw.phase with
  | pickG b bs oi ni td =>
    dsimp only
    rw [pickSecParamsPure_shift]
  | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
    rfl

theorem simBgStep_workerInv {s zVals arrs bw w bk q M P t ω iw pos} (h : WorkerInv s iw) :
    WorkerInv s (simBgStep zVals arrs bw w bk q M P t ω iw pos).1 := by
  unfold simBgStep
  cases iw.phase <;> exact h.bgStep bw _

theorem simBgStep_sizeArenaInv {s B zVals arrs bw w bk q M P t ω iw pos}
    (hinv : WorkerInv s iw) (hsa : SizeArenaInv s B iw) :
    SizeArenaInv s B (simBgStep zVals arrs bw w bk q M P t ω iw pos).1 := by
  unfold simBgStep
  cases iw.phase <;> exact hsa.bgStep bw _ hinv

theorem simBgStep_qSize_le {zVals arrs bw w bk q M P t ω iw pos} :
    (simBgStep zVals arrs bw w bk q M P t ω iw pos).1.qSize ≤ iw.qSize := by
  unfold simBgStep
  cases hph : iw.phase with
  | idle =>
    dsimp only [IdealWorker.bgStep]; rw [hph]; cases iw.queue <;> simp
  | copy _ _ _ rem =>
    dsimp only [IdealWorker.bgStep]; rw [hph]; cases rem <;> simp
  | pickG _ _ _ _ _ =>
    dsimp only [IdealWorker.bgStep]; rw [hph]
  | insertG _ _ _ _ _ rem failed =>
    dsimp only [IdealWorker.bgStep]; rw [hph]
    cases rem with
    | zero => cases failed <;> simp
    | succ _ => simp
  | clearG _ _ _ _ _ rem =>
    dsimp only [IdealWorker.bgStep]; rw [hph]; cases rem <;> simp
  | commit _ _ rem =>
    dsimp only [IdealWorker.bgStep]; rw [hph]
    cases rem with
    | zero => dsimp only; omega
    | succ _ => simp

theorem simBgStep_of_isIdle {zVals arrs bw w bk q M P t ω iw pos} (hidle : iw.isIdle) :
    simBgStep zVals arrs bw w bk q M P t ω iw pos = (iw, false, pos) := by
  unfold simBgStep
  rw [hidle.1]
  simp [IdealWorker.bgStep, hidle.1, hidle.2]

theorem simBgStep_idle_of_not_busy {zVals arrs bw w bk q M P t ω iw pos}
    (hnb : (simBgStep zVals arrs bw w bk q M P t ω iw pos).2.1 = false) :
    (simBgStep zVals arrs bw w bk q M P t ω iw pos).1.isIdle := by
  unfold simBgStep at hnb ⊢
  cases hph : iw.phase with
  | idle =>
    simp only [hph, IdealWorker.bgStep] at hnb ⊢
    cases hq : iw.queue with
    | nil => exact ⟨hph, hq⟩
    | cons _ _ => simp [hq] at hnb
  | copy _ _ _ rem =>
    simp only [hph, IdealWorker.bgStep] at hnb; cases rem <;> simp at hnb
  | pickG _ _ _ _ _ =>
    simp only [hph, IdealWorker.bgStep] at hnb; simp at hnb
  | insertG _ _ _ _ _ rem failed =>
    simp only [hph, IdealWorker.bgStep] at hnb
    cases rem with
    | zero => cases failed <;> simp at hnb
    | succ _ => simp at hnb
  | clearG _ _ _ _ _ rem =>
    simp only [hph, IdealWorker.bgStep] at hnb; cases rem <;> simp at hnb
  | commit _ _ rem =>
    simp only [hph, IdealWorker.bgStep] at hnb; cases rem <;> simp at hnb

theorem simRunBgSteps_pos_bounds {zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos,
      pos ≤ (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).2.2 ∧
      (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).2.2 ≤ pos + n * (4 * M * w)
  | 0, _, pos => by simp [simRunBgSteps]
  | n + 1, iw, pos => by
    simp only [simRunBgSteps]
    have h1 := simBgStep_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (t := t) (ω := ω) (iw := iw) (pos := pos)
    have h2 := simRunBgSteps_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (t := t) (ω := ω) n
      (simBgStep zVals arrs bw w bk q M P t ω iw pos).1
      (simBgStep zVals arrs bw w bk q M P t ω iw pos).2.2
    refine ⟨le_trans h1.1 h2.1, ?_⟩
    have hmul : (n + 1) * (4 * M * w) = 4 * M * w + n * (4 * M * w) := by ring
    omega

theorem simRunBgSteps_congr {zVals arrs bw w bk q M P t ω₁ ω₂} (hbkw : bk ≤ w) :
    ∀ n iw pos,
      (∀ i, pos ≤ i → i < (simRunBgSteps zVals arrs bw w bk q M P t ω₁ n iw pos).2.2 →
        ω₁ i = ω₂ i) →
      simRunBgSteps zVals arrs bw w bk q M P t ω₁ n iw pos =
        simRunBgSteps zVals arrs bw w bk q M P t ω₂ n iw pos
  | 0, _, _, _ => rfl
  | n + 1, iw, pos, h => by
    simp only [simRunBgSteps] at h ⊢
    set s1 := simBgStep zVals arrs bw w bk q M P t ω₁ iw pos
    have h1b := simBgStep_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (t := t) (ω := ω₁) (iw := iw) (pos := pos)
    have h2b := simRunBgSteps_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (t := t) (ω := ω₁) n s1.1 s1.2.2
    have hstep1 : simBgStep zVals arrs bw w bk q M P t ω₁ iw pos =
        simBgStep zVals arrs bw w bk q M P t ω₂ iw pos :=
      simBgStep_congr hbkw fun i hi1 hi2 => h i hi1 (lt_of_lt_of_le hi2 h2b.1)
    rw [← hstep1]
    have hrest := simRunBgSteps_congr hbkw n s1.1 s1.2.2
      fun i hi1 hi2 => h i (le_trans h1b.1 hi1) hi2
    rw [hrest]

theorem simRunBgSteps_shift (zVals arrs bw w bk q M P t ω s) :
    ∀ n iw pos,
      let r := simRunBgSteps zVals arrs bw w bk q M P t (fun i => ω (s + i)) n iw pos
      simRunBgSteps zVals arrs bw w bk q M P t ω n iw (s + pos) = (r.1, r.2.1, s + r.2.2)
  | 0, _, _ => rfl
  | n + 1, iw, pos => by
    simp only [simRunBgSteps]
    rw [simBgStep_shift]
    dsimp only
    rw [simRunBgSteps_shift zVals arrs bw w bk q M P t ω s n]

theorem simRunBgSteps_workerInv {s zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos, WorkerInv s iw →
      WorkerInv s (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).1
  | 0, _, _, h => h
  | n + 1, _, _, h =>
    simRunBgSteps_workerInv n _ _ (simBgStep_workerInv h)

theorem simRunBgSteps_sizeArenaInv {s B zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos, WorkerInv s iw → SizeArenaInv s B iw →
      SizeArenaInv s B (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).1
  | 0, _, _, _, h => h
  | n + 1, _, _, hinv, hsa =>
    simRunBgSteps_sizeArenaInv n _ _ (simBgStep_workerInv hinv) (simBgStep_sizeArenaInv hinv hsa)

theorem simRunBgSteps_qSize_le {zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos, (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).1.qSize ≤ iw.qSize
  | 0, _, _ => le_rfl
  | n + 1, _, _ =>
    le_trans (simRunBgSteps_qSize_le n _ _) simBgStep_qSize_le

theorem simRunBgSteps_idle_of_not_allBusy {zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos, (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).2.1 = false →
      (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).1.isIdle
  | 0, _, _, h => by simp [simRunBgSteps] at h
  | n + 1, iw, pos, h => by
    simp only [simRunBgSteps] at h ⊢
    cases hb1 : (simBgStep zVals arrs bw w bk q M P t ω iw pos).2.1 with
    | false =>
      have hidle1 := simBgStep_idle_of_not_busy hb1
      have hstay : ∀ m s' p', s'.isIdle →
          (simRunBgSteps zVals arrs bw w bk q M P t ω m s' p').1.isIdle := by
        intro m
        induction m with
        | zero => intro s' _ hs'; exact hs'
        | succ m ih =>
          intro s' p' hs'
          simp only [simRunBgSteps, simBgStep_of_isIdle hs']
          exact ih s' p' hs'
      exact hstay n _ _ hidle1
    | true =>
      rw [hb1, Bool.true_and] at h
      exact simRunBgSteps_idle_of_not_allBusy n _ _ h

theorem simIdealTrace_pos_bounds {zVals arrs bw w bk q M P ω pos0} :
    ∀ t, pos0 ≤ (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).2.2 ∧
      (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).2.2 ≤
        pos0 + t * (dictCbg * (4 * M * w))
  | 0 => by simp [simIdealTrace]
  | t + 1 => by
    simp only [simIdealTrace]
    have hprev := simIdealTrace_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (ω := ω) (pos0 := pos0) t
    cases arrs[t]? with
    | none =>
      refine ⟨hprev.1, le_trans hprev.2 ?_⟩
      have : t * (dictCbg * (4 * M * w)) ≤ (t + 1) * (dictCbg * (4 * M * w)) :=
        Nat.mul_le_mul_right _ (Nat.le_succ t)
      omega
    | some b =>
      dsimp only
      have hrun := simRunBgSteps_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
        (bk := bk) (q := q) (M := M) (P := P) (t := t + 1) (ω := ω) dictCbg
        ((simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1.arrive b)
        (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).2.2
      refine ⟨le_trans hprev.1 hrun.1, ?_⟩
      have hmul : (t + 1) * (dictCbg * (4 * M * w)) =
          t * (dictCbg * (4 * M * w)) + dictCbg * (4 * M * w) := by ring
      omega

theorem simIdealTrace_congr {zVals arrs bw w bk q M P ω₁ ω₂ pos0} (hbkw : bk ≤ w) :
    ∀ t, (∀ i, pos0 ≤ i → i < (simIdealTrace zVals arrs bw w bk q M P ω₁ pos0 t).2.2 →
        ω₁ i = ω₂ i) →
      simIdealTrace zVals arrs bw w bk q M P ω₁ pos0 t =
        simIdealTrace zVals arrs bw w bk q M P ω₂ pos0 t
  | 0, _ => rfl
  | t + 1, h => by
    simp only [simIdealTrace] at h ⊢
    set prev := simIdealTrace zVals arrs bw w bk q M P ω₁ pos0 t
    have hpb := simIdealTrace_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
      (bk := bk) (q := q) (M := M) (P := P) (ω := ω₁) (pos0 := pos0) t
    cases hget : arrs[t]? with
    | none =>
      simp only [hget] at h ⊢
      have hprev := simIdealTrace_congr hbkw t h
      dsimp only [prev]; rw [hprev]
    | some b =>
      simp only [hget] at h ⊢
      have hrb := simRunBgSteps_pos_bounds (zVals := zVals) (arrs := arrs) (bw := bw) (w := w)
        (bk := bk) (q := q) (M := M) (P := P) (t := t + 1) (ω := ω₁) dictCbg
        (prev.1.arrive b) prev.2.2
      have hprev := simIdealTrace_congr hbkw t fun i hi1 hi2 => h i hi1 (lt_of_lt_of_le hi2 hrb.1)
      rw [← hprev]
      exact simRunBgSteps_congr hbkw dictCbg (prev.1.arrive b) prev.2.2
        fun i hi1 hi2 => h i (le_trans hpb.1 hi1) hi2

theorem simIdealTrace_shift (zVals arrs bw w bk q M P ω s pos0) :
    ∀ t, let r := simIdealTrace zVals arrs bw w bk q M P (fun i => ω (s + i)) pos0 t
      simIdealTrace zVals arrs bw w bk q M P ω (s + pos0) t = (r.1, r.2.1, s + r.2.2)
  | 0 => rfl
  | t + 1 => by
    simp only [simIdealTrace]
    rw [simIdealTrace_shift zVals arrs bw w bk q M P ω s pos0 t]
    dsimp only
    cases arrs[t]? with
    | none => rfl
    | some b => exact simRunBgSteps_shift zVals arrs bw w bk q M P (t + 1) ω s dictCbg _ _

theorem simIdealTrace_workerInv {s zVals arrs bw w bk q M P ω pos0}
    (harrs : ∀ b ∈ arrs, b < s) :
    ∀ t, WorkerInv s (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1
  | 0 => WorkerInv.empty s
  | t + 1 => by
    simp only [simIdealTrace]
    cases hget : arrs[t]? with
    | none => exact simIdealTrace_workerInv harrs t
    | some b =>
      exact simRunBgSteps_workerInv dictCbg _ _
        ((simIdealTrace_workerInv harrs t).arrive (harrs b (List.mem_of_getElem? hget)))

/-- Number of occurrences of bucket `b` in the first `t` entries of `arrs`. -/
def arrsCount (arrs : List ℕ) (t b : ℕ) : ℕ :=
  ((arrs.take t).filter (· == b)).length

theorem arrsCount_le_total (arrs : List ℕ) (t b : ℕ) :
    arrsCount arrs t b ≤ (arrs.filter (· == b)).length := by
  unfold arrsCount
  have h : arrs = arrs.take t ++ arrs.drop t := (List.take_append_drop t arrs).symm
  conv_rhs => rw [h, List.filter_append, List.length_append]
  omega

theorem simBgStep_bucketAccounted {s B zVals arrs bw w bk q M P t ω iw pos}
    (hsa : SizeArenaInv s B iw) (b : ℕ) :
    bucketAccounted (simBgStep zVals arrs bw w bk q M P t ω iw pos).1 b =
      bucketAccounted iw b := by
  have hgen : ∀ oracle : IdealWorker → Bool × ℕ,
      bucketAccounted (iw.bgStep bw oracle).1 b = bucketAccounted iw b := by
    intro oracle
    have hwf := hsa.phase_wf
    unfold IdealWorker.bgStep
    cases hph : iw.phase with
    | idle =>
      cases hq : iw.queue with
      | nil => simp [bucketAccounted, hph]
      | cons i rest =>
        dsimp only [bucketAccounted]
        by_cases hbi : b = i
        · subst hbi; simp [hph]
        · have hib : i ≠ b := Ne.symm hbi
          simp [hph, Function.update_of_ne hbi, hib]
    | copy i bs oi rem =>
      cases rem <;> simp [bucketAccounted, hph]
    | pickG i bs oi ni td =>
      simp [bucketAccounted, hph]
    | insertG i bs oi ni td rem failed =>
      simp only [hph] at hwf
      cases rem with
      | zero =>
        cases failed with
        | true => simp [bucketAccounted, hph]
        | false =>
          dsimp only
          have hoi_bs : ni = (iw.buckets i).installed + bs := by omega
          by_cases hbi : b = i
          · subst hbi; simp [bucketAccounted, hph, hoi_bs]; omega
          · have hib : i ≠ b := Ne.symm hbi
            simp [bucketAccounted, hph, Function.update_of_ne hbi, hib]
      | succ _ => simp [bucketAccounted, hph]
    | clearG i bs oi ni td rem =>
      cases rem <;> simp [bucketAccounted, hph]
    | commit i bs rem =>
      cases rem with
      | zero =>
        dsimp only
        split_ifs
        · by_cases hbi : b = i
          · subst hbi; simp [bucketAccounted, hph]
          · simp [bucketAccounted, hph, Function.update_of_ne hbi]
        · rw [Function.update_eq_self]; simp [bucketAccounted, hph]
      | succ _ => simp [bucketAccounted, hph]
  unfold simBgStep
  cases iw.phase <;> exact hgen _

theorem simRunBgSteps_bucketAccounted {s B zVals arrs bw w bk q M P t ω} :
    ∀ n iw pos, WorkerInv s iw → SizeArenaInv s B iw → ∀ b,
      bucketAccounted (simRunBgSteps zVals arrs bw w bk q M P t ω n iw pos).1 b =
        bucketAccounted iw b
  | 0, _, _, _, _, _ => rfl
  | n + 1, iw, pos, hinv, hsa, b => by
    simp only [simRunBgSteps]
    rw [simRunBgSteps_bucketAccounted n _ _ (simBgStep_workerInv hinv)
      (simBgStep_sizeArenaInv hinv hsa) b]
    exact simBgStep_bucketAccounted hsa b

theorem simIdealTrace_sizeArenaInv_and_acct {s zVals arrs bw w bk q M P ω pos0}
    (harrs : ∀ b ∈ arrs, b < s) :
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    ∀ t, SizeArenaInv s B (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 ∧
      ∀ b, bucketAccounted (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 b =
        arrsCount arrs t b := by
  intro B t
  induction t with
  | zero =>
    exact ⟨SizeArenaInv.empty s B, fun b => by simp [simIdealTrace, bucketAccounted, IdealWorker.empty, arrsCount]⟩
  | succ t ih =>
    obtain ⟨ih_sa, ih_ac⟩ := ih
    simp only [simIdealTrace]
    cases hget : arrs[t]? with
    | none =>
      have hlen : arrs.length ≤ t := by
        by_contra hlt; push Not at hlt; simp [List.getElem?_eq_getElem hlt] at hget
      refine ⟨ih_sa, fun b => ?_⟩
      rw [ih_ac b]
      unfold arrsCount
      rw [List.take_of_length_le hlen, List.take_of_length_le (by omega)]
    | some b0 =>
      have ht_lt : t < arrs.length := by
        by_contra hge; push Not at hge; simp [List.getElem?_eq_none hge] at hget
      have hget_eq : arrs[t] = b0 := by simpa [List.getElem?_eq_getElem ht_lt] using hget
      have hinv_t := simIdealTrace_workerInv (zVals := zVals) (bw := bw) (w := w) (bk := bk)
        (q := q) (M := M) (P := P) (ω := ω) (pos0 := pos0) harrs t
      have hac : bucketAccounted (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 b0 + 1 ≤ B b0 := by
        rw [ih_ac b0]
        have h1 : arrsCount arrs t b0 + 1 = arrsCount arrs (t + 1) b0 := by
          unfold arrsCount
          rw [List.take_succ_eq_append_getElem ht_lt, List.filter_append, List.length_append, hget_eq]
          simp
        rw [h1]
        exact arrsCount_le_total arrs (t + 1) b0
      have hinv' := hinv_t.arrive (harrs b0 (List.mem_of_getElem? hget))
      have hsa' := ih_sa.arrive hac
      refine ⟨simRunBgSteps_sizeArenaInv dictCbg _ _ hinv' hsa', fun b => ?_⟩
      rw [simRunBgSteps_bucketAccounted dictCbg _ _ hinv' hsa' b]
      have harr : bucketAccounted ((simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1.arrive b0) b =
          bucketAccounted (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 b +
            if b = b0 then 1 else 0 := by
        by_cases hbb : b = b0
        · subst hbb; simp only [bucketAccounted, IdealWorker.arrive, Function.update_self, ↓reduceIte]; omega
        · simp [bucketAccounted, IdealWorker.arrive, hbb]
      rw [harr, ih_ac b]
      unfold arrsCount
      rw [List.take_succ_eq_append_getElem ht_lt, List.filter_append, List.length_append, hget_eq]
      by_cases hbb : b = b0
      · subst hbb; simp
      · have hbne : (b0 == b) = false := beq_false_of_ne (Ne.symm hbb)
        simp [hbne, hbb]

theorem simIdealTrace_bucketAccounted {s zVals arrs bw w bk q M P ω pos0}
    (harrs : ∀ b ∈ arrs, b < s) (t b : ℕ) :
    bucketAccounted (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 b = arrsCount arrs t b :=
  (simIdealTrace_sizeArenaInv_and_acct harrs t).2 b

theorem simIdealTrace_sizeArenaInv {s zVals arrs bw w bk q M P ω pos0}
    (harrs : ∀ b ∈ arrs, b < s) (t : ℕ) :
    SizeArenaInv s (fun b => (arrs.filter (· == b)).length)
      (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1 :=
  (simIdealTrace_sizeArenaInv_and_acct harrs t).1

theorem simIdealTrace_qSize_le_succ {zVals arrs bw w bk q M P ω pos0} (t : ℕ) :
    (simIdealTrace zVals arrs bw w bk q M P ω pos0 (t + 1)).1.qSize ≤
      (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).1.qSize + 1 := by
  simp only [simIdealTrace]
  cases arrs[t]? with
  | none => dsimp only; omega
  | some b =>
    exact le_trans (simRunBgSteps_qSize_le dictCbg _ _) (by simp [IdealWorker.arrive])

/-- **Last-idle-time extraction for `simIdealTrace`**: if `W < qSize` at step `t₂ ≤ arrs.length`,
there exists `t₁ < t₂` with `iw(t₁).isIdle`, `W < t₂ - t₁`, and every `t ∈ (t₁, t₂]` busy. -/
theorem simIdealTrace_exists_last_idle_interval {s W zVals arrs bw w bk q M P ω pos0}
    (harrs : ∀ b ∈ arrs, b < s) {t₂ : ℕ} (ht₂ : t₂ ≤ arrs.length)
    (hq : W < (simIdealTrace zVals arrs bw w bk q M P ω pos0 t₂).1.qSize) :
    ∃ t₁ < t₂,
      (simIdealTrace zVals arrs bw w bk q M P ω pos0 t₁).1.isIdle ∧
      W < t₂ - t₁ ∧
      ∀ t, t₁ < t → t ≤ t₂ → (simIdealTrace zVals arrs bw w bk q M P ω pos0 t).2.1 = true := by
  set tr := simIdealTrace zVals arrs bw w bk q M P ω pos0
  have hinv_all : ∀ t, WorkerInv s (tr t).1 := simIdealTrace_workerInv harrs
  let S := (Finset.range (t₂ + 1)).filter fun t => (tr t).2.1 = false
  have h0_mem : 0 ∈ S := by simp [S, tr, simIdealTrace]
  let t₁ := S.max' ⟨0, h0_mem⟩
  have ht₁_mem : t₁ ∈ S := Finset.max'_mem S ⟨0, h0_mem⟩
  simp only [S, Finset.mem_filter, Finset.mem_range] at ht₁_mem
  have ht₁_le : t₁ ≤ t₂ := by omega
  have ht₁_idle : (tr t₁).1.isIdle := by
    rcases Nat.eq_zero_or_pos t₁ with h0 | hpos
    · rw [h0]; exact ⟨rfl, rfl⟩
    · obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      have hfalse : (tr u.succ).2.1 = false := by rw [← hu]; exact ht₁_mem.2
      rw [hu]
      simp only [tr, simIdealTrace] at hfalse ⊢
      have hu_lt : u < arrs.length := by omega
      rw [List.getElem?_eq_getElem hu_lt] at hfalse ⊢
      exact simRunBgSteps_idle_of_not_allBusy dictCbg _ _ hfalse
  have hq_t₁ : (tr t₁).1.qSize = 0 := ((hinv_all t₁).qSize_eq_zero_of_isIdle ht₁_idle).1
  have ht₁_lt : t₁ < t₂ := by
    by_contra hge
    have heq : t₁ = t₂ := by omega
    rw [heq] at hq_t₁; omega
  have hdiff : (tr t₂).1.qSize ≤ (tr t₁).1.qSize + (t₂ - t₁) := by
    have hstep : ∀ d, (tr (t₁ + d)).1.qSize ≤ (tr t₁).1.qSize + d := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        have h1 : (tr (t₁ + d + 1)).1.qSize ≤ (tr (t₁ + d)).1.qSize + 1 :=
          simIdealTrace_qSize_le_succ (zVals := zVals) (arrs := arrs) (bw := bw)
            (w := w) (bk := bk) (q := q) (M := M) (P := P) (ω := ω) (pos0 := pos0) (t₁ + d)
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
        exact le_trans h1 (by omega)
    simpa [Nat.add_sub_cancel' ht₁_le] using hstep (t₂ - t₁)
  refine ⟨t₁, ht₁_lt, ht₁_idle, by omega, ?_⟩
  intro t hgt hle
  by_contra hnb
  have hfalse : (tr t).2.1 = false := by
    cases h : (tr t).2.1 <;> simp_all
  have ht_mem : t ∈ S := by simp [S, hfalse]; omega
  have : t ≤ t₁ := Finset.le_max' S t ht_mem
  omega

/-- Cardinality of `simActiveQSuper` is at most `iw.qSize`. -/
theorem simActiveQSuper_card_le {s : ℕ} {arrs : List ℕ} {t : ℕ} {iw : IdealWorker}
    (ht : t ≤ arrs.length) (harrs : ∀ b ∈ arrs, b < s) (hinv : WorkerInv s iw) :
    (simActiveQSuper arrs t iw).card ≤ iw.qSize := by
  have hsub : simActiveQSuper arrs t iw ⊆
      (Finset.range s).biUnion fun j =>
        (simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j := by
    intro e he
    have he_icc := (Finset.mem_filter.mp he).1
    have ⟨h1, h2⟩ := Finset.mem_Icc.mp he_icc
    refine Finset.mem_biUnion.mpr ⟨arrs.getD (e - 1) 0, ?_, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
    rw [Finset.mem_range]
    rw [List.getD_eq_getElem _ 0 (by omega)]
    exact harrs _ (List.getElem_mem _)
  have hper : ∀ j < s,
      ((simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j).card ≤
        (iw.buckets j).pending +
          if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0 := by
    intro j _
    set pend := (iw.buckets j).pending
    set bEnt := simBucketEntries arrs t j
    set extra : Finset ℕ :=
      if iw.phase.activeBucket = some j then ((bEnt.drop pend).take iw.phase.activeBatch).toFinset
      else ∅
    have hsub_j : ((simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j) ⊆
        (bEnt.take pend).toFinset ∪ extra := by
      intro e he
      obtain ⟨he_q, hbj⟩ := Finset.mem_filter.mp he
      have hp := (Finset.mem_filter.mp he_q).2
      dsimp only at hp
      rw [hbj] at hp
      rw [Finset.mem_union]
      rcases hp with h1 | ⟨hact, h2⟩
      · exact Or.inl (List.mem_toFinset.mpr h1)
      · exact Or.inr (by simp only [extra, hact, ↓reduceIte, List.mem_toFinset]; exact h2)
    calc ((simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j).card
        ≤ ((bEnt.take pend).toFinset ∪ extra).card := Finset.card_le_card hsub_j
      _ ≤ (bEnt.take pend).toFinset.card + extra.card := Finset.card_union_le _ _
      _ ≤ pend + if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0 := by
          apply Nat.add_le_add
          · exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
          · unfold extra
            split_ifs
            · exact le_trans (List.toFinset_card_le _) (List.length_take_le _ _)
            · exact le_rfl
  calc (simActiveQSuper arrs t iw).card
      ≤ ((Finset.range s).biUnion fun j =>
          (simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ j ∈ Finset.range s,
          ((simActiveQSuper arrs t iw).filter fun e => arrs.getD (e - 1) 0 = j).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.range s,
          ((iw.buckets j).pending +
            if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0) :=
        Finset.sum_le_sum fun j hj => hper j (Finset.mem_range.mp hj)
    _ = (∑ j ∈ Finset.range s, (iw.buckets j).pending) +
        ∑ j ∈ Finset.range s,
          if iw.phase.activeBucket = some j then iw.phase.activeBatch else 0 :=
        Finset.sum_add_distrib
    _ ≤ (∑ j ∈ Finset.range s, (iw.buckets j).pending) + iw.phase.activeBatch := by
        apply Nat.add_le_add_left
        cases hact : iw.phase.activeBucket with
        | none => simp
        | some b0 =>
          have hrew : ∀ j, (if some b0 = some j then iw.phase.activeBatch else 0) =
              if b0 = j then iw.phase.activeBatch else 0 := fun j => by simp
          simp_rw [hrew, Finset.sum_ite_eq]
          split_ifs <;> omega
    _ = iw.qSize := by rw [Nat.add_comm]; exact hinv.qSize_eq.symm

theorem simQSet_card_le {P s : ℕ} {zSeq : List (ZMod P)} {arrs : List ℕ} {t : ℕ} {iw : IdealWorker}
    (ht : t ≤ arrs.length) (harrs : ∀ b ∈ arrs, b < s) (hinv : WorkerInv s iw) :
    (simQSet zSeq arrs t iw).card ≤ iw.qSize :=
  le_trans Finset.card_image_le (simActiveQSuper_card_le ht harrs hinv)

/-! ### 2. Interval arrival-weight bound and busy-step `trialWork` lower bound -/

private theorem lt_div_mul_add {n b : ℕ} (hb : 0 < b) : n < (n / b) * b + b := by
  have h := Nat.lt_mul_div_succ n hb
  rw [Nat.mul_comm, Nat.add_mul, one_mul] at h
  exact h

/-- If `a : Fin dictD → ZMod P` avoids `Bad_blocks` on `zSeqBlocks k zSeq`, then every
arrival interval `[t₁, t₂)` of length `t₂ - t₁ > Nat.sqrt k` has total arrival bucket weight
at most `14 * (t₂ - t₁)`. -/
theorem interval_weight_le_of_not_badBlocks {k P : ℕ} [Fact P.Prime] (hk : K0 ≤ k)
    (zSeq : List (ZMod P)) (hznodup : zSeq.Nodup)
    (a : Fin dictD → ZMod P)
    (hnotB : ∀ J ∈ zSeqBlocks k zSeq,
      ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset a (polyHash (dictS k) a x) < 7 * dictBlockLen k) :
    let arrs := zSeq.map (polyHash (dictS k) a)
    let B : ℕ → ℕ := fun c => (arrs.filter (· == c)).length
    ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ arrs.length → Nat.sqrt k < t₂ - t₁ →
      ∑ t ∈ Finset.Ico t₁ t₂, B (arrs.getD t 0) ≤ 14 * (t₂ - t₁) := by
  intro arrs B t₁ t₂ ht₁₂ ht₂ hlen
  have hb_ge : 32 ≤ dictBlockLen k := dictBlockLen_ge hk
  set b := dictBlockLen k
  set L := zSeq.length
  have harrs_len : arrs.length = L := List.length_map _
  have h2b_le_sqrt : 2 * b ≤ Nat.sqrt k := by unfold b dictBlockLen; omega
  have h2b_lt : 2 * b < t₂ - t₁ := lt_of_le_of_lt h2b_le_sqrt hlen
  have hb_le_L : b ≤ L := by omega
  -- `B c = bucketLoad (dictS k) zSeq.toFinset a c`.
  have hB_eq : ∀ c, B c = bucketLoad (dictS k) zSeq.toFinset a c := fun c => by
    unfold B arrs bucketLoad
    have h1 : (zSeq.map (polyHash (dictS k) a)).filter (· == c) =
        (zSeq.filter (fun z => polyHash (dictS k) a z == c)).map (polyHash (dictS k) a) := by
      rw [List.filter_map]; rfl
    rw [h1, List.length_map]
    have hnd : (zSeq.filter (fun z => polyHash (dictS k) a z == c)).Nodup := hznodup.filter _
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1; ext z; simp
  set f : ZMod P → ℕ := fun x => bucketLoad (dictS k) zSeq.toFinset a (polyHash (dictS k) a x)
  -- Cover `(Ico t₁ t₂).image (fun t => zSeq.getD t 0)` by at most `(t₂ - 1)/b - t₁/b + 1` blocks.
  set q₁ := t₁ / b
  set q₂ := (t₂ - 1) / b
  have hq₂_le : q₂ ≤ L / b := Nat.div_le_div_right (by omega)
  have hq₁_le_q₂ : q₁ ≤ q₂ := Nat.div_le_div_right (by omega)
  have hq₁_lt_q₂ : q₁ < q₂ := by
    have h1 : q₁ * b ≤ t₁ := Nat.div_mul_le_self t₁ b
    have h2 : t₂ - 1 < q₂ * b + b := lt_div_mul_add (by omega)
    by_contra hge
    have hmul : q₂ * b ≤ q₁ * b := Nat.mul_le_mul_right b (Nat.le_of_not_lt hge)
    omega
  set Q_main : Finset (Finset (ZMod P)) :=
    (Finset.Icc q₁ (min q₂ (L / b - 1))).image fun q => ((zSeq.drop (q * b)).take b).toFinset
  set Q_tail : Finset (Finset (ZMod P)) :=
    if L / b ≤ q₂ then {((zSeq.drop (L - b)).take b).toFinset} else ∅
  set Q_cov := Q_main ∪ Q_tail
  have hQ_sub : Q_cov ⊆ zSeqBlocks k zSeq := by
    intro J hJ
    dsimp only [Q_cov] at hJ
    rw [Finset.mem_union] at hJ
    unfold zSeqBlocks
    dsimp only
    simp only [show dictBlockLen k ≤ zSeq.length from hb_le_L, ↓reduceIte, Finset.mem_union]
    rcases hJ with h1 | h2
    · left
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h1
      have hql : q < L / b := by
        have := (Finset.mem_Icc.mp hq).2
        have hLb_pos : 1 ≤ L / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        omega
      exact Finset.mem_image.mpr ⟨q, Finset.mem_range.mpr hql, rfl⟩
    · right
      dsimp only [Q_tail] at h2
      split_ifs at h2
      · exact h2
      · simp at h2
  have hQ_card : Q_cov.card ≤ q₂ - q₁ + 1 := by
    have hLb_pos : 1 ≤ L / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    by_cases hlast : L / b ≤ q₂
    · have hq₂_eq : q₂ = L / b := by omega
      have hmin : min q₂ (L / b - 1) = q₂ - 1 := by omega
      have h1 : Q_main.card ≤ q₂ - 1 - q₁ + 1 := by
        calc Q_main.card ≤ (Finset.Icc q₁ (min q₂ (L / b - 1))).card := Finset.card_image_le
          _ = q₂ - 1 - q₁ + 1 := by rw [hmin, Nat.card_Icc]; omega
      have h2 : Q_tail.card = 1 := by simp [Q_tail, hlast]
      calc Q_cov.card ≤ Q_main.card + Q_tail.card := Finset.card_union_le _ _
        _ ≤ q₂ - 1 - q₁ + 1 + 1 := by omega
        _ = q₂ - q₁ + 1 := by omega
    · have hmin : min q₂ (L / b - 1) = q₂ := by omega
      have h1 : Q_main.card ≤ q₂ - q₁ + 1 := by
        calc Q_main.card ≤ (Finset.Icc q₁ (min q₂ (L / b - 1))).card := Finset.card_image_le
          _ = q₂ - q₁ + 1 := by rw [hmin, Nat.card_Icc]; omega
      have h2 : Q_tail.card = 0 := by simp [Q_tail, hlast]
      calc Q_cov.card ≤ Q_main.card + Q_tail.card := Finset.card_union_le _ _
        _ ≤ q₂ - q₁ + 1 := by omega
  -- Every `zSeq[t]` for `t ∈ Ico t₁ t₂` lies in some `J ∈ Q_cov`.
  have hIco_sub : (Finset.Ico t₁ t₂).image (fun t => zSeq.getD t 0) ⊆ Q_cov.biUnion id := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ht1, ht2⟩ := Finset.mem_Ico.mp ht
    have ht_lt : t < L := by omega
    set qt := t / b
    have hqt1 : q₁ ≤ qt := Nat.div_le_div_right ht1
    have hqt2 : qt ≤ q₂ := Nat.div_le_div_right (by omega)
    have hmem_slice : ∀ start, start ≤ t → t < start + b →
        zSeq.getD t 0 ∈ ((zSeq.drop start).take b).toFinset := by
      intro start hs1 hs2
      rw [List.mem_toFinset]
      have hget : zSeq.getD t 0 = ((zSeq.drop start).take b)[t - start]'(by
          simp only [List.length_take, List.length_drop]; omega) := by
        rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem _ 0 ht_lt]
        congr 1; omega
      rw [hget]; exact List.getElem_mem _
    by_cases hqt_lt : qt < L / b
    · refine Finset.mem_biUnion.mpr ⟨((zSeq.drop (qt * b)).take b).toFinset, ?_, ?_⟩
      · exact Finset.mem_union_left _ (Finset.mem_image.mpr
          ⟨qt, Finset.mem_Icc.mpr ⟨hqt1, by omega⟩, rfl⟩)
      · have h1 : qt * b ≤ t := Nat.div_mul_le_self t b
        have h2 : t < qt * b + b := lt_div_mul_add (by omega)
        exact hmem_slice (qt * b) h1 h2
    · have hqt_eq : qt = L / b := by omega
      have hlast : L / b ≤ q₂ := by omega
      refine Finset.mem_biUnion.mpr ⟨((zSeq.drop (L - b)).take b).toFinset, ?_, ?_⟩
      · exact Finset.mem_union_right _ (by simp [Q_tail, hlast])
      · have hL_lt : L < (L / b) * b + b := lt_div_mul_add (by omega)
        have ht_ge : L - b ≤ t := by
          have h1 : qt * b ≤ t := Nat.div_mul_le_self t b
          rw [hqt_eq] at h1
          omega
        exact hmem_slice (L - b) ht_ge (by omega)
  -- Rewrite LHS as sum over the image finset (injective by `hznodup`).
  have hinj : Set.InjOn (fun t => zSeq.getD t 0) (Finset.Ico t₁ t₂ : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
    dsimp only at hij
    have hgi := List.getD_eq_getElem zSeq 0 (by omega : i < zSeq.length)
    have hgj := List.getD_eq_getElem zSeq 0 (by omega : j < zSeq.length)
    rw [hgi, hgj] at hij
    exact (List.Nodup.getElem_inj_iff hznodup).mp hij
  have hsum_eq : ∑ t ∈ Finset.Ico t₁ t₂, B (arrs.getD t 0) =
      ∑ x ∈ (Finset.Ico t₁ t₂).image (fun t => zSeq.getD t 0), f x := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun t ht => ?_
    obtain ⟨_, ht2⟩ := Finset.mem_Ico.mp ht
    rw [hB_eq]
    have harr_t : arrs.getD t 0 = polyHash (dictS k) a (zSeq.getD t 0) := by
      unfold arrs
      rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_map,
          List.getD_eq_getElem _ 0 (by omega)]
    rw [harr_t]
  -- Bound `(q₂ - q₁ + 1) * b ≤ 2 * (t₂ - t₁)`.
  have hqb_le : (q₂ - q₁ + 1) * b ≤ 2 * (t₂ - t₁) := by
    have h1 : t₁ < q₁ * b + b := lt_div_mul_add (by omega)
    have h2 : q₂ * b ≤ t₂ - 1 := Nat.div_mul_le_self (t₂ - 1) b
    have h3 : (q₂ - q₁ + 1) * b + q₁ * b = q₂ * b + b := by
      rw [Nat.add_mul, one_mul, Nat.sub_mul]
      have hle : q₁ * b ≤ q₂ * b := Nat.mul_le_mul_right b hq₁_le_q₂
      omega
    omega
  have hbiu_le : ∑ x ∈ Q_cov.biUnion id, f x ≤ ∑ J ∈ Q_cov, ∑ x ∈ J, f x := by
    induction Q_cov using Finset.induction_on with
    | empty => simp
    | insert J S hJ ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert hJ]
      have huni : ∑ x ∈ J ∪ S.biUnion id, f x ≤ ∑ x ∈ J, f x + ∑ x ∈ S.biUnion id, f x := by
        have h := Finset.sum_union_inter (s₁ := J) (s₂ := S.biUnion id) (f := f)
        omega
      calc ∑ x ∈ J ∪ S.biUnion id, f x
          ≤ ∑ x ∈ J, f x + ∑ x ∈ S.biUnion id, f x := huni
        _ ≤ ∑ x ∈ J, f x + ∑ K ∈ S, ∑ x ∈ K, f x := Nat.add_le_add_left ih _
  calc ∑ t ∈ Finset.Ico t₁ t₂, B (arrs.getD t 0)
      = ∑ x ∈ (Finset.Ico t₁ t₂).image (fun t => zSeq.getD t 0), f x := hsum_eq
    _ ≤ ∑ x ∈ Q_cov.biUnion id, f x := Finset.sum_le_sum_of_subset hIco_sub
    _ ≤ ∑ J ∈ Q_cov, ∑ x ∈ J, f x := hbiu_le
    _ ≤ ∑ _J ∈ Q_cov, (7 * b) := Finset.sum_le_sum fun J hJ => le_of_lt (hnotB J (hQ_sub hJ))
    _ = Q_cov.card * (7 * b) := by simp
    _ ≤ (q₂ - q₁ + 1) * (7 * b) := Nat.mul_le_mul_right _ hQ_card
    _ = 7 * ((q₂ - q₁ + 1) * b) := by ring
    _ ≤ 7 * (2 * (t₂ - t₁)) := Nat.mul_le_mul_left 7 hqb_le
    _ = 14 * (t₂ - t₁) := by ring

/-- Telescoping `stepSlack_bgStep` across `n` busy steps of `simRunBgSteps`. -/
theorem simRunBgSteps_stepSlack {s M : ℕ} {B : ℕ → ℕ} {zVals arrs w bk q mL P t ω}
    (hM : 1 ≤ M) (hBM : ∀ i < s, B i ≤ M) :
    ∀ n iw pos, WorkerInv s iw → SizeArenaInv s B iw →
      (simRunBgSteps zVals arrs B w bk q mL P t ω n iw pos).2.1 = true →
      n + stepSlack M (simRunBgSteps zVals arrs B w bk q mL P t ω n iw pos).1.phase ≤
        stepSlack M iw.phase +
          9 * ((simRunBgSteps zVals arrs B w bk q mL P t ω n iw pos).1.trialWork - iw.trialWork) ∧
      iw.trialWork ≤ (simRunBgSteps zVals arrs B w bk q mL P t ω n iw pos).1.trialWork
  | 0, iw, _, _, _, _ => by simp [simRunBgSteps]
  | n + 1, iw, pos, hinv, hsa, hbusy => by
    simp only [simRunBgSteps, Bool.and_eq_true] at hbusy ⊢
    obtain ⟨hb1, hbrest⟩ := hbusy
    set s1 := simBgStep zVals arrs B w bk q mL P t ω iw pos
    have hstep1 : 1 + stepSlack M s1.1.phase ≤
        stepSlack M iw.phase + 9 * (s1.1.trialWork - iw.trialWork) ∧
        iw.trialWork ≤ s1.1.trialWork := by
      have hgen : ∀ oracle : IdealWorker → Bool × ℕ,
          (iw.bgStep B oracle).2.1 = true →
          1 + stepSlack M (iw.bgStep B oracle).1.phase ≤
            stepSlack M iw.phase + 9 * ((iw.bgStep B oracle).1.trialWork - iw.trialWork) ∧
          iw.trialWork ≤ (iw.bgStep B oracle).1.trialWork := fun oracle hb => by
        refine ⟨stepSlack_bgStep oracle hM hBM hinv hsa hb, ?_⟩
        unfold IdealWorker.bgStep
        cases iw.phase with
        | idle => cases iw.queue <;> simp
        | copy _ _ _ rem => cases rem <;> simp
        | pickG _ _ _ _ _ => simp
        | insertG _ _ _ _ _ rem _ => cases rem <;> simp; split_ifs <;> simp
        | clearG _ _ _ _ _ rem => cases rem <;> simp
        | commit _ _ rem => cases rem <;> simp
      have h1eq : ∀ ph, iw.phase = ph →
          1 + stepSlack M s1.1.phase ≤
            stepSlack M iw.phase + 9 * (s1.1.trialWork - iw.trialWork) ∧
          iw.trialWork ≤ s1.1.trialWork := by
        intro ph hph
        cases ph with
        | pickG _ _ _ _ _ =>
          have hs1 : s1.1 = (iw.bgStep B (fun _ => simPickOracle zVals arrs P t
              (pickSecParamsPure ω pos w bk q mL P).1 (pickSecParamsPure ω pos w bk q mL P).2.1 iw)).1 := by
            simp [s1, simBgStep, hph]
          have hb1' : (iw.bgStep B (fun _ => simPickOracle zVals arrs P t
              (pickSecParamsPure ω pos w bk q mL P).1 (pickSecParamsPure ω pos w bk q mL P).2.1 iw)).2.1 = true := by
            simpa [s1, simBgStep, hph] using hb1
          rw [hs1]; exact hgen _ hb1'
        | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
          have hs1 : s1.1 = (iw.bgStep B (fun _ => (true, 0))).1 := by simp [s1, simBgStep, hph]
          have hb1' : (iw.bgStep B (fun _ => (true, 0))).2.1 = true := by simpa [s1, simBgStep, hph] using hb1
          rw [hs1]; exact hgen _ hb1'
      exact h1eq iw.phase rfl
    have hrest := simRunBgSteps_stepSlack hM hBM n s1.1 s1.2.2
      (simBgStep_workerInv hinv) (simBgStep_sizeArenaInv hinv hsa) hbrest
    refine ⟨?_, le_trans hstep1.2 hrest.2⟩
    omega

/-- Over a busy interval `(t₁, t₂]` of length `L' = t₂ - t₁ > Nat.sqrt k` starting from an idle
state, `trialWork` increases by at least `4 * (14 * L') = 56 * L'`. -/
theorem simIdealTrace_busy_trialWork_ge {k : ℕ} {zVals arrs : List ℕ} {w bk q mL P ω pos0}
    (hk : K0 ≤ k) (harrs : ∀ b ∈ arrs, b < dictS k)
    (hB_max : ∀ b < dictS k, (arrs.filter (· == b)).length ≤ dictMaxBucket k)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ arrs.length) (hL : Nat.sqrt k < t₂ - t₁)
    (hidle : (simIdealTrace zVals arrs (fun b => (arrs.filter (· == b)).length)
      w bk q mL P ω pos0 t₁).1.isIdle)
    (hallBusy : ∀ t, t₁ < t → t ≤ t₂ →
      (simIdealTrace zVals arrs (fun b => (arrs.filter (· == b)).length)
        w bk q mL P ω pos0 t).2.1 = true) :
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    4 * (14 * (t₂ - t₁)) ≤
      (simIdealTrace zVals arrs B w bk q mL P ω pos0 t₂).1.trialWork -
        (simIdealTrace zVals arrs B w bk q mL P ω pos0 t₁).1.trialWork := by
  intro B
  set tr := simIdealTrace zVals arrs B w bk q mL P ω pos0
  set M := dictMaxBucket k
  have hM1 : 1 ≤ M := by unfold M dictMaxBucket; omega
  -- Telescoping across `d = 0, ..., t₂ - t₁`:
  have htele : ∀ d, t₁ + d ≤ t₂ →
      d * dictCbg + stepSlack M (tr (t₁ + d)).1.phase ≤
        3 * M + 9 * ((tr (t₁ + d)).1.trialWork - (tr t₁).1.trialWork) ∧
      (tr t₁).1.trialWork ≤ (tr (t₁ + d)).1.trialWork := by
    intro d hd
    induction d with
    | zero =>
      simp only [add_zero, zero_mul, Nat.sub_self, mul_zero, add_zero, le_refl, and_true]
      rw [hidle.1]; simp [stepSlack]
    | succ d ih =>
      have ⟨hih, htw_ih⟩ := ih (by omega)
      have hlt : t₁ + d < arrs.length := by omega
      have hbusy : (tr (t₁ + d + 1)).2.1 = true := hallBusy (t₁ + d + 1) (by omega) (by omega)
      have hinv_t := simIdealTrace_workerInv (zVals := zVals) (bw := B) (w := w) (bk := bk)
        (q := q) (M := mL) (P := P) (ω := ω) (pos0 := pos0) harrs (t₁ + d)
      have hsa_t := simIdealTrace_sizeArenaInv (zVals := zVals) (bw := B) (w := w) (bk := bk)
        (q := q) (M := mL) (P := P) (ω := ω) (pos0 := pos0) harrs (t₁ + d)
      have hstep : tr (t₁ + (d + 1)) =
          simRunBgSteps zVals arrs B w bk q mL P (t₁ + d + 1) ω dictCbg
            ((tr (t₁ + d)).1.arrive arrs[t₁ + d]) (tr (t₁ + d)).2.2 := by
        rw [show t₁ + (d + 1) = (t₁ + d) + 1 by omega]
        simp only [tr, simIdealTrace, List.getElem?_eq_getElem hlt]
      have hbusy' : (simRunBgSteps zVals arrs B w bk q mL P (t₁ + d + 1) ω dictCbg
          ((tr (t₁ + d)).1.arrive arrs[t₁ + d]) (tr (t₁ + d)).2.2).2.1 = true := by
        rw [← hstep, show t₁ + (d + 1) = t₁ + d + 1 by omega]; exact hbusy
      have hac : bucketAccounted (tr (t₁ + d)).1 arrs[t₁ + d] + 1 ≤ B arrs[t₁ + d] := by
        rw [simIdealTrace_bucketAccounted harrs (t₁ + d) arrs[t₁ + d]]
        have h1 : arrsCount arrs (t₁ + d) arrs[t₁ + d] + 1 =
            arrsCount arrs (t₁ + d + 1) arrs[t₁ + d] := by
          unfold arrsCount
          rw [List.take_succ_eq_append_getElem hlt, List.filter_append, List.length_append]
          simp
        rw [h1]
        exact arrsCount_le_total arrs (t₁ + d + 1) arrs[t₁ + d]
      have hrun := simRunBgSteps_stepSlack (s := dictS k) (M := M) (B := B)
        (zVals := zVals) (arrs := arrs) (w := w) (bk := bk) (q := q) (mL := mL) (P := P)
        (t := t₁ + d + 1) (ω := ω) hM1 hB_max dictCbg
        ((tr (t₁ + d)).1.arrive arrs[t₁ + d]) (tr (t₁ + d)).2.2
        (hinv_t.arrive (harrs _ (List.getElem_mem _))) (hsa_t.arrive hac) hbusy'
      rw [← hstep] at hrun
      have harr_ph : ((tr (t₁ + d)).1.arrive arrs[t₁ + d]).phase = (tr (t₁ + d)).1.phase := rfl
      have harr_tw : ((tr (t₁ + d)).1.arrive arrs[t₁ + d]).trialWork = (tr (t₁ + d)).1.trialWork := rfl
      rw [harr_ph, harr_tw] at hrun
      refine ⟨?_, le_trans htw_ih hrun.2⟩
      have hmul : (d + 1) * dictCbg = d * dictCbg + dictCbg := by ring
      omega
  have hfull := (htele (t₂ - t₁) (by omega)).1
  rw [Nat.add_sub_cancel' (le_of_lt ht₁₂)] at hfull
  -- Show `3 * M ≤ 8 * (t₂ - t₁)` using `r4 = Nat.sqrt (Nat.sqrt k) ≥ 8`.
  set r4 := Nat.sqrt (Nat.sqrt k)
  have hr4_ge : 8 ≤ r4 := dictSqrt4_ge hk
  have hr4_sq : r4 ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt k)
  have h3M_le : 3 * M ≤ 8 * (t₂ - t₁) := by
    unfold M dictMaxBucket
    have h1 : 3 * (10 * (r4 + 1)) ≤ 8 * r4 ^ 2 := by nlinarith
    omega
  unfold dictCbg at hfull
  omega

/-! ### 3. Tape-to-`finAdaptiveWork` coupling and `Bad_queue` over `WordRAM.coins` -/

/-- State for the finite-horizon adaptive process on `[t₁, t₂)`. -/
structure QueueSimState where
  iw : IdealWorker
  tCur : ℕ
  remInArr : ℕ
  active : Bool

/-- Helper decoding `g : Fin (R * R)` into `(r1, r2) ∈ Fin R × Fin R`. -/
def decodeSecPair (R : ℕ) (g : Fin (R * R)) : ℕ × ℕ :=
  (g.1 / R, g.1 % R)

def decodeSecPair_equiv (R : ℕ) (hR : 0 < R) :
    Equiv (Fin (R * R)) (Fin R × Fin R) where
  toFun g := (⟨g.1 / R, (Nat.div_lt_iff_lt_mul hR).mpr g.2⟩, ⟨g.1 % R, Nat.mod_lt g.1 hR⟩)
  invFun p := ⟨R * p.1.1 + p.2.1, by nlinarith [p.1.2, p.2.2]⟩
  left_inv g := by
    ext; dsimp only
    exact Nat.div_add_mod g.1 R
  right_inv p := by
    ext
    · dsimp only
      rw [Nat.mul_add_div hR, Nat.div_eq_of_lt p.2.2, add_zero]
    · dsimp only
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2]

/-- Validity predicate for `QueueSimState` over `[t₁, t₂)`. -/
def QueueSimState.Valid (s : ℕ) (B : ℕ → ℕ) (arrs : List ℕ) (t₂ : ℕ) (st : QueueSimState) : Prop :=
  st.active = true ∧
  WorkerInv s st.iw ∧
  SizeArenaInv s B st.iw ∧
  st.tCur ≤ t₂ ∧
  (∀ b, bucketAccounted st.iw b = arrsCount arrs st.tCur b)

/-- Adaptive work weight of a `QueueSimState` (nonzero only in `.pickG` when `Valid`). -/
noncomputable def qSimWt (s : ℕ) (B : ℕ → ℕ) (arrs : List ℕ) (t₂ : ℕ) (st : QueueSimState) : ℕ :=
  letI := Classical.dec (st.Valid s B arrs t₂)
  if st.Valid s B arrs t₂ then
    match st.iw.phase with
    | .pickG b _ _ _ _ => B b
    | _ => 0
  else 0

/-- Failure predicate of a `QueueSimState` on draw `g : Fin (R * R)`. -/
noncomputable def qSimFail (s q P : ℕ) (B : ℕ → ℕ) (zVals arrs : List ℕ) (t₂ : ℕ)
    (st : QueueSimState) (g : Fin (2 ^ (q + 6) * 2 ^ (q + 6))) : Bool :=
  letI := Classical.dec (st.Valid s B arrs t₂)
  if st.Valid s B arrs t₂ then
    match st.iw.phase with
    | .pickG _ _ _ _ _ =>
      let (r1, r2) := decodeSecPair (2 ^ (q + 6)) g
      !(simPickOracle zVals arrs P st.tCur (r1 % P) (r2 % P) st.iw).1
    | _ => false
  else false

/-- One-step transition of `QueueSimState` on draw `g : Fin (R * R)`. -/
noncomputable def qSimNext (s q P : ℕ) (B : ℕ → ℕ) (zVals arrs : List ℕ) (t₂ : ℕ)
    (st : QueueSimState) (g : Fin (2 ^ (q + 6) * 2 ^ (q + 6))) : QueueSimState :=
  letI := Classical.dec (st.Valid s B arrs t₂)
  if st.Valid s B arrs t₂ then
    let iw1 := match st.iw.phase with
      | .pickG _ _ _ _ _ =>
        let (r1, r2) := decodeSecPair (2 ^ (q + 6)) g
        (st.iw.bgStep B (fun _ => simPickOracle zVals arrs P st.tCur (r1 % P) (r2 % P) st.iw)).1
      | _ => (st.iw.bgStep B (fun _ => (true, 0))).1
    match st.remInArr with
    | 0 =>
      if st.tCur < t₂ then
        { iw := iw1.arrive (arrs.getD st.tCur 0),
          tCur := st.tCur + 1,
          remInArr := dictCbg - 1,
          active := true }
      else
        { iw := iw1, tCur := st.tCur, remInArr := 0, active := false }
    | r + 1 =>
      { iw := iw1, tCur := st.tCur, remInArr := r, active := true }
  else { st with active := false }

/-- Pending commit subtraction term in `qSimBudget`: `B i` when in `.insertG i ... false`, else `0`. -/
def pendingCommitSub (B : ℕ → ℕ) : IdealPhase → ℕ
  | .insertG i _ _ _ _ _ false => B i
  | _ => 0

/-- Remaining uncommitted weight budget of a `QueueSimState`. -/
noncomputable def qSimBudget (s : ℕ) (B : ℕ → ℕ) (arrs : List ℕ) (t₂ : ℕ) (st : QueueSimState) : ℕ :=
  letI := Classical.dec (st.Valid s B arrs t₂)
  if st.Valid s B arrs t₂ then
    pendingWeight B s st.iw +
      (∑ u ∈ Finset.Ico st.tCur t₂, B (arrs.getD u 0)) -
      pendingCommitSub B st.iw.phase
  else 0

/-- All 5 hypotheses of `fin_adaptive_geom_tail_le` hold for `(qSimWt, qSimFail, qSimNext, qSimBudget)`. -/
theorem qSim_tail_hyps {k P : ℕ} [Fact P.Prime] (hk : K0 ≤ k)
    (hp_lo : 2 ^ dictQ k ≤ P) (hp_hi : P < 2 ^ (dictQ k + 3))
    {zVals arrs : List ℕ} (hz_len : zVals.length = arrs.length)
    (hz_lt : ∀ z ∈ zVals, z < P) (hz_nodup : zVals.Nodup)
    (harrs : ∀ b ∈ arrs, b < dictS k)
    (hB_max : ∀ b < dictS k, (arrs.filter (· == b)).length ≤ dictMaxBucket k)
    {t₂ : ℕ} (ht₂ : t₂ ≤ arrs.length) :
    let s := dictS k
    let q := dictQ k
    let M := dictMaxBucket k
    let D := 2 ^ (q + 6) * 2 ^ (q + 6)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    let wt := qSimWt s B arrs t₂
    let fail := qSimFail s q P B zVals arrs t₂
    let next := qSimNext s q P B zVals arrs t₂
    let budget := qSimBudget s B arrs t₂
    (∀ st, wt st ≤ M) ∧
    (∀ st, wt st ≤ budget st) ∧
    (∀ st, 4 * ((Finset.univ : Finset (Fin D)).filter fun g => fail st g = true).card ≤ D) ∧
    (∀ st g, fail st g = true → budget (next st g) ≤ budget st) ∧
    (∀ st g, fail st g = false → budget (next st g) + wt st ≤ budget st) := by
  intro s q M D B wt fail next budget
  have hR_pos : 0 < 2 ^ (q + 6) := Nat.two_pow_pos _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. `wt st ≤ M`
    intro st
    dsimp only [wt, qSimWt]
    split_ifs with hv
    · cases hph : st.iw.phase with
      | pickG b _ _ _ _ =>
        have hwf := hv.2.2.1.phase_wf; simp only [hph] at hwf
        exact hB_max b hwf.1
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        exact Nat.zero_le _
    · exact Nat.zero_le _
  · -- 2. `wt st ≤ budget st`
    intro st
    dsimp only [wt, budget, qSimWt, qSimBudget]
    split_ifs with hv
    · cases hph : st.iw.phase with
      | pickG b bs _ _ _ =>
        have hwf := hv.2.2.1.phase_wf; simp only [hph] at hwf
        have hbs : 1 ≤ bs := hwf.2.2.1
        have hpw : B b ≤ pendingWeight B s st.iw := by
          unfold pendingWeight; rw [hph]
          exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hbs)
        simp only [pendingCommitSub, Nat.sub_zero]; omega
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        exact Nat.zero_le _
    · exact le_rfl
  · -- 3. `4 * #{fail st g = true} ≤ D`
    intro st
    dsimp only [fail, qSimFail]
    split_ifs with hv
    · cases hph : st.iw.phase with
      | pickG b bs oi ni td =>
        have hwf := hv.2.2.1.phase_wf; simp only [hph] at hwf
        set snap := simActiveSnap arrs st.tCur st.iw b
        set ncap := nextPow2 ni
        have hni_le_B : ni ≤ B b := by
          have hac := hv.2.2.1.acct_le b hwf.1
          simp only [bucketAccounted, hph, ↓reduceIte] at hac
          omega
        have hni_pos : 1 ≤ ni := by omega
        have hncap1 : 1 ≤ ncap := nextPow2_pos ni
        have hncap_le : ncap ≤ 2 * M := by
          have h1 : ncap < 2 * ni := nextPow2_lt_two_mul hni_pos
          have h2 : B b ≤ M := hB_max b hwf.1
          omega
        have hni_le_ncap : ni ≤ ncap := nextPow2_ge ni
        have htCur_le : st.tCur ≤ t₂ := hv.2.2.2.1
        -- Show `snap.length = ni`, all elements of `snap` are in `[1, st.tCur]`, and `snap.Nodup`.
        have hbe_len : (simBucketEntries arrs st.tCur b).length = arrsCount arrs st.tCur b := by
          unfold simBucketEntries arrsCount
          have hrev : ((List.range st.tCur).reverse.map (· + 1)).filter
                (fun e => decide (arrs.getD (e - 1) 0 = b)) =
              (((List.range st.tCur).map (· + 1)).filter
                (fun e => decide (arrs.getD (e - 1) 0 = b))).reverse := by
            rw [List.map_reverse, List.filter_reverse]
          rw [hrev, List.length_reverse]
          have hmap : (List.range st.tCur).map (fun i => arrs.getD i 0) = arrs.take st.tCur := by
            apply List.ext_getElem
            · simp; omega
            · intro i hi1 hi2
              simp only [List.length_map, List.length_range] at hi1
              simp only [List.getElem_map, List.getElem_range, List.getElem_take]
              exact List.getD_eq_getElem arrs 0 (by omega)
          rw [← hmap, List.filter_map, List.length_map, List.filter_map, List.length_map]
          refine congrArg List.length (List.filter_congr fun i _ => ?_)
          simp only [Function.comp_apply, Nat.add_sub_cancel]
          cases h : arrs[i]?.getD 0 == b <;> simp_all
        have hsnap_len : snap.length = ni := by
          have hac := hv.2.2.2.2 b
          simp only [bucketAccounted, hph, ↓reduceIte] at hac
          unfold snap simActiveSnap
          rw [List.length_drop, hbe_len]; omega
        have hsnap_nodup : snap.Nodup := by
          unfold snap simActiveSnap simBucketEntries
          exact ((List.nodup_reverse.mpr List.nodup_range).map (fun _ _ h => by omega)).filter _ |>.drop
        have hsnap_mem : ∀ r < ni, 1 ≤ snap.getD r 0 ∧ snap.getD r 0 ≤ st.tCur := by
          intro r hr
          rw [List.getD_eq_getElem _ 0 (by omega)]
          have hm : snap[r]'(by omega) ∈ simBucketEntries arrs st.tCur b :=
            List.mem_of_mem_drop (List.getElem_mem _)
          simp only [simBucketEntries, List.mem_filter, List.mem_map, List.mem_reverse,
            List.mem_range] at hm
          obtain ⟨⟨i, hi, heq⟩, _⟩ := hm
          omega
        -- Build injective `zs : Fin ni → ZMod P`.
        set zs : Fin ni → ZMod P := fun r => (zVals.getD (snap.getD r.1 0 - 1) 0 : ZMod P)
        have hzs_val : ∀ r : Fin ni, (zs r).val = zVals.getD (snap.getD r.1 0 - 1) 0 := fun r => by
          have ⟨h1, h2⟩ := hsnap_mem r.1 r.2
          have hlt : zVals.getD (snap.getD r.1 0 - 1) 0 < P := by
            rw [List.getD_eq_getElem _ 0 (by omega)]
            exact hz_lt _ (List.getElem_mem _)
          exact ZMod.val_natCast_of_lt hlt
        have hzs_inj : Function.Injective zs := by
          intro r1 r2 heq
          have hval : zVals.getD (snap.getD r1.1 0 - 1) 0 = zVals.getD (snap.getD r2.1 0 - 1) 0 := by
            rw [← hzs_val r1, ← hzs_val r2, heq]
          have ⟨h1a, h1b⟩ := hsnap_mem r1.1 r1.2
          have ⟨h2a, h2b⟩ := hsnap_mem r2.1 r2.2
          have hgd1 := List.getD_eq_getElem zVals 0 (by omega : snap.getD r1.1 0 - 1 < zVals.length)
          have hgd2 := List.getD_eq_getElem zVals 0 (by omega : snap.getD r2.1 0 - 1 < zVals.length)
          rw [hgd1, hgd2] at hval
          have hidx : snap.getD r1.1 0 - 1 = snap.getD r2.1 0 - 1 :=
            (List.Nodup.getElem_inj_iff hz_nodup).mp hval
          have hsn : snap.getD r1.1 0 = snap.getD r2.1 0 := by omega
          have hgs1 := List.getD_eq_getElem snap 0 (by omega : r1.1 < snap.length)
          have hgs2 := List.getD_eq_getElem snap 0 (by omega : r2.1 < snap.length)
          rw [hgs1, hgs2] at hsn
          exact Fin.ext ((List.Nodup.getElem_inj_iff hsnap_nodup).mp hsn)
        -- Apply `secHash_collision_card_le` and transport via `decodeSecPair_equiv`.
        have hcol := secHash_collision_card_le (k := k) (p := P) (ncap := ncap) (c := ni)
          hk hp_lo hp_hi hncap1 hncap_le hni_le_ncap zs hzs_inj
        set e := decodeSecPair_equiv (2 ^ (q + 6)) hR_pos
        have hcard_le : ((Finset.univ : Finset (Fin D)).filter fun g =>
              !(simPickOracle zVals arrs P st.tCur
                ((decodeSecPair (2 ^ (q + 6)) g).1 % P)
                ((decodeSecPair (2 ^ (q + 6)) g).2 % P) st.iw).1 = true).card ≤
            ((Finset.univ : Finset (Fin (2 ^ (q + 6)) × Fin (2 ^ (q + 6)))).filter fun r =>
              ∃ i j : Fin ni, i ≠ j ∧
                secSlotVal P (r.1.1 % P) (r.2.1 % P) (zs i).val ncap =
                  secSlotVal P (r.1.1 % P) (r.2.1 % P) (zs j).val ncap).card := by
          refine Finset.card_le_card_of_injOn e (fun g hg => ?_) (fun _ _ _ _ h => e.injective h)
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
          simp only [simPickOracle, hph] at hg
          change (!(match firstCollIdx (fun r => secSlotVal P ((decodeSecPair (2 ^ (q + 6)) g).1 % P)
              ((decodeSecPair (2 ^ (q + 6)) g).2 % P) (zVals.getD (snap.getD r 0 - 1) 0) ncap) ni with
            | none => (true, ni)
            | some c => (false, c)).1) = true at hg
          cases hfc : firstCollIdx (fun r => secSlotVal P ((decodeSecPair (2 ^ (q + 6)) g).1 % P)
              ((decodeSecPair (2 ^ (q + 6)) g).2 % P) (zVals.getD (snap.getD r 0 - 1) 0) ncap) ni with
          | none => rw [hfc] at hg; simp at hg
          | some c =>
            obtain ⟨hc_lt, _, r0, hr0_lt, hr0_eq⟩ := (firstCollIdx_spec _ ni).2 c hfc
            refine ⟨⟨r0, by omega⟩, ⟨c, hc_lt⟩, fun h => by simp [Fin.ext_iff] at h; omega, ?_⟩
            simpa only [hzs_val, e, decodeSecPair_equiv, Equiv.coe_fn_mk, decodeSecPair] using hr0_eq
        exact le_trans (Nat.mul_le_mul_left 4 hcard_le) hcol
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        simp
    · simp
  · -- 4. `fail st g = true → budget (next st g) ≤ budget st`
    intro st g hf
    dsimp only [fail, qSimFail] at hf
    split_ifs at hf with hv
    · cases hph : st.iw.phase with
      | pickG b bs oi ni td =>
        dsimp only [budget, qSimBudget]
        simp only [hv, ↓reduceIte]
        by_cases hv' : (next st g).Valid s B arrs t₂
        · simp only [hv', ↓reduceIte]
          set r := decodeSecPair (2 ^ (q + 6)) g
          set res := simPickOracle zVals arrs P st.tCur (r.1 % P) (r.2 % P) st.iw
          have hres_f : res.1 = false := by
            simp only [hph, Bool.not_eq_true'] at hf; exact hf
          set iw1 := (st.iw.bgStep B (fun _ => res)).1
          have hiw1_ph : iw1.phase = .insertG b bs oi ni (td + 1) (min res.2 ni) true := by
            rcases hres : res with ⟨rf, rc⟩
            rw [hres] at hres_f; dsimp only at hres_f; subst hres_f
            simp [iw1, IdealWorker.bgStep, hph, hres]
          have hiw1_pw : pendingWeight B s iw1 = pendingWeight B s st.iw := by
            rcases hres : res with ⟨rf, rc⟩
            rw [hres] at hres_f; dsimp only at hres_f; subst hres_f
            simp [iw1, IdealWorker.bgStep, hph, hres, pendingWeight]
          have hnext : next st g = match st.remInArr with
            | 0 => if st.tCur < t₂ then
                { iw := iw1.arrive (arrs.getD st.tCur 0), tCur := st.tCur + 1,
                  remInArr := dictCbg - 1, active := true }
              else { iw := iw1, tCur := st.tCur, remInArr := 0, active := false }
            | r' + 1 => { iw := iw1, tCur := st.tCur, remInArr := r', active := true } := by
            simp [next, qSimNext, hv, hph, iw1, res, r]
          rw [hnext]
          cases hrem : st.remInArr with
          | zero =>
            by_cases hlt : st.tCur < t₂
            · simp only [hlt, ↓reduceIte]
              have ht_lt : st.tCur < arrs.length := by omega
              have hb_lt : arrs.getD st.tCur 0 < s := by
                rw [List.getD_eq_getElem _ 0 ht_lt]; exact harrs _ (List.getElem_mem _)
              have hsum_split : ∑ u ∈ Finset.Ico st.tCur t₂, B (arrs.getD u 0) =
                  B (arrs.getD st.tCur 0) + ∑ u ∈ Finset.Ico (st.tCur + 1) t₂, B (arrs.getD u 0) :=
                Finset.sum_eq_sum_Ico_succ_bot hlt _
              have hpw_arr : pendingWeight B s (iw1.arrive (arrs.getD st.tCur 0)) =
                  pendingWeight B s iw1 + B (arrs.getD st.tCur 0) :=
                pendingWeight_arrive hb_lt iw1
              have hph_arr : (iw1.arrive (arrs.getD st.tCur 0)).phase = iw1.phase := rfl
              rw [hph_arr, hiw1_ph, hpw_arr, hiw1_pw, hsum_split, hph]
              simp only [pendingCommitSub, Nat.sub_zero]; omega
            · simp only [hlt, ↓reduceIte, hiw1_ph, hiw1_pw, hph, pendingCommitSub, Nat.sub_zero]; omega
          | succ r' =>
            simp only [hiw1_ph, hiw1_pw, hph, pendingCommitSub, Nat.sub_zero]; omega
        · simp only [hv', ↓reduceIte]; exact Nat.zero_le _
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        simp [hph] at hf
  · -- 5. `fail st g = false → budget (next st g) + wt st ≤ budget st`
    intro st g hf
    dsimp only [fail, qSimFail] at hf
    by_cases hv : st.Valid s B arrs t₂
    · simp only [hv, ↓reduceIte] at hf
      dsimp only [budget, wt, qSimBudget, qSimWt]
      simp only [hv, ↓reduceIte]
      by_cases hv' : (next st g).Valid s B arrs t₂
      · simp only [hv', ↓reduceIte]
        set iw1 := match st.iw.phase with
          | .pickG _ _ _ _ _ =>
            let (r1, r2) := decodeSecPair (2 ^ (q + 6)) g
            (st.iw.bgStep B (fun _ => simPickOracle zVals arrs P st.tCur (r1 % P) (r2 % P) st.iw)).1
          | _ => (st.iw.bgStep B (fun _ => (true, 0))).1
        have hnext : next st g = match st.remInArr with
          | 0 => if st.tCur < t₂ then
              { iw := iw1.arrive (arrs.getD st.tCur 0), tCur := st.tCur + 1,
                remInArr := dictCbg - 1, active := true }
            else { iw := iw1, tCur := st.tCur, remInArr := 0, active := false }
          | r' + 1 => { iw := iw1, tCur := st.tCur, remInArr := r', active := true } := by
          dsimp only [next, qSimNext]; simp only [hv, ↓reduceIte]; rfl
        -- Helper: arrival cancels `remArrsWeight` and leaves `phase` unchanged!
        have hrem_eq :
            pendingWeight B s (next st g).iw +
                (∑ u ∈ Finset.Ico (next st g).tCur t₂, B (arrs.getD u 0)) -
                pendingCommitSub B (next st g).iw.phase =
            pendingWeight B s iw1 + (∑ u ∈ Finset.Ico st.tCur t₂, B (arrs.getD u 0)) -
                pendingCommitSub B iw1.phase := by
          rw [hnext]
          cases st.remInArr with
          | zero =>
            by_cases hlt : st.tCur < t₂
            · simp only [hlt, ↓reduceIte]
              have ht_lt : st.tCur < arrs.length := by omega
              have hb_lt : arrs.getD st.tCur 0 < s := by
                rw [List.getD_eq_getElem _ 0 ht_lt]; exact harrs _ (List.getElem_mem _)
              have hsum_split : ∑ u ∈ Finset.Ico st.tCur t₂, B (arrs.getD u 0) =
                  B (arrs.getD st.tCur 0) + ∑ u ∈ Finset.Ico (st.tCur + 1) t₂, B (arrs.getD u 0) :=
                Finset.sum_eq_sum_Ico_succ_bot hlt _
              have hpw_arr := pendingWeight_arrive (B := B) hb_lt iw1
              have hph_arr : (iw1.arrive (arrs.getD st.tCur 0)).phase = iw1.phase := rfl
              rw [hph_arr, hpw_arr, hsum_split]; omega
            · simp [hlt]
          | succ _ => rfl
        rw [hrem_eq]
        -- Now case-split on `st.iw.phase`.
        cases hph : st.iw.phase with
        | pickG b bs oi ni td =>
          simp only [hph, Bool.not_eq_false'] at hf
          set r := decodeSecPair (2 ^ (q + 6)) g
          set res := simPickOracle zVals arrs P st.tCur (r.1 % P) (r.2 % P) st.iw
          have hiw1_ph : iw1.phase = .insertG b bs oi ni (td + 1) ni false := by
            have h1 : iw1 = (st.iw.bgStep B (fun _ => res)).1 := by simp [iw1, hph, res, r]
            rw [h1]; unfold IdealWorker.bgStep; rw [hph]
            cases hres : res with
            | mk rf rc => rw [hres] at hf; dsimp only at hf ⊢; subst hf; rfl
          have hiw1_pw : pendingWeight B s iw1 = pendingWeight B s st.iw := by
            rcases hres : res with ⟨rf, rc⟩
            rw [hres] at hf; dsimp only at hf; subst hf
            simp [iw1, IdealWorker.bgStep, hph, hres, res, r, pendingWeight]
          have hwf := hv.2.2.1.phase_wf; simp only [hph] at hwf
          have hpw_ge : B b ≤ pendingWeight B s st.iw := by
            unfold pendingWeight; rw [hph]
            exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hwf.2.2.1)
          rw [hiw1_ph, hiw1_pw]; simp only [pendingCommitSub, Nat.sub_zero]; omega
        | idle =>
          have hpw := pendingWeight_bgStep (B := B) (fun _ => (true, 0)) hv.2.1
          have hiw1_eq : iw1 = (st.iw.bgStep B (fun _ => (true, 0))).1 := by simp [iw1, hph]
          have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
            rw [hiw1_eq]; unfold IdealWorker.bgStep; rw [hph]; cases st.iw.queue <;> simp [hph, pendingCommitSub]
          rw [← hiw1_eq] at hpw
          rw [hiw1_ph]
          simp only [commitWeight, hph, add_zero] at hpw
          simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
        | copy i bs oi rem =>
          have hpw := pendingWeight_bgStep (B := B) (fun _ => (true, 0)) hv.2.1
          have hiw1_eq : iw1 = (st.iw.bgStep B (fun _ => (true, 0))).1 := by simp [iw1, hph]
          have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
            rw [hiw1_eq]; unfold IdealWorker.bgStep; rw [hph]; cases rem <;> simp [pendingCommitSub]
          rw [← hiw1_eq] at hpw
          rw [hiw1_ph]
          simp only [commitWeight, hph, add_zero] at hpw
          simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
        | insertG i bs oi ni td rem failed =>
          have hpw := pendingWeight_bgStep (B := B) (fun _ => (true, 0)) hv.2.1
          have hiw1_eq : iw1 = (st.iw.bgStep B (fun _ => (true, 0))).1 := by simp [iw1, hph]
          rw [← hiw1_eq] at hpw
          cases rem with
          | zero =>
            cases failed with
            | true =>
              have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
                rw [hiw1_eq]; simp [IdealWorker.bgStep, hph, pendingCommitSub]
              rw [hiw1_ph]; simp only [commitWeight, hph, add_zero] at hpw
              simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
            | false =>
              have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
                rw [hiw1_eq]; simp [IdealWorker.bgStep, hph, pendingCommitSub]
              rw [hiw1_ph]; simp only [commitWeight, hph] at hpw
              simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
          | succ r' =>
            cases failed with
            | true =>
              have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
                rw [hiw1_eq]; simp [IdealWorker.bgStep, hph, pendingCommitSub]
              rw [hiw1_ph]; simp only [commitWeight, hph, add_zero] at hpw
              simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
            | false =>
              have hiw1_ph : pendingCommitSub B iw1.phase = B i := by
                rw [hiw1_eq]; simp [IdealWorker.bgStep, hph, pendingCommitSub]
              rw [hiw1_ph]; simp only [commitWeight, hph, add_zero] at hpw
              simp only [pendingCommitSub, add_zero]; omega
        | clearG i bs oi ni td rem =>
          have hpw := pendingWeight_bgStep (B := B) (fun _ => (true, 0)) hv.2.1
          have hiw1_eq : iw1 = (st.iw.bgStep B (fun _ => (true, 0))).1 := by simp [iw1, hph]
          have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
            rw [hiw1_eq]; unfold IdealWorker.bgStep; rw [hph]; cases rem <;> simp [pendingCommitSub]
          rw [← hiw1_eq] at hpw
          rw [hiw1_ph]
          simp only [commitWeight, hph, add_zero] at hpw
          simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
        | commit i bs rem =>
          have hpw := pendingWeight_bgStep (B := B) (fun _ => (true, 0)) hv.2.1
          have hiw1_eq : iw1 = (st.iw.bgStep B (fun _ => (true, 0))).1 := by simp [iw1, hph]
          have hiw1_ph : pendingCommitSub B iw1.phase = 0 := by
            rw [hiw1_eq]; unfold IdealWorker.bgStep; rw [hph]; cases rem <;> simp [pendingCommitSub]
          rw [← hiw1_eq] at hpw
          rw [hiw1_ph]
          simp only [commitWeight, hph, add_zero] at hpw
          simp only [pendingCommitSub, add_zero, Nat.sub_zero]; omega
      · simp only [hv', ↓reduceIte, zero_add]
        -- `wt st ≤ budget st`
        cases hph : st.iw.phase with
        | pickG b bs _ _ _ =>
          have hwf := hv.2.2.1.phase_wf; simp only [hph] at hwf
          have hpw : B b ≤ pendingWeight B s st.iw := by
            unfold pendingWeight; rw [hph]
            exact Nat.le_add_right_of_le (Nat.le_mul_of_pos_left _ hwf.2.2.1)
          simp only [pendingCommitSub, Nat.sub_zero]; omega
        | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
          exact Nat.zero_le _
    · have hnv : ¬ (next st g).Valid s B arrs t₂ := fun h => by
        have := h.1; simp [next, qSimNext, hv] at this
      dsimp only [budget, wt, qSimBudget, qSimWt]
      simp only [hv, hnv, ↓reduceIte, add_zero, le_rfl]

/-- Predicate telling whether `QueueSimState` reads random bits on the current step. -/
noncomputable def qSimIsPick (s : ℕ) (B : ℕ → ℕ) (arrs : List ℕ) (t₂ : ℕ) (st : QueueSimState) : Bool :=
  letI := Classical.dec (st.Valid s B arrs t₂)
  if st.Valid s B arrs t₂ then
    match st.iw.phase with | .pickG _ _ _ _ _ => true | _ => false
  else false

/-- Tape-driven adaptive work matching `simIdealTrace`: reads `4 * mL * w` bits ONLY when
`qSimIsPick st = true`. -/
noncomputable def tapeAdaptiveWork (s q P w bk mL : ℕ) (B : ℕ → ℕ) (zVals arrs : List ℕ) (t₂ : ℕ) :
    (N : ℕ) → QueueSimState → (ℕ → Bool) → ℕ → ℕ
  | 0, _, _, _ => 0
  | N + 1, st, ω, pos =>
    let R := 2 ^ (q + 6)
    let hR_pos : 0 < R := Nat.two_pow_pos _
    if qSimIsPick s B arrs t₂ st then
      let r1 := randBitsVal ω pos w bk (2 * mL) (q + 6)
      let r2 := randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)
      let g : Fin (R * R) :=
        ⟨R * r1 + r2, by
          have h1 : r1 < R := randBitsVal_lt_two_pow ..
          have h2 : r2 < R := randBitsVal_lt_two_pow ..
          nlinarith⟩
      qSimWt s B arrs t₂ st +
        tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N
          (qSimNext s q P B zVals arrs t₂ st g) ω (pos + 4 * mL * w)
    else
      let g0 : Fin (R * R) := ⟨0, Nat.mul_pos hR_pos hR_pos⟩
      qSimWt s B arrs t₂ st +
        tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N
          (qSimNext s q P B zVals arrs t₂ st g0) ω pos

theorem tapeAdaptiveWork_shift (s q P w bk mL : ℕ) (B : ℕ → ℕ) (zVals arrs : List ℕ) (t₂ : ℕ)
    (ω : ℕ → Bool) (sh : ℕ) :
    ∀ N st pos,
      tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N st ω (sh + pos) =
        tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N st (fun i => ω (sh + i)) pos
  | 0, _, _ => rfl
  | N + 1, st, pos => by
    simp only [tapeAdaptiveWork]
    split_ifs with hp
    · have h1 : sh + pos + 2 * mL * w = sh + (pos + 2 * mL * w) := by omega
      have h2 : sh + pos + 4 * mL * w = sh + (pos + 4 * mL * w) := by omega
      have hg : (⟨2 ^ (q + 6) * randBitsVal ω (sh + pos) w bk (2 * mL) (q + 6) +
            randBitsVal ω (sh + pos + 2 * mL * w) w bk (2 * mL) (q + 6), by
            have h1' : randBitsVal ω (sh + pos) w bk (2 * mL) (q + 6) < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
            have h2' : randBitsVal ω (sh + pos + 2 * mL * w) w bk (2 * mL) (q + 6) < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
            nlinarith⟩ : Fin (2 ^ (q + 6) * 2 ^ (q + 6))) =
          ⟨2 ^ (q + 6) * randBitsVal (fun i => ω (sh + i)) pos w bk (2 * mL) (q + 6) +
            randBitsVal (fun i => ω (sh + i)) (pos + 2 * mL * w) w bk (2 * mL) (q + 6), by
            have h1' : randBitsVal (fun i => ω (sh + i)) pos w bk (2 * mL) (q + 6) < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
            have h2' : randBitsVal (fun i => ω (sh + i)) (pos + 2 * mL * w) w bk (2 * mL) (q + 6) < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
            nlinarith⟩ := by
        ext; dsimp only; rw [randBitsVal_shift, h1, randBitsVal_shift]
      rw [hg, h2, tapeAdaptiveWork_shift s q P w bk mL B zVals arrs t₂ ω sh N]
    · rw [tapeAdaptiveWork_shift s q P w bk mL B zVals arrs t₂ ω sh N]

/-- Key distributional bridge: for EVERY `N`, `st`, `pos`, `T`, the probability over `WordRAM.coins`
that `T ≤ tapeAdaptiveWork ... N st ω pos` is at most the uniform fraction of `Fin N → Fin D`
with `T ≤ finAdaptiveWork ... N st g`. -/
theorem coins_tapeAdaptiveWork_le {s q P w bk mL : ℕ} {B : ℕ → ℕ} {zVals arrs : List ℕ} {t₂ : ℕ}
    (hbk1 : 1 ≤ bk) (hbkw : bk ≤ w) (hq6 : q + 6 ≤ 2 * mL * bk) :
    ∀ N st pos T,
      let D := 2 ^ (q + 6) * 2 ^ (q + 6)
      coins {ω | T ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N st ω pos} ≤
        (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
          T ≤ finAdaptiveWork (qSimWt s B arrs t₂) (qSimNext s q P B zVals arrs t₂) N st g).card :
            ENNReal) / ((D : ENNReal) ^ N) := by
  set R := 2 ^ (q + 6)
  set D := R * R
  have hR_pos : 0 < R := Nat.two_pow_pos _
  have hD_pos : 0 < D := Nat.mul_pos hR_pos hR_pos
  have hD_ne : (D : ENNReal) ≠ 0 := by exact_mod_cast hD_pos.ne'
  have hD_top : (D : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top D
  intro N
  induction N with
  | zero =>
    intro st pos T
    simp only [tapeAdaptiveWork, finAdaptiveWork, pow_zero, div_one]
    by_cases hT : T ≤ 0
    · have hT0 : T = 0 := by omega
      subst hT0
      simp only [le_refl, Set.ofPred_true, Finset.filter_true, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, pow_zero, Nat.cast_one]
      exact le_of_eq measure_univ
    · simp [hT]
  | succ N ih =>
    intro st pos T
    set wt := qSimWt s B arrs t₂
    set next := qSimNext s q P B zVals arrs t₂
    let e : (Fin D × (Fin N → Fin D)) ≃ (Fin (N + 1) → Fin D) :=
      { toFun := fun p => Fin.cons p.1 p.2
        invFun := fun g => (g 0, fun i => g i.succ)
        left_inv := fun ⟨g0, rest⟩ => by ext <;> simp
        right_inv := fun g => by ext i; refine Fin.cases ?_ ?_ i <;> simp }
    have hcard_split :
        ((Finset.univ : Finset (Fin (N + 1) → Fin D)).filter fun g =>
          T ≤ finAdaptiveWork wt next (N + 1) st g).card =
        ∑ g0 : Fin D, ((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
          T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card := by
      have h1 : ((Finset.univ : Finset (Fin (N + 1) → Fin D)).filter fun g =>
            T ≤ finAdaptiveWork wt next (N + 1) st g).card =
          ((Finset.univ : Finset (Fin D × (Fin N → Fin D))).filter fun p =>
            T ≤ finAdaptiveWork wt next (N + 1) st (e p)).card := by
        refine Finset.card_bij (fun g _ => e.symm g) (fun g hg => ?_)
          (fun _ _ _ _ h => e.symm.injective h) (fun p hp => ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e.apply_symm_apply] at hg ⊢
          exact hg
        · refine ⟨e p, ?_, e.symm_apply_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [h1]
      have h2 : ((Finset.univ : Finset (Fin D × (Fin N → Fin D))).filter fun p =>
            T ≤ finAdaptiveWork wt next (N + 1) st (e p)) =
          (Finset.univ : Finset (Fin D)).biUnion fun g0 =>
            ((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
              T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).image (fun rest => (g0, rest)) := by
        ext ⟨g0, rest⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, Prod.mk.injEq, e, Equiv.coe_fn_mk, finAdaptiveWork,
          Fin.cons_zero, Fin.cons_succ]
        constructor
        · intro h
          refine ⟨g0, rest, ?_, rfl, rfl⟩
          change T ≤ wt st + finAdaptiveWork wt next N (next st g0) rest at h
          omega
        · rintro ⟨g0', rest', h, rfl, rfl⟩
          change T ≤ wt st + finAdaptiveWork wt next N (next st g0') rest'
          omega
      rw [h2, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun g0 _ => Finset.card_image_of_injective _ fun _ _ h => by
          simpa using h
      · intro a _ b _ hab
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
          exact hab (Prod.mk.inj hEq).1.symm
    by_cases hp : qSimIsPick s B arrs t₂ st = true
    · -- `.pickG` step: read `(r1, r2)` from `ω[pos .. pos + 4*mL*w)` and condition on `g0 : Fin D`.
      let readG : (ℕ → Bool) → Fin D := fun ω =>
        let r1 := randBitsVal ω pos w bk (2 * mL) (q + 6)
        let r2 := randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)
        ⟨R * r1 + r2, by
          have h1 : r1 < R := randBitsVal_lt_two_pow ..
          have h2 : r2 < R := randBitsVal_lt_two_pow ..
          dsimp only [D]; nlinarith⟩
      have hsub : {ω | T ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (N + 1) st ω pos} ⊆
          ⋃ g0 : Fin D, {ω | readG ω = g0 ∧
            T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω
              (pos + 4 * mL * w)} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq, tapeAdaptiveWork, hp, ↓reduceIte] at hω
        refine Set.mem_iUnion.mpr ⟨readG ω, rfl, ?_⟩
        dsimp only [wt, next, readG, R] at hω ⊢
        omega
      have hper : ∀ g0 : Fin D,
          coins {ω | readG ω = g0 ∧
            T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω
              (pos + 4 * mL * w)} ≤
          (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
            T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
            ((D : ENNReal) ^ (N + 1)) := by
        intro g0
        let τ : (ℕ → Bool) → Option (ℕ × Unit) := fun ω =>
          if readG ω = g0 then some (pos + 4 * mL * w, ()) else none
        have hτ_det : PrefixDetermined τ := by
          intro ω₁ ω₂ q' u h1 heq
          dsimp only [τ] at h1 ⊢
          split_ifs at h1 with hrg
          · cases h1
            have hrg_eq : readG ω₁ = readG ω₂ := by
              ext; dsimp only [readG]
              have h4 : 2 * mL * w + 2 * mL * w = 4 * mL * w := by ring
              have h1' := randBitsVal_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos) (w := w) (b := bk)
                (n := 2 * mL) (bits := q + 6) hbkw fun i _ hi2 => (heq i (by omega)).symm
              have h2' := randBitsVal_congr (ω₁ := ω₁) (ω₂ := ω₂) (pos := pos + 2 * mL * w) (w := w)
                (b := bk) (n := 2 * mL) (bits := q + 6) hbkw fun i _ hi2 => (heq i (by omega)).symm
              rw [h1', h2']
            rw [← hrg_eq]; simp [hrg]
        have hsub_g : {ω | readG ω = g0 ∧
            T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω
              (pos + 4 * mL * w)} ⊆
            {ω | ∃ q' u, τ ω = some (q', u) ∧
              (fun i => ω (q' + i)) ∈
                {ω' | T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω' 0}} := by
          intro ω ⟨hrg, hwork⟩
          refine ⟨pos + 4 * mL * w, (), by simp [τ, hrg], ?_⟩
          simp only [Set.mem_ofPred_eq]
          have hsh := tapeAdaptiveWork_shift s q P w bk mL B zVals arrs t₂ ω (pos + 4 * mL * w)
            N (next st g0) 0
          rw [add_zero] at hsh
          rwa [← hsh]
        have hτ_some : coins {ω | (τ ω).isSome} ≤ (1 : ENNReal) / (D : ENNReal) := by
          have hsub_pair : {ω | (τ ω).isSome} ⊆
              {ω | (randBitsVal ω pos w bk (2 * mL) (q + 6),
                    randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)) ∈
                ({(g0.1 / R, g0.1 % R)} : Finset (ℕ × ℕ))} := by
            intro ω hω
            simp only [Set.mem_ofPred_eq, τ] at hω
            have hrg : readG ω = g0 := by by_contra hne; simp [hne] at hω
            have hval : R * randBitsVal ω pos w bk (2 * mL) (q + 6) +
                randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6) = g0.1 :=
              congrArg Fin.val hrg
            have hr2_lt : randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6) < R :=
              randBitsVal_lt_two_pow ..
            simp only [Set.mem_ofPred_eq, Finset.mem_singleton, Prod.mk.injEq]
            constructor
            · rw [← hval, Nat.mul_add_div hR_pos, Nat.div_eq_of_lt hr2_lt, add_zero]
            · rw [← hval, Nat.mul_add_mod, Nat.mod_eq_of_lt hr2_lt]
          calc coins {ω | (τ ω).isSome}
              ≤ coins {ω | (randBitsVal ω pos w bk (2 * mL) (q + 6),
                  randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)) ∈
                  ({(g0.1 / R, g0.1 % R)} : Finset (ℕ × ℕ))} := measure_mono hsub_pair
            _ = (({(g0.1 / R, g0.1 % R)} : Finset (ℕ × ℕ)).card : ENNReal) /
                  ((2 : ENNReal) ^ (q + 6) * (2 : ENNReal) ^ (q + 6)) :=
                coins_randBitsVal_pair_mem (pos := pos) hbk1 hbkw hq6 fun p hp => by
                  rcases p with ⟨p1, p2⟩
                  rw [Finset.mem_singleton, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  exact ⟨Nat.div_lt_of_lt_mul g0.2, Nat.mod_lt g0.1 hR_pos⟩
            _ = (1 : ENNReal) / (D : ENNReal) := by
                simp [D, R]
        calc coins {ω | readG ω = g0 ∧ _}
            ≤ coins {ω | ∃ q' u, τ ω = some (q', u) ∧ _} := measure_mono hsub_g
          _ ≤ coins {ω | (τ ω).isSome} *
              (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
                T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
                ((D : ENNReal) ^ N) := by
              rw [mul_div_assoc]
              exact coins_fresh_bits_shift_mul τ hτ_det _ fun _ _ _ _ =>
                ih (next st g0) 0 (T - wt st)
          _ ≤ ((1 : ENNReal) / (D : ENNReal)) *
              ((((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
                T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
                ((D : ENNReal) ^ N)) := by
              rw [mul_div_assoc]; gcongr
          _ = (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
                T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
                ((D : ENNReal) ^ (N + 1)) := by
              rw [div_eq_mul_inv, div_eq_mul_inv, mul_mul_mul_comm, one_mul,
                  ← ENNReal.mul_inv (Or.inl hD_ne) (Or.inl hD_top),
                  ← pow_succ' (D : ENNReal) N, ← div_eq_mul_inv]
      calc coins {ω | T ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (N + 1) st ω pos}
          ≤ coins (⋃ g0 : Fin D, {ω | readG ω = g0 ∧
              T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω
                (pos + 4 * mL * w)}) := measure_mono hsub
        _ ≤ ∑ g0 : Fin D, coins {ω | readG ω = g0 ∧
              T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω
                (pos + 4 * mL * w)} := by
            simpa using measure_biUnion_finset_le (Finset.univ : Finset (Fin D)) _
        _ ≤ ∑ g0 : Fin D,
              (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
                T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
                ((D : ENNReal) ^ (N + 1)) := Finset.sum_le_sum fun g0 _ => hper g0
        _ = (∑ g0 : Fin D,
              (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
                T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal)) /
                ((D : ENNReal) ^ (N + 1)) := by
            simp only [div_eq_mul_inv, Finset.sum_mul]
        _ = (((Finset.univ : Finset (Fin (N + 1) → Fin D)).filter fun g =>
              T ≤ finAdaptiveWork wt next (N + 1) st g).card : ENNReal) /
                ((D : ENNReal) ^ (N + 1)) := by
            rw [hcard_split]; push_cast; rfl
    · -- Non-`.pickG` step: `wt st = 0` and `next st g` is independent of `g`.
      have hwt0 : wt st = 0 := by
        dsimp only [wt, qSimWt, qSimIsPick] at hp ⊢
        split_ifs at hp ⊢
        · cases hph : st.iw.phase <;> simp [hph] at hp ⊢
        · rfl
      set g0 : Fin D := ⟨0, hD_pos⟩
      have hnext_const : ∀ g : Fin D, next st g = next st g0 := fun g => by
        dsimp only [next, qSimNext, qSimIsPick] at hp ⊢
        by_cases hv : st.Valid s B arrs t₂
        · simp only [hv, ↓reduceIte] at hp ⊢
          cases hph : st.iw.phase <;> simp [hph] at hp ⊢
        · simp only [hv, ↓reduceIte]
      have hset_eq : {ω | T ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (N + 1) st ω pos} =
          {ω | T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω pos} := by
        ext ω
        simp only [Set.mem_ofPred_eq, tapeAdaptiveWork, hp, Bool.false_eq_true, ↓reduceIte]
        change T ≤ wt st + _ ↔ T - wt st ≤ _
        rw [hwt0, zero_add, Nat.sub_zero]
      rw [hset_eq]
      have hcard_mul :
          ((Finset.univ : Finset (Fin (N + 1) → Fin D)).filter fun g =>
            T ≤ finAdaptiveWork wt next (N + 1) st g).card =
          D * ((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
            T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card := by
        rw [hcard_split]
        have hcongr : ∀ g : Fin D,
            ((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
              T - wt st ≤ finAdaptiveWork wt next N (next st g) rest).card =
            ((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
              T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card := fun g => by
          rw [hnext_const g]
        simp_rw [hcongr]
        simp [Fintype.card_fin]
      calc coins {ω | T - wt st ≤ tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ N (next st g0) ω pos}
          ≤ (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
              T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal) /
                ((D : ENNReal) ^ N) := ih (next st g0) pos (T - wt st)
        _ = ((D : ENNReal) * (((Finset.univ : Finset (Fin N → Fin D)).filter fun rest =>
              T - wt st ≤ finAdaptiveWork wt next N (next st g0) rest).card : ENNReal)) /
              ((D : ENNReal) * ((D : ENNReal) ^ N)) :=
            (ENNReal.mul_div_mul_left _ _ hD_ne hD_top).symm
        _ = (((Finset.univ : Finset (Fin (N + 1) → Fin D)).filter fun g =>
              T ≤ finAdaptiveWork wt next (N + 1) st g).card : ENNReal) /
              ((D : ENNReal) ^ (N + 1)) := by
            rw [hcard_mul, pow_succ' (D : ENNReal) N]
            push_cast; rfl

theorem simBgStep_trialWork_le {zVals arrs bw w bk q mL P t ω iw pos} :
    iw.trialWork ≤ (simBgStep zVals arrs bw w bk q mL P t ω iw pos).1.trialWork := by
  unfold simBgStep
  cases hph : iw.phase <;> simp only [hph, IdealWorker.bgStep]
  · cases iw.queue <;> simp
  · cases ‹ℕ› <;> simp
  · simp
  · cases ‹ℕ› with
    | zero => split_ifs <;> simp
    | succ _ => simp
  · cases ‹ℕ› <;> simp
  · cases ‹ℕ› <;> simp

theorem simBgStep_trialWork_of_ne_pickG {zVals arrs bw w bk q mL P t ω iw pos}
    (hnp : ∀ b bs oi ni td, iw.phase ≠ .pickG b bs oi ni td) :
    (simBgStep zVals arrs bw w bk q mL P t ω iw pos).1.trialWork = iw.trialWork := by
  unfold simBgStep
  cases hph : iw.phase with
  | pickG b bs oi ni td => exact absurd hph (hnp b bs oi ni td)
  | idle => simp only [IdealWorker.bgStep, hph]; cases iw.queue <;> simp
  | copy _ _ _ rem => simp only [IdealWorker.bgStep, hph]; cases rem <;> simp
  | insertG _ _ _ _ _ rem _ =>
    simp only [IdealWorker.bgStep, hph]
    cases rem with
    | zero => split_ifs <;> simp
    | succ _ => simp
  | clearG _ _ _ _ _ rem => simp only [IdealWorker.bgStep, hph]; cases rem <;> simp
  | commit _ _ rem => simp only [IdealWorker.bgStep, hph]; cases rem <;> simp

theorem simRunBgSteps_trialWork_le {zVals arrs bw w bk q mL P t ω} :
    ∀ n iw pos, iw.trialWork ≤ (simRunBgSteps zVals arrs bw w bk q mL P t ω n iw pos).1.trialWork
  | 0, _, _ => le_rfl
  | n + 1, _, _ => le_trans simBgStep_trialWork_le (simRunBgSteps_trialWork_le n _ _)

theorem simIdealTrace_trialWork_mono {zVals arrs bw w bk q mL P ω pos0} :
    ∀ {a b : ℕ}, a ≤ b →
      (simIdealTrace zVals arrs bw w bk q mL P ω pos0 a).1.trialWork ≤
        (simIdealTrace zVals arrs bw w bk q mL P ω pos0 b).1.trialWork := by
  intro a b hab
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le hab
  clear hab
  induction delta with
  | zero => exact le_rfl
  | succ delta ihd =>
    refine le_trans ihd ?_
    rw [show a + (delta + 1) = (a + delta) + 1 by omega]
    simp only [simIdealTrace]
    cases arrs[a + delta]? with
    | none => exact le_rfl
    | some bb =>
      exact simRunBgSteps_trialWork_le dictCbg
        ((simIdealTrace zVals arrs bw w bk q mL P ω pos0 (a + delta)).1.arrive bb) _

/-- Exact equality between `trialWork` increment of `simIdealTrace` on `[t₁, t₂]` and
`tapeAdaptiveWork` starting from `{ iw := iw₁.arrive (arrs.getD t₁ 0), tCur := t₁ + 1, ... }`. -/
theorem simIdealTrace_trialWork_eq_tapeAdaptiveWork {s q P w bk mL : ℕ}
    {zVals arrs : List ℕ} (harrs : ∀ b ∈ arrs, b < s)
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ arrs.length) (ω : ℕ → Bool) (pos0 : ℕ) :
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    let tr := simIdealTrace zVals arrs B w bk q mL P ω pos0
    let st0 : QueueSimState :=
      { iw := (tr t₁).1.arrive (arrs.getD t₁ 0), tCur := t₁ + 1,
        remInArr := dictCbg - 1, active := true }
    (tr t₂).1.trialWork - (tr t₁).1.trialWork =
      tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (dictCbg * (t₂ - t₁)) st0 ω (tr t₁).2.2 := by
  intro B tr st0
  have hR_pos : 0 < 2 ^ (q + 6) := Nat.two_pow_pos _
  -- Inner helper: `m + 1` steps of `simRunBgSteps` from `st` (with `remInArr = m`)
  -- matches `m + 1` steps of `tapeAdaptiveWork` and lands at the next-arrival state!
  have hrun_eq : ∀ (m : ℕ) (tCur : ℕ) (iw : IdealWorker) (pos : ℕ) (remBlocks : ℕ),
      tCur + remBlocks = t₂ →
      1 ≤ tCur →
      WorkerInv s iw → SizeArenaInv s B iw →
      (∀ b, bucketAccounted iw b = arrsCount arrs tCur b) →
      ∀ (nextIw : IdealWorker) (nextPos : ℕ),
        nextIw = (simRunBgSteps zVals arrs B w bk q mL P tCur ω (m + 1) iw pos).1 →
        nextPos = (simRunBgSteps zVals arrs B w bk q mL P tCur ω (m + 1) iw pos).2.2 →
        let stEnd : QueueSimState :=
          if tCur < t₂ then
            { iw := nextIw.arrive (arrs.getD tCur 0), tCur := tCur + 1,
              remInArr := dictCbg - 1, active := true }
          else { iw := nextIw, tCur := tCur, remInArr := 0, active := false }
        tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (m + 1 + remBlocks * dictCbg)
          { iw := iw, tCur := tCur, remInArr := m, active := true } ω pos =
        (nextIw.trialWork - iw.trialWork) +
          tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (remBlocks * dictCbg) stEnd ω nextPos := by
    intro m
    induction m with
    | zero =>
      intro tCur iw pos remBlocks hsum ht1 hinv hsa hac nextIw nextPos hniw hnpos
      have hv : QueueSimState.Valid s B arrs t₂ { iw := iw, tCur := tCur, remInArr := 0, active := true } :=
        ⟨rfl, hinv, hsa, by dsimp only; omega, hac⟩
      have hrun_def : simRunBgSteps zVals arrs B w bk q mL P tCur ω 1 iw pos =
          simBgStep zVals arrs B w bk q mL P tCur ω iw pos := by
        simp [simRunBgSteps]
      rw [hrun_def] at hniw hnpos
      rw [show 0 + 1 + remBlocks * dictCbg = (remBlocks * dictCbg) + 1 by omega]
      simp only [tapeAdaptiveWork, qSimIsPick, qSimWt, qSimNext, hv, ↓reduceIte]
      cases hph : iw.phase with
      | pickG b bs oi ni td =>
        simp only [↓reduceIte]
        set r1 := randBitsVal ω pos w bk (2 * mL) (q + 6)
        set r2 := randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)
        have hdec : decodeSecPair (2 ^ (q + 6)) ⟨2 ^ (q + 6) * r1 + r2, by
              have h1 : r1 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
              have h2 : r2 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
              nlinarith⟩ = (r1, r2) := by
          have h2 : r2 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
          simp [decodeSecPair, Nat.mul_add_div hR_pos, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
        have hniw' : nextIw = (iw.bgStep B (fun _ => simPickOracle zVals arrs P tCur (r1 % P) (r2 % P) iw)).1 := by
          rw [hniw]; simp [simBgStep, hph, pickSecParamsPure, r1, r2]
        have hnpos' : nextPos = pos + 4 * mL * w := by
          rw [hnpos]; simp [simBgStep, hph, pickSecParamsPure]
        have htw : nextIw.trialWork - iw.trialWork = B b := by
          rw [hniw']; simp [IdealWorker.bgStep, hph]
        rw [hdec, ← hniw', ← hnpos', htw]
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hniw' : nextIw = (iw.bgStep B (fun _ => (true, 0))).1 := by
          rw [hniw]; simp [simBgStep, hph]
        have hnpos' : nextPos = pos := by
          rw [hnpos]; simp [simBgStep, hph]
        have htw : nextIw.trialWork - iw.trialWork = 0 := by
          rw [hniw, simBgStep_trialWork_of_ne_pickG (fun _ _ _ _ _ => by rw [hph]; simp), Nat.sub_self]
        rw [← hniw', ← hnpos', htw]
    | succ m ih =>
      intro tCur iw pos remBlocks hsum ht1 hinv hsa hac nextIw nextPos hniw hnpos
      have hv : QueueSimState.Valid s B arrs t₂
          { iw := iw, tCur := tCur, remInArr := m + 1, active := true } :=
        ⟨rfl, hinv, hsa, by dsimp only; omega, hac⟩
      set s1 := simBgStep zVals arrs B w bk q mL P tCur ω iw pos
      have hniw1 : nextIw = (simRunBgSteps zVals arrs B w bk q mL P tCur ω (m + 1) s1.1 s1.2.2).1 := by
        simpa [simRunBgSteps, s1] using hniw
      have hnpos1 : nextPos = (simRunBgSteps zVals arrs B w bk q mL P tCur ω (m + 1) s1.1 s1.2.2).2.2 := by
        simpa [simRunBgSteps, s1] using hnpos
      have hs1_inv : WorkerInv s s1.1 := simBgStep_workerInv hinv
      have hs1_sa : SizeArenaInv s B s1.1 := simBgStep_sizeArenaInv hinv hsa
      have hs1_ac : ∀ b, bucketAccounted s1.1 b = arrsCount arrs tCur b := fun b => by
        rw [simBgStep_bucketAccounted hsa b, hac b]
      have hih := ih tCur s1.1 s1.2.2 remBlocks hsum ht1 hs1_inv hs1_sa hs1_ac
        nextIw nextPos hniw1 hnpos1
      have htw12 : s1.1.trialWork ≤ nextIw.trialWork := by
        rw [hniw1]; exact simRunBgSteps_trialWork_le (m + 1) s1.1 s1.2.2
      rw [show m + 1 + 1 + remBlocks * dictCbg = (m + 1 + remBlocks * dictCbg) + 1 by omega]
      simp only [tapeAdaptiveWork, qSimIsPick, qSimWt, qSimNext, hv, ↓reduceIte]
      cases hph : iw.phase with
      | pickG b bs oi ni td =>
        simp only [↓reduceIte]
        set r1 := randBitsVal ω pos w bk (2 * mL) (q + 6)
        set r2 := randBitsVal ω (pos + 2 * mL * w) w bk (2 * mL) (q + 6)
        have hdec : decodeSecPair (2 ^ (q + 6)) ⟨2 ^ (q + 6) * r1 + r2, by
              have h1 : r1 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
              have h2 : r2 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
              nlinarith⟩ = (r1, r2) := by
          have h2 : r2 < 2 ^ (q + 6) := randBitsVal_lt_two_pow ..
          simp [decodeSecPair, Nat.mul_add_div hR_pos, Nat.div_eq_of_lt h2, Nat.mod_eq_of_lt h2]
        have hs1_1 : s1.1 = (iw.bgStep B (fun _ => simPickOracle zVals arrs P tCur (r1 % P) (r2 % P) iw)).1 := by
          simp [s1, simBgStep, hph, pickSecParamsPure, r1, r2]
        have hs1_pos : s1.2.2 = pos + 4 * mL * w := by
          simp [s1, simBgStep, hph, pickSecParamsPure]
        have htw01 : s1.1.trialWork = iw.trialWork + B b := by
          rw [hs1_1]; simp [IdealWorker.bgStep, hph]
        rw [hdec, ← hs1_1, ← hs1_pos, hih]
        omega
      | idle | copy _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hs1_1 : s1.1 = (iw.bgStep B (fun _ => (true, 0))).1 := by
          simp [s1, simBgStep, hph]
        have hs1_pos : s1.2.2 = pos := by
          simp [s1, simBgStep, hph]
        have htw01 : s1.1.trialWork = iw.trialWork :=
          simBgStep_trialWork_of_ne_pickG (fun _ _ _ _ _ => by rw [hph]; simp)
        rw [← hs1_1, ← hs1_pos, hih, htw01, zero_add]
  -- Outer induction over remaining arrival blocks `d = t₂ - t₁`.
  have houter : ∀ (d : ℕ) (tCur : ℕ), tCur + d = t₂ →
      let stCur : QueueSimState :=
        if tCur < t₂ then
          { iw := (tr tCur).1.arrive (arrs.getD tCur 0), tCur := tCur + 1,
            remInArr := dictCbg - 1, active := true }
        else { iw := (tr tCur).1, tCur := tCur, remInArr := 0, active := false }
      tapeAdaptiveWork s q P w bk mL B zVals arrs t₂ (d * dictCbg) stCur ω (tr tCur).2.2 =
        (tr t₂).1.trialWork - (tr tCur).1.trialWork := by
    intro d
    induction d with
    | zero =>
      intro tCur hsum
      have heq : tCur = t₂ := by omega
      subst heq; simp [tapeAdaptiveWork]
    | succ d ih =>
      intro tCur hsum
      have hlt : tCur < t₂ := by omega
      have ht_lt : tCur < arrs.length := by omega
      have hb0_eq : arrs.getD tCur 0 = arrs[tCur] := List.getD_eq_getElem _ 0 ht_lt
      have htr_succ : tr (tCur + 1) =
          simRunBgSteps zVals arrs B w bk q mL P (tCur + 1) ω dictCbg
            ((tr tCur).1.arrive (arrs.getD tCur 0)) (tr tCur).2.2 := by
        simp only [tr, simIdealTrace, List.getElem?_eq_getElem ht_lt, hb0_eq]
      have hinv_t := simIdealTrace_workerInv (zVals := zVals) (bw := B) (w := w) (bk := bk)
        (q := q) (M := mL) (P := P) (ω := ω) (pos0 := pos0) harrs tCur
      have hsa_t := simIdealTrace_sizeArenaInv (zVals := zVals) (bw := B) (w := w) (bk := bk)
        (q := q) (M := mL) (P := P) (ω := ω) (pos0 := pos0) harrs tCur
      have hb0_lt : arrs.getD tCur 0 < s := by rw [hb0_eq]; exact harrs _ (List.getElem_mem _)
      have hac_b0 : bucketAccounted (tr tCur).1 (arrs.getD tCur 0) + 1 ≤ B (arrs.getD tCur 0) := by
        rw [simIdealTrace_bucketAccounted harrs tCur (arrs.getD tCur 0)]
        have h1 : arrsCount arrs tCur (arrs.getD tCur 0) + 1 =
            arrsCount arrs (tCur + 1) (arrs.getD tCur 0) := by
          unfold arrsCount
          rw [List.take_succ_eq_append_getElem ht_lt, List.filter_append, List.length_append, ← hb0_eq]
          simp
        rw [h1]; exact arrsCount_le_total arrs (tCur + 1) _
      have hac_all : ∀ b, bucketAccounted ((tr tCur).1.arrive (arrs.getD tCur 0)) b =
          arrsCount arrs (tCur + 1) b := fun b => by
        by_cases hbb : b = arrs.getD tCur 0
        · subst hbb
          have h1 : bucketAccounted ((tr tCur).1.arrive (arrs.getD tCur 0)) (arrs.getD tCur 0) =
              bucketAccounted (tr tCur).1 (arrs.getD tCur 0) + 1 := by
            simp only [bucketAccounted, IdealWorker.arrive, Function.update_self]; omega
          rw [h1, simIdealTrace_bucketAccounted harrs tCur]
          unfold arrsCount
          rw [List.take_succ_eq_append_getElem ht_lt, List.filter_append, List.length_append, ← hb0_eq]
          simp
        · have h1 : bucketAccounted ((tr tCur).1.arrive (arrs.getD tCur 0)) b =
              bucketAccounted (tr tCur).1 b := by
            simp only [bucketAccounted, IdealWorker.arrive, Function.update_of_ne hbb]
          rw [h1, simIdealTrace_bucketAccounted harrs tCur]
          unfold arrsCount
          rw [List.take_succ_eq_append_getElem ht_lt, List.filter_append, List.length_append, ← hb0_eq]
          have hne : (arrs.getD tCur 0 == b) = false := beq_false_of_ne (Ne.symm hbb)
          simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte, List.filter_nil,
            List.length_nil, add_zero]
      have h1 := hrun_eq (dictCbg - 1) (tCur + 1) ((tr tCur).1.arrive (arrs.getD tCur 0))
        (tr tCur).2.2 d (by omega) (by omega)
        (hinv_t.arrive hb0_lt) (hsa_t.arrive hac_b0) hac_all
        (tr (tCur + 1)).1 (tr (tCur + 1)).2.2
        (by rw [htr_succ]; rfl) (by rw [htr_succ]; rfl)
      have hih := ih (tCur + 1) (by omega)
      have hmul : (d + 1) * dictCbg = dictCbg - 1 + 1 + d * dictCbg := by unfold dictCbg; omega
      simp only [hlt, ↓reduceIte]
      rw [hmul, h1, hih]
      have htw_arr : ((tr tCur).1.arrive (arrs.getD tCur 0)).trialWork = (tr tCur).1.trialWork := rfl
      have hle1 : (tr tCur).1.trialWork ≤ (tr (tCur + 1)).1.trialWork :=
        simIdealTrace_trialWork_mono (by omega)
      have hle2 : (tr (tCur + 1)).1.trialWork ≤ (tr t₂).1.trialWork :=
        simIdealTrace_trialWork_mono (by omega)
      rw [htw_arr]; omega
  have hfin := houter (t₂ - t₁) t₁ (by omega)
  simp only [ht₁₂, ↓reduceIte] at hfin
  rw [mul_comm, ← hfin]

/-- **`Bad_queue` bound over `WordRAM.coins`**: for fixed valid `(P, logp, zVals, arrs)` avoiding
`Bad_max` and `Bad_blocks`, the probability over `WordRAM.coins` that `simIdealTrace` ever has
`Nat.sqrt k < iw.qSize` is at most `C_badQueue / k^8`. -/
theorem coins_simIdealTrace_badQueue_le {pos0 w k logp mL P : ℕ} [Fact P.Prime]
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w)
    (hlp_lo : dictQ k ≤ logp) (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (dictQ k + 3))
    (hmL_lo : dictQ k + 6 ≤ 2 * mL * dictBk k)
    (zVals arrs : List ℕ) (hz_len : zVals.length = arrs.length) (harrs_len : arrs.length ≤ k)
    (hz_lt : ∀ z ∈ zVals, z < P) (hz_nodup : zVals.Nodup)
    (harrs : ∀ b ∈ arrs, b < dictS k)
    (hB_max : ∀ b < dictS k, (arrs.filter (· == b)).length ≤ dictMaxBucket k)
    (hIntervalW : ∀ t₁ t₂, t₁ < t₂ → t₂ ≤ arrs.length → Nat.sqrt k < t₂ - t₁ →
      ∑ t ∈ Finset.Ico t₁ t₂, (arrs.filter (· == arrs.getD t 0)).length ≤ 14 * (t₂ - t₁)) :
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    coins {ω | ∃ t ≤ arrs.length,
      Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) mL P ω pos0 t).1.qSize} ≤
      (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 := by
  intro B
  classical
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk1 : 1 ≤ dictBk k := by have := dictBk_ge hk; omega
  have hp_lo : 2 ^ dictQ k ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hPlo
  set s := dictS k
  set q := dictQ k
  set M := dictMaxBucket k
  set D := 2 ^ (q + 6) * 2 ^ (q + 6)
  have hD_pos : 0 < D := by positivity
  have hM_pos : 0 < M := by unfold M dictMaxBucket; omega
  -- Per-interval event `E (t₁, t₂)`.
  let E : ℕ × ℕ → Set (ℕ → Bool) := fun p =>
    let t₁ := p.1; let t₂ := p.2
    {ω | t₁ < t₂ ∧ t₂ ≤ arrs.length ∧ Nat.sqrt k < t₂ - t₁ ∧
      (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁).1.isIdle ∧
      ∀ t, t₁ < t → t ≤ t₂ →
        (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t).2.1 = true}
  -- Union over `(Finset.range k) ×ˢ (Finset.Icc 1 k)` covers the bad-queue event.
  set Pairs := (Finset.range k) ×ˢ (Finset.Icc 1 k)
  have hsub_union :
      {ω | ∃ t ≤ arrs.length,
        Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t).1.qSize} ⊆
      ⋃ p ∈ Pairs, E p := by
    intro ω ⟨t₂, ht₂, hq⟩
    obtain ⟨t₁, ht₁₂, hidle, hL, hallBusy⟩ :=
      simIdealTrace_exists_last_idle_interval harrs ht₂ hq
    refine Set.mem_iUnion₂.mpr ⟨(t₁, t₂), ?_, ht₁₂, ht₂, hL, hidle, hallBusy⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  -- Bound each `E (t₁, t₂)` by `C_badQueue / k^10`.
  have hper : ∀ p ∈ Pairs, coins (E p) ≤ (C_badQueue : ENNReal) / (k : ENNReal) ^ 10 := by
    rintro ⟨t₁, t₂⟩ _
    by_cases hvalid : t₁ < t₂ ∧ t₂ ≤ arrs.length ∧ Nat.sqrt k < t₂ - t₁
    · obtain ⟨ht₁₂, ht₂, hL⟩ := hvalid
      set L' := t₂ - t₁
      set N := dictCbg * L'
      set W := 14 * L'
      let τ : (ℕ → Bool) → Option (ℕ × IdealWorker) := fun ω =>
        let r := simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁
        if r.1.isIdle then some (r.2.2, r.1) else none
      have hτ_det : PrefixDetermined τ := by
        intro ω₁ ω₂ q' iw₁ h1 heq
        dsimp only [τ] at h1 ⊢
        split_ifs at h1 with hid
        · cases h1
          have htr := simIdealTrace_congr (zVals := zVals) (arrs := arrs) (bw := B)
            (w := w) (bk := dictBk k) (q := q) (M := mL) (P := P) (pos0 := pos0) hbkw t₁
            fun i _ hi2 => (heq i hi2).symm
          rw [← htr]; simp [hid]
      -- For every idle `iw₁` reachable from `τ ω = some (q', iw₁)`, bound the shifted tail.
      have htail : ∀ ω₀ q' iw₁, τ ω₀ = some (q', iw₁) →
          coins {ω' | 4 * W ≤ tapeAdaptiveWork s q P w (dictBk k) mL B zVals arrs t₂ N
            { iw := iw₁.arrive (arrs.getD t₁ 0), tCur := t₁ + 1,
              remInArr := dictCbg - 1, active := true } ω' 0} ≤
          (C_badQueue : ENNReal) / (k : ENNReal) ^ 10 := by
        intro ω₀ q' iw₁ hτ
        dsimp only [τ] at hτ
        split_ifs at hτ with hid
        cases hτ
        set st0 : QueueSimState :=
          { iw := (simIdealTrace zVals arrs B w (dictBk k) q mL P ω₀ pos0 t₁).1.arrive (arrs.getD t₁ 0),
            tCur := t₁ + 1, remInArr := dictCbg - 1, active := true }
        have hinv1 := simIdealTrace_workerInv (zVals := zVals) (bw := B) (w := w) (bk := dictBk k)
          (q := q) (M := mL) (P := P) (ω := ω₀) (pos0 := pos0) harrs t₁
        have hbud_le : qSimBudget s B arrs t₂ st0 ≤ W := by
          dsimp only [qSimBudget]
          split_ifs with hv0
          · have ht_lt : t₁ < arrs.length := by omega
            have hb0_lt : arrs.getD t₁ 0 < s := by
              rw [List.getD_eq_getElem _ 0 ht_lt]; exact harrs _ (List.getElem_mem _)
            have hpw : pendingWeight B s st0.iw = B (arrs.getD t₁ 0) := by
              dsimp only [st0]
              rw [pendingWeight_arrive hb0_lt, pendingWeight_eq_zero_of_isIdle hinv1 hid, zero_add]
            have hph : st0.iw.phase = .idle := hid.1
            have hsum_split : ∑ u ∈ Finset.Ico t₁ t₂, B (arrs.getD u 0) =
                B (arrs.getD t₁ 0) + ∑ u ∈ Finset.Ico (t₁ + 1) t₂, B (arrs.getD u 0) :=
              Finset.sum_eq_sum_Ico_succ_bot ht₁₂ _
            rw [hpw, hph]; dsimp only [st0]; simp only [pendingCommitSub, Nat.sub_zero, ← hsum_split]
            exact hIntervalW t₁ t₂ ht₁₂ ht₂ hL
          · exact Nat.zero_le _
        have hhyps := qSim_tail_hyps hk hp_lo hPhi hz_len hz_lt hz_nodup harrs hB_max ht₂
        have hfin := fin_adaptive_geom_tail_le (D := D) (M := M) (N := N) (W := W)
          hD_pos hM_pos (qSimWt s B arrs t₂) (qSimFail s q P B zVals arrs t₂)
          (qSimNext s q P B zVals arrs t₂) (qSimBudget s B arrs t₂)
          hhyps.1 hhyps.2.1 hhyps.2.2.1 hhyps.2.2.2.1 hhyps.2.2.2.2 st0 hbud_le
        have hexp := exp_badQueue_interval_le hk (le_of_lt hL)
        have hD_rpos : (0 : ℝ) < (D : ℝ) ^ N := by positivity
        have hreal : (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
              4 * W ≤ finAdaptiveWork (qSimWt s B arrs t₂) (qSimNext s q P B zVals arrs t₂) N st0 g).card : ℝ) /
              ((D : ℝ) ^ N) ≤ (C_badQueue : ℝ) / ((k : ℝ) ^ 10) := by
          rw [div_le_iff₀ hD_rpos]
          calc _ ≤ ((D : ℝ) ^ N) * Real.exp (-(W : ℝ) / (M : ℝ)) := hfin
            _ ≤ ((D : ℝ) ^ N) * ((C_badQueue : ℝ) / ((k : ℝ) ^ 10)) :=
                mul_le_mul_of_nonneg_left (by simpa only [W, M, Nat.cast_mul, Nat.cast_ofNat] using hexp)
                  (by positivity)
            _ = (C_badQueue : ℝ) / ((k : ℝ) ^ 10) * ((D : ℝ) ^ N) := mul_comm _ _
        -- Convert `hreal` to `ENNReal` via `ENNReal.ofReal_le_ofReal`.
        have henn : (((Finset.univ : Finset (Fin N → Fin D)).filter fun g =>
              4 * W ≤ finAdaptiveWork (qSimWt s B arrs t₂) (qSimNext s q P B zVals arrs t₂) N st0 g).card : ENNReal) /
              ((D : ENNReal) ^ N) ≤ (C_badQueue : ENNReal) / (k : ENNReal) ^ 10 := by
          have h1 := ENNReal.ofReal_le_ofReal hreal
          have hDN_pos : (0 : ℝ) < (D : ℝ) ^ N := hD_rpos
          have hk10_pos : (0 : ℝ) < (k : ℝ) ^ 10 := by positivity
          rw [ENNReal.ofReal_div_of_pos hDN_pos, ENNReal.ofReal_div_of_pos hk10_pos,
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast,
              ENNReal.ofReal_pow (Nat.cast_nonneg D), ENNReal.ofReal_pow (Nat.cast_nonneg k),
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast] at h1
          exact h1
        exact le_trans (coins_tapeAdaptiveWork_le hbk1 hbkw hmL_lo N st0 0 (4 * W)) henn
      have hsub_E : E (t₁, t₂) ⊆
          {ω | ∃ q' iw₁, τ ω = some (q', iw₁) ∧
            (fun i => ω (q' + i)) ∈
              {ω' | 4 * W ≤ tapeAdaptiveWork s q P w (dictBk k) mL B zVals arrs t₂ N
                { iw := iw₁.arrive (arrs.getD t₁ 0), tCur := t₁ + 1,
                  remInArr := dictCbg - 1, active := true } ω' 0}} := by
        intro ω ⟨_, _, _, hid, hall⟩
        refine ⟨(simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁).2.2,
          (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁).1,
          by simp [τ, hid], ?_⟩
        simp only [Set.mem_ofPred_eq]
        have htw := simIdealTrace_busy_trialWork_ge hk harrs hB_max ht₁₂ ht₂ hL hid hall
        have heq := simIdealTrace_trialWork_eq_tapeAdaptiveWork (s := s) (q := q) (P := P)
          (w := w) (bk := dictBk k) (mL := mL) (zVals := zVals) harrs ht₁₂ ht₂ ω pos0
        dsimp only at heq
        have hsh := tapeAdaptiveWork_shift s q P w (dictBk k) mL B zVals arrs t₂ ω
          (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁).2.2 N
          { iw := (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t₁).1.arrive (arrs.getD t₁ 0),
            tCur := t₁ + 1, remInArr := dictCbg - 1, active := true } 0
        rw [add_zero] at hsh
        rw [← hsh, ← heq]
        exact htw
      exact le_trans (measure_mono hsub_E) (coins_fresh_bits_shift τ hτ_det _ htail)
    · have hemp : E (t₁, t₂) = ∅ := by
        ext ω; simp only [E, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro ⟨h1, h2, h3, _, _⟩; exact hvalid ⟨h1, h2, h3⟩
      rw [hemp, measure_empty]; exact bot_le
  have hPairs_card : Pairs.card = k ^ 2 := by
    simp [Pairs, Finset.card_product, sq]
  calc coins {ω | ∃ t ≤ arrs.length,
          Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) q mL P ω pos0 t).1.qSize}
      ≤ coins (⋃ p ∈ Pairs, E p) := measure_mono hsub_union
    _ ≤ ∑ p ∈ Pairs, coins (E p) := measure_biUnion_finset_le Pairs E
    _ ≤ ∑ _p ∈ Pairs, ((C_badQueue : ENNReal) / (k : ENNReal) ^ 10) := Finset.sum_le_sum hper
    _ = (Pairs.card : ENNReal) * ((C_badQueue : ENNReal) / (k : ENNReal) ^ 10) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((k : ENNReal) ^ 2 * (C_badQueue : ENNReal)) / ((k : ENNReal) ^ 2 * (k : ENNReal) ^ 8) := by
        rw [hPairs_card, mul_div_assoc]; push_cast
        congr 1; rw [← pow_add]
    _ = (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 := by
        have hk2_ne : (k : ENNReal) ^ 2 ≠ 0 := pow_ne_zero 2 (by exact_mod_cast (show k ≠ 0 by omega))
        have hk2_top : (k : ENNReal) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (ENNReal.natCast_ne_top k)
        exact ENNReal.mul_div_mul_left _ _ hk2_ne hk2_top

/-! ### 4. `Bad_hq_Q`, `DictBadEvent`, and combined `C_dictFail / k^7` bound -/

/-- Classical `ite` avoiding computable `Decidable` synthesis on large pure-tape predicates. -/
private noncomputable def cite {α : Type*} (P : Prop) (a b : α) : α :=
  @ite α P (Classical.propDecidable P) a b

private theorem cite_pos {α : Type*} {P : Prop} {a b : α} (h : P) : cite P a b = a :=
  @ite_eq_left_of_eq_true α P (Classical.propDecidable P) a b (eq_true h)

private theorem cite_neg {α : Type*} {P : Prop} {a b : α} (h : ¬ P) : cite P a b = b :=
  @ite_eq_right_of_eq_false α P (Classical.propDecidable P) a b (eq_false h)

private theorem cite_eq_some_iff {α : Type*} {P : Prop} {a b : α} :
    cite P (some a) none = some b ↔ P ∧ a = b := by
  by_cases h : P
  · rw [cite_pos h]; simp [h]
  · rw [cite_neg h]; simp [h]

/-- Whenever `findPrimePure` succeeds (`r.1 ≠ 0`), `q ≤ r.1 ≤ q + 2` and `2 ^ r.1 ≤ r.2.1 < 2 ^ (r.1 + 1)`. -/
theorem findPrimePure_range {ω : ℕ → Bool} {pos w b q cands mrRounds : ℕ}
    (hne : (findPrimePure ω pos w b q cands mrRounds).1 ≠ 0) :
    let r := findPrimePure ω pos w b q cands mrRounds
    q ≤ r.1 ∧ r.1 ≤ q + 2 ∧ 2 ^ r.1 ≤ r.2.1 ∧ r.2.1 < 2 ^ (r.1 + 1) := by
  induction cands generalizing pos with
  | zero => simp [findPrimePure] at hne
  | succ c ih =>
    dsimp only [findPrimePure] at hne ⊢
    set cand := randBitsVal ω pos w b 24 (q + 3) ||| 1
    by_cases hge : 2 ^ q ≤ cand
    · simp only [hge, ↓reduceIte] at hne ⊢
      set lp := if 2 ^ (q + 2) ≤ cand then q + 2 else if 2 ^ (q + 1) ≤ cand then q + 1 else q
      by_cases hok : testPrimeCandPure ω (pos + 24 * w) w b lp (lp / b + 1) cand mrRounds = true
      · simp only [hok, ↓reduceIte]
        have hraw_lt : randBitsVal ω pos w b 24 (q + 3) < 2 ^ (q + 3) :=
          randBitsVal_lt_two_pow ω pos w b 24 (q + 3)
        have h1_lt : 1 < 2 ^ (q + 3) := by
          have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show 1 ≤ q + 3 by omega)
          omega
        have hcand_lt : cand < 2 ^ (q + 3) := Nat.or_lt_two_pow hraw_lt h1_lt
        by_cases h2 : 2 ^ (q + 2) ≤ cand
        · have hlp_eq : lp = q + 2 := by dsimp only [lp]; split_ifs; rfl
          rw [hlp_eq]; exact ⟨by omega, le_rfl, h2, hcand_lt⟩
        · by_cases h1 : 2 ^ (q + 1) ≤ cand
          · have hlp_eq : lp = q + 1 := by dsimp only [lp]; split_ifs; rfl
            rw [hlp_eq]; exact ⟨by omega, by omega, h1, lt_of_not_ge h2⟩
          · have hlp_eq : lp = q := by dsimp only [lp]; split_ifs; rfl
            rw [hlp_eq]; exact ⟨le_rfl, by omega, hge, lt_of_not_ge h1⟩
      · simp only [hok, Bool.false_eq_true, ↓reduceIte] at hne ⊢
        exact ih hne
    · simp only [hge, ↓reduceIte] at hne ⊢
      exact ih hne

attribute [local irreducible] findPrimePure

/-- The 5th bad event (`Bad_hq_Q`): either `h_Q` coefficient sampling fails, or some buffer
snapshot `simQSet` of size `≤ Nat.sqrt k` overflows a bucket of `Q_tab` (load `≥ dictBQ`). -/
def DictBadHqQ (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let K := newInsKeys ops
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1
    let P := fp.2.1
    let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    let zVals := K.map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
    let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    logp ≠ 0 ∧ P.Prime ∧ hR.1 = true ∧
    (hqR.1 = false ∨
      ∃ t ≤ arrs.length,
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω hqR.2.2 t).1
        iw.qSize ≤ Nat.sqrt k ∧
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c)}

/-- Conditional `swapBlocks` bound for `E_post` given fixed `(a1, a2, logp, P, hV)`. -/
private theorem coins_hqQ_post_le {w k bWord logp P : ℕ} {ops : List DictOp}
    (a1 a2 hV : List ℕ)
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w) (hops_len : ops.length ≤ k)
    (hPpr : P.Prime) (hlp_lo : dictQ k ≤ logp)
    (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (logp + 1)) :
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let M := logp / dictBk k + 1
    let zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic a1 a2 x.1 x.2
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hV.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    coins {ω' |
      let hqR := samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
      let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
      hqR.1 = false ∨
      ∃ t ≤ arrs.length,
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' hqR.2.2 t).1
        iw.qSize ≤ Nat.sqrt k ∧
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c} ≤
      ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
  classical
  intro ic M zVals zSeq aH arrs B
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have : Fact P.Prime := ⟨hPpr⟩
  have hlp_le : logp + 1 ≤ M * dictBk k := by
    have hdm := Nat.div_add_mod logp (dictBk k)
    have hmod := Nat.mod_lt logp (show 0 < dictBk k by omega)
    dsimp only [M]; nlinarith
  have hp_q : 2 ^ dictQ k ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hPlo
  have hK_len : (newInsKeys ops).length ≤ k := le_trans (newInsKeys_length_le ops) hops_len
  have harrs_len : arrs.length ≤ k := by simp [arrs, zSeq, zVals]; exact hK_len
  have harrs_lt : ∀ b ∈ arrs, b < dictS k := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
    unfold polyHash
    exact Nat.mod_lt _ (by have := dictS_gt hk1; omega)
  set L_hq := dictDQ * dictCoeffTrials k * M * w
  set N_sec := k * (dictCbg * (4 * M * w))
  let QsOf : (ℕ → Bool) → Finset (Finset (ZMod P)) := fun ω'' =>
    ((Finset.range (arrs.length + 1)).filter fun t =>
      (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω'' 0 t).1.qSize ≤ Nat.sqrt k).image
      fun t => simQSet zSeq arrs t (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω'' 0 t).1
  let A_swapped : Set (ℕ → Bool) := {ω'' |
    let hqR := samplePolyCoeffsPure ω'' N_sec w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
    hqR.1 = false ∨ ∃ Q ∈ QsOf ω'', ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) Q aQ c}
  have hsub_swap : {ω' |
      let hqR := samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
      let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
      hqR.1 = false ∨
      ∃ t ≤ arrs.length,
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' hqR.2.2 t).1
        iw.qSize ≤ Nat.sqrt k ∧
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c} ⊆
      swapBlocks 0 L_hq N_sec ⁻¹' A_swapped := by
    intro ω' hω'
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, A_swapped]
    simp only [Set.mem_ofPred_eq] at hω'
    have hsh_s := samplePolyCoeffsPure_shift_zero (swapBlocks 0 L_hq N_sec ω') N_sec w (dictBk k)
      logp M P (dictCoeffTrials k) dictDQ
    have hcongr_s := samplePolyCoeffsPure_congr
      (ω₁ := fun i => swapBlocks 0 L_hq N_sec ω' (N_sec + i)) (ω₂ := ω')
      (pos := 0) (w := w) (b := dictBk k) (logp := logp) (M := M) (P := P)
      (trials := dictCoeffTrials k) (d := dictDQ) hbkw fun i _ hi2 => by
        have := swapBlocks_second (p1 := 0) (L1 := L_hq) (L2 := N_sec) ω' (i := i) (by
          dsimp only [L_hq]; omega)
        simpa only [zero_add] using this
    have hhq_pos : (samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ).2.2 =
        L_hq := by
      have := samplePolyCoeffsPure_pos ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
      dsimp only [L_hq]; omega
    generalize h1 : samplePolyCoeffsPure (swapBlocks 0 L_hq N_sec ω') N_sec w (dictBk k) logp M P
      (dictCoeffTrials k) dictDQ = r1 at hsh_s ⊢
    generalize h2 : samplePolyCoeffsPure (fun i => swapBlocks 0 L_hq N_sec ω' (N_sec + i)) 0 w
      (dictBk k) logp M P (dictCoeffTrials k) dictDQ = r2 at hsh_s hcongr_s
    generalize h3 : samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ = r3
      at hcongr_s hhq_pos hω'
    have hr1 : r1.1 = r3.1 := hsh_s.1.trans (congrArg Prod.fst hcongr_s)
    have hr2 : r1.2.1 = r3.2.1 := hsh_s.2.1.trans (congrArg (fun x => x.2.1) hcongr_s)
    rw [hr1, hr2]
    rcases hω' with hqf | ⟨t, ht, hqsz, c, hc, hload⟩
    · exact Or.inl hqf
    · right
      have htr_eq : (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P
            (swapBlocks 0 L_hq N_sec ω') 0 t).1 =
          (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' L_hq t).1 := by
        have hsh := simIdealTrace_shift zVals arrs B w (dictBk k) (dictQ k) M P ω' L_hq 0 t
        rw [add_zero] at hsh
        rw [congrArg Prod.fst hsh]
        have hpb := (simIdealTrace_pos_bounds (zVals := zVals) (arrs := arrs) (bw := B) (w := w)
          (bk := dictBk k) (q := dictQ k) (M := M) (P := P)
          (ω := swapBlocks 0 L_hq N_sec ω') (pos0 := 0) t).2
        have hcongr := simIdealTrace_congr (zVals := zVals) (arrs := arrs) (bw := B) (w := w)
          (bk := dictBk k) (q := dictQ k) (M := M) (P := P)
          (ω₁ := swapBlocks 0 L_hq N_sec ω') (ω₂ := fun i => ω' (L_hq + i)) (pos0 := 0) hbkw t
          fun i _ hi2 => by
            have hi_lt : i < N_sec := by
              have hle : t * (dictCbg * (4 * M * w)) ≤ k * (dictCbg * (4 * M * w)) :=
                Nat.mul_le_mul_right _ (le_trans ht harrs_len)
              dsimp only [N_sec]; omega
            have := swapBlocks_first (p1 := 0) (L1 := L_hq) (L2 := N_sec) ω' hi_lt
            simpa only [zero_add] using this
        rw [hcongr]
      rw [hhq_pos] at hqsz hload
      refine ⟨simQSet zSeq arrs t (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P
          (swapBlocks 0 L_hq N_sec ω') 0 t).1, ?_, c, hc, ?_⟩
      · exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), by rw [htr_eq]; exact hqsz⟩, rfl⟩
      · rw [htr_eq]; exact hload
  let τ_sec : (ℕ → Bool) → Option (ℕ × Finset (Finset (ZMod P))) := fun ω'' =>
    some (N_sec, QsOf ω'')
  have hτ_sec_det : PrefixDetermined τ_sec := by
    intro ω₁ ω₂ q' Qs h1 heq
    simp only [τ_sec, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
    obtain ⟨rfl, rfl⟩ := h1
    refine ⟨rfl, ?_⟩
    have htr : ∀ t ≤ arrs.length,
        simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω₁ 0 t =
          simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω₂ 0 t := fun t ht =>
      simIdealTrace_congr hbkw t fun i _ hi2 => by
        have hpb := (simIdealTrace_pos_bounds (zVals := zVals) (arrs := arrs) (bw := B) (w := w)
          (bk := dictBk k) (q := dictQ k) (M := M) (P := P) (ω := ω₁) (pos0 := 0) t).2
        have hle : t * (dictCbg * (4 * M * w)) ≤ N_sec :=
          Nat.mul_le_mul_right _ (le_trans ht harrs_len)
        exact (heq i (by omega)).symm
    dsimp only [QsOf]
    have hfilt : (Finset.range (arrs.length + 1)).filter
          (fun t => (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω₂ 0 t).1.qSize ≤ Nat.sqrt k) =
        (Finset.range (arrs.length + 1)).filter
          (fun t => (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω₁ 0 t).1.qSize ≤ Nat.sqrt k) := by
      refine Finset.filter_congr fun t ht => ?_
      rw [htr t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))]
    rw [hfilt]
    refine Finset.image_congr fun t ht => ?_
    rw [htr t (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp ht).1))]
  have hA_sub : A_swapped ⊆ {ω'' | ∃ q' Qs, τ_sec ω'' = some (q', Qs) ∧
      (fun i => ω'' (q' + i)) ∈
        {ω''' | let hqR := samplePolyCoeffsPure ω''' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
                let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
                hqR.1 = false ∨ ∃ Q ∈ Qs, ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) Q aQ c}} := by
    intro ω'' hω''
    refine ⟨N_sec, QsOf ω'', rfl, ?_⟩
    simp only [Set.mem_ofPred_eq, A_swapped] at hω'' ⊢
    have hsh := samplePolyCoeffsPure_shift_zero ω'' N_sec w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    generalize h1 : samplePolyCoeffsPure ω'' N_sec w (dictBk k) logp M P (dictCoeffTrials k) dictDQ = r1
      at hω'' hsh
    generalize h2 : samplePolyCoeffsPure (fun i => ω'' (N_sec + i)) 0 w (dictBk k) logp M P
      (dictCoeffTrials k) dictDQ = r2 at hsh ⊢
    rwa [hsh.1, hsh.2.1] at hω''
  have hA_le : coins A_swapped ≤ ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
    refine le_trans (measure_mono hA_sub)
      (coins_fresh_bits_shift τ_sec hτ_sec_det _ fun ω₀' q' Qs hτ' => ?_)
    simp only [τ_sec, Option.some.injEq, Prod.mk.injEq] at hτ'
    obtain ⟨_, rfl⟩ := hτ'
    have hQs_card : (QsOf ω₀').card ≤ k + 1 := by
      calc (QsOf ω₀').card ≤ ((Finset.range (arrs.length + 1)).filter _).card := Finset.card_image_le
        _ ≤ (Finset.range (arrs.length + 1)).card := Finset.card_filter_le _ _
        _ = arrs.length + 1 := Finset.card_range _
        _ ≤ k + 1 := by omega
    have hQs_sz : ∀ Q ∈ QsOf ω₀', Q.card ≤ Nat.sqrt k := by
      intro Q hQ
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hQ
      obtain ⟨ht_r, hqsz⟩ := Finset.mem_filter.mp ht
      have ht_le : t ≤ arrs.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht_r)
      exact le_trans (simQSet_card_le ht_le harrs_lt
        (simIdealTrace_workerInv harrs_lt t)) hqsz
    set BadQ := (Finset.univ : Finset (Fin dictDQ → ZMod P)).filter fun a =>
      ∃ Q ∈ QsOf ω₀', ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) Q a c
    have hcard := card_badQ_le hk hp_q (QsOf ω₀') hQs_card hQs_sz
    have hsu := coins_samplePolyCoeffs_subuniform (pos := 0) (w := w) (b := dictBk k)
      (logp := logp) (M := M) (P := P) (trials := dictCoeffTrials k) (d := dictDQ)
      (by omega) hbkw hlp_le hPlo hPhi BadQ
    have hsub_q : {ω''' | let hqR := samplePolyCoeffsPure ω''' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
          let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
          hqR.1 = false ∨ ∃ Q ∈ QsOf ω₀', ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) Q aQ c} ⊆
        {ω''' | let hqR := samplePolyCoeffsPure ω''' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
          hqR.1 = false ∨ (fun i : Fin dictDQ => (hqR.2.1.getD i.1 0 : ZMod P)) ∈ BadQ} := by
      intro ω''' h
      generalize hq : samplePolyCoeffsPure ω''' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ = r at h ⊢
      simp only [Set.mem_ofPred_eq, BadQ, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
      exact h
    have hP_pos : 0 < P := lt_of_lt_of_le (Nat.two_pow_pos _) hPlo
    calc coins _ ≤ coins _ := measure_mono hsub_q
      _ ≤ (dictDQ : ENNReal) * ((1 : ENNReal) / 2) ^ dictCoeffTrials k +
            (BadQ.card : ENNReal) / (P : ENNReal) ^ dictDQ := hsu
      _ ≤ (dictDQ : ENNReal) / (k : ENNReal) ^ 8 + (4 : ENNReal) / (k : ENNReal) ^ 8 :=
          add_le_add (ennreal_coeffSample_fail_le hk1 dictDQ) (by
            have := ennreal_div_le_of_nat_mul (D := P ^ dictDQ) (by positivity) hk1 hcard
            simpa only [Nat.cast_pow, Nat.cast_ofNat] using this)
      _ = ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
          rw [← ENNReal.add_div]; push_cast; rfl
  calc coins _
      ≤ coins (swapBlocks 0 L_hq N_sec ⁻¹' A_swapped) := measure_mono hsub_swap
    _ ≤ (coins.map (swapBlocks 0 L_hq N_sec)) A_swapped :=
        Measure.le_map_apply (measurable_swapBlocks 0 L_hq N_sec).aemeasurable A_swapped
    _ = coins A_swapped := by rw [coins_map_swapBlocks]
    _ ≤ ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := hA_le

/-- **`Bad_hq_Q` bound over `WordRAM.coins`**: using `swapBlocks` after conditioning on
`(da, fp, hR)`, `simIdealTrace` depends only on the secondary-hash tape block (independent of
`h_Q`), so `coins (DictBadHqQ ...) ≤ (dictDQ + 4) / k^8`. -/
theorem coins_dictBadHqQ_le {w k bWord : ℕ} {ops : List DictOp} {pos0 : ℕ}
    (hk : K0 ≤ k) (hbw1 : 1 ≤ bWord) (hbkw : dictBk k ≤ w) (h2bw : 2 * bWord ≤ w)
    (hops_len : ops.length ≤ k) :
    coins (DictBadHqQ w k bWord ops pos0) ≤ ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
  let τ₃ : (ℕ → Bool) →
      Option (ℕ × (List ℕ × List ℕ × ℕ × ℕ × List ℕ)) := fun ω =>
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1
    let P := fp.2.1
    let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    cite (logp ≠ 0 ∧ P.Prime ∧ hR.1 = true)
      (some (hR.2.2, (da.1, da.2.1, logp, P, hR.2.1))) none
  have hτ₃_det : PrefixDetermined τ₃ := by
    intro ω₁ ω₂ q' u h1 heq
    dsimp only [τ₃] at h1 ⊢
    generalize hda₁ : drawA1A2Pure ω₁ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₁
    rw [hda₁] at h1
    have hfp_ge := findPrimePure_pos_ge ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    generalize hfp₁ : findPrimePure ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₁
    rw [hfp₁] at h1 hfp_ge
    have hhr_pos := samplePolyCoeffsPure_pos ω₁ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1)
      fp₁.2.1 (dictCoeffTrials k) dictD
    generalize hhR₁ : samplePolyCoeffsPure ω₁ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1 (dictCoeffTrials k) dictD = hR₁
    rw [hhR₁] at h1 hhr_pos
    rw [cite_eq_some_iff] at h1
    obtain ⟨hcond, hpair⟩ := h1
    obtain ⟨hq', hu⟩ := Prod.mk.inj hpair
    subst hq'; subst hu
    have hda_eq : drawA1A2Pure ω₂ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₁ := by
      rw [← hda₁]
      exact (drawA1A2Pure_congr hbkw (by omega) fun i _ hi2 => (heq i (by rw [hda₁] at hi2; omega)).symm).symm
    rw [hda_eq]
    have hfp_eq : findPrimePure ω₂ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₁ := by
      rw [← hfp₁]
      exact (findPrimePure_congr hbkw fun i hi2 => heq i (by rw [hfp₁] at hi2; omega)).symm
    rw [hfp_eq]
    have hhr_eq : samplePolyCoeffsPure ω₂ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1
        (dictCoeffTrials k) dictD = hR₁ := by
      rw [← hhR₁]
      exact (samplePolyCoeffsPure_congr hbkw fun i _ hi2 => (heq i (by omega)).symm).symm
    rw [hhr_eq]
    exact cite_pos hcond
  let E_post : (List ℕ × List ℕ × ℕ × ℕ × List ℕ) → Set (ℕ → Bool) := fun u =>
    let a1 := u.1; let a2 := u.2.1; let logp := u.2.2.1; let P := u.2.2.2.1; let hV := u.2.2.2.2
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let M := logp / dictBk k + 1
    let zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic a1 a2 x.1 x.2
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hV.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    {ω' |
      let hqR := samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
      let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
      hqR.1 = false ∨
      ∃ t ≤ arrs.length,
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' hqR.2.2 t).1
        iw.qSize ≤ Nat.sqrt k ∧
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c}
  have hsub : DictBadHqQ w k bWord ops pos0 ⊆
      {ω | ∃ q' u, τ₃ ω = some (q', u) ∧ (fun i => ω (q' + i)) ∈ E_post u} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, DictBadHqQ, τ₃, E_post] at hω ⊢
    generalize hda : drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da
    rw [hda] at hω
    generalize hfp : findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp
    rw [hfp] at hω
    generalize hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD = hR
    rw [hhR] at hω
    obtain ⟨hfp0, hPpr, hhok, hbad⟩ := hω
    refine ⟨hR.2.2, (da.1, da.2.1, fp.1, fp.2.1, hR.2.1),
      cite_pos ⟨hfp0, hPpr, hhok⟩, ?_⟩
    have hsh_hq := samplePolyCoeffsPure_shift_zero ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1)
      fp.2.1 (dictCoeffTrials k) dictDQ
    generalize hhqR : samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1)
      fp.2.1 (dictCoeffTrials k) dictDQ = hqR at hbad hsh_hq
    generalize hhqR0 : samplePolyCoeffsPure (fun i => ω (hR.2.2 + i)) 0 w (dictBk k) fp.1
      (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictDQ = hqR0 at hsh_hq ⊢
    rcases hbad with hqf | ⟨t, ht, hqsz, c, hc, hload⟩
    · left; rwa [hsh_hq.1] at hqf
    · right
      have hsh_tr := simIdealTrace_shift
        ((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0)
            da.1 da.2.1 x.1 x.2)
        (((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0)
            da.1 da.2.1 x.1 x.2).map (fun z : ℕ => (z : ZMod fp.2.1)) |>.map
          (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1))))
        (fun b => ((((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0)
            da.1 da.2.1 x.1 x.2).map (fun z : ℕ => (z : ZMod fp.2.1)) |>.map
          (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)))).filter
          (· == b)).length)
        w (dictBk k) (dictQ k) (fp.1 / dictBk k + 1) fp.2.1 ω hR.2.2 hqR0.2.2 t
      refine ⟨t, ht, ?_, c, hc, ?_⟩
      · rw [hsh_hq.2.2] at hqsz
        rwa [congrArg Prod.fst hsh_tr] at hqsz
      · rw [hsh_hq.2.2, hsh_hq.2.1] at hload
        rwa [congrArg Prod.fst hsh_tr] at hload
  refine le_trans (measure_mono hsub) (coins_fresh_bits_shift τ₃ hτ₃_det (fun _ => E_post) fun ω₀ q' u hτ => ?_)
  dsimp only [τ₃] at hτ
  rw [cite_eq_some_iff] at hτ
  obtain ⟨⟨hfp0, hPpr, _⟩, hpair⟩ := hτ
  obtain ⟨_, hu⟩ := Prod.mk.inj hpair
  subst hu
  obtain ⟨hlp_lo, _, hPlo, hPhi⟩ := findPrimePure_range hfp0
  exact coins_hqQ_post_le _ _ _ hk hbkw hops_len hPpr hlp_lo hPlo hPhi

/-- **Combined bad event `DictBadEvent`** on a random tape `ω` starting at `pos0` for
`dictCreateBig` + `dictRunOps` on `ops`: union of `Bad_z`, `Bad_prime`, `Bad_h`, `Bad_queue`,
and `Bad_hq_Q`. Whenever `ω ∉ DictBadEvent`, all five good events hold simultaneously. -/
def DictBadEvent (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let K := newInsKeys ops
    let zVals := K.map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1
    let P := fp.2.1
    let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
    let aQ : Fin dictDQ → ZMod P := fun i => (hqR.2.1.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    -- 1. `Bad_z`
    (∃ x ∈ K, ∃ y ∈ K, x ≠ y ∧
      evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2 =
      evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 y.1 y.2) ∨
    -- 2. `Bad_prime`
    (logp = 0 ∨ ¬ P.Prime) ∨
    -- 3. `Bad_h`
    (hR.1 = false ∨
      10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) zSeq.toFinset aH c) ^ 2 ∨
      (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) zSeq.toFinset aH c) ∨
      (∃ J ∈ zSeqBlocks k zSeq,
        7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x))) ∨
    -- 4. `Bad_queue`
    (∃ t ≤ arrs.length,
      Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω hqR.2.2 t).1.qSize) ∨
    -- 5. `Bad_hq_Q`
    (hqR.1 = false ∨
      ∃ t ≤ arrs.length,
        let iw := (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω hqR.2.2 t).1
        ∃ c < dictS k, dictBQ ≤ bucketLoad (dictS k) (simQSet zSeq arrs t iw) aQ c)}

private def dictBadE1 (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    ∃ x ∈ newInsKeys ops, ∃ y ∈ newInsKeys ops, x ≠ y ∧
      evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2 =
      evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 y.1 y.2}

private def dictBadE2 (w k bWord : ℕ) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    fp.1 = 0 ∨ ¬ fp.2.1.Prime}

private def dictBadE3 (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1; let P := fp.2.1; let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
    ω ∉ dictBadE1 w k bWord ops pos0 ∧ logp ≠ 0 ∧ P.Prime ∧
    (hR.1 = false ∨
      10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) zSeq.toFinset aH c) ^ 2 ∨
      (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) zSeq.toFinset aH c) ∨
      (∃ J ∈ zSeqBlocks k zSeq,
        7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x)))}

private def dictBadE4 (w k bWord : ℕ) (ops : List DictOp) (pos0 : ℕ) : Set (ℕ → Bool) :=
  {ω |
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1; let P := fp.2.1; let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    ω ∉ dictBadE1 w k bWord ops pos0 ∧ logp ≠ 0 ∧ P.Prime ∧ hR.1 = true ∧
    (∀ c < dictS k, bucketLoad (dictS k) zSeq.toFinset aH c < dictMaxBucket k) ∧
    (∀ J ∈ zSeqBlocks k zSeq,
      ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x) < 7 * dictBlockLen k) ∧
    (∃ t ≤ arrs.length,
      Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω hqR.2.2 t).1.qSize)}

private theorem dictBad_hz_props {k bWord P : ℕ} {ops : List DictOp} {a1 a2 : List ℕ}
    (hk : K0 ≤ k)
    (hPq : 2 ^ dictQ k ≤ P)
    (hno : ¬ ∃ x ∈ newInsKeys ops, ∃ y ∈ newInsKeys ops, x ≠ y ∧
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2 =
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 y.1 y.2) :
    let zVals := (newInsKeys ops).map fun x =>
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2
    (∀ z ∈ zVals, z < P) ∧ zVals.Nodup ∧ (zVals.map (fun z : ℕ => (z : ZMod P))).Nodup := by
  intro zVals
  have hq3 : dictQ k + 3 < 24 * dictBk k := dictQ_add_three_lt hk
  have hz_lt : ∀ z ∈ zVals, z < P := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hz
    have hlt2q : evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0)
        a1 a2 x.1 x.2 < 2 ^ dictQ k :=
      evalKeyZVal_lt (fun h0 => by split_ifs at h0; omega) (fun _ => by omega)
    exact lt_of_lt_of_le hlt2q hPq
  have hz_nd : zVals.Nodup := by
    refine List.Nodup.map_on ?_ (newInsKeys_nodup ops)
    intro x hx y hy heq
    by_contra hne
    exact hno ⟨x, hx, y, hy, hne, heq⟩
  have hzseq_nd : (zVals.map (fun z : ℕ => (z : ZMod P))).Nodup := by
    have : NeZero P := ⟨by have := Nat.two_pow_pos (dictQ k); omega⟩
    refine List.Nodup.map_on ?_ hz_nd
    intro u hu v hv heq
    have hval := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hz_lt u hu), ZMod.val_natCast_of_lt (hz_lt v hv)] at hval
    exact hval
  exact ⟨hz_lt, hz_nd, hzseq_nd⟩

private theorem coins_dictBadE3_le {w k bWord : ℕ} {ops : List DictOp} {pos0 : ℕ}
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w) (h2bw : 2 * bWord ≤ w)
    (hops_len : ops.length ≤ k) :
    coins (dictBadE3 w k bWord ops pos0) ≤
      ((dictD + C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  let τ₂ : (ℕ → Bool) → Option (ℕ × (List ℕ × List ℕ × ℕ × ℕ)) := fun ω =>
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    cite (ω ∉ dictBadE1 w k bWord ops pos0 ∧ fp.1 ≠ 0 ∧ fp.2.1.Prime)
      (some (fp.2.2, (da.1, da.2.1, fp.1, fp.2.1))) none
  have hτ₂_det : PrefixDetermined τ₂ := by
    intro ω₁ ω₂ q' u h1 heq
    dsimp only [τ₂] at h1 ⊢
    rw [cite_eq_some_iff] at h1
    obtain ⟨hcond, hpair⟩ := h1
    obtain ⟨hq', hu⟩ := Prod.mk.inj hpair
    subst hq'; subst hu
    set da₁ := drawA1A2Pure ω₁ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    set fp₁ := findPrimePure ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    have hfp_ge : da₁.2.2 ≤ fp₁.2.2 :=
      findPrimePure_pos_ge ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    have hda_eq : drawA1A2Pure ω₂ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₁ :=
      (drawA1A2Pure_congr hbkw (by omega) fun i _ hi2 =>
        (heq i (lt_of_lt_of_le hi2 hfp_ge)).symm).symm
    have hE1_iff : ω₂ ∉ dictBadE1 w k bWord ops pos0 ↔ ω₁ ∉ dictBadE1 w k bWord ops pos0 := by
      simp only [dictBadE1, Set.mem_ofPred_eq, hda_eq]; rfl
    have hfp_eq : findPrimePure ω₂ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₁ :=
      (findPrimePure_congr hbkw fun i hi2 => heq i hi2).symm
    rw [hda_eq, hfp_eq, hE1_iff]
    exact cite_pos hcond
  let E3_post : (List ℕ × List ℕ × ℕ × ℕ) → Set (ℕ → Bool) := fun u =>
    let a1 := u.1; let a2 := u.2.1; let logp := u.2.2.1; let P := u.2.2.2
    let M := logp / dictBk k + 1
    let zSeq : List (ZMod P) := ((newInsKeys ops).map fun x =>
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2).map
      (fun z : ℕ => (z : ZMod P))
    {ω' | let hR := samplePolyCoeffsPure ω' 0 w (dictBk k) logp M P (dictCoeffTrials k) dictD
          let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
          hR.1 = false ∨
          10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) zSeq.toFinset aH c) ^ 2 ∨
          (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) zSeq.toFinset aH c) ∨
          (∃ J ∈ zSeqBlocks k zSeq,
            7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x))}
  have hsub3 : dictBadE3 w k bWord ops pos0 ⊆
      {ω | ∃ q' u, τ₂ ω = some (q', u) ∧ (fun i => ω (q' + i)) ∈ E3_post u} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dictBadE3, τ₂, E3_post] at hω ⊢
    set da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    set fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    obtain ⟨h1, hfp0, hPpr, hbad⟩ := hω
    refine ⟨fp.2.2, (da.1, da.2.1, fp.1, fp.2.1),
      cite_pos ⟨h1, hfp0, hPpr⟩, ?_⟩
    have hsh := samplePolyCoeffsPure_shift_zero ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1)
      fp.2.1 (dictCoeffTrials k) dictD
    generalize hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1)
      fp.2.1 (dictCoeffTrials k) dictD = hR at hbad hsh
    generalize hhR0 : samplePolyCoeffsPure (fun i => ω (fp.2.2 + i)) 0 w (dictBk k) fp.1
      (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD = hR0 at hsh ⊢
    rwa [hsh.1, hsh.2.1] at hbad
  refine le_trans (measure_mono hsub3)
    (coins_fresh_bits_shift τ₂ hτ₂_det (fun _ => E3_post) fun ω₀ q' u hτ => ?_)
  dsimp only [τ₂] at hτ
  rw [cite_eq_some_iff] at hτ
  obtain ⟨⟨h1, hfp0, hPpr⟩, hpair⟩ := hτ
  obtain ⟨_, hu⟩ := Prod.mk.inj hpair
  subst hu
  dsimp only [dictBadE1, Set.mem_ofPred_eq] at h1
  have hrg := findPrimePure_range hfp0
  generalize hda₀ : drawA1A2Pure ω₀ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₀
    at h1 hfp0 hPpr hrg ⊢
  generalize hfp₀ : findPrimePure ω₀ da₀.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₀
    at hfp0 hPpr hrg ⊢
  obtain ⟨hlp_lo, _, hPlo, hPhi⟩ := hrg
  have : Fact fp₀.2.1.Prime := ⟨hPpr⟩
  have hlp_le : fp₀.1 + 1 ≤ (fp₀.1 / dictBk k + 1) * dictBk k := by
    have hdm := Nat.div_add_mod fp₀.1 (dictBk k)
    have hmod := Nat.mod_lt fp₀.1 (show 0 < dictBk k by omega)
    nlinarith
  have hp_q : 2 ^ dictQ k ≤ fp₀.2.1 := le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hPlo
  have ⟨_, _, hzseq_nd⟩ := dictBad_hz_props hk hp_q h1
  have hzseq_len : (((newInsKeys ops).map fun x =>
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da₀.1 da₀.2.1 x.1 x.2).map
      (fun z : ℕ => (z : ZMod fp₀.2.1))).length ≤ k := by
    simp only [List.length_map]
    exact le_trans (newInsKeys_length_le ops) hops_len
  refine le_trans (measure_mono fun ω' h => ?_)
    (coins_h_bad_le (pos := 0) (M := fp₀.1 / dictBk k + 1) hk hbkw hlp_lo hlp_le hPlo hPhi _ hzseq_nd hzseq_len)
  simp only [E3_post, Set.mem_ofPred_eq] at h ⊢
  generalize hr : samplePolyCoeffsPure ω' 0 w (dictBk k) fp₀.1 (fp₀.1 / dictBk k + 1)
    fp₀.2.1 (dictCoeffTrials k) dictD = r at h ⊢
  exact h

/-- Conditional queue tail bound for `E4_post` given fixed `(a1, a2, logp, P, hV)`. -/
private theorem coins_dictBadE4_post_le {w k bWord logp P : ℕ} {ops : List DictOp}
    (a1 a2 hV : List ℕ)
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w) (hops_len : ops.length ≤ k)
    (hPpr : P.Prime) (hlp_lo : dictQ k ≤ logp) (hlp_hi : logp ≤ dictQ k + 2)
    (hPlo : 2 ^ logp ≤ P) (hPhi : P < 2 ^ (logp + 1))
    (hno : ¬ ∃ x ∈ newInsKeys ops, ∃ y ∈ newInsKeys ops, x ≠ y ∧
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2 =
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 y.1 y.2)
    (hmax : ∀ c < dictS k,
      bucketLoad (dictS k)
        (((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2).map
          (fun z : ℕ => (z : ZMod P))).toFinset
        (fun i : Fin dictD => (hV.getD i.1 0 : ZMod P)) c < dictMaxBucket k)
    (hblk : ∀ J ∈ zSeqBlocks k
        (((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2).map
          (fun z : ℕ => (z : ZMod P))),
      ∑ x ∈ J, bucketLoad (dictS k)
        (((newInsKeys ops).map fun x =>
          evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2).map
          (fun z : ℕ => (z : ZMod P))).toFinset
        (fun i : Fin dictD => (hV.getD i.1 0 : ZMod P))
        (polyHash (dictS k) (fun i : Fin dictD => (hV.getD i.1 0 : ZMod P)) x) < 7 * dictBlockLen k) :
    let M := logp / dictBk k + 1
    let zVals := (newInsKeys ops).map fun x =>
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hV.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    coins {ω' | ∃ t ≤ arrs.length,
      Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' 0 t).1.qSize} ≤
      (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 := by
  intro M zVals zSeq aH arrs B
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  have hq130 : 130 ≤ dictQ k := dictQ_ge hk
  have : Fact P.Prime := ⟨hPpr⟩
  have hPhi3 : P < 2 ^ (dictQ k + 3) :=
    lt_of_lt_of_le hPhi (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hmL_lo : dictQ k + 6 ≤ 2 * M * dictBk k := by
    have hdm := Nat.div_add_mod logp (dictBk k)
    have hmod := Nat.mod_lt logp (show 0 < dictBk k by omega)
    dsimp only [M]; nlinarith
  have hp_q : 2 ^ dictQ k ≤ P := le_trans (Nat.pow_le_pow_right (by norm_num) hlp_lo) hPlo
  have ⟨hz_lt, hz_nd, hzseq_nd⟩ := dictBad_hz_props hk hp_q hno
  have harrs_len : arrs.length ≤ k := by
    simp only [arrs, zSeq, zVals, List.length_map]
    exact le_trans (newInsKeys_length_le ops) hops_len
  have harrs_lt : ∀ b ∈ arrs, b < dictS k := by
    intro b hb
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hb
    unfold polyHash; exact Nat.mod_lt _ (by have := dictS_gt hk1; omega)
  have hB_eq : ∀ b, (arrs.filter (· == b)).length = bucketLoad (dictS k) zSeq.toFinset aH b := fun b => by
    unfold arrs bucketLoad
    have h1' : (zSeq.map (polyHash (dictS k) aH)).filter (· == b) =
        (zSeq.filter (fun z => polyHash (dictS k) aH z == b)).map (polyHash (dictS k) aH) := by
      rw [List.filter_map]; rfl
    rw [h1', List.length_map, ← List.toFinset_card_of_nodup (hzseq_nd.filter _)]
    congr 1; ext z; simp only [List.mem_toFinset, List.mem_filter, Finset.mem_filter, beq_iff_eq]; rfl
  have hB_max : ∀ b < dictS k, (arrs.filter (· == b)).length ≤ dictMaxBucket k := fun b hb => by
    rw [hB_eq b]; exact le_of_lt (hmax b hb)
  have hIntervalW := interval_weight_le_of_not_badBlocks hk zSeq hzseq_nd aH hblk
  exact coins_simIdealTrace_badQueue_le hk hbkw hlp_lo hPlo hPhi3 hmL_lo zVals arrs
    (by simp [arrs, zSeq]) harrs_len hz_lt hz_nd harrs_lt hB_max hIntervalW

private theorem coins_dictBadE4_le {w k bWord : ℕ} {ops : List DictOp} {pos0 : ℕ}
    (hk : K0 ≤ k) (hbkw : dictBk k ≤ w) (h2bw : 2 * bWord ≤ w)
    (hops_len : ops.length ≤ k) :
    coins (dictBadE4 w k bWord ops pos0) ≤ (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 := by
  have hbk6 : 6 ≤ dictBk k := dictBk_ge hk
  let τ₄ : (ℕ → Bool) → Option (ℕ × (List ℕ × List ℕ × ℕ × ℕ × List ℕ)) := fun ω =>
    let da := drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)
    let ic := if 3 * bWord < dictQ k then 1 else 0
    let zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    let fp := findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    let logp := fp.1; let P := fp.2.1; let M := logp / dictBk k + 1
    let hR := samplePolyCoeffsPure ω fp.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictD
    let hqR := samplePolyCoeffsPure ω hR.2.2 w (dictBk k) logp M P (dictCoeffTrials k) dictDQ
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hR.2.1.getD i.1 0 : ZMod P)
    cite (ω ∉ dictBadE1 w k bWord ops pos0 ∧ logp ≠ 0 ∧ P.Prime ∧ hR.1 = true ∧
        (∀ c < dictS k, bucketLoad (dictS k) zSeq.toFinset aH c < dictMaxBucket k) ∧
        (∀ J ∈ zSeqBlocks k zSeq,
          ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x) < 7 * dictBlockLen k))
      (some (hqR.2.2, (da.1, da.2.1, logp, P, hR.2.1))) none
  have hτ₄_det : PrefixDetermined τ₄ := by
    intro ω₁ ω₂ q' u h1 heq
    dsimp only [τ₄] at h1 ⊢
    generalize hda₁ : drawA1A2Pure ω₁ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₁ at h1
    have hfp_ge := findPrimePure_pos_ge ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
    generalize hfp₁ : findPrimePure ω₁ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₁ at h1 hfp_ge
    have hhr_pos := samplePolyCoeffsPure_pos ω₁ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1)
      fp₁.2.1 (dictCoeffTrials k) dictD
    generalize hhR₁ : samplePolyCoeffsPure ω₁ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1 (dictCoeffTrials k) dictD = hR₁ at h1 hhr_pos
    have hhq_pos := samplePolyCoeffsPure_pos ω₁ hR₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1)
      fp₁.2.1 (dictCoeffTrials k) dictDQ
    generalize hhqR₁ : samplePolyCoeffsPure ω₁ hR₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1 (dictCoeffTrials k) dictDQ = hqR₁ at h1 hhq_pos
    rw [cite_eq_some_iff] at h1
    obtain ⟨hcond, hpair⟩ := h1
    obtain ⟨hq', hu⟩ := Prod.mk.inj hpair
    subst hq'; subst hu
    have hda_eq : drawA1A2Pure ω₂ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₁ := by
      rw [← hda₁]
      exact (drawA1A2Pure_congr hbkw (by omega) fun i _ hi2 => (heq i (by rw [hda₁] at hi2; omega)).symm).symm
    have hE1_iff : ω₂ ∉ dictBadE1 w k bWord ops pos0 ↔ ω₁ ∉ dictBadE1 w k bWord ops pos0 := by
      simp only [dictBadE1, Set.mem_ofPred_eq, hda_eq, hda₁]
    rw [hda_eq]
    have hfp_eq : findPrimePure ω₂ da₁.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₁ := by
      rw [← hfp₁]
      exact (findPrimePure_congr hbkw fun i hi2 => heq i (by rw [hfp₁] at hi2; omega)).symm
    rw [hfp_eq]
    have hhr_eq : samplePolyCoeffsPure ω₂ fp₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1
        (dictCoeffTrials k) dictD = hR₁ := by
      rw [← hhR₁]
      exact (samplePolyCoeffsPure_congr hbkw fun i _ hi2 => (heq i (by omega)).symm).symm
    rw [hhr_eq]
    have hhq_eq : samplePolyCoeffsPure ω₂ hR₁.2.2 w (dictBk k) fp₁.1 (fp₁.1 / dictBk k + 1) fp₁.2.1
        (dictCoeffTrials k) dictDQ = hqR₁ := by
      rw [← hhqR₁]
      exact (samplePolyCoeffsPure_congr hbkw fun i _ hi2 => (heq i (by omega)).symm).symm
    rw [hhq_eq, hE1_iff]
    exact cite_pos hcond
  let E4_post : (List ℕ × List ℕ × ℕ × ℕ × List ℕ) → Set (ℕ → Bool) := fun u =>
    let a1 := u.1; let a2 := u.2.1; let logp := u.2.2.1; let P := u.2.2.2.1; let hV := u.2.2.2.2
    let M := logp / dictBk k + 1
    let zVals := (newInsKeys ops).map fun x =>
      evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) a1 a2 x.1 x.2
    let zSeq : List (ZMod P) := zVals.map (fun z : ℕ => (z : ZMod P))
    let aH : Fin dictD → ZMod P := fun i => (hV.getD i.1 0 : ZMod P)
    let arrs := zSeq.map (polyHash (dictS k) aH)
    let B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    {ω' | ∃ t ≤ arrs.length,
      Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) M P ω' 0 t).1.qSize}
  have hsub4 : dictBadE4 w k bWord ops pos0 ⊆
      {ω | ∃ q' u, τ₄ ω = some (q', u) ∧ (fun i => ω (q' + i)) ∈ E4_post u} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, dictBadE4, τ₄, E4_post] at hω ⊢
    generalize hda : drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da
      at hω ⊢
    generalize hfp : findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp
      at hω ⊢
    generalize hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD = hR
      at hω ⊢
    generalize hhqR : samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictDQ = hqR
      at hω ⊢
    obtain ⟨h1, hfp0, hPpr, hhok, hmax, hblk, ⟨t, ht, hqsz⟩⟩ := hω
    refine ⟨hqR.2.2, (da.1, da.2.1, fp.1, fp.2.1, hR.2.1),
      cite_pos ⟨h1, hfp0, hPpr, hhok, hmax, hblk⟩, ?_⟩
    refine ⟨t, ht, ?_⟩
    have hsh := simIdealTrace_shift
      ((newInsKeys ops).map fun x =>
        evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2)
      (((newInsKeys ops).map fun x =>
        evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
        (fun z : ℕ => (z : ZMod fp.2.1)) |>.map
        (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1))))
      (fun b => ((((newInsKeys ops).map fun x =>
        evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2).map
        (fun z : ℕ => (z : ZMod fp.2.1)) |>.map
        (polyHash (dictS k) (fun i : Fin dictD => (hR.2.1.getD i.1 0 : ZMod fp.2.1)))).filter
        (· == b)).length)
      w (dictBk k) (dictQ k) (fp.1 / dictBk k + 1) fp.2.1 ω hqR.2.2 0 t
    rw [add_zero] at hsh
    rwa [congrArg Prod.fst hsh] at hqsz
  refine le_trans (measure_mono hsub4)
    (coins_fresh_bits_shift τ₄ hτ₄_det (fun _ => E4_post) fun ω₀ q' u hτ => ?_)
  dsimp only [τ₄] at hτ
  rw [cite_eq_some_iff] at hτ
  obtain ⟨⟨h1, hfp0, hPpr, _, hmax, hblk⟩, hpair⟩ := hτ
  obtain ⟨_, hu⟩ := Prod.mk.inj hpair
  subst hu
  dsimp only [dictBadE1, Set.mem_ofPred_eq] at h1
  have hrg := findPrimePure_range hfp0
  generalize hda₀ : drawA1A2Pure ω₀ pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da₀
    at h1 hfp0 hPpr hmax hblk hrg ⊢
  generalize hfp₀ : findPrimePure ω₀ da₀.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp₀
    at hfp0 hPpr hmax hblk hrg ⊢
  generalize hhR₀ : samplePolyCoeffsPure ω₀ fp₀.2.2 w (dictBk k) fp₀.1 (fp₀.1 / dictBk k + 1) fp₀.2.1
    (dictCoeffTrials k) dictD = hR₀ at hmax hblk ⊢
  clear hda₀ hfp₀ hhR₀
  obtain ⟨hlp_lo, hlp_hi, hPlo, hPhi⟩ := hrg
  exact coins_dictBadE4_post_le da₀.1 da₀.2.1 hR₀.2.1 hk hbkw hops_len hPpr
    hlp_lo hlp_hi hPlo hPhi h1 hmax hblk

/-- **Main tape-level failure probability bound**: for `k ≥ K0` and valid `ops` (`ops.length ≤ k`),
`coins (DictBadEvent w k bWord ops pos0) ≤ C_dictFail / k^7`. -/
theorem coins_dictBadEvent_le {w k bWord : ℕ} {ops : List DictOp} {pos0 : ℕ}
    (hk : K0 ≤ k) (hbw1 : 1 ≤ bWord) (hbkw : dictBk k ≤ w)
    (h2bw : 2 * bWord ≤ w) (hw3bw : w ≤ 3 * bWord) (hbkbw : dictBk k ≤ bWord)
    (hvalid : DictOpsValid w ops) (hops_len : ops.length ≤ k) :
    coins (DictBadEvent w k bWord ops pos0) ≤ (C_dictFail : ENNReal) / (k : ENNReal) ^ 7 := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  let E1 := dictBadE1 w k bWord ops pos0
  let E2 := dictBadE2 w k bWord pos0
  let E3 := dictBadE3 w k bWord ops pos0
  let E4 := dictBadE4 w k bWord ops pos0
  let E5 := DictBadHqQ w k bWord ops pos0
  have hcov : DictBadEvent w k bWord ops pos0 ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5 := by
    intro ω hω
    simp only [Set.mem_union, DictBadEvent, E1, E2, E3, E4, E5,
      dictBadE1, dictBadE2, dictBadE3, dictBadE4, DictBadHqQ, Set.mem_ofPred_eq] at hω ⊢
    generalize hda : drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0) = da
    rw [hda] at hω
    generalize hfp : findPrimePure ω da.2.2 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k) = fp
    rw [hfp] at hω
    generalize hhR : samplePolyCoeffsPure ω fp.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictD = hR
    rw [hhR] at hω
    generalize hhqR : samplePolyCoeffsPure ω hR.2.2 w (dictBk k) fp.1 (fp.1 / dictBk k + 1) fp.2.1 (dictCoeffTrials k) dictDQ = hqR
    rw [hhqR] at hω
    by_cases h1 : ∃ x ∈ newInsKeys ops, ∃ y ∈ newInsKeys ops, x ≠ y ∧
        evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 x.1 x.2 =
        evalKeyZVal bWord (dictBk k) (dictQ k) (if 3 * bWord < dictQ k then 1 else 0) da.1 da.2.1 y.1 y.2
    · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
    by_cases h2 : fp.1 = 0 ∨ ¬ fp.2.1.Prime
    · exact Or.inl (Or.inl (Or.inl (Or.inr h2)))
    have h2' : fp.1 ≠ 0 ∧ fp.2.1.Prime :=
      ⟨fun h => h2 (Or.inl h), Classical.byContradiction fun h => h2 (Or.inr h)⟩
    set ic := if 3 * bWord < dictQ k then 1 else 0
    set zVals := (newInsKeys ops).map fun x => evalKeyZVal bWord (dictBk k) (dictQ k) ic da.1 da.2.1 x.1 x.2
    set zSeq : List (ZMod fp.2.1) := zVals.map (fun z : ℕ => (z : ZMod fp.2.1))
    set aH : Fin dictD → ZMod fp.2.1 := fun i => (hR.2.1.getD i.1 0 : ZMod fp.2.1)
    set arrs := zSeq.map (polyHash (dictS k) aH)
    set B : ℕ → ℕ := fun b => (arrs.filter (· == b)).length
    by_cases h3 : hR.1 = false ∨
        10 * k < ∑ c ∈ Finset.range (dictS k), (bucketLoad (dictS k) zSeq.toFinset aH c) ^ 2 ∨
        (∃ c < dictS k, dictMaxBucket k ≤ bucketLoad (dictS k) zSeq.toFinset aH c) ∨
        (∃ J ∈ zSeqBlocks k zSeq,
          7 * dictBlockLen k ≤ ∑ x ∈ J, bucketLoad (dictS k) zSeq.toFinset aH (polyHash (dictS k) aH x))
    · exact Or.inl (Or.inl (Or.inr ⟨h1, h2'.1, h2'.2, h3⟩))
    push Not at h3
    obtain ⟨hh_nf, _, hmax, hblk⟩ := h3
    have hhok : hR.1 = true := by
      cases hh : hR.1
      · exact absurd hh hh_nf
      · rfl
    by_cases h4 : ∃ t ≤ arrs.length,
        Nat.sqrt k < (simIdealTrace zVals arrs B w (dictBk k) (dictQ k) (fp.1 / dictBk k + 1) fp.2.1 ω hqR.2.2 t).1.qSize
    · exact Or.inl (Or.inr ⟨h1, h2'.1, h2'.2, hhok, hmax, hblk, h4⟩)
    push Not at h4
    rcases hω with h | h | h | h | h
    · exact absurd h h1
    · exact absurd h h2
    · rcases h with hh | hs | hm | hb
      · exact absurd hh hh_nf
      · exact absurd hs (by omega)
      · obtain ⟨c, hc, hle⟩ := hm; exact absurd hle (not_le_of_gt (hmax c hc))
      · obtain ⟨J, hJ, hle⟩ := hb; exact absurd hle (not_le_of_gt (hblk J hJ))
    · obtain ⟨t, ht, hgt⟩ := h; exact absurd hgt (not_lt_of_ge (h4 t ht))
    · right
      refine ⟨h2'.1, h2'.2, hhok, ?_⟩
      rcases h with hqf | ⟨t, ht, c, hc, hload⟩
      · exact Or.inl hqf
      · exact Or.inr ⟨t, ht, h4 t ht, c, hc, hload⟩
  have hE1 : coins E1 ≤ (1 : ENNReal) / (k : ENNReal) ^ 8 := by
    have hK_card : (newInsKeys ops).toFinset.card ≤ k :=
      le_trans (List.toFinset_card_le _) (le_trans (newInsKeys_length_le ops) hops_len)
    have hK_lt : ∀ p ∈ (newInsKeys ops).toFinset, p.1 < 2 ^ w ∧ p.2 < 2 ^ w := fun p hp =>
      newInsKeys_lt hvalid p (List.mem_toFinset.mp hp)
    have h1 := coins_drawA1A2_badZ_le (pos := pos0) hk hbw1 h2bw hw3bw hbkbw hK_card hK_lt
    refine le_trans (measure_mono ?_) h1
    intro ω hω
    simp only [E1, dictBadE1, Set.mem_ofPred_eq, List.mem_toFinset] at hω ⊢
    exact hω
  have hE2 : coins E2 ≤ (401 : ENNReal) / (k : ENNReal) ^ 8 := by
    let τ₁ : (ℕ → Bool) → Option (ℕ × Unit) := fun ω =>
      some ((drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k)
        (List.replicate 48 0) (List.replicate 48 0)).2.2, ())
    have hτ₁_det : PrefixDetermined τ₁ := by
      intro ω₁ ω₂ q' u h1 _
      simp only [τ₁, Option.some.injEq, Prod.mk.injEq] at h1 ⊢
      obtain ⟨hq', _⟩ := h1
      subst hq'; cases u
      refine ⟨?_, trivial⟩
      unfold drawA1A2Pure; split_ifs <;> rfl
    have hsub2 : E2 ⊆ {ω | ∃ q' u, τ₁ ω = some (q', u) ∧
        (fun i => ω (q' + i)) ∈ {ω' |
          let fp := findPrimePure ω' 0 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)
          fp.1 = 0 ∨ ¬ fp.2.1.Prime}} := by
      intro ω hω
      refine ⟨(drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k)
        (List.replicate 48 0) (List.replicate 48 0)).2.2, (), rfl, ?_⟩
      simp only [E2, dictBadE2, Set.mem_ofPred_eq] at hω ⊢
      have hsh := (findPrimePure_shift ω
        (drawA1A2Pure ω pos0 w bWord (dictBk k) (dictQ k) (List.replicate 48 0) (List.replicate 48 0)).2.2
        0 w (dictBk k) (dictQ k) (dictPrimeCands k) (dictMRRounds k)).1
      rw [add_zero] at hsh
      rw [congrArg Prod.fst hsh, congrArg (fun x => x.2.1) hsh]
      exact hω
    exact le_trans (measure_mono hsub2)
      (coins_fresh_bits_shift τ₁ hτ₁_det _ fun _ _ _ _ => coins_findPrime_bad_le hk hbkw)
  have hE3 : coins E3 ≤ ((dictD + C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 :=
    coins_dictBadE3_le hk hbkw h2bw hops_len
  have hE4 : coins E4 ≤ (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 :=
    coins_dictBadE4_le hk hbkw h2bw hops_len
  have hE5 : coins E5 ≤ ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 :=
    coins_dictBadHqQ_le hk hbw1 hbkw h2bw hops_len
  -- Combine all 5 bounds and weaken `k^8` to `k^7`.
  have hsum8 : coins (DictBadEvent w k bWord ops pos0) ≤
      (C_dictFail : ENNReal) / (k : ENNReal) ^ 8 := by
    calc coins (DictBadEvent w k bWord ops pos0)
        ≤ coins (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5) := measure_mono hcov
      _ ≤ coins E1 + coins E2 + coins E3 + coins E4 + coins E5 := by
          have u1 := measure_union_le (μ := coins) (E1 ∪ E2 ∪ E3 ∪ E4) E5
          have u2 := measure_union_le (μ := coins) (E1 ∪ E2 ∪ E3) E4
          have u3 := measure_union_le (μ := coins) (E1 ∪ E2) E3
          have u4 := measure_union_le (μ := coins) E1 E2
          calc coins (E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5)
              ≤ coins (E1 ∪ E2 ∪ E3 ∪ E4) + coins E5 := u1
            _ ≤ (coins (E1 ∪ E2 ∪ E3) + coins E4) + coins E5 := by gcongr
            _ ≤ ((coins (E1 ∪ E2) + coins E3) + coins E4) + coins E5 := by gcongr
            _ ≤ (((coins E1 + coins E2) + coins E3) + coins E4) + coins E5 := by gcongr
      _ ≤ (1 : ENNReal) / (k : ENNReal) ^ 8 +
          (401 : ENNReal) / (k : ENNReal) ^ 8 +
          ((dictD + C_badSpace + 2 + C_badBlocks : ℕ) : ENNReal) / (k : ENNReal) ^ 8 +
          (C_badQueue : ENNReal) / (k : ENNReal) ^ 8 +
          ((dictDQ + 4 : ℕ) : ENNReal) / (k : ENNReal) ^ 8 := by gcongr
      _ = (C_dictFail : ENNReal) / (k : ENNReal) ^ 8 := by
          repeat rw [← ENNReal.add_div]
          congr 1
          unfold C_dictFail dictD dictDQ
          push_cast; ring
  have hk7_le_k8 : (k : ENNReal) ^ 7 ≤ (k : ENNReal) ^ 8 := by
    have hnat : k ^ 7 ≤ k ^ 8 := Nat.pow_le_pow_right hk1 (by norm_num)
    exact_mod_cast hnat
  exact le_trans hsum8 (ENNReal.div_le_div_left hk7_le_k8 _)

end Vizing.Dict
