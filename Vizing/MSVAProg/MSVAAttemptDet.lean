module

public import WordRAM.Syntax
public import WordRAM.Sep.Tactic
public import WordRAM.Std.Bits
public import Vizing.DS.IdxSetBasic
public import Vizing.Prob.Uniform
public import Vizing.MSVA.Pow2Param
public import Vizing.MSVAProg.MSVALoopProg

/-!
# MSVA Attempt Helpers and Deterministic Body (`MSVAAttemptDet`)

Implements the helper procedures and deterministic body used by one randomized MSVA attempt
(`Vizing/MSVAProg/MSVAProg.lean`):

1. `msvaPow2ParamProg`: computes `msvaPow2Param Δ = 2 ^ Nat.clog 2 (msvaParam Δ)` in `O(log Δ + 1)` steps.
2. `msvaIterCutoffProg`: computes `msvaIterCutoff m lam = 4 * (Nat.size ((2 * m) / lam) + 2)` in
   `O(log (2m / lam) + 1)` steps.
3. `pickSample2Prog`: 2-round capped rejection selector given `(lam, maskU, r1, r2)` in `O(1)` steps.
4. `fillRandShiftProg`: fills `buf[0 .. count - 1]` with `((rand() &&& mask) + offset)` in
   `O(count + 1)` steps, with both a deterministic worst-case `Meets` spec (`fillRandShiftProg_meets`)
   and an exact coin-tape operational theorem (`runs_fillRandShiftProg`).
5. `msvaAttemptDetProg`: given pre-drawn `(r1, r2, xBit)` and `randBuf[0 .. maxIters - 1]`,
   selects `(e, x)` from `uncolU`, runs `msvaRunCutoffProg`, deletes `e` from `uncolU` on success,
   and returns `1` iff the sample succeeded and `msvaRun` finished (`.done`).
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing Vizing.MSVA

/-! ### 1. `msvaPow2ParamProg` -/

/-- Compute `msvaPow2Param Δ = 2 ^ Nat.clog 2 (max 3 (35840 * Δ ^ 15))`. -/
wram_def msvaPow2ParamProg (nextPow2MaskP : ℕ) (delta) {
  d2 := delta * delta
  d4 := d2 * d2
  d8 := d4 * d4
  d12 := d8 * d4
  d14 := d12 * d2
  d15 := d14 * delta
  p := 35840 * d15
  if p < 3 {
    p := 3
  }
  mask := nextPow2MaskP(p)
  ell := mask + 1
  return ell
}

def msvaPow2ParamSpec (w : ℕ) : Spec ℕ where
  pre := fun Δ args =>
    ⌜args = [Δ] ∧ 2 * msvaParam Δ < 2 ^ w ∧ 35840 < 2 ^ w⌝
  post := fun Δ args r =>
    ⌜args = [Δ] ∧ r = msvaPow2Param Δ⌝

private theorem msvaPow2ParamProg_omeets {w : ℕ} {p : Program} {f nextPow2MaskP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaPow2ParamProg nextPow2MaskP))
    (hmask : OMeets (Oracle.priv isPriv) w p nextPow2MaskP
      (((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120).toOSpec Unit) := by
  sep_enter Δ with hfit h35840
  have hΔ_pow : ∀ k, 1 ≤ k → k ≤ 15 → Δ ^ k ≤ 35840 * Δ ^ 15 := fun k hk1 hk => by
    rcases Nat.eq_zero_or_pos Δ with rfl | hpos
    · rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _
    · calc Δ ^ k ≤ Δ ^ 15 := Nat.pow_le_pow_right hpos hk
        _ ≤ 35840 * Δ ^ 15 := Nat.le_mul_of_pos_left _ (by omega)
  have hp_le : 35840 * Δ ^ 15 ≤ msvaParam Δ := le_max_right _ _
  have h3_le : 3 ≤ msvaParam Δ := le_max_left _ _
  have hpow2_lt : msvaPow2Param Δ < 2 ^ w :=
    lt_of_lt_of_le (msvaPow2Param_lt_two_mul Δ) (by omega)
  have hd2 : Δ * Δ = Δ ^ 2 := by ring
  have hd4 : (Δ * Δ) * (Δ * Δ) = Δ ^ 4 := by ring
  have hd8 : ((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ)) = Δ ^ 8 := by ring
  have hd12 : (((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ)) = Δ ^ 12 := by ring
  have hd14 : ((((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ))) * (Δ * Δ) = Δ ^ 14 := by ring
  have hd15 : (((((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ))) * (Δ * Δ)) * Δ = Δ ^ 15 := by ring
  have h1lt : 1 < 2 ^ w := by omega
  have hlt2 : Δ * Δ < 2 ^ w := by rw [hd2]; have := hΔ_pow 2 (by omega) (by omega); omega
  have hlt4 : (Δ * Δ) * (Δ * Δ) < 2 ^ w := by rw [hd4]; have := hΔ_pow 4 (by omega) (by omega); omega
  have hlt8 : ((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ)) < 2 ^ w := by
    rw [hd8]; have := hΔ_pow 8 (by omega) (by omega); omega
  have hlt12 : (((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ)) < 2 ^ w := by
    rw [hd12]; have := hΔ_pow 12 (by omega) (by omega); omega
  have hlt14 : ((((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ))) * (Δ * Δ) < 2 ^ w := by
    rw [hd14]; have := hΔ_pow 14 (by omega) (by omega); omega
  have hlt15 : (((((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ))) * (Δ * Δ)) * Δ < 2 ^ w := by
    rw [hd15]; have := hΔ_pow 15 (by omega) (by omega); omega
  have hltp : 35840 * (((((Δ * Δ) * (Δ * Δ)) * ((Δ * Δ) * (Δ * Δ))) * ((Δ * Δ) * (Δ * Δ))) * (Δ * Δ) * Δ) < 2 ^ w := by
    rw [hd15]; omega
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hp1_eq : p_1 = 35840 * Δ ^ 15 := by rw [hp_1, hd14_1, hd12_1, hd4_1]; ring
  sep_step
  · -- `35840 * Δ ^ 15 < 3`, so `msvaParam Δ = 3`
    have hpar : msvaParam Δ = 3 := by
      unfold msvaParam; rw [hp1_eq] at hcond; exact max_eq_left (by omega)
    have hlog_eq : msvaPow2Log Δ = Nat.clog 2 3 := by simp [msvaPow2Log, hpar]
    have hpow_eq : msvaPow2Param Δ = 2 ^ Nat.clog 2 3 := by simp [msvaPow2Param, hlog_eq]
    have hpos : 1 ≤ 2 ^ Nat.clog 2 3 := Nat.one_le_two_pow
    sep_step
    sep_step from 3
    sep_run
  · -- `3 ≤ 35840 * Δ ^ 15`, so `msvaParam Δ = 35840 * Δ ^ 15`
    have hpar : msvaParam Δ = 35840 * Δ ^ 15 := by
      unfold msvaParam; rw [hp1_eq] at hcond; exact max_eq_right (by omega)
    have hlog_eq : msvaPow2Log Δ = Nat.clog 2 (35840 * Δ ^ 15) := by simp [msvaPow2Log, hpar]
    have hpow_eq : msvaPow2Param Δ = 2 ^ Nat.clog 2 (35840 * Δ ^ 15) := by
      simp [msvaPow2Param, hlog_eq]
    have hpos : 1 ≤ 2 ^ Nat.clog 2 (35840 * Δ ^ 15) := Nat.one_le_two_pow
    sep_step
    sep_step from (35840 * Δ ^ 15)
    sep_run

theorem msvaPow2ParamProg_meetsPriv {w : ℕ} {p : Program} {f nextPow2MaskP : ℕ}
    (hp : p.procs[f]? = some (msvaPow2ParamProg nextPow2MaskP))
    (hmask : MeetsPriv w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16)) :
    MeetsPriv w p f ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120) :=
  fun isPriv => msvaPow2ParamProg_omeets isPriv hp (hmask isPriv)

theorem msvaPow2ParamProg_meets {w : ℕ} {p : Program} {f nextPow2MaskP : ℕ}
    (hp : p.procs[f]? = some (msvaPow2ParamProg nextPow2MaskP))
    (hmask : Meets w p nextPow2MaskP ((nextPow2MaskSpec w).withCost fun k _ => 13 * Nat.clog 2 k + 16)) :
    Meets w p f ((msvaPow2ParamSpec w).withCost fun Δ _ => 13 * msvaPow2Log Δ + 120) :=
  meets_iff_omeets_none.mpr <|
    msvaPow2ParamProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hmask)

/-! ### 2. `msvaIterCutoffProg` -/

/-- Compute `msvaIterCutoff m lam = 4 * (Nat.size ((2 * m) / lam) + 2)`. -/
wram_def msvaIterCutoffProg (bitLenP : ℕ) (m, lam) {
  m2 := m + m
  q := m2 / lam
  b := bitLenP(q)
  t := b + 2
  t2 := t + t
  t4 := t2 + t2
  return t4
}

def msvaIterCutoffSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun a args =>
    ⌜args = [a.1, a.2] ∧ 1 ≤ a.2 ∧ 2 * a.1 < 2 ^ w ∧
      msvaIterCutoff a.1 a.2 < 2 ^ w ∧ 2 < 2 ^ w⌝
  post := fun a args r =>
    ⌜args = [a.1, a.2] ∧ r = msvaIterCutoff a.1 a.2⌝

private theorem msvaIterCutoffProg_omeets {w : ℕ} {p : Program} {f bitLenP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaIterCutoffProg bitLenP))
    (hbl : OMeets (Oracle.priv isPriv) w p bitLenP
      (((bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaIterCutoffSpec w).withCost fun a _ =>
        12 * Nat.size ((2 * a.1) / a.2) + 60).toOSpec Unit) := by
  sep_enter ⟨m, lam⟩ with hlam1 hm2 hcut hw
  have hm2_eq : m + m = 2 * m := by omega
  have hcut_def : msvaIterCutoff m lam = 4 * (Nat.size ((2 * m) / lam) + 2) := rfl
  sep_step; sep_step
  sep_step from ((2 * m) / lam)
  sep_run

theorem msvaIterCutoffProg_meetsPriv {w : ℕ} {p : Program} {f bitLenP : ℕ}
    (hp : p.procs[f]? = some (msvaIterCutoffProg bitLenP))
    (hbl : MeetsPriv w p bitLenP ((bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10)) :
    MeetsPriv w p f ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60) :=
  fun isPriv => msvaIterCutoffProg_omeets isPriv hp (hbl isPriv)

theorem msvaIterCutoffProg_meets {w : ℕ} {p : Program} {f bitLenP : ℕ}
    (hp : p.procs[f]? = some (msvaIterCutoffProg bitLenP))
    (hbl : Meets w p bitLenP ((bitLengthSpec w).withCost fun x _ => 12 * Nat.size x + 10)) :
    Meets w p f ((msvaIterCutoffSpec w).withCost fun a _ =>
      12 * Nat.size ((2 * a.1) / a.2) + 60) :=
  meets_iff_omeets_none.mpr <|
    msvaIterCutoffProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hbl)

/-! ### 3. `pickSample2Prog` (2-round capped rejection selector) -/

/-- Pure 2-round capped rejection index: returns `r1 &&& maskU` if `< lam`, else `r2 &&& maskU`
if `< lam`, else `lam` (indicating rejection failure). -/
def pickSample2 (lam maskU r1 r2 : ℕ) : ℕ :=
  if r1 &&& maskU < lam then r1 &&& maskU
  else if r2 &&& maskU < lam then r2 &&& maskU
  else lam

wram_def pickSample2Prog (lam, maskU, r1, r2) {
  i1 := r1 &&& maskU
  if i1 < lam {
    return i1
  } else {
    i2 := r2 &&& maskU
    if i2 < lam {
      return i2
    } else {
      return lam
    }
  }
}

def pickSample2Spec (w : ℕ) : Spec (ℕ × ℕ × ℕ × ℕ) where
  pre := fun a args =>
    ⌜args = [a.1, a.2.1, a.2.2.1, a.2.2.2] ∧
      a.2.2.1 &&& a.2.1 < 2 ^ w ∧ a.2.2.2 &&& a.2.1 < 2 ^ w ∧ 1 < 2 ^ w⌝
  post := fun a args r =>
    ⌜args = [a.1, a.2.1, a.2.2.1, a.2.2.2] ∧
      r = pickSample2 a.1 a.2.1 a.2.2.1 a.2.2.2⌝

theorem pickSample2Prog_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pickSample2Prog) :
    MeetsPriv w p f ((pickSample2Spec w).withCost fun _ _ => 35) := by
  intro isPriv
  sep_enter ⟨lam, maskU, r1, r2⟩ with h1 h2 hw
  sep_step; sep_step
  · sep_run
    unfold pickSample2; split_ifs; omega
  · sep_step; sep_step
    · sep_run
      unfold pickSample2; split_ifs <;> omega
    · sep_run
      unfold pickSample2; split_ifs <;> omega

theorem pickSample2Prog_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some pickSample2Prog) :
    Meets w p f ((pickSample2Spec w).withCost fun _ _ => 35) :=
  (pickSample2Prog_meetsPriv hp).meets

private lemma list_set_append_replicate_zero (ls : List ℕ) (i k v : ℕ) (hi : ls.length = i) :
    (ls ++ List.replicate (k + 1) 0).set i v = (ls ++ [v]) ++ List.replicate k 0 := by
  subst hi
  induction ls with
  | nil => simp [List.replicate_succ]
  | cons a t ih => simp [ih]

/-! ### 4. `fillRandShiftProg` (fill `buf[0..count)` with `(rand() &&& mask) + offset`) -/

/-- Fill `buf[0 .. count - 1]` with `((rand() &&& mask) + offset)` using `count` random words. -/
wram_def fillRandShiftProg (buf, count, mask, offset) {
  i := 0
  while i < count {
    r := rand()
    v := r &&& mask
    v := v + offset
    mem[buf + i] := v
    i := i + 1
  }
  return 0
}

structure FillRandShiftArg where
  count : ℕ
  b : ℕ
  offset : ℕ

def fillRandShiftSpec (w : ℕ) : Spec FillRandShiftArg where
  pre := fun a args =>
    ⨆ (bufP : ℕ),
      ⌜args = [bufP, a.count, 2 ^ a.b - 1, a.offset] ∧
        a.b ≤ w ∧ a.offset + 2 ^ a.b ≤ 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list bufP (List.replicate a.count 0)
  post := fun a args r =>
    ⨆ (bufP : ℕ) (ls : List ℕ),
      ⌜args = [bufP, a.count, 2 ^ a.b - 1, a.offset] ∧ r = 0 ∧
        ls.length = a.count ∧ ∀ v ∈ ls, a.offset ≤ v ∧ v < a.offset + 2 ^ a.b⌝ *
      Assn.list bufP ls

private def FillRandInv (count b offset : ℕ) (i : ℕ) (ls : List ℕ) : Prop :=
  i ≤ count ∧ ls.length = i ∧ ∀ v ∈ ls, offset ≤ v ∧ v < offset + 2 ^ b

theorem fillRandShiftProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillRandShiftProg) :
    MeetsPriv w p f ((fillRandShiftSpec w).withCost fun a _ => 40 * a.count + 35) := by
  intro isPriv
  sep_enter ⟨count, b, offset⟩ with hbw hoff hw
  have hmask_lt : 2 ^ b - 1 < 2 ^ w := by
    have : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hbw
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  sep_run
  sep_while (fun (s : ℕ × List ℕ × ℕ × ℕ) =>
      let i := s.1
      let ls := s.2.1
      ⟨[bufP, count, 2 ^ b - 1, offset, i, s.2.2.1, s.2.2.2],
        (),
        FillRandInv count b offset i ls,
        40 * (count - i) + 15,
        [Assn.list bufP (ls ++ List.replicate (count - i) 0)]⟩)
    (fun s => count - s.1)
    from (0, [], 0, 0) with ⟨i, ls, rV, vV⟩
  · -- Loop body: `i < count`
    obtain ⟨hi_le, hls_len, hls_mem⟩ := hinv
    have hi_lt : i < count := by omega
    have hrep_len : (ls ++ List.replicate (count - i) 0).length = count := by
      simp [hls_len]; omega
    refine OSE.rand_seq (by simp) rfl rfl fun u hu => ?_
    have hum : u &&& (2 ^ b - 1) < 2 ^ b := by
      rw [nat_and_two_pow_sub_one]; exact Nat.mod_lt u (Nat.two_pow_pos b)
    have hval_lt : (u &&& (2 ^ b - 1)) + offset < 2 ^ w := by omega
    have hset_eq : (ls ++ List.replicate (count - i) 0).set i ((u &&& (2 ^ b - 1)) + offset) =
        (ls ++ [(u &&& (2 ^ b - 1)) + offset]) ++ List.replicate (count - (i + 1)) 0 := by
      have hsub : count - i = (count - (i + 1)) + 1 := by omega
      rw [hsub]
      exact list_set_append_replicate_zero ls i (count - (i + 1)) _ hls_len
    sep_step; sep_step; sep_step
    sep_apply (congrArg (Assn.list bufP) hset_eq)
    sep_run
    refine ⟨by omega, by simp [hls_len], fun v hv => ?_⟩
    rcases List.mem_append.mp hv with hv | hv
    · exact hls_mem v hv
    · rw [List.mem_singleton.mp hv]; omega
  · -- Loop exit: `i = count`
    obtain ⟨hi_le, hls_len, hls_mem⟩ := hinv
    have hi_eq : i = count := by omega
    have hls_eq : ls ++ List.replicate (count - i) 0 = ls := by
      rw [hi_eq, Nat.sub_self, List.replicate_zero, List.append_nil]
    sep_apply (congrArg (Assn.list bufP) hls_eq)
    sep_run

theorem fillRandShiftProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fillRandShiftProg) :
    Meets w p f ((fillRandShiftSpec w).withCost fun a _ => 40 * a.count + 35) :=
  (fillRandShiftProg_meetsPriv hp).meets

/-- The exact list written by `fillRandShiftProg` starting at coin-tape position `p0`. -/
def randShiftList (ω : ℕ → Bool) (p0 w b offset count : ℕ) : List ℕ :=
  List.ofFn fun i : Fin count => readWord ω (p0 + i.val * w) b + offset

theorem length_randShiftList (ω : ℕ → Bool) (p0 w b offset count : ℕ) :
    (randShiftList ω p0 w b offset count).length = count := by
  simp [randShiftList]

theorem randShiftList_mem (ω : ℕ → Bool) (p0 w b offset count : ℕ) :
    ∀ v ∈ randShiftList ω p0 w b offset count, offset ≤ v ∧ v < offset + 2 ^ b := by
  intro v hv
  simp only [randShiftList, List.mem_ofFn] at hv
  obtain ⟨i, rfl⟩ := hv
  have hlt := readWord_lt ω (p0 + i.val * w) b
  omega

/-- Exact operational semantics of `fillRandShiftProg` under `Oracle.priv isPriv` on a fixed coin
tape `ω`: writes `randShiftList ω st.pos w b offset count` into `bufP`, advances `st.pos` by
`count * w`, respects `isPriv`, and costs at most `40 * count + 35` steps. -/
theorem runsO_fillRandShiftProg {w : ℕ} {p : Program} {ω : ℕ → Bool}
    (isPriv : ℕ → Bool)
    {bufP count b offset : ℕ} {st : State} {h hf : Heap}
    (hbw : b ≤ w) (hoff : offset + 2 ^ b ≤ 2 ^ w) (hw : 1 < 2 ^ w)
    (hregs : st.regs = argRegs [bufP, count, 2 ^ b - 1, offset])
    (hpre : Assn.list bufP (List.replicate count 0) h 0)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOkO isPriv w)
    (hwst : WordsOk w st) :
    ∃ st' h' cost,
      RunsO (Oracle.priv isPriv) w p ω fillRandShiftProg st () (.returned 0) st' () cost ∧
      st'.pos = st.pos + count * w ∧
      Assn.list bufP (randShiftList ω st.pos w b offset count) h' 0 ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO isPriv w ∧
      WordsOk w st' ∧ cost ≤ 40 * count + 35 := by
  have hbuf_end : bufP + count ≤ 2 ^ w := by
    by_cases hc0 : count = 0
    · subst hc0; have := hwst.1 0; simp [hregs, argRegs] at this; omega
    · have hmid := Assn.list_eq_mid (a := bufP) (i := count - 1) (l := List.replicate count 0)
        (by simp; omega)
      rw [hmid] at hpre
      obtain ⟨h1, h2, c1, c2, hd12, rfl, _, hpt, _⟩ := hpre
      obtain ⟨rfl, _⟩ := Assn.pointsTo_apply.mp hpt
      have haddr : bufP + (count - 1) < 2 ^ w :=
        ((Heap.addrOkO_union.mp hok).1 (bufP + (count - 1)) 0 (by simp [Heap.single])).1
      omega
  have hcount_lt : count < 2 ^ w := by
    have := hwst.1 1; simp [hregs, argRegs] at this; exact this
  have hmask_lt : 2 ^ b - 1 < 2 ^ w := by
    have : 2 ^ b ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hbw
    have : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    omega
  -- Unfold `fillRandShiftProg` into `i := 0; while i < count { body }; return 0`.
  let loopBody : Stmt :=
    .seq (.rand 5)
      (.seq (.assign 6 (.bin .and (.reg 5) (.reg 2)))
        (.seq (.assign 6 (.bin .add (.reg 6) (.reg 3)))
          (.seq (.store (.bin .add (.reg 0) (.reg 4)) (.reg 6))
            (.assign 4 (.bin .add (.reg 4) (.const 1))))))
  let loopCond : Expr := .bin .lt (.reg 4) (.reg 1)
  have hprog_eq : fillRandShiftProg =
      .seq (.assign 4 (.const 0)) (.seq (.loop loopCond loopBody) (.ret (.const 0))) := rfl
  -- Prove the loop inductively on `rem = count - i`.
  have hloop : ∀ (rem i : ℕ) (stI : State) (hI : Heap),
      i + rem = count →
      stI.regs 0 = bufP → stI.regs 1 = count → stI.regs 2 = 2 ^ b - 1 →
      stI.regs 3 = offset → stI.regs 4 = i →
      Assn.list bufP (randShiftList ω st.pos w b offset i ++ List.replicate rem 0) hI 0 →
      hI.Disjoint hf → (hI.union hf).In stI.mem → hI.AddrOkO isPriv w → WordsOk w stI →
      stI.pos = st.pos + i * w →
      ∃ stF hF costL,
        RunsO (Oracle.priv isPriv) w p ω (.loop loopCond loopBody) stI () .normal stF () costL ∧
        stF.pos = st.pos + count * w ∧
        Assn.list bufP (randShiftList ω st.pos w b offset count) hF 0 ∧
        hF.Disjoint hf ∧ (hF.union hf).In stF.mem ∧ hF.AddrOkO isPriv w ∧
        WordsOk w stF ∧ costL ≤ 40 * rem + 4 := by
    intro rem
    induction rem with
    | zero =>
      intro i stI hI hirem hr0 hr1 hr2 hr3 hr4 hpreI hdI hinI hokI hwI hposI
      have hi_eq : i = count := by omega
      subst hi_eq
      have heval : loopCond.evalOut w isPriv stI = some 0 := by
        simp [loopCond, Expr.evalOut, BinOp.eval, hr4, hr1]
      refine ⟨stI, hI, 4, runsO_loop_iff.mpr (Or.inl ⟨heval, rfl, rfl, rfl, rfl⟩), hposI, ?_,
        hdI, hinI, hokI, hwI, by omega⟩
      simpa using hpreI
    | succ rem ih =>
      intro i stI hI hirem hr0 hr1 hr2 hr3 hr4 hpreI hdI hinI hokI hwI hposI
      have hi_lt : i < count := by omega
      have heval : loopCond.evalOut w isPriv stI = some 1 := by
        simp [loopCond, Expr.evalOut, BinOp.eval, hr4, hr1, hi_lt, hw]
      -- Step 1: `r := rand()`
      let u := readWord ω stI.pos w
      let st1 : State := { stI with regs := Function.update stI.regs 5 u, pos := stI.pos + w }
      have hrun1 : RunsO (Oracle.priv isPriv) w p ω (.rand 5) stI () .normal st1 () 1 :=
        runsO_rand_iff.mpr ⟨rfl, rfl, rfl, rfl⟩
      -- Step 2: `v := r &&& mask`
      let v0 := readWord ω stI.pos b
      have hv0_eq : u &&& (2 ^ b - 1) = v0 := readWord_and_mask ω stI.pos hbw
      have hv0_lt : v0 < 2 ^ b := readWord_lt ω stI.pos b
      have hv0_w : v0 < 2 ^ w := lt_of_lt_of_le hv0_lt (Nat.pow_le_pow_right (by omega) hbw)
      let st2 : State := { st1 with regs := Function.update st1.regs 6 v0 }
      have hrun2 : RunsO (Oracle.priv isPriv) w p ω (.assign 6 (.bin .and (.reg 5) (.reg 2)))
          st1 () .normal st2 () 4 := by
        refine runsO_assign_iff.mpr ⟨v0, ?_, rfl, rfl, rfl, rfl⟩
        simp [st1, Expr.evalOut, BinOp.eval, hr2, hv0_eq, hv0_w]
      -- Step 3: `v := v + offset`
      let v1 := v0 + offset
      have hv1_w : v1 < 2 ^ w := by omega
      let st3 : State := { st2 with regs := Function.update st2.regs 6 v1 }
      have hrun3 : RunsO (Oracle.priv isPriv) w p ω (.assign 6 (.bin .add (.reg 6) (.reg 3)))
          st2 () .normal st3 () 4 := by
        refine runsO_assign_iff.mpr ⟨v1, ?_, rfl, rfl, rfl, rfl⟩
        simp [st2, st1, Expr.evalOut, BinOp.eval, hr3, v1, hv1_w]
      -- Update heap `hI` at `bufP + i` first so we also obtain `isPriv (bufP + i) = false`!
      let L := randShiftList ω st.pos w b offset i ++ List.replicate (rem + 1) 0
      have hiL : i < L.length := by simp [L, length_randShiftList]
      have hmid := Assn.list_eq_mid (a := bufP) (l := L) hiL
      rw [hmid] at hpreI
      obtain ⟨h1, h2, c1, c2, hd12, rfl, hcsum, hpt1, hrest2⟩ := hpreI
      obtain ⟨rfl, hc1⟩ := Assn.pointsTo_apply.mp hpt1
      have hc2 : c2 = 0 := by omega
      subst hc2
      have haddr_ok : bufP + i < 2 ^ w ∧ isPriv (bufP + i) = false :=
        (Heap.addrOkO_union.mp hokI).1 (bufP + i) L[i] (by simp [Heap.single])
      have haddr_w : bufP + i < 2 ^ w := haddr_ok.1
      have haddr_np : isPriv (bufP + i) = false := haddr_ok.2
      -- Step 4: `mem[buf + i] := v`
      let st4 : State := { st3 with mem := Function.update st3.mem (bufP + i) v1 }
      have hrun4 : RunsO (Oracle.priv isPriv) w p ω (.store (.bin .add (.reg 0) (.reg 4)) (.reg 6))
          st3 () .normal st4 () 5 := by
        refine runsO_store_iff.mpr ⟨bufP + i, v1, ?_, ?_, haddr_np, rfl, rfl, rfl, rfl⟩
        · simp [st3, st2, st1, Expr.evalOut, BinOp.eval, hr0, hr4, haddr_w]
        · simp [st3, Expr.evalOut]
      -- Step 5: `i := i + 1`
      have hi1_w : i + 1 < 2 ^ w := by omega
      let st5 : State := { st4 with regs := Function.update st4.regs 4 (i + 1) }
      have hrun5 : RunsO (Oracle.priv isPriv) w p ω (.assign 4 (.bin .add (.reg 4) (.const 1)))
          st4 () .normal st5 () 4 := by
        refine runsO_assign_iff.mpr ⟨i + 1, ?_, rfl, rfl, rfl, rfl⟩
        simp [st4, st3, st2, st1, Expr.evalOut, BinOp.eval, hr4, hw, hi1_w]
      have hrun_body : RunsO (Oracle.priv isPriv) w p ω loopBody stI () .normal st5 () 22 := by
        refine runsO_seq_iff.mpr (Or.inr ⟨st1, (), 1, 20, hrun1, ?_, rfl⟩)
        refine runsO_seq_iff.mpr (Or.inr ⟨st2, (), 4, 15, hrun2, ?_, rfl⟩)
        refine runsO_seq_iff.mpr (Or.inr ⟨st3, (), 4, 10, hrun3, ?_, rfl⟩)
        refine runsO_seq_iff.mpr (Or.inr ⟨st4, (), 5, 4, hrun4, hrun5, rfl⟩)
      let hI' : Heap := (Heap.single (bufP + i) v1).union h2
      have hdisj_pt : (Heap.single (bufP + i) v1).Disjoint h2 := by
        intro a
        rcases hd12 a with h | h
        · left
          by_cases ha : a = bufP + i
          · simp [Heap.single, ha] at h
          · simp [Heap.single, ha]
        · exact Or.inr h
      have hlist_next : L.set i v1 =
          randShiftList ω st.pos w b offset (i + 1) ++ List.replicate rem 0 := by
        dsimp only [L]
        have hlen_rs : (randShiftList ω st.pos w b offset i).length = i := length_randShiftList ..
        rw [list_set_append_replicate_zero _ i rem v1 hlen_rs]
        congr 1
        refine List.ext_getElem (by simp [length_randShiftList]) fun j hj₁ hj₂ => ?_
        by_cases hji : j < i
        · rw [List.getElem_append_left (by simp [length_randShiftList]; omega)]
          simp only [randShiftList, List.getElem_ofFn]
        · have hj_eq : j = i := by simp [length_randShiftList] at hj₁; omega
          subst hj_eq
          rw [List.getElem_append_right (by simp [length_randShiftList])]
          simp only [List.getElem_singleton,
            randShiftList, List.getElem_ofFn, v1, v0, hposI]
      have hpreI' : Assn.list bufP (randShiftList ω st.pos w b offset (i + 1) ++ List.replicate rem 0) hI' 0 := by
        rw [← hlist_next, Assn.list_set_eq_mid hiL v1]
        exact ⟨Heap.single (bufP + i) v1, h2, 0, 0, hdisj_pt, rfl, rfl,
          Assn.pointsTo_apply.mpr ⟨rfl, rfl⟩, hrest2⟩
      have hd1f : (Heap.single (bufP + i) L[i]).Disjoint hf := (Heap.disjoint_union_left.mp hdI).1
      have hd2f : h2.Disjoint hf := (Heap.disjoint_union_left.mp hdI).2
      have hd1f' : (Heap.single (bufP + i) v1).Disjoint hf := by
        intro a
        rcases hd1f a with h | h
        · left
          by_cases ha : a = bufP + i
          · simp [Heap.single, ha] at h
          · simp [Heap.single, ha]
        · exact Or.inr h
      have hdI' : hI'.Disjoint hf := Heap.disjoint_union_left.mpr ⟨hd1f', hd2f⟩
      have hinI' : (hI'.union hf).In st5.mem := by
        have hst5_mem : st5.mem = Function.update stI.mem (bufP + i) v1 := rfl
        rw [hst5_mem]
        intro a va hva
        rw [Heap.in_union hdI] at hinI
        have h2f : (h2.union hf).In stI.mem := by
          rw [Heap.in_union hd2f]
          exact ⟨(Heap.in_union hd12).mp hinI.1 |>.2, hinI.2⟩
        by_cases ha_eq : a = bufP + i
        · subst ha_eq
          have h1v : hI' (bufP + i) = some v1 := by
            simp [hI', Heap.union, Heap.single]
          have huf : (hI'.union hf) (bufP + i) = some v1 := by
            simp [Heap.union, h1v]
          rw [huf] at hva; cases hva
          simp
        · have hne1 : Heap.single (bufP + i) v1 a = none := by simp [Heap.single, ha_eq]
          have heq_u : (hI'.union hf) a = (h2.union hf) a := by
            simp [hI', Heap.union, hne1]
          rw [heq_u] at hva
          rw [Function.update_of_ne ha_eq]
          exact h2f a va hva
      have hokI' : hI'.AddrOkO isPriv w := by
        refine Heap.addrOkO_union.mpr ⟨?_, (Heap.addrOkO_union.mp hokI).2⟩
        intro a va hva
        simp only [Heap.single] at hva
        by_cases h : a = bufP + i
        · subst h; exact haddr_ok
        · simp [h] at hva
      have hwI' : WordsOk w st5 := (RunsO.wordsOk hrun_body hwI).1
      have hposI' : st5.pos = st.pos + (i + 1) * w := by
        show stI.pos + w = st.pos + (i + 1) * w
        rw [hposI, Nat.add_mul, one_mul, Nat.add_assoc]
      obtain ⟨stF, hF, costL, hrun_rem, hposF, hpreF, hdF, hinF, hokF, hwF, hcostL⟩ :=
        ih (i + 1) st5 hI' (by omega)
          (by simp [st5, st4, st3, st2, st1, hr0])
          (by simp [st5, st4, st3, st2, st1, hr1])
          (by simp [st5, st4, st3, st2, st1, hr2])
          (by simp [st5, st4, st3, st2, st1, hr3])
          (by simp [st5])
          hpreI' hdI' hinI' hokI' hwI' hposI'
      refine ⟨stF, hF, 3 + 22 + costL + 1,
        runsO_loop_iff.mpr (Or.inr (Or.inr ⟨1, st5, (), 22, costL, heval, by omega, hrun_body, hrun_rem, rfl⟩)),
        hposF, hpreF, hdF, hinF, hokF, hwF, by omega⟩
  -- Assemble `i := 0`, `while`, and `return 0`.
  let st0 : State := { st with regs := Function.update st.regs 4 0 }
  have hrun0 : RunsO (Oracle.priv isPriv) w p ω (.assign 4 (.const 0)) st () .normal st0 () 2 :=
    runsO_assign_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  have hw0 : WordsOk w st0 := (RunsO.wordsOk hrun0 hwst).1
  obtain ⟨stF, hF, costL, hrunL, hposF, hpreF, hdF, hinF, hokF, hwF, hcostL⟩ :=
    hloop count 0 st0 h (by omega)
      (by simp [st0, hregs, argRegs])
      (by simp [st0, hregs, argRegs])
      (by simp [st0, hregs, argRegs])
      (by simp [st0, hregs, argRegs])
      (by simp [st0])
      (by simpa [randShiftList] using hpre)
      hd hin hok hw0 (by simp [st0])
  have hrunRet : RunsO (Oracle.priv isPriv) w p ω (.ret (.const 0)) stF () (.returned 0) stF () 2 :=
    runsO_ret_iff.mpr ⟨0, by simp [Expr.evalOut], rfl, rfl, rfl, rfl⟩
  refine ⟨stF, hF, 2 + (costL + 2 + 1) + 1, ?_, hposF, hpreF, hdF, hinF, hokF, hwF, by omega⟩
  rw [hprog_eq]
  exact runsO_seq_iff.mpr (Or.inr ⟨st0, (), 2, costL + 2 + 1, hrun0,
    runsO_seq_iff.mpr (Or.inr ⟨stF, (), costL, 2, hrunL, hrunRet, rfl⟩), rfl⟩)

/-- Exact operational semantics of `fillRandShiftProg` on a fixed coin tape `ω`: writes
`randShiftList ω st.pos w b offset count` into `bufP`, advances `st.pos` by `count * w`,
and costs at most `40 * count + 35` steps. -/
theorem runs_fillRandShiftProg {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {bufP count b offset : ℕ} {st : State} {h hf : Heap}
    (hbw : b ≤ w) (hoff : offset + 2 ^ b ≤ 2 ^ w) (hw : 1 < 2 ^ w)
    (hregs : st.regs = argRegs [bufP, count, 2 ^ b - 1, offset])
    (hpre : Assn.list bufP (List.replicate count 0) h 0)
    (hd : h.Disjoint hf) (hin : (h.union hf).In st.mem) (hok : h.AddrOk w) (hwst : WordsOk w st) :
    ∃ st' h' cost,
      Runs w p ω fillRandShiftProg st (.returned 0) st' cost ∧
      st'.pos = st.pos + count * w ∧
      Assn.list bufP (randShiftList ω st.pos w b offset count) h' 0 ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧
      WordsOk w st' ∧ cost ≤ 40 * count + 35 := by
  obtain ⟨st', h', cost, hrun, hpos, hpost, hd', hin', hok', hw', hcost⟩ :=
    runsO_fillRandShiftProg (fun _ => false) hbw hoff hw hregs hpre hd hin
      (fun a v ha => ⟨hok a v ha, rfl⟩) hwst
  exact ⟨st', h', cost, runsO_none_iff.mp hrun, hpos, hpost, hd', hin', hok'.addrOk, hw', hcost⟩

/-! ### 5. `msvaAttemptDetProg` (deterministic body of one MSVA attempt) -/

/-- Deterministic predicate capturing whether a sampled tuple `(r1, r2, xBit, ls)` succeeds
in extending `φ` given uncolored-edge list `l` (`l.length = lam`, `l.Nodup`,
`l.toFinset = (G.uncolored φ).image Fin.val`) and bit-mask `maskU`. -/
noncomputable def msvaAttemptDetSucceeds {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (ℓ : ℕ) (l : List ℕ)
    (hl_sub : ∀ e ∈ l, e < es.length) (maskU r1 r2 xBit : ℕ) (ls : List ℕ) : Bool :=
  let G := EdgeGraph.ofEdgeList es hloop
  let idx := pickSample2 l.length maskU r1 r2
  if hidx : idx < l.length then
    let eVal := l[idx]'hidx
    let eFin : Fin es.length := ⟨eVal, hl_sub eVal (List.getElem_mem hidx)⟩
    let xFin : Fin n := if xBit &&& 1 = 0 then (es[eFin.val]'eFin.isLt).1 else (es[eFin.val]'eFin.isLt).2
    have hx : xFin ∈ G.ends eFin := by
      dsimp only [xFin, G, EdgeGraph.ofEdgeList]
      split_ifs
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    msvaResultIsDone (msvaRun G κ φ eFin xFin hx ℓ ls)
  else
    false

/-- Deterministic body of one MSVA attempt given pre-drawn `(r1, r2, xBit)` and
`randBuf[0 .. maxIters - 1]`. -/
wram_def msvaAttemptDetProg (pick2P idxGetP idxDelP runCutoffP : ℕ)
    (edges, head, next, col, uncolU, used, cur, inFan, visV, visE,
      stkMeta, stkFan, stkPath, fanCap, pathCap, candF, candP,
      state5, tmp3, out4, kappa, delta, ell, randBuf, maxIters,
      lam, maskU, r1, r2, xBit) {
  idx := pick2P(lam, maskU, r1, r2)
  if idx < lam {
    e := idxGetP(uncolU, idx)
    xb := xBit &&& 1
    e2 := e + e + xb
    x := mem[edges + e2]
    res := runCutoffP(edges, head, next, col, used, cur, inFan, visV, visE,
                      stkMeta, stkFan, stkPath, fanCap, pathCap, candF, candP,
                      state5, tmp3, out4, kappa, delta, e, x, ell, randBuf, maxIters)
    if res {
      z := idxDelP(uncolU, e)
      return 1
    } else {
      return 0
    }
  } else {
    return 0
  }
}

structure MSVAAttemptDetArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  μ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  l : List ℕ
  hl_nd : l.Nodup
  hl_fin : l.toFinset = ((EdgeGraph.ofEdgeList es hloop).uncolored φ).image Fin.val
  ℓ : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  ls : List ℕ
  maskU : ℕ
  r1 : ℕ
  r2 : ℕ
  xBit : ℕ

theorem MSVAAttemptDetArg.hl_sub (a : MSVAAttemptDetArg) : ∀ e ∈ a.l, e < a.es.length := by
  intro e he
  have hmem : e ∈ ((EdgeGraph.ofEdgeList a.es a.hloop).uncolored a.φ).image Fin.val := by
    rw [← a.hl_fin]; exact List.mem_toFinset.mpr he
  obtain ⟨eFin, _, rfl⟩ := Finset.mem_image.mp hmem
  exact eFin.isLt

def msvaAttemptDetCost (Δ κ ℓ fanCap pathCap maxIters : ℕ) : ℕ :=
  msvaRunCutoffCost Δ κ ℓ fanCap pathCap maxIters + 260

def msvaAttemptDetSpec (w : ℕ) : Spec MSVAAttemptDetArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ),
      ⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.ℓ,
          randBufP, a.ls.length, a.l.length, a.maskU, a.r1, a.r2, a.xBit] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        3 ≤ a.ℓ ∧ (∀ v ∈ a.ls, a.ℓ ≤ v ∧ v < 2 * a.ℓ) ∧
        a.ls.length ≤ a.maxCap ∧
        1 ≤ a.fanCap ∧ a.Δ ≤ a.fanCap ∧ 2 * a.ℓ ≤ a.pathCap ∧
        a.r1 &&& a.maskU < 2 ^ w ∧ a.r2 &&& a.maskU < 2 ^ w ∧
        2 * a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧
        a.pathCap < 2 ^ w ∧ a.maxCap < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList a.φ) *
      idxSetList uncolP a.es.length a.l *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap
        ([] : List (StepRecord (Fin a.n) (Fin a.es.length))) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
      (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
      (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) *
      Assn.list randBufP a.ls
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let ok := msvaAttemptDetSucceeds a.hloop a.κ a.φ a.ℓ a.l a.hl_sub a.maskU a.r1 a.r2 a.xBit a.ls
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (uncolP : ℕ)
      (usedP : ℕ) (curP : ℕ) (inFanP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ)
      (φ' : Fin a.es.length → Option ℕ),
      ⌜args = [eP, headP, nextP, colP, uncolP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.ℓ,
          randBufP, a.ls.length, a.l.length, a.maskU, a.r1, a.r2, a.xBit] ∧
        r = (if ok then 1 else 0) ∧
        (r = 1 →
          ∃ e ∈ G.uncolored a.φ,
            G.IsPartialColoring a.κ φ' ∧
            G.ExtendsToEdge a.κ a.φ φ' e ∧
            G.uncolored φ' = (G.uncolored a.φ).erase e ∧
            (G.uncolored φ').card + 1 = (G.uncolored a.φ).card) ∧
        (r = 0 → φ' = a.φ)⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList φ') *
      idxSet uncolP a.es.length ((G.uncolored φ').image Fin.val) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap
        ([] : List (StepRecord (Fin a.n) (Fin a.es.length))) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
      (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
      (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) *
      Assn.list randBufP a.ls

private theorem msvaAttemptDetProg_omeets {w : ℕ} {p : Program}
    {f pick2P idxGetP idxDelP runCutoffP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaAttemptDetProg pick2P idxGetP idxDelP runCutoffP))
    (hpick2 : OMeets (Oracle.priv isPriv) w p pick2P
      (((pickSample2Spec w).withCost fun _ _ => 35).toOSpec Unit))
    (hget : OMeets (Oracle.priv isPriv) w p idxGetP
      ((idxSetGetListSpec.withCost fun _ _ => 14).toOSpec Unit))
    (hdel : OMeets (Oracle.priv isPriv) w p idxDelP
      ((idxSetDeleteSpec.withCost fun _ _ => 100).toOSpec Unit))
    (hcut : OMeets (Oracle.priv isPriv) w p runCutoffP
      (((msvaRunCutoffSpec w).withCost fun a _ =>
        msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaAttemptDetSpec w).withCost fun a _ =>
        msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, l, hl_nd, hl_fin, ℓ, fanCap, pathCap, maxCap,
      ls, maskU, r1, r2, xBit⟩
    with hinc hφ hdeg hκ hμ hℓ hls hls_max hfc1 hΔcap h2ℓcap hr1w hr2w hm2_lt hκ_lt hfc_lt hpc_lt
      hmax_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hl_sub : ∀ e ∈ l, e < es.length := MSVAAttemptDetArg.hl_sub
    ⟨n, es, hloop, head, next, Δ, μ, κ, φ, l, hl_nd, hl_fin, ℓ, fanCap, pathCap, maxCap,
      ls, maskU, r1, r2, xBit⟩
  sep_step from (l.length, maskU, r1, r2)
  sep_step
  · -- Branch `idx < l.length`: sample succeeded
    have hidx_lt : pickSample2 l.length maskU r1 r2 < l.length := by rw [← hidx]; exact hcond
    sep_step from (es.length, l)
    set eFin : Fin es.length := ⟨l[pickSample2 l.length maskU r1 r2]'hidx_lt,
      hl_sub _ (List.getElem_mem hidx_lt)⟩
    have he_val : l.getD idx 0 = eFin.val := by
      rw [hidx, List.getD_eq_getElem _ _ hidx_lt]
    have heFin_unc : eFin ∈ G.uncolored φ := by
      have hm : eFin.val ∈ (G.uncolored φ).image Fin.val := by
        rw [← hl_fin]; exact List.mem_toFinset.mpr (List.getElem_mem hidx_lt)
      obtain ⟨e', he', heq⟩ := Finset.mem_image.mp hm
      have : e' = eFin := Fin.ext heq
      rwa [← this]
    have heFin_none : φ eFin = none := (EdgeGraph.mem_uncolored.mp heFin_unc).2
    have hxb_lt2 : xBit &&& 1 < 2 := by
      have h1 : (1 : ℕ) = 2 ^ 1 - 1 := rfl
      rw [h1, nat_and_two_pow_sub_one]; exact Nat.mod_lt xBit (by omega)
    have hxb_w : xBit &&& 1 < 2 ^ w := by omega
    have he2_w : l.getD idx 0 + l.getD idx 0 + (xBit &&& 1) < 2 ^ w := by omega
    have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
      rw [length_edgeCells, length_toNatEdges]
    set xFin : Fin n := if xBit &&& 1 = 0 then (es[eFin.val]'eFin.isLt).1 else (es[eFin.val]'eFin.isLt).2
    have hxFin_mem : xFin ∈ G.ends eFin := by
      dsimp only [xFin, G, EdgeGraph.ofEdgeList]
      split_ifs
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _
    have hx_get : (edgeCells (toNatEdges es))[eFin.val + eFin.val + (xBit &&& 1)]'(by omega) = xFin.val := by
      dsimp only [xFin]
      by_cases h0 : xBit &&& 1 = 0
      · simp only [h0, Nat.add_zero, ↓reduceIte]
        rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact eFin.isLt)]
        simp [toNatEdges]
      · have h1 : xBit &&& 1 = 1 := by omega
        simp only [h1, show ¬ (1 : ℕ) = 0 by omega, ↓reduceIte]
        rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact eFin.isLt)]
        simp [toNatEdges]
    sep_step; sep_step
    have he2_lt : e2 < (edgeCells (toNatEdges es)).length := by omega
    sep_step
    have hx_eq : x = xFin.val := by
      rw [hx, ← hx_get]; congr 1; omega
    have hok_eq : msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub maskU r1 r2 xBit ls =
        msvaResultIsDone (msvaRun G κ φ eFin xFin hxFin_mem ℓ ls) := by
      unfold msvaAttemptDetSucceeds
      rw [dite_eq_left_of_eq_true (eq_true hidx_lt)]
    sep_step from ⟨n, es, hloop, head, next, Δ, μ, κ, φ, eFin, xFin, hxFin_mem, ℓ,
      fanCap, pathCap, maxCap, ls⟩
    sep_step
    · -- `res ≠ 0` (MSVA succeeded): delete `e` from `uncolU` and return `1`
      have hdone_true : msvaResultIsDone (msvaRun G κ φ eFin xFin hxFin_mem ℓ ls) = true := by
        by_contra hf
        rw [hres] at hcond_1
        dsimp only [G] at hf
        simp [hf] at hcond_1
      have hite1 : (if msvaResultIsDone (msvaRun (EdgeGraph.ofEdgeList es hloop) κ φ eFin xFin hxFin_mem ℓ ls) = true
          then 1 else 0) = 1 := by
        dsimp only [G] at hdone_true; simp [hdone_true]
      obtain ⟨hφ'p, hφ'ext, hφ'unc, hφ'card⟩ := h_2 hite1
      have himg_erase : ((G.uncolored φ).image Fin.val).erase eFin.val =
          (G.uncolored φ').image Fin.val := by
        rw [hφ'unc]
        ext k
        simp only [Finset.mem_erase, Finset.mem_image]
        constructor
        · rintro ⟨hne, ⟨e', he', rfl⟩⟩
          exact ⟨e', ⟨fun h => hne (congrArg Fin.val h), he'⟩, rfl⟩
        · rintro ⟨e', ⟨hne, he'u⟩, rfl⟩
          exact ⟨fun h => hne (Fin.ext h), e', he'u, rfl⟩
      sep_apply idxSet_intro hl_fin
      sep_step from (es.length, (G.uncolored φ).image Fin.val)
      have he_erase : ((G.uncolored φ).image Fin.val).erase (l.getD idx 0) = (G.uncolored φ').image Fin.val := by
        rw [he_val]; exact himg_erase
      sep_apply (congrArg (idxSet uncolP es.length) he_erase)
      sep_run
      · unfold msvaAttemptDetCost; omega
      · exact fun _ => ⟨eFin, heFin_unc, hφ'p, hφ'ext, hφ'unc, hφ'card⟩
    · -- `res = 0` (MSVA timed out): leave `col` and `uncolU` unchanged, return `0`
      have hdone_false : msvaResultIsDone (msvaRun G κ φ eFin xFin hxFin_mem ℓ ls) = false := by
        cases hm : msvaResultIsDone (msvaRun G κ φ eFin xFin hxFin_mem ℓ ls) with
        | false => rfl
        | true =>
          rw [hres] at hcond_1
          dsimp only [G] at hm
          simp [hm] at hcond_1
      have hite0 : (if msvaResultIsDone (msvaRun (EdgeGraph.ofEdgeList es hloop) κ φ eFin xFin hxFin_mem ℓ ls) = true
          then 1 else 0) = 0 := by
        dsimp only [G] at hdone_false; simp [hdone_false]
      have hφ'eq : φ' = φ := h_3 hite0
      sep_apply idxSet_intro hl_fin
      sep_apply (congrArg (idxSet uncolP es.length)
        (show (G.uncolored φ).image Fin.val = (G.uncolored φ').image Fin.val by rw [hφ'eq]))
      sep_run
      unfold msvaAttemptDetCost; omega
  · -- Branch `¬ (idx < l.length)` (2-round sampling rejected): return `0`
    have hnot_lt : ¬ pickSample2 l.length maskU r1 r2 < l.length := by rw [← hidx]; omega
    have hok_false : msvaAttemptDetSucceeds hloop κ φ ℓ l hl_sub maskU r1 r2 xBit ls = false := by
      unfold msvaAttemptDetSucceeds
      rw [dite_eq_right_iff.mpr fun h => absurd h hnot_lt]
    sep_apply idxSet_intro hl_fin
    sep_run
    unfold msvaAttemptDetCost; omega

theorem msvaAttemptDetProg_meetsPriv {w : ℕ} {p : Program}
    {f pick2P idxGetP idxDelP runCutoffP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptDetProg pick2P idxGetP idxDelP runCutoffP))
    (hpick2 : MeetsPriv w p pick2P ((pickSample2Spec w).withCost fun _ _ => 35))
    (hget : MeetsPriv w p idxGetP (idxSetGetListSpec.withCost fun _ _ => 14))
    (hdel : MeetsPriv w p idxDelP (idxSetDeleteSpec.withCost fun _ _ => 100))
    (hcut : MeetsPriv w p runCutoffP ((msvaRunCutoffSpec w).withCost fun a _ =>
      msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length)) :
    MeetsPriv w p f ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) :=
  fun isPriv => msvaAttemptDetProg_omeets isPriv hp (hpick2 isPriv) (hget isPriv) (hdel isPriv)
    (hcut isPriv)

theorem msvaAttemptDetProg_meets {w : ℕ} {p : Program}
    {f pick2P idxGetP idxDelP runCutoffP : ℕ}
    (hp : p.procs[f]? = some (msvaAttemptDetProg pick2P idxGetP idxDelP runCutoffP))
    (hpick2 : Meets w p pick2P ((pickSample2Spec w).withCost fun _ _ => 35))
    (hget : Meets w p idxGetP (idxSetGetListSpec.withCost fun _ _ => 14))
    (hdel : Meets w p idxDelP (idxSetDeleteSpec.withCost fun _ _ => 100))
    (hcut : Meets w p runCutoffP ((msvaRunCutoffSpec w).withCost fun a _ =>
      msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length)) :
    Meets w p f ((msvaAttemptDetSpec w).withCost fun a _ =>
      msvaAttemptDetCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) :=
  meets_iff_omeets_none.mpr <|
    msvaAttemptDetProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hpick2)
      (meets_iff_omeets_none.mp hget) (meets_iff_omeets_none.mp hdel)
      (meets_iff_omeets_none.mp hcut)

end Vizing.MSVAProg
