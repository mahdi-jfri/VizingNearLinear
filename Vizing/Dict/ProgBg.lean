module

public import Vizing.Dict.ProgRehash
import Mathlib.Tactic

/-!
# Dictionary layout, math-parameter initialization, secondary lookup, and IDLE/COPY worker (`ProgBg`)

Defines:
1. `nextPow2_step` and `initMathParams`: computes `dictLogK k`, `dictS k`, `dictBk k`, `dictQ k`,
   `dictMaxBucket k`, `dictArenaMax k` into the header and populates `Pow2Tab[0 .. 2 * maxBkt]`
   with `nextPow2` in `O(k)` deterministic time.
2. `metaG1`, `metaG2`, `meta_split_g1_g2`, and `secLookup`: `O(1)` lookup of `(k1, k2)` in
   secondary table `S_b` using `evalSecSlot`.
3. `bgIdleCopyPure` and `bgStepIdleCopy`: `O(1)` WordRAM implementation of the `IDLE` (`wState = 0`)
   and `COPY` (`wState = 1`) background worker phases, matching `IdealWorker.bgStep`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Pure `nextPow2` recurrence and `initMathParams` (`O(k)`) -/

theorem nextPow2_step (i : ℕ) :
    nextPow2 i = if nextPow2 (i - 1) < i then 2 * nextPow2 (i - 1) else nextPow2 (i - 1) := by
  by_cases hi0 : i = 0
  · subst hi0; simp [nextPow2]
  by_cases hi1 : i = 1
  · subst hi1; simp [nextPow2]
  by_cases hi2 : i = 2
  · subst hi2; simp [nextPow2]
  have hi3 : 3 ≤ i := by omega
  have h1 : nextPow2 (i - 1) = 2 ^ (Nat.log 2 (i - 2) + 1) := by
    unfold nextPow2
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), show i - 1 - 1 = i - 2 by omega]
  have h2 : nextPow2 i = 2 ^ (Nat.log 2 (i - 1) + 1) := by
    unfold nextPow2
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  have hge : i - 1 ≤ 2 ^ (Nat.log 2 (i - 2) + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (i - 2); omega
  rw [h1, h2]
  split_ifs with hlt
  · have heq : i - 1 = 2 ^ (Nat.log 2 (i - 2) + 1) := by omega
    rw [heq, Nat.log_pow (by norm_num : 1 < 2), pow_succ']
  · have hlt2 : i - 1 < 2 ^ (Nat.log 2 (i - 2) + 1) := by omega
    have hlog_le : Nat.log 2 (i - 1) ≤ Nat.log 2 (i - 2) := by
      by_contra hgt
      have hge2 : Nat.log 2 (i - 2) + 1 ≤ Nat.log 2 (i - 1) := by omega
      have hpow : 2 ^ (Nat.log 2 (i - 2) + 1) ≤ i - 1 :=
        (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mp hge2
      omega
    have hlog_ge : Nat.log 2 (i - 2) ≤ Nat.log 2 (i - 1) := Nat.log_mono_right (by omega)
    rw [le_antisymm hlog_le hlog_ge]

theorem two_mul_maxBucket_le_self {k : ℕ} (hk : K0 ≤ k) :
    2 * dictMaxBucket k ≤ k := by
  set r := Nat.sqrt (Nat.sqrt k)
  have hr8 : 8 ≤ r := dictSqrt4_ge hk
  have hr4 : r ^ 4 ≤ k := by
    have h1 : r ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt k)
    have h2 : (Nat.sqrt k) ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
    calc r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h1 2
      _ ≤ k := h2
  have h1 : 20 * (r + 1) ≤ r ^ 4 := by
    have h3 : 8 ^ 3 * r ≤ r ^ 3 * r := Nat.mul_le_mul_right r (Nat.pow_le_pow_left hr8 3)
    have h4 : r ^ 3 * r = r ^ 4 := by ring
    omega
  unfold dictMaxBucket; omega

/-- Populate header parameters (`logk`, `s`, `bk`, `q`, `maxBkt`, `arenaMax`) and fill
`pPow2[0 .. 2 * maxBkt]` with `nextPow2 i`. Runs in `O(k)` deterministic time for `k ≥ K0`. -/
wram_def initMathParams (buf, k, pPow2) {
  t := k
  logk := 0
  while 1 < t {
    t := t / 2
    logk := logk + 1
  }
  s := 1 <<< (logk + 1)
  bk := logk / 2
  q := 10 * (logk + 1)
  r2 := 0
  while (r2 + 1) * (r2 + 1) < k + 1 {
    r2 := r2 + 1
  }
  r4 := 0
  while (r4 + 1) * (r4 + 1) < r2 + 1 {
    r4 := r4 + 1
  }
  maxb := 10 * (r4 + 1)
  mem[buf + 5] := logk
  mem[buf + 6] := s
  mem[buf + 7] := bk
  mem[buf + 8] := q
  mem[buf + 29] := maxb
  mem[buf + 12] := 500 * k
  lim := 2 * maxb
  p2 := 1
  i := 0
  while i < lim + 1 {
    if p2 < i {
      p2 := p2 + p2
    }
    mem[pPow2 + i] := p2
    i := i + 1
  }
  return 0
}

def initMathParamsSpec (w : ℕ) : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (k, hdr, pow2) args =>
    ⨆ (buf : ℕ) (pPow2 : ℕ),
      ⌜args = [buf, k, pPow2] ∧ K0 ≤ k ∧ hdr.length = HDR_SIZE ∧
        pow2.length = k + 1 ∧ dictMemSize k < 2 ^ w⌝ *
      Assn.list buf hdr * Assn.list pPow2 pow2
  post := fun (k, hdr, _) args v =>
    ⨆ (buf : ℕ) (pPow2 : ℕ) (pow2' : List ℕ),
      ⌜args = [buf, k, pPow2] ∧ v = 0 ∧ pow2'.length = k + 1 ∧
        ∀ j ≤ 2 * dictMaxBucket k, pow2'.getD j 0 = nextPow2 j⌝ *
      Assn.list buf
        ((((((hdr.set HDR_LOGK (dictLogK k)).set HDR_S (dictS k)).set HDR_BK (dictBk k)).set
          HDR_Q (dictQ k)).set HDR_MAXBKT (dictMaxBucket k)).set HDR_ARENAMAX (dictArenaMax k)) *
      Assn.list pPow2 pow2'

private lemma log2_div_two_step {t : ℕ} (ht : 1 < t) :
    Nat.log 2 t = 1 + Nat.log 2 (t / 2) := by
  have h := Nat.log_div_base 2 t
  have h1 : 1 ≤ Nat.log 2 t := (Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr (by omega)
  omega

theorem initMathParams_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initMathParams) :
    MeetsPriv w p f ((initMathParamsSpec w).withCost fun x _ => 240 * (x.1 + 1)) := by
  intro isPriv
  sep_enter ⟨k, hdr, pow2⟩
  have hk1 : 1 ≤ k := by unfold K0 at h; omega
  have hhdr_len : hdr.length = 32 := h_1
  have h700 : 700 * (k + 1) < 2 ^ w := h_3
  have h1w : 1 < 2 ^ w := by omega
  have h2w : 2 < 2 ^ w := by omega
  have h10w : 10 < 2 ^ w := by omega
  have h500w : 500 < 2 ^ w := by omega
  have hlogk_le : dictLogK k ≤ k := Nat.log_le_self 2 k
  have hs_le : dictS k ≤ 2 * k := dictS_le hk1
  have hs_lt : dictS k < 2 ^ w := by omega
  have hq_lt : dictQ k < 2 ^ w := by unfold dictQ; omega
  have hmaxb_le : 2 * dictMaxBucket k ≤ k := two_mul_maxBucket_le_self h
  have hsqrt_le : Nat.sqrt k ≤ k := Nat.sqrt_le_self k
  have hsqrt4_le : Nat.sqrt (Nat.sqrt k) ≤ Nat.sqrt k := Nat.sqrt_le_self _
  have hsq_bound : ∀ r ≤ Nat.sqrt k, (r + 1) * (r + 1) < 2 ^ w := by
    intro r hr
    have h1 : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
    have h2 : (r + 1) * (r + 1) ≤ (Nat.sqrt k + 1) * (Nat.sqrt k + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h3 : (Nat.sqrt k + 1) * (Nat.sqrt k + 1) = Nat.sqrt k * Nat.sqrt k + 2 * Nat.sqrt k + 1 := by ring
    omega
  sep_words
  have hhdr_w : buf + hdr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have hpow2_w : pPow2 + pow2.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  sep_step -- t := k
  sep_step -- logk := 0
  sep_while (fun st : ℕ × ℕ =>
    (⟨[buf, k, pPow2, st.1, st.2, 0, 0, 0, 0, 0, 0, 0, 0, 0], (),
      1 ≤ st.1 ∧ st.1 ≤ k ∧ dictLogK k = st.2 + Nat.log 2 st.1,
      40 * st.1 + 200 * k + 180,
      [Assn.list buf hdr, Assn.list pPow2 pow2]⟩ : OSInv Unit))
    (fun st => st.1) from (k, 0) with ⟨tv, lkv⟩
  · have hdiv_pos : 1 ≤ tv / 2 := by omega
    have hstep := log2_div_two_step hcond
    sep_run
  · have htv1 : tv = 1 := by omega
    subst htv1
    have hlk_eq : lkv = dictLogK k := by simp at hinv_2; omega
    subst hlk_eq
    have hlogk1_lt_w : dictLogK k + 1 < w := by
      have : 2 ^ (dictLogK k + 1) < 2 ^ w := hs_lt
      exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp this
    have hs_shl : 1 <<< (dictLogK k + 1) < 2 ^ w := by
      simp only [Nat.shiftLeft_eq, one_mul]; exact hs_lt
    sep_step -- s := 1 <<< (logk + 1)
    have hs_eq : s = dictS k := by rw [hs, Nat.shiftLeft_eq, one_mul]; rfl
    subst hs_eq
    sep_step -- bk := logk / 2
    subst hbk
    sep_step -- q := 10 * (logk + 1)
    subst hq
    sep_step -- r2 := 0
    sep_while (fun r : ℕ =>
      (⟨[buf, k, pPow2, 1, dictLogK k, dictS k, dictBk k, dictQ k, r, 0, 0, 0, 0, 0], (),
        r ≤ Nat.sqrt k,
        40 * (Nat.sqrt k - r) + 160 * k + 140,
        [Assn.list buf hdr, Assn.list pPow2 pow2]⟩ : OSInv Unit))
      (fun r => Nat.sqrt k - r) from 0 with r2v
    · have hsq_lt : (r2v + 1) * (r2v + 1) < 2 ^ w := hsq_bound r2v hinv_3
      have hr2_lt : r2v < Nat.sqrt k := by
        have : r2v + 1 ≤ Nat.sqrt k := Nat.le_sqrt.mpr (by omega)
        omega
      sep_run
    · have hr2_eq : r2v = Nat.sqrt k := by
        by_contra hne
        have : r2v + 1 ≤ Nat.sqrt k := by omega
        have hle := Nat.le_sqrt.mp this
        omega
      subst hr2_eq
      sep_step -- r4 := 0
      sep_while (fun r : ℕ =>
        (⟨[buf, k, pPow2, 1, dictLogK k, dictS k, dictBk k, dictQ k, Nat.sqrt k, r, 0, 0, 0, 0], (),
          r ≤ Nat.sqrt (Nat.sqrt k),
          40 * (Nat.sqrt (Nat.sqrt k) - r) + 120 * k + 120,
          [Assn.list buf hdr, Assn.list pPow2 pow2]⟩ : OSInv Unit))
        (fun r => Nat.sqrt (Nat.sqrt k) - r) from 0 with r4v
      · have hr4_lt : r4v < Nat.sqrt (Nat.sqrt k) := by
          have : r4v + 1 ≤ Nat.sqrt (Nat.sqrt k) := Nat.le_sqrt.mpr (by omega)
          omega
        sep_run
      · have hr4_eq : r4v = Nat.sqrt (Nat.sqrt k) := by
          by_contra hne
          have : r4v + 1 ≤ Nat.sqrt (Nat.sqrt k) := by omega
          have hle := Nat.le_sqrt.mp this
          omega
        subst hr4_eq
        sep_step -- maxb := 10 * (r4 + 1)
        subst hmaxb
        sep_step -- mem[buf + 5] := logk
        sep_step -- mem[buf + 6] := s
        sep_step -- mem[buf + 7] := bk
        sep_step -- mem[buf + 8] := q
        sep_step -- mem[buf + 29] := maxb
        sep_step -- mem[buf + 12] := 500 * k
        sep_step -- lim := 2 * maxb
        subst hlim
        sep_step -- p2 := 1
        sep_step -- i := 0
        set hdr' := (((((hdr.set HDR_LOGK (dictLogK k)).set HDR_S (dictS k)).set HDR_BK (dictBk k)).set
          HDR_Q (dictQ k)).set HDR_MAXBKT (dictMaxBucket k)).set HDR_ARENAMAX (dictArenaMax k)
        sep_while (fun st : ℕ × ℕ × List ℕ =>
          (⟨[buf, k, pPow2, 1, dictLogK k, dictS k, dictBk k, dictQ k, Nat.sqrt k,
              Nat.sqrt (Nat.sqrt k), dictMaxBucket k, 2 * dictMaxBucket k, st.2.1, st.1], (),
            st.1 ≤ 2 * dictMaxBucket k + 1 ∧
              st.2.1 = nextPow2 (st.1 - 1) ∧
              st.2.2.length = k + 1 ∧
              (∀ j < st.1, st.2.2.getD j 0 = nextPow2 j),
            60 * (2 * dictMaxBucket k + 1 - st.1) + 10,
            [Assn.list buf hdr', Assn.list pPow2 st.2.2]⟩ : OSInv Unit))
          (fun st => 2 * dictMaxBucket k + 1 - st.1) from (0, 1, pow2) with ⟨iv, p2v, p2tab⟩
        · have hiv_le : iv ≤ 2 * dictMaxBucket k := by omega
          have hp2_lt_2k : p2v < 2 * k := by
            rw [hinv_5_1]
            by_cases h0 : iv - 1 = 0
            · rw [h0]; simp [nextPow2]; omega
            · have := nextPow2_lt_two_mul (n := iv - 1) (by omega); omega
          have hstep := nextPow2_step iv
          have hp2_next_lt : (if p2v < iv then p2v + p2v else p2v) < 2 ^ w := by
            split_ifs <;> omega
          by_cases hlt : p2v < iv
          · sep_run
            · rw [hinv_5_1] at hlt ⊢
              rw [Nat.add_sub_cancel, hstep, ite_eq_left_iff.mpr (fun h => absurd hlt h)]; omega
            · intro j hj
              by_cases hji : j = iv
              · subst hji
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self,
                  hinv_5_1, hstep, ite_eq_left_iff.mpr (fun h => absurd (by rwa [← hinv_5_1]) h)]; omega
              · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_ne (Ne.symm hji),
                  ← List.getD_eq_getElem _ 0 (by omega)]
                exact hinv_5_3 j (by omega)
          · sep_run
            · rw [hinv_5_1] at hlt ⊢
              rw [Nat.add_sub_cancel, hstep, ite_eq_right_iff.mpr (fun h => absurd h hlt)]
            · intro j hj
              by_cases hji : j = iv
              · subst hji
                rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self,
                  hinv_5_1, hstep, ite_eq_right_iff.mpr (fun h => absurd h (by rwa [← hinv_5_1]))]
              · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_ne (Ne.symm hji),
                  ← List.getD_eq_getElem _ 0 (by omega)]
                exact hinv_5_3 j (by omega)
        · have hiv_eq : iv = 2 * dictMaxBucket k + 1 := by omega
          sep_run
          intro j hj; exact hinv_5_3 j (by omega)
      · exact hsq_bound r4v (by omega)
    · exact hsq_bound r2v hinv_3
  · simp [dictLogK]

theorem initMathParams_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initMathParams) :
    MeetsPrivO w p f (initMathParamsSpec w) fun x _ => x.1 + 1 :=
  MeetsPrivO.of_meetsPriv (initMathParams_meetsPriv hp) ⟨240, fun _ => le_rfl⟩

theorem initMathParams_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initMathParams) :
    Meets w p f ((initMathParamsSpec w).withCost fun x _ => 240 * (x.1 + 1)) :=
  (initMathParams_meetsPriv hp).meets

theorem initMathParams_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some initMathParams) :
    MeetsO w p f (initMathParamsSpec w) fun x _ => x.1 + 1 :=
  (initMathParams_meetsPrivO hp).meetsO

/-! ### 2. Bucket-metadata helpers and `secLookup` (`O(1)`) -/

/-- The `M`-limb `g1` slice of bucket `bkt` in `marr`. -/
def metaG1 (marr : List ℕ) (bkt M : ℕ) : List ℕ :=
  (marr.drop (META_STRIDE * bkt + 8)).take M

/-- The `M`-limb `g2` slice of bucket `bkt` in `marr`. -/
def metaG2 (marr : List ℕ) (bkt M : ℕ) : List ℕ :=
  (marr.drop (META_STRIDE * bkt + 32)).take M

theorem metaG1_length {marr : List ℕ} {bkt M : ℕ} (hb : META_STRIDE * (bkt + 1) ≤ marr.length)
    (hM : M ≤ 24) : (metaG1 marr bkt M).length = M := by
  unfold metaG1 META_STRIDE at *; simp; omega

theorem metaG2_length {marr : List ℕ} {bkt M : ℕ} (hb : META_STRIDE * (bkt + 1) ≤ marr.length)
    (hM : M ≤ 24) : (metaG2 marr bkt M).length = M := by
  unfold metaG2 META_STRIDE at *; simp; omega

/-- Split `Assn.list pMeta marr` around `g1` and `g2` of bucket `bkt`. -/
theorem meta_split_g1_g2 (pMeta : ℕ) (marr : List ℕ) (bkt M : ℕ)
    (hb : META_STRIDE * (bkt + 1) ≤ marr.length) (hM : M ≤ 24) :
    Assn.list pMeta marr =
      Assn.list pMeta (marr.take (META_STRIDE * bkt + 8)) *
      Assn.list (pMeta + (META_STRIDE * bkt + 8)) (metaG1 marr bkt M) *
      Assn.list (pMeta + (META_STRIDE * bkt + 8) + M)
        ((marr.drop (META_STRIDE * bkt + 8 + M)).take (24 - M)) *
      Assn.list (pMeta + (META_STRIDE * bkt + 32)) (metaG2 marr bkt M) *
      Assn.list (pMeta + (META_STRIDE * bkt + 32) + M)
        (marr.drop (META_STRIDE * bkt + 32 + M)) := by
  unfold metaG1 metaG2 META_STRIDE at *
  have hdrop : ∀ a b, (marr.drop a).drop b = marr.drop (a + b) := fun a b => by
    rw [List.drop_drop, add_comm]
  have h1 : marr = marr.take (64 * bkt + 8) ++
      (marr.drop (64 * bkt + 8)).take M ++
      (marr.drop (64 * bkt + 8 + M)).take (24 - M) ++
      (marr.drop (64 * bkt + 32)).take M ++
      marr.drop (64 * bkt + 32 + M) := by
    have ha : marr.drop (64 * bkt + 32) =
        (marr.drop (64 * bkt + 32)).take M ++ marr.drop (64 * bkt + 32 + M) := by
      conv_lhs => rw [← List.take_append_drop M (marr.drop (64 * bkt + 32))]
      rw [hdrop]
    have hb' : marr.drop (64 * bkt + 8 + M) =
        (marr.drop (64 * bkt + 8 + M)).take (24 - M) ++ marr.drop (64 * bkt + 32) := by
      conv_lhs => rw [← List.take_append_drop (24 - M) (marr.drop (64 * bkt + 8 + M))]
      rw [hdrop, show 64 * bkt + 8 + M + (24 - M) = 64 * bkt + 32 by omega]
    have hc : marr.drop (64 * bkt + 8) =
        (marr.drop (64 * bkt + 8)).take M ++ marr.drop (64 * bkt + 8 + M) := by
      conv_lhs => rw [← List.take_append_drop M (marr.drop (64 * bkt + 8))]
      rw [hdrop]
    calc marr = marr.take (64 * bkt + 8) ++ marr.drop (64 * bkt + 8) := (List.take_append_drop _ _).symm
      _ = marr.take (64 * bkt + 8) ++ ((marr.drop (64 * bkt + 8)).take M ++ marr.drop (64 * bkt + 8 + M)) := by
          congr 1
      _ = marr.take (64 * bkt + 8) ++ ((marr.drop (64 * bkt + 8)).take M ++
            ((marr.drop (64 * bkt + 8 + M)).take (24 - M) ++ marr.drop (64 * bkt + 32))) := by
          congr 2
      _ = marr.take (64 * bkt + 8) ++ ((marr.drop (64 * bkt + 8)).take M ++
            ((marr.drop (64 * bkt + 8 + M)).take (24 - M) ++
              ((marr.drop (64 * bkt + 32)).take M ++ marr.drop (64 * bkt + 32 + M)))) := by
          congr 3
      _ = _ := by simp [List.append_assoc]
  conv_lhs => rw [h1]
  rw [Assn.list_append, Assn.list_append, Assn.list_append, Assn.list_append]
  have l1 : (marr.take (64 * bkt + 8)).length = 64 * bkt + 8 := by simp; omega
  have l2 : ((marr.drop (64 * bkt + 8)).take M).length = M := by simp; omega
  have l3 : ((marr.drop (64 * bkt + 8 + M)).take (24 - M)).length = 24 - M := by simp; omega
  have l4 : ((marr.drop (64 * bkt + 32)).take M).length = M := by simp; omega
  simp only [List.length_append, l1, l2, l3, l4]
  rw [show pMeta + (64 * bkt + 8 + M) = pMeta + (64 * bkt + 8) + M by omega,
    show pMeta + (64 * bkt + 8 + M + (24 - M)) = pMeta + (64 * bkt + 32) by omega,
    show pMeta + (64 * bkt + 8 + M + (24 - M) + M) = pMeta + (64 * bkt + 32) + M by omega]

/-- Pure specification of `secLookup`: returns `e` (`idx + 1`) if `S_bkt` holds an entry matching
`(k1, k2)`, else `0`. -/
def secLookupVal (marr pool arena zs ps : List ℕ) (bkt bk : ℕ) (k1 k2 : ℕ) : ℕ :=
  let mb := META_STRIDE * bkt
  let cap := marr.getD (mb + 1) 0
  if cap = 0 then 0
  else
    let curPtr := marr.getD (mb + 2) 0
    let M := ps.length
    let slot := secSlotVal (Nat.ofDigits (2 ^ bk) ps)
      (Nat.ofDigits (2 ^ bk) (metaG1 marr bkt M))
      (Nat.ofDigits (2 ^ bk) (metaG2 marr bkt M))
      (Nat.ofDigits (2 ^ bk) zs) cap
    let e := arena.getD (curPtr + slot) 0
    if e ≠ 0 ∧ pool.getD (4 * (e - 1)) 0 = k1 ∧ pool.getD (4 * (e - 1) + 1) 0 = k2 then e
    else 0

/-- Look up `(k1, k2)` (with precomputed universe-reduced limbs `pz`) in secondary table `S_bkt`.
Returns `idx + 1` if found, else `0`. Runs in `O(M^2 + 1)` time (`O(1)` for `M ≤ 24`). -/
wram_def secLookup (eslot : ℕ) (pMeta, bkt, pz, pp, pmu, pPool, pArena, pout, ptmp, M, bk, k1, k2) {
  mb := 64 * bkt
  cap := mem[pMeta + mb + 1]
  res := 0
  if cap {
    cptr := mem[pMeta + mb + 2]
    slot := eslot(pMeta + mb + 8, pMeta + mb + 32, pz, pp, pmu, pout, ptmp, M, bk, cap)
    e := mem[pArena + cptr + slot]
    if e {
      idx := e - 1
      a := mem[pPool + 4 * idx]
      b := mem[pPool + 4 * idx + 1]
      if a == k1 {
        if b == k2 {
          res := e
        }
      }
    }
  }
  return res
}

def secLookupSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (bk, bkt, k1, k2, marr, zs, ps, mus, pool, arena, outs, tmps) args =>
    ⨆ (pMeta : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pPool : ℕ) (pArena : ℕ) (pout : ℕ) (ptmp : ℕ),
      ⌜args = [pMeta, bkt, pz, pp, pmu, pPool, pArena, pout, ptmp, ps.length, bk, k1, k2] ∧
        1 ≤ ps.length ∧ ps.length ≤ 24 ∧ zs.length = ps.length ∧ mus.length = ps.length + 1 ∧
        outs.length = ps.length ∧ tmps.length = 8 * ps.length + 4 ∧
        META_STRIDE * (bkt + 1) ≤ marr.length ∧ 64 < 2 ^ w ∧
        Limbs bk zs ∧ Limbs bk ps ∧ Limbs bk mus ∧ 1 ≤ bk ∧ 2 * bk ≤ w ∧
        (2 ^ bk) ^ (ps.length - 1) < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) zs < Nat.ofDigits (2 ^ bk) ps ∧
        Nat.ofDigits (2 ^ bk) mus = (2 ^ bk) ^ (2 * ps.length) / Nat.ofDigits (2 ^ bk) ps ∧
        (let cap := marr.getD (META_STRIDE * bkt + 1) 0
         let curPtr := marr.getD (META_STRIDE * bkt + 2) 0
         cap ≠ 0 →
           Limbs bk (metaG1 marr bkt ps.length) ∧
           Limbs bk (metaG2 marr bkt ps.length) ∧
           Nat.ofDigits (2 ^ bk) (metaG1 marr bkt ps.length) < Nat.ofDigits (2 ^ bk) ps ∧
           Nat.ofDigits (2 ^ bk) (metaG2 marr bkt ps.length) < Nat.ofDigits (2 ^ bk) ps ∧
           (4 * cap ^ 2) * 2 ^ (bk - bk / 2) < 2 ^ w ∧
           curPtr + 4 * cap ^ 2 ≤ arena.length ∧
           (∀ j < 4 * cap ^ 2, arena.getD (curPtr + j) 0 ≠ 0 →
             4 * arena.getD (curPtr + j) 0 ≤ pool.length))⌝ *
      Assn.list pMeta marr * Assn.list pz zs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pPool pool * Assn.list pArena arena * Assn.list pout outs * Assn.list ptmp tmps
  post := fun (bk, bkt, k1, k2, marr, zs, ps, mus, pool, arena, _, _) args v =>
    ⨆ (pMeta : ℕ) (pz : ℕ) (pp : ℕ) (pmu : ℕ) (pPool : ℕ) (pArena : ℕ) (pout : ℕ) (ptmp : ℕ)
      (outs' : List ℕ) (tmps' : List ℕ),
      ⌜args = [pMeta, bkt, pz, pp, pmu, pPool, pArena, pout, ptmp, ps.length, bk, k1, k2] ∧
        outs'.length = ps.length ∧ tmps'.length = 8 * ps.length + 4 ∧
        v = secLookupVal marr pool arena zs ps bkt bk k1 k2⌝ *
      Assn.list pMeta marr * Assn.list pz zs * Assn.list pp ps * Assn.list pmu mus *
      Assn.list pPool pool * Assn.list pArena arena * Assn.list pout outs' * Assn.list ptmp tmps'

private theorem secLookup_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f eslot Kes : ℕ}
    (hp : p.procs[f]? = some (secLookup eslot))
    (hes : OMeets (Oracle.priv isPriv) w p eslot (((evalSecSlotSpec w).withCost fun x _ =>
      Kes * (x.2.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f (((secLookupSpec w).withCost fun x _ =>
      (Kes + 120) * (x.2.2.2.2.2.2.1.length ^ 2 + 1)).toOSpec Unit) := by
  sep_enter ⟨bk, bkt, k1, k2, marr, zs, ps, mus, pool, arena, outs, tmps⟩
  set M := ps.length
  sep_words
  have hmeta_len : 64 * (bkt + 1) ≤ marr.length := h_6
  have hmeta_w : pMeta + marr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have h64b_lt : 64 * bkt < 2 ^ w := by omega
  have hcap_get : marr[64 * bkt + 1]'(by omega) = marr.getD (META_STRIDE * bkt + 1) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  have hcptr_get : marr[64 * bkt + 2]'(by omega) = marr.getD (META_STRIDE * bkt + 2) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  sep_step -- mb := 64 * bkt
  sep_step -- cap := mem[pMeta + mb + 1]
  sep_step -- res := 0
  sep_step -- if cap
  · -- cap ≠ 0
    have hcap_ne : marr.getD (META_STRIDE * bkt + 1) 0 ≠ 0 := by rw [← hcap_get, ← hcap]; exact hcond
    obtain ⟨hg1_lim, hg2_lim, hg1_lt, hg2_lt, hnoov, hcptr_le, harena_ok⟩ := h_16 hcap_ne
    have hcap_pos : 1 ≤ cap := by omega
    have h4cap2_pos : 0 < 4 * cap ^ 2 := by positivity
    have harena_w : pArena + arena.length ≤ 2 ^ w :=
      hwords_6 (List.ne_nil_of_length_pos (by rw [← hcap_get, ← hcap] at hcptr_le; omega))
    sep_step; sep_step -- reassoc; cptr := mem[pMeta + mb + 2]
    sep_apply meta_split_g1_g2 pMeta marr bkt M h_6 h_1
    have hmb8 : pMeta + 64 * bkt + 8 = pMeta + (META_STRIDE * bkt + 8) := by unfold META_STRIDE; omega
    have hmb32 : pMeta + 64 * bkt + 32 = pMeta + (META_STRIDE * bkt + 32) := by unfold META_STRIDE; omega
    have hg1_len : (metaG1 marr bkt M).length = M := metaG1_length h_6 h_1
    have hg2_len : (metaG2 marr bkt M).length = M := metaG2_length h_6 h_1
    have hnoov' : 4 * cap ^ 2 * 2 ^ (bk - bk / 2) < 2 ^ w := by rw [hcap, hcap_get]; exact hnoov
    sep_step; sep_step -- reassoc; slot := eslot(...)
    sep_apply (meta_split_g1_g2 pMeta marr bkt M h_6 h_1).symm
    have hslot_lt : slot < 4 * cap ^ 2 := by
      rw [hslot]; unfold secSlotVal; exact Nat.mod_lt _ h4cap2_pos
    have hcptr_eq : cptr = marr.getD (META_STRIDE * bkt + 2) 0 := by rw [hcptr, hcptr_get]
    have hcap_eq : cap = marr.getD (META_STRIDE * bkt + 1) 0 := by rw [hcap, hcap_get]
    have hcslot_lt : cptr + slot < arena.length := by rw [hcptr_eq]; rw [hcap_eq] at hslot_lt; omega
    have he_get : arena[cptr + slot] = arena.getD (cptr + slot) 0 :=
      (List.getD_eq_getElem arena 0 hcslot_lt).symm
    have hslot_val : slot = secSlotVal (Nat.ofDigits (2 ^ bk) ps)
        (Nat.ofDigits (2 ^ bk) (metaG1 marr bkt ps.length))
        (Nat.ofDigits (2 ^ bk) (metaG2 marr bkt ps.length))
        (Nat.ofDigits (2 ^ bk) zs) (marr.getD (META_STRIDE * bkt + 1) 0) := by
      rw [hslot, ← hcap_eq]
    sep_step; sep_step -- reassoc; e := mem[pArena + cptr + slot]
    by_cases he0 : e = 0
    · sep_run
      · have hpos : 1 ≤ ps.length ^ 2 + 1 := by omega
        clear * - hpos
        push_cast; nlinarith
      · unfold secLookupVal
        simp only [hcap_ne, ↓reduceIte, ← hcptr_eq, ← hslot_val, ← he_get, ← he, he0,
          ne_eq, not_true_eq_false, false_and]
    · have he_ne : arena.getD (marr.getD (META_STRIDE * bkt + 2) 0 + slot) 0 ≠ 0 := by
        rw [← hcptr_eq, ← he_get, ← he]; exact he0
      have h4e : 4 * e ≤ pool.length := by
        have := harena_ok slot (by rw [← hcap_eq]; exact hslot_lt) he_ne
        rwa [← hcptr_eq, ← he_get, ← he] at this
      have hpool_w : pPool + pool.length ≤ 2 ^ w :=
        hwords_5 (List.ne_nil_of_length_pos (by omega))
      have ha_get : pool[4 * (e - 1)]'(by omega) = pool.getD (4 * (e - 1)) 0 :=
        (List.getD_eq_getElem pool 0 (by omega)).symm
      have hb_get : pool[4 * (e - 1) + 1]'(by omega) = pool.getD (4 * (e - 1) + 1) 0 :=
        (List.getD_eq_getElem pool 0 (by omega)).symm
      by_cases hk : pool[4 * (e - 1)]'(by omega) = k1 ∧ pool[4 * (e - 1) + 1]'(by omega) = k2
      · sep_run
        all_goals
          first
            | (simp only [M]; clear * -; push_cast; nlinarith [sq_nonneg (ps.length : ℤ)])
            | (unfold secLookupVal; simp only [hcap_ne, ↓reduceIte, ← hcptr_eq, ← hslot_val,
                ← he_get, ← he, he0, ne_eq, not_false_eq_true, ← ha_get, ← hb_get, hk.1, hk.2,
                and_self])
      · sep_run
        all_goals
          first
            | (simp only [M]; clear * -; push_cast; nlinarith [sq_nonneg (ps.length : ℤ)])
            | (unfold secLookupVal; simp only [hcap_ne, ↓reduceIte, ← hcptr_eq, ← hslot_val,
                ← he_get, ← he, he0, ne_eq, not_false_eq_true, ← ha_get, ← hb_get, hk,
                and_false])
  · -- cap = 0
    have hcap0 : marr.getD (META_STRIDE * bkt + 1) 0 = 0 := by rw [← hcap_get, ← hcap]; exact hcond
    sep_run
    unfold secLookupVal; simp only [hcap0, ↓reduceIte]

theorem secLookup_meetsPriv {w : ℕ} {p : Program} {f eslot Kes : ℕ}
    (hp : p.procs[f]? = some (secLookup eslot))
    (hes : MeetsPriv w p eslot ((evalSecSlotSpec w).withCost fun x _ =>
      Kes * (x.2.2.2.2.2.1.length ^ 2 + 1))) :
    MeetsPriv w p f ((secLookupSpec w).withCost fun x _ =>
      (Kes + 120) * (x.2.2.2.2.2.2.1.length ^ 2 + 1)) :=
  fun isPriv => secLookup_omeets isPriv hp (hes isPriv)

theorem secLookup_meetsPrivO {w : ℕ} {p : Program} {f eslot : ℕ}
    (hp : p.procs[f]? = some (secLookup eslot))
    (hes : MeetsPrivO w p eslot (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1) :
    MeetsPrivO w p f (secLookupSpec w) fun x _ => x.2.2.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kes, hKes⟩ := hes
  exact MeetsPrivO.of_meetsPriv (secLookup_meetsPriv hp hKes) ⟨Kes + 120, fun _ => le_rfl⟩

theorem secLookup_meets {w : ℕ} {p : Program} {f eslot Kes : ℕ}
    (hp : p.procs[f]? = some (secLookup eslot))
    (hes : Meets w p eslot ((evalSecSlotSpec w).withCost fun x _ =>
      Kes * (x.2.2.2.2.2.1.length ^ 2 + 1))) :
    Meets w p f ((secLookupSpec w).withCost fun x _ =>
      (Kes + 120) * (x.2.2.2.2.2.2.1.length ^ 2 + 1)) :=
  meets_iff_omeets_none.mpr <| secLookup_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hes)

theorem secLookup_meetsO {w : ℕ} {p : Program} {f eslot : ℕ}
    (hp : p.procs[f]? = some (secLookup eslot))
    (hes : MeetsO w p eslot (evalSecSlotSpec w) fun x _ => x.2.2.2.2.2.1.length ^ 2 + 1) :
    MeetsO w p f (secLookupSpec w) fun x _ => x.2.2.2.2.2.2.1.length ^ 2 + 1 := by
  obtain ⟨Kes, hKes⟩ := hes
  exact MeetsO.of_meets (secLookup_meets hp hKes) ⟨Kes + 120, fun _ => le_rfl⟩


/-! ### 3. `bgStepIdle`, `bgCopyAlloc`, and `bgStepCopy`: `IDLE` (`0`) and `COPY` (`1`) phases (`O(1)`) -/

/-- Pure state transition of `bgStepIdle` on `(hdr, marr)`. -/
def bgIdlePure (hdr marr queue : List ℕ) : List ℕ × List ℕ :=
  let qh := hdr.getD HDR_QHEAD 0
  let qt := hdr.getD HDR_QTAIL 0
  if qh < qt then
    let bkt := queue.getD qh 0
    let mb := META_STRIDE * bkt
    let bsz := marr.getD (mb + 5) 0
    let oinst := marr.getD mb 0
    let head := marr.getD (mb + 7) 0
    let marr' := marr.set (mb + 5) 0
    let hdr' := (((((((hdr.set HDR_QHEAD (qh + 1)).set HDR_WBKT bkt).set HDR_WBATCH bsz).set
      HDR_WOLDINST oinst).set HDR_WNEWINST (oinst + bsz)).set HDR_WPOS 0).set
      HDR_WLISTCUR head).set HDR_WSTATE 1
    (hdr', marr')
  else (hdr, marr)

/-- Execute one `IDLE` (`wState = 0`) background worker step in `O(1)` time. -/
wram_def bgStepIdle (buf, pMeta, pQueue) {
  qh := mem[buf + 13]
  qt := mem[buf + 14]
  if qh < qt {
    bkt := mem[pQueue + qh]
    mem[buf + 13] := qh + 1
    mb := 64 * bkt
    bsz := mem[pMeta + mb + 5]
    mem[pMeta + mb + 5] := 0
    oinst := mem[pMeta + mb]
    head := mem[pMeta + mb + 7]
    mem[buf + 16] := bkt
    mem[buf + 17] := bsz
    mem[buf + 18] := oinst
    mem[buf + 19] := oinst + bsz
    mem[buf + 20] := 0
    mem[buf + 21] := head
    mem[buf + 15] := 1
  }
  return 0
}

def bgStepIdleSpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, marr, queue) args =>
    ⨆ (buf : ℕ) (pMeta : ℕ) (pQueue : ℕ),
      ⌜args = [buf, pMeta, pQueue] ∧ hdr.length = HDR_SIZE ∧ 64 < 2 ^ w ∧
        (hdr.getD HDR_QHEAD 0 < hdr.getD HDR_QTAIL 0 →
          let qh := hdr.getD HDR_QHEAD 0
          let bkt := queue.getD qh 0
          qh < queue.length ∧ META_STRIDE * (bkt + 1) ≤ marr.length ∧
          marr.getD (META_STRIDE * bkt) 0 + marr.getD (META_STRIDE * bkt + 5) 0 < 2 ^ w)⌝ *
      Assn.list buf hdr * Assn.list pMeta marr * Assn.list pQueue queue
  post := fun (hdr, marr, queue) args v =>
    ⨆ (buf : ℕ) (pMeta : ℕ) (pQueue : ℕ),
      let r := bgIdlePure hdr marr queue
      ⌜args = [buf, pMeta, pQueue] ∧ v = 0⌝ *
      Assn.list buf r.1 * Assn.list pMeta r.2 * Assn.list pQueue queue

theorem bgStepIdle_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgStepIdle) :
    MeetsPriv w p f ((bgStepIdleSpec w).withCost fun _ _ => 160) := by
  intro isPriv
  sep_enter ⟨hdr, marr, queue⟩
  sep_words
  have hhdr_len : hdr.length = 32 := h
  have hhdr_w : buf + hdr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have hqh_get : hdr[13]'(by omega) = hdr.getD HDR_QHEAD 0 := by
    unfold HDR_QHEAD; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hqt_get : hdr[14]'(by omega) = hdr.getD HDR_QTAIL 0 := by
    unfold HDR_QTAIL; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- qh := mem[buf + 13]
  sep_step -- qt := mem[buf + 14]
  rw [hqh_get, hqt_get]
  sep_step -- if qh < qt
  · obtain ⟨hqh_lt, hmb_le, hsum_lt⟩ := h_2 hcond
    have hmb_le' : 64 * (queue.getD (hdr.getD HDR_QHEAD 0) 0 + 1) ≤ marr.length := hmb_le
    have hq_w : pQueue + queue.length ≤ 2 ^ w := hwords_3 (List.ne_nil_of_length_pos (by omega))
    have hm_w : pMeta + marr.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
    have hbkt_get : queue[hdr.getD HDR_QHEAD 0]'hqh_lt = queue.getD (hdr.getD HDR_QHEAD 0) 0 :=
      (List.getD_eq_getElem queue 0 hqh_lt).symm
    set bkt0 := queue.getD (hdr.getD HDR_QHEAD 0) 0
    have hbsz_get : marr[64 * bkt0 + 5]'(by omega) = marr.getD (META_STRIDE * bkt0 + 5) 0 := by
      unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
    have hoinst_get : marr[64 * bkt0]'(by omega) = marr.getD (META_STRIDE * bkt0) 0 := by
      unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
    have hhead_get : marr[64 * bkt0 + 7]'(by omega) = marr.getD (META_STRIDE * bkt0 + 7) 0 := by
      unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
    have h64b : 64 * bkt0 < 2 ^ w := by omega
    have hqt_lt_2w : hdr.getD HDR_QTAIL 0 < 2 ^ w := by
      rw [← hqt_get]; exact hwords_1 _ (List.getElem_mem _)
    have hqh_lt_2w : hdr.getD HDR_QHEAD 0 + 1 < 2 ^ w := by omega
    sep_step; sep_step -- reassoc; bkt := mem[pQueue + qh]
    subst hbkt; rw [hbkt_get]
    sep_step; sep_step -- reassoc; mem[buf + 13] := qh + 1
    sep_step; sep_step -- reassoc; mb := 64 * bkt
    sep_step; sep_step -- reassoc; bsz := mem[pMeta + mb + 5]
    subst hbsz; rw [hbsz_get]
    sep_step; sep_step -- reassoc; mem[pMeta + mb + 5] := 0
    sep_step; sep_step -- reassoc; oinst := mem[pMeta + mb]
    subst hoinst; rw [List.getElem_set_ne (by omega), hoinst_get]
    sep_step; sep_step -- reassoc; head := mem[pMeta + mb + 7]
    subst hhead; rw [List.getElem_set_ne (by omega), hhead_get]
    sep_run
    all_goals
      simp only [bgIdlePure, eq_true hcond, ↓reduceIte]; rfl
  · have hnlt : ¬ hdr.getD HDR_QHEAD 0 < hdr.getD HDR_QTAIL 0 := by omega
    sep_run
    all_goals
      dsimp only [bgIdlePure]; simp only [eq_false hnlt, ↓reduceIte]

theorem bgStepIdle_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgStepIdle) :
    MeetsPrivO w p f (bgStepIdleSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (bgStepIdle_meetsPriv hp) ⟨160, fun _ => by dsimp only; omega⟩

theorem bgStepIdle_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgStepIdle) :
    Meets w p f ((bgStepIdleSpec w).withCost fun _ _ => 160) :=
  (bgStepIdle_meetsPriv hp).meets

theorem bgStepIdle_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgStepIdle) :
    MeetsO w p f (bgStepIdleSpec w) fun _ _ => 1 :=
  (bgStepIdle_meetsPrivO hp).meetsO

/-- Pure arena-allocation transition at the end of `COPY` (`pos = ninst`). -/
def bgCopyAllocPure (hdr marr : List ℕ) (ncap : ℕ) : List ℕ :=
  let nsz := 4 * ncap * ncap
  let bkt := hdr.getD HDR_WBKT 0
  let mb := META_STRIDE * bkt
  let ocap := marr.getD (mb + 1) 0
  let halt := marr.getD (mb + 3) 0
  let aptr := marr.getD (mb + 4) 0
  let used := hdr.getD HDR_ARENA 0
  let amax := hdr.getD HDR_ARENAMAX 0
  if ocap = 0 ∨ ocap < ncap then
    if amax < used + nsz then
      hdr.set HDR_FALLBACK 1
    else
      (((((hdr.set HDR_ARENA (used + nsz)).set HDR_WNEWCAP ncap).set
        HDR_WNEWPTR used).set HDR_WNEWSIZE nsz).set HDR_WISSWAP 0).set HDR_WSTATE 2
  else
    let nsz2 := 4 * ocap * ocap
    if halt ≠ 0 then
      ((((hdr.set HDR_WNEWCAP ocap).set HDR_WNEWPTR aptr).set
        HDR_WNEWSIZE nsz2).set HDR_WISSWAP 1).set HDR_WSTATE 2
    else if amax < used + nsz2 then
      hdr.set HDR_FALLBACK 1
    else
      (((((hdr.set HDR_ARENA (used + nsz2)).set HDR_WNEWCAP ocap).set
        HDR_WNEWPTR used).set HDR_WNEWSIZE nsz2).set HDR_WISSWAP 1).set HDR_WSTATE 2

/-- Arena-allocation helper at the end of `COPY`, matching `allocArena` in `Model.lean`. -/
wram_def bgCopyAlloc (buf, pMeta, ncap) {
  nsz := 4 * ncap * ncap
  bkt := mem[buf + 16]
  mb := 64 * bkt
  ocap := mem[pMeta + mb + 1]
  halt := mem[pMeta + mb + 3]
  aptr := mem[pMeta + mb + 4]
  used := mem[buf + 11]
  amax := mem[buf + 12]
  if ocap == 0 {
    if amax < used + nsz {
      mem[buf + 3] := 1
    } else {
      mem[buf + 11] := used + nsz
      mem[buf + 22] := ncap
      mem[buf + 23] := used
      mem[buf + 24] := nsz
      mem[buf + 25] := 0
      mem[buf + 15] := 2
    }
    return 0
  }
  if ocap < ncap {
    if amax < used + nsz {
      mem[buf + 3] := 1
    } else {
      mem[buf + 11] := used + nsz
      mem[buf + 22] := ncap
      mem[buf + 23] := used
      mem[buf + 24] := nsz
      mem[buf + 25] := 0
      mem[buf + 15] := 2
    }
    return 0
  }
  nsz2 := 4 * ocap * ocap
  if halt {
    mem[buf + 22] := ocap
    mem[buf + 23] := aptr
    mem[buf + 24] := nsz2
    mem[buf + 25] := 1
    mem[buf + 15] := 2
    return 0
  }
  if amax < used + nsz2 {
    mem[buf + 3] := 1
  } else {
    mem[buf + 11] := used + nsz2
    mem[buf + 22] := ocap
    mem[buf + 23] := used
    mem[buf + 24] := nsz2
    mem[buf + 25] := 1
    mem[buf + 15] := 2
  }
  return 0
}

def bgCopyAllocSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (hdr, marr, ncap) args =>
    ⨆ (buf : ℕ) (pMeta : ℕ),
      ⌜args = [buf, pMeta, ncap] ∧ hdr.length = HDR_SIZE ∧ 64 < 2 ^ w ∧
        let bkt := hdr.getD HDR_WBKT 0
        let ocap := marr.getD (META_STRIDE * bkt + 1) 0
        let used := hdr.getD HDR_ARENA 0
        META_STRIDE * (bkt + 1) ≤ marr.length ∧
        4 * ncap * ncap + used < 2 ^ w ∧
        (ocap ≠ 0 → ncap ≤ ocap → 4 * ocap * ocap + used < 2 ^ w)⌝ *
      Assn.list buf hdr * Assn.list pMeta marr
  post := fun (hdr, marr, ncap) args v =>
    ⨆ (buf : ℕ) (pMeta : ℕ),
      ⌜args = [buf, pMeta, ncap] ∧ v = 0⌝ *
      Assn.list buf (bgCopyAllocPure hdr marr ncap) * Assn.list pMeta marr

theorem bgCopyAlloc_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCopyAlloc) :
    MeetsPriv w p f ((bgCopyAllocSpec w).withCost fun _ _ => 180) := by
  intro isPriv
  sep_enter ⟨hdr, marr, ncap⟩
  sep_words
  have hhdr_len : hdr.length = 32 := h
  have hhdr_w : buf + hdr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  set bkt0 := hdr.getD HDR_WBKT 0
  have hmb_le : 64 * (bkt0 + 1) ≤ marr.length := h_2
  have hm_w : pMeta + marr.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
  have h64b : 64 * bkt0 < 2 ^ w := by omega
  have hbkt_get : hdr[16]'(by omega) = bkt0 := by
    unfold bkt0 HDR_WBKT; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hused_get : hdr[11]'(by omega) = hdr.getD HDR_ARENA 0 := by
    unfold HDR_ARENA; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hamax_get : hdr[12]'(by omega) = hdr.getD HDR_ARENAMAX 0 := by
    unfold HDR_ARENAMAX; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hocap_get : marr[64 * bkt0 + 1]'(by omega) = marr.getD (META_STRIDE * bkt0 + 1) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  have hhalt_get : marr[64 * bkt0 + 3]'(by omega) = marr.getD (META_STRIDE * bkt0 + 3) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  have haptr_get : marr[64 * bkt0 + 4]'(by omega) = marr.getD (META_STRIDE * bkt0 + 4) 0 := by
    unfold META_STRIDE; exact (List.getD_eq_getElem marr 0 (by omega)).symm
  have h4ncap : 4 * ncap < 2 ^ w := by
    by_cases h0 : ncap = 0
    · rw [h0]; omega
    · have : 4 * ncap ≤ 4 * ncap * ncap := Nat.le_mul_of_pos_right _ (by omega)
      omega
  sep_step -- nsz := 4 * ncap * ncap
  subst hnsz
  sep_step -- bkt := mem[buf + 16]
  rw [hbkt_get]
  sep_step -- mb := 64 * bkt
  sep_step -- ocap := mem[pMeta + mb + 1]
  subst hocap; rw [hocap_get]
  sep_step -- halt := mem[pMeta + mb + 3]
  subst hhalt; rw [hhalt_get]
  sep_step -- aptr := mem[pMeta + mb + 4]
  subst haptr; rw [haptr_get]
  sep_step -- used := mem[buf + 11]
  sep_step -- amax := mem[buf + 12]
  rw [hused_get, hamax_get]
  sep_step -- if ocap == 0
  · have hgrow : marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 = 0 ∨
        marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 < ncap := Or.inl hcond
    sep_step -- reassoc
    sep_step -- if amax < used + nsz
    · sep_run
      simp only [bgCopyAllocPure, eq_true hgrow, eq_true hcond_1, ↓reduceIte]; rfl
    · have hnov : ¬ hdr.getD HDR_ARENAMAX 0 < hdr.getD HDR_ARENA 0 + 4 * ncap * ncap := by omega
      sep_run
      simp only [bgCopyAllocPure, eq_true hgrow, eq_false hnov, ↓reduceIte]; rfl
  · sep_step -- skip nop
    sep_step -- if ocap < ncap
    · have hgrow : marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 = 0 ∨
          marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 < ncap := Or.inr hcond_1
      sep_step -- reassoc
      sep_step -- if amax < used + nsz
      · sep_run
        simp only [bgCopyAllocPure, eq_true hgrow, eq_true hcond_2, ↓reduceIte]; rfl
      · have hnov : ¬ hdr.getD HDR_ARENAMAX 0 < hdr.getD HDR_ARENA 0 + 4 * ncap * ncap := by omega
        sep_run
        simp only [bgCopyAllocPure, eq_true hgrow, eq_false hnov, ↓reduceIte]; rfl
    · dsimp only [bkt0] at hcond hcond_1
      have hngrow : ¬ (marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 = 0 ∨
          marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 < ncap) := by omega
      have hnsz2_lt : 4 * marr.getD (META_STRIDE * bkt0 + 1) 0 * marr.getD (META_STRIDE * bkt0 + 1) 0 +
          hdr.getD HDR_ARENA 0 < 2 ^ w := h_4 hcond (by omega)
      have h4ocap : 4 * marr.getD (META_STRIDE * bkt0 + 1) 0 < 2 ^ w := by
        have : 4 * marr.getD (META_STRIDE * bkt0 + 1) 0 ≤
            4 * marr.getD (META_STRIDE * bkt0 + 1) 0 * marr.getD (META_STRIDE * bkt0 + 1) 0 :=
          Nat.le_mul_of_pos_right _ (by dsimp only [bkt0]; omega)
        omega
      sep_step -- skip nop
      sep_step -- nsz2 := 4 * ocap * ocap
      subst hnsz2
      sep_step -- if halt
      · dsimp only [bkt0] at hcond_2
        sep_run
        dsimp only [bgCopyAllocPure]; simp only [eq_false hngrow, eq_true hcond_2, ↓reduceIte]; rfl
      · dsimp only [bkt0] at hcond_2
        have hha0 : ¬ marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 3) 0 ≠ 0 := by omega
        sep_step -- skip nop
        sep_step -- if amax < used + nsz2
        · dsimp only [bkt0] at hcond_3
          sep_run
          dsimp only [bgCopyAllocPure]; simp only [eq_false hngrow, eq_false hha0, eq_true hcond_3, ↓reduceIte]; rfl
        · dsimp only [bkt0] at hcond_3
          have hnov2 : ¬ hdr.getD HDR_ARENAMAX 0 < hdr.getD HDR_ARENA 0 +
              4 * marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 *
                marr.getD (META_STRIDE * hdr.getD HDR_WBKT 0 + 1) 0 := by omega
          sep_run
          dsimp only [bgCopyAllocPure]; simp only [eq_false hngrow, eq_false hha0, eq_false hnov2, ↓reduceIte]; rfl

theorem bgCopyAlloc_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCopyAlloc) :
    MeetsPrivO w p f (bgCopyAllocSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (bgCopyAlloc_meetsPriv hp) ⟨180, fun _ => by dsimp only; omega⟩

theorem bgCopyAlloc_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCopyAlloc) :
    Meets w p f ((bgCopyAllocSpec w).withCost fun _ _ => 180) :=
  (bgCopyAlloc_meetsPriv hp).meets

theorem bgCopyAlloc_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some bgCopyAlloc) :
    MeetsO w p f (bgCopyAllocSpec w) fun _ _ => 1 :=
  (bgCopyAlloc_meetsPrivO hp).meetsO

/-- Pure state transition of `bgStepCopy` on `(hdr, wBuf)`. -/
def bgCopyPure (hdr poolNext marr wBuf pow2 : List ℕ) : List ℕ × List ℕ :=
  let pos := hdr.getD HDR_WPOS 0
  let ninst := hdr.getD HDR_WNEWINST 0
  if pos < ninst then
    let cur := hdr.getD HDR_WLISTCUR 0
    ((hdr.set HDR_WLISTCUR (poolNext.getD (cur - 1) 0)).set HDR_WPOS (pos + 1), wBuf.set pos cur)
  else
    let maxb := hdr.getD HDR_MAXBKT 0
    if 2 * maxb < ninst then
      (hdr.set HDR_FALLBACK 1, wBuf)
    else
      let ncap := pow2.getD ninst 0
      if 2 * maxb < ncap then
        (hdr.set HDR_FALLBACK 1, wBuf)
      else
        (bgCopyAllocPure hdr marr ncap, wBuf)

/-- Execute one `COPY` (`wState = 1`) background worker step in `O(1)` time. -/
wram_def bgStepCopy (alloc : ℕ) (buf, pPoolNext, pMeta, pWBuf, pPow2) {
  pos := mem[buf + 20]
  ninst := mem[buf + 19]
  if pos < ninst {
    cur := mem[buf + 21]
    mem[pWBuf + pos] := cur
    c1 := cur - 1
    mem[buf + 21] := mem[pPoolNext + c1]
    mem[buf + 20] := pos + 1
  } else {
    maxb := mem[buf + 29]
    if 2 * maxb < ninst {
      mem[buf + 3] := 1
    } else {
      ncap := mem[pPow2 + ninst]
      if 2 * maxb < ncap {
        mem[buf + 3] := 1
      } else {
        u := alloc(buf, pMeta, ncap)
      }
    }
  }
  return 0
}

def bgStepCopySpec (w : ℕ) : Spec (List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (hdr, poolNext, marr, wBuf, pow2) args =>
    ⨆ (buf : ℕ) (pPoolNext : ℕ) (pMeta : ℕ) (pWBuf : ℕ) (pPow2 : ℕ),
      ⌜args = [buf, pPoolNext, pMeta, pWBuf, pPow2] ∧ hdr.length = HDR_SIZE ∧ 64 < 2 ^ w ∧
        let pos := hdr.getD HDR_WPOS 0
        let ninst := hdr.getD HDR_WNEWINST 0
        let maxb := hdr.getD HDR_MAXBKT 0
        let bkt := hdr.getD HDR_WBKT 0
        let used := hdr.getD HDR_ARENA 0
        (pos < ninst →
          pos < wBuf.length ∧ 1 ≤ hdr.getD HDR_WLISTCUR 0 ∧
          hdr.getD HDR_WLISTCUR 0 ≤ poolNext.length) ∧
        (ninst ≤ pos →
          2 * maxb < 2 ^ w ∧
          (ninst ≤ 2 * maxb →
            ninst < pow2.length ∧
            let ncap := pow2.getD ninst 0
            (ncap ≤ 2 * maxb →
              META_STRIDE * (bkt + 1) ≤ marr.length ∧
              let ocap := marr.getD (META_STRIDE * bkt + 1) 0
              4 * ncap * ncap + used < 2 ^ w ∧
              (ocap ≠ 0 → ncap ≤ ocap → 4 * ocap * ocap + used < 2 ^ w))))⌝ *
      Assn.list buf hdr * Assn.list pPoolNext poolNext * Assn.list pMeta marr *
      Assn.list pWBuf wBuf * Assn.list pPow2 pow2
  post := fun (hdr, poolNext, marr, wBuf, pow2) args v =>
    ⨆ (buf : ℕ) (pPoolNext : ℕ) (pMeta : ℕ) (pWBuf : ℕ) (pPow2 : ℕ),
      let r := bgCopyPure hdr poolNext marr wBuf pow2
      ⌜args = [buf, pPoolNext, pMeta, pWBuf, pPow2] ∧ v = 0⌝ *
      Assn.list buf r.1 * Assn.list pPoolNext poolNext * Assn.list pMeta marr *
      Assn.list pWBuf r.2 * Assn.list pPow2 pow2

private theorem bgStepCopy_omeets (isPriv : ℕ → Bool)
    {w : ℕ} {p : Program} {f alloc Kal : ℕ}
    (hp : p.procs[f]? = some (bgStepCopy alloc))
    (hal : OMeets (Oracle.priv isPriv) w p alloc
      (((bgCopyAllocSpec w).withCost fun _ _ => Kal).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((bgStepCopySpec w).withCost fun _ _ => Kal + 120).toOSpec Unit) := by
  sep_enter ⟨hdr, poolNext, marr, wBuf, pow2⟩
  sep_words
  have hhdr_len : hdr.length = 32 := h
  have hhdr_w : buf + hdr.length ≤ 2 ^ w := hwords (List.ne_nil_of_length_pos (by omega))
  have hpos_get : hdr[20]'(by omega) = hdr.getD HDR_WPOS 0 := by
    unfold HDR_WPOS; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  have hninst_get : hdr[19]'(by omega) = hdr.getD HDR_WNEWINST 0 := by
    unfold HDR_WNEWINST; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
  sep_step -- pos := mem[buf + 20]
  sep_step -- ninst := mem[buf + 19]
  rw [hpos_get, hninst_get]
  sep_step -- if pos < ninst
  · obtain ⟨hpos_w, hcur_ge1, hcur_le⟩ := h_2 hcond
    have hninst_lt_2w : hdr.getD HDR_WNEWINST 0 < 2 ^ w := by
      rw [← hninst_get]; exact hwords_1 _ (List.getElem_mem _)
    have hwb_w : pWBuf + wBuf.length ≤ 2 ^ w := hwords_4 (List.ne_nil_of_length_pos (by omega))
    have hpn_w : pPoolNext + poolNext.length ≤ 2 ^ w := hwords_2 (List.ne_nil_of_length_pos (by omega))
    have hcur_get : hdr[21]'(by omega) = hdr.getD HDR_WLISTCUR 0 := by
      unfold HDR_WLISTCUR; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
    have hnxt_get : poolNext[hdr.getD HDR_WLISTCUR 0 - 1]'(by omega) =
        poolNext.getD (hdr.getD HDR_WLISTCUR 0 - 1) 0 :=
      (List.getD_eq_getElem poolNext 0 (by omega)).symm
    sep_step; sep_step -- reassoc; cur := mem[buf + 21]
    rw [hcur_get]
    sep_run
    all_goals
      dsimp only [bgCopyPure]
      simp only [eq_true hcond, ↓reduceIte, ← hnxt_get, hc1]
    rfl
  · have hnlt : ¬ hdr.getD HDR_WPOS 0 < hdr.getD HDR_WNEWINST 0 := by omega
    obtain ⟨h2maxb_lt, hge_rest⟩ := h_3 (by omega)
    have hmaxb_get : hdr[29]'(by omega) = hdr.getD HDR_MAXBKT 0 := by
      unfold HDR_MAXBKT; exact (List.getD_eq_getElem hdr 0 (by omega)).symm
    sep_step; sep_step -- reassoc; maxb := mem[buf + 29]
    rw [hmaxb_get]
    sep_step -- if 2 * maxb < ninst
    · sep_run
      all_goals
        dsimp only [bgCopyPure]
        simp only [eq_false hnlt, eq_true hcond_1, ↓reduceIte]
      rfl
    · have hnbig1 : ¬ 2 * hdr.getD HDR_MAXBKT 0 < hdr.getD HDR_WNEWINST 0 := by omega
      obtain ⟨hninst_p2, hncap_rest⟩ := hge_rest (by omega)
      have hp2_w : pPow2 + pow2.length ≤ 2 ^ w := hwords_5 (List.ne_nil_of_length_pos (by omega))
      have hncap_get : pow2[hdr.getD HDR_WNEWINST 0]'hninst_p2 =
          pow2.getD (hdr.getD HDR_WNEWINST 0) 0 :=
        (List.getD_eq_getElem pow2 0 hninst_p2).symm
      sep_step; sep_step -- reassoc; ncap := mem[pPow2 + ninst]
      subst hncap; rw [hncap_get]
      sep_step -- if 2 * maxb < ncap
      · sep_run
        all_goals
          dsimp only [bgCopyPure]
          simp only [eq_false hnlt, eq_false hnbig1, eq_true hcond_2, ↓reduceIte]
        rfl
      · have hnbig2 : ¬ 2 * hdr.getD HDR_MAXBKT 0 < pow2.getD (hdr.getD HDR_WNEWINST 0) 0 := by omega
        obtain ⟨hmb_le, hnsz_lt, hocap_sz⟩ := hncap_rest (by omega)
        sep_step -- u := alloc(buf, pMeta, ncap)
        sep_run
        all_goals (dsimp only [bgCopyPure]; simp only [eq_false hnlt, eq_false hnbig1, eq_false hnbig2, ↓reduceIte])

theorem bgStepCopy_meetsPriv {w : ℕ} {p : Program} {f alloc Kal : ℕ}
    (hp : p.procs[f]? = some (bgStepCopy alloc))
    (hal : MeetsPriv w p alloc ((bgCopyAllocSpec w).withCost fun _ _ => Kal)) :
    MeetsPriv w p f ((bgStepCopySpec w).withCost fun _ _ => Kal + 120) :=
  fun isPriv => bgStepCopy_omeets isPriv hp (hal isPriv)

theorem bgStepCopy_meetsPrivO {w : ℕ} {p : Program} {f alloc : ℕ}
    (hp : p.procs[f]? = some (bgStepCopy alloc))
    (hal : MeetsPrivO w p alloc (bgCopyAllocSpec w) fun _ _ => 1) :
    MeetsPrivO w p f (bgStepCopySpec w) fun _ _ => 1 := by
  obtain ⟨Kal, hKal⟩ := hal
  exact MeetsPrivO.of_meetsPriv (bgStepCopy_meetsPriv hp hKal)
    ⟨Kal + 120, fun _ => by dsimp only; omega⟩

theorem bgStepCopy_meets {w : ℕ} {p : Program} {f alloc Kal : ℕ}
    (hp : p.procs[f]? = some (bgStepCopy alloc))
    (hal : Meets w p alloc ((bgCopyAllocSpec w).withCost fun _ _ => Kal)) :
    Meets w p f ((bgStepCopySpec w).withCost fun _ _ => Kal + 120) :=
  meets_iff_omeets_none.mpr <| bgStepCopy_omeets (fun _ => false) hp
    (meets_iff_omeets_none.mp hal)

theorem bgStepCopy_meetsO {w : ℕ} {p : Program} {f alloc : ℕ}
    (hp : p.procs[f]? = some (bgStepCopy alloc))
    (hal : MeetsO w p alloc (bgCopyAllocSpec w) fun _ _ => 1) :
    MeetsO w p f (bgStepCopySpec w) fun _ _ => 1 := by
  obtain ⟨Kal, hKal⟩ := hal
  exact MeetsO.of_meets (bgStepCopy_meets hp hKal) ⟨Kal + 120, fun _ => by dsimp only; omega⟩

/-- Module packaging `initMathParams`, `secLookup`, `bgStepIdle`, `bgCopyAlloc`, and `bgStepCopy`. -/
def dictBg1Mod : Module String :=
  ⟨[("initMathParams", fun _ => initMathParams),
    ("secLookup", fun idx => secLookup (idx "evalSecSlot")),
    ("bgStepIdle", fun _ => bgStepIdle),
    ("bgStepCopy", fun idx => bgStepCopy (idx "bgCopyAlloc")),
    ("bgCopyAlloc", fun _ => bgCopyAlloc)]⟩

end Vizing.Dict
