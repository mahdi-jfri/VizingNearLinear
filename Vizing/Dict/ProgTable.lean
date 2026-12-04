module

public import WordRAM.Std.Array
public import Vizing.Dict.Model
public import Vizing.Prob.OracleGlue
import Mathlib.Tactic

/-!
# WordRAM memory layout and table helpers for the dynamic dictionary (`ProgTable`)

Defines the fixed `O(k)` buffer size `dictMemSize k = 700 * (k + 1)`, all region offsets inside the
dictionary buffer, and the deterministic table/pool primitives:
1. `dictClear`: zeroes the entire `dictMemSize k`-word buffer (`O(k)`).
2. `poolScan`: linear scan of the `Pool` array of 4-word `(k1, k2, val, present)` entries
   (`O(poolLen + 1)`), used both for `k < K0` and for the exact `fallback = 1` path.
3. `qTabLookup`, `qTabInsert`, `qTabDelete`: fixed-width `dictBQ = 20` bucket operations on the
   overflow table `Q_tab` (`O(1)` worst-case time).
4. `dictEnum`: enumerates all live (`present = 1`) entries in `Pool` (`O(poolLen + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing.Dict

/-! ### 1. Buffer size and memory layout constants -/

/-- Total buffer size in words for a dynamic dictionary with parameter `k`. -/
def dictMemSize (k : ℕ) : ℕ := 700 * (k + 1)

/-- Header word offsets (`0 .. 31`). -/
def HDR_K        : ℕ := 0
def HDR_BWORD    : ℕ := 1
def HDR_MODE     : ℕ := 2
def HDR_FALLBACK : ℕ := 3
def HDR_POOLLEN  : ℕ := 4
def HDR_LOGK     : ℕ := 5
def HDR_S        : ℕ := 6
def HDR_BK       : ℕ := 7
def HDR_Q        : ℕ := 8
def HDR_M        : ℕ := 9
def HDR_CASE     : ℕ := 10
def HDR_ARENA    : ℕ := 11
def HDR_ARENAMAX : ℕ := 12
def HDR_QHEAD    : ℕ := 13
def HDR_QTAIL    : ℕ := 14
def HDR_WSTATE   : ℕ := 15
def HDR_WBKT     : ℕ := 16
def HDR_WBATCH   : ℕ := 17
def HDR_WOLDINST : ℕ := 18
def HDR_WNEWINST : ℕ := 19
def HDR_WPOS     : ℕ := 20
def HDR_WLISTCUR : ℕ := 21
def HDR_WNEWCAP  : ℕ := 22
def HDR_WNEWPTR  : ℕ := 23
def HDR_WNEWSIZE : ℕ := 24
def HDR_WISSWAP  : ℕ := 25
def HDR_WCOLL    : ℕ := 26
def HDR_WOLDPTR  : ℕ := 27
def HDR_WOLDCAP  : ℕ := 28
def HDR_MAXBKT   : ℕ := 29
def HDR_LOGP     : ℕ := 30
def HDR_SIZE     : ℕ := 32

/-- Fixed-size hash-parameter offsets (`32 .. 3199`, only used when `k ≥ K0`). -/
def OFF_A1       : ℕ := 32    -- 48 words (`2 * 24` limbs in Case 2; low `6` limbs in Case 1)
def OFF_A2       : ℕ := 80    -- 48 words
def OFF_P        : ℕ := 128   -- 24 words
def OFF_MU       : ℕ := 152   -- 25 words
def OFF_H        : ℕ := 177   -- 68 * 24 = 1632 words
def OFF_HQ       : ℕ := 1809  -- 20 * 24 = 480 words
def OFF_WG1      : ℕ := 2289  -- 24 words
def OFF_WG2      : ℕ := 2313  -- 24 words
def OFF_WOLDG1   : ℕ := 2337  -- 24 words
def OFF_WOLDG2   : ℕ := 2361  -- 24 words
def OFF_SCRATCH  : ℕ := 2385  -- 815 words (ends at 3200)
def OFF_FIXED    : ℕ := 3200

/-- Per-bucket metadata stride (`64` words: `0:installed, 1:cap, 2:curPtr, 3:hasAlt, 4:altPtr,
5:pending, 6:inQueue, 7:listHead, 8..31:g1[24], 32..55:g2[24], 56..63:spare`). -/
def META_STRIDE : ℕ := 64

/-- Dynamic region offsets inside `buf` for `k ≥ K0` (and small-`k` pool offset `32`). -/
def offPool (k : ℕ) : ℕ := if k < K0 then HDR_SIZE else OFF_FIXED
def offPoolNext (k : ℕ) : ℕ := OFF_FIXED + 4 * k
def offMeta (k : ℕ) : ℕ := OFF_FIXED + 5 * k
def offQueue (k : ℕ) : ℕ := OFF_FIXED + 5 * k + META_STRIDE * dictS k
def offQTab (k : ℕ) : ℕ := OFF_FIXED + 5 * k + META_STRIDE * dictS k + (2 * k + 1)
def offWBuf (k : ℕ) : ℕ :=
  OFF_FIXED + 5 * k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k
def offPow2 (k : ℕ) : ℕ :=
  OFF_FIXED + 5 * k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + k
def offArena (k : ℕ) : ℕ :=
  OFF_FIXED + 5 * k + META_STRIDE * dictS k + (2 * k + 1) + dictBQ * dictS k + 2 * k + 1

theorem offPoolSmall_le {k : ℕ} (hk : k < K0) :
    offPool k + 4 * k ≤ dictMemSize k := by
  unfold offPool HDR_SIZE dictMemSize
  simp only [hk, ↓reduceIte]; omega

theorem offArena_add_max_le {k : ℕ} (hk : K0 ≤ k) :
    offArena k + dictArenaMax k ≤ dictMemSize k := by
  have hk1 : 1 ≤ k := by unfold K0 at hk; omega
  have hs : dictS k ≤ 2 * k := dictS_le hk1
  unfold offArena OFF_FIXED META_STRIDE dictBQ dictArenaMax dictMemSize K0 at *
  omega

/-! ### 2. `dictClear`: zero the entire buffer -/

/-- Zero all `700 * (k + 1)` words of the dictionary buffer at `buf`. -/
wram_def dictClear (fl : ℕ) (buf, k) {
  n := 700 * (k + 1)
  u := fl(buf, n, 0)
  return 0
}

def dictClearSpec (w : ℕ) : Spec (ℕ × List ℕ) where
  pre := fun (k, xs) args =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k] ∧ xs.length = dictMemSize k ∧ dictMemSize k < 2 ^ w⌝ *
      Assn.list buf xs
  post := fun (k, _) args v =>
    ⨆ (buf : ℕ),
      ⌜args = [buf, k] ∧ v = 0⌝ *
      Assn.list buf (List.replicate (dictMemSize k) 0)

private theorem dictClear_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program} {f fl Kfl : ℕ}
    (hp : p.procs[f]? = some (dictClear fl))
    (hfl : OMeets (Oracle.priv isPriv) w p fl
      (((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1)).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((dictClearSpec w).withCost fun x _ => (701 * Kfl + 40) * (x.1 + 1)).toOSpec Unit) := by
  sep_enter ⟨k, xs⟩
  have h1w : 1 < 2 ^ w := by unfold dictMemSize at h_1; omega
  have h700 : 700 < 2 ^ w := by unfold dictMemSize at h_1; omega
  have hk1 : k + 1 < 2 ^ w := by unfold dictMemSize at h_1; omega
  sep_step -- n := 700 * (k + 1)
  subst hn
  sep_step -- fl(buf, n, 0)
  sep_run
  · rw [h]; unfold dictMemSize
    clear * -
    push_cast; nlinarith
  · exact h.symm

theorem dictClear_meetsPriv {w : ℕ} {p : Program} {f fl Kfl : ℕ}
    (hp : p.procs[f]? = some (dictClear fl))
    (hfl : MeetsPriv w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1))) :
    MeetsPriv w p f ((dictClearSpec w).withCost fun x _ => (701 * Kfl + 40) * (x.1 + 1)) :=
  fun isPriv => dictClear_omeets isPriv hp (hfl isPriv)

theorem dictClear_meets {w : ℕ} {p : Program} {f fl Kfl : ℕ}
    (hp : p.procs[f]? = some (dictClear fl))
    (hfl : Meets w p fl ((fillSpec w).withCost fun x _ => Kfl * (x.1.length + 1))) :
    Meets w p f ((dictClearSpec w).withCost fun x _ => (701 * Kfl + 40) * (x.1 + 1)) :=
  meets_iff_omeets_none.mpr <|
    dictClear_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfl)

theorem dictClear_meetsPrivO {w : ℕ} {p : Program} {f fl : ℕ}
    (hp : p.procs[f]? = some (dictClear fl))
    (hfl : MeetsPrivO w p fl (fillSpec w) fun x _ => x.1.length + 1) :
    MeetsPrivO w p f (dictClearSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  exact MeetsPrivO.of_meetsPriv (dictClear_meetsPriv hp hKfl) ⟨701 * Kfl + 40, fun _ => le_rfl⟩

theorem dictClear_meetsO {w : ℕ} {p : Program} {f fl : ℕ}
    (hp : p.procs[f]? = some (dictClear fl))
    (hfl : MeetsO w p fl (fillSpec w) fun x _ => x.1.length + 1) :
    MeetsO w p f (dictClearSpec w) fun x _ => x.1 + 1 := by
  obtain ⟨Kfl, hKfl⟩ := hfl
  exact MeetsO.of_meets (dictClear_meets hp hKfl) ⟨701 * Kfl + 40, fun _ => le_rfl⟩

/-! ### 3. `poolScan`: linear scan of `Pool` (4 words per entry) -/

/-- Pure specification of `poolScan`: returns `idx + 1` for the first `idx < poolLen` with
`pool[4*idx] = k1 ∧ pool[4*idx + 1] = k2`, or `0` if none exists. -/
def poolFindIdx (pool : List ℕ) (poolLen k1 k2 : ℕ) : ℕ :=
  match poolLen with
  | 0 => 0
  | n + 1 =>
    let prev := poolFindIdx pool n k1 k2
    if prev ≠ 0 then prev
    else if pool.getD (4 * n) 0 = k1 ∧ pool.getD (4 * n + 1) 0 = k2 then n + 1
    else 0

theorem poolFindIdx_le (pool : List ℕ) (n k1 k2 : ℕ) :
    poolFindIdx pool n k1 k2 ≤ n := by
  induction n with
  | zero => simp [poolFindIdx]
  | succ m ih =>
    simp only [poolFindIdx]
    split_ifs <;> omega

theorem poolFindIdx_spec (pool : List ℕ) (n k1 k2 : ℕ) :
    (poolFindIdx pool n k1 k2 = 0 →
      ∀ i < n, ¬ (pool.getD (4 * i) 0 = k1 ∧ pool.getD (4 * i + 1) 0 = k2)) ∧
    (poolFindIdx pool n k1 k2 ≠ 0 →
      let idx := poolFindIdx pool n k1 k2 - 1
      idx < n ∧ pool.getD (4 * idx) 0 = k1 ∧ pool.getD (4 * idx + 1) 0 = k2) := by
  induction n with
  | zero => simp [poolFindIdx]
  | succ m ih =>
    obtain ⟨h0, hne⟩ := ih
    simp only [poolFindIdx]
    split_ifs with h1 h2
    · refine ⟨fun h => absurd h h1, fun _ => ?_⟩
      obtain ⟨hlt, hk1, hk2⟩ := hne h1
      exact ⟨by omega, hk1, hk2⟩
    · refine ⟨fun h => False.elim (by exact h), fun _ => ?_⟩
      exact ⟨Nat.lt_succ_self m, h2.1, h2.2⟩
    · have h1' : poolFindIdx pool m k1 k2 = 0 := not_not.mp h1
      refine ⟨fun _ i hi => ?_, fun h => absurd rfl h⟩
      by_cases him : i = m
      · subst him; exact h2
      · exact h0 h1' i (by omega)

/-- Scan `Pool[0 .. poolLen - 1]` (4 words per entry `(k1, k2, val, present)`) for `(k1, k2)`.
Returns `idx + 1` if found, else `0`. Runs in `O(poolLen + 1)` time. -/
wram_def poolScan (ppool, poolLen, k1, k2) {
  res := 0
  i := 0
  while i < poolLen {
    if res == 0 {
      a := mem[ppool + 4 * i]
      b := mem[ppool + 4 * i + 1]
      if a == k1 {
        if b == k2 {
          res := i + 1
        }
      }
    }
    i := i + 1
  }
  return res
}

def poolScanSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (pool, poolLen, k1, k2) args =>
    ⨆ (ppool : ℕ),
      ⌜args = [ppool, poolLen, k1, k2] ∧ 4 * poolLen ≤ pool.length ∧ 4 < 2 ^ w⌝ *
      Assn.list ppool pool
  post := fun (pool, poolLen, k1, k2) args v =>
    ⨆ (ppool : ℕ),
      ⌜args = [ppool, poolLen, k1, k2] ∧ v = poolFindIdx pool poolLen k1 k2⌝ *
      Assn.list ppool pool

theorem poolScan_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolScan) :
    MeetsPriv w p f ((poolScanSpec w).withCost fun x _ => 60 * x.2.1 + 30) := by
  intro isPriv
  sep_enter ⟨pool, poolLen, k1, k2⟩
  sep_step -- res := 0
  sep_step -- i := 0
  sep_while (fun q : ℕ × ℕ × ℕ × ℕ =>
    (⟨[ppool, poolLen, k1, k2, q.2.1, q.1, q.2.2.1, q.2.2.2], (),
      q.1 ≤ poolLen ∧ q.2.1 = poolFindIdx pool q.1 k1 k2,
      55 * (poolLen - q.1) + 10,
      [Assn.list ppool pool]⟩ : OSInv Unit))
    (fun q => poolLen - q.1) from (0, 0, 0, 0) with ⟨i, rv, av, bv⟩
  · have hi : i < poolLen := by omega
    have h4i : 4 * i < pool.length := by omega
    have h4i1 : 4 * i + 1 < pool.length := by omega
    sep_words
    have hpool_w : ppool + pool.length ≤ 2 ^ w :=
      hwords (List.ne_nil_of_length_pos (by omega))
    have ha_get : pool[4 * i] = pool.getD (4 * i) 0 := (List.getD_eq_getElem pool 0 h4i).symm
    have hb_get : pool[4 * i + 1] = pool.getD (4 * i + 1) 0 :=
      (List.getD_eq_getElem pool 0 h4i1).symm
    sep_step -- if res == 0
    · -- rv = 0
      by_cases hk : pool[4 * i] = k1 ∧ pool[4 * i + 1] = k2
      · sep_run
        all_goals
          try simp only [ha] at *
          try simp only [hb] at *
          try omega
          try (simp only [poolFindIdx, ← hinv_1, hcond_1, ne_eq, not_true_eq_false, ↓reduceIte,
            ← ha_get, ← hb_get, hk.1, hk.2, and_self])
      · sep_run
        all_goals
          try rw [hcond_1]
          try simp only [ha] at *
          try simp only [hb] at *
          try omega
          try (simp only [poolFindIdx, ← hinv_1, hcond_1, ne_eq, not_true_eq_false, ↓reduceIte,
            ← ha_get, ← hb_get, hk])
    · -- rv ≠ 0
      sep_run
      simp only [poolFindIdx, ← hinv_1, hcond_1, ne_eq, not_false_eq_true, ↓reduceIte]
  · have hi_eq : i = poolLen := by omega
    rw [hi_eq] at hinv_1
    sep_run

theorem poolScan_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolScan) :
    Meets w p f ((poolScanSpec w).withCost fun x _ => 60 * x.2.1 + 30) :=
  (poolScan_meetsPriv hp).meets

theorem poolScan_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolScan) :
    MeetsPrivO w p f (poolScanSpec w) fun x _ => x.2.1 + 1 :=
  MeetsPrivO.of_meetsPriv (poolScan_meetsPriv hp) ⟨60, fun _ => by dsimp only; omega⟩

theorem poolScan_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some poolScan) :
    MeetsO w p f (poolScanSpec w) fun x _ => x.2.1 + 1 :=
  (poolScan_meetsPrivO hp).meetsO

/-! ### 4. `Q_tab` fixed-bucket (`dictBQ = 20`) operations (`O(1)` time) -/

/-- Pure specification of `qTabLookup`: returns `entry` (`idx + 1`) from `qtab[20*bkt + j]` for
the first `j < n` where `entry ≠ 0` and `pool[4*(entry-1)] = k1 ∧ pool[4*(entry-1)+1] = k2`,
or `0` if none exists. -/
def qTabFind (qtab pool : List ℕ) (bkt n k1 k2 : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | m + 1 =>
    let prev := qTabFind qtab pool bkt m k1 k2
    if prev ≠ 0 then prev
    else
      let e := qtab.getD (dictBQ * bkt + m) 0
      if e ≠ 0 ∧ pool.getD (4 * (e - 1)) 0 = k1 ∧ pool.getD (4 * (e - 1) + 1) 0 = k2 then e
      else 0

theorem qTabFind_spec (qtab pool : List ℕ) (bkt n k1 k2 : ℕ) :
    (qTabFind qtab pool bkt n k1 k2 = 0 →
      ∀ j < n, let e := qtab.getD (dictBQ * bkt + j) 0
        e = 0 ∨ ¬ (pool.getD (4 * (e - 1)) 0 = k1 ∧ pool.getD (4 * (e - 1) + 1) 0 = k2)) ∧
    (qTabFind qtab pool bkt n k1 k2 ≠ 0 →
      let e := qTabFind qtab pool bkt n k1 k2
      (∃ j < n, qtab.getD (dictBQ * bkt + j) 0 = e) ∧
      pool.getD (4 * (e - 1)) 0 = k1 ∧ pool.getD (4 * (e - 1) + 1) 0 = k2) := by
  induction n with
  | zero => simp [qTabFind]
  | succ m ih =>
    obtain ⟨h0, hne⟩ := ih
    simp only [qTabFind]
    split_ifs with h1 h2
    · refine ⟨fun h => absurd h h1, fun _ => ?_⟩
      obtain ⟨⟨j, hj, hje⟩, hk1, hk2⟩ := hne h1
      exact ⟨⟨j, by omega, hje⟩, hk1, hk2⟩
    · refine ⟨fun h => absurd h h2.1, fun _ => ⟨⟨m, by omega, rfl⟩, h2.2.1, h2.2.2⟩⟩
    · have h1' : qTabFind qtab pool bkt m k1 k2 = 0 := not_not.mp h1
      refine ⟨fun _ j hj => ?_, fun h => absurd rfl h⟩
      by_cases hjm : j = m
      · subst hjm
        by_cases he0 : qtab.getD (dictBQ * bkt + j) 0 = 0
        · exact Or.inl he0
        · exact Or.inr fun h => h2 ⟨he0, h⟩
      · exact h0 h1' j (by omega)

/-- Look up `(k1, k2)` in bucket `bkt` of `Q_tab` (`dictBQ = 20` slots). Returns `idx + 1` if found,
else `0`. Runs in `O(1)` time. -/
wram_def qTabLookup (pqtab, bkt, ppool, k1, k2) {
  base := 20 * bkt
  res := 0
  j := 0
  while j < 20 {
    if res == 0 {
      e := mem[pqtab + base + j]
      if e {
        idx := e - 1
        a := mem[ppool + 4 * idx]
        b := mem[ppool + 4 * idx + 1]
        if a == k1 {
          if b == k2 {
            res := e
          }
        }
      }
    }
    j := j + 1
  }
  return res
}

def qTabLookupSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ × ℕ × ℕ) where
  pre := fun (qtab, pool, bkt, k1, k2) args =>
    ⨆ (pqtab : ℕ) (ppool : ℕ),
      ⌜args = [pqtab, bkt, ppool, k1, k2] ∧
        dictBQ * (bkt + 1) ≤ qtab.length ∧ 20 < 2 ^ w ∧
        (∀ j < dictBQ, qtab.getD (dictBQ * bkt + j) 0 ≠ 0 →
          4 * qtab.getD (dictBQ * bkt + j) 0 ≤ pool.length)⌝ *
      Assn.list pqtab qtab * Assn.list ppool pool
  post := fun (qtab, pool, bkt, k1, k2) args v =>
    ⨆ (pqtab : ℕ) (ppool : ℕ),
      ⌜args = [pqtab, bkt, ppool, k1, k2] ∧ v = qTabFind qtab pool bkt dictBQ k1 k2⌝ *
      Assn.list pqtab qtab * Assn.list ppool pool

theorem qTabLookup_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabLookup) :
    MeetsPriv w p f ((qTabLookupSpec w).withCost fun _ _ => 1800) := by
  intro isPriv
  sep_enter ⟨qtab, pool, bkt, k1, k2⟩
  sep_words
  have hqtab_w : pqtab + qtab.length ≤ 2 ^ w :=
    hwords (List.ne_nil_of_length_pos (by unfold dictBQ at h; omega))
  have h20b_lt : 20 * bkt < 2 ^ w := by unfold dictBQ at h; omega
  sep_step -- base := 20 * bkt
  sep_step -- res := 0
  sep_step -- j := 0
  sep_while (fun q : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ =>
    (⟨[pqtab, bkt, ppool, k1, k2, 20 * bkt, q.2.1, q.1, q.2.2.1, q.2.2.2.1,
        q.2.2.2.2.1, q.2.2.2.2.2], (),
      q.1 ≤ 20 ∧ q.2.1 = qTabFind qtab pool bkt q.1 k1 k2,
      80 * (20 - q.1) + 10,
      [Assn.list pqtab qtab, Assn.list ppool pool]⟩ : OSInv Unit))
    (fun q => 20 - q.1) from (0, 0, 0, 0, 0, 0) with ⟨j, rv, ev, idxv, av, bv⟩
  · have hj : j < 20 := by omega
    have hqj : 20 * bkt + j < qtab.length := by unfold dictBQ at h; omega
    have he_get : qtab[20 * bkt + j] = qtab.getD (dictBQ * bkt + j) 0 := by
      unfold dictBQ; exact (List.getD_eq_getElem qtab 0 hqj).symm
    sep_step -- if res == 0
    · -- rv = 0
      by_cases he0 : qtab[20 * bkt + j] = 0
      · sep_run
        all_goals
          try rw [hcond_1]
          try simp only [qTabFind, ← hinv_1, hcond_1, ne_eq, not_true_eq_false, ↓reduceIte,
            ← he_get, he0, false_and]
      · have he_ne0 : qtab.getD (dictBQ * bkt + j) 0 ≠ 0 := by rw [← he_get]; exact he0
        have h4e : 4 * qtab.getD (dictBQ * bkt + j) 0 ≤ pool.length :=
          h_2 j (by unfold dictBQ; omega) he_ne0
        have hpool_w : ppool + pool.length ≤ 2 ^ w :=
          hwords_2 (List.ne_nil_of_length_pos (by omega))
        have h4idx : 4 * (qtab[20 * bkt + j] - 1) < pool.length := by rw [he_get]; omega
        have h4idx1 : 4 * (qtab[20 * bkt + j] - 1) + 1 < pool.length := by rw [he_get]; omega
        have ha_get : pool[4 * (qtab[20 * bkt + j] - 1)] = pool.getD (4 * (qtab[20 * bkt + j] - 1)) 0 :=
          (List.getD_eq_getElem pool 0 h4idx).symm
        have hb_get : pool[4 * (qtab[20 * bkt + j] - 1) + 1] =
            pool.getD (4 * (qtab[20 * bkt + j] - 1) + 1) 0 :=
          (List.getD_eq_getElem pool 0 h4idx1).symm
        by_cases hk : pool[4 * (qtab[20 * bkt + j] - 1)] = k1 ∧
            pool[4 * (qtab[20 * bkt + j] - 1) + 1] = k2
        · sep_run
          all_goals
            try simp only [he] at *
            try simp only [ha] at *
            try simp only [hb] at *
            try omega
            try (simp only [qTabFind, ← hinv_1, hcond_1, ne_eq, not_true_eq_false, ↓reduceIte,
              ← he_get, he0, not_false_eq_true, ← ha_get, ← hb_get, hk.1, hk.2, and_self])
        · sep_run
          all_goals
            try rw [hcond_1]
            try simp only [he] at *
            try simp only [ha] at *
            try simp only [hb] at *
            try omega
            try (simp only [qTabFind, ← hinv_1, hcond_1, ne_eq, not_true_eq_false, ↓reduceIte,
              ← he_get, he0, not_false_eq_true, ← ha_get, ← hb_get, hk, and_false])
    · -- rv ≠ 0
      sep_run
      simp only [qTabFind, ← hinv_1, hcond_1, ne_eq, not_false_eq_true, ↓reduceIte]
  · have hj_eq : j = 20 := by omega
    rw [hj_eq] at hinv_1
    sep_run
    exact hinv_1

theorem qTabLookup_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabLookup) :
    Meets w p f ((qTabLookupSpec w).withCost fun _ _ => 1800) :=
  (qTabLookup_meetsPriv hp).meets

theorem qTabLookup_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabLookup) :
    MeetsPrivO w p f (qTabLookupSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (qTabLookup_meetsPriv hp) ⟨1800, fun _ => by dsimp only; omega⟩

theorem qTabLookup_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabLookup) :
    MeetsO w p f (qTabLookupSpec w) fun _ _ => 1 :=
  (qTabLookup_meetsPrivO hp).meetsO

/-- Pure update for `qTabInsert`: inserts `entry` into the first `0` slot among `j < n` of bucket
`bkt` in `qtab`, returning `(qtab', inserted?)`. -/
def qTabInsAux (qtab : List ℕ) (bkt n entry : ℕ) : List ℕ × Bool :=
  match n with
  | 0 => (qtab, false)
  | m + 1 =>
    let (qt, done) := qTabInsAux qtab bkt m entry
    if done then (qt, true)
    else if qt.getD (dictBQ * bkt + m) 0 = 0 then (qt.set (dictBQ * bkt + m) entry, true)
    else (qt, false)

theorem qTabInsAux_length (qtab : List ℕ) (bkt n entry : ℕ) :
    (qTabInsAux qtab bkt n entry).1.length = qtab.length := by
  induction n with
  | zero => simp [qTabInsAux]
  | succ m ih =>
    simp only [qTabInsAux]
    split_ifs <;> simp [ih]

/-- Insert nonzero `entry` (`idx + 1`) into an empty (`0`) slot of bucket `bkt` in `Q_tab`.
Returns `1` on success, or `0` if all `20` slots are full. Runs in `O(1)` time. -/
wram_def qTabInsert (pqtab, bkt, entry) {
  base := 20 * bkt
  ok := 0
  j := 0
  while j < 20 {
    if ok == 0 {
      cur := mem[pqtab + base + j]
      if cur == 0 {
        mem[pqtab + base + j] := entry
        ok := 1
      }
    }
    j := j + 1
  }
  return ok
}

def qTabInsertSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (qtab, bkt, entry) args =>
    ⨆ (pqtab : ℕ),
      ⌜args = [pqtab, bkt, entry] ∧ dictBQ * (bkt + 1) ≤ qtab.length ∧ 20 < 2 ^ w⌝ *
      Assn.list pqtab qtab
  post := fun (qtab, bkt, entry) args v =>
    ⨆ (pqtab : ℕ),
      ⌜args = [pqtab, bkt, entry] ∧
        v = (if (qTabInsAux qtab bkt dictBQ entry).2 then 1 else 0)⌝ *
      Assn.list pqtab (qTabInsAux qtab bkt dictBQ entry).1

theorem qTabInsert_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabInsert) :
    MeetsPriv w p f ((qTabInsertSpec w).withCost fun _ _ => 1400) := by
  intro isPriv
  sep_enter ⟨qtab, bkt, entry⟩
  sep_words
  have hqtab_w : pqtab + qtab.length ≤ 2 ^ w :=
    hwords (List.ne_nil_of_length_pos (by unfold dictBQ at h; omega))
  have h20b_lt : 20 * bkt < 2 ^ w := by unfold dictBQ at h; omega
  sep_step -- base := 20 * bkt
  sep_step -- ok := 0
  sep_step -- j := 0
  sep_while (fun q : ℕ × List ℕ × ℕ × ℕ =>
    (⟨[pqtab, bkt, entry, 20 * bkt, q.2.2.1, q.1, q.2.2.2], (),
      q.1 ≤ 20 ∧ q.2.1 = (qTabInsAux qtab bkt q.1 entry).1 ∧
        q.2.2.1 = (if (qTabInsAux qtab bkt q.1 entry).2 then 1 else 0),
      60 * (20 - q.1) + 10,
      [Assn.list pqtab q.2.1]⟩ : OSInv Unit))
    (fun q => 20 - q.1) from (0, qtab, 0, 0) with ⟨j, qt, okv, curv⟩
  · have hj : j < 20 := by omega
    have hqt_len : qt.length = qtab.length := by rw [hinv_1]; exact qTabInsAux_length _ _ _ _
    have hqj : 20 * bkt + j < qt.length := by unfold dictBQ at h; omega
    have hcur_get : qt[20 * bkt + j] = qt.getD (dictBQ * bkt + j) 0 := by
      unfold dictBQ; exact (List.getD_eq_getElem qt 0 hqj).symm
    sep_step -- if ok == 0
    · -- ok = 0 => (qTabInsAux ...).2 = false
      have hdone_f : (qTabInsAux qtab bkt j entry).2 = false := by
        cases hd : (qTabInsAux qtab bkt j entry).2
        · rfl
        · simp [hd, hcond_1] at hinv_2
      by_cases hcur0 : qt[20 * bkt + j] = 0
      · sep_run
        all_goals
          try simp only [hcur] at *
          try omega
          try (simp only [qTabInsAux, hdone_f, Bool.false_eq_true, ↓reduceIte, ← hinv_1,
            ← hcur_get, hcur0]; unfold dictBQ; rfl)
          try (simp only [qTabInsAux, hdone_f, Bool.false_eq_true, ↓reduceIte, ← hinv_1,
            ← hcur_get, hcur0])
      · sep_run
        all_goals
          try rw [hcond_1]
          try simp only [hcur] at *
          try omega
          try (simp only [qTabInsAux, hdone_f, Bool.false_eq_true, ↓reduceIte, ← hinv_1,
            ← hcur_get, hcur0])
    · -- ok ≠ 0 => (qTabInsAux ...).2 = true
      have hdone_t : (qTabInsAux qtab bkt j entry).2 = true := by
        cases hd : (qTabInsAux qtab bkt j entry).2
        · simp [hd] at hinv_2; omega
        · rfl
      sep_run
      · simp only [qTabInsAux, hdone_t, ↓reduceIte, ← hinv_1]
      · simp only [qTabInsAux, hdone_t, ↓reduceIte, hinv_2]
  · have hj_eq : j = 20 := by omega
    rw [hj_eq] at hinv_1 hinv_2
    rw [hinv_1]
    sep_run
    exact hinv_2

theorem qTabInsert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabInsert) :
    Meets w p f ((qTabInsertSpec w).withCost fun _ _ => 1400) :=
  (qTabInsert_meetsPriv hp).meets

theorem qTabInsert_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabInsert) :
    MeetsPrivO w p f (qTabInsertSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (qTabInsert_meetsPriv hp) ⟨1400, fun _ => by dsimp only; omega⟩

theorem qTabInsert_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabInsert) :
    MeetsO w p f (qTabInsertSpec w) fun _ _ => 1 :=
  (qTabInsert_meetsPrivO hp).meetsO

/-- Pure update for `qTabDelete`: zeroes any slot among `j < n` of bucket `bkt` in `qtab`
equal to `entry`. -/
def qTabDelAux (qtab : List ℕ) (bkt n entry : ℕ) : List ℕ :=
  match n with
  | 0 => qtab
  | m + 1 =>
    let qt := qTabDelAux qtab bkt m entry
    if qt.getD (dictBQ * bkt + m) 0 = entry then qt.set (dictBQ * bkt + m) 0 else qt

theorem qTabDelAux_length (qtab : List ℕ) (bkt n entry : ℕ) :
    (qTabDelAux qtab bkt n entry).length = qtab.length := by
  induction n with
  | zero => simp [qTabDelAux]
  | succ m ih =>
    simp only [qTabDelAux]
    split_ifs <;> simp [ih]

/-- Remove `entry` from bucket `bkt` of `Q_tab` (sets matching slots to `0`). Runs in `O(1)` time. -/
wram_def qTabDelete (pqtab, bkt, entry) {
  base := 20 * bkt
  j := 0
  while j < 20 {
    cur := mem[pqtab + base + j]
    if cur == entry {
      mem[pqtab + base + j] := 0
    }
    j := j + 1
  }
  return 0
}

def qTabDeleteSpec (w : ℕ) : Spec (List ℕ × ℕ × ℕ) where
  pre := fun (qtab, bkt, entry) args =>
    ⨆ (pqtab : ℕ),
      ⌜args = [pqtab, bkt, entry] ∧ dictBQ * (bkt + 1) ≤ qtab.length ∧ 20 < 2 ^ w⌝ *
      Assn.list pqtab qtab
  post := fun (qtab, bkt, entry) args v =>
    ⨆ (pqtab : ℕ),
      ⌜args = [pqtab, bkt, entry] ∧ v = 0⌝ *
      Assn.list pqtab (qTabDelAux qtab bkt dictBQ entry)

theorem qTabDelete_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabDelete) :
    MeetsPriv w p f ((qTabDeleteSpec w).withCost fun _ _ => 1200) := by
  intro isPriv
  sep_enter ⟨qtab, bkt, entry⟩
  sep_words
  have hqtab_w : pqtab + qtab.length ≤ 2 ^ w :=
    hwords (List.ne_nil_of_length_pos (by unfold dictBQ at h; omega))
  have h20b_lt : 20 * bkt < 2 ^ w := by unfold dictBQ at h; omega
  sep_step -- base := 20 * bkt
  sep_step -- j := 0
  sep_while (fun q : ℕ × List ℕ × ℕ =>
    (⟨[pqtab, bkt, entry, 20 * bkt, q.1, q.2.2], (),
      q.1 ≤ 20 ∧ q.2.1 = qTabDelAux qtab bkt q.1 entry,
      50 * (20 - q.1) + 10,
      [Assn.list pqtab q.2.1]⟩ : OSInv Unit))
    (fun q => 20 - q.1) from (0, qtab, 0) with ⟨j, qt, curv⟩
  · have hj : j < 20 := by omega
    have hqt_len : qt.length = qtab.length := by rw [hinv_1]; exact qTabDelAux_length _ _ _ _
    have hqj : 20 * bkt + j < qt.length := by unfold dictBQ at h; omega
    have hcur_get : qt[20 * bkt + j] = qt.getD (dictBQ * bkt + j) 0 := by
      unfold dictBQ; exact (List.getD_eq_getElem qt 0 hqj).symm
    sep_step -- cur := mem[pqtab + base + j]
    sep_step -- if cur == entry
    · sep_run
      simp only [qTabDelAux, ← hinv_1, ← hcur_get, ← hcur, hcond_1, ↓reduceIte]
      unfold dictBQ; rfl
    · sep_run
      simp only [qTabDelAux, ← hinv_1, ← hcur_get, ← hcur, hcond_1, ↓reduceIte]
  · have hj_eq : j = 20 := by omega
    rw [hj_eq] at hinv_1
    rw [hinv_1]
    sep_run

theorem qTabDelete_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabDelete) :
    Meets w p f ((qTabDeleteSpec w).withCost fun _ _ => 1200) :=
  (qTabDelete_meetsPriv hp).meets

theorem qTabDelete_meetsPrivO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabDelete) :
    MeetsPrivO w p f (qTabDeleteSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (qTabDelete_meetsPriv hp) ⟨1200, fun _ => by dsimp only; omega⟩

theorem qTabDelete_meetsO {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some qTabDelete) :
    MeetsO w p f (qTabDeleteSpec w) fun _ _ => 1 :=
  (qTabDelete_meetsPrivO hp).meetsO

/-- Module packaging deterministic table and buffer helpers (callers before callees). -/
def dictTableMod : Module String :=
  ⟨[("dictClear", fun idx => dictClear (idx "fill")),
    ("poolScan", fun _ => poolScan),
    ("qTabLookup", fun _ => qTabLookup),
    ("qTabInsert", fun _ => qTabInsert),
    ("qTabDelete", fun _ => qTabDelete)]⟩

end Vizing.Dict
