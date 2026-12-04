module

public import Vizing.Dict.ProgDriver
public import Vizing.Dict.ModelBounds
import Mathlib.Tactic

/-!
# Dictionary representation invariants (`DictInv`)

Defines the two-layer representation invariant for the WordRAM dynamic dictionary (`ProgDriver`):

1. **`PoolInv w k ms ds`**: unconditional exactness invariant holding for **every** random tape `ω`,
   in both flat-array mode (`k < K0`) and large-`k` mode (`k ≥ K0`), whether `fallback = 0` or `1`.
   Establishes deduplication of `Pool[0 .. plen - 1]` and exact correspondence with `DictState`,
   together with preservation under `dictCreate`, `dictLookup`, `dictDelete`, `dictInsert`, and
   `dictEnum`.
2. **`BigFastInv w k st iw`**: structural, arena-disjointness, `Q_tab`, and `IdealWorker`
   correspondence invariant for `k ≥ K0` when `fallback = 0`. Implies `DictBigFindSafe`,
   `BgStepSafe`, and exact equality `dictFindFastVal = poolFindIdx` (hence unconditional lookup
   exactness in fast mode).
-/

@[expose] public section

namespace Vizing.Dict

open Finset WordRAM.Std

/-! ### 1. List, `listWriteAt`, `qTabInsAux`, `qTabDelAux`, and `Pool` helpers -/

theorem inv_getD_set_self {xs : List ℕ} {i v : ℕ} (hi : i < xs.length) :
    (xs.set i v).getD i 0 = v := by
  rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_self]

theorem inv_getD_set_ne {xs : List ℕ} {i j v : ℕ} (hne : i ≠ j) :
    (xs.set i v).getD j 0 = xs.getD j 0 := by
  by_cases hj : j < xs.length
  · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_set_ne hne,
      ← List.getD_eq_getElem _ 0 hj]
  · rw [List.getD_eq_default _ 0 (by simp; omega), List.getD_eq_default _ 0 (by omega)]

theorem inv_getD_replicate_zero (n j : ℕ) : (List.replicate n 0).getD j 0 = 0 := by
  by_cases hj : j < n
  · rw [List.getD_eq_getElem _ 0 (by simp; omega), List.getElem_replicate]
  · rw [List.getD_eq_default _ 0 (by simp; omega)]

theorem getD_listWriteAt_lt {xs ys : List ℕ} {off j : ℕ}
    (hoff : off + ys.length ≤ xs.length) (hj : j < off) :
    (listWriteAt xs off ys).getD j 0 = xs.getD j 0 := by
  unfold listWriteAt
  have h1 : j < (xs.take off).length := by simp; omega
  rw [List.getD_eq_getElem _ 0 (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_left h1, List.getElem_take,
      ← List.getD_eq_getElem _ 0 (by omega)]

theorem getD_listWriteAt_ge {xs ys : List ℕ} {off j : ℕ}
    (hoff : off + ys.length ≤ xs.length) (hj : off + ys.length ≤ j) :
    (listWriteAt xs off ys).getD j 0 = xs.getD j 0 := by
  have hlen : (listWriteAt xs off ys).length = xs.length := listWriteAt_length hoff
  by_cases hjx : j < xs.length
  · have hlt : j < (xs.take off ++ ys ++ xs.drop (off + ys.length)).length := by
      simp only [List.length_append, List.length_take, List.length_drop]; omega
    unfold listWriteAt
    have htake : (xs.take off ++ ys).length = off + ys.length := by simp; omega
    rw [List.getD_eq_getElem _ 0 hlt, List.getElem_append_right (by omega)]
    simp only [htake, List.getElem_drop,
      show off + ys.length + (j - (off + ys.length)) = j by omega,
      ← List.getD_eq_getElem _ 0 hjx]
  · rw [List.getD_eq_default _ 0 (by omega), List.getD_eq_default _ 0 (by omega)]

theorem getD_listWriteAt_mem {xs ys : List ℕ} {off j : ℕ}
    (hoff : off + ys.length ≤ xs.length) (hj1 : off ≤ j) (hj2 : j < off + ys.length) :
    (listWriteAt xs off ys).getD j 0 = ys.getD (j - off) 0 := by
  unfold listWriteAt
  have htake : (xs.take off).length = off := by simp; omega
  rw [List.getD_eq_getElem _ 0 (by simp; omega),
      List.getElem_append_left (by simp; omega),
      List.getElem_append_right (by omega)]
  have hlt_y : j - off < ys.length := by omega
  simp only [htake, List.getD_eq_getElem ys 0 hlt_y]

theorem drop_take_listWriteAt_self {xs ys : List ℕ} {off : ℕ}
    (hoff : off + ys.length ≤ xs.length) :
    ((listWriteAt xs off ys).drop off).take ys.length = ys := by
  unfold listWriteAt
  rw [List.append_assoc, List.drop_left' (by simp; omega), List.take_left]

theorem drop_take_listWriteAt_disj {xs ys : List ℕ} {off a len : ℕ}
    (hoff : off + ys.length ≤ xs.length) (hdisj : a + len ≤ off ∨ off + ys.length ≤ a) :
    ((listWriteAt xs off ys).drop a).take len = (xs.drop a).take len := by
  have hlen : (listWriteAt xs off ys).length = xs.length := listWriteAt_length hoff
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp only [List.getElem_take, List.getElem_drop]
  have hlt1 : a + i < (listWriteAt xs off ys).length := by
    simp only [List.length_take, List.length_drop, hlen] at hi1; omega
  have hlt2 : a + i < xs.length := by omega
  have hget : (listWriteAt xs off ys).getD (a + i) 0 = xs.getD (a + i) 0 := by
    rcases hdisj with h1 | h2
    · have hi_len : i < len := by simp only [List.length_take] at hi1; omega
      exact getD_listWriteAt_lt hoff (by omega)
    · exact getD_listWriteAt_ge hoff (by omega)
  rwa [List.getD_eq_getElem _ 0 hlt1, List.getD_eq_getElem _ 0 hlt2] at hget

theorem drop_take_set_disj {xs : List ℕ} {idx v a len : ℕ}
    (hdisj : idx < a ∨ a + len ≤ idx) :
    ((xs.set idx v).drop a).take len = (xs.drop a).take len := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  simp only [List.getElem_take, List.getElem_drop]
  have hi_len : i < len := by simp only [List.length_take] at hi1; omega
  have hne : idx ≠ a + i := by rcases hdisj with h1 | h2 <;> omega
  exact List.getElem_set_ne hne _

/-- Exact characterization of `qTabInsAux`: either it succeeds by writing `entry` into a unique
empty slot `j0 < n` of bucket `bkt`, or all `n` slots of bucket `bkt` are already nonzero. -/
theorem qTabInsAux_spec (qtab : List ℕ) (bkt n entry : ℕ) :
    ((qTabInsAux qtab bkt n entry).2 = true →
      ∃ j0 < n, qtab.getD (dictBQ * bkt + j0) 0 = 0 ∧
        (qTabInsAux qtab bkt n entry).1 = qtab.set (dictBQ * bkt + j0) entry) ∧
    ((qTabInsAux qtab bkt n entry).2 = false →
      (qTabInsAux qtab bkt n entry).1 = qtab ∧
      ∀ j < n, qtab.getD (dictBQ * bkt + j) 0 ≠ 0) := by
  induction n with
  | zero => simp [qTabInsAux]
  | succ m ih =>
    obtain ⟨ht, hf⟩ := ih
    simp only [qTabInsAux]
    cases hd : (qTabInsAux qtab bkt m entry).2 with
    | true =>
      obtain ⟨j0, hj0, h0, hset⟩ := ht hd
      refine ⟨fun _ => ⟨j0, by omega, h0, hset⟩, fun h => by simp at h⟩
    | false =>
      obtain ⟨heq, hnz⟩ := hf hd
      simp only [Bool.false_eq_true, ↓reduceIte, heq]
      split_ifs with h0
      · refine ⟨fun _ => ⟨m, by omega, h0, rfl⟩, fun h => by simp at h⟩
      · refine ⟨fun h => by simp at h, fun _ => ⟨rfl, fun j hj => ?_⟩⟩
        by_cases hjm : j = m
        · subst hjm; exact h0
        · exact hnz j (by omega)

/-- Exact characterization of `qTabDelAux` at every index. -/
theorem qTabDelAux_getD (qtab : List ℕ) (bkt n entry idx : ℕ) :
    (qTabDelAux qtab bkt n entry).getD idx 0 =
      if (∃ j < n, idx = dictBQ * bkt + j) ∧ qtab.getD idx 0 = entry then 0
      else qtab.getD idx 0 := by
  induction n generalizing idx with
  | zero => simp [qTabDelAux]
  | succ m ih =>
    simp only [qTabDelAux]
    set qt := qTabDelAux qtab bkt m entry
    have hqt_m : qt.getD (dictBQ * bkt + m) 0 = qtab.getD (dictBQ * bkt + m) 0 := by
      rw [ih]; split_ifs with h
      · obtain ⟨⟨j, hj, heq⟩, _⟩ := h; omega
      · rfl
    by_cases hidx_m : idx = dictBQ * bkt + m
    · subst hidx_m
      split_ifs with h1 h2 h3
      · by_cases hlt : dictBQ * bkt + m < qt.length
        · exact inv_getD_set_self hlt
        · rw [List.getD_eq_default _ 0 (by simp; omega)]
      · exfalso; exact h2 ⟨⟨m, by omega, rfl⟩, hqt_m ▸ h1⟩
      · exfalso; exact h1 (hqt_m.symm ▸ h3.2)
      · exact hqt_m
    · split_ifs with h1 h2 h3
      · rw [inv_getD_set_ne (Ne.symm hidx_m), ih]
        have hlt : ∃ j < m, idx = dictBQ * bkt + j := by
          obtain ⟨j, hj, heq⟩ := h2.1
          exact ⟨j, by omega, heq⟩
        simp only [hlt, h2.2, and_self, ↓reduceIte]
      · rw [inv_getD_set_ne (Ne.symm hidx_m), ih]
        have hnot : ¬ ((∃ j < m, idx = dictBQ * bkt + j) ∧ qtab.getD idx 0 = entry) := by
          rintro ⟨⟨j, hj, heq⟩, he⟩
          exact h2 ⟨⟨j, by omega, heq⟩, he⟩
        simp only [hnot, ↓reduceIte]
      · rw [ih]
        have hlt : ∃ j < m, idx = dictBQ * bkt + j := by
          obtain ⟨j, hj, heq⟩ := h3.1
          exact ⟨j, by omega, heq⟩
        simp only [hlt, h3.2, and_self, ↓reduceIte]
      · rw [ih]
        have hnot : ¬ ((∃ j < m, idx = dictBQ * bkt + j) ∧ qtab.getD idx 0 = entry) := by
          rintro ⟨⟨j, hj, heq⟩, he⟩
          exact h3 ⟨⟨j, by omega, heq⟩, he⟩
        simp only [hnot, ↓reduceIte]

/-- Key slots (`4*i` and `4*i + 1`) are unchanged by `poolUpdateVal`. -/
theorem poolUpdateVal_key_getD {pool : List ℕ} {e val i : ℕ} :
    (poolUpdateVal pool e val).getD (4 * i) 0 = pool.getD (4 * i) 0 ∧
    (poolUpdateVal pool e val).getD (4 * i + 1) 0 = pool.getD (4 * i + 1) 0 := by
  unfold poolUpdateVal
  exact ⟨by rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)],
         by rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]⟩

theorem poolUpdateVal_val_pres {pool : List ℕ} {e val i : ℕ} (h4e : 4 * e ≤ pool.length)
    (he : 1 ≤ e) :
    (poolUpdateVal pool e val).getD (4 * i + 2) 0 =
      (if i = e - 1 then val else pool.getD (4 * i + 2) 0) ∧
    (poolUpdateVal pool e val).getD (4 * i + 3) 0 =
      (if i = e - 1 then 1 else pool.getD (4 * i + 3) 0) := by
  unfold poolUpdateVal
  constructor
  · by_cases hi : i = e - 1
    · subst hi
      rw [inv_getD_set_ne (by omega), inv_getD_set_self (by omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]; simp [hi]
  · by_cases hi : i = e - 1
    · subst hi
      rw [inv_getD_set_self (by simp; omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)]; simp [hi]

theorem poolWriteNew_getD {pool : List ℕ} {plen k1 k2 val i : ℕ}
    (h4 : 4 * (plen + 1) ≤ pool.length) :
    (poolWriteNew pool plen k1 k2 val).getD (4 * i) 0 =
      (if i = plen then k1 else pool.getD (4 * i) 0) ∧
    (poolWriteNew pool plen k1 k2 val).getD (4 * i + 1) 0 =
      (if i = plen then k2 else pool.getD (4 * i + 1) 0) ∧
    (poolWriteNew pool plen k1 k2 val).getD (4 * i + 2) 0 =
      (if i = plen then val else pool.getD (4 * i + 2) 0) ∧
    (poolWriteNew pool plen k1 k2 val).getD (4 * i + 3) 0 =
      (if i = plen then 1 else pool.getD (4 * i + 3) 0) := by
  unfold poolWriteNew
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hi : i = plen
    · subst hi
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_self (by omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega)]; simp [hi]
  · by_cases hi : i = plen
    · subst hi
      rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_self (by simp; omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega)]; simp [hi]
  · by_cases hi : i = plen
    · subst hi
      rw [inv_getD_set_ne (by omega), inv_getD_set_self (by simp; omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega)]; simp [hi]
  · by_cases hi : i = plen
    · subst hi
      rw [inv_getD_set_self (by simp; omega)]; simp
    · rw [inv_getD_set_ne (by omega), inv_getD_set_ne (by omega), inv_getD_set_ne (by omega),
          inv_getD_set_ne (by omega)]; simp [hi]

theorem poolFindIdx_congr {p1 p2 : List ℕ} {n k1 k2 : ℕ}
    (h : ∀ i < n, p1.getD (4 * i) 0 = p2.getD (4 * i) 0 ∧
                  p1.getD (4 * i + 1) 0 = p2.getD (4 * i + 1) 0) :
    poolFindIdx p1 n k1 k2 = poolFindIdx p2 n k1 k2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [poolFindIdx]
    have hprev := ih (fun i hi => h i (by omega))
    have hm := h m (by omega)
    rw [hprev, hm.1, hm.2]

theorem poolFindIdx_unique {pool : List ℕ} {n e k1 k2 : ℕ}
    (hnodup : ∀ i j, i < j → j < n →
      (pool.getD (4 * i) 0, pool.getD (4 * i + 1) 0) ≠
      (pool.getD (4 * j) 0, pool.getD (4 * j + 1) 0))
    (he1 : 1 ≤ e) (hen : e ≤ n)
    (hk1 : pool.getD (4 * (e - 1)) 0 = k1) (hk2 : pool.getD (4 * (e - 1) + 1) 0 = k2) :
    poolFindIdx pool n k1 k2 = e := by
  have ⟨h0, hne⟩ := poolFindIdx_spec pool n k1 k2
  by_cases hf : poolFindIdx pool n k1 k2 = 0
  · exact absurd ⟨hk1, hk2⟩ (h0 hf (e - 1) (by omega))
  · obtain ⟨hlt, hk1', hk2'⟩ := hne hf
    by_contra hneq
    have hne_idx : poolFindIdx pool n k1 k2 - 1 ≠ e - 1 := by omega
    rcases lt_or_gt_of_ne hne_idx with hlt' | hgt'
    · exact hnodup _ _ hlt' (by omega) (Prod.ext (hk1'.trans hk1.symm) (hk2'.trans hk2.symm))
    · exact hnodup _ _ hgt' hlt (Prod.ext (hk1.trans hk1'.symm) (hk2.trans hk2'.symm))

/-! ### 2. `PoolInv`: unconditional exactness for every random tape `ω` -/

/-- Shape compatibility of a `DictMemState` with capacity parameter `k`. -/
def DictMemState.ShapeOk (k : ℕ) : DictMemState → Prop
  | .small _ => k < K0
  | .big st => K0 ≤ k ∧ st.hdr.getD HDR_S 0 = dictS k

/-- Unconditional representation invariant linking a `DictMemState` to a mathematical `DictState`.
Holds for both `k < K0` and `k ≥ K0` and for both `fallback = 0` and `fallback ≠ 0`. -/
structure PoolInv (w k : ℕ) (ms : DictMemState) (ds : DictState) : Prop where
  hk1 : 1 ≤ k
  hmem_w : dictMemSize k < 2 ^ w
  hwf : ms.WF k
  hK : ms.hdr.getD HDR_K 0 = k
  hMode : ms.hdr.getD HDR_MODE 0 = if k < K0 then 0 else 1
  hPlen : ms.hdr.getD HDR_POOLLEN 0 ≤ k
  hShape : ms.ShapeOk k
  hNodup : ∀ i j, i < j → j < ms.hdr.getD HDR_POOLLEN 0 →
    (ms.pool.getD (4 * i) 0, ms.pool.getD (4 * i + 1) 0) ≠
    (ms.pool.getD (4 * j) 0, ms.pool.getD (4 * j + 1) 0)
  hMap : ∀ k1 k2,
    ds (k1, k2) =
      let e := poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2
      if e = 0 ∨ ms.pool.getD (4 * (e - 1) + 3) 0 = 0 then none
      else some (ms.pool.getD (4 * (e - 1) + 2) 0)

theorem PoolInv.pool_length {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) : ms.pool.length = 4 * k := by
  cases ms with
  | small st => exact h.hwf.2.2.1
  | big st => exact h.hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem PoolInv.of_postCreate {w k bWord : ℕ} {ms : DictMemState}
    (hk1 : 1 ≤ k) (hmem_w : dictMemSize k < 2 ^ w)
    (hcr : DictPostCreate w k bWord ms) :
    PoolInv w k ms DictState.empty := by
  cases ms with
  | small st =>
    obtain ⟨hk, hwf, hK, _, hMode, _, hPlen, _⟩ := hcr
    refine ⟨hk1, hmem_w, ⟨hk, hwf⟩, hK, ?_, ?_, hk, ?_, fun k1 k2 => ?_⟩
    · dsimp only [DictMemState.hdr]; rw [hMode]; simp [hk]
    · dsimp only [DictMemState.hdr]; omega
    · intro i j _ hj; dsimp only [DictMemState.hdr] at hj; omega
    · dsimp only [DictMemState.hdr]; rw [hPlen]; simp [DictState.empty, poolFindIdx]
  | big st =>
    obtain ⟨hk, hbc⟩ := hcr
    obtain ⟨hwf, hK, _, hMode, _, hPlen, _, hS, _⟩ := hbc
    have hnot : ¬ k < K0 := by omega
    refine ⟨hk1, hmem_w, ⟨hk, hwf⟩, hK, ?_, ?_, ⟨hk, hS⟩, ?_, fun k1 k2 => ?_⟩
    · dsimp only [DictMemState.hdr]; rw [hMode]; simp [hnot]
    · dsimp only [DictMemState.hdr]; omega
    · intro i j _ hj; dsimp only [DictMemState.hdr] at hj; omega
    · dsimp only [DictMemState.hdr]; rw [hPlen]; simp [DictState.empty, poolFindIdx]

/-- When `dictFindEntryVal` agrees with `poolFindIdx`, `dictLookupRes` returns the exact value
of `ds (k1, k2)`. -/
theorem PoolInv.lookup_correct {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) (k1 k2 out0 : ℕ)
    (hfind : dictFindEntryVal ms k1 k2 = poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2) :
    dictLookupRes ms k1 k2 out0 =
      match ds (k1, k2) with
      | none => (0, out0)
      | some v => (1, v) := by
  unfold dictLookupRes
  rw [hfind, h.hMap k1 k2]
  dsimp only
  split_ifs with h1 h2 <;> simp_all

/-- Updating only `scr` in big mode preserves `PoolInv`. -/
theorem PoolInv.with_scr {w k : ℕ} {st : DictBigState} {ds : DictState}
    (h : PoolInv w k (.big st) ds) {scr' : List ℕ} (hscr : scr'.length = 815) :
    PoolInv w k (.big { st with scr := scr' }) ds := by
  rcases h.hwf.2 with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, _,
    w13, w14, w15, w16, w17, w18, w19, w20, w21⟩
  exact ⟨h.hk1, h.hmem_w,
    ⟨h.hwf.1, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, hscr,
      w13, w14, w15, w16, w17, w18, w19, w20, w21⟩,
    h.hK, h.hMode, h.hPlen, h.hShape, h.hNodup, h.hMap⟩

/-- `dictDelete` preserves `PoolInv` and implements `DictOp.delete`. -/
theorem PoolInv.delete_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) (k1 k2 : ℕ)
    (hfind : dictFindEntryVal ms k1 k2 = poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2)
    (hwf' : ms'.WF k)
    (hpost : match ms, ms' with
      | .small st, .small st' => st' = { st with pool := dictDeletePool (.small st) k1 k2 }
      | .big st, .big st' => ∃ scr', scr'.length = 815 ∧
          st' = { st with pool := dictDeletePool (.big st) k1 k2, scr := scr' }
      | _, _ => False) :
    PoolInv w k ms' (DictOp.delete k1 k2 |>.eval ds).1 := by
  have hpool_len := h.pool_length
  have hhdr_eq : ms'.hdr = ms.hdr := by
    cases ms <;> cases ms' <;> simp at hpost
    · rw [hpost]; rfl
    · obtain ⟨_, _, rfl⟩ := hpost; rfl
  have hpool_eq : ms'.pool = dictDeletePool ms k1 k2 := by
    cases ms <;> cases ms' <;> simp at hpost
    · rw [hpost]; rfl
    · obtain ⟨_, _, rfl⟩ := hpost; rfl
  set e0 := poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2
  have he0_le : e0 ≤ ms.hdr.getD HDR_POOLLEN 0 := poolFindIdx_le _ _ _ _
  have hkeys_same : ∀ i, ms'.pool.getD (4 * i) 0 = ms.pool.getD (4 * i) 0 ∧
      ms'.pool.getD (4 * i + 1) 0 = ms.pool.getD (4 * i + 1) 0 := by
    intro i
    rw [hpool_eq]; unfold dictDeletePool; dsimp only; rw [hfind]
    split_ifs
    · exact ⟨rfl, rfl⟩
    · exact ⟨inv_getD_set_ne (by omega), inv_getD_set_ne (by omega)⟩
  have hvals_same : ∀ i, ms'.pool.getD (4 * i + 2) 0 = ms.pool.getD (4 * i + 2) 0 := by
    intro i
    rw [hpool_eq]; unfold dictDeletePool; dsimp only; rw [hfind]
    split_ifs
    · rfl
    · exact inv_getD_set_ne (by omega)
  have hfind_same : ∀ a b,
      poolFindIdx ms'.pool (ms'.hdr.getD HDR_POOLLEN 0) a b =
      poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b := fun a b => by
    rw [hhdr_eq]; exact poolFindIdx_congr (fun i _ => hkeys_same i)
  refine ⟨h.hk1, h.hmem_w, hwf', by rw [hhdr_eq]; exact h.hK,
    by rw [hhdr_eq]; exact h.hMode, by rw [hhdr_eq]; exact h.hPlen, ?_, ?_, ?_⟩
  · cases ms <;> cases ms' <;> simp at hpost
    · exact h.hShape
    · obtain ⟨_, _, rfl⟩ := hpost; exact h.hShape
  · intro i j hij hj
    rw [hhdr_eq] at hj
    rw [(hkeys_same i).1, (hkeys_same i).2, (hkeys_same j).1, (hkeys_same j).2]
    exact h.hNodup i j hij hj
  · intro a b
    simp only [DictOp.eval, hfind_same]
    rw [h.hMap a b]
    set ea := poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b
    by_cases hab : (a, b) = (k1, k2)
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      simp only [↓reduceIte]
      have hea_eq : ea = e0 := rfl
      rw [hea_eq]
      by_cases he0 : e0 = 0
      · simp [he0]
      · have hpres0 : ms'.pool.getD (4 * (e0 - 1) + 3) 0 = 0 := by
          rw [hpool_eq]; unfold dictDeletePool; dsimp only; rw [hfind]
          simp only [he0, ↓reduceIte]
          exact inv_getD_set_self (by have := h.hPlen; omega)
        rw [hpres0]; simp
    · simp only [hab, ↓reduceIte]
      by_cases hea0 : ea = 0
      · simp [hea0]
      · have hne_e : ea ≠ e0 := by
          intro heq
          have ⟨_, hk1', hk2'⟩ := (poolFindIdx_spec ms.pool _ a b).2 hea0
          have ⟨_, hk1'', hk2''⟩ := (poolFindIdx_spec ms.pool _ k1 k2).2 (heq ▸ hea0)
          rw [show poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b = ea from rfl] at hk1' hk2'
          rw [show poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 = e0 from rfl, ← heq] at hk1'' hk2''
          exact hab (Prod.ext (hk1'.symm.trans hk1'') (hk2'.symm.trans hk2''))
        have hpres : ms'.pool.getD (4 * (ea - 1) + 3) 0 = ms.pool.getD (4 * (ea - 1) + 3) 0 := by
          rw [hpool_eq]; unfold dictDeletePool; dsimp only; rw [hfind]
          split_ifs with he0
          · rfl
          · exact inv_getD_set_ne (by omega)
        rw [hpres, hvals_same (ea - 1)]

/-- Updating an existing key `e ≠ 0` preserves `PoolInv` and implements `DictOp.insert`. -/
theorem PoolInv.insert_update_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) (k1 k2 val : ℕ)
    (he : poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 ≠ 0)
    (hwf' : ms'.WF k) (hhdr' : ms'.hdr = ms.hdr)
    (hpool' : ms'.pool = poolUpdateVal ms.pool (poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2) val)
    (hshape' : ms'.ShapeOk k) :
    PoolInv w k ms' (DictOp.insert k1 k2 val |>.eval ds).1 := by
  set e0 := poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2
  have hpool_len := h.pool_length
  have he0_le : e0 ≤ ms.hdr.getD HDR_POOLLEN 0 := poolFindIdx_le _ _ _ _
  have h4e0 : 4 * e0 ≤ ms.pool.length := by have := h.hPlen; omega
  have hkeys : ∀ i, ms'.pool.getD (4 * i) 0 = ms.pool.getD (4 * i) 0 ∧
      ms'.pool.getD (4 * i + 1) 0 = ms.pool.getD (4 * i + 1) 0 := fun i => by
    rw [hpool']; exact poolUpdateVal_key_getD
  have hfind_same : ∀ a b,
      poolFindIdx ms'.pool (ms'.hdr.getD HDR_POOLLEN 0) a b =
      poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b := fun a b => by
    rw [hhdr']; exact poolFindIdx_congr (fun i _ => hkeys i)
  refine ⟨h.hk1, h.hmem_w, hwf', by rw [hhdr']; exact h.hK,
    by rw [hhdr']; exact h.hMode, by rw [hhdr']; exact h.hPlen, hshape', ?_, ?_⟩
  · intro i j hij hj
    rw [hhdr'] at hj
    rw [(hkeys i).1, (hkeys i).2, (hkeys j).1, (hkeys j).2]
    exact h.hNodup i j hij hj
  · intro a b
    simp only [DictOp.eval, hfind_same]
    rw [h.hMap a b]
    set ea := poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b
    have hvp := poolUpdateVal_val_pres (pool := ms.pool) (e := e0) (val := val) (i := ea - 1)
      h4e0 (by omega)
    rw [← hpool'] at hvp
    by_cases hab : (a, b) = (k1, k2)
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      have hea_eq : ea = e0 := rfl
      rw [hea_eq] at hvp ⊢
      simp only [↓reduceIte] at hvp ⊢
      rw [hvp.1, hvp.2]
      simp [he]
    · simp only [hab, ↓reduceIte]
      by_cases hea0 : ea = 0
      · simp [hea0]
      · have hne_e : ea ≠ e0 := by
          intro heq
          have ⟨_, hk1', hk2'⟩ := (poolFindIdx_spec ms.pool _ a b).2 hea0
          have ⟨_, hk1'', hk2''⟩ := (poolFindIdx_spec ms.pool _ k1 k2).2 he
          rw [show poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) a b = ea from rfl] at hk1' hk2'
          rw [show poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 = e0 from rfl, ← heq] at hk1'' hk2''
          exact hab (Prod.ext (hk1'.symm.trans hk1'') (hk2'.symm.trans hk2''))
        have hne1 : ea - 1 ≠ e0 - 1 := by omega
        simp only [hne1, ↓reduceIte] at hvp
        rw [hvp.1, hvp.2]

/-- Appending a brand-new key (`e = 0`, `plen < k`) preserves `PoolInv` and implements
`DictOp.insert`. Works even after subsequent `bgStep`s that leave `pool` and `HDR_POOLLEN`
unchanged. -/
theorem PoolInv.insert_new_preserves {w k : ℕ} {ms ms' : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) (k1 k2 val : ℕ)
    (he0 : poolFindIdx ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 = 0)
    (hplen_lt : ms.hdr.getD HDR_POOLLEN 0 < k)
    (hwf' : ms'.WF k)
    (hK' : ms'.hdr.getD HDR_K 0 = k)
    (hMode' : ms'.hdr.getD HDR_MODE 0 = if k < K0 then 0 else 1)
    (hPlen' : ms'.hdr.getD HDR_POOLLEN 0 = ms.hdr.getD HDR_POOLLEN 0 + 1)
    (hpool' : ms'.pool = poolWriteNew ms.pool (ms.hdr.getD HDR_POOLLEN 0) k1 k2 val)
    (hshape' : ms'.ShapeOk k) :
    PoolInv w k ms' (DictOp.insert k1 k2 val |>.eval ds).1 := by
  set plen := ms.hdr.getD HDR_POOLLEN 0
  have hpool_len := h.pool_length
  have h4 : 4 * (plen + 1) ≤ ms.pool.length := by omega
  have hwn : ∀ i,
      ms'.pool.getD (4 * i) 0 = (if i = plen then k1 else ms.pool.getD (4 * i) 0) ∧
      ms'.pool.getD (4 * i + 1) 0 = (if i = plen then k2 else ms.pool.getD (4 * i + 1) 0) ∧
      ms'.pool.getD (4 * i + 2) 0 = (if i = plen then val else ms.pool.getD (4 * i + 2) 0) ∧
      ms'.pool.getD (4 * i + 3) 0 = (if i = plen then 1 else ms.pool.getD (4 * i + 3) 0) :=
    fun i => hpool' ▸ poolWriteNew_getD h4
  have hnot_prev : ∀ i < plen, ¬ (ms.pool.getD (4 * i) 0 = k1 ∧ ms.pool.getD (4 * i + 1) 0 = k2) :=
    (poolFindIdx_spec ms.pool plen k1 k2).1 he0
  have hfind_prev : ∀ a b, poolFindIdx ms'.pool plen a b = poolFindIdx ms.pool plen a b :=
    fun a b => poolFindIdx_congr fun i hi => by
      have hne : i ≠ plen := by omega
      exact ⟨by rw [(hwn i).1]; simp [hne], by rw [(hwn i).2.1]; simp [hne]⟩
  refine ⟨h.hk1, h.hmem_w, hwf', hK', hMode', by omega, hshape', ?_, ?_⟩
  · intro i j hij hj
    rw [hPlen'] at hj
    have hne_i : i ≠ plen := by omega
    rw [(hwn i).1, (hwn i).2.1]
    simp only [hne_i, ↓reduceIte]
    by_cases hjp : j = plen
    · subst hjp
      rw [(hwn plen).1, (hwn plen).2.1]
      simp only [↓reduceIte]
      intro heq
      exact hnot_prev i (by omega) ⟨(Prod.mk.inj heq).1, (Prod.mk.inj heq).2⟩
    · rw [(hwn j).1, (hwn j).2.1]
      simp only [hjp, ↓reduceIte]
      exact h.hNodup i j hij (by omega)
  · intro a b
    simp only [DictOp.eval, hPlen', poolFindIdx, hfind_prev]
    rw [h.hMap a b]
    have hwn_p := hwn plen
    simp only [↓reduceIte] at hwn_p
    by_cases hab : (a, b) = (k1, k2)
    · rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
      simp only [↓reduceIte, he0, ne_eq, not_true_eq_false, hwn_p.1, hwn_p.2.1, and_self]
      have hsub : plen + 1 - 1 = plen := by omega
      rw [hsub, hwn_p.2.2.1, hwn_p.2.2.2]
      simp
    · simp only [hab, ↓reduceIte, hwn_p.1, hwn_p.2.1]
      have hne_ab : ¬ (k1 = a ∧ k2 = b) := fun ⟨h1, h2⟩ => hab (Prod.ext h1.symm h2.symm)
      simp only [hne_ab, ↓reduceIte]
      set ea := poolFindIdx ms.pool plen a b
      by_cases hea0 : ea = 0
      · simp [hea0]
      · have hea_le : ea ≤ plen := poolFindIdx_le _ _ _ _
        have hne1 : ea - 1 ≠ plen := by omega
        have hwn_ea := hwn (ea - 1)
        simp only [hne1, ↓reduceIte] at hwn_ea
        simp only [hea0, ne_eq, not_false_eq_true, ↓reduceIte, hwn_ea.2.2.1, hwn_ea.2.2.2]

/-- Exactness of `dictEnum`: `poolLiveEntries` returns the exact set of live `(k1, k2, v)` entries
of `ds`, with pairwise distinct keys. -/
theorem PoolInv.enum_correct {w k : ℕ} {ms : DictMemState} {ds : DictState}
    (h : PoolInv w k ms ds) :
    let es := poolLiveEntries ms.pool (ms.hdr.getD HDR_POOLLEN 0)
    (es.map fun t => (t.1, t.2.1)).Nodup ∧
    ∀ k1 k2 v, (k1, k2, v) ∈ es ↔ ds (k1, k2) = some v := by
  set plen := ms.hdr.getD HDR_POOLLEN 0
  have hmem_aux : ∀ n ≤ plen, ∀ k1 k2 v,
      (k1, k2, v) ∈ poolLiveEntries ms.pool n ↔
        ∃ i < n, ms.pool.getD (4 * i) 0 = k1 ∧ ms.pool.getD (4 * i + 1) 0 = k2 ∧
          ms.pool.getD (4 * i + 2) 0 = v ∧ ms.pool.getD (4 * i + 3) 0 ≠ 0 := by
    intro n
    induction n with
    | zero => intro _ k1 k2 v; simp [poolLiveEntries]
    | succ m ih =>
      intro hm k1 k2 v
      simp only [poolLiveEntries]
      split_ifs with hpres
      · rw [List.mem_append, List.mem_singleton, ih (by omega)]
        constructor
        · rintro (⟨i, hi, rest⟩ | heq)
          · exact ⟨i, by omega, rest⟩
          · rcases Prod.mk.inj heq with ⟨h1, h23⟩
            rcases Prod.mk.inj h23 with ⟨h2, h3⟩
            exact ⟨m, by omega, h1.symm, h2.symm, h3.symm, hpres⟩
        · rintro ⟨i, hi, h1, h2, h3, hp⟩
          by_cases him : i = m
          · subst him; exact Or.inr (by rw [h1, h2, h3])
          · exact Or.inl ⟨i, by omega, h1, h2, h3, hp⟩
      · rw [ih (by omega)]
        constructor
        · rintro ⟨i, hi, rest⟩; exact ⟨i, by omega, rest⟩
        · rintro ⟨i, hi, h1, h2, h3, hp⟩
          have him : i ≠ m := fun heq => hpres (heq ▸ hp)
          exact ⟨i, by omega, h1, h2, h3, hp⟩
  have hnodup_aux : ∀ n ≤ plen,
      ((poolLiveEntries ms.pool n).map fun t => (t.1, t.2.1)).Nodup := by
    intro n
    induction n with
    | zero => intro _; simp [poolLiveEntries]
    | succ m ih =>
      intro hm
      simp only [poolLiveEntries]
      split_ifs with hpres
      · rw [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
        refine ⟨ih (by omega), List.nodup_singleton _, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        simp only [List.mem_map] at hx
        obtain ⟨⟨a, b, c⟩, hmem, rfl⟩ := hx
        obtain ⟨i, hi, h1, h2, _, _⟩ := (hmem_aux m (by omega) a b c).mp hmem
        intro heq
        exact h.hNodup i m hi hm (by rw [h1, h2]; exact heq)
      · exact ih (by omega)
  refine ⟨hnodup_aux plen le_rfl, fun k1 k2 v => ?_⟩
  rw [hmem_aux plen le_rfl, h.hMap k1 k2]
  dsimp only
  constructor
  · rintro ⟨i, hi, h1, h2, h3, hp⟩
    have heq : poolFindIdx ms.pool plen k1 k2 = i + 1 :=
      poolFindIdx_unique h.hNodup (by omega) (by omega) h1 h2
    rw [heq]
    simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, false_or, hp, ↓reduceIte, h3]
  · intro hds
    split_ifs at hds with hnone
    push Not at hnone
    obtain ⟨he_ne, hp_ne⟩ := hnone
    have ⟨hlt, hk1, hk2⟩ := (poolFindIdx_spec ms.pool plen k1 k2).2 he_ne
    have hv : ms.pool.getD (4 * (poolFindIdx ms.pool plen k1 k2 - 1) + 2) 0 = v :=
      Option.some.inj hds
    exact ⟨poolFindIdx ms.pool plen k1 k2 - 1, hlt, hk1, hk2, hv, hp_ne⟩

/-! ### 3. `BigFastInv`: fast-path safety, lookup completeness, and `IdealWorker` simulation -/

/-- `k1` of 1-based pool entry `e`. -/
def poolEntryK1 (pool : List ℕ) (e : ℕ) : ℕ := pool.getD (4 * (e - 1)) 0

/-- `k2` of 1-based pool entry `e`. -/
def poolEntryK2 (pool : List ℕ) (e : ℕ) : ℕ := pool.getD (4 * (e - 1) + 1) 0

/-- Top-level bucket `h(e)` of 1-based pool entry `e`. -/
def poolEntryBucketH (st : DictBigState) (e : ℕ) : ℕ :=
  evalKeyBucketH st (poolEntryK1 st.pool e) (poolEntryK2 st.pool e)

/-- Overflow-table bucket `h_Q(e)` of 1-based pool entry `e`. -/
def poolEntryBucketQ (st : DictBigState) (e : ℕ) : ℕ :=
  evalKeyBucketQ st (poolEntryK1 st.pool e) (poolEntryK2 st.pool e)

/-- Secondary-table slot `((g1 * z(e) + g2) % P) % (4 * cap^2)` of 1-based pool entry `e`. -/
def poolEntrySecSlot (st : DictBigState) (g1 g2 : List ℕ) (cap e : ℕ) : ℕ :=
  let bk := st.hdr.getD HDR_BK 0
  secSlotVal (Nat.ofDigits (2 ^ bk) st.ps) (Nat.ofDigits (2 ^ bk) g1)
    (Nat.ofDigits (2 ^ bk) g2) (poolEntryZ st.hdr st.a1s st.a2s st.pool e) cap

/-- All 1-based pool entries `1 ≤ e ≤ plen` hashing to bucket `b`, in strictly decreasing order
(matching the prepend order of `Meta[b].listHead` / `PoolNext`). -/
def bucketEntries (st : DictBigState) (b : ℕ) : List ℕ :=
  ((List.range (st.hdr.getD HDR_POOLLEN 0)).reverse.map (· + 1)).filter
    fun e => decide (poolEntryBucketH st e = b)

theorem mem_bucketEntries {st : DictBigState} {b e : ℕ} :
    e ∈ bucketEntries st b ↔
      1 ≤ e ∧ e ≤ st.hdr.getD HDR_POOLLEN 0 ∧ poolEntryBucketH st e = b := by
  simp only [bucketEntries, List.mem_filter, List.mem_map, List.mem_reverse, List.mem_range,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hb⟩; exact ⟨by omega, by omega, hb⟩
  · rintro ⟨h1, h2, hb⟩; exact ⟨⟨e - 1, by omega, by omega⟩, hb⟩

theorem bucketEntries_nodup (st : DictBigState) (b : ℕ) : (bucketEntries st b).Nodup := by
  unfold bucketEntries
  refine List.Nodup.filter _ (List.Nodup.map (fun _ _ h => by omega) ?_)
  exact List.nodup_reverse.mpr List.nodup_range

theorem bucketEntries_sum_length {k : ℕ} {st : DictBigState}
    (hlk : st.hdr.getD HDR_LOGK 0 = dictLogK k) :
    ∑ b ∈ Finset.range (dictS k), (bucketEntries st b).length =
      st.hdr.getD HDR_POOLLEN 0 := by
  set L := (List.range (st.hdr.getD HDR_POOLLEN 0)).reverse.map (· + 1)
  have hlen : L.length = st.hdr.getD HDR_POOLLEN 0 := by simp [L]
  have hlt : ∀ e ∈ L, poolEntryBucketH st e < dictS k := by
    intro e _
    unfold poolEntryBucketH evalKeyBucketH dictS
    rw [hlk]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hsum : ∀ (xs : List ℕ), (∀ e ∈ xs, poolEntryBucketH st e < dictS k) →
      ∑ b ∈ Finset.range (dictS k), (xs.filter fun e => decide (poolEntryBucketH st e = b)).length =
        xs.length := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x rest ih =>
      intro hxs
      have hx : poolEntryBucketH st x < dictS k := hxs x (by simp)
      have hrest := ih (fun e he => hxs e (by simp [he]))
      simp only [List.filter_cons, List.length_cons]
      have hsplit : ∀ b ∈ Finset.range (dictS k),
          (if decide (poolEntryBucketH st x = b) = true then
            x :: rest.filter (fun e => decide (poolEntryBucketH st e = b))
           else rest.filter (fun e => decide (poolEntryBucketH st e = b))).length =
          (rest.filter (fun e => decide (poolEntryBucketH st e = b))).length +
            if b = poolEntryBucketH st x then 1 else 0 := by
        intro b _
        by_cases hbx : b = poolEntryBucketH st x
        · subst hbx; simp
        · have hne : poolEntryBucketH st x ≠ b := Ne.symm hbx
          simp [hne, hbx]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, hrest,
          Finset.sum_ite_eq' (Finset.range (dictS k)) (poolEntryBucketH st x)]
      simp [Finset.mem_range.mpr hx]
  simpa [bucketEntries, L, hlen] using hsum L hlt

/-- Exact singly-linked chain invariant in `poolNext`: starting at `head`, following
`e ↦ poolNext.getD (e - 1) 0` traverses `es` and terminates at `0`. -/
def IsChain (pn : List ℕ) : ℕ → List ℕ → Prop
  | 0, [] => True
  | e, x :: xs => e = x ∧ e ≠ 0 ∧ IsChain pn (pn.getD (e - 1) 0) xs
  | _, _ => False

theorem IsChain.cons_set {pn : List ℕ} {head e : ℕ} {xs : List ℕ}
    (hc : IsChain pn head xs) (he1 : 1 ≤ e) (he_len : e ≤ pn.length)
    (hnot : e ∉ xs) :
    IsChain (pn.set (e - 1) head) e (e :: xs) := by
  have hpres : ∀ h ys, IsChain pn h ys → e ∉ ys → IsChain (pn.set (e - 1) head) h ys := by
    intro h ys
    induction ys generalizing h with
    | nil =>
      cases h with
      | zero => intro _ _; trivial
      | succ _ => intro hc' _; exact hc'
    | cons y rest ih =>
      intro hc' hnot'
      cases h with
      | zero => exact False.elim (by simp [IsChain] at hc')
      | succ m =>
        obtain ⟨rfl, _, htail⟩ := hc'
        have hne : e - 1 ≠ m + 1 - 1 := by
          intro heq
          have hem : e = m + 1 := by omega
          exact hnot' (hem ▸ List.mem_cons_self)
        refine ⟨rfl, Nat.succ_ne_zero m, ?_⟩
        rw [inv_getD_set_ne hne]
        exact ih _ htail (fun hm => hnot' (List.mem_cons_of_mem _ hm))
  cases e with
  | zero => omega
  | succ m =>
    refine ⟨rfl, Nat.succ_ne_zero m, ?_⟩
    rw [inv_getD_set_self (by omega)]
    exact hpres head xs hc hnot

theorem IsChain.head_of_cons {pn : List ℕ} {head x : ℕ} {xs : List ℕ}
    (hc : IsChain pn head (x :: xs)) :
    head = x ∧ 1 ≤ head ∧ IsChain pn (pn.getD (head - 1) 0) xs := by
  cases head with
  | zero => simp [IsChain] at hc
  | succ m =>
    obtain ⟨rfl, _, htail⟩ := hc
    exact ⟨rfl, by omega, htail⟩

theorem IsChain.drop_eq {pn : List ℕ} :
    ∀ {head : ℕ} {xs : List ℕ} (pos : ℕ), IsChain pn head xs →
      ∃ cur, IsChain pn cur (xs.drop pos) := by
  intro head xs pos
  induction pos generalizing head xs with
  | zero => intro hc; exact ⟨head, hc⟩
  | succ p ih =>
    intro hc
    cases xs with
    | nil =>
      cases head with
      | zero => exact ⟨0, trivial⟩
      | succ _ => exact False.elim hc
    | cons x rest =>
      obtain ⟨_, _, htail⟩ := hc.head_of_cons
      simpa using ih htail

/-- Active snapshot of bucket `b`: all entries except the `pending` newest ones. -/
def activeSnap (st : DictBigState) (b : ℕ) : List ℕ :=
  (bucketEntries st b).drop (st.marr.getD (META_STRIDE * b + 5) 0)

/-- Entries of bucket `b` currently installed in `S_b`. -/
def installedEntries (st : DictBigState) (b : ℕ) : List ℕ :=
  (bucketEntries st b).drop ((bucketEntries st b).length - st.marr.getD (META_STRIDE * b) 0)

/-- Exact predicate characterizing entries currently residing in `Q_tab`. -/
def inActiveQ (st : DictBigState) (e : ℕ) : Prop :=
  let b := poolEntryBucketH st e
  let pend := st.marr.getD (META_STRIDE * b + 5) 0
  let ws := st.hdr.getD HDR_WSTATE 0
  e ∈ (bucketEntries st b).take pend ∨
  (st.hdr.getD HDR_WBKT 0 = b ∧
    (((ws = 1 ∨ ws = 2 ∨ ws = 3 ∨ ws = 4) ∧
      e ∈ ((bucketEntries st b).drop pend).take (st.hdr.getD HDR_WBATCH 0)) ∨
     (ws = 5 ∧ e ∈ (st.wBuf.take (st.hdr.getD HDR_WBATCH 0)).drop (st.hdr.getD HDR_WPOS 0))))

/-- Two half-open arena slices `[p1, p1 + len1)` and `[p2, p2 + len2)` are disjoint. -/
def SliceDisj (p1 len1 p2 len2 : ℕ) : Prop :=
  p1 + len1 ≤ p2 ∨ p2 + len2 ≤ p1

theorem SliceDisj.symm {p1 l1 p2 l2 : ℕ} (h : SliceDisj p1 l1 p2 l2) : SliceDisj p2 l2 p1 l1 :=
  Or.symm h

theorem SliceDisj.ne {p1 l1 p2 l2 j1 j2 : ℕ} (h : SliceDisj p1 l1 p2 l2)
    (h1 : j1 < l1) (h2 : j2 < l2) : p1 + j1 ≠ p2 + j2 := by
  rcases h with hle | hle <;> omega

/-- `arena` restricted to `[ptr, ptr + 4 * cap^2)` holds the exact entries of `es` at their
secondary-hash slots and `0` everywhere else. -/
def ArenaHolds (st : DictBigState) (arena : List ℕ) (ptr cap : ℕ) (g1 g2 : List ℕ)
    (es : List ℕ) : Prop :=
  (∀ e ∈ es, 1 ≤ e ∧ e ≤ st.hdr.getD HDR_POOLLEN 0 ∧
    arena.getD (ptr + poolEntrySecSlot st g1 g2 cap e) 0 = e) ∧
  (∀ j < 4 * cap ^ 2, arena.getD (ptr + j) 0 ≠ 0 →
    ∃ e ∈ es, arena.getD (ptr + j) 0 = e ∧ poolEntrySecSlot st g1 g2 cap e = j)

/-- Writing to a disjoint arena slice preserves `ArenaHolds`. -/
theorem ArenaHolds.set_disj {st : DictBigState} {arena : List ℕ} {ptr cap idx v : ℕ}
    {g1 g2 es : List ℕ} (h : ArenaHolds st arena ptr cap g1 g2 es)
    (hdisj : idx < ptr ∨ ptr + 4 * cap ^ 2 ≤ idx) (hcap : 1 ≤ cap) :
    ArenaHolds st (arena.set idx v) ptr cap g1 g2 es := by
  have hslot_lt : ∀ e, poolEntrySecSlot st g1 g2 cap e < 4 * cap ^ 2 := fun e => by
    unfold poolEntrySecSlot secSlotVal; exact Nat.mod_lt _ (by positivity)
  refine ⟨fun e he => ?_, fun j hj hnz => ?_⟩
  · obtain ⟨h1, h2, ha⟩ := h.1 e he
    have hs := hslot_lt e
    exact ⟨h1, h2, by rw [inv_getD_set_ne (by omega)]; exact ha⟩
  · rw [inv_getD_set_ne (by omega)] at hnz ⊢
    exact h.2 j hj hnz

/-- `ArenaHolds` on the empty list is equivalent to all-zero on `[ptr, ptr + 4 * cap^2)`. -/
theorem arenaHolds_nil_iff {st : DictBigState} {arena : List ℕ} {ptr cap : ℕ} {g1 g2 : List ℕ} :
    ArenaHolds st arena ptr cap g1 g2 [] ↔
      ∀ j < 4 * cap ^ 2, arena.getD (ptr + j) 0 = 0 := by
  unfold ArenaHolds
  simp only [List.not_mem_nil, false_implies, implies_true, true_and, false_and, exists_false]
  constructor
  · intro h j hj; by_contra hne; exact h j hj hne
  · intro h j hj hne; exact hne (h j hj)

/-- First collision index `c < n` among secondary-hash slots of `es[0 .. n - 1]`. -/
def firstCollIdx (slotOf : ℕ → ℕ) : ℕ → Option ℕ
  | 0 => none
  | m + 1 =>
    match firstCollIdx slotOf m with
    | some c => some c
    | none => if ∃ r < m, slotOf r = slotOf m then some m else none

theorem firstCollIdx_spec (slotOf : ℕ → ℕ) (n : ℕ) :
    (firstCollIdx slotOf n = none →
      ∀ i j, i < j → j < n → slotOf i ≠ slotOf j) ∧
    (∀ c, firstCollIdx slotOf n = some c →
      c < n ∧ (∀ i j, i < j → j < c → slotOf i ≠ slotOf j) ∧
      ∃ r < c, slotOf r = slotOf c) := by
  induction n with
  | zero => simp [firstCollIdx]
  | succ m ih =>
    obtain ⟨hn, hs⟩ := ih
    simp only [firstCollIdx]
    cases hprev : firstCollIdx slotOf m with
    | some c =>
      obtain ⟨hcm, hdist, hcol⟩ := hs c hprev
      refine ⟨fun h => by simp at h, fun c' hc' => ?_⟩
      simp only [Option.some.injEq] at hc'; subst hc'
      exact ⟨by omega, hdist, hcol⟩
    | none =>
      have hdist := hn hprev
      split_ifs with hcol
      · refine ⟨fun h => by simp at h, fun c' hc' => ?_⟩
        simp only [Option.some.injEq] at hc'; subst hc'
        exact ⟨by omega, hdist, hcol⟩
      · refine ⟨fun _ i j hij hj => ?_, fun c hc => by simp at hc⟩
        by_cases hjm : j = m
        · subst hjm; intro heq; exact hcol ⟨i, hij, heq⟩
        · exact hdist i j hij (by omega)

/-- Secondary-hash slot of `st.wBuf.getD r 0` under `(g1, g2, cap)`. -/
def wBufSlot (st : DictBigState) (g1 g2 : List ℕ) (cap r : ℕ) : ℕ :=
  poolEntrySecSlot st g1 g2 cap (st.wBuf.getD r 0)

/-- Number of active-batch keys in `iw.phase` before `commit` (used for the `qHead` bound). -/
def preCommitBatch (iw : IdealWorker) : ℕ :=
  match iw.phase with
  | .copy _ bs _ _ | .pickG _ bs _ _ _ | .insertG _ bs _ _ _ _ _ | .clearG _ bs _ _ _ _ => bs
  | .idle | .commit _ _ _ => 0

/-- Full fast-path invariant for `k ≥ K0` when `fallback = 0`, synchronizing `DictBigState`
with `iw : IdealWorker`. -/
structure BigFastInv (w k : ℕ) (st : DictBigState) (iw : IdealWorker) : Prop where
  wf : st.WF k
  hk : K0 ≤ k
  hmem_w : dictMemSize k < 2 ^ w
  hfb : st.hdr.getD HDR_FALLBACK 0 = 0
  hK : st.hdr.getD HDR_K 0 = k
  hMode : st.hdr.getD HDR_MODE 0 = 1
  hPlen : st.hdr.getD HDR_POOLLEN 0 ≤ k
  hLogK : st.hdr.getD HDR_LOGK 0 = dictLogK k
  hS : st.hdr.getD HDR_S 0 = dictS k
  hBk : st.hdr.getD HDR_BK 0 = dictBk k
  hQ : st.hdr.getD HDR_Q 0 = dictQ k
  hArenaMax : st.hdr.getD HDR_ARENAMAX 0 = dictArenaMax k
  hMaxBkt : st.hdr.getD HDR_MAXBKT 0 = dictMaxBucket k
  hHash : DictHashValid w st.hdr st.a1s st.a2s st.ps st.mus
  hHCoeffs : ∀ c ∈ st.hCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (dictBk k) c ∧ Nat.ofDigits (2 ^ dictBk k) c < Nat.ofDigits (2 ^ dictBk k) st.ps
  hHQCoeffs : ∀ c ∈ st.hqCoeffs, c.length = st.hdr.getD HDR_M 0 ∧
    Limbs (dictBk k) c ∧ Nat.ofDigits (2 ^ dictBk k) c < Nat.ofDigits (2 ^ dictBk k) st.ps
  hPow2 : ∀ j ≤ 2 * dictMaxBucket k, st.pow2.getD j 0 = nextPow2 j
  -- Worker & queue correspondence
  hWorker : WorkerInv (dictS k) iw
  hQHead_le : st.hdr.getD HDR_QHEAD 0 ≤ st.hdr.getD HDR_QTAIL 0
  hQHead_bound : st.hdr.getD HDR_QHEAD 0 ≤
    (∑ b ∈ Finset.range (dictS k), (iw.buckets b).installed) + preCommitBatch iw
  hQueue_eq : (st.queue.drop (st.hdr.getD HDR_QHEAD 0)).take
    (st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0) = iw.queue
  -- Per-bucket `Meta` & `PoolNext` correspondence
  hMeta_inst : ∀ b < dictS k, st.marr.getD (META_STRIDE * b) 0 = (iw.buckets b).installed
  hMeta_cap : ∀ b < dictS k,
    st.marr.getD (META_STRIDE * b + 1) 0 =
      match (iw.buckets b).capExp with | none => 0 | some e => 2 ^ e
  hMeta_cap_le : ∀ b < dictS k, st.marr.getD (META_STRIDE * b + 1) 0 ≤ 2 * dictMaxBucket k
  hMeta_cap_some : ∀ b < dictS k, ∀ e, (iw.buckets b).capExp = some e →
    2 ^ e = nextPow2 (iw.buckets b).installed ∧ 1 ≤ (iw.buckets b).installed
  hMeta_cap_none : ∀ b < dictS k, (iw.buckets b).capExp = none → (iw.buckets b).installed = 0
  hMeta_hasAlt : ∀ b < dictS k,
    st.marr.getD (META_STRIDE * b + 3) 0 = if (iw.buckets b).hasAlt then 1 else 0
  hMeta_hasAlt_cap : ∀ b < dictS k, (iw.buckets b).hasAlt = true → (iw.buckets b).capExp ≠ none
  hMeta_pend : ∀ b < dictS k, st.marr.getD (META_STRIDE * b + 5) 0 = (iw.buckets b).pending
  hMeta_inQ : ∀ b < dictS k,
    st.marr.getD (META_STRIDE * b + 6) 0 = if (iw.buckets b).inQueue then 1 else 0
  hBucket_acct : ∀ b < dictS k, bucketAccounted iw b = (bucketEntries st b).length
  hChain : ∀ b < dictS k,
    IsChain st.poolNext (st.marr.getD (META_STRIDE * b + 7) 0) (bucketEntries st b)
  hMeta_g : ∀ b < dictS k, st.marr.getD (META_STRIDE * b + 1) 0 ≠ 0 →
    let M := st.hdr.getD HDR_M 0
    Limbs (dictBk k) (metaG1 st.marr b M) ∧ Limbs (dictBk k) (metaG2 st.marr b M) ∧
    Nat.ofDigits (2 ^ dictBk k) (metaG1 st.marr b M) < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
    Nat.ofDigits (2 ^ dictBk k) (metaG2 st.marr b M) < Nat.ofDigits (2 ^ dictBk k) st.ps
  -- Phase correspondence (`wState` ↔ `iw.phase`)
  hPhase :
    let ws := st.hdr.getD HDR_WSTATE 0
    let bkt := st.hdr.getD HDR_WBKT 0
    let bs := st.hdr.getD HDR_WBATCH 0
    let oi := st.hdr.getD HDR_WOLDINST 0
    let ni := st.hdr.getD HDR_WNEWINST 0
    let pos := st.hdr.getD HDR_WPOS 0
    let cur := st.hdr.getD HDR_WLISTCUR 0
    let ncap := st.hdr.getD HDR_WNEWCAP 0
    let issw := st.hdr.getD HDR_WISSWAP 0
    let coll := st.hdr.getD HDR_WCOLL 0
    let optr := st.hdr.getD HDR_WOLDPTR 0
    let ocap := st.hdr.getD HDR_WOLDCAP 0
    match iw.phase with
    | .idle => ws = 0
    | .copy b batch oldI rem =>
      ws = 1 ∧ b < dictS k ∧ bkt = b ∧ bs = batch ∧ oi = oldI ∧ ni = oldI + batch ∧
      oldI = (iw.buckets b).installed ∧ 1 ≤ batch ∧ pos ≤ ni ∧ rem = ni - pos ∧
      st.wBuf.take pos = (activeSnap st b).take pos ∧
      IsChain st.poolNext cur ((activeSnap st b).drop pos)
    | .pickG b batch oldI newI _ =>
      ws = 2 ∧ b < dictS k ∧ bkt = b ∧ bs = batch ∧ oi = oldI ∧ ni = newI ∧
      oldI = (iw.buckets b).installed ∧ 1 ≤ batch ∧ newI = oldI + batch ∧
      st.wBuf.take newI = activeSnap st b ∧
      1 ≤ ncap ∧ ncap ≤ 2 * dictMaxBucket k ∧ ncap = nextPow2 newI ∧
      (issw = 0 ∨ issw = 1) ∧
      (issw = 0 ↔ (iw.buckets b).capExp = none ∨
        ∃ oe, (iw.buckets b).capExp = some oe ∧ 2 ^ oe < ncap) ∧
      (issw = 1 → (iw.buckets b).capExp ≠ none ∧ ncap = st.marr.getD (META_STRIDE * b + 1) 0)
    | .insertG b batch oldI newI _ rem failed =>
      ws = 3 ∧ b < dictS k ∧ bkt = b ∧ bs = batch ∧ oi = oldI ∧ ni = newI ∧
      oldI = (iw.buckets b).installed ∧ 1 ≤ batch ∧ newI = oldI + batch ∧
      st.wBuf.take newI = activeSnap st b ∧
      1 ≤ ncap ∧ ncap ≤ 2 * dictMaxBucket k ∧ ncap = nextPow2 newI ∧
      (issw = 0 ∨ issw = 1) ∧
      (issw = 0 ↔ (iw.buckets b).capExp = none ∨
        ∃ oe, (iw.buckets b).capExp = some oe ∧ 2 ^ oe < ncap) ∧
      (issw = 1 → (iw.buckets b).capExp ≠ none ∧ ncap = st.marr.getD (META_STRIDE * b + 1) 0) ∧
      Limbs (dictBk k) st.wg1 ∧ Limbs (dictBk k) st.wg2 ∧
      Nat.ofDigits (2 ^ dictBk k) st.wg1 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
      Nat.ofDigits (2 ^ dictBk k) st.wg2 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
      (failed = false → firstCollIdx (wBufSlot st st.wg1 st.wg2 ncap) newI = none ∧
        pos ≤ newI ∧ rem = newI - pos) ∧
      (failed = true → ∃ c < newI, firstCollIdx (wBufSlot st st.wg1 st.wg2 ncap) newI = some c ∧
        pos ≤ c ∧ rem = c - pos)
    | .clearG b batch oldI newI _ rem =>
      ws = 4 ∧ b < dictS k ∧ bkt = b ∧ bs = batch ∧ oi = oldI ∧ ni = newI ∧
      oldI = (iw.buckets b).installed ∧ 1 ≤ batch ∧ newI = oldI + batch ∧
      st.wBuf.take newI = activeSnap st b ∧
      1 ≤ ncap ∧ ncap ≤ 2 * dictMaxBucket k ∧ ncap = nextPow2 newI ∧
      (issw = 0 ∨ issw = 1) ∧
      (issw = 0 ↔ (iw.buckets b).capExp = none ∨
        ∃ oe, (iw.buckets b).capExp = some oe ∧ 2 ^ oe < ncap) ∧
      (issw = 1 → (iw.buckets b).capExp ≠ none ∧ ncap = st.marr.getD (META_STRIDE * b + 1) 0) ∧
      Limbs (dictBk k) st.wg1 ∧ Limbs (dictBk k) st.wg2 ∧
      Nat.ofDigits (2 ^ dictBk k) st.wg1 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
      Nat.ofDigits (2 ^ dictBk k) st.wg2 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
      coll < newI ∧ pos ≤ newI ∧ rem = newI - pos
    | .commit b batch rem =>
      ws = 5 ∧ b < dictS k ∧ bkt = b ∧ bs = batch ∧ 1 ≤ batch ∧
      ni = oi + batch ∧ ni = (iw.buckets b).installed ∧ pos ≤ ni ∧ rem = ni - pos ∧
      st.wBuf.take ni = activeSnap st b ∧
      (issw = 0 ∨ issw = 1) ∧
      (issw = 1 →
        Limbs (dictBk k) st.woldg1 ∧ Limbs (dictBk k) st.woldg2 ∧
        Nat.ofDigits (2 ^ dictBk k) st.woldg1 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
        Nat.ofDigits (2 ^ dictBk k) st.woldg2 < Nat.ofDigits (2 ^ dictBk k) st.ps ∧
        1 ≤ ocap ∧ ocap ≤ 2 * dictMaxBucket k ∧
        ocap = st.marr.getD (META_STRIDE * b + 1) 0 ∧
        (iw.buckets b).hasAlt = true ∧
        st.marr.getD (META_STRIDE * b + 4) 0 = optr)
  -- Arena layout, disjointness, cleanliness & contents
  hArena_eq : st.hdr.getD HDR_ARENA 0 = iw.arenaUsed
  hArena_le : iw.arenaUsed ≤ dictArenaMax k
  hArena_tail_zero : ∀ idx, iw.arenaUsed ≤ idx → st.arena.getD idx 0 = 0
  hSlices_in : ∀ b < dictS k,
    let cap := st.marr.getD (META_STRIDE * b + 1) 0
    let cptr := st.marr.getD (META_STRIDE * b + 2) 0
    let aptr := st.marr.getD (META_STRIDE * b + 4) 0
    (cap ≠ 0 → cptr + 4 * cap ^ 2 ≤ iw.arenaUsed) ∧
    ((iw.buckets b).hasAlt = true → aptr + 4 * cap ^ 2 ≤ iw.arenaUsed ∧
      SliceDisj cptr (4 * cap ^ 2) aptr (4 * cap ^ 2))
  hSlices_disj : ∀ b1 < dictS k, ∀ b2 < dictS k, b1 ≠ b2 →
    let cap1 := st.marr.getD (META_STRIDE * b1 + 1) 0
    let cptr1 := st.marr.getD (META_STRIDE * b1 + 2) 0
    let aptr1 := st.marr.getD (META_STRIDE * b1 + 4) 0
    let cap2 := st.marr.getD (META_STRIDE * b2 + 1) 0
    let cptr2 := st.marr.getD (META_STRIDE * b2 + 2) 0
    let aptr2 := st.marr.getD (META_STRIDE * b2 + 4) 0
    (cap1 ≠ 0 → cap2 ≠ 0 → SliceDisj cptr1 (4 * cap1 ^ 2) cptr2 (4 * cap2 ^ 2)) ∧
    (cap1 ≠ 0 → (iw.buckets b2).hasAlt = true →
      SliceDisj cptr1 (4 * cap1 ^ 2) aptr2 (4 * cap2 ^ 2)) ∧
    ((iw.buckets b1).hasAlt = true → (iw.buckets b2).hasAlt = true →
      SliceDisj aptr1 (4 * cap1 ^ 2) aptr2 (4 * cap2 ^ 2))
  hWorkSlice :
    let ws := st.hdr.getD HDR_WSTATE 0
    let nptr := st.hdr.getD HDR_WNEWPTR 0
    let ncap := st.hdr.getD HDR_WNEWCAP 0
    let bkt := st.hdr.getD HDR_WBKT 0
    let issw := st.hdr.getD HDR_WISSWAP 0
    (ws = 2 ∨ ws = 3 ∨ ws = 4) →
      nptr + 4 * ncap ^ 2 ≤ iw.arenaUsed ∧
      (∀ j < dictS k,
        let cap := st.marr.getD (META_STRIDE * j + 1) 0
        let cptr := st.marr.getD (META_STRIDE * j + 2) 0
        let aptr := st.marr.getD (META_STRIDE * j + 4) 0
        (cap ≠ 0 → SliceDisj nptr (4 * ncap ^ 2) cptr (4 * cap ^ 2)) ∧
        ((iw.buckets j).hasAlt = true →
          SliceDisj nptr (4 * ncap ^ 2) aptr (4 * cap ^ 2) ∨
          (j = bkt ∧ issw = 1 ∧ nptr = aptr ∧ ncap = cap)))
  hAltZero : ∀ b < dictS k, (iw.buckets b).hasAlt = true →
    ¬ (b = st.hdr.getD HDR_WBKT 0 ∧ st.hdr.getD HDR_WISSWAP 0 = 1 ∧
       (((st.hdr.getD HDR_WSTATE 0 = 3 ∨ st.hdr.getD HDR_WSTATE 0 = 4) ∧
         st.hdr.getD HDR_WNEWPTR 0 = st.marr.getD (META_STRIDE * b + 4) 0) ∨
        st.hdr.getD HDR_WSTATE 0 = 5)) →
    ∀ j < 4 * (st.marr.getD (META_STRIDE * b + 1) 0) ^ 2,
      st.arena.getD (st.marr.getD (META_STRIDE * b + 4) 0 + j) 0 = 0
  hCurTable : ∀ b < dictS k,
    let cap := st.marr.getD (META_STRIDE * b + 1) 0
    let cptr := st.marr.getD (META_STRIDE * b + 2) 0
    let M := st.hdr.getD HDR_M 0
    cap ≠ 0 →
      ArenaHolds st st.arena cptr cap (metaG1 st.marr b M) (metaG2 st.marr b M)
        (installedEntries st b)
  hWorkTable :
    let ws := st.hdr.getD HDR_WSTATE 0
    let nptr := st.hdr.getD HDR_WNEWPTR 0
    let ncap := st.hdr.getD HDR_WNEWCAP 0
    let pos := st.hdr.getD HDR_WPOS 0
    let coll := st.hdr.getD HDR_WCOLL 0
    let optr := st.hdr.getD HDR_WOLDPTR 0
    let ocap := st.hdr.getD HDR_WOLDCAP 0
    let bs := st.hdr.getD HDR_WBATCH 0
    let ni := st.hdr.getD HDR_WNEWINST 0
    let issw := st.hdr.getD HDR_WISSWAP 0
    (ws = 2 → ∀ j < 4 * ncap ^ 2, st.arena.getD (nptr + j) 0 = 0) ∧
    (ws = 3 → ArenaHolds st st.arena nptr ncap st.wg1 st.wg2 (st.wBuf.take pos)) ∧
    (ws = 4 → ArenaHolds st st.arena nptr ncap st.wg1 st.wg2 ((st.wBuf.take coll).drop pos)) ∧
    (ws = 5 → issw = 1 →
      ArenaHolds st st.arena optr ocap st.woldg1 st.woldg2
        ((st.wBuf.take ni).drop (max pos bs)))
  -- `Q_tab` soundness, deduplication, and completeness
  hQTab_sound : ∀ bQ < dictS k, ∀ j < dictBQ,
    let e := st.qtab.getD (dictBQ * bQ + j) 0
    e ≠ 0 → 1 ≤ e ∧ e ≤ st.hdr.getD HDR_POOLLEN 0 ∧ inActiveQ st e ∧ poolEntryBucketQ st e = bQ
  hQTab_nodup : ∀ bQ < dictS k, ∀ j1 j2, j1 < j2 → j2 < dictBQ →
    st.qtab.getD (dictBQ * bQ + j1) 0 ≠ 0 →
    st.qtab.getD (dictBQ * bQ + j1) 0 ≠ st.qtab.getD (dictBQ * bQ + j2) 0
  hQTab_complete : ∀ e, inActiveQ st e →
    ∃ j < dictBQ, st.qtab.getD (dictBQ * poolEntryBucketQ st e + j) 0 = e

/-! ### 4. Derived bounds, safety, and fast-lookup exactness from `BigFastInv` -/

/-- `qTail - qHead = iw.queue.length` and `qTail ≤ plen ≤ k`. -/
theorem BigFastInv.qTail_le_plen {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) :
    st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0 = iw.queue.length ∧
    st.hdr.getD HDR_QTAIL 0 ≤ st.hdr.getD HDR_POOLLEN 0 := by
  have hsum_acct : ∑ b ∈ Finset.range (dictS k), bucketAccounted iw b =
      st.hdr.getD HDR_POOLLEN 0 := by
    rw [Finset.sum_congr rfl (fun b hb => h.hBucket_acct b (Finset.mem_range.mp hb))]
    exact bucketEntries_sum_length h.hLogK
  have hsum_split : ∑ b ∈ Finset.range (dictS k), bucketAccounted iw b =
      (∑ b ∈ Finset.range (dictS k), (iw.buckets b).installed) +
      (∑ b ∈ Finset.range (dictS k), (iw.buckets b).pending) + preCommitBatch iw := by
    have hpt : ∀ b ∈ Finset.range (dictS k),
        bucketAccounted iw b = (iw.buckets b).installed + (iw.buckets b).pending +
          (match iw.phase with
           | .copy a bs _ _ | .pickG a bs _ _ _ | .insertG a bs _ _ _ _ _ | .clearG a bs _ _ _ _ =>
             if a = b then bs else 0
           | .idle | .commit _ _ _ => 0) := fun _ _ => rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle => simp [preCommitBatch, hp]
    | commit _ _ _ => simp [preCommitBatch, hp]
    | copy a bs _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | pickG a bs _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | insertG a bs _ _ _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | clearG a bs _ _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
  have hqlen_le : iw.queue.length ≤ ∑ b ∈ Finset.range (dictS k), (iw.buckets b).pending := by
    have hsub : iw.queue.toFinset ⊆ Finset.range (dictS k) := fun b hb =>
      Finset.mem_range.mpr (h.hWorker.queue_lt b (List.mem_toFinset.mp hb))
    have hcard : iw.queue.length = iw.queue.toFinset.card :=
      (List.toFinset_card_of_nodup h.hWorker.queue_nodup).symm
    calc iw.queue.length = ∑ _b ∈ iw.queue.toFinset, 1 := by simp [hcard]
      _ ≤ ∑ b ∈ iw.queue.toFinset, (iw.buckets b).pending :=
          Finset.sum_le_sum fun b hb => h.hWorker.queue_pos b (List.mem_toFinset.mp hb)
      _ ≤ ∑ b ∈ Finset.range (dictS k), (iw.buckets b).pending :=
          Finset.sum_le_sum_of_subset hsub
  have hq_len_eq : iw.queue.length =
      min (st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0)
        (st.queue.length - st.hdr.getD HDR_QHEAD 0) := by
    have := congrArg List.length h.hQueue_eq
    simpa [List.length_take, List.length_drop] using this.symm
  have hql : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqh_le_k : st.hdr.getD HDR_QHEAD 0 ≤ k := by
    have := h.hPlen; have := h.hQHead_bound; omega
  have hdiff_eq : st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0 = iw.queue.length := by
    by_contra hne
    have hge : st.queue.length - st.hdr.getD HDR_QHEAD 0 <
        st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0 := by omega
    have : iw.queue.length = st.queue.length - st.hdr.getD HDR_QHEAD 0 := by omega
    have := h.hPlen; omega
  exact ⟨hdiff_eq, by have := h.hQHead_le; have := h.hQHead_bound; omega⟩

/-- Extra 1-unit slack when an unqueued bucket `b` (such as the active bucket in `COMMIT`) has
`pending > 0`: then `qTail < plen ≤ k`. -/
theorem BigFastInv.qTail_lt_plen_of_not_in_queue {w k b : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) (hb : b < dictS k) (hnot : b ∉ iw.queue)
    (hpos : 0 < (iw.buckets b).pending) :
    st.hdr.getD HDR_QTAIL 0 < st.hdr.getD HDR_POOLLEN 0 := by
  have ⟨hdiff_eq, _⟩ := h.qTail_le_plen
  have hsum_acct : ∑ j ∈ Finset.range (dictS k), bucketAccounted iw j =
      st.hdr.getD HDR_POOLLEN 0 := by
    rw [Finset.sum_congr rfl (fun j hj => h.hBucket_acct j (Finset.mem_range.mp hj))]
    exact bucketEntries_sum_length h.hLogK
  have hsum_split : ∑ j ∈ Finset.range (dictS k), bucketAccounted iw j =
      (∑ j ∈ Finset.range (dictS k), (iw.buckets j).installed) +
      (∑ j ∈ Finset.range (dictS k), (iw.buckets j).pending) + preCommitBatch iw := by
    have hpt : ∀ j ∈ Finset.range (dictS k),
        bucketAccounted iw j = (iw.buckets j).installed + (iw.buckets j).pending +
          (match iw.phase with
           | .copy a bs _ _ | .pickG a bs _ _ _ | .insertG a bs _ _ _ _ _ | .clearG a bs _ _ _ _ =>
             if a = j then bs else 0
           | .idle | .commit _ _ _ => 0) := fun _ _ => rfl
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib]
    congr 1
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle => simp [preCommitBatch, hp]
    | commit _ _ _ => simp [preCommitBatch, hp]
    | copy a bs _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | pickG a bs _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | insertG a bs _ _ _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
    | clearG a bs _ _ _ _ =>
      rw [hp] at hph
      simp only [preCommitBatch, hp, Finset.sum_ite_eq, Finset.mem_range.mpr hph.2.1, ↓reduceIte]
  have hsub : insert b iw.queue.toFinset ⊆ Finset.range (dictS k) := by
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact Finset.mem_range.mpr hb
    · exact Finset.mem_range.mpr (h.hWorker.queue_lt j (List.mem_toFinset.mp hj'))
  have hnot_fin : b ∉ iw.queue.toFinset := by simpa using hnot
  have hcard : iw.queue.length + 1 = (insert b iw.queue.toFinset).card := by
    rw [Finset.card_insert_of_notMem hnot_fin, List.toFinset_card_of_nodup h.hWorker.queue_nodup]
  have hqlen_lt : iw.queue.length + 1 ≤ ∑ j ∈ Finset.range (dictS k), (iw.buckets j).pending := by
    calc iw.queue.length + 1 = ∑ _j ∈ insert b iw.queue.toFinset, 1 := by simp [hcard]
      _ ≤ ∑ j ∈ insert b iw.queue.toFinset, (iw.buckets j).pending := by
          refine Finset.sum_le_sum fun j hj => ?_
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · exact hpos
          · exact h.hWorker.queue_pos j (List.mem_toFinset.mp hj')
      _ ≤ ∑ j ∈ Finset.range (dictS k), (iw.buckets j).pending :=
          Finset.sum_le_sum_of_subset hsub
  have := h.hQHead_le; have := h.hQHead_bound; omega

/-- Arithmetic helper: `4 * cap * cap + used < 2 ^ w` for `cap ≤ 2 * dictMaxBucket k` and
`used ≤ dictArenaMax k`. -/
theorem secCap_add_arena_lt {w k cap used : ℕ} (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w)
    (hcap : cap ≤ 2 * dictMaxBucket k) (hused : used ≤ dictArenaMax k) :
    4 * cap * cap + used < 2 ^ w := by
  have hno := limbsModWord_sec_no_overflow hk hcap
  have h2pos : 1 ≤ 2 ^ (dictBk k - dictBk k / 2) := Nat.one_le_two_pow
  have hcap2 : 4 * cap * cap ≤ 200 * k := by
    set r := Nat.sqrt (Nat.sqrt k)
    have hr8 : 8 ≤ r := dictSqrt4_ge hk
    have hr4 : r ^ 4 ≤ k := by
      have h1 : r ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le (Nat.sqrt k)
      have h2 : (Nat.sqrt k) ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le k
      calc r ^ 4 = (r ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ k := h2
    have hcap_r : cap ≤ 20 * (r + 1) := by unfold dictMaxBucket at hcap; omega
    have h1 : 4 * cap * cap ≤ 1600 * (r + 1) ^ 2 := by nlinarith
    have h2 : 1600 * (r + 1) ^ 2 ≤ 2025 * r ^ 2 := by nlinarith
    have h3 : 2025 * r ^ 2 ≤ 200 * r ^ 4 := by
      have : 64 * r ^ 2 ≤ r ^ 4 := by
        calc 64 * r ^ 2 = 8 ^ 2 * r ^ 2 := by ring
          _ ≤ r ^ 2 * r ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hr8 2)
          _ = r ^ 4 := by ring
      omega
    omega
  unfold dictArenaMax at hused
  unfold dictMemSize at hmem_w
  omega

/-- `BigFastInv` implies `DictBigFindSafe`. -/
theorem BigFastInv.toFindSafe {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) : DictBigFindSafe w k st := by
  have hpool_len : st.pool.length = 4 * k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena_len : st.arena.length = dictArenaMax k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨h.wf, h.hk, h.hHash, h.hLogK,
    by rw [h.hBk]; exact h.hHCoeffs,
    by rw [h.hBk]; exact h.hHQCoeffs, ?_, ?_⟩
  · intro b hb
    dsimp only
    intro cap_ne
    have hmg := h.hMeta_g b hb cap_ne
    have hcap_le := h.hMeta_cap_le b hb
    have hno := lt_trans (limbsModWord_sec_no_overflow h.hk hcap_le) h.hmem_w
    have hsin := (h.hSlices_in b hb).1 cap_ne
    have hcur := h.hCurTable b hb cap_ne
    rw [h.hBk]
    refine ⟨hmg.1, hmg.2.1, hmg.2.2.1, hmg.2.2.2, hno, by have := h.hArena_le; omega, fun j hj hnz => ?_⟩
    obtain ⟨e, he_mem, he_eq, _⟩ := hcur.2 j hj hnz
    obtain ⟨_, he_le, _⟩ := hcur.1 e he_mem
    have := h.hPlen; omega
  · intro bQ hbQ j hj hnz
    obtain ⟨_, he_le, _, _⟩ := h.hQTab_sound bQ hbQ j hj hnz
    have := h.hPlen; omega

/-- `BigFastInv` implies `EvalKeyBucketsPre`. -/
theorem BigFastInv.toEvalKeyBucketsPre {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) : EvalKeyBucketsPre w st := by
  rcases h.wf with ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, _⟩
  exact ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, h.hHash,
    by rw [h.hBk]; exact h.hHCoeffs, by rw [h.hBk]; exact h.hHQCoeffs⟩

/-- `BigFastInv` implies `BgStepSafe`. -/
theorem BigFastInv.toBgStepSafe {w k : ℕ} {st : DictBigState} {iw : IdealWorker}
    (h : BigFastInv w k st iw) : BgStepSafe w k st := by
  have hpool_len : st.pool.length = 4 * k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpn_len : st.poolNext.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hmarr_len : st.marr.length = META_STRIDE * dictS k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hq_len : st.queue.length = 2 * k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hqt_len : st.qtab.length = dictBQ * dictS k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwb_len : st.wBuf.length = k := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hpow2_len : st.pow2.length = k + 1 := h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have harena_len : st.arena.length = dictArenaMax k :=
    h.wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hk_lt_w : k < 2 ^ w := by have := h.hmem_w; unfold dictMemSize at this; omega
  have hmaxb_lt : 2 * dictMaxBucket k < k := by
    have hr := dictSqrt4_ge h.hk
    have hr4 : Nat.sqrt (Nat.sqrt k) ^ 4 ≤ k := by
      have h1 : Nat.sqrt (Nat.sqrt k) ^ 2 ≤ Nat.sqrt k := by rw [sq]; exact Nat.sqrt_le _
      have h2 : (Nat.sqrt k) ^ 2 ≤ k := by rw [sq]; exact Nat.sqrt_le _
      calc Nat.sqrt (Nat.sqrt k) ^ 4 = (Nat.sqrt (Nat.sqrt k) ^ 2) ^ 2 := by ring
        _ ≤ (Nat.sqrt k) ^ 2 := Nat.pow_le_pow_left h1 2
        _ ≤ k := h2
    unfold dictMaxBucket
    set r := Nat.sqrt (Nat.sqrt k)
    have : 20 * (r + 1) < r ^ 4 := by
      have h1 : 8 * r ≤ r ^ 2 := by nlinarith
      have h2 : 64 * r ^ 2 ≤ r ^ 4 := by nlinarith
      nlinarith
    omega
  have hbe_le_k : ∀ b < dictS k, (bucketEntries st b).length ≤ k := by
    intro b hb
    have hsum := bucketEntries_sum_length h.hLogK
    have hle : (bucketEntries st b).length ≤
        ∑ j ∈ Finset.range (dictS k), (bucketEntries st j).length :=
      Finset.single_le_sum (f := fun j => (bucketEntries st j).length)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hb)
    have := h.hPlen; omega
  have hmem_wb : ∀ b pos ni, b < dictS k → st.wBuf.take ni = activeSnap st b → pos < ni →
      ni ≤ (bucketEntries st b).length →
      pos < st.wBuf.length ∧ 1 ≤ st.wBuf.getD pos 0 ∧ 4 * st.wBuf.getD pos 0 ≤ st.pool.length := by
    intro b pos ni hb htake hpos hni_le
    have hbe_le := hbe_le_k b hb
    have hpos_wb : pos < st.wBuf.length := by omega
    have he_mem : st.wBuf.getD pos 0 ∈ bucketEntries st b := by
      have h1 : st.wBuf.getD pos 0 ∈ st.wBuf.take ni := by
        rw [List.getD_eq_getElem _ 0 hpos_wb]
        have hlt : pos < (st.wBuf.take ni).length := by simp [hpos_wb]; omega
        have : (st.wBuf.take ni)[pos]'hlt = st.wBuf[pos]'hpos_wb := List.getElem_take
        rw [← this]; exact List.getElem_mem hlt
      rw [htake] at h1
      exact List.mem_of_mem_drop h1
    obtain ⟨he1, he_le, _⟩ := mem_bucketEntries.mp he_mem
    have := h.hPlen
    exact ⟨hpos_wb, he1, by omega⟩
  refine ⟨h.wf, h.hk, h.hmem_w, h.hK, h.hS, h.hLogK, h.hHash,
    by rw [h.hBk]; exact h.hHQCoeffs, ?_, ?_, ?_, ?_, ?_⟩
  · -- ws = 0
    intro _ hqh_lt
    have ⟨hdiff, hqt_le⟩ := h.qTail_le_plen
    have hqh_q : st.hdr.getD HDR_QHEAD 0 < st.queue.length := by have := h.hPlen; omega
    have hq_mem : st.queue.getD (st.hdr.getD HDR_QHEAD 0) 0 ∈ iw.queue := by
      rw [← h.hQueue_eq, List.getD_eq_getElem _ 0 hqh_q]
      have hlt : 0 < ((st.queue.drop (st.hdr.getD HDR_QHEAD 0)).take
          (st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0)).length := by
        rw [List.length_take, List.length_drop]; omega
      have h0 : ((st.queue.drop (st.hdr.getD HDR_QHEAD 0)).take
          (st.hdr.getD HDR_QTAIL 0 - st.hdr.getD HDR_QHEAD 0))[0]'hlt =
          st.queue[st.hdr.getD HDR_QHEAD 0]'hqh_q := by
        simp
      rw [← h0]; exact List.getElem_mem hlt
    set qb := st.queue.getD (st.hdr.getD HDR_QHEAD 0) 0
    have hqb_lt : qb < dictS k := h.hWorker.queue_lt qb hq_mem
    have hbe_le := hbe_le_k qb hqb_lt
    have hac := h.hBucket_acct qb hqb_lt
    have hmi := h.hMeta_inst qb hqb_lt
    have hmp := h.hMeta_pend qb hqb_lt
    have hpl := h.hPlen
    refine ⟨hqh_q, by omega, by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega), ?_⟩
    unfold bucketAccounted at hac; omega
  · -- ws = 1
    intro hws1
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
      rw [hp] at hph; omega
    | copy b bs oi rem =>
      rw [hp] at hph
      obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hpos_le, _, _, hchain⟩ := hph
      have hbe_le := hbe_le_k b hb
      have hsnap_len : (activeSnap st b).length = oi + bs := by
        unfold activeSnap
        have hac := h.hBucket_acct b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac
        rw [List.length_drop, h.hMeta_pend b hb]; omega
      constructor
      · intro hpos_lt
        have hdrop_ne : (activeSnap st b).drop (st.hdr.getD HDR_WPOS 0) ≠ [] := by
          intro hempty
          have hlen := congrArg List.length hempty
          rw [List.length_drop, hsnap_len, List.length_nil] at hlen; omega
        obtain ⟨x, xs, hxs⟩ := List.exists_cons_of_ne_nil hdrop_ne
        rw [hxs] at hchain
        obtain ⟨hcur_eq, hcur1, _⟩ := hchain.head_of_cons
        have hx_mem : x ∈ bucketEntries st b := by
          have : x ∈ (activeSnap st b).drop (st.hdr.getD HDR_WPOS 0) := by rw [hxs]; simp
          exact List.mem_of_mem_drop (List.mem_of_mem_drop this)
        obtain ⟨_, hx_le, _⟩ := mem_bucketEntries.mp hx_mem
        have := h.hPlen
        have hni_le_be : oi + bs ≤ (bucketEntries st b).length := by
          have hac := h.hBucket_acct b hb
          simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
        exact ⟨by omega, hcur1, by rw [hcur_eq]; omega⟩
      · intro hge
        rw [h.hMaxBkt]
        refine ⟨by omega, fun hni_2m => ⟨by omega, fun hncap_2m => ?_⟩⟩
        rw [hbkt, h.hArena_eq]
        refine ⟨by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega),
          secCap_add_arena_lt h.hk h.hmem_w hncap_2m h.hArena_le,
          fun _ _ => secCap_add_arena_lt h.hk h.hmem_w (h.hMeta_cap_le b hb) h.hArena_le⟩
  · -- ws = 3
    intro hws3
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle | copy _ _ _ _ | pickG _ _ _ _ _ | clearG _ _ _ _ _ _ | commit _ _ _ =>
      rw [hp] at hph; omega
    | insertG b bs oi ni td rem failed =>
      rw [hp] at hph
      obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_eq, hncap1, hncap_le,
        _, _, _, _, hwg1_l, hwg2_l, hwg1_P, hwg2_P, _, _⟩ := hph
      have hni_be : ni ≤ (bucketEntries st b).length := by
        have hac := h.hBucket_acct b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
      have hws_in := (h.hWorkSlice (Or.inr (Or.inl hws3))).1
      constructor
      · intro hpos_lt
        obtain ⟨hpos_wb, he1, he4⟩ := hmem_wb b (st.hdr.getD HDR_WPOS 0) ni hb hwb_eq (by omega) hni_be
        rw [h.hBk]
        exact ⟨hwg1_l, hwg2_l, hwg1_P, hwg2_P, hncap1,
          lt_trans (limbsModWord_sec_no_overflow h.hk hncap_le) h.hmem_w,
          hpos_wb, by omega, he1, he4, by have := h.hArena_le; omega⟩
      · intro _
        rw [hbkt, hmarr_len]; exact Nat.mul_le_mul_left _ (by omega)
  · -- ws = 4
    intro hws4 hpos_lt
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | commit _ _ _ =>
      rw [hp] at hph; omega
    | clearG b bs oi ni td rem =>
      rw [hp] at hph
      obtain ⟨_, hb, hbkt, hbs, hoi, hni, hoi_eq, hbs1, hni_eq, hwb_eq, hncap1, hncap_le,
        _, _, _, _, hwg1_l, hwg2_l, hwg1_P, hwg2_P, hcoll_lt, _, _⟩ := hph
      have hni_be : ni ≤ (bucketEntries st b).length := by
        have hac := h.hBucket_acct b hb
        simp only [bucketAccounted, hp, ↓reduceIte] at hac; omega
      have hbe_le := hbe_le_k b hb
      have hws_in := (h.hWorkSlice (Or.inr (Or.inr hws4))).1
      refine ⟨by omega, fun hpos_coll => ?_⟩
      obtain ⟨hpos_wb, he1, he4⟩ := hmem_wb b (st.hdr.getD HDR_WPOS 0) ni hb hwb_eq (by omega) hni_be
      rw [h.hBk]
      exact ⟨hwg1_l, hwg2_l, hwg1_P, hwg2_P, hncap1,
        lt_trans (limbsModWord_sec_no_overflow h.hk hncap_le) h.hmem_w,
        hpos_wb, he1, he4, by have := h.hArena_le; omega⟩
  · -- ws = 5
    intro hws5
    have hph := h.hPhase
    dsimp only at hph
    cases hp : iw.phase with
    | idle | copy _ _ _ _ | pickG _ _ _ _ _ | insertG _ _ _ _ _ _ _ | clearG _ _ _ _ _ _ =>
      rw [hp] at hph; omega
    | commit b bs rem =>
      rw [hp] at hph
      obtain ⟨_, hb, hbkt, hbs, hbs1, hni_eq, hni_inst, hpos_le, _, hwb_eq, hissw01, hissw1⟩ := hph
      have hni_be : st.hdr.getD HDR_WNEWINST 0 ≤ (bucketEntries st b).length := by
        have hac := h.hBucket_acct b hb
        simp only [bucketAccounted, hp, add_zero] at hac; omega
      have hbe_le := hbe_le_k b hb
      constructor
      · intro hpos_lt
        obtain ⟨hpos_wb, he1, he4⟩ := hmem_wb b _ _ hb hwb_eq hpos_lt hni_be
        refine ⟨by omega, fun _ => ⟨hpos_wb, he1, he4, ?_⟩, fun _ hissw_ne => ?_⟩
        · rw [h.hLogK, hqt_len]; rfl
        · have hissw_eq : st.hdr.getD HDR_WISSWAP 0 = 1 := by omega
          obtain ⟨hog1_l, hog2_l, hog1_P, hog2_P, hocap1, hocap_le, hocap_eq, halt, haptr⟩ :=
            hissw1 hissw_eq
          have hal_in := ((h.hSlices_in b hb).2 halt).1
          rw [haptr, ← hocap_eq] at hal_in
          rw [h.hBk]
          exact ⟨hog1_l, hog2_l, hog1_P, hog2_P, hocap1,
            lt_trans (limbsModWord_sec_no_overflow h.hk hocap_le) h.hmem_w,
            hpos_wb, he1, he4, by have := h.hArena_le; omega⟩
      · intro _
        rw [hbkt]
        refine ⟨by rw [hmarr_len]; exact Nat.mul_le_mul_left _ (by omega), fun hpend_ne => ?_⟩
        rw [h.hMeta_pend b hb] at hpend_ne
        have ⟨_, _, hnotq, _⟩ := h.hWorker.active_wf b (by simp [hp, IdealPhase.activeBucket])
        have hqt_lt := h.qTail_lt_plen_of_not_in_queue hb hnotq (Nat.pos_of_ne_zero hpend_ne)
        have := h.hPlen
        exact ⟨by omega, by omega⟩

/-- **Fast-path lookup exactness**: under `PoolInv` and `BigFastInv`, `dictFindFastVal` returns
the exact same index as `poolFindIdx` for every key `(k1, k2)`. -/
theorem BigFastInv.findFast_eq_poolFindIdx {w k : ℕ} {st : DictBigState} {ds : DictState}
    {iw : IdealWorker} (hp : PoolInv w k (.big st) ds) (hf : BigFastInv w k st iw) (k1 k2 : ℕ) :
    dictFindFastVal st.hdr st.a1s st.a2s st.ps st.hCoeffs st.hqCoeffs
      st.pool st.marr st.qtab st.arena k1 k2 =
    poolFindIdx st.pool (st.hdr.getD HDR_POOLLEN 0) k1 k2 := by
  set plen := st.hdr.getD HDR_POOLLEN 0
  set bk := st.hdr.getD HDR_BK 0
  set M := st.hdr.getD HDR_M 0
  set bw := st.hdr.getD HDR_BWORD 0
  set logk := st.hdr.getD HDR_LOGK 0
  set q := st.hdr.getD HDR_Q 0
  set ic := st.hdr.getD HDR_CASE 0
  set z := evalKeyZVal bw bk q ic st.a1s st.a2s k1 k2
  set P := Nat.ofDigits (2 ^ bk) st.ps
  set b := hornerVal P z (st.hCoeffs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)
  set bQ := hornerVal P z (st.hqCoeffs.map (Nat.ofDigits (2 ^ bk))) % 2 ^ (logk + 1)
  have hb_lt : b < dictS k := by
    unfold dictS; rw [← hf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hbQ_lt : bQ < dictS k := by
    unfold dictS; rw [← hf.hLogK]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hz_lt_2bM : z < (2 ^ bk) ^ M := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq_bM, _, hq24, _, _, _, _, _, _,
      hic01, hic0, hic1⟩ := hf.hHash
    have hms_lt : ∀ m a1 a2, q ≤ 2 * m → mulShiftPair m q a1 a2 k1 k2 < 2 ^ q := by
      intro m a1 a2 hqm
      unfold mulShiftPair
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
          show q + (2 * m - q) = 2 * m by omega]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hz_lt : z < 2 ^ q := by
      unfold z evalKeyZVal
      dsimp only [ic]
      rcases hic01 with h0 | h1
      · simp only [h0, ↓reduceIte]
        have h3bw : q ≤ 3 * bw := (hic0 h0).1
        exact hms_lt (3 * bw) _ _ (by omega)
      · simp only [h1, one_ne_zero, ↓reduceIte]
        exact hms_lt (24 * bk) _ _ (by omega)
    calc z < 2 ^ q := hz_lt
      _ ≤ 2 ^ (bk * M) := Nat.pow_le_pow_right (by norm_num) hq_bM
      _ = (2 ^ bk) ^ M := by rw [pow_mul]
  have htoLimbs_z : Nat.ofDigits (2 ^ bk) (toLimbs bk M z) = z := by
    rw [ofDigits_toLimbs]
    exact Nat.mod_eq_of_lt (by rwa [← pow_mul] at hz_lt_2bM)
  set r1 := secLookupVal st.marr st.pool st.arena (toLimbs bk M z) st.ps b bk k1 k2
  have hr1_sound : r1 ≠ 0 → 1 ≤ r1 ∧ r1 ≤ plen ∧
      st.pool.getD (4 * (r1 - 1)) 0 = k1 ∧ st.pool.getD (4 * (r1 - 1) + 1) 0 = k2 := by
    intro hr1
    have hr1' := hr1
    unfold r1 secLookupVal at hr1'
    dsimp only at hr1'
    split_ifs at hr1' with hcap hmatch
    · exact absurd rfl hr1'
    · obtain ⟨he_ne, hk1, hk2⟩ := hmatch
      have hcap_ne : st.marr.getD (META_STRIDE * b + 1) 0 ≠ 0 := hcap
      have hcur := hf.hCurTable b hb_lt hcap_ne
      have hcap_pos : 0 < 4 * (st.marr.getD (META_STRIDE * b + 1) 0) ^ 2 := by
        have h1 : 1 ≤ st.marr.getD (META_STRIDE * b + 1) 0 := by omega
        nlinarith
      have hslot_lt : secSlotVal P (Nat.ofDigits (2 ^ bk) (metaG1 st.marr b st.ps.length))
          (Nat.ofDigits (2 ^ bk) (metaG2 st.marr b st.ps.length))
          (Nat.ofDigits (2 ^ bk) (toLimbs bk M z)) (st.marr.getD (META_STRIDE * b + 1) 0) <
          4 * (st.marr.getD (META_STRIDE * b + 1) 0) ^ 2 := by
        unfold secSlotVal; exact Nat.mod_lt _ hcap_pos
      have hps_len : st.ps.length = st.hdr.getD HDR_M 0 := hf.hHash.2.2.2.1
      rw [← hps_len] at hcur
      obtain ⟨e, he_mem, he_eq, _⟩ := hcur.2 _ hslot_lt he_ne
      obtain ⟨he1, he_le, _⟩ := hcur.1 e he_mem
      have hr1_eq : r1 = e := by
        unfold r1 secLookupVal; dsimp only
        dsimp only [P] at he_eq
        have he_k1 : st.pool.getD (4 * (e - 1)) 0 = k1 := he_eq ▸ hk1
        have he_k2 : st.pool.getD (4 * (e - 1) + 1) 0 = k2 := he_eq ▸ hk2
        have he_nz : e ≠ 0 := by omega
        simp only [hcap, ↓reduceIte, he_eq, he_k1, he_k2, he_nz, ne_eq, not_false_eq_true, and_self]
      rw [hr1_eq]
      exact ⟨he1, he_le, he_eq ▸ hk1, he_eq ▸ hk2⟩
    · exact absurd rfl hr1'
  have hr2_sound : ∀ r2, r2 = qTabFind st.qtab st.pool bQ dictBQ k1 k2 → r2 ≠ 0 →
      1 ≤ r2 ∧ r2 ≤ plen ∧
      st.pool.getD (4 * (r2 - 1)) 0 = k1 ∧ st.pool.getD (4 * (r2 - 1) + 1) 0 = k2 := by
    intro r2 hr2 hne
    rw [hr2] at hne ⊢
    obtain ⟨⟨j, hj, hje⟩, hk1, hk2⟩ := (qTabFind_spec st.qtab st.pool bQ dictBQ k1 k2).2 hne
    have hnz : st.qtab.getD (dictBQ * bQ + j) 0 ≠ 0 := hje ▸ hne
    obtain ⟨he1, he_le, _, _⟩ := hf.hQTab_sound bQ hbQ_lt j hj hnz
    rw [hje] at he1 he_le
    exact ⟨he1, he_le, hk1, hk2⟩
  change (if r1 ≠ 0 then r1 else qTabFind st.qtab st.pool bQ dictBQ k1 k2) =
    poolFindIdx st.pool plen k1 k2
  by_cases hpf : poolFindIdx st.pool plen k1 k2 = 0
  · rw [hpf]
    have hnot := (poolFindIdx_spec st.pool plen k1 k2).1 hpf
    have hr1_0 : r1 = 0 := by
      by_contra hne
      obtain ⟨h1, h2, hk1, hk2⟩ := hr1_sound hne
      exact hnot (r1 - 1) (by omega) ⟨hk1, hk2⟩
    simp only [hr1_0, ne_eq, not_true_eq_false, ↓reduceIte]
    by_contra hne
    obtain ⟨h1, h2, hk1, hk2⟩ := hr2_sound _ rfl hne
    exact hnot (qTabFind st.qtab st.pool bQ dictBQ k1 k2 - 1) (by omega) ⟨hk1, hk2⟩
  · set e0 := poolFindIdx st.pool plen k1 k2
    obtain ⟨hlt, hk1, hk2⟩ := (poolFindIdx_spec st.pool plen k1 k2).2 hpf
    have hk1' : st.pool.getD (4 * (e0 - 1)) 0 = k1 := hk1
    have hk2' : st.pool.getD (4 * (e0 - 1) + 1) 0 = k2 := hk2
    by_cases hr1 : r1 = 0
    · simp only [hr1, ne_eq, not_true_eq_false, ↓reduceIte]
      have hr1_0 : r1 = 0 := hr1
      have he0_bh : poolEntryBucketH st e0 = b := by
        unfold poolEntryBucketH poolEntryK1 poolEntryK2 evalKeyBucketH
        rw [hk1', hk2']
      have he0_bq : poolEntryBucketQ st e0 = bQ := by
        unfold poolEntryBucketQ poolEntryK1 poolEntryK2 evalKeyBucketQ
        rw [hk1', hk2']
      have he0_z : poolEntryZ st.hdr st.a1s st.a2s st.pool e0 = z := by
        unfold poolEntryZ; rw [hk1', hk2']
      have he0_be : e0 ∈ bucketEntries st b :=
        mem_bucketEntries.mpr ⟨by omega, by omega, he0_bh⟩
      have he0_not_inst : e0 ∉ installedEntries st b := by
        intro hinst
        have hinst_pos : 1 ≤ st.marr.getD (META_STRIDE * b) 0 := by
          by_contra h0
          have heq0 : st.marr.getD (META_STRIDE * b) 0 = 0 := by omega
          unfold installedEntries at hinst
          rw [heq0, Nat.sub_zero, List.drop_length] at hinst
          simp at hinst
        have hcap_ne : st.marr.getD (META_STRIDE * b + 1) 0 ≠ 0 := by
          rw [hf.hMeta_cap b hb_lt]
          cases hc : (iw.buckets b).capExp with
          | none =>
            have h0 := hf.hMeta_cap_none b hb_lt hc
            have hmi := hf.hMeta_inst b hb_lt
            omega
          | some e => exact (Nat.two_pow_pos e).ne'
        have hcur := hf.hCurTable b hb_lt hcap_ne
        have hslot_eq := (hcur.1 e0 hinst).2.2
        have hps_len : st.ps.length = M := hf.hHash.2.2.2.1
        have hmatch : st.arena.getD (st.marr.getD (META_STRIDE * b + 2) 0 +
            secSlotVal (Nat.ofDigits (2 ^ bk) st.ps)
              (Nat.ofDigits (2 ^ bk) (metaG1 st.marr b st.ps.length))
              (Nat.ofDigits (2 ^ bk) (metaG2 st.marr b st.ps.length))
              (Nat.ofDigits (2 ^ bk) (toLimbs bk M z))
              (st.marr.getD (META_STRIDE * b + 1) 0)) 0 = e0 := by
          rw [htoLimbs_z, hps_len, ← he0_z]
          exact hslot_eq
        have hr1_eq : r1 = e0 := by
          unfold r1 secLookupVal; dsimp only
          simp only [hcap_ne, ↓reduceIte, hmatch, hpf, ne_eq, not_false_eq_true, hk1', hk2', and_self]
        exact hpf (hr1_eq ▸ hr1_0)
      -- Since `e0 ∈ bucketEntries st b` and `e0 ∉ installedEntries st b`, `inActiveQ st e0` holds!
      have he0_inQ : inActiveQ st e0 := by
        unfold inActiveQ
        rw [he0_bh]
        set be := bucketEntries st b
        set pend := st.marr.getD (META_STRIDE * b + 5) 0
        set inst := st.marr.getD (META_STRIDE * b) 0
        by_cases htake : e0 ∈ be.take pend
        · exact Or.inl htake
        · right
          have hdrop : e0 ∈ be.drop pend := by
            have hsp := List.take_append_drop pend be
            rw [← hsp] at he0_be
            exact (List.mem_append.mp he0_be).resolve_left htake
          have hbe_len : be.length = inst + pend +
              (match iw.phase with
               | .copy a bs _ _ | .pickG a bs _ _ _ | .insertG a bs _ _ _ _ _ | .clearG a bs _ _ _ _ =>
                 if a = b then bs else 0
               | .idle | .commit _ _ _ => 0) := by
            dsimp only [be, inst, pend]
            rw [← hf.hBucket_acct b hb_lt, hf.hMeta_inst b hb_lt, hf.hMeta_pend b hb_lt]
            rfl
          have hph := hf.hPhase
          cases hp' : iw.phase with
          | idle =>
            simp only [hp'] at hbe_len
            have hinst_eq : be.length - inst = pend := by omega
            unfold installedEntries at he0_not_inst
            rw [hinst_eq] at he0_not_inst
            exact absurd hdrop he0_not_inst
          | commit a bs rem =>
            simp only [hp'] at hbe_len
            have hinst_eq : be.length - inst = pend := by omega
            unfold installedEntries at he0_not_inst
            rw [hinst_eq] at he0_not_inst
            exact absurd hdrop he0_not_inst
          | copy a bs oi rem =>
            simp only [hp'] at hph hbe_len
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte] at hbe_len
              refine ⟨hph.2.2.1, Or.inl ⟨Or.inl hph.1, ?_⟩⟩
              rw [hph.2.2.2.1]
              have hsp := List.take_append_drop bs (be.drop pend)
              rw [← hsp] at hdrop
              refine (List.mem_append.mp hdrop).resolve_right fun hrem => ?_
              rw [List.drop_drop] at hrem
              have hidx : pend + bs = be.length - inst := by omega
              rw [hidx] at hrem; exact he0_not_inst hrem
            · simp only [hab, ↓reduceIte, add_zero] at hbe_len
              have hinst_eq : be.length - inst = pend := by omega
              unfold installedEntries at he0_not_inst
              rw [hinst_eq] at he0_not_inst; exact absurd hdrop he0_not_inst
          | pickG a bs oi ni td =>
            simp only [hp'] at hph hbe_len
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte] at hbe_len
              refine ⟨hph.2.2.1, Or.inl ⟨Or.inr (Or.inl hph.1), ?_⟩⟩
              rw [hph.2.2.2.1]
              have hsp := List.take_append_drop bs (be.drop pend)
              rw [← hsp] at hdrop
              refine (List.mem_append.mp hdrop).resolve_right fun hrem => ?_
              rw [List.drop_drop] at hrem
              have hidx : pend + bs = be.length - inst := by omega
              rw [hidx] at hrem; exact he0_not_inst hrem
            · simp only [hab, ↓reduceIte, add_zero] at hbe_len
              have hinst_eq : be.length - inst = pend := by omega
              unfold installedEntries at he0_not_inst
              rw [hinst_eq] at he0_not_inst; exact absurd hdrop he0_not_inst
          | insertG a bs oi ni td rem failed =>
            simp only [hp'] at hph hbe_len
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte] at hbe_len
              refine ⟨hph.2.2.1, Or.inl ⟨Or.inr (Or.inr (Or.inl hph.1)), ?_⟩⟩
              rw [hph.2.2.2.1]
              have hsp := List.take_append_drop bs (be.drop pend)
              rw [← hsp] at hdrop
              refine (List.mem_append.mp hdrop).resolve_right fun hrem => ?_
              rw [List.drop_drop] at hrem
              have hidx : pend + bs = be.length - inst := by omega
              rw [hidx] at hrem; exact he0_not_inst hrem
            · simp only [hab, ↓reduceIte, add_zero] at hbe_len
              have hinst_eq : be.length - inst = pend := by omega
              unfold installedEntries at he0_not_inst
              rw [hinst_eq] at he0_not_inst; exact absurd hdrop he0_not_inst
          | clearG a bs oi ni td rem =>
            simp only [hp'] at hph hbe_len
            by_cases hab : a = b
            · subst hab
              simp only [↓reduceIte] at hbe_len
              refine ⟨hph.2.2.1, Or.inl ⟨Or.inr (Or.inr (Or.inr hph.1)), ?_⟩⟩
              rw [hph.2.2.2.1]
              have hsp := List.take_append_drop bs (be.drop pend)
              rw [← hsp] at hdrop
              refine (List.mem_append.mp hdrop).resolve_right fun hrem => ?_
              rw [List.drop_drop] at hrem
              have hidx : pend + bs = be.length - inst := by omega
              rw [hidx] at hrem; exact he0_not_inst hrem
            · simp only [hab, ↓reduceIte, add_zero] at hbe_len
              have hinst_eq : be.length - inst = pend := by omega
              unfold installedEntries at he0_not_inst
              rw [hinst_eq] at he0_not_inst; exact absurd hdrop he0_not_inst
      obtain ⟨j, hj, hje⟩ := hf.hQTab_complete e0 he0_inQ
      rw [he0_bq] at hje
      have hqt_ne : qTabFind st.qtab st.pool bQ dictBQ k1 k2 ≠ 0 := by
        intro hq0
        have hbad := (qTabFind_spec st.qtab st.pool bQ dictBQ k1 k2).1 hq0 j hj
        rw [hje] at hbad
        rcases hbad with h0 | hnk
        · exact hpf h0
        · exact hnk ⟨hk1, hk2⟩
      obtain ⟨h1, h2, ha, hb'⟩ := hr2_sound _ rfl hqt_ne
      exact (poolFindIdx_unique hp.hNodup h1 h2 ha hb').symm
    · simp only [hr1, ne_eq, not_false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, ha, hb'⟩ := hr1_sound hr1
      exact (poolFindIdx_unique hp.hNodup h1 h2 ha hb').symm

/-- Freshly created `DictBigState` with `fallback = 0` satisfies `BigFastInv w k st IdealWorker.empty`. -/
theorem BigFastInv.of_postCreate {w k bWord : ℕ} {st : DictBigState}
    (hk : K0 ≤ k) (hmem_w : dictMemSize k < 2 ^ w)
    (hcr : DictBigPostCreate w k bWord st) (hfb : st.hdr.getD HDR_FALLBACK 0 = 0) :
    BigFastInv w k st IdealWorker.empty := by
  obtain ⟨hwf, hK, _, hMode, _, hPlen, hLogK, hS, hBk, hQ, hAr, hAm, hQh, hQt, hWs, hMb,
    hPow2, hPool, hPN, hMarr, hQueue, hQTab, hWBuf, hArena, hfb_ok⟩ := hcr
  obtain ⟨hHash, _, _, _, _, _, _, hHC, hHQC⟩ := hfb_ok hfb
  have hbe_empty : ∀ b, bucketEntries st b = [] := fun b => by
    unfold bucketEntries; rw [hPlen]; rfl
  refine ⟨hwf, hk, hmem_w, hfb, hK, hMode, by omega, hLogK, hS, hBk, hQ, hAm, hMb,
    hHash, hHC, hHQC, hPow2,
    WorkerInv.empty (dictS k), by omega,
    by rw [hQh]; simp [preCommitBatch, IdealWorker.empty],
    by rw [hQh, hQt]; simp [IdealWorker.empty],
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; rfl,
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; rfl,
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; exact Nat.zero_le _,
    fun _ _ _ he => by simp [IdealWorker.empty] at he,
    fun _ _ _ => rfl,
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; rfl,
    fun _ _ h => by simp [IdealWorker.empty] at h,
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; rfl,
    fun b _ => by rw [hMarr, inv_getD_replicate_zero]; rfl,
    fun b _ => by simp [bucketAccounted, IdealWorker.empty, hbe_empty],
    fun b _ => by rw [hMarr, inv_getD_replicate_zero, hbe_empty]; trivial,
    fun b _ hne => by rw [hMarr, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
    hWs,
    hAr, Nat.zero_le _,
    fun idx _ => by rw [hArena, inv_getD_replicate_zero],
    fun b _ => ⟨fun hne => by rw [hMarr, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
      fun h => by simp [IdealWorker.empty] at h⟩,
    fun b1 _ b2 _ _ => ⟨fun hne => by rw [hMarr, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
      fun _ h => by simp [IdealWorker.empty] at h,
      fun h => by simp [IdealWorker.empty] at h⟩,
    fun hws => by omega,
    fun _ _ h => by simp [IdealWorker.empty] at h,
    fun b _ hne => by rw [hMarr, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
    ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun h => by omega⟩,
    fun bQ _ j _ hne => by rw [hQTab, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
    fun bQ _ j1 _ _ _ hne => by rw [hQTab, inv_getD_replicate_zero] at hne; exact absurd rfl hne,
    fun e hin => by
      unfold inActiveQ at hin
      dsimp only at hin
      rw [hWs, hbe_empty] at hin
      simp at hin⟩

end Vizing.Dict
