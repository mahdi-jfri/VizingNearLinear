module

public import Vizing.DS.ColorCountDef
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Std.ListFacts
public import Vizing.Prob.OracleGlue

/-!
# Counts of colors: counting-sort initialization helpers

The four linear-time phases of initializing `colorCount a M maxC cnt` from an array `cntSrc` of
given counts (`∀ c < M, cnt c ≤ maxC`) in `O(M + maxCount M cnt + 1)` time without extra scratch
memory:

1. `ccInitFreq (a, M, cntSrc)`: copy `cntSrc` into `cntL`, tally `countEq M cnt v` into `ge[v]`,
   and return `mx = maxCount M cnt` in `O(M + 1)`.
2. `ccInitSuffix (a, M, mx)`: turn `ge[0 .. mx]` from `countEq` into `countGE` via reverse
   suffix sums in `O(mx + 1)`.
3. `ccInitPlace (a, M)`: place each color `c` at `idx = M - ge[cnt c]`, writing `ord[idx] := c`,
   `pos[c] := idx`, and decrementing `ge[cnt c]` in `O(M + 1)`.
4. `ccInitShift (a, M, mx)`: restore `ge[0 .. mx]` from `countGE M cnt (v + 1)` back to
   `countGE M cnt v` by shifting right and setting `ge[0] := M` in `O(mx + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Phase 1: frequency tally and maximum -/

/-- Frequency array for the first `c` colors, of length `maxC + 2`. -/
def ccFreqList (maxC c : ℕ) (cnt : ℕ → ℕ) : List ℕ :=
  (List.range (maxC + 2)).map (countEq c cnt)

@[simp, sep_len] theorem length_ccFreqList (maxC c : ℕ) (cnt : ℕ → ℕ) :
    (ccFreqList maxC c cnt).length = maxC + 2 := by
  simp [ccFreqList]

theorem ccFreqList_zero (maxC : ℕ) (cnt : ℕ → ℕ) :
    ccFreqList maxC 0 cnt = List.replicate (maxC + 2) 0 := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  simp [ccFreqList, countEq]

theorem countEq_le (c : ℕ) (cnt : ℕ → ℕ) (v : ℕ) : countEq c cnt v ≤ c := by
  unfold countEq
  exact (Finset.card_filter_le _ _).trans (Finset.card_range c).le

theorem countEq_succ (c : ℕ) (cnt : ℕ → ℕ) (v : ℕ) :
    countEq (c + 1) cnt v = if v = cnt c then countEq c cnt v + 1 else countEq c cnt v := by
  unfold countEq
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : cnt c = v
  · simp only [h, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp)]
  · simp only [h, Ne.symm h, ↓reduceIte]

theorem countEq_lt_of_lt {x y : ℕ} {cnt : ℕ → ℕ} (hxy : x < y) :
    countEq x cnt (cnt x) < countEq y cnt (cnt x) := by
  unfold countEq
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨fun z hz => ?_, fun heq => ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_range] at hz ⊢
    exact ⟨lt_trans hz.1 hxy, hz.2⟩
  · have hm : x ∈ (Finset.range y).filter (fun z => cnt z = cnt x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hxy, rfl⟩
    rw [← heq] at hm
    have := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    omega

theorem set_ccFreqList (maxC c : ℕ) (cnt : ℕ → ℕ) (hv : cnt c ≤ maxC) :
    (ccFreqList maxC c cnt).set (cnt c) ((ccFreqList maxC c cnt)[cnt c]'(by simp; wr_omega) + 1) =
      ccFreqList maxC (c + 1) cnt := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  rw [List.getElem_set]
  simp only [ccFreqList, List.getElem_map, List.getElem_range, countEq_succ]
  by_cases h : cnt c = v
  · subst h; simp
  · simp [h, Ne.symm h]

theorem maxCount_succ (c : ℕ) (cnt : ℕ → ℕ) :
    maxCount (c + 1) cnt = max (maxCount c cnt) (cnt c) := by
  refine le_antisymm ?_ ?_
  · refine maxCount_le_of_forall fun x hx => ?_
    by_cases hxc : x < c
    · exact le_trans (le_maxCount hxc) (le_max_left _ _)
    · have heq : x = c := by wr_omega
      subst heq; exact le_max_right _ _
  · exact max_le (maxCount_le_of_forall fun x hx => le_maxCount (by wr_omega))
      (le_maxCount (Nat.lt_succ_self c))

wram_def ccInitFreq (a, M, cntSrc) {
  mx := 0
  for c in 0 .. M {
    v := mem[cntSrc + c]
    mem[a + 2 + c] := v
    mem[a + 2 + 3 * M + v] := mem[a + 2 + 3 * M + v] + 1
    if mx < v {
      mx := v
    }
  }
  return mx
}

/-- Specification of Phase 1 (`ccInitFreq`). -/
def ccInitFreqSpec : Spec (ℕ × List ℕ) where
  pre := fun (maxC, srcL) args => ⨆ (a : ℕ) (cntSrc : ℕ),
    ⌜args = [a, srcL.length, cntSrc] ∧ (∀ c < srcL.length, srcL.getD c 0 ≤ maxC)⌝ *
    Assn.list cntSrc srcL *
    Assn.list (a + 2) (List.replicate srcL.length 0) *
    Assn.list (a + 2 + 3 * srcL.length) (List.replicate (maxC + 2) 0)
  post := fun (maxC, srcL) args v => ⨆ (a : ℕ) (cntSrc : ℕ),
    ⌜args = [a, srcL.length, cntSrc] ∧ v = maxCount srcL.length (fun c => srcL.getD c 0)⌝ *
    Assn.list cntSrc srcL *
    Assn.list (a + 2) srcL *
    Assn.list (a + 2 + 3 * srcL.length) (ccFreqList maxC srcL.length (fun c => srcL.getD c 0))

theorem ccInitFreq_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitFreq) :
    MeetsPriv w p f (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30) := by
  intro isPriv
  sep_enter ⟨maxC, srcL⟩ with hle
  sep_words
  have hge_end := hwords_3 (List.ne_nil_of_length_pos (by simp))
  simp only [List.length_replicate] at hge_end
  have h3 : 3 < 2 ^ w := by wr_omega
  let cnt : ℕ → ℕ := fun c => srcL.getD c 0
  have hfreq0 : List.replicate (maxC + 2) 0 = ccFreqList maxC 0 cnt := (ccFreqList_zero maxC cnt).symm
  rw [hfreq0]
  sep_run
  sep_for (fun c (v : ℕ) =>
    ⟨[a, srcL.length, cntSrc, maxCount c cnt, c, v], (), c ≤ srcL.length,
      50 * (srcL.length - c) + 4,
      [Assn.list cntSrc srcL,
       Assn.list (a + 2) (srcL.take c ++ List.replicate (srcL.length - c) 0),
       Assn.list (a + 2 + 3 * srcL.length) (ccFreqList maxC c cnt)]⟩) with v
  · have hvc : srcL[c]'(by wr_omega) = cnt c := (List.getD_eq_getElem _ _ hhi).symm
    have hvc_le : cnt c ≤ maxC := hle c hhi
    have hfl : (ccFreqList maxC c cnt).length = maxC + 2 := length_ccFreqList maxC c cnt
    have hf_le : (ccFreqList maxC c cnt)[cnt c]'(by wr_omega) < srcL.length := by
      simp only [ccFreqList, List.getElem_map, List.getElem_range]
      exact lt_of_le_of_lt (countEq_le c cnt (cnt c)) hhi
    have hset_src : (srcL.take c ++ List.replicate (srcL.length - c) 0).set c (cnt c) =
        srcL.take (c + 1) ++ List.replicate (srcL.length - (c + 1)) 0 := by
      rw [← hvc]
      have hrep : List.replicate (srcL.length - c) 0 = (List.replicate srcL.length 0).drop c := by
        simp
      have hrep1 : List.replicate (srcL.length - (c + 1)) 0 =
          (List.replicate srcL.length 0).drop (c + 1) := by simp
      rw [hrep, hrep1]
      exact set_take_append_drop hhi (by simp) rfl
    sep_step
    rw [hvc]
    sep_run
    · exact set_ccFreqList maxC c cnt hvc_le
    · rw [maxCount_succ]; exact (max_eq_right (le_of_lt hcond)).symm
    · exact set_ccFreqList maxC c cnt hvc_le
    · rw [maxCount_succ]; exact (max_eq_left hcond).symm
  · sep_run

theorem ccInitFreq_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitFreq) :
    Meets w p f (ccInitFreqSpec.withCost fun x _ => 65 * x.2.length + 30) :=
  (ccInitFreq_meetsPriv hp).meets

/-! ### Phase 2: suffix sums turning `countEq` into `countGE` -/

/-- `ge` array during Phase 2: entries `< k` hold `countEq`, entries `≥ k` hold `countGE`. -/
def ccSuffixList (maxC M : ℕ) (cnt : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range (maxC + 2)).map fun v => if v < k then countEq M cnt v else countGE M cnt v

@[simp, sep_len] theorem length_ccSuffixList (maxC M : ℕ) (cnt : ℕ → ℕ) (k : ℕ) :
    (ccSuffixList maxC M cnt k).length = maxC + 2 := by
  simp [ccSuffixList]

theorem ccSuffixList_top (maxC M : ℕ) (cnt : ℕ → ℕ) :
    ccSuffixList maxC M cnt (maxCount M cnt + 1) = ccFreqList maxC M cnt := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  simp only [ccSuffixList, ccFreqList, List.getElem_map, List.getElem_range]
  split_ifs with hv
  · rfl
  · have hgt : ∀ c < M, cnt c < v := fun c hc => by
      have := le_maxCount (cnt := cnt) hc; wr_omega
    have hge0 : countGE M cnt v = 0 := countGE_eq_zero_of_gt hgt
    have heq0 : countEq M cnt v = 0 := by
      have := countGE_eq_countEq_add_succ M cnt v; wr_omega
    rw [hge0, heq0]

theorem ccSuffixList_zero (maxC M : ℕ) (cnt : ℕ → ℕ) :
    ccSuffixList maxC M cnt 0 = (List.range (maxC + 2)).map (countGE M cnt) := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  simp [ccSuffixList]

theorem set_ccSuffixList (maxC M : ℕ) (cnt : ℕ → ℕ) {k : ℕ} (hk : k ≤ maxC) :
    (ccSuffixList maxC M cnt (k + 1)).set k
      ((ccSuffixList maxC M cnt (k + 1))[k]'(by simp; wr_omega) +
        (ccSuffixList maxC M cnt (k + 1))[k + 1]'(by simp; wr_omega)) =
      ccSuffixList maxC M cnt k := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  rw [List.getElem_set]
  simp only [ccSuffixList, List.getElem_map, List.getElem_range]
  by_cases hkv : k = v
  · subst hkv
    simp only [↓reduceIte, Nat.lt_succ_self, lt_irrefl, ← countGE_eq_countEq_add_succ]
  · simp only [hkv, ↓reduceIte]
    have hiff : v < k + 1 ↔ v < k := by wr_omega
    simp only [hiff]

wram_def ccInitSuffix (a, M, mx) {
  k := mx + 1
  while 0 < k {
    k := k - 1
    mem[a + 2 + 3 * M + k] := mem[a + 2 + 3 * M + k] + mem[a + 2 + 3 * M + k + 1]
  }
  return 0
}

/-- Specification of Phase 2 (`ccInitSuffix`). -/
def ccInitSuffixSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ),
    ⌜args = [a, M, maxCount M cnt] ∧ (∀ c < M, cnt c ≤ maxC)⌝ *
    Assn.list (a + 2 + 3 * M) (ccFreqList maxC M cnt)
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ),
    ⌜args = [a, M, maxCount M cnt] ∧ v = 0⌝ *
    Assn.list (a + 2 + 3 * M) ((List.range (maxC + 2)).map (countGE M cnt))

theorem ccInitSuffix_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitSuffix) :
    MeetsPriv w p f (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hle
  sep_words
  have hge_end := hwords (List.ne_nil_of_length_pos (by simp))
  simp only [length_ccFreqList] at hge_end
  have hmx_le : maxCount M cnt ≤ maxC := maxCount_le_of_forall hle
  have h3 : 3 < 2 ^ w := by wr_omega
  rw [← ccSuffixList_top maxC M cnt]
  sep_run
  sep_while
    (fun k : ℕ =>
      (⟨[a, M, maxCount M cnt, k], (), k ≤ maxCount M cnt + 1, 50 * k + 12,
        [Assn.list (a + 2 + 3 * M) (ccSuffixList maxC M cnt k)]⟩ : OSInv Unit))
    (fun k => k) from (maxCount M cnt + 1) with k
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by wr_omega⟩
    have hj_le : j ≤ maxC := by wr_omega
    have hsum_lt : (ccSuffixList maxC M cnt (j + 1))[j]'(by simp; wr_omega) +
        (ccSuffixList maxC M cnt (j + 1))[j + 1]'(by simp; wr_omega) < 2 ^ w := by
      simp only [ccSuffixList, List.getElem_map, List.getElem_range, Nat.lt_succ_self,
        lt_irrefl, ↓reduceIte, ← countGE_eq_countEq_add_succ]
      exact lt_of_le_of_lt (countGE_le M cnt j) (by wr_omega)
    sep_run
    exact set_ccSuffixList maxC M cnt hj_le
  · have hk0 : k = 0 := by wr_omega
    subst hk0
    rw [ccSuffixList_zero]
    sep_run

theorem ccInitSuffix_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitSuffix) :
    Meets w p f (ccInitSuffixSpec.withCost fun x _ => 50 * maxCount x.1 x.2.2 + 75) :=
  (ccInitSuffix_meetsPriv hp).meets

/-! ### Phase 3: placement into `ord` and `pos` -/

/-- Exact target slot of color `x` in the sorted order `ord`. -/
def ccTargetIdx (M : ℕ) (cnt : ℕ → ℕ) (x : ℕ) : ℕ :=
  M - countGE M cnt (cnt x) + countEq x cnt (cnt x)

theorem ccTargetIdx_bounds {M : ℕ} {cnt : ℕ → ℕ} {x : ℕ} (hx : x < M) :
    M - countGE M cnt (cnt x) ≤ ccTargetIdx M cnt x ∧
    ccTargetIdx M cnt x < M - countGE M cnt (cnt x + 1) := by
  have hlt := countEq_lt_of_lt (cnt := cnt) hx
  have hge := countGE_eq_countEq_add_succ M cnt (cnt x)
  have hle := countGE_le M cnt (cnt x)
  unfold ccTargetIdx
  constructor <;> wr_omega

theorem ccTargetIdx_lt {M : ℕ} {cnt : ℕ → ℕ} {x : ℕ} (hx : x < M) :
    ccTargetIdx M cnt x < M :=
  lt_of_lt_of_le (ccTargetIdx_bounds hx).2 (Nat.sub_le _ _)

theorem ccTargetIdx_inj {M : ℕ} {cnt : ℕ → ℕ} {x y : ℕ} (hx : x < M) (hy : y < M)
    (heq : ccTargetIdx M cnt x = ccTargetIdx M cnt y) : x = y := by
  rcases lt_trichotomy (cnt x) (cnt y) with hlt | hceq | hgt
  · have hb1 := (ccTargetIdx_bounds (cnt := cnt) hx).2
    have hb2 := (ccTargetIdx_bounds (cnt := cnt) hy).1
    have hanti : countGE M cnt (cnt y) ≤ countGE M cnt (cnt x + 1) := countGE_anti hlt
    wr_omega
  · have heq' : countEq x cnt (cnt x) = countEq y cnt (cnt x) := by
      unfold ccTargetIdx at heq; rw [← hceq] at heq; wr_omega
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · have := countEq_lt_of_lt (cnt := cnt) hxy; wr_omega
    · rfl
    · have := countEq_lt_of_lt (cnt := cnt) hyx; rw [← hceq] at this; wr_omega
  · have hb1 := (ccTargetIdx_bounds (cnt := cnt) hy).2
    have hb2 := (ccTargetIdx_bounds (cnt := cnt) hx).1
    have hanti : countGE M cnt (cnt x) ≤ countGE M cnt (cnt y + 1) := countGE_anti hgt
    wr_omega

theorem ccTargetIdx_surj {M : ℕ} {cnt : ℕ → ℕ} {j : ℕ} (hj : j < M) :
    ∃ x < M, ccTargetIdx M cnt x = j := by
  let f : Fin M → Fin M := fun x => ⟨ccTargetIdx M cnt x.1, ccTargetIdx_lt x.2⟩
  have hinj : Function.Injective f := fun a b hab =>
    Fin.ext (ccTargetIdx_inj a.2 b.2 (congrArg Fin.val hab))
  obtain ⟨x, hx⟩ := Finite.injective_iff_surjective.mp hinj ⟨j, hj⟩
  exact ⟨x.1, x.2, congrArg Fin.val hx⟩

/-- Loop invariant for Phase 3 (`ccInitPlace`) after placing colors `0, …, c - 1`. -/
structure PlaceInv (M maxC : ℕ) (cnt : ℕ → ℕ) (c : ℕ) (ord pos ge : List ℕ) : Prop where
  ord_len : ord.length = M
  pos_len : pos.length = M
  ge_len : ge.length = maxC + 2
  ge_eq : ∀ v ≤ maxC + 1, ge.getD v 0 = countGE M cnt v - countEq c cnt v
  pos_placed : ∀ x < c, pos.getD x 0 = ccTargetIdx M cnt x
  ord_placed : ∀ x < c, ord.getD (ccTargetIdx M cnt x) 0 = x

theorem PlaceInv.init (M maxC : ℕ) (cnt : ℕ → ℕ) :
    PlaceInv M maxC cnt 0 (List.replicate M 0) (List.replicate M 0)
      ((List.range (maxC + 2)).map (countGE M cnt)) where
  ord_len := List.length_replicate
  pos_len := List.length_replicate
  ge_len := by simp
  ge_eq v hv := by
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
    simp [countEq]
  pos_placed _ hx := nomatch hx
  ord_placed _ hx := nomatch hx

theorem PlaceInv.step {M maxC c : ℕ} {cnt : ℕ → ℕ} {ord pos ge : List ℕ}
    (hI : PlaceInv M maxC cnt c ord pos ge) (hc : c < M) (hvc : cnt c ≤ maxC) :
    let v := cnt c
    let g := countGE M cnt v - countEq c cnt v
    let idx := M - g
    PlaceInv M maxC cnt (c + 1) (ord.set idx c) (pos.set c idx) (ge.set v (g - 1)) := by
  intro v g idx
  have hlt_eq : countEq c cnt v < countEq M cnt v := countEq_lt_of_lt hc
  have hge_eq := countGE_eq_countEq_add_succ M cnt v
  have hge_le := countGE_le M cnt v
  have hidx_eq : idx = ccTargetIdx M cnt c := by
    dsimp only [idx, g, ccTargetIdx, v] at *; wr_omega
  have hidx_lt : idx < M := hidx_eq ▸ ccTargetIdx_lt hc
  refine ⟨by simp [hI.ord_len], by simp [hI.pos_len], by simp [hI.ge_len], ?_, ?_, ?_⟩
  · intro k hk
    rw [list_getD_set, hI.ge_len, countEq_succ]
    by_cases hkv : k = v
    · subst hkv; simp only [true_and, show v < maxC + 2 by wr_omega, ↓reduceIte, g, v]; wr_omega
    · simp only [hkv, false_and, ↓reduceIte, show k ≠ cnt c from hkv]; exact hI.ge_eq k hk
  · intro x hx
    rw [list_getD_set, hI.pos_len]
    by_cases hxc : x = c
    · subst hxc; simp only [true_and, hc, ↓reduceIte, hidx_eq]
    · simp only [hxc, false_and, ↓reduceIte]; exact hI.pos_placed x (by wr_omega)
  · intro x hx
    rw [list_getD_set, hI.ord_len]
    by_cases hxc : x = c
    · subst hxc; simp only [hidx_eq, true_and, ccTargetIdx_lt hc, ↓reduceIte]
    · have hne : ccTargetIdx M cnt x ≠ idx := fun h =>
        hxc (ccTargetIdx_inj (by wr_omega) hc (h.trans hidx_eq))
      simp only [hne, false_and, ↓reduceIte]; exact hI.ord_placed x (by wr_omega)

wram_def ccInitPlace (a, M) {
  for c in 0 .. M {
    v := mem[a + 2 + c]
    g := mem[a + 2 + 3 * M + v]
    idx := M - g
    mem[a + 2 + M + idx] := c
    mem[a + 2 + 2 * M + c] := idx
    mem[a + 2 + 3 * M + v] := g - 1
  }
  return 0
}

/-- Specification of Phase 3 (`ccInitPlace`). -/
def ccInitPlaceSpec : Spec (ℕ × ℕ × List ℕ) where
  pre := fun (M, maxC, cntL) args => ⨆ (a : ℕ),
    ⌜args = [a, M] ∧ cntL.length = M ∧ (∀ c < M, cntL.getD c 0 ≤ maxC)⌝ *
    Assn.list (a + 2) cntL *
    Assn.list (a + 2 + M) (List.replicate M 0) *
    Assn.list (a + 2 + 2 * M) (List.replicate M 0) *
    Assn.list (a + 2 + 3 * M) ((List.range (maxC + 2)).map (countGE M (fun c => cntL.getD c 0)))
  post := fun (M, maxC, cntL) args v => ⨆ (a : ℕ) (ord : List ℕ) (pos : List ℕ) (ge : List ℕ),
    ⌜args = [a, M] ∧ v = 0 ∧ PlaceInv M maxC (fun c => cntL.getD c 0) M ord pos ge⌝ *
    Assn.list (a + 2) cntL *
    Assn.list (a + 2 + M) ord *
    Assn.list (a + 2 + 2 * M) pos *
    Assn.list (a + 2 + 3 * M) ge

theorem ccInitPlace_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitPlace) :
    MeetsPriv w p f (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30) := by
  intro isPriv
  sep_enter ⟨M, maxC, cntL⟩ with hcl hle
  sep_words
  have hge_end := hwords_4 (List.ne_nil_of_length_pos (by simp))
  simp only [List.length_map, List.length_range] at hge_end
  have h3 : 3 < 2 ^ w := by wr_omega
  let cnt : ℕ → ℕ := fun c => cntL.getD c 0
  have hinit := PlaceInv.init M maxC cnt
  sep_for (fun c (s : List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ) =>
    ⟨[a, M, c, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2], (),
      c ≤ M ∧ PlaceInv M maxC cnt c s.1 s.2.1 s.2.2.1,
      80 * (M - c) + 4,
      [Assn.list (a + 2) cntL, Assn.list (a + 2 + M) s.1,
       Assn.list (a + 2 + 2 * M) s.2.1, Assn.list (a + 2 + 3 * M) s.2.2.1]⟩)
    with ⟨ord, pos, ge, v0, g0, idx0⟩
  · have hol := hinv_1.ord_len
    have hpl := hinv_1.pos_len
    have hgl := hinv_1.ge_len
    have hvc : cntL[c]'(by wr_omega) = cnt c := (List.getD_eq_getElem _ _ (by wr_omega)).symm
    have hvc_le : cnt c ≤ maxC := hle c hhi
    have hge_eq : ge[cnt c]'(by wr_omega) = countGE M cnt (cnt c) - countEq c cnt (cnt c) := by
      have := hinv_1.ge_eq (cnt c) (by wr_omega)
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at this
    have hlt_eq : countEq c cnt (cnt c) < countEq M cnt (cnt c) := countEq_lt_of_lt hhi
    have hge_rel := countGE_eq_countEq_add_succ M cnt (cnt c)
    have hge_le := countGE_le M cnt (cnt c)
    have hstep := hinv_1.step hhi hvc_le
    dsimp only at hstep
    sep_step
    rw [hvc]
    sep_step
    subst hg
    rw [hge_eq]
    sep_step
    subst hidx
    sep_run
  · sep_run

theorem ccInitPlace_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitPlace) :
    Meets w p f (ccInitPlaceSpec.withCost fun x _ => 95 * x.1 + 30) :=
  (ccInitPlace_meetsPriv hp).meets

/-! ### Phase 4: right-shift `ge` back to `countGE` -/

/-- `ge` array during Phase 4: entries `≤ k` hold `countGE (v + 1)`, entries `> k` hold `countGE v`. -/
def ccShiftList (maxC M : ℕ) (cnt : ℕ → ℕ) (k : ℕ) : List ℕ :=
  (List.range (maxC + 2)).map fun v => if v ≤ k then countGE M cnt (v + 1) else countGE M cnt v

@[simp, sep_len] theorem length_ccShiftList (maxC M : ℕ) (cnt : ℕ → ℕ) (k : ℕ) :
    (ccShiftList maxC M cnt k).length = maxC + 2 := by
  simp [ccShiftList]

theorem ccShiftList_of_placeInv {M maxC : ℕ} {cnt : ℕ → ℕ} {ord pos ge : List ℕ}
    (hI : PlaceInv M maxC cnt M ord pos ge) :
    ge = ccShiftList maxC M cnt (maxCount M cnt) := by
  refine List.ext_getElem (by simp [hI.ge_len]) fun v hv₁ hv₂ => ?_
  have hv_le : v ≤ maxC + 1 := by rw [hI.ge_len] at hv₁; wr_omega
  have hg := hI.ge_eq v hv_le
  rw [List.getD_eq_getElem _ _ hv₁] at hg
  rw [hg]
  simp only [ccShiftList, List.getElem_map, List.getElem_range]
  have hrel := countGE_eq_countEq_add_succ M cnt v
  split_ifs with hv
  · wr_omega
  · have hgt : ∀ c < M, cnt c < v := fun c hc => by
      have := le_maxCount (cnt := cnt) hc; wr_omega
    have hge0 : countGE M cnt v = 0 := countGE_eq_zero_of_gt hgt
    wr_omega

theorem set_ccShiftList (maxC M : ℕ) (cnt : ℕ → ℕ) {k : ℕ} (hk0 : 0 < k) (hk : k ≤ maxC) :
    (ccShiftList maxC M cnt k).set k
      ((ccShiftList maxC M cnt k)[k - 1]'(by simp; wr_omega)) =
      ccShiftList maxC M cnt (k - 1) := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  rw [List.getElem_set]
  simp only [ccShiftList, List.getElem_map, List.getElem_range]
  by_cases hkv : k = v
  · subst hkv
    have h1 : k - 1 ≤ k := by wr_omega
    have h2 : ¬(k ≤ k - 1) := by wr_omega
    simp only [↓reduceIte, h1, h2, show k - 1 + 1 = k by wr_omega]
  · simp only [hkv, ↓reduceIte]
    have hiff : v ≤ k ↔ v ≤ k - 1 := by wr_omega
    simp only [hiff]

theorem set_zero_ccShiftList_zero (maxC M : ℕ) (cnt : ℕ → ℕ) :
    (ccShiftList maxC M cnt 0).set 0 M = (List.range (maxC + 2)).map (countGE M cnt) := by
  refine List.ext_getElem (by simp) fun v hv₁ hv₂ => ?_
  rw [List.getElem_set]
  simp only [ccShiftList, List.getElem_map, List.getElem_range]
  by_cases hv0 : v = 0
  · subst hv0; simp [countGE_zero]
  · have hne : 0 ≠ v := Ne.symm hv0
    have hnot : ¬(v ≤ 0) := by wr_omega
    simp only [hne, hnot, ↓reduceIte]

wram_def ccInitShift (a, M, mx) {
  k := mx
  while 0 < k {
    mem[a + 2 + 3 * M + k] := mem[a + 2 + 3 * M + k - 1]
    k := k - 1
  }
  mem[a + 2 + 3 * M] := M
  return 0
}

/-- Specification of Phase 4 (`ccInitShift`). -/
def ccInitShiftSpec : Spec (ℕ × ℕ × (ℕ → ℕ)) where
  pre := fun (M, maxC, cnt) args => ⨆ (a : ℕ),
    ⌜args = [a, M, maxCount M cnt] ∧ (∀ c < M, cnt c ≤ maxC)⌝ *
    Assn.list (a + 2 + 3 * M) (ccShiftList maxC M cnt (maxCount M cnt))
  post := fun (M, maxC, cnt) args v => ⨆ (a : ℕ),
    ⌜args = [a, M, maxCount M cnt] ∧ v = 0⌝ *
    Assn.list (a + 2 + 3 * M) ((List.range (maxC + 2)).map (countGE M cnt))

theorem ccInitShift_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitShift) :
    MeetsPriv w p f (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40) := by
  intro isPriv
  sep_enter ⟨M, maxC, cnt⟩ with hle
  sep_words
  have hge_end := hwords (List.ne_nil_of_length_pos (by simp))
  simp only [length_ccShiftList] at hge_end
  have hmx_le : maxCount M cnt ≤ maxC := maxCount_le_of_forall hle
  have h3 : 3 < 2 ^ w := by wr_omega
  sep_run
  sep_while
    (fun k : ℕ =>
      (⟨[a, M, maxCount M cnt, k], (), k ≤ maxCount M cnt, 45 * k + 25,
        [Assn.list (a + 2 + 3 * M) (ccShiftList maxC M cnt k)]⟩ : OSInv Unit))
    (fun k => k) from (maxCount M cnt) with k
  · have hk_le : k ≤ maxC := by wr_omega
    sep_run
    exact set_ccShiftList maxC M cnt hcond hk_le
  · have hk0 : k = 0 := by wr_omega
    subst hk0
    sep_run
    exact set_zero_ccShiftList_zero maxC M cnt

theorem ccInitShift_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some ccInitShift) :
    Meets w p f (ccInitShiftSpec.withCost fun x _ => 45 * maxCount x.1 x.2.2 + 40) :=
  (ccInitShift_meetsPriv hp).meets

/-- Combine `PlaceInv` at `c = M` with the restored `ge` array to obtain `ColorCountInv`. -/
theorem colorCountInv_of_placeInv {M maxC : ℕ} {cntL ord pos ge : List ℕ}
    (hcl : cntL.length = M) (hle : ∀ c < M, cntL.getD c 0 ≤ maxC)
    (hP : PlaceInv M maxC (fun c => cntL.getD c 0) M ord pos ge) :
    ColorCountInv M maxC (fun c => cntL.getD c 0) cntL ord pos
      ((List.range (maxC + 2)).map (countGE M (fun c => cntL.getD c 0))) := by
  let cnt : ℕ → ℕ := fun c => cntL.getD c 0
  refine ⟨hle, hcl, hP.ord_len, hP.pos_len, by simp, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := ccTargetIdx_surj (cnt := cnt) hi
    rw [hP.ord_placed x hx]; exact hx
  · intro c hc
    rw [hP.pos_placed c hc]; exact ccTargetIdx_lt hc
  · intro c hc
    rw [hP.pos_placed c hc, hP.ord_placed c hc]
  · intro i hi
    obtain ⟨x, hx, rfl⟩ := ccTargetIdx_surj (cnt := cnt) hi
    rw [hP.ord_placed x hx, hP.pos_placed x hx]
  · intro v hv
    rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_map, List.getElem_range]
  · intro i hi v hv
    obtain ⟨x, hx, rfl⟩ := ccTargetIdx_surj (cnt := cnt) hi
    rw [hP.ord_placed x hx]
    have hb := ccTargetIdx_bounds (cnt := cnt) hx
    constructor
    · intro hle'
      by_contra hlt
      have hge1 : cnt x + 1 ≤ v := by dsimp only [cnt] at *; wr_omega
      have hanti : countGE M cnt v ≤ countGE M cnt (cnt x + 1) := countGE_anti hge1
      dsimp only [cnt] at *; wr_omega
    · intro hvx
      have hanti : countGE M cnt (cnt x) ≤ countGE M cnt v := countGE_anti hvx
      dsimp only [cnt] at *; wr_omega

end Vizing
