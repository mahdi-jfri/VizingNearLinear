module

public import Vizing.DS.IdxSetDef
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Counts of colors, least common first: definitions and invariants

Maintains counts `cnt : ℕ → ℕ` for colors `{0, …, M - 1}` (e.g., `M = Δ + 2` for `[Δ + 1] ∪ {⊥}`
with `0` for `⊥` in Section 9 and Lemma 10.4, or `M = Δ` for `[Δ]` in Lemma 3.2), with all counts
bounded by `maxC`:

* `O(1)` branchless increment and decrement of one color's count.
* `O(1)` lookup of a color's count and of the `r`-th least common color.
* `O(j + 1)` extraction of the `j` least common colors, certified to be `j` distinct colors in
  `{0, …, M - 1}` whose counts are all `≤` the count of every color outside them.
* `O(M + total + 1)` initialization from given counts (in fact `O(M + max_c cnt(c) + 1)`) and
  `O(M + 1)` zero-initialization.
* `O(M + total + 1)` clear returning all `3 * M + maxC + 4` cells completely zeroed (`Assn.free`).

Memory layout at base address `a` (`3 * M + maxC + 4` cells):
* `a`: `M` (number of colors)
* `a + 1`: `maxC` (maximum count supported)
* `a + 2 .. a + 2 + M - 1`: `cntL`, holding `cnt c` for `c < M`
* `a + 2 + M .. a + 2 + 2 * M - 1`: `ord`, a permutation of `0, …, M - 1` sorted in non-decreasing
  order of `cnt`
* `a + 2 + 2 * M .. a + 2 + 3 * M - 1`: `pos`, the inverse permutation (`ord[pos[c]] = c`)
* `a + 2 + 3 * M .. a + 2 + 3 * M + maxC + 1`: `ge` (length `maxC + 2`), where
  `ge[v] = |{c < M | v ≤ cnt c}|`.

Using `ge[v]` instead of the prefix counts `|{c < M | cnt c < v}|` keeps `ge[v] = 0` for all
`v > max_c cnt c`, so initialization and clear never scan past `max_c cnt c ≤ total` even when
`maxC` is larger than `total`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Count statistics -/

/-- Number of colors `c < M` with count at least `v`. -/
def countGE (M : ℕ) (cnt : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.range M).filter fun c => v ≤ cnt c).card

/-- Number of colors `c < M` with count equal to `v`. -/
def countEq (M : ℕ) (cnt : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.range M).filter fun c => cnt c = v).card

/-- Sum of counts of colors `0, …, M - 1`. -/
def totalCount (M : ℕ) (cnt : ℕ → ℕ) : ℕ :=
  ∑ c ∈ Finset.range M, cnt c

/-- Maximum count among colors `0, …, M - 1` (`0` if `M = 0`). -/
def maxCount (M : ℕ) (cnt : ℕ → ℕ) : ℕ :=
  ((List.range M).map cnt).foldr max 0

theorem countGE_le (M : ℕ) (cnt : ℕ → ℕ) (v : ℕ) : countGE M cnt v ≤ M := by
  unfold countGE
  exact (Finset.card_filter_le _ _).trans (Finset.card_range M).le

theorem countGE_zero (M : ℕ) (cnt : ℕ → ℕ) : countGE M cnt 0 = M := by
  unfold countGE
  simp

theorem countGE_anti {M : ℕ} {cnt : ℕ → ℕ} {u v : ℕ} (huv : u ≤ v) :
    countGE M cnt v ≤ countGE M cnt u := by
  unfold countGE
  refine Finset.card_le_card fun c hc => ?_
  simp only [Finset.mem_filter] at hc ⊢
  exact ⟨hc.1, le_trans huv hc.2⟩

theorem countGE_eq_countEq_add_succ (M : ℕ) (cnt : ℕ → ℕ) (v : ℕ) :
    countGE M cnt v = countEq M cnt v + countGE M cnt (v + 1) := by
  unfold countGE countEq
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext c; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩; by_cases h : cnt c = v
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, by omega⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨h1, by omega⟩
  · exact Finset.disjoint_filter.2 fun c _ h1 h2 => by omega

theorem countGE_eq_zero_of_gt {M : ℕ} {cnt : ℕ → ℕ} {v : ℕ} (h : ∀ c < M, cnt c < v) :
    countGE M cnt v = 0 := by
  unfold countGE
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c hc
  have := h c (Finset.mem_range.mp hc)
  omega

theorem countGE_lt_of_exists_lt {M : ℕ} {cnt : ℕ → ℕ} {v c : ℕ} (hc : c < M) (hlt : cnt c < v) :
    countGE M cnt v < M := by
  unfold countGE
  have hss : (Finset.range M).filter (fun x => v ≤ cnt x) ⊂ Finset.range M := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
    have hm : c ∈ (Finset.range M).filter (fun x => v ≤ cnt x) := by
      rw [heq]; exact Finset.mem_range.mpr hc
    have := (Finset.mem_filter.mp hm).2
    omega
  calc ((Finset.range M).filter fun x => v ≤ cnt x).card
      < (Finset.range M).card := Finset.card_lt_card hss
    _ = M := Finset.card_range M

theorem countGE_pos_of_exists_ge {M : ℕ} {cnt : ℕ → ℕ} {v c : ℕ} (hc : c < M) (hge : v ≤ cnt c) :
    0 < countGE M cnt v := by
  unfold countGE
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, hge⟩⟩

theorem countGE_inc {M : ℕ} {cnt : ℕ → ℕ} {c : ℕ} (hc : c < M) (k : ℕ) :
    countGE M (Function.update cnt c (cnt c + 1)) k =
      if k = cnt c + 1 then countGE M cnt k + 1 else countGE M cnt k := by
  unfold countGE
  by_cases hk : k = cnt c + 1
  · subst hk
    simp only [↓reduceIte]
    have hnot : c ∉ (Finset.range M).filter (fun x => cnt c + 1 ≤ cnt x) := by
      simp
    rw [← Finset.card_insert_of_notMem hnot]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    by_cases hxc : x = c
    · subst hxc; simp [hc]
    · simp [hxc]
  · simp only [hk, ↓reduceIte]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hxc : x = c
    · subst hxc; simp only [Function.update_self]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · simp [Function.update_of_ne hxc]

theorem countGE_dec {M : ℕ} {cnt : ℕ → ℕ} {c : ℕ} (hc : c < M) (hpos : 0 < cnt c) (k : ℕ) :
    countGE M (Function.update cnt c (cnt c - 1)) k =
      if k = cnt c then countGE M cnt k - 1 else countGE M cnt k := by
  unfold countGE
  by_cases hk : k = cnt c
  · subst hk
    simp only [↓reduceIte]
    have hmem : c ∈ (Finset.range M).filter (fun x => cnt c ≤ cnt x) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hc, le_rfl⟩
    rw [← Finset.card_erase_of_mem hmem]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_range]
    by_cases hxc : x = c
    · subst hxc; simp only [Function.update_self, ne_eq, not_true_eq_false, false_and, iff_false]
      omega
    · simp [hxc]
  · simp only [hk, ↓reduceIte]
    congr 1; ext x
    simp only [Finset.mem_filter, Finset.mem_range]
    by_cases hxc : x = c
    · subst hxc; simp only [Function.update_self]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by omega⟩
    · simp [Function.update_of_ne hxc]

private theorem foldr_max_ge_mem (l : List ℕ) (x : ℕ) (hx : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => exact nomatch hx
  | cons y ys ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_max_left _ _
    · exact le_trans (ih hx) (le_max_right _ _)

private theorem foldr_max_le (l : List ℕ) (B : ℕ) (h : ∀ x ∈ l, x ≤ B) : l.foldr max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y ys ih =>
    simp only [List.foldr_cons]
    exact max_le (h y (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem y hx))

theorem le_maxCount {M : ℕ} {cnt : ℕ → ℕ} {c : ℕ} (hc : c < M) : cnt c ≤ maxCount M cnt :=
  foldr_max_ge_mem _ _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩)

theorem maxCount_le_of_forall {M : ℕ} {cnt : ℕ → ℕ} {B : ℕ} (h : ∀ c < M, cnt c ≤ B) :
    maxCount M cnt ≤ B :=
  foldr_max_le _ B fun x hx => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    exact h c (List.mem_range.mp hc)

theorem maxCount_le_totalCount (M : ℕ) (cnt : ℕ → ℕ) : maxCount M cnt ≤ totalCount M cnt :=
  maxCount_le_of_forall fun _ hc =>
    Finset.single_le_sum (f := cnt) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hc)

theorem maxCount_zero (M : ℕ) : maxCount M (fun _ => 0) = 0 :=
  Nat.eq_zero_of_le_zero (maxCount_le_of_forall fun _ _ => le_rfl)

/-! ### Invariant -/

/-- Full invariant for the sorted color-count arrays `cntL`, `ord`, `pos`, `ge`. -/
structure ColorCountInv (M maxC : ℕ) (cnt : ℕ → ℕ) (cntL ord pos ge : List ℕ) : Prop where
  cnt_le : ∀ c < M, cnt c ≤ maxC
  cntL_len : cntL.length = M
  ord_len : ord.length = M
  pos_len : pos.length = M
  ge_len : ge.length = maxC + 2
  cntL_eq : ∀ c < M, cntL.getD c 0 = cnt c
  ord_lt : ∀ i < M, ord.getD i 0 < M
  pos_lt : ∀ c < M, pos.getD c 0 < M
  ord_pos : ∀ c < M, ord.getD (pos.getD c 0) 0 = c
  pos_ord : ∀ i < M, pos.getD (ord.getD i 0) 0 = i
  ge_eq : ∀ v ≤ maxC + 1, ge.getD v 0 = countGE M cnt v
  ord_bucket : ∀ i < M, ∀ v ≤ maxC + 1, M - countGE M cnt v ≤ i ↔ v ≤ cnt (ord.getD i 0)

theorem ColorCountInv.ord_sorted {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) {i j : ℕ} (hij : i ≤ j) (hj : j < M) :
    cnt (ord.getD i 0) ≤ cnt (ord.getD j 0) := by
  have hi : i < M := lt_of_le_of_lt hij hj
  set v := cnt (ord.getD i 0)
  have hv : v ≤ maxC + 1 := Nat.le_succ_of_le (hI.cnt_le _ (hI.ord_lt i hi))
  have h1 : M - countGE M cnt v ≤ i := (hI.ord_bucket i hi v hv).mpr le_rfl
  exact (hI.ord_bucket j hj v hv).mp (le_trans h1 hij)

theorem ColorCountInv.ord_nodup {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) : ord.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  dsimp only at hij
  have hi : i.1 < M := hI.ord_len ▸ i.2
  have hj : j.1 < M := hI.ord_len ▸ j.2
  have h1 : ord.getD i.1 0 = ord.getD j.1 0 := by
    rw [List.getD_eq_getElem _ _ i.2, List.getD_eq_getElem _ _ j.2]; exact hij
  have h2 := congrArg (fun x => pos.getD x 0) h1
  rw [hI.pos_ord i.1 hi, hI.pos_ord j.1 hj] at h2
  exact Fin.ext h2

/-- The `j` least common colors `ord.take j` are `j` distinct colors in `{0, …, M - 1}`, and every
color in `ord.take j` has count at most the count of every color outside `ord.take j`. -/
theorem ColorCountInv.least_spec {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) {j : ℕ} (hj : j ≤ M) :
    (ord.take j).length = j ∧
    (ord.take j).Nodup ∧
    (∀ c ∈ ord.take j, c < M) ∧
    (∀ c ∈ ord.take j, ∀ c' < M, c' ∉ ord.take j → cnt c ≤ cnt c') := by
  refine ⟨by simp [hI.ord_len, hj], hI.ord_nodup.take, ?_, ?_⟩
  · intro c hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simp only [List.length_take, hI.ord_len] at hi
    rw [List.getElem_take]
    have hlt := hI.ord_lt i (by wr_omega)
    rwa [List.getD_eq_getElem _ _ (by rw [hI.ord_len]; wr_omega)] at hlt
  · intro c hc c' hc' hnot
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    simp only [List.length_take, hI.ord_len] at hi
    have hiM : i < M := by wr_omega
    rw [List.getElem_take]
    have hp : pos.getD c' 0 < M := hI.pos_lt c' hc'
    have hge : j ≤ pos.getD c' 0 := by
      by_contra hlt
      have hplt : pos.getD c' 0 < j := by wr_omega
      have hm : ord[pos.getD c' 0]'(by rw [hI.ord_len]; exact hp) ∈ ord.take j := by
        have := List.getElem_mem (l := ord.take j) (n := pos.getD c' 0)
          (by simp only [List.length_take, hI.ord_len]; wr_omega)
        rwa [List.getElem_take] at this
      have hop := hI.ord_pos c' hc'
      rw [List.getD_eq_getElem _ _ (by rw [hI.ord_len]; exact hp)] at hop
      rw [hop] at hm
      exact hnot hm
    have hsort := hI.ord_sorted (i := i) (j := pos.getD c' 0) (by wr_omega) hp
    rw [hI.ord_pos c' hc', List.getD_eq_getElem _ _ (by rw [hI.ord_len]; exact hiM)] at hsort
    exact hsort

theorem ColorCountInv.cnt_last_eq_maxCount {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) (hM : 0 < M) :
    cnt (ord.getD (M - 1) 0) = maxCount M cnt := by
  refine le_antisymm (le_maxCount (hI.ord_lt (M - 1) (by wr_omega))) ?_
  refine maxCount_le_of_forall fun c hc => ?_
  have hp := hI.pos_lt c hc
  have hsort := hI.ord_sorted (i := pos.getD c 0) (j := M - 1) (by wr_omega) (by wr_omega)
  rwa [hI.ord_pos c hc] at hsort

/-- Initial invariant when all counts are `0`. -/
theorem ColorCountInv.initZero (M maxC : ℕ) :
    ColorCountInv M maxC (fun _ => 0)
      (List.replicate M 0) (List.range M) (List.range M)
      ((List.replicate (maxC + 2) 0).set 0 M) where
  cnt_le _ _ := Nat.zero_le _
  cntL_len := List.length_replicate
  ord_len := List.length_range
  pos_len := List.length_range
  ge_len := by simp
  cntL_eq c hc := by rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_replicate]
  ord_lt i hi := by rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]; exact hi
  pos_lt c hc := by rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_range]; exact hc
  ord_pos c hc := by
    rw [List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_range,
      List.getD_eq_getElem _ _ (by simp [hc]), List.getElem_range]
  pos_ord i hi := by
    rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range,
      List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_range]
  ge_eq v hv := by
    rw [list_getD_set, List.length_replicate]
    by_cases hv0 : v = 0
    · subst hv0; simp [countGE_zero]
    · simp only [hv0, false_and, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ (by simp; wr_omega), List.getElem_replicate,
        countGE_eq_zero_of_gt (fun _ _ => by wr_omega)]
  ord_bucket i hi v hv := by
    by_cases hv0 : v = 0
    · subst hv0; simp [countGE_zero]
    · rw [countGE_eq_zero_of_gt (fun _ _ => by wr_omega), Nat.sub_zero]
      constructor <;> intro h <;> wr_omega

/-- Incrementing `cnt c` (when `cnt c < maxC`) by swapping `c` with the last element of its
equal-count group preserves `ColorCountInv`. -/
theorem ColorCountInv.inc {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) {c : ℕ} (hc : c < M) (hvc : cnt c < maxC) :
    let v := cnt c
    let i := pos.getD c 0
    let last := M - countGE M cnt (v + 1) - 1
    let d := ord.getD last 0
    ColorCountInv M maxC (Function.update cnt c (v + 1))
      (cntL.set c (v + 1))
      ((ord.set i d).set last c)
      ((pos.set d i).set c last)
      (ge.set (v + 1) (countGE M cnt (v + 1) + 1)) := by
  intro v i last d
  have hiM : i < M := hI.pos_lt c hc
  have hge_lt : countGE M cnt (v + 1) < M := countGE_lt_of_exists_lt hc (Nat.lt_succ_self v)
  have hlastM : last < M := by wr_omega
  have hdM : d < M := hI.ord_lt last hlastM
  have hv_le_i : M - countGE M cnt v ≤ i := by
    have := (hI.ord_bucket i hiM v (by wr_omega)).mpr (by rw [hI.ord_pos c hc])
    exact this
  have hi_le_last : i ≤ last := by
    have hnot : ¬(M - countGE M cnt (v + 1) ≤ i) := by
      rw [hI.ord_bucket i hiM (v + 1) (by wr_omega), hI.ord_pos c hc]; wr_omega
    wr_omega
  have hcnt_d : cnt d = v := by
    have h1 : v ≤ cnt d := (hI.ord_bucket last hlastM v (by wr_omega)).mp (le_trans hv_le_i hi_le_last)
    have h2 : ¬(v + 1 ≤ cnt d) := by
      rw [← hI.ord_bucket last hlastM (v + 1) (by wr_omega)]; wr_omega
    wr_omega
  have hd_eq_c_iff : d = c ↔ last = i := by
    constructor
    · intro h
      have := congrArg (fun x => pos.getD x 0) h
      rw [hI.pos_ord last hlastM] at this; exact this
    · intro h; dsimp only [d]; rw [h, hI.ord_pos c hc]
  have hord' : ∀ j < M, ((ord.set i d).set last c).getD j 0 =
      if j = last then c else if j = i then d else ord.getD j 0 := by
    intro j hj
    rw [list_getD_set, list_getD_set, List.length_set, hI.ord_len]
    by_cases hjl : j = last
    · simp [hjl, hlastM]
    · simp only [hjl, false_and, ↓reduceIte]
      by_cases hji : j = i
      · simp [hji, hiM]
      · simp [hji]
  have hpos' : ∀ x < M, ((pos.set d i).set c last).getD x 0 =
      if x = c then last else if x = d then i else pos.getD x 0 := by
    intro x hx
    rw [list_getD_set, list_getD_set, List.length_set, hI.pos_len]
    by_cases hxc : x = c
    · simp [hxc, hc]
    · simp only [hxc, false_and, ↓reduceIte]
      by_cases hxd : x = d
      · simp [hxd, hdM]
      · simp [hxd]
  refine ⟨?_, by simp [hI.cntL_len], by simp [hI.ord_len], by simp [hI.pos_len],
    by simp [hI.ge_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxc : x = c
    · subst hxc; simp only [Function.update_self]; wr_omega
    · rw [Function.update_of_ne hxc]; exact hI.cnt_le x hx
  · intro x hx
    rw [list_getD_set, hI.cntL_len]
    by_cases hxc : x = c
    · subst hxc; simp only [true_and, hc, ↓reduceIte, Function.update_self]
    · simp only [hxc, false_and, ↓reduceIte, Function.update_of_ne hxc]; exact hI.cntL_eq x hx
  · intro j hj
    rw [hord' j hj]
    split_ifs <;> first | exact hc | exact hdM | exact hI.ord_lt j hj
  · intro x hx
    rw [hpos' x hx]
    split_ifs <;> first | exact hlastM | exact hiM | exact hI.pos_lt x hx
  · intro x hx
    rw [hpos' x hx]
    by_cases hxc : x = c
    · subst hxc; simp only [↓reduceIte]; rw [hord' last hlastM]; simp
    · simp only [hxc, ↓reduceIte]
      by_cases hxd : x = d
      · subst hxd; simp only [↓reduceIte]; rw [hord' i hiM]
        by_cases hil : i = last
        · exfalso; exact hxc (hd_eq_c_iff.mpr hil.symm)
        · simp [hil]
      · simp only [hxd, ↓reduceIte]
        have hpx : pos.getD x 0 < M := hI.pos_lt x hx
        rw [hord' (pos.getD x 0) hpx]
        have hne1 : pos.getD x 0 ≠ last := fun heq => hxd (by
          have := congrArg (fun y => ord.getD y 0) heq; rwa [hI.ord_pos x hx] at this)
        have hne2 : pos.getD x 0 ≠ i := fun heq => hxc (by
          have := congrArg (fun y => ord.getD y 0) heq; rwa [hI.ord_pos x hx, hI.ord_pos c hc] at this)
        simp only [hne1, hne2, ↓reduceIte]; exact hI.ord_pos x hx
  · intro j hj
    rw [hord' j hj]
    by_cases hjl : j = last
    · subst hjl; simp only [↓reduceIte]; rw [hpos' c hc]; simp
    · simp only [hjl, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; rw [hpos' d hdM]
        have hne : d ≠ c := fun h => hjl (hd_eq_c_iff.mp h).symm
        simp [hne]
      · simp only [hji, ↓reduceIte]
        have hoj : ord.getD j 0 < M := hI.ord_lt j hj
        rw [hpos' (ord.getD j 0) hoj]
        have hne1 : ord.getD j 0 ≠ c := fun heq => hji (by
          have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj] at this)
        have hne2 : ord.getD j 0 ≠ d := fun heq => hjl (by
          have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj, hI.pos_ord last hlastM] at this)
        simp only [hne1, hne2, ↓reduceIte]; exact hI.pos_ord j hj
  · intro k hk
    rw [list_getD_set, hI.ge_len, countGE_inc hc k]
    by_cases hkv : k = v + 1
    · subst hkv; simp only [true_and, show v + 1 < maxC + 2 by wr_omega, ↓reduceIte, v]
    · simp only [hkv, false_and, ↓reduceIte, show k ≠ cnt c + 1 from hkv]; exact hI.ge_eq k hk
  · intro j hj k hk
    rw [countGE_inc hc k, hord' j hj]
    by_cases hjl : j = last
    · subst hjl
      simp only [↓reduceIte, Function.update_self]
      by_cases hkv : k = v + 1
      · subst hkv; simp only [show v + 1 = cnt c + 1 from rfl, ↓reduceIte]
        dsimp only [v, last] at *; constructor <;> intro _ <;> wr_omega
      · simp only [show k ≠ cnt c + 1 from hkv, ↓reduceIte]
        by_cases hkle : k ≤ v
        · have hanti : countGE M cnt v ≤ countGE M cnt k := countGE_anti hkle
          constructor <;> intro _ <;> wr_omega
        · have hkge : v + 1 ≤ k := by wr_omega
          have hanti : countGE M cnt k ≤ countGE M cnt (v + 1) := countGE_anti hkge
          constructor <;> intro _ <;> wr_omega
    · simp only [hjl, ↓reduceIte]
      have hcnt_same : Function.update cnt c (v + 1) (if j = i then d else ord.getD j 0) =
          cnt (ord.getD j 0) := by
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          have hdc : d ≠ c := fun h => hjl (hd_eq_c_iff.mp h).symm
          rw [Function.update_of_ne hdc, hcnt_d, hI.ord_pos c hc]
        · simp only [hji, ↓reduceIte]
          have hoj : ord.getD j 0 ≠ c := fun heq => hji (by
            have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj] at this)
          rw [Function.update_of_ne hoj]
      rw [hcnt_same, ← hI.ord_bucket j hj k hk]
      by_cases hkv : k = v + 1
      · subst hkv; simp only [show v + 1 = cnt c + 1 from rfl, ↓reduceIte]
        dsimp only [v, last] at *; constructor <;> intro _ <;> wr_omega
      · simp only [show k ≠ cnt c + 1 from hkv, ↓reduceIte]

/-- Decrementing `cnt c` (when `0 < cnt c`) by swapping `c` with the first element of its
equal-count group preserves `ColorCountInv`. -/
theorem ColorCountInv.dec {M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) {c : ℕ} (hc : c < M) (hpos_c : 0 < cnt c) :
    let v := cnt c
    let i := pos.getD c 0
    let first := M - countGE M cnt v
    let d := ord.getD first 0
    ColorCountInv M maxC (Function.update cnt c (v - 1))
      (cntL.set c (v - 1))
      ((ord.set i d).set first c)
      ((pos.set d i).set c first)
      (ge.set v (countGE M cnt v - 1)) := by
  intro v i first d
  have hvc : v ≤ maxC := hI.cnt_le c hc
  have hiM : i < M := hI.pos_lt c hc
  have hge_pos : 0 < countGE M cnt v := countGE_pos_of_exists_ge hc le_rfl
  have hge_le : countGE M cnt v ≤ M := countGE_le M cnt v
  have hfirstM : first < M := by wr_omega
  have hdM : d < M := hI.ord_lt first hfirstM
  have hfirst_le_i : first ≤ i := (hI.ord_bucket i hiM v (by wr_omega)).mpr (by rw [hI.ord_pos c hc])
  have hi_lt_next : i < M - countGE M cnt (v + 1) := by
    by_contra hge
    have h1 := (hI.ord_bucket i hiM (v + 1) (by wr_omega)).mp (by wr_omega)
    rw [hI.ord_pos c hc] at h1; wr_omega
  have hcnt_d : cnt d = v := by
    have h1 : v ≤ cnt d := (hI.ord_bucket first hfirstM v (by wr_omega)).mp le_rfl
    have h2 : ¬(v + 1 ≤ cnt d) := by
      rw [← hI.ord_bucket first hfirstM (v + 1) (by wr_omega)]; wr_omega
    wr_omega
  have hd_eq_c_iff : d = c ↔ first = i := by
    constructor
    · intro h
      have := congrArg (fun x => pos.getD x 0) h
      rw [hI.pos_ord first hfirstM] at this; exact this
    · intro h; dsimp only [d]; rw [h, hI.ord_pos c hc]
  have hord' : ∀ j < M, ((ord.set i d).set first c).getD j 0 =
      if j = first then c else if j = i then d else ord.getD j 0 := by
    intro j hj
    rw [list_getD_set, list_getD_set, List.length_set, hI.ord_len]
    by_cases hjf : j = first
    · simp [hjf, hfirstM]
    · simp only [hjf, false_and, ↓reduceIte]
      by_cases hji : j = i
      · simp [hji, hiM]
      · simp [hji]
  have hpos' : ∀ x < M, ((pos.set d i).set c first).getD x 0 =
      if x = c then first else if x = d then i else pos.getD x 0 := by
    intro x hx
    rw [list_getD_set, list_getD_set, List.length_set, hI.pos_len]
    by_cases hxc : x = c
    · simp [hxc, hc]
    · simp only [hxc, false_and, ↓reduceIte]
      by_cases hxd : x = d
      · simp [hxd, hdM]
      · simp [hxd]
  refine ⟨?_, by simp [hI.cntL_len], by simp [hI.ord_len], by simp [hI.pos_len],
    by simp [hI.ge_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    by_cases hxc : x = c
    · subst hxc; simp only [Function.update_self]; wr_omega
    · rw [Function.update_of_ne hxc]; exact hI.cnt_le x hx
  · intro x hx
    rw [list_getD_set, hI.cntL_len]
    by_cases hxc : x = c
    · subst hxc; simp only [true_and, hc, ↓reduceIte, Function.update_self]
    · simp only [hxc, false_and, ↓reduceIte, Function.update_of_ne hxc]; exact hI.cntL_eq x hx
  · intro j hj
    rw [hord' j hj]
    split_ifs <;> first | exact hc | exact hdM | exact hI.ord_lt j hj
  · intro x hx
    rw [hpos' x hx]
    split_ifs <;> first | exact hfirstM | exact hiM | exact hI.pos_lt x hx
  · intro x hx
    rw [hpos' x hx]
    by_cases hxc : x = c
    · subst hxc; simp only [↓reduceIte]; rw [hord' first hfirstM]; simp
    · simp only [hxc, ↓reduceIte]
      by_cases hxd : x = d
      · subst hxd; simp only [↓reduceIte]; rw [hord' i hiM]
        by_cases hif : i = first
        · exfalso; exact hxc (hd_eq_c_iff.mpr hif.symm)
        · simp [hif]
      · simp only [hxd, ↓reduceIte]
        have hpx : pos.getD x 0 < M := hI.pos_lt x hx
        rw [hord' (pos.getD x 0) hpx]
        have hne1 : pos.getD x 0 ≠ first := fun heq => hxd (by
          have := congrArg (fun y => ord.getD y 0) heq; rwa [hI.ord_pos x hx] at this)
        have hne2 : pos.getD x 0 ≠ i := fun heq => hxc (by
          have := congrArg (fun y => ord.getD y 0) heq; rwa [hI.ord_pos x hx, hI.ord_pos c hc] at this)
        simp only [hne1, hne2, ↓reduceIte]; exact hI.ord_pos x hx
  · intro j hj
    rw [hord' j hj]
    by_cases hjf : j = first
    · subst hjf; simp only [↓reduceIte]; rw [hpos' c hc]; simp
    · simp only [hjf, ↓reduceIte]
      by_cases hji : j = i
      · subst hji; simp only [↓reduceIte]; rw [hpos' d hdM]
        have hne : d ≠ c := fun h => hjf (hd_eq_c_iff.mp h).symm
        simp [hne]
      · simp only [hji, ↓reduceIte]
        have hoj : ord.getD j 0 < M := hI.ord_lt j hj
        rw [hpos' (ord.getD j 0) hoj]
        have hne1 : ord.getD j 0 ≠ c := fun heq => hji (by
          have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj] at this)
        have hne2 : ord.getD j 0 ≠ d := fun heq => hjf (by
          have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj, hI.pos_ord first hfirstM] at this)
        simp only [hne1, hne2, ↓reduceIte]; exact hI.pos_ord j hj
  · intro k hk
    rw [list_getD_set, hI.ge_len, countGE_dec hc hpos_c k]
    by_cases hkv : k = v
    · subst hkv; simp only [true_and, show v < maxC + 2 by wr_omega, ↓reduceIte, v]
    · simp only [hkv, false_and, ↓reduceIte, show k ≠ cnt c from hkv]; exact hI.ge_eq k hk
  · intro j hj k hk
    rw [countGE_dec hc hpos_c k, hord' j hj]
    by_cases hjf : j = first
    · subst hjf
      simp only [↓reduceIte, Function.update_self]
      by_cases hkv : k = v
      · subst hkv; simp only [show v = cnt c from rfl, ↓reduceIte]
        dsimp only [v, first] at *; constructor <;> intro _ <;> wr_omega
      · simp only [show k ≠ cnt c from hkv, ↓reduceIte]
        by_cases hkle : k ≤ v - 1
        · have hanti : countGE M cnt v ≤ countGE M cnt k := countGE_anti (by wr_omega)
          constructor <;> intro _ <;> wr_omega
        · have hkge : v + 1 ≤ k := by wr_omega
          have hanti : countGE M cnt k ≤ countGE M cnt (v + 1) := countGE_anti hkge
          constructor <;> intro _ <;> wr_omega
    · simp only [hjf, ↓reduceIte]
      have hcnt_same : Function.update cnt c (v - 1) (if j = i then d else ord.getD j 0) =
          cnt (ord.getD j 0) := by
        by_cases hji : j = i
        · subst hji; simp only [↓reduceIte]
          have hdc : d ≠ c := fun h => hjf (hd_eq_c_iff.mp h).symm
          rw [Function.update_of_ne hdc, hcnt_d, hI.ord_pos c hc]
        · simp only [hji, ↓reduceIte]
          have hoj : ord.getD j 0 ≠ c := fun heq => hji (by
            have := congrArg (fun y => pos.getD y 0) heq; rwa [hI.pos_ord j hj] at this)
          rw [Function.update_of_ne hoj]
      rw [hcnt_same, ← hI.ord_bucket j hj k hk]
      by_cases hkv : k = v
      · subst hkv; simp only [show v = cnt c from rfl, ↓reduceIte]
        dsimp only [v, first] at *; constructor <;> intro _ <;> wr_omega
      · simp only [show k ≠ cnt c from hkv, ↓reduceIte]

/-! ### Representation predicate -/

/-- The sorted color-count structure at `a` for `M` colors `{0, …, M - 1}` with counts `cnt`
bounded by `maxC`, occupying `3 * M + maxC + 4` cells. -/
def colorCount (a M maxC : ℕ) (cnt : ℕ → ℕ) : Assn :=
  ⨆ (cntL : List ℕ) (ord : List ℕ) (pos : List ℕ) (ge : List ℕ),
    ⌜ColorCountInv M maxC cnt cntL ord pos ge⌝ *
    (a ↦ M) * (a + 1 ↦ maxC) *
    Assn.list (a + 2) cntL *
    Assn.list (a + 2 + M) ord *
    Assn.list (a + 2 + 2 * M) pos *
    Assn.list (a + 2 + 3 * M) ge

theorem colorCount_eq (a M maxC : ℕ) (cnt : ℕ → ℕ) :
    colorCount a M maxC cnt =
      ⨆ (cntL : List ℕ) (ord : List ℕ) (pos : List ℕ) (ge : List ℕ),
        ⌜ColorCountInv M maxC cnt cntL ord pos ge⌝ *
        (a ↦ M) * (a + 1 ↦ maxC) *
        Assn.list (a + 2) cntL *
        Assn.list (a + 2 + M) ord *
        Assn.list (a + 2 + 2 * M) pos *
        Assn.list (a + 2 + 3 * M) ge := rfl

theorem colorCount_intro {a M maxC : ℕ} {cnt : ℕ → ℕ} {cntL ord pos ge : List ℕ}
    (hI : ColorCountInv M maxC cnt cntL ord pos ge) :
    (a ↦ M) * (a + 1 ↦ maxC) *
      Assn.list (a + 2) cntL * Assn.list (a + 2 + M) ord *
      Assn.list (a + 2 + 2 * M) pos * Assn.list (a + 2 + 3 * M) ge ≤
    colorCount a M maxC cnt * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of cntL (Assn.le_iSup_of ord
    (Assn.le_iSup_of pos (Assn.le_iSup_of ge le_rfl))))
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_colorCount (a M maxC : ℕ) (cnt : ℕ → ℕ) : Assn.NoDebt (colorCount a M maxC cnt) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    Assn.noDebt_iSup fun _ =>
      ((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
        (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.colorCount {a M maxC : ℕ} {cnt : ℕ → ℕ} : Affine (colorCount a M maxC cnt) :=
  ⟨noDebt_colorCount a M maxC cnt⟩

theorem WordFact.colorCount {w : ℕ} (a M maxC : ℕ) (cnt : ℕ → ℕ) :
    WordFact w (Vizing.colorCount a M maxC cnt)
      ((∀ c < M, cnt c ≤ maxC) ∧ a + 3 * M + maxC + 4 ≤ 2 ^ w ∧
        M < 2 ^ w ∧ maxC + 1 < 2 ^ w ∧ 3 < 2 ^ w) := by
  refine WordFact.iSup fun cntL => WordFact.iSup fun ord =>
    WordFact.iSup fun pos => WordFact.iSup fun ge => ?_
  refine (((((((WordFact.pure _).mul (WordFact.pointsTo a M)).mul
    (WordFact.pointsTo (a + 1) maxC)).mul (WordFact.list (a + 2) cntL)).mul
    (WordFact.list (a + 2 + M) ord)).mul (WordFact.list (a + 2 + 2 * M) pos)).mul
    (WordFact.list (a + 2 + 3 * M) ge)).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨hI, -, hM⟩, -, -⟩, -, -⟩, -, -⟩, -, -⟩, hgeEnd, -⟩
  have hne : ge ≠ [] := List.ne_nil_of_length_pos (by rw [hI.ge_len]; wr_omega)
  have hend := hgeEnd hne
  rw [hI.ge_len] at hend
  exact ⟨hI.cnt_le, by wr_omega, hM, by wr_omega, by wr_omega⟩

instance AtomWords.colorCount {w a M maxC : ℕ} {cnt : ℕ → ℕ} :
    AtomWords w (colorCount a M maxC cnt)
      ((∀ c < M, cnt c ≤ maxC) ∧ a + 3 * M + maxC + 4 ≤ 2 ^ w ∧
        M < 2 ^ w ∧ maxC + 1 < 2 ^ w ∧ 3 < 2 ^ w) :=
  ⟨WordFact.colorCount a M maxC cnt⟩

/-- Split `3 * M + maxC + 4` zeroed cells into the header and four zeroed arrays of `colorCount`. -/
theorem free_split_colorCount (a M maxC : ℕ) :
    Assn.free a (3 * M + maxC + 4) =
      (a ↦ 0) * (a + 1 ↦ 0) *
      Assn.list (a + 2) (List.replicate M 0) *
      Assn.list (a + 2 + M) (List.replicate M 0) *
      Assn.list (a + 2 + 2 * M) (List.replicate M 0) *
      Assn.list (a + 2 + 3 * M) (List.replicate (maxC + 2) 0) := by
  have h1 : 3 * M + maxC + 4 = 2 + (M + (M + (M + (maxC + 2)))) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    show Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) by
      rw [Assn.free, show (2 : ℕ) = 1 + 1 by rfl, List.replicate_succ, List.replicate_one,
        Assn.list_cons, Assn.list_singleton],
    show a + 2 + M + M = a + 2 + 2 * M by wr_omega,
    show a + 2 + 2 * M + M = a + 2 + 3 * M by wr_omega]
  simp only [Assn.free]
  ac_rfl

/-- Join the zeroed header and four zeroed arrays back into `Assn.free a (3 * M + maxC + 4)`. -/
theorem free_of_colorCount_zero (a M maxC : ℕ) :
    (a ↦ 0) * (a + 1 ↦ 0) *
      Assn.list (a + 2) (List.replicate M 0) *
      Assn.list (a + 2 + M) (List.replicate M 0) *
      Assn.list (a + 2 + 2 * M) (List.replicate M 0) *
      Assn.list (a + 2 + 3 * M) (List.replicate (maxC + 2) 0) ≤
    Assn.free a (3 * M + maxC + 4) * Assn.gc := by
  rw [← free_split_colorCount]; exact Assn.le_mul_gc _

end Vizing
