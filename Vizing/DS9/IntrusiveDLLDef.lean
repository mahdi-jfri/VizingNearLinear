module

public import Vizing.DS9.DictOracle
public import Mathlib.Data.Finset.Card

/-!
# Intrusive doubly-linked list buckets: definitions, invariant, and transitions

Defines `DllBucketsInv` and `dllBuckets aHead aPrev aNext K N bucket`, owning `head[0..K-1]`,
`prev[0..N-1]`, and `next[0..N-1]` storing 1-based links (`0` = null, `x + 1` = element `x`),
together with pure invariant transitions for `empty`, `prepend_nil`, `prepend_cons`, and `unlink`.

Shared by `ColoringDS` (color classes `χ^{-1}(c)`) and `UCompDS` (`α`-primed u-edges `E_α(U)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-- The finite set of elements in `{0, …, N - 1}` assigned to bucket `b`. -/
def bucketSet (N : ℕ) (bucket : ℕ → Option ℕ) (b : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun x => bucket x = some b

@[simp] theorem mem_bucketSet {N : ℕ} {bucket : ℕ → Option ℕ} {b x : ℕ} :
    x ∈ bucketSet N bucket b ↔ x < N ∧ bucket x = some b := by
  simp [bucketSet]

/-- Invariant for `K` intrusive doubly-linked lists over elements `{0, …, N - 1}` matching
`bucket : ℕ → Option ℕ`. -/
structure DllBucketsInv (K N : ℕ) (bucket : ℕ → Option ℕ) (lists : ℕ → List ℕ)
    (head prev next : List ℕ) : Prop where
  head_len : head.length = K
  prev_len : prev.length = N
  next_len : next.length = N
  nodup : ∀ b < K, (lists b).Nodup
  lt_N : ∀ b < K, ∀ x ∈ lists b, x < N
  mem_iff : ∀ b < K, ∀ x < N, x ∈ lists b ↔ bucket x = some b
  head_eq : ∀ b < K, head.getD b 0 = match lists b with | [] => 0 | x :: _ => x + 1
  prev_active : ∀ b < K, ∀ (i : ℕ) (hi : i < (lists b).length),
    prev.getD (lists b)[i] 0 =
      if h0 : i = 0 then 0 else (lists b)[i - 1]'(by omega) + 1
  next_active : ∀ b < K, ∀ (i : ℕ) (hi : i < (lists b).length),
    next.getD (lists b)[i] 0 =
      if hlast : i + 1 < (lists b).length then (lists b)[i + 1]'hlast + 1 else 0
  prev_none : ∀ x < N, bucket x = none → prev.getD x 0 = 0
  next_none : ∀ x < N, bucket x = none → next.getD x 0 = 0

/-- Assertion owning the three arrays `head[0..K-1]`, `prev[0..N-1]`, `next[0..N-1]` of an
intrusive doubly-linked list family representing `bucket`. -/
def dllBuckets (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) : Assn :=
  ⨆ (lists : ℕ → List ℕ) (head : List ℕ) (prev : List ℕ) (next : List ℕ),
    ⌜DllBucketsInv K N bucket lists head prev next⌝ *
    Assn.list aHead head * Assn.list aPrev prev * Assn.list aNext next

theorem dllBuckets_eq (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) :
    dllBuckets aHead aPrev aNext K N bucket =
      ⨆ (lists : ℕ → List ℕ) (head : List ℕ) (prev : List ℕ) (next : List ℕ),
        ⌜DllBucketsInv K N bucket lists head prev next⌝ *
        Assn.list aHead head * Assn.list aPrev prev * Assn.list aNext next := rfl

theorem dllBuckets_intro {aHead aPrev aNext K N : ℕ} {bucket : ℕ → Option ℕ}
    {lists : ℕ → List ℕ} {head prev next : List ℕ}
    (hI : DllBucketsInv K N bucket lists head prev next) :
    Assn.list aHead head * Assn.list aPrev prev * Assn.list aNext next ≤
      dllBuckets aHead aPrev aNext K N bucket * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of lists (Assn.le_iSup_of head
    (Assn.le_iSup_of prev (Assn.le_iSup_of next le_rfl))))
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_dllBuckets (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) :
    Assn.NoDebt (dllBuckets aHead aPrev aNext K N bucket) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    Assn.noDebt_iSup fun _ =>
      (((Assn.noDebt_pure _).mul (Assn.noDebt_list _ _)).mul
        (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.dllBuckets {aHead aPrev aNext K N : ℕ} {bucket : ℕ → Option ℕ} :
    Affine (dllBuckets aHead aPrev aNext K N bucket) :=
  ⟨noDebt_dllBuckets aHead aPrev aNext K N bucket⟩

theorem WordFact.dllBuckets {w : ℕ} (aHead aPrev aNext K N : ℕ) (bucket : ℕ → Option ℕ) :
    WordFact w (dllBuckets aHead aPrev aNext K N bucket)
      ((0 < K → aHead + K ≤ 2 ^ w) ∧ (0 < N → aPrev + N ≤ 2 ^ w) ∧ (0 < N → aNext + N ≤ 2 ^ w)) := by
  refine WordFact.iSup fun lists => WordFact.iSup fun head => WordFact.iSup fun prev =>
    WordFact.iSup fun next => ?_
  refine ((((WordFact.pure _).mul (WordFact.list aHead head)).mul
    (WordFact.list aPrev prev)).mul (WordFact.list aNext next)).mono ?_
  rintro ⟨⟨⟨hI, hhEnd, -⟩, hpEnd, -⟩, hnEnd, -⟩
  refine ⟨fun hK => ?_, fun hN => ?_, fun hN => ?_⟩
  · have := hhEnd (List.ne_nil_of_length_pos (by rw [hI.head_len]; exact hK))
    rwa [hI.head_len] at this
  · have := hpEnd (List.ne_nil_of_length_pos (by rw [hI.prev_len]; exact hN))
    rwa [hI.prev_len] at this
  · have := hnEnd (List.ne_nil_of_length_pos (by rw [hI.next_len]; exact hN))
    rwa [hI.next_len] at this

instance AtomWords.dllBuckets {w aHead aPrev aNext K N : ℕ} {bucket : ℕ → Option ℕ} :
    AtomWords w (dllBuckets aHead aPrev aNext K N bucket)
      ((0 < K → aHead + K ≤ 2 ^ w) ∧ (0 < N → aPrev + N ≤ 2 ^ w) ∧ (0 < N → aNext + N ≤ 2 ^ w)) :=
  ⟨WordFact.dllBuckets aHead aPrev aNext K N bucket⟩

/-- Empty buckets on zeroed memory (`Assn.free`). -/
theorem DllBucketsInv.empty (K N : ℕ) :
    DllBucketsInv K N (fun _ => none) (fun _ => [])
      (List.replicate K 0) (List.replicate N 0) (List.replicate N 0) where
  head_len := List.length_replicate
  prev_len := List.length_replicate
  next_len := List.length_replicate
  nodup _ _ := List.nodup_nil
  lt_N _ _ _ hx := nomatch hx
  mem_iff _ _ _ _ := by simp
  head_eq b hb := by rw [List.getD_eq_getElem _ _ (by simp [hb]), List.getElem_replicate]
  prev_active _ _ _ hi := nomatch hi
  next_active _ _ _ hi := nomatch hi
  prev_none x hx _ := by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
  next_none x hx _ := by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]

theorem dllBuckets_of_free (aHead aPrev aNext K N : ℕ) :
    Assn.free aHead K * Assn.free aPrev N * Assn.free aNext N ≤
      dllBuckets aHead aPrev aNext K N (fun _ => none) * Assn.gc := by
  rw [Assn.free, Assn.free, Assn.free]
  exact dllBuckets_intro (DllBucketsInv.empty K N)

theorem DllBucketsInv.toFinset_eq {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b : ℕ} (hb : b < K) :
    (lists b).toFinset = bucketSet N bucket b := by
  ext x
  rw [List.mem_toFinset, mem_bucketSet]
  constructor
  · intro hx
    have hxN := hI.lt_N b hb x hx
    exact ⟨hxN, (hI.mem_iff b hb x hxN).mp hx⟩
  · rintro ⟨hxN, hbx⟩
    exact (hI.mem_iff b hb x hxN).mpr hbx

theorem DllBucketsInv.length_eq_card {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b : ℕ} (hb : b < K) :
    (lists b).length = (bucketSet N bucket b).card := by
  rw [← hI.toFinset_eq hb, List.toFinset_card_of_nodup (hI.nodup b hb)]

theorem DllBucketsInv.disjoint_buckets {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b₁ b₂ : ℕ} (hb₁ : b₁ < K) (hb₂ : b₂ < K) (hne : b₁ ≠ b₂) {x : ℕ}
    (hx₁ : x ∈ lists b₁) : x ∉ lists b₂ := by
  intro hx₂
  have hxN := hI.lt_N b₁ hb₁ x hx₁
  have h1 := (hI.mem_iff b₁ hb₁ x hxN).mp hx₁
  have h2 := (hI.mem_iff b₂ hb₂ x hxN).mp hx₂
  rw [h1] at h2
  exact hne (Option.some.inj h2)

theorem getD_set_eq (xs : List ℕ) (i j v : ℕ) :
    (xs.set j v).getD i 0 = if i = j ∧ j < xs.length then v else xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h; by_cases hj : i < xs.length <;> simp [hj]
  · simp [Ne.symm h, h]

/-! ### Pure invariant transitions for `dllPrepend` -/

theorem DllBucketsInv.prepend_nil {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b x : ℕ} (hb : b < K) (hx : x < N) (hnone : bucket x = none) (hempty : lists b = []) :
    DllBucketsInv K N (Function.update bucket x (some b)) (Function.update lists b [x])
      (head.set b (x + 1)) (prev.set x 0) (next.set x 0) := by
  have hhl := hI.head_len; have hpl := hI.prev_len; have hnl := hI.next_len
  refine ⟨by simp [hhl], by simp [hpl], by simp [hnl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' hb'
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; simp
    · rw [Function.update_of_ne hbb]; exact hI.nodup b' hb'
  · intro b' hb' y hy
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; simp only [Function.update_self, List.mem_singleton] at hy; subst hy; exact hx
    · rw [Function.update_of_ne hbb] at hy; exact hI.lt_N b' hb' y hy
  · intro b' hb' y hy
    by_cases hyx : y = x
    · rcases hyx.symm with rfl
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl; simp
      · rw [Function.update_of_ne hbb, Function.update_self]
        constructor
        · intro hm; have := (hI.mem_iff b' hb' x hx).mp hm; rw [hnone] at this; cases this
        · intro heq; exact absurd (Option.some.inj heq).symm hbb
    · rw [Function.update_of_ne hyx]
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl
        rw [Function.update_self, List.mem_singleton]
        constructor
        · intro heq; exact absurd heq hyx
        · intro hby; have := (hI.mem_iff b hb y hy).mpr hby; rw [hempty] at this; cases this
      · rw [Function.update_of_ne hbb]; exact hI.mem_iff b' hb' y hy
  · intro b' hb'
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; simp [hhl, hb]
    · simp only [hbb, false_and, ↓reduceIte, Function.update_of_ne hbb]
      exact hI.head_eq b' hb'
  · intro b' hb' i hi
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self, List.length_singleton] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0; simp [hpl, hx]
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne : (lists b')[i] ≠ x := by
        intro heq
        have hm := (hI.mem_iff b' hb' x hx).mp (heq ▸ List.getElem_mem hi)
        rw [hnone] at hm; cases hm
      simp only [hne, false_and, ↓reduceIte]
      exact hI.prev_active b' hb' i hi
  · intro b' hb' i hi
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self, List.length_singleton] at hi ⊢
      have hi0 : i = 0 := by omega
      subst hi0; simp [hnl, hx]
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne : (lists b')[i] ≠ x := by
        intro heq
        have hm := (hI.mem_iff b' hb' x hx).mp (heq ▸ List.getElem_mem hi)
        rw [hnone] at hm; cases hm
      simp only [hne, false_and, ↓reduceIte]
      exact hI.next_active b' hb' i hi
  · intro y hy hynone
    have hyx : y ≠ x := by intro heq; subst heq; simp at hynone
    rw [Function.update_of_ne hyx] at hynone
    rw [getD_set_eq]; simp only [hyx, false_and, ↓reduceIte]
    exact hI.prev_none y hy hynone
  · intro y hy hynone
    have hyx : y ≠ x := by intro heq; subst heq; simp at hynone
    rw [Function.update_of_ne hyx] at hynone
    rw [getD_set_eq]; simp only [hyx, false_and, ↓reduceIte]
    exact hI.next_none y hy hynone

theorem DllBucketsInv.prepend_cons {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b x y0 : ℕ} {rest : List ℕ} (hb : b < K) (hx : x < N) (hnone : bucket x = none)
    (hcons : lists b = y0 :: rest) :
    DllBucketsInv K N (Function.update bucket x (some b)) (Function.update lists b (x :: y0 :: rest))
      (head.set b (x + 1)) ((prev.set x 0).set y0 (x + 1)) (next.set x (y0 + 1)) := by
  have hhl := hI.head_len; have hpl := hI.prev_len; have hnl := hI.next_len
  have hy0_mem : y0 ∈ lists b := hcons ▸ List.mem_cons_self ..
  have hy0_N : y0 < N := hI.lt_N b hb y0 hy0_mem
  have hx_not_b : x ∉ lists b := fun hm => by
    have := (hI.mem_iff b hb x hx).mp hm; rw [hnone] at this; cases this
  have hxy0 : x ≠ y0 := fun heq => hx_not_b (heq ▸ hy0_mem)
  refine ⟨by simp [hhl], by simp [hpl], by simp [hnl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' hb'
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; rw [Function.update_self, List.nodup_cons]
      exact ⟨by rwa [← hcons], hcons ▸ hI.nodup b hb⟩
    · rw [Function.update_of_ne hbb]; exact hI.nodup b' hb'
  · intro b' hb' y hy
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; rw [Function.update_self, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hx
      · exact hI.lt_N b hb y (hcons ▸ hy)
    · rw [Function.update_of_ne hbb] at hy; exact hI.lt_N b' hb' y hy
  · intro b' hb' y hy
    by_cases hyx : y = x
    · rcases hyx.symm with rfl
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl; simp
      · rw [Function.update_of_ne hbb, Function.update_self]
        constructor
        · intro hm; have := (hI.mem_iff b' hb' x hx).mp hm; rw [hnone] at this; cases this
        · intro heq; exact absurd (Option.some.inj heq).symm hbb
    · rw [Function.update_of_ne hyx]
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl
        rw [Function.update_self, List.mem_cons, ← hcons]
        simp [hyx, hI.mem_iff b hb y hy]
      · rw [Function.update_of_ne hbb]; exact hI.mem_iff b' hb' y hy
  · intro b' hb'
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; simp [hhl, hb]
    · simp only [hbb, false_and, ↓reduceIte, Function.update_of_ne hbb]
      exact hI.head_eq b' hb'
  · intro b' hb' i hi
    rw [getD_set_eq, getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, ↓reduceDIte, List.length_set, hpl, hxy0, false_and,
          ↓reduceIte, hx, and_self]
      | succ j =>
        cases j with
        | zero =>
          simp only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_eq_zero_iff,
            one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel, List.length_set, hpl,
            hy0_N, and_self, ↓reduceIte]
        | succ k =>
          have hnd_b := hI.nodup b hb
          rw [hcons] at hnd_b
          have hk_lt : k + 1 < (y0 :: rest).length := by simp at hi ⊢; omega
          have hmem_k : (y0 :: rest)[k + 1]'hk_lt ∈ lists b := by
            rw [hcons]; exact List.getElem_mem hk_lt
          have hne_x : (y0 :: rest)[k + 1]'hk_lt ≠ x := fun heq => hx_not_b (heq ▸ hmem_k)
          have hne_y0 : (y0 :: rest)[k + 1]'hk_lt ≠ y0 := by
            intro heq
            have h0 : (y0 :: rest)[0]'(by simp) = y0 := rfl
            have hinj := (List.Nodup.getElem_inj_iff hnd_b).mp (heq.trans h0.symm)
            omega
          have hpa := hI.prev_active b hb (k + 1) (by rw [hcons]; exact hk_lt)
          simp only [hcons, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel] at hpa
          have hgoal_idx : (x :: y0 :: rest)[k + 1 + 1]'hi = (y0 :: rest)[k + 1]'hk_lt := rfl
          have hgoal_prev : (x :: y0 :: rest)[k + 1]'(by omega) = (y0 :: rest)[k]'(by omega) := rfl
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
            hgoal_idx, hgoal_prev, hne_y0, hne_x, false_and, ↓reduceIte]
          exact hpa
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne_x : (lists b')[i] ≠ x := fun heq => by
        have hm := (hI.mem_iff b' hb' x hx).mp (heq ▸ List.getElem_mem hi)
        rw [hnone] at hm; cases hm
      have hne_y0 : (lists b')[i] ≠ y0 := fun heq =>
        hI.disjoint_buckets hb hb' (Ne.symm hbb) hy0_mem (heq ▸ List.getElem_mem hi)
      simp only [hne_y0, hne_x, false_and, ↓reduceIte]
      exact hI.prev_active b' hb' i hi
  · intro b' hb' i hi
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, hnl, hx, and_self, ↓reduceIte, List.length_cons,
          Nat.zero_add, Nat.lt_add_left_iff_pos, Nat.zero_lt_succ, ↓reduceDIte,
          List.getElem_cons_succ]
      | succ j =>
        have hj_lt : j < (y0 :: rest).length := by simp at hi ⊢; omega
        have hmem_j : (y0 :: rest)[j]'hj_lt ∈ lists b := by
          rw [hcons]; exact List.getElem_mem hj_lt
        have hne_x : (y0 :: rest)[j]'hj_lt ≠ x := fun heq => hx_not_b (heq ▸ hmem_j)
        simp only [List.getElem_cons_succ, hne_x, false_and, ↓reduceIte]
        have hna := hI.next_active b hb j (by rw [hcons]; exact hj_lt)
        simp only [hcons] at hna
        rw [hna]
        by_cases hjl : j + 1 < (y0 :: rest).length
        · have hjl' : j + 1 + 1 < (x :: y0 :: rest).length := by simp only [List.length_cons] at hjl ⊢; omega
          simp only [hjl, hjl', ↓reduceDIte, List.getElem_cons_succ]
        · have hjl' : ¬ (j + 1 + 1 < (x :: y0 :: rest).length) := by simp only [List.length_cons] at hjl ⊢; omega
          simp only [hjl, hjl', ↓reduceDIte]
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne_x : (lists b')[i] ≠ x := fun heq => by
        have hm := (hI.mem_iff b' hb' x hx).mp (heq ▸ List.getElem_mem hi)
        rw [hnone] at hm; cases hm
      simp only [hne_x, false_and, ↓reduceIte]
      exact hI.next_active b' hb' i hi
  · intro y hy hynone
    have hyx : y ≠ x := fun heq => by subst heq; simp at hynone
    rw [Function.update_of_ne hyx] at hynone
    have hyy0 : y ≠ y0 := fun heq => by
      subst heq; have := (hI.mem_iff b hb y hy).mp hy0_mem; rw [hynone] at this; cases this
    rw [getD_set_eq, getD_set_eq]; simp only [hyy0, hyx, false_and, ↓reduceIte]
    exact hI.prev_none y hy hynone
  · intro y hy hynone
    have hyx : y ≠ x := fun heq => by subst heq; simp at hynone
    rw [Function.update_of_ne hyx] at hynone
    rw [getD_set_eq]; simp only [hyx, false_and, ↓reduceIte]
    exact hI.next_none y hy hynone

/-! ### Pure invariant transition for `dllUnlink` -/

theorem DllBucketsInv.unlink {K N : ℕ} {bucket : ℕ → Option ℕ} {lists : ℕ → List ℕ}
    {head prev next : List ℕ} (hI : DllBucketsInv K N bucket lists head prev next)
    {b x : ℕ} (hb : b < K) (hx : x < N) (hmem : bucket x = some b)
    {l₁ l₂ : List ℕ} (hsplit : lists b = l₁ ++ x :: l₂) :
    let p := prev.getD x 0
    let q := next.getD x 0
    let head' := if 0 < p then head else head.set b q
    let next1 := if 0 < p then next.set (p - 1) q else next
    let prev1 := if 0 < q then prev.set (q - 1) p else prev
    DllBucketsInv K N (Function.update bucket x none) (Function.update lists b (l₁ ++ l₂))
      head' (prev1.set x 0) (next1.set x 0) := by
  intro p q head' next1 prev1
  have hhl := hI.head_len; have hpl := hI.prev_len; have hnl := hI.next_len
  have hnd_b : (l₁ ++ x :: l₂).Nodup := hsplit ▸ hI.nodup b hb
  have hidx_lt : l₁.length < (lists b).length := by rw [hsplit]; simp
  have hget_x : (lists b)[l₁.length]'hidx_lt = x := by simp [hsplit]
  have hp_eq : p = if h0 : l₁.length = 0 then 0 else (lists b)[l₁.length - 1]'(by omega) + 1 := by
    have := hI.prev_active b hb l₁.length hidx_lt; rwa [hget_x] at this
  have hq_eq : q = if hlast : l₁.length + 1 < (lists b).length then
      (lists b)[l₁.length + 1]'hlast + 1 else 0 := by
    have := hI.next_active b hb l₁.length hidx_lt; rwa [hget_x] at this
  have hnot_l1 : x ∉ l₁ := by
    intro hm; rw [List.nodup_append] at hnd_b
    exact hnd_b.2.2 x hm x (List.mem_cons_self ..) rfl
  have hnot_l2 : x ∉ l₂ := by
    rw [List.nodup_append, List.nodup_cons] at hnd_b; exact hnd_b.2.1.1
  have hnd_new : (l₁ ++ l₂).Nodup := by
    rw [List.nodup_append, List.nodup_cons] at hnd_b
    rw [List.nodup_append]
    exact ⟨hnd_b.1, hnd_b.2.1.2, fun a ha c hc => hnd_b.2.2 a ha c (List.mem_cons_of_mem x hc)⟩
  have hp_pos_iff : 0 < p ↔ l₁ ≠ [] := by
    rw [hp_eq]; split_ifs with h0
    · simp [List.length_eq_zero_iff.mp h0]
    · simp [List.length_eq_zero_iff.not.mp h0]
  have hq_pos_iff : 0 < q ↔ l₂ ≠ [] := by
    rw [hq_eq]; split_ifs with hlast
    · simp only [Nat.zero_lt_succ, true_iff]
      intro hnil; subst hnil; simp [hsplit] at hlast
    · simp only [Nat.lt_irrefl, false_iff, not_not]
      simp only [hsplit, List.length_append, List.length_cons] at hlast
      exact List.length_eq_zero_iff.mp (by omega)
  have hp_val : ∀ (hp : 0 < p), p - 1 = l₁[l₁.length - 1]'(by
      have := hp_pos_iff.mp hp; cases l₁ with | nil => exact absurd rfl this | cons _ _ => simp) := by
    intro hp
    have hne : l₁.length ≠ 0 := List.length_eq_zero_iff.not.mpr (hp_pos_iff.mp hp)
    have hlt1 : l₁.length - 1 < l₁.length := by omega
    have hget1 : (lists b)[l₁.length - 1]'(by omega) = l₁[l₁.length - 1]'hlt1 := by
      simp [hsplit, List.getElem_append_left hlt1]
    have hp1 : p = (lists b)[l₁.length - 1]'(by omega) + 1 := by
      simpa [hne] using hp_eq
    omega
  have hq_val : ∀ (hq : 0 < q), q - 1 = l₂[0]'(by
      have := hq_pos_iff.mp hq; cases l₂ with | nil => exact absurd rfl this | cons _ _ => simp) := by
    intro hq
    have hne : l₂ ≠ [] := hq_pos_iff.mp hq
    have hlast : l₁.length + 1 < (lists b).length := by
      rw [hsplit]; cases l₂ with | nil => exact absurd rfl hne | cons _ _ => simp
    have hget2 : (lists b)[l₁.length + 1]'hlast = l₂[0]'(by
        cases l₂ with | nil => exact absurd rfl hne | cons _ _ => simp) := by
      simp [hsplit, List.getElem_append_right (by omega : l₁.length ≤ l₁.length + 1)]
    have hq1 : q = (lists b)[l₁.length + 1]'hlast + 1 := by
      simpa [hlast] using hq_eq
    omega
  have hp_mem : ∀ (hp : 0 < p), p - 1 ∈ lists b := by
    intro hp; rw [hsplit, hp_val hp]; exact List.mem_append_left _ (List.getElem_mem _)
  have hq_mem : ∀ (hq : 0 < q), q - 1 ∈ lists b := by
    intro hq; rw [hsplit, hq_val hq]
    exact List.mem_append_right _ (List.mem_cons_of_mem x (List.getElem_mem _))
  have hhead'_len : head'.length = K := by dsimp only [head']; split_ifs <;> simp [hhl]
  have hprev1_len : prev1.length = N := by dsimp only [prev1]; split_ifs <;> simp [hpl]
  have hnext1_len : next1.length = N := by dsimp only [next1]; split_ifs <;> simp [hnl]
  refine ⟨hhead'_len, by simp [hprev1_len], by simp [hnext1_len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b' hb'
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; simpa using hnd_new
    · rw [Function.update_of_ne hbb]; exact hI.nodup b' hb'
  · intro b' hb' y hy
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl; rw [Function.update_self, List.mem_append] at hy
      rcases hy with hy | hy
      · exact hI.lt_N b hb y (hsplit ▸ List.mem_append_left _ hy)
      · exact hI.lt_N b hb y (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem x hy))
    · rw [Function.update_of_ne hbb] at hy; exact hI.lt_N b' hb' y hy
  · intro b' hb' y hy
    by_cases hyx : y = x
    · rcases hyx.symm with rfl
      rw [Function.update_self]
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl; simp [hnot_l1, hnot_l2]
      · rw [Function.update_of_ne hbb]
        constructor
        · intro hm; have := (hI.mem_iff b' hb' x hx).mp hm; rw [hmem] at this
          exact absurd (Option.some.inj this).symm hbb
        · intro h; cases h
    · rw [Function.update_of_ne hyx]
      by_cases hbb : b' = b
      · rcases hbb.symm with rfl; rw [Function.update_self, ← hI.mem_iff b hb y hy, hsplit]
        simp [hyx]
      · rw [Function.update_of_ne hbb]; exact hI.mem_iff b' hb' y hy
  · intro b' hb'
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      rw [Function.update_self]
      dsimp only [head']
      by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte]
        have hne1 : l₁ ≠ [] := hp_pos_iff.mp hp
        cases l₁ with
        | nil => exact absurd rfl hne1
        | cons a t =>
          have := hI.head_eq b hb; rw [hsplit] at this; simpa using this
      · simp only [hp, ↓reduceIte, getD_set_eq, hhl, hb, and_self]
        have he1 : l₁ = [] := not_not.mp (mt hp_pos_iff.mpr hp)
        subst he1
        cases l₂ with
        | nil =>
          have hq0 : q = 0 := by
            have := mt hq_pos_iff.mp (by simp : ¬ ([] : List ℕ) ≠ [])
            omega
          simpa using hq0
        | cons a t =>
          have hqpos : 0 < q := hq_pos_iff.mpr (List.cons_ne_nil a t)
          have hv : q - 1 = a := by simpa using hq_val hqpos
          show q = a + 1
          omega
    · rw [Function.update_of_ne hbb]
      dsimp only [head']
      by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte]; exact hI.head_eq b' hb'
      · simp only [hp, ↓reduceIte, getD_set_eq, hbb, false_and]; exact hI.head_eq b' hb'
  · -- prev_active
    intro b' hb' i hi
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self] at hi ⊢
      have hne_x : (l₁ ++ l₂)[i]'hi ≠ x := by
        intro heq; have hm := List.getElem_mem hi; rw [heq, List.mem_append] at hm
        exact hm.elim hnot_l1 hnot_l2
      simp only [hne_x, false_and, ↓reduceIte]
      by_cases hi1 : i < l₁.length
      · have hget : (l₁ ++ l₂)[i]'hi = l₁[i]'hi1 := List.getElem_append_left hi1
        have hprev_eq : prev1.getD (l₁ ++ l₂)[i] 0 = prev.getD (l₁ ++ l₂)[i] 0 := by
          dsimp only [prev1]; by_cases hq : 0 < q
          · simp only [hq, ↓reduceIte, getD_set_eq]
            have hne_q : (l₁ ++ l₂)[i]'hi ≠ q - 1 := by
              intro heq; rw [hget, hq_val hq] at heq; rw [List.nodup_append] at hnd_b
              exact hnd_b.2.2 _ (List.getElem_mem hi1) _ (List.mem_cons_of_mem x (List.getElem_mem _)) heq
            simp only [hne_q, false_and, ↓reduceIte]
          · simp only [hq, ↓reduceIte]
        rw [hprev_eq]
        have hpa := hI.prev_active b hb i (by rw [hsplit]; simp; omega)
        have hget_orig : (lists b)[i]'(by rw [hsplit]; simp; omega) = l₁[i]'hi1 := by
          simp [hsplit, List.getElem_append_left hi1]
        rw [hget_orig] at hpa
        rw [hget, hpa]
        by_cases h0 : i = 0
        · simp [h0]
        · have hi1' : i - 1 < l₁.length := by omega
          have hget_p : (lists b)[i - 1]'(by rw [hsplit]; simp; omega) = l₁[i - 1]'hi1' := by
            simp [hsplit, List.getElem_append_left hi1']
          simp [h0, hget_p, List.getElem_append_left hi1']
      · have hi2 : i - l₁.length < l₂.length := by simp at hi; omega
        by_cases hil : i = l₁.length
        · subst hil
          have hqpos : 0 < q := hq_pos_iff.mpr (by intro hn; subst hn; simp at hi2)
          have hget : (l₁ ++ l₂)[l₁.length]'hi = q - 1 := by
            rw [List.getElem_append_right le_rfl]; simp only [Nat.sub_self]; exact (hq_val hqpos).symm
          have hq_N : q - 1 < N := hI.lt_N b hb _ (hq_mem hqpos)
          dsimp only [prev1]
          simp only [hqpos, ↓reduceIte, getD_set_eq, hget, hpl, hq_N, and_self]
          by_cases h0 : l₁.length = 0
          · simp only [h0, ↓reduceDIte]
            have he1 : l₁ = [] := List.length_eq_zero_iff.mp h0
            have := mt hp_pos_iff.mp (by simp [he1]); omega
          · simp only [h0, ↓reduceDIte]
            have hppos : 0 < p := hp_pos_iff.mpr (List.length_eq_zero_iff.not.mp h0)
            have hpv := hp_val hppos
            have hlt1 : l₁.length - 1 < l₁.length := by omega
            rw [List.getElem_append_left hlt1]; omega
        · have hget : (l₁ ++ l₂)[i]'hi = l₂[i - l₁.length]'hi2 := List.getElem_append_right (by omega)
          have hprev_eq : prev1.getD (l₁ ++ l₂)[i] 0 = prev.getD (l₁ ++ l₂)[i] 0 := by
            dsimp only [prev1]; by_cases hq : 0 < q
            · simp only [hq, ↓reduceIte, getD_set_eq]
              have hne_q : (l₁ ++ l₂)[i]'hi ≠ q - 1 := by
                intro heq; rw [hget, hq_val hq] at heq
                rw [List.nodup_append, List.nodup_cons] at hnd_b
                have hinj := (List.Nodup.getElem_inj_iff hnd_b.2.1.2).mp heq
                omega
              simp only [hne_q, false_and, ↓reduceIte]
            · simp only [hq, ↓reduceIte]
          rw [hprev_eq]
          have hpa := hI.prev_active b hb (i + 1) (by rw [hsplit]; simp at hi ⊢; omega)
          have hget_orig : (lists b)[i + 1]'(by rw [hsplit]; simp at hi ⊢; omega) = l₂[i - l₁.length]'hi2 := by
            simp only [hsplit, List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
            have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
            simp [hsub]
          have hget_prev_orig : (lists b)[i]'(by rw [hsplit]; simp at hi ⊢; omega) =
              l₂[i - 1 - l₁.length]'(by omega) := by
            simp only [hsplit, List.getElem_append_right (by omega : l₁.length ≤ i)]
            have hsub : i - l₁.length = (i - 1 - l₁.length) + 1 := by omega
            simp [hsub]
          simp only [hget_orig, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel, hget_prev_orig] at hpa
          rw [hget, hpa, dite_eq_right_iff.mpr (by omega), List.getElem_append_right (by omega)]
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne_x : (lists b')[i] ≠ x := fun heq =>
        hI.disjoint_buckets hb hb' (Ne.symm hbb)
          (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..)) (heq ▸ List.getElem_mem hi)
      simp only [hne_x, false_and, ↓reduceIte]
      dsimp only [prev1]; by_cases hq : 0 < q
      · simp only [hq, ↓reduceIte, getD_set_eq]
        have hne_q : (lists b')[i] ≠ q - 1 := fun heq =>
          hI.disjoint_buckets hb hb' (Ne.symm hbb) (hq_mem hq) (heq ▸ List.getElem_mem hi)
        simp only [hne_q, false_and, ↓reduceIte]
        exact hI.prev_active b' hb' i hi
      · simp only [hq, ↓reduceIte]; exact hI.prev_active b' hb' i hi
  · -- next_active
    intro b' hb' i hi
    rw [getD_set_eq]
    by_cases hbb : b' = b
    · rcases hbb.symm with rfl
      simp only [Function.update_self] at hi ⊢
      have hne_x : (l₁ ++ l₂)[i]'hi ≠ x := by
        intro heq; have hm := List.getElem_mem hi; rw [heq, List.mem_append] at hm
        exact hm.elim hnot_l1 hnot_l2
      simp only [hne_x, false_and, ↓reduceIte]
      by_cases hi1 : i < l₁.length
      · by_cases hlast1 : i + 1 = l₁.length
        · have hppos : 0 < p := hp_pos_iff.mpr (by intro hn; subst hn; simp at hi1)
          have hget : (l₁ ++ l₂)[i]'hi = p - 1 := by
            rw [List.getElem_append_left hi1, hp_val hppos]; congr 1; omega
          have hp_N : p - 1 < N := hI.lt_N b hb _ (hp_mem hppos)
          dsimp only [next1]
          simp only [hppos, ↓reduceIte, getD_set_eq, hget, hnl, hp_N, and_self]
          by_cases hlast : i + 1 < (l₁ ++ l₂).length
          · simp only [hlast, ↓reduceDIte]
            have hqpos : 0 < q := hq_pos_iff.mpr (by intro hn; subst hn; simp at hlast; omega)
            have hqv := hq_val hqpos
            have hrw : (l₁ ++ l₂)[i + 1]'hlast = l₂[0]'(by
                have := hq_pos_iff.mp hqpos; cases l₂ with | nil => exact absurd rfl this | cons _ _ => simp) := by
              rw [List.getElem_append_right (by omega)]; congr 1; omega
            rw [hrw]; omega
          · simp only [hlast, ↓reduceDIte]
            have he2 : l₂ = [] := by
              cases l₂ with | nil => rfl | cons _ _ => simp at hlast; omega
            have := mt hq_pos_iff.mp (by simp [he2]); omega
        · have hi1' : i + 1 < l₁.length := by omega
          have hget : (l₁ ++ l₂)[i]'hi = l₁[i]'hi1 := List.getElem_append_left hi1
          have hnext_eq : next1.getD (l₁ ++ l₂)[i] 0 = next.getD (l₁ ++ l₂)[i] 0 := by
            dsimp only [next1]; by_cases hp : 0 < p
            · simp only [hp, ↓reduceIte, getD_set_eq]
              have hne_p : (l₁ ++ l₂)[i]'hi ≠ p - 1 := by
                intro heq; rw [hget, hp_val hp] at heq
                rw [List.nodup_append] at hnd_b
                have hinj := (List.Nodup.getElem_inj_iff hnd_b.1).mp heq
                omega
              simp only [hne_p, false_and, ↓reduceIte]
            · simp only [hp, ↓reduceIte]
          rw [hnext_eq]
          have hna := hI.next_active b hb i (by rw [hsplit]; simp; omega)
          have hget_orig : (lists b)[i]'(by rw [hsplit]; simp; omega) = l₁[i]'hi1 := by
            simp [hsplit, List.getElem_append_left hi1]
          have hlt_orig : i + 1 < (lists b).length := by rw [hsplit]; simp; omega
          have hget_next_orig : (lists b)[i + 1]'hlt_orig = l₁[i + 1]'hi1' := by
            simp [hsplit, List.getElem_append_left hi1']
          simp only [hget_orig, hlt_orig, ↓reduceDIte, hget_next_orig] at hna
          have hlt_new : i + 1 < (l₁ ++ l₂).length := by simp; omega
          rw [hget, hna]
          simp only [hlt_new, ↓reduceDIte, List.getElem_append_left hi1']
      · have hi2 : i - l₁.length < l₂.length := by simp at hi; omega
        have hget : (l₁ ++ l₂)[i]'hi = l₂[i - l₁.length]'hi2 := List.getElem_append_right (by omega)
        have hnext_eq : next1.getD (l₁ ++ l₂)[i] 0 = next.getD (l₁ ++ l₂)[i] 0 := by
          dsimp only [next1]; by_cases hp : 0 < p
          · simp only [hp, ↓reduceIte, getD_set_eq]
            have hne_p : (l₁ ++ l₂)[i]'hi ≠ p - 1 := by
              intro heq; rw [hget, hp_val hp] at heq; rw [List.nodup_append] at hnd_b
              exact hnd_b.2.2 _ (List.getElem_mem _) _ (List.mem_cons_of_mem x (List.getElem_mem hi2)) heq.symm
            simp only [hne_p, false_and, ↓reduceIte]
          · simp only [hp, ↓reduceIte]
        rw [hnext_eq]
        have hna := hI.next_active b hb (i + 1) (by rw [hsplit]; simp at hi ⊢; omega)
        have hget_orig : (lists b)[i + 1]'(by rw [hsplit]; simp at hi ⊢; omega) = l₂[i - l₁.length]'hi2 := by
          simp only [hsplit, List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
          have hsub : i + 1 - l₁.length = (i - l₁.length) + 1 := by omega
          simp [hsub]
        rw [hget_orig] at hna
        rw [hget, hna]
        by_cases hlast : i + 1 < (l₁ ++ l₂).length
        · have hlast_orig : i + 1 + 1 < (lists b).length := by rw [hsplit]; simp at hlast ⊢; omega
          simp only [hlast_orig, hlast, ↓reduceDIte]
          simp only [hsplit, List.getElem_append_right (by omega : l₁.length ≤ i + 1 + 1),
            List.getElem_append_right (by omega : l₁.length ≤ i + 1)]
          have hsub : i + 1 + 1 - l₁.length = (i + 1 - l₁.length) + 1 := by omega
          simp [hsub]
        · have hlast_orig : ¬ (i + 1 + 1 < (lists b).length) := by rw [hsplit]; simp at hlast ⊢; omega
          simp only [hlast_orig, hlast, ↓reduceDIte]
    · simp only [Function.update_of_ne hbb] at hi ⊢
      have hne_x : (lists b')[i] ≠ x := fun heq =>
        hI.disjoint_buckets hb hb' (Ne.symm hbb)
          (hsplit ▸ List.mem_append_right _ (List.mem_cons_self ..)) (heq ▸ List.getElem_mem hi)
      simp only [hne_x, false_and, ↓reduceIte]
      dsimp only [next1]; by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte, getD_set_eq]
        have hne_p : (lists b')[i] ≠ p - 1 := fun heq =>
          hI.disjoint_buckets hb hb' (Ne.symm hbb) (hp_mem hp) (heq ▸ List.getElem_mem hi)
        simp only [hne_p, false_and, ↓reduceIte]
        exact hI.next_active b' hb' i hi
      · simp only [hp, ↓reduceIte]; exact hI.next_active b' hb' i hi
  · -- prev_none
    intro y hy hynone
    rw [getD_set_eq]
    by_cases hyx : y = x
    · rcases hyx.symm with rfl; simp [hprev1_len, hx]
    · simp only [hyx, false_and, ↓reduceIte]
      rw [Function.update_of_ne hyx] at hynone
      dsimp only [prev1]; by_cases hq : 0 < q
      · simp only [hq, ↓reduceIte, getD_set_eq]
        have hne_q : y ≠ q - 1 := fun heq => by
          have hm := (hI.mem_iff b hb y hy).mp (heq ▸ hq_mem hq)
          rw [hynone] at hm; cases hm
        simp only [hne_q, false_and, ↓reduceIte]
        exact hI.prev_none y hy hynone
      · simp only [hq, ↓reduceIte]; exact hI.prev_none y hy hynone
  · -- next_none
    intro y hy hynone
    rw [getD_set_eq]
    by_cases hyx : y = x
    · rcases hyx.symm with rfl; simp [hnext1_len, hx]
    · simp only [hyx, false_and, ↓reduceIte]
      rw [Function.update_of_ne hyx] at hynone
      dsimp only [next1]; by_cases hp : 0 < p
      · simp only [hp, ↓reduceIte, getD_set_eq]
        have hne_p : y ≠ p - 1 := fun heq => by
          have hm := (hI.mem_iff b hb y hy).mp (heq ▸ hp_mem hp)
          rw [hynone] at hm; cases hm
        simp only [hne_p, false_and, ↓reduceIte]
        exact hI.next_none y hy hynone
      · simp only [hp, ↓reduceIte]; exact hI.next_none y hy hynone

end Vizing.DS9
