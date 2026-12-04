module

public import WordRAM.Module
public import WordRAM.OracleExec
public import WordRAM.Space

/-!
# Fast linker verification and reachability helpers (`Vizing/Final11/LinkTools.lean`)

Provides helpers for assembling and certifying large linked WordRAM programs:

1. **16-bucket hashing for `List.Nodup`, disjointness, and `linkIndex`** (`Buckets16`,
   `nodup_of_check16`, `disjoint_of_check16`, `fastLookup4`, `fastLookup4_eq_idxOf`): splits
   procedure-name lists into 16 hash buckets in one linear pass so duplicate, disjointness, and
   `linkIndex` checks compare only strings within the same bucket.
2. **Reachability helper** (`not_reaches_of_noDirectCall`): certifies `∀ g, p.Reaches 0 g → g ≠ target`
   from per-procedure `DirectCalls` checks.
-/

@[expose] public section

open WordRAM

namespace Vizing.Final11

/-! ### 1. 16-bucket hashing for fast `Nodup` and `idxOf` -/

/-- Simple deterministic O(1) string hash mod 16 (using byte size and first/last bytes) used
only to partition procedure-name lists into 16 small buckets for kernel-checked `Nodup` and
`linkIndex` proofs. -/
def strBucket (s : String) : ℕ :=
  let bs := s.toByteArray
  if h : 0 < bs.size then
    let b0 := (bs[0]'h).toNat
    let bLast := (bs[bs.size - 1]'(by omega)).toNat
    (bs.size + 3 * b0 + 7 * bLast) % 16
  else 0

theorem strBucket_lt (s : String) : strBucket s < 16 := by
  unfold strBucket
  dsimp only
  split_ifs
  · exact Nat.mod_lt _ (by decide)
  · decide

/-- Fixed-size 16-way bucket container with O(1) pattern-matching lookup in the kernel. -/
structure Buckets16 (α : Type*) where
  b0 : α
  b1 : α
  b2 : α
  b3 : α
  b4 : α
  b5 : α
  b6 : α
  b7 : α
  b8 : α
  b9 : α
  b10 : α
  b11 : α
  b12 : α
  b13 : α
  b14 : α
  b15 : α

def Buckets16.get {α : Type*} (b : Buckets16 α) (i : ℕ) : α :=
  match i with
  | 0 => b.b0 | 1 => b.b1 | 2 => b.b2 | 3 => b.b3
  | 4 => b.b4 | 5 => b.b5 | 6 => b.b6 | 7 => b.b7
  | 8 => b.b8 | 9 => b.b9 | 10 => b.b10 | 11 => b.b11
  | 12 => b.b12 | 13 => b.b13 | 14 => b.b14 | _ => b.b15

def Buckets16.empty {α : Type*} : Buckets16 (List α) :=
  ⟨[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

def Buckets16.consAt {α : Type*} (i : ℕ) (x : α) (b : Buckets16 (List α)) : Buckets16 (List α) :=
  match i with
  | 0 => { b with b0 := x :: b.b0 } | 1 => { b with b1 := x :: b.b1 }
  | 2 => { b with b2 := x :: b.b2 } | 3 => { b with b3 := x :: b.b3 }
  | 4 => { b with b4 := x :: b.b4 } | 5 => { b with b5 := x :: b.b5 }
  | 6 => { b with b6 := x :: b.b6 } | 7 => { b with b7 := x :: b.b7 }
  | 8 => { b with b8 := x :: b.b8 } | 9 => { b with b9 := x :: b.b9 }
  | 10 => { b with b10 := x :: b.b10 } | 11 => { b with b11 := x :: b.b11 }
  | 12 => { b with b12 := x :: b.b12 } | 13 => { b with b13 := x :: b.b13 }
  | 14 => { b with b14 := x :: b.b14 } | _ => { b with b15 := x :: b.b15 }

private theorem Buckets16.get_empty {α : Type*} (i : ℕ) :
    (Buckets16.empty (α := α)).get i = [] := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 => rfl
  | n + 15 => rfl

private theorem Buckets16.get_consAt_eq {α : Type*} {i : ℕ} (hi : i < 16) (x : α)
    (b : Buckets16 (List α)) : (b.consAt i x).get i = x :: b.get i := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

private theorem Buckets16.get_consAt_ne {α : Type*} {i j : ℕ} (hi : i < 16) (hj : j < 16)
    (hne : j ≠ i) (x : α) (b : Buckets16 (List α)) : (b.consAt i x).get j = b.get j := by
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
    match j, hj with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
    | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ =>
      first | rfl | exact absurd rfl hne
    | _ + 16, h => omega
  | _ + 16, h => omega

def Buckets16.all {α : Type*} (p : α → Bool) (b : Buckets16 α) : Bool :=
  p b.b0 && p b.b1 && p b.b2 && p b.b3 &&
  p b.b4 && p b.b5 && p b.b6 && p b.b7 &&
  p b.b8 && p b.b9 && p b.b10 && p b.b11 &&
  p b.b12 && p b.b13 && p b.b14 && p b.b15

private theorem Buckets16.all_sound {α : Type*} {p : α → Bool} {b : Buckets16 α}
    (h : b.all p = true) {i : ℕ} (hi : i < 16) : p (b.get i) = true := by
  simp only [Buckets16.all, Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  match i, hi with
  | 0, _ => exact h0 | 1, _ => exact h1 | 2, _ => exact h2 | 3, _ => exact h3
  | 4, _ => exact h4 | 5, _ => exact h5 | 6, _ => exact h6 | 7, _ => exact h7
  | 8, _ => exact h8 | 9, _ => exact h9 | 10, _ => exact h10 | 11, _ => exact h11
  | 12, _ => exact h12 | 13, _ => exact h13 | 14, _ => exact h14 | 15, _ => exact h15
  | _ + 16, h => omega

/-- Partition a list of strings into 16 buckets preserving relative order. -/
def bucketStrings : List String → Buckets16 (List String)
  | [] => Buckets16.empty
  | s :: rest => (bucketStrings rest).consAt (strBucket s) s

private theorem bucketStrings_get (l : List String) {i : ℕ} (hi : i < 16) :
    (bucketStrings l).get i = l.filter (fun s => decide (strBucket s = i)) := by
  induction l with
  | nil => exact Buckets16.get_empty i
  | cons s rest ih =>
    simp only [bucketStrings, List.filter_cons]
    by_cases h : strBucket s = i
    · rw [h, Buckets16.get_consAt_eq hi, ih]; simp
    · have hne : i ≠ strBucket s := fun heq => h heq.symm
      rw [Buckets16.get_consAt_ne (strBucket_lt s) hi hne, ih]
      simp [h]

/-- Decidable `Nodup` check for `List String` via 16-bucket partitioning. -/
def checkNodup16 (l : List String) : Bool :=
  (bucketStrings l).all (fun xs => decide xs.Nodup)

private theorem nodup_of_filter_nodup {α : Type*} (f : α → ℕ) (M : ℕ) (l : List α)
    (hf : ∀ x, f x < M)
    (h : ∀ i < M, (l.filter (fun x => decide (f x = i))).Nodup) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons]
    refine ⟨fun ha => ?_, ih fun i hi => ?_⟩
    · have hia := h (f a) (hf a)
      simp only [List.filter_cons, decide_true, ↓reduceIte, List.nodup_cons] at hia
      exact hia.1 (List.mem_filter.mpr ⟨ha, decide_eq_true rfl⟩)
    · have hi' := h i hi
      simp only [List.filter_cons] at hi'
      split_ifs at hi'
      · exact (List.nodup_cons.mp hi').2
      · exact hi'

/-- Soundness of `checkNodup16`: `checkNodup16 l = true → l.Nodup`. -/
theorem nodup_of_check16 {l : List String} (h : checkNodup16 l = true) : l.Nodup := by
  refine nodup_of_filter_nodup strBucket 16 l strBucket_lt fun i hi => ?_
  rw [← bucketStrings_get l hi]
  exact of_decide_eq_true (Buckets16.all_sound h hi)

/-- Decidable disjointness check for two string lists via 16-bucket partitioning of `l₂`. -/
def checkDisjoint16 (l₁ l₂ : List String) : Bool :=
  let b₂ := bucketStrings l₂
  l₁.all fun s => decide (s ∉ b₂.get (strBucket s))

/-- Soundness of `checkDisjoint16`: `checkDisjoint16 l₁ l₂ = true → ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b`. -/
theorem disjoint_of_check16 {l₁ l₂ : List String} (h : checkDisjoint16 l₁ l₂ = true) :
    ∀ a ∈ l₁, ∀ b ∈ l₂, a ≠ b := by
  intro a ha b hb hab
  subst hab
  have hnot : a ∉ (bucketStrings l₂).get (strBucket a) :=
    of_decide_eq_true (List.all_eq_true.mp h a ha)
  rw [bucketStrings_get l₂ (strBucket_lt a)] at hnot
  exact hnot (List.mem_filter.mpr ⟨hb, decide_eq_true rfl⟩)

/-- Distinct procedure names in a linked module list receive distinct `linkIndex` values. -/
theorem linkIndex_ne_of_ne {ms : List (Module String)} {a b : String}
    (ha : a ∈ linkNames ms) (hb : b ∈ linkNames ms) (hne : a ≠ b) :
    linkIndex ms a ≠ linkIndex ms b := by
  intro heq
  have ha' : (linkNames ms)[(linkNames ms).idxOf a]'(List.idxOf_lt_length_of_mem ha) = a :=
    List.getElem_idxOf _
  have hb' : (linkNames ms)[(linkNames ms).idxOf b]'(List.idxOf_lt_length_of_mem hb) = b :=
    List.getElem_idxOf _
  have heq' : (linkNames ms).idxOf a = (linkNames ms).idxOf b := heq
  exact hne (ha'.symm.trans (by simp only [heq']; exact hb'))

/-- Partition `(name, index)` pairs of `l.zipIdx` into 16 buckets. -/
def buildIdxBucketsAux : ℕ → List String → Buckets16 (List (String × ℕ))
  | _, [] => Buckets16.empty
  | k, s :: rest => (buildIdxBucketsAux (k + 1) rest).consAt (strBucket s) (s, k)

/-- Build the 16-bucket `(name, index)` lookup table for `l`. -/
def buildIdxBuckets (l : List String) : Buckets16 (List (String × ℕ)) :=
  buildIdxBucketsAux 0 l

private theorem buildIdxBucketsAux_get (l : List String) (k : ℕ) {i : ℕ} (hi : i < 16) :
    (buildIdxBucketsAux k l).get i =
      (l.zipIdx k).filter (fun p => decide (strBucket p.1 = i)) := by
  induction l generalizing k with
  | nil => exact Buckets16.get_empty i
  | cons s rest ih =>
    simp only [buildIdxBucketsAux, List.zipIdx_cons, List.filter_cons]
    by_cases h : strBucket s = i
    · rw [h, Buckets16.get_consAt_eq hi, ih (k + 1)]; simp
    · have hne : i ≠ strBucket s := fun heq => h heq.symm
      rw [Buckets16.get_consAt_ne (strBucket_lt s) hi hne, ih (k + 1)]
      simp [h]

private theorem idxOf_eq_length_of_not_mem {α : Type*} [BEq α] [LawfulBEq α]
    {l : List α} {x : α} (hx : x ∉ l) : l.idxOf x = l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    have hne : a ≠ x := fun h => hx (h ▸ List.mem_cons_self ..)
    have ht : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    simp [List.idxOf_cons_ne _ hne, ih ht]

private theorem mem_zipIdx_off_iff {α : Type*} {l : List α} {off : ℕ} {p : α × ℕ} :
    p ∈ l.zipIdx off ↔ off ≤ p.2 ∧ l[p.2 - off]? = some p.1 := by
  induction l generalizing off with
  | nil => simp
  | cons a t ih =>
    rcases p with ⟨x, j⟩
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq, ih]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨hge, hget⟩)
      · exact ⟨le_rfl, by simp⟩
      · refine ⟨by omega, ?_⟩
        have hsub : j - off = (j - (off + 1)) + 1 := by omega
        rw [hsub]; simpa using hget
    · rintro ⟨hge, hget⟩
      by_cases hj : j = off
      · subst hj
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hget
        exact Or.inl ⟨hget.symm, rfl⟩
      · right
        have hsub : j - off = (j - (off + 1)) + 1 := by omega
        rw [hsub] at hget
        exact ⟨by omega, by simpa using hget⟩

/-- Linear scan in a single bucket returning `some k` if found, `none` otherwise. -/
def lookupBucketOpt (s : String) : List (String × ℕ) → Option ℕ
  | [] => none
  | (a, k) :: rest => if a == s then some k else lookupBucketOpt s rest

private theorem lookupBucketOpt_eq_some {s : String} {k : ℕ} {ps : List (String × ℕ)}
    (hmem : (s, k) ∈ ps) (huniq : ∀ p ∈ ps, p.1 = s → p.2 = k) :
    lookupBucketOpt s ps = some k := by
  induction ps with
  | nil => cases hmem
  | cons hd tl ih =>
    rcases hd with ⟨a, j⟩
    simp only [lookupBucketOpt]
    by_cases ha : a = s
    · subst ha
      have hjk : j = k := huniq (a, j) (List.mem_cons_self ..) rfl
      simp [hjk]
    · rw [beq_false_of_ne ha]
      rcases List.mem_cons.mp hmem with heq | htl
      · exact absurd (Prod.mk.inj heq).1.symm ha
      · exact ih htl fun p hp => huniq p (List.mem_cons_of_mem _ hp)

private theorem lookupBucketOpt_eq_none {s : String} {ps : List (String × ℕ)}
    (hnone : ∀ p ∈ ps, p.1 ≠ s) : lookupBucketOpt s ps = none := by
  induction ps with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨a, j⟩
    have hne : a ≠ s := hnone (a, j) (List.mem_cons_self ..)
    simp only [lookupBucketOpt, beq_false_of_ne hne]
    exact ih fun p hp => hnone p (List.mem_cons_of_mem _ hp)

private theorem lookupBucketOpt_aux_of_mem {l : List String} {off : ℕ} {s : String}
    (hnd : l.Nodup) (hs : s ∈ l) :
    lookupBucketOpt s ((buildIdxBucketsAux off l).get (strBucket s)) = some (off + l.idxOf s) := by
  rw [buildIdxBucketsAux_get l off (strBucket_lt s)]
  set k := l.idxOf s
  have hk : k < l.length := List.idxOf_lt_length_of_mem hs
  have hlk : l[k]'hk = s := List.getElem_idxOf hk
  have hmem_zip : (s, off + k) ∈ l.zipIdx off :=
    mem_zipIdx_off_iff.mpr ⟨by omega, by simp [List.getElem?_eq_getElem hk, hlk]⟩
  have hmem : (s, off + k) ∈ (l.zipIdx off).filter (fun p => decide (strBucket p.1 = strBucket s)) :=
    List.mem_filter.mpr ⟨hmem_zip, decide_eq_true rfl⟩
  refine lookupBucketOpt_eq_some hmem fun p hp hp1 => ?_
  obtain ⟨hge, hp_get⟩ := mem_zipIdx_off_iff.mp (List.mem_filter.mp hp).1
  obtain ⟨hj, hlj⟩ := List.getElem?_eq_some_iff.mp hp_get
  have heq_sub : p.2 - off = k :=
    (List.Nodup.getElem_inj_iff hnd).mp (hlj.trans (hp1.trans hlk.symm))
  omega

private theorem lookupBucketOpt_aux_of_not_mem {l : List String} {off : ℕ} {s : String}
    (hs : s ∉ l) :
    lookupBucketOpt s ((buildIdxBucketsAux off l).get (strBucket s)) = none := by
  rw [buildIdxBucketsAux_get l off (strBucket_lt s)]
  refine lookupBucketOpt_eq_none fun p hp hp1 => hs ?_
  obtain ⟨_, hp_get⟩ := mem_zipIdx_off_iff.mp (List.mem_filter.mp hp).1
  obtain ⟨hj, hlj⟩ := List.getElem?_eq_some_iff.mp hp_get
  rw [← hp1, ← hlj]
  exact List.getElem_mem hj

private theorem list_idxOf_append_eq {α : Type*} [BEq α] [LawfulBEq α]
    (l₁ l₂ : List α) (x : α) :
    (l₁ ++ l₂).idxOf x = if x ∈ l₁ then l₁.idxOf x else l₁.length + l₂.idxOf x := by
  induction l₁ with
  | nil => simp
  | cons a t ih =>
    by_cases h : x = a
    · subst h; simp
    · simp only [List.cons_append, List.idxOf_cons_ne _ (Ne.symm h), List.mem_cons, h, false_or,
        List.length_cons, ih]
      split_ifs <;> omega

/-- Fast 4-block 16-bucket lookup (each block ≤ 128 names, keeping kernel recursion depth low). -/
def fastLookup4 (b₁ b₂ b₃ b₄ : Buckets16 (List (String × ℕ))) (d : ℕ) (s : String) : ℕ :=
  let i := strBucket s
  match lookupBucketOpt s (b₁.get i) with
  | some k => k
  | none =>
    match lookupBucketOpt s (b₂.get i) with
    | some k => k
    | none =>
      match lookupBucketOpt s (b₃.get i) with
      | some k => k
      | none => (lookupBucketOpt s (b₄.get i)).getD d

/-- Soundness of 4-block 16-bucket lookup on `(l₁ ++ l₂ ++ l₃ ++ l₄).Nodup`. -/
theorem fastLookup4_eq_idxOf {l₁ l₂ l₃ l₄ : List String} (hnd : (l₁ ++ l₂ ++ l₃ ++ l₄).Nodup) :
    fastLookup4 (buildIdxBucketsAux 0 l₁) (buildIdxBucketsAux l₁.length l₂)
      (buildIdxBucketsAux (l₁.length + l₂.length) l₃)
      (buildIdxBucketsAux (l₁.length + l₂.length + l₃.length) l₄)
      (l₁ ++ l₂ ++ l₃ ++ l₄).length =
      (l₁ ++ l₂ ++ l₃ ++ l₄).idxOf := by
  have h123 := (List.nodup_append.mp hnd).1
  have h12 := (List.nodup_append.mp h123).1
  have h1 := (List.nodup_append.mp h12).1
  have h2 := (List.nodup_append.mp h12).2.1
  have h3 := (List.nodup_append.mp h123).2.1
  have h4 := (List.nodup_append.mp hnd).2.1
  funext s
  unfold fastLookup4
  dsimp only
  rw [list_idxOf_append_eq (l₁ ++ l₂ ++ l₃) l₄ s, list_idxOf_append_eq (l₁ ++ l₂) l₃ s,
    list_idxOf_append_eq l₁ l₂ s]
  by_cases hs1 : s ∈ l₁
  · rw [lookupBucketOpt_aux_of_mem h1 hs1]
    simp [hs1]
  · rw [lookupBucketOpt_aux_of_not_mem hs1]
    by_cases hs2 : s ∈ l₂
    · rw [lookupBucketOpt_aux_of_mem h2 hs2]
      simp [hs1, hs2]
    · rw [lookupBucketOpt_aux_of_not_mem hs2]
      by_cases hs3 : s ∈ l₃
      · rw [lookupBucketOpt_aux_of_mem h3 hs3]
        simp [hs1, hs2, hs3, List.length_append]
      · rw [lookupBucketOpt_aux_of_not_mem hs3]
        by_cases hs4 : s ∈ l₄
        · rw [lookupBucketOpt_aux_of_mem h4 hs4]
          simp [hs1, hs2, hs3, List.length_append, Nat.add_assoc]
        · rw [lookupBucketOpt_aux_of_not_mem hs4, idxOf_eq_length_of_not_mem hs4]
          simp [hs1, hs2, hs3, List.length_append, Nat.add_assoc]

/-! ### 2. Reachability helper -/

/-- If procedure `0 ≠ target` and no procedure in `p` directly calls `target`, then `p` never
reaches `target` from `0`. -/
theorem not_reaches_of_noDirectCall {p : Program} {target : ℕ} (h0 : 0 ≠ target)
    (hno : ∀ (f : ℕ) (s : Stmt), p.procs[f]? = some s → ∀ g, s.DirectCalls g → g ≠ target) :
    ∀ g, p.Reaches 0 g → g ≠ target := by
  intro g hg
  induction hg with
  | refl => exact h0
  | step _ hproc hdc _ => exact hno _ _ hproc _ hdc

end Vizing.Final11
