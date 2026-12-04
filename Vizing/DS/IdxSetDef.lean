module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Layouts
public import Mathlib.Data.Finset.Card

/-!
# Indexed set: definitions and invariants

An indexed set represents a finite subset `S ⊆ {0, …, N - 1}` in `2 * N + 2` contiguous memory
cells starting at address `a`:

* `a`: current size `sz = |S| ≤ N`
* `a + 1`: universe size `N`
* `a + 2 .. a + 2 + N - 1`: `elems`, holding the active elements `l` in indices `0 .. sz - 1`
  (without duplicates) and `0` in all unused slots `sz .. N - 1`
* `a + 2 + N .. a + 2 + 2 * N - 1`: `pos`, where `pos[x] = 0` if `x ∉ S`, and `pos[x] = i + 1`
  if `elems[i] = x` (`i < sz`).

Keeping the unused tail of `elems` zeroed ensures that clearing the set takes `O(|S| + 1)` time
and returns `Assn.free a (2 * N + 2)` (every cell zero), and initializing from zeroed memory takes
`O(1)` time (a single store of `N`).

We expose both `idxSetList a N l` (which remembers the internal ordering `l`, needed for uniform
sampling via `r ↦ l[r]` and iteration over `0 .. |S| - 1`) and `idxSet a N S` (which abstracts
over `l` to a `Finset ℕ`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Invariant and pure list operations -/

/-- The memory arrays `elems` and `pos` represent the duplicate-free list `l ⊆ {0, …, N - 1}`,
with zeroed unused tail in `elems` and 1-based positions in `pos`. -/
structure IdxSetInv (N : ℕ) (l elems pos : List ℕ) : Prop where
  nodup : l.Nodup
  lt : ∀ x ∈ l, x < N
  elems_len : elems.length = N
  pos_len : pos.length = N
  elems_active : ∀ i (hi : i < l.length), elems.getD i 0 = l[i]
  elems_zero : ∀ i, l.length ≤ i → i < N → elems.getD i 0 = 0
  pos_zero : ∀ x < N, x ∉ l → pos.getD x 0 = 0
  pos_active : ∀ i (hi : i < l.length), pos.getD l[i] 0 = i + 1

/-- Reading a list after a `set`. -/
theorem list_getD_set (xs : List ℕ) (i j v : ℕ) :
    (xs.set j v).getD i 0 = if i = j ∧ j < xs.length then v else xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hj : i < xs.length <;> simp [hj]
  · simp [Ne.symm h, h]

theorem IdxSetInv.toFinset_subset {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    l.toFinset ⊆ Finset.range N := by
  intro x hx
  exact Finset.mem_range.mpr (hI.lt x (List.mem_toFinset.mp hx))

theorem IdxSetInv.card_eq {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    l.toFinset.card = l.length :=
  List.toFinset_card_of_nodup hI.nodup

theorem IdxSetInv.length_le {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    l.length ≤ N := by
  calc l.length = l.toFinset.card := hI.card_eq.symm
    _ ≤ (Finset.range N).card := Finset.card_le_card hI.toFinset_subset
    _ = N := Finset.card_range N

theorem IdxSetInv.length_lt_of_not_mem {N : ℕ} {l elems pos : List ℕ}
    (hI : IdxSetInv N l elems pos) {x : ℕ} (hx : x < N) (hnot : x ∉ l) : l.length < N := by
  have hss : l.toFinset ⊂ Finset.range N := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨hI.toFinset_subset, fun heq => hnot ?_⟩
    have : x ∈ l.toFinset := heq ▸ Finset.mem_range.mpr hx
    exact List.mem_toFinset.mp this
  calc l.length = l.toFinset.card := hI.card_eq.symm
    _ < (Finset.range N).card := Finset.card_lt_card hss
    _ = N := Finset.card_range N

theorem IdxSetInv.elems_getElem {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {i : ℕ} (hi : i < l.length) : elems[i]'(lt_of_lt_of_le hi (hI.length_le.trans hI.elems_len.symm.le)) = l[i] := by
  have h := hI.elems_active i hi
  rwa [List.getD_eq_getElem _ _ (lt_of_lt_of_le hi (hI.length_le.trans hI.elems_len.symm.le))] at h

theorem IdxSetInv.pos_eq_zero_iff {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {x : ℕ} (hx : x < N) : pos.getD x 0 = 0 ↔ x ∉ l := by
  constructor
  · intro hp hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    have := hI.pos_active i hi
    wr_omega
  · exact hI.pos_zero x hx

theorem IdxSetInv.pos_pos_iff {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {x : ℕ} (hx : x < N) : 0 < pos.getD x 0 ↔ x ∈ l := by
  have h := hI.pos_eq_zero_iff hx
  constructor
  · intro hpos; by_contra hnot; have := h.mpr hnot; wr_omega
  · intro hmem; by_contra hle; have h0 : pos.getD x 0 = 0 := by wr_omega
    exact h.mp h0 hmem

theorem IdxSetInv.pos_getElem_spec {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {x : ℕ} (hx : x < N) (hpos : 0 < pos.getD x 0) :
    pos.getD x 0 - 1 < l.length ∧ l[pos.getD x 0 - 1]'(by
      have hmem := (hI.pos_pos_iff hx).mp hpos
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
      have hp := hI.pos_active i hi
      wr_omega) = x := by
  have hmem := (hI.pos_pos_iff hx).mp hpos
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
  have hp := hI.pos_active i hi
  refine ⟨by wr_omega, ?_⟩
  congr 1; wr_omega

/-- Indexing `l` by `r : Fin l.length` is a bijection onto the set `l.toFinset`. This justifies
uniform sampling (draw `r` uniformly from `{0, …, |S| - 1}` and read `l[r]`) and iteration. -/
theorem idxSet_get_bijective {l : List ℕ} (hnd : l.Nodup) :
    Function.Bijective
      (fun r : Fin l.length => (⟨l[r.1], List.mem_toFinset.mpr (List.getElem_mem r.2)⟩ :
        {x // x ∈ l.toFinset})) := by
  constructor
  · intro r₁ r₂ h
    have heq : l[r₁.1] = l[r₂.1] := congrArg Subtype.val h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp heq)
  · rintro ⟨x, hx⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hx)
    exact ⟨⟨i, hi⟩, rfl⟩

/-- The empty indexed set over zeroed arrays. -/
theorem IdxSetInv.empty (N : ℕ) :
    IdxSetInv N [] (List.replicate N 0) (List.replicate N 0) where
  nodup := List.nodup_nil
  lt _ hx := nomatch hx
  elems_len := List.length_replicate
  pos_len := List.length_replicate
  elems_active _ hi := nomatch hi
  elems_zero i _ hi := by rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]
  pos_zero x hx _ := by rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
  pos_active _ hi := nomatch hi

/-- Inserting a fresh element `x < N` appends it to `l`. -/
theorem IdxSetInv.insert {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {x : ℕ} (hx : x < N) (hnot : x ∉ l) :
    IdxSetInv N (l ++ [x]) (elems.set l.length x) (pos.set x (l.length + 1)) := by
  have hlt := hI.length_lt_of_not_mem hx hnot
  have hel := hI.elems_len
  have hpl := hI.pos_len
  refine ⟨?_, ?_, by simp [hel], by simp [hpl], ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hI.nodup, List.nodup_singleton x,
      fun y hy z hz => by simp only [List.mem_singleton] at hz; subst hz; exact fun h => hnot (h ▸ hy)⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hI.lt y hy
    · rw [List.mem_singleton.mp hy]; exact hx
  · intro i hi
    rw [list_getD_set, hel]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases h : i = l.length
    · subst h
      simp only [and_true, hlt, ↓reduceIte, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton]
    · have hil : i < l.length := by wr_omega
      simp only [h, false_and, ↓reduceIte, List.getElem_append_left hil]
      exact hI.elems_active i hil
  · intro i hge hi
    simp only [List.length_append, List.length_singleton] at hge
    rw [list_getD_set, hel]
    have hne : i ≠ l.length := by wr_omega
    simp only [hne, false_and, ↓reduceIte]
    exact hI.elems_zero i (by wr_omega) hi
  · intro y hy hnot'
    rw [list_getD_set, hpl]
    have hne : y ≠ x := fun h => hnot' (by subst h; simp)
    have hnotl : y ∉ l := fun h => hnot' (List.mem_append_left _ h)
    simp only [hne, false_and, ↓reduceIte]
    exact hI.pos_zero y hy hnotl
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [list_getD_set, hpl]
    by_cases h : i = l.length
    · subst h
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        true_and, hx, ↓reduceIte]
    · have hil : i < l.length := by wr_omega
      rw [List.getElem_append_left hil]
      have hne : l[i] ≠ x := fun heq => hnot (heq ▸ List.getElem_mem hil)
      simp only [hne, false_and, ↓reduceIte]
      exact hI.pos_active i hil

/-- Deleting index `i` from `l` by swapping the last element into slot `i` and dropping the last
slot. -/
def listSwapDelete (l : List ℕ) (i : ℕ) : List ℕ :=
  (l.set i (l.getD (l.length - 1) 0)).take (l.length - 1)

theorem length_listSwapDelete {l : List ℕ} (hl : 0 < l.length) (i : ℕ) :
    (listSwapDelete l i).length = l.length - 1 := by
  simp only [listSwapDelete, List.length_take, List.length_set]
  wr_omega

theorem getElem_listSwapDelete {l : List ℕ} {i j : ℕ} (hi : i < l.length) (hj : j < l.length - 1) :
    (listSwapDelete l i)[j]'(by rw [length_listSwapDelete (by wr_omega)]; exact hj) =
      if j = i then l[l.length - 1]'(by wr_omega) else l[j]'(by wr_omega) := by
  have h1 : (listSwapDelete l i)[j]'(by rw [length_listSwapDelete (by wr_omega)]; exact hj) =
      (l.set i (l.getD (l.length - 1) 0))[j]'(by simp; wr_omega) := by
    simp only [listSwapDelete, List.getElem_take]
  rw [h1, List.getElem_set]
  split_ifs
  · exact List.getD_eq_getElem _ _ (by wr_omega)
  · wr_omega
  · wr_omega
  · rfl

theorem nodup_listSwapDelete {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    (listSwapDelete l i).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha : a.1 < l.length - 1 := by rw [← length_listSwapDelete (by wr_omega) i]; exact a.2
  have hb : b.1 < l.length - 1 := by rw [← length_listSwapDelete (by wr_omega) i]; exact b.2
  dsimp only at hab
  rw [getElem_listSwapDelete hi ha, getElem_listSwapDelete hi hb] at hab
  split_ifs at hab with h₁ h₂ h₃
  · exact Fin.ext (by wr_omega)
  · have := (List.Nodup.getElem_inj_iff hnd).mp hab; wr_omega
  · have := (List.Nodup.getElem_inj_iff hnd).mp hab; wr_omega
  · exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)

theorem mem_listSwapDelete_iff {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) (z : ℕ) :
    z ∈ listSwapDelete l i ↔ z ∈ l ∧ z ≠ l[i] := by
  constructor
  · intro hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hj' : j < l.length - 1 := by rw [← length_listSwapDelete (by wr_omega) i]; exact hj
    rw [getElem_listSwapDelete hi hj']
    split_ifs with hji
    · refine ⟨List.getElem_mem (by wr_omega), fun heq => ?_⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; wr_omega
    · refine ⟨List.getElem_mem (by wr_omega), fun heq => ?_⟩
      have := (List.Nodup.getElem_inj_iff hnd).mp heq; wr_omega
  · rintro ⟨hz, hne⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hji : j ≠ i := fun h => hne (by subst h; rfl)
    by_cases hlast : j = l.length - 1
    · have hilast : i < l.length - 1 := by wr_omega
      have hmem := List.getElem_mem (l := listSwapDelete l i) (n := i)
        (by rw [length_listSwapDelete (by wr_omega)]; exact hilast)
      rw [getElem_listSwapDelete hi hilast] at hmem
      simp only [↓reduceIte] at hmem
      simp only [hlast]
      exact hmem
    · have hj' : j < l.length - 1 := by wr_omega
      have hmem := List.getElem_mem (l := listSwapDelete l i) (n := j)
        (by rw [length_listSwapDelete (by wr_omega)]; exact hj')
      rw [getElem_listSwapDelete hi hj'] at hmem
      simpa [hji] using hmem

theorem toFinset_listSwapDelete {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    (listSwapDelete l i).toFinset = l.toFinset.erase l[i] := by
  ext z
  simp only [List.mem_toFinset, Finset.mem_erase, mem_listSwapDelete_iff hnd hi, and_comm]

/-- Swap-deleting index `i` preserves `IdxSetInv` and zeroes the vacated slot `l.length - 1`. -/
theorem IdxSetInv.delete {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos)
    {i : ℕ} (hi : i < l.length) :
    let last := l.length - 1
    let x := l[i]
    let y := l[last]'(by wr_omega)
    IdxSetInv N (listSwapDelete l i)
      ((elems.set i y).set last 0)
      ((pos.set y (i + 1)).set x 0) := by
  intro last x y
  have hlen : l.length ≤ N := hI.length_le
  have hel := hI.elems_len
  have hpl := hI.pos_len
  have hxlt : x < N := hI.lt x (List.getElem_mem hi)
  have hylt : y < N := hI.lt y (List.getElem_mem (by wr_omega))
  have hlen' : (listSwapDelete l i).length = last := length_listSwapDelete (by wr_omega) i
  refine ⟨nodup_listSwapDelete hI.nodup hi, ?_, by simp [hel], by simp [hpl], ?_, ?_, ?_, ?_⟩
  · intro z hz
    exact hI.lt z ((mem_listSwapDelete_iff hI.nodup hi z).mp hz).1
  · intro j hj
    have hj' : j < last := by wr_omega
    rw [list_getD_set, list_getD_set, List.length_set, hel, getElem_listSwapDelete hi hj']
    have hjne : j ≠ last := by wr_omega
    simp only [hjne, false_and, ↓reduceIte]
    by_cases hji : j = i
    · simp only [hji, true_and, show i < N by wr_omega, ↓reduceIte]; rfl
    · simp only [hji, false_and, ↓reduceIte]
      exact hI.elems_active j (by wr_omega)
  · intro j hge hjN
    rw [hlen'] at hge
    rw [list_getD_set, list_getD_set, List.length_set, hel]
    by_cases hjl : j = last
    · simp only [hjl, true_and, show last < N by wr_omega, ↓reduceIte]
    · have hge' : l.length ≤ j := by wr_omega
      have hne : j ≠ i := by wr_omega
      simp only [hjl, hne, false_and, ↓reduceIte]
      exact hI.elems_zero j hge' hjN
  · intro z hz hnot
    rw [list_getD_set, list_getD_set, List.length_set, hpl]
    by_cases hzx : z = x
    · simp only [hzx, true_and, hxlt, ↓reduceIte]
    · have hnotl : z ∉ l := fun hmem => hnot ((mem_listSwapDelete_iff hI.nodup hi z).mpr ⟨hmem, hzx⟩)
      have hzy : z ≠ y := fun heq => hnotl (heq ▸ List.getElem_mem (by wr_omega))
      simp only [hzx, hzy, false_and, ↓reduceIte]
      exact hI.pos_zero z hz hnotl
  · intro j hj
    have hj' : j < last := by wr_omega
    rw [getElem_listSwapDelete hi hj', list_getD_set, list_getD_set, List.length_set, hpl]
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      have hyx : y ≠ x := fun heq => by
        have := (List.Nodup.getElem_inj_iff hI.nodup).mp heq; wr_omega
      have hy_eq : l[l.length - 1]'(by wr_omega) = y := rfl
      rw [hy_eq]
      simp only [hyx, false_and, true_and, hylt, ↓reduceIte]
    · simp only [hji, ↓reduceIte]
      have hne1 : l[j]'(by wr_omega) ≠ x := fun heq => by
        have := (List.Nodup.getElem_inj_iff hI.nodup).mp heq; wr_omega
      have hne2 : l[j]'(by wr_omega) ≠ y := fun heq => by
        have := (List.Nodup.getElem_inj_iff hI.nodup).mp heq; wr_omega
      simp only [hne1, hne2, false_and, ↓reduceIte]
      exact hI.pos_active j (by wr_omega)

/-- Filling all of `{0, …, N - 1}` in order `0, …, N - 1`. -/
theorem IdxSetInv.fillAll (N : ℕ) :
    IdxSetInv N (List.range N) (List.range N) ((List.range N).map (· + 1)) where
  nodup := List.nodup_range
  lt _ hx := List.mem_range.mp hx
  elems_len := List.length_range
  pos_len := by simp
  elems_active i hi := by
    rw [List.getD_eq_getElem _ _ hi]
  elems_zero i hge hi := by simp at hge; wr_omega
  pos_zero x hx hnot := absurd (List.mem_range.mpr hx) hnot
  pos_active i hi := by
    simp only [List.length_range] at hi
    rw [List.getElem_range, List.getD_eq_getElem _ _ (by simp [hi]),
      List.getElem_map, List.getElem_range]

/-! ### Representation predicates -/

/-- An indexed set at `a` of universe `{0, …, N - 1}` holding the elements in order `l`. -/
def idxSetList (a N : ℕ) (l : List ℕ) : Assn :=
  ⨆ (elems : List ℕ) (pos : List ℕ),
    ⌜IdxSetInv N l elems pos⌝ *
    (a ↦ l.length) * (a + 1 ↦ N) *
    Assn.list (a + 2) elems * Assn.list (a + 2 + N) pos

theorem idxSetList_eq (a N : ℕ) (l : List ℕ) :
    idxSetList a N l = ⨆ (elems : List ℕ) (pos : List ℕ),
      ⌜IdxSetInv N l elems pos⌝ *
      (a ↦ l.length) * (a + 1 ↦ N) *
      Assn.list (a + 2) elems * Assn.list (a + 2 + N) pos := rfl

theorem idxSetList_intro {a N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    (a ↦ l.length) * (a + 1 ↦ N) * Assn.list (a + 2) elems * Assn.list (a + 2 + N) pos ≤
      idxSetList a N l * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of elems (Assn.le_iSup_of pos le_rfl))
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_idxSetList (a N : ℕ) (l : List ℕ) : Assn.NoDebt (idxSetList a N l) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    ((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)

instance Affine.idxSetList {a N : ℕ} {l : List ℕ} : Affine (idxSetList a N l) :=
  ⟨noDebt_idxSetList a N l⟩

theorem WordFact.idxSetList {w : ℕ} (a N : ℕ) (l : List ℕ) :
    WordFact w (Vizing.idxSetList a N l)
      (l.Nodup ∧ (∀ x ∈ l, x < N) ∧ l.length ≤ N ∧ N < 2 ^ w ∧
        a + 2 + 2 * N ≤ 2 ^ w ∧ 1 < 2 ^ w) := by
  refine WordFact.iSup fun elems => WordFact.iSup fun pos => ?_
  refine (((((WordFact.pure _).mul (WordFact.pointsTo a l.length)).mul
    (WordFact.pointsTo (a + 1) N)).mul (WordFact.list (a + 2) elems)).mul
    (WordFact.list (a + 2 + N) pos)).mono ?_
  rintro ⟨⟨⟨⟨hI, ha, -⟩, ha1, hN⟩, -, -⟩, hposEnd, -⟩
  refine ⟨hI.nodup, hI.lt, hI.length_le, hN, ?_, by wr_omega⟩
  by_cases hN0 : N = 0
  · subst hN0; wr_omega
  · have hne : pos ≠ [] := List.ne_nil_of_length_pos (by rw [hI.pos_len]; wr_omega)
    have := hposEnd hne
    rw [hI.pos_len] at this
    wr_omega

instance AtomWords.idxSetList {w a N : ℕ} {l : List ℕ} :
    AtomWords w (idxSetList a N l)
      (l.Nodup ∧ (∀ x ∈ l, x < N) ∧ l.length ≤ N ∧ N < 2 ^ w ∧
        a + 2 + 2 * N ≤ 2 ^ w ∧ 1 < 2 ^ w) :=
  ⟨WordFact.idxSetList a N l⟩

/-- An indexed set at `a` of universe `{0, …, N - 1}` representing the finite set `S`. -/
def idxSet (a N : ℕ) (S : Finset ℕ) : Assn :=
  ⨆ (l : List ℕ), ⌜l.toFinset = S⌝ * idxSetList a N l

theorem idxSet_eq (a N : ℕ) (S : Finset ℕ) :
    idxSet a N S = ⨆ (l : List ℕ), ⌜l.toFinset = S⌝ * idxSetList a N l := rfl

theorem idxSet_intro {a N : ℕ} {l : List ℕ} {S : Finset ℕ} (h : l.toFinset = S) :
    idxSetList a N l ≤ idxSet a N S * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of l le_rfl)
  rw [Assn.pure_of_holds h, one_mul]

theorem noDebt_idxSet (a N : ℕ) (S : Finset ℕ) : Assn.NoDebt (idxSet a N S) :=
  Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (noDebt_idxSetList _ _ _)

instance Affine.idxSet {a N : ℕ} {S : Finset ℕ} : Affine (idxSet a N S) :=
  ⟨noDebt_idxSet a N S⟩

theorem WordFact.idxSet {w : ℕ} (a N : ℕ) (S : Finset ℕ) :
    WordFact w (Vizing.idxSet a N S)
      ((∀ x ∈ S, x < N) ∧ S.card ≤ N ∧ N < 2 ^ w ∧ a + 2 + 2 * N ≤ 2 ^ w ∧ 1 < 2 ^ w) := by
  refine WordFact.iSup fun l => ?_
  refine ((WordFact.pure _).mul (WordFact.idxSetList a N l)).mono ?_
  rintro ⟨rfl, hnd, hlt, hle, hN, hend, h1⟩
  refine ⟨fun x hx => hlt x (List.mem_toFinset.mp hx), ?_, hN, hend, h1⟩
  rw [List.toFinset_card_of_nodup hnd]; exact hle

instance AtomWords.idxSet {w a N : ℕ} {S : Finset ℕ} :
    AtomWords w (idxSet a N S)
      ((∀ x ∈ S, x < N) ∧ S.card ≤ N ∧ N < 2 ^ w ∧ a + 2 + 2 * N ≤ 2 ^ w ∧ 1 < 2 ^ w) :=
  ⟨WordFact.idxSet a N S⟩

/-- Split `2 * N + 2` zeroed cells into the header cells and two zeroed arrays of length `N`. -/
theorem free_split_idxSet (a N : ℕ) :
    Assn.free a (2 * N + 2) =
      (a ↦ 0) * (a + 1 ↦ 0) *
      Assn.list (a + 2) (List.replicate N 0) *
      Assn.list (a + 2 + N) (List.replicate N 0) := by
  rw [show 2 * N + 2 = 2 + (N + N) by wr_omega, Assn.free_add', Assn.free_add',
    show Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) by
      rw [Assn.free, show (2 : ℕ) = 1 + 1 by rfl, List.replicate_succ, List.replicate_one,
        Assn.list_cons, Assn.list_singleton],
    Assn.free, Assn.free]
  ac_rfl

/-- Joining the zeroed header and two zeroed arrays back into `Assn.free a (2 * N + 2)`. -/
theorem free_of_idxSet_zero (a N : ℕ) :
    (a ↦ 0) * (a + 1 ↦ 0) *
      Assn.list (a + 2) (List.replicate N 0) *
      Assn.list (a + 2 + N) (List.replicate N 0) ≤
    Assn.free a (2 * N + 2) * Assn.gc := by
  rw [← free_split_idxSet]; exact Assn.le_mul_gc _

end Vizing
