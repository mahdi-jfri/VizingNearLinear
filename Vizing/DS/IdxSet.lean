module

public import Vizing.DS.IdxSetBasic
public import WordRAM.Module
public import WordRAM.Std.ListFacts

/-!
# Indexed set: iteration, fill, clear, and module

Linear-in-size operations on an indexed set (`Vizing/DS/IdxSetDef.lean`, `Vizing/DS/IdxSetBasic.lean`):

* `idxSetCopy (a, dst)`: copy the `|S|` active elements to `dst` in `O(|S| + 1)` time (`O(1)` per
  element) and return `|S|`.
* `idxSetFillAll (a)`: populate an empty set of universe `N` with `{0, …, N - 1}` in `O(N + 1)`
  time.
* `idxSetClear (a)`: zero every modified cell in `O(|S| + 1)` time, returning `Assn.free a (2 * N + 2)`.
* `idxSetMod`: module bundling all indexed-set procedures, with `idxSetMod_meetsO`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### Helper lemmas for `idxSetCopy`, `idxSetFillAll`, `idxSetClear` -/

theorem IdxSetInv.elems_eq {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    elems = l ++ List.replicate (N - l.length) 0 := by
  have hle := hI.length_le
  have hel := hI.elems_len
  refine List.ext_getElem (by simp [hel]; wr_omega) fun i hi₁ hi₂ => ?_
  by_cases hil : i < l.length
  · rw [List.getElem_append_left hil, hI.elems_getElem hil]
  · rw [List.getElem_append_right (by wr_omega), List.getElem_replicate]
    have h0 := hI.elems_zero i (by wr_omega) (by wr_omega)
    rwa [List.getD_eq_getElem _ _ hi₁] at h0

/-- The `elems` array after clearing the first `i` active entries. -/
def idxClearElems (N : ℕ) (l : List ℕ) (i : ℕ) : List ℕ :=
  List.replicate i 0 ++ l.drop i ++ List.replicate (N - l.length) 0

theorem length_idxClearElems {N : ℕ} {l : List ℕ} {i : ℕ} (hi : i ≤ l.length) (hle : l.length ≤ N) :
    (idxClearElems N l i).length = N := by
  simp only [idxClearElems, List.length_append, List.length_replicate, List.length_drop]
  wr_omega

theorem idxClearElems_zero (N : ℕ) (l : List ℕ) :
    idxClearElems N l 0 = l ++ List.replicate (N - l.length) 0 := by
  simp [idxClearElems]

theorem idxClearElems_end {N : ℕ} {l : List ℕ} (hle : l.length ≤ N) :
    idxClearElems N l l.length = List.replicate N 0 := by
  simp only [idxClearElems, List.drop_length, List.append_nil, ← List.replicate_add]
  congr 1; wr_omega

theorem getElem_idxClearElems {N : ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) (hle : l.length ≤ N) :
    (idxClearElems N l i)[i]'(by rw [length_idxClearElems hi.le hle]; wr_omega) = l[i] := by
  simp only [idxClearElems]
  rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_right (by simp)]
  simp

theorem set_idxClearElems {N : ℕ} {l : List ℕ} {i : ℕ} (hi : i < l.length) (hle : l.length ≤ N) :
    (idxClearElems N l i).set i 0 = idxClearElems N l (i + 1) := by
  refine List.ext_getElem (by
    rw [List.length_set, length_idxClearElems hi.le hle, length_idxClearElems hi hle]) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  simp only [idxClearElems, List.getElem_append, List.length_append, List.length_replicate,
    List.length_drop, List.getElem_replicate, List.getElem_drop]
  split_ifs <;> try omega
  congr 1; omega

/-- The `pos` array after clearing the first `i` active entries. -/
def idxClearPos (N : ℕ) (l : List ℕ) (i : ℕ) : List ℕ :=
  (List.range N).map fun x => if x ∈ l.drop i then l.idxOf x + 1 else 0

@[simp] theorem length_idxClearPos (N : ℕ) (l : List ℕ) (i : ℕ) :
    (idxClearPos N l i).length = N := by
  simp [idxClearPos]

theorem idxClearPos_zero {N : ℕ} {l elems pos : List ℕ} (hI : IdxSetInv N l elems pos) :
    pos = idxClearPos N l 0 := by
  refine List.ext_getElem (by simp [hI.pos_len]) fun x hx₁ hx₂ => ?_
  simp only [idxClearPos, List.getElem_map, List.getElem_range, List.drop_zero]
  have hxN : x < N := by rw [hI.pos_len] at hx₁; exact hx₁
  by_cases hm : x ∈ l
  · simp only [hm, ↓reduceIte]
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hidx : l.idxOf l[j] = j := List.Nodup.idxOf_getElem hI.nodup j hj
    have hp := hI.pos_active j hj
    rw [List.getD_eq_getElem _ _ hx₁] at hp
    rw [hp, hidx]
  · simp only [hm, ↓reduceIte]
    have hp := hI.pos_zero x hxN hm
    rwa [List.getD_eq_getElem _ _ hx₁] at hp

theorem idxClearPos_end (N : ℕ) (l : List ℕ) :
    idxClearPos N l l.length = List.replicate N 0 := by
  refine List.ext_getElem (by simp) fun x hx₁ hx₂ => ?_
  simp [idxClearPos]

theorem set_idxClearPos {N : ℕ} {l : List ℕ} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    (idxClearPos N l i).set l[i] 0 = idxClearPos N l (i + 1) := by
  refine List.ext_getElem (by simp) fun x hx₁ hx₂ => ?_
  rw [List.getElem_set]
  simp only [idxClearPos, List.getElem_map, List.getElem_range]
  have hdrop : l.drop i = l[i] :: l.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hnotmem : l[i] ∉ l.drop (i + 1) := by
    have hnd' : (l.drop i).Nodup := hnd.drop
    rw [hdrop, List.nodup_cons] at hnd'
    exact hnd'.1
  by_cases hx : l[i] = x
  · subst hx
    simp only [↓reduceIte, hnotmem]
  · simp only [hx, ↓reduceIte, hdrop, List.mem_cons, Ne.symm hx, false_or]

theorem set_range_replicate {N i : ℕ} (hi : i < N) :
    (List.range i ++ List.replicate (N - i) 0).set i i =
      List.range (i + 1) ++ List.replicate (N - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; wr_omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by simp), List.getElem_range]
  · simp only [hij, ↓reduceIte]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_range, List.getElem_range]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
        List.getElem_replicate, List.getElem_replicate]

theorem set_range_map_replicate {N i : ℕ} (hi : i < N) :
    ((List.range i).map (· + 1) ++ List.replicate (N - i) 0).set i (i + 1) =
      (List.range (i + 1)).map (· + 1) ++ List.replicate (N - (i + 1)) 0 := by
  refine List.ext_getElem (by simp; wr_omega) fun j hj₁ hj₂ => ?_
  rw [List.getElem_set]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
  · simp only [hij, ↓reduceIte]
    by_cases hlt : j < i
    · rw [List.getElem_append_left (by simp; wr_omega), List.getElem_append_left (by simp; wr_omega),
        List.getElem_map, List.getElem_map, List.getElem_range, List.getElem_range]
    · rw [List.getElem_append_right (by simp; wr_omega), List.getElem_append_right (by simp; wr_omega),
        List.getElem_replicate, List.getElem_replicate]

/-! ### Copy (iteration) -/

wram_def idxSetCopy (a, dst) {
  sz := mem[a]
  for i in 0 .. sz {
    mem[dst + i] := mem[a + 2 + i]
  }
  return sz
}

/-- Copy the `l.length` elements of an indexed set (ordered view) to `dst`, returning `l.length`. -/
def idxSetCopyListSpec : Spec (ℕ × List ℕ × List ℕ) where
  pre := fun (N, l, ys) args => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a, dst] ∧ ys.length = l.length⌝ * idxSetList a N l * Assn.list dst ys
  post := fun (N, l, _) args v => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a, dst] ∧ v = l.length⌝ * idxSetList a N l * Assn.list dst l

/-- Copy the `|S|` elements of an indexed set (`Finset` view) to `dst` in some duplicate-free order
`l` with `l.toFinset = S`, returning `|S|`. -/
def idxSetCopySpec : Spec (ℕ × Finset ℕ × List ℕ) where
  pre := fun (N, S, ys) args => ⨆ (a : ℕ) (dst : ℕ),
    ⌜args = [a, dst] ∧ ys.length = S.card⌝ * idxSet a N S * Assn.list dst ys
  post := fun (N, S, _) args v => ⨆ (a : ℕ) (dst : ℕ) (l : List ℕ),
    ⌜args = [a, dst] ∧ v = S.card ∧ l.Nodup ∧ l.toFinset = S⌝ *
      idxSet a N S * Assn.list dst l

theorem idxSetCopy_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetCopy) :
    MeetsPriv w p f (idxSetCopyListSpec.withCost fun x _ => 30 * x.2.1.length + 25) := by
  intro isPriv
  sep_enter ⟨N, l, ys⟩
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_1.elems_len
  sep_run
  sep_for fun i => ⟨[a, dst, l.length, i], (), i ≤ l.length, 15 * (l.length - i) + 4,
    [a ↦ l.length, a + 1 ↦ N, Assn.list (a + 2) elems, Assn.list (a + 2 + N) pos,
      Assn.list dst (l.take i ++ ys.drop i)]⟩
  · have hi_elems : i < elems.length := by wr_omega
    have h2 : 2 < 2 ^ w := by wr_omega
    sep_run
    rw [h_1.elems_getElem hhi]
    exact set_take_append_drop hhi (by wr_omega) rfl
  · sep_run
    sep_apply idxSetList_intro h_1
    sep_entail

theorem idxSetCopy_meetsList {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetCopy) :
    Meets w p f (idxSetCopyListSpec.withCost fun x _ => 30 * x.2.1.length + 25) :=
  (idxSetCopy_meetsListPriv hp).meets

theorem idxSetCopy_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetCopy) :
    MeetsPriv w p f (idxSetCopySpec.withCost fun x _ => 30 * x.2.1.card + 25) := by
  intro isPriv
  sep_enter ⟨N, S, ys⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_2.elems_len
  have hcard : l.length = S.card := by rw [← h_1, h_2.card_eq]
  sep_run
  sep_for fun i => ⟨[a, dst, l.length, i], (), i ≤ l.length, 15 * (l.length - i) + 4,
    [a ↦ l.length, a + 1 ↦ N, Assn.list (a + 2) elems, Assn.list (a + 2 + N) pos,
      Assn.list dst (l.take i ++ ys.drop i)]⟩
  · have hi_elems : i < elems.length := by wr_omega
    have h2 : 2 < 2 ^ w := by wr_omega
    sep_run
    rw [h_2.elems_getElem hhi]
    exact set_take_append_drop hhi (by wr_omega) rfl
  · sep_run
    · sep_apply idxSetList_intro h_2
      sep_apply idxSet_intro h_1
      sep_entail
    · rw [show l.take l.length ++ ys.drop l.length = l by
        simp [List.drop_of_length_le (by wr_omega : ys.length ≤ l.length)]]
      exact h_2.nodup
    · rw [show l.take l.length ++ ys.drop l.length = l by
        simp [List.drop_of_length_le (by wr_omega : ys.length ≤ l.length)]]
      exact h_1

theorem idxSetCopy_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetCopy) :
    Meets w p f (idxSetCopySpec.withCost fun x _ => 30 * x.2.1.card + 25) :=
  (idxSetCopy_meetsPriv hp).meets

/-! ### FillAll -/

wram_def idxSetFillAll (a) {
  N := mem[a + 1]
  for i in 0 .. N {
    mem[a + 2 + i] := i
    mem[a + 2 + N + i] := i + 1
  }
  mem[a] := N
  return 0
}

/-- Populate an empty indexed set (ordered view) with `List.range N` in `O(N + 1)` time. -/
def idxSetFillAllListSpec : Spec ℕ where
  pre := fun N args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSetList a N []
  post := fun N args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = 0⌝ * idxSetList a N (List.range N)

/-- Populate an empty indexed set (`Finset` view) with `Finset.range N` in `O(N + 1)` time. -/
def idxSetFillAllSpec : Spec ℕ where
  pre := fun N args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSet a N ∅
  post := fun N args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = 0⌝ * idxSet a N (Finset.range N)

theorem idxSetFillAll_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsPriv w p f (idxSetFillAllListSpec.withCost fun N _ => 45 * N + 30) := by
  intro isPriv
  sep_enter N
  sep_words
  sep_apply idxSetList_eq a N []
  have helems : elems = List.replicate N 0 := by simpa using h.elems_eq
  have hpos : pos = List.replicate N 0 := by
    rw [idxClearPos_zero h]; exact idxClearPos_end N []
  rw [helems, hpos, List.length_nil]
  sep_run
  sep_for fun i => ⟨[a, N, i], (), i ≤ N, 28 * (N - i) + 12,
    [a ↦ 0, a + 1 ↦ N,
      Assn.list (a + 2) (List.range i ++ List.replicate (N - i) 0),
      Assn.list (a + 2 + N) ((List.range i).map (· + 1) ++ List.replicate (N - i) 0)]⟩
  · have h2 : 2 < 2 ^ w := by wr_omega
    sep_run
    · exact set_range_replicate hhi
    · exact set_range_map_replicate hhi
  · sep_run
    have h1 : List.range N ++ List.replicate (N - N) 0 = List.range N := by simp
    have h2 : (List.range N).map (· + 1) ++ List.replicate (N - N) 0 = (List.range N).map (· + 1) := by
      simp
    rw [h1, h2, show (a ↦ N) = (a ↦ (List.range N).length) by simp]
    sep_apply idxSetList_intro (IdxSetInv.fillAll N)
    sep_entail

theorem idxSetFillAll_meetsList {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetFillAll) :
    Meets w p f (idxSetFillAllListSpec.withCost fun N _ => 45 * N + 30) :=
  (idxSetFillAll_meetsListPriv hp).meets

theorem idxSetFillAll_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsPriv w p f (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30) := by
  refine (idxSetFillAll_meetsListPriv hp).conseq (fun N args => ?_) (fun N args v => ?_)
  · simp only [Spec.withCost, idxSetFillAllSpec, idxSetFillAllListSpec]
    rw [Assn.iSup_mul]
    refine Assn.iSup_le_iff'.mpr fun a => ?_
    rw [idxSet_eq, mul_assoc, Assn.iSup_mul, Assn.mul_iSup]
    refine Assn.iSup_le_iff'.mpr fun l => ?_
    rw [show ⌜args = [a]⌝ * (⌜l.toFinset = ∅⌝ * idxSetList a N l * $ ↑(45 * N + 30)) =
        ⌜l.toFinset = ∅⌝ * (⌜args = [a]⌝ * idxSetList a N l * $ ↑(45 * N + 30)) by ac_rfl]
    rw [Assn.pure_mul_le]
    intro hl
    have hl' : l = [] := by
      cases l with
      | nil => rfl
      | cons x xs =>
        exfalso
        exact Finset.notMem_empty x (hl ▸ List.mem_toFinset.mpr (List.mem_cons_self ..))
    subst hl'
    refine le_trans ?_ (Assn.le_mul_gc _)
    rw [Assn.iSup_mul]
    exact Assn.le_iSup_of a le_rfl
  · simp only [idxSetFillAllSpec, idxSetFillAllListSpec]
    refine Assn.iSup_le_iff'.mpr fun a => ?_
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of a le_rfl) le_rfl)
    rw [mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (idxSet_intro (List.toFinset_range N))

theorem idxSetFillAll_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetFillAll) :
    Meets w p f (idxSetFillAllSpec.withCost fun N _ => 45 * N + 30) :=
  (idxSetFillAll_meetsPriv hp).meets

/-! ### Clear -/

wram_def idxSetClear (a) {
  sz := mem[a]
  N := mem[a + 1]
  for i in 0 .. sz {
    x := mem[a + 2 + i]
    mem[a + 2 + N + x] := 0
    mem[a + 2 + i] := 0
  }
  mem[a] := 0
  mem[a + 1] := 0
  return 0
}

/-- Clear an indexed set (ordered view) in `O(l.length + 1)` time, leaving all `2 * N + 2` cells
zero (`Assn.free a (2 * N + 2)`). -/
def idxSetClearListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSetList a N l
  post := fun (N, _) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = 0⌝ * Assn.free a (2 * N + 2)

/-- Clear an indexed set (`Finset` view) in `O(|S| + 1)` time, leaving all `2 * N + 2` cells
zero (`Assn.free a (2 * N + 2)`). -/
def idxSetClearSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSet a N S
  post := fun (N, _) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = 0⌝ * Assn.free a (2 * N + 2)

theorem idxSetClear_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetClear) :
    MeetsPriv w p f (idxSetClearListSpec.withCost fun x _ => 55 * x.2.length + 45) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_words
  sep_apply idxSetList_eq a N l
  have helems : elems = idxClearElems N l 0 := by rw [idxClearElems_zero]; exact h.elems_eq
  have hpos : pos = idxClearPos N l 0 := idxClearPos_zero h
  rw [helems, hpos]
  sep_run
  sep_for (fun i (x : ℕ) => ⟨[a, l.length, N, i, x], (), i ≤ l.length, 40 * (l.length - i) + 20,
    [a ↦ l.length, a + 1 ↦ N,
      Assn.list (a + 2) (idxClearElems N l i),
      Assn.list (a + 2 + N) (idxClearPos N l i)]⟩) with x
  · have hlen_e : (idxClearElems N l i).length = N := length_idxClearElems hinv hwords_2
    have hlen_p : (idxClearPos N l i).length = N := length_idxClearPos N l i
    have h2 : 2 < 2 ^ w := by wr_omega
    have hget : (idxClearElems N l i)[i]'(by wr_omega) = l[i] := getElem_idxClearElems hhi hwords_2
    have hxlt : (idxClearElems N l i)[i]'(by wr_omega) < N := by
      rw [hget]; exact h.lt _ (List.getElem_mem hhi)
    sep_run
    · exact set_idxClearElems hhi hwords_2
    · rw [hx_1, hget]; exact set_idxClearPos h.nodup hhi
  · sep_run
    rw [idxClearElems_end hwords_2, idxClearPos_end]
    sep_apply free_of_idxSet_zero a N
    sep_entail

theorem idxSetClear_meetsList {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetClear) :
    Meets w p f (idxSetClearListSpec.withCost fun x _ => 55 * x.2.length + 45) :=
  (idxSetClear_meetsListPriv hp).meets

theorem idxSetClear_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetClear) :
    MeetsPriv w p f (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hcard : S.card = l.length := by rw [← h, h_1.card_eq]
  have helems : elems = idxClearElems N l 0 := by rw [idxClearElems_zero]; exact h_1.elems_eq
  have hpos : pos = idxClearPos N l 0 := idxClearPos_zero h_1
  rw [helems, hpos, hcard]
  sep_run
  sep_for (fun i (x : ℕ) => ⟨[a, l.length, N, i, x], (), i ≤ l.length, 40 * (l.length - i) + 20,
    [a ↦ l.length, a + 1 ↦ N,
      Assn.list (a + 2) (idxClearElems N l i),
      Assn.list (a + 2 + N) (idxClearPos N l i)]⟩) with x
  · have hlen_e : (idxClearElems N l i).length = N := length_idxClearElems hinv hwords_2
    have hlen_p : (idxClearPos N l i).length = N := length_idxClearPos N l i
    have h2 : 2 < 2 ^ w := by wr_omega
    have hget : (idxClearElems N l i)[i]'(by wr_omega) = l[i] := getElem_idxClearElems hhi hwords_2
    have hxlt : (idxClearElems N l i)[i]'(by wr_omega) < N := by
      rw [hget]; exact h_1.lt _ (List.getElem_mem hhi)
    sep_run
    · exact set_idxClearElems hhi hwords_2
    · rw [hx_1, hget]; exact set_idxClearPos h_1.nodup hhi
  · sep_run
    rw [idxClearElems_end hwords_2, idxClearPos_end]
    sep_apply free_of_idxSet_zero a N
    sep_entail

theorem idxSetClear_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetClear) :
    Meets w p f (idxSetClearSpec.withCost fun x _ => 55 * x.2.card + 45) :=
  (idxSetClear_meetsPriv hp).meets

/-! ### Costs up to a constant -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem idxSetCopy_meetsListPrivO (hp : p.procs[f]? = some idxSetCopy) :
    MeetsPrivO w p f idxSetCopyListSpec fun x _ => x.2.1.length + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetCopy_meetsListPriv hp) (by wram_dominated)

theorem idxSetCopy_meetsListO (hp : p.procs[f]? = some idxSetCopy) :
    MeetsO w p f idxSetCopyListSpec fun x _ => x.2.1.length + 1 :=
  (idxSetCopy_meetsListPrivO hp).meetsO

theorem idxSetCopy_meetsPrivO (hp : p.procs[f]? = some idxSetCopy) :
    MeetsPrivO w p f idxSetCopySpec fun x _ => x.2.1.card + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetCopy_meetsPriv hp) (by wram_dominated)

theorem idxSetCopy_meetsO (hp : p.procs[f]? = some idxSetCopy) :
    MeetsO w p f idxSetCopySpec fun x _ => x.2.1.card + 1 :=
  (idxSetCopy_meetsPrivO hp).meetsO

theorem idxSetFillAll_meetsListPrivO (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsPrivO w p f idxSetFillAllListSpec fun N _ => N + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetFillAll_meetsListPriv hp) (by wram_dominated)

theorem idxSetFillAll_meetsListO (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsO w p f idxSetFillAllListSpec fun N _ => N + 1 :=
  (idxSetFillAll_meetsListPrivO hp).meetsO

theorem idxSetFillAll_meetsPrivO (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsPrivO w p f idxSetFillAllSpec fun N _ => N + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetFillAll_meetsPriv hp) (by wram_dominated)

theorem idxSetFillAll_meetsO (hp : p.procs[f]? = some idxSetFillAll) :
    MeetsO w p f idxSetFillAllSpec fun N _ => N + 1 :=
  (idxSetFillAll_meetsPrivO hp).meetsO

theorem idxSetClear_meetsListPrivO (hp : p.procs[f]? = some idxSetClear) :
    MeetsPrivO w p f idxSetClearListSpec fun x _ => x.2.length + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetClear_meetsListPriv hp) (by wram_dominated)

theorem idxSetClear_meetsListO (hp : p.procs[f]? = some idxSetClear) :
    MeetsO w p f idxSetClearListSpec fun x _ => x.2.length + 1 :=
  (idxSetClear_meetsListPrivO hp).meetsO

theorem idxSetClear_meetsPrivO (hp : p.procs[f]? = some idxSetClear) :
    MeetsPrivO w p f idxSetClearSpec fun x _ => x.2.card + 1 :=
  MeetsPrivO.of_meetsPriv (idxSetClear_meetsPriv hp) (by wram_dominated)

theorem idxSetClear_meetsO (hp : p.procs[f]? = some idxSetClear) :
    MeetsO w p f idxSetClearSpec fun x _ => x.2.card + 1 :=
  (idxSetClear_meetsPrivO hp).meetsO

/-! ### The module -/

/-- All indexed-set procedures, by name. None calls another procedure. -/
def idxSetMod : Module String :=
  ⟨[("idxSetInit", fun _ => idxSetInit),
    ("idxSetNew", fun _ => idxSetNew),
    ("idxSetSize", fun _ => idxSetSize),
    ("idxSetCap", fun _ => idxSetCap),
    ("idxSetGet", fun _ => idxSetGet),
    ("idxSetMem", fun _ => idxSetMem),
    ("idxSetInsert", fun _ => idxSetInsert),
    ("idxSetDelete", fun _ => idxSetDelete),
    ("idxSetCopy", fun _ => idxSetCopy),
    ("idxSetFillAll", fun _ => idxSetFillAll),
    ("idxSetClear", fun _ => idxSetClear)]⟩

theorem idxSetMod_noRand : idxSetMod.NoRand := by
  unfold idxSetMod; wram_no_rand

/-- Every procedure of `idxSetMod` meets its `Finset`-level `MeetsPrivO` specification in any
program that places the module. -/
theorem idxSetMod_meetsPrivO {idx : String → ℕ} (hp : idxSetMod.Placed p idx) :
    MeetsPrivO w p (idx "idxSetInit") idxSetInitSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetNew") (idxSetNewSpec w) (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetSize") idxSetSizeSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetCap") idxSetCapSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetGet") idxSetGetSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetMem") idxSetMemSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetInsert") idxSetInsertSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetDelete") idxSetDeleteSpec (fun _ _ => 1) ∧
    MeetsPrivO w p (idx "idxSetCopy") idxSetCopySpec (fun x _ => x.2.1.card + 1) ∧
    MeetsPrivO w p (idx "idxSetFillAll") idxSetFillAllSpec (fun N _ => N + 1) ∧
    MeetsPrivO w p (idx "idxSetClear") idxSetClearSpec (fun x _ => x.2.card + 1) :=
  ⟨idxSetInit_meetsPrivO (hp.get (n := "idxSetInit") (b := fun _ => idxSetInit) (by simp [idxSetMod])),
   idxSetNew_meetsPrivO (hp.get (n := "idxSetNew") (b := fun _ => idxSetNew) (by simp [idxSetMod])),
   idxSetSize_meetsPrivO (hp.get (n := "idxSetSize") (b := fun _ => idxSetSize) (by simp [idxSetMod])),
   idxSetCap_meetsPrivO (hp.get (n := "idxSetCap") (b := fun _ => idxSetCap) (by simp [idxSetMod])),
   idxSetGet_meetsPrivO (hp.get (n := "idxSetGet") (b := fun _ => idxSetGet) (by simp [idxSetMod])),
   idxSetMem_meetsPrivO (hp.get (n := "idxSetMem") (b := fun _ => idxSetMem) (by simp [idxSetMod])),
   idxSetInsert_meetsPrivO (hp.get (n := "idxSetInsert") (b := fun _ => idxSetInsert) (by simp [idxSetMod])),
   idxSetDelete_meetsPrivO (hp.get (n := "idxSetDelete") (b := fun _ => idxSetDelete) (by simp [idxSetMod])),
   idxSetCopy_meetsPrivO (hp.get (n := "idxSetCopy") (b := fun _ => idxSetCopy) (by simp [idxSetMod])),
   idxSetFillAll_meetsPrivO (hp.get (n := "idxSetFillAll") (b := fun _ => idxSetFillAll) (by simp [idxSetMod])),
   idxSetClear_meetsPrivO (hp.get (n := "idxSetClear") (b := fun _ => idxSetClear) (by simp [idxSetMod]))⟩

/-- Every procedure of `idxSetMod` meets its `Finset`-level `O`-specification in any program that
places the module. -/
theorem idxSetMod_meetsO {idx : String → ℕ} (hp : idxSetMod.Placed p idx) :
    MeetsO w p (idx "idxSetInit") idxSetInitSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetNew") (idxSetNewSpec w) (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetSize") idxSetSizeSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetCap") idxSetCapSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetGet") idxSetGetSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetMem") idxSetMemSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetInsert") idxSetInsertSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetDelete") idxSetDeleteSpec (fun _ _ => 1) ∧
    MeetsO w p (idx "idxSetCopy") idxSetCopySpec (fun x _ => x.2.1.card + 1) ∧
    MeetsO w p (idx "idxSetFillAll") idxSetFillAllSpec (fun N _ => N + 1) ∧
    MeetsO w p (idx "idxSetClear") idxSetClearSpec (fun x _ => x.2.card + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := idxSetMod_meetsPrivO (w := w) hp
  exact ⟨h1.meetsO, h2.meetsO, h3.meetsO, h4.meetsO, h5.meetsO, h6.meetsO,
    h7.meetsO, h8.meetsO, h9.meetsO, h10.meetsO, h11.meetsO⟩

end Vizing
