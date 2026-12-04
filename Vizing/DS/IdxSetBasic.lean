module

public import Vizing.DS.IdxSetDef
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated
public import Vizing.Prob.OracleGlue

/-!
# Indexed set: constant-time operations

The `O(1)` operations on an indexed set (`Vizing/DS/IdxSetDef.lean`):

* `idxSetInit (a, N)`: initialize an empty set in `2 * N + 2` zeroed cells at `a`.
* `idxSetNew (h, N)`: allocate and initialize an empty set from the tank at `h`.
* `idxSetSize (a)`: return `|S|`.
* `idxSetCap (a)`: return the universe size `N`.
* `idxSetGet (a, r)`: return the `r`-th element `l[r]` (for sampling and iteration).
* `idxSetMem (a, x)`: return `1` if `x ∈ S`, `0` otherwise (for any `x : ℕ`).
* `idxSetInsert (a, x)`: insert `x < N` into `S`.
* `idxSetDelete (a, x)`: delete `x` from `S` (no-op if `x ∉ S` or `x ≥ N`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Init and New -/

wram_def idxSetInit (a, N) {
  mem[a + 1] := N
  return 0
}

/-- Initialize an empty indexed set (ordered view) in `2 * N + 2` zeroed cells at `a`. -/
def idxSetInitListSpec : Spec ℕ where
  pre := fun N args => ⨆ (a : ℕ), ⌜args = [a, N]⌝ * Assn.free a (2 * N + 2)
  post := fun N args v => ⨆ (a : ℕ), ⌜args = [a, N] ∧ v = 0⌝ * idxSetList a N []

/-- Initialize an empty indexed set (`Finset` view) in `2 * N + 2` zeroed cells at `a`. -/
def idxSetInitSpec : Spec ℕ where
  pre := fun N args => ⨆ (a : ℕ), ⌜args = [a, N]⌝ * Assn.free a (2 * N + 2)
  post := fun N args v => ⨆ (a : ℕ), ⌜args = [a, N] ∧ v = 0⌝ * idxSet a N ∅

theorem idxSetInit_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetInit) :
    MeetsPriv w p f (idxSetInitListSpec.withCost fun _ _ => 12) := by
  intro isPriv
  sep_enter N
  sep_apply free_split_idxSet a N
  sep_run
  rw [show (a ↦ 0) = (a ↦ ([] : List ℕ).length) from rfl]
  sep_apply idxSetList_intro (IdxSetInv.empty N)
  sep_entail

theorem idxSetInit_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetInit) :
    Meets w p f (idxSetInitListSpec.withCost fun _ _ => 12) :=
  (idxSetInit_meetsListPriv hp).meets

theorem idxSetInit_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetInit) :
    MeetsPriv w p f (idxSetInitSpec.withCost fun _ _ => 12) := by
  refine (idxSetInit_meetsListPriv hp).conseq (fun _ _ => Assn.le_mul_gc _) fun N args v => ?_
  simp only [idxSetInitListSpec, idxSetInitSpec]
  refine Assn.iSup_le_iff'.mpr fun a => ?_
  refine le_trans ?_ (Assn.le_iSup_of a le_rfl |> fun h => Assn.mul_le_mul_of_le h le_rfl)
  rw [mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (idxSet_intro (l := []) (S := ∅) rfl)

theorem idxSetInit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetInit) :
    Meets w p f (idxSetInitSpec.withCost fun _ _ => 12) :=
  (idxSetInit_meetsPriv hp).meets

wram_def idxSetNew (h, N) {
  mem[h + 1] := N
  return h + 2 * N + 2
}

/-- Allocate an empty indexed set (ordered view) from the tank at `h`. -/
def idxSetNewListSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (N, r) args => ⨆ (h : ℕ),
    ⌜args = [h, N] ∧ h + 2 * N + 2 < 2 ^ w⌝ * Assn.tank h (2 * N + 2 + r)
  post := fun (N, r) args v => ⨆ (h : ℕ),
    ⌜args = [h, N] ∧ v = h + 2 * N + 2⌝ * idxSetList h N [] * Assn.tank (h + (2 * N + 2)) r

/-- Allocate an empty indexed set (`Finset` view) from the tank at `h`. -/
def idxSetNewSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (N, r) args => ⨆ (h : ℕ),
    ⌜args = [h, N] ∧ h + 2 * N + 2 < 2 ^ w⌝ * Assn.tank h (2 * N + 2 + r)
  post := fun (N, r) args v => ⨆ (h : ℕ),
    ⌜args = [h, N] ∧ v = h + 2 * N + 2⌝ * idxSet h N ∅ * Assn.tank (h + (2 * N + 2)) r

theorem idxSetNew_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetNew) :
    MeetsPriv w p f ((idxSetNewListSpec w).withCost fun _ _ => 20) := by
  intro isPriv
  sep_enter ⟨N, r⟩
  sep_apply Assn.tank_take h (2 * N + 2) r
  have hfree : Assn.list h (List.replicate (2 * N + 2) 0) =
      (h ↦ ([] : List ℕ).length) * (h + 1 ↦ 0) *
        Assn.list (h + 2) (List.replicate N 0) *
        Assn.list (h + 2 + N) (List.replicate N 0) :=
    free_split_idxSet h N
  sep_apply hfree
  sep_run
  sep_apply idxSetList_intro (IdxSetInv.empty N)
  sep_entail

theorem idxSetNew_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetNew) :
    Meets w p f ((idxSetNewListSpec w).withCost fun _ _ => 20) :=
  (idxSetNew_meetsListPriv hp).meets

theorem idxSetNew_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetNew) :
    MeetsPriv w p f ((idxSetNewSpec w).withCost fun _ _ => 20) := by
  refine (idxSetNew_meetsListPriv hp).conseq (fun _ _ => Assn.le_mul_gc _) fun ⟨N, r⟩ args v => ?_
  simp only [idxSetNewListSpec, idxSetNewSpec]
  refine Assn.iSup_le_iff'.mpr fun h => ?_
  refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of h le_rfl) le_rfl)
  calc ⌜args = [h, N] ∧ v = h + 2 * N + 2⌝ * idxSetList h N [] * Assn.tank (h + (2 * N + 2)) r
      ≤ ⌜args = [h, N] ∧ v = h + 2 * N + 2⌝ * (idxSet h N ∅ * Assn.gc) *
          Assn.tank (h + (2 * N + 2)) r := by
        gcongr; exact idxSet_intro (l := []) (S := ∅) rfl
    _ = ⌜args = [h, N] ∧ v = h + 2 * N + 2⌝ * idxSet h N ∅ * Assn.tank (h + (2 * N + 2)) r *
          Assn.gc := by ac_rfl

theorem idxSetNew_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetNew) :
    Meets w p f ((idxSetNewSpec w).withCost fun _ _ => 20) :=
  (idxSetNew_meetsPriv hp).meets

/-! ### Size, Capacity, and Get -/

wram_def idxSetSize (a) {
  return mem[a]
}

/-- Size of an indexed set (ordered view). -/
def idxSetSizeListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSetList a N l
  post := fun (N, l) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = l.length⌝ * idxSetList a N l

/-- Size of an indexed set (`Finset` view). -/
def idxSetSizeSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = S.card⌝ * idxSet a N S

theorem idxSetSize_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetSize) :
    MeetsPriv w p f (idxSetSizeListSpec.withCost fun _ _ => 10) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_apply idxSetList_eq a N l
  sep_run
  sep_apply idxSetList_intro h
  sep_entail

theorem idxSetSize_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetSize) :
    Meets w p f (idxSetSizeListSpec.withCost fun _ _ => 10) :=
  (idxSetSize_meetsListPriv hp).meets

theorem idxSetSize_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetSize) :
    MeetsPriv w p f (idxSetSizeSpec.withCost fun _ _ => 10) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_apply idxSetList_eq a N l
  sep_run
  sep_apply idxSetList_intro h_1
  sep_apply idxSet_intro h
  sep_entail
  rw [← h, h_1.card_eq]

theorem idxSetSize_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetSize) :
    Meets w p f (idxSetSizeSpec.withCost fun _ _ => 10) :=
  (idxSetSize_meetsPriv hp).meets

wram_def idxSetCap (a) {
  return mem[a + 1]
}

/-- Universe size `N` of an indexed set (ordered view). -/
def idxSetCapListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSetList a N l
  post := fun (N, l) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = N⌝ * idxSetList a N l

/-- Universe size `N` of an indexed set (`Finset` view). -/
def idxSetCapSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ), ⌜args = [a]⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ), ⌜args = [a] ∧ v = N⌝ * idxSet a N S

theorem idxSetCap_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetCap) :
    MeetsPriv w p f (idxSetCapListSpec.withCost fun _ _ => 10) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_apply idxSetList_eq a N l
  sep_run
  sep_apply idxSetList_intro h
  sep_entail

theorem idxSetCap_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetCap) :
    Meets w p f (idxSetCapListSpec.withCost fun _ _ => 10) :=
  (idxSetCap_meetsListPriv hp).meets

theorem idxSetCap_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetCap) :
    MeetsPriv w p f (idxSetCapSpec.withCost fun _ _ => 10) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_apply idxSetList_eq a N l
  sep_run
  sep_apply idxSetList_intro h_1
  sep_apply idxSet_intro h
  sep_entail

theorem idxSetCap_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetCap) :
    Meets w p f (idxSetCapSpec.withCost fun _ _ => 10) :=
  (idxSetCap_meetsPriv hp).meets

wram_def idxSetGet (a, r) {
  return mem[a + 2 + r]
}

/-- The `r`-th element of an indexed set (ordered view, for sampling and iteration). -/
def idxSetGetListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ) (r : ℕ), ⌜args = [a, r] ∧ r < l.length⌝ * idxSetList a N l
  post := fun (N, l) args v => ⨆ (a : ℕ) (r : ℕ),
    ⌜args = [a, r] ∧ v = l.getD r 0⌝ * idxSetList a N l

/-- An element of an indexed set at index `r < |S|` (`Finset` view; taking `r = 0` yields an
arbitrary element of a nonempty set). -/
def idxSetGetSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ) (r : ℕ), ⌜args = [a, r] ∧ r < S.card⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ) (r : ℕ),
    ⌜args = [a, r] ∧ v ∈ S⌝ * idxSet a N S

theorem idxSetGet_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetGet) :
    MeetsPriv w p f (idxSetGetListSpec.withCost fun _ _ => 14) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_1.elems_len
  have hlt : r < elems.length := by wr_omega
  sep_run
  sep_apply idxSetList_intro h_1
  sep_entail
  rw [h_1.elems_getElem h, List.getD_eq_getElem _ _ h]

theorem idxSetGet_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetGet) :
    Meets w p f (idxSetGetListSpec.withCost fun _ _ => 14) :=
  (idxSetGet_meetsListPriv hp).meets

theorem idxSetGet_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetGet) :
    MeetsPriv w p f (idxSetGetSpec.withCost fun _ _ => 14) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_2.elems_len
  have hrl : r < l.length := by rw [← h_2.card_eq, h_1]; exact h
  have hlt : r < elems.length := by wr_omega
  sep_run
  sep_apply idxSetList_intro h_2
  sep_apply idxSet_intro h_1
  sep_entail
  rw [h_2.elems_getElem hrl, ← h_1]
  exact List.mem_toFinset.mpr (List.getElem_mem hrl)

theorem idxSetGet_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetGet) :
    Meets w p f (idxSetGetSpec.withCost fun _ _ => 14) :=
  (idxSetGet_meetsPriv hp).meets

/-! ### Membership -/

wram_def idxSetMem (a, x) {
  N := mem[a + 1]
  if x < N {
    p := mem[a + 2 + N + x]
    return 0 < p
  } else {
    return 0
  }
}

/-- Membership query (ordered view), valid for any `x : ℕ`. -/
def idxSetMemListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x]⌝ * idxSetList a N l
  post := fun (N, l) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, x] ∧ v = if x ∈ l then 1 else 0⌝ * idxSetList a N l

/-- Membership query (`Finset` view), valid for any `x : ℕ`. -/
def idxSetMemSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x]⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, x] ∧ v = if x ∈ S then 1 else 0⌝ * idxSet a N S

theorem idxSetMem_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetMem) :
    MeetsPriv w p f (idxSetMemListSpec.withCost fun _ _ => 30) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_words
  sep_apply idxSetList_eq a N l
  have hpl := h.pos_len
  sep_run
  · sep_apply idxSetList_intro h
    sep_entail
  · have hiff := h.pos_pos_iff hcond
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hiff
    by_cases hm : x ∈ l
    · simp only [hm, ↓reduceIte, hiff.mpr hm]
    · simp only [hm, ↓reduceIte, show ¬(0 < pos[x]'(by wr_omega)) from fun h0 => hm (hiff.mp h0)]
  · sep_apply idxSetList_intro h
    sep_entail
  · have hnot : x ∉ l := fun hm => by have := h.lt x hm; wr_omega
    simp only [hnot, ↓reduceIte]

theorem idxSetMem_meetsList {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetMem) :
    Meets w p f (idxSetMemListSpec.withCost fun _ _ => 30) :=
  (idxSetMem_meetsListPriv hp).meets

theorem idxSetMem_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetMem) :
    MeetsPriv w p f (idxSetMemSpec.withCost fun _ _ => 30) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hpl := h_1.pos_len
  sep_run
  · sep_apply idxSetList_intro h_1
    sep_apply idxSet_intro h
    sep_entail
  · have hiff := h_1.pos_pos_iff hcond
    rw [List.getD_eq_getElem _ _ (by wr_omega)] at hiff
    rw [← h]
    by_cases hm : x ∈ l
    · simp only [List.mem_toFinset, hm, ↓reduceIte, hiff.mpr hm]
    · simp only [List.mem_toFinset, hm, ↓reduceIte,
        show ¬(0 < pos[x]'(by wr_omega)) from fun h0 => hm (hiff.mp h0)]
  · sep_apply idxSetList_intro h_1
    sep_apply idxSet_intro h
    sep_entail
  · have hnot : x ∉ l := fun hm => by have := h_1.lt x hm; wr_omega
    rw [← h]
    simp only [List.mem_toFinset, hnot, ↓reduceIte]

theorem idxSetMem_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some idxSetMem) :
    Meets w p f (idxSetMemSpec.withCost fun _ _ => 30) :=
  (idxSetMem_meetsPriv hp).meets

/-! ### Insert -/

wram_def idxSetInsert (a, x) {
  N := mem[a + 1]
  p := mem[a + 2 + N + x]
  if p == 0 {
    sz := mem[a]
    mem[a + 2 + sz] := x
    mem[a + 2 + N + x] := sz + 1
    mem[a] := sz + 1
  }
  return 0
}

/-- Insert `x < N` into an indexed set (ordered view; idempotent if already present). -/
def idxSetInsertListSpec : Spec (ℕ × List ℕ) where
  pre := fun (N, l) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ x < N⌝ * idxSetList a N l
  post := fun (N, l) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, x] ∧ v = 0⌝ * idxSetList a N (if x ∈ l then l else l ++ [x])

/-- Insert `x < N` into an indexed set (`Finset` view). -/
def idxSetInsertSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x] ∧ x < N⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, x] ∧ v = 0⌝ * idxSet a N (insert x S)

theorem idxSetInsert_meetsListPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetInsert) :
    MeetsPriv w p f (idxSetInsertListSpec.withCost fun _ _ => 55) := by
  intro isPriv
  sep_enter ⟨N, l⟩
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_1.elems_len
  have hpl := h_1.pos_len
  sep_step; sep_step; sep_step
  · have hp0 : pos.getD x 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hnot : x ∉ l := (h_1.pos_eq_zero_iff h).mp hp0
    have hlt := h_1.length_lt_of_not_mem h hnot
    sep_run
    have hI' := h_1.insert h hnot
    simp only [hnot, ↓reduceIte]
    have hlen' : (l ++ [x]).length = l.length + 1 := by simp
    rw [← hlen']
    sep_apply idxSetList_intro hI'
    sep_entail
  · have hpne : pos.getD x 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hmem : x ∈ l := by
      by_contra hnot; exact hpne ((h_1.pos_eq_zero_iff h).mpr hnot)
    sep_run
    simp only [hmem, ↓reduceIte]
    sep_apply idxSetList_intro h_1
    sep_entail

theorem idxSetInsert_meetsList {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetInsert) :
    Meets w p f (idxSetInsertListSpec.withCost fun _ _ => 55) :=
  (idxSetInsert_meetsListPriv hp).meets

theorem idxSetInsert_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetInsert) :
    MeetsPriv w p f (idxSetInsertSpec.withCost fun _ _ => 55) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_2.elems_len
  have hpl := h_2.pos_len
  sep_step; sep_step; sep_step
  · have hp0 : pos.getD x 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hnot : x ∉ l := (h_2.pos_eq_zero_iff h).mp hp0
    have hlt := h_2.length_lt_of_not_mem h hnot
    sep_run
    have hI' := h_2.insert h hnot
    have hlen' : (l ++ [x]).length = l.length + 1 := by simp
    have hfin' : (l ++ [x]).toFinset = insert x S := by
      rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, h_1]
      ext z; simp
    rw [← hlen']
    sep_apply idxSetList_intro hI'
    sep_apply idxSet_intro hfin'
    sep_entail
  · have hpne : pos.getD x 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hmem : x ∈ l := by
      by_contra hnot; exact hpne ((h_2.pos_eq_zero_iff h).mpr hnot)
    have hfin' : l.toFinset = insert x S := by
      rw [h_1, Finset.insert_eq_of_mem (h_1 ▸ List.mem_toFinset.mpr hmem)]
    sep_run
    sep_apply idxSetList_intro h_2
    sep_apply idxSet_intro hfin'
    sep_entail

theorem idxSetInsert_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetInsert) :
    Meets w p f (idxSetInsertSpec.withCost fun _ _ => 55) :=
  (idxSetInsert_meetsPriv hp).meets

/-! ### Delete -/

wram_def idxSetDelete (a, x) {
  N := mem[a + 1]
  if x < N {
    p := mem[a + 2 + N + x]
    if 0 < p {
      i := p - 1
      sz := mem[a]
      lastIdx := sz - 1
      y := mem[a + 2 + lastIdx]
      mem[a + 2 + i] := y
      mem[a + 2 + N + y] := p
      mem[a + 2 + N + x] := 0
      mem[a + 2 + lastIdx] := 0
      mem[a] := lastIdx
    }
  }
  return 0
}

/-- Delete `x` from an indexed set (`Finset` view), valid for any `x : ℕ`. -/
def idxSetDeleteSpec : Spec (ℕ × Finset ℕ) where
  pre := fun (N, S) args => ⨆ (a : ℕ) (x : ℕ), ⌜args = [a, x]⌝ * idxSet a N S
  post := fun (N, S) args v => ⨆ (a : ℕ) (x : ℕ),
    ⌜args = [a, x] ∧ v = 0⌝ * idxSet a N (S.erase x)

theorem idxSetDelete_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetDelete) :
    MeetsPriv w p f (idxSetDeleteSpec.withCost fun _ _ => 100) := by
  intro isPriv
  sep_enter ⟨N, S⟩
  sep_apply idxSet_eq a N S
  sep_words
  sep_apply idxSetList_eq a N l
  have hel := h_1.elems_len
  have hpl := h_1.pos_len
  sep_step; sep_step
  · sep_step; sep_step; sep_step
    · have hpos : 0 < pos.getD x 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; exact hcond_1
      obtain ⟨hi, hlx⟩ := h_1.pos_getElem_spec hcond hpos
      have hlast_lt : l.length - 1 < l.length := by wr_omega
      have hI' := h_1.delete hi
      dsimp only at hI'
      rw [hlx] at hI'
      have hy_eq : elems[l.length - 1]'(by wr_omega) = l[l.length - 1]'(by wr_omega) :=
        h_1.elems_getElem hlast_lt
      have hylt : elems[l.length - 1]'(by wr_omega) < N := by
        rw [hy_eq]; exact h_1.lt _ (List.getElem_mem hlast_lt)
      have hpi : pos[x]'(by wr_omega) = (pos.getD x 0 - 1) + 1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hidx_eq : pos[x]'(by wr_omega) - 1 = pos.getD x 0 - 1 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]
      sep_run
      have hlen' : (listSwapDelete l (pos.getD x 0 - 1)).length = l.length - 1 :=
        length_listSwapDelete (by wr_omega) _
      have hfin' : (listSwapDelete l (pos.getD x 0 - 1)).toFinset = S.erase x := by
        rw [toFinset_listSwapDelete h_1.nodup hi, hlx, h]
      subst hi_1; subst hlastIdx
      rw [hidx_eq, hy_eq, hpi,
        show (a ↦ l.length - 1) = (a ↦ (listSwapDelete l (pos.getD x 0 - 1)).length) by rw [hlen']]
      sep_apply idxSetList_intro hI'
      sep_apply idxSet_intro hfin'
      sep_entail
    · have hnot : x ∉ l := by
        have hp0 : pos.getD x 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        exact (h_1.pos_eq_zero_iff hcond).mp hp0
      have hS : S.erase x = S := Finset.erase_eq_of_notMem (by rw [← h]; simpa using hnot)
      sep_run
      rw [hS]
      sep_apply idxSetList_intro h_1
      sep_apply idxSet_intro h
      sep_entail
  · have hnot : x ∉ l := fun hm => by have := h_1.lt x hm; wr_omega
    have hS : S.erase x = S := Finset.erase_eq_of_notMem (by rw [← h]; simpa using hnot)
    sep_run
    rw [hS]
    sep_apply idxSetList_intro h_1
    sep_apply idxSet_intro h
    sep_entail

theorem idxSetDelete_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some idxSetDelete) :
    Meets w p f (idxSetDeleteSpec.withCost fun _ _ => 100) :=
  (idxSetDelete_meetsPriv hp).meets

/-! ### Costs up to a constant -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem idxSetInit_meetsListPrivO (hp : p.procs[f]? = some idxSetInit) :
    MeetsPrivO w p f idxSetInitListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetInit_meetsListPriv hp) ⟨12, fun _ => by simp⟩

theorem idxSetInit_meetsListO (hp : p.procs[f]? = some idxSetInit) :
    MeetsO w p f idxSetInitListSpec fun _ _ => 1 :=
  (idxSetInit_meetsListPrivO hp).meetsO

theorem idxSetInit_meetsPrivO (hp : p.procs[f]? = some idxSetInit) :
    MeetsPrivO w p f idxSetInitSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetInit_meetsPriv hp) ⟨12, fun _ => by simp⟩

theorem idxSetInit_meetsO (hp : p.procs[f]? = some idxSetInit) :
    MeetsO w p f idxSetInitSpec fun _ _ => 1 :=
  (idxSetInit_meetsPrivO hp).meetsO

theorem idxSetNew_meetsListPrivO (hp : p.procs[f]? = some idxSetNew) :
    MeetsPrivO w p f (idxSetNewListSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetNew_meetsListPriv hp) ⟨20, fun _ => by simp⟩

theorem idxSetNew_meetsListO (hp : p.procs[f]? = some idxSetNew) :
    MeetsO w p f (idxSetNewListSpec w) fun _ _ => 1 :=
  (idxSetNew_meetsListPrivO hp).meetsO

theorem idxSetNew_meetsPrivO (hp : p.procs[f]? = some idxSetNew) :
    MeetsPrivO w p f (idxSetNewSpec w) fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetNew_meetsPriv hp) ⟨20, fun _ => by simp⟩

theorem idxSetNew_meetsO (hp : p.procs[f]? = some idxSetNew) :
    MeetsO w p f (idxSetNewSpec w) fun _ _ => 1 :=
  (idxSetNew_meetsPrivO hp).meetsO

theorem idxSetSize_meetsListPrivO (hp : p.procs[f]? = some idxSetSize) :
    MeetsPrivO w p f idxSetSizeListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetSize_meetsListPriv hp) ⟨10, fun _ => by simp⟩

theorem idxSetSize_meetsListO (hp : p.procs[f]? = some idxSetSize) :
    MeetsO w p f idxSetSizeListSpec fun _ _ => 1 :=
  (idxSetSize_meetsListPrivO hp).meetsO

theorem idxSetSize_meetsPrivO (hp : p.procs[f]? = some idxSetSize) :
    MeetsPrivO w p f idxSetSizeSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetSize_meetsPriv hp) ⟨10, fun _ => by simp⟩

theorem idxSetSize_meetsO (hp : p.procs[f]? = some idxSetSize) :
    MeetsO w p f idxSetSizeSpec fun _ _ => 1 :=
  (idxSetSize_meetsPrivO hp).meetsO

theorem idxSetCap_meetsListPrivO (hp : p.procs[f]? = some idxSetCap) :
    MeetsPrivO w p f idxSetCapListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetCap_meetsListPriv hp) ⟨10, fun _ => by simp⟩

theorem idxSetCap_meetsListO (hp : p.procs[f]? = some idxSetCap) :
    MeetsO w p f idxSetCapListSpec fun _ _ => 1 :=
  (idxSetCap_meetsListPrivO hp).meetsO

theorem idxSetCap_meetsPrivO (hp : p.procs[f]? = some idxSetCap) :
    MeetsPrivO w p f idxSetCapSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetCap_meetsPriv hp) ⟨10, fun _ => by simp⟩

theorem idxSetCap_meetsO (hp : p.procs[f]? = some idxSetCap) :
    MeetsO w p f idxSetCapSpec fun _ _ => 1 :=
  (idxSetCap_meetsPrivO hp).meetsO

theorem idxSetGet_meetsListPrivO (hp : p.procs[f]? = some idxSetGet) :
    MeetsPrivO w p f idxSetGetListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetGet_meetsListPriv hp) ⟨14, fun _ => by simp⟩

theorem idxSetGet_meetsListO (hp : p.procs[f]? = some idxSetGet) :
    MeetsO w p f idxSetGetListSpec fun _ _ => 1 :=
  (idxSetGet_meetsListPrivO hp).meetsO

theorem idxSetGet_meetsPrivO (hp : p.procs[f]? = some idxSetGet) :
    MeetsPrivO w p f idxSetGetSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetGet_meetsPriv hp) ⟨14, fun _ => by simp⟩

theorem idxSetGet_meetsO (hp : p.procs[f]? = some idxSetGet) :
    MeetsO w p f idxSetGetSpec fun _ _ => 1 :=
  (idxSetGet_meetsPrivO hp).meetsO

theorem idxSetMem_meetsListPrivO (hp : p.procs[f]? = some idxSetMem) :
    MeetsPrivO w p f idxSetMemListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetMem_meetsListPriv hp) ⟨30, fun _ => by simp⟩

theorem idxSetMem_meetsListO (hp : p.procs[f]? = some idxSetMem) :
    MeetsO w p f idxSetMemListSpec fun _ _ => 1 :=
  (idxSetMem_meetsListPrivO hp).meetsO

theorem idxSetMem_meetsPrivO (hp : p.procs[f]? = some idxSetMem) :
    MeetsPrivO w p f idxSetMemSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetMem_meetsPriv hp) ⟨30, fun _ => by simp⟩

theorem idxSetMem_meetsO (hp : p.procs[f]? = some idxSetMem) :
    MeetsO w p f idxSetMemSpec fun _ _ => 1 :=
  (idxSetMem_meetsPrivO hp).meetsO

theorem idxSetInsert_meetsListPrivO (hp : p.procs[f]? = some idxSetInsert) :
    MeetsPrivO w p f idxSetInsertListSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetInsert_meetsListPriv hp) ⟨55, fun _ => by simp⟩

theorem idxSetInsert_meetsListO (hp : p.procs[f]? = some idxSetInsert) :
    MeetsO w p f idxSetInsertListSpec fun _ _ => 1 :=
  (idxSetInsert_meetsListPrivO hp).meetsO

theorem idxSetInsert_meetsPrivO (hp : p.procs[f]? = some idxSetInsert) :
    MeetsPrivO w p f idxSetInsertSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetInsert_meetsPriv hp) ⟨55, fun _ => by simp⟩

theorem idxSetInsert_meetsO (hp : p.procs[f]? = some idxSetInsert) :
    MeetsO w p f idxSetInsertSpec fun _ _ => 1 :=
  (idxSetInsert_meetsPrivO hp).meetsO

theorem idxSetDelete_meetsPrivO (hp : p.procs[f]? = some idxSetDelete) :
    MeetsPrivO w p f idxSetDeleteSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (idxSetDelete_meetsPriv hp) ⟨100, fun _ => by simp⟩

theorem idxSetDelete_meetsO (hp : p.procs[f]? = some idxSetDelete) :
    MeetsO w p f idxSetDeleteSpec fun _ _ => 1 :=
  (idxSetDelete_meetsPrivO hp).meetsO

end Vizing
