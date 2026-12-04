module

public import WordRAM.Sep.Tactic
public import WordRAM.Sep.Layouts
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Log

/-!
# Union-Find with lazy flip parities and path endpoints (`PathUF`): definitions and invariants

This file defines the memory layout, invariant, and separation-logic assertion for `PathUF`, a
union-by-size union-find over `V` vertices `{0, …, V - 1}` where each component stores:

* its two path endpoints `end1[r], end2[r] < V` and their current missing-color bits
  `miss1[r], miss2[r] ∈ {0, 1}` (at the root `r`), and
* a relative flip bit `relFlip[x] ∈ {0, 1}` at every vertex `x`, such that the cumulative parity
  `par x ∈ {0, 1}` of `x` is the modulo-2 sum of `relFlip` along the parent chain from `x` to its
  root `S x`.

Key algebraic properties proved here:
* Flipping a root `r` (`relFlip[r] ↦ 1 - relFlip[r]`, and flipping `miss1[r], miss2[r]` when
  `size[r] > 1`) flips `par z` for every `z` with `S z = r` and leaves `par z` unchanged for all
  other `z`.
* Linking a smaller root `ry` below `rx` with `relFlip[ry] := (relFlip[ry] + relFlip[rx]) % 2`
  preserves `par z` for **every** vertex `z < V` (both inside and outside the merged components).
* Union by size bounds the tree depth by `Nat.log 2 V`, so every find, parity query, flip, and
  merge runs in `O(log V + 1)` steps.

Memory layout at base address `a` (`7 * V` contiguous cells):
* `a + 0 * V .. a + 1 * V - 1`: `parent`
* `a + 1 * V .. a + 2 * V - 1`: `size`
* `a + 2 * V .. a + 3 * V - 1`: `relFlip` (`∈ {0, 1}`)
* `a + 3 * V .. a + 4 * V - 1`: `end1` (`< V`)
* `a + 4 * V .. a + 5 * V - 1`: `end2` (`< V`)
* `a + 5 * V .. a + 6 * V - 1`: `miss1` (`∈ {0, 1}`)
* `a + 6 * V .. a + 7 * V - 1`: `miss2` (`∈ {0, 1}`)
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

/-! ### Bit arithmetic helpers -/

/-- Flip a bit `b ∈ {0, 1}`. -/
def flipBit (b : ℕ) : ℕ := 1 - b

/-- Modulo-2 sum (XOR) of two bits. -/
def xorBit (a b : ℕ) : ℕ := (a + b) % 2

theorem flipBit_lt {b : ℕ} : flipBit b < 2 := by
  unfold flipBit; wr_omega

theorem flipBit_invol {b : ℕ} (hb : b < 2) : flipBit (flipBit b) = b := by
  unfold flipBit; wr_omega

theorem xorBit_lt (a b : ℕ) : xorBit a b < 2 := by
  unfold xorBit; wr_omega

theorem xorBit_zero_right {a : ℕ} (ha : a < 2) : xorBit a 0 = a := by
  unfold xorBit; wr_omega

theorem xorBit_zero_left {a : ℕ} (ha : a < 2) : xorBit 0 a = a := by
  unfold xorBit; wr_omega

theorem xorBit_one_right {a : ℕ} (ha : a < 2) : xorBit a 1 = flipBit a := by
  unfold xorBit flipBit; wr_omega

theorem xorBit_comm (a b : ℕ) : xorBit a b = xorBit b a := by
  unfold xorBit; wr_omega

theorem xorBit_assoc (a b c : ℕ) : xorBit (xorBit a b) c = xorBit a (xorBit b c) := by
  unfold xorBit; wr_omega

theorem xorBit_cancel_right {a b : ℕ} (ha : a < 2) : xorBit (xorBit a b) b = a := by
  unfold xorBit; wr_omega

theorem xorBit_cancel_left {a b : ℕ} (hb : b < 2) : xorBit a (xorBit a b) = b := by
  unfold xorBit; wr_omega

/-! ### Abstract PathUF state and invariant -/

/-- Component size in `{0, …, V - 1}` for representative function `S`. -/
def pufClassSize (V : ℕ) (S : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((Finset.range V).filter fun z => S z = r).card

theorem pufClassSize_le (V : ℕ) (S : ℕ → ℕ) (r : ℕ) : pufClassSize V S r ≤ V := by
  unfold pufClassSize
  exact (Finset.card_filter_le _ _).trans (Finset.card_range V).le

theorem pufClassSize_add_le (V : ℕ) (S : ℕ → ℕ) {r₁ r₂ : ℕ} (hne : r₁ ≠ r₂) :
    pufClassSize V S r₁ + pufClassSize V S r₂ ≤ V := by
  unfold pufClassSize
  rw [← Finset.card_union_of_disjoint
    (Finset.disjoint_filter.2 fun z _ h₁ h₂ => hne (h₁.symm.trans h₂))]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))).trans (Finset.card_range V).le

theorem pufClassSize_link {V : ℕ} {S : ℕ → ℕ} {rx ry : ℕ} (hne : rx ≠ ry) (r : ℕ) :
    pufClassSize V (fun z => if S z = ry then rx else S z) r =
      if r = rx then pufClassSize V S rx + pufClassSize V S ry
      else if r = ry then 0 else pufClassSize V S r := by
  unfold pufClassSize
  split_ifs with h₁ h₂
  · subst h₁
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_union]; split_ifs <;> tauto
    · exact Finset.disjoint_filter.2 fun z _ h₁ h₂ => hne (h₁.symm.trans h₂)
  · subst h₂
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _; beta_reduce; split_ifs <;> wr_omega
  · congr 1; ext z; simp only [Finset.mem_filter, Finset.mem_range]; split_ifs <;> wr_omega

/-- Abstract state of a `PathUF` on `V` vertices:
* `S x`: representative (root) of `x`'s component,
* `par x`: cumulative flip parity of `x` (`< 2`),
* `ep r`: pair `(end1, end2)` of endpoints stored at root `r`,
* `ms r`: pair `(miss1, miss2)` of missing-color bits (`< 2`) stored at root `r`. -/
structure PathUFState where
  S : ℕ → ℕ
  par : ℕ → ℕ
  ep : ℕ → ℕ × ℕ
  ms : ℕ → ℕ × ℕ

/-- Concrete 7-array representation of `PathUF` in memory. -/
structure PathUFArrays where
  parent : List ℕ
  size : List ℕ
  relFlip : List ℕ
  end1 : List ℕ
  end2 : List ℕ
  miss1 : List ℕ
  miss2 : List ℕ

/-- Memory representation invariant for `PathUF` on `V` vertices with depth function `d`. -/
structure PathUFInv (V : ℕ) (arr : PathUFArrays) (st : PathUFState) (d : ℕ → ℕ) : Prop where
  parent_len : arr.parent.length = V
  size_len : arr.size.length = V
  relFlip_len : arr.relFlip.length = V
  end1_len : arr.end1.length = V
  end2_len : arr.end2.length = V
  miss1_len : arr.miss1.length = V
  miss2_len : arr.miss2.length = V
  rep_lt : ∀ x < V, st.S x < V
  rep_rep : ∀ x < V, st.S (st.S x) = st.S x
  par_lt : ∀ x < V, st.par x < 2
  relFlip_lt : ∀ x < V, arr.relFlip.getD x 0 < 2
  ep_lt : ∀ r < V, st.S r = r → (st.ep r).1 < V ∧ (st.ep r).2 < V
  ms_lt : ∀ r < V, st.S r = r → (st.ms r).1 < 2 ∧ (st.ms r).2 < 2
  root : ∀ x < V, st.S x = x →
    arr.parent.getD x 0 = x ∧
    d x = 0 ∧
    arr.size.getD x 0 = pufClassSize V st.S x ∧
    arr.relFlip.getD x 0 = st.par x ∧
    arr.end1.getD x 0 = (st.ep x).1 ∧
    arr.end2.getD x 0 = (st.ep x).2 ∧
    arr.miss1.getD x 0 = (st.ms x).1 ∧
    arr.miss2.getD x 0 = (st.ms x).2
  step : ∀ x < V, st.S x ≠ x →
    arr.parent.getD x 0 ≠ x ∧
    arr.parent.getD x 0 < V ∧
    st.S (arr.parent.getD x 0) = st.S x ∧
    d x = d (arr.parent.getD x 0) + 1 ∧
    st.par x = xorBit (arr.relFlip.getD x 0) (st.par (arr.parent.getD x 0))
  depth : ∀ x < V, 2 ^ d x ≤ pufClassSize V st.S (st.S x)

theorem PathUFInv.depth_le_log {V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (hI : PathUFInv V arr st d) {x : ℕ} (hx : x < V) : d x ≤ Nat.log 2 V :=
  Nat.le_log_of_pow_le (by norm_num) ((hI.depth x hx).trans (pufClassSize_le V st.S _))

theorem PathUFInv.classSize_pos {V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (_hI : PathUFInv V arr st d) {r : ℕ} (hr : r < V) (hSr : st.S r = r) :
    1 ≤ pufClassSize V st.S r := by
  unfold pufClassSize
  exact Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hSr⟩⟩

theorem puf_getD_set (l : List ℕ) (i j v : ℕ) :
    (l.set j v).getD i 0 = if i = j ∧ j < l.length then v else l.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases h : i = j
  · subst h
    by_cases hj : i < l.length <;> simp [hj]
  · simp [Ne.symm h, h]

/-! ### Initial state (all singletons) -/

/-- Initial singleton `PathUFState` on `V` vertices. -/
def pathUFInitState : PathUFState where
  S := id
  par := fun _ => 0
  ep := fun x => (x, x)
  ms := fun _ => (0, 0)

/-- Initial singleton arrays on `V` vertices. -/
def pathUFInitArrays (V : ℕ) : PathUFArrays where
  parent := List.range V
  size := List.replicate V 1
  relFlip := List.replicate V 0
  end1 := List.range V
  end2 := List.range V
  miss1 := List.replicate V 0
  miss2 := List.replicate V 0

theorem pathUFInv_init (V : ℕ) :
    PathUFInv V (pathUFInitArrays V) pathUFInitState (fun _ => 0) where
  parent_len := by simp [pathUFInitArrays]
  size_len := by simp [pathUFInitArrays]
  relFlip_len := by simp [pathUFInitArrays]
  end1_len := by simp [pathUFInitArrays]
  end2_len := by simp [pathUFInitArrays]
  miss1_len := by simp [pathUFInitArrays]
  miss2_len := by simp [pathUFInitArrays]
  rep_lt x hx := hx
  rep_rep _ _ := rfl
  par_lt _ _ := by dsimp only [pathUFInitState]; omega
  relFlip_lt x hx := by
    simp only [pathUFInitArrays]
    rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    omega
  ep_lt r hr _ := ⟨hr, hr⟩
  ms_lt _ _ _ := by dsimp only [pathUFInitState]; exact ⟨by omega, by omega⟩
  root x hx _ := by
    have hc : pufClassSize V id x = 1 := by
      unfold pufClassSize
      rw [Finset.card_eq_one]
      exact ⟨x, by ext z; simp only [Finset.mem_filter, Finset.mem_range, id_eq,
        Finset.mem_singleton]; wr_omega⟩
    refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [pathUFInitArrays]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [hc, List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_range]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
    · simp only [pathUFInitArrays, pathUFInitState]
      rw [List.getD_eq_getElem _ _ (by simp [hx]), List.getElem_replicate]
  step _ _ h := absurd rfl h
  depth x hx := by
    unfold pufClassSize
    rw [pow_zero]
    exact Finset.card_pos.2 ⟨x, by simp [hx]⟩

/-! ### Flipping a root component -/

/-- Flip the component with root `r`: flips `par z` for every `z` with `S z = r`, and flips
`ms r` when `pufClassSize V S r > 1`. -/
def pathUFFlipState (V : ℕ) (st : PathUFState) (r : ℕ) : PathUFState where
  S := st.S
  par := fun z => if st.S z = r then flipBit (st.par z) else st.par z
  ep := st.ep
  ms := fun x =>
    if x = r ∧ 1 < pufClassSize V st.S r then (flipBit (st.ms r).1, flipBit (st.ms r).2)
    else st.ms x

/-- Flipping root `r` preserves `PathUFInv`. -/
theorem PathUFInv.flip {V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (hI : PathUFInv V arr st d) {r : ℕ} (hr : r < V) (hSr : st.S r = r) :
    let arr' : PathUFArrays := {
      arr with
      relFlip := arr.relFlip.set r (flipBit (arr.relFlip.getD r 0))
      miss1 := if 1 < pufClassSize V st.S r then arr.miss1.set r (flipBit (arr.miss1.getD r 0))
        else arr.miss1
      miss2 := if 1 < pufClassSize V st.S r then arr.miss2.set r (flipBit (arr.miss2.getD r 0))
        else arr.miss2
    }
    PathUFInv V arr' (pathUFFlipState V st r) d := by
  dsimp only
  have hrl := hI.relFlip_len
  have hm1l := hI.miss1_len
  have hm2l := hI.miss2_len
  have hroot_r := hI.root r hr hSr
  refine {
    parent_len := hI.parent_len
    size_len := hI.size_len
    relFlip_len := by simp [hrl]
    end1_len := hI.end1_len
    end2_len := hI.end2_len
    miss1_len := by split_ifs <;> simp [hm1l]
    miss2_len := by split_ifs <;> simp [hm2l]
    rep_lt := hI.rep_lt
    rep_rep := hI.rep_rep
    par_lt := fun x hx => by
      dsimp only [pathUFFlipState]
      split_ifs
      · exact flipBit_lt
      · exact hI.par_lt x hx
    relFlip_lt := fun x hx => by
      rw [puf_getD_set, hrl]
      split_ifs
      · exact flipBit_lt
      · exact hI.relFlip_lt x hx
    ep_lt := hI.ep_lt
    ms_lt := fun x hx hSx => by
      dsimp only [pathUFFlipState]
      split_ifs
      · exact ⟨flipBit_lt, flipBit_lt⟩
      · exact hI.ms_lt x hx hSx
    root := fun x hx hSx => by
      obtain ⟨hp, hd, hsz, hrf, he1, he2, hm1, hm2⟩ := hI.root x hx hSx
      dsimp only [pathUFFlipState]
      refine ⟨hp, hd, hsz, ?_, he1, he2, ?_, ?_⟩
      · rw [puf_getD_set, hrl]
        by_cases hxr : x = r
        · subst hxr; simp only [hr, and_self, ↓reduceIte, hSr, hrf]
        · have hne : st.S x ≠ r := by dsimp only [pathUFFlipState] at hSx; rw [hSx]; exact hxr
          simp only [hxr, false_and, ↓reduceIte, hne, hrf]
      · by_cases hgt : 1 < pufClassSize V st.S r
        · simp only [hgt, ↓reduceIte, puf_getD_set, hm1l, and_true]
          by_cases hxr : x = r
          · subst hxr; simp only [hr, and_self, ↓reduceIte, hm1]
          · simp only [hxr, false_and, ↓reduceIte, hm1]
        · simp only [hgt, and_false, ↓reduceIte, hm1]
      · by_cases hgt : 1 < pufClassSize V st.S r
        · simp only [hgt, ↓reduceIte, puf_getD_set, hm2l, and_true]
          by_cases hxr : x = r
          · subst hxr; simp only [hr, and_self, ↓reduceIte, hm2]
          · simp only [hxr, false_and, ↓reduceIte, hm2]
        · simp only [hgt, and_false, ↓reduceIte, hm2]
    step := fun x hx hSx => by
      obtain ⟨hp, hpl, hpS, hpd, hpp⟩ := hI.step x hx hSx
      have hxr : x ≠ r := fun h => hSx (h ▸ hSr)
      dsimp only [pathUFFlipState]
      refine ⟨hp, hpl, hpS, hpd, ?_⟩
      rw [puf_getD_set, hrl]
      simp only [hxr, false_and, ↓reduceIte, hpS]
      by_cases hSxr : st.S x = r
      · simp only [hSxr, ↓reduceIte]
        have h1 := hI.relFlip_lt x hx
        have h2 := hI.par_lt (arr.parent.getD x 0) hpl
        rw [hpp]; unfold xorBit flipBit at *; wr_omega
      · simp only [hSxr, ↓reduceIte]
        exact hpp
    depth := hI.depth
  }

/-! ### Linking two roots by size (preserving all parities) -/

/-- State after linking root `ry` below root `rx` (`rx ≠ ry`) with new endpoint pair `newEp` and
missing-color pair `newMs`. Notice that `par` is completely unchanged! -/
def pathUFLinkState (st : PathUFState) (rx ry : ℕ) (newEp newMs : ℕ × ℕ) : PathUFState where
  S := fun z => if st.S z = ry then rx else st.S z
  par := st.par
  ep := fun z => if z = rx then newEp else st.ep z
  ms := fun z => if z = rx then newMs else st.ms z

/-- Linking root `ry` (smaller) below root `rx` (larger) with `relFlip[ry] := xorBit (relFlip[ry]) (relFlip[rx])`
preserves `PathUFInv` and keeps `st.par` unchanged for every vertex! -/
theorem PathUFInv.link {V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (hI : PathUFInv V arr st d) {rx ry : ℕ} {newEp newMs : ℕ × ℕ}
    (hrx : rx < V) (hry : ry < V) (hSx : st.S rx = rx) (hSy : st.S ry = ry) (hne : rx ≠ ry)
    (hsz : pufClassSize V st.S ry ≤ pufClassSize V st.S rx)
    (hep : newEp.1 < V ∧ newEp.2 < V) (hms : newMs.1 < 2 ∧ newMs.2 < 2) :
    let arr' : PathUFArrays := {
      parent := arr.parent.set ry rx
      size := arr.size.set rx (pufClassSize V st.S rx + pufClassSize V st.S ry)
      relFlip := arr.relFlip.set ry (xorBit (arr.relFlip.getD ry 0) (arr.relFlip.getD rx 0))
      end1 := arr.end1.set rx newEp.1
      end2 := arr.end2.set rx newEp.2
      miss1 := arr.miss1.set rx newMs.1
      miss2 := arr.miss2.set rx newMs.2
    }
    PathUFInv V arr' (pathUFLinkState st rx ry newEp newMs)
      (fun z => if st.S z = ry then d z + 1 else d z) := by
  dsimp only
  have hpl := hI.parent_len
  have hsl := hI.size_len
  have hrl := hI.relFlip_len
  have he1l := hI.end1_len
  have he2l := hI.end2_len
  have hm1l := hI.miss1_len
  have hm2l := hI.miss2_len
  obtain ⟨_, hdrx, _, hrfx, _, _, _, _⟩ := hI.root rx hrx hSx
  obtain ⟨_, hdry, _, hrfy, _, _, _, _⟩ := hI.root ry hry hSy
  refine {
    parent_len := by simp [hpl]
    size_len := by simp [hsl]
    relFlip_len := by simp [hrl]
    end1_len := by simp [he1l]
    end2_len := by simp [he2l]
    miss1_len := by simp [hm1l]
    miss2_len := by simp [hm2l]
    rep_lt := fun x hx => by
      dsimp only [pathUFLinkState]
      split_ifs; exacts [hrx, hI.rep_lt x hx]
    rep_rep := fun x hx => by
      dsimp only [pathUFLinkState]
      by_cases h₁ : st.S x = ry
      · simp only [h₁, ↓reduceIte, hSx, hne]
      · simp only [h₁, ↓reduceIte, hI.rep_rep x hx]
    par_lt := hI.par_lt
    relFlip_lt := fun x hx => by
      rw [puf_getD_set, hrl]
      split_ifs
      · exact xorBit_lt _ _
      · exact hI.relFlip_lt x hx
    ep_lt := fun r hr hSr => by
      dsimp only [pathUFLinkState] at hSr ⊢
      by_cases h₁ : st.S r = ry
      · simp only [h₁, ↓reduceIte] at hSr
        subst hSr; exact absurd (hSx.symm.trans h₁) hne
      · simp only [h₁, ↓reduceIte] at hSr
        by_cases h2 : r = rx
        · simp only [h2, ↓reduceIte]; exact hep
        · simp only [h2, ↓reduceIte]; exact hI.ep_lt r hr hSr
    ms_lt := fun r hr hSr => by
      dsimp only [pathUFLinkState] at hSr ⊢
      by_cases h₁ : st.S r = ry
      · simp only [h₁, ↓reduceIte] at hSr
        subst hSr; exact absurd (hSx.symm.trans h₁) hne
      · simp only [h₁, ↓reduceIte] at hSr
        by_cases h2 : r = rx
        · simp only [h2, ↓reduceIte]; exact hms
        · simp only [h2, ↓reduceIte]; exact hI.ms_lt r hr hSr
    root := fun x hx hroot => by
      dsimp only [pathUFLinkState] at hroot ⊢
      by_cases h₁ : st.S x = ry
      · simp only [h₁, ↓reduceIte] at hroot
        subst hroot; exact absurd (hSx.symm.trans h₁) hne
      · simp only [h₁, ↓reduceIte] at hroot ⊢
        obtain ⟨hp, hd, hcs, hrf, he1, he2, hm1, hm2⟩ := hI.root x hx hroot
        have hxy : x ≠ ry := fun h => h₁ (hroot.trans h)
        refine ⟨?_, hd, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [puf_getD_set, hpl]; simp only [hxy, false_and, ↓reduceIte, hp]
        · rw [puf_getD_set, hsl, pufClassSize_link hne]
          by_cases hxr : x = rx
          · subst hxr; simp only [hrx, and_self, ↓reduceIte]
          · simp only [hxr, hxy, false_and, ↓reduceIte, hcs]
        · rw [puf_getD_set, hrl]; simp only [hxy, false_and, ↓reduceIte, hrf]
        · rw [puf_getD_set, he1l]
          by_cases hxr : x = rx
          · subst hxr; simp only [hrx, and_self, ↓reduceIte]
          · simp only [hxr, false_and, ↓reduceIte, he1]
        · rw [puf_getD_set, he2l]
          by_cases hxr : x = rx
          · subst hxr; simp only [hrx, and_self, ↓reduceIte]
          · simp only [hxr, false_and, ↓reduceIte, he2]
        · rw [puf_getD_set, hm1l]
          by_cases hxr : x = rx
          · subst hxr; simp only [hrx, and_self, ↓reduceIte]
          · simp only [hxr, false_and, ↓reduceIte, hm1]
        · rw [puf_getD_set, hm2l]
          by_cases hxr : x = rx
          · subst hxr; simp only [hrx, and_self, ↓reduceIte]
          · simp only [hxr, false_and, ↓reduceIte, hm2]
    step := fun x hx hstep => by
      dsimp only [pathUFLinkState] at hstep ⊢
      by_cases h₁ : st.S x = ry
      · simp only [h₁, ↓reduceIte] at hstep ⊢
        by_cases hxy : x = ry
        · subst hxy
          rw [puf_getD_set, hpl, puf_getD_set, hrl]
          simp only [hry, and_self, ↓reduceIte, hSx, hne, hdrx, hdry, hrfy, hrfx]
          refine ⟨hne, hrx, trivial, trivial, ?_⟩
          exact (xorBit_cancel_right (hI.par_lt x hx)).symm
        · obtain ⟨hp, hpl', hpS, hpd, hpp⟩ := hI.step x hx (by rw [h₁]; exact Ne.symm hxy)
          rw [puf_getD_set, hpl, puf_getD_set, hrl]
          simp only [hxy, false_and, ↓reduceIte, hpS, h₁, hpd]
          exact ⟨hp, hpl', trivial, trivial, hpp⟩
      · simp only [h₁, ↓reduceIte] at hstep ⊢
        have hxy : x ≠ ry := fun h => h₁ (h ▸ hSy)
        obtain ⟨hp, hpl', hpS, hpd, hpp⟩ := hI.step x hx hstep
        rw [puf_getD_set, hpl, puf_getD_set, hrl]
        simp only [hxy, false_and, ↓reduceIte, hpS, h₁, hpd]
        exact ⟨hp, hpl', trivial, trivial, hpp⟩
    depth := fun x hx => by
      dsimp only [pathUFLinkState]
      rw [pufClassSize_link hne]
      have hd := hI.depth x hx
      by_cases h₁ : st.S x = ry
      · simp only [h₁, ↓reduceIte] at hd ⊢
        rw [pow_succ]; wr_omega
      · by_cases h₂ : st.S x = rx
        · simp only [h₂, hne, ↓reduceIte] at hd ⊢; wr_omega
        · simp only [h₁, h₂, ↓reduceIte] at hd ⊢; exact hd
  }

/-! ### Separation-logic assertion for `PathUF` -/

/-- The `7 * V` cells starting at `a` hold the 7 arrays of `arr`. -/
def pathUFArraysAssn (a V : ℕ) (arr : PathUFArrays) : Assn :=
  Assn.list a arr.parent *
  Assn.list (a + V) arr.size *
  Assn.list (a + 2 * V) arr.relFlip *
  Assn.list (a + 3 * V) arr.end1 *
  Assn.list (a + 4 * V) arr.end2 *
  Assn.list (a + 5 * V) arr.miss1 *
  Assn.list (a + 6 * V) arr.miss2

/-- Ownership of a `PathUF` on `V` vertices at base address `a` representing abstract state `st`. -/
def pathUF (a V : ℕ) (st : PathUFState) : Assn :=
  ⨆ (arr : PathUFArrays) (d : ℕ → ℕ), ⌜PathUFInv V arr st d⌝ * pathUFArraysAssn a V arr

theorem pathUF_eq (a V : ℕ) (st : PathUFState) :
    pathUF a V st =
      ⨆ (arr : PathUFArrays) (d : ℕ → ℕ), ⌜PathUFInv V arr st d⌝ * pathUFArraysAssn a V arr :=
  rfl

theorem pathUF_intro {a V : ℕ} {arr : PathUFArrays} {st : PathUFState} {d : ℕ → ℕ}
    (hI : PathUFInv V arr st d) :
    Assn.list a arr.parent *
    Assn.list (a + V) arr.size *
    Assn.list (a + 2 * V) arr.relFlip *
    Assn.list (a + 3 * V) arr.end1 *
    Assn.list (a + 4 * V) arr.end2 *
    Assn.list (a + 5 * V) arr.miss1 *
    Assn.list (a + 6 * V) arr.miss2 ≤ pathUF a V st * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of arr (Assn.le_iSup_of d le_rfl))
  rw [Assn.pure_of_holds hI, one_mul]; rfl

theorem noDebt_pathUFArraysAssn (a V : ℕ) (arr : PathUFArrays) :
    Assn.NoDebt (pathUFArraysAssn a V arr) :=
  ((((((Assn.noDebt_list _ _).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)

theorem noDebt_pathUF (a V : ℕ) (st : PathUFState) : Assn.NoDebt (pathUF a V st) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    (Assn.noDebt_pure _).mul (noDebt_pathUFArraysAssn a V _)

instance Affine.pathUF {a V : ℕ} {st : PathUFState} : Affine (pathUF a V st) :=
  ⟨noDebt_pathUF a V st⟩

theorem WordFact.pathUF {w : ℕ} (a V : ℕ) (st : PathUFState) :
    WordFact w (pathUF a V st)
      ((0 < V → a + 7 * V ≤ 2 ^ w) ∧
       (∀ x < V, st.S x < V) ∧
       (∀ x < V, st.S (st.S x) = st.S x) ∧
       (∀ x < V, st.par x < 2)) := by
  refine WordFact.iSup fun arr => WordFact.iSup fun d => ?_
  dsimp only [pathUFArraysAssn]
  refine ((WordFact.pure _).mul (((((((WordFact.list a arr.parent).mul
    (WordFact.list (a + V) arr.size)).mul (WordFact.list (a + 2 * V) arr.relFlip)).mul
    (WordFact.list (a + 3 * V) arr.end1)).mul (WordFact.list (a + 4 * V) arr.end2)).mul
    (WordFact.list (a + 5 * V) arr.miss1)).mul (WordFact.list (a + 6 * V) arr.miss2))).mono ?_
  rintro ⟨hI, ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, -⟩, hm2End, -⟩⟩
  refine ⟨fun hV => ?_, hI.rep_lt, hI.rep_rep, hI.par_lt⟩
  have hne : arr.miss2 ≠ [] := List.ne_nil_of_length_pos (by rw [hI.miss2_len]; wr_omega)
  have hend := hm2End hne
  rw [hI.miss2_len] at hend
  wr_omega

instance AtomWords.pathUF {w a V : ℕ} {st : PathUFState} :
    AtomWords w (pathUF a V st)
      ((0 < V → a + 7 * V ≤ 2 ^ w) ∧
       (∀ x < V, st.S x < V) ∧
       (∀ x < V, st.S (st.S x) = st.S x) ∧
       (∀ x < V, st.par x < 2)) :=
  ⟨WordFact.pathUF a V st⟩

theorem free_split_pathUF (a V : ℕ) :
    Assn.free a (7 * V) =
      Assn.list a (List.replicate V 0) *
      Assn.list (a + V) (List.replicate V 0) *
      Assn.list (a + 2 * V) (List.replicate V 0) *
      Assn.list (a + 3 * V) (List.replicate V 0) *
      Assn.list (a + 4 * V) (List.replicate V 0) *
      Assn.list (a + 5 * V) (List.replicate V 0) *
      Assn.list (a + 6 * V) (List.replicate V 0) := by
  have h1 : 7 * V = V + (V + (V + (V + (V + (V + V))))) := by wr_omega
  rw [h1, Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add', Assn.free_add',
    Assn.free_add',
    show a + V + V = a + 2 * V by wr_omega,
    show a + 2 * V + V = a + 3 * V by wr_omega,
    show a + 3 * V + V = a + 4 * V by wr_omega,
    show a + 4 * V + V = a + 5 * V by wr_omega,
    show a + 5 * V + V = a + 6 * V by wr_omega]
  simp only [Assn.free]
  ac_rfl

theorem free_join_pathUF (a V : ℕ) :
    Assn.list a (List.replicate V 0) *
    Assn.list (a + V) (List.replicate V 0) *
    Assn.list (a + 2 * V) (List.replicate V 0) *
    Assn.list (a + 3 * V) (List.replicate V 0) *
    Assn.list (a + 4 * V) (List.replicate V 0) *
    Assn.list (a + 5 * V) (List.replicate V 0) *
    Assn.list (a + 6 * V) (List.replicate V 0) ≤ Assn.free a (7 * V) * Assn.gc := by
  rw [← free_split_pathUF]; exact Assn.le_mul_gc _

/-- Total memory cells used by a `PathUF` on `V` vertices. -/
def pathUFSpace (V : ℕ) : ℕ := 7 * V

end Sec3

end Vizing
