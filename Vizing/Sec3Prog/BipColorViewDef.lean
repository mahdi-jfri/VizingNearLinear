module

public import Vizing.Sec3Prog.BipColorBaseInit

/-!
# Parallel views on a frozen base bipartite coloring: definitions, invariants, and potential

Defines the overlay view data structure `bipView` on top of a frozen base coloring `bipBaseFrozen`
(`Vizing/Sec3Prog/BipColorDef.lean`), supporting the `r` parallel copies of Lemma 3.2:

* Each view owns pre-zeroed (`Assn.free`) overlay arrays `ovPhi/modEdges`, `ovInc/modInc`,
  `cursor/modCur`, and `freedHead/freedCol/freedNext/freedVert` of total size
  `bipViewSpace n m Δ cap = n * Δ + 2 * n + m + 13 * cap + 18`.
* `bipViewInit` takes `O(1)` time (no scan of `n`, `m`, or `n * Δ`).
* `bipViewGetColor` and `bipViewEdgeOfColor` read the overlay and fall back to `bipBaseFrozen` in
  `O(1)` time.
* `bipViewSetColor` records changes in `O(1)` amortized time, depositing credits into the view's
  potential `bipViewPot = 180 * phiFree + 260 * phiCur`.
* `bipViewMissingColor` finds a valid missing color `c ∈ G.miss Δ χ_view u` in `O(1)` amortized
  time (paying for stale `freed` pops via `phiFree` and occupied `missL0` skips via `phiCur`).
* `bipViewDiscard` and `bipViewCommit` run in `O(numSets + 1)` time and return all view memory
  completely zeroed (`Assn.free`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

open EdgeGraph Bipartite

/-! ### Amortized potential constants and `freedChain` / `phiCur` -/

/-- Potential credit per node in a vertex's `freed` list (pays for one pop iteration in
`bipViewMissingColor`). -/
def bipViewFreeCred : ℕ := 300

/-- Potential credit per occupied base-missing color at or past `cursor[u]` (pays for one cursor
advance iteration in `bipViewMissingColor`). -/
def bipViewCurCred : ℕ := 350

/-- The singly-linked list of freed colors starting from 1-based node pointer `hd` (`0` = empty,
`nd + 1` = node `nd`), terminating structurally because every active node satisfies
`freedNext[nd] ≤ nd`. -/
def freedChain (freedCol freedNext : List ℕ) : ℕ → List ℕ
  | 0 => []
  | nd + 1 =>
    if _h : freedNext.getD nd 0 ≤ nd then
      freedCol.getD nd 0 :: freedChain freedCol freedNext (freedNext.getD nd 0)
    else []

@[simp] theorem freedChain_zero (freedCol freedNext : List ℕ) :
    freedChain freedCol freedNext 0 = [] := by
  unfold freedChain; rfl

theorem freedChain_succ {freedCol freedNext : List ℕ} {nd : ℕ}
    (hle : freedNext.getD nd 0 ≤ nd) :
    freedChain freedCol freedNext (nd + 1) =
      freedCol.getD nd 0 :: freedChain freedCol freedNext (freedNext.getD nd 0) := by
  rw [freedChain]; simp only [hle, ↓reduceDIte]

/-- Updating `freedCol` and `freedNext` at index `k` does not affect `freedChain` for any head
`hd ≤ k`. -/
theorem freedChain_set_ge {freedCol freedNext : List ℕ} {k c nxt hd : ℕ} (hle : hd ≤ k) :
    freedChain (freedCol.set k c) (freedNext.set k nxt) hd =
      freedChain freedCol freedNext hd := by
  induction hd using Nat.strong_induction_on with
  | ind hd ih =>
    cases hd with
    | zero => simp [freedChain_zero]
    | succ nd =>
      have hne : nd ≠ k := by omega
      have hcol : (freedCol.set k c).getD nd 0 = freedCol.getD nd 0 := by
        rw [puf_getD_set]; simp [hne]
      have hnxt : (freedNext.set k nxt).getD nd 0 = freedNext.getD nd 0 := by
        rw [puf_getD_set]; simp [hne]
      rw [freedChain, freedChain, hcol, hnxt]
      split_ifs with hlt
      · congr 1; exact ih _ (by omega) (by omega)
      · rfl

/-- Total number of nodes across all vertices' `freed` lists (`Φ_free`). -/
def phiFree (n : ℕ) (freedHead freedCol freedNext : List ℕ) : ℕ :=
  ∑ u : Fin n, (freedChain freedCol freedNext (freedHead.getD u.1 0)).length

theorem phiFree_zero (n : ℕ) (freedCol freedNext : List ℕ) :
    phiFree n (List.replicate n 0) freedCol freedNext = 0 := by
  unfold phiFree
  refine Finset.sum_eq_zero fun u _ => ?_
  simp [List.getD_eq_getElem?_getD, u.2]

/-- Pushing one node `(c, oldHead)` at fresh pool index `k` (`∀ w < n, freedHead[w] ≤ k`) onto
vertex `u` increases `phiFree` by exactly `1`. -/
theorem phiFree_push {n k c : ℕ} {freedHead freedCol freedNext : List ℕ}
    (hhL : freedHead.length = n) (hcL : k < freedCol.length) (hnL : k < freedNext.length)
    (hle_all : ∀ w < n, freedHead.getD w 0 ≤ k) (u : Fin n) :
    phiFree n (freedHead.set u.1 (k + 1)) (freedCol.set k c)
      (freedNext.set k (freedHead.getD u.1 0)) =
    phiFree n freedHead freedCol freedNext + 1 := by
  unfold phiFree
  rw [← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => (freedChain (freedCol.set k c) (freedNext.set k (freedHead.getD u.1 0))
          ((freedHead.set u.1 (k + 1)).getD w.1 0)).length) (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => (freedChain freedCol freedNext (freedHead.getD w.1 0)).length) (Finset.mem_univ u)]
  have hhd_u : (freedHead.set u.1 (k + 1)).getD u.1 0 = k + 1 := by
    rw [puf_getD_set, hhL]; simp [u.2]
  have hnxt_k : (freedNext.set k (freedHead.getD u.1 0)).getD k 0 = freedHead.getD u.1 0 := by
    rw [puf_getD_set]; simp [hnL]
  have hcol_k : (freedCol.set k c).getD k 0 = c := by
    rw [puf_getD_set]; simp [hcL]
  have hchain_u : freedChain (freedCol.set k c) (freedNext.set k (freedHead.getD u.1 0)) (k + 1) =
      c :: freedChain freedCol freedNext (freedHead.getD u.1 0) := by
    rw [freedChain_succ (by rw [hnxt_k]; exact hle_all u.1 u.2), hcol_k, hnxt_k,
      freedChain_set_ge (hle_all u.1 u.2)]
  have hcongr : ∑ w ∈ Finset.univ.erase u,
      (freedChain (freedCol.set k c) (freedNext.set k (freedHead.getD u.1 0))
        ((freedHead.set u.1 (k + 1)).getD w.1 0)).length =
      ∑ w ∈ Finset.univ.erase u,
        (freedChain freedCol freedNext (freedHead.getD w.1 0)).length :=
    Finset.sum_congr rfl fun w hw => by
      have hne : w.1 ≠ u.1 := fun h => Finset.ne_of_mem_erase hw (Fin.ext h)
      rw [puf_getD_set, hhL]; simp only [hne, false_and, ↓reduceIte]
      rw [freedChain_set_ge (hle_all w.1 w.2)]
  rw [hhd_u, hchain_u, List.length_cons, hcongr]; omega

/-- Popping the head node `nd + 1` of vertex `u` decreases `phiFree` by exactly `1`. -/
theorem phiFree_pop {n : ℕ} {freedHead freedCol freedNext : List ℕ}
    (hhL : freedHead.length = n) (u : Fin n) {nd : ℕ}
    (hhu : freedHead.getD u.1 0 = nd + 1) (hle : freedNext.getD nd 0 ≤ nd) :
    phiFree n (freedHead.set u.1 (freedNext.getD nd 0)) freedCol freedNext + 1 =
      phiFree n freedHead freedCol freedNext := by
  unfold phiFree
  rw [← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => (freedChain freedCol freedNext ((freedHead.set u.1 (freedNext.getD nd 0)).getD w.1 0)).length)
        (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => (freedChain freedCol freedNext (freedHead.getD w.1 0)).length)
        (Finset.mem_univ u)]
  have hhd_u : (freedHead.set u.1 (freedNext.getD nd 0)).getD u.1 0 = freedNext.getD nd 0 := by
    rw [puf_getD_set, hhL]; simp [u.2]
  have hcongr : ∑ w ∈ Finset.univ.erase u,
      (freedChain freedCol freedNext ((freedHead.set u.1 (freedNext.getD nd 0)).getD w.1 0)).length =
      ∑ w ∈ Finset.univ.erase u,
        (freedChain freedCol freedNext (freedHead.getD w.1 0)).length :=
    Finset.sum_congr rfl fun w hw => by
      have hne : w.1 ≠ u.1 := fun h => Finset.ne_of_mem_erase hw (Fin.ext h)
      rw [puf_getD_set, hhL]; simp [hne]
  rw [hhd_u, hhu, freedChain_succ hle, List.length_cons, hcongr]; omega

/-- Number of base-missing colors of vertex `u` at index `≥ cur` that are currently occupied
(non-missing) under `χ_view` (`0` if `G.deg u = 0`). -/
noncomputable def badTailCount {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ : ℕ)
    (χ_view : Fin m → Option ℕ) (missL0 : ℕ → List ℕ) (cur : ℕ) (u : Fin n) : ℕ := by
  classical
  exact if 0 < G.deg u then
    ((Finset.range (missL0 u.1).length).filter fun i =>
      cur ≤ i ∧ (missL0 u.1).getD i 0 + 1 ∉ G.miss Δ χ_view u).card
  else 0

/-- Total occupied base-missing colors across all vertices at or past their cursors (`Φ_cur`). -/
noncomputable def phiCur {n m : ℕ} (G : EdgeGraph (Fin n) (Fin m)) (Δ : ℕ)
    (χ_view : Fin m → Option ℕ) (missL0 : ℕ → List ℕ) (cursor : List ℕ) : ℕ :=
  ∑ u : Fin n, badTailCount G Δ χ_view missL0 (cursor.getD u.1 0) u

theorem phiCur_init {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ}
    {χ_base : Fin m → Option ℕ} {missL0 : ℕ → List ℕ}
    (hL : ∀ u : Fin n, 0 < G.deg u →
      (missL0 u.1).Nodup ∧
      (missL0 u.1).toFinset = shiftDown (G.miss Δ χ_base u ∩ Finset.Icc 1 (G.deg u))) :
    phiCur G Δ χ_base missL0 (List.replicate n 0) = 0 := by
  classical
  unfold phiCur badTailCount
  refine Finset.sum_eq_zero fun u _ => ?_
  split_ifs with hdeg
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i hi
    have hi_lt : i < (missL0 u.1).length := Finset.mem_range.mp hi
    have hmem : (missL0 u.1).getD i 0 ∈ (missL0 u.1).toFinset := by
      rw [List.getD_eq_getElem _ _ hi_lt, List.mem_toFinset]; exact List.getElem_mem hi_lt
    rw [(hL u hdeg).2] at hmem
    have hpos : ∀ c ∈ G.miss Δ χ_base u ∩ Finset.Icc 1 (G.deg u), 1 ≤ c := fun c hc =>
      (Finset.mem_Icc.mp (Finset.mem_inter.mp hc).2).1
    have hmiss := (Finset.mem_inter.mp ((mem_shiftDown_iff hpos).mp hmem)).1
    intro hcond; exact hcond.2 hmiss
  · rfl

/-- Advancing `cursor[u]` past an occupied index `cur < (missL0 u.1).length` decreases `phiCur`
by exactly `1`. -/
theorem phiCur_advance {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ}
    {χ_view : Fin m → Option ℕ} {missL0 : ℕ → List ℕ} {cursor : List ℕ}
    (hcL : cursor.length = n) {u : Fin n} (hdeg : 0 < G.deg u)
    (hcur_lt : cursor.getD u.1 0 < (missL0 u.1).length)
    (hocc : (missL0 u.1).getD (cursor.getD u.1 0) 0 + 1 ∉ G.miss Δ χ_view u) :
    phiCur G Δ χ_view missL0 (cursor.set u.1 (cursor.getD u.1 0 + 1)) + 1 =
      phiCur G Δ χ_view missL0 cursor := by
  classical
  unfold phiCur
  rw [← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => badTailCount G Δ χ_view missL0 ((cursor.set u.1 (cursor.getD u.1 0 + 1)).getD w.1 0) w)
        (Finset.mem_univ u),
      ← Finset.add_sum_erase Finset.univ
        (fun w : Fin n => badTailCount G Δ χ_view missL0 (cursor.getD w.1 0) w)
        (Finset.mem_univ u)]
  have hcongr : ∑ w ∈ Finset.univ.erase u,
      badTailCount G Δ χ_view missL0 ((cursor.set u.1 (cursor.getD u.1 0 + 1)).getD w.1 0) w =
      ∑ w ∈ Finset.univ.erase u, badTailCount G Δ χ_view missL0 (cursor.getD w.1 0) w :=
    Finset.sum_congr rfl fun w hw => by
      have hne : w.1 ≠ u.1 := fun h => Finset.ne_of_mem_erase hw (Fin.ext h)
      rw [puf_getD_set, hcL]; simp [hne]
  have hcur_u : (cursor.set u.1 (cursor.getD u.1 0 + 1)).getD u.1 0 = cursor.getD u.1 0 + 1 := by
    rw [puf_getD_set, hcL]; simp [u.2]
  rw [hcongr, hcur_u]
  unfold badTailCount
  simp only [hdeg, ↓reduceIte]
  set cur := cursor.getD u.1 0
  set S1 := (Finset.range (missL0 u.1).length).filter fun i =>
    cur + 1 ≤ i ∧ (missL0 u.1).getD i 0 + 1 ∉ G.miss Δ χ_view u
  set S0 := (Finset.range (missL0 u.1).length).filter fun i =>
    cur ≤ i ∧ (missL0 u.1).getD i 0 + 1 ∉ G.miss Δ χ_view u
  have hnot : cur ∉ S1 := by simp [S1]
  have hins : S0 = insert cur S1 := by
    ext i
    simp only [S0, S1, Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨hi, hge, hnm⟩
      by_cases hic : i = cur
      · exact Or.inl hic
      · exact Or.inr ⟨hi, by omega, hnm⟩
    · rintro (rfl | ⟨hi, hge, hnm⟩)
      · exact ⟨hcur_lt, le_rfl, hocc⟩
      · exact ⟨hi, by omega, hnm⟩
  rw [hins, Finset.card_insert_of_notMem hnot]; omega

/-- Updating one edge `e` (whether uncoloring or coloring) increases `phiCur` by at most `2`
(at most `1` at each endpoint of `e`, because `missL0 w` has no duplicates). -/
theorem phiCur_update_le {n m : ℕ} {G : EdgeGraph (Fin n) (Fin m)} {Δ : ℕ}
    {χ_view : Fin m → Option ℕ} {missL0 : ℕ → List ℕ} {cursor : List ℕ}
    (hnd : ∀ w : Fin n, 0 < G.deg w → (missL0 w.1).Nodup)
    (e : Fin m) (val : Option ℕ) :
    phiCur G Δ (Function.update χ_view e val) missL0 cursor ≤
      phiCur G Δ χ_view missL0 cursor + 2 := by
  classical
  -- Show for any `w` with `w ∉ G.ends e`, `badTailCount` is unchanged; for `w ∈ G.ends e`, `+ 1`!
  have hpoint : ∀ w : Fin n,
      badTailCount G Δ (Function.update χ_view e val) missL0 (cursor.getD w.1 0) w ≤
        badTailCount G Δ χ_view missL0 (cursor.getD w.1 0) w + (if w ∈ G.ends e then 1 else 0) := by
    intro w
    by_cases hw : w ∈ G.ends e
    · simp only [hw, ↓reduceIte]
      unfold badTailCount
      split_ifs with hdeg
      · cases val with
        | none =>
          -- Uncoloring only enlarges `G.miss`, so `badTailCount` cannot increase!
          have hsub : ((Finset.range (missL0 w.1).length).filter fun i =>
              cursor.getD w.1 0 ≤ i ∧ (missL0 w.1).getD i 0 + 1 ∉ G.miss Δ (Function.update χ_view e none) w) ⊆
              ((Finset.range (missL0 w.1).length).filter fun i =>
              cursor.getD w.1 0 ≤ i ∧ (missL0 w.1).getD i 0 + 1 ∉ G.miss Δ χ_view w) := by
            intro i hi
            simp only [Finset.mem_filter] at hi ⊢
            refine ⟨hi.1, hi.2.1, fun hm => hi.2.2 ?_⟩
            rw [mem_miss] at hm ⊢
            refine ⟨hm.1, fun f hf hfw hfc => ?_⟩
            by_cases hfe : f = e
            · subst hfe; rw [Function.update_self] at hfc; simp at hfc
            · rw [Function.update_of_ne hfe] at hfc; exact hm.2 f hf hfw hfc
          exact le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
        | some c =>
          -- Coloring `e` with `some c` removes at most `c` from `G.miss`, and by `Nodup` at most
          -- one index `i₀` has `(missL0 w.1)[i₀] + 1 = c`!
          set S_new := (Finset.range (missL0 w.1).length).filter fun i =>
            cursor.getD w.1 0 ≤ i ∧ (missL0 w.1).getD i 0 + 1 ∉ G.miss Δ (Function.update χ_view e (some c)) w
          set S_old := (Finset.range (missL0 w.1).length).filter fun i =>
            cursor.getD w.1 0 ≤ i ∧ (missL0 w.1).getD i 0 + 1 ∉ G.miss Δ χ_view w
          by_cases hex : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < (missL0 w.1).length, (missL0 w.1)[i₀]'hi₀ + 1 = c
          · obtain ⟨i₀, hi₀, heq₀⟩ := hex
            have hsub : S_new ⊆ insert i₀ S_old := by
              intro i hi
              simp only [S_new, S_old, Finset.mem_filter, Finset.mem_insert, Finset.mem_range] at hi ⊢
              by_cases hii : i = i₀
              · exact Or.inl hii
              · right
                refine ⟨hi.1, hi.2.1, fun hm => hi.2.2 ?_⟩
                rw [mem_miss] at hm ⊢
                refine ⟨hm.1, fun f hf hfw hfc => ?_⟩
                by_cases hfe : f = e
                · subst hfe
                  rw [Function.update_self] at hfc
                  have hval : (missL0 w.1)[i]'hi.1 = (missL0 w.1)[i₀]'hi₀ := by
                    have h1 : (missL0 w.1).getD i 0 + 1 = c := Option.some.inj hfc.symm
                    rw [List.getD_eq_getElem _ _ hi.1] at h1
                    omega
                  exact hii ((List.Nodup.getElem_inj_iff (hnd w hdeg)).mp hval)
                · rw [Function.update_of_ne hfe] at hfc; exact hm.2 f hf hfw hfc
            calc S_new.card ≤ (insert i₀ S_old).card := Finset.card_le_card hsub
              _ ≤ S_old.card + 1 := Finset.card_insert_le _ _
          · have hsub : S_new ⊆ S_old := by
              intro i hi
              simp only [S_new, S_old, Finset.mem_filter, Finset.mem_range] at hi ⊢
              refine ⟨hi.1, hi.2.1, fun hm => hi.2.2 ?_⟩
              rw [mem_miss] at hm ⊢
              refine ⟨hm.1, fun f hf hfw hfc => ?_⟩
              by_cases hfe : f = e
              · subst hfe
                rw [Function.update_self] at hfc
                have h1 : (missL0 w.1)[i]'hi.1 + 1 = c := by
                  have := Option.some.inj hfc.symm
                  rwa [List.getD_eq_getElem _ _ hi.1] at this
                exact hex ⟨i, hi.1, h1⟩
              · rw [Function.update_of_ne hfe] at hfc; exact hm.2 f hf hfw hfc
            exact le_trans (Finset.card_le_card hsub) (Nat.le_succ _)
      · omega
    · simp only [hw, ↓reduceIte, add_zero]
      unfold badTailCount
      split_ifs
      · rw [miss_update_of_not_mem hw val]
      · rfl
  have hsum_ends : (∑ w : Fin n, if w ∈ G.ends e then 1 else 0) ≤ 2 := by
    refine Sym2.ind (fun a b => ?_) (G.ends e)
    rw [← Finset.card_filter]
    have hsub : (Finset.univ.filter fun w : Fin n => w ∈ s(a, b)) ⊆ ({a, b} : Finset (Fin n)) := by
      intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mem_iff] at hw
      simp [hw]
    exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  unfold phiCur
  calc ∑ w : Fin n, badTailCount G Δ (Function.update χ_view e val) missL0 (cursor.getD w.1 0) w
      ≤ ∑ w : Fin n, (badTailCount G Δ χ_view missL0 (cursor.getD w.1 0) w +
          if w ∈ G.ends e then 1 else 0) := Finset.sum_le_sum fun w _ => hpoint w
    _ = (∑ w : Fin n, badTailCount G Δ χ_view missL0 (cursor.getD w.1 0) w) +
          ∑ w : Fin n, (if w ∈ G.ends e then 1 else 0) := Finset.sum_add_distrib
    _ ≤ phiCur G Δ χ_view missL0 cursor + 2 := Nat.add_le_add_left hsum_ends _

/-! ### View layout, header, invariant, and separation-logic assertion -/

/-- Memory layout parameters of a single `BipView` overlay supporting up to `cap` edge color
updates. -/
structure BipViewCfg where
  n : ℕ
  m : ℕ
  Δ : ℕ
  cap : ℕ
  ovPhiBase : ℕ
  modEdgesBase : ℕ
  ovIncBase : ℕ
  modIncBase : ℕ
  cursorBase : ℕ
  modCurBase : ℕ
  freedHeadBase : ℕ
  freedColBase : ℕ
  freedNextBase : ℕ
  freedVertBase : ℕ

/-- Exact scratch-memory size (in words) owned by one `BipView`:
header (`18`) + `ovPhi` (`m`) + `modEdges` (`cap`) + `ovInc` (`n * Δ`) + `modInc` (`4 * cap`) +
`cursor` (`n`) + `modCur` (`2 * cap`) + `freedHead` (`n`) + `freedCol` (`2 * cap`) +
`freedNext` (`2 * cap`) + `freedVert` (`2 * cap`). -/
def bipViewSpace (n m Δ cap : ℕ) : ℕ :=
  n * Δ + 2 * n + m + 13 * cap + 18

/-- Sequential layout of one `BipView` starting at base address `vh`. -/
def BipViewCfg.sequential (vh n m Δ cap : ℕ) : BipViewCfg where
  n := n
  m := m
  Δ := Δ
  cap := cap
  ovPhiBase := vh + 18
  modEdgesBase := vh + 18 + m
  ovIncBase := vh + 18 + m + cap
  modIncBase := vh + 18 + m + cap + n * Δ
  cursorBase := vh + 18 + m + cap + n * Δ + 4 * cap
  modCurBase := vh + 18 + m + cap + n * Δ + 4 * cap + n
  freedHeadBase := vh + 18 + m + cap + n * Δ + 4 * cap + n + 2 * cap
  freedColBase := vh + 18 + m + cap + n * Δ + 4 * cap + n + 2 * cap + n
  freedNextBase := vh + 18 + m + cap + n * Δ + 4 * cap + n + 2 * cap + n + 2 * cap
  freedVertBase := vh + 18 + m + cap + n * Δ + 4 * cap + n + 2 * cap + n + 4 * cap

theorem free_split_bipView (vh n m Δ cap : ℕ) :
    let vcfg := BipViewCfg.sequential vh n m Δ cap
    Assn.free vh (bipViewSpace n m Δ cap) =
      Assn.free vh 18 * Assn.free vcfg.ovPhiBase m * Assn.free vcfg.modEdgesBase cap *
      Assn.free vcfg.ovIncBase (n * Δ) * Assn.free vcfg.modIncBase (4 * cap) *
      Assn.free vcfg.cursorBase n * Assn.free vcfg.modCurBase (2 * cap) *
      Assn.free vcfg.freedHeadBase n * Assn.free vcfg.freedColBase (2 * cap) *
      Assn.free vcfg.freedNextBase (2 * cap) * Assn.free vcfg.freedVertBase (2 * cap) := by
  dsimp only [BipViewCfg.sequential, bipViewSpace]
  have heq : n * Δ + 2 * n + m + 13 * cap + 18 =
      ((((((((((18 + m) + cap) + n * Δ) + 4 * cap) + n) + 2 * cap) + n) + 2 * cap) + 2 * cap) + 2 * cap) := by
    omega
  rw [heq]
  simp only [Assn.free_add', Nat.add_assoc, mul_assoc]
  ring_nf

/-- Concrete memory arrays of a `BipView`. -/
structure BipViewArrays where
  numModEdges : ℕ
  numModInc : ℕ
  numModCur : ℕ
  freedUsed : ℕ
  ovPhi : List ℕ
  modEdges : List ℕ
  ovInc : List ℕ
  modInc : List ℕ
  cursor : List ℕ
  modCur : List ℕ
  freedHead : List ℕ
  freedCol : List ℕ
  freedNext : List ℕ
  freedVert : List ℕ

/-- 18-word header for `BipView` at address `vh`. -/
def bipViewHeader (vh : ℕ) (vcfg : BipViewCfg) (A : BipViewArrays) : Assn :=
  (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
  (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
  (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
  (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
  (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
  (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
  (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
  (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase)

theorem free_split_bipViewHeader (vh : ℕ) :
    Assn.free vh 18 =
      (vh ↦ 0) * (vh + 1 ↦ 0) * (vh + 2 ↦ 0) * (vh + 3 ↦ 0) * (vh + 4 ↦ 0) * (vh + 5 ↦ 0) *
      (vh + 6 ↦ 0) * (vh + 7 ↦ 0) * (vh + 8 ↦ 0) * (vh + 9 ↦ 0) * (vh + 10 ↦ 0) * (vh + 11 ↦ 0) *
      (vh + 12 ↦ 0) * (vh + 13 ↦ 0) * (vh + 14 ↦ 0) * (vh + 15 ↦ 0) * (vh + 16 ↦ 0) * (vh + 17 ↦ 0) := by
  rw [Assn.free]
  simp only [show (18 : ℕ) = 1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1+1 by rfl, List.replicate_succ,
    List.replicate_zero, Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

/-- Full invariant for a `BipView` representing `χ_view` on top of frozen base coloring `χ_base`
and frozen missing-color lists `missL0`, after `numSets ≤ vcfg.cap` update operations. -/
structure BipViewInv (vcfg : BipViewCfg) (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ)
    (numSets : ℕ) (A : BipViewArrays) : Prop where
  delta_pos : 1 ≤ vcfg.Δ
  ovPhiBase_ge : 2 ≤ vcfg.ovPhiBase
  ovIncBase_ge : 2 ≤ vcfg.ovIncBase
  numSets_le : numSets ≤ vcfg.cap
  isPartial_view : G.IsPartialColoring vcfg.Δ χ_view
  -- `ovPhi` and `modEdges`
  ovPhi_len : A.ovPhi.length = vcfg.m
  modEdges_len : A.modEdges.length = vcfg.cap
  numModEdges_le : A.numModEdges ≤ numSets
  ovPhi_eq : ∀ e : Fin vcfg.m,
    (A.ovPhi.getD e.1 0 = 0 → χ_view e = χ_base e) ∧
    (0 < A.ovPhi.getD e.1 0 → A.ovPhi.getD e.1 0 - 1 = optColorWord (χ_view e))
  modEdges_nodup : (A.modEdges.take A.numModEdges).Nodup
  modEdges_active : ∀ i < A.numModEdges,
    A.modEdges.getD i 0 < vcfg.m ∧ 0 < A.ovPhi.getD (A.modEdges.getD i 0) 0
  modEdges_complete : ∀ e < vcfg.m, 0 < A.ovPhi.getD e 0 → e ∈ A.modEdges.take A.numModEdges
  modEdges_tail_zero : ∀ i, A.numModEdges ≤ i → i < vcfg.cap → A.modEdges.getD i 0 = 0
  -- `ovInc` and `modInc`
  ovInc_len : A.ovInc.length = vcfg.n * vcfg.Δ
  modInc_len : A.modInc.length = 4 * vcfg.cap
  numModInc_le : A.numModInc ≤ 4 * numSets
  ovInc_spec : ∀ (u : Fin vcfg.n) (c : ℕ), c ∈ Finset.Icc 1 vcfg.Δ →
    (A.ovInc.getD (u.1 * vcfg.Δ + (c - 1)) 0 = 0 →
      ∀ val, EdgeOfColorSpec G χ_base u c val → EdgeOfColorSpec G χ_view u c val) ∧
    (0 < A.ovInc.getD (u.1 * vcfg.Δ + (c - 1)) 0 →
      EdgeOfColorSpec G χ_view u c (A.ovInc.getD (u.1 * vcfg.Δ + (c - 1)) 0 - 1))
  modInc_nodup : (A.modInc.take A.numModInc).Nodup
  modInc_active : ∀ i < A.numModInc,
    A.modInc.getD i 0 < vcfg.n * vcfg.Δ ∧ 0 < A.ovInc.getD (A.modInc.getD i 0) 0
  modInc_complete : ∀ slot < vcfg.n * vcfg.Δ, 0 < A.ovInc.getD slot 0 → slot ∈ A.modInc.take A.numModInc
  modInc_tail_zero : ∀ i, A.numModInc ≤ i → i < 4 * vcfg.cap → A.modInc.getD i 0 = 0
  -- `cursor` and `modCur`
  cursor_len : A.cursor.length = vcfg.n
  modCur_len : A.modCur.length = 2 * vcfg.cap
  numModCur_pot_le : A.numModCur + phiCur G vcfg.Δ χ_view missL0 A.cursor ≤ 2 * numSets
  cursor_le : ∀ u : Fin vcfg.n, A.cursor.getD u.1 0 ≤ if 0 < G.deg u then (missL0 u.1).length else 0
  modCur_nodup : (A.modCur.take A.numModCur).Nodup
  modCur_active : ∀ i < A.numModCur,
    A.modCur.getD i 0 < vcfg.n ∧ 0 < A.cursor.getD (A.modCur.getD i 0) 0
  modCur_complete : ∀ u < vcfg.n, 0 < A.cursor.getD u 0 → u ∈ A.modCur.take A.numModCur
  modCur_tail_zero : ∀ i, A.numModCur ≤ i → i < 2 * vcfg.cap → A.modCur.getD i 0 = 0
  -- `freed` pool
  freedHead_len : A.freedHead.length = vcfg.n
  freedCol_len : A.freedCol.length = 2 * vcfg.cap
  freedNext_len : A.freedNext.length = 2 * vcfg.cap
  freedVert_len : A.freedVert.length = 2 * vcfg.cap
  freedUsed_le : A.freedUsed ≤ 2 * numSets
  freedHead_le : ∀ u < vcfg.n, A.freedHead.getD u 0 ≤ A.freedUsed
  freedNode_spec : ∀ nd < A.freedUsed,
    A.freedNext.getD nd 0 ≤ nd ∧ A.freedCol.getD nd 0 ∈ Finset.Icc 1 vcfg.Δ ∧
    A.freedVert.getD nd 0 < vcfg.n
  freedHead_in_vert : ∀ u < vcfg.n, 0 < A.freedHead.getD u 0 →
    ∃ nd < A.freedUsed, A.freedVert.getD nd 0 = u
  freed_tail_zero : ∀ nd, A.freedUsed ≤ nd → nd < 2 * vcfg.cap →
    A.freedCol.getD nd 0 = 0 ∧ A.freedNext.getD nd 0 = 0 ∧ A.freedVert.getD nd 0 = 0
  -- Completeness invariants for `bipViewMissingColor`
  freed_complete : ∀ (u : Fin vcfg.n) (c : ℕ),
    c ∈ G.miss vcfg.Δ χ_view u → c ∈ Finset.Icc 1 (G.deg u) → c ∉ G.miss vcfg.Δ χ_base u →
    c ∈ freedChain A.freedCol A.freedNext (A.freedHead.getD u.1 0)
  cursor_complete : ∀ (u : Fin vcfg.n), 0 < G.deg u → ∀ i < A.cursor.getD u.1 0,
    (missL0 u.1).getD i 0 + 1 ∈ G.miss vcfg.Δ χ_view u →
    (missL0 u.1).getD i 0 + 1 ∈ freedChain A.freedCol A.freedNext (A.freedHead.getD u.1 0)

/-- The initial all-zero `BipViewArrays`. -/
def BipViewArrays.empty (vcfg : BipViewCfg) : BipViewArrays where
  numModEdges := 0
  numModInc := 0
  numModCur := 0
  freedUsed := 0
  ovPhi := List.replicate vcfg.m 0
  modEdges := List.replicate vcfg.cap 0
  ovInc := List.replicate (vcfg.n * vcfg.Δ) 0
  modInc := List.replicate (4 * vcfg.cap) 0
  cursor := List.replicate vcfg.n 0
  modCur := List.replicate (2 * vcfg.cap) 0
  freedHead := List.replicate vcfg.n 0
  freedCol := List.replicate (2 * vcfg.cap) 0
  freedNext := List.replicate (2 * vcfg.cap) 0
  freedVert := List.replicate (2 * vcfg.cap) 0

theorem bipViewInv_init {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ}
    (hΔ : 1 ≤ vcfg.Δ) (hphi2 : 2 ≤ vcfg.ovPhiBase) (hinc2 : 2 ≤ vcfg.ovIncBase)
    (hpart : G.IsPartialColoring vcfg.Δ χ_base)
    (hL : ∀ u : Fin vcfg.n, 0 < G.deg u →
      (missL0 u.1).Nodup ∧
      (missL0 u.1).toFinset = shiftDown (G.miss vcfg.Δ χ_base u ∩ Finset.Icc 1 (G.deg u))) :
    BipViewInv vcfg G χ_base χ_base missL0 0 (BipViewArrays.empty vcfg) where
  delta_pos := hΔ
  ovPhiBase_ge := hphi2
  ovIncBase_ge := hinc2
  numSets_le := Nat.zero_le _
  isPartial_view := hpart
  ovPhi_len := List.length_replicate
  modEdges_len := List.length_replicate
  numModEdges_le := le_rfl
  ovPhi_eq e := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, e.2]
  modEdges_nodup := by simp [BipViewArrays.empty]
  modEdges_active _ hi := by dsimp [BipViewArrays.empty] at hi; omega
  modEdges_complete e he hpos := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, he] at hpos
  modEdges_tail_zero i _ hi := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hi]
  ovInc_len := List.length_replicate
  modInc_len := List.length_replicate
  numModInc_le := le_rfl
  ovInc_spec u c hc := by
    have hslot : u.1 * vcfg.Δ + (c - 1) < vcfg.n * vcfg.Δ := by
      have h1 : (u.1 + 1) * vcfg.Δ ≤ vcfg.n * vcfg.Δ := Nat.mul_le_mul_right vcfg.Δ u.2
      have := (Finset.mem_Icc.mp hc).1; have := (Finset.mem_Icc.mp hc).2
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hslot]
  modInc_nodup := by simp [BipViewArrays.empty]
  modInc_active _ hi := by dsimp [BipViewArrays.empty] at hi; omega
  modInc_complete s hs hpos := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hs] at hpos
  modInc_tail_zero i _ hi := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hi]
  cursor_len := List.length_replicate
  modCur_len := List.length_replicate
  numModCur_pot_le := by simp [BipViewArrays.empty, phiCur_init hL]
  cursor_le u := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, u.2]
  modCur_nodup := by simp [BipViewArrays.empty]
  modCur_active _ hi := by dsimp [BipViewArrays.empty] at hi; omega
  modCur_complete u hu hpos := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hu] at hpos
  modCur_tail_zero i _ hi := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hi]
  freedHead_len := List.length_replicate
  freedCol_len := List.length_replicate
  freedNext_len := List.length_replicate
  freedVert_len := List.length_replicate
  freedUsed_le := le_rfl
  freedHead_le u hu := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hu]
  freedNode_spec _ h := by dsimp [BipViewArrays.empty] at h; omega
  freedHead_in_vert u hu hpos := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hu] at hpos
  freed_tail_zero nd _ hnd := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, hnd]
  freed_complete _ _ h1 _ h2 := absurd h1 h2
  cursor_complete u _ i hi := by simp [BipViewArrays.empty, List.getD_eq_getElem?_getD, u.2] at hi

/-- Potential stored inside a `BipView` assertion (nonnegative integer credits). -/
noncomputable def bipViewPot (vcfg : BipViewCfg) (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (A : BipViewArrays) : ℕ :=
  bipViewFreeCred * phiFree vcfg.n A.freedHead A.freedCol A.freedNext +
  bipViewCurCred * phiCur G vcfg.Δ χ_view missL0 A.cursor

/-- Separation-logic assertion for a single `BipView` at header `vh` representing `χ_view` on top
of frozen base `(χ_base, missL0)` after `numSets` updates, carrying amortized potential credits
`$ (bipViewPot ...)`. -/
noncomputable def bipView (vh : ℕ) (vcfg : BipViewCfg) (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) : Assn :=
  ⨆ (A : BipViewArrays),
    ⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A⌝ *
    $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
    bipViewHeader vh vcfg A *
    Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
    Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
    Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
    Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
    Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert

theorem bipView_eq (vh : ℕ) (vcfg : BipViewCfg) (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    bipView vh vcfg G χ_base χ_view missL0 numSets =
      ⨆ (A : BipViewArrays),
        ⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A⌝ *
        $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
        (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
        (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
        (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
        (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
        (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
        (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
        (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
        (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
        Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
        Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
        Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
        Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
        Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert := by
  simp only [bipView, bipViewHeader, mul_assoc]

theorem bipView_intro {vh : ℕ} {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ}
    {A : BipViewArrays} (hI : BipViewInv vcfg G χ_base χ_view missL0 numSets A) :
    $ (bipViewPot vcfg G χ_view missL0 A : ℤ) *
      (vh ↦ vcfg.n) * (vh + 1 ↦ vcfg.m) * (vh + 2 ↦ vcfg.Δ) * (vh + 3 ↦ vcfg.cap) *
      (vh + 4 ↦ A.numModEdges) * (vh + 5 ↦ A.numModInc) *
      (vh + 6 ↦ A.numModCur) * (vh + 7 ↦ A.freedUsed) *
      (vh + 8 ↦ vcfg.ovPhiBase) * (vh + 9 ↦ vcfg.modEdgesBase) *
      (vh + 10 ↦ vcfg.ovIncBase) * (vh + 11 ↦ vcfg.modIncBase) *
      (vh + 12 ↦ vcfg.cursorBase) * (vh + 13 ↦ vcfg.modCurBase) *
      (vh + 14 ↦ vcfg.freedHeadBase) * (vh + 15 ↦ vcfg.freedColBase) *
      (vh + 16 ↦ vcfg.freedNextBase) * (vh + 17 ↦ vcfg.freedVertBase) *
      Assn.list vcfg.ovPhiBase A.ovPhi * Assn.list vcfg.modEdgesBase A.modEdges *
      Assn.list vcfg.ovIncBase A.ovInc * Assn.list vcfg.modIncBase A.modInc *
      Assn.list vcfg.cursorBase A.cursor * Assn.list vcfg.modCurBase A.modCur *
      Assn.list vcfg.freedHeadBase A.freedHead * Assn.list vcfg.freedColBase A.freedCol *
      Assn.list vcfg.freedNextBase A.freedNext * Assn.list vcfg.freedVertBase A.freedVert ≤
    bipView vh vcfg G χ_base χ_view missL0 numSets * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  rw [bipView_eq]
  refine le_trans ?_ (Assn.le_iSup_of A le_rfl)
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_bipViewHeader (vh : ℕ) (vcfg : BipViewCfg) (A : BipViewArrays) :
    Assn.NoDebt (bipViewHeader vh vcfg A) := by
  unfold bipViewHeader
  exact (((((((((((((((((Assn.noDebt_pointsTo _ _).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
    (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)

theorem noDebt_bipView (vh : ℕ) (vcfg : BipViewCfg) (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    Assn.NoDebt (bipView vh vcfg G χ_base χ_view missL0 numSets) := by
  unfold bipView
  refine Assn.noDebt_iSup fun A => ?_
  have h0 : Assn.NoDebt (⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A⌝ *
      $ (bipViewPot vcfg G χ_view missL0 A : ℤ) * bipViewHeader vh vcfg A) :=
    ((Assn.noDebt_pure _).mul (Assn.noDebt_credits (Int.natCast_nonneg _))).mul
      (noDebt_bipViewHeader _ _ _)
  exact ((((((((((h0.mul (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
    (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _))

instance Affine.bipView {vh : ℕ} {vcfg : BipViewCfg} {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ} :
    Affine (bipView vh vcfg G χ_base χ_view missL0 numSets) :=
  ⟨noDebt_bipView vh vcfg G χ_base χ_view missL0 numSets⟩

theorem WordFact.bipViewHeader {w : ℕ} (vh : ℕ) (vcfg : BipViewCfg) (A : BipViewArrays) :
    WordFact w (Vizing.Sec3.bipViewHeader vh vcfg A)
      (vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) := by
  unfold Vizing.Sec3.bipViewHeader
  refine (((((((((((((((((WordFact.pointsTo vh vcfg.n).mul (WordFact.pointsTo (vh + 1) vcfg.m)).mul
    (WordFact.pointsTo (vh + 2) vcfg.Δ)).mul (WordFact.pointsTo (vh + 3) vcfg.cap)).mul
    (WordFact.pointsTo (vh + 4) A.numModEdges)).mul (WordFact.pointsTo (vh + 5) A.numModInc)).mul
    (WordFact.pointsTo (vh + 6) A.numModCur)).mul (WordFact.pointsTo (vh + 7) A.freedUsed)).mul
    (WordFact.pointsTo (vh + 8) vcfg.ovPhiBase)).mul (WordFact.pointsTo (vh + 9) vcfg.modEdgesBase)).mul
    (WordFact.pointsTo (vh + 10) vcfg.ovIncBase)).mul (WordFact.pointsTo (vh + 11) vcfg.modIncBase)).mul
    (WordFact.pointsTo (vh + 12) vcfg.cursorBase)).mul (WordFact.pointsTo (vh + 13) vcfg.modCurBase)).mul
    (WordFact.pointsTo (vh + 14) vcfg.freedHeadBase)).mul (WordFact.pointsTo (vh + 15) vcfg.freedColBase)).mul
    (WordFact.pointsTo (vh + 16) vcfg.freedNextBase)).mul (WordFact.pointsTo (vh + 17) vcfg.freedVertBase) |>.mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, hn⟩, -, hm⟩, -, hΔ⟩, -, hcap⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, hvh17, -⟩
  exact ⟨by wr_omega, by wr_omega, hn, hm, hΔ, hcap⟩

theorem WordFact.bipView {w : ℕ} (vh : ℕ) (vcfg : BipViewCfg)
    (G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m))
    (χ_base χ_view : Fin vcfg.m → Option ℕ) (missL0 : ℕ → List ℕ) (numSets : ℕ) :
    WordFact w (Vizing.Sec3.bipView vh vcfg G χ_base χ_view missL0 numSets)
      (1 ≤ vcfg.Δ ∧ numSets ≤ vcfg.cap ∧ G.IsPartialColoring vcfg.Δ χ_view ∧
        vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) := by
  unfold Vizing.Sec3.bipView
  refine WordFact.iSup fun A => ?_
  have h0 : WordFact w
      (⌜BipViewInv vcfg G χ_base χ_view missL0 numSets A⌝ *
        $ (bipViewPot vcfg G χ_view missL0 A : ℤ) * Vizing.Sec3.bipViewHeader vh vcfg A)
      (1 ≤ vcfg.Δ ∧ numSets ≤ vcfg.cap ∧ G.IsPartialColoring vcfg.Δ χ_view ∧
        vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) := by
    refine ((WordFact.mul_right (WordFact.pure _) _).mul (WordFact.bipViewHeader vh vcfg A)).mono ?_
    rintro ⟨hI, hvh18, h17, hn, hm, hΔ, hcap⟩
    exact ⟨hI.delta_pos, hI.numSets_le, hI.isPartial_view, hvh18, h17, hn, hm, hΔ, hcap⟩
  exact ((((((((((h0.mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)

instance AtomWords.bipView {w vh : ℕ} {vcfg : BipViewCfg}
    {G : EdgeGraph (Fin vcfg.n) (Fin vcfg.m)}
    {χ_base χ_view : Fin vcfg.m → Option ℕ} {missL0 : ℕ → List ℕ} {numSets : ℕ} :
    AtomWords w (bipView vh vcfg G χ_base χ_view missL0 numSets)
      (1 ≤ vcfg.Δ ∧ numSets ≤ vcfg.cap ∧ G.IsPartialColoring vcfg.Δ χ_view ∧
        vh + 18 ≤ 2 ^ w ∧ 17 < 2 ^ w ∧ vcfg.n < 2 ^ w ∧ vcfg.m < 2 ^ w ∧
        vcfg.Δ < 2 ^ w ∧ vcfg.cap < 2 ^ w) :=
  ⟨WordFact.bipView vh vcfg G χ_base χ_view missL0 numSets⟩

end Sec3

end Vizing
