module

public import Vizing.DS.IdxSetDef
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Interval

/-!
# Blocks per vertex: definitions and invariants

For a graph on vertices `V = {0, …, n - 1}`, the algorithms of Section 9 maintain per-vertex sets
`miss_χ(u) ∩ [deg(u) + 1]` and `C̄_U(u)`, subsets of `{1, …, deg(u) + 1}`. To keep both total space
and initialization/cleanup time proportional to the number of edges `m'` of a subproblem (never
scanning all of `V`, which is required by Lemma 10.4), each vertex `u` that is touched gets a block
of `2 * cap(u) + 2` cells allocated on demand from a zeroed pool, holding an indexed set
(`Vizing/DS/IdxSetDef.lean`) over `{0, …, cap(u) - 1}` shifted by `+1` to represent
`{1, …, cap(u)}`.

Memory layout (`VSetCfg` with header at `h`):
* Header at `h .. h + 4`: `[numTouched, used, addrBase, touchedBase, poolBase]` (`0 < poolBase`).
* Vertex table `addr` of length `n` at `addrBase`: `addr[u] = 0` if `u` has not been touched, or
  the nonzero address of `u`'s block in the pool.
* Touched-vertex stack `touched` of length `maxT` at `touchedBase`: active entries `0 .. numTouched - 1`
  in allocation order, followed by zeros.
* Pool of length `poolCap` at `poolBase`: contiguous `IdxSet` blocks for the touched vertices in
  allocation order, followed by `Assn.free (poolBase + used) (poolCap - used)`.

Because `addrBase`, `touchedBase`, and `poolBase` are separate owned regions, a caller in a
recursion over subgraphs on the same vertex set `V` (Lemma 10.4) can reuse a single zeroed `addr`
array of size `n` across subproblems while allocating `O(m')`-sized `touched` and `pool` regions.
Clearing takes `O(|T| + ∑_{u ∈ T} |S u| + 1)` time and returns all four regions completely zeroed.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Shifting between 1-indexed `{1, …, cap}` and 0-indexed `{0, …, cap - 1}` -/

/-- Shift a set of positive colors `{1, …, cap}` down by 1 to `{0, …, cap - 1}`. -/
def shiftDown (s : Finset ℕ) : Finset ℕ := s.image (· - 1)

@[simp] theorem shiftDown_empty : shiftDown ∅ = ∅ := by simp [shiftDown]

theorem mem_shiftDown_iff {s : Finset ℕ} (hpos : ∀ c ∈ s, 1 ≤ c) {x : ℕ} :
    x ∈ shiftDown s ↔ x + 1 ∈ s := by
  simp only [shiftDown, Finset.mem_image]
  constructor
  · rintro ⟨c, hc, rfl⟩
    have := hpos c hc
    rwa [show c - 1 + 1 = c by wr_omega]
  · intro hx
    exact ⟨x + 1, hx, Nat.add_sub_cancel x 1⟩

theorem mem_shiftDown_sub_iff {s : Finset ℕ} (hpos : ∀ y ∈ s, 1 ≤ y) {c : ℕ} (hc : 1 ≤ c) :
    c - 1 ∈ shiftDown s ↔ c ∈ s := by
  rw [mem_shiftDown_iff hpos, show c - 1 + 1 = c by wr_omega]

theorem card_shiftDown {s : Finset ℕ} (hpos : ∀ c ∈ s, 1 ≤ c) :
    (shiftDown s).card = s.card := by
  refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
  have := hpos a ha; have := hpos b hb
  wr_omega

theorem shiftDown_insert {s : Finset ℕ} {c : ℕ} :
    shiftDown (insert c s) = insert (c - 1) (shiftDown s) := by
  simp [shiftDown]

theorem shiftDown_erase {s : Finset ℕ} (hpos : ∀ y ∈ s, 1 ≤ y) {c : ℕ} (hc : 1 ≤ c) :
    shiftDown (s.erase c) = (shiftDown s).erase (c - 1) := by
  ext x
  have hpos' : ∀ y ∈ s.erase c, 1 ≤ y := fun y hy => hpos y (Finset.mem_of_mem_erase hy)
  rw [mem_shiftDown_iff hpos', Finset.mem_erase, Finset.mem_erase, mem_shiftDown_iff hpos]
  constructor
  · rintro ⟨hne, hm⟩; exact ⟨by wr_omega, hm⟩
  · rintro ⟨hne, hm⟩; exact ⟨by wr_omega, hm⟩

theorem shiftDown_Icc (N : ℕ) : shiftDown (Finset.Icc 1 N) = Finset.range N := by
  ext x
  rw [mem_shiftDown_iff (fun c hc => (Finset.mem_Icc.mp hc).1), Finset.mem_Icc, Finset.mem_range]
  wr_omega

/-! ### Contiguous blocks in the pool -/

/-- Total number of pool cells occupied by the blocks of vertices in `ts`. -/
def blockSpan (cap : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | u :: us => (2 * cap u + 2) + blockSpan cap us

@[simp] theorem blockSpan_nil (cap : ℕ → ℕ) : blockSpan cap [] = 0 := rfl

@[simp] theorem blockSpan_cons (cap : ℕ → ℕ) (u : ℕ) (us : List ℕ) :
    blockSpan cap (u :: us) = (2 * cap u + 2) + blockSpan cap us := rfl

theorem blockSpan_append (cap : ℕ → ℕ) (ts₁ ts₂ : List ℕ) :
    blockSpan cap (ts₁ ++ ts₂) = blockSpan cap ts₁ + blockSpan cap ts₂ := by
  induction ts₁ with
  | nil => simp
  | cons u us ih => simp [ih]; wr_omega

theorem blockSpan_congr {cap₁ cap₂ : ℕ → ℕ} {ts : List ℕ} (h : ∀ u ∈ ts, cap₁ u = cap₂ u) :
    blockSpan cap₁ ts = blockSpan cap₂ ts := by
  induction ts with
  | nil => rfl
  | cons u us ih =>
    simp only [blockSpan_cons, h u (List.mem_cons_self ..),
      ih fun v hv => h v (List.mem_cons_of_mem u hv)]

theorem blockSpan_eq_sum {cap : ℕ → ℕ} {ts : List ℕ} (hnd : ts.Nodup) :
    blockSpan cap ts = ∑ u ∈ ts.toFinset, (2 * cap u + 2) := by
  induction ts with
  | nil => simp
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    rw [blockSpan_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hnd.1), ih hnd.2]

/-- Ownership of the contiguous `IdxSet` blocks for the vertices in `ts`, starting at `pool`. -/
def vsetsBlocks (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) : List ℕ → Assn
  | [] => 1
  | u :: us =>
      idxSet pool (cap u) (shiftDown (S u)) *
      vsetsBlocks (pool + (2 * cap u + 2)) cap S us

@[simp] theorem vsetsBlocks_nil (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) :
    vsetsBlocks pool cap S [] = 1 := rfl

theorem vsetsBlocks_append (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) (ts₁ ts₂ : List ℕ) :
    vsetsBlocks pool cap S (ts₁ ++ ts₂) =
      vsetsBlocks pool cap S ts₁ * vsetsBlocks (pool + blockSpan cap ts₁) cap S ts₂ := by
  induction ts₁ generalizing pool with
  | nil => simp
  | cons u us ih =>
    simp only [List.cons_append, vsetsBlocks, blockSpan_cons, ih, mul_assoc]
    rw [Nat.add_assoc]

theorem vsetsBlocks_snoc (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) (ts : List ℕ) (u : ℕ) :
    vsetsBlocks pool cap S (ts ++ [u]) =
      vsetsBlocks pool cap S ts * idxSet (pool + blockSpan cap ts) (cap u) (shiftDown (S u)) := by
  rw [vsetsBlocks_append]; simp [vsetsBlocks]

theorem vsetsBlocks_split (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ)
    (ts₁ : List ℕ) (u : ℕ) (ts₂ : List ℕ) :
    vsetsBlocks pool cap S (ts₁ ++ u :: ts₂) =
      vsetsBlocks pool cap S ts₁ *
      idxSet (pool + blockSpan cap ts₁) (cap u) (shiftDown (S u)) *
      vsetsBlocks (pool + blockSpan cap ts₁ + (2 * cap u + 2)) cap S ts₂ := by
  rw [vsetsBlocks_append]; simp only [vsetsBlocks, mul_assoc]

theorem vsetsBlocks_congr {pool : ℕ} {cap₁ cap₂ : ℕ → ℕ} {S₁ S₂ : ℕ → Finset ℕ} {ts : List ℕ}
    (hc : ∀ u ∈ ts, cap₁ u = cap₂ u) (hS : ∀ u ∈ ts, S₁ u = S₂ u) :
    vsetsBlocks pool cap₁ S₁ ts = vsetsBlocks pool cap₂ S₂ ts := by
  induction ts generalizing pool with
  | nil => rfl
  | cons u us ih =>
    simp only [vsetsBlocks, hc u (List.mem_cons_self ..), hS u (List.mem_cons_self ..)]
    congr 1
    exact ih (fun v hv => hc v (List.mem_cons_of_mem u hv))
      (fun v hv => hS v (List.mem_cons_of_mem u hv))

theorem noDebt_vsetsBlocks (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) (ts : List ℕ) :
    Assn.NoDebt (vsetsBlocks pool cap S ts) := by
  induction ts generalizing pool with
  | nil => exact Assn.noDebt_one
  | cons u us ih => exact (noDebt_idxSet _ _ _).mul (ih _)

instance Affine.vsetsBlocks {pool : ℕ} {cap : ℕ → ℕ} {S : ℕ → Finset ℕ} {ts : List ℕ} :
    Affine (vsetsBlocks pool cap S ts) :=
  ⟨noDebt_vsetsBlocks pool cap S ts⟩

theorem WordFact.vsetsBlocks {w : ℕ} (pool : ℕ) (cap : ℕ → ℕ) (S : ℕ → Finset ℕ) (ts : List ℕ) :
    WordFact w (Vizing.vsetsBlocks pool cap S ts)
      (ts ≠ [] → pool + blockSpan cap ts ≤ 2 ^ w) := by
  induction ts generalizing pool with
  | nil => exact WordFact.of_true (fun h => absurd rfl h)
  | cons u us ih =>
    refine ((WordFact.idxSet pool (cap u) (shiftDown (S u))).mul
      (ih (pool + (2 * cap u + 2)))).mono ?_
    rintro ⟨⟨-, -, -, hend, -⟩, hus⟩ _
    cases us with
    | nil => simp only [blockSpan_cons, blockSpan_nil, add_zero]; wr_omega
    | cons v vs =>
      have := hus (List.cons_ne_nil v vs)
      simp only [blockSpan_cons] at this ⊢
      wr_omega

/-! ### Configuration, abstract state, and invariant -/

/-- Memory layout parameters of a `VertexSets` instance. -/
structure VSetCfg where
  n : ℕ
  maxT : ℕ
  poolCap : ℕ
  addrBase : ℕ
  touchedBase : ℕ
  poolBase : ℕ

/-- Abstract mathematical state of a `VertexSets` instance: touched vertices `T`, capacity `cap u`
of each touched vertex, and color subset `S u ⊆ {1, …, cap u}` for each vertex `u`. -/
structure VSetState where
  T : Finset ℕ
  cap : ℕ → ℕ
  S : ℕ → Finset ℕ

/-- The initial empty state with no touched vertices. -/
def VSetState.empty : VSetState := ⟨∅, fun _ => 0, fun _ => ∅⟩

/-- Total pool cells consumed by `st`. -/
def VSetState.poolUsed (st : VSetState) : ℕ :=
  ∑ u ∈ st.T, (2 * st.cap u + 2)

/-- Sum of set cardinalities over all touched vertices. -/
def VSetState.totalCard (st : VSetState) : ℕ :=
  ∑ u ∈ st.T, (st.S u).card

/-- Full invariant relating the memory arrays `addr`, `touched`, and allocation order `ts` to the
abstract state `st` under layout `cfg`. -/
structure VSetInv (cfg : VSetCfg) (st : VSetState) (ts addr touched : List ℕ) : Prop where
  poolBase_pos : 0 < cfg.poolBase
  nodup : ts.Nodup
  toFinset : ts.toFinset = st.T
  lt_n : ∀ u ∈ ts, u < cfg.n
  len_le : ts.length ≤ cfg.maxT
  span_le : blockSpan st.cap ts ≤ cfg.poolCap
  subset_Icc : ∀ u ∈ ts, ∀ c ∈ st.S u, 1 ≤ c ∧ c ≤ st.cap u
  untouched_empty : ∀ u, u ∉ st.T → st.S u = ∅
  addr_len : addr.length = cfg.n
  addr_zero : ∀ u < cfg.n, u ∉ ts → addr.getD u 0 = 0
  addr_active : ∀ i (hi : i < ts.length),
    addr.getD ts[i] 0 = cfg.poolBase + blockSpan st.cap (ts.take i)
  touched_len : touched.length = cfg.maxT
  touched_active : ∀ i (hi : i < ts.length), touched.getD i 0 = ts[i]
  touched_zero : ∀ i, ts.length ≤ i → i < cfg.maxT → touched.getD i 0 = 0

theorem VSetInv.length_eq_card {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) : ts.length = st.T.card := by
  rw [← hI.toFinset, List.toFinset_card_of_nodup hI.nodup]

theorem VSetInv.span_eq_poolUsed {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) : blockSpan st.cap ts = st.poolUsed := by
  rw [VSetState.poolUsed, ← hI.toFinset, blockSpan_eq_sum hI.nodup]

theorem VSetInv.addr_eq_zero_iff {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) {u : ℕ} (hu : u < cfg.n) :
    addr.getD u 0 = 0 ↔ u ∉ ts := by
  constructor
  · intro h0 hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have := hI.addr_active i hi
    have := hI.poolBase_pos
    wr_omega
  · exact hI.addr_zero u hu

theorem VSetInv.mem_ts_iff {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) {u : ℕ} : u ∈ ts ↔ u ∈ st.T := by
  rw [← hI.toFinset, List.mem_toFinset]

theorem VSetInv.split_of_mem {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) {u : ℕ} (hu : u ∈ st.T) :
    ∃ ts₁ ts₂, ts = ts₁ ++ u :: ts₂ ∧ u ∉ ts₁ ∧ u ∉ ts₂ ∧
      addr.getD u 0 = cfg.poolBase + blockSpan st.cap ts₁ := by
  have hm : u ∈ ts := hI.mem_ts_iff.mpr hu
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  refine ⟨ts.take i, ts.drop (i + 1), ?_, ?_, ?_, hI.addr_active i hi⟩
  · rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  · intro h1
    have hnd := hI.nodup
    rw [← List.take_append_drop i ts, List.drop_eq_getElem_cons hi, List.nodup_append] at hnd
    exact hnd.2.2 _ h1 _ (List.mem_cons_self ..) rfl
  · intro h2
    have hnd := hI.nodup
    rw [← List.take_append_drop i ts, List.drop_eq_getElem_cons hi, List.nodup_append,
      List.nodup_cons] at hnd
    exact hnd.2.1.1 h2

/-- Initial empty invariant over zeroed arrays. -/
theorem VSetInv.empty {cfg : VSetCfg} (hp : 0 < cfg.poolBase) :
    VSetInv cfg VSetState.empty [] (List.replicate cfg.n 0) (List.replicate cfg.maxT 0) where
  poolBase_pos := hp
  nodup := List.nodup_nil
  toFinset := rfl
  lt_n _ hx := nomatch hx
  len_le := Nat.zero_le _
  span_le := Nat.zero_le _
  subset_Icc _ hx := nomatch hx
  untouched_empty _ _ := rfl
  addr_len := List.length_replicate
  addr_zero u hu _ := by rw [List.getD_eq_getElem _ _ (by simp [hu]), List.getElem_replicate]
  addr_active _ hi := nomatch hi
  touched_len := List.length_replicate
  touched_active _ hi := nomatch hi
  touched_zero i _ hi := by rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_replicate]

/-- Touching a fresh vertex `u < cfg.n` with capacity `c` preserves `VSetInv`. -/
theorem VSetInv.touch {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) {u c : ℕ} (hu : u < cfg.n) (hnot : u ∉ st.T)
    (hlen : st.T.card < cfg.maxT) (hcap : st.poolUsed + (2 * c + 2) ≤ cfg.poolCap) :
    let st' : VSetState := ⟨insert u st.T, Function.update st.cap u c, st.S⟩
    VSetInv cfg st' (ts ++ [u])
      (addr.set u (cfg.poolBase + blockSpan st.cap ts))
      (touched.set ts.length u) := by
  intro st'
  have hnotts : u ∉ ts := fun hm => hnot (hI.mem_ts_iff.mp hm)
  have htslen : ts.length < cfg.maxT := by rw [hI.length_eq_card]; exact hlen
  have hspan : blockSpan st.cap ts = st.poolUsed := hI.span_eq_poolUsed
  have hcap_congr : ∀ v ∈ ts, Function.update st.cap u c v = st.cap v := fun v hv =>
    Function.update_of_ne (fun h : v = u => hnotts (h ▸ hv)) _ _
  have hspan' : blockSpan st'.cap (ts ++ [u]) = blockSpan st.cap ts + (2 * c + 2) := by
    rw [blockSpan_append, blockSpan_congr hcap_congr]
    simp [st']
  refine ⟨hI.poolBase_pos, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by simp [hI.addr_len], ?_, ?_,
    by simp [hI.touched_len], ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hI.nodup, List.nodup_singleton u,
      fun v hv z hz => by simp only [List.mem_singleton] at hz; subst hz; exact fun h => hnotts (h ▸ hv)⟩
  · rw [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, hI.toFinset]
    ext z; simp [st']
  · intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hI.lt_n v hv
    · rw [List.mem_singleton.mp hv]; exact hu
  · simp only [List.length_append, List.length_singleton]; wr_omega
  · rw [hspan', hspan]; exact hcap
  · intro v hv x hx
    rcases List.mem_append.mp hv with hv | hv
    · have hne : v ≠ u := fun h => hnotts (h ▸ hv)
      simpa [st', Function.update_of_ne hne] using hI.subset_Icc v hv x hx
    · rw [List.mem_singleton.mp hv] at hx
      rw [hI.untouched_empty u hnot] at hx
      exact nomatch hx
  · intro v hv
    have hv' : v ∉ st.T := fun hm => hv (Finset.mem_insert_of_mem hm)
    exact hI.untouched_empty v hv'
  · intro v hv hnot'
    rw [list_getD_set, hI.addr_len]
    have hne : v ≠ u := fun h => hnot' (by subst h; simp)
    have hnotv : v ∉ ts := fun h => hnot' (List.mem_append_left _ h)
    simp only [hne, false_and, ↓reduceIte]
    exact hI.addr_zero v hv hnotv
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [list_getD_set, hI.addr_len]
    by_cases h : i = ts.length
    · subst h
      simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton,
        true_and, hu, ↓reduceIte, List.take_left']
      rw [blockSpan_congr hcap_congr]
    · have hil : i < ts.length := by wr_omega
      rw [List.getElem_append_left hil]
      have hne : ts[i] ≠ u := fun heq => hnotts (heq ▸ List.getElem_mem hil)
      simp only [hne, false_and, ↓reduceIte]
      rw [hI.addr_active i hil, List.take_append_of_le_length hil.le]
      congr 1
      exact (blockSpan_congr fun v hv => hcap_congr v (List.mem_of_mem_take hv)).symm
  · intro i hi
    simp only [List.length_append, List.length_singleton] at hi
    rw [list_getD_set, hI.touched_len]
    by_cases h : i = ts.length
    · subst h
      simp only [true_and, htslen, ↓reduceIte, List.getElem_append_right (le_refl _),
        Nat.sub_self, List.getElem_singleton]
    · have hil : i < ts.length := by wr_omega
      simp only [h, false_and, ↓reduceIte, List.getElem_append_left hil]
      exact hI.touched_active i hil
  · intro i hge hi
    simp only [List.length_append, List.length_singleton] at hge
    rw [list_getD_set, hI.touched_len]
    have hne : i ≠ ts.length := by wr_omega
    simp only [hne, false_and, ↓reduceIte]
    exact hI.touched_zero i (by wr_omega) hi

/-- Updating the set `S u` of a touched vertex `u ∈ st.T` preserves `VSetInv`. -/
theorem VSetInv.updateSet {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) {u : ℕ} (hu : u ∈ st.T) {S' : Finset ℕ}
    (hsub : ∀ c ∈ S', 1 ≤ c ∧ c ≤ st.cap u) :
    VSetInv cfg ⟨st.T, st.cap, Function.update st.S u S'⟩ ts addr touched := by
  refine ⟨hI.poolBase_pos, hI.nodup, hI.toFinset, hI.lt_n, hI.len_le, hI.span_le, ?_, ?_,
    hI.addr_len, hI.addr_zero, hI.addr_active, hI.touched_len, hI.touched_active, hI.touched_zero⟩
  · intro v hv c hc
    by_cases hvu : v = u
    · subst hvu; simp only [Function.update_self] at hc; exact hsub c hc
    · simp only [Function.update_of_ne hvu] at hc; exact hI.subset_Icc v hv c hc
  · intro v hv
    have hvu : v ≠ u := fun h => hv (h ▸ hu)
    simp only [Function.update_of_ne hvu]
    exact hI.untouched_empty v hv

/-- Popping the last touched vertex `u` from `ts' ++ [u]` preserves `VSetInv` (used in `vsetsClear`). -/
theorem VSetInv.pop {cfg : VSetCfg} {st : VSetState} {ts' addr touched : List ℕ} {u : ℕ}
    (hI : VSetInv cfg st (ts' ++ [u]) addr touched) :
    let st' : VSetState := ⟨st.T.erase u, st.cap, Function.update st.S u ∅⟩
    VSetInv cfg st' ts' (addr.set u 0) (touched.set ts'.length 0) := by
  intro st'
  have hnd := hI.nodup
  rw [List.nodup_append] at hnd
  have hnotu : u ∉ ts' := fun hm => hnd.2.2 u hm u (List.mem_cons_self ..) rfl
  have hult : u < cfg.n := hI.lt_n u (by simp)
  have htslen : ts'.length < cfg.maxT := by
    have := hI.len_le; simp only [List.length_append, List.length_singleton] at this; wr_omega
  refine ⟨hI.poolBase_pos, hnd.1, ?_, ?_, by wr_omega, ?_, ?_, ?_, by simp [hI.addr_len], ?_, ?_,
    by simp [hI.touched_len], ?_, ?_⟩
  · dsimp only [st']
    rw [← hI.toFinset, List.toFinset_append, List.toFinset_cons, List.toFinset_nil]
    ext z; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty,
      or_false, List.mem_toFinset]
    constructor
    · intro hz; exact ⟨fun h => hnotu (h ▸ hz), Or.inl hz⟩
    · rintro ⟨hne, hz | rfl⟩; exact hz; exact absurd rfl hne
  · intro v hv; exact hI.lt_n v (List.mem_append_left _ hv)
  · dsimp only [st']; have := hI.span_le; rw [blockSpan_append] at this; wr_omega
  · intro v hv c hc
    have hvu : v ≠ u := fun h => hnotu (h ▸ hv)
    simp only [st', Function.update_of_ne hvu] at hc
    exact hI.subset_Icc v (List.mem_append_left _ hv) c hc
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; simp [st']
    · simp only [st', Function.update_of_ne hvu]
      exact hI.untouched_empty v (fun hm => hv (Finset.mem_erase.mpr ⟨hvu, hm⟩))
  · intro v hv hnot
    rw [list_getD_set, hI.addr_len]
    by_cases hvu : v = u
    · simp [hvu, hult]
    · simp only [hvu, false_and, ↓reduceIte]
      exact hI.addr_zero v hv (by simp [hnot, hvu])
  · intro i hi
    rw [list_getD_set, hI.addr_len]
    have hne : ts'[i] ≠ u := fun h => hnotu (h ▸ List.getElem_mem hi)
    simp only [hne, false_and, ↓reduceIte]
    have ha := hI.addr_active i (by simp; wr_omega)
    rw [List.getElem_append_left hi, List.take_append_of_le_length hi.le] at ha
    exact ha
  · intro i hi
    rw [list_getD_set, hI.touched_len]
    have hne : i ≠ ts'.length := by wr_omega
    simp only [hne, false_and, ↓reduceIte]
    have ht := hI.touched_active i (by simp; wr_omega)
    rwa [List.getElem_append_left hi] at ht
  · intro i hge hi
    rw [list_getD_set, hI.touched_len]
    by_cases h : i = ts'.length
    · simp [h, htslen]
    · simp only [h, false_and, ↓reduceIte]
      exact hI.touched_zero i (by simp; wr_omega) hi

/-! ### Representation predicate -/

/-- The `VertexSets` assertion at header `h` under layout `cfg`, representing state `st`. -/
def vsets (h : ℕ) (cfg : VSetCfg) (st : VSetState) : Assn :=
  ⨆ (ts : List ℕ) (addr : List ℕ) (touched : List ℕ),
    ⌜VSetInv cfg st ts addr touched⌝ *
    (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
    (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
    Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
    vsetsBlocks cfg.poolBase st.cap st.S ts *
    Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts)

theorem vsets_eq (h : ℕ) (cfg : VSetCfg) (st : VSetState) :
    vsets h cfg st =
      ⨆ (ts : List ℕ) (addr : List ℕ) (touched : List ℕ),
        ⌜VSetInv cfg st ts addr touched⌝ *
        (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
        (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
        Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
        vsetsBlocks cfg.poolBase st.cap st.S ts *
        Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts) := rfl

theorem vsets_intro {h : ℕ} {cfg : VSetCfg} {st : VSetState} {ts addr touched : List ℕ}
    (hI : VSetInv cfg st ts addr touched) :
    (h ↦ ts.length) * (h + 1 ↦ blockSpan st.cap ts) *
      (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) * (h + 4 ↦ cfg.poolBase) *
      Assn.list cfg.addrBase addr * Assn.list cfg.touchedBase touched *
      vsetsBlocks cfg.poolBase st.cap st.S ts *
      Assn.free (cfg.poolBase + blockSpan st.cap ts) (cfg.poolCap - blockSpan st.cap ts) ≤
    vsets h cfg st * Assn.gc := by
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_iSup_of ts (Assn.le_iSup_of addr (Assn.le_iSup_of touched le_rfl)))
  rw [Assn.pure_of_holds hI, one_mul]

theorem noDebt_vsets (h : ℕ) (cfg : VSetCfg) (st : VSetState) : Assn.NoDebt (vsets h cfg st) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    (((((((((Assn.noDebt_pure _).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_pointsTo _ _)).mul (Assn.noDebt_pointsTo _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_list _ _)).mul
      (noDebt_vsetsBlocks _ _ _ _)).mul (Assn.noDebt_free _ _)

instance Affine.vsets {h : ℕ} {cfg : VSetCfg} {st : VSetState} : Affine (vsets h cfg st) :=
  ⟨noDebt_vsets h cfg st⟩

theorem WordFact.vsets {w : ℕ} (h : ℕ) (cfg : VSetCfg) (st : VSetState) :
    WordFact w (Vizing.vsets h cfg st)
      (0 < cfg.poolBase ∧ st.T.card ≤ cfg.maxT ∧ st.poolUsed ≤ cfg.poolCap ∧
        h + 5 ≤ 2 ^ w ∧ 4 < 2 ^ w ∧
        (0 < cfg.n → cfg.addrBase + cfg.n ≤ 2 ^ w) ∧
        (0 < cfg.maxT → cfg.touchedBase + cfg.maxT ≤ 2 ^ w) ∧
        (0 < cfg.poolCap → cfg.poolBase + cfg.poolCap ≤ 2 ^ w)) := by
  refine WordFact.iSup fun ts => WordFact.iSup fun addr => WordFact.iSup fun touched => ?_
  refine ((((((((((WordFact.pure _).mul (WordFact.pointsTo h ts.length)).mul
    (WordFact.pointsTo (h + 1) (blockSpan st.cap ts))).mul
    (WordFact.pointsTo (h + 2) cfg.addrBase)).mul
    (WordFact.pointsTo (h + 3) cfg.touchedBase)).mul
    (WordFact.pointsTo (h + 4) cfg.poolBase)).mul
    (WordFact.list cfg.addrBase addr)).mul
    (WordFact.list cfg.touchedBase touched)).mul
    (WordFact.vsetsBlocks cfg.poolBase st.cap st.S ts)).mul
    (WordFact.list (cfg.poolBase + blockSpan st.cap ts)
      (List.replicate (cfg.poolCap - blockSpan st.cap ts) 0))).mono ?_
  rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨hI, -, -⟩, -, -⟩, -, -⟩, -, -⟩, hh4, -⟩, haddr, -⟩, htouch, -⟩, hblks⟩, hfree, -⟩
  refine ⟨hI.poolBase_pos, hI.length_eq_card ▸ hI.len_le, hI.span_eq_poolUsed ▸ hI.span_le,
    by wr_omega, by wr_omega, ?_, ?_, ?_⟩
  · intro hn
    have hne : addr ≠ [] := List.ne_nil_of_length_pos (by rw [hI.addr_len]; wr_omega)
    have := haddr hne; rw [hI.addr_len] at this; exact this
  · intro hm
    have hne : touched ≠ [] := List.ne_nil_of_length_pos (by rw [hI.touched_len]; wr_omega)
    have := htouch hne; rw [hI.touched_len] at this; exact this
  · intro hp
    by_cases hrem : 0 < cfg.poolCap - blockSpan st.cap ts
    · have hne : List.replicate (cfg.poolCap - blockSpan st.cap ts) 0 ≠ [] :=
        List.ne_nil_of_length_pos (by simp [hrem])
      have := hfree hne; simp only [List.length_replicate] at this
      have := hI.span_le; wr_omega
    · have heq : blockSpan st.cap ts = cfg.poolCap := by have := hI.span_le; wr_omega
      have hne : ts ≠ [] := by
        intro hnil; subst hnil; simp at heq; wr_omega
      have := hblks hne; wr_omega

instance AtomWords.vsets {w h : ℕ} {cfg : VSetCfg} {st : VSetState} :
    AtomWords w (vsets h cfg st)
      (0 < cfg.poolBase ∧ st.T.card ≤ cfg.maxT ∧ st.poolUsed ≤ cfg.poolCap ∧
        h + 5 ≤ 2 ^ w ∧ 4 < 2 ^ w ∧
        (0 < cfg.n → cfg.addrBase + cfg.n ≤ 2 ^ w) ∧
        (0 < cfg.maxT → cfg.touchedBase + cfg.maxT ≤ 2 ^ w) ∧
        (0 < cfg.poolCap → cfg.poolBase + cfg.poolCap ≤ 2 ^ w)) :=
  ⟨WordFact.vsets h cfg st⟩

/-- Split 5 zeroed cells into the 5 header cells of a `VertexSets`. -/
theorem free_split_vsetsHeader (h : ℕ) :
    Assn.free h 5 =
      (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) := by
  rw [Assn.free]
  simp only [show (5 : ℕ) = 1 + 1 + 1 + 1 + 1 by rfl, List.replicate_succ, List.replicate_zero,
    Assn.list_cons, Assn.list_nil, mul_one]
  ac_rfl

/-- Join 5 zeroed header cells back into `Assn.free h 5`. -/
theorem free_of_vsetsHeader_zero (h : ℕ) :
    (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ 0) * (h + 3 ↦ 0) * (h + 4 ↦ 0) ≤
      Assn.free h 5 * Assn.gc := by
  rw [← free_split_vsetsHeader]; exact Assn.le_mul_gc _

end Vizing
