module

public import Vizing.DS.VertexSetsDef
public import Vizing.DS.IdxSetBasic
public import WordRAM.Sep.CostSpec
public import WordRAM.Syntax
public import WordRAM.Cost.Dominated

/-!
# Blocks per vertex: constant-time operations

The `O(1)` operations on `VertexSets` (`Vizing/DS/VertexSetsDef.lean`):

* `vsetsInit (h, addrBase, touchedBase, poolBase)`: initialize an empty `VertexSets` in `O(1)`
  time from zeroed memory (never scans `V`).
* `vsetsTouch (fInit) (h, u, cap)`: allocate a block of `2 * cap + 2` cells for vertex `u` on
  first touch (no-op if already touched).
* `vsetsInsert (fCap, fIns) (h, u, c)`: insert `c` into `S u` when `u` is touched and
  `1 ≤ c ≤ cap u` (no-op otherwise).
* `vsetsDelete (fDel) (h, u, c)`: remove `c` from `S u` (no-op if absent or untouched).
* `vsetsMem (fMem) (h, u, c)`: return `1` if `c ∈ S u`, `0` otherwise.
* `vsetsSize (fSize) (h, u)`: return `|S u|`.
* `vsetsAny (fGet) (h, u)`: return an arbitrary element `c ∈ S u` (when `S u` is nonempty).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

/-! ### Init -/

wram_def vsetsInit (h, addrBase, touchedBase, poolBase) {
  mem[h + 2] := addrBase
  mem[h + 3] := touchedBase
  mem[h + 4] := poolBase
  return 0
}

/-- Initialize an empty `VertexSets` at header `h` from four zeroed regions (`0 < poolBase`). -/
def vsetsInitSpec : Spec VSetCfg where
  pre := fun cfg args => ⨆ (h : ℕ),
    ⌜args = [h, cfg.addrBase, cfg.touchedBase, cfg.poolBase] ∧ 0 < cfg.poolBase⌝ *
    Assn.free h 5 * Assn.free cfg.addrBase cfg.n *
    Assn.free cfg.touchedBase cfg.maxT * Assn.free cfg.poolBase cfg.poolCap
  post := fun cfg args v => ⨆ (h : ℕ),
    ⌜args = [h, cfg.addrBase, cfg.touchedBase, cfg.poolBase] ∧ v = 0⌝ *
    vsets h cfg VSetState.empty

theorem vsetsInit_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some vsetsInit) :
    MeetsPriv w p f (vsetsInitSpec.withCost fun _ _ => 30) := by
  intro isPriv
  sep_enter cfg with hp_pos
  sep_apply free_split_vsetsHeader h
  sep_run
  have h1 : (h ↦ 0) * (h + 1 ↦ 0) * (h + 2 ↦ cfg.addrBase) * (h + 3 ↦ cfg.touchedBase) *
      (h + 4 ↦ cfg.poolBase) * Assn.free cfg.addrBase cfg.n *
      Assn.free cfg.touchedBase cfg.maxT * Assn.free cfg.poolBase cfg.poolCap ≤
      vsets h cfg VSetState.empty * Assn.gc := by
    have hv := vsets_intro (h := h) (VSetInv.empty hp_pos)
    simpa only [List.length_nil, blockSpan_nil, vsetsBlocks_nil, mul_one, add_zero, Nat.sub_zero,
      Assn.free] using hv
  sep_apply h1
  sep_entail

theorem vsetsInit_meets {w : ℕ} {p : Program} {f : ℕ} (hp : p.procs[f]? = some vsetsInit) :
    Meets w p f (vsetsInitSpec.withCost fun _ _ => 30) :=
  (vsetsInit_meetsPriv hp).meets

/-! ### Touch (allocate a vertex block on demand) -/

wram_def vsetsTouch (fInit : ℕ) (h, u, cap) {
  addrBase := mem[h + 2]
  b := mem[addrBase + u]
  if b == 0 {
    k := mem[h]
    used := mem[h + 1]
    touchedBase := mem[h + 3]
    poolBase := mem[h + 4]
    b := poolBase + used
    r := fInit(b, cap)
    mem[addrBase + u] := b
    mem[touchedBase + k] := u
    mem[h] := k + 1
    mem[h + 1] := used + 2 * cap + 2
  }
  return b
}

/-- State after touching vertex `u` with capacity `c` (no-op if already touched). -/
def vsetsTouchState (st : VSetState) (u c : ℕ) : VSetState :=
  if u ∈ st.T then st else ⟨insert u st.T, Function.update st.cap u c, st.S⟩

/-- Touch vertex `u < cfg.n` with capacity `c`, allocating a block of `2 * c + 2` cells if `u`
was not yet touched, and returning its nonzero block address. -/
def vsetsTouchSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n ∧
      (u ∉ st.T → st.T.card < cfg.maxT ∧ st.poolUsed + (2 * c + 2) ≤ cfg.poolCap)⌝ *
    vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ 0 < v⌝ * vsets h cfg (vsetsTouchState st u c)

private theorem vsetsTouch_omeets {w : ℕ} {p : Program} {f fInit : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsTouch fInit))
    (hInit : OMeets (Oracle.priv isPriv) w p fInit
      ((idxSetInitSpec.withCost fun _ _ => 12).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsTouchSpec.withCost fun _ _ => 115).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu hroom
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  have htouch_len := h_1.touched_len
  have hts_card := h_1.length_eq_card
  have hts_span := h_1.span_eq_poolUsed
  sep_step; sep_step; sep_step
  · have ha0 : addr.getD u 0 = 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hnotts : u ∉ ts := (h_1.addr_eq_zero_iff hu).mp ha0
    have hnotT : u ∉ st.T := fun hm => hnotts (h_1.mem_ts_iff.mpr hm)
    obtain ⟨hcard_lt, hpool_le⟩ := hroom hnotT
    have hrem : cfg.poolCap - blockSpan st.cap ts =
        (2 * c + 2) + (cfg.poolCap - (blockSpan st.cap ts + (2 * c + 2))) := by wr_omega
    have hfree_split : Assn.free (cfg.poolBase + blockSpan st.cap ts)
        (cfg.poolCap - blockSpan st.cap ts) =
        Assn.free (cfg.poolBase + blockSpan st.cap ts) (2 * c + 2) *
        Assn.free (cfg.poolBase + blockSpan st.cap ts + (2 * c + 2))
          (cfg.poolCap - (blockSpan st.cap ts + (2 * c + 2))) := by
      rw [hrem, Assn.free_add']
    sep_apply hfree_split
    have hpool_pos : 0 < cfg.poolCap := by wr_omega
    have hpool_end : cfg.poolBase + cfg.poolCap ≤ 2 ^ w := hwords_7 hpool_pos
    have h2len : 2 * ts.length ≤ blockSpan st.cap ts := by
      clear *-
      induction ts with
      | nil => simp
      | cons v vs ih => simp only [List.length_cons, blockSpan_cons]; wr_omega
    have hts1_lt : ts.length + 1 < 2 ^ w := by wr_omega
    sep_run
    have hI' := h_1.touch hu hnotT hcard_lt hpool_le
    dsimp only at hI'
    have hst' : vsetsTouchState st u c = ⟨insert u st.T, Function.update st.cap u c, st.S⟩ := by
      simp [vsetsTouchState, hnotT]
    have hcap_congr : ∀ v ∈ ts, Function.update st.cap u c v = st.cap v := fun v hv =>
      Function.update_of_ne (fun heq : v = u => hnotts (heq ▸ hv)) _ _
    have hspan' : blockSpan (Function.update st.cap u c) (ts ++ [u]) =
        blockSpan st.cap ts + (2 * c + 2) := by
      rw [blockSpan_append, blockSpan_congr hcap_congr]; simp
    have hblks' : vsetsBlocks cfg.poolBase st.cap st.S ts *
        idxSet (cfg.poolBase + blockSpan st.cap ts) c ∅ =
        vsetsBlocks cfg.poolBase (Function.update st.cap u c) st.S (ts ++ [u]) := by
      rw [vsetsBlocks_snoc, vsetsBlocks_congr hcap_congr (fun _ _ => rfl),
        blockSpan_congr hcap_congr, Function.update_self, h_1.untouched_empty u hnotT,
        shiftDown_empty]
    have hlen' : (ts ++ [u]).length = ts.length + 1 := by simp
    have haddr_eq : cfg.poolBase + blockSpan st.cap ts + (2 * c + 2) =
        cfg.poolBase + blockSpan (Function.update st.cap u c) (ts ++ [u]) := by
      rw [hspan']; wr_omega
    have hrem' : cfg.poolCap - (blockSpan st.cap ts + (2 * c + 2)) =
        cfg.poolCap - blockSpan (Function.update st.cap u c) (ts ++ [u]) := by
      rw [hspan']
    have hused' : blockSpan st.cap ts + 2 * c + 2 =
        blockSpan (Function.update st.cap u c) (ts ++ [u]) := by
      rw [hspan']; wr_omega
    subst hb; subst hused
    rw [hst', ← hlen', hused', haddr_eq, hrem']
    sep_apply hblks'
    sep_apply vsets_intro hI'
    sep_entail
  · have hane : addr.getD u 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; simpa using hcond
    have hmts : u ∈ ts := by
      by_contra hnot; exact hane ((h_1.addr_eq_zero_iff hu).mpr hnot)
    have hmT : u ∈ st.T := h_1.mem_ts_iff.mp hmts
    sep_run
    have hst' : vsetsTouchState st u c = st := by simp [vsetsTouchState, hmT]
    rw [hst']
    sep_apply vsets_intro h_1
    sep_entail

theorem vsetsTouch_meetsPriv {w : ℕ} {p : Program} {f fInit : ℕ}
    (hp : p.procs[f]? = some (vsetsTouch fInit))
    (hInit : MeetsPriv w p fInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsPriv w p f (vsetsTouchSpec.withCost fun _ _ => 115) :=
  fun isPriv => vsetsTouch_omeets isPriv hp (hInit isPriv)

theorem vsetsTouch_meets {w : ℕ} {p : Program} {f fInit : ℕ}
    (hp : p.procs[f]? = some (vsetsTouch fInit))
    (hInit : Meets w p fInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    Meets w p f (vsetsTouchSpec.withCost fun _ _ => 115) :=
  meets_iff_omeets_none.mpr (vsetsTouch_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hInit))

/-! ### Insert -/

wram_def vsetsInsert (fCap fIns : ℕ) (h, u, c) {
  if 0 < c {
    addrBase := mem[h + 2]
    b := mem[addrBase + u]
    if 0 < b {
      cap := fCap(b)
      if c - 1 < cap {
        r := fIns(b, c - 1)
      }
    }
  }
  return 0
}

/-- State after inserting color `c` into vertex `u` (only effective when `u ∈ st.T` and
`1 ≤ c ≤ st.cap u`). -/
def vsetsInsertState (st : VSetState) (u c : ℕ) : VSetState :=
  if u ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap u then
    ⟨st.T, st.cap, Function.update st.S u (insert c (st.S u))⟩
  else st

/-- Insert color `c` into `u`'s set (no-op if `u` is untouched or `c ∉ {1, …, cap u}`). -/
def vsetsInsertSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n⌝ * vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ v = 0⌝ * vsets h cfg (vsetsInsertState st u c)

private theorem vsetsInsert_omeets {w : ℕ} {p : Program} {f fCap fIns : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsInsert fCap fIns))
    (hCap : OMeets (Oracle.priv isPriv) w p fCap
      ((idxSetCapSpec.withCost fun _ _ => 10).toOSpec Unit))
    (hIns : OMeets (Oracle.priv isPriv) w p fIns
      ((idxSetInsertSpec.withCost fun _ _ => 55).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsInsertSpec.withCost fun _ _ => 130).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  sep_step
  · sep_step; sep_step; sep_step; sep_step; sep_step
    · have hane : addr.getD u 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hmT : u ∈ st.T := h_1.mem_ts_iff.mp (by
        by_contra hnot; exact hane ((h_1.addr_eq_zero_iff hu).mpr hnot))
      obtain ⟨ts₁, ts₂, hts, hnot1, hnot2, hbu⟩ := h_1.split_of_mem hmT
      have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
      have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
          vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
          idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
          vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
        rw [hts, vsetsBlocks_split]
      sep_apply hsplit
      rw [← hbu']
      sep_step; sep_step; sep_step
      · sep_run
        have hc_le : c ≤ st.cap u := by wr_omega
        have hcond_all : u ∈ st.T ∧ 1 ≤ c ∧ c ≤ st.cap u := ⟨hmT, hcond, hc_le⟩
        have hst' : vsetsInsertState st u c =
            ⟨st.T, st.cap, Function.update st.S u (insert c (st.S u))⟩ := by
          simp [vsetsInsertState, hcond_all]
        have hI' : VSetInv cfg ⟨st.T, st.cap, Function.update st.S u (insert c (st.S u))⟩
            ts addr touched := h_1.updateSet hmT fun y hy => by
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact ⟨hcond, hc_le⟩
          · exact h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y hy
        have hrejoin : vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
            idxSet (addr[u]'(by wr_omega)) (st.cap u) (insert (c - 1) (shiftDown (st.S u))) *
            vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ =
            vsetsBlocks cfg.poolBase st.cap (Function.update st.S u (insert c (st.S u))) ts := by
          rw [hts, vsetsBlocks_split, hbu', Function.update_self, shiftDown_insert]
          rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
            (Function.update_of_ne (fun heq : v = u => hnot1 (heq ▸ hv)) _ _).symm)]
          rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
            (Function.update_of_ne (fun heq : v = u => hnot2 (heq ▸ hv)) _ _).symm)]
        rw [hst']
        sep_apply hrejoin
        sep_apply vsets_intro hI'
        sep_entail
      · sep_run
        have hst' : vsetsInsertState st u c = st := by
          have : ¬(c ≤ st.cap u) := by wr_omega
          simp [vsetsInsertState, this]
        rw [hst', hbu']
        sep_apply hsplit.symm
        sep_apply vsets_intro h_1
        sep_entail
    · sep_run
      have ha0 : addr.getD u 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hnotT : u ∉ st.T := fun hm => (h_1.addr_eq_zero_iff hu).mp ha0 (h_1.mem_ts_iff.mpr hm)
      have hst' : vsetsInsertState st u c = st := by simp [vsetsInsertState, hnotT]
      rw [hst']
      sep_apply vsets_intro h_1
      sep_entail
  · sep_run
    have hst' : vsetsInsertState st u c = st := by
      have : ¬(1 ≤ c) := by wr_omega
      simp [vsetsInsertState, this]
    rw [hst']
    sep_apply vsets_intro h_1
    sep_entail

theorem vsetsInsert_meetsPriv {w : ℕ} {p : Program} {f fCap fIns : ℕ}
    (hp : p.procs[f]? = some (vsetsInsert fCap fIns))
    (hCap : MeetsPriv w p fCap (idxSetCapSpec.withCost fun _ _ => 10))
    (hIns : MeetsPriv w p fIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f (vsetsInsertSpec.withCost fun _ _ => 130) :=
  fun isPriv => vsetsInsert_omeets isPriv hp (hCap isPriv) (hIns isPriv)

theorem vsetsInsert_meets {w : ℕ} {p : Program} {f fCap fIns : ℕ}
    (hp : p.procs[f]? = some (vsetsInsert fCap fIns))
    (hCap : Meets w p fCap (idxSetCapSpec.withCost fun _ _ => 10))
    (hIns : Meets w p fIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    Meets w p f (vsetsInsertSpec.withCost fun _ _ => 130) :=
  meets_iff_omeets_none.mpr
    (vsetsInsert_omeets (fun _ => false) hp
      (meets_iff_omeets_none.mp hCap) (meets_iff_omeets_none.mp hIns))

/-! ### Delete -/

wram_def vsetsDelete (fDel : ℕ) (h, u, c) {
  if 0 < c {
    addrBase := mem[h + 2]
    b := mem[addrBase + u]
    if 0 < b {
      r := fDel(b, c - 1)
    }
  }
  return 0
}

/-- State after deleting color `c` from vertex `u`. -/
def vsetsDeleteState (st : VSetState) (u c : ℕ) : VSetState :=
  ⟨st.T, st.cap, Function.update st.S u ((st.S u).erase c)⟩

/-- Delete color `c` from `u`'s set (no-op if absent or untouched). -/
def vsetsDeleteSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n⌝ * vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ v = 0⌝ * vsets h cfg (vsetsDeleteState st u c)

private theorem vsetsDelete_omeets {w : ℕ} {p : Program} {f fDel : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsDelete fDel))
    (hDel : OMeets (Oracle.priv isPriv) w p fDel
      ((idxSetDeleteSpec.withCost fun _ _ => 100).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsDeleteSpec.withCost fun _ _ => 160).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  sep_step
  · sep_step; sep_step; sep_step; sep_step; sep_step
    · have hane : addr.getD u 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hmT : u ∈ st.T := h_1.mem_ts_iff.mp (by
        by_contra hnot; exact hane ((h_1.addr_eq_zero_iff hu).mpr hnot))
      obtain ⟨ts₁, ts₂, hts, hnot1, hnot2, hbu⟩ := h_1.split_of_mem hmT
      have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
      have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
          vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
          idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
          vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
        rw [hts, vsetsBlocks_split]
      sep_apply hsplit
      rw [← hbu']
      sep_run
      have hpos : ∀ y ∈ st.S u, 1 ≤ y := fun y hy =>
        (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y hy).1
      have hI' : VSetInv cfg (vsetsDeleteState st u c) ts addr touched :=
        h_1.updateSet hmT fun y hy =>
          h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y (Finset.mem_of_mem_erase hy)
      have hrejoin : vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
          idxSet (addr[u]'(by wr_omega)) (st.cap u) ((shiftDown (st.S u)).erase (c - 1)) *
          vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ =
          vsetsBlocks cfg.poolBase (vsetsDeleteState st u c).cap (vsetsDeleteState st u c).S ts := by
        rw [hts, vsetsBlocks_split, hbu']
        dsimp only [vsetsDeleteState]
        rw [Function.update_self, shiftDown_erase hpos hcond]
        rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
          (Function.update_of_ne (fun heq : v = u => hnot1 (heq ▸ hv)) _ _).symm)]
        rw [vsetsBlocks_congr (fun _ _ => rfl) (fun v hv =>
          (Function.update_of_ne (fun heq : v = u => hnot2 (heq ▸ hv)) _ _).symm)]
      sep_apply hrejoin
      have hcap_eq : st.cap = (vsetsDeleteState st u c).cap := rfl
      rw [hcap_eq]
      sep_apply vsets_intro hI'
      sep_entail
    · sep_run
      have ha0 : addr.getD u 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hnotT : u ∉ st.T := fun hm => (h_1.addr_eq_zero_iff hu).mp ha0 (h_1.mem_ts_iff.mpr hm)
      have hst' : vsetsDeleteState st u c = st := by
        cases st with | mk T cap S =>
        simp only [vsetsDeleteState, VSetState.mk.injEq, true_and]
        funext v
        by_cases hv : v = u
        · subst hv
          have he : S v = ∅ := h_1.untouched_empty v hnotT
          simp [he]
        · exact Function.update_of_ne hv _ _
      rw [hst']
      sep_apply vsets_intro h_1
      sep_entail
  · sep_run
    have hst' : vsetsDeleteState st u c = st := by
      have hc0 : c = 0 := by wr_omega
      subst hc0
      cases st with | mk T cap S =>
      simp only [vsetsDeleteState, VSetState.mk.injEq, true_and]
      funext v
      by_cases hv : v = u
      · subst hv
        simp only [Function.update_self]
        refine Finset.erase_eq_of_notMem fun hm => ?_
        by_cases hmT : v ∈ T
        · have := (h_1.subset_Icc v (h_1.mem_ts_iff.mpr hmT) 0 hm).1; wr_omega
        · have he : S v = ∅ := h_1.untouched_empty v hmT
          rw [he] at hm; exact Finset.notMem_empty 0 hm
      · exact Function.update_of_ne hv _ _
    rw [hst']
    sep_apply vsets_intro h_1
    sep_entail

theorem vsetsDelete_meetsPriv {w : ℕ} {p : Program} {f fDel : ℕ}
    (hp : p.procs[f]? = some (vsetsDelete fDel))
    (hDel : MeetsPriv w p fDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsPriv w p f (vsetsDeleteSpec.withCost fun _ _ => 160) :=
  fun isPriv => vsetsDelete_omeets isPriv hp (hDel isPriv)

theorem vsetsDelete_meets {w : ℕ} {p : Program} {f fDel : ℕ}
    (hp : p.procs[f]? = some (vsetsDelete fDel))
    (hDel : Meets w p fDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    Meets w p f (vsetsDeleteSpec.withCost fun _ _ => 160) :=
  meets_iff_omeets_none.mpr (vsetsDelete_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hDel))

/-! ### Membership, Size, and Arbitrary Element -/

wram_def vsetsMem (fMem : ℕ) (h, u, c) {
  if 0 < c {
    addrBase := mem[h + 2]
    b := mem[addrBase + u]
    if 0 < b {
      r := fMem(b, c - 1)
      return r
    }
  }
  return 0
}

/-- Membership query `c ∈ st.S u` (valid for any `u < cfg.n` and any `c : ℕ`). -/
def vsetsMemSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ u < cfg.n⌝ * vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ) (c : ℕ),
    ⌜args = [h, u, c] ∧ v = if c ∈ st.S u then 1 else 0⌝ * vsets h cfg st

private theorem vsetsMem_omeets {w : ℕ} {p : Program} {f fMem : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsMem fMem))
    (hMem : OMeets (Oracle.priv isPriv) w p fMem
      ((idxSetMemSpec.withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsMemSpec.withCost fun _ _ => 90).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  sep_step
  · sep_step; sep_step; sep_step; sep_step; sep_step
    · have hane : addr.getD u 0 ≠ 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hmT : u ∈ st.T := h_1.mem_ts_iff.mp (by
        by_contra hnot; exact hane ((h_1.addr_eq_zero_iff hu).mpr hnot))
      obtain ⟨ts₁, ts₂, hts, -, -, hbu⟩ := h_1.split_of_mem hmT
      have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
        rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
      have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
          vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
          idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
          vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
        rw [hts, vsetsBlocks_split]
      sep_apply hsplit
      rw [← hbu']
      sep_run
      · rw [hbu']
        sep_apply hsplit.symm
        sep_apply vsets_intro h_1
        sep_entail
      · have hpos : ∀ y ∈ st.S u, 1 ≤ y := fun y hy =>
          (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y hy).1
        simp only [hr, mem_shiftDown_sub_iff hpos hcond]
    · sep_run
      · sep_apply vsets_intro h_1
        sep_entail
      · have ha0 : addr.getD u 0 = 0 := by
          rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
        have hnotT : u ∉ st.T := fun hm => (h_1.addr_eq_zero_iff hu).mp ha0 (h_1.mem_ts_iff.mpr hm)
        rw [h_1.untouched_empty u hnotT]; simp
  · sep_run
    · sep_apply vsets_intro h_1
      sep_entail
    · have hnot : c ∉ st.S u := fun hm => by
        by_cases hmT : u ∈ st.T
        · have := (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) c hm).1; wr_omega
        · rw [h_1.untouched_empty u hmT] at hm; exact Finset.notMem_empty c hm
      simp [hnot]

theorem vsetsMem_meetsPriv {w : ℕ} {p : Program} {f fMem : ℕ}
    (hp : p.procs[f]? = some (vsetsMem fMem))
    (hMem : MeetsPriv w p fMem (idxSetMemSpec.withCost fun _ _ => 30)) :
    MeetsPriv w p f (vsetsMemSpec.withCost fun _ _ => 90) :=
  fun isPriv => vsetsMem_omeets isPriv hp (hMem isPriv)

theorem vsetsMem_meets {w : ℕ} {p : Program} {f fMem : ℕ}
    (hp : p.procs[f]? = some (vsetsMem fMem))
    (hMem : Meets w p fMem (idxSetMemSpec.withCost fun _ _ => 30)) :
    Meets w p f (vsetsMemSpec.withCost fun _ _ => 90) :=
  meets_iff_omeets_none.mpr (vsetsMem_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hMem))

wram_def vsetsSize (fSize : ℕ) (h, u) {
  addrBase := mem[h + 2]
  b := mem[addrBase + u]
  if 0 < b {
    r := fSize(b)
    return r
  }
  return 0
}

/-- Cardinality `|(st.S u)|` (valid for any `u < cfg.n`). -/
def vsetsSizeSpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ), ⌜args = [h, u] ∧ u < cfg.n⌝ * vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ v = (st.S u).card⌝ * vsets h cfg st

private theorem vsetsSize_omeets {w : ℕ} {p : Program} {f fSize : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsSize fSize))
    (hSize : OMeets (Oracle.priv isPriv) w p fSize
      ((idxSetSizeSpec.withCost fun _ _ => 10).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsSizeSpec.withCost fun _ _ => 60).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  sep_step; sep_step; sep_step
  · have hane : addr.getD u 0 ≠ 0 := by
      rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
    have hmT : u ∈ st.T := h_1.mem_ts_iff.mp (by
      by_contra hnot; exact hane ((h_1.addr_eq_zero_iff hu).mpr hnot))
    obtain ⟨ts₁, ts₂, hts, -, -, hbu⟩ := h_1.split_of_mem hmT
    have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
      rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
    have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
        vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
        idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
        vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
      rw [hts, vsetsBlocks_split]
    sep_apply hsplit
    rw [← hbu']
    sep_run
    · rw [hbu']
      sep_apply hsplit.symm
      sep_apply vsets_intro h_1
      sep_entail
    · rw [hr]; exact card_shiftDown fun y hy => (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y hy).1
  · sep_run
    · sep_apply vsets_intro h_1
      sep_entail
    · have ha0 : addr.getD u 0 = 0 := by
        rw [List.getD_eq_getElem _ _ (by wr_omega)]; wr_omega
      have hnotT : u ∉ st.T := fun hm => (h_1.addr_eq_zero_iff hu).mp ha0 (h_1.mem_ts_iff.mpr hm)
      rw [h_1.untouched_empty u hnotT]; simp

theorem vsetsSize_meetsPriv {w : ℕ} {p : Program} {f fSize : ℕ}
    (hp : p.procs[f]? = some (vsetsSize fSize))
    (hSize : MeetsPriv w p fSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f (vsetsSizeSpec.withCost fun _ _ => 60) :=
  fun isPriv => vsetsSize_omeets isPriv hp (hSize isPriv)

theorem vsetsSize_meets {w : ℕ} {p : Program} {f fSize : ℕ}
    (hp : p.procs[f]? = some (vsetsSize fSize))
    (hSize : Meets w p fSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    Meets w p f (vsetsSizeSpec.withCost fun _ _ => 60) :=
  meets_iff_omeets_none.mpr (vsetsSize_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hSize))

wram_def vsetsAny (fGet : ℕ) (h, u) {
  addrBase := mem[h + 2]
  b := mem[addrBase + u]
  x := fGet(b, 0)
  return x + 1
}

/-- Return an arbitrary color `c ∈ st.S u` in `O(1)` time, given `(st.S u).Nonempty`. -/
def vsetsAnySpec : Spec (VSetCfg × VSetState) where
  pre := fun (cfg, st) args => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ u < cfg.n ∧ (st.S u).Nonempty⌝ * vsets h cfg st
  post := fun (cfg, st) args v => ⨆ (h : ℕ) (u : ℕ),
    ⌜args = [h, u] ∧ v ∈ st.S u⌝ * vsets h cfg st

private theorem vsetsAny_omeets {w : ℕ} {p : Program} {f fGet : ℕ} (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (vsetsAny fGet))
    (hGet : OMeets (Oracle.priv isPriv) w p fGet
      ((idxSetGetSpec.withCost fun _ _ => 14).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f ((vsetsAnySpec.withCost fun _ _ => 55).toOSpec Unit) := by
  sep_enter ⟨cfg, st⟩ with hu hne
  sep_words
  sep_apply vsets_eq h cfg st
  have haddr_len := h_1.addr_len
  have hmT : u ∈ st.T := by
    by_contra hnot
    have he := h_1.untouched_empty u hnot
    rw [he] at hne; exact hne.ne_empty rfl
  obtain ⟨ts₁, ts₂, hts, -, -, hbu⟩ := h_1.split_of_mem hmT
  have hbu' : addr[u]'(by wr_omega) = cfg.poolBase + blockSpan st.cap ts₁ := by
    rwa [List.getD_eq_getElem _ _ (by wr_omega)] at hbu
  have hsplit : vsetsBlocks cfg.poolBase st.cap st.S ts =
      vsetsBlocks cfg.poolBase st.cap st.S ts₁ *
      idxSet (cfg.poolBase + blockSpan st.cap ts₁) (st.cap u) (shiftDown (st.S u)) *
      vsetsBlocks (cfg.poolBase + blockSpan st.cap ts₁ + (2 * st.cap u + 2)) st.cap st.S ts₂ := by
    rw [hts, vsetsBlocks_split]
  have hpos : ∀ y ∈ st.S u, 1 ≤ y := fun y hy =>
    (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) y hy).1
  have hcard_pos : 0 < (shiftDown (st.S u)).card := by
    rw [card_shiftDown hpos]; exact Finset.card_pos.mpr hne
  sep_apply hsplit
  sep_words
  rw [← hbu']
  sep_step; sep_step; sep_step with hx_mem
  have hmem : x + 1 ∈ st.S u := (mem_shiftDown_iff hpos).mp hx_mem
  have hx1_lt : x + 1 < 2 ^ w := by
    have hle := (h_1.subset_Icc u (h_1.mem_ts_iff.mpr hmT) (x + 1) hmem).2
    wr_omega
  sep_run
  rw [hbu']
  sep_apply hsplit.symm
  sep_apply vsets_intro h_1
  sep_entail

theorem vsetsAny_meetsPriv {w : ℕ} {p : Program} {f fGet : ℕ}
    (hp : p.procs[f]? = some (vsetsAny fGet))
    (hGet : MeetsPriv w p fGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPriv w p f (vsetsAnySpec.withCost fun _ _ => 55) :=
  fun isPriv => vsetsAny_omeets isPriv hp (hGet isPriv)

theorem vsetsAny_meets {w : ℕ} {p : Program} {f fGet : ℕ}
    (hp : p.procs[f]? = some (vsetsAny fGet))
    (hGet : Meets w p fGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    Meets w p f (vsetsAnySpec.withCost fun _ _ => 55) :=
  meets_iff_omeets_none.mpr (vsetsAny_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hGet))

/-! ### Costs up to a constant -/

variable {w : ℕ} {p : Program} {f : ℕ}

theorem vsetsInit_meetsPrivO (hp : p.procs[f]? = some vsetsInit) :
    MeetsPrivO w p f vsetsInitSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsInit_meetsPriv hp) ⟨30, fun _ => by simp⟩

theorem vsetsInit_meetsO (hp : p.procs[f]? = some vsetsInit) :
    MeetsO w p f vsetsInitSpec fun _ _ => 1 :=
  (vsetsInit_meetsPrivO hp).meetsO

theorem vsetsTouch_meetsPrivO {fInit : ℕ} (hp : p.procs[f]? = some (vsetsTouch fInit))
    (hInit : MeetsPriv w p fInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsPrivO w p f vsetsTouchSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsTouch_meetsPriv hp hInit) ⟨115, fun _ => by simp⟩

theorem vsetsTouch_meetsO {fInit : ℕ} (hp : p.procs[f]? = some (vsetsTouch fInit))
    (hInit : Meets w p fInit (idxSetInitSpec.withCost fun _ _ => 12)) :
    MeetsO w p f vsetsTouchSpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsTouch_meets hp hInit) ⟨115, fun _ => by simp⟩

theorem vsetsInsert_meetsPrivO {fCap fIns : ℕ} (hp : p.procs[f]? = some (vsetsInsert fCap fIns))
    (hCap : MeetsPriv w p fCap (idxSetCapSpec.withCost fun _ _ => 10))
    (hIns : MeetsPriv w p fIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPrivO w p f vsetsInsertSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsInsert_meetsPriv hp hCap hIns) ⟨130, fun _ => by simp⟩

theorem vsetsInsert_meetsO {fCap fIns : ℕ} (hp : p.procs[f]? = some (vsetsInsert fCap fIns))
    (hCap : Meets w p fCap (idxSetCapSpec.withCost fun _ _ => 10))
    (hIns : Meets w p fIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsO w p f vsetsInsertSpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsInsert_meets hp hCap hIns) ⟨130, fun _ => by simp⟩

theorem vsetsDelete_meetsPrivO {fDel : ℕ} (hp : p.procs[f]? = some (vsetsDelete fDel))
    (hDel : MeetsPriv w p fDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsPrivO w p f vsetsDeleteSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsDelete_meetsPriv hp hDel) ⟨160, fun _ => by simp⟩

theorem vsetsDelete_meetsO {fDel : ℕ} (hp : p.procs[f]? = some (vsetsDelete fDel))
    (hDel : Meets w p fDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsO w p f vsetsDeleteSpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsDelete_meets hp hDel) ⟨160, fun _ => by simp⟩

theorem vsetsMem_meetsPrivO {fMem : ℕ} (hp : p.procs[f]? = some (vsetsMem fMem))
    (hMem : MeetsPriv w p fMem (idxSetMemSpec.withCost fun _ _ => 30)) :
    MeetsPrivO w p f vsetsMemSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsMem_meetsPriv hp hMem) ⟨90, fun _ => by simp⟩

theorem vsetsMem_meetsO {fMem : ℕ} (hp : p.procs[f]? = some (vsetsMem fMem))
    (hMem : Meets w p fMem (idxSetMemSpec.withCost fun _ _ => 30)) :
    MeetsO w p f vsetsMemSpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsMem_meets hp hMem) ⟨90, fun _ => by simp⟩

theorem vsetsSize_meetsPrivO {fSize : ℕ} (hp : p.procs[f]? = some (vsetsSize fSize))
    (hSize : MeetsPriv w p fSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPrivO w p f vsetsSizeSpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsSize_meetsPriv hp hSize) ⟨60, fun _ => by simp⟩

theorem vsetsSize_meetsO {fSize : ℕ} (hp : p.procs[f]? = some (vsetsSize fSize))
    (hSize : Meets w p fSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsO w p f vsetsSizeSpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsSize_meets hp hSize) ⟨60, fun _ => by simp⟩

theorem vsetsAny_meetsPrivO {fGet : ℕ} (hp : p.procs[f]? = some (vsetsAny fGet))
    (hGet : MeetsPriv w p fGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsPrivO w p f vsetsAnySpec fun _ _ => 1 :=
  MeetsPrivO.of_meetsPriv (vsetsAny_meetsPriv hp hGet) ⟨55, fun _ => by simp⟩

theorem vsetsAny_meetsO {fGet : ℕ} (hp : p.procs[f]? = some (vsetsAny fGet))
    (hGet : Meets w p fGet (idxSetGetSpec.withCost fun _ _ => 14)) :
    MeetsO w p f vsetsAnySpec fun _ _ => 1 :=
  MeetsO.of_meets (vsetsAny_meets hp hGet) ⟨55, fun _ => by simp⟩

end Vizing
