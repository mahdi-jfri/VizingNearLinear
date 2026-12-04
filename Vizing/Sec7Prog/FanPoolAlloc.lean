module

public import Vizing.Sec7Prog.FanPoolDef
public import WordRAM.Syntax

/-!
# Low-level `FanPool` allocators and record writer

Provides the three `O(1)` `MeetsPriv` helpers used by `FanPoolInsert.lean`:

* `fpAllocSlotProg`: pops a free fan slot ID from `fanFree` or bumps `fanFresh`.
* `fpAllocLeafProg`: pops a free leaf node ID from `leafFree` or bumps `leafFresh`.
* `fpWriteRecProg`: writes the 12-word `fanRec` entry for a newly inserted fan.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.Sec7Prog

/-! ### `fpAllocSlotProg`: allocate a free fan slot ID -/

/-- Allocate a free fan slot ID from `fanFree` (if `0 < fanFreeTop`) or by bumping `fanFresh`. -/
wram_def fpAllocSlotProg (fpH) {
  ft := mem[fpH + 3]
  if 0 < ft {
    ft := ft - 1
    mem[fpH + 3] := ft
    ff := mem[fpH + 7]
    fid := mem[ff + ft]
    mem[ff + ft] := 0
    return fid
  }
  fr := mem[fpH + 2]
  mem[fpH + 2] := fr + 1
  return fr
}

/-- Bundled precondition for `fpAllocSlotProg`. -/
structure AllocSlotPre (cfg : FanPoolCfg) (ℱ : Finset (VizingFan ℕ ℕ))
    (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (fanFresh fanFreeTop : ℕ) (fanFreeL : List ℕ) : Prop where
  card_lt : ℱ.card < cfg.m
  card_eq : ℱ.card + fanFreeTop = fanFresh
  fresh_le : fanFresh ≤ cfg.m
  freeTop_le : fanFreeTop ≤ fanFresh
  ge_fresh : ∀ fid ≥ fanFresh, fanMap fid = none
  F_mem : ∀ F ∈ ℱ, ∃ fid < fanFresh, fanMap fid = some F
  freeL_len : fanFreeL.length = cfg.m
  free_nd : (fanFreeL.take fanFreeTop).Nodup
  free_iff : ∀ fid, fid ∈ fanFreeL.take fanFreeTop ↔ fid < fanFresh ∧ fanMap fid = none
  free_zero : ∀ k, fanFreeTop ≤ k → k < cfg.m → fanFreeL.getD k 0 = 0

/-- Bundled postcondition for `fpAllocSlotProg`. -/
structure AllocSlotPost (cfg : FanPoolCfg) (ℱ : Finset (VizingFan ℕ ℕ))
    (fanMap : ℕ → Option (VizingFan ℕ ℕ))
    (fanFresh fid fanFresh' fanFreeTop' : ℕ) (fanFreeL' : List ℕ) : Prop where
  fid_lt : fid < fanFresh'
  fresh_le : fanFresh' ≤ cfg.m
  fresh_inc : fanFresh' ≤ fanFresh + 1
  freeTop_le : fanFreeTop' ≤ fanFresh'
  fid_none : fanMap fid = none
  ge_fresh : ∀ j ≥ fanFresh', j ≠ fid → fanMap j = none
  F_mem : ∀ F ∈ ℱ, ∃ j < fanFresh', j ≠ fid ∧ fanMap j = some F
  freeL_len : fanFreeL'.length = cfg.m
  free_nd : (fanFreeL'.take fanFreeTop').Nodup
  free_iff : ∀ (F : VizingFan ℕ ℕ) (j : ℕ), j ∈ fanFreeL'.take fanFreeTop' ↔
    j < fanFresh' ∧ Function.update fanMap fid (some F) j = none
  free_zero : ∀ k, fanFreeTop' ≤ k → k < cfg.m → fanFreeL'.getD k 0 = 0

/-- Specification of `fpAllocSlotProg`. -/
def fpAllocSlotSpec (w : ℕ) :
    Spec (FanPoolCfg × Finset (VizingFan ℕ ℕ) × (ℕ → Option (VizingFan ℕ ℕ)) ×
      ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (cfg, ℱ, fanMap, fanFresh, fanFreeTop, leafFresh, leafFreeTop, fanFreeL) args =>
    ⨆ (fpH : ℕ),
      ⌜args = [fpH] ∧ FanPoolWordOk w cfg ∧
        AllocSlotPre cfg ℱ fanMap fanFresh fanFreeTop fanFreeL⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop) *
      Assn.list cfg.fanFree fanFreeL
  post := fun (cfg, ℱ, fanMap, fanFresh, _, leafFresh, leafFreeTop, _) args fid =>
    ⨆ (fpH : ℕ) (fanFresh' : ℕ) (fanFreeTop' : ℕ) (fanFreeL' : List ℕ),
      ⌜args = [fpH] ∧
        AllocSlotPost cfg ℱ fanMap fanFresh fid fanFresh' fanFreeTop' fanFreeL'⌝ *
      Assn.list fpH (cfg.header fanFresh' fanFreeTop' leafFresh leafFreeTop) *
      Assn.list cfg.fanFree fanFreeL'

theorem fpAllocSlotProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fpAllocSlotProg) :
    MeetsPriv w p f ((fpAllocSlotSpec w).withCost fun _ _ => 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, ℱ, fanMap, fanFresh, fanFreeTop, leafFresh, leafFreeTop, fanFreeL⟩ with hW hPre
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hfree_len := hPre.freeL_len
  sep_step; dsimp [FanPoolCfg.header] at hft; rcases hft.symm with rfl
  sep_step
  · -- `0 < fanFreeTop`: pop from `fanFree`
    have hft_pos : 0 < fanFreeTop := by wr_omega
    have hft_lt : fanFreeTop - 1 < cfg.m := by have := hPre.freeTop_le; have := hPre.fresh_le; omega
    have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop).set 3 (fanFreeTop - 1) =
        cfg.header fanFresh (fanFreeTop - 1) leafFresh leafFreeTop := by simp [FanPoolCfg.header]
    sep_step; sep_step
    sep_step; sep_step
    rw [hhdr_eq]
    sep_step; sep_step; dsimp [FanPoolCfg.header] at hff; subst hff
    sep_step; sep_step; sep_step; sep_step
    set fid := fanFreeL[fanFreeTop - 1]'(by omega) with hfid_def
    have hfid_mem : fid ∈ fanFreeL.take fanFreeTop := by
      rw [List.mem_iff_getElem]
      exact ⟨fanFreeTop - 1, by simp [hfree_len]; omega, by simp [List.getElem_take, hfid_def]⟩
    have ⟨hfid_lt, hfid_none⟩ := (hPre.free_iff fid).mp hfid_mem
    set fanFreeL' := fanFreeL.set (fanFreeTop - 1) 0 with hfl'_def
    have htake_eq : fanFreeL'.take (fanFreeTop - 1) = fanFreeL.take (fanFreeTop - 1) := by
      refine List.ext_getElem (by simp [hfl'_def]) fun i hi _ => ?_
      have hi' : i < fanFreeTop - 1 := by simp [hfl'_def, hfree_len] at hi; omega
      simp [List.getElem_take, hfl'_def, List.getElem_set_ne (by omega : fanFreeTop - 1 ≠ i)]
    have htake_sp : fanFreeL.take fanFreeTop = fanFreeL.take (fanFreeTop - 1) ++ [fid] := by
      conv_lhs => rw [show fanFreeTop = (fanFreeTop - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hnd_sp : (fanFreeL.take (fanFreeTop - 1)).Nodup ∧ fid ∉ fanFreeL.take (fanFreeTop - 1) := by
      have h := hPre.free_nd; rw [htake_sp, List.nodup_append] at h
      exact ⟨h.1, fun hm => h.2.2 fid hm fid (List.mem_singleton_self _) rfl⟩
    have hpost : AllocSlotPost cfg ℱ fanMap fanFresh fid fanFresh (fanFreeTop - 1) fanFreeL' := by
      refine ⟨hfid_lt, hPre.fresh_le, by omega, by have := hPre.freeTop_le; omega, hfid_none,
        fun j hj _ => hPre.ge_fresh j hj, ?_, by simp [hfl'_def, hfree_len],
        by rw [htake_eq]; exact hnd_sp.1, ?_, ?_⟩
      · intro F hF; obtain ⟨j, hj, hjm⟩ := hPre.F_mem F hF
        exact ⟨j, hj, (fun h => by subst h; rw [hfid_none] at hjm; cases hjm), hjm⟩
      · intro F j; rw [htake_eq]
        constructor
        · intro hj
          have hne : j ≠ fid := fun h => hnd_sp.2 (h ▸ hj)
          have ⟨hlt, hn⟩ := (hPre.free_iff j).mp (by rw [htake_sp]; exact List.mem_append_left _ hj)
          exact ⟨hlt, by rw [Function.update_of_ne hne]; exact hn⟩
        · rintro ⟨hlt, hn⟩
          have hne : j ≠ fid := fun h => by subst h; simp at hn
          rw [Function.update_of_ne hne] at hn
          have hm := (hPre.free_iff j).mpr ⟨hlt, hn⟩
          rw [htake_sp, List.mem_append, List.mem_singleton] at hm
          exact hm.resolve_right hne
      · intro k hk1 hk2
        rw [List.getD_eq_getElem _ _ (by simp [hfl'_def]; omega)]
        by_cases hke : k = fanFreeTop - 1
        · subst hke; simp [hfl'_def, List.getElem_set_self]
        · simp only [hfl'_def, List.getElem_set_ne (by omega : fanFreeTop - 1 ≠ k)]
          have := hPre.free_zero k (by omega) hk2; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    sep_step
    simpa [hfid] using hpost
  · -- `fanFreeTop = 0`: bump `fanFresh`
    have hft0 : fanFreeTop = 0 := by wr_omega
    have hfr_lt : fanFresh < cfg.m := by have := hPre.card_lt; have := hPre.card_eq; omega
    have hfr1_lt : fanFresh + 1 < 2 ^ w := by have := hW.rec_lt; omega
    sep_step
    sep_step; dsimp [FanPoolCfg.header] at hfr; rcases hfr.symm with rfl
    sep_step
    have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop).set 2 (fanFresh + 1) =
        cfg.header (fanFresh + 1) fanFreeTop leafFresh leafFreeTop := by simp [FanPoolCfg.header]
    have hpost : AllocSlotPost cfg ℱ fanMap fanFresh fanFresh (fanFresh + 1) fanFreeTop fanFreeL := by
      refine ⟨by omega, by omega, le_rfl, by omega, hPre.ge_fresh fanFresh le_rfl,
        fun j hj _ => hPre.ge_fresh j (by omega), ?_, hfree_len, hPre.free_nd, ?_, hPre.free_zero⟩
      · intro F hF; obtain ⟨j, hj, hjm⟩ := hPre.F_mem F hF; exact ⟨j, by omega, by omega, hjm⟩
      · intro F j; simp only [hft0, List.take_zero, List.not_mem_nil, false_iff]
        rintro ⟨hlt, hn⟩
        by_cases hjf : j = fanFresh
        · subst hjf; simp at hn
        · rw [Function.update_of_ne hjf] at hn
          have hm := (hPre.free_iff j).mpr ⟨by omega, hn⟩; simp [hft0] at hm
    rw [hhdr_eq]
    sep_step

/-! ### `fpAllocLeafProg`: allocate a free leaf node ID -/

/-- Allocate a free leaf node ID from `leafFree` (if `0 < leafFreeTop`) or by bumping `leafFresh`. -/
wram_def fpAllocLeafProg (fpH) {
  ft := mem[fpH + 5]
  if 0 < ft {
    ft := ft - 1
    mem[fpH + 5] := ft
    lf := mem[fpH + 9]
    nid := mem[lf + ft]
    mem[lf + ft] := 0
    return nid
  }
  fr := mem[fpH + 4]
  mem[fpH + 4] := fr + 1
  return fr
}

/-- Bundled precondition for `fpAllocLeafProg`. -/
structure AllocLeafPre (cfg : FanPoolCfg) (used : Finset ℕ)
    (leafFresh leafFreeTop : ℕ) (leafFreeL : List ℕ) : Prop where
  card_lt : used.card < 2 * cfg.m
  card_eq : used.card + leafFreeTop = leafFresh
  fresh_le : leafFresh ≤ 2 * cfg.m
  freeTop_le : leafFreeTop ≤ leafFresh
  used_lt : ∀ x ∈ used, x < leafFresh
  freeL_len : leafFreeL.length = 2 * cfg.m
  free_nd : (leafFreeL.take leafFreeTop).Nodup
  free_iff : ∀ nid, nid ∈ leafFreeL.take leafFreeTop ↔ nid < leafFresh ∧ nid ∉ used
  free_zero : ∀ k, leafFreeTop ≤ k → k < 2 * cfg.m → leafFreeL.getD k 0 = 0

/-- Bundled postcondition for `fpAllocLeafProg`. -/
structure AllocLeafPost (cfg : FanPoolCfg) (used : Finset ℕ)
    (leafFresh nid leafFresh' leafFreeTop' : ℕ) (leafFreeL' : List ℕ) : Prop where
  nid_lt : nid < leafFresh'
  fresh_le : leafFresh' ≤ 2 * cfg.m
  fresh_inc : leafFresh' ≤ leafFresh + 1
  freeTop_le : leafFreeTop' ≤ leafFresh'
  nid_not : nid ∉ used
  card_eq : (insert nid used).card + leafFreeTop' = leafFresh'
  used_lt : ∀ x ∈ insert nid used, x < leafFresh'
  freeL_len : leafFreeL'.length = 2 * cfg.m
  free_nd : (leafFreeL'.take leafFreeTop').Nodup
  free_iff : ∀ j, j ∈ leafFreeL'.take leafFreeTop' ↔ j < leafFresh' ∧ j ∉ insert nid used
  free_zero : ∀ k, leafFreeTop' ≤ k → k < 2 * cfg.m → leafFreeL'.getD k 0 = 0

/-- Specification of `fpAllocLeafProg`. -/
def fpAllocLeafSpec (w : ℕ) :
    Spec (FanPoolCfg × Finset ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (cfg, used, fanFresh, fanFreeTop, leafFresh, leafFreeTop, leafFreeL) args =>
    ⨆ (fpH : ℕ),
      ⌜args = [fpH] ∧ FanPoolWordOk w cfg ∧
        AllocLeafPre cfg used leafFresh leafFreeTop leafFreeL⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop) *
      Assn.list cfg.leafFree leafFreeL
  post := fun (cfg, used, fanFresh, fanFreeTop, leafFresh, _, _) args nid =>
    ⨆ (fpH : ℕ) (leafFresh' : ℕ) (leafFreeTop' : ℕ) (leafFreeL' : List ℕ),
      ⌜args = [fpH] ∧
        AllocLeafPost cfg used leafFresh nid leafFresh' leafFreeTop' leafFreeL'⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh' leafFreeTop') *
      Assn.list cfg.leafFree leafFreeL'

theorem fpAllocLeafProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fpAllocLeafProg) :
    MeetsPriv w p f ((fpAllocLeafSpec w).withCost fun _ _ => 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, used, fanFresh, fanFreeTop, leafFresh, leafFreeTop, leafFreeL⟩ with hW hPre
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have hfree_len := hPre.freeL_len
  sep_step; dsimp [FanPoolCfg.header] at hft; rcases hft.symm with rfl
  sep_step
  · -- `0 < leafFreeTop`: pop from `leafFree`
    have hft_pos : 0 < leafFreeTop := by wr_omega
    have hft_lt : leafFreeTop - 1 < 2 * cfg.m := by have := hPre.freeTop_le; have := hPre.fresh_le; omega
    have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop).set 5 (leafFreeTop - 1) =
        cfg.header fanFresh fanFreeTop leafFresh (leafFreeTop - 1) := by simp [FanPoolCfg.header]
    sep_step; sep_step
    sep_step; sep_step
    rw [hhdr_eq]
    sep_step; sep_step; dsimp [FanPoolCfg.header] at hlf; subst hlf
    sep_step; sep_step; sep_step; sep_step
    set nid := leafFreeL[leafFreeTop - 1]'(by omega) with hnid_def
    have hnid_mem : nid ∈ leafFreeL.take leafFreeTop := by
      rw [List.mem_iff_getElem]
      exact ⟨leafFreeTop - 1, by simp [hfree_len]; omega, by simp [List.getElem_take, hnid_def]⟩
    have ⟨hnid_lt, hnid_not⟩ := (hPre.free_iff nid).mp hnid_mem
    set leafFreeL' := leafFreeL.set (leafFreeTop - 1) 0 with hfl'_def
    have htake_eq : leafFreeL'.take (leafFreeTop - 1) = leafFreeL.take (leafFreeTop - 1) := by
      refine List.ext_getElem (by simp [hfl'_def]) fun i hi _ => ?_
      have hi' : i < leafFreeTop - 1 := by simp [hfl'_def, hfree_len] at hi; omega
      simp [List.getElem_take, hfl'_def, List.getElem_set_ne (by omega : leafFreeTop - 1 ≠ i)]
    have htake_sp : leafFreeL.take leafFreeTop = leafFreeL.take (leafFreeTop - 1) ++ [nid] := by
      conv_lhs => rw [show leafFreeTop = (leafFreeTop - 1) + 1 by omega]
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; rfl
    have hnd_sp : (leafFreeL.take (leafFreeTop - 1)).Nodup ∧ nid ∉ leafFreeL.take (leafFreeTop - 1) := by
      have h := hPre.free_nd; rw [htake_sp, List.nodup_append] at h
      exact ⟨h.1, fun hm => h.2.2 nid hm nid (List.mem_singleton_self _) rfl⟩
    have hpost : AllocLeafPost cfg used leafFresh nid leafFresh (leafFreeTop - 1) leafFreeL' := by
      refine ⟨hnid_lt, hPre.fresh_le, by omega, by have := hPre.freeTop_le; omega, hnid_not,
        by rw [Finset.card_insert_of_notMem hnid_not]; have := hPre.card_eq; omega,
        fun x hx => by rcases Finset.mem_insert.mp hx with rfl | hx'; exact hnid_lt; exact hPre.used_lt x hx',
        by simp [hfl'_def, hfree_len], by rw [htake_eq]; exact hnd_sp.1, ?_, ?_⟩
      · intro j; rw [htake_eq, Finset.mem_insert]; push Not
        constructor
        · intro hj
          have hne : j ≠ nid := fun h => hnd_sp.2 (h ▸ hj)
          have ⟨hlt, hn⟩ := (hPre.free_iff j).mp (by rw [htake_sp]; exact List.mem_append_left _ hj)
          exact ⟨hlt, hne, hn⟩
        · rintro ⟨hlt, hne, hn⟩
          have hm := (hPre.free_iff j).mpr ⟨hlt, hn⟩
          rw [htake_sp, List.mem_append, List.mem_singleton] at hm
          exact hm.resolve_right hne
      · intro k hk1 hk2
        rw [List.getD_eq_getElem _ _ (by simp [hfl'_def]; omega)]
        by_cases hke : k = leafFreeTop - 1
        · subst hke; simp [hfl'_def, List.getElem_set_self]
        · simp only [hfl'_def, List.getElem_set_ne (by omega : leafFreeTop - 1 ≠ k)]
          have := hPre.free_zero k (by omega) hk2; rwa [List.getD_eq_getElem _ _ (by omega)] at this
    sep_step
    simpa [hnid] using hpost
  · -- `leafFreeTop = 0`: bump `leafFresh`
    have hft0 : leafFreeTop = 0 := by wr_omega
    have hfr_lt : leafFresh < 2 * cfg.m := by have := hPre.card_lt; have := hPre.card_eq; omega
    have hfr1_lt : leafFresh + 1 < 2 ^ w := by have := hW.rec_lt; omega
    sep_step
    sep_step; dsimp [FanPoolCfg.header] at hfr; rcases hfr.symm with rfl
    sep_step
    have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop).set 4 (leafFresh + 1) =
        cfg.header fanFresh fanFreeTop (leafFresh + 1) leafFreeTop := by simp [FanPoolCfg.header]
    have hnid_not : leafFresh ∉ used := fun h => by have := hPre.used_lt _ h; omega
    have hpost : AllocLeafPost cfg used leafFresh leafFresh (leafFresh + 1) leafFreeTop leafFreeL := by
      refine ⟨by omega, by omega, le_rfl, by omega, hnid_not,
        by rw [Finset.card_insert_of_notMem hnid_not]; have := hPre.card_eq; omega,
        fun x hx => by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · omega
          · exact Nat.lt_succ_of_lt (hPre.used_lt x hx'),
        hfree_len, hPre.free_nd, ?_, hPre.free_zero⟩
      · intro j; simp only [hft0, List.take_zero, List.not_mem_nil, false_iff]
        rintro ⟨hlt, hnot⟩
        rw [Finset.mem_insert] at hnot; push Not at hnot
        have hm := (hPre.free_iff j).mpr ⟨by omega, hnot.2⟩; simp [hft0] at hm
    rw [hhdr_eq]
    sep_step

/-! ### `fpWriteRecProg`: write 12-word `fanRec` entry -/

/-- Write the 12-word `fanRec[12 * fid .. 12 * fid + 11]` entry for a newly inserted fan. -/
wram_def fpWriteRecProg (fanRec, fid, u, alpha, k, headNode, v0, e0, cLast) {
  base := fanRec + 12 * fid
  mem[base] := 1
  mem[base + 1] := u
  mem[base + 2] := alpha
  mem[base + 3] := k
  mem[base + 4] := headNode
  mem[base + 5] := v0
  mem[base + 6] := e0
  mem[base + 7] := cLast
  mem[base + 8] := 0
  mem[base + 9] := u
  mem[base + 10] := 0
  mem[base + 11] := 0
  return 0
}

def fpWriteRecSpec : Spec (List ℕ) where
  pre := fun fanRecL args =>
    ⨆ (fanRec : ℕ) (fid : ℕ) (u : ℕ) (alpha : ℕ) (k : ℕ) (headNode : ℕ)
      (v0 : ℕ) (e0 : ℕ) (cLast : ℕ),
      ⌜args = [fanRec, fid, u, alpha, k, headNode, v0, e0, cLast] ∧
        12 * fid + 12 ≤ fanRecL.length⌝ *
      Assn.list fanRec fanRecL
  post := fun fanRecL args r =>
    ⨆ (fanRec : ℕ) (fid : ℕ) (u : ℕ) (alpha : ℕ) (k : ℕ) (headNode : ℕ)
      (v0 : ℕ) (e0 : ℕ) (cLast : ℕ) (fanRecL' : List ℕ),
      ⌜args = [fanRec, fid, u, alpha, k, headNode, v0, e0, cLast] ∧ r = 0 ∧
        fanRecL'.length = fanRecL.length ∧
        (∀ f' j, 12 * f' + j < fanRecL.length → j < 12 →
          fanRecL'.getD (12 * f' + j) 0 =
            if f' = fid then [1, u, alpha, k, headNode, v0, e0, cLast, 0, u, 0, 0].getD j 0
            else fanRecL.getD (12 * f' + j) 0)⌝ *
      Assn.list fanRec fanRecL'

private def set12 (xs : List ℕ) (fid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : ℕ) : List ℕ :=
  (((((((((((xs.set (12 * fid) v0).set (12 * fid + 1) v1).set
    (12 * fid + 2) v2).set (12 * fid + 3) v3).set (12 * fid + 4) v4).set
    (12 * fid + 5) v5).set (12 * fid + 6) v6).set (12 * fid + 7) v7).set
    (12 * fid + 8) v8).set (12 * fid + 9) v9).set (12 * fid + 10) v10).set
    (12 * fid + 11) v11

private theorem set12_getD {xs : List ℕ} {fid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 : ℕ}
    (hb : 12 * fid + 12 ≤ xs.length) :
    (set12 xs fid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).length = xs.length ∧
    ∀ f' j, 12 * f' + j < xs.length → j < 12 →
      (set12 xs fid v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11).getD (12 * f' + j) 0 =
        if f' = fid then [v0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11].getD j 0
        else xs.getD (12 * f' + j) 0 := by
  unfold set12
  refine ⟨by simp, fun f' j hfj hj => ?_⟩
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  by_cases hf : f' = fid
  · subst hf; simp only [↓reduceIte]
    interval_cases j <;> simp [List.getElem_set_self, List.getElem_set_ne,
      show 12 * f' + 0 = 12 * f' by omega]
  · simp only [hf, ↓reduceIte, List.getD_eq_getElem _ _ hfj]
    have h0 : 12 * fid ≠ 12 * f' + j := by omega
    have h1 : 12 * fid + 1 ≠ 12 * f' + j := by omega
    have h2 : 12 * fid + 2 ≠ 12 * f' + j := by omega
    have h3 : 12 * fid + 3 ≠ 12 * f' + j := by omega
    have h4 : 12 * fid + 4 ≠ 12 * f' + j := by omega
    have h5 : 12 * fid + 5 ≠ 12 * f' + j := by omega
    have h6 : 12 * fid + 6 ≠ 12 * f' + j := by omega
    have h7 : 12 * fid + 7 ≠ 12 * f' + j := by omega
    have h8 : 12 * fid + 8 ≠ 12 * f' + j := by omega
    have h9 : 12 * fid + 9 ≠ 12 * f' + j := by omega
    have h10 : 12 * fid + 10 ≠ 12 * f' + j := by omega
    have h11 : 12 * fid + 11 ≠ 12 * f' + j := by omega
    simp [List.getElem_set_ne, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]

theorem fpWriteRecProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 12 < 2 ^ w)
    (hp : p.procs[f]? = some fpWriteRecProg) :
    MeetsPriv w p f (fpWriteRecSpec.withCost fun _ _ => 115) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter fanRecL with hbound
  sep_words
  sep_step; subst hbase
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have ⟨hlen, heq⟩ := set12_getD (xs := fanRecL) (fid := fid)
    (v0 := 1) (v1 := u) (v2 := alpha) (v3 := k)
    (v4 := headNode) (v5 := v0) (v6 := e0) (v7 := cLast) (v8 := 0) (v9 := u) (v10 := 0) (v11 := 0)
    hbound
  change _ = _ at hlen
  dsimp only [set12] at hlen heq
  sep_step

end Vizing.Sec7Prog
