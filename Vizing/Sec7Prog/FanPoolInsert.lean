module

public import Vizing.Sec7Prog.FanPoolAlloc

/-!
# `FanPool` Insertion (`Vizing/Sec7Prog/FanPoolInsert.lean`)

Implements and verifies `O(|F| + 1)` fan insertion into `FanPool` (`fanPoolInsertProg`, using
the allocators and record writer from `FanPoolAlloc.lean` plus the leaf-insertion loop
`fpInsertLeavesProg`).

All multi-field loop/subroutine invariants are bundled as `structure`s (`InsertLeavesPre`,
`InsertLeavesInv`) so `sep_step` keeps its context compact and fast.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM
open scoped WordRAM.Sep

/-! ### `fpInsertLeavesProg`: allocate and link `k` leaf nodes, populating `vFanId`/`vFanPos` -/

/-- Allocate `k` leaf nodes from `FanPool`, populate their `(v, e, c, next)` records in
`leafPool` (iterating `i = k - 1` down to `0` so the list is in order `0 .. k - 1`), set
`vFanId[v_i] := fid + 1` and `vFanPos[v_i] := i + 1`, and return `headNode = node_0 + 1`. -/
wram_def fpInsertLeavesProg (fAllocLeaf : ℕ) (fpH, fid, k, vBuf, eBuf, cBuf) {
  lp := mem[fpH + 8]
  vid := mem[fpH + 11]
  vpos := mem[fpH + 12]
  head := 0
  for t in 0 .. k {
    i := k - 1 - t
    nid := fAllocLeaf(fpH)
    vi := mem[vBuf + i]
    ei := mem[eBuf + i]
    ci := mem[cBuf + i]
    base := lp + 4 * nid
    mem[base] := vi
    mem[base + 1] := ei
    mem[base + 2] := ci
    mem[base + 3] := head
    mem[vid + vi] := fid + 1
    mem[vpos + vi] := i + 1
    head := nid + 1
  }
  return head
}

/-- Bundled pure precondition for `fpInsertLeavesProg`. -/
structure InsertLeavesPre (cfg : FanPoolCfg) (F : VizingFan ℕ ℕ) (fid : ℕ)
    (oldUsed : Finset ℕ) (leafFresh leafFreeTop : ℕ)
    (leafPool0 leafFree0 vFanId0 vFanPos0 vsL esL csL : List ℕ) : Prop where
  valid : FanPoolValidFan cfg F
  fid_lt : fid < cfg.m
  cap : oldUsed.card + F.leaves.length ≤ 2 * cfg.m
  card_eq : oldUsed.card + leafFreeTop = leafFresh
  fresh_le : leafFresh ≤ 2 * cfg.m
  freeTop_le : leafFreeTop ≤ leafFresh
  used_lt : ∀ x ∈ oldUsed, x < leafFresh
  free_len : leafFree0.length = 2 * cfg.m
  free_nd : (leafFree0.take leafFreeTop).Nodup
  free_iff : ∀ j, j ∈ leafFree0.take leafFreeTop ↔ j < leafFresh ∧ j ∉ oldUsed
  free_zero : ∀ j, leafFreeTop ≤ j → j < 2 * cfg.m → leafFree0.getD j 0 = 0
  pool_len : leafPool0.length = 8 * cfg.m
  vid_len : vFanId0.length = cfg.n
  vpos_len : vFanPos0.length = cfg.n
  vs_len : F.leaves.length ≤ vsL.length
  es_len : F.leaves.length ≤ esL.length
  cs_len : F.leaves.length ≤ csL.length
  buf_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
    vsL.getD i 0 = F.leaves[i].vertex ∧
    esL.getD i 0 = F.leaves[i].edge ∧
    csL.getD i 0 = F.leaves[i].color

/-- Loop-body pure invariant for `fpInsertLeavesProg` after inserting the last `t` leaves of `F`
(indices `k - t, …, k - 1`), with newly allocated node list `built` (`built.length = t`). -/
structure InsertLeavesInv (cfg : FanPoolCfg) (F : VizingFan ℕ ℕ) (fid : ℕ)
    (oldUsed : Finset ℕ) (leafPool0 vFanId0 vFanPos0 : List ℕ)
    (t leafFresh leafFreeTop : ℕ) (leafPoolL leafFreeL vFanIdL vFanPosL built : List ℕ) : Prop where
  t_le : t ≤ F.leaves.length
  built_len : built.length = t
  built_nd : built.Nodup
  built_disj : ∀ x ∈ built, x ∉ oldUsed
  fresh_le : leafFresh ≤ 2 * cfg.m
  freeTop_le : leafFreeTop ≤ leafFresh
  card_eq : (oldUsed ∪ built.toFinset).card + leafFreeTop = leafFresh
  used_lt : ∀ x ∈ oldUsed ∪ built.toFinset, x < leafFresh
  free_len : leafFreeL.length = 2 * cfg.m
  free_nd : (leafFreeL.take leafFreeTop).Nodup
  free_iff : ∀ j, j ∈ leafFreeL.take leafFreeTop ↔ j < leafFresh ∧ j ∉ oldUsed ∪ built.toFinset
  free_zero : ∀ j, leafFreeTop ≤ j → j < 2 * cfg.m → leafFreeL.getD j 0 = 0
  pool_len : leafPoolL.length = 8 * cfg.m
  pool_live : ∀ (idx : ℕ) (hidx : idx < t),
    let nid := built[idx]'(by rw [built_len]; exact hidx)
    let lf := F.leaves[F.leaves.length - t + idx]'(by omega)
    leafPoolL.getD (4 * nid) 0 = lf.vertex ∧
    leafPoolL.getD (4 * nid + 1) 0 = lf.edge ∧
    leafPoolL.getD (4 * nid + 2) 0 = lf.color ∧
    leafPoolL.getD (4 * nid + 3) 0 =
      if idx + 1 < t then built.getD (idx + 1) 0 + 1 else 0
  pool_other : ∀ nid < 2 * cfg.m, nid ∉ built → ∀ j < 4,
    leafPoolL.getD (4 * nid + j) 0 = leafPool0.getD (4 * nid + j) 0
  vid_len : vFanIdL.length = cfg.n
  vpos_len : vFanPosL.length = cfg.n
  vFan_in : ∀ (q : ℕ) (hq : q < F.leaves.length), F.leaves.length - t ≤ q →
    vFanIdL.getD F.leaves[q].vertex 0 = fid + 1 ∧
    vFanPosL.getD F.leaves[q].vertex 0 = q + 1
  vFan_out : ∀ x < cfg.n, (∀ (q : ℕ) (hq : q < F.leaves.length), F.leaves.length - t ≤ q →
      x ≠ F.leaves[q].vertex) →
    vFanIdL.getD x 0 = vFanId0.getD x 0 ∧ vFanPosL.getD x 0 = vFanPos0.getD x 0

/-- Specification of `fpInsertLeavesProg`. -/
def fpInsertLeavesSpec (w : ℕ) :
    Spec (FanPoolCfg × VizingFan ℕ ℕ × Finset ℕ × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, F, oldUsed, fanFresh, fanFreeTop, leafFresh, leafFreeTop,
      leafPool0, leafFree0, vFanId0, vFanPos0, vsL, esL, csL) args =>
    ⨆ (fpH : ℕ) (fid : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [fpH, fid, F.leaves.length, vBuf, eBuf, cBuf] ∧
        FanPoolWordOk w cfg ∧
        InsertLeavesPre cfg F fid oldUsed leafFresh leafFreeTop
          leafPool0 leafFree0 vFanId0 vFanPos0 vsL esL csL⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop) *
      Assn.list cfg.leafPool leafPool0 * Assn.list cfg.leafFree leafFree0 *
      Assn.list cfg.vFanId vFanId0 * Assn.list cfg.vFanPos vFanPos0 *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cfg, F, oldUsed, fanFresh, fanFreeTop, leafFresh, _,
      leafPool0, _, vFanId0, vFanPos0, vsL, esL, csL) args head =>
    ⨆ (fpH : ℕ) (fid : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (leafFresh' : ℕ) (leafFreeTop' : ℕ)
      (leafPoolL' : List ℕ) (leafFreeL' : List ℕ) (vFanIdL' : List ℕ) (vFanPosL' : List ℕ),
      ⌜args = [fpH, fid, F.leaves.length, vBuf, eBuf, cBuf] ∧
        leafFresh' ≤ leafFresh + F.leaves.length ∧
        ∃ built : List ℕ,
          head = built.headD 0 + 1 ∧
          InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
            F.leaves.length leafFresh' leafFreeTop' leafPoolL' leafFreeL' vFanIdL' vFanPosL' built⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh' leafFreeTop') *
      Assn.list cfg.leafPool leafPoolL' * Assn.list cfg.leafFree leafFreeL' *
      Assn.list cfg.vFanId vFanIdL' * Assn.list cfg.vFanPos vFanPosL' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL

private theorem insertLeavesInv_step {cfg : FanPoolCfg} {F : VizingFan ℕ ℕ} {fid : ℕ}
    {oldUsed : Finset ℕ} {leafPool0 vFanId0 vFanPos0 : List ℕ}
    {t lfCur lftCur lf' lft' nid headC : ℕ}
    {lpCur lfLCur vidCur vposCur lfL' built : List ℕ}
    (hFV : FanPoolValidFan cfg F)
    (hinv : InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
      t lfCur lftCur lpCur lfLCur vidCur vposCur built)
    (ht : t < F.leaves.length)
    (hhead : headC = match built.head? with | none => 0 | some nd => nd + 1)
    (hPost : AllocLeafPost cfg (oldUsed ∪ built.toFinset) lfCur nid lf' lft' lfL') :
    let i := F.leaves.length - 1 - t
    let lf := F.leaves[i]'(by omega)
    let lp' := (((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
      (4 * nid + 2) lf.color).set (4 * nid + 3) headC
    let vid' := vidCur.set lf.vertex (fid + 1)
    let vpos' := vposCur.set lf.vertex (i + 1)
    InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
      (t + 1) lf' lft' lp' lfL' vid' vpos' (nid :: built) := by
  have hnid_not_old : nid ∉ oldUsed := fun h => hPost.nid_not (Finset.mem_union_left _ h)
  have hnid_not_b : nid ∉ built :=
    fun h => hPost.nid_not (Finset.mem_union_right _ (List.mem_toFinset.mpr h))
  have hunion_eq : oldUsed ∪ (nid :: built).toFinset = insert nid (oldUsed ∪ built.toFinset) := by
    ext x; simp
  set i := F.leaves.length - 1 - t
  have hi_lt : i < F.leaves.length := by omega
  set lf := F.leaves[i]'hi_lt
  have hlf_v_lt : lf.vertex < cfg.n :=
    hFV.2.2.1 lf.vertex (by
      rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
        (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨lf, List.getElem_mem hi_lt, rfl⟩))
  have h4nid_lt : 4 * nid + 3 < lpCur.length := by
    have := hinv.pool_len; have := hPost.nid_lt; have := hPost.fresh_le; omega
  have hblen := hinv.built_len
  refine
    { t_le := by omega
      built_len := by simp [hblen]
      built_nd := List.nodup_cons.mpr ⟨hnid_not_b, hinv.built_nd⟩
      built_disj := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hnid_not_old
        · exact hinv.built_disj x hx'
      fresh_le := hPost.fresh_le
      freeTop_le := hPost.freeTop_le
      card_eq := by rw [hunion_eq]; exact hPost.card_eq
      used_lt := by rw [hunion_eq]; exact hPost.used_lt
      free_len := hPost.freeL_len
      free_nd := hPost.free_nd
      free_iff := fun j => by rw [hunion_eq]; exact hPost.free_iff j
      free_zero := hPost.free_zero
      pool_len := by simp [hinv.pool_len]
      pool_live := ?_
      pool_other := ?_
      vid_len := by simp [hinv.vid_len]
      vpos_len := by simp [hinv.vpos_len]
      vFan_in := ?_
      vFan_out := ?_ }
  · intro idx hidx
    cases idx with
    | zero =>
      have hk0 : F.leaves.length - (t + 1) + 0 = i := by omega
      simp only [List.getElem_cons_zero, hk0]
      have hg0 : ((((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
          (4 * nid + 2) lf.color).set (4 * nid + 3) headC).getD (4 * nid) 0 = lf.vertex := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp [List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nid),
              List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nid),
              List.getElem_set_ne (by omega : 4 * nid + 1 ≠ 4 * nid), List.getElem_set_self]
      have hg1 : ((((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
          (4 * nid + 2) lf.color).set (4 * nid + 3) headC).getD (4 * nid + 1) 0 = lf.edge := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp [List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nid + 1),
              List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nid + 1), List.getElem_set_self]
      have hg2 : ((((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
          (4 * nid + 2) lf.color).set (4 * nid + 3) headC).getD (4 * nid + 2) 0 = lf.color := by
        rw [List.getD_eq_getElem _ _ (by simp; omega)]
        simp [List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nid + 2), List.getElem_set_self]
      have hg3 : ((((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
          (4 * nid + 2) lf.color).set (4 * nid + 3) headC).getD (4 * nid + 3) 0 = headC := by
        rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_set_self]
      refine ⟨hg0, hg1, hg2, ?_⟩
      rw [hg3, hhead]
      cases hb : built with
      | nil => simp [hb] at hblen; subst hblen; simp
      | cons a rest => simp [hb] at hblen; simp [← hblen]
    | succ r =>
      have hr_lt : r < t := by omega
      have hkr : F.leaves.length - (t + 1) + (r + 1) = F.leaves.length - t + r := by omega
      simp only [List.getElem_cons_succ, hkr]
      set nd := built[r]'(by omega)
      have hnd_ne : nd ≠ nid := fun h => hnid_not_b (h ▸ List.getElem_mem (by omega))
      have hnd_lt : nd < 2 * cfg.m := lt_of_lt_of_le (hPost.used_lt nd (Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.getElem_mem (by omega))))))
        hPost.fresh_le
      have hpres : ∀ j < 4,
          ((((lpCur.set (4 * nid) lf.vertex).set (4 * nid + 1) lf.edge).set
            (4 * nid + 2) lf.color).set (4 * nid + 3) headC).getD (4 * nd + j) 0 =
          lpCur.getD (4 * nd + j) 0 := by
        intro j hj
        rw [List.getD_eq_getElem _ _ (by simp [hinv.pool_len]; omega),
            List.getD_eq_getElem _ _ (by rw [hinv.pool_len]; omega)]
        simp [List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nd + j),
              List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nd + j),
              List.getElem_set_ne (by omega : 4 * nid + 1 ≠ 4 * nd + j),
              List.getElem_set_ne (by omega : 4 * nid ≠ 4 * nd + j)]
      have hprev := hinv.pool_live r hr_lt
      refine ⟨(hpres 0 (by omega)).trans hprev.1, (hpres 1 (by omega)).trans hprev.2.1,
        (hpres 2 (by omega)).trans hprev.2.2.1, ?_⟩
      rw [hpres 3 (by omega), hprev.2.2.2]
      by_cases hr1 : r + 1 < t
      · simp only [hr1, show r + 1 + 1 < t + 1 by omega, ↓reduceIte]; rfl
      · simp only [hr1, show ¬ (r + 1 + 1 < t + 1) by omega, ↓reduceIte]
  · intro nd hnd hnd_not j hj
    have hne : nd ≠ nid := fun h => hnd_not (h ▸ List.mem_cons_self ..)
    have hnotb : nd ∉ built := fun h => hnd_not (List.mem_cons_of_mem _ h)
    rw [List.getD_eq_getElem _ _ (by simp [hinv.pool_len]; omega)]
    simp only [List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nd + j),
               List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nd + j),
               List.getElem_set_ne (by omega : 4 * nid + 1 ≠ 4 * nd + j),
               List.getElem_set_ne (by omega : 4 * nid ≠ 4 * nd + j)]
    rw [← List.getD_eq_getElem lpCur 0 (by rw [hinv.pool_len]; omega)]
    exact hinv.pool_other nd hnd hnotb j hj
  · intro q hq hq_ge
    have hq_v_lt : F.leaves[q].vertex < cfg.n :=
      hFV.2.2.1 F.leaves[q].vertex (by
        rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩))
    by_cases hqi : q = i
    · subst hqi
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vid_len]; omega), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vpos_len]; omega), List.getElem_set_self]
    · have hneq_v : F.leaves[q].vertex ≠ lf.vertex := by
        intro heq
        have hndL : F.leafVertices.Nodup := (List.nodup_cons.mp hFV.2.1).2
        have hinj := List.nodup_iff_injective_getElem.mp hndL
        have hfin := hinj (a₁ := ⟨q, by simpa [VizingFan.leafVertices] using hq⟩)
          (a₂ := ⟨i, by simpa [VizingFan.leafVertices] using hi_lt⟩)
          (by simpa [VizingFan.leafVertices, lf] using heq)
        exact hqi (by simpa using congrArg Fin.val hfin)
      have hprev := hinv.vFan_in q hq (by omega)
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vid_len]; omega),
            List.getElem_set_ne (Ne.symm hneq_v),
            ← List.getD_eq_getElem vidCur 0 (by rw [hinv.vid_len]; omega)]
        exact hprev.1
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vpos_len]; omega),
            List.getElem_set_ne (Ne.symm hneq_v),
            ← List.getD_eq_getElem vposCur 0 (by rw [hinv.vpos_len]; omega)]
        exact hprev.2
  · intro x hx hne_all
    have hne_i : x ≠ lf.vertex := hne_all i hi_lt (by omega)
    have hprev := hinv.vFan_out x hx fun q hq hqg => hne_all q hq (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hinv.vid_len]; omega),
          List.getElem_set_ne (Ne.symm hne_i),
          ← List.getD_eq_getElem vidCur 0 (by rw [hinv.vid_len]; omega)]
      exact hprev.1
    · rw [List.getD_eq_getElem _ _ (by simp [hinv.vpos_len]; omega),
          List.getElem_set_ne (Ne.symm hne_i),
          ← List.getD_eq_getElem vposCur 0 (by rw [hinv.vpos_len]; omega)]
      exact hprev.2

theorem fpInsertLeavesProg_meetsPriv {w : ℕ} {p : Program} {f fAllocLeaf : ℕ}
    (hp : p.procs[f]? = some (fpInsertLeavesProg fAllocLeaf))
    (hAllocLeaf : MeetsPriv w p fAllocLeaf ((fpAllocLeafSpec w).withCost fun _ _ => 75)) :
    MeetsPriv w p f ((fpInsertLeavesSpec w).withCost fun x _ =>
      195 * x.2.1.leaves.length + 60) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hAllocLeaf' := hAllocLeaf isPriv
  sep_enter ⟨cfg, F, oldUsed, fanFresh, fanFreeTop, leafFresh, leafFreeTop,
      leafPool0, leafFree0, vFanId0, vFanPos0, vsL, esL, csL⟩ with hW hPre
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h1_lt : 1 < 2 ^ w := by omega
  have hF_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hPre.valid.1
  sep_step; dsimp [FanPoolCfg.header] at hlp; subst hlp
  sep_step; dsimp [FanPoolCfg.header] at hvid; subst hvid
  sep_step; dsimp [FanPoolCfg.header] at hvpos; subst hvpos
  sep_step
  have hinit_inv : InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
      0 leafFresh leafFreeTop leafPool0 leafFree0 vFanId0 vFanPos0 [] :=
    { t_le := Nat.zero_le _
      built_len := rfl
      built_nd := List.nodup_nil
      built_disj := fun _ h => by simp at h
      fresh_le := hPre.fresh_le
      freeTop_le := hPre.freeTop_le
      card_eq := by simpa using hPre.card_eq
      used_lt := by simpa using hPre.used_lt
      free_len := hPre.free_len
      free_nd := hPre.free_nd
      free_iff := by simpa using hPre.free_iff
      free_zero := hPre.free_zero
      pool_len := hPre.pool_len
      pool_live := fun _ h => by omega
      pool_other := fun _ _ _ _ _ => rfl
      vid_len := hPre.vid_len
      vpos_len := hPre.vpos_len
      vFan_in := fun _ hq hge => by omega
      vFan_out := fun _ _ _ => ⟨rfl, rfl⟩ }
  have hinit_ex : ∃ built : List ℕ,
      (0 : ℕ) = (match built.head? with | none => 0 | some nd => nd + 1) ∧
      InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
        0 leafFresh leafFreeTop leafPool0 leafFree0 vFanId0 vFanPos0 built :=
    ⟨[], rfl, hinit_inv⟩
  sep_for (fun t (st : ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[fpH, fid, F.leaves.length, vBuf, eBuf, cBuf, cfg.leafPool, cfg.vFanId, cfg.vFanPos,
        st.1, t, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2.2.2],
      (),
      st.2.1 ≤ leafFresh + t ∧
        ∃ built : List ℕ,
          st.1 = (match built.head? with | none => 0 | some nd => nd + 1) ∧
          InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
            t st.2.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 st.2.2.2.2.2.2.1 built,
      180 * (F.leaves.length - t) + 12,
      [Assn.list fpH (cfg.header fanFresh fanFreeTop st.2.1 st.2.2.1),
       Assn.list cfg.leafPool st.2.2.2.1, Assn.list cfg.leafFree st.2.2.2.2.1,
       Assn.list cfg.vFanId st.2.2.2.2.2.1, Assn.list cfg.vFanPos st.2.2.2.2.2.2.1,
       Assn.list vBuf vsL, Assn.list eBuf esL, Assn.list cBuf csL]⟩)
    with ⟨headC, lfCur, lftCur, lpCur, lfLCur, vidCur, vposCur,
      iTmp, nidTmp, viTmp, eiTmp, ciTmp, baseTmp⟩
  · -- Loop body: `t < F.leaves.length`
    have hlf_bound : lfCur ≤ leafFresh + t := by assumption
    have hex_inv : ∃ built : List ℕ,
        headC = (match built.head? with | none => 0 | some nd => nd + 1) ∧
        InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
          t lfCur lftCur lpCur lfLCur vidCur vposCur built := by assumption
    rcases hex_inv with ⟨built, hhead_eq, hinv_c⟩
    have hused_card : (oldUsed ∪ built.toFinset).card < 2 * cfg.m := by
      have h1 : (oldUsed ∪ built.toFinset).card ≤ oldUsed.card + built.toFinset.card :=
        Finset.card_union_le _ _
      have h2 : built.toFinset.card = t := by
        rw [List.toFinset_card_of_nodup hinv_c.built_nd, hinv_c.built_len]
      have := hPre.cap; omega
    have hAllocPre : AllocLeafPre cfg (oldUsed ∪ built.toFinset) lfCur lftCur lfLCur :=
      ⟨hused_card, hinv_c.card_eq, hinv_c.fresh_le, hinv_c.freeTop_le, hinv_c.used_lt,
       hinv_c.free_len, hinv_c.free_nd, hinv_c.free_iff, hinv_c.free_zero⟩
    set idx := F.leaves.length - 1 - t with hidx_def
    have hi_lt : idx < F.leaves.length := by omega
    have hvs_len := hPre.vs_len; have hes_len := hPre.es_len; have hcs_len := hPre.cs_len
    have hbuf := hPre.buf_eq idx hi_lt
    have hv_eq : vsL[idx]'(by omega) = F.leaves[idx].vertex := by
      have := hbuf.1; rwa [List.getD_eq_getElem vsL 0 (by omega)] at this
    have he_eq : esL[idx]'(by omega) = F.leaves[idx].edge := by
      have := hbuf.2.1; rwa [List.getD_eq_getElem esL 0 (by omega)] at this
    have hc_eq : csL[idx]'(by omega) = F.leaves[idx].color := by
      have := hbuf.2.2; rwa [List.getD_eq_getElem csL 0 (by omega)] at this
    have hvi_lt : F.leaves[idx].vertex < cfg.n :=
      hPre.valid.2.2.1 _ (by
        rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hi_lt, rfl⟩))
    have hfid1_lt : fid + 1 < 2 ^ w := by have := hW.rec_lt; have := hPre.fid_lt; omega
    have hi1_lt : idx + 1 < 2 ^ w := by omega
    have hlp_len := hinv_c.pool_len
    have hvid_len := hinv_c.vid_len
    have hvpos_len := hinv_c.vpos_len
    sep_step; subst hi
    sep_step from (cfg, oldUsed ∪ built.toFinset, fanFresh, fanFreeTop, lfCur, lftCur, lfLCur) with
      hLeafPost
    have hnid_2m : nid < 2 * cfg.m := lt_of_lt_of_le hLeafPost.nid_lt hLeafPost.fresh_le
    have h4nid_lt : 4 * nid + 3 < 2 ^ w := by have := hW.rec_lt; omega
    have hnid1_lt : nid + 1 < 2 ^ w := by have := hW.rec_lt; omega
    have hlf'_bound : leafFresh' ≤ leafFresh + (t + 1) := by have := hLeafPost.fresh_inc; omega
    sep_step; rw [hv_eq] at hvi; subst hvi
    sep_step; rw [he_eq] at hei; subst hei
    sep_step; rw [hc_eq] at hci; subst hci
    sep_step; subst hbase
    sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step
    sep_step
    exact ⟨nid :: built, rfl, insertLeavesInv_step hPre.valid hinv_c hhi hhead_eq hLeafPost⟩
  · -- After loop: `t = F.leaves.length`
    have hex_end : ∃ built : List ℕ,
        headC = (match built.head? with | none => 0 | some nd => nd + 1) ∧
        InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
          F.leaves.length lfCur lftCur lpCur lfLCur vidCur vposCur built := by assumption
    rcases hex_end with ⟨built, hhead_eq, hinv_end⟩
    have hhead_d : headC = built.headD 0 + 1 := by
      cases hb : built with
      | nil => have := hinv_end.built_len; rw [hb] at this; simp at this; omega
      | cons a rest => rw [hhead_eq, hb]; rfl
    have hex_post : ∃ built : List ℕ,
        headC = built.headD 0 + 1 ∧
        InsertLeavesInv cfg F fid oldUsed leafPool0 vFanId0 vFanPos0
          F.leaves.length lfCur lftCur lpCur lfLCur vidCur vposCur built :=
      ⟨built, hhead_d, hinv_end⟩
    sep_step

/-! ### `fanPoolInsertProg`: full `O(|F| + 1)` fan insertion -/

/-- Insert a vertex-disjoint Vizing fan `F` from `(vBuf, eBuf, cBuf)` into `FanPool` and return
its allocated slot ID `fid`. -/
wram_def fanPoolInsertProg (fAllocSlot fInsertLeaves fWriteRec fIdxIns : ℕ)
    (fpH, u, alpha, k, vBuf, eBuf, cBuf) {
  fid := fAllocSlot(fpH)
  head := fInsertLeaves(fpH, fid, k, vBuf, eBuf, cBuf)
  vid := mem[fpH + 11]
  mem[vid + u] := fid + 1
  v0 := mem[vBuf]
  e0 := mem[eBuf]
  cLast := mem[cBuf + (k - 1)]
  rec := mem[fpH + 6]
  d1 := fWriteRec(rec, fid, u, alpha, k, head, v0, e0, cLast)
  af := mem[fpH + 10]
  d2 := fIdxIns(af, fid)
  return fid
}

/-- Specification of `fanPoolInsertProg`: inserts `F` (disjoint from `ℱ`, with `pref F = []`,
`ℱ.card < cfg.m`, and `(∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * cfg.m`) into
`fanPoolDS`, increasing `fanBound` by `1` and `leafBound` by `F.leaves.length`. -/
def fanPoolInsertSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F, vsL, esL, csL) args =>
    ⨆ (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [fpH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf] ∧
        FanPoolValidFan cfg F ∧
        (∀ F' ∈ ℱ, F.VertexDisjoint F') ∧
        ℱ.card < cfg.m ∧
        (∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * cfg.m ∧
        F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          vsL.getD i 0 = F.leaves[i].vertex ∧
          esL.getD i 0 = F.leaves[i].edge ∧
          csL.getD i 0 = F.leaves[i].color)⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F, vsL, esL, csL) args fid =>
    ⨆ (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [fpH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf] ∧
        fid < cfg.m ∧ fanMap fid = none⌝ *
      fanPoolDS w fpH cfg G (insert F ℱ) (Function.update fanMap fid (some F))
        (Function.update pref F []) S (fb + 1) (lb + F.leaves.length) *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL

private theorem fanPoolInv_insert {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ} {F : VizingFan ℕ ℕ} {fid : ℕ}
    {fanFresh' fanFreeTop' leafFresh' leafFreeTop' : ℕ}
    {fanRecL' fanFreeL' leafPoolL' leafFreeL' vFanIdL' vFanPosL' built : List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (hFV : FanPoolValidFan cfg F) (hdisj : ∀ F' ∈ ℱ, F.VertexDisjoint F')
    (hSlot : AllocSlotPost cfg ℱ fanMap fanFresh fid fanFresh' fanFreeTop' fanFreeL')
    (hinsL : InsertLeavesInv cfg F fid
      ((liveFanIds cfg.m fanMap).biUnion fun f' => (nodes f').toFinset)
      leafPoolL vFanIdL vFanPosL F.leaves.length leafFresh' leafFreeTop'
      leafPoolL' leafFreeL' vFanIdL' vFanPosL' built)
    (hrec'_len : fanRecL'.length = 12 * cfg.m)
    (hrec'_eq : ∀ f' j, 12 * f' + j < 12 * cfg.m → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 =
        if f' = fid then
          [1, F.center, F.prime, F.leaves.length, built.headD 0 + 1,
           match F.leaves with | [] => 0 | l :: _ => l.vertex,
           match F.leaves with | [] => 0 | l :: _ => l.edge,
           F.lastColor, 0, F.center, 0, 0].getD j 0
        else fanRecL.getD (12 * f' + j) 0) :
    FanPoolInv cfg G (insert F ℱ) (Function.update fanMap fid (some F))
      (Function.update pref F []) S fanFresh' fanFreeTop' leafFresh' leafFreeTop'
      fanRecL' fanFreeL' leafPoolL' leafFreeL'
      (vFanIdL'.set F.center (fid + 1)) vFanPosL'
      edgeFanL edgeFromVL edgePrevEL edgeNextEL (Function.update nodes fid built) := by
  have hF_not : F ∉ ℱ := fun hm =>
    hdisj F hm F.center (by simp [VizingFan.vertices]) (by simp [VizingFan.vertices])
  have hfid_m : fid < cfg.m := lt_of_lt_of_le hSlot.fid_lt hSlot.fresh_le
  have hcenter_lt : F.center < cfg.n := hFV.2.2.1 F.center (by simp [VizingFan.vertices])
  have hcenter_not_leaf : ∀ (q : ℕ) (hq : q < F.leaves.length), F.center ≠ F.leaves[q].vertex := by
    intro q hq heq
    have hnd := List.nodup_cons.mp hFV.2.1
    apply hnd.1; rw [heq, VizingFan.leafVertices]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩
  let oldUsed : Finset ℕ := (liveFanIds cfg.m fanMap).biUnion fun f' => (nodes f').toFinset
  have hmem_oldUsed : ∀ nid, nid ∈ oldUsed ↔ ∃ f' < cfg.m, nid ∈ nodes f' := by
    intro nid; simp only [oldUsed, Finset.mem_biUnion, mem_liveFanIds, List.mem_toFinset]
    constructor
    · rintro ⟨f', ⟨hf', _⟩, hnf⟩; exact ⟨f', hf', hnf⟩
    · rintro ⟨f', hf', hnf⟩
      cases hm : fanMap f' with
      | none => rw [hI.nodes_none f' hm] at hnf; simp at hnf
      | some F' => exact ⟨f', ⟨hf', F', hm⟩, hnf⟩
  have hF_disj' : FansVertexDisjoint (insert F ℱ) := by
    intro F₁ h1 F₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisj F₂ h2'
    · exact (hdisj F₁ h1').symm
    · exact hI.fans_disj F₁ h1' F₂ h2' hne
  refine
    { edges_eq := hI.edges_eq
      fans_valid := fun F' hF' => by
        rcases Finset.mem_insert.mp hF' with rfl | h'
        · exact hFV
        · exact hI.fans_valid F' h'
      fans_disj := hF_disj'
      fanFresh_le := hSlot.fresh_le
      fanFreeTop_le := hSlot.freeTop_le
      fan_ge_fresh := fun j hj => by
        have hne : j ≠ fid := by have := hSlot.fid_lt; omega
        rw [Function.update_of_ne hne]; exact hSlot.ge_fresh j hj hne
      fan_mem_F := fun j F' hj => by
        by_cases h : j = fid
        · subst h; simp at hj; subst hj; exact Finset.mem_insert_self _ _
        · rw [Function.update_of_ne h] at hj
          exact Finset.mem_insert_of_mem (hI.fan_mem_F j F' hj)
      F_mem_fan := fun F' hF' => by
        rcases Finset.mem_insert.mp hF' with rfl | h'
        · exact ⟨fid, hSlot.fid_lt, by simp⟩
        · obtain ⟨j, hj, hne, hjm⟩ := hSlot.F_mem F' h'
          exact ⟨j, hj, by rw [Function.update_of_ne hne]; exact hjm⟩
      fan_inj := fun j₁ j₂ F' h1 h2 => by
        by_cases hj1 : j₁ = fid <;> by_cases hj2 : j₂ = fid
        · exact hj1.trans hj2.symm
        · subst hj1; simp at h1; subst h1
          rw [Function.update_of_ne hj2] at h2
          exact absurd (hI.fan_mem_F j₂ F h2) hF_not
        · subst hj2; simp at h2; subst h2
          rw [Function.update_of_ne hj1] at h1
          exact absurd (hI.fan_mem_F j₁ F h1) hF_not
        · rw [Function.update_of_ne hj1] at h1; rw [Function.update_of_ne hj2] at h2
          exact hI.fan_inj j₁ j₂ F' h1 h2
      fanFreeL_len := hSlot.freeL_len
      fanFree_nodup := hSlot.free_nd
      fanFree_mem_iff := hSlot.free_iff F
      fanFree_zero := hSlot.free_zero
      leafFresh_le := hinsL.fresh_le
      leafFreeTop_le := hinsL.freeTop_le
      leafFreeL_len := hinsL.free_len
      leafFree_nodup := hinsL.free_nd
      leafFree_zero := hinsL.free_zero
      nodes_none := fun j hj => by
        have hne : j ≠ fid := fun h => by subst h; simp at hj
        rw [Function.update_of_ne hne] at hj ⊢
        exact hI.nodes_none j hj
      nodes_len := fun j F' hj => by
        by_cases h : j = fid
        · subst h; simp at hj ⊢; subst hj; exact hinsL.built_len
        · rw [Function.update_of_ne h] at hj ⊢; exact hI.nodes_len j F' hj
      nodes_lt := fun j hj nid hnid => by
        by_cases h : j = fid
        · subst h; simp at hnid
          exact hinsL.used_lt nid (Finset.mem_union_right _ (List.mem_toFinset.mpr hnid))
        · rw [Function.update_of_ne h] at hnid
          exact hinsL.used_lt nid (Finset.mem_union_left _ ((hmem_oldUsed nid).mpr ⟨j, hj, hnid⟩))
      nodes_nodup := fun j hj => by
        by_cases h : j = fid
        · subst h; simp; exact hinsL.built_nd
        · rw [Function.update_of_ne h]; exact hI.nodes_nodup j hj
      nodes_disj := fun j₁ hj₁ j₂ hj₂ hne nid hn1 hn2 => by
        by_cases h1 : j₁ = fid
        · subst h1; simp at hn1; rw [Function.update_of_ne (Ne.symm hne)] at hn2
          exact hinsL.built_disj nid hn1 ((hmem_oldUsed nid).mpr ⟨j₂, hj₂, hn2⟩)
        · by_cases h2 : j₂ = fid
          · subst h2; simp at hn2; rw [Function.update_of_ne h1] at hn1
            exact hinsL.built_disj nid hn2 ((hmem_oldUsed nid).mpr ⟨j₁, hj₁, hn1⟩)
          · rw [Function.update_of_ne h1] at hn1; rw [Function.update_of_ne h2] at hn2
            exact hI.nodes_disj j₁ hj₁ j₂ hj₂ hne nid hn1 hn2
      leafFree_mem_iff := fun nid => by
        rw [hinsL.free_iff nid, Finset.mem_union, List.mem_toFinset, hmem_oldUsed]
        push Not
        constructor
        · rintro ⟨hlt, hall, hnb⟩; refine ⟨hlt, fun j hj => ?_⟩
          by_cases h : j = fid
          · subst h; simpa using hnb
          · rw [Function.update_of_ne h]; exact hall j hj
        · rintro ⟨hlt, hall⟩
          refine ⟨hlt, fun j hj => ?_, ?_⟩
          · by_cases h : j = fid
            · subst h; rw [hI.nodes_none j hSlot.fid_none]; simp
            · have := hall j hj; rwa [Function.update_of_ne h] at this
          · have := hall fid hfid_m; simpa using this
      leafPoolL_len := hinsL.pool_len
      leafPool_live := fun j hj F' hF' i hi => by
        by_cases h : j = fid
        · subst h; simp at hF' ⊢; subst hF'
          have hli := hinsL.pool_live i hi
          simp only [Nat.sub_self, Nat.zero_add] at hli
          simpa only [List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem (by rw [hinsL.built_len]; exact hi), Option.getD_some] using hli
        · rw [Function.update_of_ne h] at hF' ⊢
          have hnd_not_b : (nodes j).getD i 0 ∉ built := by
            intro hm
            have hnl := hI.nodes_len j F' hF'
            have hmem : (nodes j).getD i 0 ∈ nodes j := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
            exact hinsL.built_disj _ hm ((hmem_oldUsed _).mpr ⟨j, hj, hmem⟩)
          have hnd_lt : (nodes j).getD i 0 < 2 * cfg.m := by
            have hnl := hI.nodes_len j F' hF'
            have hmem : (nodes j).getD i 0 ∈ nodes j := by
              rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
            exact lt_of_lt_of_le (hI.nodes_lt j hj _ hmem) hI.leafFresh_le
          have h0 := hinsL.pool_other _ hnd_lt hnd_not_b
          have hprev := hI.leafPool_live j hj F' hF' i hi
          exact ⟨(h0 0 (by omega)).trans hprev.1, (h0 1 (by omega)).trans hprev.2.1,
            (h0 2 (by omega)).trans hprev.2.2.1, (h0 3 (by omega)).trans hprev.2.2.2⟩
      leafPool_zero := fun nid hnid hall j hj => by
        have hnotb : nid ∉ built := by have := hall fid hfid_m; simpa using this
        rw [hinsL.pool_other nid hnid hnotb j hj]
        refine hI.leafPool_zero nid hnid (fun f' hf' => ?_) j hj
        by_cases h : f' = fid
        · subst h; rw [hI.nodes_none f' hSlot.fid_none]; simp
        · have := hall f' hf'; rwa [Function.update_of_ne h] at this
      fanRecL_len := hrec'_len
      fanRecL_eq := fun f' hf' j hj => by
        rw [hrec'_eq f' j (by omega) hj]
        by_cases h : f' = fid
        · subst h; simp [fanRecWords, pathEnd]; rfl
        · simp only [h, ↓reduceIte, Function.update_of_ne h]
          rw [hI.fanRecL_eq f' hf' j hj]
          cases hm : fanMap f' with
          | none => rfl
          | some F' =>
            have hneF : F' ≠ F := fun heq => hF_not (heq ▸ hI.fan_mem_F f' F' hm)
            simp [Function.update_of_ne hneF]
      vFanIdL_len := by simp [hinsL.vid_len]
      vFanPosL_len := hinsL.vpos_len
      vFan_center := fun j hj F' hF' => by
        by_cases h : j = fid
        · subst h; simp at hF'; subst hF'
          refine ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinsL.vid_len]; omega),
            List.getElem_set_self], ?_⟩
          have hout := (hinsL.vFan_out F.center hcenter_lt fun q hq _ => hcenter_not_leaf q hq).2
          rw [hout]
          exact (hI.vFan_zero F.center hcenter_lt fun F'' hF'' =>
            hdisj F'' hF'' F.center (by simp [VizingFan.vertices])).2
        · rw [Function.update_of_ne h] at hF'
          have hF'm : F' ∈ ℱ := hI.fan_mem_F j F' hF'
          have hF'c_lt : F'.center < cfg.n :=
            (hI.fans_valid F' hF'm).2.2.1 F'.center (by simp [VizingFan.vertices])
          have hne_c : F'.center ≠ F.center := fun heq =>
            hdisj F' hF'm F.center (by simp [VizingFan.vertices])
              (by rw [← heq]; simp [VizingFan.vertices])
          have hne_l : ∀ (q : ℕ) (hq : q < F.leaves.length), F'.center ≠ F.leaves[q].vertex :=
            fun q hq heq => hdisj F' hF'm F.leaves[q].vertex (by
              rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
                (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩))
              (by rw [← heq]; simp [VizingFan.vertices])
          have hout := hinsL.vFan_out F'.center hF'c_lt fun q hq _ => hne_l q hq
          have hprev := hI.vFan_center j hj F' hF'
          refine ⟨?_, hout.2.trans hprev.2⟩
          rw [List.getD_eq_getElem _ _ (by simp [hinsL.vid_len]; omega),
            List.getElem_set_ne (Ne.symm hne_c),
            ← List.getD_eq_getElem vFanIdL' 0 (by rw [hinsL.vid_len]; omega)]
          exact hout.1.trans hprev.1
      vFan_leaf := fun j hj F' hF' q hq => by
        by_cases h : j = fid
        · subst h; simp at hF'; subst hF'
          have hqv_lt : F.leaves[q].vertex < cfg.n :=
            hFV.2.2.1 _ (by
              rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
                (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩))
          have hne_c : F.leaves[q].vertex ≠ F.center := (hcenter_not_leaf q hq).symm
          have hin := hinsL.vFan_in q hq (by omega)
          refine ⟨?_, hin.2⟩
          rw [List.getD_eq_getElem _ _ (by simp [hinsL.vid_len]; omega),
            List.getElem_set_ne (Ne.symm hne_c),
            ← List.getD_eq_getElem vFanIdL' 0 (by rw [hinsL.vid_len]; omega)]
          exact hin.1
        · rw [Function.update_of_ne h] at hF'
          have hF'm : F' ∈ ℱ := hI.fan_mem_F j F' hF'
          have hqv_mem : F'.leaves[q].vertex ∈ F'.vertices := by
            rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
              (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
          have hqv_lt : F'.leaves[q].vertex < cfg.n := (hI.fans_valid F' hF'm).2.2.1 _ hqv_mem
          have hne_c : F'.leaves[q].vertex ≠ F.center := fun heq =>
            hdisj F' hF'm F.center (by simp [VizingFan.vertices]) (heq ▸ hqv_mem)
          have hne_l : ∀ (r : ℕ) (hr : r < F.leaves.length), F'.leaves[q].vertex ≠ F.leaves[r].vertex :=
            fun r hr heq => hdisj F' hF'm F.leaves[r].vertex (by
              rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
                (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩))
              (heq ▸ hqv_mem)
          have hout := hinsL.vFan_out _ hqv_lt fun r hr _ => hne_l r hr
          have hprev := hI.vFan_leaf j hj F' hF' q hq
          refine ⟨?_, hout.2.trans hprev.2⟩
          rw [List.getD_eq_getElem _ _ (by simp [hinsL.vid_len]; omega),
            List.getElem_set_ne (Ne.symm hne_c),
            ← List.getD_eq_getElem vFanIdL' 0 (by rw [hinsL.vid_len]; omega)]
          exact hout.1.trans hprev.1
      vFan_zero := fun x hx hnot => by
        have hne_c : x ≠ F.center := fun heq =>
          hnot F (Finset.mem_insert_self _ _) (by rw [heq]; simp [VizingFan.vertices])
        have hne_l : ∀ (q : ℕ) (hq : q < F.leaves.length), x ≠ F.leaves[q].vertex := fun q hq heq =>
          hnot F (Finset.mem_insert_self _ _) (by
            rw [heq, VizingFan.vertices]; exact List.mem_cons_of_mem _
              (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩))
        have hout := hinsL.vFan_out x hx fun q hq _ => hne_l q hq
        have hprev := hI.vFan_zero x hx fun F' hF' => hnot F' (Finset.mem_insert_of_mem hF')
        refine ⟨?_, hout.2.trans hprev.2⟩
        rw [List.getD_eq_getElem _ _ (by simp [hinsL.vid_len]; omega),
          List.getElem_set_ne (Ne.symm hne_c),
          ← List.getD_eq_getElem vFanIdL' 0 (by rw [hinsL.vid_len]; omega)]
        exact hout.1.trans hprev.1
      S_eq := by
        rw [Finset.biUnion_insert, Function.update_self]
        simp only [List.toFinset_nil, Finset.empty_union]
        rw [hI.S_eq]
        refine Finset.biUnion_congr rfl fun F' hF' => ?_
        have hne : F' ≠ F := fun h => hF_not (h ▸ hF')
        rw [Function.update_of_ne hne]
      pref_edges := fun F' hF' e he => by
        rcases Finset.mem_insert.mp hF' with rfl | h'
        · simp at he
        · have hne : F' ≠ F := fun h => hF_not (h ▸ h')
          rw [Function.update_of_ne hne] at he; exact hI.pref_edges F' h' e he
      pref_nodup := fun F' hF' => by
        rcases Finset.mem_insert.mp hF' with rfl | h'
        · simp
        · have hne : F' ≠ F := fun h => hF_not (h ▸ h')
          rw [Function.update_of_ne hne]; exact hI.pref_nodup F' h'
      pref_walk := fun F' hF' => by
        rcases Finset.mem_insert.mp hF' with rfl | h'
        · simp [walkVerticesFrom]; exact ⟨rfl, fun _ h => by simp at h⟩
        · have hne : F' ≠ F := fun h => hF_not (h ▸ h')
          rw [Function.update_of_ne hne]; exact hI.pref_walk F' h'
      pref_disj := fun F₁ h1 F₂ h2 hne => by
        rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
        rcases Finset.mem_insert.mp h2 with rfl | h2'
        · exact absurd rfl hne
        · simp
        · simp
        · rw [Function.update_of_ne (fun h => by subst h; exact hF_not h1'),
              Function.update_of_ne (fun h => by subst h; exact hF_not h2')]
          exact hI.pref_disj F₁ h1' F₂ h2' hne
      edgeFanL_len := hI.edgeFanL_len
      edgeFromVL_len := hI.edgeFromVL_len
      edgePrevEL_len := hI.edgePrevEL_len
      edgeNextEL_len := hI.edgeNextEL_len
      edge_live := fun j hj F' hF' k hk => by
        by_cases h : j = fid
        · subst h; simp at hF' hk; subst hF'; simp at hk
        · rw [Function.update_of_ne h] at hF'
          have hne : F' ≠ F := fun heq => hF_not (heq ▸ hI.fan_mem_F j F' hF')
          simp only [Function.update_of_ne hne] at hk ⊢
          exact hI.edge_live j hj F' hF' k hk
      edge_zero := hI.edge_zero }

theorem fanPoolInsertProg_meetsPriv {w : ℕ} {p : Program}
    {f fAllocSlot fInsertLeaves fWriteRec fIdxIns : ℕ}
    (hp : p.procs[f]? = some (fanPoolInsertProg fAllocSlot fInsertLeaves fWriteRec fIdxIns))
    (hAllocSlot : MeetsPriv w p fAllocSlot ((fpAllocSlotSpec w).withCost fun _ _ => 75))
    (hInsertLeaves : MeetsPriv w p fInsertLeaves
      ((fpInsertLeavesSpec w).withCost fun x _ => 195 * x.2.1.leaves.length + 60))
    (hWriteRec : MeetsPriv w p fWriteRec (fpWriteRecSpec.withCost fun _ _ => 115))
    (hIdxIns : MeetsPriv w p fIdxIns (idxSetInsertSpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((fanPoolInsertSpec w).withCost fun x _ =>
      195 * x.2.2.2.2.2.2.2.2.1.leaves.length + 470) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hAllocSlot' := hAllocSlot isPriv
  have hInsertLeaves' := hInsertLeaves isPriv
  have hWriteRec' := hWriteRec isPriv
  have hIdxIns' := hIdxIns isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F, vsL, esL, csL⟩ with
    hFV hdisj hcard_lt hsum_le hvs_len hes_len hcs_len hbuf_eq
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h1_lt : 1 < 2 ^ w := by omega
  have hF_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hFV.1
  have hSlotPre : AllocSlotPre cfg ℱ fanMap fanFresh fanFreeTop fanFreeL :=
    ⟨hcard_lt, hI.card_add_fanFreeTop, hI.fanFresh_le, hI.fanFreeTop_le,
     hI.fan_ge_fresh, hI.F_mem_fan, hI.fanFreeL_len, hI.fanFree_nodup,
     hI.fanFree_mem_iff, hI.fanFree_zero⟩
  sep_step from (cfg, ℱ, fanMap, fanFresh, fanFreeTop, leafFresh, leafFreeTop, fanFreeL) with
    hSlotPost
  have hfid_m : fid < cfg.m := lt_of_lt_of_le hSlotPost.fid_lt hSlotPost.fresh_le
  have hfid_none := hSlotPost.fid_none
  let oldUsed : Finset ℕ := (liveFanIds cfg.m fanMap).biUnion fun f' => (nodes f').toFinset
  have hold_card : oldUsed.card = ∑ F' ∈ ℱ, F'.leaves.length := by
    rw [Finset.card_biUnion]
    · have h1 : ∑ f' ∈ liveFanIds cfg.m fanMap, (nodes f').toFinset.card =
          ∑ f' ∈ liveFanIds cfg.m fanMap, ((fanMap f').getD ⟨0, 0, []⟩).leaves.length := by
        refine Finset.sum_congr rfl fun f' hf' => ?_
        obtain ⟨hlt, F', hF'⟩ := mem_liveFanIds.mp hf'
        rw [List.toFinset_card_of_nodup (hI.nodes_nodup f' hlt), hI.nodes_len f' F' hF', hF']; rfl
      rw [h1]
      refine Finset.sum_bij (fun f' _ => (fanMap f').getD ⟨0, 0, []⟩) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro f' hf'; obtain ⟨_, F', hF'⟩ := mem_liveFanIds.mp hf'
        simpa [hF'] using hI.fan_mem_F f' F' hF'
      · intro f1 h1 f2 h2 heq
        obtain ⟨_, F1, hF1⟩ := mem_liveFanIds.mp h1; obtain ⟨_, F2, hF2⟩ := mem_liveFanIds.mp h2
        simp only [hF1, hF2, Option.getD_some] at heq; subst heq; exact hI.fan_inj f1 f2 F1 hF1 hF2
      · intro F' hF'; obtain ⟨f', hf', hm⟩ := hI.F_mem_fan F' hF'
        exact ⟨f', mem_liveFanIds.mpr ⟨lt_of_lt_of_le hf' hI.fanFresh_le, F', hm⟩, by simp [hm]⟩
    · intro f1 h1 f2 h2 hne; rw [Function.onFun, Finset.disjoint_left]
      intro nd hn1 hn2
      exact hI.nodes_disj f1 (mem_liveFanIds.mp h1).1 f2 (mem_liveFanIds.mp h2).1 hne
        nd (List.mem_toFinset.mp hn1) (List.mem_toFinset.mp hn2)
  have hold_lt : ∀ x ∈ oldUsed, x < leafFresh := by
    intro x hx; obtain ⟨f', hf', hxf⟩ := Finset.mem_biUnion.mp hx
    exact hI.nodes_lt f' (mem_liveFanIds.mp hf').1 x (List.mem_toFinset.mp hxf)
  have hlf_iff_old : ∀ j, j ∈ leafFreeL.take leafFreeTop ↔ j < leafFresh ∧ j ∉ oldUsed := by
    intro j; rw [hI.leafFree_mem_iff j]
    constructor
    · rintro ⟨hlt, hall⟩; refine ⟨hlt, fun hm => ?_⟩
      obtain ⟨f', hf', hjf⟩ := Finset.mem_biUnion.mp hm
      exact hall f' (mem_liveFanIds.mp hf').1 (List.mem_toFinset.mp hjf)
    · rintro ⟨hlt, hnot⟩; refine ⟨hlt, fun f' hf' hjf => hnot ?_⟩
      cases hm : fanMap f' with
      | none => rw [hI.nodes_none f' hm] at hjf; simp at hjf
      | some F' =>
        exact Finset.mem_biUnion.mpr ⟨f', mem_liveFanIds.mpr ⟨hf', F', hm⟩, List.mem_toFinset.mpr hjf⟩
  have hInsPre : InsertLeavesPre cfg F fid oldUsed leafFresh leafFreeTop
      leafPoolL leafFreeL vFanIdL vFanPosL vsL esL csL :=
    ⟨hFV, hfid_m, by rw [hold_card]; exact hsum_le,
     by rw [hold_card]; exact hI.sum_leaves_add_leafFreeTop,
     hI.leafFresh_le, hI.leafFreeTop_le, hold_lt, hI.leafFreeL_len, hI.leafFree_nodup,
     hlf_iff_old, hI.leafFree_zero, hI.leafPoolL_len, hI.vFanIdL_len, hI.vFanPosL_len,
     hvs_len, hes_len, hcs_len, hbuf_eq⟩
  sep_step from (cfg, F, oldUsed, fanFresh', fanFreeTop', leafFresh, leafFreeTop,
      leafPoolL, leafFreeL, vFanIdL, vFanPosL, vsL, esL, csL)
  have hlf'_inc : leafFresh' ≤ leafFresh + F.leaves.length := by assumption
  have hex_ins : ∃ built : List ℕ,
      head = built.headD 0 + 1 ∧
      InsertLeavesInv cfg F fid oldUsed leafPoolL vFanIdL vFanPosL
        F.leaves.length leafFresh' leafFreeTop' leafPoolL' leafFreeL' vFanIdL' vFanPosL' built := by
    assumption
  rcases hex_ins with ⟨built, hhead_d, hinsL⟩
  have hvid'_len : vFanIdL'.length = cfg.n := hinsL.vid_len
  have hcenter_lt : F.center < cfg.n := hFV.2.2.1 F.center (by simp [VizingFan.vertices])
  have hfid1_lt : fid + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hrec_len := hI.fanRecL_len
  have hrec_bound : 12 * fid + 12 ≤ fanRecL.length := by omega
  have hv0_eq : vsL[0]'(by omega) = match F.leaves with | [] => 0 | l :: _ => l.vertex := by
    cases hl : F.leaves with
    | nil => exact absurd hl hFV.1
    | cons l rest =>
      have := (hbuf_eq 0 hF_pos).1
      rw [List.getD_eq_getElem vsL 0 (by omega)] at this
      simpa [hl] using this
  have he0_eq : esL[0]'(by omega) = match F.leaves with | [] => 0 | l :: _ => l.edge := by
    cases hl : F.leaves with
    | nil => exact absurd hl hFV.1
    | cons l rest =>
      have := (hbuf_eq 0 hF_pos).2.1
      rw [List.getD_eq_getElem esL 0 (by omega)] at this
      simpa [hl] using this
  have hclast_eq : csL[F.leaves.length - 1]'(by omega) = F.lastColor := by
    have := (hbuf_eq (F.leaves.length - 1) (by omega)).2.2
    rw [List.getD_eq_getElem csL 0 (by omega)] at this
    rw [this, F.lastColor_eq_getElem hFV.1]
  sep_step; dsimp [FanPoolCfg.header] at hvid; subst hvid
  sep_step
  sep_step; rw [hv0_eq]
  sep_step; rw [he0_eq]
  sep_step; rw [hclast_eq] at hcLast; subst hcLast
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  rw [hhead_d]
  sep_step from fanRecL
  have hrec'_len : fanRecL'.length = fanRecL.length := by assumption
  have hrec'_eq : ∀ f' j, 12 * f' + j < fanRecL.length → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 =
        if f' = fid then
          [1, F.center, F.prime, F.leaves.length, built.headD 0 + 1,
           match F.leaves with | [] => 0 | l :: _ => l.vertex,
           match F.leaves with | [] => 0 | l :: _ => l.edge,
           F.lastColor, 0, F.center, 0, 0].getD j 0
        else fanRecL.getD (12 * f' + j) 0 := by assumption
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap)
  have hlive_eq : insert fid (liveFanIds cfg.m fanMap) =
      liveFanIds cfg.m (Function.update fanMap fid (some F)) := by
    ext j; simp only [Finset.mem_insert, mem_liveFanIds]
    by_cases h : j = fid
    · subst h; simp [hfid_m]
    · simp [h]
  rw [hlive_eq]
  have hI' := fanPoolInv_insert hI hFV hdisj hSlotPost hinsL (by rw [hrec'_len, hrec_len])
    (fun f' j hfj hj => hrec'_eq f' j (by omega) hj)
  have hfB' : fanFresh' ≤ fb + 1 := by have := hSlotPost.fresh_inc; omega
  have hlB' : leafFresh' ≤ lb + F.leaves.length := by omega
  sep_apply fanPoolDS_intro hI' hW hfB' hlB'
  sep_step

end Vizing.Sec7Prog
