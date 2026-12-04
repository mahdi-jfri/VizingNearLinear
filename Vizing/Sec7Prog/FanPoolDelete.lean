module

public import Vizing.Sec7Prog.FanPoolDef

/-!
# `FanPool` Deletion (`Vizing/Sec7Prog/FanPoolDelete.lean`)

Implements and verifies `O(|F| + 1)` fan deletion from `FanPool` (`fanPoolDeleteProg`, using
`fpClearRecProg` and `fpFreeLeavesProg`), returning freed slots and leaf nodes to the free lists
and zeroing all freed records (`fanRec`, `leafPool`, `vFanId`, `vFanPos`), without changing the
allocation watermarks `(fb, lb)`.

Also proves the pure capacity lemma `fanPool_capacity_of_disjoint`, showing that any family of
vertex-disjoint Vizing fans in `G` (with `G.edges = Finset.range cfg.m`) satisfies `ℱ.card < cfg.m`
and `(∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * cfg.m`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM
open scoped WordRAM.Sep

/-! ### `fpClearRecProg`: zero a 12-word `fanRec` entry -/

/-- Zero the 12-word `fanRec[12 * fid .. 12 * fid + 11]` entry for a deleted fan. -/
wram_def fpClearRecProg (fanRec, fid) {
  base := fanRec + 12 * fid
  mem[base] := 0
  mem[base + 1] := 0
  mem[base + 2] := 0
  mem[base + 3] := 0
  mem[base + 4] := 0
  mem[base + 5] := 0
  mem[base + 6] := 0
  mem[base + 7] := 0
  mem[base + 8] := 0
  mem[base + 9] := 0
  mem[base + 10] := 0
  mem[base + 11] := 0
  return 0
}

def fpClearRecSpec : Spec (List ℕ) where
  pre := fun fanRecL args =>
    ⨆ (fanRec : ℕ) (fid : ℕ),
      ⌜args = [fanRec, fid] ∧ 12 * fid + 12 ≤ fanRecL.length⌝ *
      Assn.list fanRec fanRecL
  post := fun fanRecL args r =>
    ⨆ (fanRec : ℕ) (fid : ℕ) (fanRecL' : List ℕ),
      ⌜args = [fanRec, fid] ∧ r = 0 ∧
        fanRecL'.length = fanRecL.length ∧
        (∀ f' j, 12 * f' + j < fanRecL.length → j < 12 →
          fanRecL'.getD (12 * f' + j) 0 =
            if f' = fid then 0 else fanRecL.getD (12 * f' + j) 0)⌝ *
      Assn.list fanRec fanRecL'

private def clear12 (xs : List ℕ) (fid : ℕ) : List ℕ :=
  (((((((((((xs.set (12 * fid) 0).set (12 * fid + 1) 0).set
    (12 * fid + 2) 0).set (12 * fid + 3) 0).set (12 * fid + 4) 0).set
    (12 * fid + 5) 0).set (12 * fid + 6) 0).set (12 * fid + 7) 0).set
    (12 * fid + 8) 0).set (12 * fid + 9) 0).set (12 * fid + 10) 0).set
    (12 * fid + 11) 0

private theorem clear12_getD {xs : List ℕ} {fid : ℕ} (hb : 12 * fid + 12 ≤ xs.length) :
    (clear12 xs fid).length = xs.length ∧
    ∀ f' j, 12 * f' + j < xs.length → j < 12 →
      (clear12 xs fid).getD (12 * f' + j) 0 =
        if f' = fid then 0 else xs.getD (12 * f' + j) 0 := by
  unfold clear12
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

theorem fpClearRecProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ} (hw : 12 < 2 ^ w)
    (hp : p.procs[f]? = some fpClearRecProg) :
    MeetsPriv w p f (fpClearRecSpec.withCost fun _ _ => 115) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter fanRecL with hbound
  sep_words
  sep_step; subst hbase
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have ⟨hlen, heq⟩ := clear12_getD (xs := fanRecL) (fid := fid) hbound
  dsimp only [clear12] at hlen heq
  sep_step

/-! ### `fpFreeLeavesProg`: walk and free `k` leaf nodes, zeroing `leafPool`, `vFanId`, `vFanPos` -/

/-- Walk the `k` leaf nodes starting at 1-based `headNode`, zero their `vFanId`/`vFanPos` entries
and 4-word `leafPool` records, push each node index onto `leafFree`, and update `leafFreeTop`. -/
wram_def fpFreeLeavesProg (fpH, k, headNode) {
  lp := mem[fpH + 8]
  lfree := mem[fpH + 9]
  vid := mem[fpH + 11]
  vpos := mem[fpH + 12]
  ft := mem[fpH + 5]
  cur := headNode
  for t in 0 .. k {
    nid := cur - 1
    base := lp + 4 * nid
    v := mem[base]
    nxt := mem[base + 3]
    mem[vid + v] := 0
    mem[vpos + v] := 0
    mem[base] := 0
    mem[base + 1] := 0
    mem[base + 2] := 0
    mem[base + 3] := 0
    mem[lfree + ft] := nid
    ft := ft + 1
    cur := nxt
  }
  mem[fpH + 5] := ft
  return 0
}

/-- Bundled precondition for `fpFreeLeavesProg`. -/
structure FreeLeavesPre (cfg : FanPoolCfg) (F : VizingFan ℕ ℕ) (nodes_fid : List ℕ)
    (leafFresh leafFreeTop0 : ℕ)
    (leafPool0 leafFree0 vFanId0 vFanPos0 : List ℕ) : Prop where
  valid : FanPoolValidFan cfg F
  nodes_len : nodes_fid.length = F.leaves.length
  nodes_nd : nodes_fid.Nodup
  nodes_lt : ∀ nd ∈ nodes_fid, nd < leafFresh
  fresh_le : leafFresh ≤ 2 * cfg.m
  top_bound : leafFreeTop0 + F.leaves.length ≤ leafFresh
  free_len : leafFree0.length = 2 * cfg.m
  free_zero : ∀ j, leafFreeTop0 ≤ j → j < 2 * cfg.m → leafFree0.getD j 0 = 0
  pool_len : leafPool0.length = 8 * cfg.m
  pool_live : ∀ (i : ℕ) (hi : i < F.leaves.length),
    let nd := nodes_fid.getD i 0
    leafPool0.getD (4 * nd) 0 = F.leaves[i].vertex ∧
    leafPool0.getD (4 * nd + 3) 0 =
      if i + 1 < F.leaves.length then nodes_fid.getD (i + 1) 0 + 1 else 0
  vid_len : vFanId0.length = cfg.n
  vpos_len : vFanPos0.length = cfg.n

/-- Loop invariant for `fpFreeLeavesProg` after freeing the first `t` leaves of `F`. -/
structure FreeLeavesInv (cfg : FanPoolCfg) (F : VizingFan ℕ ℕ) (nodes_fid : List ℕ)
    (leafFreeTop0 : ℕ) (leafPool0 leafFree0 vFanId0 vFanPos0 : List ℕ)
    (t cur leafFreeTop : ℕ) (leafPoolL leafFreeL vFanIdL vFanPosL : List ℕ) : Prop where
  t_le : t ≤ F.leaves.length
  cur_eq : cur = if t < F.leaves.length then nodes_fid.getD t 0 + 1 else 0
  top_eq : leafFreeTop = leafFreeTop0 + t
  free_len : leafFreeL.length = 2 * cfg.m
  free_take : leafFreeL.take leafFreeTop = leafFree0.take leafFreeTop0 ++ nodes_fid.take t
  free_zero : ∀ j, leafFreeTop ≤ j → j < 2 * cfg.m → leafFreeL.getD j 0 = 0
  pool_len : leafPoolL.length = 8 * cfg.m
  pool_zeroed : ∀ idx < t, ∀ j < 4, leafPoolL.getD (4 * nodes_fid.getD idx 0 + j) 0 = 0
  pool_other : ∀ nd < 2 * cfg.m, nd ∉ nodes_fid.take t → ∀ j < 4,
    leafPoolL.getD (4 * nd + j) 0 = leafPool0.getD (4 * nd + j) 0
  vid_len : vFanIdL.length = cfg.n
  vpos_len : vFanPosL.length = cfg.n
  vFan_zeroed : ∀ (q : ℕ) (hq : q < t),
    vFanIdL.getD (F.leaves[q]'(by omega)).vertex 0 = 0 ∧
    vFanPosL.getD (F.leaves[q]'(by omega)).vertex 0 = 0
  vFan_other : ∀ x < cfg.n,
    (∀ (q : ℕ) (hq : q < t), x ≠ (F.leaves[q]'(by omega)).vertex) →
    vFanIdL.getD x 0 = vFanId0.getD x 0 ∧ vFanPosL.getD x 0 = vFanPos0.getD x 0

def fpFreeLeavesSpec (w : ℕ) :
    Spec (FanPoolCfg × VizingFan ℕ ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ ×
      List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, F, nodes_fid, fanFresh, fanFreeTop, leafFresh, leafFreeTop0,
      leafPool0, leafFree0, vFanId0, vFanPos0) args =>
    ⨆ (fpH : ℕ),
      ⌜args = [fpH, F.leaves.length, nodes_fid.headD 0 + 1] ∧
        FanPoolWordOk w cfg ∧
        FreeLeavesPre cfg F nodes_fid leafFresh leafFreeTop0
          leafPool0 leafFree0 vFanId0 vFanPos0⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop0) *
      Assn.list cfg.leafPool leafPool0 * Assn.list cfg.leafFree leafFree0 *
      Assn.list cfg.vFanId vFanId0 * Assn.list cfg.vFanPos vFanPos0
  post := fun (cfg, F, nodes_fid, fanFresh, fanFreeTop, leafFresh, leafFreeTop0,
      leafPool0, leafFree0, vFanId0, vFanPos0) args r =>
    ⨆ (fpH : ℕ) (leafPoolL' : List ℕ) (leafFreeL' : List ℕ)
      (vFanIdL' : List ℕ) (vFanPosL' : List ℕ),
      ⌜args = [fpH, F.leaves.length, nodes_fid.headD 0 + 1] ∧ r = 0 ∧
        FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
          F.leaves.length 0 (leafFreeTop0 + F.leaves.length)
          leafPoolL' leafFreeL' vFanIdL' vFanPosL'⌝ *
      Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh (leafFreeTop0 + F.leaves.length)) *
      Assn.list cfg.leafPool leafPoolL' * Assn.list cfg.leafFree leafFreeL' *
      Assn.list cfg.vFanId vFanIdL' * Assn.list cfg.vFanPos vFanPosL'

private theorem freeLeavesInv_step {cfg : FanPoolCfg} {F : VizingFan ℕ ℕ} {nodes_fid : List ℕ}
    {leafFresh leafFreeTop0 t cur ftCur : ℕ}
    {leafPool0 leafFree0 vFanId0 vFanPos0 lpCur lfCur vidCur vposCur : List ℕ}
    (hPre : FreeLeavesPre cfg F nodes_fid leafFresh leafFreeTop0
      leafPool0 leafFree0 vFanId0 vFanPos0)
    (hinv : FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
      t cur ftCur lpCur lfCur vidCur vposCur)
    (ht : t < F.leaves.length) :
    let nid := nodes_fid.getD t 0
    let v := F.leaves[t].vertex
    let nxt := if t + 1 < F.leaves.length then nodes_fid.getD (t + 1) 0 + 1 else 0
    let lp' := (((lpCur.set (4 * nid) 0).set (4 * nid + 1) 0).set
      (4 * nid + 2) 0).set (4 * nid + 3) 0
    let lf' := lfCur.set ftCur nid
    let vid' := vidCur.set v 0
    let vpos' := vposCur.set v 0
    FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
      (t + 1) nxt (ftCur + 1) lp' lf' vid' vpos' := by
  have hnodes_len := hPre.nodes_len
  set nid := nodes_fid.getD t 0 with hnid_def
  have hnid_eq : nid = nodes_fid[t]'(by omega) := List.getD_eq_getElem nodes_fid 0 (by omega)
  have hnid_lt : nid < 2 * cfg.m :=
    lt_of_lt_of_le (hPre.nodes_lt nid (hnid_eq ▸ List.getElem_mem (by omega))) hPre.fresh_le
  set v := F.leaves[t].vertex with hv_def
  have hv_lt : v < cfg.n := hPre.valid.2.2.1 v (by
    rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
      (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem ht, rfl⟩))
  have hft_lt : ftCur < 2 * cfg.m := by
    have := hinv.top_eq; have := hPre.top_bound; have := hPre.fresh_le; omega
  have htake_nd : nodes_fid.take (t + 1) = nodes_fid.take t ++ [nid] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some, hnid_eq]
  have htake_lf : (lfCur.set ftCur nid).take (ftCur + 1) = lfCur.take ftCur ++ [nid] := by
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hinv.free_len]; omega),
      List.getElem_set_self, Option.toList_some]
    congr 1
    refine List.ext_getElem (by simp [hinv.free_len]) fun i hi _ => ?_
    have hi' : i < ftCur := by simp [hinv.free_len] at hi; omega
    simp [List.getElem_take, List.getElem_set_ne (by omega : ftCur ≠ i)]
  have h4nid_lt : 4 * nid + 3 < lpCur.length := by rw [hinv.pool_len]; omega
  refine
    { t_le := by omega
      cur_eq := rfl
      top_eq := by have := hinv.top_eq; omega
      free_len := by simp [hinv.free_len]
      free_take := by rw [htake_lf, hinv.free_take, List.append_assoc, ← htake_nd]
      free_zero := fun j hj1 hj2 => by
        rw [List.getD_eq_getElem _ _ (by simp [hinv.free_len]; omega),
          List.getElem_set_ne (by omega : ftCur ≠ j),
          ← List.getD_eq_getElem lfCur 0 (by rw [hinv.free_len]; omega)]
        exact hinv.free_zero j (by omega) hj2
      pool_len := by simp [hinv.pool_len]
      pool_zeroed := ?_
      pool_other := ?_
      vid_len := by simp [hinv.vid_len]
      vpos_len := by simp [hinv.vpos_len]
      vFan_zeroed := ?_
      vFan_other := ?_ }
  · intro idx hidx j hj
    by_cases heq : idx = t
    · subst heq
      rw [← hnid_def, List.getD_eq_getElem _ _ (by simp [hinv.pool_len]; omega)]
      interval_cases j <;> simp [List.getElem_set_self, List.getElem_set_ne,
        show 4 * nid + 0 = 4 * nid by omega]
    · have hidx_lt : idx < t := by omega
      set nd := nodes_fid.getD idx 0
      have hnd_eq : nd = nodes_fid[idx]'(by omega) := List.getD_eq_getElem nodes_fid 0 (by omega)
      have hnd_lt : nd < 2 * cfg.m :=
        lt_of_lt_of_le (hPre.nodes_lt nd (hnd_eq ▸ List.getElem_mem (by omega))) hPre.fresh_le
      have hnd_ne : nd ≠ nid := by
        intro h
        have hinj := List.nodup_iff_injective_getElem.mp hPre.nodes_nd
        have hfin := hinj (a₁ := ⟨idx, by omega⟩) (a₂ := ⟨t, by omega⟩) (by simpa [← hnd_eq, ← hnid_eq] using h)
        exact heq (by simpa using congrArg Fin.val hfin)
      rw [List.getD_eq_getElem _ _ (by simp [hinv.pool_len]; omega),
        List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nd + j),
        List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nd + j),
        List.getElem_set_ne (by omega : 4 * nid + 1 ≠ 4 * nd + j),
        List.getElem_set_ne (by omega : 4 * nid ≠ 4 * nd + j),
        ← List.getD_eq_getElem lpCur 0 (by rw [hinv.pool_len]; omega)]
      exact hinv.pool_zeroed idx hidx_lt j hj
  · intro nd hnd hnot j hj
    rw [htake_nd, List.mem_append, List.mem_singleton] at hnot
    push Not at hnot
    rw [List.getD_eq_getElem _ _ (by simp [hinv.pool_len]; omega),
      List.getElem_set_ne (by omega : 4 * nid + 3 ≠ 4 * nd + j),
      List.getElem_set_ne (by omega : 4 * nid + 2 ≠ 4 * nd + j),
      List.getElem_set_ne (by omega : 4 * nid + 1 ≠ 4 * nd + j),
      List.getElem_set_ne (by omega : 4 * nid ≠ 4 * nd + j),
      ← List.getD_eq_getElem lpCur 0 (by rw [hinv.pool_len]; omega)]
    exact hinv.pool_other nd hnd hnot.1 j hj
  · intro q hq
    by_cases hqt : q = t
    · subst hqt
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vid_len]; omega), List.getElem_set_self]
      · rw [List.getD_eq_getElem _ _ (by simp [hinv.vpos_len]; omega), List.getElem_set_self]
    · have hq_lt : q < t := by omega
      have hqv_lt : (F.leaves[q]'(by omega)).vertex < cfg.n := hPre.valid.2.2.1 _ (by
        rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem (by omega), rfl⟩))
      have hneq_v : (F.leaves[q]'(by omega)).vertex ≠ v := by
        intro heq
        have hndL : F.leafVertices.Nodup := (List.nodup_cons.mp hPre.valid.2.1).2
        have hinj := List.nodup_iff_injective_getElem.mp hndL
        have hfin := hinj (a₁ := ⟨q, by simpa [VizingFan.leafVertices] using (by omega : q < F.leaves.length)⟩)
          (a₂ := ⟨t, by simpa [VizingFan.leafVertices] using ht⟩)
          (by simpa [VizingFan.leafVertices, hv_def] using heq)
        exact hqt (by simpa using congrArg Fin.val hfin)
      have hprev := hinv.vFan_zeroed q hq_lt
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
    have hne_t : x ≠ v := hne_all t (by omega)
    have hprev := hinv.vFan_other x hx fun q hq => hne_all q (by omega)
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hinv.vid_len]; omega),
        List.getElem_set_ne (Ne.symm hne_t),
        ← List.getD_eq_getElem vidCur 0 (by rw [hinv.vid_len]; omega)]
      exact hprev.1
    · rw [List.getD_eq_getElem _ _ (by simp [hinv.vpos_len]; omega),
        List.getElem_set_ne (Ne.symm hne_t),
        ← List.getD_eq_getElem vposCur 0 (by rw [hinv.vpos_len]; omega)]
      exact hprev.2

theorem fpFreeLeavesProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fpFreeLeavesProg) :
    MeetsPriv w p f ((fpFreeLeavesSpec w).withCost fun x _ =>
      125 * x.2.1.leaves.length + 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, F, nodes_fid, fanFresh, fanFreeTop, leafFresh, leafFreeTop0,
      leafPool0, leafFree0, vFanId0, vFanPos0⟩ with hW hPre
  sep_words
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h1_lt : 1 < 2 ^ w := by omega
  have hF_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hPre.valid.1
  have hhead_eq : nodes_fid.headD 0 + 1 =
      if 0 < F.leaves.length then nodes_fid.getD 0 0 + 1 else 0 := by
    simp only [hF_pos, ↓reduceIte]
    cases nodes_fid with
    | nil => rfl
    | cons a rest => rfl
  sep_step; dsimp [FanPoolCfg.header] at hlp; subst hlp
  sep_step; dsimp [FanPoolCfg.header] at hlfree; subst hlfree
  sep_step; dsimp [FanPoolCfg.header] at hvid; subst hvid
  sep_step; dsimp [FanPoolCfg.header] at hvpos; subst hvpos
  sep_step; dsimp [FanPoolCfg.header] at hft; rcases hft.symm with rfl
  sep_step; subst hcur
  have hinit_inv : FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
      0 (nodes_fid.headD 0 + 1) leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0 :=
    { t_le := Nat.zero_le _
      cur_eq := hhead_eq
      top_eq := rfl
      free_len := hPre.free_len
      free_take := by simp
      free_zero := hPre.free_zero
      pool_len := hPre.pool_len
      pool_zeroed := fun _ h => by omega
      pool_other := fun _ _ _ _ _ => rfl
      vid_len := hPre.vid_len
      vpos_len := hPre.vpos_len
      vFan_zeroed := fun _ h => by omega
      vFan_other := fun _ _ _ => ⟨rfl, rfl⟩ }
  sep_for (fun t (st : ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ ×
      ℕ × ℕ × ℕ × ℕ) =>
    ⟨[fpH, F.leaves.length, nodes_fid.headD 0 + 1, cfg.leafPool, cfg.leafFree,
        cfg.vFanId, cfg.vFanPos, st.1, st.2.1, t,
        st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2],
      (),
      FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
        t st.2.1 st.1 st.2.2.1 st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1,
      110 * (F.leaves.length - t) + 25,
      [Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop0),
       Assn.list cfg.leafPool st.2.2.1, Assn.list cfg.leafFree st.2.2.2.1,
       Assn.list cfg.vFanId st.2.2.2.2.1, Assn.list cfg.vFanPos st.2.2.2.2.2.1]⟩)
    with ⟨ftCur, curC, lpCur, lfCur, vidCur, vposCur, nidTmp, baseTmp, vTmp, nxtTmp⟩
  · -- Loop body: `t < F.leaves.length`
    have hinv_c : FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
        t curC ftCur lpCur lfCur vidCur vposCur := by assumption
    have hcur_c : curC = nodes_fid.getD t 0 + 1 := by
      have := hinv_c.cur_eq; simp only [hhi, ↓reduceIte] at this; exact this
    set nid := nodes_fid.getD t 0 with hnid_def
    have hnodes_len := hPre.nodes_len
    have hnid_eq : nid = nodes_fid[t]'(by omega) := List.getD_eq_getElem nodes_fid 0 (by omega)
    have hnid_lt : nid < 2 * cfg.m :=
      lt_of_lt_of_le (hPre.nodes_lt nid (hnid_eq ▸ List.getElem_mem (by omega))) hPre.fresh_le
    have hnid_not_take : nid ∉ nodes_fid.take t := by
      intro hm
      rw [List.mem_iff_getElem] at hm
      obtain ⟨j, hj, hjeq⟩ := hm
      have hj_lt : j < t := by simp [hnodes_len] at hj; omega
      rw [List.getElem_take] at hjeq
      have hinj := List.nodup_iff_injective_getElem.mp hPre.nodes_nd
      have hfin := hinj (a₁ := ⟨j, by omega⟩) (a₂ := ⟨t, by omega⟩) (hjeq.trans hnid_eq)
      have : j = t := by simpa using congrArg Fin.val hfin
      omega
    have hlp_len := hinv_c.pool_len
    have hlf_len := hinv_c.free_len
    have hvid_len := hinv_c.vid_len
    have hvpos_len := hinv_c.vpos_len
    have hpool0 := hPre.pool_live t hhi
    have hv_eq : lpCur[4 * nid]'(by omega) = F.leaves[t].vertex := by
      have h0 := hinv_c.pool_other nid hnid_lt hnid_not_take 0 (by omega)
      simp only [Nat.add_zero] at h0
      rw [← List.getD_eq_getElem lpCur 0 (by omega), h0]
      exact hpool0.1
    have hnxt_eq : lpCur[4 * nid + 3]'(by omega) =
        if t + 1 < F.leaves.length then nodes_fid.getD (t + 1) 0 + 1 else 0 := by
      rw [← List.getD_eq_getElem lpCur 0 (by omega),
        hinv_c.pool_other nid hnid_lt hnid_not_take 3 (by omega)]
      exact hpool0.2
    have hv_lt : F.leaves[t].vertex < cfg.n := hPre.valid.2.2.1 _ (by
      rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
        (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hhi, rfl⟩))
    have hft_lt : ftCur < 2 * cfg.m := by
      have := hinv_c.top_eq; have := hPre.top_bound; have := hPre.fresh_le; omega
    have hft1_lt : ftCur + 1 < 2 ^ w := by have := hW.rec_lt; omega
    have h4nid_lt : 4 * nid + 3 < 2 ^ w := by have := hW.rec_lt; omega
    rw [hcur_c]
    sep_step
    sep_step; subst hbase
    sep_step; rw [hv_eq] at hv; subst hv
    sep_step; rw [hnxt_eq] at hnxt; subst hnxt
    sep_step; sep_step
    sep_step; sep_step; sep_step; sep_step
    sep_step; sep_step
    sep_step
    exact freeLeavesInv_step hPre hinv_c hhi
  · -- After loop: `t = F.leaves.length`
    have hinv_end : FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
        F.leaves.length curC ftCur lpCur lfCur vidCur vposCur := by assumption
    have hcur0 : curC = 0 := by have := hinv_end.cur_eq; simpa using this
    have hft_eq : ftCur = leafFreeTop0 + F.leaves.length := hinv_end.top_eq
    have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop0).set 5
        (leafFreeTop0 + F.leaves.length) =
        cfg.header fanFresh fanFreeTop leafFresh (leafFreeTop0 + F.leaves.length) := by
      simp [FanPoolCfg.header]
    rw [hft_eq]
    sep_step
    rw [hhdr_eq]
    have hinv_final : FreeLeavesInv cfg F nodes_fid leafFreeTop0 leafPool0 leafFree0 vFanId0 vFanPos0
        F.leaves.length 0 (leafFreeTop0 + F.leaves.length) lpCur lfCur vidCur vposCur := by
      rwa [← hcur0, ← hft_eq]
    sep_step

/-! ### `fanPoolDeleteProg`: full `O(|F| + 1)` fan deletion -/

/-- Delete live fan `fid` (whose prefix path must already be empty) from `FanPool`. -/
wram_def fanPoolDeleteProg (fFreeLeaves fClearRec fIdxDel : ℕ) (fpH, fid) {
  rec := mem[fpH + 6]
  base := rec + 12 * fid
  u := mem[base + 1]
  k := mem[base + 3]
  head := mem[base + 4]
  vid := mem[fpH + 11]
  mem[vid + u] := 0
  d1 := fFreeLeaves(fpH, k, head)
  d2 := fClearRec(rec, fid)
  ft := mem[fpH + 3]
  ff := mem[fpH + 7]
  mem[ff + ft] := fid
  mem[fpH + 3] := ft + 1
  af := mem[fpH + 10]
  d3 := fIdxDel(af, fid)
  return 0
}

/-- Specification of `fanPoolDeleteProg`: deletes fan `fid` (`fanMap fid = some F`, `pref F = []`),
leaving allocation watermarks `(fb, lb)` unchanged. -/
def fanPoolDeleteSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ fid < cfg.m ∧ fanMap fid = some F ∧ pref F = []⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F) args r =>
    ⨆ (fpH : ℕ) (fid : ℕ),
      ⌜args = [fpH, fid] ∧ r = 0⌝ *
      fanPoolDS w fpH cfg G (ℱ.erase F) (Function.update fanMap fid none) pref S fb lb

private theorem fanPoolInv_delete {cfg : FanPoolCfg} {G : EdgeGraph ℕ ℕ}
    {ℱ : Finset (VizingFan ℕ ℕ)} {fanMap : ℕ → Option (VizingFan ℕ ℕ)}
    {pref : VizingFan ℕ ℕ → List ℕ} {S : Finset ℕ}
    {fanFresh fanFreeTop leafFresh leafFreeTop : ℕ}
    {fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL : List ℕ}
    {nodes : ℕ → List ℕ} {F : VizingFan ℕ ℕ} {fid : ℕ}
    {fanRecL' leafPoolL' leafFreeL' vFanIdL' vFanPosL' : List ℕ}
    (hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes)
    (hfid_m : fid < cfg.m) (hfid_some : fanMap fid = some F) (hpref_nil : pref F = [])
    (hFreeL : FreeLeavesInv cfg F (nodes fid) leafFreeTop leafPoolL leafFreeL
      (vFanIdL.set F.center 0) vFanPosL F.leaves.length 0 (leafFreeTop + F.leaves.length)
      leafPoolL' leafFreeL' vFanIdL' vFanPosL')
    (hrec'_len : fanRecL'.length = 12 * cfg.m)
    (hrec'_eq : ∀ f' j, 12 * f' + j < 12 * cfg.m → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 = if f' = fid then 0 else fanRecL.getD (12 * f' + j) 0) :
    FanPoolInv cfg G (ℱ.erase F) (Function.update fanMap fid none) pref S
      fanFresh (fanFreeTop + 1) leafFresh (leafFreeTop + F.leaves.length)
      fanRecL' (fanFreeL.set fanFreeTop fid) leafPoolL' leafFreeL' vFanIdL' vFanPosL'
      edgeFanL edgeFromVL edgePrevEL edgeNextEL (Function.update nodes fid []) := by
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  have hFV : FanPoolValidFan cfg F := hI.fans_valid F hF_mem
  have hfid_lt : fid < fanFresh := by
    by_contra h; push Not at h; rw [hI.fan_ge_fresh fid h] at hfid_some; cases hfid_some
  have hfft1_le : fanFreeTop + 1 ≤ fanFresh := by
    have h1 := hI.card_add_fanFreeTop
    have h2 : 0 < ℱ.card := Finset.card_pos.mpr ⟨F, hF_mem⟩
    omega
  have hlft1_le : leafFreeTop + F.leaves.length ≤ leafFresh := by
    have h1 := hI.sum_leaves_add_leafFreeTop
    have h2 : F.leaves.length ≤ ∑ F' ∈ ℱ, F'.leaves.length :=
      Finset.single_le_sum (f := fun F' => F'.leaves.length) (fun _ _ => Nat.zero_le _) hF_mem
    omega
  have hnodes_len : (nodes fid).length = F.leaves.length := hI.nodes_len fid F hfid_some
  have htake_ff : (fanFreeL.set fanFreeTop fid).take (fanFreeTop + 1) =
      fanFreeL.take fanFreeTop ++ [fid] := by
    have hft_m : fanFreeTop < cfg.m := lt_of_lt_of_le (by omega) hI.fanFresh_le
    rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hI.fanFreeL_len]; omega),
      List.getElem_set_self, Option.toList_some]
    congr 1
    refine List.ext_getElem (by simp [hI.fanFreeL_len]) fun i hi _ => ?_
    have hi' : i < fanFreeTop := by simp [hI.fanFreeL_len] at hi; omega
    simp [List.getElem_take, List.getElem_set_ne (by omega : fanFreeTop ≠ i)]
  have htake_lf : leafFreeL'.take (leafFreeTop + F.leaves.length) =
      leafFreeL.take leafFreeTop ++ nodes fid := by
    rw [hFreeL.free_take, List.take_of_length_le (l := nodes fid) (by omega)]
  have hcenter_lt : F.center < cfg.n := hFV.2.2.1 F.center (by simp [VizingFan.vertices])
  have hcenter_not_leaf : ∀ (q : ℕ) (hq : q < F.leaves.length), F.center ≠ F.leaves[q].vertex := by
    intro q hq heq
    have hnd := List.nodup_cons.mp hFV.2.1
    apply hnd.1; rw [heq, VizingFan.leafVertices]
    exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩
  refine
    { edges_eq := hI.edges_eq
      fans_valid := fun F' hF' => hI.fans_valid F' (Finset.mem_of_mem_erase hF')
      fans_disj := fun F₁ h1 F₂ h2 hne =>
        hI.fans_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      fanFresh_le := hI.fanFresh_le
      fanFreeTop_le := hfft1_le
      fan_ge_fresh := fun j hj => by
        by_cases h : j = fid
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hI.fan_ge_fresh j hj
      fan_mem_F := fun j F' hj => by
        have hne : j ≠ fid := fun h => by subst h; simp at hj
        rw [Function.update_of_ne hne] at hj
        refine Finset.mem_erase.mpr ⟨?_, hI.fan_mem_F j F' hj⟩
        intro heq; subst heq; exact hne (hI.fan_inj j fid F' hj hfid_some)
      F_mem_fan := fun F' hF' => by
        obtain ⟨hneF, hmem⟩ := Finset.mem_erase.mp hF'
        obtain ⟨j, hj, hjm⟩ := hI.F_mem_fan F' hmem
        have hnej : j ≠ fid := fun h => by subst h; rw [hfid_some] at hjm; exact hneF (Option.some.inj hjm).symm
        exact ⟨j, hj, by rw [Function.update_of_ne hnej]; exact hjm⟩
      fan_inj := fun j₁ j₂ F' h1 h2 => by
        have h1ne : j₁ ≠ fid := fun h => by subst h; simp at h1
        have h2ne : j₂ ≠ fid := fun h => by subst h; simp at h2
        rw [Function.update_of_ne h1ne] at h1; rw [Function.update_of_ne h2ne] at h2
        exact hI.fan_inj j₁ j₂ F' h1 h2
      fanFreeL_len := by simp [hI.fanFreeL_len]
      fanFree_nodup := by
        rw [htake_ff, List.nodup_append]
        refine ⟨hI.fanFree_nodup, List.nodup_singleton _, fun x hx y hy hxy => ?_⟩
        rw [List.mem_singleton] at hy; subst hy; subst hxy
        have ⟨_, hnone⟩ := (hI.fanFree_mem_iff x).mp hx
        rw [hfid_some] at hnone; cases hnone
      fanFree_mem_iff := fun j => by
        rw [htake_ff, List.mem_append, List.mem_singleton, hI.fanFree_mem_iff j]
        by_cases h : j = fid
        · subst h; simp [hfid_lt]
        · simp [h]
      fanFree_zero := fun k hk1 hk2 => by
        rw [List.getD_eq_getElem _ _ (by simp [hI.fanFreeL_len]; omega),
          List.getElem_set_ne (by omega : fanFreeTop ≠ k),
          ← List.getD_eq_getElem fanFreeL 0 (by rw [hI.fanFreeL_len]; omega)]
        exact hI.fanFree_zero k (by omega) hk2
      leafFresh_le := hI.leafFresh_le
      leafFreeTop_le := hlft1_le
      leafFreeL_len := hFreeL.free_len
      leafFree_nodup := by
        rw [htake_lf, List.nodup_append]
        refine ⟨hI.leafFree_nodup, hI.nodes_nodup fid hfid_m, fun x hx y hy hxy => ?_⟩
        subst hxy
        exact (hI.leafFree_mem_iff x).mp hx |>.2 fid hfid_m hy
      leafFree_zero := hFreeL.free_zero
      nodes_none := fun j hj => by
        by_cases h : j = fid
        · subst h; simp
        · rw [Function.update_of_ne h] at hj ⊢; exact hI.nodes_none j hj
      nodes_len := fun j F' hj => by
        have hne : j ≠ fid := fun h => by subst h; simp at hj
        rw [Function.update_of_ne hne] at hj ⊢; exact hI.nodes_len j F' hj
      nodes_lt := fun j hj nid hnid => by
        by_cases h : j = fid
        · subst h; simp at hnid
        · rw [Function.update_of_ne h] at hnid; exact hI.nodes_lt j hj nid hnid
      nodes_nodup := fun j hj => by
        by_cases h : j = fid
        · subst h; simp
        · rw [Function.update_of_ne h]; exact hI.nodes_nodup j hj
      nodes_disj := fun j₁ hj₁ j₂ hj₂ hne nid hn1 hn2 => by
        by_cases h1 : j₁ = fid
        · subst h1; simp at hn1
        · by_cases h2 : j₂ = fid
          · subst h2; simp at hn2
          · rw [Function.update_of_ne h1] at hn1; rw [Function.update_of_ne h2] at hn2
            exact hI.nodes_disj j₁ hj₁ j₂ hj₂ hne nid hn1 hn2
      leafFree_mem_iff := fun nid => by
        rw [htake_lf, List.mem_append, hI.leafFree_mem_iff nid]
        constructor
        · rintro (⟨hlt, hall⟩ | hmem)
          · refine ⟨hlt, fun j hj => ?_⟩
            by_cases h : j = fid
            · subst h; simp
            · rw [Function.update_of_ne h]; exact hall j hj
          · refine ⟨hI.nodes_lt fid hfid_m nid hmem, fun j hj => ?_⟩
            by_cases h : j = fid
            · subst h; simp
            · rw [Function.update_of_ne h]
              exact fun hm => hI.nodes_disj fid hfid_m j hj (Ne.symm h) nid hmem hm
        · rintro ⟨hlt, hall⟩
          by_cases hm : nid ∈ nodes fid
          · exact Or.inr hm
          · refine Or.inl ⟨hlt, fun j hj => ?_⟩
            by_cases h : j = fid
            · subst h; exact hm
            · have := hall j hj; rwa [Function.update_of_ne h] at this
      leafPoolL_len := hFreeL.pool_len
      leafPool_live := fun j hj F' hF' i hi => by
        have hne : j ≠ fid := fun h => by subst h; simp at hF'
        rw [Function.update_of_ne hne] at hF' ⊢
        have hnl := hI.nodes_len j F' hF'
        have hnd_mem : (nodes j).getD i 0 ∈ nodes j := by
          rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hnd_lt : (nodes j).getD i 0 < 2 * cfg.m :=
          lt_of_lt_of_le (hI.nodes_lt j hj _ hnd_mem) hI.leafFresh_le
        have hnd_not : (nodes j).getD i 0 ∉ (nodes fid).take F.leaves.length := by
          rw [List.take_of_length_le (by omega)]
          exact fun hm => hI.nodes_disj j hj fid hfid_m hne _ hnd_mem hm
        have h0 := hFreeL.pool_other _ hnd_lt hnd_not
        have hprev := hI.leafPool_live j hj F' hF' i hi
        exact ⟨(h0 0 (by omega)).trans hprev.1, (h0 1 (by omega)).trans hprev.2.1,
          (h0 2 (by omega)).trans hprev.2.2.1, (h0 3 (by omega)).trans hprev.2.2.2⟩
      leafPool_zero := fun nid hnid hall j hj => by
        by_cases hm : nid ∈ nodes fid
        · rw [List.mem_iff_getElem] at hm
          obtain ⟨idx, hidx, hidx_eq⟩ := hm
          have hidx_lt : idx < F.leaves.length := by omega
          have hget : (nodes fid).getD idx 0 = nid := by
            rw [List.getD_eq_getElem _ _ hidx, hidx_eq]
          rw [← hget]; exact hFreeL.pool_zeroed idx hidx_lt j hj
        · have hnot : nid ∉ (nodes fid).take F.leaves.length := by
            rwa [List.take_of_length_le (by omega)]
          rw [hFreeL.pool_other nid hnid hnot j hj]
          refine hI.leafPool_zero nid hnid (fun f' hf' => ?_) j hj
          by_cases h : f' = fid
          · subst h; exact hm
          · have := hall f' hf'; rwa [Function.update_of_ne h] at this
      fanRecL_len := hrec'_len
      fanRecL_eq := fun f' hf' j hj => by
        rw [hrec'_eq f' j (by omega) hj]
        by_cases h : f' = fid
        · subst h; simp [fanRecWords]; interval_cases j <;> rfl
        · simp only [h, ↓reduceIte, Function.update_of_ne h]
          exact hI.fanRecL_eq f' hf' j hj
      vFanIdL_len := hFreeL.vid_len
      vFanPosL_len := hFreeL.vpos_len
      vFan_center := fun j hj F' hF' => by
        have hne : j ≠ fid := fun h => by subst h; simp at hF'
        rw [Function.update_of_ne hne] at hF'
        have hF'm : F' ∈ ℱ := hI.fan_mem_F j F' hF'
        have hneF : F' ≠ F := fun h => hne (hI.fan_inj j fid F' hF' (h ▸ hfid_some))
        have hdisj := hI.fans_disj F' hF'm F hF_mem hneF
        have hF'c_lt : F'.center < cfg.n :=
          (hI.fans_valid F' hF'm).2.2.1 F'.center (by simp [VizingFan.vertices])
        have hne_c : F'.center ≠ F.center := fun h =>
          hdisj F'.center (by simp [VizingFan.vertices]) (by rw [h]; simp [VizingFan.vertices])
        have hne_l : ∀ (q : ℕ) (hq : q < F.leaves.length), F'.center ≠ F.leaves[q].vertex :=
          fun q hq heq => hdisj F'.center (by simp [VizingFan.vertices]) (by
            rw [heq, VizingFan.vertices]; exact List.mem_cons_of_mem _
              (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩))
        have hout := hFreeL.vFan_other F'.center hF'c_lt hne_l
        have hprev := hI.vFan_center j hj F' hF'
        refine ⟨?_, hout.2.trans hprev.2⟩
        rw [hout.1, List.getD_eq_getElem _ _ (by simp [hI.vFanIdL_len]; omega),
          List.getElem_set_ne (Ne.symm hne_c),
          ← List.getD_eq_getElem vFanIdL 0 (by rw [hI.vFanIdL_len]; omega)]
        exact hprev.1
      vFan_leaf := fun j hj F' hF' q hq => by
        have hne : j ≠ fid := fun h => by subst h; simp at hF'
        rw [Function.update_of_ne hne] at hF'
        have hF'm : F' ∈ ℱ := hI.fan_mem_F j F' hF'
        have hneF : F' ≠ F := fun h => hne (hI.fan_inj j fid F' hF' (h ▸ hfid_some))
        have hdisj := hI.fans_disj F' hF'm F hF_mem hneF
        have hqv_mem : F'.leaves[q].vertex ∈ F'.vertices := by
          rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
            (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hq, rfl⟩)
        have hqv_lt : F'.leaves[q].vertex < cfg.n := (hI.fans_valid F' hF'm).2.2.1 _ hqv_mem
        have hne_c : F'.leaves[q].vertex ≠ F.center := fun h =>
          hdisj _ hqv_mem (by rw [h]; simp [VizingFan.vertices])
        have hne_l : ∀ (r : ℕ) (hr : r < F.leaves.length), F'.leaves[q].vertex ≠ F.leaves[r].vertex :=
          fun r hr heq => hdisj _ hqv_mem (by
            rw [heq, VizingFan.vertices]; exact List.mem_cons_of_mem _
              (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hr, rfl⟩))
        have hout := hFreeL.vFan_other _ hqv_lt hne_l
        have hprev := hI.vFan_leaf j hj F' hF' q hq
        refine ⟨?_, hout.2.trans hprev.2⟩
        rw [hout.1, List.getD_eq_getElem _ _ (by simp [hI.vFanIdL_len]; omega),
          List.getElem_set_ne (Ne.symm hne_c),
          ← List.getD_eq_getElem vFanIdL 0 (by rw [hI.vFanIdL_len]; omega)]
        exact hprev.1
      vFan_zero := fun x hx hnot => by
        by_cases hxc : x = F.center
        · subst hxc
          have hout := hFreeL.vFan_other F.center hcenter_lt hcenter_not_leaf
          refine ⟨?_, hout.2.trans (hI.vFan_center fid hfid_m F hfid_some).2⟩
          rw [hout.1, List.getD_eq_getElem _ _ (by simp [hI.vFanIdL_len]; omega),
            List.getElem_set_self]
        · by_cases hxl : ∃ (q : ℕ) (hq : q < F.leaves.length), x = F.leaves[q].vertex
          · obtain ⟨q, hq, rfl⟩ := hxl
            exact hFreeL.vFan_zeroed q hq
          · push Not at hxl
            have hout := hFreeL.vFan_other x hx hxl
            have hnot_old : ∀ F' ∈ ℱ, x ∉ F'.vertices := by
              intro F' hF' hm
              by_cases hFF : F' = F
              · subst hFF; rw [VizingFan.vertices, List.mem_cons] at hm
                rcases hm with rfl | hml
                · exact hxc rfl
                · rw [VizingFan.leafVertices, List.mem_map] at hml
                  obtain ⟨lf, hlfm, rfl⟩ := hml
                  rw [List.mem_iff_getElem] at hlfm
                  obtain ⟨q, hq, rfl⟩ := hlfm
                  exact hxl q hq rfl
              · exact hnot F' (Finset.mem_erase.mpr ⟨hFF, hF'⟩) hm
            have hprev := hI.vFan_zero x hx hnot_old
            refine ⟨?_, hout.2.trans hprev.2⟩
            rw [hout.1, List.getD_eq_getElem _ _ (by simp [hI.vFanIdL_len]; omega),
              List.getElem_set_ne (Ne.symm hxc),
              ← List.getD_eq_getElem vFanIdL 0 (by rw [hI.vFanIdL_len]; omega)]
            exact hprev.1
      S_eq := by
        rw [hI.S_eq]
        ext e; simp only [Finset.mem_biUnion, Finset.mem_erase, List.mem_toFinset]
        constructor
        · rintro ⟨F', hF', he⟩
          have hne : F' ≠ F := fun h => by subst h; rw [hpref_nil] at he; simp at he
          exact ⟨F', ⟨hne, hF'⟩, he⟩
        · rintro ⟨F', ⟨_, hF'⟩, he⟩; exact ⟨F', hF', he⟩
      pref_edges := fun F' hF' => hI.pref_edges F' (Finset.mem_of_mem_erase hF')
      pref_nodup := fun F' hF' => hI.pref_nodup F' (Finset.mem_of_mem_erase hF')
      pref_walk := fun F' hF' => hI.pref_walk F' (Finset.mem_of_mem_erase hF')
      pref_disj := fun F₁ h1 F₂ h2 hne =>
        hI.pref_disj F₁ (Finset.mem_of_mem_erase h1) F₂ (Finset.mem_of_mem_erase h2) hne
      edgeFanL_len := hI.edgeFanL_len
      edgeFromVL_len := hI.edgeFromVL_len
      edgePrevEL_len := hI.edgePrevEL_len
      edgeNextEL_len := hI.edgeNextEL_len
      edge_live := fun j hj F' hF' k hk => by
        have hne : j ≠ fid := fun h => by subst h; simp at hF'
        rw [Function.update_of_ne hne] at hF'
        exact hI.edge_live j hj F' hF' k hk
      edge_zero := hI.edge_zero }

theorem fanPoolDeleteProg_meetsPriv {w : ℕ} {p : Program}
    {f fFreeLeaves fClearRec fIdxDel : ℕ}
    (hp : p.procs[f]? = some (fanPoolDeleteProg fFreeLeaves fClearRec fIdxDel))
    (hFreeLeaves : MeetsPriv w p fFreeLeaves
      ((fpFreeLeavesSpec w).withCost fun x _ => 125 * x.2.1.leaves.length + 75))
    (hClearRec : MeetsPriv w p fClearRec (fpClearRecSpec.withCost fun _ _ => 115))
    (hIdxDel : MeetsPriv w p fIdxDel (idxSetDeleteSpec.withCost fun _ _ => 100)) :
    MeetsPriv w p f ((fanPoolDeleteSpec w).withCost fun x _ =>
      125 * x.2.2.2.2.2.2.2.2.leaves.length + 450) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hFreeLeaves' := hFreeLeaves isPriv
  have hClearRec' := hClearRec isPriv
  have hIdxDel' := hIdxDel isPriv
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F⟩ with hfid_m hfid_some hpref_nil
  sep_words
  sep_apply fanPoolDS_eq w fpH cfg G ℱ fanMap pref S fb lb
  have hI : FanPoolInv cfg G ℱ fanMap pref S fanFresh fanFreeTop leafFresh leafFreeTop
      fanRecL fanFreeL leafPoolL leafFreeL vFanIdL vFanPosL
      edgeFanL edgeFromVL edgePrevEL edgeNextEL nodes := by assumption
  have hW : FanPoolWordOk w cfg := by assumption
  have hfB : fanFresh ≤ fb := by assumption
  have hlB : leafFresh ≤ lb := by assumption
  have hhdr_lt : 17 < 2 ^ w := hW.hdr_lt
  have h12_lt : 12 < 2 ^ w := by omega
  have hF_mem : F ∈ ℱ := hI.fan_mem_F fid F hfid_some
  have hFV : FanPoolValidFan cfg F := hI.fans_valid F hF_mem
  have hrec_len := hI.fanRecL_len
  have hrec_bound : 12 * fid + 12 ≤ fanRecL.length := by omega
  have h12fid_lt : 12 * fid + 12 < 2 ^ w := by have := hW.rec_lt; omega
  have hcenter_lt : F.center < cfg.n := hFV.2.2.1 F.center (by simp [VizingFan.vertices])
  have hvid_len := hI.vFanIdL_len
  have hrec_u : fanRecL[12 * fid + 1]'(by omega) = F.center := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 1 (by omega)]
    simp [hfid_some, fanRecWords]
  have hrec_k : fanRecL[12 * fid + 3]'(by omega) = F.leaves.length := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 3 (by omega)]
    simp [hfid_some, fanRecWords]
  have hrec_head : fanRecL[12 * fid + 4]'(by omega) = (nodes fid).headD 0 + 1 := by
    rw [← List.getD_eq_getElem fanRecL 0 (by omega), hI.fanRecL_eq fid hfid_m 4 (by omega)]
    simp [hfid_some, fanRecWords]
  have hlft_bound : leafFreeTop + F.leaves.length ≤ leafFresh := by
    have h1 := hI.sum_leaves_add_leafFreeTop
    have h2 : F.leaves.length ≤ ∑ F' ∈ ℱ, F'.leaves.length :=
      Finset.single_le_sum (f := fun F' => F'.leaves.length) (fun _ _ => Nat.zero_le _) hF_mem
    omega
  have hFreePre : FreeLeavesPre cfg F (nodes fid) leafFresh leafFreeTop
      leafPoolL leafFreeL (vFanIdL.set F.center 0) vFanPosL :=
    { valid := hFV
      nodes_len := hI.nodes_len fid F hfid_some
      nodes_nd := hI.nodes_nodup fid hfid_m
      nodes_lt := hI.nodes_lt fid hfid_m
      fresh_le := hI.leafFresh_le
      top_bound := hlft_bound
      free_len := hI.leafFreeL_len
      free_zero := hI.leafFree_zero
      pool_len := hI.leafPoolL_len
      pool_live := fun i hi => by
        have h := hI.leafPool_live fid hfid_m F hfid_some i hi
        exact ⟨h.1, h.2.2.2⟩
      vid_len := by simp [hI.vFanIdL_len]
      vpos_len := hI.vFanPosL_len }
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  sep_step; subst hbase
  sep_step; rw [hrec_u] at hu; subst hu
  sep_step; rw [hrec_k] at hk; subst hk
  sep_step; rw [hrec_head] at hhead; subst hhead
  sep_step; dsimp [FanPoolCfg.header] at hvid; subst hvid
  sep_step
  sep_step from (cfg, F, nodes fid, fanFresh, fanFreeTop, leafFresh, leafFreeTop,
      leafPoolL, leafFreeL, vFanIdL.set F.center 0, vFanPosL)
  have hFreeInv : FreeLeavesInv cfg F (nodes fid) leafFreeTop leafPoolL leafFreeL
      (vFanIdL.set F.center 0) vFanPosL F.leaves.length 0 (leafFreeTop + F.leaves.length)
      leafPoolL' leafFreeL' vFanIdL' vFanPosL' := by assumption
  sep_step from fanRecL
  have hrec'_len : fanRecL'.length = fanRecL.length := by assumption
  have hrec'_eq : ∀ f' j, 12 * f' + j < fanRecL.length → j < 12 →
      fanRecL'.getD (12 * f' + j) 0 = if f' = fid then 0 else fanRecL.getD (12 * f' + j) 0 := by
    assumption
  have hfft_lt : fanFreeTop < cfg.m := by
    have h1 := hI.card_add_fanFreeTop
    have h2 : 0 < ℱ.card := Finset.card_pos.mpr ⟨F, hF_mem⟩
    have h3 := hI.fanFresh_le
    omega
  have hfft1_lt : fanFreeTop + 1 < 2 ^ w := by have := hW.rec_lt; omega
  have hff_len := hI.fanFreeL_len
  have hhdr_eq : (cfg.header fanFresh fanFreeTop leafFresh (leafFreeTop + F.leaves.length)).set 3
      (fanFreeTop + 1) =
      cfg.header fanFresh (fanFreeTop + 1) leafFresh (leafFreeTop + F.leaves.length) := by
    simp [FanPoolCfg.header]
  sep_step; dsimp [FanPoolCfg.header] at hft; rcases hft.symm with rfl
  sep_step; dsimp [FanPoolCfg.header] at hff; subst hff
  sep_step
  sep_step; rw [hhdr_eq]
  sep_step; dsimp [FanPoolCfg.header] at haf; subst haf
  sep_step from (cfg.m, liveFanIds cfg.m fanMap)
  have hlive_eq : (liveFanIds cfg.m fanMap).erase fid =
      liveFanIds cfg.m (Function.update fanMap fid none) := by
    ext j; simp only [Finset.mem_erase, mem_liveFanIds]
    by_cases h : j = fid
    · subst h; simp
    · simp [h]
  rw [hlive_eq]
  have hI' := fanPoolInv_delete hI hfid_m hfid_some hpref_nil hFreeInv
    (by rw [hrec'_len, hrec_len]) (fun f' j hfj hj => hrec'_eq f' j (by omega) hj)
  sep_apply fanPoolDS_intro hI' hW hfB hlB
  sep_step

/-! ### Pure capacity lemma for vertex-disjoint Vizing fans -/

/-- Any set of vertex-disjoint Vizing fans in `G` (with `G.edges = Finset.range m`) has total
leaf count at most `m`; in particular, inserting one more disjoint fan `F` always fits inside
`FanPool`'s capacity (`ℱ.card < m` and `(∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * m`). -/
theorem fanPool_capacity_of_disjoint {G : EdgeGraph ℕ ℕ} {κ m : ℕ}
    {χ : ℕ → Option ℕ} {ℱ : Finset (VizingFan ℕ ℕ)} {F : VizingFan ℕ ℕ}
    (hEdges : G.edges = Finset.range m)
    (hVF : G.IsVizingFan κ χ F)
    (hVℱ : ∀ F' ∈ ℱ, G.IsVizingFan κ χ F')
    (hdisjℱ : FansVertexDisjoint ℱ)
    (hdisjF : ∀ F' ∈ ℱ, F.VertexDisjoint F') :
    ℱ.card < m ∧ (∑ F' ∈ ℱ, F'.leaves.length) + F.leaves.length ≤ 2 * m := by
  have hF_not : F ∉ ℱ := fun hm =>
    hdisjF F hm F.center (by simp [VizingFan.vertices]) (by simp [VizingFan.vertices])
  set 𝒜 := insert F ℱ with h𝒜_def
  have hV𝒜 : ∀ F' ∈ 𝒜, G.IsVizingFan κ χ F' := fun F' hF' => by
    rcases Finset.mem_insert.mp hF' with rfl | h'
    · exact hVF
    · exact hVℱ F' h'
  have hdisj𝒜 : FansVertexDisjoint 𝒜 := by
    intro F₁ h1 F₂ h2 hne
    rcases Finset.mem_insert.mp h1 with rfl | h1' <;>
    rcases Finset.mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdisjF F₂ h2'
    · exact (hdisjF F₁ h1').symm
    · exact hdisjℱ F₁ h1' F₂ h2' hne
  have hleaf_nodup : ∀ F' ∈ 𝒜, (F'.leaves.map FanLeaf.edge).Nodup := fun F' hF' =>
    (hV𝒜 F' hF').leafEdges_nodup
  have hcard_leaf : ∀ F' ∈ 𝒜, (F'.leaves.map FanLeaf.edge).toFinset.card = F'.leaves.length := by
    intro F' hF'
    rw [List.toFinset_card_of_nodup (hleaf_nodup F' hF'), List.length_map]
  have hsub : 𝒜.biUnion (fun F' => (F'.leaves.map FanLeaf.edge).toFinset) ⊆ G.edges := by
    intro e he
    obtain ⟨F', hF', hem⟩ := Finset.mem_biUnion.mp he
    rw [List.mem_toFinset, List.mem_map] at hem
    obtain ⟨lf, hlfm, rfl⟩ := hem
    exact ((hV𝒜 F' hF').leaf_edges_mem lf hlfm).1
  have hdisj_e : Set.PairwiseDisjoint (𝒜 : Set (VizingFan ℕ ℕ))
      (fun F' => (F'.leaves.map FanLeaf.edge).toFinset) := by
    intro F₁ h1 F₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he1 he2
    rw [List.mem_toFinset, List.mem_map] at he1 he2
    obtain ⟨lf1, h1m, rfl⟩ := he1
    obtain ⟨lf2, h2m, heq⟩ := he2
    have he1' := ((hV𝒜 F₁ h1).leaf_edges_mem lf1 h1m).2
    have he2' := ((hV𝒜 F₂ h2).leaf_edges_mem lf2 h2m).2
    rw [heq] at he2'
    have hc_mem : F₁.center ∈ F₂.vertices := by
      have h12 : F₁.center ∈ s(F₂.center, lf2.vertex) := by
        rw [← he2', he1']; simp
      rw [Sym2.mem_iff] at h12
      rcases h12 with h | h
      · rw [h]; simp [VizingFan.vertices]
      · rw [h, VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨lf2, h2m, rfl⟩)
    exact hdisj𝒜 F₁ h1 F₂ h2 hne F₁.center (by simp [VizingFan.vertices]) hc_mem
  have hsum_le_m : ∑ F' ∈ 𝒜, F'.leaves.length ≤ m := by
    calc ∑ F' ∈ 𝒜, F'.leaves.length
        = ∑ F' ∈ 𝒜, (F'.leaves.map FanLeaf.edge).toFinset.card :=
            Finset.sum_congr rfl fun F' hF' => (hcard_leaf F' hF').symm
      _ = (𝒜.biUnion (fun F' => (F'.leaves.map FanLeaf.edge).toFinset)).card :=
            (Finset.card_biUnion hdisj_e).symm
      _ ≤ G.edges.card := Finset.card_le_card hsub
      _ = m := by rw [hEdges, Finset.card_range]
  have hcard_le_sum : 𝒜.card ≤ ∑ F' ∈ 𝒜, F'.leaves.length := by
    calc 𝒜.card = ∑ _F' ∈ 𝒜, 1 := by simp
      _ ≤ ∑ F' ∈ 𝒜, F'.leaves.length := Finset.sum_le_sum fun F' hF' =>
            List.length_pos_iff.mpr (hV𝒜 F' hF').nonempty
  have hcard_𝒜 : 𝒜.card = ℱ.card + 1 := Finset.card_insert_of_notMem hF_not
  have hsum_𝒜 : ∑ F' ∈ 𝒜, F'.leaves.length = F.leaves.length + ∑ F' ∈ ℱ, F'.leaves.length :=
    Finset.sum_insert hF_not
  omega

end Vizing.Sec7Prog
