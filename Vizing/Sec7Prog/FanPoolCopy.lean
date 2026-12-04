module

public import Vizing.Sec7Prog.FanPoolDef
public import WordRAM.Syntax

/-!
# Copying a fan out of `FanPool` (`fanPoolCopyOutProg`)

Implements and verifies `fanPoolCopyOutProg`, which traverses the singly-linked leaf list of a
live fan slot `fid` in `FanPool` and copies its `(vertex, edge, color)` triples into flat
temporary buffers `(vBuf, eBuf, cBuf)` (in the exact layout expected by `rotateFanUProg`,
`vizingDamagedQueryProg`, and `zeroBuf3Prog`), returning `k = F.leaves.length` in
`O(|F| + 1)` time (`MeetsPriv`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.Sec7Prog

/-- Copy the `k` leaves of live fan slot `fid` out of `FanPool` into `vBuf[0..k-1]`,
`eBuf[0..k-1]`, `cBuf[0..k-1]`, and return `k`. -/
wram_def fanPoolCopyOutProg (fpH, fid, vBuf, eBuf, cBuf) {
  rec := mem[fpH + 6]
  lp := mem[fpH + 8]
  k := mem[rec + 12 * fid + 3]
  cur := mem[rec + 12 * fid + 4]
  for i in 0 .. k {
    nid := cur - 1
    base := lp + 4 * nid
    mem[vBuf + i] := mem[base]
    mem[eBuf + i] := mem[base + 1]
    mem[cBuf + i] := mem[base + 2]
    cur := mem[base + 3]
  }
  return k
}

/-- Specification of `fanPoolCopyOutProg`: fills `vBuf, eBuf, cBuf` (initially `Assn.free` of size
`cap ≥ F.leaves.length`) with `F`'s leaf vertices, edges, and colors, returning `F.leaves.length`
and leaving `fanPoolDS` unchanged. -/
def fanPoolCopyOutSpec (w : ℕ) :
    Spec (FanPoolCfg × EdgeGraph ℕ ℕ × Finset (VizingFan ℕ ℕ) ×
      (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) × Finset ℕ ×
      ℕ × ℕ × VizingFan ℕ ℕ × ℕ) where
  pre := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F, cap) args =>
    ⨆ (fpH : ℕ) (fid : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [fpH, fid, vBuf, eBuf, cBuf] ∧
        fid < cfg.m ∧ fanMap fid = some F ∧ F.leaves.length ≤ cap⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap
  post := fun (cfg, G, ℱ, fanMap, pref, S, fb, lb, F, cap) args k =>
    ⨆ (fpH : ℕ) (fid : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [fpH, fid, vBuf, eBuf, cBuf] ∧ k = F.leaves.length⌝ *
      fanPoolDS w fpH cfg G ℱ fanMap pref S fb lb *
      Assn.list vBuf (F.leafVertices ++ List.replicate (cap - k) 0) *
      Assn.list eBuf (F.leafEdges ++ List.replicate (cap - k) 0) *
      Assn.list cBuf (F.leafColors ++ List.replicate (cap - k) 0)

private theorem set_prefix_replicate {α : Type*} {xs : List α} {f : α → ℕ} {i cap : ℕ}
    (hi : i < xs.length) (hcap : xs.length ≤ cap) :
    ((xs.take i).map f ++ List.replicate (cap - i) 0).set i (f xs[i]) =
      (xs.take (i + 1)).map f ++ List.replicate (cap - (i + 1)) 0 := by
  have hlen : ((xs.take i).map f).length = i := by simp; omega
  have hsub : cap - i = (cap - (i + 1)) + 1 := by omega
  rw [List.set_append_right _ _ (by omega), hlen, Nat.sub_self, hsub,
    List.replicate_succ, List.set_cons_zero,
    List.take_succ_eq_append_getElem hi, List.map_append, List.map_singleton, List.append_assoc]
  rfl

theorem fanPoolCopyOutProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some fanPoolCopyOutProg) :
    MeetsPriv w p f ((fanPoolCopyOutSpec w).withCost fun x _ =>
      80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, ℱ, fanMap, pref, S, fb, lb, F, cap⟩ with hfid hmap hcap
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
  have hrec_len := hI.fanRecL_len
  have hlp_len := hI.leafPoolL_len
  have hnodes_len : (nodes fid).length = F.leaves.length := hI.nodes_len fid F hmap
  have hF_ne : F.leaves ≠ [] := (hI.fans_valid F (hI.fan_mem_F fid F hmap)).1
  have hF_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF_ne
  have h12_lt : 12 * fid + 4 < 2 ^ w := by have := hW.rec_lt; omega
  have hk_eq : fanRecL[12 * fid + 3]'(by omega) = F.leaves.length := by
    have hq := hI.fanRecL_eq fid hfid 3 (by omega)
    rw [List.getD_eq_getElem fanRecL 0 (by omega), hmap] at hq
    exact hq
  have hhead_eq : fanRecL[12 * fid + 4]'(by omega) = (nodes fid).headD 0 + 1 := by
    have hq := hI.fanRecL_eq fid hfid 4 (by omega)
    rw [List.getD_eq_getElem fanRecL 0 (by omega), hmap] at hq
    exact hq
  have hhead_getD : (nodes fid).headD 0 = (nodes fid).getD 0 0 := by
    cases hnd : nodes fid with
    | nil => simp
    | cons a t => simp
  sep_step; dsimp [FanPoolCfg.header] at hrec; subst hrec
  sep_step; dsimp [FanPoolCfg.header] at hlp; subst hlp
  sep_step; rw [hk_eq] at hk; rcases hk.symm with rfl
  sep_step; rw [hhead_eq, hhead_getD] at hcur; subst hcur
  unfold Assn.free
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[fpH, fid, vBuf, eBuf, cBuf, cfg.fanRec, cfg.leafPool, F.leaves.length, st.1, i, st.2.1, st.2.2],
      (),
      i ≤ F.leaves.length ∧
        st.1 = if i < F.leaves.length then (nodes fid).getD i 0 + 1 else 0,
      70 * (F.leaves.length - i) + 12,
      [Assn.list fpH (cfg.header fanFresh fanFreeTop leafFresh leafFreeTop),
       Assn.list cfg.fanRec fanRecL, Assn.list cfg.fanFree fanFreeL,
       Assn.list cfg.leafPool leafPoolL, Assn.list cfg.leafFree leafFreeL,
       idxSet cfg.activeFans cfg.m (liveFanIds cfg.m fanMap),
       Assn.list cfg.vFanId vFanIdL, Assn.list cfg.vFanPos vFanPosL,
       Assn.list cfg.edgeFan edgeFanL, Assn.list cfg.edgeFromV edgeFromVL,
       Assn.list cfg.edgePrevE edgePrevEL, Assn.list cfg.edgeNextE edgeNextEL,
       Assn.list vBuf ((F.leaves.take i).map FanLeaf.vertex ++ List.replicate (cap - i) 0),
       Assn.list eBuf ((F.leaves.take i).map FanLeaf.edge ++ List.replicate (cap - i) 0),
       Assn.list cBuf ((F.leaves.take i).map FanLeaf.color ++ List.replicate (cap - i) 0)]⟩)
    with ⟨curC, nidTmp, baseTmp⟩
  · -- Loop body: leaf `i < F.leaves.length`
    have hcur_eq : curC = if i < F.leaves.length then (nodes fid).getD i 0 + 1 else 0 := by assumption
    simp only [hhi, ↓reduceIte] at hcur_eq
    set nd := (nodes fid).getD i 0 with hnd_def
    have hnd_mem : nd ∈ nodes fid := by
      rw [hnd_def, List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem (by omega)
    have hnd_lt : nd < 2 * cfg.m := lt_of_lt_of_le (hI.nodes_lt fid hfid nd hnd_mem) hI.leafFresh_le
    have h4nd_lt : 4 * nd + 3 < 2 ^ w := by have := hW.rec_lt; omega
    have hlive := hI.leafPool_live fid hfid F hmap i hhi
    have hv_eq : leafPoolL[4 * nd]'(by omega) = F.leaves[i].vertex := by
      have := hlive.1; rwa [List.getD_eq_getElem leafPoolL 0 (by omega)] at this
    have he_eq : leafPoolL[4 * nd + 1]'(by omega) = F.leaves[i].edge := by
      have := hlive.2.1; rwa [List.getD_eq_getElem leafPoolL 0 (by omega)] at this
    have hc_eq : leafPoolL[4 * nd + 2]'(by omega) = F.leaves[i].color := by
      have := hlive.2.2.1; rwa [List.getD_eq_getElem leafPoolL 0 (by omega)] at this
    have hnx_eq : leafPoolL[4 * nd + 3]'(by omega) =
        if i + 1 < F.leaves.length then (nodes fid).getD (i + 1) 0 + 1 else 0 := by
      have := hlive.2.2.2; rwa [List.getD_eq_getElem leafPoolL 0 (by omega)] at this
    have hlen_v : ((F.leaves.take i).map FanLeaf.vertex ++ List.replicate (cap - i) 0).length = cap := by
      simp; omega
    have hlen_e : ((F.leaves.take i).map FanLeaf.edge ++ List.replicate (cap - i) 0).length = cap := by
      simp; omega
    have hlen_c : ((F.leaves.take i).map FanLeaf.color ++ List.replicate (cap - i) 0).length = cap := by
      simp; omega
    rw [hcur_eq]
    sep_step
    sep_step; subst hbase
    sep_step; sep_step; sep_step
    rw [hv_eq, he_eq, hc_eq,
      set_prefix_replicate hhi hcap, set_prefix_replicate hhi hcap, set_prefix_replicate hhi hcap]
    sep_step
  · -- After loop: `i = F.leaves.length`
    rw [List.take_length]
    sep_apply fanPoolDS_intro hI hW hfB hlB
    sep_step

end Vizing.Sec7Prog
