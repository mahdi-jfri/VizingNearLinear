module

public import Vizing.FanProg.UAvoidFanProg
public import Vizing.Sec7Prog.FanPoolInsert
public import Vizing.Sec7Prog.PruneCase3Prog

/-!
# `Prune-Vizing-Fans` Program (`Vizing/Sec7Prog/PruneProg.lean`)

Implements and verifies `Prune-Vizing-Fans` (Section 7.1, Lemmas 7.1–7.4) as deterministic
Word-RAM procedures under `rdictOracle w dp isPriv`:
* `copyUEdgesOfColorProg` (`MeetsPriv`, `O(|E_α(U)| + 1)`): extracts `(u, v, e)` for all
  `α`-primed u-edges in `U` into `(ueU, ueV, ueE)` before mutating `U`.
* `pruneStepProg` (`OMeets`, `O(Δ + 1)`): one iteration of `Prune-Vizing-Fans` (Case 1,
  Disjoint insertion, Case 2, Case 3).
* `pruneVizingFansProg` (`OMeets`, `O(Δ · |E_α(U)| + 1)`): full `Prune-Vizing-Fans(U, α)`
  returning `fanPoolDS` populated with a good fan set `ℱ` (`G.IsGoodFanSet cCfg.κ χ' U' α ℱ`),
  all prefix paths empty (`S = ∅`), watermarks `(fb, lb) = (|E_α(U)|, Δ · |E_α(U)|)`, and
  all scratch arrays returned zeroed (`Assn.free`).
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph
open scoped WordRAM.Sep

/-! ### Pure degree bound for Vizing fans -/

theorem isVizingFan_length_le_deg {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) :
    F.leaves.length ≤ G.deg F.center := by
  have hnd : F.leafEdges.Nodup := hF.leafEdges_nodup
  have hsub : F.leafEdges.toFinset ⊆ G.edges.filter (fun e => F.center ∈ G.ends e) := by
    intro e he
    rw [List.mem_toFinset, VizingFan.leafEdges, List.mem_map] at he
    obtain ⟨l, hl, rfl⟩ := he
    have hm := hF.leaf_edges_mem l hl
    exact Finset.mem_filter.mpr ⟨hm.1, hm.2 ▸ Sym2.mem_mk_left _ _⟩
  calc F.leaves.length = F.leafEdges.length := by simp [VizingFan.leafEdges]
    _ = F.leafEdges.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (G.edges.filter (fun e => F.center ∈ G.ends e)).card := Finset.card_le_card hsub
    _ = G.deg F.center := rfl

/-! ### `copyUEdgesOfColorProg`: snapshot `E_α(U)` as `(ueU, ueV, ueE)` -/

/-- Copy all `α`-primed u-edges of `U` as triples `(u, v, e)` into `ueU[0..cnt-1]`,
`ueV[0..cnt-1]`, `ueE[0..cnt-1]`, zeroing `snapBuf` and `compBuf`, and return `cnt`. -/
wram_def copyUEdgesOfColorProg (fCopyColor fReadComp fZeroBuf1 : ℕ)
    (uH, alpha, snapBuf, compBuf, ueU, ueV, ueE) {
  cnt := fCopyColor(uH, alpha, snapBuf)
  for t in 0 .. cnt {
    cid := mem[snapBuf + t]
    knd := fReadComp(uH, cid, compBuf)
    u := mem[compBuf + 1]
    v := mem[compBuf + 2]
    e := mem[compBuf + 4]
    mem[ueU + t] := u
    mem[ueV + t] := v
    mem[ueE + t] := e
  }
  d1 := fZeroBuf1(snapBuf, cnt)
  d2 := fZeroBuf1(compBuf, 8)
  return cnt
}

structure CopyUEdgesCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ds : DictState
  α : ℕ

def copyUEdgesOfColorSpec (w : ℕ) : Spec CopyUEdgesCtx where
  pre := fun x args =>
    ⨆ (uH : ℕ) (snapBuf : ℕ) (compBuf : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ),
      ⌜args = [uH, x.α, snapBuf, compBuf, ueU, ueV, ueE] ∧ x.α ≤ x.uCfg.κ⌝ *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap x.ds *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m
  post := fun x args cnt =>
    ⨆ (uH : ℕ) (snapBuf : ℕ) (compBuf : ℕ) (ueU : ℕ) (ueV : ℕ) (ueE : ℕ)
      (usL : List ℕ) (vsL : List ℕ) (esL : List ℕ),
      ⌜args = [uH, x.α, snapBuf, compBuf, ueU, ueV, ueE] ∧
        cnt = (uEdgesOfColor x.U x.α).card ∧
        usL.length = x.cCfg.m ∧ vsL.length = x.cCfg.m ∧ esL.length = x.cCfg.m ∧
        (∀ j, cnt ≤ j → j < x.cCfg.m → usL.getD j 0 = 0 ∧ vsL.getD j 0 = 0 ∧ esL.getD j 0 = 0) ∧
        ∃ es : List (UEdge ℕ ℕ),
          es.length = cnt ∧ es.Nodup ∧ es.toFinset = uEdgesOfColor x.U x.α ∧
          (∀ (t : ℕ) (ht : t < es.length),
            es[t].color = x.α ∧
            usL.getD t 0 = es[t].center ∧ vsL.getD t 0 = es[t].leaf ∧ esL.getD t 0 = es[t].edge)⌝ *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap x.ds *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.list ueU usL * Assn.list ueV vsL * Assn.list ueE esL

structure CopyUEdgesInv (m : ℕ) (es : List (UEdge ℕ ℕ)) (t : ℕ) (usL vsL esL : List ℕ) : Prop where
  t_le : t ≤ es.length
  us_len : usL.length = m
  vs_len : vsL.length = m
  es_len : esL.length = m
  filled : ∀ (j : ℕ) (hj : j < t),
    usL.getD j 0 = (es[j]'(by omega)).center ∧
    vsL.getD j 0 = (es[j]'(by omega)).leaf ∧
    esL.getD j 0 = (es[j]'(by omega)).edge
  tail_z : ∀ j, t ≤ j → j < m → usL.getD j 0 = 0 ∧ vsL.getD j 0 = 0 ∧ esL.getD j 0 = 0

private theorem copyUEdgesInv_step {m : ℕ} {es : List (UEdge ℕ ℕ)} {t : ℕ}
    {usL vsL esL : List ℕ} (hinv : CopyUEdgesInv m es t usL vsL esL)
    (ht : t < es.length) (htm : es.length ≤ m) :
    CopyUEdgesInv m es (t + 1)
      (usL.set t es[t].center) (vsL.set t es[t].leaf) (esL.set t es[t].edge) := by
  refine
    { t_le := by omega
      us_len := by simp [hinv.us_len]
      vs_len := by simp [hinv.vs_len]
      es_len := by simp [hinv.es_len]
      filled := fun j hj => by
        by_cases hjt : j = t
        · subst hjt
          exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.us_len]; omega), List.getElem_set_self],
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.vs_len]; omega), List.getElem_set_self],
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.es_len]; omega), List.getElem_set_self]⟩
        · have hprev := hinv.filled j (by omega)
          exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.us_len]; omega),
                List.getElem_set_ne (by omega : t ≠ j),
                ← List.getD_eq_getElem usL 0 (by rw [hinv.us_len]; omega)]; exact hprev.1,
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.vs_len]; omega),
                List.getElem_set_ne (by omega : t ≠ j),
                ← List.getD_eq_getElem vsL 0 (by rw [hinv.vs_len]; omega)]; exact hprev.2.1,
            by rw [List.getD_eq_getElem _ _ (by simp [hinv.es_len]; omega),
                List.getElem_set_ne (by omega : t ≠ j),
                ← List.getD_eq_getElem esL 0 (by rw [hinv.es_len]; omega)]; exact hprev.2.2⟩
      tail_z := fun j hj1 hj2 => by
        have hprev := hinv.tail_z j (by omega) hj2
        exact ⟨by rw [List.getD_eq_getElem _ _ (by simp [hinv.us_len]; omega),
              List.getElem_set_ne (by omega : t ≠ j),
              ← List.getD_eq_getElem usL 0 (by rw [hinv.us_len]; omega)]; exact hprev.1,
          by rw [List.getD_eq_getElem _ _ (by simp [hinv.vs_len]; omega),
              List.getElem_set_ne (by omega : t ≠ j),
              ← List.getD_eq_getElem vsL 0 (by rw [hinv.vs_len]; omega)]; exact hprev.2.1,
          by rw [List.getD_eq_getElem _ _ (by simp [hinv.es_len]; omega),
              List.getElem_set_ne (by omega : t ≠ j),
              ← List.getD_eq_getElem esL 0 (by rw [hinv.es_len]; omega)]; exact hprev.2.2⟩ }

theorem copyUEdgesOfColorProg_meetsPriv {w : ℕ} {p : Program}
    {f fCopyColor fReadComp fZeroBuf1 : ℕ}
    (hp : p.procs[f]? = some (copyUEdgesOfColorProg fCopyColor fReadComp fZeroBuf1))
    (hCopyColor : MeetsPriv w p fCopyColor
      ((uEdgesOfColorCopySpec w).withCost fun (_, uCfg, _, _, _, idMap, _, alpha, _) _ =>
        30 * (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card + 55))
    (hReadComp : MeetsPriv w p fReadComp ((uReadCompSpec w).withCost fun _ _ => 95))
    (hZeroBuf1 : MeetsPriv w p fZeroBuf1 (zeroBuf1Spec.withCost fun x _ => 25 * x.2 + 20)) :
    MeetsPriv w p f ((copyUEdgesOfColorSpec w).withCost fun x _ =>
      220 * (uEdgesOfColor x.U x.α).card + 340) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hCopyColor' := hCopyColor isPriv
  have hReadComp' := hReadComp isPriv
  have hZeroBuf1' := hZeroBuf1 isPriv
  sep_enter x with hα_le
  -- Extract `UCompInv` to relate `bucketSet` cardinality to `(uEdgesOfColor x.U x.α).card`.
  sep_apply uCompDS_eq w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap x.ds
  have hUI : UCompInv x.cCfg x.uCfg x.G x.U x.idMap x.ds freshId freeTop compRecL freeL ownerL := h
  have hUW : UCompWordOk w x.cCfg x.uCfg := h_1
  have hm_eq : x.uCfg.m = x.cCfg.m := hUI.m_eq
  have hbucket_card : (bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α).card =
      (uEdgesOfColor x.U x.α).card := by
    have hnd := (bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α).nodup_toList
    have hfin := Finset.toList_toFinset (bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α)
    have ⟨hmap_nd, hmap_fin, _⟩ := bucketIds_to_uEdgesOfColor hUI hnd hfin
    rw [← hmap_fin, List.toFinset_card_of_nodup hmap_nd, List.length_map, Finset.length_toList]
  have hbucket_le_m : (bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α).card ≤ x.cCfg.m := by
    have hsub : bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α ⊆ Finset.range x.uCfg.m :=
      Finset.filter_subset _ _
    have hc := Finset.card_le_card hsub; rw [Finset.card_range] at hc; omega
  sep_apply uCompDS_intro hUI hUW
  sep_words
  have h1_lt : 1 < 2 ^ w := by omega
  have h8_lt : 8 < 2 ^ w := by omega
  have hrep_le : (bucketSet x.uCfg.m (ueBucket x.uCfg.m x.idMap) x.α).card ≤
      (List.replicate x.cCfg.m 0).length := by simp [hbucket_le_m]
  have hrep_eq : Assn.free snapBuf x.cCfg.m = Assn.list snapBuf (List.replicate x.cCfg.m 0) := rfl
  have hcomp_eq : Assn.free compBuf 8 = Assn.list compBuf (List.replicate 8 0) := rfl
  have hueU_eq : Assn.free ueU x.cCfg.m = Assn.list ueU (List.replicate x.cCfg.m 0) := rfl
  have hueV_eq : Assn.free ueV x.cCfg.m = Assn.list ueV (List.replicate x.cCfg.m 0) := rfl
  have hueE_eq : Assn.free ueE x.cCfg.m = Assn.list ueE (List.replicate x.cCfg.m 0) := rfl
  sep_apply hrep_eq; sep_apply hcomp_eq; sep_apply hueU_eq; sep_apply hueV_eq; sep_apply hueE_eq
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.ds, x.α, List.replicate x.cCfg.m 0) with
    hls_len hls_nd hls_fin
  rw [hbucket_card] at hls_len
  set getUE := fun id => match x.idMap id with | some (.edge e) => e | _ => ⟨0, 0, 0, 0⟩
  have ⟨hes_nd, hes_fin, hget⟩ := bucketIds_to_uEdgesOfColor hUI hls_nd hls_fin
  set es := ls.map getUE with hes_def
  have hes_len : es.length = (uEdgesOfColor x.U x.α).card := by simp [hes_def, hls_len]
  set snapL := ls ++ (List.replicate x.cCfg.m 0).drop ls.length with hsnapL_def
  have hsnap_len : snapL.length = x.cCfg.m := by simp [hsnapL_def, hls_len]; omega
  have hsnap_z : ∀ j, (uEdgesOfColor x.U x.α).card ≤ j → j < snapL.length → snapL.getD j 0 = 0 := by
    intro j hj1 hj2
    rw [List.getD_eq_getElem _ _ hj2]
    simp only [hsnapL_def, List.getElem_append_right (by omega : ls.length ≤ j),
      List.getElem_drop, List.getElem_replicate]
  have hinit_inv : CopyUEdgesInv x.cCfg.m es 0
      (List.replicate x.cCfg.m 0) (List.replicate x.cCfg.m 0) (List.replicate x.cCfg.m 0) :=
    ⟨Nat.zero_le _, by simp, by simp, by simp, fun _ h => by omega,
     fun j _ hj => by
       rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]; exact ⟨rfl, rfl, rfl⟩⟩
  rw [hls_len]
  sep_for (fun t (st : List ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[uH, x.α, snapBuf, compBuf, ueU, ueV, ueE, (uEdgesOfColor x.U x.α).card, t,
        st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2, 0, 0],
      (),
      st.1.length = 8 ∧ CopyUEdgesInv x.cCfg.m es t st.2.1 st.2.2.1 st.2.2.2.1,
      155 * ((uEdgesOfColor x.U x.α).card - t) + 25 * (uEdgesOfColor x.U x.α).card + 260,
      [uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap x.ds,
       Assn.list snapBuf snapL, Assn.list compBuf st.1,
       Assn.list ueU st.2.1, Assn.list ueV st.2.2.1, Assn.list ueE st.2.2.2.1]⟩)
    with ⟨compCur, usCur, vsCur, esCur, cidTmp, kndTmp, uTmp, vTmp, eTmp⟩
  · -- Loop body: `t < (uEdgesOfColor x.U x.α).card`
    have hcomp_len : compCur.length = 8 := by assumption
    have hinv_c : CopyUEdgesInv x.cCfg.m es t usCur vsCur esCur := by assumption
    have hcid_eq : snapL[t]'(by omega) = ls[t]'(by omega) := by
      simp [hsnapL_def, List.getElem_append_left (by omega : t < ls.length)]
    have hcid_mem : ls[t]'(by omega) ∈ ls := List.getElem_mem (by omega)
    have ⟨hcid_lt, hcid_map, _⟩ := hget _ hcid_mem
    have hest : es[t]'(by omega) = getUE (ls[t]'(by omega)) := by simp [hes_def]
    have hus_len := hinv_c.us_len; have hvs_len := hinv_c.vs_len; have hesCur_len := hinv_c.es_len
    sep_step; rw [hcid_eq]
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.ds, compCur)
    rw [hcid_map]; dsimp only [compRecord]
    sep_step; subst hu
    sep_step; subst hv
    sep_step; subst he
    sep_step; sep_step; sep_step
    have hstep := copyUEdgesInv_step hinv_c (by omega) (by omega)
    rw [hest] at hstep
    exact hstep
  · -- After loop: zero `snapBuf` and `compBuf`
    have hcomp_len : compCur.length = 8 := by assumption
    have hinv_end : CopyUEdgesInv x.cCfg.m es (uEdgesOfColor x.U x.α).card usCur vsCur esCur := by
      assumption
    have hsnap_le : (uEdgesOfColor x.U x.α).card ≤ snapL.length := by omega
    have h8_le : 8 ≤ compCur.length := by omega
    have hcomp_z : ∀ j, 8 ≤ j → j < compCur.length → compCur.getD j 0 = 0 := fun _ h1 h2 => by omega
    sep_step from (snapL, (uEdgesOfColor x.U x.α).card)
    rw [hsnap_len]
    sep_step from (compCur, 8)
    rw [hcomp_len]
    have htail := fun j hj1 hj2 => hinv_end.tail_z j hj1 hj2
    have hex_es : ∃ es' : List (UEdge ℕ ℕ),
        es'.length = (uEdgesOfColor x.U x.α).card ∧ es'.Nodup ∧
        es'.toFinset = uEdgesOfColor x.U x.α ∧
        (∀ (t : ℕ) (ht : t < es'.length),
          es'[t].color = x.α ∧
          usCur.getD t 0 = es'[t].center ∧ vsCur.getD t 0 = es'[t].leaf ∧ esCur.getD t 0 = es'[t].edge) := by
      refine ⟨es, hes_len, hes_nd, hes_fin, fun t ht => ?_⟩
      have hf := hinv_end.filled t (by omega)
      have hcol : es[t].color = x.α := by
        have hm : ls[t]'(by omega) ∈ ls := List.getElem_mem (by omega)
        simp only [hes_def, List.getElem_map]
        exact (hget _ hm).2.2
      exact ⟨hcol, hf.1, hf.2.1, hf.2.2⟩
    have hus_l := hinv_end.us_len; have hvs_l := hinv_end.vs_len; have hes_l := hinv_end.es_len
    sep_step

/-! ### `pruneStepProg`: one step of `Prune-Vizing-Fans` -/

/-- Process one `α`-primed u-edge `e_i = (ui, vi, ei, alpha)` in `Prune-Vizing-Fans`. -/
wram_def pruneStepProg
    (fLookupVert fLookupPos fCase1 fUAvoidFan fFindHit fFanIns fZeroBuf3 fCase2 fCase3 : ℕ)
    (cH, uH, fpH, ui, vi, ei, alpha, vBuf, eBuf, cBuf, seenColor) {
  id1 := fLookupVert(fpH, ui)
  if 0 < id1 {
    fidJ := id1 - 1
    posJ := fLookupPos(fpH, ui)
    q := posJ - 1
    d1 := fCase1(cH, uH, fpH, ui, vi, ei, alpha, fidJ, q, vBuf, eBuf, cBuf)
    return 0
  } else {
    ki := fUAvoidFan(cH, uH, ui, vi, ei, vBuf, eBuf, cBuf, seenColor)
    hit := fFindHit(fpH, ki, vBuf)
    if hit == ki {
      fidI := fFanIns(fpH, ui, alpha, ki, vBuf, eBuf, cBuf)
      d2 := fZeroBuf3(vBuf, eBuf, cBuf, ki)
      return 0
    } else {
      wv := mem[vBuf + hit]
      id2 := fLookupVert(fpH, wv)
      fidJ := id2 - 1
      posJ := fLookupPos(fpH, wv)
      if posJ == 0 {
        d3 := fCase2(cH, uH, fpH, ui, vi, ei, alpha, ki, hit, fidJ, vBuf, eBuf, cBuf)
        return 0
      } else {
        q := posJ - 1
        d4 := fCase3(cH, uH, fpH, ui, vi, ei, alpha, ki, hit, fidJ, q, vBuf, eBuf, cBuf)
        return 0
      }
    }
  }
}

structure PruneStepCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  cap : ℕ

structure PruneStepPre (x : PruneStepCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  cap_ge : x.degBound ≤ x.cap
  inv : PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem) x.χ x.U x.ℱ
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  pref_empty : ∀ F ∈ x.ℱ, x.pref F = []

def pruneStepSpec (w : ℕ) : OSpec DictState PruneStepCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, vBuf, eBuf, cBuf, seenColor] ∧
        PruneStepPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref ∅ x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1)
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (ℱ' : Finset (VizingFan ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, vBuf, eBuf, cBuf, seenColor] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' ℱ' ∧
        (∀ F ∈ ℱ', pref' F = [])⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G ℱ' fanMap' pref' ∅ (x.fb + 1) (x.lb + x.degBound) *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1)

theorem pruneStepProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fLookupVert fLookupPos fCase1 fUAvoidFan fFindHit fFanIns fZeroBuf3 fCase2 fCase3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (pruneStepProg fLookupVert fLookupPos fCase1 fUAvoidFan fFindHit fFanIns fZeroBuf3 fCase2 fCase3))
    (isPriv : ℕ → Bool)
    (hLookupVert : OMeets (rdictOracle w dp isPriv) w p fLookupVert
      (((fanPoolLookupVertSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hLookupPos : OMeets (rdictOracle w dp isPriv) w p fLookupPos
      (((fanPoolLookupPosSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCase1 : OMeets (rdictOracle w dp isPriv) w p fCase1
      ((pruneCase1Spec w).withCost fun x _ => 2815 * x.F_j.leaves.length + 8950))
    (hUAvoidFan : OMeets (rdictOracle w dp isPriv) w p fUAvoidFan
      ((uAvoidingVizingFanSpec w).withCost fun x _ =>
        400 * x.2.2.1.deg x.2.2.2.2.2.2.1.center + 320))
    (hFindHit : OMeets (rdictOracle w dp isPriv) w p fFindHit
      (((pruneFindHitSpec w).withCost fun x _ => 65 * x.Fi.leaves.length + 35).toOSpec DictState))
    (hFanIns : OMeets (rdictOracle w dp isPriv) w p fFanIns
      (((fanPoolInsertSpec w).withCost fun x _ =>
        195 * x.2.2.2.2.2.2.2.2.1.leaves.length + 470).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState))
    (hCase2 : OMeets (rdictOracle w dp isPriv) w p fCase2
      ((pruneCase2Spec w).withCost fun x _ =>
        2615 * x.F_i.leaves.length + 125 * x.F_j.leaves.length + 9050))
    (hCase3 : OMeets (rdictOracle w dp isPriv) w p fCase3
      ((pruneCase3Spec w).withCost fun x _ =>
        2615 * x.F_i.leaves.length + 2815 * x.F_j.leaves.length + 11700)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneStepSpec w).withCost fun x _ => 5950 * x.degBound + 12450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hhei_U : UComponent.edge x.e_i ∈ x.U := hPre.inv.rem_mem x.e_i (List.mem_cons_self ..)
  have hei_val := hPre.inv.sep.1 (.edge x.e_i) hhei_U
  have hui_lt_c : x.e_i.center < x.cCfg.n := hPre.ends_lt _ hei_val.1 _ (hei_val.2.1 ▸ Sym2.mem_mk_left _ _)
  have hui_lt_fp : x.e_i.center < x.fpCfg.n := by rw [hPre.n_eq]; exact hui_lt_c
  have hui_act : x.e_i.center ∈ activeVerts x.G x.cCfg.n :=
    mem_activeVerts.mpr ⟨hui_lt_c, Finset.card_pos.mpr ⟨x.e_i.edge,
      Finset.mem_filter.mpr ⟨hei_val.1, hei_val.2.1 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
  have hdeg_ui : x.G.deg x.e_i.center ≤ x.degBound := hPre.deg_le _ hui_act
  have hdeg_cap : x.G.deg x.e_i.center ≤ x.cap := le_trans hdeg_ui hPre.cap_ge
  have hfan_len_le : ∀ F ∈ x.ℱ, F.leaves.length ≤ x.degBound := by
    intro F hF
    have hV := (hPre.inv.fans_valid F hF).1.1
    have h0 := hV.leaf_edges_mem (F.leaves[0]'(List.length_pos_iff.mpr hV.nonempty)) (List.getElem_mem _)
    have hc_lt : F.center < x.cCfg.n := hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    have hc_act : F.center ∈ activeVerts x.G x.cCfg.n :=
      mem_activeVerts.mpr ⟨hc_lt, Finset.card_pos.mpr ⟨_,
        Finset.mem_filter.mpr ⟨h0.1, h0.2 ▸ Sym2.mem_mk_left _ _⟩⟩⟩
    exact le_trans (isVizingFan_length_le_deg hV) (hPre.deg_le _ hc_act)
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb) with hid1_0 hid1_pos
  sep_step
  · -- Case 1: `0 < id1`
    have hpos : 0 < id1 := by wr_omega
    obtain ⟨F_j, hfidJ_some, hFj_mem, hui_in_Fj, hfidJ_lt⟩ := hid1_pos hpos
    have hFj_len : F_j.leaves.length ≤ x.degBound := hfan_len_le F_j hFj_mem
    have hne_c : x.e_i.center ≠ F_j.center :=
      case1_center_ne hPre.inv hPre.nodup hPre.col_i hFj_mem
    sep_step
    sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb) with _ _ hpos_all
    have ⟨hpos_0, hpos_pos⟩ := hpos_all (id1 - 1) F_j hfidJ_some hui_in_Fj
    have hpos_gt0 : 0 < posJ := Nat.pos_of_ne_zero (fun h0 => hne_c (hpos_0.mp h0))
    obtain ⟨hq_lt, hleaf_v⟩ := hpos_pos hpos_gt0
    sep_step
    let c1Ctx : PruneCase1Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
       x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb, x.e_i, F_j, x.cap⟩
    have hc1Pre : PruneCase1Pre c1Ctx (id1 - 1) (posJ - 1) :=
      ⟨hPre.m_eq, hPre.inv, hPre.nodup, hPre.col_i, hfidJ_lt, hfidJ_some, hFj_mem,
       hPre.pref_empty F_j hFj_mem, hq_lt, hleaf_v, le_trans hFj_len hPre.cap_ge⟩
    sep_step from c1Ctx
    dsimp only [c1Ctx] at *
    sep_apply fanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound) (by omega) (by omega)
    have hpref' : ∀ F ∈ x.ℱ.erase F_j, x.pref F = [] := fun F hF =>
      hPre.pref_empty F (Finset.mem_of_mem_erase hF)
    sep_step
  · -- `id1 = 0`: `u_i` is not in any kept fan; build `F_i`
    have hid1_eq0 : id1 = 0 := by wr_omega
    have hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices := hid1_0.mp hid1_eq0
    have hsimp := hPre.simp
    have hsep := hPre.inv.sep
    have hdeg_ok := hPre.deg_ok
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.e_i, x.cap) with
      _ _ hFi_avoid hFi_edge hki_cap hki_eq
    subst hki_eq
    have hFi_len : F.leaves.length ≤ x.degBound := by
      have h1 := isVizingFan_length_le_deg hFi_avoid.1
      rw [hFi_edge.1] at h1; exact le_trans h1 hdeg_ui
    have hFi_fp : FanPoolValidFan x.fpCfg F :=
      FanPoolValidFan.of_isVizingFan (by rw [hPre.m_eq]; exact hE)
        (fun e he v hv => by rw [hPre.n_eq]; exact hPre.ends_lt e he v hv) hFi_avoid.1
    have ⟨hlei_len, hlci_len, hlvi_len, hbufi_eq, hbufi_zv, hbufi_ze, hbufi_zc⟩ := leafBuf_getD hki_cap
    have hvs_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
        (F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0).getD i 0 = F.leaves[i].vertex := by
      intro i hi
      rw [List.getD_eq_getElem _ _ (by omega), List.getElem_append_left (by simp [VizingFan.leafVertices]; omega)]
      simp [VizingFan.leafVertices]
    let fhCtx : PruneFindHitCtx :=
      ⟨x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb, F,
       F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0⟩
    have hfh_len : F.leaves.length ≤ fhCtx.vsL.length := by simp [fhCtx, hlvi_len, hki_cap]
    sep_step from fhCtx with hhit_le hhit_prev hhit_mem
    dsimp only [fhCtx] at *
    sep_step
    · -- Disjoint case: `hit == F.leaves.length`
      have hhit_eq : hit = F.leaves.length := by wr_omega
      have hdisj : ∀ F' ∈ x.ℱ, F.VertexDisjoint F' := by
        intro F' hF' v hv hv'
        rw [VizingFan.vertices, List.mem_cons] at hv
        rcases hv with rfl | hvl
        · exact hu_not F' hF' (hFi_edge.1 ▸ hv')
        · rw [VizingFan.leafVertices, List.mem_map] at hvl
          obtain ⟨l, hl, rfl⟩ := hvl
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hl
          exact hhit_prev r hr (by omega) F' hF' hv'
      have hE_fp' : x.G.edges = Finset.range x.fpCfg.m := by rw [hPre.m_eq]; exact hE
      have ⟨hcard_lt, hsum_le⟩ := fanPool_capacity_of_disjoint hE_fp'
        hFi_avoid.1 (fun F' hF' => (hPre.inv.fans_valid F' hF').1.1) hPre.inv.fans_disj hdisj
      have hFi_c : x.e_i.center = F.center := hFi_edge.1.symm
      have hFi_p : x.α = F.prime := hPre.col_i.symm.trans hFi_edge.2.1.symm
      have hbuf3_eq : ∀ (i : ℕ) (hi : i < F.leaves.length),
          (F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0).getD i 0 = F.leaves[i].vertex ∧
          (F.leafEdges ++ List.replicate (x.cap - F.leaves.length) 0).getD i 0 = F.leaves[i].edge ∧
          (F.leafColors ++ List.replicate (x.cap - F.leaves.length) 0).getD i 0 = F.leaves[i].color :=
        fun i hi => ⟨hvs_eq i hi, (hbufi_eq i hi).1, (hbufi_eq i hi).2⟩
      have hle1 : F.leaves.length ≤ (F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0).length := by omega
      have hle2 : F.leaves.length ≤ (F.leafEdges ++ List.replicate (x.cap - F.leaves.length) 0).length := by omega
      have hle3 : F.leaves.length ≤ (F.leafColors ++ List.replicate (x.cap - F.leaves.length) 0).length := by omega
      rw [hFi_c, hFi_p]
      sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb, F,
          F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0,
          F.leafEdges ++ List.replicate (x.cap - F.leaves.length) 0,
          F.leafColors ++ List.replicate (x.cap - F.leaves.length) 0)
      sep_step from (F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0,
          F.leafEdges ++ List.replicate (x.cap - F.leaves.length) 0,
          F.leafColors ++ List.replicate (x.cap - F.leaves.length) 0, F.leaves.length)
      rw [hlvi_len, hlei_len, hlci_len, ← hFi_c, ← hFi_p]
      sep_apply fanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound) le_rfl (by omega)
      have hinv' := pruneProgInv_step_disjoint hPre.inv hPre.col_i hFi_avoid hFi_edge hdisj
      have hpref' : ∀ F' ∈ insert F x.ℱ, Function.update x.pref F [] F' = [] := by
        intro F' hF'; rcases Finset.mem_insert.mp hF' with rfl | h'
        · simp
        · by_cases heq : F' = F
          · subst heq; simp
          · rw [Function.update_of_ne heq]; exact hPre.pref_empty F' h'
      sep_step
    · -- Hit case (`hit < F.leaves.length`): Case 2 or Case 3
      have hhit_lt : hit < F.leaves.length := by wr_omega
      obtain ⟨F_hit, hFhit_mem, hw_in_Fhit⟩ := hhit_mem hhit_lt
      have hw_eq : (F.leafVertices ++ List.replicate (x.cap - F.leaves.length) 0)[hit]'(by omega) =
          F.leaves[hit].vertex := by
        have := hvs_eq hit hhit_lt; rwa [List.getD_eq_getElem _ 0 (by omega)] at this
      have hw_lt_fp : F.leaves[hit].vertex < x.fpCfg.n := hFi_fp.2.2.1 _ (by
        rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hhit_lt, rfl⟩))
      sep_step; rw [hw_eq] at hwv; subst hwv
      sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb) with hid2_0 hid2_pos
      have hid2_gt0 : 0 < id2 := Nat.pos_of_ne_zero (fun h0 => hid2_0.mp h0 F_hit hFhit_mem hw_in_Fhit)
      obtain ⟨F_j, hfidJ_some, hFj_mem, hw_in_Fj, hfidJ_lt⟩ := hid2_pos hid2_gt0
      have hFj_len : F_j.leaves.length ≤ x.degBound := hfan_len_le F_j hFj_mem
      sep_step
      sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb) with _ _ hpos2_all
      have ⟨hpos2_0, hpos2_pos⟩ := hpos2_all (id2 - 1) F_j hfidJ_some hw_in_Fj
      sep_step
      · -- Case 2: `posJ == 0`, so `F.leaves[hit].vertex = F_j.center`
        have hw_c : F.leaves[hit].vertex = F_j.center := hpos2_0.mp (by wr_omega)
        let c2Ctx : PruneCase2Ctx :=
          ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
           x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb, x.e_i, F, F_j, x.cap⟩
        have hc2Pre : PruneCase2Pre c2Ctx hit (id2 - 1) :=
          ⟨hPre.m_eq, hPre.inv, hPre.nodup, hPre.col_i, hFi_avoid, hFi_edge, hu_not,
           hfidJ_lt, hfidJ_some, hFj_mem, hPre.pref_empty F_j hFj_mem, hhit_lt,
           fun r hr => hhit_prev r (by omega) hr, hw_c, hki_cap⟩
        sep_step from c2Ctx
        dsimp only [c2Ctx] at *
        sep_apply fanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound) (by omega) (by omega)
        have hpref' : ∀ F' ∈ x.ℱ.erase F_j, x.pref F' = [] := fun F' hF' =>
          hPre.pref_empty F' (Finset.mem_of_mem_erase hF')
        sep_step
      · -- Case 3: `0 < posJ`, so `F.leaves[hit].vertex = F_j.leaves[posJ - 1].vertex`
        have hpos2_gt0 : 0 < posJ := by wr_omega
        obtain ⟨hq_lt, hleaf_jv⟩ := hpos2_pos hpos2_gt0
        sep_step
        let c3Ctx : PruneCase3Ctx :=
          ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
           x.ℱ, x.fanMap, x.pref, ∅, x.fb, x.lb, x.e_i, F, F_j, x.cap⟩
        have hc3Pre : PruneCase3Pre c3Ctx hit (id2 - 1) (posJ - 1) :=
          ⟨hPre.n_eq, hPre.m_eq, hPre.deg_ok, hPre.inv, hPre.nodup, hPre.col_i, hFi_avoid, hFi_edge,
           hFi_fp, hu_not, hfidJ_lt, hfidJ_some, hFj_mem, hPre.pref_empty F_j hFj_mem,
           hhit_lt, hq_lt, fun r hr => hhit_prev r (by omega) hr, hleaf_jv, hki_cap,
           le_trans hFj_len hPre.cap_ge⟩
        sep_step from c3Ctx
        dsimp only [c3Ctx] at *
        sep_apply fanPoolDS_mono_bounds (fb₂ := x.fb + 1) (lb₂ := x.lb + x.degBound) (by omega) (by omega)
        have hpref' : ∀ F' ∈ x.ℱ.erase F_j, x.pref F' = [] := fun F' hF' =>
          hPre.pref_empty F' (Finset.mem_of_mem_erase hF')
        sep_step

/-! ### `pruneVizingFansProg`: full `Prune-Vizing-Fans(U, α)` (Lemmas 7.1–7.4) -/

/-- Full Word-RAM implementation of `Prune-Vizing-Fans(U, α)` (Section 7.1): given an empty
initialized `FanPool`, snapshots `E_α(U)`, runs `pruneStepProg` on each `α`-primed u-edge,
zeroes `(ueU, ueV, ueE)`, and leaves `FanPool` holding the good fan set `ℱ`. -/
wram_def pruneVizingFansProg (fCopyUEdges fPruneStep fZeroBuf3 : ℕ)
    (cH, uH, fpH, alpha, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor) {
  cnt := fCopyUEdges(uH, alpha, snapBuf, compBuf, ueU, ueV, ueE)
  for t in 0 .. cnt {
    ui := mem[ueU + t]
    vi := mem[ueV + t]
    ei := mem[ueE + t]
    d1 := fPruneStep(cH, uH, fpH, ui, vi, ei, alpha, vBuf, eBuf, cBuf, seenColor)
  }
  d2 := fZeroBuf3(ueU, ueV, ueE, cnt)
  return cnt
}

structure PruneVizingFansCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  cap : ℕ

structure PruneVizingFansPre (w : ℕ) (x : PruneVizingFansCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  fpW : FanPoolWordOk w x.fpCfg
  simp : x.G.IsSimple
  sep : x.G.IsSeparable x.cCfg.κ x.χ x.U
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  cap_ge : x.degBound ≤ x.cap
  α_le : x.α ≤ x.uCfg.κ

/-- Postcondition bundle of `pruneVizingFansProg` (Lemmas 7.1–7.3). -/
structure PruneVizingFansPost (x : PruneVizingFansCtx)
    (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
    (ℱ : Finset (VizingFan ℕ ℕ)) (pref : VizingFan ℕ ℕ → List ℕ) : Prop where
  isPartial : x.G.IsPartialColoring x.cCfg.κ χ'
  sep : x.G.IsSeparable x.cCfg.κ χ' U'
  good : x.G.IsGoodFanSet x.cCfg.κ χ' U' x.α ℱ
  uEdges_sub : uEdges U' ⊆ uEdges x.U
  uncol_le : (x.G.uncolored χ').card ≤ (x.G.uncolored x.χ).card
  colorCount_le : ∀ γ, x.G.colorCount χ' γ ≤
    x.G.colorCount x.χ γ + ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)
  pot_le : 3 * (uFans x.U).card + (uEdges x.U).card ≤
    3 * ((uFans U').card + 2 * ((x.G.uncolored x.χ).card - (x.G.uncolored χ').card)) +
      (uEdges U').card
  pref_empty : ∀ F ∈ ℱ, pref F = []

def pruneVizingFansSpec (w : ℕ) : OSpec DictState PruneVizingFansCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, uH, fpH, x.α, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor] ∧
        PruneVizingFansPre w x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G ∅ (fun _ => none) (fun _ => []) ∅ 0 0 *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1)
  post := fun x args _ cnt ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (snapBuf : ℕ) (compBuf : ℕ)
      (ueU : ℕ) (ueV : ℕ) (ueE : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ))
      (ℱ : Finset (VizingFan ℕ ℕ)) (fanMap : ℕ → Option (VizingFan ℕ ℕ))
      (pref : VizingFan ℕ ℕ → List ℕ),
      ⌜args = [cH, uH, fpH, x.α, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor] ∧
        cnt = (uEdgesOfColor x.U x.α).card ∧
        PruneVizingFansPost x χ' U' ℱ pref⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G ℱ fanMap pref ∅ cnt (x.degBound * cnt) *
      Assn.free snapBuf x.cCfg.m * Assn.free compBuf 8 *
      Assn.free ueU x.cCfg.m * Assn.free ueV x.cCfg.m * Assn.free ueE x.cCfg.m *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free seenColor (x.cCfg.κ + 1)

/-- **Lemmas 7.1–7.4 (`Prune-Vizing-Fans`)**: deterministic Word-RAM program under
`rdictOracle w dp isPriv`, running in `O(Δ · |E_α(U)| + 1)` oracle steps. -/
theorem pruneVizingFansProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyUEdges fPruneStep fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneVizingFansProg fCopyUEdges fPruneStep fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hCopyUEdges : OMeets (rdictOracle w dp isPriv) w p fCopyUEdges
      (((copyUEdgesOfColorSpec w).withCost fun x _ => 220 * (uEdgesOfColor x.U x.α).card + 340).toOSpec DictState))
    (hPruneStep : OMeets (rdictOracle w dp isPriv) w p fPruneStep
      ((pruneStepSpec w).withCost fun x _ => 5950 * x.degBound + 12450))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneVizingFansSpec w).withCost fun x _ =>
        (5950 * x.degBound + 12800) * (uEdgesOfColor x.U x.α).card + 500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hχ0 : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hE_fp : x.G.edges = Finset.range x.fpCfg.m := by rw [hPre.m_eq]; exact hE
  have hfpW := hPre.fpW
  have h1_lt : 1 < 2 ^ w := by have := hfpW.hdr_lt; omega
  let copyCtx : CopyUEdgesCtx := ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, ds, x.α⟩
  have hα_le : copyCtx.α ≤ copyCtx.uCfg.κ := hPre.α_le
  sep_step from copyCtx with hus_len hvs_len hes_len htail_z hex_es hcnt_eq
  dsimp only [copyCtx] at *
  subst hcnt_eq
  rcases hex_es with ⟨es, hes_len_eq, hes_nd, hes_fin, hes_buf⟩
  have hinit_inv : PruneProgInv x.G x.cCfg.κ x.α x.χ x.U (es.take 0) (es.drop 0) x.χ x.U ∅ :=
    pruneProgInv_init hχ0 hPre.sep (fun e he => hes_fin ▸ List.mem_toFinset.mpr he)
  have hinit_pref : ∀ F ∈ (∅ : Finset (VizingFan ℕ ℕ)), (fun _ => ([] : List ℕ)) F = [] :=
    fun _ h => absurd h (Finset.notMem_empty _)
  sep_for (fun t (st : (ℕ → Option ℕ) × Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      Finset (VizingFan ℕ ℕ) × (ℕ → Option (VizingFan ℕ ℕ)) × (VizingFan ℕ ℕ → List ℕ) ×
      DictState × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, uH, fpH, x.α, snapBuf, compBuf, ueU, ueV, ueE, vBuf, eBuf, cBuf, seenColor,
        (uEdgesOfColor x.U x.α).card, t,
        st.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.1, st.2.2.2.2.2.2.2.2.2.2, 0],
      st.2.2.2.2.2.2.1,
      PruneProgInv x.G x.cCfg.κ x.α x.χ x.U (es.take t) (es.drop t) st.1 st.2.1 st.2.2.2.1 ∧
        (∀ F ∈ st.2.2.2.1, st.2.2.2.2.2.1 F = []),
      (5950 * x.degBound + 12500) * ((uEdgesOfColor x.U x.α).card - t) +
        45 * (uEdgesOfColor x.U x.α).card + 60,
      [coloringDS w cH x.cCfg x.G st.1 st.2.2.2.2.2.2.1,
       uCompDS w uH x.cCfg x.uCfg x.G st.1 st.2.1 st.2.2.1 st.2.2.2.2.2.2.1,
       fanPoolDS w fpH x.fpCfg x.G st.2.2.2.1 st.2.2.2.2.1 st.2.2.2.2.2.1 ∅ t (x.degBound * t),
       Assn.free snapBuf x.cCfg.m, Assn.free compBuf 8,
       Assn.list ueU usL, Assn.list ueV vsL, Assn.list ueE esL,
       Assn.free vBuf x.cap, Assn.free eBuf x.cap, Assn.free cBuf x.cap,
       Assn.free seenColor (x.cCfg.κ + 1)]⟩)
    with ⟨χC, UC, idMapC, ℱC, fanMapC, prefC, dsC, uiTmp, viTmp, eiTmp, d1Tmp⟩
  · -- Loop body: `t < (uEdgesOfColor x.U x.α).card`
    have hinv_c : PruneProgInv x.G x.cCfg.κ x.α x.χ x.U (es.take t) (es.drop t) χC UC ℱC := by
      assumption
    have hpref_c : ∀ F ∈ ℱC, prefC F = [] := by assumption
    have ht_es : t < es.length := by omega
    have hdrop : es.drop t = es[t]'ht_es :: es.drop (t + 1) := List.drop_eq_getElem_cons ht_es
    have htake : es.take (t + 1) = es.take t ++ [es[t]'ht_es] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht_es, Option.toList_some]
    have hnodup_split : (es.take t ++ es[t]'ht_es :: es.drop (t + 1)).Nodup := by
      rw [← hdrop, List.take_append_drop]; exact hes_nd
    have hbuf_t := hes_buf t ht_es
    have hcnt_le_m : (uEdgesOfColor x.U x.α).card ≤ x.cCfg.m := by
      have hsub : uEdgesOfColor x.U x.α ⊆ uEdges x.U := Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      have hc2 := card_uFans_add_card_uEdges x.U
      have hc3 := hPre.sep.card_le_card_edges
      rw [hE, Finset.card_range] at hc3; omega
    have hui_eq : usL[t]'(by omega) = es[t].center := by
      have := hbuf_t.2.1; rwa [List.getD_eq_getElem usL 0 (by omega)] at this
    have hvi_eq : vsL[t]'(by omega) = es[t].leaf := by
      have := hbuf_t.2.2.1; rwa [List.getD_eq_getElem vsL 0 (by omega)] at this
    have hei_eq : esL[t]'(by omega) = es[t].edge := by
      have := hbuf_t.2.2.2; rwa [List.getD_eq_getElem esL 0 (by omega)] at this
    sep_step; rw [hui_eq]
    sep_step; rw [hvi_eq]
    sep_step; rw [hei_eq]
    let stepCtx : PruneStepCtx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.χ, x.U,
       es.take t, es.drop (t + 1), χC, UC, idMapC, ℱC, fanMapC, prefC,
       t, x.degBound * t, es[t]'ht_es, x.cap⟩
    have hstepPre : PruneStepPre stepCtx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.deg_ok, hPre.cap_ge,
       hdrop ▸ hinv_c, hnodup_split, hbuf_t.1, hpref_c⟩
    rw [htake, Nat.mul_succ]
    sep_step from stepCtx
    dsimp only [stepCtx]
    have hdiff :
        (5950 * (x.degBound : ℤ) + 12500) * ((uEdgesOfColor x.U x.α).card - (t : ℤ)) -
          (5950 * (x.degBound : ℤ) + 12500) * ((uEdgesOfColor x.U x.α).card - ((t + 1 : ℕ) : ℤ)) =
        5950 * (x.degBound : ℤ) + 12500 := by push_cast; ring
    omega
  · -- After loop: zero `(ueU, ueV, ueE)` and package `PruneVizingFansPost`
    have hinv_end : PruneProgInv x.G x.cCfg.κ x.α x.χ x.U
        (es.take (uEdgesOfColor x.U x.α).card) (es.drop (uEdgesOfColor x.U x.α).card) χC UC ℱC := by
      assumption
    have hpref_end : ∀ F ∈ ℱC, prefC F = [] := by assumption
    have htake_all : es.take (uEdgesOfColor x.U x.α).card = es := List.take_of_length_le (by omega)
    have hdrop_all : es.drop (uEdgesOfColor x.U x.α).card = [] := List.drop_eq_nil_of_le (by omega)
    rw [htake_all, hdrop_all] at hinv_end
    have hpost : PruneVizingFansPost x χC UC ℱC prefC :=
      ⟨hinv_end.isPartial, hinv_end.sep,
       hinv_end.to_isGoodFanSet (fun e he => List.mem_toFinset.mp (hes_fin.symm ▸ he)),
       hinv_end.uEdges_sub, hinv_end.uncol_le, hinv_end.colorCount_le, hinv_end.pot_le, hpref_end⟩
    have hcnt_le_m : (uEdgesOfColor x.U x.α).card ≤ x.cCfg.m := by
      have hsub : uEdgesOfColor x.U x.α ⊆ uEdges x.U := Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      have hc2 := card_uFans_add_card_uEdges x.U
      have hc3 := hPre.sep.card_le_card_edges
      rw [hE, Finset.card_range] at hc3; omega
    have hle1 : (uEdgesOfColor x.U x.α).card ≤ usL.length := by omega
    have hle2 : (uEdgesOfColor x.U x.α).card ≤ vsL.length := by omega
    have hle3 : (uEdgesOfColor x.U x.α).card ≤ esL.length := by omega
    have hzv : ∀ j, (uEdgesOfColor x.U x.α).card ≤ j → j < usL.length → usL.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).1
    have hze : ∀ j, (uEdgesOfColor x.U x.α).card ≤ j → j < vsL.length → vsL.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).2.1
    have hzc : ∀ j, (uEdgesOfColor x.U x.α).card ≤ j → j < esL.length → esL.getD j 0 = 0 :=
      fun j h1 h2 => (htail_z j h1 (by omega)).2.2
    sep_step from (usL, vsL, esL, (uEdgesOfColor x.U x.α).card)
    rw [hus_len, hvs_len, hes_len]
    sep_step

/-- Alias matching the paper's numbering for Section 7.1 (Lemmas 7.1–7.4). -/
abbrev lemma_7_1_to_7_4_prog := @pruneVizingFansProg_omeets

end Vizing.Sec7Prog
