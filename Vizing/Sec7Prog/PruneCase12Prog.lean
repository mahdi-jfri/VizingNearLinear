module

public import Vizing.FanProg.RotateTrivialU
public import Vizing.DS9.UCompDelete
public import Vizing.Sec7Prog.FanPoolCopy
public import Vizing.Sec7Prog.FanPoolPath
public import Vizing.Sec7Prog.PruneModel

/-!
# Case 1, Case 2, and Hit-Scan Subroutines for `Prune-Vizing-Fans` (`Vizing/Sec7Prog/PruneCase12Prog.lean`)

Implements and verifies:
* `pruneFindHitProg` (`MeetsPriv`, `O(|F_i| + 1)`): scans `vBuf[0 .. k - 1]` via `fanPoolLookupVert`
  to find the smallest leaf index of `F_i` hitting some kept fan in `FanPool` (or returns `k`).
* `pruneCase1Prog` (`OMeets`, `O(|F_j| + 1)`): Case 1 (`u_i` is a leaf of `F_j ∈ ℱ`).
* `pruneCase2Prog` (`OMeets`, `O(|F_i| + |F_j| + 1)`): Case 2 (`F_i.leaves[p].vertex = F_j.center`).
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph
open scoped WordRAM.Sep

/-! ### Shared buffer and deletion helpers -/

theorem leafBuf_getD {F : VizingFan ℕ ℕ} {cap : ℕ} (hcap : F.leaves.length ≤ cap) :
    (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).length = cap ∧
    (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).length = cap ∧
    (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0).length = cap ∧
    (∀ (i : ℕ) (hi : i < F.leaves.length),
      (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).getD i 0 = F.leaves[i].edge ∧
      (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).getD i 0 = F.leaves[i].color) ∧
    (∀ j, F.leaves.length ≤ j → j < (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0).length →
      (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0).getD j 0 = 0) ∧
    (∀ j, F.leaves.length ≤ j → j < (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).length →
      (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).getD j 0 = 0) ∧
    (∀ j, F.leaves.length ≤ j → j < (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).length →
      (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).getD j 0 = 0) := by
  have hlv : F.leafVertices.length = F.leaves.length := by simp [VizingFan.leafVertices]
  have hle : F.leafEdges.length = F.leaves.length := by simp [VizingFan.leafEdges]
  have hlc : F.leafColors.length = F.leaves.length := by simp [VizingFan.leafColors]
  refine ⟨by simp [hle]; omega, by simp [hlc]; omega, by simp [hlv]; omega, ?_, ?_, ?_, ?_⟩
  · intro i hi
    refine ⟨?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [hle]; omega),
        List.getElem_append_left (by omega : i < F.leafEdges.length)]
      simp [VizingFan.leafEdges]
    · rw [List.getD_eq_getElem _ _ (by simp [hlc]; omega),
        List.getElem_append_left (by omega : i < F.leafColors.length)]
      simp [VizingFan.leafColors]
  · intro j hj1 hj2
    rw [List.getD_eq_getElem _ _ hj2,
      List.getElem_append_right (by omega : F.leafVertices.length ≤ j), List.getElem_replicate]
  · intro j hj1 hj2
    rw [List.getD_eq_getElem _ _ hj2,
      List.getElem_append_right (by omega : F.leafEdges.length ≤ j), List.getElem_replicate]
  · intro j hj1 hj2
    rw [List.getD_eq_getElem _ _ hj2,
      List.getElem_append_right (by omega : F.leafColors.length ≤ j), List.getElem_replicate]

theorem leafBuf_head {F : VizingFan ℕ ℕ} {cap : ℕ}
    (hne : F.leaves ≠ []) (hcap : F.leaves.length ≤ cap) :
    (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0)[0]'(by
      have := List.length_pos_iff.mpr hne; simp [VizingFan.leafVertices]; omega) = (fanUEdge F).leaf ∧
    (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0)[0]'(by
      have := List.length_pos_iff.mpr hne; simp [VizingFan.leafEdges]; omega) = (fanUEdge F).edge := by
  rcases F with ⟨c, p, ls⟩
  cases ls with
  | nil => exact absurd rfl hne
  | cons l rest => simp [VizingFan.leafVertices, VizingFan.leafEdges, fanUEdge]

theorem delete_edge_eq_erase {U U' : Finset (UComponent ℕ ℕ)} {ge : UEdge ℕ ℕ} {r : ℕ}
    (hmem : UComponent.edge ge ∈ U)
    (hres : IsDeleteResult U (.edge ge) (if r = 0 then none else some U'))
    (hr1 : r = 1 → U' = U.erase (.edge ge)) (hr01 : r = 0 ∨ r = 1) :
    U' = U.erase (.edge ge) := by
  rcases hr01 with rfl | rfl
  · have h := hres.1 hmem; simp at h
  · exact hr1 rfl

/-! ### `pruneFindHitProg`: scan leaves of `F_i` against `vFanId` -/

/-- Scan `vBuf[0 .. k - 1]` using `fLookupVert(fpH, v)` and return the smallest index `p < k`
whose vertex belongs to some fan in `FanPool`, or `k` if none do. -/
wram_def pruneFindHitProg (fLookupVert : ℕ) (fpH, k, vBuf) {
  hit := k
  for i in 0 .. k {
    if hit == k {
      v := mem[vBuf + i]
      id1 := fLookupVert(fpH, v)
      if 0 < id1 {
        hit := i
      }
    }
  }
  return hit
}

structure PruneFindHitCtx where
  cfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  Fi : VizingFan ℕ ℕ
  vsL : List ℕ

def pruneFindHitSpec (w : ℕ) : Spec PruneFindHitCtx where
  pre := fun x args =>
    ⨆ (fpH : ℕ) (vBuf : ℕ),
      ⌜args = [fpH, x.Fi.leaves.length, vBuf] ∧
        FanPoolValidFan x.cfg x.Fi ∧ x.Fi.leaves.length ≤ x.vsL.length ∧
        (∀ (i : ℕ) (hi : i < x.Fi.leaves.length), x.vsL.getD i 0 = x.Fi.leaves[i].vertex)⌝ *
      fanPoolDS w fpH x.cfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb * Assn.list vBuf x.vsL
  post := fun x args hit =>
    ⨆ (fpH : ℕ) (vBuf : ℕ),
      ⌜args = [fpH, x.Fi.leaves.length, vBuf] ∧
        hit ≤ x.Fi.leaves.length ∧
        (∀ (r : ℕ) (hr : r < x.Fi.leaves.length), r < hit →
          ∀ F ∈ x.ℱ, x.Fi.leaves[r].vertex ∉ F.vertices) ∧
        (∀ (hh : hit < x.Fi.leaves.length), ∃ F ∈ x.ℱ, x.Fi.leaves[hit].vertex ∈ F.vertices)⌝ *
      fanPoolDS w fpH x.cfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb * Assn.list vBuf x.vsL

structure FindHitInv (ℱ : Finset (VizingFan ℕ ℕ)) (Fi : VizingFan ℕ ℕ) (i hit : ℕ) : Prop where
  i_le : i ≤ Fi.leaves.length
  hit_cases : hit = Fi.leaves.length ∨ hit < i
  prev_not : ∀ (r : ℕ) (hr : r < Fi.leaves.length), r < i → r < hit →
    ∀ F ∈ ℱ, Fi.leaves[r].vertex ∉ F.vertices
  hit_mem : ∀ (hh : hit < Fi.leaves.length), ∃ F ∈ ℱ, Fi.leaves[hit].vertex ∈ F.vertices

theorem pruneFindHitProg_meetsPriv {w : ℕ} {p : Program} {f fLookupVert : ℕ}
    (hp : p.procs[f]? = some (pruneFindHitProg fLookupVert))
    (hLookup : MeetsPriv w p fLookupVert ((fanPoolLookupVertSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((pruneFindHitSpec w).withCost fun x _ => 65 * x.Fi.leaves.length + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hLookup' := hLookup isPriv
  sep_enter x with hFV hvs_len hvs_eq
  sep_words
  have hW : FanPoolWordOk w x.cfg := by assumption
  have h1_lt : 1 < 2 ^ w := by have := hW.hdr_lt; omega
  sep_step; subst hhit
  have hinit : FindHitInv x.ℱ x.Fi 0 x.Fi.leaves.length :=
    ⟨Nat.zero_le _, Or.inl rfl, fun _ _ h => by omega, fun h => by omega⟩
  sep_for (fun i (st : ℕ × ℕ × ℕ) =>
    ⟨[fpH, x.Fi.leaves.length, vBuf, st.1, i, st.2.1, st.2.2],
      (),
      FindHitInv x.ℱ x.Fi i st.1,
      55 * (x.Fi.leaves.length - i) + 12,
      [fanPoolDS w fpH x.cfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb, Assn.list vBuf x.vsL]⟩)
    with ⟨hitC, vTmp, id1Tmp⟩
  · -- Loop body: `i < x.Fi.leaves.length`
    have hinv_c : FindHitInv x.ℱ x.Fi i hitC := by assumption
    sep_step
    · -- `hitC == x.Fi.leaves.length`
      have hhit_eq : hitC = x.Fi.leaves.length := by wr_omega
      have hv_eq : x.vsL[i]'(by omega) = x.Fi.leaves[i].vertex := by
        have := hvs_eq i hhi; rwa [List.getD_eq_getElem x.vsL 0 (by omega)] at this
      have hv_lt : x.Fi.leaves[i].vertex < x.cfg.n := hFV.2.2.1 _ (by
        rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
          (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hhi, rfl⟩))
      sep_step; rw [hv_eq] at hv; subst hv
      sep_step from (x.cfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hid0 hid_pos
      sep_step
      · -- `0 < id1`: found first hit at `i`
        have hpos : 0 < id1 := by wr_omega
        obtain ⟨F, _, hFm, hvF, _⟩ := hid_pos hpos
        sep_step
        refine ⟨by omega, Or.inr (by omega), fun r hr _ h2 => ?_, fun _ => ⟨F, hFm, hvF⟩⟩
        exact hinv_c.prev_not r hr h2 (by omega)
      · -- `id1 = 0`: vertex `x.Fi.leaves[i].vertex` not in any fan
        have h0 : id1 = 0 := by wr_omega
        have hnot_i : ∀ F ∈ x.ℱ, x.Fi.leaves[i].vertex ∉ F.vertices := hid0.mp h0
        sep_step
        refine ⟨by omega, Or.inl hhit_eq, fun r hr h1 h2 => ?_, fun h => by omega⟩
        by_cases hri : r = i
        · subst hri; exact hnot_i
        · exact hinv_c.prev_not r hr (by omega) h2
    · -- `hitC ≠ x.Fi.leaves.length`, so `hitC < i`
      have hhit_lt : hitC < i := hinv_c.hit_cases.resolve_left (by wr_omega)
      sep_step
      refine ⟨by omega, Or.inr (by omega), fun r hr _ h2 => hinv_c.prev_not r hr (by omega) h2,
        hinv_c.hit_mem⟩
  · -- After loop: `i = x.Fi.leaves.length`
    have hinv_end : FindHitInv x.ℱ x.Fi x.Fi.leaves.length hitC := by assumption
    have hle : hitC ≤ x.Fi.leaves.length := by rcases hinv_end.hit_cases with h | h <;> omega
    have hprev : ∀ (r : ℕ) (hr : r < x.Fi.leaves.length), r < hitC →
        ∀ F ∈ x.ℱ, x.Fi.leaves[r].vertex ∉ F.vertices :=
      fun r hr hlt => hinv_end.prev_not r hr hr hlt
    have hmem := hinv_end.hit_mem
    sep_step

/-! ### `pruneCase1Prog`: Case 1 (`u_i` is a leaf of `F_j ∈ ℱ`) -/

/-- Case 1 of `Prune-Vizing-Fans`: rotate `F_j` up to leaf `q`, color `(u_j, u_i) ← α`,
remove `e_i` and `e_j` from `U`, delete `F_j` from `FanPool`, and zero scratch buffers. -/
wram_def pruneCase1Prog (fCopyOut fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, ui, vi, ei, alpha, fidJ, q, vBuf, eBuf, cBuf) {
  kj := fCopyOut(fpH, fidJ, vBuf, eBuf, cBuf)
  d1 := fRotateFanU(cH, uH, q, eBuf, cBuf)
  ejq := mem[eBuf + q]
  d2 := fUColSet(cH, uH, ejq, alpha)
  cj := fReadField(fpH, fidJ, 1)
  v0j := mem[vBuf]
  e0j := mem[eBuf]
  d3 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d4 := fDelEdge(cH, uH, cj, v0j, e0j, alpha)
  d5 := fFanDel(fpH, fidJ)
  d6 := fZeroBuf3(vBuf, eBuf, cBuf, kj)
  return 0
}

structure PruneCase1Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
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
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_j : VizingFan ℕ ℕ
  cap : ℕ

structure PruneCase1Pre (x : PruneCase1Ctx) (fidJ q : ℕ) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  inv : PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem) x.χ x.U x.ℱ
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  q_lt : q < x.F_j.leaves.length
  leaf_v : x.F_j.leaves[q].vertex = x.e_i.center
  cap_le : x.F_j.leaves.length ≤ x.cap

def pruneCase1Spec (w : ℕ) : OSpec DictState PruneCase1Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, fidJ, q, vBuf, eBuf, cBuf] ∧
        PruneCase1Pre x fidJ q⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, fidJ, q, vBuf, eBuf, cBuf] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G (x.ℱ.erase x.F_j) (Function.update x.fanMap fidJ none) x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap

theorem pruneCase1Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneCase1Prog fCopyOut fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateFanU
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase1Spec w).withCost fun x _ => 2815 * x.F_j.leaves.length + 8950) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have ⟨hejq_mem, hmiss_jq, hei_U, hej_U1, hinv'⟩ :=
    pruneProgInv_step_case1 hPre.inv hPre.nodup hPre.col_i hPre.Fj_mem hPre.q_lt hPre.leaf_v
  have hα_pos_le : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := by
    have he_val := hPre.inv.sep.1 (.edge x.e_i) hei_U
    have := (mem_miss.mp he_val.2.2.2).1
    rwa [hPre.col_i] at this
  have hα_ne0 : x.α ≠ 0 := by omega
  have ⟨hle_len, hlc_len, hlv_len, hbuf_eq, hbuf_zv, hbuf_ze, hbuf_zc⟩ := leafBuf_getD hPre.cap_le
  have hq_lt := hPre.q_lt
  have hcap_le := hPre.cap_le
  have hfidJ_lt := hPre.fidJ_lt
  have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have hei_lt : x.e_i.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ (hPre.inv.sep.1 (.edge x.e_i) hei_U).1)
  have hej_lt : (fanUEdge x.F_j).edge < x.cCfg.m := by
    have := hPre.inv.sep.1 (.edge (fanUEdge x.F_j)) (Finset.mem_of_mem_erase hej_U1)
    exact Finset.mem_range.mp (hE ▸ this.1)
  have ⟨hv0j_eq, he0j_eq⟩ := leafBuf_head hFj_valid.nonempty hPre.cap_le
  have hejq_eq : (x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0)[q]'(by omega) =
      x.F_j.leaves[q].edge := by
    have := (hbuf_eq q hq_lt).1; rwa [List.getD_eq_getElem _ 0 (by omega)] at this
  have hfj_col : (fanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hPre.inv.fans_valid x.F_j hPre.Fj_mem).2.2.1).2
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F_j, x.cap)
  have hkj : kj = x.F_j.leaves.length := by assumption
  subst hkj
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_j, q,
      x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0)
  sep_step; rw [hejq_eq] at hejq; subst hejq
  have hα_le : x.α ≤ x.cCfg.κ := hα_pos_le.2
  have hmiss' : 1 ≤ x.α → rotateFan x.χ x.F_j q x.F_j.leaves[q].edge ≠ some x.α →
      ∀ y ∈ x.G.ends x.F_j.leaves[q].edge, x.α ∈ x.G.miss x.cCfg.κ (rotateFan x.χ x.F_j q) y :=
    fun _ _ => hmiss_jq
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan x.χ x.F_j q, x.U, x.idMap)
  have hupd_eq : Function.update (rotateFan x.χ x.F_j q) x.F_j.leaves[q].edge
      (if x.α = 0 then none else some x.α) =
      Function.update (rotateFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α) := by
    simp [hα_ne0]
  rw [hupd_eq]
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hrf1
  have hcj_eq : cj = x.F_j.center := (hrf1 x.F_j hfidJ_some).2.1 rfl
  subst hcj_eq
  sep_step; rw [hv0j_eq] at hv0j; subst hv0j
  sep_step; rw [he0j_eq] at he0j; subst he0j
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α), x.U, x.idMap) with
    hres1 hr0_1 hr1_1 hr01_1 _
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1
    exact delete_edge_eq_erase hei_U hres1 hr1_1 hr01_1
  subst hU1_eq
  have hej_mk : (⟨x.F_j.center, (fanUEdge x.F_j).leaf, (fanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      fanUEdge x.F_j := by simp [fanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α),
      x.U.erase (.edge x.e_i), idMap') with hres2 hr0_2 hr1_2 hr01_2 _
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2
    exact delete_edge_eq_erase hej_U1 hres2 hr1_2 hr01_2
  subst hU2_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.F_j.leaves.length ≤ (x.F_j.leafVertices ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  have hle2 : x.F_j.leaves.length ≤ (x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  have hle3 : x.F_j.leaves.length ≤ (x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  sep_step from (x.F_j.leafVertices ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0, x.F_j.leaves.length)
  rw [hlv_len, hle_len, hlc_len]
  sep_step

/-! ### `pruneCase2Prog`: Case 2 (`F_i.leaves[p].vertex = F_j.center`) -/

/-- Case 2 of `Prune-Vizing-Fans`: rotate `F_i` (already in `vBuf, eBuf, cBuf`) up to leaf `p`,
color `(u_i, u_j) ← α`, remove `e_i` and `e_j` from `U`, delete `F_j` from `FanPool`, and zero
scratch buffers. -/
wram_def pruneCase2Prog (fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, ui, vi, ei, alpha, ki, p, fidJ, vBuf, eBuf, cBuf) {
  d1 := fRotateFanU(cH, uH, p, eBuf, cBuf)
  eiw := mem[eBuf + p]
  d2 := fUColSet(cH, uH, eiw, alpha)
  cj := fReadField(fpH, fidJ, 1)
  v0j := fReadField(fpH, fidJ, 5)
  e0j := fReadField(fpH, fidJ, 6)
  d3 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d4 := fDelEdge(cH, uH, cj, v0j, e0j, alpha)
  d5 := fFanDel(fpH, fidJ)
  d6 := fZeroBuf3(vBuf, eBuf, cBuf, ki)
  return 0
}

structure PruneCase2Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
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
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_i : VizingFan ℕ ℕ
  F_j : VizingFan ℕ ℕ
  cap : ℕ

structure PruneCase2Pre (x : PruneCase2Ctx) (p fidJ : ℕ) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  inv : PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem) x.χ x.U x.ℱ
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsUAvoiding x.cCfg.κ x.χ x.U x.F_i
  Fi_edge : IsVizingFanOfUEdge x.F_i x.e_i
  hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  p_lt : p < x.F_i.leaves.length
  hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ x.ℱ, (x.F_i.leaves[r]'(by omega)).vertex ∉ F.vertices
  hw_eq : x.F_i.leaves[p].vertex = x.F_j.center
  cap_le : x.F_i.leaves.length ≤ x.cap

def pruneCase2Spec (w : ℕ) : OSpec DictState PruneCase2Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (p : ℕ) (fidJ : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.F_i.leaves.length,
          p, fidJ, vBuf, eBuf, cBuf] ∧
        PruneCase2Pre x p fidJ⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.list vBuf (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0) *
      Assn.list eBuf (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0) *
      Assn.list cBuf (x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0)
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (p : ℕ) (fidJ : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.F_i.leaves.length,
          p, fidJ, vBuf, eBuf, cBuf] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G (x.ℱ.erase x.F_j) (Function.update x.fanMap fidJ none) x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap

theorem pruneCase2Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneCase2Prog fRotateFanU fUColSet fReadField fDelEdge fFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateFanU
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase2Spec w).withCost fun x _ =>
        2615 * x.F_i.leaves.length + 125 * x.F_j.leaves.length + 9050) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFi_valid := hPre.Fi_avoid.1
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have ⟨heiw_mem, hmiss_iw, hei_U, hej_U1, hinv'⟩ :=
    pruneProgInv_step_case2 hPre.inv hPre.nodup hPre.col_i hPre.Fi_avoid hPre.Fi_edge
      hPre.hu_not hPre.Fj_mem hPre.p_lt hPre.hprev hPre.hw_eq
  have hα_pos_le : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := by
    have he_val := hPre.inv.sep.1 (.edge x.e_i) hei_U
    have := (mem_miss.mp he_val.2.2.2).1
    rwa [hPre.col_i] at this
  have hα_ne0 : x.α ≠ 0 := by omega
  have ⟨hle_len, hlc_len, hlv_len, hbuf_eq, hbuf_zv, hbuf_ze, hbuf_zc⟩ := leafBuf_getD hPre.cap_le
  have hp_lt := hPre.p_lt
  have hcap_le := hPre.cap_le
  have hfidJ_lt := hPre.fidJ_lt
  have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have hei_lt : x.e_i.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ (hPre.inv.sep.1 (.edge x.e_i) hei_U).1)
  have hej_lt : (fanUEdge x.F_j).edge < x.cCfg.m := by
    have := hPre.inv.sep.1 (.edge (fanUEdge x.F_j)) (Finset.mem_of_mem_erase hej_U1)
    exact Finset.mem_range.mp (hE ▸ this.1)
  have heiw_eq : (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0)[p_1]'(by omega) =
      x.F_i.leaves[p_1].edge := by
    have := (hbuf_eq p_1 hp_lt).1; rwa [List.getD_eq_getElem _ 0 (by omega)] at this
  have hfj_col : (fanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hPre.inv.fans_valid x.F_j hPre.Fj_mem).2.2.1).2
  have hv0j_match : (match x.F_j.leaves with | [] => 0 | l :: _ => l.vertex) = (fanUEdge x.F_j).leaf := by
    cases hl : x.F_j.leaves with | nil => exact absurd hl hFj_valid.nonempty | cons l rest => simp [fanUEdge, hl]
  have he0j_match : (match x.F_j.leaves with | [] => 0 | l :: _ => l.edge) = (fanUEdge x.F_j).edge := by
    cases hl : x.F_j.leaves with | nil => exact absurd hl hFj_valid.nonempty | cons l rest => simp [fanUEdge, hl]
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_i, p_1,
      x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0)
  sep_step; rw [heiw_eq] at heiw; subst heiw
  have hα_le : x.α ≤ x.cCfg.κ := hα_pos_le.2
  have hmiss' : 1 ≤ x.α → rotateFan x.χ x.F_i p_1 x.F_i.leaves[p_1].edge ≠ some x.α →
      ∀ y ∈ x.G.ends x.F_i.leaves[p_1].edge, x.α ∈ x.G.miss x.cCfg.κ (rotateFan x.χ x.F_i p_1) y :=
    fun _ _ => hmiss_iw
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan x.χ x.F_i p_1, x.U, x.idMap)
  have hupd_eq : Function.update (rotateFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge
      (if x.α = 0 then none else some x.α) =
      Function.update (rotateFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α) := by
    simp [hα_ne0]
  rw [hupd_eq]
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hrf1
  have hcj_eq : cj = x.F_j.center := (hrf1 x.F_j hfidJ_some).2.1 rfl
  subst hcj_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hrf5
  have hv0j_eq : v0j = (fanUEdge x.F_j).leaf :=
    ((hrf5 x.F_j hfidJ_some).2.2.2.2.1 rfl).trans hv0j_match
  subst hv0j_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hrf6
  have he0j_eq : e0j = (fanUEdge x.F_j).edge :=
    ((hrf6 x.F_j hfidJ_some).2.2.2.2.2.1 rfl).trans he0j_match
  subst he0j_eq
  clear hrf1 hrf5 hrf6
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α), x.U, x.idMap) with
    hres1 hr0_1 hr1_1 hr01_1 _
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1
    exact delete_edge_eq_erase hei_U hres1 hr1_1 hr01_1
  subst hU1_eq
  have hej_mk : (⟨x.F_j.center, (fanUEdge x.F_j).leaf, (fanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      fanUEdge x.F_j := by simp [fanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α),
      x.U.erase (.edge x.e_i), idMap') with hres2 hr0_2 hr1_2 hr01_2 _
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2
    exact delete_edge_eq_erase hej_U1 hres2 hr1_2 hr01_2
  subst hU2_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.F_i.leaves.length ≤ (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  have hle2 : x.F_i.leaves.length ≤ (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  have hle3 : x.F_i.leaves.length ≤ (x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  sep_step from (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0, x.F_i.leaves.length)
  rw [hlv_len, hle_len, hlc_len]
  sep_step

end Vizing.Sec7Prog
