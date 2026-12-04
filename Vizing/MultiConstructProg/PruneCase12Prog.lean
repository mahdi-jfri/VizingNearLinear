module

public import Vizing.FanProg.RotateChain
public import Vizing.DS9.UCompDelete
public import Vizing.Sec7Prog.FanPoolCopy
public import Vizing.Sec7Prog.PruneCase12Prog
public import Vizing.MultiConstructProg.MultiFanPoolDef
public import Vizing.MultiConstructProg.PruneModel
public import Vizing.MultiConstructProg.InitUEdges

/-!
# Case 1 and Case 2 Subroutines for Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PruneCase12Prog.lean`)

Implements and verifies Cases 1 and 2 of multigraph `Prune-Vizing-Fans` (`vizing-for-multi.tex`):
* `multiPruneCase1Prog` (`OMeets`, `O(|F_j| + 1)`): Case 1 (`u_i` is a leaf `q` of `F_j ∈ ℱ`).
  Copies out `F_j` via `fanPoolCopyOutProg`, rotates `F_j` along `parentChain q` via
  `rotateMultiChainUProg` (`newCol = 0`), colors `e_{j,q} ← α`, deletes `e_i` and `e_j` from `U`,
  deletes `F_j` from `multiFanPoolDS`, zeroes `(vBuf, eBuf, pBuf)[0..kj-1]`, and preserves
  `ParDictClean`.
* `multiPruneCase2Prog` (`OMeets`, `O(vCap + |F_j| + 1)`): Case 2 (`F_i.leaves[p].vertex = F_j.center`).
  Rotates `F_i` along `parentChain p` via `rotateMultiChainUProg` (`newCol = 0`), colors
  `e_{i,w} ← α`, deletes `e_i` and `e_j` from `U`, deletes `F_j` from `multiFanPoolDS`, zeroes
  `(vBuf, eBuf, pBuf)[0..vCap-1]`, and preserves `ParDictClean`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### Pure helper: parent chain length bound -/

theorem parentChain_length_le_leaves {F : MultiVizingFan ℕ ℕ}
    (hpar : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {idx : ℕ} (hidx : idx < F.leaves.length) :
    (F.parentChain idx).length ≤ F.leaves.length := by
  have hspec := F.parentChain_spec hpar hidx
  have hnd : (F.parentChain idx).Nodup := hspec.2.2.1.imp (fun h => Nat.ne_of_lt h)
  have hsub : (F.parentChain idx).toFinset ⊆ Finset.range F.leaves.length := by
    intro r hr
    rw [List.mem_toFinset] at hr
    exact Finset.mem_range.mpr (Nat.lt_of_le_of_lt (hspec.2.1 r hr) hidx)
  calc (F.parentChain idx).length
      = (F.parentChain idx).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (Finset.range F.leaves.length).card := Finset.card_le_card hsub
    _ = F.leaves.length := Finset.card_range _

theorem multiLeafBuf_head {F : MultiVizingFan ℕ ℕ} {cap : ℕ}
    (hne : F.leaves ≠ []) (hcap : F.leaves.length ≤ cap) :
    ((toPoolFan F).leafVertices ++ List.replicate (cap - F.leaves.length) 0)[0]'(by
      rw [List.length_append, toPoolFan_leafVertices, MultiVizingFan.leafVertices, List.length_map,
        List.length_replicate]
      have := List.length_pos_iff.mpr hne; omega) =
        (multiFanUEdge F).leaf ∧
    ((toPoolFan F).leafEdges ++ List.replicate (cap - F.leaves.length) 0)[0]'(by
      rw [List.length_append, toPoolFan_leafEdges, MultiVizingFan.leafEdges, List.length_map,
        List.length_replicate]
      have := List.length_pos_iff.mpr hne; omega) =
        (multiFanUEdge F).edge := by
  rcases F with ⟨c, p, ls⟩
  cases ls with
  | nil => exact absurd rfl hne
  | cons l rest =>
    simp [toPoolFan, VizingFan.leafVertices, VizingFan.leafEdges, multiFanUEdge]

/-! ### `multiPruneCase1Prog`: Case 1 (`u_i` is a leaf of `F_j ∈ ℱ`) -/

/-- Case 1 of multigraph `Prune-Vizing-Fans`: rotate `F_j` along its parent chain to leaf `q`,
color `(u_j, u_i) ← α`, remove `e_i` and `e_j` from `U`, delete `F_j` from `multiFanPoolDS`,
and zero scratch buffers `(vBuf, eBuf, pBuf)`. -/
wram_def multiPruneCase1Prog
    (fCopyOut fRotateChainU fUColSet fReadField fDelEdge fMultiFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, fidJ, q, vBuf, eBuf, pBuf) {
  kj := fCopyOut(fpH, fidJ, vBuf, eBuf, pBuf)
  d1 := fRotateChainU(cH, uH, q, 0, eBuf, pBuf)
  ejq := mem[eBuf + q]
  d2 := fUColSet(cH, uH, ejq, alpha)
  cj := fReadField(fpH, fidJ, 1)
  v0j := mem[vBuf]
  e0j := mem[eBuf]
  d3 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d4 := fDelEdge(cH, uH, cj, v0j, e0j, alpha)
  d5 := fMultiFanDel(fpH, metaBuf, fidJ)
  d6 := fZeroBuf3(vBuf, eBuf, pBuf, kj)
  return 0
}

structure MultiPruneCase1Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_j : MultiVizingFan ℕ ℕ
  cap : ℕ

structure MultiPruneCase1Pre (x : MultiPruneCase1Ctx) (fidJ q : ℕ) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  q_lt : q < x.F_j.leaves.length
  leaf_v : x.F_j.leaves[q].vertex = x.e_i.center
  cap_le : x.F_j.leaves.length ≤ x.cap

def multiPruneCase1Spec (w : ℕ) : OSpec DictState MultiPruneCase1Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, fidJ, q, vBuf, eBuf, pBuf] ∧
        ParDictClean ds ∧
        MultiPruneCase1Pre x fidJ q⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, fidJ, q, vBuf, eBuf, pBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (x.ℱ.erase x.F_j)
        (Function.update x.fanMap fidJ none) x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free pBuf x.cap

theorem multiPruneCase1Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fRotateChainU fUColSet fReadField fDelEdge fMultiFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneCase1Prog fCopyOut fRotateChainU fUColSet fReadField
      fDelEdge fMultiFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ => 2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fMultiFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase1Spec w).withCost fun x _ => 2815 * x.F_j.leaves.length + 6450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have ⟨hei_U, hej_U, hene, _, _, hejq_mem, _, _, _, _, hmiss_jq, _, hinv'⟩ :=
    multiPruneProgInv_step_case1 hPre.inv hPre.nodup hPre.col_i hPre.Fj_mem hPre.q_lt hPre.leaf_v
  have hej_U1 : UComponent.edge (multiFanUEdge x.F_j) ∈ x.U.erase (.edge x.e_i) :=
    Finset.mem_erase.mpr ⟨by simp [hene.symm], hej_U⟩
  have hα_pos_le : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := by
    have he_val := hPre.inv.sep.1 (.edge x.e_i) hei_U
    have := (mem_miss.mp he_val.2.2.2).1
    rwa [hPre.col_i] at this
  have hα_ne0 : x.α ≠ 0 := by omega
  have hq_lt := hPre.q_lt
  have hcap_le := hPre.cap_le
  have hfidJ_lt := hPre.fidJ_lt
  have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have hpar_Fj : ∀ (r : ℕ) (hr : r < x.F_j.leaves.length), 0 < r → x.F_j.leaves[r].parent < r :=
    fun _ hr hpos => hFj_valid.parent_lt hr hpos
  have hch_le : (x.F_j.parentChain q).length ≤ x.F_j.leaves.length :=
    parentChain_length_le_leaves hpar_Fj hq_lt
  have hvc_Fj := hFj_valid.parentChain_isValidRotationChain hq_lt
  have hcap_pool : (toPoolFan x.F_j).leaves.length ≤ x.cap := by simpa using hcap_le
  have ⟨hle_len, hlc_len, hlv_len, hbuf_eq, hbuf_zv, hbuf_ze, hbuf_zc⟩ := leafBuf_getD hcap_pool
  have hbuf_multi : ∀ (i : ℕ) (hi : i < x.F_j.leaves.length),
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).getD i 0 =
        x.F_j.leaves[i].edge ∧
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).getD i 0 =
        x.F_j.leaves[i].parent := by
    intro i hi
    have h := hbuf_eq i (by simpa using hi)
    simpa [toPoolFan] using h
  have hei_lt : x.e_i.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ (hPre.inv.sep.1 (.edge x.e_i) hei_U).1)
  have hej_lt : (multiFanUEdge x.F_j).edge < x.cCfg.m := by
    have := hPre.inv.sep.1 (.edge (multiFanUEdge x.F_j)) (Finset.mem_of_mem_erase hej_U1)
    exact Finset.mem_range.mp (hE ▸ this.1)
  have ⟨hv0j_eq, he0j_eq⟩ := multiLeafBuf_head hFj_valid.nonempty hcap_le
  have hejq_eq : ((toPoolFan x.F_j).leafEdges ++
      List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0)[q]'(by omega) =
      x.F_j.leaves[q].edge := by
    have := (hbuf_multi q hq_lt).1; rwa [List.getD_eq_getElem _ 0 (by omega)] at this
  have hfj_col : (multiFanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hPre.inv.fans_valid x.F_j hPre.Fj_mem).2.2.1).2
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap fidJ = some (toPoolFan x.F_j) := by simp [poolMap, hfidJ_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb,
      toPoolFan x.F_j, x.cap)
  have hkj : kj = x.F_j.leaves.length := by simpa using (by assumption : kj = (toPoolFan x.F_j).leaves.length)
  subst hkj
  have h0_le_k : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_imp : 0 < 0 → 0 ∈ x.G.miss x.cCfg.κ x.χ x.F_j.center ∧
      ∀ h : q < x.F_j.leaves.length, 0 ∈ x.G.miss x.cCfg.κ x.χ (x.F_j.leaves[q]'h).vertex :=
    fun h => by omega
  have hle_len' : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hlc_len' : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_j, q, 0,
      (toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0) with
    hpres_rot
  simp only [↓reduceIte]
  have hclean1 : ParDictClean ds_1 := hclean.of_preservesNonPhi hpres_rot
  sep_step; rw [hejq_eq] at hejq; subst hejq
  have hα_le : x.α ≤ x.cCfg.κ := hα_pos_le.2
  have hmiss' : 1 ≤ x.α → rotateMultiFan x.χ x.F_j q x.F_j.leaves[q].edge ≠ some x.α →
      ∀ y ∈ x.G.ends x.F_j.leaves[q].edge, x.α ∈ x.G.miss x.cCfg.κ (rotateMultiFan x.χ x.F_j q) y :=
    fun _ _ => hmiss_jq
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan x.χ x.F_j q, x.U, x.idMap) with hpres_set
  have hclean2 : ParDictClean ds_2 := hclean1.of_preservesNonPhi hpres_set
  have hupd_eq : Function.update (rotateMultiFan x.χ x.F_j q) x.F_j.leaves[q].edge
      (if x.α = 0 then none else some x.α) =
      Function.update (rotateMultiFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α) := by
    simp [hα_ne0]
  rw [hupd_eq]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hrf1
  have hcj_eq : cj = x.F_j.center := by
    simpa [toPoolFan] using (hrf1 (toPoolFan x.F_j) hpool_map).2.1 rfl
  subst hcj_eq
  sep_apply multiFanPoolDS_intro hM
  have hv0j_eq' : ((toPoolFan x.F_j).leafVertices ++
      List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0)[0]'(by
        have := List.length_pos_iff.mpr hFj_valid.nonempty; omega) = (multiFanUEdge x.F_j).leaf := by
    simpa using hv0j_eq
  have he0j_eq' : ((toPoolFan x.F_j).leafEdges ++
      List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0)[0]'(by
        have := List.length_pos_iff.mpr hFj_valid.nonempty; omega) = (multiFanUEdge x.F_j).edge := by
    simpa using he0j_eq
  sep_step; rw [hv0j_eq'] at hv0j; subst hv0j
  sep_step; rw [he0j_eq'] at he0j; subst he0j
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateMultiFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α), x.U, x.idMap) with
    hres1 hr0_1 hr1_1 hr01_1 hpres_d1
  have hclean3 : ParDictClean ds_3 := hclean2.of_preservesNonPsi hpres_d1
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1
    exact delete_edge_eq_erase hei_U hres1 hr1_1 hr01_1
  subst hU1_eq
  have hej_mk : (⟨x.F_j.center, (multiFanUEdge x.F_j).leaf, (multiFanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      multiFanUEdge x.F_j := by simp [multiFanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateMultiFan x.χ x.F_j q) x.F_j.leaves[q].edge (some x.α),
      x.U.erase (.edge x.e_i), idMap') with hres2 hr0_2 hr1_2 hr01_2 hpres_d2
  have hclean4 : ParDictClean ds_4 := hclean3.of_preservesNonPsi hpres_d2
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2
    exact delete_edge_eq_erase hej_U1 hres2 hr1_2 hr01_2
  subst hU2_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hle2 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hle3 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hbuf_zv' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbuf_zv
  have hbuf_ze' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbuf_ze
  have hbuf_zc' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbuf_zc
  sep_step from ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafEdges ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafColors ++ List.replicate (x.cap - (toPoolFan x.F_j).leaves.length) 0,
      x.F_j.leaves.length)
  rw [hlv_len, hle_len, hlc_len]
  sep_step

/-! ### `multiPruneCase2Prog`: Case 2 (`F_i.leaves[p].vertex = F_j.center`) -/

/-- Case 2 of multigraph `Prune-Vizing-Fans`: rotate `F_i` (already in `vBuf, eBuf, pBuf`) along
its parent chain to leaf `p`, color `(u_i, u_j) ← α`, remove `e_i` and `e_j` from `U`, delete `F_j`
from `multiFanPoolDS`, and zero scratch buffers `(vBuf, eBuf, pBuf)` of length `vCap`. -/
wram_def multiPruneCase2Prog
    (fRotateChainU fUColSet fReadField fDelEdge fMultiFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, p, fidJ, vBuf, eBuf, pBuf) {
  d1 := fRotateChainU(cH, uH, p, 0, eBuf, pBuf)
  eiw := mem[eBuf + p]
  d2 := fUColSet(cH, uH, eiw, alpha)
  cj := fReadField(fpH, fidJ, 1)
  v0j := fReadField(fpH, fidJ, 5)
  e0j := fReadField(fpH, fidJ, 6)
  d3 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d4 := fDelEdge(cH, uH, cj, v0j, e0j, alpha)
  d5 := fMultiFanDel(fpH, metaBuf, fidJ)
  d6 := fZeroBuf3(vBuf, eBuf, pBuf, vCap)
  return 0
}

structure MultiPruneCase2Ctx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fanMap : ℕ → Option (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  pref : MultiVizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  e_i : UEdge ℕ ℕ
  F_i : MultiVizingFan ℕ ℕ
  F_j : MultiVizingFan ℕ ℕ
  vCap : ℕ
  vL : List ℕ
  eL : List ℕ
  pL : List ℕ

structure MultiPruneCase2Pre (x : MultiPruneCase2Ctx) (p fidJ : ℕ) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsMultiUAvoiding x.cCfg.κ x.μ x.χ x.U x.F_i
  Fi_edge : IsMultiVizingFanOfUEdge x.F_i x.e_i
  hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  p_lt : p < x.F_i.leaves.length
  hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ x.ℱ, (x.F_i.leaves[r]'(by omega)).vertex ∉ F.vertices
  hw_eq : x.F_i.leaves[p].vertex = x.F_j.center
  vCap_le : x.F_i.leaves.length ≤ x.vCap
  vL_len : x.vL.length = x.vCap
  eL_len : x.eL.length = x.vCap
  pL_len : x.pL.length = x.vCap
  buf_eq : ∀ (i : ℕ) (hi : i < x.F_i.leaves.length),
    x.eL.getD i 0 = x.F_i.leaves[i].edge ∧ x.pL.getD i 0 = x.F_i.leaves[i].parent

def multiPruneCase2Spec (w : ℕ) : OSpec DictState MultiPruneCase2Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (p : ℕ) (fidJ : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.vCap, p, fidJ, vBuf, eBuf, pBuf] ∧
        ParDictClean ds ∧
        MultiPruneCase2Pre x p fidJ⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.list vBuf x.vL * Assn.list eBuf x.eL * Assn.list pBuf x.pL
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (p : ℕ) (fidJ : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.α, x.vCap, p, fidJ, vBuf, eBuf, pBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (x.ℱ.erase x.F_j)
        (Function.update x.fanMap fidJ none) x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap

theorem multiPruneCase2Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateChainU fUColSet fReadField fDelEdge fMultiFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneCase2Prog fRotateChainU fUColSet fReadField
      fDelEdge fMultiFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ => 2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fMultiFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase2Spec w).withCost fun x _ =>
        2565 * x.F_i.leaves.length + 125 * x.F_j.leaves.length + 45 * x.vCap + 6450) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFi_valid := hPre.Fi_avoid.1
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have hcenter_not : ∀ F ∈ x.ℱ, x.F_i.center ∉ F.vertices := by
    rw [hPre.Fi_edge.1]; exact hPre.hu_not
  have ⟨hei_U, hej_U, hene, heiw_mem, _, _, _, _, hmiss_iw, _, hinv'⟩ :=
    multiPruneProgInv_step_case2 hPre.inv hPre.nodup hPre.col_i hPre.Fi_avoid hPre.Fi_edge
      hcenter_not hPre.Fj_mem hPre.p_lt hPre.hprev hPre.hw_eq
  have hej_U1 : UComponent.edge (multiFanUEdge x.F_j) ∈ x.U.erase (.edge x.e_i) :=
    Finset.mem_erase.mpr ⟨by simp [hene.symm], hej_U⟩
  have hα_pos_le : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := by
    have he_val := hPre.inv.sep.1 (.edge x.e_i) hei_U
    have := (mem_miss.mp he_val.2.2.2).1
    rwa [hPre.col_i] at this
  have hα_ne0 : x.α ≠ 0 := by omega
  have hp_lt := hPre.p_lt
  have hvCap_le := hPre.vCap_le
  have hvL_len := hPre.vL_len; have heL_len := hPre.eL_len; have hpL_len := hPre.pL_len
  have hbuf_eq := hPre.buf_eq
  have hfidJ_lt := hPre.fidJ_lt
  have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have hpar_Fi : ∀ (r : ℕ) (hr : r < x.F_i.leaves.length), 0 < r → x.F_i.leaves[r].parent < r :=
    fun _ hr hpos => hFi_valid.parent_lt hr hpos
  have hch_le : (x.F_i.parentChain p_1).length ≤ x.F_i.leaves.length :=
    parentChain_length_le_leaves hpar_Fi hp_lt
  have hvc_Fi := hFi_valid.parentChain_isValidRotationChain hp_lt
  have hei_lt : x.e_i.edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ (hPre.inv.sep.1 (.edge x.e_i) hei_U).1)
  have hej_lt : (multiFanUEdge x.F_j).edge < x.cCfg.m := by
    have := hPre.inv.sep.1 (.edge (multiFanUEdge x.F_j)) (Finset.mem_of_mem_erase hej_U1)
    exact Finset.mem_range.mp (hE ▸ this.1)
  have heiw_eq : x.eL[p_1]'(by omega) = x.F_i.leaves[p_1].edge := by
    have := (hbuf_eq p_1 hp_lt).1; rwa [List.getD_eq_getElem x.eL 0 (by omega)] at this
  have hfj_col : (multiFanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hPre.inv.fans_valid x.F_j hPre.Fj_mem).2.2.1).2
  have hv0j_match : (match (toPoolFan x.F_j).leaves with | [] => 0 | l :: _ => l.vertex) =
      (multiFanUEdge x.F_j).leaf := by
    cases hl : x.F_j.leaves with
    | nil => exact absurd hl hFj_valid.nonempty
    | cons l rest => simp [toPoolFan, multiFanUEdge, hl]
  have he0j_match : (match (toPoolFan x.F_j).leaves with | [] => 0 | l :: _ => l.edge) =
      (multiFanUEdge x.F_j).edge := by
    cases hl : x.F_j.leaves with
    | nil => exact absurd hl hFj_valid.nonempty
    | cons l rest => simp [toPoolFan, multiFanUEdge, hl]
  have h0_le_k : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_imp : 0 < 0 → 0 ∈ x.G.miss x.cCfg.κ x.χ x.F_i.center ∧
      ∀ h : p_1 < x.F_i.leaves.length, 0 ∈ x.G.miss x.cCfg.κ x.χ (x.F_i.leaves[p_1]'h).vertex :=
    fun h => by omega
  have heL_ge : x.F_i.leaves.length ≤ x.eL.length := by omega
  have hpL_ge : x.F_i.leaves.length ≤ x.pL.length := by omega
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_i, p_1, 0, x.eL, x.pL) with hpres_rot
  simp only [↓reduceIte]
  have hclean1 : ParDictClean ds_1 := hclean.of_preservesNonPhi hpres_rot
  sep_step; rw [heiw_eq] at heiw; subst heiw
  have hα_le : x.α ≤ x.cCfg.κ := hα_pos_le.2
  have hmiss' : 1 ≤ x.α → rotateMultiFan x.χ x.F_i p_1 x.F_i.leaves[p_1].edge ≠ some x.α →
      ∀ y ∈ x.G.ends x.F_i.leaves[p_1].edge, x.α ∈ x.G.miss x.cCfg.κ (rotateMultiFan x.χ x.F_i p_1) y :=
    fun _ _ => hmiss_iw
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan x.χ x.F_i p_1, x.U, x.idMap) with hpres_set
  have hclean2 : ParDictClean ds_2 := hclean1.of_preservesNonPhi hpres_set
  have hupd_eq : Function.update (rotateMultiFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge
      (if x.α = 0 then none else some x.α) =
      Function.update (rotateMultiFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α) := by
    simp [hα_ne0]
  rw [hupd_eq]
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap fidJ = some (toPoolFan x.F_j) := by simp [poolMap, hfidJ_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hrf1
  have hcj_eq : cj = x.F_j.center := by
    simpa [toPoolFan] using (hrf1 (toPoolFan x.F_j) hpool_map).2.1 rfl
  subst hcj_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hrf5
  have hv0j_eq : v0j = (multiFanUEdge x.F_j).leaf :=
    ((hrf5 (toPoolFan x.F_j) hpool_map).2.2.2.2.1 rfl).trans hv0j_match
  subst hv0j_eq
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hrf6
  have he0j_eq : e0j = (multiFanUEdge x.F_j).edge :=
    ((hrf6 (toPoolFan x.F_j) hpool_map).2.2.2.2.2.1 rfl).trans he0j_match
  subst he0j_eq
  clear hrf1 hrf5 hrf6
  sep_apply multiFanPoolDS_intro hM
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateMultiFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α), x.U, x.idMap) with
    hres1 hr0_1 hr1_1 hr01_1 hpres_d1
  have hclean3 : ParDictClean ds_3 := hclean2.of_preservesNonPsi hpres_d1
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1
    exact delete_edge_eq_erase hei_U hres1 hr1_1 hr01_1
  subst hU1_eq
  have hej_mk : (⟨x.F_j.center, (multiFanUEdge x.F_j).leaf, (multiFanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      multiFanUEdge x.F_j := by simp [multiFanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G,
      Function.update (rotateMultiFan x.χ x.F_i p_1) x.F_i.leaves[p_1].edge (some x.α),
      x.U.erase (.edge x.e_i), idMap') with hres2 hr0_2 hr1_2 hr01_2 hpres_d2
  have hclean4 : ParDictClean ds_4 := hclean3.of_preservesNonPsi hpres_d2
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2
    exact delete_edge_eq_erase hej_U1 hres2 hr1_2 hr01_2
  subst hU2_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.vCap ≤ x.vL.length := by omega
  have hle2 : x.vCap ≤ x.eL.length := by omega
  have hle3 : x.vCap ≤ x.pL.length := by omega
  have hzv : ∀ j, x.vCap ≤ j → j < x.vL.length → x.vL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hze : ∀ j, x.vCap ≤ j → j < x.eL.length → x.eL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hzp : ∀ j, x.vCap ≤ j → j < x.pL.length → x.pL.getD j 0 = 0 := fun _ h1 h2 => by omega
  sep_step from (x.vL, x.eL, x.pL, x.vCap)
  rw [hvL_len, heL_len, hpL_len]
  sep_step

end Vizing.MultiConstructProg
