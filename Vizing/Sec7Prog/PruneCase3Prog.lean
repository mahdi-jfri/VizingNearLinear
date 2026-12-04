module

public import Vizing.DS9.UCompInsert
public import Vizing.Sec7Prog.PruneCase12Prog

/-!
# Case 3 Subroutines for `Prune-Vizing-Fans` (`Vizing/Sec7Prog/PruneCase3Prog.lean`)

Implements and verifies Case 3 of `Prune-Vizing-Fans` (`F_i.leaves[p].vertex = F_j.leaves[q].vertex`),
factored into small modular sub-procedures:
* `pruneCase3FinishProg` (`O(1)`): `Missing-Color_U(w)` followed by `uColSet` (`β = α`) or
  `uInsertFan` (`β ≠ α`).
* `pruneCase3DelBothProg` (`O(1)`): deletes `e_i` and `e_j` from `U` and calls `pruneCase3FinishProg`.
* `pruneCase3RotJProg` (`O(|F_j| + 1)`): copies out `F_j`, rotates `F_j` to `q`, calls
  `pruneCase3DelBothProg`, deletes `F_j` from `FanPool`, and zeroes `(vBuf, eBuf, cBuf)`.
* `pruneCase3Prog` (`O(|F_i| + |F_j| + 1)`): rotates `F_i` to `p`, reads `(w, e_iw)`, zeroes
  `(vBuf, eBuf, cBuf)`, and calls `pruneCase3RotJProg`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph
open scoped WordRAM.Sep

/-! ### `pruneCase3FinishProg`: `β := Missing-Color_U(w)` + branch -/

wram_def pruneCase3FinishProg (fUMissing fInsFan fUColSet : ℕ)
    (cH, uH, wv, ui, uj, eiw, ejw, alpha) {
  beta := fUMissing(uH, wv)
  if beta == alpha {
    d2 := fUColSet(cH, uH, eiw, alpha)
  } else {
    d1 := fInsFan(cH, uH, wv, ui, uj, eiw, ejw, beta, alpha)
  }
  return 0
}

structure PruneCase3FinishCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap2 : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  e_i : UEdge ℕ ℕ
  F_i : VizingFan ℕ ℕ
  F_j : VizingFan ℕ ℕ
  p : ℕ
  q : ℕ

structure PruneCase3FinishPre (x : PruneCase3FinishCtx) : Prop where
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  inv : PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem) x.χ x.U x.ℱ
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  Fj_mem : x.F_j ∈ x.ℱ
  p_lt : x.p < x.F_i.leaves.length
  q_lt : x.q < x.F_j.leaves.length
  w_lt : x.F_i.leaves[x.p].vertex < x.cCfg.n
  ui_lt : x.F_i.center < x.cCfg.n
  uj_lt : x.F_j.center < x.cCfg.n
  rot : Case3PostRot x.G x.cCfg.κ x.α x.χ x.U x.ℱ x.e_i x.F_i x.F_j x.p x.q p_lt q_lt

def pruneCase3FinishSpec (w : ℕ) : OSpec DictState PruneCase3FinishCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      let χ₂ := rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q
      let U₂ := (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j))
      ⌜args = [cH, uH, (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex, x.F_i.center, x.F_j.center,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge, (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge, x.α] ∧
        PruneCase3FinishPre x⌝ *
      coloringDS w cH x.cCfg x.G χ₂ ds *
      uCompDS w uH x.cCfg x.uCfg x.G χ₂ U₂ x.idMap2 ds
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex, x.F_i.center, x.F_j.center,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge, (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge, x.α] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds'

/-- Verification of `pruneCase3FinishProg` (`Prune-Vizing-Fans` Case 3 finish, `build-ufans.tex:55`)
in `O(1)` oracle steps.

Departure from the paper: After rotating `F_i` and `F_j` and deleting `e_i` and `e_j`, if
`uMissingColor` returns `β = α`, `pruneCase3FinishProg` colors `(u_i, w)` with `α` directly via
`uColSet` instead of inserting an invalid u-fan with `β = α`. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3". -/
theorem pruneCase3FinishProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUMissing fInsFan fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneCase3FinishProg fUMissing fInsFan fUColSet))
    (isPriv : ℕ → Bool)
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hInsFan : OMeets (rdictOracle w dp isPriv) w p fInsFan
      ((uInsertFanSpec w).withCost fun _ _ => 1650))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase3FinishSpec w).withCost fun _ _ => 2650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hrot := hPre.rot
  have hp_lt := hPre.p_lt; have hq_lt := hPre.q_lt
  have hgp : x.F_i.leaves.getD x.p ⟨0, 0, 0⟩ = x.F_i.leaves[x.p]'hp_lt :=
    List.getD_eq_getElem x.F_i.leaves ⟨0, 0, 0⟩ hp_lt
  have hgq : x.F_j.leaves.getD x.q ⟨0, 0, 0⟩ = x.F_j.leaves[x.q]'hq_lt :=
    List.getD_eq_getElem x.F_j.leaves ⟨0, 0, 0⟩ hq_lt
  have hgp_v : (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex = x.F_i.leaves[x.p].vertex := congrArg FanLeaf.vertex hgp
  have hgp_e : (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge = x.F_i.leaves[x.p].edge := congrArg FanLeaf.edge hgp
  have hgq_e : (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge = x.F_j.leaves[x.q].edge := congrArg FanLeaf.edge hgq
  have hw_lt : x.F_i.leaves[x.p].vertex < x.cCfg.n := hPre.w_lt
  have hui_lt : x.F_i.center < x.cCfg.n := hPre.ui_lt
  have huj_lt : x.F_j.center < x.cCfg.n := hPre.uj_lt
  have heiw_lt : x.F_i.leaves[x.p].edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ hrot.hm_iw.1)
  have hejw_lt : x.F_j.leaves[x.q].edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ hrot.hm_jw.1)
  have hα_bounds : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := (mem_miss.mp hrot.hα_ui).1
  have hw_act : x.F_i.leaves[x.p].vertex ∈ activeVerts x.G x.cCfg.n :=
    mem_activeVerts.mpr ⟨hw_lt, hrot.w_deg_pos⟩
  have hw_ne : ((cbarVSetState x.cCfg x.G (rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q)
      ((x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)))).S x.F_i.leaves[x.p].vertex).Nonempty :=
    cbarVSetState_nonempty_of_active hrot.isPartial2 hrot.sep2 hw_act (hPre.deg_ok _ hw_act)
  have hw_lt' : (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex < x.cCfg.n := by rwa [hgp_v]
  have hw_ne' : ((cbarVSetState x.cCfg x.G (rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q)
      ((x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)))).S
      (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex).Nonempty := by rwa [hgp_v]
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q,
      (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)), x.idMap2, ds) with _ hβ_mc _ _
  rw [hgp_v] at hβ_mc
  have hβ_bounds : 1 ≤ beta ∧ beta ≤ x.cCfg.κ := (mem_miss.mp (Finset.mem_sdiff.mp hβ_mc).1).1
  sep_step
  · -- Subcase 3b: `beta = x.α`
    have hβα : beta = x.α := by wr_omega
    subst beta
    have ⟨heiw_mem, hmiss_iw, hinv'⟩ :=
      pruneProgInv_step_case3b hPre.inv hPre.nodup hPre.Fj_mem hrot hβ_mc
    have hα_le : x.α ≤ x.cCfg.κ := hα_bounds.2
    have hα_ne0 : x.α ≠ 0 := by omega
    have heiw_mem' : (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge ∈ x.G.edges := by rwa [hgp_e]
    have hmiss' : 1 ≤ x.α →
        rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge ≠ some x.α →
        ∀ y ∈ x.G.ends (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge,
          x.α ∈ x.G.miss x.cCfg.κ (rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q) y := by
      rw [hgp_e]; exact fun _ _ => hmiss_iw
    sep_step from (x.cCfg, x.uCfg, x.G, rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q,
        (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)), x.idMap2)
    have hupd_eq : Function.update (rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q)
        (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge (if x.α = 0 then none else some x.α) =
        Function.update (rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q)
          x.F_i.leaves[x.p].edge (some x.α) := by
      rw [hgp_e]; simp [hα_ne0]
    rw [hupd_eq]
    sep_step
  · -- Subcase 3a: `beta ≠ x.α`
    have hβα : beta ≠ x.α := by wr_omega
    have ⟨_, hU3_sep, hinv'⟩ :=
      pruneProgInv_step_case3a hPre.inv hPre.nodup hPre.Fj_mem hrot hβ_mc hβα
    have hsep2 := hrot.sep2
    have hβ1 := hβ_bounds.1; have hβ2 := hβ_bounds.2
    have hα1 := hα_bounds.1; have hα2 := hα_bounds.2
    have heiw_lt' : (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge < x.cCfg.m := by rwa [hgp_e]
    have hejw_lt' : (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge < x.cCfg.m := by rwa [hgq_e]
    sep_step from (x.cCfg, x.uCfg, x.G, rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q,
        (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)), x.idMap2) with hres _ hd1_pos _
    have hU'_eq : U' = insert (.fan ⟨x.F_i.leaves[x.p].vertex, x.F_i.center, x.F_j.center,
        x.F_i.leaves[x.p].edge, x.F_j.leaves[x.q].edge, beta, x.α⟩)
        ((x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j))) := by
      rw [hgp_v, hgp_e, hgq_e] at hres hd1_pos
      have hne0 : d1 ≠ 0 := by intro h0; have := hres.1 hU3_sep; simp [h0] at this
      exact (hd1_pos (Nat.pos_of_ne_zero hne0)).1
    subst hU'_eq
    sep_step

/-! ### `pruneCase3DelBothProg`: delete `e_i`, delete `e_j`, finish Case 3 -/

wram_def pruneCase3DelBothProg (fDelEdge fCase3Finish : ℕ)
    (cH, uH, ui, vi, ei, uj, v0j, e0j, wv, eiw, ejw, alpha) {
  d4 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d5 := fDelEdge(cH, uH, uj, v0j, e0j, alpha)
  d6 := fCase3Finish(cH, uH, wv, ui, uj, eiw, ejw, alpha)
  return 0
}

structure PruneCase3DelBothPre (x : PruneCase3FinishCtx) : Prop where
  col_i : x.e_i.color = x.α
  Fi_c : x.e_i.center = x.F_i.center
  fin : PruneCase3FinishPre x

def pruneCase3DelBothSpec (w : ℕ) : OSpec DictState PruneCase3FinishCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      let χ₂ := rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q
      ⌜args = [cH, uH, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.F_j.center, (fanUEdge x.F_j).leaf, (fanUEdge x.F_j).edge,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge,
          (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge, x.α] ∧
        PruneCase3DelBothPre x⌝ *
      coloringDS w cH x.cCfg x.G χ₂ ds *
      uCompDS w uH x.cCfg x.uCfg x.G χ₂ x.U x.idMap2 ds
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.F_j.center, (fanUEdge x.F_j).leaf, (fanUEdge x.F_j).edge,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).vertex,
          (x.F_i.leaves.getD x.p ⟨0, 0, 0⟩).edge,
          (x.F_j.leaves.getD x.q ⟨0, 0, 0⟩).edge, x.α] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds'

theorem pruneCase3DelBothProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelEdge fCase3Finish : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneCase3DelBothProg fDelEdge fCase3Finish))
    (isPriv : ℕ → Bool)
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFinish : OMeets (rdictOracle w dp isPriv) w p fCase3Finish
      ((pruneCase3FinishSpec w).withCost fun _ _ => 2650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase3DelBothSpec w).withCost fun _ _ => 5760) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hfin := hPre.fin
  have hrot := hfin.rot
  have hei_lt : x.e_i.edge < x.cCfg.m :=
    Finset.mem_range.mp (hE ▸ (hfin.inv.sep.1 (.edge x.e_i) hrot.ei_mem).1)
  have hej_lt : (fanUEdge x.F_j).edge < x.cCfg.m :=
    Finset.mem_range.mp (hE ▸ (hfin.inv.sep.1 (.edge (fanUEdge x.F_j)) (Finset.mem_of_mem_erase hrot.ej_mem1)).1)
  have hfj_col : (fanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hfin.inv.fans_valid x.F_j hfin.Fj_mem).2.2.1).2
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  have hej_mk : (⟨x.F_j.center, (fanUEdge x.F_j).leaf, (fanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      fanUEdge x.F_j := by simp [fanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q, x.U, x.idMap2) with
    hres1 _ hr1_1 hr01_1 _
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1; exact delete_edge_eq_erase hrot.ei_mem hres1 hr1_1 hr01_1
  subst hU1_eq
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan (rotateFan x.χ x.F_i x.p) x.F_j x.q,
      x.U.erase (.edge x.e_i), idMap') with hres2 _ hr1_2 hr01_2 _
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (fanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2; exact delete_edge_eq_erase hrot.ej_mem1 hres2 hr1_2 hr01_2
  subst hU2_eq
  have hfin' : PruneCase3FinishPre { x with idMap2 := idMap'_1 } :=
    ⟨hfin.deg_ok, hfin.inv, hfin.nodup, hfin.Fj_mem, hfin.p_lt, hfin.q_lt,
     hfin.w_lt, hfin.ui_lt, hfin.uj_lt, hfin.rot⟩
  rw [hPre.Fi_c]
  sep_step from { x with idMap2 := idMap'_1 }
  rw [← hPre.Fi_c]
  sep_step

/-! ### `pruneCase3RotJProg` and `pruneCase3Prog` -/

wram_def pruneCase3RotJProg (fCopyOut fRotateFanU fReadField fDelBoth fFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, ui, vi, ei, alpha, wv, eiw, fidJ, q, vBuf, eBuf, cBuf) {
  kj := fCopyOut(fpH, fidJ, vBuf, eBuf, cBuf)
  d3 := fRotateFanU(cH, uH, q, eBuf, cBuf)
  ejw := mem[eBuf + q]
  uj := fReadField(fpH, fidJ, 1)
  v0j := mem[vBuf]
  e0j := mem[eBuf]
  d4 := fDelBoth(cH, uH, ui, vi, ei, uj, v0j, e0j, wv, eiw, ejw, alpha)
  d7 := fFanDel(fpH, fidJ)
  d8 := fZeroBuf3(vBuf, eBuf, cBuf, kj)
  return 0
}

structure PruneCase3Ctx where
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

structure PruneCase3Pre (x : PruneCase3Ctx) (p fidJ q : ℕ) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  inv : PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem) x.χ x.U x.ℱ
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsUAvoiding x.cCfg.κ x.χ x.U x.F_i
  Fi_edge : IsVizingFanOfUEdge x.F_i x.e_i
  Fi_valid : FanPoolValidFan x.fpCfg x.F_i
  hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  p_lt : p < x.F_i.leaves.length
  q_lt : q < x.F_j.leaves.length
  hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ x.ℱ, (x.F_i.leaves[r]'(by omega)).vertex ∉ F.vertices
  hw_eq : x.F_j.leaves[q].vertex = x.F_i.leaves[p].vertex
  cap_i : x.F_i.leaves.length ≤ x.cap
  cap_j : x.F_j.leaves.length ≤ x.cap

def pruneCase3RotJSpec (w : ℕ) : OSpec DictState (PruneCase3Ctx × ℕ) where
  pre := fun (x, p) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α,
          (x.F_i.leaves.getD p ⟨0, 0, 0⟩).vertex, (x.F_i.leaves.getD p ⟨0, 0, 0⟩).edge,
          fidJ, q, vBuf, eBuf, cBuf] ∧
        PruneCase3Pre x p fidJ q⌝ *
      coloringDS w cH x.cCfg x.G (rotateFan x.χ x.F_i p) ds *
      uCompDS w uH x.cCfg x.uCfg x.G (rotateFan x.χ x.F_i p) x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap
  post := fun (x, p) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α,
          (x.F_i.leaves.getD p ⟨0, 0, 0⟩).vertex, (x.F_i.leaves.getD p ⟨0, 0, 0⟩).edge,
          fidJ, q, vBuf, eBuf, cBuf] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G (x.ℱ.erase x.F_j) (Function.update x.fanMap fidJ none) x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap

theorem pruneCase3RotJProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fRotateFanU fReadField fDelBoth fFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (pruneCase3RotJProg fCopyOut fRotateFanU fReadField fDelBoth fFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateFanU
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelBoth : OMeets (rdictOracle w dp isPriv) w p fDelBoth
      ((pruneCase3DelBothSpec w).withCost fun _ _ => 5760))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fFanDel
      (((fanPoolDeleteSpec w).withCost fun x _ => 125 * x.2.2.2.2.2.2.2.2.leaves.length + 450).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase3RotJSpec w).withCost fun x _ => 2815 * x.1.F_j.leaves.length + 9020) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨x, p_i⟩ with hPre
  sep_words
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have hrot := pruneProgInv_step_case3_rot hPre.inv hPre.nodup hPre.col_i hPre.Fi_avoid hPre.Fi_edge
    hPre.hu_not hPre.Fj_mem hPre.p_lt hPre.q_lt hPre.hprev hPre.hw_eq
  have ⟨hlej_len, hlcj_len, hlvj_len, hbufj_eq, hbufj_zv, hbufj_ze, hbufj_zc⟩ := leafBuf_getD hPre.cap_j
  have hp_lt := hPre.p_lt; have hq_lt := hPre.q_lt
  have hcap_j := hPre.cap_j
  have hfidJ_lt := hPre.fidJ_lt; have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have ⟨hv0j_eq, he0j_eq⟩ := leafBuf_head hFj_valid.nonempty hPre.cap_j
  have hejw_eq : (x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0)[q]'(by omega) =
      (x.F_j.leaves.getD q ⟨0, 0, 0⟩).edge := by
    rw [List.getElem_append_left (by simp [VizingFan.leafEdges]; omega),
      List.getD_eq_getElem _ _ hq_lt]; simp [VizingFan.leafEdges]
  have hFj_fp : FanPoolValidFan x.fpCfg x.F_j := by
    have hall : ∀ F ∈ x.ℱ, FanPoolValidFan x.fpCfg F := by assumption
    exact hall x.F_j hPre.Fj_mem
  have hw_lt : x.F_i.leaves[p_i].vertex < x.cCfg.n := by
    rw [← hPre.n_eq]
    exact hPre.Fi_valid.2.2.1 _ (by
      rw [VizingFan.vertices]; exact List.mem_cons_of_mem _
        (by rw [VizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hp_lt, rfl⟩))
  have hui_lt : x.F_i.center < x.cCfg.n := by
    rw [← hPre.n_eq]; exact hPre.Fi_valid.2.2.1 _ (by simp [VizingFan.vertices])
  have huj_lt : x.F_j.center < x.cCfg.n := by
    rw [← hPre.n_eq]; exact hFj_fp.2.2.1 _ (by simp [VizingFan.vertices])
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F_j, x.cap)
  have hkj : kj = x.F_j.leaves.length := by assumption
  subst hkj
  have hFj_v1 := hrot.Fj_avoid1.1
  sep_step from (x.cCfg, x.uCfg, x.G, rotateFan x.χ x.F_i p_i, x.U, x.idMap, x.F_j, q,
      x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0)
  sep_step; rw [hejw_eq] at hejw; subst hejw
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hrf1
  have huj_eq : uj = x.F_j.center := (hrf1 x.F_j hfidJ_some).2.1 rfl
  subst huj_eq
  clear hrf1
  sep_step; rw [hv0j_eq] at hv0j; subst hv0j
  sep_step; rw [he0j_eq] at he0j; subst he0j
  let finCtx : PruneCase3FinishCtx :=
    ⟨x.cCfg, x.uCfg, x.G, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
     x.ℱ, x.e_i, x.F_i, x.F_j, p_i, q⟩
  have hDelPre : PruneCase3DelBothPre finCtx :=
    ⟨hPre.col_i, hPre.Fi_edge.1.symm,
     ⟨hPre.deg_ok, hPre.inv, hPre.nodup, hPre.Fj_mem, hp_lt, hq_lt, hw_lt, hui_lt, huj_lt, hrot⟩⟩
  sep_step from finCtx
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.F_j.leaves.length ≤ (x.F_j.leafVertices ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  have hle2 : x.F_j.leaves.length ≤ (x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  have hle3 : x.F_j.leaves.length ≤ (x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0).length := by omega
  sep_step from (x.F_j.leafVertices ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafEdges ++ List.replicate (x.cap - x.F_j.leaves.length) 0,
      x.F_j.leafColors ++ List.replicate (x.cap - x.F_j.leaves.length) 0, x.F_j.leaves.length)
  rw [hlvj_len, hlej_len, hlcj_len]
  sep_step

/-- Full Case 3 of `Prune-Vizing-Fans`: rotate `F_i` to `p`, extract `(w, e_iw)`, zero scratch
buffers, and call `pruneCase3RotJProg`. -/
wram_def pruneCase3Prog (fRotateFanU fZeroBuf3 fRotJ : ℕ)
    (cH, uH, fpH, ui, vi, ei, alpha, ki, p, fidJ, q, vBuf, eBuf, cBuf) {
  d1 := fRotateFanU(cH, uH, p, eBuf, cBuf)
  wv := mem[vBuf + p]
  eiw := mem[eBuf + p]
  d2 := fZeroBuf3(vBuf, eBuf, cBuf, ki)
  d3 := fRotJ(cH, uH, fpH, ui, vi, ei, alpha, wv, eiw, fidJ, q, vBuf, eBuf, cBuf)
  return 0
}

def pruneCase3Spec (w : ℕ) : OSpec DictState PruneCase3Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (p : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.F_i.leaves.length,
          p, fidJ, q, vBuf, eBuf, cBuf] ∧
        PruneCase3Pre x p fidJ q⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.list vBuf (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0) *
      Assn.list eBuf (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0) *
      Assn.list cBuf (x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0)
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (p : ℕ) (fidJ : ℕ) (q : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.F_i.leaves.length,
          p, fidJ, q, vBuf, eBuf, cBuf] ∧
        r = 0 ∧
        PruneProgInv x.G x.cCfg.κ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem χ' U' (x.ℱ.erase x.F_j)⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G (x.ℱ.erase x.F_j) (Function.update x.fanMap fidJ none) x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap

theorem pruneCase3Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateFanU fZeroBuf3 fRotJ : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (pruneCase3Prog fRotateFanU fZeroBuf3 fRotJ))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateFanU
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState))
    (hRotJ : OMeets (rdictOracle w dp isPriv) w p fRotJ
      ((pruneCase3RotJSpec w).withCost fun x _ => 2815 * x.1.F_j.leaves.length + 9020)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((pruneCase3Spec w).withCost fun x _ =>
        2615 * x.F_i.leaves.length + 2815 * x.F_j.leaves.length + 11700) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hFi_valid := hPre.Fi_avoid.1
  have hp_lt := hPre.p_lt
  have hcap_i := hPre.cap_i
  have ⟨hlei_len, hlci_len, hlvi_len, hbufi_eq, hbufi_zv, hbufi_ze, hbufi_zc⟩ := leafBuf_getD hPre.cap_i
  have hwv_eq : (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0)[p_1]'(by omega) =
      (x.F_i.leaves.getD p_1 ⟨0, 0, 0⟩).vertex := by
    rw [List.getElem_append_left (by simp [VizingFan.leafVertices]; omega),
      List.getD_eq_getElem _ _ hp_lt]; simp [VizingFan.leafVertices]
  have heiw_eq : (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0)[p_1]'(by omega) =
      (x.F_i.leaves.getD p_1 ⟨0, 0, 0⟩).edge := by
    rw [List.getElem_append_left (by simp [VizingFan.leafEdges]; omega),
      List.getD_eq_getElem _ _ hp_lt]; simp [VizingFan.leafEdges]
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_i, p_1,
      x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0)
  sep_step; rw [hwv_eq] at hwv; subst hwv
  sep_step; rw [heiw_eq] at heiw; subst heiw
  have hle1 : x.F_i.leaves.length ≤ (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  have hle2 : x.F_i.leaves.length ≤ (x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  have hle3 : x.F_i.leaves.length ≤ (x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0).length := by omega
  sep_step from (x.F_i.leafVertices ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafEdges ++ List.replicate (x.cap - x.F_i.leaves.length) 0,
      x.F_i.leafColors ++ List.replicate (x.cap - x.F_i.leaves.length) 0, x.F_i.leaves.length)
  rw [hlvi_len, hlei_len, hlci_len]
  sep_step from (x, p_1)
  sep_step

end Vizing.Sec7Prog
