module

public import Vizing.DS9.UCompInsert
public import Vizing.MultiConstructProg.PruneCase12Prog

/-!
# Case 3 Subroutines for Multigraph `Prune-Vizing-Fans` (`Vizing/MultiConstructProg/PruneCase3Prog.lean`)

Implements and verifies Case 3 of multigraph `Prune-Vizing-Fans`
(`F_i.leaves[p].vertex = F_j.leaves[q].vertex`), factored into small procedures (≤ 6 calls each):
* `multiPruneCase3FinishProg` (`O(1)`): `uMissingColor(w)` followed by `uColSet` (`β = α`) or
  `uInsertFan` (`β ≠ α`).
* `multiPruneCase3DelBothProg` (`O(1)`): deletes `e_i` and `e_j` from `U` and calls
  `multiPruneCase3FinishProg`.
* `multiPruneCase3RotJProg` (`O(|F_j| + 1)`): copies out `F_j`, rotates `F_j` along its parent
  chain to `q`, calls `multiPruneCase3DelBothProg`, deletes `F_j` from `multiFanPoolDS`, and zeroes
  `(vBuf, eBuf, pBuf)[0..kj-1]`.
* `multiPruneCase3Prog` (`O(vCap + |F_j| + 1)`): rotates `F_i` along its parent chain to `p`, reads
  `(w, e_iw)`, zeroes `(vBuf, eBuf, pBuf)[0..vCap-1]`, and calls `multiPruneCase3RotJProg`.

Every procedure preserves `ParDictClean ds`.
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph Vizing.Sec7Prog
open scoped WordRAM.Sep

/-! ### `multiPruneCase3FinishProg`: `β := Missing-Color_U(w)` + branch -/

wram_def multiPruneCase3FinishProg (fUMissing fInsFan fUColSet : ℕ)
    (cH, uH, wv, ui, uj, eiw, ejw, alpha) {
  beta := fUMissing(uH, wv)
  if beta == alpha {
    d2 := fUColSet(cH, uH, eiw, alpha)
  } else {
    d1 := fInsFan(cH, uH, wv, ui, uj, eiw, ejw, beta, alpha)
  }
  return 0
}

structure MultiPruneCase3FinishCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  α : ℕ
  χ₀ : ℕ → Option ℕ
  U₀ : Finset (UComponent ℕ ℕ)
  processed : List (UEdge ℕ ℕ)
  rem : List (UEdge ℕ ℕ)
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap2 : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (MultiVizingFan ℕ ℕ)
  fMeta : MultiVizingFan ℕ ℕ → ℕ × ℕ × ℕ
  e_i : UEdge ℕ ℕ
  F_i : MultiVizingFan ℕ ℕ
  F_j : MultiVizingFan ℕ ℕ
  p : ℕ
  q : ℕ

structure MultiPruneCase3FinishPre (x : MultiPruneCase3FinishCtx) : Prop where
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  Fj_mem : x.F_j ∈ x.ℱ
  center_not : ∀ F ∈ x.ℱ, x.F_i.center ∉ F.vertices
  p_lt : x.p < x.F_i.leaves.length
  q_lt : x.q < x.F_j.leaves.length
  hw_leaf : x.F_j.leaves[x.q].vertex = x.F_i.leaves[x.p].vertex
  w_lt : x.F_i.leaves[x.p].vertex < x.cCfg.n
  ui_lt : x.F_i.center < x.cCfg.n
  uj_lt : x.F_j.center < x.cCfg.n
  rot : MultiCase3Rotated x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed x.rem
    x.χ x.U x.ℱ x.fMeta x.e_i x.F_i x.F_j x.p x.q p_lt q_lt

def multiPruneCase3FinishSpec (w : ℕ) : OSpec DictState MultiPruneCase3FinishCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      let χ₂ := rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q
      let U₂ := (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j))
      ⌜args = [cH, uH, (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex, x.F_i.center, x.F_j.center,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge, (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge, x.α] ∧
        ParDictClean ds ∧
        MultiPruneCase3FinishPre x⌝ *
      coloringDS w cH x.cCfg x.G χ₂ ds *
      uCompDS w uH x.cCfg x.uCfg x.G χ₂ U₂ x.idMap2 ds
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex, x.F_i.center, x.F_j.center,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge, (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge, x.α] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds'

/-- Finish Case 3 of multigraph `Prune-Vizing-Fans` after rotating both fans and deleting `e_i` and
`e_j` from `U`.

Departure from the paper: After rotating `F_i` and `F_j` and deleting `e_i` and `e_j`, if
`uMissingColor` returns `β = α`, `multiPruneCase3FinishProg` colors `e_iw` with `α` directly via
`uColSet` instead of inserting an invalid u-fan with `β = α`. See `corrections/paper.md`,
"`Prune-Vizing-Fans`, Case 3". -/
theorem multiPruneCase3FinishProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUMissing fInsFan fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneCase3FinishProg fUMissing fInsFan fUColSet))
    (isPriv : ℕ → Bool)
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hInsFan : OMeets (rdictOracle w dp isPriv) w p fInsFan
      ((uInsertFanSpec w).withCost fun _ _ => 1650))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase3FinishSpec w).withCost fun _ _ => 2650) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hrot := hPre.rot
  have hp_lt := hPre.p_lt; have hq_lt := hPre.q_lt
  have hgp : x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩ = x.F_i.leaves[x.p]'hp_lt :=
    List.getD_eq_getElem x.F_i.leaves ⟨0, 0, ∅, 0⟩ hp_lt
  have hgq : x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩ = x.F_j.leaves[x.q]'hq_lt :=
    List.getD_eq_getElem x.F_j.leaves ⟨0, 0, ∅, 0⟩ hq_lt
  have hgp_v : (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex = x.F_i.leaves[x.p].vertex :=
    congrArg MultiFanLeaf.vertex hgp
  have hgp_e : (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge = x.F_i.leaves[x.p].edge :=
    congrArg MultiFanLeaf.edge hgp
  have hgq_e : (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge = x.F_j.leaves[x.q].edge :=
    congrArg MultiFanLeaf.edge hgq
  have hw_lt : x.F_i.leaves[x.p].vertex < x.cCfg.n := hPre.w_lt
  have hui_lt : x.F_i.center < x.cCfg.n := hPre.ui_lt
  have huj_lt : x.F_j.center < x.cCfg.n := hPre.uj_lt
  have heiw_lt : x.F_i.leaves[x.p].edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ hrot.heiw_mem)
  have hejw_lt : x.F_j.leaves[x.q].edge < x.cCfg.m := Finset.mem_range.mp (hE ▸ hrot.hejw_mem)
  have hα_bounds : 1 ≤ x.α ∧ x.α ≤ x.cCfg.κ := (mem_miss.mp hrot.hα_ui).1
  have hw_deg_pos : 0 < x.G.deg x.F_i.leaves[x.p].vertex :=
    Finset.card_pos.mpr ⟨x.F_i.leaves[x.p].edge,
      Finset.mem_filter.mpr ⟨hrot.heiw_mem, hrot.heiw_ends ▸ Sym2.mem_mk_left _ _⟩⟩
  have hw_act : x.F_i.leaves[x.p].vertex ∈ activeVerts x.G x.cCfg.n :=
    mem_activeVerts.mpr ⟨hw_lt, hw_deg_pos⟩
  have hw_ne : ((cbarVSetState x.cCfg x.G (rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q)
      ((x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)))).S
      x.F_i.leaves[x.p].vertex).Nonempty :=
    cbarVSetState_nonempty_of_active hrot.hχ₂_part hrot.hU₂_sep hw_act (hPre.deg_ok _ hw_act)
  have hw_lt' : (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex < x.cCfg.n := by rwa [hgp_v]
  have hw_ne' : ((cbarVSetState x.cCfg x.G (rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q)
      ((x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)))).S
      (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex).Nonempty := by rwa [hgp_v]
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q,
      (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)), x.idMap2, ds) with _ hβ_mc _ _
  rw [hgp_v] at hβ_mc
  have hβ_bounds : 1 ≤ beta ∧ beta ≤ x.cCfg.κ := (mem_miss.mp (Finset.mem_sdiff.mp hβ_mc).1).1
  sep_step
  · -- Subcase 3b: `beta = x.α`
    have hβα : beta = x.α := by wr_omega
    subst beta
    have ⟨_, _, hmiss_iw, hinv'⟩ :=
      multiPruneProgInv_step_case3b hPre.inv hPre.nodup hPre.Fj_mem hrot hPre.center_not hPre.hw_leaf hβ_mc
    have hα_le : x.α ≤ x.cCfg.κ := hα_bounds.2
    have hα_ne0 : x.α ≠ 0 := by omega
    have heiw_mem' : (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge ∈ x.G.edges := by
      rw [hgp_e]; exact hrot.heiw_mem
    have hmiss' : 1 ≤ x.α →
        rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge ≠ some x.α →
        ∀ y ∈ x.G.ends (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge,
          x.α ∈ x.G.miss x.cCfg.κ (rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q) y := by
      rw [hgp_e]; exact fun _ _ => hmiss_iw
    sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q,
        (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)), x.idMap2) with hpres_set
    have hclean' : ParDictClean ds_1 := hclean.of_preservesNonPhi hpres_set
    have hupd_eq : Function.update (rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q)
        (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge (if x.α = 0 then none else some x.α) =
        Function.update (rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q)
          x.F_i.leaves[x.p].edge (some x.α) := by
      rw [hgp_e]; simp [hα_ne0]
    rw [hupd_eq]
    sep_step
  · -- Subcase 3a: `beta ≠ x.α`
    have hβα : beta ≠ x.α := by wr_omega
    have ⟨hU3_sep, hinv'⟩ :=
      multiPruneProgInv_step_case3a hPre.inv hPre.nodup hPre.Fj_mem hrot hPre.center_not hPre.hw_leaf
        hβ_mc hβα
    have hsep2 := hrot.hU₂_sep
    have hβ1 := hβ_bounds.1; have hβ2 := hβ_bounds.2
    have hα1 := hα_bounds.1; have hα2 := hα_bounds.2
    have heiw_lt' : (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge < x.cCfg.m := by rwa [hgp_e]
    have hejw_lt' : (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge < x.cCfg.m := by rwa [hgq_e]
    sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q,
        (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)), x.idMap2) with
      hres _ hd1_pos hpres_ins
    have hclean' : ParDictClean ds_1 := hclean.of_preservesNonPsi hpres_ins
    have hU'_eq : U' = insert (.fan ⟨x.F_i.leaves[x.p].vertex, x.F_i.center, x.F_j.center,
        x.F_i.leaves[x.p].edge, x.F_j.leaves[x.q].edge, beta, x.α⟩)
        ((x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j))) := by
      rw [hgp_v, hgp_e, hgq_e] at hres hd1_pos
      have hne0 : d1 ≠ 0 := by intro h0; have := hres.1 hU3_sep; simp [h0] at this
      exact (hd1_pos (Nat.pos_of_ne_zero hne0)).1
    subst hU'_eq
    sep_step

/-! ### `multiPruneCase3DelBothProg`: delete `e_i`, delete `e_j`, finish Case 3 -/

wram_def multiPruneCase3DelBothProg (fDelEdge fCase3Finish : ℕ)
    (cH, uH, ui, vi, ei, uj, v0j, e0j, wv, eiw, ejw, alpha) {
  d4 := fDelEdge(cH, uH, ui, vi, ei, alpha)
  d5 := fDelEdge(cH, uH, uj, v0j, e0j, alpha)
  d6 := fCase3Finish(cH, uH, wv, ui, uj, eiw, ejw, alpha)
  return 0
}

structure MultiPruneCase3DelBothPre (x : MultiPruneCase3FinishCtx) : Prop where
  col_i : x.e_i.color = x.α
  Fi_c : x.e_i.center = x.F_i.center
  fin : MultiPruneCase3FinishPre x

def multiPruneCase3DelBothSpec (w : ℕ) : OSpec DictState MultiPruneCase3FinishCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      let χ₂ := rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q
      ⌜args = [cH, uH, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.F_j.center, (multiFanUEdge x.F_j).leaf, (multiFanUEdge x.F_j).edge,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge,
          (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge, x.α] ∧
        ParDictClean ds ∧
        MultiPruneCase3DelBothPre x⌝ *
      coloringDS w cH x.cCfg x.G χ₂ ds *
      uCompDS w uH x.cCfg x.uCfg x.G χ₂ x.U x.idMap2 ds
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, x.e_i.center, x.e_i.leaf, x.e_i.edge,
          x.F_j.center, (multiFanUEdge x.F_j).leaf, (multiFanUEdge x.F_j).edge,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).vertex,
          (x.F_i.leaves.getD x.p ⟨0, 0, ∅, 0⟩).edge,
          (x.F_j.leaves.getD x.q ⟨0, 0, ∅, 0⟩).edge, x.α] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds'

theorem multiPruneCase3DelBothProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fDelEdge fCase3Finish : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneCase3DelBothProg fDelEdge fCase3Finish))
    (isPriv : ℕ → Bool)
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520))
    (hFinish : OMeets (rdictOracle w dp isPriv) w p fCase3Finish
      ((multiPruneCase3FinishSpec w).withCost fun _ _ => 2650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase3DelBothSpec w).withCost fun _ _ => 5760) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hfin := hPre.fin
  have hrot := hfin.rot
  have hei_lt : x.e_i.edge < x.cCfg.m :=
    Finset.mem_range.mp (hE ▸ (hfin.inv.sep.1 (.edge x.e_i) hrot.he_i_U).1)
  have hej_lt : (multiFanUEdge x.F_j).edge < x.cCfg.m :=
    Finset.mem_range.mp (hE ▸ (hfin.inv.sep.1 (.edge (multiFanUEdge x.F_j)) hrot.he_j_U).1)
  have hej_U1 : UComponent.edge (multiFanUEdge x.F_j) ∈ x.U.erase (.edge x.e_i) :=
    Finset.mem_erase.mpr ⟨by simp [hrot.he_ne.symm], hrot.he_j_U⟩
  have hfj_col : (multiFanUEdge x.F_j).color = x.α :=
    (mem_uEdgesOfColor.mp (hfin.inv.fans_valid x.F_j hfin.Fj_mem).2.2.1).2
  have hei_mk : (⟨x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α⟩ : UEdge ℕ ℕ) = x.e_i := by
    rcases hx : x.e_i with ⟨c, l, e, co⟩; simp only [UEdge.mk.injEq, true_and]
    have := hPre.col_i; rw [hx] at this; exact this.symm
  have hej_mk : (⟨x.F_j.center, (multiFanUEdge x.F_j).leaf, (multiFanUEdge x.F_j).edge, x.α⟩ : UEdge ℕ ℕ) =
      multiFanUEdge x.F_j := by simp [multiFanUEdge, ← hfj_col]
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q,
      x.U, x.idMap2) with hres1 _ hr1_1 hr01_1 hpres1
  have hclean1 : ParDictClean ds_1 := hclean.of_preservesNonPsi hpres1
  have hU1_eq : U' = x.U.erase (.edge x.e_i) := by
    rw [hei_mk] at hres1 hr1_1; exact delete_edge_eq_erase hrot.he_i_U hres1 hr1_1 hr01_1
  subst hU1_eq
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan (rotateMultiFan x.χ x.F_i x.p) x.F_j x.q,
      x.U.erase (.edge x.e_i), idMap') with hres2 _ hr1_2 hr01_2 hpres2
  have hclean2 : ParDictClean ds_2 := hclean1.of_preservesNonPsi hpres2
  have hU2_eq : U' = (x.U.erase (.edge x.e_i)).erase (.edge (multiFanUEdge x.F_j)) := by
    rw [hej_mk] at hres2 hr1_2; exact delete_edge_eq_erase hej_U1 hres2 hr1_2 hr01_2
  subst hU2_eq
  have hfin' : MultiPruneCase3FinishPre { x with idMap2 := idMap'_1 } :=
    ⟨hfin.deg_ok, hfin.inv, hfin.nodup, hfin.Fj_mem, hfin.center_not, hfin.p_lt, hfin.q_lt,
     hfin.hw_leaf, hfin.w_lt, hfin.ui_lt, hfin.uj_lt, hfin.rot⟩
  rw [hPre.Fi_c]
  sep_step from { x with idMap2 := idMap'_1 }
  rw [← hPre.Fi_c]
  sep_step

/-! ### `multiPruneCase3RotJProg` and `multiPruneCase3Prog` -/

wram_def multiPruneCase3RotJProg
    (fCopyOut fRotateChainU fReadField fDelBoth fMultiFanDel fZeroBuf3 : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, wv, eiw, fidJ, q, vBuf, eBuf, pBuf) {
  kj := fCopyOut(fpH, fidJ, vBuf, eBuf, pBuf)
  d3 := fRotateChainU(cH, uH, q, 0, eBuf, pBuf)
  ejw := mem[eBuf + q]
  uj := fReadField(fpH, fidJ, 1)
  v0j := mem[vBuf]
  e0j := mem[eBuf]
  d4 := fDelBoth(cH, uH, ui, vi, ei, uj, v0j, e0j, wv, eiw, ejw, alpha)
  d7 := fMultiFanDel(fpH, metaBuf, fidJ)
  d8 := fZeroBuf3(vBuf, eBuf, pBuf, kj)
  return 0
}

structure MultiPruneCase3Ctx where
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

structure MultiPruneCase3Pre (x : MultiPruneCase3Ctx) (p fidJ q : ℕ) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  deg_ok : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v + 1 ≤ x.cCfg.κ
  inv : MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ x.processed (x.e_i :: x.rem)
    x.χ x.U x.ℱ x.fMeta
  nodup : (x.processed ++ x.e_i :: x.rem).Nodup
  col_i : x.e_i.color = x.α
  Fi_avoid : x.G.IsMultiUAvoiding x.cCfg.κ x.μ x.χ x.U x.F_i
  Fi_edge : IsMultiVizingFanOfUEdge x.F_i x.e_i
  Fi_valid : FanPoolValidFan x.fpCfg (toPoolFan x.F_i)
  hu_not : ∀ F ∈ x.ℱ, x.e_i.center ∉ F.vertices
  fidJ_lt : fidJ < x.fpCfg.m
  fidJ_some : x.fanMap fidJ = some x.F_j
  Fj_mem : x.F_j ∈ x.ℱ
  pref_nil : x.pref x.F_j = []
  p_lt : p < x.F_i.leaves.length
  q_lt : q < x.F_j.leaves.length
  hprev : ∀ (r : ℕ) (hr : r < p), ∀ F ∈ x.ℱ, (x.F_i.leaves[r]'(by omega)).vertex ∉ F.vertices
  hw_eq : x.F_j.leaves[q].vertex = x.F_i.leaves[p].vertex
  vCap_i : x.F_i.leaves.length ≤ x.vCap
  vCap_j : x.F_j.leaves.length ≤ x.vCap

def multiPruneCase3RotJSpec (w : ℕ) : OSpec DictState (MultiPruneCase3Ctx × ℕ) where
  pre := fun (x, p) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α,
          (x.F_i.leaves.getD p ⟨0, 0, ∅, 0⟩).vertex, (x.F_i.leaves.getD p ⟨0, 0, ∅, 0⟩).edge,
          fidJ, q, vBuf, eBuf, pBuf] ∧
        ParDictClean ds ∧
        MultiPruneCase3Pre x p fidJ q⌝ *
      coloringDS w cH x.cCfg x.G (rotateMultiFan x.χ x.F_i p) ds *
      uCompDS w uH x.cCfg x.uCfg x.G (rotateMultiFan x.χ x.F_i p) x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap
  post := fun (x, p) args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α,
          (x.F_i.leaves.getD p ⟨0, 0, ∅, 0⟩).vertex, (x.F_i.leaves.getD p ⟨0, 0, ∅, 0⟩).edge,
          fidJ, q, vBuf, eBuf, pBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (x.ℱ.erase x.F_j)
        (Function.update x.fanMap fidJ none) x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap

theorem multiPruneCase3RotJProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fCopyOut fRotateChainU fReadField fDelBoth fMultiFanDel fZeroBuf3 : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiPruneCase3RotJProg fCopyOut fRotateChainU fReadField fDelBoth fMultiFanDel fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ => 80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ => 2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelBoth : OMeets (rdictOracle w dp isPriv) w p fDelBoth
      ((multiPruneCase3DelBothSpec w).withCost fun _ _ => 5760))
    (hFanDel : OMeets (rdictOracle w dp isPriv) w p fMultiFanDel
      (((multiFanPoolDeleteSpec w).withCost fun x _ =>
        125 * x.2.2.2.2.2.2.2.2.2.leaves.length + 520).toOSpec DictState))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase3RotJSpec w).withCost fun x _ => 2815 * x.1.F_j.leaves.length + 6620) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨x, p_i⟩ with hclean hPre
  sep_words
  have hW_fp : FanPoolWordOk w x.fpCfg := by assumption
  have h12_lt : 12 < 2 ^ w := by have := hW_fp.hdr_lt; omega
  have hFj_valid := (hPre.inv.fans_valid x.F_j hPre.Fj_mem).1.1
  have hcenter_not : ∀ F ∈ x.ℱ, x.F_i.center ∉ F.vertices := by
    rw [hPre.Fi_edge.1]; exact hPre.hu_not
  have hrot := multiPruneProgInv_step_case3_rotate hPre.inv hPre.nodup hPre.col_i hPre.Fi_avoid
    hPre.Fi_edge hcenter_not hPre.Fj_mem hPre.p_lt hPre.q_lt hPre.hprev hPre.hw_eq
  have hp_lt := hPre.p_lt; have hq_lt := hPre.q_lt
  have hvCap_j := hPre.vCap_j
  have hfidJ_lt := hPre.fidJ_lt; have hfidJ_some := hPre.fidJ_some
  have hpref_nil := hPre.pref_nil
  have hpar_Fj : ∀ (r : ℕ) (hr : r < x.F_j.leaves.length), 0 < r → x.F_j.leaves[r].parent < r :=
    fun _ hr hpos => hFj_valid.parent_lt hr hpos
  have hch_le : (x.F_j.parentChain q).length ≤ x.F_j.leaves.length :=
    parentChain_length_le_leaves hpar_Fj hq_lt
  have hvc_Fj1 := hrot.hFj_avoid₁.1.parentChain_isValidRotationChain hq_lt
  have hvCap_j_pool : (toPoolFan x.F_j).leaves.length ≤ x.vCap := by simpa using hvCap_j
  have ⟨hlej_len, hlcj_len, hlvj_len, hbufj_eq, hbufj_zv, hbufj_ze, hbufj_zc⟩ :=
    leafBuf_getD hvCap_j_pool
  have hbufj_multi : ∀ (i : ℕ) (hi : i < x.F_j.leaves.length),
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).getD i 0 =
        x.F_j.leaves[i].edge ∧
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).getD i 0 =
        x.F_j.leaves[i].parent := by
    intro i hi
    have h := hbufj_eq i (by simpa using hi)
    simpa [toPoolFan] using h
  have ⟨hv0j_eq, he0j_eq⟩ := multiLeafBuf_head hFj_valid.nonempty hvCap_j
  have hejw_eq : ((toPoolFan x.F_j).leafEdges ++
      List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0)[q]'(by omega) =
      (x.F_j.leaves.getD q ⟨0, 0, ∅, 0⟩).edge := by
    rw [List.getD_eq_getElem _ _ hq_lt]
    have := (hbufj_multi q hq_lt).1; rwa [List.getD_eq_getElem _ 0 (by omega)] at this
  have hw_lt : x.F_i.leaves[p_i].vertex < x.cCfg.n := by
    rw [← hPre.n_eq]
    exact hPre.Fi_valid.2.2.1 _ (by
      rw [toPoolFan_vertices, MultiVizingFan.vertices]; exact List.mem_cons_of_mem _
        (by rw [MultiVizingFan.leafVertices]; exact List.mem_map.mpr ⟨_, List.getElem_mem hp_lt, rfl⟩))
  have hui_lt : x.F_i.center < x.cCfg.n := by
    rw [← hPre.n_eq]; exact hPre.Fi_valid.2.2.1 _ (by simp [toPoolFan_vertices, MultiVizingFan.vertices])
  sep_apply coloringDS_le_ends w cH x.cCfg x.G (rotateMultiFan x.χ x.F_i p_i) ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  have huj_lt : x.F_j.center < x.cCfg.n :=
    hends_lt _ hrot.hejw_mem _ (hrot.hejw_ends ▸ Sym2.mem_mk_right _ _)
  sep_apply multiFanPoolDS_eq w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb
  have hM : MultiMetaInv x.fpCfg x.ℱ x.fanMap x.fMeta x.pref pPref metaL := by assumption
  have hpool_map : poolMap x.fanMap fidJ = some (toPoolFan x.F_j) := by simp [poolMap, hfidJ_some]
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb,
      toPoolFan x.F_j, x.vCap)
  have hkj : kj = x.F_j.leaves.length := by simpa using (by assumption : kj = (toPoolFan x.F_j).leaves.length)
  subst hkj
  have h0_le_k : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_imp : 0 < 0 → 0 ∈ x.G.miss x.cCfg.κ (rotateMultiFan x.χ x.F_i p_i) x.F_j.center ∧
      ∀ h : q < x.F_j.leaves.length,
        0 ∈ x.G.miss x.cCfg.κ (rotateMultiFan x.χ x.F_i p_i) (x.F_j.leaves[q]'h).vertex :=
    fun h => by omega
  have hlej_ge : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hlcj_ge : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  sep_step from (x.cCfg, x.uCfg, x.G, rotateMultiFan x.χ x.F_i p_i, x.U, x.idMap, x.F_j, q, 0,
      (toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0) with
    hpres_rot
  simp only [↓reduceIte]
  have hclean1 : ParDictClean ds_1 := hclean.of_preservesNonPhi hpres_rot
  sep_step; rw [hejw_eq] at hejw; subst hejw
  sep_step from (x.fpCfg, x.G, poolSet x.ℱ, poolMap x.fanMap, pPref, x.S, x.fb, x.lb) with hrf1
  have huj_eq : uj = x.F_j.center := by
    simpa [toPoolFan] using (hrf1 (toPoolFan x.F_j) hpool_map).2.1 rfl
  subst huj_eq
  clear hrf1
  sep_apply multiFanPoolDS_intro hM
  have hv0j_eq' : ((toPoolFan x.F_j).leafVertices ++
      List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0)[0]'(by
        have := List.length_pos_iff.mpr hFj_valid.nonempty; omega) = (multiFanUEdge x.F_j).leaf := by
    simpa using hv0j_eq
  have he0j_eq' : ((toPoolFan x.F_j).leafEdges ++
      List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0)[0]'(by
        have := List.length_pos_iff.mpr hFj_valid.nonempty; omega) = (multiFanUEdge x.F_j).edge := by
    simpa using he0j_eq
  sep_step; rw [hv0j_eq'] at hv0j; subst hv0j
  sep_step; rw [he0j_eq'] at he0j; subst he0j
  let finCtx : MultiPruneCase3FinishCtx :=
    ⟨x.cCfg, x.uCfg, x.G, x.μ, x.α, x.χ₀, x.U₀, x.processed, x.rem, x.χ, x.U, x.idMap,
     x.ℱ, x.fMeta, x.e_i, x.F_i, x.F_j, p_i, q⟩
  have hDelPre : MultiPruneCase3DelBothPre finCtx :=
    ⟨hPre.col_i, hPre.Fi_edge.1.symm,
     ⟨hPre.deg_ok, hPre.inv, hPre.nodup, hPre.Fj_mem, hcenter_not, hp_lt, hq_lt, hPre.hw_eq,
      hw_lt, hui_lt, huj_lt, hrot⟩⟩
  sep_step from finCtx
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.fMeta, x.pref, x.S, x.fb, x.lb, x.F_j)
  have hle1 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hle2 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hle3 : x.F_j.leaves.length ≤
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length := by omega
  have hbufj_zv' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbufj_zv
  have hbufj_ze' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbufj_ze
  have hbufj_zc' : ∀ j, x.F_j.leaves.length ≤ j →
      j < ((toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).length →
      ((toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0).getD j 0 = 0 := by
    simpa using hbufj_zc
  sep_step from ((toPoolFan x.F_j).leafVertices ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafEdges ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0,
      (toPoolFan x.F_j).leafColors ++ List.replicate (x.vCap - (toPoolFan x.F_j).leaves.length) 0,
      x.F_j.leaves.length)
  rw [hlvj_len, hlej_len, hlcj_len]
  sep_step

/-- Full Case 3 of multigraph `Prune-Vizing-Fans`: rotate `F_i` to `p`, extract `(w, e_iw)`, zero
scratch buffers `(vBuf, eBuf, pBuf)` of length `vCap`, and call `multiPruneCase3RotJProg`. -/
wram_def multiPruneCase3Prog (fRotateChainU fZeroBuf3 fRotJ : ℕ)
    (cH, uH, fpH, metaBuf, ui, vi, ei, alpha, vCap, p, fidJ, q, vBuf, eBuf, pBuf) {
  d1 := fRotateChainU(cH, uH, p, 0, eBuf, pBuf)
  wv := mem[vBuf + p]
  eiw := mem[eBuf + p]
  d2 := fZeroBuf3(vBuf, eBuf, pBuf, vCap)
  d3 := fRotJ(cH, uH, fpH, metaBuf, ui, vi, ei, alpha, wv, eiw, fidJ, q, vBuf, eBuf, pBuf)
  return 0
}

def multiPruneCase3Spec (w : ℕ) : OSpec DictState MultiPruneCase3Ctx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (p : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.vCap,
          p, fidJ, q, vBuf, eBuf, pBuf] ∧
        ParDictClean ds ∧
        MultiPruneCase3Pre x p fidJ q ∧
        x.vL.length = x.vCap ∧ x.eL.length = x.vCap ∧ x.pL.length = x.vCap ∧
        (∀ (i : ℕ) (hi : i < x.F_i.leaves.length),
          x.vL.getD i 0 = x.F_i.leaves[i].vertex ∧
          x.eL.getD i 0 = x.F_i.leaves[i].edge ∧
          x.pL.getD i 0 = x.F_i.leaves[i].parent)⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G x.ℱ x.fanMap x.fMeta x.pref x.S x.fb x.lb *
      Assn.list vBuf x.vL * Assn.list eBuf x.eL * Assn.list pBuf x.pL
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (metaBuf : ℕ) (p : ℕ) (fidJ : ℕ) (q : ℕ)
      (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ)
      (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ)) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, metaBuf, x.e_i.center, x.e_i.leaf, x.e_i.edge, x.α, x.vCap,
          p, fidJ, q, vBuf, eBuf, pBuf] ∧
        r = 0 ∧ ParDictClean ds' ∧
        MultiPruneProgInv x.G x.cCfg.κ x.μ x.α x.χ₀ x.U₀ (x.processed ++ [x.e_i]) x.rem
          χ' U' (x.ℱ.erase x.F_j) x.fMeta⌝ *
      coloringDS w cH x.cCfg x.G χ' ds' *
      uCompDS w uH x.cCfg x.uCfg x.G χ' U' idMap' ds' *
      multiFanPoolDS w fpH metaBuf x.fpCfg x.G (x.ℱ.erase x.F_j)
        (Function.update x.fanMap fidJ none) x.fMeta x.pref x.S x.fb x.lb *
      Assn.free vBuf x.vCap * Assn.free eBuf x.vCap * Assn.free pBuf x.vCap

theorem multiPruneCase3Prog_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateChainU fZeroBuf3 fRotJ : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiPruneCase3Prog fRotateChainU fZeroBuf3 fRotJ))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ => 2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState))
    (hRotJ : OMeets (rdictOracle w dp isPriv) w p fRotJ
      ((multiPruneCase3RotJSpec w).withCost fun x _ => 2815 * x.1.F_j.leaves.length + 6620)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiPruneCase3Spec w).withCost fun x _ =>
        2565 * x.F_i.leaves.length + 2815 * x.F_j.leaves.length + 45 * x.vCap + 6760) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hclean hPre hvL_len heL_len hpL_len hbuf_eq
  sep_words
  have hFi_valid := hPre.Fi_avoid.1
  have hp_lt := hPre.p_lt
  have hvCap_i := hPre.vCap_i
  have hpar_Fi : ∀ (r : ℕ) (hr : r < x.F_i.leaves.length), 0 < r → x.F_i.leaves[r].parent < r :=
    fun _ hr hpos => hFi_valid.parent_lt hr hpos
  have hch_le : (x.F_i.parentChain p_1).length ≤ x.F_i.leaves.length :=
    parentChain_length_le_leaves hpar_Fi hp_lt
  have hvc_Fi := hFi_valid.parentChain_isValidRotationChain hp_lt
  have hwv_eq : x.vL[p_1]'(by omega) = (x.F_i.leaves.getD p_1 ⟨0, 0, ∅, 0⟩).vertex := by
    rw [List.getD_eq_getElem _ _ hp_lt]
    have := (hbuf_eq p_1 hp_lt).1; rwa [List.getD_eq_getElem x.vL 0 (by omega)] at this
  have heiw_eq : x.eL[p_1]'(by omega) = (x.F_i.leaves.getD p_1 ⟨0, 0, ∅, 0⟩).edge := by
    rw [List.getD_eq_getElem _ _ hp_lt]
    have := (hbuf_eq p_1 hp_lt).2.1; rwa [List.getD_eq_getElem x.eL 0 (by omega)] at this
  have h0_le_k : 0 ≤ x.cCfg.κ := Nat.zero_le _
  have h0_imp : 0 < 0 → 0 ∈ x.G.miss x.cCfg.κ x.χ x.F_i.center ∧
      ∀ h : p_1 < x.F_i.leaves.length, 0 ∈ x.G.miss x.cCfg.κ x.χ (x.F_i.leaves[p_1]'h).vertex :=
    fun h => by omega
  have heL_ge : x.F_i.leaves.length ≤ x.eL.length := by omega
  have hpL_ge : x.F_i.leaves.length ≤ x.pL.length := by omega
  have hbuf_ep : ∀ (i : ℕ) (hi : i < x.F_i.leaves.length),
      x.eL.getD i 0 = x.F_i.leaves[i].edge ∧ x.pL.getD i 0 = x.F_i.leaves[i].parent :=
    fun i hi => ⟨(hbuf_eq i hi).2.1, (hbuf_eq i hi).2.2⟩
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F_i, p_1, 0, x.eL, x.pL) with hpres_rot
  simp only [↓reduceIte]
  have hclean1 : ParDictClean ds_1 := hclean.of_preservesNonPhi hpres_rot
  sep_step; rw [hwv_eq] at hwv; subst hwv
  sep_step; rw [heiw_eq] at heiw; subst heiw
  have hle1 : x.vCap ≤ x.vL.length := by omega
  have hle2 : x.vCap ≤ x.eL.length := by omega
  have hle3 : x.vCap ≤ x.pL.length := by omega
  have hzv : ∀ j, x.vCap ≤ j → j < x.vL.length → x.vL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hze : ∀ j, x.vCap ≤ j → j < x.eL.length → x.eL.getD j 0 = 0 := fun _ h1 h2 => by omega
  have hzp : ∀ j, x.vCap ≤ j → j < x.pL.length → x.pL.getD j 0 = 0 := fun _ h1 h2 => by omega
  sep_step from (x.vL, x.eL, x.pL, x.vCap)
  rw [hvL_len, heL_len, hpL_len]
  sep_step from (x, p_1)
  sep_step

end Vizing.MultiConstructProg
