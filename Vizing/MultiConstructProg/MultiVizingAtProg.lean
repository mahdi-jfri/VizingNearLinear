module

public import Vizing.DS9.AltPathFlipU
public import Vizing.FanProg.RotateChain
public import Vizing.MultiConstruct.UpdatePathTrunc

/-!
# Core Multigraph Vizing Activation (`Vizing/MultiConstructProg/MultiVizingAtProg.lean`)

Implements and verifies the zero-scratch core multigraph Vizing fan activation procedures using
the cached metadata `(vizingCol, repeatIdx, isTriv) = multiFanMeta G κ χ₀ F`:

* `multiVizingTrivProg` (`OMeets`, `2565 * |F.parentChain (k-1)| + 170`): executes
  `G.multiVizing κ χ F` and `uFindComponent` on a trivial fan `F` (`isTriv = 1`).
* `multiVizingRotTargetProg` (`OMeets`): post-flip parent-chain rotation to `k - 1` (`y = v_j`)
  or `repIdx` (`y ≠ v_j`).
* `multiVizingNonTrivProg` (`OMeets`, `5200 * (multiVizingAt G κ χ F).2 + 3100`): implements
  `Vizing.multiVizingAt` for a non-trivial fan `F` (`isTriv = 0`), handling both Case-1 first-edge
  truncation (`colEdgeOfColor(u, vCol) == 0`) and normal non-trivial `G.multiVizing` (flipping `P`
  via `altPathFlipU`, rotating via `multiVizingRotTargetProg`, querying `uFindComponent` via
  `multiVizingDamagedQuery_eq_parity`, and leaving `outBuf[0] = y` and `outBuf[1] = 0`).
-/

@[expose] public section

namespace Vizing.MultiConstructProg

open WordRAM Vizing.DS9 Vizing.FanProg Vizing.EdgeGraph
open scoped WordRAM.Sep

/-! ### Pure helpers -/

private theorem dictPreservesNonPhi_trans {ds₁ ds₂ ds₃ : DictState}
    (h12 : DictPreservesNonPhi ds₁ ds₂) (h23 : DictPreservesNonPhi ds₂ ds₃) :
    DictPreservesNonPhi ds₁ ds₃ := fun k hk =>
  (h23 k hk).trans (h12 k hk)

private theorem parentChainVertices_last_eq {F : MultiVizingFan ℕ ℕ}
    (hpar : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {idx : ℕ} (hidx : idx < F.leaves.length) :
    (F.parentChainVertices idx)[(F.parentChainVertices idx).length - 1]'(by
      rw [F.parentChainVertices_length hpar hidx]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil idx); omega) =
      (F.leaves[idx]'hidx).vertex := by
  have hvlen := F.parentChainVertices_length hpar hidx
  have hpos : 0 < (F.parentChain idx).length := List.length_pos_iff.mpr (F.parentChain_ne_nil idx)
  rw [F.parentChainVertices_getElem hpar hidx (by omega)]
  have hlast : (F.parentChain idx)[(F.parentChainVertices idx).length - 1]'(by omega) = idx := by
    have hidx' : (F.parentChainVertices idx).length - 1 = (F.parentChain idx).length - 1 := by omega
    simp only [hidx', ← List.getLast_eq_getElem (F.parentChain_ne_nil idx)]
    exact F.parentChain_getLast idx
  simp only [hlast]

/-! ### `multiVizingTrivProg`: trivial multigraph fan activation (`isTriv = 1`) -/

/-- Execute `G.multiVizing κ χ F` and query `G.multiVizingDamagedQuery κ χ F = (u, vCol)`
for a trivial multigraph Vizing fan `F`. -/
wram_def multiVizingTrivProg (fRotateChainU fFindComp : ℕ)
    (cH, uH, u, repIdx, vCol, eBuf, pBuf) {
  d := fRotateChainU(cH, uH, repIdx, vCol, eBuf, pBuf)
  dam := fFindComp(uH, u, vCol)
  return dam
}

structure MultiVizingTrivCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  F : MultiVizingFan ℕ ℕ
  esL : List ℕ
  psL : List ℕ

def multiVizingTrivSpec (w : ℕ) : OSpec DictState MultiVizingTrivCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, x.F.center, x.F.leaves.length - 1,
          x.G.multiVizingColor x.cCfg.κ x.χ x.F, eBuf, pBuf] ∧
        x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F ∧
        x.F.IsTrivial x.G x.cCfg.κ x.χ ∧
        x.F.center < x.cCfg.n ∧
        x.F.leaves.length ≤ x.esL.length ∧ x.F.leaves.length ≤ x.psL.length ∧
        (∀ (i : ℕ) (hi : i < x.F.leaves.length),
          x.esL.getD i 0 = x.F.leaves[i].edge ∧ x.psL.getD i 0 = x.F.leaves[i].parent)⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.list eBuf x.esL * Assn.list pBuf x.psL
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let q := x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F
      ⌜args = [cH, uH, x.F.center, x.F.leaves.length - 1,
          x.G.multiVizingColor x.cCfg.κ x.χ x.F, eBuf, pBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
        (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
        (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH x.cCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      Assn.list eBuf x.esL * Assn.list pBuf x.psL

theorem multiVizingTrivProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateChainU fFindComp : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingTrivProg fRotateChainU fFindComp))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ =>
        2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hFindComp : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingTrivSpec w).withCost fun x _ =>
        2565 * (x.F.parentChain (x.F.leaves.length - 1)).length + 170) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hF htriv hu_lt hes_len hps_len hbuf
  sep_words
  have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : x.F.leaves.length - 1 < x.F.leaves.length := by omega
  have hpar : ∀ (r : ℕ) (hr : r < x.F.leaves.length), 0 < r → x.F.leaves[r].parent < r :=
    fun _ hr hpos => hF.parent_lt hr hpos
  obtain ⟨hvc, hc_u, hc_last, hmv_eq⟩ := multiVizing_trivial_validChain hF htriv
  rw [parentChainVertices_last_eq hpar hk1] at hc_last
  have hc_bounds : 1 ≤ x.G.multiVizingColor x.cCfg.κ x.χ x.F ∧
      x.G.multiVizingColor x.cCfg.κ x.χ x.F ≤ x.cCfg.κ := (mem_miss.mp hc_u).1
  have hc_ne0 : x.G.multiVizingColor x.cCfg.κ x.χ x.F ≠ 0 := by omega
  have hc_miss_imp : 0 < x.G.multiVizingColor x.cCfg.κ x.χ x.F →
      x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center ∧
      ∀ h : x.F.leaves.length - 1 < x.F.leaves.length,
        x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈ x.G.miss x.cCfg.κ x.χ (x.F.leaves[x.F.leaves.length - 1]'h).vertex :=
    fun _ => ⟨hc_u, fun _ => hc_last⟩
  have hq_eq : x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F =
      (x.F.center, x.G.multiVizingColor x.cCfg.κ x.χ x.F) := by
    simp [EdgeGraph.multiVizingDamagedQuery, htriv]
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F, x.F.leaves.length - 1,
      x.G.multiVizingColor x.cCfg.κ x.χ x.F, x.esL, x.psL) with hpres
  have hupd_eq : (if x.G.multiVizingColor x.cCfg.κ x.χ x.F = 0 then
        rotateMultiFan x.χ x.F (x.F.leaves.length - 1)
      else Function.update (rotateMultiFan x.χ x.F (x.F.leaves.length - 1))
        (x.F.leaves.getD (x.F.leaves.length - 1) ⟨0, 0, ∅, 0⟩).edge
        (some (x.G.multiVizingColor x.cCfg.κ x.χ x.F))) =
      (x.G.multiVizing x.cCfg.κ x.χ x.F).1 := by
    simp only [hc_ne0, ↓reduceIte, List.getD_eq_getElem x.F.leaves _ hk1]
    exact hmv_eq.symm
  rw [hupd_eq]
  sep_step from (x.cCfg, x.uCfg, x.G, (x.G.multiVizing x.cCfg.κ x.χ x.F).1, x.U, x.idMap) with
    hdam_eq hres hpos h0
  rw [hq_eq]
  sep_step

/-! ### `multiVizingRotTargetProg`: post-flip parent-chain rotation -/

/-- After flipping `P = G.multiVizingPath κ χ F`, rotate along `parentChain (k - 1)` if `y == vj`
or `parentChain repIdx` if `y != vj`, coloring the terminal edge `vCol`. -/
wram_def multiVizingRotTargetProg (fRotateChainU : ℕ)
    (cH, uH, y, vj, k, repIdx, vCol, eBuf, pBuf) {
  if y == vj {
    km1 := k - 1
    d1 := fRotateChainU(cH, uH, km1, vCol, eBuf, pBuf)
    return 0
  } else {
    d2 := fRotateChainU(cH, uH, repIdx, vCol, eBuf, pBuf)
    return 0
  }
}

structure MultiVizingRotTargetCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  F : MultiVizingFan ℕ ℕ
  esL : List ℕ
  psL : List ℕ

def multiVizingRotTargetSpec (w : ℕ) : OSpec DictState MultiVizingRotTargetCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let c := x.G.multiVizingColor x.cCfg.κ x.χ x.F
      let j := x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F
      let P := x.G.multiVizingPath x.cCfg.κ x.χ x.F
      let y := x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
      let χ₁ := flipPath x.χ x.F.prime c P
      ⌜args = [cH, uH, y, (x.F.leaves.getD j ⟨0, 0, ∅, 0⟩).vertex,
          x.F.leaves.length, j, c, eBuf, pBuf] ∧
        x.G.IsPartialColoring x.cCfg.κ x.χ ∧
        x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F ∧
        ¬ x.F.IsTrivial x.G x.cCfg.κ x.χ ∧
        x.F.leaves.length ≤ x.esL.length ∧ x.F.leaves.length ≤ x.psL.length ∧
        (∀ (i : ℕ) (hi : i < x.F.leaves.length),
          x.esL.getD i 0 = x.F.leaves[i].edge ∧ x.psL.getD i 0 = x.F.leaves[i].parent)⌝ *
      coloringDS w cH x.cCfg x.G χ₁ ds *
      uCompDS w uH x.cCfg x.uCfg x.G χ₁ x.U x.idMap ds *
      Assn.list eBuf x.esL * Assn.list pBuf x.psL
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let c := x.G.multiVizingColor x.cCfg.κ x.χ x.F
      let j := x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F
      let y := x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
      ⌜args = [cH, uH, y, (x.F.leaves.getD j ⟨0, 0, ∅, 0⟩).vertex,
          x.F.leaves.length, j, c, eBuf, pBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH x.cCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (x.G.multiVizing x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      Assn.list eBuf x.esL * Assn.list pBuf x.psL

theorem multiVizingRotTargetProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRotateChainU : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingRotTargetProg fRotateChainU))
    (isPriv : ℕ → Bool)
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ =>
        2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingRotTargetSpec w).withCost fun x _ =>
        let j := x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F
        let y := x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
        let idx := if y = (x.F.leaves.getD j ⟨0, 0, ∅, 0⟩).vertex then x.F.leaves.length - 1 else j
        2565 * (x.F.parentChain idx).length + 100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hχ hF hnt hes_len hps_len hbuf
  sep_words
  have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hk1 : x.F.leaves.length - 1 < x.F.leaves.length := by omega
  obtain ⟨hj1, _⟩ := x.G.multiVizingRepeatIndex_spec hF hnt
  have hj : x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F < x.F.leaves.length := by omega
  have hpar : ∀ (r : ℕ) (hr : r < x.F.leaves.length), 0 < r → x.F.leaves[r].parent < r :=
    fun _ hr hpos => hF.parent_lt hr hpos
  have hvj_getD : (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).vertex =
      (x.F.leaves[x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F]'hj).vertex := by
    rw [List.getD_eq_getElem _ _ hj]
  sep_step
  · -- `y == vj`: Case 2, rotate `k - 1`
    have hy_eq : x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F =
        (x.F.leaves[x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F]'hj).vertex := by
      rw [← hvj_getD]; exact hcond
    have hite : (if x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F =
        (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).vertex
        then x.F.leaves.length - 1 else x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) =
        x.F.leaves.length - 1 := by simp [hcond]
    obtain ⟨hvc, hc_u, hc_last, hmv_eq⟩ := multiVizing_case2_validChain hχ hF hnt hy_eq
    rw [parentChainVertices_last_eq hpar hk1] at hc_last
    have hc_bounds : 1 ≤ x.G.multiVizingColor x.cCfg.κ x.χ x.F ∧
        x.G.multiVizingColor x.cCfg.κ x.χ x.F ≤ x.cCfg.κ := (mem_miss.mp hc_u).1
    have hc_ne0 : x.G.multiVizingColor x.cCfg.κ x.χ x.F ≠ 0 := by omega
    have hc_miss_imp : 0 < x.G.multiVizingColor x.cCfg.κ x.χ x.F →
        x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈
          x.G.miss x.cCfg.κ (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F.center ∧
        ∀ h : x.F.leaves.length - 1 < x.F.leaves.length,
          x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈
            x.G.miss x.cCfg.κ (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
              (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) (x.F.leaves[x.F.leaves.length - 1]'h).vertex :=
      fun _ => ⟨hc_u, fun _ => hc_last⟩
    rw [hite]
    sep_step; subst hkm1
    sep_step from (x.cCfg, x.uCfg, x.G,
        flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F) (x.G.multiVizingPath x.cCfg.κ x.χ x.F),
        x.U, x.idMap, x.F, x.F.leaves.length - 1, x.G.multiVizingColor x.cCfg.κ x.χ x.F, x.esL, x.psL)
      with hpres
    have hupd_eq : (if x.G.multiVizingColor x.cCfg.κ x.χ x.F = 0 then
          rotateMultiFan (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F (x.F.leaves.length - 1)
        else Function.update
          (rotateMultiFan (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F (x.F.leaves.length - 1))
          (x.F.leaves.getD (x.F.leaves.length - 1) ⟨0, 0, ∅, 0⟩).edge
          (some (x.G.multiVizingColor x.cCfg.κ x.χ x.F))) =
        (x.G.multiVizing x.cCfg.κ x.χ x.F).1 := by
      simp only [hc_ne0, ↓reduceIte, List.getD_eq_getElem x.F.leaves _ hk1]
      exact hmv_eq.symm
    rw [hupd_eq]
    sep_step
  · -- `y != vj`: Case 1, rotate `j`
    have hy_ne : x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F ≠
        (x.F.leaves[x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F]'hj).vertex := by
      rw [← hvj_getD]; exact hcond
    have hite : (if x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F =
        (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).vertex
        then x.F.leaves.length - 1 else x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) =
        x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F := ite_eq_right_iff.mpr (fun h => absurd h hcond)
    obtain ⟨hvc, hc_u, hc_last, hmv_eq⟩ := multiVizing_case1_validChain hχ hF hnt hy_ne
    rw [parentChainVertices_last_eq hpar hj] at hc_last
    have hc_bounds : 1 ≤ x.G.multiVizingColor x.cCfg.κ x.χ x.F ∧
        x.G.multiVizingColor x.cCfg.κ x.χ x.F ≤ x.cCfg.κ := (mem_miss.mp hc_u).1
    have hc_ne0 : x.G.multiVizingColor x.cCfg.κ x.χ x.F ≠ 0 := by omega
    have hc_miss_imp : 0 < x.G.multiVizingColor x.cCfg.κ x.χ x.F →
        x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈
          x.G.miss x.cCfg.κ (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F.center ∧
        ∀ h : x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F < x.F.leaves.length,
          x.G.multiVizingColor x.cCfg.κ x.χ x.F ∈
            x.G.miss x.cCfg.κ (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
              (x.G.multiVizingPath x.cCfg.κ x.χ x.F))
              (x.F.leaves[x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F]'h).vertex :=
      fun _ => ⟨hc_u, fun _ => hc_last⟩
    rw [hite]
    sep_step from (x.cCfg, x.uCfg, x.G,
        flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F) (x.G.multiVizingPath x.cCfg.κ x.χ x.F),
        x.U, x.idMap, x.F, x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F,
        x.G.multiVizingColor x.cCfg.κ x.χ x.F, x.esL, x.psL) with hpres
    have hupd_eq : (if x.G.multiVizingColor x.cCfg.κ x.χ x.F = 0 then
          rotateMultiFan (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F)
        else Function.update
          (rotateMultiFan (flipPath x.χ x.F.prime (x.G.multiVizingColor x.cCfg.κ x.χ x.F)
            (x.G.multiVizingPath x.cCfg.κ x.χ x.F)) x.F (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F))
          (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).edge
          (some (x.G.multiVizingColor x.cCfg.κ x.χ x.F))) =
        (x.G.multiVizing x.cCfg.κ x.χ x.F).1 := by
      simp only [hc_ne0, ↓reduceIte, List.getD_eq_getElem x.F.leaves _ hj]
      exact hmv_eq.symm
    rw [hupd_eq]
    sep_step

/-! ### `multiVizingNonTrivProg`: `Vizing.multiVizingAt` on a non-trivial fan (`isTriv = 0`) -/

/-- Execute `Vizing.multiVizingAt G κ χ F` for a non-trivial multigraph fan `F` using cached
`(vCol, repIdx) = (multiRepeatColor F, multiRepeatIndex F)`:
* If `colEdgeOfColor(u, vCol) == 0` (`vCol ∈ miss(u)`, Case-1 truncation): rotate `repIdx` with
  `vCol`, write `outBuf[0] := u`, and return `0`.
* Else: flip `P` via `altPathFlipU`, rotate via `multiVizingRotTargetProg`, query `uFindComponent`
  for `G.multiVizingDamagedQuery κ χ F`, leave `(outBuf ↦ y) * (outBuf + 1 ↦ 0)`, and return `dam`. -/
wram_def multiVizingNonTrivProg (fEdgeOfColor fRotateChainU fAltFlipU fRotTarget fFindComp : ℕ)
    (cH, uH, u, alpha, k, vCol, repIdx, vBuf, eBuf, pBuf, outBuf) {
  r := fEdgeOfColor(cH, u, vCol)
  if r == 0 {
    d1 := fRotateChainU(cH, uH, repIdx, vCol, eBuf, pBuf)
    mem[outBuf] := u
    return 0
  } else {
    y := fAltFlipU(cH, uH, u, alpha, vCol, outBuf)
    len := mem[outBuf + 1]
    mem[outBuf + 1] := 0
    vj := mem[vBuf + repIdx]
    d2 := fRotTarget(cH, uH, y, vj, k, repIdx, vCol, eBuf, pBuf)
    parity := len % 2
    if parity == 1 {
      dam := fFindComp(uH, y, alpha)
      return dam
    } else {
      dam := fFindComp(uH, y, vCol)
      return dam
    }
  }
}

structure MultiVizingNonTrivCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  μ : ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  F : MultiVizingFan ℕ ℕ
  vsL : List ℕ
  esL : List ℕ
  psL : List ℕ

structure MultiVizingNonTrivPre (x : MultiVizingNonTrivCtx) : Prop where
  u_lt : x.F.center < x.cCfg.n
  c_bounds : 1 ≤ multiRepeatColor x.F ∧ multiRepeatColor x.F ≤ x.cCfg.κ
  j_lt : multiRepeatIndex x.F < x.F.leaves.length
  par_lt : ∀ (r : ℕ) (hr : r < x.F.leaves.length), 0 < r → x.F.leaves[r].parent < r
  trunc_valid : multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center →
    x.G.IsValidRotationChain x.cCfg.κ x.χ x.F.center
      (x.F.parentChainVertices (multiRepeatIndex x.F))
      (x.F.parentChainEdges (multiRepeatIndex x.F)) ∧
    multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ (x.F.leaves[multiRepeatIndex x.F]'j_lt).vertex
  normal_valid : multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center →
    x.G.IsMultiVizingFan x.cCfg.κ x.μ x.χ x.F ∧ ¬ x.F.IsTrivial x.G x.cCfg.κ x.χ
  vs_len : x.F.leaves.length ≤ x.vsL.length
  es_len : x.F.leaves.length ≤ x.esL.length
  ps_len : x.F.leaves.length ≤ x.psL.length
  buf_eq : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
    x.vsL.getD i 0 = x.F.leaves[i].vertex ∧
    x.esL.getD i 0 = x.F.leaves[i].edge ∧
    x.psL.getD i 0 = x.F.leaves[i].parent

def multiVizingNonTrivSpec (w : ℕ) : OSpec DictState MultiVizingNonTrivCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x.F.center, x.F.prime, x.F.leaves.length,
          multiRepeatColor x.F, multiRepeatIndex x.F, vBuf, eBuf, pBuf, outBuf] ∧
        MultiVizingNonTrivPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list pBuf x.psL *
      Assn.free outBuf 2
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (outBuf : ℕ),
      let yOut := if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center
        then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
      let q := x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F
      ⌜args = [cH, uH, x.F.center, x.F.prime, x.F.leaves.length,
          multiRepeatColor x.F, multiRepeatIndex x.F, vBuf, eBuf, pBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        (multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center →
          dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
          EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
          (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
          (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2))⌝ *
      coloringDS w cH x.cCfg x.G (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list pBuf x.psL *
      (outBuf ↦ yOut) * (outBuf + 1 ↦ 0)

private theorem assn_free_two' (a : ℕ) :
    Assn.free a 2 = (a ↦ 0) * (a + 1 ↦ 0) := by
  simp [Assn.free, Assn.list, mul_one]

/-- Activate a non-trivial multigraph Vizing fan `F` on `(coloringDS, uCompDS)` via
`multiVizingAt`, returning the damaged-component query result `(dam, yOut)`.

Departure from the paper: When the repeat color `multiRepeatColor F` of `F` is already missing at
`F.center` (because Case 1 uncolored the first edge of the alternating path of `F`),
`multiVizingNonTrivProg` truncates `F` to its repeat-index parent chain via `rotateMultiChainUProg`
instead of running multigraph `Vizing(F)` on the full fan. See `corrections/paper.md`,
"`Update-Path`, Case 1". -/
theorem multiVizingNonTrivProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEdgeOfColor fRotateChainU fAltFlipU fRotTarget fFindComp : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingNonTrivProg fEdgeOfColor fRotateChainU fAltFlipU fRotTarget fFindComp))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hRotate : OMeets (rdictOracle w dp isPriv) w p fRotateChainU
      ((rotateMultiChainUSpec w).withCost fun x _ =>
        2565 * (x.2.2.2.2.2.2.1.parentChain x.2.2.2.2.2.2.2.1).length + 45))
    (hAltFlip : OMeets (rdictOracle w dp isPriv) w p fAltFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotTarget : OMeets (rdictOracle w dp isPriv) w p fRotTarget
      ((multiVizingRotTargetSpec w).withCost fun x _ =>
        let j := x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F
        let y := x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F
        let idx := if y = (x.F.leaves.getD j ⟨0, 0, ∅, 0⟩).vertex then x.F.leaves.length - 1 else j
        2565 * (x.F.parentChain idx).length + 100))
    (hFindComp : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingNonTrivSpec w).withCost fun x _ =>
        5200 * (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 + 3100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hχ : x.G.IsPartialColoring x.cCfg.κ x.χ := by assumption
  have hW : ColoringWordOk w x.cCfg := by assumption
  have h2_lt : 2 < 2 ^ w := by have := hW.key_lt; omega
  have hu_lt := hPre.u_lt
  have hc1 := hPre.c_bounds.1; have hc2 := hPre.c_bounds.2
  have hc_ne0 : multiRepeatColor x.F ≠ 0 := by omega
  have hj_lt := hPre.j_lt
  have hpar := hPre.par_lt
  have hes_len := hPre.es_len; have hps_len := hPre.ps_len; have hvs_len := hPre.vs_len
  have hbuf_ep : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
      x.esL.getD i 0 = x.F.leaves[i].edge ∧ x.psL.getD i 0 = x.F.leaves[i].parent :=
    fun i hi => ⟨(hPre.buf_eq i hi).2.1, (hPre.buf_eq i hi).2.2⟩
  sep_apply coloringDS_le_ends w cH x.cCfg x.G x.χ ds
  have hends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n := by assumption
  sep_apply assn_free_two' outBuf
  sep_step from (x.cCfg, x.G, x.χ) with hr0 _
  sep_step
  · -- `r == 0`: `multiRepeatColor x.F ∈ miss(F.center)` (Case-1 truncation)
    have hc_miss : multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center := hr0.mp hcond
    obtain ⟨hvc, hc_vj⟩ := hPre.trunc_valid hc_miss
    have hmv_eq : (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 =
        Function.update (rotateMultiFan x.χ x.F (multiRepeatIndex x.F))
          (x.F.leaves[multiRepeatIndex x.F]'hj_lt).edge (some (multiRepeatColor x.F)) := by
      simp [multiVizingAt, hc_miss, hj_lt]
    have hsteps_ge : (x.F.parentChain (multiRepeatIndex x.F)).length ≤
        (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 := by
      simp only [multiVizingAt, hc_miss, ↓reduceIte, hj_lt, ↓reduceDIte]; omega
    have hc_imp : 0 < multiRepeatColor x.F →
        multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center ∧
        ∀ h : multiRepeatIndex x.F < x.F.leaves.length,
          multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ (x.F.leaves[multiRepeatIndex x.F]'h).vertex :=
      fun _ => ⟨hc_miss, fun _ => hc_vj⟩
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F, multiRepeatIndex x.F,
        multiRepeatColor x.F, x.esL, x.psL) with hpres
    have hupd_eq : (if multiRepeatColor x.F = 0 then
          rotateMultiFan x.χ x.F (multiRepeatIndex x.F)
        else Function.update (rotateMultiFan x.χ x.F (multiRepeatIndex x.F))
          (x.F.leaves.getD (multiRepeatIndex x.F) ⟨0, 0, ∅, 0⟩).edge
          (some (multiRepeatColor x.F))) =
        (multiVizingAt x.G x.cCfg.κ x.χ x.F).1 := by
      simp only [hc_ne0, ↓reduceIte, List.getD_eq_getElem x.F.leaves _ hj_lt]
      exact hmv_eq.symm
    rw [hupd_eq]
    sep_step
    have hy_ite : (if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center
        then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F) = x.F.center := by
      simp [hc_miss]
    rw [hy_ite]
    sep_step
    exact fun h => absurd hc_miss h
  · -- `r ≠ 0`: `multiRepeatColor x.F ∉ miss(F.center)` (normal non-trivial `G.multiVizing`)
    have hc_not_miss : multiRepeatColor x.F ∉ x.G.miss x.cCfg.κ x.χ x.F.center :=
      fun hm => hcond (hr0.mpr hm)
    obtain ⟨hF, hnt⟩ := hPre.normal_valid hc_not_miss
    have hc_eq : multiRepeatColor x.F = x.G.multiVizingColor x.cCfg.κ x.χ x.F :=
      multiRepeatColor_eq hnt
    have hj_eq : multiRepeatIndex x.F = x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F :=
      multiRepeatIndex_eq hnt
    have hα_bounds : 1 ≤ x.F.prime ∧ x.F.prime ≤ x.cCfg.κ := (mem_miss.mp hF.prime_miss).1
    have hα_ne_c : x.F.prime ≠ multiRepeatColor x.F := by
      rw [hc_eq]; exact (multiVizingColor_ne_prime hF hnt).symm
    have hmiss_or : x.F.prime ∈ x.G.miss x.cCfg.κ x.χ x.F.center ∨
        multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center := Or.inl hF.prime_miss
    have hP_eq : x.G.maxAltPath x.cCfg.κ x.χ x.F.prime (multiRepeatColor x.F) x.F.center =
        x.G.multiVizingPath x.cCfg.κ x.χ x.F := by
      rw [hc_eq]; simp [EdgeGraph.multiVizingPath, hnt]
    have hy_eq : x.G.maxAltPathEnd x.cCfg.κ x.χ x.F.prime (multiRepeatColor x.F) x.F.center =
        x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F := by
      rw [hc_eq]; simp [EdgeGraph.multiVizingPathEnd, hnt]
    have hmv_at_eq : multiVizingAt x.G x.cCfg.κ x.χ x.F = x.G.multiVizing x.cCfg.κ x.χ x.F := by
      simp [multiVizingAt, hc_not_miss]
    have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    have hk1 : x.F.leaves.length - 1 < x.F.leaves.length := by omega
    have hj_mv : x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F < x.F.leaves.length := by omega
    have hsteps_ge :
        (x.G.multiVizingPath x.cCfg.κ x.χ x.F).length +
          (x.F.parentChain (if x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F =
            (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).vertex
            then x.F.leaves.length - 1 else x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F)).length ≤
          (multiVizingAt x.G x.cCfg.κ x.χ x.F).2 := by
      rw [hmv_at_eq]
      simp only [EdgeGraph.multiVizing, hnt, ↓reduceIte, hj_mv, ↓reduceDIte,
        List.getD_eq_getElem _ _ hj_mv]
      by_cases hye : x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F =
          (x.F.leaves[x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F]'hj_mv).vertex
      · simp only [hye, ne_eq, not_true_eq_false, ↓reduceIte, hk1, ↓reduceDIte]; omega
      · simp only [hye, ne_eq, not_false_eq_true, ↓reduceIte]; omega
    rw [hmv_at_eq, ← hj_eq] at hsteps_ge
    have hy_lt_n : x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F < x.cCfg.n :=
      multiVizingPathEnd_lt_n hχ hends_lt hF hnt
    have hvj_get : x.vsL[multiRepeatIndex x.F]'(by omega) =
        (x.F.leaves.getD (x.G.multiVizingRepeatIndex x.cCfg.κ x.χ x.F) ⟨0, 0, ∅, 0⟩).vertex := by
      rw [← hj_eq, List.getD_eq_getElem _ _ hj_lt]
      have := (hPre.buf_eq (multiRepeatIndex x.F) hj_lt).1
      rwa [List.getD_eq_getElem x.vsL 0 (by omega)] at this
    have hq_parity := multiVizingDamagedQuery_eq_parity hχ hF hnt
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F.center, x.F.prime,
        multiRepeatColor x.F, 0, 0) with hpres1 hy_ret
    rw [hy_eq] at hy_ret; subst hy_ret
    rw [hP_eq, hy_eq, hc_eq]
    sep_step; subst hlen
    sep_step
    sep_step; rw [hvj_get] at hvj; subst hvj
    let rotCtx : MultiVizingRotTargetCtx :=
      ⟨x.cCfg, x.uCfg, x.G, x.μ, x.χ, x.U, x.idMap, x.F, x.esL, x.psL⟩
    rw [hj_eq]
    sep_step from rotCtx with hpres2
    dsimp only [rotCtx] at hpres2 ⊢
    have hpres_all : DictPreservesNonPhi ds ds_2 := dictPreservesNonPhi_trans hpres1 hpres2
    rw [← hc_eq, ← hj_eq]
    sep_step; subst hparity
    sep_step
    · -- `len % 2 == 1`: query `(y, alpha)`
      have hq_odd : x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F =
          (x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F, x.F.prime) := by
        rw [hq_parity]; simp [hcond_1]
      sep_step from (x.cCfg, x.uCfg, x.G, (x.G.multiVizing x.cCfg.κ x.χ x.F).1, x.U, x.idMap) with
        hres hpos h0 hdam_eq
      rw [← hdam_eq] at hres hpos h0
      rw [hmv_at_eq, hq_odd]
      have hy_ite : (if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center
          then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F) =
          x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F := by simp [hc_not_miss]
      rw [hy_ite]
      sep_step
      exact fun _ => ⟨hdam_eq, hres, hpos, h0⟩
    · -- `len % 2 != 1`: query `(y, vCol)`
      have hq_even : x.G.multiVizingDamagedQuery x.cCfg.κ x.χ x.F =
          (x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F, multiRepeatColor x.F) := by
        rw [hq_parity, hc_eq]; simp [hcond_1]
      sep_step from (x.cCfg, x.uCfg, x.G, (x.G.multiVizing x.cCfg.κ x.χ x.F).1, x.U, x.idMap) with
        hres hpos h0 hdam_eq
      rw [← hdam_eq] at hres hpos h0
      rw [hmv_at_eq, hq_even]
      have hy_ite : (if multiRepeatColor x.F ∈ x.G.miss x.cCfg.κ x.χ x.F.center
          then x.F.center else x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F) =
          x.G.multiVizingPathEnd x.cCfg.κ x.χ x.F := by simp [hc_not_miss]
      rw [hy_ite]
      sep_step
      exact fun _ => ⟨hdam_eq, hres, hpos, h0⟩

end Vizing.MultiConstructProg
