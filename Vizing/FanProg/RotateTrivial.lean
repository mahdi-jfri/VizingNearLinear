module

public import Vizing.FanProg.Basic
public import Vizing.DS9.ColoringSet
public import WordRAM.Syntax

/-!
# Reverse-order rotation of a trivial Vizing fan (`rotateTrivialFanProg`)

Implements and verifies reverse-order fan rotation on `ColoringDS` for use in Algorithm 3
(`vizingProg`):

* `rotateTrivialFanProg`: given a trivial Vizing fan `F` whose edges and colors are stored in
  `eBuf[0..len-1]` and `cBuf[0..len-1]` (with an optional single-index color override
  `(overrideIdx, overrideCol)` so Case 2 of `vizing` needs no mutation of `cBuf`), calls
  `colSet(cH, e_i, c_i)` for `i = len - 1, …, 0`.
* At every step, the coloring equals `extendTrivialSuffix χ F i`, so `IsPartialColoring` and
  `coloringDS` hold before and after every `colSet` call.
* `rotateTrivialFanProg_omeets`: updates `coloringDS` from `χ` to `EdgeGraph.extendTrivialFan χ F`
  while preserving `DictPreservesNonPhi`, leaving `eBuf` and `cBuf` untouched, in
  `1710 * F.leaves.length + 40` (`O(|F| + 1)`) oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-- Rotate a trivial Vizing fan stored in `eBuf[0..len-1]` and `cBuf[0..len-1]` (with optional
color override `overrideCol` at `overrideIdx`) in reverse order `i = len - 1, …, 0` via `colSet`,
maintaining `IsPartialColoring` at every step. -/
wram_def rotateTrivialFanProg (fColSet : ℕ) (cH, len, eBuf, cBuf, overrideIdx, overrideCol) {
  rem := len
  while 0 < rem {
    i := rem - 1
    ei := mem[eBuf + i]
    if i == overrideIdx {
      ci := overrideCol
    } else {
      ci := mem[cBuf + i]
    }
    dummy := fColSet(cH, ei, ci)
    rem := i
  }
  return 0
}

/-- Specification of `rotateTrivialFanProg`: updates `coloringDS` from `χ` to
`EdgeGraph.extendTrivialFan χ F` for a trivial Vizing fan `F`, preserving non-`φ'` dictionary keys
and leaving `eBuf, cBuf` unchanged. -/
def rotateTrivialFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      VizingFan ℕ ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, F, esL, csL, overrideIdx, overrideCol) args ds =>
    ⨆ (cH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol] ∧
        G.IsVizingFan cfg.κ χ F ∧ F.IsTrivial G cfg.κ χ ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length), esL.getD i 0 = F.leaves[i].edge) ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          (if i = overrideIdx then overrideCol else csL.getD i 0) = F.leaves[i].color)⌝ *
      coloringDS w cH cfg G χ ds * Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cfg, G, χ, F, esL, csL, overrideIdx, overrideCol) args ds r ds' =>
    ⨆ (cH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G (EdgeGraph.extendTrivialFan χ F) ds' *
      Assn.list eBuf esL * Assn.list cBuf csL

/-- Correctness and `O(|F| + 1)` oracle-time bound for `rotateTrivialFanProg`. -/
theorem rotateTrivialFanProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateTrivialFanProg fColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((rotateTrivialFanSpec w).withCost fun x _ => 1715 * x.2.2.2.1.leaves.length + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, F, esL, csL, overrideIdx, overrideCol⟩ with
    hF htriv hes_len hcs_len hes_eq hcs_eq
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_step
  sep_apply (show coloringDS w cH cfg G χ ds =
      coloringDS w cH cfg G (extendTrivialSuffix χ F F.leaves.length) ds by
    rw [extendTrivialSuffix_length])
  sep_while
    (fun (st : ℕ × DictState × ℕ × ℕ × ℕ × ℕ) =>
      let rem := st.1; let dsCur := st.2.1
      let iT := st.2.2.1; let eiT := st.2.2.2.1; let ciT := st.2.2.2.2.1; let dT := st.2.2.2.2.2
      ⟨[cH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol, rem, iT, eiT, ciT, dT],
        dsCur,
        rem ≤ F.leaves.length ∧ DictPreservesNonPhi ds dsCur,
        1715 * rem + 15,
        [coloringDS w cH cfg G (extendTrivialSuffix χ F rem) dsCur,
          Assn.list eBuf esL, Assn.list cBuf csL]⟩)
    (fun st => st.1)
    from (F.leaves.length, ds, 0, 0, 0, 0)
    with ⟨rem, dsCur, iT, eiT, ciT, dT⟩
  · -- Loop body: `0 < rem`, set `i = rem - 1`, call `fColSet(cH, F.leaves[i].edge, F.leaves[i].color)`.
    have hrem_le : rem ≤ F.leaves.length := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hi_lt : rem - 1 < F.leaves.length := by omega
    have hrem_eq : (rem - 1) + 1 = rem := by omega
    have hei_eq : esL[rem - 1]'(by omega) = F.leaves[rem - 1].edge := by
      have := hes_eq (rem - 1) hi_lt; rwa [List.getD_eq_getElem esL 0 (by omega)] at this
    have hm_i := hF.leaf_edges_mem F.leaves[rem - 1] (List.getElem_mem hi_lt)
    have hei_lt_m : F.leaves[rem - 1].edge < cfg.m := Finset.mem_range.mp (hE ▸ hm_i.1)
    have hci_bounds := (EdgeGraph.mem_miss.mp (hF.leaf_color_miss F.leaves[rem - 1]
      (List.getElem_mem hi_lt))).1
    have hmiss_step : ∀ x ∈ G.ends F.leaves[rem - 1].edge,
        F.leaves[rem - 1].color ∈ G.miss cfg.κ (extendTrivialSuffix χ F rem) x := by
      have h := extendTrivialSuffix_step_miss hproper hF htriv hi_lt
      rwa [hrem_eq] at h
    have hupd_step : Function.update (extendTrivialSuffix χ F rem) F.leaves[rem - 1].edge
        (if F.leaves[rem - 1].color = 0 then none else some F.leaves[rem - 1].color) =
        extendTrivialSuffix χ F (rem - 1) := by
      rw [ite_eq_right_iff.mpr (by omega)]
      have h := extendTrivialSuffix_step_update hF hi_lt
      rwa [hrem_eq] at h
    sep_step; sep_step
    rw [hei_eq] at hei; subst hei
    sep_step
    · -- `rem - 1 == overrideIdx`: `ci := overrideCol`
      have hcol_eq : overrideCol = F.leaves[rem - 1].color := by
        have := hcs_eq (rem - 1) hi_lt
        simpa only [hcond_1, ↓reduceIte] using this
      sep_step
      have hcol_lt_κ : overrideCol ≤ cfg.κ := hcol_eq ▸ hci_bounds.2
      have hmiss_ov : 1 ≤ overrideCol →
          extendTrivialSuffix χ F rem F.leaves[rem - 1].edge ≠ some overrideCol →
          ∀ x ∈ G.ends F.leaves[rem - 1].edge,
            overrideCol ∈ G.miss cfg.κ (extendTrivialSuffix χ F rem) x := fun _ _ =>
        hcol_eq ▸ hmiss_step
      sep_step from (cfg, G, extendTrivialSuffix χ F rem)
      have hpres_step : DictPreservesNonPhi dsCur ds_1 := by assumption
      rw [hcol_eq, hupd_step]
      have hpres_next : DictPreservesNonPhi ds ds_1 := hpres.trans hpres_step
      sep_step
    · -- `rem - 1 ≠ overrideIdx`: `ci := mem[cBuf + (rem - 1)]`
      have hcol_eq : csL[rem - 1]'(by omega) = F.leaves[rem - 1].color := by
        have := hcs_eq (rem - 1) hi_lt
        rw [ite_eq_right_iff.mpr fun h => absurd h hcond_1,
          List.getD_eq_getElem csL 0 (by omega)] at this
        exact this
      sep_step; rw [hcol_eq] at hci; subst hci
      sep_step from (cfg, G, extendTrivialSuffix χ F rem)
      have hpres_step : DictPreservesNonPhi dsCur ds_1 := by assumption
      rw [hupd_step]
      have hpres_next : DictPreservesNonPhi ds ds_1 := hpres.trans hpres_step
      sep_step
  · -- After loop: `rem = 0`, so `extendTrivialSuffix χ F 0 = extendTrivialFan χ F`.
    have hrem0 : rem = 0 := by omega
    subst hrem0
    sep_apply (show coloringDS w cH cfg G (extendTrivialSuffix χ F 0) dsCur =
        coloringDS w cH cfg G (EdgeGraph.extendTrivialFan χ F) dsCur by
      rw [extendTrivialSuffix_zero])
    sep_run

end Vizing.FanProg
