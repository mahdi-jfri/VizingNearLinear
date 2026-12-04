module

public import Vizing.FanProg.UBasic
public import Vizing.DS9.UCompOps
public import WordRAM.Syntax

/-!
# Synchronized fan rotation on `(ColoringDS, UCompDS)` (Lemma 5.9, part 1)

Implements and verifies synchronized fan rotation on both `ColoringDS` and `UCompDS` using
`uColSet` (Lemma 5.9 part 1 in `Vizing/Coloring/UAvoid.lean`):

* `rotateTrivialFanUProg`: reverse-order rotation of a trivial Vizing fan `F` on
  `(ColoringDS, UCompDS)` via `uColSet`, maintaining `IsPartialColoring` at every step and
  preserving `DictPreservesNonPhi` without requiring `G.IsSeparable` (`2565 * |F| + 40` steps).
* `rotateFanUProg`: rotates any Vizing fan `F` to index `idx < |F|` on `(ColoringDS, UCompDS)`
  by uncoloring `F.leaves[idx].edge` and rotating the length-`idx` trivial prefix (`2565 * idx +
  2580` steps).
* `lemma_5_9_part1_prog`: packages Lemma 5.9 part 1, showing that `rotateFanUProg` on a
  `U`-avoiding Vizing fan `F` of `uEdge ∈ U` updates `(ColoringDS, UCompDS)` to
  `EdgeGraph.rotateFan χ F idx` and damages no u-component in `U \ {uEdge}`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `rotateTrivialFanUProg`: reverse-order rotation of a trivial fan on `(ColoringDS, UCompDS)` -/

/-- Rotate a trivial Vizing fan stored in `eBuf[0..len-1]` and `cBuf[0..len-1]` (with optional
color override `overrideCol` at `overrideIdx`) in reverse order `i = len - 1, …, 0` via `uColSet`,
updating both `ColoringDS` and `UCompDS`. -/
wram_def rotateTrivialFanUProg (fUColSet : ℕ)
    (cH, uH, len, eBuf, cBuf, overrideIdx, overrideCol) {
  rem := len
  while 0 < rem {
    i := rem - 1
    ei := mem[eBuf + i]
    if i == overrideIdx {
      ci := overrideCol
    } else {
      ci := mem[cBuf + i]
    }
    dummy := fUColSet(cH, uH, ei, ci)
    rem := i
  }
  return 0
}

/-- Specification of `rotateTrivialFanUProg`: updates both `coloringDS` and `uCompDS` from `χ` to
`EdgeGraph.extendTrivialFan χ F` for a trivial Vizing fan `F`, preserving `DictPreservesNonPhi`
and leaving `eBuf, cBuf` unchanged. Does not require `G.IsSeparable`. -/
def rotateTrivialFanUSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      VizingFan ℕ ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, F, esL, csL, overrideIdx, overrideCol) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol] ∧
        G.IsVizingFan cCfg.κ χ F ∧ F.IsTrivial G cCfg.κ χ ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length), esL.getD i 0 = F.leaves[i].edge) ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          (if i = overrideIdx then overrideCol else csL.getD i 0) = F.leaves[i].color)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cCfg, uCfg, G, χ, U, idMap, F, esL, csL, overrideIdx, overrideCol) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (EdgeGraph.extendTrivialFan χ F) ds' *
      uCompDS w uH cCfg uCfg G (EdgeGraph.extendTrivialFan χ F) U idMap ds' *
      Assn.list eBuf esL * Assn.list cBuf csL

/-- Correctness and `O(|F| + 1)` oracle-time bound for `rotateTrivialFanUProg`. -/
theorem rotateTrivialFanUProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateTrivialFanUProg fUColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, F, esL, csL, overrideIdx, overrideCol⟩ with
    hF htriv hes_len hcs_len hes_eq hcs_eq
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_step
  sep_apply (show coloringDS w cH cCfg G χ ds =
      coloringDS w cH cCfg G (extendTrivialSuffix χ F F.leaves.length) ds by
    rw [extendTrivialSuffix_length])
  sep_apply (show uCompDS w uH cCfg uCfg G χ U idMap ds =
      uCompDS w uH cCfg uCfg G (extendTrivialSuffix χ F F.leaves.length) U idMap ds by
    rw [extendTrivialSuffix_length])
  sep_while
    (fun (st : ℕ × DictState × ℕ × ℕ × ℕ × ℕ) =>
      let rem := st.1; let dsCur := st.2.1
      let iT := st.2.2.1; let eiT := st.2.2.2.1; let ciT := st.2.2.2.2.1; let dT := st.2.2.2.2.2
      ⟨[cH, uH, F.leaves.length, eBuf, cBuf, overrideIdx, overrideCol, rem, iT, eiT, ciT, dT],
        dsCur,
        rem ≤ F.leaves.length ∧ DictPreservesNonPhi ds dsCur,
        2565 * rem + 15,
        [coloringDS w cH cCfg G (extendTrivialSuffix χ F rem) dsCur,
          uCompDS w uH cCfg uCfg G (extendTrivialSuffix χ F rem) U idMap dsCur,
          Assn.list eBuf esL, Assn.list cBuf csL]⟩)
    (fun st => st.1)
    from (F.leaves.length, ds, 0, 0, 0, 0)
    with ⟨rem, dsCur, iT, eiT, ciT, dT⟩
  · -- Loop body: `0 < rem`, set `i = rem - 1`, call `fUColSet(cH, uH, F.leaves[i].edge, F.leaves[i].color)`.
    have hrem_le : rem ≤ F.leaves.length := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hi_lt : rem - 1 < F.leaves.length := by omega
    have hrem_eq : (rem - 1) + 1 = rem := by omega
    have hei_eq : esL[rem - 1]'(by omega) = F.leaves[rem - 1].edge := by
      have := hes_eq (rem - 1) hi_lt; rwa [List.getD_eq_getElem esL 0 (by omega)] at this
    have hm_i := hF.leaf_edges_mem F.leaves[rem - 1] (List.getElem_mem hi_lt)
    have hei_mem : F.leaves[rem - 1].edge ∈ G.edges := hm_i.1
    have hei_lt_m : F.leaves[rem - 1].edge < cCfg.m := Finset.mem_range.mp (hE ▸ hm_i.1)
    have hci_bounds := (EdgeGraph.mem_miss.mp (hF.leaf_color_miss F.leaves[rem - 1]
      (List.getElem_mem hi_lt))).1
    have hmiss_step : ∀ x ∈ G.ends F.leaves[rem - 1].edge,
        F.leaves[rem - 1].color ∈ G.miss cCfg.κ (extendTrivialSuffix χ F rem) x := by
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
      have hcol_lt_κ : overrideCol ≤ cCfg.κ := hcol_eq ▸ hci_bounds.2
      have hmiss_ov : 1 ≤ overrideCol →
          extendTrivialSuffix χ F rem F.leaves[rem - 1].edge ≠ some overrideCol →
          ∀ x ∈ G.ends F.leaves[rem - 1].edge,
            overrideCol ∈ G.miss cCfg.κ (extendTrivialSuffix χ F rem) x := fun _ _ =>
        hcol_eq ▸ hmiss_step
      sep_step from (cCfg, uCfg, G, extendTrivialSuffix χ F rem, U, idMap)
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
      have hmiss_ne : 1 ≤ F.leaves[rem - 1].color →
          extendTrivialSuffix χ F rem F.leaves[rem - 1].edge ≠ some F.leaves[rem - 1].color →
          ∀ y ∈ G.ends F.leaves[rem - 1].edge,
            F.leaves[rem - 1].color ∈ G.miss cCfg.κ (extendTrivialSuffix χ F rem) y :=
        fun _ _ => hmiss_step
      sep_step from (cCfg, uCfg, G, extendTrivialSuffix χ F rem, U, idMap)
      have hpres_step : DictPreservesNonPhi dsCur ds_1 := by assumption
      rw [hupd_step]
      have hpres_next : DictPreservesNonPhi ds ds_1 := hpres.trans hpres_step
      sep_step
  · -- After loop: `rem = 0`, so `extendTrivialSuffix χ F 0 = extendTrivialFan χ F`.
    have hrem0 : rem = 0 := by omega
    subst hrem0
    sep_apply (show coloringDS w cH cCfg G (extendTrivialSuffix χ F 0) dsCur =
        coloringDS w cH cCfg G (EdgeGraph.extendTrivialFan χ F) dsCur by
      rw [extendTrivialSuffix_zero])
    sep_apply (show uCompDS w uH cCfg uCfg G (extendTrivialSuffix χ F 0) U idMap dsCur =
        uCompDS w uH cCfg uCfg G (EdgeGraph.extendTrivialFan χ F) U idMap dsCur by
      rw [extendTrivialSuffix_zero])
    sep_run

/-! ### `rotateFanUProg`: rotate any Vizing fan to index `idx` (Lemma 5.9, part 1) -/

/-- Rotate a Vizing fan stored in `eBuf, cBuf` to index `idx < |F|` on `(ColoringDS, UCompDS)`:
if `idx = 0`, no edges change; otherwise uncolor `eBuf[idx]` via `uColSet` and rotate the
length-`idx` trivial prefix via `fRotateTrivialU`. -/
wram_def rotateFanUProg (fUColSet fRotateTrivialU : ℕ) (cH, uH, idx, eBuf, cBuf) {
  if idx == 0 {
    return 0
  }
  eIdx := mem[eBuf + idx]
  dummy := fUColSet(cH, uH, eIdx, 0)
  dummy := fRotateTrivialU(cH, uH, idx, eBuf, cBuf, idx, 0)
  return 0
}

/-- Specification of `rotateFanUProg`: updates both `coloringDS` and `uCompDS` from `χ` to
`EdgeGraph.rotateFan χ F idx` for any `idx < F.leaves.length`, preserving `DictPreservesNonPhi`
and leaving `eBuf, cBuf` unchanged. -/
def rotateFanUSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      VizingFan ℕ ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, F, idx, esL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, idx, eBuf, cBuf] ∧
        G.IsVizingFan cCfg.κ χ F ∧ idx < F.leaves.length ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          esL.getD i 0 = F.leaves[i].edge ∧ csL.getD i 0 = F.leaves[i].color)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cCfg, uCfg, G, χ, U, idMap, F, idx, esL, csL) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, idx, eBuf, cBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (EdgeGraph.rotateFan χ F idx) ds' *
      uCompDS w uH cCfg uCfg G (EdgeGraph.rotateFan χ F idx) U idMap ds' *
      Assn.list eBuf esL * Assn.list cBuf csL

/-- Correctness and `O(idx + 1)` oracle-time bound for `rotateFanUProg`. -/
theorem rotateFanUProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet fRotateTrivialU : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateFanUProg fUColSet fRotateTrivialU))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hRot : OMeets (rdictOracle w dp isPriv) w p fRotateTrivialU
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, F, idx, esL, csL⟩ with
    hF hidx_lt hes_len hcs_len hbuf_eq
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  sep_step
  · -- `idx == 0`: `rotateFan χ F 0 = χ`.
    subst hcond
    rw [rotateFan_zero hF]
    sep_run
  · -- `0 < idx`: uncolor `F.leaves[idx].edge`, then rotate the length-`idx` trivial prefix.
    have hidx_pos : 0 < idx := by omega
    have heIdx_eq : esL[idx]'(by omega) = F.leaves[idx].edge := by
      have := (hbuf_eq idx hidx_lt).1
      rwa [List.getD_eq_getElem esL 0 (by omega)] at this
    have heIdx_mem : F.leaves[idx].edge ∈ G.edges :=
      (hF.leaf_edges_mem F.leaves[idx] (List.getElem_mem hidx_lt)).1
    sep_step; sep_step
    simp only [heIdx_eq]
    sep_step from (cCfg, uCfg, G, χ, U, idMap)
    have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
    simp only [↓reduceIte]
    set χ₀ := Function.update χ F.leaves[idx].edge none
    set Fpref : VizingFan ℕ ℕ := ⟨F.center, F.prime, F.leaves.take idx⟩
    obtain ⟨hFpref, htriv_pref, hrot_eq⟩ :=
      rotateFan_eq_extendTrivial_prefix hproper hF hidx_pos hidx_lt
    have hpref_len : Fpref.leaves.length = idx := by
      simp [Fpref, Nat.min_eq_left (Nat.le_of_lt hidx_lt)]
    have hes_pref : ∀ (i : ℕ) (hi : i < Fpref.leaves.length),
        esL.getD i 0 = Fpref.leaves[i].edge := by
      intro i hi
      have hi' : i < idx := by rwa [hpref_len] at hi
      simp only [Fpref, List.getElem_take]
      exact (hbuf_eq i (Nat.lt_trans hi' hidx_lt)).1
    have hcs_pref : ∀ (i : ℕ) (hi : i < Fpref.leaves.length),
        (if i = idx then 0 else csL.getD i 0) = Fpref.leaves[i].color := by
      intro i hi
      have hi' : i < idx := by rwa [hpref_len] at hi
      simp only [show i ≠ idx by omega, ↓reduceIte, Fpref, List.getElem_take]
      exact (hbuf_eq i (Nat.lt_trans hi' hidx_lt)).2
    sep_step from (cCfg, uCfg, G, χ₀, U, idMap, Fpref, esL, csL, idx, 0)
    have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
    rw [hrot_eq]
    have hpres_all : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
    sep_run

/-- Specification of **Lemma 5.9, part 1 (`rotateFanUProg`)**: rotating a `U`-avoiding Vizing fan
`F` of `uEdge ∈ U` to index `idx < |F|` updates `(coloringDS, uCompDS)` to `rotateFan χ F idx`
and damages no u-component in `U \ {uEdge}`. -/
def lemma59Part1Spec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × VizingFan ℕ ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, idx, esL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, idx, eBuf, cBuf] ∧
        G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
        G.IsUAvoiding cCfg.κ χ U F ∧ EdgeGraph.IsVizingFanOfUEdge F uEdge ∧
        idx < F.leaves.length ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          esL.getD i 0 = F.leaves[i].edge ∧ csL.getD i 0 = F.leaves[i].color)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list eBuf esL * Assn.list cBuf csL
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, idx, esL, csL) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (cBuf : ℕ),
      ⌜args = [cH, uH, idx, eBuf, cBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds' ∧
        G.damagedSet cCfg.κ (EdgeGraph.rotateFan χ F idx) (U.erase (.edge uEdge)) = ∅⌝ *
      coloringDS w cH cCfg G (EdgeGraph.rotateFan χ F idx) ds' *
      uCompDS w uH cCfg uCfg G (EdgeGraph.rotateFan χ F idx) U idMap ds' *
      Assn.list eBuf esL * Assn.list cBuf csL

/-- **Lemma 5.9, part 1 (Word-RAM form)**: rotating colors around a `U`-avoiding Vizing fan `F`
of `uEdge ∈ U` via `rotateFanUProg` runs in `2565 * idx + 2580` (`O(|F| + 1)`) oracle steps and
damages no u-component in `U \ {uEdge}`. -/
theorem lemma_5_9_part1_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet fRotateTrivialU : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateFanUProg fUColSet fRotateTrivialU))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500))
    (hRot : OMeets (rdictOracle w dp isPriv) w p fRotateTrivialU
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((lemma59Part1Spec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.2.1 + 2580) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hbase := rotateFanUProg_omeets hf hp isPriv hSet hRot
  rw [OMeets, hO] at hbase ⊢
  obtain ⟨body, hbody, htri⟩ := hbase
  refine ⟨body, hbody, ?_⟩
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, F, idx, esL, csL⟩ args ds₀
  intro st ds ω h hfH c hP hd hin hok hw
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  rcases hP with ⟨h₁, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, hspec⟩
  simp only [OSpec.withCost, lemma59Part1Spec] at hspec
  rcases hspec with ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, hI, hCr⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨uH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨eBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cBuf, hI⟩
  rcases hI with ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', hI1', hcbuf⟩
  rcases hI1' with ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', hI3', hebuf⟩
  rcases hI3' with ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', hI5', huds⟩
  rcases hI5' with ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', hP0, hcds⟩
  rcases hP0 with ⟨⟨hargs, hU, heU, hFA, hFe, hidx, hes, hcs, hbuf⟩, rfl, hcP⟩
  have hproper : G.IsPartialColoring cCfg.κ χ := by
    unfold coloringDS at hcds
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨uL, hcds⟩
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨vL, hcds⟩
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨degL, hcds⟩
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨activeL, hcds⟩
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨phiL, hcds⟩
    rcases (Assn.iSup_apply _ _ _).mp hcds with ⟨actLen, hcds⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    rcases hcds with ⟨_, _, _, _, _, _, _, hcds, _⟩
    exact (h1 hcds).2.1.proper
  have hdam := (G.lemma_5_9 hproper hU heU hFA hFe).1 idx hidx
  have hpre_rot : (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((rotateFanUSpec w).withCost fun x _ => 2565 * x.2.2.2.2.2.2.2.1 + 2580).pre
        (cCfg, uCfg, G, χ, U, idMap, F, idx, esL, csL) args ds₀) st.regs ds h c := by
    refine ⟨Heap.empty, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, ?_⟩
    simp only [OSpec.withCost, rotateFanUSpec]
    refine ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, ?_, hCr⟩
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of eBuf
      (Assn.le_iSup_of cBuf le_rfl))) hA cA ?_
    refine ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', ?_, hcbuf⟩
    refine ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', ?_, hebuf⟩
    refine ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', ?_, huds⟩
    refine ⟨Heap.empty, hI8, cI7, cI8, hdisj4, hun4, hc4', ?_, hcds⟩
    exact ⟨⟨hargs, hFA.1, hidx, hes, hcs, hbuf⟩, rfl, hcP⟩
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htri (cCfg, uCfg, G, χ, U, idMap, F, idx, esL, csL) args ds₀ st ds ω h hfH c hpre_rot
      hd hin hok hw
  refine ⟨o, st', ds', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  simp only [OSpec.withCost, rotateFanUSpec, lemma59Part1Spec] at hq ⊢
  rcases hq with ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, hPost, hGC⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨uH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨eBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cBuf', hPost⟩
  rcases hPost with ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', hP1', hcbuf'⟩
  rcases hP1' with ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', hP3', hebuf'⟩
  rcases hP3' with ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', hP5', huds'⟩
  rcases hP5' with ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', hQ, hcds'⟩
  rcases hQ with ⟨⟨hargs', hr0, hpres⟩, rfl, hcQ⟩
  refine ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, ?_, hGC⟩
  refine Assn.le_iSup_of cH' (Assn.le_iSup_of uH' (Assn.le_iSup_of eBuf'
    (Assn.le_iSup_of cBuf' le_rfl))) hM cM ?_
  refine ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', ?_, hcbuf'⟩
  refine ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', ?_, hebuf'⟩
  refine ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', ?_, huds'⟩
  refine ⟨Heap.empty, hP8, cP7, cP8, hdisj4, hun4, hc4'', ?_, hcds'⟩
  exact ⟨⟨hargs', hr0, hpres, hdam⟩, rfl, hcQ⟩

end Vizing.FanProg
