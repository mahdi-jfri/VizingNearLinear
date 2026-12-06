module

public import Vizing.FanProg.UAvoidFanProg
public import Vizing.FanProg.RotateTrivialU
public import Vizing.DS9.AltPathFlipU
public import WordRAM.Module
public import WordRAM.Syntax

/-!
# Algorithm 3 (`Vizing`) on `(ColoringDS, UCompDS)` with damaged-component query (Lemma 5.9, part 2)

Implements and verifies Lemma 5.9 part 2 (`prelim.tex` lines 236–253; `EdgeGraph.vizingDamagedQuery`
and `EdgeGraph.lemma_5_9` in `Vizing/Coloring/UAvoid.lean`) on `(ColoringDS, UCompDS)`:

* `vizingQueryColorProg`: given `(uH, y, plen, alpha, cLast)`, computes `plen % 2` and queries
  `uFindComponent(uH, y, if plen % 2 == 1 then alpha else cLast)` (`OMeets`, `90` steps).
* `vizingDamagedQueryProg`: Algorithm 3 (`Vizing(F)`) synchronized across `(ColoringDS, UCompDS)`
  via `altPathFlipU` and `rotateTrivialFanUProg`, followed by a single `Find-Component_U` query
  for `G.vizingDamagedQuery cCfg.κ χ F`, returning `dam = id + 1` (or `0` if none).
* `vizingDamagedQueryProg_omeets`: exact model-proportional cost `5200 * (G.vizing cCfg.κ χ F).2`
  without requiring `G.IsSeparable`.
* `vizingDamagedQueryProg_omeets_deg_path`: `5200 * (G.deg F.center + |P| + 1)` (`O(Δ + |P| + 1)`).
* `lemma_5_9_part2_prog`: combines `vizingDamagedQueryProg_omeets_deg_path` with
  `EdgeGraph.lemma_5_9`, proving that at most one u-component in `U \ {uEdge}` is damaged and any
  damaged `g` satisfies `0 < dam ∧ idMap (dam - 1) = some g`.
* `fanCommonMod` and `fanCommonMod_noRand`: shared `WordRAM.Module String` providing
  `vizingQueryColor` and `clearSeenColors` for `fanProgUMod`, `multiFanCommonMod`, and
  `multiFanProgUMod`.
* `fanProgUMod` and `fanProgUMod_noRand`: non-recursive `WordRAM.Module String` bundling the
  Section 5.3 procedures (must be linked with `fanCommonMod` and `DS9`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `vizingQueryColorProg`: parity-selected `Find-Component_U` query -/

/-- Query `uFindComponent(uH, y, if plen % 2 = 1 then alpha else cLast)` in `O(1)` time. -/
wram_def vizingQueryColorProg (fFindComp : ℕ) (uH, y, plen, alpha, cLast) {
  odd := plen % 2
  if odd == 1 {
    dam := fFindComp(uH, y, alpha)
    return dam
  } else {
    dam := fFindComp(uH, y, cLast)
    return dam
  }
}

/-- Specification of `vizingQueryColorProg`: returns the `uFindComponent` result for
`(y, if plen % 2 = 1 then alpha else cLast)`. -/
def vizingQueryColorSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (uH : ℕ) (y : ℕ) (plen : ℕ) (alpha : ℕ) (cLast : ℕ),
      ⌜args = [uH, y, plen, alpha, cLast] ∧
        y < cCfg.n ∧ alpha < 2 ^ w ∧ cLast < 2 ^ w⌝ *
      uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds dam ds' =>
    ⨆ (uH : ℕ) (y : ℕ) (plen : ℕ) (alpha : ℕ) (cLast : ℕ),
      let qCol := if plen % 2 = 1 then alpha else cLast
      ⌜args = [uH, y, plen, alpha, cLast] ∧ ds' = ds ∧
        dam = (ds (keyPsi y qCol)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult U y qCol (if dam = 0 then none else idMap (dam - 1)) ∧
        (0 < dam → ∃ g, idMap (dam - 1) = some g ∧ g ∈ U ∧ g.colorAt y = some qCol ∧ dam - 1 < cCfg.m) ∧
        (dam = 0 → ∀ g ∈ U, g.colorAt y ≠ some qCol)⌝ *
      uCompDS w uH cCfg uCfg G χ U idMap ds'

theorem vizingQueryColorProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFindComp : ℕ}
    (hw : 2 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingQueryColorProg fFindComp))
    (isPriv : ℕ → Bool)
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingQueryColorSpec w).withCost fun _ _ => 90) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hy hα hcLast
  sep_words
  sep_step
  sep_step
  · sep_step from (cCfg, uCfg, G, χ, U, idMap)
    have hq : alpha = if plen % 2 = 1 then alpha else cLast := by simp [hcond]
    rw [hq] at hdam h_2 h_3 h_4
    subst hdam
    sep_run
  · sep_step from (cCfg, uCfg, G, χ, U, idMap)
    have hq : cLast = if plen % 2 = 1 then alpha else cLast := by simp [hcond]
    rw [hq] at hdam h_2 h_3 h_4
    subst hdam
    sep_run

/-! ### `vizingDamagedQueryProg`: Algorithm 3 on `(ColoringDS, UCompDS)` + `Find-Component_U` -/

/-- **Algorithm 3 (`Vizing(F)`) + Lemma 5.9 damaged-component query** on `(ColoringDS, UCompDS)`:
flips `Vizing-Path(F)` via `altPathFlipU`, rotates the resulting trivial fan via
`rotateTrivialFanUProg`, and returns `dam = uFindComponent(uH, q.1, q.2)` for
`q = G.vizingDamagedQuery cCfg.κ χ F`. -/
wram_def vizingDamagedQueryProg
    (fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol : ℕ)
    (cH, uH, u, alpha, k, vBuf, eBuf, cBuf, outBuf) {
  km1 := k - 1
  cLast := mem[cBuf + km1]
  r := fEdgeOfColor(cH, u, cLast)
  if r == 0 {
    dummy := fRotateTrivialU(cH, uH, k, eBuf, cBuf, k, 0)
    dam := fFindComp(uH, u, cLast)
    return dam
  }
  j := 0
  cj := mem[cBuf]
  eq := cj == cLast
  while eq == 0 {
    j := j + 1
    cj := mem[cBuf + j]
    eq := cj == cLast
  }
  y := fAltPathFlipU(cH, uH, u, alpha, cLast, outBuf)
  plen := mem[outBuf + 1]
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  vj := mem[vBuf + j]
  if y == vj {
    dummy := fRotateTrivialU(cH, uH, k, eBuf, cBuf, j, alpha)
    dam := fQueryCol(uH, y, plen, alpha, cLast)
    return dam
  } else {
    dummy := fRotateTrivialU(cH, uH, j + 1, eBuf, cBuf, j + 1, 0)
    dam := fQueryCol(uH, y, plen, alpha, cLast)
    return dam
  }
}

/-- Specification of `vizingDamagedQueryProg`: updates both `coloringDS` and `uCompDS` from `χ` to
`(G.vizing cCfg.κ χ F).1`, preserves `DictPreservesNonPhi`, returns `outBuf[0..1]` zeroed, and
returns `dam` satisfying `EdgeGraph.IsFindComponentResult U q.1 q.2` for
`q = G.vizingDamagedQuery cCfg.κ χ F`. Does not require `G.IsSeparable`. -/
def vizingDamagedQuerySpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      VizingFan ℕ ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        G.IsVizingFan cCfg.κ χ F ∧
        F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
        F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          vsL.getD i 0 = F.leaves[i].vertex ∧
          esL.getD i 0 = F.leaves[i].edge ∧
          csL.getD i 0 = F.leaves[i].color)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2
  post := fun (cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL) args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      let q := G.vizingDamagedQuery cCfg.κ χ F
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult U q.1 q.2 (if dam = 0 then none else idMap (dam - 1)) ∧
        (0 < dam → ∃ g, idMap (dam - 1) = some g ∧ g ∈ U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < cCfg.m) ∧
        (dam = 0 → ∀ g ∈ U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH cCfg G (G.vizing cCfg.κ χ F).1 ds' *
      uCompDS w uH cCfg uCfg G (G.vizing cCfg.κ χ F).1 U idMap ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2

/-- Correctness and exact model-proportional cost bound (`5200 * (G.vizing cCfg.κ χ F).2`) for
`vizingDamagedQueryProg`. -/
theorem vizingDamagedQueryProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (vizingDamagedQueryProg fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fAltPathFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotU : OMeets (rdictOracle w dp isPriv) w p fRotateTrivialU
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40))
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hQueryCol : OMeets (rdictOracle w dp isPriv) w p fQueryCol
      ((vizingQueryColorSpec w).withCost fun _ _ => 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingDamagedQuerySpec w).withCost fun x _ =>
        5200 * (x.2.2.1.vizing x.1.κ x.2.2.2.1 x.2.2.2.2.2.2.1).2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL⟩ with hF hvs_len hes_len hcs_len hbuf_eq
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_apply coloringDS_le_ends w cH cCfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n := by assumption
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hu_lt : F.center < cCfg.n := by
    have hm0 := hF.leaf_edges_mem F.leaves[0] (List.getElem_mem hk_pos)
    exact hends_lt _ hm0.1 _ (hm0.2 ▸ Sym2.mem_mk_left _ _)
  have hα_bounds := (EdgeGraph.mem_miss.mp hF.prime_miss).1
  have hlast_idx : F.leaves.length - 1 < F.leaves.length := by omega
  have hlast_c_eq : csL[F.leaves.length - 1]'(by omega) = F.lastColor := by
    have h1 := (hbuf_eq (F.leaves.length - 1) hlast_idx).2.2
    rw [List.getD_eq_getElem csL 0 (by omega)] at h1
    rw [h1, F.lastColor_eq_getElem hF.nonempty]
  have hlast_bounds : 1 ≤ F.lastColor ∧ F.lastColor ≤ cCfg.κ := by
    rw [F.lastColor_eq_getElem hF.nonempty]
    exact (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hlast_idx))).1
  have hα_lt_w : F.prime < 2 ^ w := by have := hW.κ_lt; omega
  have hlast_lt_w : F.lastColor < 2 ^ w := by have := hW.κ_lt; omega
  sep_step; subst hkm1; sep_step
  rw [hlast_c_eq] at hcLast; subst hcLast
  sep_step from (cCfg, G, χ) with hr0 hrsome
  sep_step
  · -- Trivial branch (`r == 0`, so `F.IsTrivial G cCfg.κ χ`).
    have htriv : F.IsTrivial G cCfg.κ χ := hr0.mp hcond
    have hv_eq : G.vizing cCfg.κ χ F = (EdgeGraph.extendTrivialFan χ F, F.leaves.length + 1) := by
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    have hv1 : (G.vizing cCfg.κ χ F).1 = EdgeGraph.extendTrivialFan χ F := congrArg Prod.fst hv_eq
    have hv2 : (G.vizing cCfg.κ χ F).2 = F.leaves.length + 1 := congrArg Prod.snd hv_eq
    have hq_eq : G.vizingDamagedQuery cCfg.κ χ F = (F.center, F.lastColor) := by
      simp only [EdgeGraph.vizingDamagedQuery, htriv, ↓reduceIte]
    have hes_rot : ∀ (i : ℕ) (hi : i < F.leaves.length), esL.getD i 0 = F.leaves[i].edge :=
      fun i hi => (hbuf_eq i hi).2.1
    have hcs_rot : ∀ (i : ℕ) (hi : i < F.leaves.length),
        (if i = F.leaves.length then 0 else csL.getD i 0) = F.leaves[i].color := fun i hi => by
      rw [ite_eq_right_iff.mpr (by omega)]
      exact (hbuf_eq i hi).2.2
    rw [hv1, hv2, hq_eq]
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, F, esL, csL, F.leaves.length, 0)
    sep_step
    sep_step from (cCfg, uCfg, G, EdgeGraph.extendTrivialFan χ F, U, idMap)
    sep_run
  · -- Non-trivial branch (`r ≠ 0`, so `¬ F.IsTrivial G cCfg.κ χ`).
    have hnt : ¬ F.IsTrivial G cCfg.κ χ := fun htriv => hcond (hr0.mpr htriv)
    obtain ⟨hj1, hcj_last⟩ := EdgeGraph.repeatIndex_spec hproper hF hnt
    set jT := EdgeGraph.repeatIndex F with hjT_def
    have hj1' : jT + 1 < F.leaves.length := hj1
    have hjT_lt : jT < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, _⟩ := G.vizingPath_spec hproper hF hnt
    set P := G.vizingPath cCfg.κ χ F with hP_def
    set yEnd := G.vizingPathEnd cCfg.κ χ F with hyEnd_def
    have hP_eq_max : G.maxAltPath cCfg.κ χ F.prime F.lastColor F.center = P := by
      simp only [hP_def, EdgeGraph.vizingPath, hnt, ↓reduceIte]
    have hy_eq_max : G.maxAltPathEnd cCfg.κ χ F.prime F.lastColor F.center = yEnd := by
      simp only [hyEnd_def, EdgeGraph.vizingPathEnd, hnt, ↓reduceIte]
    have hy_lt_n : yEnd < cCfg.n := vizingPathEnd_lt_n hproper hends_lt hF hnt
    have hq_parity : G.vizingDamagedQuery cCfg.κ χ F =
        (yEnd, if P.length % 2 = 1 then F.prime else F.lastColor) :=
      vizingDamagedQuery_eq_parity hproper hF hnt
    have hα_ne_last : F.prime ≠ F.lastColor := fun heq =>
      hnt (by rw [VizingFan.IsTrivial, ← heq]; exact hF.prime_miss)
    have huniq_lt : ∀ (i : ℕ) (hi : i < jT), (F.leaves[i]'(by omega)).color ≠ F.lastColor :=
      fun i hi heq => by
        have := hF.init_color_inj hproper (by omega : i + 1 < F.leaves.length) hj1'
          (heq.trans hcj_last.symm)
        omega
    -- Step past `.nop` of `if r == 0`, then `j := 0; cj := mem[cBuf]; eq := cj == cLast`.
    sep_step; sep_step; sep_step
    have hc0_eq : csL[0]'(by omega) = F.leaves[0].color := by
      have h1 := (hbuf_eq 0 hk_pos).2.2
      rwa [List.getD_eq_getElem csL 0 (by omega)] at h1
    rw [hc0_eq]
    sep_step
    have hv_steps_ge :
        5200 * P.length + 35 * jT +
          (if yEnd ≠ F.leaves[jT].vertex then 2565 * (jT + 1) else 2565 * F.leaves.length) +
          3250 ≤ 5200 * (G.vizing cCfg.κ χ F).2 := by
      by_cases hy : yEnd ≠ F.leaves[jT].vertex
      · have h1 := (isVizingFan_case1_trivial hproper hF hnt hy).2.2
        have hv2 : (G.vizing cCfg.κ χ F).2 = P.length + (jT + 1) + 1 := congrArg Prod.snd h1
        rw [hv2, ite_eq_left_iff.mpr fun h => absurd hy h]
        omega
      · push Not at hy
        have h2 := (isVizingFan_case2_trivial hproper hF hnt hy).2.2
        have hv2 : (G.vizing cCfg.κ χ F).2 = P.length + F.leaves.length + 1 := congrArg Prod.snd h2
        rw [hv2, ite_eq_right_iff.mpr fun h => absurd hy h]
        omega
    let afterWhileCredits : ℤ :=
      5200 * P.length +
        (if yEnd ≠ F.leaves[jT].vertex then 2565 * (jT + 1) else 2565 * F.leaves.length) + 3100
    -- Scan `while eq == 0` to find `jT = EdgeGraph.repeatIndex F`.
    sep_while
      (fun (st : ℕ × ℕ × ℕ) =>
        let jCur := st.1; let cjCur := st.2.1; let eqCur := st.2.2
        ⟨[cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf,
            F.leaves.length - 1, F.lastColor, r, 0, 0, jCur, cjCur, eqCur, 0, 0, 0],
          ds,
          jCur ≤ jT ∧ cjCur = csL.getD jCur 0 ∧
            eqCur = (if cjCur = F.lastColor then 1 else 0),
          35 * (jT - jCur) + afterWhileCredits,
          [coloringDS w cH cCfg G χ ds,
            uCompDS w uH cCfg uCfg G χ U idMap ds,
            Assn.list vBuf vsL, Assn.list eBuf esL, Assn.list cBuf csL, Assn.free outBuf 2]⟩)
      (fun st => jT - st.1)
      from (0, F.leaves[0].color, if F.leaves[0].color = F.lastColor then 1 else 0)
      with ⟨jCur, cjCur, eqCur⟩
    · -- Loop body: `eqCur == 0`, so `cjCur ≠ F.lastColor` and `jCur < jT`.
      have hjCur_le : jCur ≤ jT := by assumption
      have hcjCur_getD : cjCur = csL.getD jCur 0 := by assumption
      have hcjCur_eq : cjCur = (F.leaves[jCur]'(by omega)).color :=
        hcjCur_getD.trans (hbuf_eq jCur (by omega)).2.2
      have heqCur : eqCur = (if cjCur = F.lastColor then 1 else 0) := by assumption
      have hcj_ne : cjCur ≠ F.lastColor := by
        intro heq; rw [heq] at heqCur; simp only [↓reduceIte] at heqCur; omega
      have hjCur_lt : jCur < jT := by
        by_contra hge
        have heq : jCur = jT := by omega
        subst heq
        exact hcj_ne (hcjCur_eq.trans hcj_last)
      have hjCur1_lt : jCur + 1 < F.leaves.length := by omega
      have hcj1_eq : csL[jCur + 1]'(by omega) = csL.getD (jCur + 1) 0 :=
        (List.getD_eq_getElem csL 0 (by omega)).symm
      sep_step; sep_step
      rw [hcj1_eq] at hcj; subst hcj
      sep_step
    · -- After `while`: `eqCur ≠ 0`, so `cjCur = F.lastColor` and `jCur = jT`.
      have hjCur_le : jCur ≤ jT := by assumption
      have hcjCur_getD : cjCur = csL.getD jCur 0 := by assumption
      have hcjCur_eq : cjCur = (F.leaves[jCur]'(by omega)).color :=
        hcjCur_getD.trans (hbuf_eq jCur (by omega)).2.2
      have heqCur : eqCur = (if cjCur = F.lastColor then 1 else 0) := by assumption
      have hcj_eq : cjCur = F.lastColor := by
        by_contra hne; rw [ite_eq_right_iff.mpr fun h => absurd h hne] at heqCur; omega
      have hjCur_eq : jCur = jT := by
        by_contra hne
        exact huniq_lt jCur (by omega) (hcjCur_eq.symm.trans hcj_eq)
      subst hjCur_eq
      -- Flip `Vizing-Path(F)` via `altPathFlipU`, read `plen := mem[outBuf + 1]`, zero `outBuf`.
      sep_apply (show Assn.free outBuf 2 = (outBuf ↦ 0) * (outBuf + 1 ↦ 0) from free_two outBuf)
      have hmiss_or : F.prime ∈ G.miss cCfg.κ χ F.center ∨ F.lastColor ∈ G.miss cCfg.κ χ F.center :=
        Or.inl hF.prime_miss
      sep_step from (cCfg, uCfg, G, χ, U, idMap, F.center, F.prime, F.lastColor, 0, 0)
      have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
      have hy_val : y = yEnd := by
        have h1 : y = G.maxAltPathEnd cCfg.κ χ F.prime F.lastColor F.center := by assumption
        exact h1.trans hy_eq_max
      rw [hP_eq_max]
      sep_step
      sep_step; sep_step
      sep_apply (show (outBuf ↦ 0) * (outBuf + 1 ↦ 0) = Assn.free outBuf 2 from (free_two outBuf).symm)
      have hvj_eq : vsL[jT]'(by omega) = F.leaves[jT].vertex := by
        have h1 := (hbuf_eq jT hjT_lt).1
        rwa [List.getD_eq_getElem vsL 0 (by omega)] at h1
      sep_step
      rw [hvj_eq, hy_val]
      sep_step
      · -- Case 2: `yEnd == F.leaves[jT].vertex`.
        have hy_eq : yEnd = F.leaves[jT].vertex := hcond_2
        obtain ⟨hFmod, htriv_mod, hv_eq⟩ := isVizingFan_case2_trivial hproper hF hnt hy_eq
        set lj := F.leaves[jT]'hjT_lt
        set Fmod : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.set jT ⟨lj.vertex, lj.edge, F.prime⟩⟩
        have hmod_len : Fmod.leaves.length = F.leaves.length := by simp [Fmod]
        have hes_m : ∀ (i : ℕ) (hi : i < Fmod.leaves.length), esL.getD i 0 = Fmod.leaves[i].edge := by
          intro i hi
          rw [hmod_len] at hi
          simp only [Fmod]
          by_cases hij : i = jT
          · subst hij; simp [lj]; exact (hbuf_eq jT hi).2.1
          · rw [List.getElem_set_ne (Ne.symm hij)]; exact (hbuf_eq i hi).2.1
        have hcs_m : ∀ (i : ℕ) (hi : i < Fmod.leaves.length),
            (if i = jT then F.prime else csL.getD i 0) = Fmod.leaves[i].color := by
          intro i hi
          rw [hmod_len] at hi
          simp only [Fmod]
          by_cases hij : i = jT
          · subst hij; simp
          · rw [ite_eq_right_iff.mpr fun h => absurd h hij, List.getElem_set_ne (Ne.symm hij)]
            exact (hbuf_eq i hi).2.2
        have hv1 : (G.vizing cCfg.κ χ F).1 =
            EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fmod :=
          congrArg Prod.fst hv_eq
        have hafter_eq : afterWhileCredits = 5200 * P.length + 2565 * F.leaves.length + 3100 := by
          dsimp only [afterWhileCredits]; rw [ite_eq_right_iff.mpr fun h => absurd hy_eq h]
          push_cast; rfl
        rw [hv1, hq_parity, hafter_eq]
        sep_step from (cCfg, uCfg, G, flipPath χ F.prime F.lastColor P, U, idMap, Fmod, esL, csL, jT, F.prime)
        have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
        have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
        sep_step from (cCfg, uCfg, G, EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fmod, U, idMap)
        sep_run
      · -- Case 1: `yEnd ≠ F.leaves[jT].vertex`.
        obtain ⟨hFpref, htriv_pref, hv_eq⟩ := isVizingFan_case1_trivial hproper hF hnt hcond_2
        set Fpref : VizingFan ℕ ℕ := ⟨F.center, F.lastColor, F.leaves.take (jT + 1)⟩
        have hpref_len : Fpref.leaves.length = jT + 1 := by
          simp [Fpref, Nat.min_eq_left (by omega : jT + 1 ≤ F.leaves.length)]
        have hes_p : ∀ (i : ℕ) (hi : i < Fpref.leaves.length), esL.getD i 0 = Fpref.leaves[i].edge := by
          intro i hi
          have hiF : i < F.leaves.length := by rw [hpref_len] at hi; omega
          simp only [Fpref, List.getElem_take]
          exact (hbuf_eq i hiF).2.1
        have hcs_p : ∀ (i : ℕ) (hi : i < Fpref.leaves.length),
            (if i = jT + 1 then 0 else csL.getD i 0) = Fpref.leaves[i].color := by
          intro i hi
          rw [hpref_len] at hi
          rw [ite_eq_right_iff.mpr (by omega)]
          simp only [Fpref, List.getElem_take]
          exact (hbuf_eq i (by omega)).2.2
        have hv1 : (G.vizing cCfg.κ χ F).1 =
            EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fpref :=
          congrArg Prod.fst hv_eq
        have hj1_lt_w : jT + 1 < 2 ^ w := by wr_omega
        have hafter_eq : afterWhileCredits = 5200 * P.length + 2565 * (jT + 1) + 3100 := by
          dsimp only [afterWhileCredits]; rw [ite_eq_left_iff.mpr fun h => absurd hcond_2 h]
          push_cast; rfl
        rw [hv1, hq_parity, hafter_eq]
        sep_step from (cCfg, uCfg, G, flipPath χ F.prime F.lastColor P, U, idMap, Fpref, esL, csL, jT + 1, 0)
        have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
        have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
        sep_step from (cCfg, uCfg, G, EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fpref, U, idMap)
        sep_run

/-- Corollary bounding `vizingDamagedQueryProg` by `5200 * (G.deg F.center + |P| + 1)`
(`O(Δ + |P| + 1)`). -/
theorem vizingDamagedQueryProg_omeets_deg_path {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (vizingDamagedQueryProg fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fAltPathFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotU : OMeets (rdictOracle w dp isPriv) w p fRotateTrivialU
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40))
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hQueryCol : OMeets (rdictOracle w dp isPriv) w p fQueryCol
      ((vizingQueryColorSpec w).withCost fun _ _ => 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingDamagedQuerySpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, F, _, _, _) := x
        5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1)) := by
  refine (vizingDamagedQueryProg_omeets hf hp isPriv hEdge hFlipU hRotU hFind hQueryCol).conseq ?_
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL⟩ args ds
  simp only [OSpec.withCost, vizingDamagedQuerySpec]
  rw [Assn.iSup_mul]
  refine iSup_le fun cH => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun uH => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun vBuf => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun eBuf => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun cBuf => ?_
  rw [Assn.iSup_mul]
  refine iSup_le fun outBuf => ?_
  intro h c hpre
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  have hproper : G.IsPartialColoring cCfg.κ χ := by
    rcases hpre with ⟨_, _, _, _, _, _, _, hL1, _⟩
    rcases hL1 with ⟨_, _, _, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨_, _, _, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨_, _, _, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨_, _, _, _, _, _, _, hL5, _⟩
    rcases hL5 with ⟨_, _, _, _, _, _, _, hL6, _⟩
    rcases hL6 with ⟨_, _, _, _, _, _, _, _, hcds⟩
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
  have hF : G.IsVizingFan cCfg.κ χ F := by
    rcases hpre with ⟨_, _, _, _, _, _, _, hL1, _⟩
    rcases hL1 with ⟨_, _, _, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨_, _, _, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨_, _, _, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨_, _, _, _, _, _, _, hL5, _⟩
    exact (h1 hL5).2.1
  have hsteps := (G.vizing_spec hproper hF).2.1
  have hle_cr : ($ (5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) : ℤ)) ≤
      ($ (5200 * (G.vizing cCfg.κ χ F).2 : ℤ)) * Assn.gc := by
    have hdiff : (0 : ℤ) ≤ 5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) -
        5200 * (G.vizing cCfg.κ χ F).2 := by omega
    rw [show (5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) : ℤ) =
        5200 * (G.vizing cCfg.κ χ F).2 +
        (5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) -
          5200 * (G.vizing cCfg.κ χ F).2) by omega,
      Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)
  let base :=
    ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
      G.IsVizingFan cCfg.κ χ F ∧
      F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
      F.leaves.length ≤ csL.length ∧
      (∀ (i : ℕ) (hi : i < F.leaves.length),
        vsL.getD i 0 = F.leaves[i].vertex ∧
        esL.getD i 0 = F.leaves[i].edge ∧
        csL.getD i 0 = F.leaves[i].color)⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ U idMap ds *
    Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
    Assn.free outBuf 2
  have hle_base : base ≤
      ⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ outBuf,
        ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
          G.IsVizingFan cCfg.κ χ F ∧
          F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
          F.leaves.length ≤ csL.length ∧
          (∀ (i : ℕ) (hi : i < F.leaves.length),
            vsL.getD i 0 = F.leaves[i].vertex ∧
            esL.getD i 0 = F.leaves[i].edge ∧
            csL.getD i 0 = F.leaves[i].color)⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
        Assn.free outBuf 2 :=
    Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vBuf
      (Assn.le_iSup_of eBuf (Assn.le_iSup_of cBuf (Assn.le_iSup_of outBuf le_rfl)))))
  have hstep_le : base * ($ (5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) : ℤ)) ≤
      (⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ outBuf,
        ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
          G.IsVizingFan cCfg.κ χ F ∧
          F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
          F.leaves.length ≤ csL.length ∧
          (∀ (i : ℕ) (hi : i < F.leaves.length),
            vsL.getD i 0 = F.leaves[i].vertex ∧
            esL.getD i 0 = F.leaves[i].edge ∧
            csL.getD i 0 = F.leaves[i].color)⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
        Assn.free outBuf 2) * ($ (5200 * (G.vizing cCfg.κ χ F).2 : ℤ)) * Assn.gc := by
    calc base * ($ (5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1) : ℤ))
        ≤ base * (($ (5200 * (G.vizing cCfg.κ χ F).2 : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hle_cr
      _ = base * ($ (5200 * (G.vizing cCfg.κ χ F).2 : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle_base le_rfl) le_rfl
  exact hstep_le h c hpre

/-! ### Lemma 5.9, part 2 (Word-RAM form) -/

/-- Specification of **Lemma 5.9, part 2 (`vizingDamagedQueryProg`)**: calling `Vizing(F)` on a
`U`-avoiding Vizing fan `F` of `uEdge ∈ U` updates `(coloringDS, uCompDS)` to
`(G.vizing cCfg.κ χ F).1`, damages at most one u-component in `U \ {uEdge}`, and returns `dam`
identifying any damaged u-component (`0 < dam ∧ idMap (dam - 1) = some g`). -/
def lemma59Part2Spec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × VizingFan ℕ ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, vsL, esL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
        G.IsUAvoiding cCfg.κ χ U F ∧ EdgeGraph.IsVizingFanOfUEdge F uEdge ∧
        F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
        F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          vsL.getD i 0 = F.leaves[i].vertex ∧
          esL.getD i 0 = F.leaves[i].edge ∧
          csL.getD i 0 = F.leaves[i].color)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, vsL, esL, csL) args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      let q := G.vizingDamagedQuery cCfg.κ χ F
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult U q.1 q.2 (if dam = 0 then none else idMap (dam - 1)) ∧
        (0 < dam → ∃ g, idMap (dam - 1) = some g ∧ g ∈ U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < cCfg.m) ∧
        (dam = 0 → ∀ g ∈ U, g.colorAt q.1 ≠ some q.2) ∧
        (G.damagedSet cCfg.κ (G.vizing cCfg.κ χ F).1 (U.erase (.edge uEdge))).card ≤ 1 ∧
        (∀ g ∈ G.damagedSet cCfg.κ (G.vizing cCfg.κ χ F).1 (U.erase (.edge uEdge)),
          0 < dam ∧ idMap (dam - 1) = some g)⌝ *
      coloringDS w cH cCfg G (G.vizing cCfg.κ χ F).1 ds' *
      uCompDS w uH cCfg uCfg G (G.vizing cCfg.κ χ F).1 U idMap ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2

/-- **Lemma 5.9, part 2 (Word-RAM form)**: calling `vizingDamagedQueryProg` on a `U`-avoiding
Vizing fan `F` of `uEdge ∈ U` runs in `5200 * (G.deg F.center + |P| + 1)` (`O(Δ + |P| + 1)`)
oracle steps, damages at most one u-component in `U \ {uEdge}`, and returns its slot ID `+ 1`
whenever one is damaged. -/
theorem lemma_5_9_part2_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (vizingDamagedQueryProg fEdgeOfColor fAltPathFlipU fRotateTrivialU fFindComp fQueryCol))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fAltPathFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotU : OMeets (rdictOracle w dp isPriv) w p fRotateTrivialU
      ((rotateTrivialFanUSpec w).withCost fun x _ =>
        2565 * x.2.2.2.2.2.2.1.leaves.length + 40))
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hQueryCol : OMeets (rdictOracle w dp isPriv) w p fQueryCol
      ((vizingQueryColorSpec w).withCost fun _ _ => 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((lemma59Part2Spec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, _, F, _, _, _) := x
        5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1)) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hbase := vizingDamagedQueryProg_omeets_deg_path hf hp isPriv hEdge hFlipU hRotU hFind hQueryCol
  rw [OMeets, hO] at hbase ⊢
  obtain ⟨body, hbody, htri⟩ := hbase
  refine ⟨body, hbody, ?_⟩
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, F, vsL, esL, csL⟩ args ds₀
  intro st ds ω h hfH c hP hd hin hok hw
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  rcases hP with ⟨h₁, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, hspec⟩
  simp only [OSpec.withCost, lemma59Part2Spec] at hspec
  rcases hspec with ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, hI, hCr⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨uH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨vBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨eBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨outBuf, hI⟩
  rcases hI with ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', hI1', hout⟩
  rcases hI1' with ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', hI3', hcbuf⟩
  rcases hI3' with ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', hI5', hebuf⟩
  rcases hI5' with ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', hI7', hvbuf⟩
  rcases hI7' with ⟨hI9, hI10, cI9, cI10, hdisj5, hun5, hc5', hI9', huds⟩
  rcases hI9' with ⟨hI11, hI12, cI11, cI12, hdisj6, hun6, hc6', hP0, hcds⟩
  rcases hP0 with ⟨⟨hargs, hU, heU, hFA, hFe, hvs, hes, hcs, hbuf⟩, rfl, hcP⟩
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
  have h59 := (G.lemma_5_9 hproper hU heU hFA hFe).2
  have hpre_v : (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((vizingDamagedQuerySpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, F, _, _, _) := x
        5200 * (G.deg F.center + (G.vizingPath cCfg.κ χ F).length + 1)).pre
        (cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL) args ds₀) st.regs ds h c := by
    refine ⟨Heap.empty, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, ?_⟩
    simp only [OSpec.withCost, vizingDamagedQuerySpec]
    refine ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, ?_, hCr⟩
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vBuf
      (Assn.le_iSup_of eBuf (Assn.le_iSup_of cBuf (Assn.le_iSup_of outBuf le_rfl))))) hA cA ?_
    refine ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', ?_, hout⟩
    refine ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', ?_, hcbuf⟩
    refine ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', ?_, hebuf⟩
    refine ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', ?_, hvbuf⟩
    refine ⟨hI9, hI10, cI9, cI10, hdisj5, hun5, hc5', ?_, huds⟩
    refine ⟨Heap.empty, hI12, cI11, cI12, hdisj6, hun6, hc6', ?_, hcds⟩
    exact ⟨⟨hargs, hFA.1, hvs, hes, hcs, hbuf⟩, rfl, hcP⟩
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htri (cCfg, uCfg, G, χ, U, idMap, F, vsL, esL, csL) args ds₀ st ds ω h hfH c hpre_v
      hd hin hok hw
  refine ⟨o, st', ds', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  simp only [OSpec.withCost, vizingDamagedQuerySpec, lemma59Part2Spec] at hq ⊢
  rcases hq with ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, hPost, hGC⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨uH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨vBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨eBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨outBuf', hPost⟩
  rcases hPost with ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', hP1', hout'⟩
  rcases hP1' with ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', hP3', hcbuf'⟩
  rcases hP3' with ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', hP5', hebuf'⟩
  rcases hP5' with ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', hP7', hvbuf'⟩
  rcases hP7' with ⟨hP9, hP10, cP9, cP10, hdisj5, hun5, hc5'', hP9', huds'⟩
  rcases hP9' with ⟨hP11, hP12, cP11, cP12, hdisj6, hun6, hc6'', hQ, hcds'⟩
  rcases hQ with ⟨⟨hargs', hpres, hdam_eq, hfind, hpos, hzero⟩, rfl, hcQ⟩
  have hdam_id : ∀ g ∈ G.damagedSet cCfg.κ (G.vizing cCfg.κ χ F).1 (U.erase (.edge uEdge)),
      0 < o.value ∧ idMap (o.value - 1) = some g := by
    intro g hg
    have heq := h59.2 (if o.value = 0 then none else idMap (o.value - 1)) hfind g hg
    by_cases h0 : o.value = 0
    · simp only [h0, ↓reduceIte] at heq; cases heq
    · simp only [h0, ↓reduceIte] at heq; exact ⟨by omega, heq⟩
  refine ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, ?_, hGC⟩
  refine Assn.le_iSup_of cH' (Assn.le_iSup_of uH' (Assn.le_iSup_of vBuf'
    (Assn.le_iSup_of eBuf' (Assn.le_iSup_of cBuf' (Assn.le_iSup_of outBuf' le_rfl))))) hM cM ?_
  refine ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', ?_, hout'⟩
  refine ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', ?_, hcbuf'⟩
  refine ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', ?_, hebuf'⟩
  refine ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', ?_, hvbuf'⟩
  refine ⟨hP9, hP10, cP9, cP10, hdisj5, hun5, hc5'', ?_, huds'⟩
  refine ⟨Heap.empty, hP12, cP11, cP12, hdisj6, hun6, hc6'', ?_, hcds'⟩
  exact ⟨⟨hargs', hpres, hdam_eq, hfind, hpos, hzero, h59.1, hdam_id⟩, rfl, hcQ⟩

/-! ### Non-recursive `Module String` bundles for Section 5.3 (`UCompDS`-aware fan procedures) -/

/-- Common module providing the two shared helper procedures `vizingQueryColor` and
`clearSeenColors` used across `fanProgUMod`, `multiFanCommonMod`, and `multiFanProgUMod`. Needs no
other fan modules; must be linked before `DS9` (since `vizingQueryColor` calls `uFindComponent`)
and after `fanProgUMod`, `multiFanProgUMod`, and `multiFanCommonMod` for non-recursive order. -/
def fanCommonMod : Module String :=
  ⟨[("vizingQueryColor", fun idx =>
      vizingQueryColorProg (idx "uFindComponent")),
    ("clearSeenColors", fun _ =>
      clearSeenColorsProg)]⟩

theorem fanCommonMod_noRand : fanCommonMod.NoRand := by
  unfold fanCommonMod vizingQueryColorProg clearSeenColorsProg
  wram_no_rand

/-- Module bundling the Section 5.3 (`UCompDS`-aware) Vizing-fan and Vizing-chain procedures in
non-recursive order (`vizingDamagedQuery`, `rotateFanU` → `rotateTrivialFanU`,
`uAvoidingVizingFan`), calling `fanCommonMod` and `DS9` procedures by name. Must be linked with
`fanCommonMod` (placed after `fanProgUMod` for non-recursive order) and `DS9`. -/
def fanProgUMod : Module String :=
  ⟨[("vizingDamagedQuery", fun idx =>
      vizingDamagedQueryProg (idx "colEdgeOfColor") (idx "altPathFlipU")
        (idx "rotateTrivialFanU") (idx "uFindComponent") (idx "vizingQueryColor")),
    ("rotateFanU", fun idx =>
      rotateFanUProg (idx "uColSet") (idx "rotateTrivialFanU")),
    ("rotateTrivialFanU", fun idx =>
      rotateTrivialFanUProg (idx "uColSet")),
    ("uAvoidingVizingFan", fun idx =>
      uAvoidingVizingFanProg (idx "uMissingColor") (idx "colEdgeOfColor")
        (idx "colOtherEnd") (idx "clearSeenColors"))]⟩

theorem fanProgUMod_noRand : fanProgUMod.NoRand := by
  unfold fanProgUMod vizingDamagedQueryProg rotateFanUProg
    rotateTrivialFanUProg uAvoidingVizingFanProg
  wram_no_rand

end Vizing.FanProg
