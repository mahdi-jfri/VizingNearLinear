module

public import Vizing.FanProg.MultiChainBasic
public import Vizing.FanProg.UAvoidFanProg
public import Vizing.DS9.ColoringOps
public import WordRAM.Syntax

/-!
# Shared helper procedures for multigraph Vizing chain execution

Small single-purpose procedures reused by both `multiVizingProg` (`MultiVizingProg.lean`) and
`multiVizingDamagedQueryProg` (`MultiVizingUProg.lean`):

* `multiFindTrivialColorProg`: scans `C_{k-1}` at `cBuf[lastOff .. lastOff + mu - 1]` and returns
  the minimum color missing at `u` (or `0` if none), matching `EdgeGraph.multiVizingColor` in the
  trivial case (`OMeets`, `115 * mu + 35` steps).
* `multiMarkInitColorsProg`: marks `seenColor[c] := i + 1` for every color `c` in leaf `i < k - 1`
  in a single `while` loop (`MeetsPriv`, `55 * (km1 * mu) + 35` steps).
* `multiScanRepeatProg`: scans `C_{k-1}` and finds the minimum color `c` with `seenColor[c] > 0`,
  writing `(c, seenColor[c] - 1)` to `outBuf[0..1]` (`MeetsPriv`, `65 * mu + 45` steps).
* `multiFindRepeatProg`: composes `multiMarkInitColorsProg`, `multiScanRepeatProg`, and
  `clearSeenColorsProg` to find `(multiVizingColor, multiVizingRepeatIndex)` and restore
  `seenColor` to `Assn.free` (`MeetsPriv`, `95 * (km1 * mu) + 70 * mu + 120` steps).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `multiFindTrivialColorProg`: minimum color in `C_{k-1} ∩ miss_χ(u)` -/

/-- Scan `cBuf[lastOff .. lastOff + mu - 1]` and return the smallest color missing at `u`
(`fEdgeOfColor(cH, u, c) == 0`), or `0` if none is missing at `u`. -/
wram_def multiFindTrivialColorProg (fEdgeOfColor : ℕ) (cH, u, cBuf, lastOff, mu) {
  best := 0
  for t in 0 .. mu {
    c := mem[cBuf + lastOff + t]
    r := fEdgeOfColor(cH, u, c)
    if r == 0 {
      if best == 0 {
        best := c
      } else {
        if c < best {
          best := c
        }
      }
    }
  }
  return best
}

/-- Specification of `multiFindTrivialColorProg`. -/
def multiFindTrivialColorSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, u, lastOff, mu, csL) args ds =>
    ⨆ (cH : ℕ) (cBuf : ℕ),
      ⌜args = [cH, u, cBuf, lastOff, mu] ∧
        u < cCfg.n ∧ lastOff + mu ≤ csL.length ∧
        (∀ t < mu, 1 ≤ csL.getD (lastOff + t) 0 ∧ csL.getD (lastOff + t) 0 ≤ cCfg.κ)⌝ *
      coloringDS w cH cCfg G χ ds * Assn.list cBuf csL
  post := fun (cCfg, G, χ, u, lastOff, mu, csL) args ds best ds' =>
    ⨆ (cH : ℕ) (cBuf : ℕ),
      ⌜args = [cH, u, cBuf, lastOff, mu] ∧ ds' = ds ∧
        (best = 0 ↔ ∀ j < mu, csL.getD (lastOff + j) 0 ∉ G.miss cCfg.κ χ u) ∧
        (0 < best →
          (∃ j < mu, csL.getD (lastOff + j) 0 = best ∧ best ∈ G.miss cCfg.κ χ u) ∧
          (∀ j < mu, csL.getD (lastOff + j) 0 ∈ G.miss cCfg.κ χ u →
            best ≤ csL.getD (lastOff + j) 0))⌝ *
      coloringDS w cH cCfg G χ ds * Assn.list cBuf csL

theorem multiFindTrivialColorProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiFindTrivialColorProg fEdgeOfColor))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, u, lastOff, mu, csL⟩ with hu hoff hbounds
  sep_words
  sep_step
  sep_for (fun t (st : ℕ × ℕ × ℕ) =>
    let bestV := st.1; let cV := st.2.1; let rV := st.2.2
    ⟨[cH, u, cBuf, lastOff, mu, bestV, t, cV, rV],
      ds,
      t ≤ mu ∧
        (bestV = 0 ↔ ∀ j < t, csL.getD (lastOff + j) 0 ∉ G.miss cCfg.κ χ u) ∧
        (0 < bestV →
          (∃ j < t, csL.getD (lastOff + j) 0 = bestV ∧ bestV ∈ G.miss cCfg.κ χ u) ∧
          (∀ j < t, csL.getD (lastOff + j) 0 ∈ G.miss cCfg.κ χ u →
            bestV ≤ csL.getD (lastOff + j) 0)),
      100 * (mu - t) + 15,
      [coloringDS w cH cCfg G χ ds, Assn.list cBuf csL]⟩)
    with ⟨bestV, cV, rV⟩
  · have hzero : bestV = 0 ↔ ∀ j < t, csL.getD (lastOff + j) 0 ∉ G.miss cCfg.κ χ u := by assumption
    have hpos : 0 < bestV →
        (∃ j < t, csL.getD (lastOff + j) 0 = bestV ∧ bestV ∈ G.miss cCfg.κ χ u) ∧
        (∀ j < t, csL.getD (lastOff + j) 0 ∈ G.miss cCfg.κ χ u →
          bestV ≤ csL.getD (lastOff + j) 0) := by assumption
    have hct_bounds := hbounds t hhi
    have hct_get : csL[lastOff + t]'(by omega) = csL.getD (lastOff + t) 0 :=
      (List.getD_eq_getElem csL 0 (by omega)).symm
    have hct1 : 1 ≤ csL[lastOff + t]'(by omega) := hct_get ▸ hct_bounds.1
    have hct2 : csL[lastOff + t]'(by omega) ≤ cCfg.κ := hct_get ▸ hct_bounds.2
    sep_step; subst hc
    sep_step from (cCfg, G, χ) with hr0 hrsome
    sep_step
    · have hmiss_t : csL.getD (lastOff + t) 0 ∈ G.miss cCfg.κ χ u := hct_get ▸ hr0.mp hcond
      sep_step
      · have hno_prev : ∀ j < t, csL.getD (lastOff + j) 0 ∉ G.miss cCfg.κ χ u := hzero.mp hcond_1
        sep_step
        · exact ⟨fun h => by omega, fun hall => absurd hmiss_t (hall t (by omega))⟩
        · intro _
          refine ⟨⟨t, by omega, hct_get.symm, hct_get.symm ▸ hmiss_t⟩, fun j hj hmj => ?_⟩
          by_cases hjt : j < t
          · exact absurd hmj (hno_prev j hjt)
          · have hjeq : j = t := by omega
            subst hjeq; rw [hct_get]
      · have hbv_pos : 0 < bestV := by omega
        obtain ⟨⟨j0, hj0, hj0c, hj0m⟩, hmin_prev⟩ := hpos hbv_pos
        sep_step
        · sep_step
          · exact ⟨fun h => by omega, fun hall => absurd hmiss_t (hall t (by omega))⟩
          · intro _
            refine ⟨⟨t, by omega, hct_get.symm, hct_get.symm ▸ hmiss_t⟩, fun j hj hmj => ?_⟩
            by_cases hjt : j < t
            · have := hmin_prev j hjt hmj; omega
            · have hjeq : j = t := by omega
              subst hjeq; rw [hct_get]
        · sep_step
          · exact ⟨fun h => by omega, fun hall => absurd hmiss_t (hall t (by omega))⟩
          · intro _
            refine ⟨⟨j0, by omega, hj0c, hj0m⟩, fun j hj hmj => ?_⟩
            by_cases hjt : j < t
            · exact hmin_prev j hjt hmj
            · have hjeq : j = t := by omega
              subst hjeq; rw [← hct_get]; omega
    · have hnot_miss : csL.getD (lastOff + t) 0 ∉ G.miss cCfg.κ χ u := fun hm =>
        hcond (hr0.mpr (hct_get ▸ hm))
      sep_step
      · constructor
        · intro h0 j hj
          by_cases hjt : j < t
          · exact hzero.mp h0 j hjt
          · have hjeq : j = t := by omega
            subst hjeq; exact hnot_miss
        · intro hall; exact hzero.mpr fun j hj => hall j (by omega)
      · intro hpos'
        obtain ⟨⟨j0, hj0, hj0c, hj0m⟩, hmin_prev⟩ := hpos hpos'
        refine ⟨⟨j0, by omega, hj0c, hj0m⟩, fun j hj hmj => ?_⟩
        by_cases hjt : j < t
        · exact hmin_prev j hjt hmj
        · have hjeq : j = t := by omega
          subst hjeq; exact absurd hmj hnot_miss
  · sep_run

/-- Bridge from `multiFindTrivialColorSpec`'s postcondition to `F.IsTrivial` and
`EdgeGraph.multiVizingColor` under `MultiFanBufs`. -/
theorem multiFindTrivialColor_eq {G : EdgeGraph ℕ ℕ} {κ mu : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} {vsL esL psL csL : List ℕ} {best : ℕ}
    (hF : G.IsMultiVizingFan κ mu χ F)
    (hBufs : MultiFanBufs F mu vsL esL psL csL)
    (hzero : best = 0 ↔ ∀ j < mu, csL.getD ((F.leaves.length - 1) * mu + j) 0 ∉ G.miss κ χ F.center)
    (hpos : 0 < best →
      (∃ j < mu, csL.getD ((F.leaves.length - 1) * mu + j) 0 = best ∧ best ∈ G.miss κ χ F.center) ∧
      (∀ j < mu, csL.getD ((F.leaves.length - 1) * mu + j) 0 ∈ G.miss κ χ F.center →
        best ≤ csL.getD ((F.leaves.length - 1) * mu + j) 0)) :
    (best = 0 ↔ ¬ F.IsTrivial G κ χ) ∧
    (0 < best → F.IsTrivial G κ χ ∧ best = G.multiVizingColor κ χ F) := by
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hkm1_lt : F.leaves.length - 1 < F.leaves.length := by omega
  have hlast_eq : F.lastColors = (F.leaves[F.leaves.length - 1]'hkm1_lt).colors :=
    MultiVizingFan.lastColors_eq_getElem hF.nonempty
  have hiff : best = 0 ↔ ¬ F.IsTrivial G κ χ := by
    rw [hzero, MultiVizingFan.IsTrivial, Finset.not_nonempty_iff_eq_empty, Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro hall c hc
      rw [Finset.mem_inter, hlast_eq] at hc
      obtain ⟨t, ht, hct⟩ := hBufs.mem_colors_exists_getD hkm1_lt hc.1
      exact hall t ht (hct ▸ hc.2)
    · intro hall t ht hmt
      have hmem : csL.getD ((F.leaves.length - 1) * mu + t) 0 ∈ F.lastColors := by
        rw [hlast_eq]
        exact hBufs.cs_getD_mem hkm1_lt ht
      exact hall _ (Finset.mem_inter.mpr ⟨hmem, hmt⟩)
  refine ⟨hiff, fun hbp => ?_⟩
  have htriv : F.IsTrivial G κ χ := by
    by_contra hnt; exact absurd (hiff.mpr hnt) (by omega)
  obtain ⟨⟨j0, hj0, hj0c, hj0m⟩, hmin⟩ := hpos hbp
  have hbest_mem : best ∈ F.lastColors ∩ G.miss κ χ F.center := by
    refine Finset.mem_inter.mpr ⟨?_, hj0m⟩
    rw [hlast_eq, ← hj0c]
    exact hBufs.cs_getD_mem hkm1_lt hj0
  have hbest_le : ∀ c ∈ F.lastColors ∩ G.miss κ χ F.center, best ≤ c := by
    intro c hc
    rw [Finset.mem_inter, hlast_eq] at hc
    obtain ⟨t, ht, hct⟩ := hBufs.mem_colors_exists_getD hkm1_lt hc.1
    rw [← hct]
    exact hmin t ht (hct.symm ▸ hc.2)
  have hmin_eq : (F.lastColors ∩ G.miss κ χ F.center).min' htriv = best :=
    le_antisymm (Finset.min'_le _ _ hbest_mem) (Finset.le_min' _ _ _ hbest_le)
  refine ⟨htriv, ?_⟩
  unfold EdgeGraph.multiVizingColor
  have hne : (F.lastColors ∩ G.miss κ χ F.center).Nonempty := htriv
  simp only [hne, ↓reduceDIte]
  exact hmin_eq.symm

/-! ### `multiMarkInitColorsProg`: mark `seenColor[c] := i + 1` for all `i < km1` -/

/-- Mark `seenColor[cBuf[i * mu + t]] := i + 1` for every `i < km1` and `t < mu`, returning
`km1 * mu`. Uses a single `while` loop without multiplication. -/
wram_def multiMarkInitColorsProg (cBuf, km1, mu, seenColor) {
  i := 0
  pos := 0
  t := 0
  while i < km1 {
    c := mem[cBuf + pos]
    mem[seenColor + c] := i + 1
    pos := pos + 1
    t := t + 1
    if t == mu {
      t := 0
      i := i + 1
    }
  }
  return pos
}

/-- Specification of `multiMarkInitColorsProg`. -/
def multiMarkInitColorsSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (km1, mu, seenLen, csL) args =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cBuf, km1, mu, seenColor] ∧
        0 < mu ∧ km1 * mu ≤ csL.length ∧ km1 * mu < 2 ^ w ∧
        (∀ p < km1 * mu, csL.getD p 0 < seenLen) ∧
        (∀ p₁ < km1 * mu, ∀ p₂ < km1 * mu, csL.getD p₁ 0 = csL.getD p₂ 0 → p₁ / mu = p₂ / mu)⌝ *
      Assn.list cBuf csL * Assn.free seenColor seenLen
  post := fun (km1, mu, seenLen, csL) args r =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (seenCL : List ℕ),
      ⌜args = [cBuf, km1, mu, seenColor] ∧
        r = km1 * mu ∧ seenCL.length = seenLen ∧
        (∀ col < seenLen, 0 < seenCL.getD col 0 ↔ ∃ p < km1 * mu, csL.getD p 0 = col) ∧
        (∀ p < km1 * mu, seenCL.getD (csL.getD p 0) 0 = p / mu + 1)⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenCL

theorem multiMarkInitColorsProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some multiMarkInitColorsProg) :
    MeetsPriv w p f ((multiMarkInitColorsSpec w).withCost fun x _ => 55 * (x.1 * x.2.1) + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨km1, mu, seenLen, csL⟩ with hmu_pos hcs_len hprod_w hcs_lt hdisj
  sep_words
  unfold Assn.free
  sep_step; sep_step; sep_step
  sep_while (fun (st : ℕ × ℕ × ℕ × List ℕ × ℕ) =>
    let iV := st.1; let posV := st.2.1; let tV := st.2.2.1
    let curSeen := st.2.2.2.1; let cV := st.2.2.2.2
    ⟨[cBuf, km1, mu, seenColor, iV, posV, tV, cV],
      (),
      iV ≤ km1 ∧ tV < mu ∧ posV = iV * mu + tV ∧ (iV = km1 → tV = 0) ∧
        curSeen.length = seenLen ∧
        (∀ col < seenLen, 0 < curSeen.getD col 0 ↔ ∃ q < posV, csL.getD q 0 = col) ∧
        (∀ q < posV, curSeen.getD (csL.getD q 0) 0 = q / mu + 1),
      55 * (km1 * mu - posV) + 15,
      [Assn.list cBuf csL, Assn.list seenColor curSeen]⟩)
    (fun st => km1 * mu - st.2.1) with ⟨iV, posV, tV, curSeen, cV⟩
  · have hi_le : iV ≤ km1 := by assumption
    have ht_lt : tV < mu := by assumption
    have hpos_eq : posV = iV * mu + tV := by assumption
    have hcur_len : curSeen.length = seenLen := by assumption
    have hcur_iff : ∀ col < seenLen, 0 < curSeen.getD col 0 ↔ ∃ q < posV, csL.getD q 0 = col := by
      assumption
    have hcur_val : ∀ q < posV, curSeen.getD (csL.getD q 0) 0 = q / mu + 1 := by assumption
    have hpos_lt : posV < km1 * mu := by
      have h1 : (iV + 1) * mu ≤ km1 * mu := Nat.mul_le_mul_right mu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    have hpos_div : posV / mu = iV := by
      rw [hpos_eq, Nat.mul_comm iV mu, Nat.mul_add_div hmu_pos, Nat.div_eq_of_lt ht_lt, Nat.add_zero]
    have hcp_get : csL[posV]'(by omega) = csL.getD posV 0 :=
      (List.getD_eq_getElem csL 0 (by omega)).symm
    have hcp_lt : csL[posV]'(by omega) < seenLen := hcp_get ▸ hcs_lt posV hpos_lt
    have hi1_w : iV + 1 < 2 ^ w := by
      have : iV + 1 ≤ (iV + 1) * mu := Nat.le_mul_of_pos_right _ hmu_pos
      have : (iV + 1) * mu ≤ km1 * mu := Nat.mul_le_mul_right mu (by omega)
      omega
    have ht1_w : tV + 1 < 2 ^ w := by
      have : mu ≤ km1 * mu := Nat.le_mul_of_pos_left mu (by omega)
      omega
    have hiff_next : ∀ col < seenLen,
        0 < (curSeen.set (csL[posV]'(by omega)) (iV + 1)).getD col 0 ↔
          ∃ q < posV + 1, csL.getD q 0 = col := by
      intro col hcol
      have hcol_lt : col < curSeen.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; exact hcol_lt)]
      by_cases hcc : col = csL[posV]'(by omega)
      · simp only [hcc, List.getElem_set_self]
        exact ⟨fun _ => ⟨posV, by omega, hcp_get.symm⟩, fun _ => by omega⟩
      · rw [List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem curSeen 0 hcol_lt,
          hcur_iff col hcol]
        constructor
        · rintro ⟨q, hq, hqc⟩; exact ⟨q, by omega, hqc⟩
        · rintro ⟨q, hq, hqc⟩
          by_cases hqp : q < posV
          · exact ⟨q, hqp, hqc⟩
          · have hqeq : q = posV := by omega
            subst hqeq; exact absurd (hqc.symm.trans hcp_get.symm) hcc
    have hval_next : ∀ q < posV + 1,
        (curSeen.set (csL[posV]'(by omega)) (iV + 1)).getD (csL.getD q 0) 0 = q / mu + 1 := by
      intro q hq
      have hcq_lt : csL.getD q 0 < curSeen.length := by rw [hcur_len]; exact hcs_lt q (by omega)
      rw [List.getD_eq_getElem _ _ (by simp; exact hcq_lt)]
      by_cases hcc : csL.getD q 0 = csL[posV]'(by omega)
      · simp only [hcc, List.getElem_set_self]
        have hd := hdisj q (by omega) posV hpos_lt (hcc.trans hcp_get)
        rw [hd, hpos_div]
      · rw [List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem curSeen 0 hcq_lt]
        have hqp : q < posV := by
          by_contra hge
          have hqeq : q = posV := by omega
          subst hqeq; exact hcc hcp_get.symm
        exact hcur_val q hqp
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    · have hmul_step : (iV + 1) * mu = iV * mu + mu := by rw [Nat.add_mul, Nat.one_mul]
      sep_step; sep_step
    · sep_step
  · have hi_eq : iV = km1 := by omega
    have ht0 : tV = 0 := by
      have h : iV = km1 → tV = 0 := by assumption
      exact h hi_eq
    have hpos_fin : posV = km1 * mu := by
      have hpos_eq : posV = iV * mu + tV := by assumption
      rw [hpos_eq, hi_eq, ht0, Nat.add_zero]
    subst hpos_fin
    sep_run

/-! ### `multiScanRepeatProg`: minimum repeated color and its leaf index -/

/-- Scan `cBuf[lastOff .. lastOff + mu - 1]` for the minimum color `c` with `seenColor[c] > 0`,
writing `(c, seenColor[c] - 1)` to `outBuf[0..1]` and returning `c`. -/
wram_def multiScanRepeatProg (cBuf, lastOff, mu, seenColor, outBuf) {
  best := 0
  rep := 0
  for t in 0 .. mu {
    c := mem[cBuf + lastOff + t]
    s := mem[seenColor + c]
    if 0 < s {
      if best == 0 {
        best := c
        rep := s - 1
      } else {
        if c < best {
          best := c
          rep := s - 1
        }
      }
    }
  }
  mem[outBuf] := best
  mem[outBuf + 1] := rep
  return best
}

/-- Specification of `multiScanRepeatProg`. -/
def multiScanRepeatSpec :
    Spec (ℕ × ℕ × List ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (lastOff, mu, csL, seenCL, v0, v1) args =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cBuf, lastOff, mu, seenColor, outBuf] ∧
        lastOff + mu ≤ csL.length ∧
        (∀ t < mu, 1 ≤ csL.getD (lastOff + t) 0 ∧ csL.getD (lastOff + t) 0 < seenCL.length)⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenCL * (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (lastOff, mu, csL, seenCL, _v0, _v1) args best =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ) (rep : ℕ),
      ⌜args = [cBuf, lastOff, mu, seenColor, outBuf] ∧
        (best = 0 ↔ ∀ j < mu, seenCL.getD (csL.getD (lastOff + j) 0) 0 = 0) ∧
        (0 < best →
          (∃ j < mu, csL.getD (lastOff + j) 0 = best ∧
            0 < seenCL.getD best 0 ∧ rep + 1 = seenCL.getD best 0) ∧
          (∀ j < mu, 0 < seenCL.getD (csL.getD (lastOff + j) 0) 0 →
            best ≤ csL.getD (lastOff + j) 0))⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenCL * (outBuf ↦ best) * (outBuf + 1 ↦ rep)

theorem multiScanRepeatProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some multiScanRepeatProg) :
    MeetsPriv w p f (multiScanRepeatSpec.withCost fun x _ => 65 * x.2.1 + 45) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨lastOff, mu, csL, seenCL, v0, v1⟩ with hoff hbounds
  sep_words
  sep_step; sep_step
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ) =>
    let bestV := st.1; let repV := st.2.1; let cV := st.2.2.1; let sV := st.2.2.2
    ⟨[cBuf, lastOff, mu, seenColor, outBuf, bestV, repV, t, cV, sV],
      (),
      t ≤ mu ∧
        (bestV = 0 ↔ ∀ j < t, seenCL.getD (csL.getD (lastOff + j) 0) 0 = 0) ∧
        (0 < bestV →
          (∃ j < t, csL.getD (lastOff + j) 0 = bestV ∧
            0 < seenCL.getD bestV 0 ∧ repV + 1 = seenCL.getD bestV 0) ∧
          (∀ j < t, 0 < seenCL.getD (csL.getD (lastOff + j) 0) 0 →
            bestV ≤ csL.getD (lastOff + j) 0)),
      55 * (mu - t) + 25,
      [Assn.list cBuf csL, Assn.list seenColor seenCL, outBuf ↦ v0, outBuf + 1 ↦ v1]⟩)
    with ⟨bestV, repV, cV, sV⟩
  · have hzero : bestV = 0 ↔ ∀ j < t, seenCL.getD (csL.getD (lastOff + j) 0) 0 = 0 := by assumption
    have hpos : 0 < bestV →
        (∃ j < t, csL.getD (lastOff + j) 0 = bestV ∧
          0 < seenCL.getD bestV 0 ∧ repV + 1 = seenCL.getD bestV 0) ∧
        (∀ j < t, 0 < seenCL.getD (csL.getD (lastOff + j) 0) 0 →
          bestV ≤ csL.getD (lastOff + j) 0) := by assumption
    have hct_bounds := hbounds t hhi
    have hct_get : csL[lastOff + t]'(by omega) = csL.getD (lastOff + t) 0 :=
      (List.getD_eq_getElem csL 0 (by omega)).symm
    have hct_lt_seen : csL[lastOff + t]'(by omega) < seenCL.length := hct_get ▸ hct_bounds.2
    have hct1 : 1 ≤ csL[lastOff + t]'(by omega) := hct_get ▸ hct_bounds.1
    sep_step; subst hc
    have hst_get : seenCL[csL[lastOff + t]'(by omega)]'hct_lt_seen =
        seenCL.getD (csL.getD (lastOff + t) 0) 0 := by
      rw [← hct_get, ← List.getD_eq_getElem seenCL 0 hct_lt_seen]
    sep_step; subst hs
    sep_step
    · have hs_pos : 0 < seenCL.getD (csL.getD (lastOff + t) 0) 0 := hst_get ▸ hcond
      sep_step
      · have hno_prev : ∀ j < t, seenCL.getD (csL.getD (lastOff + j) 0) 0 = 0 := hzero.mp hcond_1
        sep_step; subst hbest; sep_step
        · exact ⟨fun h => by omega, fun hall => by have := hall t (by omega); omega⟩
        · intro _
          refine ⟨⟨t, by omega, hct_get.symm, hct_get.symm ▸ hs_pos,
            by rw [List.getD_eq_getElem seenCL 0 hct_lt_seen]; omega⟩,
            fun j hj hsj => ?_⟩
          by_cases hjt : j < t
          · have := hno_prev j hjt; omega
          · have hjeq : j = t := by omega
            subst hjeq; rw [hct_get]
      · have hbv_pos : 0 < bestV := by omega
        obtain ⟨⟨j0, hj0, hj0c, hj0s, hj0r⟩, hmin_prev⟩ := hpos hbv_pos
        sep_step
        · sep_step; subst hbest; sep_step
          · exact ⟨fun h => by omega, fun hall => by have := hall t (by omega); omega⟩
          · intro _
            refine ⟨⟨t, by omega, hct_get.symm, hct_get.symm ▸ hs_pos,
            by rw [List.getD_eq_getElem seenCL 0 hct_lt_seen]; omega⟩,
              fun j hj hsj => ?_⟩
            by_cases hjt : j < t
            · have := hmin_prev j hjt hsj; omega
            · have hjeq : j = t := by omega
              subst hjeq; rw [hct_get]
        · sep_step
          · exact ⟨fun h => by omega, fun hall => by have := hall t (by omega); omega⟩
          · intro _
            refine ⟨⟨j0, by omega, hj0c, hj0s, hj0r⟩, fun j hj hsj => ?_⟩
            by_cases hjt : j < t
            · exact hmin_prev j hjt hsj
            · have hjeq : j = t := by omega
              subst hjeq; rw [← hct_get]; omega
    · have hs0 : seenCL.getD (csL.getD (lastOff + t) 0) 0 = 0 := by rw [← hst_get]; omega
      sep_step
      · constructor
        · intro h0 j hj
          by_cases hjt : j < t
          · exact hzero.mp h0 j hjt
          · have hjeq : j = t := by omega
            subst hjeq; exact hs0
        · intro hall; exact hzero.mpr fun j hj => hall j (by omega)
      · intro hpos'
        obtain ⟨⟨j0, hj0, hj0c, hj0s, hj0r⟩, hmin_prev⟩ := hpos hpos'
        refine ⟨⟨j0, by omega, hj0c, hj0s, hj0r⟩, fun j hj hsj => ?_⟩
        by_cases hjt : j < t
        · exact hmin_prev j hjt hsj
        · have hjeq : j = t := by omega
          subst hjeq; omega
  · sep_step; sep_step; sep_step

/-! ### `multiFindRepeatProg`: find `(multiVizingColor, multiVizingRepeatIndex)` and clean `seenColor` -/

/-- Mark initial leaf colors in `seenColor`, scan the last leaf's `mu` colors for the minimum
repeated color `c` and its leaf index `j` into `outBuf[0..1]`, clear `seenColor`, and return `c`. -/
wram_def multiFindRepeatProg (fMark fScan fClear : ℕ) (cBuf, km1, mu, seenColor, outBuf) {
  lastOff := fMark(cBuf, km1, mu, seenColor)
  best := fScan(cBuf, lastOff, mu, seenColor, outBuf)
  dummy := fClear(cBuf, lastOff, seenColor)
  return best
}

/-- Specification of `multiFindRepeatProg`. -/
def multiFindRepeatSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × List ℕ × ℕ × ℕ) where
  pre := fun (km1, mu, seenLen, csL, v0, v1) args =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cBuf, km1, mu, seenColor, outBuf] ∧
        0 < mu ∧ (km1 + 1) * mu ≤ csL.length ∧ km1 * mu < 2 ^ w ∧
        (∀ p < (km1 + 1) * mu, 1 ≤ csL.getD p 0 ∧ csL.getD p 0 < seenLen) ∧
        (∀ p₁ < km1 * mu, ∀ p₂ < km1 * mu, csL.getD p₁ 0 = csL.getD p₂ 0 → p₁ / mu = p₂ / mu)⌝ *
      Assn.list cBuf csL * Assn.free seenColor seenLen * (outBuf ↦ v0) * (outBuf + 1 ↦ v1)
  post := fun (km1, mu, seenLen, csL, _v0, _v1) args best =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ) (rep : ℕ),
      ⌜args = [cBuf, km1, mu, seenColor, outBuf] ∧
        (best = 0 ↔ ∀ t < mu, ∀ p < km1 * mu, csL.getD p 0 ≠ csL.getD (km1 * mu + t) 0) ∧
        (0 < best →
          (∃ t < mu, csL.getD (km1 * mu + t) 0 = best) ∧
          (∃ p < km1 * mu, csL.getD p 0 = best ∧ rep = p / mu) ∧
          (∀ t < mu, (∃ p < km1 * mu, csL.getD p 0 = csL.getD (km1 * mu + t) 0) →
            best ≤ csL.getD (km1 * mu + t) 0))⌝ *
      Assn.list cBuf csL * Assn.free seenColor seenLen * (outBuf ↦ best) * (outBuf + 1 ↦ rep)

theorem multiFindRepeatProg_meetsPriv {w : ℕ} {p : Program} {f fMark fScan fClear : ℕ}
    (hp : p.procs[f]? = some (multiFindRepeatProg fMark fScan fClear))
    (hMark : MeetsPriv w p fMark ((multiMarkInitColorsSpec w).withCost fun x _ => 55 * (x.1 * x.2.1) + 35))
    (hScan : MeetsPriv w p fScan (multiScanRepeatSpec.withCost fun x _ => 65 * x.2.1 + 45))
    (hClear : MeetsPriv w p fClear (clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25)) :
    MeetsPriv w p f ((multiFindRepeatSpec w).withCost fun x _ =>
      95 * (x.1 * x.2.1) + 70 * x.2.1 + 120) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hMark' := hMark isPriv
  have hScan' := hScan isPriv
  have hClear' := hClear isPriv
  sep_enter ⟨km1, mu, seenLen, csL, v0, v1⟩ with hmu_pos hcs_len hprod_w hbounds hdisj
  sep_words
  have hmul_eq : (km1 + 1) * mu = km1 * mu + mu := by rw [Nat.add_mul, Nat.one_mul]
  have hmul_le : km1 * mu + mu ≤ csL.length := by omega
  have hmark_lt : ∀ p < km1 * mu, csL.getD p 0 < seenLen := fun p hp => (hbounds p (by omega)).2
  sep_step from (km1, mu, seenLen, csL) with hseen_len hseen_iff hseen_val
  have hscan_bounds : ∀ t < mu, 1 ≤ csL.getD (km1 * mu + t) 0 ∧
      csL.getD (km1 * mu + t) 0 < seenCL.length := by
    intro t ht; rw [hseen_len]; exact hbounds (km1 * mu + t) (by omega)
  sep_step from (km1 * mu, mu, csL, seenCL, v0, v1) with hscan_zero hscan_pos
  have hclear_lt : ∀ i < km1 * mu, csL.getD i 0 < seenCL.length := fun i hi => by
    rw [hseen_len]; exact hmark_lt i hi
  have hclear_nz : ∀ col < seenCL.length, 0 < seenCL.getD col 0 →
      ∃ j < km1 * mu, csL.getD j 0 = col := fun col hcol hpos =>
    (hseen_iff col (by omega)).mp hpos
  sep_step from (csL, seenCL, km1 * mu)
  rw [hseen_len]
  sep_step
  · rw [hscan_zero]
    constructor
    · intro hall t ht p hp hEq
      have hc_lt : csL.getD (km1 * mu + t) 0 < seenLen := (hbounds (km1 * mu + t) (by omega)).2
      have hpos := (hseen_iff _ hc_lt).mpr ⟨p, hp, hEq⟩
      have := hall t ht
      omega
    · intro hall t ht
      by_contra hne0
      have hc_lt : csL.getD (km1 * mu + t) 0 < seenLen := (hbounds (km1 * mu + t) (by omega)).2
      obtain ⟨p, hp, hEq⟩ := (hseen_iff _ hc_lt).mp (by omega)
      exact hall t ht p hp hEq
  · intro hbp
    obtain ⟨⟨t0, ht0, ht0c, hsb_pos, hrep_eq⟩, hmin⟩ := hscan_pos hbp
    have hbest_lt : best < seenLen := by
      rw [← ht0c]; exact (hbounds (km1 * mu + t0) (by omega)).2
    obtain ⟨p0, hp0, hp0c⟩ := (hseen_iff best hbest_lt).mp hsb_pos
    have hval0 : seenCL.getD best 0 = p0 / mu + 1 := by
      rw [← hp0c]; exact hseen_val p0 hp0
    refine ⟨⟨t0, ht0, ht0c⟩, ⟨p0, hp0, hp0c, by omega⟩, fun t ht hex => ?_⟩
    obtain ⟨p, hp, hpc⟩ := hex
    have hct_lt : csL.getD (km1 * mu + t) 0 < seenLen := (hbounds (km1 * mu + t) (by omega)).2
    exact hmin t ht ((hseen_iff _ hct_lt).mpr ⟨p, hp, hpc⟩)

/-- Helper: under `MultiFanBufs` for a multigraph Vizing fan `F`, colors in the first `k - 1`
leaves never repeat across distinct leaves (`p₁ / mu = p₂ / mu`). -/
theorem multiFanBufs_init_div_eq {G : EdgeGraph ℕ ℕ} {κ mu : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} {vsL esL psL csL : List ℕ}
    (hF : G.IsMultiVizingFan κ mu χ F)
    (hBufs : MultiFanBufs F mu vsL esL psL csL) :
    ∀ p₁ < (F.leaves.length - 1) * mu, ∀ p₂ < (F.leaves.length - 1) * mu,
      csL.getD p₁ 0 = csL.getD p₂ 0 → p₁ / mu = p₂ / mu := by
  have hmu_pos : 0 < mu := hF.mu_pos
  intro p₁ hp₁ p₂ hp₂ heq
  have hi₁ : p₁ / mu + 1 < F.leaves.length := by
    have hlt := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp₁)
    have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    omega
  have hi₂ : p₂ / mu + 1 < F.leaves.length := by
    have hlt := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp₂)
    have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
    omega
  have hp₁_eq : p₁ / mu * mu + p₁ % mu = p₁ := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p₁ mu
  have hp₂_eq : p₂ / mu * mu + p₂ % mu = p₂ := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod p₂ mu
  have hmem₁ : csL.getD p₁ 0 ∈ (F.leaves[p₁ / mu]'(by omega)).colors := by
    have h := hBufs.cs_getD_mem (i := p₁ / mu) (by omega) (Nat.mod_lt p₁ hmu_pos)
    rwa [hp₁_eq] at h
  have hmem₂ : csL.getD p₁ 0 ∈ (F.leaves[p₂ / mu]'(by omega)).colors := by
    have h := hBufs.cs_getD_mem (i := p₂ / mu) (by omega) (Nat.mod_lt p₂ hmu_pos)
    rwa [hp₂_eq, ← heq] at h
  exact hF.init_index_unique hi₁ hi₂ hmem₁ hmem₂

/-- Bridge from `multiFindRepeatSpec`'s postcondition to `EdgeGraph.multiVizingColor` and
`EdgeGraph.multiVizingRepeatIndex` on a non-trivial multigraph Vizing fan. -/
theorem multiFindRepeat_eq {G : EdgeGraph ℕ ℕ} {κ mu : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} {vsL esL psL csL : List ℕ} {best rep : ℕ}
    (hF : G.IsMultiVizingFan κ mu χ F)
    (hnt : ¬ F.IsTrivial G κ χ)
    (hBufs : MultiFanBufs F mu vsL esL psL csL)
    (hzero : best = 0 ↔ ∀ t < mu, ∀ p < (F.leaves.length - 1) * mu,
      csL.getD p 0 ≠ csL.getD ((F.leaves.length - 1) * mu + t) 0)
    (hpos : 0 < best →
      (∃ t < mu, csL.getD ((F.leaves.length - 1) * mu + t) 0 = best) ∧
      (∃ p < (F.leaves.length - 1) * mu, csL.getD p 0 = best ∧ rep = p / mu) ∧
      (∀ t < mu, (∃ p < (F.leaves.length - 1) * mu, csL.getD p 0 = csL.getD ((F.leaves.length - 1) * mu + t) 0) →
        best ≤ csL.getD ((F.leaves.length - 1) * mu + t) 0)) :
    best = G.multiVizingColor κ χ F ∧
    rep = G.multiVizingRepeatIndex κ χ F ∧
    rep + 1 < F.leaves.length := by
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hkm1_lt : F.leaves.length - 1 < F.leaves.length := by omega
  have hmu_pos : 0 < mu := hF.mu_pos
  have hlast_eq : F.lastColors = (F.leaves[F.leaves.length - 1]'hkm1_lt).colors :=
    MultiVizingFan.lastColors_eq_getElem hF.nonempty
  obtain ⟨c₀, hc₀_last, j₀, hj₀, hc₀_j₀, _⟩ := hF.exists_unique_repeat hnt
  have hne : (F.lastColors ∩ F.initColorsUnion).Nonempty :=
    ⟨c₀, Finset.mem_inter.mpr ⟨hc₀_last, MultiVizingFan.mem_initColorsUnion.mpr ⟨j₀, hj₀, hc₀_j₀⟩⟩⟩
  have hbp : 0 < best := by
    by_contra hle0
    have h0 : best = 0 := by omega
    obtain ⟨t₀, ht₀, ht₀c⟩ := hBufs.mem_colors_exists_getD hkm1_lt (hlast_eq ▸ hc₀_last)
    obtain ⟨s₀, hs₀, hs₀c⟩ := hBufs.mem_colors_exists_getD (by omega) hc₀_j₀
    have hp_lt : j₀ * mu + s₀ < (F.leaves.length - 1) * mu := by
      have h1 : (j₀ + 1) * mu ≤ (F.leaves.length - 1) * mu := Nat.mul_le_mul_right mu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    exact hzero.mp h0 t₀ ht₀ (j₀ * mu + s₀) hp_lt (hs₀c.trans ht₀c.symm)
  obtain ⟨⟨t1, ht1, ht1c⟩, ⟨p1, hp1, hp1c, hrep_eq⟩, hmin⟩ := hpos hbp
  have hrep_lt : rep + 1 < F.leaves.length := by
    have hlt := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp1)
    omega
  have hp1_eq : rep * mu + p1 % mu = p1 := by
    rw [hrep_eq, Nat.mul_comm]; exact Nat.div_add_mod p1 mu
  have hbest_in_rep : best ∈ (F.leaves[rep]'(by omega)).colors := by
    have h := hBufs.cs_getD_mem (i := rep) (by omega) (Nat.mod_lt p1 hmu_pos)
    rwa [hp1_eq, hp1c] at h
  have hbest_mem : best ∈ F.lastColors ∩ F.initColorsUnion := by
    refine Finset.mem_inter.mpr ⟨?_, MultiVizingFan.mem_initColorsUnion.mpr ⟨rep, hrep_lt, hbest_in_rep⟩⟩
    rw [hlast_eq, ← ht1c]
    exact hBufs.cs_getD_mem hkm1_lt ht1
  have hbest_le : ∀ c ∈ F.lastColors ∩ F.initColorsUnion, best ≤ c := by
    intro c hc
    rw [Finset.mem_inter, hlast_eq] at hc
    obtain ⟨t, ht, hct⟩ := hBufs.mem_colors_exists_getD hkm1_lt hc.1
    obtain ⟨i, hi, hci⟩ := MultiVizingFan.mem_initColorsUnion.mp hc.2
    obtain ⟨s, hs, hcs⟩ := hBufs.mem_colors_exists_getD (by omega) hci
    have hp_lt : i * mu + s < (F.leaves.length - 1) * mu := by
      have h1 : (i + 1) * mu ≤ (F.leaves.length - 1) * mu := Nat.mul_le_mul_right mu (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [← hct]
    exact hmin t ht ⟨i * mu + s, hp_lt, hcs.trans hct.symm⟩
  have hbest_eq : best = G.multiVizingColor κ χ F := by
    have hmin_eq : (F.lastColors ∩ F.initColorsUnion).min' hne = best :=
      le_antisymm (Finset.min'_le _ _ hbest_mem) (Finset.le_min' _ _ _ hbest_le)
    unfold EdgeGraph.multiVizingColor
    have htriv_false : ¬ (F.lastColors ∩ G.miss κ χ F.center).Nonempty := hnt
    simp only [htriv_false, ↓reduceDIte, hne]
    exact hmin_eq.symm
  obtain ⟨hidx_lt, hidx_mem⟩ := EdgeGraph.multiVizingRepeatIndex_spec hF hnt
  have hrep_eq_idx : rep = G.multiVizingRepeatIndex κ χ F :=
    hF.init_index_unique hrep_lt hidx_lt hbest_in_rep (hbest_eq ▸ hidx_mem)
  exact ⟨hbest_eq, hrep_eq_idx, hrep_lt⟩

end Vizing.FanProg
