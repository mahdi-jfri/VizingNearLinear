module

public import Vizing.FanProg.MultiFanBasic
public import Vizing.DS9.ColoringOps
public import WordRAM.Syntax

/-!
# Shared helper procedures for multigraph Vizing fan construction (Lemmas A.3 & A.5)

Small single-purpose procedures reused by both `multiVizingFanProg` (`MultiFanProg.lean`) and
`uAvoidingMultiVizingFanProg` (`MultiUAvoidFanProg.lean`):

* `multiCheckLeafColorsProg`: checks whether any of the `mu` colors at `cBuf[off .. off + mu - 1]`
  is already marked in `seenColor` or missing at center `u` (`OMeets`, `115 * mu + 35` steps).
* `multiEnqueueColorsProg`: marks the `mu` colors at `cBuf[off .. off + mu - 1]` in `seenColor`
  and appends `(c, leafIdx)` to the worklist `(qCol, qPar)` (`MeetsPriv`, `65 * mu + 35` steps).
* `multiFanCleanupProg`: zeroes `seenVertex[vBuf[0..k-1]]`, `seenColor[qCol[0..qTail-1]]`,
  `qCol[0..qTail-1]`, and `qPar[0..qTail-1]`, returning all four scratch arrays as `Assn.free`
  (`MeetsPriv`, `35 * k + 50 * qTail + 45` steps).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `multiCheckLeafColorsProg`: test stopping condition on `mu` leaf colors -/

/-- Check whether any of `cBuf[off .. off + mu - 1]` has `seenColor[c] > 0` or is missing at `u`
(`fEdgeOfColor(cH, u, c) == 0`). Returns `1` if so, `0` otherwise. -/
wram_def multiCheckLeafColorsProg (fEdgeOfColor : ℕ) (cH, u, cBuf, off, mu, seenColor) {
  hit := 0
  for t in 0 .. mu {
    if hit == 0 {
      c := mem[cBuf + off + t]
      s := mem[seenColor + c]
      if 0 < s {
        hit := 1
      } else {
        r := fEdgeOfColor(cH, u, c)
        if r == 0 {
          hit := 1
        }
      }
    }
  }
  return hit
}

/-- Specification of `multiCheckLeafColorsProg`. -/
def multiCheckLeafColorsSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, u, off, mu, csL, seenCL) args ds =>
    ⨆ (cH : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, u, cBuf, off, mu, seenColor] ∧
        u < cCfg.n ∧ off + mu ≤ csL.length ∧ seenCL.length = cCfg.κ + 1 ∧
        (∀ t < mu, 1 ≤ csL.getD (off + t) 0 ∧ csL.getD (off + t) 0 ≤ cCfg.κ)⌝ *
      coloringDS w cH cCfg G χ ds * Assn.list cBuf csL * Assn.list seenColor seenCL
  post := fun (cCfg, G, χ, u, off, mu, csL, seenCL) args ds hit ds' =>
    ⨆ (cH : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, u, cBuf, off, mu, seenColor] ∧ ds' = ds ∧ hit ≤ 1 ∧
        (hit = 1 ↔ ∃ t < mu,
          0 < seenCL.getD (csL.getD (off + t) 0) 0 ∨
          csL.getD (off + t) 0 ∈ G.miss cCfg.κ χ u)⌝ *
      coloringDS w cH cCfg G χ ds * Assn.list cBuf csL * Assn.list seenColor seenCL

theorem multiCheckLeafColorsProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiCheckLeafColorsProg fEdgeOfColor))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiCheckLeafColorsSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, u, off, mu, csL, seenCL⟩ with hu hoff hseen_len hbounds
  sep_words
  have hW : ColoringWordOk w cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_step
  sep_for (fun t (st : ℕ × ℕ × ℕ × ℕ) =>
    let hitV := st.1; let cV := st.2.1; let sV := st.2.2.1; let rV := st.2.2.2
    ⟨[cH, u, cBuf, off, mu, seenColor, hitV, t, cV, sV, rV],
      ds,
      t ≤ mu ∧ hitV ≤ 1 ∧
        (hitV = 1 ↔ ∃ j < t,
          0 < seenCL.getD (csL.getD (off + j) 0) 0 ∨
          csL.getD (off + j) 0 ∈ G.miss cCfg.κ χ u),
      100 * (mu - t) + 15,
      [coloringDS w cH cCfg G χ ds, Assn.list cBuf csL, Assn.list seenColor seenCL]⟩)
    with ⟨hitV, cV, sV, rV⟩
  · have hhit_le : hitV ≤ 1 := by assumption
    have hhit_iff : hitV = 1 ↔ ∃ j < t,
        0 < seenCL.getD (csL.getD (off + j) 0) 0 ∨
        csL.getD (off + j) 0 ∈ G.miss cCfg.κ χ u := by assumption
    sep_step
    · have hno_prev : ¬ ∃ j < t,
          0 < seenCL.getD (csL.getD (off + j) 0) 0 ∨
          csL.getD (off + j) 0 ∈ G.miss cCfg.κ χ u := fun h => by
        have := hhit_iff.mpr h; omega
      have hct_bounds := hbounds t hhi
      have hct_get : csL[off + t]'(by omega) = csL.getD (off + t) 0 :=
        (List.getD_eq_getElem csL 0 (by omega)).symm
      have hct_lt_seen : csL[off + t]'(by omega) < seenCL.length := by rw [hct_get, hseen_len]; omega
      sep_step; subst hc
      have hst_get : seenCL[csL[off + t]'(by omega)]'hct_lt_seen =
          seenCL.getD (csL.getD (off + t) 0) 0 := by
        rw [← hct_get, ← List.getD_eq_getElem seenCL 0 hct_lt_seen]
      sep_step; subst hs
      sep_step
      · sep_step
        exact ⟨fun _ => ⟨t, by omega, Or.inl (hst_get ▸ hcond_1)⟩, fun _ => rfl⟩
      · have hs0 : ¬ 0 < seenCL.getD (csL.getD (off + t) 0) 0 := by rw [← hst_get]; omega
        have hct1 : 1 ≤ csL[off + t]'(by omega) := hct_get ▸ hct_bounds.1
        have hct2 : csL[off + t]'(by omega) ≤ cCfg.κ := hct_get ▸ hct_bounds.2
        sep_step from (cCfg, G, χ) with hr0 hrsome
        sep_step
        · have hmiss_t : csL.getD (off + t) 0 ∈ G.miss cCfg.κ χ u := hct_get ▸ hr0.mp hcond_2
          sep_step
          exact ⟨fun _ => ⟨t, by omega, Or.inr hmiss_t⟩, fun _ => rfl⟩
        · have hnot_miss : csL.getD (off + t) 0 ∉ G.miss cCfg.κ χ u := fun hm =>
            hcond_2 (hr0.mpr (hct_get ▸ hm))
          sep_step
          constructor
          · intro h; omega
          · rintro ⟨j, hj, hjor⟩
            by_cases hjt : j < t
            · exact absurd ⟨j, hjt, hjor⟩ hno_prev
            · have hjeq : j = t := by omega
              subst hjeq
              exact (hjor.elim hs0 hnot_miss).elim
    · have hhit1 : hitV = 1 := by omega
      sep_step
      constructor
      · intro _; obtain ⟨j, hj, hjor⟩ := hhit_iff.mp hhit1; exact ⟨j, by omega, hjor⟩
      · intro _; exact hhit1
  · sep_run

/-! ### `multiEnqueueColorsProg`: mark `mu` colors in `seenColor` and push to `(qCol, qPar)` -/

/-- Mark `seenColor[c] := 1` and push `(c, leafIdx)` to `(qCol, qPar)` for each of the
`mu` colors at `cBuf[off .. off + mu - 1]`. Returns `qTail + mu`. -/
wram_def multiEnqueueColorsProg (cBuf, off, mu, leafIdx, seenColor, qCol, qPar, qTail) {
  for t in 0 .. mu {
    c := mem[cBuf + off + t]
    mem[seenColor + c] := 1
    mem[qCol + qTail + t] := c
    mem[qPar + qTail + t] := leafIdx
  }
  res := qTail + mu
  return res
}

/-- Specification of `multiEnqueueColorsProg`. -/
def multiEnqueueColorsSpec (w : ℕ) :
    Spec (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (off, mu, leafIdx, qTail, qCap, csL, seenCL, qColUsed, qParUsed) args =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ),
      ⌜args = [cBuf, off, mu, leafIdx, seenColor, qCol, qPar, qTail] ∧
        off + mu ≤ csL.length ∧
        qColUsed.length = qTail ∧ qParUsed.length = qTail ∧
        qTail + mu ≤ qCap ∧ qTail + mu < 2 ^ w ∧
        (∀ t < mu, csL.getD (off + t) 0 < seenCL.length)⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenCL *
      Assn.list qCol (qColUsed ++ List.replicate (qCap - qTail) 0) *
      Assn.list qPar (qParUsed ++ List.replicate (qCap - qTail) 0)
  post := fun (off, mu, leafIdx, qTail, qCap, csL, seenCL, qColUsed, qParUsed) args r =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (seenCL' : List ℕ),
      let outL := (csL.drop off).take mu
      ⌜args = [cBuf, off, mu, leafIdx, seenColor, qCol, qPar, qTail] ∧
        r = qTail + mu ∧
        seenCL'.length = seenCL.length ∧
        (∀ col < seenCL.length, 0 < seenCL'.getD col 0 ↔
          (0 < seenCL.getD col 0 ∨ col ∈ outL))⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenCL' *
      Assn.list qCol ((qColUsed ++ outL) ++ List.replicate (qCap - (qTail + mu)) 0) *
      Assn.list qPar ((qParUsed ++ List.replicate mu leafIdx) ++ List.replicate (qCap - (qTail + mu)) 0)

private theorem take_drop_succ_append {csL : List ℕ} {off t : ℕ} (ht : off + t < csL.length) :
    (csL.drop off).take t ++ [csL[off + t]'ht] = (csL.drop off).take (t + 1) := by
  have ht' : t < (csL.drop off).length := by simp; omega
  rw [List.take_succ_eq_append_getElem ht', List.getElem_drop]

theorem multiEnqueueColorsProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some multiEnqueueColorsProg) :
    MeetsPriv w p f ((multiEnqueueColorsSpec w).withCost fun x _ => 65 * x.2.1 + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨off, mu, leafIdx, qTail, qCap, csL, seenCL, qColUsed, qParUsed⟩ with
    hoff hqCol_len hqPar_len hqCap hqTail_w hcs_lt
  sep_words
  have h0_col : qColUsed ++ List.replicate (qCap - qTail) 0 =
      (qColUsed ++ (csL.drop off).take 0) ++ List.replicate (qCap - (qTail + 0)) 0 := by simp
  have h0_par : qParUsed ++ List.replicate (qCap - qTail) 0 =
      (qParUsed ++ List.replicate 0 leafIdx) ++ List.replicate (qCap - (qTail + 0)) 0 := by simp
  rw [h0_col, h0_par]
  sep_for (fun t (st : List ℕ × ℕ) =>
    let curSeen := st.1; let cV := st.2
    ⟨[cBuf, off, mu, leafIdx, seenColor, qCol, qPar, qTail, t, cV, 0],
      (),
      t ≤ mu ∧ curSeen.length = seenCL.length ∧
        (∀ col < seenCL.length, 0 < curSeen.getD col 0 ↔
          (0 < seenCL.getD col 0 ∨ col ∈ (csL.drop off).take t)),
      50 * (mu - t) + 15,
      [Assn.list cBuf csL, Assn.list seenColor curSeen,
        Assn.list qCol ((qColUsed ++ (csL.drop off).take t) ++ List.replicate (qCap - (qTail + t)) 0),
        Assn.list qPar ((qParUsed ++ List.replicate t leafIdx) ++ List.replicate (qCap - (qTail + t)) 0)]⟩)
    with ⟨curSeen, cV⟩
  · have hcur_len : curSeen.length = seenCL.length := by assumption
    have hcur_iff : ∀ col < seenCL.length, 0 < curSeen.getD col 0 ↔
        (0 < seenCL.getD col 0 ∨ col ∈ (csL.drop off).take t) := by assumption
    have hct_lt : csL[off + t]'(by omega) < seenCL.length := by
      have := hcs_lt t hhi
      rwa [List.getD_eq_getElem csL 0 (by omega)] at this
    have hlen_col : (qColUsed ++ (csL.drop off).take t).length = qTail + t := by
      simp [hqCol_len]; omega
    have hlen_par : (qParUsed ++ List.replicate t leafIdx).length = qTail + t := by
      simp [hqPar_len]
    have hset_col :
        ((qColUsed ++ (csL.drop off).take t) ++ List.replicate (qCap - (qTail + t)) 0).set
          (qTail + t) (csL[off + t]'(by omega)) =
        (qColUsed ++ (csL.drop off).take (t + 1)) ++ List.replicate (qCap - (qTail + (t + 1))) 0 := by
      have h := set_append_replicate (xs := qColUsed ++ (csL.drop off).take t) (cap := qCap)
        (v := csL[off + t]'(by omega)) (by rw [hlen_col]; omega)
      rw [hlen_col] at h
      rw [h, ← take_drop_succ_append (by omega), Nat.add_assoc]; simp [List.append_assoc]
    have hset_par :
        ((qParUsed ++ List.replicate t leafIdx) ++ List.replicate (qCap - (qTail + t)) 0).set
          (qTail + t) leafIdx =
        (qParUsed ++ List.replicate (t + 1) leafIdx) ++ List.replicate (qCap - (qTail + (t + 1))) 0 := by
      have h := set_append_replicate (xs := qParUsed ++ List.replicate t leafIdx) (cap := qCap)
        (v := leafIdx) (by rw [hlen_par]; omega)
      rw [hlen_par] at h
      rw [h, List.replicate_succ', Nat.add_assoc]; simp [List.append_assoc]
    have hseen_next : ∀ col < seenCL.length,
        0 < (curSeen.set (csL[off + t]'(by omega)) 1).getD col 0 ↔
          (0 < seenCL.getD col 0 ∨ col ∈ (csL.drop off).take (t + 1)) := by
      intro col hcol
      rw [← take_drop_succ_append (by omega), List.mem_append, List.mem_singleton]
      have hcol_lt : col < curSeen.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; exact hcol_lt)]
      by_cases hcc : col = csL[off + t]'(by omega)
      · simp only [hcc, List.getElem_set_self, Nat.zero_lt_one, or_true]
      · rw [List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem curSeen 0 hcol_lt,
          hcur_iff col hcol]
        simp [hcc]
    sep_step; subst hc
    sep_step
    sep_step
    sep_step
  · sep_run

/-! ### `multiFanCleanupProg`: zero `seenVertex`, `seenColor`, `qCol`, and `qPar` -/

/-- Zero `seenVertex[vBuf[0..k-1]]`, `seenColor[qCol[0..qTail-1]]`, `qCol[0..qTail-1]`, and
`qPar[0..qTail-1]`, returning all four scratch arrays as `Assn.free`. -/
wram_def multiFanCleanupProg (vBuf, k, seenVertex, qCol, qPar, qTail, seenColor) {
  for i in 0 .. k {
    vi := mem[vBuf + i]
    mem[seenVertex + vi] := 0
  }
  for j in 0 .. qTail {
    cj := mem[qCol + j]
    mem[seenColor + cj] := 0
    mem[qCol + j] := 0
    mem[qPar + j] := 0
  }
  return 0
}

/-- Specification of `multiFanCleanupProg`. -/
def multiFanCleanupSpec :
    Spec (List ℕ × ℕ × List ℕ × List ℕ × List ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (vsL, k, seenVL, qColUsed, qParUsed, qTail, qCap, seenCL) args =>
    ⨆ (vBuf : ℕ) (seenVertex : ℕ) (qCol : ℕ) (qPar : ℕ) (seenColor : ℕ),
      ⌜args = [vBuf, k, seenVertex, qCol, qPar, qTail, seenColor] ∧
        k ≤ vsL.length ∧
        qColUsed.length = qTail ∧ qParUsed.length = qTail ∧ qTail ≤ qCap ∧
        (∀ i < k, vsL.getD i 0 < seenVL.length) ∧
        (∀ x < seenVL.length, 0 < seenVL.getD x 0 → ∃ i < k, vsL.getD i 0 = x) ∧
        (∀ j < qTail, qColUsed.getD j 0 < seenCL.length) ∧
        (∀ c < seenCL.length, 0 < seenCL.getD c 0 → ∃ j < qTail, qColUsed.getD j 0 = c)⌝ *
      Assn.list vBuf vsL * Assn.list seenVertex seenVL *
      Assn.list qCol (qColUsed ++ List.replicate (qCap - qTail) 0) *
      Assn.list qPar (qParUsed ++ List.replicate (qCap - qTail) 0) *
      Assn.list seenColor seenCL
  post := fun (vsL, k, seenVL, _, _, qTail, qCap, seenCL) args r =>
    ⨆ (vBuf : ℕ) (seenVertex : ℕ) (qCol : ℕ) (qPar : ℕ) (seenColor : ℕ),
      ⌜args = [vBuf, k, seenVertex, qCol, qPar, qTail, seenColor] ∧ r = 0⌝ *
      Assn.list vBuf vsL * Assn.free seenVertex seenVL.length *
      Assn.free qCol qCap * Assn.free qPar qCap * Assn.free seenColor seenCL.length

private theorem replicate_eq_of_all_zero_m {xs : List ℕ} {n : ℕ}
    (hlen : xs.length = n) (hzero : ∀ i < n, xs.getD i 0 = 0) :
    xs = List.replicate n 0 := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  rw [List.getElem_replicate]
  have h := hzero i (by simpa [hlen] using hi1)
  rwa [List.getD_eq_getElem xs 0 hi1] at h

theorem multiFanCleanupProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some multiFanCleanupProg) :
    MeetsPriv w p f (multiFanCleanupSpec.withCost fun x _ =>
      35 * x.2.1 + 55 * x.2.2.2.2.2.1 + 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨vsL, k, seenVL, qColUsed, qParUsed, qTail, qCap, seenCL⟩ with
    hk_le hqCol_len hqPar_len hqCap hvs_lt hseenV_nz hqCol_lt hseenC_nz
  sep_words
  sep_for (fun i (st : List ℕ × ℕ) =>
    ⟨[vBuf, k, seenVertex, qCol, qPar, qTail, seenColor, i, st.2, 0, 0],
      (),
      i ≤ k ∧ st.1.length = seenVL.length ∧
        (∀ x < seenVL.length, 0 < st.1.getD x 0 → ∃ r, i ≤ r ∧ r < k ∧ vsL.getD r 0 = x),
      25 * (k - i) + 55 * qTail + 30,
      [Assn.list vBuf vsL, Assn.list seenVertex st.1,
        Assn.list qCol (qColUsed ++ List.replicate (qCap - qTail) 0),
        Assn.list qPar (qParUsed ++ List.replicate (qCap - qTail) 0),
        Assn.list seenColor seenCL]⟩)
    with ⟨curSeenV, viTmp⟩
  · have hcurV_len : curSeenV.length = seenVL.length := by assumption
    have hcurV_nz : ∀ x < seenVL.length, 0 < curSeenV.getD x 0 →
        ∃ r, i ≤ r ∧ r < k ∧ vsL.getD r 0 = x := by assumption
    have hvi_lt : vsL[i]'(by omega) < seenVL.length := by
      have := hvs_lt i hhi; rwa [List.getD_eq_getElem vsL 0 (by omega)] at this
    sep_step; sep_step
    intro x hx hpos
    have hx_lt : x < curSeenV.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp; exact hx_lt)] at hpos
    by_cases hxv : x = vsL[i]'(by omega)
    · simp only [hxv, List.getElem_set_self] at hpos; omega
    · rw [List.getElem_set_ne (Ne.symm hxv), ← List.getD_eq_getElem curSeenV 0 hx_lt] at hpos
      obtain ⟨r, hir, hrk, hrv⟩ := hcurV_nz x hx hpos
      have hrne : r ≠ i := by
        intro heq; subst heq; rw [List.getD_eq_getElem vsL 0 (by omega)] at hrv; exact hxv hrv.symm
      exact ⟨r, by omega, hrk, hrv⟩
  · have hcurV_len : curSeenV.length = seenVL.length := by assumption
    have hcurV_nz : ∀ x < seenVL.length, 0 < curSeenV.getD x 0 →
        ∃ r, k ≤ r ∧ r < k ∧ vsL.getD r 0 = x := by assumption
    have hseenV_zero : curSeenV = List.replicate seenVL.length 0 := by
      refine replicate_eq_of_all_zero_m hcurV_len fun x hx => ?_
      by_contra hne0; obtain ⟨r, hr1, hr2, _⟩ := hcurV_nz x hx (by omega); omega
    rw [hseenV_zero]
    have h0_qc : qColUsed ++ List.replicate (qCap - qTail) 0 =
        List.replicate 0 0 ++ qColUsed.drop 0 ++ List.replicate (qCap - qTail) 0 := by simp
    have h0_qp : qParUsed ++ List.replicate (qCap - qTail) 0 =
        List.replicate 0 0 ++ qParUsed.drop 0 ++ List.replicate (qCap - qTail) 0 := by simp
    rw [h0_qc, h0_qp]
    sep_for (fun j (st : List ℕ × ℕ) =>
      ⟨[vBuf, k, seenVertex, qCol, qPar, qTail, seenColor, k, viTmp, j, st.2],
        (),
        j ≤ qTail ∧ st.1.length = seenCL.length ∧
          (∀ c < seenCL.length, 0 < st.1.getD c 0 → ∃ r, j ≤ r ∧ r < qTail ∧ qColUsed.getD r 0 = c),
        45 * (qTail - j) + 12,
        [Assn.list vBuf vsL, Assn.list seenVertex (List.replicate seenVL.length 0),
          Assn.list qCol (List.replicate j 0 ++ qColUsed.drop j ++ List.replicate (qCap - qTail) 0),
          Assn.list qPar (List.replicate j 0 ++ qParUsed.drop j ++ List.replicate (qCap - qTail) 0),
          Assn.list seenColor st.1]⟩)
      with ⟨curSeenC, cjTmp⟩
    · have hcurC_len : curSeenC.length = seenCL.length := by assumption
      have hcurC_nz : ∀ c < seenCL.length, 0 < curSeenC.getD c 0 →
          ∃ r, j ≤ r ∧ r < qTail ∧ qColUsed.getD r 0 = c := by assumption
      have hqc_get : (List.replicate j 0 ++ qColUsed.drop j ++ List.replicate (qCap - qTail) 0)[j]'(by
          simp [hqCol_len]; omega) = qColUsed[j]'(by omega) := by
        rw [List.getElem_append_left (by simp [hqCol_len]; omega),
          List.getElem_append_right (by simp)]
        simp
      have hcj_lt : qColUsed[j]'(by omega) < seenCL.length := by
        have := hqCol_lt j hhi; rwa [List.getD_eq_getElem qColUsed 0 (by omega)] at this
      have hqc_next := set_zero_prefix_replicate (xs := qColUsed) (cap := qCap) (i := j) (by omega)
      have hqp_next := set_zero_prefix_replicate (xs := qParUsed) (cap := qCap) (i := j) (by omega)
      rw [hqCol_len] at hqc_next
      rw [hqPar_len] at hqp_next
      sep_step; rw [hqc_get] at hcj; subst hcj
      sep_step; sep_step; sep_step
      intro c hc hpos
      have hc_lt : c < curSeenC.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; exact hc_lt)] at hpos
      by_cases hcc : c = qColUsed[j]'(by omega)
      · simp only [hcc, List.getElem_set_self] at hpos; omega
      · rw [List.getElem_set_ne (Ne.symm hcc), ← List.getD_eq_getElem curSeenC 0 hc_lt] at hpos
        obtain ⟨r, hjr, hrq, hrc⟩ := hcurC_nz c hc hpos
        have hrne : r ≠ j := by
          intro heq; subst heq; rw [List.getD_eq_getElem qColUsed 0 (by omega)] at hrc; exact hcc hrc.symm
        exact ⟨r, by omega, hrq, hrc⟩
    · have hcurC_len : curSeenC.length = seenCL.length := by assumption
      have hcurC_nz : ∀ c < seenCL.length, 0 < curSeenC.getD c 0 →
          ∃ r, qTail ≤ r ∧ r < qTail ∧ qColUsed.getD r 0 = c := by assumption
      have hseenC_zero : curSeenC = List.replicate seenCL.length 0 := by
        refine replicate_eq_of_all_zero_m hcurC_len fun c hc => ?_
        by_contra hne0; obtain ⟨r, hr1, hr2, _⟩ := hcurC_nz c hc (by omega); omega
      have hqc_fin : List.replicate qTail 0 ++ qColUsed.drop qTail ++ List.replicate (qCap - qTail) 0 =
          List.replicate qCap 0 := by
        rw [List.drop_eq_nil_of_le (by omega), List.append_nil, ← List.replicate_add]
        congr 1; omega
      have hqp_fin : List.replicate qTail 0 ++ qParUsed.drop qTail ++ List.replicate (qCap - qTail) 0 =
          List.replicate qCap 0 := by
        rw [List.drop_eq_nil_of_le (by omega), List.append_nil, ← List.replicate_add]
        congr 1; omega
      rw [hseenC_zero, hqc_fin, hqp_fin]
      unfold Assn.free
      sep_step
    · intro c hc hpos
      obtain ⟨r, hrq, hrc⟩ := hseenC_nz c hc hpos
      exact ⟨r, Nat.zero_le r, hrq, hrc⟩
  · intro x hx hpos
    obtain ⟨r, hrk, hrv⟩ := hseenV_nz x hx hpos
    exact ⟨r, Nat.zero_le r, hrk, hrv⟩

end Vizing.FanProg
