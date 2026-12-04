module

public import Vizing.FanProg.UBasic
public import Vizing.DS9.UCompOps
public import WordRAM.Syntax

/-!
# `U`-avoiding Vizing fan construction (`uAvoidingVizingFanProg`, Lemma 5.8)

Implements and verifies Lemma 5.8 (`prelim.tex` lines 225–234; `EdgeGraph.uAvoidingVizingFan` in
`Vizing/Coloring/UAvoid.lean`) on `(ColoringDS, UCompDS)`:

* `clearSeenColorsProg`: zeroes the `k` color entries recorded in `seenColor` (`MeetsPriv`,
  `25 * k + 20` steps).
* `uAvoidingVizingFanProg`: Algorithm 2 (`vizingFan`) with `uMissingColor` (`Missing-Color_U`)
  in place of `colMissing`, writing the leaf vertices, edges, and colors into `vBuf, eBuf, cBuf`
  and returning the fan length `k` (`OMeets` under `rdictOracle`, `400 * G.deg u + 320` steps).
* `lemma_5_8_prog`: Lemma 5.8 packaged at `O(Δ)` oracle time for any degree upper bound `Δ`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### `clearSeenColorsProg`: zero recorded entries in `seenColor` -/

/-- Zero `seenColor[cBuf[i]]` for `i = 0, …, k - 1`. -/
wram_def clearSeenColorsProg (cBuf, k, seenColor) {
  for i in 0 .. k {
    ci := mem[cBuf + i]
    mem[seenColor + ci] := 0
  }
  return 0
}

/-- Specification of `clearSeenColorsProg`: resets `seenColor` to `Assn.free seenColor seenL.length`
when every nonzero entry in `seenL` appears in `cBuf[0..k-1]`. -/
def clearSeenColorsSpec : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (csL, seenL, k) args =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cBuf, k, seenColor] ∧
        k ≤ csL.length ∧
        (∀ i < k, csL.getD i 0 < seenL.length) ∧
        (∀ col < seenL.length, 0 < seenL.getD col 0 → ∃ j < k, csL.getD j 0 = col)⌝ *
      Assn.list cBuf csL * Assn.list seenColor seenL
  post := fun (csL, seenL, k) args r =>
    ⨆ (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cBuf, k, seenColor] ∧ r = 0⌝ *
      Assn.list cBuf csL * Assn.free seenColor seenL.length

private theorem replicate_eq_of_all_zero_u {xs : List ℕ} {n : ℕ}
    (hlen : xs.length = n) (hzero : ∀ i < n, xs.getD i 0 = 0) :
    xs = List.replicate n 0 := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  rw [List.getElem_replicate]
  have h := hzero i (by simpa [hlen] using hi1)
  rwa [List.getD_eq_getElem xs 0 hi1] at h

theorem clearSeenColorsProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some clearSeenColorsProg) :
    MeetsPriv w p f (clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨csL, seenL, k⟩ with hk_le hcs_lt hseen_nz
  sep_words
  sep_for (fun i (st : List ℕ × ℕ) =>
    ⟨[cBuf, k, seenColor, i, st.2],
      (),
      i ≤ k ∧ st.1.length = seenL.length ∧
        (∀ col < seenL.length, 0 < st.1.getD col 0 →
          ∃ j, i ≤ j ∧ j < k ∧ csL.getD j 0 = col),
      25 * (k - i) + 10,
      [Assn.list cBuf csL, Assn.list seenColor st.1]⟩) with ⟨curSeen, ciTmp⟩
  · have hcur_len : curSeen.length = seenL.length := by assumption
    have hcur_nz : ∀ col < seenL.length, 0 < curSeen.getD col 0 →
        ∃ j, i ≤ j ∧ j < k ∧ csL.getD j 0 = col := by assumption
    have hci_lt : csL[i]'(by omega) < seenL.length := by
      have := hcs_lt i hhi
      rwa [List.getD_eq_getElem csL 0 (by omega)] at this
    sep_step
    sep_step
    intro col hcol hpos
    have hcol_lt : col < curSeen.length := by omega
    rw [List.getD_eq_getElem _ _ (by simp; exact hcol_lt)] at hpos
    by_cases hcc : col = csL[i]'(by omega)
    · simp only [hcc, List.getElem_set_self] at hpos; omega
    · rw [List.getElem_set_ne (Ne.symm hcc)] at hpos
      rw [← List.getD_eq_getElem curSeen 0 hcol_lt] at hpos
      obtain ⟨j, hij, hjk, hjc⟩ := hcur_nz col hcol hpos
      have hjne : j ≠ i := by
        intro heq; subst heq
        rw [List.getD_eq_getElem csL 0 (by omega)] at hjc
        exact hcc hjc.symm
      exact ⟨j, by omega, hjk, hjc⟩
  · have hcur_len : curSeen.length = seenL.length := by assumption
    have hcur_nz : ∀ col < seenL.length, 0 < curSeen.getD col 0 →
        ∃ j, k ≤ j ∧ j < k ∧ csL.getD j 0 = col := by assumption
    have hzero : curSeen = List.replicate seenL.length 0 := by
      refine replicate_eq_of_all_zero_u hcur_len fun col hcol => ?_
      by_contra hne0
      obtain ⟨j, hj1, hj2, _⟩ := hcur_nz col hcol (by omega)
      omega
    rw [hzero]
    unfold Assn.free
    sep_step
  · intro col hcol hpos
    obtain ⟨j, hjk, hjc⟩ := hseen_nz col hcol hpos
    exact ⟨j, Nat.zero_le j, hjk, hjc⟩

/-! ### `uAvoidingVizingFanProg`: Lemma 5.8 on `(ColoringDS, UCompDS)` -/

/-- **Lemma 5.8 (`uAvoidingVizingFan`, Section 5.3)** on `(ColoringDS, UCompDS)`: constructs a
`U`-avoiding Vizing fan of the u-edge `(u, v, e)` into `vBuf[0..k-1]`, `eBuf[0..k-1]`,
`cBuf[0..k-1]` using `uMissingColor` (`Missing-Color_U`), clearing `seenColor[0..κ]` via
`fClearSeen`, and returns the fan length `k`. -/
wram_def uAvoidingVizingFanProg (fUMissing fEdgeOfColor fOtherEnd fClearSeen : ℕ)
    (cH, uH, u, v, e, vBuf, eBuf, cBuf, seenColor) {
  c := fUMissing(uH, v)
  mem[vBuf] := v
  mem[eBuf] := e
  mem[cBuf] := c
  k := 1
  done := 0
  while done == 0 {
    s := mem[seenColor + c]
    if 0 < s {
      done := 1
    } else {
      r := fEdgeOfColor(cH, u, c)
      if r == 0 {
        done := 1
      } else {
        mem[seenColor + c] := k
        eNext := r - 1
        vNext := fOtherEnd(cH, eNext, u)
        cNext := fUMissing(uH, vNext)
        mem[vBuf + k] := vNext
        mem[eBuf + k] := eNext
        mem[cBuf + k] := cNext
        c := cNext
        k := k + 1
      }
    }
  }
  dummy := fClearSeen(cBuf, k, seenColor)
  return k
}

/-- Specification of `uAvoidingVizingFanProg` (Lemma 5.8): constructs
`F = (G.uAvoidingVizingFan cCfg.κ χ clr uEdge).1` for a valid `Missing-Color_U` function `clr`,
satisfying `G.IsUAvoiding cCfg.κ χ U F` and `IsVizingFanOfUEdge F uEdge`, leaving both
`coloringDS` and `uCompDS` unchanged and returning `seenColor` zeroed. -/
def uAvoidingVizingFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, cap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, vBuf, eBuf, cBuf, seenColor] ∧
        G.IsSimple ∧
        G.IsSeparable cCfg.κ χ U ∧
        UComponent.edge uEdge ∈ U ∧
        (∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ) ∧
        G.deg uEdge.center ≤ cap⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
      Assn.free seenColor (cCfg.κ + 1)
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, cap) args ds k ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ)
      (F : VizingFan ℕ ℕ) (clr : ℕ → ℕ),
      ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, vBuf, eBuf, cBuf, seenColor] ∧
        ds' = ds ∧
        (∀ x, G.IsMissingColorResult cCfg.κ χ U x (clr x)) ∧
        F = (G.uAvoidingVizingFan cCfg.κ χ clr uEdge).1 ∧
        G.IsUAvoiding cCfg.κ χ U F ∧
        EdgeGraph.IsVizingFanOfUEdge F uEdge ∧
        k = F.leaves.length ∧ k ≤ cap⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf (F.leafVertices ++ List.replicate (cap - k) 0) *
      Assn.list eBuf (F.leafEdges ++ List.replicate (cap - k) 0) *
      Assn.list cBuf (F.leafColors ++ List.replicate (cap - k) 0) *
      Assn.free seenColor (cCfg.κ + 1)

/-- Correctness and `O(deg(u) + 1)` oracle-time bound for `uAvoidingVizingFanProg` (Lemma 5.8). -/
theorem uAvoidingVizingFanProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUMissing fEdgeOfColor fOtherEnd fClearSeen : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uAvoidingVizingFanProg fUMissing fEdgeOfColor fOtherEnd fClearSeen))
    (isPriv : ℕ → Bool)
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hClear : OMeets (rdictOracle w dp isPriv) w p fClearSeen
      ((clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uAvoidingVizingFanSpec w).withCost fun x _ =>
        400 * x.2.2.1.deg x.2.2.2.2.2.2.1.center + 320) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, cap⟩ with hsimp hU heU hdeg hcap
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hκ_pos : 1 ≤ cCfg.κ := by assumption
  have he_valid : G.IsUEdge cCfg.κ χ uEdge := hU.1 (.edge uEdge) heU
  obtain ⟨he, hends, hnone, hα⟩ := he_valid
  set u := uEdge.center
  set v := uEdge.leaf
  set e := uEdge.edge
  sep_apply coloringDS_le_ends w cH cCfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n := by assumption
  have hu_lt : u < cCfg.n := hends_lt e he u (hends ▸ Sym2.mem_mk_left _ _)
  have hv_lt : v < cCfg.n := hends_lt e he v (hends ▸ Sym2.mem_mk_right _ _)
  have hu_act : u ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_left _ _) hu_lt
  have hv_act : v ∈ activeVerts G cCfg.n :=
    mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_right _ _) hv_lt
  have huv_ne : u ≠ v := G.ne_of_ends_eq he hends
  have hdeg_u_pos : 1 ≤ G.deg u := (mem_activeVerts.mp hu_act).2
  have hdeg_u_le_m : G.deg u ≤ cCfg.m := by
    calc G.deg u = (G.incident u).card := rfl
      _ ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = cCfg.m := by rw [hE, Finset.card_range]
  have hm_lt : cCfg.m < 2 ^ w := hW.m_lt
  have hκ_lt : cCfg.κ + 1 < 2 ^ w := hW.κ_lt
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hv_ne : ((cbarVSetState cCfg G χ U).S v).Nonempty :=
    cbarVSetState_nonempty_of_active hproper hU hv_act (hdeg v hv_act)
  -- Initial leaf: `c := fUMissing(uH, v)` and write `vBuf[0], eBuf[0], cBuf[0]`.
  sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hc0_cbar hc0_avoid hc0_lo hc0_hi
  have hc0_miss : c ∈ G.miss cCfg.κ χ v ∩ Finset.Icc 1 (cCfg.mode.cap cCfg.κ (G.deg v)) :=
    Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hc0_avoid).1, Finset.mem_Icc.mpr ⟨hc0_lo, hc0_hi⟩⟩
  unfold Assn.free
  have hcap_pos : 0 < cap := by omega
  sep_step; sep_step; sep_step
  sep_step; sep_step
  have hv0_eq : (List.replicate cap 0).set 0 v =
      ([FanLeaf.mk v e c].map (·.vertex)) ++ List.replicate (cap - 1) 0 := by
    simpa using set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := v) hcap_pos
  have he0_eq : (List.replicate cap 0).set 0 e =
      ([FanLeaf.mk v e c].map (·.edge)) ++ List.replicate (cap - 1) 0 := by
    simpa using set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := e) hcap_pos
  have hc0_eq : (List.replicate cap 0).set 0 c =
      ([FanLeaf.mk v e c].map (·.color)) ++ List.replicate (cap - 1) 0 := by
    simpa using set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := c) hcap_pos
  rw [hv0_eq, he0_eq, hc0_eq]
  have hinit_inv : UFanBuildInv cCfg G χ U u v e [⟨v, e, c⟩] (List.replicate (cCfg.κ + 1) 0) 0 := by
    refine ⟨⟨by simp, rfl, rfl, by simp [huv_ne], List.nodup_singleton v, ?_, ?_, ?_,
      by simp, by simp, ?_, Nat.zero_le 1, fun h => by cases h⟩, ?_⟩
    · intro l hl; simp at hl; subst hl; exact hc0_miss
    · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
    · intro i hi; simp at hi
    · intro col hcol
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      simp
    · intro l hl; simp at hl; subst hl; exact hc0_avoid
  -- Main `while done == 0` loop.
  sep_while
    (fun (st : List (FanLeaf ℕ ℕ) × List ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
      let leaves := st.1
      let seenL := st.2.1
      let curC := st.2.2.1
      let doneV := st.2.2.2.1
      let sV := st.2.2.2.2.1
      let rV := st.2.2.2.2.2.1
      let eNV := st.2.2.2.2.2.2.1
      let vNV := st.2.2.2.2.2.2.2.1
      let cNV := st.2.2.2.2.2.2.2.2
      ⟨[cH, uH, u, v, e, vBuf, eBuf, cBuf, seenColor, curC, leaves.length, doneV,
          sV, rV, eNV, vNV, cNV, 0],
        ds,
        UFanBuildInv cCfg G χ U u v e leaves seenL doneV ∧
          curC = (leaves.getLast?.map (·.color)).getD 0,
        400 * (G.deg u - leaves.length + (1 - doneV)) + 40 * leaves.length + 50,
        [coloringDS w cH cCfg G χ ds,
          uCompDS w uH cCfg uCfg G χ U idMap ds,
          Assn.list vBuf (leaves.map (·.vertex) ++ List.replicate (cap - leaves.length) 0),
          Assn.list eBuf (leaves.map (·.edge) ++ List.replicate (cap - leaves.length) 0),
          Assn.list cBuf (leaves.map (·.color) ++ List.replicate (cap - leaves.length) 0),
          Assn.list seenColor seenL]⟩)
    (fun st => (G.deg u - st.1.length) + (1 - st.2.2.2.1))
    from ([⟨v, e, c⟩], List.replicate (cCfg.κ + 1) 0, c, 0, 0, 0, 0, 0, 0)
    with ⟨leaves, seenL, curC, doneV, sV, rV, eNV, vNV, cNV⟩
  · -- Loop body: `doneV == 0`.
    have hinv : UFanBuildInv cCfg G χ U u v e leaves seenL doneV := by assumption
    have hcurC : curC = (leaves.getLast?.map (·.color)).getD 0 := by assumption
    have hdone0 : doneV = 0 := hcond
    subst hdone0
    have hne := hinv.fan.nonempty
    have hcurC_eq : curC = (leaves.getLast hne).color := by
      simpa [List.getLast?_eq_some_getLast hne] using hcurC
    have hcurC_bounds : 1 ≤ curC ∧ curC ≤ cCfg.κ := by
      rw [hcurC_eq]
      exact (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp
        (hinv.fan.color_miss _ (List.getLast_mem hne))).1).1
    have hseen_len := hinv.fan.seenL_len
    have hlen_le_deg := hinv.fan.length_le_deg
    sep_step
    sep_step
    · -- `0 < seenL[curC]`: repeated color, set `done := 1`.
      have hmem_prev : curC ∈ leaves.dropLast.map (·.color) := by
        have := (hinv.fan.seenL_pos_iff curC hcurC_bounds.2).mp
        rw [List.getD_eq_getElem seenL 0 (by wr_omega)] at this
        exact this hcond_1
      have hinv1 : UFanBuildInv cCfg G χ U u v e leaves seenL 1 :=
        ⟨⟨hinv.fan.nonempty, hinv.fan.head_v, hinv.fan.head_e, hinv.fan.center_not_mem,
          hinv.fan.leaves_nodup, hinv.fan.color_miss, hinv.fan.leaf_edges_mem,
          hinv.fan.chain_color, hinv.fan.init_colors_nodup, hinv.fan.seenL_len,
          hinv.fan.seenL_pos_iff, le_rfl, fun _ => Or.inl (hcurC_eq ▸ hmem_prev)⟩, hinv.avoid⟩
      sep_step
    · -- `seenL[curC] == 0`: query `fEdgeOfColor(cH, u, curC)`.
      have hnot_prev : curC ∉ leaves.dropLast.map (·.color) := by
        intro hm
        have := (hinv.fan.seenL_pos_iff curC hcurC_bounds.2).mpr hm
        rw [List.getD_eq_getElem seenL 0 (by wr_omega)] at this
        omega
      sep_step from (cCfg, G, χ) with hr0 hrsome
      sep_step
      · -- `r == 0`: `curC ∈ miss_χ(u)`, trivial fan, set `done := 1`.
        have hmiss_u : curC ∈ G.miss cCfg.κ χ u := hr0.mp hcond_2
        have hinv1 : UFanBuildInv cCfg G χ U u v e leaves seenL 1 :=
          ⟨⟨hinv.fan.nonempty, hinv.fan.head_v, hinv.fan.head_e, hinv.fan.center_not_mem,
            hinv.fan.leaves_nodup, hinv.fan.color_miss, hinv.fan.leaf_edges_mem,
            hinv.fan.chain_color, hinv.fan.init_colors_nodup, hinv.fan.seenL_len,
            hinv.fan.seenL_pos_iff, le_rfl, fun _ => Or.inr (hcurC_eq ▸ hmiss_u)⟩, hinv.avoid⟩
        sep_step
      · -- `r > 0`: extend the fan by `(vNext, eNext, cNext)`.
        obtain ⟨eNextVal, hr_eq⟩ : ∃ e', r = e' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨heN_mem, hu_eN, hceN⟩ := (hrsome eNextVal).mp hr_eq
        have heN_lt : eNextVal < cCfg.m := Finset.mem_range.mp (hE ▸ heN_mem)
        sep_step; sep_step
        rw [hr_eq]; simp only [Nat.add_sub_cancel]
        sep_step from (cCfg, G, χ, ds) with heN_ends hvN_lt hvN_ne
        have hvN_act : vNext ∈ activeVerts G cCfg.n :=
          mem_activeVerts_of_edge heN_mem (heN_ends ▸ Sym2.mem_mk_right _ _) hvN_lt
        have hvN_ne : ((cbarVSetState cCfg G χ U).S vNext).Nonempty :=
          cbarVSetState_nonempty_of_active hproper hU hvN_act (hdeg vNext hvN_act)
        sep_step from (cCfg, uCfg, G, χ, U, idMap, ds) with hcN_cbar hcN_avoid hcN_lo hcN_hi
        have hcN_miss : cNext ∈ G.miss cCfg.κ χ vNext ∩
            Finset.Icc 1 (cCfg.mode.cap cCfg.κ (G.deg vNext)) :=
          Finset.mem_inter.mpr
            ⟨(Finset.mem_sdiff.mp hcN_avoid).1, Finset.mem_Icc.mpr ⟨hcN_lo, hcN_hi⟩⟩
        have hinv' := hinv.step hsimp hnone hcurC_eq hnot_prev heN_mem heN_ends hceN hcN_miss hcN_avoid
        have hlen_next_le : (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length ≤ G.deg u :=
          hinv'.fan.length_le_deg
        simp only [List.length_append, List.length_singleton] at hlen_next_le
        have hlen_lt_cap : leaves.length < cap := by omega
        have hlen_succ_lt_w : leaves.length + 1 < 2 ^ w := by wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step
        have hv_app : (leaves.map FanLeaf.vertex ++ List.replicate (cap - leaves.length) 0).set
              leaves.length vNext =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.vertex ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          simpa [List.map_append] using set_append_replicate (xs := leaves.map FanLeaf.vertex)
            (cap := cap) (v := vNext) (by simpa using hlen_lt_cap)
        have he_app : (leaves.map FanLeaf.edge ++ List.replicate (cap - leaves.length) 0).set
              leaves.length eNextVal =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.edge ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          simpa [List.map_append] using set_append_replicate (xs := leaves.map FanLeaf.edge)
            (cap := cap) (v := eNextVal) (by simpa using hlen_lt_cap)
        have hc_app : (leaves.map FanLeaf.color ++ List.replicate (cap - leaves.length) 0).set
              leaves.length cNext =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.color ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          simpa [List.map_append] using set_append_replicate (xs := leaves.map FanLeaf.color)
            (cap := cap) (v := cNext) (by simpa using hlen_lt_cap)
        rw [hv_app, he_app, hc_app]
        have hcurC' : cNext = ((leaves ++ [FanLeaf.mk vNext eNextVal cNext]).getLast?.map
            (·.color)).getD 0 := by simp
        sep_exists (leaves ++ [FanLeaf.mk vNext eNextVal cNext], seenL.set curC leaves.length,
          cNext, 0, seenL[curC]'(by wr_omega), eNextVal + 1, eNextVal, vNext, cNext)
  · -- After `while`: `doneV = 1`; call `fClearSeen` and finish with `uAvoidingVizingFan_spec`.
    have hinv : UFanBuildInv cCfg G χ U u v e leaves seenL doneV := by assumption
    have hdone1 : doneV = 1 := by have := hinv.fan.done_le; omega
    subst hdone1
    have hlen_le_deg := hinv.fan.length_le_deg
    have hseen_len := hinv.fan.seenL_len
    have hlen_le_cap : leaves.length ≤ cap := le_trans hlen_le_deg hcap
    set csBuf := leaves.map (·.color) ++ List.replicate (cap - leaves.length) 0
    have hcsBuf_len : leaves.length ≤ csBuf.length := by simp [csBuf]
    have hcs_lt : ∀ i < leaves.length, csBuf.getD i 0 < seenL.length := by
      intro i hi
      rw [List.getD_eq_getElem csBuf 0 (by omega)]
      have hget : csBuf[i]'(by omega) = leaves[i].color := by
        simp only [csBuf]
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      rw [hget, hseen_len]
      have hb := (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp
        (hinv.fan.color_miss leaves[i] (List.getElem_mem hi))).1).1
      omega
    have hseen_nz : ∀ col < seenL.length, 0 < seenL.getD col 0 →
        ∃ j < leaves.length, csBuf.getD j 0 = col := by
      intro col hcol hpos
      have hm := (hinv.fan.seenL_pos_iff col (by omega)).mp hpos
      rw [List.mem_map] at hm
      obtain ⟨l, hl, hlc⟩ := hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hj_lt : j < leaves.length := by simp only [List.length_dropLast] at hj; omega
      refine ⟨j, hj_lt, ?_⟩
      rw [List.getD_eq_getElem csBuf 0 (by omega)]
      simp only [csBuf]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      simpa [List.getElem_dropLast] using hlc
    sep_step from (csBuf, seenL, leaves.length)
    rw [hseen_len]
    obtain ⟨clr, hclr_valid, hF_eq⟩ :=
      uAvoidingVizingFan_eq_of_uFanBuildInv hproper hends_lt hκ_pos hdeg hU hinv
    set F : VizingFan ℕ ℕ := ⟨u, uEdge.color, leaves⟩
    have hspec := G.uAvoidingVizingFan_spec hsimp hU heU hclr_valid
    dsimp only at hspec
    rw [← hF_eq] at hspec
    obtain ⟨hFA, hFe, _⟩ := hspec
    unfold Assn.free
    sep_step
    dsimp only [csBuf]
    sep_exists cH, uH, vBuf, eBuf, cBuf, seenColor, F, clr

/-- **Lemma 5.8 (`lem:fast U-avoid fan`, Word-RAM form)**: given any degree bound `degBound` with
`G.deg uEdge.center ≤ degBound` (in particular `degBound = Δ`), `uAvoidingVizingFanProg` computes
a `U`-avoiding Vizing fan of `uEdge ∈ U` in `400 * degBound + 320` (`O(Δ)`) oracle steps. -/
theorem lemma_5_8_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUMissing fEdgeOfColor fOtherEnd fClearSeen : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uAvoidingVizingFanProg fUMissing fEdgeOfColor fOtherEnd fClearSeen))
    (isPriv : ℕ → Bool)
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hClear : OMeets (rdictOracle w dp isPriv) w p fClearSeen
      ((clearSeenColorsSpec.withCost fun x _ => 35 * x.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uAvoidingVizingFanSpec w).withCost fun x _ => 400 * x.2.2.2.2.2.2.2 + 320) := by
  refine (uAvoidingVizingFanProg_omeets hf hp isPriv hUMiss hEdge hOther hClear).conseq ?_
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, cap⟩ args ds
  simp only [OSpec.withCost, uAvoidingVizingFanSpec]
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
  refine iSup_le fun seenColor => ?_
  intro h c hpre
  have hcap : G.deg uEdge.center ≤ cap := by
    rcases hpre with ⟨_, _, _, _, _, _, _, hL1, _⟩
    rcases hL1 with ⟨_, _, _, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨_, _, _, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨_, _, _, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨_, _, _, _, _, _, _, hL5, _⟩
    rcases hL5 with ⟨_, _, _, _, _, _, _, hL6, _⟩
    rcases hL6 with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact hφ.1.2.2.2.2.2
  have hle_cr : ($ (400 * cap + 320 : ℤ)) ≤
      ($ (400 * G.deg uEdge.center + 320 : ℤ)) * Assn.gc := by
    have hdiff : (0 : ℤ) ≤ (400 * cap + 320) - (400 * G.deg uEdge.center + 320) := by omega
    rw [show (400 * cap + 320 : ℤ) = (400 * G.deg uEdge.center + 320) +
        ((400 * cap + 320) - (400 * G.deg uEdge.center + 320)) by omega,
      Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)
  let base :=
    ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, vBuf, eBuf, cBuf, seenColor] ∧
      G.IsSimple ∧
      G.IsSeparable cCfg.κ χ U ∧
      UComponent.edge uEdge ∈ U ∧
      (∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ) ∧
      G.deg uEdge.center ≤ cap⌝ *
    coloringDS w cH cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ U idMap ds *
    Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
    Assn.free seenColor (cCfg.κ + 1)
  have hle_base : base ≤
      ⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ seenColor,
        ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, vBuf, eBuf, cBuf, seenColor] ∧
          G.IsSimple ∧
          G.IsSeparable cCfg.κ χ U ∧
          UComponent.edge uEdge ∈ U ∧
          (∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ) ∧
          G.deg uEdge.center ≤ cap⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
        Assn.free seenColor (cCfg.κ + 1) :=
    Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vBuf
      (Assn.le_iSup_of eBuf (Assn.le_iSup_of cBuf (Assn.le_iSup_of seenColor le_rfl)))))
  have hstep_le : base * ($ (400 * cap + 320 : ℤ)) ≤
      (⨆ cH, ⨆ uH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ seenColor,
        ⌜args = [cH, uH, uEdge.center, uEdge.leaf, uEdge.edge, vBuf, eBuf, cBuf, seenColor] ∧
          G.IsSimple ∧
          G.IsSeparable cCfg.κ χ U ∧
          UComponent.edge uEdge ∈ U ∧
          (∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ) ∧
          G.deg uEdge.center ≤ cap⌝ *
        coloringDS w cH cCfg G χ ds *
        uCompDS w uH cCfg uCfg G χ U idMap ds *
        Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
        Assn.free seenColor (cCfg.κ + 1)) * ($ (400 * G.deg uEdge.center + 320 : ℤ)) * Assn.gc := by
    calc base * ($ (400 * cap + 320 : ℤ))
        ≤ base * (($ (400 * G.deg uEdge.center + 320 : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hle_cr
      _ = base * ($ (400 * G.deg uEdge.center + 320 : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle_base le_rfl) le_rfl
  exact hstep_le h c hpre

end Vizing.FanProg
