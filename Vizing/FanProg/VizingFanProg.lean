module

public import Vizing.FanProg.Basic
public import Vizing.DS9.ColoringOps
public import WordRAM.Syntax

/-!
# Algorithm 2 (`Vizing-Fan`) as a WordRAM program

Implements and verifies Algorithm 2 (`Vizing-Fan`, Section 4, `prelim.tex` lines 26–42) on top of
the Section 9 `ColoringDS` data structure (`Vizing/DS9/ColoringOps.lean`), following the Lean model
`EdgeGraph.vizingFan` (`Vizing/Coloring/VizingFan.lean`) step by step:

* `vizingFanProg`: builds an `α`-primed Vizing fan `(u, α), (v₁, c₁), …, (v_k, c_k)` into parallel
  leaf buffers `vBuf, eBuf, cBuf` using `colMissing`, `colEdgeOfColor`, `colOtherEnd`, and a zeroed
  color-indexed scratch array `seenColor[0..κ]` that is cleared back to zero before returning `k`.
* `vizingFanSpec` and `vizingFanProg_omeets`: proved for every private dictionary region `isPriv`
  under `rdictOracle w dp isPriv`, establishing exact agreement with `EdgeGraph.vizingFan` for a
  valid missing-color map `clr : ℕ → ℕ` in `400 * G.deg u + 300` (`O(deg(u) + 1)`) oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-- **Algorithm 2 (`Vizing-Fan`, Section 4)** on `ColoringDS`: constructs a Vizing fan with center
`u` and first leaf `(v, e)` into `vBuf[0..k-1]`, `eBuf[0..k-1]`, `cBuf[0..k-1]`, using a zeroed
scratch array `seenColor[0..κ]` (returned zeroed), and returns the fan length `k`. -/
wram_def vizingFanProg (fMissing fEdgeOfColor fOtherEnd : ℕ)
    (cH, u, v, e, vBuf, eBuf, cBuf, seenColor) {
  c := fMissing(cH, v)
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
        cNext := fMissing(cH, vNext)
        mem[vBuf + k] := vNext
        mem[eBuf + k] := eNext
        mem[cBuf + k] := cNext
        c := cNext
        k := k + 1
      }
    }
  }
  for i in 0 .. k {
    ci := mem[cBuf + i]
    mem[seenColor + ci] := 0
  }
  return k
}

/-- Specification of `vizingFanProg` (Algorithm 2): constructs `F = (G.vizingFan cfg.κ χ clr u v e α).1`
for a valid missing-color map `clr`, writing its leaves into `vBuf, eBuf, cBuf` and returning
`seenColor` zeroed (`Assn.free seenColor (cfg.κ + 1)`), leaving `coloringDS` and `ds` unchanged. -/
def vizingFanSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, u, v, e, α, cap) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ),
      ⌜args = [cH, u, v, e, vBuf, eBuf, cBuf, seenColor] ∧
        G.IsSimple ∧
        e ∈ G.edges ∧ G.ends e = s(u, v) ∧ χ e = none ∧
        α ∈ G.miss cfg.κ χ u ∧
        (∀ x ∈ activeVerts G cfg.n, G.deg x + 1 ≤ cfg.κ) ∧
        G.deg u ≤ cap⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
      Assn.free seenColor (cfg.κ + 1)
  post := fun (cfg, G, χ, u, v, e, α, cap) args ds k ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ)
      (F : VizingFan ℕ ℕ) (clr : ℕ → ℕ),
      ⌜args = [cH, u, v, e, vBuf, eBuf, cBuf, seenColor] ∧
        ds' = ds ∧
        (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
        F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
        G.IsVizingFan cfg.κ χ F ∧
        F.center = u ∧ F.prime = α ∧
        (∀ h, F.firstVertex h = v ∧ F.firstEdge h = e) ∧
        k = F.leaves.length ∧ k ≤ cap⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list vBuf (F.leafVertices ++ List.replicate (cap - k) 0) *
      Assn.list eBuf (F.leafEdges ++ List.replicate (cap - k) 0) *
      Assn.list cBuf (F.leafColors ++ List.replicate (cap - k) 0) *
      Assn.free seenColor (cfg.κ + 1)

private theorem replicate_eq_of_all_zero {xs : List ℕ} {n : ℕ}
    (hlen : xs.length = n) (hzero : ∀ i < n, xs.getD i 0 = 0) :
    xs = List.replicate n 0 := by
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  rw [List.getElem_replicate]
  have h := hzero i (by simpa [hlen] using hi1)
  rwa [List.getD_eq_getElem xs 0 hi1] at h

/-- Correctness and `O(deg(u) + 1)` oracle-time bound for Algorithm 2 (`vizingFanProg`). -/
theorem vizingFanProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fMissing fEdgeOfColor fOtherEnd : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingFanProg fMissing fEdgeOfColor fOtherEnd))
    (isPriv : ℕ → Bool)
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingFanSpec w).withCost fun x _ => 400 * x.2.1.deg x.2.2.2.1 + 300) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, u, v, e, α, cap⟩ with hsimp he hends hnone hα hdeg hcap
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  have hκ_pos : 1 ≤ cfg.κ := by assumption
  -- Extract endpoint bounds `< cfg.n` from `coloringDS` without unfolding it in the goal.
  sep_apply coloringDS_le_ends w cH cfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cfg.n := by assumption
  have hu_lt : u < cfg.n := hends_lt e he u (hends ▸ Sym2.mem_mk_left _ _)
  have hv_lt : v < cfg.n := hends_lt e he v (hends ▸ Sym2.mem_mk_right _ _)
  have hu_act : u ∈ activeVerts G cfg.n :=
    mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_left _ _) hu_lt
  have hv_act : v ∈ activeVerts G cfg.n :=
    mem_activeVerts_of_edge he (hends ▸ Sym2.mem_mk_right _ _) hv_lt
  have huv_ne : u ≠ v := G.ne_of_ends_eq he hends
  have hdeg_u_pos : 1 ≤ G.deg u := (mem_activeVerts.mp hu_act).2
  have hdeg_u_le_m : G.deg u ≤ cfg.m := by
    calc G.deg u = (G.incident u).card := rfl
      _ ≤ G.edges.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = cfg.m := by rw [hE, Finset.card_range]
  have hm_lt : cfg.m < 2 ^ w := hW.m_lt
  have hκ_lt : cfg.κ + 1 < 2 ^ w := hW.κ_lt
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  have hv_deg : G.deg v + 1 ≤ cfg.κ := hdeg v hv_act
  -- Initial leaf: `c := fMissing(cH, v)` and write `vBuf[0], eBuf[0], cBuf[0]`.
  sep_step from (cfg, G, χ, ds) with hc0_mem
  have hc0_bounds := (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp hc0_mem).1).1
  unfold Assn.free
  have hcap_pos : 0 < cap := by omega
  sep_step; sep_step; sep_step
  sep_step; sep_step
  have hv0_eq : (List.replicate cap 0).set 0 v =
      ([FanLeaf.mk v e c].map (·.vertex)) ++ List.replicate (cap - 1) 0 := by
    have := set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := v) hcap_pos
    simpa using this
  have he0_eq : (List.replicate cap 0).set 0 e =
      ([FanLeaf.mk v e c].map (·.edge)) ++ List.replicate (cap - 1) 0 := by
    have := set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := e) hcap_pos
    simpa using this
  have hc0_eq : (List.replicate cap 0).set 0 c =
      ([FanLeaf.mk v e c].map (·.color)) ++ List.replicate (cap - 1) 0 := by
    have := set_append_replicate (xs := ([] : List ℕ)) (cap := cap) (v := c) hcap_pos
    simpa using this
  rw [hv0_eq, he0_eq, hc0_eq]
  -- Initial `FanBuildInv` at `leaves = [⟨v, e, c⟩]`, `seenL = replicate (κ + 1) 0`, `done = 0`.
  have hinit_inv : FanBuildInv cfg G χ u v e [⟨v, e, c⟩] (List.replicate (cfg.κ + 1) 0) 0 := by
    refine ⟨by simp, rfl, rfl, by simp [huv_ne], List.nodup_singleton v, ?_, ?_, ?_,
      by simp, by simp, ?_, Nat.zero_le 1, fun h => by cases h⟩
    · intro l hl; simp at hl; subst hl; exact hc0_mem
    · intro l hl; simp at hl; subst hl; exact ⟨he, hends⟩
    · intro i hi; simp at hi
    · intro col hcol
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_replicate]
      simp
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
      ⟨[cH, u, v, e, vBuf, eBuf, cBuf, seenColor, curC, leaves.length, doneV,
          sV, rV, eNV, vNV, cNV, 0, 0],
        ds,
        FanBuildInv cfg G χ u v e leaves seenL doneV ∧
          curC = (leaves.getLast?.map (·.color)).getD 0,
        400 * (G.deg u - leaves.length + (1 - doneV)) + 40 * leaves.length + 50,
        [coloringDS w cH cfg G χ ds,
          Assn.list vBuf (leaves.map (·.vertex) ++ List.replicate (cap - leaves.length) 0),
          Assn.list eBuf (leaves.map (·.edge) ++ List.replicate (cap - leaves.length) 0),
          Assn.list cBuf (leaves.map (·.color) ++ List.replicate (cap - leaves.length) 0),
          Assn.list seenColor seenL]⟩)
    (fun st => (G.deg u - st.1.length) + (1 - st.2.2.2.1))
    from ([⟨v, e, c⟩], List.replicate (cfg.κ + 1) 0, c, 0, 0, 0, 0, 0, 0)
    with ⟨leaves, seenL, curC, doneV, sV, rV, eNV, vNV, cNV⟩
  · -- Loop body: `doneV == 0`.
    have hcurC : curC = (leaves.getLast?.map (·.color)).getD 0 := by assumption
    have hdone0 : doneV = 0 := hcond
    subst hdone0
    have hne := hinv.nonempty
    have hcurC_eq : curC = (leaves.getLast hne).color := by
      simpa [List.getLast?_eq_some_getLast hne] using hcurC
    have hcurC_bounds : 1 ≤ curC ∧ curC ≤ cfg.κ := by
      rw [hcurC_eq]
      exact (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp
        (hinv.color_miss _ (List.getLast_mem hne))).1).1
    have hseen_len := hinv.seenL_len
    have hlen_le_deg := hinv.length_le_deg
    sep_step
    sep_step
    · -- `0 < seenL[curC]`: repeated color, set `done := 1`.
      have hmem_prev : curC ∈ leaves.dropLast.map (·.color) := by
        have := (hinv.seenL_pos_iff curC hcurC_bounds.2).mp
        rw [List.getD_eq_getElem seenL 0 (by wr_omega)] at this
        exact this hcond_1
      have hinv1 : FanBuildInv cfg G χ u v e leaves seenL 1 :=
        ⟨hinv.nonempty, hinv.head_v, hinv.head_e, hinv.center_not_mem, hinv.leaves_nodup,
          hinv.color_miss, hinv.leaf_edges_mem, hinv.chain_color, hinv.init_colors_nodup,
          hinv.seenL_len, hinv.seenL_pos_iff, le_rfl, fun _ => Or.inl (hcurC_eq ▸ hmem_prev)⟩
      sep_step
    · -- `seenL[curC] == 0`: query `fEdgeOfColor(cH, u, curC)`.
      have hnot_prev : curC ∉ leaves.dropLast.map (·.color) := by
        intro hm
        have := (hinv.seenL_pos_iff curC hcurC_bounds.2).mpr hm
        rw [List.getD_eq_getElem seenL 0 (by wr_omega)] at this
        omega
      sep_step from (cfg, G, χ) with hr0 hrsome
      sep_step
      · -- `r == 0`: `curC ∈ miss_χ(u)`, trivial fan, set `done := 1`.
        have hmiss_u : curC ∈ G.miss cfg.κ χ u := hr0.mp hcond_2
        have hinv1 : FanBuildInv cfg G χ u v e leaves seenL 1 :=
          ⟨hinv.nonempty, hinv.head_v, hinv.head_e, hinv.center_not_mem, hinv.leaves_nodup,
            hinv.color_miss, hinv.leaf_edges_mem, hinv.chain_color, hinv.init_colors_nodup,
            hinv.seenL_len, hinv.seenL_pos_iff, le_rfl, fun _ => Or.inr (hcurC_eq ▸ hmiss_u)⟩
        sep_step
      · -- `r > 0`: extend the fan by `(vNext, eNext, cNext)`.
        obtain ⟨eNextVal, hr_eq⟩ : ∃ e', r = e' + 1 := ⟨r - 1, by omega⟩
        obtain ⟨heN_mem, hu_eN, hceN⟩ := (hrsome eNextVal).mp hr_eq
        have heN_lt : eNextVal < cfg.m := Finset.mem_range.mp (hE ▸ heN_mem)
        sep_step; sep_step
        rw [hr_eq]; simp only [Nat.add_sub_cancel]
        sep_step from (cfg, G, χ, ds) with heN_ends hvN_lt hvN_ne
        have hvN_act : vNext ∈ activeVerts G cfg.n :=
          mem_activeVerts_of_edge heN_mem (heN_ends ▸ Sym2.mem_mk_right _ _) hvN_lt
        have hvN_deg : G.deg vNext + 1 ≤ cfg.κ := hdeg vNext hvN_act
        sep_step from (cfg, G, χ, ds) with hcN_mem
        have hinv' := hinv.step hsimp hnone hcurC_eq hnot_prev heN_mem heN_ends hceN hcN_mem
        have hlen_next_le : (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length ≤ G.deg u :=
          hinv'.length_le_deg
        simp only [List.length_append, List.length_singleton] at hlen_next_le
        have hlen_lt_cap : leaves.length < cap := by omega
        have hlen_succ_lt_w : leaves.length + 1 < 2 ^ w := by wr_omega
        sep_step; sep_step; sep_step; sep_step; sep_step
        have hv_app : (leaves.map FanLeaf.vertex ++ List.replicate (cap - leaves.length) 0).set
              leaves.length vNext =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.vertex ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          have := set_append_replicate (xs := leaves.map FanLeaf.vertex) (cap := cap) (v := vNext)
            (by simpa using hlen_lt_cap)
          simpa [List.map_append] using this
        have he_app : (leaves.map FanLeaf.edge ++ List.replicate (cap - leaves.length) 0).set
              leaves.length eNextVal =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.edge ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          have := set_append_replicate (xs := leaves.map FanLeaf.edge) (cap := cap) (v := eNextVal)
            (by simpa using hlen_lt_cap)
          simpa [List.map_append] using this
        have hc_app : (leaves.map FanLeaf.color ++ List.replicate (cap - leaves.length) 0).set
              leaves.length cNext =
            (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).map FanLeaf.color ++
              List.replicate (cap - (leaves ++ [FanLeaf.mk vNext eNextVal cNext]).length) 0 := by
          have := set_append_replicate (xs := leaves.map FanLeaf.color) (cap := cap) (v := cNext)
            (by simpa using hlen_lt_cap)
          simpa [List.map_append] using this
        rw [hv_app, he_app, hc_app]
        have hcurC' : cNext = ((leaves ++ [FanLeaf.mk vNext eNextVal cNext]).getLast?.map
            (·.color)).getD 0 := by simp
        sep_exists (leaves ++ [FanLeaf.mk vNext eNextVal cNext], seenL.set curC leaves.length,
          cNext, 0, seenL[curC]'(by wr_omega), eNextVal + 1, eNextVal, vNext, cNext)
  · -- After `while`: `doneV = 1`, now clear `seenColor` with `for i in 0 .. k`.
    have hcurC : curC = (leaves.getLast?.map (·.color)).getD 0 := by assumption
    have hdone1 : doneV = 1 := by have := hinv.done_le; omega
    subst hdone1
    have hlen_le_deg := hinv.length_le_deg
    have hseen_len := hinv.seenL_len
    have hlen_le_cap : leaves.length ≤ cap := le_trans hlen_le_deg hcap
    have hseen_init : ∀ col ≤ cfg.κ, 0 < seenL.getD col 0 →
        ∃ j, 0 ≤ j ∧ ∃ hj : j < leaves.length, (leaves[j]'hj).color = col := by
      intro col hcol hpos
      have hm := (hinv.seenL_pos_iff col hcol).mp hpos
      rw [List.mem_map] at hm
      obtain ⟨l, hl, hlc⟩ := hm
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
      have hj_lt : j < leaves.length := by simp only [List.length_dropLast] at hj; omega
      refine ⟨j, Nat.zero_le j, hj_lt, ?_⟩
      simpa [List.getElem_dropLast] using hlc
    sep_for (fun i (st : List ℕ × ℕ) =>
      ⟨[cH, u, v, e, vBuf, eBuf, cBuf, seenColor, curC, leaves.length, 1,
          sV, rV, eNV, vNV, cNV, i, st.2],
        ds,
        i ≤ leaves.length ∧ st.1.length = cfg.κ + 1 ∧
          (∀ col ≤ cfg.κ, 0 < st.1.getD col 0 →
            ∃ j, i ≤ j ∧ ∃ hj : j < leaves.length, (leaves[j]'hj).color = col),
        25 * (leaves.length - i) + 10,
        [coloringDS w cH cfg G χ ds,
          Assn.list vBuf (leaves.map (·.vertex) ++ List.replicate (cap - leaves.length) 0),
          Assn.list eBuf (leaves.map (·.edge) ++ List.replicate (cap - leaves.length) 0),
          Assn.list cBuf (leaves.map (·.color) ++ List.replicate (cap - leaves.length) 0),
          Assn.list seenColor st.1]⟩) with ⟨curSeen, ciTmp⟩
    · -- Cleanup loop body: clear `seenColor[cBuf[i]]`.
      have hcur_len : curSeen.length = cfg.κ + 1 := by assumption
      have hcur_nz : ∀ col ≤ cfg.κ, 0 < curSeen.getD col 0 →
          ∃ j, i ≤ j ∧ ∃ hj : j < leaves.length, (leaves[j]'hj).color = col := by assumption
      have hci_get : (leaves.map (·.color) ++ List.replicate (cap - leaves.length) 0)[i]'(by
          simp; omega) = leaves[i].color := by
        rw [List.getElem_append_left (by simp; omega), List.getElem_map]
      have hci_bounds := (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp
        (hinv.color_miss leaves[i] (List.getElem_mem hhi))).1).1
      sep_step; rw [hci_get] at hci; subst hci
      sep_step
      intro col hcol hpos
      have hcol_lt : col < curSeen.length := by omega
      rw [List.getD_eq_getElem _ _ (by simp; exact hcol_lt)] at hpos
      by_cases hcc : col = leaves[i].color
      · subst hcc
        rw [List.getElem_set_self (by simp; omega)] at hpos; omega
      · rw [List.getElem_set_ne (Ne.symm hcc)] at hpos
        rw [← List.getD_eq_getElem curSeen 0 hcol_lt] at hpos
        obtain ⟨j, hij, hjlt, hjc⟩ := hcur_nz col hcol hpos
        have hjne : j ≠ i := fun heq => hcc (hjc.symm.trans (by subst heq; rfl))
        exact ⟨j, by omega, hjlt, hjc⟩
    · -- After cleanup loop: `curSeen` is all zeros, apply `vizingFan_eq_of_fanBuildInv`.
      have hcur_len : curSeen.length = cfg.κ + 1 := by assumption
      have hcur_nz : ∀ col ≤ cfg.κ, 0 < curSeen.getD col 0 →
          ∃ j, leaves.length ≤ j ∧ ∃ hj : j < leaves.length, (leaves[j]'hj).color = col := by
        assumption
      have hseen_zero : curSeen = List.replicate (cfg.κ + 1) 0 := by
        refine replicate_eq_of_all_zero hcur_len fun col hcol => ?_
        by_contra hne0
        obtain ⟨j, hj1, hj2, _⟩ := hcur_nz col (by omega) (by omega)
        omega
      rw [hseen_zero]
      obtain ⟨clr, hclr_miss, hF_eq⟩ :=
        vizingFan_eq_of_fanBuildInv hproper hends_lt hκ_pos hdeg (α := α) hinv
      set F : VizingFan ℕ ℕ := ⟨u, α, leaves⟩
      have hspec := G.vizingFan_spec hsimp hclr_miss he hends hnone hα
      dsimp only at hspec
      rw [← hF_eq] at hspec
      obtain ⟨hF_ok, hF_c, hF_p, hF_first, _, _⟩ := hspec
      sep_step
      sep_exists cH, vBuf, eBuf, cBuf, seenColor, F, clr

end Vizing.FanProg
