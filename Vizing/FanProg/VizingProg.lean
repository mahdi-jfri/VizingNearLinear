module

public import Vizing.FanProg.RotateTrivial
public import Vizing.DS9.AltPathFlip
public import WordRAM.Syntax

/-!
# Algorithm 3 (`Vizing`) as a WordRAM program

Implements and verifies Algorithm 3 (`Vizing(F)`, Section 4, `prelim.tex` lines 51–89) on top of
`ColoringDS`, `altPathFlip`, and `rotateTrivialFanProg`, following the Lean model
`EdgeGraph.vizing` (`Vizing/Coloring/VizingChain.lean`):

* `vizingProg`: tests triviality via `colEdgeOfColor(cH, u, c_k)`, scans for the unique repeat
  index `j < k - 1` when non-trivial, flips `Vizing-Path(F)` via `altPathFlip` (returning the
  2-word scratch `outBuf` zeroed), and rotates the appropriate trivial fan (`F`, `Fpref`, or
  `Fmod`) in reverse order via `rotateTrivialFanProg` so `IsPartialColoring` holds at every step.
* `vizingProg_omeets`: proves the final coloring is `(G.vizing cfg.κ χ F).1`, preserves
  `DictPreservesNonPhi`, leaves `vBuf, eBuf, cBuf` unchanged, returns `outBuf` zeroed, and runs in
  `3500 * (G.vizing cfg.κ χ F).2` oracle steps (within a constant factor of the model's step count).
* `vizingProg_omeets_deg_path`: direct corollary bounding the cost by
  `3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1)` (`O(Δ + |P| + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-- **Algorithm 3 (`Vizing(F)`, Section 4)** on `ColoringDS`: given a Vizing fan `F` with center
`u`, prime color `alpha`, and `k` leaves stored in `vBuf, eBuf, cBuf`, plus a 2-word zeroed scratch
buffer `outBuf` (returned zeroed), updates `coloringDS` to `(G.vizing cfg.κ χ F).1`. -/
wram_def vizingProg (fEdgeOfColor fAltPathFlip fRotateTrivial : ℕ)
    (cH, u, alpha, k, vBuf, eBuf, cBuf, outBuf) {
  km1 := k - 1
  cLast := mem[cBuf + km1]
  r := fEdgeOfColor(cH, u, cLast)
  if r == 0 {
    dummy := fRotateTrivial(cH, k, eBuf, cBuf, k, 0)
    return 0
  }
  j := 0
  cj := mem[cBuf]
  eq := cj == cLast
  while eq == 0 {
    j := j + 1
    cj := mem[cBuf + j]
    eq := cj == cLast
  }
  y := fAltPathFlip(cH, u, alpha, cLast, outBuf)
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  vj := mem[vBuf + j]
  if y == vj {
    dummy := fRotateTrivial(cH, k, eBuf, cBuf, j, alpha)
  } else {
    dummy := fRotateTrivial(cH, j + 1, eBuf, cBuf, j + 1, 0)
  }
  return 0
}

/-- Specification of `vizingProg` (Algorithm 3): updates `coloringDS` from `χ` to
`(G.vizing cfg.κ χ F).1`, preserves non-`φ'` dictionary keys, leaves `vBuf, eBuf, cBuf` unchanged,
and returns `outBuf[0..1]` zeroed (`Assn.free outBuf 2`). -/
def vizingSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      VizingFan ℕ ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cfg, G, χ, F, vsL, esL, csL) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        G.IsVizingFan cfg.κ χ F ∧
        F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
        F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          vsL.getD i 0 = F.leaves[i].vertex ∧
          esL.getD i 0 = F.leaves[i].edge ∧
          csL.getD i 0 = F.leaves[i].color)⌝ *
      coloringDS w cH cfg G χ ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2
  post := fun (cfg, G, χ, F, vsL, esL, csL) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cfg G (G.vizing cfg.κ χ F).1 ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
      Assn.free outBuf 2

/-- Correctness and exact model-proportional cost bound (`3500 * (G.vizing cfg.κ χ F).2`) for
Algorithm 3 (`vizingProg`). -/
theorem vizingProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fAltPathFlip fRotateTrivial : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingProg fEdgeOfColor fAltPathFlip fRotateTrivial))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hFlip : OMeets (rdictOracle w dp isPriv) w p fAltPathFlip
      ((altPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        3500 * (G.maxAltPath cfg.κ χ a b x0).length + 1900))
    (hRot : OMeets (rdictOracle w dp isPriv) w p fRotateTrivial
      ((rotateTrivialFanSpec w).withCost fun x _ => 1715 * x.2.2.2.1.leaves.length + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingSpec w).withCost fun x _ => 3500 * (x.2.1.vizing x.1.κ x.2.2.1 x.2.2.2.1).2) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ, F, vsL, esL, csL⟩ with hF hvs_len hes_len hcs_len hbuf_eq
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_apply coloringDS_le_ends w cH cfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cfg.n := by assumption
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hu_lt : F.center < cfg.n := by
    have hm0 := hF.leaf_edges_mem F.leaves[0] (List.getElem_mem hk_pos)
    exact hends_lt _ hm0.1 _ (hm0.2 ▸ Sym2.mem_mk_left _ _)
  have hα_bounds := (EdgeGraph.mem_miss.mp hF.prime_miss).1
  have hlast_idx : F.leaves.length - 1 < F.leaves.length := by omega
  have hlast_c_eq : csL[F.leaves.length - 1]'(by omega) = F.lastColor := by
    have h1 := (hbuf_eq (F.leaves.length - 1) hlast_idx).2.2
    rw [List.getD_eq_getElem csL 0 (by omega)] at h1
    rw [h1, F.lastColor_eq_getElem hF.nonempty]
  have hlast_bounds : 1 ≤ F.lastColor ∧ F.lastColor ≤ cfg.κ := by
    rw [F.lastColor_eq_getElem hF.nonempty]
    exact (EdgeGraph.mem_miss.mp (hF.leaf_color_miss _ (List.getElem_mem hlast_idx))).1
  sep_step; subst hkm1; sep_step
  rw [hlast_c_eq] at hcLast; subst hcLast
  sep_step from (cfg, G, χ) with hr0 hrsome
  sep_step
  · -- Trivial branch (`r == 0`, so `F.IsTrivial G cfg.κ χ`).
    have htriv : F.IsTrivial G cfg.κ χ := hr0.mp hcond
    have hv_eq : G.vizing cfg.κ χ F = (EdgeGraph.extendTrivialFan χ F, F.leaves.length + 1) := by
      simp only [EdgeGraph.vizing, htriv, ↓reduceIte]
    have hv1 : (G.vizing cfg.κ χ F).1 = EdgeGraph.extendTrivialFan χ F := congrArg Prod.fst hv_eq
    have hv2 : (G.vizing cfg.κ χ F).2 = F.leaves.length + 1 := congrArg Prod.snd hv_eq
    have hes_rot : ∀ (i : ℕ) (hi : i < F.leaves.length), esL.getD i 0 = F.leaves[i].edge :=
      fun i hi => (hbuf_eq i hi).2.1
    have hcs_rot : ∀ (i : ℕ) (hi : i < F.leaves.length),
        (if i = F.leaves.length then 0 else csL.getD i 0) = F.leaves[i].color := fun i hi => by
      rw [ite_eq_right_iff.mpr (by omega)]
      exact (hbuf_eq i hi).2.2
    rw [hv1, hv2]
    sep_step
    sep_step from (cfg, G, χ, F, esL, csL, F.leaves.length, 0)
    sep_run
  · -- Non-trivial branch (`r ≠ 0`, so `¬ F.IsTrivial G cfg.κ χ`).
    have hnt : ¬ F.IsTrivial G cfg.κ χ := fun htriv => hcond (hr0.mpr htriv)
    obtain ⟨hj1, hcj_last⟩ := EdgeGraph.repeatIndex_spec hproper hF hnt
    set jT := EdgeGraph.repeatIndex F with hjT_def
    have hj1' : jT + 1 < F.leaves.length := hj1
    have hjT_lt : jT < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, _⟩ := G.vizingPath_spec hproper hF hnt
    set P := G.vizingPath cfg.κ χ F with hP_def
    set yEnd := G.vizingPathEnd cfg.κ χ F with hyEnd_def
    have hP_eq_max : G.maxAltPath cfg.κ χ F.prime F.lastColor F.center = P := by
      simp only [hP_def, EdgeGraph.vizingPath, hnt, ↓reduceIte]
    have hy_eq_max : G.maxAltPathEnd cfg.κ χ F.prime F.lastColor F.center = yEnd := by
      simp only [hyEnd_def, EdgeGraph.vizingPathEnd, hnt, ↓reduceIte]
    have hP_pos : 0 < P.length := List.length_pos_iff.mpr hP_ne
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
    -- Cost lower bound in both Case 1 and Case 2:
    have hv_steps_ge :
        3500 * P.length + 35 * jT +
          (if yEnd ≠ F.leaves[jT].vertex then 1715 * (jT + 1) else 1715 * F.leaves.length) +
          2250 ≤ 3500 * (G.vizing cfg.κ χ F).2 := by
      by_cases hy : yEnd ≠ F.leaves[jT].vertex
      · have h1 := (isVizingFan_case1_trivial hproper hF hnt hy).2.2
        have hv2 : (G.vizing cfg.κ χ F).2 = P.length + (jT + 1) + 1 := congrArg Prod.snd h1
        rw [hv2, ite_eq_left_iff.mpr fun h => absurd hy h]
        omega
      · push Not at hy
        have h2 := (isVizingFan_case2_trivial hproper hF hnt hy).2.2
        have hv2 : (G.vizing cfg.κ χ F).2 = P.length + F.leaves.length + 1 := congrArg Prod.snd h2
        rw [hv2, ite_eq_right_iff.mpr fun h => absurd hy h]
        omega
    let afterWhileCredits : ℤ :=
      3500 * P.length +
        (if yEnd ≠ F.leaves[jT].vertex then 1715 * (jT + 1) else 1715 * F.leaves.length) + 2100
    -- Scan `while eq == 0` to find `jT = EdgeGraph.repeatIndex F`.
    sep_while
      (fun (st : ℕ × ℕ × ℕ) =>
        let jCur := st.1; let cjCur := st.2.1; let eqCur := st.2.2
        ⟨[cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf,
            F.leaves.length - 1, F.lastColor, r, 0, jCur, cjCur, eqCur, 0, 0],
          ds,
          jCur ≤ jT ∧ cjCur = csL.getD jCur 0 ∧
            eqCur = (if cjCur = F.lastColor then 1 else 0),
          35 * (jT - jCur) + afterWhileCredits,
          [coloringDS w cH cfg G χ ds,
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
      -- Flip `Vizing-Path(F)` via `altPathFlip`, then zero `outBuf[0..1]`.
      sep_apply (show Assn.free outBuf 2 = (outBuf ↦ 0) * (outBuf + 1 ↦ 0) from free_two outBuf)
      have hmiss_or : F.prime ∈ G.miss cfg.κ χ F.center ∨ F.lastColor ∈ G.miss cfg.κ χ F.center :=
        Or.inl hF.prime_miss
      sep_step from (cfg, G, χ, F.center, F.prime, F.lastColor, 0, 0)
      have hpres1 : DictPreservesNonPhi ds ds_1 := by assumption
      have hy_val : y = yEnd := by
        have h1 : y = G.maxAltPathEnd cfg.κ χ F.prime F.lastColor F.center := by assumption
        exact h1.trans hy_eq_max
      rw [hP_eq_max]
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
        have hv1 : (G.vizing cfg.κ χ F).1 = EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fmod :=
          congrArg Prod.fst hv_eq
        have hafter_eq : afterWhileCredits = 3500 * P.length + 1715 * F.leaves.length + 2100 := by
          dsimp only [afterWhileCredits]; rw [ite_eq_right_iff.mpr fun h => absurd hy_eq h]
          push_cast; rfl
        rw [hv1, hafter_eq]
        sep_step from (cfg, G, flipPath χ F.prime F.lastColor P, Fmod, esL, csL, jT, F.prime)
        have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
        have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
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
        have hv1 : (G.vizing cfg.κ χ F).1 = EdgeGraph.extendTrivialFan (flipPath χ F.prime F.lastColor P) Fpref :=
          congrArg Prod.fst hv_eq
        have hj1_lt_w : jT + 1 < 2 ^ w := by wr_omega
        have hafter_eq : afterWhileCredits = 3500 * P.length + 1715 * (jT + 1) + 2100 := by
          dsimp only [afterWhileCredits]; rw [ite_eq_left_iff.mpr fun h => absurd hcond_2 h]
          push_cast; rfl
        rw [hv1, hafter_eq]
        sep_step from (cfg, G, flipPath χ F.prime F.lastColor P, Fpref, esL, csL, jT + 1, 0)
        have hpres2 : DictPreservesNonPhi ds_1 ds_2 := by assumption
        have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
        sep_run

/-- Corollary matching Lemma 4.2's `O(deg(u) + |P| + 1)` (`≤ O(Δ + |P| + 1)`) time bound for
Algorithm 3 (`vizingProg`). -/
theorem vizingProg_omeets_deg_path {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fEdgeOfColor fAltPathFlip fRotateTrivial : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingProg fEdgeOfColor fAltPathFlip fRotateTrivial))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45))
    (hFlip : OMeets (rdictOracle w dp isPriv) w p fAltPathFlip
      ((altPathFlipSpec w).withCost fun x _ =>
        let (cfg, G, χ, x0, a, b, _, _) := x
        3500 * (G.maxAltPath cfg.κ χ a b x0).length + 1900))
    (hRot : OMeets (rdictOracle w dp isPriv) w p fRotateTrivial
      ((rotateTrivialFanSpec w).withCost fun x _ => 1715 * x.2.2.2.1.leaves.length + 40)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingSpec w).withCost fun x _ =>
        let (cfg, G, χ, F, _, _, _) := x
        3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1)) := by
  refine (vizingProg_omeets hf hp isPriv hEdge hFlip hRot).conseq ?_
    (fun _ _ _ _ _ => Assn.le_mul_gc _)
  rintro ⟨cfg, G, χ, F, vsL, esL, csL⟩ args ds
  simp only [OSpec.withCost, vizingSpec]
  rw [Assn.iSup_mul]
  refine iSup_le fun cH => ?_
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
  have hproper : G.IsPartialColoring cfg.κ χ := by
    have hcds_prop : coloringDS w cH cfg G χ ds ≤ ⌜G.IsPartialColoring cfg.κ χ⌝ * Assn.gc := by
      unfold coloringDS
      refine iSup_le fun uL => iSup_le fun vL => iSup_le fun degL =>
        iSup_le fun activeL => iSup_le fun phiL => iSup_le fun actLen => ?_
      intro h' c' hbody
      have h2 : ∀ {A B : Assn} {h'' c''}, (A * B) h'' c'' → ∃ h₁ c₁, A h₁ c₁ := by
        intro A B h'' c'' H; rcases H with ⟨h₁, _, c₁, _, _, _, _, hA, _⟩; exact ⟨h₁, c₁, hA⟩
      obtain ⟨_, _, hB1⟩ := h2 hbody
      obtain ⟨_, _, hB2⟩ := h2 hB1
      obtain ⟨_, _, hB3⟩ := h2 hB2
      obtain ⟨_, _, hB4⟩ := h2 hB3
      obtain ⟨_, _, hB5⟩ := h2 hB4
      obtain ⟨_, _, hB6⟩ := h2 hB5
      obtain ⟨_, _, hB7⟩ := h2 hB6
      have hp : G.IsPartialColoring cfg.κ χ := (h1 hB7).2.1.proper
      rw [Assn.pure_of_holds hp, one_mul]
      have hle_ds : _ ≤ coloringDS w cH cfg G χ ds :=
        Assn.le_iSup_of uL (Assn.le_iSup_of vL (Assn.le_iSup_of degL
          (Assn.le_iSup_of activeL (Assn.le_iSup_of phiL (Assn.le_iSup_of actLen le_rfl)))))
      exact (noDebt_coloringDS w cH cfg G χ ds) h' c' (hle_ds h' c' hbody)
    rcases hpre with ⟨h₁, _, c₁, _, _, _, _, hL, _⟩
    rcases hL with ⟨h₂, _, c₂, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨h₃, _, c₃, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨h₄, _, c₄, _, _, _, _, hL4, _⟩
    rcases hL4 with ⟨h₅, _, c₅, _, _, _, _, hL5, _⟩
    rcases hL5 with ⟨_, hds, _, cds, _, _, _, _, hCDS⟩
    rcases hcds_prop hds cds hCDS with ⟨_, _, _, _, _, _, _, hφ, _⟩
    exact hφ.1
  have hF : G.IsVizingFan cfg.κ χ F := by
    rcases hpre with ⟨h₁, _, c₁, _, _, _, _, hL, _⟩
    rcases hL with ⟨h₂, _, c₂, _, _, _, _, hL2, _⟩
    rcases hL2 with ⟨h₃, _, c₃, _, _, _, _, hL3, _⟩
    rcases hL3 with ⟨h₄, _, c₄, _, _, _, _, hL4, _⟩
    exact (h1 hL4).2.1
  have hsteps := (G.vizing_spec hproper hF).2.1
  have hle_cr : ($ (3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) : ℤ)) ≤
      ($ (3500 * (G.vizing cfg.κ χ F).2 : ℤ)) * Assn.gc := by
    have hdiff : (0 : ℤ) ≤ 3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) -
        3500 * (G.vizing cfg.κ χ F).2 := by omega
    rw [show (3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) : ℤ) =
        3500 * (G.vizing cfg.κ χ F).2 +
        (3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) -
          3500 * (G.vizing cfg.κ χ F).2) by omega,
      Assn.credits_add]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.noDebt_credits hdiff)
  let base :=
    ⌜args = [cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
      G.IsVizingFan cfg.κ χ F ∧
      F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
      F.leaves.length ≤ csL.length ∧
      (∀ (i : ℕ) (hi : i < F.leaves.length),
        vsL.getD i 0 = F.leaves[i].vertex ∧
        esL.getD i 0 = F.leaves[i].edge ∧
        csL.getD i 0 = F.leaves[i].color)⌝ *
    coloringDS w cH cfg G χ ds *
    Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
    Assn.free outBuf 2
  have hle_base : base ≤
      ⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ outBuf,
        ⌜args = [cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
          G.IsVizingFan cfg.κ χ F ∧
          F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
          F.leaves.length ≤ csL.length ∧
          (∀ (i : ℕ) (hi : i < F.leaves.length),
            vsL.getD i 0 = F.leaves[i].vertex ∧
            esL.getD i 0 = F.leaves[i].edge ∧
            csL.getD i 0 = F.leaves[i].color)⌝ *
        coloringDS w cH cfg G χ ds *
        Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
        Assn.free outBuf 2 :=
    Assn.le_iSup_of cH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf
      (Assn.le_iSup_of cBuf (Assn.le_iSup_of outBuf le_rfl))))
  have hstep_le : base * ($ (3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) : ℤ)) ≤
      (⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ outBuf,
        ⌜args = [cH, F.center, F.prime, F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
          G.IsVizingFan cfg.κ χ F ∧
          F.leaves.length ≤ vsL.length ∧ F.leaves.length ≤ esL.length ∧
          F.leaves.length ≤ csL.length ∧
          (∀ (i : ℕ) (hi : i < F.leaves.length),
            vsL.getD i 0 = F.leaves[i].vertex ∧
            esL.getD i 0 = F.leaves[i].edge ∧
            csL.getD i 0 = F.leaves[i].color)⌝ *
        coloringDS w cH cfg G χ ds *
        Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list cBuf csL *
        Assn.free outBuf 2) * ($ (3500 * (G.vizing cfg.κ χ F).2 : ℤ)) * Assn.gc := by
    calc base * ($ (3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1) : ℤ))
        ≤ base * (($ (3500 * (G.vizing cfg.κ χ F).2 : ℤ)) * Assn.gc) :=
          Assn.mul_le_mul_of_le le_rfl hle_cr
      _ = base * ($ (3500 * (G.vizing cfg.κ χ F).2 : ℤ)) * Assn.gc := by ac_rfl
      _ ≤ _ := Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le hle_base le_rfl) le_rfl
  exact hstep_le h c hpre

end Vizing.FanProg
