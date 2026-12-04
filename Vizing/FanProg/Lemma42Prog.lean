module

public import Vizing.FanProg.VizingFanProg
public import Vizing.FanProg.VizingProg
public import Vizing.DS9.UCompOps
public import WordRAM.Module
public import WordRAM.Syntax

/-!
# Lemma 4.2 on WordRAM programs (`vizingExtendEdgeProg`) and module bundle

Composes Algorithm 2 (`vizingFanProg`) and Algorithm 3 (`vizingProg`) on `ColoringDS` to extend a
partial coloring `χ` of a simple graph `G` to one uncolored edge `e` (Section 4, Lemma 4.2,
`prelim.tex` lines 72–87):

* `vizingExtendEdgeProg`: reads endpoints `(u, v)` of `e` via `colFirstEnd` / `colOtherEnd`, chooses
  `α ∈ miss_χ(u)` via `colMissing`, runs `vizingFanProg` followed by `vizingProg`, and zeroes the
  temporary fan buffers `vBuf[0..k-1]`, `eBuf[0..k-1]`, `cBuf[0..k-1]` back to `Assn.free`.
* `vizingExtendEdgeRefundSpec` and `vizingExtendEdgeProg_refund_omeets`: tracks the exact unused
  path-length budget `$ (3500 * (min cfg.m cfg.n - |P|))` in the postcondition.
* `vizingExtendEdgeSpec` and `vizingExtendEdgeProg_omeets`: clean `NoDebt` specification for
  callers (Wrap-Up Lemma 10.5 and Lemma C.4 Case 1) with cost `4000 * degBound + 3500 * min m n + 4200`.
* **`lemma_4_2_prog`**: direct `RunsO` statement of Lemma 4.2 on `vizingExtendEdgeProg`, proving
  `G.ExtendsToEdge cfg.κ χ χ' e` (`χ' = (G.vizing cfg.κ χ F).1` for `F = (G.vizingFan ...).1`),
  strict decrease of `|G.uncolored χ|`, zeroed scratch return, and exact step bound
  `cost ≤ 4000 * degBound + 3500 * |P| + 4200` (`O(Δ + |P| + 1)`).
* `fanProgMod` and `fanProgMod_noRand`: non-recursive `Module String` bundling the four procedures
  (needs no common fan modules, only `DS9`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-- **Lemma 4.2 combined procedure**: given an uncolored edge `e` of a simple graph in `ColoringDS`,
runs Algorithm 2 (`vizingFanProg`) followed by Algorithm 3 (`vizingProg`) to extend `χ` to `e`,
and zeroes all temporary scratch buffers (`vBuf, eBuf, cBuf, seenColor, outBuf`) before returning. -/
wram_def vizingExtendEdgeProg (fFirstEnd fOtherEnd fMissing fVizingFan fVizing : ℕ)
    (cH, e, vBuf, eBuf, cBuf, seenColor, outBuf) {
  u := fFirstEnd(cH, e)
  v := fOtherEnd(cH, e, u)
  alpha := fMissing(cH, u)
  k := fVizingFan(cH, u, v, e, vBuf, eBuf, cBuf, seenColor)
  r := fVizing(cH, u, alpha, k, vBuf, eBuf, cBuf, outBuf)
  for i in 0 .. k {
    mem[vBuf + i] := 0
    mem[eBuf + i] := 0
    mem[cBuf + i] := 0
  }
  return 0
}

/-- Precondition body (without time credits) of `vizingExtendEdgeProg`. -/
def vizingExtendEdgePreBody (w : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (e cap degBound : ℕ) (args : List ℕ) (ds : DictState) : Assn :=
  ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
    ⌜args = [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ∧
      G.IsSimple ∧ e ∈ G.edges ∧ χ e = none ∧
      (∀ x ∈ activeVerts G cfg.n, G.deg x + 1 ≤ cfg.κ) ∧
      (∀ x ∈ G.ends e, G.deg x ≤ cap) ∧
      (∀ x ∈ G.ends e, G.deg x ≤ degBound)⌝ *
    coloringDS w cH cfg G χ ds *
    Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
    Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2

/-- Postcondition body (without refund credits) of `vizingExtendEdgeProg` for a specific witness
`(u, v, α, clr, F)`. -/
def vizingExtendEdgePostWitness (w : ℕ) (cfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (e cap : ℕ) (args : List ℕ) (ds : DictState) (r : ℕ) (ds' : DictState)
    (cH vBuf eBuf cBuf seenColor outBuf u v α : ℕ) (clr : ℕ → ℕ) (F : VizingFan ℕ ℕ) : Assn :=
  ⌜args = [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ∧ r = 0 ∧
    G.ends e = s(u, v) ∧ α ∈ G.miss cfg.κ χ u ∧
    (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
    F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
    G.IsVizingFan cfg.κ χ F ∧
    G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e ∧
    (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
    (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n ∧
    DictPreservesNonPhi ds ds'⌝ *
  coloringDS w cH cfg G (G.vizing cfg.κ χ F).1 ds' *
  Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
  Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2

private theorem noDebt_vizingExtendEdgePostWitness (w : ℕ) (cfg : ColoringCfg)
    (G : EdgeGraph ℕ ℕ) (χ : ℕ → Option ℕ) (e cap : ℕ) (args : List ℕ) (ds : DictState)
    (r : ℕ) (ds' : DictState) (cH vBuf eBuf cBuf seenColor outBuf u v α : ℕ)
    (clr : ℕ → ℕ) (F : VizingFan ℕ ℕ) :
    Assn.NoDebt (vizingExtendEdgePostWitness w cfg G χ e cap args ds r ds'
      cH vBuf eBuf cBuf seenColor outBuf u v α clr F) :=
  ((((((Assn.noDebt_pure _).mul (noDebt_coloringDS _ _ _ _ _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul
    (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)).mul (Assn.noDebt_free _ _)

/-- Specification of `vizingExtendEdgeProg` with exact path-length credit refund
`$ (3500 * (min cfg.m cfg.n - |P|))` in the postcondition, witnessing exact `O(Δ + |P| + 1)`
actual execution steps. -/
def vizingExtendEdgeRefundSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, e, cap, degBound) args ds =>
    vizingExtendEdgePreBody w cfg G χ e cap degBound args ds *
      $ (4000 * degBound + 3500 * min cfg.m cfg.n + 4200 : ℕ)
  post := fun (cfg, G, χ, e, cap, _) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ)
      (u : ℕ) (v : ℕ) (α : ℕ) (clr : ℕ → ℕ) (F : VizingFan ℕ ℕ),
      vizingExtendEdgePostWitness w cfg G χ e cap args ds r ds'
        cH vBuf eBuf cBuf seenColor outBuf u v α clr F *
      $ (3500 * (min cfg.m cfg.n - (G.vizingPath cfg.κ χ F).length) : ℕ)

/-- Clean `NoDebt` specification of `vizingExtendEdgeProg` (dropping the refund credits) for callers
such as Wrap-Up (Lemma 10.5) and Lemma C.4 Case 1. -/
def vizingExtendEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ) where
  pre := fun (cfg, G, χ, e, cap, degBound) args ds =>
    vizingExtendEdgePreBody w cfg G χ e cap degBound args ds
  post := fun (cfg, G, χ, e, cap, _) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ)
      (u : ℕ) (v : ℕ) (α : ℕ) (clr : ℕ → ℕ) (F : VizingFan ℕ ℕ),
      vizingExtendEdgePostWitness w cfg G χ e cap args ds r ds'
        cH vBuf eBuf cBuf seenColor outBuf u v α clr F

/-- Verification of `vizingExtendEdgeProg` with exact path-length credit refund. -/
theorem vizingExtendEdgeProg_refund_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFirstEnd fOtherEnd fMissing fVizingFan fVizing : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fVizingFan fVizing))
    (isPriv : ℕ → Bool)
    (hFirst : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFan : OMeets (rdictOracle w dp isPriv) w p fVizingFan
      ((vizingFanSpec w).withCost fun x _ => 400 * x.2.1.deg x.2.2.2.1 + 300))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fVizing
      ((vizingSpec w).withCost fun x _ =>
        let (cfg, G, χ, F, _, _, _) := x
        3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1))) :
    OMeets (rdictOracle w dp isPriv) w p f (vizingExtendEdgeRefundSpec w) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  unfold vizingExtendEdgeRefundSpec vizingExtendEdgePreBody
  sep_enter ⟨cfg, G, χ, e, cap, degBound⟩ with hsimp he hnone hdeg hcap hdegB
  sep_words
  have hproper : G.IsPartialColoring cfg.κ χ := by assumption
  have hW : ColoringWordOk w cfg := by assumption
  have hE : G.edges = Finset.range cfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_apply coloringDS_le_ends w cH cfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cfg.n := by assumption
  have he_lt_m : e < cfg.m := Finset.mem_range.mp (hE ▸ he)
  -- Step 1: `u := fFirstEnd(cH, e)`, `v := fOtherEnd(cH, e, u)`, `alpha := fMissing(cH, u)`.
  sep_step from (cfg, G, χ, ds) with hu_mem hu_lt
  sep_step from (cfg, G, χ, ds) with hends hv_lt hvu_ne
  have hu_act : u ∈ activeVerts G cfg.n := mem_activeVerts_of_edge he hu_mem hu_lt
  have hu_deg_κ : G.deg u + 1 ≤ cfg.κ := hdeg u hu_act
  have hu_cap : G.deg u ≤ cap := hcap u hu_mem
  have hu_degB : G.deg u ≤ degBound := hdegB u hu_mem
  sep_step from (cfg, G, χ, ds) with hα_inter
  have hα : alpha ∈ G.miss cfg.κ χ u := (Finset.mem_inter.mp hα_inter).1
  -- Step 2: `k := fVizingFan(cH, u, v, e, vBuf, eBuf, cBuf, seenColor)`.
  sep_step from (cfg, G, χ, u, v, e, alpha, cap)
    with hclr_miss hF_eq hF hF_c hF_p hF_first hk_cap
  have hk_val : k = F.leaves.length := by assumption
  subst hk_val
  -- Step 3: `r := fVizing(cH, u, alpha, k, vBuf, eBuf, cBuf, outBuf)`.
  have hvbuf_len : F.leaves.length ≤ (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0).length := by
    simp [VizingFan.leafVertices]
  have hebuf_len : F.leaves.length ≤ (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).length := by
    simp [VizingFan.leafEdges]
  have hcbuf_len : F.leaves.length ≤ (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).length := by
    simp [VizingFan.leafColors]
  have hbuf_get : ∀ (i : ℕ) (hi : i < F.leaves.length),
      (F.leafVertices ++ List.replicate (cap - F.leaves.length) 0).getD i 0 = F.leaves[i].vertex ∧
      (F.leafEdges ++ List.replicate (cap - F.leaves.length) 0).getD i 0 = F.leaves[i].edge ∧
      (F.leafColors ++ List.replicate (cap - F.leaves.length) 0).getD i 0 = F.leaves[i].color := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by simp [VizingFan.leafVertices]; omega),
        List.getElem_append_left (by simp [VizingFan.leafVertices]; omega)]
      simp [VizingFan.leafVertices]
    · rw [List.getD_eq_getElem _ _ (by simp [VizingFan.leafEdges]; omega),
        List.getElem_append_left (by simp [VizingFan.leafEdges]; omega)]
      simp [VizingFan.leafEdges]
    · rw [List.getD_eq_getElem _ _ (by simp [VizingFan.leafColors]; omega),
        List.getElem_append_left (by simp [VizingFan.leafColors]; omega)]
      simp [VizingFan.leafColors]
  have hF_len_le : F.leaves.length ≤ G.deg u := hF_c ▸ hF.length_le_deg
  have hP_le_min : (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n :=
    vizingPath_length_le_min hE hends_lt hproper hF
  have hF_c_symm : u = F.center := hF_c.symm
  have hF_p_symm : alpha = F.prime := hF_p.symm
  rw [hF_c_symm, hF_p_symm]
  sep_step from (cfg, G, χ, F,
    F.leafVertices ++ List.replicate (cap - F.leaves.length) 0,
    F.leafEdges ++ List.replicate (cap - F.leaves.length) 0,
    F.leafColors ++ List.replicate (cap - F.leaves.length) 0)
  have hpres : DictPreservesNonPhi ds ds_1 := by assumption
  -- Step 4: zero `vBuf[0..k-1]`, `eBuf[0..k-1]`, `cBuf[0..k-1]` back to `Assn.free`.
  have hv_init : F.leafVertices ++ List.replicate (cap - F.leaves.length) 0 =
      List.replicate 0 0 ++ F.leafVertices.drop 0 ++ List.replicate (cap - F.leaves.length) 0 := by simp
  have he_init : F.leafEdges ++ List.replicate (cap - F.leaves.length) 0 =
      List.replicate 0 0 ++ F.leafEdges.drop 0 ++ List.replicate (cap - F.leaves.length) 0 := by simp
  have hc_init : F.leafColors ++ List.replicate (cap - F.leaves.length) 0 =
      List.replicate 0 0 ++ F.leafColors.drop 0 ++ List.replicate (cap - F.leaves.length) 0 := by simp
  rw [hv_init, he_init, hc_init]
  let refundZ : ℤ := (3500 * (min cfg.m cfg.n - (G.vizingPath cfg.κ χ F).length) : ℕ)
  sep_for (fun i =>
    ⟨[cH, e, vBuf, eBuf, cBuf, seenColor, outBuf, F.center, v, F.prime, F.leaves.length, 0, i],
      ds_1,
      i ≤ F.leaves.length,
      35 * (F.leaves.length - i) + refundZ + 10,
      [coloringDS w cH cfg G (G.vizing cfg.κ χ F).1 ds_1,
        Assn.list vBuf (List.replicate i 0 ++ F.leafVertices.drop i ++
          List.replicate (cap - F.leaves.length) 0),
        Assn.list eBuf (List.replicate i 0 ++ F.leafEdges.drop i ++
          List.replicate (cap - F.leaves.length) 0),
        Assn.list cBuf (List.replicate i 0 ++ F.leafColors.drop i ++
          List.replicate (cap - F.leaves.length) 0),
        Assn.free seenColor (cfg.κ + 1),
        Assn.free outBuf 2]⟩)
  · -- Zeroing loop body: store `0` into `vBuf[i], eBuf[i], cBuf[i]`.
    have hv_step := set_zero_prefix_replicate (xs := F.leafVertices) (cap := cap)
      (by simpa [VizingFan.leafVertices] using hhi)
    have he_step := set_zero_prefix_replicate (xs := F.leafEdges) (cap := cap)
      (by simpa [VizingFan.leafEdges] using hhi)
    have hc_step := set_zero_prefix_replicate (xs := F.leafColors) (cap := cap)
      (by simpa [VizingFan.leafColors] using hhi)
    have hvl : F.leafVertices.length = F.leaves.length := List.length_map ..
    have hel : F.leafEdges.length = F.leaves.length := List.length_map ..
    have hcl : F.leafColors.length = F.leaves.length := List.length_map ..
    rw [hvl] at hv_step; rw [hel] at he_step; rw [hcl] at hc_step
    sep_run
  · -- After zeroing loop: reassemble `Assn.free` and apply `vizing_spec`.
    have hv_fin : List.replicate F.leaves.length 0 ++ F.leafVertices.drop F.leaves.length ++
        List.replicate (cap - F.leaves.length) 0 = List.replicate cap 0 := by
      rw [List.drop_of_length_le (by simp [VizingFan.leafVertices]), List.append_nil,
        ← List.replicate_add, show F.leaves.length + (cap - F.leaves.length) = cap by omega]
    have he_fin : List.replicate F.leaves.length 0 ++ F.leafEdges.drop F.leaves.length ++
        List.replicate (cap - F.leaves.length) 0 = List.replicate cap 0 := by
      rw [List.drop_of_length_le (by simp [VizingFan.leafEdges]), List.append_nil,
        ← List.replicate_add, show F.leaves.length + (cap - F.leaves.length) = cap by omega]
    have hc_fin : List.replicate F.leaves.length 0 ++ F.leafColors.drop F.leaves.length ++
        List.replicate (cap - F.leaves.length) 0 = List.replicate cap 0 := by
      rw [List.drop_of_length_le (by simp [VizingFan.leafColors]), List.append_nil,
        ← List.replicate_add, show F.leaves.length + (cap - F.leaves.length) = cap by omega]
    rw [hv_fin, he_fin, hc_fin]
    have hvspec := G.vizing_spec hproper hF
    have hext : G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e := by
      have h := hvspec.1; rwa [(hF_first hF.nonempty).2] at h
    have hcard : (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card := by
      have he_uncol : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩
      have hsub : G.uncolored (G.vizing cfg.κ χ F).1 ⊆ G.uncolored χ \ {e} := hext.uncolored_subset
      have hle := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_uncol),
        Finset.card_singleton] at hle
      have hpos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr ⟨e, he_uncol⟩
      omega
    sep_step
    unfold vizingExtendEdgePostWitness
    rw [← Assn.free, ← Assn.free, ← Assn.free]
    sep_exists cH, vBuf, eBuf, cBuf, seenColor, outBuf, F.center, v, F.prime, clr, F
    rw [hF_c, hF_p]
    exact hF_eq
  · -- Credit check entering `for i in 0 .. k`.
    dsimp only [refundZ]
    have hdeg_eq : G.deg F.center = G.deg u := by rw [hF_c]
    omega

/-- Clean `NoDebt` specification for `vizingExtendEdgeProg` with cost
`4000 * degBound + 3500 * min cfg.m cfg.n + 4200` (giving both `O(m)` for Lemma 10.5 and
`O(Δ + n)` for Lemma C.4 Case 1). -/
theorem vizingExtendEdgeProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFirstEnd fOtherEnd fMissing fVizingFan fVizing : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fVizingFan fVizing))
    (isPriv : ℕ → Bool)
    (hFirst : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFan : OMeets (rdictOracle w dp isPriv) w p fVizingFan
      ((vizingFanSpec w).withCost fun x _ => 400 * x.2.1.deg x.2.2.2.1 + 300))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fVizing
      ((vizingSpec w).withCost fun x _ =>
        let (cfg, G, χ, F, _, _, _) := x
        3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1))) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingExtendEdgeSpec w).withCost fun x _ =>
        let (cfg, _, _, _, _, degBound) := x
        4000 * degBound + 3500 * min cfg.m cfg.n + 4200) := by
  refine (vizingExtendEdgeProg_refund_omeets hf hp isPriv hFirst hOther hMiss hFan hViz).conseq
    (fun _ _ _ => Assn.le_mul_gc _) ?_
  rintro ⟨cfg, G, χ, e, cap, degBound⟩ args ds r ds'
  simp only [OSpec.withCost, vizingExtendEdgeRefundSpec, vizingExtendEdgeSpec]
  refine iSup_le fun cH => iSup_le fun vBuf => iSup_le fun eBuf => iSup_le fun cBuf =>
    iSup_le fun seenColor => iSup_le fun outBuf => iSup_le fun u => iSup_le fun v =>
    iSup_le fun α => iSup_le fun clr => iSup_le fun F => ?_
  have hcr : ($ ((3500 * (min cfg.m cfg.n - (G.vizingPath cfg.κ χ F).length) : ℕ) : ℤ)) ≤ Assn.gc :=
    Assn.noDebt_credits (Nat.cast_nonneg _)
  have hw_le : vizingExtendEdgePostWitness w cfg G χ e cap args ds r ds'
      cH vBuf eBuf cBuf seenColor outBuf u v α clr F ≤
      ⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ cBuf, ⨆ seenColor, ⨆ outBuf,
        ⨆ u, ⨆ v, ⨆ α, ⨆ clr, ⨆ F,
          vizingExtendEdgePostWitness w cfg G χ e cap args ds r ds'
            cH vBuf eBuf cBuf seenColor outBuf u v α clr F :=
    Assn.le_iSup_of cH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf (Assn.le_iSup_of cBuf
      (Assn.le_iSup_of seenColor (Assn.le_iSup_of outBuf (Assn.le_iSup_of u
        (Assn.le_iSup_of v (Assn.le_iSup_of α (Assn.le_iSup_of clr
          (Assn.le_iSup_of F le_rfl))))))))))
  exact Assn.mul_le_mul_of_le hw_le hcr

/-- **Lemma 4.2 on WordRAM programs (`prelim.tex`, `lem:full vizing proof`)**:
Running Algorithm 2 (`vizingFanProg`) followed by Algorithm 3 (`vizingProg`) via
`vizingExtendEdgeProg` on an uncolored edge `e` of a simple graph in `ColoringDS` halts with an
extended partial coloring `χ' = (G.vizing cfg.κ χ F).1` (where `F = (G.vizingFan cfg.κ χ clr u v e α).1`)
satisfying `G.ExtendsToEdge cfg.κ χ χ' e`, returns all five scratch buffers zeroed (`Assn.free`),
preserves non-`φ'` dictionary keys, and takes at most `4000 * degBound + 3500 * |P| + 4200`
(`O(Δ + |P| + 1)`) oracle steps. -/
theorem lemma_4_2_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFirstEnd fOtherEnd fMissing fVizingFan fVizing : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fVizingFan fVizing))
    (isPriv : ℕ → Bool)
    (hFirst : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFan : OMeets (rdictOracle w dp isPriv) w p fVizingFan
      ((vizingFanSpec w).withCost fun x _ => 400 * x.2.1.deg x.2.2.2.1 + 300))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fVizing
      ((vizingSpec w).withCost fun x _ =>
        let (cfg, G, χ, F, _, _, _) := x
        3500 * (G.deg F.center + (G.vizingPath cfg.κ χ F).length + 1)))
    {cfg : ColoringCfg} {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ}
    {e cap degBound cH vBuf eBuf cBuf seenColor outBuf : ℕ}
    {ds : DictState} {st : State} {ω : ℕ → Bool} {h hfH : Heap}
    (hregs : st.regs = argRegs [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf])
    (hsimp : G.IsSimple) (he : e ∈ G.edges) (hnone : χ e = none)
    (hdeg : ∀ x ∈ activeVerts G cfg.n, G.deg x + 1 ≤ cfg.κ)
    (hcap : ∀ x ∈ G.ends e, G.deg x ≤ cap) (hdegB : ∀ x ∈ G.ends e, G.deg x ≤ degBound)
    (hmem : (coloringDS w cH cfg G χ ds *
      Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
      Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2) h 0)
    (hdisj : h.Disjoint hfH) (hin : (h.union hfH).In st.mem)
    (hok : h.AddrOkO isPriv w) (hw : WordsOk w st) :
    ∃ (st' : State) (ds' : DictState) (cost : ℕ) (h' : Heap)
      (u v α : ℕ) (clr : ℕ → ℕ) (F : VizingFan ℕ ℕ),
      RunsO (rdictOracle w dp isPriv) w p ω
        (vizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fVizingFan fVizing)
        st ds (.returned 0) st' ds' cost ∧
      G.ends e = s(u, v) ∧ α ∈ G.miss cfg.κ χ u ∧
      (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
      F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
      G.IsVizingFan cfg.κ χ F ∧
      G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e ∧
      (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
      DictPreservesNonPhi ds ds' ∧
      (∃ c' : ℤ, 0 ≤ c' ∧
        (coloringDS w cH cfg G (G.vizing cfg.κ χ F).1 ds' *
          Assn.free vBuf cap * Assn.free eBuf cap * Assn.free cBuf cap *
          Assn.free seenColor (cfg.κ + 1) * Assn.free outBuf 2) h' c') ∧
      h'.Disjoint hfH ∧ (h'.union hfH).In st'.mem ∧ h'.AddrOkO isPriv w ∧
      cost ≤ 4000 * degBound + 3500 * (G.vizingPath cfg.κ χ F).length + 4200 := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have htri := (vizingExtendEdgeProg_refund_omeets hf hp isPriv hFirst hOther hMiss hFan hViz).tri
    hO hp (cfg, G, χ, e, cap, degBound) [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ds
  let budget : ℤ := ((4000 * degBound + 3500 * min cfg.m cfg.n + 4200 : ℕ) : ℤ)
  have hpre : (⌜st.regs = argRegs [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ∧ ds = ds⌝ *
      (vizingExtendEdgeRefundSpec w).pre (cfg, G, χ, e, cap, degBound)
        [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ds) h budget := by
    rw [Assn.pure_mul_apply]
    refine ⟨⟨hregs, rfl⟩, ?_⟩
    refine ⟨h, Heap.empty, 0, budget, Heap.disjoint_empty_right h, (Heap.union_empty h).symm,
      (zero_add budget).symm, ?_, rfl, rfl⟩
    have hle : _ ≤ vizingExtendEdgePreBody w cfg G χ e cap degBound
        [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ds :=
      Assn.le_iSup_of cH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf (Assn.le_iSup_of cBuf
        (Assn.le_iSup_of seenColor (Assn.le_iSup_of outBuf le_rfl)))))
    apply hle
    rw [Assn.pure_of_holds ⟨rfl, hsimp, he, hnone, hdeg, hcap, hdegB⟩, one_mul]
    exact hmem
  obtain ⟨o, st', ds', cost, h', c', hrun, hpost, hdisj', hin', hok', hcost⟩ :=
    htri st ds ω h hfH budget hpre hdisj hin hok hw
  rcases hpost with ⟨h₁, h₂, c₁, c₂, hd12, rfl, rfl, hq, hgc⟩
  simp only [vizingExtendEdgeRefundSpec, Assn.iSup_apply] at hq
  rcases hq with ⟨cH', vBuf', eBuf', cBuf', seenColor', outBuf', u, v, α, clr, F, hqbody⟩
  rcases hqbody with ⟨hwH, hcrH, cw, ccr, hdwcr, rfl, rfl, hWpost, hcr_eq⟩
  rcases hcr_eq with ⟨rfl, rfl⟩
  rw [Heap.union_empty] at hdisj' hin' hok' hd12
  unfold vizingExtendEdgePostWitness at hWpost
  have hcw_nonneg : 0 ≤ cw :=
    noDebt_vizingExtendEdgePostWitness w cfg G χ e cap
      [cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] ds o.value ds'
      cH' vBuf' eBuf' cBuf' seenColor' outBuf' u v α clr F hwH cw hWpost
  have hc2_nonneg : 0 ≤ c₂ := hgc
  rcases hWpost with ⟨h_a, h_out, c_a, c_out, _, rfl, rfl, hW1, hOut⟩
  -- Unpack the pure fact from `vizingExtendEdgePostWitness`:
  have hWpost_full : (⌜[cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] =
        [cH', e, vBuf', eBuf', cBuf', seenColor', outBuf'] ∧ o.value = 0 ∧
      G.ends e = s(u, v) ∧ α ∈ G.miss cfg.κ χ u ∧
      (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
      F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
      G.IsVizingFan cfg.κ χ F ∧
      G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e ∧
      (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
      (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n ∧
      DictPreservesNonPhi ds ds'⌝ *
    (coloringDS w cH' cfg G (G.vizing cfg.κ χ F).1 ds' *
      Assn.free vBuf' cap * Assn.free eBuf' cap * Assn.free cBuf' cap *
      Assn.free seenColor' (cfg.κ + 1) * Assn.free outBuf' 2)) (h_a.union h_out) (c_a + c_out) := by
    have hre : (⌜[cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] =
          [cH', e, vBuf', eBuf', cBuf', seenColor', outBuf'] ∧ o.value = 0 ∧
        G.ends e = s(u, v) ∧ α ∈ G.miss cfg.κ χ u ∧
        (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
        F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
        G.IsVizingFan cfg.κ χ F ∧
        G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e ∧
        (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
        (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n ∧
        DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH' cfg G (G.vizing cfg.κ χ F).1 ds' *
      Assn.free vBuf' cap * Assn.free eBuf' cap * Assn.free cBuf' cap *
      Assn.free seenColor' (cfg.κ + 1) * Assn.free outBuf' 2) =
      (⌜[cH, e, vBuf, eBuf, cBuf, seenColor, outBuf] =
          [cH', e, vBuf', eBuf', cBuf', seenColor', outBuf'] ∧ o.value = 0 ∧
        G.ends e = s(u, v) ∧ α ∈ G.miss cfg.κ χ u ∧
        (∀ x, clr x ∈ G.miss cfg.κ χ x) ∧
        F = (G.vizingFan cfg.κ χ clr u v e α).1 ∧
        G.IsVizingFan cfg.κ χ F ∧
        G.ExtendsToEdge cfg.κ χ (G.vizing cfg.κ χ F).1 e ∧
        (G.uncolored (G.vizing cfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
        (G.vizingPath cfg.κ χ F).length ≤ min cfg.m cfg.n ∧
        DictPreservesNonPhi ds ds'⌝ *
      (coloringDS w cH' cfg G (G.vizing cfg.κ χ F).1 ds' *
        Assn.free vBuf' cap * Assn.free eBuf' cap * Assn.free cBuf' cap *
        Assn.free seenColor' (cfg.κ + 1) * Assn.free outBuf' 2)) := by ac_rfl
    rw [← hre]
    exact Assn.mul_intro (by assumption) hW1 hOut
  obtain ⟨⟨hargs_eq, hret0, hends_uv, hα_miss, hclr_miss, hF_eq, hF, hext, hcard, hP_le, hpres⟩,
    hmem'⟩ := Assn.pure_mul_apply.mp hWpost_full
  simp only [List.cons.injEq, and_true] at hargs_eq
  obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := hargs_eq
  -- `vizingExtendEdgeProg` ends with `return 0`, so `o = .returned 0`.
  have ho_eq : o = .returned 0 := by
    cases o with
    | returned val => simp only [Outcome.value] at hret0; subst hret0; rfl
    | normal =>
      exfalso
      have hseq : ∀ {s₁ s₂ st ds st' ds' k},
          RunsO (rdictOracle w dp isPriv) w p ω (s₁ ;; s₂) st ds .normal st' ds' k →
          ∃ st₁ ds₁ k₂, RunsO (rdictOracle w dp isPriv) w p ω s₂ st₁ ds₁ .normal st' ds' k₂ := by
        intro s₁ s₂ st ds st' ds' k hr
        rcases (runsO_seq_iff.mp hr) with ⟨_, _, _, hne, _⟩ | ⟨st₁, ds₁, _, k₂, _, hr₂, _⟩
        · cases hne
        · exact ⟨st₁, ds₁, k₂, hr₂⟩
      dsimp only [vizingExtendEdgeProg] at hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      obtain ⟨_, _, _, hrun⟩ := hseq hrun
      rcases (runsO_ret_iff.mp hrun) with ⟨_, _, hne, _⟩
      cases hne
  subst ho_eq
  have hdisj_w : (h_a.union h_out).Disjoint hfH := (Heap.disjoint_union_left.mp hdisj').1
  have hin_w : ((h_a.union h_out).union hfH).In st'.mem := by
    obtain ⟨hin12, hinf⟩ := (Heap.in_union hdisj').mp hin'
    obtain ⟨hinw, _⟩ := (Heap.in_union hd12).mp hin12
    exact (Heap.in_union hdisj_w).mpr ⟨hinw, hinf⟩
  refine ⟨st', ds', cost, h_a.union h_out, u, v, α, clr, F, hrun, hends_uv, hα_miss, hclr_miss,
    hF_eq, hF, hext, hcard, hpres, ⟨c_a + c_out, hcw_nonneg, hmem'⟩,
    hdisj_w, hin_w, (Heap.addrOkO_union.mp hok').1, ?_⟩
  dsimp only [budget] at hcost
  omega

/-! ### Non-recursive `Module String` for `Vizing/FanProg/` -/

/-- Module bundling the four simple-graph Vizing-fan and Vizing-chain procedures in non-recursive
order (`vizingExtendEdge` → `vizing` → `rotateTrivialFan`, `vizingFan`), calling `DS9` procedures
by name. Needs no common fan modules (only `DS9`, placed after `fanProgMod`). -/
def fanProgMod : Module String :=
  ⟨[("vizingExtendEdge", fun idx =>
      vizingExtendEdgeProg (idx "colFirstEnd") (idx "colOtherEnd") (idx "colMissing")
        (idx "vizingFan") (idx "vizing")),
    ("vizing", fun idx =>
      vizingProg (idx "colEdgeOfColor") (idx "altPathFlip") (idx "rotateTrivialFan")),
    ("rotateTrivialFan", fun idx =>
      rotateTrivialFanProg (idx "colSet")),
    ("vizingFan", fun idx =>
      vizingFanProg (idx "colMissing") (idx "colEdgeOfColor") (idx "colOtherEnd"))]⟩

theorem fanProgMod_noRand : fanProgMod.NoRand := by
  unfold fanProgMod vizingExtendEdgeProg vizingProg rotateTrivialFanProg vizingFanProg
  wram_no_rand

end Vizing.FanProg
