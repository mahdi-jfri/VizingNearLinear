module

public import Vizing.FanProg.MultiVizingProg
public import Vizing.FanProg.MultiUAvoidFanProg
public import Vizing.FanProg.VizingUProg
public import WordRAM.Module
public import WordRAM.Syntax

/-!
# Multigraph `Vizing(F)` on `(ColoringDS, UCompDS)` with damaged-component query (Lemma A.6, part 2)

Implements and verifies Lemma A.6 part 2 (`vizing-for-multi.tex`, lines 66–75;
`EdgeGraph.multiVizingDamagedQuery` and `EdgeGraph.lemma_A_6` in `Vizing/Multi/MultiUAvoid.lean`)
on synchronized `(ColoringDS, UCompDS)`, and packages the non-recursive `Module String` bundles for
multigraph fans and chains:

* `multiVizingDamagedQueryProg`: executes `EdgeGraph.multiVizing` synchronized across
  `(ColoringDS, UCompDS)` via `altPathFlipU` and `rotateMultiChainUProg`, then performs a single
  `uFindComponent` / `vizingQueryColorProg` query for `G.multiVizingDamagedQuery cCfg.κ χ F`,
  returning `dam = id + 1` (or `0` if none).
* `multiVizingDamagedQueryProg_omeets`: proves exact correctness without requiring `G.IsSeparable`,
  in `5200 * |P| + 2750 * G.deg F.center + 200 * mu + 3150` oracle steps (`O(Δ + |P| + 1)`).
* `lemmaA6Part2Spec` and `lemma_A_6_part2_prog`: combines `multiVizingDamagedQueryProg_omeets` with
  `EdgeGraph.lemma_A_6`, proving `(G.damagedSet cCfg.κ χ' (U.erase (.edge uEdge))).card ≤ 1` and
  `∀ g ∈ damagedSet, 0 < dam ∧ idMap (dam - 1) = some g`.
* `multiFanCommonMod`, `multiFanCommonMod_noRand`, `multiFanProgMod`, `multiFanProgMod_noRand`,
  `multiFanProgUMod`, `multiFanProgUMod_noRand`: non-recursive `WordRAM.Module String` bundles for
  the shared multigraph helpers, `ColoringDS`-only, and `(ColoringDS, UCompDS)` multigraph
  fan/chain procedures (with `multiFanProgMod` and `multiFanProgUMod` linked against
  `multiFanCommonMod` and `fanCommonMod`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### Local pure helpers -/

private theorem parentChainVertices_last_eq_u {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length) :
    (F.parentChainVertices targetIdx)[(F.parentChainVertices targetIdx).length - 1]'(by
      rw [F.parentChainVertices_length hp htarget]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx); omega) =
      (F.leaves[targetIdx]'htarget).vertex := by
  have hlen := F.parentChainVertices_length hp htarget
  have hpos : 0 < (F.parentChain targetIdx).length :=
    List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx)
  rw [F.parentChainVertices_getElem hp htarget (t := (F.parentChainVertices targetIdx).length - 1)
    (by omega)]
  have hlast : (F.parentChain targetIdx)[(F.parentChainVertices targetIdx).length - 1]'(by omega) =
      targetIdx := by
    have hidx : (F.parentChainVertices targetIdx).length - 1 = (F.parentChain targetIdx).length - 1 := by
      omega
    simp only [hidx, ← List.getLast_eq_getElem (F.parentChain_ne_nil targetIdx),
      F.parentChain_getLast]
  simp only [hlast]

private theorem deg_le_m_u {G : EdgeGraph ℕ ℕ} {m u : ℕ}
    (hE : G.edges = Finset.range m) : G.deg u ≤ m := by
  calc G.deg u
      = (G.incident u).card := rfl
    _ ≤ G.edges.card := Finset.card_le_card fun e he => (EdgeGraph.mem_incident.mp he).1
    _ = m := by rw [hE, Finset.card_range]

private theorem cs_all_bounds_u {G : EdgeGraph ℕ ℕ} {κ mu : ℕ} {χ : ℕ → Option ℕ}
    {F : MultiVizingFan ℕ ℕ} {vsL esL psL csL : List ℕ}
    (hF : G.IsMultiVizingFan κ mu χ F)
    (hBufs : MultiFanBufs F mu vsL esL psL csL) :
    ∀ p < F.leaves.length * mu, 1 ≤ csL.getD p 0 ∧ csL.getD p 0 ≤ κ := by
  have hmu_pos : 0 < mu := hF.mu_pos
  intro p hp
  have hi : p / mu < F.leaves.length := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hp)
  have hmod : p % mu < mu := Nat.mod_lt p hmu_pos
  have hp_eq : p / mu * mu + p % mu = p := by rw [Nat.mul_comm]; exact Nat.div_add_mod p mu
  have hmem : csL.getD p 0 ∈ (F.leaves[p / mu]'hi).colors := by
    have h := hBufs.cs_getD_mem hi hmod
    rwa [hp_eq] at h
  exact (EdgeGraph.mem_miss.mp (hF.leaf_colors_miss _ (List.getElem_mem hi) hmem)).1

/-! ### `multiVizingDamagedQueryProg`: multigraph `Vizing(F)` on `(ColoringDS, UCompDS)` + query -/

/-- **Multigraph `Vizing(F)` + Lemma A.6 damaged-component query** on `(ColoringDS, UCompDS)`:
executes `EdgeGraph.multiVizing` synchronized across `coloringDS` and `uCompDS` via `altPathFlipU`
and `rotateMultiChainUProg`, then returns `dam = uFindComponent(uH, q.1, q.2)` for
`q = G.multiVizingDamagedQuery cCfg.κ χ F`. -/
wram_def multiVizingDamagedQueryProg
    (fFindTriv fFindRep fAltPathFlipU fRotChainU fFindComp fQueryCol : ℕ)
    (cH, uH, u, alpha, k, mu, vBuf, eBuf, pBuf, cBuf, seenColor, outBuf) {
  km1 := k - 1
  lastOff := km1 * mu
  cTriv := fFindTriv(cH, u, cBuf, lastOff, mu)
  if 0 < cTriv {
    dummy := fRotChainU(cH, uH, km1, cTriv, eBuf, pBuf)
    dam := fFindComp(uH, u, cTriv)
    return dam
  }
  cRep := fFindRep(cBuf, km1, mu, seenColor, outBuf)
  j := mem[outBuf + 1]
  y := fAltPathFlipU(cH, uH, u, alpha, cRep, outBuf)
  plen := mem[outBuf + 1]
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  vj := mem[vBuf + j]
  if y == vj {
    dummy := fRotChainU(cH, uH, km1, cRep, eBuf, pBuf)
    dam := fQueryCol(uH, y, plen, alpha, cRep)
    return dam
  } else {
    dummy := fRotChainU(cH, uH, j, cRep, eBuf, pBuf)
    dam := fQueryCol(uH, y, plen, alpha, cRep)
    return dam
  }
}

/-- Specification of `multiVizingDamagedQueryProg`: updates both `coloringDS` and `uCompDS` from
`χ` to `(G.multiVizing cCfg.κ χ F).1`, preserves `DictPreservesNonPhi`, returns `seenColor[0..κ]`
and `outBuf[0..1]` zeroed, and returns `dam` satisfying `EdgeGraph.IsFindComponentResult U q.1 q.2`
for `q = G.multiVizingDamagedQuery cCfg.κ χ F`. Does not require `G.IsSeparable`. -/
def multiVizingDamagedQuerySpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      MultiVizingFan ℕ ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, F, mu, vsL, esL, psL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        G.IsMultiVizingFan cCfg.κ mu χ F ∧
        MultiFanBufs F mu vsL esL psL csL⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2
  post := fun (cCfg, uCfg, G, χ, U, idMap, F, mu, vsL, esL, psL, csL) args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      let q := G.multiVizingDamagedQuery cCfg.κ χ F
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult U q.1 q.2 (if dam = 0 then none else idMap (dam - 1)) ∧
        (0 < dam → ∃ g, idMap (dam - 1) = some g ∧ g ∈ U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < cCfg.m) ∧
        (dam = 0 → ∀ g ∈ U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH cCfg G (G.multiVizing cCfg.κ χ F).1 ds' *
      uCompDS w uH cCfg uCfg G (G.multiVizing cCfg.κ χ F).1 U idMap ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2

/-- Correctness and `O(deg(u) + mu + |P| + 1)` oracle-time bound for
`multiVizingDamagedQueryProg`. -/
theorem multiVizingDamagedQueryProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFindTriv fFindRep fAltPathFlipU fRotChainU fFindComp fQueryCol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingDamagedQueryProg fFindTriv fFindRep fAltPathFlipU fRotChainU fFindComp fQueryCol))
    (isPriv : ℕ → Bool)
    (hTriv : OMeets (rdictOracle w dp isPriv) w p fFindTriv
      ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hRep : OMeets (rdictOracle w dp isPriv) w p fFindRep
      (((multiFindRepeatSpec w).withCost fun x _ =>
        95 * (x.1 * x.2.1) + 70 * x.2.1 + 120).toOSpec DictState))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fAltPathFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotU : OMeets (rdictOracle w dp isPriv) w p fRotChainU
      ((rotateMultiChainUSpec w).withCost fun (_, _, _, _, _, _, F, targetIdx, _, _, _) _ =>
        2565 * (F.parentChain targetIdx).length + 45))
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hQueryCol : OMeets (rdictOracle w dp isPriv) w p fQueryCol
      ((vizingQueryColorSpec w).withCost fun _ _ => 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingDamagedQuerySpec w).withCost fun (cCfg, _, G, χ, _, _, F, mu, _, _, _, _) _ =>
        5200 * (G.multiVizingPath cCfg.κ χ F).length + 2750 * G.deg F.center + 200 * mu + 3150) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, F, mu, vsL, esL, psL, csL⟩ with hF hBufs
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  sep_apply coloringDS_le_ends w cH cCfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n := by assumption
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hF.nonempty
  have hkm1_lt : F.leaves.length - 1 < F.leaves.length := by omega
  have hmu_pos : 0 < mu := hF.mu_pos
  have hu_lt : F.center < cCfg.n := by
    have hm0 := hF.leaf_edges_mem F.leaves[0] (List.getElem_mem hk_pos)
    exact hends_lt _ hm0.1 _ (hm0.2 ▸ Sym2.mem_mk_left _ _)
  have hdeg_le_m : G.deg F.center ≤ cCfg.m := deg_le_m_u hE
  have hkm1_mul_deg : (F.leaves.length - 1) * mu ≤ G.deg F.center - 1 :=
    hF.length_sub_one_mul_le_deg_sub_one hproper
  have hkm1_mul_w : (F.leaves.length - 1) * mu < 2 ^ w := by
    have := hW.m_lt; omega
  have hsplit_len : (F.leaves.length - 1) * mu + mu = F.leaves.length * mu := by
    have h : F.leaves.length = (F.leaves.length - 1) + 1 := by omega
    conv_rhs => rw [h, Nat.add_mul, Nat.one_mul]
  have hcs_all : ∀ q < F.leaves.length * mu, 1 ≤ csL.getD q 0 ∧ csL.getD q 0 ≤ cCfg.κ :=
    cs_all_bounds_u hF hBufs
  have hlast_bounds : ∀ t < mu,
      1 ≤ csL.getD ((F.leaves.length - 1) * mu + t) 0 ∧
      csL.getD ((F.leaves.length - 1) * mu + t) 0 ≤ cCfg.κ :=
    fun t ht => hcs_all _ (by omega)
  have hpar : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun r hr hpos => hF.parent_lt hr hpos
  have hlen_le_deg : F.leaves.length ≤ G.deg F.center := hF.length_le_deg
  have hbuf_ep : ∀ (i : ℕ) (hi : i < F.leaves.length),
      esL.getD i 0 = F.leaves[i].edge ∧ psL.getD i 0 = F.leaves[i].parent :=
    fun i hi => ⟨hBufs.es_eq i hi, hBufs.ps_eq i hi⟩
  have hcs_len : F.leaves.length * mu ≤ csL.length := hBufs.cs_len
  have hes_len : F.leaves.length ≤ esL.length := hBufs.es_len
  have hps_len : F.leaves.length ≤ psL.length := hBufs.ps_len
  have hα_lt_w : F.prime < 2 ^ w := by
    have := (EdgeGraph.mem_miss.mp hF.prime_miss).1; have := hW.κ_lt; omega
  sep_step; subst hkm1
  sep_step; subst hlastOff
  sep_step from (cCfg, G, χ, F.center, (F.leaves.length - 1) * mu, mu, csL) with htriv_zero htriv_pos
  obtain ⟨htriv_iff, htriv_some⟩ := multiFindTrivialColor_eq hF hBufs htriv_zero htriv_pos
  sep_step
  · -- Trivial branch (`0 < cTriv`).
    obtain ⟨htriv, hcTriv_eq⟩ := htriv_some hcond
    obtain ⟨hvc, hc_u, hc_last, hmv_eq⟩ := multiVizing_trivial_validChain hF htriv
    have hc_le_κ : cTriv ≤ cCfg.κ := (EdgeGraph.mem_miss.mp (hcTriv_eq ▸ hc_u)).1.2
    have hq_eq : G.multiVizingDamagedQuery cCfg.κ χ F = (F.center, cTriv) := by
      rw [hcTriv_eq]; simp only [EdgeGraph.multiVizingDamagedQuery, htriv, ↓reduceIte]
    have hrot_miss : 0 < cTriv →
        cTriv ∈ G.miss cCfg.κ χ F.center ∧
        ∀ h : F.leaves.length - 1 < F.leaves.length,
          cTriv ∈ G.miss cCfg.κ χ (F.leaves[F.leaves.length - 1]'h).vertex := fun _ => by
      refine ⟨hcTriv_eq ▸ hc_u, fun _ => ?_⟩
      rw [hcTriv_eq, ← parentChainVertices_last_eq_u hpar hkm1_lt]
      exact hc_last
    have hch_le : (F.parentChain (F.leaves.length - 1)).length ≤ G.deg F.center :=
      le_trans (F.parentChain_length_le hpar hkm1_lt) (by omega)
    rw [hq_eq]
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, F, F.leaves.length - 1, cTriv, esL, psL) with hpres
    have hχ'_eq :
        (if cTriv = 0 then EdgeGraph.rotateMultiFan χ F (F.leaves.length - 1)
         else Function.update (EdgeGraph.rotateMultiFan χ F (F.leaves.length - 1))
           (F.leaves.getD (F.leaves.length - 1) ⟨0, 0, ∅, 0⟩).edge (some cTriv)) =
        (G.multiVizing cCfg.κ χ F).1 := by
      rw [ite_eq_right_iff.mpr fun h => absurd h (by omega),
        List.getD_eq_getElem _ _ hkm1_lt, hcTriv_eq, ← hmv_eq]
    rw [hχ'_eq]
    sep_step
    sep_step from (cCfg, uCfg, G, (G.multiVizing cCfg.κ χ F).1, U, idMap)
    sep_run
  · -- Non-trivial branch (`cTriv = 0`).
    have hcTriv0 : cTriv = 0 := by omega
    have hnt : ¬ F.IsTrivial G cCfg.κ χ := htriv_iff.mp hcTriv0
    have hkm1_plus_eq : (F.leaves.length - 1 + 1) * mu = F.leaves.length * mu := by
      rw [Nat.sub_add_cancel hk_pos]
    have hrep_bounds : ∀ q < (F.leaves.length - 1 + 1) * mu,
        1 ≤ csL.getD q 0 ∧ csL.getD q 0 < cCfg.κ + 1 := fun q hq => by
      have h := hcs_all q (hkm1_plus_eq ▸ hq); omega
    have hrep_div := multiFanBufs_init_div_eq hF hBufs
    sep_step
    sep_apply (show Assn.free outBuf 2 = (outBuf ↦ 0) * (outBuf + 1 ↦ 0) from free_two outBuf)
    sep_step from (F.leaves.length - 1, mu, cCfg.κ + 1, csL, 0, 0) with hrep_zero hrep_pos
    obtain ⟨hcRep_eq, hrep_eq, hrep_lt⟩ := multiFindRepeat_eq hF hnt hBufs hrep_zero hrep_pos
    have hj_lt_F : rep < F.leaves.length := by omega
    obtain ⟨hP_spec, hP_ne, hc_not_u, hc_Icc, hα_Icc⟩ := EdgeGraph.multiVizingPath_spec hproper hF hnt
    set c := G.multiVizingColor cCfg.κ χ F with hc_def
    set P := G.multiVizingPath cCfg.κ χ F with hP_def
    set yEnd := G.multiVizingPathEnd cCfg.κ χ F with hyEnd_def
    have hα_bounds : 1 ≤ F.prime ∧ F.prime ≤ cCfg.κ := Finset.mem_Icc.mp hα_Icc
    have hc_bounds : 1 ≤ cRep ∧ cRep ≤ cCfg.κ := by rw [hcRep_eq]; exact Finset.mem_Icc.mp hc_Icc
    have hcRep_lt_w : cRep < 2 ^ w := by have := hW.κ_lt; omega
    have hα_ne_c : F.prime ≠ cRep := fun heq => hc_not_u (hcRep_eq ▸ heq ▸ hF.prime_miss)
    have hP_eq_max : G.maxAltPath cCfg.κ χ F.prime cRep F.center = P := by
      rw [hcRep_eq]; simp only [hP_def, EdgeGraph.multiVizingPath, hnt, ↓reduceIte, hc_def]
    have hy_eq_max : G.maxAltPathEnd cCfg.κ χ F.prime cRep F.center = yEnd := by
      rw [hcRep_eq]; simp only [hyEnd_def, EdgeGraph.multiVizingPathEnd, hnt, ↓reduceIte, hc_def]
    have hy_lt_n : yEnd < cCfg.n := multiVizingPathEnd_lt_n hproper hends_lt hF hnt
    have hq_parity : G.multiVizingDamagedQuery cCfg.κ χ F =
        (yEnd, if P.length % 2 = 1 then F.prime else cRep) := by
      rw [hcRep_eq]; exact multiVizingDamagedQuery_eq_parity hproper hF hnt
    have hmiss_or : F.prime ∈ G.miss cCfg.κ χ F.center ∨ cRep ∈ G.miss cCfg.κ χ F.center :=
      Or.inl hF.prime_miss
    sep_step
    sep_step from (cCfg, uCfg, G, χ, U, idMap, F.center, F.prime, cRep, cRep, rep) with hpres1 hy_eq
    have hy_val : y = yEnd := hy_eq.trans hy_eq_max
    rw [hP_eq_max]
    sep_step
    sep_step; sep_step
    sep_apply (show (outBuf ↦ 0) * (outBuf + 1 ↦ 0) = Assn.free outBuf 2 from (free_two outBuf).symm)
    have hvs_len : F.leaves.length ≤ vsL.length := hBufs.vs_len
    have hvj_eq : vsL[rep]'(by omega) = (F.leaves[rep]'hj_lt_F).vertex := by
      have h1 := hBufs.vs_eq rep hj_lt_F
      rwa [List.getD_eq_getElem vsL 0 (by omega)] at h1
    sep_step
    rw [hvj_eq, hy_val]
    sep_step
    · -- Case 2: `yEnd = v_j`, rotate `F.parentChain (k - 1)` with `cRep`, then query `vizingQueryColor`.
      have hy_case2 : yEnd = (F.leaves[G.multiVizingRepeatIndex cCfg.κ χ F]'(by omega)).vertex := by
        simpa [hrep_eq] using hcond_1
      obtain ⟨hvc2, hc_u2, hc_last2, hmv2⟩ := multiVizing_case2_validChain hproper hF hnt hy_case2
      have hrot_miss2 : 0 < cRep →
          cRep ∈ G.miss cCfg.κ (flipPath χ F.prime cRep P) F.center ∧
          ∀ h : F.leaves.length - 1 < F.leaves.length,
            cRep ∈ G.miss cCfg.κ (flipPath χ F.prime cRep P) (F.leaves[F.leaves.length - 1]'h).vertex :=
        fun _ => by
          rw [hcRep_eq]
          refine ⟨hc_u2, fun _ => ?_⟩
          rw [← parentChainVertices_last_eq_u hpar hkm1_lt]
          exact hc_last2
      have hch_le : (F.parentChain (F.leaves.length - 1)).length ≤ G.deg F.center :=
        le_trans (F.parentChain_length_le hpar hkm1_lt) (by omega)
      have hvc2' : G.IsValidRotationChain cCfg.κ (flipPath χ F.prime cRep P) F.center
          (F.parentChainVertices (F.leaves.length - 1)) (F.parentChainEdges (F.leaves.length - 1)) := by
        rwa [hcRep_eq]
      rw [hq_parity]
      sep_step from (cCfg, uCfg, G, flipPath χ F.prime cRep P, U, idMap, F,
        F.leaves.length - 1, cRep, esL, psL) with hpres2
      have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
      have hχ'_eq :
          (if cRep = 0 then EdgeGraph.rotateMultiFan (flipPath χ F.prime cRep P) F (F.leaves.length - 1)
           else Function.update
             (EdgeGraph.rotateMultiFan (flipPath χ F.prime cRep P) F (F.leaves.length - 1))
             (F.leaves.getD (F.leaves.length - 1) ⟨0, 0, ∅, 0⟩).edge (some cRep)) =
          (G.multiVizing cCfg.κ χ F).1 := by
        rw [ite_eq_right_iff.mpr fun h => absurd h (by omega),
          List.getD_eq_getElem _ _ hkm1_lt, hcRep_eq, ← hmv2]
      rw [hχ'_eq]
      sep_step from (cCfg, uCfg, G, (G.multiVizing cCfg.κ χ F).1, U, idMap)
      sep_run
    · -- Case 1: `yEnd ≠ v_j`, rotate `F.parentChain j` with `cRep`, then query `vizingQueryColor`.
      have hy_case1 : yEnd ≠ (F.leaves[G.multiVizingRepeatIndex cCfg.κ χ F]'(by omega)).vertex := by
        simpa [hrep_eq] using hcond_1
      obtain ⟨hvc1, hc_u1, hc_last1, hmv1⟩ := multiVizing_case1_validChain hproper hF hnt hy_case1
      have hrot_miss1 : 0 < cRep →
          cRep ∈ G.miss cCfg.κ (flipPath χ F.prime cRep P) F.center ∧
          ∀ h : rep < F.leaves.length,
            cRep ∈ G.miss cCfg.κ (flipPath χ F.prime cRep P) (F.leaves[rep]'h).vertex :=
        fun _ => by
          rw [hcRep_eq]
          refine ⟨hc_u1, fun _ => ?_⟩
          have hlast_eq : (F.parentChainVertices (G.multiVizingRepeatIndex cCfg.κ χ F))[
              (F.parentChainVertices (G.multiVizingRepeatIndex cCfg.κ χ F)).length - 1]'(by
                rw [F.parentChainVertices_length hpar (by omega)]
                have := List.length_pos_iff.mpr
                  (F.parentChain_ne_nil (G.multiVizingRepeatIndex cCfg.κ χ F))
                omega) =
              (F.leaves[rep]'hj_lt_F).vertex := by
            have := parentChainVertices_last_eq_u hpar
              (targetIdx := G.multiVizingRepeatIndex cCfg.κ χ F) (by omega)
            simpa [hrep_eq] using this
          rwa [← hlast_eq]
      have hch_le : (F.parentChain rep).length ≤ G.deg F.center :=
        le_trans (F.parentChain_length_le hpar hj_lt_F) (by omega)
      have hvc1' : G.IsValidRotationChain cCfg.κ (flipPath χ F.prime cRep P) F.center
          (F.parentChainVertices rep) (F.parentChainEdges rep) := by
        simpa [hcRep_eq, hrep_eq] using hvc1
      rw [hq_parity]
      sep_step from (cCfg, uCfg, G, flipPath χ F.prime cRep P, U, idMap, F,
        rep, cRep, esL, psL) with hpres2
      have hpres_tot : DictPreservesNonPhi ds ds_2 := hpres1.trans hpres2
      have hχ'_eq :
          (if cRep = 0 then EdgeGraph.rotateMultiFan (flipPath χ F.prime cRep P) F rep
           else Function.update
             (EdgeGraph.rotateMultiFan (flipPath χ F.prime cRep P) F rep)
             (F.leaves.getD rep ⟨0, 0, ∅, 0⟩).edge (some cRep)) =
          (G.multiVizing cCfg.κ χ F).1 := by
        rw [ite_eq_right_iff.mpr fun h => absurd h (by omega), List.getD_eq_getElem _ _ hj_lt_F]
        simpa [hcRep_eq, hrep_eq] using hmv1.symm
      rw [hχ'_eq]
      sep_step from (cCfg, uCfg, G, (G.multiVizing cCfg.κ χ F).1, U, idMap)
      sep_run

/-! ### Lemma A.6, part 2 (Word-RAM form) -/

/-- Specification of **Lemma A.6, part 2 (`multiVizingDamagedQueryProg`)**: calling multigraph
`Vizing(F)` on a `U`-avoiding multigraph Vizing fan `F` of `uEdge ∈ U` updates
`(coloringDS, uCompDS)` to `(G.multiVizing cCfg.κ χ F).1`, damages at most one u-component in
`U \ {uEdge}`, and returns `dam` identifying any damaged u-component
(`0 < dam ∧ idMap (dam - 1) = some g`). -/
def lemmaA6Part2Spec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × MultiVizingFan ℕ ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, mu, vsL, esL, psL, csL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        G.IsSeparable cCfg.κ χ U ∧ UComponent.edge uEdge ∈ U ∧
        G.IsMultiUAvoiding cCfg.κ mu χ U F ∧ EdgeGraph.IsMultiVizingFanOfUEdge F uEdge ∧
        MultiFanBufs F mu vsL esL psL csL⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, F, mu, vsL, esL, psL, csL) args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenColor : ℕ) (outBuf : ℕ),
      let q := G.multiVizingDamagedQuery cCfg.κ χ F
      ⌜args = [cH, uH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult U q.1 q.2 (if dam = 0 then none else idMap (dam - 1)) ∧
        (0 < dam → ∃ g, idMap (dam - 1) = some g ∧ g ∈ U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < cCfg.m) ∧
        (dam = 0 → ∀ g ∈ U, g.colorAt q.1 ≠ some q.2) ∧
        (G.damagedSet cCfg.κ (G.multiVizing cCfg.κ χ F).1 (U.erase (.edge uEdge))).card ≤ 1 ∧
        (∀ g ∈ G.damagedSet cCfg.κ (G.multiVizing cCfg.κ χ F).1 (U.erase (.edge uEdge)),
          0 < dam ∧ idMap (dam - 1) = some g)⌝ *
      coloringDS w cH cCfg G (G.multiVizing cCfg.κ χ F).1 ds' *
      uCompDS w uH cCfg uCfg G (G.multiVizing cCfg.κ χ F).1 U idMap ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2

/-- **Lemma A.6, part 2 (Word-RAM form)**: calling `multiVizingDamagedQueryProg` on a `U`-avoiding
multigraph Vizing fan `F` of `uEdge ∈ U` runs in
`5200 * |P| + 2750 * G.deg F.center + 200 * mu + 3150` (`O(Δ + |P| + 1)`) oracle steps, damages at
most one u-component in `U \ {uEdge}`, and returns its slot ID `+ 1` whenever one is damaged. -/
theorem lemma_A_6_part2_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFindTriv fFindRep fAltPathFlipU fRotChainU fFindComp fQueryCol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingDamagedQueryProg fFindTriv fFindRep fAltPathFlipU fRotChainU fFindComp fQueryCol))
    (isPriv : ℕ → Bool)
    (hTriv : OMeets (rdictOracle w dp isPriv) w p fFindTriv
      ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hRep : OMeets (rdictOracle w dp isPriv) w p fFindRep
      (((multiFindRepeatSpec w).withCost fun x _ =>
        95 * (x.1 * x.2.1) + 70 * x.2.1 + 120).toOSpec DictState))
    (hFlipU : OMeets (rdictOracle w dp isPriv) w p fAltPathFlipU
      ((altPathFlipUSpec w).withCost fun x _ =>
        let (cCfg, _, G, χ, _, _, x0, a, b, _, _) := x
        5200 * (G.maxAltPath cCfg.κ χ a b x0).length + 2750))
    (hRotU : OMeets (rdictOracle w dp isPriv) w p fRotChainU
      ((rotateMultiChainUSpec w).withCost fun (_, _, _, _, _, _, F, targetIdx, _, _, _) _ =>
        2565 * (F.parentChain targetIdx).length + 45))
    (hFind : OMeets (rdictOracle w dp isPriv) w p fFindComp
      ((uFindComponentSpec w).withCost fun _ _ => 55))
    (hQueryCol : OMeets (rdictOracle w dp isPriv) w p fQueryCol
      ((vizingQueryColorSpec w).withCost fun _ _ => 90)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((lemmaA6Part2Spec w).withCost fun (cCfg, _, G, χ, _, _, _, F, mu, _, _, _, _) _ =>
        5200 * (G.multiVizingPath cCfg.κ χ F).length + 2750 * G.deg F.center + 200 * mu + 3150) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hbase :=
    multiVizingDamagedQueryProg_omeets hf hp isPriv hTriv hRep hFlipU hRotU hFind hQueryCol
  rw [OMeets, hO] at hbase ⊢
  obtain ⟨body, hbody, htri⟩ := hbase
  refine ⟨body, hbody, ?_⟩
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, F, mu, vsL, esL, psL, csL⟩ args ds₀
  intro st ds ω h hfH c hP hd hin hok hw
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  rcases hP with ⟨h₁, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, hspec⟩
  simp only [OSpec.withCost, lemmaA6Part2Spec] at hspec
  rcases hspec with ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, hI, hCr⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨uH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨vBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨eBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨pBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨seenColor, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨outBuf, hI⟩
  rcases hI with ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', hI1', hout⟩
  rcases hI1' with ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', hI3', hseen⟩
  rcases hI3' with ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', hI5', hcbuf⟩
  rcases hI5' with ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', hI7', hpbuf⟩
  rcases hI7' with ⟨hI9, hI10, cI9, cI10, hdisj5, hun5, hc5', hI9', hebuf⟩
  rcases hI9' with ⟨hI11, hI12, cI11, cI12, hdisj6, hun6, hc6', hI11', hvbuf⟩
  rcases hI11' with ⟨hI13, hI14, cI13, cI14, hdisj7, hun7, hc7', hI13', huds⟩
  rcases hI13' with ⟨hI15, hI16, cI15, cI16, hdisj8, hun8, hc8', hP0, hcds⟩
  rcases hP0 with ⟨⟨hargs, hU, heU, hFA, hFe, hBufs⟩, rfl, hcP⟩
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
  have hA6 := (EdgeGraph.lemma_A_6 hproper hU heU hFA hFe).2
  have hpre_v : (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((multiVizingDamagedQuerySpec w).withCost fun (cCfg, _, G, χ, _, _, F, mu, _, _, _, _) _ =>
        5200 * (G.multiVizingPath cCfg.κ χ F).length + 2750 * G.deg F.center + 200 * mu + 3150).pre
        (cCfg, uCfg, G, χ, U, idMap, F, mu, vsL, esL, psL, csL) args ds₀) st.regs ds h c := by
    refine ⟨Heap.empty, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, ?_⟩
    simp only [OSpec.withCost, multiVizingDamagedQuerySpec]
    refine ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, ?_, hCr⟩
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf
      (Assn.le_iSup_of pBuf (Assn.le_iSup_of cBuf (Assn.le_iSup_of seenColor
        (Assn.le_iSup_of outBuf le_rfl))))))) hA cA ?_
    refine ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', ?_, hout⟩
    refine ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', ?_, hseen⟩
    refine ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', ?_, hcbuf⟩
    refine ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', ?_, hpbuf⟩
    refine ⟨hI9, hI10, cI9, cI10, hdisj5, hun5, hc5', ?_, hebuf⟩
    refine ⟨hI11, hI12, cI11, cI12, hdisj6, hun6, hc6', ?_, hvbuf⟩
    refine ⟨hI13, hI14, cI13, cI14, hdisj7, hun7, hc7', ?_, huds⟩
    refine ⟨Heap.empty, hI16, cI15, cI16, hdisj8, hun8, hc8', ?_, hcds⟩
    exact ⟨⟨hargs, hFA.1, hBufs⟩, rfl, hcP⟩
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htri (cCfg, uCfg, G, χ, U, idMap, F, mu, vsL, esL, psL, csL) args ds₀ st ds ω h hfH c hpre_v
      hd hin hok hw
  refine ⟨o, st', ds', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  simp only [OSpec.withCost, multiVizingDamagedQuerySpec, lemmaA6Part2Spec] at hq ⊢
  rcases hq with ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, hPost, hGC⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨uH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨vBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨eBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨pBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨seenColor', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨outBuf', hPost⟩
  rcases hPost with ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', hP1', hout'⟩
  rcases hP1' with ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', hP3', hseen'⟩
  rcases hP3' with ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', hP5', hcbuf'⟩
  rcases hP5' with ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', hP7', hpbuf'⟩
  rcases hP7' with ⟨hP9, hP10, cP9, cP10, hdisj5, hun5, hc5'', hP9', hebuf'⟩
  rcases hP9' with ⟨hP11, hP12, cP11, cP12, hdisj6, hun6, hc6'', hP11', hvbuf'⟩
  rcases hP11' with ⟨hP13, hP14, cP13, cP14, hdisj7, hun7, hc7'', hP13', huds'⟩
  rcases hP13' with ⟨hP15, hP16, cP15, cP16, hdisj8, hun8, hc8'', hQ, hcds'⟩
  rcases hQ with ⟨⟨hargs', hpres, hdam_eq, hfind, hpos, hzero⟩, rfl, hcQ⟩
  have hdam_id : ∀ g ∈ G.damagedSet cCfg.κ (G.multiVizing cCfg.κ χ F).1 (U.erase (.edge uEdge)),
      0 < o.value ∧ idMap (o.value - 1) = some g := by
    intro g hg
    have heq := hA6.2 (if o.value = 0 then none else idMap (o.value - 1)) hfind g hg
    by_cases h0 : o.value = 0
    · simp only [h0, ↓reduceIte] at heq; cases heq
    · simp only [h0, ↓reduceIte] at heq; exact ⟨by omega, heq⟩
  refine ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, ?_, hGC⟩
  refine Assn.le_iSup_of cH' (Assn.le_iSup_of uH' (Assn.le_iSup_of vBuf' (Assn.le_iSup_of eBuf'
    (Assn.le_iSup_of pBuf' (Assn.le_iSup_of cBuf' (Assn.le_iSup_of seenColor'
      (Assn.le_iSup_of outBuf' le_rfl))))))) hM cM ?_
  refine ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', ?_, hout'⟩
  refine ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', ?_, hseen'⟩
  refine ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', ?_, hcbuf'⟩
  refine ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', ?_, hpbuf'⟩
  refine ⟨hP9, hP10, cP9, cP10, hdisj5, hun5, hc5'', ?_, hebuf'⟩
  refine ⟨hP11, hP12, cP11, cP12, hdisj6, hun6, hc6'', ?_, hvbuf'⟩
  refine ⟨hP13, hP14, cP13, cP14, hdisj7, hun7, hc7'', ?_, huds'⟩
  refine ⟨Heap.empty, hP16, cP15, cP16, hdisj8, hun8, hc8'', ?_, hcds'⟩
  exact ⟨⟨hargs', hpres, hdam_eq, hfind, hpos, hzero, hA6.1, hdam_id⟩, rfl, hcQ⟩

/-! ### Non-recursive `Module String` bundles for Appendix A.1 multigraph procedures -/

/-- Common module bundling the seven shared Appendix A.1 multigraph fan/chain helpers
(`multiFindRepeat`, `multiScanRepeat`, `multiMarkInitColors`, `multiFindTrivialColor`,
`multiFanCleanup`, `multiEnqueueColors`, `multiCheckLeafColors`) in strictly non-recursive order.
Must be linked with `fanCommonMod` (placed after `multiFanCommonMod`, since `multiFindRepeat`
calls `clearSeenColors`) and `DS9`. -/
def multiFanCommonMod : Module String :=
  ⟨[("multiFindRepeat", fun idx =>
      multiFindRepeatProg (idx "multiMarkInitColors") (idx "multiScanRepeat")
        (idx "clearSeenColors")),
    ("multiScanRepeat", fun _ =>
      multiScanRepeatProg),
    ("multiMarkInitColors", fun _ =>
      multiMarkInitColorsProg),
    ("multiFindTrivialColor", fun idx =>
      multiFindTrivialColorProg (idx "colEdgeOfColor")),
    ("multiFanCleanup", fun _ =>
      multiFanCleanupProg),
    ("multiEnqueueColors", fun _ =>
      multiEnqueueColorsProg),
    ("multiCheckLeafColors", fun idx =>
      multiCheckLeafColorsProg (idx "colEdgeOfColor"))]⟩

theorem multiFanCommonMod_noRand : multiFanCommonMod.NoRand := by
  unfold multiFanCommonMod multiFindRepeatProg multiScanRepeatProg multiMarkInitColorsProg
    multiFindTrivialColorProg multiFanCleanupProg multiEnqueueColorsProg multiCheckLeafColorsProg
  wram_no_rand

/-- Module bundling the `ColoringDS`-only Appendix A.1 multigraph Vizing-fan and Vizing-chain
procedures in strictly non-recursive order (callers before callees), calling `multiFanCommonMod`
and `DS9` procedures by name. Must be linked with `multiFanCommonMod` and `fanCommonMod` (in that
order after `multiFanProgMod` for non-recursive order) and `DS9`. -/
def multiFanProgMod : Module String :=
  ⟨[("multiVizingExtendEdge", fun idx =>
      multiVizingExtendEdgeProg (idx "colFirstEnd") (idx "colOtherEnd") (idx "colMissing")
        (idx "multiVizingFan") (idx "multiVizing") (idx "clearMultiFanBufs")),
    ("clearMultiFanBufs", fun _ =>
      clearMultiFanBufsProg),
    ("multiVizing", fun idx =>
      multiVizingProg (idx "multiFindTrivialColor") (idx "multiFindRepeat")
        (idx "altPathFlip") (idx "rotateMultiChain")),
    ("rotateMultiChain", fun idx =>
      rotateMultiChainProg (idx "colSet")),
    ("multiVizingFan", fun idx =>
      multiVizingFanProg (idx "multiFanAddLeaf") (idx "multiVizingFanLoop")
        (idx "multiFanCleanup")),
    ("multiVizingFanLoop", fun idx =>
      multiVizingFanLoopProg (idx "multiFanStep")),
    ("multiFanStep", fun idx =>
      multiFanStepProg (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "multiFanAddLeaf")),
    ("multiFanAddLeaf", fun idx =>
      multiFanAddLeafProg (idx "colMultiMissingColors") (idx "multiCheckLeafColors")
        (idx "multiEnqueueColors")),
    ("colMultiMissingColors", fun idx =>
      colMultiMissingColors (idx "colDeg") (idx "colDictH")
        (idx "colCopyFirstMiss") (idx "colMultiScanLow")),
    ("colMultiScanLow", fun idx =>
      colMultiScanLow (idx "rdictLookup")),
    ("colCopyFirstMiss", fun idx =>
      colCopyFirstMiss (idx "vsetsCopyFirst"))]⟩

theorem multiFanProgMod_noRand : multiFanProgMod.NoRand := by
  unfold multiFanProgMod multiVizingExtendEdgeProg clearMultiFanBufsProg multiVizingProg
    rotateMultiChainProg multiVizingFanProg multiVizingFanLoopProg multiFanStepProg
    multiFanAddLeafProg colMultiMissingColors colMultiScanLow colCopyFirstMiss
  wram_no_rand

/-- Module bundling the `(ColoringDS, UCompDS)` Appendix A.1 multigraph Vizing-fan and Vizing-chain
procedures in strictly non-recursive order (callers before callees), calling `multiFanCommonMod`,
`fanCommonMod`, and `DS9` procedures by name. Must be linked with `multiFanCommonMod` and
`fanCommonMod` (in that order after `multiFanProgUMod` for non-recursive order) and `DS9`. -/
def multiFanProgUMod : Module String :=
  ⟨[("multiVizingDamagedQuery", fun idx =>
      multiVizingDamagedQueryProg (idx "multiFindTrivialColor") (idx "multiFindRepeat")
        (idx "altPathFlipU") (idx "rotateMultiChainU")
        (idx "uFindComponent") (idx "vizingQueryColor")),
    ("rotateMultiChainU", fun idx =>
      rotateMultiChainUProg (idx "uColSet")),
    ("uAvoidingMultiVizingFan", fun idx =>
      uAvoidingMultiVizingFanProg (idx "uMultiFanAddLeaf") (idx "uAvoidingMultiVizingFanLoop")
        (idx "multiFanCleanup")),
    ("uAvoidingMultiVizingFanLoop", fun idx =>
      uAvoidingMultiVizingFanLoopProg (idx "uMultiFanStep")),
    ("uMultiFanStep", fun idx =>
      uMultiFanStepProg (idx "colEdgeOfColor") (idx "colOtherEnd") (idx "uMultiFanAddLeaf")),
    ("uMultiFanAddLeaf", fun idx =>
      uMultiFanAddLeafProg (idx "uMultiMissingColors") (idx "multiCheckLeafColors")
        (idx "multiEnqueueColors"))]⟩

theorem multiFanProgUMod_noRand : multiFanProgUMod.NoRand := by
  unfold multiFanProgUMod multiVizingDamagedQueryProg rotateMultiChainUProg
    uAvoidingMultiVizingFanProg uAvoidingMultiVizingFanLoopProg uMultiFanStepProg
    uMultiFanAddLeafProg
  wram_no_rand

end Vizing.FanProg
