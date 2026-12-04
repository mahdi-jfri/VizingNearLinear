module

public import Vizing.FanProg.MultiVizingHelpers
public import Vizing.FanProg.MultiFanProg
public import Vizing.FanProg.RotateChain
public import Vizing.DS9.AltPathFlip
public import WordRAM.Syntax

/-!
# Multigraph `Vizing(F)` chain and end-to-end edge extension (Appendix A.1)

Implements and verifies multigraph Vizing chain execution (`EdgeGraph.multiVizing` in
`Vizing/Multi/MultiVizingChain.lean`) and end-to-end multigraph edge extension on `ColoringDS`:

* `multiVizingProg`: checks triviality via `multiFindTrivialColorProg`; if trivial, rotates
  `F.parentChain (k - 1)` via `rotateMultiChainProg`; otherwise finds `(c, j)` via
  `multiFindRepeatProg`, flips `G.multiVizingPath cCfg.κ χ F` via `altPathFlip`, and rotates
  `F.parentChain (k - 1)` (Case 2, `y = v_j`) or `F.parentChain j` (Case 1, `y ≠ v_j`) via
  `rotateMultiChainProg`.
* `multiVizingProg_omeets`: proves the final coloring is `(G.multiVizing cCfg.κ χ F).1`, preserves
  `DictPreservesNonPhi`, leaves `(vBuf, eBuf, pBuf, cBuf)` unchanged, returns `seenColor` and
  `outBuf` zeroed, and runs in `3500 * |P| + 1900 * G.deg F.center + 200 * mu + 2200` oracle steps
  (`O(Δ + |P| + 1)`).
* `clearMultiFanBufsProg`: zeroes the four fan buffers `(vBuf, eBuf, pBuf, cBuf)` back to
  `Assn.free` in `50 * vCap + 35 * cCap + 50` steps (`O(vCap + cCap + 1)`).
* `multiVizingExtendEdgeProg`, `multiVizingExtendEdgeProg_refund_omeets`, and
  `multiVizingExtendEdgeProg_omeets`: composes `colFirstEnd`, `colOtherEnd`, `colMissing`,
  `multiVizingFanProg`, `multiVizingProg`, and `clearMultiFanBufsProg` to extend a partial
  coloring of a multigraph to an uncolored edge `e` in `O(vCap + cCap + |P| + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### Local pure helpers -/

private theorem parentChainVertices_last_eq_m {F : MultiVizingFan ℕ ℕ}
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

private theorem deg_le_m_of_edges_range {G : EdgeGraph ℕ ℕ} {m u : ℕ}
    (hE : G.edges = Finset.range m) : G.deg u ≤ m := by
  calc G.deg u
      = (G.incident u).card := rfl
    _ ≤ G.edges.card := Finset.card_le_card fun e he => (EdgeGraph.mem_incident.mp he).1
    _ = m := by rw [hE, Finset.card_range]

private theorem cs_all_bounds_of_bufs {G : EdgeGraph ℕ ℕ} {κ mu : ℕ} {χ : ℕ → Option ℕ}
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

/-! ### `multiVizingProg`: multigraph `Vizing(F)` on `ColoringDS` -/

/-- **Multigraph `Vizing(F)` (Appendix A.1)** on `ColoringDS`: given a multigraph Vizing fan `F`
with center `u`, prime color `alpha`, `k` leaves, and `mu` missing colors per leaf stored in
`(vBuf, eBuf, pBuf, cBuf)`, plus zeroed scratch buffers `seenColor[0..κ]` and `outBuf[0..1]`
(both returned zeroed), updates `coloringDS` to `(G.multiVizing cCfg.κ χ F).1`. -/
wram_def multiVizingProg (fFindTriv fFindRep fAltPathFlip fRotChain : ℕ)
    (cH, u, alpha, k, mu, vBuf, eBuf, pBuf, cBuf, seenColor, outBuf) {
  km1 := k - 1
  lastOff := km1 * mu
  cTriv := fFindTriv(cH, u, cBuf, lastOff, mu)
  if 0 < cTriv {
    dummy := fRotChain(cH, km1, cTriv, eBuf, pBuf)
    return 0
  }
  cRep := fFindRep(cBuf, km1, mu, seenColor, outBuf)
  j := mem[outBuf + 1]
  y := fAltPathFlip(cH, u, alpha, cRep, outBuf)
  mem[outBuf] := 0
  mem[outBuf + 1] := 0
  vj := mem[vBuf + j]
  if y == vj {
    dummy := fRotChain(cH, km1, cRep, eBuf, pBuf)
  } else {
    dummy := fRotChain(cH, j, cRep, eBuf, pBuf)
  }
  return 0
}

/-- Specification of `multiVizingProg`: updates `coloringDS` from `χ` to
`(G.multiVizing cCfg.κ χ F).1`, preserves `DictPreservesNonPhi`, leaves `(vBuf, eBuf, pBuf, cBuf)`
unchanged, and returns `seenColor[0..κ]` and `outBuf[0..1]` zeroed (`Assn.free`). -/
def multiVizingSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      MultiVizingFan ℕ ℕ × ℕ × List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, F, mu, vsL, esL, psL, csL) args ds =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        G.IsMultiVizingFan cCfg.κ mu χ F ∧
        MultiFanBufs F mu vsL esL psL csL⌝ *
      coloringDS w cH cCfg G χ ds *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2
  post := fun (cCfg, G, χ, F, mu, vsL, esL, psL, csL) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ) (seenColor : ℕ) (outBuf : ℕ),
      ⌜args = [cH, F.center, F.prime, F.leaves.length, mu,
          vBuf, eBuf, pBuf, cBuf, seenColor, outBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G (G.multiVizing cCfg.κ χ F).1 ds' *
      Assn.list vBuf vsL * Assn.list eBuf esL * Assn.list pBuf psL * Assn.list cBuf csL *
      Assn.free seenColor (cCfg.κ + 1) * Assn.free outBuf 2

/-- Correctness and `O(deg(u) + mu + |P| + 1)` oracle-time bound for `multiVizingProg`. -/
theorem multiVizingProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFindTriv fFindRep fAltPathFlip fRotChain : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiVizingProg fFindTriv fFindRep fAltPathFlip fRotChain))
    (isPriv : ℕ → Bool)
    (hTriv : OMeets (rdictOracle w dp isPriv) w p fFindTriv
      ((multiFindTrivialColorSpec w).withCost fun x _ => 115 * x.2.2.2.2.2.1 + 35))
    (hRep : OMeets (rdictOracle w dp isPriv) w p fFindRep
      (((multiFindRepeatSpec w).withCost fun x _ =>
        95 * (x.1 * x.2.1) + 70 * x.2.1 + 120).toOSpec DictState))
    (hFlip : OMeets (rdictOracle w dp isPriv) w p fAltPathFlip
      ((altPathFlipSpec w).withCost fun x _ =>
        let (cCfg, G, χ, x0, a, b, _, _) := x
        3500 * (G.maxAltPath cCfg.κ χ a b x0).length + 1900))
    (hRot : OMeets (rdictOracle w dp isPriv) w p fRotChain
      ((rotateMultiChainSpec w).withCost fun (_, _, _, F, targetIdx, _, _, _) _ =>
        1715 * (F.parentChain targetIdx).length + 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingSpec w).withCost fun (cCfg, G, χ, F, mu, _, _, _, _) _ =>
        3500 * (G.multiVizingPath cCfg.κ χ F).length + 1900 * G.deg F.center + 200 * mu + 2200) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, F, mu, vsL, esL, psL, csL⟩ with hF hBufs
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
  have hdeg_le_m : G.deg F.center ≤ cCfg.m := deg_le_m_of_edges_range hE
  have hkm1_mul_deg : (F.leaves.length - 1) * mu ≤ G.deg F.center - 1 :=
    hF.length_sub_one_mul_le_deg_sub_one hproper
  have hkm1_mul_w : (F.leaves.length - 1) * mu < 2 ^ w := by
    have := hW.m_lt; omega
  have hsplit_len : (F.leaves.length - 1) * mu + mu = F.leaves.length * mu := by
    have h : F.leaves.length = (F.leaves.length - 1) + 1 := by omega
    conv_rhs => rw [h, Nat.add_mul, Nat.one_mul]
  have hcs_all : ∀ q < F.leaves.length * mu, 1 ≤ csL.getD q 0 ∧ csL.getD q 0 ≤ cCfg.κ :=
    cs_all_bounds_of_bufs hF hBufs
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
  sep_step; subst hkm1
  sep_step; subst hlastOff
  sep_step from (cCfg, G, χ, F.center, (F.leaves.length - 1) * mu, mu, csL) with htriv_zero htriv_pos
  obtain ⟨htriv_iff, htriv_some⟩ := multiFindTrivialColor_eq hF hBufs htriv_zero htriv_pos
  sep_step
  · -- Trivial branch (`0 < cTriv`).
    obtain ⟨htriv, hcTriv_eq⟩ := htriv_some hcond
    obtain ⟨hvc, hc_u, hc_last, hmv_eq⟩ := multiVizing_trivial_validChain hF htriv
    have hc_le_κ : cTriv ≤ cCfg.κ := (EdgeGraph.mem_miss.mp (hcTriv_eq ▸ hc_u)).1.2
    have hrot_miss : 0 < cTriv →
        cTriv ∈ G.miss cCfg.κ χ F.center ∧
        ∀ h : F.leaves.length - 1 < F.leaves.length,
          cTriv ∈ G.miss cCfg.κ χ (F.leaves[F.leaves.length - 1]'h).vertex := fun _ => by
      refine ⟨hcTriv_eq ▸ hc_u, fun _ => ?_⟩
      rw [hcTriv_eq, ← parentChainVertices_last_eq_m hpar hkm1_lt]
      exact hc_last
    have hch_le : (F.parentChain (F.leaves.length - 1)).length ≤ G.deg F.center :=
      le_trans (F.parentChain_length_le hpar hkm1_lt) (by omega)
    sep_step
    sep_step from (cCfg, G, χ, F, F.leaves.length - 1, cTriv, esL, psL) with hpres
    have hχ'_eq :
        (if cTriv = 0 then EdgeGraph.rotateMultiFan χ F (F.leaves.length - 1)
         else Function.update (EdgeGraph.rotateMultiFan χ F (F.leaves.length - 1))
           (F.leaves.getD (F.leaves.length - 1) ⟨0, 0, ∅, 0⟩).edge (some cTriv)) =
        (G.multiVizing cCfg.κ χ F).1 := by
      rw [ite_eq_right_iff.mpr fun h => absurd h (by omega),
        List.getD_eq_getElem _ _ hkm1_lt, hcTriv_eq, ← hmv_eq]
    rw [hχ'_eq]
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
    have hα_ne_c : F.prime ≠ cRep := fun heq => hc_not_u (hcRep_eq ▸ heq ▸ hF.prime_miss)
    have hP_eq_max : G.maxAltPath cCfg.κ χ F.prime cRep F.center = P := by
      rw [hcRep_eq]; simp only [hP_def, EdgeGraph.multiVizingPath, hnt, ↓reduceIte, hc_def]
    have hy_eq_max : G.maxAltPathEnd cCfg.κ χ F.prime cRep F.center = yEnd := by
      rw [hcRep_eq]; simp only [hyEnd_def, EdgeGraph.multiVizingPathEnd, hnt, ↓reduceIte, hc_def]
    have hmiss_or : F.prime ∈ G.miss cCfg.κ χ F.center ∨ cRep ∈ G.miss cCfg.κ χ F.center :=
      Or.inl hF.prime_miss
    sep_step
    sep_step from (cCfg, G, χ, F.center, F.prime, cRep, cRep, rep) with hpres1 hy_eq
    have hy_val : y = yEnd := hy_eq.trans hy_eq_max
    rw [hP_eq_max]
    sep_step; sep_step
    sep_apply (show (outBuf ↦ 0) * (outBuf + 1 ↦ 0) = Assn.free outBuf 2 from (free_two outBuf).symm)
    have hvs_len : F.leaves.length ≤ vsL.length := hBufs.vs_len
    have hvj_eq : vsL[rep]'(by omega) = (F.leaves[rep]'hj_lt_F).vertex := by
      have h1 := hBufs.vs_eq rep hj_lt_F
      rwa [List.getD_eq_getElem vsL 0 (by omega)] at h1
    sep_step
    rw [hvj_eq, hy_val]
    sep_step
    · -- Case 2: `yEnd = v_j`, rotate `F.parentChain (k - 1)` with `cRep`.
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
          rw [← parentChainVertices_last_eq_m hpar hkm1_lt]
          exact hc_last2
      have hch_le : (F.parentChain (F.leaves.length - 1)).length ≤ G.deg F.center :=
        le_trans (F.parentChain_length_le hpar hkm1_lt) (by omega)
      have hvc2' : G.IsValidRotationChain cCfg.κ (flipPath χ F.prime cRep P) F.center
          (F.parentChainVertices (F.leaves.length - 1)) (F.parentChainEdges (F.leaves.length - 1)) := by
        rwa [hcRep_eq]
      sep_step from (cCfg, G, flipPath χ F.prime cRep P, F, F.leaves.length - 1, cRep, esL, psL)
        with hpres2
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
      sep_run
    · -- Case 1: `yEnd ≠ v_j`, rotate `F.parentChain j` with `cRep`.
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
            have := parentChainVertices_last_eq_m hpar
              (targetIdx := G.multiVizingRepeatIndex cCfg.κ χ F) (by omega)
            simpa [hrep_eq] using this
          rwa [← hlast_eq]
      have hch_le : (F.parentChain rep).length ≤ G.deg F.center :=
        le_trans (F.parentChain_length_le hpar hj_lt_F) (by omega)
      have hvc1' : G.IsValidRotationChain cCfg.κ (flipPath χ F.prime cRep P) F.center
          (F.parentChainVertices rep) (F.parentChainEdges rep) := by
        simpa [hcRep_eq, hrep_eq] using hvc1
      sep_step from (cCfg, G, flipPath χ F.prime cRep P, F, rep, cRep, esL, psL)
        with hpres2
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
      sep_run

/-! ### `clearMultiFanBufsProg`: zeroing the four fan buffers back to `Assn.free` -/

/-- Zero `vBuf[0..vCap-1]`, `eBuf[0..vCap-1]`, `pBuf[0..vCap-1]`, and `cBuf[0..cCap-1]` back to
`Assn.free`. -/
wram_def clearMultiFanBufsProg (vBuf, eBuf, pBuf, cBuf, vCap, cCap) {
  for i in 0 .. vCap {
    mem[vBuf + i] := 0
    mem[eBuf + i] := 0
    mem[pBuf + i] := 0
  }
  for j in 0 .. cCap {
    mem[cBuf + j] := 0
  }
  return 0
}

/-- Specification of `clearMultiFanBufsProg`. -/
def clearMultiFanBufsSpec :
    Spec (List ℕ × List ℕ × List ℕ × List ℕ) where
  pre := fun (vL, eL, pL, cL) args =>
    ⨆ (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ),
      ⌜args = [vBuf, eBuf, pBuf, cBuf, vL.length, cL.length] ∧
        eL.length = vL.length ∧ pL.length = vL.length⌝ *
      Assn.list vBuf vL * Assn.list eBuf eL * Assn.list pBuf pL * Assn.list cBuf cL
  post := fun (vL, _eL, _pL, cL) args r =>
    ⨆ (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ),
      ⌜args = [vBuf, eBuf, pBuf, cBuf, vL.length, cL.length] ∧ r = 0⌝ *
      Assn.free vBuf vL.length * Assn.free eBuf vL.length *
      Assn.free pBuf vL.length * Assn.free cBuf cL.length

private theorem set_zero_prefix {xs : List ℕ} {i : ℕ} (hi : i < xs.length) :
    (List.replicate i 0 ++ xs.drop i).set i 0 =
      List.replicate (i + 1) 0 ++ xs.drop (i + 1) := by
  have hrep : (List.replicate i 0).length = i := List.length_replicate
  rw [List.set_append, ite_eq_right_iff.mpr (by omega), hrep, Nat.sub_self]
  cases hd : xs.drop i with
  | nil =>
    have hlen : (xs.drop i).length = 0 := by rw [hd]; rfl
    rw [List.length_drop] at hlen; omega
  | cons x rest =>
    have hdrop1 : xs.drop (i + 1) = rest := by
      have h1 : xs.drop (i + 1) = (xs.drop i).tail := List.drop_add_one_eq_tail_drop
      rw [hd] at h1; exact h1
    rw [hdrop1, List.set_cons_zero, List.replicate_succ', List.append_assoc, List.singleton_append]

theorem clearMultiFanBufsProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w)
    (hp : p.procs[f]? = some clearMultiFanBufsProg) :
    MeetsPriv w p f (clearMultiFanBufsSpec.withCost fun (vL, _, _, cL) _ =>
      50 * vL.length + 35 * cL.length + 50) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨vL, eL, pL, cL⟩ with heL hpL
  sep_words
  sep_apply (show Assn.list vBuf vL = Assn.list vBuf (List.replicate 0 0 ++ vL.drop 0) by simp).le
  sep_apply (show Assn.list eBuf eL = Assn.list eBuf (List.replicate 0 0 ++ eL.drop 0) by simp).le
  sep_apply (show Assn.list pBuf pL = Assn.list pBuf (List.replicate 0 0 ++ pL.drop 0) by simp).le
  sep_for (fun i =>
    ⟨[vBuf, eBuf, pBuf, cBuf, vL.length, cL.length, i, 0],
      (),
      i ≤ vL.length,
      40 * (vL.length - i) + 35 * cL.length + 35,
      [Assn.list vBuf (List.replicate i 0 ++ vL.drop i),
        Assn.list eBuf (List.replicate i 0 ++ eL.drop i),
        Assn.list pBuf (List.replicate i 0 ++ pL.drop i),
        Assn.list cBuf cL]⟩)
  · have hv_step := set_zero_prefix (xs := vL) (i := i) hhi
    have he_step := set_zero_prefix (xs := eL) (i := i) (by omega)
    have hp_step := set_zero_prefix (xs := pL) (i := i) (by omega)
    sep_run
  · have hv_fin : List.replicate vL.length 0 ++ vL.drop vL.length = List.replicate vL.length 0 := by
      simp
    have he_fin : List.replicate vL.length 0 ++ eL.drop vL.length = List.replicate vL.length 0 := by
      rw [List.drop_of_length_le (by omega), List.append_nil]
    have hp_fin : List.replicate vL.length 0 ++ pL.drop vL.length = List.replicate vL.length 0 := by
      rw [List.drop_of_length_le (by omega), List.append_nil]
    rw [hv_fin, he_fin, hp_fin]
    sep_apply (show Assn.list cBuf cL = Assn.list cBuf (List.replicate 0 0 ++ cL.drop 0) by simp).le
    sep_for (fun j =>
      ⟨[vBuf, eBuf, pBuf, cBuf, vL.length, cL.length, vL.length, j],
        (),
        j ≤ cL.length,
        25 * (cL.length - j) + 15,
        [Assn.list vBuf (List.replicate vL.length 0),
          Assn.list eBuf (List.replicate vL.length 0),
          Assn.list pBuf (List.replicate vL.length 0),
          Assn.list cBuf (List.replicate j 0 ++ cL.drop j)]⟩)
    · have hc_step := set_zero_prefix (xs := cL) hhi
      sep_run
    · have hc_fin : List.replicate cL.length 0 ++ cL.drop cL.length = List.replicate cL.length 0 := by
        simp
      rw [hc_fin]
      unfold Assn.free
      sep_run

/-! ### `multiVizingExtendEdgeProg`: end-to-end multigraph edge extension (Lemma A.3 + multigraph Lemma 4.2) -/

/-- End-to-end multigraph edge-extension procedure on `ColoringDS`: given an uncolored edge `e`,
extracts endpoints `(u, v)` and prime color `α ∈ miss_χ(u)`, builds a multigraph Vizing fan `F`
via `multiVizingFanProg`, extends `χ` to `e` via `multiVizingProg`, and restores all scratch
buffers back to `Assn.free`. -/
wram_def multiVizingExtendEdgeProg
    (fFirstEnd fOtherEnd fMissing fMultiFan fMultiVizing fClearBufs : ℕ)
    (cH, e, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf) {
  u := fFirstEnd(cH, e)
  v := fOtherEnd(cH, e, u)
  alpha := fMissing(cH, u)
  k := fMultiFan(cH, u, v, e, mu, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar)
  r := fMultiVizing(cH, u, alpha, k, mu, vBuf, eBuf, pBuf, cBuf, seenColor, outBuf)
  dummy := fClearBufs(vBuf, eBuf, pBuf, cBuf, vCap, cCap)
  return 0
}

/-- Precondition body (without time credits) of `multiVizingExtendEdgeProg`. -/
def multiVizingExtendEdgePreBody (w : ℕ) (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (e mu vCap cCap qCap : ℕ) (args : List ℕ) (ds : DictState) : Assn :=
  ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
    (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ),
    ⌜args = [cH, e, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
        seenVertex, seenColor, qCol, qPar, outBuf] ∧
      cCfg.mode = .multi ∧
      (∀ x y : ℕ, G.mult x y ≤ mu) ∧
      e ∈ G.edges ∧ χ e = none ∧
      (∀ x < cCfg.n, G.deg x + mu ≤ cCfg.κ) ∧
      (∀ x ∈ G.ends e, G.deg x ≤ vCap ∧ G.deg x + mu ≤ cCap ∧ G.deg x ≤ qCap)⌝ *
    coloringDS w cH cCfg G χ ds *
    Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
    Assn.free cBuf cCap *
    Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
    Assn.free qCol qCap * Assn.free qPar qCap * Assn.free outBuf 2

/-- Postcondition witness (without refund credits) of `multiVizingExtendEdgeProg`. -/
def multiVizingExtendEdgePostWitness (w : ℕ) (cCfg : ColoringCfg) (G : EdgeGraph ℕ ℕ)
    (χ : ℕ → Option ℕ) (e mu vCap cCap qCap : ℕ) (args : List ℕ) (ds : DictState)
    (r : ℕ) (ds' : DictState)
    (cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar outBuf : ℕ)
    (F : MultiVizingFan ℕ ℕ) : Assn :=
  ⌜args = [cH, e, mu, vCap, cCap, vBuf, eBuf, pBuf, cBuf,
      seenVertex, seenColor, qCol, qPar, outBuf] ∧
    r = 0 ∧
    G.IsMultiVizingFan cCfg.κ mu χ F ∧
    (∀ h, F.firstEdge h = e) ∧
    G.ExtendsToEdge cCfg.κ χ (G.multiVizing cCfg.κ χ F).1 e ∧
    (G.uncolored (G.multiVizing cCfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card ∧
    (G.multiVizingPath cCfg.κ χ F).length ≤ min cCfg.m cCfg.n ∧
    DictPreservesNonPhi ds ds'⌝ *
  coloringDS w cH cCfg G (G.multiVizing cCfg.κ χ F).1 ds' *
  Assn.free vBuf vCap * Assn.free eBuf vCap * Assn.free pBuf vCap *
  Assn.free cBuf cCap *
  Assn.free seenVertex cCfg.n * Assn.free seenColor (cCfg.κ + 1) *
  Assn.free qCol qCap * Assn.free qPar qCap * Assn.free outBuf 2

/-- Specification of `multiVizingExtendEdgeProg` with exact path-length credit refund
`$ (3500 * (min cCfg.m cCfg.n - |P|))` in the postcondition. -/
def multiVizingExtendEdgeRefundSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, G, χ, e, mu, vCap, cCap, qCap) args ds =>
    multiVizingExtendEdgePreBody w cCfg G χ e mu vCap cCap qCap args ds *
      $ (3000 * vCap + 600 * cCap + 3500 * min cCfg.m cCfg.n + 3500 : ℕ)
  post := fun (cCfg, G, χ, e, mu, vCap, cCap, qCap) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (F : MultiVizingFan ℕ ℕ),
      multiVizingExtendEdgePostWitness w cCfg G χ e mu vCap cCap qCap args ds r ds'
        cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar outBuf F *
      $ (3500 * (min cCfg.m cCfg.n - (G.multiVizingPath cCfg.κ χ F).length) : ℕ)

/-- Clean `NoDebt` specification of `multiVizingExtendEdgeProg` (dropping refund credits). -/
def multiVizingExtendEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, G, χ, e, mu, vCap, cCap, qCap) args ds =>
    multiVizingExtendEdgePreBody w cCfg G χ e mu vCap cCap qCap args ds
  post := fun (cCfg, G, χ, e, mu, vCap, cCap, qCap) args ds r ds' =>
    ⨆ (cH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (pBuf : ℕ) (cBuf : ℕ)
      (seenVertex : ℕ) (seenColor : ℕ) (qCol : ℕ) (qPar : ℕ) (outBuf : ℕ)
      (F : MultiVizingFan ℕ ℕ),
      multiVizingExtendEdgePostWitness w cCfg G χ e mu vCap cCap qCap args ds r ds'
        cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar outBuf F

/-- Verification of `multiVizingExtendEdgeProg` with exact path-length credit refund. -/
theorem multiVizingExtendEdgeProg_refund_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFirstEnd fOtherEnd fMissing fMultiFan fMultiVizing fClearBufs : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fMultiFan fMultiVizing fClearBufs))
    (isPriv : ℕ → Bool)
    (hFirst : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFan : OMeets (rdictOracle w dp isPriv) w p fMultiFan
      ((multiVizingFanSpec w).withCost fun (_, G, _, u, _, _, _, mu, _, _, _) _ =>
        990 * G.deg u + 350 * mu + 960))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fMultiVizing
      ((multiVizingSpec w).withCost fun (cCfg, G, χ, F, mu, _, _, _, _) _ =>
        3500 * (G.multiVizingPath cCfg.κ χ F).length + 1900 * G.deg F.center + 200 * mu + 2200))
    (hClear : OMeets (rdictOracle w dp isPriv) w p fClearBufs
      ((clearMultiFanBufsSpec.withCost fun (vL, _, _, cL) _ =>
        50 * vL.length + 35 * cL.length + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f (multiVizingExtendEdgeRefundSpec w) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  unfold multiVizingExtendEdgeRefundSpec multiVizingExtendEdgePreBody
  sep_enter ⟨cCfg, G, χ, e, mu, vCap, cCap, qCap⟩ with hmode hμ he hnone hdeg hcaps
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  sep_apply coloringDS_le_ends w cH cCfg G χ ds
  have hends_lt : ∀ e' ∈ G.edges, ∀ x ∈ G.ends e', x < cCfg.n := by assumption
  have he_lt_m : e < cCfg.m := Finset.mem_range.mp (hE ▸ he)
  sep_step from (cCfg, G, χ, ds) with hu_mem hu_lt
  sep_step from (cCfg, G, χ, ds) with hends hv_lt _
  have hmu_pos : 1 ≤ mu :=
    le_trans (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hends⟩⟩) (hμ u v)
  have hu_act : u ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he hu_mem hu_lt
  have hu_deg_κ : G.deg u + 1 ≤ cCfg.κ := by have := hdeg u hu_lt; omega
  obtain ⟨hu_vCap, hu_cCap, hu_qCap⟩ := hcaps u hu_mem
  sep_step from (cCfg, G, χ, ds) with hα_inter
  have hα : alpha ∈ G.miss cCfg.κ χ u := (Finset.mem_inter.mp hα_inter).1
  sep_step from (cCfg, G, χ, u, v, e, alpha, mu, vCap, cCap, qCap) with
    hF hFc hFp hFfirst _ heL_len hpL_len hBufs
  have hu_eq : u = F.center := hFc.symm
  have hα_eq : alpha = F.prime := hFp.symm
  rw [hu_eq, hα_eq]
  sep_step from (cCfg, G, χ, F, mu, vL, eL, pL, cL) with hpres
  sep_step from (vL, eL, pL, cL)
  have hP_le : (G.multiVizingPath cCfg.κ χ F).length ≤ min cCfg.m cCfg.n :=
    multiVizingPath_length_le_min hproper hE hends_lt hF
  have hvspec := EdgeGraph.multiVizing_spec hproper hF
  have hext : G.ExtendsToEdge cCfg.κ χ (G.multiVizing cCfg.κ χ F).1 e := by
    have h := hvspec.1; rwa [(hFfirst hF.nonempty).2] at h
  have hcard : (G.uncolored (G.multiVizing cCfg.κ χ F).1).card + 1 ≤ (G.uncolored χ).card := by
    have he_uncol : e ∈ G.uncolored χ := EdgeGraph.mem_uncolored.mpr ⟨he, hnone⟩
    have hsub : G.uncolored (G.multiVizing cCfg.κ χ F).1 ⊆ G.uncolored χ \ {e} :=
      hext.uncolored_subset
    have hle := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he_uncol),
      Finset.card_singleton] at hle
    have hpos : 1 ≤ (G.uncolored χ).card := Finset.card_pos.mpr ⟨e, he_uncol⟩
    omega
  have hdeg_eq : G.deg F.center = G.deg u := by rw [hFc]
  sep_step
  unfold multiVizingExtendEdgePostWitness
  sep_exists cH, vBuf, eBuf, pBuf, cBuf, seenVertex, seenColor, qCol, qPar, outBuf, F

/-- Clean `NoDebt` specification for `multiVizingExtendEdgeProg` with cost
`3000 * vCap + 600 * cCap + 3500 * min cCfg.m cCfg.n + 3500`. -/
theorem multiVizingExtendEdgeProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fFirstEnd fOtherEnd fMissing fMultiFan fMultiVizing fClearBufs : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (multiVizingExtendEdgeProg fFirstEnd fOtherEnd fMissing fMultiFan fMultiVizing fClearBufs))
    (isPriv : ℕ → Bool)
    (hFirst : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOther : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hMiss : OMeets (rdictOracle w dp isPriv) w p fMissing
      (((colMissingSpec w).withCost fun _ _ => 80).toOSpec DictState))
    (hFan : OMeets (rdictOracle w dp isPriv) w p fMultiFan
      ((multiVizingFanSpec w).withCost fun (_, G, _, u, _, _, _, mu, _, _, _) _ =>
        990 * G.deg u + 350 * mu + 960))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fMultiVizing
      ((multiVizingSpec w).withCost fun (cCfg, G, χ, F, mu, _, _, _, _) _ =>
        3500 * (G.multiVizingPath cCfg.κ χ F).length + 1900 * G.deg F.center + 200 * mu + 2200))
    (hClear : OMeets (rdictOracle w dp isPriv) w p fClearBufs
      ((clearMultiFanBufsSpec.withCost fun (vL, _, _, cL) _ =>
        50 * vL.length + 35 * cL.length + 50).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((multiVizingExtendEdgeSpec w).withCost fun (cCfg, _, _, _, _, vCap, cCap, _) _ =>
        3000 * vCap + 600 * cCap + 3500 * min cCfg.m cCfg.n + 3500) := by
  refine (multiVizingExtendEdgeProg_refund_omeets hf hp isPriv hFirst hOther hMiss hFan hViz hClear).conseq
    (fun _ _ _ => Assn.le_mul_gc _) ?_
  rintro ⟨cCfg, G, χ, e, mu, vCap, cCap, qCap⟩ args ds r ds'
  simp only [OSpec.withCost, multiVizingExtendEdgeRefundSpec, multiVizingExtendEdgeSpec]
  refine iSup_le fun cH => iSup_le fun vBuf => iSup_le fun eBuf => iSup_le fun pBuf =>
    iSup_le fun cBuf => iSup_le fun seenVertex => iSup_le fun seenColor => iSup_le fun qCol =>
    iSup_le fun qPar => iSup_le fun outBuf => iSup_le fun F => ?_
  have hcr : ($ ((3500 * (min cCfg.m cCfg.n - (G.multiVizingPath cCfg.κ χ F).length) : ℕ) : ℤ)) ≤ Assn.gc :=
    Assn.noDebt_credits (Nat.cast_nonneg _)
  have hw_le : multiVizingExtendEdgePostWitness w cCfg G χ e mu vCap cCap qCap args ds r ds'
      cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar outBuf F ≤
      ⨆ cH, ⨆ vBuf, ⨆ eBuf, ⨆ pBuf, ⨆ cBuf, ⨆ seenVertex, ⨆ seenColor, ⨆ qCol, ⨆ qPar, ⨆ outBuf,
        ⨆ F, multiVizingExtendEdgePostWitness w cCfg G χ e mu vCap cCap qCap args ds r ds'
          cH vBuf eBuf pBuf cBuf seenVertex seenColor qCol qPar outBuf F :=
    Assn.le_iSup_of cH (Assn.le_iSup_of vBuf (Assn.le_iSup_of eBuf (Assn.le_iSup_of pBuf
      (Assn.le_iSup_of cBuf (Assn.le_iSup_of seenVertex (Assn.le_iSup_of seenColor
        (Assn.le_iSup_of qCol (Assn.le_iSup_of qPar (Assn.le_iSup_of outBuf
          (Assn.le_iSup_of F le_rfl))))))))))
  exact Assn.mul_le_mul_of_le hw_le hcr

end Vizing.FanProg
