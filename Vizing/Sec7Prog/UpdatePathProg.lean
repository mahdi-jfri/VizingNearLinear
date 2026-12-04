module

public import Vizing.Sec7Prog.UpdatePathCase12Prog

/-!
# Algorithm 5 (`Update-Path`) on `(ColoringDS, UCompDS, FanPool)` (`Vizing/Sec7Prog/UpdatePathProg.lean`)

Implements and verifies Algorithm 5 (`Update-Path(F)`, Section 7.2, `build-ufans.tex:144–187`)
with the exact Claim 7.10 Word-RAM cost dichotomy:

* `updatePathNextEdgeProg` (`OMeets`, `80` steps): queries `colEdgeOfColor` for color
  `if plen % 2 = 0 then cLast else alpha` at `x`.
* `updatePathProg` (`OMeets`):
  - runs in `700` (`O(1)`) oracle steps when `F` is kept in `ℱ`,
  - runs in `11000 * degBound + 10600 * st.L + 24500` (`O(Δ + L)`) oracle steps when `F` is
    removed from `ℱ`,
  - produces the exact model state `(updatePath G cCfg.κ st F).1` on `(χ, U, ℱ, S)` with `pref'`
    agreeing on all surviving fans `F'' ∈ st'.ℱ`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### `updatePathNextEdgeProg`: parity-selected `colEdgeOfColor` query -/

/-- Query `colEdgeOfColor(cH, xv, if plen % 2 == 0 then cLast else alpha)` in `O(1)` time. -/
wram_def updatePathNextEdgeProg (fEdgeOfColor : ℕ) (cH, xv, plen, alpha, cLast) {
  odd := plen % 2
  if odd == 0 {
    r := fEdgeOfColor(cH, xv, cLast)
    return r
  } else {
    r := fEdgeOfColor(cH, xv, alpha)
    return r
  }
}

def updatePathNextEdgeSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ)) where
  pre := fun (cfg, G, χ) args ds =>
    ⨆ (cH : ℕ) (xv : ℕ) (plen : ℕ) (alpha : ℕ) (cLast : ℕ),
      ⌜args = [cH, xv, plen, alpha, cLast] ∧
        xv < cfg.n ∧ 1 ≤ alpha ∧ alpha ≤ cfg.κ ∧ 1 ≤ cLast ∧ cLast ≤ cfg.κ⌝ *
      coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ) args ds r ds' =>
    ⨆ (cH : ℕ) (xv : ℕ) (plen : ℕ) (alpha : ℕ) (cLast : ℕ),
      let col := if plen % 2 = 0 then cLast else alpha
      ⌜args = [cH, xv, plen, alpha, cLast] ∧ ds' = ds ∧
        (r = 0 ↔ col ∈ G.miss cfg.κ χ xv) ∧
        (∀ e, r = e + 1 ↔ e ∈ G.edges ∧ xv ∈ G.ends e ∧ χ e = some col)⌝ *
      coloringDS w cH cfg G χ ds

theorem updatePathNextEdgeProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fEdgeOfColor : ℕ}
    (hw : 2 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (updatePathNextEdgeProg fEdgeOfColor))
    (isPriv : ℕ → Bool)
    (hEdge : OMeets (rdictOracle w dp isPriv) w p fEdgeOfColor
      ((colEdgeOfColorSpec w).withCost fun _ _ => 45)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathNextEdgeSpec w).withCost fun _ _ => 80) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, G, χ⟩ with hxv hα1 hα2 hc1 hc2
  sep_words
  sep_step
  sep_step
  · sep_step from (cfg, G, χ) with hr0 hr1
    have h0 : plen % 2 = 0 := by wr_omega
    have hcol : cLast = (if plen % 2 = 0 then cLast else alpha) := by simp [h0]
    rw [hcol] at hr0 hr1
    sep_step
  · sep_step from (cfg, G, χ) with hr0 hr1
    have hne : plen % 2 ≠ 0 := by wr_omega
    have hcol : alpha = (if plen % 2 = 0 then cLast else alpha) := by simp [hne]
    rw [hcol] at hr0 hr1
    sep_step

/-! ### Pure `Invariant7_5` extension helper for Case 3 after appending `e_new` -/

private theorem inv75_extend_pref {G : EdgeGraph ℕ ℕ} {κ α : ℕ} {st : ReduceState ℕ ℕ}
    (h75 : Invariant7_5 G κ α st) {F : VizingFan ℕ ℕ} (hFmem : F ∈ st.ℱ)
    (hnext : (st.pref F).length < (G.vizingPath κ st.χ F).length)
    (heNotS : (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext ∉ st.S) :
    let e_new := (G.vizingPath κ st.χ F)[(st.pref F).length]'hnext
    let PF_new := st.pref F ++ [e_new]
    let st_ext : ReduceState ℕ ℕ :=
      { st with pref := Function.update st.pref F PF_new, S := insert e_new st.S }
    PF_new = (G.vizingPath κ st.χ F).take ((st.pref F).length + 1) ∧
    Invariant7_5 G κ α st_ext := by
  have hPF_le := (h75.pref_is_prefix F hFmem).1
  have hPF_eq := (h75.pref_is_prefix F hFmem).2
  have hPF_new_eq : st.pref F ++ [(G.vizingPath κ st.χ F)[(st.pref F).length]'hnext] =
      (G.vizingPath κ st.χ F).take ((st.pref F).length + 1) := by
    rw [List.take_succ_eq_append_getElem hnext, ← hPF_eq]
  have hPF_new_len : (st.pref F ++ [(G.vizingPath κ st.χ F)[(st.pref F).length]'hnext]).length =
      (st.pref F).length + 1 := by simp
  have hPF_new_fin : (st.pref F ++ [(G.vizingPath κ st.χ F)[(st.pref F).length]'hnext]).toFinset =
      insert ((G.vizingPath κ st.χ F)[(st.pref F).length]'hnext) (st.pref F).toFinset := by
    ext e; simp [or_comm]
  refine ⟨hPF_new_eq, ?_, ?_, ?_, h75.isSeparable, h75.card_eq, h75.uAvoiding, h75.vertexDisjoint⟩
  · intro F₁ hF₁
    by_cases h1 : F₁ = F
    · subst F₁; simp only [Function.update_self, hPF_new_len]; exact ⟨by omega, hPF_new_eq⟩
    · simp only [Function.update_of_ne h1]; exact h75.pref_is_prefix F₁ hF₁
  · intro F₁ h1 F₂ h2 hne
    by_cases hF1 : F₁ = F
    · subst F₁
      simp only [Function.update_self, Function.update_of_ne hne.symm, hPF_new_fin,
        Finset.disjoint_insert_left]
      exact ⟨fun hmem => heNotS (h75.S_eq_union ▸ Finset.mem_biUnion.mpr ⟨F₂, h2, hmem⟩),
        h75.pref_edge_disjoint F h1 F₂ h2 hne⟩
    · by_cases hF2 : F₂ = F
      · subst F₂
        simp only [Function.update_of_ne hF1, Function.update_self, hPF_new_fin,
          Finset.disjoint_insert_right]
        exact ⟨fun hmem => heNotS (h75.S_eq_union ▸ Finset.mem_biUnion.mpr ⟨F₁, h1, hmem⟩),
          h75.pref_edge_disjoint F₁ h1 F h2 hne⟩
      · simp only [Function.update_of_ne hF1, Function.update_of_ne hF2]
        exact h75.pref_edge_disjoint F₁ h1 F₂ h2 hne
  · ext e
    simp only [Finset.mem_insert, h75.S_eq_union, Finset.mem_biUnion]
    constructor
    · rintro (rfl | ⟨F₁, hF₁, heF₁⟩)
      · exact ⟨F, hFmem, by rw [Function.update_self, hPF_new_fin]; exact Finset.mem_insert_self _ _⟩
      · by_cases h1 : F₁ = F
        · subst F₁
          exact ⟨F, hF₁, by rw [Function.update_self, hPF_new_fin]; exact Finset.mem_insert_of_mem heF₁⟩
        · exact ⟨F₁, hF₁, by rw [Function.update_of_ne h1]; exact heF₁⟩
    · rintro ⟨F₁, hF₁, heF₁⟩
      by_cases h1 : F₁ = F
      · subst F₁; rw [Function.update_self, hPF_new_fin, Finset.mem_insert] at heF₁
        rcases heF₁ with rfl | hePF
        · exact Or.inl rfl
        · exact Or.inr ⟨F, hF₁, hePF⟩
      · rw [Function.update_of_ne h1] at heF₁; exact Or.inr ⟨F₁, hF₁, heF₁⟩

/-! ### `updatePathProg`: Algorithm 5 (`Update-Path(F)`) -/

/-- **Algorithm 5 (`Update-Path(F)`, Section 7.2, `build-ufans.tex:144–187`)** on
`(ColoringDS, UCompDS, FanPool)`. -/
wram_def updatePathProg
    (fReadField fNextEdge fEdgeFan fEdgeFromV fCase1 fCase2 fOtherEnd fPathExt fCase3 : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  alpha := fReadField(fpH, fid, 2)
  cLast := fReadField(fpH, fid, 7)
  plen := fReadField(fpH, fid, 8)
  xv := fReadField(fpH, fid, 9)
  r := fNextEdge(cH, xv, plen, alpha, cLast)
  if r == 0 {
    d0 := fCase3(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
    return 0
  } else {
    eNew := r - 1
    ef := fEdgeFan(fpH, eNew)
    if 0 < ef {
      fid2 := ef - 1
      fromV := fEdgeFromV(fpH, eNew)
      if fromV == xv {
        d1 := fCase1(cH, uH, fpH, fid, fid2, eNew, xv, alpha, vBuf, eBuf, cBuf, outBuf)
        return 0
      } else {
        d2 := fCase2(cH, uH, fpH, fid, fid2, eNew, vBuf, eBuf, cBuf, outBuf)
        return 0
      }
    } else {
      yv := fOtherEnd(cH, eNew, xv)
      d3 := fPathExt(fpH, fid, eNew, xv, yv)
      plen1 := plen + 1
      r2 := fNextEdge(cH, yv, plen1, alpha, cLast)
      if r2 == 0 {
        d4 := fCase3(cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf)
        return 0
      } else {
        return 0
      }
    }
  }
}

structure UpdatePathCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  degBound : ℕ
  α : ℕ
  st : ReduceState ℕ ℕ
  idMap : ℕ → Option (UComponent ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : VizingFan ℕ ℕ
  cap : ℕ

structure UpdatePathPre (x : UpdatePathCtx) : Prop where
  n_eq : x.fpCfg.n = x.cCfg.n
  m_eq : x.fpCfg.m = x.cCfg.m
  simp : x.G.IsSimple
  ends_lt : ∀ e ∈ x.G.edges, ∀ v ∈ x.G.ends e, v < x.cCfg.n
  deg_le : ∀ v ∈ activeVerts x.G x.cCfg.n, x.G.deg v ≤ x.degBound
  cap_ge : x.degBound ≤ x.cap
  inv : ReduceInv x.G x.cCfg.κ x.α x.st
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  F_mem : x.F ∈ x.st.ℱ
  L_pos : 1 ≤ x.st.L
  PF_len : (x.st.pref x.F).length = x.st.L - 1
  PF_min : ∀ F' ∈ x.st.ℱ, (x.st.pref x.F).length ≤ (x.st.pref F').length

def updatePathSpec (w : ℕ) : OSpec DictState UpdatePathCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ UpdatePathPre x⌝ *
      coloringDS w cH x.cCfg x.G x.st.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.st.χ x.st.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.st.ℱ x.fanMap x.st.pref x.st.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args _ r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ)
      (idMap' : ℕ → Option (UComponent ℕ ℕ)) (fanMap' : ℕ → Option (VizingFan ℕ ℕ))
      (pref' : VizingFan ℕ ℕ → List ℕ),
      let st' := (updatePath x.G x.cCfg.κ x.st x.F).1
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧ r = 0 ∧
        (∀ F'' ∈ st'.ℱ, pref' F'' = st'.pref F'') ∧
        (∀ j F'', fanMap' j = some F'' → x.fanMap j = some F'')⌝ *
      coloringDS w cH x.cCfg x.G st'.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G st'.χ st'.U idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G st'.ℱ fanMap' pref' st'.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

/-- **Algorithm 5 (`Update-Path`) + Claim 7.10** on Word-RAM: `700` (`O(1)`) steps when `F` is
kept, and `11000 * degBound + 10600 * st.L + 24500` (`O(Δ + L)`) steps when `F` is removed.

Departure from the paper: At entry to `Update-Path(F)`, `updatePathProg` queries
`updatePathNextEdgeProg` and branches on `r == 0` directly into `updatePathCase3Prog` when `P_F`
is already maximal, instead of assuming `Vizing-Path(F)` always has an `L`-th edge. See
`corrections/paper.md`, "`Update-Path`, a path that is already maximal". -/
theorem updatePathProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fNextEdge fEdgeFan fEdgeFromV fCase1 fCase2 fOtherEnd fPathExt fCase3 : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (updatePathProg fReadField fNextEdge fEdgeFan fEdgeFromV fCase1 fCase2 fOtherEnd fPathExt fCase3))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hNextEdge : OMeets (rdictOracle w dp isPriv) w p fNextEdge
      ((updatePathNextEdgeSpec w).withCost fun _ _ => 80))
    (hEdgeFan : OMeets (rdictOracle w dp isPriv) w p fEdgeFan
      (((fanEdgeFanSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hEdgeFromV : OMeets (rdictOracle w dp isPriv) w p fEdgeFromV
      (((fanEdgeFromVSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hCase1 : OMeets (rdictOracle w dp isPriv) w p fCase1
      ((updatePathCase1Spec w).withCost fun x _ => 11000 * x.degBound + 10600 * x.st.L + 23500))
    (hCase2 : OMeets (rdictOracle w dp isPriv) w p fCase2
      ((updatePathCase2Spec w).withCost fun x _ => 11000 * x.degBound + 10600 * x.st.L + 19000))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hPathExt : OMeets (rdictOracle w dp isPriv) w p fPathExt
      (((fanPathExtendSpec w).withCost fun _ _ => 170).toOSpec DictState))
    (hCase3 : OMeets (rdictOracle w dp isPriv) w p fCase3
      ((updatePathCase3Spec w).withCost fun x _ => 5650 * x.degBound + 5400 * x.st.L + 12500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((updatePathSpec w).withCost fun x _ =>
        if x.F ∈ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ then 700
        else 11000 * x.degBound + 10600 * x.st.L + 24500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hE : x.G.edges = Finset.range x.cCfg.m := by assumption
  have hinv := hPre.inv
  have hχ := hinv.isPartial; have h75 := hinv.inv75
  have hF_valid := (h75.uAvoiding x.F hPre.F_mem).1
  have hF_nt := hinv.nonTrivial x.F hPre.F_mem
  have hPF_le := (h75.pref_is_prefix x.F hPre.F_mem).1
  have hPF_eq := (h75.pref_is_prefix x.F hPre.F_mem).2
  have hα_b : 1 ≤ x.F.prime ∧ x.F.prime ≤ x.cCfg.κ := (EdgeGraph.mem_miss.mp hF_valid.prime_miss).1
  have hcLast_b : 1 ≤ x.F.lastColor ∧ x.F.lastColor ≤ x.cCfg.κ := by
    have hk_pos : 0 < x.F.leaves.length := List.length_pos_iff.mpr hF_valid.nonempty
    rw [x.F.lastColor_eq_getElem hF_valid.nonempty]
    exact (EdgeGraph.mem_miss.mp (hF_valid.leaf_color_miss _ (List.getElem_mem (by omega)))).1
  have hxv_lt : pathEnd x.G x.F.center (x.st.pref x.F) < x.cCfg.n := by
    obtain ⟨hP_spec, hP_ne, _⟩ := x.G.vizingPath_spec hχ hF_valid hF_nt
    obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
    have hx_eq : pathEnd x.G x.F.center (x.st.pref x.F) = vsP[(x.st.pref x.F).length]'(by rw [hwP.1]; omega) := by
      conv_lhs => rw [hPF_eq]; exact pathEnd_take hwP hhP hPF_le
    rw [hx_eq]
    by_cases hk0 : (x.st.pref x.F).length = 0
    · have hvs0 : vsP[(x.st.pref x.F).length]'(by rw [hwP.1]; omega) = x.F.center := by
        cases vsP with | nil => exact absurd hwP.1 (by simp) | cons a t => simpa [hk0] using hhP
      rw [hvs0]
      have h0 := hF_valid.leaf_edges_mem (x.F.leaves[0]'(List.length_pos_iff.mpr hF_valid.nonempty)) (List.getElem_mem _)
      exact hPre.ends_lt _ h0.1 _ (h0.2 ▸ Sym2.mem_mk_left _ _)
    · have hstep := hwP.2 ((x.st.pref x.F).length - 1) (by omega)
      have h2 := hstep.2
      have hidx : (x.st.pref x.F).length - 1 + 1 = (x.st.pref x.F).length := by omega
      simp only [hidx] at h2
      exact hPre.ends_lt _ hstep.1 _ (h2 ▸ Sym2.mem_mk_right _ _)
  have hfid_lt := hPre.fid_lt; have hfid_some := hPre.fid_some
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := (hr2 x.F hfid_some).2.2.1 rfl
  subst hα_eq
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr7
  have hcL_eq : cLast = x.F.lastColor := (hr7 x.F hfid_some).2.2.2.2.2.2.1 rfl
  subst hcL_eq
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr8
  have hplen_eq : plen = (x.st.pref x.F).length := (hr8 x.F hfid_some).2.2.2.2.2.2.2.1 rfl
  subst hplen_eq
  sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hr9
  have hxv_eq : xv = pathEnd x.G x.F.center (x.st.pref x.F) := (hr9 x.F hfid_some).2.2.2.2.2.2.2.2.1 rfl
  subst hxv_eq
  sep_step from (x.cCfg, x.G, x.st.χ) with hr_zero hr_succ
  have hne_spec := nextEdge_spec_of_vizingPath hχ hF_valid hF_nt hPF_le hPF_eq
  sep_step
  · -- Pre-maximal branch: `r == 0`
    have hr0 : r = 0 := by wr_omega
    have hmiss : (if (x.st.pref x.F).length % 2 = 0 then x.F.lastColor else x.F.prime) ∈
        x.G.miss x.cCfg.κ x.st.χ (pathEnd x.G x.F.center (x.st.pref x.F)) := hr_zero.mp hr0
    have hlen_eq : (x.st.pref x.F).length = (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length :=
      hne_spec.2.1 (EdgeGraph.mem_miss.mp hmiss).2
    have hnot_lt : ¬ (x.st.pref x.F).length < (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length := by omega
    have hmax_pref : x.st.pref x.F = x.G.vizingPath x.cCfg.κ x.st.χ x.F := by
      conv_lhs => rw [hPF_eq, hlen_eq]; exact List.take_length
    have hst'_eq : (updatePath x.G x.cCfg.κ x.st x.F).1 = (updatePathCase3 x.G x.cCfg.κ x.st x.F).1 := by
      dsimp only [updatePath]; simp only [hnot_lt, ↓reduceDIte]
    have hF_not_mem : x.F ∉ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
      rw [hst'_eq]; dsimp only [updatePathCase3]
      cases findFanOfVertex (x.st.ℱ.erase x.F) (x.G.vizingPathEnd x.cCfg.κ x.st.χ x.F) with
      | none => simp
      | some F'' => intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
    simp only [hF_not_mem, ↓reduceIte]; rw [hst'_eq]
    let c3Ctx : UpdatePathCase3Ctx :=
      ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.st, x.idMap, x.fanMap, x.fb, x.lb,
       x.fid, x.F, x.cap⟩
    have hc3Pre : UpdatePathCase3Pre c3Ctx :=
      ⟨hPre.n_eq, hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hχ, h75,
       hinv.matchesUEdges, hinv.nonTrivial, hinv.pref_le_L, hPre.fid_lt,
       hPre.fid_some, hPre.F_mem, hmax_pref⟩
    sep_step from c3Ctx
    dsimp only [c3Ctx] at *
    sep_step
  · -- `r ≠ 0`: `eNew := r - 1` is `P[|PF|]`
    have hr_pos : 0 < r := by wr_omega
    have ⟨heNew_G, hxv_in_eNew, hcol_eNew⟩ := (hr_succ (r - 1)).mp (by omega)
    obtain ⟨hnext, heNew_eq⟩ := hne_spec.2.2 (r - 1) heNew_G hxv_in_eNew hcol_eNew
    have heNew_lt_m : r - 1 < x.cCfg.m := by rw [hE, Finset.mem_range] at heNew_G; exact heNew_G
    have heNew_lt_fp : r - 1 < x.fpCfg.m := by rw [hPre.m_eq]; exact heNew_lt_m
    sep_step
    sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hef0 hef_pos
    sep_step
    · -- `0 < ef`: `eNew ∈ S` -> Case 1 or Case 2
      have hef_gt0 : 0 < ef := by wr_omega
      obtain ⟨F', hfid2_some, hF'_mem, heNew_in_PF', hfid2_lt⟩ := hef_pos hef_gt0
      have hF_ne_F' : x.F ≠ F' := by
        intro heq; subst F'
        obtain ⟨i, hi, heq_e⟩ := List.getElem_of_mem heNew_in_PF'
        have hget : (x.st.pref x.F)[i]'hi = (x.G.vizingPath x.cCfg.κ x.st.χ x.F)[i]'(by omega) :=
          (List.getElem_of_eq hPF_eq hi).trans List.getElem_take
        obtain ⟨hP_spec, _, _⟩ := x.G.vizingPath_spec hχ hF_valid hF_nt
        have hfin := (List.nodup_iff_injective_getElem.mp hP_spec.1.1.nodup)
          (a₁ := ⟨i, by omega⟩) (a₂ := ⟨(x.st.pref x.F).length, hnext⟩)
          (hget.symm.trans (heq_e.trans heNew_eq.symm))
        have : i = (x.st.pref x.F).length := congrArg Fin.val hfin
        omega
      have heNew_in_S : r - 1 ∈ x.st.S := by
        rw [h75.S_eq_union, Finset.mem_biUnion]
        exact ⟨F', hF'_mem, List.mem_toFinset.mpr heNew_in_PF'⟩
      have hfind_F' : findFanOfEdge x.st.ℱ x.st.pref (r - 1) = some F' := by
        rw [findFanOfEdge_eq_some_iff h75.pref_edge_disjoint]; exact ⟨hF'_mem, heNew_in_PF'⟩
      have hF_not_mem : x.F ∉ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
        dsimp only [updatePath]
        simp only [hnext, ↓reduceDIte, heNew_eq, heNew_in_S, ↓reduceIte, hfind_F']
        split_ifs <;> intro h <;> exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
      simp only [hF_not_mem, ↓reduceIte]
      sep_step
      sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb) with hfromV
      set k' := (x.st.pref F').idxOf (r - 1)
      have hk'_lt : k' < (x.st.pref F').length := List.idxOf_lt_length_of_mem heNew_in_PF'
      have hfromV_eq : fromV = (walkVerticesFrom x.G F'.center (x.st.pref F')).getD k' 0 :=
        hfromV (ef - 1) F' hfid2_some k' hk'_lt (List.getElem_idxOf hk'_lt)
      have hwalk_len : k' < (walkVerticesFrom x.G F'.center (x.st.pref F')).length := by
        obtain ⟨hP'_spec, _, _⟩ := x.G.vizingPath_spec hχ (h75.uAvoiding F' hF'_mem).1 (hinv.nonTrivial F' hF'_mem)
        obtain ⟨vsP', hwP', hhP', _, _⟩ := hP'_spec.1.1
        have hvs'_eq : walkVerticesFrom x.G F'.center (x.st.pref F') = vsP'.take ((x.st.pref F').length + 1) := by
          conv_lhs => rw [(h75.pref_is_prefix F' hF'_mem).2]
          exact walkVerticesFrom_take hwP' hhP' (h75.pref_is_prefix F' hF'_mem).1
        rw [hvs'_eq, List.length_take, hwP'.1]; have := (h75.pref_is_prefix F' hF'_mem).1; omega
      have hget_opt : (walkVerticesFrom x.G F'.center (x.st.pref F'))[k']? = some fromV := by
        rw [List.getElem?_eq_getElem hwalk_len, hfromV_eq, List.getD_eq_getElem _ _ hwalk_len]
      sep_step
      · -- Case 1: `fromV == xv`
        have hsame : (walkVerticesFrom x.G F'.center (x.st.pref F'))[k']? =
            some (pathEnd x.G x.F.center (x.st.pref x.F)) := by
          rw [hget_opt, show fromV = pathEnd x.G x.F.center (x.st.pref x.F) by wr_omega]
        let c1Ctx : UpdatePathCase1Ctx :=
          ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.st, x.idMap, x.fanMap, x.fb, x.lb,
           x.fid, ef - 1, x.F, F', r - 1, x.cap⟩
        have hc1Pre : UpdatePathCase1Pre c1Ctx :=
          ⟨hPre.m_eq, hPre.simp, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hinv,
           hPre.fid_lt, hfid2_lt, hPre.fid_some, hfid2_some, hPre.F_mem, hF'_mem, hF_ne_F',
           hnext, heNew_eq.symm, heNew_in_PF', hsame⟩
        sep_step from c1Ctx
        dsimp only [c1Ctx] at *
        sep_step
      · -- Case 2: `fromV ≠ xv`
        have hdiff : (walkVerticesFrom x.G F'.center (x.st.pref F'))[k']? ≠
            some (pathEnd x.G x.F.center (x.st.pref x.F)) := by
          have hne_fv : fromV ≠ pathEnd x.G x.F.center (x.st.pref x.F) := by wr_omega
          rw [hget_opt]; intro h; exact hne_fv (Option.some.inj h)
        let c2Ctx : UpdatePathCase2Ctx :=
          ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, x.st, x.idMap, x.fanMap, x.fb, x.lb,
           x.fid, ef - 1, x.F, F', r - 1, x.cap⟩
        have hc2Pre : UpdatePathCase2Pre c2Ctx :=
          ⟨hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hinv,
           hPre.fid_lt, hfid2_lt, hPre.fid_some, hfid2_some, hPre.F_mem, hF'_mem, hF_ne_F',
           hnext, heNew_eq.symm, hPre.PF_min F' hF'_mem, heNew_in_PF', hdiff⟩
        sep_step from c2Ctx
        dsimp only [c2Ctx] at *
        sep_step
    · -- `ef == 0`: `eNew ∉ S` -> extend `pref F`, then check Case 3 vs Keep!
      have hef_eq0 : ef = 0 := by wr_omega
      have heNotS : r - 1 ∉ x.st.S := hef0.mp hef_eq0
      have ⟨hPF_new_eq, h75_ext⟩ := inv75_extend_pref h75 hPre.F_mem hnext (heNew_eq ▸ heNotS)
      rw [heNew_eq] at hPF_new_eq h75_ext
      sep_step from (x.cCfg, x.G, x.st.χ, ds) with hends_eNew hyv_lt _
      have hyv_lt_fp : yv < x.fpCfg.n := by rw [hPre.n_eq]; exact hyv_lt
      sep_step from (x.fpCfg, x.G, x.st.ℱ, x.fanMap, x.st.pref, x.st.S, x.fb, x.lb, x.F)
      set PF_new := x.st.pref x.F ++ [r - 1]
      set st_ext : ReduceState ℕ ℕ :=
        { x.st with pref := Function.update x.st.pref x.F PF_new, S := insert (r - 1) x.st.S }
      have hyv_eq_end : yv = pathEnd x.G x.F.center PF_new := by
        obtain ⟨hP_spec, _, _⟩ := x.G.vizingPath_spec hχ hF_valid hF_nt
        obtain ⟨vsP, hwP, hhP, _, _⟩ := hP_spec.1.1
        have hpe1 : pathEnd x.G x.F.center PF_new =
            vsP[(x.st.pref x.F).length + 1]'(by rw [hwP.1]; omega) := by
          rw [show PF_new = (x.G.vizingPath x.cCfg.κ x.st.χ x.F).take ((x.st.pref x.F).length + 1) from hPF_new_eq]
          exact pathEnd_take hwP hhP (by omega)
        have hpe0 : pathEnd x.G x.F.center (x.st.pref x.F) =
            vsP[(x.st.pref x.F).length]'(by rw [hwP.1]; omega) := by
          conv_lhs => rw [hPF_eq]; exact pathEnd_take hwP hhP hPF_le
        have hstep := hwP.2 (x.st.pref x.F).length hnext
        rw [heNew_eq] at hstep
        have heq_s := hends_eNew.symm.trans hstep.2
        rw [hpe0, Sym2.eq_iff] at heq_s
        rcases heq_s with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h.trans hpe1.symm
        · exact absurd h1 (x.G.ne_of_ends_eq hstep.1 hstep.2)
      have hplen1_eq : (x.st.pref x.F).length + 1 = PF_new.length := by simp [PF_new]
      have hplen1_lt_w : (x.st.pref x.F).length + 1 < 2 ^ w := by
        obtain ⟨hP_spec, _, _⟩ := x.G.vizingPath_spec hχ hF_valid hF_nt
        have hP_le_m : (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length ≤ x.cCfg.m := by
          have hsub : (x.G.vizingPath x.cCfg.κ x.st.χ x.F).toFinset ⊆ x.G.edges := fun e he =>
            hP_spec.1.1.edges_mem (List.mem_toFinset.mp he)
          have h1 := List.toFinset_card_of_nodup hP_spec.1.1.nodup
          have h2 := Finset.card_le_card hsub
          rw [hE, Finset.card_range] at h2; omega
        have hfpW : FanPoolWordOk w x.fpCfg := by assumption
        have := hfpW.rec_lt; have := hPre.m_eq; omega
      sep_step; subst hplen1
      sep_step from (x.cCfg, x.G, x.st.χ) with hr2_zero hr2_succ
      have hPF_new_le : PF_new.length ≤ (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length := by
        simp [PF_new]; omega
      have hne2_spec := nextEdge_spec_of_vizingPath hχ hF_valid hF_nt hPF_new_le
        (by rw [← hplen1_eq]; exact hPF_new_eq)
      sep_step
      · -- Case 3 after extend: `r2 == 0`
        have hr2_0 : r2 = 0 := by wr_omega
        have hmiss2 : (if PF_new.length % 2 = 0 then x.F.lastColor else x.F.prime) ∈
            x.G.miss x.cCfg.κ x.st.χ (pathEnd x.G x.F.center PF_new) := by
          rw [← hplen1_eq, ← hyv_eq_end]; exact hr2_zero.mp hr2_0
        have hlen2_eq : PF_new.length = (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length :=
          hne2_spec.2.1 (EdgeGraph.mem_miss.mp hmiss2).2
        have hmax_cond : (x.st.pref x.F).length + 1 = (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length := by
          rw [hplen1_eq]; exact hlen2_eq
        have hmax_pref : st_ext.pref x.F = x.G.vizingPath x.cCfg.κ st_ext.χ x.F := by
          simp only [st_ext, Function.update_self, hPF_new_eq, hmax_cond]; exact List.take_length
        have hst'_eq : (updatePath x.G x.cCfg.κ x.st x.F).1 =
            (updatePathCase3 x.G x.cCfg.κ st_ext x.F).1 := by
          dsimp only [updatePath]
          simp only [hnext, ↓reduceDIte, heNew_eq, heNotS, ↓reduceIte, hmax_cond]
          congr 2; simp only [st_ext, hPF_new_eq, hmax_cond]
        have hF_not_mem : x.F ∉ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
          rw [hst'_eq]
          dsimp only [updatePathCase3]
          cases findFanOfVertex (st_ext.ℱ.erase x.F) (x.G.vizingPathEnd x.cCfg.κ st_ext.χ x.F) with
          | none => simp
          | some F'' => intro h; exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
        have hpref_le_ext : ∀ F' ∈ st_ext.ℱ, (st_ext.pref F').length ≤ st_ext.L := by
          intro F' hF'
          by_cases h1 : F' = x.F
          · subst h1; simp only [st_ext, Function.update_self, ← hplen1_eq]; have := hPre.L_pos; have := hPre.PF_len; omega
          · simp only [st_ext, Function.update_of_ne h1]; exact hinv.pref_le_L F' hF'
        simp only [hF_not_mem, ↓reduceIte]; rw [hst'_eq]
        let c3Ctx : UpdatePathCase3Ctx :=
          ⟨x.cCfg, x.uCfg, x.fpCfg, x.G, x.degBound, x.α, st_ext, x.idMap, x.fanMap, x.fb, x.lb,
           x.fid, x.F, x.cap⟩
        have hc3Pre : UpdatePathCase3Pre c3Ctx :=
          ⟨hPre.n_eq, hPre.m_eq, hPre.ends_lt, hPre.deg_le, hPre.cap_ge, hχ, h75_ext,
           hinv.matchesUEdges, hinv.nonTrivial, hpref_le_ext, hPre.fid_lt,
           hPre.fid_some, hPre.F_mem, hmax_pref⟩
        sep_step from c3Ctx
        dsimp only [c3Ctx, st_ext] at *
        sep_step
      · -- Kept! `r2 ≠ 0`, so `PF_new.length < P.length`
        have hr2_pos : 0 < r2 := by wr_omega
        have ⟨he2_G, hyv_in_e2, hcol_e2⟩ := (hr2_succ (r2 - 1)).mp (by omega)
        rw [hyv_eq_end] at hyv_in_e2
        rw [hplen1_eq] at hcol_e2
        obtain ⟨hlt2, _⟩ := hne2_spec.2.2 (r2 - 1) he2_G hyv_in_e2 hcol_e2
        have hne_max : (x.st.pref x.F).length + 1 ≠ (x.G.vizingPath x.cCfg.κ x.st.χ x.F).length := by
          rw [hplen1_eq]; omega
        have hst'_eq : (updatePath x.G x.cCfg.κ x.st x.F).1 = st_ext := by
          dsimp only [updatePath]
          simp only [hnext, ↓reduceDIte, heNew_eq, heNotS, ↓reduceIte, hne_max]
          simp only [st_ext, hPF_new_eq]
        have hF_kept : x.F ∈ (updatePath x.G x.cCfg.κ x.st x.F).1.ℱ := by
          rw [hst'_eq]; exact hPre.F_mem
        have hfm_mono : ∀ j F'', x.fanMap j = some F'' → x.fanMap j = some F'' := fun _ _ h => h
        have hpref_refl : ∀ F'' ∈ st_ext.ℱ, st_ext.pref F'' = st_ext.pref F'' := fun _ _ => rfl
        simp only [hF_kept, ↓reduceIte]; rw [hst'_eq]; dsimp only [st_ext]
        sep_step

end Vizing.Sec7Prog
