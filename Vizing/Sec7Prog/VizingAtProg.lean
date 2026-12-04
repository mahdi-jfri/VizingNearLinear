module

public import Vizing.Sec7Prog.FanPoolCopy
public import Vizing.Sec7Prog.FanPoolInit
public import Vizing.FanProg.VizingUProg
public import Vizing.DS9.UCompDelete
public import Vizing.ConstructUFans.UpdatePath

/-!
# `vizingAtProg`, `vizingAtFanProg`, and `deleteFanUEdgeProg` (`Vizing/Sec7Prog/VizingAtProg.lean`)

Implements and verifies the Section 7.2 fan-activation helpers on `(ColoringDS, UCompDS, FanPool)`:

* `vizingRepeatIdxProg` (`MeetsPriv`, `35 * |F| + 35`): computes `EdgeGraph.repeatIndex F` by
  scanning `cBuf[0 .. |F| - 1]` for the first occurrence of `F.lastColor`.
* `vizingAtProg` (`OMeets`, `5200 * (vizingAt G κ χ F).2 + 35 * |F| + 120`): implements
  `Vizing.vizingAt` via `vizingDamagedQueryProg`, handling both the normal case (`F`) and the
  Case-1 first-edge truncation case (`Fpref = F.leaves.take (j + 1)`), and returning the
  `Find-Component_U` result `dam` for `G.vizingDamagedQuery κ χ (vizingAtFan χ F)`.
* `vizingAtFanProg` (`OMeets`, `5200 * (vizingAt G κ χ F).2 + 160 * |F| + 380`): copies a fan `fid`
  out of `FanPool`, runs `vizingAtProg`, zeroes `(vBuf, eBuf, cBuf)`, and returns `dam`.
* `deleteFanUEdgeProg` (`OMeets`, `1740`): reads `(u, v₁, e₁, α)` of fan `fid` from `FanPool` and
  deletes `e_F` from `UCompDS`, updating `U` to `eraseFanUEdge U F`.
-/

@[expose] public section

namespace Vizing.Sec7Prog

open WordRAM Vizing.DS9 Vizing.FanProg
open scoped WordRAM.Sep

/-! ### Pure `repeatIndex` and `vizingAtFan` lemmas -/

private theorem idxOf_le_of_getElem' {α : Type*} [BEq α] [LawfulBEq α]
    (l : List α) {a : α} {i : ℕ} (hi : i < l.length) (heq : l[i] = a) :
    l.idxOf a ≤ i := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => simp at heq; subst heq; simp [List.idxOf_cons_self]
    | succ j =>
      simp only [List.idxOf_cons]
      by_cases hxa : (x == a) = true
      · simp [hxa]
      · simp only [Bool.not_eq_true] at hxa
        simp only [hxa, Bool.false_eq_true, ↓reduceIte]
        have := ih (i := j) (by simp at hi; omega) (by simpa using heq)
        omega

/-- Exact specification of `EdgeGraph.repeatIndex F` for any nonempty Vizing fan `F`:
it is the smallest index `j < F.leaves.length` whose color equals `F.lastColor`. -/
theorem repeatIndex_spec_any {V E : Type*} {F : VizingFan V E} (hne : F.leaves ≠ []) :
    let j := EdgeGraph.repeatIndex F
    j < F.leaves.length ∧
    (F.leaves[j]'(by
      have hlen : 0 < F.leaves.length := List.length_pos_iff.mpr hne
      have h1 : (F.leaves.dropLast.map (·.color)).idxOf F.lastColor ≤
          (F.leaves.dropLast.map (·.color)).length := List.idxOf_le_length
      change (F.leaves.dropLast.map (·.color)).idxOf F.lastColor < F.leaves.length
      simp only [List.length_map, List.length_dropLast] at h1; omega)).color = F.lastColor ∧
    ∀ (i : ℕ) (hi : i < F.leaves.length), i < j → F.leaves[i].color ≠ F.lastColor := by
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hne
  set cs := F.leaves.dropLast.map (·.color) with hcs_def
  have hcs_len : cs.length = F.leaves.length - 1 := by simp [hcs_def]
  have hj_le : cs.idxOf F.lastColor ≤ cs.length := List.idxOf_le_length
  have hj_def : EdgeGraph.repeatIndex F = cs.idxOf F.lastColor := rfl
  have hj_lt : EdgeGraph.repeatIndex F < F.leaves.length := by rw [hj_def]; omega
  refine ⟨hj_lt, ?_, ?_⟩
  · by_cases hmem : F.lastColor ∈ cs
    · have hlt : cs.idxOf F.lastColor < cs.length := List.idxOf_lt_length_of_mem hmem
      have hg := List.getElem_idxOf hlt
      simp only [hcs_def, List.getElem_map, List.getElem_dropLast] at hg
      simpa only [hj_def, hcs_def] using hg
    · have heq : cs.idxOf F.lastColor = cs.length := by
        by_contra hne_l
        have hlt : cs.idxOf F.lastColor < cs.length := by omega
        exact hmem (List.mem_iff_getElem.mpr ⟨cs.idxOf F.lastColor, hlt, List.getElem_idxOf hlt⟩)
      have hidx : EdgeGraph.repeatIndex F = F.leaves.length - 1 := by rw [hj_def, heq, hcs_len]
      simp only [hidx]
      exact (F.lastColor_eq_getElem hne).symm
  · intro i hi hilt heq
    have hilt' : i < cs.idxOf F.lastColor := by rwa [hj_def] at hilt
    have hi_cs : i < cs.length := by omega
    have hci : cs[i]'hi_cs = F.lastColor := by
      simp only [hcs_def, List.getElem_map, List.getElem_dropLast]; exact heq
    have hle := idxOf_le_of_getElem' cs hi_cs hci
    omega

/-- The fan actually passed to `G.vizing` by `Vizing.vizingAt`. -/
def vizingAtFan (χ : ℕ → Option ℕ) (F : VizingFan ℕ ℕ) : VizingFan ℕ ℕ :=
  let j := EdgeGraph.repeatIndex F
  if hj : j + 1 < F.leaves.length then
    if χ F.leaves[j + 1].edge = none then
      ⟨F.center, F.prime, F.leaves.take (j + 1)⟩
    else F
  else F

theorem vizingAt_eq_vizing_vizingAtFan (G : EdgeGraph ℕ ℕ) (κ : ℕ)
    (χ : ℕ → Option ℕ) (F : VizingFan ℕ ℕ) :
    vizingAt G κ χ F = G.vizing κ χ (vizingAtFan χ F) := by
  dsimp only [vizingAt, vizingAtFan]
  split_ifs <;> rfl

theorem vizingAtFan_eq_self_of_isVizingFan {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) :
    vizingAtFan χ F = F := by
  dsimp only [vizingAtFan]
  split_ifs with hj hnone
  · have hc := hF.chain_color (EdgeGraph.repeatIndex F) hj
    rw [hc] at hnone; exact absurd hnone (by simp)
  · rfl
  · rfl

theorem vizingAt_eq_vizing_of_isVizingFan {G : EdgeGraph ℕ ℕ} {κ : ℕ}
    {χ : ℕ → Option ℕ} {F : VizingFan ℕ ℕ} (hF : G.IsVizingFan κ χ F) :
    vizingAt G κ χ F = G.vizing κ χ F := by
  rw [vizingAt_eq_vizing_vizingAtFan, vizingAtFan_eq_self_of_isVizingFan hF]

/-! ### `vizingRepeatIdxProg`: scan `cBuf` for `EdgeGraph.repeatIndex F` -/

/-- Scan `cBuf[0 .. k - 1]` for the smallest index `j` with `cBuf[j] = cBuf[k - 1]`. -/
wram_def vizingRepeatIdxProg (cBuf, k) {
  km1 := k - 1
  cLast := mem[cBuf + km1]
  j := 0
  cj := mem[cBuf]
  eq := cj == cLast
  while eq == 0 {
    j := j + 1
    cj := mem[cBuf + j]
    eq := cj == cLast
  }
  return j
}

def vizingRepeatIdxSpec : Spec (VizingFan ℕ ℕ × List ℕ) where
  pre := fun (F, csL) args =>
    ⨆ (cBuf : ℕ),
      ⌜args = [cBuf, F.leaves.length] ∧
        F.leaves ≠ [] ∧ F.leaves.length ≤ csL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length), csL.getD i 0 = F.leaves[i].color)⌝ *
      Assn.list cBuf csL
  post := fun (F, csL) args r =>
    ⨆ (cBuf : ℕ),
      ⌜args = [cBuf, F.leaves.length] ∧ r = EdgeGraph.repeatIndex F⌝ *
      Assn.list cBuf csL

theorem vizingRepeatIdxProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hw : 1 < 2 ^ w) (hp : p.procs[f]? = some vizingRepeatIdxProg) :
    MeetsPriv w p f (vizingRepeatIdxSpec.withCost fun x _ => 35 * x.1.leaves.length + 35) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨F, csL⟩ with hne hlen hcs
  sep_words
  have hk_pos : 0 < F.leaves.length := List.length_pos_iff.mpr hne
  obtain ⟨hj_lt, hcj_eq, hprev_ne⟩ := repeatIndex_spec_any hne
  set jT := EdgeGraph.repeatIndex F with hjT_def
  have hlast_eq : csL[F.leaves.length - 1]'(by omega) = F.lastColor := by
    have h1 := hcs (F.leaves.length - 1) (by omega)
    rw [List.getD_eq_getElem csL 0 (by omega)] at h1
    exact h1.trans (F.lastColor_eq_getElem hne).symm
  have hc0_eq : csL[0]'(by omega) = F.leaves[0].color := by
    have h1 := hcs 0 hk_pos
    rwa [List.getD_eq_getElem csL 0 (by omega)] at h1
  sep_step; subst hkm1
  sep_step; rw [hlast_eq] at hcLast; subst hcLast
  sep_step
  sep_step; rw [hc0_eq]
  sep_step
  sep_while
    (fun (st : ℕ × ℕ × ℕ) =>
      let jCur := st.1; let cjCur := st.2.1; let eqCur := st.2.2
      ⟨[cBuf, F.leaves.length, F.leaves.length - 1, F.lastColor, jCur, cjCur, eqCur],
        (),
        jCur ≤ jT ∧ cjCur = csL.getD jCur 0 ∧
          eqCur = (if cjCur = F.lastColor then 1 else 0),
        35 * (jT - jCur) + 15,
        [Assn.list cBuf csL]⟩)
    (fun st => jT - st.1)
    from (0, F.leaves[0].color, if F.leaves[0].color = F.lastColor then 1 else 0)
    with ⟨jCur, cjCur, eqCur⟩
  · have hj_le : jCur ≤ jT := by assumption
    have hcj_getD : cjCur = csL.getD jCur 0 := by assumption
    have heq_cur : eqCur = (if cjCur = F.lastColor then 1 else 0) := by assumption
    have hcj_ne : cjCur ≠ F.lastColor := by
      intro h; rw [h] at heq_cur; simp only [↓reduceIte] at heq_cur; omega
    have hcj_val : cjCur = (F.leaves[jCur]'(by omega)).color :=
      hcj_getD.trans (hcs jCur (by omega))
    have hj_lt_T : jCur < jT := by
      by_contra hge
      have heq : jCur = jT := by omega
      subst heq
      exact hcj_ne (hcj_val.trans hcj_eq)
    have hcj1 : csL[jCur + 1]'(by omega) = csL.getD (jCur + 1) 0 :=
      (List.getD_eq_getElem csL 0 (by omega)).symm
    sep_step; sep_step
    rw [hcj1] at hcj; subst hcj
    sep_step
  · have hj_le : jCur ≤ jT := by assumption
    have hcj_getD : cjCur = csL.getD jCur 0 := by assumption
    have heq_cur : eqCur = (if cjCur = F.lastColor then 1 else 0) := by assumption
    have hcj_eq' : cjCur = F.lastColor := by
      by_contra hne'
      rw [ite_eq_right_iff.mpr fun h => absurd h hne'] at heq_cur; omega
    have hcj_val : cjCur = (F.leaves[jCur]'(by omega)).color :=
      hcj_getD.trans (hcs jCur (by omega))
    have hj_eq : jCur = jT := by
      by_contra hne'
      exact hprev_ne jCur (by omega) (by omega) (hcj_val.symm.trans hcj_eq')
    subst hj_eq
    sep_step

/-! ### `vizingAtProg`: Word-RAM implementation of `Vizing.vizingAt` + damaged query -/

/-- Word-RAM implementation of `Vizing.vizingAt`: checks whether the `(repeatIndex F + 1)`-th
leaf edge is uncolored (Case-1 truncation of the first edge of `Vizing-Path`) and calls
`vizingDamagedQueryProg` on either the truncated prefix fan `F_{≤ j}` or the full fan `F`. -/
wram_def vizingAtProg (fRepeatIdx fColGet fVizingDam : ℕ)
    (cH, uH, u, alpha, k, vBuf, eBuf, cBuf, outBuf) {
  j := fRepeatIdx(cBuf, k)
  jp1 := j + 1
  if jp1 < k {
    ej1 := mem[eBuf + jp1]
    col := fColGet(cH, ej1)
    if col == 0 {
      dam := fVizingDam(cH, uH, u, alpha, jp1, vBuf, eBuf, cBuf, outBuf)
      return dam
    } else {
      dam := fVizingDam(cH, uH, u, alpha, k, vBuf, eBuf, cBuf, outBuf)
      return dam
    }
  } else {
    dam := fVizingDam(cH, uH, u, alpha, k, vBuf, eBuf, cBuf, outBuf)
    return dam
  }
}

structure VizingAtCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  F : VizingFan ℕ ℕ
  vsL : List ℕ
  esL : List ℕ
  csL : List ℕ

structure VizingAtPre (x : VizingAtCtx) : Prop where
  nonempty : x.F.leaves ≠ []
  fan_valid : x.G.IsVizingFan x.cCfg.κ x.χ (vizingAtFan x.χ x.F)
  edges_lt : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m
  vs_len : x.F.leaves.length ≤ x.vsL.length
  es_len : x.F.leaves.length ≤ x.esL.length
  cs_len : x.F.leaves.length ≤ x.csL.length
  buf_eq : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
    x.vsL.getD i 0 = x.F.leaves[i].vertex ∧
    x.esL.getD i 0 = x.F.leaves[i].edge ∧
    x.csL.getD i 0 = x.F.leaves[i].color

def vizingAtSpec (w : ℕ) : OSpec DictState VizingAtCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, x.F.center, x.F.prime, x.F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        VizingAtPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list cBuf x.csL *
      Assn.free outBuf 2
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      let F_act := vizingAtFan x.χ x.F
      let q := x.G.vizingDamagedQuery x.cCfg.κ x.χ F_act
      ⌜args = [cH, uH, x.F.center, x.F.prime, x.F.leaves.length, vBuf, eBuf, cBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
        (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
        (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH x.cCfg x.G (vizingAt x.G x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (vizingAt x.G x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      Assn.list vBuf x.vsL * Assn.list eBuf x.esL * Assn.list cBuf x.csL *
      Assn.free outBuf 2

/-- Verification of `vizingAtProg` implementing `Vizing.vizingAt` via `vizingDamagedQueryProg`
in `5200 * (vizingAt G κ χ F).2 + 35 * |F| + 120` oracle steps.

Departure from the paper: When the repeat index `j = EdgeGraph.repeatIndex F` satisfies
`j + 1 < |F|` and the edge `(u, v_{j+1})` has been uncolored by Case 1, `vizingAtProg` truncates
`F` to its trivial prefix `F_{≤ j}` before calling `vizingDamagedQueryProg`, rather than calling
Algorithm 3 on the full fan `F`. See `corrections/paper.md`, "`Update-Path`, Case 1". -/
theorem vizingAtProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fRepeatIdx fColGet fVizingDam : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingAtProg fRepeatIdx fColGet fVizingDam))
    (isPriv : ℕ → Bool)
    (hRep : OMeets (rdictOracle w dp isPriv) w p fRepeatIdx
      ((vizingRepeatIdxSpec.withCost fun x _ => 35 * x.1.leaves.length + 35).toOSpec DictState))
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hViz : OMeets (rdictOracle w dp isPriv) w p fVizingDam
      ((vizingDamagedQuerySpec w).withCost fun x _ =>
        5200 * (x.2.2.1.vizing x.1.κ x.2.2.2.1 x.2.2.2.2.2.2.1).2)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingAtSpec w).withCost fun x _ =>
        5200 * (vizingAt x.G x.cCfg.κ x.χ x.F).2 + 35 * x.F.leaves.length + 120) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hne := hPre.nonempty
  have hvs_len := hPre.vs_len; have hes_len := hPre.es_len; have hcs_len := hPre.cs_len
  have hbuf_eq := hPre.buf_eq
  have hcs_only : ∀ (i : ℕ) (hi : i < x.F.leaves.length), x.csL.getD i 0 = x.F.leaves[i].color :=
    fun i hi => (hbuf_eq i hi).2.2
  sep_step from (x.F, x.csL) with hj_eq
  subst hj_eq
  have hj_lt := (repeatIndex_spec_any hne).1
  sep_step; subst hjp1
  sep_step
  · -- `j + 1 < k`
    have hjp1_lt : EdgeGraph.repeatIndex x.F + 1 < x.F.leaves.length := by wr_omega
    have hej1_eq : x.esL[EdgeGraph.repeatIndex x.F + 1]'(by omega) =
        x.F.leaves[EdgeGraph.repeatIndex x.F + 1].edge := by
      have h1 := (hbuf_eq (EdgeGraph.repeatIndex x.F + 1) hjp1_lt).2.1
      rwa [List.getD_eq_getElem x.esL 0 (by omega)] at h1
    have hej1_lt_m : x.F.leaves[EdgeGraph.repeatIndex x.F + 1].edge < x.cCfg.m :=
      hPre.edges_lt _ (List.getElem_mem hjp1_lt)
    sep_step; rw [hej1_eq] at hej1; subst hej1
    sep_step from (x.cCfg, x.G, x.χ, ds) with hcol0 _ hcol_eq
    subst hcol_eq
    sep_step
    · -- `col == 0`: `x.χ x.F.leaves[j + 1].edge = none` -> run on `Fpref`
      have hnone : x.χ x.F.leaves[EdgeGraph.repeatIndex x.F + 1].edge = none :=
        hcol0.mp (by wr_omega)
      set Fpref : VizingFan ℕ ℕ :=
        ⟨x.F.center, x.F.prime, x.F.leaves.take (EdgeGraph.repeatIndex x.F + 1)⟩ with hFpref_def
      have hact_eq : vizingAtFan x.χ x.F = Fpref := by
        simp [vizingAtFan, hjp1_lt, hnone, hFpref_def]
      have hFpref_valid : x.G.IsVizingFan x.cCfg.κ x.χ Fpref := hact_eq ▸ hPre.fan_valid
      have hFpref_len : Fpref.leaves.length = EdgeGraph.repeatIndex x.F + 1 := by
        simp [hFpref_def, Nat.min_eq_left (by omega : EdgeGraph.repeatIndex x.F + 1 ≤ x.F.leaves.length)]
      have hv_eq : vizingAt x.G x.cCfg.κ x.χ x.F = x.G.vizing x.cCfg.κ x.χ Fpref := by
        rw [vizingAt_eq_vizing_vizingAtFan, hact_eq]
      have hbuf_pref : ∀ (i : ℕ) (hi : i < Fpref.leaves.length),
          x.vsL.getD i 0 = Fpref.leaves[i].vertex ∧
          x.esL.getD i 0 = Fpref.leaves[i].edge ∧
          x.csL.getD i 0 = Fpref.leaves[i].color := by
        intro i hi
        have hi' : i < x.F.leaves.length := by rw [hFpref_len] at hi; omega
        simpa [hFpref_def] using hPre.buf_eq i hi'
      rw [hact_eq, hv_eq]
      have hFpref_c : Fpref.center = x.F.center := rfl
      have hFpref_p : Fpref.prime = x.F.prime := rfl
      sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, Fpref, x.vsL, x.esL, x.csL)
      sep_step
    · -- `col ≠ 0`: `x.χ x.F.leaves[j + 1].edge ≠ none` -> run on `x.F`
      have hsome : x.χ x.F.leaves[EdgeGraph.repeatIndex x.F + 1].edge ≠ none :=
        fun h => hcond_1 (hcol0.mpr h)
      have hact_eq : vizingAtFan x.χ x.F = x.F := by simp [vizingAtFan, hjp1_lt, hsome]
      have hF_valid : x.G.IsVizingFan x.cCfg.κ x.χ x.F := hact_eq ▸ hPre.fan_valid
      have hv_eq : vizingAt x.G x.cCfg.κ x.χ x.F = x.G.vizing x.cCfg.κ x.χ x.F := by
        rw [vizingAt_eq_vizing_vizingAtFan, hact_eq]
      rw [hact_eq, hv_eq]
      sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F, x.vsL, x.esL, x.csL)
      sep_step
  · -- `¬ (j + 1 < k)` -> run on `x.F`
    have hnot_lt : ¬ (EdgeGraph.repeatIndex x.F + 1 < x.F.leaves.length) := by wr_omega
    have hact_eq : vizingAtFan x.χ x.F = x.F := by simp [vizingAtFan, hnot_lt]
    have hF_valid : x.G.IsVizingFan x.cCfg.κ x.χ x.F := hact_eq ▸ hPre.fan_valid
    have hv_eq : vizingAt x.G x.cCfg.κ x.χ x.F = x.G.vizing x.cCfg.κ x.χ x.F := by
      rw [vizingAt_eq_vizing_vizingAtFan, hact_eq]
    rw [hact_eq, hv_eq]
    sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F, x.vsL, x.esL, x.csL)
    sep_step

/-! ### `vizingAtFanProg`: copy fan out of `FanPool`, run `vizingAtProg`, zero buffers -/

/-- Copy fan `fid` out of `FanPool` into `(vBuf, eBuf, cBuf)`, run `vizingAtProg`, zero the
scratch buffers, and return `dam`. -/
wram_def vizingAtFanProg (fReadField fCopyOut fVizingAt fZeroBuf3 : ℕ)
    (cH, uH, fpH, fid, vBuf, eBuf, cBuf, outBuf) {
  u := fReadField(fpH, fid, 1)
  alpha := fReadField(fpH, fid, 2)
  k := fCopyOut(fpH, fid, vBuf, eBuf, cBuf)
  dam := fVizingAt(cH, uH, u, alpha, k, vBuf, eBuf, cBuf, outBuf)
  d := fZeroBuf3(vBuf, eBuf, cBuf, k)
  return dam
}

structure VizingAtFanCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : VizingFan ℕ ℕ
  cap : ℕ

structure VizingAtFanPre (x : VizingAtFanCtx) : Prop where
  m_eq : x.fpCfg.m = x.cCfg.m
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  nonempty : x.F.leaves ≠ []
  fan_valid : x.G.IsVizingFan x.cCfg.κ x.χ (vizingAtFan x.χ x.F)
  edges_lt : ∀ l ∈ x.F.leaves, l.edge < x.cCfg.m
  len_le : x.F.leaves.length ≤ x.cap

def vizingAtFanSpec (w : ℕ) : OSpec DictState VizingAtFanCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧
        VizingAtFanPre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2
  post := fun x args ds dam ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (vBuf : ℕ) (eBuf : ℕ) (cBuf : ℕ) (outBuf : ℕ),
      let F_act := vizingAtFan x.χ x.F
      let q := x.G.vizingDamagedQuery x.cCfg.κ x.χ F_act
      ⌜args = [cH, uH, fpH, x.fid, vBuf, eBuf, cBuf, outBuf] ∧
        DictPreservesNonPhi ds ds' ∧
        dam = (ds' (keyPsi q.1 q.2)).elim 0 (· + 1) ∧
        EdgeGraph.IsFindComponentResult x.U q.1 q.2 (if dam = 0 then none else x.idMap (dam - 1)) ∧
        (0 < dam → ∃ g, x.idMap (dam - 1) = some g ∧ g ∈ x.U ∧ g.colorAt q.1 = some q.2 ∧ dam - 1 < x.cCfg.m) ∧
        (dam = 0 → ∀ g ∈ x.U, g.colorAt q.1 ≠ some q.2)⌝ *
      coloringDS w cH x.cCfg x.G (vizingAt x.G x.cCfg.κ x.χ x.F).1 ds' *
      uCompDS w uH x.cCfg x.uCfg x.G (vizingAt x.G x.cCfg.κ x.χ x.F).1 x.U x.idMap ds' *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb *
      Assn.free vBuf x.cap * Assn.free eBuf x.cap * Assn.free cBuf x.cap *
      Assn.free outBuf 2

theorem vizingAtFanProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fCopyOut fVizingAt fZeroBuf3 : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (vizingAtFanProg fReadField fCopyOut fVizingAt fZeroBuf3))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hCopyOut : OMeets (rdictOracle w dp isPriv) w p fCopyOut
      (((fanPoolCopyOutSpec w).withCost fun x _ =>
        80 * x.2.2.2.2.2.2.2.2.1.leaves.length + 80).toOSpec DictState))
    (hVizingAt : OMeets (rdictOracle w dp isPriv) w p fVizingAt
      ((vizingAtSpec w).withCost fun x _ =>
        5200 * (vizingAt x.G x.cCfg.κ x.χ x.F).2 + 35 * x.F.leaves.length + 120))
    (hZeroBuf3 : OMeets (rdictOracle w dp isPriv) w p fZeroBuf3
      ((zeroBuf3Spec.withCost fun x _ => 45 * x.2.2.2 + 25).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((vizingAtFanSpec w).withCost fun x _ =>
        5200 * (vizingAt x.G x.cCfg.κ x.χ x.F).2 + 160 * x.F.leaves.length + 380) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfid_lt := hPre.fid_lt
  have hfid_some := hPre.fid_some
  have hlen_le := hPre.len_le
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.F.center := (hr1 x.F hfid_some).2.1 rfl
  subst hu_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.F.prime := (hr2 x.F hfid_some).2.2.1 rfl
  subst hα_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb, x.F, x.cap) with hk_eq
  subst hk_eq
  set vsL' := x.F.leafVertices ++ List.replicate (x.cap - x.F.leaves.length) 0
  set esL' := x.F.leafEdges ++ List.replicate (x.cap - x.F.leaves.length) 0
  set csL' := x.F.leafColors ++ List.replicate (x.cap - x.F.leaves.length) 0
  have hvs_l : vsL'.length = x.cap := by simp [vsL', VizingFan.leafVertices]; omega
  have hes_l : esL'.length = x.cap := by simp [esL', VizingFan.leafEdges]; omega
  have hcs_l : csL'.length = x.cap := by simp [csL', VizingFan.leafColors]; omega
  have hbuf_eq : ∀ (i : ℕ) (hi : i < x.F.leaves.length),
      vsL'.getD i 0 = x.F.leaves[i].vertex ∧
      esL'.getD i 0 = x.F.leaves[i].edge ∧
      csL'.getD i 0 = x.F.leaves[i].color := by
    intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [List.getD_eq_getElem _ _ (by omega)]
      dsimp only [vsL']
      rw [List.getElem_append_left (by simp [VizingFan.leafVertices]; omega)]
      simp [VizingFan.leafVertices]
    · rw [List.getD_eq_getElem _ _ (by omega)]
      dsimp only [esL']
      rw [List.getElem_append_left (by simp [VizingFan.leafEdges]; omega)]
      simp [VizingFan.leafEdges]
    · rw [List.getD_eq_getElem _ _ (by omega)]
      dsimp only [csL']
      rw [List.getElem_append_left (by simp [VizingFan.leafColors]; omega)]
      simp [VizingFan.leafColors]
  have hzv : ∀ j, x.F.leaves.length ≤ j → j < vsL'.length → vsL'.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    dsimp only [vsL']
    rw [List.getElem_append_right (by simp [VizingFan.leafVertices]; omega), List.getElem_replicate]
  have hze : ∀ j, x.F.leaves.length ≤ j → j < esL'.length → esL'.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    dsimp only [esL']
    rw [List.getElem_append_right (by simp [VizingFan.leafEdges]; omega), List.getElem_replicate]
  have hzc : ∀ j, x.F.leaves.length ≤ j → j < csL'.length → csL'.getD j 0 = 0 := by
    intro j hj1 hj2; rw [List.getD_eq_getElem _ _ hj2]
    dsimp only [csL']
    rw [List.getElem_append_right (by simp [VizingFan.leafColors]; omega), List.getElem_replicate]
  let vCtx : VizingAtCtx := ⟨x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap, x.F, vsL', esL', csL'⟩
  have hvPre : VizingAtPre vCtx :=
    ⟨hPre.nonempty, hPre.fan_valid, hPre.edges_lt,
     by simp [vCtx, hvs_l, hlen_le], by simp [vCtx, hes_l, hlen_le],
     by simp [vCtx, hcs_l, hlen_le], hbuf_eq⟩
  sep_step from vCtx
  dsimp only [vCtx] at *
  have hle1 : x.F.leaves.length ≤ vsL'.length := by omega
  have hle2 : x.F.leaves.length ≤ esL'.length := by omega
  have hle3 : x.F.leaves.length ≤ csL'.length := by omega
  sep_step from (vsL', esL', csL', x.F.leaves.length)
  rw [hvs_l, hes_l, hcs_l]
  sep_step

/-! ### `deleteFanUEdgeProg`: delete a fan's associated u-edge `e_F` from `UCompDS` -/

/-- Read `(u, v₁, e₁, α)` of fan `fid` from `FanPool` and delete the corresponding u-edge from
`UCompDS`. -/
wram_def deleteFanUEdgeProg (fReadField fDelEdge : ℕ) (cH, uH, fpH, fid) {
  u := fReadField(fpH, fid, 1)
  v1 := fReadField(fpH, fid, 5)
  e1 := fReadField(fpH, fid, 6)
  alpha := fReadField(fpH, fid, 2)
  d := fDelEdge(cH, uH, u, v1, e1, alpha)
  return 0
}

structure DeleteFanUEdgeCtx where
  cCfg : ColoringCfg
  uCfg : UCompCfg
  fpCfg : FanPoolCfg
  G : EdgeGraph ℕ ℕ
  χ : ℕ → Option ℕ
  U : Finset (UComponent ℕ ℕ)
  idMap : ℕ → Option (UComponent ℕ ℕ)
  ℱ : Finset (VizingFan ℕ ℕ)
  fanMap : ℕ → Option (VizingFan ℕ ℕ)
  pref : VizingFan ℕ ℕ → List ℕ
  S : Finset ℕ
  fb : ℕ
  lb : ℕ
  fid : ℕ
  F : VizingFan ℕ ℕ
  eF : UEdge ℕ ℕ

structure DeleteFanUEdgePre (x : DeleteFanUEdgeCtx) : Prop where
  fid_lt : x.fid < x.fpCfg.m
  fid_some : x.fanMap x.fid = some x.F
  fan_edge : EdgeGraph.IsVizingFanOfUEdge x.F x.eF
  eF_lt : x.eF.edge < x.cCfg.m

def deleteFanUEdgeSpec (w : ℕ) : OSpec DictState DeleteFanUEdgeCtx where
  pre := fun x args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ),
      ⌜args = [cH, uH, fpH, x.fid] ∧ DeleteFanUEdgePre x⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ x.U x.idMap ds *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb
  post := fun x args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (fpH : ℕ) (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, fpH, x.fid] ∧ r = 0 ∧
        eraseFanUEdge x.U x.F = x.U.erase (.edge x.eF) ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH x.cCfg x.G x.χ ds' *
      uCompDS w uH x.cCfg x.uCfg x.G x.χ (eraseFanUEdge x.U x.F) idMap' ds' *
      fanPoolDS w fpH x.fpCfg x.G x.ℱ x.fanMap x.pref x.S x.fb x.lb

theorem deleteFanUEdgeProg_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fReadField fDelEdge : ℕ}
    (hw : 12 < 2 ^ w) (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (deleteFanUEdgeProg fReadField fDelEdge))
    (isPriv : ℕ → Bool)
    (hReadField : OMeets (rdictOracle w dp isPriv) w p fReadField
      (((fanPoolReadFieldSpec w).withCost fun _ _ => 45).toOSpec DictState))
    (hDelEdge : OMeets (rdictOracle w dp isPriv) w p fDelEdge
      ((uDeleteEdgeSpec w).withCost fun _ _ => 1520)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((deleteFanUEdgeSpec w).withCost fun _ _ => 1740) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter x with hPre
  sep_words
  have hfid_lt := hPre.fid_lt
  have hfid_some := hPre.fid_some
  have hfe := hPre.fan_edge
  have he1_lt_m : x.eF.edge < x.cCfg.m := hPre.eF_lt
  have huEq : x.F.uEdge? = some x.eF := VizingFan.uEdge?_eq_some_of_isVizingFanOfUEdge hfe
  have herase : eraseFanUEdge x.U x.F = x.U.erase (.edge x.eF) := by
    simp [eraseFanUEdge, huEq]
  have hleaves : ∃ l rest, x.F.leaves = l :: rest ∧ l.vertex = x.eF.leaf ∧ l.edge = x.eF.edge := by
    cases hl : x.F.leaves with
    | nil => exact absurd hl hfe.2.2.1
    | cons l rest =>
      refine ⟨l, rest, rfl, ?_, ?_⟩
      · have := hfe.2.2.2.1; simpa [VizingFan.firstVertex, hl] using this
      · have := hfe.2.2.2.2; simpa [VizingFan.firstEdge, hl] using this
  obtain ⟨l0, rest0, hleaves_eq, hl0_v, hl0_e⟩ := hleaves
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr1
  have hu_eq : u = x.eF.center := ((hr1 x.F hfid_some).2.1 rfl).trans hfe.1
  subst hu_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr5
  have hv_eq : v1 = x.eF.leaf := by
    have := (hr5 x.F hfid_some).2.2.2.2.1 rfl; rw [hleaves_eq] at this; exact this.trans hl0_v
  subst hv_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr6
  have he_eq : e1 = x.eF.edge := by
    have := (hr6 x.F hfid_some).2.2.2.2.2.1 rfl; rw [hleaves_eq] at this; exact this.trans hl0_e
  subst he_eq
  sep_step from (x.fpCfg, x.G, x.ℱ, x.fanMap, x.pref, x.S, x.fb, x.lb) with hr2
  have hα_eq : alpha = x.eF.color := ((hr2 x.F hfid_some).2.2.1 rfl).trans hfe.2.1
  subst hα_eq
  sep_step from (x.cCfg, x.uCfg, x.G, x.χ, x.U, x.idMap) with hres hr0 hr1 hr01 hpres
  have hU'_eq : U' = x.U.erase (.edge x.eF) := by
    rcases hr01 with rfl | rfl
    · simp only [↓reduceIte] at hres
      have hnot : UComponent.edge x.eF ∉ x.U := fun hm => by cases hres.1 hm
      exact (hr0 rfl).1.trans (Finset.erase_eq_of_notMem hnot).symm
    · exact hr1 rfl
  rw [hU'_eq, ← herase]
  sep_step

end Vizing.Sec7Prog
