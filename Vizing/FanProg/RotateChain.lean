module

public import Vizing.FanProg.MultiChainBasic
public import Vizing.DS9.ColoringSet
public import Vizing.DS9.UCompOps
public import Vizing.Multi.MultiUAvoid
public import WordRAM.Syntax

/-!
# Parent-chain rotation for multigraph Vizing fans (`rotateMultiChainProg`, Lemma A.6 part 1)

Implements and verifies reverse-order parent-chain rotation along `F.parentChain targetIdx` with
zero scratch allocation, on both `ColoringDS` alone and synchronized `(ColoringDS, UCompDS)`:

* `rotateMultiChainProg`: walks `cur` up `pBuf` from `targetIdx` to `0`, shifting colors along
  `F.parentChainEdges targetIdx` via `colSet` (setting the terminal edge to `none` if `newCol = 0`,
  or `some newCol` if `0 < newCol`). Runs in `1715 * |F.parentChain targetIdx| + 45` oracle steps.
* `rotateMultiChainUProg`: identical loop using `uColSet` to keep `(ColoringDS, UCompDS)`
  synchronized without requiring `G.IsSeparable`. Runs in `2565 * |F.parentChain targetIdx| + 45`
  oracle steps.
* `lemma_A_6_part1_prog`: packages Lemma A.6 part 1 (`vizing-for-multi.tex`, lines 66–75), showing
  that `rotateMultiChainUProg` with `newCol = 0` on a `U`-avoiding multigraph Vizing fan `F` of
  `uEdge ∈ U` updates `(ColoringDS, UCompDS)` to `EdgeGraph.rotateMultiFan χ F idx` and damages no
  u-component in `U \ {uEdge}`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.FanProg

/-! ### Pure helpers for reverse parent-chain traversal -/

private theorem parentChain_getElem_zero {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length) :
    (F.parentChain targetIdx)[0]'(List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx)) = 0 := by
  rw [← List.head_eq_getElem_zero (F.parentChain_ne_nil targetIdx)]
  exact (F.parentChain_spec hp htarget).1

private theorem parentChain_getElem_eq_zero_iff {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length)
    {t : ℕ} (ht : t < (F.parentChain targetIdx).length) :
    (F.parentChain targetIdx)[t]'ht = 0 ↔ t = 0 := by
  constructor
  · intro h0
    by_contra hne
    have hpw := (F.parentChain_spec hp htarget).2.2.1
    have hlt := List.pairwise_iff_getElem.mp hpw 0 t (by omega) ht (by omega)
    rw [parentChain_getElem_zero hp htarget, h0] at hlt
    omega
  · rintro rfl
    exact parentChain_getElem_zero hp htarget

private theorem parentChain_getElem_last {F : MultiVizingFan ℕ ℕ} {targetIdx : ℕ} :
    (F.parentChain targetIdx)[(F.parentChain targetIdx).length - 1]'(by
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx); omega) = targetIdx := by
  rw [← List.getLast_eq_getElem (F.parentChain_ne_nil targetIdx)]
  exact F.parentChain_getLast targetIdx

private theorem parentChainVertices_getElem_last {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length) :
    (F.parentChainVertices targetIdx)[(F.parentChainVertices targetIdx).length - 1]'(by
      rw [F.parentChainVertices_length hp htarget]
      have := List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx); omega) =
      (F.leaves[targetIdx]'htarget).vertex := by
  have hlen := F.parentChainVertices_length hp htarget
  have hpos : 0 < (F.parentChain targetIdx).length :=
    List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx)
  have hget := F.parentChainVertices_getElem hp htarget (t := (F.parentChainVertices targetIdx).length - 1)
    (by omega)
  dsimp only at hget
  rw [hget]
  have hlast : (F.parentChain targetIdx)[(F.parentChainVertices targetIdx).length - 1]'(by omega) =
      targetIdx := by
    have : (F.parentChainVertices targetIdx).length - 1 = (F.parentChain targetIdx).length - 1 := by omega
    simp only [this, parentChain_getElem_last]
  simp only [hlast]

private theorem parentChainEdges_getLast_eq {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length)
    (hne : F.parentChainEdges targetIdx ≠ []) :
    (F.parentChainEdges targetIdx).getLast hne = (F.leaves[targetIdx]'htarget).edge := by
  have hlen := F.parentChainEdges_length hp htarget
  have hpos : 0 < (F.parentChain targetIdx).length :=
    List.length_pos_iff.mpr (F.parentChain_ne_nil targetIdx)
  rw [List.getLast_eq_getElem hne]
  have hget := F.parentChainEdges_getElem hp htarget (t := (F.parentChainEdges targetIdx).length - 1)
    (by omega)
  dsimp only at hget
  rw [hget]
  have hlast : (F.parentChain targetIdx)[(F.parentChainEdges targetIdx).length - 1]'(by omega) =
      targetIdx := by
    have : (F.parentChainEdges targetIdx).length - 1 = (F.parentChain targetIdx).length - 1 := by omega
    simp only [this, parentChain_getElem_last]
  simp only [hlast]

private theorem rotateChainSuffix_zero_eq {F : MultiVizingFan ℕ ℕ}
    (hp : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r)
    {targetIdx : ℕ} (htarget : targetIdx < F.leaves.length)
    {χ : ℕ → Option ℕ} (hnd : (F.parentChainEdges targetIdx).Nodup) (newCol : ℕ) :
    rotateChainSuffix χ (F.parentChainEdges targetIdx) (if newCol = 0 then none else some newCol) 0 =
      if newCol = 0 then EdgeGraph.rotateMultiFan χ F targetIdx
      else Function.update (EdgeGraph.rotateMultiFan χ F targetIdx)
        (F.leaves[targetIdx]'htarget).edge (some newCol) := by
  by_cases h0 : newCol = 0
  · simp only [h0, ↓reduceIte]
    exact rotateChainSuffix_zero_none χ (F.parentChainEdges targetIdx)
  · simp only [h0, ↓reduceIte]
    have hne : F.parentChainEdges targetIdx ≠ [] := by
      intro hnil
      have hlen := F.parentChainEdges_length hp htarget
      rw [hnil] at hlen
      exact F.parentChain_ne_nil targetIdx (List.eq_nil_of_length_eq_zero (by simpa using hlen.symm))
    rw [rotateChainSuffix_zero_some χ hnd hne newCol, parentChainEdges_getLast_eq hp htarget hne]
    rfl

/-! ### `rotateMultiChainProg`: parent-chain rotation on `ColoringDS` -/

/-- Rotate the parent chain `F.parentChain targetIdx` in reverse order on `ColoringDS` via `fColSet`,
setting the terminal edge `F.leaves[targetIdx].edge` to `none` when `newCol = 0` or `some newCol`
when `0 < newCol`. Uses zero scratch memory. -/
wram_def rotateMultiChainProg (fColSet : ℕ) (cH, targetIdx, newCol, eBuf, pBuf) {
  cur := targetIdx
  nextCol := newCol
  done := 0
  while done == 0 {
    eCur := mem[eBuf + cur]
    oldCol := fColSet(cH, eCur, nextCol)
    if cur == 0 {
      done := 1
    } else {
      nextCol := oldCol
      cur := mem[pBuf + cur]
    }
  }
  return 0
}

/-- Specification of `rotateMultiChainProg`: updates `coloringDS` along `F.parentChain targetIdx`,
producing `EdgeGraph.rotateMultiFan χ F targetIdx` when `newCol = 0` or
`Function.update (EdgeGraph.rotateMultiFan χ F targetIdx) F.leaves[targetIdx].edge (some newCol)`
when `0 < newCol`, preserving `DictPreservesNonPhi`. -/
def rotateMultiChainSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      MultiVizingFan ℕ ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, G, χ, F, targetIdx, newCol, esL, psL) args ds =>
    ⨆ (cH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, targetIdx, newCol, eBuf, pBuf] ∧
        (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r) ∧
        targetIdx < F.leaves.length ∧
        G.IsValidRotationChain cCfg.κ χ F.center
          (F.parentChainVertices targetIdx) (F.parentChainEdges targetIdx) ∧
        newCol ≤ cCfg.κ ∧
        (0 < newCol → newCol ∈ G.miss cCfg.κ χ F.center ∧
          ∀ h : targetIdx < F.leaves.length, newCol ∈ G.miss cCfg.κ χ (F.leaves[targetIdx]'h).vertex) ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ psL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          esL.getD i 0 = F.leaves[i].edge ∧ psL.getD i 0 = F.leaves[i].parent)⌝ *
      coloringDS w cH cCfg G χ ds * Assn.list eBuf esL * Assn.list pBuf psL
  post := fun (cCfg, G, χ, F, targetIdx, newCol, esL, psL) args ds r ds' =>
    ⨆ (cH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let χ' :=
        if newCol = 0 then EdgeGraph.rotateMultiFan χ F targetIdx
        else Function.update (EdgeGraph.rotateMultiFan χ F targetIdx)
          (F.leaves.getD targetIdx ⟨0, 0, ∅, 0⟩).edge (some newCol)
      ⌜args = [cH, targetIdx, newCol, eBuf, pBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' * Assn.list eBuf esL * Assn.list pBuf psL

theorem rotateMultiChainProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateMultiChainProg fColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((rotateMultiChainSpec w).withCost fun (_, _, _, F, targetIdx, _, _, _) _ =>
        1715 * (F.parentChain targetIdx).length + 45) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, G, χ, F, targetIdx, newCol, esL, psL⟩ with
    hpar htarget hc hnew_le hnew_miss hes_len hps_len hbuf_eq
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  set ch := F.parentChain targetIdx
  set es := F.parentChainEdges targetIdx
  set ws := F.parentChainVertices targetIdx
  set optC : Option ℕ := if newCol = 0 then none else some newCol
  have hch_ne : ch ≠ [] := F.parentChain_ne_nil targetIdx
  have hch_pos : 0 < ch.length := List.length_pos_iff.mpr hch_ne
  have hes_ch_len : es.length = ch.length := F.parentChainEdges_length hpar htarget
  have hws_ch_len : ws.length = ch.length := F.parentChainVertices_length hpar htarget
  have hnd : es.Nodup := hc.es_nodup
  have hoptC_ok : ∀ col, optC = some col →
      col ∈ G.miss cCfg.κ χ F.center ∧
      col ∈ G.miss cCfg.κ χ (ws[ws.length - 1]'(by omega)) := by
    intro col hcol
    by_cases h0 : newCol = 0
    · simp [optC, h0] at hcol
    · simp only [optC, h0, ↓reduceIte, Option.some.injEq] at hcol
      subst hcol
      obtain ⟨hmu, hmv⟩ := hnew_miss (by omega)
      refine ⟨hmu, ?_⟩
      rw [parentChainVertices_getElem_last hpar htarget]
      exact hmv htarget
  sep_step; sep_step; sep_step
  have hinit_col : coloringDS w cH cCfg G χ ds =
      coloringDS w cH cCfg G (rotateChainSuffix χ es optC ch.length) ds := by
    rw [← hes_ch_len, rotateChainSuffix_length]
  sep_apply hinit_col.le
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × DictState × ℕ × ℕ) =>
    let rem := st.1; let curV := st.2.1; let nextV := st.2.2.1; let dn := st.2.2.2.1
    let dsCur := st.2.2.2.2.1; let eT := st.2.2.2.2.2.1; let oT := st.2.2.2.2.2.2
    ⟨[cH, targetIdx, newCol, eBuf, pBuf, curV, nextV, dn, eT, oT],
      dsCur,
      rem ≤ ch.length ∧ dn ≤ 1 ∧ (dn = 1 ↔ rem = 0) ∧
        DictPreservesNonPhi ds dsCur ∧
        (∀ (hpos : 0 < rem) (hle : rem ≤ ch.length),
          curV = ch[rem - 1]'(by omega) ∧
          nextV = (if h : rem < es.length then χ (es[rem]'h) else optC).getD 0),
      1715 * rem + 15,
      [coloringDS w cH cCfg G (rotateChainSuffix χ es optC rem) dsCur,
        Assn.list eBuf esL, Assn.list pBuf psL]⟩)
    (fun st => st.1)
    from (ch.length, targetIdx, newCol, 0, ds, 0, 0)
    with ⟨rem, curV, nextV, dn, dsCur, eT, oT⟩
  · have hrem_le : rem ≤ ch.length := by assumption
    have hdn_le : dn ≤ 1 := by assumption
    have hdn_iff : dn = 1 ↔ rem = 0 := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hpos_inv : ∀ (hpos : 0 < rem) (hle : rem ≤ ch.length),
        curV = ch[rem - 1]'(by omega) ∧
        nextV = (if h : rem < es.length then χ (es[rem]'h) else optC).getD 0 := by assumption
    have hrem_pos : 0 < rem := by
      by_contra hle; have h0 : rem = 0 := by omega
      have := hdn_iff.mpr h0; omega
    obtain ⟨hcur_eq, hnext_eq⟩ := hpos_inv hrem_pos hrem_le
    set t := rem - 1
    have ht_lt_ch : t < ch.length := by omega
    have ht_lt_es : t < es.length := by omega
    have ht1_eq : t + 1 = rem := by omega
    have hcur_lt_F : curV < F.leaves.length := by
      rw [hcur_eq]
      exact lt_of_le_of_lt ((F.parentChain_spec hpar htarget).2.1 _ (List.getElem_mem ht_lt_ch)) htarget
    have heCur_eq : esL[curV]'(by omega) = es[t]'ht_lt_es := by
      have h1 := (hbuf_eq curV hcur_lt_F).1
      rw [List.getD_eq_getElem esL 0 (by omega)] at h1
      rw [h1]
      have h2 := F.parentChainEdges_getElem hpar htarget ht_lt_es
      dsimp only at h2
      rw [h2]; simp [hcur_eq, t, ch]
    have heCur_mem : es[t]'ht_lt_es ∈ G.edges := (hc.edges_mem t ht_lt_es).1
    have heCur_lt_m : es[t]'ht_lt_es < cCfg.m := Finset.mem_range.mp (hE ▸ heCur_mem)
    have hopt_next : (if nextV = 0 then none else some nextV) =
        (if h : t + 1 < es.length then χ (es[t + 1]'h) else optC) := by
      rw [hnext_eq]
      by_cases hlt : t + 1 < es.length
      · have hrem_lt : rem < es.length := by omega
        simp only [hrem_lt, hlt, ↓reduceDIte]
        obtain ⟨c0, hc0, hc0_miss⟩ := hc.step_miss t hlt
        have hc0_pos : 1 ≤ c0 := (EdgeGraph.mem_miss.mp hc0_miss).1.1
        have hidx_eq : es[rem]'hrem_lt = es[t + 1]'hlt := by congr 1; omega
        rw [hidx_eq, hc0]
        simp [Nat.ne_of_gt hc0_pos]
      · have hrem_not : ¬ rem < es.length := by omega
        simp only [hrem_not, hlt, ↓reduceDIte]
        by_cases h0 : newCol = 0
        · simp [optC, h0]
        · simp [optC, h0]
    have hnext_le : nextV ≤ cCfg.κ := by
      rw [hnext_eq]
      by_cases hrem_lt : rem < es.length
      · simp only [hrem_lt, ↓reduceDIte]
        obtain ⟨c0, hc0, hc0_miss⟩ := hc.step_miss t (by omega)
        have hidx_eq : es[rem]'hrem_lt = es[t + 1]'(by omega) := by congr 1; omega
        rw [hidx_eq, hc0]
        exact (EdgeGraph.mem_miss.mp hc0_miss).1.2
      · simp only [hrem_lt, ↓reduceDIte]
        by_cases h0 : newCol = 0
        · simp [optC, h0]
        · simpa [optC, h0] using hnew_le
    have hmiss_step : 1 ≤ nextV →
        rotateChainSuffix χ es optC rem (es[t]'ht_lt_es) ≠ some nextV →
        ∀ x ∈ G.ends (es[t]'ht_lt_es), nextV ∈ G.miss cCfg.κ (rotateChainSuffix χ es optC rem) x := by
      intro hnv_pos _
      have hsome : (if h : t + 1 < es.length then χ (es[t + 1]'h) else optC) = some nextV := by
        rw [← hopt_next]; simp [Nat.ne_of_gt hnv_pos]
      rw [← ht1_eq]
      exact rotateChainSuffix_step_miss hproper hc hoptC_ok ht_lt_es hsome
    sep_step
    rw [heCur_eq]
    sep_step from (cCfg, G, rotateChainSuffix χ es optC rem) with hpres_step hold_eq
    have hupd_eq :
        Function.update (rotateChainSuffix χ es optC rem) (es[t]'ht_lt_es)
          (if nextV = 0 then none else some nextV) =
        rotateChainSuffix χ es optC t := by
      rw [hopt_next, ← ht1_eq]
      exact rotateChainSuffix_step_update χ hnd optC ht_lt_es
    rw [hupd_eq]
    have hold_chi : oldCol = (χ (es[t]'ht_lt_es)).getD 0 := by
      rw [hold_eq, rotateChainSuffix_getElem_lt χ hnd optC ht_lt_es (by omega)]
    have hpres_next : DictPreservesNonPhi ds ds_1 := DictPreservesNonPhi.trans hpres hpres_step
    sep_step
    · have ht0 : t = 0 := (parentChain_getElem_eq_zero_iff hpar htarget ht_lt_ch).mp (hcur_eq ▸ hcond_1)
      have ht0_col : rotateChainSuffix χ es optC t = rotateChainSuffix χ es optC 0 := by rw [ht0]
      rw [ht0_col]
      sep_step
    · have ht_ne0 : t ≠ 0 := fun h => hcond_1 (hcur_eq.trans ((parentChain_getElem_eq_zero_iff hpar htarget ht_lt_ch).mpr h))
      have ht_pos : 0 < t := by omega
      obtain ⟨hr_lt, _, hpar_step⟩ :=
        (F.parentChain_spec hpar htarget).2.2.2 (t - 1) (by change t - 1 + 1 < ch.length; omega)
      have hpCur_eq : psL[curV]'(by omega) = ch[t - 1]'(by omega) := by
        have h1 := (hbuf_eq curV hcur_lt_F).2
        rw [List.getD_eq_getElem psL 0 (by omega)] at h1
        rw [h1]
        have hidx_t : t - 1 + 1 = t := by omega
        have hpar_t : (F.leaves[ch[t]'ht_lt_ch]'(by simpa [hidx_t] using hr_lt)).parent =
            ch[t - 1]'(by omega) := by
          simpa [hidx_t] using hpar_step
        simpa [hcur_eq] using hpar_t
      sep_step
      sep_step
      intro _ _
      refine ⟨hpCur_eq, ?_⟩
      simp only [ht_lt_es, ↓reduceDIte]
      exact hold_chi
  · have hdn_le : dn ≤ 1 := by assumption
    have hdn_iff : dn = 1 ↔ rem = 0 := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hrem0 : rem = 0 := hdn_iff.mp (by omega)
    subst hrem0
    rw [rotateChainSuffix_zero_eq hpar htarget hnd newCol]
    have hgetD_leaf : F.leaves.getD targetIdx ⟨0, 0, ∅, 0⟩ = F.leaves[targetIdx]'htarget :=
      List.getD_eq_getElem F.leaves _ htarget
    rw [← hgetD_leaf]
    sep_step
  · intro _ _
    refine ⟨(parentChain_getElem_last (F := F) (targetIdx := targetIdx)).symm, ?_⟩
    have hnot : ¬ ch.length < es.length := by omega
    simp only [hnot, ↓reduceDIte]
    by_cases h0 : newCol = 0
    · simp [optC, h0]
    · simp [optC, h0]

/-! ### `rotateMultiChainUProg`: synchronized parent-chain rotation on `(ColoringDS, UCompDS)` -/

/-- Synchronized parent-chain rotation on `(ColoringDS, UCompDS)` using `uColSet`. Sets the
terminal edge to `none` when `newCol = 0` or `some newCol` when `0 < newCol`. -/
wram_def rotateMultiChainUProg (fUColSet : ℕ) (cH, uH, targetIdx, newCol, eBuf, pBuf) {
  cur := targetIdx
  nextCol := newCol
  done := 0
  while done == 0 {
    eCur := mem[eBuf + cur]
    oldCol := fUColSet(cH, uH, eCur, nextCol)
    if cur == 0 {
      done := 1
    } else {
      nextCol := oldCol
      cur := mem[pBuf + cur]
    }
  }
  return 0
}

/-- Specification of `rotateMultiChainUProg`: updates both `coloringDS` and `uCompDS` along
`F.parentChain targetIdx`, without requiring `G.IsSeparable`. -/
def rotateMultiChainUSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      MultiVizingFan ℕ ℕ × ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, F, targetIdx, newCol, esL, psL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, targetIdx, newCol, eBuf, pBuf] ∧
        (∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r) ∧
        targetIdx < F.leaves.length ∧
        G.IsValidRotationChain cCfg.κ χ F.center
          (F.parentChainVertices targetIdx) (F.parentChainEdges targetIdx) ∧
        newCol ≤ cCfg.κ ∧
        (0 < newCol → newCol ∈ G.miss cCfg.κ χ F.center ∧
          ∀ h : targetIdx < F.leaves.length, newCol ∈ G.miss cCfg.κ χ (F.leaves[targetIdx]'h).vertex) ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ psL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          esL.getD i 0 = F.leaves[i].edge ∧ psL.getD i 0 = F.leaves[i].parent)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list eBuf esL * Assn.list pBuf psL
  post := fun (cCfg, uCfg, G, χ, U, idMap, F, targetIdx, newCol, esL, psL) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      let χ' :=
        if newCol = 0 then EdgeGraph.rotateMultiFan χ F targetIdx
        else Function.update (EdgeGraph.rotateMultiFan χ F targetIdx)
          (F.leaves.getD targetIdx ⟨0, 0, ∅, 0⟩).edge (some newCol)
      ⌜args = [cH, uH, targetIdx, newCol, eBuf, pBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' U idMap ds' *
      Assn.list eBuf esL * Assn.list pBuf psL

theorem rotateMultiChainUProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateMultiChainUProg fUColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((rotateMultiChainUSpec w).withCost fun (_, _, _, _, _, _, F, targetIdx, _, _, _) _ =>
        2565 * (F.parentChain targetIdx).length + 45) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, F, targetIdx, newCol, esL, psL⟩ with
    hpar htarget hc hnew_le hnew_miss hes_len hps_len hbuf_eq
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hW : ColoringWordOk w cCfg := by assumption
  have h1_lt : 1 < 2 ^ w := hW.one_lt
  set ch := F.parentChain targetIdx
  set es := F.parentChainEdges targetIdx
  set ws := F.parentChainVertices targetIdx
  set optC : Option ℕ := if newCol = 0 then none else some newCol
  have hch_ne : ch ≠ [] := F.parentChain_ne_nil targetIdx
  have hch_pos : 0 < ch.length := List.length_pos_iff.mpr hch_ne
  have hes_ch_len : es.length = ch.length := F.parentChainEdges_length hpar htarget
  have hws_ch_len : ws.length = ch.length := F.parentChainVertices_length hpar htarget
  have hnd : es.Nodup := hc.es_nodup
  have hoptC_ok : ∀ col, optC = some col →
      col ∈ G.miss cCfg.κ χ F.center ∧
      col ∈ G.miss cCfg.κ χ (ws[ws.length - 1]'(by omega)) := by
    intro col hcol
    by_cases h0 : newCol = 0
    · simp [optC, h0] at hcol
    · simp only [optC, h0, ↓reduceIte, Option.some.injEq] at hcol
      subst hcol
      obtain ⟨hmu, hmv⟩ := hnew_miss (by omega)
      refine ⟨hmu, ?_⟩
      rw [parentChainVertices_getElem_last hpar htarget]
      exact hmv htarget
  sep_step; sep_step; sep_step
  have hinit_col : coloringDS w cH cCfg G χ ds =
      coloringDS w cH cCfg G (rotateChainSuffix χ es optC ch.length) ds := by
    rw [← hes_ch_len, rotateChainSuffix_length]
  have hinit_u : uCompDS w uH cCfg uCfg G χ U idMap ds =
      uCompDS w uH cCfg uCfg G (rotateChainSuffix χ es optC ch.length) U idMap ds := by
    rw [← hes_ch_len, rotateChainSuffix_length]
  sep_apply hinit_col.le
  sep_apply hinit_u.le
  sep_while (fun (st : ℕ × ℕ × ℕ × ℕ × DictState × ℕ × ℕ) =>
    let rem := st.1; let curV := st.2.1; let nextV := st.2.2.1; let dn := st.2.2.2.1
    let dsCur := st.2.2.2.2.1; let eT := st.2.2.2.2.2.1; let oT := st.2.2.2.2.2.2
    ⟨[cH, uH, targetIdx, newCol, eBuf, pBuf, curV, nextV, dn, eT, oT],
      dsCur,
      rem ≤ ch.length ∧ dn ≤ 1 ∧ (dn = 1 ↔ rem = 0) ∧
        DictPreservesNonPhi ds dsCur ∧
        (∀ (hpos : 0 < rem) (hle : rem ≤ ch.length),
          curV = ch[rem - 1]'(by omega) ∧
          nextV = (if h : rem < es.length then χ (es[rem]'h) else optC).getD 0),
      2565 * rem + 15,
      [coloringDS w cH cCfg G (rotateChainSuffix χ es optC rem) dsCur,
        uCompDS w uH cCfg uCfg G (rotateChainSuffix χ es optC rem) U idMap dsCur,
        Assn.list eBuf esL, Assn.list pBuf psL]⟩)
    (fun st => st.1)
    from (ch.length, targetIdx, newCol, 0, ds, 0, 0)
    with ⟨rem, curV, nextV, dn, dsCur, eT, oT⟩
  · have hrem_le : rem ≤ ch.length := by assumption
    have hdn_le : dn ≤ 1 := by assumption
    have hdn_iff : dn = 1 ↔ rem = 0 := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hpos_inv : ∀ (hpos : 0 < rem) (hle : rem ≤ ch.length),
        curV = ch[rem - 1]'(by omega) ∧
        nextV = (if h : rem < es.length then χ (es[rem]'h) else optC).getD 0 := by assumption
    have hrem_pos : 0 < rem := by
      by_contra hle; have h0 : rem = 0 := by omega
      have := hdn_iff.mpr h0; omega
    obtain ⟨hcur_eq, hnext_eq⟩ := hpos_inv hrem_pos hrem_le
    set t := rem - 1
    have ht_lt_ch : t < ch.length := by omega
    have ht_lt_es : t < es.length := by omega
    have ht1_eq : t + 1 = rem := by omega
    have hcur_lt_F : curV < F.leaves.length := by
      rw [hcur_eq]
      exact lt_of_le_of_lt ((F.parentChain_spec hpar htarget).2.1 _ (List.getElem_mem ht_lt_ch)) htarget
    have heCur_eq : esL[curV]'(by omega) = es[t]'ht_lt_es := by
      have h1 := (hbuf_eq curV hcur_lt_F).1
      rw [List.getD_eq_getElem esL 0 (by omega)] at h1
      rw [h1]
      have h2 := F.parentChainEdges_getElem hpar htarget ht_lt_es
      dsimp only at h2
      rw [h2]; simp [hcur_eq, t, ch]
    have heCur_mem : es[t]'ht_lt_es ∈ G.edges := (hc.edges_mem t ht_lt_es).1
    have hopt_next : (if nextV = 0 then none else some nextV) =
        (if h : t + 1 < es.length then χ (es[t + 1]'h) else optC) := by
      rw [hnext_eq]
      by_cases hlt : t + 1 < es.length
      · have hrem_lt : rem < es.length := by omega
        simp only [hrem_lt, hlt, ↓reduceDIte]
        obtain ⟨c0, hc0, hc0_miss⟩ := hc.step_miss t hlt
        have hc0_pos : 1 ≤ c0 := (EdgeGraph.mem_miss.mp hc0_miss).1.1
        have hidx_eq : es[rem]'hrem_lt = es[t + 1]'hlt := by congr 1; omega
        rw [hidx_eq, hc0]
        simp [Nat.ne_of_gt hc0_pos]
      · have hrem_not : ¬ rem < es.length := by omega
        simp only [hrem_not, hlt, ↓reduceDIte]
        by_cases h0 : newCol = 0
        · simp [optC, h0]
        · simp [optC, h0]
    have hnext_le : nextV ≤ cCfg.κ := by
      rw [hnext_eq]
      by_cases hrem_lt : rem < es.length
      · simp only [hrem_lt, ↓reduceDIte]
        obtain ⟨c0, hc0, hc0_miss⟩ := hc.step_miss t (by omega)
        have hidx_eq : es[rem]'hrem_lt = es[t + 1]'(by omega) := by congr 1; omega
        rw [hidx_eq, hc0]
        exact (EdgeGraph.mem_miss.mp hc0_miss).1.2
      · simp only [hrem_lt, ↓reduceDIte]
        by_cases h0 : newCol = 0
        · simp [optC, h0]
        · simpa [optC, h0] using hnew_le
    have hmiss_step : 1 ≤ nextV →
        rotateChainSuffix χ es optC rem (es[t]'ht_lt_es) ≠ some nextV →
        ∀ x ∈ G.ends (es[t]'ht_lt_es), nextV ∈ G.miss cCfg.κ (rotateChainSuffix χ es optC rem) x := by
      intro hnv_pos _
      have hsome : (if h : t + 1 < es.length then χ (es[t + 1]'h) else optC) = some nextV := by
        rw [← hopt_next]; simp [Nat.ne_of_gt hnv_pos]
      rw [← ht1_eq]
      exact rotateChainSuffix_step_miss hproper hc hoptC_ok ht_lt_es hsome
    sep_step
    rw [heCur_eq]
    sep_step from (cCfg, uCfg, G, rotateChainSuffix χ es optC rem, U, idMap) with hpres_step hold_eq
    have hupd_eq :
        Function.update (rotateChainSuffix χ es optC rem) (es[t]'ht_lt_es)
          (if nextV = 0 then none else some nextV) =
        rotateChainSuffix χ es optC t := by
      rw [hopt_next, ← ht1_eq]
      exact rotateChainSuffix_step_update χ hnd optC ht_lt_es
    rw [hupd_eq]
    have hold_chi : oldCol = (χ (es[t]'ht_lt_es)).getD 0 := by
      rw [hold_eq, rotateChainSuffix_getElem_lt χ hnd optC ht_lt_es (by omega)]
    have hpres_next : DictPreservesNonPhi ds ds_1 := DictPreservesNonPhi.trans hpres hpres_step
    sep_step
    · have ht0 : t = 0 := (parentChain_getElem_eq_zero_iff hpar htarget ht_lt_ch).mp (hcur_eq ▸ hcond_1)
      have ht0_col : rotateChainSuffix χ es optC t = rotateChainSuffix χ es optC 0 := by rw [ht0]
      rw [ht0_col]
      sep_step
    · have ht_ne0 : t ≠ 0 := fun h => hcond_1 (hcur_eq.trans ((parentChain_getElem_eq_zero_iff hpar htarget ht_lt_ch).mpr h))
      have ht_pos : 0 < t := by omega
      obtain ⟨hr_lt, _, hpar_step⟩ :=
        (F.parentChain_spec hpar htarget).2.2.2 (t - 1) (by change t - 1 + 1 < ch.length; omega)
      have hpCur_eq : psL[curV]'(by omega) = ch[t - 1]'(by omega) := by
        have h1 := (hbuf_eq curV hcur_lt_F).2
        rw [List.getD_eq_getElem psL 0 (by omega)] at h1
        rw [h1]
        have hidx_t : t - 1 + 1 = t := by omega
        have hpar_t : (F.leaves[ch[t]'ht_lt_ch]'(by simpa [hidx_t] using hr_lt)).parent =
            ch[t - 1]'(by omega) := by
          simpa [hidx_t] using hpar_step
        simpa [hcur_eq] using hpar_t
      sep_step
      sep_step
      intro _ _
      refine ⟨hpCur_eq, ?_⟩
      simp only [ht_lt_es, ↓reduceDIte]
      exact hold_chi
  · have hdn_le : dn ≤ 1 := by assumption
    have hdn_iff : dn = 1 ↔ rem = 0 := by assumption
    have hpres : DictPreservesNonPhi ds dsCur := by assumption
    have hrem0 : rem = 0 := hdn_iff.mp (by omega)
    subst hrem0
    rw [rotateChainSuffix_zero_eq hpar htarget hnd newCol]
    have hgetD_leaf : F.leaves.getD targetIdx ⟨0, 0, ∅, 0⟩ = F.leaves[targetIdx]'htarget :=
      List.getD_eq_getElem F.leaves _ htarget
    rw [← hgetD_leaf]
    sep_step
  · intro _ _
    refine ⟨(parentChain_getElem_last (F := F) (targetIdx := targetIdx)).symm, ?_⟩
    have hnot : ¬ ch.length < es.length := by omega
    simp only [hnot, ↓reduceDIte]
    by_cases h0 : newCol = 0
    · simp [optC, h0]
    · simp [optC, h0]

/-! ### Lemma A.6 part 1 on `(ColoringDS, UCompDS)` -/

/-- Specification of **Lemma A.6 part 1**: rotating a `U`-avoiding multigraph Vizing fan `F` of
`uEdge ∈ U` to index `idx < F.leaves.length` updates both `coloringDS` and `uCompDS` to
`EdgeGraph.rotateMultiFan χ F idx` and damages no u-component in `U \ {uEdge}`. -/
def lemmaA6Part1Spec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      UEdge ℕ ℕ × ℕ × MultiVizingFan ℕ ℕ × ℕ × List ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, mu, F, idx, esL, psL) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, idx, 0, eBuf, pBuf] ∧
        G.IsSeparable cCfg.κ χ U ∧
        UComponent.edge uEdge ∈ U ∧
        G.IsMultiUAvoiding cCfg.κ mu χ U F ∧
        EdgeGraph.IsMultiVizingFanOfUEdge F uEdge ∧
        idx < F.leaves.length ∧
        F.leaves.length ≤ esL.length ∧ F.leaves.length ≤ psL.length ∧
        (∀ (i : ℕ) (hi : i < F.leaves.length),
          esL.getD i 0 = F.leaves[i].edge ∧ psL.getD i 0 = F.leaves[i].parent)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds *
      Assn.list eBuf esL * Assn.list pBuf psL
  post := fun (cCfg, uCfg, G, χ, U, idMap, uEdge, _mu, F, idx, esL, psL) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (eBuf : ℕ) (pBuf : ℕ),
      ⌜args = [cH, uH, idx, 0, eBuf, pBuf] ∧
        r = 0 ∧ DictPreservesNonPhi ds ds' ∧
        G.damagedSet cCfg.κ (EdgeGraph.rotateMultiFan χ F idx) (U.erase (.edge uEdge)) = ∅⌝ *
      coloringDS w cH cCfg G (EdgeGraph.rotateMultiFan χ F idx) ds' *
      uCompDS w uH cCfg uCfg G (EdgeGraph.rotateMultiFan χ F idx) U idMap ds' *
      Assn.list eBuf esL * Assn.list pBuf psL

/-- **Lemma A.6, part 1 (`lem:Vfans are safe:multi`)**: calling `rotateMultiChainUProg` with
`newCol = 0` on a `U`-avoiding multigraph Vizing fan `F` of `uEdge ∈ U` updates both `coloringDS`
and `uCompDS` to `EdgeGraph.rotateMultiFan χ F idx` in `2565 * |F.parentChain idx| + 45` oracle
steps and damages no u-component in `U \ {uEdge}`. -/
theorem lemma_A_6_part1_prog {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fUColSet : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (rotateMultiChainUProg fUColSet))
    (isPriv : ℕ → Bool)
    (hSet : OMeets (rdictOracle w dp isPriv) w p fUColSet
      ((uColSetSpec w).withCost fun _ _ => 2500)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((lemmaA6Part1Spec w).withCost fun (_, _, _, _, _, _, _, _, F, idx, _, _) _ =>
        2565 * (F.parentChain idx).length + 45) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  have hbase := rotateMultiChainUProg_omeets hf hp isPriv hSet
  rw [OMeets, hO] at hbase ⊢
  obtain ⟨body, hbody, htri⟩ := hbase
  refine ⟨body, hbody, ?_⟩
  rintro ⟨cCfg, uCfg, G, χ, U, idMap, uEdge, mu, F, idx, esL, psL⟩ args ds₀
  intro st ds ω h hfH c hP hd hin hok hw
  have h1 : ∀ {A B : Assn} {φ : Prop} {h' c'}, (⌜φ⌝ * A * B) h' c' → φ := by
    intro A B φ h' c' H
    rcases H with ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hφ, _⟩, _⟩; exact hφ.1
  rcases hP with ⟨h₁, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, hspec⟩
  simp only [OSpec.withCost, lemmaA6Part1Spec] at hspec
  rcases hspec with ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, hI, hCr⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨cH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨uH, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨eBuf, hI⟩
  rcases (Assn.iSup_apply _ _ _).mp hI with ⟨pBuf, hI⟩
  rcases hI with ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', hI1', hpbuf⟩
  rcases hI1' with ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', hI3', hebuf⟩
  rcases hI3' with ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', hI5', huds⟩
  rcases hI5' with ⟨hI7, hI8, cI7, cI8, hdisj4, hun4, hc4', hP0, hcds⟩
  rcases hP0 with ⟨⟨hargs, hU, heU, hFA, hFe, hidx, hes, hps, hbuf⟩, rfl, hcP⟩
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
  have hdam := (G.lemma_A_6 hproper hU heU hFA hFe).1 idx hidx
  have hpar : ∀ (r : ℕ) (hr : r < F.leaves.length), 0 < r → F.leaves[r].parent < r :=
    fun _ hr hpos => hFA.1.parent_lt hr hpos
  have hvc := hFA.1.parentChain_isValidRotationChain hidx
  have hpre_rot : (fun ρ ds => ⌜ρ = argRegs args ∧ ds = ds₀⌝ *
      ((rotateMultiChainUSpec w).withCost fun (_, _, _, _, _, _, F, targetIdx, _, _, _) _ =>
        2565 * (F.parentChain targetIdx).length + 45).pre
        (cCfg, uCfg, G, χ, U, idMap, F, idx, 0, esL, psL) args ds₀) st.regs ds h c := by
    refine ⟨Heap.empty, h₂, c₁, c₂, hdisj, hun, hc, ⟨⟨hreg_eq, hds_eq⟩, rfl, hc1⟩, ?_⟩
    simp only [OSpec.withCost, rotateMultiChainUSpec]
    refine ⟨hA, hC, cA, cC, hdisjA, hunA, hcA, ?_, hCr⟩
    refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of eBuf
      (Assn.le_iSup_of pBuf le_rfl))) hA cA ?_
    refine ⟨hI1, hI2, cI1, cI2, hdisj1, hun1, hc1', ?_, hpbuf⟩
    refine ⟨hI3, hI4, cI3, cI4, hdisj2, hun2, hc2', ?_, hebuf⟩
    refine ⟨hI5, hI6, cI5, cI6, hdisj3, hun3, hc3', ?_, huds⟩
    refine ⟨Heap.empty, hI8, cI7, cI8, hdisj4, hun4, hc4', ?_, hcds⟩
    exact ⟨⟨hargs, hpar, hidx, hvc, Nat.zero_le _, fun h => by omega, hes, hps, hbuf⟩, rfl, hcP⟩
  obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
    htri (cCfg, uCfg, G, χ, U, idMap, F, idx, 0, esL, psL) args ds₀ st ds ω h hfH c hpre_rot
      hd hin hok hw
  refine ⟨o, st', ds', k, h', c', hrun, ?_, hd', hin', hok', hk⟩
  simp only [OSpec.withCost, rotateMultiChainUSpec, lemmaA6Part1Spec, ↓reduceIte] at hq ⊢
  rcases hq with ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, hPost, hGC⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨cH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨uH', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨eBuf', hPost⟩
  rcases (Assn.iSup_apply _ _ _).mp hPost with ⟨pBuf', hPost⟩
  rcases hPost with ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', hP1', hpbuf'⟩
  rcases hP1' with ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', hP3', hebuf'⟩
  rcases hP3' with ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', hP5', huds'⟩
  rcases hP5' with ⟨hP7, hP8, cP7, cP8, hdisj4, hun4, hc4'', hQ, hcds'⟩
  rcases hQ with ⟨⟨hargs', hr0, hpres⟩, rfl, hcQ⟩
  refine ⟨hM, hG, cM, cG, hdisjM, hunM, hcM, ?_, hGC⟩
  refine Assn.le_iSup_of cH' (Assn.le_iSup_of uH' (Assn.le_iSup_of eBuf'
    (Assn.le_iSup_of pBuf' le_rfl))) hM cM ?_
  refine ⟨hP1, hP2, cP1, cP2, hdisj1, hun1, hc1'', ?_, hpbuf'⟩
  refine ⟨hP3, hP4, cP3, cP4, hdisj2, hun2, hc2'', ?_, hebuf'⟩
  refine ⟨hP5, hP6, cP5, cP6, hdisj3, hun3, hc3'', ?_, huds'⟩
  refine ⟨Heap.empty, hP8, cP7, cP8, hdisj4, hun4, hc4'', ?_, hcds'⟩
  exact ⟨⟨hargs', hr0, hpres, hdam⟩, rfl, hcQ⟩

end Vizing.FanProg
