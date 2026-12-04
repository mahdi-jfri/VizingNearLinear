module

public import Vizing.DS9.UCompInsert
public import Vizing.DS9.UCompOps
public import Vizing.FanProg.UBasic
public import Vizing.ConstructUFans.MainInit
public import WordRAM.Syntax

/-!
# Initial u-edge collection on WordRAM (`initUEdgesProg`, Lemma 7.14)

Implements and verifies Lemma 7.14 (`build-ufans.tex` lines 316–324; `Vizing/ConstructUFans/MainInit.lean`)
on `(ColoringDS, UCompDS)` under `rdictOracle w dp isPriv`:

* `initUEdgesProg`: scans local edges `e = 0, …, m - 1`; for each uncolored edge `e = (u, v)`,
  queries `α := uMissingColor(uH, u)` (`Missing-Color_U(u)`) and inserts the u-edge `(u, v, e, α)`
  via `uInsertEdge` (`Insert_U`).
* `initUEdgesSpec`, `initUEdgesProg_omeets` (`lemma_7_14_prog`): starting from `U = ∅`, builds a
  separable collection `U'` of `|G.uncolored χ|` u-edges (and `0` u-fans) with all colors in
  `[1, κ]`, preserving `DictPreservesNonPsi`, in `1100 * cCfg.m + 40` (`O(m')`) oracle steps.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Vizing.FanProg

namespace Vizing.Sec7Prog

/-! ### Pure step lemmas for Lemma 7.14 -/

/-- Pure invariant maintained by `initUEdgesProg` after scanning edges `0, …, i - 1`. -/
def InitUEdgesLoopInv (G : EdgeGraph ℕ ℕ) (κ : ℕ) (χ : ℕ → Option ℕ)
    (i : ℕ) (U : Finset (UComponent ℕ ℕ)) : Prop :=
  G.IsSeparable κ χ U ∧
  EdgeGraph.uFans U = ∅ ∧
  (EdgeGraph.uEdges U).image UEdge.edge = (Finset.range i).filter (fun e => χ e = none) ∧
  (EdgeGraph.uEdges U).card = ((Finset.range i).filter (fun e => χ e = none)).card

private theorem initUEdgesLoopInv_zero {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ} :
    InitUEdgesLoopInv G κ χ 0 ∅ :=
  ⟨EdgeGraph.IsSeparable.empty G κ χ, EdgeGraph.uFans_empty, by simp, by simp⟩

private theorem initUEdges_filter_succ_none {χ : ℕ → Option ℕ} {i : ℕ} (hnone : χ i = none) :
    (Finset.range (i + 1)).filter (fun e => χ e = none) =
      insert i ((Finset.range i).filter (fun e => χ e = none)) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨hlt, hχ⟩
    by_cases he : e = i
    · exact Or.inl he
    · exact Or.inr ⟨by omega, hχ⟩
  · rintro (rfl | ⟨hlt, hχ⟩)
    · exact ⟨by omega, hnone⟩
    · exact ⟨by omega, hχ⟩

private theorem initUEdges_filter_succ_some {χ : ℕ → Option ℕ} {i : ℕ} (hne : χ i ≠ none) :
    (Finset.range (i + 1)).filter (fun e => χ e = none) =
      (Finset.range i).filter (fun e => χ e = none) := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hlt, hχ⟩
    refine ⟨?_, hχ⟩
    by_contra hge
    have heq : e = i := by omega
    subst heq; exact hne hχ
  · rintro ⟨hlt, hχ⟩
    exact ⟨by omega, hχ⟩

private theorem initUEdges_insert_sep {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    {i u v α : ℕ} {U : Finset (UComponent ℕ ℕ)}
    (hinv : InitUEdgesLoopInv G κ χ i U)
    (hiG : i ∈ G.edges) (hend : G.ends i = s(u, v)) (hnone : χ i = none)
    (hα : EdgeGraph.IsMissingColorResult G κ χ U u α) :
    let eu : UEdge ℕ ℕ := ⟨u, v, i, α⟩
    G.IsSeparable κ χ (insert (.edge eu) U) ∧
    InitUEdgesLoopInv G κ χ (i + 1) (insert (.edge eu) U) := by
  set eu : UEdge ℕ ℕ := ⟨u, v, i, α⟩
  have hα_sdiff := Finset.mem_sdiff.mp hα
  have heu_valid : G.IsUEdge κ χ eu := ⟨hiG, hend, hnone, hα_sdiff.1⟩
  have hi_unused : ∀ g ∈ U, i ∉ g.edges := by
    intro g hg hmem
    cases g with
    | fan f =>
      have hf : f ∈ EdgeGraph.uFans U := EdgeGraph.mem_uFans.mpr hg
      rw [hinv.2.1] at hf; simp at hf
    | edge e' =>
      simp only [UComponent.edges, UEdge.edges, Finset.mem_singleton] at hmem
      have himg : i ∈ (EdgeGraph.uEdges U).image UEdge.edge :=
        Finset.mem_image.mpr ⟨e', EdgeGraph.mem_uEdges.mpr hg, hmem.symm⟩
      rw [hinv.2.2.1, Finset.mem_filter, Finset.mem_range] at himg
      omega
  have hsep' : G.IsSeparable κ χ (insert (.edge eu) U) := by
    refine ⟨?_, ?_, ?_⟩
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hgU
      · exact heu_valid
      · exact hinv.1.1 g hgU
    · intro g₁ hg₁ g₂ hg₂ hne
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · exact absurd rfl hne
      · rw [Finset.disjoint_left]; intro e' he'
        simp only [eu, UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
        subst he'; exact hi_unused g₂ h2
      · rw [Finset.disjoint_right]; intro e' he'
        simp only [eu, UComponent.edges, UEdge.edges, Finset.mem_singleton] at he'
        subst he'; exact hi_unused g₁ h1
      · exact hinv.1.2.1 g₁ h1 g₂ h2 hne
    · intro x g₁ hg₁ g₂ hg₂ c hc₁ hc₂
      rcases Finset.mem_insert.mp hg₁ with rfl | h1 <;>
      rcases Finset.mem_insert.mp hg₂ with rfl | h2
      · rfl
      · exfalso; simp only [eu, UComponent.colorAt, UEdge.colorAt] at hc₁
        split_ifs at hc₁ with hx; subst hx; rcases Option.some.inj hc₁ with rfl
        exact hα_sdiff.2 (Vizing.mem_assignedColors.mpr ⟨g₂, h2, hc₂⟩)
      · exfalso; simp only [eu, UComponent.colorAt, UEdge.colorAt] at hc₂
        split_ifs at hc₂ with hx; subst hx; rcases Option.some.inj hc₂ with rfl
        exact hα_sdiff.2 (Vizing.mem_assignedColors.mpr ⟨g₁, h1, hc₁⟩)
      · exact hinv.1.2.2 x g₁ h1 g₂ h2 c hc₁ hc₂
  have heu_not : eu ∉ EdgeGraph.uEdges U := fun h =>
    hi_unused (.edge eu) (EdgeGraph.mem_uEdges.mp h) (by simp [eu, UComponent.edges, UEdge.edges])
  have hi_not_filt : i ∉ (Finset.range i).filter (fun e => χ e = none) := by
    simp
  have hfilt := initUEdges_filter_succ_none hnone
  refine ⟨hsep', hsep', by rw [EdgeGraph.uFans_insert_edge, hinv.2.1], ?_, ?_⟩
  · rw [EdgeGraph.uEdges_insert_edge, Finset.image_insert, hinv.2.2.1, hfilt]
  · rw [EdgeGraph.uEdges_insert_edge, Finset.card_insert_of_notMem heu_not,
      hinv.2.2.2, hfilt, Finset.card_insert_of_notMem hi_not_filt]

private theorem mode_cap_le_kappa {mode : PaletteMode} {κ d : ℕ} (hd : d + 1 ≤ κ) :
    mode.cap κ d ≤ κ := by
  cases mode with
  | simple => simpa [PaletteMode.cap] using hd
  | multi => exact min_le_right _ _

/-! ### `initUEdgesProg`: Lemma 7.14 WordRAM procedure -/

/-- **Lemma 7.14 (`initUEdgesProg`, Section 7.3):**
Starting from an empty `UCompDS`, scans `e = 0, …, m - 1`; for each uncolored edge `e = (u, v)`,
queries `α := uMissingColor(uH, u)` and inserts `(u, v, e, α)` into `UCompDS` via `uInsertEdge`. -/
wram_def initUEdgesProg (fColGet fFirstEnd fOtherEnd fUMissing fUInsertEdge : ℕ)
    (cH, uH, m) {
  for e in 0 .. m {
    c := fColGet(cH, e)
    if c == 0 {
      u := fFirstEnd(cH, e)
      v := fOtherEnd(cH, e, u)
      alpha := fUMissing(uH, u)
      dummy := fUInsertEdge(cH, uH, u, v, e, alpha)
    }
  }
  return 0
}

/-- Specification of `initUEdgesProg` (Lemma 7.14): transforms `U = ∅` into a separable collection
`U'` of `|G.uncolored χ|` u-edges (and `0` u-fans) with all colors in `[1, κ]`, preserving
`DictPreservesNonPsi`. -/
def initUEdgesSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m] ∧
        (∀ x ∈ activeVerts G cCfg.n, G.deg x + 1 ≤ cCfg.κ)⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds
  post := fun (cCfg, uCfg, G, χ, _) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, cCfg.m] ∧ r = 0 ∧
        G.IsSeparable cCfg.κ χ U' ∧
        EdgeGraph.uFans U' = ∅ ∧
        (EdgeGraph.uEdges U').image UEdge.edge = G.uncolored χ ∧
        (EdgeGraph.uEdges U').card = (G.uncolored χ).card ∧
        (∀ e ∈ EdgeGraph.uEdges U', e.color ∈ Finset.Icc 1 cCfg.κ) ∧
        DictPreservesNonPsi ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ U' idMap' ds'

/-- **Lemma 7.14 (WordRAM form):** `initUEdgesProg` runs in `1100 * cCfg.m + 40` (`O(m')`) oracle
steps under `rdictOracle w dp isPriv` for every private dictionary region `isPriv`. -/
theorem initUEdgesProg_omeets {w : ℕ} {dp : RDictProcs}
    {p : Program} {f fColGet fFirstEnd fOtherEnd fUMissing fUInsertEdge : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (initUEdgesProg fColGet fFirstEnd fOtherEnd fUMissing fUInsertEdge))
    (isPriv : ℕ → Bool)
    (hColGet : OMeets (rdictOracle w dp isPriv) w p fColGet
      (((colGetSpec w).withCost fun _ _ => 30).toOSpec DictState))
    (hFirstEnd : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hUMiss : OMeets (rdictOracle w dp isPriv) w p fUMissing
      (((uMissingColorSpec w).withCost fun _ _ => 75).toOSpec DictState))
    (hUIns : OMeets (rdictOracle w dp isPriv) w p fUInsertEdge
      ((uInsertEdgeSpec w).withCost fun _ _ => 860)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((initUEdgesSpec w).withCost fun x _ => 1100 * x.1.m + 40) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, idMap⟩ with hdeg
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := by assumption
  have hE : G.edges = Finset.range cCfg.m := by assumption
  have hinit_inv : InitUEdgesLoopInv G cCfg.κ χ 0 ∅ := initUEdgesLoopInv_zero
  have hpres0 : DictPreservesNonPsi ds ds := DictPreservesNonPsi.refl ds
  sep_for (fun i (st : Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) ×
      DictState × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    ⟨[cH, uH, cCfg.m, i, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, st.2.2.2.2.2.2.1,
        st.2.2.2.2.2.2.2],
      st.2.2.1,
      i ≤ cCfg.m ∧ InitUEdgesLoopInv G cCfg.κ χ i st.1 ∧ DictPreservesNonPsi ds st.2.2.1,
      1085 * (cCfg.m - i) + 20,
      [coloringDS w cH cCfg G χ st.2.2.1,
       uCompDS w uH cCfg uCfg G χ st.1 st.2.1 st.2.2.1]⟩)
    with ⟨Ucur, idMapCur, dsCur, cTmp, uTmp, vTmp, αTmp, dTmp⟩
  · -- Loop body: edge `e < cCfg.m`
    have hinv_cur : InitUEdgesLoopInv G cCfg.κ χ e Ucur := by assumption
    have hpres_cur : DictPreservesNonPsi ds dsCur := by assumption
    have he_mem : e ∈ G.edges := by rw [hE]; exact Finset.mem_range.mpr hhi
    sep_step from (cCfg, G, χ, dsCur) with hc0 hc_some
    sep_step
    · -- `c == 0`: edge `e` is uncolored
      have hnone : χ e = none := hc0.mp (by rw [← hc]; exact hcond)
      sep_step from (cCfg, G, χ, dsCur) with hu_mem hu_lt
      sep_step from (cCfg, G, χ, dsCur) with hend hv_lt huv_ne
      have hu_act : u ∈ activeVerts G cCfg.n := mem_activeVerts_of_edge he_mem hu_mem hu_lt
      have hne_cbar : ((cbarVSetState cCfg G χ Ucur).S u).Nonempty :=
        cbarVSetState_nonempty_of_active hproper hinv_cur.1 hu_act (hdeg u hu_act)
      sep_step from (cCfg, uCfg, G, χ, Ucur, idMapCur, dsCur) with hα_cbar hα_mc hα_lo hα_hi
      have hα_le_κ : alpha ≤ cCfg.κ := le_trans hα_hi (mode_cap_le_kappa (hdeg u hu_act))
      have ⟨hsep_ins, hinv_next⟩ := initUEdges_insert_sep hinv_cur he_mem hend hnone hα_mc
      have hsep_cur : G.IsSeparable cCfg.κ χ Ucur := hinv_cur.1
      sep_step from (cCfg, uCfg, G, χ, Ucur, idMapCur)
      · have hins_res : EdgeGraph.IsInsertResult G cCfg.κ χ Ucur (.edge ⟨u, v, e, alpha⟩)
            (if dummy = 0 then none else some U') := by assumption
        have hpos : 0 < dummy → U' = insert (.edge ⟨u, v, e, alpha⟩) Ucur ∧
            idMap' (dummy - 1) = some (.edge ⟨u, v, e, alpha⟩) ∧ dummy - 1 < cCfg.m := by assumption
        have hdummy_pos : 0 < dummy := by
          by_contra hle0
          have hd0 : dummy = 0 := by omega
          simp only [hd0, ↓reduceIte] at hins_res
          have hnone_eq := hins_res.1 hsep_ins
          cases hnone_eq
        have hU'_eq : U' = insert (.edge ⟨u, v, e, alpha⟩) Ucur := (hpos hdummy_pos).1
        rw [hU'_eq]
        exact hinv_next
      · have hpres_step : DictPreservesNonPsi dsCur ds_1 := by assumption
        exact hpres_cur.trans hpres_step
    · -- `c ≠ 0`: edge `e` is already colored
      have hne_none : χ e ≠ none := fun h => hcond (hc.trans (hc0.mpr h))
      have hfilt := initUEdges_filter_succ_some hne_none
      have hinv_next : InitUEdgesLoopInv G cCfg.κ χ (e + 1) Ucur :=
        ⟨hinv_cur.1, hinv_cur.2.1, by rw [hfilt]; exact hinv_cur.2.2.1,
         by rw [hfilt]; exact hinv_cur.2.2.2⟩
      sep_step
  · -- After loop: `i = cCfg.m`
    have hinv_end : InitUEdgesLoopInv G cCfg.κ χ cCfg.m Ucur := by assumption
    have hpres_end : DictPreservesNonPsi ds dsCur := by assumption
    have hsep_end : G.IsSeparable cCfg.κ χ Ucur := hinv_end.1
    have hfans_end : EdgeGraph.uFans Ucur = ∅ := hinv_end.2.1
    have huncol_eq : (Finset.range cCfg.m).filter (fun e => χ e = none) = G.uncolored χ := by
      rw [EdgeGraph.uncolored, hE]
    have himg_eq : (EdgeGraph.uEdges Ucur).image UEdge.edge = G.uncolored χ := by
      rw [← huncol_eq]; exact hinv_end.2.2.1
    have hcard_eq : (EdgeGraph.uEdges Ucur).card = (G.uncolored χ).card := by
      rw [← huncol_eq]; exact hinv_end.2.2.2
    have hcols : ∀ e ∈ EdgeGraph.uEdges Ucur, e.color ∈ Finset.Icc 1 cCfg.κ := fun e he => by
      have hval : G.IsUEdge cCfg.κ χ e := hinv_end.1.1 (.edge e) (EdgeGraph.mem_uEdges.mp he)
      exact Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hval.2.2.2).1
    sep_step

/-- Alias naming `initUEdgesProg_omeets` after Lemma 7.14 (`lem:create u-edges`). -/
abbrev lemma_7_14_prog := @initUEdgesProg_omeets

end Vizing.Sec7Prog
