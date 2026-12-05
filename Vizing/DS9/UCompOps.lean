module

public import Vizing.DS9.UCompDef
public import Vizing.DS9.ColoringOps
public import Vizing.DS9.ColoringSet
public import Vizing.DS.VertexSetsBasic
public import Vizing.DS.IdxSetBasic

/-!
# U-component data structure: synchronized color updates and query operations

Implements and verifies the `O(1)` and `O(|bucket| + 1)` operations on `UCompDS`
(`ds.tex`, Section 9):

* `colFirstEnd (cH, e)`: returns an endpoint `u` of edge `e` (`MeetsPriv`, `O(1)`).
* `uSyncCbarOne (fLookup, fVSetIns) (cbarH, dictH, x, c)`: inserts `c` into `\overline{C}_U(x)`
  when `ψ(x, c)` is absent (`OMeets`, `O(1)`).
* `uSyncCbar (fSyncOne, fVSetDel) (cbarH, dictH, u, v, cOld, cNew)`: synchronizes
  `\overline{C}_U(u), \overline{C}_U(v)` after edge `(u, v)` changes color from `cOld` to `cNew`
  (`OMeets`, `O(1)`).
* `uColSet (fFirstEnd, fOtherEnd, fColSet, fSyncCbar) (cH, uH, e, cNew)`: updates `χ(e) := cNew`
  in `ColoringDS` and synchronizes `\overline{C}_U(u), \overline{C}_U(v)` in `UCompDS`
  (`OMeets`, `O(1)`). Works even in damaged states (no `G.IsSeparable` needed).
* `uFindComponent (fLookup) (uH, x, c)`: `Find-Component_U(x, c)` via `ψ(x, c)` (`OMeets`, `O(1)`),
  proving `EdgeGraph.IsFindComponentResult`.
* `uMissingColor (fVSetAny) (uH, x)`: `Missing-Color_U(x)` from `\overline{C}_U(x)`
  (`MeetsPriv`, `O(1)`), proving `EdgeGraph.IsMissingColorResult`.
* `uReadComp (uH, id, outBuf)`: reads the 8-word component record for `id` (`MeetsPriv`, `O(1)`).
* `uFanCount (fIdxSize) (uH)`: returns the number of live u-fans (`MeetsPriv`, `O(1)`).
* `uEdgesOfColorCopy (fDllCopy) (uH, alpha, dst)`: copies all `alpha`-primed u-edge IDs from
  the `ueHead/Prev/Next` bucket (`MeetsPriv`, `O(|bucket| + 1)`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-- Boolean test for whether a u-component is a u-fan. -/
def isFanComp {V E : Type*} : UComponent V E → Bool
  | .fan _ => true
  | .edge _ => false

/-! ### `colFirstEnd`: read first endpoint of edge `e` -/

/-- Return the first stored endpoint `u` of edge `e` from `ColoringDS`. -/
wram_def colFirstEnd (cH, e) {
  uArr := mem[cH + 5]
  u := mem[uArr + e]
  return u
}

/-- Specification of `colFirstEnd`: returns an endpoint `u ∈ G.ends e` with `u < cfg.n`. -/
def colFirstEndSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cfg, G, χ, ds) args => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ e ∈ G.edges⌝ * coloringDS w cH cfg G χ ds
  post := fun (cfg, G, χ, ds) args r => ⨆ (cH : ℕ) (e : ℕ),
    ⌜args = [cH, e] ∧ r ∈ G.ends e ∧ r < cfg.n⌝ * coloringDS w cH cfg G χ ds

theorem colFirstEnd_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some colFirstEnd) :
    MeetsPriv w p f ((colFirstEndSpec w).withCost fun _ _ => 25) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cfg, G, χ, ds⟩ with he
  sep_words
  sep_apply coloringDS_eq w cH cfg G χ ds
  have hG : ColoringGraphInv cfg G uL vL degL activeL actLen := h
  have hS : ColoringStateInv cfg G χ phiL ds := h_1
  have hW : ColoringWordOk w cfg := h_2
  have huL_len := hG.uL_len
  have he_lt : e < cfg.m := by rw [hG.edges_eq] at he; exact Finset.mem_range.mp he
  sep_step; dsimp [ColoringCfg.header] at huArr; subst huArr
  sep_step
  have hends := hG.ends_eq e he_lt
  rw [List.getD_eq_getElem _ _ (by wr_omega)] at hends
  have hu_mem : uL[e]'(by wr_omega) ∈ G.ends e := by
    rw [hends.2.2]; exact Sym2.mem_mk_left _ _
  have hu_lt : uL[e]'(by wr_omega) < cfg.n := hends.1
  sep_apply coloringDS_intro hG hS hW
  sep_step

/-! ### `uSyncCbarOne`, `uSyncCbar`, and `uColSet`: synchronized color updates -/

/-- Insert `c` into `\overline{C}_U(x)` iff `ψ(x, c)` is absent in dictionary `dictH`. -/
wram_def uSyncCbarOne (fLookup fVSetIns : ℕ) (cbarH, dictH, x, c) {
  r := fLookup(dictH, 4 * x + 1, c)
  if r == 0 {
    dummy := fVSetIns(cbarH, x, c)
  }
  return 0
}

/-- Oracle specification of `uSyncCbarOne` operating on a single `vsets` atom. -/
def uSyncCbarOneOSpec (w : ℕ) : OSpec DictState (VSetCfg × VSetState) where
  pre := fun (cfg, st) args ds => ⨆ (cbarH : ℕ) (dictH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [cbarH, dictH, x, c] ∧ x < cfg.n ∧ 4 * x + 1 < 2 ^ w ∧ c < 2 ^ w ∧
      ds (3, 0) = some dictH ∧
      (∀ v, ds (keyPsi x c) = some v → v + 1 < 2 ^ w)⌝ *
    vsets cbarH cfg st
  post := fun (cfg, st) args ds r ds' => ⨆ (cbarH : ℕ) (dictH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [cbarH, dictH, x, c] ∧ r = 0 ∧ ds' = ds⌝ *
    vsets cbarH cfg (if ds (keyPsi x c) = none then vsetsInsertState st x c else st)

theorem uSyncCbarOne_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fLookup fVSetIns : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uSyncCbarOne fLookup fVSetIns))
    (isPriv : ℕ → Bool)
    (hLookup : OMeets (rdictOracle w dp isPriv) w p fLookup
      ((rdictLookupSpec w).withCost fun _ _ => 10))
    (hVSetIns : OMeets (rdictOracle w dp isPriv) w p fVSetIns
      ((vsetsInsertSpec.withCost fun _ _ => 130).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uSyncCbarOneOSpec w).withCost fun _ _ => 170) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, st⟩ with hx hkey hc hopen hval
  sep_words
  have htag1 : (keyPsi x c).1 % 4 < 3 := by simp [keyPsi]
  sep_step from (dictH, keyPsi x c) with hr_eq
  sep_step
  · have hnone : ds (keyPsi x c) = none := by
      cases hds : ds (keyPsi x c) with
      | none => rfl
      | some id => rw [hds] at hr_eq; simp at hr_eq; wr_omega
    sep_step from (cfg, st)
    sep_step
  · have hne : ds (keyPsi x c) ≠ none := by
      intro hds; rw [hds] at hr_eq; simp at hr_eq; wr_omega
    sep_step
    sep_step

/-- Synchronize `\overline{C}_U(u)` and `\overline{C}_U(v)` after edge `(u, v)` changes color
from `cOld` to `cNew`. -/
wram_def uSyncCbar (fSyncOne fVSetDel : ℕ) (cbarH, dictH, u, v, cOld, cNew) {
  if 0 < cOld {
    dummy := fSyncOne(cbarH, dictH, u, cOld)
    dummy := fSyncOne(cbarH, dictH, v, cOld)
  }
  if 0 < cNew {
    dummy := fVSetDel(cbarH, u, cNew)
    dummy := fVSetDel(cbarH, v, cNew)
  }
  return 0
}

/-- Pure state transformation performed by `uSyncCbar`. -/
def syncCbarState (ds : DictState) (st : VSetState) (u v cOld cNew : ℕ) : VSetState :=
  let st1 := if 0 < cOld then
    let stA := if ds (keyPsi u cOld) = none then vsetsInsertState st u cOld else st
    if ds (keyPsi v cOld) = none then vsetsInsertState stA v cOld else stA
  else st
  if 0 < cNew then vsetsDeleteState (vsetsDeleteState st1 u cNew) v cNew else st1

/-- Oracle specification of `uSyncCbar` operating on a single `vsets` atom. -/
def uSyncCbarOSpec (w : ℕ) : OSpec DictState (VSetCfg × VSetState) where
  pre := fun (cfg, st) args ds => ⨆ (cbarH : ℕ) (dictH : ℕ) (u : ℕ) (v : ℕ) (cOld : ℕ) (cNew : ℕ),
    ⌜args = [cbarH, dictH, u, v, cOld, cNew] ∧
      u < cfg.n ∧ v < cfg.n ∧ 4 * u + 1 < 2 ^ w ∧ 4 * v + 1 < 2 ^ w ∧
      cOld < 2 ^ w ∧ cNew < 2 ^ w ∧ ds (3, 0) = some dictH ∧
      (∀ x val, ds (keyPsi x cOld) = some val → val + 1 < 2 ^ w)⌝ *
    vsets cbarH cfg st
  post := fun (cfg, st) args ds r ds' =>
    ⨆ (cbarH : ℕ) (dictH : ℕ) (u : ℕ) (v : ℕ) (cOld : ℕ) (cNew : ℕ),
    ⌜args = [cbarH, dictH, u, v, cOld, cNew] ∧ r = 0 ∧ ds' = ds⌝ *
    vsets cbarH cfg (syncCbarState ds st u v cOld cNew)

theorem uSyncCbar_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fSyncOne fVSetDel : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uSyncCbar fSyncOne fVSetDel))
    (isPriv : ℕ → Bool)
    (hSyncOne : OMeets (rdictOracle w dp isPriv) w p fSyncOne
      ((uSyncCbarOneOSpec w).withCost fun _ _ => 170))
    (hVSetDel : OMeets (rdictOracle w dp isPriv) w p fVSetDel
      ((vsetsDeleteSpec.withCost fun _ _ => 160).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uSyncCbarOSpec w).withCost fun _ _ => 700) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cfg, st⟩ with hu hv hku hkv hcOld hcNew hopen hval
  sep_words
  have hval_u := hval u
  have hval_v := hval v
  sep_step
  · -- 0 < cOld
    have hcOld_pos : 0 < cOld := by wr_omega
    sep_step
    sep_step from (cfg, st)
    sep_step from (cfg, if ds (keyPsi u cOld) = none then vsetsInsertState st u cOld else st)
    sep_step
    · have hcNew_pos : 0 < cNew := by wr_omega
      sep_step
      sep_step from (cfg, _)
      sep_step from (cfg, _)
      simp only [syncCbarState]
      sep_step
    · have hcNew_zero : ¬ 0 < cNew := by wr_omega
      sep_step
      simp only [syncCbarState]
      sep_step
  · -- cOld = 0
    have hcOld_zero : ¬ 0 < cOld := by wr_omega
    sep_step
    sep_step
    · have hcNew_pos : 0 < cNew := by wr_omega
      sep_step
      sep_step from (cfg, st)
      sep_step from (cfg, vsetsDeleteState st u cNew)
      simp only [syncCbarState]
      sep_step
    · have hcNew_zero : ¬ 0 < cNew := by wr_omega
      sep_step
      simp only [syncCbarState]
      sep_step

private theorem isPartialColoring_update_none {G : EdgeGraph ℕ ℕ} {κ : ℕ} {χ : ℕ → Option ℕ}
    (hproper : G.IsPartialColoring κ χ) (e : ℕ) :
    G.IsPartialColoring κ (Function.update χ e none) := by
  refine ⟨?_, ?_⟩
  · intro e' he' c' hc'
    by_cases h : e' = e
    · subst h; simp at hc'
    · rw [Function.update_of_ne h] at hc'; exact hproper.1 e' he' c' hc'
  · intro e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂
    by_cases h1 : e₁ = e
    · subst h1; simp at hc₁
    · by_cases h2 : e₂ = e
      · subst h2; simp at hc₂
      · rw [Function.update_of_ne h1] at hc₁
        rw [Function.update_of_ne h2] at hc₂
        exact hproper.2 e₁ he₁ e₂ he₂ hne hsh c hc₁ hc₂

private theorem syncCbarState_eq_cbarVSetState {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds' : DictState}
    {freshId freeTop e u v cOld cNew : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI' : UCompInv cCfg uCfg G U idMap ds' freshId freeTop compRecL freeL ownerL)
    (hproper : G.IsPartialColoring cCfg.κ χ) (he : e ∈ G.edges) (hend : G.ends e = s(u, v))
    (hcOld_eq : cOld = (χ e).getD 0) (hu : u < cCfg.n) (hv : v < cCfg.n) :
    syncCbarState ds' (cbarVSetState cCfg G χ U) u v cOld cNew =
      cbarVSetState cCfg G (Function.update χ e (if cNew = 0 then none else some cNew)) U := by
  have hstep1 :
      (if 0 < cOld then
        let stA := if ds' (keyPsi u cOld) = none
          then vsetsInsertState (cbarVSetState cCfg G χ U) u cOld
          else cbarVSetState cCfg G χ U
        if ds' (keyPsi v cOld) = none then vsetsInsertState stA v cOld else stA
      else cbarVSetState cCfg G χ U) =
      cbarVSetState cCfg G (Function.update χ e none) U := by
    by_cases hcOld : 0 < cOld
    · have hce : χ e = some cOld := by
        cases hχe : χ e with
        | none => rw [hχe] at hcOld_eq; simp at hcOld_eq; omega
        | some c => rw [hχe] at hcOld_eq; simp at hcOld_eq; rw [hcOld_eq]
      have hu_iff := hI'.psi_none_iff_not_assigned u cOld
      have hv_iff := hI'.psi_none_iff_not_assigned v cOld
      have hupd := cbarVSetState_update_none (cCfg := cCfg) (U := U) hproper he hend hce hu hv
      simp only [hcOld, ↓reduceIte, hu_iff, hv_iff]
      exact hupd
    · have hce_none : χ e = none := by
        cases hχe : χ e with
        | none => rfl
        | some c =>
          rw [hχe] at hcOld_eq; simp at hcOld_eq
          have := (hproper.1 e he c hχe).1; omega
      simp only [hcOld, ↓reduceIte]
      rw [← hce_none, Function.update_eq_self]
  dsimp only [syncCbarState]
  rw [hstep1]
  by_cases hcNew : 0 < cNew
  · have hne0 : cNew ≠ 0 := by omega
    simp only [hcNew, hne0, ↓reduceIte]
    have hproper₁ := isPartialColoring_update_none hproper e
    have hupd2 := cbarVSetState_update_some (cCfg := cCfg) (U := U) (cNew := cNew)
      hproper₁ he hend (by simp) hu hv
    rw [Function.update_idem] at hupd2
    exact hupd2
  · have hc0 : cNew = 0 := by omega
    simp only [hc0, ↓reduceIte]
    rfl

/-- Update edge `e` to color `cNew` (or uncolor if `cNew = 0`), updating both `ColoringDS` and
`UCompDS`'s `\overline{C}_U` sets in `O(1)` time. Returns `cOld = (χ e).getD 0`. -/
wram_def uColSet (fFirstEnd fOtherEnd fColSet fSyncCbar : ℕ) (cH, uH, e, cNew) {
  u := fFirstEnd(cH, e)
  v := fOtherEnd(cH, e, u)
  cOld := fColSet(cH, e, cNew)
  if cOld == cNew {
    return cOld
  }
  cbarH := mem[uH + 9]
  dictH := mem[uH + 12]
  dummy := fSyncCbar(cbarH, dictH, u, v, cOld, cNew)
  return cOld
}

/-- Specification of `uColSet`: updates `χ` to `Function.update χ e (if cNew = 0 then none else
some cNew)` in both `ColoringDS` and `UCompDS`, preserving all non-`φ'` dictionary entries and
returning `(χ e).getD 0`. Does not require `G.IsSeparable`, so it works in damaged states. -/
def uColSetSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (cH : ℕ) (uH : ℕ) (e : ℕ) (cNew : ℕ),
    ⌜args = [cH, uH, e, cNew] ∧ e ∈ G.edges ∧ cNew ≤ cCfg.κ ∧
      (1 ≤ cNew → χ e ≠ some cNew → ∀ y ∈ G.ends e, cNew ∈ G.miss cCfg.κ χ y)⌝ *
    coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (e : ℕ) (cNew : ℕ),
    let χ' := Function.update χ e (if cNew = 0 then none else some cNew)
    ⌜args = [cH, uH, e, cNew] ∧ r = (χ e).getD 0 ∧ DictPreservesNonPhi ds ds'⌝ *
    coloringDS w cH cCfg G χ' ds' * uCompDS w uH cCfg uCfg G χ' U idMap ds'

theorem uColSet_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fFirstEnd fOtherEnd fColSet fSyncCbar : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uColSet fFirstEnd fOtherEnd fColSet fSyncCbar))
    (isPriv : ℕ → Bool)
    (hFirstEnd : OMeets (rdictOracle w dp isPriv) w p fFirstEnd
      (((colFirstEndSpec w).withCost fun _ _ => 25).toOSpec DictState))
    (hOtherEnd : OMeets (rdictOracle w dp isPriv) w p fOtherEnd
      (((colOtherEndSpec w).withCost fun _ _ => 55).toOSpec DictState))
    (hColSet : OMeets (rdictOracle w dp isPriv) w p fColSet
      ((colSetSpec w).withCost fun _ _ => 1650))
    (hSyncCbar : OMeets (rdictOracle w dp isPriv) w p fSyncCbar
      ((uSyncCbarOSpec w).withCost fun _ _ => 700)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uColSetSpec w).withCost fun _ _ => 2500) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with he hcNew_le hmiss
  sep_words
  have hproper : G.IsPartialColoring cCfg.κ χ := hwords
  have hE : G.edges = Finset.range cCfg.m := hwords_3
  have he_lt : e < cCfg.m := Finset.mem_range.mp (hE ▸ he)
  sep_step from (cCfg, G, χ, ds) with hu_mem hu_lt
  sep_step from (cCfg, G, χ, ds) with hend hv_lt hv_ne
  sep_step from (cCfg, G, χ)
  have hcOld_eq : cOld = (χ e).getD 0 := by assumption
  have hpres : DictPreservesNonPhi ds ds_1 := by assumption
  sep_step
  · -- cOld = cNew: χ' = χ
    have heq : cOld = cNew := by wr_omega
    have hχ'_eq : Function.update χ e (if cNew = 0 then none else some cNew) = χ := by
      have hupd : (if cNew = 0 then none else some cNew) = χ e := by
        cases hχe : χ e with
        | none =>
          rw [hχe] at hcOld_eq; simp at hcOld_eq
          split_ifs with h0
          · rfl
          · omega
        | some c =>
          rw [hχe] at hcOld_eq; simp at hcOld_eq
          have hpos : 1 ≤ c := (hproper.1 e he c hχe).1
          split_ifs <;> [omega; exact congrArg some (by omega)]
      rw [hupd, Function.update_eq_self]
    sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
    have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
    have hW : UCompWordOk w cCfg uCfg := by assumption
    have hI' : UCompInv cCfg uCfg G U idMap ds_1 freshId freeTop compRecL freeL ownerL :=
      { hI with
        psiDict := hpres.preserves_psiDict hI.psiDict
        dictOpen := hpres.eq_dictHandle.trans hI.dictOpen
        dictCap := hpres.eq_dictCap.trans hI.dictCap
        tag2_empty := hpres.preserves_tag2_empty hI.tag2_empty
        dictColorsFit := hpres.preserves_dictColorsFit hI.dictColorsFit
        dictKeysFit := hpres.preserves_dictKeysFit hI.dictKeysFit }
    rw [hχ'_eq]
    sep_apply uCompDS_intro hI' hW
    sep_step
  · -- cOld ≠ cNew
    sep_step
    sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
    have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := by assumption
    have hW : UCompWordOk w cCfg uCfg := by assumption
    have hI' : UCompInv cCfg uCfg G U idMap ds_1 freshId freeTop compRecL freeL ownerL :=
      { hI with
        psiDict := hpres.preserves_psiDict hI.psiDict
        dictOpen := hpres.eq_dictHandle.trans hI.dictOpen
        dictCap := hpres.eq_dictCap.trans hI.dictCap
        tag2_empty := hpres.preserves_tag2_empty hI.tag2_empty
        dictColorsFit := hpres.preserves_dictColorsFit hI.dictColorsFit
        dictKeysFit := hpres.preserves_dictKeysFit hI.dictKeysFit }
    have hopen' : ds_1 (3, 0) = some uCfg.dictH := hI'.dictOpen
    have hu' : u < (uCfg.cbarVSetCfg cCfg.n).n := hu_lt
    have hv' : v < (uCfg.cbarVSetCfg cCfg.n).n := hv_lt
    have hku : 4 * u + 1 < 2 ^ w := by have := hW.key_lt; omega
    have hkv : 4 * v + 1 < 2 ^ w := by have := hW.key_lt; omega
    have hcNew_lt : cNew < 2 ^ w := by have := hW.κ_lt; have := hI.κ_eq; omega
    have hcOld_lt : cOld < 2 ^ w := by
      cases hχe : χ e with
      | none => rw [hχe] at hcOld_eq; simp at hcOld_eq; rw [hcOld_eq]; exact Nat.two_pow_pos w
      | some c =>
        rw [hχe] at hcOld_eq; simp at hcOld_eq
        have := (hproper.1 e he c hχe).2; have := hW.κ_lt; have := hI.κ_eq; omega
    have hval : ∀ x val, ds_1 (keyPsi x cOld) = some val → val + 1 < 2 ^ w := fun x val hv => by
      have := hI'.psi_val_lt hv; have := hW.rec_lt; have := hI'.m_eq; omega
    sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
    sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
    sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U)
    rw [syncCbarState_eq_cbarVSetState hI' hproper he hend hcOld_eq hu_lt hv_lt]
    sep_apply uCompDS_intro hI' hW
    sep_step

/-! ### `uFindComponent`: `Find-Component_U(x, c)` (Section 5.2, Section 9) -/

/-- `Find-Component_U(x, c)`: returns `id + 1` for the unique live component `g ∈ U` with
`g.colorAt x = some c`, or `0` if none exists (`ds.tex`, Section 9). -/
wram_def uFindComponent (fLookup : ℕ) (uH, x, c) {
  dictH := mem[uH + 12]
  r := fLookup(dictH, 4 * x + 1, c)
  return r
}

/-- Specification of `uFindComponent`: returns `r = (ds (keyPsi x c)).elim 0 (· + 1)`,
satisfying Section 5.2's `EdgeGraph.IsFindComponentResult U x c (if r = 0 then none else
idMap (r - 1))`. -/
def uFindComponentSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds => ⨆ (uH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [uH, x, c] ∧ x < cCfg.n ∧ c < 2 ^ w⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap) args ds r ds' => ⨆ (uH : ℕ) (x : ℕ) (c : ℕ),
    ⌜args = [uH, x, c] ∧ ds' = ds ∧
      r = (ds (keyPsi x c)).elim 0 (· + 1) ∧
      EdgeGraph.IsFindComponentResult U x c (if r = 0 then none else idMap (r - 1)) ∧
      (0 < r → ∃ g, idMap (r - 1) = some g ∧ g ∈ U ∧ g.colorAt x = some c ∧ r - 1 < cCfg.m) ∧
      (r = 0 → ∀ g ∈ U, g.colorAt x ≠ some c)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds'

theorem uFindComponent_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fLookup : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uFindComponent fLookup))
    (isPriv : ℕ → Bool)
    (hLookup : OMeets (rdictOracle w dp isPriv) w p fLookup
      ((rdictLookupSpec w).withCost fun _ _ => 10)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uFindComponentSpec w).withCost fun _ _ => 55) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩ with hx hc
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hkey : 4 * x + 1 < 2 ^ w := by have := hW.key_lt; omega
  have hopen : ds (3, 0) = some uCfg.dictH := hI.dictOpen
  have htag1 : (keyPsi x c).1 % 4 < 3 := by simp [keyPsi]
  have hval : ∀ v, ds (keyPsi x c) = some v → v + 1 < 2 ^ w := fun v hv => by
    have := hI.psi_val_lt hv; have := hW.rec_lt; have := hI.m_eq; omega
  sep_step; dsimp [UCompCfg.header] at hdictH; subst hdictH
  sep_step from (uCfg.dictH, keyPsi x c) with hr0 hr1
  have hr_eq : r = (ds (keyPsi x c)).elim 0 (· + 1) := by
    cases hds : ds (keyPsi x c) with
    | none => exact hr0.mpr hds
    | some v => exact (hr1 v).mpr hds
  subst hr_eq
  sep_apply uCompDS_intro hI hW
  have hres : EdgeGraph.IsFindComponentResult U x c
      (if (ds (keyPsi x c)).elim 0 (· + 1) = 0 then none
       else idMap ((ds (keyPsi x c)).elim 0 (· + 1) - 1)) ∧
      (0 < (ds (keyPsi x c)).elim 0 (· + 1) →
        ∃ g, idMap ((ds (keyPsi x c)).elim 0 (· + 1) - 1) = some g ∧
          g ∈ U ∧ g.colorAt x = some c ∧ (ds (keyPsi x c)).elim 0 (· + 1) - 1 < cCfg.m) ∧
      ((ds (keyPsi x c)).elim 0 (· + 1) = 0 → ∀ g ∈ U, g.colorAt x ≠ some c) := by
    cases hds : ds (keyPsi x c) with
    | none =>
      have hno : ∀ g ∈ U, g.colorAt x ≠ some c := by
        intro g hgU
        obtain ⟨id, _, hid⟩ := hI.U_mem_id g hgU
        exact (hI.psiDict x c).2 hds id g hid
      refine ⟨⟨fun _ h => by simp at h, fun _ => hno⟩, fun h => by simp at h, fun _ => hno⟩
    | some id =>
      obtain ⟨g, hid, hgc⟩ := (hI.psiDict x c).1 id hds
      have hgU : g ∈ U := hI.id_mem_U id g hid
      have hid_lt : id < cCfg.m := hI.psi_val_lt hds
      simp only [Option.elim_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      refine ⟨⟨fun g' hg' => ?_, fun h => by rw [hid] at h; cases h⟩,
        fun _ => ⟨g, hid, hgU, hgc, hid_lt⟩, fun h => by simp at h⟩
      rw [hid] at hg'; rcases Option.some.inj hg' with rfl; exact ⟨hgU, hgc⟩
  have hres1 := hres.1
  have hres2 := hres.2.1
  have hres3 := hres.2.2
  sep_step

/-! ### `uMissingColor`: `Missing-Color_U(x)` (Section 5.2, Section 9) -/

/-- Any element of `\overline{C}_U(x)` satisfies Section 5.2's `EdgeGraph.IsMissingColorResult`
and lies in `[1, cap(deg x)]`. -/
theorem mem_cbarVSetState_isMissingColor {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {x c : ℕ}
    (hc : c ∈ (cbarVSetState cCfg G χ U).S x) :
    EdgeGraph.IsMissingColorResult G cCfg.κ χ U x c ∧
      1 ≤ c ∧ c ≤ cCfg.mode.cap cCfg.κ (G.deg x) := by
  by_cases hxA : x ∈ activeVerts G cCfg.n
  · simp only [cbarVSetState, hxA, ↓reduceIte, Finset.mem_sdiff, Finset.mem_inter,
      Finset.mem_Icc] at hc
    exact ⟨Finset.mem_sdiff.mpr ⟨hc.1.1, hc.2⟩, hc.1.2⟩
  · simp only [cbarVSetState, hxA, ↓reduceIte, Finset.notMem_empty] at hc

/-- Under `PaletteMode.simple`, `\overline{C}_U(x)` is nonempty for every active vertex `x` with
`deg(x) + 1 ≤ κ` whenever `U` is separable (`EdgeGraph.claim_5_5_inter_deg_succ`, Section 9). -/
theorem cbarVSetState_nonempty_simple {cCfg : ColoringCfg} {G : EdgeGraph ℕ ℕ}
    {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)} {x : ℕ}
    (hmode : cCfg.mode = .simple) (hχ : G.IsPartialColoring cCfg.κ χ)
    (hU : G.IsSeparable cCfg.κ χ U) (hxA : x ∈ activeVerts G cCfg.n)
    (hdeg : G.deg x + 1 ≤ cCfg.κ) :
    ((cbarVSetState cCfg G χ U).S x).Nonempty := by
  simp only [cbarVSetState, hxA, ↓reduceIte, hmode, PaletteMode.cap]
  exact EdgeGraph.claim_5_5_inter_deg_succ hχ hU hdeg

/-- `Missing-Color_U(x)`: returns an arbitrary color from `\overline{C}_U(x)` in `O(1)` time
(`ds.tex`, Section 9). -/
wram_def uMissingColor (fVSetAny : ℕ) (uH, x) {
  cbarH := mem[uH + 9]
  c := fVSetAny(cbarH, x)
  return c
}

/-- Specification of `uMissingColor`: returns a color `c ∈ \overline{C}_U(x)`, which satisfies
Section 5.2's `EdgeGraph.IsMissingColorResult G cCfg.κ χ U x c` and
`1 ≤ c ≤ cCfg.mode.cap cCfg.κ (G.deg x)`. -/
def uMissingColorSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args => ⨆ (uH : ℕ) (x : ℕ),
    ⌜args = [uH, x] ∧ x < cCfg.n ∧ ((cbarVSetState cCfg G χ U).S x).Nonempty⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r => ⨆ (uH : ℕ) (x : ℕ),
    ⌜args = [uH, x] ∧ r ∈ (cbarVSetState cCfg G χ U).S x ∧
      EdgeGraph.IsMissingColorResult G cCfg.κ χ U x r ∧
      1 ≤ r ∧ r ≤ cCfg.mode.cap cCfg.κ (G.deg x)⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uMissingColor_meetsPriv {w : ℕ} {p : Program} {f fVSetAny : ℕ}
    (hp : p.procs[f]? = some (uMissingColor fVSetAny))
    (hVSetAny : MeetsPriv w p fVSetAny (vsetsAnySpec.withCost fun _ _ => 55)) :
    MeetsPriv w p f ((uMissingColorSpec w).withCost fun _ _ => 75) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hVSetAny' := hVSetAny isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩ with hx hne
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hx' : x < (uCfg.cbarVSetCfg cCfg.n).n := hx
  sep_step; dsimp [UCompCfg.header] at hcbarH; subst hcbarH
  sep_step from (uCfg.cbarVSetCfg cCfg.n, cbarVSetState cCfg G χ U)
  have hr : c ∈ (cbarVSetState cCfg G χ U).S x := by assumption
  have hmc := mem_cbarVSetState_isMissingColor hr
  have hmc1 := hmc.1
  have hmc2 := hmc.2.1
  have hmc3 := hmc.2.2
  sep_apply uCompDS_intro hI hW
  sep_step

/-! ### `uReadComp`: read 8-word component record -/

/-- Copy the 8-word `compRecord` of component slot `id` into `outBuf[0..7]` and return `kind`. -/
wram_def uReadComp (uH, id, outBuf) {
  compRec := mem[uH + 2]
  base := compRec + 8 * id
  k := mem[base]
  mem[outBuf] := k
  mem[outBuf + 1] := mem[base + 1]
  mem[outBuf + 2] := mem[base + 2]
  mem[outBuf + 3] := mem[base + 3]
  mem[outBuf + 4] := mem[base + 4]
  mem[outBuf + 5] := mem[base + 5]
  mem[outBuf + 6] := mem[base + 6]
  mem[outBuf + 7] := mem[base + 7]
  return k
}

/-- Specification of `uReadComp`: copies `compRecord (idMap id)` into `outBuf[0..7]` and returns
its `kind` word (`0` free, `1` u-edge, `2` u-fan). -/
def uReadCompSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds, bufL) args => ⨆ (uH : ℕ) (id : ℕ) (outBuf : ℕ),
    ⌜args = [uH, id, outBuf] ∧ id < uCfg.m ∧ bufL.length = 8⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list outBuf bufL
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds, _) args r => ⨆ (uH : ℕ) (id : ℕ) (outBuf : ℕ),
    ⌜args = [uH, id, outBuf] ∧ r = (compRecord (idMap id)).getD 0 0⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list outBuf (compRecord (idMap id))

theorem uReadComp_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some uReadComp) :
    MeetsPriv w p f ((uReadCompSpec w).withCost fun _ _ => 95) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds, bufL⟩ with hid hbuf
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hcomp_len := hI.compRecL_len
  have hid_c : id < cCfg.m := by have := hI.m_eq; omega
  have hrec := fun j (hj : j < 8) => hI.compRecL_eq id hid_c j hj
  have hrec_len : (compRecord (idMap id)).length = 8 := compRecord_length (idMap id)
  sep_step; dsimp [UCompCfg.header] at hcompRec; subst hcompRec
  sep_step; subst hbase
  sep_step; subst hk
  sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step; sep_step
  have hlist_eq :
      (((((((bufL.set 0 (compRecL[8 * id]'(by omega))).set 1
        (compRecL[8 * id + 1]'(by omega))).set 2
        (compRecL[8 * id + 2]'(by omega))).set 3
        (compRecL[8 * id + 3]'(by omega))).set 4
        (compRecL[8 * id + 4]'(by omega))).set 5
        (compRecL[8 * id + 5]'(by omega))).set 6
        (compRecL[8 * id + 6]'(by omega))).set 7
        (compRecL[8 * id + 7]'(by omega)) = compRecord (idMap id) := by
    refine List.ext_getElem (by simp [hbuf, hrec_len]) fun i hi _ => ?_
    have hi8 : i < 8 := by simp [hbuf] at hi; exact hi
    have hget := hrec i hi8
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at hget
    interval_cases i <;> simp [← hget]
  have hr_eq : compRecL[8 * id]'(by omega) = (compRecord (idMap id)).getD 0 0 := by
    have h0 := hrec 0 (by omega)
    rw [List.getD_eq_getElem _ _ (by omega)] at h0
    simpa using h0
  rw [hlist_eq]
  sep_apply uCompDS_intro hI hW
  sep_step

/-! ### `uFanCount`: number of live u-fans -/

/-- Number of live u-fan IDs equals the number of u-fans in `U`. -/
theorem card_fanIdSet_eq {cCfg : ColoringCfg} {uCfg : UCompCfg} {G : EdgeGraph ℕ ℕ}
    {U : Finset (UComponent ℕ ℕ)} {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState}
    {freshId freeTop : ℕ} {compRecL freeL ownerL : List ℕ}
    (hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL) :
    (fanIdSet uCfg.m idMap).card = (U.filter fun g => isFanComp g = true).card := by
  refine Finset.card_bij (fun id _ => (idMap id).getD (.edge ⟨0, 0, 0, 0⟩)) ?_ ?_ ?_
  · intro id hid
    simp only [fanIdSet, Finset.mem_filter, Finset.mem_range] at hid
    cases hm : idMap id with
    | none => simp [hm] at hid
    | some g =>
      cases g with
      | edge _ => simp [hm] at hid
      | fan f =>
        simp only [Option.getD_some]
        exact Finset.mem_filter.mpr ⟨hI.id_mem_U id (.fan f) hm, rfl⟩
  · intro id₁ hid₁ id₂ hid₂ heq
    simp only [fanIdSet, Finset.mem_filter, Finset.mem_range] at hid₁ hid₂
    cases hm₁ : idMap id₁ with
    | none => simp [hm₁] at hid₁
    | some g₁ =>
      cases hm₂ : idMap id₂ with
      | none => simp [hm₂] at hid₂
      | some g₂ =>
        simp only [hm₁, hm₂, Option.getD_some] at heq
        subst heq; exact hI.id_inj id₁ id₂ g₁ hm₁ hm₂
  · intro g hg
    simp only [Finset.mem_filter] at hg
    cases g with
    | edge _ => simp [isFanComp] at hg
    | fan f =>
      obtain ⟨id, hid, hm⟩ := hI.U_mem_id (.fan f) hg.1
      have hid_m : id < uCfg.m := by have := hI.fresh_le; have := hI.m_eq; omega
      refine ⟨id, ?_, by simp [hm]⟩
      simp [fanIdSet, Finset.mem_filter, Finset.mem_range, hid_m, hm]

/-- Return the number of live u-fans in `U` (`O(1)`). -/
wram_def uFanCount (fIdxSize : ℕ) (uH) {
  af := mem[uH + 5]
  sz := fIdxSize(af)
  return sz
}

/-- Specification of `uFanCount`: returns `(fanIdSet uCfg.m idMap).card`, which equals the number
of u-fans in `U`. -/
def uFanCountSpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds) args => ⨆ (uH : ℕ),
    ⌜args = [uH]⌝ * uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds) args r => ⨆ (uH : ℕ),
    ⌜args = [uH] ∧ r = (fanIdSet uCfg.m idMap).card ∧
      r = (U.filter fun g => isFanComp g = true).card⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds

theorem uFanCount_meetsPriv {w : ℕ} {p : Program} {f fIdxSize : ℕ}
    (hp : p.procs[f]? = some (uFanCount fIdxSize))
    (hIdxSize : MeetsPriv w p fIdxSize (idxSetSizeSpec.withCost fun _ _ => 10)) :
    MeetsPriv w p f ((uFanCountSpec w).withCost fun _ _ => 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hIdxSize' := hIdxSize isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds⟩
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hcard := card_fanIdSet_eq hI
  sep_step; dsimp [UCompCfg.header] at haf; subst haf
  sep_step from (uCfg.m, fanIdSet uCfg.m idMap)
  sep_apply uCompDS_intro hI hW
  sep_step

/-! ### `uEdgesOfColorCopy`: copy all `alpha`-primed u-edge IDs -/

/-- Copy all IDs of `alpha`-primed u-edges in `U` into `dst[0 .. k-1]` and return `k`. -/
wram_def uEdgesOfColorCopy (fDllCopy : ℕ) (uH, alpha, dst) {
  ueHead := mem[uH + 6]
  ueNext := mem[uH + 8]
  cnt := fDllCopy(ueHead, ueNext, alpha, dst)
  return cnt
}

/-- Specification of `uEdgesOfColorCopy`: copies the exact set of IDs of `alpha`-primed u-edges
into `dst`, returning the count `k`. -/
def uEdgesOfColorCopySpec (w : ℕ) :
    Spec (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState × ℕ × List ℕ) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap, ds, alpha, ys) args => ⨆ (uH : ℕ) (dst : ℕ),
    ⌜args = [uH, alpha, dst] ∧ alpha ≤ uCfg.κ ∧
      (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card ≤ ys.length⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst ys
  post := fun (cCfg, uCfg, G, χ, U, idMap, ds, alpha, ys) args r =>
    ⨆ (uH : ℕ) (dst : ℕ) (ls : List ℕ),
    ⌜args = [uH, alpha, dst] ∧ r = ls.length ∧
      ls.length = (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card ∧
      ls.Nodup ∧ ls.toFinset = bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha⌝ *
    uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.list dst (ls ++ ys.drop ls.length)

theorem uEdgesOfColorCopy_meetsPriv {w : ℕ} {p : Program} {f fDllCopy : ℕ}
    (hp : p.procs[f]? = some (uEdgesOfColorCopy fDllCopy))
    (hDllCopy : MeetsPriv w p fDllCopy
      ((dllCopySpec w).withCost fun (_, _, N, bucket, b, _) _ =>
        30 * (bucketSet N bucket b).card + 30)) :
    MeetsPriv w p f ((uEdgesOfColorCopySpec w).withCost
      fun (_, uCfg, _, _, _, idMap, _, alpha, _) _ =>
        30 * (bucketSet uCfg.m (ueBucket uCfg.m idMap) alpha).card + 55) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hDllCopy' := hDllCopy isPriv
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap, ds, alpha, ys⟩ with hα hys
  sep_words
  sep_apply uCompDS_eq w uH cCfg uCfg G χ U idMap ds
  have hI : UCompInv cCfg uCfg G U idMap ds freshId freeTop compRecL freeL ownerL := h
  have hW : UCompWordOk w cCfg uCfg := h_1
  have hm_lt : uCfg.m < 2 ^ w := by have := hW.rec_lt; omega
  sep_step; dsimp [UCompCfg.header] at hueHead; subst hueHead
  sep_step; dsimp [UCompCfg.header] at hueNext; subst hueNext
  sep_step from (uCfg.uePrev, uCfg.κ + 1, uCfg.m, ueBucket uCfg.m idMap, alpha, ys)
  sep_apply uCompDS_intro hI hW
  sep_step

end Vizing.DS9
