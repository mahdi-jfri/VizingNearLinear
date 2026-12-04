module

public import Vizing.DS9.UCompDelete
public import Vizing.ExtendProg.CalleeSpecs
public import WordRAM.Syntax

/-!
# Loop helper procedures for `Extend-To` (`extendCountUncol` and `uClearAll`)

Implements and verifies the two `O(m')` deterministic helpers called inside each iteration of
`extendToLoopProg`:

* `extendCountUncol (fColGet) (cH, m')`: counts the number of uncolored edges `(G.uncolored χ).card`
  in `ColoringDS` by scanning `e = 0 .. m' - 1` via `colGet` (`MeetsPriv`, cost `≤ 60 * m' + 30`).
* `uClearAll (fUDeleteById) (cH, uH, m')`: empties `UCompDS` by invoking `uDeleteById(cH, uH, id)`
  for `id = 0 .. m' - 1`, leaving `U = ∅` and `idMap = fun _ => none` (`OMeets` under
  `rdictOracle w dp isPriv`, cost `≤ 1380 * m' + 30`).
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9

namespace Vizing.ExtendProg

/-! ### 1. `extendCountUncol`: count uncolored edges in `ColoringDS` -/

/-- Count the number of uncolored edges in `ColoringDS` (`G.edges = Finset.range m'`) in `O(m')`. -/
wram_def extendCountUncol (fColGet : ℕ) (cH, m') {
  cnt := 0
  for e in 0 .. m' {
    c := fColGet(cH, e)
    if c == 0 {
      cnt := cnt + 1
    }
  }
  return cnt
}

/-- Specification of `extendCountUncol`: returns `(G.uncolored χ).card` without modifying memory. -/
def extendCountUncolSpec (w : ℕ) :
    Spec (ColoringCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) × DictState) where
  pre := fun (cCfg, G, χ, ds) args =>
    ⨆ (cH : ℕ),
      ⌜args = [cH, cCfg.m]⌝ * coloringDS w cH cCfg G χ ds
  post := fun (cCfg, G, χ, ds) args v =>
    ⨆ (cH : ℕ),
      ⌜args = [cH, cCfg.m] ∧ v = (G.uncolored χ).card⌝ * coloringDS w cH cCfg G χ ds

private lemma card_filter_range_succ_none (χ : ℕ → Option ℕ) (i : ℕ) :
    ((Finset.range (i + 1)).filter fun e => χ e = none).card =
      ((Finset.range i).filter fun e => χ e = none).card + (if χ i = none then 1 else 0) := by
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

theorem extendCountUncol_meetsPriv {w : ℕ} {p : Program} {f fColGet : ℕ}
    (hp : p.procs[f]? = some (extendCountUncol fColGet))
    (hColGet : MeetsPriv w p fColGet ((colGetSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((extendCountUncolSpec w).withCost fun x _ => 60 * x.1.m + 30) := by
  intro isPriv
  have hO : (Oracle.priv isPriv).call f = none := rfl
  have hColGet' := hColGet isPriv
  sep_enter ⟨cCfg, G, χ, ds⟩
  sep_words
  have hE : G.edges = Finset.range cCfg.m := by
    assumption
  have hm_lt : cCfg.m < 2 ^ w := by assumption
  sep_step
  sep_for (fun i (s : ℕ) =>
    (⟨[cH, cCfg.m, ((Finset.range i).filter fun e => χ e = none).card, i, s], (),
     i ≤ cCfg.m, 51 * (cCfg.m - i) + 5,
     [coloringDS w cH cCfg G χ ds]⟩ : OSInv Unit)) with c0
  · sep_step from (cCfg, G, χ, ds) with hval h0 _
    have hcnt_le : ((Finset.range e).filter fun k => χ k = none).card ≤ e :=
      (Finset.card_filter_le _ _).trans (by simp)
    sep_step
    · -- `c == 0`
      have hnone : χ e = none := hval.mp (by wr_omega)
      sep_run
      rw [card_filter_range_succ_none]
      simp only [hnone, ↓reduceIte]
    · -- `c ≠ 0`
      have hne : χ e ≠ none := fun h => by have := hval.mpr h; wr_omega
      sep_run
      rw [card_filter_range_succ_none]
      simp only [hne, ↓reduceIte, add_zero]
  · sep_run
    unfold EdgeGraph.uncolored
    rw [hE]

/-! ### 2. `uClearAll`: empty `UCompDS` in `O(m')` oracle steps -/

/-- Empty `UCompDS` by calling `uDeleteById(cH, uH, id)` for every slot `id = 0 .. m' - 1`. -/
wram_def uClearAll (fUDeleteById : ℕ) (cH, uH, m') {
  for id in 0 .. m' {
    dummy := fUDeleteById(cH, uH, id)
  }
  return 0
}

/-- Specification of `uClearAll`: deletes every component in `UCompDS`, leaving `U = ∅` and
`idMap = fun _ => none` in `O(m')` oracle steps. -/
def uClearAllSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m]⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m] ∧ v = 0 ∧ (∀ k : ℕ × ℕ, 2 ≤ k.1 % 4 → ds' k = ds k)⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds'

/-- Helper: extract `∀ id ≥ cCfg.m, idMap id = none` and `∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g`
from `uCompDS`. -/
private theorem uCompDS_extract_bounds {w uH : ℕ} {cCfg : ColoringCfg} {uCfg : UCompCfg}
    {G : EdgeGraph ℕ ℕ} {χ : ℕ → Option ℕ} {U : Finset (UComponent ℕ ℕ)}
    {idMap : ℕ → Option (UComponent ℕ ℕ)} {ds : DictState} :
    uCompDS w uH cCfg uCfg G χ U idMap ds ≤
      ⌜(∀ id ≥ cCfg.m, idMap id = none) ∧ (∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g)⌝ *
      uCompDS w uH cCfg uCfg G χ U idMap ds * Assn.gc := by
  conv_lhs => rw [uCompDS_eq]
  refine Assn.iSup_le_iff'.mpr fun freshId => Assn.iSup_le_iff'.mpr fun freeTop =>
    Assn.iSup_le_iff'.mpr fun compRecL => Assn.iSup_le_iff'.mpr fun freeL =>
    Assn.iSup_le_iff'.mpr fun ownerL => ?_
  simp only [mul_assoc]
  refine Assn.pure_mul_le.mpr fun ⟨hI, hW⟩ => ?_
  have h1 : ∀ id ≥ cCfg.m, idMap id = none := fun id hid =>
    hI.id_ge_fresh id (le_trans hI.fresh_le hid)
  have h2 : ∀ g ∈ U, ∃ id < cCfg.m, idMap id = some g := fun g hg => by
    obtain ⟨id, hid, hmap⟩ := hI.U_mem_id g hg
    exact ⟨id, lt_of_lt_of_le hid hI.fresh_le, hmap⟩
  have hintro := uCompDS_intro (w := w) (uH := uH) (χ := χ) hI hW
  simp only [mul_assoc] at hintro
  exact Assn.le_pure_mul ⟨h1, h2⟩ hintro

theorem uClearAll_omeets {w : ℕ} {dp : RDictProcs} {p : Program} {f fUDeleteById : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (uClearAll fUDeleteById))
    (isPriv : ℕ → Bool)
    (hDel : OMeets (rdictOracle w dp isPriv) w p fUDeleteById
      ((uDeleteByIdSpec w).withCost fun _ _ => 1350)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((uClearAllSpec w).withCost fun x _ => 1380 * x.1.m + 30) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U₀, idMap₀⟩
  sep_words
  sep_for (fun i (s : ℕ × Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ)) × DictState) =>
    (⟨[cH, uH, cCfg.m, i, s.1], s.2.2.2,
     i ≤ cCfg.m ∧ (∀ k < i, s.2.2.1 k = none) ∧ (∀ k : ℕ × ℕ, 2 ≤ k.1 % 4 → s.2.2.2 k = ds k),
     1371 * (cCfg.m - i) + 5,
     [coloringDS w cH cCfg G χ s.2.2.2,
      uCompDS w uH cCfg uCfg G χ s.2.1 s.2.2.1 s.2.2.2]⟩ : OSInv DictState)) with ⟨d0, U, idMap, dsCur⟩
  · sep_step from (cCfg, uCfg, G, χ, U, idMap)
    · intro k hk
      by_cases hki : k = id
      · subst hki; simp
      · rw [Function.update_of_ne hki]
        exact hinv_1 k (by omega)
    · have hpres : DictPreservesNonPsi dsCur ds_1 := by assumption
      intro k hk
      exact (hpres k (by omega)).symm.trans (hinv_2 k hk)
  · sep_apply uCompDS_extract_bounds
    have hge : ∀ k ≥ cCfg.m, idMap k = none := by assumption
    have hmemU : ∀ g ∈ U, ∃ k < cCfg.m, idMap k = some g := by assumption
    have hid_eq : idMap = fun _ => none := by
      funext k
      by_cases hk : k < cCfg.m
      · exact hinv_1 k hk
      · exact hge k (by omega)
    have hU_eq : U = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro g hg
      obtain ⟨k, _, hsome⟩ := hmemU g hg
      rw [hid_eq] at hsome
      cases hsome
    subst hid_eq
    subst hU_eq
    sep_run

end Vizing.ExtendProg
