module

public import Vizing.ExtendProg.CalleeSpecs
public import Vizing.ExtendProg.LoopHelpers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single iteration of `Extend-To` (`extendToIterPre`, `extendToIterPost`, `extendToIter`)

Implements and verifies the three procedures forming one iteration of `Extend-To` (Lemma 10.2,
`logn.tex:64-91`) under the dictionary oracle `rdictOracle w dp isPriv`:

1. `extendToIterPre` (deterministic `OMeets`): runs `Construct-U-Fans` (Lemma 6.2), recounts
   uncolored edges `lam1`, and tests `lam - lam1 < ceilDiv lam 18`.
2. `extendToIterPost` (deterministic `OMeets`): clears `UCompDS` via `uClearAll` and recounts
   uncolored edges `lamNew`.
3. `extendToIter` (randomized `OMeetsTail`): runs `extendToIterPre`, conditionally invokes
   `Color-U-Fans` (Lemma 10.1) when `lam - lam1 < ceilDiv lam 18`, and finishes with
   `extendToIterPost`, guaranteeing `(G.uncolored χ').card ≤ lam - ceilDiv lam (18 * colorDenom)`
   with tail exponent `βIter b = lam0 * γ^(b - 1) / 1800` for geometric bucket `b ≥ 1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-! ### 1. `extendToIterPre`: run `Construct-U-Fans` and test the coloring progress threshold -/

/-- Run `Construct-U-Fans`, recount uncolored edges `lam1`, and return `1` iff
`lam - lam1 < ceilDiv lam 18` (meaning `Color-U-Fans` must be invoked). -/
wram_def extendToIterPre (fCuf fCountUncol : ℕ)
    (cH, uH, m', ΔH, lam, vScrCuf, eScrCuf) {
  dummy := fCuf(cH, uH, ΔH, vScrCuf, eScrCuf)
  lam1 := fCountUncol(cH, m')
  psiC := lam - lam1
  thresh := (lam + 17) / 18
  needCol := psiC < thresh
  return needCol
}

/-- Specification of `extendToIterPre` (mode-parametric for simple graphs and multigraphs). -/
def extendToIterPreOSpec (mode : PaletteMode) (cufCfg : ConstructUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, (G.uncolored χ).card, vScrCuf, eScrCuf] ∧
        cCfg.mode = mode ∧
        ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds ∧
        cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        72 * cCfg.m + 200 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, _, Δ, _) args _ v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ)
      (χ₁ : ℕ → Option ℕ) (U₁ : Finset (UComponent ℕ ℕ))
      (idMap₁ : ℕ → Option (UComponent ℕ ℕ)),
      ⌜args = [cH, uH, cCfg.m, Δ, (G.uncolored χ).card, vScrCuf, eScrCuf] ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ (G.uncolored χ).card ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (v = 0 → ceilDiv (G.uncolored χ).card 18 ≤ (G.uncolored χ).card - (G.uncolored χ₁).card) ∧
        (v ≠ 0 → ceilDiv (G.uncolored χ).card 18 ≤ U₁.card) ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH cCfg G χ₁ ds' *
      uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds' *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m)

theorem extendToIterPre_omeets {mode : PaletteMode} {cufCfg : ConstructUFansProgCfg}
    {w : ℕ} {dp : RDictProcs} {p : Program} {f fCuf fCountUncol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToIterPre fCuf fCountUncol))
    (isPriv : ℕ → Bool)
    (hCuf : ModeConstructUFansMeets mode cufCfg dp isPriv w p fCuf)
    (hCnt : OMeets (rdictOracle w dp isPriv) w p fCountUncol
      (((extendCountUncolSpec w).withCost fun x _ => 60 * x.1.m + 30).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendToIterPreOSpec mode cufCfg w).withCost fun (cCfg, _, G, χ, _, Δ, _) _ =>
        cufCfg.constCuf * (G.edges.card + Δ * (G.uncolored χ).card + 1) + 60 * cCfg.m + 100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  unfold ModeConstructUFansMeets at hCuf
  sep_enter ⟨cCfg, uCfg, G, χ, idMap, Δ, μ⟩ with hmode hOk htag2 hwb h72m
  sep_words
  have hG_edges : G.edges = Finset.range cCfg.m := by assumption
  have hlam_le_m : (G.uncolored χ).card ≤ cCfg.m := by
    have hsub : G.uncolored χ ⊆ G.edges := Finset.filter_subset _ _
    simpa [hG_edges] using Finset.card_le_card hsub
  sep_step from (cCfg, uCfg, G, χ, idMap, Δ, μ) with hpart₁ hlam₁_le hsep₁ hufan₁ hdisj₁ htag2'
  sep_step from (cCfg, G, χ₁, ds_1) with hlam1_eq
  subst hlam1_eq
  have hceil_eq : ((G.uncolored χ).card + 17) / 18 = ceilDiv (G.uncolored χ).card 18 := by
    unfold ceilDiv; omega
  sep_step; subst hpsiC
  sep_step; subst hthresh
  sep_step
  sep_run
  · intro hv0
    have hlt_false : ¬ ((G.uncolored χ).card - (G.uncolored χ₁).card <
        ((G.uncolored χ).card + 17) / 18) := by
      intro hlt
      simp only [hlt, ↓reduceIte] at hneedCol
      omega
    rw [← hceil_eq]; omega
  · intro hvne
    have hlt_true : (G.uncolored χ).card - (G.uncolored χ₁).card <
        ((G.uncolored χ).card + 17) / 18 := by
      by_contra hge
      simp only [hge, ↓reduceIte] at hneedCol
      exact hvne hneedCol
    rw [hceil_eq] at hlt_true
    rcases hdisj₁ with hprog | huf
    · omega
    · exact huf

/-! ### 2. `extendToIterPost`: clear `UCompDS` and recount uncolored edges -/

/-- Clear all components from `UCompDS` via `uClearAll` and return the new uncolored edge count. -/
wram_def extendToIterPost (fUClearAll fCountUncol : ℕ) (cH, uH, m') {
  dummy := fUClearAll(cH, uH, m')
  lamNew := fCountUncol(cH, m')
  return lamNew
}

/-- Specification of `extendToIterPost`. -/
def extendToIterPostOSpec (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      Finset (UComponent ℕ ℕ) × (ℕ → Option (UComponent ℕ ℕ))) where
  pre := fun (cCfg, uCfg, G, χ, U, idMap) args ds =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m]⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ U idMap ds
  post := fun (cCfg, uCfg, G, χ, _, _) args ds v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ),
      ⌜args = [cH, uH, cCfg.m] ∧ v = (G.uncolored χ).card ∧
        dictPreservesTag23 ds ds'⌝ *
      coloringDS w cH cCfg G χ ds' *
      uCompDS w uH cCfg uCfg G χ ∅ (fun _ => none) ds'

theorem extendToIterPost_omeets {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fUClearAll fCountUncol : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToIterPost fUClearAll fCountUncol))
    (isPriv : ℕ → Bool)
    (hClr : OMeets (rdictOracle w dp isPriv) w p fUClearAll
      ((uClearAllSpec w).withCost fun x _ => 1380 * x.1.m + 30))
    (hCnt : OMeets (rdictOracle w dp isPriv) w p fCountUncol
      (((extendCountUncolSpec w).withCost fun x _ => 60 * x.1.m + 30).toOSpec DictState)) :
    OMeets (rdictOracle w dp isPriv) w p f
      ((extendToIterPostOSpec w).withCost fun x _ => 1440 * x.1.m + 100) := by
  have hO : (rdictOracle w dp isPriv).call f = none := rdictOracle_call_of_not_isHash hf
  sep_enter ⟨cCfg, uCfg, G, χ, U, idMap⟩
  sep_words
  sep_step from (cCfg, uCfg, G, χ, U, idMap) with hpres
  sep_step from (cCfg, G, χ, ds_1) with hlam_eq
  subst hlam_eq
  sep_run

/-! ### 3. `extendToIter`: one full iteration of `Extend-To` (`OMeetsTail`) -/

/-- One iteration of `Extend-To`: run `Construct-U-Fans` (via `extendToIterPre`), invoke
`Color-U-Fans` when `ψ_c < ⌈λ / 18⌉`, clear `UCompDS`, and return the updated uncolored count. -/
wram_def extendToIter (fIterPre fCol fIterPost : ℕ)
    (cH, uH, m', ΔH, lam, vScrCuf, eScrCuf, vScrCol, eScrCol) {
  needCol := fIterPre(cH, uH, m', ΔH, lam, vScrCuf, eScrCuf)
  if needCol {
    dummy := fCol(cH, uH, ΔH, vScrCol, eScrCol)
  }
  lamNew := fIterPost(cH, uH, m')
  return lamNew
}

/-- Per-bucket step threshold `αIter b` matching `ExtendToProgCfg.total_alpha_le_two_T0`. -/
noncomputable def extendIterAlpha (cufCfg : ConstructUFansProgCfg) (colCfg : ColorUFansProgCfg)
    (m' Δ lam0 b : ℕ) : ℝ :=
  2 * ((colCfg.constUf : ℝ) * (m' : ℝ)) +
    (cufCfg.constCuf : ℝ) * (Δ : ℝ) * ((lam0 : ℝ) * extendGamma (18 * colCfg.colorDenom) ^ b) +
    (2 * (cufCfg.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ)

/-- Per-bucket tail exponent `βIter b = lam0 * γ^(b - 1) / 1800`. -/
noncomputable def extendIterBeta (colCfg : ColorUFansProgCfg) (lam0 b : ℕ) : ℝ :=
  (lam0 : ℝ) * extendGamma (18 * colCfg.colorDenom) ^ (b - 1) / 1800

/-- Specification of one iteration `extendToIter`, mode-parametric and indexed by the current
geometric bucket `b ≥ 1`. -/
def extendToIterOSpec (mode : PaletteMode) (cufCfg : ConstructUFansProgCfg)
    (colCfg : ColorUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ, lam0, b) args ds =>
    let D_dec := 18 * colCfg.colorDenom
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, (G.uncolored χ).card, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        cCfg.mode = mode ∧
        ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds ∧
        1 ≤ lam0 ∧
        1 ≤ b ∧
        lam0 < (G.uncolored χ).card ∧
        (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) < ((G.uncolored χ).card : ℝ) ∧
        ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b ∧
        cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        colCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        72 * cCfg.m + 200 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m) *
      Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol (colCfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, χ, _, Δ, _, _, _) args _ v ds' =>
    let D_dec := 18 * colCfg.colorDenom
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, (G.uncolored χ).card, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        v = (G.uncolored χ').card ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤
          (G.uncolored χ).card - ceilDiv (G.uncolored χ).card D_dec ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m) *
      Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol (colCfg.edgeScratchSize cCfg.m)

private lemma decay_from_cuf_progress {D_dec lam lam1 : ℕ} (h18 : 18 ≤ D_dec)
    (hle : lam1 ≤ lam) (hprog : ceilDiv lam 18 ≤ lam - lam1) :
    lam1 ≤ lam - ceilDiv lam D_dec := by
  have hanti : ceilDiv lam D_dec ≤ ceilDiv lam 18 := ceilDiv_antitone_right (by omega) h18
  omega

private lemma decay_from_color_ufans {G : EdgeGraph ℕ ℕ} {κ colorDenom : ℕ}
    {χ χ₁ χ' : ℕ → Option ℕ} {U₁ : Finset (UComponent ℕ ℕ)} {C : Finset ℕ}
    (hcolD : 1 ≤ colorDenom)
    (hlam1_le : (G.uncolored χ₁).card ≤ (G.uncolored χ).card)
    (hU_ge : ceilDiv (G.uncolored χ).card 18 ≤ U₁.card)
    (hC_sub : C ⊆ G.uncolored χ₁)
    (hExt : G.ExtendsTo κ χ₁ χ' C)
    (hC_ge : ceilDiv U₁.card colorDenom ≤ C.card) :
    (G.uncolored χ').card ≤
      (G.uncolored χ).card - ceilDiv (G.uncolored χ).card (18 * colorDenom) := by
  have hsub : G.uncolored χ' ⊆ G.uncolored χ₁ \ C := hExt.uncolored_subset
  have hcard_le : (G.uncolored χ').card ≤ (G.uncolored χ₁).card - C.card := by
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub] at h1
  have hceil : ceilDiv (G.uncolored χ).card (18 * colorDenom) ≤ C.card := by
    calc ceilDiv (G.uncolored χ).card (18 * colorDenom)
        = ceilDiv (ceilDiv (G.uncolored χ).card 18) colorDenom :=
            (ceilDiv_ceilDiv _ (by omega) hcolD).symm
      _ ≤ ceilDiv U₁.card colorDenom := ceilDiv_mono_left hU_ge
      _ ≤ C.card := hC_ge
  omega

private lemma beta_from_U_card {colorDenom lam0 lam b Ucard : ℕ}
    (hlo : (lam0 : ℝ) * extendGamma (18 * colorDenom) ^ (b - 1) < (lam : ℝ))
    (hU_ge : ceilDiv lam 18 ≤ Ucard) :
    (lam0 : ℝ) * extendGamma (18 * colorDenom) ^ (b - 1) / 1800 ≤ (Ucard : ℝ) / 100 := by
  have h1 : (lam : ℝ) / 18 ≤ (ceilDiv lam 18 : ℝ) := by
    simpa using div_le_ceilDiv_real (a := lam) (b := 18) (by omega)
  have h2 : (ceilDiv lam 18 : ℝ) ≤ (Ucard : ℝ) := by exact_mod_cast hU_ge
  linarith

theorem zeroCredit_free_quad (a1 n1 a2 n2 a3 n3 a4 n4 : ℕ) :
    Assn.ZeroCredit
      (Assn.free a1 n1 * Assn.free a2 n2 * Assn.free a3 n3 * Assn.free a4 n4) :=
  Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)

theorem zeroCredit_free_pair (a1 n1 a2 n2 : ℕ) :
    Assn.ZeroCredit (Assn.free a1 n1 * Assn.free a2 n2) :=
  Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)

theorem extendToIter_omeetsTail {mode : PaletteMode} {cufCfg : ConstructUFansProgCfg}
    {colCfg : ColorUFansProgCfg} {w : ℕ} {dp : RDictProcs} {p : Program}
    {f fIterPre fCol fIterPost : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToIter fIterPre fCol fIterPost))
    (isPriv : ℕ → Bool)
    (hPre : OMeets (rdictOracle w dp isPriv) w p fIterPre
      ((extendToIterPreOSpec mode cufCfg w).withCost fun ⟨cCfg, _, G, χ, _, Δ, _⟩ _ =>
        cufCfg.constCuf * (G.edges.card + Δ * (G.uncolored χ).card + 1) + 60 * cCfg.m + 100))
    (hCol : ModeColorUFansMeetsTail mode colCfg dp isPriv w p fCol)
    (hPost : OMeets (rdictOracle w dp isPriv) w p fIterPost
      ((extendToIterPostOSpec w).withCost fun x _ => 1440 * x.1.m + 100)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (extendToIterOSpec mode cufCfg colCfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b⟩ _ _ => extendIterAlpha cufCfg colCfg cCfg.m Δ lam0 b - 10)
      (fun ⟨_, _, _, _, _, _, _, lam0, b⟩ _ _ => extendIterBeta colCfg lam0 b) := by
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨cCfg, uCfg, G, χ, idMap, Δ, μ, lam0, b⟩ args ds₀ => ?_
  dsimp only [extendToIterOSpec]
  set D_dec := 18 * colCfg.colorDenom
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, (G.uncolored χ).card, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        cCfg.mode = mode ∧ ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds₀ ∧
        1 ≤ lam0 ∧ 1 ≤ b ∧ lam0 < (G.uncolored χ).card ∧
        (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) < ((G.uncolored χ).card : ℝ) ∧
        ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b ∧
        cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        colCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        72 * cCfg.m + 200 < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        coloringDS w cH cCfg G χ ds₀ *
        uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ *
        Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
        Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m) *
        Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
        Assn.free eScrCol (colCfg.edgeScratchSize cCfg.m))) ?_ (fun ρ ds => by
        simp only [Assn.mul_iSup]
        refine Assn.iSup_le_iff'.mpr fun cH => Assn.iSup_le_iff'.mpr fun uH =>
          Assn.iSup_le_iff'.mpr fun vScrCuf => Assn.iSup_le_iff'.mpr fun eScrCuf =>
          Assn.iSup_le_iff'.mpr fun vScrCol => Assn.iSup_le_iff'.mpr fun eScrCol => ?_
        refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrCuf
          (Assn.le_iSup_of eScrCuf (Assn.le_iSup_of vScrCol (Assn.le_iSup_of eScrCol ?_)))))
        exact le_of_eq (by ac_rfl))
  refine OTriTail.exists_pre fun cH => OTriTail.exists_pre fun uH =>
    OTriTail.exists_pre fun vScrCuf => OTriTail.exists_pre fun eScrCuf =>
    OTriTail.exists_pre fun vScrCol => OTriTail.exists_pre fun eScrCol => ?_
  refine OTriTail.pure_pre fun ⟨hargs_eq, hmode, hOk, htag2_0,
      hlam0_pos, hb1, hlam_gt, hlo, hhi, hwb_cuf, hwb_col, h72m⟩ => ?_
  refine OTriTail.of_wordFact (φ := G.edges = Finset.range cCfg.m)
    (fun ρ ds => by
      have h1 : WordFact w (coloringDS w cH cCfg G χ ds₀) (G.edges = Finset.range cCfg.m) :=
        WordFact.coloringDS.mono fun h => h.2.2.2.1
      exact (((((h1.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
    fun hG_edges => ?_
  have hG_card : G.edges.card = cCfg.m := by rw [hG_edges, Finset.card_range]
  have hm'_pos : 1 ≤ cCfg.m := by
    have hsub : G.uncolored χ ⊆ G.edges := Finset.filter_subset _ _
    have := Finset.card_le_card hsub
    omega
  set lam := (G.uncolored χ).card
  set m' := cCfg.m
  set ρ₀ := argRegs [cH, uH, m', Δ, lam, vScrCuf, eScrCuf, vScrCol, eScrCol]
  set F_cuf := Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
    Assn.free eScrCuf (cufCfg.edgeScratchSize m')
  set F_col := Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
    Assn.free eScrCol (colCfg.edgeScratchSize m')
  set P0 : Regs → DictState → Assn := fun ρ ds =>
    ⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
    coloringDS w cH cCfg G χ ds₀ *
    uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ *
    F_cuf * F_col
  set R1N : Regs → DictState → Assn := fun ρ ds =>
    ⨆ (v : ℕ) (χ₁ : ℕ → Option ℕ) (U₁ : Finset (UComponent ℕ ℕ))
      (idMap₁ : ℕ → Option (UComponent ℕ ℕ)),
      ⌜ρ = Function.update ρ₀ 9 v ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ lam ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (v = 0 → ceilDiv lam 18 ≤ lam - (G.uncolored χ₁).card) ∧
        (v ≠ 0 → ceilDiv lam 18 ≤ U₁.card) ∧
        Tag2EmptyIfMulti mode ds⌝ *
      coloringDS w cH cCfg G χ₁ ds *
      uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds *
      F_cuf * F_col
  set R1 : Outcome → Regs → DictState → Assn := oOutcomePost R1N fun _ _ _ => ⊥
  set R2N : Regs → DictState → Assn := fun ρ ds =>
    ⨆ (v10 : ℕ) (v9 : ℕ) (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
      (idMap' : ℕ → Option (UComponent ℕ ℕ)),
      ⌜ρ = Function.update (Function.update ρ₀ 9 v9) 10 v10 ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
        Tag2EmptyIfMulti mode ds⌝ *
      coloringDS w cH cCfg G χ' ds *
      uCompDS w uH cCfg uCfg G χ' U' idMap' ds *
      F_cuf * F_col
  set R2 : Outcome → Regs → DictState → Assn := oOutcomePost R2N fun _ _ _ => ⊥
  set Q : Outcome → Regs → DictState → Assn := fun o _ ds' =>
    ⨆ (cH' : ℕ) (uH' : ℕ) (vScrCuf' : ℕ) (eScrCuf' : ℕ) (vScrCol' : ℕ) (eScrCol' : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH', uH', m', Δ, lam, vScrCuf', eScrCuf', vScrCol', eScrCol'] ∧
        o.value = (G.uncolored χ').card ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH' cCfg G χ' ds' *
      uCompDS w uH' cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf' (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf' (cufCfg.edgeScratchSize m') *
      Assn.free vScrCol' (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol' (colCfg.edgeScratchSize m')
  -- Step 1: Deterministic prefix `s_pre := needCol := fIterPre(...)`
  set C_pre := cufCfg.constCuf * (G.edges.card + Δ * lam + 1) + 60 * m' + 115
  have hR1_zero : ∀ o ρ ds, Assn.ZeroCredit (R1 o ρ ds) := by
    intro o ρ ds
    cases o with
    | returned _ => exact fun _ _ h => False.elim h
    | normal =>
      refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
      exact Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
            (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
          (zeroCredit_free_pair _ _ _ _))
        (zeroCredit_free_pair _ _ _ _)
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q o ρ ds) := by
    intro o ρ ds
    refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => ?_
    exact Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
              (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hs_pre : OTri O w p (fun ρ ds => $ (C_pre : ℤ) * P0 ρ ds)
      (.call 9 fIterPre [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6]) R1 := by
    have hsub_tri := OTri.call (O := O) (w := w) (p := p) (r := 9) (f := fIterPre)
      (args := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6])
      (x := (cCfg, uCfg, G, χ, idMap, Δ, μ))
      (vs := [cH, uH, m', Δ, lam, vScrCuf, eScrCuf])
      (ρ := ρ₀) (ds := ds₀) (c := 8) (F := F_col) hPre ?_
    · refine hsub_tri.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
      · set Tpre := cufCfg.constCuf * (G.edges.card + Δ * lam + 1) + 60 * m' + 100
        have hcomm : $ (C_pre : ℤ) * P0 ρ ds = ⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
            ($ (C_pre : ℤ) * (coloringDS w cH cCfg G χ ds₀ *
              uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ * F_cuf * F_col)) := by
          simp only [P0]; ac_rfl
        rw [hcomm]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
        have hcr : (C_pre : ℤ) = (8 : ℤ) + (Tpre : ℤ) + 7 := by
          simp only [C_pre, Tpre]; omega
        rw [hcr, Assn.credits_add, Assn.credits_add]
        have h7 : $ (7 : ℤ) ≤ Assn.gc := fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := h; show (0 : ℤ) ≤ 7; omega
        have hle : coloringDS w cH cCfg G χ ds₀ * uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ * F_cuf ≤
            (extendToIterPreOSpec mode cufCfg w).pre (cCfg, uCfg, G, χ, idMap, Δ, μ)
              [cH, uH, m', Δ, lam, vScrCuf, eScrCuf] ds₀ := by
          simp only [extendToIterPreOSpec]
          refine Assn.le_iSup_of cH (Assn.le_iSup_of uH
            (Assn.le_iSup_of vScrCuf (Assn.le_iSup_of eScrCuf ?_)))
          simp only [F_cuf, mul_assoc]
          exact Assn.le_pure_mul ⟨rfl, hmode, hOk, htag2_0, hwb_cuf, h72m⟩ le_rfl
        simp only [OSpec.withCost]
        calc ($ (8 : ℤ) * $ (Tpre : ℤ) * $ (7 : ℤ)) *
              (coloringDS w cH cCfg G χ ds₀ * uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ *
                F_cuf * F_col)
            = $ (8 : ℤ) * (($ (Tpre : ℤ) *
                (coloringDS w cH cCfg G χ ds₀ * uCompDS w uH cCfg uCfg G χ ∅ idMap ds₀ * F_cuf)) *
                F_col) * $ (7 : ℤ) := by ac_rfl
          _ ≤ (⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (8 : ℤ) *
                (($ (Tpre : ℤ) * (extendToIterPreOSpec mode cufCfg w).pre (cCfg, uCfg, G, χ, idMap, Δ, μ)
                  [cH, uH, m', Δ, lam, vScrCuf, eScrCuf] ds₀) * F_col)) * Assn.gc :=
              Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
                  (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)) h7
          _ = _ := by simp only [Tpre]; ac_rfl
      · refine Assn.iSup_le_iff'.mpr fun v => ?_
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
        subst ho
        have h0 : ($ (8 - ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6] : ℤ) + 1))) =
            (1 : Assn) := by simp [argsSize, Expr.size]
        rw [h0, one_mul]
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [OSpec.withCost, extendToIterPreOSpec, R1, oOutcomePost, R1N, Assn.iSup_mul]
        refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' =>
          Assn.iSup_le_iff'.mpr fun vScrCuf' => Assn.iSup_le_iff'.mpr fun eScrCuf' =>
          Assn.iSup_le_iff'.mpr fun χ₁ => Assn.iSup_le_iff'.mpr fun U₁ =>
          Assn.iSup_le_iff'.mpr fun idMap₁ => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨heq, hp₁, hl₁, hs₁, hu₁, h0₁, hne₁, htag2₁⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, rfl, _, _, _, rfl, rfl⟩ := heq
        refine Assn.le_iSup_of v (Assn.le_iSup_of χ₁ (Assn.le_iSup_of U₁
          (Assn.le_iSup_of idMap₁ ?_)))
        simp only [mul_assoc, F_cuf, F_col]
        exact Assn.le_pure_mul ⟨hρ, hp₁, hl₁, hs₁, hu₁, h0₁, hne₁, htag2₁⟩ le_rfl
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) EvalsArgsO.nil))))))
  -- Step 2: Randomized conditional `if needCol { dummy := fCol(...) }`
  set α_cond : ℝ := 2 * ((colCfg.constUf : ℝ) * (m' : ℝ)) + 8
  set β_iter : ℝ := extendIterBeta colCfg lam0 b
  have hα_cond_pos : 0 < α_cond := by unfold α_cond; positivity
  have hs_cond : OTriTail O w p (R1 .normal)
      (.cond (.reg 9) (.call 10 fCol [.reg 0, .reg 1, .reg 3, .reg 7, .reg 8]) .nop)
      R2 α_cond β_iter := by
    dsimp only [R1, oOutcomePost, R1N]
    refine OTriTail.exists_pre fun v9 => OTriTail.exists_pre fun χ₁ =>
      OTriTail.exists_pre fun U₁ => OTriTail.exists_pre fun idMap₁ => ?_
    refine OTriTail.of_regs fun ρ₁ _ => OTriTail.of_oracle fun ds₁ => ?_
    refine OTriTail.mono_pre (P := fun ρ ds =>
      ⌜ρ₁ = Function.update ρ₀ 9 v9 ∧
        G.IsPartialColoring cCfg.κ χ₁ ∧
        (G.uncolored χ₁).card ≤ lam ∧
        G.IsSeparable cCfg.κ χ₁ U₁ ∧
        IsUFanOnly U₁ ∧
        (v9 = 0 → ceilDiv lam 18 ≤ lam - (G.uncolored χ₁).card) ∧
        (v9 ≠ 0 → ceilDiv lam 18 ≤ U₁.card) ∧
        Tag2EmptyIfMulti mode ds₁⌝ *
      (⌜ρ = Function.update ρ₀ 9 v9 ∧ ds = ds₁⌝ *
        (coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ *
          F_cuf * F_col))) ?_ (fun ρ ds => by
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ =>
        Assn.pure_mul_le.mpr fun ⟨hρ9, hp₁, hl₁, hs₁, hu₁, h0₁, hne₁, htag2₁⟩ => ?_
      subst hds; subst hρ
      exact Assn.le_pure_mul ⟨hρ9, hp₁, hl₁, hs₁, hu₁, h0₁, hne₁, htag2₁⟩
        (Assn.le_pure_mul ⟨hρ9, rfl⟩ le_rfl))
    refine OTriTail.pure_pre fun ⟨_, hpart₁, hlam₁_le, hsep₁, hufan₁, h0₁, hne₁, htag2₁⟩ => ?_
    have hcond := OTriTail.cond (O := O) (w := w) (p := p)
      (P := fun ρ ds => ⌜ρ = Function.update ρ₀ 9 v9 ∧ ds = ds₁⌝ *
        (coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ *
          F_cuf * F_col))
      (Q := R2)
      (e := .reg 9) (v := v9)
      (α := 2 * ((colCfg.constUf : ℝ) * (m' : ℝ)) + 6) (β := β_iter)
      (hev := fun ρ ds => by
        refine EvalsToO.of_le (H := ⌜ρ = Function.update ρ₀ 9 v9 ∧ ds = ds₁⌝) ?_
          (Assn.mul_le_mul_of_le le_rfl le_top)
        intro st h c hρs hH _ _
        obtain ⟨h₁, _, _, _, _, _, _, hpure, _⟩ := hH
        obtain ⟨⟨hρ_upd, _⟩, _⟩ := hpure
        simp [Expr.evalOut, hρs, hρ_upd])
      (h1 := fun hv9_ne => by
        have hU_ge : ceilDiv lam 18 ≤ U₁.card := hne₁ hv9_ne
        have hU_pos : 1 ≤ U₁.card := le_trans (ceilDiv_pos (by omega) (by omega)) hU_ge
        have hcall_col := OTriTail.call (O := O) (w := w) (p := p) (f := fCol) (r := 10)
          (es := [.reg 0, .reg 1, .reg 3, .reg 7, .reg 8])
          (x := (cCfg, uCfg, G, χ₁, U₁, idMap₁, Δ, μ))
          (vs := [cH, uH, Δ, vScrCol, eScrCol])
          (ρ := Function.update ρ₀ 9 v9) (ds := ds₁) (F := F_cuf)
          hCol (zeroCredit_free_pair _ _ _ _) ?_
        · refine hcall_col.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) ?_ ?_
          · refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ =>
              (Assn.le_pure_mul ⟨hρ, hds⟩ ?_).trans (Assn.le_mul_gc _)
            have hle : coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ *
                F_col ≤
                (modeColorUFansOSpec mode colCfg w).pre (cCfg, uCfg, G, χ₁, U₁, idMap₁, Δ, μ)
                  [cH, uH, Δ, vScrCol, eScrCol] ds₁ := by
              dsimp only [modeColorUFansOSpec]
              refine Assn.le_iSup_of cH (Assn.le_iSup_of uH
                (Assn.le_iSup_of vScrCol (Assn.le_iSup_of eScrCol ?_)))
              simp only [F_col, mul_assoc]
              exact Assn.le_pure_mul ⟨trivial, hmode, hOk, hsep₁, hufan₁, hU_pos,
                hwb_col⟩ le_rfl
            have hcomm : coloringDS w cH cCfg G χ₁ ds₁ *
                uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ * F_cuf * F_col =
                (coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ * F_col) *
                  F_cuf := by ac_rfl
            rw [hcomm]
            exact Assn.mul_le_mul_of_le hle le_rfl
          · refine Assn.iSup_le_iff'.mpr fun v10 => Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
            subst ho
            refine le_trans ?_ (Assn.le_mul_gc _)
            simp only [modeColorUFansOSpec, R2, oOutcomePost, R2N, Assn.iSup_mul]
            refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' =>
              Assn.iSup_le_iff'.mpr fun vScrP' => Assn.iSup_le_iff'.mpr fun eScrP' =>
              Assn.iSup_le_iff'.mpr fun χ' => Assn.iSup_le_iff'.mpr fun U' =>
              Assn.iSup_le_iff'.mpr fun idMap' => ?_
            simp only [mul_assoc]
            refine Assn.pure_mul_le.mpr fun ⟨heq, ⟨C, hC_sub, hExt, hC_ge⟩, hpres2⟩ => ?_
            simp only [List.cons.injEq, and_true] at heq
            obtain ⟨rfl, rfl, _, rfl, rfl⟩ := heq
            have hdec := decay_from_color_ufans colCfg.hColorDenom hlam₁_le hU_ge hC_sub hExt hC_ge
            have htag2_2 : Tag2EmptyIfMulti mode ds :=
              tag2EmptyIfMulti_of_preservesTag23 htag2₁ hpres2
            refine Assn.le_iSup_of v10 (Assn.le_iSup_of v9 (Assn.le_iSup_of χ'
              (Assn.le_iSup_of U' (Assn.le_iSup_of idMap' ?_))))
            refine Assn.le_pure_mul ⟨hρ, hExt.1, hdec, htag2_2⟩ ?_
            simp only [F_cuf, F_col]; exact le_of_eq (by ac_rfl)
          · simp only [argsSize, Expr.size, hG_card]; norm_num
          · exact beta_from_U_card hlo hU_ge
        · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
            (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
            (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
            (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
            (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) EvalsArgsO.nil)))))
      (h2 := fun hv9_eq => by
        have hprog : ceilDiv lam 18 ≤ lam - (G.uncolored χ₁).card := h0₁ hv9_eq
        have hdec : (G.uncolored χ₁).card ≤ lam - ceilDiv lam D_dec :=
          decay_from_cuf_progress (by have := colCfg.hColorDenom; omega) hlam₁_le hprog
        have hskip : OTri O w p (fun ρ ds => $ (1 : ℤ) *
            (⌜ρ = Function.update ρ₀ 9 v9 ∧ ds = ds₁⌝ *
              (coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ *
                F_cuf * F_col))) .nop R2 := by
          refine (OTri.nop (O := O) (w := w) (p := p) (ρ := Function.update ρ₀ 9 v9) (ds := ds₁)
            (c := 1) (H := coloringDS w cH cCfg G χ₁ ds₁ * uCompDS w uH cCfg uCfg G χ₁ U₁ idMap₁ ds₁ *
                F_cuf * F_col)).conseq
            (fun ρ ds => (le_of_eq (by ac_rfl)).trans (Assn.le_mul_gc _))
            (fun o ρ ds => ?_)
          cases o with
          | returned _ =>
            rw [mul_assoc]
            refine Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
          | normal =>
            simp only [R2, oOutcomePost, R2N]
            rw [mul_assoc]
            refine Assn.pure_mul_le.mpr fun ⟨_, hρ, hds⟩ => ?_
            subst hds
            have h0 : ($ (1 - 1 : ℤ)) = (1 : Assn) := by simp
            rw [h0, one_mul]
            refine le_trans ?_ (Assn.le_mul_gc _)
            refine Assn.le_iSup_of (Function.update ρ₀ 9 v9 10)
              (Assn.le_iSup_of v9 (Assn.le_iSup_of χ₁ (Assn.le_iSup_of U₁
                (Assn.le_iSup_of idMap₁ ?_))))
            have hupd : Function.update (Function.update ρ₀ 9 v9) 10
                (Function.update ρ₀ 9 v9 10) = Function.update ρ₀ 9 v9 :=
              Function.update_eq_self _ _
            simp only [mul_assoc]
            exact Assn.le_pure_mul ⟨hρ.trans hupd.symm, hpart₁, hdec, htag2₁⟩ le_rfl
        have hR2_zero : ∀ o ρ ds, Assn.ZeroCredit (R2 o ρ ds) := by
          intro o ρ ds
          cases o with
          | returned _ => exact fun _ _ h => False.elim h
          | normal =>
            refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
              Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
              Assn.zeroCredit_iSup fun _ => ?_
            exact Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul
                  (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
                  (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
                (zeroCredit_free_pair _ _ _ _))
              (zeroCredit_free_pair _ _ _ _)
        exact OTriTail.of_otri (C := 1) (by positivity)
          (by have hnn : (0 : ℝ) ≤ (colCfg.constUf : ℝ) * (m' : ℝ) := by positivity
              have h1 : ((1 : ℕ) : ℝ) = 1 := Nat.cast_one
              linarith)
          hskip hR2_zero)
    exact hcond.mono_bound (by simp only [α_cond, Expr.size]; norm_num; linarith) le_rfl
  -- Step 3: Deterministic suffix `s_post := lamNew := fIterPost(cH, uH, m'); return lamNew`
  set C_post := 1440 * m' + 115
  have hs_post : OTri O w p (fun ρ ds => $ (C_post : ℤ) * R2 .normal ρ ds)
      (.seq (.call 11 fIterPost [.reg 0, .reg 1, .reg 2]) (.ret (.reg 11))) Q := by
    simp only [R2, oOutcomePost, R2N]
    refine OTri.mono_pre (P := fun ρ ds =>
      ⨆ (v10 : ℕ) (v9 : ℕ) (χ' : ℕ → Option ℕ) (U' : Finset (UComponent ℕ ℕ))
        (idMap' : ℕ → Option (UComponent ℕ ℕ)),
        $ (C_post : ℤ) * (⌜ρ = Function.update (Function.update ρ₀ 9 v9) 10 v10 ∧
          G.IsPartialColoring cCfg.κ χ' ∧
          (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
          Tag2EmptyIfMulti mode ds⌝ *
        coloringDS w cH cCfg G χ' ds *
        uCompDS w uH cCfg uCfg G χ' U' idMap' ds *
        F_cuf * F_col)) ?_ (fun ρ ds => by
      simp only [Assn.mul_iSup]; exact le_rfl)
    refine OTri.exists_pre fun v10 => OTri.exists_pre fun v9 =>
      OTri.exists_pre fun χ' => OTri.exists_pre fun U' =>
      OTri.exists_pre fun idMap' => ?_
    refine OTri.of_oracle fun ds₂ => ?_
    refine OTri.mono_pre (P := fun ρ ds =>
      ⌜G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
        Tag2EmptyIfMulti mode ds₂⌝ *
      (⌜ρ = Function.update (Function.update ρ₀ 9 v9) 10 v10 ∧ ds = ds₂⌝ *
      ($ (C_post : ℤ) * (coloringDS w cH cCfg G χ' ds₂ *
        uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂ * F_cuf * F_col)))) ?_ (fun ρ ds => by
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => ?_
      subst hds
      have hcomm : $ (C_post : ℤ) *
          (⌜ρ = Function.update (Function.update ρ₀ 9 v9) 10 v10 ∧
            G.IsPartialColoring cCfg.κ χ' ∧
            (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
            Tag2EmptyIfMulti mode ds⌝ *
            (coloringDS w cH cCfg G χ' ds *
              (uCompDS w uH cCfg uCfg G χ' U' idMap' ds * (F_cuf * F_col)))) =
          ⌜ρ = Function.update (Function.update ρ₀ 9 v9) 10 v10 ∧
            G.IsPartialColoring cCfg.κ χ' ∧
            (G.uncolored χ').card ≤ lam - ceilDiv lam D_dec ∧
            Tag2EmptyIfMulti mode ds⌝ *
          ($ (C_post : ℤ) * (coloringDS w cH cCfg G χ' ds *
            (uCompDS w uH cCfg uCfg G χ' U' idMap' ds * (F_cuf * F_col)))) := by ac_rfl
      rw [hcomm]
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hp', hd', ht2'⟩ =>
        Assn.le_pure_mul ⟨hp', hd', ht2'⟩ (Assn.le_pure_mul ⟨hρ, rfl⟩ le_rfl))
    refine OTri.pure_pre fun ⟨hpart', hdec', htag2_2⟩ => ?_
    set ρ₂ := Function.update (Function.update ρ₀ 9 v9) 10 v10
    set R_midN : Regs → DictState → Assn := fun ρ ds =>
      ⌜ρ = Function.update ρ₂ 11 (G.uncolored χ').card ∧
        Tag2EmptyIfMulti mode ds⌝ *
      ($ (2 : ℤ) * (coloringDS w cH cCfg G χ' ds *
        uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds * F_cuf * F_col))
    set C_post1 := 1440 * m' + 114
    have hcall_post : OTri O w p
        (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₂⌝ *
          ($ (C_post1 : ℤ) * (coloringDS w cH cCfg G χ' ds₂ *
            uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂ * F_cuf * F_col)))
        (.call 11 fIterPost [.reg 0, .reg 1, .reg 2])
        (oOutcomePost R_midN fun _ _ _ => ⊥) := by
      have hsub := OTri.call (O := O) (w := w) (p := p) (r := 11) (f := fIterPost)
        (args := [.reg 0, .reg 1, .reg 2])
        (x := (cCfg, uCfg, G, χ', U', idMap'))
        (vs := [cH, uH, m']) (ρ := ρ₂) (ds := ds₂) (c := 4)
        (F := $ (2 : ℤ) * (F_cuf * F_col)) hPost ?_
      · refine hsub.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
        · simp only [OSpec.withCost]
          refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
          have hcr : (C_post1 : ℤ) = (4 : ℤ) + ((1440 * m' + 100 : ℕ) : ℤ) + 2 + 8 := by
            simp only [C_post1]; omega
          rw [hcr, Assn.credits_add, Assn.credits_add, Assn.credits_add]
          have h8 : $ (8 : ℤ) ≤ Assn.gc := fun _ _ h => by
            obtain ⟨rfl, rfl⟩ := h; show (0 : ℤ) ≤ 8; omega
          have hle : coloringDS w cH cCfg G χ' ds₂ * uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂ ≤
              (extendToIterPostOSpec w).pre (cCfg, uCfg, G, χ', U', idMap') [cH, uH, m'] ds₂ := by
            dsimp only [extendToIterPostOSpec]
            refine Assn.le_iSup_of cH (Assn.le_iSup_of uH ?_)
            rw [mul_assoc]
            exact Assn.le_pure_mul rfl le_rfl
          calc ($ (4 : ℤ) * $ ((1440 * m' + 100 : ℕ) : ℤ) * $ (2 : ℤ) * $ (8 : ℤ)) *
                (coloringDS w cH cCfg G χ' ds₂ * uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂ *
                  F_cuf * F_col)
              = $ (4 : ℤ) * (($ ((1440 * m' + 100 : ℕ) : ℤ) *
                  (coloringDS w cH cCfg G χ' ds₂ * uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂)) *
                  ($ (2 : ℤ) * (F_cuf * F_col))) * $ (8 : ℤ) := by ac_rfl
            _ ≤ (⌜ρ = ρ₂ ∧ ds = ds₂⌝ * $ (4 : ℤ) *
                  (($ ((1440 * m' + 100 : ℕ) : ℤ) *
                    (extendToIterPostOSpec w).pre (cCfg, uCfg, G, χ', U', idMap') [cH, uH, m'] ds₂) *
                    ($ (2 : ℤ) * (F_cuf * F_col)))) * Assn.gc :=
                Assn.mul_le_mul_of_le
                  (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
                    (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)) h8
            _ = _ := by ac_rfl
        · refine Assn.iSup_le_iff'.mpr fun v11 => ?_
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
          subst ho
          have h0 : ($ (4 - ((argsSize [.reg 0, .reg 1, .reg 2] : ℤ) + 1))) = (1 : Assn) := by
            simp [argsSize, Expr.size]
          rw [h0, one_mul]
          refine le_trans ?_ (Assn.le_mul_gc _)
          simp only [OSpec.withCost, extendToIterPostOSpec, oOutcomePost, R_midN, Assn.iSup_mul]
          refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' => ?_
          simp only [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨heq, hv11, hpres2⟩ => ?_
          simp only [List.cons.injEq, and_true] at heq
          obtain ⟨rfl, rfl, _⟩ := heq
          subst hv11
          have htag2_3 : Tag2EmptyIfMulti mode ds :=
            tag2EmptyIfMulti_of_preservesTag23 htag2_2 hpres2
          refine Assn.le_pure_mul ⟨hρ, htag2_3⟩ (le_of_eq (by ac_rfl))
      · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs])) EvalsArgsO.nil))
    have hret_post : OTri O w p R_midN (.ret (.reg 11)) Q := by
      refine OTri.of_regs fun ρ₃ _ => OTri.of_oracle fun ds₃ => ?_
      refine OTri.mono_pre (P := fun ρ ds =>
        ⌜Tag2EmptyIfMulti mode ds₃⌝ *
        (⌜ρ = Function.update ρ₂ 11 (G.uncolored χ').card ∧ ds = ds₃⌝ *
          ($ (2 : ℤ) * (coloringDS w cH cCfg G χ' ds₃ *
            uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₃ * F_cuf * F_col)))) ?_
        (fun ρ ds => by
          simp only [R_midN, mul_assoc]
          refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ =>
            Assn.pure_mul_le.mpr fun ⟨hρeq, ht2⟩ => ?_
          subst hds; subst hρ
          exact Assn.le_pure_mul ht2 (Assn.le_pure_mul ⟨hρeq, rfl⟩ le_rfl))
      refine OTri.pure_pre fun htag2_3 => ?_
      have hret := OTri.ret (O := O) (w := w) (p := p) (e := .reg 11) (v := (G.uncolored χ').card)
        (ρ := Function.update ρ₂ 11 (G.uncolored χ').card) (ds := ds₃) (c := 2)
        (H := coloringDS w cH cCfg G χ' ds₃ *
          uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₃ * F_cuf * F_col)
        (EvalsToO.reg_eq (by simp))
      refine hret.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
      · exact (le_of_eq (by ac_rfl)).trans (Assn.le_mul_gc _)
      · cases o with
        | normal =>
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
        | returned u =>
          simp only [Expr.size]
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨hu, _, hds_eq⟩ => ?_
          have hu' : u = (G.uncolored χ').card := by simpa using hu
          subst hu'; subst hds_eq
          have h0 : ($ (2 - ((1 : ℕ) + 1 : ℤ))) = (1 : Assn) := by simp
          rw [h0, one_mul]
          refine le_trans ?_ (Assn.le_mul_gc _)
          refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrCuf
            (Assn.le_iSup_of eScrCuf (Assn.le_iSup_of vScrCol
              (Assn.le_iSup_of eScrCol (Assn.le_iSup_of χ' ?_))))))
          simp only [mul_assoc]
          refine Assn.le_pure_mul ⟨hargs_eq, rfl, hpart', hdec', htag2_3⟩ ?_
          simp only [F_cuf, F_col, mul_assoc]; exact le_rfl
    have hseq := OTri.seq (O := O) (w := w) (p := p)
      (P := fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₂⌝ *
        ($ (C_post1 : ℤ) * (coloringDS w cH cCfg G χ' ds₂ *
          uCompDS w uH cCfg uCfg G χ' U' idMap' ds₂ * F_cuf * F_col)))
      (R := oOutcomePost R_midN fun _ _ _ => ⊥) (Q := Q)
      hcall_post hret_post (fun _ _ _ => bot_le)
    refine hseq.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _)
    refine le_trans ?_ (Assn.le_mul_gc _)
    refine Assn.pure_mul_le.mpr fun ⟨hρ2, hds2⟩ => ?_
    have hcr : (C_post : ℤ) = (1 : ℤ) + (C_post1 : ℤ) := by
      simp only [C_post, C_post1]; omega
    rw [hcr, Assn.credits_add, mul_assoc]
    exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul ⟨hρ2, hds2⟩ le_rfl)
  -- Combine Step 1 + Step 2 + Step 3 into `extendToIter`
  have h23 := OTriTail.seq_det_right hα_cond_pos hs_cond hs_post hQ_zero (fun _ _ _ => bot_le)
  have h123 := OTriTail.seq_det_left (by positivity) hs_pre hR1_zero h23 (fun _ _ _ => bot_le)
  refine h123.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
  · rw [hargs_eq]
    exact (le_of_eq (by simp only [P0, F_cuf, F_col, ρ₀]; ac_rfl)).trans (Assn.le_mul_gc _)
  · unfold α_cond C_post C_pre extendIterAlpha extendIterDetSlope
    rw [hG_card]
    push_cast
    have hcuf1 : (1 : ℝ) ≤ (cufCfg.constCuf : ℝ) := by exact_mod_cast cufCfg.hConstCuf
    have hm1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_pos
    have hΔ_nn : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg _
    have hcuf_lam : (cufCfg.constCuf : ℝ) * ((Δ : ℝ) * (lam : ℝ)) ≤
        (cufCfg.constCuf : ℝ) * (Δ : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) := by
      have h1 : (Δ : ℝ) * (lam : ℝ) ≤ (Δ : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) :=
        mul_le_mul_of_nonneg_left hhi hΔ_nn
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (cufCfg.constCuf : ℝ))
      linarith
    have hcuf_m : (cufCfg.constCuf : ℝ) * ((m' : ℝ) + 1) ≤
        2 * (cufCfg.constCuf : ℝ) * (m' : ℝ) := by nlinarith
    nlinarith

end Vizing.ExtendProg
