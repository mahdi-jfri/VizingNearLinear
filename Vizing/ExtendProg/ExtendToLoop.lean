module

public import Vizing.ExtendProg.ExtendToIter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Main `while lam0 < lam` loop of `Extend-To` (Lemma 10.2, `logn.tex:64-91`)

Implements and verifies `extendToLoopProg` under the dictionary oracle `rdictOracle w dp isPriv`:

* Initializes `lam := extendCountUncol(cH, m')`.
* Loops `while lam0 < lam { lam := extendToIter(...) }`.
* Combines the per-bucket `OMeetsTail` bounds of `extendToIter` via `OTriTail.union_loop` at the
  rescaled parameter `δ' = (c - 1) + c * δ` (with `c = extendToScaleConst (18 * colCfg.colorDenom)`)
  and `sum_bucket_exp_le` (`Vizing/ExtendProg/GraphBridge.lean`) to achieve Lemma 10.2's failure
  probability `≤ exp(-δ * lam0 / 200)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-- Main `Extend-To` loop: initialize `lam := extendCountUncol(cH, m')` and iterate
`extendToIter` while `lam0 < lam`. -/
wram_def extendToLoopProg (fCountUncol fIter : ℕ)
    (cH, uH, m', ΔH, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol) {
  lam := fCountUncol(cH, m')
  while lam0 < lam {
    lam := fIter(cH, uH, m', ΔH, lam, vScrCuf, eScrCuf, vScrCol, eScrCol)
  }
  return 0
}

/-- Specification of `extendToLoopProg`, mode-parametric and indexed by the initial geometric
bucket `b₀ ≥ 1`. -/
def extendToLoopOSpec (mode : PaletteMode) (cufCfg : ConstructUFansProgCfg)
    (colCfg : ColorUFansProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ, lam0, b₀) args ds =>
    let D_dec := 18 * colCfg.colorDenom
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        cCfg.mode = mode ∧
        ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds ∧
        1 ≤ lam0 ∧
        1 ≤ b₀ ∧
        lam0 < (G.uncolored χ).card ∧
        (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) < ((G.uncolored χ).card : ℝ) ∧
        ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b₀ ∧
        cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        colCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        72 * cCfg.m + 200 < 2 ^ w⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m) *
      Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol (colCfg.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, _, _, Δ, _, lam0, _) args _ v ds' =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        v = 0 ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cufCfg.edgeScratchSize cCfg.m) *
      Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol (colCfg.edgeScratchSize cCfg.m)

/-- Total tail threshold for `extendToLoopProg`: the `OTriTail.union_loop` geometric-bucket sum
scaled by `c = extendToScaleConst D_dec`, plus the `O(m')` initial count and return overhead. -/
noncomputable def extendLoopAlpha (cufCfg : ConstructUFansProgCfg) (colCfg : ColorUFansProgCfg)
    (m' Δ lam0 b₀ : ℕ) : ℝ :=
  let c := extendToScaleConst (18 * colCfg.colorDenom)
  (c : ℝ) * ((4 : ℝ) + ∑ b ∈ Finset.Icc 1 b₀, ((4 : ℝ) + extendIterAlpha cufCfg colCfg m' Δ lam0 b)) +
    (60 * (m' : ℝ) + 60)

theorem extendToLoopProg_omeetsTail {mode : PaletteMode} {cufCfg : ConstructUFansProgCfg}
    {colCfg : ColorUFansProgCfg} {w : ℕ} {dp : RDictProcs} {p : Program} {f fCountUncol fIter : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToLoopProg fCountUncol fIter))
    (isPriv : ℕ → Bool)
    (hCnt : OMeets (rdictOracle w dp isPriv) w p fCountUncol
      (((extendCountUncolSpec w).withCost fun x _ => 60 * x.1.m + 30).toOSpec DictState))
    (hIter : OMeetsTail (rdictOracle w dp isPriv) w p fIter (extendToIterOSpec mode cufCfg colCfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b⟩ _ _ => extendIterAlpha cufCfg colCfg cCfg.m Δ lam0 b - 10)
      (fun ⟨_, _, _, _, _, _, _, lam0, b⟩ _ _ => extendIterBeta colCfg lam0 b)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (extendToLoopOSpec mode cufCfg colCfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b₀⟩ _ _ => extendLoopAlpha cufCfg colCfg cCfg.m Δ lam0 b₀)
      (fun ⟨_, _, _, _, _, _, _, lam0, _⟩ _ _ => (lam0 : ℝ) / 200) := by
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨cCfg, uCfg, G, χ₀, idMap₀, Δ, μ, lam0, b₀⟩ args ds₀ => ?_
  dsimp only [extendToLoopOSpec]
  set D_dec := 18 * colCfg.colorDenom
  have hD : 2 ≤ D_dec := by have := colCfg.hColorDenom; omega
  set c_sc := extendToScaleConst D_dec
  have hc_pos : 1 ≤ c_sc := by unfold c_sc extendToScaleConst extendToScaleConstGen; omega
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (cH : ℕ) (uH : ℕ) (vScrCuf : ℕ) (eScrCuf : ℕ) (vScrCol : ℕ) (eScrCol : ℕ),
      ⌜args = [cH, uH, cCfg.m, Δ, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol] ∧
        cCfg.mode = mode ∧ ExtendModeOk mode G cCfg.n cCfg.m cCfg.κ Δ μ ∧
        Tag2EmptyIfMulti mode ds₀ ∧
        1 ≤ lam0 ∧ 1 ≤ b₀ ∧ lam0 < (G.uncolored χ₀).card ∧
        (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) < ((G.uncolored χ₀).card : ℝ) ∧
        ((G.uncolored χ₀).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b₀ ∧
        cufCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        colCfg.wordBound cCfg.n cCfg.m < 2 ^ w ∧
        72 * cCfg.m + 200 < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        coloringDS w cH cCfg G χ₀ ds₀ *
        uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ *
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
      hlam0_pos, hb₀1, hlam₀_gt, hlo₀, hhi₀, hwb_cuf, hwb_col, h72m⟩ => ?_
  refine OTriTail.of_wordFact (φ := G.edges = Finset.range cCfg.m)
    (fun ρ ds => by
      have h1 : WordFact w (coloringDS w cH cCfg G χ₀ ds₀) (G.edges = Finset.range cCfg.m) :=
        WordFact.coloringDS.mono fun h => h.2.2.2.1
      exact (((((h1.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _)
    fun hG_edges => ?_
  have hm'_pos : 1 ≤ cCfg.m := by
    have hsub : G.uncolored χ₀ ⊆ G.edges := Finset.filter_subset _ _
    have := Finset.card_le_card hsub
    rw [hG_edges, Finset.card_range] at this; omega
  have h1_lt_w : 1 < 2 ^ w := by omega
  set m' := cCfg.m
  set ρ₀ := argRegs [cH, uH, m', Δ, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol]
  set F_all := Assn.free vScrCuf (cufCfg.vertScratchSize cCfg.n) *
    Assn.free eScrCuf (cufCfg.edgeScratchSize m') *
    Assn.free vScrCol (colCfg.vertScratchSize cCfg.n) *
    Assn.free eScrCol (colCfg.edgeScratchSize m')
  have hF_zero : Assn.ZeroCredit F_all := zeroCredit_free_quad _ _ _ _ _ _ _ _
  -- Loop invariant indexed by geometric bucket `b` (`b = 0` ⇒ `lam ≤ lam0`; `1 ≤ b` ⇒ bucket `b`)
  set Inv : ℕ → Regs → DictState → Assn := fun b ρ ds =>
    ⨆ (χ : ℕ → Option ℕ) (idMap : ℕ → Option (UComponent ℕ ℕ)),
      ⌜ρ = Function.update ρ₀ 9 (G.uncolored χ).card ∧
        (b = 0 → (G.uncolored χ).card ≤ lam0 ∧ G.IsPartialColoring cCfg.κ χ ∧ idMap = fun _ => none) ∧
        (1 ≤ b → lam0 < (G.uncolored χ).card ∧
          (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) < ((G.uncolored χ).card : ℝ) ∧
          ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b) ∧
        Tag2EmptyIfMulti mode ds⌝ *
      coloringDS w cH cCfg G χ ds *
      uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
      F_all
  set Q_loopN : Regs → DictState → Assn := fun _ ds =>
    ⨆ (χ' : ℕ → Option ℕ),
      ⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds⌝ *
      coloringDS w cH cCfg G χ' ds *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds *
      F_all
  set Q_loop : Outcome → Regs → DictState → Assn := oOutcomePost Q_loopN fun _ _ _ => ⊥
  set Q_final : Outcome → Regs → DictState → Assn := fun o _ ds' =>
    ⨆ (cH' : ℕ) (uH' : ℕ) (vScrCuf' : ℕ) (eScrCuf' : ℕ) (vScrCol' : ℕ) (eScrCol' : ℕ)
      (χ' : ℕ → Option ℕ),
      ⌜args = [cH', uH', m', Δ, lam0, vScrCuf', eScrCuf', vScrCol', eScrCol'] ∧
        o.value = 0 ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w cH' cCfg G χ' ds' *
      uCompDS w uH' cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf' (cufCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCuf' (cufCfg.edgeScratchSize m') *
      Assn.free vScrCol' (colCfg.vertScratchSize cCfg.n) *
      Assn.free eScrCol' (colCfg.edgeScratchSize m')
  -- Step 1: Deterministic init `lam := fCountUncol(cH, m')`
  set C_init := 60 * m' + 45
  have hInv_zero : ∀ o ρ ds, Assn.ZeroCredit ((oOutcomePost (Inv b₀) fun _ _ _ => ⊥) o ρ ds) := by
    intro o ρ ds
    cases o with
    | returned _ => exact fun _ _ h => False.elim h
    | normal =>
      refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
      exact Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (zeroCredit_coloringDS _ _ _ _ _ _))
          (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
        hF_zero
  have hs_init : OTri O w p
      (fun ρ ds => $ (C_init : ℤ) * (⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
        coloringDS w cH cCfg G χ₀ ds₀ * uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all))
      (.call 9 fCountUncol [.reg 0, .reg 2])
      (oOutcomePost (Inv b₀) fun _ _ _ => ⊥) := by
    have hsub := OTri.call (O := O) (w := w) (p := p) (r := 9) (f := fCountUncol)
      (args := [.reg 0, .reg 2])
      (x := (cCfg, G, χ₀, ds₀)) (vs := [cH, m'])
      (ρ := ρ₀) (ds := ds₀) (c := 3)
      (F := uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all) hCnt ?_
    · refine hsub.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
      · have hcomm : $ (C_init : ℤ) * (⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
            coloringDS w cH cCfg G χ₀ ds₀ * uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all) =
            ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * ($ (C_init : ℤ) *
              (coloringDS w cH cCfg G χ₀ ds₀ * uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all)) := by
          ac_rfl
        rw [hcomm]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
        have hcr : (C_init : ℤ) = (3 : ℤ) + ((60 * m' + 30 : ℕ) : ℤ) + 12 := by
          simp only [C_init]; omega
        rw [hcr, Assn.credits_add, Assn.credits_add]
        have h12 : $ (12 : ℤ) ≤ Assn.gc := fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := h; show (0 : ℤ) ≤ 12; omega
        have hle : coloringDS w cH cCfg G χ₀ ds₀ ≤
            (extendCountUncolSpec w).pre (cCfg, G, χ₀, ds₀) [cH, m'] := by
          dsimp only [extendCountUncolSpec]
          exact Assn.le_iSup_of cH (Assn.le_pure_mul rfl le_rfl)
        simp only [Spec.toOSpec, Spec.withCost]
        calc ($ (3 : ℤ) * $ ((60 * m' + 30 : ℕ) : ℤ) * $ (12 : ℤ)) *
              (coloringDS w cH cCfg G χ₀ ds₀ *
                uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all)
            = $ (3 : ℤ) * (($ ((60 * m' + 30 : ℕ) : ℤ) * coloringDS w cH cCfg G χ₀ ds₀) *
                (uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all)) * $ (12 : ℤ) := by ac_rfl
          _ ≤ (⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (3 : ℤ) *
                (($ ((60 * m' + 30 : ℕ) : ℤ) *
                  (extendCountUncolSpec w).pre (cCfg, G, χ₀, ds₀) [cH, m']) *
                  (uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ * F_all))) * Assn.gc :=
              Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
                  (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)) h12
          _ = _ := by ac_rfl
      · refine Assn.iSup_le_iff'.mpr fun v => ?_
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
        subst ho
        have h0 : ($ (3 - ((argsSize [.reg 0, .reg 2] : ℤ) + 1))) = (1 : Assn) := by
          simp [argsSize, Expr.size]
        rw [h0, one_mul]
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [Spec.toOSpec, Spec.withCost, extendCountUncolSpec, oOutcomePost, Inv,
          mul_assoc, Assn.iSup_mul]
        refine Assn.pure_mul_le.mpr fun hds => ?_
        subst hds
        refine Assn.iSup_le_iff'.mpr fun cH' => ?_
        refine Assn.pure_mul_le.mpr fun ⟨heq, hv⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, _⟩ := heq
        subst hv
        refine Assn.le_iSup_of χ₀ (Assn.le_iSup_of idMap₀ ?_)
        refine Assn.le_pure_mul ⟨hρ, fun h0 => absurd h0 (by omega),
          fun _ => ⟨hlam₀_gt, hlo₀, hhi₀⟩, htag2_0⟩ (le_of_eq (by ac_rfl))
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) EvalsArgsO.nil)
  -- Step 2: `while lam0 < lam { lam := fIter(...) }` via `OTriTail.union_loop`
  set α_step : ℕ → ℝ := fun b => extendIterAlpha cufCfg colCfg m' Δ lam0 b
  set β_step : ℕ → ℝ := fun b => extendIterBeta colCfg lam0 b
  have hα_pos : ∀ b, 1 ≤ b → 0 < α_step b := fun b _ => by
    unfold α_step extendIterAlpha extendIterDetSlope
    have hcu : (1 : ℝ) ≤ (colCfg.constUf : ℝ) := by exact_mod_cast colCfg.hConstUf
    have hm1 : (1 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_pos
    have hgam : 0 ≤ extendGamma D_dec ^ b := pow_nonneg (lt_trans zero_lt_one (extendGamma_gt_one hD)).le _
    have hterm2 : 0 ≤ (cufCfg.constCuf : ℝ) * (Δ : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) := by
      positivity
    have hterm3 : 0 ≤ (2 * (cufCfg.constCuf : ℝ) + ((2000 : ℕ) : ℝ) - 10) * (m' : ℝ) := by
      have : (0 : ℝ) ≤ 2 * (cufCfg.constCuf : ℝ) + ((2000 : ℕ) : ℝ) - 10 := by
        have : (0 : ℝ) ≤ (cufCfg.constCuf : ℝ) := Nat.cast_nonneg _
        norm_num; linarith
      exact mul_nonneg this (Nat.cast_nonneg _)
    nlinarith
  have hloop_raw := OTriTail.union_loop (O := O) (w := w) (p := p)
    (e := .bin .lt (.reg 4) (.reg 9))
    (body := .call 9 fIter [.reg 0, .reg 1, .reg 2, .reg 3, .reg 9, .reg 5, .reg 6, .reg 7, .reg 8])
    Inv (Q := Q_loop) (α := α_step) (β := β_step) hα_pos ?_
  · -- Rescale `δ' = (c_sc - 1) + c_sc * δ` to turn `union_loop` into `OTriTail` with `β = lam0 / 200`
    set α_loop : ℝ := (c_sc : ℝ) * ((4 : ℝ) + ∑ b ∈ Finset.Icc 1 b₀, ((4 : ℝ) + α_step b))
    have hα_loop_pos : 0 < α_loop := by
      have hcR : (0 : ℝ) < (c_sc : ℝ) := by exact_mod_cast hc_pos
      have hsum_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 b₀, ((4 : ℝ) + α_step b) :=
        Finset.sum_nonneg fun i hi => by have := hα_pos i (Finset.mem_Icc.mp hi).1; linarith
      unfold α_loop; nlinarith
    have hs_loop : OTriTail O w p (Inv b₀)
        (.loop (.bin .lt (.reg 4) (.reg 9))
          (.call 9 fIter [.reg 0, .reg 1, .reg 2, .reg 3, .reg 9, .reg 5, .reg 6, .reg 7, .reg 8]))
        Q_loop α_loop ((lam0 : ℝ) / 200) := by
      intro st ds h hf c hc hPre_st hd hin hok hw δ hδ
      set δ' : ℝ := ((c_sc - 1 : ℕ) : ℝ) + (c_sc : ℝ) * δ
      have hδ' : 0 < δ' := by
        have hcR : (1 : ℝ) ≤ (c_sc : ℝ) := by exact_mod_cast hc_pos
        have hsub_nn : (0 : ℝ) ≤ ((c_sc - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        unfold δ'; nlinarith
      have hthresh : (1 + δ) * α_loop =
          (1 + δ') * (((Expr.bin .lt (.reg 4) (.reg 9)).size + 1 : ℕ) +
            ∑ b ∈ Finset.Icc 1 b₀,
              (((Expr.bin .lt (.reg 4) (.reg 9)).size + 1 : ℕ) + α_step b)) := by
        have hsz : (((Expr.bin .lt (.reg 4) (.reg 9)).size + 1 : ℕ) : ℝ) = 4 := by
          simp [Expr.size]
        have h1d' : 1 + δ' = (c_sc : ℝ) * (1 + δ) := by
          unfold δ'
          rw [Nat.cast_sub hc_pos, Nat.cast_one]
          ring
        rw [hsz, h1d']
        unfold α_loop; ring
      rw [hthresh]
      calc coins {ω | ENNReal.ofReal
              ((1 + δ') * (((Expr.bin .lt (.reg 4) (.reg 9)).size + 1 : ℕ) +
                ∑ b ∈ Finset.Icc 1 b₀,
                  (((Expr.bin .lt (.reg 4) (.reg 9)).size + 1 : ℕ) + α_step b))) ≤
              costOfO O w p _ Q_loop st ds hf ω}
          ≤ ∑ b ∈ Finset.Icc 1 b₀, ENNReal.ofReal (Real.exp (-δ' * β_step b)) :=
            hloop_raw b₀ st ds h hf c hc hPre_st hd hin hok hw δ' hδ'
        _ ≤ ENNReal.ofReal (Real.exp (-δ * ((lam0 : ℝ) / 200))) :=
            sum_bucket_exp_le hD hlam0_pos hδ b₀
    -- Step 3: Deterministic return `return 0`
    have hQ_final_zero : ∀ o ρ ds, Assn.ZeroCredit (Q_final o ρ ds) := by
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
    have hs_ret : OTri O w p (fun ρ ds => $ (2 : ℤ) * Q_loop .normal ρ ds)
        (.ret (.const 0)) Q_final := by
      simp only [Q_loop, oOutcomePost, Q_loopN]
      refine OTri.mono_pre (P := fun ρ ds =>
        ⨆ (χ' : ℕ → Option ℕ),
          $ (2 : ℤ) * (⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
            Tag2EmptyIfMulti mode ds⌝ *
            coloringDS w cH cCfg G χ' ds *
            uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds * F_all)) ?_ (fun ρ ds => by
        simp only [Assn.mul_iSup]; exact le_rfl)
      refine OTri.exists_pre fun χ' => OTri.of_regs fun ρ₁ _ => OTri.of_oracle fun ds₁ => ?_
      have hret := OTri.ret (O := O) (w := w) (p := p) (e := .const 0) (v := 0) (ρ := ρ₁)
        (ds := ds₁) (c := 2)
        (H := ⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
          Tag2EmptyIfMulti mode ds₁⌝ *
          coloringDS w cH cCfg G χ' ds₁ *
          uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₁ * F_all)
        (EvalsToO.const (by omega))
      refine hret.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
      · refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => ?_
        subst hds; subst hρ
        exact Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl
      · cases o with
        | normal =>
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
        | returned u =>
          simp only [Expr.size]
          rw [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨hu, _, hds_eq⟩ => ?_
          have hu' : u = 0 := by simpa using hu
          subst hu'; subst hds_eq
          have h0 : ($ (2 - ((1 : ℕ) + 1 : ℤ))) = (1 : Assn) := by simp
          rw [h0, one_mul]
          refine le_trans ?_ (Assn.le_mul_gc _)
          simp only [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨hp', hl', ht2'⟩ => ?_
          refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrCuf
            (Assn.le_iSup_of eScrCuf (Assn.le_iSup_of vScrCol
              (Assn.le_iSup_of eScrCol (Assn.le_iSup_of χ' ?_))))))
          simp only [F_all, mul_assoc]
          exact Assn.le_pure_mul ⟨hargs_eq, rfl, hp', hl', ht2'⟩ le_rfl
    -- Assemble `extendToLoopProg`
    have h23 := OTriTail.seq_det_right hα_loop_pos hs_loop hs_ret hQ_final_zero (fun _ _ _ => bot_le)
    have h123 := OTriTail.seq_det_left (by positivity) hs_init hInv_zero h23 (fun _ _ _ => bot_le)
    refine h123.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
    · rw [hargs_eq]
      exact (le_of_eq (by simp only [F_all, ρ₀]; ac_rfl)).trans (Assn.le_mul_gc _)
    · unfold extendLoopAlpha α_loop C_init
      push_cast
      linarith
  · -- Verify loop-invariant step `hI` for `OTriTail.union_loop`
    intro b ρ ds
    refine ⟨if b = 0 then 0 else 1, ?_, ?_, ?_⟩
    · -- Guard evaluation: `lam0 < lam` evaluates to `0` when `b = 0` and `1` when `1 ≤ b`
      intro st h c hρ hH hok hin
      obtain ⟨h₁, _, _, _, _, _, _, hInv, _⟩ := hH
      obtain ⟨χ, h1⟩ := (Assn.iSup_apply _ _ _).mp hInv
      obtain ⟨idMap, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
      simp only [mul_assoc] at h2
      obtain ⟨⟨hρ_upd, hb0, hb1, _⟩, _⟩ := Assn.pure_mul_apply.mp h2
      have h4 : st.regs 4 = lam0 := by rw [hρ, hρ_upd]; simp [ρ₀, argRegs]
      have h9 : st.regs 9 = (G.uncolored χ).card := by rw [hρ, hρ_upd]; simp
      simp only [Expr.evalOut, h4, h9, BinOp.eval]
      by_cases hb : b = 0
      · have hle := (hb0 hb).1
        have hnot : ¬ (lam0 < (G.uncolored χ).card) := by omega
        simp [hb, hnot, show 0 < 2 ^ w by omega]
      · have hgt := (hb1 (by omega)).1
        simp [hb, hgt, h1_lt_w]
    · -- Exit branch (`v = 0`, i.e., `b = 0`)
      intro hv0
      have hb0 : b = 0 := by by_contra hne; simp [hne] at hv0
      subst hb0
      refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [Inv, Q_loop, oOutcomePost, Q_loopN]
      refine Assn.iSup_le_iff'.mpr fun χ => Assn.iSup_le_iff'.mpr fun idMap => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨_, h0, _, htag2_e⟩ => ?_
      obtain ⟨hle, hpart, hid⟩ := h0 trivial
      subst hid
      refine Assn.le_iSup_of χ ?_
      exact Assn.le_pure_mul ⟨hpart, hle, htag2_e⟩ le_rfl
    · -- Loop body (`v ≠ 0`, i.e., `1 ≤ b`): call `fIter` and step into bucket `j < b`
      intro hvne
      have hb_ne0 : b ≠ 0 := by intro h0; subst h0; exact hvne rfl
      refine ⟨hb_ne0, ?_⟩
      simp only [Inv, Assn.mul_iSup]
      refine OTriTail.exists_pre fun χ => OTriTail.exists_pre fun idMap => ?_
      refine OTriTail.mono_pre (P := fun ρ' ds' =>
        ⌜ρ = Function.update ρ₀ 9 (G.uncolored χ).card ∧
          (1 ≤ b → lam0 < (G.uncolored χ).card ∧
            (lam0 : ℝ) * extendGamma D_dec ^ (b - 1) < ((G.uncolored χ).card : ℝ) ∧
            ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b) ∧
          Tag2EmptyIfMulti mode ds⌝ *
        (⌜ρ' = ρ ∧ ds' = ds⌝ *
          coloringDS w cH cCfg G χ ds * uCompDS w uH cCfg uCfg G χ ∅ idMap ds * F_all))
        ?_ (fun ρ' ds' => by
          simp only [mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨hρ', hds'⟩ =>
            Assn.pure_mul_le.mpr fun ⟨hρ_upd, _, hb1_spec, ht2⟩ => ?_
          subst hρ'; subst hds'
          exact Assn.le_pure_mul ⟨hρ_upd, hb1_spec, ht2⟩ (Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl))
      refine OTriTail.pure_pre fun ⟨hρ_upd, hb1_spec, htag2_cur⟩ => ?_
      obtain ⟨hlam_gt, hlo_b, hhi_b⟩ := hb1_spec (by omega)
      set ρ_cur := Function.update ρ₀ 9 (G.uncolored χ).card
      have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fIter) (r := 9)
        (es := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 9, .reg 5, .reg 6, .reg 7, .reg 8])
        (x := (cCfg, uCfg, G, χ, idMap, Δ, μ, lam0, b))
        (vs := [cH, uH, m', Δ, (G.uncolored χ).card, vScrCuf, eScrCuf, vScrCol, eScrCol])
        (ρ := ρ_cur) (ds := ds) (F := 1) hIter (fun _ _ h => h.2) ?_
      · refine hcall.conseq (fun ρ' ds' => ?_) (fun o ρ' ds' => ?_) ?_ le_rfl
        · refine le_trans ?_ (Assn.le_mul_gc _)
          simp only [mul_one, mul_assoc]
          refine Assn.pure_mul_le.mpr fun ⟨hρ', hds'⟩ => ?_
          refine Assn.le_pure_mul ⟨hρ'.trans hρ_upd, hds'⟩ ?_
          dsimp only [extendToIterOSpec]
          refine Assn.le_iSup_of cH (Assn.le_iSup_of uH (Assn.le_iSup_of vScrCuf
            (Assn.le_iSup_of eScrCuf (Assn.le_iSup_of vScrCol
              (Assn.le_iSup_of eScrCol ?_)))))
          simp only [F_all, mul_assoc]
          exact Assn.le_pure_mul ⟨rfl, hmode, hOk, htag2_cur, hlam0_pos, by omega,
            hlam_gt, hlo_b, hhi_b, hwb_cuf, hwb_col, h72m⟩ le_rfl
        · refine Assn.iSup_le_iff'.mpr fun v9' => Assn.pure_mul_le.mpr fun ⟨ho, hρ'⟩ => ?_
          subst ho
          refine le_trans ?_ (Assn.le_mul_gc _)
          simp only [extendToIterOSpec, oOutcomePost, mul_one, mul_assoc]
          refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' =>
            Assn.iSup_le_iff'.mpr fun vScrCuf' => Assn.iSup_le_iff'.mpr fun eScrCuf' =>
            Assn.iSup_le_iff'.mpr fun vScrCol' => Assn.iSup_le_iff'.mpr fun eScrCol' =>
            Assn.iSup_le_iff'.mpr fun χ' => ?_
          refine Assn.pure_mul_le.mpr fun ⟨heq, hv9_eq, hpart', hdec', htag2_next⟩ => ?_
          simp only [List.cons.injEq, and_true] at heq
          obtain ⟨rfl, rfl, _, _, _, rfl, rfl, rfl, rfl⟩ := heq
          subst hv9_eq
          obtain ⟨j, hj_lt, hj0, hj1⟩ := step_bucket_drop hD (by omega : 1 ≤ b) hhi_b hdec'
          refine Assn.le_iSup_of j (Assn.le_iSup_of χ' (Assn.le_iSup_of (fun _ => none)
            (Assn.le_pure_mul hj_lt ?_)))
          have hρ_clean : ρ' = Function.update ρ₀ 9 (G.uncolored χ').card := by
            rw [hρ']; simp [ρ_cur, Function.update_idem]
          simp only [F_all, mul_assoc]
          exact Assn.le_pure_mul ⟨hρ_clean, fun h0 => ⟨hj0 h0, hpart', trivial⟩, hj1,
            htag2_next⟩ le_rfl
        · simp only [α_step, argsSize, Expr.size]; norm_num; exact le_rfl
      · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
          (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_cur, ρ₀, argRegs]))
            EvalsArgsO.nil))))))))

end Vizing.ExtendProg
