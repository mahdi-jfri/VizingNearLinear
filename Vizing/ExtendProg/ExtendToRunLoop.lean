module

public import Vizing.ExtendProg.ExtendToLoop
public import Vizing.ExtendProg.SetupTeardown
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scratch-block layout and `extendToRunLoop` wrapper for `Extend-To`

Provides:
* `OTriTail.assign_seq`: prefixing a register assignment onto an `OTriTail` triple.
* `free_split_vert_all`, `free_split_edge_all`, `free_merge_setupEdge`: exact scratch-region
  splitting and re-merging identities for `ExtendToProgCfg`.
* `extendLoopAlpha_pos`: positivity of `extendLoopAlpha`.
* `extendToRunLoop` and `extendToRunLoop_omeetsTail`: computes the sub-pointers
  `(cH, uH, vScrCuf, vScrCol, eScrCuf, eScrCol)` from `(vScrP, eScrP)` and invokes
  `extendToLoopProg`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-! ### 1. Scratch-block splitting helpers, `OTriTail.assign_seq`, and `extendLoopAlpha_pos` -/

theorem OTriTail.assign_seq {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {r : ℕ} {e : Expr} {t : Stmt} {v : ℕ} {ρ : Regs} {ds : σ} {H : Assn}
    {Q : Outcome → Regs → σ → Assn} {α β : ℝ} (hα : 0 < α) (hH : Assn.ZeroCredit H)
    (he : EvalsToO O.isPriv w ρ H e v)
    (ht : OTriTail O w p (fun ρ' ds' => ⌜ρ' = Function.update ρ r v ∧ ds' = ds⌝ * H) t Q α β) :
    OTriTail O w p (fun ρ' ds' => ⌜ρ' = ρ ∧ ds' = ds⌝ * H) (.seq (.assign r e) t) Q
      (α + (e.size + 2 : ℕ)) β := by
  set R : Outcome → Regs → σ → Assn :=
    oOutcomePost (fun ρ' ds' => ⌜ρ' = Function.update ρ r v ∧ ds' = ds⌝ * H) fun _ _ _ => ⊥
  have hR_zero : ∀ o ρ' ds', Assn.ZeroCredit (R o ρ' ds') := by
    intro o ρ' ds'
    cases o with
    | returned _ => exact fun _ _ h => False.elim h
    | normal => exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _) hH
  have hassign : OTri O w p
      (fun ρ' ds' => $ ((e.size + 1 : ℕ) : ℤ) * (⌜ρ' = ρ ∧ ds' = ds⌝ * H)) (.assign r e) R := by
    refine (OTri.assign (O := O) (w := w) (p := p) (c := ((e.size + 1 : ℕ) : ℤ)) he).conseq
      (fun ρ' ds' => (le_of_eq (by ac_rfl)).trans (Assn.le_mul_gc _))
      (fun o ρ' ds' => ?_)
    cases o with
    | returned _ =>
      rw [mul_assoc]
      exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
    | normal =>
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨_, hρ', hds'⟩ => ?_
      have h0 : ($ (((e.size + 1 : ℕ) : ℤ) - ((e.size : ℤ) + 1))) = (1 : Assn) := by
        have : (((e.size + 1 : ℕ) : ℤ) - ((e.size : ℤ) + 1)) = 0 := by omega
        rw [this]; exact Assn.credits_zero
      rw [h0, one_mul]
      exact (Assn.le_pure_mul ⟨hρ', hds'⟩ le_rfl).trans (Assn.le_mul_gc _)
  have hseq := OTriTail.seq_det_left (C := e.size + 1) hα hassign hR_zero ht (fun _ _ _ => bot_le)
  exact hseq.mono_bound (by push_cast; linarith) le_rfl

theorem free_split_vert_all (cfg : ExtendToProgCfg) (vScrP n : ℕ) :
    Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize n) =
      Assn.free vScrP (3 * n) *
      Assn.free (vScrP + 3 * n) (cfg.cuf.vertScratchSize n) *
      Assn.free (vScrP + 3 * n + cfg.cuf.vertScratchSize n) (cfg.col.vertScratchSize n) *
      Assn.free (vScrP + 3 * n + cfg.cuf.vertScratchSize n + cfg.col.vertScratchSize n) n := by
  have hlen : cfg.toExtendToCfg.vertScratchSize n =
      3 * n + (cfg.cuf.vertScratchSize n + (cfg.col.vertScratchSize n + n)) := by
    simp only [ExtendToProgCfg.toExtendToCfg, ExtendToProgCfg.toExtendToGenCfg,
      ExtendToGenCfg.toExtendToCfg,
      ExtendToCfg.vertScratchSize, ConstructUFansProgCfg.vertScratchSize,
      ColorUFansProgCfg.vertScratchSize]
    ring
  rw [hlen, Assn.free_add', Assn.free_add', Assn.free_add']
  ac_rfl

theorem free_split_edge_all (cfg : ExtendToProgCfg) {m' κ : ℕ} (hκ2m : κ ≤ 2 * m') (eScrP : ℕ) :
    Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m') =
      Assn.free eScrP (setupEdgeWords m' κ) *
      Assn.free (eScrP + setupEdgeWords m' κ) (cfg.cuf.edgeScratchSize m') *
      Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m')
        (cfg.col.edgeScratchSize m') *
      Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m' +
        cfg.col.edgeScratchSize m') (6 * (2 * m' - κ) + 7) := by
  have hsetup_eq : setupEdgeWords m' κ = 54 * m' + 6 * κ + 47 := by
    unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega
  have hlen : cfg.toExtendToCfg.edgeScratchSize m' =
      setupEdgeWords m' κ + (cfg.cuf.edgeScratchSize m' +
        (cfg.col.edgeScratchSize m' + (6 * (2 * m' - κ) + 7))) := by
    simp only [ExtendToProgCfg.toExtendToCfg, ExtendToProgCfg.toExtendToGenCfg,
      ExtendToGenCfg.toExtendToCfg,
      ExtendToCfg.edgeScratchSize, ConstructUFansProgCfg.edgeScratchSize,
      ColorUFansProgCfg.edgeScratchSize, hsetup_eq]
    have hmul : (66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope) * m' =
        66 * m' + cfg.cuf.scratchSlope * m' + cfg.col.scratchSlope * m' := by ring
    omega
  rw [hlen, Assn.free_add', Assn.free_add', Assn.free_add']
  ac_rfl

theorem free_merge_setupEdge (eScrP m' κ : ℕ) :
    Assn.free eScrP (ds9TotalWords m' κ) *
      Assn.free (eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ) (κ + 4 * m') =
      Assn.free eScrP (setupEdgeWords m' κ) := by
  have ha : eScrP + coloringScratchWords m' κ + ucompScratchWords m' κ =
      eScrP + ds9TotalWords m' κ := by unfold ds9TotalWords; omega
  have hl : setupEdgeWords m' κ = ds9TotalWords m' κ + (κ + 4 * m') := by
    unfold setupEdgeWords; omega
  rw [ha, hl, Assn.free_add' eScrP (ds9TotalWords m' κ) (κ + 4 * m')]

theorem extendLoopAlpha_pos (cufCfg : ConstructUFansProgCfg) (colCfg : ColorUFansProgCfg)
    (m' Δ lam0 b₀ : ℕ) :
    0 < extendLoopAlpha cufCfg colCfg m' Δ lam0 b₀ := by
  have hD : 2 ≤ 18 * colCfg.colorDenom := by have := colCfg.hColorDenom; omega
  unfold extendLoopAlpha
  have hc_pos : (0 : ℝ) < (extendToScaleConst (18 * colCfg.colorDenom) : ℝ) := by
    unfold extendToScaleConst extendToScaleConstGen; positivity
  have hsum_nn : 0 ≤ ∑ b ∈ Finset.Icc 1 b₀,
      ((4 : ℝ) + extendIterAlpha cufCfg colCfg m' Δ lam0 b) :=
    Finset.sum_nonneg fun b _ => by
      unfold extendIterAlpha extendIterDetSlope
      have hgam : 0 ≤ extendGamma (18 * colCfg.colorDenom) ^ b :=
        pow_nonneg (lt_trans zero_lt_one (extendGamma_gt_one hD)).le _
      have ht1 : 0 ≤ 2 * ((colCfg.constUf : ℝ) * (m' : ℝ)) := by positivity
      have ht2 : 0 ≤ (cufCfg.constCuf : ℝ) * (Δ : ℝ) *
          ((lam0 : ℝ) * extendGamma (18 * colCfg.colorDenom) ^ b) := by positivity
      have ht3 : 0 ≤ (2 * (cufCfg.constCuf : ℝ) + ((2000 : ℕ) : ℝ) - 10) * (m' : ℝ) := by
        have : (0 : ℝ) ≤ 2 * (cufCfg.constCuf : ℝ) + ((2000 : ℕ) : ℝ) - 10 := by
          have : (0 : ℝ) ≤ (cufCfg.constCuf : ℝ) := Nat.cast_nonneg _
          norm_num; linarith
        exact mul_nonneg this (Nat.cast_nonneg _)
      linarith
  have h60 : (0 : ℝ) < 60 * (m' : ℝ) + 60 := by positivity
  nlinarith

/-! ### 2. `extendToRunLoop`: pointer arithmetic + `extendToLoopProg` -/

/-- Compute the sub-pointers `(cH, uH, vScrCuf, vScrCol, eScrCuf, eScrCol)` from `(vScrP, eScrP)`
and invoke `extendToLoopProg`. Shared verbatim between simple and multigraph `Extend-To`. -/
wram_def extendToRunLoop (cufVertArr cufSlope cufConst fLoop : ℕ)
    (n, m', κ, ΔH, lam0, vScrP, eScrP) {
  cH := eScrP
  uH := cH + 22 * m' + 4 * κ + 26
  vScrCuf := vScrP + 3 * n
  vScrCol := vScrCuf + cufVertArr * n
  eScrCuf := eScrP + 54 * m' + 6 * κ + 47
  eScrCol := eScrCuf + cufSlope * m' + cufConst
  dummy := fLoop(cH, uH, m', ΔH, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol)
  return 0
}

/-- Specification of `extendToRunLoop` (mode-parametric for simple graphs and multigraphs). -/
def extendToRunLoopOSpec (mode : PaletteMode) (cfg : ExtendToProgCfg) (w : ℕ) :
    OSpec DictState (ColoringCfg × UCompCfg × EdgeGraph ℕ ℕ × (ℕ → Option ℕ) ×
      (ℕ → Option (UComponent ℕ ℕ)) × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) where
  pre := fun (cCfg, uCfg, G, χ, idMap, Δ, μ, lam0, b₀, vScrP, eScrP) args ds =>
    let D_dec := 18 * cfg.col.colorDenom
    let κ := cCfg.κ
    let uH := eScrP + coloringScratchWords cCfg.m κ
    let vScrCuf := vScrP + 3 * cCfg.n
    let vScrCol := vScrCuf + cfg.cuf.vertScratchSize cCfg.n
    let eScrCuf := eScrP + setupEdgeWords cCfg.m κ
    let eScrCol := eScrCuf + cfg.cuf.edgeScratchSize cCfg.m
    ⌜args = [cCfg.n, cCfg.m, κ, Δ, lam0, vScrP, eScrP] ∧
      cCfg.mode = mode ∧
      ExtendModeOk mode G cCfg.n cCfg.m κ Δ μ ∧
      Tag2EmptyIfMulti mode ds ∧
      1 ≤ cCfg.n ∧
      1 ≤ lam0 ∧
      1 ≤ b₀ ∧
      lam0 < (G.uncolored χ).card ∧
      (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) < ((G.uncolored χ).card : ℝ) ∧
      ((G.uncolored χ).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b₀ ∧
      cfg.cuf.wordBound cCfg.n cCfg.m < 2 ^ w ∧
      cfg.col.wordBound cCfg.n cCfg.m < 2 ^ w ∧
      4 * cCfg.n + 2 < 2 ^ w ∧
      72 * cCfg.m + 200 < 2 ^ w ∧
      vScrP + cfg.toExtendToCfg.vertScratchSize cCfg.n ≤ 2 ^ w ∧
      eScrP + cfg.toExtendToCfg.edgeScratchSize cCfg.m ≤ 2 ^ w⌝ *
    coloringDS w eScrP cCfg G χ ds *
    uCompDS w uH cCfg uCfg G χ ∅ idMap ds *
    Assn.free vScrCuf (cfg.cuf.vertScratchSize cCfg.n) *
    Assn.free eScrCuf (cfg.cuf.edgeScratchSize cCfg.m) *
    Assn.free vScrCol (cfg.col.vertScratchSize cCfg.n) *
    Assn.free eScrCol (cfg.col.edgeScratchSize cCfg.m)
  post := fun (cCfg, uCfg, G, _, _, Δ, _, lam0, _, vScrP, eScrP) args _ v ds' =>
    let κ := cCfg.κ
    let uH := eScrP + coloringScratchWords cCfg.m κ
    let vScrCuf := vScrP + 3 * cCfg.n
    let vScrCol := vScrCuf + cfg.cuf.vertScratchSize cCfg.n
    let eScrCuf := eScrP + setupEdgeWords cCfg.m κ
    let eScrCol := eScrCuf + cfg.cuf.edgeScratchSize cCfg.m
    ⨆ (χ' : ℕ → Option ℕ),
      ⌜args = [cCfg.n, cCfg.m, κ, Δ, lam0, vScrP, eScrP] ∧
        v = 0 ∧
        G.IsPartialColoring cCfg.κ χ' ∧
        (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w eScrP cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf (cfg.cuf.vertScratchSize cCfg.n) *
      Assn.free eScrCuf (cfg.cuf.edgeScratchSize cCfg.m) *
      Assn.free vScrCol (cfg.col.vertScratchSize cCfg.n) *
      Assn.free eScrCol (cfg.col.edgeScratchSize cCfg.m)

theorem extendToRunLoop_omeetsTail {mode : PaletteMode} {cfg : ExtendToProgCfg} {w : ℕ}
    {dp : RDictProcs} {p : Program} {f fLoop : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some
      (extendToRunLoop cfg.cuf.vertArrays cfg.cuf.scratchSlope cfg.cuf.scratchConst fLoop))
    (isPriv : ℕ → Bool)
    (hLoop : OMeetsTail (rdictOracle w dp isPriv) w p fLoop
      (extendToLoopOSpec mode cfg.cuf cfg.col w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b₀⟩ _ _ => extendLoopAlpha cfg.cuf cfg.col cCfg.m Δ lam0 b₀)
      (fun ⟨_, _, _, _, _, _, _, lam0, _⟩ _ _ => (lam0 : ℝ) / 200)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (extendToRunLoopOSpec mode cfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b₀, _, _⟩ _ _ =>
        extendLoopAlpha cfg.cuf cfg.col cCfg.m Δ lam0 b₀ + 70)
      (fun ⟨_, _, _, _, _, _, _, lam0, _, _, _⟩ _ _ => (lam0 : ℝ) / 200) := by
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp
    fun ⟨cCfg, uCfg, G, χ₀, idMap₀, Δ, μ, lam0, b₀, vScrP, eScrP⟩ args ds₀ => ?_
  dsimp only [extendToRunLoopOSpec]
  set D_dec := 18 * cfg.col.colorDenom
  set κ := cCfg.κ
  set m' := cCfg.m
  set n := cCfg.n
  set uH := eScrP + coloringScratchWords m' κ
  set vScrCuf := vScrP + 3 * n
  set vScrCol := vScrCuf + cfg.cuf.vertScratchSize n
  set eScrCuf := eScrP + setupEdgeWords m' κ
  set eScrCol := eScrCuf + cfg.cuf.edgeScratchSize m'
  set H0 : Assn :=
    coloringDS w eScrP cCfg G χ₀ ds₀ *
    uCompDS w uH cCfg uCfg G χ₀ ∅ idMap₀ ds₀ *
    Assn.free vScrCuf (cfg.cuf.vertScratchSize n) *
    Assn.free eScrCuf (cfg.cuf.edgeScratchSize m') *
    Assn.free vScrCol (cfg.col.vertScratchSize n) *
    Assn.free eScrCol (cfg.col.edgeScratchSize m')
  have hH0_zero : Assn.ZeroCredit H0 :=
    Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (zeroCredit_coloringDS _ _ _ _ _ _)
              (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⌜args = [n, m', κ, Δ, lam0, vScrP, eScrP] ∧
      cCfg.mode = mode ∧ ExtendModeOk mode G n m' κ Δ μ ∧
      Tag2EmptyIfMulti mode ds₀ ∧ 1 ≤ n ∧
      1 ≤ lam0 ∧ 1 ≤ b₀ ∧ lam0 < (G.uncolored χ₀).card ∧
      (lam0 : ℝ) * extendGamma D_dec ^ (b₀ - 1) < ((G.uncolored χ₀).card : ℝ) ∧
      ((G.uncolored χ₀).card : ℝ) ≤ (lam0 : ℝ) * extendGamma D_dec ^ b₀ ∧
      cfg.cuf.wordBound n m' < 2 ^ w ∧ cfg.col.wordBound n m' < 2 ^ w ∧
      4 * n + 2 < 2 ^ w ∧ 72 * m' + 200 < 2 ^ w ∧
      vScrP + cfg.toExtendToCfg.vertScratchSize n ≤ 2 ^ w ∧
      eScrP + cfg.toExtendToCfg.edgeScratchSize m' ≤ 2 ^ w⌝ *
    (⌜ρ = argRegs args ∧ ds = ds₀⌝ * H0)) ?_ (fun ρ ds => le_of_eq (by simp only [H0]; ac_rfl))
  refine OTriTail.pure_pre fun ⟨hargs_eq, hmode, hOk, htag2_0, hn1,
      hlam0_pos, hb₀1, hlam₀_gt, hlo₀, hhi₀, hwb_cuf, hwb_col, h4n, h72m, hv_fit, he_fit⟩ => ?_
  obtain ⟨hΔ3, hΔm, hκ1, _, hκ2m, _⟩ := hOk.bounds
  have hv_exp : vScrP + (4 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n ≤ 2 ^ w := hv_fit
  have hv_split : 4 * n + cfg.cuf.vertArrays * n + cfg.col.vertArrays * n =
      (4 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n := by ring
  have he_exp : eScrP + ((66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope) * m' +
      (54 + cfg.cuf.scratchConst + cfg.col.scratchConst)) ≤ 2 ^ w := he_fit
  have he_split : 66 * m' + cfg.cuf.scratchSlope * m' + cfg.col.scratchSlope * m' =
      (66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope) * m' := by ring
  have huH_eq : eScrP + 22 * m' + 4 * κ + 26 = uH := by
    unfold uH coloringScratchWords; omega
  have heScrCuf_eq : eScrP + 54 * m' + 6 * κ + 47 = eScrCuf := by
    unfold eScrCuf setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega
  have heScrCol_eq : eScrCuf + cfg.cuf.scratchSlope * m' + cfg.cuf.scratchConst = eScrCol := by
    unfold eScrCol ConstructUFansProgCfg.edgeScratchSize; omega
  have hvScrCol_eq : vScrCuf + cfg.cuf.vertArrays * n = vScrCol := rfl
  have hcufV_le : cfg.cuf.vertArrays ≤ cfg.cuf.vertArrays * n := Nat.le_mul_of_pos_right _ hn1
  have hcufS_le : cfg.cuf.scratchSlope ≤ cfg.cuf.scratchSlope * m' :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hloop_pos : 0 < extendLoopAlpha cfg.cuf cfg.col m' Δ lam0 b₀ :=
    extendLoopAlpha_pos cfg.cuf cfg.col m' Δ lam0 b₀
  set ρ₀ := argRegs [n, m', κ, Δ, lam0, vScrP, eScrP]
  set ρ₁ := Function.update ρ₀ 7 eScrP
  set ρ₂ := Function.update ρ₁ 8 uH
  set ρ₃ := Function.update ρ₂ 9 vScrCuf
  set ρ₄ := Function.update ρ₃ 10 vScrCol
  set ρ₅ := Function.update ρ₄ 11 eScrCuf
  set ρ₆ := Function.update ρ₅ 12 eScrCol
  set Q_fin : Outcome → Regs → DictState → Assn := fun o _ ds' =>
    ⨆ (χ' : ℕ → Option ℕ),
      ⌜args = [n, m', κ, Δ, lam0, vScrP, eScrP] ∧ o.value = 0 ∧
        G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds'⌝ *
      coloringDS w eScrP cCfg G χ' ds' *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds' *
      Assn.free vScrCuf (cfg.cuf.vertScratchSize n) *
      Assn.free eScrCuf (cfg.cuf.edgeScratchSize m') *
      Assn.free vScrCol (cfg.col.vertScratchSize n) *
      Assn.free eScrCol (cfg.col.edgeScratchSize m')
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q_fin o ρ ds) := by
    intro o ρ ds
    refine Assn.zeroCredit_iSup fun _ => ?_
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
  set R_midN : Regs → DictState → Assn := fun _ ds =>
    ⨆ (χ' : ℕ → Option ℕ),
      ⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds⌝ *
      coloringDS w eScrP cCfg G χ' ds *
      uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds *
      Assn.free vScrCuf (cfg.cuf.vertScratchSize n) *
      Assn.free eScrCuf (cfg.cuf.edgeScratchSize m') *
      Assn.free vScrCol (cfg.col.vertScratchSize n) *
      Assn.free eScrCol (cfg.col.edgeScratchSize m')
  set R_mid : Outcome → Regs → DictState → Assn := oOutcomePost R_midN fun _ _ _ => ⊥
  have hcall_loop : OTriTail O w p
      (fun ρ ds => ⌜ρ = ρ₆ ∧ ds = ds₀⌝ * H0)
      (.call 13 fLoop [.reg 7, .reg 8, .reg 1, .reg 3, .reg 4, .reg 9, .reg 11, .reg 10, .reg 12])
      R_mid (extendLoopAlpha cfg.cuf cfg.col m' Δ lam0 b₀ + 10) ((lam0 : ℝ) / 200) := by
    have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fLoop) (r := 13)
      (es := [.reg 7, .reg 8, .reg 1, .reg 3, .reg 4, .reg 9, .reg 11, .reg 10, .reg 12])
      (x := (cCfg, uCfg, G, χ₀, idMap₀, Δ, μ, lam0, b₀))
      (vs := [eScrP, uH, m', Δ, lam0, vScrCuf, eScrCuf, vScrCol, eScrCol])
      (ρ := ρ₆) (ds := ds₀) (F := 1) hLoop (fun _ _ h => h.2) ?_
    · refine hcall.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) ?_ le_rfl
      · refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_one]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.le_pure_mul ⟨hρ, hds⟩ ?_
        dsimp only [extendToLoopOSpec]
        refine Assn.le_iSup_of eScrP (Assn.le_iSup_of uH (Assn.le_iSup_of vScrCuf
          (Assn.le_iSup_of eScrCuf (Assn.le_iSup_of vScrCol (Assn.le_iSup_of eScrCol ?_)))))
        simp only [H0, mul_assoc]
        exact Assn.le_pure_mul ⟨rfl, hmode, hOk, htag2_0, hlam0_pos, hb₀1,
          hlam₀_gt, hlo₀, hhi₀, hwb_cuf, hwb_col, h72m⟩ le_rfl
      · refine Assn.iSup_le_iff'.mpr fun v => Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
        subst ho
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [extendToLoopOSpec, R_mid, oOutcomePost, R_midN, mul_one, mul_assoc]
        refine Assn.iSup_le_iff'.mpr fun cH' => Assn.iSup_le_iff'.mpr fun uH' =>
          Assn.iSup_le_iff'.mpr fun vScrCuf' => Assn.iSup_le_iff'.mpr fun eScrCuf' =>
          Assn.iSup_le_iff'.mpr fun vScrCol' => Assn.iSup_le_iff'.mpr fun eScrCol' =>
          Assn.iSup_le_iff'.mpr fun χ' => ?_
        refine Assn.pure_mul_le.mpr fun ⟨heq, _, hpart', hle', ht2'⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, rfl, _, _, _, rfl, rfl, rfl, rfl⟩ := heq
        refine Assn.le_iSup_of χ' ?_
        exact Assn.le_pure_mul ⟨hpart', hle', ht2'⟩ le_rfl
      · simp only [argsSize, Expr.size]; norm_num; exact le_rfl
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄, ρ₃]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆, ρ₅, ρ₄]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₆])) EvalsArgsO.nil))))))))
  have hs_ret : OTri O w p (fun ρ ds => $ (2 : ℤ) * R_mid .normal ρ ds) (.ret (.const 0)) Q_fin := by
    simp only [R_mid, oOutcomePost, R_midN]
    refine OTri.mono_pre (P := fun ρ ds =>
      ⨆ (χ' : ℕ → Option ℕ),
        $ (2 : ℤ) * (⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
          Tag2EmptyIfMulti mode ds⌝ *
          coloringDS w eScrP cCfg G χ' ds *
          uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds *
          Assn.free vScrCuf (cfg.cuf.vertScratchSize n) *
          Assn.free eScrCuf (cfg.cuf.edgeScratchSize m') *
          Assn.free vScrCol (cfg.col.vertScratchSize n) *
          Assn.free eScrCol (cfg.col.edgeScratchSize m'))) ?_ (fun ρ ds => by
      simp only [Assn.mul_iSup]; exact le_rfl)
    refine OTri.exists_pre fun χ' => OTri.of_regs fun ρa _ => OTri.of_oracle fun dsa => ?_
    have hret := OTri.ret (O := O) (w := w) (p := p) (e := .const 0) (v := 0) (ρ := ρa)
      (ds := dsa) (c := 2)
      (H := ⌜G.IsPartialColoring cCfg.κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode dsa⌝ *
        coloringDS w eScrP cCfg G χ' dsa *
        uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) dsa *
        Assn.free vScrCuf (cfg.cuf.vertScratchSize n) *
        Assn.free eScrCuf (cfg.cuf.edgeScratchSize m') *
        Assn.free vScrCol (cfg.col.vertScratchSize n) *
        Assn.free eScrCol (cfg.col.edgeScratchSize m'))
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
        exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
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
        refine Assn.le_iSup_of χ' ?_
        simp only [mul_assoc]
        exact Assn.le_pure_mul ⟨hargs_eq, rfl, hp', hl', ht2'⟩ le_rfl
  have ht6 := OTriTail.seq_det_right (by positivity) hcall_loop hs_ret hQ_zero (fun _ _ _ => bot_le)
  have ht5 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 12) (v := eScrCol)
    (e := .bin .add (.bin .add (.reg 11) (.bin .mul (.const cfg.cuf.scratchSlope) (.reg 1))) (.const cfg.cuf.scratchConst))
    (((EvalsToO.reg_eq (by simp [ρ₅])).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₅, ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)).add (EvalsToO.const (by omega)) (by omega) |>.congr_val heScrCol_eq) ht6
  have ht4 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 11) (v := eScrCuf)
    (e := .bin .add (.bin .add (.bin .add (.reg 6) (.bin .mul (.const 54) (.reg 1))) (.bin .mul (.const 6) (.reg 2))) (.const 47))
    ((((EvalsToO.reg_eq (by simp [ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs])).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₄, ρ₃, ρ₂, ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)).add (EvalsToO.const (by omega)) (by omega) |>.congr_val heScrCuf_eq) ht5
  have ht3 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 10) (v := vScrCol)
    (e := .bin .add (.reg 9) (.bin .mul (.const cfg.cuf.vertArrays) (.reg 0)))
    (((EvalsToO.reg_eq (by simp [ρ₃])).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₃, ρ₂, ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)) |>.congr_val hvScrCol_eq) ht4
  have ht2 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 9) (v := vScrCuf)
    (e := .bin .add (.reg 5) (.bin .mul (.const 3) (.reg 0)))
    ((EvalsToO.reg_eq (by simp [ρ₂, ρ₁, ρ₀, argRegs])).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₂, ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)) ht3
  have ht1 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 8) (v := uH)
    (e := .bin .add (.bin .add (.bin .add (.reg 7) (.bin .mul (.const 22) (.reg 1))) (.bin .mul (.const 4) (.reg 2))) (.const 26))
    ((((EvalsToO.reg_eq (by simp [ρ₁])).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)).add
      ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs])) (by omega))
      (by omega)).add (EvalsToO.const (by omega)) (by omega) |>.congr_val huH_eq) ht2
  have ht0 := OTriTail.assign_seq (by positivity) hH0_zero
    (r := 7) (v := eScrP) (e := .reg 6)
    (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) ht1
  refine ht0.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
  · rw [hargs_eq]; exact Assn.le_mul_gc _
  · simp only [Expr.size]; push_cast; linarith

end Vizing.ExtendProg
