module

public import Vizing.ExtendProg.ExtendToCore
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Top-level simple and multigraph `Extend-To` WordRAM programs (Lemmas 10.2 & A.9)

Wraps the shared mode-parametric core `extendCoreProg` (`Vizing/ExtendProg/ExtendToCore.lean`)
into the two top-level WordRAM procedures matching `Vizing/Sec10Prog/ExtendToSpec.lean` under
the static shared-dictionary invariant `dictCleanInv dictH K`:

1. **Simple-graph `Extend-To` (Lemma 10.2, `logn.tex:64-91`):**
   - `extendToProg`: 11-argument procedure
     `(eP, n, m, sP, m', ΔH, lam0, cP, vScrP, eScrP, dictH)` setting `κ := ΔH + 1`, `modeNat := 0`.
   - `extendToProg_lemma_10_2`: general `1 ≤ lam0 < lam` Lemma 10.2 exponential-tail theorem
     (`ExtendToGenMeetsTail`, `Vizing/Sec10Prog/WrapUpSpec.lean`).
   - `extendToProg_euler`: specializes to `ExtendToMeetsTail` (`Vizing/Sec10Prog/ExtendToSpec.lean`)
     at `lam0 = ceilDiv m' ΔH` via `ExtendToGenMeetsTail.toEulerExtendTo`.
2. **Multigraph `Extend-To` (Lemma A.9, `vizing-for-multi.tex:98-105`):**
   - `multiExtendToProg`: 12-argument procedure
     `(eP, n, m, sP, m', ΔH, μH, lam0, cP, vScrP, eScrP, dictH)` setting `κ := ΔH + μH`,
     `modeNat := 1`.
   - `multiExtendToProg_lemma_A_9`: general `1 ≤ lam0 < lam` Lemma A.9 exponential-tail theorem
     (`AppCProg.MultiExtendToGenMeetsTail`, `Vizing/AppCProg/Specs.lean`).
   - `multiExtendToProg_euler`: specializes to `MultiExtendToMeetsTail`
     (`Vizing/Sec10Prog/ExtendToSpec.lean`) at `lam0 = ceilDiv m' ΔH` via
     `AppCProg.MultiExtendToGenMeetsTail.toMultiEulerExtendTo`.
3. **Non-recursive modules:**
   - `extendCommonMod` (9 shared procedures), `extendSimpleTopMod` (6 simple procedures),
     `multiExtendTopMod` (6 multigraph procedures), `extendToMod` (15 procedures), and
     `multiExtendToMod` (15 procedures), all proved `NoRand`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset Real MeasureTheory
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-! ### 1. Top-level wrapper procedures (`extendToProg` and `multiExtendToProg`) -/

/-- Top-level 11-argument WordRAM program for simple-graph `Extend-To` (Lemma 10.2,
`logn.tex:64-91`): sets `κ := ΔH + 1` and invokes `extendCoreProg` in `.simple` mode. -/
wram_def extendToProg (fCore : ℕ)
    (eP, n, m, sP, m', ΔH, lam0, cP, vScrP, eScrP, dictH) {
  κ := ΔH + 1
  d := fCore(eP, n, m, sP, m', κ, 0, ΔH, lam0, cP, vScrP, eScrP, dictH)
  return 0
}

/-- Top-level 12-argument WordRAM program for multigraph `Extend-To` (Lemma A.9,
`vizing-for-multi.tex:98-105`): sets `κ := ΔH + μH` and invokes `extendCoreProg`
in `.multi` mode. -/
wram_def multiExtendToProg (fCore : ℕ)
    (eP, n, m, sP, m', ΔH, μH, lam0, cP, vScrP, eScrP, dictH) {
  κ := ΔH + μH
  d := fCore(eP, n, m, sP, m', κ, 1, ΔH, lam0, cP, vScrP, eScrP, dictH)
  return 0
}

/-! ### 2. Positivity and specialization helpers -/

private theorem two_mul_extendToT0_sub_30_pos (cfg : ExtendToProgCfg)
    {m' Δ lam lam0 : ℕ} (hm' : 3 ≤ m') (h0 : 1 ≤ lam0) (hlt : lam0 < lam) :
    0 < 2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' Δ lam lam0 - 30 := by
  have hL : 1 ≤ extendToMaxIters cfg.D_dec lam lam0 :=
    extendToMaxIters_pos cfg.two_le_D_dec h0 hlt
  have hL_R : (1 : ℝ) ≤ (extendToMaxIters cfg.D_dec lam lam0 : ℝ) := by exact_mod_cast hL
  have hm_R : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'
  have hcuf_R : (8000 : ℝ) ≤ (cfg.effConstCuf : ℝ) := by
    unfold ExtendToProgCfg.effConstCuf extendSetupDetSlope
    exact_mod_cast (by omega : 8000 ≤ extendToScaleConst cfg.D_dec *
      (cfg.cuf.constCuf + extendIterDetSlope) + 8000)
  unfold extendToT0 extendToT0Gen extendToDetBound
  have hnn1 : 0 ≤ (cfg.D_dec : ℝ) * (cfg.effConstCuf : ℝ) * (Δ : ℝ) * (lam : ℝ) := by positivity
  have hnn2 : 0 ≤ (extendToScaleConstGen 18 cfg.D_dec : ℝ) *
      (extendToMaxIters cfg.D_dec lam lam0 : ℝ) * ((cfg.col.constUf : ℝ) * (m' : ℝ)) := by
    positivity
  have h1a : (16000 : ℝ) ≤ (2 * (cfg.effConstCuf : ℝ) + 3) *
      (extendToMaxIters cfg.D_dec lam lam0 : ℝ) := by nlinarith
  have h1 : (48000 : ℝ) ≤ (2 * (cfg.effConstCuf : ℝ) + 3) *
      (extendToMaxIters cfg.D_dec lam lam0 : ℝ) * (m' : ℝ) := by nlinarith
  linarith

private theorem zeroCredit_topOut (cfg : ExtendToProgCfg) (x : ExtendToInput)
    (eP sP cP vScrP eScrP : ℕ) (col' : List ℕ) :
    Assn.ZeroCredit
      (Assn.list eP (edgeCells (toNatEdges x.es)) *
        Assn.list sP x.sub *
        Assn.list cP col' *
        Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
        Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)) :=
  Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _))
    (Assn.zeroCredit_list _ _)

/-! ### 3. Simple-graph Lemma 10.2 theorems (`extendToProg_lemma_10_2`, `extendToProg_euler`) -/

/-- **Lemma 10.2 (`logn.tex:64-91`) on `extendToProg`** (`ExtendToGenMeetsTail`,
`Vizing/Sec10Prog/WrapUpSpec.lean`):
`Pr[costOfO ≥ (1 + δ) · 2 T₀] ≤ exp(-δ · lam0 / 200)` under `rdictOracle w dp isPriv`,
preserving `dictCleanInv dictH K`. -/
theorem extendToProg_lemma_10_2 {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToProg fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeetsTail (rdictOracle w dp isPriv) w p fCore (extendCoreOSpec .simple cfg K w)
      (fun ⟨x, _, _, lam0⟩ _ _ =>
        2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf x.sub.length x.graph.maxDeg
          (x.graph.uncolored (colOfList x.es.length x.col)).card lam0 - 30)
      (fun ⟨_, _, _, lam0⟩ _ _ => (lam0 : ℝ) / 200)) :
    ExtendToGenMeetsTail cfg.toExtendToGenCfg K (rdictOracle w dp isPriv) w p f := by
  unfold ExtendToGenMeetsTail
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨x, lam0⟩ args ds₀ => ?_
  dsimp only [extendToGenOSpec]
  let H := x.graph
  let ΔH := H.maxDeg
  let κ := ΔH + 1
  let m' := x.sub.length
  let n := x.n
  let m := x.es.length
  let lamInit := (H.uncolored (colOfList m x.col)).card
  let Tcore : ℝ := 2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' ΔH lamInit lam0 - 30
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, n, m, sP, m', ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m' + cfg.toExtendToCfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧ (∀ e ∈ x.sub, e < m) ∧ x.col.length = m ∧ H.IsSimple ∧
        3 ≤ ΔH ∧ 1 ≤ lam0 ∧ H.IsPartialColoring κ (colOfList m x.col) ∧
        lam0 < lamInit ∧ cfg.toExtendToCfg.wordBound n m < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        Assn.list eP (edgeCells (toNatEdges x.es)) *
        Assn.list sP x.sub *
        Assn.list cP x.col *
        Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
        Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))) ?_
    (fun ρ ds => by
      simp only [Assn.mul_iSup]
      refine Assn.iSup_le_iff'.mpr fun eP => Assn.iSup_le_iff'.mpr fun sP =>
        Assn.iSup_le_iff'.mpr fun cP => Assn.iSup_le_iff'.mpr fun vScrP =>
        Assn.iSup_le_iff'.mpr fun eScrP => Assn.iSup_le_iff'.mpr fun dictH => ?_
      refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
      subst hds
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hfact =>
        Assn.le_pure_mul hfact (Assn.le_pure_mul ⟨hρ, trivial⟩ le_rfl))
  refine OTriTail.exists_pre fun eP => OTriTail.exists_pre fun sP =>
    OTriTail.exists_pre fun cP => OTriTail.exists_pre fun vScrP =>
    OTriTail.exists_pre fun eScrP => OTriTail.exists_pre fun dictH => ?_
  refine OTriTail.pure_pre fun ⟨hargs_eq, hclean, hcapK, hnd, hsub, hcol_len, hH_simp, hΔ3,
      hlam0_pos, hH_part, hlam_gt, hwb⟩ => ?_
  have hΔ_le_m' : ΔH ≤ m' := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    simpa [hcard] using H.maxDeg_le_card_edges
  have hm'_le_m : m' ≤ m := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    have hle : H.edges.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    simpa [hcard] using hle
  obtain ⟨_, _, _, _, _, h2Δ2, h200⟩ := cfg.wordBound_implies hm'_le_m hΔ_le_m' hwb
  have hTcore_pos : 0 < Tcore :=
    two_mul_extendToT0_sub_30_pos cfg (le_trans hΔ3 hΔ_le_m') hlam0_pos hlam_gt
  set ρ₀ := argRegs [eP, n, m, sP, m', ΔH, lam0, cP, vScrP, eScrP, dictH]
  set ρ₁ := Function.update ρ₀ 11 κ
  set H0 : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP x.sub *
    Assn.list cP x.col *
    Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
    Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  have hH0_zero : Assn.ZeroCredit H0 := zeroCredit_topOut cfg x eP sP cP vScrP eScrP x.col
  set R_midN : Regs → DictState → Assn := fun _ ds =>
    ⨆ (col' : List ℕ),
      ⌜dictCleanInv dictH K ds ∧ AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList m col') ∧
        (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  set R_mid : Outcome → Regs → DictState → Assn := oOutcomePost R_midN fun _ _ _ => ⊥
  set Q_fin : Outcome → Regs → DictState → Assn := fun _ _ ds' =>
    ⨆ (eP' : ℕ) (sP' : ℕ) (cP' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ) (dictH' : ℕ) (col' : List ℕ),
      ⌜args = [eP', n, m, sP', m', ΔH, lam0, cP', vScrP', eScrP', dictH'] ∧
        dictCleanInv dictH' K ds' ∧ AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList m col') ∧
        (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
      Assn.list eP' (edgeCells (toNatEdges x.es)) *
      Assn.list sP' x.sub *
      Assn.list cP' col' *
      Assn.list vScrP' (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
      Assn.list eScrP' (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q_fin o ρ ds) := by
    intro _ _ _
    refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => ?_
    exact Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hcall_core : OTriTail O w p
      (fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H0)
      (.call 12 fCore [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 11, .const 0,
        .reg 5, .reg 6, .reg 7, .reg 8, .reg 9, .reg 10])
      R_mid (Tcore + 14) ((lam0 : ℝ) / 200) := by
    have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fCore) (r := 12)
      (es := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 11, .const 0,
        .reg 5, .reg 6, .reg 7, .reg 8, .reg 9, .reg 10])
      (x := (x, κ, 1, lam0))
      (vs := [eP, n, m, sP, m', κ, 0, ΔH, lam0, cP, vScrP, eScrP, dictH])
      (ρ := ρ₁) (ds := ds₀) (F := 1) hCore (fun _ _ h => h.2) ?_
    · refine hcall.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) ?_ le_rfl
      · refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_one]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.le_pure_mul ⟨hρ, hds⟩ ?_
        dsimp only [extendCoreOSpec]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
        simp only [H0, PaletteMode.toNat, mul_assoc]
        exact Assn.le_pure_mul ⟨rfl, hclean, by omega, hnd, hsub, hcol_len,
          fun _ => ⟨hH_simp, rfl, trivial⟩, fun h => absurd h (by decide),
          hΔ3, hlam0_pos, hH_part, hlam_gt, hwb⟩ le_rfl
      · refine Assn.iSup_le_iff'.mpr fun v => Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
        subst ho
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [extendCoreOSpec, R_mid, oOutcomePost, R_midN, mul_one, mul_assoc]
        refine Assn.iSup_le_iff'.mpr fun eP' => Assn.iSup_le_iff'.mpr fun sP' =>
          Assn.iSup_le_iff'.mpr fun cP' => Assn.iSup_le_iff'.mpr fun vScrP' =>
          Assn.iSup_le_iff'.mpr fun eScrP' => Assn.iSup_le_iff'.mpr fun dictH' =>
          Assn.iSup_le_iff'.mpr fun col' => ?_
        refine Assn.pure_mul_le.mpr fun ⟨heq, _, hcl', hag', hpart', hle'⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, _, _, rfl, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ := heq
        refine Assn.le_iSup_of col' ?_
        exact Assn.le_pure_mul ⟨hcl', hag', hpart', hle'⟩ le_rfl
      · simp only [Tcore, argsSize, Expr.size]; norm_num; exact le_rfl
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁]))
        (EvalsArgsO.cons (EvalsToO.const (by omega))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
          EvalsArgsO.nil))))))))))))
  have hs_ret : OTri O w p (fun ρ ds => $ (2 : ℤ) * R_mid .normal ρ ds) (.ret (.const 0)) Q_fin := by
    simp only [R_mid, oOutcomePost, R_midN]
    refine OTri.mono_pre (P := fun ρ ds =>
      ⨆ (col' : List ℕ),
        $ (2 : ℤ) * (⌜dictCleanInv dictH K ds ∧ AgreeOutsideSub x.sub x.col col' ∧
          H.IsPartialColoring κ (colOfList m col') ∧
          (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP x.sub *
          Assn.list cP col' *
          Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
          Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))) ?_
      (fun ρ ds => by simp only [Assn.mul_iSup]; exact le_rfl)
    refine OTri.exists_pre fun col' => OTri.of_regs fun ρa _ => OTri.of_oracle fun dsa => ?_
    have hret := OTri.ret (O := O) (w := w) (p := p) (e := .const 0) (v := 0) (ρ := ρa)
      (ds := dsa) (c := 2)
      (H := ⌜dictCleanInv dictH K dsa ∧ AgreeOutsideSub x.sub x.col col' ∧
          H.IsPartialColoring κ (colOfList m col') ∧
          (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP x.sub *
          Assn.list cP col' *
          Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
          Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))
      (EvalsToO.const (by omega))
    refine hret.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => ?_
      subst hds; subst hρ
      exact Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl
    · cases o with
      | normal =>
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
      | returned u =>
        simp only [Expr.size]; rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨_, _, hds_eq⟩ => ?_
        subst hds_eq
        have h0 : ($ (2 - ((1 : ℕ) + 1 : ℤ))) = (1 : Assn) := by simp
        rw [h0, one_mul]
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨hcl', hag', hpart', hle'⟩ => ?_
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH
            (Assn.le_iSup_of col' ?_))))))
        simp only [mul_assoc]
        exact Assn.le_pure_mul ⟨hargs_eq, hcl', hag', hpart', hle'⟩ le_rfl
  have ht1 := OTriTail.seq_det_right (by linarith) hcall_core hs_ret hQ_zero (fun _ _ _ => bot_le)
  have ht0 := OTriTail.assign_seq (by linarith) hH0_zero (r := 11) (v := κ)
    (e := .bin .add (.reg 5) (.const 1))
    ((EvalsToO.reg_eq (by simp [ρ₀, argRegs])).add (EvalsToO.const (by omega)) (by omega)) ht1
  refine ht0.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
  · rw [hargs_eq]; exact (le_of_eq (by simp only [H0, ρ₀]; ac_rfl)).trans (Assn.le_mul_gc _)
  · simp only [Tcore, Expr.size, ExtendToProgCfg.toExtendToGenCfg]; push_cast; linarith

/-- Specialized `Euler-Color` form of Lemma 10.2 (`ExtendToMeetsTail`,
`Vizing/Sec10Prog/ExtendToSpec.lean`). -/
theorem extendToProg_euler {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendToProg fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeetsTail (rdictOracle w dp isPriv) w p fCore (extendCoreOSpec .simple cfg K w)
      (fun ⟨x, _, _, lam0⟩ _ _ =>
        2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf x.sub.length x.graph.maxDeg
          (x.graph.uncolored (colOfList x.es.length x.col)).card lam0 - 30)
      (fun ⟨_, _, _, lam0⟩ _ _ => (lam0 : ℝ) / 200)) :
    ExtendToMeetsTail cfg.toExtendToCfg K (rdictOracle w dp isPriv) w p f :=
  (extendToProg_lemma_10_2 hf hp isPriv hCore).toEulerExtendTo

/-! ### 4. Multigraph Lemma A.9 theorems (`multiExtendToProg_lemma_A_9`, `multiExtendToProg_euler`) -/

/-- **Lemma A.9 (`vizing-for-multi.tex:98-105`) on `multiExtendToProg`**
(`AppCProg.MultiExtendToGenMeetsTail`, `Vizing/AppCProg/Specs.lean`):
`Pr[costOfO ≥ (1 + δ) · 2 T₀] ≤ exp(-δ · lam0 / 200)` under `rdictOracle w dp isPriv`,
preserving `dictCleanInv dictH K`. -/
theorem multiExtendToProg_lemma_A_9 {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiExtendToProg fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeetsTail (rdictOracle w dp isPriv) w p fCore (extendCoreOSpec .multi cfg K w)
      (fun ⟨x, _, _, lam0⟩ _ _ =>
        2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf x.sub.length x.graph.maxDeg
          (x.graph.uncolored (colOfList x.es.length x.col)).card lam0 - 30)
      (fun ⟨_, _, _, lam0⟩ _ _ => (lam0 : ℝ) / 200)) :
    AppCProg.MultiExtendToGenMeetsTail cfg.toMultiExtendToGenCfg K (rdictOracle w dp isPriv) w p f := by
  unfold AppCProg.MultiExtendToGenMeetsTail
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨x, lam0⟩ args ds₀ => ?_
  dsimp only [AppCProg.multiExtendToGenOSpec]
  let H := x.graph
  let ΔH := H.maxDeg
  let μH := H.maxMult
  let κ := ΔH + μH
  let m' := x.sub.length
  let n := x.n
  let m := x.es.length
  let lamInit := (H.uncolored (colOfList m x.col)).card
  let Tcore : ℝ := 2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' ΔH lamInit lam0 - 30
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, n, m, sP, m', ΔH, μH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m' + cfg.toExtendToCfg.dictCapConst ≤ K ∧
        x.sub.Nodup ∧ (∀ e ∈ x.sub, e < m) ∧ x.col.length = m ∧
        3 ≤ ΔH ∧ 1 ≤ lam0 ∧ H.IsPartialColoring κ (colOfList m x.col) ∧
        lam0 < lamInit ∧ cfg.toExtendToCfg.wordBound n m < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        Assn.list eP (edgeCells (toNatEdges x.es)) *
        Assn.list sP x.sub *
        Assn.list cP x.col *
        Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
        Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))) ?_
    (fun ρ ds => by
      simp only [Assn.mul_iSup]
      refine Assn.iSup_le_iff'.mpr fun eP => Assn.iSup_le_iff'.mpr fun sP =>
        Assn.iSup_le_iff'.mpr fun cP => Assn.iSup_le_iff'.mpr fun vScrP =>
        Assn.iSup_le_iff'.mpr fun eScrP => Assn.iSup_le_iff'.mpr fun dictH => ?_
      refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
      subst hds
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hfact =>
        Assn.le_pure_mul hfact (Assn.le_pure_mul ⟨hρ, trivial⟩ le_rfl))
  refine OTriTail.exists_pre fun eP => OTriTail.exists_pre fun sP =>
    OTriTail.exists_pre fun cP => OTriTail.exists_pre fun vScrP =>
    OTriTail.exists_pre fun eScrP => OTriTail.exists_pre fun dictH => ?_
  refine OTriTail.pure_pre fun ⟨hargs_eq, hclean, hcapK, hnd, hsub, hcol_len, hΔ3,
      hlam0_pos, hH_part, hlam_gt, hwb⟩ => ?_
  have hΔ_le_m' : ΔH ≤ m' := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    simpa [hcard] using H.maxDeg_le_card_edges
  have hμ_le_Δ : μH ≤ ΔH := H.maxMult_le_maxDeg
  have hm'_le_m : m' ≤ m := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    have hle : H.edges.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    simpa [hcard] using hle
  obtain ⟨_, _, _, _, _, h2Δ2, h200⟩ := cfg.wordBound_implies hm'_le_m hΔ_le_m' hwb
  have hTcore_pos : 0 < Tcore :=
    two_mul_extendToT0_sub_30_pos cfg (le_trans hΔ3 hΔ_le_m') hlam0_pos hlam_gt
  set ρ₀ := argRegs [eP, n, m, sP, m', ΔH, μH, lam0, cP, vScrP, eScrP, dictH]
  set ρ₁ := Function.update ρ₀ 12 κ
  set H0 : Assn :=
    Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.list sP x.sub *
    Assn.list cP x.col *
    Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
    Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  have hH0_zero : Assn.ZeroCredit H0 := zeroCredit_topOut cfg x eP sP cP vScrP eScrP x.col
  set R_midN : Regs → DictState → Assn := fun _ ds =>
    ⨆ (col' : List ℕ),
      ⌜dictCleanInv dictH K ds ∧ AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList m col') ∧
        (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  set R_mid : Outcome → Regs → DictState → Assn := oOutcomePost R_midN fun _ _ _ => ⊥
  set Q_fin : Outcome → Regs → DictState → Assn := fun _ _ ds' =>
    ⨆ (eP' : ℕ) (sP' : ℕ) (cP' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ) (dictH' : ℕ) (col' : List ℕ),
      ⌜args = [eP', n, m, sP', m', ΔH, μH, lam0, cP', vScrP', eScrP', dictH'] ∧
        dictCleanInv dictH' K ds' ∧ AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList m col') ∧
        (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
      Assn.list eP' (edgeCells (toNatEdges x.es)) *
      Assn.list sP' x.sub *
      Assn.list cP' col' *
      Assn.list vScrP' (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
      Assn.list eScrP' (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit (Q_fin o ρ ds) := by
    intro _ _ _
    refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
      Assn.zeroCredit_iSup fun _ => ?_
    exact Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (Assn.zeroCredit_list _ _)
  have hcall_core : OTriTail O w p
      (fun ρ ds => ⌜ρ = ρ₁ ∧ ds = ds₀⌝ * H0)
      (.call 13 fCore [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 12, .const 1,
        .reg 5, .reg 7, .reg 8, .reg 9, .reg 10, .reg 11])
      R_mid (Tcore + 14) ((lam0 : ℝ) / 200) := by
    have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fCore) (r := 13)
      (es := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 12, .const 1,
        .reg 5, .reg 7, .reg 8, .reg 9, .reg 10, .reg 11])
      (x := (x, κ, μH, lam0))
      (vs := [eP, n, m, sP, m', κ, 1, ΔH, lam0, cP, vScrP, eScrP, dictH])
      (ρ := ρ₁) (ds := ds₀) (F := 1) hCore (fun _ _ h => h.2) ?_
    · refine hcall.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) ?_ le_rfl
      · refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_one]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.le_pure_mul ⟨hρ, hds⟩ ?_
        dsimp only [extendCoreOSpec]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
        simp only [H0, PaletteMode.toNat, mul_assoc]
        exact Assn.le_pure_mul ⟨rfl, hclean, by omega, hnd, hsub, hcol_len,
          fun h => absurd h (by decide), fun _ => ⟨rfl, rfl⟩,
          hΔ3, hlam0_pos, hH_part, hlam_gt, hwb⟩ le_rfl
      · refine Assn.iSup_le_iff'.mpr fun v => Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
        subst ho
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [extendCoreOSpec, R_mid, oOutcomePost, R_midN, mul_one, mul_assoc]
        refine Assn.iSup_le_iff'.mpr fun eP' => Assn.iSup_le_iff'.mpr fun sP' =>
          Assn.iSup_le_iff'.mpr fun cP' => Assn.iSup_le_iff'.mpr fun vScrP' =>
          Assn.iSup_le_iff'.mpr fun eScrP' => Assn.iSup_le_iff'.mpr fun dictH' =>
          Assn.iSup_le_iff'.mpr fun col' => ?_
        refine Assn.pure_mul_le.mpr fun ⟨heq, _, hcl', hag', hpart', hle'⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, _, _, rfl, _, _, _, _, _, rfl, rfl, rfl, rfl⟩ := heq
        refine Assn.le_iSup_of col' ?_
        exact Assn.le_pure_mul ⟨hcl', hag', hpart', hle'⟩ le_rfl
      · simp only [Tcore, argsSize, Expr.size]; norm_num; exact le_rfl
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁]))
        (EvalsArgsO.cons (EvalsToO.const (by omega))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁, ρ₀, argRegs]))
          EvalsArgsO.nil))))))))))))
  have hs_ret : OTri O w p (fun ρ ds => $ (2 : ℤ) * R_mid .normal ρ ds) (.ret (.const 0)) Q_fin := by
    simp only [R_mid, oOutcomePost, R_midN]
    refine OTri.mono_pre (P := fun ρ ds =>
      ⨆ (col' : List ℕ),
        $ (2 : ℤ) * (⌜dictCleanInv dictH K ds ∧ AgreeOutsideSub x.sub x.col col' ∧
          H.IsPartialColoring κ (colOfList m col') ∧
          (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP x.sub *
          Assn.list cP col' *
          Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
          Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))) ?_
      (fun ρ ds => by simp only [Assn.mul_iSup]; exact le_rfl)
    refine OTri.exists_pre fun col' => OTri.of_regs fun ρa _ => OTri.of_oracle fun dsa => ?_
    have hret := OTri.ret (O := O) (w := w) (p := p) (e := .const 0) (v := 0) (ρ := ρa)
      (ds := dsa) (c := 2)
      (H := ⌜dictCleanInv dictH K dsa ∧ AgreeOutsideSub x.sub x.col col' ∧
          H.IsPartialColoring κ (colOfList m col') ∧
          (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP x.sub *
          Assn.list cP col' *
          Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
          Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0))
      (EvalsToO.const (by omega))
    refine hret.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ => ?_
      subst hds; subst hρ
      exact Assn.le_pure_mul ⟨rfl, rfl⟩ le_rfl
    · cases o with
      | normal =>
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp)
      | returned u =>
        simp only [Expr.size]; rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨_, _, hds_eq⟩ => ?_
        subst hds_eq
        have h0 : ($ (2 - ((1 : ℕ) + 1 : ℤ))) = (1 : Assn) := by simp
        rw [h0, one_mul]
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨hcl', hag', hpart', hle'⟩ => ?_
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH
            (Assn.le_iSup_of col' ?_))))))
        simp only [mul_assoc]
        exact Assn.le_pure_mul ⟨hargs_eq, hcl', hag', hpart', hle'⟩ le_rfl
  have ht1 := OTriTail.seq_det_right (by linarith) hcall_core hs_ret hQ_zero (fun _ _ _ => bot_le)
  have ht0 := OTriTail.assign_seq (by linarith) hH0_zero (r := 12) (v := κ)
    (e := .bin .add (.reg 5) (.reg 6))
    ((EvalsToO.reg_eq (by simp [ρ₀, argRegs])).add
      (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) (by omega)) ht1
  refine ht0.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
  · rw [hargs_eq]; exact (le_of_eq (by simp only [H0, ρ₀]; ac_rfl)).trans (Assn.le_mul_gc _)
  · simp only [Tcore, extendToT0, Expr.size, ExtendToProgCfg.toMultiExtendToGenCfg]; push_cast; linarith

/-- Specialized `Euler-Color` form of multigraph Lemma A.9 (`MultiExtendToMeetsTail`,
`Vizing/Sec10Prog/ExtendToSpec.lean`). -/
theorem multiExtendToProg_euler {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {f fCore : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (multiExtendToProg fCore))
    (isPriv : ℕ → Bool)
    (hCore : OMeetsTail (rdictOracle w dp isPriv) w p fCore (extendCoreOSpec .multi cfg K w)
      (fun ⟨x, _, _, lam0⟩ _ _ =>
        2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf x.sub.length x.graph.maxDeg
          (x.graph.uncolored (colOfList x.es.length x.col)).card lam0 - 30)
      (fun ⟨_, _, _, lam0⟩ _ _ => (lam0 : ℝ) / 200)) :
    MultiExtendToMeetsTail cfg.toExtendToCfg K (rdictOracle w dp isPriv) w p f :=
  (multiExtendToProg_lemma_A_9 hf hp isPriv hCore).toMultiEulerExtendTo

/-! ### 5. Bundled non-recursive modules (shared `extendCommonMod`, simple, and multigraph) -/

/-- The 9 procedures shared verbatim between simple-graph `Extend-To` and multigraph `Extend-To`
in strict caller-before-callee non-recursive order. -/
def extendCommonMod : Module String := ⟨[
  ("extendToIterPost", fun idx =>
    extendToIterPost (idx "uClearAll") (idx "extendCountUncol")),
  ("extendSetup", fun idx =>
    extendSetup (idx "extendCopyIn") (idx "extendWriteColHdr") (idx "extendWriteUHdr")
      (idx "ds9Init") (idx "ds9ArrZero")),
  ("extendTeardown", fun idx =>
    extendTeardown (idx "extendCopyOut") (idx "ds9Clear")),
  ("extendCopyIn", fun _ => extendCopyIn),
  ("extendCopyOut", fun idx => extendCopyOut (idx "colGet")),
  ("extendWriteColHdr", fun idx => extendWriteColHdr (idx "vsetsInit")),
  ("extendWriteUHdr", fun idx => extendWriteUHdr (idx "vsetsInit")),
  ("extendCountUncol", fun idx => extendCountUncol (idx "colGet")),
  ("uClearAll", fun idx => uClearAll (idx "uDeleteById"))
]⟩

/-- The 6 simple-graph `Extend-To` entry/loop procedures (calling `cufName`, `colName`, and
`extendCommonMod`). -/
def extendSimpleTopMod (cfg : ExtendToProgCfg) (cufName colName : String) : Module String := ⟨[
  ("extendTo", fun idx => extendToProg (idx "extendCore")),
  ("extendCore", fun idx =>
    extendCoreProg (idx "extendSetup") (idx "extendToRunLoop") (idx "extendTeardown")),
  ("extendToRunLoop", fun idx =>
    extendToRunLoop cfg.cuf.vertArrays cfg.cuf.scratchSlope cfg.cuf.scratchConst
      (idx "extendToLoop")),
  ("extendToLoop", fun idx =>
    extendToLoopProg (idx "extendCountUncol") (idx "extendToIter")),
  ("extendToIter", fun idx =>
    extendToIter (idx "extendToIterPre") (idx colName) (idx "extendToIterPost")),
  ("extendToIterPre", fun idx =>
    extendToIterPre (idx cufName) (idx "extendCountUncol"))
]⟩

/-- The 6 multigraph `Extend-To` entry/loop procedures (calling `multiCufName`, `multiColName`,
and `extendCommonMod`). -/
def multiExtendTopMod (cfg : ExtendToProgCfg) (multiCufName multiColName : String) :
    Module String := ⟨[
  ("multiExtendTo", fun idx => multiExtendToProg (idx "multiExtendCore")),
  ("multiExtendCore", fun idx =>
    extendCoreProg (idx "extendSetup") (idx "multiExtendToRunLoop") (idx "extendTeardown")),
  ("multiExtendToRunLoop", fun idx =>
    extendToRunLoop cfg.cuf.vertArrays cfg.cuf.scratchSlope cfg.cuf.scratchConst
      (idx "multiExtendToLoop")),
  ("multiExtendToLoop", fun idx =>
    extendToLoopProg (idx "extendCountUncol") (idx "multiExtendToIter")),
  ("multiExtendToIter", fun idx =>
    extendToIter (idx "multiExtendToIterPre") (idx multiColName) (idx "extendToIterPost")),
  ("multiExtendToIterPre", fun idx =>
    extendToIterPre (idx multiCufName) (idx "extendCountUncol"))
]⟩

/-- All 15 simple-graph `Extend-To` procedures in strict caller-before-callee non-recursive order. -/
def extendToMod (cfg : ExtendToProgCfg) (cufName colName : String) : Module String :=
  ⟨(extendSimpleTopMod cfg cufName colName).procs ++ extendCommonMod.procs⟩

/-- All 15 multigraph `Extend-To` procedures in strict caller-before-callee non-recursive order. -/
def multiExtendToMod (cfg : ExtendToProgCfg) (multiCufName multiColName : String) : Module String :=
  ⟨(multiExtendTopMod cfg multiCufName multiColName).procs ++ extendCommonMod.procs⟩

theorem extendCommonMod_noRand : extendCommonMod.NoRand := by
  intro p hp idx
  simp only [extendCommonMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h | h | h <;>
    subst h <;>
    simp [extendToIterPost, extendSetup, extendTeardown, extendCopyIn, extendCopyOut,
      extendWriteColHdr, extendWriteUHdr, extendCountUncol, uClearAll,
      forRange, forUp, Stmt.NoRand]

theorem extendSimpleTopMod_noRand (cfg : ExtendToProgCfg) (cufName colName : String) :
    (extendSimpleTopMod cfg cufName colName).NoRand := by
  intro p hp idx
  simp only [extendSimpleTopMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h <;>
    subst h <;>
    simp [extendToProg, extendCoreProg, extendToRunLoop, extendToLoopProg, extendToIter,
      extendToIterPre, Stmt.NoRand]

theorem multiExtendTopMod_noRand (cfg : ExtendToProgCfg) (multiCufName multiColName : String) :
    (multiExtendTopMod cfg multiCufName multiColName).NoRand := by
  intro p hp idx
  simp only [multiExtendTopMod, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h <;>
    subst h <;>
    simp [multiExtendToProg, extendCoreProg, extendToRunLoop, extendToLoopProg, extendToIter,
      extendToIterPre, Stmt.NoRand]

theorem extendToMod_noRand (cfg : ExtendToProgCfg) (cufName colName : String) :
    (extendToMod cfg cufName colName).NoRand := by
  intro p hp idx
  rcases List.mem_append.mp hp with h | h
  · exact extendSimpleTopMod_noRand cfg cufName colName p h idx
  · exact extendCommonMod_noRand p h idx

theorem multiExtendToMod_noRand (cfg : ExtendToProgCfg) (multiCufName multiColName : String) :
    (multiExtendToMod cfg multiCufName multiColName).NoRand := by
  intro p hp idx
  rcases List.mem_append.mp hp with h | h
  · exact multiExtendTopMod_noRand cfg multiCufName multiColName p h idx
  · exact extendCommonMod_noRand p h idx

end Vizing.ExtendProg
