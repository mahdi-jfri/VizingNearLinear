module

public import Vizing.ExtendProg.ExtendToRunLoop
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shared mode-parametric core for simple and multigraph `Extend-To` (`extendCoreProg`)

Implements and verifies the 13-argument shared core procedure `extendCoreProg`:
`extendCoreProg(eP, n, m, sP, m', κ, modeNat, ΔH, lam0, cP, vScrP, eScrP, dictH)`
under the shared dictionary oracle `rdictOracle w dp isPriv`:

1. `extendSetup`: builds `ColoringDS` (in `mode`) and empty `UCompDS` using `dictH`.
2. `extendToRunLoop`: runs `while lam0 < lam` with geometric-bucket `OTriTail.union_loop`.
3. `extendTeardown`: writes the final coloring back to `cP`, clears `DS9` (restoring
   `dictCleanInv dictH K`), and returns all scratch zeroed.

Both simple-graph `extendToProg` (Lemma 10.2, 11 args) and multigraph `multiExtendToProg`
(Lemma A.9, 12 args) in `Vizing/ExtendProg/ExtendToProg.lean` are 3-line wrappers around
`extendCoreProg`, reusing this entire proof with zero duplication.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.DS9 Finset Real
open scoped ENNReal BigOperators

namespace Vizing.ExtendProg

/-- Shared 13-argument core procedure for both simple (`mode = .simple`, `κ = ΔH + 1`) and
multigraph (`mode = .multi`, `κ = ΔH + μH`) `Extend-To` using the shared dictionary handle
`dictH`. -/
wram_def extendCoreProg (fSetup fRunLoop fTeardown : ℕ)
    (eP, n, m, sP, m', κ, modeNat, ΔH, lam0, cP, vScrP, eScrP, dictH) {
  d1 := fSetup(eP, n, m, sP, m', κ, modeNat, cP, vScrP, eScrP, dictH)
  d2 := fRunLoop(n, m', κ, ΔH, lam0, vScrP, eScrP)
  d3 := fTeardown(sP, m', κ, cP, eScrP)
  return 0
}

/-- Unified mode-parametric `OSpec` for `extendCoreProg` preserving the static shared-dictionary
invariant `dictCleanInv dictH K`. -/
def extendCoreOSpec (mode : PaletteMode) (cfg : ExtendToProgCfg) (K : ℕ) (w : ℕ) :
    OSpec DictState (ExtendToInput × ℕ × ℕ × ℕ) where
  pre := fun ⟨x, κ, μ, lam0⟩ args ds =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.sub.length ≤ K ∧
        x.sub.Nodup ∧
        (∀ e ∈ x.sub, e < x.es.length) ∧
        x.col.length = x.es.length ∧
        (mode = .simple → H.IsSimple ∧ κ = ΔH + 1 ∧ μ = 1) ∧
        (mode = .multi → κ = ΔH + μ ∧ μ = H.maxMult) ∧
        3 ≤ ΔH ∧
        1 ≤ lam0 ∧
        H.IsPartialColoring κ (colOfList x.es.length x.col) ∧
        lam0 < (H.uncolored (colOfList x.es.length x.col)).card ∧
        cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)
  post := fun ⟨x, κ, _, lam0⟩ args _ v ds' =>
    let H := x.graph
    let ΔH := H.maxDeg
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.sub.length, κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        v = 0 ∧
        dictCleanInv dictH K ds' ∧
        AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.sub.length) 0)

/-! ### Private step lemmas for `extendCoreProg_omeetsTail` -/

private def extInAssn (x : ExtendToInput) (eP sP cP : ℕ) : Assn :=
  Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP x.sub * Assn.list cP x.col

private def extCufColV (cfg : ExtendToProgCfg) (vScrP n : ℕ) : Assn :=
  Assn.free (vScrP + 3 * n) (cfg.cuf.vertScratchSize n) *
  Assn.free (vScrP + 3 * n + cfg.cuf.vertScratchSize n) (cfg.col.vertScratchSize n)

private def extCufColE (cfg : ExtendToProgCfg) (eScrP m' κ : ℕ) : Assn :=
  Assn.free (eScrP + setupEdgeWords m' κ) (cfg.cuf.edgeScratchSize m') *
  Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m')
    (cfg.col.edgeScratchSize m')

private def extSlack (cfg : ExtendToProgCfg) (vScrP eScrP n m' κ : ℕ) : Assn :=
  Assn.free (vScrP + 3 * n + cfg.cuf.vertScratchSize n + cfg.col.vertScratchSize n) n *
  Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m' +
    cfg.col.edgeScratchSize m') (6 * (2 * m' - κ) + 7)

private def extMidState (mode : PaletteMode) (cfg : ExtendToProgCfg) (w : ℕ) (x : ExtendToInput)
    (hsub : ∀ e ∈ x.sub, e < x.es.length) (κ eP sP cP vScrP eScrP dictH K : ℕ)
    (χ : ℕ → Option ℕ) (ds : DictState) : Assn :=
  let m' := x.sub.length
  let cCfg := extendColCfg x.n m' κ mode vScrP eScrP dictH K
  let uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  let uH := eScrP + coloringScratchWords m' κ
  let cntBuf := uH + ucompScratchWords m' κ
  extInAssn x eP sP cP *
  coloringDS w eScrP cCfg (localSubGraph x hsub) χ ds *
  uCompDS w uH cCfg uCfg (localSubGraph x hsub) χ ∅ (fun _ => none) ds *
  Assn.free cntBuf (κ + 4 * m') *
  extCufColV cfg vScrP x.n *
  extCufColE cfg eScrP m' κ *
  extSlack cfg vScrP eScrP x.n m' κ

private lemma zeroCredit_extMidState (mode : PaletteMode) (cfg : ExtendToProgCfg) (w : ℕ)
    (x : ExtendToInput) (hsub : ∀ e ∈ x.sub, e < x.es.length)
    (κ eP sP cP vScrP eScrP dictH K : ℕ) (χ : ℕ → Option ℕ) (ds : DictState) :
    Assn.ZeroCredit (extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ ds) := by
  unfold extMidState extInAssn extCufColV extCufColE extSlack
  exact Assn.zeroCredit_mul
    (Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul
            (Assn.zeroCredit_mul
              (Assn.zeroCredit_mul
                (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
                (Assn.zeroCredit_list _ _))
              (zeroCredit_coloringDS _ _ _ _ _ _))
            (zeroCredit_uCompDS _ _ _ _ _ _ _ _ _))
          (Assn.zeroCredit_list _ _))
        (zeroCredit_free_pair _ _ _ _))
      (zeroCredit_free_pair _ _ _ _))
    (zeroCredit_free_pair _ _ _ _)

private lemma assn_shuf_mid_loop (a b c d e f g : Assn) :
    a * b * c * d * e * f * g = (b * c * e * f) * (a * d * g) := by ac_rfl

private lemma assn_shuf_loop_post (a b c d f g1 g2 h1 h2 : Assn) :
    b * (c * (g1 * (h1 * (g2 * (h2 * (a * d * f)))))) =
      a * b * c * d * (g1 * g2) * (h1 * h2) * f := by ac_rfl

private lemma assn_shuf_mid_td (a1 a2 a3 b c d e f g : Assn) :
    a1 * a2 * a3 * b * c * d * e * f * g =
      (a2 * a3 * b * c) * (a1 * d * e * f * g) := by ac_rfl

private lemma assn_shuf_td_post (cr a1 a2 a3 v0 v1 v2 v3 e0 e1 e2 e3 e4 : Assn) :
    a2 * (a3 * (v0 * (e0 * (cr * (a1 * e1 * (v1 * v2) * (e2 * e3) * (v3 * e4)))))) =
      cr * (a1 * (a2 * (a3 * ((v0 * v1 * v2 * v3) * (e0 * e1 * e2 * e3 * e4))))) := by ac_rfl

private theorem extendCore_step1_setup {mode : PaletteMode} {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {fSetup : ℕ} {isPriv : ℕ → Bool}
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((extendSetupOSpec w).withCost fun x _ => 3600 * x.1.1.sub.length + 2200))
    {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {κ lam0 eP sP cP vScrP eScrP dictH : ℕ} {ds₀ : DictState}
    (hclean : dictCleanInv dictH K ds₀) (hcapK : 16 * x.sub.length ≤ K)
    (hnd : x.sub.Nodup) (hcol_len : x.col.length = x.es.length)
    (hm'3 : 3 ≤ x.sub.length) (hκ1 : 1 ≤ κ) (hκ2m : κ ≤ 2 * x.sub.length)
    (hH_part : x.graph.IsPartialColoring κ (colOfList x.es.length x.col))
    (hsimpCap : mode = .simple → ∀ v < x.n, (localSubGraph x hsub).deg v + 1 ≤ κ)
    (h4n : 4 * x.n + 2 < 2 ^ w) (h72m : 72 * x.sub.length + 200 < 2 ^ w)
    (h2m : 2 * x.es.length + 1 < 2 ^ w)
    (hv3_fit : vScrP + 3 * x.n ≤ 2 ^ w)
    (he_setup_fit : eScrP + setupEdgeWords x.sub.length κ ≤ 2 ^ w) :
    let ΔH := x.graph.maxDeg
    let m' := x.sub.length
    let ρ₀ := argRegs [eP, x.n, x.es.length, sP, m', κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH]
    OTri (rdictOracle w dp isPriv) w p
      (fun ρ ds => $ ((3600 * m' + 2220 : ℕ) : ℤ) * (⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
        extInAssn x eP sP cP *
        Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize x.n) *
        Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m')))
      (.call 13 fSetup [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 9, .reg 10, .reg 11, .reg 12])
      (oOutcomePost (fun ρ ds => ⨆ (v13 : ℕ),
        ⌜ρ = Function.update ρ₀ 13 v13 ∧ Tag2EmptyIfMulti mode ds⌝ *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K (localCol x hsub x.col) ds)
        fun _ _ _ => ⊥) := by
  intro ΔH m' ρ₀
  set O := rdictOracle w dp isPriv
  set F_fr := extCufColV cfg vScrP x.n * extCufColE cfg eScrP m' κ *
    extSlack cfg vScrP eScrP x.n m' κ
  have hsub_call := OTri.call (O := O) (w := w) (p := p) (r := 13) (f := fSetup)
    (args := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6, .reg 9, .reg 10, .reg 11, .reg 12])
    (x := (⟨x, ⟨hsub⟩⟩, κ, mode, K))
    (vs := [eP, x.n, x.es.length, sP, m', κ, mode.toNat, cP, vScrP, eScrP, dictH])
    (ρ := ρ₀) (ds := ds₀) (c := 12) (F := F_fr) hSetup ?_
  · refine hsub_call.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · rw [free_split_vert_all cfg vScrP x.n, free_split_edge_all cfg hκ2m eScrP]
      have hcomm : $ ((3600 * m' + 2220 : ℕ) : ℤ) * (⌜ρ = ρ₀ ∧ ds = ds₀⌝ *
          extInAssn x eP sP cP *
          (Assn.free vScrP (3 * x.n) *
            Assn.free (vScrP + 3 * x.n) (cfg.cuf.vertScratchSize x.n) *
            Assn.free (vScrP + 3 * x.n + cfg.cuf.vertScratchSize x.n) (cfg.col.vertScratchSize x.n) *
            Assn.free (vScrP + 3 * x.n + cfg.cuf.vertScratchSize x.n + cfg.col.vertScratchSize x.n) x.n) *
          (Assn.free eScrP (setupEdgeWords m' κ) *
            Assn.free (eScrP + setupEdgeWords m' κ) (cfg.cuf.edgeScratchSize m') *
            Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m')
              (cfg.col.edgeScratchSize m') *
            Assn.free (eScrP + setupEdgeWords m' κ + cfg.cuf.edgeScratchSize m' +
              cfg.col.edgeScratchSize m') (6 * (2 * m' - κ) + 7))) =
          ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * ($ ((3600 * m' + 2220 : ℕ) : ℤ) *
            ((extInAssn x eP sP cP * Assn.free vScrP (3 * x.n) *
              Assn.free eScrP (setupEdgeWords m' κ)) * F_fr)) := by
        simp only [F_fr, extCufColV, extCufColE, extSlack]; ac_rfl
      rw [hcomm]
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
      have hcr : ((3600 * m' + 2220 : ℕ) : ℤ) = (12 : ℤ) + ((3600 * m' + 2200 : ℕ) : ℤ) + 8 := by
        omega
      rw [hcr, Assn.credits_add, Assn.credits_add]
      have h8 : $ (8 : ℤ) ≤ Assn.gc := fun _ _ h => by
        obtain ⟨rfl, rfl⟩ := h; show (0 : ℤ) ≤ 8; omega
      have hle : extInAssn x eP sP cP * Assn.free vScrP (3 * x.n) *
          Assn.free eScrP (setupEdgeWords m' κ) ≤
          (extendSetupOSpec w).pre (⟨x, ⟨hsub⟩⟩, κ, mode, K)
            [eP, x.n, x.es.length, sP, m', κ, mode.toNat, cP, vScrP, eScrP, dictH] ds₀ := by
        dsimp only [extendSetupOSpec]
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
        simp only [extInAssn, mul_assoc]
        exact Assn.le_pure_mul ⟨rfl, hclean, hcapK, hnd, hcol_len, hm'3, hκ1, hκ2m,
          hH_part, hsimpCap, h4n, h72m, h2m, hv3_fit, he_setup_fit⟩ le_rfl
      simp only [OSpec.withCost]
      calc ($ (12 : ℤ) * $ ((3600 * m' + 2200 : ℕ) : ℤ) * $ (8 : ℤ)) *
            ((extInAssn x eP sP cP * Assn.free vScrP (3 * x.n) *
              Assn.free eScrP (setupEdgeWords m' κ)) * F_fr)
          = $ (12 : ℤ) * (($ ((3600 * m' + 2200 : ℕ) : ℤ) *
              (extInAssn x eP sP cP * Assn.free vScrP (3 * x.n) *
                Assn.free eScrP (setupEdgeWords m' κ))) * F_fr) * $ (8 : ℤ) := by ac_rfl
        _ ≤ (⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ (12 : ℤ) *
              (($ ((3600 * m' + 2200 : ℕ) : ℤ) *
                (extendSetupOSpec w).pre (⟨x, ⟨hsub⟩⟩, κ, mode, K)
                  [eP, x.n, x.es.length, sP, m', κ, mode.toNat, cP, vScrP, eScrP, dictH] ds₀) * F_fr)) * Assn.gc :=
            Assn.mul_le_mul_of_le
              (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
                (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)) h8
        _ = _ := by ac_rfl
    · refine Assn.iSup_le_iff'.mpr fun v13 => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      subst ho
      have h0 : ($ (12 - ((argsSize [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6,
          .reg 9, .reg 10, .reg 11, .reg 12] : ℤ) + 1))) = (1 : Assn) := by
        simp [argsSize, Expr.size]
      rw [h0, one_mul]
      refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [OSpec.withCost, extendSetupOSpec, oOutcomePost, Assn.iSup_mul]
      refine Assn.iSup_le_iff'.mpr fun eP' => Assn.iSup_le_iff'.mpr fun sP' =>
        Assn.iSup_le_iff'.mpr fun cP' => Assn.iSup_le_iff'.mpr fun vScrP' =>
        Assn.iSup_le_iff'.mpr fun eScrP' => Assn.iSup_le_iff'.mpr fun dictH' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨heq, _, htag2'⟩ => ?_
      simp only [List.cons.injEq, and_true] at heq
      obtain ⟨rfl, _, _, rfl, _, _, _, rfl, rfl, rfl, rfl⟩ := heq
      refine Assn.le_iSup_of v13 (Assn.le_pure_mul ⟨hρ, htag2'⟩ ?_)
      simp only [extMidState, extInAssn, F_fr]
      exact le_of_eq (by ac_rfl)
  · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₀, argRegs])) EvalsArgsO.nil))))))))))

private theorem extendCore_step2_loop {mode : PaletteMode} {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {fRunLoop : ℕ} {isPriv : ℕ → Bool}
    (hRunLoop : OMeetsTail (rdictOracle w dp isPriv) w p fRunLoop (extendToRunLoopOSpec mode cfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b₀, _, _⟩ _ _ =>
        extendLoopAlpha cfg.cuf cfg.col cCfg.m Δ lam0 b₀ + 70)
      (fun ⟨_, _, _, _, _, _, _, lam0, _, _, _⟩ _ _ => (lam0 : ℝ) / 200))
    {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {κ μ lam0 b₀ eP sP cP vScrP eScrP dictH : ℕ}
    (hOk : ExtendModeOk mode (localSubGraph x hsub) x.n x.sub.length κ x.graph.maxDeg μ)
    (hn1 : 1 ≤ x.n) (hlam0_pos : 1 ≤ lam0) (hb₀1 : 1 ≤ b₀)
    (hlam_gt : lam0 < ((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card)
    (hlo₀ : (lam0 : ℝ) * extendGamma (18 * cfg.col.colorDenom) ^ (b₀ - 1) <
      (((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card : ℝ))
    (hhi₀ : (((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card : ℝ) ≤
      (lam0 : ℝ) * extendGamma (18 * cfg.col.colorDenom) ^ b₀)
    (hwb_cuf : cfg.cuf.wordBound x.n x.sub.length < 2 ^ w)
    (hwb_col : cfg.col.wordBound x.n x.sub.length < 2 ^ w)
    (h4n : 4 * x.n + 2 < 2 ^ w) (h72m : 72 * x.sub.length + 200 < 2 ^ w)
    (hv_fit : vScrP + cfg.toExtendToCfg.vertScratchSize x.n ≤ 2 ^ w)
    (he_fit : eScrP + cfg.toExtendToCfg.edgeScratchSize x.sub.length ≤ 2 ^ w) :
    let ΔH := x.graph.maxDeg
    let m' := x.sub.length
    let ρ₀ := argRegs [eP, x.n, x.es.length, sP, m', κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH]
    OTriTail (rdictOracle w dp isPriv) w p
      (fun ρ ds => ⨆ (v13 : ℕ),
        ⌜ρ = Function.update ρ₀ 13 v13 ∧ Tag2EmptyIfMulti mode ds⌝ *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K (localCol x hsub x.col) ds)
      (.call 14 fRunLoop [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10, .reg 11])
      (oOutcomePost (fun ρ ds => ⨆ (v13 : ℕ) (v14 : ℕ) (χ' : ℕ → Option ℕ),
        ⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧
          (localSubGraph x hsub).IsPartialColoring κ χ' ∧
          ((localSubGraph x hsub).uncolored χ').card ≤ lam0 ∧
          Tag2EmptyIfMulti mode ds⌝ *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds) fun _ _ _ => ⊥)
      (extendLoopAlpha cfg.cuf cfg.col m' ΔH lam0 b₀ + 78) ((lam0 : ℝ) / 200) := by
  intro ΔH m' ρ₀
  let O := rdictOracle w dp isPriv
  let cCfg := extendColCfg x.n m' κ mode vScrP eScrP dictH K
  let uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  let G := localSubGraph x hsub
  let χ₀ := localCol x hsub x.col
  let uH := eScrP + coloringScratchWords m' κ
  let cntBuf := uH + ucompScratchWords m' κ
  let F_rest := extInAssn x eP sP cP * Assn.free cntBuf (κ + 4 * m') *
    extSlack cfg vScrP eScrP x.n m' κ
  have hF_rest_zero : Assn.ZeroCredit F_rest := by
    dsimp only [F_rest, extInAssn, extSlack]
    exact Assn.zeroCredit_mul
      (Assn.zeroCredit_mul
        (Assn.zeroCredit_mul
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
        (Assn.zeroCredit_list _ _))
      (zeroCredit_free_pair _ _ _ _)
  refine OTriTail.exists_pre fun v13 => OTriTail.of_regs fun ρ₁ _ =>
    OTriTail.of_oracle fun ds₁ => ?_
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⌜ρ₁ = Function.update ρ₀ 13 v13 ∧ Tag2EmptyIfMulti mode ds₁⌝ *
    (⌜ρ = Function.update ρ₀ 13 v13 ∧ ds = ds₁⌝ *
      extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ₀ ds₁)) ?_
    (fun ρ ds => by
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ =>
        Assn.pure_mul_le.mpr fun ⟨hρ13, htag2_1⟩ => ?_
      subst hds; subst hρ
      exact Assn.le_pure_mul ⟨hρ13, htag2_1⟩ (Assn.le_pure_mul ⟨hρ13, rfl⟩ le_rfl))
  refine OTriTail.pure_pre fun ⟨_, htag2_1⟩ => ?_
  set ρ₁' := Function.update ρ₀ 13 v13
  have hcall := OTriTail.call (O := O) (w := w) (p := p) (f := fRunLoop) (r := 14)
    (es := [.reg 1, .reg 4, .reg 5, .reg 7, .reg 8, .reg 10, .reg 11])
    (x := (cCfg, uCfg, G, χ₀, (fun _ => none), ΔH, μ, lam0, b₀, vScrP, eScrP))
    (vs := [x.n, m', κ, ΔH, lam0, vScrP, eScrP])
    (ρ := ρ₁') (ds := ds₁) (F := F_rest) hRunLoop hF_rest_zero ?_
  · refine hcall.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) ?_ le_rfl
    · refine le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.le_pure_mul ⟨hρ, hds⟩ ?_
      have hle : coloringDS w eScrP cCfg G χ₀ ds₁ *
          uCompDS w uH cCfg uCfg G χ₀ ∅ (fun _ => none) ds₁ *
          extCufColV cfg vScrP x.n * extCufColE cfg eScrP m' κ ≤
          (extendToRunLoopOSpec mode cfg w).pre
            (cCfg, uCfg, G, χ₀, (fun _ => none), ΔH, μ, lam0, b₀, vScrP, eScrP)
            [x.n, m', κ, ΔH, lam0, vScrP, eScrP] ds₁ := by
        dsimp only [extendToRunLoopOSpec]
        simp only [extCufColV, extCufColE, mul_assoc]
        refine Assn.le_pure_mul ⟨rfl, rfl, hOk, htag2_1, hn1,
          hlam0_pos, hb₀1, hlam_gt, hlo₀, hhi₀,
          hwb_cuf, hwb_col, h4n, h72m, hv_fit, he_fit⟩ (le_of_eq (by ac_rfl))
      have hcomm : extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ₀ ds₁ =
          (coloringDS w eScrP cCfg G χ₀ ds₁ *
            uCompDS w uH cCfg uCfg G χ₀ ∅ (fun _ => none) ds₁ *
            extCufColV cfg vScrP x.n * extCufColE cfg eScrP m' κ) * F_rest :=
        assn_shuf_mid_loop ..
      rw [hcomm]
      exact Assn.mul_le_mul_of_le hle le_rfl
    · refine Assn.iSup_le_iff'.mpr fun v14 => Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
      subst ho
      refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [extendToRunLoopOSpec, oOutcomePost, Assn.iSup_mul]
      refine Assn.iSup_le_iff'.mpr fun χ' => ?_
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨_, _, hpart', hle', htag2'⟩ => ?_
      refine Assn.le_iSup_of v13 (Assn.le_iSup_of v14 (Assn.le_iSup_of χ' ?_))
      refine Assn.le_pure_mul ⟨hρ, hpart', hle', htag2'⟩ ?_
      exact le_of_eq (assn_shuf_loop_post ..)
    · have hcm : cCfg.m = m' := rfl
      simp only [hcm, argsSize, Expr.size]; norm_num; linarith
  · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₁', ρ₀, argRegs])) EvalsArgsO.nil))))))

private theorem extendCore_step3_teardown {mode : PaletteMode} {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {fTeardown : ℕ} {isPriv : ℕ → Bool}
    (hTeardown : OMeets (rdictOracle w dp isPriv) w p fTeardown
      ((extendTeardownOSpec w).withCost fun x _ => 2300 * x.1.1.sub.length + 2000))
    {x : ExtendToInput} {hsub : ∀ e ∈ x.sub, e < x.es.length}
    {κ lam0 eP sP cP vScrP eScrP dictH : ℕ} {args : List ℕ}
    (hargs_eq : args = [eP, x.n, x.es.length, sP, x.sub.length, κ, mode.toNat,
      x.graph.maxDeg, lam0, cP, vScrP, eScrP, dictH])
    (hnd : x.sub.Nodup) (hcol_len : x.col.length = x.es.length)
    (hm'3 : 3 ≤ x.sub.length) (hκ1 : 1 ≤ κ) (hκ2m : κ ≤ 2 * x.sub.length)
    (he_ds9_fit : eScrP + ds9TotalWords x.sub.length κ ≤ 2 ^ w)
    (h72m : 72 * x.sub.length + 200 < 2 ^ w) :
    let H := x.graph
    let ΔH := H.maxDeg
    let m' := x.sub.length
    let ρ₀ := argRegs [eP, x.n, x.es.length, sP, m', κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH]
    OTri (rdictOracle w dp isPriv) w p
      (fun ρ ds => $ ((2300 * m' + 2020 : ℕ) : ℤ) *
        (⨆ (v13 : ℕ) (v14 : ℕ) (χ' : ℕ → Option ℕ),
          ⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧
            (localSubGraph x hsub).IsPartialColoring κ χ' ∧
            ((localSubGraph x hsub).uncolored χ').card ≤ lam0 ∧
            Tag2EmptyIfMulti mode ds⌝ *
          extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds))
      (.seq (.call 15 fTeardown [.reg 3, .reg 4, .reg 5, .reg 9, .reg 11]) (.ret (.const 0)))
      (fun o _ ds' =>
        ⨆ (eP' : ℕ) (sP' : ℕ) (cP' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ) (dictH' : ℕ) (col' : List ℕ),
          ⌜args = [eP', x.n, x.es.length, sP', m', κ, mode.toNat, ΔH, lam0, cP', vScrP', eScrP', dictH'] ∧
            o.value = 0 ∧
            dictCleanInv dictH' K ds' ∧ AgreeOutsideSub x.sub x.col col' ∧
            H.IsPartialColoring κ (colOfList x.es.length col') ∧
            (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
          Assn.list eP' (edgeCells (toNatEdges x.es)) *
          Assn.list sP' x.sub *
          Assn.list cP' col' *
          Assn.list vScrP' (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
          Assn.list eScrP' (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)) := by
  intro H ΔH m' ρ₀
  let O := rdictOracle w dp isPriv
  let cCfg := extendColCfg x.n m' κ mode vScrP eScrP dictH K
  let uCfg := extendUCfg x.n m' κ vScrP eScrP dictH K
  let G := localSubGraph x hsub
  let uH := eScrP + coloringScratchWords m' κ
  let cntBuf := uH + ucompScratchWords m' κ
  let Q_fin : Outcome → Regs → DictState → Assn := fun o _ ds' =>
    ⨆ (eP' : ℕ) (sP' : ℕ) (cP' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ) (dictH' : ℕ) (col' : List ℕ),
      ⌜args = [eP', x.n, x.es.length, sP', m', κ, mode.toNat, ΔH, lam0, cP', vScrP', eScrP', dictH'] ∧
        o.value = 0 ∧
        dictCleanInv dictH' K ds' ∧ AgreeOutsideSub x.sub x.col col' ∧
        H.IsPartialColoring κ (colOfList x.es.length col') ∧
        (H.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP' (edgeCells (toNatEdges x.es)) *
      Assn.list sP' x.sub *
      Assn.list cP' col' *
      Assn.list vScrP' (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP' (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)
  refine OTri.mono_pre (P := fun ρ ds =>
    ⨆ (v13 : ℕ) (v14 : ℕ) (χ' : ℕ → Option ℕ),
      $ ((2300 * m' + 2020 : ℕ) : ℤ) * (⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧
        G.IsPartialColoring κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
        Tag2EmptyIfMulti mode ds⌝ *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds)) ?_
    (fun ρ ds => by simp only [Assn.mul_iSup]; exact le_rfl)
  refine OTri.exists_pre fun v13 => OTri.exists_pre fun v14 =>
    OTri.exists_pre fun χ' => OTri.of_oracle fun ds₂ => ?_
  refine OTri.mono_pre (P := fun ρ ds =>
    ⌜G.IsPartialColoring κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
      Tag2EmptyIfMulti mode ds₂⌝ *
    (⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧ ds = ds₂⌝ *
      ($ ((2300 * m' + 2020 : ℕ) : ℤ) *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds₂))) ?_
    (fun ρ ds => by
      refine Assn.pure_mul_le.mpr fun hds => ?_
      subst hds
      have hcomm : $ ((2300 * m' + 2020 : ℕ) : ℤ) *
          (⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧
            G.IsPartialColoring κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
            Tag2EmptyIfMulti mode ds⌝ *
            extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds) =
          ⌜ρ = Function.update (Function.update ρ₀ 13 v13) 14 v14 ∧
            G.IsPartialColoring κ χ' ∧ (G.uncolored χ').card ≤ lam0 ∧
            Tag2EmptyIfMulti mode ds⌝ *
          ($ ((2300 * m' + 2020 : ℕ) : ℤ) *
            extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds) := by ac_rfl
      rw [hcomm]
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hp', hl', ht2'⟩ =>
        Assn.le_pure_mul ⟨hp', hl', ht2'⟩ (Assn.le_pure_mul ⟨hρ, rfl⟩ le_rfl))
  refine OTri.pure_pre fun ⟨hpart', hle', htag2_2⟩ => ?_
  set ρ₂ := Function.update (Function.update ρ₀ 13 v13) 14 v14
  let col' := writeBackPrefix x.sub χ' x.col m'
  obtain ⟨hag', hH_part', hcard_eq'⟩ := writeBackPrefix_post_props hnd hsub hcol_len hpart'
  let C_td1 := 2300 * m' + 2019
  let F_td_fr := Assn.list eP (edgeCells (toNatEdges x.es)) *
    Assn.free cntBuf (κ + 4 * m') *
    extCufColV cfg vScrP x.n * extCufColE cfg eScrP m' κ *
    extSlack cfg vScrP eScrP x.n m' κ
  let R_tdN : Regs → DictState → Assn := fun _ ds =>
    ⌜dictCleanInv dictH K ds⌝ *
    ($ (2 : ℤ) * (Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP x.sub * Assn.list cP col' *
      Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize x.n) *
      Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m')))
  have hcall_td : OTri O w p
      (fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₂⌝ *
        ($ (C_td1 : ℤ) * extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds₂))
      (.call 15 fTeardown [.reg 3, .reg 4, .reg 5, .reg 9, .reg 11])
      (oOutcomePost R_tdN fun _ _ _ => ⊥) := by
    have hsub_td := OTri.call (O := O) (w := w) (p := p) (r := 15) (f := fTeardown)
      (args := [.reg 3, .reg 4, .reg 5, .reg 9, .reg 11])
      (x := (⟨x, ⟨hsub⟩⟩, κ, mode, dictH, K, χ', ∅, (fun _ => none), vScrP, eScrP))
      (vs := [sP, m', κ, cP, eScrP]) (ρ := ρ₂) (ds := ds₂) (c := 6)
      (F := $ (2 : ℤ) * F_td_fr) hTeardown ?_
    · refine hsub_td.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
      · simp only [OSpec.withCost]
        refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
        have hcr : (C_td1 : ℤ) = (6 : ℤ) + ((2300 * m' + 2000 : ℕ) : ℤ) + 2 + 11 := by
          dsimp only [C_td1]; omega
        rw [hcr, Assn.credits_add, Assn.credits_add, Assn.credits_add]
        have h11 : $ (11 : ℤ) ≤ Assn.gc := fun _ _ h => by
          obtain ⟨rfl, rfl⟩ := h; show (0 : ℤ) ≤ 11; omega
        have hle : Assn.list sP x.sub * Assn.list cP x.col *
            coloringDS w eScrP cCfg G χ' ds₂ *
            uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₂ ≤
            (extendTeardownOSpec w).pre
              (⟨x, ⟨hsub⟩⟩, κ, mode, dictH, K, χ', ∅, (fun _ => none), vScrP, eScrP)
              [sP, m', κ, cP, eScrP] ds₂ := by
          dsimp only [extendTeardownOSpec]
          refine Assn.le_iSup_of sP (Assn.le_iSup_of cP ?_)
          simp only [mul_assoc]
          exact Assn.le_pure_mul ⟨rfl, hcol_len, hm'3, hκ1, hκ2m, htag2_2,
            he_ds9_fit, h72m⟩ le_rfl
        have hsplit_mid : extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds₂ =
            (Assn.list sP x.sub * Assn.list cP x.col *
              coloringDS w eScrP cCfg G χ' ds₂ *
              uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₂) * F_td_fr :=
          assn_shuf_mid_td ..
        rw [hsplit_mid]
        calc ($ (6 : ℤ) * $ ((2300 * m' + 2000 : ℕ) : ℤ) * $ (2 : ℤ) * $ (11 : ℤ)) *
              ((Assn.list sP x.sub * Assn.list cP x.col *
                coloringDS w eScrP cCfg G χ' ds₂ *
                uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₂) * F_td_fr)
            = $ (6 : ℤ) * (($ ((2300 * m' + 2000 : ℕ) : ℤ) *
                (Assn.list sP x.sub * Assn.list cP x.col *
                  coloringDS w eScrP cCfg G χ' ds₂ *
                  uCompDS w uH cCfg uCfg G χ' ∅ (fun _ => none) ds₂)) *
                ($ (2 : ℤ) * F_td_fr)) * $ (11 : ℤ) := by ac_rfl
          _ ≤ (⌜ρ = ρ₂ ∧ ds = ds₂⌝ * $ (6 : ℤ) *
                (($ ((2300 * m' + 2000 : ℕ) : ℤ) *
                  (extendTeardownOSpec w).pre
                    (⟨x, ⟨hsub⟩⟩, κ, mode, dictH, K, χ', ∅, (fun _ => none), vScrP, eScrP)
                    [sP, m', κ, cP, eScrP] ds₂) *
                  ($ (2 : ℤ) * F_td_fr))) * Assn.gc :=
              Assn.mul_le_mul_of_le
                (Assn.mul_le_mul_of_le (Assn.le_pure_mul ⟨hρ, hds⟩ le_rfl)
                  (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hle) le_rfl)) h11
          _ = _ := by ac_rfl
      · refine Assn.iSup_le_iff'.mpr fun v15 => ?_
        rw [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨ho, _⟩ => ?_
        subst ho
        have h0 : ($ (6 - ((argsSize [.reg 3, .reg 4, .reg 5, .reg 9, .reg 11] : ℤ) + 1))) =
            (1 : Assn) := by simp [argsSize, Expr.size]
        rw [h0, one_mul]
        refine le_trans ?_ (Assn.le_mul_gc _)
        simp only [OSpec.withCost, extendTeardownOSpec, oOutcomePost, R_tdN, Assn.iSup_mul]
        refine Assn.iSup_le_iff'.mpr fun sP' => Assn.iSup_le_iff'.mpr fun cP' => ?_
        simp only [mul_assoc]
        refine Assn.pure_mul_le.mpr fun ⟨heq, _, hclean'⟩ => ?_
        simp only [List.cons.injEq, and_true] at heq
        obtain ⟨rfl, _, _, rfl, _⟩ := heq
        refine Assn.le_pure_mul hclean' ?_
        rw [free_split_vert_all cfg vScrP x.n, free_split_edge_all cfg hκ2m eScrP]
        have hmerge := free_merge_setupEdge eScrP m' κ
        rw [← hmerge]
        exact le_of_eq (assn_shuf_td_post ..)
    · refine EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs]))
        (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ₂, ρ₀, argRegs])) EvalsArgsO.nil))))
  have hret_td : OTri O w p R_tdN (.ret (.const 0)) Q_fin := by
    refine OTri.of_regs fun ρ₃ _ => OTri.of_oracle fun ds₃ => ?_
    have hret := OTri.ret (O := O) (w := w) (p := p) (e := .const 0) (v := 0) (ρ := ρ₃)
      (ds := ds₃) (c := 2)
      (H := ⌜dictCleanInv dictH K ds₃⌝ *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP x.sub * Assn.list cP col' *
          Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize x.n) *
          Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m')))
      (EvalsToO.const (by omega))
    refine hret.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_)
    · refine le_trans ?_ (Assn.le_mul_gc _)
      simp only [R_tdN, mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun hρ =>
        Assn.pure_mul_le.mpr fun hclean3 => ?_
      subst hds; subst hρ
      exact Assn.le_pure_mul ⟨rfl, rfl⟩
        (Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul hclean3 le_rfl))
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
        refine Assn.pure_mul_le.mpr fun hclean3 => ?_
        refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
          (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH
            (Assn.le_iSup_of col' ?_))))))
        simp only [Assn.free, mul_assoc]
        exact Assn.le_pure_mul ⟨hargs_eq, rfl, hclean3, hag', hH_part', hcard_eq'.symm ▸ hle'⟩ le_rfl
  have hseq := OTri.seq (O := O) (w := w) (p := p)
    (P := fun ρ ds => ⌜ρ = ρ₂ ∧ ds = ds₂⌝ *
      ($ (C_td1 : ℤ) * extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K χ' ds₂))
    (R := oOutcomePost R_tdN fun _ _ _ => ⊥) (Q := Q_fin)
    hcall_td hret_td (fun _ _ _ => bot_le)
  refine hseq.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  refine le_trans ?_ (Assn.le_mul_gc _)
  refine Assn.pure_mul_le.mpr fun ⟨hρ2, hds2⟩ => ?_
  have hcr : ((2300 * m' + 2020 : ℕ) : ℤ) = (1 : ℤ) + (C_td1 : ℤ) := by simp only [C_td1]; omega
  rw [hcr, Assn.credits_add, mul_assoc]
  exact Assn.mul_le_mul_of_le le_rfl (Assn.le_pure_mul ⟨hρ2, hds2⟩ le_rfl)

/-! ### Shared mode-parametric `OMeetsTail` theorem (`extendCoreProg_omeetsTail`) -/

/-- Shared mode-parametric Lemma 10.2 / A.9 tail theorem on `extendCoreProg`: achieves
`2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf m' ΔH lamInit lam0 - 30` with tail
exponent `lam0 / 200`, leaving 30 steps of headroom for the 1-call simple/multigraph wrappers. -/
theorem extendCoreProg_omeetsTail {mode : PaletteMode} {cfg : ExtendToProgCfg} {K w : ℕ}
    {dp : RDictProcs} {p : Program} {f fSetup fRunLoop fTeardown : ℕ}
    (hf : dp.isHash f = false)
    (hp : p.procs[f]? = some (extendCoreProg fSetup fRunLoop fTeardown))
    (isPriv : ℕ → Bool)
    (hSetup : OMeets (rdictOracle w dp isPriv) w p fSetup
      ((extendSetupOSpec w).withCost fun x _ => 3600 * x.1.1.sub.length + 2200))
    (hRunLoop : OMeetsTail (rdictOracle w dp isPriv) w p fRunLoop (extendToRunLoopOSpec mode cfg w)
      (fun ⟨cCfg, _, _, _, _, Δ, _, lam0, b₀, _, _⟩ _ _ =>
        extendLoopAlpha cfg.cuf cfg.col cCfg.m Δ lam0 b₀ + 70)
      (fun ⟨_, _, _, _, _, _, _, lam0, _, _, _⟩ _ _ => (lam0 : ℝ) / 200))
    (hTeardown : OMeets (rdictOracle w dp isPriv) w p fTeardown
      ((extendTeardownOSpec w).withCost fun x _ => 2300 * x.1.1.sub.length + 2000)) :
    OMeetsTail (rdictOracle w dp isPriv) w p f (extendCoreOSpec mode cfg K w)
      (fun ⟨x, _, _, lam0⟩ _ _ =>
        2 * extendToT0 cfg.D_dec cfg.effConstCuf cfg.col.constUf x.sub.length x.graph.maxDeg
          (x.graph.uncolored (colOfList x.es.length x.col)).card lam0 - 30)
      (fun ⟨_, _, _, lam0⟩ _ _ => (lam0 : ℝ) / 200) := by
  set O := rdictOracle w dp isPriv
  have hO : O.call f = none := rdictOracle_call_of_not_isHash hf
  refine OMeetsTail.of_body hO hp fun ⟨x, κ, μ, lam0⟩ args ds₀ => ?_
  dsimp only [extendCoreOSpec]
  let H := x.graph
  let ΔH := H.maxDeg
  let m' := x.sub.length
  let n := x.n
  let m := x.es.length
  let D_dec := cfg.D_dec
  have hD : 2 ≤ D_dec := cfg.two_le_D_dec
  refine OTriTail.mono_pre (P := fun ρ ds =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, n, m, sP, m', κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m' ≤ K ∧ x.sub.Nodup ∧ (∀ e ∈ x.sub, e < m) ∧
        x.col.length = m ∧ (mode = .simple → H.IsSimple ∧ κ = ΔH + 1 ∧ μ = 1) ∧
        (mode = .multi → κ = ΔH + μ ∧ μ = H.maxMult) ∧ 3 ≤ ΔH ∧ 1 ≤ lam0 ∧
        H.IsPartialColoring κ (colOfList m x.col) ∧
        lam0 < (H.uncolored (colOfList m x.col)).card ∧
        cfg.toExtendToCfg.wordBound n m < 2 ^ w⌝ *
      (⌜ρ = argRegs args ∧ ds = ds₀⌝ *
        extInAssn x eP sP cP *
        Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize n) *
        Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m'))) ?_
    (fun ρ ds => by
      simp only [Assn.mul_iSup]
      refine Assn.iSup_le_iff'.mpr fun eP => Assn.iSup_le_iff'.mpr fun sP =>
        Assn.iSup_le_iff'.mpr fun cP => Assn.iSup_le_iff'.mpr fun vScrP =>
        Assn.iSup_le_iff'.mpr fun eScrP => Assn.iSup_le_iff'.mpr fun dictH => ?_
      refine Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
        (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP (Assn.le_iSup_of dictH ?_)))))
      refine Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => ?_
      subst hds
      simp only [extInAssn, Assn.free, mul_assoc]
      refine Assn.pure_mul_le.mpr fun hfact =>
        Assn.le_pure_mul hfact (Assn.le_pure_mul ⟨hρ, trivial⟩ le_rfl))
  refine OTriTail.exists_pre fun eP => OTriTail.exists_pre fun sP =>
    OTriTail.exists_pre fun cP => OTriTail.exists_pre fun vScrP =>
    OTriTail.exists_pre fun eScrP => OTriTail.exists_pre fun dictH => ?_
  refine OTriTail.pure_pre fun ⟨hargs_eq, hclean, hcapK, hnd, hsub, hcol_len, hSimple, hMulti,
      hΔ3, hlam0_pos, hH_part, hlam_gt, hwb⟩ => ?_
  have hΔ_le_m' : ΔH ≤ m' := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    simpa [hcard] using H.maxDeg_le_card_edges
  have hm'_le_m : m' ≤ m := by
    have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
    have hle : H.edges.card ≤ Fintype.card (Fin m) := Finset.card_le_univ _
    simpa [hcard] using hle
  have hm'_ge3 : 3 ≤ m' := le_trans hΔ3 hΔ_le_m'
  have hn1 : 1 ≤ n := by
    have h0 : 0 < m' := by omega
    have hge := hsub (x.sub[0]'h0) (List.getElem_mem h0)
    have hlt := (x.es[x.sub[0]'h0]'hge).1.isLt
    omega
  have hOk : ExtendModeOk mode (localSubGraph x hsub) n m' κ ΔH μ := by
    cases mode with
    | simple =>
      obtain ⟨hH_simp, hκ, hμ⟩ := hSimple rfl
      exact ⟨localSubGraph_isSimple hnd hsub hH_simp, hκ, hμ, hΔ3, hΔ_le_m',
        fun v hv => localSubGraph_deg_le_maxDeg hnd hsub hv⟩
    | multi =>
      obtain ⟨hκ, hμ⟩ := hMulti rfl
      have hH_ne : H.edges.Nonempty := by
        have hcard : H.edges.card = m' := subEdgeGraph_edges_card hnd hsub
        exact Finset.card_pos.mp (by omega)
      have hμ1 : 1 ≤ μ := hμ ▸ EdgeGraph.one_le_maxMult_of_nonempty hH_ne
      have hμΔ : μ ≤ ΔH := hμ ▸ H.maxMult_le_maxDeg
      exact ⟨hκ, hΔ3, hΔ_le_m', hμ1, hμΔ,
        fun v hv => localSubGraph_deg_le_maxDeg hnd hsub hv,
        fun u v => hμ ▸ localSubGraph_mult_le_maxMult hnd hsub u v⟩
  obtain ⟨_, _, hκ1, _, hκ2m, _⟩ := hOk.bounds
  have hsimpCap : mode = .simple → ∀ v < n, (localSubGraph x hsub).deg v + 1 ≤ κ := by
    intro hm v hv
    subst hm
    obtain ⟨_, hκ, _⟩ := hSimple rfl
    have hdeg : (localSubGraph x hsub).deg v ≤ ΔH := localSubGraph_deg_le_maxDeg hnd hsub hv
    omega
  have hv_ne0 : cfg.toExtendToCfg.vertScratchSize n ≠ 0 := by
    simp only [ExtendToProgCfg.toExtendToCfg, ExtendToProgCfg.toExtendToGenCfg,
      ExtendToGenCfg.toExtendToCfg, ExtendToCfg.vertScratchSize]
    have h4 : 4 * n ≤ (4 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n :=
      Nat.mul_le_mul_right n (by omega)
    omega
  have he_ne0 : cfg.toExtendToCfg.edgeScratchSize m' ≠ 0 := by
    simp only [ExtendToProgCfg.toExtendToCfg, ExtendToProgCfg.toExtendToGenCfg,
      ExtendToGenCfg.toExtendToCfg, ExtendToCfg.edgeScratchSize]
    omega
  refine OTriTail.of_wordFact
    (φ := vScrP + cfg.toExtendToCfg.vertScratchSize n ≤ 2 ^ w ∧
      eScrP + cfg.toExtendToCfg.edgeScratchSize m' ≤ 2 ^ w)
    (fun ρ ds => by
      have hv : WordFact w (Assn.free vScrP (cfg.toExtendToCfg.vertScratchSize n))
          (vScrP + cfg.toExtendToCfg.vertScratchSize n ≤ 2 ^ w) :=
        (WordFact.list (w := w) vScrP
          (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0)).mono
          fun h => by simpa [hv_ne0] using h
      have he : WordFact w (Assn.free eScrP (cfg.toExtendToCfg.edgeScratchSize m'))
          (eScrP + cfg.toExtendToCfg.edgeScratchSize m' ≤ 2 ^ w) :=
        (WordFact.list (w := w) eScrP
          (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)).mono
          fun h => by simpa [he_ne0] using h
      exact ((hv.mul_left _).mul he).mono fun ⟨h1, h2⟩ => ⟨h1, h2⟩)
    fun ⟨hv_fit, he_fit⟩ => ?_
  obtain ⟨hwb_cuf, hwb_col, h4n, h72m, h2m, _, _⟩ := cfg.wordBound_implies hm'_le_m hΔ_le_m' hwb
  have hv3_fit : vScrP + 3 * n ≤ 2 ^ w := by
    have : (4 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n =
        3 * n + (1 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n := by ring
    have hv_e : vScrP + (4 + cfg.cuf.vertArrays + cfg.col.vertArrays) * n ≤ 2 ^ w := hv_fit
    omega
  have he_setup_fit : eScrP + setupEdgeWords m' κ ≤ 2 ^ w := by
    have hsetup_eq : setupEdgeWords m' κ = 54 * m' + 6 * κ + 47 := by
      unfold setupEdgeWords ds9TotalWords coloringScratchWords ucompScratchWords; omega
    have he_e : eScrP + ((66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope) * m' +
        (54 + cfg.cuf.scratchConst + cfg.col.scratchConst)) ≤ 2 ^ w := he_fit
    have h66 : 66 * m' ≤ (66 + cfg.cuf.scratchSlope + cfg.col.scratchSlope) * m' :=
      Nat.mul_le_mul_right m' (by omega)
    omega
  have he_ds9_fit : eScrP + ds9TotalWords m' κ ≤ 2 ^ w := by
    unfold setupEdgeWords at he_setup_fit; omega
  let lamInit := (H.uncolored (colOfList m x.col)).card
  have hlam_eq : ((localSubGraph x hsub).uncolored (localCol x hsub x.col)).card = lamInit :=
    localSubGraph_uncolored_card hnd hsub
  have hlam_le_gam : (lamInit : ℝ) ≤
      (lam0 : ℝ) * extendGamma D_dec ^ extendToMaxIters D_dec lamInit lam0 :=
    lam_le_lam0_mul_gamma_pow hD hlam0_pos hlam_gt
  obtain ⟨b₀, hb₀1, hb₀_le, hlo₀, hhi₀⟩ :=
    exists_bucket_of_gt (extendToMaxIters D_dec lamInit lam0) (by exact_mod_cast hlam_gt) hlam_le_gam
  -- Invoke the three modular step proofs
  have hs1 := extendCore_step1_setup (mode := mode) (cfg := cfg) (K := K) (hsub := hsub)
    (κ := κ) (lam0 := lam0) (eP := eP) (sP := sP) (cP := cP)
    (vScrP := vScrP) (eScrP := eScrP) (dictH := dictH) (ds₀ := ds₀)
    hSetup hclean hcapK hnd hcol_len hm'_ge3 hκ1 hκ2m hH_part hsimpCap h4n h72m h2m
    hv3_fit he_setup_fit
  have hs2 := extendCore_step2_loop (mode := mode) (cfg := cfg) (K := K) (hsub := hsub)
    (κ := κ) (μ := μ) (lam0 := lam0) (b₀ := b₀) (eP := eP) (sP := sP) (cP := cP)
    (vScrP := vScrP) (eScrP := eScrP) (dictH := dictH)
    hRunLoop hOk hn1 hlam0_pos hb₀1
    (hlam_eq ▸ hlam_gt) (hlam_eq ▸ hlo₀) (hlam_eq ▸ hhi₀)
    hwb_cuf hwb_col h4n h72m hv_fit he_fit
  have hs3 := extendCore_step3_teardown (mode := mode) (cfg := cfg) (K := K) (hsub := hsub)
    (κ := κ) (lam0 := lam0) (eP := eP) (sP := sP) (cP := cP)
    (vScrP := vScrP) (eScrP := eScrP) (dictH := dictH)
    hTeardown hargs_eq hnd hcol_len hm'_ge3 hκ1 hκ2m he_ds9_fit h72m
  have hR1_zero : ∀ o ρ ds, Assn.ZeroCredit
      (oOutcomePost (fun ρ ds => ⨆ (v13 : ℕ),
        ⌜ρ = Function.update (argRegs [eP, n, m, sP, m', κ, mode.toNat, ΔH, lam0, cP, vScrP, eScrP, dictH]) 13 v13 ∧
          Tag2EmptyIfMulti mode ds⌝ *
        extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K (localCol x hsub x.col) ds)
        (fun _ _ _ => ⊥) o ρ ds) := by
    intro o ρ ds
    cases o with
    | returned _ => exact fun _ _ h => False.elim h
    | normal =>
      exact Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
          (zeroCredit_extMidState mode cfg w x hsub κ eP sP cP vScrP eScrP dictH K
            (localCol x hsub x.col) ds)
  have hQ_zero : ∀ o ρ ds, Assn.ZeroCredit
      ((fun (o : Outcome) (_ : Regs) (ds' : DictState) =>
        ⨆ (eP' : ℕ) (sP' : ℕ) (cP' : ℕ) (vScrP' : ℕ) (eScrP' : ℕ) (dictH' : ℕ) (col' : List ℕ),
          ⌜args = [eP', n, m, sP', m', κ, mode.toNat, ΔH, lam0, cP', vScrP', eScrP', dictH'] ∧
            o.value = 0 ∧
            dictCleanInv dictH' K ds' ∧ AgreeOutsideSub x.sub x.col col' ∧
            H.IsPartialColoring κ (colOfList m col') ∧
            (H.uncolored (colOfList m col')).card ≤ lam0⌝ *
          Assn.list eP' (edgeCells (toNatEdges x.es)) *
          Assn.list sP' x.sub *
          Assn.list cP' col' *
          Assn.list vScrP' (List.replicate (cfg.toExtendToCfg.vertScratchSize n) 0) *
          Assn.list eScrP' (List.replicate (cfg.toExtendToCfg.edgeScratchSize m') 0)) o ρ ds) := by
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
  have hloop_pos : 0 < extendLoopAlpha cfg.cuf cfg.col m' ΔH lam0 b₀ + 78 := by
    have := extendLoopAlpha_pos cfg.cuf cfg.col m' ΔH lam0 b₀; linarith
  have h23 := OTriTail.seq_det_right hloop_pos hs2 hs3 hQ_zero (fun _ _ _ => bot_le)
  have h123 := OTriTail.seq_det_left (by positivity) hs1 hR1_zero h23 (fun _ _ _ => bot_le)
  refine h123.conseq (fun ρ ds => ?_) (fun _ _ _ => Assn.le_mul_gc _) ?_ le_rfl
  · rw [hargs_eq]; exact Assn.le_mul_gc _
  · have hD_setup :
        (60 * (m' : ℝ) + 60) + 78 + (((2300 * m' + 2020) + 1 : ℕ) : ℝ) +
            (((3600 * m' + 2220) + 1 : ℕ) : ℝ) + 30 ≤
          (extendSetupDetSlope : ℝ) * (m' : ℝ) := by
      unfold extendSetupDetSlope
      have hm3R : (3 : ℝ) ≤ (m' : ℝ) := by exact_mod_cast hm'_ge3
      push_cast; linarith
    have htot := cfg.total_alpha_le_two_T0 hΔ3 hΔ_le_m' hlam0_pos hlam_gt hb₀1 hb₀_le hlo₀ hD_setup
    have heq :
        extendLoopAlpha cfg.cuf cfg.col m' ΔH lam0 b₀ + 78 +
            (((2300 * m' + 2020) + 1 : ℕ) : ℝ) + (((3600 * m' + 2220) + 1 : ℕ) : ℝ) + 30 =
          (extendToScaleConst D_dec : ℝ) *
            ((4 : ℝ) + ∑ b ∈ Finset.Icc 1 b₀,
              ((4 : ℝ) + (2 * ((cfg.col.constUf : ℝ) * (m' : ℝ)) +
                (cfg.cuf.constCuf : ℝ) * (ΔH : ℝ) * ((lam0 : ℝ) * extendGamma D_dec ^ b) +
                (2 * (cfg.cuf.constCuf : ℝ) + (extendIterDetSlope : ℝ) - 10) * (m' : ℝ)))) +
            ((60 * (m' : ℝ) + 60) + 78 + (((2300 * m' + 2020) + 1 : ℕ) : ℝ) +
              (((3600 * m' + 2220) + 1 : ℕ) : ℝ) + 30) := by
      unfold extendLoopAlpha extendIterAlpha D_dec ExtendToProgCfg.D_dec; ring
    linarith

end Vizing.ExtendProg
