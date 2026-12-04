module

public import Vizing.AppCProg.LemmaC2Prog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Lemma C.2 on WordRAM programs (`multiLemmaC2Prog`)

Implements the multigraph counterpart of **Lemma C.2 (`small-delta.tex:109-123`)**:

* `multiLemmaC2Prog`: calls `lemmaC2CheckProg` to count uncolored edges and compute
  `lam0 = smallDeltaProgLam0 n m Δ`, and if `0 < lam0` (meaning `lam0 < lam1`), invokes the
  general Lemma A.9 multigraph `Extend-To` callee `multiExtP`.
* `multiLemmaC2OSpec`, `multiLemmaC2ProgBudget`, and `multiLemmaC2Prog_omeetsP`: proves `OMeetsP`
  for every `d : ℕ` with budget `O_d(m · (log₂ Δ + 1) + 1)` and failure probability at most
  `((max n 2) ^ (d + 3))⁻¹` via `MultiExtendToGenMeetsTail`, `extendToT0Gen_antitone_lam0`, and
  `lemma_C_2_whp_arith_gen`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-- **Multigraph Lemma C.2 procedure (`small-delta.tex:109-123`)**:
calls `checkP` to count uncolored edges and compute `lam0 = smallDeltaProgLam0 n m Δ`; if
`lam0 < lam1`, invokes the general Lemma A.9 multigraph `Extend-To` callee `multiExtP`. -/
wram_def multiLemmaC2Prog (checkP multiExtP : ℕ)
    (edges, n, m, sub, Delta, mu, col, vScr, eScr, dictH) {
  lam0 := checkP(n, m, Delta, col)
  if 0 < lam0 {
    r := multiExtP(edges, n, m, sub, m, Delta, mu, lam0, col, vScr, eScr, dictH)
  }
  return 0
}

/-- Separation-logic `OSpec` for multigraph Lemma C.2 (`multiLemmaC2Prog`), under the
static shared-dictionary invariant `dictCleanInv dictH K`. -/
def multiLemmaC2OSpec (cfg : MultiExtendToGenCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState LemmaC2Input where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length + cfg.dictCapConst ≤ K ∧
        2 ≤ x.n ∧
        x.n ≤ 2 * x.es.length ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length x.col) ∧
        (G.uncolored (colOfList x.es.length x.col)).card ≤ ceilDiv x.es.length Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList x.es.length x.col)).card = 0) ∧
        cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w ∧
        2 * x.es.length + x.n + 35 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range x.es.length) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.es.length) 0)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length col') ∧
        (G.uncolored (colOfList x.es.length col')).card ≤
          smallDeltaProgLam0 x.n x.es.length Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList x.es.length col')).card = 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range x.es.length) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.es.length) 0)

/-- Time budget of `multiLemmaC2Prog` at failure parameter `d : ℕ` (`O_d(m · (log₂ Δ + 1) + 1)`). -/
def multiLemmaC2ProgBudget (cfg : MultiExtendToGenCfg) (d m Δ : ℕ) : ℕ :=
  (lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) + 100) *
    (m * (Nat.log 2 Δ + 1) + 1) + 2000

private def extC2MultiOSpec (cfg : MultiExtendToGenCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState LemmaC2Input where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam0 := smallDeltaProgLam0 x.n x.es.length Δ
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.es.length, Δ, μ, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * x.es.length + cfg.dictCapConst ≤ K ∧
        2 ≤ x.n ∧
        x.n ≤ 2 * x.es.length ∧
        3 ≤ Δ ∧
        x.col.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length x.col) ∧
        lam0 < (G.uncolored (colOfList x.es.length x.col)).card ∧
        (G.uncolored (colOfList x.es.length x.col)).card ≤ ceilDiv x.es.length Δ ∧
        cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range x.es.length) *
      Assn.list cP x.col *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.es.length) 0)
  post := fun x args _ _ ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let lam0 := smallDeltaProgLam0 x.n x.es.length Δ
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, x.es.length, sP, x.es.length, Δ, μ, lam0, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds' ∧
        col'.length = x.es.length ∧
        G.IsPartialColoring (Δ + μ) (colOfList x.es.length col') ∧
        (G.uncolored (colOfList x.es.length col')).card ≤ lam0⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range x.es.length) *
      Assn.list cP col' *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.es.length) 0)

private theorem extC2Multi_post_mono {cfg : MultiExtendToGenCfg} {K : ℕ}
    {w : ℕ} {x : LemmaC2Input} {args : List ℕ} {ds₀ : DS9.DictState}
    (hcol : x.col.length = x.es.length) (v : ℕ) (ds' : DS9.DictState) :
    let extIn : ExtendToInput := ⟨x.n, x.es, x.hloop, List.range x.es.length, x.col⟩
    let lam0 := smallDeltaProgLam0 x.n x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg
    (multiExtendToGenOSpec cfg K w).post (extIn, lam0) args ds₀ v ds' ≤
      (extC2MultiOSpec cfg K w).post x args ds₀ v ds' * Assn.gc := by
  intro extIn lam0 h' c' hp'
  have hgraph_eq : extIn.graph = EdgeGraph.ofEdgeList x.es x.hloop :=
    subEdgeGraph_range_eq_ofEdgeList x.es x.hloop
  obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hp'
  obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
  obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
  obtain ⟨vScrP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
  obtain ⟨eScrP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
  obtain ⟨dictH', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
  obtain ⟨col', p7⟩ := (Assn.iSup_apply _ _ _).mp p6
  simp only [mul_assoc, extIn, hgraph_eq, List.length_range] at p7
  obtain ⟨⟨ha', hDs', hagr, hpart', hunc'⟩, hheap'⟩ := Assn.pure_mul_apply.mp p7
  refine Assn.le_mul_gc _ h' c' ?_
  dsimp only [extC2MultiOSpec]
  refine (Assn.iSup_apply _ _ _).mpr ⟨eP', (Assn.iSup_apply _ _ _).mpr ⟨sP',
    (Assn.iSup_apply _ _ _).mpr ⟨cP', (Assn.iSup_apply _ _ _).mpr ⟨vScrP',
    (Assn.iSup_apply _ _ _).mpr ⟨eScrP', (Assn.iSup_apply _ _ _).mpr ⟨dictH',
    (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩⟩⟩⟩⟩⟩
  simp only [mul_assoc]
  exact Assn.pure_mul_apply.mpr ⟨⟨ha', hDs', hagr.1.symm.trans hcol, hpart', hunc'⟩, hheap'⟩

private theorem extC2Multi_omeetsP {cfg : MultiExtendToGenCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {multiExtP : ℕ}
    (hext : MultiExtendToGenMeetsTail cfg K O w p multiExtP) (d : ℕ) :
    OMeetsP O w p multiExtP
      ((extC2MultiOSpec cfg K w).withCost fun x _ =>
        lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf *
          (d + 3) * (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  unfold MultiExtendToGenMeetsTail OMeetsTail at hext
  unfold OMeetsP
  cases hO : O.call multiExtP with
  | some fn =>
    simp only [hO] at hext ⊢
    intro x args ds h hf c hpre hd hok mem hin hmem hargs
    set G := EdgeGraph.ofEdgeList x.es x.hloop
    set Δ := G.maxDeg
    set lam0 := smallDeltaProgLam0 x.n x.es.length Δ
    set T := lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf *
      (d + 3) * (x.es.length * (Nat.log 2 Δ + 1) + 1)
    set extIn : ExtendToInput := ⟨x.n, x.es, x.hloop, List.range x.es.length, x.col⟩
    have hgraph_eq : extIn.graph = G := subEdgeGraph_range_eq_ofEdgeList x.es x.hloop
    have hpre' : (extC2MultiOSpec cfg K w).pre x args ds h (c - (T : ℤ)) :=
      Assn.mul_credits_apply.mp hpre
    have hzc : Assn.ZeroCredit ((extC2MultiOSpec cfg K w).pre x args ds) := by
      refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
      simp only [mul_assoc]
      exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
            (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
              (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)))))
    have hcT : c - (T : ℤ) = 0 := hzc h (c - (T : ℤ)) hpre'
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre'
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨⟨hargs', hDs, hKcap, hn2, hnm, hΔ3, hcol, hpart, hlam_gt, hlam_hi, hwb⟩, hheap⟩ :=
      Assn.pure_mul_apply.mp h6
    have hpre_gen : (multiExtendToGenOSpec cfg K w).pre (extIn, lam0) args ds h 0 := by
      dsimp only [multiExtendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc, extIn, hgraph_eq, List.length_range]
      exact Assn.pure_mul_apply.mpr ⟨⟨hargs', hDs, hKcap, List.nodup_range,
        fun e he => List.mem_range.mp he, hcol, hΔ3,
        one_le_smallDeltaProgLam0 _ _ _, hpart, hlam_gt, hwb⟩, hcT ▸ hheap⟩
    obtain ⟨_, v, ds', hfn, hv, h', hpost, hd', hin', hok'⟩ :=
      hext (extIn, lam0) args ds h hf 0 le_rfl hpre_gen hd hok mem hin hmem hargs
    refine ⟨v, ds', hfn, hv, h', 0, ?_, hd', hin', hok', by omega⟩
    rw [← Assn.mul_gc_mul_gc]
    exact Assn.mul_le_mul_of_le (extC2Multi_post_mono hcol v ds') le_rfl h' 0 hpost
  | none =>
    simp only [hO] at hext ⊢
    obtain ⟨body, hproc, htri⟩ := hext
    refine ⟨body, hproc, fun x args ds₀ st ds h hf c hpre hd hin hok hw => ?_⟩
    set G := EdgeGraph.ofEdgeList x.es x.hloop
    set Δ := G.maxDeg
    set lam0 := smallDeltaProgLam0 x.n x.es.length Δ
    set T := lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf *
      (d + 3) * (x.es.length * (Nat.log 2 Δ + 1) + 1)
    set extIn : ExtendToInput := ⟨x.n, x.es, x.hloop, List.range x.es.length, x.col⟩
    have hgraph_eq : extIn.graph = G := subEdgeGraph_range_eq_ofEdgeList x.es x.hloop
    obtain ⟨⟨hρ, hds⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hpre
    have hpre0 : (extC2MultiOSpec cfg K w).pre x args ds₀ h (c - (T : ℤ)) :=
      Assn.mul_credits_apply.mp hpre_c
    have hzc : Assn.ZeroCredit ((extC2MultiOSpec cfg K w).pre x args ds₀) := by
      refine Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ =>
        Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_iSup fun _ => ?_
      simp only [mul_assoc]
      exact Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
            (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
              (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)))))
    have hcT : c - (T : ℤ) = 0 := hzc h (c - (T : ℤ)) hpre0
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨⟨hargs', hDs, hKcap, hn2, hnm, hΔ3, hcol, hpart, hlam_gt, hlam_hi, hwb⟩, hheap⟩ :=
      Assn.pure_mul_apply.mp h6
    have hΔ3' : 3 ≤ Δ := hΔ3
    have hΔm : Δ ≤ x.es.length := by
      have hcard : G.edges.card = x.es.length := by simp [G, EdgeGraph.ofEdgeList]
      simpa [hcard] using G.maxDeg_le_card_edges
    have hlam0_ge : smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ ≤ lam0 :=
      smallDeltaLam0_le_progLam0 hn2 (by omega)
    have hlam_gt_model : smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ <
        (G.uncolored (colOfList x.es.length x.col)).card := lt_of_le_of_lt hlam0_ge hlam_gt
    have harith := lemma_C_2_whp_arith_gen (c := MSVAProg.lemmaC4Exp) (cufDenom := cfg.cufDenom)
      (D_dec := cfg.D_dec) (constCuf := cfg.constCuf) (constUf := cfg.constUf) (d := d + 1)
      (by decide) cfg.hD hn2 hnm (by omega) hΔm hlam_hi hlam_gt_model
    set δ : ℝ := 400 * (((d + 1) + 2 : ℕ) : ℝ)
    have hpre_gen : (⌜st.regs = argRegs args ∧ ds = ds₀⌝ *
        (multiExtendToGenOSpec cfg K w).pre (extIn, lam0) args ds₀) h 0 := by
      refine Assn.pure_mul_apply.mpr ⟨⟨hρ, hds⟩, ?_⟩
      dsimp only [multiExtendToGenOSpec]
      refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc, extIn, hgraph_eq, List.length_range]
      exact Assn.pure_mul_apply.mpr ⟨⟨hargs', hDs, hKcap, List.nodup_range,
        fun e he => List.mem_range.mp he, hcol, hΔ3',
        one_le_smallDeltaProgLam0 _ _ _, hpart, hlam_gt, hwb⟩, hcT ▸ hheap⟩
    have htail := htri (extIn, lam0) args ds₀ st ds h hf 0 le_rfl hpre_gen hd hin hok hw δ harith.1
    have hT0_anti :
        extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf
          extIn.sub.length extIn.graph.maxDeg
          (extIn.graph.uncolored (colOfList extIn.es.length extIn.col)).card lam0 ≤
        extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf x.es.length Δ
          (G.uncolored (colOfList x.es.length x.col)).card
          (smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ) := by
      rw [hgraph_eq]; simp only [extIn, List.length_range]
      exact extendToT0Gen_antitone_lam0 cfg.hD (one_le_smallDeltaLam0 _ _ _ _) hlam0_ge
    have hBT : (1 + δ) *
        (2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf
          extIn.sub.length extIn.graph.maxDeg
          (extIn.graph.uncolored (colOfList extIn.es.length extIn.col)).card lam0) ≤
        (T + 1 : ℕ) := by
      have h1 : (1 + δ) *
          (2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf
            extIn.sub.length extIn.graph.maxDeg
            (extIn.graph.uncolored (colOfList extIn.es.length extIn.col)).card lam0) ≤
          (1 + δ) *
          (2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf x.es.length Δ
            (G.uncolored (colOfList x.es.length x.col)).card
            (smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith [harith.1])
      have h2 : (1 + δ) *
          (2 * extendToT0Gen cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf x.es.length Δ
            (G.uncolored (colOfList x.es.length x.col)).card
            (smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ)) ≤ (T : ℝ) := by
        have h3 := harith.2.2.2
        have hrew : ((lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec
            cfg.constCuf cfg.constUf * (d + 1 + 2) : ℕ) : ℝ) *
            ((x.es.length * (Nat.log 2 Δ + 1) + 1 : ℕ) : ℝ) = (T : ℝ) := by
          dsimp only [T]; push_cast; ring
        linarith
      push_cast; linarith
    have htail_le : ENNReal.ofReal (Real.exp (-δ * ((lam0 : ℝ) / 200))) ≤
        (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹ := by
      have hexp_le : Real.exp (-δ * ((lam0 : ℝ) / 200)) ≤
          Real.exp (-(δ * (smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ : ℝ) / 200)) := by
        apply Real.exp_le_exp.mpr
        have hlam0R : (smallDeltaLam0 MSVAProg.lemmaC4Exp x.n x.es.length Δ : ℝ) ≤ (lam0 : ℝ) := by
          exact_mod_cast hlam0_ge
        have hδpos : 0 < δ := harith.1
        nlinarith
      have hreal_le : Real.exp (-δ * ((lam0 : ℝ) / 200)) ≤
          (((max x.n 2 : ℕ) : ℝ) ^ (d + 3))⁻¹ := by
        have h := harith.2.1
        have hpow_eq : d + 1 + 2 = d + 3 := by omega
        rw [hpow_eq] at h
        exact le_trans hexp_le h
      have hcast : ENNReal.ofReal ((((max x.n 2 : ℕ) : ℝ) ^ (d + 3))⁻¹) =
          (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹ := by
        have hpos : (0 : ℝ) < ((max x.n 2 : ℕ) : ℝ) ^ (d + 3) :=
          pow_pos (Nat.cast_pos.mpr (by omega)) (d + 3)
        rw [ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_pow (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      rw [← hcast]
      exact ENNReal.ofReal_le_ofReal hreal_le
    have hok_gen := coins_not_oEndsOk_of_costOfO_le hBT (by omega : (T : ℤ) ≤ c)
      (le_trans htail htail_le)
    refine le_trans (measure_mono ?_) hok_gen
    intro ω hnot hend
    exact hnot (hend.mono_post fun (o : Outcome) (_ : Regs) (ds' : DS9.DictState) =>
      extC2Multi_post_mono hcol o.value ds')

/-- **Multigraph Lemma C.2 on WordRAM programs (`OMeetsP` for every `d : ℕ`)**:
runs `lemmaC2CheckProg` and, if `lam0 < lam1`, invokes the general Lemma A.9 callee `multiExtP`,
preserving the static shared-dictionary invariant `dictCleanInv dictH K`.

Departure from the paper: Assumes no isolated vertices (`n ≤ 2 m`) in `multiLemmaC2OSpec` so
that `λ₀ = Θ(m log n / n) = Ω(log n)` and `exp(-Θ(m log n) / n) = 1 / poly(n)` in
`small-delta.tex:41` hold within `O(m log Δ)` time (in place of the paper's implicit
`m = Ω(n)` at `small-delta.tex:41` and explicit `m ≥ n` at `small-delta.tex:83`). See
`corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem multiLemmaC2Prog_omeetsP {cfg : MultiExtendToGenCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f checkP multiExtP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (multiLemmaC2Prog checkP multiExtP))
    (hcheck : MeetsPriv w p checkP ((lemmaC2CheckSpec w).withCost fun x _ => lemmaC2CheckCost x.1 x.2.1))
    (hno_check : p.NoOracle O checkP)
    (hext : MultiExtendToGenMeetsTail cfg K O w p multiExtP)
    (d : ℕ) :
    OMeetsP O w p f
      ((multiLemmaC2OSpec cfg K w).withCost fun x _ =>
        multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  have hcheckO := hcheck.toOracle (O := O) hno_check
  have hextP := extC2Multi_omeetsP hext d
  unfold OMeetsP; rw [hOf]
  refine ⟨multiLemmaC2Prog checkP multiExtP, hp, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  let m := x.es.length
  let B := multiLemmaC2ProgBudget cfg d m Δ
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (vScrP : ℕ) (eScrP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, μ, cP, vScrP, eScrP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m + cfg.dictCapConst ≤ K ∧
        2 ≤ x.n ∧ x.n ≤ 2 * m ∧ x.col.length = m ∧
        G.IsPartialColoring (Δ + μ) (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ ceilDiv m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m x.col)).card = 0) ∧
        cfg.toExtendToCfg.wordBound x.n m < 2 ^ w ∧
        2 * m + x.n + 35 < 2 ^ w⌝ *
      (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
         Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0)))) ?_ ?_
  · refine OTriP.exists_pre fun eP => OTriP.exists_pre fun sP => OTriP.exists_pre fun cP =>
      OTriP.exists_pre fun vScrP => OTriP.exists_pre fun eScrP => OTriP.exists_pre fun dictH =>
      OTriP.pure_pre ?_
    rintro ⟨rfl, hDs, hKcap, hn2, hnm, hcol_len, hpart, hlam_hi, hbase, hwb, hwb2⟩
    set H_fr : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0)
    have hcnt_eq : x.col.count 0 = (G.uncolored (colOfList m x.col)).card :=
      (card_uncolored_ofEdgeList_eq_count_zero hcol_len).symm
    have hpos_cond : x.col.count 0 ≠ 0 → 2 ≤ x.n ∧ 1 ≤ Δ ∧ Δ ≤ m := by
      intro hne
      have hΔ3 : 3 ≤ Δ := by by_contra hlt; exact hne (by rw [hcnt_eq]; exact hbase (by omega))
      have hΔm : Δ ≤ m := by
        have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
        simpa [hcard] using G.maxDeg_le_card_edges
      omega
    have hchk_le : lemmaC2CheckCost x.n m ≤ 90 * m + 1700 := by
      unfold lemmaC2CheckCost countUncolCost smallDeltaLam0Cost
      have hlog := nat_log_max_two_le_two_mul_m_add_one hnm
      omega
    set T_ext := lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec
      cfg.constCuf cfg.constUf * (d + 3) * (m * (Nat.log 2 Δ + 1) + 1)
    have hB_ge : (lemmaC2CheckCost x.n m : ℤ) + (T_ext : ℤ) + 60 ≤ (B : ℤ) := by
      have hm_le : m ≤ m * (Nat.log 2 Δ + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos _)
      have h1 : B = T_ext + 100 * (m * (Nat.log 2 Δ + 1) + 1) + 2000 := by
        dsimp only [B, multiLemmaC2ProgBudget, T_ext]; ring
      omega
    set ρ₀ := argRegs [eP, x.n, m, sP, Δ, μ, cP, vScrP, eScrP, dictH]
    have hev1 : EvalsArgsO O.isPriv w ρ₀
        ((((lemmaC2CheckSpec w).withCost fun y _ => lemmaC2CheckCost y.1 y.2.1).toOSpec DS9.DictState).pre
          (x.n, m, Δ, x.col) [x.n, m, Δ, cP] ds₀ * H_fr)
        [.reg 1, .reg 2, .reg 4, .reg 6] [x.n, m, Δ, cP] :=
      evalsArgsO_regs [1, 2, 4, 6] [x.n, m, Δ, cP] (by simp [ρ₀, argRegs])
    have hstep1 := OTriP.of_otri (OTri.call (O := O) (w := w) (p := p) (r := 10)
      (f := checkP) (args := [.reg 1, .reg 2, .reg 4, .reg 6])
      (x := (x.n, m, Δ, x.col)) (vs := [x.n, m, Δ, cP]) (ρ := ρ₀) (ds := ds₀)
      (c := (B : ℤ) - (lemmaC2CheckCost x.n m : ℤ) - 1) (F := H_fr) hcheckO hev1)
    unfold multiLemmaC2Prog
    refine (OTriP.seq (δ₁ := 0) (δ₂ := ε) (R := fun o ρ' ds' =>
      ⨆ v, ⌜o = .normal ∧ ρ' = Function.update ρ₀ 10 v⌝ *
        $ ((B : ℤ) - (lemmaC2CheckCost x.n m : ℤ) - 1 - (argsSize [.reg 1, .reg 2, .reg 4, .reg 6] + 1)) *
        ((((lemmaC2CheckSpec w).withCost fun y _ => lemmaC2CheckCost y.1 y.2.1).toOSpec DS9.DictState).post
          (x.n, m, Δ, x.col) [x.n, m, Δ, cP] ds₀ v ds' * H_fr))
      hstep1 ?_ (fun _ _ _ => callPost_returned_le)).conseq
      (fun ρ' ds' h c' hx => Assn.le_mul_gc _ h c' ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · refine OTriP.exists_pre fun lam0 => ?_
      set ρ₁ := Function.update ρ₀ 10 lam0
      let c₁ : ℤ := (B : ℤ) - (lemmaC2CheckCost x.n m : ℤ) - 1 -
        (argsSize [.reg 1, .reg 2, .reg 4, .reg 6] + 1)
      have hargSz1 : argsSize [.reg 1, .reg 2, .reg 4, .reg 6] = 4 := by simp [argsSize, Expr.size]
      have hc₁_ge : (T_ext : ℤ) + 50 ≤ c₁ := by dsimp only [c₁]; rw [hargSz1]; omega
      refine OTriP.mono_pre (P := fun ρ' ds' =>
        ⌜(lam0 = 0 → x.col.count 0 ≤ smallDeltaProgLam0 x.n m Δ) ∧
          (lam0 ≠ 0 → lam0 = smallDeltaProgLam0 x.n m Δ ∧
            smallDeltaProgLam0 x.n m Δ < x.col.count 0 ∧ 0 < x.col.count 0)⌝ *
        ($ 1 * (⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ (c₁ - 1) *
          (Assn.list cP x.col * H_fr)))) ?_ ?_
      · refine OTriP.pure_pre fun ⟨hlam0_zero, hlam0_nz⟩ => ?_
        set H_all : Assn := Assn.list cP x.col * H_fr
        have hcond_eval : EvalsToO O.isPriv w ρ₁ H_all (.bin .lt (.const 0) (.reg 10))
            (if 0 < lam0 then 1 else 0) := by
          have h0 : EvalsToO O.isPriv w ρ₁ H_all (.const 0) 0 := EvalsToO.const (by omega)
          have h10 : EvalsToO O.isPriv w ρ₁ H_all (.reg 10) lam0 := by
            simpa [ρ₁] using EvalsToO.reg (isPriv := O.isPriv) (w := w) (ρ := ρ₁) (H := H_all) 10
          have hb := EvalsToO.bin (op := .lt) h0 h10
            (by simp only [BinOp.eval]; split_ifs <;> omega)
          simpa [BinOp.eval] using hb
        refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0)
          (R := fun ρ' ds' =>
            ⨆ (col' : List ℕ),
              ⌜dictCleanInv dictH K ds' ∧ col'.length = m ∧
                G.IsPartialColoring (Δ + μ) (colOfList m col') ∧
                (G.uncolored (colOfList m col')).card ≤ smallDeltaProgLam0 x.n m Δ ∧
                (Δ ≤ 2 → (G.uncolored (colOfList m col')).card = 0)⌝ *
              (⌜ρ' = ρ' ∧ ds' = ds'⌝ * $ 5 *
                (Assn.list cP col' * H_fr)))
          (OTriP.cond hcond_eval ?_ ?_) ?_).mono_bound (by simp)
        · intro hv_nz
          have hlam0_pos : lam0 ≠ 0 := by split_ifs at hv_nz with h <;> omega
          obtain ⟨hlam0_eq, hlam_gt_cnt, hcnt_pos⟩ := hlam0_nz hlam0_pos
          have hlam_gt : smallDeltaProgLam0 x.n m Δ < (G.uncolored (colOfList m x.col)).card := by
            rwa [← hcnt_eq]
          have hΔ3 : 3 ≤ Δ := by
            by_contra hlt; have := hbase (by omega); omega
          set es_ext : List Expr :=
            [.reg 0, .reg 1, .reg 2, .reg 3, .reg 2, .reg 4, .reg 5, .reg 10, .reg 6, .reg 7, .reg 8, .reg 9]
          set args_ext : List ℕ :=
            [eP, x.n, m, sP, m, Δ, μ, smallDeltaProgLam0 x.n m Δ, cP, vScrP, eScrP, dictH]
          have hev_ext : EvalsArgsO O.isPriv w ρ₁
              (((extC2MultiOSpec cfg K w).withCost fun y _ =>
                lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec
                  cfg.constCuf cfg.constUf * (d + 3) *
                  (y.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg + 1) + 1)).pre
                x args_ext ds₀ * 1) es_ext args_ext :=
            evalsArgsO_regs [0, 1, 2, 3, 2, 4, 5, 10, 6, 7, 8, 9] args_ext (by
              simp [ρ₁, ρ₀, argRegs, args_ext, hlam0_eq])
          have hargSz2 : argsSize es_ext = 12 := by simp [es_ext, argsSize, Expr.size]
          have hcall_ext := OTriP.call (O := O) (w := w) (p := p) (r := 11) (f := multiExtP)
            (args := es_ext) (x := x) (vs := args_ext) (ρ := ρ₁) (ds := ds₀)
            (c := c₁ - 1 - (Expr.size (.bin .lt (.const 0) (.reg 10)) + 1) - (T_ext : ℤ))
            (F := 1) hextP hev_ext
          refine hcall_ext.conseq (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_) le_rfl
          · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            refine Assn.le_mul_gc _ h' c' ?_
            refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
            rw [mul_one]
            refine Assn.mul_credits_apply.mpr ?_
            dsimp only [extC2MultiOSpec]
            refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
              (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
              (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
            simp only [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs, hKcap, hn2, hnm, hΔ3, hcol_len, hpart,
              hlam_gt, hlam_hi, hwb⟩, ?_⟩
            have hrearr : Assn.list eP (edgeCells (toNatEdges x.es)) *
                (Assn.list sP (List.range m) *
                  (Assn.list cP x.col *
                    (Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0)))) =
                H_all := by dsimp only [H_all, H_fr]; ac_rfl
            rw [hrearr]
            have hc_eq : c' - (c₁ - 1 - (Expr.size (.bin .lt (.const 0) (.reg 10)) + 1) - (T_ext : ℤ)) -
                ((lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf *
                  ((d + 3) * (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)) : ℕ) : ℤ) =
                c' - (c₁ - 1 - (Expr.size (.bin .lt (.const 0) (.reg 10)) + 1)) := by
              dsimp only [T_ext]; push_cast; ring
            exact (congrArg (H_all h') hc_eq).mpr hH
          · obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
            obtain ⟨⟨ho, rfl⟩, hpost_all⟩ := Assn.pure_credits_apply.mp hv
            rw [mul_one] at hpost_all
            obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hpost_all
            obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
            obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
            obtain ⟨vScrP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
            obtain ⟨eScrP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
            obtain ⟨dictH', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
            obtain ⟨col', p7⟩ := (Assn.iSup_apply _ _ _).mp p6
            simp only [mul_assoc] at p7
            obtain ⟨⟨hargs_eq, hDs', hcol', hpart', hunc'⟩, hheap'⟩ := Assn.pure_mul_apply.mp p7
            simp only [args_ext, List.cons.injEq] at hargs_eq
            rcases hargs_eq with ⟨rfl, -, -, rfl, -, -, -, -, rfl, rfl, rfl, rfl, -⟩
            have hrearr' : Assn.list eP (edgeCells (toNatEdges x.es)) *
                (Assn.list sP (List.range m) *
                  (Assn.list cP col' *
                    (Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                      Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0)))) =
                Assn.list cP col' * H_fr := by dsimp only [H_fr]; ac_rfl
            rw [hrearr'] at hheap'
            have hc_rem : 5 ≤ c₁ - 1 - (Expr.size (.bin .lt (.const 0) (.reg 10)) + 1) -
                (T_ext : ℤ) - (argsSize es_ext + 1) := by
              rw [hargSz2]; simp [Expr.size]; omega
            rw [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
            refine Assn.mul_le_mul_of_le (Assn.le_iSup_of col' le_rfl) le_rfl _ _ ?_
            rw [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨⟨hDs', hcol', hpart', hunc', fun h2 => by omega⟩, ?_⟩
            rw [mul_assoc, mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
            rw [← mul_assoc]
            exact credits_le_mul_gc hc_rem hheap'
        · intro hv0
          have hlam0_z : lam0 = 0 := by split_ifs at hv0 with h; omega
          have hunc_le : (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ := by
            rw [← hcnt_eq]; exact hlam0_zero hlam0_z
          refine otriP_nop.conseq (fun ρ' ds' => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_)
            zero_le
          obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          have hc_rem : 5 ≤ c₁ - 1 - (Expr.size (.bin .lt (.const 0) (.reg 10)) + 1) - 1 := by
            simp [Expr.size]; omega
          rw [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
          refine Assn.mul_le_mul_of_le (Assn.le_iSup_of x.col le_rfl) le_rfl _ _ ?_
          rw [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨hDs, hcol_len, hpart, hunc_le, hbase⟩, ?_⟩
          rw [mul_assoc, mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          rw [← mul_assoc]
          exact credits_le_mul_gc hc_rem hH
        · refine OTriP.exists_pre fun col' => OTriP.of_regs fun ρf _ => OTriP.of_oracle fun dsf => ?_
          refine OTriP.mono_pre (P := fun ρ' ds' =>
            ⌜dictCleanInv dictH K dsf ∧ col'.length = m ∧
              G.IsPartialColoring (Δ + μ) (colOfList m col') ∧
              (G.uncolored (colOfList m col')).card ≤ smallDeltaProgLam0 x.n m Δ ∧
              (Δ ≤ 2 → (G.uncolored (colOfList m col')).card = 0)⌝ *
            (⌜ρ' = ρf ∧ ds' = dsf⌝ * $ 5 * (Assn.list cP col' * H_fr))) ?_ ?_
          · refine OTriP.pure_pre fun ⟨hDs', hcol', hpart', hunc', hbase'⟩ => ?_
            refine (otriP_ret_const_zero (O := O) (w := w) (p := p) (ρ₀ := ρf) (ds₀ := dsf)
              (c := 5) (H := Assn.list cP col' * H_fr) (by omega)).conseq
              (fun ρ' ds' => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
            obtain ⟨⟨rfl, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            dsimp only [multiLemmaC2OSpec, Outcome.value]
            refine Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP (Assn.le_iSup_of cP
              (Assn.le_iSup_of vScrP (Assn.le_iSup_of eScrP
                (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl))))))) le_rfl _ _ ?_
            simp only [mul_assoc]
            have hrearr : Assn.list eP (edgeCells (toNatEdges x.es)) *
                (Assn.list sP (List.range x.es.length) *
                  (Assn.list cP col' *
                    (Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                      (Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize x.es.length) 0) *
                        Assn.gc)))) =
                (Assn.list cP col' * H_fr) * Assn.gc := by dsimp only [H_fr, m]; ac_rfl
            rw [hrearr]
            refine Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial, hDs', hcol', hpart', hunc', hbase'⟩, ?_⟩
            exact drop_credits_mul_gc (by omega) hH
          · intro ρ' ds' h' c' hx
            obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
            obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
            obtain ⟨hpure, h3⟩ := Assn.pure_mul_apply.mp h2
            obtain ⟨⟨_, _⟩, h4⟩ := Assn.pure_credits_apply.mp h3
            exact Assn.pure_mul_apply.mpr ⟨hpure, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, h4⟩⟩
      · intro ρ' ds' h' c' hx
        obtain ⟨⟨ho, rfl⟩, hpost_all⟩ := Assn.pure_credits_apply.mp hx
        obtain ⟨h1, h2, ca, cb, hd', rfl, hc_eq, hpost_chk, hHfr⟩ := hpost_all
        obtain ⟨hds_eq, hpost_chk'⟩ := Assn.pure_mul_apply.mp hpost_chk
        obtain ⟨cP', hpost_chk''⟩ := (Assn.iSup_apply _ _ _).mp hpost_chk'
        obtain ⟨⟨hargs_chk, hz, hnz⟩, hcol_list⟩ := Assn.pure_mul_apply.mp hpost_chk''
        simp only [List.cons.injEq] at hargs_chk
        rcases hargs_chk with ⟨-, -, -, rfl, -⟩
        refine Assn.pure_mul_apply.mpr ⟨⟨hz, hnz⟩, ?_⟩
        refine Assn.credits_mul_apply.mpr ?_
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, hds_eq⟩, ?_⟩
        have hc_eq' : c' - 1 - (c₁ - 1) = ca + cb := by linarith
        rw [hc_eq']
        exact Assn.mul_intro hd' hcol_list hHfr
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hrearr : Assn.list eP (edgeCells (toNatEdges x.es)) *
          Assn.list sP (List.range m) *
          Assn.list cP x.col *
          Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
          Assn.list eScrP (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0) =
          Assn.list cP x.col * H_fr := by dsimp only [H_fr]; ac_rfl
      rw [hrearr] at hH
      obtain ⟨h_col, h_fr, c_col, c_fr, hd', rfl, hc_eq, hl_col, hl_fr⟩ := hH
      refine ⟨h_col, h_fr, c_col + (lemmaC2CheckCost x.n m : ℤ), c_fr, hd', rfl, by linarith, ?_, hl_fr⟩
      dsimp only [Spec.toOSpec, Spec.withCost, lemmaC2CheckSpec]
      refine Assn.mul_credits_apply.mpr ?_
      refine (Assn.iSup_apply _ _ _).mpr ⟨cP, Assn.pure_mul_apply.mpr
        ⟨⟨rfl, hcol_len, hpos_cond, hwb2⟩, by simpa using hl_col⟩⟩
  · intro ρ' ds' h' c' hx
    obtain ⟨⟨rfl, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hx
    have hpre0 := Assn.mul_credits_apply.mp hpre_c
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨vScrP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨eScrP, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    obtain ⟨dictH, h6⟩ := (Assn.iSup_apply _ _ _).mp h5
    simp only [mul_assoc] at h6
    obtain ⟨⟨hargs', hDs, hKcap, hn2, hnm, hcol_len, hpart, hlam_hi, hbase, hwb, hwb2⟩, hheap⟩ :=
      Assn.pure_mul_apply.mp h6
    refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
      (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
      (Assn.iSup_apply _ _ _).mpr ⟨eScrP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs', hDs, hKcap, hn2, hnm, hcol_len, hpart,
      hlam_hi, hbase, hwb, hwb2⟩, ?_⟩
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [mul_assoc] using hheap

end Vizing.AppCProg
