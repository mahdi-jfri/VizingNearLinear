module

public import Vizing.AppCProg.LemmaC4Prog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Lemma C.4 on WordRAM programs (`multiLemmaC4Prog`)

Implements and verifies the multigraph Lemma C.4 procedure `multiLemmaC4Prog`
(`small-delta.tex:117-123`) for loopless multigraphs with `Δ ≤ n`:

* Checks `mode = checkP(n, m, Delta, col)` via `lemmaC4CheckProg`.
* If `mode = 1` (Case 1, `smallDeltaProgIsCase2 n Δ = false`): calls the deterministic multigraph
  batch Vizing callee `multiVizingBatchP` (`MultiVizingBatchExtendMeets`) with `Δ + μ` colors.
* If `mode = 2` (Case 2, `smallDeltaProgIsCase2 n Δ = true`): computes `kappa := Delta + mu` and
  calls `msvaCase2WrapProg` with `Δ + μ` colors.
* If `mode = 0` (`lam2 = 0`): returns immediately.

Achieves `lemmaC4ProgBudget vCfg d m Δ = O_d(m (log₂ Δ + 1) + 1)` oracle steps and failure
probability at most `((max n 2) ^ (d + 3))⁻¹`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA Vizing.MSVAProg MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-- **Multigraph Lemma C.4 procedure**: checks `mode = checkP(n, m, Delta, col)`, then runs
`multiVizingBatchP` in Case 1 (`mode = 1`) or `msvaWrapP` in Case 2 (`mode = 2`). -/
wram_def multiLemmaC4Prog (vVertArrays : ℕ) (checkP multiVizingBatchP msvaWrapP : ℕ)
    (edges, n, m, sub, Delta, mu, col, arenaP, dictH) {
  mode := checkP(n, m, Delta, col)
  if mode == 1 {
    eScrP := arenaP + vVertArrays * n
    r := multiVizingBatchP(edges, n, m, Delta, mu, col, arenaP, eScrP, dictH)
  } else {
    if mode == 2 {
      kappa := Delta + mu
      r := msvaWrapP(edges, n, m, sub, Delta, kappa, col, arenaP)
    }
  }
  return 0
}

/-- Separation-logic `OSpec` for multigraph Lemma C.4 (`multiLemmaC4Prog`, for `Δ ≤ n`),
under the static shared-dictionary invariant `dictCleanInv dictH K`. -/
def multiLemmaC4OSpec (vCfg : VizingBatchExtendCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState LemmaC2Input where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * m + vCfg.dictCapConst ≤ K ∧
        2 ≤ x.n ∧
        x.n ≤ 2 * m ∧
        Δ ≤ x.n ∧
        x.col.length = m ∧
        G.IsPartialColoring (Δ + μ) (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m x.col)).card = 0) ∧
        vCfg.wordBound x.n m < 2 ^ w ∧
        arenaP + lemmaC4ArenaSize vCfg x.n m < 2 ^ w ∧
        eP < 2 ^ w ∧ cP < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)
  post := fun x args _ r ds' =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, μ, cP, args.getD 7 0, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = m ∧
        G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col'

/-- Deterministic Case 1 branch of `multiLemmaC4Prog`: computes `eScrP := arenaP + vVertArrays * n`
and calls `multiVizingBatchP`. -/
private theorem multiLemmaC4_case1_branch {vCfg : VizingBatchExtendCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {multiVizingBatchP : ℕ}
    (hvbatch : MultiVizingBatchExtendMeets vCfg K O w p multiVizingBatchP)
    (x : LemmaC2Input) (eP sP cP arenaP dictH : ℕ) (ds₀ : DS9.DictState)
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hn2 : 2 ≤ x.n)
    (hcol_len : x.col.length = x.es.length)
    (hpart : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
      (colOfList x.es.length x.col))
    (hlam_le : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
      smallDeltaProgLam0 x.n x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hwb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (harena : arenaP + lemmaC4ArenaSize vCfg x.n x.es.length < 2 ^ w) :
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let μ := G.maxMult
    let m := x.es.length
    let C1 := vizingBatchExtendCost vCfg x.n m Δ (smallDeltaProgLam0 x.n m Δ) + 30
    OTri O w p
      (fun ρ' ds' =>
        ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, 1] ∧ ds' = ds₀⌝ * $ (C1 : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)))
      (.seq (.assign 10 (.bin .add (.reg 7) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
        (.call 11 multiVizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 10, .reg 8]))
      (fun o _ ds' => ⌜o = .normal⌝ *
        (⨆ (col' : List ℕ),
          ⌜dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
          (Assn.list eP (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) *
           Assn.list cP col'))) := by
  intro G Δ μ m C1
  unfold MultiVizingBatchExtendMeets at hvbatch
  have harena' : arenaP + lemmaC4ArenaSize vCfg x.n m < 2 ^ w := harena
  have hsz_le : vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m ≤ lemmaC4ArenaSize vCfg x.n m :=
    le_max_left _ _
  have h1_le : vCfg.vertScratchSize x.n ≤ vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m :=
    Nat.le_add_right _ _
  have hfit_eScr : arenaP + vCfg.vertArrays * x.n < 2 ^ w := by
    have : vCfg.vertScratchSize x.n = vCfg.vertArrays * x.n := rfl
    omega
  have hfit_vArr : vCfg.vertArrays < 2 ^ w := by
    have : vCfg.vertArrays ≤ vCfg.vertArrays * x.n := Nat.le_mul_of_pos_right _ (by omega)
    omega
  let x_b : VizingBatchExtendInput := ⟨x.n, x.es, x.hloop, x.col, smallDeltaProgLam0 x.n m Δ⟩
  have hse : OSE O w p [] [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, 1] ds₀ C1
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP (List.range m),
       Assn.list cP x.col,
       Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)]
      (.seq (.assign 10 (.bin .add (.reg 7) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
        (.call 11 multiVizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 10, .reg 8]))
      (fun o _ ds' =>
        ⨆ (col' : List ℕ),
          ⌜o = .normal ∧ dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
          (Assn.list eP (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) *
           Assn.list cP col')) := by
    sep_apply free_split_sub_c4 arenaP (vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m)
      (lemmaC4ArenaSize vCfg x.n m) hsz_le
    sep_apply free_split_sub_c4 arenaP (vCfg.vertScratchSize x.n)
      (vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m) h1_le
    have hsub_eq : vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m - vCfg.vertScratchSize x.n =
        vCfg.edgeScratchSize m := by omega
    rw [hsub_eq]
    unfold Assn.free
    sep_step
    have heScr_eq : arenaP + vCfg.vertScratchSize x.n = arenaP + vCfg.vertArrays * x.n := rfl
    rw [heScr_eq]
    sep_step from x_b
    dsimp only [C1, x_b, m, Δ, G]; omega
  refine hse.conseq (fun ρ' ds' h' c' hx => ?_) (fun o _ ds' h' c' hx => ?_)
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hH
  · obtain ⟨col', h1⟩ := (Assn.iSup_apply _ _ _).mp hx
    obtain ⟨⟨ho, hDs', hcl, hfull⟩, hH⟩ := Assn.pure_mul_apply.mp h1
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩
    exact Assn.pure_mul_apply.mpr ⟨⟨hDs', hcl, hfull⟩, hH⟩

/-- **Multigraph Lemma C.4 on WordRAM programs (`OMeetsP` for every `d : ℕ`)**:
for loopless multigraphs with `Δ ≤ n`, runs `lemmaC4CheckProg`, then dispatches Case 1 to
`multiVizingBatchP` and Case 2 to `msvaWrapP`, preserving the static shared-dictionary
invariant `dictCleanInv dictH K`.

Departure from the paper: Requires `Δ ≤ n` in `multiLemmaC4OSpec` because in Case 1 the
multigraph Vizing-chain cost `O(λ₀ (Δ + n))` exceeds `O(m log Δ)` when `Δ ≫ n` (the caller
`corC1MultiMainProg` bypasses Stage 2 and colors the at most `⌈m / Δ⌉` uncolored edges directly
when `n ≤ Δ`), and assumes no isolated vertices (`n ≤ 2 m`) instead of `m ≥ n`. See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs" and "Corollary C.1, isolated vertices". -/
theorem multiLemmaC4Prog_omeetsP {vCfg : VizingBatchExtendCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f checkP multiVizingBatchP msvaWrapP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (multiLemmaC4Prog vCfg.vertArrays checkP multiVizingBatchP msvaWrapP))
    (hcheck : MeetsPriv w p checkP ((lemmaC4CheckSpec w).withCost fun a _ => lemmaC4CheckCost a.1 a.2.2.length))
    (hno_check : p.NoOracle O checkP)
    (hvbatch : MultiVizingBatchExtendMeets vCfg K O w p multiVizingBatchP)
    (d : ℕ)
    (hmsva : OMeetsP O w p msvaWrapP
      ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹)) :
    OMeetsP O w p f
      ((multiLemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  have hcheckO := hcheck.toOracle (O := O) hno_check
  unfold OMeetsP; rw [hOf]
  refine ⟨multiLemmaC4Prog vCfg.vertArrays checkP multiVizingBatchP msvaWrapP, hp, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  let m := x.es.length
  let B := lemmaC4ProgBudget vCfg d m Δ
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m + vCfg.dictCapConst ≤ K ∧
        2 ≤ x.n ∧ x.n ≤ 2 * m ∧ Δ ≤ x.n ∧ x.col.length = m ∧
        G.IsPartialColoring (Δ + μ) (colOfList m x.col) ∧
        (G.uncolored (colOfList m x.col)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m x.col)).card = 0) ∧
        vCfg.wordBound x.n m < 2 ^ w ∧
        arenaP + lemmaC4ArenaSize vCfg x.n m < 2 ^ w ∧
        eP < 2 ^ w ∧ cP < 2 ^ w⌝ *
      (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)))) ?_ ?_
  · refine OTriP.exists_pre fun eP => OTriP.exists_pre fun sP => OTriP.exists_pre fun cP =>
      OTriP.exists_pre fun arenaP => OTriP.exists_pre fun dictH => OTriP.pure_pre ?_
    rintro ⟨rfl, hDs, hKcap, hn2, hnm, hΔn, hcol_len, hpart, hlam_le, hΔ2_zero, hwb, harena, heP, hcP⟩
    have hcnt_eq : (G.uncolored (colOfList m x.col)).card = x.col.count 0 :=
      card_uncolored_ofEdgeList_eq_count_zero hcol_len
    have hμΔ : μ ≤ Δ := G.maxMult_le_maxDeg
    have hmsva_le_arena : msvaCase2ArenaSize x.n m ≤ lemmaC4ArenaSize vCfg x.n m := le_max_right _ _
    have hnw : x.n + 35 < 2 ^ w := by unfold msvaCase2ArenaSize at hmsva_le_arena; omega
    have hmw : m + 1 < 2 ^ w := by unfold msvaCase2ArenaSize at hmsva_le_arena; omega
    have hΔw : Δ < 2 ^ w := by omega
    have hΔ1_nz : x.col.count 0 ≠ 0 → 1 ≤ Δ := fun hne => by
      by_contra hlt; have : Δ ≤ 2 := by omega
      have := hΔ2_zero this; omega
    let mode := if x.col.count 0 = 0 then 0 else if smallDeltaProgIsCase2 x.n Δ then 2 else 1
    let C_chk := lemmaC4CheckCost x.n m
    set H_in : Assn :=
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP x.col *
      Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)
    -- Step 1: `mode := checkP(n, m, Delta, col)`
    have hstep1 : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH] ∧ ds' = ds₀⌝ *
          $ ((B : ℤ) - 1) * H_in)
        (.call 9 checkP [.reg 1, .reg 2, .reg 4, .reg 6])
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⌜ρ' = argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, mode] ∧ ds' = ds₀⌝ *
            $ ((B : ℤ) - 1 - C_chk - 10) * H_in)) 0 := by
      have hse : OSE O w p [] [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH] ds₀ (C_chk + 10)
          [Assn.list eP (edgeCells (toNatEdges x.es)),
           Assn.list sP (List.range m),
           Assn.list cP x.col,
           Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)]
          (.call 9 checkP [.reg 1, .reg 2, .reg 4, .reg 6])
          (fun o ρ' ds' => ⌜o = .normal ∧
            ρ' = argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, mode] ∧ ds' = ds₀⌝ * $ 0 *
            (Assn.list eP (edgeCells (toNatEdges x.es)) *
             Assn.list sP (List.range m) *
             Assn.list cP x.col *
             Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m))) := by
        sep_step from (x.n, Δ, x.col)
        rw [hcol_len]; dsimp only [C_chk, m]; omega
      refine (OTriP.of_otri (OTri.frame (R := $ ((B : ℤ) - 1 - C_chk - 10)) hse)).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_) le_rfl
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine ⟨h', Heap.empty, c' - ((B : ℤ) - 1 - C_chk - 10), (B : ℤ) - 1 - C_chk - 10,
          Heap.disjoint_empty_right h', (Heap.union_empty h').symm, by ring, ?_,
          Assn.credits_apply.mpr ⟨rfl, by ring⟩⟩
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c' - ((B : ℤ) - 1 - ↑C_chk - 10) - ((C_chk : ℤ) + 10) = c' - ((B : ℤ) - 1) := by
          ring
        have hH' := (congrArg (H_in h') hc_eq).mpr hH
        simpa only [H_in, List.prod_cons, List.prod_nil, mul_one, mul_assoc] using hH'
      · obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
        obtain ⟨⟨ho, rfl, rfl⟩, hM⟩ := Assn.pure_credits_apply.mp hp1
        obtain ⟨rfl, hc2⟩ := Assn.credits_apply.mp hp2
        rw [Heap.union_empty]
        refine Assn.le_mul_gc _ h1 (c1 + c2) ?_
        refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
        have hc_eq : c1 + c2 - ((B : ℤ) - 1 - ↑C_chk - 10) = c1 - 0 := by omega
        exact (congrArg (H_in h1) hc_eq).mpr hM
    unfold multiLemmaC4Prog
    refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hstep1 ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · set ρ₁ := argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, mode]
      let c₁ : ℤ := (B : ℤ) - 1 - C_chk - 10 - 1
      have hρ1_9 : ρ₁ 9 = mode := by simp [ρ₁, argRegs]
      have hcond1 : EvalsToO O.isPriv w ρ₁ H_in (.bin .eq (.reg 9) (.const 1))
          (if mode = 1 then 1 else 0) := by
        simpa only [hρ1_9] using evalsToO_reg_eq_const (isPriv := O.isPriv) (w := w)
          (ρ := ρ₁) (H := H_in) (r := 9) (k := 1) (by omega) (by omega)
      have hbranch : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ c₁ * H_in)
          (.cond (.bin .eq (.reg 9) (.const 1))
            (.seq (.assign 10 (.bin .add (.reg 7) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
              (.call 11 multiVizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 7, .reg 10, .reg 8]))
            (.cond (.bin .eq (.reg 9) (.const 2))
              (.seq (.assign 12 (.bin .add (.reg 4) (.reg 5)))
                (.call 11 msvaWrapP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 12, .reg 6, .reg 7]))
              .nop))
          (fun o _ ds' => ⌜o = .normal⌝ *
            (⨆ (col' : List ℕ),
              ⌜dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
              $ 10 *
              (Assn.list eP (edgeCells (toNatEdges x.es)) *
               Assn.list sP (List.range m) *
               Assn.list cP col'))) ε := by
        refine OTriP.cond hcond1 (fun hne1 => ?_) (fun heq0 => ?_)
        · -- Case 1: `mode = 1`
          have hmode1 : mode = 1 := by split_ifs at hne1 with hm; exact hm; exact absurd rfl hne1
          have hcnt_pos : x.col.count 0 ≠ 0 := by
            intro h0; dsimp only [mode] at hmode1; simp [h0] at hmode1
          have hc1 : smallDeltaProgIsCase2 x.n Δ = false := by
            dsimp only [mode] at hmode1; simp [hcnt_pos] at hmode1
            cases hc : smallDeltaProgIsCase2 x.n Δ with
            | false => rfl
            | true => simp [hc] at hmode1
          have hΔ3 : 3 ≤ Δ := by
            by_contra hlt; have := hΔ2_zero (by omega); omega
          have hB1 := lemmaC4Budget_case1_ge (vCfg := vCfg) (d := d) hn2 hnm hΔ3 hΔn hc1
          let C1 := vizingBatchExtendCost vCfg x.n m Δ (smallDeltaProgLam0 x.n m Δ) + 30
          have hc1_ge : (C1 : ℤ) + 10 ≤ c₁ - ((Expr.bin .eq (.reg 9) (.const 1)).size + 1) := by
            have hsz : (Expr.bin .eq (.reg 9) (.const 1)).size = 3 := rfl
            dsimp only [c₁, C1, C_chk, B]; omega
          let R1 : ℤ := c₁ - ((Expr.bin .eq (.reg 9) (.const 1)).size + 1) - (C1 : ℤ)
          have hdet := OTriP.of_otri (OTri.frame (R := $ R1)
            (multiLemmaC4_case1_branch hvbatch x eP sP cP arenaP dictH ds₀ hDs hKcap hn2 hcol_len
              hpart hlam_le hwb harena))
          refine (hdet.mono_bound (bot_le : (0 : ℝ≥0∞) ≤ ε)).conseq
            (fun ρ' ds' h' c' hx => ?_) (fun o _ ds' h' c' hx => ?_) le_rfl
          · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            have hρ_eq : ρ₁ = argRegs [eP, x.n, m, sP, Δ, μ, cP, arenaP, dictH, 1] := by
              simp [ρ₁, hmode1]
            refine Assn.le_mul_gc _ h' c' ?_
            refine ⟨h', Heap.empty, c' - R1, R1, Heap.disjoint_empty_right h',
              (Heap.union_empty h').symm, by ring, ?_, Assn.credits_apply.mpr ⟨rfl, by ring⟩⟩
            refine Assn.pure_credits_apply.mpr ⟨⟨hρ_eq, rfl⟩, ?_⟩
            have hc_eq : c' - R1 - (C1 : ℤ) =
                c' - (c₁ - ((Expr.bin .eq (.reg 9) (.const 1)).size + 1)) := by
              dsimp only [R1]; ring
            exact (congrArg (H_in h') hc_eq).mpr hH
          · obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
            obtain ⟨ho, hp1'⟩ := Assn.pure_mul_apply.mp hp1
            obtain ⟨col', hcol1⟩ := (Assn.iSup_apply _ _ _).mp hp1'
            obtain ⟨hpure, hheap⟩ := Assn.pure_mul_apply.mp hcol1
            obtain ⟨rfl, hc2⟩ := Assn.credits_apply.mp hp2
            rw [Heap.union_empty]
            refine ⟨h1, Heap.empty, c1 + 10, c2 - 10, Heap.disjoint_empty_right h1,
              (Heap.union_empty h1).symm, by ring, ?_,
              by rw [Assn.gc_apply]; dsimp only [R1] at hc2; omega⟩
            refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩⟩
            rw [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨hpure, Assn.credits_mul_apply.mpr ?_⟩
            have hc_eq : c1 + 10 - 10 = c1 := by ring
            rwa [hc_eq]
        · -- `mode ≠ 1`: test `mode == 2`
          have hmode_ne1 : mode ≠ 1 := by intro h1; simp [h1] at heq0
          have hcond2 : EvalsToO O.isPriv w ρ₁ H_in (.bin .eq (.reg 9) (.const 2))
              (if mode = 2 then 1 else 0) := by
            simpa only [hρ1_9] using evalsToO_reg_eq_const (isPriv := O.isPriv) (w := w)
              (ρ := ρ₁) (H := H_in) (r := 9) (k := 2) (by omega) (by omega)
          refine OTriP.cond hcond2 (fun hne2 => ?_) (fun heq2 => ?_)
          · -- Case 2: `mode = 2`
            have hmode2 : mode = 2 := by split_ifs at hne2 with hm; exact hm; exact absurd rfl hne2
            have hcnt_pos : x.col.count 0 ≠ 0 := by
              intro h0; dsimp only [mode] at hmode2; simp [h0] at hmode2
            have hc2 : smallDeltaProgIsCase2 x.n Δ = true := by
              dsimp only [mode] at hmode2; simp [hcnt_pos] at hmode2
              cases hc : smallDeltaProgIsCase2 x.n Δ with
              | true => rfl
              | false => simp [hc] at hmode2
            have hΔ3 : 3 ≤ Δ := by
              by_contra hlt; have := hΔ2_zero (by omega); omega
            have hμ1 : 1 ≤ μ := one_le_maxMult_of_one_le_maxDeg (by omega)
            have hB2 := lemmaC4Budget_case2_ge (vCfg := vCfg) (d := d) (Δ := Δ) hn2 hnm
            let x_msva : MSVACase2Input := ⟨x.n, x.es, x.hloop, x.col, μ⟩
            let C_msva := msvaCase2WrapBudget d m
            let c₂ : ℤ := c₁ - ((Expr.bin .eq (.reg 9) (.const 1)).size + 1) -
              ((Expr.bin .eq (.reg 9) (.const 2)).size + 1)
            -- Sub-step 2a: `kappa := Delta + mu`
            have hassign : OTriP O w p
                (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ (c₂ - 1) * H_in)
                (.assign 12 (.bin .add (.reg 4) (.reg 5)))
                (fun o ρ' ds' => ⌜o = .normal⌝ *
                  (⌜ρ' = Function.update ρ₁ 12 (Δ + μ) ∧ ds' = ds₀⌝ * $ (c₂ - 1 - 10) * H_in)) 0 := by
              have hev_k : EvalsToO O.isPriv w ρ₁ H_in (.bin .add (.reg 4) (.reg 5)) (Δ + μ) := by
                intro st h c hρ _ _ _
                have hρ4 : ρ₁ 4 = Δ := by simp [ρ₁, argRegs]
                have hρ5 : ρ₁ 5 = μ := by simp [ρ₁, argRegs]
                have hΔμw : Δ + μ < 2 ^ w := by
                  unfold msvaCase2ArenaSize at hmsva_le_arena; omega
                simp only [Expr.evalOut, BinOp.eval, hρ, hρ4, hρ5]
                exact ite_eq_left hΔμw
              refine (OTriP.of_otri (OTri.assign (O := O) (w := w) (p := p) (r := 12)
                (c := c₂ - 1) hev_k)).conseq
                (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
              obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
              have hsz : (Expr.bin .add (.reg 4) (.reg 5)).size = 3 := rfl
              rw [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
              simp only [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨⟨trivial, trivial⟩, ?_⟩
              rw [← mul_assoc]
              exact credits_le_mul_gc (by omega) hH
            refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hassign ?_).conseq
              (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
            · -- Sub-step 2b: `r := msvaWrapP(edges, n, m, sub, Delta, kappa, col, arenaP)`
              set ρ₂ := Function.update ρ₁ 12 (Δ + μ)
              let es_m : List Expr := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 12, .reg 6, .reg 7]
              let vs_m : List ℕ := [eP, x.n, m, sP, Δ, Δ + μ, cP, arenaP]
              have hev_m : EvalsArgsO O.isPriv w ρ₂
                  (((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length).pre
                    x_msva vs_m ds₀ *
                    Assn.free (arenaP + msvaCase2ArenaSize x.n m)
                      (lemmaC4ArenaSize vCfg x.n m - msvaCase2ArenaSize x.n m))
                  es_m vs_m :=
                evalsArgsO_regs [0, 1, 2, 3, 4, 12, 6, 7] vs_m (by simp [ρ₂, ρ₁, argRegs, vs_m])
              have hargSz_m : argsSize es_m = 8 := by simp [es_m, argsSize, Expr.size]
              have hcall_m := OTriP.call (O := O) (w := w) (p := p) (r := 11) (f := msvaWrapP)
                (args := es_m) (x := x_msva) (vs := vs_m) (ρ := ρ₂) (ds := ds₀)
                (c := c₂ - 1 - 10 - C_msva)
                (F := Assn.free (arenaP + msvaCase2ArenaSize x.n m)
                  (lemmaC4ArenaSize vCfg x.n m - msvaCase2ArenaSize x.n m))
                hmsva hev_m
              refine hcall_m.conseq (fun ρ' ds' h' c' hx => ?_) (fun o _ ds' h' c' hx => ?_) le_rfl
              · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
                refine Assn.le_mul_gc _ h' c' ?_
                refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
                have hrearr : H_in =
                    (Assn.list eP (edgeCells (toNatEdges x.es)) *
                     Assn.list sP (List.range m) *
                     Assn.list cP x.col *
                     Assn.free arenaP (msvaCase2ArenaSize x.n m)) *
                    Assn.free (arenaP + msvaCase2ArenaSize x.n m)
                      (lemmaC4ArenaSize vCfg x.n m - msvaCase2ArenaSize x.n m) := by
                  dsimp only [H_in]
                  rw [free_split_sub_c4 arenaP (msvaCase2ArenaSize x.n m)
                    (lemmaC4ArenaSize vCfg x.n m) hmsva_le_arena]
                  ac_rfl
                rw [hrearr] at hH
                obtain ⟨h_m, h_r, c_m, c_r, hd, rfl, hc_eq, hM, hR⟩ := hH
                refine ⟨h_m, h_r, c_m + (C_msva : ℤ), c_r, hd, rfl, by omega, ?_, hR⟩
                dsimp only [OSpec.withCost, msvaCase2WrapOSpec]
                refine Assn.mul_credits_apply.mpr ?_
                refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
                  (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP, ?_⟩⟩⟩⟩
                simp only [mul_assoc]
                refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hn2, hnm, by dsimp only [x_msva, Δ, G] at hΔ3 ⊢; omega,
                  by dsimp only [x_msva, μ, G] at hμ1 ⊢; omega,
                  by dsimp only [x_msva, μ, Δ, G] at hμΔ ⊢; omega,
                  fun u v => G.mult_le_maxMult u v, hcol_len, hpart, hlam_le, hc2,
                  by dsimp only [x_msva, m] at harena hmsva_le_arena ⊢; omega, heP, hcP⟩, ?_⟩
                have hc_id : c_m + (C_msva : ℤ) - (msvaCase2WrapBudget d x_msva.es.length : ℕ) = c_m := by
                  dsimp only [C_msva, x_msva, m]; ring
                rw [hc_id]
                simpa only [mul_assoc] using hM
              · obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
                obtain ⟨⟨ho, -⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
                obtain ⟨h_p, h_r, c_p, c_r, hd, rfl, hc_eq, hP, hR⟩ := hrest
                dsimp only [msvaCase2WrapOSpec] at hP
                obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
                obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
                obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
                obtain ⟨col', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
                simp only [mul_assoc] at p4
                obtain ⟨⟨heq_a, -, rfl, hcl, hfull⟩, hPC⟩ := Assn.pure_mul_apply.mp p4
                simp only [vs_m, List.cons.injEq] at heq_a
                rcases heq_a with ⟨rfl, -, -, rfl, -, -, rfl, -⟩
                have hcr0 : c_r = 0 := Assn.zeroCredit_list _ _ h_r c_r hR
                have hsz1 : (Expr.bin .eq (.reg 9) (.const 1)).size = 3 := rfl
                have hsz2 : (Expr.bin .eq (.reg 9) (.const 2)).size = 3 := rfl
                have hc_rem : 10 ≤ c₂ - 1 - 10 - (C_msva : ℤ) - (argsSize es_m + 1) := by
                  rw [hargSz_m]; dsimp only [c₂, c₁, C_chk, C_msva, B]; omega
                rw [mul_assoc]
                refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
                rw [Assn.iSup_mul, Assn.iSup_apply]
                refine ⟨col', ?_⟩
                rw [mul_assoc, mul_assoc]
                refine Assn.pure_mul_apply.mpr ⟨⟨hDs, hcl, hfull⟩, ?_⟩
                rw [← mul_assoc]
                refine ⟨h_p, h_r, c_p + 10, c' - (c_p + 10), hd, rfl, by ring,
                  Assn.credits_mul_apply.mpr (by simpa [mul_assoc] using hPC),
                  by rw [Assn.gc_apply]; omega⟩
            · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
              refine Assn.le_mul_gc _ h' c' ?_
              refine Assn.credits_mul_apply.mpr ?_
              refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
              have hc_eq : c' - 1 - (c₂ - 1) = c' - c₂ := by ring
              exact (congrArg (H_in h') hc_eq).mpr hH
          · -- Case 0: `mode = 0`
            have hmode0 : mode = 0 := by
              have hne2 : mode ≠ 2 := by intro h2; simp [h2] at heq2
              dsimp only [mode] at hmode_ne1 hne2 ⊢
              split_ifs at hmode_ne1 hne2 ⊢ <;> omega
            have hcnt0 : x.col.count 0 = 0 := by
              dsimp only [mode] at hmode0
              by_contra hne; simp [hne] at hmode0; split_ifs at hmode0
            have hunc_empty : G.uncolored (colOfList m x.col) = ∅ :=
              Finset.card_eq_zero.mp (hcnt_eq.trans hcnt0)
            have hfull0 : G.IsFullColoring (Δ + μ) (colOfList m x.col) :=
              G.isFullColoring_iff_uncolored_empty.mpr ⟨hpart, hunc_empty⟩
            have hB0 : lemmaC4CheckCost x.n m + 40 ≤ B := by
              have := lemmaC4Budget_case2_ge (vCfg := vCfg) (d := d) (Δ := Δ) hn2 hnm
              dsimp only [B]; omega
            refine ((otriP_nop (O := O) (w := w) (p := p) (ρ₀ := ρ₁) (ds₀ := ds₀)
              (c := c₁ - ((Expr.bin .eq (.reg 9) (.const 1)).size + 1) -
                ((Expr.bin .eq (.reg 9) (.const 2)).size + 1)) (H := H_in)).mono_bound
              (bot_le : (0 : ℝ≥0∞) ≤ ε)).conseq
              (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
            obtain ⟨⟨ho, -, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            have hsz1 : (Expr.bin .eq (.reg 9) (.const 1)).size = 3 := rfl
            have hsz2 : (Expr.bin .eq (.reg 9) (.const 2)).size = 3 := rfl
            obtain ⟨h_keep, h_ar, c_k, c_a, hd, rfl, hc_eq, hKeep, hAr⟩ := hH
            have hca0 : c_a = 0 := Assn.zeroCredit_list _ _ h_ar c_a hAr
            rw [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
            rw [Assn.iSup_mul, Assn.iSup_apply]
            refine ⟨x.col, ?_⟩
            rw [mul_assoc, mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨⟨hDs, hcol_len, hfull0⟩, ?_⟩
            rw [← mul_assoc]
            refine ⟨h_keep, h_ar, c_k + 10, c' - (c_k + 10), hd, rfl, by ring,
              Assn.credits_mul_apply.mpr (by simpa using hKeep),
              by rw [Assn.gc_apply]; dsimp only [c₁, C_chk] at hc_eq; omega⟩
      -- Sequence `hbranch ;; return 0`
      refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0) hbranch ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by simp)
      · refine OTriP.exists_pre fun col' => OTriP.of_regs fun ρf _ => OTriP.of_oracle fun dsf => ?_
        refine OTriP.mono_pre (P := fun ρ' ds' =>
          ⌜dictCleanInv dictH K dsf ∧ col'.length = m ∧ G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
          (⌜ρ' = ρf ∧ ds' = dsf⌝ * $ 10 *
            (Assn.list eP (edgeCells (toNatEdges x.es)) *
             Assn.list sP (List.range m) *
             Assn.list cP col'))) ?_ ?_
        · refine OTriP.pure_pre fun ⟨hDs', hcl', hfull'⟩ => ?_
          refine (otriP_ret_const_zero (O := O) (w := w) (p := p) (ρ₀ := ρf) (ds₀ := dsf) (c := 10)
            (H := Assn.list eP (edgeCells (toNatEdges x.es)) * Assn.list sP (List.range m) *
              Assn.list cP col') (by omega)).conseq
            (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
          obtain ⟨⟨rfl, -, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          dsimp only [multiLemmaC4OSpec, Outcome.value]
          refine Assn.mul_le_mul_of_le (Assn.le_iSup_of eP (Assn.le_iSup_of sP
            (Assn.le_iSup_of cP (Assn.le_iSup_of dictH (Assn.le_iSup_of col' le_rfl))))) le_rfl _ _ ?_
          simp only [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, trivial, hDs', hcl', hfull'⟩, ?_⟩
          have hdrop := drop_credits_mul_gc (by omega) hH
          simpa only [mul_assoc] using hdrop
        · intro ρ' ds' h' c' hx
          obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
          obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
          rw [mul_assoc] at h2
          obtain ⟨hpure, h3⟩ := Assn.pure_mul_apply.mp h2
          refine Assn.pure_mul_apply.mpr ⟨hpure, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
          exact Assn.credits_mul_apply.mp h3
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.credits_mul_apply.mpr ?_
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c' - 1 - c₁ = c' - ((B : ℤ) - 1 - C_chk - 10) := by dsimp only [c₁]; ring
        exact (congrArg (H_in h') hc_eq).mpr hH
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hc_eq : c' - 1 - ((B : ℤ) - 1) = c' - (B : ℤ) := by ring
      exact (congrArg (H_in h') hc_eq).mpr hH
  · intro ρ' ds' h' c' hx
    obtain ⟨⟨rfl, rfl⟩, hpre_c⟩ := Assn.pure_mul_apply.mp hx
    have hpre0 := Assn.mul_credits_apply.mp hpre_c
    obtain ⟨eP, h1⟩ := (Assn.iSup_apply _ _ _).mp hpre0
    obtain ⟨sP, h2⟩ := (Assn.iSup_apply _ _ _).mp h1
    obtain ⟨cP, h3⟩ := (Assn.iSup_apply _ _ _).mp h2
    obtain ⟨arenaP, h4⟩ := (Assn.iSup_apply _ _ _).mp h3
    obtain ⟨dictH, h5⟩ := (Assn.iSup_apply _ _ _).mp h4
    simp only [mul_assoc] at h5
    obtain ⟨hpure, hheap⟩ := Assn.pure_mul_apply.mp h5
    refine (Assn.iSup_apply _ _ _).mpr ⟨eP, (Assn.iSup_apply _ _ _).mpr ⟨sP,
      (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP,
      (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩
    refine Assn.pure_mul_apply.mpr ⟨hpure, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
    simpa only [mul_assoc] using hheap

end Vizing.AppCProg
