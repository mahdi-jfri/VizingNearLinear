module

public import Vizing.AppCProg.MSVACase2WrapProg
public import Vizing.AppCProg.LemmaC2Prog
public import Vizing.Multi.MultiVizingFan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lemma C.4 on WordRAM programs (shared mode selector and simple graphs)

Implements and verifies the deterministic mode selector `lemmaC4CheckProg` and the simple-graph
Lemma C.4 procedure `lemmaC4Prog` (`small-delta.tex:54-65`):

* `lemmaC4CheckProg` (`MeetsPriv`, `O(m + log n + 1)`): counts uncolored edges `lam2`; returns `0`
  if `lam2 = 0`, `1` in Case 1 (`smallDeltaProgIsCase2 n Δ = false`), and `2` in Case 2
  (`smallDeltaProgIsCase2 n Δ = true`).
* `lemmaC4Prog` (`lemmaC4Prog_omeetsP`): simple-graph Lemma C.4 with `(Δ + 1)` colors; dispatches
  Case 1 to the deterministic batch Lemma 4.2 callee `vizingBatchP` (`VizingBatchExtendMeets`) and
  Case 2 to `msvaCase2WrapProg`. Achieves `O_d(m (log₂ Δ + 1) + 1)` oracle steps and failure
  probability at most `((max n 2) ^ (d + 3))⁻¹`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA Vizing.MSVAProg MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. Graph degree / multiplicity helpers -/

/-- For any simple graph `G` on `Fin n`, `G.maxDeg ≤ n`. -/
theorem simple_maxDeg_le_n {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {G : EdgeGraph (Fin n) E} (hsimp : G.IsSimple) : G.maxDeg ≤ n := by
  have hdeg : ∀ u : Fin n, G.deg u ≤ n := fun u => by
    let f : E → Fin n := fun e => if h : u ∈ G.ends e then G.otherEnd h else u
    have hinj : Set.InjOn f (G.incident u : Set E) := by
      intro e₁ he₁ e₂ he₂ heq
      have h1 : e₁ ∈ G.edges ∧ u ∈ G.ends e₁ := EdgeGraph.mem_incident.mp he₁
      have h2 : e₂ ∈ G.edges ∧ u ∈ G.ends e₂ := EdgeGraph.mem_incident.mp he₂
      dsimp only [f] at heq
      rw [dite_eq_left h1.2, dite_eq_left h2.2] at heq
      have hv1 : s(u, G.otherEnd h1.2) = G.ends e₁ := G.otherEnd_spec h1.2
      have hv2 : s(u, G.otherEnd h2.2) = G.ends e₂ := G.otherEnd_spec h2.2
      rw [heq] at hv1
      exact hsimp e₁ h1.1 e₂ h2.1 (hv1.symm.trans hv2)
    calc G.deg u = (G.incident u).card := rfl
      _ = ((G.incident u).image f).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := Fintype.card_fin n
  unfold EdgeGraph.maxDeg
  exact Finset.sup_le fun u _ => hdeg u

/-- For any simple graph `G`, `G.mult u v ≤ 1` for all vertices `u, v`. -/
theorem simple_mult_le_one {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} (hsimp : G.IsSimple) (u v : V) : G.mult u v ≤ 1 := by
  rw [EdgeGraph.mult, Finset.card_le_one]
  intro e₁ he₁ e₂ he₂
  rw [Finset.mem_filter] at he₁ he₂
  exact hsimp e₁ he₁.1 e₂ he₂.1 (he₁.2.trans he₂.2.symm)

/-- If `1 ≤ G.maxDeg`, then `1 ≤ G.maxMult`. -/
theorem one_le_maxMult_of_one_le_maxDeg {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]
    {G : EdgeGraph (Fin n) E} (hΔ : 1 ≤ G.maxDeg) : 1 ≤ G.maxMult := by
  have hcard : 0 < G.edges.card := lt_of_lt_of_le (by omega) G.maxDeg_le_card_edges
  obtain ⟨e, he⟩ := Finset.card_pos.mp hcard
  have h1 : 1 ≤ (G.edges.filter fun e' => G.ends e' = G.ends e).card :=
    Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, rfl⟩⟩
  exact le_trans h1 (Finset.le_sup (f := fun e => (G.edges.filter fun e' => G.ends e' = G.ends e).card) he)

/-! ### 2. Deterministic mode selector (`lemmaC4CheckProg`) -/

/-- Deterministic mode check for Lemma C.4: returns `0` if all edges are colored (`lam2 = 0`),
`1` in Case 1 (`smallDeltaProgIsCase2 n Delta = false`), and `2` in Case 2
(`smallDeltaProgIsCase2 n Delta = true`). -/
wram_def lemmaC4CheckProg (countUncolP isCase2P : ℕ) (n, m, Delta, col) {
  lam2 := countUncolP(col, m)
  if lam2 == 0 {
    return 0
  } else {
    c2 := isCase2P(n, Delta)
    if c2 == 0 {
      return 1
    } else {
      return 2
    }
  }
}

def lemmaC4CheckSpec (w : ℕ) : Spec (ℕ × ℕ × List ℕ) where
  pre := fun a args =>
    let n := a.1; let Δ := a.2.1; let col := a.2.2
    ⨆ (cP : ℕ),
      ⌜args = [n, col.length, Δ, cP] ∧
        2 ≤ n ∧
        (col.count 0 ≠ 0 → 1 ≤ Δ) ∧
        n + 35 < 2 ^ w ∧ col.length + 1 < 2 ^ w ∧ Δ < 2 ^ w⌝ *
      Assn.list cP col
  post := fun a args r =>
    let n := a.1; let Δ := a.2.1; let col := a.2.2
    ⨆ (cP : ℕ),
      ⌜args = [n, col.length, Δ, cP] ∧
        r = (if col.count 0 = 0 then 0
             else if smallDeltaProgIsCase2 n Δ then 2 else 1)⌝ *
      Assn.list cP col

def lemmaC4CheckCost (n m : ℕ) : ℕ :=
  countUncolCost m + smallDeltaIsCase2Cost n + 60

theorem lemmaC4CheckProg_meetsPriv {w : ℕ} {p : Program} {f countP isCase2P : ℕ}
    (hp : p.procs[f]? = some (lemmaC4CheckProg countP isCase2P))
    (hcount : MeetsPriv w p countP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hc2 : MeetsPriv w p isCase2P ((smallDeltaIsCase2Spec w).withCost fun x _ => smallDeltaIsCase2Cost x.1)) :
    MeetsPriv w p f ((lemmaC4CheckSpec w).withCost fun a _ => lemmaC4CheckCost a.1 a.2.2.length) := by
  intro isPriv
  have hcount' := hcount isPriv
  have hc2' := hc2 isPriv
  sep_enter ⟨n, Δ, col⟩ with hn2 hΔ1 hnw hmw hΔw
  sep_step from col
  sep_step
  · sep_run
    unfold lemmaC4CheckCost; omega
  · have hΔ1' : 1 ≤ Δ := hΔ1 hcond
    sep_step from (n, Δ)
    sep_step
    · sep_run
      · unfold lemmaC4CheckCost; omega
      · cases hc : smallDeltaProgIsCase2 n Δ <;> simp_all
    · sep_run
      · unfold lemmaC4CheckCost; omega
      · cases hc : smallDeltaProgIsCase2 n Δ <;> simp_all

/-! ### 3. Shared arena size, budgets, and small helpers -/

/-- Arena words required by Lemma C.4 (both simple graphs and multigraphs): large enough to hold
either the batch Vizing scratch (`vCfg.vertScratchSize n + vCfg.edgeScratchSize m`) in Case 1
or the MSVA Case 2 arena (`msvaCase2ArenaSize n m`) in Case 2. -/
def lemmaC4ArenaSize (vCfg : VizingBatchExtendCfg) (n m : ℕ) : ℕ :=
  max (vCfg.vertScratchSize n + vCfg.edgeScratchSize m) (msvaCase2ArenaSize n m)

/-- Oracle step budget of `lemmaC4Prog` and `multiLemmaC4Prog` at failure exponent `d : ℕ`:
`O_d(m (log₂ Δ + 1) + 1)`. -/
noncomputable def lemmaC4ProgBudget (vCfg : VizingBatchExtendCfg) (d m Δ : ℕ) : ℕ :=
  (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) *
    (m * (Nat.log 2 Δ + 1) + 1) + 4000

theorem free_split_sub_c4 (p a b : ℕ) (hle : a ≤ b) :
    Assn.free p b = Assn.free p a * Assn.free (p + a) (b - a) := by
  unfold Assn.free
  conv_lhs =>
    rw [show b = a + (b - a) by omega, List.replicate_add, Assn.list_append, List.length_replicate]

theorem lemmaC4CheckCost_le {n m : ℕ} (hn2 : 2 ≤ n) (hnm : n ≤ 2 * m) :
    lemmaC4CheckCost n m ≤ 85 * m + 1600 := by
  have hlog : Nat.log 2 (max n 2) ≤ 2 * m := nat_log_max_two_le_two_mul_m hn2 hnm
  unfold lemmaC4CheckCost countUncolCost smallDeltaIsCase2Cost
  omega

theorem lemmaC4Budget_case1_ge {vCfg : VizingBatchExtendCfg} {d n m Δ : ℕ}
    (hn2 : 2 ≤ n) (hnm : n ≤ 2 * m) (hΔ3 : 3 ≤ Δ) (hΔn : Δ ≤ n)
    (hc1 : smallDeltaProgIsCase2 n Δ = false) :
    lemmaC4CheckCost n m + vizingBatchExtendCost vCfg n m Δ (smallDeltaProgLam0 n m Δ) + 100 ≤
      lemmaC4ProgBudget vCfg d m Δ := by
  have hchk := lemmaC4CheckCost_le hn2 hnm
  let L := m * (Nat.log 2 Δ + 1) + 1
  have hbat : vizingBatchExtendCost vCfg n m Δ (smallDeltaProgLam0 n m Δ) ≤
      (vCfg.C_init + 2600 * vCfg.C_edge) * L :=
    case1_vizingBatchCost_le hn2 hnm hΔ3 hΔn hc1 le_rfl
  have hm_le : m + 1 ≤ L := by
    have : m ≤ m * (Nat.log 2 Δ + 1) := Nat.le_mul_of_pos_right m (by omega)
    dsimp only [L]; omega
  have hdist : (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L =
      (vCfg.C_init + 2600 * vCfg.C_edge) * L + msvaCase2TimeConst d * L + 1000 * L := by ring
  have hB : lemmaC4ProgBudget vCfg d m Δ =
      (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L + 4000 := rfl
  omega

theorem lemmaC4Budget_case2_ge {vCfg : VizingBatchExtendCfg} {d n m Δ : ℕ}
    (hn2 : 2 ≤ n) (hnm : n ≤ 2 * m) :
    lemmaC4CheckCost n m + msvaCase2WrapBudget d m + 100 ≤
      lemmaC4ProgBudget vCfg d m Δ := by
  have hchk := lemmaC4CheckCost_le hn2 hnm
  let L := m * (Nat.log 2 Δ + 1) + 1
  have hm_le : m + 1 ≤ L := by
    have : m ≤ m * (Nat.log 2 Δ + 1) := Nat.le_mul_of_pos_right m (by omega)
    dsimp only [L]; omega
  have hmsva_le : (msvaCase2TimeConst d + 700) * (m + 1) ≤ (msvaCase2TimeConst d + 700) * L :=
    Nat.mul_le_mul_left _ hm_le
  have hdist : (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L =
      (vCfg.C_init + 2600 * vCfg.C_edge) * L + (msvaCase2TimeConst d + 700) * L + 300 * L := by ring
  have hB : lemmaC4ProgBudget vCfg d m Δ =
      (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L + 4000 := rfl
  have hW : msvaCase2WrapBudget d m = (msvaCase2TimeConst d + 700) * (m + 1) + 1500 := rfl
  omega

theorem evalsToO_reg_eq_const {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn} {r k : ℕ}
    (hk : k < 2 ^ w) (h1 : 1 < 2 ^ w) :
    EvalsToO isPriv w ρ H (.bin .eq (.reg r) (.const k)) (if ρ r = k then 1 else 0) := by
  intro st h c hρ _ _ _
  simp only [Expr.evalOut, BinOp.eval, hρ, ite_eq_left hk]
  split_ifs <;> try rfl
  all_goals omega

/-! ### 4. Simple-graph Lemma C.4 (`lemmaC4Prog`) -/

/-- **Simple-graph Lemma C.4 procedure**: checks `mode = checkP(n, m, Delta, col)`, then runs
`vizingBatchP` in Case 1 (`mode = 1`) or `msvaWrapP` in Case 2 (`mode = 2`). -/
wram_def lemmaC4Prog (vVertArrays : ℕ) (checkP vizingBatchP msvaWrapP : ℕ)
    (edges, n, m, sub, Delta, col, arenaP, dictH) {
  mode := checkP(n, m, Delta, col)
  if mode == 1 {
    eScrP := arenaP + vVertArrays * n
    r := vizingBatchP(edges, n, m, Delta, col, arenaP, eScrP, dictH)
  } else {
    if mode == 2 {
      kappa := Delta + 1
      r := msvaWrapP(edges, n, m, sub, Delta, kappa, col, arenaP)
    }
  }
  return 0
}

/-- Separation-logic `OSpec` for simple-graph Lemma C.4 (`lemmaC4Prog`), under the
static shared-dictionary invariant `dictCleanInv dictH K`. -/
def lemmaC4OSpec (vCfg : VizingBatchExtendCfg) (K : ℕ) (w : ℕ) :
    OSpec DS9.DictState LemmaC2Input where
  pre := fun x args ds =>
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, cP, arenaP, dictH] ∧
        dictCleanInv dictH K ds ∧
        16 * m + vCfg.dictCapConst ≤ K ∧
        G.IsSimple ∧
        2 ≤ x.n ∧
        x.n ≤ 2 * m ∧
        x.col.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m x.col) ∧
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
    let m := x.es.length
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (dictH : ℕ) (col' : List ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, cP, args.getD 6 0, dictH] ∧
        r = 0 ∧
        dictCleanInv dictH K ds' ∧
        col'.length = m ∧
        G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
      Assn.list eP (edgeCells (toNatEdges x.es)) *
      Assn.list sP (List.range m) *
      Assn.list cP col'

/-- Deterministic Case 1 branch of `lemmaC4Prog`: computes `eScrP := arenaP + vVertArrays * n`
and calls `vizingBatchP`. -/
private theorem lemmaC4_case1_branch {vCfg : VizingBatchExtendCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {vizingBatchP : ℕ}
    (hvbatch : VizingBatchExtendMeets vCfg K O w p vizingBatchP)
    (x : LemmaC2Input) (eP sP cP arenaP dictH : ℕ) (ds₀ : DS9.DictState)
    (hDs : dictCleanInv dictH K ds₀)
    (hKcap : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hsimp : (EdgeGraph.ofEdgeList x.es x.hloop).IsSimple)
    (hn2 : 2 ≤ x.n)
    (hcol_len : x.col.length = x.es.length)
    (hpart : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) (colOfList x.es.length x.col))
    (hlam_le : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
      smallDeltaProgLam0 x.n x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hwb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (harena : arenaP + lemmaC4ArenaSize vCfg x.n x.es.length < 2 ^ w) :
    let G := EdgeGraph.ofEdgeList x.es x.hloop
    let Δ := G.maxDeg
    let m := x.es.length
    let C1 := vizingBatchExtendCost vCfg x.n m Δ (smallDeltaProgLam0 x.n m Δ) + 30
    OTri O w p
      (fun ρ' ds' =>
        ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH, 1] ∧ ds' = ds₀⌝ * $ (C1 : ℤ) *
        (Assn.list eP (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list cP x.col *
         Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)))
      (.seq (.assign 9 (.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
        (.call 10 vizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 9, .reg 7]))
      (fun o _ ds' => ⌜o = .normal⌝ *
        (⨆ (col' : List ℕ),
          ⌜dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
          (Assn.list eP (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) *
           Assn.list cP col'))) := by
  intro G Δ m C1
  unfold VizingBatchExtendMeets at hvbatch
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
  have hse : OSE O w p [] [eP, x.n, m, sP, Δ, cP, arenaP, dictH, 1] ds₀ C1
      [Assn.list eP (edgeCells (toNatEdges x.es)),
       Assn.list sP (List.range m),
       Assn.list cP x.col,
       Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)]
      (.seq (.assign 9 (.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
        (.call 10 vizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 9, .reg 7]))
      (fun o _ ds' =>
        ⨆ (col' : List ℕ),
          ⌜o = .normal ∧ dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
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

/-- **Simple-graph Lemma C.4 on WordRAM programs (`OMeetsP` for every `d : ℕ`)**:
runs `lemmaC4CheckProg`, then dispatches Case 1 to `vizingBatchP` and Case 2 to `msvaWrapP`,
preserving the static shared-dictionary invariant `dictCleanInv dictH K`.

Departure from the paper: Assumes no isolated vertices (`n ≤ 2 m`) in `lemmaC4OSpec` instead of
the paper's `m ≥ n` assumption in `small-delta.tex:83`, which suffices for the Case 1 and Case 2
bounds after adjusting constants. See `corrections/paper.md`, "Corollary C.1, isolated vertices". -/
theorem lemmaC4Prog_omeetsP {vCfg : VizingBatchExtendCfg} {K : ℕ}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {f checkP vizingBatchP msvaWrapP : ℕ}
    (hOf : O.call f = none)
    (hp : p.procs[f]? = some (lemmaC4Prog vCfg.vertArrays checkP vizingBatchP msvaWrapP))
    (hcheck : MeetsPriv w p checkP ((lemmaC4CheckSpec w).withCost fun a _ => lemmaC4CheckCost a.1 a.2.2.length))
    (hno_check : p.NoOracle O checkP)
    (hvbatch : VizingBatchExtendMeets vCfg K O w p vizingBatchP)
    (d : ℕ)
    (hmsva : OMeetsP O w p msvaWrapP
      ((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹)) :
    OMeetsP O w p f
      ((lemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹) := by
  have hcheckO := hcheck.toOracle (O := O) hno_check
  unfold OMeetsP; rw [hOf]
  refine ⟨lemmaC4Prog vCfg.vertArrays checkP vizingBatchP msvaWrapP, hp, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let m := x.es.length
  let B := lemmaC4ProgBudget vCfg d m Δ
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⨆ (eP : ℕ) (sP : ℕ) (cP : ℕ) (arenaP : ℕ) (dictH : ℕ),
      ⌜args = [eP, x.n, m, sP, Δ, cP, arenaP, dictH] ∧
        dictCleanInv dictH K ds₀ ∧ 16 * m + vCfg.dictCapConst ≤ K ∧
        G.IsSimple ∧ 2 ≤ x.n ∧ x.n ≤ 2 * m ∧ x.col.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m x.col) ∧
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
    rintro ⟨rfl, hDs, hKcap, hsimp, hn2, hnm, hcol_len, hpart, hlam_le, hΔ2_zero, hwb, harena, heP, hcP⟩
    have hcnt_eq : (G.uncolored (colOfList m x.col)).card = x.col.count 0 :=
      card_uncolored_ofEdgeList_eq_count_zero hcol_len
    have hΔn : Δ ≤ x.n := simple_maxDeg_le_n hsimp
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
        (fun ρ' ds' => ⌜ρ' = argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH] ∧ ds' = ds₀⌝ *
          $ ((B : ℤ) - 1) * H_in)
        (.call 8 checkP [.reg 1, .reg 2, .reg 4, .reg 5])
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⌜ρ' = argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH, mode] ∧ ds' = ds₀⌝ *
            $ ((B : ℤ) - 1 - C_chk - 10) * H_in)) 0 := by
      have hse : OSE O w p [] [eP, x.n, m, sP, Δ, cP, arenaP, dictH] ds₀ (C_chk + 10)
          [Assn.list eP (edgeCells (toNatEdges x.es)),
           Assn.list sP (List.range m),
           Assn.list cP x.col,
           Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)]
          (.call 8 checkP [.reg 1, .reg 2, .reg 4, .reg 5])
          (fun o ρ' ds' => ⌜o = .normal ∧
            ρ' = argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH, mode] ∧ ds' = ds₀⌝ * $ 0 *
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
    unfold lemmaC4Prog
    refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hstep1 ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · -- Step 2: `(if mode == 1 { ... } else { if mode == 2 { ... } }) ;; return 0`
      set ρ₁ := argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH, mode]
      let c₁ : ℤ := (B : ℤ) - 1 - C_chk - 10 - 1
      have hρ1_8 : ρ₁ 8 = mode := by simp [ρ₁, argRegs]
      have hcond1 : EvalsToO O.isPriv w ρ₁ H_in (.bin .eq (.reg 8) (.const 1))
          (if mode = 1 then 1 else 0) := by
        simpa only [hρ1_8] using evalsToO_reg_eq_const (isPriv := O.isPriv) (w := w)
          (ρ := ρ₁) (H := H_in) (r := 8) (k := 1) (by omega) (by omega)
      -- Branch dispatch yielding `⌜o = .normal⌝ * (⨆ col', ...)` with `$ 10` credits
      have hbranch : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ c₁ * H_in)
          (.cond (.bin .eq (.reg 8) (.const 1))
            (.seq (.assign 9 (.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
              (.call 10 vizingBatchP [.reg 0, .reg 1, .reg 2, .reg 4, .reg 5, .reg 6, .reg 9, .reg 7]))
            (.cond (.bin .eq (.reg 8) (.const 2))
              (.seq (.assign 11 (.bin .add (.reg 4) (.const 1)))
                (.call 10 msvaWrapP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 11, .reg 5, .reg 6]))
              .nop))
          (fun o _ ds' => ⌜o = .normal⌝ *
            (⨆ (col' : List ℕ),
              ⌜dictCleanInv dictH K ds' ∧ col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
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
          have hc1_ge : (C1 : ℤ) + 10 ≤ c₁ - ((Expr.bin .eq (.reg 8) (.const 1)).size + 1) := by
            have hsz : (Expr.bin .eq (.reg 8) (.const 1)).size = 3 := rfl
            dsimp only [c₁, C1, C_chk, B]; omega
          let R1 : ℤ := c₁ - ((Expr.bin .eq (.reg 8) (.const 1)).size + 1) - (C1 : ℤ)
          have hdet := OTriP.of_otri (OTri.frame (R := $ R1)
            (lemmaC4_case1_branch hvbatch x eP sP cP arenaP dictH ds₀ hDs hKcap hsimp hn2 hcol_len
              hpart hlam_le hwb harena))
          refine (hdet.mono_bound (bot_le : (0 : ℝ≥0∞) ≤ ε)).conseq
            (fun ρ' ds' h' c' hx => ?_) (fun o _ ds' h' c' hx => ?_) le_rfl
          · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            have hρ_eq : ρ₁ = argRegs [eP, x.n, m, sP, Δ, cP, arenaP, dictH, 1] := by
              simp [ρ₁, hmode1]
            refine Assn.le_mul_gc _ h' c' ?_
            refine ⟨h', Heap.empty, c' - R1, R1, Heap.disjoint_empty_right h',
              (Heap.union_empty h').symm, by ring, ?_, Assn.credits_apply.mpr ⟨rfl, by ring⟩⟩
            refine Assn.pure_credits_apply.mpr ⟨⟨hρ_eq, rfl⟩, ?_⟩
            have hc_eq : c' - R1 - (C1 : ℤ) =
                c' - (c₁ - ((Expr.bin .eq (.reg 8) (.const 1)).size + 1)) := by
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
          have hmode_ne1 : mode ≠ 1 := by
            intro h1; simp [h1] at heq0
          have hcond2 : EvalsToO O.isPriv w ρ₁ H_in (.bin .eq (.reg 8) (.const 2))
              (if mode = 2 then 1 else 0) := by
            simpa only [hρ1_8] using evalsToO_reg_eq_const (isPriv := O.isPriv) (w := w)
              (ρ := ρ₁) (H := H_in) (r := 8) (k := 2) (by omega) (by omega)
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
            have hB2 := lemmaC4Budget_case2_ge (vCfg := vCfg) (d := d) (Δ := Δ) hn2 hnm
            let x_msva : MSVACase2Input := ⟨x.n, x.es, x.hloop, x.col, 1⟩
            let C_msva := msvaCase2WrapBudget d m
            let c₂ : ℤ := c₁ - ((Expr.bin .eq (.reg 8) (.const 1)).size + 1) -
              ((Expr.bin .eq (.reg 8) (.const 2)).size + 1)
            -- Sub-step 2a: `kappa := Delta + 1`
            have hassign : OTriP O w p
                (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₀⌝ * $ (c₂ - 1) * H_in)
                (.assign 11 (.bin .add (.reg 4) (.const 1)))
                (fun o ρ' ds' => ⌜o = .normal⌝ *
                  (⌜ρ' = Function.update ρ₁ 11 (Δ + 1) ∧ ds' = ds₀⌝ * $ (c₂ - 1 - 10) * H_in)) 0 := by
              have hev_k : EvalsToO O.isPriv w ρ₁ H_in (.bin .add (.reg 4) (.const 1)) (Δ + 1) := by
                intro st h c hρ _ _ _
                have hρ4 : ρ₁ 4 = Δ := by simp [ρ₁, argRegs]
                simp only [Expr.evalOut, BinOp.eval, hρ, hρ4,
                  ite_eq_left (by omega : 1 < 2 ^ w)]
                exact ite_eq_left (by omega : Δ + 1 < 2 ^ w)
              refine (OTriP.of_otri (OTri.assign (O := O) (w := w) (p := p) (r := 11)
                (c := c₂ - 1) hev_k)).conseq
                (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
              obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
              have hsz : (Expr.bin .add (.reg 4) (.const 1)).size = 3 := rfl
              rw [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
              simp only [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨⟨trivial, trivial⟩, ?_⟩
              rw [← mul_assoc]
              exact credits_le_mul_gc (by omega) hH
            refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε) hassign ?_).conseq
              (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
            · -- Sub-step 2b: `r := msvaWrapP(edges, n, m, sub, Delta, kappa, col, arenaP)`
              set ρ₂ := Function.update ρ₁ 11 (Δ + 1)
              let es_m : List Expr := [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 11, .reg 5, .reg 6]
              let vs_m : List ℕ := [eP, x.n, m, sP, Δ, Δ + 1, cP, arenaP]
              have hev_m : EvalsArgsO O.isPriv w ρ₂
                  (((msvaCase2WrapOSpec w).withCost fun x _ => msvaCase2WrapBudget d x.es.length).pre
                    x_msva vs_m ds₀ *
                    Assn.free (arenaP + msvaCase2ArenaSize x.n m)
                      (lemmaC4ArenaSize vCfg x.n m - msvaCase2ArenaSize x.n m))
                  es_m vs_m :=
                evalsArgsO_regs [0, 1, 2, 3, 4, 11, 5, 6] vs_m (by simp [ρ₂, ρ₁, argRegs, vs_m])
              have hargSz_m : argsSize es_m = 8 := by simp [es_m, argsSize, Expr.size]
              have hcall_m := OTriP.call (O := O) (w := w) (p := p) (r := 10) (f := msvaWrapP)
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
                  le_rfl, by dsimp only [x_msva, Δ, G] at hΔ3 ⊢; omega,
                  fun u v => simple_mult_le_one hsimp u v, hcol_len, hpart, hlam_le, hc2,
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
                have hsz1 : (Expr.bin .eq (.reg 8) (.const 1)).size = 3 := rfl
                have hsz2 : (Expr.bin .eq (.reg 8) (.const 2)).size = 3 := rfl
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
          · -- Case 0: `mode = 0`, already fully colored (`x.col.count 0 = 0`)!
            have hmode0 : mode = 0 := by
              have hne2 : mode ≠ 2 := by intro h2; simp [h2] at heq2
              dsimp only [mode] at hmode_ne1 hne2 ⊢
              split_ifs at hmode_ne1 hne2 ⊢ <;> omega
            have hcnt0 : x.col.count 0 = 0 := by
              dsimp only [mode] at hmode0
              by_contra hne; simp [hne] at hmode0; split_ifs at hmode0
            have hunc_empty : G.uncolored (colOfList m x.col) = ∅ :=
              Finset.card_eq_zero.mp (hcnt_eq.trans hcnt0)
            have hfull0 : G.IsFullColoring (Δ + 1) (colOfList m x.col) :=
              G.isFullColoring_iff_uncolored_empty.mpr ⟨hpart, hunc_empty⟩
            have hB0 : lemmaC4CheckCost x.n m + 40 ≤ B := by
              have := lemmaC4Budget_case2_ge (vCfg := vCfg) (d := d) (Δ := Δ) hn2 hnm
              dsimp only [B]; omega
            refine ((otriP_nop (O := O) (w := w) (p := p) (ρ₀ := ρ₁) (ds₀ := ds₀)
              (c := c₁ - ((Expr.bin .eq (.reg 8) (.const 1)).size + 1) -
                ((Expr.bin .eq (.reg 8) (.const 2)).size + 1)) (H := H_in)).mono_bound
              (bot_le : (0 : ℝ≥0∞) ≤ ε)).conseq
              (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
            obtain ⟨⟨ho, -, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            have hsz1 : (Expr.bin .eq (.reg 8) (.const 1)).size = 3 := rfl
            have hsz2 : (Expr.bin .eq (.reg 8) (.const 2)).size = 3 := rfl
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
          ⌜dictCleanInv dictH K dsf ∧ col'.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col')⌝ *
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
          dsimp only [lemmaC4OSpec, Outcome.value]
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
