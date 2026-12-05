module

public import Vizing.AppCProg.SimpleMainProg
public import Vizing.AppCProg.MultiLemmaC2Prog
public import Vizing.AppCProg.MultiLemmaC4Prog
public import Vizing.Sec10Prog.SubgraphDegProg

/-!
# Multigraph Corollary C.1 Main Entry Procedure (`MultiMainProg`)

This file implements and verifies the top-level WordRAM entry procedure `corC1MultiMainProg`
for Corollary C.1 part 2 (`small-delta.tex:109-123`, `SmallDegreeMultigraphEdgeColoringStatement`),
under the single-session dictionary oracle `DS9.rdictOracle w dp isPriv`:

1. Read `n = mem[0]`, `m = mem[1]`. If `m = 0`, return `0` without opening the dictionary.
2. Initialize the shared `O(n + m)` workspace and open the single shared randomized dictionary
   (`simpleSetupOpenStmt`) at `dictH = appCAlgSpace`, `K = appCDictCap`, storing `dictH` in
   register 18 (never calling `rdictClear`).
3. **Stage 1** (`multiEulerP`): call `multiEulerColorMod` on the whole multigraph (`sub = [0..m-1]`),
   threading `dictH`, producing `kappa = Δ + μ` and a partial `(Δ + μ)`-coloring with at most
   `⌈m / Δ⌉` uncolored edges (and `0` uncolored edges if `Δ ≤ 2`), returning the arena zeroed.
4. Compute `Delta := subMaxDegP(edges, sub, m, arenaP)` (reusing the first `n` zeroed words of
   `arenaP`, returning them zeroed) and `mu := kappa - Delta`.
5. Branch on `Delta < n`:
   - **`Δ < n` (`multiStage23OutStmt`)**: run **Stage 2** (`multiLemmaC2Prog`, reducing uncolored
     edges to `≤ λ₀` whp) and **Stage 3** (`multiLemmaC4Prog`, extending to a full `(Δ + μ)`-coloring
     whp), threading `dictH`, then copy `col[0..m-1]` to `mem[0..m-1]` (`writeOutput`) and return `m`.
   - **`n ≤ Δ` (`multiBypassOutStmt`, deterministic bypass)**: run `multiVizingBatchP` directly on
     the Stage 1 partial coloring (which has `≤ ⌈m / Δ⌉` uncolored edges, costing
     `O(m + ⌈m / Δ⌉ · (Δ + n)) = O(m)` by `bypass_vizingBatchCost_le`), threading `dictH`, then
     copy `col[0..m-1]` to `mem[0..m-1]` (`writeOutput`) and return `m`.

Failure probability across the stages is `ε + ε + ε ≤ ((max n 2) ^ d)⁻¹ / 2` (with `ε = ((max n 2)^(d+3))⁻¹`),
and the oracle-step budget is `corC1MultiTimeConst cfg vCfg d * (m * (Nat.log 2 Δ + 1) + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open MeasureTheory
open scoped ENNReal

namespace Vizing.AppCProg

private theorem free_split_add (a k n : ℕ) (hk : k ≤ n) :
    Assn.free a n = Assn.list a (List.replicate k 0) * Assn.free (a + k) (n - k) := by
  unfold Assn.free
  have h : n = k + (n - k) := by omega
  conv_lhs => rw [h, List.replicate_add]
  rw [Assn.list_append, List.length_replicate]

/-! ### 1. Top-level multigraph entry procedure -/

/-- `Δ < n` tail of `corC1MultiMainProg`: computes `eScr2P := arenaP + eVertArrays * n`, runs
Stage 2 (`multiC2P`), Stage 3 (`multiC4P`) threading `dictH` (reg 18), and `writeOutP`, then
returns `m`. -/
def multiStage23OutStmt (eVertArrays multiC2P multiC4P writeOutP : ℕ) : Stmt :=
  .seq
    (.assign 17 (.bin .add (.reg 6) (.bin .mul (.const eVertArrays) (.reg 1))))
    (.seq
      (.call 16 multiC2P [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 15, .reg 5, .reg 6, .reg 17, .reg 18])
      (.seq
        (.call 16 multiC4P [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 15, .reg 5, .reg 6, .reg 18])
        (.seq
          (.call 16 writeOutP [.reg 5, .reg 2])
          (.ret (.reg 16)))))

/-- `n ≤ Δ` deterministic bypass tail of `corC1MultiMainProg`: computes
`eScrVP := arenaP + vVertArrays * n`, runs `multiVizBatchP` threading `dictH` (reg 18), and
`writeOutP`, then returns `m`. -/
def multiBypassOutStmt (vVertArrays multiVizBatchP writeOutP : ℕ) : Stmt :=
  .seq
    (.assign 17 (.bin .add (.reg 6) (.bin .mul (.const vVertArrays) (.reg 1))))
    (.seq
      (.call 16 multiVizBatchP [.reg 3, .reg 1, .reg 2, .reg 14, .reg 15, .reg 5, .reg 6, .reg 17, .reg 18])
      (.seq
        (.call 16 writeOutP [.reg 5, .reg 2])
        (.ret (.reg 16))))

/-- Post-Stage-1 tail of `corC1MultiMainProg`: computes `Delta := subMaxDegP(...)`,
`mu := kappa - Delta`, and dispatches `Delta < n` vs `n ≤ Delta`. -/
def multiPostEulerStmt (eVertArrays vVertArrays subMaxDegP multiC2P multiC4P
    multiVizBatchP writeOutP : ℕ) : Stmt :=
  .seq
    (.call 14 subMaxDegP [.reg 3, .reg 4, .reg 2, .reg 6])
    (.seq
      (.assign 15 (.bin .sub (.reg 13) (.reg 14)))
      (.cond (.bin .lt (.reg 14) (.reg 1))
        (multiStage23OutStmt eVertArrays multiC2P multiC4P writeOutP)
        (multiBypassOutStmt vVertArrays multiVizBatchP writeOutP)))

/-- Top-level WordRAM entry procedure (procedure `0`) for Corollary C.1 part 2 (loopless multigraphs,
`Δ + μ` colors, `O(m log Δ)` time, `linearWordSize`, single shared dynamic dictionary).

Departure from the paper: After Stage 1 (`multiEulerColor`), when `n ≤ Δ` this procedure
bypasses Stage 2 and calls `multiVizBatchP` directly to color all remaining uncolored edges (at
most `⌈m / Δ⌉`) in `O((m / Δ) (Δ + n)) = O(m)` steps, because the Case 1 cost `O(λ₀ (Δ + n))` of
Lemma C.4 in `small-delta.tex:60-62, 123` exceeds `O(m log Δ)` when `Δ ≫ n`. See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs". -/
def corC1MultiMainProg (eVertArrays vVertArrays initRangeP openDictP multiEulerP subMaxDegP
    multiC2P multiC4P multiVizBatchP writeOutP : ℕ) : Stmt :=
  .seq
    (.seq (.assign 1 (.load (.const 0))) (.assign 2 (.load (.const 1))))
    (.cond (.bin .eq (.reg 2) (.const 0))
      (.ret (.const 0))
      (.seq
        (simpleSetupOpenStmt eVertArrays initRangeP openDictP)
        (.seq
          (.call 13 multiEulerP
            [.reg 12, .reg 3, .reg 1, .reg 2, .reg 4, .reg 2, .reg 5,
             .reg 8, .reg 9, .reg 10, .reg 11, .reg 18])
          (multiPostEulerStmt eVertArrays vVertArrays subMaxDegP multiC2P multiC4P
            multiVizBatchP writeOutP))))

/-- Total oracle-step time constant (multiplying `m * (Nat.log 2 Δ + 1) + 1`) for
`corC1MultiMainProg`. -/
noncomputable def corC1MultiTimeConst (cfg : MultiExtendToGenCfg) (vCfg : VizingBatchExtendCfg) (d : ℕ) : ℕ :=
  eulerAppCWhpConst cfg.toExtendToCfg d +
  lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) +
  vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 8000

/-- Precondition predicate on `(x, w, ds₀)` for `corC1MultiMainProg_omeetsP`. -/
def CorC1MultiValid (cfg : MultiExtendToGenCfg) (vCfg : VizingBatchExtendCfg)
    (cProg : ℕ) (dp : DS9.RDictProcs) (isPriv : ℕ → Bool)
    (w : ℕ) (x : AppCMultiInput) (ds₀ : DS9.DictState) : Prop :=
  ds₀ (3, 0) = none ∧
  2 ≤ dp.kMin ∧
  dp.memSize = DictWrap.rdictMemSize ∧
  dp.colorBound = none ∧
  dp.keyBound = none ∧
  w = linearWordSize cProg (encodeGraph x.n x.es) ∧
  appCTotalSpace cfg.toExtendToCfg vCfg dp.kMin x.n x.es.length + 2 < 2 ^ w ∧
  eulerWordBound cfg.toExtendToCfg x.n x.es.length < 2 ^ w ∧
  cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w ∧
  vCfg.wordBound x.n x.es.length < 2 ^ w ∧
  4096 < 2 ^ w ∧
  (∀ a < appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length, isPriv a = false) ∧
  (1 ≤ x.es.length →
    ∀ a, appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length ≤ a →
      a < appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length +
        appCDictMemSize cfg.toExtendToCfg vCfg dp.kMin x.es.length →
    isPriv a = true)

/-! ### 2. `Δ < n` branch: `multiStage23Out_otriP` -/

/-- Factored `Δ < n` tail: computes `eScr2P`, runs Stage 2 (`multiC2P`), Stage 3 (`multiC4P`)
threading `dictH` (reg 18), and `writeOutP`, returning `m` with the coloring at `0..m-1`. -/
theorem multiStage23Out_otriP {cfg : MultiExtendToGenCfg} {vCfg : VizingBatchExtendCfg}
    {K : ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {multiC2P multiC4P writeOutP : ℕ} {d : ℕ}
    (hc2 : OMeetsP O w p multiC2P
      ((multiLemmaC2OSpec cfg K w).withCost fun x _ =>
        multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc4 : OMeetsP O w p multiC4P
      ((multiLemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hwrite : MeetsPriv w p writeOutP
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle O writeOutP)
    (x : AppCMultiInput) (col1 : List ℕ) (ρ₀ : Regs) (ds₁ : DS9.DictState) (dictH : ℕ) (c₀ : ℤ)
    (hρ1 : ρ₀ 1 = x.n) (hρ2 : ρ₀ 2 = x.es.length) (hρ3 : ρ₀ 3 = 2)
    (hρ4 : ρ₀ 4 = 2 + 2 * x.es.length) (hρ5 : ρ₀ 5 = 3 * x.es.length + 2)
    (hρ6 : ρ₀ 6 = 4 * x.es.length + 2)
    (hρ14 : ρ₀ 14 = (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hρ15 : ρ₀ 15 = (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
    (hρ18 : ρ₀ 18 = dictH)
    (hDs1 : dictCleanInv dictH K ds₁)
    (hKcapE : 16 * x.es.length + cfg.dictCapConst ≤ K)
    (hKcapV : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hn2 : 2 ≤ x.n) (hnm : x.n ≤ 2 * x.es.length)
    (hΔn : (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg < x.n)
    (hcol1_len : col1.length = x.es.length)
    (hpart1 : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
      (colOfList x.es.length col1))
    (hunc1 : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length col1)).card ≤
      ceilDiv x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hle2 : (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg ≤ 2 →
      ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length col1)).card = 0)
    (halg : appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length + 2 < 2 ^ w)
    (hext_wb : cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w)
    (hv_wb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (h100 : 100 < 2 ^ w)
    (hc0 : (multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg : ℤ) +
      (lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg : ℤ) +
      (17 * x.es.length + 100 : ℤ) ≤ c₀) :
    let m := x.es.length
    let sP := 2 + 2 * m
    let cP := 3 * m + 2
    let arenaP := 4 * m + 2
    let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
    OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ c₀ *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) * Assn.list cP col1 *
         Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))
      (multiStage23OutStmt cfg.toExtendToCfg.vertArrays multiC2P multiC4P writeOutP)
      (fun o _ _ => ⨆ (col' : List ℕ),
        ⌜o.value = col'.length ∧ x.IsValidColoring col'⌝ * Assn.list 0 col')
      (ε + ε) := by
  intro m sP cP arenaP ε
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  let eScr2P := arenaP + cfg.toExtendToCfg.vertArrays * x.n
  let C2 := multiLemmaC2ProgBudget cfg d m Δ
  let C3 := lemmaC4ProgBudget vCfg d m Δ
  let Cw := 17 * m + 40
  let H_in : Assn :=
    (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
    Assn.list sP (List.range m) * Assn.list cP col1 *
    Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)
  have heScr2_lt : eScr2P < 2 ^ w := by
    dsimp only [eScr2P, arenaP]
    unfold appCAlgSpace appCArenaSize appCArenaSlopeN at halg
    have h1 : (2 + cfg.toExtendToCfg.vertArrays) * x.n ≤
        max (2 + cfg.toExtendToCfg.vertArrays) (max vCfg.vertArrays 4200002) * x.n :=
      Nat.mul_le_mul_right x.n (le_max_left _ _)
    have hdist : (2 + cfg.toExtendToCfg.vertArrays) * x.n =
        2 * x.n + cfg.toExtendToCfg.vertArrays * x.n := by ring
    omega
  have hev_lt : cfg.toExtendToCfg.vertArrays < 2 ^ w := by
    have := Nat.le_mul_of_pos_right cfg.toExtendToCfg.vertArrays (by omega : 0 < x.n)
    dsimp only [eScr2P] at heScr2_lt; omega
  -- Step 0: `eScr2P := arenaP + eVertArrays * n`
  have hev17 : EvalsToO O.isPriv w ρ₀ H_in
      (.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1))) eScr2P := by
    intro st h c hρ _ _ _
    have hmul_lt : BinOp.mul.eval cfg.toExtendToCfg.vertArrays x.n < 2 ^ w := by
      dsimp only [BinOp.eval, eScr2P] at heScr2_lt ⊢; omega
    simp only [Expr.evalOut, hρ, hρ6, hρ1, ite_eq_left hev_lt, ite_eq_left hmul_lt]
    exact ite_eq_left (by dsimp only [BinOp.eval]; exact heScr2_lt)
  have hassign17 : OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ (c₀ - 1) * H_in)
      (.assign 17 (.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1))))
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = Function.update ρ₀ 17 eScr2P ∧ ds' = ds₁⌝ * $ (c₀ - 1 - 10) * H_in)) 0 := by
    have ha := OTri.assign (O := O) (w := w) (p := p) (ds := ds₁) (r := 17) (c := c₀ - 1) hev17
    refine (OTriP.of_otri ha).conseq (fun _ _ => Assn.le_mul_gc _)
      (fun o ρ' ds' h' c' hx => ?_) le_rfl
    obtain ⟨⟨ho, hρ', hds'⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    have hsz : (Expr.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1))).size = 5 := rfl
    rw [hsz] at hH
    refine ⟨h', Heap.empty, c' - 4, 4, Heap.disjoint_empty_right h', (Heap.union_empty h').symm,
      by ring, ?_, by rw [Assn.gc_apply]; omega⟩
    refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨hρ', hds'⟩, ?_⟩⟩
    have hc_eq : c' - 4 - (c₀ - 1 - 10) = c' - (c₀ - 1 - ((5 : ℕ) + 1)) := by ring
    exact (congrArg (H_in h') hc_eq).mpr hH
  unfold multiStage23OutStmt
  refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε + ε) hassign17 ?_).conseq
    (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
  · -- Step 1: Stage 2 (`multiC2P`) ;; Stage 3 (`multiC4P`) ;; writeOut
    let ρ₁ := Function.update ρ₀ 17 eScr2P
    let c₁ := c₀ - 1 - 10
    let x_c2 : LemmaC2Input := ⟨x.n, x.es, x.hloop, col1⟩
    have hsp2 := appC_arena_split_stage2 cfg.toExtendToCfg vCfg arenaP x.n m
    let used2 := cfg.toExtendToCfg.vertScratchSize x.n + cfg.toExtendToCfg.edgeScratchSize m
    let F2 : Assn := (0 ↦ x.n) * (1 ↦ m) *
      Assn.free (arenaP + used2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m - used2)
    let es2 : List Expr :=
      [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 15, .reg 5, .reg 6, .reg 17, .reg 18]
    let vs2 : List ℕ := [2, x.n, m, sP, Δ, μ, cP, arenaP, eScr2P, dictH]
    have hev2 : EvalsArgsO O.isPriv w ρ₁
        (((multiLemmaC2OSpec cfg K w).withCost fun y _ =>
          multiLemmaC2ProgBudget cfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).pre
          x_c2 vs2 ds₁ * F2) es2 vs2 :=
      evalsArgsO_regs [3, 1, 2, 4, 14, 15, 5, 6, 17, 18] vs2
        (by simp [ρ₁, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ14, hρ15, hρ18, vs2, m, sP, cP, arenaP, Δ, μ, G])
    have hargSz2 : argsSize es2 = 10 := by simp [es2, argsSize, Expr.size]
    have hcall2 : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₁⌝ * $ (c₁ - 1 - (C2 : ℤ)) *
          (((multiLemmaC2OSpec cfg K w).withCost fun y _ =>
            multiLemmaC2ProgBudget cfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).pre
            x_c2 vs2 ds₁ * F2))
        (.call 16 multiC2P es2)
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⨆ v, ⌜ρ' = Function.update ρ₁ 16 v⌝ *
            $ (c₁ - 1 - (C2 : ℤ) - (argsSize es2 + 1)) *
            (((multiLemmaC2OSpec cfg K w).withCost fun y _ =>
              multiLemmaC2ProgBudget cfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).post
              x_c2 vs2 ds₁ v ds' * F2))) ε := by
      refine (OTriP.call (O := O) (w := w) (p := p) (r := 16) (f := multiC2P)
        (args := es2) (x := x_c2) (vs := vs2) (ρ := ρ₁) (ds := ds₁)
        (c := c₁ - 1 - (C2 : ℤ)) (F := F2) hc2 hev2).conseq
        (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
      obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
      obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
      exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
    refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := ε) hcall2 ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) le_rfl
    · -- After Stage 2: run Stage 3 (`multiC4P`) ;; writeOut
      refine OTriP.exists_pre fun rv2 => OTriP.of_regs fun ρ₂ _ => OTriP.of_oracle fun ds₂ => ?_
      refine OTriP.mono_pre (P := fun ρ' ds' =>
        ⨆ (col2 : List ℕ),
          ⌜ρ₂ = Function.update ρ₁ 16 rv2 ∧ dictCleanInv dictH K ds₂ ∧ col2.length = m ∧
            G.IsPartialColoring (Δ + μ) (colOfList m col2) ∧
            (G.uncolored (colOfList m col2)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
            (Δ ≤ 2 → (G.uncolored (colOfList m col2)).card = 0)⌝ *
          (⌜ρ' = ρ₂ ∧ ds' = ds₂⌝ * $ (c₁ - 1 - (C2 : ℤ) - 11) *
            ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
             Assn.list sP (List.range m) * Assn.list cP col2 *
             Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
      · refine OTriP.exists_pre fun col2 => OTriP.pure_pre ?_
        rintro ⟨hρ2_eq, hDs2, hcol2_len, hpart2, hunc2, hle2_2⟩
        let x_c4 : LemmaC2Input := ⟨x.n, x.es, x.hloop, col2⟩
        let c₂ := c₁ - 1 - (C2 : ℤ) - 11
        have har_le : lemmaC4ArenaSize vCfg x.n m ≤ appCArenaSize cfg.toExtendToCfg vCfg x.n m :=
          lemmaC4ArenaSize_le_appCArenaSize cfg.toExtendToCfg vCfg x.n m
        have har_split : Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
            Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m) *
            Assn.free (arenaP + lemmaC4ArenaSize vCfg x.n m)
              (appCArenaSize cfg.toExtendToCfg vCfg x.n m - lemmaC4ArenaSize vCfg x.n m) :=
          free_split_add arenaP (lemmaC4ArenaSize vCfg x.n m)
            (appCArenaSize cfg.toExtendToCfg vCfg x.n m) har_le
        let F3 : Assn := (0 ↦ x.n) * (1 ↦ m) *
          Assn.free (arenaP + lemmaC4ArenaSize vCfg x.n m)
            (appCArenaSize cfg.toExtendToCfg vCfg x.n m - lemmaC4ArenaSize vCfg x.n m)
        let es3 : List Expr :=
          [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 15, .reg 5, .reg 6, .reg 18]
        let vs3 : List ℕ := [2, x.n, m, sP, Δ, μ, cP, arenaP, dictH]
        have hev3 : EvalsArgsO O.isPriv w ρ₂
            (((multiLemmaC4OSpec vCfg K w).withCost fun y _ =>
              lemmaC4ProgBudget vCfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).pre
              x_c4 vs3 ds₂ * F3) es3 vs3 :=
          evalsArgsO_regs [3, 1, 2, 4, 14, 15, 5, 6, 18] vs3
            (by simp [hρ2_eq, ρ₁, hρ1, hρ2, hρ3, hρ4, hρ5, hρ6, hρ14, hρ15, hρ18, vs3, m, sP, cP, arenaP, Δ, μ, G])
        have hargSz3 : argsSize es3 = 9 := by simp [es3, argsSize, Expr.size]
        have hcall3 : OTriP O w p
            (fun ρ' ds' => ⌜ρ' = ρ₂ ∧ ds' = ds₂⌝ * $ (c₂ - 1 - (C3 : ℤ)) *
              (((multiLemmaC4OSpec vCfg K w).withCost fun y _ =>
                lemmaC4ProgBudget vCfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).pre
                x_c4 vs3 ds₂ * F3))
            (.call 16 multiC4P es3)
            (fun o ρ' ds' => ⌜o = .normal⌝ *
              (⨆ v, ⌜ρ' = Function.update ρ₂ 16 v⌝ *
                $ (c₂ - 1 - (C3 : ℤ) - (argsSize es3 + 1)) *
                (((multiLemmaC4OSpec vCfg K w).withCost fun y _ =>
                  lemmaC4ProgBudget vCfg d y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg).post
                  x_c4 vs3 ds₂ v ds' * F3))) ε := by
          refine (OTriP.call (O := O) (w := w) (p := p) (r := 16) (f := multiC4P)
            (args := es3) (x := x_c4) (vs := vs3) (ρ := ρ₂) (ds := ds₂)
            (c := c₂ - 1 - (C3 : ℤ)) (F := F3) hc4 hev3).conseq
            (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
          obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
          obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
          refine Assn.le_mul_gc _ h' c' ?_
          refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
          exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
        refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0) hcall3 ?_).conseq
          (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by simp)
        · -- After Stage 3: `writeOutP(cP, m); return res`
          refine OTriP.exists_pre fun rv3 => OTriP.of_regs fun ρ₃ _ => OTriP.of_oracle fun ds₃ => ?_
          refine OTriP.mono_pre (P := fun ρ' ds' =>
            ⨆ (col' : List ℕ),
              ⌜ρ₃ = Function.update ρ₂ 16 rv3 ∧ col'.length = m ∧
                G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
              ((⌜ρ' = ρ₃ ∧ ds' = ds₃⌝ * $ (Cw : ℤ) *
                ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                 Assn.list cP col')) * Assn.gc)) ?_ ?_
          · refine OTriP.exists_pre fun col' => OTriP.pure_pre ?_
            rintro ⟨hρ3_eq, hcol'_len, hfull'⟩
            have hρ3_5 : ρ₃ 5 = 3 * m + 2 := by
              rw [hρ3_eq, Function.update_of_ne (by decide), hρ2_eq, Function.update_of_ne (by decide)]
              simp [ρ₁, hρ5, m]
            have hρ3_2 : ρ₃ 2 = m := by
              rw [hρ3_eq, Function.update_of_ne (by decide), hρ2_eq, Function.update_of_ne (by decide)]
              simp [ρ₁, hρ2, m]
            have hwr := OTriP.of_otri (OTri.frame (R := Assn.gc) (appCWriteOutSuffix_otri (O := O)
              hwrite hno_write x.es col' ρ₃ ds₃ hcol'_len (by omega) hρ3_2 hρ3_5))
            refine hwr.conseq (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
            obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hgc⟩ := hx
            obtain ⟨⟨hval, rfl⟩, hL⟩ := Assn.pure_mul_apply.mp hp1
            refine Assn.mul_le_mul_of_le (Assn.le_iSup_of col' le_rfl) le_rfl _ _ ?_
            rw [mul_assoc]
            refine Assn.pure_mul_apply.mpr ⟨⟨by rw [hval, hcol'_len],
              appCMulti_isValidColoring_of_fullColoring hcol'_len hfull'⟩, ?_⟩
            exact ⟨h1, h2, c1, c2, hd, rfl, rfl, hL, hgc⟩
          · intro ρ' ds' h' c' hx
            obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
            obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
            obtain ⟨hρ3_eq, h3⟩ := Assn.pure_credits_apply.mp h2
            rw [hargSz3] at h3
            obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
            dsimp only [OSpec.withCost, multiLemmaC4OSpec] at hP
            obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
            obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
            obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
            obtain ⟨dictH', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
            obtain ⟨col', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
            simp only [mul_assoc] at p5
            obtain ⟨⟨ha', -, -, hcol'_len, hfull'⟩, hheap⟩ := Assn.pure_mul_apply.mp p5
            dsimp only [vs3] at ha'
            simp only [List.cons.injEq, and_true] at ha'
            rcases ha' with ⟨rfl, -, -, rfl, -, -, rfl, -, rfl⟩
            have hrearr : ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                Assn.list cP col') *
                (Assn.list sP (List.range m) *
                  Assn.free (arenaP + lemmaC4ArenaSize vCfg x.n m)
                    (appCArenaSize cfg.toExtendToCfg vCfg x.n m - lemmaC4ArenaSize vCfg x.n m)) =
                (Assn.list 2 (edgeCells (toNatEdges x.es)) *
                  (Assn.list sP (List.range m) * Assn.list cP col')) * F3 := by
              dsimp only [F3]; ac_rfl
            have htot : (((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                Assn.list cP col') *
                (Assn.list sP (List.range m) *
                  Assn.free (arenaP + lemmaC4ArenaSize vCfg x.n m)
                    (appCArenaSize cfg.toExtendToCfg vCfg x.n m - lemmaC4ArenaSize vCfg x.n m)))
                (h_p.union h_f) (c_p + c_f) := by
              rw [hrearr]; exact ⟨h_p, h_f, c_p, c_f, hd, rfl, rfl, hheap, hF⟩
            obtain ⟨h_keep, h_drop, c_keep, c_drop, hd', hun', hc_eq', hKeep, hDrop⟩ := htot
            have hcd0 : c_drop = 0 :=
              (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _))
                h_drop c_drop hDrop
            refine (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩
            refine Assn.pure_mul_apply.mpr ⟨⟨hρ3_eq, hcol'_len, hfull'⟩, ?_⟩
            refine ⟨h_keep, h_drop, c_keep + (Cw : ℤ), c' - (c_keep + (Cw : ℤ)), hd', hun', by ring, ?_, ?_⟩
            · refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
              simpa only [add_sub_cancel_right] using hKeep
            · rw [Assn.gc_apply]; dsimp only [c₂, c₁, C2, C3, Cw, Δ, G, m] at hc_eq hc_eq' ⊢; omega
        · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          refine Assn.le_mul_gc _ h' c' ?_
          refine Assn.credits_mul_apply.mpr ?_
          refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
              Assn.list sP (List.range m) * Assn.list cP col2 *
              Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
              (Assn.list 2 (edgeCells (toNatEdges x.es)) *
               Assn.list sP (List.range m) *
               Assn.list cP col2 *
               Assn.free arenaP (lemmaC4ArenaSize vCfg x.n m)) * F3 := by
            dsimp only [F3]; rw [har_split]; ac_rfl
          rw [hrearr] at hH
          obtain ⟨h_c4, h_f3, c_c4, c_f3, hd, rfl, hc_eq, hC4, hF3⟩ := hH
          refine ⟨h_c4, h_f3, c_c4 + (C3 : ℤ), c_f3, hd, rfl, by omega, ?_, hF3⟩
          dsimp only [OSpec.withCost, multiLemmaC4OSpec]
          refine Assn.mul_credits_apply.mpr ?_
          refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
            (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP,
            (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩
          simp only [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs2, hKcapV, hn2, hnm, Nat.le_of_lt hΔn, hcol2_len,
            hpart2, hunc2, hle2_2, hv_wb,
            by
              dsimp only [arenaP, x_c4, m] at halg har_le ⊢
              unfold appCAlgSpace at halg; omega,
            by omega, by dsimp only [cP]; unfold appCAlgSpace at halg; omega⟩, ?_⟩
          have hc_id : c_c4 + (C3 : ℤ) - (lemmaC4ProgBudget vCfg d x_c4.es.length
              (EdgeGraph.ofEdgeList x_c4.es x_c4.hloop).maxDeg : ℕ) = c_c4 := by
            change c_c4 + (lemmaC4ProgBudget vCfg d m Δ : ℤ) - (lemmaC4ProgBudget vCfg d m Δ : ℤ) = c_c4
            ring
          rw [hc_id]
          simpa only [mul_assoc] using hC4
      · intro ρ' ds' h' c' hx
        obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
        obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
        obtain ⟨hρ2_eq, h3⟩ := Assn.pure_credits_apply.mp h2
        rw [hargSz2] at h3
        obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
        dsimp only [OSpec.withCost, multiLemmaC2OSpec] at hP
        obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
        obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
        obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
        obtain ⟨vScrP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
        obtain ⟨eScrP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
        obtain ⟨dictH', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
        obtain ⟨col2, p7⟩ := (Assn.iSup_apply _ _ _).mp p6
        simp only [mul_assoc] at p7
        obtain ⟨⟨ha', -, hDs2, hcol2_len, hpart2, hunc2, hle2_2⟩, hPC⟩ := Assn.pure_mul_apply.mp p7
        dsimp only [vs2] at ha'
        simp only [List.cons.injEq, and_true] at ha'
        rcases ha' with ⟨rfl, -, -, rfl, -, -, rfl, rfl, rfl, rfl⟩
        refine (Assn.iSup_apply _ _ _).mpr ⟨col2, ?_⟩
        refine Assn.pure_mul_apply.mpr ⟨⟨hρ2_eq, hDs2, hcol2_len, hpart2, hunc2, hle2_2⟩,
          Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
        have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
            Assn.list sP (List.range m) * Assn.list cP col2 *
            Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
            (Assn.list 2 (edgeCells (toNatEdges x.es)) *
             (Assn.list sP (List.range m) *
              (Assn.list cP col2 *
               (Assn.list arenaP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                Assn.list eScr2P (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0))))) * F2 := by
          dsimp only [F2, used2, eScr2P]
          rw [hsp2.2]
          have hvs : arenaP + cfg.toExtendToCfg.vertScratchSize x.n =
              arenaP + cfg.toExtendToCfg.vertArrays * x.n := by
            unfold ExtendToCfg.vertScratchSize; ring
          rw [hvs]; ac_rfl
        rw [hrearr]
        exact ⟨h_p, h_f, c_p, c_f, hd, rfl, by omega, hPC, hF⟩
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
          Assn.list sP (List.range m) * Assn.list cP col1 *
          Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
          (Assn.list 2 (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) *
           Assn.list cP col1 *
           Assn.list arenaP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
           Assn.list eScr2P (List.replicate (cfg.toExtendToCfg.edgeScratchSize m) 0)) * F2 := by
        dsimp only [F2, used2, eScr2P]
        rw [hsp2.2]
        have hvs : arenaP + cfg.toExtendToCfg.vertScratchSize x.n =
            arenaP + cfg.toExtendToCfg.vertArrays * x.n := by
          unfold ExtendToCfg.vertScratchSize; ring
        rw [hvs]; ac_rfl
      dsimp only [H_in] at hH
      rw [hrearr] at hH
      obtain ⟨h_c2, h_f2, c_c2, c_f2, hd, rfl, hc_eq, hC2, hF2⟩ := hH
      refine ⟨h_c2, h_f2, c_c2 + (C2 : ℤ), c_f2, hd, rfl, by omega, ?_, hF2⟩
      dsimp only [OSpec.withCost, multiLemmaC2OSpec]
      refine Assn.mul_credits_apply.mpr ?_
      refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
        (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP,
        (Assn.iSup_apply _ _ _).mpr ⟨eScr2P, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs1, hKcapE, hn2, hnm, hcol1_len, hpart1, hunc1, hle2, hext_wb,
        by
          dsimp only [x_c2, m] at halg ⊢
          unfold appCAlgSpace appCArenaSize appCArenaSlopeN at halg
          have h1 : 4200002 * x.n ≤
              max (2 + cfg.toExtendToCfg.vertArrays) (max vCfg.vertArrays 4200002) * x.n :=
            Nat.mul_le_mul_right x.n (le_trans (le_max_right _ _) (le_max_right _ _))
          omega⟩, ?_⟩
      have hc_id : c_c2 + (C2 : ℤ) - (multiLemmaC2ProgBudget cfg d x_c2.es.length
          (EdgeGraph.ofEdgeList x_c2.es x_c2.hloop).maxDeg : ℕ) = c_c2 := by
        change c_c2 + (multiLemmaC2ProgBudget cfg d m Δ : ℤ) -
          (multiLemmaC2ProgBudget cfg d m Δ : ℤ) = c_c2
        ring
      rw [hc_id]
      simpa only [mul_assoc] using hC2
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.credits_mul_apply.mpr ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    have hc_eq : c' - 1 - (c₀ - 1) = c' - c₀ := by ring
    exact (congrArg _ hc_eq).mpr hH

/-! ### 3. `n ≤ Δ` deterministic bypass: `multiBypassOut_otri` -/

/-- Factored `n ≤ Δ` deterministic bypass tail: computes `eScrVP := arenaP + vVertArrays * n`,
runs `multiVizBatchP` threading `dictH` (reg 18) on the Stage 1 partial coloring (costing `O(m)` by
`bypass_vizingBatchCost_le`), and `writeOutP`, returning `m`. -/
theorem multiBypassOut_otri {extCfg : ExtendToCfg} {vCfg : VizingBatchExtendCfg}
    {K : ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {multiVizBatchP writeOutP : ℕ}
    (hvbatch : MultiVizingBatchExtendMeets vCfg K O w p multiVizBatchP)
    (hwrite : MeetsPriv w p writeOutP
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle O writeOutP)
    (x : AppCMultiInput) (col1 : List ℕ) (ρ₀ : Regs) (ds₁ : DS9.DictState) (dictH : ℕ) (c₀ : ℤ)
    (hρ1 : ρ₀ 1 = x.n) (hρ2 : ρ₀ 2 = x.es.length) (hρ3 : ρ₀ 3 = 2)
    (hρ5 : ρ₀ 5 = 3 * x.es.length + 2) (hρ6 : ρ₀ 6 = 4 * x.es.length + 2)
    (hρ14 : ρ₀ 14 = (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hρ15 : ρ₀ 15 = (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
    (hρ18 : ρ₀ 18 = dictH)
    (hDs1 : dictCleanInv dictH K ds₁)
    (hKcapV : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hn2 : 2 ≤ x.n)
    (hnΔ : x.n ≤ (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hcol1_len : col1.length = x.es.length)
    (hpart1 : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
      (colOfList x.es.length col1))
    (hunc1 : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length col1)).card ≤
      ceilDiv x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (halg : appCAlgSpace extCfg vCfg x.n x.es.length + 2 < 2 ^ w)
    (hv_wb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (h100 : 100 < 2 ^ w)
    (hc0 : ((vCfg.C_init + 6 * vCfg.C_edge) * (x.es.length + 1) : ℤ) +
      (17 * x.es.length + 80 : ℤ) ≤ c₀) :
    let m := x.es.length
    let sP := 2 + 2 * m
    let cP := 3 * m + 2
    let arenaP := 4 * m + 2
    OTri O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ c₀ *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) * Assn.list cP col1 *
         Assn.free arenaP (appCArenaSize extCfg vCfg x.n m)))
      (multiBypassOutStmt vCfg.vertArrays multiVizBatchP writeOutP)
      (fun o _ _ => ⨆ (col' : List ℕ),
        ⌜o.value = col'.length ∧ x.IsValidColoring col'⌝ * Assn.list 0 col') := by
  intro m sP cP arenaP
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  let eScrVP := arenaP + vCfg.vertArrays * x.n
  let lam1 := ceilDiv m Δ
  let Cv := vizingBatchExtendCost vCfg x.n m Δ lam1
  let Cw := 17 * m + 40
  let H_in : Assn :=
    (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
    Assn.list sP (List.range m) * Assn.list cP col1 *
    Assn.free arenaP (appCArenaSize extCfg vCfg x.n m)
  have hΔm : Δ ≤ m := by
    have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
    simpa [hcard] using G.maxDeg_le_card_edges
  have hCv_le : Cv ≤ (vCfg.C_init + 6 * vCfg.C_edge) * (m + 1) := by
    unfold Cv vizingBatchExtendCost
    exact bypass_vizingBatchCost_le (by dsimp only [Δ, G] at hnΔ ⊢; omega : 1 ≤ Δ) hnΔ hΔm le_rfl
  have hvused_le : vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m ≤
      appCArenaSize extCfg vCfg x.n m := by
    have h1 : vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m ≤ lemmaC4ArenaSize vCfg x.n m := by
      unfold lemmaC4ArenaSize; exact le_max_left _ _
    have h2 : lemmaC4ArenaSize vCfg x.n m ≤ appCArenaSize extCfg vCfg x.n m :=
      lemmaC4ArenaSize_le_appCArenaSize extCfg vCfg x.n m
    omega
  have heScrV_lt : eScrVP < 2 ^ w := by
    dsimp only [eScrVP, arenaP, m] at hvused_le ⊢
    unfold appCAlgSpace at halg
    unfold VizingBatchExtendCfg.vertScratchSize at hvused_le
    omega
  have hvv_lt : vCfg.vertArrays < 2 ^ w := by
    have := Nat.le_mul_of_pos_right vCfg.vertArrays (by omega : 0 < x.n)
    dsimp only [eScrVP] at heScrV_lt; omega
  -- Step 0: `eScrVP := arenaP + vVertArrays * n`
  have hev17 : EvalsToO O.isPriv w ρ₀ H_in
      (.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))) eScrVP := by
    intro st h c hρ _ _ _
    have hmul_lt : BinOp.mul.eval vCfg.vertArrays x.n < 2 ^ w := by
      dsimp only [BinOp.eval, eScrVP] at heScrV_lt ⊢; omega
    simp only [Expr.evalOut, hρ, hρ6, hρ1, ite_eq_left hvv_lt, ite_eq_left hmul_lt]
    exact ite_eq_left (by dsimp only [BinOp.eval]; exact heScrV_lt)
  have hassign17 : OTri O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ (c₀ - 1) * H_in)
      (.assign 17 (.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))))
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = Function.update ρ₀ 17 eScrVP ∧ ds' = ds₁⌝ * $ (c₀ - 1 - 10) * H_in)) := by
    have ha := OTri.assign (O := O) (w := w) (p := p) (ds := ds₁) (r := 17) (c := c₀ - 1) hev17
    refine ha.conseq (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_)
    obtain ⟨⟨ho, hρ', hds'⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    have hsz : (Expr.bin .add (.reg 6) (.bin .mul (.const vCfg.vertArrays) (.reg 1))).size = 5 := rfl
    rw [hsz] at hH
    refine ⟨h', Heap.empty, c' - 4, 4, Heap.disjoint_empty_right h', (Heap.union_empty h').symm,
      by ring, ?_, by rw [Assn.gc_apply]; omega⟩
    refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨hρ', hds'⟩, ?_⟩⟩
    have hc_eq : c' - 4 - (c₀ - 1 - 10) = c' - (c₀ - 1 - ((5 : ℕ) + 1)) := by ring
    exact (congrArg (H_in h') hc_eq).mpr hH
  unfold multiBypassOutStmt
  refine (OTri.seq_normal hassign17 ?_).conseq
    (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  · -- Step 1: `multiVizBatchP` ;; `writeOutP` ;; `return`
    let ρ₁ := Function.update ρ₀ 17 eScrVP
    let c₁ := c₀ - 1 - 10
    let x_v : VizingBatchExtendInput := ⟨x.n, x.es, x.hloop, col1, lam1⟩
    let usedV := vCfg.vertScratchSize x.n + vCfg.edgeScratchSize m
    have hspV : Assn.free arenaP (appCArenaSize extCfg vCfg x.n m) =
        Assn.list arenaP (List.replicate (vCfg.vertScratchSize x.n) 0) *
        Assn.list eScrVP (List.replicate (vCfg.edgeScratchSize m) 0) *
        Assn.free (arenaP + usedV) (appCArenaSize extCfg vCfg x.n m - usedV) := by
      have h1 : arenaP + vCfg.vertScratchSize x.n = eScrVP := by
        dsimp only [eScrVP]; unfold VizingBatchExtendCfg.vertScratchSize; ring
      have h2 : eScrVP + vCfg.edgeScratchSize m = arenaP + usedV := by
        dsimp only [usedV]; omega
      rw [free_split_add arenaP (vCfg.vertScratchSize x.n) (appCArenaSize extCfg vCfg x.n m) (by omega)]
      rw [h1, free_split_add eScrVP (vCfg.edgeScratchSize m)
        (appCArenaSize extCfg vCfg x.n m - vCfg.vertScratchSize x.n) (by omega), h2]
      have hsub : appCArenaSize extCfg vCfg x.n m - vCfg.vertScratchSize x.n - vCfg.edgeScratchSize m =
          appCArenaSize extCfg vCfg x.n m - usedV := by dsimp only [usedV]; omega
      rw [hsub]; ac_rfl
    let Fv : Assn := (0 ↦ x.n) * (1 ↦ m) * Assn.list sP (List.range m) *
      Assn.free (arenaP + usedV) (appCArenaSize extCfg vCfg x.n m - usedV)
    let esV : List Expr :=
      [.reg 3, .reg 1, .reg 2, .reg 14, .reg 15, .reg 5, .reg 6, .reg 17, .reg 18]
    let vsV : List ℕ := [2, x.n, m, Δ, μ, cP, arenaP, eScrVP, dictH]
    have hevV : EvalsArgsO O.isPriv w ρ₁
        (((multiVizingBatchExtendOSpec vCfg K w).withCost fun y _ =>
          vizingBatchExtendCost vCfg y.n y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg y.rem).pre
          x_v vsV ds₁ * Fv) esV vsV :=
      evalsArgsO_regs [3, 1, 2, 14, 15, 5, 6, 17, 18] vsV
        (by simp [ρ₁, hρ1, hρ2, hρ3, hρ5, hρ6, hρ14, hρ15, hρ18, vsV, m, cP, arenaP, Δ, μ, G])
    have hargSzV : argsSize esV = 9 := by simp [esV, argsSize, Expr.size]
    have hcallV : OTri O w p
        (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₁⌝ * $ (c₁ - 1 - (Cv : ℤ)) *
          (((multiVizingBatchExtendOSpec vCfg K w).withCost fun y _ =>
            vizingBatchExtendCost vCfg y.n y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg y.rem).pre
            x_v vsV ds₁ * Fv))
        (.call 16 multiVizBatchP esV)
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⨆ v, ⌜ρ' = Function.update ρ₁ 16 v⌝ *
            $ (c₁ - 1 - (Cv : ℤ) - (argsSize esV + 1)) *
            (((multiVizingBatchExtendOSpec vCfg K w).withCost fun y _ =>
              vizingBatchExtendCost vCfg y.n y.es.length (EdgeGraph.ofEdgeList y.es y.hloop).maxDeg y.rem).post
              x_v vsV ds₁ v ds' * Fv))) := by
      refine (OTri.call (O := O) (w := w) (p := p) (r := 16) (f := multiVizBatchP)
        (args := esV) (x := x_v) (vs := vsV) (ρ := ρ₁) (ds := ds₁)
        (c := c₁ - 1 - (Cv : ℤ)) (F := Fv) hvbatch hevV).conseq
        (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_)
      obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
      obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
      exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
    refine (OTri.seq_normal hcallV ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _)
    · -- After `multiVizBatchP`: `writeOutP(cP, m); return res`
      refine OTri.exists_pre fun rvV => OTri.of_regs fun ρ₂ _ => OTri.of_oracle fun ds₂ => ?_
      refine OTri.mono_pre (P := fun ρ' ds' =>
        ⨆ (col' : List ℕ),
          ⌜ρ₂ = Function.update ρ₁ 16 rvV ∧ col'.length = m ∧
            G.IsFullColoring (Δ + μ) (colOfList m col')⌝ *
          ((⌜ρ' = ρ₂ ∧ ds' = ds₂⌝ * $ (Cw : ℤ) *
            ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
             Assn.list cP col')) * Assn.gc)) ?_ ?_
      · refine OTri.exists_pre fun col' => OTri.pure_pre ?_
        rintro ⟨hρ2_eq, hcol'_len, hfull'⟩
        have hρ2_5 : ρ₂ 5 = 3 * m + 2 := by
          rw [hρ2_eq, Function.update_of_ne (by decide)]; simp [ρ₁, hρ5, m]
        have hρ2_2 : ρ₂ 2 = m := by
          rw [hρ2_eq, Function.update_of_ne (by decide)]; simp [ρ₁, hρ2, m]
        have hwr := OTri.frame (R := Assn.gc) (appCWriteOutSuffix_otri (O := O)
          hwrite hno_write x.es col' ρ₂ ds₂ hcol'_len (by omega) hρ2_2 hρ2_5)
        refine hwr.conseq (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_)
        obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hgc⟩ := hx
        obtain ⟨⟨hval, rfl⟩, hL⟩ := Assn.pure_mul_apply.mp hp1
        refine Assn.mul_le_mul_of_le (Assn.le_iSup_of col' le_rfl) le_rfl _ _ ?_
        rw [mul_assoc]
        refine Assn.pure_mul_apply.mpr ⟨⟨by rw [hval, hcol'_len],
          appCMulti_isValidColoring_of_fullColoring hcol'_len hfull'⟩, ?_⟩
        exact ⟨h1, h2, c1, c2, hd, rfl, rfl, hL, hgc⟩
      · intro ρ' ds' h' c' hx
        obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
        obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
        obtain ⟨hρ2_eq, h3⟩ := Assn.pure_credits_apply.mp h2
        rw [hargSzV] at h3
        obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
        dsimp only [OSpec.withCost, multiVizingBatchExtendOSpec] at hP
        obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
        obtain ⟨cP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
        obtain ⟨vScrP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
        obtain ⟨eScrP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
        obtain ⟨dictH', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
        obtain ⟨col', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
        simp only [mul_assoc] at p6
        obtain ⟨⟨ha', -, -, hcol'_len, hfull'⟩, hheap⟩ := Assn.pure_mul_apply.mp p6
        dsimp only [vsV] at ha'
        simp only [List.cons.injEq, and_true] at ha'
        rcases ha' with ⟨rfl, -, -, -, -, rfl, rfl, rfl, rfl⟩
        have hrearr : ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
            Assn.list cP col') *
            (Assn.list sP (List.range m) *
              Assn.list arenaP (List.replicate (vCfg.vertScratchSize x.n) 0) *
              Assn.list eScrVP (List.replicate (vCfg.edgeScratchSize m) 0) *
              Assn.free (arenaP + usedV) (appCArenaSize extCfg vCfg x.n m - usedV)) =
            (Assn.list 2 (edgeCells (toNatEdges x.es)) *
              (Assn.list cP col' *
               (Assn.list arenaP (List.replicate (vCfg.vertScratchSize x.n) 0) *
                Assn.list eScrVP (List.replicate (vCfg.edgeScratchSize m) 0)))) * Fv := by
          dsimp only [Fv]; ac_rfl
        have htot : (((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
            Assn.list cP col') *
            (Assn.list sP (List.range m) *
              Assn.list arenaP (List.replicate (vCfg.vertScratchSize x.n) 0) *
              Assn.list eScrVP (List.replicate (vCfg.edgeScratchSize m) 0) *
              Assn.free (arenaP + usedV) (appCArenaSize extCfg vCfg x.n m - usedV)))
            (h_p.union h_f) (c_p + c_f) := by
          rw [hrearr]; exact ⟨h_p, h_f, c_p, c_f, hd, rfl, rfl, hheap, hF⟩
        obtain ⟨h_keep, h_drop, c_keep, c_drop, hd', hun', hc_eq', hKeep, hDrop⟩ := htot
        have hcd0 : c_drop = 0 :=
          (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_mul
            (Assn.zeroCredit_list _ _) (Assn.zeroCredit_list _ _)) (Assn.zeroCredit_list _ _))
            (Assn.zeroCredit_list _ _)) h_drop c_drop hDrop
        refine (Assn.iSup_apply _ _ _).mpr ⟨col', ?_⟩
        refine Assn.pure_mul_apply.mpr ⟨⟨hρ2_eq, hcol'_len, hfull'⟩, ?_⟩
        refine ⟨h_keep, h_drop, c_keep + (Cw : ℤ), c' - (c_keep + (Cw : ℤ)), hd', hun', by ring, ?_, ?_⟩
        · refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          simpa only [add_sub_cancel_right] using hKeep
        · rw [Assn.gc_apply]
          have hCvZ : (Cv : ℤ) ≤ ((vCfg.C_init + 6 * vCfg.C_edge) * (x.es.length + 1) : ℤ) := by
            exact_mod_cast hCv_le
          dsimp only [c₁, Cw, m] at hc_eq hc_eq' hCvZ ⊢; omega
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
          Assn.list sP (List.range m) * Assn.list cP col1 *
          Assn.free arenaP (appCArenaSize extCfg vCfg x.n m) =
          (Assn.list 2 (edgeCells (toNatEdges x.es)) *
           Assn.list cP col1 *
           Assn.list arenaP (List.replicate (vCfg.vertScratchSize x.n) 0) *
           Assn.list eScrVP (List.replicate (vCfg.edgeScratchSize m) 0)) * Fv := by
        dsimp only [Fv]; rw [hspV]; ac_rfl
      dsimp only [H_in] at hH
      rw [hrearr] at hH
      obtain ⟨h_v, h_f, c_v, c_f, hd, rfl, hc_eq, hV, hF⟩ := hH
      refine ⟨h_v, h_f, c_v + (Cv : ℤ), c_f, hd, rfl, by omega, ?_, hF⟩
      dsimp only [OSpec.withCost, multiVizingBatchExtendOSpec]
      refine Assn.mul_credits_apply.mpr ?_
      refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨cP,
        (Assn.iSup_apply _ _ _).mpr ⟨arenaP, (Assn.iSup_apply _ _ _).mpr ⟨eScrVP,
        (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩
      simp only [mul_assoc]
      refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs1, hKcapV, hcol1_len, hpart1, hunc1, hv_wb⟩, ?_⟩
      have hc_id : c_v + (Cv : ℤ) - (vizingBatchExtendCost vCfg x_v.n x_v.es.length
          (EdgeGraph.ofEdgeList x_v.es x_v.hloop).maxDeg x_v.rem : ℕ) = c_v := by
        change c_v + (Cv : ℤ) - (Cv : ℤ) = c_v; ring
      rw [hc_id]
      simpa only [mul_assoc] using hV
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.credits_mul_apply.mpr ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    have hc_eq : c' - 1 - (c₀ - 1) = c' - c₀ := by ring
    exact (congrArg _ hc_eq).mpr hH

/-! ### 4. Post-Stage-1 dispatcher: `multiPostEuler_otriP` -/

/-- Factored post-Stage-1 tail: calls `subMaxDegP` to recover `Delta`, computes `mu := kappa - Delta`,
and branches on `Delta < n` between `multiStage23OutStmt` (failure `2ε`) and `multiBypassOutStmt`
(failure `0`), threading `dictH` (reg 18). -/
theorem multiPostEuler_otriP {cfg : MultiExtendToGenCfg} {vCfg : VizingBatchExtendCfg}
    {K : ℕ} {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {subMaxDegP multiC2P multiC4P multiVizBatchP writeOutP : ℕ} {d : ℕ}
    (hdeg : MeetsPriv w p subMaxDegP
      ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hno_deg : p.NoOracle O subMaxDegP)
    (hc2 : OMeetsP O w p multiC2P
      ((multiLemmaC2OSpec cfg K w).withCost fun x _ =>
        multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc4 : OMeetsP O w p multiC4P
      ((multiLemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hvbatch : MultiVizingBatchExtendMeets vCfg K O w p multiVizBatchP)
    (hwrite : MeetsPriv w p writeOutP
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle O writeOutP)
    (x : AppCMultiInput) (col1 : List ℕ) (ρ_1 : Regs) (ds₁ : DS9.DictState) (dictH : ℕ) (c_post : ℤ)
    (hρ1 : ρ_1 1 = x.n) (hρ2 : ρ_1 2 = x.es.length) (hρ3 : ρ_1 3 = 2)
    (hρ4 : ρ_1 4 = 2 + 2 * x.es.length) (hρ5 : ρ_1 5 = 3 * x.es.length + 2)
    (hρ6 : ρ_1 6 = 4 * x.es.length + 2)
    (hρ13 : ρ_1 13 = (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg +
      (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
    (hρ18 : ρ_1 18 = dictH)
    (hDs1 : dictCleanInv dictH K ds₁)
    (hKcapE : 16 * x.es.length + cfg.dictCapConst ≤ K)
    (hKcapV : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hn2 : 2 ≤ x.n) (hnm : x.n ≤ 2 * x.es.length)
    (hcol1_len : col1.length = x.es.length)
    (hpart1 : (EdgeGraph.ofEdgeList x.es x.hloop).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + (EdgeGraph.ofEdgeList x.es x.hloop).maxMult)
      (colOfList x.es.length col1))
    (hunc1 : ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length col1)).card ≤
      ceilDiv x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
    (hle2 : (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg ≤ 2 →
      ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length col1)).card = 0)
    (halg : appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length + 2 < 2 ^ w)
    (hext_wb : cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w)
    (hv_wb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (h100 : 100 < 2 ^ w)
    (hc_post : (subMaxDegCost x.es.length : ℤ) +
      (multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg : ℤ) +
      (lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg : ℤ) +
      (17 * x.es.length + 140 : ℤ) ≤ c_post) :
    let m := x.es.length
    let sP := 2 + 2 * m
    let cP := 3 * m + 2
    let arenaP := 4 * m + 2
    let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
    OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ_1 ∧ ds' = ds₁⌝ * $ c_post *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) * Assn.list cP col1 *
         Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))
      (multiPostEulerStmt cfg.toExtendToCfg.vertArrays vCfg.vertArrays subMaxDegP
        multiC2P multiC4P multiVizBatchP writeOutP)
      (fun o _ _ => ⨆ (col' : List ℕ),
        ⌜o.value = col'.length ∧ x.IsValidColoring col'⌝ * Assn.list 0 col')
      (ε + ε) := by
  intro m sP cP arenaP ε
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  have hdegO := hdeg.toOracle (O := O) hno_deg
  have hn_le_ar : x.n ≤ appCArenaSize cfg.toExtendToCfg vCfg x.n m := by
    unfold appCArenaSize appCArenaSlopeN
    have h1 : 4200002 * x.n ≤
        max (2 + cfg.toExtendToCfg.vertArrays) (max vCfg.vertArrays 4200002) * x.n :=
      Nat.mul_le_mul_right x.n (le_trans (le_max_right _ _) (le_max_right _ _))
    omega
  have har_n : Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
      Assn.list arenaP (List.replicate x.n 0) *
      Assn.free (arenaP + x.n) (appCArenaSize cfg.toExtendToCfg vCfg x.n m - x.n) :=
    free_split_add arenaP x.n (appCArenaSize cfg.toExtendToCfg vCfg x.n m) hn_le_ar
  let F_deg : Assn := (0 ↦ x.n) * (1 ↦ m) * Assn.list cP col1 *
    Assn.free (arenaP + x.n) (appCArenaSize cfg.toExtendToCfg vCfg x.n m - x.n)
  let x_deg : Σ n : ℕ, List (Fin n × Fin n) × List ℕ := ⟨x.n, x.es, List.range m⟩
  let es_d : List Expr := [.reg 3, .reg 4, .reg 2, .reg 6]
  let vs_d : List ℕ := [2, sP, m, arenaP]
  have hev_d : EvalsArgsO O.isPriv w ρ_1
      ((((subMaxDegSpec w).withCost fun y _ => subMaxDegCost y.2.2.length).toOSpec DS9.DictState).pre
        x_deg vs_d ds₁ * F_deg) es_d vs_d :=
    evalsArgsO_regs [3, 4, 2, 6] vs_d (by simp [hρ2, hρ3, hρ4, hρ6, vs_d, m, sP, arenaP])
  have hargSz_d : argsSize es_d = 4 := by simp [es_d, argsSize, Expr.size]
  let C_deg := subMaxDegCost m
  have hcall_d : OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ_1 ∧ ds' = ds₁⌝ * $ (c_post - 1 - (C_deg : ℤ)) *
        ((((subMaxDegSpec w).withCost fun y _ => subMaxDegCost y.2.2.length).toOSpec DS9.DictState).pre
          x_deg vs_d ds₁ * F_deg))
      (.call 14 subMaxDegP es_d)
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⨆ v, ⌜ρ' = Function.update ρ_1 14 v⌝ *
          $ (c_post - 1 - (C_deg : ℤ) - (argsSize es_d + 1)) *
          ((((subMaxDegSpec w).withCost fun y _ => subMaxDegCost y.2.2.length).toOSpec DS9.DictState).post
            x_deg vs_d ds₁ v ds' * F_deg))) 0 := by
    refine (OTriP.of_otri (OTri.call (O := O) (w := w) (p := p) (r := 14) (f := subMaxDegP)
      (args := es_d) (x := x_deg) (vs := vs_d) (ρ := ρ_1) (ds := ds₁)
      (c := c_post - 1 - (C_deg : ℤ)) (F := F_deg) hdegO hev_d)).conseq
      (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
    obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
    obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
    exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
  unfold multiPostEulerStmt
  refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε + ε) hcall_d ?_).conseq
    (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
  · -- After `subMaxDegP`: `mu := kappa - Delta` ;; `if Delta < n { ... } else { ... }`
    refine OTriP.exists_pre fun rv_d => OTriP.of_regs fun ρ_d _ => OTriP.of_oracle fun ds_d => ?_
    refine OTriP.mono_pre (P := fun ρ' ds' =>
      ⌜ρ_d = Function.update ρ_1 14 Δ ∧ ds_d = ds₁⌝ *
      (⌜ρ' = ρ_d ∧ ds' = ds_d⌝ * $ (c_post - 1 - (C_deg : ℤ) - 5) *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) * Assn.list cP col1 *
         Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
    · refine OTriP.pure_pre fun ⟨hρd_eq, hds_eq⟩ => ?_
      subst hds_eq
      set H_s1 : Assn :=
        (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
        Assn.list sP (List.range m) * Assn.list cP col1 *
        Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)
      let c_d := c_post - 1 - (C_deg : ℤ) - 5
      have hΔm : Δ ≤ m := by
        have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
        simpa [hcard] using G.maxDeg_le_card_edges
      have hμΔ : μ ≤ Δ := G.maxMult_le_maxDeg
      have hμw : μ < 2 ^ w := by unfold appCAlgSpace at halg; omega
      have hev15 : EvalsToO O.isPriv w ρ_d H_s1 (.bin .sub (.reg 13) (.reg 14)) μ := by
        intro st h c hρ _ _ _
        have h13 : ρ_d 13 = Δ + μ := by rw [hρd_eq, Function.update_of_ne (by decide)]; exact hρ13
        have h14 : ρ_d 14 = Δ := by rw [hρd_eq]; simp
        simp only [Expr.evalOut, BinOp.eval, hρ, h13, h14, Nat.add_sub_cancel_left]
        exact ite_eq_left hμw
      have hassign15 : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ_d ∧ ds' = ds_d⌝ * $ (c_d - 1) * H_s1)
          (.assign 15 (.bin .sub (.reg 13) (.reg 14)))
          (fun o ρ' ds' => ⌜o = .normal⌝ *
            (⌜ρ' = Function.update ρ_d 15 μ ∧ ds' = ds_d⌝ * $ (c_d - 1 - 10) * H_s1)) 0 := by
        have ha := OTri.assign (O := O) (w := w) (p := p) (ds := ds_d) (r := 15) (c := c_d - 1) hev15
        refine (OTriP.of_otri ha).conseq (fun _ _ => Assn.le_mul_gc _)
          (fun o ρ' ds' h' c' hx => ?_) le_rfl
        obtain ⟨⟨ho, hρ', hds'⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        have hsz : (Expr.bin .sub (.reg 13) (.reg 14)).size = 3 := rfl
        rw [hsz] at hH
        refine ⟨h', Heap.empty, c' - 6, 6, Heap.disjoint_empty_right h', (Heap.union_empty h').symm,
          by ring, ?_, by rw [Assn.gc_apply]; omega⟩
        refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨hρ', hds'⟩, ?_⟩⟩
        have hc_eq : c' - 6 - (c_d - 1 - 10) = c' - (c_d - 1 - ((3 : ℕ) + 1)) := by ring
        exact (congrArg (H_s1 h') hc_eq).mpr hH
      refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε + ε) hassign15 ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
      · -- Branch `if Delta < n`
        let ρ_b := Function.update ρ_d 15 μ
        let c_b := c_d - 1 - 10
        have hρb1 : ρ_b 1 = x.n := by
          simp [ρ_b, hρd_eq, hρ1]
        have hρb2 : ρ_b 2 = m := by
          simp [ρ_b, hρd_eq, hρ2, m]
        have hρb3 : ρ_b 3 = 2 := by
          simp [ρ_b, hρd_eq, hρ3]
        have hρb4 : ρ_b 4 = sP := by
          simp [ρ_b, hρd_eq, hρ4, sP, m]
        have hρb5 : ρ_b 5 = cP := by
          simp [ρ_b, hρd_eq, hρ5, cP, m]
        have hρb6 : ρ_b 6 = arenaP := by
          simp [ρ_b, hρd_eq, hρ6, arenaP, m]
        have hρb14 : ρ_b 14 = Δ := by
          simp [ρ_b, hρd_eq]
        have hρb15 : ρ_b 15 = μ := by
          simp [ρ_b]
        have hρb18 : ρ_b 18 = dictH := by
          simp [ρ_b, hρd_eq, hρ18]
        have hcond : EvalsToO O.isPriv w ρ_b H_s1 (.bin .lt (.reg 14) (.reg 1))
            (if Δ < x.n then 1 else 0) := by
          intro st h c hρ _ _ _
          simp only [Expr.evalOut, BinOp.eval, hρ, hρb14, hρb1]
          exact ite_eq_left (by split_ifs <;> omega)
        have hsz_lt : (Expr.bin .lt (.reg 14) (.reg 1)).size = 3 := rfl
        refine OTriP.cond hcond (fun hcond_ne => ?_) (fun hcond_eq => ?_)
        · -- True branch (`Δ < n`): `multiStage23OutStmt`
          have hΔn : Δ < x.n := by split_ifs at hcond_ne with h; exact h; exact absurd rfl hcond_ne
          rw [hsz_lt]
          exact multiStage23Out_otriP hc2 hc4 hwrite hno_write x col1 ρ_b ds_d dictH
            (c_b - (3 + 1)) hρb1 hρb2 hρb3 hρb4 hρb5 hρb6 hρb14 hρb15 hρb18 hDs1 hKcapE hKcapV
            hn2 hnm hΔn hcol1_len hpart1 hunc1 hle2 halg hext_wb hv_wb h100
            (by dsimp only [c_b, c_d, C_deg, m] at hc_post ⊢; omega)
        · -- False branch (`n ≤ Δ`): `multiBypassOutStmt`
          have hnΔ : x.n ≤ Δ := by
            by_contra hlt
            have hlt' : Δ < x.n := Nat.lt_of_not_le hlt
            simp [hlt'] at hcond_eq
          have hby_le : (vCfg.C_init + 6 * vCfg.C_edge) * (m + 1) ≤
              lemmaC4ProgBudget vCfg d m Δ := by
            have hm1 : m + 1 ≤ m * (Nat.log 2 Δ + 1) + 1 :=
              Nat.add_le_add_right (Nat.le_mul_of_pos_right m (Nat.succ_pos _)) 1
            have hcoeff : vCfg.C_init + 6 * vCfg.C_edge ≤
                vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000 := by omega
            have hmul := Nat.mul_le_mul hcoeff hm1
            exact le_trans hmul (Nat.le_add_right _ _)
          have hby_leZ : ((vCfg.C_init + 6 * vCfg.C_edge) * (x.es.length + 1) : ℤ) ≤
              (lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg : ℤ) := by
            exact_mod_cast hby_le
          rw [hsz_lt]
          exact ((OTriP.of_otri (multiBypassOut_otri (extCfg := cfg.toExtendToCfg)
            hvbatch hwrite hno_write x col1 ρ_b ds_d dictH (c_b - (3 + 1))
            hρb1 hρb2 hρb3 hρb5 hρb6 hρb14 hρb15 hρb18 hDs1 hKcapV hn2 hnΔ
            hcol1_len hpart1 hunc1 halg hv_wb h100
            (by dsimp only [c_b, c_d, C_deg, m] at hc_post ⊢; linarith))).mono_bound bot_le)
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.credits_mul_apply.mpr ?_
        refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
        have hc_eq : c' - 1 - (c_d - 1) = c' - c_d := by ring
        exact (congrArg (H_s1 h') hc_eq).mpr hH
    · intro ρ' ds' h' c' hx
      obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
      obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
      obtain ⟨hρd_eq, h3⟩ := Assn.pure_credits_apply.mp h2
      rw [hargSz_d] at h3
      obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
      obtain ⟨rfl, hP'⟩ := Assn.pure_mul_apply.mp hP
      dsimp only [subMaxDegSpec] at hP'
      obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP'
      obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
      obtain ⟨degP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
      simp only [mul_assoc] at p3
      obtain ⟨⟨ha', hrv_eq⟩, hheap⟩ := Assn.pure_mul_apply.mp p3
      dsimp only [vs_d] at ha'
      simp only [List.cons.injEq, and_true] at ha'
      rcases ha' with ⟨rfl, rfl, -, rfl⟩
      have hrv_Δ : rv_d = Δ := by
        rw [hrv_eq]; dsimp only [x_deg, m, Δ, G]
        rw [subgraphEdges_range, EdgeGraph.maxDeg_ofEdgeList]
      refine Assn.pure_mul_apply.mpr ⟨⟨by rw [hρd_eq, hrv_Δ], rfl⟩,
        Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
      have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
          Assn.list sP (List.range m) * Assn.list cP col1 *
          Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
          (Assn.list 2 (edgeCells (toNatEdges x.es)) *
           (Assn.list sP (List.range m) * Assn.list arenaP (List.replicate x.n 0))) * F_deg := by
        dsimp only [F_deg]; rw [har_n]; ac_rfl
      rw [hrearr]
      exact ⟨h_p, h_f, c_p, c_f, hd, rfl, by omega, hheap, hF⟩
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.credits_mul_apply.mpr ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
        Assn.list sP (List.range m) * Assn.list cP col1 *
        Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
        (Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list sP (List.range m) *
         Assn.list arenaP (List.replicate x.n 0)) * F_deg := by
      dsimp only [F_deg]; rw [har_n]; ac_rfl
    rw [hrearr] at hH
    obtain ⟨h_d, h_f, c_d, c_f, hd, rfl, hc_eq, hD, hF⟩ := hH
    refine ⟨h_d, h_f, c_d + (C_deg : ℤ), c_f, hd, rfl, by omega, ?_, hF⟩
    dsimp only [Spec.toOSpec, Spec.withCost, subMaxDegSpec]
    refine Assn.mul_credits_apply.mpr ?_
    refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
      (Assn.iSup_apply _ _ _).mpr ⟨arenaP, ?_⟩⟩⟩
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨by simp [x_deg, vs_d, m], x.hloop,
      fun e he => List.mem_range.mp he, by omega⟩, ?_⟩
    have hc_id : c_d + (C_deg : ℤ) - (subMaxDegCost x_deg.2.2.length : ℕ) = c_d := by
      dsimp only [C_deg, x_deg]; simp [m]
    rw [hc_id]
    simpa only [mul_assoc] using hD

/-! ### 5. Top-level multigraph `OMeetsP` theorem (`corC1MultiMainProg_omeetsP`) -/

/-- **Multigraph Corollary C.1 main entry procedure (`OMeetsP` on `entryOSpecFor`)**:
for every `d : ℕ`, procedure `0` under `DS9.rdictOracle w dp isPriv` computes a valid
`(Δ + μ)`-edge coloring of every loopless multigraph without isolated vertices in at most
`corC1MultiTimeConst cfg vCfg d * (m * (log₂ Δ + 1) + 1)` oracle steps with failure probability
at most `(((max n 2 : ℝ≥0∞) ^ d)⁻¹) / 2`, opening the single shared dictionary once when `m ≥ 1`
and never calling `rdictClear`.

Departure from the paper: When `n ≤ Δ`, the procedure bypasses Stage 2 and colors the at most
`⌈m / Δ⌉` uncolored edges left by Stage 1 directly via `multiVizBatchP` in `O(m)` steps (since the
multigraph cost `O(λ₀ (Δ + n))` in Case 1 of Lemma C.4 exceeds `O(m log Δ)` when `Δ ≫ n`). The
specification also assumes no isolated vertices (`n ≤ 2 m`, encoded in `AppCMultiInput`). See
`corrections/paper.md`, "Lemma C.4, Case 1 in multigraphs" and "Corollary C.1, isolated vertices". -/
theorem corC1MultiMainProg_omeetsP {cfg : MultiExtendToGenCfg}
    {vCfg : VizingBatchExtendCfg} {cProg : ℕ} {dp : DS9.RDictProcs} {isPriv : ℕ → Bool}
    {w : ℕ} {p : Program}
    {initRangeP openDictP multiEulerP subMaxDegP multiC2P multiC4P multiVizBatchP writeOutP : ℕ}
    (hO0 : (DS9.rdictOracle w dp isPriv).call 0 = none)
    (hp0 : p.procs[0]? = some (corC1MultiMainProg cfg.toExtendToCfg.vertArrays vCfg.vertArrays
      initRangeP openDictP multiEulerP subMaxDegP multiC2P multiC4P multiVizBatchP writeOutP))
    (hinit : MeetsPriv w p initRangeP
      ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length))
    (hno_init : p.NoOracle (DS9.rdictOracle w dp isPriv) initRangeP)
    (hopen : OMeets (DS9.rdictOracle w dp isPriv) w p openDictP
      ((appCOpenDictOSpec cfg.toExtendToCfg vCfg cProg dp isPriv w).withCost fun x _ =>
        appCOpenDictCost x.2))
    (hdeg : MeetsPriv w p subMaxDegP
      ((subMaxDegSpec w).withCost fun x _ => subMaxDegCost x.2.2.length))
    (hno_deg : p.NoOracle (DS9.rdictOracle w dp isPriv) subMaxDegP)
    (hwrite : MeetsPriv w p writeOutP
      ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle (DS9.rdictOracle w dp isPriv) writeOutP)
    (d : ℕ)
    (heuler : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p multiEulerP
      ((multiEulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
        eulerAppCWhpConst cfg.toExtendToCfg d *
          (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc2 : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p multiC2P
      ((multiLemmaC2OSpec cfg K w).withCost fun x _ =>
        multiLemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc4 : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p multiC4P
      ((multiLemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hvbatch : ∀ K, MultiVizingBatchExtendMeets vCfg K (DS9.rdictOracle w dp isPriv) w p multiVizBatchP) :
    let O := DS9.rdictOracle w dp isPriv
    OMeetsP O w p 0
      (entryOSpecFor O w AppCMultiInput.enc
        (CorC1MultiValid cfg vCfg cProg dp isPriv w)
        (fun x => corC1MultiTimeConst cfg vCfg d *
          (x.es.length * (Nat.log 2 (multiMaxDegree x.es) + 1) + 1))
        (fun x _ out _ => x.IsValidColoring out))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) := by
  intro O
  unfold OMeetsP; rw [hO0]
  refine ⟨_, hp0, fun x args ds₀ => ?_⟩
  let G := EdgeGraph.ofEdgeList x.es x.hloop
  let Δ := G.maxDeg
  let μ := G.maxMult
  let m := x.es.length
  have hΔ_eq : Δ = multiMaxDegree x.es := EdgeGraph.maxDeg_ofEdgeList x.es x.hloop
  let B := corC1MultiTimeConst cfg vCfg d * (m * (Nat.log 2 Δ + 1) + 1)
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  have h3ε : ε + (ε + ε) ≤ (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2 := by
    have hmul3 : ε + (ε + ε) = 3 * ε := by ring
    rw [hmul3]
    exact three_mul_inv_pow_add_three_le_half
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⌜args = [2 + 2 * m] ∧ CorC1MultiValid cfg vCfg cProg dp isPriv w x ds₀⌝ *
    (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
      (Assn.list 0 (encodeGraph x.n x.es) *
       Assn.cells {a | 2 + 2 * m ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))) ?_ ?_
  · refine OTriP.pure_pre ?_
    rintro ⟨rfl, hclosed, hKmin2, hmem, hcb, hkb, hw_lin, htot, heul_wb, hext_wb, hv_wb, h4096, hpriv, hpriv_dict⟩
    have halg : appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length + 2 < 2 ^ w := by
      unfold appCTotalSpace at htot; omega
    have h100 : 100 < 2 ^ w := by omega
    have hOpriv : O.isPriv = isPriv := rfl
    have hnm : x.n ≤ 2 * m := appCMulti_n_le_two_mul_m x
    -- Step 1: read `n := mem[0]; m := mem[1]` and split free cells into workspace
    have hread : OTriP O w p
        (fun ρ' ds' => ⌜ρ' = argRegs [2 + 2 * m] ∧ ds' = ds₀⌝ * $ ((B : ℤ) - 1) *
          (Assn.list 0 (encodeGraph x.n x.es) *
           Assn.cells {a | 2 + 2 * m ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))
        (.seq (.assign 1 (.load (.const 0))) (.assign 2 (.load (.const 1))))
        (fun o ρ' ds' => ⌜o = .normal⌝ *
          (⌜ρ' = argRegs [2 + 2 * m, x.n, m] ∧ ds' = ds₀⌝ * $ ((B : ℤ) - 1 - 20) *
            ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
             Assn.list (2 + 2 * m) (List.replicate m 0) *
             Assn.list (3 * m + 2) (List.replicate m 0) *
             Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) 0 := by
      have hse : OSE O w p [] [2 + 2 * m] ds₀ 20 [(0 ↦ x.n), (1 ↦ m)]
          (.seq (.assign 1 (.load (.const 0))) (.assign 2 (.load (.const 1))))
          (fun o ρ' ds' => ⌜o = .normal ∧ ρ' = argRegs [2 + 2 * m, x.n, m] ∧ ds' = ds₀⌝ *
            $ 0 * ((0 ↦ x.n) * (1 ↦ m))) := by
        sep_run
      let R_rem := $ ((B : ℤ) - 1 - 20) *
        (Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list (2 + 2 * m) (List.replicate m 0) *
         Assn.list (3 * m + 2) (List.replicate m 0) *
         Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m))
      refine (OTriP.of_otri (OTri.frame (R := R_rem) hse)).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_) le_rfl
      · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        have hsplit_ws := cells_to_appC_workspace (w := w) cfg.toExtendToCfg vCfg
          (by simpa [hOpriv] using hpriv) (by omega)
        have hH1 : (((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es))) *
            ((Assn.list (2 + 2 * m) (List.replicate m 0) *
              Assn.list (3 * m + 2) (List.replicate m 0) *
              Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)) * Assn.gc))
            h' (c' - ((B : ℤ) - 1)) := by
          rw [← encodeGraph_assn_split x.es]
          exact Assn.mul_le_mul_of_le le_rfl hsplit_ws h' _ hH
        have hrearr : ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es))) *
            ((Assn.list (2 + 2 * m) (List.replicate m 0) *
              Assn.list (3 * m + 2) (List.replicate m 0) *
              Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)) * Assn.gc) =
            (((0 ↦ x.n) * (1 ↦ m)) *
             (Assn.list 2 (edgeCells (toNatEdges x.es)) *
              Assn.list (2 + 2 * m) (List.replicate m 0) *
              Assn.list (3 * m + 2) (List.replicate m 0) *
              Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m))) * Assn.gc := by
          ac_rfl
        rw [hrearr] at hH1
        obtain ⟨h_use, h_gc, c_use, c_gc, hd_ug, rfl, hc_ug, hUse, hGc⟩ := hH1
        obtain ⟨h_01, h_rest, c_01, c_rest, hd_01, rfl, hc_01, h01, hRest⟩ := hUse
        refine ⟨h_01.union h_rest, h_gc, c' - c_gc, c_gc, hd_ug, rfl, by ring, ?_, hGc⟩
        refine ⟨h_01, h_rest, c_01 + 20, c_rest + ((B : ℤ) - 1 - 20), hd_01, rfl, by omega, ?_, ?_⟩
        · refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          simpa only [List.prod_cons, List.prod_nil, mul_one, add_sub_cancel_right] using h01
        · exact Assn.credits_mul_apply.mpr (by simpa using hRest)
      · obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
        obtain ⟨⟨ho, rfl, rfl⟩, h01⟩ := Assn.pure_credits_apply.mp hp1
        have hR := Assn.credits_mul_apply.mp hp2
        refine Assn.le_mul_gc _ (h1.union h2) (c1 + c2) ?_
        refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
        have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
            Assn.list (2 + 2 * m) (List.replicate m 0) *
            Assn.list (3 * m + 2) (List.replicate m 0) *
            Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
            ((0 ↦ x.n) * (1 ↦ m)) *
            (Assn.list 2 (edgeCells (toNatEdges x.es)) *
             Assn.list (2 + 2 * m) (List.replicate m 0) *
             Assn.list (3 * m + 2) (List.replicate m 0) *
             Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)) := by ac_rfl
        rw [hrearr]
        exact ⟨h1, h2, c1 - 0, c2 - ((B : ℤ) - 1 - 20), hd, rfl, by ring, h01, hR⟩
    unfold corC1MultiMainProg
    refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) hread ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · -- Step 2: branch `if m == 0`
      set ρ_rd := argRegs [2 + 2 * m, x.n, m]
      set H_ws : Assn :=
        (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
        Assn.list (2 + 2 * m) (List.replicate m 0) *
        Assn.list (3 * m + 2) (List.replicate m 0) *
        Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)
      have hρ_m : ρ_rd 2 = m := by simp [ρ_rd, argRegs]
      have hcond_m : EvalsToO O.isPriv w ρ_rd H_ws (.bin .eq (.reg 2) (.const 0))
          (if m = 0 then 1 else 0) := by
        simpa only [hρ_m] using evalsToO_reg_eq_const (isPriv := O.isPriv) (w := w)
          (ρ := ρ_rd) (H := H_ws) (r := 2) (k := 0) (by omega) (by omega)
      refine OTriP.cond hcond_m (fun hm0_ne => ?_) (fun hm0_eq => ?_)
      · -- Case `m = 0`: return `0`
        have hm0 : m = 0 := by split_ifs at hm0_ne with h; exact h; exact absurd rfl hm0_ne
        have hB_ge : 30 ≤ B := by
          have h1 : 8000 ≤ corC1MultiTimeConst cfg vCfg d := by unfold corC1MultiTimeConst; omega
          have h2 : 1 ≤ m * (Nat.log 2 Δ + 1) + 1 := by omega
          exact le_trans (by omega) (Nat.mul_le_mul h1 h2)
        have hsz : (Expr.bin .eq (.reg 2) (.const 0)).size = 3 := rfl
        refine ((otriP_ret_const_zero (O := O) (w := w) (p := p) (ρ₀ := ρ_rd) (ds₀ := ds₀)
          (c := (B : ℤ) - 1 - 20 - ((Expr.bin .eq (.reg 2) (.const 0)).size + 1)) (H := H_ws)
          (by omega)).mono_bound bot_le).conseq
          (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
        obtain ⟨⟨rfl, -, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
        dsimp only [entryOSpecFor, Outcome.value]
        refine Assn.mul_le_mul_of_le (Assn.le_iSup_of [] le_rfl) le_rfl _ _ ?_
        rw [mul_assoc]
        refine Assn.pure_mul_apply.mpr ⟨⟨rfl, appCMulti_isValidColoring_nil hm0⟩, ?_⟩
        refine ⟨Heap.empty, h', 0, c', Heap.disjoint_empty_left h', (Heap.empty_union h').symm,
          by ring, by simp [Assn.list, Assn.one_apply], ?_⟩
        rw [Assn.gc_apply]
        have hzc : Assn.ZeroCredit H_ws := by
          dsimp only [H_ws]
          repeat' apply Assn.zeroCredit_mul
          all_goals first | exact Assn.zeroCredit_pointsTo _ _ | exact Assn.zeroCredit_list _ _
        have h0 := hzc h' _ hH
        omega
      · -- Case `1 ≤ m`: setup ;; Stage 1 (`multiEulerP`) ;; `multiPostEulerStmt`
        have hm_pos : 1 ≤ m := by
          have : m ≠ 0 := by intro h; simp [h] at hm0_eq
          omega
        have hn2 : 2 ≤ x.n := appCMulti_two_le_n_of_edges_pos x hm_pos
        have hΔm : Δ ≤ m := by
          have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
          simpa [hcard] using G.maxDeg_le_card_edges
        have hw_eq : w = Nat.log 2 (2 * m + max x.n m + 4) + 1 + cProg := by
          rw [hw_lin]; exact linearWordSize_encodeGraph_eq cProg x.n x.es
        let K := appCDictCap cfg.toExtendToCfg vCfg dp.kMin m
        let dictH := appCAlgSpace cfg.toExtendToCfg vCfg x.n m
        have hKcapE : 16 * m + cfg.dictCapConst ≤ K := by
          dsimp only [K, appCDictCap, appCDictCapConst, MultiExtendToGenCfg.toExtendToCfg]; omega
        have hKcapE0 : 16 * m + cfg.toExtendToCfg.dictCapConst ≤ K := hKcapE
        have hKcapV : 16 * m + vCfg.dictCapConst ≤ K := by
          dsimp only [K]; unfold appCDictCap appCDictCapConst; omega
        let sP := 2 + 2 * m
        let cP := 3 * m + 2
        let arenaP := 4 * m + 2
        let headP := arenaP
        let degP := headP + x.n + 1
        let vScrP := degP + x.n
        let poolP := vScrP + cfg.toExtendToCfg.vertArrays * x.n
        let ctr := 2 * m + 1
        let C_setup := appCInitRangeCost m + appCOpenDictCost m + 160
        let C1 := eulerAppCWhpConst cfg.toExtendToCfg d * (m * (Nat.log 2 Δ + 1) + 1)
        let C_deg := subMaxDegCost m
        let C2 := multiLemmaC2ProgBudget cfg d m Δ
        let C3 := lemmaC4ProgBudget vCfg d m Δ
        let Cw := 17 * m + 40
        have hB_total : C_setup + C1 + C_deg + C2 + C3 + Cw + 220 ≤ B := by
          dsimp only [C_setup, C1, C_deg, C2, C3, Cw, B, corC1MultiTimeConst,
            appCInitRangeCost, appCOpenDictCost, subMaxDegCost, multiLemmaC2ProgBudget, lemmaC4ProgBudget]
          have hm_le : m ≤ m * (Nat.log 2 Δ + 1) := Nat.le_mul_of_pos_right m (Nat.succ_pos _)
          set L := m * (Nat.log 2 Δ + 1) + 1
          have hL2 : 2 ≤ L := by omega
          have hmL : m + 1 ≤ L := by omega
          have hdist :
              (eulerAppCWhpConst cfg.toExtendToCfg d +
                lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) +
                vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 8000) * L =
              eulerAppCWhpConst cfg.toExtendToCfg d * L +
              (lemmaC2ConstGen MSVAProg.lemmaC4Exp cfg.cufDenom cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) + 100) * L +
              (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L + 6900 * L := by
            ring
          rw [hdist]
          omega
        let c_br : ℤ := (B : ℤ) - 1 - 20 - (3 + 1)
        have hsz_m : (Expr.bin .eq (.reg 2) (.const 0)).size = 3 := rfl
        rw [hsz_m]
        -- Sub-step A: `simpleSetupOpenStmt` (setup workspace + open shared dictionary into reg 18)
        let F_setup : Assn :=
          (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
          Assn.list cP (List.replicate m 0) *
          Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)
        set ρ_s0 := argRegs [2 + 2 * m, x.n, m, 2, sP, cP, arenaP, 0, headP, degP, vScrP, poolP, ctr]
        set ρ_s := Function.update ρ_s0 18 dictH
        have hsetup : OTriP O w p
            (fun ρ' ds' => ⌜ρ' = ρ_rd ∧ ds' = ds₀⌝ * $ (c_br - 1) * H_ws)
            (simpleSetupOpenStmt cfg.toExtendToCfg.vertArrays initRangeP openDictP)
            (fun o ρ' ds' => ⌜o = .normal⌝ *
              (⌜ρ' = ρ_s ∧ dictCleanInv dictH K ds'⌝ * $ (c_br - 1 - C_setup) *
                ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                 Assn.list sP (List.range m) * Assn.list cP (List.replicate m 0) *
                 Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) 0 := by
          refine (OTriP.of_otri (OTri.frame (R := $ (c_br - 1 - C_setup) * F_setup)
            (simpleSetupOpenStmt_otri (extCfg := cfg.toExtendToCfg) (vCfg := vCfg)
              (cProg := cProg) (dp := dp) (isPriv := isPriv) (ds₀ := ds₀)
              hinit hno_init hopen hclosed hm_pos hn2 hnm hKmin2 hmem hcb hkb hw_eq htot h4096
              (hpriv_dict hm_pos)))).conseq
            (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_) le_rfl
          · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
            refine Assn.le_mul_gc _ h' c' ?_
            have hrearr : H_ws = Assn.list sP (List.replicate m 0) * F_setup := by
              dsimp only [H_ws, F_setup, sP, cP, arenaP]; ac_rfl
            rw [hrearr] at hH
            obtain ⟨h1, h2, c1, c2, hd, rfl, hc_eq, hS, hF⟩ := hH
            refine ⟨h1, h2, c1 + (C_setup : ℤ), c2 + (c_br - 1 - C_setup), hd, rfl, by omega, ?_, ?_⟩
            · refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
              have hc_id : c1 + (C_setup : ℤ) -
                  (appCInitRangeCost x.es.length + appCOpenDictCost x.es.length + 160 : ℕ) = c1 := by
                dsimp only [C_setup, m]; ring
              rw [hc_id]; exact hS
            · exact Assn.credits_mul_apply.mpr (by simpa using hF)
          · obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
            obtain ⟨ho, hp1'⟩ := Assn.pure_mul_apply.mp hp1
            obtain ⟨⟨rfl, hclean⟩, hS⟩ := Assn.pure_credits_apply.mp hp1'
            have hF := Assn.credits_mul_apply.mp hp2
            refine Assn.le_mul_gc _ (h1.union h2) (c1 + c2) ?_
            have hρ_eq : Function.update
                (argRegs [2 + 2 * m, x.n, m, 2, sP, sP + m, sP + m + m, 0,
                  sP + m + m, sP + m + m + x.n + 1, sP + m + m + x.n + 1 + x.n,
                  sP + m + m + x.n + 1 + x.n + cfg.toExtendToCfg.vertArrays * x.n, ctr]) 18 dictH = ρ_s := by
              have h1' : sP + m = cP := by dsimp only [sP, cP]; omega
              have h2' : cP + m = arenaP := by dsimp only [cP, arenaP]; omega
              simp only [h1', h2', ρ_s, ρ_s0, headP, degP, vScrP, poolP]
            refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨hρ_eq, hclean⟩, ?_⟩⟩
            have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                Assn.list sP (List.range m) * Assn.list cP (List.replicate m 0) *
                Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
                Assn.list sP (List.range m) * F_setup := by
              dsimp only [F_setup]; ac_rfl
            rw [hrearr]
            exact ⟨h1, h2, c1 - 0, c2 - (c_br - 1 - C_setup), hd, rfl, by ring, hS, hF⟩
        refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε + (ε + ε)) hsetup ?_).conseq
          (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add]; exact h3ε)
        · -- Sub-step B: bind open state `ds_open`, run Stage 1 (`multiEulerP`) ;; `multiPostEulerStmt`
          refine OTriP.of_oracle fun ds_open => OTriP.mono_pre (P := fun ρ' ds' =>
            ⌜dictCleanInv dictH K ds_open⌝ *
            (⌜ρ' = ρ_s ∧ ds' = ds_open⌝ * $ (c_br - 1 - C_setup) *
              ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
               Assn.list sP (List.range m) * Assn.list cP (List.replicate m 0) *
               Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
          · refine OTriP.pure_pre fun hDs_open => ?_
            let x_eul : EulerAppCInput := ⟨x.n, x.es, x.hloop⟩
            have hsp1 := appC_arena_split_stage1 cfg.toExtendToCfg vCfg arenaP x.n m Δ hΔm
            let L1 := eulerPoolSize (eulerPoolB cfg.toExtendToCfg) (eulerPoolC0 cfg.toExtendToCfg) m
              (eulerExactDepth Δ)
            let used1 := (x.n + 1) + x.n + cfg.toExtendToCfg.vertScratchSize x.n + L1
            let F1 : Assn := (0 ↦ x.n) * (1 ↦ m) *
              Assn.free (arenaP + used1) (appCArenaSize cfg.toExtendToCfg vCfg x.n m - used1)
            let es_e : List Expr :=
              [.reg 12, .reg 3, .reg 1, .reg 2, .reg 4, .reg 2, .reg 5, .reg 8, .reg 9, .reg 10, .reg 11, .reg 18]
            let vs_e : List ℕ := [ctr, 2, x.n, m, sP, m, cP, headP, degP, vScrP, poolP, dictH]
            have hev_e : EvalsArgsO O.isPriv w ρ_s
                (((multiEulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                  eulerAppCWhpConst cfg.toExtendToCfg d *
                    (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).pre
                  x_eul vs_e ds_open * F1) es_e vs_e :=
              evalsArgsO_regs [12, 3, 1, 2, 4, 2, 5, 8, 9, 10, 11, 18] vs_e
                (by simp [ρ_s, ρ_s0, argRegs, vs_e])
            have hargSz1 : argsSize es_e = 12 := by simp [es_e, argsSize, Expr.size]
            have hcall1 : OTriP O w p
                (fun ρ' ds' => ⌜ρ' = ρ_s ∧ ds' = ds_open⌝ * $ (c_br - 1 - C_setup - 1 - (C1 : ℤ)) *
                  (((multiEulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                    eulerAppCWhpConst cfg.toExtendToCfg d *
                      (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).pre
                    x_eul vs_e ds_open * F1))
                (.call 13 multiEulerP es_e)
                (fun o ρ' ds' => ⌜o = .normal⌝ *
                  (⨆ v, ⌜ρ' = Function.update ρ_s 13 v⌝ *
                    $ (c_br - 1 - C_setup - 1 - (C1 : ℤ) - (argsSize es_e + 1)) *
                    (((multiEulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                      eulerAppCWhpConst cfg.toExtendToCfg d *
                        (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).post
                      x_eul vs_e ds_open v ds' * F1))) ε := by
              refine (OTriP.call (O := O) (w := w) (p := p) (r := 13) (f := multiEulerP)
                (args := es_e) (x := x_eul) (vs := vs_e) (ρ := ρ_s) (ds := ds_open)
                (c := c_br - 1 - C_setup - 1 - (C1 : ℤ)) (F := F1) (heuler K) hev_e).conseq
                (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
              obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
              obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
              refine Assn.le_mul_gc _ h' c' ?_
              refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
              exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
            refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := ε + ε) hcall1 ?_).conseq
              (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) le_rfl
            · -- After Stage 1: invoke `multiPostEuler_otriP`
              refine OTriP.exists_pre fun rv1 => OTriP.of_regs fun ρ_1 _ => OTriP.of_oracle fun ds₁ => ?_
              refine OTriP.mono_pre (P := fun ρ' ds' =>
                ⨆ (col1 : List ℕ),
                  ⌜ρ_1 = Function.update ρ_s 13 (Δ + μ) ∧ dictCleanInv dictH K ds₁ ∧ col1.length = m ∧
                    G.IsPartialColoring (Δ + μ) (colOfList m col1) ∧
                    (G.uncolored (colOfList m col1)).card ≤ ceilDiv m Δ ∧
                    (Δ ≤ 2 → (G.uncolored (colOfList m col1)).card = 0)⌝ *
                  (⌜ρ' = ρ_1 ∧ ds' = ds₁⌝ * $ (c_br - 1 - C_setup - 1 - (C1 : ℤ) - 13) *
                    ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                     Assn.list sP (List.range m) * Assn.list cP col1 *
                     Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
              · refine OTriP.exists_pre fun col1 => OTriP.pure_pre ?_
                rintro ⟨hρ1_eq, hDs1, hcol1_len, hpart1, hunc1, hle2⟩
                exact multiPostEuler_otriP hdeg hno_deg (hc2 K) (hc4 K) (hvbatch K) hwrite hno_write
                  x col1 ρ_1 ds₁ dictH (c_br - 1 - C_setup - 1 - (C1 : ℤ) - 13)
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs])
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs, m])
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs])
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs, sP, m])
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs, cP, m])
                  (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs, arenaP, m])
                  (by rw [hρ1_eq]; simp [Δ, μ, G])
                  (by rw [hρ1_eq]; simp [ρ_s])
                  hDs1 hKcapE hKcapV hn2 hnm hcol1_len hpart1 hunc1 hle2 halg hext_wb hv_wb h100
                  (by dsimp only [c_br, C_setup, C1, C_deg, C2, C3, Cw, Δ, G, m] at hB_total ⊢; omega)
              · intro ρ' ds' h' c' hx
                obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
                obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
                obtain ⟨hρ1_eq, h3⟩ := Assn.pure_credits_apply.mp h2
                rw [hargSz1] at h3
                obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
                dsimp only [OSpec.withCost, multiEulerAppCTopOSpec] at hP
                obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
                obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
                obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
                obtain ⟨headP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
                obtain ⟨degP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
                obtain ⟨vScrP', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
                obtain ⟨poolP', p7⟩ := (Assn.iSup_apply _ _ _).mp p6
                obtain ⟨dictH', p8⟩ := (Assn.iSup_apply _ _ _).mp p7
                obtain ⟨col1, p9⟩ := (Assn.iSup_apply _ _ _).mp p8
                simp only [mul_assoc] at p9
                obtain ⟨⟨ha', hrv1, hDs1, hcol1_len, hpart1, hunc1, hle2⟩, hPE⟩ :=
                  Assn.pure_mul_apply.mp p9
                dsimp only [vs_e] at ha'
                simp only [List.cons.injEq, and_true] at ha'
                rcases ha' with ⟨-, rfl, -, -, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine (Assn.iSup_apply _ _ _).mpr ⟨col1, ?_⟩
                refine Assn.pure_mul_apply.mpr ⟨⟨by rw [hρ1_eq, hrv1], hDs1, hcol1_len,
                  hpart1, hunc1, hle2⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
                have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                    Assn.list sP (List.range m) * Assn.list cP col1 *
                    Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
                    (Assn.list 2 (edgeCells (toNatEdges x.es)) *
                     (Assn.list sP (List.range m) *
                      (Assn.list cP col1 *
                       (Assn.list headP (List.replicate (x.n + 1) 0) *
                        (Assn.list degP (List.replicate x.n 0) *
                         (Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                          Assn.list poolP (List.replicate L1 0))))))) * F1 := by
                  dsimp only [F1, used1, headP, degP, vScrP, poolP, L1]
                  rw [hsp1.2]
                  have h1' : arenaP + x.n + 1 + x.n = arenaP + 2 * x.n + 1 := by omega
                  have h2' : arenaP + 2 * x.n + 1 + cfg.toExtendToCfg.vertArrays * x.n =
                      arenaP + 2 * x.n + 1 + cfg.toExtendToCfg.vertScratchSize x.n := by
                    unfold ExtendToCfg.vertScratchSize; omega
                  rw [h1', h2']; ac_rfl
                rw [hrearr]
                exact ⟨h_p, h_f, c_p, c_f, hd, rfl, by omega, hPE, hF⟩
            · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
              refine Assn.le_mul_gc _ h' c' ?_
              refine Assn.credits_mul_apply.mpr ?_
              refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
              have hrearr : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                  Assn.list sP (List.range m) * Assn.list cP (List.replicate m 0) *
                  Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m) =
                  (Assn.list 2 (edgeCells (toNatEdges x.es)) *
                   Assn.list sP (List.range m) *
                   Assn.list cP (List.replicate m 0) *
                   Assn.list headP (List.replicate (x.n + 1) 0) *
                   Assn.list degP (List.replicate x.n 0) *
                   Assn.list vScrP (List.replicate (cfg.toExtendToCfg.vertScratchSize x.n) 0) *
                   Assn.list poolP (List.replicate L1 0)) * F1 := by
                dsimp only [F1, used1, headP, degP, vScrP, poolP, L1]
                rw [hsp1.2]
                have h1' : arenaP + x.n + 1 + x.n = arenaP + 2 * x.n + 1 := by omega
                have h2' : arenaP + 2 * x.n + 1 + cfg.toExtendToCfg.vertArrays * x.n =
                    arenaP + 2 * x.n + 1 + cfg.toExtendToCfg.vertScratchSize x.n := by
                  unfold ExtendToCfg.vertScratchSize; omega
                rw [h1', h2']; ac_rfl
              rw [hrearr] at hH
              obtain ⟨h_e, h_f, c_e, c_f, hd, rfl, hc_eq, hE, hF⟩ := hH
              refine ⟨h_e, h_f, c_e + (C1 : ℤ), c_f, hd, rfl, by omega, ?_, hF⟩
              dsimp only [OSpec.withCost, multiEulerAppCTopOSpec]
              refine Assn.mul_credits_apply.mpr ?_
              refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
                (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨headP,
                (Assn.iSup_apply _ _ _).mpr ⟨degP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
                (Assn.iSup_apply _ _ _).mpr ⟨poolP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩⟩⟩
              simp only [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs_open, hKcapE0, hnm, heul_wb⟩, ?_⟩
              have hc_id : c_e + (C1 : ℤ) - (eulerAppCWhpConst cfg.toExtendToCfg d *
                  (x_eul.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x_eul.es x_eul.hloop).maxDeg + 1) + 1) : ℕ) = c_e := by
                change c_e + (C1 : ℤ) - (C1 : ℤ) = c_e; ring
              rw [hc_id]
              simpa only [mul_assoc] using hE
          · intro ρ' ds' h' c' hx
            obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
            obtain ⟨⟨rfl, hclean⟩, hH⟩ := Assn.pure_credits_apply.mp h1
            exact Assn.pure_mul_apply.mpr ⟨hclean,
              Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩⟩
        · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          refine Assn.le_mul_gc _ h' c' ?_
          refine Assn.credits_mul_apply.mpr ?_
          refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          have hc_eq : c' - 1 - (c_br - 1) = c' - c_br := by ring
          exact (congrArg _ hc_eq).mpr hH
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.credits_mul_apply.mpr ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hc_eq : c' - 1 - ((B : ℤ) - 1) = c' - (B : ℤ) := by ring
      exact (congrArg _ hc_eq).mpr hH
  · intro ρ' ds' h' c' hx
    obtain ⟨⟨rfl, rfl⟩, hpre⟩ := Assn.pure_mul_apply.mp hx
    dsimp only [entryOSpecFor] at hpre
    rw [mul_assoc] at hpre
    obtain ⟨⟨hargs', hval⟩, hrest⟩ := Assn.pure_mul_apply.mp hpre
    have hlen_g : (AppCMultiInput.enc x).length = 2 + 2 * m := encodeGraph_length_eq' x.es
    rw [hlen_g] at hargs'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs', hval⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
    have hT_eq : corC1MultiTimeConst cfg vCfg d * (x.es.length * (Nat.log 2 (multiMaxDegree x.es) + 1) + 1) = B := by
      dsimp only [B, m]; rw [hΔ_eq]
    rw [hT_eq] at hrest
    have hcr := Assn.credits_mul_apply.mp hrest
    dsimp only [AppCMultiInput.enc] at hcr
    have hlen_g' : (encodeGraph x.n x.es).length = 2 + 2 * m := encodeGraph_length_eq' x.es
    rwa [hlen_g'] at hcr

end Vizing.AppCProg
