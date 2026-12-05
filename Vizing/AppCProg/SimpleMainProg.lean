module

public import Vizing.AppCProg.MainSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simple-graph Corollary C.1 main entry procedure (`corC1SimpleMainProg`)

Implements and verifies procedure `0` for Corollary C.1, part 1 (`small-delta.tex:12-27`):

* Reads `(n, m)` from `encodeGraph n es` at address `0`; returns `0` immediately when `m = 0`.
* Initializes `sub = [0 .. m - 1]` at `sP = 2 + 2 * m` (`appCInitRangeProg`).
* Runs **Stage 1** (`eulerColorMod`), **Stage 2** (`lemmaC2Prog`), and **Stage 3** (`lemmaC4Prog`)
  reusing the single contiguous zeroed arena at `arenaP = 4 * m + 2`.
* Copies the final `(Δ + 1)`-edge coloring into `[0 .. m)` (`writeOutput`) and returns `m`.
* Proves `corC1SimpleMainProg_omeetsP` on `entryOSpecFor` with step budget
  `corC1SimpleTimeConst cfg vCfg d * (m * (Nat.log 2 Δ + 1) + 1)` and failure bound
  `≤ (((max n 2 : ℝ≥0∞) ^ d)⁻¹) / 2` (via union bound over the 3 stages at exponent `d + 3`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. Simple-graph Corollary C.1 main entry procedure -/

/-- Straight-line setup statement inside the `m ≠ 0` branch before Stage 1 (`eulerP`). -/
def simpleSetupStmt (eVertArrays initRangeP : ℕ) : Stmt :=
  .seq (.assign 3 (.const 2))
    (.seq (.assign 4 (.bin .add (.const 2) (.bin .mul (.const 2) (.reg 2))))
      (.seq (.assign 5 (.bin .add (.reg 4) (.reg 2)))
        (.seq (.assign 6 (.bin .add (.reg 5) (.reg 2)))
          (.seq (.call 7 initRangeP [.reg 4, .reg 2])
            (.seq (.assign 8 (.reg 6))
              (.seq (.assign 9 (.bin .add (.bin .add (.reg 8) (.reg 1)) (.const 1)))
                (.seq (.assign 10 (.bin .add (.reg 9) (.reg 1)))
                  (.seq (.assign 11 (.bin .add (.reg 10) (.bin .mul (.const eVertArrays) (.reg 1))))
                    (.assign 12 (.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 1)))))))))))

/-- Setup + single-session dictionary opening statement inside the `m ≠ 0` branch before Stage 1
(`eulerP`): initializes `sub` and workspace pointers, then opens the shared dictionary once via
`openDictP(n, m)` into register `18` (`dictH`). -/
def simpleSetupOpenStmt (eVertArrays initRangeP openDictP : ℕ) : Stmt :=
  .seq (simpleSetupStmt eVertArrays initRangeP)
    (.call 18 openDictP [.reg 1, .reg 2])

/-- Stage 2, Stage 3, and output suffix of `corC1SimpleMainProg` (threading `dictH` in reg `18`). -/
def simpleStage23OutStmt (c2P c4P writeOutP : ℕ) : Stmt :=
  .seq (.call 7 c2P [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 5, .reg 6, .reg 15, .reg 18])
    (.seq (.call 7 c4P [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 5, .reg 6, .reg 18])
      (.seq (.call 16 writeOutP [.reg 5, .reg 2])
        (.ret (.reg 16))))

/-- **Simple-graph Corollary C.1 main entry procedure (procedure 0)** (`small-delta.tex:12-27`):
takes `len = (encodeGraph n es).length`, reads `(n, m)`, handles `m = 0`
without opening the dictionary, otherwise initializes `sub`, opens the single shared dictionary
once via `openDictP` (never calling `rdictClear`), runs Stage 1 (`eulerP`), Stage 2 (`c2P`),
Stage 3 (`c4P`), writes output to `[0 .. m)`, and returns `m`. -/
def corC1SimpleMainProg (eVertArrays initRangeP openDictP eulerP c2P c4P writeOutP : ℕ) : Stmt :=
  .seq (.seq (.assign 1 (.load (.const 0))) (.assign 2 (.load (.const 1))))
    (.cond (.bin .eq (.reg 2) (.const 0))
      (.ret (.const 0))
      (.seq (simpleSetupOpenStmt eVertArrays initRangeP openDictP)
        (.seq (.call 13 eulerP
            [.reg 12, .reg 3, .reg 1, .reg 2, .reg 4, .reg 2, .reg 5, .reg 8, .reg 9, .reg 10, .reg 11, .reg 18])
          (.seq (.seq (.assign 14 (.bin .sub (.reg 13) (.const 1)))
                      (.assign 15 (.bin .add (.reg 6) (.bin .mul (.const eVertArrays) (.reg 1)))))
            (simpleStage23OutStmt c2P c4P writeOutP)))))

/-- Oracle step constant of `corC1SimpleMainProg` at failure exponent `d : ℕ`:
`O_d(m (log₂ Δ + 1) + 1)`. -/
noncomputable def corC1SimpleTimeConst (cfg : ExtendToGenCfg) (vCfg : VizingBatchExtendCfg)
    (d : ℕ) : ℕ :=
  eulerAppCWhpConst cfg.toExtendToCfg d +
  (lemmaC2Const MSVAProg.lemmaC4Exp cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) + 100) +
  (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) +
  8000

/-- Valid input precondition for `corC1SimpleMainProg` under `rdictOracle w dp isPriv`. -/
def CorC1SimpleValid (cfg : ExtendToGenCfg) (vCfg : VizingBatchExtendCfg)
    (cProg : ℕ) (dp : DS9.RDictProcs) (isPriv : ℕ → Bool) (w : ℕ)
    (x : AppCSimpleInput) (ds : DS9.DictState) : Prop :=
  ds (3, 0) = none ∧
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
  (1 ≤ x.es.length → ∀ a, appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length ≤ a →
    a < appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length +
      appCDictMemSize cfg.toExtendToCfg vCfg dp.kMin x.es.length →
    isPriv a = true)

/-! ### 2. Factored deterministic and stage helpers -/

/-- Deterministic setup verification before Stage 1 (shared by simple and multigraph main). -/
theorem simpleSetupStmt_otri {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {extCfg : ExtendToCfg} {vCfg : VizingBatchExtendCfg} {initRangeP : ℕ}
    (hinit : MeetsPriv w p initRangeP ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length))
    (hno_init : p.NoOracle O initRangeP)
    {n m : ℕ} {ds₀ : σ} (hn2 : 2 ≤ n)
    (halg : appCAlgSpace extCfg vCfg n m + 2 < 2 ^ w) (h100 : 100 < 2 ^ w) :
    let sP := 2 + 2 * m
    let cP := sP + m
    let arenaP := cP + m
    let headP := arenaP
    let degP := headP + n + 1
    let vScrP := degP + n
    let poolP := vScrP + extCfg.vertArrays * n
    let ctr := 2 * m + 1
    let C_s := appCInitRangeCost m + 120
    OTri O w p
      (fun ρ' ds' => ⌜ρ' = argRegs [2 + 2 * m, n, m] ∧ ds' = ds₀⌝ * $ (C_s : ℤ) *
        Assn.list sP (List.replicate m 0))
      (simpleSetupStmt extCfg.vertArrays initRangeP)
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = argRegs [2 + 2 * m, n, m, 2, sP, cP, arenaP, 0, headP, degP, vScrP, poolP, ctr] ∧
          ds' = ds₀⌝ * $ 0 * Assn.list sP (List.range m))) := by
  intro sP cP arenaP headP degP vScrP poolP ctr C_s
  have hinitO := hinit.toOracle (O := O) hno_init
  have hpool_le : poolP < 2 ^ w := by
    dsimp only [poolP, vScrP, degP, headP, arenaP, cP, sP]
    unfold appCAlgSpace appCArenaSize appCArenaSlopeN appCArenaConst at halg
    have h1 : (2 + extCfg.vertArrays) * n ≤
        max (2 + extCfg.vertArrays) (max vCfg.vertArrays 4200002) * n :=
      Nat.mul_le_mul_right n (le_max_left _ _)
    have hdist : (2 + extCfg.vertArrays) * n = 2 * n + extCfg.vertArrays * n := by ring
    omega
  have hev_lt : extCfg.vertArrays < 2 ^ w := by
    have h1 : extCfg.vertArrays ≤ extCfg.vertArrays * n := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only [poolP, vScrP, degP, headP, arenaP, cP, sP] at hpool_le
    omega
  have hse : OSE O w p [] [2 + 2 * m, n, m] ds₀ C_s [Assn.list sP (List.replicate m 0)]
      (simpleSetupStmt extCfg.vertArrays initRangeP)
      (fun o ρ' ds' => ⌜o = .normal ∧
        ρ' = argRegs [2 + 2 * m, n, m, 2, sP, cP, arenaP, 0, headP, degP, vScrP, poolP, ctr] ∧
        ds' = ds₀⌝ * $ 0 * Assn.list sP (List.range m)) := by
    unfold simpleSetupStmt
    sep_step; sep_step; sep_step; sep_step
    sep_step from (List.replicate m 0)
    sep_run
  refine hse.conseq (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_)
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simpa only [List.prod_cons, List.prod_nil, mul_one] using hH
  · obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    exact Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩⟩

/-- Combined deterministic setup + single-session dictionary opening before Stage 1 (shared by simple
and multigraph main): initializes `sub` and workspace pointers, then opens the single shared
dictionary once into register `18` (`dictH = appCAlgSpace extCfg vCfg n m`), transitioning `ds₀`
to a clean open state `dictCleanInv dictH (appCDictCap extCfg vCfg dp.kMin m) ds₁`. -/
theorem simpleSetupOpenStmt_otri {extCfg : ExtendToCfg} {vCfg : VizingBatchExtendCfg}
    {cProg : ℕ} {dp : DS9.RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {initRangeP openDictP : ℕ}
    (hinit : MeetsPriv w p initRangeP ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length))
    (hno_init : p.NoOracle (DS9.rdictOracle w dp isPriv) initRangeP)
    (hopen : OMeets (DS9.rdictOracle w dp isPriv) w p openDictP
      ((appCOpenDictOSpec extCfg vCfg cProg dp isPriv w).withCost fun x _ => appCOpenDictCost x.2))
    {n m : ℕ} {ds₀ : DS9.DictState}
    (hclosed : ds₀ (3, 0) = none) (hm1 : 1 ≤ m) (hn2 : 2 ≤ n) (hnm : n ≤ 2 * m)
    (hKmin2 : 2 ≤ dp.kMin) (hmem : dp.memSize = DictWrap.rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hw_eq : w = Nat.log 2 (2 * m + max n m + 4) + 1 + cProg)
    (htot : appCTotalSpace extCfg vCfg dp.kMin n m + 2 < 2 ^ w)
    (h4096 : 4096 < 2 ^ w)
    (hpriv_dict : ∀ a, appCAlgSpace extCfg vCfg n m ≤ a →
      a < appCAlgSpace extCfg vCfg n m + appCDictMemSize extCfg vCfg dp.kMin m →
      isPriv a = true) :
    let O := DS9.rdictOracle w dp isPriv
    let sP := 2 + 2 * m
    let cP := sP + m
    let arenaP := cP + m
    let headP := arenaP
    let degP := headP + n + 1
    let vScrP := degP + n
    let poolP := vScrP + extCfg.vertArrays * n
    let ctr := 2 * m + 1
    let dictH := appCAlgSpace extCfg vCfg n m
    let K := appCDictCap extCfg vCfg dp.kMin m
    let ρ_s := argRegs [2 + 2 * m, n, m, 2, sP, cP, arenaP, 0, headP, degP, vScrP, poolP, ctr]
    let C_so := appCInitRangeCost m + appCOpenDictCost m + 160
    OTri O w p
      (fun ρ' ds' => ⌜ρ' = argRegs [2 + 2 * m, n, m] ∧ ds' = ds₀⌝ * $ (C_so : ℤ) *
        Assn.list sP (List.replicate m 0))
      (simpleSetupOpenStmt extCfg.vertArrays initRangeP openDictP)
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = Function.update ρ_s 18 dictH ∧ dictCleanInv dictH K ds'⌝ * $ 0 *
          Assn.list sP (List.range m))) := by
  intro O sP cP arenaP headP degP vScrP poolP ctr dictH K ρ_s C_so
  have halg : appCAlgSpace extCfg vCfg n m + 2 < 2 ^ w := by
    unfold appCTotalSpace at htot; omega
  let C_s := appCInitRangeCost m + 120
  let C_o := appCOpenDictCost m
  have h1 := OTri.frame (R := $ ((C_o : ℤ) + 39))
    (simpleSetupStmt_otri (O := O) (extCfg := extCfg) (vCfg := vCfg) (ds₀ := ds₀)
      hinit hno_init hn2 halg (by omega))
  have hev_o : EvalsArgsO O.isPriv w ρ_s
      (((appCOpenDictOSpec extCfg vCfg cProg dp isPriv w).withCost fun x _ => appCOpenDictCost x.2).pre
        (n, m) [n, m] ds₀ * Assn.list sP (List.range m))
      [.reg 1, .reg 2] [n, m] :=
    evalsArgsO_regs [1, 2] [n, m] (by simp [ρ_s, argRegs])
  have hargSz : argsSize [.reg 1, .reg 2] = 2 := by simp [argsSize, Expr.size]
  have h2 := OTri.call (O := O) (w := w) (p := p) (r := 18) (f := openDictP)
    (args := [.reg 1, .reg 2]) (x := (n, m)) (vs := [n, m]) (ρ := ρ_s) (ds := ds₀)
    (c := 39) (F := Assn.list sP (List.range m)) hopen hev_o
  unfold simpleSetupOpenStmt
  have h1' : OTri O w p
      (fun ρ' ds' => ⌜ρ' = argRegs [2 + 2 * m, n, m] ∧ ds' = ds₀⌝ * $ ((C_so : ℤ) - 1) *
        Assn.list sP (List.replicate m 0))
      (simpleSetupStmt extCfg.vertArrays initRangeP)
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = ρ_s ∧ ds' = ds₀⌝ * $ ((C_o : ℤ) + 39) * Assn.list sP (List.range m))) := by
    refine h1.conseq (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_)
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine ⟨h', Heap.empty, c' - ((C_o : ℤ) + 39), (C_o : ℤ) + 39,
        Heap.disjoint_empty_right h', (Heap.union_empty h').symm, by ring, ?_,
        Assn.credits_apply.mpr ⟨rfl, by ring⟩⟩
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      have hc_eq : c' - ((C_o : ℤ) + 39) - (C_s : ℤ) = c' - ((C_so : ℤ) - 1) := by
        dsimp only [C_so, C_s, C_o]; omega
      exact (congrArg (Assn.list sP (List.replicate m 0) h') hc_eq).mpr hH
    · obtain ⟨h1', h2', c1, c2, hd, rfl, rfl, hp1, hp2⟩ := hx
      obtain ⟨ho, hp1'⟩ := Assn.pure_mul_apply.mp hp1
      obtain ⟨⟨rfl, rfl⟩, hS⟩ := Assn.pure_credits_apply.mp hp1'
      obtain ⟨rfl, hc2⟩ := Assn.credits_apply.mp hp2
      rw [Heap.union_empty]
      refine Assn.le_mul_gc _ h1' (c1 + c2) ?_
      refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
      have hc_eq : c1 + c2 - ((C_o : ℤ) + 39) = c1 - 0 := by omega
      exact (congrArg (Assn.list sP (List.range m) h1') hc_eq).mpr hS
  have h2' : OTri O w p
      (fun ρ' ds' => ⌜ρ' = ρ_s ∧ ds' = ds₀⌝ * $ ((C_o : ℤ) + 39) * Assn.list sP (List.range m))
      (.call 18 openDictP [.reg 1, .reg 2])
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⌜ρ' = Function.update ρ_s 18 dictH ∧ dictCleanInv dictH K ds'⌝ * $ 0 *
          Assn.list sP (List.range m))) := by
    refine h2.conseq (fun ρ' ds' h' c' hx => ?_) (fun o ρ' ds' h' c' hx => ?_)
    · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      refine Assn.le_mul_gc _ h' c' ?_
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
      refine ⟨Heap.empty, h', (C_o : ℤ), c' - 39 - (C_o : ℤ), Heap.disjoint_empty_left h',
        (Heap.empty_union h').symm, by ring, ?_, ?_⟩
      · dsimp only [OSpec.withCost, appCOpenDictOSpec]
        refine Assn.mul_credits_apply.mpr ?_
        refine Assn.pure_apply.mpr ⟨⟨rfl, hclosed, hm1, hn2, hnm, hKmin2, hmem, hcb, hkb, hw_eq, htot,
          h4096, hpriv_dict⟩, rfl, by dsimp only [C_o]; omega⟩
      · have hc_eq : c' - 39 - (C_o : ℤ) = c' - ((C_o : ℤ) + 39) := by ring
        rwa [hc_eq]
    · obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
      obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
      rw [hargSz] at hrest
      obtain ⟨h_p, h_s, c_p, c_s, hd, rfl, hc_eq, hP, hS⟩ := hrest
      dsimp only [OSpec.withCost, appCOpenDictOSpec] at hP
      obtain ⟨⟨-, hv_eq, hclean⟩, rfl, hcp0⟩ := Assn.pure_apply.mp hP
      rw [Heap.empty_union]
      refine ⟨h_s, Heap.empty, c_s, c' - c_s, Heap.disjoint_empty_right h_s,
        (Heap.union_empty h_s).symm, by ring, ?_, by rw [Assn.gc_apply]; omega⟩
      refine Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨?_, hclean⟩, ?_⟩⟩
      · rw [hρ', hv_eq]
      · simpa using hS
  refine (OTri.seq_normal h1' h2').conseq (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
  refine Assn.le_mul_gc _ h' c' ?_
  refine Assn.credits_mul_apply.mpr ?_
  refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
  have hc_eq : c' - 1 - ((C_so : ℤ) - 1) = c' - (C_so : ℤ) := by ring
  exact (congrArg (Assn.list sP (List.replicate m 0) h') hc_eq).mpr hH

/-- Deterministic suffix writing `col'` to `[0 .. m)` and returning `m` (shared by simple and
multigraph main). -/
theorem appCWriteOutSuffix_otri {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {writeOutP : ℕ}
    (hwrite : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle O writeOutP)
    {n : ℕ} (es : List (Fin n × Fin n)) (col' : List ℕ) (ρ₀ : Regs) (ds₀ : σ)
    (hlen : col'.length = es.length) (hw1 : 1 < 2 ^ w)
    (hρ2 : ρ₀ 2 = es.length) (hρ5 : ρ₀ 5 = 3 * es.length + 2) :
    let m := es.length
    let C_w := 17 * m + 40
    OTri O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₀⌝ * $ (C_w : ℤ) *
        ((0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) * Assn.list (3 * m + 2) col'))
      (.seq (.call 16 writeOutP [.reg 5, .reg 2]) (.ret (.reg 16)))
      (fun o _ ds' => ⌜o.value = m ∧ ds' = ds₀⌝ * Assn.list 0 col') := by
  intro m C_w
  have hwriteO := hwrite.toOracle (O := O) hno_write
  have hrecomb : (0 ↦ n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges es)) =
      Assn.list 0 ((encodeGraph n es).take m) * Assn.list m ((encodeGraph n es).drop m) := by
    rw [← encodeGraph_assn_split es]
    conv_lhs => rw [← List.take_append_drop m (encodeGraph n es)]
    rw [Assn.list_append, zero_add, List.length_take]
    have hlen_g : (encodeGraph n es).length = 2 + 2 * m := encodeGraph_length_eq' es
    have hmin : min m (encodeGraph n es).length = m := by omega
    rw [hmin]
  have htake_len : ((encodeGraph n es).take m).length = m := by
    rw [List.length_take, encodeGraph_length_eq' es]; omega
  let buf := (encodeGraph n es).take m
  have hev_w : EvalsArgsO O.isPriv w ρ₀
      ((((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12).toOSpec σ).pre
        (col', buf) [3 * m + 2, m] ds₀ * Assn.list m ((encodeGraph n es).drop m))
      [.reg 5, .reg 2] [3 * m + 2, m] :=
    evalsArgsO_regs [5, 2] [3 * m + 2, m] (by simp [hρ5, hρ2, m])
  have hcall_w := OTri.call (O := O) (w := w) (p := p) (r := 16) (f := writeOutP)
    (args := [.reg 5, .reg 2]) (x := (col', buf)) (vs := [3 * m + 2, m])
    (ρ := ρ₀) (ds := ds₀) (c := (C_w : ℤ) - 1 - (17 * m + 12))
    (F := Assn.list m ((encodeGraph n es).drop m))
    hwriteO hev_w
  have hargSz : argsSize [.reg 5, .reg 2] = 2 := by simp [argsSize, Expr.size]
  have hcall_w' : OTri O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₀⌝ * $ ((C_w : ℤ) - 1 - (17 * m + 12)) *
        ((((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12).toOSpec σ).pre
          (col', buf) [3 * m + 2, m] ds₀ * Assn.list m ((encodeGraph n es).drop m)))
      (.call 16 writeOutP [.reg 5, .reg 2])
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⨆ v, ⌜ρ' = Function.update ρ₀ 16 v⌝ *
          $ ((C_w : ℤ) - 1 - (17 * m + 12) - (argsSize [.reg 5, .reg 2] + 1)) *
          ((((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12).toOSpec σ).post
            (col', buf) [3 * m + 2, m] ds₀ v ds' * Assn.list m ((encodeGraph n es).drop m)))) := by
    refine hcall_w.conseq (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_)
    obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
    obtain ⟨⟨ho, hρ⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
    exact Assn.pure_credits_apply.mpr ⟨hρ, hrest⟩
  refine (OTri.seq_normal hcall_w' ?_).conseq
    (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _)
  · refine OTri.exists_pre fun v => OTri.of_regs fun ρf _ => OTri.of_oracle fun dsf => ?_
    refine OTri.mono_pre (P := fun ρ' ds' =>
      ⌜ρf 16 = m ∧ dsf = ds₀⌝ *
      (⌜ρ' = ρf ∧ ds' = dsf⌝ * $ ((C_w : ℤ) - 1 - (17 * m + 12) - 3) *
        (Assn.list (3 * m + 2) col' * Assn.list 0 col' * Assn.list m ((encodeGraph n es).drop m)))) ?_ ?_
    · refine OTri.pure_pre fun ⟨h16, rfl⟩ => ?_
      have hev_ret : EvalsToO O.isPriv w ρf
          (Assn.list (3 * m + 2) col' * Assn.list 0 col' * Assn.list m ((encodeGraph n es).drop m))
          (.reg 16) m := by
        intro st h c hρ _ _ _; simp [Expr.evalOut, hρ, h16]
      refine (OTri.ret (O := O) (w := w) (p := p) (c := (C_w : ℤ) - 1 - (17 * m + 12) - 3)
        hev_ret).conseq (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_)
      obtain ⟨⟨ho, -, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
      have hrearr : Assn.list (3 * m + 2) col' * Assn.list 0 col' *
          Assn.list m ((encodeGraph n es).drop m) =
          Assn.list 0 col' *
          (Assn.list (3 * m + 2) col' * Assn.list m ((encodeGraph n es).drop m)) := by ac_rfl
      rw [hrearr] at hH
      obtain ⟨h_o, h_d, c_o, c_d, hd, rfl, hc_eq, hO, hD⟩ := hH
      have hcd0 : c_d = 0 := (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _)
        (Assn.zeroCredit_list _ _)) h_d c_d hD
      have hsz : (Expr.reg 16).size = 1 := rfl
      rw [mul_assoc]
      refine Assn.pure_mul_apply.mpr ⟨⟨by simp [ho, Outcome.value], rfl⟩, ?_⟩
      refine ⟨h_o, h_d, c_o, c' - c_o, hd, rfl, by ring, hO, by rw [Assn.gc_apply]; dsimp only [C_w] at hc_eq; omega⟩
    · intro ρ' ds' h' c' hx
      obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
      obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
      obtain ⟨hρf, h3⟩ := Assn.pure_credits_apply.mp h2
      rw [hargSz] at h3
      obtain ⟨h_p, h_d, c_p, c_d, hd, rfl, hc_eq, hP, hD⟩ := h3
      obtain ⟨rfl, hP'⟩ := Assn.pure_mul_apply.mp hP
      dsimp only [writeOutputSpec] at hP'
      obtain ⟨colArr', p1⟩ := (Assn.iSup_apply _ _ _).mp hP'
      rw [mul_assoc] at p1
      obtain ⟨⟨heq_a, hv⟩, hlists⟩ := Assn.pure_mul_apply.mp p1
      simp only [List.cons.injEq, and_true] at heq_a
      rcases heq_a with ⟨rfl, -⟩
      have hv_eq : v = m := by rw [hv, hlen]
      have h16 : ρ' 16 = m := by rw [hρf]; simp [hv_eq]
      refine Assn.pure_mul_apply.mpr ⟨⟨h16, rfl⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
      exact ⟨h_p, h_d, c_p, c_d, hd, rfl, by omega, hlists, hD⟩
  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.credits_mul_apply.mpr ?_
    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    rw [hrecomb] at hH
    have hrearr : Assn.list 0 buf * Assn.list m ((encodeGraph n es).drop m) *
        Assn.list (3 * m + 2) col' =
        (Assn.list (3 * m + 2) col' * Assn.list 0 buf) *
        Assn.list m ((encodeGraph n es).drop m) := by ac_rfl
    rw [hrearr] at hH
    obtain ⟨h_w, h_d, c_w, c_d, hd, rfl, hc_eq, hW, hD⟩ := hH
    refine ⟨h_w, h_d, c_w + (17 * m + 12 : ℤ), c_d, hd, rfl, by omega, ?_, hD⟩
    dsimp only [Spec.toOSpec, Spec.withCost, writeOutputSpec]
    refine Assn.mul_credits_apply.mpr ?_
    refine (Assn.iSup_apply _ _ _).mpr ⟨3 * m + 2, ?_⟩
    rw [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨by simp [hlen, m], by dsimp only [buf]; rw [htake_len]; exact hlen.symm, hw1⟩, ?_⟩
    have hc_id : c_w + (17 * m + 12 : ℤ) - (17 * col'.length + 12 : ℕ) = c_w := by
      rw [hlen]; push_cast; ring
    rw [hc_id]
    exact hW

/-- Factored Stage 2 → Stage 3 → writeOutput tail of `corC1SimpleMainProg`. -/
private theorem simpleStage23Out_otriP {cfg : ExtendToGenCfg}
    {vCfg : VizingBatchExtendCfg} {cProg : ℕ} {dp : DS9.RDictProcs} {isPriv : ℕ → Bool}
    {K : ℕ} {w : ℕ} {p : Program} {c2P c4P writeOutP : ℕ}
    (hwrite : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle (DS9.rdictOracle w dp isPriv) writeOutP)
    (d : ℕ)
    (hc2 : OMeetsP (DS9.rdictOracle w dp isPriv) w p c2P
      ((lemmaC2OSpec cfg K w).withCost fun x _ =>
        lemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc4 : OMeetsP (DS9.rdictOracle w dp isPriv) w p c4P
      ((lemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (x : AppCSimpleInput) (col1 : List ℕ) (ρ₀ : Regs) (dictH : ℕ) (ds₁ : DS9.DictState)
    (c_avail : ℤ)
    (hn2 : 2 ≤ x.n) (hnm : x.n ≤ 2 * x.es.length)
    (hDs1 : dictCleanInv dictH K ds₁)
    (hKcapE : 16 * x.es.length + cfg.dictCapConst ≤ K)
    (hKcapV : 16 * x.es.length + vCfg.dictCapConst ≤ K)
    (hcol1_len : col1.length = x.es.length)
    (hpart1 : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).IsPartialColoring
      ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg + 1)
      (colOfList x.es.length col1))
    (hunc1 : ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).uncolored
      (colOfList x.es.length col1)).card ≤
      ceilDiv x.es.length (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg)
    (hle2 : (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg ≤ 2 →
      ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).uncolored
        (colOfList x.es.length col1)).card = 0)
    (halg : appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length + 2 < 2 ^ w)
    (hext_wb : cfg.toExtendToCfg.wordBound x.n x.es.length < 2 ^ w)
    (hv_wb : vCfg.wordBound x.n x.es.length < 2 ^ w)
    (h4096 : 4096 < 2 ^ w)
    (hρ : ρ₀ 1 = x.n ∧ ρ₀ 2 = x.es.length ∧ ρ₀ 3 = 2 ∧ ρ₀ 4 = 2 + 2 * x.es.length ∧
          ρ₀ 5 = 3 * x.es.length + 2 ∧ ρ₀ 6 = 4 * x.es.length + 2 ∧
          ρ₀ 14 = (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg ∧
          ρ₀ 15 = 4 * x.es.length + 2 + cfg.toExtendToCfg.vertArrays * x.n ∧
          ρ₀ 18 = dictH)
    (hc_ge : (lemmaC2ProgBudget cfg d x.es.length
        (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg : ℤ) +
      (lemmaC4ProgBudget vCfg d x.es.length
        (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg : ℤ) +
      (17 * x.es.length + 40 : ℤ) + 40 ≤ c_avail) :
    let O := DS9.rdictOracle w dp isPriv
    let m := x.es.length
    let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
    OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ c_avail *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
         Assn.list (2 + 2 * m) (List.range m) *
         Assn.list (3 * m + 2) col1 *
         Assn.free (4 * m + 2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))
      (simpleStage23OutStmt c2P c4P writeOutP)
      (fun o _ ds' => (entryOSpecFor O w AppCSimpleInput.enc
        (CorC1SimpleValid cfg vCfg cProg dp isPriv w)
        (fun x => corC1SimpleTimeConst cfg vCfg d *
          (x.es.length * (Nat.log 2 x.G.maxDegree + 1) + 1))
        (fun x _ out _ => x.IsValidColoring out)).post
        x [2 + 2 * m] ds₁ o.value ds') (ε + ε) := by
  intro O m ε
  let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
  let G := EdgeGraph.ofEdgeList x.es hloop
  let Δ := G.maxDeg
  have hsimp : G.IsSimple := EdgeGraph.isSimple_ofSimpleGraph x.hes
  let sP := 2 + 2 * m
  let cP := 3 * m + 2
  let arenaP := 4 * m + 2
  let eScr2P := arenaP + cfg.toExtendToCfg.vertArrays * x.n
  let C2 := lemmaC2ProgBudget cfg d m Δ
  let C3 := lemmaC4ProgBudget vCfg d m Δ
  let Cw := 17 * m + 40
  let x_c2 : LemmaC2Input := ⟨x.n, x.es, hloop, col1⟩
  have hsp2 := appC_arena_split_stage2 cfg.toExtendToCfg vCfg arenaP x.n m
  let used2 := cfg.toExtendToCfg.vertScratchSize x.n + cfg.toExtendToCfg.edgeScratchSize m
  let F2 : Assn := (0 ↦ x.n) * (1 ↦ m) *
    Assn.free (arenaP + used2) (appCArenaSize cfg.toExtendToCfg vCfg x.n m - used2)
  let es_c2 : List Expr := [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 5, .reg 6, .reg 15, .reg 18]
  let vs_c2 : List ℕ := [2, x.n, m, sP, Δ, cP, arenaP, eScr2P, dictH]
  have hev_c2 : EvalsArgsO O.isPriv w ρ₀
      (((lemmaC2OSpec cfg K w).withCost fun x _ =>
        lemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).pre
        x_c2 vs_c2 ds₁ * F2) es_c2 vs_c2 :=
    evalsArgsO_regs [3, 1, 2, 4, 14, 5, 6, 15, 18] vs_c2
      (by simp [hρ, vs_c2, sP, cP, arenaP, eScr2P, Δ, G, m])
  have hargSz2 : argsSize es_c2 = 9 := by simp [es_c2, argsSize, Expr.size]
  have hcall2 : OTriP O w p
      (fun ρ' ds' => ⌜ρ' = ρ₀ ∧ ds' = ds₁⌝ * $ (c_avail - 1 - (C2 : ℤ)) *
        (((lemmaC2OSpec cfg K w).withCost fun x _ =>
          lemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).pre
          x_c2 vs_c2 ds₁ * F2))
      (.call 7 c2P es_c2)
      (fun o ρ' ds' => ⌜o = .normal⌝ *
        (⨆ v, ⌜ρ' = Function.update ρ₀ 7 v⌝ * $ (c_avail - 1 - (C2 : ℤ) - (argsSize es_c2 + 1)) *
          (((lemmaC2OSpec cfg K w).withCost fun x _ =>
            lemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).post
            x_c2 vs_c2 ds₁ v ds' * F2))) ε := by
    refine (OTriP.call (O := O) (w := w) (p := p) (r := 7) (f := c2P)
      (args := es_c2) (x := x_c2) (vs := vs_c2) (ρ := ρ₀) (ds := ds₁)
      (c := c_avail - 1 - (C2 : ℤ)) (F := F2) hc2 hev_c2).conseq
      (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
    obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
    obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
    refine Assn.le_mul_gc _ h' c' ?_
    refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
    exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
  unfold simpleStage23OutStmt
  refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := ε) hcall2 ?_).conseq
    (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) le_rfl
  · -- Continuation after Stage 2: Stage 3 (`c4P`) ;; `writeOutP` ;; `return`
    refine OTriP.exists_pre fun _ => OTriP.of_regs fun ρ₁ _ => OTriP.of_oracle fun ds₂ => ?_
    refine OTriP.mono_pre (P := fun ρ' ds' =>
      ⨆ (col2 : List ℕ),
        ⌜(ρ₁ 1 = x.n ∧ ρ₁ 2 = m ∧ ρ₁ 3 = 2 ∧ ρ₁ 4 = sP ∧ ρ₁ 5 = cP ∧ ρ₁ 6 = arenaP ∧
            ρ₁ 14 = Δ ∧ ρ₁ 18 = dictH) ∧
          dictCleanInv dictH K ds₂ ∧ col2.length = m ∧
          G.IsPartialColoring (Δ + 1) (colOfList m col2) ∧
          (G.uncolored (colOfList m col2)).card ≤ smallDeltaProgLam0 x.n m Δ ∧
          (Δ ≤ 2 → (G.uncolored (colOfList m col2)).card = 0)⌝ *
        (⌜ρ' = ρ₁ ∧ ds' = ds₂⌝ * $ (c_avail - 1 - (C2 : ℤ) - 10) *
          ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
           Assn.list sP (List.range m) * Assn.list cP col2 *
           Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
    · refine OTriP.exists_pre fun col2 => OTriP.pure_pre ?_
      rintro ⟨hρ1, hDs2, hcol2_len, hpart2, hunc2, hle2'⟩
      let x_c4 : LemmaC2Input := ⟨x.n, x.es, hloop, col2⟩
      have hc4_le : lemmaC4ArenaSize vCfg x.n m ≤ appCArenaSize cfg.toExtendToCfg vCfg x.n m :=
        lemmaC4ArenaSize_le_appCArenaSize cfg.toExtendToCfg vCfg x.n m
      let F3 : Assn := (0 ↦ x.n) * (1 ↦ m) *
        Assn.free (arenaP + lemmaC4ArenaSize vCfg x.n m)
          (appCArenaSize cfg.toExtendToCfg vCfg x.n m - lemmaC4ArenaSize vCfg x.n m)
      let es_c4 : List Expr := [.reg 3, .reg 1, .reg 2, .reg 4, .reg 14, .reg 5, .reg 6, .reg 18]
      let vs_c4 : List ℕ := [2, x.n, m, sP, Δ, cP, arenaP, dictH]
      have hev_c4 : EvalsArgsO O.isPriv w ρ₁
          (((lemmaC4OSpec vCfg K w).withCost fun x _ =>
            lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).pre
            x_c4 vs_c4 ds₂ * F3) es_c4 vs_c4 :=
        evalsArgsO_regs [3, 1, 2, 4, 14, 5, 6, 18] vs_c4 (by simp [hρ1, vs_c4])
      have hargSz4 : argsSize es_c4 = 8 := by simp [es_c4, argsSize, Expr.size]
      have hcall3 : OTriP O w p
          (fun ρ' ds' => ⌜ρ' = ρ₁ ∧ ds' = ds₂⌝ * $ (c_avail - 1 - (C2 : ℤ) - 10 - 1 - (C3 : ℤ)) *
            (((lemmaC4OSpec vCfg K w).withCost fun x _ =>
              lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).pre
              x_c4 vs_c4 ds₂ * F3))
          (.call 7 c4P es_c4)
          (fun o ρ' ds' => ⌜o = .normal⌝ *
            (⨆ v, ⌜ρ' = Function.update ρ₁ 7 v⌝ *
              $ (c_avail - 1 - (C2 : ℤ) - 10 - 1 - (C3 : ℤ) - (argsSize es_c4 + 1)) *
              (((lemmaC4OSpec vCfg K w).withCost fun x _ =>
                lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg).post
                x_c4 vs_c4 ds₂ v ds' * F3))) ε := by
        refine (OTriP.call (O := O) (w := w) (p := p) (r := 7) (f := c4P)
          (args := es_c4) (x := x_c4) (vs := vs_c4) (ρ := ρ₁) (ds := ds₂)
          (c := c_avail - 1 - (C2 : ℤ) - 10 - 1 - (C3 : ℤ)) (F := F3) hc4 hev_c4).conseq
          (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => ?_) le_rfl
        obtain ⟨v, hv⟩ := (Assn.iSup_apply _ _ _).mp hx
        obtain ⟨⟨ho, hρ'⟩, hrest⟩ := Assn.pure_credits_apply.mp hv
        refine Assn.le_mul_gc _ h' c' ?_
        refine Assn.pure_mul_apply.mpr ⟨ho, (Assn.iSup_apply _ _ _).mpr ⟨v, ?_⟩⟩
        exact Assn.pure_credits_apply.mpr ⟨hρ', hrest⟩
      refine (OTriP.seq_normal (δ₁ := ε) (δ₂ := 0) hcall3 ?_).conseq
        (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by simp)
      · -- Continuation after Stage 3: `writeOutP ;; return`
        refine OTriP.exists_pre fun _ => OTriP.of_regs fun ρ₂ _ => OTriP.of_oracle fun ds₃ => ?_
        refine OTriP.mono_pre (P := fun ρ' ds' =>
          ⨆ (col3 : List ℕ),
            ⌜(ρ₂ 2 = m ∧ ρ₂ 5 = cP) ∧ dictCleanInv dictH K ds₃ ∧ col3.length = m ∧
              G.IsFullColoring (Δ + 1) (colOfList m col3)⌝ *
            ((⌜ρ' = ρ₂ ∧ ds' = ds₃⌝ * $ (Cw : ℤ) *
              ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
               Assn.list cP col3)) * Assn.gc)) ?_ ?_
        · refine OTriP.exists_pre fun col3 => OTriP.pure_pre ?_
          rintro ⟨⟨hρ2_2, hρ2_5⟩, hDs3, hcol3_len, hfull3⟩
          refine (OTriP.of_otri (OTri.frame (R := Assn.gc)
            (appCWriteOutSuffix_otri hwrite hno_write x.es col3 ρ₂ ds₃
              hcol3_len (by omega) hρ2_2 hρ2_5))).conseq
            (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' h' c' hx => ?_) le_rfl
          obtain ⟨h1, h2, c1, c2, hd, rfl, rfl, hp1, hgc⟩ := hx
          obtain ⟨⟨hval, rfl⟩, hlist⟩ := Assn.pure_mul_apply.mp hp1
          dsimp only [entryOSpecFor]
          refine Assn.mul_le_mul_of_le (Assn.le_iSup_of col3 le_rfl) le_rfl _ _ ?_
          rw [mul_assoc]
          refine Assn.pure_mul_apply.mpr ⟨⟨by rw [hval, hcol3_len],
            appCSimple_isValidColoring_of_fullColoring hcol3_len hfull3⟩, ?_⟩
          exact ⟨h1, h2, c1, c2, hd, rfl, rfl, hlist, hgc⟩
        · intro ρ' ds' h' c' hx
          obtain ⟨hρ_eq, h1⟩ := Assn.pure_mul_apply.mp hx
          subst hρ_eq
          obtain ⟨hds_eq, h2⟩ := Assn.pure_mul_apply.mp h1
          subst hds_eq
          obtain ⟨hρ2_upd, h3⟩ := Assn.pure_credits_apply.mp h2
          rw [hargSz4] at h3
          obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
          dsimp only [lemmaC4OSpec] at hP
          obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
          obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
          obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
          obtain ⟨dictH', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
          obtain ⟨col3, p5⟩ := (Assn.iSup_apply _ _ _).mp p4
          simp only [mul_assoc] at p5
          obtain ⟨⟨heq_a, -, hDs3, hcl3, hfull3⟩, hPC⟩ := Assn.pure_mul_apply.mp p5
          simp only [vs_c4, List.cons.injEq, and_true] at heq_a
          rcases heq_a with ⟨rfl, -, -, rfl, -, rfl, -, rfl⟩
          have hPC_rearr : Assn.list 2 (edgeCells (toNatEdges x.es)) *
              (Assn.list sP (List.range m) * Assn.list cP col3) =
              (Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list cP col3) *
              Assn.list sP (List.range m) := by ac_rfl
          rw [hPC_rearr] at hPC
          obtain ⟨h_ec, h_s, c_ec, c_s, hd_ecs, rfl, hcec, hEC, hS⟩ := hPC
          obtain ⟨h_01, h_ar, c_01, c_ar, hd_01a, rfl, hc01a, h01, hAr⟩ := hF
          have hcs0 : c_s = 0 := Assn.zeroCredit_list _ _ h_s c_s hS
          have hcar0 : c_ar = 0 := Assn.zeroCredit_list _ _ h_ar c_ar hAr
          have hρ2_facts : ρ' 2 = m ∧ ρ' 5 = cP := by
            rw [hρ2_upd]; simp [hρ1]
          refine (Assn.iSup_apply _ _ _).mpr ⟨col3, ?_⟩
          refine Assn.pure_mul_apply.mpr ⟨⟨hρ2_facts, hDs3, hcl3, hfull3⟩, ?_⟩
          have hd_1 := Heap.disjoint_union_left.mp hd
          have hd_ec_01 : h_ec.Disjoint h_01 := (Heap.disjoint_union_right.mp hd_1.1).1
          have hd_ec_ar : h_ec.Disjoint h_ar := (Heap.disjoint_union_right.mp hd_1.1).2
          have hd_s_01 : h_s.Disjoint h_01 := (Heap.disjoint_union_right.mp hd_1.2).1
          have hd_s_ar : h_s.Disjoint h_ar := (Heap.disjoint_union_right.mp hd_1.2).2
          have hd_keep_disc : (h_01.union h_ec).Disjoint (h_s.union h_ar) :=
            Heap.disjoint_union_left.mpr ⟨
              Heap.disjoint_union_right.mpr ⟨hd_s_01.symm, hd_01a⟩,
              Heap.disjoint_union_right.mpr ⟨hd_ecs, hd_ec_ar⟩⟩
          have hunion_eq : (h_ec.union h_s).union (h_01.union h_ar) =
              (h_01.union h_ec).union (h_s.union h_ar) := by
            rw [Heap.union_assoc, ← Heap.union_assoc h_s, Heap.union_comm hd_s_01,
              Heap.union_assoc h_01, ← Heap.union_assoc, Heap.union_comm hd_ec_01,
              Heap.union_assoc h_01, ← Heap.union_assoc h_ec, Heap.union_assoc]
          rw [hunion_eq]
          refine ⟨h_01.union h_ec, h_s.union h_ar, c_01 + c_ec + (Cw : ℤ),
            c' - (c_01 + c_ec + (Cw : ℤ)), hd_keep_disc, rfl, by ring, ?_,
            by rw [Assn.gc_apply]; dsimp only [C2, C3, Cw, Δ, G, m] at hc_eq hc_ge ⊢; omega⟩
          refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          have hrearr_out : (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
              Assn.list cP col3 =
              ((0 ↦ x.n) * (1 ↦ m)) * (Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list cP col3) := by
            ac_rfl
          rw [hrearr_out]
          exact ⟨h_01, h_ec, c_01, c_ec, hd_ec_01.symm, rfl, by ring, h01, hEC⟩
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
          dsimp only [F3]
          rw [free_split_sub_c4 arenaP (lemmaC4ArenaSize vCfg x.n m)
            (appCArenaSize cfg.toExtendToCfg vCfg x.n m) hc4_le]
          ac_rfl
        rw [hrearr] at hH
        obtain ⟨h_c4, h_f3, c_c4, c_f3, hd, rfl, hc_eq, hC4, hF3⟩ := hH
        refine ⟨h_c4, h_f3, c_c4 + (C3 : ℤ), c_f3, hd, rfl, by omega, ?_, hF3⟩
        dsimp only [OSpec.withCost, lemmaC4OSpec]
        refine Assn.mul_credits_apply.mpr ?_
        refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
          (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP,
          (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩
        simp only [mul_assoc]
        refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs2, hKcapV, hsimp, hn2, hnm, hcol2_len, hpart2,
          hunc2, hle2', hv_wb,
          by dsimp only [x_c4, arenaP, m] at halg hc4_le ⊢; unfold appCAlgSpace at halg; omega,
          by omega, by dsimp only [cP, m] at halg ⊢; unfold appCAlgSpace at halg; omega⟩, ?_⟩
        have hc_id : c_c4 + (C3 : ℤ) - (lemmaC4ProgBudget vCfg d x_c4.es.length
            (EdgeGraph.ofEdgeList x_c4.es x_c4.hloop).maxDeg : ℕ) = c_c4 := by
          dsimp only [C3, x_c4, Δ, G, m]; ring
        rw [hc_id]
        simpa only [mul_assoc] using hC4
    · intro ρ' ds' h' c' hx
      obtain ⟨hρ_eq, h1⟩ := Assn.pure_mul_apply.mp hx
      subst hρ_eq
      obtain ⟨hds_eq, h2⟩ := Assn.pure_mul_apply.mp h1
      subst hds_eq
      obtain ⟨hρ1_upd, h3⟩ := Assn.pure_credits_apply.mp h2
      rw [hargSz2] at h3
      obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
      dsimp only [lemmaC2OSpec] at hP
      obtain ⟨eP', p1⟩ := (Assn.iSup_apply _ _ _).mp hP
      obtain ⟨sP', p2⟩ := (Assn.iSup_apply _ _ _).mp p1
      obtain ⟨cP', p3⟩ := (Assn.iSup_apply _ _ _).mp p2
      obtain ⟨vScrP', p4⟩ := (Assn.iSup_apply _ _ _).mp p3
      obtain ⟨eScrP', p5⟩ := (Assn.iSup_apply _ _ _).mp p4
      obtain ⟨dictH', p6⟩ := (Assn.iSup_apply _ _ _).mp p5
      obtain ⟨col2, p7⟩ := (Assn.iSup_apply _ _ _).mp p6
      simp only [mul_assoc] at p7
      obtain ⟨⟨heq_a, -, hDs2, hcl2, hpart2, hunc2, hle2'⟩, hPC⟩ := Assn.pure_mul_apply.mp p7
      simp only [vs_c2, List.cons.injEq, and_true] at heq_a
      rcases heq_a with ⟨rfl, -, -, rfl, -, rfl, rfl, rfl, rfl⟩
      have hρ1_facts : ρ' 1 = x.n ∧ ρ' 2 = m ∧ ρ' 3 = 2 ∧ ρ' 4 = sP ∧ ρ' 5 = cP ∧
          ρ' 6 = arenaP ∧ ρ' 14 = Δ ∧ ρ' 18 = dictH := by
        rw [hρ1_upd]; simp [hρ, sP, cP, arenaP, Δ, G, m]
      refine (Assn.iSup_apply _ _ _).mpr ⟨col2, ?_⟩
      refine Assn.pure_mul_apply.mpr ⟨⟨hρ1_facts, hDs2, hcl2, hpart2, hunc2, hle2'⟩, ?_⟩
      refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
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
    rw [hrearr] at hH
    obtain ⟨h_c2, h_f2, c_c2, c_f2, hd, rfl, hc_eq, hC2, hF2⟩ := hH
    refine ⟨h_c2, h_f2, c_c2 + (C2 : ℤ), c_f2, hd, rfl, by omega, ?_, hF2⟩
    dsimp only [OSpec.withCost, lemmaC2OSpec]
    refine Assn.mul_credits_apply.mpr ?_
    refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
      (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨arenaP,
      (Assn.iSup_apply _ _ _).mpr ⟨eScr2P, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩
    simp only [mul_assoc]
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs1, hKcapE, hsimp, hnm, hcol1_len, hpart1, hunc1, hle2, hext_wb,
      by
        dsimp only [x_c2, m] at halg ⊢
        unfold appCAlgSpace appCArenaSize appCArenaSlopeN at halg
        have h1 : 4200002 * x.n ≤
            max (2 + cfg.toExtendToCfg.vertArrays) (max vCfg.vertArrays 4200002) * x.n :=
          Nat.mul_le_mul_right x.n (le_trans (le_max_right _ _) (le_max_right _ _))
        omega⟩, ?_⟩
    have hc_id : c_c2 + (C2 : ℤ) - (lemmaC2ProgBudget cfg d x_c2.es.length
        (EdgeGraph.ofEdgeList x_c2.es x_c2.hloop).maxDeg : ℕ) = c_c2 := by
      change c_c2 + (lemmaC2ProgBudget cfg d m Δ : ℤ) - (lemmaC2ProgBudget cfg d m Δ : ℤ) = c_c2
      ring
    rw [hc_id]
    simpa only [mul_assoc] using hC2

/-- **Simple-graph Corollary C.1 main entry procedure (`OMeetsP` on `entryOSpecFor`)**:
for every `d : ℕ`, procedure `0` under `DS9.rdictOracle w dp isPriv` computes a valid
`(Δ + 1)`-edge coloring of every simple graph without isolated vertices in at most
`corC1SimpleTimeConst cfg vCfg d * (m * (log₂ Δ + 1) + 1)` oracle steps with failure probability
at most `(((max n 2 : ℝ≥0∞) ^ d)⁻¹) / 2`, opening the single shared dictionary once when `m ≥ 1`
and never calling `rdictClear`.

Departure from the paper: Assumes no isolated vertices (`n ≤ 2 m`, encoded in `AppCSimpleInput`)
because the `O(m log Δ)` time bound with failure probability `n ^ (-d)` of Corollary C.1 is not
proved when `m` is small next to `n`. See `corrections/paper.md`, "Corollary C.1, isolated
vertices". -/
theorem corC1SimpleMainProg_omeetsP {cfg : ExtendToGenCfg}
    {vCfg : VizingBatchExtendCfg} {cProg : ℕ} {dp : DS9.RDictProcs} {isPriv : ℕ → Bool}
    {w : ℕ} {p : Program} {initRangeP openDictP eulerP c2P c4P writeOutP : ℕ}
    (hO0 : (DS9.rdictOracle w dp isPriv).call 0 = none)
    (hp0 : p.procs[0]? = some (corC1SimpleMainProg cfg.toExtendToCfg.vertArrays
      initRangeP openDictP eulerP c2P c4P writeOutP))
    (hinit : MeetsPriv w p initRangeP ((appCInitRangeSpec w).withCost fun buf _ => appCInitRangeCost buf.length))
    (hno_init : p.NoOracle (DS9.rdictOracle w dp isPriv) initRangeP)
    (hopen : OMeets (DS9.rdictOracle w dp isPriv) w p openDictP
      ((appCOpenDictOSpec cfg.toExtendToCfg vCfg cProg dp isPriv w).withCost fun x _ => appCOpenDictCost x.2))
    (hwrite : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun x _ => 17 * x.1.length + 12))
    (hno_write : p.NoOracle (DS9.rdictOracle w dp isPriv) writeOutP)
    (d : ℕ)
    (heuler : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p eulerP
      ((eulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
        eulerAppCWhpConst cfg.toExtendToCfg d *
          (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc2 : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p c2P
      ((lemmaC2OSpec cfg K w).withCost fun x _ =>
        lemmaC2ProgBudget cfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹))
    (hc4 : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p c4P
      ((lemmaC4OSpec vCfg K w).withCost fun x _ =>
        lemmaC4ProgBudget vCfg d x.es.length (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg)
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹)) :
    let O := DS9.rdictOracle w dp isPriv
    OMeetsP O w p 0
      (entryOSpecFor O w AppCSimpleInput.enc
        (CorC1SimpleValid cfg vCfg cProg dp isPriv w)
        (fun x => corC1SimpleTimeConst cfg vCfg d *
          (x.es.length * (Nat.log 2 x.G.maxDegree + 1) + 1))
        (fun x _ out _ => x.IsValidColoring out))
      (fun x _ _ => (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) := by
  intro O
  unfold OMeetsP; rw [hO0]
  refine ⟨corC1SimpleMainProg cfg.toExtendToCfg.vertArrays initRangeP openDictP eulerP c2P c4P writeOutP,
    hp0, fun x args ds₀ => ?_⟩
  let hloop : IsLoopless x.es := EdgeGraph.isLoopless_of_isEdgeList x.hes
  let G := EdgeGraph.ofEdgeList x.es hloop
  let Δ := G.maxDeg
  let m := x.es.length
  have hΔ_eq : Δ = x.G.maxDegree := EdgeGraph.maxDeg_ofSimpleGraph x.hes
  let B := corC1SimpleTimeConst cfg vCfg d * (m * (Nat.log 2 Δ + 1) + 1)
  let ε : ℝ≥0∞ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹
  have h3ε : ε + (ε + ε) ≤ (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2 := by
    have hmul3 : ε + (ε + ε) = 3 * ε := by ring
    rw [hmul3]
    exact three_mul_inv_pow_add_three_le_half
  refine OTriP.mono_pre (P := fun ρ' ds' =>
    ⌜args = [2 + 2 * m] ∧ CorC1SimpleValid cfg vCfg cProg dp isPriv w x ds₀⌝ *
      (⌜ρ' = argRegs args ∧ ds' = ds₀⌝ * $ (B : ℤ) *
        (Assn.list 0 (encodeGraph x.n x.es) *
         Assn.cells {a | 2 + 2 * m ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))) ?_ ?_
  · refine OTriP.pure_pre ?_
    rintro ⟨rfl, hclosed, hKmin2, hmem, hcb, hkb, hw_lin, htot, heul_wb, hext_wb, hv_wb, h4096, hpriv, hpriv_dict⟩
    have halg : appCAlgSpace cfg.toExtendToCfg vCfg x.n x.es.length + 2 < 2 ^ w := by
      unfold appCTotalSpace at htot; omega
    have hnm : x.n ≤ 2 * m := appCSimple_n_le_two_mul_m x
    have hsimp : G.IsSimple := EdgeGraph.isSimple_ofSimpleGraph x.hes
    have hOpriv : O.isPriv = isPriv := rfl
    -- Step 0: read `n := mem[0]; m := mem[1]`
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
    unfold corC1SimpleMainProg
    refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := (((max x.n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2) hread ?_).conseq
      (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
    · set ρ_rd := argRegs [2 + 2 * m, x.n, m]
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
      · -- Branch `m = 0`: return 0 without opening the dictionary
        have hm0 : m = 0 := by split_ifs at hm0_ne with h; exact h; exact absurd rfl hm0_ne
        have hB_ge : 30 ≤ B := by
          have h1 : 8000 ≤ corC1SimpleTimeConst cfg vCfg d := by unfold corC1SimpleTimeConst; omega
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
        refine Assn.pure_mul_apply.mpr ⟨⟨rfl, appCSimple_isValidColoring_nil hm0⟩, ?_⟩
        refine ⟨Heap.empty, h', 0, c', Heap.disjoint_empty_left h', (Heap.empty_union h').symm,
          by ring, by simp [Assn.list, Assn.one_apply], ?_⟩
        rw [Assn.gc_apply]
        have hzc : Assn.ZeroCredit H_ws := by
          dsimp only [H_ws]
          repeat' apply Assn.zeroCredit_mul
          all_goals first | exact Assn.zeroCredit_pointsTo _ _ | exact Assn.zeroCredit_list _ _
        have h0 := hzc h' _ hH
        omega
      · -- Branch `m ≠ 0`: setup + openDict ;; Stage 1 ;; midAssign ;; Stage 2+3+writeOut
        have hm_pos : 1 ≤ m := by
          have : m ≠ 0 := by intro h; simp [h] at hm0_eq
          omega
        have hn2 : 2 ≤ x.n := appCSimple_two_le_n_of_edges_pos x hm_pos
        have hΔm : Δ ≤ m := by
          have hcard : G.edges.card = m := by simp [G, EdgeGraph.ofEdgeList, m]
          simpa [hcard] using G.maxDeg_le_card_edges
        have hw_eq : w = Nat.log 2 (2 * m + max x.n m + 4) + 1 + cProg := by
          rw [hw_lin]; exact linearWordSize_encodeGraph_eq cProg x.n x.es
        let dictH := appCAlgSpace cfg.toExtendToCfg vCfg x.n m
        let K := appCDictCap cfg.toExtendToCfg vCfg dp.kMin m
        have hKcapE : 16 * m + cfg.dictCapConst ≤ K := by
          unfold K appCDictCap appCDictCapConst
          have : cfg.dictCapConst = cfg.toExtendToCfg.dictCapConst := rfl
          omega
        have hKcapV : 16 * m + vCfg.dictCapConst ≤ K := by
          unfold K appCDictCap appCDictCapConst; omega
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
        let C2 := lemmaC2ProgBudget cfg d m Δ
        let C3 := lemmaC4ProgBudget vCfg d m Δ
        let Cw := 17 * m + 40
        have hB_total : C_setup + C1 + C2 + C3 + Cw + 150 ≤ B := by
          let L := m * (Nat.log 2 Δ + 1) + 1
          have hm_le : m + 1 ≤ L := by
            have := Nat.le_mul_of_pos_right m (by omega : 0 < Nat.log 2 Δ + 1); dsimp only [L]; omega
          have hdist : corC1SimpleTimeConst cfg vCfg d * L =
              eulerAppCWhpConst cfg.toExtendToCfg d * L +
              (lemmaC2Const MSVAProg.lemmaC4Exp cfg.D_dec cfg.constCuf cfg.constUf * (d + 3) + 100) * L +
              (vCfg.C_init + 2600 * vCfg.C_edge + msvaCase2TimeConst d + 1000) * L +
              8000 * L := by
            unfold corC1SimpleTimeConst; ring
          have hB_eq : B = corC1SimpleTimeConst cfg vCfg d * L := rfl
          dsimp only [L] at hdist
          dsimp only [C_setup, C1, C2, C3, Cw, appCInitRangeCost, appCOpenDictCost,
            lemmaC2ProgBudget, lemmaC4ProgBudget]
          omega
        let c_br : ℤ := (B : ℤ) - 1 - 20 - ((Expr.bin .eq (.reg 2) (.const 0)).size + 1)
        have hsz_m : (Expr.bin .eq (.reg 2) (.const 0)).size = 3 := rfl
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
        · -- Sub-step B: bind open state `ds_open`, run Stage 1 (`eulerP`) ;; midAssign ;; Stage 2+3+writeOut
          refine OTriP.of_oracle fun ds_open => OTriP.mono_pre (P := fun ρ' ds' =>
            ⌜dictCleanInv dictH K ds_open⌝ *
            (⌜ρ' = ρ_s ∧ ds' = ds_open⌝ * $ (c_br - 1 - C_setup) *
              ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
               Assn.list sP (List.range m) * Assn.list cP (List.replicate m 0) *
               Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
          · refine OTriP.pure_pre fun hDs_open => ?_
            let x_eul : EulerAppCInput := ⟨x.n, x.es, hloop⟩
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
                (((eulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                  eulerAppCWhpConst cfg.toExtendToCfg d *
                    (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).pre
                  x_eul vs_e ds_open * F1) es_e vs_e :=
              evalsArgsO_regs [12, 3, 1, 2, 4, 2, 5, 8, 9, 10, 11, 18] vs_e
                (by simp [ρ_s, ρ_s0, argRegs, vs_e])
            have hargSz1 : argsSize es_e = 12 := by simp [es_e, argsSize, Expr.size]
            have hcall1 : OTriP O w p
                (fun ρ' ds' => ⌜ρ' = ρ_s ∧ ds' = ds_open⌝ * $ (c_br - 1 - C_setup - 1 - (C1 : ℤ)) *
                  (((eulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                    eulerAppCWhpConst cfg.toExtendToCfg d *
                      (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).pre
                    x_eul vs_e ds_open * F1))
                (.call 13 eulerP es_e)
                (fun o ρ' ds' => ⌜o = .normal⌝ *
                  (⨆ v, ⌜ρ' = Function.update ρ_s 13 v⌝ *
                    $ (c_br - 1 - C_setup - 1 - (C1 : ℤ) - (argsSize es_e + 1)) *
                    (((eulerAppCTopOSpec cfg.toExtendToCfg K w).withCost fun x _ =>
                      eulerAppCWhpConst cfg.toExtendToCfg d *
                        (x.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg + 1) + 1)).post
                      x_eul vs_e ds_open v ds' * F1))) ε := by
              refine (OTriP.call (O := O) (w := w) (p := p) (r := 13) (f := eulerP)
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
            · -- After Stage 1: `Delta := kappa - 1; eScr2P := arenaP + eVertArrays * n` ;; Stage 2+3+out
              refine OTriP.exists_pre fun rv1 => OTriP.of_regs fun ρ_1 _ => OTriP.of_oracle fun ds₁ => ?_
              refine OTriP.mono_pre (P := fun ρ' ds' =>
                ⨆ (col1 : List ℕ),
                  ⌜ρ_1 = Function.update ρ_s 13 (Δ + 1) ∧ dictCleanInv dictH K ds₁ ∧ col1.length = m ∧
                    G.IsPartialColoring (Δ + 1) (colOfList m col1) ∧
                    (G.uncolored (colOfList m col1)).card ≤ ceilDiv m Δ ∧
                    (Δ ≤ 2 → (G.uncolored (colOfList m col1)).card = 0)⌝ *
                  (⌜ρ' = ρ_1 ∧ ds' = ds₁⌝ * $ (c_br - 1 - C_setup - 1 - (C1 : ℤ) - 13) *
                    ((0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                     Assn.list sP (List.range m) * Assn.list cP col1 *
                     Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)))) ?_ ?_
              · refine OTriP.exists_pre fun col1 => OTriP.pure_pre ?_
                rintro ⟨hρ1_eq, hDs1, hcol1_len, hpart1, hunc1, hle2⟩
                set H_s1 : Assn :=
                  (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) *
                  Assn.list sP (List.range m) * Assn.list cP col1 *
                  Assn.free arenaP (appCArenaSize cfg.toExtendToCfg vCfg x.n m)
                let c_mid : ℤ := c_br - 1 - C_setup - 1 - (C1 : ℤ) - 13
                let eScr2P := arenaP + cfg.toExtendToCfg.vertArrays * x.n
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
                -- `Delta := kappa - 1; eScr2P := arenaP + eVertArrays * n`
                have hmid : OTriP O w p
                    (fun ρ' ds' => ⌜ρ' = ρ_1 ∧ ds' = ds₁⌝ * $ (c_mid - 1) * H_s1)
                    (.seq (.assign 14 (.bin .sub (.reg 13) (.const 1)))
                          (.assign 15 (.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1)))))
                    (fun o ρ' ds' => ⌜o = .normal⌝ *
                      (⌜ρ' = Function.update (Function.update ρ_1 14 Δ) 15 eScr2P ∧ ds' = ds₁⌝ *
                        $ (c_mid - 1 - 20) * H_s1)) 0 := by
                  have hΔ1w : Δ + 1 < 2 ^ w := by unfold appCAlgSpace at halg; omega
                  have hev14 : EvalsToO O.isPriv w ρ_1 H_s1 (.bin .sub (.reg 13) (.const 1)) Δ := by
                    intro st h c hρ _ _ _
                    have h13 : ρ_1 13 = Δ + 1 := by rw [hρ1_eq]; simp
                    simp only [Expr.evalOut, BinOp.eval, hρ, h13,
                      ite_eq_left (by omega : 1 < 2 ^ w), Nat.add_sub_cancel]
                    exact ite_eq_left (by omega : Δ < 2 ^ w)
                  have hev15 : EvalsToO O.isPriv w (Function.update ρ_1 14 Δ) H_s1
                      (.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1)))
                      eScr2P := by
                    intro st h c hρ _ _ _
                    have h6 : Function.update ρ_1 14 Δ 6 = arenaP := by
                      rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs]
                    have h1 : Function.update ρ_1 14 Δ 1 = x.n := by
                      rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs]
                    have hmul_lt : BinOp.mul.eval cfg.toExtendToCfg.vertArrays x.n < 2 ^ w := by
                      dsimp only [BinOp.eval, eScr2P] at heScr2_lt ⊢; omega
                    simp only [Expr.evalOut, hρ, h6, h1, ite_eq_left hev_lt, ite_eq_left hmul_lt]
                    exact ite_eq_left (by dsimp only [BinOp.eval]; exact heScr2_lt)
                  have ha1 := OTri.assign (O := O) (w := w) (p := p) (ds := ds₁) (r := 14) (c := c_mid - 1 - 1) hev14
                  have ha2 := OTri.assign (O := O) (w := w) (p := p) (ds := ds₁) (r := 15)
                    (c := c_mid - 1 - 1 - ((Expr.bin .sub (.reg 13) (.const 1)).size + 1)) hev15
                  have hseq := OTri.seq_normal
                    (h₁ := ha1.conseq (fun _ _ => Assn.le_mul_gc _) (fun o ρ' ds' h' c' hx => by
                      obtain ⟨⟨ho, hρ, hds⟩, hH⟩ := Assn.pure_credits_apply.mp hx
                      refine Assn.le_mul_gc _ h' c' ?_
                      exact Assn.pure_mul_apply.mpr ⟨ho, Assn.pure_credits_apply.mpr ⟨⟨hρ, hds⟩, hH⟩⟩))
                    (h₂ := ha2)
                  refine (OTriP.of_otri hseq).conseq (fun ρ' ds' h' c' hx => ?_)
                    (fun o ρ' ds' h' c' hx => ?_) le_rfl
                  · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
                    refine Assn.le_mul_gc _ h' c' ?_
                    refine Assn.credits_mul_apply.mpr ?_
                    refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
                    have hc_eq : c' - 1 - (c_mid - 1 - 1) = c' - (c_mid - 1) := by ring
                    exact (congrArg (H_s1 h') hc_eq).mpr hH
                  · obtain ⟨⟨ho, rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
                    have hsz1 : (Expr.bin .sub (.reg 13) (.const 1)).size = 3 := rfl
                    have hsz2 : (Expr.bin .add (.reg 6) (.bin .mul (.const cfg.toExtendToCfg.vertArrays) (.reg 1))).size = 5 := rfl
                    rw [mul_assoc]
                    refine Assn.pure_mul_apply.mpr ⟨ho, ?_⟩
                    simp only [mul_assoc]
                    refine Assn.pure_mul_apply.mpr ⟨⟨trivial, trivial⟩, ?_⟩
                    rw [← mul_assoc]
                    exact credits_le_mul_gc (by omega) hH
                refine (OTriP.seq_normal (δ₁ := 0) (δ₂ := ε + ε) hmid ?_).conseq
                  (fun ρ' ds' h' c' hx => ?_) (fun _ _ _ => Assn.le_mul_gc _) (by rw [zero_add])
                · refine (simpleStage23Out_otriP (cProg := cProg) (dp := dp) (isPriv := isPriv)
                    (K := K) hwrite hno_write d (hc2 K) (hc4 K) x col1
                    (Function.update (Function.update ρ_1 14 Δ) 15 eScr2P) dictH ds₁ (c_mid - 1 - 20)
                    hn2 hnm hDs1 hKcapE hKcapV hcol1_len hpart1 hunc1 hle2 halg hext_wb hv_wb h4096
                    (by rw [hρ1_eq]; simp [ρ_s, ρ_s0, argRegs, sP, cP, arenaP, eScr2P, Δ, G, m])
                    (by dsimp only [c_mid, c_br, C_setup, C1, C2, C3, Cw, Δ, G, m] at hB_total ⊢; omega)).conseq
                    (fun _ _ => Assn.le_mul_gc _) (fun o _ ds' => Assn.le_mul_gc _) le_rfl
                · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
                  refine Assn.le_mul_gc _ h' c' ?_
                  refine Assn.credits_mul_apply.mpr ?_
                  refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
                  have hc_eq : c' - 1 - (c_mid - 1) = c' - c_mid := by ring
                  exact (congrArg (H_s1 h') hc_eq).mpr hH
              · intro ρ' ds' h' c' hx
                obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
                obtain ⟨rfl, h2⟩ := Assn.pure_mul_apply.mp h1
                obtain ⟨hρ1_upd, h3⟩ := Assn.pure_credits_apply.mp h2
                rw [hargSz1] at h3
                obtain ⟨h_p, h_f, c_p, c_f, hd, rfl, hc_eq, hP, hF⟩ := h3
                dsimp only [eulerAppCTopOSpec] at hP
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
                obtain ⟨⟨heq_a, hrv1, hDs1, hcl1, hpart1, hunc1, hle2⟩, hPC⟩ := Assn.pure_mul_apply.mp p9
                simp only [vs_e, List.cons.injEq, and_true] at heq_a
                rcases heq_a with ⟨-, rfl, -, -, rfl, -, rfl, rfl, rfl, rfl, rfl, rfl⟩
                refine (Assn.iSup_apply _ _ _).mpr ⟨col1, ?_⟩
                refine Assn.pure_mul_apply.mpr
                  ⟨⟨by rw [hρ1_upd, hrv1], hDs1, hcl1, hpart1, hunc1, hle2⟩, ?_⟩
                refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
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
                  dsimp only [F1, headP, degP, vScrP, poolP, L1, used1]
                  rw [hsp1.2]
                  have h2n : arenaP + x.n + 1 + x.n = arenaP + 2 * x.n + 1 := by omega
                  have hvs : cfg.toExtendToCfg.vertScratchSize x.n = cfg.toExtendToCfg.vertArrays * x.n := by
                    unfold ExtendToCfg.vertScratchSize; ring
                  rw [h2n, hvs]; ac_rfl
                rw [hrearr]
                exact ⟨h_p, h_f, c_p, c_f, hd, rfl, by omega, hPC, hF⟩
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
                dsimp only [F1, headP, degP, vScrP, poolP, L1, used1]
                rw [hsp1.2]
                have h2n : arenaP + x.n + 1 + x.n = arenaP + 2 * x.n + 1 := by omega
                have hvs : cfg.toExtendToCfg.vertScratchSize x.n = cfg.toExtendToCfg.vertArrays * x.n := by
                  unfold ExtendToCfg.vertScratchSize; ring
                rw [h2n, hvs]; ac_rfl
              rw [hrearr] at hH
              obtain ⟨h_e, h_f1, c_e, c_f1, hd, rfl, hc_eq, hE, hF1⟩ := hH
              refine ⟨h_e, h_f1, c_e + (C1 : ℤ), c_f1, hd, rfl, by omega, ?_, hF1⟩
              dsimp only [OSpec.withCost, eulerAppCTopOSpec]
              refine Assn.mul_credits_apply.mpr ?_
              refine (Assn.iSup_apply _ _ _).mpr ⟨2, (Assn.iSup_apply _ _ _).mpr ⟨sP,
                (Assn.iSup_apply _ _ _).mpr ⟨cP, (Assn.iSup_apply _ _ _).mpr ⟨headP,
                (Assn.iSup_apply _ _ _).mpr ⟨degP, (Assn.iSup_apply _ _ _).mpr ⟨vScrP,
                (Assn.iSup_apply _ _ _).mpr ⟨poolP, (Assn.iSup_apply _ _ _).mpr ⟨dictH, ?_⟩⟩⟩⟩⟩⟩⟩⟩
              simp only [mul_assoc]
              refine Assn.pure_mul_apply.mpr ⟨⟨rfl, hDs_open, hKcapE, hsimp, hnm, heul_wb⟩, ?_⟩
              have hc_id : c_e + (C1 : ℤ) - (eulerAppCWhpConst cfg.toExtendToCfg d *
                  (x_eul.es.length * (Nat.log 2 (EdgeGraph.ofEdgeList x_eul.es x_eul.hloop).maxDeg + 1) + 1) : ℕ) =
                  c_e := by
                dsimp only [C1, x_eul, Δ, G, m]; ring
              rw [hc_id]
              simpa only [mul_assoc] using hE
          · intro ρ' ds' h' c' hx
            obtain ⟨rfl, h1⟩ := Assn.pure_mul_apply.mp hx
            obtain ⟨⟨rfl, hclean⟩, hH⟩ := Assn.pure_credits_apply.mp h1
            exact Assn.pure_mul_apply.mpr ⟨hclean, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, hH⟩⟩
        · obtain ⟨⟨rfl, rfl⟩, hH⟩ := Assn.pure_credits_apply.mp hx
          refine Assn.le_mul_gc _ h' c' ?_
          refine Assn.credits_mul_apply.mpr ?_
          refine Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
          have hc_eq : c' - 1 - (c_br - 1) = c' - c_br := by ring
          exact (congrArg (H_ws h') hc_eq).mpr hH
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
    have hlen_g : (AppCSimpleInput.enc x).length = 2 + 2 * m := encodeGraph_length_eq' x.es
    rw [hlen_g] at hargs'
    refine Assn.pure_mul_apply.mpr ⟨⟨hargs', hval⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩⟩
    have hT_eq : corC1SimpleTimeConst cfg vCfg d * (x.es.length * (Nat.log 2 x.G.maxDegree + 1) + 1) = B := by
      dsimp only [B, m]; rw [hΔ_eq]
    rw [hT_eq] at hrest
    have hcr := Assn.credits_mul_apply.mp hrest
    dsimp only [AppCSimpleInput.enc] at hcr
    have hlen_g' : (encodeGraph x.n x.es).length = 2 + 2 * m := encodeGraph_length_eq' x.es
    rwa [hlen_g'] at hcr

end Vizing.AppCProg

