module

public import Vizing.Sec10Prog.MainSetup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Top-level Theorem 1.1 WordRAM program (`vizingMainProg`)

Assembles the full Theorem 1.1 algorithm as procedure `0` of a WordRAM program using one shared
dynamic dictionary for the entire run:

1. Read `n := mem[0]` and `m := mem[1]` from `encodeGraph n es` at address `0`.
   If `m = 0`, return `0` immediately in `O(1)` time without opening any dictionary (critical for
   sparse/empty graphs where `m * log₂ n + 1 = 1` regardless of `n`).
2. Compute `dictH := algSpace n m` (base of the dictionary private region past the workspace),
   `cap := max (16 * m + capConst) kMin`, and `bWord := (log2Word(2 * m + max n m + 4) + 1 + cProg) / 2`
   (which equals `linearWordSize cProg (encodeGraph n es) / 2 = w / 2`).
3. Call `rdictInit(dictH, cap, bWord)` ONCE to open the single shared dictionary. `vizingMainProg`
   **never calls `rdictClear`**, leaving the dictionary open at exit so `rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1`
   certifies single-session validity directly from `hNoClear`.
4. Initialize `sub[0..m-1] := 0..m-1` via `initRangeProg` (`O(m)` time).
5. Call `eulerColorProg` (Lemma 10.4) with `dictH` to compute a partial `(Δ + 1)`-edge coloring
   leaving at most `⌈m / Δ⌉` uncolored edges (`0` when `Δ ≤ 2`).
6. Call `wrapUpProg` (Lemma 10.5) with `dictH` to extend the partial coloring to a full
   `(Δ + 1)`-edge coloring.
7. Call `writeOutput` (`Vizing/Pipeline/Output.lean`) to copy the `m` colors to `mem[0..m-1]` and
   return `m`.

Main exports:
* `vizingMainProg`, `mainAlgConst`, `vizingMainProg_omeetsP_entry`,
  `vizingMainProg_isGuarded`, `vizingMainMod`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing

/-! ### Top-level Theorem 1.1 procedure `vizingMainProg` -/

/-- **Main Theorem 1.1 WordRAM procedure (`vizingMainProg`)**:
reads `encodeGraph n es` at address `0`, handles `m = 0` in `O(1)` time without touching the
dictionary, opens the single shared dictionary once via `rdictInitP(dictH, cap, w / 2)` (never
closing it), initializes `sub`, calls `eulerP` (Lemma 10.4) and `wrapUpP` (Lemma 10.5) passing
`dictH`, writes the `m` edge colors to `mem[0..m-1]` via `writeOutP`, and returns `m`. -/
wram_def vizingMainProg (vArrays pSlope pConst capConst kMin cProg
    log2P rdictInitP initRangeP eulerP wrapUpP writeOutP : ℕ) (len) {
  n := mem[0]
  m := mem[1]
  if m == 0 {
    return 0
  }
  dictH := 4 * m + 2 * n + 3 + vArrays * n + pSlope * m + pConst
  cap := 16 * m + capConst
  if cap < kMin {
    cap := kMin
  }
  mx := n
  if mx < m {
    mx := m
  }
  lg := log2P(2 * m + mx + 4)
  rInit := rdictInitP(dictH, cap, (lg + 1 + cProg) / 2)
  r0 := initRangeP(2 * m + 2, m)
  kCol := eulerP(2 * m + 1, 2, n, m, 2 * m + 2, m, 3 * m + 2, 4 * m + 2,
    4 * m + n + 3, 4 * m + 2 * n + 3, 4 * m + 2 * n + 3 + vArrays * n, dictH)
  r1 := wrapUpP(2, n, m, 2 * m + 2, kCol - 1, 3 * m + 2,
    4 * m + 2 * n + 3, 4 * m + 2 * n + 3 + vArrays * n, dictH)
  outLen := writeOutP(3 * m + 2, m)
  return outLen
}

/-- Combined oracle step-budget constant for `vizingMainProg` at confidence parameter `d`. -/
def mainAlgConst (mCfg : MainCfg) (d : ℕ) : ℕ :=
  eulerWhpConst mCfg.extCfg.toExtendToCfg d + wrapUpWhpConst mCfg.wrapCfg d + 600

/-! ### Shared heap abbreviation, expression lists, and sequencing helpers -/

/-- Contiguous heap layout of `vizingMainProg`: header `0..1`, edge list at `2`, `sub` at
`2m+2`, `col` at `3m+2`, `head` at `4m+2`, `deg` at `4m+n+3`, `vScr` at `4m+2n+3`, and shared
`pool` at `4m+2n+3+vArrays*n`. -/
private def mainHeap (mCfg : MainCfg) (x : SimpleGraphInput) (sub col : List ℕ) : Assn :=
  let m := x.es.length
  (0 ↦ x.n) * (1 ↦ m) *
  Assn.list 2 (edgeCells (toNatEdges x.es)) *
  Assn.list (2 * m + 2) sub *
  Assn.list (3 * m + 2) col *
  Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
  Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
  Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
  Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0)

private def mainWrapExprs (vArrays : ℕ) : List Expr :=
  [.const 2, .reg 1, .reg 2,
   .bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2),
   .bin .sub (.reg 9) (.const 1),
   .bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2),
   .bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3),
   .bin .add
     (.bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3))
     (.bin .mul (.const vArrays) (.reg 1)),
   .reg 3]

private def mainEulerExprs (vArrays : ℕ) : List Expr :=
  [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 1),
   .const 2, .reg 1, .reg 2,
   .bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2),
   .reg 2,
   .bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2),
   .bin .add (.bin .mul (.const 4) (.reg 2)) (.const 2),
   .bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.reg 1)) (.const 3),
   .bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3),
   .bin .add
     (.bin .add (.bin .add (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3))
     (.bin .mul (.const vArrays) (.reg 1)),
   .reg 3]

private theorem otriP_seq_mid {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s t : Stmt} {A H : Regs → σ → Assn} {R Q : Outcome → Regs → σ → Assn}
    {c : ℤ} {δ₁ δ₂ : ENNReal}
    (hs : OTriP O w p (fun ρ ds => A ρ ds * $ c * H ρ ds) s R δ₁)
    (ht : OTriP O w p (R .normal) t Q δ₂)
    (hret : ∀ v ρ ds, R (.returned v) ρ ds ≤ Q (.returned v) ρ ds * Assn.gc) :
    OTriP O w p (fun ρ ds => A ρ ds * $ (c + 1) * H ρ ds) (.seq s t) Q (δ₁ + δ₂) :=
  (OTriP.seq hs ht hret).mono_pre fun ρ ds => by
    rw [Assn.credits_add]; exact le_of_eq (by ac_rfl)

/-- Reassociating `(.seq (.seq s₁ s₂) s₃)` to `(.seq s₁ (.seq s₂ s₃))` never increases step count. -/
private theorem runsO_seq_assoc_le {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    {s₁ s₂ s₃ : Stmt} {st st' : State} {ds ds' : σ} {o : Outcome} {c : ℕ}
    (h : RunsO O w p ω (.seq (.seq s₁ s₂) s₃) st ds o st' ds' c) :
    ∃ c' ≤ c, RunsO O w p ω (.seq s₁ (.seq s₂ s₃)) st ds o st' ds' c' := by
  rcases runsO_seq_iff.mp h with ⟨v, c12, h12, rfl, rfl⟩ | ⟨st12, ds12, c12, c3, h12, h3, rfl⟩
  · rcases runsO_seq_iff.mp h12 with ⟨v', c1, h1, hret, rfl⟩ | ⟨st1, ds1, c1, c2, h1, h2, rfl⟩
    · injection hret with hv; subst hv
      exact ⟨c1 + 1, by omega, runsO_seq_iff.mpr (Or.inl ⟨v, c1, h1, rfl, rfl⟩)⟩
    · refine ⟨c1 + (c2 + 1) + 1, by omega, runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, c2 + 1, h1, ?_, rfl⟩)⟩
      exact runsO_seq_iff.mpr (Or.inl ⟨v, c2, h2, rfl, rfl⟩)
  · rcases runsO_seq_iff.mp h12 with ⟨v, _, _, hret, _⟩ | ⟨st1, ds1, c1, c2, h1, h2, rfl⟩
    · cases hret
    · refine ⟨c1 + (c2 + c3 + 1) + 1, by omega,
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, c2 + c3 + 1, h1, ?_, rfl⟩)⟩
      exact runsO_seq_iff.mpr (Or.inr ⟨st12, ds12, c2, c3, h2, h3, rfl⟩)

/-- Right-associating a triple sequence in `OTriP` requires no extra credits. -/
private theorem otriP_of_seq_left {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s₁ s₂ s₃ : Stmt} {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (h : OTriP O w p P (.seq (.seq s₁ s₂) s₃) Q δ) :
    OTriP O w p P (.seq s₁ (.seq s₂ s₃)) Q δ := by
  intro st ds h0 hf c hpre hd hin hok hw
  have hsub : {ω | ¬ OEndsOk O w p ω (.seq s₁ (.seq s₂ s₃)) Q st ds hf c} ⊆
      {ω | ¬ OEndsOk O w p ω (.seq (.seq s₁ s₂) s₃) Q st ds hf c} := by
    intro ω hnot ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩
    obtain ⟨k', hk'le, hrun'⟩ := runsO_seq_assoc_le hrun
    exact hnot ⟨o, st', ds', k', h', c', hrun', hq, hd', hin', hok', by omega⟩
  exact le_trans (measure_mono hsub) (h st ds h0 hf c hpre hd hin hok hw)

/-! ### Stage 0 (`m = 0` early return) and Stage 5 (deterministic output suffix) -/

/-- `m = 0` deterministic early-return triple for `vizingMainProg` (`≤ 30` steps, 0 dict calls). -/
private theorem vizingMain_m0_otri {mCfg : MainCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program}
    {cProg log2P rdictInitP initRangeP eulerP wrapUpP writeOutP : ℕ}
    (x : SimpleGraphInput) (ds₀ : DS9.DictState)
    (hm0 : x.es.length = 0) (hwb : mCfg.wordBound x.n 0 < 2 ^ w) :
    OTri O w p
      (fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (30 : ℤ) *
        (Assn.list 0 x.enc *
          Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))
      (vizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P rdictInitP initRangeP eulerP wrapUpP writeOutP)
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
  have h1w : 1 < 2 ^ w := by
    have : 4096 < 2 ^ w := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb
    omega
  have hcells_nd : Assn.NoDebt
      (Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)) :=
    fun _ _ h => le_of_eq h.2.symm
  have hlist_enc : Assn.list 0 x.enc = (0 ↦ x.n) * (1 ↦ 0) := by
    have hes_nil : x.es = [] := List.eq_nil_of_length_eq_zero hm0
    simp [SimpleGraphInput.enc, encodeGraph, hes_nil, Assn.list]
  have hdrop : OSE O w p [] [x.enc.length] ds₀ 30 [0 ↦ x.n, 1 ↦ 0]
      (vizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P rdictInitP initRangeP eulerP wrapUpP writeOutP)
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
    unfold vizingMainProg
    sep_step
    sep_step
    sep_step
    · sep_step
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of [] le_rfl) le_rfl)
      simp only [Assn.list, mul_one, List.length_nil]
      have hnd : ($ (15 : ℤ) * [0 ↦ x.n, 1 ↦ 0].prod : Assn) ≤ Assn.gc := by
        simp only [List.prod_cons, List.prod_nil, mul_one]
        exact noDebt_mul_main (Assn.noDebt_credits (by norm_num))
          (noDebt_mul_main (Assn.noDebt_pointsTo _ _) (Assn.noDebt_pointsTo _ _))
      have h1 : ($ (15 : ℤ) * [0 ↦ x.n, 1 ↦ 0].prod : Assn) ≤ 1 * Assn.gc := by
        simpa only [one_mul] using hnd
      have hp : True ∧ x.IsValidColoring [] := ⟨trivial, isValidColoring_nil hm0⟩
      have hpure1 : (1 : Assn) ≤ ⌜True ∧ x.IsValidColoring []⌝ := by
        simpa only [mul_one] using Assn.le_pure_mul hp (le_rfl : (1 : Assn) ≤ 1)
      exact le_trans h1 (Assn.mul_le_mul_of_le hpure1 le_rfl)
  have hdrop' : OTri O w p
      (fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (30 : ℤ) * ((0 ↦ x.n) * (1 ↦ 0)))
      (vizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P rdictInitP initRangeP eulerP wrapUpP writeOutP)
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) :=
    hdrop.mono_pre fun ρ ds => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl
  exact (hdrop'.frame (Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))).conseq
    (fun ρ ds => by rw [hlist_enc]; exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
    (fun o _ ds' => Assn.mul_le_mul_of_le le_rfl hcells_nd)

/-- Stage 5 (deterministic suffix `outLen := writeOutP(3 * m + 2, m); return outLen`). -/
private theorem vizingMain_stage5_suffix {mCfg : MainCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {writeOutP : ℕ}
    (hwo : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12))
    (hwo_no : p.NoOracle O writeOutP)
    (x : SimpleGraphInput) (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w) :
    let m := x.es.length
    let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
    let G := EdgeGraph.ofEdgeList x.es hloop
    let Δ := G.maxDeg
    let dictH := mCfg.algSpace x.n m
    let cap := mCfg.dictCap m
    let mx := max x.n m
    let lg := Nat.log 2 (2 * m + mx + 4)
    OTriP O w p
      (fun ρ _ =>
        ⨆ r0, ⨆ r1, ⨆ col₂,
          ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ∧
            col₂.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col₂)⌝ *
          $ ((17 * m + 30 : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₂)
      (Stmt.seq (.call 11 writeOutP [.bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2), .reg 2])
        (.ret (.reg 11)))
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) 0 := by
  intro m hloop G Δ dictH cap mx lg
  have hwoO := hwo.toOracle hwo_no
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have halg_lt : mCfg.algSpace x.n m + 2 < 2 ^ w := by unfold MainCfg.totalSpace at htot_lt; omega
  have h3m2_lt : 3 * m + 2 < 2 ^ w := by unfold MainCfg.algSpace at halg_lt; omega
  have h1w : 1 < 2 ^ w := by unfold MainCfg.algSpace at halg_lt; omega
  have henc_split : Assn.list 0 x.enc =
      (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) := by
    simp only [SimpleGraphInput.enc, encodeGraph_eq, Assn.list, mul_assoc, m, Nat.zero_add]
  have hsplit : Assn.list 0 x.enc =
      Assn.list 0 (x.enc.take m) * Assn.list m (x.enc.drop m) :=
    list_encodeGraph_split_output x.n x.es
  have htake_len : (x.enc.take m).length = m := by
    rw [List.length_take, SimpleGraphInput.enc, length_encodeGraph]; omega
  refine OTriP.of_otri (OTri.exists_pre fun r0 => OTri.exists_pre fun r1 =>
    OTri.exists_pre fun col₂ => OTri.of_oracle fun ds₂ => ?_)
  refine (OTri.pure_pre
    (φ := col₂.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col₂))
    (P := fun ρ ds => ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ∧
      ds = ds₂⌝ * $ ((17 * m + 30 : ℕ) : ℤ) *
      ((Assn.list 0 x.enc * Assn.list (3 * m + 2) col₂) *
        (Assn.list (2 * m + 2) (List.range m) *
          Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
          Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
          Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
          Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0))))
    fun ⟨hcol₂_len, hfull⟩ => ?_).mono_pre fun ρ ds => by
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun ⟨hρ, hrest⟩ => ?_
      subst hds
      refine Assn.le_pure_mul hrest (Assn.le_pure_mul ⟨hρ, rfl⟩ ?_)
      dsimp only [mainHeap, m]; rw [henc_split]; exact le_of_eq (by ac_rfl)
  set F_suf : Assn :=
    Assn.list (2 * m + 2) (List.range m) *
    Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
    Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
    Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
    Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0)
  have hF_nd : F_suf.NoDebt :=
    noDebt_mul_main (noDebt_mul_main (noDebt_mul_main
      (noDebt_mul_main (Assn.noDebt_list _ _) (Assn.noDebt_list _ _))
      (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _)) (Assn.noDebt_list _ _)
  have hose : OSE O w p [] [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ds₂
      ((17 * m + 30 : ℕ) : ℤ)
      [Assn.list 0 x.enc, Assn.list (3 * m + 2) col₂]
      (Stmt.seq (.call 11 writeOutP [.bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2), .reg 2])
        (.ret (.reg 11)))
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) := by
    sep_apply hsplit
    sep_step from (col₂, x.enc.take m)
    sep_run
    · exact isValidColoring_of_fullColoring hcol₂_len hfull
    · unfold MainCfg.algSpace at halg_lt; omega
  have htri : OTri O w p
      (fun ρ ds => ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ∧
        ds = ds₂⌝ * $ ((17 * m + 30 : ℕ) : ℤ) * (Assn.list 0 x.enc * Assn.list (3 * m + 2) col₂))
      (Stmt.seq (.call 11 writeOutP [.bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2), .reg 2])
        (.ret (.reg 11)))
      (fun o _ _ => ⨆ out : List ℕ,
        ⌜o.value = out.length ∧ x.IsValidColoring out⌝ * Assn.list 0 out) :=
    hose.mono_pre fun ρ ds => by simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_rfl
  exact (htri.frame F_suf).conseq
    (fun ρ ds => le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
    (fun o _ ds' => Assn.mul_le_mul_of_le le_rfl hF_nd)

/-! ### Stage 4 (`wrapUpP`) and Stage 3 (`eulerP`) -/

/-- Stage 4 (`r1 := wrapUpP(..., dictH)`): probabilistic call with failure `≤ ((max n 2) ^ (d + 2))⁻¹`. -/
private theorem vizingMain_stage4_wrapUp {mCfg : MainCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {wrapUpP d : ℕ}
    (x : SimpleGraphInput) (hm1 : 1 ≤ x.es.length) (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w)
    (hwrap : OMeetsP O w p wrapUpP
      ((wrapUpOSpec mCfg.wrapCfg (mCfg.dictCap x.es.length) w).withCost fun x _ =>
        wrapUpWhpBudget mCfg.wrapCfg d x.n x.es.length)
      (fun x _ _ =>
        if ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
            wrapUpProgThreshold x.n then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)) :
    let m := x.es.length
    let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
    let G := EdgeGraph.ofEdgeList x.es hloop
    let Δ := G.maxDeg
    let dictH := mCfg.algSpace x.n m
    let cap := mCfg.dictCap m
    let mx := max x.n m
    let lg := Nat.log 2 (2 * m + mx + 4)
    let B_suf := 17 * m + 30
    let B_wrap := wrapUpWhpBudget mCfg.wrapCfg d x.n m + 45
    OTriP O w p
      (fun ρ ds =>
        ⨆ r0, ⨆ col₁,
          ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0] ∧
            dictCleanInv dictH cap ds ∧ col₁.length = m ∧
            G.IsPartialColoring (Δ + 1) (colOfList m col₁) ∧
            (G.uncolored (colOfList m col₁)).card ≤ ceilDiv m Δ ∧
            (Δ ≤ 2 → (G.uncolored (colOfList m col₁)).card = 0)⌝ *
          $ ((B_wrap + B_suf : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁)
      (.call 10 wrapUpP (mainWrapExprs mCfg.vertArrays))
      (fun o ρ _ =>
        ⨆ r0, ⨆ r1, ⨆ col₂,
          ⌜o = .normal ∧
            ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ∧
            col₂.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col₂)⌝ *
          $ (B_suf : ℤ) * mainHeap mCfg x (List.range m) col₂)
      (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  intro m hloop G Δ dictH cap mx lg B_suf B_wrap
  have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
  have hsimp : G.IsSimple := EdgeGraph.isSimple_ofSimpleGraph x.hes
  have hΔm : Δ ≤ m := simple_maxDeg_le_card
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have halg_lt : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolCap m + 2 < 2 ^ w := by
    unfold MainCfg.totalSpace MainCfg.algSpace at htot_lt; omega
  have hwb_wrap : mCfg.wrapCfg.wordBound x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hwb
  have hvA_le : mCfg.vertArrays ≤ mCfg.vertArrays * x.n := Nat.le_mul_of_pos_right _ (by omega)
  have hL_wrap_le : mCfg.wrapCfg.edgeScratchSize m ≤ mCfg.poolCap m :=
    mCfg.wrapEdgeScratch_le_poolCap m
  have hCap_wrap : 16 * m + mCfg.wrapCfg.dictCapConst ≤ cap := by
    dsimp only [cap, MainCfg.dictCap, MainCfg.dictCapConst, MainCfg.wrapCfg, WrapUpCfg.dictCapConst,
      ExtendToGenCfg.toExtendToCfg]
    omega
  refine OTriP.exists_pre fun r0 => OTriP.exists_pre fun col₁ => OTriP.of_oracle fun ds₁ => ?_
  refine (OTriP.pure_pre
    (φ := dictCleanInv dictH cap ds₁ ∧ col₁.length = m ∧
      G.IsPartialColoring (Δ + 1) (colOfList m col₁) ∧
      (G.uncolored (colOfList m col₁)).card ≤ ceilDiv m Δ ∧
      (Δ ≤ 2 → (G.uncolored (colOfList m col₁)).card = 0))
    (P := fun ρ ds =>
      ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0] ∧ ds = ds₁⌝ *
      $ ((B_wrap + B_suf : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁)
    fun ⟨hDs₁, hcol₁_len, hpart₁, hcard₁, hle2₁⟩ => ?_).mono_pre fun ρ ds => by
      simp only [mul_assoc]
      refine Assn.pure_mul_le.mpr fun hds => Assn.pure_mul_le.mpr fun ⟨hρ, hrest⟩ => ?_
      subst hds
      exact Assn.le_pure_mul hrest (Assn.le_pure_mul ⟨hρ, rfl⟩ le_rfl)
  set ρ_e := argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0]
  set xW : WrapUpInput := ⟨x.n, x.es, hloop, col₁⟩
  set wArgs := [2, x.n, m, 2 * m + 2, Δ, 3 * m + 2,
    4 * m + 2 * x.n + 3, 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n, dictH]
  set F_w : Assn := (0 ↦ x.n) * (1 ↦ m) *
    Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
    Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
    Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.wrapCfg.edgeScratchSize m)
      (List.replicate (mCfg.poolCap m - mCfg.wrapCfg.edgeScratchSize m) 0)
  have hpool_w := list_replicate_split_le_eq (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) hL_wrap_le
  have hΔ3_imp : wrapUpProgThreshold x.n < (G.uncolored (colOfList m col₁)).card → 3 ≤ Δ := by
    intro hgt; have hpos := wrapUpProgThreshold_pos x.n
    by_contra hlt3; have := hle2₁ (by omega); omega
  have hw_pre : $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) *
      mainHeap mCfg x (List.range m) col₁ ≤
      ((wrapUpOSpec mCfg.wrapCfg cap w).withCost fun x _ =>
        wrapUpWhpBudget mCfg.wrapCfg d x.n x.es.length).pre xW wArgs ds₁ * F_w := by
    dsimp only [OSpec.withCost, wrapUpOSpec, mainHeap]
    rw [hpool_w]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of 2 (Assn.le_iSup_of (2 * m + 2) (Assn.le_iSup_of (3 * m + 2)
        (Assn.le_iSup_of (4 * m + 2 * x.n + 3)
          (Assn.le_iSup_of (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
            (Assn.le_iSup_of dictH le_rfl))))))
      le_rfl) le_rfl)
    have hpure : wArgs = [2, xW.n, xW.es.length, 2 * m + 2,
        (EdgeGraph.ofEdgeList xW.es xW.hloop).maxDeg, 3 * m + 2,
        4 * m + 2 * x.n + 3, 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n, dictH] ∧
        dictCleanInv dictH cap ds₁ ∧ 16 * m + mCfg.wrapCfg.dictCapConst ≤ cap ∧
        G.IsSimple ∧ col₁.length = m ∧ G.IsPartialColoring (Δ + 1) (colOfList m col₁) ∧
        (G.uncolored (colOfList m col₁)).card ≤ ceilDiv m Δ ∧
        (wrapUpProgThreshold x.n < (G.uncolored (colOfList m col₁)).card → 3 ≤ Δ) ∧
        mCfg.wrapCfg.wordBound x.n m < 2 ^ w :=
      ⟨rfl, hDs₁, hCap_wrap, hsimp, hcol₁_len, hpart₁, hcard₁, hΔ3_imp, hwb_wrap⟩
    calc $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) * _
        = (Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list (2 * m + 2) (List.range m) *
            Assn.list (3 * m + 2) col₁ *
            Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
            Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
              (List.replicate (mCfg.wrapCfg.edgeScratchSize m) 0)) *
          $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) * F_w := by
            dsimp only [F_w, m]; ac_rfl
      _ ≤ (⌜_⌝ * Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list (2 * m + 2) (List.range m) *
            Assn.list (3 * m + 2) col₁ *
            Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
            Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
              (List.replicate (mCfg.wrapCfg.edgeScratchSize m) 0)) *
          $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) * F_w := by
            refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl
            simp only [mul_assoc, MainCfg.vertArrays]
            exact Assn.le_pure_mul hpure le_rfl
  have hev_w : EvalsArgsO O.isPriv w ρ_e
      (((wrapUpOSpec mCfg.wrapCfg cap w).withCost fun x _ =>
        wrapUpWhpBudget mCfg.wrapCfg d x.n x.es.length).pre xW wArgs ds₁ * F_w)
      (mainWrapExprs mCfg.vertArrays) wArgs := by
    refine EvalsArgsO.cons (EvalsToO.const (by omega))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_e, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_e, argRegs]))
      (EvalsArgsO.cons
        (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        (((EvalsToO.reg_eq (v := Δ + 1) (by simp [ρ_e, argRegs])).sub
          (EvalsToO.const (by omega)) (by omega)).congr_val (by omega))
      (EvalsArgsO.cons
        (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        ((((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega))
          (by omega)).add (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        (((((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega))
          (by omega)).add (EvalsToO.const (by omega)) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_e, argRegs])) (by omega))
          (by omega))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_e, argRegs]))
        EvalsArgsO.nil))))))))
  have hcall_w := OTriP.call (r := 10) (c := ((B_suf + 45 : ℕ) : ℤ)) hwrap hev_w
  have hδ_le : (if (G.uncolored (colOfList m col₁)).card ≤ wrapUpProgThreshold x.n then (0 : ℝ≥0∞)
      else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) ≤ (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    split_ifs
    · exact zero_le
    · exact le_rfl
  refine hcall_w.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) hδ_le
  · have hcred_split : ($ ((B_wrap + B_suf : ℕ) : ℤ) : Assn) =
        $ ((B_suf + 45 : ℕ) : ℤ) * $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) := by
      rw [Assn.credits_mul_credits]; congr 1; dsimp only [B_wrap]; omega
    rw [hcred_split]
    calc ⌜ρ = ρ_e ∧ ds = ds₁⌝ * ($ ((B_suf + 45 : ℕ) : ℤ) *
          $ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ)) * mainHeap mCfg x (List.range m) col₁
        = ⌜ρ = ρ_e ∧ ds = ds₁⌝ * $ ((B_suf + 45 : ℕ) : ℤ) *
          ($ ((wrapUpWhpBudget mCfg.wrapCfg d x.n m : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁) := by ac_rfl
      _ ≤ ⌜ρ = ρ_e ∧ ds = ds₁⌝ * $ ((B_suf + 45 : ℕ) : ℤ) * _ :=
          Assn.mul_le_mul_of_le le_rfl hw_pre
      _ ≤ _ := Assn.le_mul_gc _
  · refine iSup_le fun r1 => ?_
    dsimp only [OSpec.withCost, wrapUpOSpec]
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun eP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun sP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun cP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun vScrP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun eScrP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun dictH' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun col₂ => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
    rw [mul_left_comm ($ _)]
    refine Assn.pure_mul_le.mpr fun ⟨hwA, _, _, hcol₂_len, hfull₂⟩ => ?_
    have hptrs : eP' = 2 ∧ sP' = 2 * m + 2 ∧ cP' = 3 * m + 2 ∧
        vScrP' = 4 * m + 2 * x.n + 3 ∧ eScrP' = 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n := by
      simp only [wArgs, xW, List.cons.injEq] at hwA
      exact ⟨hwA.1.symm, hwA.2.2.2.1.symm, hwA.2.2.2.2.2.1.symm,
        hwA.2.2.2.2.2.2.1.symm, hwA.2.2.2.2.2.2.2.1.symm⟩
    rcases hptrs with ⟨h1, h2, h3, h4, h5⟩
    rw [h1, h2, h3, h4, h5]
    have hupd : Function.update ρ_e 10 r1 =
        argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] := by
      funext r
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
        simp [ρ_e, argRegs, Function.update]
    have hsz : argsSize (mainWrapExprs mCfg.vertArrays) + 1 ≤ 45 := by
      dsimp only [mainWrapExprs, argsSize, Expr.size]; omega
    have hcred_gc : ($ (((B_suf + 45 : ℕ) : ℤ) - (argsSize (mainWrapExprs mCfg.vertArrays) + 1)) : Assn) ≤
        $ (B_suf : ℤ) * Assn.gc := by
      rw [show (((B_suf + 45 : ℕ) : ℤ) - (argsSize (mainWrapExprs mCfg.vertArrays) + 1)) =
          (B_suf : ℤ) + ((45 - (argsSize (mainWrapExprs mCfg.vertArrays) + 1) : ℕ) : ℤ) by omega,
        Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    have hrejoin : Assn.list 2 (edgeCells (toNatEdges x.es)) *
        (Assn.list (2 * m + 2) (List.range m) * (Assn.list (3 * m + 2) col₂ *
          (Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.wrapCfg.vertScratchSize x.n) 0) *
            (Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
              (List.replicate (mCfg.wrapCfg.edgeScratchSize m) 0) * F_w)))) =
        mainHeap mCfg x (List.range m) col₂ := by
      dsimp only [mainHeap, F_w]
      rw [hpool_w]
      dsimp only [WrapUpCfg.vertScratchSize, MainCfg.vertArrays, m]
      ac_rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of r0
      (Assn.le_iSup_of r1 (Assn.le_iSup_of col₂ le_rfl))) le_rfl)
    dsimp only [xW] at hrejoin ⊢
    rw [hrejoin]
    have hpost_w : o = .normal ∧
        ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, r1, 0] ∧
        col₂.length = m ∧ G.IsFullColoring (Δ + 1) (colOfList m col₂) :=
      ⟨ho, hρ.trans hupd, hcol₂_len, hfull₂⟩
    calc $ (((B_suf + 45 : ℕ) : ℤ) - (argsSize (mainWrapExprs mCfg.vertArrays) + 1)) *
          mainHeap mCfg x (List.range m) col₂
        ≤ ($ (B_suf : ℤ) * Assn.gc) * mainHeap mCfg x (List.range m) col₂ :=
          Assn.mul_le_mul_of_le hcred_gc le_rfl
      _ = ($ (B_suf : ℤ) * mainHeap mCfg x (List.range m) col₂) * Assn.gc := by ac_rfl
      _ ≤ (⌜_⌝ * ($ (B_suf : ℤ) * mainHeap mCfg x (List.range m) col₂)) * Assn.gc :=
          Assn.mul_le_mul_of_le (Assn.le_pure_mul hpost_w le_rfl) le_rfl

/-- Stage 3 (`kCol := eulerP(..., dictH)`): probabilistic call with failure `≤ ((max n 2) ^ (d + 2))⁻¹`. -/
private theorem vizingMain_stage3_euler {mCfg : MainCfg}
    {O : Oracle DS9.DictState} {w : ℕ} {p : Program} {eulerP d : ℕ}
    (x : SimpleGraphInput) (ds₁ : DS9.DictState)
    (hm1 : 1 ≤ x.es.length)
    (hDs : dictCleanInv (mCfg.algSpace x.n x.es.length) (mCfg.dictCap x.es.length) ds₁)
    (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w)
    (heuler : OMeetsP O w p eulerP
      ((eulerTopOSpec mCfg.extCfg.toExtendToCfg (mCfg.dictCap x.es.length) w).withCost fun x _ =>
        eulerWhpConst mCfg.extCfg.toExtendToCfg d * (x.es.length * Nat.log 2 (max x.n 2) + 1))
      (fun x _ _ =>
        if (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg ≤ 2 then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)) :
    let m := x.es.length
    let hloop := EdgeGraph.isLoopless_of_isEdgeList x.hes
    let G := EdgeGraph.ofEdgeList x.es hloop
    let Δ := G.maxDeg
    let eCfg := mCfg.extCfg.toExtendToCfg
    let dictH := mCfg.algSpace x.n m
    let cap := mCfg.dictCap m
    let mx := max x.n m
    let lg := Nat.log 2 (2 * m + mx + 4)
    let B_suf := 17 * m + 30
    let B_wrap := wrapUpWhpBudget mCfg.wrapCfg d x.n m + 45
    let B_eul := eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) + 65
    OTriP O w p
      (fun ρ ds =>
        ⨆ r0 : ℕ,
          ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧ ds = ds₁⌝ *
          $ ((B_eul + (B_wrap + B_suf + 1) : ℕ) : ℤ) *
          mainHeap mCfg x (List.range m) (List.replicate m 0))
      (.call 9 eulerP (mainEulerExprs mCfg.vertArrays))
      (fun o ρ ds =>
        ⨆ r0, ⨆ col₁,
          ⌜o = .normal ∧
            ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0] ∧
            dictCleanInv dictH cap ds ∧ col₁.length = m ∧
            G.IsPartialColoring (Δ + 1) (colOfList m col₁) ∧
            (G.uncolored (colOfList m col₁)).card ≤ ceilDiv m Δ ∧
            (Δ ≤ 2 → (G.uncolored (colOfList m col₁)).card = 0)⌝ *
          $ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁)
      (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
  intro m hloop G Δ eCfg dictH cap mx lg B_suf B_wrap B_eul
  have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
  have hsimp : G.IsSimple := EdgeGraph.isSimple_ofSimpleGraph x.hes
  have hΔm : Δ ≤ m := simple_maxDeg_le_card
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have halg_lt : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolCap m + 2 < 2 ^ w := by
    unfold MainCfg.totalSpace MainCfg.algSpace at htot_lt; omega
  have hwb_eul : eulerWordBound eCfg x.n m < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hwb
  have hvA_le : mCfg.vertArrays ≤ mCfg.vertArrays * x.n := Nat.le_mul_of_pos_right _ (by omega)
  set L_eul := eulerPoolSize (eulerPoolB eCfg) (eulerPoolC0 eCfg) m (eulerExactDepth Δ)
  have hL_eul_le : L_eul ≤ mCfg.poolCap m :=
    le_trans (eulerPoolSize_linear_le (le_trans (eulerExactDepth_le_self_main Δ) hΔm))
      (mCfg.eulerPool_le_poolCap m)
  have hvScr_eul_le : eCfg.vertScratchSize x.n ≤ mCfg.vertArrays * x.n :=
    Nat.mul_le_mul_right x.n (le_max_left _ _)
  have hCap_eul : 16 * m + eCfg.dictCapConst ≤ cap := by
    dsimp only [cap, MainCfg.dictCap, MainCfg.dictCapConst, eCfg]
    omega
  refine OTriP.exists_pre fun r0 => ?_
  set ρ_i := argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0]
  set xT : EulerTopInput := ⟨x.n, x.es, hloop⟩
  set eArgs := [2 * m + 1, 2, x.n, m, 2 * m + 2, m, 3 * m + 2, 4 * m + 2,
    4 * m + x.n + 3, 4 * m + 2 * x.n + 3, 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n, dictH]
  set F_e : Assn := (0 ↦ x.n) * (1 ↦ m) *
    Assn.list (4 * m + 2 * x.n + 3 + eCfg.vertScratchSize x.n)
      (List.replicate (mCfg.vertArrays * x.n - eCfg.vertScratchSize x.n) 0) *
    Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + L_eul)
      (List.replicate (mCfg.poolCap m - L_eul) 0)
  have hvScr_split := list_replicate_split_le_eq (4 * m + 2 * x.n + 3) hvScr_eul_le
  have hpool_e := list_replicate_split_le_eq (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) hL_eul_le
  have he_pre : $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) *
      mainHeap mCfg x (List.range m) (List.replicate m 0) ≤
      ((eulerTopOSpec eCfg cap w).withCost fun x _ =>
        eulerWhpConst eCfg d * (x.es.length * Nat.log 2 (max x.n 2) + 1)).pre xT eArgs ds₁ * F_e := by
    dsimp only [OSpec.withCost, eulerTopOSpec, mainHeap]
    rw [hvScr_split, hpool_e]
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le
      (Assn.le_iSup_of 2 (Assn.le_iSup_of (2 * m + 2) (Assn.le_iSup_of (3 * m + 2)
        (Assn.le_iSup_of (4 * m + 2) (Assn.le_iSup_of (4 * m + x.n + 3)
          (Assn.le_iSup_of (4 * m + 2 * x.n + 3)
            (Assn.le_iSup_of (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
              (Assn.le_iSup_of dictH le_rfl))))))))
      le_rfl) le_rfl)
    have hpure : eArgs = [2 * m + 1, 2, x.n, m, 2 * m + 2, m, 3 * m + 2, 4 * m + 2,
        4 * m + x.n + 3, 4 * m + 2 * x.n + 3, 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n, dictH] ∧
        dictCleanInv dictH cap ds₁ ∧ 16 * m + eCfg.dictCapConst ≤ cap ∧
        G.IsSimple ∧ eulerWordBound eCfg x.n m < 2 ^ w :=
      ⟨rfl, hDs, hCap_eul, hsimp, hwb_eul⟩
    calc $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * _
        = (Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list (2 * m + 2) (List.range m) *
            Assn.list (3 * m + 2) (List.replicate m 0) *
            Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
            Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
            Assn.list (4 * m + 2 * x.n + 3) (List.replicate (eCfg.vertScratchSize x.n) 0) *
            Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate L_eul 0)) *
          $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * F_e := by
            dsimp only [F_e]; ac_rfl
      _ ≤ (⌜_⌝ * Assn.list 2 (edgeCells (toNatEdges x.es)) * Assn.list (2 * m + 2) (List.range m) *
            Assn.list (3 * m + 2) (List.replicate m 0) *
            Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
            Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
            Assn.list (4 * m + 2 * x.n + 3) (List.replicate (eCfg.vertScratchSize x.n) 0) *
            Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate L_eul 0)) *
          $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * F_e := by
            refine Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le ?_ le_rfl) le_rfl
            simp only [mul_assoc]
            exact Assn.le_pure_mul hpure le_rfl
  have hev_e : EvalsArgsO O.isPriv w ρ_i
      (((eulerTopOSpec eCfg cap w).withCost fun x _ =>
        eulerWhpConst eCfg d * (x.es.length * Nat.log 2 (max x.n 2) + 1)).pre xT eArgs ds₁ * F_e)
      (mainEulerExprs mCfg.vertArrays) eArgs := by
    refine EvalsArgsO.cons
      (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
        (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons (EvalsToO.const (by omega))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_i, argRegs]))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_i, argRegs]))
      (EvalsArgsO.cons
        (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_i, argRegs]))
      (EvalsArgsO.cons
        (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        (((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        ((((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        ((((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega))
          (by omega)).add (EvalsToO.const (by omega)) (by omega))
      (EvalsArgsO.cons
        (((((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega))
          (by omega)).add (EvalsToO.const (by omega)) (by omega)).add
          ((EvalsToO.const (by omega)).mul (EvalsToO.reg_eq (by simp [ρ_i, argRegs])) (by omega))
          (by omega))
      (EvalsArgsO.cons (EvalsToO.reg_eq (by simp [ρ_i, argRegs]))
        EvalsArgsO.nil)))))))))))
  have hcall_e := OTriP.call (r := 9) (c := ((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ)) heuler hev_e
  have hδ_le : (if Δ ≤ 2 then (0 : ℝ≥0∞) else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) ≤
      (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ := by
    split_ifs
    · exact zero_le
    · exact le_rfl
  refine hcall_e.conseq (fun ρ ds => ?_) (fun o ρ ds => ?_) hδ_le
  · have hcred_split : ($ ((B_eul + (B_wrap + B_suf + 1) : ℕ) : ℤ) : Assn) =
        $ ((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) *
        $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) := by
      rw [Assn.credits_mul_credits]; congr 1; dsimp only [B_eul]; omega
    rw [hcred_split]
    calc ⌜ρ = ρ_i ∧ ds = ds₁⌝ * ($ ((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) *
          $ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ)) * _
        = ⌜ρ = ρ_i ∧ ds = ds₁⌝ * $ ((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) *
          ($ ((eulerWhpConst eCfg d * (m * Nat.log 2 (max x.n 2) + 1) : ℕ) : ℤ) * _) := by ac_rfl
      _ ≤ ⌜ρ = ρ_i ∧ ds = ds₁⌝ * $ ((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) * _ :=
          Assn.mul_le_mul_of_le le_rfl he_pre
      _ ≤ _ := Assn.le_mul_gc _
  · refine iSup_le fun kCol => ?_
    dsimp only [OSpec.withCost, eulerTopOSpec]
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun eP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun sP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun cP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun headP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun degP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun vScrP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun poolP' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun dictH' => ?_
    rw [Assn.iSup_mul, Assn.mul_iSup]; refine iSup_le fun col₁ => ?_
    simp only [mul_assoc]
    refine Assn.pure_mul_le.mpr fun ⟨ho, hρ⟩ => ?_
    rw [mul_left_comm ($ _)]
    refine Assn.pure_mul_le.mpr fun ⟨heA, hkCol, hDs', hcol₁_len, hpart₁, hcard₁, hle2₁⟩ => ?_
    have hptrs : eP' = 2 ∧ sP' = 2 * m + 2 ∧ cP' = 3 * m + 2 ∧ headP' = 4 * m + 2 ∧
        degP' = 4 * m + x.n + 3 ∧ vScrP' = 4 * m + 2 * x.n + 3 ∧
        poolP' = 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n ∧ dictH' = dictH := by
      simp only [eArgs, xT, List.cons.injEq, and_true] at heA
      exact ⟨heA.2.1.symm, heA.2.2.2.2.1.symm, heA.2.2.2.2.2.2.1.symm,
        heA.2.2.2.2.2.2.2.1.symm, heA.2.2.2.2.2.2.2.2.1.symm,
        heA.2.2.2.2.2.2.2.2.2.1.symm, heA.2.2.2.2.2.2.2.2.2.2.1.symm,
        heA.2.2.2.2.2.2.2.2.2.2.2.symm⟩
    rcases hptrs with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rw [h1, h2, h3, h4, h5, h6, h7]
    rw [h8] at hDs'
    have hkCol' : kCol = Δ + 1 := hkCol
    subst hkCol'
    have hupd : Function.update ρ_i 9 (Δ + 1) =
        argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0] := by
      funext r
      rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;>
        simp [ρ_i, argRegs, Function.update]
    have hsz : argsSize (mainEulerExprs mCfg.vertArrays) + 1 ≤ 65 := by
      dsimp only [mainEulerExprs, argsSize, Expr.size]; omega
    have hcred_gc : ($ (((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) -
        (argsSize (mainEulerExprs mCfg.vertArrays) + 1)) : Assn) ≤
        $ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * Assn.gc := by
      rw [show (((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) -
          (argsSize (mainEulerExprs mCfg.vertArrays) + 1)) =
          ((B_wrap + B_suf + 1 : ℕ) : ℤ) +
          ((65 - (argsSize (mainEulerExprs mCfg.vertArrays) + 1) : ℕ) : ℤ) by omega,
        Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    have hrejoin : Assn.list 2 (edgeCells (toNatEdges x.es)) *
        (Assn.list (2 * m + 2) (List.range m) * (Assn.list (3 * m + 2) col₁ *
          (Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
            (Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
              (Assn.list (4 * m + 2 * x.n + 3) (List.replicate (eCfg.vertScratchSize x.n) 0) *
                (Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n)
                  (List.replicate L_eul 0) * F_e)))))) =
        mainHeap mCfg x (List.range m) col₁ := by
      dsimp only [mainHeap, F_e]; rw [hvScr_split, hpool_e]; dsimp only [m]; ac_rfl
    refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of r0
      (Assn.le_iSup_of col₁ le_rfl)) le_rfl)
    dsimp only [xT] at hrejoin ⊢
    rw [hrejoin]
    have hpost_e : o = .normal ∧
        ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, Δ + 1, 0, 0] ∧
        dictCleanInv dictH cap ds ∧ col₁.length = m ∧
        G.IsPartialColoring (Δ + 1) (colOfList m col₁) ∧
        (G.uncolored (colOfList m col₁)).card ≤ ceilDiv m Δ ∧
        (Δ ≤ 2 → (G.uncolored (colOfList m col₁)).card = 0) :=
      ⟨ho, hρ.trans hupd, hDs', hcol₁_len, hpart₁, hcard₁, hle2₁⟩
    calc $ (((B_wrap + B_suf + 1 + 65 : ℕ) : ℤ) - (argsSize (mainEulerExprs mCfg.vertArrays) + 1)) *
          mainHeap mCfg x (List.range m) col₁
        ≤ ($ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * Assn.gc) * mainHeap mCfg x (List.range m) col₁ :=
          Assn.mul_le_mul_of_le hcred_gc le_rfl
      _ = ($ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁) * Assn.gc := by ac_rfl
      _ ≤ (⌜_⌝ * ($ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁)) * Assn.gc :=
          Assn.mul_le_mul_of_le (Assn.le_pure_mul hpost_e le_rfl) le_rfl

/-! ### Stage 1–2 deterministic prefix: read header, open dictionary once, initialize `sub` -/

/-- The deterministic prefix of `vizingMainProg` before `eulerP`: reads `n, m`, skips the `m = 0`
branch, computes `(dictH, cap, mx, lg)`, opens the single shared dictionary via
`rdictInit(dictH, cap, w / 2)`, and initializes `sub[0..m-1] := 0..m-1` via `initRangeP`. -/
private def mainPrefixStmt (vArrays pSlope pConst capConst kMin cProg
    log2P rdictInitP initRangeP : ℕ) : Stmt :=
  Stmt.seq (.assign 1 (.load (.const 0)))
  (Stmt.seq (.assign 2 (.load (.const 1)))
  (Stmt.seq (.cond (.bin .eq (.reg 2) (.const 0)) (.ret (.const 0)) .nop)
  (Stmt.seq (.assign 3
    (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add
      (.bin .mul (.const 4) (.reg 2)) (.bin .mul (.const 2) (.reg 1))) (.const 3))
      (.bin .mul (.const vArrays) (.reg 1))) (.bin .mul (.const pSlope) (.reg 2))) (.const pConst)))
  (Stmt.seq (.assign 4 (.bin .add (.bin .mul (.const 16) (.reg 2)) (.const capConst)))
  (Stmt.seq (.cond (.bin .lt (.reg 4) (.const kMin)) (.assign 4 (.const kMin)) .nop)
  (Stmt.seq (.assign 5 (.reg 1))
  (Stmt.seq (.cond (.bin .lt (.reg 5) (.reg 2)) (.assign 5 (.reg 2)) .nop)
  (Stmt.seq (.call 6 log2P [.bin .add (.bin .add (.bin .mul (.const 2) (.reg 2)) (.reg 5)) (.const 4)])
  (Stmt.seq (.call 7 rdictInitP [.reg 3, .reg 4,
    .bin .div (.bin .add (.bin .add (.reg 6) (.const 1)) (.const cProg)) (.const 2)])
  (.call 8 initRangeP [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2), .reg 2]))))))))))

/-- Reassociating `mainPrefixStmt ;; tail` into the right-associated body of `vizingMainProg`. -/
private theorem otriP_vizingMain_of_prefix {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {vArrays pSlope pConst capConst kMin cProg
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP : ℕ}
    {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
    (h : OTriP O w p P
      (.seq (mainPrefixStmt vArrays pSlope pConst capConst kMin cProg log2P rdictInitP initRangeP)
        (Stmt.seq (.call 9 eulerP (mainEulerExprs vArrays))
          (Stmt.seq (.call 10 wrapUpP (mainWrapExprs vArrays))
            (Stmt.seq (.call 11 writeOutP [.bin .add (.bin .mul (.const 3) (.reg 2)) (.const 2), .reg 2])
              (.ret (.reg 11)))))) Q δ) :
    OTriP O w p P
      (vizingMainProg vArrays pSlope pConst capConst kMin cProg
        log2P rdictInitP initRangeP eulerP wrapUpP writeOutP) Q δ := by
  unfold vizingMainProg mainPrefixStmt mainEulerExprs mainWrapExprs at *
  have h1 := otriP_of_seq_left h
  refine otriP_seq_right1 h1
where
  otriP_seq_right1 {a b c d e f g h i j k rest : Stmt}
      {P : Regs → σ → Assn} {Q : Outcome → Regs → σ → Assn} {δ : ENNReal}
      (H : OTriP O w p P
        (.seq a (.seq (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g (.seq h (.seq i (.seq j k))))))))) rest)) Q δ) :
      OTriP O w p P
        (.seq a (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g (.seq h (.seq i (.seq j (.seq k rest))))))))))) Q δ := by
    intro st ds h0 hf cr hpre hd hin hok hw
    refine le_trans (measure_mono (t := {ω | ¬ OEndsOk O w p ω
      (.seq a (.seq (.seq b (.seq c (.seq d (.seq e (.seq f (.seq g (.seq h (.seq i (.seq j k))))))))) rest))
      Q st ds hf cr}) ?_) (H st ds h0 hf cr hpre hd hin hok hw)
    intro ω hnot ⟨o, st', ds', steps, h', c', hrun, hq, hd', hin', hok', hcr⟩
    have hstep : ∀ {s₁ s₂ s₃ : Stmt} {st₀ st₁ : State} {ds₀ ds₁ : σ} {o₁ : Outcome} {k₁ : ℕ},
        RunsO O w p ω (.seq s₁ (.seq (.seq s₂ s₃) rest)) st₀ ds₀ o₁ st₁ ds₁ k₁ →
        ∃ k₂ ≤ k₁, RunsO O w p ω (.seq s₁ (.seq s₂ (.seq s₃ rest))) st₀ ds₀ o₁ st₁ ds₁ k₂ := by
      intro s₁ s₂ s₃ st₀ st₁ ds₀ ds₁ o₁ k₁ hr
      rcases runsO_seq_iff.mp hr with ⟨v, c1, h1, rfl, rfl⟩ | ⟨stm, dsm, c1, c23, h1, h23, rfl⟩
      · exact ⟨c1 + 1, le_rfl, runsO_seq_iff.mpr (Or.inl ⟨v, c1, h1, rfl, rfl⟩)⟩
      · obtain ⟨c23', hle, h23'⟩ := runsO_seq_assoc_le h23
        exact ⟨c1 + c23' + 1, by omega, runsO_seq_iff.mpr (Or.inr ⟨stm, dsm, c1, c23', h1, h23', rfl⟩)⟩
    -- Peel down all 9 remaining `.seq` layers via `runsO_seq_assoc_le`.
    obtain ⟨k1, h1, r1⟩ := hstep hrun
    rcases runsO_seq_iff.mp r1 with ⟨v, c1, h1a, rfl, rfl⟩ | ⟨st1, ds1, c1, ct1, h1a, ht1, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + 1, h', c',
        runsO_seq_iff.mpr (Or.inl ⟨v, c1, h1a, rfl, rfl⟩), hq, hd', hin', hok', by omega⟩
    obtain ⟨k2, h2, r2⟩ := hstep ht1
    rcases runsO_seq_iff.mp r2 with ⟨v, c2, h2a, rfl, rfl⟩ | ⟨st2, ds2, c2, ct2, h2a, ht2, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + 1) + 1, h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, c2 + 1, h1a,
          runsO_seq_iff.mpr (Or.inl ⟨v, c2, h2a, rfl, rfl⟩), rfl⟩), hq, hd', hin', hok', by omega⟩
    obtain ⟨k3, h3, r3⟩ := hstep ht2
    rcases runsO_seq_iff.mp r3 with ⟨v, c3, h3a, rfl, rfl⟩ | ⟨st3, ds3, c3, ct3, h3a, ht3, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + (c3 + 1) + 1) + 1, h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inl ⟨v, c3, h3a, rfl, rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k4, h4, r4⟩ := hstep ht3
    rcases runsO_seq_iff.mp r4 with ⟨v, c4, h4a, rfl, rfl⟩ | ⟨st4, ds4, c4, ct4, h4a, ht4, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + (c3 + (c4 + 1) + 1) + 1) + 1, h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
              runsO_seq_iff.mpr (Or.inl ⟨v, c4, h4a, rfl, rfl⟩), rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k5, h5, r5⟩ := hstep ht4
    rcases runsO_seq_iff.mp r5 with ⟨v, c5, h5a, rfl, rfl⟩ | ⟨st5, ds5, c5, ct5, h5a, ht5, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + (c3 + (c4 + (c5 + 1) + 1) + 1) + 1) + 1, h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
              runsO_seq_iff.mpr (Or.inr ⟨st4, ds4, c4, _, h4a,
                runsO_seq_iff.mpr (Or.inl ⟨v, c5, h5a, rfl, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k6, h6, r6⟩ := hstep ht5
    rcases runsO_seq_iff.mp r6 with ⟨v, c6, h6a, rfl, rfl⟩ | ⟨st6, ds6, c6, ct6, h6a, ht6, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + (c3 + (c4 + (c5 + (c6 + 1) + 1) + 1) + 1) + 1) + 1, h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
              runsO_seq_iff.mpr (Or.inr ⟨st4, ds4, c4, _, h4a,
                runsO_seq_iff.mpr (Or.inr ⟨st5, ds5, c5, _, h5a,
                  runsO_seq_iff.mpr (Or.inl ⟨v, c6, h6a, rfl, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k7, h7, r7⟩ := hstep ht6
    rcases runsO_seq_iff.mp r7 with ⟨v, c7, h7a, rfl, rfl⟩ | ⟨st7, ds7, c7, ct7, h7a, ht7, rfl⟩
    · exact hnot ⟨.returned v, st', ds', c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + 1) + 1) + 1) + 1) + 1) + 1) + 1,
        h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
              runsO_seq_iff.mpr (Or.inr ⟨st4, ds4, c4, _, h4a,
                runsO_seq_iff.mpr (Or.inr ⟨st5, ds5, c5, _, h5a,
                  runsO_seq_iff.mpr (Or.inr ⟨st6, ds6, c6, _, h6a,
                    runsO_seq_iff.mpr (Or.inl ⟨v, c7, h7a, rfl, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k8, h8, r8⟩ := hstep ht7
    rcases runsO_seq_iff.mp r8 with ⟨v, c8, h8a, rfl, rfl⟩ | ⟨st8, ds8, c8, ct8, h8a, ht8, rfl⟩
    · exact hnot ⟨.returned v, st', ds',
        c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1,
        h', c',
        runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
          runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
            runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
              runsO_seq_iff.mpr (Or.inr ⟨st4, ds4, c4, _, h4a,
                runsO_seq_iff.mpr (Or.inr ⟨st5, ds5, c5, _, h5a,
                  runsO_seq_iff.mpr (Or.inr ⟨st6, ds6, c6, _, h6a,
                    runsO_seq_iff.mpr (Or.inr ⟨st7, ds7, c7, _, h7a,
                      runsO_seq_iff.mpr (Or.inl ⟨v, c8, h8a, rfl, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
        hq, hd', hin', hok', by omega⟩
    obtain ⟨k9, h9, r9⟩ := hstep ht8
    exact hnot ⟨o, st', ds',
      c1 + (c2 + (c3 + (c4 + (c5 + (c6 + (c7 + (c8 + k9 + 1) + 1) + 1) + 1) + 1) + 1) + 1) + 1,
      h', c',
      runsO_seq_iff.mpr (Or.inr ⟨st1, ds1, c1, _, h1a,
        runsO_seq_iff.mpr (Or.inr ⟨st2, ds2, c2, _, h2a,
          runsO_seq_iff.mpr (Or.inr ⟨st3, ds3, c3, _, h3a,
            runsO_seq_iff.mpr (Or.inr ⟨st4, ds4, c4, _, h4a,
              runsO_seq_iff.mpr (Or.inr ⟨st5, ds5, c5, _, h5a,
                runsO_seq_iff.mpr (Or.inr ⟨st6, ds6, c6, _, h6a,
                  runsO_seq_iff.mpr (Or.inr ⟨st7, ds7, c7, _, h7a,
                    runsO_seq_iff.mpr (Or.inr ⟨st8, ds8, c8, _, h8a, r9, rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩), rfl⟩),
      hq, hd', hin', hok', by omega⟩

/-- Deterministic `OTri` for `mainPrefixStmt`: reads header, computes `(dictH, cap, mx, lg)`,
opens the single shared dictionary via `DS9.rdictInit_omeets`, and runs `initRangeP`. -/
private theorem vizingMain_prefix_otri {mCfg : MainCfg}
    {dp : DS9.RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {cProg log2P initRangeP : ℕ}
    (hlog2 : MeetsPriv w p log2P ((log2WordSpec w).withCost fun y _ => log2WordCost y))
    (hlog2_no : p.NoOracle (DS9.rdictOracle w dp isPriv) log2P)
    (hinit : MeetsPriv w p initRangeP ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hinit_no : p.NoOracle (DS9.rdictOracle w dp isPriv) initRangeP)
    (x : SimpleGraphInput) (ds₀ : DS9.DictState) (B_rem : ℕ)
    (hm1 : 1 ≤ x.es.length)
    (hclosed : ds₀ (3, 0) = none)
    (hw_eq : w = linearWordSize cProg x.enc)
    (hwb : mCfg.wordBound x.n x.es.length < 2 ^ w)
    (hdpKMin : dp.kMin = mCfg.dpKMin)
    (hdpMem : dp.memSize (mCfg.dictCap x.es.length) = mCfg.dictMemSize x.es.length)
    (hdpCb : dp.colorBound = none)
    (hdpKb : dp.keyBound = none)
    (hpriv_dict : ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
      a < mCfg.algSpace x.n x.es.length + mCfg.dictMemSize x.es.length → isPriv a = true) :
    let m := x.es.length
    let dictH := mCfg.algSpace x.n m
    let cap := mCfg.dictCap m
    let mx := max x.n m
    let lg := Nat.log 2 (2 * m + mx + 4)
    let B_pre := log2WordCost (2 * m + mx + 4) + initRangeCost m + 160
    OTri (DS9.rdictOracle w dp isPriv) w p
      (fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ *
        $ ((B_pre + B_rem : ℕ) : ℤ) *
        mainHeap mCfg x (List.replicate m 0) (List.replicate m 0))
      (mainPrefixStmt mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P dp.fInit initRangeP)
      (fun o ρ ds => ⨆ r0 : ℕ,
        ⌜o = .normal ∧
          ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧
          ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
        $ (B_rem : ℤ) * mainHeap mCfg x (List.range m) (List.replicate m 0)) := by
  intro m dictH cap mx lg B_pre
  set O := DS9.rdictOracle w dp isPriv
  have hlog2O := hlog2.toOracle hlog2_no
  have hinitO := hinit.toOracle hinit_no
  have hrinitO := DS9.rdictInit_omeets (w := w) (dp := dp) (p := p) isPriv
  have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
  have h4096 : 4096 < 2 ^ w :=
    lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) hwb
  have halg_lt : dictH + 2 < 2 ^ w := by
    dsimp only [dictH]; unfold MainCfg.totalSpace at htot_lt; omega
  have hcap_lt : cap < 2 ^ w := by
    dsimp only [cap]
    have hdm : mCfg.dictMemSize m < 2 ^ w := by unfold MainCfg.totalSpace at htot_lt; omega
    unfold MainCfg.dictMemSize at hdm; omega
  have hdpMem' : dp.memSize cap = mCfg.dictMemSize m := hdpMem
  have hmem_lt : dp.memSize cap < 2 ^ w := by
    rw [hdpMem']; unfold MainCfg.totalSpace at htot_lt; omega
  have hbound : dictH + dp.memSize cap ≤ 2 ^ w := by
    rw [hdpMem']; dsimp only [dictH]; unfold MainCfg.totalSpace at htot_lt; omega
  have hInitOk : DS9.RDictInitOk w dp isPriv dictH cap (w / 2) :=
    DS9.rdictInitOk_halfWord (le_trans mCfg.hdpKMin (le_max_right _ _))
      (by rw [hdpKMin]; exact le_max_right _ _) h4096 (by omega) hcap_lt hmem_lt hbound
      (by rw [hdpMem']; exact hpriv_dict)
  have hFits : dp.KeyBoundFits cap := DS9.keyBoundFits_of_none hdpKb
  have hw_formula : lg + 1 + cProg = w := by
    rw [hw_eq, SimpleGraphInput.enc, linearWordSize_encodeGraph_eq]
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hdictH_eq : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolSlope * m +
      mCfg.poolConst = dictH := by
    dsimp only [dictH]; unfold MainCfg.algSpace MainCfg.poolCap; omega
  have hN_lt : 2 * m + mx + 4 < 2 ^ w := by
    dsimp only [dictH] at halg_lt; unfold MainCfg.algSpace at halg_lt; dsimp only [mx]; omega
  set F_pre : Assn :=
    Assn.list 2 (edgeCells (toNatEdges x.es)) *
    Assn.list (3 * m + 2) (List.replicate m 0) *
    Assn.list (4 * m + 2) (List.replicate (x.n + 1) 0) *
    Assn.list (4 * m + x.n + 3) (List.replicate x.n 0) *
    Assn.list (4 * m + 2 * x.n + 3) (List.replicate (mCfg.vertArrays * x.n) 0) *
    Assn.list (4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n) (List.replicate (mCfg.poolCap m) 0)
  have htail_ose : ∀ (cRem : ℤ), ((log2WordCost (2 * m + mx + 4) + initRangeCost m + 60 + B_rem : ℕ) : ℤ) ≤ cRem →
      OSE O w p [] [x.enc.length, x.n, m, dictH, cap, mx] ds₀ cRem
        [0 ↦ x.n, 1 ↦ m, Assn.list (2 * m + 2) (List.replicate m 0)]
        (Stmt.seq (.call 6 log2P [.bin .add (.bin .add (.bin .mul (.const 2) (.reg 2)) (.reg 5)) (.const 4)])
          (Stmt.seq (.call 7 dp.fInit [.reg 3, .reg 4,
            .bin .div (.bin .add (.bin .add (.reg 6) (.const 1)) (.const cProg)) (.const 2)])
            (.call 8 initRangeP [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2), .reg 2])))
        (fun o ρ ds => ⨆ r0 : ℕ,
          ⌜o = .normal ∧
            ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧
            ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
          $ (B_rem : ℤ) * ((0 ↦ x.n) * (1 ↦ m) * Assn.list (2 * m + 2) (List.range m))) := by
    intro cRem hcRem
    sep_step from (2 * m + mx + 4)
    sep_step from (dictH, cap, w / 2)
    sep_step from (List.replicate m 0)
    · simp only [List.cons_append, List.nil_append, List.prod_cons, List.prod_nil, mul_one,
        List.length_replicate, List.set_cons_succ, List.set_cons_zero]
      rw [hdpKb, hdpCb]
      refine le_trans (le_of_eq (by ac_rfl :
        _ = ⌜ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
          ((⨆ dst, ⌜[2 * m + 2, m] = [dst, m] ∧ x_2 = 0⌝ * Assn.list dst (List.range m)) *
            ($ (cRem - ↑(log2WordCost (2 * m + mx + 4)) - 20 - ↑(initRangeCost m) - 7) *
              ((0 ↦ x.n) * (1 ↦ m)))))) ?_
      refine Assn.pure_mul_le.mpr fun hds => ?_
      rw [Assn.iSup_mul]
      refine iSup_le fun dst => ?_
      rw [mul_assoc]
      refine Assn.pure_mul_le.mpr fun ⟨hdst, hx2⟩ => ?_
      have hdst_eq : dst = 2 * m + 2 := (List.cons.inj hdst).1.symm
      subst hdst_eq; subst hx2
      have hupd : argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0] =
          argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0, 0, 0, 0] := by
        funext r; rcases r with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | r <;> simp [argRegs]
      have hcred : ($ (cRem - ↑(log2WordCost (2 * m + mx + 4)) - 20 - ↑(initRangeCost m) - 7) : Assn) ≤
          $ (B_rem : ℤ) * Assn.gc := by
        rw [show cRem - ↑(log2WordCost (2 * m + mx + 4)) - 20 - ↑(initRangeCost m) - 7 =
            (B_rem : ℤ) + (cRem - ↑(log2WordCost (2 * m + mx + 4)) - ↑(initRangeCost m) - 27 - B_rem) by omega,
          Assn.credits_add]
        exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (by omega))
      refine le_trans ?_ (Assn.mul_le_mul_of_le (Assn.le_iSup_of 0 le_rfl) le_rfl)
      have hx1_eq : x_1 = lg := by omega
      rw [hx1_eq]
      have hp : True ∧
          argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0] =
            argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0, 0, 0, 0] ∧
          ds = DS9.dictOpenState dictH cap (w / 2) := ⟨trivial, hupd, hds⟩
      calc Assn.list (2 * m + 2) (List.range m) *
            ($ (cRem - ↑(log2WordCost (2 * m + mx + 4)) - 20 - ↑(initRangeCost m) - 7) *
              ((0 ↦ x.n) * (1 ↦ m)))
          ≤ Assn.list (2 * m + 2) (List.range m) *
              (($ (B_rem : ℤ) * Assn.gc) * ((0 ↦ x.n) * (1 ↦ m))) :=
            Assn.mul_le_mul_of_le le_rfl (Assn.mul_le_mul_of_le hcred le_rfl)
        _ = ($ (B_rem : ℤ) * ((0 ↦ x.n) * ((1 ↦ m) * Assn.list (2 * m + 2) (List.range m)))) *
              Assn.gc := by ac_rfl
        _ ≤ (⌜True ∧
              argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0] =
                argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, 0, 0, 0, 0] ∧
              ds = DS9.dictOpenState dictH cap (w / 2)⌝ * ($ (B_rem : ℤ) *
              ((0 ↦ x.n) * ((1 ↦ m) * Assn.list (2 * m + 2) (List.range m))))) * Assn.gc :=
            Assn.mul_le_mul_of_le (Assn.le_pure_mul hp le_rfl) le_rfl
        _ = _ := by simp only [mul_assoc]
  have hmx_ose : ∀ (cRem : ℤ), ((log2WordCost (2 * m + mx + 4) + initRangeCost m + 90 + B_rem : ℕ) : ℤ) ≤ cRem →
      OSE O w p [] [x.enc.length, x.n, m, dictH, cap] ds₀ cRem
        [0 ↦ x.n, 1 ↦ m, Assn.list (2 * m + 2) (List.replicate m 0)]
        (Stmt.seq (.assign 5 (.reg 1))
          (Stmt.seq (.cond (.bin .lt (.reg 5) (.reg 2)) (.assign 5 (.reg 2)) .nop)
            (Stmt.seq (.call 6 log2P [.bin .add (.bin .add (.bin .mul (.const 2) (.reg 2)) (.reg 5)) (.const 4)])
              (Stmt.seq (.call 7 dp.fInit [.reg 3, .reg 4,
                .bin .div (.bin .add (.bin .add (.reg 6) (.const 1)) (.const cProg)) (.const 2)])
                (.call 8 initRangeP [.bin .add (.bin .mul (.const 2) (.reg 2)) (.const 2), .reg 2])))))
        (fun o ρ ds => ⨆ r0 : ℕ,
          ⌜o = .normal ∧
            ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧
            ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
          $ (B_rem : ℤ) * ((0 ↦ x.n) * (1 ↦ m) * Assn.list (2 * m + 2) (List.range m))) := by
    intro cRem hcRem
    sep_step
    sep_step
    · sep_step
      have hregs_eq : [x.enc.length, x.n, m, dictH, cap, m] = [x.enc.length, x.n, m, dictH, cap, mx] := by
        have : m = mx := by dsimp only [mx]; omega
        rw [this]
      rw [hregs_eq]
      refine htail_ose _ ?_; omega
    · sep_step
      have hregs_eq : [x.enc.length, x.n, m, dictH, cap, x.n] = [x.enc.length, x.n, m, dictH, cap, mx] := by
        have : x.n = mx := by dsimp only [mx]; omega
        rw [this]
      rw [hregs_eq]
      refine htail_ose _ ?_; omega
  have hose : OSE O w p [] [x.enc.length] ds₀ ((B_pre + B_rem : ℕ) : ℤ)
      [0 ↦ x.n, 1 ↦ m, Assn.list (2 * m + 2) (List.replicate m 0)]
      (mainPrefixStmt mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P dp.fInit initRangeP)
      (fun o ρ ds => ⨆ r0 : ℕ,
        ⌜o = .normal ∧
          ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧
          ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
        $ (B_rem : ℤ) * ((0 ↦ x.n) * (1 ↦ m) * Assn.list (2 * m + 2) (List.range m))) := by
    unfold mainPrefixStmt
    have hm1' : 1 ≤ m := hm1
    have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
    have h4m_lt : 4 * m + 2 * x.n + 3 + mCfg.vertArrays * x.n + mCfg.poolSlope * m +
        mCfg.poolConst < 2 ^ w := by rw [hdictH_eq]; omega
    have hpSlope_lt : mCfg.poolSlope < 2 ^ w := by
      have := Nat.le_mul_of_pos_right mCfg.poolSlope hm1'; omega
    have hvA_lt : mCfg.vertArrays < 2 ^ w := by
      have := Nat.le_mul_of_pos_right mCfg.vertArrays (by omega : 1 ≤ x.n); omega
    have h16_lt : 16 * m + mCfg.dictCapConst < 2 ^ w := by
      dsimp only [cap, MainCfg.dictCap] at hcap_lt; omega
    have hkMin_lt : mCfg.dpKMin < 2 ^ w := by
      dsimp only [cap, MainCfg.dictCap] at hcap_lt; omega
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    sep_step
    · sep_step
      have hregs_eq : [x.enc.length, x.n, m, x_1, mCfg.dpKMin] = [x.enc.length, x.n, m, dictH, cap] := by
        have hx1_eq : x_1 = dictH := hx_1.trans hdictH_eq
        have hcap_eq : mCfg.dpKMin = cap := by dsimp only [cap, MainCfg.dictCap]; omega
        rw [hx1_eq, hcap_eq]
      rw [hregs_eq]
      refine hmx_ose _ ?_; dsimp only [B_pre]; omega
    · sep_step
      have hregs_eq : [x.enc.length, x.n, m, x_1, x_2] = [x.enc.length, x.n, m, dictH, cap] := by
        have hx1_eq : x_1 = dictH := hx_1.trans hdictH_eq
        have hx2_eq : x_2 = cap := by rw [hx_2]; dsimp only [cap, MainCfg.dictCap]; omega
        rw [hx1_eq, hx2_eq]
      rw [hregs_eq]
      refine hmx_ose _ ?_; dsimp only [B_pre]; omega
  have htri : OTri O w p
      (fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ ((B_pre + B_rem : ℕ) : ℤ) *
        ((0 ↦ x.n) * (1 ↦ m) * Assn.list (2 * m + 2) (List.replicate m 0)))
      (mainPrefixStmt mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
        cProg log2P dp.fInit initRangeP)
      (fun o ρ ds => ⨆ r0 : ℕ,
        ⌜o = .normal ∧
          ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧
          ds = DS9.dictOpenState dictH cap (w / 2)⌝ *
        $ (B_rem : ℤ) * ((0 ↦ x.n) * (1 ↦ m) * Assn.list (2 * m + 2) (List.range m))) :=
    hose.mono_pre fun ρ ds => by
      simp only [List.prod_cons, List.prod_nil, mul_one]; exact le_of_eq (by ac_rfl)
  exact (htri.frame F_pre).conseq
    (fun ρ ds => by
      dsimp only [mainHeap, F_pre, m]; exact le_trans (le_of_eq (by ac_rfl)) (Assn.le_mul_gc _))
    (fun o ρ ds => by
      rw [Assn.iSup_mul]
      refine iSup_le fun r0 => le_trans ?_ (Assn.le_mul_gc _)
      refine Assn.le_iSup_of r0 ?_
      dsimp only [mainHeap, F_pre, m]
      exact le_of_eq (by ac_rfl))

/-! ### Top-level `OMeetsP` entry specification under `DS9.rdictOracle` -/

/-- **Main Theorem 1.1 oracle entry specification (`OMeetsP` on procedure `0`)**:
under the unlogged call-checking dictionary oracle `DS9.rdictOracle w dp isPriv`, procedure `0`
(`vizingMainProg`) opens the single shared dictionary once (skipped when `m = 0`, never closed),
and produces a valid `(Δ + 1)`-edge coloring within `mainAlgConst mCfg d * (m * Nat.log 2 n + 1)`
oracle steps, with algorithm failure probability at most `2 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹`. -/
theorem vizingMainProg_omeetsP_entry {mCfg : MainCfg}
    {dp : DS9.RDictProcs} {isPriv : ℕ → Bool} {w : ℕ} {p : Program}
    {cProg log2P initRangeP eulerP wrapUpP writeOutP : ℕ}
    (hO0 : (DS9.rdictOracle w dp isPriv).call 0 = none)
    (hp0 : p.procs[0]? = some (vizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst
      mCfg.dictCapConst mCfg.dpKMin cProg log2P dp.fInit initRangeP eulerP wrapUpP writeOutP))
    (hlog2 : MeetsPriv w p log2P ((log2WordSpec w).withCost fun y _ => log2WordCost y))
    (hlog2_no : p.NoOracle (DS9.rdictOracle w dp isPriv) log2P)
    (hinit : MeetsPriv w p initRangeP ((initRangeSpec w).withCost fun buf _ => initRangeCost buf.length))
    (hinit_no : p.NoOracle (DS9.rdictOracle w dp isPriv) initRangeP)
    (hwo : MeetsPriv w p writeOutP ((writeOutputSpec w).withCost fun y _ => 17 * y.1.length + 12))
    (hwo_no : p.NoOracle (DS9.rdictOracle w dp isPriv) writeOutP)
    (d : ℕ)
    (heuler : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p eulerP
      ((eulerTopOSpec mCfg.extCfg.toExtendToCfg K w).withCost fun x _ =>
        eulerWhpConst mCfg.extCfg.toExtendToCfg d * (x.es.length * Nat.log 2 (max x.n 2) + 1))
      (fun x _ _ =>
        if (EdgeGraph.ofEdgeList x.es x.hloop).maxDeg ≤ 2 then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹))
    (hwrap : ∀ K, OMeetsP (DS9.rdictOracle w dp isPriv) w p wrapUpP
      ((wrapUpOSpec mCfg.wrapCfg K w).withCost fun x _ =>
        wrapUpWhpBudget mCfg.wrapCfg d x.n x.es.length)
      (fun x _ _ =>
        if ((EdgeGraph.ofEdgeList x.es x.hloop).uncolored (colOfList x.es.length x.col)).card ≤
            wrapUpProgThreshold x.n then 0
        else (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹)) :
    OMeetsP (DS9.rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (DS9.rdictOracle w dp isPriv) w SimpleGraphInput.enc
        (fun x ds =>
          ds (3, 0) = none ∧
          w = linearWordSize cProg x.enc ∧
          mCfg.wordBound x.n x.es.length < 2 ^ w ∧
          (∀ a < mCfg.algSpace x.n x.es.length, isPriv a = false) ∧
          (1 ≤ x.es.length →
            dp.kMin = mCfg.dpKMin ∧
            dp.memSize (mCfg.dictCap x.es.length) = mCfg.dictMemSize x.es.length ∧
            dp.colorBound = none ∧
            dp.keyBound = none ∧
            ∀ a, mCfg.algSpace x.n x.es.length ≤ a →
              a < mCfg.algSpace x.n x.es.length + mCfg.dictMemSize x.es.length → isPriv a = true))
        (fun x => mainAlgConst mCfg d * (x.es.length * Nat.log 2 x.n + 1))
        (fun x _ out _ => x.IsValidColoring out))
      (fun x _ _ => 2 * (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹) := by
  set O := DS9.rdictOracle w dp isPriv
  refine OMeetsP.of_body hO0 hp0 fun x args ds₀ => ?_
  set m := x.es.length
  set T_tot := mainAlgConst mCfg d * (m * Nat.log 2 x.n + 1)
  refine (OTriP.pure_pre
    (φ := args = [x.enc.length] ∧ ds₀ (3, 0) = none ∧ w = linearWordSize cProg x.enc ∧
      mCfg.wordBound x.n m < 2 ^ w ∧
      (∀ a < mCfg.algSpace x.n m, isPriv a = false) ∧
      (1 ≤ m → dp.kMin = mCfg.dpKMin ∧
        dp.memSize (mCfg.dictCap m) = mCfg.dictMemSize m ∧
        dp.colorBound = none ∧
        dp.keyBound = none ∧
        ∀ a, mCfg.algSpace x.n m ≤ a →
          a < mCfg.algSpace x.n m + mCfg.dictMemSize m → isPriv a = true))
    (P := fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) *
      (Assn.list 0 x.enc *
        Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0)))
    fun ⟨_, hclosed, hw_eq, hwb, hpriv_alg, hdict_cond⟩ => ?_).mono_pre fun ρ ds => by
      dsimp only [entryOSpecFor]
      simp only [mul_assoc]
      exact Assn.pure_mul_le.mpr fun ⟨hρ, hds⟩ => Assn.pure_mul_le.mpr fun ⟨ha, hvalid⟩ =>
        Assn.le_pure_mul ⟨ha, hvalid⟩ (Assn.le_pure_mul ⟨by rw [hρ, ha], hds⟩ le_rfl)
  by_cases hm0 : m = 0
  · have hT30 : 30 ≤ T_tot := by
      have h1 : 600 ≤ mainAlgConst mCfg d := by unfold mainAlgConst; omega
      exact le_trans (by omega) (Nat.mul_le_mul h1 (by omega : 1 ≤ m * Nat.log 2 x.n + 1))
    have hm0_tri := vizingMain_m0_otri (mCfg := mCfg) (O := O) (p := p)
      (cProg := cProg) (log2P := log2P) (rdictInitP := dp.fInit) (initRangeP := initRangeP)
      (eulerP := eulerP) (wrapUpP := wrapUpP) (writeOutP := writeOutP)
      x ds₀ hm0 (hm0 ▸ hwb)
    refine ((OTriP.of_otri hm0_tri).gc_pre.mono_bound zero_le).mono_pre fun ρ ds => ?_
    have hcred : ($ (T_tot : ℤ) : Assn) ≤ $ (30 : ℤ) * Assn.gc := by
      rw [show (T_tot : ℤ) = 30 + ((T_tot - 30 : ℕ) : ℤ) by omega, Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    calc ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) * _
        ≤ ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * ($ (30 : ℤ) * Assn.gc) * _ :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hcred) le_rfl
      _ = _ := by ac_rfl
  · have hm1 : 1 ≤ m := by omega
    obtain ⟨hdpKMin, hdpMem, hdpCb, hdpKb, hpriv_dict⟩ := hdict_cond hm1
    have hn2 : 2 ≤ x.n := two_le_n_of_edges_pos x hm1
    have hmax_n : max x.n 2 = x.n := Nat.max_eq_left hn2
    have hlog1 : 1 ≤ Nat.log 2 x.n := Nat.le_log_of_pow_le (by norm_num) (by omega)
    have htot_lt : mCfg.totalSpace x.n m + 2 < 2 ^ w :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) hwb
    have halg_lt : mCfg.algSpace x.n m + 2 < 2 ^ w := by unfold MainCfg.totalSpace at htot_lt; omega
    have hlen_enc : x.enc.length = 2 * m + 2 := length_encodeGraph x.n x.es
    have halg_ge : 2 * m + 2 ≤ mCfg.algSpace x.n m := by unfold MainCfg.algSpace; omega
    set dictH := mCfg.algSpace x.n m
    set cap := mCfg.dictCap m
    set mx := max x.n m
    set lg := Nat.log 2 (2 * m + mx + 4)
    set ds₁ := DS9.dictOpenState dictH cap (w / 2)
    have hDs₁ : dictCleanInv dictH cap ds₁ := dictCleanInv_of_dictOpenState dictH cap (w / 2)
    set B_suf := 17 * m + 30
    set B_wrap := wrapUpWhpBudget mCfg.wrapCfg d x.n m + 45
    set B_eul := eulerWhpConst mCfg.extCfg.toExtendToCfg d * (m * Nat.log 2 (max x.n 2) + 1) + 65
    set B_afterInit := B_eul + (B_wrap + B_suf + 1) + 1
    set B_pre := log2WordCost (2 * m + mx + 4) + initRangeCost m + 160
    set B_used := B_pre + B_afterInit + 1
    -- Stage 5 + Stage 4 (`wrapUpP ;; writeOutP ;; ret`).
    have hS5 := vizingMain_stage5_suffix (mCfg := mCfg) hwo hwo_no x hwb
    have hS4 := vizingMain_stage4_wrapUp (mCfg := mCfg) x hm1 hwb (hwrap cap)
    have hS45 := (OTriP.seq hS4
      (hS5.mono_pre fun ρ ds => by
        refine iSup_le fun r0 => iSup_le fun r1 => iSup_le fun col₂ => ?_
        refine Assn.le_iSup_of r0 (Assn.le_iSup_of r1 (Assn.le_iSup_of col₂ ?_))
        rw [mul_assoc, mul_assoc]; exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
      (fun v ρ ds => iSup_le fun r0 => iSup_le fun r1 => iSup_le fun col₂ => by
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp))).mono_pre
      (P' := fun ρ ds => ⨆ r0, ⨆ col₁,
        ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0,
            (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg + 1, 0, 0] ∧
          dictCleanInv dictH cap ds ∧ col₁.length = m ∧
          (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).IsPartialColoring
            ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg + 1)
            (colOfList m col₁) ∧
          ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).uncolored
            (colOfList m col₁)).card ≤ ceilDiv m
              (EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg ∧
          ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).maxDeg ≤ 2 →
            ((EdgeGraph.ofEdgeList x.es (EdgeGraph.isLoopless_of_isEdgeList x.hes)).uncolored
              (colOfList m col₁)).card = 0)⌝ *
        $ ((B_wrap + B_suf + 1 : ℕ) : ℤ) * mainHeap mCfg x (List.range m) col₁)
      fun ρ ds => by
        rw [Assn.mul_iSup]; refine iSup_le fun r0 => Assn.le_iSup_of r0 ?_
        rw [Assn.mul_iSup]; refine iSup_le fun col₁ => Assn.le_iSup_of col₁ ?_
        rw [show ((B_wrap + B_suf + 1 : ℕ) : ℤ) = ((B_wrap + B_suf : ℕ) : ℤ) + 1 by push_cast; omega,
          Assn.credits_add]
        dsimp only [B_wrap, B_suf, dictH, cap, mx, lg, m]; exact le_of_eq (by ac_rfl)
    rw [add_zero] at hS45
    -- Stage 3 + Stage 45 (`eulerP ;; wrapUpP ;; writeOutP ;; ret`).
    have hS3 := vizingMain_stage3_euler (mCfg := mCfg) x ds₁ hm1 hDs₁ hwb (heuler cap)
    have hS345 := (OTriP.seq hS3
      (hS45.mono_pre fun ρ ds => by
        refine iSup_le fun r0 => iSup_le fun col₁ => ?_
        refine Assn.le_iSup_of r0 (Assn.le_iSup_of col₁ ?_)
        rw [mul_assoc, mul_assoc]; exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl)
      (fun v ρ ds => iSup_le fun r0 => iSup_le fun col₁ => by
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp))).mono_pre
      (P' := fun ρ ds => ⨆ r0 : ℕ,
        ⌜ρ = argRegs [x.enc.length, x.n, m, dictH, cap, mx, lg, 0, r0, 0, 0, 0] ∧ ds = ds₁⌝ *
        $ (B_afterInit : ℤ) * mainHeap mCfg x (List.range m) (List.replicate m 0))
      fun ρ ds => by
        rw [Assn.mul_iSup]; refine iSup_le fun r0 => Assn.le_iSup_of r0 ?_
        rw [show (B_afterInit : ℤ) = ((B_eul + (B_wrap + B_suf + 1) : ℕ) : ℤ) + 1 by
          dsimp only [B_afterInit]; push_cast; omega, Assn.credits_add]
        dsimp only [B_eul, B_wrap, B_suf, dictH, cap, mx, lg, ds₁, m]; exact le_of_eq (by ac_rfl)
    rw [show (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ + (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ =
        2 * (((max x.n 2 : ℕ) : ℝ≥0∞) ^ (d + 2))⁻¹ by ring] at hS345
    -- Prefix + Stage 345, then reassociate to `vizingMainProg`.
    have hPre := vizingMain_prefix_otri (mCfg := mCfg) hlog2 hlog2_no hinit hinit_no
      x ds₀ B_afterInit hm1 hclosed hw_eq hwb hdpKMin hdpMem hdpCb hdpKb hpriv_dict
    have hSeq := otriP_seq_mid (OTriP.of_otri hPre)
      (hS345.mono_pre fun ρ ds => iSup_le fun r0 => Assn.le_iSup_of r0 (by
        rw [mul_assoc, mul_assoc]; exact Assn.pure_mul_le.mpr fun h => Assn.le_pure_mul h.2 le_rfl))
      (fun v ρ ds => iSup_le fun r0 => by
        rw [mul_assoc]; exact Assn.pure_mul_le.mpr fun h => absurd h.1 (by simp))
    rw [zero_add] at hSeq
    have hfull_main := otriP_vizingMain_of_prefix (hSeq.mono_pre
      (P' := fun ρ ds => ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (B_used : ℤ) *
        mainHeap mCfg x (List.replicate m 0) (List.replicate m 0))
      fun ρ ds => by
        rw [show (B_used : ℤ) = ((B_pre + B_afterInit : ℕ) : ℤ) + 1 by
          dsimp only [B_used]; push_cast; omega])
    -- Connect entry heap + budget `T_tot` to `hfull_main.gc_pre`.
    have hB_le : B_used ≤ T_tot := by
      have hm_le : m ≤ m * Nat.log 2 x.n := Nat.le_mul_of_pos_right m (by omega)
      have hlog_le : Nat.log 2 x.n ≤ m * Nat.log 2 x.n := Nat.le_mul_of_pos_left _ hm1
      have hlg_le : lg ≤ 2 * Nat.log 2 x.n + 5 := log2_encN_le_of_simple x hm1
      have hconst : B_pre + B_suf + 113 ≤ 600 * (m * Nat.log 2 x.n + 1) := by
        dsimp only [B_pre, B_suf, log2WordCost, initRangeCost]
        omega
      dsimp only [B_used, B_afterInit, B_eul, B_wrap, wrapUpWhpBudget, T_tot, mainAlgConst]
      rw [hmax_n]
      have hdist : (eulerWhpConst mCfg.extCfg.toExtendToCfg d + wrapUpWhpConst mCfg.wrapCfg d + 600) *
            (m * Nat.log 2 x.n + 1) =
          eulerWhpConst mCfg.extCfg.toExtendToCfg d * (m * Nat.log 2 x.n + 1) +
          wrapUpWhpConst mCfg.wrapCfg d * (m * Nat.log 2 x.n + 1) +
          600 * (m * Nat.log 2 x.n + 1) := by ring
      omega
    have hcarve : Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0) ≤
        Assn.free (2 * m + 2) (mCfg.algSpace x.n m - (2 * m + 2)) * Assn.gc := by
      rw [hlen_enc]
      exact cells_nonPriv_le_free_gc (by omega) (fun a _ ha => by
        show isPriv a = false; exact hpriv_alg a (by omega))
    have henc_split : Assn.list 0 x.enc =
        (0 ↦ x.n) * (1 ↦ m) * Assn.list 2 (edgeCells (toNatEdges x.es)) := by
      simp only [SimpleGraphInput.enc, encodeGraph_eq, Assn.list, mul_assoc, m, Nat.zero_add]
    have hheap_le : Assn.list 0 x.enc *
        Assn.cells {a | x.enc.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0) ≤
        mainHeap mCfg x (List.replicate m 0) (List.replicate m 0) * Assn.gc := by
      calc Assn.list 0 x.enc * _
          ≤ Assn.list 0 x.enc *
              (Assn.free (2 * m + 2) (mCfg.algSpace x.n m - (2 * m + 2)) * Assn.gc) :=
            Assn.mul_le_mul_of_le le_rfl hcarve
        _ = mainHeap mCfg x (List.replicate m 0) (List.replicate m 0) * Assn.gc := by
            rw [henc_split, main_workspace_split mCfg x.n m]
            dsimp only [mainHeap, m]; ac_rfl
    have hcred_le : ($ (T_tot : ℤ) : Assn) ≤ $ (B_used : ℤ) * Assn.gc := by
      rw [show (T_tot : ℤ) = (B_used : ℤ) + ((T_tot - B_used : ℕ) : ℤ) by omega,
        Assn.credits_add]
      exact Assn.mul_le_mul_of_le le_rfl (Assn.credits_le_gc (Nat.cast_nonneg _))
    refine hfull_main.gc_pre.mono_pre fun ρ ds => ?_
    calc ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (T_tot : ℤ) * _
        ≤ ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * ($ (B_used : ℤ) * Assn.gc) *
            (mainHeap mCfg x (List.replicate m 0) (List.replicate m 0) * Assn.gc) :=
          Assn.mul_le_mul_of_le (Assn.mul_le_mul_of_le le_rfl hcred_le) hheap_le
      _ = ⌜ρ = argRegs [x.enc.length] ∧ ds = ds₀⌝ * $ (B_used : ℤ) *
            mainHeap mCfg x (List.replicate m 0) (List.replicate m 0) * (Assn.gc * Assn.gc) := by ac_rfl
      _ = _ := by rw [Assn.gc_mul_gc]

/-! ### `Program.IsGuarded` and WordRAM module for `vizingMainProg` -/

private theorem vizingMainProg_calls_mem (vArrays pSlope pConst capConst kMin cProg
    log2P rdictInitP initRangeP eulerP wrapUpP writeOutP g : ℕ)
    (hg : (vizingMainProg vArrays pSlope pConst capConst kMin cProg
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP).Calls g) :
    g = log2P ∨ g = rdictInitP ∨ g = initRangeP ∨ g = eulerP ∨ g = wrapUpP ∨ g = writeOutP := by
  unfold vizingMainProg at hg
  simp only [Stmt.Calls] at hg
  tauto

/-- **Guardedness of the full Theorem 1.1 program (`Program.IsGuarded`, ready for
`derec_linear_explicit`):** if procedure `0` is `vizingMainProg`, `eulerP` is `eulerColorProg`
with all its callees at indices `> eulerP`, and every other procedure `f ≠ eulerP` only calls
indices `> f`, then `p.IsGuarded`. -/
theorem vizingMainProg_isGuarded {p : Program}
    {vArrays pSlope pConst capConst kMin cProg
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP
      degP baseP prepP postP extP : ℕ}
    (hp0 : p.procs[0]? = some (vizingMainProg vArrays pSlope pConst capConst kMin cProg
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP))
    (h0_log2 : 0 < log2P) (h0_rinit : 0 < rdictInitP)
    (h0_init : 0 < initRangeP) (h0_eul : 0 < eulerP) (h0_wrap : 0 < wrapUpP) (h0_wo : 0 < writeOutP)
    (heul : p.procs[eulerP]? = some (eulerColorProg degP baseP prepP postP extP eulerP))
    (hdeg : eulerP < degP) (hbase : eulerP < baseP) (hprep : eulerP < prepP)
    (hpost : eulerP < postP) (hext : eulerP < extP)
    (hother : ∀ f s, f ≠ 0 → f ≠ eulerP → p.procs[f]? = some s → ∀ g, s.Calls g → f < g) :
    p.IsGuarded := by
  refine eulerColor_isGuarded heul hdeg hbase hprep hpost hext fun f s hne hs g hg => ?_
  by_cases hf0 : f = 0
  · subst hf0
    rw [hp0] at hs; cases hs
    rcases vizingMainProg_calls_mem vArrays pSlope pConst capConst kMin cProg
      log2P rdictInitP initRangeP eulerP wrapUpP writeOutP g hg with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact h0_log2
    · exact h0_rinit
    · exact h0_init
    · exact h0_eul
    · exact h0_wrap
    · exact h0_wo
  · exact hother f s hf0 hne hs g hg

/-- Top-level WordRAM module containing `vizingMainProg`. -/
def vizingMainMod (mCfg : MainCfg) (cProg : ℕ) (rdictInitName : String := "rdictInit") :
    Module String := ⟨[
  ("vizingMain", fun idx =>
    vizingMainProg mCfg.vertArrays mCfg.poolSlope mCfg.poolConst mCfg.dictCapConst mCfg.dpKMin
      cProg (idx "log2Word") (idx rdictInitName) (idx "initRange") (idx "eulerColor")
      (idx "wrapUp") (idx "writeOutput"))
]⟩

end Vizing
