module

public import Vizing.AppCProg.Specs
public import Vizing.AppCProg.ThresholdProg
public import Vizing.Sec10Prog.WrapUpHelpers
public import WordRAM.Sep.OracleProbSpec

/-!
# Reusable `OTriP` / `costOfO` helpers and Lemma C.2 check procedure

Shared proof utilities used across `LemmaC2Prog`, `MultiLemmaC2Prog`, `MSVAPrepProg`,
`LemmaC4Prog`, and `MainProg`:

* `coins_not_oEndsOk_of_costOfO_le`: converts any `costOfO` upper-tail bound into an `OEndsOk`
  failure-probability bound for `OTriP`.
* `callPost_returned_le`, `otriP_nop`, `otriP_ret_const_zero`, `evalsArgsO_regs`: one-line
  `OTriP` rules for sequencing, conditionals, and register-argument calls.
* `nat_log_max_two_le_two_mul_m`, `nat_log_max_two_le_two_mul_m_add_one`,
  `subEdgeGraph_range_eq_ofEdgeList`: graph and logarithm arithmetic helpers.
* `lemmaC2CheckProg`: deterministic WordRAM helper (`MeetsPriv`, `O(m + log n + 1)` steps) shared
  by both simple-graph and multigraph Lemma C.2.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std MeasureTheory ProbabilityTheory Real
open scoped ENNReal BigOperators

namespace Vizing.AppCProg

/-! ### 1. Reusable `OTriP` / `costOfO` bridge helpers -/

/-- Convert any `costOfO` upper-tail bound `coins {ω | ofReal B ≤ costOfO ...} ≤ δ` with
`B ≤ T + 1` and `T ≤ c` into an `OEndsOk` failure-probability bound `coins {ω | ¬ OEndsOk ... c} ≤ δ`. -/
theorem coins_not_oEndsOk_of_costOfO_le {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s : Stmt} {Q : Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {c : ℤ} {T : ℕ} {B : ℝ} {δ : ENNReal}
    (hBT : B ≤ (T + 1 : ℕ)) (hTc : (T : ℤ) ≤ c)
    (htail : coins {ω | ENNReal.ofReal B ≤ costOfO O w p s Q st ds hf ω} ≤ δ) :
    coins {ω | ¬ OEndsOk O w p ω s Q st ds hf c} ≤ δ := by
  refine le_trans (measure_mono ?_) htail
  intro ω hω
  by_contra hlt
  rw [Set.mem_ofPred_eq, not_le] at hlt
  have hfin : costOfO O w p s Q st ds hf ω < ⊤ := lt_trans hlt ENNReal.ofReal_lt_top
  obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp hfin
  rw [costOfO_eq_nat_iff.mpr hk] at hlt
  have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) :=
    lt_of_lt_of_le hlt (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hBT)
  have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
  exact hω (hk.to_oEndsOk (by omega))

/-- Drop excess credits `a - b ≥ 0` into `Assn.gc`: from `H h (c - a)` and `b ≤ a`, deduce
`($ b * H * Assn.gc) h c`. -/
theorem credits_le_mul_gc {a b : ℤ} {H : Assn} {h : Heap} {c : ℤ}
    (hab : b ≤ a) (hH : H h (c - a)) : ($ b * H * Assn.gc) h c := by
  refine ⟨h, Heap.empty, c - (a - b), a - b, Heap.disjoint_empty_right h, (Heap.union_empty h).symm,
    by ring, Assn.credits_mul_apply.mpr ?_, by rw [Assn.gc_apply]; omega⟩
  have heq : c - (a - b) - b = c - a := by ring
  rwa [heq]

/-- Drop excess credits `a ≥ 0` into `Assn.gc`: from `H h (c - a)` and `0 ≤ a`, deduce
`(H * Assn.gc) h c`. -/
theorem drop_credits_mul_gc {a : ℤ} {H : Assn} {h : Heap} {c : ℤ}
    (ha : 0 ≤ a) (hH : H h (c - a)) : (H * Assn.gc) h c := by
  refine ⟨h, Heap.empty, c - a, a, Heap.disjoint_empty_right h, (Heap.union_empty h).symm,
    by ring, hH, by rw [Assn.gc_apply]; omega⟩

/-- Postcondition of a call never holds on `.returned u`. -/
theorem callPost_returned_le {σ : Type} {ρ ρ' : Regs} {r u : ℕ} {c : ℤ}
    {G : ℕ → σ → Assn} {ds' : σ} {X : Assn} :
    (⨆ v, ⌜(Outcome.returned u) = .normal ∧ ρ' = Function.update ρ r v⌝ * $ c * G v ds') ≤ X := by
  intro h c' hx
  obtain ⟨v, hx⟩ := (Assn.iSup_apply _ _ _).mp hx
  exact absurd (Assn.pure_credits_apply.mp hx).1.1 (by simp)

/-- `OTriP` for `.nop` with `0` failure probability. -/
theorem otriP_nop {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ρ₀ : Regs} {ds₀ : σ} {c : ℤ} {H : Assn} :
    OTriP O w p (fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ c * H) .nop
      (fun o ρ ds => ⌜o = .normal ∧ ρ = ρ₀ ∧ ds = ds₀⌝ * $ (c - 1) * H) 0 :=
  OTriP.of_otri OTri.nop

/-- `OTriP` for `.ret (.const 0)` with `0` failure probability. -/
theorem otriP_ret_const_zero {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {ρ₀ : Regs} {ds₀ : σ} {c : ℤ} {H : Assn} (hw0 : 0 < 2 ^ w) :
    OTriP O w p (fun ρ ds => ⌜ρ = ρ₀ ∧ ds = ds₀⌝ * $ c * H) (.ret (.const 0))
      (fun o ρ ds => ⌜o = .returned 0 ∧ ρ = ρ₀ ∧ ds = ds₀⌝ * $ (c - 2) * H) 0 := by
  have he : EvalsToO O.isPriv w ρ₀ H (.const 0) 0 := EvalsToO.const hw0
  refine OTriP.of_otri ((OTri.ret (O := O) (p := p) (ρ := ρ₀) (ds := ds₀) (c := c) he).conseq
    (fun ρ ds => Assn.le_mul_gc _) fun o ρ ds h c' hx => ?_)
  exact Assn.le_mul_gc _ h c' (by simpa [Expr.size] using hx)

/-- Evaluate a list of `.reg r` expressions under any `isPriv` and assertion `H`. -/
theorem evalsArgsO_regs {isPriv : ℕ → Bool} {w : ℕ} {ρ : Regs} {H : Assn}
    (rs : List ℕ) (vs : List ℕ) (hv : rs.map ρ = vs) :
    EvalsArgsO isPriv w ρ H (rs.map Expr.reg) vs := by
  subst hv
  induction rs with
  | nil => exact EvalsArgsO.nil
  | cons r rs ih => exact EvalsArgsO.cons (EvalsToO.reg r) ih

/-- Auxiliary: `Nat.log 2 (max n 2) ≤ 2 * m` whenever `2 ≤ n` and `n ≤ 2 * m`. -/
theorem nat_log_max_two_le_two_mul_m {n m : ℕ} (hn : 2 ≤ n) (hnm : n ≤ 2 * m) :
    Nat.log 2 (max n 2) ≤ 2 * m := by
  rw [max_eq_left hn]
  have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
  omega

/-- Auxiliary: `Nat.log 2 (max n 2) ≤ 2 * m + 1` whenever `n ≤ 2 * m` (works even for `n ≤ 1`). -/
theorem nat_log_max_two_le_two_mul_m_add_one {n m : ℕ} (hnm : n ≤ 2 * m) :
    Nat.log 2 (max n 2) ≤ 2 * m + 1 := by
  by_cases hn : 2 ≤ n
  · have := nat_log_max_two_le_two_mul_m hn hnm; omega
  · rw [max_eq_right (by omega)]
    have hlog2 : Nat.log 2 2 = 1 := by decide
    omega

/-- Auxiliary: `subEdgeGraph es hloop (List.range es.length)` equals `EdgeGraph.ofEdgeList es hloop`. -/
theorem subEdgeGraph_range_eq_ofEdgeList {n : ℕ} (es : List (Fin n × Fin n))
    (hloop : IsLoopless es) :
    subEdgeGraph es hloop (List.range es.length) = EdgeGraph.ofEdgeList es hloop := by
  have hedges : subFinset es (List.range es.length) = Finset.univ := by
    ext e
    simp [mem_subFinset_iff, e.isLt]
  unfold subEdgeGraph EdgeGraph.restrict EdgeGraph.ofEdgeList
  simp only [hedges]

/-- Three copies of `((max n 2) ^ (d + 3))⁻¹` are at most `(((max n 2) ^ d)⁻¹) / 2` in `ℝ≥0∞`. -/
theorem three_mul_inv_pow_add_three_le_half {n d : ℕ} :
    3 * (((max n 2 : ℕ) : ℝ≥0∞) ^ (d + 3))⁻¹ ≤ (((max n 2 : ℕ) : ℝ≥0∞) ^ d)⁻¹ / 2 := by
  set M : ℝ≥0∞ := ((max n 2 : ℕ) : ℝ≥0∞)
  have hM2 : (2 : ℝ≥0∞) ≤ M := by dsimp only [M]; exact_mod_cast le_max_right n 2
  have hMne0 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hM2)
  have hMneT : M ≠ ⊤ := ENNReal.natCast_ne_top _
  have hpow_ne0 : M ^ d ≠ 0 := pow_ne_zero d hMne0
  have hpow_neT : M ^ d ≠ ⊤ := ENNReal.pow_ne_top hMneT
  have h8 : (6 : ℝ≥0∞) ≤ M ^ 3 := by
    calc (6 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ 3 := by norm_num
      _ ≤ M ^ 3 := pow_le_pow_left' hM2 3
  have hinv : (M ^ 3)⁻¹ ≤ (6 : ℝ≥0∞)⁻¹ := ENNReal.inv_le_inv.mpr h8
  rw [pow_add, ENNReal.mul_inv (Or.inl hpow_ne0) (Or.inl hpow_neT), div_eq_mul_inv]
  calc 3 * ((M ^ d)⁻¹ * (M ^ 3)⁻¹)
      = (M ^ d)⁻¹ * (3 * (M ^ 3)⁻¹) := by ring
    _ ≤ (M ^ d)⁻¹ * (3 * (6 : ℝ≥0∞)⁻¹) := by gcongr
    _ = (M ^ d)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
        congr 1
        have h6 : (6 : ℝ≥0∞) = 3 * 2 := by norm_num
        rw [h6, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]

/-! ### 2. Deterministic Lemma C.2 check helper (`lemmaC2CheckProg`) -/

/-- Deterministic check for Lemma C.2: counts uncolored edges `lam1`; if `0 < lam1`, computes
`lam0 = smallDeltaProgLam0 n m Δ`; returns `lam0` when `lam0 < lam1`, else `0`. -/
wram_def lemmaC2CheckProg (countUncolP lam0P : ℕ) (n, m, Delta, col) {
  lam1 := countUncolP(col, m)
  if 0 < lam1 {
    lam0 := lam0P(n, m, Delta)
    if lam0 < lam1 {
      return lam0
    }
  }
  return 0
}

def lemmaC2CheckSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ × List ℕ) where
  pre := fun (n, m, Δ, col) args =>
    ⨆ cP : ℕ,
      ⌜args = [n, m, Δ, cP] ∧
        col.length = m ∧
        (col.count 0 ≠ 0 → 2 ≤ n ∧ 1 ≤ Δ ∧ Δ ≤ m) ∧
        2 * m + n + 35 < 2 ^ w⌝ *
      Assn.list cP col
  post := fun (n, m, Δ, col) args r =>
    ⨆ cP : ℕ,
      ⌜args = [n, m, Δ, cP] ∧
        (r = 0 → col.count 0 ≤ smallDeltaProgLam0 n m Δ) ∧
        (r ≠ 0 → r = smallDeltaProgLam0 n m Δ ∧ smallDeltaProgLam0 n m Δ < col.count 0 ∧
          0 < col.count 0)⌝ *
      Assn.list cP col

def lemmaC2CheckCost (n m : ℕ) : ℕ :=
  countUncolCost m + smallDeltaLam0Cost n + 50

theorem lemmaC2CheckProg_meetsPriv {w : ℕ} {p : Program} {f countUncolP lam0P : ℕ}
    (hp : p.procs[f]? = some (lemmaC2CheckProg countUncolP lam0P))
    (hcnt : MeetsPriv w p countUncolP ((countUncolSpec w).withCost fun col _ => countUncolCost col.length))
    (hlam0 : MeetsPriv w p lam0P ((smallDeltaLam0Spec w).withCost fun x _ => smallDeltaLam0Cost x.1)) :
    MeetsPriv w p f ((lemmaC2CheckSpec w).withCost fun x _ => lemmaC2CheckCost x.1 x.2.1) := by
  intro isPriv
  have hcnt' := hcnt isPriv
  have hlam0' := hlam0 isPriv
  sep_enter ⟨n, m, Δ, col⟩ with hlen hpos hwb
  subst hlen
  sep_step from col
  sep_step
  · have ⟨hn2, hΔ1, hΔm⟩ := hpos (by omega)
    sep_step
    sep_step from (n, col.length, Δ)
    sep_step
    · sep_run
      · unfold lemmaC2CheckCost; omega
      · intro h0; have h1 := one_le_smallDeltaProgLam0 n col.length Δ; omega
    · sep_run
      · unfold lemmaC2CheckCost; omega
  · sep_run
    · unfold lemmaC2CheckCost; omega

end Vizing.AppCProg
