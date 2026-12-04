module

public import Vizing.Prob.Filtration
public import Vizing.Prob.Tail
public import Vizing.Prob.Binomial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Binomial-domination witness (`OBinomWitness`, `BinomWitness`) and tail extraction

This file implements the prefix-filtration binomial-domination witness for WordRAM programs whose
running time is bounded by an additive deterministic budget `d₀` plus `C` steps per raw randomized
attempt, where each raw attempt succeeds with conditional probability at least `pEff` given the
prefix filtration and the program terminates once `m₀` successes have been accumulated (formalizing
the proof structure of Lemma 10.1, `logn.tex:38-55`, across nested loops, procedure calls,
conditionals, and deterministic rounds).

## Main definitions and results

* `OBinomWitness O w p s Q st ds hf C pEff m₀ d₀`: oracle-parametric prefix-determined sequence of
  raw randomized attempts `(pos, done, X)` on `coins`, with `OBinomWitness.to_tail` and
  `OBinomWitness.to_tail_lemma_10_1` reducing directly to `Vizing.binomial_domination_of_setIntegral`,
  `Vizing.binomial_lower_tail_le`, and `Vizing.lemma_10_1_tail_prefix` (`Vizing/Prob/Binomial.lean`).
* `BinomWitness w p s Q st hf C pEff m₀ d₀`: non-oracle specialization, bridged to
  `OBinomWitness Oracle.none` via `BinomWitness.toO` and `OBinomWitness.ofNone`, with `X_cond_enn`,
  `to_tail`, and `to_tail_lemma_10_1` derived directly from the oracle versions.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

universe u

/-! ### Helper lemmas on `Runs` positivity and monotone `done` step counts -/

/-- Every halting WordRAM execution takes at least one step. -/
theorem runs_cost_pos {w : ℕ} {p : Program} {ω : ℕ → Bool} {s : Stmt} {st st' : State}
    {o : Outcome} {k : ℕ} (h : Runs w p ω s st o st' k) : 0 < k :=
  (runsO_none_iff.mpr h).cost_pos

/-- Number of raw attempts `j < N` before `done` first becomes `true`. -/
def usedSteps (done : ℕ → (ℕ → Bool) → Bool) (N : ℕ) (ω : ℕ → Bool) : ℕ :=
  ((Finset.range N).filter (fun j => done j ω = false)).card

theorem usedSteps_le (done : ℕ → (ℕ → Bool) → Bool) (N : ℕ) (ω : ℕ → Bool) :
    usedSteps done N ω ≤ N :=
  le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])

theorem done_mono_le {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {i j : ℕ} (hij : i ≤ j) {ω : ℕ → Bool} (hi : done i ω = true) : done j ω = true := by
  induction hij with
  | refl => exact hi
  | @step m _ ih => exact hmono m ω ih

theorem pos_mono_le_nat {pos : ℕ → (ℕ → Bool) → ℕ}
    (hmono : ∀ i ω, pos i ω ≤ pos (i + 1) ω)
    {i j : ℕ} (hij : i ≤ j) {ω : ℕ → Bool} : pos i ω ≤ pos j ω := by
  induction hij with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (hmono m ω)

theorem usedSteps_eq_of_false {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {N : ℕ} {ω : ℕ → Bool} (hN : done N ω = false) :
    usedSteps done N ω = N := by
  have hall : ∀ j ∈ Finset.range N, done j ω = false := fun j hj => by
    cases hd : done j ω with
    | false => rfl
    | true =>
      have := done_mono_le hmono (Nat.le_of_lt (Finset.mem_range.mp hj)) hd
      rw [hN] at this; cases this
  simp [usedSteps, Finset.filter_true_of_mem hall]

theorem usedSteps_eq_first {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {N₁ N : ℕ} {ω : ℕ → Bool} (hN : N₁ ≤ N)
    (h1 : done N₁ ω = true) (h0 : ∀ j < N₁, done j ω = false) :
    usedSteps done N ω = N₁ := by
  have hfilt : (Finset.range N).filter (fun j => done j ω = false) = Finset.range N₁ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hjf⟩
      by_contra hge
      have hdt := done_mono_le hmono (Nat.le_of_not_lt hge) h1
      rw [hjf] at hdt; cases hdt
    · intro hj
      exact ⟨lt_of_lt_of_le hj hN, h0 j hj⟩
  rw [usedSteps, hfilt, Finset.card_range]

theorem exists_first_done {done : ℕ → (ℕ → Bool) → Bool}
    {N : ℕ} {ω : ℕ → Bool} (hN : done N ω = true) :
    ∃ N₁ ≤ N, done N₁ ω = true ∧ ∀ j < N₁, done j ω = false := by
  classical
  have hex : ∃ k, done k ω = true := ⟨N, hN⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hN, Nat.find_spec hex, fun j hj => ?_⟩
  cases h : done j ω with
  | false => rfl
  | true => exact absurd h (Nat.find_min hex hj)

theorem done_usedSteps {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {N : ℕ} {ω : ℕ → Bool} (hN : done N ω = true) :
    done (usedSteps done N ω) ω = true := by
  obtain ⟨N₁, hN₁, h1, h0⟩ := exists_first_done hN
  rw [usedSteps_eq_first hmono hN₁ h1 h0]
  exact h1

theorem done_lt_usedSteps {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {N j : ℕ} {ω : ℕ → Bool} (hj : j < usedSteps done N ω) :
    done j ω = false := by
  cases hN : done N ω with
  | false =>
    rw [usedSteps_eq_of_false hmono hN] at hj
    cases hdj : done j ω with
    | false => rfl
    | true =>
      have := done_mono_le hmono (Nat.le_of_lt hj) hdj
      rw [hN] at this; cases this
  | true =>
    obtain ⟨N₁, hN₁, h1, h0⟩ := exists_first_done hN
    rw [usedSteps_eq_first hmono hN₁ h1 h0] at hj
    exact h0 j hj

theorem usedSteps_const_ge {done : ℕ → (ℕ → Bool) → Bool}
    (hmono : ∀ i ω, done i ω = true → done (i + 1) ω = true)
    {N₁ N₂ : ℕ} {ω : ℕ → Bool} (h12 : N₁ ≤ N₂) (h1 : done N₁ ω = true) :
    usedSteps done N₂ ω = usedSteps done N₁ ω := by
  obtain ⟨k, hk, hk1, hk0⟩ := exists_first_done h1
  rw [usedSteps_eq_first hmono (le_trans hk h12) hk1 hk0,
    usedSteps_eq_first hmono hk hk1 hk0]

theorem usedSteps_congr {done₁ done₂ : ℕ → (ℕ → Bool) → Bool} {N : ℕ} {ω₁ ω₂ : ℕ → Bool}
    (h : ∀ j < N, done₁ j ω₁ = done₂ j ω₂) :
    usedSteps done₁ N ω₁ = usedSteps done₂ N ω₂ := by
  simp only [usedSteps]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  exact and_congr_right fun hj => by rw [h j hj]

/-! ### Elementary Chernoff exponent helper -/

private lemma chernoff_exp_mono {r μ₁ μ₂ : ℝ} (hr : 0 ≤ r) (hμ₁ : 0 < μ₁)
    (h1 : r ≤ μ₁) (h12 : μ₁ ≤ μ₂) :
    (μ₁ - r) ^ 2 / (2 * μ₁) ≤ (μ₂ - r) ^ 2 / (2 * μ₂) := by
  have hμ₂ : 0 < μ₂ := lt_of_lt_of_le hμ₁ h12
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff : (μ₂ - r) ^ 2 * (2 * μ₁) - (μ₁ - r) ^ 2 * (2 * μ₂) =
      2 * (μ₂ - μ₁) * (μ₁ * μ₂ - r ^ 2) := by ring
  have hprod : r ^ 2 ≤ μ₁ * μ₂ := by nlinarith
  have hnonneg : 0 ≤ 2 * (μ₂ - μ₁) * (μ₁ * μ₂ - r ^ 2) := by
    have : 0 ≤ μ₂ - μ₁ := sub_nonneg.mpr h12
    have : 0 ≤ μ₁ * μ₂ - r ^ 2 := sub_nonneg.mpr hprod
    positivity
  linarith

/-! ### Oracle binomial-domination witness `OBinomWitness` -/

/-- An oracle-parametric prefix-filtration binomial-domination witness for statement `s` from
`(st, ds, hf)` under oracle `O`, with per-attempt randomized cost bound `C`, per-attempt success
probability `pEff`, remaining success budget `m₀`, and deterministic step budget `d₀`. -/
structure OBinomWitness {σ : Type} (O : Oracle σ) (w : ℕ) (p : Program) (s : Stmt)
    (Q : ℕ → ℕ → Outcome → Regs → σ → Assn) (st : State) (ds : σ) (hf : Heap)
    (C : ℕ) (pEff : unitInterval) (m₀ d₀ : ℕ) where
  pos : ℕ → (ℕ → Bool) → ℕ
  done : ℕ → (ℕ → Bool) → Bool
  X : ℕ → (ℕ → Bool) → ℝ
  pos_ge : ∀ i ω, st.pos ≤ pos i ω
  pos_dep : ∀ i, DependsOn (pos i) {j | st.pos ≤ j}
  pos_prefix : ∀ i, PrefixPos (fun ω => some (pos i ω))
  pos_mono : ∀ i ω, pos i ω ≤ pos (i + 1) ω
  done_mono : ∀ i ω, done i ω = true → done (i + 1) ω = true
  done_prefix : ∀ i ω ω', (∀ j < pos i ω, ω' j = ω j) → done i ω' = done i ω
  done_dep : ∀ i, DependsOn (done i) {j | st.pos ≤ j}
  done_meas : ∀ i, Measurable (done i)
  X_meas : ∀ i, Measurable[stoppedAlgebra (fun ω => some (pos (i + 1) ω))] (X i)
  X_dep : ∀ i, DependsOn (X i) {j | st.pos ≤ j}
  X_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1
  X_cond : ∀ i A, MeasurableSet[stoppedAlgebra (fun ω => some (pos i ω))] A →
    coins.real A * (pEff : ℝ) ≤ ∫ ω in A, X i ω ∂coins
  end_ok : ∀ ω N, done N ω = true →
    ∃ o st' ds' cost h' m' d',
      RunsO O w p ω s st ds o st' ds' cost ∧
      st'.pos = pos N ω ∧
      (Q m' d' o st'.regs ds' * Assn.gc) h' 0 ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOkO O.isPriv w ∧
      (m' : ℝ) + (∑ i ∈ Finset.range (usedSteps done N ω), X i ω) ≤ (m₀ : ℝ) ∧
      cost + d' ≤ d₀ + usedSteps done N ω * C
  not_done_bound : ∀ ω N, done N ω = false →
    (∑ i ∈ Finset.range N, X i ω) < (m₀ : ℝ)

/-- Convert `X_cond` on `OBinomWitness` to `ENNReal` measure form on `A ∩ {X i = 1}`. -/
theorem OBinomWitness.X_cond_enn {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : OBinomWitness O w p s Q st ds hf C pEff m₀ d₀)
    (i : ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet[stoppedAlgebra (fun ω => some (W.pos i ω))] A) :
    ENNReal.ofReal (pEff : ℝ) * coins A ≤ coins (A ∩ {ω | W.X i ω = 1}) := by
  have hXm : Measurable (W.X i) := (W.X_meas i).mono (stoppedAlgebra_le _) le_rfl
  have hE : MeasurableSet {ω | W.X i ω = 1} := measurableSet_eq_fun hXm measurable_const
  have hXind : W.X i = {ω | W.X i ω = 1}.indicator (fun _ => (1 : ℝ)) := by
    ext ω
    rcases W.X_bin i ω with h0 | h1
    · simp [h0]
    · simp [h1]
  have hreal := W.X_cond i A hA
  rw [hXind, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one] at hreal
  have h1 : ENNReal.ofReal (coins.real A * (pEff : ℝ)) ≤
      ENNReal.ofReal (coins.real (A ∩ {ω | W.X i ω = 1})) := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul measureReal_nonneg, measureReal_def, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top coins _),
    ENNReal.ofReal_toReal (measure_ne_top coins _), mul_comm] at h1
  exact h1

/-- **Tail bound extraction from `OBinomWitness`** via `Vizing.binomial_domination_of_setIntegral`
and `Vizing.binomial_lower_tail_le` (`Vizing/Prob/Binomial.lean`). -/
theorem OBinomWitness.to_tail {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : OBinomWitness O w p s Q st ds hf C pEff m₀ d₀) (hp : 0 < (pEff : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
        costOfO O w p s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (m₀ : ℝ))) := by
  by_cases hm0 : m₀ = 0
  · subst hm0
    have hexp : Real.exp (-δ * ((0 : ℕ) : ℝ)) = 1 := by simp
    rw [hexp, ENNReal.ofReal_one]
    exact prob_le_one
  · have hm1 : 1 ≤ m₀ := by omega
    have hmR : (1 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm1
    let ℱ := stoppedFiltration (fun i ω => some (W.pos i ω)) fun i ω q₂ hq₂ => by
      simp only [Option.some.injEq] at hq₂
      exact ⟨W.pos i ω, hq₂ ▸ W.pos_mono i ω, rfl⟩
    set N₀ : ℝ := (1 + δ) * (2 * (m₀ : ℝ) / (pEff : ℝ))
    have hN₀_gt2 : (2 : ℝ) < N₀ := by
      have h1 : (2 : ℝ) ≤ 2 * (m₀ : ℝ) / (pEff : ℝ) := by
        rw [le_div_iff₀ hp]; nlinarith [pEff.2.2]
      simp only [N₀]; nlinarith
    set N : ℕ := ⌈N₀⌉₊
    have hN_gt2 : 2 < N := by
      have : (2 : ℝ) < (N : ℝ) := lt_of_lt_of_le hN₀_gt2 (Nat.le_ceil N₀)
      exact_mod_cast this
    set M : ℕ := N - 1
    have hM_pos : 0 < M := by omega
    have hM_lt : (M : ℝ) < N₀ := by
      have hlt : (N : ℝ) < N₀ + 1 := Nat.ceil_lt_add_one (by linarith)
      simp only [M]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hM_ge : N₀ - 1 ≤ (M : ℝ) := by
      have hge : N₀ ≤ (N : ℝ) := Nat.le_ceil N₀
      simp only [M]; rw [Nat.cast_sub (by omega), Nat.cast_one]; linarith
    have hsum_nat : ∀ k' ω, ∃ n : ℕ, ∑ i ∈ Finset.range k', W.X i ω = (n : ℝ) := fun k' ω => by
      induction k' with
      | zero => exact ⟨0, by simp⟩
      | succ k' ih =>
        rcases ih with ⟨n, hn⟩
        rw [Finset.sum_range_succ, hn]
        rcases W.X_bin k' ω with h0 | h1
        · exact ⟨n, by simp [h0]⟩
        · exact ⟨n + 1, by simp [h1]⟩
    have hsub : {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
          costOfO O w p s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf ω} ⊆
        {ω | ∑ i ∈ Finset.range M, W.X i ω ≤ (m₀ : ℝ) - 1} := by
      intro ω hω
      rw [Set.mem_ofPred_eq] at hω ⊢
      cases hd : W.done M ω with
      | true =>
        exfalso
        obtain ⟨o, st', ds', cost, h', m', d', hrun, -, hq, hd', hin', hok', -, hcost_le⟩ := W.end_ok ω M hd
        have hcost_pos : 0 < cost := hrun.cost_pos
        have hcost_le_M : cost ≤ d₀ + M * C := by
          have := Nat.mul_le_mul_right C (usedSteps_le W.done M ω)
          omega
        have hq' : ((fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') o st'.regs ds' * Assn.gc) h' 0 := by
          refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl _ _ hq
          exact (Assn.iSup_apply _ _ _).mpr ⟨m', (Assn.iSup_apply _ _ _).mpr ⟨d', H⟩⟩
        have hend : OEndsAt O w p ω s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf cost :=
          ⟨o, st', ds', h', hrun, hq', hd', hin', hok'⟩
        rw [costOfO_eq_nat_iff.mpr hend, ← ENNReal.ofReal_natCast] at hω
        have hbound_le : (1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ)) ≤ (cost : ℝ) :=
          (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg cost)).mp hω
        have hcost_R : (cost : ℝ) ≤ (d₀ : ℝ) + (M : ℝ) * (C : ℝ) := by exact_mod_cast hcost_le_M
        by_cases hC : C = 0
        · subst hC
          have hd_pos : 0 < d₀ := by omega
          have hdR : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast hd_pos
          simp only [Nat.cast_zero, mul_zero, add_zero] at hbound_le hcost_R
          nlinarith
        · have hCR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hC)
          have hmul : (M : ℝ) * (C : ℝ) < N₀ * (C : ℝ) := mul_lt_mul_of_pos_right hM_lt hCR
          dsimp only [N₀] at hmul
          nlinarith
      | false =>
        have hlt := W.not_done_bound ω M hd
        obtain ⟨n, hn⟩ := hsum_nat M ω
        have hnm : n < m₀ := by rw [hn] at hlt; exact Nat.cast_lt.mp hlt
        have hn1 : (n : ℝ) + 1 ≤ (m₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hnm
        linarith
    have hdom := binomial_domination_of_setIntegral ℱ M pEff
      (fun i _ => W.X_meas i) (fun i _ => W.X_bin i) (fun i _ A hA => W.X_cond i A hA) ((m₀ : ℝ) - 1)
    set r_th : ℝ := (m₀ : ℝ) - 1
    set μ₁ : ℝ := (N₀ - 1) * (pEff : ℝ)
    set μM : ℝ := (M : ℝ) * (pEff : ℝ)
    have hr_nn : 0 ≤ r_th := sub_nonneg.mpr hmR
    have hμ₁_eq : μ₁ = 2 * (1 + δ) * (m₀ : ℝ) - (pEff : ℝ) := by
      simp only [μ₁, N₀]; field_simp [hp.ne']
    have hμ₁_pos : 0 < μ₁ := by rw [hμ₁_eq]; nlinarith [pEff.2.2]
    have hr_le_μ₁ : r_th ≤ μ₁ := by rw [hμ₁_eq]; simp only [r_th]; nlinarith [pEff.2.2]
    have hμ₁_le_μM : μ₁ ≤ μM := mul_le_mul_of_nonneg_right hM_ge hp.le
    have htail := binomial_lower_tail_le M pEff hp hM_pos (hr_le_μ₁.trans hμ₁_le_μM)
    have hexp_mono := chernoff_exp_mono hr_nn hμ₁_pos hr_le_μ₁ hμ₁_le_μM
    have hexp_ge : δ * (m₀ : ℝ) ≤ (μ₁ - r_th) ^ 2 / (2 * μ₁) := by
      rw [le_div_iff₀ (by positivity)]
      have hnum : μ₁ - r_th = (1 + 2 * δ) * (m₀ : ℝ) + (1 - (pEff : ℝ)) := by
        rw [hμ₁_eq]; simp only [r_th]; ring
      rw [hnum, hμ₁_eq]
      nlinarith [pEff.2.1, pEff.2.2]
    have hreal : coins.real {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
          costOfO O w p s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf ω} ≤
        Real.exp (-δ * (m₀ : ℝ)) :=
      calc coins.real _
          ≤ coins.real {ω | ∑ i ∈ Finset.range M, W.X i ω ≤ r_th} := measureReal_mono hsub
        _ ≤ (bernoulliPi M pEff).real {z | ∑ i : Fin M, z i ≤ r_th} := hdom
        _ ≤ Real.exp (-((μM - r_th) ^ 2 / (2 * μM))) := htail
        _ ≤ Real.exp (-((μ₁ - r_th) ^ 2 / (2 * μ₁))) := Real.exp_le_exp.mpr (neg_le_neg hexp_mono)
        _ ≤ Real.exp (-δ * (m₀ : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    rw [← ENNReal.ofReal_toReal (measure_ne_top coins _)]
    exact ENNReal.ofReal_le_ofReal (by simpa [measureReal_def] using hreal)

/-- **General-`pEff` Lemma 10.1 tail bound extraction from `OBinomWitness`**: for any
per-attempt success probability `pEff > 0` (including rejection-sampling probabilities `< 1 / 4`
from `randBelowMask`), whenever `lam / 100 ≤ m₀`, total cost exceeds
`(1 + δ) * (d₀ + (2 * m₀ / pEff) * C)` with probability at most `exp (-δ * (lam / 100))`. -/
theorem OBinomWitness.to_tail_lemma_10_1_of_p {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s : Stmt} {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {C m₀ d₀ : ℕ} {pEff : unitInterval} (hp : 0 < (pEff : ℝ))
    {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (W : OBinomWitness O w p s Q st ds hf C pEff m₀ d₀) {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
        costOfO O w p s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (lam / 100))) :=
  (W.to_tail hp hδ).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))

/-- **Lemma 10.1 tail bound extraction from `OBinomWitness` at `pEff = 1 / 4`**, derived directly
from `OBinomWitness.to_tail_lemma_10_1_of_p`. -/
theorem OBinomWitness.to_tail_lemma_10_1 {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {C m₀ d₀ : ℕ} (_hm : 0 < m₀) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (W : OBinomWitness O w p s Q st ds hf C ⟨1 / 4, by norm_num, by norm_num⟩ m₀ d₀)
    {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (8 * (m₀ : ℝ)) * (C : ℝ))) ≤
        costOfO O w p s (fun o ρ ds' => ⨆ m', ⨆ d', Q m' d' o ρ ds') st ds hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (lam / 100))) := by
  have h := W.to_tail_lemma_10_1_of_p (by norm_num) hlam hδ
  have heq : 2 * (m₀ : ℝ) / ((⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval) : ℝ) =
      8 * (m₀ : ℝ) := by
    norm_num; ring
  simpa only [heq] using h

/-! ### Non-oracle specialization `BinomWitness` (derived from `OBinomWitness Oracle.none`) -/

/-- A prefix-filtration binomial-domination witness for statement `s` from `(st, hf)` with
per-attempt randomized cost bound `C`, per-attempt success probability `pEff`, remaining
success budget `m₀`, and deterministic step budget `d₀`. -/
structure BinomWitness (w : ℕ) (p : Program) (s : Stmt)
    (Q : ℕ → ℕ → Outcome → Regs → Assn) (st : State) (hf : Heap)
    (C : ℕ) (pEff : unitInterval) (m₀ d₀ : ℕ) where
  pos : ℕ → (ℕ → Bool) → ℕ
  done : ℕ → (ℕ → Bool) → Bool
  X : ℕ → (ℕ → Bool) → ℝ
  pos_ge : ∀ i ω, st.pos ≤ pos i ω
  pos_dep : ∀ i, DependsOn (pos i) {j | st.pos ≤ j}
  pos_prefix : ∀ i, PrefixPos (fun ω => some (pos i ω))
  pos_mono : ∀ i ω, pos i ω ≤ pos (i + 1) ω
  done_mono : ∀ i ω, done i ω = true → done (i + 1) ω = true
  done_prefix : ∀ i ω ω', (∀ j < pos i ω, ω' j = ω j) → done i ω' = done i ω
  done_dep : ∀ i, DependsOn (done i) {j | st.pos ≤ j}
  done_meas : ∀ i, Measurable (done i)
  X_meas : ∀ i, Measurable[stoppedAlgebra (fun ω => some (pos (i + 1) ω))] (X i)
  X_dep : ∀ i, DependsOn (X i) {j | st.pos ≤ j}
  X_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1
  X_cond : ∀ i A, MeasurableSet[stoppedAlgebra (fun ω => some (pos i ω))] A →
    coins.real A * (pEff : ℝ) ≤ ∫ ω in A, X i ω ∂coins
  end_ok : ∀ ω N, done N ω = true →
    ∃ o st' cost h' m' d',
      Runs w p ω s st o st' cost ∧
      st'.pos = pos N ω ∧
      (Q m' d' o st'.regs * Assn.gc) h' 0 ∧
      h'.Disjoint hf ∧ (h'.union hf).In st'.mem ∧ h'.AddrOk w ∧
      (m' : ℝ) + (∑ i ∈ Finset.range (usedSteps done N ω), X i ω) ≤ (m₀ : ℝ) ∧
      cost + d' ≤ d₀ + usedSteps done N ω * C
  not_done_bound : ∀ ω N, done N ω = false →
    (∑ i ∈ Finset.range N, X i ω) < (m₀ : ℝ)

/-- Convert a non-oracle `BinomWitness` into `OBinomWitness Oracle.none`. -/
def BinomWitness.toO {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : BinomWitness w p s Q st hf C pEff m₀ d₀) :
    OBinomWitness Oracle.none w p s (fun m d o ρ _ => Q m d o ρ) st () hf C pEff m₀ d₀ where
  pos := W.pos
  done := W.done
  X := W.X
  pos_ge := W.pos_ge
  pos_dep := W.pos_dep
  pos_prefix := W.pos_prefix
  pos_mono := W.pos_mono
  done_mono := W.done_mono
  done_prefix := W.done_prefix
  done_dep := W.done_dep
  done_meas := W.done_meas
  X_meas := W.X_meas
  X_dep := W.X_dep
  X_bin := W.X_bin
  X_cond := W.X_cond
  end_ok := fun ω N hd => by
    obtain ⟨o, st', cost, h', m', d', hr, hpos, hq, hd', hin', hok', hm, hc⟩ := W.end_ok ω N hd
    exact ⟨o, st', (), cost, h', m', d', runsO_none_iff.mpr hr, hpos, hq, hd', hin',
      Heap.addrOkO_false_iff.mpr hok', hm, hc⟩
  not_done_bound := W.not_done_bound

/-- Convert an `OBinomWitness Oracle.none` into a non-oracle `BinomWitness`. -/
def OBinomWitness.ofNone {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : OBinomWitness Oracle.none w p s (fun m d o ρ _ => Q m d o ρ) st () hf C pEff m₀ d₀) :
    BinomWitness w p s Q st hf C pEff m₀ d₀ where
  pos := W.pos
  done := W.done
  X := W.X
  pos_ge := W.pos_ge
  pos_dep := W.pos_dep
  pos_prefix := W.pos_prefix
  pos_mono := W.pos_mono
  done_mono := W.done_mono
  done_prefix := W.done_prefix
  done_dep := W.done_dep
  done_meas := W.done_meas
  X_meas := W.X_meas
  X_dep := W.X_dep
  X_bin := W.X_bin
  X_cond := W.X_cond
  end_ok := fun ω N hd => by
    obtain ⟨o, st', _, cost, h', m', d', hr, hpos, hq, hd', hin', hok', hm, hc⟩ := W.end_ok ω N hd
    exact ⟨o, st', cost, h', m', d', runsO_none_iff.mp hr, hpos, hq, hd', hin', hok'.addrOk, hm, hc⟩
  not_done_bound := W.not_done_bound

theorem BinomWitness.X_cond_enn {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : BinomWitness w p s Q st hf C pEff m₀ d₀)
    (i : ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet[stoppedAlgebra (fun ω => some (W.pos i ω))] A) :
    ENNReal.ofReal (pEff : ℝ) * coins A ≤ coins (A ∩ {ω | W.X i ω = 1}) :=
  W.toO.X_cond_enn i hA

theorem BinomWitness.to_tail {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ : ℕ}
    (W : BinomWitness w p s Q st hf C pEff m₀ d₀) (hp : 0 < (pEff : ℝ))
    {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
        costOf w p s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ) st hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (m₀ : ℝ))) := by
  simpa only [← costOfO_none] using W.toO.to_tail hp hδ

/-- **General-`pEff` Lemma 10.1 tail bound extraction from `BinomWitness`**. -/
theorem BinomWitness.to_tail_lemma_10_1_of_p {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C m₀ d₀ : ℕ} {pEff : unitInterval} (hp : 0 < (pEff : ℝ))
    {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (W : BinomWitness w p s Q st hf C pEff m₀ d₀) {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (2 * (m₀ : ℝ) / (pEff : ℝ)) * (C : ℝ))) ≤
        costOf w p s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ) st hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (lam / 100))) := by
  simpa only [← costOfO_none] using W.toO.to_tail_lemma_10_1_of_p hp hlam hδ

theorem BinomWitness.to_tail_lemma_10_1 {w : ℕ} {p : Program} {s : Stmt}
    {Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C m₀ d₀ : ℕ} (hm : 0 < m₀) {lam : ℝ} (hlam : lam / 100 ≤ (m₀ : ℝ))
    (W : BinomWitness w p s Q st hf C ⟨1 / 4, by norm_num, by norm_num⟩ m₀ d₀)
    {δ : ℝ} (hδ : 0 < δ) :
    coins {ω | ENNReal.ofReal ((1 + δ) * ((d₀ : ℝ) + (8 * (m₀ : ℝ)) * (C : ℝ))) ≤
        costOf w p s (fun o ρ => ⨆ m', ⨆ d', Q m' d' o ρ) st hf ω} ≤
      ENNReal.ofReal (Real.exp (-δ * (lam / 100))) := by
  simpa only [← costOfO_none] using W.toO.to_tail_lemma_10_1 hm hlam hδ

end Vizing
