module

public import Vizing.MSVA.Record
public import Vizing.MSVA.Properties
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# MSVA Amortized Step-Count Bound (Lemma 6.6 of [BernshteynD23])

This file proves **Lemma 6.6 of [BernshteynD23]** (`arxiv.tex:3196-3220`) in the loopless
multigraph form of [Dhawan24]:
- `msvaLoop_pot_le` / `lemma_6_6_running`: potential-function amortization along `msvaLoop`
  showing that `st.stepCount + 2 * st.steps.length * (Δ + 2 * ℓ)` increases by at most
  `5 * Δ + 12 * ℓ + 4` per `while`-loop iteration (covering both forward steps and arbitrary
  rollbacks).
- `lemma_6_6_done`: if `msvaRun` terminates on iteration `t + 1` returning `.done C deltas steps`,
  then `steps ≤ (Δ + 4 * ℓ + 2) + t * (5 * Δ + 12 * ℓ + 4) + 1`,
  `C.length ≤ 1 + (t + 1) * (Δ + 2 * ℓ)`, and (when `κ ≤ 2 * Δ`) the total elementary step count
  including the final `Shift(φ, C)` (`C.length` steps) and happy-color scan (`κ` steps) satisfies
  `steps + C.length + κ ≤ (t + 1) * (6 * Δ + 14 * ℓ + 4)`.
- `msvaRun_done_of_maxDeg_one`: deterministic `t = 0` termination when `Δ = 1`.
- `two_mul_card_edges_le_mul_card`: handshaking bound `2 * G.edges.card ≤ Δ * Fintype.card V`.
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Chain-length bound -/

/-- The length of `chainOfSteps e steps` is at most `1 + steps.length * (Δ + 2 * ℓ)` whenever
every recorded fan has length `≤ Δ` and every recorded path has length `≤ 2 * ℓ`. -/
theorem chainOfSteps_length_le {Δ ℓ : ℕ} (e : E) (steps : List (StepRecord V E))
    (hb : ∀ r ∈ steps, r.fan.length ≤ Δ ∧ r.path.length ≤ 2 * ℓ) :
    (chainOfSteps e steps).length ≤ 1 + steps.length * (Δ + 2 * ℓ) := by
  induction steps using List.reverseRecOn with
  | nil => simp [chainOfSteps]
  | append_singleton s r ih =>
    rw [chainOfSteps_append_singleton]
    have hs : ∀ q ∈ s, q.fan.length ≤ Δ ∧ q.path.length ≤ 2 * ℓ :=
      fun q hq => hb q (List.mem_append_left _ hq)
    have hr := hb r (by simp)
    have hih := ih hs
    simp only [chainSum, List.length_append, List.length_tail, List.length_singleton]
    have hmul : (s.length + 1) * (Δ + 2 * ℓ) = s.length * (Δ + 2 * ℓ) + (Δ + 2 * ℓ) := by
      rw [Nat.add_mul, one_mul]
    omega

/-! ### Lemma 6.6: Potential-function amortization -/

/-- Potential-function amortization along `msvaLoop`: with potential
`Φ(st) = 2 * st.steps.length * (Δ + 2 * ℓ)`, each `.cont` iteration increases
`st.stepCount + Φ(st)` by at most `5 * Δ + 12 * ℓ + 4`, and increases `st.steps.length`
by at most `1`. -/
theorem msvaLoop_pot_le [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    {e : E} {x : V} {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {st0 st : MSVAState V E} (hinv : MSVAInv G κ φ e x ℓ st0)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ)
    {acc ds : List ℤ}
    (hrun : msvaLoop G κ ℓ st0 ls acc = .running st ds) :
    st.steps.length ≤ st0.steps.length + ls.length ∧
      st.stepCount + 2 * st.steps.length * (Δ + 2 * ℓ) ≤
        st0.stepCount + 2 * st0.steps.length * (Δ + 2 * ℓ) + ls.length * (5 * Δ + 12 * ℓ + 4) := by
  induction ls generalizing st0 acc with
  | nil =>
    simp only [msvaLoop, MSVARunResult.running.injEq] at hrun
    rcases hrun with ⟨rfl, _⟩
    simp
  | cons ℓ' rest ih =>
    simp only [msvaLoop] at hrun
    have ⟨hℓ'1, hℓ'2⟩ := hls ℓ' List.mem_cons_self
    cases hst : msvaStep G κ ℓ st0 ℓ' with
    | done C steps => rw [hst] at hrun; simp at hrun
    | fail steps => exact (lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2 steps hst).elim
    | cont st1 d hit =>
      rw [hst] at hrun
      have hinv1 := lemma_5_6_step hκ hμ hinv hℓ hℓ'1 hℓ'2 hst
      have hcost := msvaStep_stepCount_le hκ hμ hΔ hinv hℓ hℓ'1 hℓ'2 hst
      have hd_le := msvaStep_cont_delta_le_one hst
      have hlen1 : st1.steps.length ≤ st0.steps.length + 1 := by omega
      have hpot1 : st1.stepCount + 2 * st1.steps.length * (Δ + 2 * ℓ) ≤
          st0.stepCount + 2 * st0.steps.length * (Δ + 2 * ℓ) + (5 * Δ + 12 * ℓ + 4) := by
        have hsum : (st0.steps.length + 1 - st1.steps.length) + st1.steps.length =
            st0.steps.length + 1 := by omega
        have hmul : 2 * (st0.steps.length + 1 - st1.steps.length) * (Δ + 2 * ℓ) +
            2 * st1.steps.length * (Δ + 2 * ℓ) =
            2 * st0.steps.length * (Δ + 2 * ℓ) + 2 * (Δ + 2 * ℓ) := by
          calc 2 * (st0.steps.length + 1 - st1.steps.length) * (Δ + 2 * ℓ) +
                2 * st1.steps.length * (Δ + 2 * ℓ)
              = 2 * ((st0.steps.length + 1 - st1.steps.length) + st1.steps.length) *
                  (Δ + 2 * ℓ) := by ring
            _ = 2 * (st0.steps.length + 1) * (Δ + 2 * ℓ) := by rw [hsum]
            _ = 2 * st0.steps.length * (Δ + 2 * ℓ) + 2 * (Δ + 2 * ℓ) := by ring
        omega
      obtain ⟨hih_len, hih_pot⟩ :=
        ih hinv1 (fun a ha => hls a (List.mem_cons_of_mem _ ha)) hrun
      refine ⟨by simp only [List.length_cons]; omega, ?_⟩
      simp only [List.length_cons]
      have hmul_rest : (rest.length + 1) * (5 * Δ + 12 * ℓ + 4) =
          rest.length * (5 * Δ + 12 * ℓ + 4) + (5 * Δ + 12 * ℓ + 4) := by ring
      omega

/-- Amortized step-count bound for a running prefix of `msvaRun` of length `t`. -/
theorem lemma_6_6_running [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ)
    {st : MSVAState V E} {ds : List ℤ}
    (hrun : msvaRun G κ φ e x hx ℓ ls = .running st ds) :
    st.steps.length ≤ ls.length ∧
      st.stepCount + 2 * st.steps.length * (Δ + 2 * ℓ) ≤
        (Δ + 4 * ℓ + 2) + ls.length * (5 * Δ + 12 * ℓ + 4) := by
  have hinv0 := lemma_5_6_init hφ hκ hμ he hnone hx (ℓ := ℓ) (by omega)
  have hinit_cost := msvaInit_stepCount_le hφ hκ hμ he hnone hx (ℓ := ℓ) (by omega)
  have hdx : G.deg x ≤ Δ := hΔ x
  obtain ⟨hlen, hpot⟩ := msvaLoop_pot_le hκ hμ hΔ hℓ hinv0 hls hrun
  have h0len : (msvaInit G κ φ e x hx ℓ).steps.length = 0 := rfl
  rw [h0len] at hlen hpot
  simp only [Nat.zero_add, mul_zero, zero_mul, add_zero] at hlen hpot
  exact ⟨hlen, by omega⟩

/-- **Lemma 6.6 of [BernshteynD23]** (`arxiv.tex:3196-3220`, multigraph form):
if `msvaRun` is still running after `t` iterations (`ls.take t`) and terminates on iteration
`t + 1` (`ls = ls.take t ++ [ℓ']`) with `.done C deltas totalSteps`, then:
1. `totalSteps ≤ (Δ + 4 * ℓ + 2) + t * (5 * Δ + 12 * ℓ + 4) + 1`,
2. `C.length ≤ 1 + (t + 1) * (Δ + 2 * ℓ)`,
3. if `κ ≤ 2 * Δ`, then the total elementary work including shifting along `C` (`C.length`)
   and finding a happy color (`κ`) satisfies
   `totalSteps + C.length + κ ≤ (t + 1) * (6 * Δ + 14 * ℓ + 4)`. -/
theorem lemma_6_6_done [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ Δ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ : ∀ z, G.deg z ≤ Δ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} {ℓ' : ℕ} (hls : ∀ a ∈ ls, ℓ ≤ a ∧ a < 2 * ℓ)
    {st : MSVAState V E} {ds : List ℤ}
    (hprev : msvaRun G κ φ e x hx ℓ ls = .running st ds)
    {C : List E} {deltas : List ℤ} {totalSteps : ℕ}
    (hdone : msvaRun G κ φ e x hx ℓ (ls ++ [ℓ']) = .done C deltas totalSteps) :
    totalSteps ≤ (Δ + 4 * ℓ + 2) + ls.length * (5 * Δ + 12 * ℓ + 4) + 1 ∧
      C.length ≤ 1 + (ls.length + 1) * (Δ + 2 * ℓ) ∧
      (κ ≤ 2 * Δ → totalSteps + C.length + κ ≤ (ls.length + 1) * (6 * Δ + 14 * ℓ + 4)) := by
  have hinv_st : MSVAInv G κ φ e x ℓ st := by
    have h := lemma_5_6_run hφ hκ hμ he hnone hx hℓ hls
    rwa [hprev] at h
  obtain ⟨hlen_st, hpot_st⟩ := lemma_6_6_running hφ hκ hμ hΔ he hnone hx hℓ hls hprev
  have hstep_done : msvaStep G κ ℓ st ℓ' = .done C totalSteps := by
    unfold msvaRun at hprev hdone
    rw [msvaLoop_append, hprev] at hdone
    simp only [msvaLoop] at hdone
    cases hst : msvaStep G κ ℓ st ℓ' with
    | done C' s' =>
      rw [hst] at hdone
      injection hdone with hC _ hs
      subst hC; subst hs; rfl
    | cont _ _ _ => rw [hst] at hdone; simp at hdone
    | fail _ => rw [hst] at hdone; simp at hdone
  -- Extract `C` and `totalSteps` from `msvaStep = .done`.
  have hdone_eq : C = chainSum (chainSum (chainOfSteps st.startEdge st.steps) st.candF) st.candP ∧
      totalSteps = st.stepCount + 1 ∧ st.candP.length < 2 * ℓ := by
    unfold msvaStep at hstep_done
    by_cases hlt : st.candP.length < 2 * ℓ
    · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep_done
      injection hstep_done with hC hs
      exact ⟨hC.symm, hs.symm, hlt⟩
    · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep_done
      dsimp only at hstep_done
      by_cases hu : ((walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
          (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
          G.ends ((st.candP.take ℓ').getLastD st.startEdge)
      · rw [dite_eq_left_of_eq_true (eq_true hu)] at hstep_done
        cases hscan : scanIntersection G _ _ _ _ _ with
        | some hit =>
          rw [hscan] at hstep_done; dsimp only at hstep_done; split_ifs at hstep_done
        | none =>
          rw [hscan] at hstep_done; dsimp only at hstep_done; split_ifs at hstep_done
      · rw [dite_eq_right_of_eq_false (eq_false hu)] at hstep_done; simp at hstep_done
  obtain ⟨hC_eq, hsteps_eq, hPlt⟩ := hdone_eq
  have hsteps_bound : totalSteps ≤ (Δ + 4 * ℓ + 2) + ls.length * (5 * Δ + 12 * ℓ + 4) + 1 := by
    omega
  have hseg_b : ∀ r ∈ st.steps, r.fan.length ≤ Δ ∧ r.path.length ≤ 2 * ℓ := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨hci, _, _, htr2, hpeq⟩ := hinv_st.hsteps i hi
    refine ⟨le_trans hci.hF.length_le_deg (hΔ _), ?_⟩
    rw [hpeq, List.length_take]; omega
  have hC0_len := chainOfSteps_length_le st.startEdge st.steps hseg_b
  have hcandF_len : st.candF.length ≤ Δ := le_trans hinv_st.hcand.hF.length_le_deg (hΔ _)
  have hC_len : C.length ≤ 1 + (ls.length + 1) * (Δ + 2 * ℓ) := by
    rw [hC_eq]
    simp only [chainSum, List.length_append, List.length_tail]
    have hmul_st : st.steps.length * (Δ + 2 * ℓ) ≤ ls.length * (Δ + 2 * ℓ) :=
      Nat.mul_le_mul_right _ hlen_st
    have hmul_succ : (ls.length + 1) * (Δ + 2 * ℓ) = ls.length * (Δ + 2 * ℓ) + (Δ + 2 * ℓ) := by
      ring
    omega
  refine ⟨hsteps_bound, hC_len, fun hκ_le => ?_⟩
  have hmul_all : (ls.length + 1) * (6 * Δ + 14 * ℓ + 4) =
      (6 * Δ + 14 * ℓ + 4) + ls.length * (5 * Δ + 12 * ℓ + 4) + ls.length * (Δ + 2 * ℓ) := by
    ring
  have hmul_succ : (ls.length + 1) * (Δ + 2 * ℓ) = ls.length * (Δ + 2 * ℓ) + (Δ + 2 * ℓ) := by
    ring
  omega

/-! ### Deterministic `t = 0` termination when `Δ = 1` -/

/-- When `∀ z, G.deg z ≤ 1` (`Δ = 1`), every color in `{1, …, κ}` is missing at `x` (since `e` is
the unique edge incident to `x` and is uncolored), so `firstChain` immediately returns a happy
length-1 path and `msvaRun` terminates on step 1 (`t = 0`) for any `ℓ'`. -/
theorem msvaRun_done_of_maxDeg_one [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    (hΔ1 : ∀ z, G.deg z ≤ 1)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (ℓ' : ℕ) :
    (msvaInit G κ φ e x hx ℓ).candP.length = 1 ∧
      ∃ C totalSteps,
        msvaRun G κ φ e x hx ℓ [ℓ'] = .done C [] totalSteps ∧
        totalSteps ≤ 4 * ℓ + 4 ∧
        C.length ≤ 2 := by
  have hall_miss : ∀ c, c ∈ Finset.Icc 1 κ → c ∈ G.miss κ φ x := by
    intro c hc
    rw [EdgeGraph.mem_miss]
    refine ⟨Finset.mem_Icc.mp hc, fun e' he' hxe' hcol => ?_⟩
    have he_inc : e ∈ G.incident x := EdgeGraph.mem_incident.mpr ⟨he, hx⟩
    have he'_inc : e' ∈ G.incident x := EdgeGraph.mem_incident.mpr ⟨he', hxe'⟩
    have hcard : (G.incident x).card ≤ 1 := hΔ1 x
    have heq : e' = e :=
      Finset.card_le_one.mp hcard e' he'_inc e he_inc
    rw [heq, hnone] at hcol
    simp at hcol
  -- `firstVizingFan` outputs a color `β ∈ G.miss κ φ (fanVEnd ...) ⊆ Finset.Icc 1 κ`,
  -- hence `β ∈ G.miss κ φ x`, so `firstChain` takes the immediate happy-fan branch.
  obtain ⟨_, _, _, _, _, _, _, hβ_miss, _⟩ := lemma_A_1 hφ hκ hμ he hnone hx
  set out := firstVizingFan G κ φ e hx
  have hβ_Icc : out.color ∈ Finset.Icc 1 κ :=
    Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_miss).1
  have hβ_miss_x : out.color ∈ G.miss κ φ x := hall_miss out.color hβ_Icc
  have hinitP : (msvaInit G κ φ e x hx ℓ).candP = [out.fan.getLastD e] := by
    simp only [msvaInit, firstChain, out, hβ_miss_x, ↓reduceIte]
  have hlenP : (msvaInit G κ φ e x hx ℓ).candP.length = 1 := by rw [hinitP]; rfl
  have hlt : (msvaInit G κ φ e x hx ℓ).candP.length < 2 * ℓ := by omega
  have hstep : msvaStep G κ ℓ (msvaInit G κ φ e x hx ℓ) ℓ' =
      .done (chainSum (chainSum (chainOfSteps (msvaInit G κ φ e x hx ℓ).startEdge
          (msvaInit G κ φ e x hx ℓ).steps) (msvaInit G κ φ e x hx ℓ).candF)
        (msvaInit G κ φ e x hx ℓ).candP)
        ((msvaInit G κ φ e x hx ℓ).stepCount + 1) := by
    unfold msvaStep
    rw [ite_eq_left_iff.mpr fun h => absurd hlt h]
  have hrun : msvaRun G κ φ e x hx ℓ [ℓ'] =
      .done (chainSum (chainSum (chainOfSteps (msvaInit G κ φ e x hx ℓ).startEdge
          (msvaInit G κ φ e x hx ℓ).steps) (msvaInit G κ φ e x hx ℓ).candF)
        (msvaInit G κ φ e x hx ℓ).candP) []
        ((msvaInit G κ φ e x hx ℓ).stepCount + 1) := by
    simp only [msvaRun, msvaLoop, hstep, List.reverse_nil]
  have hsc := msvaInit_stepCount_le hφ hκ hμ he hnone hx hℓ
  have hdx : G.deg x ≤ 1 := hΔ1 x
  have hFlen : (msvaInit G κ φ e x hx ℓ).candF.length ≤ 1 := by
    have hF : IsFan G x (msvaInit G κ φ e x hx ℓ).candF := by
      have h52 := lemma_5_2 hφ hκ hμ he hnone hx hℓ
      exact h52.1
    exact le_trans hF.length_le_deg hdx
  refine ⟨hlenP, _, _, hrun, by omega, ?_⟩
  simp only [msvaInit, chainOfSteps, List.foldl_nil, chainSum, List.length_append, List.length_tail,
    List.length_singleton]
  have h1 : (firstChain G κ φ e hx ℓ).fan.length ≤ 1 := hFlen
  have h2 : (firstChain G κ φ e hx ℓ).path.length = 1 := hlenP
  omega

/-! ### Handshaking bound (`2 m ≤ Δ n`) -/

/-- Handshaking bound for a loopless finite multigraph: if `∀ z, G.deg z ≤ Δ`, then
`2 * G.edges.card ≤ Δ * Fintype.card V`. -/
theorem two_mul_card_edges_le_mul_card [Fintype V] [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) {Δ : ℕ} (hΔ : ∀ z, G.deg z ≤ Δ) :
    2 * G.edges.card ≤ Δ * Fintype.card V := by
  rw [← card_orientedEdges G]
  let tgt : Finset (Σ v : V, E) := Finset.univ.sigma fun v => G.incident v
  have hinj : (orientedEdges G).card ≤ tgt.card := by
    refine Finset.card_le_card_of_injOn (fun p => ⟨p.2, p.1⟩) ?_ ?_
    · intro p hp
      rw [Finset.mem_coe, mem_orientedEdges] at hp
      rw [Finset.mem_coe, Finset.mem_sigma]
      exact ⟨Finset.mem_univ _, EdgeGraph.mem_incident.mpr hp⟩
    · intro p₁ _ p₂ _ heq
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have h1 : p₁.1 = p₂.1 := by
        cases p₁; cases p₂; simp only at h2; subst h2
        simpa using heq
      exact Prod.ext h1 h2
  calc (orientedEdges G).card
      ≤ tgt.card := hinj
    _ = ∑ v : V, G.deg v := by
        simp only [tgt, Finset.card_sigma, EdgeGraph.deg]
    _ ≤ ∑ _v : V, Δ := Finset.sum_le_sum fun v _ => hΔ v
    _ = Δ * Fintype.card V := by simp [mul_comm]

end Vizing.MSVA
