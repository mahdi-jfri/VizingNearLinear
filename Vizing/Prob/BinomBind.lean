module

public import Vizing.Prob.BinomWitness
import Mathlib.Tactic.Linarith

/-!
# Prefix-filtration concatenation (`OBinomWitness.bind` and `BinomWitness.bind`)

Concatenates an `OBinomWitness` (and at `Oracle.none`, a `BinomWitness`) for `s₁` with a
continuation witness for `s₂` along the prefix stopping-time filtration, powering both sequential
composition (`OTriBinom.seq`, `TriBinom.seq`) and outer bounded-round loops (`OTriBinom.loop_det`,
`TriBinom.loop_det`) in `Vizing/Prob/OBinomLogic.lean` and `Vizing/Prob/BinomLogic.lean`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-! ### Oracle-parametric prefix-filtration concatenation (`OBinomWitness.bind`) -/

/-- Concatenate an `OBinomWitness` for `s₁` with a continuation `OBinomWitness` for `s₂` whenever
`s₁` finishes normally, adding `addCost` to the deterministic budget `d₀`. Powers both sequential
composition (`.seq`, `addCost = 1`) and outer bounded loops (`.loop`, `addCost = e.size + 1`). -/
noncomputable def OBinomWitness.bind {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {s₁ s₂ s_out : Stmt}
    {R Q : ℕ → ℕ → Outcome → Regs → σ → Assn} {st : State} {ds : σ} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ addCost : ℕ}
    (W₁ : OBinomWitness O w p s₁ R st ds hf C pEff m₀ d₀)
    (hret : ∀ m₁ d₁ v ρ ds₁, R m₁ d₁ (.returned v) ρ ds₁ ≤ Q m₁ d₁ (.returned v) ρ ds₁ * Assn.gc)
    (hruns_ret : ∀ ω v st₁ ds₁ cost₁,
      RunsO O w p ω s₁ st ds (.returned v) st₁ ds₁ cost₁ →
      RunsO O w p ω s_out st ds (.returned v) st₁ ds₁ (addCost + cost₁))
    (hruns_norm : ∀ ω st₁ ds₁ cost₁ o₂ st₂ ds₂ cost₂,
      RunsO O w p ω s₁ st ds .normal st₁ ds₁ cost₁ →
      RunsO O w p ω s₂ st₁ ds₁ o₂ st₂ ds₂ cost₂ →
      RunsO O w p ω s_out st ds o₂ st₂ ds₂ (addCost + cost₁ + cost₂))
    (hW₂ : ∀ m₁ d₁ st₁ ds₁ h₁, (R m₁ d₁ .normal st₁.regs ds₁ * Assn.gc) h₁ 0 →
      h₁.Disjoint hf → (h₁.union hf).In st₁.mem → h₁.AddrOkO O.isPriv w → WordsOk w st₁ →
      Nonempty (OBinomWitness O w p s₂ Q st₁ ds₁ hf C pEff m₁ d₁))
    (hw : WordsOk w st) :
    OBinomWitness O w p s_out Q st ds hf C pEff m₀ (d₀ + addCost) := by
  classical
  let GoodMid (o₁ : Outcome) (st₁ : State) (ds₁ : σ) (cost₁ N₁ : ℕ) (S₁ : ℝ) (md : ℕ × ℕ) : Prop :=
    (∃ h₁, (R md.1 md.2 o₁ st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
      (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w) ∧
    (md.1 : ℝ) + S₁ ≤ (m₀ : ℝ) ∧ cost₁ + md.2 ≤ d₀ + N₁ * C
  let pickMD (o₁ : Outcome) (st₁ : State) (ds₁ : σ) (cost₁ N₁ : ℕ) (S₁ : ℝ) : ℕ × ℕ :=
    if h : ∃ md, GoodMid o₁ st₁ ds₁ cost₁ N₁ S₁ md then h.choose else (0, 0)
  let pickW₂ (m₁ d₁ : ℕ) (st₁ : State) (ds₁ : σ) :
      Option (OBinomWitness O w p s₂ Q st₁ ds₁ hf C pEff m₁ d₁) :=
    if h : ∃ h₁, (R m₁ d₁ .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
        (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w ∧ WordsOk w st₁ then
      some (Classical.choice (hW₂ m₁ d₁ st₁ ds₁ h.choose h.choose_spec.1 h.choose_spec.2.1
        h.choose_spec.2.2.1 h.choose_spec.2.2.2.1 h.choose_spec.2.2.2.2))
    else none
  let τ₁ (i : ℕ) (ω : ℕ → Bool) : Option (ℕ × (ℕ × Outcome × State × σ × ℕ × ℕ × ℕ)) :=
    if h : W₁.done i ω = true then
      let N₁ := usedSteps W₁.done i ω
      let hok := W₁.end_ok ω N₁ (done_usedSteps W₁.done_mono h)
      let o₁ := hok.choose
      let st₁ := hok.choose_spec.choose
      let ds₁ := hok.choose_spec.choose_spec.choose
      let cost₁ := hok.choose_spec.choose_spec.choose_spec.choose
      let S₁ := ∑ j ∈ Finset.range N₁, W₁.X j ω
      let md := pickMD o₁ st₁ ds₁ cost₁ N₁ S₁
      some (st₁.pos, (N₁, o₁, st₁, ds₁, cost₁, md.1, md.2))
    else none
  have hτ₁_spec : ∀ i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁,
      τ₁ i ω = some (q, (N₁, o₁, st₁, ds₁, cost₁, m₁, d₁)) →
      W₁.done i ω = true ∧ N₁ = usedSteps W₁.done i ω ∧ N₁ ≤ i ∧
      W₁.done N₁ ω = true ∧ (∀ j < N₁, W₁.done j ω = false) ∧
      q = st₁.pos ∧ st₁.pos = W₁.pos N₁ ω ∧ RunsO O w p ω s₁ st ds o₁ st₁ ds₁ cost₁ ∧
      WordsOk w st₁ ∧
      GoodMid o₁ st₁ ds₁ cost₁ N₁ (∑ j ∈ Finset.range N₁, W₁.X j ω) (m₁, d₁) ∧
      (m₁, d₁) = pickMD o₁ st₁ ds₁ cost₁ N₁ (∑ j ∈ Finset.range N₁, W₁.X j ω) := by
    intro i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hτ
    dsimp only [τ₁] at hτ
    split_ifs at hτ with h
    simp only [Option.some.injEq, Prod.mk.injEq] at hτ
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hm_eq, hd_eq⟩ := hτ
    set N₁ := usedSteps W₁.done i ω
    have hok := W₁.end_ok ω N₁ (done_usedSteps W₁.done_mono h)
    have hrun := hok.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.1
    have hpos := hok.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    have hgood_ex : ∃ md, GoodMid hok.choose hok.choose_spec.choose
        hok.choose_spec.choose_spec.choose hok.choose_spec.choose_spec.choose_spec.choose
        N₁ (∑ j ∈ Finset.range N₁, W₁.X j ω) md := by
      obtain ⟨h₁, m', d', -, -, hpost, hd₁, hin₁, hok₁, hS, hcost⟩ :=
        hok.choose_spec.choose_spec.choose_spec.choose_spec
      have hused_N₁ : usedSteps W₁.done N₁ ω = N₁ :=
        usedSteps_eq_first W₁.done_mono le_rfl (done_usedSteps W₁.done_mono h)
          (fun j hj => done_lt_usedSteps W₁.done_mono hj)
      exact ⟨(m', d'), ⟨h₁, hpost, hd₁, hin₁, hok₁⟩,
        le_trans (le_of_eq (by rw [hused_N₁])) hS,
        le_trans hcost (le_of_eq (by rw [hused_N₁]))⟩
    have hmd_eq : (m₁, d₁) = pickMD hok.choose hok.choose_spec.choose
        hok.choose_spec.choose_spec.choose hok.choose_spec.choose_spec.choose_spec.choose
        N₁ (∑ j ∈ Finset.range N₁, W₁.X j ω) := by
      ext <;> [exact hm_eq.symm; exact hd_eq.symm]
    have hgood : GoodMid hok.choose hok.choose_spec.choose
        hok.choose_spec.choose_spec.choose hok.choose_spec.choose_spec.choose_spec.choose
        N₁ (∑ j ∈ Finset.range N₁, W₁.X j ω) (m₁, d₁) := by
      rw [hmd_eq]; dsimp only [pickMD]; rw [dite_eq_left_of_eq_true (eq_true hgood_ex)]
      exact hgood_ex.choose_spec
    exact ⟨h, rfl, usedSteps_le W₁.done i ω, done_usedSteps W₁.done_mono h,
      fun j hj => done_lt_usedSteps W₁.done_mono hj, rfl, hpos, hrun, (hrun.wordsOk hw).1,
      hgood, hmd_eq⟩
  have hτ₁_none : ∀ i ω, τ₁ i ω = none ↔ W₁.done i ω = false := by
    intro i ω; dsimp only [τ₁]
    by_cases h : W₁.done i ω = true
    · rw [dite_eq_left_of_eq_true (eq_true h)]
      exact ⟨fun hs => (by cases hs), fun hf => (by rw [h] at hf; cases hf)⟩
    · rw [dite_eq_right_of_eq_false (eq_false h)]
      exact ⟨fun _ => Bool.eq_false_iff.mpr h, fun _ => rfl⟩
  have hτ₁_eq_of_runs : ∀ i ω N₁ o₁ st₁ ds₁ cost₁, W₁.done i ω = true →
      N₁ = usedSteps W₁.done i ω → RunsO O w p ω s₁ st ds o₁ st₁ ds₁ cost₁ →
      let S₁ := ∑ j ∈ Finset.range N₁, W₁.X j ω
      let md := pickMD o₁ st₁ ds₁ cost₁ N₁ S₁
      τ₁ i ω = some (st₁.pos, (N₁, o₁, st₁, ds₁, cost₁, md.1, md.2)) := by
    intro i ω N₁ o₁ st₁ ds₁ cost₁ hdone hN₁ hrun
    cases hτ : τ₁ i ω with
    | none => rw [hτ₁_none] at hτ; rw [hdone] at hτ; cases hτ
    | some qx =>
      rcases qx with ⟨q, N₁', o₁', st₁', ds₁', cost₁', m₁', d₁'⟩
      obtain ⟨_, hN₁', _, _, _, rfl, _, hrun', _, _, hmd'⟩ :=
        hτ₁_spec i ω q N₁' o₁' st₁' ds₁' cost₁' m₁' d₁' hτ
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hrun'.det hrun
      have hNeq : N₁' = N₁ := hN₁'.trans hN₁.symm
      subst hNeq
      have hm1 : m₁' = (pickMD o₁' st₁' ds₁' cost₁' N₁' (∑ j ∈ Finset.range N₁', W₁.X j ω)).1 :=
        congrArg Prod.fst hmd'
      have hd1 : d₁' = (pickMD o₁' st₁' ds₁' cost₁' N₁' (∑ j ∈ Finset.range N₁', W₁.X j ω)).2 :=
        congrArg Prod.snd hmd'
      simp [hm1, hd1]
  have hτ₁_prefix : ∀ i, PrefixDetermined (τ₁ i) := by
    intro i ω ω' q x hω heq
    rcases x with ⟨N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
    obtain ⟨hdone, hN₁, hN₁_le, hdone_N₁, hlt_N₁, rfl, hpos_N₁, hrun, _, _, hmd⟩ :=
      hτ₁_spec i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hω
    have hdone_eq : ∀ j ≤ N₁, W₁.done j ω' = W₁.done j ω := fun j hj =>
      W₁.done_prefix j ω ω' fun l hl =>
        heq l (lt_of_lt_of_le hl (hpos_N₁ ▸ pos_mono_le_nat W₁.pos_mono hj))
    have hdone_N₁' : W₁.done N₁ ω' = true := (hdone_eq N₁ le_rfl).trans hdone_N₁
    have hdone_i' : W₁.done i ω' = true := done_mono_le W₁.done_mono hN₁_le hdone_N₁'
    have hN₁' : usedSteps W₁.done i ω' = N₁ :=
      usedSteps_eq_first W₁.done_mono hN₁_le hdone_N₁' fun j hj =>
        (hdone_eq j (Nat.le_of_lt hj)).trans (hlt_N₁ j hj)
    have hrun' : RunsO O w p ω' s₁ st ds o₁ st₁ ds₁ cost₁ :=
      hrun.congr_bits fun l _ hl => heq l hl
    have hS_eq : ∑ j ∈ Finset.range N₁, W₁.X j ω' = ∑ j ∈ Finset.range N₁, W₁.X j ω := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : j + 1 ≤ N₁ := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      exact (eq_of_measurable_stoppedAlgebra (W₁.X_meas j) rfl fun l hl =>
        heq l (lt_of_lt_of_le hl (hpos_N₁ ▸ pos_mono_le_nat W₁.pos_mono hj1))).symm
    have hτ' := hτ₁_eq_of_runs i ω' N₁ o₁ st₁ ds₁ cost₁ hdone_i' hN₁'.symm hrun'
    dsimp only at hτ'
    rw [hS_eq, ← hmd] at hτ'
    exact hτ'
  have hτ₁_dep : ∀ i, DependsOn (τ₁ i) {j | st.pos ≤ j} := by
    intro i ω₁ ω₂ heq
    cases h1 : τ₁ i ω₁ with
    | none =>
      rw [hτ₁_none] at h1
      have h2 : W₁.done i ω₂ = false := (W₁.done_dep i heq).symm.trans h1
      exact ((hτ₁_none i ω₂).mpr h2).symm
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨hdone, hN₁, hN₁_le, hdone_N₁, hlt_N₁, rfl, _, hrun, _, _, hmd⟩ :=
        hτ₁_spec i ω₁ q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
      have hdone2 : W₁.done i ω₂ = true := (W₁.done_dep i heq).symm.trans hdone
      have hN₁2 : usedSteps W₁.done i ω₂ = N₁ := by
        rw [hN₁]
        exact (usedSteps_congr fun j _ => W₁.done_dep j heq).symm
      have hrun2 : RunsO O w p ω₂ s₁ st ds o₁ st₁ ds₁ cost₁ :=
        hrun.congr_bits_ge fun j hj => (heq j hj).symm
      have hS2 : ∑ j ∈ Finset.range N₁, W₁.X j ω₂ = ∑ j ∈ Finset.range N₁, W₁.X j ω₁ :=
        Finset.sum_congr rfl fun j _ => (W₁.X_dep j heq).symm
      have hτ2 := hτ₁_eq_of_runs i ω₂ N₁ o₁ st₁ ds₁ cost₁ hdone2 hN₁2.symm hrun2
      dsimp only at hτ2
      rw [hS2, ← hmd] at hτ2
      exact hτ2.symm
  have hτ₁_stable : ∀ {i₁ i₂} (h12 : i₁ ≤ i₂) {ω q x},
      τ₁ i₁ ω = some (q, x) → τ₁ i₂ ω = some (q, x) := by
    intro i₁ i₂ h12 ω q x h1
    rcases x with ⟨N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
    obtain ⟨hdone, hN₁, _, _, _, rfl, _, hrun, _, _, hmd⟩ :=
      hτ₁_spec i₁ ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
    have hdone2 : W₁.done i₂ ω = true := done_mono_le W₁.done_mono h12 hdone
    have hN₁2 : usedSteps W₁.done i₂ ω = N₁ :=
      (usedSteps_const_ge W₁.done_mono h12 hdone).trans hN₁.symm
    have hτ2 := hτ₁_eq_of_runs i₂ ω N₁ o₁ st₁ ds₁ cost₁ hdone2 hN₁2.symm hrun
    dsimp only at hτ2
    rw [← hmd] at hτ2
    exact hτ2
  have hpickW₂_some : ∀ i ω q N₁ st₁ ds₁ cost₁ m₁ d₁,
      τ₁ i ω = some (q, (N₁, .normal, st₁, ds₁, cost₁, m₁, d₁)) →
      ∃ W₂, pickW₂ m₁ d₁ st₁ ds₁ = some W₂ := by
    intro i ω q N₁ st₁ ds₁ cost₁ m₁ d₁ hτ
    obtain ⟨_, _, _, _, _, _, _, _, hw₁, ⟨⟨h₁, hpost, hd₁, hin₁, hok₁⟩, _, _⟩, _⟩ :=
      hτ₁_spec i ω q N₁ .normal st₁ ds₁ cost₁ m₁ d₁ hτ
    have hex : ∃ h₁, (R m₁ d₁ .normal st₁.regs ds₁ * Assn.gc) h₁ 0 ∧ h₁.Disjoint hf ∧
        (h₁.union hf).In st₁.mem ∧ h₁.AddrOkO O.isPriv w ∧ WordsOk w st₁ :=
      ⟨h₁, hpost, hd₁, hin₁, hok₁, hw₁⟩
    dsimp only [pickW₂]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    exact ⟨_, rfl⟩
  let pos (i : ℕ) (ω : ℕ → Bool) : ℕ :=
    match τ₁ i ω with
    | none => W₁.pos i ω
    | some (_, (N₁, o₁, st₁, ds₁, _, m₁, d₁)) =>
      match o₁ with
      | .returned _ => st₁.pos
      | .normal =>
        match pickW₂ m₁ d₁ st₁ ds₁ with
        | none => st₁.pos
        | some W₂ => W₂.pos (i - N₁) ω
  let done (i : ℕ) (ω : ℕ → Bool) : Bool :=
    match τ₁ i ω with
    | none => false
    | some (_, (N₁, o₁, st₁, ds₁, _, m₁, d₁)) =>
      match o₁ with
      | .returned _ => true
      | .normal =>
        match pickW₂ m₁ d₁ st₁ ds₁ with
        | none => true
        | some W₂ => W₂.done (i - N₁) ω
  let X (i : ℕ) (ω : ℕ → Bool) : ℝ :=
    match τ₁ i ω with
    | none => W₁.X i ω
    | some (_, (N₁, o₁, st₁, ds₁, _, m₁, d₁)) =>
      match o₁ with
      | .returned _ => 1
      | .normal =>
        match pickW₂ m₁ d₁ st₁ ds₁ with
        | none => 1
        | some W₂ => W₂.X (i - N₁) ω
  have hpos_ge : ∀ i ω, st.pos ≤ pos i ω := fun i ω => by
    dsimp only [pos]
    cases hτ : τ₁ i ω with
    | none => exact W₁.pos_ge i ω
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨_, _, _, _, _, _, _, hrun, _, _, _⟩ := hτ₁_spec i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hτ
      cases o₁ with
      | returned _ => exact hrun.pos_le
      | normal =>
        dsimp only
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => exact hrun.pos_le
        | some W₂ => exact le_trans hrun.pos_le (W₂.pos_ge _ ω)
  have hpos_mono : ∀ i ω, pos i ω ≤ pos (i + 1) ω := fun i ω => by
    cases h1 : τ₁ i ω with
    | none =>
      dsimp only [pos]; rw [h1]
      cases h2 : τ₁ (i + 1) ω with
      | none => exact W₁.pos_mono i ω
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨_, _, hN₁_le, _, _, _, hpos_N₁, _, _, _, _⟩ :=
          hτ₁_spec (i + 1) ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h2
        have hdone_i : W₁.done i ω = false := (hτ₁_none i ω).mp h1
        have hN₁_eq : N₁ = i + 1 := by
          have hlt : ¬ N₁ ≤ i := fun hle => by
            have := done_mono_le W₁.done_mono hle (by
              obtain ⟨_, _, _, hdoneN, _, _, _, _, _, _, _⟩ :=
                hτ₁_spec (i + 1) ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h2
              exact hdoneN)
            rw [hdone_i] at this; cases this
          omega
        have hle_st₁ : W₁.pos i ω ≤ st₁.pos := by
          rw [hpos_N₁, hN₁_eq]; exact W₁.pos_mono i ω
        cases o₁ with
        | returned _ => exact hle_st₁
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => exact hle_st₁
          | some W₂ => exact le_trans hle_st₁ (W₂.pos_ge _ ω)
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      have h2 := hτ₁_stable (Nat.le_succ i) h1
      dsimp only [pos]; rw [h1, h2]
      cases o₁ with
      | returned _ => exact le_rfl
      | normal =>
        dsimp only
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => exact le_rfl
        | some W₂ => exact pos_mono_le_nat W₂.pos_mono (by omega)
  have hpos_prefix : ∀ i, PrefixPos (fun ω => some (pos i ω)) := by
    intro i ω ω' q hq heq
    simp only [Option.some.injEq] at hq ⊢
    subst hq
    cases h1 : τ₁ i ω with
    | none =>
      have hdone_f : W₁.done i ω = false := (hτ₁_none i ω).mp h1
      have hpos_eq : pos i ω = W₁.pos i ω := by dsimp only [pos]; rw [h1]
      rw [hpos_eq] at heq ⊢
      have hdone_f' : W₁.done i ω' = false := (W₁.done_prefix i ω ω' heq).trans hdone_f
      have h1' : τ₁ i ω' = none := (hτ₁_none i ω').mpr hdone_f'
      dsimp only [pos]; rw [h1']
      have hp' := W₁.pos_prefix i (show some (W₁.pos i ω) = some (W₁.pos i ω) from rfl) heq
      exact Option.some.inj hp'
    | some qx =>
      rcases qx with ⟨q₁, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨_, _, _, _, _, rfl, _, _, _, _, _⟩ := hτ₁_spec i ω q₁ N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
      have hst₁_le : st₁.pos ≤ pos i ω := by
        dsimp only [pos]; rw [h1]
        cases o₁ with
        | returned _ => exact le_rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => exact le_rfl
          | some W₂ => exact W₂.pos_ge _ ω
      have h1' : τ₁ i ω' = some (st₁.pos, (N₁, o₁, st₁, ds₁, cost₁, m₁, d₁)) :=
        hτ₁_prefix i h1 fun j hj => heq j (lt_of_lt_of_le hj hst₁_le)
      dsimp only [pos] at heq ⊢
      rw [h1] at heq ⊢
      rw [h1']
      cases o₁ with
      | returned _ => rfl
      | normal =>
        dsimp only at heq ⊢
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => rfl
        | some W₂ =>
          rw [hp2] at heq
          have hp' := W₂.pos_prefix (i - N₁)
            (show some (W₂.pos (i - N₁) ω) = some (W₂.pos (i - N₁) ω) from rfl) heq
          exact Option.some.inj hp'
  have hdone_mono : ∀ i ω, done i ω = true → done (i + 1) ω = true := fun i ω hd => by
    cases h1 : τ₁ i ω with
    | none => dsimp only [done] at hd; rw [h1] at hd; cases hd
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨_, _, hN₁_le, _, _, _, _, _, _, _, _⟩ := hτ₁_spec i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
      have h2 := hτ₁_stable (Nat.le_succ i) h1
      dsimp only [done] at hd ⊢; rw [h1] at hd; rw [h2]
      cases o₁ with
      | returned _ => rfl
      | normal =>
        dsimp only at hd ⊢
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => rfl
        | some W₂ =>
          rw [hp2] at hd
          exact done_mono_le W₂.done_mono (by omega) hd
  have hdone_prefix : ∀ i ω ω', (∀ j < pos i ω, ω' j = ω j) → done i ω' = done i ω := by
    intro i ω ω' heq
    cases h1 : τ₁ i ω with
    | none =>
      have hpos_eq : pos i ω = W₁.pos i ω := by dsimp only [pos]; rw [h1]
      rw [hpos_eq] at heq
      have hdone_f : W₁.done i ω = false := (hτ₁_none i ω).mp h1
      have h1' : τ₁ i ω' = none := (hτ₁_none i ω').mpr ((W₁.done_prefix i ω ω' heq).trans hdone_f)
      dsimp only [done]; rw [h1, h1']
    | some qx =>
      rcases qx with ⟨q₁, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨_, _, _, _, _, rfl, _, _, _, _, _⟩ := hτ₁_spec i ω q₁ N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
      have hst₁_le : st₁.pos ≤ pos i ω := by
        dsimp only [pos]; rw [h1]
        cases o₁ with
        | returned _ => exact le_rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => exact le_rfl
          | some W₂ => exact W₂.pos_ge _ ω
      have h1' := hτ₁_prefix i h1 fun j hj => heq j (lt_of_lt_of_le hj hst₁_le)
      dsimp only [done, pos] at heq ⊢
      rw [h1] at heq ⊢
      rw [h1']
      cases o₁ with
      | returned _ => rfl
      | normal =>
        dsimp only at heq ⊢
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => rfl
        | some W₂ =>
          rw [hp2] at heq
          exact W₂.done_prefix (i - N₁) ω ω' heq
  have hdone_meas : ∀ i, Measurable (done i) := fun i => by
    have hm := measurable_match_prefixDetermined_fun (τ₁ i) (hτ₁_prefix i) false
      (fun x ω => match x.2.1 with
        | .returned _ => true
        | .normal =>
          match pickW₂ x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 with
          | none => true
          | some W₂ => W₂.done (i - x.1) ω)
      (fun _ _ x _ => by
        cases x.2.1 with
        | returned _ => exact measurable_const
        | normal =>
          cases pickW₂ x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 with
          | none => exact measurable_const
          | some W₂ => exact W₂.done_meas _)
    refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hm
    dsimp only [done]
    cases τ₁ i ω with
    | none => rfl
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      cases o₁ with
      | returned _ => rfl
      | normal => dsimp only; cases pickW₂ m₁ d₁ st₁ ds₁ <;> rfl
  have hX_meas : ∀ i, Measurable[stoppedAlgebra (fun ω => some (pos (i + 1) ω))] (X i) := fun i => by
    have hm0 : Measurable (X i) := by
      have hm_part := measurable_match_prefixDetermined_fun (τ₁ i) (hτ₁_prefix i) (0 : ℝ)
        (fun x ω => match x.2.1 with
          | .returned _ => 1
          | .normal =>
            match pickW₂ x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 with
            | none => 1
            | some W₂ => W₂.X (i - x.1) ω)
        (fun _ _ x _ => by
          cases x.2.1 with
          | returned _ => exact measurable_const
          | normal =>
            cases pickW₂ x.2.2.2.2.2.1 x.2.2.2.2.2.2 x.2.2.1 x.2.2.2.1 with
            | none => exact measurable_const
            | some W₂ => exact (W₂.X_meas _).mono (stoppedAlgebra_le _) le_rfl)
      have hset_m : MeasurableSet {ω | W₁.done i ω = true} :=
        W₁.done_meas i (measurableSet_singleton true)
      have hX1_m : Measurable (W₁.X i) := (W₁.X_meas i).mono (stoppedAlgebra_le _) le_rfl
      have hite := hm_part.add (hX1_m.indicator hset_m.compl)
      refine Eq.mp (congrArg Measurable (funext fun ω => ?_)) hite
      dsimp only [X, Pi.add_apply]
      cases hτ : τ₁ i ω with
      | none =>
        have hf : W₁.done i ω = false := (hτ₁_none i ω).mp hτ
        have hmem : ω ∈ {ω | W₁.done i ω = true}ᶜ := by simp [hf]
        simp [Set.indicator_of_mem hmem]
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        have ht := (hτ₁_spec i ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hτ).1
        have hnmem : ω ∉ {ω | W₁.done i ω = true}ᶜ := by simp [ht]
        rw [Set.indicator_of_notMem hnmem, add_zero]
        cases o₁ with
        | returned _ => rfl
        | normal => dsimp only; cases pickW₂ m₁ d₁ st₁ ds₁ <;> rfl
    refine measurable_stoppedAlgebra_of_prefix hm0 fun ω ω' q hq heq => ?_
    simp only [Option.some.injEq] at hq; subst hq
    have hle_i : pos i ω ≤ pos (i + 1) ω := hpos_mono i ω
    cases h1 : τ₁ i ω with
    | none =>
      have hpos_i : pos i ω = W₁.pos i ω := by dsimp only [pos]; rw [h1]
      have hdone_f : W₁.done i ω = false := (hτ₁_none i ω).mp h1
      have hdone_f' : W₁.done i ω' = false :=
        (W₁.done_prefix i ω ω' fun j hj => heq j (lt_of_lt_of_le hj (hpos_i ▸ hle_i))).trans hdone_f
      have h1' : τ₁ i ω' = none := (hτ₁_none i ω').mpr hdone_f'
      have hW1_le : W₁.pos (i + 1) ω ≤ pos (i + 1) ω := by
        dsimp only [pos]
        cases h2 : τ₁ (i + 1) ω with
        | none => exact le_rfl
        | some qx =>
          rcases qx with ⟨q₂, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
          obtain ⟨_, _, hN₁_le, hdone_N₁, _, _, hpos_N₁, _, _, _, _⟩ :=
            hτ₁_spec (i + 1) ω q₂ N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h2
          have hN₁_eq : N₁ = i + 1 := by
            by_contra hne
            have := done_mono_le W₁.done_mono (by omega : N₁ ≤ i) hdone_N₁
            rw [hdone_f] at this; cases this
          have hst₁_eq : st₁.pos = W₁.pos (i + 1) ω := hpos_N₁.trans (by rw [hN₁_eq])
          cases o₁ with
          | returned _ => exact hst₁_eq.ge
          | normal =>
            dsimp only
            cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
            | none => exact hst₁_eq.ge
            | some W₂ => exact hst₁_eq ▸ W₂.pos_ge _ ω
      dsimp only [X]; rw [h1, h1']
      exact eq_of_measurable_stoppedAlgebra (W₁.X_meas i) rfl fun j hj =>
        heq j (lt_of_lt_of_le hj hW1_le)
    | some qx =>
      rcases qx with ⟨q₁, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      obtain ⟨_, _, hN₁_le, _, _, rfl, _, _, _, _, _⟩ := hτ₁_spec i ω q₁ N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
      have h2 := hτ₁_stable (Nat.le_succ i) h1
      have hst₁_le : st₁.pos ≤ pos (i + 1) ω := by
        dsimp only [pos]; rw [h2]
        cases o₁ with
        | returned _ => exact le_rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => exact le_rfl
          | some W₂ => exact W₂.pos_ge _ ω
      have h1' := hτ₁_prefix i h1 fun j hj => heq j (lt_of_lt_of_le hj hst₁_le)
      dsimp only [X]; rw [h1, h1']
      cases o₁ with
      | returned _ => rfl
      | normal =>
        dsimp only
        cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
        | none => rfl
        | some W₂ =>
          have hpos_eq : pos (i + 1) ω = W₂.pos (i - N₁ + 1) ω := by
            dsimp only [pos]; rw [h2]; dsimp only; rw [hp2]
            have : i + 1 - N₁ = i - N₁ + 1 := by omega
            rw [this]
          exact eq_of_measurable_stoppedAlgebra (W₂.X_meas (i - N₁)) rfl fun j hj =>
            heq j (hpos_eq ▸ hj)
  have hX_bin : ∀ i ω, X i ω = 0 ∨ X i ω = 1 := fun i ω => by
    dsimp only [X]
    cases τ₁ i ω with
    | none => exact W₁.X_bin i ω
    | some qx =>
      rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      cases o₁ with
      | returned _ => exact Or.inr rfl
      | normal =>
        dsimp only
        cases pickW₂ m₁ d₁ st₁ ds₁ with
        | none => exact Or.inr rfl
        | some W₂ => exact W₂.X_bin (i - N₁) ω
  have hX_cond : ∀ i A, MeasurableSet[stoppedAlgebra (fun ω => some (pos i ω))] A →
      coins.real A * (pEff : ℝ) ≤ ∫ ω in A, X i ω ∂coins := by
    intro i A hA
    have hXm : Measurable (X i) := (hX_meas i).mono (stoppedAlgebra_le _) le_rfl
    have hE : MeasurableSet {ω | X i ω = 1} := measurableSet_eq_fun hXm measurable_const
    have hXind : X i = {ω | X i ω = 1}.indicator (fun _ => (1 : ℝ)) := by
      ext ω
      rcases hX_bin i ω with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [hXind, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    suffices henn : ENNReal.ofReal (pEff : ℝ) * coins A ≤ coins (A ∩ {ω | X i ω = 1}) by
      have hr := ENNReal.toReal_mono (measure_ne_top coins _) henn
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal pEff.2.1, mul_comm] at hr
      simpa [measureReal_def] using hr
    refine coins_inter_ge_of_prefix_pieces (τ₁ i) (hτ₁_prefix i) hA.1 hE ?_ ?_
    · let A₀ := A ∩ {ω | τ₁ i ω = none}
      have hA₀_m : MeasurableSet[stoppedAlgebra (fun ω => some (W₁.pos i ω))] A₀ := by
        refine ⟨hA.1.inter ?_, fun ω ω' q hq heq => ?_⟩
        · have heq_set : {ω | τ₁ i ω = none} = {ω | W₁.done i ω = false} := by
            ext ω; exact hτ₁_none i ω
          rw [heq_set]
          exact W₁.done_meas i (measurableSet_singleton false)
        · simp only [Option.some.injEq] at hq; subst hq
          have hdeq : W₁.done i ω' = W₁.done i ω := W₁.done_prefix i ω ω' heq
          have hτeq : (τ₁ i ω' = none) ↔ (τ₁ i ω = none) := by
            rw [hτ₁_none, hτ₁_none, hdeq]
          constructor
          · rintro ⟨hωA, hωn⟩
            have hpos_eq : pos i ω = W₁.pos i ω := by dsimp only [pos]; rw [hωn]
            exact ⟨(hA.2 ω ω' (pos i ω) rfl (hpos_eq ▸ heq)).mp hωA, hτeq.mpr hωn⟩
          · rintro ⟨hω'A, hω'n⟩
            have hωn : τ₁ i ω = none := hτeq.mp hω'n
            have hpos_eq : pos i ω = W₁.pos i ω := by dsimp only [pos]; rw [hωn]
            exact ⟨(hA.2 ω ω' (pos i ω) rfl (hpos_eq ▸ heq)).mpr hω'A, hωn⟩
      have hsub : A₀ ∩ {ω | W₁.X i ω = 1} ⊆ A₀ ∩ {ω | X i ω = 1} := fun ω ⟨hω0, hωX⟩ => by
        refine ⟨hω0, ?_⟩
        rw [Set.mem_ofPred_eq] at hωX ⊢
        dsimp only [X]; rw [hω0.2]; exact hωX
      exact le_trans (W₁.X_cond_enn i hA₀_m) (measure_mono hsub)
    · intro q b x hx
      rcases x with ⟨N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
      have hτ_on : ∀ ω ∈ prefixCyl q b, τ₁ i ω = some (q, (N₁, o₁, st₁, ds₁, cost₁, m₁, d₁)) :=
        fun ω hω => hτ₁_prefix i hx fun j hj => by simp [prefixExtend, hj, hω ⟨j, hj⟩]
      obtain ⟨_, _, _, _, _, rfl, _, _, _, _, _⟩ :=
        hτ₁_spec i (prefixExtend q b) q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hx
      cases o₁ with
      | returned u =>
        have hsub : A ∩ prefixCyl st₁.pos b ⊆ (A ∩ prefixCyl st₁.pos b) ∩ {ω | X i ω = 1} :=
          fun ω hω => ⟨hω, by rw [Set.mem_ofPred_eq]; dsimp only [X]; rw [hτ_on ω hω.2]⟩
        calc ENNReal.ofReal (pEff : ℝ) * coins (A ∩ prefixCyl st₁.pos b)
            ≤ 1 * coins (A ∩ prefixCyl st₁.pos b) :=
              mul_le_mul_left (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal pEff.2.2) _
          _ = coins (A ∩ prefixCyl st₁.pos b) := one_mul _
          _ ≤ coins ((A ∩ prefixCyl st₁.pos b) ∩ {ω | X i ω = 1}) := measure_mono hsub
      | normal =>
        obtain ⟨W₂, hp2⟩ := hpickW₂_some i (prefixExtend st₁.pos b) st₁.pos N₁ st₁ ds₁ cost₁ m₁ d₁ hx
        let A_c := A ∩ prefixCyl st₁.pos b
        have hAc_m : MeasurableSet[stoppedAlgebra (fun ω => some (W₂.pos (i - N₁) ω))] A_c := by
          refine ⟨hA.1.inter (prefixCyl_measurable st₁.pos b), fun ω ω' q₂ hq₂ heq => ?_⟩
          simp only [Option.some.injEq] at hq₂; subst hq₂
          have hst₁_le : st₁.pos ≤ W₂.pos (i - N₁) ω := W₂.pos_ge (i - N₁) ω
          have hcyl_iff : ω' ∈ prefixCyl st₁.pos b ↔ ω ∈ prefixCyl st₁.pos b := by
            constructor <;> intro hmem j
            · rw [← heq j.1 (lt_of_lt_of_le j.2 hst₁_le)]; exact hmem j
            · rw [heq j.1 (lt_of_lt_of_le j.2 hst₁_le)]; exact hmem j
          constructor
          · rintro ⟨hωA, hωc⟩
            have hpos_eq : pos i ω = W₂.pos (i - N₁) ω := by
              dsimp only [pos]; rw [hτ_on ω hωc]; dsimp only; rw [hp2]
            exact ⟨(hA.2 ω ω' (pos i ω) rfl (hpos_eq ▸ heq)).mp hωA, hcyl_iff.mpr hωc⟩
          · rintro ⟨hω'A, hω'c⟩
            have hωc : ω ∈ prefixCyl st₁.pos b := hcyl_iff.mp hω'c
            have hpos_eq : pos i ω = W₂.pos (i - N₁) ω := by
              dsimp only [pos]; rw [hτ_on ω hωc]; dsimp only; rw [hp2]
            exact ⟨(hA.2 ω ω' (pos i ω) rfl (hpos_eq ▸ heq)).mpr hω'A, hωc⟩
        have hsub : A_c ∩ {ω | W₂.X (i - N₁) ω = 1} ⊆ A_c ∩ {ω | X i ω = 1} :=
          fun ω ⟨hωc, hωX⟩ => ⟨hωc, by
            rw [Set.mem_ofPred_eq] at hωX ⊢
            dsimp only [X]; rw [hτ_on ω hωc.2]; dsimp only; rw [hp2]; exact hωX⟩
        exact le_trans (W₂.X_cond_enn (i - N₁) hAc_m) (measure_mono hsub)
  refine {
    pos := pos
    done := done
    X := X
    pos_ge := hpos_ge
    pos_dep := fun i ω₁ ω₂ heq => by
      have hτeq := hτ₁_dep i heq
      dsimp only [pos]; rw [← hτeq]
      cases h1 : τ₁ i ω₁ with
      | none => exact W₁.pos_dep i heq
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨_, _, _, _, _, _, _, hrun, _, _, _⟩ := hτ₁_spec i ω₁ q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
        cases o₁ with
        | returned _ => rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => rfl
          | some W₂ => exact W₂.pos_dep (i - N₁) fun j hj => heq j (le_trans hrun.pos_le hj)
    pos_prefix := hpos_prefix
    pos_mono := hpos_mono
    done_mono := hdone_mono
    done_prefix := hdone_prefix
    done_dep := fun i ω₁ ω₂ heq => by
      have hτeq := hτ₁_dep i heq
      dsimp only [done]; rw [← hτeq]
      cases h1 : τ₁ i ω₁ with
      | none => rfl
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨_, _, _, _, _, _, _, hrun, _, _, _⟩ := hτ₁_spec i ω₁ q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
        cases o₁ with
        | returned _ => rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => rfl
          | some W₂ => exact W₂.done_dep (i - N₁) fun j hj => heq j (le_trans hrun.pos_le hj)
    done_meas := hdone_meas
    X_meas := hX_meas
    X_dep := fun i ω₁ ω₂ heq => by
      have hτeq := hτ₁_dep i heq
      dsimp only [X]; rw [← hτeq]
      cases h1 : τ₁ i ω₁ with
      | none => exact W₁.X_dep i heq
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨_, _, _, _, _, _, _, hrun, _, _, _⟩ := hτ₁_spec i ω₁ q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ h1
        cases o₁ with
        | returned _ => rfl
        | normal =>
          dsimp only
          cases hp2 : pickW₂ m₁ d₁ st₁ ds₁ with
          | none => rfl
          | some W₂ => exact W₂.X_dep (i - N₁) fun j hj => heq j (le_trans hrun.pos_le hj)
    X_bin := hX_bin
    X_cond := hX_cond
    end_ok := fun ω N hdoneN => by
      cases hτ : τ₁ N ω with
      | none => dsimp only [done] at hdoneN; rw [hτ] at hdoneN; cases hdoneN
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨hdone1, hN₁, hN₁_le, hdone_N₁, hlt_N₁, rfl, hpos_N₁, hrun₁, hw₁,
          ⟨⟨h₁, hpost₁, hd₁, hin₁, hok₁⟩, hm₁_le, hcost₁_le⟩, hmd⟩ :=
          hτ₁_spec N ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hτ
        have hτ_lt : ∀ j < N₁, τ₁ j ω = none := fun j hj => (hτ₁_none j ω).mpr (hlt_N₁ j hj)
        have hdone_lt : ∀ j < N₁, done j ω = false := fun j hj => by
          dsimp only [done]; rw [hτ_lt j hj]
        have hX_lt : ∀ j < N₁, X j ω = W₁.X j ω := fun j hj => by
          dsimp only [X]; rw [hτ_lt j hj]
        have hτ_N₁ : τ₁ N₁ ω = some (st₁.pos, (N₁, o₁, st₁, ds₁, cost₁, m₁, d₁)) := by
          have hN₁' : usedSteps W₁.done N₁ ω = N₁ :=
            usedSteps_eq_first W₁.done_mono le_rfl hdone_N₁ hlt_N₁
          have h := hτ₁_eq_of_runs N₁ ω N₁ o₁ st₁ ds₁ cost₁ hdone_N₁ hN₁'.symm hrun₁
          dsimp only at h; rwa [← hmd] at h
        cases o₁ with
        | returned u =>
          have hdone_N₁_c : done N₁ ω = true := by dsimp only [done]; rw [hτ_N₁]
          have hused : usedSteps done N ω = N₁ :=
            usedSteps_eq_first hdone_mono hN₁_le hdone_N₁_c hdone_lt
          have hpos_eq : pos N ω = st₁.pos := by dsimp only [pos]; rw [hτ]
          refine ⟨.returned u, st₁, ds₁, addCost + cost₁, h₁, m₁, d₁,
            hruns_ret ω u st₁ ds₁ cost₁ hrun₁, hpos_eq.symm,
            (by rw [← Assn.mul_gc_mul_gc]; exact Assn.mul_le_mul_of_le (hret m₁ d₁ u _ _) le_rfl _ _ hpost₁),
            hd₁, hin₁, hok₁, ?_, ?_⟩
          · rw [hused]
            have hsum_eq : ∑ j ∈ Finset.range N₁, X j ω = ∑ j ∈ Finset.range N₁, W₁.X j ω :=
              Finset.sum_congr rfl fun j hj => hX_lt j (Finset.mem_range.mp hj)
            rw [hsum_eq]; exact hm₁_le
          · rw [hused]; omega
        | normal =>
          obtain ⟨W₂, hp2⟩ := hpickW₂_some N ω st₁.pos N₁ st₁ ds₁ cost₁ m₁ d₁ hτ
          have hdone2 : W₂.done (N - N₁) ω = true := by
            dsimp only [done] at hdoneN; rw [hτ] at hdoneN; dsimp only at hdoneN; rw [hp2] at hdoneN; exact hdoneN
          obtain ⟨o₂, st₂, ds₂, cost₂, h₂, m₂, d₂, hrun₂, hpos₂, hpost₂, hd₂, hin₂, hok₂, hm₂_le, hcost₂_le⟩ :=
            W₂.end_ok ω (N - N₁) hdone2
          set N₂ := usedSteps W₂.done (N - N₁) ω
          have hN₂_le : N₂ ≤ N - N₁ := usedSteps_le W₂.done (N - N₁) ω
          have hdone_N₁2 : done (N₁ + N₂) ω = true := by
            have hτ12 := hτ₁_stable (Nat.le_add_right N₁ N₂) hτ_N₁
            dsimp only [done]; rw [hτ12]; dsimp only; rw [hp2]
            have : N₁ + N₂ - N₁ = N₂ := Nat.add_sub_cancel_left N₁ N₂
            rw [this]
            exact done_usedSteps W₂.done_mono hdone2
          have hdone_lt12 : ∀ j < N₁ + N₂, done j ω = false := fun j hj => by
            by_cases hj1 : j < N₁
            · exact hdone_lt j hj1
            · have hge : N₁ ≤ j := Nat.le_of_not_lt hj1
              have hτj := hτ₁_stable hge hτ_N₁
              dsimp only [done]; rw [hτj]; dsimp only; rw [hp2]
              exact done_lt_usedSteps W₂.done_mono (N := N - N₁) (by omega)
          have hused : usedSteps done N ω = N₁ + N₂ :=
            usedSteps_eq_first hdone_mono (by omega) hdone_N₁2 hdone_lt12
          have hpos_eq : pos N ω = W₂.pos (N - N₁) ω := by dsimp only [pos]; rw [hτ]; dsimp only; rw [hp2]
          have hsum_split : ∑ j ∈ Finset.range (N₁ + N₂), X j ω =
              (∑ j ∈ Finset.range N₁, W₁.X j ω) + ∑ k ∈ Finset.range N₂, W₂.X k ω := by
            rw [Finset.sum_range_add]
            congr 1
            · exact Finset.sum_congr rfl fun j hj => hX_lt j (Finset.mem_range.mp hj)
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hτk := hτ₁_stable (Nat.le_add_right N₁ k) hτ_N₁
              dsimp only [X]; rw [hτk]; dsimp only; rw [hp2]
              rw [Nat.add_sub_cancel_left]
          refine ⟨o₂, st₂, ds₂, addCost + cost₁ + cost₂, h₂, m₂, d₂,
            hruns_norm ω st₁ ds₁ cost₁ o₂ st₂ ds₂ cost₂ hrun₁ hrun₂,
            hpos₂.trans hpos_eq.symm, hpost₂, hd₂, hin₂, hok₂, ?_, ?_⟩
          · rw [hused, hsum_split]; linarith
          · rw [hused, Nat.add_mul]; omega
    not_done_bound := fun ω N hdoneN => by
      cases hτ : τ₁ N ω with
      | none =>
        have hdone1_f : W₁.done N ω = false := (hτ₁_none N ω).mp hτ
        have hX_eq : ∑ j ∈ Finset.range N, X j ω = ∑ j ∈ Finset.range N, W₁.X j ω := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_f : W₁.done j ω = false := by
            cases hdj : W₁.done j ω with
            | false => rfl
            | true =>
              have := done_mono_le W₁.done_mono (Nat.le_of_lt (Finset.mem_range.mp hj)) hdj
              rw [hdone1_f] at this; cases this
          dsimp only [X]; rw [(hτ₁_none j ω).mpr hj_f]
        rw [hX_eq]
        exact W₁.not_done_bound ω N hdone1_f
      | some qx =>
        rcases qx with ⟨q, N₁, o₁, st₁, ds₁, cost₁, m₁, d₁⟩
        obtain ⟨_, _, hN₁_le, hdone_N₁, hlt_N₁, rfl, _, hrun₁, _, ⟨_, hm₁_le, _⟩, hmd⟩ :=
          hτ₁_spec N ω q N₁ o₁ st₁ ds₁ cost₁ m₁ d₁ hτ
        have hτ_N₁ : τ₁ N₁ ω = some (st₁.pos, (N₁, o₁, st₁, ds₁, cost₁, m₁, d₁)) := by
          have hN₁' := usedSteps_eq_first W₁.done_mono le_rfl hdone_N₁ hlt_N₁
          have h := hτ₁_eq_of_runs N₁ ω N₁ o₁ st₁ ds₁ cost₁ hdone_N₁ hN₁'.symm hrun₁
          dsimp only at h; rwa [← hmd] at h
        cases o₁ with
        | returned _ => dsimp only [done] at hdoneN; rw [hτ] at hdoneN; cases hdoneN
        | normal =>
          obtain ⟨W₂, hp2⟩ := hpickW₂_some N ω st₁.pos N₁ st₁ ds₁ cost₁ m₁ d₁ hτ
          have hdone2_f : W₂.done (N - N₁) ω = false := by
            dsimp only [done] at hdoneN; rw [hτ] at hdoneN; dsimp only at hdoneN; rw [hp2] at hdoneN; exact hdoneN
          have hsum_split : ∑ j ∈ Finset.range N, X j ω =
              (∑ j ∈ Finset.range N₁, W₁.X j ω) + ∑ k ∈ Finset.range (N - N₁), W₂.X k ω := by
            have hN_eq : N = N₁ + (N - N₁) := (Nat.add_sub_of_le hN₁_le).symm
            conv_lhs => rw [hN_eq, Finset.sum_range_add]
            congr 1
            · refine Finset.sum_congr rfl fun j hj => ?_
              dsimp only [X]; rw [(hτ₁_none j ω).mpr (hlt_N₁ j (Finset.mem_range.mp hj))]
            · refine Finset.sum_congr rfl fun k _ => ?_
              have hτk := hτ₁_stable (Nat.le_add_right N₁ k) hτ_N₁
              dsimp only [X]; rw [hτk]; dsimp only; rw [hp2, Nat.add_sub_cancel_left]
          rw [hsum_split]
          have hlt2 := W₂.not_done_bound ω (N - N₁) hdone2_f
          linarith
  }

/-! ### Non-oracle specialization (`BinomWitness.bind`, derived from `Oracle.none`) -/

/-- Concatenate a `BinomWitness` for `s₁` with a continuation `BinomWitness` for `s₂` whenever `s₁`
finishes normally, adding `addCost` to the deterministic budget `d₀`. Powers both sequential
composition (`.seq`, `addCost = 1`) and outer bounded loops (`.loop`, `addCost = e.size + 1`). -/
noncomputable def BinomWitness.bind {w : ℕ} {p : Program} {s₁ s₂ s_out : Stmt}
    {R Q : ℕ → ℕ → Outcome → Regs → Assn} {st : State} {hf : Heap}
    {C : ℕ} {pEff : unitInterval} {m₀ d₀ addCost : ℕ}
    (W₁ : BinomWitness w p s₁ R st hf C pEff m₀ d₀)
    (hret : ∀ m₁ d₁ v ρ, R m₁ d₁ (.returned v) ρ ≤ Q m₁ d₁ (.returned v) ρ * Assn.gc)
    (hruns_ret : ∀ ω v st₁ cost₁, Runs w p ω s₁ st (.returned v) st₁ cost₁ →
      Runs w p ω s_out st (.returned v) st₁ (addCost + cost₁))
    (hruns_norm : ∀ ω st₁ cost₁ o₂ st₂ cost₂,
      Runs w p ω s₁ st .normal st₁ cost₁ →
      Runs w p ω s₂ st₁ o₂ st₂ cost₂ →
      Runs w p ω s_out st o₂ st₂ (addCost + cost₁ + cost₂))
    (hW₂ : ∀ m₁ d₁ st₁ h₁, (R m₁ d₁ .normal st₁.regs * Assn.gc) h₁ 0 →
      h₁.Disjoint hf → (h₁.union hf).In st₁.mem → h₁.AddrOk w → WordsOk w st₁ →
      Nonempty (BinomWitness w p s₂ Q st₁ hf C pEff m₁ d₁))
    (hw : WordsOk w st) :
    BinomWitness w p s_out Q st hf C pEff m₀ (d₀ + addCost) :=
  (W₁.toO.bind
    (fun m₁ d₁ v ρ _ => hret m₁ d₁ v ρ)
    (fun ω v st₁ _ cost₁ hr => runsO_none_iff.mpr (hruns_ret ω v st₁ cost₁ (runsO_none_iff.mp hr)))
    (fun ω st₁ _ cost₁ o₂ st₂ _ cost₂ hr₁ hr₂ =>
      runsO_none_iff.mpr (hruns_norm ω st₁ cost₁ o₂ st₂ cost₂
        (runsO_none_iff.mp hr₁) (runsO_none_iff.mp hr₂)))
    (fun m₁ d₁ st₁ _ h₁ hR hd hin hok hw₁ =>
      let ⟨W₂⟩ := hW₂ m₁ d₁ st₁ h₁ hR hd hin hok.addrOk hw₁
      ⟨W₂.toO⟩)
    hw).ofNone

end Vizing
