module

public import WordRAM.Sep.Entry
public import WordRAM.Sep.ProbSpec
public import WordRAM.Derec.Main
public import WordRAM.Coins

/-!
# Entry specifications for structured inputs and linear space

`WordRAM.entrySpec` quantifies over every raw `input : List ℕ` at a fixed word size `w`, which
cannot express structural preconditions on the input (such as `input = encodeGraph n es`) or
linear-space bounds (such as `space(input) ≤ 2 ^ w`) that a program allocating scratch memory
needs.

This file provides `entrySpecFor w enc Valid T Good`, a general entry specification over a
structured input type `α` encoded by `enc : α → List ℕ` with precondition `Valid : α → Prop`,
together with:

* `runsTo_of_meets_entryFor` and `coins_eq_one_of_meets_entryFor` (deterministic / all-`ω` runs);
* `runsTo_of_meetsP_entryFor` and `one_sub_le_coins_of_meetsP_entryFor` (probabilistic runs
  failing with probability at most `δ`).

Every theorem here uses only Lean's three standard axioms (`measurableSet_runsTo` in
`WordRAM/Derec/Main.lean` is completely proved).
-/

@[expose] public section

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

namespace Vizing

/-- Entry specification of procedure `0` over structured inputs `x : α` encoded as `enc x`,
restricted to inputs satisfying `Valid x`. Owns `enc x` at address `0`, all remaining zeroed
cells up to `2 ^ w`, and `T x` time credits; finishes owning `out` at address `0` with
`Good x out` and return value `out.length`. -/
def entrySpecFor {α : Type*} (w : ℕ) (enc : α → List ℕ) (Valid : α → Prop)
    (T : α → ℕ) (Good : α → List ℕ → Prop) : Spec α where
  pre x args := ⌜args = [(enc x).length] ∧ Valid x⌝ * $ (T x : ℤ) *
    (Assn.list 0 (enc x) * Assn.free (enc x).length (2 ^ w - (enc x).length))
  post x _ v := ⨆ out : List ℕ, ⌜v = out.length ∧ Good x out⌝ * Assn.list 0 out

/-- Entry theorem for `entrySpecFor` (deterministic / all-`ω` form). -/
theorem runsTo_of_meets_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {T : α → ℕ} {Good : α → List ℕ → Prop}
    (hp : Meets w p 0 (entrySpecFor w enc Valid T Good)) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w) (ω : ℕ → Bool) :
    ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2 := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hlist : ListAt (initMem (enc x)) 0
      (enc x ++ List.replicate (2 ^ w - (enc x).length) 0) :=
    listAt_append.mpr ⟨listAt_initMem (enc x),
      (zeroFrom_initMem (enc x)).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a (enc x).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length]⌝ *
      (entrySpecFor w enc Valid T Good).pre x [(enc x).length]) h (T x) :=
    Assn.pure_mul_apply.mpr ⟨rfl,
      Assn.pure_credits_apply.mpr ⟨⟨rfl, hvalid⟩, by rw [sub_self]; exact hl⟩⟩
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ :=
    (ht x [(enc x).length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [(enc x).length] (initMem (enc x)) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem) ω
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[(enc x).length], body, o, st', k,
        by simp [evalArgs, Expr.eval, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

/-- Entry theorem for `entrySpecFor` under `MeetsP`: failure probability is at most `δ`. -/
theorem runsTo_of_meetsP_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {T : α → ℕ} {Good : α → List ℕ → Prop}
    {δ : α → List ℕ → ℝ≥0∞}
    (hp : MeetsP w p 0 (entrySpecFor w enc Valid T Good) δ) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w) :
    coins {ω | ¬ ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2} ≤
      δ x [(enc x).length] := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hlist : ListAt (initMem (enc x)) 0
      (enc x ++ List.replicate (2 ^ w - (enc x).length) 0) :=
    listAt_append.mpr ⟨listAt_initMem (enc x),
      (zeroFrom_initMem (enc x)).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := by
    intro a
    simp only [initMem]
    rcases Nat.lt_or_ge a (enc x).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length]⌝ *
      (entrySpecFor w enc Valid T Good).pre x [(enc x).length]) h (T x) :=
    Assn.pure_mul_apply.mpr ⟨rfl,
      Assn.pure_credits_apply.mpr ⟨⟨rfl, hvalid⟩, by rw [sub_self]; exact hl⟩⟩
  refine le_trans (measure_mono ?_)
    ((ht x [(enc x).length]).runs
      (fun _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [(enc x).length] (initMem (enc x)) 0) hpre hin hok
      (wordsOk_startState (by simpa using hlen) hmem))
  intro ω hω hend
  apply hω
  obtain ⟨o, st', k, h', hrun, ⟨c', hq⟩, hin', -, -, -, hk⟩ := hend
  obtain ⟨h₁, h₂, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  refine ⟨out, argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsTo_iff_exists_runs.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      runs_call_iff.mpr ⟨[(enc x).length], body, o, st', k,
        by simp [evalArgs, Expr.eval, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
    simp only [Function.update_self]
    refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
    simp only [List.getElem_map, List.getElem_range]
    simpa using hat i (by simp at hi; omega)
  · simp only [argsSize, Expr.size]
    omega

/-- From `MeetsP` of `entrySpecFor`, the success event has `coins` probability at least `1 - δ`. -/
theorem one_sub_le_coins_of_meetsP_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {T : α → ℕ} {Good : α → List ℕ → Prop}
    {δ : α → List ℕ → ℝ≥0∞}
    (hp : MeetsP w p 0 (entrySpecFor w enc Valid T Good) δ) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w) :
    1 - δ x [(enc x).length] ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2} := by
  let S : Set (ℕ → Bool) :=
    {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2}
  have hmeas : MeasurableSet S :=
    measurableSet_runsTo w p (enc x) fun out cost => Good x out ∧ cost ≤ T x + 2
  have hsum : coins S + coins Sᶜ = 1 := by
    rw [measure_add_measure_compl hmeas, measure_univ]
  have hfail : coins Sᶜ ≤ δ x [(enc x).length] :=
    runsTo_of_meetsP_entryFor hp hvalid hlen hwords
  exact tsub_le_iff_right.mpr (hsum ▸ add_le_add le_rfl hfail)

/-- From `Meets` of `entrySpecFor`, the success event has `coins` probability `1`. -/
theorem coins_eq_one_of_meets_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {T : α → ℕ} {Good : α → List ℕ → Prop}
    (hp : Meets w p 0 (entrySpecFor w enc Valid T Good)) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w) :
    coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2} = 1 := by
  have huniv :
      {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T x + 2} = Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact runsTo_of_meets_entryFor hp hvalid hlen hwords ω
  rw [huniv, measure_univ]

end Vizing
