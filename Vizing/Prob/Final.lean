module

public import Vizing.Prob.Expect
public import Vizing.Prob.Tail
public import Vizing.Prob.Stages
public import Vizing.Prob.OFinal
public import Vizing.Pipeline.Entry
public import Vizing.Statement.Main
public import WordRAM.Sep.ProbSpec
public import WordRAM.Derec.Depth
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Final event bridges and theorem assembly

Bridges separation-logic probability specs (`MeetsE`, `MeetsTail`, `MeetsStages`, `MeetsP`) all the
way to `RunsTo` probability lower bounds `1 - δ ≤ coins {ω | ...}` — both for arbitrary raw inputs
(`entrySpecNoCost`) and for structured inputs with validity and linear-space preconditions
(`entrySpecNoCostFor`, matching `Vizing/Pipeline/Entry.lean`'s `entrySpecFor`) — supplies
high-probability arithmetic (`1 - n^{-d}`), and assembles `EdgeColoringStatement`,
`SmallDegreeEdgeColoringStatement`, and `SmallDegreeMultigraphEdgeColoringStatement` from a
guarded recursive program via `DerecLinearSpec` (definitionally identical to
`WordRAM.derec_linear Q hQ`).
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Credit-free entry specification and `RunsTo` bridges -/

/-- Credit-free entry specification for procedure `0`: starts with `input` at `0, …, len - 1`
followed by zeros up to `2 ^ w`, and returns `out.length` with `out` at `0, …, out.length - 1`
satisfying `Good input out`. -/
def entrySpecNoCost (w : ℕ) (Good : List ℕ → List ℕ → Prop) : Spec (List ℕ) where
  pre input args := ⌜args = [input.length]⌝ *
    Assn.list 0 input * Assn.list input.length (List.replicate (2 ^ w - input.length) 0)
  post input _ v := ⨆ out : List ℕ, ⌜v = out.length ∧ Good input out⌝ * Assn.list 0 out

theorem entrySpecNoCost_post_zeroCredit (w : ℕ) (Good : List ℕ → List ℕ → Prop)
    (input : List ℕ) (args : List ℕ) (v : ℕ) :
    Assn.ZeroCredit ((entrySpecNoCost w Good).post input args v) :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _)

/-- Bridge from `MeetsP` on `entrySpec` to the positive-form `1 - δ ≤ coins {RunsTo ...}`. -/
theorem one_sub_le_runsTo_of_meetsP_entry {w : ℕ} {p : Program} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} {δ : List ℕ → List ℕ → ENNReal}
    (hp : MeetsP w p 0 (entrySpec w T Good) δ) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) :
    1 - δ input [input.length] ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T input + 2} := by
  let S : Set (ℕ → Bool) :=
    {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T input + 2}
  have hmS : MeasurableSet S := by
    have hEq : S = {ω | ∃ o st cost, Runs w p ω (.call 0 0 [.const input.length])
        { mem := initMem input, regs := fun _ => 0, pos := 0 } o st cost ∧
        Good input ((List.range (st.regs 0)).map st.mem) ∧ cost ≤ T input + 2} := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, runsTo_iff_exists_runs]
      exact ⟨fun ⟨out, cost, ⟨o, st, hr, hout⟩, hg, hc⟩ => ⟨o, st, cost, hr, hout ▸ hg, hc⟩,
             fun ⟨o, st, cost, hr, hg, hc⟩ => ⟨_, cost, ⟨o, st, hr, rfl⟩, hg, hc⟩⟩
    rw [hEq]
    exact measurableSet_exists_runs w p _ _ fun _ st cost =>
      Good input ((List.range (st.regs 0)).map st.mem) ∧ cost ≤ T input + 2
  have hfail : coins Sᶜ ≤ δ input [input.length] :=
    runsTo_of_meetsP_entry hp hlen hwords
  have hprob : coins S + coins Sᶜ = 1 := by
    rw [measure_add_measure_compl hmS, measure_univ]
  have hsub : 1 - coins Sᶜ = coins S :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) (by rw [add_comm, hprob])
  rw [← hsub]
  exact tsub_le_tsub_left hfail 1

/-- Convert a `MeetsP` on `(entrySpecNoCost w Good).withCost (fun input _ => T input)` into
`MeetsP` on `entrySpec w T Good`. -/
private theorem meetsP_entrySpec_of_withCost {w : ℕ} {p : Program} {T : List ℕ → ℕ}
    {Good : List ℕ → List ℕ → Prop} {δ : List ℕ → List ℕ → ENNReal}
    (hp : MeetsP w p 0 ((entrySpecNoCost w Good).withCost fun input _ => T input) δ) :
    MeetsP w p 0 (entrySpec w T Good) δ := by
  refine hp.conseq (fun input args => ?_) (fun input args v => Assn.le_mul_gc _) (fun _ _ => le_rfl)
  simp only [Spec.withCost, entrySpecNoCost, entrySpec, Assn.free]
  rw [mul_assoc (⌜args = [input.length]⌝), mul_comm ($ (T input : ℤ)), ← mul_assoc, ← mul_assoc]
  exact Assn.le_mul_gc _

/-- **Entry theorem for `MeetsE`** (via Markov's inequality):
if procedure `0` meets `entrySpecNoCost w Good` with expected cost `≤ E`, then for any `T : ℕ`,
`1 - E / (T + 1) ≤ coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T + 2}`. -/
theorem runsTo_of_meetsE_entry {w : ℕ} {p : Program} {Good : List ℕ → List ℕ → Prop}
    {E : List ℕ → List ℕ → ENNReal}
    (hp : MeetsE w p 0 (entrySpecNoCost w Good) E) (T : ℕ) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w) :
    1 - E input [input.length] / ((T + 1 : ℕ) : ENNReal) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T + 2} := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hP : MeetsP w p 0 ((entrySpecNoCost w Good).withCost fun _ _ => T)
      (fun x args => E x args / ((T + 1 : ℕ) : ENNReal)) := by
    refine ⟨body, hproc, fun x args => ?_⟩
    have hzero : ∀ ρ, Assn.ZeroCredit (⌜ρ = argRegs args⌝ * (entrySpecNoCost w Good).pre x args) :=
      fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _))
          (Assn.zeroCredit_list _ _))
    have hm := (ht x args).markov hzero T
    refine hm.conseq (fun ρ => ?_) (fun o _ => Assn.le_mul_gc _) le_rfl
    simp only [Spec.withCost]
    rw [← mul_assoc, mul_comm (⌜ρ = argRegs args⌝ * _)]
    exact Assn.le_mul_gc _
  exact one_sub_le_runsTo_of_meetsP_entry (meetsP_entrySpec_of_withCost hP) hlen hwords

/-- **Entry theorem for `MeetsTail`**:
if procedure `0` meets `entrySpecNoCost w Good` with exponential tail `(α, β)`, then for any
`δ > 0` and any `T : ℕ` with `(1 + δ) * α ≤ T + 1`,
`1 - exp(-δ * β) ≤ coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T + 2}`. -/
theorem runsTo_of_meetsTail_entry {w : ℕ} {p : Program} {Good : List ℕ → List ℕ → Prop}
    {α β : List ℕ → List ℕ → ℝ}
    (hp : MeetsTail w p 0 (entrySpecNoCost w Good) α β) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * α input [input.length] ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp (-δ * β input [input.length])) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T + 2} := by
  obtain ⟨body, hproc, ht⟩ := hp
  let S : Set (ℕ → Bool) :=
    {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧ cost ≤ T + 2}
  have hmS : MeasurableSet S := by
    have hEq : S = {ω | ∃ o st cost, Runs w p ω (.call 0 0 [.const input.length])
        { mem := initMem input, regs := fun _ => 0, pos := 0 } o st cost ∧
        Good input ((List.range (st.regs 0)).map st.mem) ∧ cost ≤ T + 2} := by
      ext ω
      simp only [S, Set.mem_ofPred_eq, runsTo_iff_exists_runs]
      exact ⟨fun ⟨out, cost, ⟨o, st, hr, hout⟩, hg, hc⟩ => ⟨o, st, cost, hr, hout ▸ hg, hc⟩,
             fun ⟨o, st, cost, hr, hg, hc⟩ => ⟨_, cost, ⟨o, st, hr, rfl⟩, hg, hc⟩⟩
    rw [hEq]
    exact measurableSet_exists_runs w p _ _ fun _ st cost =>
      Good input ((List.range (st.regs 0)).map st.mem) ∧ cost ≤ T + 2
  have hlist : ListAt (initMem input) 0 (input ++ List.replicate (2 ^ w - input.length) 0) :=
    listAt_append.mpr ⟨listAt_initMem input,
      (zeroFrom_initMem input).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem input a < 2 ^ w := by
    intro a; simp only [initMem]
    rcases Nat.lt_or_ge a input.length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [input.length] = argRegs [input.length]⌝ *
      (entrySpecNoCost w Good).pre input [input.length]) h 0 := by
    refine Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩
    simp only [entrySpecNoCost]
    rw [mul_assoc, Assn.pure_mul_apply]
    exact ⟨trivial, hl⟩
  have htail := ht input [input.length] (startState [input.length] (initMem input) 0) h Heap.empty 0
    le_rfl hpre (Heap.disjoint_empty_right h) (by simpa [Heap.union_empty, startState] using hin) hok
    (wordsOk_startState (by simpa using hlen) hmem) δ hδ
  have hfail : coins Sᶜ ≤ ENNReal.ofReal (Real.exp (-δ * β input [input.length])) := by
    refine le_trans (measure_mono ?_) htail
    intro ω hnot
    show ENNReal.ofReal ((1 + δ) * α input [input.length]) ≤
      costOf w p body (fun o _ => (entrySpecNoCost w Good).post input [input.length] o.value)
        (startState [input.length] (initMem input) 0) Heap.empty ω
    by_contra hlt
    push Not at hlt
    apply hnot
    have hfin : costOf w p body _ _ Heap.empty ω ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
    obtain ⟨k, hk⟩ := costOf_lt_top_iff.mp (lt_top_iff_ne_top.mpr hfin)
    have hk_le : k ≤ T := by
      have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) := by
        rw [← costOf_eq_nat_iff.mpr hk]
        exact lt_of_lt_of_le hlt (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hT)
      have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
      omega
    obtain ⟨o, st', h', hrun, hq, hd', hin', -⟩ := hk
    obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, -, hpost, -⟩ := hq
    obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
    have hat : ListAt st'.mem 0 out :=
      Assn.listAt_of_list hlo ((Heap.in_union hd12).mp (by simpa [Heap.union_empty] using hin')).1
    refine ⟨out, argsSize [.const input.length] + k + 1, ?_, hgood, ?_⟩
    · refine runsTo_iff_exists_runs.mpr ⟨.normal,
        { st' with regs := Function.update (fun _ => 0) 0 o.value },
        runs_call_iff.mpr ⟨[input.length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
          hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
      simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using hat i (by simp at hi; omega)
    · simp only [argsSize, Expr.size]; omega
  have hprob : coins S + coins Sᶜ = 1 := by
    rw [measure_add_measure_compl hmS, measure_univ]
  have hsub : 1 - coins Sᶜ = coins S :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) (by rw [add_comm, hprob])
  rw [← hsub]
  exact tsub_le_tsub_left hfail 1

/-! ### Valid-input credit-free entry specification (`entrySpecNoCostFor`) and `RunsTo` bridges -/

/-- Credit-free entry specification of procedure `0` over structured inputs `x : α` encoded as
`enc x`, restricted to inputs satisfying `Valid x` (e.g., valid graph encodings and linear-space
bounds, matching `Vizing.entrySpecFor` in `Vizing/Pipeline/Entry.lean`). Owns `enc x` at address
`0` and all remaining zeroed cells up to `2 ^ w`; finishes owning `out` at address `0` with
`Good x out` and return value `out.length`. -/
def entrySpecNoCostFor {α : Type*} (w : ℕ) (enc : α → List ℕ) (Valid : α → Prop)
    (Good : α → List ℕ → Prop) : Spec α where
  pre x args := ⌜args = [(enc x).length] ∧ Valid x⌝ *
    (Assn.list 0 (enc x) * Assn.free (enc x).length (2 ^ w - (enc x).length))
  post x _ v := ⨆ out : List ℕ, ⌜v = out.length ∧ Good x out⌝ * Assn.list 0 out

theorem entrySpecNoCostFor_post_zeroCredit {α : Type*} (w : ℕ) (enc : α → List ℕ)
    (Valid : α → Prop) (Good : α → List ℕ → Prop) (x : α) (args : List ℕ) (v : ℕ) :
    Assn.ZeroCredit ((entrySpecNoCostFor w enc Valid Good).post x args v) :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _)

/-- Convert a `MeetsP` on `(entrySpecNoCostFor w enc Valid Good).withCost (fun x _ => T x)` into
`MeetsP` on `entrySpecFor w enc Valid T Good`. -/
private theorem meetsP_entrySpecFor_of_withCost {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {T : α → ℕ} {Good : α → List ℕ → Prop}
    {δ : α → List ℕ → ENNReal}
    (hp : MeetsP w p 0 ((entrySpecNoCostFor w enc Valid Good).withCost fun x _ => T x) δ) :
    MeetsP w p 0 (entrySpecFor w enc Valid T Good) δ := by
  refine hp.conseq (fun x args => ?_) (fun _ _ _ => Assn.le_mul_gc _) (fun _ _ => le_rfl)
  simp only [Spec.withCost, entrySpecNoCostFor, entrySpecFor]
  rw [mul_assoc (⌜args = [(enc x).length] ∧ Valid x⌝), mul_comm ($ (T x : ℤ)), ← mul_assoc]
  exact Assn.le_mul_gc _

/-- Shared setup for `entrySpecNoCostFor` cost-tail bridges: constructs the initial heap and
reduces any `costOf` upper tail bound to a `RunsTo` probability lower bound. -/
private theorem one_sub_le_runsTo_of_costOf_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {Good : α → List ℕ → Prop}
    {body : Stmt} (hproc : p.procs[0]? = some body)
    {x : α} (hvalid : Valid x) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) {T : ℕ} {B : ℝ} (hBT : B ≤ (T + 1 : ℕ)) {δ : ENNReal}
    (htail : ∀ h, (⌜argRegs [(enc x).length] = argRegs [(enc x).length]⌝ *
        (entrySpecNoCostFor w enc Valid Good).pre x [(enc x).length]) h 0 →
      h.In (initMem (enc x)) → h.AddrOk w →
      (∀ a, initMem (enc x) a < 2 ^ w) →
      coins {ω | ENNReal.ofReal B ≤
          costOf w p body (fun o _ => (entrySpecNoCostFor w enc Valid Good).post x [(enc x).length] o.value)
            (startState [(enc x).length] (initMem (enc x)) 0) Heap.empty ω} ≤ δ) :
    1 - δ ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2} := by
  let S : Set (ℕ → Bool) :=
    {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2}
  have hmS : MeasurableSet S :=
    measurableSet_runsTo w p (enc x) fun out cost => Good x out ∧ cost ≤ T + 2
  have hlist : ListAt (initMem (enc x)) 0
      (enc x ++ List.replicate (2 ^ w - (enc x).length) 0) :=
    listAt_append.mpr ⟨listAt_initMem (enc x),
      (zeroFrom_initMem (enc x)).listAt_replicate (by omega)⟩
  obtain ⟨h, hl, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) hlist (by simp; omega)
  rw [Assn.list_append, zero_add] at hl
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := by
    intro a; simp only [initMem]
    rcases Nat.lt_or_ge a (enc x).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length]⌝ *
      (entrySpecNoCostFor w enc Valid Good).pre x [(enc x).length]) h 0 := by
    refine Assn.pure_mul_apply.mpr ⟨rfl, ?_⟩
    simp only [entrySpecNoCostFor, Assn.free]
    exact Assn.pure_mul_apply.mpr ⟨⟨trivial, hvalid⟩, hl⟩
  have hfail : coins Sᶜ ≤ δ := by
    refine le_trans (measure_mono ?_) (htail h hpre hin hok hmem)
    intro ω hnot
    show ENNReal.ofReal B ≤
      costOf w p body (fun o _ => (entrySpecNoCostFor w enc Valid Good).post x [(enc x).length] o.value)
        (startState [(enc x).length] (initMem (enc x)) 0) Heap.empty ω
    by_contra hlt
    push Not at hlt
    apply hnot
    have hfin : costOf w p body _ _ Heap.empty ω ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
    obtain ⟨k, hk⟩ := costOf_lt_top_iff.mp (lt_top_iff_ne_top.mpr hfin)
    have hk_le : k ≤ T := by
      have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) := by
        rw [← costOf_eq_nat_iff.mpr hk]
        exact lt_of_lt_of_le hlt (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hBT)
      have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
      omega
    obtain ⟨o, st', h', hrun, hq, _, hin', -⟩ := hk
    obtain ⟨h₁, h₂, c₁, c₂, hd12, rfl, -, hpost, -⟩ := hq
    obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
    obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
    have hat : ListAt st'.mem 0 out :=
      Assn.listAt_of_list hlo ((Heap.in_union hd12).mp (by simpa [Heap.union_empty] using hin')).1
    refine ⟨out, argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
    · refine runsTo_iff_exists_runs.mpr ⟨.normal,
        { st' with regs := Function.update (fun _ => 0) 0 o.value },
        runs_call_iff.mpr ⟨[(enc x).length], body, o, st', k, by simp [evalArgs, Expr.eval, hlen],
          hproc, hrun, rfl, rfl, rfl⟩, ?_⟩
      simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using hat i (by simp at hi; omega)
    · simp only [argsSize, Expr.size]; omega
  have hprob : coins S + coins Sᶜ = 1 := by
    rw [measure_add_measure_compl hmS, measure_univ]
  have hsub : 1 - coins Sᶜ = coins S :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) (by rw [add_comm, hprob])
  rw [← hsub]
  exact tsub_le_tsub_left hfail 1

/-- **Valid-input entry theorem for `MeetsE`** (via Markov's inequality):
if procedure `0` meets `entrySpecNoCostFor w enc Valid Good` with expected cost `≤ E`, then for
every valid input `x` and budget `T : ℕ`,
`1 - E x [(enc x).length] / (T + 1) ≤ coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2}`. -/
theorem runsTo_of_meetsE_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {Good : α → List ℕ → Prop}
    {E : α → List ℕ → ENNReal}
    (hp : MeetsE w p 0 (entrySpecNoCostFor w enc Valid Good) E) (T : ℕ) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w) :
    1 - E x [(enc x).length] / ((T + 1 : ℕ) : ENNReal) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2} := by
  obtain ⟨body, hproc, ht⟩ := hp
  have hP : MeetsP w p 0 ((entrySpecNoCostFor w enc Valid Good).withCost fun _ _ => T)
      (fun x args => E x args / ((T + 1 : ℕ) : ENNReal)) := by
    refine ⟨body, hproc, fun x args => ?_⟩
    have hzero : ∀ ρ, Assn.ZeroCredit (⌜ρ = argRegs args⌝ * (entrySpecNoCostFor w enc Valid Good).pre x args) :=
      fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
        (Assn.zeroCredit_mul (Assn.zeroCredit_pure _)
          (Assn.zeroCredit_mul (Assn.zeroCredit_list _ _) (Assn.zeroCredit_free _ _)))
    have hm := (ht x args).markov hzero T
    refine hm.conseq (fun ρ => ?_) (fun _ _ => Assn.le_mul_gc _) le_rfl
    simp only [Spec.withCost]
    rw [← mul_assoc, mul_comm (⌜ρ = argRegs args⌝ * _)]
    exact Assn.le_mul_gc _
  exact one_sub_le_coins_of_meetsP_entryFor (meetsP_entrySpecFor_of_withCost hP) hvalid hlen hwords

/-- **Valid-input entry theorem for `MeetsTail`**:
if procedure `0` meets `entrySpecNoCostFor w enc Valid Good` with exponential tail `(a, b)`, then
for every valid input `x`, every `δ > 0`, and every `T : ℕ` with
`(1 + δ) * a x [(enc x).length] ≤ T + 1`,
`1 - exp(-δ * b x [(enc x).length]) ≤ coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2}`. -/
theorem runsTo_of_meetsTail_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {Good : α → List ℕ → Prop}
    {a b : α → List ℕ → ℝ}
    (hp : MeetsTail w p 0 (entrySpecNoCostFor w enc Valid Good) a b) {x : α} (hvalid : Valid x)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * a x [(enc x).length] ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length])) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2} := by
  obtain ⟨body, hproc, ht⟩ := hp
  refine one_sub_le_runsTo_of_costOf_entryFor hproc hvalid hlen hwords hT fun h hpre hin hok hmem => ?_
  exact ht x [(enc x).length] (startState [(enc x).length] (initMem (enc x)) 0) h Heap.empty 0
    le_rfl hpre (Heap.disjoint_empty_right h) (by simpa [Heap.union_empty, startState] using hin) hok
    (wordsOk_startState (by simpa using hlen) hmem) δ hδ

/-- **Valid-input entry theorem for `MeetsStages`** (Proposition 10.3 on procedure `0`):
if procedure `0` meets `entrySpecNoCostFor w enc Valid Good` with `k` stages of conditional tail
parameters `(a, b)` and deterministic overhead `D`, then for every valid input `x` with
`k x [(enc x).length] > 0`, positive `(a, b)`, and `T : ℕ` with
`(∑ i, a ... i) + D ... + t ≤ T + 1`,
`1 - exp(-(min_i b_i / (2 a_i)) * (t - 2 ∑ a_i / b_i)) ≤ coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2}`. -/
theorem runsTo_of_meetsStages_entryFor {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → Prop} {Good : α → List ℕ → Prop}
    {k : α → List ℕ → ℕ}
    {a b : (x : α) → (args : List ℕ) → Fin (k x args) → ℝ}
    {D : α → List ℕ → ℕ}
    (hp : MeetsStages w p 0 (entrySpecNoCostFor w enc Valid Good) k a b D)
    {x : α} [NeZero (k x [(enc x).length])]
    (ha : ∀ i, 0 < a x [(enc x).length] i) (hb : ∀ i, 0 < b x [(enc x).length] i)
    (hvalid : Valid x) (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    {t : ℝ} {T : ℕ}
    (hT : (∑ i, a x [(enc x).length] i) + (D x [(enc x).length] : ℝ) + t ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty
            fun i => b x [(enc x).length] i / (2 * a x [(enc x).length] i)) *
          (t - 2 * ∑ i, a x [(enc x).length] i / b x [(enc x).length] i))) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧ cost ≤ T + 2} := by
  obtain ⟨body, hproc, ht⟩ := hp
  refine one_sub_le_runsTo_of_costOf_entryFor hproc hvalid hlen hwords hT fun h hpre hin hok hmem => ?_
  exact (ht x [(enc x).length]).prop_10_3 ha hb le_rfl hpre (Heap.disjoint_empty_right h)
    (by simpa [Heap.union_empty, startState] using hin) hok
    (wordsOk_startState (by simpa using hlen) hmem) t

/-! ### High-probability arithmetic helpers (`1 - n^{-d}`) -/

/-- When `n ≤ 1` or `d = 0`, the target probability `1 - n^{-d}` is `0`. -/
theorem one_sub_inv_pow_eq_zero {n d : ℕ} (h : n ≤ 1 ∨ d = 0) :
    (1 : ENNReal) - ((n : ENNReal) ^ d)⁻¹ = 0 := by
  rcases h with hn | rfl
  · interval_cases n
    · cases d with
      | zero => simp
      | succ d => simp [zero_pow (Nat.succ_ne_zero d)]
    · simp
  · simp

/-- For `n ≥ 2` and `c ≥ d`, `exp(-c * log n) ≤ n^{-d}` in `ENNReal`. -/
theorem exp_neg_mul_log_le_inv_pow {n d : ℕ} {c : ℝ} (hn : 2 ≤ n) (hc : (d : ℝ) ≤ c) :
    ENNReal.ofReal (Real.exp (-c * Real.log n)) ≤ ((n : ENNReal) ^ d)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have h1 : -c * Real.log (n : ℝ) ≤ -(d : ℝ) * Real.log (n : ℝ) := by nlinarith
  calc ENNReal.ofReal (Real.exp (-c * Real.log n))
      ≤ ENNReal.ofReal (Real.exp (-(d : ℝ) * Real.log n)) :=
        ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h1)
    _ = ENNReal.ofReal (((n : ℝ) ^ d)⁻¹) := by
        congr 1
        rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hn_pos]
    _ = ((n : ENNReal) ^ d)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hn_pos.le,
          ENNReal.ofReal_natCast]

/-- Discrete `Nat.log 2 n` form: for `n ≥ 2`, `exp(-(2 * d) * Nat.log 2 n) ≤ n^{-d}`. -/
theorem exp_neg_two_mul_natLog_le_inv_pow {n d : ℕ} (hn : 2 ≤ n) :
    ENNReal.ofReal (Real.exp (-(2 * (d : ℝ)) * (Nat.log 2 n : ℝ))) ≤ ((n : ENNReal) ^ d)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hn_lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num) n
  have hlog_le : Real.log (n : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
    have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
      Real.log_le_log hn_pos hn_lt.le
    rw [Real.log_pow] at h1
    have hlog2 : Real.log 2 ≤ 1 := by
      have : (2 : ℝ) ≤ Real.exp 1 := le_trans (by norm_num) (Real.add_one_le_exp 1)
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hnat : (Nat.log 2 n + 1 : ℝ) ≤ 2 * (Nat.log 2 n : ℝ) := by
      have : (1 : ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hlog_pos
      linarith
    push_cast at h1
    nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
  refine le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
    (exp_neg_mul_log_le_inv_pow hn (c := d) le_rfl)
  nlinarith

/-- Power-of-two form: for `n ≥ 2`, `2^{-(d * (Nat.log 2 n + 1))} ≤ n^{-d}`. -/
theorem two_pow_neg_le_inv_pow {n d : ℕ} (_hn : 2 ≤ n) :
    ((2 : ENNReal) ^ (d * (Nat.log 2 n + 1)))⁻¹ ≤ ((n : ENNReal) ^ d)⁻¹ := by
  rw [ENNReal.inv_le_inv]
  have hlt : n ≤ 2 ^ (Nat.log 2 n + 1) := (Nat.lt_pow_succ_log_self (by norm_num) n).le
  have hpow : n ^ d ≤ 2 ^ (d * (Nat.log 2 n + 1)) := by
    calc n ^ d ≤ (2 ^ (Nat.log 2 n + 1)) ^ d := Nat.pow_le_pow_left hlt d
      _ = 2 ^ ((Nat.log 2 n + 1) * d) := (pow_mul 2 _ d).symm
      _ = 2 ^ (d * (Nat.log 2 n + 1)) := by ring_nf
  exact_mod_cast hpow

/-! ### Derecursion specifications and final theorem assembly -/

/-- Specification matching `WordRAM.derec_linear Q hQ` definitionally.
Taking this as an explicit parameter lets `Vizing/Prob/Final.lean` remain completely axiom-clean
while `WordRAM/Derec/Main.lean` is being completed; once `derec_linear` is proved,
callers simply pass `WordRAM.derec_linear Q hQ`. -/
def DerecLinearSpec (Q : Program) : Prop :=
  ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C W : ℕ, ∀ c, W ≤ c →
    ∀ (x : List ℕ) (E : List ℕ → ℕ → Prop),
      coins {ω | ∃ y k, RunsTo (linearWordSize c x) Q x ω y k ∧ E y k} ≤
        coins {ω | ∃ y k cost, RunsTo (linearWordSize (c + 1) x) H x ω y cost ∧ E y k ∧
          cost ≤ A * k + B * (x.length + y.length) + C}

/-- Specification matching `WordRAM.derec_probD Q` definitionally. -/
def DerecProbDSpec (Q : Program) : Prop :=
  ∃ H : Program, H.IsNonRecursive ∧ ∃ A B C F W : ℕ, ∀ w, W ≤ w →
    ∀ x : List ℕ, (∀ v ∈ x, v < 2 ^ w) → ∀ D : ℕ, F * D ≤ 2 ^ w → ∀ E : List ℕ → ℕ → Prop,
      coins {ω | ∃ y k, RunsToD w Q D x ω y k ∧ E y k} ≤
        coins {ω | ∃ y k cost, RunsTo (w + 1) H x ω y cost ∧ E y k ∧
          cost ≤ A * k + B * (x.length + y.length) + C}

/-- Non-vacuity witness: the trivial non-recursive program returning `[]` satisfies
`DerecLinearSpec`. -/
theorem derecLinearSpec_nonvacuous : DerecLinearSpec ⟨[.ret (.const 0)]⟩ := by
  let Q : Program := ⟨[.ret (.const 0)]⟩
  have hnr : Q.IsNonRecursive := fun i s hs j hcall => by
    cases i with
    | zero => simp [Q] at hs; subst hs; cases hcall
    | succ i => simp [Q] at hs
  refine ⟨Q, hnr, 1, 0, 0, 0, fun c _ x E => measure_mono fun ω ⟨y, k, hrun, hE⟩ => ?_⟩
  obtain ⟨o₁, st₁, hr₁, rfl⟩ := runsTo_iff_exists_runs.mp hrun
  have hlen1 : x.length < 2 ^ linearWordSize c x := by
    obtain ⟨vs, body, o', st', k', hargs, -, -, -, -, -⟩ := runs_call_iff.mp hr₁
    simp only [evalArgs, Expr.eval] at hargs
    split_ifs at hargs with h
    exact h
  have hlen2 : x.length < 2 ^ linearWordSize (c + 1) x := by
    have hsucc : linearWordSize (c + 1) x = linearWordSize c x + 1 := by unfold linearWordSize; omega
    rw [hsucc]
    exact lt_of_lt_of_le hlen1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrunQ : ∀ w, x.length < 2 ^ w → RunsTo w Q x ω [] 4 := fun w hlen => by
    refine ⟨3, ?_⟩
    simp [run, exec, evalArgs, Expr.eval, Q, hlen, Nat.two_pow_pos w, argsSize, Expr.size]
  obtain ⟨o₂, st₂, hr₂, hy2⟩ := runsTo_iff_exists_runs.mp (hrunQ (linearWordSize c x) hlen1)
  obtain ⟨rfl, rfl, rfl⟩ := hr₁.det hr₂
  exact ⟨[], 4, 4, hrunQ (linearWordSize (c + 1) x) hlen2, by simpa [hy2] using hE, by omega⟩

/-- Non-vacuity witness: the trivial non-recursive program returning `[]` satisfies
`DerecProbDSpec`. -/
theorem derecProbDSpec_nonvacuous : DerecProbDSpec ⟨[.ret (.const 0)]⟩ := by
  let Q : Program := ⟨[.ret (.const 0)]⟩
  have hnr : Q.IsNonRecursive := fun i s hs j hcall => by
    cases i with
    | zero => simp [Q] at hs; subst hs; cases hcall
    | succ i => simp [Q] at hs
  refine ⟨Q, hnr, 1, 0, 0, 1, 1, fun w hw x hx D _ E =>
    measure_mono fun ω ⟨y, k, hrunD, hE⟩ => ?_⟩
  obtain ⟨o₁, st₁, hr₁, rfl⟩ := runsTo_iff_exists_runs.mp hrunD.runsTo
  have hlen1 : x.length < 2 ^ w := by
    obtain ⟨vs, body, o', st', k', hargs, -, -, -, -, -⟩ := runs_call_iff.mp hr₁
    simp only [evalArgs, Expr.eval] at hargs
    split_ifs at hargs with h
    exact h
  have hlen2 : x.length < 2 ^ (w + 1) := lt_of_lt_of_le hlen1 (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hrunQ : ∀ w', x.length < 2 ^ w' → RunsTo w' Q x ω [] 4 := fun w' hlen => by
    refine ⟨3, ?_⟩
    simp [run, exec, evalArgs, Expr.eval, Q, hlen, Nat.two_pow_pos w', argsSize, Expr.size]
  obtain ⟨o₂, st₂, hr₂, hy2⟩ := runsTo_iff_exists_runs.mp (hrunQ w hlen1)
  obtain ⟨rfl, rfl, rfl⟩ := hr₁.det hr₂
  exact ⟨[], 4, 4, hrunQ (w + 1) hlen2, by simpa [hy2] using hE, by omega⟩

/-! ### Graph encoding length helpers -/

private theorem encodeGraph_length_eq (n : ℕ) (es : List (Fin n × Fin n)) :
    (encodeGraph n es).length = 2 + 2 * es.length := by
  induction es with
  | nil => simp [encodeGraph]
  | cons _ _ ih => simp [encodeGraph] at ih ⊢; omega

theorem IsEdgeList.length_eq_card {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {es : List (Fin n × Fin n)} (h : IsEdgeList G es) :
    es.length = G.edgeFinset.card := by
  have hto : (es.map fun e => s(e.1, e.2)).toFinset = G.edgeFinset := by
    ext x
    simp only [List.mem_toFinset, SimpleGraph.mem_edgeFinset]
    exact (h.2 x).symm
  rw [← hto, List.toFinset_card_of_nodup h.1, List.length_map]

/-! ### Theorem 1.1 and Corollary C.1 final assembly -/

/-- **Assembly of Theorem 1.1 (`EdgeColoringStatement`)** from a guarded recursive program `Q`
satisfying `DerecLinearSpec Q` and the `O(m log n)` high-probability bound at `linearWordSize c`. -/
theorem edgeColoringStatement_of_derecLinear (Q : Program) (c₀ : ℕ)
    (hcompile : DerecLinearSpec Q)
    (hQ : ∀ d : ℕ, ∃ K₀ : ℕ, ∀ c ≥ c₀,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        IsEdgeList G es →
          1 - (((max n 2 : ℕ) : ENNReal) ^ d)⁻¹ ≤
            coins (ColorsWithin (linearWordSize c (encodeGraph n es)) Q G es (G.maxDegree + 1)
              (K₀ * (G.edgeFinset.card * Nat.log 2 n + 1)))) :
    EdgeColoringStatement := by
  obtain ⟨H, hH, A, B, C, W, hder⟩ := hcompile
  let c : ℕ := max c₀ W
  refine ⟨c + 1, H, hH, fun d => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hQ d
  refine ⟨A * K₀ + 5 * B + C, fun n G _ es hes => ?_⟩
  have hlen_es : es.length = G.edgeFinset.card := hes.length_eq_card
  have hm_le : G.edgeFinset.card ≤ G.edgeFinset.card * Nat.log 2 n := by
    by_cases hn : n ≤ 1
    · have hempty : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        induction e using Sym2.ind with
        | _ u v =>
          have hne : u ≠ v := G.ne_of_adj he
          exact hne (Fin.ext (by omega))
      simp [hempty]
    · have hlog1 : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by omega)
      exact Nat.le_mul_of_pos_right _ (by omega)
  have h1 := hK₀ c (le_max_left c₀ W) n G es hes
  have h2 := hder c (le_max_right c₀ W) (encodeGraph n es)
    (fun out k =>
      (∃ χ : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ ∧
        out = es.map fun e => χ s(e.1, e.2)) ∧
      k ≤ K₀ * (G.edgeFinset.card * Nat.log 2 n + 1))
  refine le_trans h1 (le_trans h2 (measure_mono ?_))
  rintro ω ⟨out, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩
  refine ⟨out, cost, hrun, hcol, ?_⟩
  obtain ⟨χ, -, rfl⟩ := hcol
  have hxin : (encodeGraph n es).length = 2 + 2 * G.edgeFinset.card := by
    rw [encodeGraph_length_eq, hlen_es]
  have hyout : (es.map fun e => χ s(e.1, e.2)).length = G.edgeFinset.card := by
    rw [List.length_map, hlen_es]
  rw [hxin, hyout] at hcost
  nlinarith

/-- **Assembly of Corollary C.1 part 1 (`SmallDegreeEdgeColoringStatement`)** from a guarded
recursive program `Q` satisfying `DerecLinearSpec Q` and the `O(m log Δ)` high-probability bound. -/
theorem smallDegreeEdgeColoringStatement_of_derecLinear (Q : Program) (c₀ : ℕ)
    (hcompile : DerecLinearSpec Q)
    (hQ : ∀ d : ℕ, ∃ K₀ : ℕ, ∀ c ≥ c₀,
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (es : List (Fin n × Fin n)),
        (∀ v, ∃ w, G.Adj v w) → IsEdgeList G es →
          1 - (((max n 2 : ℕ) : ENNReal) ^ d)⁻¹ ≤
            coins (ColorsWithin (linearWordSize c (encodeGraph n es)) Q G es (G.maxDegree + 1)
              (K₀ * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1)))) :
    SmallDegreeEdgeColoringStatement := by
  obtain ⟨H, hH, A, B, C, W, hder⟩ := hcompile
  let c : ℕ := max c₀ W
  refine ⟨c + 1, H, hH, fun d => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hQ d
  refine ⟨A * K₀ + 5 * B + C, fun n G _ es hnoiso hes => ?_⟩
  have hlen_es : es.length = G.edgeFinset.card := hes.length_eq_card
  have h1 := hK₀ c (le_max_left c₀ W) n G es hnoiso hes
  have h2 := hder c (le_max_right c₀ W) (encodeGraph n es)
    (fun out k =>
      (∃ χ : Sym2 (Fin n) → ℕ, IsEdgeColoring G (G.maxDegree + 1) χ ∧
        out = es.map fun e => χ s(e.1, e.2)) ∧
      k ≤ K₀ * (G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) + 1))
  refine le_trans h1 (le_trans h2 (measure_mono ?_))
  rintro ω ⟨out, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩
  refine ⟨out, cost, hrun, hcol, ?_⟩
  obtain ⟨χ, -, rfl⟩ := hcol
  have hxin : (encodeGraph n es).length = 2 + 2 * G.edgeFinset.card := by
    rw [encodeGraph_length_eq, hlen_es]
  have hyout : (es.map fun e => χ s(e.1, e.2)).length = G.edgeFinset.card := by
    rw [List.length_map, hlen_es]
  rw [hxin, hyout] at hcost
  have hm_le : G.edgeFinset.card ≤ G.edgeFinset.card * (Nat.log 2 G.maxDegree + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  nlinarith

/-- **Assembly of Corollary C.1 part 2 (`SmallDegreeMultigraphEdgeColoringStatement`)** from a
guarded recursive program `Q` satisfying `DerecLinearSpec Q` and the `O(m log Δ)` high-probability
bound. -/
theorem smallDegreeMultigraphEdgeColoringStatement_of_derecLinear (Q : Program) (c₀ : ℕ)
    (hcompile : DerecLinearSpec Q)
    (hQ : ∀ d : ℕ, ∃ K₀ : ℕ, ∀ c ≥ c₀,
      ∀ (n : ℕ) (es : List (Fin n × Fin n)), IsLoopless es → (∀ v, 0 < multiDegree es v) →
        1 - (((max n 2 : ℕ) : ENNReal) ^ d)⁻¹ ≤
          coins (MultiColorsWithin (linearWordSize c (encodeGraph n es)) Q es
            (multiMaxDegree es + maxEdgeMultiplicity es)
            (K₀ * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1)))) :
    SmallDegreeMultigraphEdgeColoringStatement := by
  obtain ⟨H, hH, A, B, C, W, hder⟩ := hcompile
  let c : ℕ := max c₀ W
  refine ⟨c + 1, H, hH, fun d => ?_⟩
  obtain ⟨K₀, hK₀⟩ := hQ d
  refine ⟨A * K₀ + 5 * B + C, fun n es hloop hnoiso => ?_⟩
  have h1 := hK₀ c (le_max_left c₀ W) n es hloop hnoiso
  have h2 := hder c (le_max_right c₀ W) (encodeGraph n es)
    (fun out k =>
      (∃ χ : Fin es.length → ℕ, IsMultiEdgeColoring es (multiMaxDegree es + maxEdgeMultiplicity es) χ ∧
        out = List.ofFn χ) ∧
      k ≤ K₀ * (es.length * (Nat.log 2 (multiMaxDegree es) + 1) + 1))
  refine le_trans h1 (le_trans h2 (measure_mono ?_))
  rintro ω ⟨out, k, cost, hrun, ⟨hcol, hk⟩, hcost⟩
  refine ⟨out, cost, hrun, hcol, ?_⟩
  obtain ⟨χ, -, rfl⟩ := hcol
  have hxin : (encodeGraph n es).length = 2 + 2 * es.length := encodeGraph_length_eq n es
  have hyout : (List.ofFn χ).length = es.length := List.length_ofFn
  rw [hxin, hyout] at hcost
  have hm_le : es.length ≤ es.length * (Nat.log 2 (multiMaxDegree es) + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  nlinarith

end Vizing
