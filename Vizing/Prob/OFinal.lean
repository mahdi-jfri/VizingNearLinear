module

public import Vizing.Prob.Expect
public import Vizing.Prob.Tail
public import Vizing.Prob.OStages
public import Vizing.Prob.OracleBridge

/-!
# Oracle entry bridges and `HashCond.combine` entry theorems

Lifts the credit-free entry specifications and `RunsTo` bridges of `Vizing/Prob/Final.lean` to an
arbitrary `Oracle σ`, and composes them with `HashCond.combine_runsToO` (`Vizing/Prob/OracleBridge.lean`)
to obtain single-tape `RunsTo` probability lower bounds on the real program directly from
`OMeetsE`, `OMeetsTail`, or `OMeetsStages` proofs on procedure `0` under
`(Oracle.ofModel isHash isPriv M).withLog`.

## Main definitions and results

* `entryOSpecNoCost`, `entryOSpecNoCostFor`, `entryOSpecFor`: oracle entry specs owning `input`
  (or `enc x`) at `0` and all non-private zeroed cells below `2 ^ w`.
* `fail_runsToO_of_omeetsP_entryFor`, `one_sub_le_runsToO_of_omeetsP_entryFor`,
  `one_sub_le_runsToO_of_omeetsP_entry`, `runsToO_of_omeetsE_entry`, `runsToO_of_omeetsTail_entry`,
  `runsToO_of_omeetsStages_entry`, plus `_entryFor` variants for structured valid inputs.
* `HashCond.combine_omeetsP_entryFor`, `HashCond.combine_omeetsE_entry`,
  `HashCond.combine_omeetsTail_entry`, `HashCond.combine_omeetsStages_entry`, plus `_entryFor`
  variants: one-step whole-program bridges from an oracle judgment on
  `(Oracle.ofModel isHash isPriv M).withLog` + a dictionary `ExecDictSeq` bound to
  `1 - (δ_alg + δ_dict) ≤ coins {ω | ∃ out cost, RunsTo ...}`.
-/

@[expose] public section

namespace Vizing

open WordRAM WordRAM.Sep MeasureTheory
open scoped ENNReal

/-! ### Credit-free oracle entry specifications -/

/-- Credit-free entry specification for procedure `0` under an oracle `O`: owns `input` at `0`
and all non-private zeroed cells below `2 ^ w`, returning `out.length` with `out` at `0`
satisfying `Good input ds₀ out ds'`. -/
def entryOSpecNoCost {σ : Type} (O : Oracle σ) (w : ℕ)
    (Good : List ℕ → σ → List ℕ → σ → Prop) : OSpec σ (List ℕ) where
  pre input args _ := ⌜args = [input.length]⌝ *
    (Assn.list 0 input *
      Assn.cells {a | input.length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))
  post input _ ds₀ v ds' :=
    ⨆ out : List ℕ, ⌜v = out.length ∧ Good input ds₀ out ds'⌝ * Assn.list 0 out

theorem entryOSpecNoCost_post_zeroCredit {σ : Type} (O : Oracle σ) (w : ℕ)
    (Good : List ℕ → σ → List ℕ → σ → Prop)
    (input : List ℕ) (args : List ℕ) (ds₀ : σ) (v : ℕ) (ds' : σ) :
    Assn.ZeroCredit ((entryOSpecNoCost O w Good).post input args ds₀ v ds') :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _)

/-- Credit-free entry specification for procedure `0` under an oracle `O` over structured valid
inputs `x : α` encoded as `enc x` and valid initial oracle state `ds₀ : σ`. -/
def entryOSpecNoCostFor {σ : Type} {α : Type*} (O : Oracle σ) (w : ℕ)
    (enc : α → List ℕ) (Valid : α → σ → Prop) (Good : α → σ → List ℕ → σ → Prop) : OSpec σ α where
  pre x args ds₀ := ⌜args = [(enc x).length] ∧ Valid x ds₀⌝ *
    (Assn.list 0 (enc x) *
      Assn.cells {a | (enc x).length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))
  post x _ ds₀ v ds' :=
    ⨆ out : List ℕ, ⌜v = out.length ∧ Good x ds₀ out ds'⌝ * Assn.list 0 out

theorem entryOSpecNoCostFor_post_zeroCredit {σ : Type} {α : Type*} (O : Oracle σ) (w : ℕ)
    (enc : α → List ℕ) (Valid : α → σ → Prop) (Good : α → σ → List ℕ → σ → Prop)
    (x : α) (args : List ℕ) (ds₀ : σ) (v : ℕ) (ds' : σ) :
    Assn.ZeroCredit ((entryOSpecNoCostFor O w enc Valid Good).post x args ds₀ v ds') :=
  Assn.zeroCredit_iSup fun _ => Assn.zeroCredit_mul (Assn.zeroCredit_pure _) (Assn.zeroCredit_list _ _)

/-- Credited entry specification for procedure `0` under an oracle `O` over structured valid inputs
`x : α` encoded as `enc x`, valid initial oracle state `ds₀ : σ`, and step budget `T x`. -/
def entryOSpecFor {σ : Type} {α : Type*} (O : Oracle σ) (w : ℕ)
    (enc : α → List ℕ) (Valid : α → σ → Prop) (T : α → ℕ)
    (Good : α → σ → List ℕ → σ → Prop) : OSpec σ α where
  pre x args ds₀ := ⌜args = [(enc x).length] ∧ Valid x ds₀⌝ * $ (T x : ℤ) *
    (Assn.list 0 (enc x) *
      Assn.cells {a | (enc x).length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false} (fun _ => 0))
  post x _ ds₀ v ds' :=
    ⨆ out : List ℕ, ⌜v = out.length ∧ Good x ds₀ out ds'⌝ * Assn.list 0 out

/-! ### Shared oracle entry failure-probability reduction -/

/-- Shared setup for oracle entry cost-tail bridges: builds the initial non-private heap and
reduces any `costOfO` upper tail bound to a failure-probability bound on `RunsToO`. -/
private theorem fail_le_of_costOfO_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    (hO0 : O.call 0 = none) {body : Stmt} (hproc : p.procs[0]? = some body)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false)
    {T : ℕ} {B : ℝ} (hBT : B ≤ (T + 1 : ℕ)) {δ : ENNReal}
    (htail : ∀ h, (⌜argRegs [(enc x).length] = argRegs [(enc x).length] ∧ ds₀ = ds₀⌝ *
        (entryOSpecNoCostFor O w enc Valid Good).pre x [(enc x).length] ds₀) h 0 →
      h.In (initMem (enc x)) → h.AddrOkO O.isPriv w →
      (∀ a, initMem (enc x) a < 2 ^ w) →
      coins {ω | ENNReal.ofReal B ≤
          costOfO O w p body
            (fun o _ ds' => (entryOSpecNoCostFor O w enc Valid Good).post x [(enc x).length] ds₀ o.value ds')
            (startState [(enc x).length] (initMem (enc x)) 0) ds₀ Heap.empty ω} ≤ δ) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T + 2} ≤ δ := by
  obtain ⟨h₁, hl₁, hin₁, hok₁⟩ :=
    Assn.exists_list_of_listAt (w := w) (listAt_initMem (enc x)) (by omega)
  let S_free : Set ℕ := {a | (enc x).length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
  let h₂ : Heap := Heap.restrict S_free (fun _ => 0)
  have hd₁₂ : h₁.Disjoint h₂ := by
    intro a
    by_cases ha : a < (enc x).length
    · right; simp [h₂, Heap.restrict, S_free]; omega
    · left
      by_contra hne
      have hmem := Assn.list_dom hl₁ (b := a) hne
      omega
  have hokO₁ : h₁.AddrOkO O.isPriv w := by
    intro a v ha
    have hmem := Assn.list_dom hl₁ (b := a) (by simp [ha])
    exact ⟨hok₁ a v ha, hpriv_in a (by omega)⟩
  have hokO₂ : h₂.AddrOkO O.isPriv w := by
    intro a v ha
    by_cases hS : a ∈ S_free
    · exact ⟨hS.2.1, hS.2.2⟩
    · simp [h₂, Heap.restrict, hS] at ha
  have hin₂ : h₂.In (initMem (enc x)) :=
    Heap.in_restrict.mpr fun a ha => zeroFrom_initMem (enc x) a ha.1
  have hcells : Assn.cells S_free (fun _ => 0) h₂ 0 := ⟨rfl, rfl⟩
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := by
    intro a; simp only [initMem]
    rcases Nat.lt_or_ge a (enc x).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length] ∧ ds₀ = ds₀⌝ *
      (entryOSpecNoCostFor O w enc Valid Good).pre x [(enc x).length] ds₀) (h₁.union h₂) 0 := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, ?_⟩
    simp only [entryOSpecNoCostFor]
    exact Assn.pure_mul_apply.mpr ⟨⟨trivial, hvalid⟩, Assn.mul_intro hd₁₂ hl₁ hcells⟩
  refine le_trans (measure_mono ?_)
    (htail (h₁.union h₂) hpre ((Heap.in_union hd₁₂).mpr ⟨hin₁, hin₂⟩)
      (Heap.addrOkO_union.mpr ⟨hokO₁, hokO₂⟩) hmem)
  intro ω hnot
  show ENNReal.ofReal B ≤
    costOfO O w p body
      (fun o _ ds' => (entryOSpecNoCostFor O w enc Valid Good).post x [(enc x).length] ds₀ o.value ds')
      (startState [(enc x).length] (initMem (enc x)) 0) ds₀ Heap.empty ω
  by_contra hlt
  push Not at hlt
  apply hnot
  have hfin : costOfO O w p body _ _ ds₀ Heap.empty ω ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
  obtain ⟨k, hk⟩ := costOfO_lt_top_iff.mp (lt_top_iff_ne_top.mpr hfin)
  have hk_le : k ≤ T := by
    have hlt_T1 : (k : ENNReal) < ((T + 1 : ℕ) : ENNReal) := by
      rw [← costOfO_eq_nat_iff.mpr hk]
      exact lt_of_lt_of_le hlt (by rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hBT)
    have hk_lt : k < T + 1 := by exact_mod_cast hlt_T1
    omega
  obtain ⟨o, st', ds', h', hrun, hq, _, hin', hok'⟩ := hk
  obtain ⟨h_out, h_gc, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out :=
    Assn.listAt_of_list hlo ((Heap.in_union hd).mp (by simpa [Heap.union_empty] using hin')).1
  have hok_out : h_out.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp hok').1
  refine ⟨out, ds', argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsToO_iff_exists_runsO.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      (runsO_call_proc_iff hO0).mpr ⟨[(enc x).length], body, o, st', k,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp only [Function.update_self, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      intro i hi
      rw [hv] at hi
      obtain ⟨g₁, g₂, _, _, _, rfl, -, ⟨rfl, -⟩, -⟩ := Assn.list_le_pointsTo hi h_out c₁ hlo
      have hok_g₁ := (Heap.addrOkO_union.mp hok_out).1
      simpa using (hok_g₁ (0 + i) out[i] (by simp [Heap.single])).2
    · simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi₁ _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using (hat i hi₁).symm
  · simp only [argsSize, Expr.size]; omega

private theorem one_sub_le_of_fail_runsToO {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {input : List ℕ} {ds₀ : σ} {P : List ℕ → σ → ℕ → Prop} {δ : ENNReal}
    (hfail : coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧ P out ds' cost} ≤ δ) :
    1 - δ ≤ coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧ P out ds' cost} := by
  let S : Set (ℕ → Bool) :=
    {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧ P out ds' cost}
  have hmS : MeasurableSet S := measurableSet_runsToO O w p ds₀ input P
  have hprob : coins S + coins Sᶜ = 1 := by
    rw [measure_add_measure_compl hmS, measure_univ]
  have hsub : 1 - coins Sᶜ = coins S :=
    ENNReal.sub_eq_of_eq_add_rev (measure_ne_top _ _) (by rw [add_comm, hprob])
  rw [← hsub]
  exact tsub_le_tsub_left hfail 1

/-! ### Oracle entry bridges (`RunsToO`) -/

/-- Failure-probability form for `OMeetsP` on `entryOSpecFor`. -/
theorem fail_runsToO_of_omeetsP_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {T : α → ℕ}
    {Good : α → σ → List ℕ → σ → Prop} {δ : α → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsP O w p 0 (entryOSpecFor O w enc Valid T Good) δ)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T x + 2} ≤ δ x [(enc x).length] ds₀ := by
  unfold OMeetsP at hp
  rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  obtain ⟨h₁, hl₁, hin₁, hok₁⟩ :=
    Assn.exists_list_of_listAt (w := w) (listAt_initMem (enc x)) (by simp; omega)
  let S_free : Set ℕ := {a | (enc x).length ≤ a ∧ a < 2 ^ w ∧ O.isPriv a = false}
  let h₂ : Heap := Heap.restrict S_free (fun _ => 0)
  have hd₁₂ : h₁.Disjoint h₂ := by
    intro a
    by_cases ha : a < (enc x).length
    · right; simp [h₂, Heap.restrict, S_free]; omega
    · left
      by_contra hne
      have hmem := Assn.list_dom hl₁ (b := a) hne
      omega
  have hokO₁ : h₁.AddrOkO O.isPriv w := by
    intro a v ha
    have hmem := Assn.list_dom hl₁ (b := a) (by simp [ha])
    exact ⟨hok₁ a v ha, hpriv_in a (by omega)⟩
  have hokO₂ : h₂.AddrOkO O.isPriv w := by
    intro a v ha
    by_cases hS : a ∈ S_free
    · exact ⟨hS.2.1, hS.2.2⟩
    · simp [h₂, Heap.restrict, hS] at ha
  have hin₂ : h₂.In (initMem (enc x)) :=
    Heap.in_restrict.mpr fun a ha => zeroFrom_initMem (enc x) a ha.1
  have hcells : Assn.cells S_free (fun _ => 0) h₂ 0 := ⟨rfl, rfl⟩
  have hmem : ∀ a, initMem (enc x) a < 2 ^ w := by
    intro a; simp only [initMem]
    rcases Nat.lt_or_ge a (enc x).length with ha | ha
    · rw [List.getD_eq_getElem _ _ ha]; exact hwords _ (List.getElem_mem ha)
    · rw [List.getD_eq_default _ _ ha]; exact Nat.two_pow_pos w
  have hpre : (⌜argRegs [(enc x).length] = argRegs [(enc x).length] ∧ ds₀ = ds₀⌝ *
      (entryOSpecFor O w enc Valid T Good).pre x [(enc x).length] ds₀) (h₁.union h₂) (T x) := by
    refine Assn.pure_mul_apply.mpr ⟨⟨rfl, rfl⟩, Assn.pure_credits_apply.mpr ⟨⟨rfl, hvalid⟩, ?_⟩⟩
    rw [sub_self]
    exact Assn.mul_intro hd₁₂ hl₁ hcells
  refine le_trans (measure_mono ?_)
    ((ht x [(enc x).length] ds₀).runs
      (fun _ _ _ => Assn.noDebt_iSup fun _ => (Assn.noDebt_pure _).mul (Assn.noDebt_list _ _))
      (st := startState [(enc x).length] (initMem (enc x)) 0) hpre
      ((Heap.in_union hd₁₂).mpr ⟨hin₁, hin₂⟩) (Heap.addrOkO_union.mpr ⟨hokO₁, hokO₂⟩)
      (wordsOk_startState (by simpa using hlen) hmem))
  intro ω hω hend
  apply hω
  obtain ⟨o, st', ds', k, h', hrun, ⟨c', hq⟩, hin', hok', -, -, -, hk⟩ := hend
  obtain ⟨h_out, h_gc, c₁, c₂, hd, rfl, -, hpost, -⟩ := hq
  obtain ⟨out, hout⟩ := (Assn.iSup_apply _ _ _).mp hpost
  obtain ⟨⟨hv, hgood⟩, hlo⟩ := Assn.pure_mul_apply.mp hout
  have hat : ListAt st'.mem 0 out := Assn.listAt_of_list hlo ((Heap.in_union hd).mp hin').1
  have hok_out : h_out.AddrOkO O.isPriv w := (Heap.addrOkO_union.mp hok').1
  refine ⟨out, ds', argsSize [.const (enc x).length] + k + 1, ?_, hgood, ?_⟩
  · refine runsToO_iff_exists_runsO.mpr ⟨.normal,
      { st' with regs := Function.update (fun _ => 0) 0 o.value },
      (runsO_call_proc_iff hO0).mpr ⟨[(enc x).length], body, o, st', k,
        by simp [WordRAM.evalArgsOut, Expr.evalOut, hlen], hproc, hrun, rfl, rfl, rfl⟩, ?_, ?_⟩
    · simp only [Function.update_self, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      intro i hi
      rw [hv] at hi
      obtain ⟨g₁, g₂, _, _, _, rfl, -, ⟨rfl, -⟩, -⟩ :=
        Assn.list_le_pointsTo hi h_out c₁ hlo
      have hok_g₁ := (Heap.addrOkO_union.mp hok_out).1
      simpa using (Heap.addrOkO_single.mp hok_g₁).2
    · simp only [Function.update_self]
      refine List.ext_getElem (by simp [hv]) fun i hi _ => ?_
      simp only [List.getElem_map, List.getElem_range]
      simpa using (hat i hi).symm
  · simp only [argsSize, Expr.size]; omega

/-- **Valid-input oracle entry theorem for `OMeetsP`** (positive form). -/
theorem one_sub_le_runsToO_of_omeetsP_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {T : α → ℕ}
    {Good : α → σ → List ℕ → σ → Prop} {δ : α → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsP O w p 0 (entryOSpecFor O w enc Valid T Good) δ)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false) :
    1 - δ x [(enc x).length] ds₀ ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
        Good x ds₀ out ds' ∧ cost ≤ T x + 2} :=
  one_sub_le_of_fail_runsToO
    (fail_runsToO_of_omeetsP_entryFor hO0 hp ds₀ hvalid hlen hwords hpriv_in)

/-- Positive-form bridge from `OMeetsP` on `entryOSpec` to `1 - δ ≤ coins {RunsToO ...}`. -/
theorem one_sub_le_runsToO_of_omeetsP_entry {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {T : List ℕ → ℕ} {Good : List ℕ → σ → List ℕ → σ → Prop}
    {δ : List ℕ → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsP O w p 0 (entryOSpec O w T Good) δ) {input : List ℕ}
    (hlen : input.length < 2 ^ w) (hwords : ∀ x ∈ input, x < 2 ^ w)
    (hpriv_in : ∀ a < input.length, O.isPriv a = false) (ds₀ : σ) :
    1 - δ input [input.length] ds₀ ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
        Good input ds₀ out ds' ∧ cost ≤ T input + 2} :=
  one_sub_le_of_fail_runsToO (runsToO_of_omeetsP_entry hO0 hp hlen hwords hpriv_in ds₀)

/-- Failure-probability form for `OMeetsE` on `entryOSpecNoCostFor`. -/
theorem fail_runsToO_of_omeetsE_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {E : α → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsE O w p 0 (entryOSpecNoCostFor O w enc Valid Good) E)
    (T : ℕ) {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T + 2} ≤ E x [(enc x).length] ds₀ / ((T + 1 : ℕ) : ENNReal) := by
  unfold OMeetsE at hp; rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  refine fail_le_of_costOfO_entryFor hO0 hproc ds₀ hvalid hlen hwords hpriv_in
    (B := (T + 1 : ℕ)) le_rfl fun h hpre hin hok hmem => ?_
  have hne0 : ((T + 1 : ℕ) : ENNReal) ≠ 0 := by simp
  have hnetop : ((T + 1 : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.ofReal_natCast]
  calc coins {ω | ((T + 1 : ℕ) : ENNReal) ≤ costOfO O w p body _ _ ds₀ Heap.empty ω}
      ≤ (∫⁻ ω, costOfO O w p body _ _ ds₀ Heap.empty ω ∂coins) / ((T + 1 : ℕ) : ENNReal) :=
        coins_ge_le_div_lintegral (measurable_costOfO O w p body _ _ ds₀ Heap.empty) hne0 hnetop
    _ ≤ E x [(enc x).length] ds₀ / ((T + 1 : ℕ) : ENNReal) := by
        gcongr
        exact ht x [(enc x).length] ds₀ (startState [(enc x).length] (initMem (enc x)) 0) ds₀
          h Heap.empty 0 le_rfl hpre (Heap.disjoint_empty_right h)
          (by simpa [Heap.union_empty, startState] using hin) hok
          (wordsOk_startState (by simpa using hlen) hmem)

/-- **Valid-input oracle entry theorem for `OMeetsE`** (via Markov's inequality). -/
theorem runsToO_of_omeetsE_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {E : α → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsE O w p 0 (entryOSpecNoCostFor O w enc Valid Good) E)
    (T : ℕ) {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false) :
    1 - E x [(enc x).length] ds₀ / ((T + 1 : ℕ) : ENNReal) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
        Good x ds₀ out ds' ∧ cost ≤ T + 2} :=
  one_sub_le_of_fail_runsToO
    (fail_runsToO_of_omeetsE_entryFor hO0 hp T ds₀ hvalid hlen hwords hpriv_in)

/-- **Oracle entry theorem for `OMeetsE`** on raw inputs (`entryOSpecNoCost`). -/
theorem runsToO_of_omeetsE_entry {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {Good : List ℕ → σ → List ℕ → σ → Prop} {E : List ℕ → List ℕ → σ → ENNReal}
    (hO0 : O.call 0 = none) (hp : OMeetsE O w p 0 (entryOSpecNoCost O w Good) E) (T : ℕ)
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, O.isPriv a = false) (ds₀ : σ) :
    1 - E input [input.length] ds₀ / ((T + 1 : ℕ) : ENNReal) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
        Good input ds₀ out ds' ∧ cost ≤ T + 2} := by
  have hp' : OMeetsE O w p 0 (entryOSpecNoCostFor O w id (fun _ _ => True) Good) E :=
    hp.conseq (fun x args _ h c H => by
      obtain ⟨⟨hargs, _⟩, hrest⟩ := Assn.pure_mul_apply.mp H
      exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨hargs, hrest⟩))
      (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl)
  exact runsToO_of_omeetsE_entryFor hO0 hp' T ds₀ trivial hlen hwords hpriv_in

/-- Failure-probability form for `OMeetsTail` on `entryOSpecNoCostFor`. -/
theorem fail_runsToO_of_omeetsTail_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {a b : α → List ℕ → σ → ℝ}
    (hO0 : O.call 0 = none) (hp : OMeetsTail O w p 0 (entryOSpecNoCostFor O w enc Valid Good) a b)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * a x [(enc x).length] ds₀ ≤ (T + 1 : ℕ)) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T + 2} ≤
      ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] ds₀)) := by
  unfold OMeetsTail at hp; rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  refine fail_le_of_costOfO_entryFor hO0 hproc ds₀ hvalid hlen hwords hpriv_in hT
    fun h hpre hin hok hmem => ?_
  exact ht x [(enc x).length] ds₀ (startState [(enc x).length] (initMem (enc x)) 0) ds₀
    h Heap.empty 0 le_rfl hpre (Heap.disjoint_empty_right h)
    (by simpa [Heap.union_empty, startState] using hin) hok
    (wordsOk_startState (by simpa using hlen) hmem) δ hδ

/-- **Valid-input oracle entry theorem for `OMeetsTail`**. -/
theorem runsToO_of_omeetsTail_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ} {p : Program}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {a b : α → List ℕ → σ → ℝ}
    (hO0 : O.call 0 = none) (hp : OMeetsTail O w p 0 (entryOSpecNoCostFor O w enc Valid Good) a b)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * a x [(enc x).length] ds₀ ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] ds₀)) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
        Good x ds₀ out ds' ∧ cost ≤ T + 2} :=
  one_sub_le_of_fail_runsToO
    (fail_runsToO_of_omeetsTail_entryFor hO0 hp ds₀ hvalid hlen hwords hpriv_in hδ hT)

/-- **Oracle entry theorem for `OMeetsTail`** on raw inputs (`entryOSpecNoCost`). -/
theorem runsToO_of_omeetsTail_entry {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {Good : List ℕ → σ → List ℕ → σ → Prop} {a b : List ℕ → List ℕ → σ → ℝ}
    (hO0 : O.call 0 = none) (hp : OMeetsTail O w p 0 (entryOSpecNoCost O w Good) a b)
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, O.isPriv a = false) (ds₀ : σ)
    {δ : ℝ} (hδ : 0 < δ) {T : ℕ} (hT : (1 + δ) * a input [input.length] ds₀ ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp (-δ * b input [input.length] ds₀)) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
        Good input ds₀ out ds' ∧ cost ≤ T + 2} := by
  have hp' : OMeetsTail O w p 0 (entryOSpecNoCostFor O w id (fun _ _ => True) Good) a b :=
    hp.conseq (fun x args _ h c H => by
      obtain ⟨⟨hargs, _⟩, hrest⟩ := Assn.pure_mul_apply.mp H
      exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨hargs, hrest⟩))
      (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  exact runsToO_of_omeetsTail_entryFor hO0 hp' ds₀ trivial hlen hwords hpriv_in hδ hT

/-- Failure-probability form for `OMeetsStages` on `entryOSpecNoCostFor`. -/
theorem fail_runsToO_of_omeetsStages_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {k : α → List ℕ → σ → ℕ}
    {a b : (x : α) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : α → List ℕ → σ → ℕ}
    (hO0 : O.call 0 = none)
    (hp : OMeetsStages O w p 0 (entryOSpecNoCostFor O w enc Valid Good) k a b D)
    {x : α} (ds₀ : σ) [NeZero (k x [(enc x).length] ds₀)]
    (ha : ∀ i, 0 < a x [(enc x).length] ds₀ i) (hb : ∀ i, 0 < b x [(enc x).length] ds₀ i)
    (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false)
    {t : ℝ} {T : ℕ}
    (hT : (∑ i, a x [(enc x).length] ds₀ i) + (D x [(enc x).length] ds₀ : ℝ) + t ≤ (T + 1 : ℕ)) :
    coins {ω | ¬ ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
      Good x ds₀ out ds' ∧ cost ≤ T + 2} ≤
      ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty
            fun i => b x [(enc x).length] ds₀ i / (2 * a x [(enc x).length] ds₀ i)) *
          (t - 2 * ∑ i, a x [(enc x).length] ds₀ i / b x [(enc x).length] ds₀ i))) := by
  unfold OMeetsStages at hp; rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  refine fail_le_of_costOfO_entryFor hO0 hproc ds₀ hvalid hlen hwords hpriv_in hT
    fun h hpre hin hok hmem => ?_
  exact (ht x [(enc x).length] ds₀).prop_10_3 ha hb le_rfl hpre (Heap.disjoint_empty_right h)
    (by simpa [Heap.union_empty, startState] using hin) hok
    (wordsOk_startState (by simpa using hlen) hmem) t

/-- **Valid-input oracle entry theorem for `OMeetsStages`** (Proposition 10.3 on procedure `0`). -/
theorem runsToO_of_omeetsStages_entryFor {σ : Type} {O : Oracle σ} {α : Type*} {w : ℕ}
    {p : Program} {enc : α → List ℕ} {Valid : α → σ → Prop} {Good : α → σ → List ℕ → σ → Prop}
    {k : α → List ℕ → σ → ℕ}
    {a b : (x : α) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : α → List ℕ → σ → ℕ}
    (hO0 : O.call 0 = none)
    (hp : OMeetsStages O w p 0 (entryOSpecNoCostFor O w enc Valid Good) k a b D)
    {x : α} (ds₀ : σ) [NeZero (k x [(enc x).length] ds₀)]
    (ha : ∀ i, 0 < a x [(enc x).length] ds₀ i) (hb : ∀ i, 0 < b x [(enc x).length] ds₀ i)
    (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, O.isPriv a = false)
    {t : ℝ} {T : ℕ}
    (hT : (∑ i, a x [(enc x).length] ds₀ i) + (D x [(enc x).length] ds₀ : ℝ) + t ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty
            fun i => b x [(enc x).length] ds₀ i / (2 * a x [(enc x).length] ds₀ i)) *
          (t - 2 * ∑ i, a x [(enc x).length] ds₀ i / b x [(enc x).length] ds₀ i))) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ (enc x) ω out ds' cost ∧
        Good x ds₀ out ds' ∧ cost ≤ T + 2} :=
  one_sub_le_of_fail_runsToO
    (fail_runsToO_of_omeetsStages_entryFor hO0 hp ds₀ ha hb hvalid hlen hwords hpriv_in hT)

/-- **Oracle entry theorem for `OMeetsStages`** on raw inputs (`entryOSpecNoCost`). -/
theorem runsToO_of_omeetsStages_entry {σ : Type} {O : Oracle σ} {w : ℕ} {p : Program}
    {Good : List ℕ → σ → List ℕ → σ → Prop} {k : List ℕ → List ℕ → σ → ℕ}
    {a b : (x : List ℕ) → (args : List ℕ) → (ds : σ) → Fin (k x args ds) → ℝ}
    {D : List ℕ → List ℕ → σ → ℕ}
    (hO0 : O.call 0 = none)
    (hp : OMeetsStages O w p 0 (entryOSpecNoCost O w Good) k a b D)
    {input : List ℕ} (ds₀ : σ) [NeZero (k input [input.length] ds₀)]
    (ha : ∀ i, 0 < a input [input.length] ds₀ i) (hb : ∀ i, 0 < b input [input.length] ds₀ i)
    (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, O.isPriv a = false)
    {t : ℝ} {T : ℕ}
    (hT : (∑ i, a input [input.length] ds₀ i) + (D input [input.length] ds₀ : ℝ) + t ≤ (T + 1 : ℕ)) :
    1 - ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty
            fun i => b input [input.length] ds₀ i / (2 * a input [input.length] ds₀ i)) *
          (t - 2 * ∑ i, a input [input.length] ds₀ i / b input [input.length] ds₀ i))) ≤
      coins {ω | ∃ out ds' cost, RunsToO O w p ds₀ input ω out ds' cost ∧
        Good input ds₀ out ds' ∧ cost ≤ T + 2} := by
  have hp' : OMeetsStages O w p 0 (entryOSpecNoCostFor O w (fun s => s) (fun _ _ => True) Good) k a b D := by
    unfold OMeetsStages at hp ⊢; rw [hO0] at hp ⊢
    obtain ⟨body, hproc, ht⟩ := hp
    refine ⟨body, hproc, fun x args ds => (ht x args ds).mono_pre fun ρ ds' h c H => ?_⟩
    obtain ⟨h1, h2⟩ := Assn.pure_mul_apply.mp H
    obtain ⟨⟨hargs, _⟩, hrest⟩ := Assn.pure_mul_apply.mp h2
    exact Assn.pure_mul_apply.mpr ⟨h1, Assn.pure_mul_apply.mpr ⟨hargs, hrest⟩⟩
  exact runsToO_of_omeetsStages_entryFor hO0 hp' ds₀ ha hb trivial hlen hwords hpriv_in hT

/-! ### `HashCond.combine` entry theorems for `OMeetsE`, `OMeetsTail`, and `OMeetsStages` -/

namespace HashCond

/-- **End-to-end `HashCond.combine` from `OMeetsP` on procedure `0`** (structured valid inputs
and valid initial dictionary state, with empty initial log `ds.2 = []` provided in `pre` and
`ops.length ≤ T_A x + 2` supplied to `hDict`). -/
theorem combine_omeetsP_entryFor {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop} {T_A : α → ℕ}
    {Good : α → List ℕ → Prop} {ValidOps : α → List (ℕ × List ℕ) → Prop}
    {δ_alg : α → List ℕ → σ × List (ℕ × List ℕ) → ENNReal}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsP (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = []) T_A
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops)) δ_alg)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A x + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (δ_alg x [(enc x).length] (ds₀, []) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hA := fail_runsToO_of_omeetsP_entryFor hO0 hp (ds₀, []) ⟨hvalid, rfl⟩ hlen hwords hpriv_in
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid⟩

/-- **End-to-end `HashCond.combine` from `OMeetsE` on procedure `0`** (structured valid inputs
and valid initial dictionary state, with empty initial log `ds.2 = []` provided in `pre`). -/
theorem combine_omeetsE_entryFor {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop}
    {Good : α → List ℕ → Prop} {ValidOps : α → List (ℕ × List ℕ) → Prop}
    {E : α → List ℕ → σ × List (ℕ × List ℕ) → ENNReal}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsE (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = [])
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops)) E)
    (T_A : ℕ) {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (E x [(enc x).length] (ds₀, []) / ((T_A + 1 : ℕ) : ENNReal) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hA := fail_runsToO_of_omeetsE_entryFor hO0 hp T_A (ds₀, []) ⟨hvalid, rfl⟩ hlen hwords hpriv_in
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid⟩

/-- **End-to-end `HashCond.combine` from `OMeetsTail` on procedure `0`** (structured valid inputs
and valid initial dictionary state, with empty initial log `ds.2 = []` provided in `pre`). -/
theorem combine_omeetsTail_entryFor {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop}
    {Good : α → List ℕ → Prop} {ValidOps : α → List (ℕ × List ℕ) → Prop}
    {a b : α → List ℕ → σ × List (ℕ × List ℕ) → ℝ}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsTail (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = [])
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops)) a b)
    {x : α} (ds₀ : σ) (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w)
    (hwords : ∀ v ∈ enc x, v < 2 ^ w) (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * a x [(enc x).length] (ds₀, []) ≤ (T_A + 1 : ℕ))
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] (ds₀, []))) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hA := fail_runsToO_of_omeetsTail_entryFor hO0 hp (ds₀, []) ⟨hvalid, rfl⟩ hlen hwords hpriv_in hδ hT
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid⟩

/-- **End-to-end `HashCond.combine` from `OMeetsStages` on procedure `0`** (structured valid inputs
and valid initial dictionary state, with empty initial log `ds.2 = []` provided in `pre`). -/
theorem combine_omeetsStages_entryFor {σ : Type} {α : Type*} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {enc : α → List ℕ} {Valid : α → σ → Prop}
    {Good : α → List ℕ → Prop} {ValidOps : α → List (ℕ × List ℕ) → Prop}
    {k : α → List ℕ → σ × List (ℕ × List ℕ) → ℕ}
    {a b : (x : α) → (args : List ℕ) → (ds : σ × List (ℕ × List ℕ)) → Fin (k x args ds) → ℝ}
    {D : α → List ℕ → σ × List (ℕ × List ℕ) → ℕ}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsStages (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M).withLog w enc
        (fun x ds => Valid x ds.1 ∧ ds.2 = [])
        (fun x _ out (_, ops) => Good x out ∧ ValidOps x ops)) k a b D)
    {x : α} (ds₀ : σ) [NeZero (k x [(enc x).length] (ds₀, []))]
    (ha : ∀ i, 0 < a x [(enc x).length] (ds₀, []) i)
    (hb : ∀ i, 0 < b x [(enc x).length] (ds₀, []) i)
    (hvalid : Valid x ds₀) (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    {t : ℝ} {T_A : ℕ}
    (hT : (∑ i, a x [(enc x).length] (ds₀, []) i) +
      (D x [(enc x).length] (ds₀, []) : ℝ) + t ≤ (T_A + 1 : ℕ))
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps x ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem (enc x)) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (ENNReal.ofReal (Real.exp
        (-(Finset.univ.inf' Finset.univ_nonempty
            fun i => b x [(enc x).length] (ds₀, []) i / (2 * a x [(enc x).length] (ds₀, []) i)) *
          (t - 2 * ∑ i, a x [(enc x).length] (ds₀, []) i / b x [(enc x).length] (ds₀, []) i))) +
        δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hA := fail_runsToO_of_omeetsStages_entryFor hO0 hp (ds₀, []) ha hb ⟨hvalid, rfl⟩ hlen hwords hpriv_in hT
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid⟩

/-- **End-to-end `HashCond.combine` from `OMeetsTail` on procedure `0`** (raw inputs). -/
theorem combine_omeetsTail_entry {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ}
    {Good : List ℕ → List ℕ → Prop} {ValidOps : List ℕ → List (ℕ × List ℕ) → Prop}
    {a b : List ℕ → List ℕ → σ × List (ℕ × List ℕ) → ℝ}
    (hhash0 : isHash 0 = false)
    (hp : OMeetsTail (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCost (Oracle.ofModel isHash isPriv M).withLog w
        (fun input (_, ops₀) out (_, ops) => Good input out ∧ (ops₀ = [] → ValidOps input ops))) a b)
    {input : List ℕ} (hlen : input.length < 2 ^ w) (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false) (ds₀ : σ)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * a input [input.length] (ds₀, []) ≤ (T_A + 1 : ℕ))
    {T_H : ℕ} {δ_dict : ENNReal}
    (hDict : ∀ ops, ValidOps input ops → ops.length ≤ T_A + 2 →
        coins {ωH | ¬ ∃ memH' posH' cH,
          ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
            cH ≤ T_H} ≤ δ_dict) :
    1 - (ENNReal.ofReal (Real.exp (-δ * b input [input.length] (ds₀, []))) + δ_dict) ≤
      coins {ω | ∃ out cost, RunsTo w p input ω out cost ∧ Good input out ∧
        cost ≤ (T_A + 2) + T_H} := by
  have hO0 : (Oracle.ofModel isHash isPriv M).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  have hp' : OMeetsTail (Oracle.ofModel isHash isPriv M).withLog w p 0
      (entryOSpecNoCostFor (Oracle.ofModel isHash isPriv M).withLog w id (fun _ _ => True)
        (fun input (_, ops₀) out (_, ops) => Good input out ∧ (ops₀ = [] → ValidOps input ops))) a b :=
    hp.conseq (fun x args _ h c H => by
      obtain ⟨⟨hargs, _⟩, hrest⟩ := Assn.pure_mul_apply.mp H
      exact Assn.le_mul_gc _ h c (Assn.pure_mul_apply.mpr ⟨hargs, hrest⟩))
      (fun _ _ _ _ _ => Assn.le_mul_gc _) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
  have hA := fail_runsToO_of_omeetsTail_entryFor hO0 hp' (ds₀, []) trivial hlen hwords hpriv_in hδ hT
  refine combine_runsToO (isHash := isHash) (isPriv := isPriv) (M := M) ?_ hDict
  refine le_trans (measure_mono ?_) hA
  intro ωA hnot ⟨out, ⟨ds', ops⟩, costA, hrun, ⟨hGood, hValid⟩, hcost⟩
  exact hnot ⟨out, ds', ops, costA, hrun, hGood, hcost, hValid rfl⟩

end HashCond

/-! ### Memory-free private-region transfer for `MeetsE` and `MeetsTail` -/

/-- Any memory-free `MeetsE` procedure automatically lifts to `OMeetsE (Oracle.priv isPriv)` for
every private region `isPriv : ℕ → Bool`. -/
theorem MeetsE.toOracle_priv_of_noMem {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {E : α → List ℕ → ENNReal} (hS : MeetsE w p f S E) (hnm : NoMemReachable p f)
    (isPriv : ℕ → Bool) :
    OMeetsE (Oracle.priv isPriv) w p f (S.toOSpec Unit) (fun x args _ => E x args) := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine OMeetsE.of_body rfl hproc fun x args ⟨⟩ st ⟨⟩ h hf c hc hP hd hin hok hw => ?_
  obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
  let g := privGuardHeap isPriv hf st.mem
  have hdg_h : h.Disjoint g := disjoint_privGuardHeap_of_addrOkO hok
  have hdg_f : hf.Disjoint g := hf_disjoint_privGuardHeap isPriv hf st.mem
  have hd' : h.Disjoint (hf.union g) := Heap.disjoint_union_right.mpr ⟨hd, hdg_h⟩
  have hin' : (h.union (hf.union g)).In st.mem := by
    rw [← Heap.union_assoc]
    exact (Heap.in_union (Heap.disjoint_union_left.mpr ⟨hdg_h, hdg_f⟩)).mpr
      ⟨hin, privGuardHeap_in isPriv hf st.mem⟩
  have hle := ht x args st h (hf.union g) c hc
    (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd' hin' hok.addrOk hw
  have hnm_body : NoMemStmt body := hnm f .refl body hproc
  have hall_body : body.AllCalls p fun g => (Oracle.priv isPriv).call g = none :=
    fun _ _ _ _ => rfl
  have hreach_body : ∀ k, body.DirectCalls k → NoMemReachable p k :=
    fun k hk m hm => hnm m ((Program.Reaches.step .refl hproc hk).trans hm)
  refine le_trans (lintegral_mono fun ω => ?_) hle
  by_cases hfin : ∃ k, EndsAt w p ω body (fun o _ => S.post x args o.value) st (hf.union g) k
  · obtain ⟨k, o, st', h', hr, hq, hd₁, hin₁, hok₁⟩ := hfin
    have hrO : RunsO (Oracle.priv isPriv) w p ω body st () o st' () k :=
      (runsO_iff_runs_of_noMem hnm_body hall_body hreach_body).mpr ⟨rfl, hr⟩
    have hokO : h'.AddrOkO isPriv w := addrOkO_of_disjoint_privGuardHeap hok₁ hd₁
    have hd_hf : h'.Disjoint hf := (Heap.disjoint_union_right.mp hd₁).1
    have hin_hf : (h'.union hf).In st'.mem := by
      have hdisj_all : (h'.union hf).Disjoint g :=
        Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_right.mp hd₁).2, hdg_f⟩
      rw [← Heap.union_assoc] at hin₁
      exact ((Heap.in_union hdisj_all).mp hin₁).1
    have hendO : OEndsAt (Oracle.priv isPriv) w p ω body
        (fun o _ ds' => (S.toOSpec Unit).post x args () o.value ds') st () hf k := by
      refine ⟨o, st', (), h', hrO, ?_, hd_hf, hin_hf, hokO⟩
      exact Assn.mul_le_mul_of_le
        (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq
    rw [costOfO_eq_nat_iff.mpr hendO,
      costOf_eq_nat_iff.mpr ⟨o, st', h', hr, hq, hd₁, hin₁, hok₁⟩]
  · rw [costOf_eq_top_iff.mpr hfin]; exact le_top

/-- Any memory-free `MeetsTail` procedure automatically lifts to `OMeetsTail (Oracle.priv isPriv)`
for every private region `isPriv : ℕ → Bool`. -/
theorem MeetsTail.toOracle_priv_of_noMem {α : Type*} {w : ℕ} {p : Program} {f : ℕ} {S : Spec α}
    {a b : α → List ℕ → ℝ} (hS : MeetsTail w p f S a b) (hnm : NoMemReachable p f)
    (isPriv : ℕ → Bool) :
    OMeetsTail (Oracle.priv isPriv) w p f (S.toOSpec Unit)
      (fun x args _ => a x args) (fun x args _ => b x args) := by
  obtain ⟨body, hproc, ht⟩ := hS
  refine OMeetsTail.of_body rfl hproc fun x args ⟨⟩ st ⟨⟩ h hf c hc hP hd hin hok hw δ hδ => ?_
  obtain ⟨⟨hρ, _⟩, hpre⟩ := Assn.pure_mul_apply.mp hP
  let g := privGuardHeap isPriv hf st.mem
  have hdg_h : h.Disjoint g := disjoint_privGuardHeap_of_addrOkO hok
  have hdg_f : hf.Disjoint g := hf_disjoint_privGuardHeap isPriv hf st.mem
  have hd' : h.Disjoint (hf.union g) := Heap.disjoint_union_right.mpr ⟨hd, hdg_h⟩
  have hin' : (h.union (hf.union g)).In st.mem := by
    rw [← Heap.union_assoc]
    exact (Heap.in_union (Heap.disjoint_union_left.mpr ⟨hdg_h, hdg_f⟩)).mpr
      ⟨hin, privGuardHeap_in isPriv hf st.mem⟩
  have hle := ht x args st h (hf.union g) c hc
    (Assn.pure_mul_apply.mpr ⟨hρ, hpre⟩) hd' hin' hok.addrOk hw δ hδ
  have hnm_body : NoMemStmt body := hnm f .refl body hproc
  have hall_body : body.AllCalls p fun g => (Oracle.priv isPriv).call g = none :=
    fun _ _ _ _ => rfl
  have hreach_body : ∀ k, body.DirectCalls k → NoMemReachable p k :=
    fun k hk m hm => hnm m ((Program.Reaches.step .refl hproc hk).trans hm)
  refine le_trans (measure_mono fun ω hω => ?_) hle
  rw [Set.mem_ofPred_eq] at hω ⊢
  refine le_trans hω ?_
  by_cases hfin : ∃ k, EndsAt w p ω body (fun o _ => S.post x args o.value) st (hf.union g) k
  · obtain ⟨k, o, st', h', hr, hq, hd₁, hin₁, hok₁⟩ := hfin
    have hrO : RunsO (Oracle.priv isPriv) w p ω body st () o st' () k :=
      (runsO_iff_runs_of_noMem hnm_body hall_body hreach_body).mpr ⟨rfl, hr⟩
    have hokO : h'.AddrOkO isPriv w := addrOkO_of_disjoint_privGuardHeap hok₁ hd₁
    have hd_hf : h'.Disjoint hf := (Heap.disjoint_union_right.mp hd₁).1
    have hin_hf : (h'.union hf).In st'.mem := by
      have hdisj_all : (h'.union hf).Disjoint g :=
        Heap.disjoint_union_left.mpr ⟨(Heap.disjoint_union_right.mp hd₁).2, hdg_f⟩
      rw [← Heap.union_assoc] at hin₁
      exact ((Heap.in_union hdisj_all).mp hin₁).1
    have hendO : OEndsAt (Oracle.priv isPriv) w p ω body
        (fun o _ ds' => (S.toOSpec Unit).post x args () o.value ds') st () hf k := by
      refine ⟨o, st', (), h', hrO, ?_, hd_hf, hin_hf, hokO⟩
      exact Assn.mul_le_mul_of_le
        (fun h₁ c₁ H => Assn.pure_mul_apply.mpr ⟨rfl, H⟩) le_rfl _ _ hq
    rw [costOfO_eq_nat_iff.mpr hendO,
      costOf_eq_nat_iff.mpr ⟨o, st', h', hr, hq, hd₁, hin₁, hok₁⟩]
  · rw [costOf_eq_top_iff.mpr hfin]; exact le_top

end Vizing
