module

public import Vizing.DictWrap.OneShotModel
public import Vizing.Prob.OracleLogLift
import Mathlib.Tactic

/-!
# One-session `hDict` bounds and `combine_omeetsP_of_accepts` bridges (`OneSession.lean`)

Provides the final assembly interface for the single-dictionary-per-run architecture (one
dictionary opened once by the main procedure, with call-checked accepted logs and one-session
time bounds):

* **Model-parametric multi-session bounds**: `rdict_multi_theorem_1_1_of_model`,
  `rdict_multi_corollary_C_1_of_model`, specialized to `Vizing.DS9.rdictModel w dp isPriv`
  (`rdict_multi_theorem_1_1`, `rdict_multi_corollary_C_1`).
* **One-session time bounds**:
  - `rdictTimeOneThm11 K_att n d T_A K`: `0` when `K = 0` (the `m = 0` empty-log case), and
    `≤ K_att * (8 * (T_A + 2) + (8 * d * (⌊log₂ (max n 2)⌋ + 1) + 28) * K) = O(T_A + K + (d log n + 1) K)`
    for `K > 0`.
  - `rdictTimeOneCorC1 K_att C_fail d T_A K`: `0` when `K = 0`, and
    `≤ K_att * (8 * (T_A + 2) + (8 * d * (⌊log₂ N₀⌋ + 2) + 28) * K) = O(T_A + (d + 1) K)`
    for `K > 0` (with no `log n` factor, whenever `n ≤ 2 * K`, e.g. `n ≤ 2 * m` and `m ≤ K`).
* **One-session `hDict` bounds from `ModelAccepts`**: `rdict_once_theorem_1_1` and
  `rdict_once_corollary_C_1` prove the `hDict` premise of `HashCond.combine_omeetsP_of_accepts`
  directly from `ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds'` and
  `PrivCapLe isPriv rdictMemSize K` (handling both open and closed final states and `m = 0`).
* **Direct `HashCond.combine_omeets{P,Tail}_of_accepts` entry bridges**:
  `rdict_combine_omeetsP_theorem_1_1`, `rdict_combine_omeetsP_corollary_C_1`,
  `rdict_combine_omeetsTail_theorem_1_1`, `rdict_combine_omeetsTail_corollary_C_1`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9 MeasureTheory

namespace Vizing.DictWrap

/-! ### 1. One-session closed-form time bounds -/

/-- One-session dictionary time bound for Theorem 1.1 (`K_cap = K_max = K`):
`0` when `K = 0` (empty log for `m = 0`), and `O(T_A + K + (d log n + 1) K)` otherwise. -/
def rdictTimeOneThm11 (K_att n d T_A K : ℕ) : ℕ :=
  rdictTimeThm11 K_att n d T_A K K

/-- One-session dictionary time bound for Corollary C.1 (`K_cap = K_max = K`, `n ≤ 2 * K`):
`0` when `K = 0` (empty log for `m = 0`), and `O(T_A + (d + 1) K)` otherwise (no `log n`). -/
def rdictTimeOneCorC1 (K_att C_fail d T_A K : ℕ) : ℕ :=
  rdictTimeCorC1 K_att C_fail K d T_A K K

@[simp] theorem rdictTimeOneThm11_zero (K_att n d T_A : ℕ) :
    rdictTimeOneThm11 K_att n d T_A 0 = 0 := by
  simp [rdictTimeOneThm11, rdictTimeThm11]

@[simp] theorem rdictTimeOneCorC1_zero (K_att C_fail d T_A : ℕ) :
    rdictTimeOneCorC1 K_att C_fail d T_A 0 = 0 := by
  simp [rdictTimeOneCorC1, rdictTimeCorC1]

theorem rdictTimeOneThm11_le (K_att n d T_A K : ℕ) :
    rdictTimeOneThm11 K_att n d T_A K ≤
      K_att * (8 * (T_A + 2) + (8 * d * (Nat.log 2 (max n 2) + 1) + 28) * K) := by
  unfold rdictTimeOneThm11 rdictTimeThm11
  split_ifs
  · exact Nat.zero_le _
  · refine Nat.mul_le_mul_left _ ?_
    have h : 4 * K + (8 * d * (Nat.log 2 (max n 2) + 1) + 24) * K =
        (8 * d * (Nat.log 2 (max n 2) + 1) + 28) * K := by ring
    omega

theorem rdictTimeOneCorC1_le (K_att C_fail d T_A K : ℕ) :
    rdictTimeOneCorC1 K_att C_fail d T_A K ≤
      K_att * (8 * (T_A + 2) + (8 * d * (Nat.log 2 (corC1Thresh C_fail) + 2) + 28) * K) := by
  unfold rdictTimeOneCorC1 rdictTimeCorC1
  split_ifs
  · exact Nat.zero_le _
  · refine Nat.mul_le_mul_left _ ?_
    have h : 4 * K + 8 * d * K + (8 * d * (Nat.log 2 (corC1Thresh C_fail) + 1) + 24) * K =
        (8 * d * (Nat.log 2 (corC1Thresh C_fail) + 2) + 28) * K := by ring
    omega

/-! ### 2. Model-parametric and `Vizing.DS9.rdictModel` bounds -/

/-- Multi-session Theorem 1.1 `hDict` bound for any call-checking `DictModel DictState` agreeing
with `rdictPlainModel` on caller keys. -/
theorem rdict_multi_theorem_1_1_of_model {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {M : DictModel Vizing.DS9.DictState}
    (hAgree : CallerAgreeModel w dp M)
    {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.DS9.DictState)
    {n d T_A K_cap K_max : ℕ} :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops →
      (∃ ds', ModelAccepts M ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops hValid ⟨ds', hAcc⟩ hlen
  refine le_trans (measure_mono ?_)
    (rdict_plain_multi_theorem_1_1 R H56 hwords hpriv_in (dictCallerState ds₀) ops hValid hlen)
  intro ωH hnot ⟨memH', posH', cH, hex, hcH⟩
  exact hnot ⟨memH', posH', cH, execDictSeq_transfer_of_callerAgree hAgree rfl hex hAcc, hcH⟩

/-- Multi-session Corollary C.1 `hDict` bound for any call-checking `DictModel DictState` agreeing
with `rdictPlainModel` on caller keys (under `n ≤ 2 * m`). -/
theorem rdict_multi_corollary_C_1_of_model {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {M : DictModel Vizing.DS9.DictState}
    (hAgree : CallerAgreeModel w dp M)
    {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.DS9.DictState)
    {n m d T_A K_cap K_max : ℕ} (hnm : n ≤ 2 * m) :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops →
      (∃ ds', ModelAccepts M ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv M ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops hValid ⟨ds', hAcc⟩ hlen
  refine le_trans (measure_mono ?_)
    (rdict_plain_multi_corollary_C_1 R H56 hwords hpriv_in (dictCallerState ds₀) hnm ops hValid hlen)
  intro ωH hnot ⟨memH', posH', cH, hex, hcH⟩
  exact hnot ⟨memH', posH', cH, execDictSeq_transfer_of_callerAgree hAgree rfl hex hAcc, hcH⟩

/-- **Theorem 1.1 `hDict` bound for `Vizing.DS9.rdictModel w dp isPriv`**. -/
theorem rdict_multi_theorem_1_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.DS9.DictState)
    {n d T_A K_cap K_max : ℕ} :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops →
      (∃ ds', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeThm11 (rdictAttemptCostK R.B) n d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 :=
  rdict_multi_theorem_1_1_of_model R H56 (callerAgreeModel_rdictModel R.hDistinct isPriv)
    hwords hpriv_in ds₀

/-- **Corollary C.1 `hDict` bound for `Vizing.DS9.rdictModel w dp isPriv`** (`n ≤ 2 * m`). -/
theorem rdict_multi_corollary_C_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    {isPriv : ℕ → Bool} {input : List ℕ}
    (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    (ds₀ : Vizing.DS9.DictState)
    {n m d T_A K_cap K_max : ℕ} (hnm : n ≤ 2 * m) :
    ∀ ops, RDictValidOps w H56.C_fail dp isPriv K_cap K_max ops →
      (∃ ds', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictModel w dp isPriv) ωH ds₀ ops (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeCorC1 (rdictAttemptCostK R.B) H56.C_fail m d T_A K_cap K_max} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 :=
  rdict_multi_corollary_C_1_of_model R H56 (callerAgreeModel_rdictModel R.hDistinct isPriv)
    hwords hpriv_in ds₀ hnm

/-! ### 3. One-session `hDict` bounds directly from `ModelAccepts (rdictModelOnce ...)` -/

/-- **One-session Theorem 1.1 `hDict` bound**: from `ModelAccepts (rdictModelOnce w dp isPriv)`
starting at a closed state (`ds₀ (3, 0) = none`) and `PrivCapLe isPriv rdictMemSize K`, executes
`ops` within `rdictTimeOneThm11 (rdictAttemptCostK R.B) n d T_A K` (`= 0` when `K = 0`, and
`O(T_A + K + (d log n + 1) K)` for `K > 0`) with failure probability at most
`((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_once_theorem_1_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {n d T_A : ℕ} :
    ∀ ops, (∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictModelOnce w dp isPriv) ωH ds₀ ops
          (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeOneThm11 (rdictAttemptCostK R.B) n d T_A K} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops ⟨ds', hAcc⟩ hlen
  have hValid :=
    modelAccepts_rdictModelOnce_validOps R.hDistinct hmem hcb hkb hKmin hPrivCap hclosed hAcc
  exact rdict_multi_theorem_1_1_of_model R H56 (callerAgreeModel_rdictModelOnce R.hDistinct isPriv)
    hwords hpriv_in ds₀ ops hValid ⟨ds', hAcc⟩ hlen

/-- **One-session Corollary C.1 `hDict` bound**: from `ModelAccepts (rdictModelOnce w dp isPriv)`
starting at a closed state (`ds₀ (3, 0) = none`), `PrivCapLe isPriv rdictMemSize K`, and `n ≤ 2 * K`
(which follows from `n ≤ 2 * m` and `m ≤ K`, or `m = n = K = 0`), executes `ops` within
`rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d T_A K` (`= 0` when `K = 0`, and
`O(T_A + (d + 1) K)` for `K > 0`, with no `log n` factor) with failure probability at most
`((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_once_corollary_C_1 {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {input : List ℕ} (hwords : ∀ v ∈ input, v < 2 ^ w)
    (hpriv_in : ∀ a < input.length, isPriv a = false)
    {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {n d T_A : ℕ} (hnK : n ≤ 2 * K) :
    ∀ ops, (∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds') →
      ops.length ≤ T_A + 2 →
      coins {ωH | ¬ ∃ memH' posH' cH,
        ExecDictSeq w p isPriv (rdictModelOnce w dp isPriv) ωH ds₀ ops
          (initMem input) 0 memH' posH' cH ∧
          cH ≤ rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d T_A K} ≤
        ((max n 2 : ENNReal)⁻¹ ^ d) / 2 := by
  rintro ops ⟨ds', hAcc⟩ hlen
  have hValid :=
    modelAccepts_rdictModelOnce_validOps R.hDistinct hmem hcb hkb hKmin hPrivCap hclosed hAcc
  exact rdict_multi_corollary_C_1_of_model R H56 (callerAgreeModel_rdictModelOnce R.hDistinct isPriv)
    hwords hpriv_in ds₀ hnK ops hValid ⟨ds', hAcc⟩ hlen

/-! ### 4. End-to-end `HashCond.combine_omeets{P,Tail}_of_accepts` assembly bridges -/

/-- **End-to-end Theorem 1.1 assembly bridge (`combine_omeetsP_of_accepts`)**:
takes an unlogged `OMeetsP` entry judgment under `rdictOracleOnce w dp isPriv` (which accepts any
single-session run, open or closed, or an empty run for `m = 0`), and produces an unconditional
single-tape `RunsTo` bound on the real WordRAM program `p` with cost
`(T_A x + 2) + rdictTimeOneThm11 (rdictAttemptCostK R.B) n d (T_A x) K` and dictionary failure
probability at most `((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_combine_omeetsP_theorem_1_1 {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeetsP (rdictOracleOnce w dp isPriv) w p 0
      (entryOSpecFor (rdictOracleOnce w dp isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (n d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneThm11 (rdictAttemptCostK R.B) n d (T_A x) K} :=
  HashCond.combine_omeetsP_of_accepts
    (ValidOps := fun _ ops => ∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds')
    hhash0 hp ds₀ hvalid hlen hwords hpriv_in hGood
    (fun _ ds' _ _ hAcc => ⟨ds', hAcc⟩)
    (rdict_once_theorem_1_1 R H56 hmem hcb hkb hKmin hPrivCap hwords hpriv_in hclosed)

/-- **End-to-end Corollary C.1 assembly bridge (`combine_omeetsP_of_accepts`)**:
takes an unlogged `OMeetsP` entry judgment under `rdictOracleOnce w dp isPriv` together with
`hnK : n ≤ 2 * K` (from `n ≤ 2 * m` and `m ≤ K`, or `m = n = K = 0`), and produces an unconditional
single-tape `RunsTo` bound on the real WordRAM program `p` with cost
`(T_A x + 2) + rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d (T_A x) K` (no `log n`
factor) and dictionary failure probability at most `((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_combine_omeetsP_corollary_C_1 {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeetsP (rdictOracleOnce w dp isPriv) w p 0
      (entryOSpecFor (rdictOracleOnce w dp isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {n : ℕ} (hnK : n ≤ 2 * K) (d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d (T_A x) K} :=
  HashCond.combine_omeetsP_of_accepts
    (ValidOps := fun _ ops => ∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds')
    hhash0 hp ds₀ hvalid hlen hwords hpriv_in hGood
    (fun _ ds' _ _ hAcc => ⟨ds', hAcc⟩)
    (rdict_once_corollary_C_1 R H56 hmem hcb hkb hKmin hPrivCap hwords hpriv_in hclosed hnK)

/-- **End-to-end Theorem 1.1 assembly bridge (`combine_omeetsTail_of_accepts`)**. -/
theorem rdict_combine_omeetsTail_theorem_1_1 {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {a b : α → List ℕ → Vizing.DS9.DictState → ℝ}
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeetsTail (rdictOracleOnce w dp isPriv) w p 0
      (entryOSpecNoCostFor (rdictOracleOnce w dp isPriv) w enc Valid GoodO) a b)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * a x [(enc x).length] ds₀ ≤ (T_A + 1 : ℕ))
    (n d : ℕ) :
    1 - (ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] ds₀)) +
          ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + rdictTimeOneThm11 (rdictAttemptCostK R.B) n d T_A K} :=
  HashCond.combine_omeetsTail_of_accepts
    (ValidOps := fun _ ops => ∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds')
    hhash0 hp ds₀ hvalid hlen hwords hpriv_in hGood
    (fun _ ds' _ _ hAcc => ⟨ds', hAcc⟩) hδ hT
    (rdict_once_theorem_1_1 R H56 hmem hcb hkb hKmin hPrivCap hwords hpriv_in hclosed)

/-- **End-to-end Corollary C.1 assembly bridge (`combine_omeetsTail_of_accepts`)**. -/
theorem rdict_combine_omeetsTail_corollary_C_1 {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {a b : α → List ℕ → Vizing.DS9.DictState → ℝ}
    (hhash0 : dp.isHash 0 = false)
    (hp : OMeetsTail (rdictOracleOnce w dp isPriv) w p 0
      (entryOSpecNoCostFor (rdictOracleOnce w dp isPriv) w enc Valid GoodO) a b)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {δ : ℝ} (hδ : 0 < δ) {T_A : ℕ}
    (hT : (1 + δ) * a x [(enc x).length] ds₀ ≤ (T_A + 1 : ℕ))
    {n : ℕ} (hnK : n ≤ 2 * K) (d : ℕ) :
    1 - (ENNReal.ofReal (Real.exp (-δ * b x [(enc x).length] ds₀)) +
          ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A + 2) + rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d T_A K} :=
  HashCond.combine_omeetsTail_of_accepts
    (ValidOps := fun _ ops => ∃ ds', ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds')
    hhash0 hp ds₀ hvalid hlen hwords hpriv_in hGood
    (fun _ ds' _ _ hAcc => ⟨ds', hAcc⟩) hδ hT
    (rdict_once_corollary_C_1 R H56 hmem hcb hkb hKmin hPrivCap hwords hpriv_in hclosed hnK)

/-! ### 5. Direct `Vizing.DS9.rdictOracle` bridges when procedure `0` never calls `rdictClear` -/

/-- Every oracle call logged during a terminating run of `s` under `(Oracle.ofModel ...).withLog`
satisfies any call-graph predicate `Q` holding on `s.AllCalls p Q`. -/
theorem execO_ofModel_withLog_allCalls {σ : Type} {w : ℕ} {p : Program}
    {isHash isPriv : ℕ → Bool} {M : DictModel σ} {ω : ℕ → Bool} {Q : ℕ → Prop} :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ} {log₀ : List (ℕ × List ℕ)}
      {o : Outcome} {st' : State} {ds' : σ} {log' : List (ℕ × List ℕ)} {c : ℕ},
      s.AllCalls p Q →
      (∀ e ∈ log₀, Q e.1) →
      execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel s st (ds, log₀) =
        some (o, st', (ds', log'), c) →
      ∀ e ∈ log', Q e.1 := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ h; simp [execO] at h
  | succ fuel ih =>
    intro s st ds log₀ o st' ds' log' c hall hlog h
    cases s with
    | nop =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
    | assign r e =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
    | store a e =>
      simp only [execO] at h
      cases ha : a.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
      | none => simp [ha] at h
      | some x =>
        cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
        | none => simp [ha, he] at h
        | some v =>
          simp only [ha, he] at h
          cases hp : (Oracle.ofModel isHash isPriv M).withLog.isPriv x with
          | true => simp [hp] at h
          | false =>
            simp only [hp, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
    | rand r =>
      simp only [execO, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
    | ret e =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
    | seq s t =>
      simp only [execO] at h
      cases hs : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel s st (ds, log₀) with
      | none => simp [hs] at h
      | some res₁ =>
        rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
        have hlog₁ := ih hall.seq_left hlog hs
        cases o₁ with
        | returned v =>
          simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog₁
        | normal =>
          simp only [hs] at h
          cases ht : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel t st₁ (ds₁, log₁) with
          | none => simp [ht] at h
          | some res₂ =>
            rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
            simp only [ht, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h
            exact ih hall.seq_right hlog₁ ht
    | cond e s t =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel
            (if v = 0 then t else s) st (ds, log₀) with
        | none => simp [hb] at h
        | some res =>
          rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
          simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h
          by_cases hv : v = 0
          · simp only [hv, ↓reduceIte] at hb; exact ih hall.cond_right hlog hb
          · simp only [hv, ↓reduceIte] at hb; exact ih hall.cond_left hlog hb
    | loop e body =>
      simp only [execO] at h
      cases he : e.evalOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st with
      | none => simp [he] at h
      | some v =>
        simp only [he] at h
        by_cases hv : v = 0
        · simp only [hv, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog
        · simp only [hv, ↓reduceIte] at h
          cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel body st (ds, log₀) with
          | none => simp [hb] at h
          | some res₁ =>
            rcases res₁ with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
            have hlog₁ := ih hall.loop_body hlog hb
            cases o₁ with
            | returned u =>
              simp only [hb, Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h; exact hlog₁
            | normal =>
              simp only [hb] at h
              cases hl : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel (.loop e body)
                  st₁ (ds₁, log₁) with
              | none => simp [hl] at h
              | some res₂ =>
                rcases res₂ with ⟨o₂, st₂, ⟨ds₂, log₂⟩, c₂⟩
                simp only [hl, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h
                exact ih hall hlog₁ hl
    | call r f args =>
      simp only [execO] at h
      cases hargs : WordRAM.evalArgsOut w (Oracle.ofModel isHash isPriv M).withLog.isPriv st args with
      | none => simp [hargs] at h
      | some vs =>
        simp only [hargs] at h
        cases hh : isHash f with
        | true =>
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f =
              some fun (ds, log) vs =>
                (M ds f vs).map fun (u, ds') => (u, (ds', log ++ [(f, vs)])) := by
            simp [Oracle.withLog, Oracle.ofModel, hh]
          rw [hOlc] at h; dsimp only at h
          cases hm : M ds f vs with
          | none => simp [hm] at h
          | some res =>
            rcases res with ⟨u, ds₁⟩
            simp only [hm, Option.map_some] at h
            split_ifs at h with hu
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h
            intro e he
            rcases List.mem_append.mp he with he0 | he1
            · exact hlog e he0
            · simp only [List.mem_singleton] at he1; subst he1
              exact hall f rfl f .refl
        | false =>
          have hOlc : (Oracle.ofModel isHash isPriv M).withLog.call f = none := by
            simp [Oracle.withLog, Oracle.ofModel, hh]
          rw [hOlc] at h; dsimp only at h
          cases hproc : p.procs[f]? with
          | none => simp [hproc] at h
          | some body =>
            simp only [hproc] at h
            cases hb : execO (Oracle.ofModel isHash isPriv M).withLog w p ω fuel body
                { st with regs := fun i => vs.getD i 0 } (ds, log₀) with
            | none => rw [hb] at h; cases h
            | some res =>
              rcases res with ⟨o₁, st₁, ⟨ds₁, log₁⟩, c₁⟩
              rw [hb] at h
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨_, _, ⟨_, rfl⟩, _⟩ := h
              have hbody : body.AllCalls p Q :=
                fun g hg k hgk => hall f rfl k ((Program.Reaches.step .refl hproc hg).trans hgk)
              exact ih hbody hlog hb

private theorem omeetsP_rdictOracle_noClear_to_withLog {α : Type*} {w : ℕ} {p : Program}
    {dp : RDictProcs} {isPriv : ℕ → Bool} {C_fail K : ℕ}
    (hdp : dp.Distinct) (hmem : dp.memSize = rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * C_fail ≤ dp.kMin ^ 7) (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : dp.isHash 0 = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear)
    (hp : OMeetsP (rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (rdictOracle w dp isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out) :
    OMeetsP (Oracle.ofModel dp.isHash isPriv (rdictModel w dp isPriv)).withLog w p 0
      (entryOSpecFor (Oracle.ofModel dp.isHash isPriv (rdictModel w dp isPriv)).withLog w enc
        (fun y ds => (Valid y ds.1 ∧ y = x ∧ ds.1 = ds₀) ∧ ds.2 = []) T_A
        (fun y _ out (_, ops) =>
          Good y out ∧ (RDictValidOps w C_fail dp isPriv K K ops ∧
          ∃ ds', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')))
      (fun y args ds => δ_alg y args ds.1) := by
  have hO0 : (rdictOracle w dp isPriv).call 0 = none := by
    simp [rdictOracle, Oracle.ofModel, hhash0]
  have hO0log : (Oracle.ofModel dp.isHash isPriv (rdictModel w dp isPriv)).withLog.call 0 = none := by
    simp [Oracle.withLog, Oracle.ofModel, hhash0]
  unfold OMeetsP at hp
  rw [hO0] at hp
  obtain ⟨body, hproc, ht⟩ := hp
  have hbodyNC : body.AllCalls p (fun g => g ≠ dp.fClear) :=
    fun g hg k hgk => hNoClear k ((Program.Reaches.step .refl hproc hg).trans hgk)
  refine OMeetsP.of_body hO0log hproc fun y args ⟨ds₁, log₀⟩ st ds h hf c hpre hd hin hok hw => ?_
  obtain ⟨⟨hρ, rfl⟩, hrest⟩ := Assn.pure_mul_apply.mp hpre
  obtain ⟨⟨hargs, ⟨hval, rfl, hds⟩, hlog0⟩, hmem_a⟩ := Assn.pure_credits_apply.mp hrest
  dsimp only at hval hds hlog0
  subst hds; subst hlog0
  have hpre₁ :
      (⌜st.regs = argRegs args ∧ ds₁ = ds₁⌝ *
        (entryOSpecFor (rdictOracle w dp isPriv) w enc Valid T_A GoodO).pre y args ds₁) h c :=
    Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, Assn.pure_credits_apply.mpr ⟨⟨hargs, hval⟩, hmem_a⟩⟩
  refine le_trans (measure_mono ?_) (ht y args ds₁ st ds₁ h hf c hpre₁ hd hin hok hw)
  intro ω hnot ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩
  apply hnot
  obtain ⟨ops, hacc, hrunLog⟩ := runsO_ofModel_to_withLog hrun []
  rw [List.nil_append] at hrunLog
  have hnoC : ∀ e ∈ ops, e.1 ≠ dp.fClear := by
    obtain ⟨fuel, hf_eq⟩ := hrunLog
    exact execO_ofModel_withLog_allCalls hbodyNC (fun _ h => by cases h) hf_eq
  have hValidOps :=
    modelAccepts_rdictModel_validOps_of_noClear hdp hmem hcb hkb hKmin hPrivCap hclosed hacc hnoC
  refine ⟨o, st', (ds', ops), k, h', c', hrunLog, ?_, hd', hin', hok', hk⟩
  refine Assn.mul_le_mul_of_le (fun h₁ c₁ H => ?_) le_rfl h' c' hq
  obtain ⟨out, hpost⟩ := (Assn.iSup_apply _ _ _).mp H
  obtain ⟨⟨hv, hgo⟩, hlist⟩ := Assn.pure_mul_apply.mp hpost
  exact (Assn.iSup_apply _ _ _).mpr ⟨out,
    Assn.pure_mul_apply.mpr ⟨⟨hv, hGood out ds' hgo, ⟨hValidOps, ds', hacc⟩⟩, hlist⟩⟩

/-- **Direct `Vizing.DS9.rdictOracle` Theorem 1.1 bridge (no `rdictClear` calls)**:
for any program `p` proved directly under `Vizing.DS9.rdictOracle w dp isPriv` whose entry point `0`
never calls `dp.fClear` (leaving the single dictionary open at exit, or skipping it when `m = 0`),
produces an unconditional single-tape `RunsTo` bound with cost
`(T_A x + 2) + rdictTimeOneThm11 (rdictAttemptCostK R.B) n d (T_A x) K` and dictionary failure
probability at most `((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_theorem_1_1 {α : Type*} {w : ℕ} {p : Program}
    {dp : RDictProcs} (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : dp.isHash 0 = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear)
    (hp : OMeetsP (rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (rdictOracle w dp isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    (n d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneThm11 (rdictAttemptCostK R.B) n d (T_A x) K} := by
  have hpLog := omeetsP_rdictOracle_noClear_to_withLog (C_fail := H56.C_fail) (K := K)
    R.hDistinct hmem hcb hkb hKmin hPrivCap hhash0 hNoClear hp hclosed hGood
  exact HashCond.combine_omeetsP_entryFor
    (Valid := fun y d => Valid y d ∧ y = x ∧ d = ds₀) (Good := Good)
    (ValidOps := fun _ ops =>
      RDictValidOps w H56.C_fail dp isPriv K K ops ∧
      ∃ ds', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    hhash0 hpLog ds₀ ⟨hvalid, rfl, rfl⟩ hlen hwords hpriv_in
    fun ops ⟨hV, hAcc⟩ hlenOps =>
      rdict_multi_theorem_1_1 R H56 hwords hpriv_in ds₀ ops hV hAcc hlenOps

/-- **Direct `Vizing.DS9.rdictOracle` Corollary C.1 bridge (no `rdictClear` calls)**:
for any program `p` proved directly under `Vizing.DS9.rdictOracle w dp isPriv` whose entry point `0`
never calls `dp.fClear` and with `hnK : n ≤ 2 * K` (from `n ≤ 2 * m` and `m ≤ K`, or `m = n = K = 0`),
produces an unconditional single-tape `RunsTo` bound with cost
`(T_A x + 2) + rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d (T_A x) K` (no `log n`
factor) and dictionary failure probability at most `((max n 2 : ENNReal)⁻¹ ^ d) / 2`. -/
theorem rdict_combine_omeetsP_rdictOracle_noClear_corollary_C_1 {α : Type*} {w : ℕ} {p : Program}
    {dp : RDictProcs} (R : RDictPlaced w p dp)
    (H56 : DictProp56Hyp w p R.fCreate R.fLookup R.fDelete R.fInsert)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * H56.C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} {K : ℕ} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {enc : α → List ℕ} {Valid : α → Vizing.DS9.DictState → Prop} {T_A : α → ℕ}
    {GoodO : α → Vizing.DS9.DictState → List ℕ → Vizing.DS9.DictState → Prop}
    {Good : α → List ℕ → Prop} {δ_alg : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hhash0 : dp.isHash 0 = false)
    (hNoClear : ∀ g, p.Reaches 0 g → g ≠ dp.fClear)
    (hp : OMeetsP (rdictOracle w dp isPriv) w p 0
      (entryOSpecFor (rdictOracle w dp isPriv) w enc Valid T_A GoodO) δ_alg)
    {x : α} {ds₀ : Vizing.DS9.DictState} (hvalid : Valid x ds₀) (hclosed : ds₀ (3, 0) = none)
    (hlen : (enc x).length < 2 ^ w) (hwords : ∀ v ∈ enc x, v < 2 ^ w)
    (hpriv_in : ∀ a < (enc x).length, isPriv a = false)
    (hGood : ∀ out ds', GoodO x ds₀ out ds' → Good x out)
    {n : ℕ} (hnK : n ≤ 2 * K) (d : ℕ) :
    1 - (δ_alg x [(enc x).length] ds₀ + ((max n 2 : ENNReal)⁻¹ ^ d) / 2) ≤
      coins {ω | ∃ out cost, RunsTo w p (enc x) ω out cost ∧ Good x out ∧
        cost ≤ (T_A x + 2) + rdictTimeOneCorC1 (rdictAttemptCostK R.B) H56.C_fail d (T_A x) K} := by
  have hpLog := omeetsP_rdictOracle_noClear_to_withLog (C_fail := H56.C_fail) (K := K)
    R.hDistinct hmem hcb hkb hKmin hPrivCap hhash0 hNoClear hp hclosed hGood
  exact HashCond.combine_omeetsP_entryFor
    (Valid := fun y d => Valid y d ∧ y = x ∧ d = ds₀) (Good := Good)
    (ValidOps := fun _ ops =>
      RDictValidOps w H56.C_fail dp isPriv K K ops ∧
      ∃ ds', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    hhash0 hpLog ds₀ ⟨hvalid, rfl, rfl⟩ hlen hwords hpriv_in
    fun ops ⟨hV, hAcc⟩ hlenOps =>
      rdict_multi_corollary_C_1 R H56 hwords hpriv_in ds₀ hnK ops hV hAcc hlenOps

/-! ### 6. Non-vacuity witness for `ModelAccepts (rdictModelOnce ...)` and `PrivCapLe` -/

/-- Non-vacuity witness: on a realistic word size `w` with `4096 < 2 ^ w` and
`D + rdictMemSize K ≤ 2 ^ w` (`K = rdictKMin = 2 ^ 69`), the private interval
`[D, D + rdictMemSize K)` satisfies `PrivCapLe`, `isPriv` is disjoint from `[0, D)`, and a
complete session `[rdictInit, rdictInsert, rdictLookup, rdictDelete, rdictClear]` is accepted by
`rdictModelOnce w (rdictProcsOf rdictIdx) isPriv` from `DictState.empty` and implies
`RDictValidOps w C_dictFail ... K K ops`. -/
theorem rdictModelOnce_accepts_example {w D : ℕ}
    (h4096 : 4096 < 2 ^ w) (hbd : D + rdictMemSize rdictKMin < 2 ^ w) :
    let dp := rdictProcsOf rdictIdx
    let K := rdictKMin
    let isPriv : ℕ → Bool := fun a => decide (D ≤ a ∧ a < D + rdictMemSize K)
    let ops : List (ℕ × List ℕ) :=
      [(dp.fInit, [D, K, w / 2]),
       (dp.fInsert, [D, 4, 2, 7]),
       (dp.fLookup, [D, 4, 2]),
       (dp.fDelete, [D, 4, 2]),
       (dp.fClear, [D])]
    PrivCapLe isPriv rdictMemSize K ∧
    (∀ a < D, isPriv a = false) ∧
    ModelAccepts (rdictModelOnce w dp isPriv) Vizing.DS9.DictState.empty ops dictUsedClosedState ∧
    RDictValidOps w C_dictFail dp isPriv K K ops := by
  intro dp K isPriv ops
  have hPrivCap : PrivCapLe isPriv rdictMemSize K := privCapLe_interval D K
  have hdisj : ∀ a < D, isPriv a = false := fun a ha => by simp [isPriv]; omega
  have hK2 : 2 ≤ K := rdictKMin_ge_two
  have hmem_eq : rdictMemSize K = 703 * K + 716 := rdictMemSize_eq K
  have hbd' : D + rdictMemSize K < 2 ^ w := hbd
  have hmem_lt : dp.memSize K < 2 ^ w := by
    change rdictMemSize K < 2 ^ w; omega
  have hD_lt : D < 2 ^ w := by omega
  have hK_lt : K < 2 ^ w := by omega
  have hInitOk : RDictInitOk w dp isPriv D K (w / 2) :=
    rdictInitOk_halfWord hK2 le_rfl h4096 hD_lt hK_lt hmem_lt hbd.le
      (fun a h1 h2 => by simpa [isPriv, dp, rdictProcsOf, rdictProcsOfWith] using And.intro h1 h2)
  have hdist : dp.Distinct := rdictProcs_distinct
  have hst0 : rdictModelOnce w dp isPriv Vizing.DS9.DictState.empty dp.fInit [D, K, w / 2] =
      some (0, dictUsedOpenState D K (w / 2)) := by
    simp [rdictModelOnce, Vizing.DS9.DictState.empty, hInitOk]
  have hds1_0 : dictUsedOpenState D K (w / 2) (3, 0) = some D := by
    simp [dictUsedOpenState, keyDictUsed]
  have hds1_1 : dictUsedOpenState D K (w / 2) (3, 1) = some K := by
    simp [dictUsedOpenState, keyDictUsed]
  have hlive : LiveTagCardLe (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) 0 (K / 8) := by
    refine ⟨[(4, 2)], by simp, by unfold K rdictKMin; norm_num, fun k hk hne => ?_⟩
    simp only [List.mem_singleton]
    by_contra hne42
    rw [Function.update_of_ne hne42] at hne
    have hne33 : k ≠ (3, 3) := fun h => by subst h; omega
    have hopen := dictOpenState_of_tag_lt_three D K (w / 2) (by omega : k.1 % 4 < 3)
    simp [dictUsedOpenState, keyDictUsed, Function.update_of_ne hne33, hopen] at hne
  have hst1 : rdictModelOnce w dp isPriv (dictUsedOpenState D K (w / 2)) dp.fInsert [D, 4, 2, 7] =
      some (0, Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) := by
    rw [rdictModelOnce_eq_rdictModel hdist.2.1.symm hdist.2.2.2.2.2.2.2.2.1]
    have hcr : ColorInRange (dictUsedOpenState D K (w / 2)) 2 := fun _ h => by
      rw [dictUsedOpenState, Function.update_of_ne (by decide : keyDictColors ≠ keyDictUsed),
        dictOpenState_colors] at h
      cases h
    have hkr : KeyInRange (dictUsedOpenState D K (w / 2)) 4 := fun _ h => by
      rw [dictUsedOpenState, Function.update_of_ne (by decide : keyDictKeys ≠ keyDictUsed),
        dictOpenState_keys] at h
      cases h
    exact (rdictModel_fInsert_some_iff hdist).mpr
      ⟨D, K, 4, 2, 7, rfl, hds1_0, hds1_1, by omega, by omega, by omega, by omega, hcr, hkr, hlive, rfl, rfl⟩
  have hds2_0 : Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7) (3, 0) = some D := by
    rw [Function.update_of_ne (by decide)]; exact hds1_0
  have hst2 : rdictModelOnce w dp isPriv
      (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) dp.fLookup [D, 4, 2] =
      some (8, Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) := by
    rw [rdictModelOnce_eq_rdictModel hdist.1.symm hdist.2.2.2.2.2.2.1]
    exact (rdictModel_fLookup_some_iff hdist).mpr
      ⟨D, 4, 2, rfl, hds2_0, by omega, by omega, by omega, rfl, by simp; omega⟩
  have hst3 : rdictModelOnce w dp isPriv
      (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) dp.fDelete [D, 4, 2] =
      some (0, Function.update (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) (4, 2) none) := by
    rw [rdictModelOnce_eq_rdictModel hdist.2.2.1.symm hdist.2.2.2.2.2.2.2.2.2]
    exact (rdictModel_fDelete_some_iff hdist).mpr
      ⟨D, 4, 2, rfl, hds2_0, by omega, by omega, by omega, rfl, rfl⟩
  have hds3_0 : Function.update (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) (4, 2) none (3, 0) = some D := by
    rw [Function.update_of_ne (by decide)]; exact hds2_0
  have hst4 : rdictModelOnce w dp isPriv
      (Function.update (Function.update (dictUsedOpenState D K (w / 2)) (4, 2) (some 7)) (4, 2) none)
      dp.fClear [D] = some (0, dictUsedClosedState) := by
    simp [rdictModelOnce, hdist.2.2.2.1.symm, hds1_0]
  have hAcc : ModelAccepts (rdictModelOnce w dp isPriv) Vizing.DS9.DictState.empty ops dictUsedClosedState :=
    ModelAccepts.cons hst0 (ModelAccepts.cons hst1 (ModelAccepts.cons hst2
      (ModelAccepts.cons hst3 (ModelAccepts.singleton hst4))))
  have hValid := modelAccepts_rdictModelOnce_validOps hdist rfl rfl rfl
    eight_mul_C_dictFail_le_rdictKMin_pow hPrivCap rfl hAcc
  exact ⟨hPrivCap, hdisj, hAcc, hValid⟩

end Vizing.DictWrap
