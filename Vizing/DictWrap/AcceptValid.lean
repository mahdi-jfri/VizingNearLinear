module

public import Vizing.DictWrap.MultiSession
public import Vizing.Prob.OracleLog
import Vizing.DS9.DictKeys
import Mathlib.Tactic

/-!
# Accepted-log validity and call-checking model bridge (`AcceptValid.lean`)

Connects the call-checking dictionary model `Vizing.DS9.rdictModel` and
`ModelAccepts` (`Vizing/Prob/OracleLog.lean`) to `RDictValidOps` and `ExecDictSeq`:

1. **Caller-state agreement transfer (`CallerAgreeModel`, `execDictSeq_transfer_of_callerAgree`)**:
   Any `ExecDictSeq` derivation under `rdictPlainModel w dp` (which records only caller keys)
   transfers verbatim to any call-checking `DictModel DictState` `M` agreeing with `rdictPlainModel`
   on caller keys (`dictCallerState`), whenever `ModelAccepts M ds₀ ops ds'` holds.
2. **Accepted-log decomposition for `Vizing.DS9.rdictModel` (`modelAccepts_rdictModel_sessions`,
   `modelAccepts_rdictModel_validOps_one`)**:
   Every log `ops` accepted by `rdictModel w dp isPriv` from a closed state (`ds₀ (3, 0) = none`)
   decomposes into a list of valid sessions `sessions : List RDictSession` whose lengths equal the
   number of `rdictInit` calls, each satisfying `s.Valid w isPriv`, `dp.kMin ≤ s.k`, and (for all
   non-last sessions) `s.hasClear = true`. Under `PrivCapLe isPriv rdictMemSize K` (e.g. an interval
   of size `rdictMemSize K`, or `isPriv = fun _ => false` with `K = 0` for `m = 0`) and at most one
   `rdictInit` call, `RDictValidOps w C_fail dp isPriv K K ops` holds (whether the session is closed
   or left open at the end).

The one-shot single-session refinement `rdictModelOnce` (which prevents reopening after `rdictClear`
via a tag-3 flag at `(3, 3)` so `ModelAccepts` unconditionally implies at most one session) lives in
`Vizing/DictWrap/OneShotModel.lean`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 1. Caller-state agreement and `ExecDictSeq` transfer -/

/-- `ds₁` (plain caller dictionary) agrees with `ds₂` (call-checking dictionary with tag-3
bookkeeping) on every caller key (`k1 % 4 < 3`). -/
def CallerAgree (ds₁ ds₂ : Vizing.Dict.DictState) : Prop :=
  ds₁ = dictCallerState ds₂

/-- A `DictModel DictState` agrees with `rdictPlainModel w dp` on return values and caller-key
transitions whenever both accept a call from caller-agreeing states. -/
def CallerAgreeModel (w : ℕ) (dp : RDictProcs) (M : DictModel Vizing.DS9.DictState) : Prop :=
  ∀ ds₁ ds₂ f vs u₁ ds₁' u₂ ds₂',
    CallerAgree ds₁ ds₂ →
    rdictPlainModel w dp ds₁ f vs = some (u₁, ds₁') →
    M ds₂ f vs = some (u₂, ds₂') →
    u₁ = u₂ ∧ CallerAgree ds₁' ds₂'

/-- Transfer an `ExecDictSeq` derivation from `rdictPlainModel w dp` to any caller-agreeing model
`M` that accepts the same call log `ops` from `ds₀`. -/
theorem execDictSeq_transfer_of_callerAgree {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {M : DictModel Vizing.DS9.DictState} {ωH : ℕ → Bool}
    (hAgree : CallerAgreeModel w dp M)
    {ds₁ ds₂ ds₂' : Vizing.DS9.DictState} {ops : List (ℕ × List ℕ)}
    {mem mem' : ℕ → ℕ} {pos pos' c : ℕ}
    (hRel : CallerAgree ds₁ ds₂)
    (hExec : ExecDictSeq w p isPriv (rdictPlainModel w dp) ωH ds₁ ops mem pos mem' pos' c)
    (hAcc : ModelAccepts M ds₂ ops ds₂') :
    ExecDictSeq w p isPriv M ωH ds₂ ops mem pos mem' pos' c := by
  induction hExec generalizing ds₂ with
  | nil _ mem pos => exact ExecDictSeq.nil ds₂ mem pos
  | cons hM₁ hproc hrun hval hpres hframe hrest ih =>
    obtain ⟨u₂, ds₂₁, hM₂, hrestAcc⟩ := ModelAccepts.cons_iff.mp hAcc
    obtain ⟨hu, hRel'⟩ := hAgree _ _ _ _ _ _ _ _ hRel hM₁ hM₂
    exact ExecDictSeq.cons hM₂ hproc hrun (hval.trans hu) hpres hframe (ih hRel' hrestAcc)

/-- `Vizing.DS9.rdictModel w dp isPriv` agrees with `rdictPlainModel w dp` on caller keys. -/
theorem callerAgreeModel_rdictModel {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (isPriv : ℕ → Bool) :
    CallerAgreeModel w dp (rdictModel w dp isPriv) := by
  intro ds₁ ds₂ f vs u₁ ds₁' u₂ ds₂' hRel hM₁ hM₂
  unfold CallerAgree at hRel
  by_cases hfI : f = dp.fInit
  · subst hfI
    obtain ⟨D, K, bWord, rfl, _, _, _, rfl, rfl⟩ := rdictModel_fInit_some_iff.mp hM₂
    simp only [rdictPlainModel, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM₁
    rcases hM₁ with ⟨rfl, rfl⟩
    exact ⟨rfl, (dictCallerState_seedKeys dp.keyBound dp.colorBound D K bWord).symm⟩
  · by_cases hfL : f = dp.fLookup
    · subst hfL
      obtain ⟨D, k1, k2, rfl, _, htag, _, _, rfl, hres⟩ :=
        (rdictModel_fLookup_some_iff hdp).mp hM₂
      simp only [rdictPlainModel, hfI, ↓reduceIte] at hM₁
      rw [hRel, dictCallerState_apply_of_lt htag] at hM₁
      cases hval : ds₂' (k1, k2) with
      | none =>
        rw [hval] at hM₁ hres
        simp only [Option.some.injEq, Prod.mk.injEq] at hM₁
        rcases hM₁ with ⟨rfl, rfl⟩
        exact ⟨hres.symm, rfl⟩
      | some v =>
        rw [hval] at hM₁ hres
        simp only [hres.1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM₁
        rcases hM₁ with ⟨rfl, rfl⟩
        exact ⟨hres.2.symm, rfl⟩
    · by_cases hfIn : f = dp.fInsert
      · subst hfIn
        obtain ⟨D, K, k1, k2, v, rfl, _, _, htag, _, _, _, _, _, _, rfl, rfl⟩ :=
          (rdictModel_fInsert_some_iff hdp).mp hM₂
        simp only [rdictPlainModel, hfI, hfL, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM₁
        rcases hM₁ with ⟨rfl, rfl⟩
        refine ⟨rfl, ?_⟩
        unfold CallerAgree
        rw [dictCallerState_update_of_lt htag, hRel]
      · by_cases hfD : f = dp.fDelete
        · subst hfD
          obtain ⟨D, k1, k2, rfl, _, htag, _, _, rfl, rfl⟩ :=
            (rdictModel_fDelete_some_iff hdp).mp hM₂
          simp only [rdictPlainModel, hfI, hfL, hfIn, ↓reduceIte, Option.some.injEq,
            Prod.mk.injEq] at hM₁
          rcases hM₁ with ⟨rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          unfold CallerAgree
          rw [dictCallerState_update_of_lt htag, hRel]
        · by_cases hfC : f = dp.fClear
          · subst hfC
            obtain ⟨D, rfl, _, rfl, rfl⟩ := (rdictModel_fClear_some_iff hdp).mp hM₂
            simp only [rdictPlainModel, hfI, hfL, hfIn, hfD, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq] at hM₁
            rcases hM₁ with ⟨rfl, rfl⟩
            exact ⟨rfl, dictCallerState_empty.symm⟩
          · simp [rdictPlainModel, hfI, hfL, hfIn, hfD, hfC] at hM₁

/-! ### 2. Capacity bound on `isPriv` and open-session model invariant -/

/-- Every contiguous `memSize k`-word block contained in `isPriv` has capacity `k ≤ K`. -/
def PrivCapLe (isPriv : ℕ → Bool) (memSize : ℕ → ℕ) (K : ℕ) : Prop :=
  ∀ D k, (∀ a, D ≤ a → a < D + memSize k → isPriv a = true) → k ≤ K

/-- The empty private region (`m = 0`, skipping the dictionary) has `PrivCapLe _ rdictMemSize 0`. -/
theorem privCapLe_false : PrivCapLe (fun _ => false) rdictMemSize 0 := by
  intro D k h
  have hpos : 0 < rdictMemSize k := by rw [rdictMemSize_eq]; omega
  have hfalse := h D le_rfl (by omega)
  cases hfalse

/-- A private interval `[D₀, D₀ + rdictMemSize K)` has `PrivCapLe _ rdictMemSize K`. -/
theorem privCapLe_interval (D₀ K : ℕ) :
    PrivCapLe (fun a => decide (D₀ ≤ a ∧ a < D₀ + rdictMemSize K)) rdictMemSize K := by
  intro D k h
  have hpos : 0 < rdictMemSize k := by rw [rdictMemSize_eq]; omega
  have hlo : D₀ ≤ D ∧ D < D₀ + rdictMemSize K := by
    simpa using h D le_rfl (by omega)
  have hhi : D₀ ≤ D + rdictMemSize k - 1 ∧ D + rdictMemSize k - 1 < D₀ + rdictMemSize K := by
    simpa using h (D + rdictMemSize k - 1) (by omega) (by omega)
  have hmem : rdictMemSize k ≤ rdictMemSize K := by omega
  rw [rdictMemSize_eq, rdictMemSize_eq] at hmem
  omega

/-- Convert `RDictInitOk` (when `dp.memSize = rdictMemSize`) to `RDictParamsOk` and the region
containment hypotheses of `RDictSession.Valid`. -/
theorem rdictInitOk_to_session_params {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord : ℕ} (hmem : dp.memSize = rdictMemSize)
    (hok : RDictInitOk w dp isPriv D K bWord) :
    RDictParamsOk w K bWord ∧ bWord < 2 ^ w ∧ D + rdictMemSize K ≤ 2 ^ w ∧
      (∀ a, D ≤ a → a < D + rdictMemSize K → isPriv a = true) := by
  have h6b := hok.six_mul_bWord_lt
  rcases hok with ⟨hK2, _, h4096, hb1, h2bw, hw3b, hlog, _, _, hblt, hmsLt, hbd, hpriv⟩
  rw [hmem] at hmsLt hbd hpriv
  refine ⟨⟨hK2, h4096, hmsLt, fun _ => ⟨hb1, h2bw, hw3b, hlog, h6b⟩⟩, hblt, hbd, hpriv⟩

/-- Invariant maintained by `Vizing.DS9.rdictModel` throughout an open session `(D, K, bWord)`. -/
structure OpenModelInv (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool)
    (D K bWord : ℕ) (ds : Vizing.DS9.DictState) : Prop where
  hInit : RDictInitOk w dp isPriv D K bWord
  hHandle : ds (3, 0) = some D
  hCap : ds (3, 1) = some K
  hBWord : ds (3, 2) = some bWord
  hTag0 : LiveTagCardLe ds 0 (K / 8)
  hTag1 : LiveTagCardLe ds 1 (K / 8)
  hTag2 : LiveTagCardLe ds 2 (K / 8)

theorem openModelInv_of_init {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord : ℕ} (hok : RDictInitOk w dp isPriv D K bWord) :
    OpenModelInv w dp isPriv D K bWord (dictOpenState D K bWord) where
  hInit := hok
  hHandle := dictOpenState_handle D K bWord
  hCap := dictOpenState_cap D K bWord
  hBWord := dictOpenState_bWord D K bWord
  hTag0 := liveTagCardLe_of_empty fun _ hk => dictOpenState_of_tag_lt_three D K bWord (by omega)
  hTag1 := liveTagCardLe_of_empty fun _ hk => dictOpenState_of_tag_lt_three D K bWord (by omega)
  hTag2 := liveTagCardLe_of_empty fun _ hk => dictOpenState_of_tag_lt_three D K bWord (by omega)

private theorem openModelInv_update_insert {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord k1 k2 v : ℕ} {ds : Vizing.DS9.DictState}
    (hInv : OpenModelInv w dp isPriv D K bWord ds) (htag : k1 % 4 < 3)
    (hlive : LiveTagCardLe (Function.update ds (k1, k2) (some v)) (k1 % 4) (K / 8)) :
    OpenModelInv w dp isPriv D K bWord (Function.update ds (k1, k2) (some v)) := by
  have hne0 : (3, 0) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne1 : (3, 1) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne2 : (3, 2) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  refine ⟨hInv.hInit,
    by rw [Function.update_of_ne hne0, hInv.hHandle],
    by rw [Function.update_of_ne hne1, hInv.hCap],
    by rw [Function.update_of_ne hne2, hInv.hBWord], ?_, ?_, ?_⟩
  · by_cases h0 : k1 % 4 = 0
    · simpa [h0] using hlive
    · exact liveTagCardLe_update_other_tag h0 _ hInv.hTag0
  · by_cases h1 : k1 % 4 = 1
    · simpa [h1] using hlive
    · exact liveTagCardLe_update_other_tag h1 _ hInv.hTag1
  · by_cases h2 : k1 % 4 = 2
    · simpa [h2] using hlive
    · exact liveTagCardLe_update_other_tag h2 _ hInv.hTag2

private theorem openModelInv_update_delete {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {D K bWord k1 k2 : ℕ} {ds : Vizing.DS9.DictState}
    (hInv : OpenModelInv w dp isPriv D K bWord ds) (htag : k1 % 4 < 3) :
    OpenModelInv w dp isPriv D K bWord (Function.update ds (k1, k2) none) := by
  have hne0 : (3, 0) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne1 : (3, 1) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  have hne2 : (3, 2) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
  exact ⟨hInv.hInit,
    by rw [Function.update_of_ne hne0, hInv.hHandle],
    by rw [Function.update_of_ne hne1, hInv.hCap],
    by rw [Function.update_of_ne hne2, hInv.hBWord],
    liveTagCardLe_update_none _ hInv.hTag0,
    liveTagCardLe_update_none _ hInv.hTag1,
    liveTagCardLe_update_none _ hInv.hTag2⟩

private theorem countP_map_encodeDictOp_fInit {dp : RDictProcs} (hdp : dp.Distinct)
    (D : ℕ) (dops : List DictOp) :
    (dops.map (encodeDictOp dp D)).countP (fun c => c.1 == dp.fInit) = 0 := by
  induction dops with
  | nil => rfl
  | cons op rest ih =>
    simp only [List.map_cons, List.countP_cons, ih]
    cases op <;> simp [encodeDictOp, hdp.1.symm, hdp.2.1.symm, hdp.2.2.1.symm]

/-- Decompose a `ModelAccepts (rdictModel w dp isPriv)` tail starting from an open state into:
a prefix of valid `DictOp`s on handle `D`, an optional `rdictClear(D)`, and the remaining closed
suffix `rem` (empty if `hasClear = false`, and strictly shorter than `ops` if `hasClear = true`). -/
theorem accepts_rdictModel_open_decomp {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {D K bWord : ℕ} :
    ∀ (ops : List (ℕ × List ℕ)) {ds ds' : Vizing.DS9.DictState},
      OpenModelInv w dp isPriv D K bWord ds →
      ModelAccepts (rdictModel w dp isPriv) ds ops ds' →
      ∃ (dops : List DictOp) (hasClear : Bool) (rem : List (ℕ × List ℕ)),
        ops = dops.map (encodeDictOp dp D) ++ (if hasClear then [(dp.fClear, [D])] else []) ++ rem ∧
        (∀ i (hi : i < dops.length),
          DictOpValid w K (dictEvalPrefix (dictCallerState ds) (dops.take i)) dops[i]) ∧
        (hasClear = false → rem = [] ∧ ds' (3, 0) = some D ∧ ds' (3, 1) = some K) ∧
        (hasClear = true → rem.length < ops.length ∧
          ModelAccepts (rdictModel w dp isPriv) Vizing.DS9.DictState.empty rem ds') ∧
        ops.countP (fun c => c.1 == dp.fInit) = rem.countP (fun c => c.1 == dp.fInit) := by
  intro ops
  induction ops with
  | nil =>
    intro ds ds' hInv hAcc
    rw [ModelAccepts.nil_iff] at hAcc; subst hAcc
    exact ⟨[], false, [], rfl, fun i hi => absurd hi (by simp),
      fun _ => ⟨rfl, hInv.hHandle, hInv.hCap⟩, (fun h => by cases h), rfl⟩
  | cons hd tl ih =>
    intro ds ds' hInv hAcc
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    by_cases hfI : f = dp.fInit
    · subst hfI
      obtain ⟨_, _, _, _, hclosed, _, _, _⟩ := rdictModel_fInit_some_iff.mp hstep
      rw [hInv.hHandle] at hclosed; cases hclosed
    · by_cases hfL : f = dp.fLookup
      · subst hfL
        obtain ⟨D', k1, k2, rfl, hopen, htag, hk1, hk2, rfl, hres⟩ :=
          (rdictModel_fLookup_some_iff hdp).mp hstep
        rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
        have hval0 : DictOpValid w K (dictCallerState ds₁) (.lookup k1 k2) := by
          refine ⟨hk1, hk2, fun v hv => ?_⟩
          rw [dictCallerState_apply_of_lt htag] at hv
          rw [hv] at hres; exact hres.1
        obtain ⟨dops, hasClear, rem, heq, hvalid, hnc, hc, hcnt⟩ := ih hInv htl
        refine ⟨.lookup k1 k2 :: dops, hasClear, rem, ?_, ?_, hnc, ?_, ?_⟩
        · simp only [List.map_cons, encodeDictOp, List.cons_append, heq]
        · intro i hi
          cases i with
          | zero => simpa [dictEvalPrefix] using hval0
          | succ j =>
            have hj : j < dops.length := by simpa using hi
            simpa [dictEvalPrefix, dictOpReturnVal] using hvalid j hj
        · intro hclr
          obtain ⟨hlen, hrem⟩ := hc hclr
          exact ⟨by simp; omega, hrem⟩
        · simp only [List.countP_cons, beq_iff_eq, hfI, ↓reduceIte, Nat.add_zero]
          exact hcnt
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn
          obtain ⟨D', K', k1, k2, v, rfl, hopen, hcap, htag, hk1, hk2, hv, _, _, hlive, rfl, rfl⟩ :=
            (rdictModel_fInsert_some_iff hdp).mp hstep
          rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
          rw [hInv.hCap] at hcap; rcases Option.some.inj hcap with rfl
          have hInv₁ := openModelInv_update_insert hInv htag hlive
          have hcard : LiveCardLe (Function.update (dictCallerState ds) (k1, k2) (some v)) (K / 2) := by
            rw [← dictCallerState_update_of_lt htag]
            exact liveCallerCardLe_of_tags hInv₁.hTag0 hInv₁.hTag1 hInv₁.hTag2
          have hval0 : DictOpValid w K (dictCallerState ds) (.insert k1 k2 v) :=
            ⟨hk1, hk2, hv, hcard⟩
          obtain ⟨dops, hasClear, rem, heq, hvalid, hnc, hc, hcnt⟩ := ih hInv₁ htl
          refine ⟨.insert k1 k2 v :: dops, hasClear, rem, ?_, ?_, hnc, ?_, ?_⟩
          · simp only [List.map_cons, encodeDictOp, List.cons_append, heq]
          · intro i hi
            cases i with
            | zero => simpa [dictEvalPrefix] using hval0
            | succ j =>
              have hj : j < dops.length := by simpa using hi
              have h := hvalid j hj
              rw [dictCallerState_update_of_lt htag] at h
              simpa [dictEvalPrefix, dictOpReturnVal] using h
          · intro hclr
            obtain ⟨hlen, hrem⟩ := hc hclr
            exact ⟨by simp; omega, hrem⟩
          · simp only [List.countP_cons, beq_iff_eq, hfI, ↓reduceIte, Nat.add_zero]
            exact hcnt
        · by_cases hfD : f = dp.fDelete
          · subst hfD
            obtain ⟨D', k1, k2, rfl, hopen, htag, hk1, hk2, rfl, rfl⟩ :=
              (rdictModel_fDelete_some_iff hdp).mp hstep
            rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
            have hInv₁ := openModelInv_update_delete (k2 := k2) hInv htag
            obtain ⟨dops, hasClear, rem, heq, hvalid, hnc, hc, hcnt⟩ := ih hInv₁ htl
            refine ⟨.delete k1 k2 :: dops, hasClear, rem, ?_, ?_, hnc, ?_, ?_⟩
            · simp only [List.map_cons, encodeDictOp, List.cons_append, heq]
            · intro i hi
              cases i with
              | zero => exact ⟨hk1, hk2⟩
              | succ j =>
                have hj : j < dops.length := by simpa using hi
                have h := hvalid j hj
                rw [dictCallerState_update_of_lt htag] at h
                simpa [dictEvalPrefix, dictOpReturnVal] using h
            · intro hclr
              obtain ⟨hlen, hrem⟩ := hc hclr
              exact ⟨by simp; omega, hrem⟩
            · simp only [List.countP_cons, beq_iff_eq, hfI, ↓reduceIte, Nat.add_zero]
              exact hcnt
          · by_cases hfC : f = dp.fClear
            · subst hfC
              obtain ⟨D', rfl, hopen, rfl, rfl⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
              rw [hInv.hHandle] at hopen; rcases Option.some.inj hopen with rfl
              refine ⟨[], true, tl, by simp, fun i hi => absurd hi (by simp),
                (fun h => by cases h), fun _ => ⟨by simp, htl⟩, ?_⟩
              simp [hfI]
            · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hstep

/-- **Full session decomposition of `ModelAccepts (rdictModel w dp isPriv)`**:
Every log `ops` accepted from a closed state (`ds₀ (3, 0) = none`) decomposes into a list of valid
sessions `sessions`, one per `rdictInit` call, with every non-last session closed (`hasClear = true`)
and every session satisfying `s.Valid w isPriv`, `dp.kMin ≤ s.k`, and `RDictInitOk`. -/
theorem modelAccepts_rdictModel_sessions {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (hmem : dp.memSize = rdictMemSize) (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    {isPriv : ℕ → Bool} :
    ∀ (n : ℕ) (ops : List (ℕ × List ℕ)) {ds₀ ds' : Vizing.DS9.DictState},
      ops.length ≤ n →
      ds₀ (3, 0) = none →
      ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds' →
      ∃ sessions : List RDictSession,
        ops = encodeSessions dp sessions ∧
        sessions.length = ops.countP (fun c => c.1 == dp.fInit) ∧
        (∀ i (hi : i < sessions.length),
          sessions[i].Valid w isPriv ∧ dp.kMin ≤ sessions[i].k ∧
          RDictInitOk w dp isPriv sessions[i].D sessions[i].k sessions[i].bWord) ∧
        (∀ i (hi : i + 1 < sessions.length), sessions[i].hasClear = true) ∧
        (sessions = [] → ops = [] ∧ ds' = ds₀) ∧
        (∀ (hne : sessions ≠ []), (sessions.getLast hne).hasClear = false →
          ds' (3, 1) = some (sessions.getLast hne).k) := by
  intro n
  induction n with
  | zero =>
    intro ops ds₀ ds' hlen _ hAcc
    cases ops with
    | nil =>
      rw [ModelAccepts.nil_iff] at hAcc; subst hAcc
      exact ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp), fun _ hi => absurd hi (by simp),
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd rfl hne⟩
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro ops ds₀ ds' hlen hclosed hAcc
    cases ops with
    | nil =>
      rw [ModelAccepts.nil_iff] at hAcc; subst hAcc
      exact ⟨[], rfl, rfl, fun _ hi => absurd hi (by simp), fun _ hi => absurd hi (by simp),
        fun _ => ⟨rfl, rfl⟩, fun hne => absurd rfl hne⟩
    | cons hd tl =>
      rcases hd with ⟨f, args⟩
      obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
      -- From a closed state (`ds₀ (3, 0) = none`), the only accepted call is `dp.fInit`.
      have hfI : f = dp.fInit := by
        by_contra hne
        by_cases hfL : f = dp.fLookup
        · subst hfL; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
          rw [hclosed] at hopen; cases hopen
        · by_cases hfIn : f = dp.fInsert
          · subst hfIn; obtain ⟨_, _, _, _, _, _, hopen, _⟩ := (rdictModel_fInsert_some_iff hdp).mp hstep
            rw [hclosed] at hopen; cases hopen
          · by_cases hfD : f = dp.fDelete
            · subst hfD; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fDelete_some_iff hdp).mp hstep
              rw [hclosed] at hopen; cases hopen
            · by_cases hfC : f = dp.fClear
              · subst hfC; obtain ⟨_, _, hopen, _⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
                rw [hclosed] at hopen; cases hopen
              · simp [rdictModel, hne, hfL, hfIn, hfD, hfC] at hstep
      subst hfI
      obtain ⟨D, K, bWord, rfl, _, hok, _, rfl, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
      rw [hkb, dictSeedKeys_none, hcb, dictSeed_none] at htl
      have hInv := openModelInv_of_init hok
      obtain ⟨dops, hasClear, rem, htl_eq, hvalid, hnc, hc, hcnt⟩ :=
        accepts_rdictModel_open_decomp hdp tl hInv htl
      let s : RDictSession := ⟨D, K, bWord, dops, hasClear⟩
      obtain ⟨hParams, hblt, hbd, hpriv⟩ := rdictInitOk_to_session_params hmem hok
      have hsOps : s.OpsValid w := by
        intro i hi
        have h := hvalid i hi
        rwa [dictCallerState_open] at h
      have hsValid : s.Valid w isPriv := ⟨hParams, hblt, hbd, hpriv, hsOps⟩
      have hKmin_s : dp.kMin ≤ s.k := hok.2.1
      cases hclr : hasClear with
      | false =>
        obtain ⟨rfl, _, hcap'⟩ := hnc hclr
        refine ⟨[s], ?_, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
        · simp [encodeSessions, RDictSession.encodeOps, s, hclr, htl_eq]
        · simp only [List.length_singleton, List.countP_cons, beq_self_eq_true, ↓reduceIte,
            hcnt, List.countP_nil]
        · intro i hi
          have hi0 : i = 0 := by simpa using hi
          subst hi0
          exact ⟨hsValid, hKmin_s, hok⟩
        · intro i hi; simp at hi
        · intro _ _; exact hcap'
      | true =>
        obtain ⟨hrem_lt, hrem_acc⟩ := hc hclr
        have hrem_le : rem.length ≤ n := by simp at hlen; omega
        obtain ⟨rest, hrest_enc, hrest_len, hrest_val, hrest_clr, _, hrest_last⟩ :=
          ih rem hrem_le rfl hrem_acc
        refine ⟨s :: rest, ?_, ?_, ?_, ?_, (fun h => by cases h), ?_⟩
        · simp only [encodeSessions, List.flatMap_cons, RDictSession.encodeOps, s, hclr,
            ↓reduceIte, List.cons_append, List.append_assoc, htl_eq, hrest_enc]
        · simp only [List.length_cons, List.countP_cons, beq_self_eq_true, ↓reduceIte,
            hcnt, hrest_len]
        · intro i hi
          cases i with
          | zero => exact ⟨hsValid, hKmin_s, hok⟩
          | succ j => exact hrest_val j (by simpa using hi)
        · intro i hi
          cases i with
          | zero => exact hclr
          | succ j => exact hrest_clr j (by simpa using hi)
        · intro _ hlast
          cases rest with
          | nil => simp [s, hclr] at hlast
          | cons r rs =>
            exact hrest_last (List.cons_ne_nil r rs) (by simpa using hlast)

/-- Any accepted log of `Vizing.DS9.rdictModel` from a closed state satisfies `RDictValidOps` with
`K_cap = (# of rdictInit calls) * K` and `K_max = K`, under `PrivCapLe isPriv rdictMemSize K`. -/
theorem modelAccepts_rdictModel_validOps_multi {w C_fail K : ℕ} {dp : RDictProcs}
    (hdp : dp.Distinct) (hmem : dp.memSize = rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)} (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds') :
    RDictValidOps w C_fail dp isPriv (ops.countP (fun c => c.1 == dp.fInit) * K) K ops := by
  obtain ⟨sessions, henc, hlen, hval, hclr, hempty, _⟩ :=
    modelAccepts_rdictModel_sessions hdp hmem hcb hkb ops.length ops le_rfl hclosed hAcc
  cases hss : sessions with
  | nil =>
    exact Or.inl (hempty hss).1
  | cons s0 rest =>
    have hs0_ok : RDictInitOk w dp isPriv s0.D s0.k s0.bWord := by
      simpa [hss] using (hval 0 (by simp [hss])).2.2
    have hK_ge : s0.k ≤ K := by
      have hpr := hs0_ok.2.2.2.2.2.2.2.2.2.2.2.2
      rw [hmem] at hpr
      exact hPrivCap s0.D s0.k hpr
    have hK_pos : K ≠ 0 := by
      have h2 : 2 ≤ s0.k := hs0_ok.1
      omega
    have hCap_le : totalCap sessions ≤ sessions.length * K := by
      have haux : ∀ (l : List RDictSession), (∀ s ∈ l, s.k ≤ K) →
          ∀ acc, l.foldl (fun a s => a + s.k) acc ≤ acc + l.length * K := by
        intro l
        induction l with
        | nil => intro _ acc; simp
        | cons x xs ihx =>
          intro hall acc
          simp only [List.foldl_cons, List.length_cons]
          have h1 := ihx (fun y hy => hall y (List.mem_cons_of_mem x hy)) (acc + x.k)
          have hx : x.k ≤ K := hall x List.mem_cons_self
          nlinarith
      have hall : ∀ s ∈ sessions, s.k ≤ K := by
        intro s hs
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
        have hpr := (hval i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hmem] at hpr
        exact hPrivCap _ _ hpr
      simpa [totalCap] using haux sessions hall 0
    refine Or.inr ⟨Nat.log 2 K, sessions, henc, ?_, ?_, Nat.pow_log_le_self 2 hK_pos⟩
    · refine ⟨fun i hi => (hval i hi).1, fun i hi => Or.inr ?_, fun i hi => ?_, ?_⟩
      · exact le_trans hKmin (Nat.pow_le_pow_left (hval i hi).2.1 7)
      · have hpr := (hval i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [hmem] at hpr
        exact Nat.log_mono_right (hPrivCap _ _ hpr)
      · intro i₁ i₂ h₁ h₂ hlt hnc
        exfalso
        have htr := hclr i₁ (by omega)
        rw [htr] at hnc; cases hnc
    · rw [← hlen]; exact hCap_le

/-- **Accepted-log validity for `Vizing.DS9.rdictModel` (at most one `rdictInit`)**:
If `ops` is accepted by `Vizing.DS9.rdictModel` from a closed state and contains at most one
`rdictInit` call (whether closed or left open at the end), then `RDictValidOps` holds with
`K_cap = K` and `K_max = K`. -/
theorem modelAccepts_rdictModel_validOps_one {w C_fail K : ℕ} {dp : RDictProcs}
    (hdp : dp.Distinct) (hmem : dp.memSize = rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)} (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hOnce : ops.countP (fun c => c.1 == dp.fInit) ≤ 1) :
    RDictValidOps w C_fail dp isPriv K K ops := by
  have h := modelAccepts_rdictModel_validOps_multi hdp hmem hcb hkb hKmin hPrivCap hclosed hAcc
  rcases h with rfl | ⟨J, sessions, henc, hSV, hCap, hMax⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨J, sessions, henc, hSV, le_trans hCap ?_, hMax⟩
    calc ops.countP (fun c => c.1 == dp.fInit) * K ≤ 1 * K := Nat.mul_le_mul_right K hOnce
      _ = K := one_mul K

/-- If `ops` never calls `dp.fClear`, then `ModelAccepts (rdictModel ...)` forces at most one
`rdictInit` call, giving `RDictValidOps w C_fail dp isPriv K K ops`. -/
theorem modelAccepts_rdictModel_validOps_of_noClear {w C_fail K : ℕ} {dp : RDictProcs}
    (hdp : dp.Distinct) (hmem : dp.memSize = rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)} (hAcc : ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds')
    (hNoClear : ∀ c ∈ ops, c.1 ≠ dp.fClear) :
    RDictValidOps w C_fail dp isPriv K K ops := by
  obtain ⟨sessions, henc, hlen, _, hclr, _, _⟩ :=
    modelAccepts_rdictModel_sessions hdp hmem hcb hkb ops.length ops le_rfl hclosed hAcc
  have hOnce : ops.countP (fun c => c.1 == dp.fInit) ≤ 1 := by
    rw [← hlen]
    by_contra hgt
    have h2 : 1 < sessions.length := by omega
    have hc0 : sessions[0].hasClear = true := hclr 0 h2
    have hmemC : (dp.fClear, [sessions[0].D]) ∈ encodeSessions dp sessions := by
      refine List.mem_flatMap.mpr ⟨sessions[0], List.getElem_mem (by omega), ?_⟩
      simp [RDictSession.encodeOps, hc0]
    have hmemC' : (dp.fClear, [sessions[0].D]) ∈ ops := by
      have : ∀ l, l = encodeSessions dp sessions → (dp.fClear, [sessions[0].D]) ∈ l := by
        rintro _ rfl; exact hmemC
      exact this ops henc
    exact hNoClear _ hmemC' rfl
  exact modelAccepts_rdictModel_validOps_one hdp hmem hcb hkb hKmin hPrivCap hclosed hAcc hOnce


end Vizing.DictWrap
