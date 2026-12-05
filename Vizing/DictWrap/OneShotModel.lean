module

public import Vizing.DictWrap.AcceptValid
public import Vizing.Prob.OTail
import Vizing.DS9.DictKeys
import Mathlib.Tactic

/-!
# One-shot single-session dictionary model (`OneShotModel.lean`)

`Vizing.DS9.rdictModel` resets `(3, 0)` to `none` on `rdictClear`, which means `ModelAccepts` alone
cannot rule out repeated `[rdictInit, rdictClear, rdictInit, ...]` cycles. This file defines a
one-shot single-session refinement `rdictModelOnce` using tag-3 bookkeeping key `(3, 3)`
(`keyDictUsed`):

* On `rdictLookup`, `rdictInsert`, and `rdictDelete`, `rdictModelOnce` is **identical** to
  `Vizing.DS9.rdictModel` (`rdictModelOnce_eq_rdictModel`).
* On `rdictInit`, `rdictModelOnce` checks `ds (3, 0) = none ∧ ds (3, 3) = none` and sets
  `(3, 3) ↦ some 1`.
* On `rdictClear`, `rdictModelOnce` transitions to `dictUsedClosedState` (keeping `(3, 3) ↦ some 1`),
  so no second `rdictInit` can ever be accepted.

Main results:
* `callerAgreeModel_rdictModelOnce`: `rdictModelOnce` agrees with `rdictPlainModel` on caller keys.
* `modelAccepts_rdictModelOnce_validOps`: `ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds'`
  from a closed state unconditionally implies `RDictValidOps w C_fail dp isPriv K K ops` (0 or 1
  session, open or closed at the end, including `ops = []` with `K = 0`).
* `rdict{Init,Lookup,Insert,Delete,Clear}_omeets_once`: pure oracle specs under `rdictOracleOnce`.
* `OMeets.rdictOracle_to_once`, `OMeetsP.rdictOracle_to_once`, `OMeetsTail.rdictOracle_to_once`:
  any procedure proved under `Vizing.DS9.rdictOracle` that never reaches `dp.fInit` or `dp.fClear`
  (which includes every procedure in `DS9`, `FanProg`, `Sec7`, `Sec8`, `Extend`, `Sec10`, `AppC`)
  transfers verbatim to `rdictOracleOnce`.
-/

@[expose] public section

open WordRAM WordRAM.Sep Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### 3. One-shot single-session model `rdictModelOnce` (unconditional `RDictValidOps`) -/

/-- Tag-3 bookkeeping key `(3, 3)` recording that the single dictionary session has been opened
(set to `some 1` by `rdictInit`, preserved by all operations including `rdictClear`). -/
def keyDictUsed : ℕ × ℕ := (3, 3)

/-- Open state of `rdictModelOnce`: `dictOpenState D K bWord` with `(3, 3) ↦ some 1`. -/
def dictUsedOpenState (D K bWord : ℕ) : Vizing.DS9.DictState :=
  Function.update (dictOpenState D K bWord) keyDictUsed (some 1)

/-- Permanently closed state of `rdictModelOnce` after `rdictClear`: all keys `none` except
`(3, 3) ↦ some 1`, preventing a second `rdictInit`. -/
def dictUsedClosedState : Vizing.DS9.DictState :=
  Function.update Vizing.DS9.DictState.empty keyDictUsed (some 1)

/-- One-shot single-session refinement of `Vizing.DS9.rdictModel`:
* Identical to `Vizing.DS9.rdictModel` on `rdictLookup`, `rdictInsert`, and `rdictDelete`.
* `rdictInit(D, K, bWord)` additionally checks `ds (3, 3) = none` and sets `(3, 3) ↦ some 1`.
* `rdictClear(D)` transitions to `dictUsedClosedState` (keeping `(3, 3) ↦ some 1`), so a second
  `rdictInit` is rejected and `ModelAccepts` unconditionally guarantees at most one session. -/
noncomputable def rdictModelOnce (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    DictModel Vizing.DS9.DictState :=
  open Classical in
  fun ds f args =>
    if f = dp.fInit then
      match args with
      | [D, K, bWord] =>
        if ds (3, 0) = none ∧ ds (3, 3) = none ∧ RDictInitOk w dp isPriv D K bWord then
          some (0, dictUsedOpenState D K bWord)
        else none
      | _ => none
    else if f = dp.fClear then
      match args with
      | [D] =>
        if ds (3, 0) = some D then
          some (0, dictUsedClosedState)
        else none
      | _ => none
    else
      rdictModel w dp isPriv ds f args

/-- Oracle built from `rdictModelOnce`. -/
noncomputable def rdictOracleOnce (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    Oracle Vizing.DS9.DictState :=
  Oracle.ofModel dp.isHash isPriv (rdictModelOnce w dp isPriv)

@[simp] theorem rdictOracleOnce_isPriv (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    (rdictOracleOnce w dp isPriv).isPriv = isPriv := rfl

theorem rdictModelOnce_eq_rdictModel {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds : Vizing.DS9.DictState} {f : ℕ} {args : List ℕ}
    (hI : f ≠ dp.fInit) (hC : f ≠ dp.fClear) :
    rdictModelOnce w dp isPriv ds f args = rdictModel w dp isPriv ds f args := by
  simp [rdictModelOnce, hI, hC]

theorem dictCallerState_usedOpen (D K bWord : ℕ) :
    dictCallerState (dictUsedOpenState D K bWord) = Vizing.DS9.DictState.empty := by
  funext k
  unfold dictCallerState dictUsedOpenState keyDictUsed
  split_ifs with hk
  · have hne : k ≠ (3, 3) := fun h => by subst h; omega
    rw [Function.update_of_ne hne]
    exact dictOpenState_of_tag_lt_three D K bWord hk
  · rfl

theorem dictCallerState_usedClosed :
    dictCallerState dictUsedClosedState = Vizing.DS9.DictState.empty := by
  funext k
  unfold dictCallerState dictUsedClosedState keyDictUsed
  split_ifs with hk
  · have hne : k ≠ (3, 3) := fun h => by subst h; omega
    rw [Function.update_of_ne hne]
  · rfl

theorem callerAgreeModel_rdictModelOnce {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (isPriv : ℕ → Bool) :
    CallerAgreeModel w dp (rdictModelOnce w dp isPriv) := by
  intro ds₁ ds₂ f vs u₁ ds₁' u₂ ds₂' hRel hM₁ hM₂
  by_cases hfI : f = dp.fInit
  · subst hfI
    unfold rdictModelOnce at hM₂
    simp only [↓reduceIte] at hM₂
    cases vs with
    | nil => simp at hM₂
    | cons D r1 =>
      cases r1 with
      | nil => simp at hM₂
      | cons K r2 =>
        cases r2 with
        | nil => simp at hM₂
        | cons bWord r3 =>
          cases r3 with
          | nil =>
            dsimp only at hM₂
            split_ifs at hM₂ with hcond
            rcases Option.some.inj hM₂ with ⟨rfl, rfl⟩
            simp only [rdictPlainModel, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM₁
            rcases hM₁ with ⟨rfl, rfl⟩
            exact ⟨rfl, (dictCallerState_usedOpen D K bWord).symm⟩
          | cons _ _ => simp at hM₂
  · by_cases hfC : f = dp.fClear
    · subst hfC
      unfold rdictModelOnce at hM₂
      simp only [hfI, ↓reduceIte] at hM₂
      cases vs with
      | nil => simp at hM₂
      | cons D r1 =>
        cases r1 with
        | nil =>
          dsimp only at hM₂
          split_ifs at hM₂ with hcond
          rcases Option.some.inj hM₂ with ⟨rfl, rfl⟩
          simp only [rdictPlainModel, hfI, hdp.2.2.2.2.2.2.1.symm, hdp.2.2.2.2.2.2.2.2.1.symm,
            hdp.2.2.2.2.2.2.2.2.2.symm, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hM₁
          rcases hM₁ with ⟨rfl, rfl⟩
          exact ⟨rfl, dictCallerState_usedClosed.symm⟩
        | cons _ _ => simp at hM₂
    · rw [rdictModelOnce_eq_rdictModel hfI hfC] at hM₂
      exact callerAgreeModel_rdictModel hdp isPriv ds₁ ds₂ f vs u₁ ds₁' u₂ ds₂' hRel hM₁ hM₂

private theorem rdictModelOnce_preserves_used {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : Vizing.DS9.DictState} {f u : ℕ} {args : List ℕ}
    (hused : ds (3, 3) = some 1)
    (hstep : rdictModelOnce w dp isPriv ds f args = some (u, ds')) :
    ds' (3, 3) = some 1 ∧ f ≠ dp.fInit := by
  by_cases hfI : f = dp.fInit
  · subst hfI
    unfold rdictModelOnce at hstep
    simp only [↓reduceIte] at hstep
    cases args with
    | nil => simp at hstep
    | cons D r1 =>
      cases r1 with
      | nil => simp at hstep
      | cons K r2 =>
        cases r2 with
        | nil => simp at hstep
        | cons bWord r3 =>
          cases r3 with
          | nil =>
            dsimp only at hstep
            split_ifs at hstep with hcond
            rw [hused] at hcond; cases hcond.2.1
          | cons _ _ => simp at hstep
  · refine ⟨?_, hfI⟩
    by_cases hfC : f = dp.fClear
    · subst hfC
      unfold rdictModelOnce at hstep
      simp only [hfI, ↓reduceIte] at hstep
      cases args with
      | nil => simp at hstep
      | cons D r1 =>
        cases r1 with
        | nil =>
          dsimp only at hstep
          split_ifs at hstep with hcond
          rcases Option.some.inj hstep with ⟨rfl, rfl⟩
          simp [dictUsedClosedState, keyDictUsed]
        | cons _ _ => simp at hstep
    · rw [rdictModelOnce_eq_rdictModel hfI hfC] at hstep
      by_cases hfL : f = dp.fLookup
      · subst hfL
        obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
        exact hused
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn
          obtain ⟨_, _, k1, k2, _, _, _, _, htag, _, _, _, _, _, _, _, rfl⟩ :=
            (rdictModel_fInsert_some_iff hdp).mp hstep
          have hne : (3, 3) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
          rw [Function.update_of_ne hne]; exact hused
        · by_cases hfD : f = dp.fDelete
          · subst hfD
            obtain ⟨_, k1, k2, _, _, htag, _, _, _, rfl⟩ :=
              (rdictModel_fDelete_some_iff hdp).mp hstep
            have hne : (3, 3) ≠ (k1, k2) := fun h => by have := congrArg Prod.fst h; omega
            rw [Function.update_of_ne hne]; exact hused
          · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hstep

private theorem rdictModelOnce_no_init_of_used {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} :
    ∀ (ops : List (ℕ × List ℕ)) {ds ds' : Vizing.DS9.DictState},
      ds (3, 3) = some 1 →
      ModelAccepts (rdictModelOnce w dp isPriv) ds ops ds' →
      ops.countP (fun c => c.1 == dp.fInit) = 0 := by
  intro ops
  induction ops with
  | nil => intro _ _ _ _; rfl
  | cons hd tl ih =>
    intro ds ds' hused hAcc
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    obtain ⟨hused₁, hneI⟩ := rdictModelOnce_preserves_used hdp hused hstep
    simp [hneI, ih hused₁ htl]

private theorem rdictModelOnce_step_to_rdictModel {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    {isPriv : ℕ → Bool} {ds₁ ds₂ ds₁' : Vizing.DS9.DictState} {f u : ℕ} {args : List ℕ}
    (hEq : ∀ k, k ≠ (3, 3) → ds₁ k = ds₂ k)
    (hstep : rdictModelOnce w dp isPriv ds₁ f args = some (u, ds₁')) :
    ∃ ds₂', rdictModel w dp isPriv ds₂ f args = some (u, ds₂') ∧
      ∀ k, k ≠ (3, 3) → ds₁' k = ds₂' k := by
  have h0 : ds₁ (3, 0) = ds₂ (3, 0) := hEq (3, 0) (by decide)
  have h1 : ds₁ (3, 1) = ds₂ (3, 1) := hEq (3, 1) (by decide)
  by_cases hfI : f = dp.fInit
  · subst hfI
    unfold rdictModelOnce at hstep; simp only [↓reduceIte] at hstep
    cases args with
    | nil => simp at hstep
    | cons D r1 =>
      cases r1 with
      | nil => simp at hstep
      | cons K r2 =>
        cases r2 with
        | nil => simp at hstep
        | cons bWord r3 =>
          cases r3 with
          | nil =>
            dsimp only at hstep
            split_ifs at hstep with hcond
            rcases Option.some.inj hstep with ⟨rfl, rfl⟩
            refine ⟨dictOpenState D K bWord,
              rdictModel_fInit_some_iff.mpr
                ⟨D, K, bWord, rfl, h0 ▸ hcond.1, hcond.2.2, keyBoundFits_of_none hkb, rfl,
                  by rw [hkb, dictSeedKeys_none, hcb, dictSeed_none]⟩,
              fun k hk => ?_⟩
            unfold dictUsedOpenState keyDictUsed
            rw [Function.update_of_ne hk]
          | cons _ _ => simp at hstep
  · by_cases hfC : f = dp.fClear
    · subst hfC
      unfold rdictModelOnce at hstep; simp only [hfI, ↓reduceIte] at hstep
      cases args with
      | nil => simp at hstep
      | cons D r1 =>
        cases r1 with
        | nil =>
          dsimp only at hstep
          split_ifs at hstep with hcond
          rcases Option.some.inj hstep with ⟨rfl, rfl⟩
          refine ⟨Vizing.DS9.DictState.empty,
            (rdictModel_fClear_some_iff hdp).mpr ⟨D, rfl, h0 ▸ hcond, rfl, rfl⟩,
            fun k hk => ?_⟩
          unfold dictUsedClosedState keyDictUsed
          rw [Function.update_of_ne hk]
        | cons _ _ => simp at hstep
    · rw [rdictModelOnce_eq_rdictModel hfI hfC] at hstep
      by_cases hfL : f = dp.fLookup
      · subst hfL
        obtain ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, hres⟩ :=
          (rdictModel_fLookup_some_iff hdp).mp hstep
        have hne : (k1, k2) ≠ (3, 3) := fun h => by have := congrArg Prod.fst h; omega
        have hkv : ds₁' (k1, k2) = ds₂ (k1, k2) := hEq _ hne
        rw [hkv] at hres
        exact ⟨ds₂, (rdictModel_fLookup_some_iff hdp).mpr
          ⟨D, k1, k2, rfl, h0 ▸ hopen, htag, hk1, hk2, rfl, hres⟩, hEq⟩
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn
          obtain ⟨D, K, k1, k2, v, rfl, hopen, hcap, htag, hk1, hk2, hv, hcr, hkr, hlive, rfl, rfl⟩ :=
            (rdictModel_fInsert_some_iff hdp).mp hstep
          have hcr₂ : ColorInRange ds₂ k2 :=
            colorInRange_of_eq_colors (hEq keyDictColors (by decide)).symm hcr
          have hkr₂ : KeyInRange ds₂ k1 :=
            keyInRange_of_eq_keys (hEq keyDictKeys (by decide)).symm hkr
          have hlive₂ : LiveTagCardLe (Function.update ds₂ (k1, k2) (some v)) (k1 % 4) (K / 8) := by
            obtain ⟨keys, hnd, hlen, hmem⟩ := hlive
            refine ⟨keys, hnd, hlen, fun p hp hne => hmem p hp ?_⟩
            by_cases hpk : p = (k1, k2)
            · subst hpk; simp
            · have hp33 : p ≠ (3, 3) := fun h => by subst h; omega
              rw [Function.update_of_ne hpk] at hne ⊢
              rwa [hEq p hp33]
          refine ⟨Function.update ds₂ (k1, k2) (some v),
            (rdictModel_fInsert_some_iff hdp).mpr
              ⟨D, K, k1, k2, v, rfl, h0 ▸ hopen, h1 ▸ hcap, htag, hk1, hk2, hv, hcr₂, hkr₂, hlive₂, rfl, rfl⟩,
            fun p hp => ?_⟩
          by_cases hpk : p = (k1, k2)
          · subst hpk; simp
          · rw [Function.update_of_ne hpk, Function.update_of_ne hpk]; exact hEq p hp
        · by_cases hfD : f = dp.fDelete
          · subst hfD
            obtain ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, rfl⟩ :=
              (rdictModel_fDelete_some_iff hdp).mp hstep
            refine ⟨Function.update ds₂ (k1, k2) none,
              (rdictModel_fDelete_some_iff hdp).mpr
                ⟨D, k1, k2, rfl, h0 ▸ hopen, htag, hk1, hk2, rfl, rfl⟩,
              fun p hp => ?_⟩
            by_cases hpk : p = (k1, k2)
            · subst hpk; simp
            · rw [Function.update_of_ne hpk, Function.update_of_ne hpk]; exact hEq p hp
          · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hstep

/-- Every log accepted by `rdictModelOnce` from a fresh state (`ds₀ (3, 0) = none`,
`ds₀ (3, 3) = none`) is also accepted by `Vizing.DS9.rdictModel` and contains at most one
`rdictInit` call. -/
theorem modelAccepts_rdictModelOnce_to_rdictModel {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    {isPriv : ℕ → Bool} {ds₀ ds' : Vizing.DS9.DictState} {ops : List (ℕ × List ℕ)}
    (hAcc : ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds') :
    (∃ ds'', ModelAccepts (rdictModel w dp isPriv) ds₀ ops ds'') ∧
    (ds₀ (3, 0) = none → ops.countP (fun c => c.1 == dp.fInit) ≤ 1) := by
  have h1 : ∀ (l : List (ℕ × List ℕ)) (d₁ d₂ d₁' : Vizing.DS9.DictState),
      (∀ k, k ≠ (3, 3) → d₁ k = d₂ k) →
      ModelAccepts (rdictModelOnce w dp isPriv) d₁ l d₁' →
      ∃ d₂', ModelAccepts (rdictModel w dp isPriv) d₂ l d₂' := by
    intro l
    induction l with
    | nil => intro d₁ d₂ _ _ _; exact ⟨d₂, ModelAccepts.nil d₂⟩
    | cons hd tl ih =>
      intro d₁ d₂ d₁' hEq hA
      obtain ⟨u, d₁₁, hst, htl⟩ := ModelAccepts.cons_iff.mp hA
      obtain ⟨d₂₁, hst₂, hEq₁⟩ := rdictModelOnce_step_to_rdictModel hdp hcb hkb hEq hst
      obtain ⟨d₂', htl₂⟩ := ih d₁₁ d₂₁ d₁' hEq₁ htl
      exact ⟨d₂', ModelAccepts.cons hst₂ htl₂⟩
  refine ⟨h1 ops ds₀ ds₀ ds' (fun _ _ => rfl) hAcc, fun hclosed => ?_⟩
  cases ops with
  | nil => simp
  | cons hd tl =>
    rcases hd with ⟨f, args⟩
    obtain ⟨u, ds₁, hstep, htl⟩ := ModelAccepts.cons_iff.mp hAcc
    by_cases hfI : f = dp.fInit
    · subst hfI
      unfold rdictModelOnce at hstep; simp only [↓reduceIte] at hstep
      cases args with
      | nil => simp at hstep
      | cons D r1 =>
        cases r1 with
        | nil => simp at hstep
        | cons K r2 =>
          cases r2 with
          | nil => simp at hstep
          | cons bWord r3 =>
            cases r3 with
            | nil =>
              dsimp only at hstep
              split_ifs at hstep with hcond
              rcases Option.some.inj hstep with ⟨rfl, rfl⟩
              have hused₁ : dictUsedOpenState D K bWord (3, 3) = some 1 := by
                simp [dictUsedOpenState, keyDictUsed]
              have hcnt0 := rdictModelOnce_no_init_of_used hdp tl hused₁ htl
              simp [hcnt0]
            | cons _ _ => simp at hstep
    · obtain ⟨ds₂₁, hst₂, _⟩ :=
        rdictModelOnce_step_to_rdictModel hdp hcb hkb (fun _ _ => rfl) hstep
      exfalso
      by_cases hfL : f = dp.fLookup
      · subst hfL; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hst₂
        rw [hclosed] at hopen; cases hopen
      · by_cases hfIn : f = dp.fInsert
        · subst hfIn; obtain ⟨_, _, _, _, _, _, hopen, _⟩ := (rdictModel_fInsert_some_iff hdp).mp hst₂
          rw [hclosed] at hopen; cases hopen
        · by_cases hfD : f = dp.fDelete
          · subst hfD; obtain ⟨_, _, _, _, hopen, _⟩ := (rdictModel_fDelete_some_iff hdp).mp hst₂
            rw [hclosed] at hopen; cases hopen
          · by_cases hfC : f = dp.fClear
            · subst hfC; obtain ⟨_, _, hopen, _⟩ := (rdictModel_fClear_some_iff hdp).mp hst₂
              rw [hclosed] at hopen; cases hopen
            · simp [rdictModel, hfI, hfL, hfIn, hfD, hfC] at hst₂

/-- **Unconditional accepted-log validity for `rdictModelOnce`**:
If `ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds'` holds from a closed state (`ds₀ (3, 0) =
none`), then `RDictValidOps w C_fail dp isPriv K K ops` holds unconditionally (0 or 1 session, open
or closed at the end, including `ops = []` with `K = 0` when `isPriv = fun _ => false`). -/
theorem modelAccepts_rdictModelOnce_validOps {w C_fail K : ℕ} {dp : RDictProcs}
    (hdp : dp.Distinct) (hmem : dp.memSize = rdictMemSize)
    (hcb : dp.colorBound = none) (hkb : dp.keyBound = none)
    (hKmin : 8 * C_fail ≤ dp.kMin ^ 7)
    {isPriv : ℕ → Bool} (hPrivCap : PrivCapLe isPriv rdictMemSize K)
    {ds₀ ds' : Vizing.DS9.DictState} (hclosed : ds₀ (3, 0) = none)
    {ops : List (ℕ × List ℕ)} (hAcc : ModelAccepts (rdictModelOnce w dp isPriv) ds₀ ops ds') :
    RDictValidOps w C_fail dp isPriv K K ops := by
  obtain ⟨⟨ds'', hAccM⟩, hOnce⟩ := modelAccepts_rdictModelOnce_to_rdictModel hdp hcb hkb hAcc
  exact modelAccepts_rdictModel_validOps_one hdp hmem hcb hkb hKmin hPrivCap hclosed hAccM (hOnce hclosed)

/-! ### 4. Pure oracle specifications for `rdictOracleOnce` -/

/-- Specification of `rdictInit(D, K, bWord)` under `rdictOracleOnce`. -/
def rdictInitOnceSpec (w : ℕ) (dp : RDictProcs) (isPriv : ℕ → Bool) :
    OSpec Vizing.DS9.DictState (ℕ × ℕ × ℕ) :=
  OSpec.ofOraclePure
    (fun (D, K, bWord) args ds =>
      args = [D, K, bWord] ∧ ds (3, 0) = none ∧ ds (3, 3) = none ∧
      RDictInitOk w dp isPriv D K bWord)
    (fun (D, K, bWord) _ _ r ds' => r = 0 ∧ ds' = dictUsedOpenState D K bWord)

/-- Specification of `rdictClear(D)` under `rdictOracleOnce`. -/
def rdictClearOnceSpec : OSpec Vizing.DS9.DictState ℕ :=
  OSpec.ofOraclePure
    (fun D args ds => args = [D] ∧ ds (3, 0) = some D)
    (fun _ _ _ r ds' => r = 0 ∧ ds' = dictUsedClosedState)

theorem rdictInit_omeets_once {w : ℕ} {dp : RDictProcs} {p : Program} (isPriv : ℕ → Bool) :
    OMeets (rdictOracleOnce w dp isPriv) w p dp.fInit (rdictInitOnceSpec w dp isPriv) := by
  have hO : (rdictOracleOnce w dp isPriv).call dp.fInit =
      some (fun ds args => rdictModelOnce w dp isPriv ds dp.fInit args) := by
    simp [rdictOracleOnce, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, K, bWord⟩ args ds _ ⟨hargs, h0, h3, hok⟩ => ?_
  subst hargs
  exact ⟨0, dictUsedOpenState D K bWord,
    by simp [rdictModelOnce, h0, h3, hok], Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictLookup_omeets_once {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracleOnce w dp isPriv) w p dp.fLookup (rdictLookupSpec w) := by
  have hO : (rdictOracleOnce w dp isPriv).call dp.fLookup =
      some (fun ds args => rdictModelOnce w dp isPriv ds dp.fLookup args) := by
    simp [rdictOracleOnce, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2⟩ args ds hwords ⟨hargs, hopen, htag, hlt⟩ => ?_
  subst hargs
  rw [rdictModelOnce_eq_rdictModel hdp.1.symm hdp.2.2.2.2.2.2.1]
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  cases hval : ds (k1, k2) with
  | none =>
    exact ⟨0, ds,
      (rdictModel_fLookup_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, by simp [hval]⟩,
      Nat.two_pow_pos w, rfl, by simp [hval], fun _ => by simp [hval]⟩
  | some v =>
    have hv : v + 1 < 2 ^ w := hlt v hval
    exact ⟨v + 1, ds,
      (rdictModel_fLookup_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, by simp [hval, hv]⟩,
      hv, rfl, by simp [hval], fun _ => by simp [hval]⟩

theorem rdictInsert_omeets_once {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracleOnce w dp isPriv) w p dp.fInsert rdictInsertSpec := by
  have hO : (rdictOracleOnce w dp isPriv).call dp.fInsert =
      some (fun ds args => rdictModelOnce w dp isPriv ds dp.fInsert args) := by
    simp [rdictOracleOnce, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2, v⟩ args ds hwords ⟨hargs, hopen, htag, hcr, hkr, K, hK, hlive⟩ => ?_
  subst hargs
  rw [rdictModelOnce_eq_rdictModel hdp.2.1.symm hdp.2.2.2.2.2.2.2.2.1]
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  have hv : v < 2 ^ w := hwords v (by simp)
  exact ⟨0, Function.update ds (k1, k2) (some v),
    (rdictModel_fInsert_some_iff hdp).mpr ⟨D, K, k1, k2, v, rfl, hopen, hK, htag, hk1, hk2, hv, hcr, hkr, hlive, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictDelete_omeets_once {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracleOnce w dp isPriv) w p dp.fDelete rdictDeleteSpec := by
  have hO : (rdictOracleOnce w dp isPriv).call dp.fDelete =
      some (fun ds args => rdictModelOnce w dp isPriv ds dp.fDelete args) := by
    simp [rdictOracleOnce, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun ⟨D, k1, k2⟩ args ds hwords ⟨hargs, hopen, htag⟩ => ?_
  subst hargs
  rw [rdictModelOnce_eq_rdictModel hdp.2.2.1.symm hdp.2.2.2.2.2.2.2.2.2]
  have hk1 : k1 < 2 ^ w := hwords k1 (by simp)
  have hk2 : k2 < 2 ^ w := hwords k2 (by simp)
  exact ⟨0, Function.update ds (k1, k2) none,
    (rdictModel_fDelete_some_iff hdp).mpr ⟨D, k1, k2, rfl, hopen, htag, hk1, hk2, rfl, rfl⟩,
    Nat.two_pow_pos w, rfl, rfl⟩

theorem rdictClear_omeets_once {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct) {p : Program}
    (isPriv : ℕ → Bool) :
    OMeets (rdictOracleOnce w dp isPriv) w p dp.fClear rdictClearOnceSpec := by
  have hO : (rdictOracleOnce w dp isPriv).call dp.fClear =
      some (fun ds args => rdictModelOnce w dp isPriv ds dp.fClear args) := by
    simp [rdictOracleOnce, Oracle.ofModel]
  refine OMeets.of_oracle_pure hO fun D args ds _ ⟨hargs, hopen⟩ => ?_
  subst hargs
  exact ⟨0, dictUsedClosedState,
    by simp [rdictModelOnce, hdp.2.2.2.1.symm, hopen], Nat.two_pow_pos w, rfl, rfl⟩


/-! ### 5. Exact execution congruence and transfer from `rdictOracle` to `rdictOracleOnce` -/

/-- If two oracles over the same state type `σ` have equal `isPriv` and agree on every procedure
reachable from `s`, then `execO` produces the exact same result under both oracles. -/
theorem execO_congr_oracle {σ : Type} {O₁ O₂ : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    (hpriv : O₁.isPriv = O₂.isPriv) :
    ∀ {fuel : ℕ} {s : Stmt} {st : State} {ds : σ},
      s.AllCalls p (fun g => O₁.call g = O₂.call g) →
      execO O₁ w p ω fuel s st ds = execO O₂ w p ω fuel s st ds := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _; rfl
  | succ fuel ih =>
    intro s st ds hall
    cases s with
    | nop => rfl
    | assign r e => simp only [execO, hpriv]
    | store a e => simp only [execO, hpriv]
    | rand r => rfl
    | ret e => simp only [execO, hpriv]
    | seq s t =>
      simp only [execO]
      rw [ih hall.seq_left]
      cases execO O₂ w p ω fuel s st ds with
      | none => rfl
      | some res =>
        rcases res with ⟨o₁, st₁, ds₁, c₁⟩
        cases o₁ with
        | returned v => rfl
        | normal => dsimp only; rw [ih hall.seq_right]
    | cond e s t =>
      simp only [execO, hpriv]
      cases e.evalOut w O₂.isPriv st with
      | none => rfl
      | some v =>
        dsimp only
        split_ifs
        · rw [ih hall.cond_right]
        · rw [ih hall.cond_left]
    | loop e body =>
      simp only [execO, hpriv]
      cases e.evalOut w O₂.isPriv st with
      | none => rfl
      | some v =>
        dsimp only
        split_ifs
        · rfl
        · rw [ih hall.loop_body]
          cases execO O₂ w p ω fuel body st ds with
          | none => rfl
          | some res =>
            rcases res with ⟨o₁, st₁, ds₁, c₁⟩
            cases o₁ with
            | returned u => rfl
            | normal => dsimp only; rw [ih hall]
    | call r f args =>
      simp only [execO, hpriv]
      cases WordRAM.evalArgsOut w O₂.isPriv st args with
      | none => rfl
      | some vs =>
        have hf : O₁.call f = O₂.call f := hall f rfl f .refl
        dsimp only
        rw [hf]
        cases O₂.call f with
        | some fn => rfl
        | none =>
          cases hproc : p.procs[f]? with
          | none => rfl
          | some body =>
            have hbody : body.AllCalls p (fun g => O₁.call g = O₂.call g) :=
              fun g hg h hgh => hall f rfl h ((Program.Reaches.step .refl hproc hg).trans hgh)
            dsimp only
            rw [ih hbody]

theorem runsO_congr_oracle {σ : Type} {O₁ O₂ : Oracle σ} {w : ℕ} {p : Program} {ω : ℕ → Bool}
    (hpriv : O₁.isPriv = O₂.isPriv) {s : Stmt} {st st' : State} {ds ds' : σ}
    {o : Outcome} {c : ℕ} (hall : s.AllCalls p (fun g => O₁.call g = O₂.call g)) :
    RunsO O₁ w p ω s st ds o st' ds' c ↔ RunsO O₂ w p ω s st ds o st' ds' c := by
  unfold RunsO
  constructor <;> rintro ⟨fuel, h⟩ <;> refine ⟨fuel, ?_⟩
  · rwa [← execO_congr_oracle hpriv hall]
  · rwa [execO_congr_oracle hpriv hall]

theorem rdictOracle_call_eq_once {w : ℕ} {dp : RDictProcs} (isPriv : ℕ → Bool) {g : ℕ}
    (hI : g ≠ dp.fInit) (hC : g ≠ dp.fClear) :
    (rdictOracle w dp isPriv).call g = (rdictOracleOnce w dp isPriv).call g := by
  simp only [rdictOracle, rdictOracleOnce, Oracle.ofModel]
  split_ifs
  · congr 1
    funext ds args
    exact (rdictModelOnce_eq_rdictModel hI hC).symm
  · rfl

/-- Transfer `OMeets` from `Vizing.DS9.rdictOracle` to `rdictOracleOnce` for any procedure `f`
that never reaches `dp.fInit` or `dp.fClear`. -/
theorem OMeets.rdictOracle_to_once {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {f : ℕ} {S : OSpec Vizing.DS9.DictState α}
    (hreach : ∀ g, p.Reaches f g → g ≠ dp.fInit ∧ g ≠ dp.fClear)
    (hS : OMeets (rdictOracle w dp isPriv) w p f S) :
    OMeets (rdictOracleOnce w dp isPriv) w p f S := by
  have hf_eq : (rdictOracle w dp isPriv).call f = (rdictOracleOnce w dp isPriv).call f :=
    rdictOracle_call_eq_once isPriv (hreach f .refl).1 (hreach f .refl).2
  unfold OMeets at hS ⊢
  rw [← hf_eq]
  cases hc : (rdictOracle w dp isPriv).call f with
  | some fn => simpa [hc, rdictOracle_isPriv, rdictOracleOnce_isPriv] using hS
  | none =>
    rw [hc] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ st ds ω h hf c hpre hd hin hok hw => ?_⟩
    have hall : body.AllCalls p (fun g =>
        (rdictOracle w dp isPriv).call g = (rdictOracleOnce w dp isPriv).call g) :=
      fun g hg k hgk =>
        let hr := hreach k ((Program.Reaches.step .refl hproc hg).trans hgk)
        rdictOracle_call_eq_once isPriv hr.1 hr.2
    obtain ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩ :=
      ht x args ds₀ st ds ω h hf c hpre hd hin hok hw
    exact ⟨o, st', ds', k, h', c',
      (runsO_congr_oracle (O₁ := rdictOracle w dp isPriv) (O₂ := rdictOracleOnce w dp isPriv)
        rfl hall).mp hrun,
      hq, hd', hin', hok', hk⟩

/-- Transfer `OMeetsP` from `Vizing.DS9.rdictOracle` to `rdictOracleOnce` for any procedure `f`
that never reaches `dp.fInit` or `dp.fClear`. -/
theorem OMeetsP.rdictOracle_to_once {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {f : ℕ} {S : OSpec Vizing.DS9.DictState α}
    {δ : α → List ℕ → Vizing.DS9.DictState → ENNReal}
    (hreach : ∀ g, p.Reaches f g → g ≠ dp.fInit ∧ g ≠ dp.fClear)
    (hS : OMeetsP (rdictOracle w dp isPriv) w p f S δ) :
    OMeetsP (rdictOracleOnce w dp isPriv) w p f S δ := by
  have hf_eq : (rdictOracle w dp isPriv).call f = (rdictOracleOnce w dp isPriv).call f :=
    rdictOracle_call_eq_once isPriv (hreach f .refl).1 (hreach f .refl).2
  unfold OMeetsP at hS ⊢
  rw [← hf_eq]
  cases hc : (rdictOracle w dp isPriv).call f with
  | some fn => simpa [hc, rdictOracle_isPriv, rdictOracleOnce_isPriv] using hS
  | none =>
    rw [hc] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ st ds h hf c hpre hd hin hok hw => ?_⟩
    have hall : body.AllCalls p (fun g =>
        (rdictOracle w dp isPriv).call g = (rdictOracleOnce w dp isPriv).call g) :=
      fun g hg k hgk =>
        let hr := hreach k ((Program.Reaches.step .refl hproc hg).trans hgk)
        rdictOracle_call_eq_once isPriv hr.1 hr.2
    refine le_trans (MeasureTheory.measure_mono ?_) (ht x args ds₀ st ds h hf c hpre hd hin hok hw)
    intro ω hnot ⟨o, st', ds', k, h', c', hrun, hq, hd', hin', hok', hk⟩
    exact hnot ⟨o, st', ds', k, h', c',
      (runsO_congr_oracle (O₁ := rdictOracle w dp isPriv) (O₂ := rdictOracleOnce w dp isPriv)
        rfl hall).mp hrun,
      hq, hd', hin', hok', hk⟩

/-- Transfer `OMeetsTail` from `Vizing.DS9.rdictOracle` to `rdictOracleOnce` for any procedure `f`
that never reaches `dp.fInit` or `dp.fClear`. -/
theorem OMeetsTail.rdictOracle_to_once {α : Type*} {w : ℕ} {p : Program} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {f : ℕ} {S : OSpec Vizing.DS9.DictState α}
    {a b : α → List ℕ → Vizing.DS9.DictState → ℝ}
    (hreach : ∀ g, p.Reaches f g → g ≠ dp.fInit ∧ g ≠ dp.fClear)
    (hS : OMeetsTail (rdictOracle w dp isPriv) w p f S a b) :
    OMeetsTail (rdictOracleOnce w dp isPriv) w p f S a b := by
  have hf_eq : (rdictOracle w dp isPriv).call f = (rdictOracleOnce w dp isPriv).call f :=
    rdictOracle_call_eq_once isPriv (hreach f .refl).1 (hreach f .refl).2
  unfold OMeetsTail at hS ⊢
  rw [← hf_eq]
  cases hc : (rdictOracle w dp isPriv).call f with
  | some fn => simpa [hc, rdictOracle_isPriv, rdictOracleOnce_isPriv] using hS
  | none =>
    rw [hc] at hS
    obtain ⟨body, hproc, ht⟩ := hS
    refine ⟨body, hproc, fun x args ds₀ st ds h hf c hc0 hpre hd hin hok hw δ hδ => ?_⟩
    have hall : body.AllCalls p (fun g =>
        (rdictOracle w dp isPriv).call g = (rdictOracleOnce w dp isPriv).call g) :=
      fun g hg k hgk =>
        let hr := hreach k ((Program.Reaches.step .refl hproc hg).trans hgk)
        rdictOracle_call_eq_once isPriv hr.1 hr.2
    have hcost_eq : ∀ ω,
        costOfO (rdictOracleOnce w dp isPriv) w p body
          (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf ω =
        costOfO (rdictOracle w dp isPriv) w p body
          (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf ω := by
      intro ω
      have hiff : ∀ k,
          OEndsAt (rdictOracleOnce w dp isPriv) w p ω body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf k ↔
          OEndsAt (rdictOracle w dp isPriv) w p ω body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf k := by
        intro k
        constructor <;> rintro ⟨o, st', ds', h', hrun, hq, hd', hin', hok'⟩
        · exact ⟨o, st', ds', h',
            (runsO_congr_oracle (O₁ := rdictOracle w dp isPriv) (O₂ := rdictOracleOnce w dp isPriv)
              rfl hall).mpr hrun,
            hq, hd', hin', hok'⟩
        · exact ⟨o, st', ds', h',
            (runsO_congr_oracle (O₁ := rdictOracle w dp isPriv) (O₂ := rdictOracleOnce w dp isPriv)
              rfl hall).mp hrun,
            hq, hd', hin', hok'⟩
      by_cases hfin : ∃ k, OEndsAt (rdictOracle w dp isPriv) w p ω body
          (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf k
      · obtain ⟨k, hk⟩ := hfin
        rw [costOfO_eq_nat_iff.mpr ((hiff k).mpr hk), costOfO_eq_nat_iff.mpr hk]
      · have hfin' : ¬ ∃ k, OEndsAt (rdictOracleOnce w dp isPriv) w p ω body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf k := by
          rintro ⟨k, hk⟩; exact hfin ⟨k, (hiff k).mp hk⟩
        rw [costOfO_eq_top_iff.mpr hfin', costOfO_eq_top_iff.mpr hfin]
    have hset :
        {ω | ENNReal.ofReal ((1 + δ) * a x args ds₀) ≤
          costOfO (rdictOracleOnce w dp isPriv) w p body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf ω} =
        {ω | ENNReal.ofReal ((1 + δ) * a x args ds₀) ≤
          costOfO (rdictOracle w dp isPriv) w p body
            (fun o _ ds' => S.post x args ds₀ o.value ds') st ds hf ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, hcost_eq]
    rw [hset]
    exact ht x args ds₀ st ds h hf c hc0 hpre hd hin hok hw δ hδ

end Vizing.DictWrap
