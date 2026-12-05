module

public import Vizing.DS9.DictOracle
public import Vizing.Prob.OracleLog

/-!
# Optional color-bound invariant for `rdictModel`

When `RDictProcs.colorBound = some κ`, `rdictInit` seeds the tag-`3` bookkeeping cell
`keyDictColors = (3, 4)` with `some κ`, and `rdictInsert` checks `ColorInRange ds k2`
(`k2 ≤ κ`). This file proves the resulting invariant over single steps and accepted call
sequences:

* `dictSeed` accessors (`dictSeed_colors`, `dictSeed_handle`, `dictSeed_cap`, `dictSeed_bWord`,
  `dictSeed_of_tag_lt_three`, `dictCallerState_seed`).
* `ColorInRange` preservation lemmas under caller-key updates and key-preserving transitions.
* `DictColorsBounded ds`: every live caller key `(k1, k2)` (`k1 % 4 < 3`) has `k2 ≤ κ` whenever
  `ds keyDictColors = some κ`, with `dictColorsBounded_empty`, `dictColorsBounded_seed`,
  `rdictModel_dictColorsBounded`, `rdictModel_runSeq_dictColorsBounded`, and
  `rdictModel_accepts_dictColorsBounded`.
* One-step behavior of `keyDictColors` under `rdictModel` for each of the five operations
  (`rdictModel_fInit_colors`, `rdictModel_fLookup_colors`, `rdictModel_fInsert_colors`,
  `rdictModel_fDelete_colors`, `rdictModel_fClear_colors`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `dictSeed` accessors and `dictCallerState` -/

@[simp] theorem dictSeed_none (ds : DictState) : dictSeed none ds = ds := rfl

@[simp] theorem dictSeed_some (κ : ℕ) (ds : DictState) :
    dictSeed (some κ) ds = Function.update ds keyDictColors (some κ) := rfl

theorem dictSeed_apply_of_ne (b : Option ℕ) (ds : DictState) {k : ℕ × ℕ}
    (hk : k ≠ keyDictColors) : dictSeed b ds k = ds k := by
  cases b with
  | none => rfl
  | some κ => simp [dictSeed, Function.update_of_ne hk]

@[simp] theorem dictSeed_colors (b : Option ℕ) (D K bWord : ℕ) :
    dictSeed b (dictOpenState D K bWord) keyDictColors = b := by
  cases b with
  | none => exact dictOpenState_colors D K bWord
  | some κ => simp [dictSeed]

@[simp] theorem dictSeed_handle (b : Option ℕ) (D K bWord : ℕ) :
    dictSeed b (dictOpenState D K bWord) (3, 0) = some D := by
  rw [dictSeed_apply_of_ne b _ (by decide : ((3, 0) : ℕ × ℕ) ≠ keyDictColors)]
  exact dictOpenState_handle D K bWord

@[simp] theorem dictSeed_cap (b : Option ℕ) (D K bWord : ℕ) :
    dictSeed b (dictOpenState D K bWord) (3, 1) = some K := by
  rw [dictSeed_apply_of_ne b _ (by decide : ((3, 1) : ℕ × ℕ) ≠ keyDictColors)]
  exact dictOpenState_cap D K bWord

@[simp] theorem dictSeed_bWord (b : Option ℕ) (D K bWord : ℕ) :
    dictSeed b (dictOpenState D K bWord) (3, 2) = some bWord := by
  rw [dictSeed_apply_of_ne b _ (by decide : ((3, 2) : ℕ × ℕ) ≠ keyDictColors)]
  exact dictOpenState_bWord D K bWord

theorem dictSeed_of_tag_lt_three (b : Option ℕ) (D K bWord : ℕ) {k : ℕ × ℕ} (hk : k.1 % 4 < 3) :
    dictSeed b (dictOpenState D K bWord) k = none := by
  have hne : k ≠ keyDictColors := fun h => by subst h; simp [keyDictColors] at hk
  rw [dictSeed_apply_of_ne b _ hne]
  exact dictOpenState_of_tag_lt_three D K bWord hk

theorem dictCallerState_seed (b : Option ℕ) (D K bWord : ℕ) :
    dictCallerState (dictSeed b (dictOpenState D K bWord)) = DictState.empty := by
  funext k
  unfold dictCallerState
  split_ifs with hk
  · exact dictSeed_of_tag_lt_three b D K bWord hk
  · rfl

/-! ### `ColorInRange` helpers -/

theorem colorInRange_of_none {ds : DictState} (h : ds keyDictColors = none) (k2 : ℕ) :
    ColorInRange ds k2 := fun _ hsome => by
  rw [h] at hsome; cases hsome

theorem colorInRange_of_eq_colors {ds ds' : DictState} {k2 : ℕ}
    (heq : ds' keyDictColors = ds keyDictColors) (h : ColorInRange ds k2) :
    ColorInRange ds' k2 := fun κ hκ => h κ (heq ▸ hκ)

theorem colorInRange_update_of_tag_lt_three {ds : DictState} {k : ℕ × ℕ}
    (hk : k.1 % 4 < 3) (v : Option ℕ) (k2 : ℕ) :
    ColorInRange (Function.update ds k v) k2 ↔ ColorInRange ds k2 := by
  have hne : keyDictColors ≠ k := fun h => by subst h; simp [keyDictColors] at hk
  simp only [ColorInRange, Function.update_of_ne hne]

/-! ### `DictColorsBounded` invariant -/

/-- Every live caller key `(k1, k2)` (`k1 % 4 < 3`) has second key part `k2 ≤ κ` whenever the
dictionary state records color bound `ds keyDictColors = some κ`. -/
def DictColorsBounded (ds : DictState) : Prop :=
  ∀ κ, ds keyDictColors = some κ → ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k ≠ none → k.2 ≤ κ

theorem dictColorsBounded_empty : DictColorsBounded DictState.empty :=
  fun _ h => by cases h

theorem dictColorsBounded_seed (b : Option ℕ) (D K bWord : ℕ) :
    DictColorsBounded (dictSeed b (dictOpenState D K bWord)) :=
  fun _ _ _ hk hne => absurd (dictSeed_of_tag_lt_three b D K bWord hk) hne

/-- Any single accepted step of `rdictModel` preserves `DictColorsBounded`. -/
theorem rdictModel_dictColorsBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds ds' : DictState} {f u : ℕ} {args : List ℕ}
    (hstep : rdictModel w dp isPriv ds f args = some (u, ds'))
    (hbound : DictColorsBounded ds) : DictColorsBounded ds' := by
  unfold rdictModel at hstep
  split_ifs at hstep with hfInit hfLookup hfInsert hfDelete hfClear
  · -- Init
    match args with
    | [D, K, bWord] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      intro κ hκ k hk hne
      have hne_k : k ≠ keyDictKeys := fun h => by subst h; simp [keyDictKeys] at hk
      have hne_c : keyDictColors ≠ keyDictKeys := by decide
      cases hb : dp.keyBound with
      | none =>
        rw [hb, dictSeedKeys_none] at hκ hne
        exact dictColorsBounded_seed dp.colorBound D K bWord κ hκ k hk hne
      | some B =>
        rw [hb] at hκ hne
        simp only [dictSeedKeys, Function.update_of_ne hne_c, Function.update_of_ne hne_k] at hκ hne
        exact dictColorsBounded_seed dp.colorBound D K bWord κ hκ k hk hne
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Lookup
    match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      cases hval : ds (k1, k2) with
      | none =>
        rw [hval] at hstep
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hbound
      | some v =>
        rw [hval] at hstep
        dsimp only at hstep
        split_ifs at hstep with hv
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hbound
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Insert
    match args with
    | [D, k1, k2, v] =>
      dsimp only at hstep
      cases hD : ds (3, 0) with
      | none => rw [hD] at hstep; cases hstep
      | some D' =>
        rw [hD] at hstep
        cases hK : ds (3, 1) with
        | none => rw [hK] at hstep; cases hstep
        | some K =>
          rw [hK] at hstep
          dsimp only at hstep
          split_ifs at hstep with hcond
          rcases Option.some.inj hstep with ⟨_, rfl⟩
          rcases hcond with ⟨_, htag, _, _, _, hcr, _, _⟩
          have hne_col : keyDictColors ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h
            simp only [keyDictColors] at h1
            omega
          intro κ hκ k hk hne
          rw [Function.update_of_ne hne_col] at hκ
          by_cases hkeq : k = (k1, k2)
          · subst hkeq
            exact hcr κ hκ
          · rw [Function.update_of_ne hkeq] at hne
            exact hbound κ hκ k hk hne
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Delete
    match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have htag : k1 % 4 < 3 := hcond.2.1
      have hne_col : keyDictColors ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h
        simp only [keyDictColors] at h1
        omega
      intro κ hκ k hk hne
      rw [Function.update_of_ne hne_col] at hκ
      by_cases hkeq : k = (k1, k2)
      · subst hkeq; simp at hne
      · rw [Function.update_of_ne hkeq] at hne
        exact hbound κ hκ k hk hne
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Clear
    match args with
    | [D] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      exact dictColorsBounded_empty
    | [] | _ :: _ :: _ => cases hstep

/-- Any accepted call sequence under `DictModel.runSeq` of `rdictModel` preserves
`DictColorsBounded`. -/
theorem rdictModel_runSeq_dictColorsBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hseq : (rdictModel w dp isPriv).runSeq ds ops = some ds')
    (hbound : DictColorsBounded ds) : DictColorsBounded ds' := by
  induction ops generalizing ds with
  | nil =>
    simp only [DictModel.runSeq, Option.some.injEq] at hseq
    subst hseq
    exact hbound
  | cons op rest ih =>
    simp only [DictModel.runSeq] at hseq
    cases hstep : rdictModel w dp isPriv ds op.1 op.2 with
    | none => rw [hstep] at hseq; cases hseq
    | some res =>
      rw [hstep] at hseq
      exact ih hseq (rdictModel_dictColorsBounded hstep hbound)

/-- Any call sequence accepted via `ModelAccepts` of `rdictModel` preserves `DictColorsBounded`. -/
theorem rdictModel_accepts_dictColorsBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hacc : ModelAccepts (rdictModel w dp isPriv) ds ops ds')
    (hbound : DictColorsBounded ds) : DictColorsBounded ds' :=
  rdictModel_runSeq_dictColorsBounded hacc hbound

/-! ### Effect of one accepted step on `keyDictColors` -/

theorem rdictModel_fInit_colors {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fInit args = some (u, ds')) :
    ds' keyDictColors = dp.colorBound := by
  obtain ⟨D, K, bWord, _, _, _, _, _, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
  have hne : keyDictColors ≠ keyDictKeys := by decide
  cases hb : dp.keyBound with
  | none =>
    rw [dictSeedKeys_none]
    exact dictSeed_colors dp.colorBound D K bWord
  | some B =>
    simp only [dictSeedKeys, Function.update_of_ne hne]
    exact dictSeed_colors dp.colorBound D K bWord

theorem rdictModel_fLookup_colors {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fLookup args = some (u, ds')) :
    ds' keyDictColors = ds keyDictColors := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
  rfl

theorem rdictModel_fInsert_colors {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fInsert args = some (u, ds')) :
    ds' keyDictColors = ds keyDictColors := by
  obtain ⟨_, _, k1, k2, _, _, _, _, htag, _, _, _, _, _, _, _, rfl⟩ :=
    (rdictModel_fInsert_some_iff hdp).mp hstep
  have hne : keyDictColors ≠ (k1, k2) := fun h => by
    have h1 := congrArg Prod.fst h
    simp only [keyDictColors] at h1
    omega
  exact Function.update_of_ne hne _ ds

theorem rdictModel_fDelete_colors {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fDelete args = some (u, ds')) :
    ds' keyDictColors = ds keyDictColors := by
  obtain ⟨_, k1, k2, _, _, htag, _, _, _, rfl⟩ :=
    (rdictModel_fDelete_some_iff hdp).mp hstep
  have hne : keyDictColors ≠ (k1, k2) := fun h => by
    have h1 := congrArg Prod.fst h
    simp only [keyDictColors] at h1
    omega
  exact Function.update_of_ne hne _ ds

theorem rdictModel_fClear_colors {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fClear args = some (u, ds')) :
    ds' keyDictColors = none := by
  obtain ⟨_, _, _, _, rfl⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
  rfl

/-! ### Preservation of `ds keyDictColors = none` when `dp.colorBound = none` -/

/-- When `dp.colorBound = none`, every accepted step of `rdictModel` preserves
`ds keyDictColors = none`. -/
theorem rdictModel_colors_none_preserved {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hcb : dp.colorBound = none) {ds ds' : DictState} {f u : ℕ} {args : List ℕ}
    (hstep : rdictModel w dp isPriv ds f args = some (u, ds'))
    (hnone : ds keyDictColors = none) : ds' keyDictColors = none := by
  unfold rdictModel at hstep
  split_ifs at hstep with hfInit hfLookup hfInsert hfDelete hfClear
  · match args with
    | [D, K, bWord] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have hne : keyDictColors ≠ keyDictKeys := by decide
      cases hb : dp.keyBound with
      | none =>
        rw [dictSeedKeys_none, dictSeed_colors, hcb]
      | some B =>
        simp only [dictSeedKeys, Function.update_of_ne hne]
        rw [dictSeed_colors, hcb]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      cases hval : ds (k1, k2) with
      | none =>
        rw [hval] at hstep
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hnone
      | some v =>
        rw [hval] at hstep
        dsimp only at hstep
        split_ifs at hstep with hv
        rcases Option.some.inj hstep with ⟨_, rfl⟩
        exact hnone
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2, v] =>
      dsimp only at hstep
      cases hD : ds (3, 0) with
      | none => rw [hD] at hstep; cases hstep
      | some D' =>
        rw [hD] at hstep
        cases hK : ds (3, 1) with
        | none => rw [hK] at hstep; cases hstep
        | some K =>
          rw [hK] at hstep
          dsimp only at hstep
          split_ifs at hstep with hcond
          rcases Option.some.inj hstep with ⟨_, rfl⟩
          have htag : k1 % 4 < 3 := hcond.2.1
          have hne : keyDictColors ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h; simp only [keyDictColors] at h1; omega
          rw [Function.update_of_ne hne, hnone]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have htag : k1 % 4 < 3 := hcond.2.1
      have hne : keyDictColors ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h; simp only [keyDictColors] at h1; omega
      rw [Function.update_of_ne hne, hnone]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      rfl
    | [] | _ :: _ :: _ => cases hstep

/-- When `dp.colorBound = none`, every accepted sequence of `rdictModel` preserves
`ds keyDictColors = none`. -/
theorem rdictModel_runSeq_colors_none {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hcb : dp.colorBound = none) {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hseq : (rdictModel w dp isPriv).runSeq ds ops = some ds')
    (hnone : ds keyDictColors = none) : ds' keyDictColors = none := by
  induction ops generalizing ds with
  | nil =>
    simp only [DictModel.runSeq, Option.some.injEq] at hseq
    subst hseq
    exact hnone
  | cons op rest ih =>
    simp only [DictModel.runSeq] at hseq
    cases hstep : rdictModel w dp isPriv ds op.1 op.2 with
    | none => rw [hstep] at hseq; cases hseq
    | some res =>
      rw [hstep] at hseq
      exact ih hseq (rdictModel_colors_none_preserved hcb hstep hnone)

/-- When `dp.colorBound = none`, any `OMeets` judgment under `rdictOracle w dp isPriv`
automatically preserves `ds keyDictColors = none`. -/
theorem OMeets.rdictOracle_preserves_colors_none {α : Type*} {w : ℕ} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {p : Program} {f : ℕ} {S : OSpec DictState α}
    (hcb : dp.colorBound = none)
    (hM : OMeets (rdictOracle w dp isPriv) w p f S) :
    OMeets (rdictOracle w dp isPriv) w p f
      ⟨fun x args ds => ⌜ds keyDictColors = none⌝ * S.pre x args ds,
       fun x args ds v ds' => ⌜ds' keyDictColors = none⌝ * S.post x args ds v ds'⟩ := by
  unfold OMeets at hM ⊢
  cases hO : (rdictOracle w dp isPriv).call f with
  | some fn =>
    simp only [hO] at hM ⊢
    have hfn : fn = fun ds args => rdictModel w dp isPriv ds f args := by
      unfold rdictOracle Oracle.ofModel at hO
      dsimp only at hO
      split_ifs at hO
      exact (Option.some.inj hO).symm
    intro x args ds h hf c hpre hdisj hok mem hin hmem hargs
    obtain ⟨hnone, hpre'⟩ := Assn.pure_mul_apply.mp hpre
    obtain ⟨u, ds', hstep, hu, h', c', hpost, hdisj', hin', hok', hc'⟩ :=
      hM x args ds h hf c hpre' hdisj hok mem hin hmem hargs
    have hnone' : ds' keyDictColors = none :=
      rdictModel_colors_none_preserved hcb (hfn ▸ hstep) hnone
    refine ⟨u, ds', hstep, hu, h', c', ?_, hdisj', hin', hok', hc'⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hnone', hpost⟩
  | none =>
    simp only [hO] at hM ⊢
    obtain ⟨body, hproc, htri⟩ := hM
    refine ⟨body, hproc, fun x args ds₀ st ds ω h hf c hpre hdisj hin hok hmem => ?_⟩
    obtain ⟨⟨hρ, hds⟩, hpre₁⟩ := Assn.pure_mul_apply.mp hpre
    subst hds
    obtain ⟨hnone, hpre'⟩ := Assn.pure_mul_apply.mp hpre₁
    have hpre0 : (⌜st.regs = argRegs args ∧ ds = ds⌝ * S.pre x args ds) h c :=
      Assn.pure_mul_apply.mpr ⟨⟨hρ, rfl⟩, hpre'⟩
    obtain ⟨o, st', ds', k, h', c', hrun, hpost, hdisj', hin', hok', hk⟩ :=
      htri x args ds st ds ω h hf c hpre0 hdisj hin hok hmem
    obtain ⟨ops, hacc, _⟩ := runsO_ofModel_to_withLog hrun []
    have hnone' : ds' keyDictColors = none :=
      rdictModel_runSeq_colors_none hcb hacc hnone
    refine ⟨o, st', ds', k, h', c', hrun, ?_, hdisj', hin', hok', hk⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hnone', hpost⟩

end Vizing.DS9
