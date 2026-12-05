module

public import Vizing.DS9.DictColors

/-!
# Optional key-bound invariant for `rdictModel`

When `RDictProcs.keyBound = some B`, `rdictInit` checks `dp.KeyBoundFits K` (`B ≤ K`) and seeds
the tag-`3` bookkeeping cell `keyDictKeys = (3, 5)` with `some B`, and `rdictInsert` checks
`KeyInRange ds k1` (`k1 < B`). This file proves the resulting invariant over single steps and
accepted call sequences:

* `dictSeedKeys` accessors (`dictSeedKeys_some`, `dictSeedKeys_apply_of_ne`, `dictSeedKeys_keys`,
  `dictSeedKeys_colors`, `dictSeedKeys_handle`, `dictSeedKeys_cap`, `dictSeedKeys_bWord`,
  `dictSeedKeys_of_tag_lt_three`, `dictCallerState_seedKeys`, `dictColorsBounded_seedKeys`).
* `KeyInRange` preservation lemmas under caller-key updates and key-preserving transitions.
* `DictKeysBounded ds`: whenever `ds keyDictKeys = some B`, any recorded capacity `K` satisfies
  `B ≤ K` and every live caller key `(k1, k2)` (`k1 % 4 < 3`) has `k1 < B`, with
  `dictKeysBounded_empty`, `dictKeysBounded_seed`, `rdictModel_dictKeysBounded`,
  `rdictModel_runSeq_dictKeysBounded`, and `rdictModel_accepts_dictKeysBounded`.
* One-step behavior of `keyDictKeys` under `rdictModel` for each of the five operations
  (`rdictModel_fInit_keys`, `rdictModel_fLookup_keys`, `rdictModel_fInsert_keys`,
  `rdictModel_fDelete_keys`, `rdictModel_fClear_keys`).
* Preservation of `ds keyDictKeys = none` when `dp.keyBound = none`
  (`rdictModel_keys_none_preserved`, `rdictModel_runSeq_keys_none`,
  `OMeets.rdictOracle_preserves_keys_none`).
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing.DS9

/-! ### `dictSeedKeys` accessors, `dictCallerState`, and `dictColorsBounded_seedKeys` -/

@[simp] theorem dictSeedKeys_some (B : ℕ) (ds : DictState) :
    dictSeedKeys (some B) ds = Function.update ds keyDictKeys (some B) := rfl

theorem dictSeedKeys_apply_of_ne (b : Option ℕ) (ds : DictState) {k : ℕ × ℕ}
    (hk : k ≠ keyDictKeys) : dictSeedKeys b ds k = ds k := by
  cases b with
  | none => rfl
  | some B => simp [dictSeedKeys, Function.update_of_ne hk]

@[simp] theorem dictSeed_keys (b : Option ℕ) (D K bWord : ℕ) :
    dictSeed b (dictOpenState D K bWord) keyDictKeys = none := by
  rw [dictSeed_apply_of_ne b _ (by decide : keyDictKeys ≠ keyDictColors)]
  exact dictOpenState_keys D K bWord

@[simp] theorem dictSeedKeys_keys (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) keyDictKeys = bK := by
  cases bK with
  | none => exact dictSeed_keys bC D K bWord
  | some B => simp [dictSeedKeys]

@[simp] theorem dictSeedKeys_colors (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) keyDictColors = bC := by
  rw [dictSeedKeys_apply_of_ne bK _ (by decide : keyDictColors ≠ keyDictKeys)]
  exact dictSeed_colors bC D K bWord

@[simp] theorem dictSeedKeys_handle (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) (3, 0) = some D := by
  rw [dictSeedKeys_apply_of_ne bK _ (by decide : ((3, 0) : ℕ × ℕ) ≠ keyDictKeys)]
  exact dictSeed_handle bC D K bWord

@[simp] theorem dictSeedKeys_cap (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) (3, 1) = some K := by
  rw [dictSeedKeys_apply_of_ne bK _ (by decide : ((3, 1) : ℕ × ℕ) ≠ keyDictKeys)]
  exact dictSeed_cap bC D K bWord

@[simp] theorem dictSeedKeys_bWord (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) (3, 2) = some bWord := by
  rw [dictSeedKeys_apply_of_ne bK _ (by decide : ((3, 2) : ℕ × ℕ) ≠ keyDictKeys)]
  exact dictSeed_bWord bC D K bWord

theorem dictSeedKeys_of_tag_lt_three (bK bC : Option ℕ) (D K bWord : ℕ)
    {k : ℕ × ℕ} (hk : k.1 % 4 < 3) :
    dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord)) k = none := by
  have hne : k ≠ keyDictKeys := fun h => by subst h; simp [keyDictKeys] at hk
  rw [dictSeedKeys_apply_of_ne bK _ hne]
  exact dictSeed_of_tag_lt_three bC D K bWord hk

theorem dictCallerState_seedKeys (bK bC : Option ℕ) (D K bWord : ℕ) :
    dictCallerState (dictSeedKeys bK (dictSeed bC (dictOpenState D K bWord))) = DictState.empty := by
  funext k
  unfold dictCallerState
  split_ifs with hk
  · exact dictSeedKeys_of_tag_lt_three bK bC D K bWord hk
  · rfl

theorem dictColorsBounded_seedKeys {ds : DictState} (b : Option ℕ)
    (h : DictColorsBounded ds) : DictColorsBounded (dictSeedKeys b ds) := by
  intro κ hκ k hk hne
  have hne_c : keyDictColors ≠ keyDictKeys := by decide
  have hne_k : k ≠ keyDictKeys := fun heq => by subst heq; simp [keyDictKeys] at hk
  rw [dictSeedKeys_apply_of_ne b ds hne_c] at hκ
  rw [dictSeedKeys_apply_of_ne b ds hne_k] at hne
  exact h κ hκ k hk hne

/-! ### `KeyInRange` helpers -/

theorem keyInRange_of_none {ds : DictState} (h : ds keyDictKeys = none) (k1 : ℕ) :
    KeyInRange ds k1 := fun _ hsome => by
  rw [h] at hsome; cases hsome

theorem keyInRange_of_eq_keys {ds ds' : DictState} {k1 : ℕ}
    (heq : ds' keyDictKeys = ds keyDictKeys) (h : KeyInRange ds k1) :
    KeyInRange ds' k1 := fun B hB => h B (heq ▸ hB)

theorem keyInRange_update_of_tag_lt_three {ds : DictState} {k : ℕ × ℕ}
    (hk : k.1 % 4 < 3) (v : Option ℕ) (k1 : ℕ) :
    KeyInRange (Function.update ds k v) k1 ↔ KeyInRange ds k1 := by
  have hne : keyDictKeys ≠ k := fun h => by subst h; simp [keyDictKeys] at hk
  simp only [KeyInRange, Function.update_of_ne hne]

/-! ### `DictKeysBounded` invariant -/

/-- Whenever the dictionary state records key bound `ds keyDictKeys = some B`, any recorded
capacity `K` satisfies `B ≤ K`, and every live caller key `(k1, k2)` (`k1 % 4 < 3`) has
first key part `k1 < B`. -/
def DictKeysBounded (ds : DictState) : Prop :=
  ∀ B, ds keyDictKeys = some B →
    (∀ K, ds keyDictCap = some K → B ≤ K) ∧
    ∀ k : ℕ × ℕ, k.1 % 4 < 3 → ds k ≠ none → k.1 < B

theorem dictKeysBounded_empty : DictKeysBounded DictState.empty :=
  fun _ h => by cases h

theorem dictKeysBounded_seed {dp : RDictProcs} {D K bWord : ℕ}
    (hfits : dp.KeyBoundFits K) :
    DictKeysBounded (dictSeedKeys dp.keyBound (dictSeed dp.colorBound (dictOpenState D K bWord))) := by
  intro B hB
  rw [dictSeedKeys_keys] at hB
  constructor
  · intro K' hK'
    rw [keyDictCap, dictSeedKeys_cap] at hK'
    rcases Option.some.inj hK' with rfl
    exact hfits B hB
  · intro k hk hne
    exact absurd (dictSeedKeys_of_tag_lt_three dp.keyBound dp.colorBound D K bWord hk) hne

/-- Any single accepted step of `rdictModel` preserves `DictKeysBounded`. -/
theorem rdictModel_dictKeysBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds ds' : DictState} {f u : ℕ} {args : List ℕ}
    (hstep : rdictModel w dp isPriv ds f args = some (u, ds'))
    (hbound : DictKeysBounded ds) : DictKeysBounded ds' := by
  unfold rdictModel at hstep
  split_ifs at hstep with hfInit hfLookup hfInsert hfDelete hfClear
  · -- Init
    match args with
    | [D, K, bWord] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      exact dictKeysBounded_seed hcond.2.2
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
          rcases hcond with ⟨_, htag, _, _, _, _, hkr, _⟩
          have hne_keys : keyDictKeys ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h
            simp only [keyDictKeys] at h1
            omega
          have hne_cap : keyDictCap ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h
            simp only [keyDictCap] at h1
            omega
          intro B hB
          rw [Function.update_of_ne hne_keys] at hB
          obtain ⟨hcap, hkeys⟩ := hbound B hB
          refine ⟨fun K' hK' => ?_, fun k hk hne => ?_⟩
          · rw [Function.update_of_ne hne_cap] at hK'
            exact hcap K' hK'
          · by_cases hkeq : k = (k1, k2)
            · subst hkeq
              exact hkr B hB
            · rw [Function.update_of_ne hkeq] at hne
              exact hkeys k hk hne
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Delete
    match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have htag : k1 % 4 < 3 := hcond.2.1
      have hne_keys : keyDictKeys ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h
        simp only [keyDictKeys] at h1
        omega
      have hne_cap : keyDictCap ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h
        simp only [keyDictCap] at h1
        omega
      intro B hB
      rw [Function.update_of_ne hne_keys] at hB
      obtain ⟨hcap, hkeys⟩ := hbound B hB
      refine ⟨fun K' hK' => ?_, fun k hk hne => ?_⟩
      · rw [Function.update_of_ne hne_cap] at hK'
        exact hcap K' hK'
      · by_cases hkeq : k = (k1, k2)
        · subst hkeq; simp at hne
        · rw [Function.update_of_ne hkeq] at hne
          exact hkeys k hk hne
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · -- Clear
    match args with
    | [D] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      exact dictKeysBounded_empty
    | [] | _ :: _ :: _ => cases hstep

/-- Any accepted call sequence under `DictModel.runSeq` of `rdictModel` preserves
`DictKeysBounded`. -/
theorem rdictModel_runSeq_dictKeysBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hseq : (rdictModel w dp isPriv).runSeq ds ops = some ds')
    (hbound : DictKeysBounded ds) : DictKeysBounded ds' := by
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
      exact ih hseq (rdictModel_dictKeysBounded hstep hbound)

/-- Any call sequence accepted via `ModelAccepts` of `rdictModel` preserves `DictKeysBounded`. -/
theorem rdictModel_accepts_dictKeysBounded {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hacc : ModelAccepts (rdictModel w dp isPriv) ds ops ds')
    (hbound : DictKeysBounded ds) : DictKeysBounded ds' :=
  rdictModel_runSeq_dictKeysBounded hacc hbound

/-! ### Effect of one accepted step on `keyDictKeys` -/

theorem rdictModel_fInit_keys {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fInit args = some (u, ds')) :
    ds' keyDictKeys = dp.keyBound := by
  obtain ⟨D, K, bWord, _, _, _, _, _, rfl⟩ := rdictModel_fInit_some_iff.mp hstep
  exact dictSeedKeys_keys dp.keyBound dp.colorBound D K bWord

theorem rdictModel_fLookup_keys {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fLookup args = some (u, ds')) :
    ds' keyDictKeys = ds keyDictKeys := by
  obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := (rdictModel_fLookup_some_iff hdp).mp hstep
  rfl

theorem rdictModel_fInsert_keys {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fInsert args = some (u, ds')) :
    ds' keyDictKeys = ds keyDictKeys := by
  obtain ⟨_, _, k1, k2, _, _, _, _, htag, _, _, _, _, _, _, _, rfl⟩ :=
    (rdictModel_fInsert_some_iff hdp).mp hstep
  have hne : keyDictKeys ≠ (k1, k2) := fun h => by
    have h1 := congrArg Prod.fst h
    simp only [keyDictKeys] at h1
    omega
  exact Function.update_of_ne hne _ ds

theorem rdictModel_fDelete_keys {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fDelete args = some (u, ds')) :
    ds' keyDictKeys = ds keyDictKeys := by
  obtain ⟨_, k1, k2, _, _, htag, _, _, _, rfl⟩ :=
    (rdictModel_fDelete_some_iff hdp).mp hstep
  have hne : keyDictKeys ≠ (k1, k2) := fun h => by
    have h1 := congrArg Prod.fst h
    simp only [keyDictKeys] at h1
    omega
  exact Function.update_of_ne hne _ ds

theorem rdictModel_fClear_keys {w : ℕ} {dp : RDictProcs} (hdp : dp.Distinct)
    {isPriv : ℕ → Bool} {ds ds' : DictState} {args : List ℕ} {u : ℕ}
    (hstep : rdictModel w dp isPriv ds dp.fClear args = some (u, ds')) :
    ds' keyDictKeys = none := by
  obtain ⟨_, _, _, _, rfl⟩ := (rdictModel_fClear_some_iff hdp).mp hstep
  rfl

/-! ### Preservation of `ds keyDictKeys = none` when `dp.keyBound = none` -/

/-- When `dp.keyBound = none`, every accepted step of `rdictModel` preserves
`ds keyDictKeys = none`. -/
theorem rdictModel_keys_none_preserved {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hkb : dp.keyBound = none) {ds ds' : DictState} {f u : ℕ} {args : List ℕ}
    (hstep : rdictModel w dp isPriv ds f args = some (u, ds'))
    (hnone : ds keyDictKeys = none) : ds' keyDictKeys = none := by
  unfold rdictModel at hstep
  split_ifs at hstep with hfInit hfLookup hfInsert hfDelete hfClear
  · match args with
    | [D, K, bWord] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      rw [dictSeedKeys_keys, hkb]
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
          have hne : keyDictKeys ≠ (k1, k2) := fun h => by
            have h1 := congrArg Prod.fst h; simp only [keyDictKeys] at h1; omega
          rw [Function.update_of_ne hne, hnone]
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D, k1, k2] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      have htag : k1 % 4 < 3 := hcond.2.1
      have hne : keyDictKeys ≠ (k1, k2) := fun h => by
        have h1 := congrArg Prod.fst h; simp only [keyDictKeys] at h1; omega
      rw [Function.update_of_ne hne, hnone]
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => cases hstep
  · match args with
    | [D] =>
      dsimp only at hstep
      split_ifs at hstep with hcond
      rcases Option.some.inj hstep with ⟨_, rfl⟩
      rfl
    | [] | _ :: _ :: _ => cases hstep

/-- When `dp.keyBound = none`, every accepted sequence of `rdictModel` preserves
`ds keyDictKeys = none`. -/
theorem rdictModel_runSeq_keys_none {w : ℕ} {dp : RDictProcs} {isPriv : ℕ → Bool}
    (hkb : dp.keyBound = none) {ops : List (ℕ × List ℕ)} {ds ds' : DictState}
    (hseq : (rdictModel w dp isPriv).runSeq ds ops = some ds')
    (hnone : ds keyDictKeys = none) : ds' keyDictKeys = none := by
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
      exact ih hseq (rdictModel_keys_none_preserved hkb hstep hnone)

/-- When `dp.keyBound = none`, any `OMeets` judgment under `rdictOracle w dp isPriv`
automatically preserves `ds keyDictKeys = none`. -/
theorem OMeets.rdictOracle_preserves_keys_none {α : Type*} {w : ℕ} {dp : RDictProcs}
    {isPriv : ℕ → Bool} {p : Program} {f : ℕ} {S : OSpec DictState α}
    (hkb : dp.keyBound = none)
    (hM : OMeets (rdictOracle w dp isPriv) w p f S) :
    OMeets (rdictOracle w dp isPriv) w p f
      ⟨fun x args ds => ⌜ds keyDictKeys = none⌝ * S.pre x args ds,
       fun x args ds v ds' => ⌜ds' keyDictKeys = none⌝ * S.post x args ds v ds'⟩ := by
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
    have hnone' : ds' keyDictKeys = none :=
      rdictModel_keys_none_preserved hkb (hfn ▸ hstep) hnone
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
    have hnone' : ds' keyDictKeys = none :=
      rdictModel_runSeq_keys_none hkb hacc hnone
    refine ⟨o, st', ds', k, h', c', hrun, ?_, hdisj', hin', hok', hk⟩
    rw [mul_assoc]
    exact Assn.pure_mul_apply.mpr ⟨hnone', hpost⟩

end Vizing.DS9
