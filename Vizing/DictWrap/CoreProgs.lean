module

public import Vizing.DictWrap.AttemptProgs
import Mathlib.Tactic

/-!
# Deterministic `MeetsPriv` core procedures for `rdict` (`Vizing/DictWrap/CoreProgs`)

Defines and verifies (under `MeetsPriv`) the seven deterministic, loop-free core routines called
by the five `rdict*` entry points and `rdictRebuild`:

1. `rdictInitSetup (D, k, bWord)`: initializes the 16-word wrapper header (`O(1)`).
2. `rdictNeedRebuild (D)`: checks whether `k / 2 ≤ opCount ∨ HDR_FALLBACK ≠ 0` (`O(1)`).
3. `rdictEnumStep (fEnum) (D)`: calls `dictEnum` into `(pK1, pK2, pV)` and returns `cnt` (`O(k)`).
4. `rdictResetOpCount (D)`: sets `opCount := 0` (`O(1)`).
5. `rdictLookupCore (fLk) (D, k1, k2)`: fast-path lookup (`O(1)`), incrementing `opCount` and
   returning `0` if absent or `val + 1` if present.
6. `rdictDeleteCore (fDel) (D, k1, k2)`: fast-path delete (`O(1)`), incrementing `opCount`.
7. `rdictInsertCore (fIns) (D, k1, k2, val)`: fast-path insert (`O(1)`), incrementing `opCount`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.Dict Vizing.DS9

namespace Vizing.DictWrap

/-! ### Header splitting helper for `(D + 3) ↦ outVal` -/

private def hdrPrefix (rs : RDictState) : List ℕ :=
  [rs.k, rs.bWord, rs.opCount]

private def hdrSuffix (rs : RDictState) (D : ℕ) : List ℕ :=
  [D + roffBuf, D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem hdrList_split_out (rs : RDictState) (D : ℕ) :
    Assn.list D (rs.hdrList D) =
      Assn.list D (hdrPrefix rs) * ((D + 3) ↦ rs.outVal) * Assn.list (D + 4) (hdrSuffix rs D) := by
  have heq : rs.hdrList D = hdrPrefix rs ++ [rs.outVal] ++ hdrSuffix rs D := rfl
  rw [heq, Assn.list_append, Assn.list_append]
  simp only [hdrPrefix, List.length_append, List.length_cons, List.length_nil, Assn.list, mul_one]

/-! ### 1. `rdictInitSetup`: write the 16-word wrapper header (`O(1)`) -/

/-- Initialize the 16-word wrapper header at `D` for capacity `k` and parameter `bWord`. -/
wram_def rdictInitSetup (D, k, bWord) {
  mem[D] := k
  mem[D + 1] := bWord
  mem[D + 2] := 0
  mem[D + 3] := 0
  pBuf := D + 16
  mem[D + 4] := pBuf
  bufSz := 700 * (k + 1)
  pK1 := pBuf + bufSz
  mem[D + 5] := pK1
  pK2 := pK1 + k
  mem[D + 6] := pK2
  pV := pK2 + k
  mem[D + 7] := pV
  return 0
}

def rdictInitSetupSpec (w : ℕ) : Spec (ℕ × ℕ) where
  pre := fun (k, bWord) args =>
    ⨆ (D : ℕ),
      ⌜args = [D, k, bWord] ∧ RDictParamsOk w k bWord⌝ *
      Assn.list D (List.replicate (rdictMemSize k) 0)
  post := fun (k, bWord) args v =>
    ⨆ (D : ℕ),
      ⌜args = [D, k, bWord] ∧ v = 0⌝ *
      Assn.list D [k, bWord, 0, 0, D + roffBuf, D + roffK1 k, D + roffK2 k, D + roffV k,
        0, 0, 0, 0, 0, 0, 0, 0] *
      Assn.list (D + roffBuf) (List.replicate (dictMemSize k) 0) *
      Assn.list (D + roffK1 k) (List.replicate k 0) *
      Assn.list (D + roffK2 k) (List.replicate k 0) *
      Assn.list (D + roffV k) (List.replicate k 0)

theorem rdictInitSetup_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rdictInitSetup) :
    MeetsPriv w p f ((rdictInitSetupSpec w).withCost fun _ _ => 120) := by
  intro isPriv
  sep_enter ⟨k, bWord⟩ with hParams
  sep_words
  have hmem_pos : 0 < rdictMemSize k := by unfold rdictMemSize dictMemSize; omega
  have hD_end : D + rdictMemSize k ≤ 2 ^ w := by
    have := ‹List.replicate (rdictMemSize k) 0 ≠ [] → D + (List.replicate (rdictMemSize k) 0).length ≤ 2 ^ w›
      (List.ne_nil_of_length_pos (by simp; omega))
    simpa using this
  have hk2 : 2 ≤ k := hParams.1
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hmem_lt : rdictMemSize k < 2 ^ w := hParams.2.2.1
  have hbufSz : 700 * (k + 1) = dictMemSize k := rfl
  have hk_lt : k + 1 < 2 ^ w := by unfold rdictMemSize dictMemSize at hmem_lt; omega
  have hD16 : D + 16 < 2 ^ w := by unfold rdictMemSize dictMemSize RDICT_HDR_SIZE at hD_end; omega
  have hDK1 : D + roffK1 k < 2 ^ w := by
    unfold rdictMemSize RDICT_HDR_SIZE at hD_end; unfold roffK1 RDICT_HDR_SIZE; omega
  have hDK2 : D + roffK2 k < 2 ^ w := by
    unfold rdictMemSize RDICT_HDR_SIZE at hD_end; unfold roffK2 RDICT_HDR_SIZE; omega
  have hDV : D + roffV k < 2 ^ w := by
    unfold rdictMemSize RDICT_HDR_SIZE at hD_end; unfold roffV RDICT_HDR_SIZE; omega
  sep_apply replicate_rdictMemSize_split D k
  have hhdr_eq : List.replicate RDICT_HDR_SIZE 0 =
      [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := rfl
  rw [hhdr_eq]
  have hhdr_len : ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] : List ℕ).length = 16 := rfl
  have hhdr_w : D + 16 ≤ 2 ^ w := by omega
  have he1 : D + 16 + dictMemSize k = D + roffK1 k := by unfold roffK1 RDICT_HDR_SIZE; omega
  have he2 : D + roffK1 k + k = D + roffK2 k := by unfold roffK1 roffK2; omega
  have he3 : D + roffK2 k + k = D + roffV k := by unfold roffK2 roffV; omega
  sep_step -- mem[D] := k
  sep_step -- mem[D + 1] := bWord
  sep_step -- mem[D + 2] := 0
  sep_step -- mem[D + 3] := 0
  sep_step -- pBuf := D + 16
  sep_step -- mem[D + 4] := pBuf
  sep_step -- bufSz := 700 * (k + 1)
  subst bufSz; rw [hbufSz]
  sep_step -- pK1 := pBuf + bufSz
  subst pK1; try rw [he1]
  sep_step -- mem[D + 5] := pK1
  sep_step -- pK2 := pK1 + k
  subst pK2; try rw [he2]
  sep_step -- mem[D + 6] := pK2
  sep_step -- pV := pK2 + k
  subst pV; try rw [he3]
  sep_step -- mem[D + 7] := pV
  sep_run

/-! ### 2. `rdictNeedRebuild`: check whether a rebuild is required (`O(1)`) -/

/-- Return `1` iff `opCount ≥ k / 2` or `HDR_FALLBACK ≠ 0`, else `0`. -/
wram_def rdictNeedRebuild (D) {
  k := mem[D]
  opCount := mem[D + 2]
  pBuf := mem[D + 4]
  fb := mem[pBuf + 3]
  halfK := k / 2
  if opCount < halfK {
    if fb == 0 {
      return 0
    }
  }
  return 1
}

def rdictNeedRebuildSpec (w : ℕ) : Spec RDictState where
  pre := fun rs args =>
    ⨆ (D : ℕ),
      ⌜args = [D] ∧ RDictParamsOk w rs.k rs.bWord ∧ rs.WF⌝ * rs.toAssn D
  post := fun rs args v =>
    ⨆ (D : ℕ),
      ⌜args = [D] ∧
        v = (if rs.opCount < rs.k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0 then 0 else 1)⌝ *
      rs.toAssn D

theorem rdictNeedRebuild_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rdictNeedRebuild) :
    MeetsPriv w p f ((rdictNeedRebuildSpec w).withCost fun _ _ => 60) := by
  intro isPriv
  sep_enter rs with hParams hWF
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  have hms_hdr_len : rs.ms.hdr.length = 32 := dictMem_hdr_length hWF.1
  dsimp only [RDictState.toAssn]
  sep_apply dictMem_toAssn_split_hdr (D + roffBuf) rs.k rs.ms
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hbuf_w : D + roffBuf + rs.ms.hdr.length ≤ 2 ^ w :=
    ‹rs.ms.hdr ≠ [] → D + roffBuf + rs.ms.hdr.length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  have hfb_get : rs.ms.hdr[3]'(by omega) = rs.ms.hdr.getD HDR_FALLBACK 0 :=
    (List.getD_eq_getElem rs.ms.hdr 0 (by omega)).symm
  sep_step -- k := mem[D]
  sep_step -- opCount := mem[D + 2]
  sep_step -- pBuf := mem[D + 4]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst k opCount pBuf
  sep_step -- fb := mem[pBuf + 3]
  subst fb; rw [hfb_get]
  sep_step -- halfK := k / 2
  sep_apply (dictMem_toAssn_split_hdr (D + roffBuf) rs.k rs.ms).symm
  have hfold : Assn.list D [rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
      D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0] *
      rs.ms.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
      Assn.list (D + roffV rs.k) rs.ov = rs.toAssn D := rfl
  sep_apply hfold
  sep_run
  all_goals split_ifs <;> omega

/-! ### 3. `rdictEnumStep`: enumerate live entries into `(pK1, pK2, pV)` (`O(k)`) -/

/-- Enumerate all live entries of the dictionary at `D` into its scratch buffers `(pK1, pK2, pV)`
and return their count `cnt`. -/
wram_def rdictEnumStep (fEnum : ℕ) (D) {
  pBuf := mem[D + 4]
  pK1 := mem[D + 5]
  pK2 := mem[D + 6]
  pV := mem[D + 7]
  cnt := fEnum(pBuf, pK1, pK2, pV)
  return cnt
}

def rdictEnumStepSpec (w : ℕ) : Spec (RDictState × Vizing.Dict.DictState) where
  pre := fun (rs, ds) args =>
    ⨆ (D : ℕ),
      ⌜args = [D] ∧ RDictInv w rs.k rs.bWord rs ds⌝ * rs.toAssn D
  post := fun (rs, _) args v =>
    ⨆ (D : ℕ) (o1' : List ℕ) (o2' : List ℕ) (ov' : List ℕ),
      let es := poolLiveEntries rs.ms.pool (rs.ms.hdr.getD HDR_POOLLEN 0)
      ⌜args = [D] ∧ v = es.length ∧
        o1'.length = rs.k ∧ o2'.length = rs.k ∧ ov'.length = rs.k ∧
        o1'.take es.length = es.map (·.1) ∧
        o2'.take es.length = es.map (·.2.1) ∧
        ov'.take es.length = es.map (·.2.2)⌝ *
      ({ rs with o1 := o1', o2 := o2', ov := ov' } : RDictState).toAssn D

theorem rdictEnumStep_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictEnumStep fEn))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f
      ((rdictEnumStepSpec w).withCost fun x _ => 90 * (x.1.k + 1) + 50) := by
  intro isPriv
  have hEn := B.hEnum.priv isPriv
  sep_enter ⟨rs, ds⟩ with hInv
  have hParams := hInv.hParams
  rcases hInv.hWF with ⟨hms_wf, ho1_len, ho2_len, hov_len⟩
  have hFull := hInv.hFull
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  dsimp only [RDictState.toAssn]
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  sep_step -- pBuf := mem[D + 4]
  sep_step -- pK1 := mem[D + 5]
  sep_step -- pK2 := mem[D + 6]
  sep_step -- pV := mem[D + 7]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst pBuf pK1 pK2 pV
  have hmode : rs.ms.hdr.getD HDR_MODE 0 = match rs.ms with | .small _ => 0 | .big _ => 1 := by
    have hm := hFull.1.hMode
    cases hms : rs.ms with
    | small st =>
      have hk := hFull.1.hShape; rw [hms] at hk hm; dsimp only [DictMemState.ShapeOk] at hk
      simpa [hk] using hm
    | big st =>
      have hk := hFull.1.hShape; rw [hms] at hk hm; dsimp only [DictMemState.ShapeOk] at hk
      have hnot : ¬ rs.k < K0 := by omega
      simpa [hnot] using hm
  have hplen : rs.ms.hdr.getD HDR_POOLLEN 0 ≤ rs.k := hFull.1.hPlen
  have ho1_le : rs.ms.hdr.getD HDR_POOLLEN 0 ≤ rs.o1.length := by rw [ho1_len]; exact hplen
  have ho2_le : rs.ms.hdr.getD HDR_POOLLEN 0 ≤ rs.o2.length := by rw [ho2_len]; exact hplen
  have hov_le : rs.ms.hdr.getD HDR_POOLLEN 0 ≤ rs.ov.length := by rw [hov_len]; exact hplen
  have h4k : 4 * rs.k < 2 ^ w := hParams.four_k_lt
  have h4w : 4 < 2 ^ w := by have := hParams.2.1; omega
  sep_step from (rs.k, rs.ms, rs.o1, rs.o2, rs.ov)
  have hfold : Assn.list D [rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
      D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0] *
      rs.ms.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) o1' * Assn.list (D + roffK2 rs.k) o2' *
      Assn.list (D + roffV rs.k) ov' =
      ({ rs with o1 := o1', o2 := o2', ov := ov' } : RDictState).toAssn D := rfl
  sep_apply hfold
  sep_run
  all_goals first
    | omega
    | exact hmode

/-! ### 4. `rdictResetOpCount`: reset `opCount := 0` after rebuild (`O(1)`) -/

/-- Set `opCount := 0` in the wrapper header at `D`. -/
wram_def rdictResetOpCount (D) {
  mem[D + 2] := 0
  return 0
}

def rdictResetOpCountSpec (w : ℕ) : Spec RDictState where
  pre := fun rs args =>
    ⨆ (D : ℕ), ⌜args = [D] ∧ 4 < 2 ^ w⌝ * rs.toAssn D
  post := fun rs args v =>
    ⨆ (D : ℕ), ⌜args = [D] ∧ v = 0⌝ * ({ rs with opCount := 0 } : RDictState).toAssn D

theorem rdictResetOpCount_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some rdictResetOpCount) :
    MeetsPriv w p f ((rdictResetOpCountSpec w).withCost fun _ _ => 20) := by
  intro isPriv
  sep_enter rs with h4
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  dsimp only [RDictState.toAssn]
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  sep_step -- mem[D + 2] := 0
  have hset : (rs.hdrList D).set 2 0 = ({ rs with opCount := 0 } : RDictState).hdrList D := rfl
  rw [hset]
  have hfold : Assn.list D (({ rs with opCount := 0 } : RDictState).hdrList D) *
      rs.ms.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
      Assn.list (D + roffV rs.k) rs.ov = ({ rs with opCount := 0 } : RDictState).toAssn D := rfl
  sep_apply hfold
  sep_run

/-! ### 5. `rdictLookupCore`: fast-path lookup (`O(1)`) -/

/-- Execute `dictLookup(pBuf, k1, k2, D + 3)`, increment `opCount`, and return `0` if absent or
`val + 1` if present. -/
wram_def rdictLookupCore (fLk : ℕ) (D, k1, k2) {
  opCount := mem[D + 2]
  pBuf := mem[D + 4]
  found := fLk(pBuf, k1, k2, D + 3)
  mem[D + 2] := opCount + 1
  if found == 0 {
    return 0
  }
  v := mem[D + 3]
  return v + 1
}

def rdictLookupCoreSpec (w : ℕ) : Spec (RDictState × Vizing.Dict.DictState × ℕ × ℕ) where
  pre := fun (rs, ds, k1, k2) args =>
    ⨆ (D : ℕ),
      ⌜args = [D, k1, k2] ∧ RDictInv w rs.k rs.bWord rs ds ∧
        rs.opCount < rs.k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        (∀ v, ds (k1, k2) = some v → v + 1 < 2 ^ w)⌝ *
      rs.toAssn D
  post := fun (rs, ds, k1, k2) args r =>
    ⨆ (D : ℕ) (rs' : RDictState),
      ⌜args = [D, k1, k2] ∧
        r = (match ds (k1, k2) with | none => 0 | some v => v + 1) ∧
        RDictInv w rs.k rs.bWord rs' ds ∧
        rs'.opCount = rs.opCount + 1 ∧
        rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        rs'.k = rs.k ∧ rs'.bWord = rs.bWord ∧
        rs'.o1 = rs.o1 ∧ rs'.o2 = rs.o2 ∧ rs'.ov = rs.ov⌝ *
      rs'.toAssn D

theorem rdictLookupCore_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictLookupCore fLk))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f ((rdictLookupCoreSpec w).withCost fun _ _ => B.opConst + 80) := by
  intro isPriv
  have hLk := B.hLookup.priv isPriv
  sep_enter ⟨rs, ds, k1, k2⟩ with hInv hop_lt hfb0 hv_lt
  have hParams := hInv.hParams
  have hWF := hInv.hWF
  have hFull := hInv.hFull
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  dsimp only [RDictState.toAssn]
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  sep_step -- opCount := mem[D + 2]
  sep_step -- pBuf := mem[D + 4]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst opCount pBuf
  have hhdr_unfold : Assn.list D [rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
      D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0] =
      Assn.list D (hdrPrefix rs) * ((D + 3) ↦ rs.outVal) * Assn.list (D + 4) (hdrSuffix rs D) :=
    hdrList_split_out rs D
  sep_apply hhdr_unfold
  have hready := hFull.toFindReady
  have hbd := hFull.findEntryVal_bound k1 k2
  have hcost := B.lookup_cost_le hFull hfb0
  sep_step from (rs.k, rs.ms, k1, k2, rs.outVal) with hout hms'_wf hlk_post
  obtain ⟨hFull', hplen'⟩ : DictFullInv w rs.k ms' ds ∧
      ms'.hdr.getD HDR_POOLLEN 0 = rs.ms.hdr.getD HDR_POOLLEN 0 := by
    apply hFull.lookup_preserves
    revert hlk_post; rcases rs with ⟨_, _, _, _, ms0, _, _, _⟩; cases ms0 <;> cases ms' <;> exact id
  have hfb0' : ms'.hdr.getD HDR_FALLBACK 0 = 0 := by
    cases hms : rs.ms <;> cases hms' : ms' <;> simp only [hms, hms'] at hlk_post hfb0 ⊢
    · rw [hlk_post]; exact hfb0
    · obtain ⟨scr', _, heq⟩ := hlk_post; rw [heq]; exact hfb0
  have hans := hFull.lookup_ans k1 k2 rs.outVal
  rw [hans] at hfound hout
  have hpref_len : (hdrPrefix rs).length = 3 := rfl
  have h16_w : D + 16 ≤ 2 ^ w := by simpa [hhdr_len] using hhdr_w
  have hpref_w : D + (hdrPrefix rs).length ≤ 2 ^ w := by omega
  have hop1_lt : rs.opCount + 1 < 2 ^ w := by have := hParams.k_lt; omega
  sep_step -- mem[D + 2] := opCount + 1
  set rs' : RDictState := { rs with opCount := rs.opCount + 1, outVal := outVal', ms := ms' }
  have hInv' : RDictInv w rs.k rs.bWord rs' ds :=
    ⟨rfl, rfl, hInv.hbWord_lt, hParams, ⟨hms'_wf, hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩,
      hFull', by change rs.opCount + 1 ≤ rs.k / 2; omega,
      by change ms'.hdr.getD HDR_POOLLEN 0 ≤ rs.k / 2 + (rs.opCount + 1)
         rw [hplen']; have := hInv.hPlen_le; omega,
      hInv.hLive⟩
  have hpref_set : (hdrPrefix rs).set 2 (rs.opCount + 1) = hdrPrefix rs' := rfl
  have hsuff_eq : hdrSuffix rs D = hdrSuffix rs' D := rfl
  have hfold_hdr : Assn.list D (hdrPrefix rs') * ((D + 3) ↦ outVal') *
      Assn.list (D + 4) (hdrSuffix rs' D) = Assn.list D (rs'.hdrList D) :=
    (hdrList_split_out rs' D).symm
  have hfold_rs' : Assn.list D (rs'.hdrList D) * ms'.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
      Assn.list (D + roffV rs.k) rs.ov = rs'.toAssn D := rfl
  cases hds : ds (k1, k2) with
  | none =>
    simp only [hds] at hfound hout
    subst found
    sep_step -- if 0 == 0
    rw [hpref_set, hsuff_eq]
    sep_apply hfold_hdr
    sep_apply hfold_rs'
    sep_run
  | some v =>
    simp only [hds] at hfound hout
    subst found outVal'
    have hv1 : v + 1 < 2 ^ w := hv_lt v hds
    sep_step -- if 1 == 0 (else)
    sep_step -- skip nop
    sep_step -- v := mem[D + 3]
    rw [hpref_set, hsuff_eq]
    sep_apply hfold_hdr
    sep_apply hfold_rs'
    sep_run

/-! ### 6. `rdictDeleteCore`: fast-path delete (`O(1)`) -/

/-- Execute `dictDelete(pBuf, k1, k2)`, increment `opCount`, and return `0`. -/
wram_def rdictDeleteCore (fDel : ℕ) (D, k1, k2) {
  opCount := mem[D + 2]
  pBuf := mem[D + 4]
  u := fDel(pBuf, k1, k2)
  mem[D + 2] := opCount + 1
  return 0
}

def rdictDeleteCoreSpec (w : ℕ) : Spec (RDictState × Vizing.Dict.DictState × ℕ × ℕ) where
  pre := fun (rs, ds, k1, k2) args =>
    ⨆ (D : ℕ),
      ⌜args = [D, k1, k2] ∧ RDictInv w rs.k rs.bWord rs ds ∧
        rs.opCount < rs.k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0⌝ *
      rs.toAssn D
  post := fun (rs, ds, k1, k2) args r =>
    ⨆ (D : ℕ) (rs' : RDictState),
      ⌜args = [D, k1, k2] ∧ r = 0 ∧
        RDictInv w rs.k rs.bWord rs' (Function.update ds (k1, k2) none) ∧
        rs'.opCount = rs.opCount + 1 ∧
        rs'.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        rs'.k = rs.k ∧ rs'.bWord = rs.bWord ∧
        rs'.o1 = rs.o1 ∧ rs'.o2 = rs.o2 ∧ rs'.ov = rs.ov⌝ *
      rs'.toAssn D

private theorem liveCardLe_delete {ds : Vizing.Dict.DictState} {m : ℕ} (h : LiveCardLe ds m)
    (k1 k2 : ℕ) : LiveCardLe (Function.update ds (k1, k2) none) m := by
  obtain ⟨keys, hnd, hlen, hmem⟩ := h
  refine ⟨keys, hnd, hlen, fun k hk => hmem k ?_⟩
  by_cases hkeq : k = (k1, k2)
  · subst hkeq; simp at hk
  · simpa [Function.update_of_ne hkeq] using hk

theorem rdictDeleteCore_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictDeleteCore fDel))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f ((rdictDeleteCoreSpec w).withCost fun _ _ => B.opConst + 60) := by
  intro isPriv
  have hDel := B.hDelete.priv isPriv
  sep_enter ⟨rs, ds, k1, k2⟩ with hInv hop_lt hfb0
  have hParams := hInv.hParams
  have hWF := hInv.hWF
  have hFull := hInv.hFull
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  dsimp only [RDictState.toAssn]
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  sep_step -- opCount := mem[D + 2]
  sep_step -- pBuf := mem[D + 4]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst opCount pBuf
  have hready := hFull.toFindReady
  have hbd := hFull.findEntryVal_bound k1 k2
  have hcost := B.delete_cost_le hFull hfb0
  sep_step from (rs.k, rs.ms, k1, k2) with hms'_wf hdel_post
  obtain ⟨hFull', hplen'⟩ : DictFullInv w rs.k ms' (DictOp.delete k1 k2 |>.eval ds).1 ∧
      ms'.hdr.getD HDR_POOLLEN 0 = rs.ms.hdr.getD HDR_POOLLEN 0 := by
    apply hFull.delete_preserves (k1 := k1) (k2 := k2) hms'_wf
    revert hdel_post; rcases rs with ⟨_, _, _, _, ms0, _, _, _⟩; cases ms0 <;> cases ms' <;> exact id
  rw [dictOp_delete_eval_eq] at hFull'
  have hfb0' : ms'.hdr.getD HDR_FALLBACK 0 = 0 := by
    cases hms : rs.ms <;> cases hms' : ms' <;> simp only [hms, hms'] at hdel_post hfb0 ⊢
    · rw [hdel_post]; exact hfb0
    · obtain ⟨scr', _, heq⟩ := hdel_post; rw [heq]; exact hfb0
  have hop1_lt : rs.opCount + 1 < 2 ^ w := by have := hParams.k_lt; omega
  sep_step -- mem[D + 2] := opCount + 1
  set rs' : RDictState := { rs with opCount := rs.opCount + 1, ms := ms' }
  have hInv' : RDictInv w rs.k rs.bWord rs' (Function.update ds (k1, k2) none) :=
    ⟨rfl, rfl, hInv.hbWord_lt, hParams, ⟨hms'_wf, hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩,
      hFull', by change rs.opCount + 1 ≤ rs.k / 2; omega,
      by change ms'.hdr.getD HDR_POOLLEN 0 ≤ rs.k / 2 + (rs.opCount + 1)
         rw [hplen']; have := hInv.hPlen_le; omega,
      liveCardLe_delete hInv.hLive k1 k2⟩
  have hfold_rs' : Assn.list D ([rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
        D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0].set 2
        (rs.opCount + 1)) * ms'.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
      Assn.list (D + roffV rs.k) rs.ov = rs'.toAssn D := rfl
  sep_apply hfold_rs'
  sep_run

/-! ### 7. `rdictInsertCore`: fast-path insert (`O(1)`) -/

/-- Execute `dictInsert(pBuf, k1, k2, val)`, increment `opCount`, and return `0`. Note that even
if `dictInsert` sets `HDR_FALLBACK := 1` internally, it still completes in `O(1)` steps and
preserves `RDictInv` unconditionally; the next operation will rebuild before running. -/
wram_def rdictInsertCore (fIns : ℕ) (D, k1, k2, val) {
  opCount := mem[D + 2]
  pBuf := mem[D + 4]
  u := fIns(pBuf, k1, k2, val)
  mem[D + 2] := opCount + 1
  return 0
}

def rdictInsertCoreSpec (w : ℕ) : Spec (RDictState × Vizing.Dict.DictState × ℕ × ℕ × ℕ) where
  pre := fun (rs, ds, k1, k2, val) args =>
    ⨆ (D : ℕ),
      ⌜args = [D, k1, k2, val] ∧ RDictInv w rs.k rs.bWord rs ds ∧
        rs.opCount < rs.k / 2 ∧ rs.ms.hdr.getD HDR_FALLBACK 0 = 0 ∧
        LiveCardLe (Function.update ds (k1, k2) (some val)) (rs.k / 2)⌝ *
      rs.toAssn D
  post := fun (rs, ds, k1, k2, val) args r =>
    ⨆ (D : ℕ) (rs' : RDictState),
      ⌜args = [D, k1, k2, val] ∧ r = 0 ∧
        RDictInv w rs.k rs.bWord rs' (Function.update ds (k1, k2) (some val)) ∧
        rs'.opCount = rs.opCount + 1 ∧
        rs'.k = rs.k ∧ rs'.bWord = rs.bWord ∧
        rs'.o1 = rs.o1 ∧ rs'.o2 = rs.o2 ∧ rs'.ov = rs.ov⌝ *
      rs'.toAssn D

theorem rdictInsertCore_meetsPriv {w : ℕ} {p : Program} {f fCr fClr fLk fDel fIns fEn : ℕ}
    (hp : p.procs[f]? = some (rdictInsertCore fIns))
    (B : DictBackendPriv w p fCr fClr fLk fDel fIns fEn) :
    MeetsPriv w p f ((rdictInsertCoreSpec w).withCost fun _ _ => B.opConst + 60) := by
  intro isPriv
  have hIns := B.hInsert.priv isPriv
  sep_enter ⟨rs, ds, k1, k2, val⟩ with hInv hop_lt hfb0 hlive'
  have hParams := hInv.hParams
  have hWF := hInv.hWF
  have hFull := hInv.hFull
  have h4096 : 4096 < 2 ^ w := hParams.2.1
  have hhdr_len : (rs.hdrList D).length = 16 := rfl
  dsimp only [RDictState.toAssn]
  sep_words
  have hhdr_w : D + (rs.hdrList D).length ≤ 2 ^ w :=
    ‹rs.hdrList D ≠ [] → D + (rs.hdrList D).length ≤ 2 ^ w› (List.ne_nil_of_length_pos (by omega))
  sep_step -- opCount := mem[D + 2]
  sep_step -- pBuf := mem[D + 4]
  simp only [RDictState.hdrList, List.getElem_cons_zero, List.getElem_cons_succ] at *
  subst opCount pBuf
  have hplen_lt : dictFindEntryVal rs.ms k1 k2 = 0 → rs.ms.hdr.getD HDR_POOLLEN 0 < rs.k :=
    fun _ => hInv.plen_lt_of_opCount_lt hop_lt
  obtain ⟨hins_ready, hins_bd, hins_pl, hins_big⟩ := hFull.insert_pre k1 k2 val hplen_lt
  have hcost := B.insert_cost_le hFull hfb0
  sep_step from (rs.k, rs.ms, k1, k2, val, BigInv w rs.k) with hms'_wf hins_post
  obtain ⟨hFull', hplen'⟩ := hFull.insert_preserves hms'_wf hplen_lt hins_post
  rw [dictOp_insert_eval_eq] at hFull'
  have hop1_lt : rs.opCount + 1 < 2 ^ w := by have := hParams.k_lt; omega
  sep_step -- mem[D + 2] := opCount + 1
  set rs' : RDictState := { rs with opCount := rs.opCount + 1, ms := ms' }
  have hInv' : RDictInv w rs.k rs.bWord rs' (Function.update ds (k1, k2) (some val)) :=
    ⟨rfl, rfl, hInv.hbWord_lt, hParams, ⟨hms'_wf, hWF.2.1, hWF.2.2.1, hWF.2.2.2⟩,
      hFull', by change rs.opCount + 1 ≤ rs.k / 2; omega,
      by change ms'.hdr.getD HDR_POOLLEN 0 ≤ rs.k / 2 + (rs.opCount + 1)
         have := hInv.hPlen_le; omega,
      hlive'⟩
  have hfold_rs' : Assn.list D ([rs.k, rs.bWord, rs.opCount, rs.outVal, D + roffBuf,
        D + roffK1 rs.k, D + roffK2 rs.k, D + roffV rs.k, 0, 0, 0, 0, 0, 0, 0, 0].set 2
        (rs.opCount + 1)) * ms'.toAssn (D + roffBuf) rs.k *
      Assn.list (D + roffK1 rs.k) rs.o1 * Assn.list (D + roffK2 rs.k) rs.o2 *
      Assn.list (D + roffV rs.k) rs.ov = rs'.toAssn D := rfl
  sep_apply hfold_rs'
  sep_run
  all_goals first
    | (clear * - hcost; omega)
    | (revert hins_big; rcases rs with ⟨_, _, _, _, ms0, _, _, _⟩; cases ms0 <;> exact id)

end Vizing.DictWrap
