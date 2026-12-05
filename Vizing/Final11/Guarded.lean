module

public import Vizing.Final11.Program

/-!
# Guardedness and `hNoClear` certification for `vizingProgram` (`Vizing/Final11/Guarded.lean`)

Certifies all static call-graph properties of the 369-procedure `vizingProgram` needed by
`Theorem11Layout` and `Theorem11Guarded`:

1. **`vizing_layout : Theorem11Layout`**: packages `vizingMainCfg`, `vizingCProg`, `vizingProgram`,
   `vizingIdx`, `vizingDP`, all module placements from `Vizing/Final11/Program.lean`,
   `vizing_hNoClear`, and the non-circular bounds `vizingCProg_ge_lin`, `vizingCProg_ge_derec`.
2. **`vizing_guarded : Theorem11Guarded vizing_layout`**: certifies that procedure `0`
   (`vizingMain`) calls only positive indices, procedure `3` (`eulerColor`) calls only indices `> 3`
   or itself (guarded), and every other procedure `f ∉ {0, 3}` calls only strictly larger indices
   `g > f`.
3. **`vizing_hNoClear`**: certifies that procedure `0` never reaches `vizingDP.fClear` (`= 267`).

Each block is certified in slices of at most 54 procedures using the 4-block 16-bucket lookup
table `fastLookup4` (`Vizing/Final11/LinkTools.lean`).
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std
open Vizing Vizing.DS9 Vizing.Sec7Prog Vizing.Sec8Prog Vizing.DictWrap

namespace Vizing.Final11

/-! ### 1. Exact block lengths and 4-block fast index map -/

private def b0Names : List String := linkNames (vizingHeadMods 0)
private def b1Names : List String := linkNames vizingSec7FanMods
private def b2Names : List String := linkNames sec8CoreMods
private def b3Names : List String := linkNames rdictModules

private theorem linkNames_append (ms₁ ms₂ : List (Module String)) :
    linkNames (ms₁ ++ ms₂) = linkNames ms₁ ++ linkNames ms₂ := by
  simp [linkNames, linkProcs_append]

private theorem linkNames_cons_length (m : Module String) (ms : List (Module String)) :
    (linkNames (m :: ms)).length = m.procs.length + (linkNames ms).length := by
  simp [linkNames, linkProcs]

private theorem b0Names_len : b0Names.length = 55 := by
  simp only [b0Names, vizingHeadMods, vizingHeadTopMods, linkNames_cons_length]
  decide

private theorem b1Names_len : b1Names.length = 80 := by
  simp only [b1Names, vizingSec7FanMods, linkNames_cons_length]
  decide

private theorem b2Names_len : b2Names.length = 128 := by
  simp only [b2Names, sec8CoreMods, ds9CoreMods, linkNames_append, List.length_append,
    linkNames_cons_length]
  decide

private theorem b3Names_len : b3Names.length = 106 := by
  simp only [b3Names, rdictModules, Vizing.Dict.dictModules, linkNames, linkProcs]
  decide

private theorem linkNames_vizingMods0_eq :
    linkNames (vizingMods 0) = b0Names ++ b1Names ++ b2Names ++ b3Names := by
  simp [vizingMods, b0Names, b1Names, b2Names, b3Names, linkNames, linkProcs_append]

private theorem vizingIdx_eq_fast4 :
    vizingIdx =
      fastLookup4 (buildIdxBucketsAux 0 b0Names) (buildIdxBucketsAux 55 b1Names)
        (buildIdxBucketsAux 135 b2Names) (buildIdxBucketsAux 263 b3Names) 369 := by
  have hnd : (b0Names ++ b1Names ++ b2Names ++ b3Names).Nodup :=
    linkNames_vizingMods0_eq ▸ vizingMods0_nodup
  have h := fastLookup4_eq_idxOf hnd
  rw [b0Names_len, b1Names_len, b2Names_len] at h
  have htot : (b0Names ++ b1Names ++ b2Names ++ b3Names).length = 369 := by
    simp [List.length_append, b0Names_len, b1Names_len, b2Names_len, b3Names_len]
  rw [htot, ← linkNames_vizingMods0_eq] at h
  exact h.symm

/-- Single batched lookup of all key procedure indices needed by `Guarded.lean`, avoiding
repeated bucket construction. -/
private theorem vizingIdx_key_eqs :
    vizingIdx "log2Word" = 1 ∧
    vizingIdx "initRange" = 2 ∧
    vizingIdx "eulerColor" = 3 ∧
    vizingIdx "wrapUp" = 4 ∧
    vizingIdx "writeOutput" = 7 ∧
    vizingIdx "extendTo" = 40 ∧
    vizingIdx "rdictInit" = 263 ∧
    vizingIdx "rdictClear" = 267 ∧
    3 < vizingIdx "subMaxDeg" ∧ vizingIdx "subMaxDeg" < 55 ∧
    3 < vizingIdx "baseCaseColor" ∧ vizingIdx "baseCaseColor" < 55 ∧
    3 < vizingIdx "eulerPrepPart" ∧ vizingIdx "eulerPrepPart" < 55 ∧
    3 < vizingIdx "eulerPostComb" ∧ vizingIdx "eulerPostComb" < 55 := by
  rw [vizingIdx_eq_fast4]; decide

theorem vizingIdx_eulerColor : vizingIdx "eulerColor" = 3 := vizingIdx_key_eqs.2.2.1

theorem vizingIdx_rdictInit : vizingIdx "rdictInit" = 263 := vizingIdx_key_eqs.2.2.2.2.2.2.1

theorem vizingIdx_rdictClear : vizingIdx "rdictClear" = 267 := vizingIdx_key_eqs.2.2.2.2.2.2.2.1

/-! ### 2. Combined call-graph checker (`i < g ∧ g ≠ 267`) -/

/-- Check that every procedure call in `s` targets an index `g > i` with `g ≠ fClear`. -/
private def stmtGuardOk (i fClear : ℕ) : Stmt → Bool
  | .call _ g _ => decide (i < g ∧ g ≠ fClear)
  | .seq s t => stmtGuardOk i fClear s && stmtGuardOk i fClear t
  | .cond _ s t => stmtGuardOk i fClear s && stmtGuardOk i fClear t
  | .loop _ b => stmtGuardOk i fClear b
  | _ => true

private theorem stmtGuardOk_sound {i fClear : ℕ} {s : Stmt}
    (h : stmtGuardOk i fClear s = true) :
    (∀ g, s.Calls g → i < g) ∧
    (∀ g, s.DirectCalls g → g ≠ fClear) := by
  induction s with
  | call _ f _ =>
    simp only [stmtGuardOk, decide_eq_true_eq] at h
    exact ⟨fun g hg => by dsimp only [Stmt.Calls] at hg; subst hg; exact h.1,
      fun g hg => by dsimp only [Stmt.DirectCalls] at hg; subst hg; exact h.2⟩
  | seq s t ihs iht =>
    simp only [stmtGuardOk, Bool.and_eq_true] at h
    exact ⟨fun g hg => hg.elim ((ihs h.1).1 g) ((iht h.2).1 g),
      fun g hg => hg.elim ((ihs h.1).2 g) ((iht h.2).2 g)⟩
  | cond _ s t ihs iht =>
    simp only [stmtGuardOk, Bool.and_eq_true] at h
    exact ⟨fun g hg => hg.elim ((ihs h.1).1 g) ((iht h.2).1 g),
      fun g hg => hg.elim ((ihs h.1).2 g) ((iht h.2).2 g)⟩
  | loop _ b ih => exact ih h
  | _ => exact ⟨fun _ hg => (by cases hg), fun _ hg => (by cases hg)⟩

private def checkProcsGuard (idx : String → ℕ) (fClear : ℕ) :
    ℕ → List (String × Body String) → Bool
  | _, [] => true
  | i, (_, b) :: rest =>
    stmtGuardOk i fClear (b idx) && checkProcsGuard idx fClear (i + 1) rest

private theorem checkProcsGuard_sound {idx : String → ℕ} {fClear : ℕ} :
    ∀ {off : ℕ} {ps : List (String × Body String)},
      checkProcsGuard idx fClear off ps = true →
      ∀ k (hk : k < ps.length),
        (∀ g, (ps[k].2 idx).Calls g → off + k < g) ∧
        (∀ g, (ps[k].2 idx).DirectCalls g → g ≠ fClear)
  | _, [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | off, (_, _) :: _, h, 0, _ => by
    simp only [checkProcsGuard, Bool.and_eq_true] at h
    simpa using stmtGuardOk_sound h.1
  | off, (_, _) :: rest, h, k + 1, hk => by
    simp only [checkProcsGuard, Bool.and_eq_true] at h
    have ih := checkProcsGuard_sound h.2 k (by simpa using hk)
    exact ⟨fun g hg => by have := ih.1 g hg; omega, ih.2⟩

private def checkSliceGuard (off : ℕ) (ps : List (String × Body String)) : Bool :=
  let bk0 := buildIdxBucketsAux 0 b0Names
  let bk1 := buildIdxBucketsAux 55 b1Names
  let bk2 := buildIdxBucketsAux 135 b2Names
  let bk3 := buildIdxBucketsAux 263 b3Names
  checkProcsGuard (fastLookup4 bk0 bk1 bk2 bk3 369) 267 off ps

private theorem checkSliceGuard_sound {off : ℕ} {ps : List (String × Body String)}
    (h : checkSliceGuard off ps = true) :
    ∀ k (hk : k < ps.length),
      (∀ g, (ps[k].2 vizingIdx).Calls g → off + k < g) ∧
      (∀ g, (ps[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  rw [checkSliceGuard, ← vizingIdx_eq_fast4] at h
  exact checkProcsGuard_sound h

private theorem slice_cover {ps : List (String × Body String)} {base lo len : ℕ}
    (h : checkSliceGuard (base + lo) ((ps.drop lo).take len) = true)
    {k : ℕ} (hk : k < ps.length) (hlo : lo ≤ k) (hhi : k < lo + len) :
    (∀ g, (ps[k].2 vizingIdx).Calls g → base + k < g) ∧
    (∀ g, (ps[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  have hsub_len : k - lo < ((ps.drop lo).take len).length := by
    simp [List.length_take, List.length_drop]; omega
  have hget : ((ps.drop lo).take len)[k - lo]'hsub_len = ps[k]'hk := by
    simp [List.getElem_take, List.getElem_drop, show lo + (k - lo) = k by omega]
  have hs := checkSliceGuard_sound h (k - lo) hsub_len
  rw [hget] at hs
  exact ⟨fun g hg => by have := hs.1 g hg; omega, hs.2⟩

/-! ### 3. Slice-wise verification of all 4 blocks -/

private def b0Procs : List (String × Body String) := linkProcs (vizingHeadMods 0)
private def b1Procs : List (String × Body String) := linkProcs vizingSec7FanMods
private def b2Procs : List (String × Body String) := linkProcs sec8CoreMods
private def b3Procs : List (String × Body String) := linkProcs rdictModules

private theorem b0Procs_len : b0Procs.length = 55 := (List.length_map _).symm.trans b0Names_len
private theorem b1Procs_len : b1Procs.length = 80 := (List.length_map _).symm.trans b1Names_len
private theorem b2Procs_len : b2Procs.length = 128 := (List.length_map _).symm.trans b2Names_len
private theorem b3Procs_len : b3Procs.length = 106 := (List.length_map _).symm.trans b3Names_len

-- Block 0 (`vizingHeadMods 0`, indices 1..54 excluding 3)
private theorem guard_b0_1_2 : checkSliceGuard 1 ((b0Procs.drop 1).take 2) = true := by decide
private theorem guard_b0_4_30 : checkSliceGuard 4 ((b0Procs.drop 4).take 26) = true := by decide
private theorem guard_b0_30_55 : checkSliceGuard 30 ((b0Procs.drop 30).take 25) = true := by decide

private theorem guard_block0 {k : ℕ} (hk : k < b0Procs.length) (h0 : k ≠ 0) (h3 : k ≠ 3) :
    (∀ g, (b0Procs[k].2 vizingIdx).Calls g → k < g) ∧
    (∀ g, (b0Procs[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  have hk55 : k < 55 := b0Procs_len ▸ hk
  by_cases h1 : k < 3
  · simpa using slice_cover (base := 0) (lo := 1) (len := 2) guard_b0_1_2 hk (by omega) (by omega)
  · by_cases h2 : k < 30
    · simpa using slice_cover (base := 0) (lo := 4) (len := 26) guard_b0_4_30 hk (by omega) (by omega)
    · simpa using slice_cover (base := 0) (lo := 30) (len := 25) guard_b0_30_55 hk (by omega) (by omega)

-- Block 1 (`vizingSec7FanMods`, indices 55..134)
private theorem guard_b1_0_20 : checkSliceGuard 55 ((b1Procs.drop 0).take 20) = true := by decide
private theorem guard_b1_20_40 : checkSliceGuard 75 ((b1Procs.drop 20).take 20) = true := by decide
private theorem guard_b1_40_60 : checkSliceGuard 95 ((b1Procs.drop 40).take 20) = true := by decide
private theorem guard_b1_60_80 : checkSliceGuard 115 ((b1Procs.drop 60).take 20) = true := by decide

private theorem guard_block1 {k : ℕ} (hk : k < b1Procs.length) :
    (∀ g, (b1Procs[k].2 vizingIdx).Calls g → 55 + k < g) ∧
    (∀ g, (b1Procs[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  have hk80 : k < 80 := b1Procs_len ▸ hk
  by_cases h1 : k < 20
  · exact slice_cover (base := 55) (lo := 0) (len := 20) guard_b1_0_20 hk (by omega) (by omega)
  · by_cases h2 : k < 40
    · exact slice_cover (base := 55) (lo := 20) (len := 20) guard_b1_20_40 hk (by omega) (by omega)
    · by_cases h3 : k < 60
      · exact slice_cover (base := 55) (lo := 40) (len := 20) guard_b1_40_60 hk (by omega) (by omega)
      · exact slice_cover (base := 55) (lo := 60) (len := 20) guard_b1_60_80 hk (by omega) (by omega)

-- Block 2 (`sec8CoreMods`, indices 135..262)
private theorem guard_b2_0_44 : checkSliceGuard 135 ((b2Procs.drop 0).take 44) = true := by decide
private theorem guard_b2_44_88 : checkSliceGuard 179 ((b2Procs.drop 44).take 44) = true := by decide
private theorem guard_b2_88_128 : checkSliceGuard 223 ((b2Procs.drop 88).take 40) = true := by decide

private theorem guard_block2 {k : ℕ} (hk : k < b2Procs.length) :
    (∀ g, (b2Procs[k].2 vizingIdx).Calls g → 135 + k < g) ∧
    (∀ g, (b2Procs[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  have hk128 : k < 128 := b2Procs_len ▸ hk
  by_cases h1 : k < 44
  · exact slice_cover (base := 135) (lo := 0) (len := 44) guard_b2_0_44 hk (by omega) (by omega)
  · by_cases h2 : k < 88
    · exact slice_cover (base := 135) (lo := 44) (len := 44) guard_b2_44_88 hk (by omega) (by omega)
    · exact slice_cover (base := 135) (lo := 88) (len := 40) guard_b2_88_128 hk (by omega) (by omega)

-- Block 3 (`rdictModules`, indices 263..368)
private theorem guard_b3_0_54 : checkSliceGuard 263 ((b3Procs.drop 0).take 54) = true := by decide
private theorem guard_b3_54_106 : checkSliceGuard 317 ((b3Procs.drop 54).take 52) = true := by decide

private theorem guard_block3 {k : ℕ} (hk : k < b3Procs.length) :
    (∀ g, (b3Procs[k].2 vizingIdx).Calls g → 263 + k < g) ∧
    (∀ g, (b3Procs[k].2 vizingIdx).DirectCalls g → g ≠ 267) := by
  have hk106 : k < 106 := b3Procs_len ▸ hk
  by_cases h1 : k < 54
  · exact slice_cover (base := 263) (lo := 0) (len := 54) guard_b3_0_54 hk (by omega) (by omega)
  · exact slice_cover (base := 263) (lo := 54) (len := 52) guard_b3_54_106 hk (by omega) (by omega)

/-! ### 4. Combined properties for `vizingProgram`: `hother_nonrec` and `hNoClear` -/

private theorem vizingProgram_procs_eq_of_pos {f : ℕ} {s : Stmt}
    (hf : f ≠ 0) (hs : vizingProgram.procs[f]? = some s) :
    (vizingProgramAt 0).procs[f]? = some s := by
  let tailMods : List (Module String) :=
    vizingHeadTopMods ++ vizingSec7FanMods ++ sec8CoreMods ++ rdictModules
  have hprocs : ∀ k, (vizingProgramAt k).procs =
      vizingMainProg vizingMainCfg.vertArrays vizingMainCfg.poolSlope vizingMainCfg.poolConst
        vizingMainCfg.dictCapConst vizingMainCfg.dpKMin k
        (vizingIdx "log2Word") (vizingIdx "rdictInit") (vizingIdx "initRange")
        (vizingIdx "eulerColor") (vizingIdx "wrapUp") (vizingIdx "writeOutput") ::
      (linkProcs tailMods).map (fun nb => nb.2 vizingIdx) := by
    intro k
    change ((linkProcs (vizingMods k)).map (fun nb => nb.2 (linkIndex (vizingMods k)))) = _
    rw [linkIndex_vizingMods k]
    rfl
  cases f with
  | zero => exact absurd rfl hf
  | succ f' =>
    have h1 : vizingProgram.procs[f' + 1]? =
        ((linkProcs tailMods).map (fun nb => nb.2 vizingIdx))[f']? := by
      change (vizingProgramAt vizingCProg).procs[f' + 1]? = _
      rw [hprocs vizingCProg]; rfl
    have h2 : (vizingProgramAt 0).procs[f' + 1]? =
        ((linkProcs tailMods).map (fun nb => nb.2 vizingIdx))[f']? := by
      rw [hprocs 0]; rfl
    rw [h2, ← h1]
    exact hs

private theorem guard_append4 {α : Type*} {a b c d : List α} {f : ℕ} {P : α → Prop}
    (hf : f < (a ++ b ++ c ++ d).length)
    (ha : ∀ k (hk : k < a.length), f = k → P (a[k]'hk))
    (hb : ∀ k (hk : k < b.length), f = a.length + k → P (b[k]'hk))
    (hc : ∀ k (hk : k < c.length), f = a.length + b.length + k → P (c[k]'hk))
    (hd : ∀ k (hk : k < d.length), f = a.length + b.length + c.length + k → P (d[k]'hk)) :
    P ((a ++ b ++ c ++ d)[f]'hf) := by
  by_cases h1 : f < a.length
  · have h12 : f < (a ++ b).length := by simp [List.length_append]; omega
    have h123 : f < (a ++ b ++ c).length := by simp [List.length_append]; omega
    rw [List.getElem_append_left h123, List.getElem_append_left h12, List.getElem_append_left h1]
    exact ha f h1 rfl
  · by_cases h2 : f < (a ++ b).length
    · have h123 : f < (a ++ b ++ c).length := by simp [List.length_append] at h2 ⊢; omega
      rw [List.getElem_append_left h123, List.getElem_append_left h2,
        List.getElem_append_right (by omega)]
      exact hb (f - a.length) (by simp [List.length_append] at h2; omega) (by omega)
    · by_cases h3 : f < (a ++ b ++ c).length
      · rw [List.getElem_append_left h3, List.getElem_append_right (by omega)]
        have hk : f - (a ++ b).length < c.length := by
          simp [List.length_append] at h2 h3 ⊢; omega
        exact hc (f - (a ++ b).length) hk (by simp [List.length_append] at h2 ⊢; omega)
      · rw [List.getElem_append_right (by omega)]
        have hk : f - (a ++ b ++ c).length < d.length := by
          simp [List.length_append] at hf h3 ⊢; omega
        exact hd (f - (a ++ b ++ c).length) hk (by simp [List.length_append] at h3 ⊢; omega)

private theorem vizingProgram_guard_other {f : ℕ} {s : Stmt}
    (h0 : f ≠ 0) (h3 : f ≠ 3) (hs : vizingProgram.procs[f]? = some s) :
    (∀ g, s.Calls g → f < g) ∧ (∀ g, s.DirectCalls g → g ≠ 267) := by
  have hs0 := vizingProgram_procs_eq_of_pos h0 hs
  have hall : (vizingProgramAt 0).procs =
      (b0Procs ++ b1Procs ++ b2Procs ++ b3Procs).map (fun nb => nb.2 vizingIdx) := by
    change ((linkProcs (vizingMods 0)).map (fun nb => nb.2 (linkIndex (vizingMods 0)))) = _
    simp only [vizingMods, linkProcs_append, b0Procs, b1Procs, b2Procs, b3Procs]
    rfl
  rw [hall, List.getElem?_map] at hs0
  cases hget : (b0Procs ++ b1Procs ++ b2Procs ++ b3Procs)[f]? with
  | none => rw [hget] at hs0; cases hs0
  | some nb =>
    rw [hget] at hs0
    have hnb_eq : nb.2 vizingIdx = s := Option.some.inj (by simpa using hs0)
    obtain ⟨hf_lt, hnb_get⟩ := List.getElem?_eq_some_iff.mp hget
    have hs_eq : s = ((b0Procs ++ b1Procs ++ b2Procs ++ b3Procs)[f]'hf_lt).2 vizingIdx := by
      rw [hnb_get, hnb_eq]
    subst hs_eq
    refine guard_append4 (P := fun nb =>
        (∀ g, (nb.2 vizingIdx).Calls g → f < g) ∧
        (∀ g, (nb.2 vizingIdx).DirectCalls g → g ≠ 267)) hf_lt
      (fun k hk heq => ?_) (fun k hk heq => ?_) (fun k hk heq => ?_) (fun k hk heq => ?_)
    · subst heq; exact guard_block0 hk h0 h3
    · rw [b0Procs_len] at heq; subst heq; exact guard_block1 hk
    · rw [b0Procs_len, b1Procs_len] at heq; subst heq; exact guard_block2 hk
    · rw [b0Procs_len, b1Procs_len, b2Procs_len] at heq; subst heq; exact guard_block3 hk

private theorem directCalls_implies_calls {g : ℕ} {s : Stmt} (h : s.DirectCalls g) : s.Calls g := by
  induction s with
  | call _ f _ => exact h
  | seq s t ihs iht => exact h.elim (fun h1 => Or.inl (ihs h1)) (fun h2 => Or.inr (iht h2))
  | cond _ s t ihs iht => exact h.elim (fun h1 => Or.inl (ihs h1)) (fun h2 => Or.inr (iht h2))
  | loop _ b ih => exact ih h
  | _ => cases h

private theorem eulerColor_no_rdictClear {g : ℕ} {s : Stmt}
    (hs : vizingProgram.procs[3]? = some s) (hdc : s.DirectCalls g) :
    g ≠ 267 := by
  have heul := vizing_placed_euler.get (n := "eulerColor") (by simp [eulerColorMod]; rfl)
  rw [vizingIdx_eulerColor] at heul
  rw [heul] at hs
  have hseq := Option.some.inj hs
  subst hseq
  have hc := eulerColorProg_calls_mem _ _ _ _ _ _ g (directCalls_implies_calls hdc)
  have hkeys := vizingIdx_key_eqs
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem vizingMainProg_calls_mem (vA pS pC dC kM cP fL fR fI fE fW fWO g : ℕ)
    (hc : (vizingMainProg vA pS pC dC kM cP fL fR fI fE fW fWO).Calls g) :
    g = fL ∨ g = fR ∨ g = fI ∨ g = fE ∨ g = fW ∨ g = fWO := by
  unfold vizingMainProg at hc
  simp only [Stmt.Calls] at hc
  tauto

/-- `(rdictProcsOf idx).fInit` is `idx "rdictInit"`. -/
theorem rdictProcsOf_fInit_eq (idx : String → ℕ) :
    (rdictProcsOf idx).fInit = idx "rdictInit" := rfl

/-- `(rdictProcsOf idx).fClear` is `idx "rdictClear"`. -/
theorem rdictProcsOf_fClear_eq (idx : String → ℕ) :
    (rdictProcsOf idx).fClear = idx "rdictClear" := rfl

/-- `vizingDP.fInit` is `vizingIdx "rdictInit"`. -/
theorem vizingDP_fInit : vizingDP.fInit = vizingIdx "rdictInit" :=
  rdictProcsOf_fInit_eq vizingIdx

/-- `vizingDP.fClear` is `vizingIdx "rdictClear"`. -/
theorem vizingDP_fClear : vizingDP.fClear = vizingIdx "rdictClear" :=
  rdictProcsOf_fClear_eq vizingIdx

/-- Under the single-session shared dictionary, `vizingMain` (procedure `0`) never reaches
`vizingDP.fClear` (`rdictClear`). -/
theorem vizing_hNoClear : ∀ g, vizingProgram.Reaches 0 g → g ≠ vizingDP.fClear := by
  have hfC : vizingDP.fClear = 267 := vizingDP_fClear.trans vizingIdx_rdictClear
  rw [hfC]
  refine not_reaches_of_noDirectCall (by omega) fun f s hs g hdc => ?_
  by_cases hf0 : f = 0
  · subst hf0
    have hp0 := vizing_placed_main.get (n := "vizingMain") (by simp [vizingMainMod]; rfl)
    rw [vizingIdx_main] at hp0
    rw [hp0] at hs
    have hseq := Option.some.inj hs
    subst hseq
    have hcalls := vizingMainProg_calls_mem _ _ _ _ _ _ _ _ _ _ _ _ g
      (directCalls_implies_calls hdc)
    obtain ⟨h1, h2, h3, h4, h5, _, h7, _⟩ := vizingIdx_key_eqs
    rcases hcalls with h | h | h | h | h | h
    · rw [h, h1]; decide
    · rw [h, h7]; decide
    · rw [h, h2]; decide
    · rw [h, h3]; decide
    · rw [h, h4]; decide
    · rw [h, h5]; decide
  · by_cases hf3 : f = 3
    · subst hf3; exact eulerColor_no_rdictClear hs hdc
    · exact (vizingProgram_guard_other hf0 hf3 hs).2 g hdc

/-! ### 5. `Theorem11Layout` and `Theorem11Guarded` for `vizingProgram` -/

/-- Complete `Theorem11Layout` (`Vizing/Sec10Prog/Theorem11.lean`) for `vizingProgram`. -/
def vizing_layout : Theorem11Layout where
  mCfg := vizingMainCfg
  cProg := vizingCProg
  p := vizingProgram
  idx := vizingIdx
  dp := vizingDP
  rdictInitName := "rdictInit"
  extName := "extendTo"
  vizingRemName := "vizingBatch"
  hidx0 := vizingIdx_main
  hrdictInit := vizingDP_fInit.symm
  hmainMod := vizing_placed_main
  hlog2Mod := vizing_placed_log2
  hinitMod := vizing_placed_init
  heulerMod := vizing_placed_euler
  hwrapMod := vizing_placed_wrap
  hwrapDetMod := vizing_placed_wrapDet
  hwoMod := vizing_placed_wo
  hsec10Mod := vizing_placed_sec10
  hgraphMod := vizing_placed_graph
  harrayMod := vizing_placed_array
  hdp_mem := rfl
  hdp_cb := rfl
  hdp_kb := rfl
  hdp_kMin := rfl
  hhash_nonDict := vizing_hhash_nonDict
  hNoClear := vizing_hNoClear
  hcProg_lin := vizingCProg_ge_lin
  hcProg_derec := vizingCProg_ge_derec

/-- Complete `Theorem11Guarded` certificate (`Vizing/Sec10Prog/Theorem11.lean`) for
`vizing_layout`. -/
theorem vizing_guarded : Theorem11Guarded vizing_layout := by
  have hk := vizingIdx_key_eqs
  exact {
    h0_log2 := by change 0 < vizingIdx "log2Word"; omega
    h0_rinit := by change 0 < vizingDP.fInit; rw [vizingDP_fInit]; omega
    h0_init := by change 0 < vizingIdx "initRange"; omega
    h0_eul := by change 0 < vizingIdx "eulerColor"; omega
    h0_wrap := by change 0 < vizingIdx "wrapUp"; omega
    h0_wo := by change 0 < vizingIdx "writeOutput"; omega
    heul_deg := by change vizingIdx "eulerColor" < vizingIdx "subMaxDeg"; omega
    heul_base := by change vizingIdx "eulerColor" < vizingIdx "baseCaseColor"; omega
    heul_prep := by change vizingIdx "eulerColor" < vizingIdx "eulerPrepPart"; omega
    heul_post := by change vizingIdx "eulerColor" < vizingIdx "eulerPostComb"; omega
    heul_ext := by change vizingIdx "eulerColor" < vizingIdx "extendTo"; omega
    hother_nonrec := fun f s hf0 hfeul hs g hg => by
      have hf3 : f ≠ 3 := by simpa [vizing_layout, vizingIdx_eulerColor] using hfeul
      exact (vizingProgram_guard_other hf0 hf3 hs).1 g hg
  }

end Vizing.Final11
