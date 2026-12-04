module

public import Vizing.Sec3Prog.BipColorMulti
public import Vizing.Statement.Main

/-!
# Section 3 data structures: combined module bundle, exact space, and word-size bounds

Completes Item 3 of the Section 3 data-structure layer:

* `sec3DSMods`: combines `bipColorMod`, `pathUFForMod`, `pathUFCoreMod`, and `dsMods`
  (`vsetsMod`, `idxSetMod`, `colorCountMod`) into a single deterministic, non-recursive WordRAM
  module list with `sec3DSMods_nodup`, `sec3DSMods_isDeterministic`, `sec3DSMods_isNonRecursive`,
  and `Placed` + `MeetsO` certificates for every module.
* Exact scratch-memory formulas:
  * `pathUFForSpace n K V = n + 8 * V + 7 * K` (dense vertex mapping + `PathUF` + `eb`, `bit`,
    `act`, `inc`, `out`, `lu`, `lv`, `actBuf`; with `V ≤ 2 * K`, at most `n + 23 * K` words).
  * `bipBaseSpace n m Δ = n * Δ + n + 4 * Δ + 14 * m + 22` (plus `2 * m` read-only endpoints and
    `n` reusable zeroed `deg` scratch during init).
  * `bipViewSpace n m Δ cap = n * Δ + 2 * n + m + 13 * cap + 18`.
  * `bipMultiViewSpace n m Δ cap r = r * bipViewSpace n m Δ cap`.
* Word-size fit theorems for `encodeGraph n es` (`Vizing/Statement/Graph.lean`):
  * `pathUFForSpace_lt_two_pow_linearWordSize`: `PathUF` fits even in `linearWordSize 6 (encodeGraph n es)`.
  * `bipBaseSpace_lt_two_pow_wordSize`: `BipBase` fits in Theorem 3.1's `wordSize 4 (encodeGraph n es)`.
  * `sec3DS_totalSpace_lt_two_pow_wordSize`: `BipBase` + `r` parallel `BipView`s + `PathUF` all fit
    simultaneously in `wordSize 8 (encodeGraph n es)` whenever `Δ ≤ max n 1`, `r ≤ n + 2`,
    `cap ≤ 200 * (m + 1)`, and `K ≤ m`, `V ≤ 2 * K`.
  * `sec3DS_totalSpace_exists_wordSize`: for ANY linear constants `R, C` with `r ≤ R * (n + 2)` and
    `cap ≤ C * (m + 1)`, there exists a fixed constant `c` such that all Section 3 structures fit
    simultaneously strictly below `2 ^ wordSize c (encodeGraph n es)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep

namespace Vizing

namespace Sec3

/-! ### Non-recursive decidability helper -/

/-- Decidable check that every procedure call in `s` targets an index strictly greater than `i`. -/
def stmtCallsStrictlyAbove (i : ℕ) : Stmt → Bool
  | .call _ g _ => decide (i < g)
  | .seq s t => stmtCallsStrictlyAbove i s && stmtCallsStrictlyAbove i t
  | .cond _ s t => stmtCallsStrictlyAbove i s && stmtCallsStrictlyAbove i t
  | .loop _ body => stmtCallsStrictlyAbove i body
  | _ => true

theorem stmtCallsStrictlyAbove_sound {i : ℕ} {s : Stmt}
    (h : stmtCallsStrictlyAbove i s = true) : ∀ j, s.Calls j → i < j := by
  induction s with
  | call _ g _ =>
    intro j hj
    simp only [Stmt.Calls] at hj
    subst hj
    simpa [stmtCallsStrictlyAbove] using h
  | seq s t ihs iht =>
    intro j hj
    simp only [stmtCallsStrictlyAbove, Bool.and_eq_true] at h
    rcases hj with hs | ht
    · exact ihs h.1 j hs
    · exact iht h.2 j ht
  | cond _ s t ihs iht =>
    intro j hj
    simp only [stmtCallsStrictlyAbove, Bool.and_eq_true] at h
    rcases hj with hs | ht
    · exact ihs h.1 j hs
    · exact iht h.2 j ht
  | loop _ body ih =>
    intro j hj
    exact ih h j hj
  | nop => intro _ h; exact nomatch h
  | assign _ _ => intro _ h; exact nomatch h
  | store _ _ => intro _ h; exact nomatch h
  | rand _ => intro _ h; exact nomatch h
  | ret _ => intro _ h; exact nomatch h

def stmtNoCalls : Stmt → Bool
  | .call _ _ _ => false
  | .seq s t => stmtNoCalls s && stmtNoCalls t
  | .cond _ s t => stmtNoCalls s && stmtNoCalls t
  | .loop _ body => stmtNoCalls body
  | _ => true

theorem stmtCallsStrictlyAbove_of_noCalls {i : ℕ} {s : Stmt} (h : stmtNoCalls s = true) :
    stmtCallsStrictlyAbove i s = true := by
  induction s with
  | call => simp [stmtNoCalls] at h
  | seq _ _ ihs iht =>
    simp only [stmtNoCalls, Bool.and_eq_true] at h
    simp [stmtCallsStrictlyAbove, ihs h.1, iht h.2]
  | cond _ _ _ ihs iht =>
    simp only [stmtNoCalls, Bool.and_eq_true] at h
    simp [stmtCallsStrictlyAbove, ihs h.1, iht h.2]
  | loop _ _ ih => exact ih h
  | _ => rfl

/-- A linked program is non-recursive if every procedure `(name, body)` in every module `m ∈ ms`
only calls procedure indices strictly greater than `linkIndex ms name`. -/
theorem link_isNonRecursive {ι : Type} [DecidableEq ι] {ms : List (WordRAM.Module ι)}
    (hnd : (linkNames ms).Nodup)
    (h : ∀ m ∈ ms, ∀ q ∈ m.procs, ∀ j,
      (q.2 (linkIndex ms)).Calls j → linkIndex ms q.1 < j) :
    (link ms).IsNonRecursive := by
  intro i s hs j hj
  unfold link linkProcs at hs
  rw [List.getElem?_eq_some_iff] at hs
  obtain ⟨hi, rfl⟩ := hs
  rw [List.getElem_map] at hj
  have hi' : i < (ms.flatMap fun m => m.procs).length := by simpa using hi
  set q := (ms.flatMap fun m => m.procs)[i]'hi' with hq
  have hmem : q ∈ ms.flatMap fun m => m.procs := List.getElem_mem hi'
  obtain ⟨m, hm, hqm⟩ := List.mem_flatMap.mp hmem
  have hidx : linkIndex ms q.1 = i := by
    have hi'' : i < (linkNames ms).length := by simpa [linkNames, linkProcs] using hi'
    have hname : (linkNames ms)[i]'hi'' = q.1 := by
      simp [linkNames, linkProcs, hq]
    unfold linkIndex
    rw [← hname]
    exact hnd.idxOf_getElem i hi''
  rw [← hidx]
  exact h m hm q hqm j hj

theorem link_isNonRecursive_of_check {ι : Type} [DecidableEq ι] {ms : List (WordRAM.Module ι)}
    (hnd : (linkNames ms).Nodup)
    (h : ∀ m ∈ ms, ∀ q ∈ m.procs,
      stmtCallsStrictlyAbove (linkIndex ms q.1) (q.2 (linkIndex ms)) = true) :
    (link ms).IsNonRecursive :=
  link_isNonRecursive hnd fun m hm q hq j hj => stmtCallsStrictlyAbove_sound (h m hm q hq) j hj

/-! ### Combined Section 3 data-structure module bundle (`sec3DSMods`) -/

/-- All Section 3 data-structure modules (`bipColorMod`, `pathUFForMod`, `pathUFCoreMod`, plus
`dsMods = [vsetsMod, idxSetMod, colorCountMod]`), ordered so every call goes to a strictly higher
procedure index. -/
def sec3DSMods : List (Module String) :=
  [bipColorMod, pathUFForMod, pathUFCoreMod, vsetsMod, idxSetMod, colorCountMod]

theorem sec3DSMods_eq_append :
    sec3DSMods = [bipColorMod, pathUFForMod, pathUFCoreMod] ++ dsMods := rfl

theorem sec3DSMods_nodup : (linkNames sec3DSMods).Nodup :=
  nodup_of_check (by decide)

theorem sec3DSMods_isDeterministic : (link sec3DSMods).IsDeterministic := by
  apply link_isDeterministic
  intro m hm
  simp only [sec3DSMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact bipColorMod_noRand
  · exact pathUFForMod_noRand
  · exact pathUFCoreMod_noRand
  · exact vsetsMod_noRand
  · exact idxSetMod_noRand
  · exact colorCountMod_noRand

theorem sec3DSMods_isNonRecursive : (link sec3DSMods).IsNonRecursive := by
  refine link_isNonRecursive_of_check sec3DSMods_nodup ?_
  intro m hm
  simp only [sec3DSMods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [bipColorMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  · simp only [pathUFForMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  · simp only [pathUFCoreMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  · simp only [vsetsMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  · simp only [idxSetMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  · set pre := [bipColorMod, pathUFForMod, pathUFCoreMod, vsetsMod, idxSetMod]
    have hnd' : (linkNames (pre ++ colorCountMod :: [])).Nodup := sec3DSMods_nodup
    have hInit : linkIndex sec3DSMods "colorCountInit" = (linkProcs pre).length + 7 :=
      linkIndex_eq (pre := pre) (post := []) (m := colorCountMod) hnd' 7 (by decide)
    have hFreq : linkIndex sec3DSMods "ccInitFreq" = (linkProcs pre).length + 8 :=
      linkIndex_eq (pre := pre) (post := []) (m := colorCountMod) hnd' 8 (by decide)
    have hSuf : linkIndex sec3DSMods "ccInitSuffix" = (linkProcs pre).length + 9 :=
      linkIndex_eq (pre := pre) (post := []) (m := colorCountMod) hnd' 9 (by decide)
    have hPlc : linkIndex sec3DSMods "ccInitPlace" = (linkProcs pre).length + 10 :=
      linkIndex_eq (pre := pre) (post := []) (m := colorCountMod) hnd' 10 (by decide)
    have hShf : linkIndex sec3DSMods "ccInitShift" = (linkProcs pre).length + 11 :=
      linkIndex_eq (pre := pre) (post := []) (m := colorCountMod) hnd' 11 (by decide)
    have h1 : linkIndex sec3DSMods "colorCountInit" < linkIndex sec3DSMods "ccInitFreq" := by omega
    have h2 : linkIndex sec3DSMods "colorCountInit" < linkIndex sec3DSMods "ccInitSuffix" := by omega
    have h3 : linkIndex sec3DSMods "colorCountInit" < linkIndex sec3DSMods "ccInitPlace" := by omega
    have h4 : linkIndex sec3DSMods "colorCountInit" < linkIndex sec3DSMods "ccInitShift" := by omega
    simp only [colorCountMod, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' apply And.intro
    all_goals first
      | exact stmtCallsStrictlyAbove_of_noCalls rfl
      | (simp only [colorCountInit, stmtCallsStrictlyAbove, h1, h2, h3, h4, decide_true,
          Bool.and_self])

theorem sec3DSMods_placed_bipColor : bipColorMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

theorem sec3DSMods_placed_pathUFFor : pathUFForMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

theorem sec3DSMods_placed_pathUFCore : pathUFCoreMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

theorem sec3DSMods_placed_vsets : vsetsMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

theorem sec3DSMods_placed_idxSet : idxSetMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

theorem sec3DSMods_placed_colorCount : colorCountMod.Placed (link sec3DSMods) (linkIndex sec3DSMods) :=
  link_placed sec3DSMods_nodup (by unfold sec3DSMods; wram_module_mem)

/-! ### Exact memory-usage formulas and `encodeGraph` word-size fit theorems -/

/-- Exact total scratch-memory size (in words) used by the `PathUF` `for`-loop structure
(`vNode[n]`, `actBuf[2K]`, `lu[K]`, `lv[K]`, `uf[7V]`, `eb[K]`, `bit[kAB]`, `act[kPhi]` with
`kAB + kPhi = K`, `inc[V]`, `out[K]`): `n + 8 * V + 7 * K` words. -/
def pathUFForSpace (n K V : ℕ) : ℕ :=
  n + 8 * V + 7 * K

/-- Lower bound on `N = input.length + input.foldr max 0 + 2` for `input = encodeGraph n es`. -/
theorem encodeGraph_N_ge (n : ℕ) (es : List (Fin n × Fin n)) :
    let input := encodeGraph n es
    n + 2 * es.length + 4 ≤ input.length + input.foldr max 0 + 2 ∧
    es.length + 2 * es.length + 4 ≤ input.length + input.foldr max 0 + 2 := by
  dsimp only [encodeGraph]
  have hlen : (n :: es.length :: es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).length =
      2 + 2 * es.length := by
    induction es with
    | nil => simp
    | cons _ tl ih => simp at ih ⊢; omega
  have hmax_n : n ≤ (n :: es.length :: es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).foldr max 0 := by
    simp
  have hmax_m : es.length ≤ (n :: es.length :: es.flatMap fun e => [(e.1 : ℕ), (e.2 : ℕ)]).foldr max 0 := by
    simp only [List.foldr_cons]
    exact le_trans (le_max_left _ _) (le_max_right _ _)
  rw [hlen]
  exact ⟨by omega, by omega⟩

theorem lt_two_pow_log_succ (N : ℕ) : N + 1 ≤ 2 ^ (Nat.log 2 N + 1) :=
  Nat.lt_pow_succ_log_self (by omega : 1 < 2) N

theorem two_pow_linearWordSize_ge (c : ℕ) (input : List ℕ) :
    2 ^ c * (input.length + input.foldr max 0 + 3) ≤ 2 ^ linearWordSize c input := by
  unfold linearWordSize
  rw [Nat.mul_comm (2 ^ c), Nat.pow_add]
  exact Nat.mul_le_mul_right (2 ^ c) (lt_two_pow_log_succ _)

theorem two_pow_wordSize_ge (c : ℕ) (input : List ℕ) :
    (input.length + input.foldr max 0 + 3) ^ c ≤ 2 ^ wordSize c input := by
  unfold wordSize
  rw [Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left (lt_two_pow_log_succ _) c

/-- `PathUF` (`pathUFForSpace n K V`) fits strictly below `2 ^ linearWordSize 6 (encodeGraph n es)`
whenever `K ≤ es.length` and `V ≤ 2 * K` (linear word size suffices for `PathUF` alone!). -/
theorem pathUFForSpace_lt_two_pow_linearWordSize (n : ℕ) (es : List (Fin n × Fin n))
    {K V : ℕ} (hK : K ≤ es.length) (hV : V ≤ 2 * K) :
    pathUFForSpace n K V + 64 < 2 ^ linearWordSize 6 (encodeGraph n es) := by
  have h1 := two_pow_linearWordSize_ge 6 (encodeGraph n es)
  have hN := (encodeGraph_N_ge n es).1
  unfold pathUFForSpace
  have hpow : (2 : ℕ) ^ 6 = 64 := by decide
  rw [hpow] at h1
  omega

/-- `BipBase` (`bipBaseSpace n m Δ`, plus `2 * m` read-only endpoints and `n` init degree cells)
fits strictly below Theorem 3.1's `2 ^ wordSize 4 (encodeGraph n es)` whenever `Δ ≤ max n 1`. -/
theorem bipBaseSpace_lt_two_pow_wordSize (n : ℕ) (es : List (Fin n × Fin n)) {Δ : ℕ}
    (hΔ : Δ ≤ max n 1) :
    bipBaseSpace n es.length Δ + 2 * es.length + n + 64 < 2 ^ wordSize 4 (encodeGraph n es) := by
  set m := es.length
  set N := (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 3
  have hpow := two_pow_wordSize_ge 4 (encodeGraph n es)
  have hN : n + 2 * m + 5 ≤ N := by have := (encodeGraph_N_ge n es).1; dsimp only [N]; omega
  have hN5 : 5 ≤ N := by omega
  have hΔN : Δ ≤ N := by omega
  have hLHS : bipBaseSpace n m Δ + 2 * m + n + 64 ≤ 20 * N ^ 2 := by
    unfold bipBaseSpace
    nlinarith
  have hlt : 20 * N ^ 2 < N ^ 4 := by
    have hN2 : 20 < N ^ 2 := by nlinarith
    have hN2_pos : 0 < N ^ 2 := by nlinarith
    calc 20 * N ^ 2 < N ^ 2 * N ^ 2 := Nat.mul_lt_mul_of_pos_right hN2 hN2_pos
      _ = N ^ 4 := by ring
  exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hlt hpow)

/-- All Section 3 data structures (`BipBase` + `r` parallel `BipView`s + `PathUF` + read-only
endpoints and reusable init/map buffers) fit simultaneously strictly below Theorem 3.1's
`2 ^ wordSize 8 (encodeGraph n es)` whenever `Δ ≤ max n 1`, `r ≤ n + 2`, `cap ≤ 200 * (m + 1)`,
`K ≤ m`, and `V ≤ 2 * K`. -/
theorem sec3DS_totalSpace_lt_two_pow_wordSize (n : ℕ) (es : List (Fin n × Fin n))
    {Δ r cap K V : ℕ} (hΔ : Δ ≤ max n 1) (hr : r ≤ n + 2) (hcap : cap ≤ 200 * (es.length + 1))
    (hK : K ≤ es.length) (hV : V ≤ 2 * K) :
    bipBaseSpace n es.length Δ + bipMultiViewSpace n es.length Δ cap r +
      pathUFForSpace n K V + 2 * es.length + n + 64 <
    2 ^ wordSize 8 (encodeGraph n es) := by
  set m := es.length
  set N := (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 3
  have hpow := two_pow_wordSize_ge 8 (encodeGraph n es)
  have hN : n + 2 * m + 5 ≤ N := by have := (encodeGraph_N_ge n es).1; dsimp only [N]; omega
  have hN5 : 5 ≤ N := by omega
  have hΔN : Δ ≤ N := by omega
  have hrN : r ≤ N := by omega
  have hview : bipViewSpace n m Δ cap ≤ 1500 * N ^ 2 := by
    unfold bipViewSpace
    nlinarith
  have hmulti : bipMultiViewSpace n m Δ cap r ≤ 1500 * N ^ 3 := by
    unfold bipMultiViewSpace
    calc r * bipViewSpace n m Δ cap ≤ N * (1500 * N ^ 2) := Nat.mul_le_mul hrN hview
      _ = 1500 * N ^ 3 := by ring
  have hbase : bipBaseSpace n m Δ + 2 * m + n + 64 ≤ 20 * N ^ 2 := by
    unfold bipBaseSpace; nlinarith
  have hpuf : pathUFForSpace n K V ≤ 12 * N := by
    unfold pathUFForSpace; omega
  have hLHS : bipBaseSpace n m Δ + bipMultiViewSpace n m Δ cap r +
      pathUFForSpace n K V + 2 * m + n + 64 ≤ 2000 * N ^ 3 := by
    nlinarith
  have hlt : 2000 * N ^ 3 < N ^ 8 := by
    have hN5_pow : 2000 < N ^ 5 := by
      have : 5 ^ 5 ≤ N ^ 5 := Nat.pow_le_pow_left hN5 5
      omega
    have hN3_pos : 0 < N ^ 3 := by positivity
    calc 2000 * N ^ 3 < N ^ 5 * N ^ 3 := Nat.mul_lt_mul_of_pos_right hN5_pow hN3_pos
      _ = N ^ 8 := by ring
  exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hlt hpow)

/-- General word-size fit theorem for arbitrary constants `R, C`: for any `R, C : ℕ`, there exists
a fixed word-size constant `c` such that on every graph `encodeGraph n es` with `Δ ≤ max n 1`,
`r ≤ R * (n + 2)`, `cap ≤ C * (m + 1)`, `K ≤ m`, `V ≤ 2 * K`, all Section 3 structures fit
simultaneously strictly below `2 ^ wordSize c (encodeGraph n es)`. -/
theorem sec3DS_totalSpace_exists_wordSize (R C : ℕ) :
    ∃ c : ℕ, ∀ (n : ℕ) (es : List (Fin n × Fin n)) {Δ r cap K V : ℕ},
      Δ ≤ max n 1 → r ≤ R * (n + 2) → cap ≤ C * (es.length + 1) →
      K ≤ es.length → V ≤ 2 * K →
      bipBaseSpace n es.length Δ + bipMultiViewSpace n es.length Δ cap r +
        pathUFForSpace n K V + 2 * es.length + n + 64 <
      2 ^ wordSize c (encodeGraph n es) := by
  let M : ℕ := R * (13 * C + 25) + 50
  refine ⟨Nat.log 2 M + 5, fun n es Δ r cap K V hΔ hr hcap hK hV => ?_⟩
  set m := es.length
  set N := (encodeGraph n es).length + (encodeGraph n es).foldr max 0 + 3
  have hpow := two_pow_wordSize_ge (Nat.log 2 M + 5) (encodeGraph n es)
  have hN : n + 2 * m + 5 ≤ N := by have := (encodeGraph_N_ge n es).1; dsimp only [N]; omega
  have hN5 : 5 ≤ N := by omega
  have hΔN : Δ ≤ N := by omega
  have hview : bipViewSpace n m Δ cap ≤ (13 * C + 25) * N ^ 2 := by
    unfold bipViewSpace
    have h1 : 13 * cap ≤ 13 * C * (m + 1) := by nlinarith
    have h2 : m + 1 ≤ N := by omega
    have h3 : 13 * C * (m + 1) ≤ 13 * C * N ^ 2 :=
      Nat.mul_le_mul_left (13 * C) (by nlinarith)
    nlinarith
  have hmulti : bipMultiViewSpace n m Δ cap r ≤ R * (13 * C + 25) * N ^ 3 := by
    unfold bipMultiViewSpace
    have hrN : r ≤ R * N := by nlinarith
    calc r * bipViewSpace n m Δ cap ≤ (R * N) * ((13 * C + 25) * N ^ 2) := Nat.mul_le_mul hrN hview
      _ = R * (13 * C + 25) * N ^ 3 := by ring
  have hbase : bipBaseSpace n m Δ + 2 * m + n + 64 ≤ 20 * N ^ 2 := by
    unfold bipBaseSpace; nlinarith
  have hpuf : pathUFForSpace n K V ≤ 12 * N := by
    unfold pathUFForSpace; omega
  have hLHS : bipBaseSpace n m Δ + bipMultiViewSpace n m Δ cap r +
      pathUFForSpace n K V + 2 * m + n + 64 ≤ M * N ^ 3 := by
    dsimp only [M]
    nlinarith
  have hM_lt : M < N ^ (Nat.log 2 M + 2) := by
    have h1 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) M
    have h2 : 2 ^ (Nat.log 2 M + 1) ≤ N ^ (Nat.log 2 M + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have h3 : N ^ (Nat.log 2 M + 1) ≤ N ^ (Nat.log 2 M + 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hlt : M * N ^ 3 < N ^ (Nat.log 2 M + 5) := by
    have hN3_pos : 0 < N ^ 3 := by positivity
    calc M * N ^ 3 < N ^ (Nat.log 2 M + 2) * N ^ 3 := Nat.mul_lt_mul_of_pos_right hM_lt hN3_pos
      _ = N ^ (Nat.log 2 M + 5) := by rw [← Nat.pow_add]
  exact lt_of_le_of_lt hLHS (lt_of_lt_of_le hlt hpow)

end Sec3

end Vizing
