module

public import Vizing.Sec3Prog.BipColorDef
public import WordRAM.Sep.ProbSpec
public import WordRAM.Sep.CostSpec

/-!
# Lemma 3.2 callee specification on WordRAM programs (`Lemma32Spec`)

States what the Theorem 3.1 recursion (`Vizing/Sec3Top/`) needs from a single invocation of
**Lemma 3.2** (`lem:main:bipartite`, Section 3 of `bipartite.tex`) on the verified Section 3
base coloring structure `bipBase` (`Vizing/Sec3Prog/BipColorDef.lean`).

* `edgeFinsetOfList m xs`: converts a list `xs : List ℕ` of local edge indices `< m` into
  `Finset (Fin m)`.
* `Lemma32Cfg`: resource configuration of the Lemma 3.2 implementation (scratch size
  `scratchSize n m' Δ` bounded uniformly by `scratchBound n m`, polynomial space and word-size
  bounds, and step constant `C32`).
* `lemma32Spec`: separation-logic specification for one call `fL32(h, uPtr, uLen, scrPtr)`:
  - **Pre**: `bipBase h cfg G χ` holding a proper partial `Δ`-edge coloring `χ` of a bipartite
    graph `G` with `2 ≤ Δ ≤ m'`, a read-only array `uList` at `uPtr` encoding a nonempty uncolored
    matching `U ⊆ Fin m'`, and `l32Cfg.scratchSize n m' Δ` zeroed scratch cells at `scrPtr`.
  - **Post**: `bipBase h cfg G χ'` holding an extension `G.ExtendsTo Δ χ χ' C` to a subset
    `C ⊆ U` with `U.card ≤ 20 * Δ * C.card` and `1 ≤ C.card`, `uList` intact, and the scratch
    region returned completely zeroed (`Assn.free`).
* `Lemma32MeetsP`: one fixed procedure `fL32` (independent of the confidence parameter `d`)
  satisfying `MeetsP` with step bound
  `C32 * d * (Nat.log 2 (max n 2) + 1) ^ 2 * (m' / Δ + 1)` and failure probability at most
  `((max n 2) ^ d)⁻¹` for every `d ≥ 1`.

**Discharging theorem (`Vizing/Sec3Prog/`).** This specification is discharged by the Section 3
Lemma 3.2 implementation in `Vizing/Sec3Prog/` on `bipBase`, `bipViews`, `PathUF`, and the
`TriP.loop_retry` amplification loop (running `r = Nat.log 2 (max n 2) + 1` interleaved copies
of Algorithm 1 per batch—each performing its `for` loop on `PathUF` in `O((m'/Δ + 1) log n)`
steps—and retrying on batch failure, so one program independent of `d` achieves failure
`≤ ((max n 2) ^ d)⁻¹` within `d` batches). The mathematical model is
`Vizing.Bipartite.lemma_3_2` (`Vizing/Bipartite/Lemma32.lean`), which uses `bipBaseTwoLeastCommon`
(backed by `colorCount` inside `bipBase`, the `O(1)` sorted-count structure of `ds.tex:18`,
footnote, in place of the balanced search tree of `bipartite.tex:35`).

* `Lemma32Cfg.sample` and `lemma32_pure_pre_satisfiable`: non-vacuity check on `K_{1,2}` showing
  that `Lemma32Cfg` and all preconditions of `lemma32Spec` hold simultaneously.
-/

@[expose] public section

open WordRAM WordRAM.Sep
open scoped ENNReal

namespace Vizing

namespace Sec3Top

open Vizing.Sec3 EdgeGraph Bipartite

/-! ### Edge-list to `Finset (Fin m)` conversion -/

/-- Convert a list `xs : List ℕ` of local edge indices into the corresponding `Finset (Fin m)`. -/
def edgeFinsetOfList (m : ℕ) (xs : List ℕ) : Finset (Fin m) :=
  (xs.filterMap fun e => if h : e < m then some (⟨e, h⟩ : Fin m) else none).toFinset

theorem mem_edgeFinsetOfList_iff {m : ℕ} {xs : List ℕ} {e : Fin m} :
    e ∈ edgeFinsetOfList m xs ↔ e.1 ∈ xs := by
  simp only [edgeFinsetOfList, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, he⟩
    split_ifs at he with hlt
    simp only [Option.some.injEq] at he
    cases he
    exact hi
  · intro he
    exact ⟨e.1, he, by simp [e.2]⟩

theorem edgeFinsetOfList_nil (m : ℕ) : edgeFinsetOfList m [] = ∅ := rfl

theorem card_edgeFinsetOfList_of_nodup {m : ℕ} {xs : List ℕ}
    (hnd : xs.Nodup) (hlt : ∀ e ∈ xs, e < m) :
    (edgeFinsetOfList m xs).card = xs.length := by
  have hfm : (xs.filterMap fun i => if h : i < m then some (⟨i, h⟩ : Fin m) else none) =
      xs.pmap (fun i hi => (⟨i, hi⟩ : Fin m)) hlt := by
    induction xs with
    | nil => rfl
    | cons i t ih =>
      have hi : i < m := hlt i (List.mem_cons_self ..)
      have ht : ∀ x ∈ t, x < m := fun x hx => hlt x (List.mem_cons_of_mem _ hx)
      have hndt : t.Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.filterMap_cons, hi, ↓reduceDIte, List.pmap]
      exact congrArg _ (ih hndt ht)
  have hnd_pmap : (xs.pmap (fun i hi => (⟨i, hi⟩ : Fin m)) hlt).Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro a b hab
    simp only [List.getElem_pmap, Fin.mk.injEq] at hab
    have ha : a.val < xs.length := by simpa [List.length_pmap] using a.isLt
    have hb : b.val < xs.length := by simpa [List.length_pmap] using b.isLt
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp hab)
  unfold edgeFinsetOfList
  rw [hfm, List.toFinset_card_of_nodup hnd_pmap, List.length_pmap]

/-! ### Lemma 3.2 resource configuration and specification -/

/-- Resource and step-constant configuration for a WordRAM implementation of Lemma 3.2
(`BipartiteExtension`, Section 3 of `bipartite.tex`). -/
structure Lemma32Cfg where
  /-- Zeroed scratch words required for one call of Lemma 3.2 on `(n, m', Δ)`. -/
  scratchSize : ℕ → ℕ → ℕ → ℕ
  /-- Uniform scratch-buffer size for `(n, m)` covering every subgraph with `m' ≤ m`, `2 ≤ Δ ≤ m'`,
  and `Δ ≤ n`. -/
  scratchBound : ℕ → ℕ → ℕ
  /-- Monotonicity bound connecting `scratchSize` to the reusable top-level `scratchBound`. -/
  hscratch_le : ∀ n m m' Δ, m' ≤ m → 2 ≤ Δ → Δ ≤ m' → Δ ≤ n →
    scratchSize n m' Δ ≤ scratchBound n m
  /-- Polynomial space coefficient for `scratchBound`. -/
  scratchCoeff : ℕ
  /-- Polynomial space exponent for `scratchBound`. -/
  scratchExp : ℕ
  /-- `scratchBound n m` grows at most polynomially in `n + m + 2` (fits in `wordSize c`). -/
  hscratch_poly : ∀ n m, scratchBound n m ≤ scratchCoeff * (n + m + 2) ^ scratchExp
  /-- Minimum word-value bound `wordBound n m' Δ < 2 ^ w` needed by Lemma 3.2 on `(n, m', Δ)`. -/
  wordBound : ℕ → ℕ → ℕ → ℕ
  /-- Polynomial word-bound coefficient. -/
  wordCoeff : ℕ
  /-- Polynomial word-bound exponent. -/
  wordExp : ℕ
  /-- `wordBound n m' Δ` grows at most polynomially in `n + m' + 2` (fits in `wordSize c`). -/
  hword_poly : ∀ n m' Δ, Δ ≤ n → wordBound n m' Δ ≤ wordCoeff * (n + m' + 2) ^ wordExp
  /-- Step constant `C₃₂` in `C₃₂ * d * (Nat.log 2 (max n 2) + 1) ^ 2 * (m' / Δ + 1)`. -/
  C32 : ℕ

/-- Logical input for one invocation of the Lemma 3.2 callee. -/
structure Lemma32Input where
  cfg : BipBaseCfg
  G : EdgeGraph (Fin cfg.n) (Fin cfg.m)
  χ : Fin cfg.m → Option ℕ
  uList : List ℕ

/-- Separation-logic specification of one call `fL32(h, uPtr, uLen, scrPtr)` of **Lemma 3.2**
(`lem:main:bipartite`, Section 3): given `bipBase h cfg G χ` on a bipartite graph `G` with
`2 ≤ Δ ≤ m'`, a read-only array `uList` encoding a nonempty uncolored matching `U`, and zeroed
scratch of size `l32Cfg.scratchSize n m' Δ`, updates `bipBase` to a partial `Δ`-coloring `χ'`
extending `χ` to a subset `C ⊆ U` with `U.card ≤ 20 * Δ * C.card` and `1 ≤ C.card`, returning
`0` with `uList` preserved and all scratch returned zeroed (`Assn.free`). -/
def lemma32Spec (l32Cfg : Lemma32Cfg) (w : ℕ) : Spec Lemma32Input where
  pre x args :=
    let U := edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        x.G.toSimpleGraph.IsBipartite ∧
        2 ≤ x.cfg.Δ ∧
        x.cfg.Δ ≤ x.cfg.m ∧
        x.uList.Nodup ∧
        0 < x.uList.length ∧
        (∀ e ∈ x.uList, e < x.cfg.m) ∧
        x.G.IsMatching U ∧
        (∀ e ∈ U, x.χ e = none) ∧
        l32Cfg.wordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ w⌝ *
      bipBase h x.cfg x.G x.χ *
      Assn.list uPtr x.uList *
      Assn.free scrPtr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)
  post x args v :=
    let U := edgeFinsetOfList x.cfg.m x.uList
    ⨆ (h : ℕ) (uPtr : ℕ) (scrPtr : ℕ) (χ' : Fin x.cfg.m → Option ℕ) (C : Finset (Fin x.cfg.m)),
      ⌜args = [h, uPtr, x.uList.length, scrPtr] ∧
        v = 0 ∧
        x.G.ExtendsTo x.cfg.Δ x.χ χ' C ∧
        C ⊆ U ∧
        U.card ≤ 20 * x.cfg.Δ * C.card ∧
        1 ≤ C.card⌝ *
      bipBase h x.cfg x.G χ' *
      Assn.list uPtr x.uList *
      Assn.free scrPtr (l32Cfg.scratchSize x.cfg.n x.cfg.m x.cfg.Δ)

/-- Step-count budget of one call of Lemma 3.2 at confidence parameter `d ≥ 1`. -/
def lemma32Cost (l32Cfg : Lemma32Cfg) (d n m Δ : ℕ) : ℕ :=
  l32Cfg.C32 * d * (Nat.log 2 (max n 2) + 1) ^ 2 * (m / Δ + 1)

/-- **Lemma 3.2 callee contract (`Lemma32MeetsP`)**: one fixed procedure `fL32` in program `p`
(independent of `d`) satisfies `lemma32Spec l32Cfg w` within
`l32Cfg.C32 * d * (Nat.log 2 (max n 2) + 1) ^ 2 * (m' / Δ + 1)` steps with probability at least
`1 - (max n 2)^{-d}` for every `d ≥ 1`. -/
def Lemma32MeetsP (l32Cfg : Lemma32Cfg) (w : ℕ) (p : Program) (fL32 : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    MeetsP w p fL32
      ((lemma32Spec l32Cfg w).withCost fun x _ =>
        lemma32Cost l32Cfg d x.cfg.n x.cfg.m x.cfg.Δ)
      (fun x _ => (((max x.cfg.n 2 : ℕ) : ENNReal) ^ d)⁻¹)

theorem noDebt_lemma32Spec_post (l32Cfg : Lemma32Cfg) (w : ℕ) (x : Lemma32Input)
    (args : List ℕ) (v : ℕ) :
    Assn.NoDebt ((lemma32Spec l32Cfg w).post x args v) :=
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
  Assn.noDebt_iSup fun _ => Assn.noDebt_iSup fun _ =>
    (((Assn.noDebt_pure _).mul (noDebt_bipBase _ _ _ _)).mul
      (Assn.noDebt_list _ _)).mul (Assn.noDebt_free _ _)

/-! ### Non-vacuity witness for `Lemma32Cfg` and `lemma32Spec` -/

/-- Sample `Lemma32Cfg` matching the `O(n² log n + m log n)` space of `sec3DS_totalSpace`
(`Vizing/Sec3Prog/Bundle.lean`). -/
def Lemma32Cfg.sample : Lemma32Cfg where
  scratchSize n m _ := (n + m + 2) ^ 4
  scratchBound n m := (n + m + 2) ^ 4
  hscratch_le n m m' _ hm _ _ _ := Nat.pow_le_pow_left (by omega) 4
  scratchCoeff := 1
  scratchExp := 4
  hscratch_poly n m := by simp
  wordBound n m _ := (n + m + 2) ^ 4
  wordCoeff := 1
  wordExp := 4
  hword_poly n m' _ _ := by simp
  C32 := 10000

/-- Bipartite star `K_{1,2}` on `Fin 3` with 2 edges `0-1` and `0-2` (`Δ = 2, m = 2`). -/
private def star2Graph : EdgeGraph (Fin 3) (Fin 2) where
  edges := Finset.univ
  ends
    | 0 => s(0, 1)
    | 1 => s(0, 2)
  loopless e _ := by fin_cases e <;> decide

private theorem star2Graph_isBipartite : star2Graph.toSimpleGraph.IsBipartite := by
  refine ⟨⟨fun v => if v.1 = 0 then 0 else 1, fun {u v} ⟨e, _, he⟩ => ?_⟩⟩
  fin_cases e <;> fin_cases u <;> fin_cases v <;> simp_all [star2Graph]

private theorem star2Graph_maxDeg : star2Graph.maxDeg ≤ 2 := by
  refine Finset.sup_le fun v _ => ?_
  have hsub : star2Graph.incident v ⊆ Finset.univ := Finset.subset_univ _
  have hle := Finset.card_le_card hsub
  simpa [EdgeGraph.deg] using hle

/-- Non-vacuity check: all pure preconditions of `lemma32Spec` (and `BipBaseInv`) hold
simultaneously on `K_{1,2}` with `Lemma32Cfg.sample` at `w = 16`. -/
theorem lemma32_pure_pre_satisfiable :
    ∃ x : Lemma32Input,
      x.G.toSimpleGraph.IsBipartite ∧
      1 ≤ x.cfg.Δ ∧
      x.G.maxDeg ≤ x.cfg.Δ ∧
      2 ≤ x.cfg.Δ ∧
      x.cfg.Δ ≤ x.cfg.m ∧
      x.uList.Nodup ∧
      0 < x.uList.length ∧
      (∀ e ∈ x.uList, e < x.cfg.m) ∧
      x.G.IsMatching (edgeFinsetOfList x.cfg.m x.uList) ∧
      (∀ e ∈ edgeFinsetOfList x.cfg.m x.uList, x.χ e = none) ∧
      Lemma32Cfg.sample.wordBound x.cfg.n x.cfg.m x.cfg.Δ < 2 ^ 16 := by
  let cfg := BipBaseCfg.sequential 10 3 2 2 0 2
  refine ⟨⟨cfg, star2Graph, fun _ => none, [0]⟩, star2Graph_isBipartite,
    by decide, star2Graph_maxDeg, by decide, by decide, by simp, by simp, by decide, ?_, ?_, ?_⟩
  · refine ⟨Finset.subset_univ _, fun e₁ h₁ e₂ h₂ hne => ?_⟩
    have he1 : e₁.1 = 0 := by simpa [mem_edgeFinsetOfList_iff] using h₁
    have he2 : e₂.1 = 0 := by simpa [mem_edgeFinsetOfList_iff] using h₂
    exact absurd (Fin.ext (he1.trans he2.symm)) hne
  · intro _ _; rfl
  · decide

end Sec3Top

end Vizing
