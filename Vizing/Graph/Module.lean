module

public import WordRAM.Module
public import WordRAM.Space
public import WordRAM.Sep.Layout
public import WordRAM.Entry
public import Vizing.Statement.Main
public import Vizing.Graph.EulerProg

/-!
# Bundled WordRAM module for graph procedures and the Euler partition

Bundles all graph and Euler-partition procedures of `Vizing/Graph/` into a single
`Module String` (`graphMod`), ordered top-down (callers before callees) so that linking
`[graphMod, arrayMod]` (or `[callerMod, graphMod, arrayMod]`) is strictly non-recursive
(`Program.IsNonRecursive`) and deterministic (`Module.NoRand`).

Main exports:
- `graphMod : Module String` (depends only on `"fill"` from `WordRAM.Std.arrayMod`).
- `graphMod_noRand`: `graphMod.NoRand`.
- `graphMod_names_nodup`, `graphMod_arrayMod_nodup`: distinct procedure names.
- `graphMod_arrayMod_nonRecursive`: `(link [graphMod, arrayMod]).IsNonRecursive`.
- `graphMod_meets` and `graphMod_meetsO`: specifications and `O(m' + 1)` cost bounds
  for `incBuild`, `incClear`, `incClearVerts`, `parallelPair`, `simpleEulerPartition`,
  and `eulerPartition` in any program that places `graphMod` and `arrayMod`.
- `eulerPartition_pre_satisfiable` and `incBuild_pre_satisfiable`: non-vacuity /
  linear-space precondition satisfiability at `linearWordSize 6 (encodeGraph n es)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std

namespace Vizing

/-! ### The `graphMod` module -/

/-- The WordRAM module of all graph and Euler-partition procedures in `Vizing/Graph/`, ordered
top-down (every caller precedes all its callees). Depends only on `"fill"` from `arrayMod`. -/
def graphMod : Module String := ⟨[
  ("eulerPartition", fun idx =>
    eulerPartition (idx "parallelPair") (idx "simpleEulerPartition") (idx "fill")),
  ("simpleEulerPartition", fun idx =>
    simpleEulerPartition (idx "incBuild") (idx "eulerAddDummies")
      (idx "eulerWalkAll") (idx "incClearVerts") (idx "fill")),
  ("eulerWalkAll", fun idx =>
    eulerWalkAllProg (idx "hierholzerTour") (idx "eulerWalkActive")),
  ("eulerWalkActive", fun idx =>
    eulerWalkActive (idx "hierholzerTour")),
  ("hierholzerTour", fun idx =>
    hierholzerTour (idx "hierEmit") (idx "hierOtherEnd")),
  ("hierEmit", fun _ => hierEmit),
  ("hierOtherEnd", fun _ => hierOtherEnd),
  ("eulerAddDummies", fun _ => eulerAddDummies),
  ("parallelPair", fun idx =>
    parallelPair (idx "ppBucket") (idx "ppScanAll") (idx "fill")),
  ("ppScanAll", fun idx =>
    ppScanAll (idx "ppPass1") (idx "ppPass2")),
  ("ppBucket", fun _ => ppBucket),
  ("ppPass1", fun _ => ppPass1),
  ("ppPass2", fun _ => ppPass2),
  ("incBuild", fun idx => incBuild (idx "incAddHalf")),
  ("incAddHalf", fun _ => incAddHalfProg),
  ("incClear", fun idx => incClear (idx "incClearVerts") (idx "fill")),
  ("incClearVerts", fun _ => incClearVerts)
]⟩

/-- Every procedure in `graphMod` is deterministic (uses no `rand`). -/
theorem graphMod_noRand : graphMod.NoRand := by
  wram_no_rand

/-- The procedure names of `graphMod` are distinct. -/
theorem graphMod_names_nodup : graphMod.names.Nodup :=
  nodup_of_check (by decide)

/-- The combined procedure names of `graphMod` and `arrayMod` are distinct. -/
theorem graphMod_arrayMod_nodup : (linkNames [graphMod, arrayMod]).Nodup :=
  nodup_of_check (by decide)

/-! ### Non-recursion check for `link [graphMod, arrayMod]` -/

/-- Decidable check that every procedure index called in `s` is strictly greater than `lo`. -/
def stmtCallsAbove (lo : ℕ) : Stmt → Bool
  | .call _ g _ => decide (lo < g)
  | .seq s t => stmtCallsAbove lo s && stmtCallsAbove lo t
  | .cond _ s t => stmtCallsAbove lo s && stmtCallsAbove lo t
  | .loop _ body => stmtCallsAbove lo body
  | _ => true

theorem stmtCallsAbove_sound {lo : ℕ} {s : Stmt} (h : stmtCallsAbove lo s = true) :
    ∀ j, s.Calls j → lo < j := by
  induction s with
  | call _ g _ =>
    intro j hj
    simp only [Stmt.Calls] at hj
    subst hj
    simpa [stmtCallsAbove] using h
  | seq s t ihs iht =>
    simp only [stmtCallsAbove, Bool.and_eq_true] at h
    intro j hj
    rcases hj with hj | hj
    · exact ihs h.1 j hj
    · exact iht h.2 j hj
  | cond _ s t ihs iht =>
    simp only [stmtCallsAbove, Bool.and_eq_true] at h
    intro j hj
    rcases hj with hj | hj
    · exact ihs h.1 j hj
    · exact iht h.2 j hj
  | loop _ body ih =>
    intro j hj
    exact ih h j hj
  | _ =>
    intro j hj
    cases hj

/-- `link [graphMod, arrayMod]` is strictly non-recursive (`Program.IsNonRecursive`). -/
theorem graphMod_arrayMod_nonRecursive : (link [graphMod, arrayMod]).IsNonRecursive := by
  have hall : (link [graphMod, arrayMod]).procs.zipIdx.all
      (fun q => stmtCallsAbove q.2 q.1) = true := by decide
  intro i s hs j hj
  have hmem : (s, i) ∈ (link [graphMod, arrayMod]).procs.zipIdx := by
    rw [List.mem_iff_getElem]
    have hi : i < (link [graphMod, arrayMod]).procs.length := by
      by_contra hge
      rw [List.getElem?_eq_none (by omega)] at hs
      cases hs
    refine ⟨i, by rw [List.length_zipIdx]; exact hi, ?_⟩
    rw [List.getElem_zipIdx]
    simp only [Nat.zero_add]
    rw [List.getElem?_eq_getElem hi] at hs
    exact Prod.ext (Option.some.inj hs) rfl
  exact stmtCallsAbove_sound (List.all_eq_true.mp hall (s, i) hmem) j hj

/-! ### Explicit-cost and `MeetsO` specifications for placed `graphMod` -/

private theorem graphMod_get {p : Program} {idx : String → ℕ}
    (hp : graphMod.Placed p idx) (name : String) (b : Body String)
    (h : (name, b) ∈ graphMod.procs) : p.procs[idx name]? = some (b idx) :=
  hp.get h

/-- Explicit-cost `MeetsPriv` specifications of all public procedures of `graphMod` in any program
that places `graphMod` and `arrayMod`. -/
theorem graphMod_meetsPriv {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPriv w p (idx "incBuild")
      ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "incClear")
      ((incClearSpec w).withCost fun x _ => incClearCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "incClearVerts")
      ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15) ∧
    MeetsPriv w p (idx "parallelPair")
      ((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "simpleEulerPartition")
      ((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length) ∧
    MeetsPriv w p (idx "eulerPartition")
      ((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length) := by
  have hfill_p : p.procs[idx "fill"]? = some fill :=
    arrayMod_get ha (by simp [arrayMod])
  have hfill := fill_meetsPriv (w := w) hfill_p
  have haddHalf := incAddHalfProg_meetsPriv (w := w)
    (graphMod_get hg "incAddHalf" (fun _ => incAddHalfProg) (by simp [graphMod]))
  have hincBuild := incBuild_meetsPriv
    (graphMod_get hg "incBuild" (fun idx => incBuild (idx "incAddHalf")) (by simp [graphMod]))
    haddHalf
  have hclrV := incClearVerts_meetsPriv (w := w)
    (graphMod_get hg "incClearVerts" (fun _ => incClearVerts) (by simp [graphMod]))
  have hincClear := incClear_meetsPriv
    (graphMod_get hg "incClear" (fun idx => incClear (idx "incClearVerts") (idx "fill"))
      (by simp [graphMod]))
    hclrV hfill
  have hbucket := ppBucket_meetsPriv (w := w)
    (graphMod_get hg "ppBucket" (fun _ => ppBucket) (by simp [graphMod]))
  have hpass1 := ppPass1_meetsPriv (w := w)
    (graphMod_get hg "ppPass1" (fun _ => ppPass1) (by simp [graphMod]))
  have hpass2 := ppPass2_meetsPriv (w := w)
    (graphMod_get hg "ppPass2" (fun _ => ppPass2) (by simp [graphMod]))
  have hscanAll := ppScanAll_meetsPriv
    (graphMod_get hg "ppScanAll" (fun idx => ppScanAll (idx "ppPass1") (idx "ppPass2"))
      (by simp [graphMod]))
    hpass1 hpass2
  have hpair := parallelPair_meetsPriv
    (graphMod_get hg "parallelPair"
      (fun idx => parallelPair (idx "ppBucket") (idx "ppScanAll") (idx "fill"))
      (by simp [graphMod]))
    hbucket hscanAll hfill
  have hdum := eulerAddDummies_meetsPriv (w := w)
    (graphMod_get hg "eulerAddDummies" (fun _ => eulerAddDummies) (by simp [graphMod]))
  have hemit := hierEmit_meetsPriv (w := w)
    (graphMod_get hg "hierEmit" (fun _ => hierEmit) (by simp [graphMod]))
  have hother := hierOtherEnd_meetsPriv (w := w)
    (graphMod_get hg "hierOtherEnd" (fun _ => hierOtherEnd) (by simp [graphMod]))
  have htour := hierholzerTour_meetsPriv
    (graphMod_get hg "hierholzerTour"
      (fun idx => hierholzerTour (idx "hierEmit") (idx "hierOtherEnd"))
      (by simp [graphMod]))
    hemit hother
  have hwalkAct := eulerWalkActive_meetsPriv
    (graphMod_get hg "eulerWalkActive"
      (fun idx => eulerWalkActive (idx "hierholzerTour"))
      (by simp [graphMod]))
    htour
  have hwalkAll := eulerWalkAllProg_meetsPriv
    (graphMod_get hg "eulerWalkAll"
      (fun idx => eulerWalkAllProg (idx "hierholzerTour") (idx "eulerWalkActive"))
      (by simp [graphMod]))
    htour hwalkAct
  have hsimple := simpleEulerPartition_meetsPriv
    (graphMod_get hg "simpleEulerPartition"
      (fun idx => simpleEulerPartition (idx "incBuild") (idx "eulerAddDummies")
        (idx "eulerWalkAll") (idx "incClearVerts") (idx "fill"))
      (by simp [graphMod]))
    hincBuild hdum hwalkAll hclrV hfill
  have heuler := eulerPartition_meetsPriv
    (graphMod_get hg "eulerPartition"
      (fun idx => eulerPartition (idx "parallelPair") (idx "simpleEulerPartition") (idx "fill"))
      (by simp [graphMod]))
    hpair hsimple hfill
  exact ⟨hincBuild, hincClear, hclrV, hpair, hsimple, heuler⟩

/-- Explicit-cost specifications of all public procedures of `graphMod` in any program
that places `graphMod` and `arrayMod`. -/
theorem graphMod_meets {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    Meets w p (idx "incBuild")
      ((incBuildSpec w).withCost fun x _ => incBuildCost x.2.2.1.length) ∧
    Meets w p (idx "incClear")
      ((incClearSpec w).withCost fun x _ => incClearCost x.2.2.1.length) ∧
    Meets w p (idx "incClearVerts")
      ((incClearVertsSpec w).withCost fun x _ => 45 * x.2.2.1.length + 15) ∧
    Meets w p (idx "parallelPair")
      ((parallelPairSpec w).withCost fun x _ => parallelPairCost x.2.2.1.length) ∧
    Meets w p (idx "simpleEulerPartition")
      ((simpleEulerSpec w).withCost fun x _ => simpleEulerCost x.2.2.1.length) ∧
    Meets w p (idx "eulerPartition")
      ((eulerPartitionSpec w).withCost fun x _ => eulerPartitionCost x.2.2.length) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := graphMod_meetsPriv (w := w) hg ha
  exact ⟨h1.meets, h2.meets, h3.meets, h4.meets, h5.meets, h6.meets⟩

/-- Asymptotic `O(m' + 1)` `MeetsPrivO` specifications of all public procedures of `graphMod` in
any program that places `graphMod` and `arrayMod`. -/
theorem graphMod_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "incBuild") (incBuildSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsPrivO w p (idx "incClear") (incClearSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsPrivO w p (idx "incClearVerts") (incClearVertsSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsPrivO w p (idx "parallelPair") (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsPrivO w p (idx "simpleEulerPartition") (simpleEulerSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsPrivO w p (idx "eulerPartition") (eulerPartitionSpec w) (fun x _ => x.2.2.length + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := graphMod_meetsPriv (w := w) hg ha
  exact ⟨
    MeetsPrivO.of_meetsPriv h1 ⟨230, fun _ => by simp only [incBuildCost]; omega⟩,
    MeetsPrivO.of_meetsPriv h2 ⟨125, fun _ => by simp only [incClearCost]; omega⟩,
    MeetsPrivO.of_meetsPriv h3 ⟨45, fun _ => by dsimp only; omega⟩,
    MeetsPrivO.of_meetsPriv h4 ⟨650, fun _ => by simp only [parallelPairCost]; omega⟩,
    MeetsPrivO.of_meetsPriv h5 ⟨4500, fun _ => by simp only [simpleEulerCost]; omega⟩,
    MeetsPrivO.of_meetsPriv h6 ⟨5200, fun _ => by simp only [eulerPartitionCost]; omega⟩⟩

/-- Asymptotic `O(m' + 1)` specifications of all public procedures of `graphMod` in any program
that places `graphMod` and `arrayMod`. -/
theorem graphMod_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "incBuild") (incBuildSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsO w p (idx "incClear") (incClearSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsO w p (idx "incClearVerts") (incClearVertsSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsO w p (idx "parallelPair") (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsO w p (idx "simpleEulerPartition") (simpleEulerSpec w) (fun x _ => x.2.2.1.length + 1) ∧
    MeetsO w p (idx "eulerPartition") (eulerPartitionSpec w) (fun x _ => x.2.2.length + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := graphMod_meetsPrivO (w := w) hg ha
  exact ⟨h1.meetsO, h2.meetsO, h3.meetsO, h4.meetsO, h5.meetsO, h6.meetsO⟩

theorem graphMod_incBuild_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "incBuild") (incBuildSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsPrivO hg ha).1

theorem graphMod_incBuild_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "incBuild") (incBuildSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsO hg ha).1

theorem graphMod_incClear_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "incClear") (incClearSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsPrivO hg ha).2.1

theorem graphMod_incClear_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "incClear") (incClearSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsO hg ha).2.1

theorem graphMod_parallelPair_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "parallelPair") (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsPrivO hg ha).2.2.2.1

theorem graphMod_parallelPair_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "parallelPair") (parallelPairSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsO hg ha).2.2.2.1

theorem graphMod_simpleEuler_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "simpleEulerPartition") (simpleEulerSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsPrivO hg ha).2.2.2.2.1

theorem graphMod_simpleEuler_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "simpleEulerPartition") (simpleEulerSpec w) (fun x _ => x.2.2.1.length + 1) :=
  (graphMod_meetsO hg ha).2.2.2.2.1

theorem graphMod_eulerPartition_meetsPrivO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsPrivO w p (idx "eulerPartition") (eulerPartitionSpec w) (fun x _ => x.2.2.length + 1) :=
  (graphMod_meetsPrivO hg ha).2.2.2.2.2

theorem graphMod_eulerPartition_meetsO {w : ℕ} {p : Program} {idx : String → ℕ}
    (hg : graphMod.Placed p idx) (ha : arrayMod.Placed p idx) :
    MeetsO w p (idx "eulerPartition") (eulerPartitionSpec w) (fun x _ => x.2.2.length + 1) :=
  (graphMod_meetsO hg ha).2.2.2.2.2

/-! ### Non-vacuity and linear-space precondition satisfiability -/

/-- Lower bound on `2 ^ (linearWordSize c (encodeGraph n es))`: at least
`2 ^ c * (n + 2 * es.length + 5)`. -/
theorem two_pow_linearWordSize_encodeGraph (c n : ℕ) (es : List (Fin n × Fin n)) :
    2 ^ c * (n + 2 * es.length + 5) ≤ 2 ^ linearWordSize c (encodeGraph n es) := by
  set inp := encodeGraph n es
  have hlen : inp.length = 2 + 2 * es.length := by
    simp [inp, encodeGraph_eq, edgeCells_toNatEdges]; omega
  have hfold_ge : n ≤ inp.foldr max 0 := by
    simp only [inp, encodeGraph_eq, List.foldr_cons]
    exact le_max_left n _
  have hN : n + 2 * es.length + 4 ≤ inp.length + inp.foldr max 0 + 2 := by omega
  have hlog : inp.length + inp.foldr max 0 + 2 <
      2 ^ (Nat.log 2 (inp.length + inp.foldr max 0 + 2) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) _
  have hpow : 2 ^ linearWordSize c inp =
      2 ^ c * 2 ^ (Nat.log 2 (inp.length + inp.foldr max 0 + 2) + 1) := by
    unfold linearWordSize
    rw [Nat.pow_add, Nat.mul_comm]
  rw [hpow]
  exact Nat.mul_le_mul_left (2 ^ c) (by omega)

/-- Non-vacuity and linear-space satisfiability of `eulerPartitionSpec`: for every loopless
multigraph `(n, es)` and subgraph `sub` (`sub.length ≤ es.length`), at word size
`w = linearWordSize 6 (encodeGraph n es)` there exist non-overlapping heap addresses and a
valid word-bounded heap satisfying `(eulerPartitionSpec w).pre`. -/
theorem eulerPartition_pre_satisfiable {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hl : IsLoopless es) (hsub : ∀ x ∈ sub, x < es.length) (hsub_len : sub.length ≤ es.length) :
    let w := linearWordSize 6 (encodeGraph n es)
    ∃ (eP sP headP degP scrP o1P o2P : ℕ) (h : Heap),
      (eulerPartitionSpec w).pre ⟨n, es, sub⟩
        [eP, sP, sub.length, n, headP, degP, scrP, o1P, o2P] h 0 ∧
      Heap.AddrOk w h ∧
      (∀ a v, h a = some v → v < 2 ^ w) := by
  set w := linearWordSize 6 (encodeGraph n es)
  have hw_ge : 64 * (n + 2 * es.length + 5) ≤ 2 ^ w := by
    simpa using two_pow_linearWordSize_encodeGraph 6 n es
  set m := es.length
  set m' := sub.length
  set L1 := edgeCells (toNatEdges es)
  set L2 := sub
  set L3 := List.replicate (n + 1) 0
  set L4 := List.replicate n 0
  set L5 := List.replicate (eulerScratchSize m') 0
  set L6 := List.replicate ((m' + 1) / 2) 0
  set L7 := List.replicate (m' / 2) 0
  set L := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7
  have hL1_len : L1.length = 2 * m := by simp [L1, edgeCells_toNatEdges, m]; omega
  have hL_len : L.length = 2 * m + m' + (n + 1) + n + (20 * m' + 7) + (m' + 1) / 2 + m' / 2 := by
    simp [L, L1, L2, L3, L4, L5, L6, L7, hL1_len, eulerScratchSize, m']; omega
  have hL_lt : L.length < 2 ^ w := by omega
  have hL_words : ∀ x ∈ L, x < 2 ^ w := by
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
    · have hlt : x < n := by
        simp only [L1, edgeCells, toNatEdges, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨e, _, rfl⟩, hx'⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact e.1.isLt
        · exact e.2.isLt
      omega
    · have := hsub x hx; omega
    · simp only [L3, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L4, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L5, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L6, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L7, List.mem_replicate] at hx; rw [hx.2]; omega
  obtain ⟨h, hlL, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) (listAt_initMem L) (by omega)
  have hval_ok : ∀ a v, h a = some v → v < 2 ^ w := by
    intro a v hav
    have hmem := hin a v hav
    by_cases ha_lt : a < L.length
    · have hv_eq : v = L[a] := by
        rw [← hmem, initMem, List.getD_eq_getElem _ _ ha_lt]
      exact hv_eq ▸ hL_words _ (List.getElem_mem ha_lt)
    · have hv_eq : v = 0 := by
        rw [← hmem, initMem, List.getD_eq_default _ _ (Nat.le_of_not_lt ha_lt)]
      exact hv_eq ▸ Nat.two_pow_pos w
  -- Split `Assn.list 0 L` into the 7 contiguous blocks
  set p1 := 0
  set p2 := p1 + L1.length
  set p3 := p2 + L2.length
  set p4 := p3 + L3.length
  set p5 := p4 + L4.length
  set p6 := p5 + L5.length
  set p7 := p6 + L6.length
  have hsplit : Assn.list 0 L =
      Assn.list p1 L1 * Assn.list p2 L2 * Assn.list p3 L3 * Assn.list p4 L4 *
      Assn.list p5 L5 * Assn.list p6 L6 * Assn.list p7 L7 := by
    simp only [L, p1, p2, p3, p4, p5, p6, p7, Assn.list_append, List.length_append, Nat.add_assoc]
  rw [hsplit] at hlL
  have hp6_lt : p6 + (m' + 1) / 2 < 2 ^ w := by
    simp only [p6, p5, p4, p3, p2, p1, L1, L2, L3, L4, L5, hL1_len, List.length_replicate,
      eulerScratchSize, m'] at *; omega
  have hp7_lt : p7 + m' / 2 < 2 ^ w := by
    simp only [p7, p6, p5, p4, p3, p2, p1, L1, L2, L3, L4, L5, L6, hL1_len, List.length_replicate,
      eulerScratchSize, m'] at *; omega
  refine ⟨p1, p2, p3, p4, p5, p6, p7, h, ?_, hok, hval_ok⟩
  unfold eulerPartitionSpec
  dsimp only
  refine (Assn.iSup_apply _ _ _).2 ⟨p1, (Assn.iSup_apply _ _ _).2 ⟨p2,
    (Assn.iSup_apply _ _ _).2 ⟨p3, (Assn.iSup_apply _ _ _).2 ⟨p4,
    (Assn.iSup_apply _ _ _).2 ⟨p5, (Assn.iSup_apply _ _ _).2 ⟨p6,
    (Assn.iSup_apply _ _ _).2 ⟨p7, ?_⟩⟩⟩⟩⟩⟩⟩
  simp only [mul_assoc]
  exact Assn.pure_mul_apply.2 ⟨⟨rfl, hl, hsub, hp6_lt, hp7_lt⟩, by simpa only [mul_assoc] using hlL⟩

/-- Non-vacuity and linear-space satisfiability of `incBuildSpec` at
`w = linearWordSize 4 (encodeGraph n es)`. -/
theorem incBuild_pre_satisfiable {n : ℕ} {es : List (Fin n × Fin n)} {sub : List ℕ}
    (hsub : ∀ x ∈ sub, x < es.length) (hsub_len : sub.length ≤ es.length) :
    let w := linearWordSize 4 (encodeGraph n es)
    ∃ (eP sP headP degP nextP actP infoP : ℕ) (h : Heap),
      (incBuildSpec w).pre ⟨n, es, sub, 2 * sub.length, 2 * sub.length⟩
        [eP, sP, sub.length, headP, degP, nextP, actP, infoP] h 0 ∧
      Heap.AddrOk w h ∧
      (∀ a v, h a = some v → v < 2 ^ w) := by
  set w := linearWordSize 4 (encodeGraph n es)
  have hw_ge : 16 * (n + 2 * es.length + 5) ≤ 2 ^ w := by
    simpa using two_pow_linearWordSize_encodeGraph 4 n es
  set m := es.length
  set m' := sub.length
  set L1 := edgeCells (toNatEdges es)
  set L2 := sub
  set L3 := List.replicate n 0
  set L4 := List.replicate n 0
  set L5 := List.replicate (2 * m') 0
  set L6 := List.replicate (2 * m') 0
  set L7 := List.replicate 2 0
  set L := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7
  have hL1_len : L1.length = 2 * m := by simp [L1, edgeCells_toNatEdges, m]; omega
  have hL_len : L.length = 2 * m + m' + n + n + 2 * m' + 2 * m' + 2 := by
    simp [L, L1, L2, L3, L4, L5, L6, L7, hL1_len, m']; omega
  have hL_lt : L.length < 2 ^ w := by omega
  have hL_words : ∀ x ∈ L, x < 2 ^ w := by
    intro x hx
    simp only [L, List.mem_append] at hx
    rcases hx with (((((hx | hx) | hx) | hx) | hx) | hx) | hx
    · have hlt : x < n := by
        simp only [L1, edgeCells, toNatEdges, List.mem_flatMap, List.mem_map] at hx
        obtain ⟨_, ⟨e, _, rfl⟩, hx'⟩ := hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with rfl | rfl
        · exact e.1.isLt
        · exact e.2.isLt
      omega
    · have := hsub x hx; omega
    · simp only [L3, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L4, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L5, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L6, List.mem_replicate] at hx; rw [hx.2]; omega
    · simp only [L7, List.mem_replicate] at hx; rw [hx.2]; omega
  obtain ⟨h, hlL, hin, hok⟩ := Assn.exists_list_of_listAt (w := w) (listAt_initMem L) (by omega)
  have hval_ok : ∀ a v, h a = some v → v < 2 ^ w := by
    intro a v hav
    have hmem := hin a v hav
    by_cases ha_lt : a < L.length
    · have hv_eq : v = L[a] := by
        rw [← hmem, initMem, List.getD_eq_getElem _ _ ha_lt]
      exact hv_eq ▸ hL_words _ (List.getElem_mem ha_lt)
    · have hv_eq : v = 0 := by
        rw [← hmem, initMem, List.getD_eq_default _ _ (Nat.le_of_not_lt ha_lt)]
      exact hv_eq ▸ Nat.two_pow_pos w
  set p1 := 0
  set p2 := p1 + L1.length
  set p3 := p2 + L2.length
  set p4 := p3 + L3.length
  set p5 := p4 + L4.length
  set p6 := p5 + L5.length
  set p7 := p6 + L6.length
  have hsplit : Assn.list 0 L =
      Assn.list p1 L1 * Assn.list p2 L2 * Assn.list p3 L3 * Assn.list p4 L4 *
      Assn.list p5 L5 * Assn.list p6 L6 * ((p7 ↦ 0) * ((p7 + 1) ↦ 0)) := by
    have h2 : Assn.list p7 L7 = (p7 ↦ 0) * ((p7 + 1) ↦ 0) := by
      simp [L7, List.replicate, Assn.list, mul_one]
    rw [← h2]
    simp only [L, p1, p2, p3, p4, p5, p6, p7, Assn.list_append, List.length_append, Nat.add_assoc]
  rw [hsplit] at hlL
  refine ⟨p1, p2, p3, p4, p5, p6, p7, h, ?_, hok, hval_ok⟩
  unfold incBuildSpec
  dsimp only
  refine (Assn.iSup_apply _ _ _).2 ⟨p1, (Assn.iSup_apply _ _ _).2 ⟨p2,
    (Assn.iSup_apply _ _ _).2 ⟨p3, (Assn.iSup_apply _ _ _).2 ⟨p4,
    (Assn.iSup_apply _ _ _).2 ⟨p5, (Assn.iSup_apply _ _ _).2 ⟨p6,
    (Assn.iSup_apply _ _ _).2 ⟨p7, ?_⟩⟩⟩⟩⟩⟩⟩
  simp only [mul_assoc]
  exact Assn.pure_mul_apply.2
    ⟨⟨rfl, hsub, le_rfl, le_rfl, by dsimp only [L2]; omega, by omega, by omega⟩,
      by simpa only [mul_assoc] using hlL⟩

end Vizing
