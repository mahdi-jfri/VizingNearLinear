module

public import Mathlib.Data.Finset.Card
public import Vizing.MultiConstruct.PruneDefs
public import Vizing.ConstructUFans.UpdatePath

/-!
# Models for multigraph `Reduce-U-Edges` and `Update-Path` (Appendix A.3, Section 7.2)

This file defines the input predicate, state, and step-counting Lean models for multigraph
`Reduce-U-Edges` and Algorithm 5 (`Update-Path`) from Appendix A.3 (`vizing-for-multi.tex`, lines
143–153) and Section 7.2 (`build-ufans.tex`, lines 111–187) of S. Assadi, S. Behnezhad,
S. Bhattacharya, M. Costa, S. Solomon and T. Zhang, *Vizing's Theorem in Near-Linear Time*
(arXiv:2410.05240v3), reusing `walkVerticesFrom` and `pathEnd` from
`Vizing/ConstructUFans/UpdatePath.lean`:

* `eraseMultiFanUEdge` and `MultiReduceInput` (wrapping `EdgeGraph.IsGoodMultiFanSet`).
* `MultiReduceState`, `MultiReduceResult`, `findParallelInS` (hashmap lookup keyed by unordered
  endpoint pair `G.ends e`), and `findMultiFanOfVertex`.
* `multiRepeatColor`, `multiRepeatIndex`, and `multiVizingAt` (multigraph truncated Vizing
  operation for Case 1 when `P[0]` is uncolored).
* `multiUpdatePathCase3`, `multiUpdatePath` (Algorithm 5 for multigraphs with Case 1, Case 2,
  **new Case 2'** for parallel edges `e, e'` on distinct prefix paths, Case 3, and the pre-maximal
  branch), `activateTrivialMultiFan`, `activateTrivialMultiFans`, `multiReduceRound`,
  `multiReduceLoop`, and `multiReduceUEdges`.

## Departure from the paper
The two simple-graph repairs of Algorithm 5 (`Update-Path`, `build-ufans.tex:144–187`) carry over
to multigraphs:
1. **Pre-maximal prefix path (`L ≥ 4`, `build-ufans.tex:149–150`):** `multiUpdatePath` tests
   `|P_F| < |multiVizingPath F|` at entry and runs `multiUpdatePathCase3` directly when `P_F` is
   already maximal (since every simple graph is a multigraph with `μ = 1`, the same `L = 4`
   counterexample applies). See `corrections/paper.md`, "`Update-Path`, a path that is already
   maximal".
2. **Truncating the first edge `P[0]` in Case 1 (`build-ufans.tex:156–158`):** when uncoloring `e₁`
   or `e₂` uncolors the first edge `P[0]` of `multiVizingPath F` (putting
   `c = multiRepeatColor F ∈ miss(F.center)`), `multiVizingAt` rotates `F` directly along
   `F.parentChain (multiRepeatIndex F)` and colors `e_j ← c`, leaving `P[0]` uncolored and
   `α ∈ miss(F.center)` intact. See `corrections/paper.md`, "`Update-Path`, Case 1".
-/

@[expose] public section

namespace Vizing

/-! ### Fan u-edge helpers and `MultiReduceInput` -/

section Helpers

variable {V E : Type*}

/-- Remove the u-edge `e_F` corresponding to multigraph fan `F` from `U`. -/
def eraseMultiFanUEdge [DecidableEq V] [DecidableEq E]
    (U : Finset (UComponent V E)) (F : MultiVizingFan V E) : Finset (UComponent V E) :=
  match F.uEdge? with
  | some e => U.erase (.edge e)
  | none => U

/-- **Input predicate of multigraph `Reduce-U-Edges`** (`vizing-for-multi.tex:143`,
`build-ufans.tex:113`): a partial `κ`-edge coloring `χ`, color `α`, separable collection `U`, and
a good multigraph fan set `ℱ` for `E_α(U)`. -/
structure MultiReduceInput [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ μ : ℕ) (χ : E → Option ℕ) (α : ℕ)
    (U : Finset (UComponent V E)) (ℱ : Finset (MultiVizingFan V E)) : Prop where
  isPartial : G.IsPartialColoring κ χ
  isSeparable : G.IsSeparable κ χ U
  goodFans : G.IsGoodMultiFanSet κ μ χ U α ℱ

theorem MultiReduceInput.uAvoiding [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (h : MultiReduceInput G κ μ χ α U ℱ) : ∀ F ∈ ℱ, G.IsMultiUAvoiding κ μ χ U F :=
  h.goodFans.uAvoiding

theorem MultiReduceInput.vertexDisjoint [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (h : MultiReduceInput G κ μ χ α U ℱ) : MultiFansVertexDisjoint ℱ :=
  h.goodFans.vertexDisjoint

theorem MultiReduceInput.matchesUEdges [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (MultiVizingFan V E)}
    (h : MultiReduceInput G κ μ χ α U ℱ) : MultiFansMatchUEdges U α ℱ :=
  h.goodFans.matchesUEdges

end Helpers

/-! ### State and models for multigraph `Update-Path` and `Reduce-U-Edges` -/

section Models

variable {V E : Type*}

/-- Mutable state maintained by multigraph `Reduce-U-Edges` (`vizing-for-multi.tex:143–153`,
`build-ufans.tex:122–141`). -/
structure MultiReduceState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  ℱ : Finset (MultiVizingFan V E)
  L : ℕ
  pref : MultiVizingFan V E → List E
  S : Finset E
  removedAt : MultiVizingFan V E → Option ℕ

/-- Output of multigraph `Reduce-U-Edges`, separating trivial-fan activation steps, `Update-Path`
steps, and final cleanup steps. -/
structure MultiReduceResult (V E : Type*) where
  state : MultiReduceState V E
  trivialSteps : ℕ
  updateSteps : ℕ
  cleanupSteps : ℕ

/-- Total model steps of multigraph `Reduce-U-Edges`. -/
def MultiReduceResult.steps (r : MultiReduceResult V E) : ℕ :=
  r.trivialSteps + r.updateSteps + r.cleanupSteps

/-- Look up the unique `(F', e')` with `F' ∈ ℱ`, `e' ∈ pref F'`, and `G.ends e' = G.ends e`
(models the `O(1)` lookup in the hashmap `S` keyed by unordered endpoint pair `{x, y}`). -/
noncomputable def findParallelInS [DecidableEq V]
    (G : EdgeGraph V E) (ℱ : Finset (MultiVizingFan V E))
    (pref : MultiVizingFan V E → List E) (e : E) : Option (MultiVizingFan V E × E) := by
  classical
  exact if h : ∃ p : MultiVizingFan V E × E, p.1 ∈ ℱ ∧ p.2 ∈ pref p.1 ∧ G.ends p.2 = G.ends e
    then some h.choose else none

/-- Look up the unique fan `F' ∈ ℱ` containing vertex `y` (as center or leaf). -/
noncomputable def findMultiFanOfVertex [DecidableEq V]
    (ℱ : Finset (MultiVizingFan V E)) (y : V) : Option (MultiVizingFan V E) := by
  classical
  exact if h : ∃ F' ∈ ℱ, y ∈ F'.vertexSet then some h.choose else none

/-- The repeat color `c = min (C_k ∩ (C_1 ∪ … ∪ C_{k-1}))` of a non-trivial multigraph Vizing fan
`F` (depends only on `F`, agreeing with `G.multiVizingColor κ χ F` whenever `¬ F.IsTrivial G κ χ`). -/
def multiRepeatColor (F : MultiVizingFan V E) : ℕ :=
  if h : (F.lastColors ∩ F.initColorsUnion).Nonempty then
    (F.lastColors ∩ F.initColorsUnion).min' h
  else 0

/-- The unique index `j < F.leaves.length - 1` with `multiRepeatColor F ∈ C_j`. -/
def multiRepeatIndex (F : MultiVizingFan V E) : ℕ :=
  let c := multiRepeatColor F
  F.leaves.dropLast.findIdx fun l => decide (c ∈ l.colors)

/-- Model of `Vizing(F)` as invoked inside multigraph `Update-Path` after truncating an edge on
`F`'s Vizing chain.

Departure from the paper: when Case 1 of `Update-Path` (`build-ufans.tex:156–158`) uncolors the
first edge `P[0]` of `multiVizingPath F`, `c = multiRepeatColor F` enters `miss(F.center)` (and
if `P[0]` is a fan edge `e_r` with `p(r) = j < r`, `F` loses condition 3 of Definition A.2). Since
every index on `F.parentChain j` is `≤ j`, rotating along `F.parentChain j` and setting `e_j ← c`
leaves `P[0]` uncolored, extends `χ₁` to `F.firstEdge`, and keeps `α ∈ miss(F.center)`. Otherwise
`multiVizingAt` calls `G.multiVizing κ χ₁ F` directly. See `corrections/paper.md`,
"`Update-Path`, Case 1". -/
noncomputable def multiVizingAt [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ₁ : E → Option ℕ) (F : MultiVizingFan V E) : (E → Option ℕ) × ℕ :=
  let c := multiRepeatColor F
  let j := multiRepeatIndex F
  if c ∈ G.miss κ χ₁ F.center then
    if hj : j < F.leaves.length then
      let χrot := EdgeGraph.rotateMultiFan χ₁ F j
      (Function.update χrot (F.leaves[j]'hj).edge (some c),
        F.leaves.length * F.lastColors.card + (F.parentChain j).length + 1)
    else (χ₁, 1)
  else
    G.multiVizing κ χ₁ F

/-- Shared Case 3 activation and cleanup in multigraph `Update-Path(F)` (`build-ufans.tex:173–184`):
calls `G.multiVizing κ st.χ F`, removes `F` from `ℱ`, `e_F` from `U`, `P_F` from `S`, removes the
unique u-component `g ∈ U \ {e_F}` damaged at `y = G.multiVizingPathEnd κ st.χ F` (Lemma A.6), and
if some `F' ∈ ℱ \ {F}` contains `y`, removes `F'` from `ℱ`, `e_{F'}` from `U`, and `P_{F'}` from
`S`. -/
noncomputable def multiUpdatePathCase3 [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : MultiReduceState V E) (F : MultiVizingFan V E) : MultiReduceState V E × ℕ :=
  let (χ₁, vSteps) := G.multiVizing κ st.χ F
  let y := G.multiVizingPathEnd κ st.χ F
  let q := G.multiVizingDamagedQuery κ st.χ F
  let ℱ₁ := st.ℱ.erase F
  let U₁ := eraseMultiFanUEdge st.U F
  let S₁ := st.S \ (st.pref F).toFinset
  let rem₁ := Function.update st.removedAt F (some st.L)
  let U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  match findMultiFanOfVertex ℱ₁ y with
  | some F' =>
    let ℱ₂ := ℱ₁.erase F'
    let U₃ := eraseMultiFanUEdge U₂ F'
    let S₂ := S₁ \ (st.pref F').toFinset
    let rem₂ := Function.update rem₁ F' (some st.L)
    let cost := vSteps + F.leaves.length + (st.pref F).length +
      F'.leaves.length + (st.pref F').length + 8
    (⟨χ₁, U₃, ℱ₂, st.L, st.pref, S₂, rem₂⟩, cost)
  | none =>
    let cost := vSteps + F.leaves.length + (st.pref F).length + 5
    (⟨χ₁, U₂, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)

/-- **Algorithm 5 (`Update-Path(F)`) for multigraphs** (`vizing-for-multi.tex:145–153`,
`build-ufans.tex:144–187`) as a Lean model returning `(newState, steps)`.

Handles:
* Pre-maximal prefix path (`|P_F| ≥ |multiVizingPath F|`): runs `multiUpdatePathCase3` directly.
* Exact edge collision (`e' = e_new` in `S`): Case 1 (same orientation, with `multiVizingAt`) and
  Case 2 (opposite orientation).
* **New Case 2' (`vizing-for-multi.tex:145`)**: parallel edge `e' ∈ P_{F'}` (`e' ≠ e_new`,
  `G.ends e' = G.ends e_new`): uncolors `e_new` and `e'`, calls `G.multiVizing F` and
  `G.multiVizing F'`, colors `e_new ← F.prime`, and removes `F, F'`, `e_F, e_{F'}`, and
  `P_F ∪ P_{F'}`.
* No parallel collision: inserts `e_new` into `S`, extends `P_F`, and runs Case 3 if maximal.

Departure from the paper: checks whether `P_F` is already maximal (`|P_F| ≥ |multiVizingPath F|`)
before taking the `L`-th edge, running `multiUpdatePathCase3` directly if so (handling the `L ≥ 4`
case where an earlier call in the same round truncated `Vizing-Path(F)` outside `F`). Also uses
`multiVizingAt` in Case 1 when uncoloring the first edge of `multiVizingPath F'`
(`build-ufans.tex:156–158`). See `corrections/paper.md`, "`Update-Path`, a path that is already
maximal" and "`Update-Path`, Case 1". -/
noncomputable def multiUpdatePath [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : MultiReduceState V E) (F : MultiVizingFan V E) : MultiReduceState V E × ℕ :=
  let P := G.multiVizingPath κ st.χ F
  let PF := st.pref F
  if hnext : PF.length < P.length then
    let e_new := P[PF.length]'hnext
    let PF_new := P.take (PF.length + 1)
    let x := pathEnd G F.center PF
    match findParallelInS G st.ℱ st.pref e_new with
    | some (F', e') =>
      let PF' := st.pref F'
      if e' = e_new then
        let vs' := walkVerticesFrom G F'.center PF'
        let k' := PF'.idxOf e_new
        if vs'[k']? = some x then
          -- Case 1: exact edge `e_new` appears in the same orientation in `P_F` and `P_{F'}`.
          let k := PF.length
          let vs := walkVerticesFrom G F.center PF
          let e₁ := PF.getD (k - 1) e_new
          let e₂ := PF'.getD (k' - 1) e_new
          let z := vs.getD (k - 1) x
          let z' := vs'.getD (k' - 1) x
          let β := (st.χ e₁).getD 0
          let χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
          let (χ₂, vs₁) := multiVizingAt G κ χ₁ F
          let (χ₃, vs₂) := multiVizingAt G κ χ₂ F'
          let ℱ₁ := (st.ℱ.erase F).erase F'
          let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
          let f : UFan V E := ⟨x, z, z', e₁, e₂, β, F.prime⟩
          let U₂ := insert (UComponent.fan f) U₁
          let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
          let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
          let cost := vs₁ + vs₂ + F.leaves.length + F'.leaves.length +
            PF.length + PF'.length + 10
          (⟨χ₃, U₂, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)
        else
          -- Case 2: exact edge `e_new` appears in opposite orientations in `P_F` and `P_{F'}`.
          let χ₁ := Function.update st.χ e_new none
          let (χ₂, vs₁) := multiVizingAt G κ χ₁ F
          let (χ₃, vs₂) := multiVizingAt G κ χ₂ F'
          let ℱ₁ := (st.ℱ.erase F).erase F'
          let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
          let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
          let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
          let cost := vs₁ + vs₂ + F.leaves.length + F'.leaves.length +
            PF.length + PF'.length + 8
          (⟨χ₃, U₁, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)
      else
        -- Case 2' (Appendix A.3): parallel edge `e' ∈ P_{F'}` with `e' ≠ e_new`.
        let χ₁ := Function.update (Function.update st.χ e_new none) e' none
        let (χ₂, vs₁) := G.multiVizing κ χ₁ F
        let (χ₃, vs₂) := G.multiVizing κ χ₂ F'
        let χ₄ := Function.update χ₃ e_new (some F.prime)
        let ℱ₁ := (st.ℱ.erase F).erase F'
        let U₁ := eraseMultiFanUEdge (eraseMultiFanUEdge st.U F) F'
        let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
        let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
        let cost := vs₁ + vs₂ + F.leaves.length + F'.leaves.length +
          PF.length + PF'.length + 10
        (⟨χ₄, U₁, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)
    | none =>
      let st_ext : MultiReduceState V E :=
        { st with
          pref := Function.update st.pref F PF_new
          S := insert e_new st.S }
      if PF.length + 1 = P.length then
        -- Case 3: `P_F` is now maximal.
        let (st', c3) := multiUpdatePathCase3 G κ st_ext F
        (st', c3 + 4)
      else
        -- `P_F` extended by one edge; `F` remains in `ℱ`.
        (st_ext, 4)
  else
    -- Pre-maximal branch: `P_F` was already maximal of length `L - 1`.
    let (st', c3) := multiUpdatePathCase3 G κ st F
    (st', c3 + 1)

/-- Activate a single trivial multigraph Vizing fan `F ∈ ℱ` in Phase 0 of `Reduce-U-Edges`
(Lemma A.6). -/
noncomputable def activateTrivialMultiFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ : ℕ) (st : MultiReduceState V E) (F : MultiVizingFan V E) : MultiReduceState V E × ℕ :=
  let (χ₁, vSteps) := G.multiVizing κ st.χ F
  let q := G.multiVizingDamagedQuery κ st.χ F
  let ℱ₁ := st.ℱ.erase F
  let U₁ := eraseMultiFanUEdge st.U F
  let U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  let rem₁ := Function.update st.removedAt F (some st.L)
  let cost := vSteps + F.leaves.length + 4
  (⟨χ₁, U₂, ℱ₁, st.L, st.pref, st.S, rem₁⟩, cost)

/-- Scan a list of multigraph fans and activate all trivial ones. -/
noncomputable def activateTrivialMultiFansList [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ : ℕ) (st : MultiReduceState V E) : List (MultiVizingFan V E) → MultiReduceState V E × ℕ
  | [] => (st, 0)
  | F :: rest =>
    if F ∈ st.ℱ ∧ F.IsTrivial G κ st.χ then
      let (st₁, s₁) := activateTrivialMultiFan G κ st F
      let (st₂, s₂) := activateTrivialMultiFansList G κ st₁ rest
      (st₂, s₁ + s₂ + 1)
    else
      let (st₂, s₂) := activateTrivialMultiFansList G κ st rest
      (st₂, s₂ + 1)

/-- Phase 0 of multigraph `Reduce-U-Edges`: activate all trivial multigraph Vizing fans. -/
noncomputable def activateTrivialMultiFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ : ℕ) (st : MultiReduceState V E) : MultiReduceState V E × ℕ :=
  activateTrivialMultiFansList G κ st st.ℱ.toList

/-- Scan a list of fans in a single round, calling `multiUpdatePath` on each `F ∈ st.ℱ`
(charging `1` step to skip an already-removed fan). -/
noncomputable def multiReduceRoundList [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : MultiReduceState V E) : List (MultiVizingFan V E) → MultiReduceState V E × ℕ
  | [] => (st, 0)
  | F :: rest =>
    if F ∈ st.ℱ then
      let (st₁, s₁) := multiUpdatePath G κ st F
      let (st₂, s₂) := multiReduceRoundList G κ st₁ rest
      (st₂, s₁ + s₂)
    else
      let (st₂, s₂) := multiReduceRoundList G κ st rest
      (st₂, s₂ + 1)

/-- One round of multigraph `Reduce-U-Edges`. -/
noncomputable def multiReduceRound [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : MultiReduceState V E) : MultiReduceState V E × ℕ :=
  let st_inc : MultiReduceState V E := { st with L := st.L + 1 }
  multiReduceRoundList G κ st_inc st_inc.ℱ.toList

/-- Main round loop of multigraph `Reduce-U-Edges`: repeat rounds until `|ℱ| ≤ λ_α / 2`. -/
noncomputable def multiReduceLoop [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (lam0 : ℕ) (st : MultiReduceState V E) : ℕ → MultiReduceState V E × ℕ
  | 0 => (st, 0)
  | fuel + 1 =>
    if st.ℱ.card ≤ lam0 / 2 then
      (st, 0)
    else
      let (st₁, s₁) := multiReduceRound G κ st
      let (st₂, s₂) := multiReduceLoop G κ lam0 st₁ fuel
      (st₂, s₁ + s₂)

/-- Initial state of multigraph `Reduce-U-Edges`. -/
def initMultiReduceState (χ : E → Option ℕ) (U : Finset (UComponent V E))
    (ℱ : Finset (MultiVizingFan V E)) : MultiReduceState V E :=
  ⟨χ, U, ℱ, 0, fun _ => [], ∅, fun _ => none⟩

/-- **Multigraph `Reduce-U-Edges`** (`vizing-for-multi.tex:143–153`, `build-ufans.tex:111–187`). -/
noncomputable def multiReduceUEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UComponent V E))
    (ℱ : Finset (MultiVizingFan V E)) : MultiReduceResult V E :=
  let lam0 := ℱ.card
  let st₀ := initMultiReduceState χ U ℱ
  let (st₁, trivSteps) := activateTrivialMultiFans G κ st₀
  let (st₂, updSteps) := multiReduceLoop G κ lam0 st₁ (G.edges.card + 1)
  let cleanup := st₂.S.card + ∑ F ∈ st₂.ℱ, (F.leaves.length + 1)
  ⟨st₂, trivSteps, updSteps, cleanup⟩

end Models

end Vizing
