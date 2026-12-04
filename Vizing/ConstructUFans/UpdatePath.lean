module

public import Mathlib.Data.Finset.Card
public import Vizing.ConstructUFans.PruneDefs

/-!
# Models for `Reduce-U-Edges` and `Update-Path` (Section 7.2)

This file defines the input predicate, state, and step-counting Lean models for the subroutine
`Reduce-U-Edges` and Algorithm 5 (`Update-Path`) from Section 7.2 (`build-ufans.tex`, lines
111–187) of S. Assadi, S. Behnezhad, S. Bhattacharya, M. Costa, S. Solomon and T. Zhang,
*Vizing's Theorem in Near-Linear Time* (arXiv:2410.05240v3).

## Contents
* Fan u-edge extraction (`VizingFan.uEdge?`, `eraseFanUEdge`) and the input predicate `ReduceInput`
  of `Reduce-U-Edges` (matching Lemma 7.1's `EdgeGraph.IsGoodFanSet` and Lemma 7.2).
* Walk-vertex extraction (`walkVerticesFrom`, `pathEnd`) for determining edge orientation along a
  prefix path `P_F`.
* `vizingAt`, `updatePath` (Algorithm 5), `activateTrivialFan`, `activateTrivialFans`,
  `reduceRound`, `reduceLoop`, and `reduceUEdges` (`Reduce-U-Edges`), each returning the updated
  state and its model step count (one data-structure operation of Sections 5.2 and 9 counts as one
  step).

## Departure from the paper
Two corner cases in Algorithm 5 (`Update-Path`, `build-ufans.tex:144–187`) are handled explicitly:
1. **Pre-maximal prefix path (`L ≥ 4`, `build-ufans.tex:149–150`):** an earlier call
   `Update-Path(F'')` in the same round can flip or uncolor the `L`-th edge of `Vizing-Path(F)` at
   a vertex outside `F`, making `P_F` already maximal of length `L - 1` when `Update-Path(F)` is
   called. `updatePath` checks whether `P_F` is already maximal before taking the `L`-th edge, and
   runs the Case 3 activation/removal directly if so. See `corrections/paper.md`,
   "`Update-Path`, a path that is already maximal".
2. **Truncating the first edge of `P_{F'}` in Case 1 (`build-ufans.tex:156–158`):** when
   `(z', x)` is the first edge `(u', v'_{j'+1})` of `Vizing-Path(F')`, uncoloring `(z', x)` leaves
   `F'` with an uncolored internal fan edge, so only the prefix fan `F'_{≤ j'}` is a valid
   (trivial) Vizing fan. `vizingAt` activates that trivial prefix fan in that case, and calls
   `G.vizing` directly otherwise. See `corrections/paper.md`, "`Update-Path`, Case 1".
-/

@[expose] public section

namespace Vizing

/-! ### Fan u-edge helpers and `ReduceInput` -/

section Helpers

variable {V E : Type*}

/-- Extract the u-edge `(u, v₁, α)` associated with a non-empty Vizing fan `F` (`none` if empty). -/
def VizingFan.uEdge? (F : VizingFan V E) : Option (UEdge V E) :=
  match F.leaves with
  | [] => none
  | l :: _ => some ⟨F.center, l.vertex, l.edge, F.prime⟩

theorem VizingFan.uEdge?_eq_some_of_isVizingFanOfUEdge {F : VizingFan V E} {e : UEdge V E}
    (h : EdgeGraph.IsVizingFanOfUEdge F e) : F.uEdge? = some e := by
  obtain ⟨hc, hp, hne, hv, hedge⟩ := h
  cases hl : F.leaves with
  | nil => exact absurd hl hne
  | cons l rest =>
    simp only [VizingFan.uEdge?, hl]
    simp only [VizingFan.firstVertex, VizingFan.firstEdge, hl, List.head_cons] at hv hedge
    cases e
    simp only at hc hp hv hedge
    subst hc; subst hp; subst hv; subst hedge; rfl

theorem VizingFan.isVizingFanOfUEdge_of_uEdge?_eq_some {F : VizingFan V E} {e : UEdge V E}
    (h : F.uEdge? = some e) : EdgeGraph.IsVizingFanOfUEdge F e := by
  cases hl : F.leaves with
  | nil => simp [VizingFan.uEdge?, hl] at h
  | cons l rest =>
    simp only [VizingFan.uEdge?, hl, Option.some.injEq] at h
    subst h
    refine ⟨rfl, rfl, by simp [hl], ?_, ?_⟩
    · simp [VizingFan.firstVertex, hl]
    · simp [VizingFan.firstEdge, hl]

/-- Remove the u-edge `e_F` corresponding to fan `F` from `U`. -/
def eraseFanUEdge [DecidableEq V] [DecidableEq E]
    (U : Finset (UComponent V E)) (F : VizingFan V E) : Finset (UComponent V E) :=
  match F.uEdge? with
  | some e => U.erase (.edge e)
  | none => U

/-- **Input predicate of `Reduce-U-Edges`** (Section 7.2, `build-ufans.tex:113`):
a partial `κ`-edge coloring `χ`, a color `α`, a separable collection `U`, and a good fan set `ℱ`
for `E_α(U)` (Lemma 7.1's `EdgeGraph.IsGoodFanSet`). -/
structure ReduceInput [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (χ : E → Option ℕ) (α : ℕ)
    (U : Finset (UComponent V E)) (ℱ : Finset (VizingFan V E)) : Prop where
  isPartial : G.IsPartialColoring κ χ
  isSeparable : G.IsSeparable κ χ U
  goodFans : G.IsGoodFanSet κ χ U α ℱ

theorem ReduceInput.uAvoiding [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (h : ReduceInput G κ χ α U ℱ) : ∀ F ∈ ℱ, G.IsUAvoiding κ χ U F :=
  h.goodFans.uAvoiding

theorem ReduceInput.vertexDisjoint [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (h : ReduceInput G κ χ α U ℱ) : FansVertexDisjoint ℱ :=
  h.goodFans.vertexDisjoint

theorem ReduceInput.matchesUEdges [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ α : ℕ} {χ : E → Option ℕ}
    {U : Finset (UComponent V E)} {ℱ : Finset (VizingFan V E)}
    (h : ReduceInput G κ χ α U ℱ) : FansMatchUEdges U α ℱ :=
  h.goodFans.matchesUEdges

end Helpers

/-! ### Walk vertices and path endpoints -/

section WalkHelpers

variable {V E : Type*}

/-- Follow a list of edges `P` in `G` starting from vertex `u`, returning the sequence of visited
vertices `[u, v₁, …, v_k]`. -/
def walkVerticesFrom [DecidableEq V] (G : EdgeGraph V E) : V → List E → List V
  | u, [] => [u]
  | u, e :: rest =>
    if hu : u ∈ G.ends e then
      u :: walkVerticesFrom G (G.otherEnd hu) rest
    else
      [u]

/-- The ending vertex reached by following edge list `P` from `u` in `G`. -/
def pathEnd [DecidableEq V] (G : EdgeGraph V E) : V → List E → V
  | u, [] => u
  | u, e :: rest =>
    if hu : u ∈ G.ends e then
      pathEnd G (G.otherEnd hu) rest
    else
      u

theorem walkVerticesFrom_eq_of_walkVertices [DecidableEq V] {G : EdgeGraph V E}
    {P : List E} {vs : List V} {u : V}
    (hw : G.WalkVertices P vs) (hhead : vs.head? = some u) :
    walkVerticesFrom G u P = vs := by
  induction P generalizing u vs with
  | nil =>
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead; rfl
      | cons _ _ => exact absurd hw.1 (by simp)
  | cons e rest ih =>
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t =>
      cases t with
      | nil => exact absurd hw.1 (by simp)
      | cons b t' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a
        have hstep0 := hw.2 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep0
        have hu : u ∈ G.ends e := by rw [hstep0.2]; exact Sym2.mem_mk_left _ _
        have hoth : G.otherEnd hu = b := G.otherEnd_eq_of_ends_eq hu hstep0.2
        have hw_tail : G.WalkVertices rest (b :: t') := by
          refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
          have hsi := hw.2 (i + 1) (by simp; omega)
          simpa using hsi
        simp only [walkVerticesFrom, hu, ↓reduceDIte, hoth]
        exact congrArg (u :: ·) (ih hw_tail rfl)

theorem pathEnd_eq_of_walkVertices [DecidableEq V] {G : EdgeGraph V E}
    {P : List E} {vs : List V} {u y : V}
    (hw : G.WalkVertices P vs) (hhead : vs.head? = some u) (hlast : vs.getLast? = some y) :
    pathEnd G u P = y := by
  induction P generalizing u vs with
  | nil =>
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t =>
      cases t with
      | nil =>
        simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hhead hlast
        exact hhead.symm.trans hlast
      | cons _ _ => exact absurd hw.1 (by simp)
  | cons e rest ih =>
    cases vs with
    | nil => exact absurd hw.1 (by simp)
    | cons a t =>
      cases t with
      | nil => exact absurd hw.1 (by simp)
      | cons b t' =>
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst a
        have hstep0 := hw.2 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hstep0
        have hu : u ∈ G.ends e := by rw [hstep0.2]; exact Sym2.mem_mk_left _ _
        have hoth : G.otherEnd hu = b := G.otherEnd_eq_of_ends_eq hu hstep0.2
        have hw_tail : G.WalkVertices rest (b :: t') := by
          refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
          have hsi := hw.2 (i + 1) (by simp; omega)
          simpa using hsi
        have hlast_tail : (b :: t').getLast? = some y := by
          simpa [List.getLast?_cons_cons] using hlast
        simp only [pathEnd, hu, ↓reduceDIte, hoth]
        exact ih hw_tail rfl hlast_tail

theorem pathEnd_eq_of_isPathFrom [DecidableEq V] {G : EdgeGraph V E}
    {x y : V} {P : List E} (h : G.IsPathFrom x y P) : pathEnd G x P = y := by
  obtain ⟨vs, hw, hhead, hlast, _⟩ := h
  exact pathEnd_eq_of_walkVertices hw hhead hlast

end WalkHelpers

/-! ### State and models for `Update-Path` (Algorithm 5) and `Reduce-U-Edges` -/

section Models

variable {V E : Type*}

/-- The mutable state maintained by `Reduce-U-Edges` (Section 7.2):
* `χ`: current partial edge coloring;
* `U`: current separable collection of u-components;
* `ℱ`: current set of active Vizing fans;
* `L`: current round counter;
* `pref`: prefix path `P_F` for each `F ∈ ℱ`;
* `S`: union of edges in `{P_F}_{F ∈ ℱ}`;
* `removedAt`: records `some L_F` when fan `F` is removed from `ℱ` (`none` while still in `ℱ`). -/
structure ReduceState (V E : Type*) where
  χ : E → Option ℕ
  U : Finset (UComponent V E)
  ℱ : Finset (VizingFan V E)
  L : ℕ
  pref : VizingFan V E → List E
  S : Finset E
  removedAt : VizingFan V E → Option ℕ

/-- The output of `Reduce-U-Edges`, separating trivial-fan activation steps, `Update-Path`
steps, and final cleanup steps (clearing `S` and vertex owners of surviving fans) so that Claim
7.11 and Lemma 7.13 can be stated directly. -/
structure ReduceResult (V E : Type*) where
  state : ReduceState V E
  trivialSteps : ℕ
  updateSteps : ℕ
  cleanupSteps : ℕ

/-- Total model steps of `Reduce-U-Edges`. -/
def ReduceResult.steps (r : ReduceResult V E) : ℕ :=
  r.trivialSteps + r.updateSteps + r.cleanupSteps

/-- Look up the unique fan `F' ∈ ℱ` whose prefix path `pref F'` contains edge `e`. -/
noncomputable def findFanOfEdge [DecidableEq E]
    (ℱ : Finset (VizingFan V E)) (pref : VizingFan V E → List E) (e : E) :
    Option (VizingFan V E) := by
  classical
  exact if h : ∃ F' ∈ ℱ, e ∈ pref F' then some h.choose else none

/-- Look up the unique fan `F' ∈ ℱ` containing vertex `y` (as center or leaf). -/
noncomputable def findFanOfVertex [DecidableEq V]
    (ℱ : Finset (VizingFan V E)) (y : V) : Option (VizingFan V E) := by
  classical
  exact if h : ∃ F' ∈ ℱ, y ∈ F'.vertexSet then some h.choose else none

/-- Model of `Vizing(F)` as invoked inside `Update-Path` after truncating an edge on `F`'s
Vizing chain.

Departure from the paper: when Case 1 of `Update-Path` (`build-ufans.tex:156–158`) uncolors
`(z', x)` and `(z', x)` is the first edge `(u', v'_{j'+1})` of `Vizing-Path(F')`, `F'` itself
no longer satisfies condition 3 of Definition 4.1, while its prefix `F'_{≤ j'}` is a trivial
Vizing fan. `vizingAt` runs `G.vizing` on that trivial prefix fan when
`F.leaves[repeatIndex F + 1].edge` is uncolored, and runs `G.vizing κ χ F` directly in all other
cases. See `corrections/paper.md`, "`Update-Path`, Case 1". -/
noncomputable def vizingAt [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (F : VizingFan V E) : (E → Option ℕ) × ℕ :=
  let j := EdgeGraph.repeatIndex F
  if hj : j + 1 < F.leaves.length then
    if χ F.leaves[j + 1].edge = none then
      let Fpref : VizingFan V E := ⟨F.center, F.prime, F.leaves.take (j + 1)⟩
      G.vizing κ χ Fpref
    else
      G.vizing κ χ F
  else
    G.vizing κ χ F

/-- Shared Case 3 activation and cleanup in `Update-Path(F)` (`build-ufans.tex:173–184`):
calls `Vizing(F)`, removes `F` from `ℱ`, `e_F` from `U`, `P_F` from `S`, removes the unique
u-component `g ∈ U \ {e_F}` damaged at `y = Vizing-Path-End(F)` (Lemma 5.9), and if some
`F' ∈ ℱ \ {F}` contains `y`, removes `F'` from `ℱ`, `e_{F'}` from `U`, and `P_{F'}` from `S`. -/
noncomputable def updatePathCase3 [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) (F : VizingFan V E) : ReduceState V E × ℕ :=
  let (χ₁, vSteps) := G.vizing κ st.χ F
  let y := G.vizingPathEnd κ st.χ F
  let q := G.vizingDamagedQuery κ st.χ F
  let ℱ₁ := st.ℱ.erase F
  let U₁ := eraseFanUEdge st.U F
  let S₁ := st.S \ (st.pref F).toFinset
  let rem₁ := Function.update st.removedAt F (some st.L)
  let U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  match findFanOfVertex ℱ₁ y with
  | some F' =>
    let ℱ₂ := ℱ₁.erase F'
    let U₃ := eraseFanUEdge U₂ F'
    let S₂ := S₁ \ (st.pref F').toFinset
    let rem₂ := Function.update rem₁ F' (some st.L)
    let cost := vSteps + F.leaves.length + (st.pref F).length +
      F'.leaves.length + (st.pref F').length + 8
    (⟨χ₁, U₃, ℱ₂, st.L, st.pref, S₂, rem₂⟩, cost)
  | none =>
    let cost := vSteps + F.leaves.length + (st.pref F).length + 5
    (⟨χ₁, U₂, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)

/-- **Algorithm 5 (`Update-Path(F)`, Section 7.2, `build-ufans.tex:144–187`)** as a Lean model
returning `(newState, steps)`.

Departure from the paper: checks whether `P_F` is already maximal (`|P_F| ≥ |Vizing-Path(F)|`)
before taking the `L`-th edge, running `updatePathCase3` directly if so (handling the `L ≥ 4` case
where an earlier call in the same round truncated `Vizing-Path(F)` at an internal vertex outside
`F`). Also uses `vizingAt` in Case 1 when uncoloring the first edge of `Vizing-Path(F')`
(`build-ufans.tex:156–158`). See `corrections/paper.md`, "`Update-Path`, a path that is already
maximal" and "`Update-Path`, Case 1". -/
noncomputable def updatePath [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) (F : VizingFan V E) : ReduceState V E × ℕ :=
  let P := G.vizingPath κ st.χ F
  let PF := st.pref F
  if hnext : PF.length < P.length then
    let e_new := P[PF.length]'hnext
    let PF_new := P.take (PF.length + 1)
    let x := pathEnd G F.center PF
    if e_new ∈ st.S then
      match findFanOfEdge st.ℱ st.pref e_new with
      | some F' =>
        let PF' := st.pref F'
        let vs' := walkVerticesFrom G F'.center PF'
        let k' := PF'.idxOf e_new
        if vs'[k']? = some x then
          -- Case 1: `(x, y)` appears in the same orientation in `P_F` and `P_{F'}`.
          let k := PF.length
          let vs := walkVerticesFrom G F.center PF
          let e₁ := PF.getD (k - 1) e_new
          let e₂ := PF'.getD (k' - 1) e_new
          let z := vs.getD (k - 1) x
          let z' := vs'.getD (k' - 1) x
          let β := (st.χ e₁).getD 0
          let χ₁ := Function.update (Function.update st.χ e₁ none) e₂ none
          let (χ₂, vs₁) := vizingAt G κ χ₁ F
          let (χ₃, vs₂) := vizingAt G κ χ₂ F'
          let ℱ₁ := (st.ℱ.erase F).erase F'
          let U₁ := eraseFanUEdge (eraseFanUEdge st.U F) F'
          let f : UFan V E := ⟨x, z, z', e₁, e₂, β, F.prime⟩
          let U₂ := insert (UComponent.fan f) U₁
          let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
          let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
          let cost := vs₁ + vs₂ + F.leaves.length + F'.leaves.length +
            PF.length + PF'.length + 10
          (⟨χ₃, U₂, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)
        else
          -- Case 2: `(x, y)` appears in opposite orientations in `P_F` and `P_{F'}`.
          let χ₁ := Function.update st.χ e_new none
          let (χ₂, vs₁) := vizingAt G κ χ₁ F
          let (χ₃, vs₂) := vizingAt G κ χ₂ F'
          let ℱ₁ := (st.ℱ.erase F).erase F'
          let U₁ := eraseFanUEdge (eraseFanUEdge st.U F) F'
          let S₁ := st.S \ (PF.toFinset ∪ PF'.toFinset)
          let rem₁ := Function.update (Function.update st.removedAt F (some st.L)) F' (some st.L)
          let cost := vs₁ + vs₂ + F.leaves.length + F'.leaves.length +
            PF.length + PF'.length + 8
          (⟨χ₃, U₁, ℱ₁, st.L, st.pref, S₁, rem₁⟩, cost)
      | none =>
        -- Unreachable under Invariant 7.5(3) (`S = ⋃ P_{F'}`).
        (st, 2)
    else
      let st_ext : ReduceState V E :=
        { st with
          pref := Function.update st.pref F PF_new
          S := insert e_new st.S }
      if PF.length + 1 = P.length then
        -- Case 3: `P_F` is now maximal.
        let (st', c3) := updatePathCase3 G κ st_ext F
        (st', c3 + 4)
      else
        -- `P_F` extended by one edge; `F` remains in `ℱ`.
        (st_ext, 4)
  else
    -- Pre-maximal branch: `P_F` was already maximal of length `L - 1`.
    let (st', c3) := updatePathCase3 G κ st F
    (st', c3 + 1)

/-- Activate a single trivial Vizing fan `F ∈ ℱ` in step 1 of `Reduce-U-Edges`
(`build-ufans.tex:121`): call `Vizing(F)`, remove `F` from `ℱ`, `e_F` from `U`, and any
u-component damaged by `Vizing(F)` from `U` (Lemma 5.9). -/
noncomputable def activateTrivialFan [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) (F : VizingFan V E) : ReduceState V E × ℕ :=
  let (χ₁, vSteps) := G.vizing κ st.χ F
  let q := G.vizingDamagedQuery κ st.χ F
  let ℱ₁ := st.ℱ.erase F
  let U₁ := eraseFanUEdge st.U F
  let U₂ := match EdgeGraph.findComponent U₁ q.1 q.2 with
    | some g => U₁.erase g
    | none => U₁
  let rem₁ := Function.update st.removedAt F (some st.L)
  let cost := vSteps + F.leaves.length + 4
  (⟨χ₁, U₂, ℱ₁, st.L, st.pref, st.S, rem₁⟩, cost)

/-- Scan a list of fans and activate all trivial Vizing fans among them (`build-ufans.tex:121`). -/
noncomputable def activateTrivialFansList [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E)
    (κ : ℕ) (st : ReduceState V E) : List (VizingFan V E) → ReduceState V E × ℕ
  | [] => (st, 0)
  | F :: rest =>
    if F ∈ st.ℱ ∧ F.IsTrivial G κ st.χ then
      let (st₁, s₁) := activateTrivialFan G κ st F
      let (st₂, s₂) := activateTrivialFansList G κ st₁ rest
      (st₂, s₁ + s₂ + 1)
    else
      let (st₂, s₂) := activateTrivialFansList G κ st rest
      (st₂, s₂ + 1)

/-- Step 1 of `Reduce-U-Edges`: scan through all fans in `st.ℱ` and activate the trivial ones. -/
noncomputable def activateTrivialFans [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) : ReduceState V E × ℕ :=
  activateTrivialFansList G κ st st.ℱ.toList

/-- Scan a list of fans in a single round, calling `Update-Path(F)` on each `F` still in `st.ℱ`
(charging `1` step to skip a fan already removed earlier in the round). -/
noncomputable def reduceRoundList [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) : List (VizingFan V E) → ReduceState V E × ℕ
  | [] => (st, 0)
  | F :: rest =>
    if F ∈ st.ℱ then
      let (st₁, s₁) := updatePath G κ st F
      let (st₂, s₂) := reduceRoundList G κ st₁ rest
      (st₂, s₁ + s₂)
    else
      let (st₂, s₂) := reduceRoundList G κ st rest
      (st₂, s₂ + 1)

/-- One round of `Reduce-U-Edges` (`build-ufans.tex:140–141`): increment `L` by `1` and call
`Update-Path(F)` for each `F ∈ ℱ`. -/
noncomputable def reduceRound [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (st : ReduceState V E) : ReduceState V E × ℕ :=
  let st_inc : ReduceState V E := { st with L := st.L + 1 }
  reduceRoundList G κ st_inc st_inc.ℱ.toList

/-- Main round loop of `Reduce-U-Edges` (`build-ufans.tex:141`): repeat rounds until
`|ℱ| ≤ λ_α / 2`. The structural fuel parameter `fuel` is instantiated with `G.edges.card + 1`,
which is strictly larger than the maximum possible length of any simple path in `G`. -/
noncomputable def reduceLoop [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (lam0 : ℕ) (st : ReduceState V E) : ℕ → ReduceState V E × ℕ
  | 0 => (st, 0)
  | fuel + 1 =>
    if st.ℱ.card ≤ lam0 / 2 then
      (st, 0)
    else
      let (st₁, s₁) := reduceRound G κ st
      let (st₂, s₂) := reduceLoop G κ lam0 st₁ fuel
      (st₂, s₁ + s₂)

/-- Initial state of `Reduce-U-Edges` (`L = 0`, `S = ∅`, `P_F = ∅`). -/
def initReduceState (χ : E → Option ℕ) (U : Finset (UComponent V E))
    (ℱ : Finset (VizingFan V E)) : ReduceState V E :=
  ⟨χ, U, ℱ, 0, fun _ => [], ∅, fun _ => none⟩

/-- **The subroutine `Reduce-U-Edges`** (Section 7.2, `build-ufans.tex:111–187`) as a Lean model:
1. Activates and removes all trivial Vizing fans in `ℱ` (Lemma 5.9).
2. Initializes `L ← 0`, `S ← ∅`, `P_F ← ∅` for all `F ∈ ℱ`.
3. Repeats rounds (incrementing `L` and calling `Update-Path(F)` for each `F ∈ ℱ`) until
   `|ℱ| ≤ λ_α / 2`.
4. Charges final cleanup of `S` and vertex owners of surviving fans in `st₂.ℱ`
   (`|S| + ∑_{F ∈ st₂.ℱ} (|F.leaves| + 1)` steps) to leave scratch memory zeroed. -/
noncomputable def reduceUEdges [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (χ : E → Option ℕ) (U : Finset (UComponent V E))
    (ℱ : Finset (VizingFan V E)) : ReduceResult V E :=
  let lam0 := ℱ.card
  let st₀ := initReduceState χ U ℱ
  let (st₁, trivSteps) := activateTrivialFans G κ st₀
  let (st₂, updSteps) := reduceLoop G κ lam0 st₁ (G.edges.card + 1)
  let cleanup := st₂.S.card + ∑ F ∈ st₂.ℱ, (F.leaves.length + 1)
  ⟨st₂, trivSteps, updSteps, cleanup⟩

end Models

end Vizing
