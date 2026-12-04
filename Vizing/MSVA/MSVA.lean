module

public import Vizing.MSVA.ChainAlg

/-!
# Multi-Step Vizing Algorithm (Algorithm 5.3 of [BernshteynD23], multigraph form)

This file defines the Lean model of the Multi-Step Vizing Algorithm (MSVA, Algorithm 5.3 of
[BernshteynD23] in the loopless multigraph form of [Dhawan24]) along with its helper functions
(`walkVerts`, `fanLeaves`, `scanIntersection`, `markVerts`, `markEdges`, `chainOfSteps`,
`tailChain`) and their basic algebraic and structural lemmas.

Random choices (`ℓ' ∈ [ℓ, 2ℓ - 1]` per `while`-loop iteration) are passed explicitly as arguments
to `msvaStep` and `msvaRun`. Elementary step counts are tracked in `stepCount`.

## Canonical intersection-scanning order
To make "the first intersection point of `F̃ + P̃` with `C + F_k + P_k`" (Algorithm 5.3, line 17)
completely unambiguous—supporting both Lemma 5.8 (`0`-backward step hits `V(F_k)`) and the
entropy-compression analysis of [BernshteynD23, Lemma 6.3]—`scanIntersection` scans `F̃ + P̃` in
the fixed canonical order:
1. All vertices of `V(F̃)`: pivot `u`, then the leaves `fanLeaves G u F̃` in order.
2. All edges of `E(F̃)` in order.
3. Alternating along `P̃.tail = [e₁, …, e_{s-1}]` starting from `v₁ = vEnd(F̃)`: for each
   `pos = 0, …, s - 2`, check edge `e_{pos+1}` in `visE`, then vertex `v_{pos+2}` in `visV`.
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Computational vertex-walk and fan-leaf helpers -/

/-- Compute the vertex sequence `[v₀, v₁, …, v_k]` obtained by starting at `v₀` and stepping
across each edge `e` in `es` via `G.otherEnd` whenever `v ∈ G.ends e` (staying at `v` otherwise). -/
def walkVerts (G : EdgeGraph V E) [DecidableEq V] : V → List E → List V
  | v, [] => [v]
  | v, e :: es =>
      let w := if h : v ∈ G.ends e then G.otherEnd h else v
      v :: walkVerts G w es

/-- The list of non-pivot endpoints (leaves) of a fan `F` with pivot `x`, in order. -/
def fanLeaves (G : EdgeGraph V E) [DecidableEq V] (x : V) (F : List E) : List V :=
  F.map fun e => if h : x ∈ G.ends e then G.otherEnd h else x

theorem walkVerts_length (G : EdgeGraph V E) [DecidableEq V] (v : V) (es : List E) :
    (walkVerts G v es).length = es.length + 1 := by
  induction es generalizing v with
  | nil => simp [walkVerts]
  | cons e es ih => simp [walkVerts, ih]

theorem walkVerts_ne_nil (G : EdgeGraph V E) [DecidableEq V] (v : V) (es : List E) :
    walkVerts G v es ≠ [] := by
  cases es <;> simp [walkVerts]

theorem walkVerts_head? (G : EdgeGraph V E) [DecidableEq V] (v : V) (es : List E) :
    (walkVerts G v es).head? = some v := by
  cases es <;> simp [walkVerts]

theorem walkVerts_eq_of_walkVertices [DecidableEq V] {G : EdgeGraph V E} {es : List E}
    {vs : List V} {v : V} (hw : G.WalkVertices es vs) (hh : vs.head? = some v) :
    walkVerts G v es = vs := by
  induction es generalizing vs v with
  | nil =>
    cases vs with
    | nil => simp at hh
    | cons a t =>
      have hlen : (a :: t).length = 1 := hw.1
      cases t with
      | nil =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        simp [walkVerts, hh]
      | cons _ _ => simp at hlen
  | cons e es ih =>
    cases vs with
    | nil => simp at hh
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      cases t with
      | nil =>
        have hlen := hw.1
        simp at hlen
      | cons b rest =>
        have h0 := hw.2 0 (by simp)
        simp only [List.getElem_cons_zero, Nat.zero_add, List.getElem_cons_succ] at h0
        have ha_mem : a ∈ G.ends e := by rw [h0.2]; exact Sym2.mem_mk_left _ _
        have hother : G.otherEnd ha_mem = b := by
          have hs := (G.otherEnd_spec ha_mem).symm
          rw [h0.2, Sym2.eq_iff] at hs
          rcases hs with ⟨_, h⟩ | ⟨h1, h2⟩
          · exact h.symm
          · exact (G.loopless _ h0.1 (by rw [h0.2, h2]; simp)).elim
        have hw_tail : G.WalkVertices es (b :: rest) := by
          refine ⟨by have := hw.1; simp at this ⊢; omega, fun i hi => ?_⟩
          have hstep := hw.2 (i + 1) (by simp; omega)
          simpa using hstep
        simp only [walkVerts, ha_mem, ↓reduceDIte, hother]
        congr 1
        exact ih hw_tail rfl

theorem walkVerts_take [DecidableEq V] (G : EdgeGraph V E) (v : V) (es : List E) (k : ℕ) :
    walkVerts G v (es.take k) = (walkVerts G v es).take (k + 1) := by
  induction es generalizing v k with
  | nil => simp [walkVerts]
  | cons e es ih =>
    cases k with
    | zero => simp [walkVerts]
    | succ k =>
      simp only [List.take_succ_cons, walkVerts]
      congr 1
      exact ih _ k

theorem fanLeaves_length [DecidableEq V] (G : EdgeGraph V E) (x : V) (F : List E) :
    (fanLeaves G x F).length = F.length :=
  List.length_map _

theorem fanLeaves_getLastD_eq_fanVEnd [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) :
    (fanLeaves G x F).getLastD x = fanVEnd G x F hF := by
  have hne : fanLeaves G x F ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [fanLeaves_length] at this
    exact hF.1.nonempty (List.eq_nil_of_length_eq_zero this)
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  dsimp only [Option.getD]
  rw [List.getLast_eq_getElem]
  have hidx : (fanLeaves G x F).length - 1 = F.length - 1 := by rw [fanLeaves_length]
  simp only [fanLeaves, List.getElem_map, List.length_map,
    ← chainEnd_eq_getElem_last hF.1.nonempty,
    hF.2 _ (chainEnd_mem hF.1.nonempty), ↓reduceDIte]
  rfl

theorem mem_fanLeaves_iff [DecidableEq V] {G : EdgeGraph V E} {x : V} {F : List E}
    (hF : IsFan G x F) (v : V) :
    v ∈ x :: fanLeaves G x F ↔ v ∈ chainVerts G F := by
  constructor
  · intro hv
    rw [List.mem_cons] at hv
    rcases hv with rfl | hleaf
    · exact mem_chainVerts.mpr ⟨chainStart F hF.1.nonempty, chainStart_mem hF.1.nonempty,
        hF.2 _ (chainStart_mem hF.1.nonempty)⟩
    · rw [fanLeaves, List.mem_map] at hleaf
      obtain ⟨e, heF, rfl⟩ := hleaf
      have hx : x ∈ G.ends e := hF.2 e heF
      simp only [hx, ↓reduceDIte]
      exact mem_chainVerts.mpr ⟨e, heF, G.otherEnd_mem hx⟩
  · intro hv
    obtain ⟨e, heF, hve⟩ := mem_chainVerts.mp hv
    have hx : x ∈ G.ends e := hF.2 e heF
    rw [(G.otherEnd_spec hx).symm, Sym2.mem_iff] at hve
    rcases hve with rfl | rfl
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem x ?_
      rw [fanLeaves, List.mem_map]
      exact ⟨e, heF, by simp [hx]⟩

/-! ### Marking and scanning visited maps -/

/-- Set `visV` to `val` on every vertex in `vs`. -/
def markVerts [DecidableEq V] (visV : V → Option ℕ) (vs : List V) (val : Option ℕ) : V → Option ℕ :=
  vs.foldl (fun f v => Function.update f v val) visV

/-- Set `visE` to `val` on every edge in `es`. -/
def markEdges [DecidableEq E] (visE : E → Option ℕ) (es : List E) (val : Option ℕ) : E → Option ℕ :=
  es.foldl (fun f e => Function.update f e val) visE

theorem markVerts_apply [DecidableEq V] (visV : V → Option ℕ) (vs : List V) (val : Option ℕ)
    (v : V) :
    markVerts visV vs val v = if v ∈ vs then val else visV v := by
  induction vs generalizing visV with
  | nil => simp [markVerts]
  | cons a t ih =>
    simp only [markVerts, List.foldl_cons]
    rw [show t.foldl (fun f v => Function.update f v val) (Function.update visV a val) v =
        markVerts (Function.update visV a val) t val v from rfl, ih]
    by_cases ht : v ∈ t
    · simp [ht]
    · by_cases ha : v = a
      · subst ha; simp [ht]
      · simp [ht, ha]

theorem markEdges_apply [DecidableEq E] (visE : E → Option ℕ) (es : List E) (val : Option ℕ)
    (e : E) :
    markEdges visE es val e = if e ∈ es then val else visE e :=
  markVerts_apply visE es val e

/-- An intersection found while scanning `F̃ + P̃` against `(visV, visE)` in canonical order.
For `pathEdge` and `pathVertex`, `pos` is the 0-based index into `P̃.tail`. -/
inductive Intersection (V E : Type*) where
  | fanVertex (j : ℕ) (v : V)
  | fanEdge (j : ℕ) (e : E)
  | pathEdge (j : ℕ) (e : E) (pos : ℕ)
  | pathVertex (j : ℕ) (v : V) (pos : ℕ)
  deriving DecidableEq

/-- The step index `j` of the component `F_j + P_j` hit by an intersection. -/
def Intersection.stepIdx : Intersection V E → ℕ
  | .fanVertex j _ => j
  | .fanEdge j _ => j
  | .pathEdge j _ _ => j
  | .pathVertex j _ _ => j

/-- Phase 1 of `scanIntersection`: scan vertices of `F̃` against `visV`. -/
def scanFanVerts (visV : V → Option ℕ) : List V → Option (Intersection V E)
  | [] => none
  | v :: vs =>
      match visV v with
      | some j => some (.fanVertex j v)
      | none => scanFanVerts visV vs

/-- Phase 2 of `scanIntersection`: scan edges of `F̃` against `visE`. -/
def scanFanEdges (visE : E → Option ℕ) : List E → Option (Intersection V E)
  | [] => none
  | e :: es =>
      match visE e with
      | some j => some (.fanEdge j e)
      | none => scanFanEdges visE es

/-- Phase 3 of `scanIntersection`: scan `P̃.tail` alternating edge `e_{pos+1}` (in `visE`)
and vertex `v_{pos+2}` (in `visV`), starting from `v₁ = vEnd(F̃)`. -/
def scanPathTail (G : EdgeGraph V E) [DecidableEq V]
    (visV : V → Option ℕ) (visE : E → Option ℕ) :
    V → List E → ℕ → Option (Intersection V E)
  | _, [], _ => none
  | v, e :: es, pos =>
      match visE e with
      | some j => some (.pathEdge j e pos)
      | none =>
          let w := if h : v ∈ G.ends e then G.otherEnd h else v
          match visV w with
          | some j => some (.pathVertex j w pos)
          | none => scanPathTail G visV visE w es (pos + 1)

/-- Scan `F̃ + P̃` (with fan pivot `u`) against `(visV, visE)` in canonical order. -/
def scanIntersection (G : EdgeGraph V E) [DecidableEq V]
    (visV : V → Option ℕ) (visE : E → Option ℕ)
    (u : V) (F P : List E) : Option (Intersection V E) :=
  match scanFanVerts (E := E) visV (u :: fanLeaves G u F) with
  | some hit => some hit
  | none =>
      match scanFanEdges (V := V) visE F with
      | some hit => some hit
      | none =>
          let y := (fanLeaves G u F).getLastD u
          scanPathTail G visV visE y P.tail 0

theorem scanFanVerts_eq_none_iff (visV : V → Option ℕ) (vs : List V) :
    scanFanVerts (E := E) visV vs = none ↔ ∀ v ∈ vs, visV v = none := by
  induction vs with
  | nil => simp [scanFanVerts]
  | cons v vs ih =>
    simp only [scanFanVerts]
    cases hv : visV v with
    | some j =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨v, List.mem_cons_self, by simp [hv]⟩
    | none =>
      rw [ih]
      simp [hv]

theorem scanFanEdges_eq_none_iff (visE : E → Option ℕ) (es : List E) :
    scanFanEdges (V := V) visE es = none ↔ ∀ e ∈ es, visE e = none := by
  induction es with
  | nil => simp [scanFanEdges]
  | cons e es ih =>
    simp only [scanFanEdges]
    cases he : visE e with
    | some j =>
      simp only [reduceCtorEq, false_iff, not_forall]
      exact ⟨e, List.mem_cons_self, by simp [he]⟩
    | none =>
      rw [ih]
      simp [he]

theorem scanPathTail_eq_none_iff [DecidableEq V] (G : EdgeGraph V E)
    (visV : V → Option ℕ) (visE : E → Option ℕ) (v : V) (es : List E) (pos : ℕ) :
    scanPathTail G visV visE v es pos = none ↔
      (∀ e ∈ es, visE e = none) ∧ (∀ w ∈ (walkVerts G v es).tail, visV w = none) := by
  induction es generalizing v pos with
  | nil => simp [scanPathTail, walkVerts]
  | cons e es ih =>
    simp only [scanPathTail, walkVerts, List.tail_cons]
    set w := if h : v ∈ G.ends e then G.otherEnd h else v
    cases he : visE e with
    | some j =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro h; exact absurd (h e List.mem_cons_self) (by simp [he])
    | none =>
      cases hw : visV w with
      | some j =>
        simp only [reduceCtorEq, false_iff, not_and]
        intro _ h
        have hwm : w ∈ walkVerts G w es := by
          cases es <;> simp [walkVerts]
        exact absurd (h w hwm) (by simp [hw])
      | none =>
        rw [ih w (pos + 1)]
        constructor
        · rintro ⟨hes, hvs⟩
          refine ⟨fun e' he' => ?_, fun u hu => ?_⟩
          · rcases List.mem_cons.mp he' with rfl | ht
            · exact he
            · exact hes e' ht
          · cases es with
            | nil =>
              simp only [walkVerts, List.mem_singleton] at hu
              rwa [hu]
            | cons e2 es2 =>
              simp only [walkVerts, List.mem_cons] at hu
              rcases hu with rfl | ht
              · exact hw
              · exact hvs u (by simpa [walkVerts] using ht)
        · rintro ⟨hes, hvs⟩
          refine ⟨fun e' he' => hes e' (List.mem_cons_of_mem _ he'), fun u hu => hvs u ?_⟩
          exact List.mem_of_mem_tail hu

theorem scanFanVerts_eq_some {visV : V → Option ℕ} {vs : List V} {hit : Intersection V E}
    (h : scanFanVerts visV vs = some hit) :
    ∃ j v, hit = .fanVertex j v ∧ v ∈ vs ∧ visV v = some j := by
  induction vs with
  | nil => simp [scanFanVerts] at h
  | cons v vs ih =>
    simp only [scanFanVerts] at h
    cases hv : visV v with
    | some j =>
      rw [hv] at h; cases h
      exact ⟨j, v, rfl, List.mem_cons_self, hv⟩
    | none =>
      rw [hv] at h
      obtain ⟨j, w, rfl, hmem, hw⟩ := ih h
      exact ⟨j, w, rfl, List.mem_cons_of_mem _ hmem, hw⟩

theorem scanFanEdges_eq_some {visE : E → Option ℕ} {es : List E} {hit : Intersection V E}
    (h : scanFanEdges visE es = some hit) :
    ∃ j e, hit = .fanEdge j e ∧ e ∈ es ∧ visE e = some j := by
  induction es with
  | nil => simp [scanFanEdges] at h
  | cons e es ih =>
    simp only [scanFanEdges] at h
    cases he : visE e with
    | some j =>
      rw [he] at h; cases h
      exact ⟨j, e, rfl, List.mem_cons_self, he⟩
    | none =>
      rw [he] at h
      obtain ⟨j, e', rfl, hmem, he'⟩ := ih h
      exact ⟨j, e', rfl, List.mem_cons_of_mem _ hmem, he'⟩

theorem scanPathTail_eq_some [DecidableEq V] {G : EdgeGraph V E}
    {visV : V → Option ℕ} {visE : E → Option ℕ} {v : V} {es : List E} {base : ℕ}
    {hit : Intersection V E} (h : scanPathTail G visV visE v es base = some hit) :
    (∃ j e p, ∃ hp : p < es.length,
      hit = .pathEdge j e (base + p) ∧ es[p] = e ∧ visE e = some j ∧
      (∀ r (hr : r < p), visE (es[r]'(by omega)) = none) ∧
      (∀ r (hr : r < p), visV ((walkVerts G v es)[r + 1]'(by rw [walkVerts_length]; omega)) = none)) ∨
    (∃ j w p, ∃ hp : p < es.length,
      hit = .pathVertex j w (base + p) ∧
      (walkVerts G v es)[p + 1]'(by rw [walkVerts_length]; omega) = w ∧ visV w = some j ∧
      (∀ r (hr : r ≤ p), visE (es[r]'(by omega)) = none) ∧
      (∀ r (hr : r < p), visV ((walkVerts G v es)[r + 1]'(by rw [walkVerts_length]; omega)) = none)) := by
  induction es generalizing v base with
  | nil => simp [scanPathTail] at h
  | cons e es ih =>
    simp only [scanPathTail] at h
    set w := if h' : v ∈ G.ends e then G.otherEnd h' else v
    cases he : visE e with
    | some j =>
      rw [he] at h; cases h
      left
      exact ⟨j, e, 0, by simp, by simp, rfl, he, fun r hr => by omega, fun r hr => by omega⟩
    | none =>
      rw [he] at h
      cases hw : visV w with
      | some j =>
        rw [hw] at h; cases h
        right
        have hw_eq : (walkVerts G v (e :: es))[1]'(by rw [walkVerts_length]; simp) = w := by
          cases es <;> simp [walkVerts, w]
        refine ⟨j, w, 0, by simp, by simp, hw_eq, hw, fun r hr => ?_, fun r hr => by omega⟩
        have hr0 : r = 0 := by omega
        subst hr0; exact he
      | none =>
        rw [hw] at h
        have hstep_walk : ∀ r (hr : r < es.length),
            (walkVerts G v (e :: es))[r + 2]'(by rw [walkVerts_length]; simp; omega) =
            (walkVerts G w es)[r + 1]'(by rw [walkVerts_length]; omega) := fun r hr => by
          simp [walkVerts, w]
        have hwalk1 : (walkVerts G v (e :: es))[1]'(by rw [walkVerts_length]; simp) = w := by
          cases es <;> simp [walkVerts, w]
        rcases ih h with ⟨j, e', p, hp, rfl, he'eq, hve', hprevE, hprevV⟩ |
            ⟨j, u, p, hp, rfl, hueq, hvu, hprevE, hprevV⟩
        · left
          refine ⟨j, e', p + 1, by simp; omega, by congr 1; omega, by simpa using he'eq, hve',
            fun r hr => ?_, fun r hr => ?_⟩
          · cases r with
            | zero => exact he
            | succ r' => exact hprevE r' (by omega)
          · cases r with
            | zero => simpa [hwalk1] using hw
            | succ r' =>
              change visV ((walkVerts G v (e :: es))[r' + 2]'(by rw [walkVerts_length]; simp; omega)) = none
              rw [hstep_walk r' (by omega)]
              exact hprevV r' (by omega)
        · right
          refine ⟨j, u, p + 1, by simp; omega, by congr 1; omega, ?_, hvu,
            fun r hr => ?_, fun r hr => ?_⟩
          · change (walkVerts G v (e :: es))[p + 2]'(by rw [walkVerts_length]; simp; omega) = u
            rw [hstep_walk p hp]; exact hueq
          · cases r with
            | zero => exact he
            | succ r' => exact hprevE r' (by omega)
          · cases r with
            | zero => simpa [hwalk1] using hw
            | succ r' =>
              change visV ((walkVerts G v (e :: es))[r' + 2]'(by rw [walkVerts_length]; simp; omega)) = none
              rw [hstep_walk r' (by omega)]
              exact hprevV r' (by omega)

/-! ### Multi-step chain state and Algorithm 5.3 -/

/-- One committed Vizing-chain step `(F_r, P_r)` in the multi-step Vizing chain `C`,
together with its original untruncated length-`2ℓ` candidate path `fullPath` so that
rollback to step `r` restores `(F_r, P'_r)` directly (Algorithm 5.3, line 22). -/
structure StepRecord (V E : Type*) where
  fan : List E
  pivot : V
  path : List E
  fullPath : List E
  truncLen : ℕ
  alpha : ℕ
  beta : ℕ

/-- State of Algorithm 5.3 at the beginning of a `while`-loop iteration. -/
structure MSVAState (V E : Type*) where
  startEdge : E
  steps : List (StepRecord V E)
  candF : List E
  candPivot : V
  candP : List E
  candAlpha : ℕ
  candBeta : ℕ
  psi : E → Option ℕ
  visV : V → Option ℕ
  visE : E → Option ℕ
  stepCount : ℕ

/-- Outcome of one `while`-loop iteration of Algorithm 5.3 (`msvaStep`). -/
inductive MSVAStepResult (V E : Type*) where
  /-- Terminated at line 6 with `C + F + P` and total `stepCount`. -/
  | done (chain : List E) (stepCount : ℕ)
  /-- Advanced to `nextState`, changing step count by `delta` (`1` forward, `j - k ≤ 0` on
  rollback to step `j`), with `hit = some _` on rollback and `none` on append. -/
  | cont (nextState : MSVAState V E) (delta : ℤ) (hit : Option (Intersection V E))
  /-- Reached line 24 (`FAIL`) — proven unreachable in `lemma_5_5`. -/
  | fail (stepCount : ℕ)

/-- Outcome of running `msvaRun` over a finite list of random truncation lengths `ls`. -/
inductive MSVARunResult (V E : Type*) where
  | done (chain : List E) (deltas : List ℤ) (stepCount : ℕ)
  | running (state : MSVAState V E) (deltas : List ℤ)
  | fail (deltas : List ℤ) (stepCount : ℕ)

/-- Concatenate a list of step records onto `[e]`:
`chainOfSteps e [] = [e]` and appending `r` forms `chainSum (chainSum acc r.fan) r.path`. -/
def chainOfSteps (e : E) (steps : List (StepRecord V E)) : List E :=
  steps.foldl (fun acc r => chainSum (chainSum acc r.fan) r.path) [e]

/-- The suffix chain `F_j + P_j + ⋯ + F_k + P_k` rolled back at line 18 of Algorithm 5.3. -/
def tailChain (segs : List (StepRecord V E)) : List E :=
  match segs with
  | [] => []
  | r :: rs => rs.foldl (fun acc s => chainSum (chainSum acc s.fan) s.path) (chainSum r.fan r.path)

/-- Extract the `(F_r, P_r)` pairs from a list of step records (for `IsNonIntersecting`). -/
def stepPairs (steps : List (StepRecord V E)) : List (List E × List E) :=
  steps.map fun r => (r.fan, r.path)

/-- Initialization of Algorithm 5.3 (lines 1–3): zero `visited`, run `FirstChain`, set
`C = (e)`, `ψ = φ`, `k = 0`. -/
noncomputable def msvaInit [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (e : E) (x : V) (hx : x ∈ G.ends e) (ℓ : ℕ) : MSVAState V E :=
  let out := firstChain G κ φ e hx ℓ
  { startEdge := e
    steps := []
    candF := out.fan
    candPivot := x
    candP := out.path
    candAlpha := out.alpha
    candBeta := out.beta
    psi := φ
    visV := fun _ => none
    visE := fun _ => none
    stepCount := out.steps + 1 }

/-- One iteration of the `while` loop of Algorithm 5.3 (lines 4–27), given the random truncation
length `ℓ'` for step 8. -/
noncomputable def msvaStep [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (ℓ : ℕ) (st : MSVAState V E) (ℓ' : ℕ) : MSVAStepResult V E :=
  if st.candP.length < 2 * ℓ then
    let C := chainOfSteps st.startEdge st.steps
    .done (chainSum (chainSum C st.candF) st.candP) (st.stepCount + 1)
  else
    let k := st.steps.length
    let Pk := st.candP.take ℓ'
    let β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    let α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    let segK := chainSum st.candF Pk
    let ψ_next := shift st.psi segK
    let fanVertsK := st.candPivot :: fanLeaves G st.candPivot st.candF
    let visV_next := markVerts st.visV fanVertsK (some k)
    let visE_next := markEdges st.visE Pk.tail.dropLast (some k)
    let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    let vsK := walkVerts G yK Pk.tail
    let u := vsK.getD (ℓ' - 2) st.candPivot
    let uv := Pk.getLastD st.startEdge
    let recK : StepRecord V E :=
      { fan := st.candF
        pivot := st.candPivot
        path := Pk
        fullPath := st.candP
        truncLen := ℓ'
        alpha := st.candAlpha
        beta := st.candBeta }
    let steps' := st.steps ++ [recK]
    let baseCost := st.stepCount + st.candF.length + Pk.length + 1
    if hu : u ∈ G.ends uv then
      let out := nextChain G κ ψ_next uv hu ℓ α_next β_next
      let scanCost := baseCost + out.steps + out.fan.length + out.path.length + 1
      match scanIntersection G visV_next visE_next u out.fan out.path with
      | some hit =>
          let j := hit.stepIdx
          if hj : j < steps'.length then
            let dropped := steps'.drop j
            let rbChain := tailChain dropped
            let ψ_rb := shift ψ_next rbChain.reverse
            let visV_rb := dropped.foldl
              (fun acc r => markVerts acc (r.pivot :: fanLeaves G r.pivot r.fan) none) visV_next
            let visE_rb := dropped.foldl
              (fun acc r => markEdges acc r.path.tail.dropLast none) visE_next
            let recJ := steps'[j]
            let rbCost := scanCost + rbChain.length +
              dropped.foldl (fun acc r => acc + r.fan.length + r.path.length) 0 + 1
            .cont
              { startEdge := st.startEdge
                steps := steps'.take j
                candF := recJ.fan
                candPivot := recJ.pivot
                candP := recJ.fullPath
                candAlpha := recJ.alpha
                candBeta := recJ.beta
                psi := ψ_rb
                visV := visV_rb
                visE := visE_rb
                stepCount := rbCost }
              ((j : ℤ) - (k : ℤ))
              (some hit)
          else
            .fail scanCost
      | none =>
          let yTilde := (fanLeaves G u out.fan).getLastD u
          let vEndP := (walkVerts G yTilde out.path.tail).getLastD yTilde
          if 2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧ vEndP = u then
            .fail scanCost
          else
            .cont
              { startEdge := st.startEdge
                steps := steps'
                candF := out.fan
                candPivot := u
                candP := out.path
                candAlpha := out.alpha
                candBeta := out.beta
                psi := ψ_next
                visV := visV_next
                visE := visE_next
                stepCount := scanCost }
              1
              none
    else
      .fail baseCost

/-- Run `msvaStep` repeatedly starting from `st` using truncation lengths `ls`, accumulating
the step-size sequence `deltas` in chronological order. -/
noncomputable def msvaLoop [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (ℓ : ℕ) (st : MSVAState V E) (ls : List ℕ)
    (deltasAcc : List ℤ := []) : MSVARunResult V E :=
  match ls with
  | [] => .running st deltasAcc.reverse
  | ℓ' :: rest =>
      match msvaStep G κ ℓ st ℓ' with
      | .done C steps => .done C deltasAcc.reverse steps
      | .cont st' d _ => msvaLoop G κ ℓ st' rest (d :: deltasAcc)
      | .fail steps => .fail deltasAcc.reverse steps

/-- **Algorithm 5.3 of [BernshteynD23] (`MSVA`, multigraph form)**:
initialize via `msvaInit` and run `msvaLoop` on the sequence of random truncation lengths `ls`. -/
noncomputable def msvaRun [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ : ℕ) (φ : E → Option ℕ)
    (e : E) (x : V) (hx : x ∈ G.ends e) (ℓ : ℕ) (ls : List ℕ) : MSVARunResult V E :=
  msvaLoop G κ ℓ (msvaInit G κ φ e x hx ℓ) ls

/-! ### Algebraic lemmas for `chainSum`, `chainOfSteps`, and `tailChain` -/

theorem chainOfSteps_nil (e : E) :
    chainOfSteps e ([] : List (StepRecord V E)) = [e] := rfl

theorem chainOfSteps_append_singleton (e : E) (steps : List (StepRecord V E))
    (r : StepRecord V E) :
    chainOfSteps e (steps ++ [r]) =
      chainSum (chainSum (chainOfSteps e steps) r.fan) r.path := by
  simp [chainOfSteps, List.foldl_append]

theorem chainOfSteps_ne_nil (e : E) (steps : List (StepRecord V E)) :
    chainOfSteps e steps ≠ [] := by
  induction steps using List.reverseRecOn with
  | nil => simp [chainOfSteps]
  | append_singleton s r ih =>
    rw [chainOfSteps_append_singleton]
    exact chainSum_ne_nil (chainSum_ne_nil ih)

theorem chainOfSteps_split (e : E) (pre suf : List (StepRecord V E)) (hsuf : suf ≠ [])
    (hfan : ∀ r ∈ suf, r.fan ≠ []) :
    chainOfSteps e (pre ++ suf) = chainSum (chainOfSteps e pre) (tailChain suf) := by
  cases suf with
  | nil => exact absurd rfl hsuf
  | cons r rs =>
    have hfold : ∀ (acc : List E) (mid : List E) (hmid : mid ≠ [])
        (xs : List (StepRecord V E)),
        xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) (chainSum acc mid) =
        chainSum acc (xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) mid) := by
      intro acc mid hmid xs
      induction xs generalizing mid with
      | nil => rfl
      | cons s xs' ih =>
        simp only [List.foldl_cons]
        have hmid1 : chainSum mid s.fan ≠ [] := chainSum_ne_nil hmid
        have hmid2 : chainSum (chainSum mid s.fan) s.path ≠ [] := chainSum_ne_nil hmid1
        rw [chainSum_assoc hmid, chainSum_assoc hmid1]
        exact ih _ hmid2
    simp only [chainOfSteps, List.foldl_append, List.foldl_cons, tailChain]
    have hrf : r.fan ≠ [] := hfan r List.mem_cons_self
    have hmid : chainSum r.fan r.path ≠ [] := chainSum_ne_nil hrf
    rw [chainSum_assoc hrf]
    exact hfold _ _ hmid rs

theorem chainStart_tailChain {r : StepRecord V E} {rs : List (StepRecord V E)}
    (hr : r.fan ≠ []) :
    let hne : tailChain (r :: rs) ≠ [] := by
      have hfold : ∀ (acc : List E) (xs : List (StepRecord V E)), acc ≠ [] →
          xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) acc ≠ [] := by
        intro acc xs hacc
        induction xs generalizing acc with
        | nil => exact hacc
        | cons s xs' ih =>
          simp only [List.foldl_cons]
          exact ih _ (chainSum_ne_nil (chainSum_ne_nil hacc))
      exact hfold _ rs (chainSum_ne_nil hr)
    chainStart (tailChain (r :: rs)) hne = chainStart r.fan hr := by
  have hfold : ∀ (acc : List E) (xs : List (StepRecord V E)) (hacc : acc ≠ []),
      ∃ hne, chainStart (xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) acc) hne =
        chainStart acc hacc := by
    intro acc xs hacc
    induction xs generalizing acc with
    | nil => exact ⟨hacc, rfl⟩
    | cons s xs' ih =>
      simp only [List.foldl_cons]
      have h1 : chainSum (chainSum acc s.fan) s.path ≠ [] :=
        chainSum_ne_nil (chainSum_ne_nil hacc)
      obtain ⟨hne, heq⟩ := ih _ h1
      exact ⟨hne, heq.trans ((chainStart_chainSum (chainSum_ne_nil hacc)).trans
        (chainStart_chainSum hacc))⟩
  obtain ⟨hne, heq⟩ := hfold (chainSum r.fan r.path) rs (chainSum_ne_nil hr)
  exact heq.trans (chainStart_chainSum hr)

theorem mem_chainSum_iff {A B : List E} {e : E} :
    e ∈ chainSum A B ↔ e ∈ A ∨ e ∈ B.tail := by
  simp [chainSum]

theorem chainStart_chainOfSteps (e0 : E) (steps : List (StepRecord V E)) :
    chainStart (chainOfSteps e0 steps) (chainOfSteps_ne_nil e0 steps) = e0 := by
  induction steps using List.reverseRecOn with
  | nil => simp [chainOfSteps, chainStart]
  | append_singleton s r ih =>
    have h1 := chainStart_chainSum (C₁ := chainSum (chainOfSteps e0 s) r.fan) (C₂ := r.path)
      (chainSum_ne_nil (chainOfSteps_ne_nil e0 s))
    have h2 := chainStart_chainSum (C₁ := chainOfSteps e0 s) (C₂ := r.fan)
      (chainOfSteps_ne_nil e0 s)
    simpa [chainOfSteps_append_singleton] using h1.trans (h2.trans ih)

theorem tailChain_ne_nil {segs : List (StepRecord V E)} (h : segs ≠ [])
    (hfan : ∀ r ∈ segs, r.fan ≠ []) :
    tailChain segs ≠ [] := by
  cases segs with
  | nil => exact absurd rfl h
  | cons r rs =>
    have hfold : ∀ (acc : List E) (xs : List (StepRecord V E)), acc ≠ [] →
        xs.foldl (fun a s => chainSum (chainSum a s.fan) s.path) acc ≠ [] := by
      intro acc xs hacc
      induction xs generalizing acc with
      | nil => exact hacc
      | cons s xs' ih =>
        simp only [List.foldl_cons]
        exact ih _ (chainSum_ne_nil (chainSum_ne_nil hacc))
    exact hfold _ rs (chainSum_ne_nil (hfan r List.mem_cons_self))

theorem chainEnd_chainOfSteps (e0 : E) (steps : List (StepRecord V E))
    (hneF : ∀ r ∈ steps, r.fan ≠ [])
    (hneP : ∀ r ∈ steps, r.path ≠ [])
    (hlinkFP : ∀ r (hr : r ∈ steps),
      chainEnd r.fan (hneF r hr) = chainStart r.path (hneP r hr))
    (hlinkF : ∀ (i : ℕ) (hi : i < steps.length),
      chainStart steps[i].fan (hneF _ (List.getElem_mem hi)) =
        if i = 0 then e0
        else chainEnd steps[i - 1].path (hneP _ (List.getElem_mem (by omega)))) :
    chainEnd (chainOfSteps e0 steps) (chainOfSteps_ne_nil e0 steps) =
      if h : steps = [] then e0
      else chainEnd (steps.getLast h).path (hneP _ (List.getLast_mem h)) := by
  induction steps using List.reverseRecOn with
  | nil => simp [chainOfSteps, chainEnd]
  | append_singleton s r ih =>
    have hsF : ∀ x ∈ s, x.fan ≠ [] := fun x hx => hneF x (List.mem_append_left _ hx)
    have hsP : ∀ x ∈ s, x.path ≠ [] := fun x hx => hneP x (List.mem_append_left _ hx)
    have hsFP : ∀ x (hx : x ∈ s), chainEnd x.fan (hsF x hx) = chainStart x.path (hsP x hx) :=
      fun x hx => hlinkFP x (List.mem_append_left _ hx)
    have hsLink : ∀ (i : ℕ) (hi : i < s.length),
        chainStart s[i].fan (hsF _ (List.getElem_mem hi)) =
          if i = 0 then e0
          else chainEnd s[i - 1].path (hsP _ (List.getElem_mem (by omega))) := by
      intro i hi
      have h := hlinkF i (by simp; omega)
      have hget : (s ++ [r])[i]'(by simp; omega) = s[i] := List.getElem_append_left hi
      simp only [hget] at h
      split_ifs at h ⊢
      · exact h
      · have hget1 : (s ++ [r])[i - 1]'(by simp; omega) = s[i - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simpa [hget1] using h
    have hprev := ih hsF hsP hsFP hsLink
    have hrF : r.fan ≠ [] := hneF r (by simp)
    have hrP : r.path ≠ [] := hneP r (by simp)
    have hlink_r : chainEnd (chainOfSteps e0 s) (chainOfSteps_ne_nil e0 s) = chainStart r.fan hrF := by
      rw [hprev]
      have h := hlinkF s.length (by simp)
      have hget : (s ++ [r])[s.length]'(by simp) = r := by simp
      simp only [hget] at h
      rw [h]
      by_cases hs : s = []
      · subst hs; simp
      · have hslen : s.length ≠ 0 := by intro h0; exact hs (List.eq_nil_of_length_eq_zero h0)
        simp only [hs, ↓reduceDIte, hslen, ↓reduceIte]
        have hget1 : (s ++ [r])[s.length - 1]'(by simp) = s[s.length - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simp only [hget1, List.getLast_eq_getElem]
    have h1 := chainEnd_chainSum (chainOfSteps_ne_nil e0 s) hrF hlink_r
    have h2 := chainEnd_chainSum (chainSum_ne_nil (chainOfSteps_ne_nil e0 s)) hrP
      (h1.trans (hlinkFP r (by simp)))
    have hne_sr : s ++ [r] ≠ [] := by simp
    simp only [chainOfSteps_append_singleton, hne_sr, ↓reduceDIte, List.getLast_append_singleton]
    exact h2

theorem mem_chainOfSteps_cases [DecidableEq E] (e0 : E) (steps : List (StepRecord V E))
    (hneF : ∀ r ∈ steps, r.fan ≠ [])
    (hneP : ∀ r ∈ steps, r.path ≠ [])
    (hlinkF : ∀ (i : ℕ) (hi : i < steps.length),
      chainStart steps[i].fan (hneF _ (List.getElem_mem hi)) =
        if i = 0 then e0
        else chainEnd steps[i - 1].path (hneP _ (List.getElem_mem (by omega))))
    {e : E} (he : e ∈ chainOfSteps e0 steps) :
    e = (if h : steps = [] then e0
         else chainEnd (steps.getLast h).path (hneP _ (List.getLast_mem h))) ∨
    (∃ i, ∃ hi : i < steps.length, e ∈ steps[i].fan ∨ e ∈ internalEdges steps[i].path) := by
  induction steps using List.reverseRecOn with
  | nil =>
    left; simpa [chainOfSteps] using he
  | append_singleton s r ih =>
    have hsF : ∀ x ∈ s, x.fan ≠ [] := fun x hx => hneF x (List.mem_append_left _ hx)
    have hsP : ∀ x ∈ s, x.path ≠ [] := fun x hx => hneP x (List.mem_append_left _ hx)
    have hsLink : ∀ (i : ℕ) (hi : i < s.length),
        chainStart s[i].fan (hsF _ (List.getElem_mem hi)) =
          if i = 0 then e0
          else chainEnd s[i - 1].path (hsP _ (List.getElem_mem (by omega))) := by
      intro i hi
      have h := hlinkF i (by simp; omega)
      have hget : (s ++ [r])[i]'(by simp; omega) = s[i] := List.getElem_append_left hi
      simp only [hget] at h
      split_ifs at h ⊢
      · exact h
      · have hget1 : (s ++ [r])[i - 1]'(by simp; omega) = s[i - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simpa [hget1] using h
    rw [chainOfSteps_append_singleton, mem_chainSum_iff, mem_chainSum_iff] at he
    have hrF : r.fan ≠ [] := hneF r (by simp)
    have hrP : r.path ≠ [] := hneP r (by simp)
    rcases he with (heS | heF) | heP
    · rcases ih hsF hsP hsLink heS with heEnd | ⟨i, hi, hmem⟩
      · right
        refine ⟨s.length, by simp, Or.inl ?_⟩
        have hget : (s ++ [r])[s.length]'(by simp) = r := by simp
        rw [hget]
        have hlink_r := hlinkF s.length (by simp)
        simp only [hget] at hlink_r
        have he_start : e = chainStart r.fan hrF := by
          rw [heEnd, hlink_r]
          by_cases hs : s = []
          · subst hs; simp
          · have hslen : s.length ≠ 0 := by intro h0; exact hs (List.eq_nil_of_length_eq_zero h0)
            simp only [hs, ↓reduceDIte, hslen, ↓reduceIte]
            have hget1 : (s ++ [r])[s.length - 1]'(by simp) = s[s.length - 1]'(by omega) :=
              List.getElem_append_left (by omega)
            simp only [hget1, List.getLast_eq_getElem]
        rw [he_start]
        exact chainStart_mem hrF
      · right
        refine ⟨i, by simp; omega, ?_⟩
        rwa [List.getElem_append_left hi]
    · right
      refine ⟨s.length, by simp, Or.inl ?_⟩
      simp only [List.getElem_append_right (le_refl s.length), Nat.sub_self, List.getElem_cons_zero]
      exact List.mem_of_mem_tail heF
    · have htne : r.path.tail ≠ [] := List.ne_nil_of_mem heP
      have hdecomp := List.dropLast_append_getLast htne
      rw [← hdecomp, List.mem_append, List.mem_singleton] at heP
      rcases heP with hint | hlast
      · right
        refine ⟨s.length, by simp, Or.inr ?_⟩
        simp only [List.getElem_append_right (le_refl s.length), Nat.sub_self, List.getElem_cons_zero]
        exact List.mem_toFinset.mpr hint
      · left
        have hne_sr : s ++ [r] ≠ [] := by simp
        simp only [hne_sr, ↓reduceDIte, List.getLast_append_singleton]
        rw [hlast]
        have hgl : ∀ (P : List E) (ht : P.tail ≠ []) (hP : P ≠ []),
            P.tail.getLast ht = chainEnd P hP := by
          rintro (_ | ⟨a, _ | ⟨b, rest⟩⟩) ht hP
          · exact absurd rfl hP
          · simp at ht
          · simp [chainEnd]
        exact hgl r.path htne hrP

theorem foldl_markVerts_none [DecidableEq V] (G : EdgeGraph V E) (visV : V → Option ℕ)
    (segs : List (StepRecord V E)) (v : V) :
    segs.foldl (fun acc r => markVerts acc (r.pivot :: fanLeaves G r.pivot r.fan) none) visV v =
      if ∃ r ∈ segs, v ∈ r.pivot :: fanLeaves G r.pivot r.fan then none else visV v := by
  induction segs generalizing visV with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, markVerts_apply]
    by_cases h1 : ∃ s ∈ rs, v ∈ s.pivot :: fanLeaves G s.pivot s.fan
    · have h2 : ∃ s ∈ r :: rs, v ∈ s.pivot :: fanLeaves G s.pivot s.fan := by
        obtain ⟨s, hs, hv⟩ := h1; exact ⟨s, List.mem_cons_of_mem _ hs, hv⟩
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
    · by_cases hr : v ∈ r.pivot :: fanLeaves G r.pivot r.fan
      · have h2 : ∃ s ∈ r :: rs, v ∈ s.pivot :: fanLeaves G s.pivot s.fan :=
          ⟨r, List.mem_cons_self, hr⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_left_iff.mpr fun h => absurd hr h,
          ite_eq_left_iff.mpr fun h => absurd h2 h]
      · have h2 : ¬ ∃ s ∈ r :: rs, v ∈ s.pivot :: fanLeaves G s.pivot s.fan := by
          rintro ⟨s, hs, hv⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hr hv
          · exact h1 ⟨s, hs', hv⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h h1, ite_eq_right_iff.mpr fun h => absurd h hr,
          ite_eq_right_iff.mpr fun h => absurd h h2]

theorem foldl_markEdges_none [DecidableEq E] (visE : E → Option ℕ)
    (segs : List (StepRecord V E)) (e : E) :
    segs.foldl (fun acc r => markEdges acc r.path.tail.dropLast none) visE e =
      if ∃ r ∈ segs, e ∈ internalEdges r.path then none else visE e := by
  induction segs generalizing visE with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons, ih, markEdges_apply]
    have hmem_iff : e ∈ r.path.tail.dropLast ↔ e ∈ internalEdges r.path := by
      simp [internalEdges]
    by_cases h1 : ∃ s ∈ rs, e ∈ internalEdges s.path
    · have h2 : ∃ s ∈ r :: rs, e ∈ internalEdges s.path := by
        obtain ⟨s, hs, he⟩ := h1; exact ⟨s, List.mem_cons_of_mem _ hs, he⟩
      rw [ite_eq_left_iff.mpr fun h => absurd h1 h, ite_eq_left_iff.mpr fun h => absurd h2 h]
    · by_cases hr : e ∈ internalEdges r.path
      · have h2 : ∃ s ∈ r :: rs, e ∈ internalEdges s.path := ⟨r, List.mem_cons_self, hr⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h h1,
          ite_eq_left_iff.mpr fun h => absurd (hmem_iff.mpr hr) h,
          ite_eq_left_iff.mpr fun h => absurd h2 h]
      · have h2 : ¬ ∃ s ∈ r :: rs, e ∈ internalEdges s.path := by
          rintro ⟨s, hs, he⟩
          rcases List.mem_cons.mp hs with rfl | hs'
          · exact hr he
          · exact h1 ⟨s, hs', he⟩
        rw [ite_eq_right_iff.mpr fun h => absurd h h1,
          ite_eq_right_iff.mpr fun h => absurd (hmem_iff.mp h) hr,
          ite_eq_right_iff.mpr fun h => absurd h h2]

end Vizing.MSVA
