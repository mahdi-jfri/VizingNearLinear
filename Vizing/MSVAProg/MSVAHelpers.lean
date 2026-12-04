module

public import Vizing.MSVA.MSVA
public import Vizing.MSVAProg.Primitives

/-!
# MSVA Visited-Map, Path-Walk, Intersection-Scan, and Slice-Copy Programs

This file implements and verifies the low-level WordRAM procedures used inside each iteration
and rollback of Algorithm 5.3 (`msvaStep`):

* `markFanVertsProg`: marks or clears `visV` on `pivot :: fanLeaves G pivot F` in `O(|F| + 1)`.
* `markPathIntEdgesProg`: marks or clears `visE` on `P.tail.dropLast` in `O(|P| + 1)`.
* `walkPathVertexProg`: computes `(walkVerts G yK P.tail).getD steps pivot` in `O(steps + 1)`.
* `scanFanVertsProg`, `scanFanEdgesProg`, `scanPathTailProg`, `scanIntersectionProg`: exact
  canonical-order implementation of `Vizing.MSVA.scanIntersection`, returning `0` on `none` and
  `hit.stepIdx + 1` on `some hit`, in `O(|F| + |P| + 1)`.
* `copySliceProg`: copies a length-`len` slice between arrays in `O(len + 1)`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-- Decode a WordRAM visited-array tag (`0 ↦ none`, `j + 1 ↦ some j`). -/
def optOfTag (val : ℕ) : Option ℕ :=
  if val = 0 then none else some (val - 1)

/-- Encode `Option (Intersection V E)` as a WordRAM word (`none ↦ 0`, `some hit ↦ hit.stepIdx + 1`). -/
def hitTag {V E : Type*} : Option (Intersection V E) → ℕ
  | none => 0
  | some hit => hit.stepIdx + 1

/-! ### 1. `markFanVertsProg` -/

/-- Set `visV[pivot] := val` and `visV[otherEnd(e, pivot)] := val` for every `e ∈ fanBuf[0..fLen)`. -/
wram_def markFanVertsProg (otherEndP : ℕ) (edges, visV, fanBuf, fLen, pivot, val) {
  mem[visV + pivot] := val
  for i in 0 .. fLen {
    e := mem[fanBuf + i]
    y := otherEndP(edges, e, pivot)
    mem[visV + y] := val
  }
  return 0
}

structure MarkFanVertsArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  visV : Fin n → Option ℕ
  F : List (Fin es.length)
  cap : ℕ
  pivot : Fin n
  val : ℕ

def markFanVertsSpec (w : ℕ) : Spec MarkFanVertsArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (fanP : ℕ),
      ⌜args = [eP, visVP, fanP, a.F.length, a.pivot.val, a.val] ∧
        a.F.length ≤ a.cap ∧
        (∀ e ∈ a.F, a.pivot ∈ G.ends e) ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list fanP (finPad a.cap a.F)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (fanP : ℕ),
      ⌜args = [eP, visVP, fanP, a.F.length, a.pivot.val, a.val] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList (markVerts a.visV (a.pivot :: fanLeaves G a.pivot a.F) (optOfTag a.val))) *
      Assn.list fanP (finPad a.cap a.F)

private theorem markVerts_take_succ {V : Type*} [DecidableEq V] (visV : V → Option ℕ)
    (vs : List V) (val : Option ℕ) {i : ℕ} (hi : i < vs.length) :
    Function.update (markVerts visV (vs.take i) val) (vs[i]'hi) val =
      markVerts visV (vs.take (i + 1)) val := by
  unfold markVerts
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]

private theorem markFanVertsProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (markFanVertsProg otherEndP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, visV, F, cap, pivot, val⟩ with hcap hFinc hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hpad_len : (finPad cap F).length = cap := length_finPad hcap
  have hv0 : (visVList visV).set pivot.val val =
      visVList (Function.update visV pivot (optOfTag val)) :=
    visVList_set_eq_update visV pivot val
  sep_step
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[eP, visVP, fanP, F.length, pivot.val, val, i, t.1, t.2], (),
      i ≤ F.length,
      65 * (F.length - i) + 10,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list visVP (visVList (markVerts (Function.update visV pivot (optOfTag val))
         ((fanLeaves G pivot F).take i) (optOfTag val))),
       Assn.list fanP (finPad cap F)]⟩) with ⟨eV, yV⟩
  · have hi : i < F.length := hhi
    have he_get : (finPad cap F)[i]'(by omega) = (F[i]'hi).val := finPad_getElem hi (by omega)
    have hpi : pivot ∈ G.ends (F[i]'hi) := hFinc _ (List.getElem_mem hi)
    sep_step
    have he_eq : e = (F[i]'hi).val := by rw [he, he_get]
    sep_step from ⟨n, es, hloop, F[i]'hi, pivot, hpi⟩
    have hleaf_i : (fanLeaves G pivot F)[i]'(by rw [fanLeaves_length]; exact hi) = G.otherEnd hpi := by
      simp [fanLeaves, hpi]
    have hset : (visVList (markVerts (Function.update visV pivot (optOfTag val))
        ((fanLeaves G pivot F).take i) (optOfTag val))).set y val =
        visVList (markVerts (Function.update visV pivot (optOfTag val))
          ((fanLeaves G pivot F).take (i + 1)) (optOfTag val)) := by
      rw [hy, visVList_set_eq_update, ← hleaf_i]
      exact congrArg visVList (markVerts_take_succ _ (fanLeaves G pivot F) (optOfTag val)
        (by rw [fanLeaves_length]; exact hi))
    sep_run
  · sep_run
    rw [List.take_of_length_le (by rw [fanLeaves_length])]
    rfl

theorem markFanVertsProg_meetsPriv {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (markFanVertsProg otherEndP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55) :=
  fun isPriv => markFanVertsProg_omeets isPriv hp (hoth isPriv)

theorem markFanVertsProg_meets {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (markFanVertsProg otherEndP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55) :=
  meets_iff_omeets_none.mpr <|
    markFanVertsProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)

/-! ### 2. `markPathIntEdgesProg` -/

/-- Set `visE[e] := val` for every internal edge `e ∈ pathBuf[1 .. pLen - 2]` (`P.tail.dropLast`). -/
wram_def markPathIntEdgesProg (visE, pathBuf, pLen, val) {
  if 1 < pLen {
    lim := pLen - 1
    for i in 1 .. lim {
      e := mem[pathBuf + i]
      mem[visE + e] := val
    }
  } else {
    skip
  }
  return 0
}

structure MarkPathEdgesArg where
  m : ℕ
  visE : Fin m → Option ℕ
  P : List (Fin m)
  cap : ℕ
  val : ℕ

def markPathIntEdgesSpec (w : ℕ) : Spec MarkPathEdgesArg where
  pre := fun a args =>
    ⨆ (visEP : ℕ) (pathP : ℕ),
      ⌜args = [visEP, pathP, a.P.length, a.val] ∧
        a.P.length ≤ a.cap ∧ 1 < 2 ^ w⌝ *
      Assn.list visEP (visEList a.visE) *
      Assn.list pathP (finPad a.cap a.P)
  post := fun a args r =>
    ⨆ (visEP : ℕ) (pathP : ℕ),
      ⌜args = [visEP, pathP, a.P.length, a.val] ∧ r = 0⌝ *
      Assn.list visEP (visEList (markEdges a.visE a.P.tail.dropLast (optOfTag a.val))) *
      Assn.list pathP (finPad a.cap a.P)

private theorem pathTailDropLast_length {α : Type*} (P : List α) :
    P.tail.dropLast.length = P.length - 2 := by
  cases P with
  | nil => simp
  | cons a t => simp

private theorem pathTailDropLast_getElem {α : Type*} {P : List α} {k : ℕ}
    (hk : k < P.tail.dropLast.length) :
    P.tail.dropLast[k]'hk = P[k + 1]'(by rw [pathTailDropLast_length] at hk; omega) := by
  cases P with
  | nil => simp at hk
  | cons a t =>
    simp only [List.tail_cons, List.getElem_dropLast, List.getElem_cons_succ]

theorem markPathIntEdgesProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markPathIntEdgesProg) :
    MeetsPriv w p f ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50) := by
  intro isPriv
  sep_enter ⟨m, visE, P, cap, val⟩ with hcap hw
  have hpad_len : (finPad cap P).length = cap := length_finPad hcap
  sep_step
  · -- `1 < P.length`
    sep_run
    sep_for (fun i (eV : ℕ) =>
      ⟨[visEP, pathP, P.length, val, P.length - 1, i, eV], (),
        1 ≤ i ∧ i ≤ P.length - 1,
        25 * (P.length - 1 - i) + 10,
        [Assn.list visEP (visEList (markEdges visE (P.tail.dropLast.take (i - 1)) (optOfTag val))),
         Assn.list pathP (finPad cap P)]⟩) with eV
    · have hk : i - 1 < P.tail.dropLast.length := by rw [pathTailDropLast_length]; omega
      have hiP : i < P.length := by omega
      have he_get : (finPad cap P)[i]'(by omega) = (P[i]'hiP).val := finPad_getElem hiP (by omega)
      sep_step
      have he_eq : e = (P[i]'hiP).val := by rw [he, he_get]
      have hidx_eq : P.tail.dropLast[i - 1]'hk = P[i]'hiP := by
        rw [pathTailDropLast_getElem hk]; congr 1; omega
      have hset : (visEList (markEdges visE (P.tail.dropLast.take (i - 1)) (optOfTag val))).set e val =
          visEList (markEdges visE (P.tail.dropLast.take i) (optOfTag val)) := by
        rw [he_eq, visEList_set_eq_update, ← hidx_eq]
        have hstep := markVerts_take_succ visE P.tail.dropLast (optOfTag val) hk
        have hsucc : i - 1 + 1 = i := by omega
        change visEList (Function.update (markVerts visE (P.tail.dropLast.take (i - 1)) (optOfTag val))
          (P.tail.dropLast[i - 1]'hk) (optOfTag val)) =
          visEList (markVerts visE (P.tail.dropLast.take i) (optOfTag val))
        rw [hsucc] at hstep
        exact congrArg visEList hstep
      sep_run
    · sep_run
      rw [List.take_of_length_le (by rw [pathTailDropLast_length]; omega)]
  · -- `¬ (1 < P.length)`, so `P.tail.dropLast = []`
    have hnil : P.tail.dropLast = [] := by
      have : P.tail.dropLast.length = 0 := by rw [pathTailDropLast_length]; omega
      exact List.eq_nil_of_length_eq_zero this
    sep_run
    simp [hnil, markEdges]

theorem markPathIntEdgesProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some markPathIntEdgesProg) :
    Meets w p f ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50) :=
  (markPathIntEdgesProg_meetsPriv hp).meets

/-! ### 3. `walkPathVertexProg` -/

/-- Starting from `y = otherEnd(fanBuf[fLen - 1], pivot)`, walk `steps` edges along
`pathBuf[1 .. steps]` and return the resulting vertex `(walkVerts G y P.tail).getD steps pivot`. -/
wram_def walkPathVertexProg (otherEndP : ℕ) (edges, fanBuf, fLen, pathBuf, pivot, steps) {
  lastIdx := fLen - 1
  eLast := mem[fanBuf + lastIdx]
  curV := otherEndP(edges, eLast, pivot)
  for i in 0 .. steps {
    idx := i + 1
    e := mem[pathBuf + idx]
    curV := otherEndP(edges, e, curV)
  }
  return curV
}

structure WalkPathVertexArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  F : List (Fin es.length)
  P : List (Fin es.length)
  fanCap : ℕ
  pathCap : ℕ
  pivot : Fin n
  steps : ℕ

def walkPathVertexSpec (w : ℕ) : Spec WalkPathVertexArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let y := (fanLeaves G a.pivot a.F).getLastD a.pivot
    ⨆ (eP : ℕ) (fanP : ℕ) (pathP : ℕ),
      ⌜args = [eP, fanP, a.F.length, pathP, a.pivot.val, a.steps] ∧
        1 ≤ a.F.length ∧ a.F.length ≤ a.fanCap ∧
        a.steps + 1 ≤ a.P.length ∧ a.P.length ≤ a.pathCap ∧
        (∀ e ∈ a.F, a.pivot ∈ G.ends e) ∧
        (∀ i (_ : i < a.steps) (hiP : i + 1 < a.P.length),
          (walkVerts G y a.P.tail).getD i a.pivot ∈
            G.ends (a.P[i + 1]'hiP)) ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap a.P)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let y := (fanLeaves G a.pivot a.F).getLastD a.pivot
    ⨆ (eP : ℕ) (fanP : ℕ) (pathP : ℕ),
      ⌜args = [eP, fanP, a.F.length, pathP, a.pivot.val, a.steps] ∧
        r = ((walkVerts G y a.P.tail).getD a.steps a.pivot).val⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap a.P)

private theorem walkVerts_getElem_zero {V E : Type*} [DecidableEq V] (G : EdgeGraph V E)
    (v : V) (es : List E) :
    (walkVerts G v es)[0]'(by rw [walkVerts_length]; omega) = v := by
  cases es <;> simp [walkVerts]

private theorem walkVerts_getElem_succ {V E : Type*} [DecidableEq V] (G : EdgeGraph V E)
    (v : V) (es : List E) {i : ℕ} (hi : i < es.length)
    (hmem : (walkVerts G v es)[i]'(by rw [walkVerts_length]; omega) ∈ G.ends (es[i]'hi)) :
    (walkVerts G v es)[i + 1]'(by rw [walkVerts_length]; omega) = G.otherEnd hmem := by
  induction es generalizing v i with
  | nil => simp at hi
  | cons e t ih =>
    cases i with
    | zero =>
      simp only [walkVerts_getElem_zero, List.getElem_cons_zero] at hmem
      simp only [walkVerts, hmem, ↓reduceDIte, List.getElem_cons_succ, walkVerts_getElem_zero]
    | succ i' =>
      have hi' : i' < t.length := by simp at hi; omega
      have hv_eq : (walkVerts G v (e :: t))[i' + 1]'(by rw [walkVerts_length]; simp; omega) =
          (walkVerts G (if h : v ∈ G.ends e then G.otherEnd h else v) t)[i']'(by
            rw [walkVerts_length]; omega) := by
        simp [walkVerts]
      have hmem' : (walkVerts G (if h : v ∈ G.ends e then G.otherEnd h else v) t)[i']'(by
            rw [walkVerts_length]; omega) ∈ G.ends (t[i']'hi') := by
        simpa [hv_eq] using hmem
      have hrec := ih (if h : v ∈ G.ends e then G.otherEnd h else v) hi' hmem'
      have hstep : (walkVerts G v (e :: t))[i' + 2]'(by rw [walkVerts_length]; simp; omega) =
          (walkVerts G (if h : v ∈ G.ends e then G.otherEnd h else v) t)[i' + 1]'(by
            rw [walkVerts_length]; omega) := by
        simp [walkVerts]
      rw [hstep]
      exact hrec

private theorem fanLeaves_getLastD_eq_otherEnd {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {x : Fin n} {F : List (Fin es.length)} (hFpos : 1 ≤ F.length)
    (hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends (F[F.length - 1]'(by omega))) :
    (fanLeaves (EdgeGraph.ofEdgeList es hloop) x F).getLastD x =
      (EdgeGraph.ofEdgeList es hloop).otherEnd hx := by
  have hne : fanLeaves (EdgeGraph.ofEdgeList es hloop) x F ≠ [] := by
    intro h; have := congrArg List.length h; rw [fanLeaves_length, List.length_nil] at this; omega
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  dsimp only [Option.getD]
  rw [List.getLast_eq_getElem hne]
  simp only [fanLeaves, List.length_map, List.getElem_map, hx, ↓reduceDIte]

private theorem walkPathVertexProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (walkPathVertexProg otherEndP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, F, P, fanCap, pathCap, pivot, steps⟩
    with hFpos hFcap hstepsP hPcap hFinc hwalk_mem hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hFpad : (finPad fanCap F).length = fanCap := length_finPad hFcap
  have hPpad : (finPad pathCap P).length = pathCap := length_finPad hPcap
  have hpi_last : pivot ∈ G.ends (F[F.length - 1]'(by omega)) :=
    hFinc _ (List.getElem_mem (by omega))
  set y := (fanLeaves G pivot F).getLastD pivot
  have hy_eq : y = G.otherEnd hpi_last := fanLeaves_getLastD_eq_otherEnd hFpos hpi_last
  have heLast_get : (finPad fanCap F)[F.length - 1]'(by omega) = (F[F.length - 1]'(by omega)).val :=
    finPad_getElem (by omega) (by omega)
  have hPt_len : P.tail.length = P.length - 1 := List.length_tail
  have hwalk_len : (walkVerts G y P.tail).length = P.length := by
    rw [walkVerts_length, hPt_len]; omega
  sep_step
  subst hlastIdx
  sep_step
  have heLast_eq : eLast = (F[F.length - 1]'(by omega)).val := by rw [heLast, heLast_get]
  sep_step from ⟨n, es, hloop, F[F.length - 1]'(by omega), pivot, hpi_last⟩
  sep_for (fun i (t : ℕ × ℕ) =>
    ⟨[eP, fanP, F.length, pathP, pivot.val, steps, F.length - 1, eLast,
      ((walkVerts G y P.tail).getD i pivot).val, i, t.1, t.2], (),
      i ≤ steps,
      60 * (steps - i) + 10,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list fanP (finPad fanCap F),
       Assn.list pathP (finPad pathCap P)]⟩) with ⟨idxV, eV⟩
  · have hi : i < steps := hhi
    have hi1_P : i + 1 < P.length := by omega
    have hi_Pt : i < P.tail.length := by omega
    have he_get : (finPad pathCap P)[i + 1]'(by omega) = (P[i + 1]'hi1_P).val :=
      finPad_getElem hi1_P (by omega)
    have hmem_i : (walkVerts G y P.tail).getD i pivot ∈ G.ends (P[i + 1]'hi1_P) :=
      hwalk_mem i hi hi1_P
    have hv_getD : (walkVerts G y P.tail).getD i pivot =
        (walkVerts G y P.tail)[i]'(by omega) := List.getD_eq_getElem _ _ (by omega)
    have hPt_get : P.tail[i]'hi_Pt = P[i + 1]'hi1_P := by
      cases P with
      | nil => simp at hi1_P
      | cons _ _ => rfl
    have hmem_i' : (walkVerts G y P.tail)[i]'(by omega) ∈ G.ends (P.tail[i]'hi_Pt) := by
      rw [hPt_get, ← hv_getD]; exact hmem_i
    have hnext_v : (walkVerts G y P.tail).getD (i + 1) pivot = G.otherEnd hmem_i := by
      rw [List.getD_eq_getElem _ _ (by omega)]
      have h1 := walkVerts_getElem_succ G y P.tail hi_Pt hmem_i'
      rw [h1]
      exact EdgeGraph.otherEnd_eq_of_ends_eq hmem_i' (by
        rw [hPt_get, ← hv_getD]; exact (EdgeGraph.otherEnd_spec hmem_i).symm)
    sep_step
    sep_step
    have he_eq : e = (P[i + 1]'hi1_P).val := by rw [he, he_get]
    sep_step from ⟨n, es, hloop, P[i + 1]'hi1_P, (walkVerts G y P.tail).getD i pivot, hmem_i⟩
    rw [hnext_v]; exact h_3
  · sep_run
  · rw [hcurV, ← hy_eq, List.getD_eq_getElem _ _ (by omega : 0 < (walkVerts G y P.tail).length),
      walkVerts_getElem_zero]

theorem walkPathVertexProg_meetsPriv {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (walkPathVertexProg otherEndP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95) :=
  fun isPriv => walkPathVertexProg_omeets isPriv hp (hoth isPriv)

theorem walkPathVertexProg_meets {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (walkPathVertexProg otherEndP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95) :=
  meets_iff_omeets_none.mpr <|
    walkPathVertexProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)

/-! ### 4. Intersection scanning (`scanFanVertsProg`, `scanFanEdgesProg`, `scanPathTailProg`, `scanIntersectionProg`) -/

/-- Phase 1 of `scanIntersection`: returns `hitTag (scanFanVerts visV (u :: fanLeaves G u F))`. -/
wram_def scanFanVertsProg (otherEndP : ℕ) (edges, visV, fanBuf, fLen, u) {
  ans := mem[visV + u]
  i := 0
  if ans {
    return ans
  } else {
    while i < fLen {
      e := mem[fanBuf + i]
      y := otherEndP(edges, e, u)
      v := mem[visV + y]
      if v {
        ans := v
        i := fLen
      } else {
        i := i + 1
      }
    }
    return ans
  }
}

structure ScanFanVertsArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  visV : Fin n → Option ℕ
  F : List (Fin es.length)
  cap : ℕ
  u : Fin n

def scanFanVertsSpec (w : ℕ) : Spec ScanFanVertsArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (fanP : ℕ),
      ⌜args = [eP, visVP, fanP, a.F.length, a.u.val] ∧
        a.F.length ≤ a.cap ∧ (∀ e ∈ a.F, a.u ∈ G.ends e) ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list fanP (finPad a.cap a.F)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (fanP : ℕ),
      ⌜args = [eP, visVP, fanP, a.F.length, a.u.val] ∧
        r = hitTag (scanFanVerts (E := Fin a.es.length) a.visV (a.u :: fanLeaves G a.u a.F))⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list fanP (finPad a.cap a.F)

private theorem scanFanVertsProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanFanVertsProg otherEndP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, visV, F, cap, u⟩ with hcap hFinc hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hpad_len : (finPad cap F).length = cap := length_finPad hcap
  have hu_get : (visVList visV)[u.val]'(by simp [u.isLt]) =
      match visV u with | none => 0 | some j => j + 1 := visVList_getElem visV u.isLt
  sep_step
  sep_step
  cases hvu : visV u with
  | some j =>
    have hans_pos : ans = j + 1 := by rw [hans, hu_get, hvu]
    sep_run
    simp [scanFanVerts, hvu, hitTag, Intersection.stepIdx, hans_pos]
  | none =>
    have hans_0 : ans = 0 := by rw [hans, hu_get, hvu]
    have hscan_u : scanFanVerts (E := Fin es.length) visV (u :: fanLeaves G u F) =
        scanFanVerts (E := Fin es.length) visV (fanLeaves G u F) := by
      simp [scanFanVerts, hvu]
    sep_step
    · sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        let ansV := s.1; let i := s.2.1
        ⟨[eP, visVP, fanP, F.length, u.val, ansV, i, s.2.2.1, s.2.2.2.1, s.2.2.2.2], (),
          i ≤ F.length ∧
          (ansV = 0 → hitTag (scanFanVerts (E := Fin es.length) visV ((fanLeaves G u F).drop i)) =
            hitTag (scanFanVerts (E := Fin es.length) visV (fanLeaves G u F))) ∧
          (ansV ≠ 0 → i = F.length ∧
            ansV = hitTag (scanFanVerts (E := Fin es.length) visV (fanLeaves G u F))),
          80 * (F.length - i) + 15,
          [Assn.list eP (edgeCells (toNatEdges es)),
           Assn.list visVP (visVList visV),
           Assn.list fanP (finPad cap F)]⟩)
        (fun s => F.length - s.2.1)
        from (0, 0, 0, 0, 0) with ⟨ansV, i, eV, yV, vV⟩
      · have hi : i < F.length := hcond_1
        have hans0 : ansV = 0 := by
          by_contra hne; have := (hinv_2 hne).1; omega
        have hmatch := hinv_1 hans0
        have he_get : (finPad cap F)[i]'(by omega) = (F[i]'hi).val := finPad_getElem hi (by omega)
        have hui : u ∈ G.ends (F[i]'hi) := hFinc _ (List.getElem_mem hi)
        have hdrop : (fanLeaves G u F).drop i =
            G.otherEnd hui :: (fanLeaves G u F).drop (i + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [fanLeaves_length]; exact hi)]
          simp [fanLeaves, hui]
        sep_step
        have he_eq : e = (F[i]'hi).val := by rw [he, he_get]
        sep_step from ⟨n, es, hloop, F[i]'hi, u, hui⟩
        have hvy_get : (visVList visV)[(G.otherEnd hui).val]'(by simp) =
            match visV (G.otherEnd hui) with | none => 0 | some j => j + 1 :=
          visVList_getElem visV (G.otherEnd hui).isLt
        sep_step
        cases hvy : visV (G.otherEnd hui) with
        | some j =>
          have hv_pos : v = j + 1 := by
            dsimp only [G] at hvy_get hvy
            simp only [hv, hy, hvy_get, hvy]
          rw [hdrop] at hmatch
          simp only [scanFanVerts, hvy, hitTag, Intersection.stepIdx] at hmatch
          sep_run
          intro _; exact ⟨rfl, by rw [hv_pos]; exact hmatch⟩
        | none =>
          have hv_0 : v = 0 := by
            dsimp only [G] at hvy_get hvy
            simp only [hv, hy, hvy_get, hvy]
          rw [hdrop] at hmatch
          simp only [scanFanVerts, hvy] at hmatch
          sep_run
      · sep_run
        rw [hscan_u]
        by_cases ha0 : ansV = 0
        · rw [ha0, ← hinv_1 ha0, List.drop_of_length_le (by rw [fanLeaves_length]; omega)]
          rfl
        · exact (hinv_2 ha0).2

theorem scanFanVertsProg_meetsPriv {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanFanVertsProg otherEndP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60) :=
  fun isPriv => scanFanVertsProg_omeets isPriv hp (hoth isPriv)

theorem scanFanVertsProg_meets {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanFanVertsProg otherEndP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60) :=
  meets_iff_omeets_none.mpr <|
    scanFanVertsProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)

/-- Phase 2 of `scanIntersection`: returns `hitTag (scanFanEdges visE F)`. -/
wram_def scanFanEdgesProg (visE, fanBuf, fLen) {
  ans := 0
  i := 0
  while i < fLen {
    e := mem[fanBuf + i]
    v := mem[visE + e]
    if v {
      ans := v
      i := fLen
    } else {
      i := i + 1
    }
  }
  return ans
}

structure ScanFanEdgesArg where
  m : ℕ
  visE : Fin m → Option ℕ
  F : List (Fin m)
  cap : ℕ

def scanFanEdgesSpec (w : ℕ) : Spec ScanFanEdgesArg where
  pre := fun a args =>
    ⨆ (visEP : ℕ) (fanP : ℕ),
      ⌜args = [visEP, fanP, a.F.length] ∧ a.F.length ≤ a.cap ∧ 1 < 2 ^ w⌝ *
      Assn.list visEP (visEList a.visE) *
      Assn.list fanP (finPad a.cap a.F)
  post := fun a args r =>
    ⨆ (visEP : ℕ) (fanP : ℕ),
      ⌜args = [visEP, fanP, a.F.length] ∧
        r = hitTag (scanFanEdges (V := Unit) a.visE a.F)⌝ *
      Assn.list visEP (visEList a.visE) *
      Assn.list fanP (finPad a.cap a.F)

theorem scanFanEdgesProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanFanEdgesProg) :
    MeetsPriv w p f ((scanFanEdgesSpec w).withCost fun a _ => 45 * a.F.length + 45) := by
  intro isPriv
  sep_enter ⟨m, visE, F, cap⟩ with hcap hw
  have hpad_len : (finPad cap F).length = cap := length_finPad hcap
  sep_run
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ) =>
    let ansV := s.1; let i := s.2.1
    ⟨[visEP, fanP, F.length, ansV, i, s.2.2.1, s.2.2.2], (),
      i ≤ F.length ∧
      (ansV = 0 → hitTag (scanFanEdges (V := Unit) visE (F.drop i)) =
        hitTag (scanFanEdges (V := Unit) visE F)) ∧
      (ansV ≠ 0 → i = F.length ∧ ansV = hitTag (scanFanEdges (V := Unit) visE F)),
      45 * (F.length - i) + 15,
      [Assn.list visEP (visEList visE), Assn.list fanP (finPad cap F)]⟩)
    (fun s => F.length - s.2.1)
    from (0, 0, 0, 0) with ⟨ansV, i, eV, vV⟩
  · have hi : i < F.length := hcond
    have hans0 : ansV = 0 := by by_contra hne; have := (hinv_2 hne).1; omega
    have hmatch := hinv_1 hans0
    have he_get : (finPad cap F)[i]'(by omega) = (F[i]'hi).val := finPad_getElem hi (by omega)
    have hve_get : (visEList visE)[(F[i]'hi).val]'(by simp) =
        match visE (F[i]'hi) with | none => 0 | some j => j + 1 :=
      visEList_getElem visE (F[i]'hi).isLt
    have hdrop : F.drop i = (F[i]'hi) :: F.drop (i + 1) := List.drop_eq_getElem_cons hi
    sep_step
    have he_eq : e = (F[i]'hi).val := by rw [he, he_get]
    sep_step
    cases hve : visE (F[i]'hi) with
    | some j =>
      have hv_pos : v = j + 1 := by simp only [hv, he_eq, hve_get, hve]
      rw [hdrop] at hmatch
      simp only [scanFanEdges, hve, hitTag, Intersection.stepIdx] at hmatch
      sep_run
      intro _; exact ⟨rfl, by rw [hv_pos]; exact hmatch⟩
    | none =>
      have hv_0 : v = 0 := by simp only [hv, he_eq, hve_get, hve]
      rw [hdrop] at hmatch
      simp only [scanFanEdges, hve] at hmatch
      sep_run
  · sep_run
    by_cases ha0 : ansV = 0
    · rw [ha0, ← hinv_1 ha0, List.drop_of_length_le (by omega)]; rfl
    · exact (hinv_2 ha0).2

theorem scanFanEdgesProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some scanFanEdgesProg) :
    Meets w p f ((scanFanEdgesSpec w).withCost fun a _ => 45 * a.F.length + 45) :=
  (scanFanEdgesProg_meetsPriv hp).meets

/-- Phase 3 of `scanIntersection`: returns `hitTag (scanPathTail G visV visE y P.tail 0)`. -/
wram_def scanPathTailProg (otherEndP : ℕ) (edges, visV, visE, fanBuf, fLen, pathBuf, pLen, u) {
  lastIdx := fLen - 1
  eLast := mem[fanBuf + lastIdx]
  curV := otherEndP(edges, eLast, u)
  ans := 0
  i := 1
  while i < pLen {
    e := mem[pathBuf + i]
    ve := mem[visE + e]
    if ve {
      ans := ve
      i := pLen
    } else {
      curV := otherEndP(edges, e, curV)
      vv := mem[visV + curV]
      if vv {
        ans := vv
        i := pLen
      } else {
        i := i + 1
      }
    }
  }
  return ans
}

structure ScanPathTailArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  visV : Fin n → Option ℕ
  visE : Fin es.length → Option ℕ
  F : List (Fin es.length)
  P : List (Fin es.length)
  fanCap : ℕ
  pathCap : ℕ
  u : Fin n

def scanPathTailSpec (w : ℕ) : Spec ScanPathTailArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let y := (fanLeaves G a.u a.F).getLastD a.u
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (fanP : ℕ) (pathP : ℕ),
      ⌜args = [eP, visVP, visEP, fanP, a.F.length, pathP, a.P.length, a.u.val] ∧
        1 ≤ a.F.length ∧ a.F.length ≤ a.fanCap ∧
        1 ≤ a.P.length ∧ a.P.length ≤ a.pathCap ∧
        (∀ e ∈ a.F, a.u ∈ G.ends e) ∧
        (∀ i (_ : i < a.P.tail.length) (hiP : i + 1 < a.P.length),
          (walkVerts G y a.P.tail).getD i a.u ∈ G.ends (a.P[i + 1]'hiP)) ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap a.P)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let y := (fanLeaves G a.u a.F).getLastD a.u
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (fanP : ℕ) (pathP : ℕ),
      ⌜args = [eP, visVP, visEP, fanP, a.F.length, pathP, a.P.length, a.u.val] ∧
        r = hitTag (scanPathTail G a.visV a.visE y a.P.tail 0)⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap a.P)

private theorem scanPathTail_hitTag_pos_indep {V E : Type*} [DecidableEq V]
    (G : EdgeGraph V E) (visV : V → Option ℕ) (visE : E → Option ℕ)
    (v : V) (es : List E) (p₁ p₂ : ℕ) :
    hitTag (scanPathTail G visV visE v es p₁) = hitTag (scanPathTail G visV visE v es p₂) := by
  induction es generalizing v p₁ p₂ with
  | nil => rfl
  | cons e t ih =>
    simp only [scanPathTail]
    cases visE e with
    | some j => rfl
    | none =>
      cases visV _ with
      | some j => rfl
      | none => exact ih _ (p₁ + 1) (p₂ + 1)

private theorem scanPathTailProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanPathTailProg otherEndP))
    (hoth : OMeets (Oracle.priv isPriv) w p otherEndP
      (((otherEndSpec w).withCost fun _ _ => 30).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, visV, visE, F, P, fanCap, pathCap, u⟩
    with hFpos hFcap hPpos hPcap hFinc hwalk_mem hw
  set G := EdgeGraph.ofEdgeList es hloop
  have hFpad : (finPad fanCap F).length = fanCap := length_finPad hFcap
  have hPpad : (finPad pathCap P).length = pathCap := length_finPad hPcap
  have hui_last : u ∈ G.ends (F[F.length - 1]'(by omega)) :=
    hFinc _ (List.getElem_mem (by omega))
  set y := (fanLeaves G u F).getLastD u
  have hy_eq : y = G.otherEnd hui_last := fanLeaves_getLastD_eq_otherEnd hFpos hui_last
  have heLast_get : (finPad fanCap F)[F.length - 1]'(by omega) = (F[F.length - 1]'(by omega)).val :=
    finPad_getElem (by omega) (by omega)
  have hPt_len : P.tail.length = P.length - 1 := List.length_tail
  have hwalk_len : (walkVerts G y P.tail).length = P.length := by
    rw [walkVerts_length, hPt_len]; omega
  sep_step
  subst hlastIdx
  sep_step
  have heLast_eq : eLast = (F[F.length - 1]'(by omega)).val := by rw [heLast, heLast_get]
  sep_step from ⟨n, es, hloop, F[F.length - 1]'(by omega), u, hui_last⟩
  sep_run
  sep_while (fun (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) =>
    let curV_idx := s.1; let ansV := s.2.1; let i := s.2.2.1
    ⟨[eP, visVP, visEP, fanP, F.length, pathP, P.length, u.val,
      F.length - 1, eLast, ((walkVerts G y P.tail).getD curV_idx u).val, ansV, i,
      s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2], (),
      1 ≤ i ∧ i ≤ P.length ∧ curV_idx ≤ P.length - 1 ∧
      (ansV = 0 → curV_idx = i - 1 ∧
        hitTag (scanPathTail G visV visE ((walkVerts G y P.tail).getD (i - 1) u)
          (P.tail.drop (i - 1)) 0) =
        hitTag (scanPathTail G visV visE y P.tail 0)) ∧
      (ansV ≠ 0 → i = P.length ∧ ansV = hitTag (scanPathTail G visV visE y P.tail 0)),
      110 * (P.length - i) + 15,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list visVP (visVList visV),
       Assn.list visEP (visEList visE),
       Assn.list fanP (finPad fanCap F),
       Assn.list pathP (finPad pathCap P)]⟩)
    (fun s => P.length - s.2.2.1)
    from (0, 0, 1, 0, 0, 0) with ⟨curV_idx, ansV, i, eV, veV, vvV⟩
  · have hi : i < P.length := hcond
    have hans0 : ansV = 0 := by by_contra hne; have := (hinv_4 hne).1; omega
    obtain ⟨hcv_eq, hmatch⟩ := hinv_3 hans0
    subst hcv_eq
    have hi_Pt : i - 1 < P.tail.length := by omega
    have he_get : (finPad pathCap P)[i]'(by omega) = (P[i]'hi).val := finPad_getElem hi (by omega)
    have hPt_get : P.tail[i - 1]'hi_Pt = P[i]'hi := by
      cases P with
      | nil => simp at hi
      | cons _ _ =>
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        rfl
    have hdrop : P.tail.drop (i - 1) = (P[i]'hi) :: P.tail.drop i := by
      rw [List.drop_eq_getElem_cons hi_Pt, hPt_get, show i - 1 + 1 = i by omega]
    have hve_get : (visEList visE)[(P[i]'hi).val]'(by simp) =
        match visE (P[i]'hi) with | none => 0 | some j => j + 1 :=
      visEList_getElem visE (P[i]'hi).isLt
    sep_step
    have he_eq : e = (P[i]'hi).val := by rw [he, he_get]
    sep_step
    cases hve_val : visE (P[i]'hi) with
    | some j =>
      have hve_pos : ve = j + 1 := by simp only [hve, he_eq, hve_get, hve_val]
      rw [hdrop] at hmatch
      simp only [scanPathTail, hve_val, hitTag, Intersection.stepIdx] at hmatch
      sep_run
      intro _; exact ⟨rfl, by rw [hve_pos]; exact hmatch⟩
    | none =>
      have hve_0 : ve = 0 := by simp only [hve, he_eq, hve_get, hve_val]
      have hmem_i : (walkVerts G y P.tail).getD (i - 1) u ∈ G.ends (P[i]'hi) := by
        have := hwalk_mem (i - 1) hi_Pt (by omega)
        simpa [show i - 1 + 1 = i by omega] using this
      have hv_getD : (walkVerts G y P.tail).getD (i - 1) u =
          (walkVerts G y P.tail)[i - 1]'(by omega) := List.getD_eq_getElem _ _ (by omega)
      have hmem_i' : (walkVerts G y P.tail)[i - 1]'(by omega) ∈ G.ends (P.tail[i - 1]'hi_Pt) := by
        rw [hPt_get, ← hv_getD]; exact hmem_i
      have hnext_v : (walkVerts G y P.tail).getD i u = G.otherEnd hmem_i := by
        rw [List.getD_eq_getElem _ _ (by omega)]
        have h1 := walkVerts_getElem_succ G y P.tail hi_Pt hmem_i'
        have h2 : (walkVerts G y P.tail)[i]'(by omega) = G.otherEnd hmem_i' := by
          convert h1 using 2; omega
        rw [h2]
        exact EdgeGraph.otherEnd_eq_of_ends_eq hmem_i' (by
          rw [hPt_get, ← hv_getD]; exact (EdgeGraph.otherEnd_spec hmem_i).symm)
      have hvv_get : (visVList visV)[(G.otherEnd hmem_i).val]'(by simp) =
          match visV (G.otherEnd hmem_i) with | none => 0 | some j => j + 1 :=
        visVList_getElem visV (G.otherEnd hmem_i).isLt
      sep_step
      · sep_step from ⟨n, es, hloop, P[i]'hi, (walkVerts G y P.tail).getD (i - 1) u, hmem_i⟩
        sep_step
        cases hvv_val : visV (G.otherEnd hmem_i) with
        | some j =>
          have hvv_pos : vv = j + 1 := by
            dsimp only [G] at hvv_get hvv_val
            simp only [hvv, hcurV_1, hvv_get, hvv_val]
          rw [hdrop] at hmatch
          simp only [scanPathTail, hve_val, hmem_i, ↓reduceDIte, hvv_val, hitTag, Intersection.stepIdx] at hmatch
          sep_run
          sep_exists (i, vv, P.length, e, ve, vv)
          · rw [hcurV_1, hnext_v]
          · intro _; exact ⟨rfl, by rw [hvv_pos]; exact hmatch⟩
        | none =>
          have hvv_0 : vv = 0 := by
            dsimp only [G] at hvv_get hvv_val
            simp only [hvv, hcurV_1, hvv_get, hvv_val]
          rw [hdrop] at hmatch
          simp only [scanPathTail, hve_val, hmem_i, ↓reduceDIte, hvv_val] at hmatch
          rw [scanPathTail_hitTag_pos_indep G visV visE _ _ 1 0] at hmatch
          sep_run
          sep_exists (i, 0, i + 1, e, ve, vv)
          · rw [hcurV_1, hnext_v]
          · intro _; refine ⟨by omega, ?_⟩; rw [show i + 1 - 1 = i by omega, hnext_v]; exact hmatch
  · sep_run
    by_cases ha0 : ansV = 0
    · obtain ⟨_, hmatch⟩ := hinv_3 ha0
      have hi_eq : i = P.length := by omega
      have hdrop_nil : P.tail.drop (i - 1) = [] := by
        rw [List.drop_eq_nil_iff]; omega
      rw [ha0, ← hmatch, hdrop_nil]; rfl
    · exact (hinv_4 ha0).2
  · rw [hcurV, ← hy_eq, List.getD_eq_getElem _ _ (by omega : 0 < (walkVerts G y P.tail).length),
      walkVerts_getElem_zero]
  · intro _
    refine ⟨rfl, ?_⟩
    rw [List.getD_eq_getElem _ _ (by omega : 0 < (walkVerts G y P.tail).length),
      walkVerts_getElem_zero, List.drop_zero]

theorem scanPathTailProg_meetsPriv {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanPathTailProg otherEndP))
    (hoth : MeetsPriv w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    MeetsPriv w p f ((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110) :=
  fun isPriv => scanPathTailProg_omeets isPriv hp (hoth isPriv)

theorem scanPathTailProg_meets {w : ℕ} {p : Program} {f otherEndP : ℕ}
    (hp : p.procs[f]? = some (scanPathTailProg otherEndP))
    (hoth : Meets w p otherEndP ((otherEndSpec w).withCost fun _ _ => 30)) :
    Meets w p f ((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110) :=
  meets_iff_omeets_none.mpr <|
    scanPathTailProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hoth)

/-- Full canonical-order intersection scan matching `Vizing.MSVA.scanIntersection`.
Returns `0` if disjoint, or `hit.stepIdx + 1` on first intersection. -/
wram_def scanIntersectionProg (scanFV_P scanFE_P scanPT_P : ℕ)
    (edges, visV, visE, fanBuf, fLen, pathBuf, pLen, u) {
  h1 := scanFV_P(edges, visV, fanBuf, fLen, u)
  if h1 {
    return h1
  } else {
    h2 := scanFE_P(visE, fanBuf, fLen)
    if h2 {
      return h2
    } else {
      h3 := scanPT_P(edges, visV, visE, fanBuf, fLen, pathBuf, pLen, u)
      return h3
    }
  }
}

def scanIntersectionCost (fLen pLen : ℕ) : ℕ :=
  125 * fLen + 110 * pLen + 260

def scanIntersectionSpec (w : ℕ) : Spec ScanPathTailArg where
  pre := (scanPathTailSpec w).pre
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (fanP : ℕ) (pathP : ℕ),
      ⌜args = [eP, visVP, visEP, fanP, a.F.length, pathP, a.P.length, a.u.val] ∧
        r = hitTag (scanIntersection G a.visV a.visE a.u a.F a.P)⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (finPad a.pathCap a.P)

private theorem scanIntersectionProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f scanFV_P scanFE_P scanPT_P : ℕ}
    (hp : p.procs[f]? = some (scanIntersectionProg scanFV_P scanFE_P scanPT_P))
    (hFV : OMeets (Oracle.priv isPriv) w p scanFV_P
      (((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60).toOSpec Unit))
    (hFE : OMeets (Oracle.priv isPriv) w p scanFE_P
      (((scanFanEdgesSpec w).withCost fun a _ => 45 * a.F.length + 45).toOSpec Unit))
    (hPT : OMeets (Oracle.priv isPriv) w p scanPT_P
      (((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((scanIntersectionSpec w).withCost fun a _ => scanIntersectionCost a.F.length a.P.length).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, visV, visE, F, P, fanCap, pathCap, u⟩
    with hFpos hFcap hPpos hPcap hFinc hwalk_mem hw
  set G := EdgeGraph.ofEdgeList es hloop
  sep_step from ⟨n, es, hloop, visV, F, fanCap, u⟩
  cases h1c : scanFanVerts (E := Fin es.length) visV (u :: fanLeaves G u F) with
  | some hit =>
    have hh1_pos : h1 = hit.stepIdx + 1 := by rw [hh1, h1c]; rfl
    sep_run
    · unfold scanIntersectionCost; omega
    · simp [scanIntersection, G, h1c, hitTag, hh1_pos]
  | none =>
    have hh1_0 : h1 = 0 := by rw [hh1, h1c]; rfl
    sep_step
    · sep_step from ⟨es.length, visE, F, fanCap⟩
      cases h2c : scanFanEdges (V := Unit) visE F with
      | some hit =>
        have hh2_pos : h2 = hit.stepIdx + 1 := by rw [hh2, h2c]; rfl
        have h2c' : ∃ hit', scanFanEdges (V := Fin n) visE F = some hit' ∧
            hit'.stepIdx = hit.stepIdx := by
          obtain ⟨j, e, rfl, heF, hve⟩ := scanFanEdges_eq_some h2c
          have hgen : ∀ (l : List (Fin es.length)),
              hitTag (scanFanEdges (V := Fin n) visE l) =
              hitTag (scanFanEdges (V := Unit) visE l) := by
            intro l; induction l with
            | nil => rfl
            | cons a t ih =>
              simp only [scanFanEdges]
              cases visE a with
              | some _ => rfl
              | none => exact ih
          have htag := hgen F
          rw [h2c] at htag
          cases h2n : scanFanEdges (V := Fin n) visE F with
          | none => rw [h2n] at htag; simp [hitTag] at htag
          | some hit' =>
            rw [h2n] at htag; simp only [hitTag] at htag
            exact ⟨hit', rfl, by omega⟩
        obtain ⟨hit', h2n, hidx_eq⟩ := h2c'
        sep_run
        · unfold scanIntersectionCost; omega
        · simp [scanIntersection, G, h1c, h2n, hitTag, hh2_pos, hidx_eq]
      | none =>
        have hh2_0 : h2 = 0 := by rw [hh2, h2c]; rfl
        have h2n : scanFanEdges (V := Fin n) visE F = none := by
          rw [scanFanEdges_eq_none_iff]
          exact (scanFanEdges_eq_none_iff visE F).mp h2c
        sep_step
        · sep_step from ⟨n, es, hloop, visV, visE, F, P, fanCap, pathCap, u⟩
          sep_run
          · unfold scanIntersectionCost; omega
          · rw [hh3]; simp [scanIntersection, G, h1c, h2n]

theorem scanIntersectionProg_meetsPriv {w : ℕ} {p : Program}
    {f scanFV_P scanFE_P scanPT_P : ℕ}
    (hp : p.procs[f]? = some (scanIntersectionProg scanFV_P scanFE_P scanPT_P))
    (hFV : MeetsPriv w p scanFV_P ((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60))
    (hFE : MeetsPriv w p scanFE_P ((scanFanEdgesSpec w).withCost fun a _ => 45 * a.F.length + 45))
    (hPT : MeetsPriv w p scanPT_P ((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110)) :
    MeetsPriv w p f ((scanIntersectionSpec w).withCost fun a _ => scanIntersectionCost a.F.length a.P.length) :=
  fun isPriv => scanIntersectionProg_omeets isPriv hp (hFV isPriv) (hFE isPriv) (hPT isPriv)

theorem scanIntersectionProg_meets {w : ℕ} {p : Program}
    {f scanFV_P scanFE_P scanPT_P : ℕ}
    (hp : p.procs[f]? = some (scanIntersectionProg scanFV_P scanFE_P scanPT_P))
    (hFV : Meets w p scanFV_P ((scanFanVertsSpec w).withCost fun a _ => 80 * a.F.length + 60))
    (hFE : Meets w p scanFE_P ((scanFanEdgesSpec w).withCost fun a _ => 45 * a.F.length + 45))
    (hPT : Meets w p scanPT_P ((scanPathTailSpec w).withCost fun a _ => 110 * a.P.length + 110)) :
    Meets w p f ((scanIntersectionSpec w).withCost fun a _ => scanIntersectionCost a.F.length a.P.length) :=
  meets_iff_omeets_none.mpr <|
    scanIntersectionProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hFV)
      (meets_iff_omeets_none.mp hFE) (meets_iff_omeets_none.mp hPT)

/-! ### 5. `copySliceProg` -/

/-- Copy `src[0 .. len - 1]` into `dst[0 .. len - 1]`. -/
wram_def copySliceProg (dst, src, len) {
  for i in 0 .. len {
    v := mem[src + i]
    mem[dst + i] := v
  }
  return 0
}

/-- Result of overwriting the first `len` entries of `dst` with `src.take len`. -/
def copyPrefixList (dst src : List ℕ) (len : ℕ) : List ℕ :=
  List.ofFn fun i : Fin dst.length => if i.val < len then src.getD i.val 0 else dst[i.val]

@[simp, sep_len] theorem length_copyPrefixList (dst src : List ℕ) (len : ℕ) :
    (copyPrefixList dst src len).length = dst.length := by
  simp [copyPrefixList]

theorem copyPrefixList_zero (dst src : List ℕ) :
    copyPrefixList dst src 0 = dst := by
  refine List.ext_getElem (by simp) fun i _ _ => by simp [copyPrefixList]

theorem copyPrefixList_set_succ (dst src : List ℕ) {i : ℕ}
    (hi_src : i < src.length) (_hi_dst : i < dst.length) :
    (copyPrefixList dst src i).set i (src[i]'hi_src) = copyPrefixList dst src (i + 1) := by
  refine List.ext_getElem (by simp) fun j _ hj₂ => ?_
  have hjd : j < dst.length := by simpa using hj₂
  rw [List.getElem_set]
  simp only [copyPrefixList, List.getElem_ofFn]
  by_cases hji : i = j
  · subst hji; simp [List.getElem?_eq_getElem hi_src]
  · simp only [hji, ↓reduceIte]
    by_cases hlt : j < i
    · have hlt' : j < i + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]
    · have hlt' : ¬ j < i + 1 := by omega
      simp only [hlt, hlt', ↓reduceIte]

theorem copyPrefixList_finPad {m : ℕ} {capD capS : ℕ} {xs : List (Fin m)}
    (hD : xs.length ≤ capD) (hS : xs.length ≤ capS) :
    copyPrefixList (List.replicate capD 0) (finPad capS xs) xs.length = finPad capD xs := by
  have hlenS : (finPad capS xs).length = capS := length_finPad hS
  have hlenD : (finPad capD xs).length = capD := length_finPad hD
  refine List.ext_getElem (by simp [hlenD]) fun i hi₁ hi₂ => ?_
  have hic : i < capD := by simpa using hi₁
  simp only [copyPrefixList, List.getElem_ofFn, List.getElem_replicate]
  split_ifs with hlt
  · rw [List.getD_eq_getElem _ _ (by omega), finPad_getElem hlt (by omega),
        finPad_getElem hlt (by omega)]
  · have hge : (List.map Fin.val xs).length ≤ i := by simp; omega
    have h0 : (finPad capD xs)[i]'(by rw [hlenD]; exact hic) = 0 := by
      unfold finPad padZeros
      rw [List.getElem_append_right hge]
      simp
    exact h0.symm

def copySliceSpec (w : ℕ) : Spec (List ℕ × List ℕ × ℕ) where
  pre := fun (dst, src, len) args =>
    ⨆ (dstP : ℕ) (srcP : ℕ),
      ⌜args = [dstP, srcP, len] ∧ len ≤ dst.length ∧ len ≤ src.length ∧ 1 < 2 ^ w⌝ *
      Assn.list dstP dst * Assn.list srcP src
  post := fun (dst, src, len) args r =>
    ⨆ (dstP : ℕ) (srcP : ℕ),
      ⌜args = [dstP, srcP, len] ∧ r = 0⌝ *
      Assn.list dstP (copyPrefixList dst src len) * Assn.list srcP src

theorem copySliceProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copySliceProg) :
    MeetsPriv w p f ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45) := by
  intro isPriv
  sep_enter ⟨dst, src, len⟩ with hD hS hw
  sep_for (fun i (vV : ℕ) =>
    ⟨[dstP, srcP, len, i, vV], (),
      i ≤ len,
      30 * (len - i) + 10,
      [Assn.list dstP (copyPrefixList dst src i), Assn.list srcP src]⟩) with vV
  · sep_run
    exact copyPrefixList_set_succ dst src (by wr_omega) (by wr_omega)
  · sep_run
  · exact (copyPrefixList_zero dst src).symm

theorem copySliceProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some copySliceProg) :
    Meets w p f ((copySliceSpec w).withCost fun a _ => 45 * a.2.2 + 45) :=
  (copySliceProg_meetsPriv hp).meets

end Vizing.MSVAProg
