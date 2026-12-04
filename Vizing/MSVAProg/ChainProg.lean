module

public import Vizing.MSVA.ChainAlg
public import Vizing.MSVAProg.FanProg
public import Vizing.MSVAProg.TracePathProg

/-!
# Chain WordRAM Programs (`FirstChain` and `NextChain`)

This file implements and verifies the hashmap-free WordRAM programs for **Algorithm 5.1**
(`firstChainProg`) and **Algorithm 5.2** (`nextChainProg`) of [BernshteynD23] in multigraph form
(matching `Vizing.MSVA.firstChain` and `Vizing.MSVA.nextChain`), returning all scratch arrays
(`used`, `cursor`, `inFan`) zeroed and keeping `col` unchanged:

* `isGoodPathProg`: returns `1` iff `hasMore ≠ 0 ∨ endV ≠ x` (`O(1)` time).
* `selectFanPathProg`: traces `fanMaxPath` on `F`, checks `P.length > maxLen ∨ endV ≠ x`, and on
  failure zeroes the tail of `fanBuf` and `pathBuf` and traces `fanMaxPath` on `F.take j`, in
  `O(Δ * maxLen + Δ + 1)` time.
* `firstChainProg` / `firstChainProg_meets`: exact match to `Vizing.MSVA.firstChain` in
  `O(Δ * (Δ + κ + ℓ) + 1)` time.
* `nextChainProg` / `nextChainProg_meets`: exact match to `Vizing.MSVA.nextChain` in
  `O(Δ * (Δ + κ + ℓ) + 1)` time.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

private theorem credits_mul_le_gc_right {c : ℤ} {A : Assn} (hc : 0 ≤ c) :
    $ c * A ≤ A * Assn.gc :=
  (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc) le_rfl).trans (le_of_eq (mul_comm _ _))

/-! ### 1. `isGoodPathProg` -/

/-- Returns `1` iff `hasMore ≠ 0 ∨ endV ≠ x`. -/
wram_def isGoodPathProg (hasMore, endV, x) {
  if hasMore {
    return 1
  } else {
    if endV == x {
      return 0
    } else {
      return 1
    }
  }
}

/-- Specification of `isGoodPathProg`. -/
def isGoodPathSpec (w : ℕ) : Spec (ℕ × ℕ × ℕ) where
  pre := fun (hm, ev, x) args => ⌜args = [hm, ev, x] ∧ 1 < 2 ^ w⌝
  post := fun (hm, ev, x) args r =>
    ⌜args = [hm, ev, x] ∧ r = if hm ≠ 0 ∨ ev ≠ x then 1 else 0⌝

theorem isGoodPathProg_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some isGoodPathProg) :
    MeetsPriv w p f ((isGoodPathSpec w).withCost fun _ _ => 25) := by
  intro isPriv
  sep_enter ⟨hm, ev, x⟩ with hw
  sep_run

theorem isGoodPathProg_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some isGoodPathProg) :
    Meets w p f ((isGoodPathSpec w).withCost fun _ _ => 25) :=
  (isGoodPathProg_meetsPriv hp).meets

/-! ### 2. `selectFanPathProg` -/

/-- Shared fallback selection for `FirstChain` and `NextChain`: traces `fanMaxPath` on `F`,
keeps `(F, P.take maxLen)` if `P.length > maxLen ∨ endV ≠ x`, and otherwise zeroes `pathBuf[0..pLen)`
and `fanBuf[j..fLen)` and traces `fanMaxPath` on `F.take j`. Writes `[outFLen, outPLen, c1, c2]`
into `out4[0..3]` and returns `outPLen`. -/
wram_def selectFanPathProg (traceP zeroP goodP : ℕ)
    (edges, head, next, col, fanBuf, fLen, j, pathBuf, tmp3, out4, x, c1, c2, maxLen) {
  pLen := traceP(edges, head, next, col, fanBuf, fLen, pathBuf, tmp3, x, c1, c2, maxLen)
  endV := mem[tmp3 + 1]
  hasMore := mem[tmp3 + 2]
  good := goodP(hasMore, endV, x)
  if good {
    mem[out4] := fLen
    mem[out4 + 1] := pLen
    mem[out4 + 2] := c1
    mem[out4 + 3] := c2
    return pLen
  } else {
    r := zeroP(pathBuf, 0, pLen)
    r := zeroP(fanBuf, j, fLen)
    pLen2 := traceP(edges, head, next, col, fanBuf, j, pathBuf, tmp3, x, c1, c2, maxLen)
    mem[out4] := j
    mem[out4 + 1] := pLen2
    mem[out4 + 2] := c1
    mem[out4 + 3] := c2
    return pLen2
  }
}

/-- Specification parameter for `selectFanPathProg`. -/
structure SelectFanPathArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  F : List (Fin es.length)
  j : ℕ
  x : Fin n
  c1 : ℕ
  c2 : ℕ
  maxLen : ℕ
  fanCap : ℕ
  pathCap : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ

/-- Cost bound for `selectFanPathProg`: `O(Δ * maxLen + Δ + 1)`. -/
def selectFanPathCost (Δ maxLen : ℕ) : ℕ :=
  2 * traceFanPathCost Δ maxLen Δ + 35 * maxLen + 35 * Δ + 240

/-- Selected `(F_out, P_out)` matching the `if P.length > maxLen ∨ res.2 ≠ x` branch of
`firstChain` / `nextChain`. -/
noncomputable def selectedFanPath (a : SelectFanPathArg) :
    List (Fin a.es.length) × List (Fin a.es.length) :=
  let G := EdgeGraph.ofEdgeList a.es a.hloop
  let res := fanMaxPath G a.κ a.φ a.c1 a.c2 a.x a.F
  if res.1.length > a.maxLen ∨ res.2 ≠ a.x then
    (a.F, res.1.take a.maxLen)
  else
    let F' := a.F.take a.j
    (F', (fanMaxPath G a.κ a.φ a.c1 a.c2 a.x F').1.take a.maxLen)

/-- Specification of `selectFanPathProg`. -/
def selectFanPathSpec (w : ℕ) : Spec SelectFanPathArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (fanP : ℕ) (pathP : ℕ)
      (tmpP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, fanP, a.F.length, a.j, pathP, tmpP, outP,
          a.x.val, a.c1, a.c2, a.maxLen] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        1 ≤ a.j ∧ a.j ≤ a.F.length ∧ a.F.length ≤ a.Δ ∧
        IsHopefulFan G a.κ a.φ a.c1 a.c2 a.x a.F ∧
        IsHopefulFan G a.κ a.φ a.c1 a.c2 a.x (a.F.take a.j) ∧
        (∀ hF : IsFan G a.x a.F, a.c2 ∈ G.miss a.κ (shift a.φ a.F) (fanVEnd G a.x a.F hF)) ∧
        (∀ hF' : IsFan G a.x (a.F.take a.j),
          a.c2 ∈ G.miss a.κ (shift a.φ (a.F.take a.j)) (fanVEnd G a.x (a.F.take a.j) hF')) ∧
        1 ≤ a.maxLen ∧ a.Δ ≤ a.fanCap ∧ a.maxLen ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.fanCap < 2 ^ w ∧ a.pathCap < 2 ^ w ∧ 1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list fanP (finPad a.fanCap a.F) *
      Assn.list pathP (List.replicate a.pathCap 0) *
      (tmpP ↦ a.t0) * ((tmpP + 1) ↦ a.t1) * ((tmpP + 2) ↦ a.t2) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2) * ((outP + 3) ↦ a.o3)
  post := fun a args r =>
    let sel := selectedFanPath a
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (fanP : ℕ) (pathP : ℕ)
      (tmpP : ℕ) (outP : ℕ) (t0' : ℕ) (t1' : ℕ) (t2' : ℕ),
      ⌜args = [eP, headP, nextP, colP, fanP, a.F.length, a.j, pathP, tmpP, outP,
          a.x.val, a.c1, a.c2, a.maxLen] ∧
        r = sel.2.length⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list fanP (finPad a.fanCap sel.1) *
      Assn.list pathP (finPad a.pathCap sel.2) *
      (tmpP ↦ t0') * ((tmpP + 1) ↦ t1') * ((tmpP + 2) ↦ t2') *
      (outP ↦ sel.1.length) * ((outP + 1) ↦ sel.2.length) *
      ((outP + 2) ↦ a.c1) * ((outP + 3) ↦ a.c2)

private theorem selectFanPathProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f traceP zeroP goodP : ℕ}
    (hp : p.procs[f]? = some (selectFanPathProg traceP zeroP goodP))
    (htrace : OMeets (Oracle.priv isPriv) w p traceP
      (((traceFanMaxPathSpec w).withCost fun a _ =>
        traceFanPathCost a.F.length a.maxLen a.Δ).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hgood : OMeets (Oracle.priv isPriv) w p goodP
      (((isGoodPathSpec w).withCost fun _ _ => 25).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, F, j, x, c1, c2, maxLen, fanCap, pathCap,
      t0, t1, t2, o0, o1, o2, o3⟩
    with hinc hcol hdeg hj1 hjF hFΔ hhopF hhopF' hc2F hc2F' hml hFcap hPcap hm_lt hfc_lt hpc_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  obtain ⟨hF, hshF, hc1_Icc, hc2_Icc, _, _⟩ := hhopF
  obtain ⟨hF', hshF', _, _, _, _⟩ := hhopF'
  have hF_cap : F.length ≤ fanCap := le_trans hFΔ hFcap
  sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, F, x, c1, c2, maxLen, fanCap, pathCap, t0, t1, t2⟩
  subst hpLen
  set res := fanMaxPath G κ φ c1 c2 x F
  set P := res.1.take maxLen
  set hm : ℕ := if maxLen < res.1.length then 1 else 0
  sep_step
  sep_step
  sep_step from (hm, endV, x.val)
  have hhm_iff : (hm ≠ 0 ∨ endV ≠ x.val) ↔ (res.1.length > maxLen ∨ res.2 ≠ x) := by
    have h1 : hm ≠ 0 ↔ hm = 1 := by
      dsimp only [hm]; split_ifs <;> simp
    rw [h1]; exact h_4
  by_cases hcond_good : res.1.length > maxLen ∨ res.2 ≠ x
  · have hgood1 : good = 1 := by
      rw [hgood_1]; simp [hhm_iff.mpr hcond_good]
    have hsel_eq : selectedFanPath ⟨n, es, hloop, head, next, Δ, κ, φ, F, j, x, c1, c2, maxLen,
        fanCap, pathCap, t0, t1, t2, o0, o1, o2, o3⟩ = (F, P) := by
      unfold selectedFanPath; dsimp only [res, P, G] at hcond_good ⊢
      simp only [hcond_good, ↓reduceIte]
    sep_step
    · sep_run
      rw [hsel_eq]
      exact credits_mul_le_gc_right (by unfold selectFanPathCost traceFanPathCost; omega)
  · have hgood0 : good = 0 := by
      rw [hgood_1]
      have : ¬ (hm ≠ 0 ∨ endV ≠ x.val) := fun h => hcond_good (hhm_iff.mp h)
      simp [this]
    have hP_cap : P.length ≤ pathCap := le_trans h_2 hPcap
    have hP_len_pad : (finPad pathCap P).length = pathCap := length_finPad hP_cap
    have hF_len_pad : (finPad fanCap F).length = fanCap := length_finPad hF_cap
    have hFj_len : (F.take j).length = j := by simp; omega
    have hsel_eq : selectedFanPath ⟨n, es, hloop, head, next, Δ, κ, φ, F, j, x, c1, c2, maxLen,
        fanCap, pathCap, t0, t1, t2, o0, o1, o2, o3⟩ =
        (F.take j, (fanMaxPath (EdgeGraph.ofEdgeList es hloop) κ φ c1 c2 x (F.take j)).1.take maxLen) := by
      unfold selectedFanPath; dsimp only [res, G] at hcond_good ⊢
      simp only [hcond_good, ↓reduceIte]
    sep_step
    · sep_step from (finPad pathCap P, 0, P.length)
      have hzeroP : zeroSliceList (finPad pathCap P) 0 P.length = List.replicate pathCap 0 :=
        zeroSliceList_finPad_all hP_cap
      sep_step from (finPad fanCap F, j, F.length)
      have hzeroF : zeroSliceList (finPad fanCap F) j F.length = finPad fanCap (F.take j) :=
        zeroSliceList_finPad_take hF_cap hjF
      sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, F.take j, x, c1, c2, maxLen, fanCap, pathCap,
        P.length, endV, hm⟩
      subst hpLen2
      sep_run
      · rw [hsel_eq]
      · rw [hsel_eq]
      · rw [hsel_eq, hFj_len]
        exact credits_mul_le_gc_right (by unfold selectFanPathCost traceFanPathCost; omega)
      · rw [hsel_eq]

theorem selectFanPathProg_meetsPriv {w : ℕ} {p : Program} {f traceP zeroP goodP : ℕ}
    (hp : p.procs[f]? = some (selectFanPathProg traceP zeroP goodP))
    (htrace : MeetsPriv w p traceP ((traceFanMaxPathSpec w).withCost fun a _ =>
      traceFanPathCost a.F.length a.maxLen a.Δ))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hgood : MeetsPriv w p goodP ((isGoodPathSpec w).withCost fun _ _ => 25)) :
    MeetsPriv w p f ((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen) :=
  fun isPriv => selectFanPathProg_omeets isPriv hp (htrace isPriv) (hzero isPriv) (hgood isPriv)

theorem selectFanPathProg_meets {w : ℕ} {p : Program} {f traceP zeroP goodP : ℕ}
    (hp : p.procs[f]? = some (selectFanPathProg traceP zeroP goodP))
    (htrace : Meets w p traceP ((traceFanMaxPathSpec w).withCost fun a _ =>
      traceFanPathCost a.F.length a.maxLen a.Δ))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hgood : Meets w p goodP ((isGoodPathSpec w).withCost fun _ _ => 25)) :
    Meets w p f ((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen) :=
  meets_iff_omeets_none.mpr <|
    selectFanPathProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp htrace)
      (meets_iff_omeets_none.mp hzero) (meets_iff_omeets_none.mp hgood)

/-! ### 3. `firstChainProg` (Algorithm 5.1) -/

/-- **Algorithm 5.1 (`FirstChain`)**: multigraph form using `firstVizingFanProg`, `findColorEdge`,
`nextMissingColor`, and `selectFanPathProg`. Writes `[fLen, pLen, α, β]` into `out4[0..3]`,
stores `F` in `fanBuf` and `P` in `pathBuf`, returns `pLen`, and leaves `col`, `used`, `cursor`,
`inFan` untouched / zeroed. -/
wram_def firstChainProg (firstFanP findEdgeP nextMissP selectP : ℕ)
    (edges, head, next, col, used, cursor, inFan, fanBuf, pathBuf, tmp3, out4,
      kappa, maxDeg, e0, x, ell) {
  fLen := firstFanP(edges, head, next, col, used, cursor, inFan, fanBuf, tmp3,
    kappa, maxDeg, e0, x)
  beta := mem[tmp3 + 1]
  j := mem[tmp3 + 2]
  e1 := findEdgeP(head, next, col, x, beta)
  if e1 == 0 {
    lastIdx := fLen - 1
    eLast := mem[fanBuf + lastIdx]
    mem[pathBuf] := eLast
    mem[out4] := fLen
    mem[out4 + 1] := 1
    mem[out4 + 2] := beta
    mem[out4 + 3] := beta
    return 1
  } else {
    alpha := nextMissP(head, next, col, used, x, kappa, 0, 0)
    maxLen := ell + ell
    pLen := selectP(edges, head, next, col, fanBuf, fLen, j, pathBuf, tmp3, out4,
      x, alpha, beta, maxLen)
    return pLen
  }
}

/-- Specification parameter for `firstChainProg`. -/
structure FirstChainArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  μ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e
  ℓ : ℕ
  fanCap : ℕ
  pathCap : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ

/-- Total cost of `firstChainProg`: `O(Δ * (Δ + κ + ℓ) + 1)`. -/
def firstChainCost (Δ κ ℓ : ℕ) : ℕ :=
  vizingFanCost Δ κ + selectFanPathCost Δ (2 * ℓ) + 130 * Δ + 35 * κ + 260

/-- Specification of `firstChainProg`, matching `Vizing.MSVA.firstChain`. -/
def firstChainSpec (w : ℕ) : Spec FirstChainArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (pathP : ℕ) (tmpP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.ℓ] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        a.φ a.e = none ∧
        1 ≤ a.ℓ ∧ a.Δ ≤ a.fanCap ∧ 2 * a.ℓ ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ a.pathCap < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (List.replicate a.fanCap 0) *
      Assn.list pathP (List.replicate a.pathCap 0) *
      (tmpP ↦ a.t0) * ((tmpP + 1) ↦ a.t1) * ((tmpP + 2) ↦ a.t2) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2) * ((outP + 3) ↦ a.o3)
  post := fun a args r =>
    let out := firstChain (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx a.ℓ
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (pathP : ℕ) (tmpP : ℕ) (outP : ℕ) (t0' : ℕ) (t1' : ℕ) (t2' : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.ℓ] ∧
        r = out.path.length⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (finPad a.fanCap out.fan) *
      Assn.list pathP (finPad a.pathCap out.path) *
      (tmpP ↦ t0') * ((tmpP + 1) ↦ t1') * ((tmpP + 2) ↦ t2') *
      (outP ↦ out.fan.length) * ((outP + 1) ↦ out.path.length) *
      ((outP + 2) ↦ out.alpha) * ((outP + 3) ↦ out.beta)

private theorem nbrEdge_eq_none_of_mem_miss {V E : Type*} [DecidableEq V]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {x : V} {c : ℕ}
    (hc : c ∈ G.miss κ φ x) : nbrEdge G φ x c = none := by
  classical
  unfold nbrEdge
  split_ifs with hex
  · exfalso
    obtain ⟨e', he', hce⟩ := hex
    exact (EdgeGraph.mem_miss.mp hc).2 e'
      (EdgeGraph.mem_incident.mp he').1 (EdgeGraph.mem_incident.mp he').2 hce
  · rfl

private theorem getLastD_eq_getElem_last {α : Type*} {l : List α} (d : α) (hl : l ≠ []) :
    l.getLastD d = l[l.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr hl) Nat.one_pos) := by
  rw [← List.getLast_eq_getElem hl, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl]
  rfl

private theorem card_miss_ge_two_of_uncolored {V E : Type*} [DecidableEq V] [Fintype E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ) (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none) {x : V} (hx : x ∈ G.ends e) :
    2 ≤ (G.miss κ φ x).card := by
  have h1 := G.card_miss_add_deg hφ x
  have h2 := hκ x
  have h3 : 1 ≤ (G.uncoloredIncident φ x).card :=
    Finset.card_pos.mpr ⟨e, EdgeGraph.mem_uncoloredIncident.mpr ⟨he, hx, hnone⟩⟩
  have h4 : 1 ≤ μ := by
    have hm := hμ x (G.otherEnd hx)
    have hpos : 1 ≤ G.mult x (G.otherEnd hx) := by
      unfold EdgeGraph.mult
      refine Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, (EdgeGraph.otherEnd_spec hx).symm⟩⟩
    omega
  omega

/-- Helper lemma: `(S.erase 0).filter (0 < ·) = S` whenever `0 ∉ S`. -/
private theorem miss_filter_gt_zero {V E : Type*} [DecidableEq V]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {x : V} :
    ((G.miss κ φ x).erase 0).filter (0 < ·) = G.miss κ φ x := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨⟨_, hm⟩, _⟩; exact hm
  · intro hm
    have h1 := (EdgeGraph.mem_miss.mp hm).1.1
    exact ⟨⟨by omega, hm⟩, by omega⟩

private theorem miss_erase_filter_gt_zero {V E : Type*} [DecidableEq V]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} {x : V} {α : ℕ} :
    ((G.miss κ φ x).erase α).filter (0 < ·) = (G.miss κ φ x).erase α := by
  ext c
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨h, _⟩; exact h
  · rintro ⟨hne, hm⟩
    have h1 := (EdgeGraph.mem_miss.mp hm).1.1
    exact ⟨⟨hne, hm⟩, by omega⟩

private theorem firstChain_case2_facts {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e0 : Fin es.length} {x : Fin n} {hx0 : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e0}
    {ℓ fanCap pathCap o0 o1 o2 o3 : ℕ}
    (hcol : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hnone : φ e0 = none)
    (hβnx : (firstVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0).color ∉
      (EdgeGraph.ofEdgeList es hloop).miss κ φ x)
    (hall : ∀ α ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ x,
      let G := EdgeGraph.ofEdgeList es hloop
      let fout := firstVizingFan G κ φ e0 hx0
      IsHopefulFan G κ φ α fout.color x fout.fan ∧
      IsHopefulFan G κ φ α fout.color x (fout.fan.take fout.idx) ∧
      (∀ hF1 : IsFan G x fout.fan,
        fout.color ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1)) ∧
      (∀ hF2 : IsFan G x (fout.fan.take fout.idx),
        fout.color ∈ G.miss κ (shift φ (fout.fan.take fout.idx))
          (fanVEnd G x (fout.fan.take fout.idx) hF2))) :
    let G := EdgeGraph.ofEdgeList es hloop
    let fout := firstVizingFan G κ φ e0 hx0
    let out := firstChain G κ φ e0 hx0 ℓ
    ∃ α : ℕ,
      α ∈ G.miss κ φ x ∧
      nextMissVal hloop κ φ x 0 0 = α ∧
      IsHopefulFan G κ φ α fout.color x fout.fan ∧
      IsHopefulFan G κ φ α fout.color x (fout.fan.take fout.idx) ∧
      (∀ hF1 : IsFan G x fout.fan,
        fout.color ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1)) ∧
      (∀ hF2 : IsFan G x (fout.fan.take fout.idx),
        fout.color ∈ G.miss κ (shift φ (fout.fan.take fout.idx))
          (fanVEnd G x (fout.fan.take fout.idx) hF2)) ∧
      selectedFanPath
        ⟨n, es, hloop, head, next, Δ, κ, φ, fout.fan, fout.idx, x, α, fout.color, 2 * ℓ,
          fanCap, pathCap, fout.fan.length, fout.color, fout.idx, o0, o1, o2, o3⟩ =
        (out.fan, out.path) ∧
      out.alpha = α ∧ out.beta = fout.color := by
  set G := EdgeGraph.ofEdgeList es hloop
  set fout := firstVizingFan G κ φ e0 hx0
  have hmiss_card := card_miss_ge_two_of_uncolored hcol hκ hμ
    (by simp [G, EdgeGraph.ofEdgeList]) hnone hx0
  have hmiss_ne : (G.miss κ φ x).Nonempty := Finset.card_pos.mp (by omega)
  set α := (G.miss κ φ x).min' hmiss_ne
  have hαx : α ∈ G.miss κ φ x := Finset.min'_mem _ hmiss_ne
  have hα_val : nextMissVal hloop κ φ x 0 0 = α := by
    unfold nextMissVal
    have heq : (((EdgeGraph.ofEdgeList es hloop).miss κ φ x).erase 0).filter (0 < ·) =
        G.miss κ φ x := miss_filter_gt_zero
    have hne' : ((((EdgeGraph.ofEdgeList es hloop).miss κ φ x).erase 0).filter (0 < ·)).Nonempty := by
      rwa [heq]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne')]
    simp only [heq, α]
  obtain ⟨hhopF, hhopF', hβF_all, hβF'_all⟩ := hall α hαx
  have hβnx' : (firstVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0).color ∉
      (EdgeGraph.ofEdgeList es hloop).miss κ φ x := hβnx
  refine ⟨α, hαx, hα_val, hhopF, hhopF', hβF_all, hβF'_all, ?_, ?_, ?_⟩
  · unfold selectedFanPath firstChain
    dsimp only [G, fout]
    simp only [hβnx', ↓reduceIte]
    split_ifs <;> rfl
  · unfold firstChain; dsimp only [G, fout]
    simp only [hβnx', ↓reduceIte]
    split_ifs <;> rfl
  · unfold firstChain; dsimp only [G, fout]
    simp only [hβnx', ↓reduceIte]
    split_ifs <;> rfl

private theorem firstChainProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f firstFanP findEdgeP nextMissP selectP : ℕ}
    (hp : p.procs[f]? = some (firstChainProg firstFanP findEdgeP nextMissP selectP))
    (hfan : OMeets (Oracle.priv isPriv) w p firstFanP
      (((firstVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20).toOSpec Unit))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit))
    (hmiss : OMeets (Oracle.priv isPriv) w p nextMissP
      (((nextMissingColorSpec w).withCost fun a _ =>
        90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120).toOSpec Unit))
    (hselect : OMeets (Oracle.priv isPriv) w p selectP
      (((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((firstChainSpec w).withCost fun a _ => firstChainCost a.Δ a.κ a.ℓ).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e0, x, hx0, ℓ, fanCap, pathCap,
      t0, t1, t2, o0, o1, o2, o3⟩
    with hinc hcol hdeg hκ hμ hnone hℓ hFcap hPcap hm_lt hκ_lt hfc_lt hpc_lt hw
  dsimp only [Spec.toOSpec, Spec.withCost, firstChainSpec]
  generalize hout_def : firstChain (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 ℓ = out
  set G := EdgeGraph.ofEdgeList es hloop
  set fout := firstVizingFan G κ φ e0 hx0
  have hA1 := lemma_A_1 hcol hκ hμ (by simp [G, EdgeGraph.ofEdgeList]) hnone hx0
  obtain ⟨hF, hj1, _, _, _, hjle, _, hβ_end, hcases⟩ := hA1
  have hβ_Icc : fout.color ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_end).1
  have hβ_pos : 1 ≤ fout.color := (Finset.mem_Icc.mp hβ_Icc).1
  have hFne : fout.fan ≠ [] := hF.1.nonempty
  have hFpos : 1 ≤ fout.fan.length := List.length_pos_iff.mpr hFne
  have hdeg_x : (EdgeGraph.ofEdgeList es hloop).deg x ≤ Δ := hdeg x
  have hfc_lt' : fanCap < 2 ^ w := by omega
  sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, fanCap, t0, t1, t2⟩
  have hFΔ : fout.fan.length ≤ Δ := h_2
  subst hfLen
  sep_step
  sep_step
  sep_step from ⟨n, es, hloop, head, next, κ, φ, x, fout.color⟩
  rcases hcases with ⟨_, hβx, _⟩ | ⟨hjlt, hβnx, hall⟩
  · -- Happy fan case: `fout.color ∈ G.miss κ φ x`, `e1 = 0`
    have hnbr : nbrEdge G φ x fout.color = none := nbrEdge_eq_none_of_mem_miss hβx
    have he1_0 : e1 = 0 := by rw [he1, hnbr]
    have hout_eq : out =
        ⟨fout.fan, [fout.fan.getLastD e0], fout.color, fout.color, fout.steps + 1⟩ := by
      rw [← hout_def]; unfold firstChain; simp [G, fout, hβx]
    have hlast_eq : fout.fan.getLastD e0 = fout.fan[fout.fan.length - 1]'(by omega) :=
      getLastD_eq_getElem_last e0 hFne
    have hpad_len : (finPad fanCap (firstVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0).fan).length =
        fanCap := length_finPad (by omega)
    have hget_last : (finPad fanCap fout.fan)[fout.fan.length - 1]'(by rw [length_finPad (by omega)]; omega) =
        (fout.fan.getLastD e0).val := by
      rw [hlast_eq, finPad_getElem (by omega) (by rw [length_finPad (by omega)]; omega)]
    sep_step
    · sep_step
      subst hlastIdx
      sep_step
      have heLast_eq : eLast = (fout.fan.getLastD e0).val := by rw [heLast, hget_last]
      have hpath_set : (List.replicate pathCap 0).set 0 eLast =
          finPad pathCap [fout.fan.getLastD e0] := by
        rw [heLast_eq, ← finPad_nil pathCap]
        simpa using finPad_set_append (cap := pathCap) (xs := ([] : List (Fin es.length)))
          (e := fout.fan.getLastD e0) (by simp; omega)
      rw [hout_eq]
      sep_run
      dsimp only [List.length_singleton]
      exact credits_mul_le_gc_right (by unfold firstChainCost; omega)
  · -- Non-happy case: `fout.color ∉ G.miss κ φ x`, `e1 ≠ 0`
    obtain ⟨eN, hnbr, _, _, _⟩ := nbrEdge_eq_some_of_not_miss hβ_Icc hβnx
    have he1_pos : e1 = eN.val + 1 := by rw [he1, hnbr]
    obtain ⟨α, hαx, hα_val, hhopF, hhopF', hβF_all, hβF'_all, hsel_eq, hα_out, hβ_out⟩ :=
      firstChain_case2_facts (head := head) (next := next) (Δ := Δ) (ℓ := ℓ)
        (fanCap := fanCap) (pathCap := pathCap) (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3)
        hcol hκ hμ hnone hβnx
        (fun α hα => let ⟨h1, h2, h3, h4, _⟩ := hall α hα; ⟨h1, h2, fun _ => by convert h3, fun _ => by convert h4⟩)
    rw [hout_def] at hsel_eq hα_out hβ_out
    have hF_cap : fout.fan.length ≤ fanCap := le_trans hFΔ hFcap
    sep_step
    · sep_step from ⟨n, es, hloop, head, next, κ, φ, x, 0, 0⟩
      sep_step
      have hmaxLen_eq : ℓ + ℓ = 2 * ℓ := by omega
      have hmaxLen_pos : 1 ≤ 2 * ℓ := by omega
      let aSel : SelectFanPathArg :=
        ⟨n, es, hloop, head, next, Δ, κ, φ, fout.fan, fout.idx, x, α, fout.color, 2 * ℓ,
          fanCap, pathCap, fout.fan.length, fout.color, fout.idx, o0, o1, o2, o3⟩
      sep_step from aSel
      subst hpLen
      have hsel1 : (selectedFanPath aSel).1 = out.fan := congrArg Prod.fst hsel_eq
      have hsel2 : (selectedFanPath aSel).2 = out.path := congrArg Prod.snd hsel_eq
      sep_apply (congrArg (Assn.list fanP) (congrArg (finPad fanCap) hsel1))
      sep_apply (congrArg (Assn.list pathP) (congrArg (finPad pathCap) hsel2))
      sep_apply (congrArg (outP ↦ ·) (congrArg List.length hsel1))
      sep_apply (congrArg ((outP + 1) ↦ ·) (congrArg List.length hsel2))
      sep_apply (congrArg ((outP + 2) ↦ ·) hα_out.symm)
      sep_apply (congrArg ((outP + 3) ↦ ·) hβ_out.symm)
      rw [congrArg List.length hsel2]
      sep_run
      dsimp only [aSel]; unfold firstChainCost; omega

theorem firstChainProg_meetsPriv {w : ℕ} {p : Program}
    {f firstFanP findEdgeP nextMissP selectP : ℕ}
    (hp : p.procs[f]? = some (firstChainProg firstFanP findEdgeP nextMissP selectP))
    (hfan : MeetsPriv w p firstFanP ((firstVizingFanSpec w).withCost fun a _ =>
      vizingFanCost a.Δ a.κ + 20))
    (hfind : MeetsPriv w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : MeetsPriv w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (hselect : MeetsPriv w p selectP ((selectFanPathSpec w).withCost fun a _ =>
      selectFanPathCost a.Δ a.maxLen)) :
    MeetsPriv w p f ((firstChainSpec w).withCost fun a _ => firstChainCost a.Δ a.κ a.ℓ) :=
  fun isPriv => firstChainProg_omeets isPriv hp (hfan isPriv) (hfind isPriv) (hmiss isPriv)
    (hselect isPriv)

theorem firstChainProg_meets {w : ℕ} {p : Program}
    {f firstFanP findEdgeP nextMissP selectP : ℕ}
    (hp : p.procs[f]? = some (firstChainProg firstFanP findEdgeP nextMissP selectP))
    (hfan : Meets w p firstFanP ((firstVizingFanSpec w).withCost fun a _ =>
      vizingFanCost a.Δ a.κ + 20))
    (hfind : Meets w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : Meets w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (hselect : Meets w p selectP ((selectFanPathSpec w).withCost fun a _ =>
      selectFanPathCost a.Δ a.maxLen)) :
    Meets w p f ((firstChainSpec w).withCost fun a _ => firstChainCost a.Δ a.κ a.ℓ) :=
  meets_iff_omeets_none.mpr <|
    firstChainProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfan)
      (meets_iff_omeets_none.mp hfind) (meets_iff_omeets_none.mp hmiss)
      (meets_iff_omeets_none.mp hselect)

/-! ### 4. `nextChainProg` (Algorithm 5.2) -/

/-- **Algorithm 5.2 (`NextChain`)**: multigraph form using `nextVizingFanProg`, `findColorEdge`,
`nextMissingColor`, `traceFanMaxPathProg`, and `selectFanPathProg`. Writes `[fLen, pLen, γ, δ]`
into `out4[0..3]`, stores `F` in `fanBuf` and `P` in `pathBuf`, returns `pLen`, and leaves `col`,
`used`, `cursor`, `inFan` untouched / zeroed. -/
wram_def nextChainProg (nextFanP findEdgeP nextMissP traceP selectP : ℕ)
    (edges, head, next, col, used, cursor, inFan, fanBuf, pathBuf, tmp3, out4,
      kappa, maxDeg, e0, x, ell, alpha, beta) {
  fLen := nextFanP(edges, head, next, col, used, cursor, inFan, fanBuf, tmp3,
    kappa, maxDeg, e0, x, beta)
  delta := mem[tmp3 + 1]
  j := mem[tmp3 + 2]
  e1 := findEdgeP(head, next, col, x, delta)
  if e1 == 0 {
    lastIdx := fLen - 1
    eLast := mem[fanBuf + lastIdx]
    mem[pathBuf] := eLast
    mem[out4] := fLen
    mem[out4 + 1] := 1
    mem[out4 + 2] := delta
    mem[out4 + 3] := delta
    return 1
  } else {
    maxLen := ell + ell
    if delta == beta {
      pLen := traceP(edges, head, next, col, fanBuf, fLen, pathBuf, tmp3,
        x, alpha, beta, maxLen)
      mem[out4] := fLen
      mem[out4 + 1] := pLen
      mem[out4 + 2] := alpha
      mem[out4 + 3] := beta
      return pLen
    } else {
      gamma := nextMissP(head, next, col, used, x, kappa, 0, alpha)
      pLen := selectP(edges, head, next, col, fanBuf, fLen, j, pathBuf, tmp3, out4,
        x, gamma, delta, maxLen)
      return pLen
    }
  }
}

/-- Specification parameter for `nextChainProg`. -/
structure NextChainArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  μ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e
  ℓ : ℕ
  α : ℕ
  β : ℕ
  fanCap : ℕ
  pathCap : ℕ
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ

/-- Total cost of `nextChainProg`: `O(Δ * (Δ + κ + ℓ) + 1)`. -/
def nextChainCost (Δ κ ℓ : ℕ) : ℕ :=
  vizingFanCost Δ κ + selectFanPathCost Δ (2 * ℓ) + 130 * Δ + 35 * κ + 280

/-- Specification of `nextChainProg`, matching `Vizing.MSVA.nextChain`. -/
def nextChainSpec (w : ℕ) : Spec NextChainArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (pathP : ℕ) (tmpP : ℕ) (outP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.ℓ, a.α, a.β] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        a.φ a.e = none ∧
        a.α ∈ G.miss a.κ a.φ a.x ∧
        a.β ∈ G.miss a.κ a.φ (G.otherEnd a.hx) ∧
        1 ≤ a.ℓ ∧ a.Δ ≤ a.fanCap ∧ 2 * a.ℓ ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧ a.pathCap < 2 ^ w ∧
        1 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (List.replicate a.fanCap 0) *
      Assn.list pathP (List.replicate a.pathCap 0) *
      (tmpP ↦ a.t0) * ((tmpP + 1) ↦ a.t1) * ((tmpP + 2) ↦ a.t2) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2) * ((outP + 3) ↦ a.o3)
  post := fun a args r =>
    let out := nextChain (EdgeGraph.ofEdgeList a.es a.hloop) a.κ a.φ a.e a.hx a.ℓ a.α a.β
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (fanP : ℕ) (pathP : ℕ) (tmpP : ℕ) (outP : ℕ) (t0' : ℕ) (t1' : ℕ) (t2' : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
          a.κ, a.Δ, a.e.val, a.x.val, a.ℓ, a.α, a.β] ∧
        r = out.path.length⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next * Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list fanP (finPad a.fanCap out.fan) *
      Assn.list pathP (finPad a.pathCap out.path) *
      (tmpP ↦ t0') * ((tmpP + 1) ↦ t1') * ((tmpP + 2) ↦ t2') *
      (outP ↦ out.fan.length) * ((outP + 1) ↦ out.path.length) *
      ((outP + 2) ↦ out.alpha) * ((outP + 3) ↦ out.beta)

private theorem nextChain_case3_facts {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e0 : Fin es.length} {x : Fin n} {hx0 : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e0}
    {ℓ α β fanCap pathCap o0 o1 o2 o3 : ℕ}
    (hcol : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hnone : φ e0 = none)
    (hδne : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ≠ β)
    (hδnx : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ∉
      (EdgeGraph.ofEdgeList es hloop).miss κ φ x)
    (hall : ∀ γ ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ x |>.erase α,
      let G := EdgeGraph.ofEdgeList es hloop
      let fout := nextVizingFan G κ φ e0 hx0 β
      IsHopefulFan G κ φ γ fout.color x fout.fan ∧
      IsHopefulFan G κ φ γ fout.color x (fout.fan.take fout.idx) ∧
      (∀ hF1 : IsFan G x fout.fan,
        fout.color ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1)) ∧
      (∀ hF2 : IsFan G x (fout.fan.take fout.idx),
        fout.color ∈ G.miss κ (shift φ (fout.fan.take fout.idx))
          (fanVEnd G x (fout.fan.take fout.idx) hF2))) :
    let G := EdgeGraph.ofEdgeList es hloop
    let fout := nextVizingFan G κ φ e0 hx0 β
    let out := nextChain G κ φ e0 hx0 ℓ α β
    ∃ γ : ℕ,
      γ ∈ (G.miss κ φ x).erase α ∧
      nextMissVal hloop κ φ x 0 α = γ ∧
      IsHopefulFan G κ φ γ fout.color x fout.fan ∧
      IsHopefulFan G κ φ γ fout.color x (fout.fan.take fout.idx) ∧
      (∀ hF1 : IsFan G x fout.fan,
        fout.color ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1)) ∧
      (∀ hF2 : IsFan G x (fout.fan.take fout.idx),
        fout.color ∈ G.miss κ (shift φ (fout.fan.take fout.idx))
          (fanVEnd G x (fout.fan.take fout.idx) hF2)) ∧
      selectedFanPath
        ⟨n, es, hloop, head, next, Δ, κ, φ, fout.fan, fout.idx, x, γ, fout.color, 2 * ℓ,
          fanCap, pathCap, fout.fan.length, fout.color, fout.idx, o0, o1, o2, o3⟩ =
        (out.fan, out.path) ∧
      out.alpha = γ ∧ out.beta = fout.color := by
  set G := EdgeGraph.ofEdgeList es hloop
  set fout := nextVizingFan G κ φ e0 hx0 β
  have hmiss_card := card_miss_ge_two_of_uncolored hcol hκ hμ
    (by simp [G, EdgeGraph.ofEdgeList]) hnone hx0
  have herase_ne : ((G.miss κ φ x).erase α).Nonempty := by
    have : ((G.miss κ φ x).erase α).card ≥ (G.miss κ φ x).card - 1 := Finset.pred_card_le_card_erase
    exact Finset.card_pos.mp (by omega)
  set γ := ((G.miss κ φ x).erase α).min' herase_ne
  have hγ_mem : γ ∈ (G.miss κ φ x).erase α := Finset.min'_mem _ herase_ne
  have hγ_val : nextMissVal hloop κ φ x 0 α = γ := by
    unfold nextMissVal
    have heq : (((EdgeGraph.ofEdgeList es hloop).miss κ φ x).erase α).filter (0 < ·) =
        (G.miss κ φ x).erase α := miss_erase_filter_gt_zero
    have hne' : ((((EdgeGraph.ofEdgeList es hloop).miss κ φ x).erase α).filter (0 < ·)).Nonempty := by
      rwa [heq]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hne')]
    simp only [heq, γ]
  obtain ⟨hhopF, hhopF', hδF_all, hδF'_all⟩ := hall γ hγ_mem
  have hδnx' : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ∉
      (EdgeGraph.ofEdgeList es hloop).miss κ φ x := hδnx
  have hδne' : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ≠ β := hδne
  refine ⟨γ, hγ_mem, hγ_val, hhopF, hhopF', hδF_all, hδF'_all, ?_, ?_, ?_⟩
  · unfold selectedFanPath nextChain
    dsimp only [G, fout]
    simp only [hδnx', hδne', ↓reduceIte]
    split_ifs <;> rfl
  · unfold nextChain; dsimp only [G, fout]
    simp only [hδnx', hδne', ↓reduceIte]
    split_ifs <;> rfl
  · unfold nextChain; dsimp only [G, fout]
    simp only [hδnx', hδne', ↓reduceIte]
    split_ifs <;> rfl

private def nextChainCase3Stmt (nextMissP selectP : ℕ) : Stmt :=
  Stmt.call 26 nextMissP [.reg 1, .reg 2, .reg 3, .reg 4, .reg 14, .reg 11, .const 0, .reg 16] ;;
  Stmt.call 25 selectP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 7, .reg 18, .reg 20, .reg 8, .reg 9, .reg 10,
    .reg 14, .reg 26, .reg 19, .reg 24] ;;
  Stmt.ret (.reg 25)

private theorem nextChainProg_case3_ose (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {nextMissP selectP : ℕ} {names : List String}
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e0 : Fin es.length} {x : Fin n} {hx0 : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e0}
    {ℓ α β fanCap pathCap t0' t1' t2' o0 o1 o2 o3 : ℕ}
    {eP headP nextP colP usedP curP inFanP fanP pathP tmpP outP : ℕ}
    {e1 : ℕ} {out : ChainOut (Fin es.length)}
    {c : ℤ}
    (hmiss : OMeets (Oracle.priv isPriv) w p nextMissP
      (((nextMissingColorSpec w).withCost fun a _ =>
        90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120).toOSpec Unit))
    (hselect : OMeets (Oracle.priv isPriv) w p selectP
      (((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen).toOSpec Unit))
    (hinc : GraphInc es head next)
    (hcol : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hdeg : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z ≤ Δ)
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hnone : φ e0 = none)
    (hℓ : 1 ≤ ℓ) (hFcap : Δ ≤ fanCap) (hPcap : 2 * ℓ ≤ pathCap)
    (hm_lt : es.length < 2 ^ w) (hκ_lt : κ + 1 < 2 ^ w) (hfc_lt : fanCap + 1 < 2 ^ w)
    (hpc_lt : pathCap < 2 ^ w) (hw : 1 < 2 ^ w)
    (hout_def : nextChain (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 ℓ α β = out)
    (hj1 : 1 ≤ (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).idx)
    (hjle : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).idx ≤
      (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).fan.length)
    (hFΔ : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).fan.length ≤ Δ)
    (hδne : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ≠ β)
    (hδnx : (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).color ∉
      (EdgeGraph.ofEdgeList es hloop).miss κ φ x)
    (hall : ∀ γ ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ x |>.erase α,
      let G := EdgeGraph.ofEdgeList es hloop
      let fout := nextVizingFan G κ φ e0 hx0 β
      IsHopefulFan G κ φ γ fout.color x fout.fan ∧
      IsHopefulFan G κ φ γ fout.color x (fout.fan.take fout.idx) ∧
      (∀ hF1 : IsFan G x fout.fan,
        fout.color ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1)) ∧
      (∀ hF2 : IsFan G x (fout.fan.take fout.idx),
        fout.color ∈ G.miss κ (shift φ (fout.fan.take fout.idx))
          (fanVEnd G x (fout.fan.take fout.idx) hF2)))
    (hc : (90 * (EdgeGraph.ofEdgeList es hloop).deg x + 35 * κ + 120 : ℕ) +
      selectFanPathCost Δ (2 * ℓ) + 40 ≤ c) :
    let fout := nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
        κ, Δ, e0.val, x.val, ℓ, α, β,
        fout.fan.length, fout.color, fout.idx, e1, 0, 0, ℓ + ℓ, 0, 0]
      () c
      [Assn.list pathP (List.replicate pathCap 0),
       (outP ↦ o0), ((outP + 1) ↦ o1), ((outP + 2) ↦ o2), ((outP + 3) ↦ o3),
       Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       Assn.list fanP (finPad fanCap fout.fan),
       (tmpP ↦ t0'), ((tmpP + 1) ↦ t1'), ((tmpP + 2) ↦ t2'),
       Assn.list headP head, Assn.list nextP next, Assn.list colP (colList φ)]
      (nextChainCase3Stmt nextMissP selectP)
      (fun o _ ds' =>
        ⌜ds' = ()⌝ *
        ⨆ (eP' : ℕ) (headP' : ℕ) (nextP' : ℕ) (colP' : ℕ) (usedP' : ℕ) (curP' : ℕ) (inFanP' : ℕ)
          (fanP' : ℕ) (pathP' : ℕ) (tmpP' : ℕ) (outP' : ℕ) (t0'' : ℕ) (t1'' : ℕ) (t2'' : ℕ),
          ⌜[eP, headP, nextP, colP, usedP, curP, inFanP, fanP, pathP, tmpP, outP,
              κ, Δ, e0.val, x.val, ℓ, α, β] =
            [eP', headP', nextP', colP', usedP', curP', inFanP', fanP', pathP', tmpP', outP',
              κ, Δ, e0.val, x.val, ℓ, α, β] ∧ o.value = out.path.length⌝ *
          Assn.list eP' (edgeCells (toNatEdges es)) *
          Assn.list headP' head * Assn.list nextP' next * Assn.list colP' (colList φ) *
          Assn.list usedP' (List.replicate (κ + 1) 0) *
          Assn.list curP' (List.replicate n 0) *
          Assn.list inFanP' (List.replicate es.length 0) *
          Assn.list fanP' (finPad fanCap out.fan) *
          Assn.list pathP' (finPad pathCap out.path) *
          (tmpP' ↦ t0'') * ((tmpP' + 1) ↦ t1'') * ((tmpP' + 2) ↦ t2'') *
          (outP' ↦ out.fan.length) * ((outP' + 1) ↦ out.path.length) *
          ((outP' + 2) ↦ out.alpha) * ((outP' + 3) ↦ out.beta)) := by
  dsimp only [nextChainCase3Stmt]
  set fout := nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β
  obtain ⟨γ, hγ_mem, hγ_val, hhopF, hhopF', hδF_all, hδF'_all, hsel_eq, hγ_out, hδ_out⟩ :=
    nextChain_case3_facts (head := head) (next := next) (Δ := Δ) (ℓ := ℓ)
      (fanCap := fanCap) (pathCap := pathCap) (o0 := o0) (o1 := o1) (o2 := o2) (o3 := o3)
      hcol hκ hμ hnone hδne hδnx hall
  rw [hout_def] at hsel_eq hγ_out hδ_out
  have hmaxLen_eq : ℓ + ℓ = 2 * ℓ := by omega
  have hmaxLen_pos : 1 ≤ 2 * ℓ := by omega
  have hfc_lt' : fanCap < 2 ^ w := by omega
  sep_step from ⟨n, es, hloop, head, next, κ, φ, x, 0, α⟩
  let aSel : SelectFanPathArg :=
    ⟨n, es, hloop, head, next, Δ, κ, φ, fout.fan, fout.idx, x, γ, fout.color, 2 * ℓ,
      fanCap, pathCap, t0', t1', t2', o0, o1, o2, o3⟩
  have hsel_eq' : selectedFanPath aSel = (out.fan, out.path) := hsel_eq
  sep_step from aSel
  have hsel1 : (selectedFanPath aSel).1 = out.fan := congrArg Prod.fst hsel_eq'
  have hsel2 : (selectedFanPath aSel).2 = out.path := congrArg Prod.snd hsel_eq'
  sep_apply (congrArg (Assn.list fanP) (congrArg (finPad fanCap) hsel1))
  sep_apply (congrArg (Assn.list pathP) (congrArg (finPad pathCap) hsel2))
  sep_apply (congrArg (outP ↦ ·) (congrArg List.length hsel1))
  sep_apply (congrArg ((outP + 1) ↦ ·) (congrArg List.length hsel2))
  sep_apply (congrArg ((outP + 2) ↦ ·) hγ_out.symm)
  sep_apply (congrArg ((outP + 3) ↦ ·) hδ_out.symm)
  subst x_1
  rw [congrArg List.length hsel2]
  sep_run
  dsimp only [aSel]; omega

private theorem nextChainProg_omeets (isPriv : ℕ → Bool) {w : ℕ} {p : Program}
    {f nextFanP findEdgeP nextMissP traceP selectP : ℕ}
    (hp : p.procs[f]? = some (nextChainProg nextFanP findEdgeP nextMissP traceP selectP))
    (hfan : OMeets (Oracle.priv isPriv) w p nextFanP
      (((nextVizingFanSpec w).withCost fun a _ => vizingFanCost a.Δ a.κ + 20).toOSpec Unit))
    (hfind : OMeets (Oracle.priv isPriv) w p findEdgeP
      (((findColorEdgeSpec w).withCost fun a _ =>
        40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25).toOSpec Unit))
    (hmiss : OMeets (Oracle.priv isPriv) w p nextMissP
      (((nextMissingColorSpec w).withCost fun a _ =>
        90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120).toOSpec Unit))
    (htrace : OMeets (Oracle.priv isPriv) w p traceP
      (((traceFanMaxPathSpec w).withCost fun a _ =>
        traceFanPathCost a.F.length a.maxLen a.Δ).toOSpec Unit))
    (hselect : OMeets (Oracle.priv isPriv) w p selectP
      (((selectFanPathSpec w).withCost fun a _ => selectFanPathCost a.Δ a.maxLen).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((nextChainSpec w).withCost fun a _ => nextChainCost a.Δ a.κ a.ℓ).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e0, x, hx0, ℓ, α, β, fanCap, pathCap,
      t0, t1, t2, o0, o1, o2, o3⟩
    with hinc hcol hdeg hκ hμ hnone hαx hβy hℓ hFcap hPcap hm_lt hκ_lt hfc_lt hpc_lt hw
  dsimp only [Spec.toOSpec, Spec.withCost, nextChainSpec]
  generalize hout_def : nextChain (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 ℓ α β = out
  set G := EdgeGraph.ofEdgeList es hloop
  set fout := nextVizingFan G κ φ e0 hx0 β
  have hβ_pos : 1 ≤ β := (EdgeGraph.mem_miss.mp hβy).1.1
  have hA2 := lemma_A_2 hcol hκ hμ (by simp [G, EdgeGraph.ofEdgeList]) hnone hx0 hαx hβy
  obtain ⟨hF, hj1, _, _, _, _, hjle, _, hδ_end, _, hcases⟩ := hA2
  have hδ_Icc : fout.color ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hδ_end).1
  have hδ_pos : 1 ≤ fout.color := (Finset.mem_Icc.mp hδ_Icc).1
  have hFne : fout.fan ≠ [] := hF.1.nonempty
  have hFpos : 1 ≤ fout.fan.length := List.length_pos_iff.mpr hFne
  have hdeg_x : (EdgeGraph.ofEdgeList es hloop).deg x ≤ Δ := hdeg x
  have hfc_lt' : fanCap < 2 ^ w := by omega
  sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, e0, x, hx0, β, fanCap, t0, t1, t2⟩
  have hFΔ : fout.fan.length ≤ Δ := h_2
  have hF_cap : fout.fan.length ≤ fanCap := le_trans hFΔ hFcap
  subst hfLen
  sep_step
  sep_step
  sep_step from ⟨n, es, hloop, head, next, κ, φ, x, fout.color⟩
  rcases hcases with ⟨_, hδx, _⟩ | ⟨_, hδeq, hδnx, hhop, hβF⟩ | ⟨hjlt, hδne, hδnx, hall⟩
  · -- Case 1: `δ ∈ G.miss κ φ x`, `e1 = 0`
    have hnbr : nbrEdge G φ x fout.color = none := nbrEdge_eq_none_of_mem_miss hδx
    have he1_0 : e1 = 0 := by rw [he1, hnbr]
    have hout_eq : out =
        ⟨fout.fan, [fout.fan.getLastD e0], fout.color, fout.color, fout.steps + 1⟩ := by
      rw [← hout_def]; unfold nextChain; simp [G, fout, hδx]
    have hlast_eq : fout.fan.getLastD e0 = fout.fan[fout.fan.length - 1]'(by omega) :=
      getLastD_eq_getElem_last e0 hFne
    have hpad_len : (finPad fanCap (nextVizingFan (EdgeGraph.ofEdgeList es hloop) κ φ e0 hx0 β).fan).length =
        fanCap := length_finPad hF_cap
    have hget_last : (finPad fanCap fout.fan)[fout.fan.length - 1]'(by rw [length_finPad hF_cap]; omega) =
        (fout.fan.getLastD e0).val := by
      rw [hlast_eq, finPad_getElem (by omega) (by rw [length_finPad hF_cap]; omega)]
    sep_step
    · sep_step
      subst hlastIdx
      sep_step
      have heLast_eq : eLast = (fout.fan.getLastD e0).val := by rw [heLast, hget_last]
      have hpath_set : (List.replicate pathCap 0).set 0 eLast =
          finPad pathCap [fout.fan.getLastD e0] := by
        rw [heLast_eq, ← finPad_nil pathCap]
        simpa using finPad_set_append (cap := pathCap) (xs := ([] : List (Fin es.length)))
          (e := fout.fan.getLastD e0) (by simp; omega)
      rw [hout_eq]
      sep_run
      dsimp only [List.length_singleton]
      exact credits_mul_le_gc_right (by unfold nextChainCost; omega)
  · -- Case 2: `δ ∉ G.miss κ φ x` and `δ = β`
    obtain ⟨eN, hnbr, _, _, _⟩ := nbrEdge_eq_some_of_not_miss hδ_Icc hδnx
    have he1_pos : e1 = eN.val + 1 := by rw [he1, hnbr]
    obtain ⟨_, hshF, hα_Icc, hβ_Icc, _, _⟩ := hhop
    have hβF_all : ∀ hF1 : IsFan G x fout.fan,
        β ∈ G.miss κ (shift φ fout.fan) (fanVEnd G x fout.fan hF1) :=
      fun hF1 => by convert hβF
    have hβnx : β ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ x := by rwa [← hδeq]
    have hout_eq : out =
        ⟨fout.fan, (fanMaxPath G κ φ α β x fout.fan).1.take (2 * ℓ), α, β,
          fout.steps + ((fanMaxPath G κ φ α β x fout.fan).1.take (2 * ℓ)).length + 1⟩ := by
      rw [← hout_def]; unfold nextChain; dsimp only [G, fout]
      rw [hδeq]; simp only [hβnx, ↓reduceIte]
    sep_step
    · sep_step
      have hmaxLen_eq : ℓ + ℓ = 2 * ℓ := by omega
      have hmaxLen_pos : 1 ≤ 2 * ℓ := by omega
      sep_step
      · sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, fout.fan, x, α, β, 2 * ℓ,
          fanCap, pathCap, fout.fan.length, fout.color, fout.idx⟩
        subst hpLen
        rw [hout_eq]
        sep_run
        unfold nextChainCost selectFanPathCost traceFanPathCost; omega
      · exfalso; exact hcond_1 (by rw [hdelta, hδeq])
  · -- Case 3: `δ ∉ G.miss κ φ x` and `δ ≠ β`
    obtain ⟨eN, hnbr, _, _, _⟩ := nbrEdge_eq_some_of_not_miss hδ_Icc hδnx
    have he1_pos : e1 = eN.val + 1 := by rw [he1, hnbr]
    sep_step
    · sep_step
      sep_step
      · exfalso; exact hδne (by rw [← hdelta]; exact hcond_1)
      · cases ds; rw [hdelta, hj]
        refine nextChainProg_case3_ose isPriv hmiss hselect hinc hcol hdeg hκ hμ hnone hℓ hFcap
          hPcap hm_lt hκ_lt hfc_lt hpc_lt hw hout_def hj1 hjle hFΔ hδne hδnx
          (fun γ hγ => let ⟨h1, h2, h3, h4, _⟩ := hall γ hγ;
            ⟨h1, h2, fun _ => by convert h3, fun _ => by convert h4⟩)
          ?_
        unfold nextChainCost; omega

theorem nextChainProg_meetsPriv {w : ℕ} {p : Program}
    {f nextFanP findEdgeP nextMissP traceP selectP : ℕ}
    (hp : p.procs[f]? = some (nextChainProg nextFanP findEdgeP nextMissP traceP selectP))
    (hfan : MeetsPriv w p nextFanP ((nextVizingFanSpec w).withCost fun a _ =>
      vizingFanCost a.Δ a.κ + 20))
    (hfind : MeetsPriv w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : MeetsPriv w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (htrace : MeetsPriv w p traceP ((traceFanMaxPathSpec w).withCost fun a _ =>
      traceFanPathCost a.F.length a.maxLen a.Δ))
    (hselect : MeetsPriv w p selectP ((selectFanPathSpec w).withCost fun a _ =>
      selectFanPathCost a.Δ a.maxLen)) :
    MeetsPriv w p f ((nextChainSpec w).withCost fun a _ => nextChainCost a.Δ a.κ a.ℓ) :=
  fun isPriv => nextChainProg_omeets isPriv hp (hfan isPriv) (hfind isPriv) (hmiss isPriv)
    (htrace isPriv) (hselect isPriv)

theorem nextChainProg_meets {w : ℕ} {p : Program}
    {f nextFanP findEdgeP nextMissP traceP selectP : ℕ}
    (hp : p.procs[f]? = some (nextChainProg nextFanP findEdgeP nextMissP traceP selectP))
    (hfan : Meets w p nextFanP ((nextVizingFanSpec w).withCost fun a _ =>
      vizingFanCost a.Δ a.κ + 20))
    (hfind : Meets w p findEdgeP ((findColorEdgeSpec w).withCost fun a _ =>
      40 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 25))
    (hmiss : Meets w p nextMissP ((nextMissingColorSpec w).withCost fun a _ =>
      90 * (EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + 35 * a.κ + 120))
    (htrace : Meets w p traceP ((traceFanMaxPathSpec w).withCost fun a _ =>
      traceFanPathCost a.F.length a.maxLen a.Δ))
    (hselect : Meets w p selectP ((selectFanPathSpec w).withCost fun a _ =>
      selectFanPathCost a.Δ a.maxLen)) :
    Meets w p f ((nextChainSpec w).withCost fun a _ => nextChainCost a.Δ a.κ a.ℓ) :=
  meets_iff_omeets_none.mpr <|
    nextChainProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfan)
      (meets_iff_omeets_none.mp hfind) (meets_iff_omeets_none.mp hmiss)
      (meets_iff_omeets_none.mp htrace) (meets_iff_omeets_none.mp hselect)

end Vizing.MSVAProg
