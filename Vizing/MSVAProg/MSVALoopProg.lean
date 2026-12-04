module

public import WordRAM.Syntax
public import WordRAM.Sep.Tactic
public import Vizing.MSVA.MSVA
public import Vizing.MSVA.MSVAInv
public import Vizing.MSVA.MSVASpec
public import Vizing.MSVAProg.GraphRep
public import Vizing.MSVAProg.FanHelpers
public import Vizing.MSVAProg.TracePathProg
public import Vizing.MSVAProg.ChainProg
public import Vizing.MSVAProg.MSVAHelpers
public import Vizing.MSVAProg.MSVAStackProg
public import Vizing.MSVAProg.MSVARollbackProg
public import Vizing.MSVAProg.MSVAStepProg

/-!
# Cutoff MSVA Loop WordRAM Program (`msvaRunCutoffProg`)

Implements Algorithm 5.3 of [BernshteynD23] / [Dhawan24] (`Vizing.MSVA.msvaRun`) with a fixed
iteration budget `maxIters` and a pre-drawn array `randBuf[0 .. maxIters - 1]` of truncation
lengths `ℓ' ∈ [ℓ, 2ℓ - 1]`.

1. `zeroSmall12Prog`: zeroes the 12 scalar scratch cells (`state5[0..4]`, `tmp3[0..2]`, `out4[0..3]`).
2. `msvaRunCutoffProg`: runs `firstChainProg`, iterates `msvaStepProg` up to `maxIters` times
   (exiting early as soon as `candP.length < 2 * ℓ`), then either augments `col` via
   `msvaAugmentProg` (returning `1`) or rolls back `col` to `φ` via `rollbackAllProg` (returning `0`),
   and zeroes all 12 scalar scratch cells via `zeroSmall12Prog`.

Every scratch buffer (`used`, `cur`, `inFan`, `visV`, `visE`, stack arrays, `candF`, `candP`,
`state5`, `tmp3`, `out4`) is returned completely zeroed in both success and timeout branches,
and the deterministic worst-case running time is `O((maxIters + 1) * Δ * (Δ + κ + ℓ))`.
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

/-! ### 0. Exact correspondence lemmas for `Vizing.MSVA.msvaLoop` and `msvaRun` -/

/-- Whether an `MSVARunResult` terminated with a happy chain (`.done`). -/
def msvaResultIsDone {V E : Type*} : MSVARunResult V E → Bool
  | .done _ _ _ => true
  | _ => false

theorem msvaLoop_isDone_deltasAcc {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ ℓ : ℕ) (st : MSVAState V E) (ls : List ℕ) (ds : List ℤ) :
    msvaResultIsDone (msvaLoop G κ ℓ st ls ds) = msvaResultIsDone (msvaLoop G κ ℓ st ls []) := by
  induction ls generalizing st ds with
  | nil => rfl
  | cons ℓ' rest ih =>
    simp only [msvaLoop]
    cases msvaStep G κ ℓ st ℓ' with
    | done C sc => rfl
    | cont st' d hit =>
      rw [ih st' (d :: ds), ih st' [d]]
    | fail sc => rfl

theorem msvaLoop_isDone_nil {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ ℓ : ℕ) (st : MSVAState V E) :
    msvaResultIsDone (msvaLoop G κ ℓ st [] []) = false := rfl

theorem msvaLoop_isDone_cons_lt {V E : Type*} [DecidableEq V] [DecidableEq E]
    (G : EdgeGraph V E) (κ ℓ ℓ' : ℕ) (st : MSVAState V E) (rest : List ℕ)
    (hlt : st.candP.length < 2 * ℓ) :
    msvaResultIsDone (msvaLoop G κ ℓ st (ℓ' :: rest) []) = true := by
  simp only [msvaLoop, msvaStep, hlt, ↓reduceIte, msvaResultIsDone]

theorem msvaLoop_isDone_cons_cont {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ ℓ ℓ' : ℕ} {st st' : MSVAState V E} {d : ℤ}
    {hit : Option (Intersection V E)} (rest : List ℕ)
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' d hit) :
    msvaResultIsDone (msvaLoop G κ ℓ st (ℓ' :: rest) []) =
      msvaResultIsDone (msvaLoop G κ ℓ st' rest []) := by
  simp only [msvaLoop, hstep]
  exact msvaLoop_isDone_deltasAcc G κ ℓ st' rest [d]

/-- Under the MSVA hypotheses, `msvaRun` never returns `.fail`, so `msvaResultIsDone = false` holds
iff `msvaRun` returns `.running`. -/
theorem msvaRun_not_isDone_iff_running {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ}
    (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) {ℓ : ℕ} (hℓ : 3 ≤ ℓ)
    {ls : List ℕ} (hls : ∀ v ∈ ls, ℓ ≤ v ∧ v < 2 * ℓ) :
    msvaResultIsDone (msvaRun G κ φ e x hx ℓ ls) = false ↔
      ∃ st ds, msvaRun G κ φ e x hx ℓ ls = .running st ds := by
  have hloop_ne_fail : ∀ (st : MSVAState V E) (xs : List ℕ) (dsAcc : List ℤ),
      MSVAInv G κ φ e x ℓ st →
      (∀ v ∈ xs, ℓ ≤ v ∧ v < 2 * ℓ) →
      ∀ ds sc, msvaLoop G κ ℓ st xs dsAcc ≠ .fail ds sc := by
    intro st xs
    induction xs generalizing st with
    | nil => intro dsAcc _ _ ds sc h; simp [msvaLoop] at h
    | cons ℓ' rest ih =>
      intro dsAcc hinv hxs ds sc h
      obtain ⟨hℓ'1, hℓ'2⟩ := hxs ℓ' List.mem_cons_self
      simp only [msvaLoop] at h
      cases hst : msvaStep G κ ℓ st ℓ' with
      | done C sc' => rw [hst] at h; cases h
      | fail sc' => exact lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2 sc' hst
      | cont st' d hit =>
        rw [hst] at h
        have hinv' := lemma_5_6_step hκ hμ hinv hℓ hℓ'1 hℓ'2 hst
        exact ih st' (d :: dsAcc) hinv' (fun v hv => hxs v (List.mem_cons_of_mem _ hv)) ds sc h
  have hne_fail := hloop_ne_fail (msvaInit G κ φ e x hx ℓ) ls []
    (lemma_5_6_init hφ hκ hμ he hnone hx (by omega)) hls
  constructor
  · intro hfalse
    cases hrun : msvaRun G κ φ e x hx ℓ ls with
    | done C ds sc => rw [hrun] at hfalse; simp [msvaResultIsDone] at hfalse
    | running st ds => exact ⟨st, ds, rfl⟩
    | fail ds sc => exact absurd hrun (hne_fail ds sc)
  · rintro ⟨st, ds, hrun⟩
    rw [hrun]; rfl

/-- Under `MSVAInv` and `¬ st.candP.length < 2 * ℓ`, `msvaStep` always continues with a state `st'`
whose stack length grows by at most `1`. -/
theorem msvaStep_cont_of_not_lt {V E : Type*} [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ}
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) (hnotlt : ¬ st.candP.length < 2 * ℓ)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) :
    ∃ st' d hit, msvaStep G κ ℓ st ℓ' = .cont st' d hit ∧
      st'.steps.length ≤ st.steps.length + 1 := by
  have hne_fail := lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2
  obtain ⟨hu, _⟩ := lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hnotlt
  unfold msvaStep at hne_fail ⊢
  rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt] at hne_fail ⊢
  dsimp only at hne_fail ⊢
  rw [dite_eq_left_of_eq_true (eq_true hu)] at hne_fail ⊢
  set k := st.steps.length
  set Pk := st.candP.take ℓ'
  set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
  set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
  set ψ_next := shift st.psi (chainSum st.candF Pk)
  set visV_next := markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some k)
  set visE_next := markEdges st.visE Pk.tail.dropLast (some k)
  set yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
  set u := (walkVerts G yK Pk.tail).getD (ℓ' - 2) st.candPivot
  set uv := Pk.getLastD st.startEdge
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  cases hscan : scanIntersection G visV_next visE_next u out.fan out.path with
  | some hit =>
    rw [hscan] at hne_fail
    dsimp only at hne_fail ⊢
    by_cases hj : hit.stepIdx < (st.steps ++ [StepRecord.mk st.candF st.candPivot Pk st.candP ℓ' st.candAlpha st.candBeta]).length
    · rw [dite_eq_left_of_eq_true (eq_true hj)]
      exact ⟨_, _, _, rfl, by simp; omega⟩
    · rw [dite_eq_right_iff.mpr fun h => absurd h hj] at hne_fail
      exact absurd rfl (hne_fail _)
  | none =>
    rw [hscan] at hne_fail
    dsimp only at hne_fail ⊢
    set yTilde := (fanLeaves G u out.fan).getLastD u
    set vEndP := (walkVerts G yTilde out.path.tail).getLastD yTilde
    by_cases hbad : 2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧ vEndP = u
    · rw [ite_eq_left_iff.mpr fun h => absurd hbad h] at hne_fail
      exact absurd rfl (hne_fail _)
    · rw [ite_eq_right_iff.mpr fun h => absurd h hbad]
      exact ⟨_, _, _, rfl, by simp [k]⟩

/-! ### 1. `zeroSmall12Prog` (zero `state5`, `tmp3`, `out4`) -/

/-- Zero the 12 scalar scratch cells (`state5[0..4]`, `tmp3[0..2]`, `out4[0..3]`). -/
wram_def zeroSmall12Prog (s5, t3, o4) {
  mem[s5] := 0
  mem[s5 + 1] := 0
  mem[s5 + 2] := 0
  mem[s5 + 3] := 0
  mem[s5 + 4] := 0
  mem[t3] := 0
  mem[t3 + 1] := 0
  mem[t3 + 2] := 0
  mem[o4] := 0
  mem[o4 + 1] := 0
  mem[o4 + 2] := 0
  mem[o4 + 3] := 0
  return 0
}

def zeroSmall12Spec (w : ℕ) : Spec Unit where
  pre := fun _ args =>
    ⨆ (s5P : ℕ) (t3P : ℕ) (o4P : ℕ)
      (s0 : ℕ) (s1 : ℕ) (s2 : ℕ) (s3 : ℕ) (s4 : ℕ)
      (t0 : ℕ) (t1 : ℕ) (t2 : ℕ) (o0 : ℕ) (o1 : ℕ) (o2 : ℕ) (o3 : ℕ),
      ⌜args = [s5P, t3P, o4P] ∧ 4 < 2 ^ w⌝ *
      (s5P ↦ s0) * ((s5P + 1) ↦ s1) * ((s5P + 2) ↦ s2) * ((s5P + 3) ↦ s3) * ((s5P + 4) ↦ s4) *
      (t3P ↦ t0) * ((t3P + 1) ↦ t1) * ((t3P + 2) ↦ t2) *
      (o4P ↦ o0) * ((o4P + 1) ↦ o1) * ((o4P + 2) ↦ o2) * ((o4P + 3) ↦ o3)
  post := fun _ args r =>
    ⨆ (s5P : ℕ) (t3P : ℕ) (o4P : ℕ),
      ⌜args = [s5P, t3P, o4P] ∧ r = 0⌝ *
      (s5P ↦ 0) * ((s5P + 1) ↦ 0) * ((s5P + 2) ↦ 0) * ((s5P + 3) ↦ 0) * ((s5P + 4) ↦ 0) *
      (t3P ↦ 0) * ((t3P + 1) ↦ 0) * ((t3P + 2) ↦ 0) *
      (o4P ↦ 0) * ((o4P + 1) ↦ 0) * ((o4P + 2) ↦ 0) * ((o4P + 3) ↦ 0)

theorem zeroSmall12Prog_meetsPriv {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zeroSmall12Prog) :
    MeetsPriv w p f ((zeroSmall12Spec w).withCost fun _ _ => 80) := by
  intro isPriv
  sep_enter u with hw
  sep_run

theorem zeroSmall12Prog_meets {w : ℕ} {p : Program} {f : ℕ}
    (hp : p.procs[f]? = some zeroSmall12Prog) :
    Meets w p f ((zeroSmall12Spec w).withCost fun _ _ => 80) :=
  (zeroSmall12Prog_meetsPriv hp).meets

/-! ### 2. `msvaRunCutoffProg` -/

/-- Run Algorithm 5.3 (`MSVA`) on `(e, x)` with fixed iteration budget `maxIters` and
pre-drawn truncation lengths `randBuf[0 .. maxIters - 1]`. Returns `1` on augmentation (extending
`col` to color `e`) and `0` on timeout (restoring `col` to `φ`), returning all scratch zeroed. -/
wram_def msvaRunCutoffProg (firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P : ℕ)
    (edges, head, next, col, used, cur, inFan, visV, visE, stkMeta, stkFan, stkPath,
      fanCap, pathCap, candF, candP, state5, tmp3, out4, kappa, delta, e, x, ell,
      randBuf, maxIters) {
  z := firstChainP(edges, head, next, col, used, cur, inFan, candF, candP,
                   tmp3, out4, kappa, delta, e, x, ell)
  fLen := mem[out4]
  pLen := mem[out4 + 1]
  alpha := mem[out4 + 2]
  beta := mem[out4 + 3]
  mem[state5] := fLen
  mem[state5 + 1] := pLen
  mem[state5 + 2] := x
  mem[state5 + 3] := alpha
  mem[state5 + 4] := beta
  top := 0
  i := 0
  done := 0
  lim := ell + ell
  while i < maxIters {
    curPLen := mem[state5 + 1]
    if curPLen < lim {
      done := 1
      i := maxIters
    } else {
      ellP := mem[randBuf + i]
      top := msvaStepP(edges, head, next, col, used, cur, inFan, visV, visE,
                       stkMeta, stkFan, stkPath, fanCap, pathCap, top,
                       candF, candP, state5, tmp3, out4, kappa, delta, ell, ellP)
      i := i + 1
    }
  }
  if done {
    fLen2 := mem[state5]
    pLen2 := mem[state5 + 1]
    z := augmentP(edges, head, next, col, used, visV, visE, stkMeta, stkFan, stkPath,
                  fanCap, pathCap, top, candF, fLen2, candP, pLen2, kappa)
    z := zero12P(state5, tmp3, out4)
    return 1
  } else {
    fLen2 := mem[state5]
    pLen2 := mem[state5 + 1]
    z := zeroP(candF, 0, fLen2)
    z := zeroP(candP, 0, pLen2)
    z := rollbackAllP(edges, col, visV, visE, stkMeta, stkFan, stkPath,
                      fanCap, pathCap, top)
    z := zero12P(state5, tmp3, out4)
    return 0
  }
}

structure MSVARunCutoffArg where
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
  maxCap : ℕ
  ls : List ℕ

/-- Per-iteration budget of the `while` loop in `msvaRunCutoffProg`. -/
def msvaIterStepCost (Δ κ ℓ fanCap pathCap : ℕ) : ℕ :=
  msvaStepAmortCost Δ κ ℓ fanCap pathCap + 100

/-- Post-loop base budget (covers both augmentation and timeout rollback, plus `zeroSmall12Prog`). -/
def msvaPostBaseCost (Δ κ fanCap pathCap : ℕ) : ℕ :=
  msvaAugmentBaseCost Δ κ fanCap pathCap + 35 * fanCap + 35 * pathCap + 350

/-- Total deterministic worst-case cost of `msvaRunCutoffProg`:
`O((maxIters + 1) * Δ * (Δ + κ + ℓ))`. -/
def msvaRunCutoffCost (Δ κ ℓ fanCap pathCap maxIters : ℕ) : ℕ :=
  firstChainCost Δ κ ℓ + maxIters * msvaIterStepCost Δ κ ℓ fanCap pathCap +
    msvaPostBaseCost Δ κ fanCap pathCap + 200

def msvaRunCutoffSpec (w : ℕ) : Spec MSVARunCutoffArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.e.val, a.x.val, a.ℓ,
          randBufP, a.ls.length] ∧
        GraphInc a.es a.head a.next ∧
        G.IsPartialColoring a.κ a.φ ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        a.φ a.e = none ∧
        3 ≤ a.ℓ ∧ (∀ v ∈ a.ls, a.ℓ ≤ v ∧ v < 2 * a.ℓ) ∧
        a.ls.length ≤ a.maxCap ∧
        1 ≤ a.fanCap ∧ a.Δ ≤ a.fanCap ∧ 2 * a.ℓ ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧
        a.pathCap < 2 ^ w ∧ a.maxCap < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList a.φ) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap
        ([] : List (StepRecord (Fin a.n) (Fin a.es.length))) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
      (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
      (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) *
      Assn.list randBufP a.ls
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ) (randBufP : ℕ)
      (φ' : Fin a.es.length → Option ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.e.val, a.x.val, a.ℓ,
          randBufP, a.ls.length] ∧
        r = (if msvaResultIsDone (msvaRun G a.κ a.φ a.e a.x a.hx a.ℓ a.ls) then 1 else 0) ∧
        (r = 1 →
          G.IsPartialColoring a.κ φ' ∧
          G.ExtendsToEdge a.κ a.φ φ' a.e ∧
          G.uncolored φ' = (G.uncolored a.φ).erase a.e ∧
          (G.uncolored φ').card + 1 = (G.uncolored a.φ).card) ∧
        (r = 0 → φ' = a.φ)⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList φ') *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap
        ([] : List (StepRecord (Fin a.n) (Fin a.es.length))) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (state5P ↦ 0) * ((state5P + 1) ↦ 0) * ((state5P + 2) ↦ 0) * ((state5P + 3) ↦ 0) * ((state5P + 4) ↦ 0) *
      (tmp3P ↦ 0) * ((tmp3P + 1) ↦ 0) * ((tmp3P + 2) ↦ 0) *
      (out4P ↦ 0) * ((out4P + 1) ↦ 0) * ((out4P + 2) ↦ 0) * ((out4P + 3) ↦ 0) *
      Assn.list randBufP a.ls

/-- Bundled pure loop invariant for `msvaRunCutoffProg_meets`. -/
private def MSVACutoffLoopProp {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es)
    (κ : ℕ) (φ : Fin es.length → Option ℕ) (e : Fin es.length) (x : Fin n)
    (hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    (ℓ fanCap pathCap : ℕ) (ls : List ℕ)
    (st : MSVAState (Fin n) (Fin es.length)) (i done : ℕ) : Prop :=
  let G := EdgeGraph.ofEdgeList es hloop
  i ≤ ls.length ∧ (done = 0 ∨ done = 1) ∧
  MSVAInv G κ φ e x ℓ st ∧
  st.steps.length ≤ i ∧
  (∀ s ∈ st.steps, s.fan.length ≤ fanCap) ∧
  (∀ s ∈ st.steps, s.fullPath.length ≤ pathCap) ∧
  st.candF.length ≤ fanCap ∧ st.candP.length ≤ pathCap ∧
  (done = 0 → msvaResultIsDone (msvaRun G κ φ e x hx ℓ ls) =
    msvaResultIsDone (msvaLoop G κ ℓ st (ls.drop i) [])) ∧
  (done = 1 → i = ls.length ∧ st.candP.length < 2 * ℓ ∧
    msvaResultIsDone (msvaRun G κ φ e x hx ℓ ls) = true)

private noncomputable abbrev msvaRunCutoffOSInv {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    (head next : List ℕ) (Δ κ : ℕ) (φ : Fin es.length → Option ℕ)
    (e : Fin es.length) (x : Fin n) (hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    (ℓ fanCap pathCap maxCap : ℕ) (ls : List ℕ)
    (eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P randBufP : ℕ)
    (s : MSVAState (Fin n) (Fin es.length) × ℕ × ℕ ×
      (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ)) : OSInv Unit :=
  let out0 := firstChain (EdgeGraph.ofEdgeList es hloop) κ φ e hx ℓ
  let st := s.1
  let i := s.2.1
  let done := s.2.2.1
  let t := s.2.2.2.1
  let o := s.2.2.2.2.1
  let curPL := s.2.2.2.2.2.1
  let ell'V := s.2.2.2.2.2.2
  ⟨[eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
    stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
    candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length,
    out0.path.length, out0.fan.length, out0.path.length, out0.alpha, out0.beta,
    st.steps.length, i, done, ℓ + ℓ, curPL, ell'V, 0, 0],
    (),
    MSVACutoffLoopProp hloop κ φ e x hx ℓ fanCap pathCap ls st i done,
    (ls.length - i) * msvaIterStepCost Δ κ ℓ fanCap pathCap +
      st.steps.length * framePot fanCap pathCap + msvaPostBaseCost Δ κ fanCap pathCap,
    [Assn.list eP (edgeCells (toNatEdges es)),
     Assn.list headP head, Assn.list nextP next,
     Assn.list colP (colList st.psi),
     Assn.list usedP (List.replicate (κ + 1) 0),
     Assn.list curP (List.replicate n 0),
     Assn.list inFanP (List.replicate es.length 0),
     Assn.list visVP (visVList st.visV),
     Assn.list visEP (visEList st.visE),
     msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap st.steps,
     Assn.list candFP (finPad fanCap st.candF),
     Assn.list candPP (finPad pathCap st.candP),
     (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
     ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
     ((state5P + 4) ↦ st.candBeta),
     (tmp3P ↦ t.1), ((tmp3P + 1) ↦ t.2.1), ((tmp3P + 2) ↦ t.2.2),
     (out4P ↦ o.1), ((out4P + 1) ↦ o.2.1), ((out4P + 2) ↦ o.2.2.1), ((out4P + 3) ↦ o.2.2.2),
     Assn.list randBufP ls]⟩

private def msvaRunCutoffStepStmt (msvaStepP : ℕ) : Stmt :=
  Stmt.assign 36 (.load (.bin .add (.reg 24) (.reg 32))) ;;
  Stmt.call 31 msvaStepP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 5, .reg 6,
    .reg 7, .reg 8, .reg 9, .reg 10, .reg 11, .reg 12, .reg 13, .reg 31,
    .reg 14, .reg 15, .reg 16, .reg 17, .reg 18, .reg 19, .reg 20, .reg 23, .reg 36] ;;
  Stmt.assign 32 (.bin .add (.reg 32) (.const 1))

private def msvaRunCutoffAugStmt (augmentP zero12P : ℕ) : Stmt :=
  Stmt.assign 37 (.load (.reg 16)) ;;
  Stmt.assign 38 (.load (.bin .add (.reg 16) (.const 1))) ;;
  Stmt.call 26 augmentP [.reg 0, .reg 1, .reg 2, .reg 3, .reg 4, .reg 7, .reg 8,
    .reg 9, .reg 10, .reg 11, .reg 12, .reg 13, .reg 31, .reg 14, .reg 37, .reg 15, .reg 38, .reg 19] ;;
  Stmt.call 26 zero12P [.reg 16, .reg 17, .reg 18] ;;
  Stmt.ret (.const 1)

private def msvaRunCutoffTimeoutStmt (rollbackAllP zeroP zero12P : ℕ) : Stmt :=
  Stmt.assign 37 (.load (.reg 16)) ;;
  Stmt.assign 38 (.load (.bin .add (.reg 16) (.const 1))) ;;
  Stmt.call 26 zeroP [.reg 14, .const 0, .reg 37] ;;
  Stmt.call 26 zeroP [.reg 15, .const 0, .reg 38] ;;
  Stmt.call 26 rollbackAllP [.reg 0, .reg 3, .reg 7, .reg 8, .reg 9, .reg 10, .reg 11,
    .reg 12, .reg 13, .reg 31] ;;
  Stmt.call 26 zero12P [.reg 16, .reg 17, .reg 18] ;;
  Stmt.ret (.const 0)

private theorem msvaRunCutoff_step_ose {w : ℕ} {p : Program}
    {msvaStepP : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hstep : OMeets (Oracle.priv isPriv) w p msvaStepP
      (((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a).toOSpec Unit))
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e : Fin es.length} {x : Fin n} {hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e}
    {ℓ fanCap pathCap maxCap : ℕ} {ls : List ℕ}
    {st : MSVAState (Fin n) (Fin es.length)} {i done : ℕ}
    {t0w t1w t2w o0w o1w o2w o3w curPLw ell'Vw : ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P randBufP : ℕ}
    {c : ℤ} {Q : Outcome → Regs → Unit → Assn}
    (hinc : GraphInc es head next)
    (hdeg : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z ≤ Δ)
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hℓ : 3 ≤ ℓ) (hls : ∀ ℓ' ∈ ls, ℓ ≤ ℓ' ∧ ℓ' < 2 * ℓ) (hls_max : ls.length ≤ maxCap)
    (hfc1 : 1 ≤ fanCap) (hΔcap : Δ ≤ fanCap) (h2ℓcap : 2 * ℓ ≤ pathCap)
    (hm_lt : es.length < 2 ^ w) (hκ_lt : κ + 1 < 2 ^ w) (hfc_lt : fanCap + 1 < 2 ^ w)
    (hmax_lt : maxCap < 2 ^ w) (hw : 6 < 2 ^ w)
    (hinv : MSVACutoffLoopProp hloop κ φ e x hx ℓ fanCap pathCap ls st i done)
    (hi_lt : i < ls.length) (hdone_eq0 : done = 0) (hnotlt : ¬ st.candP.length < ℓ + ℓ)
    (hc : ((ls.length - i : ℕ) : ℤ) * (msvaIterStepCost Δ κ ℓ fanCap pathCap : ℤ) +
      ((st.steps.length * framePot fanCap pathCap : ℕ) : ℤ) +
      (msvaPostBaseCost Δ κ fanCap pathCap : ℤ) - 30 ≤ c) :
    let out0 := firstChain (EdgeGraph.ofEdgeList es hloop) κ φ e hx ℓ
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
        candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length,
        out0.path.length, out0.fan.length, out0.path.length, out0.alpha, out0.beta,
        st.steps.length, i, done, ℓ + ℓ, st.candP.length, ell'Vw, 0, 0]
      () c
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP head, Assn.list nextP next,
       Assn.list colP (colList st.psi),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       Assn.list visVP (visVList st.visV),
       Assn.list visEP (visEList st.visE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap st.steps,
       Assn.list candFP (finPad fanCap st.candF),
       Assn.list candPP (finPad pathCap st.candP),
       (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
       ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
       ((state5P + 4) ↦ st.candBeta),
       (tmp3P ↦ t0w), ((tmp3P + 1) ↦ t1w), ((tmp3P + 2) ↦ t2w),
       (out4P ↦ o0w), ((out4P + 1) ↦ o1w), ((out4P + 2) ↦ o2w), ((out4P + 3) ↦ o3w),
       Assn.list randBufP ls]
      (msvaRunCutoffStepStmt msvaStepP)
      (OSE.loopPost (fun s => ls.length - s.2.1)
        (msvaRunCutoffOSInv head next Δ κ φ e x hx ℓ fanCap pathCap maxCap ls
          eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
          candFP candPP state5P tmp3P out4P randBufP)
        (st, i, done, (t0w, t1w, t2w), (o0w, o1w, o2w, o3w), (curPLw, ell'Vw)) Q) := by
  dsimp only [msvaRunCutoffStepStmt]
  obtain ⟨hi_le, hdone01, hmsvaInv, hsteps_le, hF, hP, hcF, hcP, hdone0, hdone1⟩ := hinv
  have hdrop_cons : ls.drop i = ls[i]'hi_lt :: ls.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
  have hPlen_eq : st.candP.length = 2 * ℓ := by
    have := hmsvaInv.hcand.hPlen; omega
  have hℓ'bounds := hls (ls[i]'hi_lt) (List.getElem_mem hi_lt)
  obtain ⟨st', d_step, hit_step, hmsva_step, hst'_steps_le⟩ :=
    msvaStep_cont_of_not_lt hκ hμ hmsvaInv (by omega) hℓ hℓ'bounds.1 hℓ'bounds.2
  have hsteps_lt : st.steps.length < maxCap := by omega
  have hstep_ex : ∃ delta hit, msvaStep (EdgeGraph.ofEdgeList es hloop) κ ℓ st (ls[i]'hi_lt) =
      .cont st' delta hit := ⟨d_step, hit_step, hmsva_step⟩
  sep_step
  sep_step from ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ls[i]'hi_lt,
    fanCap, pathCap, maxCap, st, st', t0w, t1w, t2w, o0w, o1w, o2w, o3w⟩
  sep_run
  · have hsub_z : (ls.length : ℤ) - (i : ℤ) = ((ls.length : ℤ) - ((i + 1 : ℕ) : ℤ)) + 1 := by omega
    have hle_net : st'.steps.length * framePot fanCap pathCap ≤
        msvaStepAmortCost Δ κ ℓ fanCap pathCap + st.steps.length * framePot fanCap pathCap := by
      have h1 : st'.steps.length * framePot fanCap pathCap ≤
          (st.steps.length + 1) * framePot fanCap pathCap :=
        Nat.mul_le_mul_right _ hst'_steps_le
      rw [Nat.add_mul, one_mul] at h1
      unfold msvaStepAmortCost; omega
    have hnet_z : (msvaStepNetCost ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ls[i]'hi_lt,
        fanCap, pathCap, maxCap, st, st', t0w, t1w, t2w, o0w, o1w, o2w, o3w⟩ : ℤ) =
        (msvaStepAmortCost Δ κ ℓ fanCap pathCap : ℤ) +
        ((st.steps.length * framePot fanCap pathCap : ℕ) : ℤ) -
        ((st'.steps.length * framePot fanCap pathCap : ℕ) : ℤ) := by
      unfold msvaStepNetCost; dsimp only; omega
    rw [show ((ls.length - i : ℕ) : ℤ) = (ls.length : ℤ) - (i : ℤ) by omega,
      hsub_z, add_mul, one_mul] at hc
    rw [hnet_z]
    unfold msvaIterStepCost at hc ⊢; push_cast at hc ⊢; omega
  · refine ⟨by omega, Or.inl hdone_eq0, h_2, by omega, h_4, h_5, h_6, h_7, fun _ => ?_, fun h => by omega⟩
    rw [hdone0 hdone_eq0, hdrop_cons]
    exact msvaLoop_isDone_cons_cont (ls.drop (i + 1)) hmsva_step

private theorem msvaRunCutoff_augment_ose {w : ℕ} {p : Program}
    {augmentP zero12P : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (haug : OMeets (Oracle.priv isPriv) w p augmentP
      (((msvaAugmentSpec w).withCost fun a _ =>
        msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
          a.st.steps.length * framePot a.fanCap a.pathCap).toOSpec Unit))
    (hzero12 : OMeets (Oracle.priv isPriv) w p zero12P
      (((zeroSmall12Spec w).withCost fun _ _ => 80).toOSpec Unit))
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e : Fin es.length} {x : Fin n} {hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e}
    {ℓ fanCap pathCap maxCap : ℕ} {ls : List ℕ}
    {st : MSVAState (Fin n) (Fin es.length)}
    {t0w t1w t2w o0w o1w o2w o3w curPLw ell'Vw : ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P randBufP : ℕ} {c : ℤ}
    (hinc : GraphInc es head next)
    (hdeg : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z ≤ Δ)
    (hℓ : 3 ≤ ℓ) (hκ_lt : κ + 1 < 2 ^ w) (hw : 6 < 2 ^ w)
    (hmsvaInv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hsteps_le : st.steps.length ≤ maxCap)
    (hF : ∀ r ∈ st.steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ st.steps, r.fullPath.length ≤ pathCap)
    (hcF : st.candF.length ≤ fanCap) (hcP : st.candP.length ≤ pathCap)
    (hPlt : st.candP.length < 2 * ℓ)
    (hrun_done : msvaResultIsDone (msvaRun (EdgeGraph.ofEdgeList es hloop) κ φ e x hx ℓ ls) = true)
    (hc : (msvaAugmentBaseCost Δ κ fanCap pathCap + st.steps.length * framePot fanCap pathCap : ℕ) +
      200 ≤ c) :
    let out0 := firstChain (EdgeGraph.ofEdgeList es hloop) κ φ e hx ℓ
    let a0 : MSVARunCutoffArg :=
      ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, hx, ℓ, fanCap, pathCap, maxCap, ls⟩
    let args0 := [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
      candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length]
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
        candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length,
        out0.path.length, out0.fan.length, out0.path.length, out0.alpha, out0.beta,
        st.steps.length, ls.length, 1, ℓ + ℓ, curPLw, ell'Vw, 0, 0]
      () c
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP head, Assn.list nextP next,
       Assn.list colP (colList st.psi),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       Assn.list visVP (visVList st.visV),
       Assn.list visEP (visEList st.visE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap st.steps,
       Assn.list candFP (finPad fanCap st.candF),
       Assn.list candPP (finPad pathCap st.candP),
       (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
       ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
       ((state5P + 4) ↦ st.candBeta),
       (tmp3P ↦ t0w), ((tmp3P + 1) ↦ t1w), ((tmp3P + 2) ↦ t2w),
       (out4P ↦ o0w), ((out4P + 1) ↦ o1w), ((out4P + 2) ↦ o2w), ((out4P + 3) ↦ o3w),
       Assn.list randBufP ls]
      (msvaRunCutoffAugStmt augmentP zero12P)
      (fun o _ ds' => ⌜ds' = ()⌝ * (msvaRunCutoffSpec w).post a0 args0 o.value) := by
  dsimp only [msvaRunCutoffAugStmt]
  sep_step; sep_step
  subst x_1 x_2
  sep_step from ⟨n, es, hloop, head, next, Δ, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, st⟩
  sep_step from ()
  sep_run
  exact fun _ => ⟨h_2, h_3, h_4, h_5⟩

private theorem msvaRunCutoff_timeout_ose {w : ℕ} {p : Program}
    {rollbackAllP zeroP zero12P : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hrbAll : OMeets (Oracle.priv isPriv) w p rollbackAllP
      (((rollbackAllSpec w).withCost fun a _ =>
        a.steps.length * framePot a.fanCap a.pathCap + 35).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hzero12 : OMeets (Oracle.priv isPriv) w p zero12P
      (((zeroSmall12Spec w).withCost fun _ _ => 80).toOSpec Unit))
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e : Fin es.length} {x : Fin n} {hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e}
    {ℓ fanCap pathCap maxCap : ℕ} {ls : List ℕ}
    {st : MSVAState (Fin n) (Fin es.length)}
    {t0w t1w t2w o0w o1w o2w o3w curPLw ell'Vw : ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P randBufP : ℕ} {c : ℤ}
    (hnone : φ e = none) (hℓ : 3 ≤ ℓ) (hw : 6 < 2 ^ w)
    (hmsvaInv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hsteps_le : st.steps.length ≤ maxCap)
    (hF : ∀ r ∈ st.steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ st.steps, r.fullPath.length ≤ pathCap)
    (hcF : st.candF.length ≤ fanCap) (hcP : st.candP.length ≤ pathCap)
    (hrun_false : msvaResultIsDone (msvaRun (EdgeGraph.ofEdgeList es hloop) κ φ e x hx ℓ ls) = false)
    (hc : (35 * fanCap + 40 : ℕ) + (35 * pathCap + 40 : ℕ) +
      (st.steps.length * framePot fanCap pathCap + 35 : ℕ) + 200 ≤ c) :
    let out0 := firstChain (EdgeGraph.ofEdgeList es hloop) κ φ e hx ℓ
    let a0 : MSVARunCutoffArg :=
      ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, hx, ℓ, fanCap, pathCap, maxCap, ls⟩
    let args0 := [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
      candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length]
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, fanCap, pathCap,
        candFP, candPP, state5P, tmp3P, out4P, κ, Δ, e.val, x.val, ℓ, randBufP, ls.length,
        out0.path.length, out0.fan.length, out0.path.length, out0.alpha, out0.beta,
        st.steps.length, ls.length, 0, ℓ + ℓ, curPLw, ell'Vw, 0, 0]
      () c
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list headP head, Assn.list nextP next,
       Assn.list colP (colList st.psi),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       Assn.list visVP (visVList st.visV),
       Assn.list visEP (visEList st.visE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap st.steps,
       Assn.list candFP (finPad fanCap st.candF),
       Assn.list candPP (finPad pathCap st.candP),
       (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
       ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
       ((state5P + 4) ↦ st.candBeta),
       (tmp3P ↦ t0w), ((tmp3P + 1) ↦ t1w), ((tmp3P + 2) ↦ t2w),
       (out4P ↦ o0w), ((out4P + 1) ↦ o1w), ((out4P + 2) ↦ o2w), ((out4P + 3) ↦ o3w),
       Assn.list randBufP ls]
      (msvaRunCutoffTimeoutStmt rollbackAllP zeroP zero12P)
      (fun o _ ds' => ⌜ds' = ()⌝ * (msvaRunCutoffSpec w).post a0 args0 o.value) := by
  dsimp only [msvaRunCutoffTimeoutStmt]
  set G := EdgeGraph.ofEdgeList es hloop
  have hzeroF : zeroSliceList (finPad fanCap st.candF) 0 st.candF.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hcF
  have hzeroP : zeroSliceList (finPad pathCap st.candP) 0 st.candP.length = List.replicate pathCap 0 :=
    zeroSliceList_finPad_all hcP
  have hFpad : (finPad fanCap st.candF).length = fanCap := length_finPad hcF
  have hPpad : (finPad pathCap st.candP).length = pathCap := length_finPad hcP
  have hvalid : ValidSteps hloop κ φ e x ℓ st.steps := hmsvaInv.hsteps
  have hsuppV : ∀ v r, st.visV v = some r → ∃ hr : r < st.steps.length, v ∈ chainVerts G st.steps[r].fan :=
    fun v r h => (hmsvaInv.hvisV v r).mp h
  have hsuppE : ∀ e' r, st.visE e' = some r → ∃ hr : r < st.steps.length, e' ∈ internalEdges st.steps[r].path :=
    fun e' r h => (hmsvaInv.hvisE e' r).mp h
  sep_step; sep_step
  subst x_1 x_2
  sep_step from (finPad fanCap st.candF, 0, st.candF.length)
  sep_step from (finPad pathCap st.candP, 0, st.candP.length)
  sep_apply (congrArg (Assn.list candFP) hzeroF)
  sep_apply (congrArg (Assn.list candPP) hzeroP)
  sep_apply (congrArg (Assn.list colP) (congrArg colList hmsvaInv.hpsi))
  sep_step from ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, st.steps, st.visV, st.visE⟩
  sep_step from ()
  sep_run

private theorem msvaRunCutoffProg_omeets {w : ℕ} {p : Program}
    {f firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaRunCutoffProg firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P))
    (hfirst : OMeets (Oracle.priv isPriv) w p firstChainP
      (((firstChainSpec w).withCost fun a _ => firstChainCost a.Δ a.κ a.ℓ).toOSpec Unit))
    (hstep : OMeets (Oracle.priv isPriv) w p msvaStepP
      (((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a).toOSpec Unit))
    (haug : OMeets (Oracle.priv isPriv) w p augmentP
      (((msvaAugmentSpec w).withCost fun a _ =>
        msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
          a.st.steps.length * framePot a.fanCap a.pathCap).toOSpec Unit))
    (hrbAll : OMeets (Oracle.priv isPriv) w p rollbackAllP
      (((rollbackAllSpec w).withCost fun a _ =>
        a.steps.length * framePot a.fanCap a.pathCap + 35).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hzero12 : OMeets (Oracle.priv isPriv) w p zero12P
      (((zeroSmall12Spec w).withCost fun _ _ => 80).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaRunCutoffSpec w).withCost fun a _ =>
        msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, hx, ℓ, fanCap, pathCap, maxCap, ls⟩
    with hinc hφ hdeg hκ hμ hnone hℓ hls hls_max hfc1 hΔcap h2ℓcap hm_lt hκ_lt hfc_lt hpc_lt hmax_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  have he_mem : e ∈ G.edges := by simp [G, EdgeGraph.ofEdgeList]
  have hinv0 : MSVAInv G κ φ e x ℓ (msvaInit G κ φ e x hx ℓ) :=
    lemma_5_6_init hφ hκ hμ he_mem hnone hx (by omega)
  set st0 := msvaInit G κ φ e x hx ℓ
  set out0 := firstChain G κ φ e hx ℓ
  have hF0_le : out0.fan.length ≤ fanCap :=
    (fan_length_le_deg hinv0.hcand.hF.1.nodup hinv0.hcand.hF.2).trans ((hdeg x).trans hΔcap)
  have hP0_le : out0.path.length ≤ pathCap := hinv0.hcand.hPlen.trans h2ℓcap
  sep_step from ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, hx, ℓ, fanCap, pathCap,
    0, 0, 0, 0, 0, 0, 0⟩
  sep_step; sep_step; sep_step; sep_step
  subst hfLen hpLen halpha hbeta
  sep_step; sep_step; sep_step; sep_step; sep_step
  sep_step; sep_step; sep_step; sep_step
  have hvisV0 : List.replicate n 0 = visVList st0.visV := (visVList_none (n := n)).symm
  have hvisE0 : List.replicate es.length 0 = visEList st0.visE := (visEList_none (m := es.length)).symm
  sep_apply (congrArg (Assn.list visVP) hvisV0)
  sep_apply (congrArg (Assn.list visEP) hvisE0)
  -- Main `while i < maxIters` loop with amortized stack potential.
  sep_while (msvaRunCutoffOSInv head next Δ κ φ e x hx ℓ fanCap pathCap maxCap ls
      eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P randBufP)
    (fun s => ls.length - s.2.1)
    from (st0, 0, 0, (t0', t1', t2'), (out0.fan.length, out0.path.length, out0.alpha, out0.beta), (0, 0))
    with ⟨st, i, done, ⟨t0w, t1w, t2w⟩, ⟨o0w, o1w, o2w, o3w⟩, ⟨curPLw, ell'Vw⟩⟩
  · -- Loop body: `i < ls.length`
    dsimp only at hinv
    obtain ⟨hi_le, hdone01, hmsvaInv, hsteps_le, hF, hP, hcF, hcP, hdone0, hdone1⟩ := hinv
    have hdone_eq0 : done = 0 := by
      rcases hdone01 with h | h
      · exact h
      · have := (hdone1 h).1; omega
    have hi_lt : i < ls.length := by omega
    have hdrop_cons : ls.drop i = ls[i]'hi_lt :: ls.drop (i + 1) := List.drop_eq_getElem_cons hi_lt
    sep_step
    subst hcurPLen
    sep_step
    · -- Branch `st.candP.length < 2 * ℓ`: set `done := 1; i := maxIters` and exit
      have hPlt : st.candP.length < 2 * ℓ := by omega
      have hrun_done : msvaResultIsDone (msvaRun G κ φ e x hx ℓ ls) = true := by
        rw [hdone0 hdone_eq0, hdrop_cons]
        exact msvaLoop_isDone_cons_lt G κ ℓ (ls[i]'hi_lt) st (ls.drop (i + 1)) hPlt
      sep_run
      · have hpos_rem : 1 ≤ ls.length - i := by omega
        have hmul_ge : msvaIterStepCost Δ κ ℓ fanCap pathCap ≤
            (ls.length - i) * msvaIterStepCost Δ κ ℓ fanCap pathCap :=
          Nat.le_mul_of_pos_left _ hpos_rem
        have hcast_sub : ((ls.length - i : ℕ) : ℤ) = (ls.length : ℤ) - (i : ℤ) := by omega
        have hmul_z : (msvaIterStepCost Δ κ ℓ fanCap pathCap : ℤ) ≤
            ((ls.length : ℤ) - (i : ℤ)) * (msvaIterStepCost Δ κ ℓ fanCap pathCap : ℤ) := by
          rw [← hcast_sub]; exact_mod_cast hmul_ge
        unfold msvaIterStepCost at hmul_z ⊢
        omega
      · refine ⟨le_rfl, Or.inr rfl, hmsvaInv, by omega, hF, hP, hcF, hcP,
          fun h => by omega, fun _ => ⟨rfl, hPlt, hrun_done⟩⟩
    · -- Branch `¬ (st.candP.length < 2 * ℓ)`: execute `msvaStepProg`
      dsimp only at hcond_1 ⊢
      refine msvaRunCutoff_step_ose isPriv hstep hinc hdeg hκ hμ hℓ hls hls_max hfc1 hΔcap h2ℓcap
        hm_lt hκ_lt hfc_lt hmax_lt hw
        ⟨hi_le, hdone01, hmsvaInv, hsteps_le, hF, hP, hcF, hcP, hdone0, hdone1⟩
        hi_lt hdone_eq0 (by omega) ?_
      rw [show ((ls.length - i : ℕ) : ℤ) = (ls.length : ℤ) - (i : ℤ) by omega]
      push_cast; omega
  · -- Loop exit: `i = ls.length`
    dsimp only at hinv hcond ⊢
    obtain ⟨hi_le, hdone01, hmsvaInv, hsteps_le, hF, hP, hcF, hcP, hdone0, hdone1⟩ := hinv
    have hi_eq : i = ls.length := by omega
    cases ds
    sep_step
    · -- Branch `done ≠ 0` (`done = 1`): augment and zero 12 cells
      have hdone_eq1 : done = 1 := by omega
      obtain ⟨_, hPlt, hrun_done⟩ := hdone1 hdone_eq1
      subst hi_eq hdone_eq1
      refine msvaRunCutoff_augment_ose isPriv haug hzero12 hinc hdeg hℓ hκ_lt hw
        hmsvaInv (le_trans hsteps_le hls_max) hF hP hcF hcP hPlt hrun_done ?_
      rw [sub_self, zero_mul]; unfold msvaPostBaseCost; push_cast; omega
    · -- Branch `done = 0`: timeout — zero `candF`/`candP`, rollback all, zero 12 cells
      have hdone_eq0 : done = 0 := by omega
      have hrun_false : msvaResultIsDone (msvaRun G κ φ e x hx ℓ ls) = false := by
        rw [hdone0 hdone_eq0, hi_eq, List.drop_length]; rfl
      subst hi_eq hdone_eq0
      refine msvaRunCutoff_timeout_ose (μ := μ) isPriv hrbAll hzero hzero12 hnone hℓ
        hw hmsvaInv (le_trans hsteps_le hls_max) hF hP hcF hcP hrun_false ?_
      rw [sub_self, zero_mul]; unfold msvaPostBaseCost msvaAugmentBaseCost; push_cast; omega
  · -- Loop entry credits + `state5` match
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl).trans (le_of_eq (mul_comm _ _))
    unfold msvaRunCutoffCost; simp [st0, msvaInit]; omega
  · -- Loop entry pure invariant
    refine ⟨Nat.zero_le _, Or.inl rfl, hinv0, le_rfl,
      fun s hs => by simp [st0, msvaInit] at hs,
      fun s hs => by simp [st0, msvaInit] at hs,
      hF0_le, hP0_le, fun _ => rfl, fun h => by omega⟩

theorem msvaRunCutoffProg_meetsPriv {w : ℕ} {p : Program}
    {f firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P : ℕ}
    (hp : p.procs[f]? = some (msvaRunCutoffProg firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P))
    (hfirst : MeetsPriv w p firstChainP ((firstChainSpec w).withCost fun a _ =>
      firstChainCost a.Δ a.κ a.ℓ))
    (hstep : MeetsPriv w p msvaStepP ((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a))
    (haug : MeetsPriv w p augmentP ((msvaAugmentSpec w).withCost fun a _ =>
      msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
        a.st.steps.length * framePot a.fanCap a.pathCap))
    (hrbAll : MeetsPriv w p rollbackAllP ((rollbackAllSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hzero12 : MeetsPriv w p zero12P ((zeroSmall12Spec w).withCost fun _ _ => 80)) :
    MeetsPriv w p f ((msvaRunCutoffSpec w).withCost fun a _ =>
      msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) :=
  fun isPriv => msvaRunCutoffProg_omeets isPriv hp (hfirst isPriv) (hstep isPriv) (haug isPriv)
    (hrbAll isPriv) (hzero isPriv) (hzero12 isPriv)

theorem msvaRunCutoffProg_meets {w : ℕ} {p : Program}
    {f firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P : ℕ}
    (hp : p.procs[f]? = some (msvaRunCutoffProg firstChainP msvaStepP augmentP rollbackAllP zeroP zero12P))
    (hfirst : Meets w p firstChainP ((firstChainSpec w).withCost fun a _ =>
      firstChainCost a.Δ a.κ a.ℓ))
    (hstep : Meets w p msvaStepP ((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a))
    (haug : Meets w p augmentP ((msvaAugmentSpec w).withCost fun a _ =>
      msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
        a.st.steps.length * framePot a.fanCap a.pathCap))
    (hrbAll : Meets w p rollbackAllP ((rollbackAllSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hzero12 : Meets w p zero12P ((zeroSmall12Spec w).withCost fun _ _ => 80)) :
    Meets w p f ((msvaRunCutoffSpec w).withCost fun a _ =>
      msvaRunCutoffCost a.Δ a.κ a.ℓ a.fanCap a.pathCap a.ls.length) :=
  meets_iff_omeets_none.mpr <|
    msvaRunCutoffProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hfirst)
      (meets_iff_omeets_none.mp hstep) (meets_iff_omeets_none.mp haug)
      (meets_iff_omeets_none.mp hrbAll) (meets_iff_omeets_none.mp hzero)
      (meets_iff_omeets_none.mp hzero12)

end Vizing.MSVAProg
