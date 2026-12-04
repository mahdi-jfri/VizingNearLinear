module

public import WordRAM.Syntax
public import WordRAM.Sep.Tactic
public import Vizing.MSVA.MSVA
public import Vizing.MSVA.MSVAInv
public import Vizing.MSVA.MSVASpec
public import Vizing.MSVAProg.GraphRep
public import Vizing.MSVAProg.Primitives
public import Vizing.MSVAProg.FanHelpers
public import Vizing.MSVAProg.TracePathProg
public import Vizing.MSVAProg.ChainProg
public import Vizing.MSVAProg.MSVAHelpers
public import Vizing.MSVAProg.MSVAStackProg
public import Vizing.MSVAProg.MSVARollbackProg

/-!
# Single-Step MSVA WordRAM Program (`msvaCommitCandProg` & `msvaStepProg`)

Implements one non-terminating `while`-loop iteration of Algorithm 5.3 of [BernshteynD23] /
[Dhawan24] (`Vizing.MSVA.msvaStep`) when `st.candP.length = 2 * ℓ`, split into two small
hashmap-free WordRAM procedures:

1. `msvaCommitCandProg`: shifts `candF` and `Pk = candP.take ℓ'` into `col`, marks `visV` and
   `visE` with tag `top + 1` (`some top`), walks `Pk` to obtain the next pivot `u` and end edge
   `uv`, computes the parity-swapped colors `(α_next, β_next)`, pushes the `StepRecord` onto
   stack slot `top` (zeroing `candF` and `candP`), and writes `[u, uv, α_next, β_next]` to `out4`.
2. `msvaStepProg`: calls `msvaCommitCandProg`, runs `nextChainProg` into the zeroed `candF` and
   `candP`, scans `visV`/`visE` via `scanIntersectionProg`, and either rolls back to `j = hitTag - 1`
   via `rollbackToProg` (restoring `candF`/`candP`/`state5`) or advances `state5` to `(out.fan, out.path)`.

Using the stack potential `st.steps.length * framePot fanCap pathCap`, `msvaStepProg` achieves
amortized cost `msvaStepAmortCost Δ κ ℓ fanCap pathCap = O(Δ * (Δ + κ + ℓ) + 1)` per step.
-/

@[expose] public section

namespace Vizing.MSVAProg

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

/-! ### 0. Shared combinatorial helpers for `msvaStep` -/

/-- For any Vizing chain `(F, P)`, every vertex along `walkVerts G y P.tail` before the end is
incident to the corresponding edge of `P.tail`. -/
theorem walkVerts_mem_of_isVizingChain {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ α β : ℕ} {φ : Fin es.length → Option ℕ} {x : Fin n} {F P : List (Fin es.length)}
    (hViz : IsVizingChain (EdgeGraph.ofEdgeList es hloop) κ φ α β x F P) :
    let G := EdgeGraph.ofEdgeList es hloop
    let y := (fanLeaves G x F).getLastD x
    ∀ i (hi : i < P.tail.length), (walkVerts G y P.tail).getD i x ∈ G.ends (P.tail[i]'hi) := by
  set G := EdgeGraph.ofEdgeList es hloop
  obtain ⟨hF, hHopeful, hαF, hβF, m, hm1, hm_le, hPeq⟩ := hViz
  have hshF : IsShiftable G κ φ F := hHopeful.2.1
  have hψF_prop : G.IsPartialColoring κ (shift φ F) := hshF.shift_proper
  have hαIcc : α ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαF).1
  have hβIcc : β ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
  set yF := fanVEnd G x F hF
  set Q := G.maxAltPath κ (shift φ F) α β yF
  have hy_eq : (fanLeaves G x F).getLastD x = yF := fanLeaves_getLastD_eq_fanVEnd hF
  obtain ⟨hw, _, _⟩ := walkVerts_maxAltPath_spec hψF_prop hαIcc hβIcc (Or.inr hβF)
  have hPtail : P.tail = Q.take (m - 1) := by
    rw [hPeq]
    cases m with
    | zero => omega
    | succ m' => rfl
  dsimp only
  intro i hi
  have hiQ : i < Q.length := by
    rw [hPtail, List.length_take] at hi; omega
  have him : i < m - 1 := by
    rw [hPtail, List.length_take] at hi; omega
  have hvs_eq : (walkVerts G ((fanLeaves G x F).getLastD x) P.tail).getD i x =
      (walkVerts G yF Q)[i]'(by rw [walkVerts_length]; omega) := by
    rw [hy_eq, hPtail, walkVerts_take, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
    simp [List.getElem_take]
  have hPe_eq : P.tail[i]'hi = Q[i]'hiQ := by
    simp only [hPtail, List.getElem_take]
  rw [hvs_eq, hPe_eq, (hw.2 i hiQ).2]
  exact Sym2.mem_mk_left _ _

/-- Under `MSVAInv` with `st.candP.length = 2 * ℓ`, `3 ≤ ℓ`, `ℓ ≤ ℓ' < 2 * ℓ`, every vertex along
`walkVerts G yK Pk.tail` up to `ℓ' - 2` is incident to `Pk[i + 1]`. -/
theorem candInv_walk_mem {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {φ : Fin es.length → Option ℕ} {e : Fin es.length} {x : Fin n} {ℓ ℓ' : ℕ}
    {st : MSVAState (Fin n) (Fin es.length)}
    (hinv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hPlen : st.candP.length = 2 * ℓ) (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) :
    let G := EdgeGraph.ofEdgeList es hloop
    let Pk := st.candP.take ℓ'
    let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    ∀ i (_hi : i < ℓ' - 2) (hiP : i + 1 < Pk.length),
      (walkVerts G yK Pk.tail).getD i st.candPivot ∈ G.ends (Pk[i + 1]'hiP) := by
  set G := EdgeGraph.ofEdgeList es hloop
  have hcand := hinv.hcand
  rcases hcand.hInv3 with ⟨_, hP1⟩ | ⟨_, _, hViz, _, _⟩
  · have := congrArg List.length hP1; simp at this; omega
  · obtain ⟨hF, hHopeful, hαF, hβF, m, hm1, hm_le, hPeq⟩ := hViz
    have hViz_Pk : IsVizingChain G κ (shift φ (chainOfSteps e st.steps))
        st.candAlpha st.candBeta st.candPivot st.candF (st.candP.take ℓ') := by
      refine ⟨hF, hHopeful, hαF, hβF, ℓ', by omega, ?_, ?_⟩
      · have hmlen : st.candP.length = min m (maxPathChain G κ
            (shift (shift φ (chainOfSteps e st.steps)) st.candF) st.candAlpha st.candBeta
            (chainEnd st.candF hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))).length := by
          rw [hPeq, List.length_take]
        omega
      · rw [hPeq, List.take_take, Nat.min_eq_left (by
          have : st.candP.length ≤ m := by rw [hPeq, List.length_take]; exact Nat.min_le_left _ _
          omega)]
    have hw := walkVerts_mem_of_isVizingChain hViz_Pk
    dsimp only
    intro i hi hiP
    have hiT : i < (st.candP.take ℓ').tail.length := by
      rw [List.length_tail]; omega
    have hget : (st.candP.take ℓ').tail[i]'hiT = (st.candP.take ℓ')[i + 1]'hiP :=
      List.getElem_tail hiT
    rw [← hget]
    exact hw i hiT

/-- Helper: shifting `st.psi` along `st.candF` then `Pk = st.candP.take ℓ'` equals both
`shift st.psi (chainSum st.candF Pk)` and `shift φ (chainOfSteps e (st.steps ++ [recK]))`. -/
theorem shift_chainSum_step_eq {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {φ : Fin es.length → Option ℕ} {e : Fin es.length} {x : Fin n} {ℓ ℓ' : ℕ}
    {pre : List (StepRecord (Fin n) (Fin es.length))}
    {F P : List (Fin es.length)} {piv : Fin n} {α β : ℕ}
    (hcand : CandInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ pre F piv P α β)
    (hPlen : P.length = 2 * ℓ) (hℓ : 1 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) :
    let Pk := P.take ℓ'
    let ψ := shift φ (chainOfSteps e pre)
    let recK : StepRecord (Fin n) (Fin es.length) :=
      { fan := F, pivot := piv, path := Pk, fullPath := P, truncLen := ℓ', alpha := α, beta := β }
    shift (shift ψ F) Pk = shift ψ (chainSum F Pk) ∧
    shift ψ (chainSum F Pk) = shift φ (chainOfSteps e (pre ++ [recK])) := by
  set Pk := P.take ℓ'
  set ψ := shift φ (chainOfSteps e pre)
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := F, pivot := piv, path := Pk, fullPath := P, truncLen := ℓ', alpha := α, beta := β }
  obtain ⟨hpost_eq, _, hndF, hndPk, _⟩ :=
    step_unshift_eq (sr := recK) hcand hPlen hℓ hℓ'1 hℓ'2 rfl
  have hFne : F ≠ [] := hcand.hF.1.nonempty
  have hPk_ne : Pk ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [List.length_take, hPlen] at this; simp at this; omega
  have hPstart : chainStart Pk hPk_ne = chainEnd F hFne := by
    rw [← hcand.hPstart]
    simp only [chainStart, Pk, List.head_eq_getElem_zero, List.getElem_take]
  have hFP_disj : ∀ e' ∈ F, e' ∈ Pk → e' = chainEnd F hFne := by
    intro e' heF heP
    have heFull : e' ∈ P := List.mem_of_mem_take heP
    have hPne := hcand.hPne
    have hnd_all := hcand.hshFP.1.nodup
    have hstartP := hcand.hPstart
    cases hfp : P with
    | nil => exact absurd hfp hPne
    | cons hd tl =>
      rw [hfp] at heFull
      rcases List.mem_cons.mp heFull with rfl | hetl
      · have : e' = chainStart P hPne := by simp [chainStart, hfp]
        rw [this, hstartP]
      · exfalso
        have hnd_app : (F ++ tl).Nodup := by simpa [chainSum, hfp] using hnd_all
        exact (List.nodup_append.mp hnd_app).2.2 e' heF e' hetl rfl
  have h1 : shift (shift ψ F) Pk = shift ψ (chainSum F Pk) :=
    shift_chainSum hndF hndPk hFne hPk_ne hPstart.symm hFP_disj
  exact ⟨h1, h1.symm.trans hpost_eq.symm⟩

/-- `nextChain` output always satisfies the walk-incidence precondition of `scanIntersectionSpec`. -/
theorem nextChain_walk_mem {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ μ : ℕ} {φ : Fin es.length → Option ℕ} (hφ : (EdgeGraph.ofEdgeList es hloop).IsPartialColoring κ φ)
    (hκ : ∀ z, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    {e : Fin es.length} (he : e ∈ (EdgeGraph.ofEdgeList es hloop).edges) (hnone : φ e = none)
    {x : Fin n} (hx : x ∈ (EdgeGraph.ofEdgeList es hloop).ends e)
    {ℓ α β : ℕ} (hℓ : 1 ≤ ℓ)
    (hαx : α ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ x)
    (hβx : β ∉ (EdgeGraph.ofEdgeList es hloop).miss κ φ x)
    (hβy : β ∈ (EdgeGraph.ofEdgeList es hloop).miss κ φ ((EdgeGraph.ofEdgeList es hloop).otherEnd hx)) :
    let G := EdgeGraph.ofEdgeList es hloop
    let out := nextChain G κ φ e hx ℓ α β
    let y := (fanLeaves G x out.fan).getLastD x
    ∀ i (_ : i < out.path.tail.length) (hiP : i + 1 < out.path.length),
      (walkVerts G y out.path.tail).getD i x ∈ G.ends (out.path[i + 1]'hiP) := by
  set G := EdgeGraph.ofEdgeList es hloop
  obtain ⟨_, _, _, _, _, _, _, _, _, hcases⟩ := lemma_5_3 hφ hκ hμ he hnone hx hℓ hαx hβx hβy
  dsimp only
  intro i hi hiP
  have hget : (nextChain G κ φ e hx ℓ α β).path.tail[i]'hi =
      (nextChain G κ φ e hx ℓ α β).path[i + 1]'hiP := List.getElem_tail hi
  rw [← hget]
  rcases hcases with ⟨_, hP1⟩ | ⟨_, _, _, hViz, _⟩ | ⟨_, _, _, _, _, _, hViz, _, _, _⟩
  · rw [hP1] at hi; simp at hi
  · exact walkVerts_mem_of_isVizingChain hViz i hi
  · exact walkVerts_mem_of_isVizingChain hViz i hi

/-! ### 1. `msvaCommitCandProg` -/

/-- Commit the current candidate `(candF, candP)` truncated to `ell'` onto stack slot `top`:
shift `candF` and `candP[0..ell')` into `col`, mark `visV`/`visE` with tag `top + 1`,
walk `candP` for `ell' - 2` steps to find `u`, read `uv = candP[ell' - 1]`, push the frame
into stack slot `top` (zeroing `candF` and `candP`), and write `[u, uv, alphaNext, betaNext]`
into `out4[0..3]`. -/
wram_def msvaCommitCandProg (shiftP markFVP markPEP walkVP pushP : ℕ)
    (edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, top,
      candF, candP, state5, ell', out4) {
  fLen := mem[state5]
  pLen := mem[state5 + 1]
  piv := mem[state5 + 2]
  alpha := mem[state5 + 3]
  beta := mem[state5 + 4]
  z := shiftP(col, candF, fLen)
  z := shiftP(col, candP, ell')
  tag := top + 1
  z := markFVP(edges, visV, candF, fLen, piv, tag)
  z := markPEP(visE, candP, ell', tag)
  stepsW := ell' - 2
  u := walkVP(edges, candF, fLen, candP, piv, stepsW)
  lastIdx := ell' - 1
  uv := mem[candP + lastIdx]
  z := pushP(stkMeta, stkFan, stkPath, fanCap, pathCap, top, candF, candP,
             fLen, pLen, ell', piv, alpha, beta)
  mem[out4] := u
  mem[out4 + 1] := uv
  par := stepsW % 2
  if par == 0 {
    mem[out4 + 2] := beta
    mem[out4 + 3] := alpha
  } else {
    mem[out4 + 2] := alpha
    mem[out4 + 3] := beta
  }
  return 0
}

structure MSVACommitArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  ℓ : ℕ
  ℓ' : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  st : MSVAState (Fin n) (Fin es.length)
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ

def msvaCommitCost (fanCap pathCap : ℕ) : ℕ :=
  110 * fanCap + 145 * pathCap + pushFrameCost fanCap pathCap + 420

def msvaCommitCandSpec (w : ℕ) : Spec MSVACommitArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (out4P : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.st.steps.length, candFP, candPP, state5P, a.ℓ', out4P] ∧
        MSVAInv G a.κ a.φ a.e a.x a.ℓ a.st ∧
        a.st.candP.length = 2 * a.ℓ ∧
        3 ≤ a.ℓ ∧ a.ℓ ≤ a.ℓ' ∧ a.ℓ' < 2 * a.ℓ ∧
        a.st.steps.length < a.maxCap ∧
        (∀ r ∈ a.st.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.st.steps, r.fullPath.length ≤ a.pathCap) ∧
        a.st.candF.length ≤ a.fanCap ∧ a.st.candP.length ≤ a.pathCap ∧
        1 ≤ a.fanCap ∧ 1 ≤ a.pathCap ∧ a.maxCap < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList a.st.psi) *
      Assn.list visVP (visVList a.st.visV) *
      Assn.list visEP (visEList a.st.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.st.steps *
      Assn.list candFP (finPad a.fanCap a.st.candF) *
      Assn.list candPP (finPad a.pathCap a.st.candP) *
      (state5P ↦ a.st.candF.length) * ((state5P + 1) ↦ a.st.candP.length) *
      ((state5P + 2) ↦ a.st.candPivot.val) * ((state5P + 3) ↦ a.st.candAlpha) *
      ((state5P + 4) ↦ a.st.candBeta) *
      (out4P ↦ a.o0) * ((out4P + 1) ↦ a.o1) * ((out4P + 2) ↦ a.o2) * ((out4P + 3) ↦ a.o3)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let k := a.st.steps.length
    let Pk := a.st.candP.take a.ℓ'
    let β_next := if (a.ℓ' - 2) % 2 = 0 then a.st.candAlpha else a.st.candBeta
    let α_next := if (a.ℓ' - 2) % 2 = 0 then a.st.candBeta else a.st.candAlpha
    let ψ_next := shift a.st.psi (chainSum a.st.candF Pk)
    let visV_next := markVerts a.st.visV (a.st.candPivot :: fanLeaves G a.st.candPivot a.st.candF) (some k)
    let visE_next := markEdges a.st.visE Pk.tail.dropLast (some k)
    let yK := (fanLeaves G a.st.candPivot a.st.candF).getLastD a.st.candPivot
    let u := (walkVerts G yK Pk.tail).getD (a.ℓ' - 2) a.st.candPivot
    let uv := Pk.getLastD a.st.startEdge
    let recK : StepRecord (Fin a.n) (Fin a.es.length) :=
      { fan := a.st.candF, pivot := a.st.candPivot, path := Pk, fullPath := a.st.candP,
        truncLen := a.ℓ', alpha := a.st.candAlpha, beta := a.st.candBeta }
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (out4P : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.st.steps.length, candFP, candPP, state5P, a.ℓ', out4P] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList ψ_next) *
      Assn.list visVP (visVList visV_next) *
      Assn.list visEP (visEList visE_next) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap (a.st.steps ++ [recK]) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (state5P ↦ a.st.candF.length) * ((state5P + 1) ↦ a.st.candP.length) *
      ((state5P + 2) ↦ a.st.candPivot.val) * ((state5P + 3) ↦ a.st.candAlpha) *
      ((state5P + 4) ↦ a.st.candBeta) *
      (out4P ↦ u.val) * ((out4P + 1) ↦ uv.val) * ((out4P + 2) ↦ α_next) * ((out4P + 3) ↦ β_next)

private theorem msvaCommitCandProg_omeets {w : ℕ} {p : Program}
    {f shiftP markFVP markPEP walkVP pushP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaCommitCandProg shiftP markFVP markPEP walkVP pushP))
    (hshift : OMeets (Oracle.priv isPriv) w p shiftP
      (((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30).toOSpec Unit))
    (hmarkV : OMeets (Oracle.priv isPriv) w p markFVP
      (((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55).toOSpec Unit))
    (hmarkE : OMeets (Oracle.priv isPriv) w p markPEP
      (((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50).toOSpec Unit))
    (hwalk : OMeets (Oracle.priv isPriv) w p walkVP
      (((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95).toOSpec Unit))
    (hpush : OMeets (Oracle.priv isPriv) w p pushP
      (((pushFrameSpec w).withCost fun a _ => pushFrameCost a.fanCap a.pathCap).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaCommitCandSpec w).withCost fun a _ => msvaCommitCost a.fanCap a.pathCap).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, κ, φ, e, x, ℓ, ℓ', fanCap, pathCap, maxCap, st, o0, o1, o2, o3⟩
    with hinv hPlen hℓ hℓ'1 hℓ'2 hlt hF hP hcFcap hcPcap hfc1 hpc1 hmax_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  set k := st.steps.length
  set Pk := st.candP.take ℓ'
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
      truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
  have hcand := hinv.hcand
  obtain ⟨hpost_eq, _, hndF, hndPk, hF1, htr1, htrle, _, _⟩ :=
    step_unshift_eq (sr := recK) hcand hPlen (by omega) hℓ'1 hℓ'2 rfl
  have hFne : st.candF ≠ [] := hcand.hF.1.nonempty
  have hPk_len : Pk.length = ℓ' := by rw [List.length_take]; omega
  have hPk_ne : Pk ≠ [] := by intro hnil; rw [hnil] at hPk_len; simp at hPk_len; omega
  have hψ_ne0 : ∀ e' : Fin es.length, st.psi e' ≠ some 0 := fun e' h0 => by
    rw [hinv.hpsi] at h0
    have := (hcand.hshC.2.2.1 e' (by simp [G, EdgeGraph.ofEdgeList]) 0 h0).1; omega
  have hψF_ne0 : ∀ e' : Fin es.length, shift st.psi st.candF e' ≠ some 0 := fun e' h0 => by
    rw [hinv.hpsi] at h0
    have := (hcand.hshF.2.2.1 e' (by simp [G, EdgeGraph.ofEdgeList]) 0 h0).1; omega
  have hψ_next_eq : shift (shift st.psi st.candF) Pk = shift st.psi (chainSum st.candF Pk) := by
    have hPstart : chainStart Pk hPk_ne = chainEnd st.candF hFne := by
      rw [← hcand.hPstart]
      simp only [chainStart, Pk, List.head_eq_getElem_zero, List.getElem_take]
    have hFP_disj : ∀ e' ∈ st.candF, e' ∈ Pk → e' = chainEnd st.candF hFne := by
      intro e' heF heP
      have heFull : e' ∈ st.candP := List.mem_of_mem_take heP
      cases hfp : st.candP with
      | nil => exact absurd hfp hcand.hPne
      | cons hd tl =>
        rw [hfp] at heFull
        rcases List.mem_cons.mp heFull with rfl | hetl
        · have : e' = chainStart st.candP hcand.hPne := by simp [chainStart, hfp]
          rw [this, hcand.hPstart]
        · exfalso
          have hnd_app : (st.candF ++ tl).Nodup := by simpa [chainSum, hfp] using hcand.hshFP.1.nodup
          exact (List.nodup_append.mp hnd_app).2.2 e' heF e' hetl rfl
    exact shift_chainSum hndF hndPk hFne hPk_ne hPstart.symm hFP_disj
  have hFinc : ∀ e' ∈ st.candF, st.candPivot ∈ G.ends e' := fun e' he' => hcand.hF.2 e' he'
  have hwalk_mem := candInv_walk_mem hinv hPlen hℓ hℓ'1 hℓ'2
  have hPk_pad_len : (finPad ℓ' Pk).length = ℓ' := length_finPad (by rw [hPk_len])
  have hPk_split : Assn.list candPP (finPad pathCap st.candP) =
      Assn.list candPP (finPad ℓ' Pk) *
      Assn.list (candPP + ℓ') ((finPad pathCap st.candP).drop ℓ') := by
    conv_lhs => rw [finPad_split_take (k := ℓ') (by omega) hcPcap]
    rw [Assn.list_append, hPk_pad_len]
  have huv_get : (finPad ℓ' Pk)[ℓ' - 1]'(by rw [hPk_pad_len]; omega) =
      (Pk.getLastD st.startEdge).val := by
    rw [finPad_getElem (by omega) (by omega)]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne]
    dsimp only [Option.getD]
    congr 1; rw [List.getLast_eq_getElem hPk_ne]; congr 1; omega
  have hopt_tag : optOfTag (k + 1) = some k := by simp [optOfTag]
  have hcost_ok : (35 * (st.candF.length : ℤ) + 30) + (35 * (Pk.length : ℤ) + 30) +
      (75 * (st.candF.length : ℤ) + 55) + (40 * (Pk.length : ℤ) + 50) +
      (70 * ((ℓ' - 2 : ℕ) : ℤ) + 95) + (pushFrameCost fanCap pathCap : ℤ) + 150 ≤
      (msvaCommitCost fanCap pathCap : ℤ) := by
    unfold msvaCommitCost; push_cast; omega
  sep_step; sep_step; sep_step; sep_step; sep_step
  subst hfLen hpLen hpiv halpha hbeta
  sep_step from ⟨es.length, st.psi, st.candF, fanCap⟩
  sep_apply hPk_split
  sep_step from ⟨es.length, shift st.psi st.candF, Pk, ℓ'⟩
  sep_apply (congrArg (Assn.list colP) (congrArg colList hψ_next_eq))
  sep_step
  sep_step from ⟨n, es, hloop, st.visV, st.candF, fanCap, st.candPivot, k + 1⟩
  sep_step from ⟨es.length, st.visE, Pk, ℓ', k + 1⟩
  sep_apply (congrArg (Assn.list visVP) (congrArg visVList (by rw [hopt_tag] :
    markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (optOfTag (k + 1)) =
    markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some k))))
  sep_apply (congrArg (Assn.list visEP) (congrArg visEList (by rw [hopt_tag] :
    markEdges st.visE Pk.tail.dropLast (optOfTag (k + 1)) =
    markEdges st.visE Pk.tail.dropLast (some k))))
  sep_step
  sep_step from ⟨n, es, hloop, st.candF, Pk, fanCap, ℓ', st.candPivot, ℓ' - 2⟩
  sep_step
  sep_step
  have huv_eq : uv = (Pk.getLastD st.startEdge).val := by
    rw [huv]; exact huv_get
  sep_apply hPk_split.symm
  sep_step from ⟨n, es.length, fanCap, pathCap, maxCap, st.steps, recK⟩
  sep_step; sep_step
  sep_apply (congrArg (out4P + 1 ↦ ·) huv_eq)
  sep_step
  sep_step
  · -- `(ℓ' - 2) % 2 = 0`
    have hpar0 : (ℓ' - 2) % 2 = 0 := by omega
    sep_run
    simp only [hpar0, ↓reduceIte]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl).trans (le_of_eq (mul_comm _ _))
    omega
  · -- `(ℓ' - 2) % 2 ≠ 0`
    have hpar1 : (ℓ' - 2) % 2 ≠ 0 := by omega
    sep_run
    simp only [hpar1, ↓reduceIte]
    refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc ?_) le_rfl).trans (le_of_eq (mul_comm _ _))
    omega

theorem msvaCommitCandProg_meetsPriv {w : ℕ} {p : Program}
    {f shiftP markFVP markPEP walkVP pushP : ℕ}
    (hp : p.procs[f]? = some (msvaCommitCandProg shiftP markFVP markPEP walkVP pushP))
    (hshift : MeetsPriv w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hmarkV : MeetsPriv w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkE : MeetsPriv w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hwalk : MeetsPriv w p walkVP ((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95))
    (hpush : MeetsPriv w p pushP ((pushFrameSpec w).withCost fun a _ =>
      pushFrameCost a.fanCap a.pathCap)) :
    MeetsPriv w p f ((msvaCommitCandSpec w).withCost fun a _ =>
      msvaCommitCost a.fanCap a.pathCap) :=
  fun isPriv => msvaCommitCandProg_omeets isPriv hp (hshift isPriv) (hmarkV isPriv) (hmarkE isPriv)
    (hwalk isPriv) (hpush isPriv)

theorem msvaCommitCandProg_meets {w : ℕ} {p : Program}
    {f shiftP markFVP markPEP walkVP pushP : ℕ}
    (hp : p.procs[f]? = some (msvaCommitCandProg shiftP markFVP markPEP walkVP pushP))
    (hshift : Meets w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hmarkV : Meets w p markFVP ((markFanVertsSpec w).withCost fun a _ => 75 * a.F.length + 55))
    (hmarkE : Meets w p markPEP ((markPathIntEdgesSpec w).withCost fun a _ => 40 * a.P.length + 50))
    (hwalk : Meets w p walkVP ((walkPathVertexSpec w).withCost fun a _ => 70 * a.steps + 95))
    (hpush : Meets w p pushP ((pushFrameSpec w).withCost fun a _ =>
      pushFrameCost a.fanCap a.pathCap)) :
    Meets w p f ((msvaCommitCandSpec w).withCost fun a _ =>
      msvaCommitCost a.fanCap a.pathCap) :=
  meets_iff_omeets_none.mpr <|
    msvaCommitCandProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hshift)
      (meets_iff_omeets_none.mp hmarkV) (meets_iff_omeets_none.mp hmarkE)
      (meets_iff_omeets_none.mp hwalk) (meets_iff_omeets_none.mp hpush)

/-! ### 2. `msvaStepProg` -/

/-- One full iteration of Algorithm 5.3 (`msvaStep`) when `st.candP.length = 2 * ℓ`:
commit candidate onto stack, call `nextChainProg` into the zeroed `candF`/`candP`, scan
intersection via `scanIntersectionProg`, and either roll back to `hitTag - 1` or advance
`state5` to the new candidate. Returns the new stack depth `st'.steps.length`. -/
wram_def msvaStepProg (commitP nextChainP scanP zeroP rollbackToP : ℕ)
    (edges, head, next, col, used, cur, inFan, visV, visE, stkMeta, stkFan, stkPath,
      fanCap, pathCap, top, candF, candP, state5, tmp3, out4, kappa, delta, ell, ell') {
  z := commitP(edges, col, visV, visE, stkMeta, stkFan, stkPath,
               fanCap, pathCap, top, candF, candP, state5, ell', out4)
  u := mem[out4]
  uv := mem[out4 + 1]
  alphaNext := mem[out4 + 2]
  betaNext := mem[out4 + 3]
  top1 := top + 1
  z := nextChainP(edges, head, next, col, used, cur, inFan, candF, candP,
                  tmp3, out4, kappa, delta, uv, u, ell, alphaNext, betaNext)
  nfLen := mem[out4]
  npLen := mem[out4 + 1]
  hitTag := scanP(edges, visV, visE, candF, nfLen, candP, npLen, u)
  if hitTag {
    j := hitTag - 1
    z := zeroP(candF, 0, nfLen)
    z := zeroP(candP, 0, npLen)
    z := rollbackToP(edges, col, visV, visE, stkMeta, stkFan, stkPath,
                     fanCap, pathCap, top1, j, candF, candP, state5)
    return j
  } else {
    nAlpha := mem[out4 + 2]
    nBeta := mem[out4 + 3]
    mem[state5] := nfLen
    mem[state5 + 1] := npLen
    mem[state5 + 2] := u
    mem[state5 + 3] := nAlpha
    mem[state5 + 4] := nBeta
    return top1
  }
}

structure MSVAStepArg where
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
  ℓ : ℕ
  ℓ' : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  st : MSVAState (Fin n) (Fin es.length)
  st' : MSVAState (Fin n) (Fin es.length)
  t0 : ℕ
  t1 : ℕ
  t2 : ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ

/-- Amortized per-step credit budget of `msvaStepProg`: `O(Δ * (Δ + κ + ℓ) + 1)`. -/
def msvaStepAmortCost (Δ κ ℓ fanCap pathCap : ℕ) : ℕ :=
  msvaCommitCost fanCap pathCap + nextChainCost Δ κ ℓ +
  scanIntersectionCost fanCap pathCap + 35 * fanCap + 35 * pathCap +
  framePot fanCap pathCap + 400

/-- Net credit cost of one `msvaStepProg` call after accounting for the stack potential
`st.steps.length * framePot fanCap pathCap`. -/
def msvaStepNetCost (a : MSVAStepArg) : ℕ :=
  msvaStepAmortCost a.Δ a.κ a.ℓ a.fanCap a.pathCap +
    a.st.steps.length * framePot a.fanCap a.pathCap -
    a.st'.steps.length * framePot a.fanCap a.pathCap

def msvaStepSpec (w : ℕ) : Spec MSVAStepArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap, a.st.steps.length,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.ℓ, a.ℓ'] ∧
        GraphInc a.es a.head a.next ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        (∀ z : Fin a.n, G.deg z + a.μ ≤ a.κ) ∧
        (∀ u v : Fin a.n, G.mult u v ≤ a.μ) ∧
        MSVAInv G a.κ a.φ a.e a.x a.ℓ a.st ∧
        (∃ delta hit, msvaStep G a.κ a.ℓ a.st a.ℓ' = .cont a.st' delta hit) ∧
        a.st.candP.length = 2 * a.ℓ ∧
        3 ≤ a.ℓ ∧ a.ℓ ≤ a.ℓ' ∧ a.ℓ' < 2 * a.ℓ ∧
        a.st.steps.length < a.maxCap ∧
        (∀ r ∈ a.st.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.st.steps, r.fullPath.length ≤ a.pathCap) ∧
        a.st.candF.length ≤ a.fanCap ∧ a.st.candP.length ≤ a.pathCap ∧
        1 ≤ a.fanCap ∧ a.Δ ≤ a.fanCap ∧ 2 * a.ℓ ≤ a.pathCap ∧
        a.es.length < 2 ^ w ∧ a.κ + 1 < 2 ^ w ∧ a.fanCap + 1 < 2 ^ w ∧
        a.pathCap < 2 ^ w ∧ a.maxCap < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList a.st.psi) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (visVList a.st.visV) *
      Assn.list visEP (visEList a.st.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.st.steps *
      Assn.list candFP (finPad a.fanCap a.st.candF) *
      Assn.list candPP (finPad a.pathCap a.st.candP) *
      (state5P ↦ a.st.candF.length) * ((state5P + 1) ↦ a.st.candP.length) *
      ((state5P + 2) ↦ a.st.candPivot.val) * ((state5P + 3) ↦ a.st.candAlpha) *
      ((state5P + 4) ↦ a.st.candBeta) *
      (tmp3P ↦ a.t0) * ((tmp3P + 1) ↦ a.t1) * ((tmp3P + 2) ↦ a.t2) *
      (out4P ↦ a.o0) * ((out4P + 1) ↦ a.o1) * ((out4P + 2) ↦ a.o2) * ((out4P + 3) ↦ a.o3)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (curP : ℕ) (inFanP : ℕ)
      (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (state5P : ℕ) (tmp3P : ℕ) (out4P : ℕ)
      (t0' : ℕ) (t1' : ℕ) (t2' : ℕ) (o0' : ℕ) (o1' : ℕ) (o2' : ℕ) (o3' : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
          stkMetaP, stkFanP, stkPathP, a.fanCap, a.pathCap, a.st.steps.length,
          candFP, candPP, state5P, tmp3P, out4P, a.κ, a.Δ, a.ℓ, a.ℓ'] ∧
        r = a.st'.steps.length ∧
        MSVAInv G a.κ a.φ a.e a.x a.ℓ a.st' ∧
        a.st'.steps.length ≤ a.maxCap ∧
        (∀ s ∈ a.st'.steps, s.fan.length ≤ a.fanCap) ∧
        (∀ s ∈ a.st'.steps, s.fullPath.length ≤ a.pathCap) ∧
        a.st'.candF.length ≤ a.fanCap ∧ a.st'.candP.length ≤ a.pathCap⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList a.st'.psi) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list curP (List.replicate a.n 0) *
      Assn.list inFanP (List.replicate a.es.length 0) *
      Assn.list visVP (visVList a.st'.visV) *
      Assn.list visEP (visEList a.st'.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.st'.steps *
      Assn.list candFP (finPad a.fanCap a.st'.candF) *
      Assn.list candPP (finPad a.pathCap a.st'.candP) *
      (state5P ↦ a.st'.candF.length) * ((state5P + 1) ↦ a.st'.candP.length) *
      ((state5P + 2) ↦ a.st'.candPivot.val) * ((state5P + 3) ↦ a.st'.candAlpha) *
      ((state5P + 4) ↦ a.st'.candBeta) *
      (tmp3P ↦ t0') * ((tmp3P + 1) ↦ t1') * ((tmp3P + 2) ↦ t2') *
      (out4P ↦ o0') * ((out4P + 1) ↦ o1') * ((out4P + 2) ↦ o2') * ((out4P + 3) ↦ o3')

private def msvaStepRollbackStmt (zeroP rollbackToP : ℕ) : Stmt :=
  Stmt.assign 33 (.bin .sub (.reg 32) (.const 1)) ;;
  Stmt.call 24 zeroP [.reg 15, .const 0, .reg 30] ;;
  Stmt.call 24 zeroP [.reg 16, .const 0, .reg 31] ;;
  Stmt.call 24 rollbackToP [.reg 0, .reg 3, .reg 7, .reg 8, .reg 9, .reg 10, .reg 11,
    .reg 12, .reg 13, .reg 29, .reg 33, .reg 15, .reg 16, .reg 17] ;;
  Stmt.ret (.reg 33)

private def msvaStepForwardStmt : Stmt :=
  Stmt.assign 34 (.load (.bin .add (.reg 19) (.const 2))) ;;
  Stmt.assign 35 (.load (.bin .add (.reg 19) (.const 3))) ;;
  Stmt.store (.reg 17) (.reg 30) ;;
  Stmt.store (.bin .add (.reg 17) (.const 1)) (.reg 31) ;;
  Stmt.store (.bin .add (.reg 17) (.const 2)) (.reg 25) ;;
  Stmt.store (.bin .add (.reg 17) (.const 3)) (.reg 34) ;;
  Stmt.store (.bin .add (.reg 17) (.const 4)) (.reg 35) ;;
  Stmt.ret (.reg 29)

private theorem msvaStep_rollback_ose {w : ℕ} {p : Program}
    {zeroP rollbackToP : ℕ} {names : List String} (isPriv : ℕ → Bool)
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hroll : OMeets (Oracle.priv isPriv) w p rollbackToP
      (((rollbackToSpec w).withCost fun a _ =>
        (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50).toOSpec Unit))
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e : Fin es.length} {x : Fin n} {ℓ ℓ' fanCap pathCap maxCap : ℕ}
    {st st_arg : MSVAState (Fin n) (Fin es.length)}
    {t0 t1 t2 o0 o1 o2 o3 t0' t1' t2' : ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P : ℕ}
    {z2 : ℕ} {hit : Intersection (Fin n) (Fin es.length)} {c : ℤ}
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hinv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hstep_pre : ∃ delta hit0, msvaStep (EdgeGraph.ofEdgeList es hloop) κ ℓ st ℓ' = .cont st_arg delta hit0)
    (hPlen : st.candP.length = 2 * ℓ)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hlt : st.steps.length < maxCap)
    (hF : ∀ r ∈ st.steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ st.steps, r.fullPath.length ≤ pathCap)
    (hcFcap : st.candF.length ≤ fanCap) (hcPcap : st.candP.length ≤ pathCap)
    (hw : 6 < 2 ^ w)
    (hu : ((walkVerts (EdgeGraph.ofEdgeList es hloop)
        ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
      (EdgeGraph.ofEdgeList es hloop).ends ((st.candP.take ℓ').getLastD st.startEdge))
    (houtF_le : (nextChain (EdgeGraph.ofEdgeList es hloop) κ
        (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
        ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
        (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
        (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan.length ≤ fanCap)
    (houtP_le : (nextChain (EdgeGraph.ofEdgeList es hloop) κ
        (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
        ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
        (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
        (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path.length ≤ pathCap)
    (hscan_res : scanIntersection (EdgeGraph.ofEdgeList es hloop)
        (markVerts st.visV (st.candPivot :: fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF)
          (some st.steps.length))
        (markEdges st.visE (st.candP.take ℓ').tail.dropLast (some st.steps.length))
        ((walkVerts (EdgeGraph.ofEdgeList es hloop)
          ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
          (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot)
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path = some hit)
    (hc : (35 * fanCap + 40 : ℕ) + (35 * pathCap + 40 : ℕ) +
      ((st.steps.length + 1 - hit.stepIdx) * framePot fanCap pathCap + 50 : ℕ) + 40 ≤ c) :
    let G := EdgeGraph.ofEdgeList es hloop
    let k := st.steps.length
    let Pk := st.candP.take ℓ'
    let β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    let α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    let ψ_next := shift st.psi (chainSum st.candF Pk)
    let visV_next := markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some k)
    let visE_next := markEdges st.visE Pk.tail.dropLast (some k)
    let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    let u := (walkVerts G yK Pk.tail).getD (ℓ' - 2) st.candPivot
    let uv := Pk.getLastD st.startEdge
    let recK : StepRecord (Fin n) (Fin es.length) :=
      { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
        truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
    let steps' := st.steps ++ [recK]
    let out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    let a0 : MSVAStepArg := ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ',
      fanCap, pathCap, maxCap, st, st_arg, t0, t1, t2, o0, o1, o2, o3⟩
    let args0 := [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, fanCap, pathCap, k,
      candFP, candPP, state5P, tmp3P, out4P, κ, Δ, ℓ, ℓ']
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, fanCap, pathCap, k,
        candFP, candPP, state5P, tmp3P, out4P, κ, Δ, ℓ, ℓ',
        z2, u.val, uv.val, α_next, β_next, k + 1, out.fan.length, out.path.length,
        hit.stepIdx + 1, 0, 0, 0]
      () c
      [msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps',
       (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
       ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
       ((state5P + 4) ↦ st.candBeta),
       Assn.list headP head, Assn.list nextP next, Assn.list colP (colList ψ_next),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       (tmp3P ↦ t0'), ((tmp3P + 1) ↦ t1'), ((tmp3P + 2) ↦ t2'),
       (out4P ↦ out.fan.length), ((out4P + 1) ↦ out.path.length),
       ((out4P + 2) ↦ out.alpha), ((out4P + 3) ↦ out.beta),
       Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list visVP (visVList visV_next),
       Assn.list visEP (visEList visE_next),
       Assn.list candFP (finPad fanCap out.fan),
       Assn.list candPP (finPad pathCap out.path)]
      (msvaStepRollbackStmt zeroP rollbackToP)
      (fun o _ ds' => ⌜ds' = ()⌝ * (msvaStepSpec w).post a0 args0 o.value) := by
  dsimp only [msvaStepRollbackStmt]
  set G := EdgeGraph.ofEdgeList es hloop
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
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
      truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
  set steps' := st.steps ++ [recK]
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  have hnotlt : ¬ st.candP.length < 2 * ℓ := by omega
  have hne_fail := lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2
  set j := hit.stepIdx
  have hj_lt : j < steps'.length := by
    by_contra hge
    have hfail_eq : msvaStep G κ ℓ st ℓ' =
        .fail (st.stepCount + st.candF.length + Pk.length + 1 +
          out.steps + out.fan.length + out.path.length + 1) := by
      unfold msvaStep
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      rw [show scanIntersection G visV_next visE_next u out.fan out.path = some hit from hscan_res]
      dsimp only
      rw [dite_eq_right_iff.mpr fun h => absurd h hge]
    exact hne_fail _ hfail_eq
  let dropped := steps'.drop j
  let recJ := steps'[j]'hj_lt
  let st' : MSVAState (Fin n) (Fin es.length) :=
    { startEdge := st.startEdge
      steps := steps'.take j
      candF := recJ.fan
      candPivot := recJ.pivot
      candP := recJ.fullPath
      candAlpha := recJ.alpha
      candBeta := recJ.beta
      psi := shift ψ_next (tailChain dropped).reverse
      visV := dropped.foldl
        (fun acc r => markVerts acc (r.pivot :: fanLeaves G r.pivot r.fan) none) visV_next
      visE := dropped.foldl
        (fun acc r => markEdges acc r.path.tail.dropLast none) visE_next
      stepCount := st.stepCount + st.candF.length + Pk.length + 1 +
        out.steps + out.fan.length + out.path.length + 1 + (tailChain dropped).length +
        dropped.foldl (fun acc r => acc + r.fan.length + r.path.length) 0 + 1 }
  have hmsva : msvaStep G κ ℓ st ℓ' = .cont st' ((j : ℤ) - (k : ℤ)) (some hit) := by
    unfold msvaStep
    rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    rw [show scanIntersection G visV_next visE_next u out.fan out.path = some hit from hscan_res]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hj_lt)]
  have hinv' : MSVAInv G κ φ e x ℓ st' := lemma_5_6_step hκ hμ hinv hℓ hℓ'1 hℓ'2 hmsva
  have hst_eq : st_arg = st' := by
    obtain ⟨d0, h0, hmsva0⟩ := hstep_pre
    rw [hmsva] at hmsva0
    injection hmsva0 with h1 _ _
    exact h1.symm
  have hsteps'_len : steps'.length = k + 1 := by simp [steps', k]
  have hst'_len : st_arg.steps.length = j := by rw [hst_eq]; dsimp only [st']; rw [List.length_take]; omega
  have hvalid' : ValidSteps hloop κ φ e x ℓ steps' := by
    intro r hr
    by_cases hrk : r < k
    · have h1 : steps'.take r = st.steps.take r := by
        dsimp only [steps']; rw [List.take_append_of_le_length (by omega)]
      have h2 : steps'[r]'hr = st.steps[r]'hrk := by
        dsimp only [steps']; rw [List.getElem_append_left hrk]
      rw [h1, h2]; exact hinv.hsteps r hrk
    · have hr_eq : r = k := by omega
      subst hr_eq
      have h1 : steps'.take k = st.steps := by simp [steps', k]
      have h2 : steps'[k]'hr = recK := by simp [steps', k]
      rw [h1, h2]; exact ⟨hinv.hcand, hPlen, hℓ'1, hℓ'2, rfl⟩
  have hF' : ∀ s ∈ steps', s.fan.length ≤ fanCap := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hF s hs
    · rw [List.mem_singleton.mp hs]; exact hcFcap
  have hP' : ∀ s ∈ steps', s.fullPath.length ≤ pathCap := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hP s hs
    · rw [List.mem_singleton.mp hs]; exact hcPcap
  have hψ_next_steps' : ψ_next = shift φ (chainOfSteps e steps') := by
    have h2 := (shift_chainSum_step_eq hinv.hcand hPlen (by omega) hℓ'1 hℓ'2).2
    simpa [ψ_next, hinv.hpsi, steps', recK, Pk] using h2
  have houtF_pad : (finPad fanCap out.fan).length = fanCap := length_finPad houtF_le
  have houtP_pad : (finPad pathCap out.path).length = pathCap := length_finPad houtP_le
  have hzeroF : zeroSliceList (finPad fanCap out.fan) 0 out.fan.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all houtF_le
  have hzeroP : zeroSliceList (finPad pathCap out.path) 0 out.path.length = List.replicate pathCap 0 :=
    zeroSliceList_finPad_all houtP_le
  have hpc1 : 1 ≤ pathCap := by omega
  sep_step
  sep_step from (finPad fanCap out.fan, 0, out.fan.length)
  sep_step from (finPad pathCap out.path, 0, out.path.length)
  sep_apply (congrArg (Assn.list candFP) hzeroF)
  sep_apply (congrArg (Assn.list candPP) hzeroP)
  sep_apply (congrArg (Assn.list colP) (congrArg colList hψ_next_steps'))
  sep_step from ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, steps', j,
    visV_next, visE_next, st.candF.length, st.candP.length, st.candPivot.val,
    st.candAlpha, st.candBeta⟩
  have hroll_dite :
      (if h : j < steps'.length then
        let sr := steps'[j]'h
        Assn.list eP (edgeCells (toNatEdges es)) *
        Assn.list colP (colList (shift φ (chainOfSteps e (steps'.take j)))) *
        Assn.list visVP (visVList ((steps'.drop j).foldl
          (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV_next)) *
        Assn.list visEP (visEList ((steps'.drop j).foldl
          (fun acc s => markEdges acc s.path.tail.dropLast none) visE_next)) *
        msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps'.take j) *
        Assn.list candFP (finPad fanCap sr.fan) *
        Assn.list candPP (finPad pathCap sr.fullPath) *
        (state5P ↦ sr.fan.length) * ((state5P + 1) ↦ sr.fullPath.length) *
        ((state5P + 2) ↦ sr.pivot.val) * ((state5P + 3) ↦ sr.alpha) * ((state5P + 4) ↦ sr.beta)
      else Assn.emp) =
      (Assn.list eP (edgeCells (toNatEdges es)) *
       Assn.list colP (colList st_arg.psi) *
       Assn.list visVP (visVList st_arg.visV) *
       Assn.list visEP (visEList st_arg.visE) *
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap st_arg.steps *
       Assn.list candFP (finPad fanCap st_arg.candF) *
       Assn.list candPP (finPad pathCap st_arg.candP) *
       (state5P ↦ st_arg.candF.length) * ((state5P + 1) ↦ st_arg.candP.length) *
       ((state5P + 2) ↦ st_arg.candPivot.val) * ((state5P + 3) ↦ st_arg.candAlpha) *
       ((state5P + 4) ↦ st_arg.candBeta)) := by
    rw [dite_eq_left_of_eq_true (eq_true hj_lt), hst_eq]
    have hpsi' : shift φ (chainOfSteps e (steps'.take j)) = st'.psi := hinv'.hpsi.symm
    rw [hpsi']
  sep_apply hroll_dite
  sep_run
  · rw [hsteps'_len]
    push_cast at hc ⊢
    omega
  · rw [hst_eq]; intro s hs; exact hF' s (List.mem_of_mem_take hs)
  · rw [hst_eq]; intro s hs; exact hP' s (List.mem_of_mem_take hs)
  · rw [hst_eq]; exact hF' _ (List.getElem_mem hj_lt)
  · rw [hst_eq]; exact hP' _ (List.getElem_mem hj_lt)

private theorem msvaStep_forward_ose {w : ℕ} {p : Program}
    {names : List String} (isPriv : ℕ → Bool)
    {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {head next : List ℕ} {Δ μ κ : ℕ} {φ : Fin es.length → Option ℕ}
    {e : Fin es.length} {x : Fin n} {ℓ ℓ' fanCap pathCap maxCap : ℕ}
    {st st_arg : MSVAState (Fin n) (Fin es.length)}
    {t0 t1 t2 o0 o1 o2 o3 t0' t1' t2' : ℕ}
    {eP headP nextP colP usedP curP inFanP visVP visEP stkMetaP stkFanP stkPathP
      candFP candPP state5P tmp3P out4P : ℕ}
    {z2 : ℕ} {c : ℤ}
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hinv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hstep_pre : ∃ delta hit0, msvaStep (EdgeGraph.ofEdgeList es hloop) κ ℓ st ℓ' = .cont st_arg delta hit0)
    (hPlen : st.candP.length = 2 * ℓ)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hlt : st.steps.length < maxCap)
    (hF : ∀ r ∈ st.steps, r.fan.length ≤ fanCap)
    (hP : ∀ r ∈ st.steps, r.fullPath.length ≤ pathCap)
    (hcFcap : st.candF.length ≤ fanCap) (hcPcap : st.candP.length ≤ pathCap)
    (hw : 6 < 2 ^ w)
    (hu : ((walkVerts (EdgeGraph.ofEdgeList es hloop)
        ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
      (EdgeGraph.ofEdgeList es hloop).ends ((st.candP.take ℓ').getLastD st.startEdge))
    (houtF_le : (nextChain (EdgeGraph.ofEdgeList es hloop) κ
        (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
        ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
        (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
        (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan.length ≤ fanCap)
    (houtP_le : (nextChain (EdgeGraph.ofEdgeList es hloop) κ
        (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
        ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
        (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
        (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path.length ≤ pathCap)
    (hscan_res : scanIntersection (EdgeGraph.ofEdgeList es hloop)
        (markVerts st.visV (st.candPivot :: fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF)
          (some st.steps.length))
        (markEdges st.visE (st.candP.take ℓ').tail.dropLast (some st.steps.length))
        ((walkVerts (EdgeGraph.ofEdgeList es hloop)
          ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
          (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot)
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path = none)
    (hc : (60 : ℤ) ≤ c) :
    let G := EdgeGraph.ofEdgeList es hloop
    let k := st.steps.length
    let Pk := st.candP.take ℓ'
    let β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    let α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    let ψ_next := shift st.psi (chainSum st.candF Pk)
    let visV_next := markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some k)
    let visE_next := markEdges st.visE Pk.tail.dropLast (some k)
    let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    let u := (walkVerts G yK Pk.tail).getD (ℓ' - 2) st.candPivot
    let uv := Pk.getLastD st.startEdge
    let recK : StepRecord (Fin n) (Fin es.length) :=
      { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
        truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
    let steps' := st.steps ++ [recK]
    let out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    let a0 : MSVAStepArg := ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ',
      fanCap, pathCap, maxCap, st, st_arg, t0, t1, t2, o0, o1, o2, o3⟩
    let args0 := [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
      stkMetaP, stkFanP, stkPathP, fanCap, pathCap, k,
      candFP, candPP, state5P, tmp3P, out4P, κ, Δ, ℓ, ℓ']
    OSE (Oracle.priv isPriv) w p names
      [eP, headP, nextP, colP, usedP, curP, inFanP, visVP, visEP,
        stkMetaP, stkFanP, stkPathP, fanCap, pathCap, k,
        candFP, candPP, state5P, tmp3P, out4P, κ, Δ, ℓ, ℓ',
        z2, u.val, uv.val, α_next, β_next, k + 1, out.fan.length, out.path.length,
        0, 0, 0, 0]
      () c
      [msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap steps',
       (state5P ↦ st.candF.length), ((state5P + 1) ↦ st.candP.length),
       ((state5P + 2) ↦ st.candPivot.val), ((state5P + 3) ↦ st.candAlpha),
       ((state5P + 4) ↦ st.candBeta),
       Assn.list headP head, Assn.list nextP next, Assn.list colP (colList ψ_next),
       Assn.list usedP (List.replicate (κ + 1) 0),
       Assn.list curP (List.replicate n 0),
       Assn.list inFanP (List.replicate es.length 0),
       (tmp3P ↦ t0'), ((tmp3P + 1) ↦ t1'), ((tmp3P + 2) ↦ t2'),
       (out4P ↦ out.fan.length), ((out4P + 1) ↦ out.path.length),
       ((out4P + 2) ↦ out.alpha), ((out4P + 3) ↦ out.beta),
       Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list visVP (visVList visV_next),
       Assn.list visEP (visEList visE_next),
       Assn.list candFP (finPad fanCap out.fan),
       Assn.list candPP (finPad pathCap out.path)]
      msvaStepForwardStmt
      (fun o _ ds' => ⌜ds' = ()⌝ * (msvaStepSpec w).post a0 args0 o.value) := by
  dsimp only [msvaStepForwardStmt]
  set G := EdgeGraph.ofEdgeList es hloop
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
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
      truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
  set steps' := st.steps ++ [recK]
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  have hnotlt : ¬ st.candP.length < 2 * ℓ := by omega
  have hne_fail := lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2
  set yTilde := (fanLeaves G u out.fan).getLastD u
  set vEndP := (walkVerts G yTilde out.path.tail).getLastD yTilde
  have hnot_bad : ¬ (2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧ vEndP = u) := by
    intro hbad
    have hfail_eq : msvaStep G κ ℓ st ℓ' =
        .fail (st.stepCount + st.candF.length + Pk.length + 1 +
          out.steps + out.fan.length + out.path.length + 1) := by
      unfold msvaStep
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      rw [show scanIntersection G visV_next visE_next u out.fan out.path = none from hscan_res]
      dsimp only
      rw [ite_eq_left_iff.mpr fun h => absurd hbad h]
    exact hne_fail _ hfail_eq
  let st' : MSVAState (Fin n) (Fin es.length) :=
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
      stepCount := st.stepCount + st.candF.length + Pk.length + 1 +
        out.steps + out.fan.length + out.path.length + 1 }
  have hmsva : msvaStep G κ ℓ st ℓ' = .cont st' 1 none := by
    unfold msvaStep
    rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hu)]
    rw [show scanIntersection G visV_next visE_next u out.fan out.path = none from hscan_res]
    dsimp only
    rw [ite_eq_right_iff.mpr fun h => absurd h hnot_bad]
  have hinv' : MSVAInv G κ φ e x ℓ st' := lemma_5_6_step hκ hμ hinv hℓ hℓ'1 hℓ'2 hmsva
  have hst_eq : st_arg = st' := by
    obtain ⟨d0, h0, hmsva0⟩ := hstep_pre
    rw [hmsva] at hmsva0
    injection hmsva0 with h1 _ _
    exact h1.symm
  have hst'_len : st_arg.steps.length = k + 1 := by rw [hst_eq]; simp [st', steps', k]
  have hF' : ∀ s ∈ steps', s.fan.length ≤ fanCap := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hF s hs
    · rw [List.mem_singleton.mp hs]; exact hcFcap
  have hP' : ∀ s ∈ steps', s.fullPath.length ≤ pathCap := by
    intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · exact hP s hs
    · rw [List.mem_singleton.mp hs]; exact hcPcap
  sep_step; sep_step
  subst x_1 x_2
  sep_apply (congrArg (Assn.list colP) (congrArg colList (show ψ_next = st_arg.psi by rw [hst_eq])))
  sep_apply (congrArg (Assn.list visVP) (congrArg visVList (show visV_next = st_arg.visV by rw [hst_eq])))
  sep_apply (congrArg (Assn.list visEP) (congrArg visEList (show visE_next = st_arg.visE by rw [hst_eq])))
  sep_apply (congrArg (msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap)
    (show steps' = st_arg.steps by rw [hst_eq]))
  sep_apply (congrArg (Assn.list candFP) (congrArg (finPad fanCap) (show out.fan = st_arg.candF by rw [hst_eq])))
  sep_apply (congrArg (Assn.list candPP) (congrArg (finPad pathCap) (show out.path = st_arg.candP by rw [hst_eq])))
  sep_run
  rw [hst_eq]
  refine (Assn.mul_le_mul_of_le (Assn.credits_le_gc (by omega)) le_rfl).trans (le_of_eq (mul_comm _ _))

private theorem msvaStep_some_hit_len {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {μ κ : ℕ} {φ : Fin es.length → Option ℕ} {e : Fin es.length} {x : Fin n}
    {ℓ ℓ' : ℕ} {st st_arg : MSVAState (Fin n) (Fin es.length)}
    {hit : Intersection (Fin n) (Fin es.length)}
    (hκ : ∀ z : Fin n, (EdgeGraph.ofEdgeList es hloop).deg z + μ ≤ κ)
    (hμ : ∀ u v : Fin n, (EdgeGraph.ofEdgeList es hloop).mult u v ≤ μ)
    (hinv : MSVAInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ st)
    (hstep_pre : ∃ delta hit0, msvaStep (EdgeGraph.ofEdgeList es hloop) κ ℓ st ℓ' = .cont st_arg delta hit0)
    (hnotlt : ¬ st.candP.length < 2 * ℓ) (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hu : ((walkVerts (EdgeGraph.ofEdgeList es hloop)
        ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
      (EdgeGraph.ofEdgeList es hloop).ends ((st.candP.take ℓ').getLastD st.startEdge))
    (hscan_res : scanIntersection (EdgeGraph.ofEdgeList es hloop)
        (markVerts st.visV (st.candPivot :: fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF)
          (some st.steps.length))
        (markEdges st.visE (st.candP.take ℓ').tail.dropLast (some st.steps.length))
        ((walkVerts (EdgeGraph.ofEdgeList es hloop)
          ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
          (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot)
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path = some hit) :
    hit.stepIdx < st.steps.length + 1 ∧ st_arg.steps.length = hit.stepIdx := by
  set G := EdgeGraph.ofEdgeList es hloop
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
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
      truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  have hj_lt : hit.stepIdx < (st.steps ++ [recK]).length := by
    by_contra hge
    have hfail_eq : msvaStep G κ ℓ st ℓ' =
        .fail (st.stepCount + st.candF.length + Pk.length + 1 +
          out.steps + out.fan.length + out.path.length + 1) := by
      unfold msvaStep
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt]
      dsimp only
      rw [dite_eq_left_of_eq_true (eq_true hu)]
      rw [show scanIntersection G visV_next visE_next u out.fan out.path = some hit from hscan_res]
      dsimp only
      rw [dite_eq_right_iff.mpr fun h => absurd h hge]
    exact lemma_5_5 hκ hμ hinv hℓ hℓ'1 hℓ'2 _ hfail_eq
  have hlen_app : (st.steps ++ [recK]).length = k + 1 := by simp [k]
  refine ⟨by omega, ?_⟩
  obtain ⟨d0, h0, hmsva0⟩ := hstep_pre
  unfold msvaStep at hmsva0
  rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt] at hmsva0
  dsimp only at hmsva0
  rw [dite_eq_left_of_eq_true (eq_true hu)] at hmsva0
  rw [show scanIntersection G visV_next visE_next u out.fan out.path = some hit from hscan_res] at hmsva0
  dsimp only at hmsva0
  rw [dite_eq_left_of_eq_true (eq_true hj_lt)] at hmsva0
  injection hmsva0 with h1 _ _
  rw [← h1]
  simp only [List.length_take, List.length_append, List.length_singleton]
  omega

private theorem msvaStep_none_len {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es}
    {κ : ℕ} {ℓ ℓ' : ℕ} {st st_arg : MSVAState (Fin n) (Fin es.length)}
    (hstep_pre : ∃ delta hit0, msvaStep (EdgeGraph.ofEdgeList es hloop) κ ℓ st ℓ' = .cont st_arg delta hit0)
    (hnotlt : ¬ st.candP.length < 2 * ℓ)
    (hu : ((walkVerts (EdgeGraph.ofEdgeList es hloop)
        ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
      (EdgeGraph.ofEdgeList es hloop).ends ((st.candP.take ℓ').getLastD st.startEdge))
    (hscan_res : scanIntersection (EdgeGraph.ofEdgeList es hloop)
        (markVerts st.visV (st.candPivot :: fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF)
          (some st.steps.length))
        (markEdges st.visE (st.candP.take ℓ').tail.dropLast (some st.steps.length))
        ((walkVerts (EdgeGraph.ofEdgeList es hloop)
          ((fanLeaves (EdgeGraph.ofEdgeList es hloop) st.candPivot st.candF).getLastD st.candPivot)
          (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot)
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).fan
        (nextChain (EdgeGraph.ofEdgeList es hloop) κ
          (shift st.psi (chainSum st.candF (st.candP.take ℓ')))
          ((st.candP.take ℓ').getLastD st.startEdge) hu ℓ
          (if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha)
          (if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta)).path = none) :
    st_arg.steps.length = st.steps.length + 1 := by
  set G := EdgeGraph.ofEdgeList es hloop
  set Pk := st.candP.take ℓ'
  set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
  set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
  set ψ_next := shift st.psi (chainSum st.candF Pk)
  set visV_next := markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some st.steps.length)
  set visE_next := markEdges st.visE Pk.tail.dropLast (some st.steps.length)
  set yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
  set u := (walkVerts G yK Pk.tail).getD (ℓ' - 2) st.candPivot
  set uv := Pk.getLastD st.startEdge
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  obtain ⟨d0, h0, hmsva0⟩ := hstep_pre
  unfold msvaStep at hmsva0
  rw [ite_eq_right_iff.mpr fun h => absurd h hnotlt] at hmsva0
  dsimp only at hmsva0
  rw [dite_eq_left_of_eq_true (eq_true hu)] at hmsva0
  rw [show scanIntersection G visV_next visE_next u out.fan out.path = none from hscan_res] at hmsva0
  dsimp only at hmsva0
  by_cases hbad : 2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧
      (walkVerts G ((fanLeaves G u out.fan).getLastD u) out.path.tail).getLastD
        ((fanLeaves G u out.fan).getLastD u) = u
  · rw [ite_eq_left_iff.mpr fun h => absurd hbad h] at hmsva0; cases hmsva0
  · rw [ite_eq_right_iff.mpr fun h => absurd h hbad] at hmsva0
    injection hmsva0 with h1 _ _
    rw [← h1]; simp

private theorem msvaStepProg_omeets {w : ℕ} {p : Program}
    {f commitP nextChainP scanP zeroP rollbackToP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaStepProg commitP nextChainP scanP zeroP rollbackToP))
    (hcommit : OMeets (Oracle.priv isPriv) w p commitP
      (((msvaCommitCandSpec w).withCost fun a _ => msvaCommitCost a.fanCap a.pathCap).toOSpec Unit))
    (hnext : OMeets (Oracle.priv isPriv) w p nextChainP
      (((nextChainSpec w).withCost fun a _ => nextChainCost a.Δ a.κ a.ℓ).toOSpec Unit))
    (hscan : OMeets (Oracle.priv isPriv) w p scanP
      (((scanIntersectionSpec w).withCost fun a _ =>
        scanIntersectionCost a.F.length a.P.length).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hroll : OMeets (Oracle.priv isPriv) w p rollbackToP
      (((rollbackToSpec w).withCost fun a _ =>
        (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ', fanCap, pathCap, maxCap, st, st_arg,
      t0, t1, t2, o0, o1, o2, o3⟩
    with hinc hdeg hκ hμ hinv hstep_pre hPlen hℓ hℓ'1 hℓ'2 hlt hF hP hcFcap hcPcap hfc1 hΔcap h2ℓcap
      hm_lt hκ_lt hfc_lt hpc_lt hmax_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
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
  set recK : StepRecord (Fin n) (Fin es.length) :=
    { fan := st.candF, pivot := st.candPivot, path := Pk, fullPath := st.candP,
      truncLen := ℓ', alpha := st.candAlpha, beta := st.candBeta }
  set steps' := st.steps ++ [recK]
  have hnotlt : ¬ st.candP.length < 2 * ℓ := by omega
  obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, hα_not_v, hβ_not_u, _, _, _, _, _, _, _⟩ :=
    lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hnotlt
  set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
  obtain ⟨hFtilde, _, _, _, _, hPne_t, _, hPlen_t, _, _⟩ :=
    lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
  have houtF_pos : 1 ≤ out.fan.length := List.length_pos_iff.mpr hFtilde.1.nonempty
  have houtF_le : out.fan.length ≤ fanCap :=
    (fan_length_le_deg hFtilde.1.nodup hFtilde.2).trans ((hdeg u).trans hΔcap)
  have houtP_pos : 1 ≤ out.path.length := List.length_pos_iff.mpr hPne_t
  have houtP_le : out.path.length ≤ pathCap := hPlen_t.trans h2ℓcap
  have houtF_pad : (finPad fanCap out.fan).length = fanCap := length_finPad houtF_le
  have houtP_pad : (finPad pathCap out.path).length = pathCap := length_finPad houtP_le
  have houtF_inc : ∀ e' ∈ out.fan, u ∈ G.ends e' := fun e' he' => hFtilde.2 e' he'
  have hout_walk := nextChain_walk_mem hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
  have hpc1 : 1 ≤ pathCap := by omega
  have hscan_le : scanIntersectionCost out.fan.length out.path.length ≤
      scanIntersectionCost fanCap pathCap := by
    unfold scanIntersectionCost; omega
  -- Step through `commitP`, reading `out4[0..3]`, `nextChainP`, and `scanP`.
  sep_step from ⟨n, es, hloop, κ, φ, e, x, ℓ, ℓ', fanCap, pathCap, maxCap, st, o0, o1, o2, o3⟩
  sep_step; sep_step; sep_step; sep_step
  subst hu_1 huv_1 halphaNext hbetaNext
  sep_step
  sep_step from ⟨n, es, hloop, head, next, Δ, μ, κ, ψ_next, uv, u, hu, ℓ, α_next, β_next,
    fanCap, pathCap, t0, t1, t2, u.val, uv.val, α_next, β_next⟩
  sep_step; sep_step
  subst hnfLen hnpLen
  sep_step from ⟨n, es, hloop, visV_next, visE_next, out.fan, out.path, fanCap, pathCap, u⟩
  cases ds
  cases hscan_res : scanIntersection G visV_next visE_next u out.fan out.path with
  | some hit =>
    have htag_eq : hitTag = hit.stepIdx + 1 := by rw [hhitTag, hscan_res]; rfl
    obtain ⟨hj_lt, hst'_len⟩ :=
      msvaStep_some_hit_len hκ hμ hinv hstep_pre hnotlt hℓ hℓ'1 hℓ'2 hu hscan_res
    sep_step
    · rw [htag_eq]
      refine msvaStep_rollback_ose isPriv hzero hroll hκ hμ hinv hstep_pre hPlen
        hℓ hℓ'1 hℓ'2 hlt hF hP hcFcap hcPcap hw hu houtF_le houtP_le hscan_res ?_
      have hring : (k + 1 - hit.stepIdx : ℕ) * framePot fanCap pathCap +
          hit.stepIdx * framePot fanCap pathCap =
          k * framePot fanCap pathCap + framePot fanCap pathCap := by
        rw [← Nat.add_mul, show k + 1 - hit.stepIdx + hit.stepIdx = k + 1 by omega,
          Nat.add_mul, one_mul]
      have hle_net : hit.stepIdx * framePot fanCap pathCap ≤
          msvaStepAmortCost Δ κ ℓ fanCap pathCap + k * framePot fanCap pathCap := by
        have : hit.stepIdx * framePot fanCap pathCap ≤ k * framePot fanCap pathCap :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      have hnet_eq : msvaStepNetCost ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ',
          fanCap, pathCap, maxCap, st, st_arg, t0, t1, t2, o0, o1, o2, o3⟩ =
          msvaStepAmortCost Δ κ ℓ fanCap pathCap + k * framePot fanCap pathCap -
          hit.stepIdx * framePot fanCap pathCap := by
        unfold msvaStepNetCost; dsimp only; rw [hst'_len]
      have hnet_z : (msvaStepNetCost ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ',
          fanCap, pathCap, maxCap, st, st_arg, t0, t1, t2, o0, o1, o2, o3⟩ : ℤ) =
          (msvaStepAmortCost Δ κ ℓ fanCap pathCap : ℤ) + ((k * framePot fanCap pathCap : ℕ) : ℤ) -
          ((hit.stepIdx * framePot fanCap pathCap : ℕ) : ℤ) := by
        rw [hnet_eq]; omega
      have hpot_z : (((k + 1 - hit.stepIdx) * framePot fanCap pathCap : ℕ) : ℤ) =
          ((k * framePot fanCap pathCap : ℕ) : ℤ) + (framePot fanCap pathCap : ℤ) -
          ((hit.stepIdx * framePot fanCap pathCap : ℕ) : ℤ) := by omega
      rw [hnet_z]
      push_cast
      rw [show ((k + 1 - hit.stepIdx : ℕ) : ℤ) * (framePot fanCap pathCap : ℤ) =
          (((k + 1 - hit.stepIdx) * framePot fanCap pathCap : ℕ) : ℤ) by push_cast; rfl, hpot_z]
      unfold msvaStepAmortCost; push_cast; omega
  | none =>
    have htag_eq : hitTag = 0 := by rw [hhitTag, hscan_res]; rfl
    have hst'_len : st_arg.steps.length = k + 1 :=
      msvaStep_none_len hstep_pre hnotlt hu hscan_res
    sep_step
    rw [htag_eq]
    refine msvaStep_forward_ose isPriv hκ hμ hinv hstep_pre hPlen
      hℓ hℓ'1 hℓ'2 hlt hF hP hcFcap hcPcap hw hu houtF_le houtP_le hscan_res ?_
    have hring : (k + 1) * framePot fanCap pathCap =
        k * framePot fanCap pathCap + framePot fanCap pathCap := by
      rw [Nat.add_mul, one_mul]
    have hnet_eq : msvaStepNetCost ⟨n, es, hloop, head, next, Δ, μ, κ, φ, e, x, ℓ, ℓ',
        fanCap, pathCap, maxCap, st, st_arg, t0, t1, t2, o0, o1, o2, o3⟩ =
        msvaCommitCost fanCap pathCap + nextChainCost Δ κ ℓ +
        scanIntersectionCost fanCap pathCap + 35 * fanCap + 35 * pathCap + 400 := by
      unfold msvaStepNetCost msvaStepAmortCost; dsimp only
      rw [hst'_len, hring, show st.steps.length = k from rfl]
      omega
    rw [hnet_eq]; push_cast; omega

theorem msvaStepProg_meetsPriv {w : ℕ} {p : Program}
    {f commitP nextChainP scanP zeroP rollbackToP : ℕ}
    (hp : p.procs[f]? = some (msvaStepProg commitP nextChainP scanP zeroP rollbackToP))
    (hcommit : MeetsPriv w p commitP ((msvaCommitCandSpec w).withCost fun a _ =>
      msvaCommitCost a.fanCap a.pathCap))
    (hnext : MeetsPriv w p nextChainP ((nextChainSpec w).withCost fun a _ =>
      nextChainCost a.Δ a.κ a.ℓ))
    (hscan : MeetsPriv w p scanP ((scanIntersectionSpec w).withCost fun a _ =>
      scanIntersectionCost a.F.length a.P.length))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hroll : MeetsPriv w p rollbackToP ((rollbackToSpec w).withCost fun a _ =>
      (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50)) :
    MeetsPriv w p f ((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a) :=
  fun isPriv => msvaStepProg_omeets isPriv hp (hcommit isPriv) (hnext isPriv) (hscan isPriv)
    (hzero isPriv) (hroll isPriv)

theorem msvaStepProg_meets {w : ℕ} {p : Program}
    {f commitP nextChainP scanP zeroP rollbackToP : ℕ}
    (hp : p.procs[f]? = some (msvaStepProg commitP nextChainP scanP zeroP rollbackToP))
    (hcommit : Meets w p commitP ((msvaCommitCandSpec w).withCost fun a _ =>
      msvaCommitCost a.fanCap a.pathCap))
    (hnext : Meets w p nextChainP ((nextChainSpec w).withCost fun a _ =>
      nextChainCost a.Δ a.κ a.ℓ))
    (hscan : Meets w p scanP ((scanIntersectionSpec w).withCost fun a _ =>
      scanIntersectionCost a.F.length a.P.length))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hroll : Meets w p rollbackToP ((rollbackToSpec w).withCost fun a _ =>
      (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50)) :
    Meets w p f ((msvaStepSpec w).withCost fun a _ => msvaStepNetCost a) :=
  meets_iff_omeets_none.mpr <|
    msvaStepProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hcommit)
      (meets_iff_omeets_none.mp hnext) (meets_iff_omeets_none.mp hscan)
      (meets_iff_omeets_none.mp hzero) (meets_iff_omeets_none.mp hroll)

end Vizing.MSVAProg
