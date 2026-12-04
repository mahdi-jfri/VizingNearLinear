module

public import Vizing.MSVA.Properties
public import Vizing.MSVAProg.ColorScan
public import Vizing.MSVAProg.MSVAStackProg

/-!
# MSVA Stack Rollback, Post-Augment Cleanup, and Augmentation Programs

This file implements and verifies the four stack-draining and coloring-augmentation procedures
built on `MSVAStackProg`:

* `rollbackToProg`: pops stack frames `top - 1` down to `target + 1` via `popFrameUnshiftProg`,
  then pops `target` via `popFrameRestoreProg`, restoring `col`, `visV`, `visE`, `candF`, `candP`,
  and `out5` to the rolled-back MSVA state.
* `rollbackAllProg`: pops all stack frames `top - 1` down to `0` via `popFrameUnshiftProg`,
  restoring `col` to `colList φ` and zeroing `visV`, `visE`, and all stack memory (used on timeout).
* `cleanAllFramesProg`: pops all stack frames `top - 1` down to `0` via `popFrameCleanOnlyProg`,
  clearing `visV`, `visE`, and all stack memory without modifying `col` (used after `.done`).
* `msvaAugmentProg`: when `st.candP.length < 2 * ℓ`, shifts `candF` and `candP` into `col`,
  picks the minimum common missing color `c` at the endpoints of `End(candP)` via
  `findCommonMissing`, colors `End(candP)` with `c`, zeroes `candF`/`candP`, and drains the
  stack via `cleanAllFramesProg`.
-/

@[expose] public section

open WordRAM WordRAM.Sep WordRAM.Std Vizing.MSVA

namespace Vizing.MSVAProg

/-! ### 1. Pure stack-unshifting and visited-clearing lemmas -/

/-- Uniform frame-validity bundle for a list of committed steps `steps` relative to `(φ, e, x, ℓ)`.
This holds directly for `st.steps` under `MSVAInv` and for `steps' = st.steps ++ [recK]` right
before rollback in `msvaStep`. -/
def ValidSteps {n : ℕ} {es : List (Fin n × Fin n)} (hloop : IsLoopless es) (κ : ℕ)
    (φ : Fin es.length → Option ℕ) (e : Fin es.length) (x : Fin n) (ℓ : ℕ)
    (steps : List (StepRecord (Fin n) (Fin es.length))) : Prop :=
  let G := EdgeGraph.ofEdgeList es hloop
  ∀ (r : ℕ) (hr : r < steps.length),
    let sr := steps[r]
    CandInv G κ φ e x ℓ (steps.take r) sr.fan sr.pivot sr.fullPath sr.alpha sr.beta ∧
    sr.fullPath.length = 2 * ℓ ∧
    ℓ ≤ sr.truncLen ∧ sr.truncLen < 2 * ℓ ∧
    sr.path = sr.fullPath.take sr.truncLen

theorem validSteps_take {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {κ : ℕ}
    {φ : Fin es.length → Option ℕ} {e : Fin es.length} {x : Fin n} {ℓ : ℕ}
    {steps : List (StepRecord (Fin n) (Fin es.length))}
    (hv : ValidSteps hloop κ φ e x ℓ steps) (k : ℕ) :
    ValidSteps hloop κ φ e x ℓ (steps.take k) := by
  intro r hr
  have hr_lt : r < k ∧ r < steps.length := by simp only [List.length_take] at hr; omega
  have h1 := hv r hr_lt.2
  have hget : (steps.take k)[r]'hr = steps[r]'hr_lt.2 := List.getElem_take
  have htake : (steps.take k).take r = steps.take r := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  simpa only [hget, htake] using h1

/-- Shifting `shift φ (chainOfSteps e (pre ++ [sr]))` back by `sr.path.reverse` then
`sr.fan.reverse` restores `shift φ (chainOfSteps e pre)`. -/
theorem step_unshift_eq {n : ℕ} {es : List (Fin n × Fin n)} {hloop : IsLoopless es} {κ : ℕ}
    {φ : Fin es.length → Option ℕ} {e : Fin es.length} {x : Fin n} {ℓ : ℕ}
    {pre : List (StepRecord (Fin n) (Fin es.length))}
    {sr : StepRecord (Fin n) (Fin es.length)}
    (hcand : CandInv (EdgeGraph.ofEdgeList es hloop) κ φ e x ℓ pre
      sr.fan sr.pivot sr.fullPath sr.alpha sr.beta)
    (hfull : sr.fullPath.length = 2 * ℓ) (_hℓ : 1 ≤ ℓ)
    (htr1 : ℓ ≤ sr.truncLen) (htr2 : sr.truncLen < 2 * ℓ)
    (hpath : sr.path = sr.fullPath.take sr.truncLen) :
    let ψ_pre := shift φ (chainOfSteps e pre)
    let ψ_post := shift φ (chainOfSteps e (pre ++ [sr]))
    ψ_post = shift (shift ψ_pre sr.fan) sr.path ∧
    shift (shift ψ_post sr.path.reverse) sr.fan.reverse = ψ_pre ∧
    sr.fan.Nodup ∧ sr.path.Nodup ∧
    1 ≤ sr.fan.length ∧ 1 ≤ sr.truncLen ∧ sr.truncLen ≤ sr.fullPath.length ∧
    (∀ e' : Fin es.length, ψ_post e' ≠ some 0) ∧
    (∀ e' : Fin es.length, shift ψ_post sr.path.reverse e' ≠ some 0) := by
  set G := EdgeGraph.ofEdgeList es hloop
  set ψ_pre := shift φ (chainOfSteps e pre)
  set ψ_post := shift φ (chainOfSteps e (pre ++ [sr]))
  have hFne : sr.fan ≠ [] := hcand.hF.1.nonempty
  have hFnd : sr.fan.Nodup := hcand.hF.1.nodup
  have htr_pos : 1 ≤ sr.truncLen := by omega
  have htr_le : sr.truncLen ≤ sr.fullPath.length := by omega
  have hPne : sr.path ≠ [] := by
    intro hnil
    have hlen : sr.path.length = sr.truncLen := by rw [hpath, List.length_take]; omega
    rw [hnil] at hlen; simp at hlen; omega
  have hFP_nd : (chainSum sr.fan sr.fullPath).Nodup := hcand.hshFP.1.nodup
  have hFP_sub : sr.fullPath.tail.Sublist (chainSum sr.fan sr.fullPath) := by
    unfold chainSum; exact List.sublist_append_right _ _
  have hP_start : chainStart sr.path hPne = chainEnd sr.fan hFne := by
    rw [← hcand.hPstart]
    simp only [chainStart, hpath, List.head_eq_getElem_zero, List.getElem_take]
  have hP_disj : ∀ e' ∈ sr.fan, e' ∈ sr.path → e' = chainEnd sr.fan hFne := by
    intro e' heF heP
    have heFull : e' ∈ sr.fullPath := List.mem_of_mem_take (hpath ▸ heP)
    cases hfp : sr.fullPath with
    | nil => exact absurd hfp hcand.hPne
    | cons hd tl =>
      rw [hfp] at heFull
      rcases List.mem_cons.mp heFull with rfl | hetl
      · have : e' = chainStart sr.fullPath hcand.hPne := by simp [chainStart, hfp]
        rw [this, hcand.hPstart]
      · exfalso
        have hnd_app : (sr.fan ++ tl).Nodup := by simpa [chainSum, hfp] using hFP_nd
        exact (List.nodup_append.mp hnd_app).2.2 e' heF e' hetl rfl
  have hPnd : sr.path.Nodup := by
    cases hfp : sr.fullPath with
    | nil => exact absurd hfp hcand.hPne
    | cons hd tl =>
      have hnd_app : (sr.fan ++ tl).Nodup := by simpa [chainSum, hfp] using hFP_nd
      have htl_nd : tl.Nodup := (List.nodup_append.mp hnd_app).2.1
      have hhd_mem : hd ∈ sr.fan := by
        have : hd = chainStart sr.fullPath hcand.hPne := by simp [chainStart, hfp]
        rw [this, hcand.hPstart]; exact chainEnd_mem hFne
      have hhd_not_tl : hd ∉ tl := fun h => (List.nodup_append.mp hnd_app).2.2 hd hhd_mem hd h rfl
      have hfull_nd : sr.fullPath.Nodup := by rw [hfp]; exact List.nodup_cons.mpr ⟨hhd_not_tl, htl_nd⟩
      rw [hpath]; exact hfull_nd.sublist (List.take_sublist _ _)
  have hC_disj : ∀ e' ∈ chainOfSteps e pre, e' ∈ chainSum sr.fan sr.path →
      e' = chainEnd (chainOfSteps e pre) (chainOfSteps_ne_nil e pre) := by
    intro e' heC heFP
    have heAll_nd : (chainSum (chainOfSteps e pre) (chainSum sr.fan sr.fullPath)).Nodup :=
      hcand.hshAll.1.nodup
    have hsub_sum : chainSum sr.fan sr.path ⊆ chainSum sr.fan sr.fullPath := by
      intro x hx
      unfold chainSum at hx ⊢
      rcases List.mem_append.mp hx with hxF | hxP
      · exact List.mem_append_left _ hxF
      · exact List.mem_append_right _ (by
          rw [hpath] at hxP
          cases hfp : sr.fullPath with
          | nil => simp [hfp] at hxP
          | cons hd tl =>
            cases ht : sr.truncLen with
            | zero => omega
            | succ k =>
              rw [hfp, ht] at hxP
              exact List.mem_of_mem_take (by simpa using hxP))
    have heFP' : e' ∈ chainSum sr.fan sr.fullPath := hsub_sum heFP
    cases hsum : chainSum sr.fan sr.fullPath with
    | nil => exact absurd hsum (chainSum_ne_nil hFne)
    | cons hd tl =>
      rw [hsum] at heFP'
      rcases List.mem_cons.mp heFP' with rfl | hetl
      · have : e' = chainStart (chainSum sr.fan sr.fullPath) (chainSum_ne_nil hFne) := by
          simp [chainStart, hsum]
        rw [this, chainStart_chainSum hFne, hcand.hstart]
      · exfalso
        have hnd_app : (chainOfSteps e pre ++ tl).Nodup := by
          have h1 := heAll_nd
          dsimp only [chainSum] at h1
          rw [show sr.fan ++ sr.fullPath.tail = hd :: tl from hsum] at h1
          exact h1
        exact (List.nodup_append.mp hnd_app).2.2 e' heC e' hetl rfl
  have hpost_eq : ψ_post = shift (shift ψ_pre sr.fan) sr.path := by
    dsimp only [ψ_post, ψ_pre]
    rw [chainOfSteps_append_singleton, chainSum_assoc hFne]
    rw [← shift_chainSum hcand.hshC.1.nodup
      (by
        unfold chainSum
        refine List.nodup_append.mpr ⟨hFnd, hPnd.tail, fun a ha b hb hab => ?_⟩
        subst hab
        have hbe : a = chainEnd sr.fan hFne := hP_disj a ha (List.mem_of_mem_tail hb)
        rw [← hP_start] at hbe
        cases hp : sr.path with
        | nil => exact absurd hp hPne
        | cons hd tl =>
          rw [hp] at hPnd hb
          have hhd : hd = a := by simpa [chainStart, hp] using hbe.symm
          exact (List.nodup_cons.mp hPnd).1 (hhd ▸ hb))
      (chainOfSteps_ne_nil e pre) (chainSum_ne_nil hFne)
      (by rw [chainStart_chainSum hFne]; exact hcand.hstart.symm) hC_disj]
    exact (shift_chainSum hFnd hPnd hFne hPne hP_start.symm hP_disj).symm
  have hF_start_none : ψ_pre (chainStart sr.fan hFne) = none := hcand.hshF.2.1
  have hP_start_none : shift ψ_pre sr.fan (chainStart sr.path hPne) = none := by
    rw [hP_start]; exact shift_getLast hFnd hFne
  have hrev1 : shift ψ_post sr.path.reverse = shift ψ_pre sr.fan := by
    rw [hpost_eq]
    exact shift_reverse_shift hPnd hPne hP_start_none
  have hrev2 : shift (shift ψ_post sr.path.reverse) sr.fan.reverse = ψ_pre := by
    rw [hrev1]
    exact shift_reverse_shift hFnd hFne hF_start_none
  have hψF_prop : G.IsPartialColoring κ (shift ψ_pre sr.fan) := hcand.hshF.2.2
  have hψF_ne0 : ∀ e' : Fin es.length, shift ψ_post sr.path.reverse e' ≠ some 0 := by
    rw [hrev1]
    intro e' h0
    have := (hψF_prop.1 e' (by simp [G, EdgeGraph.ofEdgeList]) 0 h0).1; omega
  have hψpost_ne0 : ∀ e' : Fin es.length, ψ_post e' ≠ some 0 := by
    intro e' h0
    rw [hpost_eq] at h0
    by_cases hm : e' ∈ sr.path
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
      by_cases hil : i + 1 < sr.path.length
      · rw [shift_getElem_of_lt hPnd hil] at h0
        exact hψF_ne0 (sr.path[i + 1]'hil) (by rw [hrev1]; exact h0)
      · have hilast : sr.path[i]'hi = sr.path.getLast hPne := by
          rw [List.getLast_eq_getElem hPne]; congr 1; omega
        rw [hilast, shift_getLast hPnd hPne] at h0; simp at h0
    · rw [shift_of_not_mem hm] at h0
      exact hψF_ne0 e' (by rw [hrev1]; exact h0)
  exact ⟨hpost_eq, hrev2, hFnd, hPnd, List.length_pos_iff.mpr hFne, htr_pos, htr_le,
    hψpost_ne0, hψF_ne0⟩

/-- Clearing `visV` over `xs ++ [sr]` from top (`sr`) then `xs` equals `foldl` forward over `xs ++ [sr]`. -/
theorem foldl_markVerts_none_append {V E : Type*} [DecidableEq V] (G : EdgeGraph V E)
    (visV : V → Option ℕ) (xs : List (StepRecord V E)) (sr : StepRecord V E) :
    xs.foldl (fun acc r => markVerts acc (r.pivot :: fanLeaves G r.pivot r.fan) none)
      (markVerts visV (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) =
    (xs ++ [sr]).foldl (fun acc r => markVerts acc (r.pivot :: fanLeaves G r.pivot r.fan) none) visV := by
  have hcomm : ∀ (f : V → Option ℕ) (A B : List V),
      markVerts (markVerts f A none) B none = markVerts (markVerts f B none) A none := by
    intro f A B; funext v; simp only [markVerts_apply]; split_ifs <;> rfl
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  induction xs generalizing visV with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hcomm, ih]

/-- Clearing `visE` over `xs ++ [sr]` from top (`sr`) then `xs` equals `foldl` forward over `xs ++ [sr]`. -/
theorem foldl_markEdges_none_append {V E : Type*} [DecidableEq E]
    (visE : E → Option ℕ) (xs : List (StepRecord V E)) (sr : StepRecord V E) :
    xs.foldl (fun acc r => markEdges acc r.path.tail.dropLast none)
      (markEdges visE sr.path.tail.dropLast none) =
    (xs ++ [sr]).foldl (fun acc r => markEdges acc r.path.tail.dropLast none) visE := by
  have hcomm : ∀ (f : E → Option ℕ) (A B : List E),
      markEdges (markEdges f A none) B none = markEdges (markEdges f B none) A none := by
    intro f A B; funext e; simp only [markEdges_apply]; split_ifs <;> rfl
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  induction xs generalizing visE with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons]
    rw [hcomm, ih]

/-- Per-frame amortized stack potential: pays for `popFrame*` plus loop control overhead. -/
def framePot (fanCap pathCap : ℕ) : ℕ :=
  frameRbCost fanCap pathCap + 35

/-! ### 2. `rollbackToProg` -/

/-- Roll back stack from `top` down to `target` (`target < top`): pop frames `top - 1` down to
`target + 1` via `popUnshiftP`, then pop frame `target` via `popRestoreP` into `candF`/`candP`/`out5`. -/
wram_def rollbackToProg (popUnshiftP popRestoreP : ℕ)
    (edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, top, target,
      candF, candP, out5) {
  r := top
  t1 := target + 1
  while t1 < r {
    r := r - 1
    z := popUnshiftP(edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r)
  }
  z := popRestoreP(edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, target,
    candF, candP, out5)
  return 0
}

structure RollbackToArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  ℓ : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  steps : List (StepRecord (Fin n) (Fin es.length))
  target : ℕ
  visV : Fin n → Option ℕ
  visE : Fin es.length → Option ℕ
  o0 : ℕ
  o1 : ℕ
  o2 : ℕ
  o3 : ℕ
  o4 : ℕ

def rollbackToSpec (w : ℕ) : Spec RollbackToArg where
  pre := fun a args =>
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (outP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length, a.target, candFP, candPP, outP] ∧
        ValidSteps a.hloop a.κ a.φ a.e a.x a.ℓ a.steps ∧
        a.target < a.steps.length ∧ a.steps.length ≤ a.maxCap ∧
        1 ≤ a.ℓ ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList (shift a.φ (chainOfSteps a.e a.steps))) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0) *
      (outP ↦ a.o0) * ((outP + 1) ↦ a.o1) * ((outP + 2) ↦ a.o2) *
      ((outP + 3) ↦ a.o3) * ((outP + 4) ↦ a.o4)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let dropped := a.steps.drop a.target
    let visV' := dropped.foldl
      (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) a.visV
    let visE' := dropped.foldl
      (fun acc s => markEdges acc s.path.tail.dropLast none) a.visE
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ)
      (candFP : ℕ) (candPP : ℕ) (outP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length, a.target, candFP, candPP, outP] ∧ r = 0⌝ *
      (if h : a.target < a.steps.length then
        let sr := a.steps[a.target]'h
        Assn.list eP (edgeCells (toNatEdges a.es)) *
        Assn.list colP (colList (shift a.φ (chainOfSteps a.e (a.steps.take a.target)))) *
        Assn.list visVP (visVList visV') *
        Assn.list visEP (visEList visE') *
        msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap (a.steps.take a.target) *
        Assn.list candFP (finPad a.fanCap sr.fan) *
        Assn.list candPP (finPad a.pathCap sr.fullPath) *
        (outP ↦ sr.fan.length) * ((outP + 1) ↦ sr.fullPath.length) *
        ((outP + 2) ↦ sr.pivot.val) * ((outP + 3) ↦ sr.alpha) * ((outP + 4) ↦ sr.beta)
      else Assn.emp)

private theorem rollbackToProg_omeets {w : ℕ} {p : Program} {f popUnshiftP popRestoreP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (rollbackToProg popUnshiftP popRestoreP))
    (hpopU : OMeets (Oracle.priv isPriv) w p popUnshiftP
      (((popFrameUnshiftSpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap).toOSpec Unit))
    (hpopR : OMeets (Oracle.priv isPriv) w p popRestoreP
      (((popFrameRestoreSpec w).withCost fun a _ =>
        frameRbCost a.base.fanCap a.base.pathCap).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((rollbackToSpec w).withCost fun a _ =>
        (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, steps, target,
      visV, visE, o0, o1, o2, o3, o4⟩
    with hvalid htlt hmax hℓ hF hP hw
  set G := EdgeGraph.ofEdgeList es hloop
  sep_run
  -- Loop invariant: `r` decreases from `steps.length` down to `target + 1`.
  sep_while (fun (s : ℕ × ℕ) =>
    let r := s.1
    let popped := steps.drop r
    let curV := popped.foldl
      (fun acc sr => markVerts acc (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) visV
    let curE := popped.foldl
      (fun acc sr => markEdges acc sr.path.tail.dropLast none) visE
    ⟨[eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP, fanCap, pathCap, steps.length, target,
      candFP, candPP, outP, r, target + 1, s.2],
      (),
      target + 1 ≤ r ∧ r ≤ steps.length,
      (r - target) * framePot fanCap pathCap + 25,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list colP (colList (shift φ (chainOfSteps e (steps.take r)))),
       Assn.list visVP (visVList curV),
       Assn.list visEP (visEList curE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r),
       Assn.list candFP (List.replicate fanCap 0),
       Assn.list candPP (List.replicate pathCap 0),
       outP ↦ o0, (outP + 1) ↦ o1, (outP + 2) ↦ o2, (outP + 3) ↦ o3, (outP + 4) ↦ o4]⟩)
    (fun s => s.1)
    from (steps.length, 0) with ⟨r, zV⟩
  · -- Body: `target + 1 < r`, pop frame `r - 1`
    have hr_gt : target + 1 < r := hcond
    have hr1_lt : r - 1 < steps.length := by omega
    set r' := r - 1
    set sr := steps[r']'hr1_lt
    have htake_eq : steps.take r = steps.take r' ++ [sr] := by
      rw [show r = r' + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hr1_lt,
        Option.toList_some]
    have hdrop_eq : steps.drop r' = sr :: steps.drop r := by
      rw [List.drop_eq_getElem_cons hr1_lt, show r' + 1 = r by omega]
    obtain ⟨hcand_r, hfull_r, htr1_r, htr2_r, hpath_r⟩ := hvalid r' hr1_lt
    obtain ⟨_, hrev_r, hndF, hndP, hF1, htr1, htrle, hψ0, hψ1⟩ :=
      step_unshift_eq hcand_r hfull_r hℓ htr1_r htr2_r hpath_r
    have hF_pre : ∀ s ∈ steps.take r', s.fan.length ≤ fanCap :=
      fun s hs => hF s (List.mem_of_mem_take hs)
    have hP_pre : ∀ s ∈ steps.take r', s.fullPath.length ≤ pathCap :=
      fun s hs => hP s (List.mem_of_mem_take hs)
    have hsrF : sr.fan.length ≤ fanCap := hF sr (List.getElem_mem hr1_lt)
    have hsrP : sr.fullPath.length ≤ pathCap := hP sr (List.getElem_mem hr1_lt)
    have htake_len : (steps.take r').length = r' := by simp; omega
    have hFinc : ∀ e' ∈ sr.fan, sr.pivot ∈ G.ends e' := fun e' he' => hcand_r.hF.2 e' he'
    have hstack_rw : msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r) =
        msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r' ++ [sr]) := by
      rw [htake_eq]
    have hcol_rw : colList (shift φ (chainOfSteps e (steps.take r))) =
        colList (shift φ (chainOfSteps e (steps.take r' ++ [sr]))) := by rw [htake_eq]
    sep_apply hstack_rw
    sep_apply (congrArg (Assn.list colP) hcol_rw)
    sep_step
    sep_step from ⟨n, es, hloop, fanCap, pathCap, maxCap, steps.take r', sr,
      shift φ (chainOfSteps e (steps.take r' ++ [sr])),
      (steps.drop r).foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV,
      (steps.drop r).foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE⟩
    · rw [hrev_r]
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (v0 : Fin n → Option ℕ),
          markVerts (xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) v0)
            (sr.pivot :: fanLeaves G sr.pivot sr.fan) none =
          xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none)
            (markVerts v0 (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) := by
        intro xs
        induction xs with
        | nil => intro v0; rfl
        | cons a t ih =>
          intro v0; simp only [List.foldl_cons]
          rw [ih]
          congr 1; funext v; simp only [markVerts_apply]; split_ifs <;> rfl
      exact congrArg visVList (hcomm_fold (steps.drop r) visV)
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (e0 : Fin es.length → Option ℕ),
          markEdges (xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) e0)
            sr.path.tail.dropLast none =
          xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none)
            (markEdges e0 sr.path.tail.dropLast none) := by
        intro xs
        induction xs with
        | nil => intro e0; rfl
        | cons a t ih =>
          intro e0; simp only [List.foldl_cons]
          rw [ih]
          congr 1; funext e'; simp only [markEdges_apply]; split_ifs <;> rfl
      exact congrArg visEList (hcomm_fold (steps.drop r) visE)
    · have hsub : (r : ℤ) - (target : ℤ) = ((r - 1 : ℕ) : ℤ) - (target : ℤ) + 1 := by omega
      rw [hsub, add_mul, one_mul]; unfold framePot; push_cast; omega
  · -- Exit: `r = target + 1`, pop and restore frame `target`
    have hr_eq : r = target + 1 := by omega
    subst hr_eq
    set sr := steps[target]'htlt
    have htake_eq : steps.take (target + 1) = steps.take target ++ [sr] := by
      rw [List.take_add_one, List.getElem?_eq_getElem htlt, Option.toList_some]
    have hdrop_eq : steps.drop target = sr :: steps.drop (target + 1) :=
      List.drop_eq_getElem_cons htlt
    obtain ⟨hcand_t, hfull_t, htr1_t, htr2_t, hpath_t⟩ := hvalid target htlt
    obtain ⟨_, hrev_t, hndF, hndP, hF1, htr1, htrle, hψ0, hψ1⟩ :=
      step_unshift_eq hcand_t hfull_t hℓ htr1_t htr2_t hpath_t
    have hF_pre : ∀ s ∈ steps.take target, s.fan.length ≤ fanCap :=
      fun s hs => hF s (List.mem_of_mem_take hs)
    have hP_pre : ∀ s ∈ steps.take target, s.fullPath.length ≤ pathCap :=
      fun s hs => hP s (List.mem_of_mem_take hs)
    have hsrF : sr.fan.length ≤ fanCap := hF sr (List.getElem_mem htlt)
    have hsrP : sr.fullPath.length ≤ pathCap := hP sr (List.getElem_mem htlt)
    have htake_len : (steps.take target).length = target := by simp; omega
    have hFinc : ∀ e' ∈ sr.fan, sr.pivot ∈ G.ends e' := fun e' he' => hcand_t.hF.2 e' he'
    have hstack_rw : msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take (target + 1)) =
        msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take target ++ [sr]) := by
      rw [htake_eq]
    have hcol_rw : colList (shift φ (chainOfSteps e (steps.take (target + 1)))) =
        colList (shift φ (chainOfSteps e (steps.take target ++ [sr]))) := by rw [htake_eq]
    sep_apply hstack_rw
    sep_apply (congrArg (Assn.list colP) hcol_rw)
    sep_step from ⟨⟨n, es, hloop, fanCap, pathCap, maxCap, steps.take target, sr,
      shift φ (chainOfSteps e (steps.take target ++ [sr])),
      (steps.drop (target + 1)).foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV,
      (steps.drop (target + 1)).foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE⟩,
      o0, o1, o2, o3, o4⟩
    have hpost_dite :
        (if h : target < steps.length then
          let sr := steps[target]'h
          Assn.list eP (edgeCells (toNatEdges es)) *
          Assn.list colP (colList (shift φ (chainOfSteps e (steps.take target)))) *
          Assn.list visVP (visVList ((steps.drop target).foldl
            (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV)) *
          Assn.list visEP (visEList ((steps.drop target).foldl
            (fun acc s => markEdges acc s.path.tail.dropLast none) visE)) *
          msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take target) *
          Assn.list candFP (finPad fanCap sr.fan) *
          Assn.list candPP (finPad pathCap sr.fullPath) *
          (outP ↦ sr.fan.length) * ((outP + 1) ↦ sr.fullPath.length) *
          ((outP + 2) ↦ sr.pivot.val) * ((outP + 3) ↦ sr.alpha) * ((outP + 4) ↦ sr.beta)
        else Assn.emp) =
        (Assn.list eP (edgeCells (toNatEdges es)) *
         Assn.list colP (colList (shift φ (chainOfSteps e (steps.take target)))) *
         Assn.list visVP (visVList ((steps.drop target).foldl
           (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV)) *
         Assn.list visEP (visEList ((steps.drop target).foldl
           (fun acc s => markEdges acc s.path.tail.dropLast none) visE)) *
         msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take target) *
         Assn.list candFP (finPad fanCap sr.fan) *
         Assn.list candPP (finPad pathCap sr.fullPath) *
         (outP ↦ sr.fan.length) * ((outP + 1) ↦ sr.fullPath.length) *
         ((outP + 2) ↦ sr.pivot.val) * ((outP + 3) ↦ sr.alpha) * ((outP + 4) ↦ sr.beta)) :=
      dite_eq_left_of_eq_true (eq_true htlt)
    have hV_eq :
        markVerts ((steps.drop (target + 1)).foldl
            (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV)
          (sr.pivot :: fanLeaves G sr.pivot sr.fan) none =
        (steps.drop target).foldl
          (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV := by
      rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (v0 : Fin n → Option ℕ),
          markVerts (xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) v0)
            (sr.pivot :: fanLeaves G sr.pivot sr.fan) none =
          xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none)
            (markVerts v0 (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) := by
        intro xs
        induction xs with
        | nil => intro v0; rfl
        | cons a t ih =>
          intro v0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext v; simp only [markVerts_apply]; split_ifs <;> rfl
      exact hcomm_fold (steps.drop (target + 1)) visV
    have hE_eq :
        markEdges ((steps.drop (target + 1)).foldl
            (fun acc s => markEdges acc s.path.tail.dropLast none) visE)
          sr.path.tail.dropLast none =
        (steps.drop target).foldl
          (fun acc s => markEdges acc s.path.tail.dropLast none) visE := by
      rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (e0 : Fin es.length → Option ℕ),
          markEdges (xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) e0)
            sr.path.tail.dropLast none =
          xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none)
            (markEdges e0 sr.path.tail.dropLast none) := by
        intro xs
        induction xs with
        | nil => intro e0; rfl
        | cons a t ih =>
          intro e0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext e'; simp only [markEdges_apply]; split_ifs <;> rfl
      exact hcomm_fold (steps.drop (target + 1)) visE
    sep_apply (congrArg (Assn.list colP) (congrArg colList hrev_t))
    sep_apply (congrArg (Assn.list visVP) (congrArg visVList hV_eq))
    sep_apply (congrArg (Assn.list visEP) (congrArg visEList hE_eq))
    sep_run
    rw [hpost_dite]
    have hc : (0 : ℤ) ≤ (((target + 1 : ℕ) : ℤ) - (target : ℤ)) * (framePot fanCap pathCap : ℤ) + 25 - 4 -
        (frameRbCost fanCap pathCap : ℤ) - 17 := by
      have : ((target + 1 : ℕ) : ℤ) - (target : ℤ) = 1 := by omega
      rw [this, one_mul]; unfold framePot; push_cast; omega
    exact (Assn.mul_le_mul_of_le (Assn.credits_le_gc hc) le_rfl).trans (le_of_eq (by ac_rfl))

theorem rollbackToProg_meetsPriv {w : ℕ} {p : Program} {f popUnshiftP popRestoreP : ℕ}
    (hp : p.procs[f]? = some (rollbackToProg popUnshiftP popRestoreP))
    (hpopU : MeetsPriv w p popUnshiftP ((popFrameUnshiftSpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap))
    (hpopR : MeetsPriv w p popRestoreP ((popFrameRestoreSpec w).withCost fun a _ =>
      frameRbCost a.base.fanCap a.base.pathCap)) :
    MeetsPriv w p f ((rollbackToSpec w).withCost fun a _ =>
      (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50) :=
  fun isPriv => rollbackToProg_omeets isPriv hp (hpopU isPriv) (hpopR isPriv)

theorem rollbackToProg_meets {w : ℕ} {p : Program} {f popUnshiftP popRestoreP : ℕ}
    (hp : p.procs[f]? = some (rollbackToProg popUnshiftP popRestoreP))
    (hpopU : Meets w p popUnshiftP ((popFrameUnshiftSpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap))
    (hpopR : Meets w p popRestoreP ((popFrameRestoreSpec w).withCost fun a _ =>
      frameRbCost a.base.fanCap a.base.pathCap)) :
    Meets w p f ((rollbackToSpec w).withCost fun a _ =>
      (a.steps.length - a.target) * framePot a.fanCap a.pathCap + 50) :=
  meets_iff_omeets_none.mpr <|
    rollbackToProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hpopU)
      (meets_iff_omeets_none.mp hpopR)

/-! ### 3. `rollbackAllProg` (full timeout rollback to `0`) -/

/-- Pop all `top` frames from `top - 1` down to `0` via `popUnshiftP`, restoring `col` to
`colList φ` and zeroing `visV`, `visE`, and all stack arrays. -/
wram_def rollbackAllProg (popUnshiftP : ℕ)
    (edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, top) {
  r := top
  while r {
    r := r - 1
    z := popUnshiftP(edges, col, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r)
  }
  return 0
}

structure RollbackAllArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  ℓ : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  steps : List (StepRecord (Fin n) (Fin es.length))
  visV : Fin n → Option ℕ
  visE : Fin es.length → Option ℕ

def rollbackAllSpec (w : ℕ) : Spec RollbackAllArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧
        ValidSteps a.hloop a.κ a.φ a.e a.x a.ℓ a.steps ∧
        a.φ a.e = none ∧
        a.steps.length ≤ a.maxCap ∧
        1 ≤ a.ℓ ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        (∀ v r, a.visV v = some r → ∃ hr : r < a.steps.length, v ∈ chainVerts G a.steps[r].fan) ∧
        (∀ e' r, a.visE e' = some r → ∃ hr : r < a.steps.length, e' ∈ internalEdges a.steps[r].path) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList (shift a.φ (chainOfSteps a.e a.steps))) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps
  post := fun a args r =>
    ⨆ (eP : ℕ) (colP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list colP (colList a.φ) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap ([] : List (StepRecord (Fin a.n) (Fin a.es.length)))

private theorem foldl_markVerts_all_none {n : ℕ} {es : List (Fin n × Fin n)}
    {hloop : IsLoopless es} {steps : List (StepRecord (Fin n) (Fin es.length))}
    {visV : Fin n → Option ℕ}
    (hF : ∀ r (hr : r < steps.length), IsFan (EdgeGraph.ofEdgeList es hloop) steps[r].pivot steps[r].fan)
    (hsupp : ∀ v r, visV v = some r →
      ∃ hr : r < steps.length, v ∈ chainVerts (EdgeGraph.ofEdgeList es hloop) steps[r].fan) :
    steps.foldl (fun acc s =>
      markVerts acc (s.pivot :: fanLeaves (EdgeGraph.ofEdgeList es hloop) s.pivot s.fan) none) visV =
    fun _ => none := by
  set G := EdgeGraph.ofEdgeList es hloop
  have hfold_apply : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (v0 : Fin n → Option ℕ) (v : Fin n),
      xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) v0 v =
        if ∃ s ∈ xs, v ∈ s.pivot :: fanLeaves G s.pivot s.fan then none else v0 v := by
    intro xs
    induction xs with
    | nil => intro v0 v; simp
    | cons a t ih =>
      intro v0 v
      simp only [List.foldl_cons, ih, markVerts_apply]
      by_cases ht : ∃ s ∈ t, v ∈ s.pivot :: fanLeaves G s.pivot s.fan <;>
      by_cases ha : v ∈ a.pivot :: fanLeaves G a.pivot a.fan <;>
      simp_all
  funext v
  rw [hfold_apply]
  split_ifs with hex
  · rfl
  · cases hv : visV v with
    | none => rfl
    | some r =>
      exfalso
      obtain ⟨hr, hmem⟩ := hsupp v r hv
      exact hex ⟨steps[r]'hr, List.getElem_mem hr, (mem_fanLeaves_iff (hF r hr) v).mpr hmem⟩

private theorem foldl_markEdges_all_none {n m : ℕ} {steps : List (StepRecord (Fin n) (Fin m))}
    {visE : Fin m → Option ℕ}
    (hsupp : ∀ e' r, visE e' = some r → ∃ hr : r < steps.length, e' ∈ internalEdges steps[r].path) :
    steps.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE = fun _ => none := by
  have hfold_apply : ∀ (xs : List (StepRecord (Fin n) (Fin m))) (e0 : Fin m → Option ℕ) (e' : Fin m),
      xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) e0 e' =
        if ∃ s ∈ xs, e' ∈ s.path.tail.dropLast then none else e0 e' := by
    intro xs
    induction xs with
    | nil => intro e0 e'; simp
    | cons a t ih =>
      intro e0 e'
      simp only [List.foldl_cons, ih, markEdges_apply]
      by_cases ht : ∃ s ∈ t, e' ∈ s.path.tail.dropLast <;>
      by_cases ha : e' ∈ a.path.tail.dropLast <;>
      simp_all
  funext e'
  rw [hfold_apply]
  split_ifs with hex
  · rfl
  · cases he : visE e' with
    | none => rfl
    | some r =>
      exfalso
      obtain ⟨hr, hmem⟩ := hsupp e' r he
      exact hex ⟨steps[r]'hr, List.getElem_mem hr, List.mem_toFinset.mp hmem⟩

private theorem shift_singleton_uncolored {m : ℕ} {φ : Fin m → Option ℕ} {e : Fin m}
    (hnone : φ e = none) : shift φ [e] = φ := by
  funext e'
  by_cases h : e' = e
  · subst h; simp [shift, hnone]
  · simp [shift, Function.update_of_ne h]

private theorem rollbackAllProg_omeets {w : ℕ} {p : Program} {f popUnshiftP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (rollbackAllProg popUnshiftP))
    (hpopU : OMeets (Oracle.priv isPriv) w p popUnshiftP
      (((popFrameUnshiftSpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((rollbackAllSpec w).withCost fun a _ =>
        a.steps.length * framePot a.fanCap a.pathCap + 35).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, steps, visV, visE⟩
    with hvalid hnone hmax hℓ hF hP hsuppV hsuppE hw
  set G := EdgeGraph.ofEdgeList es hloop
  sep_run
  sep_while (fun (s : ℕ × ℕ) =>
    let r := s.1
    let popped := steps.drop r
    let curV := popped.foldl
      (fun acc sr => markVerts acc (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) visV
    let curE := popped.foldl
      (fun acc sr => markEdges acc sr.path.tail.dropLast none) visE
    ⟨[eP, colP, visVP, visEP, stkMetaP, stkFanP, stkPathP, fanCap, pathCap, steps.length, r, s.2],
      (),
      r ≤ steps.length,
      r * framePot fanCap pathCap + 15,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list colP (colList (shift φ (chainOfSteps e (steps.take r)))),
       Assn.list visVP (visVList curV),
       Assn.list visEP (visEList curE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r)]⟩)
    (fun s => s.1)
    from (steps.length, 0) with ⟨r, zV⟩
  · have hr_pos : 0 < r := by omega
    have hr1_lt : r - 1 < steps.length := by omega
    set r' := r - 1
    set sr := steps[r']'hr1_lt
    have htake_eq : steps.take r = steps.take r' ++ [sr] := by
      rw [show r = r' + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hr1_lt,
        Option.toList_some]
    have hdrop_eq : steps.drop r' = sr :: steps.drop r := by
      rw [List.drop_eq_getElem_cons hr1_lt, show r' + 1 = r by omega]
    obtain ⟨hcand_r, hfull_r, htr1_r, htr2_r, hpath_r⟩ := hvalid r' hr1_lt
    obtain ⟨_, hrev_r, hndF, hndP, hF1, htr1, htrle, hψ0, hψ1⟩ :=
      step_unshift_eq hcand_r hfull_r hℓ htr1_r htr2_r hpath_r
    have hF_pre : ∀ s ∈ steps.take r', s.fan.length ≤ fanCap :=
      fun s hs => hF s (List.mem_of_mem_take hs)
    have hP_pre : ∀ s ∈ steps.take r', s.fullPath.length ≤ pathCap :=
      fun s hs => hP s (List.mem_of_mem_take hs)
    have hsrF : sr.fan.length ≤ fanCap := hF sr (List.getElem_mem hr1_lt)
    have hsrP : sr.fullPath.length ≤ pathCap := hP sr (List.getElem_mem hr1_lt)
    have htake_len : (steps.take r').length = r' := by simp; omega
    have hFinc : ∀ e' ∈ sr.fan, sr.pivot ∈ G.ends e' := fun e' he' => hcand_r.hF.2 e' he'
    have hstack_rw : msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r) =
        msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r' ++ [sr]) := by
      rw [htake_eq]
    have hcol_rw : colList (shift φ (chainOfSteps e (steps.take r))) =
        colList (shift φ (chainOfSteps e (steps.take r' ++ [sr]))) := by rw [htake_eq]
    sep_apply hstack_rw
    sep_apply (congrArg (Assn.list colP) hcol_rw)
    sep_step
    sep_step from ⟨n, es, hloop, fanCap, pathCap, maxCap, steps.take r', sr,
      shift φ (chainOfSteps e (steps.take r' ++ [sr])),
      (steps.drop r).foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV,
      (steps.drop r).foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE⟩
    · rw [hrev_r]
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (v0 : Fin n → Option ℕ),
          markVerts (xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) v0)
            (sr.pivot :: fanLeaves G sr.pivot sr.fan) none =
          xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none)
            (markVerts v0 (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) := by
        intro xs
        induction xs with
        | nil => intro v0; rfl
        | cons a t ih =>
          intro v0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext v; simp only [markVerts_apply]; split_ifs <;> rfl
      exact congrArg visVList (hcomm_fold (steps.drop r) visV)
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (e0 : Fin es.length → Option ℕ),
          markEdges (xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) e0)
            sr.path.tail.dropLast none =
          xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none)
            (markEdges e0 sr.path.tail.dropLast none) := by
        intro xs
        induction xs with
        | nil => intro e0; rfl
        | cons a t ih =>
          intro e0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext e'; simp only [markEdges_apply]; split_ifs <;> rfl
      exact congrArg visEList (hcomm_fold (steps.drop r) visE)
    · have hsub : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hsub, add_mul, one_mul]; unfold framePot; push_cast; omega
  · -- Exit: `r = 0`
    have hV0 : steps.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV =
        fun _ => none :=
      foldl_markVerts_all_none (fun r hr => (hvalid r hr).1.hF) hsuppV
    have hE0 : steps.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE =
        fun _ => none :=
      foldl_markEdges_all_none hsuppE
    sep_run
    · simp only [List.take_zero, chainOfSteps_nil, shift_singleton_uncolored hnone]
    · simp only [List.drop_zero, hV0, visVList_none]
    · simp only [List.drop_zero, hE0, visEList_none]

theorem rollbackAllProg_meetsPriv {w : ℕ} {p : Program} {f popUnshiftP : ℕ}
    (hp : p.procs[f]? = some (rollbackAllProg popUnshiftP))
    (hpopU : MeetsPriv w p popUnshiftP ((popFrameUnshiftSpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap)) :
    MeetsPriv w p f ((rollbackAllSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35) :=
  fun isPriv => rollbackAllProg_omeets isPriv hp (hpopU isPriv)

theorem rollbackAllProg_meets {w : ℕ} {p : Program} {f popUnshiftP : ℕ}
    (hp : p.procs[f]? = some (rollbackAllProg popUnshiftP))
    (hpopU : Meets w p popUnshiftP ((popFrameUnshiftSpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap)) :
    Meets w p f ((rollbackAllSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35) :=
  meets_iff_omeets_none.mpr <|
    rollbackAllProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hpopU)

/-! ### 4. `cleanAllFramesProg` (post-augmentation cleanup without touching `col`) -/

/-- Pop all `top` frames via `popCleanP` without modifying `col`, zeroing `visV`, `visE`,
and all stack arrays. -/
wram_def cleanAllFramesProg (popCleanP : ℕ)
    (edges, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, top) {
  r := top
  while r {
    r := r - 1
    z := popCleanP(edges, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, r)
  }
  return 0
}

def cleanAllFramesSpec (w : ℕ) : Spec RollbackAllArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧
        ValidSteps a.hloop a.κ a.φ a.e a.x a.ℓ a.steps ∧
        a.steps.length ≤ a.maxCap ∧
        1 ≤ a.ℓ ∧
        (∀ r ∈ a.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.steps, r.fullPath.length ≤ a.pathCap) ∧
        (∀ v r, a.visV v = some r → ∃ hr : r < a.steps.length, v ∈ chainVerts G a.steps[r].fan) ∧
        (∀ e' r, a.visE e' = some r → ∃ hr : r < a.steps.length, e' ∈ internalEdges a.steps[r].path) ∧
        6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (visVList a.visV) *
      Assn.list visEP (visEList a.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.steps
  post := fun a args r =>
    ⨆ (eP : ℕ) (visVP : ℕ) (visEP : ℕ) (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ),
      ⌜args = [eP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.steps.length] ∧ r = 0⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap ([] : List (StepRecord (Fin a.n) (Fin a.es.length)))

private theorem cleanAllFramesProg_omeets {w : ℕ} {p : Program} {f popCleanP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (cleanAllFramesProg popCleanP))
    (hpopC : OMeets (Oracle.priv isPriv) w p popCleanP
      (((popFrameCleanOnlySpec w).withCost fun a _ => frameRbCost a.fanCap a.pathCap).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((cleanAllFramesSpec w).withCost fun a _ =>
        a.steps.length * framePot a.fanCap a.pathCap + 35).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, steps, visV, visE⟩
    with hvalid hmax hℓ hF hP hsuppV hsuppE hw
  set G := EdgeGraph.ofEdgeList es hloop
  sep_run
  sep_while (fun (s : ℕ × ℕ) =>
    let r := s.1
    let popped := steps.drop r
    let curV := popped.foldl
      (fun acc sr => markVerts acc (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) visV
    let curE := popped.foldl
      (fun acc sr => markEdges acc sr.path.tail.dropLast none) visE
    ⟨[eP, visVP, visEP, stkMetaP, stkFanP, stkPathP, fanCap, pathCap, steps.length, r, s.2],
      (),
      r ≤ steps.length,
      r * framePot fanCap pathCap + 15,
      [Assn.list eP (edgeCells (toNatEdges es)),
       Assn.list visVP (visVList curV),
       Assn.list visEP (visEList curE),
       msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r)]⟩)
    (fun s => s.1)
    from (steps.length, 0) with ⟨r, zV⟩
  · have hr_pos : 0 < r := by omega
    have hr1_lt : r - 1 < steps.length := by omega
    set r' := r - 1
    set sr := steps[r']'hr1_lt
    have htake_eq : steps.take r = steps.take r' ++ [sr] := by
      rw [show r = r' + 1 by omega, List.take_add_one, List.getElem?_eq_getElem hr1_lt,
        Option.toList_some]
    have hdrop_eq : steps.drop r' = sr :: steps.drop r := by
      rw [List.drop_eq_getElem_cons hr1_lt, show r' + 1 = r by omega]
    obtain ⟨hcand_r, hfull_r, htr1_r, htr2_r, hpath_r⟩ := hvalid r' hr1_lt
    have hF1 : 1 ≤ sr.fan.length := List.length_pos_iff.mpr hcand_r.hF.1.nonempty
    have htr1 : 1 ≤ sr.truncLen := by dsimp only [sr]; omega
    have htrle : sr.truncLen ≤ sr.fullPath.length := by dsimp only [sr]; omega
    have hF_pre : ∀ s ∈ steps.take r', s.fan.length ≤ fanCap :=
      fun s hs => hF s (List.mem_of_mem_take hs)
    have hP_pre : ∀ s ∈ steps.take r', s.fullPath.length ≤ pathCap :=
      fun s hs => hP s (List.mem_of_mem_take hs)
    have hsrF : sr.fan.length ≤ fanCap := hF sr (List.getElem_mem hr1_lt)
    have hsrP : sr.fullPath.length ≤ pathCap := hP sr (List.getElem_mem hr1_lt)
    have htake_len : (steps.take r').length = r' := by simp; omega
    have hFinc : ∀ e' ∈ sr.fan, sr.pivot ∈ G.ends e' := fun e' he' => hcand_r.hF.2 e' he'
    have hstack_rw : msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r) =
        msvaStackAssn stkMetaP stkFanP stkPathP fanCap pathCap maxCap (steps.take r' ++ [sr]) := by
      rw [htake_eq]
    sep_apply hstack_rw
    sep_step
    sep_step from ⟨n, es, hloop, fanCap, pathCap, maxCap, steps.take r', sr,
      (steps.drop r).foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV,
      (steps.drop r).foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE⟩
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (v0 : Fin n → Option ℕ),
          markVerts (xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) v0)
            (sr.pivot :: fanLeaves G sr.pivot sr.fan) none =
          xs.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none)
            (markVerts v0 (sr.pivot :: fanLeaves G sr.pivot sr.fan) none) := by
        intro xs
        induction xs with
        | nil => intro v0; rfl
        | cons a t ih =>
          intro v0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext v; simp only [markVerts_apply]; split_ifs <;> rfl
      exact congrArg visVList (hcomm_fold (steps.drop r) visV)
    · rw [hdrop_eq, List.foldl_cons]
      have hcomm_fold : ∀ (xs : List (StepRecord (Fin n) (Fin es.length))) (e0 : Fin es.length → Option ℕ),
          markEdges (xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) e0)
            sr.path.tail.dropLast none =
          xs.foldl (fun acc s => markEdges acc s.path.tail.dropLast none)
            (markEdges e0 sr.path.tail.dropLast none) := by
        intro xs
        induction xs with
        | nil => intro e0; rfl
        | cons a t ih =>
          intro e0; simp only [List.foldl_cons]
          rw [ih]; congr 1; funext e'; simp only [markEdges_apply]; split_ifs <;> rfl
      exact congrArg visEList (hcomm_fold (steps.drop r) visE)
    · have hsub : (r : ℤ) = ((r - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hsub, add_mul, one_mul]; unfold framePot; push_cast; omega
  · have hV0 : steps.foldl (fun acc s => markVerts acc (s.pivot :: fanLeaves G s.pivot s.fan) none) visV =
        fun _ => none :=
      foldl_markVerts_all_none (fun r hr => (hvalid r hr).1.hF) hsuppV
    have hE0 : steps.foldl (fun acc s => markEdges acc s.path.tail.dropLast none) visE =
        fun _ => none :=
      foldl_markEdges_all_none hsuppE
    sep_run
    · simp only [List.drop_zero, hV0, visVList_none]
    · simp only [List.drop_zero, hE0, visEList_none]

theorem cleanAllFramesProg_meetsPriv {w : ℕ} {p : Program} {f popCleanP : ℕ}
    (hp : p.procs[f]? = some (cleanAllFramesProg popCleanP))
    (hpopC : MeetsPriv w p popCleanP ((popFrameCleanOnlySpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap)) :
    MeetsPriv w p f ((cleanAllFramesSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35) :=
  fun isPriv => cleanAllFramesProg_omeets isPriv hp (hpopC isPriv)

theorem cleanAllFramesProg_meets {w : ℕ} {p : Program} {f popCleanP : ℕ}
    (hp : p.procs[f]? = some (cleanAllFramesProg popCleanP))
    (hpopC : Meets w p popCleanP ((popFrameCleanOnlySpec w).withCost fun a _ =>
      frameRbCost a.fanCap a.pathCap)) :
    Meets w p f ((cleanAllFramesSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35) :=
  meets_iff_omeets_none.mpr <|
    cleanAllFramesProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hpopC)

/-! ### 5. `msvaAugmentProg` (`.done` coloring extension + full cleanup) -/

/-- When `st.candP.length < 2 * ℓ`, shift `candF` and `candP` into `col`, pick the minimum
common missing color `c` at the endpoints of `End(candP)`, color `End(candP)` with `c`, zero
`candF`/`candP`, and drain the stack via `cleanAllP`. -/
wram_def msvaAugmentProg (shiftP findCommP zeroP cleanAllP : ℕ)
    (edges, head, next, col, used, visV, visE, stkMeta, stkFan, stkPath,
      fanCap, pathCap, top, candF, candFLen, candP, candPLen, kappa) {
  z := shiftP(col, candF, candFLen)
  z := shiftP(col, candP, candPLen)
  lastIdx := candPLen - 1
  endE := mem[candP + lastIdx]
  idx2 := endE + endE
  u := mem[edges + idx2]
  v := mem[edges + idx2 + 1]
  c := findCommP(head, next, col, used, u, v, kappa)
  mem[col + endE] := c
  z := zeroP(candF, 0, candFLen)
  z := zeroP(candP, 0, candPLen)
  z := cleanAllP(edges, visV, visE, stkMeta, stkFan, stkPath, fanCap, pathCap, top)
  return 1
}

structure MSVAAugmentArg where
  n : ℕ
  es : List (Fin n × Fin n)
  hloop : IsLoopless es
  head : List ℕ
  next : List ℕ
  Δ : ℕ
  κ : ℕ
  φ : Fin es.length → Option ℕ
  e : Fin es.length
  x : Fin n
  ℓ : ℕ
  fanCap : ℕ
  pathCap : ℕ
  maxCap : ℕ
  st : MSVAState (Fin n) (Fin es.length)

def msvaAugmentBaseCost (Δ κ fanCap pathCap : ℕ) : ℕ :=
  180 * Δ + 30 * κ + 75 * fanCap + 75 * pathCap + 420

def msvaAugmentSpec (w : ℕ) : Spec MSVAAugmentArg where
  pre := fun a args =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ) (candFP : ℕ) (candPP : ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.st.steps.length, candFP, a.st.candF.length,
          candPP, a.st.candP.length, a.κ] ∧
        GraphInc a.es a.head a.next ∧
        (∀ z : Fin a.n, G.deg z ≤ a.Δ) ∧
        MSVAInv G a.κ a.φ a.e a.x a.ℓ a.st ∧
        a.st.candP.length < 2 * a.ℓ ∧
        a.st.steps.length ≤ a.maxCap ∧
        1 ≤ a.ℓ ∧
        (∀ r ∈ a.st.steps, r.fan.length ≤ a.fanCap) ∧
        (∀ r ∈ a.st.steps, r.fullPath.length ≤ a.pathCap) ∧
        a.st.candF.length ≤ a.fanCap ∧ a.st.candP.length ≤ a.pathCap ∧
        a.κ + 1 < 2 ^ w ∧ 6 < 2 ^ w⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList a.st.psi) *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list visVP (visVList a.st.visV) *
      Assn.list visEP (visEList a.st.visE) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap a.st.steps *
      Assn.list candFP (finPad a.fanCap a.st.candF) *
      Assn.list candPP (finPad a.pathCap a.st.candP)
  post := fun a args r =>
    let G := EdgeGraph.ofEdgeList a.es a.hloop
    let C := chainSum (chainOfSteps a.e a.st.steps) (chainSum a.st.candF a.st.candP)
    ⨆ (eP : ℕ) (headP : ℕ) (nextP : ℕ) (colP : ℕ) (usedP : ℕ) (visVP : ℕ) (visEP : ℕ)
      (stkMetaP : ℕ) (stkFanP : ℕ) (stkPathP : ℕ) (candFP : ℕ) (candPP : ℕ)
      (φ' : Fin a.es.length → Option ℕ),
      ⌜args = [eP, headP, nextP, colP, usedP, visVP, visEP, stkMetaP, stkFanP, stkPathP,
          a.fanCap, a.pathCap, a.st.steps.length, candFP, a.st.candF.length,
          candPP, a.st.candP.length, a.κ] ∧
        r = 1 ∧
        G.IsPartialColoring a.κ φ' ∧
        G.ExtendsToEdge a.κ a.φ φ' a.e ∧
        G.uncolored φ' = (G.uncolored a.φ).erase a.e ∧
        (G.uncolored φ').card + 1 = (G.uncolored a.φ).card ∧
        (∀ e' ∉ C, φ' e' = a.φ e')⌝ *
      Assn.list eP (edgeCells (toNatEdges a.es)) *
      Assn.list headP a.head * Assn.list nextP a.next *
      Assn.list colP (colList φ') *
      Assn.list usedP (List.replicate (a.κ + 1) 0) *
      Assn.list visVP (List.replicate a.n 0) *
      Assn.list visEP (List.replicate a.es.length 0) *
      msvaStackAssn stkMetaP stkFanP stkPathP a.fanCap a.pathCap a.maxCap ([] : List (StepRecord (Fin a.n) (Fin a.es.length))) *
      Assn.list candFP (List.replicate a.fanCap 0) *
      Assn.list candPP (List.replicate a.pathCap 0)

private theorem msvaAugmentProg_omeets {w : ℕ} {p : Program} {f shiftP findCommP zeroP cleanAllP : ℕ}
    (isPriv : ℕ → Bool)
    (hp : p.procs[f]? = some (msvaAugmentProg shiftP findCommP zeroP cleanAllP))
    (hshift : OMeets (Oracle.priv isPriv) w p shiftP
      (((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30).toOSpec Unit))
    (hcomm : OMeets (Oracle.priv isPriv) w p findCommP
      (((findCommonMissingSpec w).withCost fun a _ =>
        90 * ((EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + (EdgeGraph.ofEdgeList a.es a.hloop).deg a.v) +
          30 * a.κ + 170).toOSpec Unit))
    (hzero : OMeets (Oracle.priv isPriv) w p zeroP
      (((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40).toOSpec Unit))
    (hclean : OMeets (Oracle.priv isPriv) w p cleanAllP
      (((cleanAllFramesSpec w).withCost fun a _ =>
        a.steps.length * framePot a.fanCap a.pathCap + 35).toOSpec Unit)) :
    OMeets (Oracle.priv isPriv) w p f
      (((msvaAugmentSpec w).withCost fun a _ =>
        msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
          a.st.steps.length * framePot a.fanCap a.pathCap).toOSpec Unit) := by
  sep_enter ⟨n, es, hloop, head, next, Δ, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, st⟩
    with hinc hdeg hinv hPlt hmax hℓ hF hP hcFcap hcPcap hκ_lt hw
  set G := EdgeGraph.ofEdgeList es hloop
  set C := chainSum (chainOfSteps e st.steps) (chainSum st.candF st.candP)
  have hcand := hinv.hcand
  have hFne : st.candF ≠ [] := hcand.hF.1.nonempty
  have hFnd : st.candF.Nodup := hcand.hF.1.nodup
  have hPne : st.candP ≠ [] := hcand.hPne
  have hPnd : st.candP.Nodup := by
    cases hp : st.candP with
    | nil => exact absurd hp hPne
    | cons hd tl =>
      have hnd_app : (st.candF ++ tl).Nodup := by simpa [chainSum, hp] using hcand.hshFP.1.nodup
      have hhd_mem : hd ∈ st.candF := by
        have : hd = chainStart st.candP hPne := by simp [chainStart, hp]
        rw [this, hcand.hPstart]; exact chainEnd_mem hFne
      have hhd_not_tl : hd ∉ tl := fun h => (List.nodup_append.mp hnd_app).2.2 hd hhd_mem hd h rfl
      exact List.nodup_cons.mpr ⟨hhd_not_tl, (List.nodup_append.mp hnd_app).2.1⟩
  have hFP_disj : ∀ e' ∈ st.candF, e' ∈ st.candP → e' = chainEnd st.candF hFne := by
    intro e' heF heP
    cases hp : st.candP with
    | nil => exact absurd hp hPne
    | cons hd tl =>
      rw [hp] at heP
      rcases List.mem_cons.mp heP with rfl | hetl
      · have : e' = chainStart st.candP hPne := by simp [chainStart, hp]
        rw [this, hcand.hPstart]
      · exfalso
        have hnd_app : (st.candF ++ tl).Nodup := by simpa [chainSum, hp] using hcand.hshFP.1.nodup
        exact (List.nodup_append.mp hnd_app).2.2 e' heF e' hetl rfl
  have hC_disj : ∀ e' ∈ chainOfSteps e st.steps, e' ∈ chainSum st.candF st.candP →
      e' = chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) := by
    intro e' heC heFP
    cases hsum : chainSum st.candF st.candP with
    | nil => exact absurd hsum (chainSum_ne_nil hFne)
    | cons hd tl =>
      rw [hsum] at heFP
      rcases List.mem_cons.mp heFP with rfl | hetl
      · have : e' = chainStart (chainSum st.candF st.candP) (chainSum_ne_nil hFne) := by
          simp [chainStart, hsum]
        rw [this, chainStart_chainSum hFne, hcand.hstart]
      · exfalso
        have hnd_app : (chainOfSteps e st.steps ++ tl).Nodup := by
          have h1 := hcand.hshAll.1.nodup
          dsimp only [chainSum] at h1
          rw [show st.candF ++ st.candP.tail = hd :: tl from hsum] at h1
          exact h1
        exact (List.nodup_append.mp hnd_app).2.2 e' heC e' hetl rfl
  have hψ_final : shift (shift st.psi st.candF) st.candP = shift φ C := by
    rw [hinv.hpsi,
      shift_chainSum hFnd hPnd hFne hPne hcand.hPstart.symm hFP_disj,
      shift_chainSum hcand.hshC.1.nodup hcand.hshFP.1.nodup
        (chainOfSteps_ne_nil e st.steps) (chainSum_ne_nil hFne)
        (by rw [chainStart_chainSum hFne]; exact hcand.hstart.symm) hC_disj]
  have hhappy_FP : IsHappyChain G κ st.psi (chainSum st.candF st.candP) := by
    rw [hinv.hpsi]
    rcases hcand.hInv3 with ⟨hhappyF, hP1⟩ | ⟨_, _, _, _, hlen_or⟩
    · have hsum_eq : chainSum st.candF st.candP = st.candF := by
        rw [hP1]; unfold chainSum; simp
      rwa [hsum_eq]
    · rcases hlen_or with h2ℓ | ⟨_, _, hhappyFP⟩
      · omega
      · exact hhappyFP
  have hhappy_C : IsHappyChain G κ φ C := by
    refine IsHappyChain.of_sum hcand.hshC (by rwa [← hinv.hpsi])
      (by rw [chainStart_chainSum hFne]; exact hcand.hstart.symm) hC_disj
  have hCne : C ≠ [] := hhappy_C.1.1.nonempty
  have hC_start : chainStart C hCne = e := by
    rw [chainStart_chainSum (chainOfSteps_ne_nil e st.steps), chainStart_chainOfSteps]
  have hC_end : chainEnd C hCne = chainEnd st.candP hPne := by
    unfold C
    rw [chainEnd_chainSum (chainOfSteps_ne_nil e st.steps) (chainSum_ne_nil hFne)
          (by rw [chainStart_chainSum hFne]; exact hcand.hstart.symm),
        chainEnd_chainSum hFne hPne hcand.hPstart.symm]
  have hψ_ne0 : ∀ e' : Fin es.length, st.psi e' ≠ some 0 := fun e' h0 => by
    rw [hinv.hpsi] at h0
    have := (hcand.hshC.2.2.1 e' (by simp [G, EdgeGraph.ofEdgeList]) 0 h0).1; omega
  have hψF_ne0 : ∀ e' : Fin es.length, shift st.psi st.candF e' ≠ some 0 := fun e' h0 => by
    rw [hinv.hpsi] at h0
    have := (hcand.hshF.2.2.1 e' (by simp [G, EdgeGraph.ofEdgeList]) 0 h0).1; omega
  have hψC_prop : G.IsPartialColoring κ (shift φ C) := hhappy_C.1.2.2
  have hPpos : 1 ≤ st.candP.length := List.length_pos_iff.mpr hPne
  have hFpos : 1 ≤ st.candF.length := List.length_pos_iff.mpr hFne
  have hPpad : (finPad pathCap st.candP).length = pathCap := length_finPad hcPcap
  have hFpad : (finPad fanCap st.candF).length = fanCap := length_finPad hcFcap
  set endE_e := chainEnd st.candP hPne
  have hendE_get : (finPad pathCap st.candP)[st.candP.length - 1]'(by omega) = endE_e.val := by
    rw [finPad_getElem (by omega) (by omega)]
    congr 1; exact (List.getLast_eq_getElem hPne).symm
  set uE : Fin n := (es[endE_e.val]'endE_e.isLt).1
  set vE : Fin n := (es[endE_e.val]'endE_e.isLt).2
  have hends_eq : G.ends endE_e = s(uE, vE) := rfl
  have huE_mem : uE ∈ G.ends (chainEnd C hCne) := by rw [hC_end, hends_eq]; exact Sym2.mem_mk_left _ _
  have hvE_mem : vE ∈ G.ends (chainEnd C hCne) := by rw [hC_end, hends_eq]; exact Sym2.mem_mk_right _ _
  have hcomm_ne : (G.miss κ (shift φ C) uE ∩ G.miss κ (shift φ C) vE).Nonempty := by
    obtain ⟨u', v', huv', hne'⟩ := hhappy_C.2.2.2
    rw [hC_end, hends_eq, Sym2.eq_iff] at huv'
    rcases huv' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne'
    · rwa [Finset.inter_comm]
  set c_val := commonMissVal hloop κ (shift φ C) uE vE
  have hc_mem : c_val ∈ G.miss κ (shift φ C) uE ∩ G.miss κ (shift φ C) vE := by
    unfold c_val commonMissVal
    have hne' : ((EdgeGraph.ofEdgeList es hloop).miss κ (shift φ C) uE ∩
        (EdgeGraph.ofEdgeList es hloop).miss κ (shift φ C) vE).Nonempty := hcomm_ne
    rw [dite_eq_left_of_eq_true (eq_true hne')]
    exact Finset.min'_mem _ hne'
  have hc_miss : ∀ w ∈ G.ends (chainEnd C hCne), c_val ∈ G.miss κ (shift φ C) w := by
    intro w hw
    rw [hC_end, hends_eq, Sym2.mem_iff] at hw
    rcases hw with rfl | rfl
    · exact (Finset.mem_inter.mp hc_mem).1
    · exact (Finset.mem_inter.mp hc_mem).2
  have hc_pos : 1 ≤ c_val := (EdgeGraph.mem_miss.mp (Finset.mem_inter.mp hc_mem).1).1.1
  set φ' := aug φ C hCne c_val
  have hcol_set : (colList (shift φ C)).set endE_e.val c_val = colList φ' := by
    have h1 : (colList (shift φ C)).set endE_e.val c_val =
        colList (Function.update (shift φ C) endE_e (some c_val)) := by
      simpa [show c_val ≠ 0 by omega] using colList_set_eq_update (shift φ C) endE_e c_val
    rw [h1]; congr 1
    unfold φ' aug
    rw [hC_end]
  have hvalid : ValidSteps hloop κ φ e x ℓ st.steps := hinv.hsteps
  have hsuppV : ∀ v r, st.visV v = some r → ∃ hr : r < st.steps.length, v ∈ chainVerts G st.steps[r].fan :=
    fun v r h => (hinv.hvisV v r).mp h
  have hsuppE : ∀ e' r, st.visE e' = some r → ∃ hr : r < st.steps.length, e' ∈ internalEdges st.steps[r].path :=
    fun e' r h => (hinv.hvisE e' r).mp h
  have hdeg_u : (EdgeGraph.ofEdgeList es hloop).deg uE ≤ Δ := hdeg uE
  have hdeg_v : (EdgeGraph.ofEdgeList es hloop).deg vE ≤ Δ := hdeg vE
  have hzeroF : zeroSliceList (finPad fanCap st.candF) 0 st.candF.length = List.replicate fanCap 0 :=
    zeroSliceList_finPad_all hcFcap
  have hzeroP : zeroSliceList (finPad pathCap st.candP) 0 st.candP.length = List.replicate pathCap 0 :=
    zeroSliceList_finPad_all hcPcap
  sep_step from ⟨es.length, st.psi, st.candF, fanCap⟩
  sep_step from ⟨es.length, shift st.psi st.candF, st.candP, pathCap⟩
  sep_apply (congrArg (Assn.list colP) (congrArg colList hψ_final))
  sep_step
  subst hlastIdx
  sep_step
  have hendE_eq : endE = endE_e.val := by rw [hendE, hendE_get]
  have hec_len : (edgeCells (toNatEdges es)).length = es.length + es.length := by
    rw [length_edgeCells, length_toNatEdges]
  have hu_get : (edgeCells (toNatEdges es))[endE_e.val + endE_e.val]'(by omega) = uE.val := by
    rw [edgeCells_getElem_fst (by rw [length_toNatEdges]; exact endE_e.isLt)]
    simp [toNatEdges, uE]
  have hv_get : (edgeCells (toNatEdges es))[endE_e.val + endE_e.val + 1]'(by omega) = vE.val := by
    rw [edgeCells_getElem_snd (by rw [length_toNatEdges]; exact endE_e.isLt)]
    simp [toNatEdges, vE]
  sep_step
  sep_step
  sep_step
  have hu_eq : u = uE.val := by rw [hu, ← hu_get]; congr 1; omega
  have hv_eq : v = vE.val := by rw [hv, ← hv_get]; congr 1; omega
  sep_step from ⟨n, es, hloop, head, next, κ, shift φ C, uE, vE⟩
  sep_step
  have hcol_set' : (colList (shift φ C)).set endE c_val = colList φ' := by
    rw [hendE_eq]; exact hcol_set
  sep_apply (congrArg (Assn.list colP) hcol_set')
  sep_step from (finPad fanCap st.candF, 0, st.candF.length)
  sep_step from (finPad pathCap st.candP, 0, st.candP.length)
  sep_apply (congrArg (Assn.list candFP) hzeroF)
  sep_apply (congrArg (Assn.list candPP) hzeroP)
  sep_step from ⟨n, es, hloop, κ, φ, e, x, ℓ, fanCap, pathCap, maxCap, st.steps, st.visV, st.visE⟩
  sep_run
  · unfold msvaAugmentBaseCost; omega
  · exact hhappy_C.aug_isPartialColoring hc_miss
  · rw [← hC_start]; exact hhappy_C.aug_extendsToEdge hcand.hAllCol hc_miss
  · rw [← hC_start]; exact hhappy_C.uncolored_aug hcand.hAllCol c_val
  · have hunc : G.uncolored φ' = (G.uncolored φ).erase e := by
      rw [← hC_start]; exact hhappy_C.uncolored_aug hcand.hAllCol c_val
    rw [hunc]
    have he_unc : e ∈ G.uncolored φ := EdgeGraph.mem_uncolored.mpr
      ⟨by simp [G, EdgeGraph.ofEdgeList], by rw [← hC_start]; exact hhappy_C.1.2.1⟩
    exact Finset.card_erase_add_one he_unc
  · intro e' he'; exact aug_of_not_mem hCne c_val he'

theorem msvaAugmentProg_meetsPriv {w : ℕ} {p : Program} {f shiftP findCommP zeroP cleanAllP : ℕ}
    (hp : p.procs[f]? = some (msvaAugmentProg shiftP findCommP zeroP cleanAllP))
    (hshift : MeetsPriv w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hcomm : MeetsPriv w p findCommP ((findCommonMissingSpec w).withCost fun a _ =>
      90 * ((EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + (EdgeGraph.ofEdgeList a.es a.hloop).deg a.v) +
        30 * a.κ + 170))
    (hzero : MeetsPriv w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hclean : MeetsPriv w p cleanAllP ((cleanAllFramesSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35)) :
    MeetsPriv w p f ((msvaAugmentSpec w).withCost fun a _ =>
      msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
        a.st.steps.length * framePot a.fanCap a.pathCap) :=
  fun isPriv => msvaAugmentProg_omeets isPriv hp (hshift isPriv) (hcomm isPriv) (hzero isPriv)
    (hclean isPriv)

theorem msvaAugmentProg_meets {w : ℕ} {p : Program} {f shiftP findCommP zeroP cleanAllP : ℕ}
    (hp : p.procs[f]? = some (msvaAugmentProg shiftP findCommP zeroP cleanAllP))
    (hshift : Meets w p shiftP ((shiftChainSpec w).withCost fun a _ => 35 * a.C.length + 30))
    (hcomm : Meets w p findCommP ((findCommonMissingSpec w).withCost fun a _ =>
      90 * ((EdgeGraph.ofEdgeList a.es a.hloop).deg a.u + (EdgeGraph.ofEdgeList a.es a.hloop).deg a.v) +
        30 * a.κ + 170))
    (hzero : Meets w p zeroP ((zeroSliceSpec w).withCost fun a _ => 35 * (a.2.2 - a.2.1) + 40))
    (hclean : Meets w p cleanAllP ((cleanAllFramesSpec w).withCost fun a _ =>
      a.steps.length * framePot a.fanCap a.pathCap + 35)) :
    Meets w p f ((msvaAugmentSpec w).withCost fun a _ =>
      msvaAugmentBaseCost a.Δ a.κ a.fanCap a.pathCap +
        a.st.steps.length * framePot a.fanCap a.pathCap) :=
  meets_iff_omeets_none.mpr <|
    msvaAugmentProg_omeets (fun _ => false) hp (meets_iff_omeets_none.mp hshift)
      (meets_iff_omeets_none.mp hcomm) (meets_iff_omeets_none.mp hzero)
      (meets_iff_omeets_none.mp hclean)

end Vizing.MSVAProg
