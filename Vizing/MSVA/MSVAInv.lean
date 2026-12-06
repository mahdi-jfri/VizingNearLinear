module

public import Vizing.MSVA.MSVA

/-!
# MSVA Loop Invariant, Lemma 5.4 (Valid Input), and Lemma 5.5 (Never Fail)

This file defines the loop invariant `MSVAInv` (incorporating `Inv1`–`Inv3` of [BernshteynD23],
Section 5, plus per-step invariants enabling direct rollback and the multigraph `Chain1`
condition) and proves:
- `lemma_5_4` (**Lemma 5.4 of [BernshteynD23]**, multigraph form): the input passed to `NextChain`
  at line 15 of Algorithm 5.3 is valid, **including** the missing precondition
  `β_next ∉ M(ψ_next, u)` required by Lemma 5.3.
- `lemma_5_5` (**Lemma 5.5 of [BernshteynD23]**, multigraph form): Algorithm 5.3 never reaches
  `FAIL` (line 24).
-/

@[expose] public section

namespace Vizing.MSVA

variable {V E : Type*}

/-! ### Helper lemmas for path vertices, penultimate edge, scanning, and happy sums -/

/-- `walkVerts` along a maximal alternating path `Q` recovers its vertex sequence, and its
last element equals `G.maxAltPathEnd`. -/
theorem walkVerts_maxAltPath_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {y : V} (hmiss : α ∈ G.miss κ φ y ∨ β ∈ G.miss κ φ y) :
    let Q := G.maxAltPath κ φ α β y
    let vs := walkVerts G y Q
    G.WalkVertices Q vs ∧ vs.Nodup ∧
      vs.getLast (walkVerts_ne_nil G y Q) = G.maxAltPathEnd κ φ α β y := by
  intro Q vs
  have hmax := G.maxAltPath_spec hφ hα hβ hmiss
  obtain ⟨vs', hw, hhead, hlast, hnodup⟩ := hmax.1.1
  have heq : vs = vs' := walkVerts_eq_of_walkVertices hw hhead
  refine ⟨heq ▸ hw, heq ▸ hnodup, ?_⟩
  have hne' : vs' ≠ [] := heq ▸ walkVerts_ne_nil G y Q
  rw [List.getLast?_eq_some_getLast hne', Option.some.injEq] at hlast
  simpa [heq] using hlast

/-- For a prefix `P.take m` (`3 ≤ m < P.length`) of `maxPathChain`, the penultimate edge
`e_pen = Q[m - 3]` is an internal edge of `P.take m`, is incident to `u = vs[m - 2]`, and has
color `c_last = if (m - 2) % 2 = 0 then α else β` under `shift φ (P.take m)`. -/
theorem shift_maxPathChain_take_penultimate [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {α β : ℕ} (hα : α ∈ Finset.Icc 1 κ) (hβ : β ∈ Finset.Icc 1 κ)
    {e : E} (he : e ∈ G.edges) (hnone : φ e = none)
    {x : V} (hx : x ∈ G.ends e) (hαx : α ∈ G.miss κ φ x)
    (hβy : β ∈ G.miss κ φ (G.otherEnd hx))
    {m : ℕ} (hm3 : 3 ≤ m) (hm_lt : m < (maxPathChain G κ φ α β e hx).length) :
    let P := maxPathChain G κ φ α β e hx
    let Q := G.maxAltPath κ φ α β (G.otherEnd hx)
    let vs := walkVerts G (G.otherEnd hx) Q
    let e_pen := Q[m - 3]'(by simp [Q, maxPathChain] at hm_lt ⊢; omega)
    let u := vs[m - 2]'(by rw [walkVerts_length]; simp [Q, maxPathChain] at hm_lt ⊢; omega)
    let c_last := if (m - 2) % 2 = 0 then α else β
    e_pen ∈ internalEdges (P.take m) ∧
      u ∈ G.ends e_pen ∧
      shift φ (P.take m) e_pen = some c_last := by
  intro P Q vs e_pen u c_last
  have hltQ : m - 2 < Q.length := by simp [Q, maxPathChain] at hm_lt ⊢; omega
  have hlt3 : m - 3 < Q.length := by omega
  have hmax := G.maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have hQne : Q ≠ [] := List.ne_nil_of_length_pos (by omega)
  have halt : EdgeGraph.AltColors φ α β Q := (hmax.symm.first_altColors_of_miss hβy hQne).1
  obtain ⟨hw, hnodup, _⟩ := walkVerts_maxAltPath_spec hφ hα hβ (Or.inr hβy)
  have hstep := hw.2 (m - 3) hlt3
  have hu_mem : u ∈ G.ends e_pen := by
    rw [hstep.2]
    have hidx : m - 3 + 1 = m - 2 := by omega
    simp only [hidx]
    exact Sym2.mem_mk_right _ _
  have htake_tail : (P.take m).tail = Q.take (m - 1) := by
    cases m with
    | zero => omega
    | succ k => rfl
  have hpen_int : e_pen ∈ internalEdges (P.take m) := by
    rw [internalEdges, List.mem_toFinset, htake_tail]
    have hdl : (Q.take (m - 1)).dropLast = Q.take (m - 2) := by
      rw [List.dropLast_eq_take, List.length_take, Nat.min_eq_left (by omega), List.take_take]
      congr 1; omega
    rw [hdl]
    have hget : (Q.take (m - 2))[m - 3]'(by rw [List.length_take]; omega) = e_pen :=
      List.getElem_take
    rw [← hget]
    exact List.getElem_mem _
  have hdecomp := shift_maxPathChain_take_eq hφ hα hβ he hnone hx hαx hβy (by omega) (le_of_lt hm_lt)
  have hpen_ne_e : e_pen ≠ e := by
    intro heq
    have hc : φ e_pen = some (if (m - 3) % 2 = 0 then α else β) := halt (m - 3) hlt3
    rw [heq, hnone] at hc
    simp at hc
  have hpen_ne_m2 : e_pen ≠ Q[m - 2]'hltQ := by
    intro heq
    have hinj := List.nodup_iff_injective_getElem.mp hmax.1.1.nodup
    have hfin := hinj (a₁ := ⟨m - 3, hlt3⟩) (a₂ := ⟨m - 2, hltQ⟩) heq
    have := congrArg Fin.val hfin; dsimp at this; omega
  have hpen_mem_take : e_pen ∈ Q.take (m - 2) := by
    have hget : (Q.take (m - 2))[m - 3]'(by rw [List.length_take]; omega) = e_pen :=
      List.getElem_take
    rw [← hget]
    exact List.getElem_mem _
  have hcol_orig : φ e_pen = some (if (m - 2) % 2 = 0 then β else α) := by
    have hc := halt (m - 3) hlt3
    by_cases hp : (m - 2) % 2 = 0
    · have hp3 : (m - 3) % 2 = 1 := by omega
      simp only [hp3, hp, ↓reduceIte] at hc ⊢
      exact hc
    · have hp3 : (m - 3) % 2 = 0 := by omega
      simp only [hp3, hp, ↓reduceIte] at hc ⊢
      exact hc
  have hcol_shift : shift φ (P.take m) e_pen = some c_last := by
    change shift φ ((maxPathChain G κ φ α β e hx).take m) e_pen = some c_last
    rw [hdecomp, Function.update_of_ne hpen_ne_e]
    rw [flipPath_of_mem _ _ _ hpen_mem_take,
      Function.update_of_ne hpen_ne_m2, hcol_orig]
    dsimp only [c_last]
    by_cases hp : (m - 2) % 2 = 0
    · simp only [hp, ↓reduceIte, swapColor]
      have hne_ab : α ≠ β := hmax.ne_colors_of_ne_nil hQne
      simp [hne_ab.symm]
    · simp only [hp, ↓reduceIte, swapColor]
  exact ⟨hpen_int, hu_mem, hcol_shift⟩

/-- If `scanIntersection` returns `none` on `(u, F, P)` where `F` is a fan around `u` and `P`
is either `[chainEnd F]` or a prefix of `maxPathChain` from `End(F)`, then `visV` is `none`
on all of `V(F + P)` and `visE` is `none` on all of `E(F + P)`. -/
theorem scanIntersection_eq_none_spec [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E}
    {visV : V → Option ℕ} {visE : E → Option ℕ} {u : V} {F P : List E}
    (hF : IsFan G u F)
    (hwalk : G.WalkVertices P.tail (walkVerts G (fanVEnd G u F hF) P.tail))
    (hhead : ∀ e' ∈ P.tail, e' ∈ G.edges)
    (hscan : scanIntersection G visV visE u F P = none) :
    (∀ v ∈ chainVerts G (chainSum F P), visV v = none) ∧
      (∀ e' ∈ chainEdges (chainSum F P), visE e' = none) := by
  have _ := hhead
  unfold scanIntersection at hscan
  cases hv : scanFanVerts (E := E) visV (u :: fanLeaves G u F) with
  | some hit => rw [hv] at hscan; simp at hscan
  | none =>
    rw [hv] at hscan
    cases he : scanFanEdges (V := V) visE F with
    | some hit => rw [he] at hscan; simp at hscan
    | none =>
      rw [he] at hscan
      rw [fanLeaves_getLastD_eq_fanVEnd hF] at hscan
      have hFV : ∀ v ∈ chainVerts G F, visV v = none := fun v hmem =>
        (scanFanVerts_eq_none_iff visV _).mp hv v ((mem_fanLeaves_iff hF v).mpr hmem)
      have hFE : ∀ e' ∈ F, visE e' = none := (scanFanEdges_eq_none_iff visE F).mp he
      obtain ⟨hPE, hPV⟩ := (scanPathTail_eq_none_iff G visV visE _ P.tail 0).mp hscan
      have hget_tail : ∀ (l : List V) (k : ℕ) (hk : k + 1 < l.length), l[k + 1] ∈ l.tail := by
        rintro (_ | ⟨a, t⟩) k hk
        · simp at hk
        · simp only [List.tail_cons, List.getElem_cons_succ]; exact List.getElem_mem _
      refine ⟨fun v hv_mem => ?_, fun e' he_mem => ?_⟩
      · obtain ⟨e', he'sum, hve'⟩ := mem_chainVerts.mp hv_mem
        rw [mem_chainSum_iff] at he'sum
        rcases he'sum with he'F | he'P
        · exact hFV v (mem_chainVerts.mpr ⟨e', he'F, hve'⟩)
        · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he'P
          have hstep := hwalk.2 i hi
          rw [hstep.2, Sym2.mem_iff] at hve'
          set vs := walkVerts G (fanVEnd G u F hF) P.tail
          rcases hve' with rfl | rfl
          · cases i with
            | zero =>
              have h0 : vs[0]'(by rw [walkVerts_length]; omega) = fanVEnd G u F hF := by
                have hhd := walkVerts_head? G (fanVEnd G u F hF) P.tail
                have hne : vs ≠ [] := walkVerts_ne_nil _ _ _
                have hget0 : vs.head? = some (vs[0]'(List.length_pos_iff.mpr hne)) := by
                  rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero]
                rw [hget0, Option.some.injEq] at hhd
                exact hhd
              rw [h0]
              exact hFV _ (mem_chainVerts.mpr ⟨chainEnd F hF.1.nonempty,
                chainEnd_mem hF.1.nonempty, G.otherEnd_mem _⟩)
            | succ j =>
              exact hPV _ (hget_tail vs j (by rw [walkVerts_length]; omega))
          · exact hPV _ (hget_tail vs i (by rw [walkVerts_length]; omega))
      · rw [chainEdges, List.mem_toFinset, mem_chainSum_iff] at he_mem
        rcases he_mem with h1 | h2
        · exact hFE e' h1
        · exact hPE e' h2

/-- Combining a `φ`-shiftable chain `C` with a `(Shift(φ, C))`-happy chain `D` yields a
`φ`-happy chain `C + D`. -/
theorem IsHappyChain.of_sum [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {C D : List E}
    (hC : IsShiftable G κ φ C) (hD : IsHappyChain G κ (shift φ C) D)
    (hlink : chainEnd C hC.1.nonempty = chainStart D hD.1.1.nonempty)
    (hdisj : ∀ e' ∈ C, e' ∈ D → e' = chainEnd C hC.1.nonempty) :
    IsHappyChain G κ φ (chainSum C D) := by
  have hsh : IsShiftable G κ φ (chainSum C D) := hC.sum hD.1 hlink hdisj
  refine ⟨hsh, ?_⟩
  rw [← shift_chainSum hC.1.nodup hD.1.1.nodup hC.1.nonempty hD.1.1.nonempty hlink hdisj,
    chainEnd_chainSum hC.1.nonempty hD.1.1.nonempty hlink]
  exact hD.2

/-! ### Candidate and MSVA loop invariants (`Inv1`–`Inv3`) -/

/-- Candidate-chain invariant relative to a committed prefix `steps` (formalizing
`Inv1`–`Inv3` of [BernshteynD23], Section 5, plus the multigraph `Chain1` disjoint-colors
condition when `vEnd(F) = vStart(F)`). -/
structure CandInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) (x : V) (ℓ : ℕ)
    (steps : List (StepRecord V E))
    (candF : List E) (candPivot : V) (candP : List E)
    (candAlpha candBeta : ℕ) : Prop where
  /-- `C = chainOfSteps e steps` is `φ`-shiftable. -/
  hshC : IsShiftable G κ φ (chainOfSteps e steps)
  /-- `candF` is a fan with pivot `candPivot`. -/
  hF : IsFan G candPivot candF
  /-- `Inv1` (edge): `Start(candF) = End(C)`. -/
  hstart : chainStart candF hF.1.nonempty = chainEnd (chainOfSteps e steps) (chainOfSteps_ne_nil e steps)
  /-- `Inv1` (vertex): if `steps = []` then `candPivot = x`; otherwise `candPivot` is the
  penultimate vertex of the last committed path `P_{k-1}` (so `vStart(F) = vEnd(C)`). -/
  hpivot : if h : steps = [] then candPivot = x
           else ∃ hFlast : IsFan G (steps.getLast h).pivot (steps.getLast h).fan,
             candPivot = (walkVerts G (fanVEnd G (steps.getLast h).pivot (steps.getLast h).fan hFlast)
               (steps.getLast h).path.tail).getD ((steps.getLast h).truncLen - 2) (steps.getLast h).pivot
  /-- `candF` is `ψ`-shiftable where `ψ = Shift(φ, C)`. -/
  hshF : IsShiftable G κ (shift φ (chainOfSteps e steps)) candF
  /-- `candF.tail` is colored under `ψ`. -/
  hFcol : ∀ e' ∈ candF.tail, shift φ (chainOfSteps e steps) e' ≠ none
  /-- `candP` is nonempty, starts at `End(candF)`, and has length `≤ 2ℓ`. -/
  hPne : candP ≠ []
  hPstart : chainStart candP hPne = chainEnd candF hF.1.nonempty
  hPlen : candP.length ≤ 2 * ℓ
  /-- `candF + candP` is `ψ`-shiftable and its tail is colored under `ψ`. -/
  hshFP : IsShiftable G κ (shift φ (chainOfSteps e steps)) (chainSum candF candP)
  hFPcol : ∀ e' ∈ (chainSum candF candP).tail, shift φ (chainOfSteps e steps) e' ≠ none
  /-- `Inv2`: `C + candF + candP` is non-intersecting and `φ`-shiftable, with colored tail. -/
  hnonint : IsNonIntersecting G (stepPairs steps ++ [(candF, candP)])
  hshAll : IsShiftable G κ φ (chainSum (chainOfSteps e steps) (chainSum candF candP))
  hAllCol : ∀ e' ∈ (chainSum (chainOfSteps e steps) (chainSum candF candP)).tail, φ e' ≠ none
  /-- `Inv3` (plus exact `FirstChain`/`NextChain` structure and multigraph `Chain1` condition):
  either `candF` is `ψ`-happy and `candP = [End(candF)]`, or `(candF, candP)` is a
  `(ψ, candAlpha, candBeta)`-Vizing chain that is either length `2ℓ` or `ψ`-happy. -/
  hInv3 :
    (IsHappyChain G κ (shift φ (chainOfSteps e steps)) candF ∧
      candP = [chainEnd candF hF.1.nonempty]) ∨
    (candAlpha ∈ G.miss κ (shift φ (chainOfSteps e steps)) candPivot ∧
      candBeta ∉ G.miss κ (shift φ (chainOfSteps e steps)) candPivot ∧
      IsVizingChain G κ (shift φ (chainOfSteps e steps)) candAlpha candBeta candPivot candF candP ∧
      (∀ (h : steps ≠ []),
        fanVEnd G candPivot candF hF =
          G.otherEnd (hF.2 _ (chainStart_mem hF.1.nonempty)) →
        candAlpha ≠ (steps.getLast h).alpha ∧ candAlpha ≠ (steps.getLast h).beta ∧
        candBeta ≠ (steps.getLast h).alpha ∧ candBeta ≠ (steps.getLast h).beta) ∧
      (candP.length = 2 * ℓ ∨
       (IsSuccessfulFan G κ (shift φ (chainOfSteps e steps)) candAlpha candBeta candPivot candF ∧
        candP = maxPathChain G κ (shift (shift φ (chainOfSteps e steps)) candF) candAlpha candBeta
          (chainEnd candF hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty)) ∧
        IsHappyChain G κ (shift φ (chainOfSteps e steps)) (chainSum candF candP))))

/-- Full loop invariant of Algorithm 5.3 (`MSVA`) at the start of every `while`-loop iteration. -/
structure MSVAInv [DecidableEq V] [DecidableEq E] (G : EdgeGraph V E) (κ : ℕ)
    (φ : E → Option ℕ) (e : E) (x : V) (ℓ : ℕ) (st : MSVAState V E) : Prop where
  hstartEdge : st.startEdge = e
  /-- Every committed step `r < k` satisfies `CandInv` relative to `steps.take r`, with
  `fullPath.length = 2ℓ`, `ℓ ≤ truncLen < 2ℓ`, and `path = fullPath.take truncLen`. -/
  hsteps : ∀ (r : ℕ) (hr : r < st.steps.length),
    let sr := st.steps[r]
    CandInv G κ φ e x ℓ (st.steps.take r) sr.fan sr.pivot sr.fullPath sr.alpha sr.beta ∧
      sr.fullPath.length = 2 * ℓ ∧
      ℓ ≤ sr.truncLen ∧ sr.truncLen < 2 * ℓ ∧
      sr.path = sr.fullPath.take sr.truncLen
  /-- The current candidate `(candF, candP)` satisfies `CandInv` relative to `st.steps`. -/
  hcand : CandInv G κ φ e x ℓ st.steps st.candF st.candPivot st.candP st.candAlpha st.candBeta
  /-- `st.psi = Shift(φ, C)`. -/
  hpsi : st.psi = shift φ (chainOfSteps e st.steps)
  /-- Exact characterization of `st.visV`: `visV v = some r ↔ r < k ∧ v ∈ V(F_r)`. -/
  hvisV : ∀ v r, st.visV v = some r ↔ ∃ hr : r < st.steps.length, v ∈ chainVerts G st.steps[r].fan
  /-- Exact characterization of `st.visE`: `visE e' = some r ↔ r < k ∧ e' ∈ EInt(P_r)`. -/
  hvisE : ∀ e' r, st.visE e' = some r ↔ ∃ hr : r < st.steps.length, e' ∈ internalEdges st.steps[r].path

/-! ### Basic projections from `MSVAInv` -/

theorem MSVAInv.step_fan_ne_nil [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    ∀ r ∈ st.steps, r.fan ≠ [] := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  exact (hinv.hsteps i hi).1.hF.1.nonempty

theorem MSVAInv.step_path_ne_nil [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    ∀ r ∈ st.steps, r.path ≠ [] := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨_, hflen, htr1, htr2, hpeq⟩ := hinv.hsteps i hi
  intro hnil
  have hlen := congrArg List.length hnil
  rw [hpeq, List.length_take, List.length_nil] at hlen
  omega

theorem MSVAInv.step_linkFP [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    ∀ r (hr : r ∈ st.steps),
      chainEnd r.fan (hinv.step_fan_ne_nil r hr) = chainStart r.path (hinv.step_path_ne_nil r hr) := by
  intro r hr
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  obtain ⟨hc, hflen, htr1, _, hpeq⟩ := hinv.hsteps i hi
  have hne : st.steps[i].path ≠ [] := hinv.step_path_ne_nil _ (List.getElem_mem hi)
  rw [chainStart_eq_getElem_zero hne]
  have h0 : st.steps[i].path[0]'(List.length_pos_iff.mpr hne) =
      st.steps[i].fullPath[0]'(List.length_pos_iff.mpr hc.hPne) := by
    simp only [hpeq, List.getElem_take]
  rw [h0, ← chainStart_eq_getElem_zero hc.hPne, hc.hPstart]

theorem MSVAInv.step_linkF [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st) :
    ∀ (i : ℕ) (hi : i < st.steps.length),
      chainStart st.steps[i].fan (hinv.step_fan_ne_nil _ (List.getElem_mem hi)) =
        if i = 0 then e
        else chainEnd st.steps[i - 1].path (hinv.step_path_ne_nil _ (List.getElem_mem (by omega))) := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    cases i with
    | zero =>
      have hc := (hinv.hsteps 0 hi).1
      simpa [List.take_zero, chainOfSteps, chainEnd] using hc.hstart
    | succ j =>
      have hc := (hinv.hsteps (j + 1) hi).1
      rw [hc.hstart]
      have hpreF : ∀ r ∈ st.steps.take (j + 1), r.fan ≠ [] :=
        fun r hr => hinv.step_fan_ne_nil r (List.mem_of_mem_take hr)
      have hpreP : ∀ r ∈ st.steps.take (j + 1), r.path ≠ [] :=
        fun r hr => hinv.step_path_ne_nil r (List.mem_of_mem_take hr)
      have hpreFP : ∀ r (hr : r ∈ st.steps.take (j + 1)),
          chainEnd r.fan (hpreF r hr) = chainStart r.path (hpreP r hr) :=
        fun r hr => hinv.step_linkFP r (List.mem_of_mem_take hr)
      have hpreLink : ∀ (r : ℕ) (hr : r < (st.steps.take (j + 1)).length),
          chainStart (st.steps.take (j + 1))[r].fan (hpreF _ (List.getElem_mem hr)) =
            if r = 0 then e
            else chainEnd (st.steps.take (j + 1))[r - 1].path (hpreP _ (List.getElem_mem (by omega))) := by
        intro r hr
        have hr_lt : r < j + 1 := by rw [List.length_take] at hr; omega
        have hstep := ih r hr_lt (by omega)
        simp only [List.getElem_take]
        simpa using hstep
      rw [chainEnd_chainOfSteps e (st.steps.take (j + 1)) hpreF hpreP hpreFP hpreLink]
      have hne_take : st.steps.take (j + 1) ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take, List.length_nil] at this; omega
      simp only [hne_take, ↓reduceDIte, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hgl : (st.steps.take (j + 1)).getLast hne_take = st.steps[j]'(by omega) := by
        rw [List.getLast_eq_getElem]
        have hlen : (st.steps.take (j + 1)).length = j + 1 := by
          rw [List.length_take]; omega
        simp only [hlen, Nat.add_sub_cancel, List.getElem_take]
      simp only [hgl]

/-! ### Lemma 5.4 (`ValidInput`) -/

/-- **Lemma 5.4 of [BernshteynD23]** (`arxiv.tex:2597-2619`, multigraph form):
when `candP.length = 2ℓ` (`ℓ ≥ 3`) and `ℓ ≤ ℓ' < 2ℓ`, the input `(ψ_next, uv, u, ℓ, α_next, β_next)`
passed to `NextChain` at line 15 of Algorithm 5.3 is valid:
1. `u ∈ G.ends uv`, `uv ∈ G.edges`, and `ψ_next uv = none`,
2. `β_next ∈ M(ψ_next, v)` where `v = otherEnd(u, uv)`,
3. `α_next ∈ M(ψ_next, u) \ M(ψ_next, v)`,
4. `β_next ∉ M(ψ_next, u)` (the missing precondition required by Lemma 5.3),
5. `ψ_next` is a proper partial `κ`-coloring (`ψ_next = Shift(φ, C + F_k + P_k)`).

Departure from [BernshteynD23]:
Lemma 5.4 in [BernshteynD23] only lists items (1)–(3) (`Input1`–`Input3`), omitting item (4)
`β_next ∉ M(ψ_next, u)`, which Lemma 5.3 requires to prevent `γ = β_next`. Here we prove all four
items simultaneously from `shift_maxPathChain_take_end_miss`. See `corrections/cited.md`,
"[BernshteynD23], Lemma 5.3 and Algorithm 5.2". -/
theorem lemma_5_4 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ : ℕ}
    {φ : E → Option ℕ} {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hge : ¬ st.candP.length < 2 * ℓ) :
    let Pk := st.candP.take ℓ'
    let β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    let α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    let ψ_next := shift st.psi (chainSum st.candF Pk)
    let yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    let vsK := walkVerts G yK Pk.tail
    let u := vsK.getD (ℓ' - 2) st.candPivot
    let uv := Pk.getLastD st.startEdge
    ∃ hu : u ∈ G.ends uv,
      G.IsPartialColoring κ ψ_next ∧
      uv ∈ G.edges ∧
      ψ_next uv = none ∧
      β_next ∈ G.miss κ ψ_next (G.otherEnd hu) ∧
      α_next ∈ G.miss κ ψ_next u ∧
      α_next ∉ G.miss κ ψ_next (G.otherEnd hu) ∧
      β_next ∉ G.miss κ ψ_next u ∧
      IsShiftable G κ st.psi (chainSum st.candF Pk) ∧
      (∀ e' ∈ (chainSum st.candF Pk).tail, st.psi e' ≠ none) ∧
      (∃ e_pen ∈ internalEdges Pk, e_pen ∈ G.edges ∧ u ∈ G.ends e_pen ∧
        ψ_next e_pen = some β_next) := by
  intro Pk β_next α_next ψ_next yK vsK u uv
  have hc := hinv.hcand
  have hF := hc.hF
  have hPlen_eq : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hge)
  -- Since `candP.length = 2 * ℓ ≥ 6 > 1`, we must be in the Vizing-chain branch of `hInv3`.
  have hviz_branch := hc.hInv3.resolve_left (by
    rintro ⟨_, hP1⟩
    have := congrArg List.length hP1
    simp at this; omega)
  obtain ⟨hαψ, hβψ, hViz, _, _⟩ := hviz_branch
  obtain ⟨hF', hhopF, hαF, hβF, m, hm1, hm_le, hPeq⟩ := hViz
  have hm_eq : m = 2 * ℓ := by
    have hlen := congrArg List.length hPeq
    rw [List.length_take, Nat.min_eq_left hm_le] at hlen
    omega
  set ψ := shift φ (chainOfSteps e st.steps)
  have hpsi_eq : st.psi = ψ := hinv.hpsi
  have hfullP_ge : 2 * ℓ ≤ (maxPathChain G κ (shift ψ st.candF) st.candAlpha st.candBeta
      (chainEnd st.candF hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))).length :=
    hm_eq ▸ hm_le
  let fullP := maxPathChain G κ (shift ψ st.candF) st.candAlpha st.candBeta
    (chainEnd st.candF hF.1.nonempty) (hF.2 _ (chainEnd_mem hF.1.nonempty))
  have hfullP_ge' : 2 * ℓ ≤ fullP.length := hfullP_ge
  have hℓ'_le : ℓ' ≤ fullP.length := le_trans (le_of_lt hℓ'2) hfullP_ge'
  have hℓ'_lt : ℓ' < fullP.length := lt_of_lt_of_le hℓ'2 hfullP_ge'
  have hPk_eq : Pk = fullP.take ℓ' := by
    dsimp only [Pk, fullP]
    rw [hPeq, List.take_take, Nat.min_eq_left (by omega)]
  have hψ_proper : G.IsPartialColoring κ ψ := hc.hshC.shift_proper
  have hψF_proper : G.IsPartialColoring κ (shift ψ st.candF) := hc.hshF.shift_proper
  have hαIcc : st.candAlpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαψ).1
  have hβIcc : st.candBeta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
  have hend_mem : chainEnd st.candF hF.1.nonempty ∈ G.edges :=
    hF.1.edges_mem _ (chainEnd_mem hF.1.nonempty)
  have hend_none : shift ψ st.candF (chainEnd st.candF hF.1.nonempty) = none :=
    shift_chainEnd hF.1.nodup hF.1.nonempty
  -- `chainSum candF Pk` is `ψ`-shiftable and shifts `ψ` to `shift (shift ψ candF) Pk`.
  have hcomb := vizing_chainSum_shiftable hF hc.hshF hc.hFcol hαψ hβF (m := ℓ')
    (by omega) hℓ'_le (Or.inl hℓ'_lt)
  change IsShiftable G κ ψ (chainSum st.candF (fullP.take ℓ')) ∧
      (∀ e' ∈ (chainSum st.candF (fullP.take ℓ')).tail, ψ e' ≠ none) ∧ _ at hcomb
  rw [← hPk_eq] at hcomb
  have hψ_next_eq : ψ_next = shift (shift ψ st.candF) Pk := by
    dsimp only [ψ_next]
    rw [hpsi_eq]
    have hPk_ne : Pk ≠ [] := by
      intro hnil
      have := congrArg List.length hnil
      rw [hPk_eq, List.length_take, Nat.min_eq_left hℓ'_le] at this
      simp at this; omega
    have hPsh : IsShiftable G κ (shift ψ st.candF) (fullP.take ℓ') :=
      isShiftable_maxPathChain_take hψF_proper hαIcc hβIcc hend_mem hend_none
        (hF.2 _ (chainEnd_mem hF.1.nonempty)) hαF hβF (by omega) hℓ'_le
    rw [← hPk_eq] at hPsh
    have hlink : chainEnd st.candF hF.1.nonempty = chainStart Pk hPk_ne := by
      rw [chainStart_eq_getElem_zero]; simp [hPk_eq, fullP, maxPathChain]
    have hdisj : ∀ e' ∈ st.candF, e' ∈ Pk → e' = chainEnd st.candF hF.1.nonempty := by
      intro e' heF heP
      have hPk_cons : Pk = chainEnd st.candF hF.1.nonempty ::
          (G.maxAltPath κ (shift ψ st.candF) st.candAlpha st.candBeta
            (fanVEnd G st.candPivot st.candF hF)).take (ℓ' - 1) := by
        rw [hPk_eq]; cases ℓ' with | zero => omega | succ k => rfl
      rw [hPk_cons, List.mem_cons] at heP
      rcases heP with rfl | het
      · rfl
      · have hav := vizing_tail_avoids_pivot hF hc.hshF hαψ hβF (m := ℓ')
          (by omega) hℓ'_le (Or.inl hℓ'_lt)
        exact absurd heF (hav e' (by rw [← hPk_eq, hPk_cons]; exact het)).2
    exact (shift_chainSum hF.1.nodup hPsh.1.nodup hF.1.nonempty hPk_ne hlink hdisj).symm
  -- Identify `u`, `v`, and `uv` in terms of `Q = maxAltPath ...` and `vs = walkVerts G y Q`.
  set y := fanVEnd G st.candPivot st.candF hF
  set Q := G.maxAltPath κ (shift ψ st.candF) st.candAlpha st.candBeta y
  set vs := walkVerts G y Q
  obtain ⟨hw, hnodup, _⟩ := walkVerts_maxAltPath_spec hψF_proper hαIcc hβIcc (Or.inr hβF)
  have hyK : yK = y := fanLeaves_getLastD_eq_fanVEnd hF
  have hQlen : 2 * ℓ - 1 ≤ Q.length := by
    have : fullP.length = Q.length + 1 := rfl
    omega
  have hPk_tail : Pk.tail = Q.take (ℓ' - 1) := by
    rw [hPk_eq]; cases ℓ' with | zero => omega | succ k => rfl
  have hvsK : vsK = vs.take ℓ' := by
    dsimp only [vsK]
    rw [hyK, hPk_tail, walkVerts_take]
    congr 1; omega
  have hu_eq : u = vs[ℓ' - 2]'(by rw [walkVerts_length]; omega) := by
    dsimp only [u]
    rw [hvsK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
    simp [List.getElem_take]
  have hPk_ne : Pk ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [hPk_eq, List.length_take, Nat.min_eq_left hℓ'_le] at this; simp at this; omega
  have huv_eq : uv = Q[ℓ' - 2]'(by omega) := by
    dsimp only [uv]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne]
    dsimp only [Option.getD]
    rw [List.getLast_eq_getElem]
    have hPk_len : Pk.length = ℓ' := by
      rw [hPk_eq, List.length_take, Nat.min_eq_left hℓ'_le]
    have hget : Pk[Pk.length - 1]'(by omega) = fullP[(ℓ' - 2) + 1]'(by omega) := by
      have h1 : Pk[Pk.length - 1]'(by omega) = fullP[Pk.length - 1]'(by omega) := by
        simp only [hPk_eq, List.getElem_take]
      rw [h1]; congr 1; omega
    rw [hget]; rfl
  have hstep := hw.2 (ℓ' - 2) (by change ℓ' - 2 < Q.length; omega)
  have hu_mem : u ∈ G.ends uv := by
    rw [hu_eq, huv_eq, hstep.2]; exact Sym2.mem_mk_left _ _
  have hv_eq : G.otherEnd hu_mem = vs[ℓ' - 1]'(by rw [walkVerts_length]; omega) := by
    have hs : s(vs[ℓ' - 2]'(by rw [walkVerts_length]; omega), G.otherEnd hu_mem) =
        G.ends (Q[ℓ' - 2]'(by omega)) :=
      (congrArg (s(·, G.otherEnd hu_mem)) hu_eq).symm.trans
        ((G.otherEnd_spec hu_mem).trans (congrArg G.ends huv_eq))
    rw [hstep.2, Sym2.eq_iff] at hs
    have hidx1 : ℓ' - 2 + 1 = ℓ' - 1 := by omega
    simp only [hidx1] at hs
    rcases hs with ⟨_, h⟩ | ⟨h1, _⟩
    · exact h
    · have hdiag : (G.ends (Q[ℓ' - 2]'(by omega))).IsDiag := by
        rw [hstep.2]
        have hstep_eq : vs[ℓ' - 2 + 1]'(by rw [walkVerts_length]; omega) =
            vs[ℓ' - 1]'(by rw [walkVerts_length]; omega) := by congr 1
        rw [hstep_eq, ← h1]; simp [vs, Q]
      exact (G.loopless _ hstep.1 hdiag).elim
  -- Apply `shift_maxPathChain_take_end_miss` and `shift_maxPathChain_take_penultimate`!
  have hend_miss := shift_maxPathChain_take_end_miss hψF_proper hαIcc hβIcc hend_mem hend_none
    (hF.2 _ (chainEnd_mem hF.1.nonempty)) hαF hβF (m := ℓ') (by omega)
    hℓ'_lt hw (walkVerts_head? G y Q) hnodup
  rw [← hPk_eq, ← hψ_next_eq] at hend_miss
  have hpen := shift_maxPathChain_take_penultimate hψF_proper hαIcc hβIcc hend_mem hend_none
    (hF.2 _ (chainEnd_mem hF.1.nonempty)) hαF hβF (m := ℓ') (by omega) hℓ'_lt
  obtain ⟨hpen_int, hpen_u, hpen_col⟩ := hpen
  have hpen_edge : Q[ℓ' - 3]'(by omega) ∈ G.edges :=
    (G.maxAltPath_spec hψF_proper hαIcc hβIcc (Or.inr hβF)).1.1.edges_mem (List.getElem_mem _)
  refine ⟨hu_mem, ?_, huv_eq ▸ hstep.1, ?_, ?_, ?_, ?_, ?_, hpsi_eq.symm ▸ hcomb.1,
    hpsi_eq.symm ▸ hcomb.2.1,
    Q[ℓ' - 3]'(by omega), hPk_eq.symm ▸ hpen_int, hpen_edge, hu_eq.symm ▸ hpen_u,
    by rw [hψ_next_eq, hPk_eq]; exact hpen_col⟩
  · dsimp only [ψ_next]; rw [hpsi_eq]; exact hcomb.1.shift_proper
  · dsimp only [ψ_next]; rw [hpsi_eq]
    have hPk_end : uv = chainEnd (chainSum st.candF Pk) hcomb.1.1.nonempty := by
      have hlink : chainEnd st.candF hF.1.nonempty = chainStart Pk hPk_ne := by
        rw [chainStart_eq_getElem_zero]; simp [hPk_eq, fullP, maxPathChain]
      rw [chainEnd_chainSum hF.1.nonempty hPk_ne hlink]
      dsimp only [uv]
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne]; rfl
    rw [hPk_end]
    exact shift_chainEnd hcomb.1.1.nodup hcomb.1.1.nonempty
  · rw [hv_eq]; exact hend_miss.1
  · rw [hu_eq]; exact hend_miss.2.2.1
  · rw [hv_eq]; exact hend_miss.2.1
  · rw [hu_eq]; exact hend_miss.2.2.2

/-! ### Lemma 5.5 (`NeverFail`) -/

/-- **Lemma 5.5 of [BernshteynD23]** (`arxiv.tex:2660-2687`, multigraph form):
for `ℓ ≥ 3` and `ℓ ≤ ℓ' < 2ℓ`, `msvaStep` never returns `.fail`. -/
theorem lemma_5_5 [DecidableEq V] [DecidableEq E] {G : EdgeGraph V E} {κ μ : ℕ}
    {φ : E → Option ℕ} (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) :
    ∀ steps, msvaStep G κ ℓ st ℓ' ≠ .fail steps := by
  intro steps hfail
  unfold msvaStep at hfail
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hfail; simp at hfail
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hfail
    dsimp only at hfail
    obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, hα_not_v, hβ_not_u, _, _,
        e_pen, hpen_int, hpen_edge, hpen_u, hpen_col⟩ :=
      lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hlt
    rw [dite_eq_left_of_eq_true (eq_true hu)] at hfail
    set k := st.steps.length
    set Pk := st.candP.take ℓ'
    set β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    set α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    set ψ_next := shift st.psi (chainSum st.candF Pk)
    set fanVertsK := st.candPivot :: fanLeaves G st.candPivot st.candF
    set visV_next := markVerts st.visV fanVertsK (some k)
    set visE_next := markEdges st.visE Pk.tail.dropLast (some k)
    set yK := (fanLeaves G st.candPivot st.candF).getLastD st.candPivot
    set vsK := walkVerts G yK Pk.tail
    set u := vsK.getD (ℓ' - 2) st.candPivot
    set uv := Pk.getLastD st.startEdge
    set out := nextChain G κ ψ_next uv hu ℓ α_next β_next
    cases hscan : scanIntersection G visV_next visE_next u out.fan out.path with
    | some hit =>
      rw [hscan] at hfail
      dsimp only at hfail
      -- Show `hit.stepIdx < (st.steps ++ [recK]).length`, i.e., `hit.stepIdx ≤ k`.
      have hj_le : hit.stepIdx ≤ k := by
        have hvisV_le : ∀ v j, visV_next v = some j → j ≤ k := by
          intro v j hv
          rw [show visV_next = markVerts st.visV fanVertsK (some k) from rfl, markVerts_apply] at hv
          by_cases hm : v ∈ fanVertsK
          · rw [ite_eq_left_iff.mpr fun h => absurd hm h, Option.some.injEq] at hv; omega
          · rw [ite_eq_right_iff.mpr fun h => absurd h hm] at hv
            obtain ⟨hr, _⟩ := (hinv.hvisV v j).mp hv; omega
        have hvisE_le : ∀ e' j, visE_next e' = some j → j ≤ k := by
          intro e' j he'
          rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl,
            markEdges_apply] at he'
          by_cases hm : e' ∈ Pk.tail.dropLast
          · rw [ite_eq_left_iff.mpr fun h => absurd hm h, Option.some.injEq] at he'; omega
          · rw [ite_eq_right_iff.mpr fun h => absurd h hm] at he'
            obtain ⟨hr, _⟩ := (hinv.hvisE e' j).mp he'; omega
        unfold scanIntersection at hscan
        cases h1 : scanFanVerts (E := E) visV_next (u :: fanLeaves G u out.fan) with
        | some h =>
          rw [h1] at hscan; cases hscan
          obtain ⟨j, v, rfl, _, hv⟩ := scanFanVerts_eq_some h1
          exact hvisV_le v j hv
        | none =>
          rw [h1] at hscan
          cases h2 : scanFanEdges (V := V) visE_next out.fan with
          | some h =>
            rw [h2] at hscan; cases hscan
            obtain ⟨j, e', rfl, _, he'⟩ := scanFanEdges_eq_some h2
            exact hvisE_le e' j he'
          | none =>
            rw [h2] at hscan
            rcases scanPathTail_eq_some hscan with
                ⟨j, e', _, _, rfl, _, he', _, _⟩ | ⟨j, w, _, _, rfl, _, hw, _, _⟩
            · exact hvisE_le e' j he'
            · exact hvisV_le w j hw
      have hj_lt : hit.stepIdx < (st.steps ++ [StepRecord.mk st.candF st.candPivot Pk st.candP ℓ'
          st.candAlpha st.candBeta]).length := by simp; omega
      rw [dite_eq_left_of_eq_true (eq_true hj_lt)] at hfail
      simp at hfail
    | none =>
      rw [hscan] at hfail
      dsimp only at hfail
      set yTilde := (fanLeaves G u out.fan).getLastD u
      set vEndP := (walkVerts G yTilde out.path.tail).getLastD yTilde
      by_cases hcond : 2 ≤ out.path.length ∧ out.path.length < 2 * ℓ ∧ vEndP = u
      · -- Core argument of Lemma 5.5: derive contradiction with `hscan = none`.
        have hspec53 :=
          lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
        have hout_eq : nextChain G κ ψ_next uv hu ℓ α_next β_next = out := rfl
        rw [hout_eq] at hspec53
        obtain ⟨hFtilde, _, hsh_tilde, _, hno_αβ, hPne_t, _, _, _, hcases⟩ := hspec53
        have hscan_E : ∀ e' ∈ out.path.tail, visE_next e' = none := by
          unfold scanIntersection at hscan
          cases h1 : scanFanVerts (E := E) visV_next (u :: fanLeaves G u out.fan) with
          | some _ => rw [h1] at hscan; simp at hscan
          | none =>
            rw [h1] at hscan
            cases h2 : scanFanEdges (V := V) visE_next out.fan with
            | some _ => rw [h2] at hscan; simp at hscan
            | none =>
              rw [h2] at hscan
              exact ((scanPathTail_eq_none_iff G visV_next visE_next _ out.path.tail 0).mp hscan).1
        rcases hcases with ⟨_, hP1⟩ | ⟨hαeq, hβeq, _, hViz, hPeq⟩ |
            ⟨hγu, _, _, _, _, _, hViz3, _, _, hlen_or⟩
        · -- Case 1: happy fan, `out.path.length = 1 < 2`, contradiction!
          have := congrArg List.length hP1; simp at this; omega
        · -- Case 2: `{γ, δ} = {α_next, β_next}`, `out.path = fullP.take (2ℓ)`.
          let ψ' := shift ψ_next out.fan
          let yT := fanVEnd G u out.fan hFtilde
          have hyT_eq : yTilde = yT := fanLeaves_getLastD_eq_fanVEnd hFtilde
          obtain ⟨_, _, _, hβF_t, _, _, _, _⟩ := hViz
          have hαIcc : α_next ∈ Finset.Icc 1 κ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hα_u).1
          have hβIcc : β_next ∈ Finset.Icc 1 κ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβ_v).1
          have hψ'_prop : G.IsPartialColoring κ ψ' := hsh_tilde.shift_proper
          let fullPt := maxPathChain G κ ψ' α_next β_next
            (chainEnd out.fan hFtilde.1.nonempty) (hFtilde.2 _ (chainEnd_mem hFtilde.1.nonempty))
          have hlen_lt : fullPt.length < 2 * ℓ := by
            have h1 : out.path.length = (fullPt.take (2 * ℓ)).length := congrArg List.length hPeq
            rw [List.length_take] at h1; omega
          have houtP_eq : out.path = fullPt := by
            rw [hPeq, List.take_of_length_le (le_of_lt hlen_lt)]
          let Qt := G.maxAltPath κ ψ' α_next β_next yT
          have houtP_tail : out.path.tail = Qt := by rw [houtP_eq]; rfl
          have hQt_ne : Qt ≠ [] := by
            intro hnil
            have h1 : out.path.length = Qt.length + 1 := by rw [houtP_eq]; rfl
            rw [hnil] at h1; simp at h1; omega
          obtain ⟨hwt, _, hlast_t⟩ := walkVerts_maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF_t)
          have hvEnd_eq : vEndP = G.maxAltPathEnd κ ψ' α_next β_next yT := by
            dsimp only [vEndP]
            rw [hyT_eq, houtP_tail, List.getLastD_eq_getLast?,
              List.getLast?_eq_some_getLast (walkVerts_ne_nil G yT Qt)]
            exact hlast_t
          have hmax_end_u : G.maxAltPathEnd κ ψ' α_next β_next yT = u :=
            hvEnd_eq.symm.trans hcond.2.2
          let e_last := Qt.getLast hQt_ne
          have helast_mem_Qt : e_last ∈ Qt := List.getLast_mem hQt_ne
          have hmax_t := G.maxAltPath_spec hψ'_prop hαIcc hβIcc (Or.inr hβF_t)
          have hu_mem_elast : u ∈ G.ends e_last := by
            have hQt_pos : 0 < Qt.length := List.length_pos_iff.mpr hQt_ne
            have hstep_last := hwt.2 (Qt.length - 1) (by change Qt.length - 1 < Qt.length; omega)
            have hgl : e_last = Qt[Qt.length - 1]'(by omega) := List.getLast_eq_getElem hQt_ne
            rw [hgl, hstep_last.2]
            have hidx : Qt.length - 1 + 1 = (walkVerts G yT Qt).length - 1 := by
              rw [walkVerts_length]; omega
            have hlast_eq : (walkVerts G yT Qt)[Qt.length - 1 + 1]'(by rw [walkVerts_length]; omega) = u := by
              have h1 : (walkVerts G yT Qt)[Qt.length - 1 + 1]'(by rw [walkVerts_length]; omega) =
                  (walkVerts G yT Qt)[(walkVerts G yT Qt).length - 1]'(by rw [walkVerts_length]; omega) := by
                congr 1
              rw [h1, ← List.getLast_eq_getElem (walkVerts_ne_nil G yT Qt), hlast_t, hmax_end_u]
            rw [hlast_eq]
            exact Sym2.mem_mk_right _ _
          have hα_u_ψ' : α_next ∈ G.miss κ ψ' u := by
            rwa [miss_shift_fan_pivot hFtilde hsh_tilde]
          have hψ'_elast : ψ' e_last = some β_next := by
            have hcol : ψ' e_last = some α_next ∨ ψ' e_last = some β_next := by
              obtain ⟨i, hi, heq_i⟩ := List.getElem_of_mem helast_mem_Qt
              rw [← heq_i]
              rcases hmax_t.1.2 with ha | hb
              · have := ha i hi; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
              · have := hb i hi; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
            rcases hcol with hαc | hβc
            · exfalso
              have he_edge : e_last ∈ G.edges := hmax_t.1.1.edges_mem helast_mem_Qt
              exact (EdgeGraph.mem_miss.mp hα_u_ψ').2 _ he_edge hu_mem_elast hαc
            · exact hβc
          have hpen_not_F : e_pen ∉ out.fan := fun hm => (hno_αβ e_pen hm).2 hpen_col
          have hψ'_pen : ψ' e_pen = some β_next := by
            dsimp only [ψ']; rw [shift_of_not_mem hpen_not_F]; exact hpen_col
          have helast_edge : e_last ∈ G.edges := hmax_t.1.1.edges_mem helast_mem_Qt
          have heq_edges : e_last = e_pen := by
            by_contra hne
            exact hψ'_prop.2 e_last helast_edge e_pen hpen_edge hne ⟨u, hu_mem_elast, hpen_u⟩
              β_next hψ'_elast hψ'_pen
          have helast_int : e_last ∈ Pk.tail.dropLast := by
            rw [heq_edges]; exact List.mem_toFinset.mp hpen_int
          have hvis_some : visE_next e_last = some k := by
            rw [show visE_next = markEdges st.visE Pk.tail.dropLast (some k) from rfl,
              markEdges_apply, ite_eq_left_iff.mpr fun h => absurd helast_int h]
          have hvis_none : visE_next e_last = none :=
            hscan_E e_last (houtP_tail.symm ▸ helast_mem_Qt)
          rw [hvis_some] at hvis_none; simp at hvis_none
        · -- Case 3: `{γ, δ} ∩ {α_next, β_next} = ∅`. Since `out.path.length < 2ℓ`, `out.fan` is
          -- successful and `out.path = fullPt`, so `vEndP = maxAltPathEnd ≠ u`, contradiction!
          have hsucc_part := hlen_or.resolve_left (by omega)
          obtain ⟨hsucc_t, houtP_eq, _⟩ := hsucc_part
          obtain ⟨_, _, _, hδF_t, _, _, _, _⟩ := hViz3
          let ψ' := shift ψ_next out.fan
          let yT := fanVEnd G u out.fan hFtilde
          have hyT_eq : yTilde = yT := fanLeaves_getLastD_eq_fanVEnd hFtilde
          have hγIcc : out.alpha ∈ Finset.Icc 1 κ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hγu).1
          have hδIcc : out.beta ∈ Finset.Icc 1 κ :=
            Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hδF_t).1
          have hψ'_prop : G.IsPartialColoring κ ψ' := hsh_tilde.shift_proper
          let Qt := G.maxAltPath κ ψ' out.alpha out.beta yT
          have houtP_tail : out.path.tail = Qt := by rw [houtP_eq]; rfl
          obtain ⟨_, _, hlast_t⟩ := walkVerts_maxAltPath_spec hψ'_prop hγIcc hδIcc (Or.inr hδF_t)
          have hvEnd_eq : vEndP = G.maxAltPathEnd κ ψ' out.alpha out.beta yT := by
            dsimp only [vEndP]
            rw [hyT_eq, houtP_tail, List.getLastD_eq_getLast?,
              List.getLast?_eq_some_getLast (walkVerts_ne_nil G yT Qt)]
            exact hlast_t
          have hmax_end_u : G.maxAltPathEnd κ ψ' out.alpha out.beta yT = u :=
            hvEnd_eq.symm.trans hcond.2.2
          have hrel : BicolorRelated G ψ' out.alpha out.beta yT u :=
            ⟨Qt, Eq.mp (congrArg (G.IsAltPathFrom ψ' out.alpha out.beta yT · Qt) hmax_end_u)
              (G.maxAltPath_spec hψ'_prop hγIcc hδIcc (Or.inr hδF_t)).1⟩
          exact hsucc_t.2 hrel.symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hcond] at hfail; simp at hfail

end Vizing.MSVA
