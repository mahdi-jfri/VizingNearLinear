module

public import Vizing.MSVA.ClaimCount

/-!
# Single-Step MSVA Vertex-Recovery Analysis for Lemma 6.3 (Cases 1, 2, 3)

This file completes the single-step reconstruction needed for **Lemma 6.3 of [BernshteynD23]**
(`arxiv.tex:3089-3126`) in the loopless multigraph form of **[Dhawan24]**:

* `step_Pj_vert_mem`: for any step index `j ≤ k` and internal edge `f ∈ internalEdges P_j`,
  both endpoints of `f` lie in `pathVertsFromPivot G κ φ ℓ (Pivot(F_j))`.
* `step_phase3_related`: when `scanIntersection` reaches Phase 3 (`scanPathTail`) and finds
  an intersection `hit`, the end vertex `ỹ = vEnd(F̃)` satisfies `bicolorDeg G φ ζ η ỹ = 1`
  and `BicolorRelated G φ ζ η ỹ w` for the first intersection vertex `w` (`vs̃[pos]` on
  `.pathEdge`, `vs̃[pos + 1]` on `.pathVertex`), using `msva1`'s canonical scan order.
* `step_vk_mem_candidates`: combines Cases 1 (`d = 1`), 2 (`d < 0`, Subcases 2a and 2b), and
  3 (`d = 0`, via `lemma_5_8`) to place `v_k = stepEndVert G st ℓ'` into the corresponding
  candidate set.
-/

@[expose] public section

namespace Vizing.MSVA

open Vizing

variable {V E : Type*}

/-! ### Helper 1: vertices of `P_j.tail` lie in `pathVertsFromPivot` -/

private theorem step_Pj_vert_mem [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) (hlt : ¬ st.candP.length < 2 * ℓ)
    {j : ℕ}
    (hj_lt : j < (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
      st.candP ℓ' st.candAlpha st.candBeta]).length)
    {f : E} (hf_int : f ∈ internalEdges (st.steps ++ [StepRecord.mk st.candF st.candPivot
      (st.candP.take ℓ') st.candP ℓ' st.candAlpha st.candBeta])[j].path)
    {w : V} (hw_f : w ∈ G.ends f) :
    w ∈ pathVertsFromPivot G κ φ ℓ (st.steps ++ [StepRecord.mk st.candF st.candPivot
      (st.candP.take ℓ') st.candP ℓ' st.candAlpha st.candBeta])[j].pivot := by
  set k := st.steps.length
  set Pk := st.candP.take ℓ'
  set recK : StepRecord V E :=
    ⟨st.candF, st.candPivot, Pk, st.candP, ℓ', st.candAlpha, st.candBeta⟩
  set steps' := st.steps ++ [recK]
  have h57 := lemma_5_7 hinv hℓ hℓ'1 hℓ'2 hlt j hj_lt
  obtain ⟨hFj', hdeg_yj, hcol_Pjt⟩ := h57
  set srj := steps'[j]
  have hcand_j : CandInv G κ φ e x ℓ (steps'.take j) srj.fan srj.pivot srj.fullPath srj.alpha srj.beta ∧
      srj.fullPath.length = 2 * ℓ ∧ ℓ ≤ srj.truncLen ∧ srj.truncLen < 2 * ℓ ∧
      srj.path = srj.fullPath.take srj.truncLen := by
    by_cases hjk : j < k
    · have hget : steps'[j] = st.steps[j] := List.getElem_append_left hjk
      have htake : steps'.take j = st.steps.take j := List.take_append_of_le_length (by omega)
      simpa [srj, hget, htake] using hinv.hsteps j hjk
    · have hjeq : j = k := by simp [steps'] at hj_lt; omega
      subst hjeq
      have hget : steps'[k]'(by simp [steps', k]) = recK := by simp [steps', k]
      have htake : steps'.take k = st.steps := by simp [steps', k]
      have hPlen : st.candP.length = 2 * ℓ := le_antisymm hinv.hcand.hPlen (Nat.not_lt.mp hlt)
      simp only [srj, hget, htake, recK]; exact ⟨hinv.hcand, hPlen, hℓ'1, hℓ'2, rfl⟩
  obtain ⟨hcj, _, htr1_j, htr2_j, hpeq_j⟩ := hcand_j
  have hviz_j := hcj.hInv3.resolve_left (by
    rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
  obtain ⟨hαj_piv, hβj_piv, hVizj, _, _⟩ := hviz_j
  obtain ⟨hFj'', _, _, hβFj, mj, _, hmj_le, hPj_full_eq⟩ := hVizj
  have hmj_eq : mj = 2 * ℓ := by
    have := congrArg List.length hPj_full_eq
    rw [List.length_take, Nat.min_eq_left hmj_le] at this; omega
  have hαjIcc : srj.alpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαj_piv).1
  have hβjIcc : srj.beta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβFj).1
  have hαjneβj : srj.alpha ≠ srj.beta := fun heq => hβj_piv (heq ▸ hαj_piv)
  set yj := fanVEnd G srj.pivot srj.fan hFj'
  have hyj_nbr : yj ∈ neighbors G srj.pivot := mem_neighbors_iff.mpr
    ⟨chainEnd srj.fan hFj'.1.nonempty, hFj'.1.edges_mem _ (chainEnd_mem _),
      (G.otherEnd_spec _).symm⟩
  set Qj := G.maxAltPath κ (shift (shift φ (chainOfSteps e (steps'.take j))) srj.fan)
    srj.alpha srj.beta yj
  have hQj_len : 2 * ℓ - 1 ≤ Qj.length := by
    have : (maxPathChain G κ (shift (shift φ (chainOfSteps e (steps'.take j))) srj.fan)
        srj.alpha srj.beta (chainEnd srj.fan hFj''.1.nonempty)
        (hFj''.2 _ (chainEnd_mem hFj''.1.nonempty))).length = Qj.length + 1 := rfl
    omega
  have hPjt_eq : srj.path.tail = Qj.take (srj.truncLen - 1) := by
    have h1 : srj.path = (maxPathChain G κ (shift (shift φ (chainOfSteps e (steps'.take j))) srj.fan)
        srj.alpha srj.beta (chainEnd srj.fan hFj''.1.nonempty)
        (hFj''.2 _ (chainEnd_mem hFj''.1.nonempty))).take srj.truncLen := by
      rw [hpeq_j, hPj_full_eq, List.take_take, Nat.min_eq_left (by omega)]
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : srj.truncLen ≠ 0)
    have h2 : srj.path.tail = ((maxPathChain G κ (shift (shift φ (chainOfSteps e (steps'.take j))) srj.fan)
        srj.alpha srj.beta (chainEnd srj.fan hFj''.1.nonempty)
        (hFj''.2 _ (chainEnd_mem hFj''.1.nonempty))).take (n + 1)).tail := by
      rw [h1, hn]
    rw [h2, hn]; rfl
  obtain ⟨hwj, hnodj, _⟩ := walkVerts_maxAltPath_spec hcj.hshF.shift_proper hαjIcc hβjIcc (Or.inr hβFj)
  have hpath_Pjt : ∃ z, G.IsPathFrom yj z srj.path.tail := by
    refine ⟨(walkVerts G yj Qj)[srj.truncLen - 1]'(by rw [walkVerts_length]; omega), ?_⟩
    rw [hPjt_eq]
    refine ⟨(walkVerts G yj Qj).take srj.truncLen, ?_, ?_, ?_, hnodj.sublist (List.take_sublist _ _)⟩
    · have ht := hwj.take (srj.truncLen - 1) (by dsimp only [Qj] at hQj_len; omega)
      have hidx : srj.truncLen - 1 + 1 = srj.truncLen := by omega
      rwa [hidx] at ht
    · have hne : (walkVerts G yj Qj).take srj.truncLen ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take, walkVerts_length, List.length_nil] at this; omega
      rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, List.getElem_take]
      have hhd := walkVerts_head? G yj Qj
      have hne' := walkVerts_ne_nil G yj Qj
      rw [List.head?_eq_some_head hne', List.head_eq_getElem_zero] at hhd; exact hhd
    · have hne : (walkVerts G yj Qj).take srj.truncLen ≠ [] := by
        intro hnil; have := congrArg List.length hnil
        rw [List.length_take, walkVerts_length, List.length_nil] at this; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.getElem_take]
      have hidx : ((walkVerts G yj Qj).take srj.truncLen).length - 1 = srj.truncLen - 1 := by
        rw [List.length_take, walkVerts_length]; omega
      simp only [hidx]
  obtain ⟨_, hpath_j⟩ := hpath_Pjt
  have hpref_j := path_eq_take_maxAltPath hφ hαjIcc hβjIcc hαjneβj hpath_j hcol_Pjt hdeg_yj
  have hf_mem_tail : f ∈ srj.path.tail :=
    List.mem_of_mem_dropLast (List.mem_toFinset.mp hf_int)
  unfold pathVertsFromPivot
  rw [Finset.mem_biUnion]
  refine ⟨yj, hyj_nbr, Finset.mem_biUnion.mpr ⟨(srj.alpha, srj.beta),
    Finset.mem_product.mpr ⟨hαjIcc, hβjIcc⟩, ?_⟩⟩
  rw [pathVertsFrom, List.mem_toFinset]
  have hwalk_j : G.WalkVertices srj.path.tail (walkVerts G yj srj.path.tail) := by
    obtain ⟨vs, hw, hhead, _, _⟩ := hpath_j
    rwa [walkVerts_eq_of_walkVertices hw hhead]
  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hf_mem_tail
  have hst_idx := hwalk_j.2 idx hidx
  rw [hst_idx.2, Sym2.mem_iff] at hw_f
  have hlen_tail : srj.path.tail.length < 2 * ℓ := by
    rw [hPjt_eq, List.length_take]; omega
  have hwalk_take : walkVerts G yj srj.path.tail =
      ((walkVerts G yj (G.maxAltPath κ φ srj.alpha srj.beta yj)).take (2 * ℓ)).take
        (srj.path.tail.length + 1) := by
    conv_lhs => rw [hpref_j]
    rw [walkVerts_take, List.take_take, Nat.min_eq_left (by omega)]
  have hw_in_walk : w ∈ walkVerts G yj srj.path.tail := by
    rcases hw_f with rfl | rfl
    · exact List.getElem_mem _
    · exact List.getElem_mem _
  exact List.mem_of_mem_take (hwalk_take ▸ hw_in_walk)

/-! ### Helper 2: Phase 3 (`scanPathTail`) Subcase 2b invariants -/

private theorem step_phase3_related [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ}
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st : MSVAState V E}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ) (hlt : ¬ st.candP.length < 2 * ℓ)
    {hu : ((walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot)
        (st.candP.take ℓ').tail).getD (ℓ' - 2) st.candPivot) ∈
        G.ends ((st.candP.take ℓ').getLastD st.startEdge)}
    (hvk_eq_other : G.otherEnd hu = stepEndVert G st ℓ')
    {h : Intersection V E}
    (hvisV_next : ∀ z r, markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF)
        (some st.steps.length) z = some r ↔
        ∃ hr : r < (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
          st.candP ℓ' st.candAlpha st.candBeta]).length,
          z ∈ chainVerts G (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
            st.candP ℓ' st.candAlpha st.candBeta])[r].fan)
    (hvisE_next : ∀ f r, markEdges st.visE (st.candP.take ℓ').tail.dropLast
        (some st.steps.length) f = some r ↔
        ∃ hr : r < (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
          st.candP ℓ' st.candAlpha st.candBeta]).length,
          f ∈ internalEdges (st.steps ++ [StepRecord.mk st.candF st.candPivot (st.candP.take ℓ')
            st.candP ℓ' st.candAlpha st.candBeta])[r].path) :
    let Pk := st.candP.take ℓ'
    let β_next := if (ℓ' - 2) % 2 = 0 then st.candAlpha else st.candBeta
    let α_next := if (ℓ' - 2) % 2 = 0 then st.candBeta else st.candAlpha
    let ψ_next := shift st.psi (chainSum st.candF Pk)
    let visV_next := markVerts st.visV (st.candPivot :: fanLeaves G st.candPivot st.candF) (some st.steps.length)
    let visE_next := markEdges st.visE Pk.tail.dropLast (some st.steps.length)
    let u_k := (walkVerts G ((fanLeaves G st.candPivot st.candF).getLastD st.candPivot) Pk.tail).getD
      (ℓ' - 2) st.candPivot
    let uv_k := Pk.getLastD st.startEdge
    let out := nextChain G κ ψ_next uv_k hu ℓ α_next β_next
    let steps' := st.steps ++ [StepRecord.mk st.candF st.candPivot Pk st.candP ℓ' st.candAlpha st.candBeta]
    ∀ (hFt : IsFan G u_k out.fan),
      scanFanVerts (E := E) visV_next (u_k :: fanLeaves G u_k out.fan) = none →
      scanPathTail G visV_next visE_next (fanVEnd G u_k out.fan hFt) out.path.tail 0 = some h →
      ∃ (hj_lt : h.stepIdx < steps'.length) (w : V),
        BicolorRelated G φ out.alpha out.beta (fanVEnd G u_k out.fan hFt) w ∧
        bicolorDeg G φ out.alpha out.beta (fanVEnd G u_k out.fan hFt) = 1 ∧
        out.alpha ∈ Finset.Icc 1 κ ∧ out.beta ∈ Finset.Icc 1 κ ∧ out.alpha ≠ out.beta ∧
        ((∃ f pos, h = .pathEdge h.stepIdx f pos ∧ f ∈ internalEdges steps'[h.stepIdx].path ∧ w ∈ G.ends f) ∨
         (∃ pos, h = .pathVertex h.stepIdx w pos ∧ w ∈ chainVerts G steps'[h.stepIdx].fan)) := by
  intro Pk β_next α_next ψ_next visV_next visE_next u_k uv_k out steps' hFt h1 h3
  obtain ⟨_, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, _, hβ_not_u, hshFP_k, _, _⟩ :=
    lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hlt
  have hc := hinv.hcand
  have hFk := hc.hF
  have hPlen_k : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hlt)
  have hPk_ne : Pk ≠ [] := by
    intro hnil; have := congrArg List.length hnil
    rw [List.length_take, hPlen_k, List.length_nil] at this; omega
  have hsteps'_neF : ∀ r ∈ steps', r.fan ≠ [] := fun r hr => by
    rcases List.mem_append.mp hr with h1' | h2'
    · exact hinv.step_fan_ne_nil r h1'
    · simp only [List.mem_singleton] at h2'; subst h2'; exact hFk.1.nonempty
  have hsteps'_neP : ∀ r ∈ steps', r.path ≠ [] := fun r hr => by
    rcases List.mem_append.mp hr with h1' | h2'
    · exact hinv.step_path_ne_nil r h1'
    · simp only [List.mem_singleton] at h2'; subst h2'; exact hPk_ne
  have hsteps'_linkF : ∀ (i : ℕ) (hi : i < steps'.length),
      chainStart steps'[i].fan (hsteps'_neF _ (List.getElem_mem hi)) =
        if i = 0 then e
        else chainEnd steps'[i - 1].path (hsteps'_neP _ (List.getElem_mem (by omega))) := by
    intro i hi
    by_cases hik : i < st.steps.length
    · have h1' : steps'[i] = st.steps[i] := List.getElem_append_left hik
      have hstep_i := hinv.step_linkF i hik
      simp only [h1']
      by_cases hi0 : i = 0
      · simpa [hi0] using hstep_i
      · have h2' : steps'[i - 1]'(by omega) = st.steps[i - 1]'(by omega) :=
          List.getElem_append_left (by omega)
        simpa [hi0, h2'] using hstep_i
    · have hik_eq : i = st.steps.length := by simp [steps'] at hi; omega
      subst hik_eq
      have h1' : steps'[st.steps.length]'(by simp [steps']) =
          StepRecord.mk st.candF st.candPivot Pk st.candP ℓ' st.candAlpha st.candBeta := by
        simp [steps']
      simp only [h1']
      rw [hc.hstart, chainEnd_chainOfSteps e st.steps hinv.step_fan_ne_nil
        hinv.step_path_ne_nil hinv.step_linkFP hinv.step_linkF]
      by_cases hk0 : st.steps.length = 0
      · have hnil : st.steps = [] := List.eq_nil_of_length_eq_zero hk0
        simp [hnil]
      · have hne : st.steps ≠ [] := fun h => hk0 (by simp [h])
        simp only [hne, ↓reduceDIte, hk0, ↓reduceIte]
        have h2' : steps'[st.steps.length - 1]'(by omega) = st.steps.getLast hne := by
          rw [List.getLast_eq_getElem]; exact List.getElem_append_left (by omega)
        simp only [h2']
  have huv_eq_end : uv_k = chainEnd (steps'.getLast (by simp [steps'])).path
      (hsteps'_neP _ (List.getLast_mem (by simp [steps']))) := by
    have hgl : (steps'.getLast (by simp [steps'])).path = Pk := by simp [steps']
    simp only [hgl, uv_k]
    rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne, Option.getD_some]
    rfl
  have hψ_next_eq : ψ_next = shift φ (chainOfSteps e steps') := by
    dsimp only [ψ_next, steps']
    rw [hinv.hpsi, chainOfSteps_append_singleton, chainSum_assoc hFk.1.nonempty]
    have hdisj : ∀ e' ∈ chainOfSteps e st.steps, e' ∈ chainSum st.candF Pk →
        e' = chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) := by
      refine disj_chainOfSteps_of_nonint
        (fun r hr => (hinv.hsteps r hr).1.hF)
        hinv.step_path_ne_nil
        (fun r hr => hinv.step_linkFP r hr)
        hinv.step_linkF ?_ ?_
      · intro r hr
        have hni := (hc.hnonint r st.steps.length (by simp [stepPairs]; omega) (by simp [stepPairs]) hr).1
        have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
            (st.steps[r].fan, st.steps[r].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[st.steps.length]'(by simp [stepPairs]) =
            (st.candF, st.candP) := by simp [stepPairs]
        rw [hget_r, hget_k] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro v hv
        obtain ⟨e', he', hve'⟩ := mem_chainVerts.mp hv
        refine mem_chainVerts.mpr ⟨e', ?_, hve'⟩
        rw [mem_chainSum_iff] at he' ⊢
        rcases he' with ha | hb
        · exact Or.inl ha
        · exact Or.inr ((List.take_sublist ℓ' st.candP).tail.subset hb)
      · intro r hr
        have hni := (hc.hnonint r st.steps.length (by simp [stepPairs]; omega) (by simp [stepPairs]) hr).2
        have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
            (st.steps[r].fan, st.steps[r].path) := by
          rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
        have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[st.steps.length]'(by simp [stepPairs]) =
            (st.candF, st.candP) := by simp [stepPairs]
        rw [hget_r, hget_k] at hni
        refine Finset.disjoint_of_subset_right ?_ hni
        intro e' he'
        rw [chainEdges, List.mem_toFinset, mem_chainSum_iff] at he' ⊢
        rcases he' with ha | hb
        · exact Or.inl ha
        · exact Or.inr ((List.take_sublist ℓ' st.candP).tail.subset hb)
    have hlink : chainEnd (chainOfSteps e st.steps) (chainOfSteps_ne_nil e st.steps) =
        chainStart (chainSum st.candF Pk) (chainSum_ne_nil hFk.1.nonempty) := by
      rw [chainStart_chainSum hFk.1.nonempty, hc.hstart]
    exact shift_chainSum hc.hshC.1.nodup hshFP_k.1.nodup
      (chainOfSteps_ne_nil e st.steps) (chainSum_ne_nil hFk.1.nonempty) hlink hdisj
  have hspec53 :=
    lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
  have hout_eq : nextChain G κ ψ_next uv_k hu ℓ α_next β_next = out := rfl
  rw [hout_eq] at hspec53
  obtain ⟨hFt', hstart_t, hshF_t, _, _, _, _, _, _, hcases_t⟩ := hspec53
  have hFV_none : ∀ z ∈ chainVerts G out.fan, visV_next z = none := fun z hm =>
    (scanFanVerts_eq_none_iff visV_next _).mp h1 z ((mem_fanLeaves_iff hFt z).mpr hm)
  set yT := fanVEnd G u_k out.fan hFt
  have hPtail_ne : out.path.tail ≠ [] := by
    intro hnil; rw [hnil] at h3; simp [scanPathTail] at h3
  have ⟨hζ_u, hη_not_u, hViz_t, hyt_vk_disj⟩ :
      out.alpha ∈ G.miss κ ψ_next u_k ∧ out.beta ∉ G.miss κ ψ_next u_k ∧
      IsVizingChain G κ ψ_next out.alpha out.beta u_k out.fan out.path ∧
      (yT = stepEndVert G st ℓ' → out.alpha ≠ st.candAlpha ∧ out.alpha ≠ st.candBeta ∧
        out.beta ≠ st.candAlpha ∧ out.beta ≠ st.candBeta) := by
    rcases hcases_t with ⟨_, hP1⟩ | ⟨hαeq, hβeq, hne_vk, hViz, _⟩ |
        ⟨hγu, hδnotu, hγα, hγβ, hδα, hδβ, hViz, _, _, _⟩
    · rw [hP1] at hPtail_ne; simp at hPtail_ne
    · refine ⟨hαeq.symm ▸ hα_u, hβeq.symm ▸ hβ_not_u, hαeq.symm ▸ hβeq.symm ▸ hViz, fun h => ?_⟩
      exact absurd (h.trans hvk_eq_other.symm) hne_vk
    · refine ⟨hγu, hδnotu, hViz, fun _ => ?_⟩
      split_ifs at hγα hγβ hδα hδβ <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  set ζ := out.alpha
  set η := out.beta
  obtain ⟨_, hhop_t, _, hηF_t, mt, _, hmt_le, hPt_eq⟩ := hViz_t
  have hζIcc : ζ ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hζ_u).1
  have hηIcc : η ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hηF_t).1
  have hζη : ζ ≠ η := fun heq => hη_not_u (heq ▸ hζ_u)
  set ψ' := shift ψ_next out.fan
  have hψ'_prop : G.IsPartialColoring κ ψ' := hshF_t.shift_proper
  set Qt := G.maxAltPath κ ψ' ζ η yT
  have hPt_tail : out.path.tail = Qt.take (mt - 1) := by
    rw [hPt_eq]; cases mt with | zero => simp [hPt_eq] at hPtail_ne | succ n => rfl
  have hmt_leQ : mt - 1 ≤ Qt.length := by
    have : (maxPathChain G κ ψ' ζ η (chainEnd out.fan hFt.1.nonempty)
        (hFt.2 _ (chainEnd_mem hFt.1.nonempty))).length = Qt.length + 1 := rfl
    omega
  have hQt_ne : Qt ≠ [] := by
    intro hnil; rw [hnil, List.take_nil] at hPt_tail; exact hPtail_ne hPt_tail
  have hmaxt := G.maxAltPath_spec hψ'_prop hζIcc hηIcc (Or.inr hηF_t)
  obtain ⟨hwt, hnodt, _⟩ := walkVerts_maxAltPath_spec hψ'_prop hζIcc hηIcc (Or.inr hηF_t)
  have hdeg_ψnext : bicolorDeg G ψ_next ζ η yT = 1 := by
    have hlt2 : bicolorDeg G ψ_next ζ η yT < 2 := hhop_t.2.2.2.2.2
    have halt_t : EdgeGraph.AltColors ψ' ζ η Qt :=
      (hmaxt.symm.first_altColors_of_miss hηF_t hQt_ne).1
    have hcol0 : ψ' (Qt[0]'(List.length_pos_iff.mpr hQt_ne)) = some ζ := by
      simpa using halt_t 0 (List.length_pos_iff.mpr hQt_ne)
    have hnotF0 : Qt[0]'(List.length_pos_iff.mpr hQt_ne) ∉ out.fan := by
      intro hmem
      have hu_mem := hFt.2 _ hmem
      have hζ_miss : ζ ∈ G.miss κ ψ' u_k := by rwa [miss_shift_fan_pivot hFt hshF_t]
      exact (EdgeGraph.mem_miss.mp hζ_miss).2 _ (hFt.1.edges_mem _ hmem) hu_mem hcol0
    have hψn_col0 : ψ_next (Qt[0]'(List.length_pos_iff.mpr hQt_ne)) = some ζ := by
      dsimp only [ψ'] at hcol0
      rwa [shift_of_not_mem hnotF0] at hcol0
    have hst0 := hwt.2 0 (List.length_pos_iff.mpr hQt_ne)
    have hyT_mem0 : yT ∈ G.ends (Qt[0]'(List.length_pos_iff.mpr hQt_ne)) := by
      rw [hst0.2]
      have h0 : (walkVerts G yT Qt)[0]'(by rw [walkVerts_length]; omega) = yT := by
        have hhd := walkVerts_head? G yT Qt
        have hne := walkVerts_ne_nil G yT Qt
        rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq] at hhd
        exact hhd
      rw [h0]; exact Sym2.mem_mk_left _ _
    have hge1 : 1 ≤ bicolorDeg G ψ_next ζ η yT := Finset.card_pos.mpr
      ⟨Qt[0]'(List.length_pos_iff.mpr hQt_ne),
        mem_bicolorIncident.mpr ⟨hst0.1, hyT_mem0, Or.inl hψn_col0⟩⟩
    omega
  have hyT_not_fans : ∀ (r : ℕ) (hr : r < steps'.length), yT ∉ chainVerts G steps'[r].fan := by
    intro r hr hm
    have hsome : visV_next yT = some r := (hvisV_next yT r).mpr ⟨hr, hm⟩
    have hnone := hFV_none yT (fanVEnd_mem_chainVerts hFt)
    rw [hnone] at hsome; simp at hsome
  have hdeg_φ : bicolorDeg G φ ζ η yT = 1 := by
    have htele : bicolorDeg G (shift φ (chainOfSteps e steps')) ζ η yT = bicolorDeg G φ ζ η yT :=
      bicolorDeg_tele_steps' hinv hℓ hℓ'1 hℓ'2 hlt hζIcc hηIcc hζη
        hyT_not_fans (fanVEnd_ne_pivot hFt) hyt_vk_disj
    rw [← hψ_next_eq] at htele
    exact htele.symm.trans hdeg_ψnext
  have hwalk_Pt : G.WalkVertices out.path.tail (walkVerts G yT out.path.tail) := by
    rw [hPt_tail, walkVerts_take]; exact hwt.take (mt - 1) hmt_leQ
  have hnod_Pt : (walkVerts G yT out.path.tail).Nodup := by
    rw [hPt_tail, walkVerts_take]; exact hnodt.sublist (List.take_sublist _ _)
  have hedge_unchanged : ∀ r (hr : r < out.path.tail.length),
      visE_next (out.path.tail[r]'hr) = none →
      visV_next ((walkVerts G yT out.path.tail)[r]'(by rw [walkVerts_length]; omega)) = none →
      (walkVerts G yT out.path.tail)[r]'(by rw [walkVerts_length]; omega) ≠ u_k →
      (walkVerts G yT out.path.tail)[r + 1]'(by rw [walkVerts_length]; omega) ≠ u_k →
      φ (out.path.tail[r]'hr) = ψ' (out.path.tail[r]'hr) := by
    intro r hr hve hvv hne1 hne2
    set e' := out.path.tail[r]'hr
    have hst_r := hwalk_Pt.2 r hr
    have hnot_Ft : e' ∉ out.fan := by
      intro hm
      have hu_in := hFt.2 e' hm
      rw [hst_r.2, Sym2.mem_iff] at hu_in
      exact hu_in.elim (fun h => hne1 h.symm) (fun h => hne2 h.symm)
    have hnot_C' : e' ∉ chainOfSteps e steps' := by
      intro hm
      rcases mem_chainOfSteps_cases e steps' hsteps'_neF hsteps'_neP hsteps'_linkF hm with
          hend | ⟨i, hi, hmem_i⟩
      · have hne_s : steps' ≠ [] := by simp [steps']
        simp only [hne_s, ↓reduceDIte] at hend
        have he'_eq_uv : e' = uv_k := hend.trans huv_eq_end.symm
        exact hnot_Ft (by
          rw [he'_eq_uv]
          have hs : chainStart out.fan hFt'.1.nonempty = uv_k := hstart_t
          rw [← hs]; exact chainStart_mem hFt'.1.nonempty)
      · rcases hmem_i with hfan_i | hint_i
        · have hv_mem : (walkVerts G yT out.path.tail)[r]'(by rw [walkVerts_length]; omega) ∈
              chainVerts G steps'[i].fan :=
            mem_chainVerts.mpr ⟨e', hfan_i, by rw [hst_r.2]; exact Sym2.mem_mk_left _ _⟩
          have hsome : visV_next ((walkVerts G yT out.path.tail)[r]'(by rw [walkVerts_length]; omega)) = some i :=
            (hvisV_next _ i).mpr ⟨hi, hv_mem⟩
          rw [hvv] at hsome; simp at hsome
        · have hsome : visE_next e' = some i := (hvisE_next e' i).mpr ⟨hi, hint_i⟩
          rw [hve] at hsome; simp at hsome
    rw [show ψ' e' = ψ_next e' from shift_of_not_mem hnot_Ft,
      hψ_next_eq, shift_of_not_mem hnot_C']
  have hnot_uk_of_lt : ∀ q (hq : q < out.path.tail.length),
      (walkVerts G yT out.path.tail)[q]'(by rw [walkVerts_length]; omega) ≠ u_k := by
    intro q hq heq
    cases q with
    | zero =>
      have h0 : (walkVerts G yT out.path.tail)[0]'(by rw [walkVerts_length]; omega) = yT := by
        have hhd := walkVerts_head? G yT out.path.tail
        have hne := walkVerts_ne_nil G yT out.path.tail
        rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq] at hhd
        exact hhd
      exact fanVEnd_ne_pivot hFt (h0.symm.trans heq)
    | succ q' =>
      have hqQ : q' + 1 < Qt.length := by rw [hPt_tail, List.length_take] at hq; omega
      have hst1 := hwalk_Pt.2 q' (by omega)
      have hst2 := hwalk_Pt.2 (q' + 1) hq
      have hu_1 : u_k ∈ G.ends (out.path.tail[q']'(by omega)) := by
        rw [← heq, hst1.2]; exact Sym2.mem_mk_right _ _
      have hu_2 : u_k ∈ G.ends (out.path.tail[q' + 1]'hq) := by
        rw [← heq, hst2.2]; exact Sym2.mem_mk_left _ _
      have hζ_miss : ζ ∈ G.miss κ ψ' u_k := by rwa [miss_shift_fan_pivot hFt hshF_t]
      have hcol_Qt : ∀ r (hr : r < Qt.length), ψ' Qt[r] = some ζ ∨ ψ' Qt[r] = some η := by
        intro r hr
        rcases hmaxt.1.2 with ha | hb
        · have := ha r hr; split_ifs at this <;> [exact Or.inl this; exact Or.inr this]
        · have := hb r hr; split_ifs at this <;> [exact Or.inr this; exact Or.inl this]
      have h1_eq : out.path.tail[q']'(by omega) = Qt[q']'(by omega) := by
        simp only [hPt_tail, List.getElem_take]
      have h2_eq : out.path.tail[q' + 1]'hq = Qt[q' + 1]'hqQ := by
        simp only [hPt_tail, List.getElem_take]
      have hc1 : ψ' (out.path.tail[q']'(by omega)) = some η :=
        (h1_eq ▸ hcol_Qt q' (by omega)).resolve_left fun h =>
          (EdgeGraph.mem_miss.mp hζ_miss).2 _ hst1.1 hu_1 h
      have hc2 : ψ' (out.path.tail[q' + 1]'hq) = some η :=
        (h2_eq ▸ hcol_Qt (q' + 1) hqQ).resolve_left fun h =>
          (EdgeGraph.mem_miss.mp hζ_miss).2 _ hst2.1 hu_2 h
      have hne_12 : out.path.tail[q']'(by omega) ≠ out.path.tail[q' + 1]'hq := by
        rw [h1_eq, h2_eq]
        intro he
        have hndQ : Qt.Nodup := hmaxt.1.1.nodup
        have hinj := List.nodup_iff_injective_getElem.mp hndQ
        have hfin := hinj (a₁ := ⟨q', by omega⟩) (a₂ := ⟨q' + 1, hqQ⟩) he
        have := congrArg Fin.val hfin; dsimp at this; omega
      exact hψ'_prop.2 _ hst1.1 _ hst2.1 hne_12 ⟨u_k, hu_1, hu_2⟩ η hc1 hc2
  have hrel_prefix : ∀ (len : ℕ) (hlen : len ≤ out.path.tail.length),
      (∀ r (hr : r < len), φ (out.path.tail[r]'(by omega)) = ψ' (out.path.tail[r]'(by omega))) →
      BicolorRelated G φ ζ η yT
        ((walkVerts G yT out.path.tail)[len]'(by rw [walkVerts_length]; omega)) := by
    intro len hlen hagree
    refine ⟨out.path.tail.take len, ?_, ?_⟩
    · refine ⟨(walkVerts G yT out.path.tail).take (len + 1),
        hwalk_Pt.take len hlen, ?_, ?_, hnod_Pt.sublist (List.take_sublist _ _)⟩
      · have hne : (walkVerts G yT out.path.tail).take (len + 1) ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_take, walkVerts_length, List.length_nil] at this; omega
        rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, List.getElem_take]
        have hhd := walkVerts_head? G yT out.path.tail
        have hne' := walkVerts_ne_nil G yT out.path.tail
        rw [List.head?_eq_some_head hne', List.head_eq_getElem_zero] at hhd; exact hhd
      · have hne : (walkVerts G yT out.path.tail).take (len + 1) ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_take, walkVerts_length, List.length_nil] at this; omega
        rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem, List.getElem_take]
        have hidx : ((walkVerts G yT out.path.tail).take (len + 1)).length - 1 = len := by
          rw [List.length_take, walkVerts_length]; omega
        simp only [hidx]
    · have halt_Qt : EdgeGraph.AltColors ψ' ζ η Qt :=
        (hmaxt.symm.first_altColors_of_miss hηF_t hQt_ne).1
      left
      intro i hi
      have hi_len : i < len := by rw [List.length_take] at hi; omega
      have hi_Pt : i < out.path.tail.length := by omega
      have hi_Qt : i < Qt.length := by rw [hPt_tail, List.length_take] at hi_Pt; omega
      rw [List.getElem_take, hagree i hi_len]
      have heq : out.path.tail[i]'hi_Pt = Qt[i]'hi_Qt := by simp only [hPt_tail, List.getElem_take]
      rw [heq]; exact halt_Qt i hi_Qt
  rcases scanPathTail_eq_some h3 with
      ⟨j', f_hit, pos, hpos, rfl, hf_eq, hf_vis, hprevE, hprevV⟩ |
      ⟨j', w_hit, pos, hpos, rfl, hw_eq, hw_vis, hprevE, hprevV⟩
  · obtain ⟨hj_lt, hf_int⟩ := (hvisE_next f_hit j').mp hf_vis
    set w := (walkVerts G yT out.path.tail)[pos]'(by rw [walkVerts_length]; omega)
    have hw_in_f : w ∈ G.ends f_hit := by
      have hst := hwalk_Pt.2 pos hpos
      rw [← hf_eq, hst.2]; exact Sym2.mem_mk_left _ _
    have hrel := hrel_prefix pos (le_of_lt hpos) fun r hr => by
      refine hedge_unchanged r (by omega) (hprevE r hr) ?_
        (hnot_uk_of_lt r (by omega)) (hnot_uk_of_lt (r + 1) (by omega))
      cases r with
      | zero =>
        have h0 : (walkVerts G yT out.path.tail)[0]'(by rw [walkVerts_length]; omega) = yT := by
          have hhd := walkVerts_head? G yT out.path.tail
          have hne := walkVerts_ne_nil G yT out.path.tail
          rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq] at hhd
          exact hhd
        rw [h0]; exact hFV_none yT (fanVEnd_mem_chainVerts hFt)
      | succ r' => exact hprevV r' (by omega)
    exact ⟨hj_lt, w, hrel, hdeg_φ, hζIcc, hηIcc, hζη, Or.inl ⟨f_hit, 0 + pos, rfl, hf_int, hw_in_f⟩⟩
  · obtain ⟨hj_lt, hw_fan⟩ := (hvisV_next w_hit j').mp hw_vis
    have hw_ne_uk : w_hit ≠ u_k := by
      intro heq; subst heq
      have hnone := hFV_none u_k (pivot_mem_chainVerts hFt)
      rw [hnone] at hw_vis; simp at hw_vis
    have hrel := hrel_prefix (pos + 1) (by omega) fun r hr => by
      refine hedge_unchanged r (by omega) (hprevE r (by omega)) ?_
        (hnot_uk_of_lt r (by omega)) ?_
      · cases r with
        | zero =>
          have h0 : (walkVerts G yT out.path.tail)[0]'(by rw [walkVerts_length]; omega) = yT := by
            have hhd := walkVerts_head? G yT out.path.tail
            have hne := walkVerts_ne_nil G yT out.path.tail
            rw [List.head?_eq_some_head hne, List.head_eq_getElem_zero, Option.some.injEq] at hhd
            exact hhd
          rw [h0]; exact hFV_none yT (fanVEnd_mem_chainVerts hFt)
        | succ r' => exact hprevV r' (by omega)
      · by_cases hrp : r < pos
        · exact hnot_uk_of_lt (r + 1) (by omega)
        · have hreq : r = pos := by omega
          subst hreq; exact hw_eq.symm ▸ hw_ne_uk
    rw [hw_eq] at hrel
    exact ⟨hj_lt, w_hit, hrel, hdeg_φ, hζIcc, hηIcc, hζη, Or.inr ⟨0 + pos, rfl, hw_fan⟩⟩

/-! ### Main single-step vertex-recovery theorem (`step_vk_mem_candidates`) -/

/-- **Single-step `v_k` recovery for Lemma 6.3 (Cases 1, 2, 3)**:
for any continuing step `msvaStep G κ ℓ st ℓ' = .cont st' d hit` under `MSVAInv` (`ℓ ≥ 3`,
`ℓ ≤ ℓ' < 2ℓ`), let `(f, u) = terminus G st'` and `v = st'.candPivot` (the endpoint of `f`
distinct from `u`). Then `v_k = stepEndVert G st ℓ'` satisfies:
1. If `d = 1`: `v_k = u`.
2. If `d = 0`: `v_k ∈ vtxHitCandidates G κ φ v`.
3. If `d < 0`: `v_k ∈ vtxHitCandidates G κ φ v ∪ edgeHitCandidates G κ φ ℓ v`. -/
theorem step_vk_mem_candidates [DecidableEq V] [DecidableEq E]
    {G : EdgeGraph V E} {κ μ : ℕ} {φ : E → Option ℕ} (hφ : G.IsPartialColoring κ φ)
    (hκ : ∀ z, G.deg z + μ ≤ κ) (hμ : ∀ u v, G.mult u v ≤ μ)
    {e : E} {x : V} {ℓ ℓ' : ℕ} {st st' : MSVAState V E} {d : ℤ}
    {hit : Option (Intersection V E)}
    (hinv : MSVAInv G κ φ e x ℓ st)
    (hℓ : 3 ≤ ℓ) (hℓ'1 : ℓ ≤ ℓ') (hℓ'2 : ℓ' < 2 * ℓ)
    (hstep : msvaStep G κ ℓ st ℓ' = .cont st' d hit) :
    let v_k := stepEndVert G st ℓ'
    let u := (terminus G st').2
    let v := st'.candPivot
    (d = 1 → v_k = u) ∧
    (d = 0 → v_k ∈ vtxHitCandidates G κ φ v) ∧
    (d < 0 → v_k ∈ vtxHitCandidates G κ φ v ∪ edgeHitCandidates G κ φ ℓ v) := by
  intro v_k u_term v_term
  have hstep_orig := hstep
  unfold msvaStep at hstep
  by_cases hlt : st.candP.length < 2 * ℓ
  · rw [ite_eq_left_iff.mpr fun h => absurd hlt h] at hstep; simp at hstep
  · rw [ite_eq_right_iff.mpr fun h => absurd h hlt] at hstep
    dsimp only at hstep
    obtain ⟨hu, hψ_next_prop, huv_mem, huv_none, hβ_v, hα_u, _, hβ_not_u, _, _, _⟩ :=
      lemma_5_4 hinv hℓ hℓ'1 hℓ'2 hlt
    rw [dite_eq_left_of_eq_true (eq_true hu)] at hstep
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
    set u_k := vsK.getD (ℓ' - 2) st.candPivot
    set uv_k := Pk.getLastD st.startEdge
    set recK : StepRecord V E :=
      ⟨st.candF, st.candPivot, Pk, st.candP, ℓ', st.candAlpha, st.candBeta⟩
    set steps' := st.steps ++ [recK]
    set out := nextChain G κ ψ_next uv_k hu ℓ α_next β_next
    have hspec53 :=
      lemma_5_3 hψ_next_prop hκ hμ huv_mem huv_none hu (ℓ := ℓ) (by omega) hα_u hβ_not_u hβ_v
    have hout_eq : nextChain G κ ψ_next uv_k hu ℓ α_next β_next = out := rfl
    rw [hout_eq] at hspec53
    obtain ⟨hFt, hstart_t, _, _, _, _, _, _, _, _⟩ := hspec53
    -- Identify `G.otherEnd hu = v_k` and `fanVStart G u_k out.fan hFt = v_k`.
    have hvk_eq_other : G.otherEnd hu = v_k := by
      have hc := hinv.hcand
      have hFk := hc.hF
      have hPlen : st.candP.length = 2 * ℓ := le_antisymm hc.hPlen (Nat.not_lt.mp hlt)
      have hviz := hc.hInv3.resolve_left (by
        rintro ⟨_, hP1⟩; have := congrArg List.length hP1; simp at this; omega)
      obtain ⟨hαψ, _, hViz, _, _⟩ := hviz
      obtain ⟨_, _, _, hβF, m, _, hm_le, hPeq⟩ := hViz
      have hm_eq : m = 2 * ℓ := by
        have := congrArg List.length hPeq
        rw [List.length_take, Nat.min_eq_left hm_le] at this; omega
      set ψk := shift φ (chainOfSteps e st.steps)
      have hαIcc : st.candAlpha ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hαψ).1
      have hβIcc : st.candBeta ∈ Finset.Icc 1 κ := Finset.mem_Icc.mpr (EdgeGraph.mem_miss.mp hβF).1
      set Qk := G.maxAltPath κ (shift ψk st.candF) st.candAlpha st.candBeta
        (fanVEnd G st.candPivot st.candF hFk)
      have hQk_len : 2 * ℓ - 1 ≤ Qk.length := by
        have : (maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
            (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))).length =
            Qk.length + 1 := rfl
        omega
      have hPk_tail : Pk.tail = Qk.take (ℓ' - 1) := by
        have hPk_eq : Pk = (maxPathChain G κ (shift ψk st.candF) st.candAlpha st.candBeta
            (chainEnd st.candF hFk.1.nonempty) (hFk.2 _ (chainEnd_mem hFk.1.nonempty))).take ℓ' := by
          dsimp only [Pk]; rw [hPeq, List.take_take, Nat.min_eq_left (by omega)]
        rw [hPk_eq]; cases ℓ' with | zero => omega | succ n => rfl
      obtain ⟨hwk, _, _⟩ := walkVerts_maxAltPath_spec hc.hshF.shift_proper hαIcc hβIcc (Or.inr hβF)
      have huk_eq : u_k = (walkVerts G (fanVEnd G st.candPivot st.candF hFk) Qk)[ℓ' - 2]'(by
          rw [walkVerts_length]; omega) := by
        dsimp only [u_k, vsK, yK]
        rw [fanLeaves_getLastD_eq_fanVEnd hFk, hPk_tail, walkVerts_take,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
        simp only [Option.getD_some, List.getElem_take]
      have hvk_eq : v_k = (walkVerts G (fanVEnd G st.candPivot st.candF hFk) Qk)[ℓ' - 1]'(by
          rw [walkVerts_length]; omega) := by
        dsimp only [v_k, stepEndVert]
        rw [fanLeaves_getLastD_eq_fanVEnd hFk, hPk_tail, walkVerts_take,
          List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [List.length_take, walkVerts_length]; omega)]
        simp only [Option.getD_some, List.getElem_take]
      have huv_eq : uv_k = Qk[ℓ' - 2]'(by omega) := by
        have hPk_ne : Pk ≠ [] := by
          intro hnil; have := congrArg List.length hnil
          rw [List.length_take, hPlen, List.length_nil] at this; omega
        have hPk_len : Pk.length = ℓ' := by rw [List.length_take, hPlen]; omega
        dsimp only [uv_k]
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hPk_ne, Option.getD_some,
          List.getLast_eq_getElem]
        have h1 : Pk[Pk.length - 1]'(by omega) =
            Pk.tail[ℓ' - 2]'(by rw [hPk_tail, List.length_take]; omega) := by
          rw [List.getElem_tail]
          congr 1; omega
        rw [h1]; simp only [hPk_tail, List.getElem_take]
      have hst_e := hwk.2 (ℓ' - 2) (by change ℓ' - 2 < Qk.length; omega)
      refine G.otherEnd_eq_of_ends_eq hu ?_
      rw [huv_eq, hst_e.2, huk_eq, hvk_eq]
      have hidx : ℓ' - 2 + 1 = ℓ' - 1 := by omega
      simp only [hidx]; rfl
    have hvk_vstart : fanVStart G u_k out.fan hFt = v_k := by
      dsimp only [fanVStart]
      have hs : G.ends (chainStart out.fan hFt.1.nonempty) = s(u_k, v_k) := by
        rw [hstart_t, ← hvk_eq_other]; exact (G.otherEnd_spec hu).symm
      exact G.otherEnd_eq_of_ends_eq _ hs
    -- Exact characterizations of `visV_next` and `visE_next`.
    have hvisV_next : ∀ z r, visV_next z = some r ↔
        ∃ hr : r < steps'.length, z ∈ chainVerts G steps'[r].fan := by
      intro z r
      dsimp only [visV_next]
      rw [markVerts_apply]
      by_cases hm : z ∈ fanVertsK
      · rw [ite_eq_left_iff.mpr fun h => absurd hm h, Option.some.injEq]
        have hzF : z ∈ chainVerts G st.candF := (mem_fanLeaves_iff hinv.hcand.hF z).mp hm
        constructor
        · rintro rfl; exact ⟨by simp [steps', k], by simpa [steps', k, recK] using hzF⟩
        · rintro ⟨hr, hz'⟩
          by_cases hrk : r < k
          · exfalso
            have hni := (hinv.hcand.hnonint r k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hrk).1
            have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
                (st.steps[r].fan, st.steps[r].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
                (st.candF, st.candP) := by simp [stepPairs, k]
            rw [hget_r, hget_k] at hni
            rw [List.getElem_append_left hrk] at hz'
            exact Finset.disjoint_left.mp hni hz'
              (by rw [chainVerts_chainSum hinv.hcand.hF.1.nonempty hinv.hcand.hPne hinv.hcand.hPstart.symm]
                  exact Finset.mem_union_left _ hzF)
          · have : r = k := by simp [steps'] at hr; omega
            exact this.symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hm, hinv.hvisV]
        constructor
        · rintro ⟨hr, hz'⟩; exact ⟨by simp [steps']; omega, by rwa [List.getElem_append_left hr]⟩
        · rintro ⟨hr, hz'⟩
          by_cases hrk : r < k
          · exact ⟨hrk, by rwa [List.getElem_append_left hrk] at hz'⟩
          · have hr_eq : r = k := by simp [steps'] at hr; omega
            subst hr_eq
            have hget : steps'[k]'(by simp [steps', k]) = recK := by simp [steps', k]
            rw [hget] at hz'
            exact absurd ((mem_fanLeaves_iff hinv.hcand.hF z).mpr hz') hm
    have hvisE_next : ∀ f r, visE_next f = some r ↔
        ∃ hr : r < steps'.length, f ∈ internalEdges steps'[r].path := by
      intro f r
      dsimp only [visE_next]
      rw [markEdges_apply]
      by_cases hm : f ∈ Pk.tail.dropLast
      · rw [ite_eq_left_iff.mpr fun h => absurd hm h, Option.some.injEq]
        have hfP : f ∈ internalEdges Pk := List.mem_toFinset.mpr hm
        constructor
        · rintro rfl; exact ⟨by simp [steps', k], by simpa [steps', k, recK] using hfP⟩
        · rintro ⟨hr, hf'⟩
          by_cases hrk : r < k
          · exfalso
            have hni := (hinv.hcand.hnonint r k (by simp [stepPairs]; omega) (by simp [stepPairs]; omega) hrk).2
            have hget_r : (stepPairs st.steps ++ [(st.candF, st.candP)])[r]'(by simp [stepPairs]; omega) =
                (st.steps[r].fan, st.steps[r].path) := by
              rw [List.getElem_append_left (by simp [stepPairs]; omega)]; simp [stepPairs]
            have hget_k : (stepPairs st.steps ++ [(st.candF, st.candP)])[k]'(by simp [stepPairs]; omega) =
                (st.candF, st.candP) := by simp [stepPairs, k]
            rw [hget_r, hget_k] at hni
            rw [List.getElem_append_left hrk] at hf'
            have hf_cand : f ∈ chainEdges (chainSum st.candF st.candP) := by
              rw [chainEdges, List.mem_toFinset, mem_chainSum_iff]
              exact Or.inr ((List.take_sublist ℓ' st.candP).tail.subset (List.mem_of_mem_dropLast hm))
            exact Finset.disjoint_left.mp hni hf' hf_cand
          · have : r = k := by simp [steps'] at hr; omega
            exact this.symm
      · rw [ite_eq_right_iff.mpr fun h => absurd h hm, hinv.hvisE]
        constructor
        · rintro ⟨hr, hf'⟩; exact ⟨by simp [steps']; omega, by rwa [List.getElem_append_left hr]⟩
        · rintro ⟨hr, hf'⟩
          by_cases hrk : r < k
          · exact ⟨hrk, by rwa [List.getElem_append_left hrk] at hf'⟩
          · have hr_eq : r = k := by simp [steps'] at hr; omega
            subst hr_eq
            have hget : steps'[k]'(by simp [steps', k]) = recK := by simp [steps', k]
            rw [hget] at hf'
            exact absurd (List.mem_toFinset.mp hf') hm
    -- Split on `scanIntersection`.
    cases hscan : scanIntersection G visV_next visE_next u_k out.fan out.path with
    | none =>
      rw [hscan] at hstep; dsimp only at hstep
      split_ifs at hstep
      injection hstep with hst'_eq hd_eq _
      subst hst'_eq; subst hd_eq
      refine ⟨fun _ => ?_, fun h => by omega, fun h => by omega⟩
      dsimp only [u_term]
      rw [terminus_eq_of_isFan hFt]
      exact hvk_vstart.symm
    | some h =>
      rw [hscan] at hstep; dsimp only at hstep
      set j := h.stepIdx
      have hj_lt : j < steps'.length := by
        unfold scanIntersection at hscan
        cases h1 : scanFanVerts (E := E) visV_next (u_k :: fanLeaves G u_k out.fan) with
        | some hit1 =>
          rw [h1] at hscan; cases hscan
          obtain ⟨j', v, rfl, _, hv⟩ := scanFanVerts_eq_some h1
          exact ((hvisV_next v j').mp hv).1
        | none =>
          rw [h1] at hscan
          cases h2 : scanFanEdges (V := V) visE_next out.fan with
          | some hit2 =>
            rw [h2] at hscan; cases hscan
            obtain ⟨j', f, rfl, _, hf⟩ := scanFanEdges_eq_some h2
            exact ((hvisE_next f j').mp hf).1
          | none =>
            rw [h2] at hscan
            rcases scanPathTail_eq_some hscan with
                ⟨j', f, _, _, rfl, _, hf, _, _⟩ | ⟨j', w, _, _, rfl, _, hw, _, _⟩
            · exact ((hvisE_next f j').mp hf).1
            · exact ((hvisV_next w j').mp hw).1
      rw [dite_eq_left_of_eq_true (eq_true hj_lt)] at hstep
      injection hstep with hst'_eq hd_eq hhit_eq
      have hh_eq : hit = some h := hhit_eq.symm
      subst hst'_eq; subst hd_eq
      have hv_term_eq : v_term = steps'[j].pivot := rfl
      rw [hv_term_eq]
      have hFj : IsFan G steps'[j].pivot steps'[j].fan := by
        by_cases hjk : j < k
        · rw [List.getElem_append_left hjk]; exact (hinv.hsteps j hjk).1.hF
        · have hjeq : j = k := by simp [steps'] at hj_lt; omega
          have hget : steps'[j] = recK := by
            simp only [steps', hjeq, k, List.getElem_append_right le_rfl, Nat.sub_self,
              List.getElem_singleton]
          rw [hget]; exact hinv.hcand.hF
      have hfanV_mem : ∀ w, w ∈ chainVerts G out.fan → w ∈ chainVerts G steps'[j].fan →
          v_k ∈ vtxHitCandidates G κ φ steps'[j].pivot := by
        intro w hw_Ft hw_Fj
        refine Finset.mem_union_left _ ?_
        have hw1 : w ∈ ball1 G steps'[j].pivot := mem_ball1_of_fan hFj hw_Fj
        have hu1 : u_k ∈ ball1 G w := by
          have hw_in : w ∈ ball1 G u_k := mem_ball1_of_fan hFt hw_Ft
          rw [ball1, Finset.mem_insert] at hw_in ⊢
          rcases hw_in with rfl | hnbr
          · exact Or.inl rfl
          · exact Or.inr (mem_neighbors_symm hnbr)
        have hvk1 : v_k ∈ ball1 G u_k := by
          rw [← hvk_vstart]
          exact mem_ball1_of_fan hFt (mem_chainVerts.mpr
            ⟨chainStart out.fan hFt.1.nonempty, chainStart_mem _, G.otherEnd_mem _⟩)
        exact mem_ball3_of_dist3 hw1 hu1 hvk1
      have hj_le_k : j ≤ k := by simp [steps'] at hj_lt; omega
      refine ⟨fun hd1 => by omega, fun hd0 => ?_, fun _ => ?_⟩
      · -- Case `d = 0`: `j = k`, apply `lemma_5_8`.
        have hjk : j = k := by omega
        have h58 := lemma_5_8 hκ hμ hinv hℓ hℓ'1 hℓ'2 (hh_eq ▸ hstep_orig) hjk
        rcases h58 with ⟨w, rfl, hw_Fk⟩ | ⟨w, pos, rfl, hw_Fk⟩
        · unfold scanIntersection at hscan
          cases h1 : scanFanVerts (E := E) visV_next (u_k :: fanLeaves G u_k out.fan) with
          | none =>
            rw [h1] at hscan
            cases h2 : scanFanEdges (V := V) visE_next out.fan with
            | some hit2 =>
              rw [h2] at hscan; cases hscan
              obtain ⟨_, _, hcon, _, _⟩ := scanFanEdges_eq_some h2; cases hcon
            | none =>
              rw [h2] at hscan
              rcases scanPathTail_eq_some hscan with
                  ⟨_, _, _, _, hcon, _, _, _, _⟩ | ⟨_, _, _, _, hcon, _, _, _, _⟩ <;> cases hcon
          | some hit1 =>
            rw [h1] at hscan; cases hscan
            obtain ⟨_, w', heq, hw_mem, _⟩ := scanFanVerts_eq_some h1
            injection heq with _ hw_eq; subst hw_eq
            have hw_Fj : w ∈ chainVerts G steps'[j].fan := by
              have hget : steps'[j] = recK := by
                simp only [steps', hjk, k, List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton]
              rw [hget]; exact hw_Fk
            exact hfanV_mem w ((mem_fanLeaves_iff hFt w).mp hw_mem) hw_Fj
        · unfold scanIntersection at hscan
          cases h1 : scanFanVerts (E := E) visV_next (u_k :: fanLeaves G u_k out.fan) with
          | some hit1 =>
            rw [h1] at hscan; cases hscan
            obtain ⟨_, _, hcon, _, _⟩ := scanFanVerts_eq_some h1; cases hcon
          | none =>
            rw [h1] at hscan
            cases h2 : scanFanEdges (V := V) visE_next out.fan with
            | some hit2 =>
              rw [h2] at hscan; cases hscan
              obtain ⟨_, _, hcon, _, _⟩ := scanFanEdges_eq_some h2; cases hcon
            | none =>
              rw [h2] at hscan
              rw [fanLeaves_getLastD_eq_fanVEnd hFt] at hscan
              obtain ⟨_, w', hrel, hdeg_φ, hζIcc, hηIcc, hζη, hloc⟩ :=
                step_phase3_related hκ hμ hinv hℓ hℓ'1 hℓ'2 hlt hvk_eq_other hvisV_next hvisE_next
                  hFt h1 hscan
              rcases hloc with ⟨_, _, hcon, _, _⟩ | ⟨_, _, hw'_Fj⟩
              · cases hcon
              · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                  ⟨w', mem_ball1_of_fan hFj hw'_Fj, Finset.mem_biUnion.mpr
                    ⟨(out.alpha, out.beta), Finset.mem_product.mpr ⟨hζIcc, hηIcc⟩,
                      Finset.mem_biUnion.mpr ⟨fanVEnd G u_k out.fan hFt,
                        mem_bicolorEndpoints_of_related hφ hζIcc hηIcc hζη hrel hdeg_φ,
                        hvk_vstart ▸ mem_twoStepVerts_of_fan hFt⟩⟩⟩)
      · -- Case `d < 0`: split on all 3 phases of `scanIntersection`.
        unfold scanIntersection at hscan
        cases h1 : scanFanVerts (E := E) visV_next (u_k :: fanLeaves G u_k out.fan) with
        | some hit1 =>
          rw [h1] at hscan; cases hscan
          obtain ⟨j', w, rfl, hw_mem, hw_vis⟩ := scanFanVerts_eq_some h1
          have hw_Fj : w ∈ chainVerts G steps'[j'].fan := ((hvisV_next w j').mp hw_vis).2
          exact Finset.mem_union_left _ (hfanV_mem w ((mem_fanLeaves_iff hFt w).mp hw_mem) hw_Fj)
        | none =>
          rw [h1] at hscan
          cases h2 : scanFanEdges (V := V) visE_next out.fan with
          | some hit2 =>
            rw [h2] at hscan; cases hscan
            obtain ⟨j', f_hit, rfl, hf_F, hf_vis⟩ := scanFanEdges_eq_some h2
            have hf_int : f_hit ∈ internalEdges steps'[j'].path := ((hvisE_next f_hit j').mp hf_vis).2
            have hu_in_pv := step_Pj_vert_mem hφ hinv hℓ hℓ'1 hℓ'2 hlt hj_lt hf_int (hFt.2 f_hit hf_F)
            have hvk_nbr : v_k ∈ neighbors G u_k := by
              rw [← hvk_eq_other]
              exact mem_neighbors_iff.mpr ⟨uv_k, huv_mem, (G.otherEnd_spec hu).symm⟩
            exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨u_k, hu_in_pv, hvk_nbr⟩))
          | none =>
            rw [h2] at hscan
            rw [fanLeaves_getLastD_eq_fanVEnd hFt] at hscan
            obtain ⟨_, w', hrel, hdeg_φ, hζIcc, hηIcc, hζη, hloc⟩ :=
              step_phase3_related hκ hμ hinv hℓ hℓ'1 hℓ'2 hlt hvk_eq_other hvisV_next hvisE_next
                hFt h1 hscan
            rcases hloc with ⟨f_hit, _, _, hf_int, hw'_f⟩ | ⟨_, _, hw'_Fj⟩
            · refine Finset.mem_union_right _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_biUnion.mpr
                ⟨w', step_Pj_vert_mem hφ hinv hℓ hℓ'1 hℓ'2 hlt hj_lt hf_int hw'_f,
                  Finset.mem_biUnion.mpr ⟨(out.alpha, out.beta),
                    Finset.mem_product.mpr ⟨hζIcc, hηIcc⟩,
                    Finset.mem_biUnion.mpr ⟨fanVEnd G u_k out.fan hFt,
                      mem_bicolorEndpoints_of_related hφ hζIcc hηIcc hζη hrel hdeg_φ,
                      hvk_vstart ▸ mem_twoStepVerts_of_fan hFt⟩⟩⟩
            · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              exact Finset.mem_biUnion.mpr
                ⟨w', mem_ball1_of_fan hFj hw'_Fj,
                  Finset.mem_biUnion.mpr ⟨(out.alpha, out.beta),
                    Finset.mem_product.mpr ⟨hζIcc, hηIcc⟩,
                    Finset.mem_biUnion.mpr ⟨fanVEnd G u_k out.fan hFt,
                      mem_bicolorEndpoints_of_related hφ hζIcc hηIcc hζη hrel hdeg_φ,
                      hvk_vstart ▸ mem_twoStepVerts_of_fan hFt⟩⟩⟩

end Vizing.MSVA
